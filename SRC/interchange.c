#include <lean/lean.h>
#include <libxml/parser.h>
#include <libxml/tree.h>
#include <archive.h>
#include <archive_entry.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#define LIMIT (16*1024*1024)
static lean_object *bad(const char *s) { return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(s))); }
lean_object *calc_zip_text(lean_object *path, lean_object *entry) {
    struct archive *a=archive_read_new(); struct archive_entry *e;
    archive_read_support_format_zip(a); archive_read_support_filter_none(a);
    if (archive_read_open_filename(a,lean_string_cstr(path),65536)!=ARCHIVE_OK) {archive_read_free(a);return bad("Cannot read spreadsheet ZIP archive.");}
    char *data=NULL; size_t used=0; int found=0, ok=1;
    while (archive_read_next_header(a,&e)==ARCHIVE_OK) {
        if (strcmp(archive_entry_pathname(e),lean_string_cstr(entry))) {archive_read_data_skip(a);continue;}
        if (found++ || archive_entry_size(e)>LIMIT || archive_entry_is_encrypted(e)) {ok=0;break;}
        data=malloc(LIMIT+1); if (!data) {ok=0;break;}
        for (;;) {la_ssize_t n=archive_read_data(a,data+used,LIMIT-used); if(n<0){ok=0;break;} if(!n)break;used+=n;if(used>=LIMIT){ok=0;break;}}
        if(!ok)break;
    }
    archive_read_free(a);
    if(!ok || !found || memchr(data,0,used)) {free(data);return bad("Missing, duplicate, encrypted, oversized, or invalid spreadsheet XML entry.");}
    data[used]=0;lean_object *result=lean_io_result_mk_ok(lean_mk_string(data));free(data);return result;
}
typedef struct {char *s;size_t n,cap;int ok,nodes;} Buf;
static void add(Buf *b,const char *s) {size_t n=strlen(s);if(!b->ok)return;if(b->n+n>LIMIT*4){b->ok=0;return;}if(b->n+n+1>b->cap){size_t c=(b->n+n+1)*2;void *p=realloc(b->s,c);if(!p){b->ok=0;return;}b->s=p;b->cap=c;}memcpy(b->s+b->n,s,n+1);b->n+=n;}
static void quote(Buf *b,const char *s) {add(b,"\"");for(const unsigned char *p=(const unsigned char*)s;*p;p++){char v[8];if(*p=='"'||*p=='\\'){v[0]='\\';v[1]=*p;v[2]=0;}else if(*p<32){snprintf(v,sizeof(v),"\\u%04x",*p);}else{v[0]=*p;v[1]=0;}add(b,v);}add(b,"\"");}
static const char *prefix(const xmlChar *uri) {
 if(!uri)return "";
 const char *u=(const char*)uri;
 if(!strcmp(u,"http://schemas.openxmlformats.org/spreadsheetml/2006/main") || !strcmp(u,"http://purl.oclc.org/ooxml/spreadsheetml/main"))return "x";
 if(!strcmp(u,"http://schemas.openxmlformats.org/officeDocument/2006/relationships") || !strcmp(u,"http://purl.oclc.org/ooxml/officeDocument/relationships"))return "r";
 if(!strcmp(u,"http://schemas.openxmlformats.org/package/2006/relationships"))return "rel";
 if(!strcmp(u,"urn:oasis:names:tc:opendocument:xmlns:office:1.0"))return "office";
 if(!strcmp(u,"urn:oasis:names:tc:opendocument:xmlns:table:1.0"))return "table";
 if(!strcmp(u,"urn:oasis:names:tc:opendocument:xmlns:text:1.0"))return "text";
 if(!strcmp(u,"urn:oasis:names:tc:opendocument:xmlns:drawing:1.0"))return "draw";
 if(!strcmp(u,"urn:oasis:names:tc:opendocument:xmlns:style:1.0"))return "style";
 if(!strcmp(u,"urn:oasis:names:tc:opendocument:xmlns:datastyle:1.0"))return "number";
 if(!strcmp(u,"urn:oasis:names:tc:opendocument:xmlns:xsl-fo-compatible:1.0"))return "fo";
 return "other";
}
static void name(Buf *b,const xmlChar *local,xmlNs *ns) {char s[512];snprintf(s,sizeof(s),"%s:%s",prefix(ns?ns->href:NULL),(const char*)local);quote(b,s);}
static void plain(Buf *b,xmlNode *n,int depth) {
 if(depth>64){b->ok=0;return;}
 for(xmlNode *c=n->children;c;c=c->next) {
  if(c->type==XML_TEXT_NODE||c->type==XML_CDATA_SECTION_NODE) {add(b,(const char*)c->content);continue;}
  if(c->type!=XML_ELEMENT_NODE)continue;
  const char *ns=prefix(c->ns?c->ns->href:NULL);
  if(!strcmp(ns,"text")&&!strcmp((char*)c->name,"s")) {
   xmlChar *count=xmlGetNsProp(c,(xmlChar*)"c",(xmlChar*)"urn:oasis:names:tc:opendocument:xmlns:text:1.0");
   long spaces=count?strtol((char*)count,NULL,10):1;xmlFree(count);
   if(spaces<1||spaces>4096){b->ok=0;return;}while(spaces--)add(b," ");
  } else if(!strcmp(ns,"text")&&!strcmp((char*)c->name,"tab"))add(b,"\t");
  else if(!strcmp(ns,"text")&&!strcmp((char*)c->name,"line-break"))add(b,"\n");
  else plain(b,c,depth+1);
 }
}
static void node(Buf *b,xmlNode *n,int depth) {
 if(depth>64||++b->nodes>100000){b->ok=0;return;}
 add(b,"{\"tag\":");name(b,n->name,n->ns);add(b,",\"attrs\":[");int first=1;
 for(xmlAttr *a=n->properties;a;a=a->next){if(!first)add(b,",");first=0;add(b,"[");name(b,a->name,a->ns);add(b,",");xmlChar *v=xmlNodeListGetString(n->doc,a->children,1);quote(b,v?(char*)v:"");xmlFree(v);add(b,"]");}
 add(b,"],\"text\":");Buf text={.ok=1};plain(&text,n,0);if(!text.ok)b->ok=0;quote(b,text.s?text.s:"");free(text.s);add(b,",\"children\":[");first=1;
 for(xmlNode *c=n->children;c;c=c->next)if(c->type==XML_ELEMENT_NODE){if(!first)add(b,",");first=0;node(b,c,depth+1);}
 add(b,"]}");
}
lean_object *calc_xml_tree(lean_object *text) {
 const char *s=lean_string_cstr(text);size_t size=strlen(s);
 if(size>LIMIT||strstr(s,"<!DOCTYPE")||strstr(s,"<!ENTITY"))return bad("DTD/entities or oversized XML are not supported.");
 xmlDoc *doc=xmlReadMemory(s,(int)size,"content.xml",NULL,XML_PARSE_NONET|XML_PARSE_NOERROR|XML_PARSE_NOWARNING);
 if(!doc)return bad("Invalid spreadsheet XML.");
 Buf b={.ok=1};xmlNode *root=xmlDocGetRootElement(doc);if(root)node(&b,root,0);else b.ok=0;xmlFreeDoc(doc);
 lean_object *r=b.ok?lean_io_result_mk_ok(lean_mk_string(b.s)):bad("spreadsheet XML exceeds structural limits.");free(b.s);return r;
}

lean_object *calc_zip_has(lean_object *path, lean_object *entry) {
 struct archive *a=archive_read_new(); struct archive_entry *e; int found=0,status;
 archive_read_support_format_zip(a); archive_read_support_filter_none(a);
 if(archive_read_open_filename(a,lean_string_cstr(path),65536)!=ARCHIVE_OK){archive_read_free(a);return bad("Cannot read spreadsheet ZIP archive.");}
 while((status=archive_read_next_header(a,&e))==ARCHIVE_OK){
  const char *name=archive_entry_pathname(e);
  if(name && !strcmp(name,lean_string_cstr(entry))){
   if(++found>1 || archive_entry_size(e)>LIMIT || archive_entry_is_encrypted(e)){archive_read_free(a);return bad("Duplicate, encrypted or oversized spreadsheet part.");}
  }
  archive_read_data_skip(a);
 }
 archive_read_free(a);
 if(status!=ARCHIVE_EOF)return bad("Damaged spreadsheet ZIP archive.");
 return lean_io_result_mk_ok(lean_box(found!=0));
}

/* ZIP writer for XLSX/ODS packages: the macOS build keeps /usr/bin/zip, Linux and Windows
   use this. `stored` entries come first and are not compressed (the ODS mimetype); `deflated`
   entries follow. A directory entry adds its files recursively in byte order of their names.
   No extra fields, no data descriptors, no ZIP64: every part is at most LIMIT bytes. */
#include <zlib.h>
#include <sys/stat.h>
#include <dirent.h>
#include <time.h>
typedef struct {char **names;unsigned char *methods;size_t n,cap;int ok;} Names;
static void names_add(Names *l,const char *name,int method) {
 if(!l->ok)return;
 if(l->n>=4096){l->ok=0;return;}
 if(l->n==l->cap){size_t c=l->cap?l->cap*2:32;char **p=realloc(l->names,c*sizeof(char*));unsigned char *m=realloc(l->methods,c);if(p)l->names=p;if(m)l->methods=m;if(!p||!m){l->ok=0;return;}l->cap=c;}
 l->names[l->n]=strdup(name);l->methods[l->n]=(unsigned char)method;if(!l->names[l->n]){l->ok=0;return;}l->n++;
}
static int by_name(const void *a,const void *b){return strcmp(*(char*const*)a,*(char*const*)b);}
static void collect(Names *l,const char *dir,const char *rel,int method,int depth) {
 char path[4096];struct stat st;
 if(depth>16||snprintf(path,sizeof(path),"%s/%s",dir,rel)>=(int)sizeof(path)||stat(path,&st)){l->ok=0;return;}
 if(!S_ISDIR(st.st_mode)){if(S_ISREG(st.st_mode))names_add(l,rel,method);else l->ok=0;return;}
 DIR *d=opendir(path);if(!d){l->ok=0;return;}
 char **children=NULL;size_t n=0,cap=0;struct dirent *e;
 while((e=readdir(d))){
  if(!strcmp(e->d_name,".")||!strcmp(e->d_name,".."))continue;
  if(n==cap){size_t c=cap?cap*2:16;char **p=realloc(children,c*sizeof(char*));if(!p){l->ok=0;break;}children=p;cap=c;}
  size_t size=strlen(rel)+strlen(e->d_name)+2;children[n]=malloc(size);if(!children[n]){l->ok=0;break;}
  snprintf(children[n++],size,"%s/%s",rel,e->d_name);
 }
 closedir(d);
 qsort(children,n,sizeof(char*),by_name);
 for(size_t i=0;i<n;i++){if(l->ok)collect(l,dir,children[i],method,depth+1);free(children[i]);}
 free(children);
}
static void put16(unsigned char *p,unsigned v){p[0]=v&255;p[1]=(v>>8)&255;}
static void put32(unsigned char *p,unsigned long v){p[0]=v&255;p[1]=(v>>8)&255;p[2]=(v>>16)&255;p[3]=(v>>24)&255;}
lean_object *calc_zip_write(b_lean_obj_arg dir,b_lean_obj_arg archive,b_lean_obj_arg stored,b_lean_obj_arg deflated) {
 const char *base=lean_string_cstr(dir);Names l={.ok=1};
 for(size_t i=0;i<lean_array_size(stored);i++)collect(&l,base,lean_string_cstr(lean_array_get_core(stored,i)),0,0);
 for(size_t i=0;i<lean_array_size(deflated);i++)collect(&l,base,lean_string_cstr(lean_array_get_core(deflated,i)),8,0);
 char out_path[4096];FILE *out=NULL;unsigned char *central=NULL;size_t central_used=0,central_cap=0;unsigned long offset=0;const char *error="Cannot write spreadsheet ZIP archive.";
 if(!l.ok||!l.n){error="Cannot collect the spreadsheet parts.";goto done;}
 if(snprintf(out_path,sizeof(out_path),"%s/%s",base,lean_string_cstr(archive))>=(int)sizeof(out_path))goto done;
 out=fopen(out_path,"wb");if(!out)goto done;
 time_t now=time(NULL);struct tm *t=localtime(&now);unsigned dos_time=0,dos_date=(1<<5)|1;
 if(t&&t->tm_year>=80){dos_time=(t->tm_hour<<11)|(t->tm_min<<5)|(t->tm_sec/2);dos_date=((t->tm_year-80)<<9)|((t->tm_mon+1)<<5)|t->tm_mday;}
 for(size_t i=0;i<l.n;i++){
  char path[4096];snprintf(path,sizeof(path),"%s/%s",base,l.names[i]);
  FILE *in=fopen(path,"rb");if(!in)goto done;
  unsigned char *data=malloc(LIMIT+1);size_t size=data?fread(data,1,LIMIT+1,in):0;int bad=!data||ferror(in)||size>LIMIT;fclose(in);
  if(bad){free(data);error="Spreadsheet part is unreadable or too large.";goto done;}
  unsigned long crc=crc32(0L,data,(uInt)size);unsigned char *body=data;size_t body_size=size;unsigned char *packed=NULL;
  if(l.methods[i]==8){
   z_stream z={0};if(deflateInit2(&z,Z_DEFAULT_COMPRESSION,Z_DEFLATED,-15,8,Z_DEFAULT_STRATEGY)!=Z_OK){free(data);goto done;}
   size_t cap=deflateBound(&z,(uLong)size);packed=malloc(cap?cap:1);
   z.next_in=data;z.avail_in=(uInt)size;z.next_out=packed;z.avail_out=(uInt)cap;
   int status=packed?deflate(&z,Z_FINISH):Z_MEM_ERROR;body_size=z.total_out;deflateEnd(&z);
   if(status!=Z_STREAM_END){free(data);free(packed);goto done;}
   body=packed;
  }
  size_t name_length=strlen(l.names[i]);unsigned flags=0;
  for(const unsigned char *c=(const unsigned char*)l.names[i];*c;c++)if(*c>=128)flags=0x0800;
  unsigned char header[30];
  put32(header,0x04034b50);put16(header+4,20);put16(header+6,flags);put16(header+8,l.methods[i]);put16(header+10,dos_time);put16(header+12,dos_date);
  put32(header+14,crc);put32(header+18,(unsigned long)body_size);put32(header+22,(unsigned long)size);put16(header+26,(unsigned)name_length);put16(header+28,0);
  int written=fwrite(header,1,30,out)==30&&fwrite(l.names[i],1,name_length,out)==name_length&&fwrite(body,1,body_size,out)==body_size;
  free(data);free(packed);
  if(!written)goto done;
  if(central_used+46+name_length>central_cap){size_t c=(central_used+46+name_length)*2;unsigned char *p=realloc(central,c);if(!p)goto done;central=p;central_cap=c;}
  unsigned char *e=central+central_used;
  put32(e,0x02014b50);put16(e+4,(3<<8)|20);put16(e+6,20);put16(e+8,flags);put16(e+10,l.methods[i]);put16(e+12,dos_time);put16(e+14,dos_date);
  put32(e+16,crc);put32(e+20,(unsigned long)body_size);put32(e+24,(unsigned long)size);put16(e+28,(unsigned)name_length);put16(e+30,0);put16(e+32,0);
  put16(e+34,0);put16(e+36,0);put32(e+38,0100644UL<<16);put32(e+42,offset);memcpy(e+46,l.names[i],name_length);
  central_used+=46+name_length;offset+=30+name_length+body_size;
  if(offset>0x7fffffffUL){error="Spreadsheet ZIP archive is too large.";goto done;}
 }
 unsigned char end[22];
 put32(end,0x06054b50);put16(end+4,0);put16(end+6,0);put16(end+8,(unsigned)l.n);put16(end+10,(unsigned)l.n);put32(end+12,(unsigned long)central_used);put32(end+16,offset);put16(end+20,0);
 if(fwrite(central,1,central_used,out)!=central_used||fwrite(end,1,22,out)!=22)goto done;
 if(fclose(out)){out=NULL;goto done;}
 out=NULL;error=NULL;
done:
 if(out)fclose(out);
 free(central);
 for(size_t i=0;i<l.n;i++)free(l.names[i]);
 free(l.names);free(l.methods);
 return error?bad(error):lean_io_result_mk_ok(lean_box(0));
}
