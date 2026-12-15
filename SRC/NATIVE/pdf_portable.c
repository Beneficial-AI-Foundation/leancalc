/* PDF export for Linux and Windows (macOS draws with AppKit in pdf_bridge.m).
   Same input and page layout as pdf_bridge.m: the JSON description from
   FileFormats.pdfDescription ({title, rows: [[{text, style}]], columns}), US Letter
   landscape pages, columns split across pages, cell fills, borders, fonts and colors.
   Text uses the standard PDF fonts: Helvetica, Times and Courier for the Latin alphabets,
   including Central European letters, and common punctuation; Symbol for the Greek letters
   without accents and for mathematical signs. A sheet with any other character (Cyrillic,
   Chinese, emoji, ...) is refused with a message that names the cell; nothing is replaced
   silently.
   Not part of the proved Lean model. */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---- A small JSON reader for the description (objects, arrays, strings, numbers, literals). */
enum {J_NULL, J_BOOL, J_NUM, J_STR, J_ARR, J_OBJ};
typedef struct Json {
    int type; double num; char *str;            /* J_STR: UTF-8; J_BOOL: num */
    struct Json **items; char **keys; size_t n; /* J_ARR, J_OBJ (keys only for objects) */
} Json;
typedef struct { const char *s; size_t i, n; int depth, ok; } Reader;
static void json_free(Json *j) {
    if (!j) return;
    for (size_t k = 0; k < j->n; k++) { json_free(j->items[k]); if (j->keys) free(j->keys[k]); }
    free(j->items); free(j->keys); free(j->str); free(j);
}
static void skip(Reader *r) { while (r->i < r->n && strchr(" \t\r\n", r->s[r->i])) r->i++; }
static void utf8(char **out, size_t *len, unsigned cp) {
    char *p = *out + *len;
    if (cp < 0x80) { p[0] = (char)cp; *len += 1; }
    else if (cp < 0x800) { p[0] = (char)(0xC0 | cp >> 6); p[1] = (char)(0x80 | (cp & 63)); *len += 2; }
    else if (cp < 0x10000) { p[0] = (char)(0xE0 | cp >> 12); p[1] = (char)(0x80 | ((cp >> 6) & 63)); p[2] = (char)(0x80 | (cp & 63)); *len += 3; }
    else { p[0] = (char)(0xF0 | cp >> 18); p[1] = (char)(0x80 | ((cp >> 12) & 63)); p[2] = (char)(0x80 | ((cp >> 6) & 63)); p[3] = (char)(0x80 | (cp & 63)); *len += 4; }
}
static int hex4(Reader *r, unsigned *v) {
    if (r->i + 4 > r->n) return 0;
    *v = 0;
    for (int k = 0; k < 4; k++) {
        char c = r->s[r->i++]; *v <<= 4;
        if (c >= '0' && c <= '9') *v |= (unsigned)(c - '0');
        else if (c >= 'a' && c <= 'f') *v |= (unsigned)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') *v |= (unsigned)(c - 'A' + 10);
        else return 0;
    }
    return 1;
}
static char *read_string(Reader *r) {
    if (r->i >= r->n || r->s[r->i] != '"') { r->ok = 0; return NULL; }
    r->i++;
    size_t start = r->i, len = 0;
    char *out = malloc(4 * (r->n - start) + 1);   /* \uXXXX never grows; surrogate pairs give 4 bytes for 12 */
    if (!out) { r->ok = 0; return NULL; }
    while (r->i < r->n && r->s[r->i] != '"') {
        char c = r->s[r->i++];
        if (c != '\\') { out[len++] = c; continue; }
        if (r->i >= r->n) break;
        c = r->s[r->i++];
        unsigned cp;
        switch (c) {
        case 'n': out[len++] = '\n'; break;
        case 't': out[len++] = '\t'; break;
        case 'r': out[len++] = '\r'; break;
        case 'b': out[len++] = '\b'; break;
        case 'f': out[len++] = '\f'; break;
        case 'u':
            if (!hex4(r, &cp)) { r->ok = 0; free(out); return NULL; }
            if (cp >= 0xD800 && cp < 0xDC00 && r->i + 1 < r->n && r->s[r->i] == '\\' && r->s[r->i+1] == 'u') {
                unsigned low; r->i += 2;
                if (!hex4(r, &low)) { r->ok = 0; free(out); return NULL; }
                cp = 0x10000 + ((cp - 0xD800) << 10) + (low - 0xDC00);
            }
            utf8(&out, &len, cp);
            break;
        default: out[len++] = c;
        }
    }
    if (r->i >= r->n) { r->ok = 0; free(out); return NULL; }
    r->i++;
    out[len] = 0;
    return out;
}
static Json *read_value(Reader *r) {
    skip(r);
    if (!r->ok || r->i >= r->n || ++r->depth > 32) { r->ok = 0; return NULL; }
    Json *j = calloc(1, sizeof(Json));
    if (!j) { r->ok = 0; return NULL; }
    char c = r->s[r->i];
    if (c == '{' || c == '[') {
        j->type = c == '{' ? J_OBJ : J_ARR;
        char close = c == '{' ? '}' : ']';
        r->i++; skip(r);
        size_t cap = 0;
        if (r->i < r->n && r->s[r->i] == close) r->i++;
        else for (;;) {
            if (j->n == cap) {
                cap = cap ? cap * 2 : 8;
                Json **items = realloc(j->items, cap * sizeof(Json *));
                if (items) j->items = items;
                if (j->type == J_OBJ) { char **keys = realloc(j->keys, cap * sizeof(char *)); if (keys) j->keys = keys; else items = NULL; }
                if (!items) { r->ok = 0; break; }
            }
            char *key = NULL;
            if (j->type == J_OBJ) {
                skip(r); key = read_string(r); skip(r);
                if (!r->ok || r->i >= r->n || r->s[r->i] != ':') { free(key); r->ok = 0; break; }
                r->i++;
            }
            Json *v = read_value(r);
            if (!r->ok) { free(key); json_free(v); break; }
            if (j->type == J_OBJ) j->keys[j->n] = key;
            j->items[j->n++] = v;
            skip(r);
            if (r->i < r->n && r->s[r->i] == ',') { r->i++; continue; }
            if (r->i < r->n && r->s[r->i] == close) { r->i++; break; }
            r->ok = 0; break;
        }
    } else if (c == '"') {
        j->type = J_STR; j->str = read_string(r);
    } else if (!strncmp(r->s + r->i, "true", 4)) { j->type = J_BOOL; j->num = 1; r->i += 4; }
    else if (!strncmp(r->s + r->i, "false", 5)) { j->type = J_BOOL; r->i += 5; }
    else if (!strncmp(r->s + r->i, "null", 4)) { j->type = J_NULL; r->i += 4; }
    else {
        char *end; j->type = J_NUM; j->num = strtod(r->s + r->i, &end);
        if (end == r->s + r->i) r->ok = 0; else r->i = (size_t)(end - r->s);
    }
    r->depth--;
    return j;
}
static Json *member(const Json *o, const char *key) {
    if (!o || o->type != J_OBJ) return NULL;
    for (size_t k = 0; k < o->n; k++) if (!strcmp(o->keys[k], key)) return o->items[k];
    return NULL;
}
static const char *text_of(const Json *o, const char *key, const char *fallback) {
    Json *v = member(o, key); return v && v->type == J_STR ? v->str : fallback;
}
static double number_of(const Json *o, const char *key, double fallback) {
    Json *v = member(o, key); return v && (v->type == J_NUM || v->type == J_BOOL) ? v->num : fallback;
}
static int flag_of(const Json *o, const char *key) { Json *v = member(o, key); return v && v->type == J_BOOL && v->num != 0; }

/* ---- Output buffer. */
typedef struct { char *s; size_t n, cap; int ok; } Out;
static void put(Out *o, const char *s, size_t n) {
    if (!o->ok) return;
    if (o->n + n + 1 > o->cap) {
        size_t cap = (o->n + n + 1) * 2; char *p = realloc(o->s, cap);
        if (!p) { o->ok = 0; return; }
        o->s = p; o->cap = cap;
    }
    memcpy(o->s + o->n, s, n); o->n += n; o->s[o->n] = 0;
}
static void puts_(Out *o, const char *s) { put(o, s, strlen(s)); }
static void putf(Out *o, const char *format, ...) __attribute__((format(printf, 2, 3)));
#include <stdarg.h>
static void putf(Out *o, const char *format, ...) {
    char buffer[512]; va_list args; va_start(args, format);
    int n = vsnprintf(buffer, sizeof(buffer), format, args); va_end(args);
    if (n < 0 || n >= (int)sizeof(buffer)) { o->ok = 0; return; }
    put(o, buffer, (size_t)n);
}

/* UTF-8 to a WinAnsi (cp1252) PDF string literal, escaped. */
static unsigned next_codepoint(const unsigned char **p) {
    const unsigned char *s = *p; unsigned cp;
    if (s[0] < 0x80) { cp = s[0]; *p += 1; }
    else if ((s[0] & 0xE0) == 0xC0 && s[1]) { cp = ((s[0] & 31u) << 6) | (s[1] & 63u); *p += 2; }
    else if ((s[0] & 0xF0) == 0xE0 && s[1] && s[2]) { cp = ((s[0] & 15u) << 12) | ((s[1] & 63u) << 6) | (s[2] & 63u); *p += 3; }
    else if ((s[0] & 0xF8) == 0xF0 && s[1] && s[2] && s[3]) { cp = ((s[0] & 7u) << 18) | ((s[1] & 63u) << 12) | ((s[2] & 63u) << 6) | (s[3] & 63u); *p += 4; }
    else { cp = '?'; *p += 1; }
    return cp;
}
/* The Latin glyphs every standard PDF font has beyond WinAnsi. They are reached through
   a second copy of each font whose encoding lists them by name from code 33 on. */
static const struct { unsigned cp; const char *glyph; } LATIN[] = {
    {0x0100,"Amacron"},{0x0101,"amacron"},{0x0102,"Abreve"},{0x0103,"abreve"},{0x0104,"Aogonek"},{0x0105,"aogonek"},
    {0x0106,"Cacute"},{0x0107,"cacute"},{0x010C,"Ccaron"},{0x010D,"ccaron"},{0x010E,"Dcaron"},{0x010F,"dcaron"},
    {0x0110,"Dcroat"},{0x0111,"dcroat"},{0x0112,"Emacron"},{0x0113,"emacron"},{0x0116,"Edotaccent"},{0x0117,"edotaccent"},
    {0x0118,"Eogonek"},{0x0119,"eogonek"},{0x011A,"Ecaron"},{0x011B,"ecaron"},{0x011E,"Gbreve"},{0x011F,"gbreve"},
    {0x0122,"Gcommaaccent"},{0x0123,"gcommaaccent"},{0x012A,"Imacron"},{0x012B,"imacron"},{0x012E,"Iogonek"},{0x012F,"iogonek"},
    {0x0130,"Idotaccent"},{0x0131,"dotlessi"},{0x0136,"Kcommaaccent"},{0x0137,"kcommaaccent"},{0x0139,"Lacute"},{0x013A,"lacute"},
    {0x013B,"Lcommaaccent"},{0x013C,"lcommaaccent"},{0x013D,"Lcaron"},{0x013E,"lcaron"},{0x0141,"Lslash"},{0x0142,"lslash"},
    {0x0143,"Nacute"},{0x0144,"nacute"},{0x0145,"Ncommaaccent"},{0x0146,"ncommaaccent"},{0x0147,"Ncaron"},{0x0148,"ncaron"},
    {0x014C,"Omacron"},{0x014D,"omacron"},{0x0150,"Ohungarumlaut"},{0x0151,"ohungarumlaut"},{0x0154,"Racute"},{0x0155,"racute"},
    {0x0156,"Rcommaaccent"},{0x0157,"rcommaaccent"},{0x0158,"Rcaron"},{0x0159,"rcaron"},{0x015A,"Sacute"},{0x015B,"sacute"},
    {0x015E,"Scedilla"},{0x015F,"scedilla"},{0x0162,"Tcommaaccent"},{0x0163,"tcommaaccent"},{0x0164,"Tcaron"},{0x0165,"tcaron"},
    {0x016A,"Umacron"},{0x016B,"umacron"},{0x016E,"Uring"},{0x016F,"uring"},{0x0170,"Uhungarumlaut"},{0x0171,"uhungarumlaut"},
    {0x0172,"Uogonek"},{0x0173,"uogonek"},{0x0179,"Zacute"},{0x017A,"zacute"},{0x017B,"Zdotaccent"},{0x017C,"zdotaccent"},
    {0x0218,"Scommaaccent"},{0x0219,"scommaaccent"},{0x2212,"minus"},{0x2260,"notequal"},{0x2264,"lessequal"},{0x2265,"greaterequal"}};
/* Character and code in the Symbol font's own encoding. */
static const struct { unsigned short cp; unsigned char code; } SYMBOL[] = {
    {0x0391,0x41},{0x0392,0x42},{0x0393,0x47},{0x0394,0x44},{0x0395,0x45},{0x0396,0x5A},{0x0397,0x48},{0x0398,0x51},{0x0399,0x49},{0x039A,0x4B},
    {0x039B,0x4C},{0x039C,0x4D},{0x039D,0x4E},{0x039E,0x58},{0x039F,0x4F},{0x03A0,0x50},{0x03A1,0x52},{0x03A3,0x53},{0x03A4,0x54},{0x03A5,0x55},
    {0x03A6,0x46},{0x03A7,0x43},{0x03A8,0x59},{0x03A9,0x57},{0x03B1,0x61},{0x03B2,0x62},{0x03B3,0x67},{0x03B4,0x64},{0x03B5,0x65},{0x03B6,0x7A},
    {0x03B7,0x68},{0x03B8,0x71},{0x03B9,0x69},{0x03BA,0x6B},{0x03BB,0x6C},{0x03BC,0x6D},{0x03BD,0x6E},{0x03BE,0x78},{0x03BF,0x6F},{0x03C0,0x70},
    {0x03C1,0x72},{0x03C2,0x56},{0x03C3,0x73},{0x03C4,0x74},{0x03C5,0x75},{0x03C6,0x66},{0x03C7,0x63},{0x03C8,0x79},{0x03C9,0x77},{0x03D1,0x4A},
    {0x03D5,0x6A},{0x03D6,0x76},{0x2032,0xA2},{0x2033,0xB2},{0x2044,0xA4},{0x2126,0x57},{0x2135,0xC0},{0x2190,0xAC},{0x2191,0xAD},{0x2192,0xAE},
    {0x2193,0xAF},{0x2194,0xAB},{0x21D0,0xDC},{0x21D1,0xDD},{0x21D2,0xDE},{0x21D3,0xDF},{0x21D4,0xDB},{0x2200,0x22},{0x2202,0xB6},{0x2203,0x24},
    {0x2205,0xC6},{0x2206,0x44},{0x2207,0xD1},{0x2208,0xCE},{0x2209,0xCF},{0x220B,0x27},{0x220F,0xD5},{0x2211,0xE5},{0x2217,0x2A},{0x221A,0xD6},
    {0x221D,0xB5},{0x221E,0xA5},{0x2220,0xD0},{0x2227,0xD9},{0x2228,0xDA},{0x2229,0xC7},{0x222A,0xC8},{0x222B,0xF2},{0x2234,0x5C},{0x223C,0x7E},
    {0x2245,0x40},{0x2248,0xBB},{0x2261,0xBA},{0x2282,0xCC},{0x2283,0xC9},{0x2284,0xCB},{0x2286,0xCD},{0x2287,0xCA},{0x2295,0xC5},{0x2297,0xC4},
    {0x22A5,0x5E},{0x22C5,0xD7},{0x25CA,0xE0},{0x2660,0xAA},{0x2663,0xA7},{0x2665,0xA9},{0x2666,0xA8}};
enum {SYMBOL_COUNT = sizeof(SYMBOL) / sizeof(SYMBOL[0]), LATIN_COUNT = sizeof(LATIN) / sizeof(LATIN[0]), LATIN_FIRST = 33, SKIP = -2, NO_GLYPH = -1, SECOND = 256, GREEK = 512};
/* Byte that shows a character: 0-255 in the WinAnsi fonts, SECOND + byte in their second
   copies, GREEK + byte in Symbol, SKIP for characters with no appearance, NO_GLYPH when no standard font has it. */
static int glyph_code(unsigned cp) {
    static const unsigned high[32] = {0x20AC,0,0x201A,0x0192,0x201E,0x2026,0x2020,0x2021,0x02C6,0x2030,0x0160,0x2039,0x0152,0,0x017D,0,
                                      0,0x2018,0x2019,0x201C,0x201D,0x2022,0x2013,0x2014,0x02DC,0x2122,0x0161,0x203A,0x0153,0,0x017E,0x0178};
    if ((cp >= 0x20 && cp < 0x7F) || (cp >= 0xA0 && cp <= 0xFF)) return (int)cp;
    for (int k = 0; k < 32; k++) if (high[k] && high[k] == cp) return 0x80 + k;
    for (int k = 0; k < LATIN_COUNT; k++) if (LATIN[k].cp == cp) return SECOND + LATIN_FIRST + k;
    for (int k = 0; k < SYMBOL_COUNT; k++) if (SYMBOL[k].cp == cp) return GREEK + SYMBOL[k].code;
    if (cp < 0x20 || (cp >= 0x2000 && cp <= 0x200A) || cp == 0x202F) return ' ';   /* tabs and typographic spaces */
    if (cp == 0x2010 || cp == 0x2011) return '-';
    if ((cp >= 0x200B && cp <= 0x200F) || cp == 0x2060 || cp == 0xFEFF) return SKIP;
    return NO_GLYPH;
}
/* First character on the drawn line of `text` that no standard font has, or 0. */
static unsigned missing_glyph(const char *text) {
    for (const unsigned char *p = (const unsigned char *)text; *p && *p != '\n' && *p != '\r';) {
        unsigned cp = next_codepoint(&p);
        if (glyph_code(cp) == NO_GLYPH) return cp;
    }
    return 0;
}
/* Helvetica advance widths (1/1000 em) for 32..126; other bytes use 556. */
static const short helvetica[95] = {
    278,278,355,556,556,889,667,191,333,333,389,584,278,333,278,278,556,556,556,556,556,556,556,556,556,556,
    278,278,584,584,584,556,1015,667,667,722,722,667,611,778,722,278,500,667,556,833,722,778,667,778,722,667,
    611,722,667,944,667,667,611,278,278,278,469,556,333,556,556,500,556,556,278,556,556,222,222,500,222,833,
    556,556,556,556,333,500,278,556,500,722,500,500,500,334,260,334,584};
static double text_width(const char *text, double size, int courier) {
    double units = 0;
    for (const unsigned char *p = (const unsigned char *)text; *p && *p != '\n' && *p != '\r';) {
        int c = glyph_code(next_codepoint(&p));
        if (c >= 0) units += courier ? 600 : (c >= 32 && c < 127 ? helvetica[c - 32] : 556);
    }
    return units * size / 1000;
}
static void put_byte(Out *o, int c) {
    if (c == '(' || c == ')' || c == '\\') { char e[2] = {'\\', (char)c}; put(o, e, 2); }
    else if (c >= 32 && c < 127) { char e = (char)c; put(o, &e, 1); }
    else putf(o, "\\%03o", c);
}
/* The document title: a PDF text string (UTF-16BE with a byte order mark). */
static void put_title(Out *o, const char *text) {
    puts_(o, "<FEFF");
    for (const unsigned char *p = (const unsigned char *)text; *p;) {
        unsigned cp = next_codepoint(&p);
        if (cp >= 0x10000) { cp -= 0x10000; putf(o, "%04X%04X", 0xD800 + (cp >> 10), 0xDC00 + (cp & 0x3FF)); }
        else putf(o, "%04X", cp);
    }
    puts_(o, ">");
}
static void color_of(const char *hex, const char *fallback, double rgb[3]) {
    const char *s = hex && strlen(hex) == 7 && hex[0] == '#' ? hex : fallback;
    char *end; unsigned long n = strtoul(s + 1, &end, 16);
    if (*end || strlen(s) != 7) n = 0x202124;
    rgb[0] = ((n >> 16) & 255) / 255.0; rgb[1] = ((n >> 8) & 255) / 255.0; rgb[2] = (n & 255) / 255.0;
}
/* Font resource number: 1-4 Helvetica, 5-8 Times, 9-12 Courier (regular, bold, italic, bold italic). */
enum {FONT_COUNT = 12, SYMBOL_FONT = 2 * FONT_COUNT + 1};
static const char *FONT_NAMES[FONT_COUNT] = {"Helvetica","Helvetica-Bold","Helvetica-Oblique","Helvetica-BoldOblique",
    "Times-Roman","Times-Bold","Times-Italic","Times-BoldItalic","Courier","Courier-Bold","Courier-Oblique","Courier-BoldOblique"};
static int font_of(const Json *style) {
    const char *family = text_of(style, "fontFamily", "Helvetica");
    int base = 0;
    if (strstr(family, "Times") || strstr(family, "Georgia") || strstr(family, "Serif") || strstr(family, "serif")) base = 4;
    if (strstr(family, "Menlo") || strstr(family, "Courier") || strstr(family, "Mono") || strstr(family, "mono") || strstr(family, "Consolas")) base = 8;
    return base + (flag_of(style, "bold") ? 1 : 0) + (flag_of(style, "italic") ? 2 : 0) + 1;
}
/* One line of text, like the macOS export. The font changes to its second copy or to
   Symbol and back as the characters need. */
static void text_at(Out *o, int font, double size, double x, double y, const char *text) {
    int set = 0;
    putf(o, "BT /F%d %.2f Tf %.2f %.2f Td (", font, size, x, y);
    for (const unsigned char *p = (const unsigned char *)text; *p && *p != '\n' && *p != '\r';) {
        int c = glyph_code(next_codepoint(&p));
        if (c < 0) continue;                       /* unsupported text was refused before drawing */
        if (c != ' ' && c / SECOND != set) {       /* every font has the space */
            set = c / SECOND;
            putf(o, ") Tj /F%d %.2f Tf (", set == 2 ? SYMBOL_FONT : font + set * FONT_COUNT, size);
        }
        put_byte(o, c & 255);
    }
    puts_(o, ") Tj ET\n");
}
/* Text size of a cell in points. */
static double size_of(const Json *style) {
    double size = number_of(style, "fontSize", 13);
    return (size < 6 ? 6 : size > 96 ? 96 : size) * 0.75;
}
/* Baseline of the first text line of a cell whose box ends at `top`. */
static double baseline_of(const Json *style, double top) { return top - 3 - size_of(style) * 0.9; }

static lean_object *pdf_error(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}
/* Refusal naming the place and the first character the standard fonts cannot show. */
static lean_object *glyph_error(unsigned cp, int row, int column) {
    char character[5] = "", place[32] = "The sheet name", message[320];
    size_t n = 0; char *p = character;
    utf8(&p, &n, cp); character[n] = 0;
    if (row >= 0) snprintf(place, sizeof(place), "Cell %c%d", 'A' + column, row + 1);
    snprintf(message, sizeof(message), "%s contains \"%s\" (U+%04X). On this system PDF export can write Latin and unaccented Greek text only. "
             "Nothing was saved. Use Export HTML and print it to PDF from a browser.", place, character, cp);
    return pdf_error(message);
}
lean_object *calc_pdf_bytes(b_lean_obj_arg description) {
    Reader r = {lean_string_cstr(description), 0, lean_string_size(description) - 1, 0, 1};
    Json *value = read_value(&r);
    if (!r.ok || !value || value->type != J_OBJ) { json_free(value); return pdf_error("Invalid PDF description."); }
    Json *rows = member(value, "rows");
    if (!rows || rows->type != J_ARR || rows->n > 1000) { json_free(value); return pdf_error("Invalid PDF rows."); }
    size_t count = 1;
    for (size_t i = 0; i < rows->n; i++) {
        Json *row = rows->items[i];
        if (row->type != J_ARR || row->n > 26) { json_free(value); return pdf_error("Invalid PDF columns."); }
        if (row->n > count) count = row->n;
        for (size_t c = 0; c < row->n; c++) {
            Json *cell = row->items[c], *text = member(cell, "text"), *style = member(cell, "style");
            if (cell->type != J_OBJ || !text || text->type != J_STR || !style || style->type != J_OBJ) {
                json_free(value); return pdf_error("Invalid PDF cell.");
            }
            unsigned cp = missing_glyph(text->str);
            if (cp) { json_free(value); return glyph_error(cp, (int)i, (int)c); }
        }
    }
    double widths[26];
    for (int i = 0; i < 26; i++) widths[i] = 79;
    Json *columns = member(value, "columns");
    if (columns && columns->type == J_ARR)
        for (size_t k = 0; k < columns->n; k++) {
            Json *c = columns->items[k];
            if (c->type != J_OBJ) continue;
            double index = number_of(c, "column", -1), width = number_of(c, "width", 0) * 0.75;
            if (index >= 0 && index < 26) widths[(int)index] = width < 27 ? 27 : width > 450 ? 450 : width;
        }
    const char *title = text_of(value, "title", "Spreadsheet");
    unsigned missing = missing_glyph(title);
    if (missing) { json_free(value); return glyph_error(missing, -1, -1); }

    /* Page content streams first; objects are numbered after the fixed ones. */
    Out pages[512]; size_t page_count = 0; int ok = 1;
    for (size_t first = 0; first < count && ok;) {
        size_t end = first; double total = 30;
        while (end < count && (end == first || total + widths[end] <= 720)) total += widths[end++];
        size_t row = 0;
        do {
            if (page_count == 512) { ok = 0; break; }
            Out *o = &pages[page_count++]; *o = (Out){NULL, 0, 0, 1};
            text_at(o, 2, 16, 36, 578, title);
            char label[32]; snprintf(label, sizeof(label), "Page %zu", page_count);
            text_at(o, 1, 9, 36, 20, label);
            double y = 546, x = 66;
            for (size_t c = first; c < end; c++) {
                char letter[2] = {(char)('A' + c), 0};
                text_at(o, 2, 10, x + 4, y + 3, letter);
                x += widths[c];
            }
            y -= 8;
            do {
                Json *cells = row < rows->n ? rows->items[row] : NULL;
                double height = 22;
                for (size_t c = first; cells && c < end && c < cells->n; c++) {
                    double h = number_of(member(cells->items[c], "style"), "fontSize", 0) * 1.5 + 8;
                    if (h > 160) h = 160;
                    if (h > height) height = h;
                }
                if (y - height < 40) break;
                y -= height; x = 66;
                snprintf(label, sizeof(label), "%zu", row + 1);
                puts_(o, "0 g\n");
                /* The row number shares a baseline with the first line of the row's first cell. */
                text_at(o, 1, 9, 36, baseline_of(cells && first < cells->n ? member(cells->items[first], "style") : NULL, y + height), label);
                for (size_t c = first; c < end; c++) {
                    Json *cell = cells && c < cells->n ? cells->items[c] : NULL;
                    Json *style = member(cell, "style");
                    const char *text = cell ? text_of(cell, "text", "") : "";
                    double bg[3], fg[3], w = widths[c];
                    color_of(text_of(style, "background", NULL), "#ffffff", bg);
                    color_of(text_of(style, "foreground", NULL), "#202124", fg);
                    puts_(o, "q\n");
                    putf(o, "%.3f %.3f %.3f rg %.2f %.2f %.2f %.2f re f\n", bg[0], bg[1], bg[2], x, y, w, height);
                    putf(o, "0.820 0.820 0.820 RG 1 w %.2f %.2f %.2f %.2f re S\n", x, y, w, height);
                    if (*text) {
                        double size = size_of(style), baseline = baseline_of(style, y + height), tx = x + 4;
                        int font = font_of(style);
                        putf(o, "q %.2f %.2f %.2f %.2f re W n %.3f %.3f %.3f rg %.3f %.3f %.3f RG\n",
                             x + 3, y + 2, w - 6, height - 4, fg[0], fg[1], fg[2], fg[0], fg[1], fg[2]);
                        text_at(o, font, size, tx, baseline, text);
                        double tw = text_width(text, size, font >= 9);
                        if (tw > w - 8) tw = w - 8;
                        if (flag_of(style, "underline"))
                            putf(o, "%.2f w %.2f %.2f m %.2f %.2f l S\n", size / 16, tx, baseline - size * 0.12, tx + tw, baseline - size * 0.12);
                        if (flag_of(style, "strike"))
                            putf(o, "%.2f w %.2f %.2f m %.2f %.2f l S\n", size / 16, tx, baseline + size * 0.3, tx + tw, baseline + size * 0.3);
                        puts_(o, "Q\n");
                    }
                    puts_(o, "Q\n");
                    x += w;
                }
                row++;
            } while (row < rows->n);
            if (!o->ok) ok = 0;
        } while (row < rows->n && ok);
        first = end;
    }
    /* Objects: 1 catalog, 2 page tree, 3 info, 4-15 fonts, 16-27 their second copies,
       28 Symbol, 29 the second copies' encoding, then page and content pairs. */
    enum {FIRST_PAGE = 4 + SYMBOL_FONT + 1};
    Out pdf = {NULL, 0, 0, 1};
    size_t objects = FIRST_PAGE - 1 + 2 * page_count, *offsets = calloc(objects + 1, sizeof(size_t));
    if (!offsets) ok = 0;
    if (ok) {
        puts_(&pdf, "%PDF-1.4\n%\xE2\xE3\xCF\xD3\n");
        offsets[1] = pdf.n; puts_(&pdf, "1 0 obj << /Type /Catalog /Pages 2 0 R >> endobj\n");
        offsets[2] = pdf.n; putf(&pdf, "2 0 obj << /Type /Pages /Count %zu /Kids [", page_count);
        for (size_t p = 0; p < page_count; p++) putf(&pdf, " %zu 0 R", FIRST_PAGE + 2 * p);
        puts_(&pdf, " ] >> endobj\n");
        offsets[3] = pdf.n; puts_(&pdf, "3 0 obj << /Title "); put_title(&pdf, title); puts_(&pdf, " /Creator (LeanCalc) >> endobj\n");
        for (int f = 0; f < 2 * FONT_COUNT; f++) {
            offsets[4 + f] = pdf.n;
            putf(&pdf, "%d 0 obj << /Type /Font /Subtype /Type1 /BaseFont /%s /Encoding ", 4 + f, FONT_NAMES[f % FONT_COUNT]);
            if (f < FONT_COUNT) puts_(&pdf, "/WinAnsiEncoding >> endobj\n");
            else putf(&pdf, "%d 0 R >> endobj\n", FIRST_PAGE - 1);
        }
        offsets[FIRST_PAGE - 2] = pdf.n;
        putf(&pdf, "%d 0 obj << /Type /Font /Subtype /Type1 /BaseFont /Symbol >> endobj\n", FIRST_PAGE - 2);
        offsets[FIRST_PAGE - 1] = pdf.n;
        putf(&pdf, "%d 0 obj << /Type /Encoding /BaseEncoding /WinAnsiEncoding /Differences [ %d", FIRST_PAGE - 1, LATIN_FIRST);
        for (int k = 0; k < LATIN_COUNT; k++) putf(&pdf, " /%s", LATIN[k].glyph);
        puts_(&pdf, " ] >> endobj\n");
        for (size_t p = 0; p < page_count; p++) {
            offsets[FIRST_PAGE + 2 * p] = pdf.n;
            putf(&pdf, "%zu 0 obj << /Type /Page /Parent 2 0 R /MediaBox [0 0 792 612] /Contents %zu 0 R /Resources << /Font <<", FIRST_PAGE + 2 * p, FIRST_PAGE + 1 + 2 * p);
            for (int f = 0; f < SYMBOL_FONT; f++) putf(&pdf, " /F%d %d 0 R", f + 1, 4 + f);
            puts_(&pdf, " >> >> >> endobj\n");
            offsets[FIRST_PAGE + 1 + 2 * p] = pdf.n;
            putf(&pdf, "%zu 0 obj << /Length %zu >> stream\n", FIRST_PAGE + 1 + 2 * p, pages[p].n);
            put(&pdf, pages[p].s ? pages[p].s : "", pages[p].n);
            puts_(&pdf, "\nendstream endobj\n");
        }
        size_t xref = pdf.n;
        putf(&pdf, "xref\n0 %zu\n0000000000 65535 f \n", objects + 1);
        for (size_t k = 1; k <= objects; k++) putf(&pdf, "%010zu 00000 n \n", offsets[k]);
        putf(&pdf, "trailer << /Size %zu /Root 1 0 R /Info 3 0 R >>\nstartxref\n%zu\n%%%%EOF\n", objects + 1, xref);
        ok = pdf.ok;
    }
    for (size_t p = 0; p < page_count; p++) free(pages[p].s);
    free(offsets);
    json_free(value);
    if (!ok) { free(pdf.s); return pdf_error("PDF export failed."); }
    lean_object *bytes = lean_alloc_sarray(1, pdf.n, pdf.n);
    memcpy(lean_sarray_cptr(bytes), pdf.s, pdf.n);
    free(pdf.s);
    return lean_io_result_mk_ok(bytes);
}
