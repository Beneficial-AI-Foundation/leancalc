#import <AppKit/AppKit.h>
#import <CoreGraphics/CoreGraphics.h>
#include <lean/lean.h>

static lean_object *pdfError(NSString *message) {
 return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message.UTF8String ?: "PDF export failed.")));
}
static NSString *stringValue(id value, NSString *fallback) { return [value isKindOfClass:NSString.class] ? value : fallback; }
static NSColor *hexColor(id value, NSString *fallback) {
 NSString *s=stringValue(value,fallback); unsigned n=0;
 if(s.length!=7 || ![[NSScanner scannerWithString:[s substringFromIndex:1]] scanHexInt:&n])n=0x202124;
 return [NSColor colorWithSRGBRed:((n>>16)&255)/255.0 green:((n>>8)&255)/255.0 blue:(n&255)/255.0 alpha:1];
}
static NSDictionary *attributes(NSDictionary *style) {
 NSString *family=stringValue(style[@"fontFamily"],@"Helvetica");
 double size=[style[@"fontSize"] respondsToSelector:@selector(doubleValue)] ? [style[@"fontSize"] doubleValue] : 13;
 size=MAX(6,MIN(96,size))*0.75;
 NSFont *font=[NSFont fontWithName:family size:size] ?: [NSFont systemFontOfSize:size];
 NSFontTraitMask traits=([style[@"bold"] boolValue]?NSBoldFontMask:0)|([style[@"italic"] boolValue]?NSItalicFontMask:0);
 font=[[NSFontManager sharedFontManager] convertFont:font toHaveTrait:traits] ?: font;
 NSMutableParagraphStyle *paragraph=[[NSMutableParagraphStyle new] autorelease];
 paragraph.lineBreakMode=NSLineBreakByTruncatingTail;
 return @{NSFontAttributeName:font,NSForegroundColorAttributeName:hexColor(style[@"foreground"],@"#202124"),NSParagraphStyleAttributeName:paragraph,
 NSUnderlineStyleAttributeName:@([style[@"underline"] boolValue]?NSUnderlineStyleSingle:0),NSStrikethroughStyleAttributeName:@([style[@"strike"] boolValue]?NSUnderlineStyleSingle:0)};
}
lean_object *calc_pdf_bytes(lean_object *description) {
 @autoreleasepool { @try {
  NSData *input=[NSData dataWithBytes:lean_string_cstr(description) length:lean_string_size(description)-1];
  id value=[NSJSONSerialization JSONObjectWithData:input options:0 error:NULL];
  if(![value isKindOfClass:NSDictionary.class])return pdfError(@"Invalid PDF description.");
  NSArray *rows=value[@"rows"]; if(![rows isKindOfClass:NSArray.class] || rows.count>1000)return pdfError(@"Invalid PDF rows.");
  NSUInteger count=1;
  for(id row in rows){if(![row isKindOfClass:NSArray.class] || [row count]>26)return pdfError(@"Invalid PDF columns.");count=MAX(count,[row count]);
   for(id cell in row){if(![cell isKindOfClass:NSDictionary.class] || ![cell[@"text"] isKindOfClass:NSString.class] || ![cell[@"style"] isKindOfClass:NSDictionary.class])return pdfError(@"Invalid PDF cell.");}}
  double widths[26];for(NSUInteger i=0;i<26;i++)widths[i]=79;
  id cols=value[@"columns"];
  if([cols isKindOfClass:NSArray.class])for(id c in cols)if([c isKindOfClass:NSDictionary.class]){NSInteger index=[c[@"column"] integerValue];if(index>=0 && index<26)widths[index]=MAX(27,MIN(450,[c[@"width"] doubleValue]*0.75));}
  NSMutableData *data=[NSMutableData data];CGDataConsumerRef consumer=CGDataConsumerCreateWithCFData((__bridge CFMutableDataRef)data);
  CGRect media=CGRectMake(0,0,792,612);NSString *title=stringValue(value[@"title"],@"Spreadsheet");
  CGContextRef context=CGPDFContextCreate(consumer,&media,(__bridge CFDictionaryRef)@{(__bridge NSString*)kCGPDFContextTitle:title,(__bridge NSString*)kCGPDFContextCreator:@"LeanCalc"});
  CGDataConsumerRelease(consumer);if(!context)return pdfError(@"Could not create PDF.");
  NSGraphicsContext *previous=NSGraphicsContext.currentContext;
  NSGraphicsContext.currentContext=[NSGraphicsContext graphicsContextWithCGContext:context flipped:NO];
  NSUInteger page=0;
  for(NSUInteger first=0;first<count;){NSUInteger end=first;double total=30;
   while(end<count && (end==first || total+widths[end]<=720)){total+=widths[end++];}
   NSUInteger row=0;
   do {
    CGPDFContextBeginPage(context,NULL);page++;
    [title drawAtPoint:NSMakePoint(36,574) withAttributes:@{NSFontAttributeName:[NSFont boldSystemFontOfSize:16]}];
    [[NSString stringWithFormat:@"Page %lu",(unsigned long)page] drawAtPoint:NSMakePoint(36,18) withAttributes:@{NSFontAttributeName:[NSFont systemFontOfSize:9]}];
    double y=546,x=66;
    for(NSUInteger c=first;c<end;c++){[[NSString stringWithFormat:@"%c",(int)('A'+c)] drawAtPoint:NSMakePoint(x+4,y) withAttributes:@{NSFontAttributeName:[NSFont boldSystemFontOfSize:10]}];x+=widths[c];}
    y-=8;
    do {
     NSArray *cells=row<rows.count?rows[row]:@[];double height=22;
     for(NSUInteger c=first;c<end && c<cells.count;c++)height=MAX(height,MIN(160,[cells[c][@"style"][@"fontSize"] doubleValue]*1.5+8));
     if(y-height<40)break;
     y-=height;x=66;
     // The row number shares a baseline with the first line of the row's first cell.
     NSDictionary *firstStyle=first<cells.count?cells[first][@"style"]:@{};
     NSFont *cellFont=attributes(firstStyle)[NSFontAttributeName],*labelFont=[NSFont systemFontOfSize:9];
     NSLayoutManager *layout=[[NSLayoutManager new] autorelease];
     double baseline=y+height-3-([layout defaultLineHeightForFont:cellFont]+cellFont.descender);
     [[NSString stringWithFormat:@"%lu",(unsigned long)row+1] drawAtPoint:NSMakePoint(36,baseline+labelFont.descender) withAttributes:@{NSFontAttributeName:labelFont}];
     for(NSUInteger c=first;c<end;c++){
      NSDictionary *cell=c<cells.count?cells[c]:@{ @"text":@"",@"style":@{} };NSDictionary *style=cell[@"style"];
      NSRect rect=NSMakeRect(x,y,widths[c],height);
      [hexColor(style[@"background"],@"#ffffff") setFill];NSRectFill(rect);
      [[NSColor colorWithWhite:0.82 alpha:1] setStroke];[NSBezierPath strokeRect:rect];
      [NSGraphicsContext saveGraphicsState];NSRectClip(NSInsetRect(rect,3,2));
      [cell[@"text"] drawWithRect:NSInsetRect(rect,4,3) options:NSStringDrawingUsesLineFragmentOrigin|NSStringDrawingTruncatesLastVisibleLine attributes:attributes(style) context:nil];
      [NSGraphicsContext restoreGraphicsState];x+=widths[c];
     }
     row++;
    }while(row<rows.count);
    CGPDFContextEndPage(context);
   }while(row<rows.count);
   first=end;
  }
  NSGraphicsContext.currentContext=previous;CGPDFContextClose(context);CGContextRelease(context);
  lean_object *bytes=lean_alloc_sarray(1,data.length,data.length);memcpy(lean_sarray_cptr(bytes),data.bytes,data.length);
  return lean_io_result_mk_ok(bytes);
 } @catch(NSException *e) { return pdfError([@"PDF export failed: " stringByAppendingString:e.reason ?: @"unknown error"]); }}
}
