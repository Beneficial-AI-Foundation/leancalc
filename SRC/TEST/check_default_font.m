// Bug 12 of 12 December 2026. Replays, without a window, the calls Tk 9.0.4 makes in
// macosx/tkMacOSXFont.c for its default font and for the font LeanCalc now asks for in a
// styled cell, and compares the two with real fonts. Run by hand on macOS:
//   clang -fno-objc-arc -framework AppKit -framework CoreText SRC/TEST/check_default_font.m -o /tmp/check_default_font && /tmp/check_default_font
// The last line must read "same metrics as default: YES".
#import <AppKit/AppKit.h>
static NSFont *find(NSString *family, NSFontTraitMask traits, NSInteger weight, CGFloat size) {
    NSFontManager *fm = [NSFontManager sharedFontManager];
    NSFont *f = [fm fontWithFamily:family traits:traits weight:weight size:size];
    if (f) f = [fm convertFont:f toNotHaveTrait:~traits];
    if (!f) f = [NSFont fontWithName:family size:size];
    return f;
}
int main(void) { @autoreleasepool {
    NSFont *sys = (NSFont *)CTFontCreateUIFontForLanguage(kCTFontUIFontSystem, 0, NULL);
    NSString *family = [sys familyName];
    long tkSize = (long)([sys pointSize] * 0.75 + 0.5);          // what "font actual -size" reports
    printf("TkDefaultFont: %s / %s at %.2f points; reported family \"%s\", size %ld\n", sys.fontName.UTF8String, sys.displayName.UTF8String, sys.pointSize, family.UTF8String, tkSize);
    NSFont *fixed = find(family, 0, 5, floor(tkSize / 0.75 + 0.5));
    NSFont *bold = find(family, NSBoldFontMask, 9, floor(tkSize / 0.75 + 0.5));
    NSFont *old = find(@"Helvetica", 0, 5, floor(13 / 0.75 + 0.5));
    printf("after fix, plain styled cell: %s at %.2f\n", fixed.fontName.UTF8String, fixed.pointSize);
    printf("after fix, bold cell: %s at %.2f (family %s)\n", bold.fontName.UTF8String, bold.pointSize, bold.familyName.UTF8String);
    printf("before fix: %s at %.2f\n", old.fontName.UTF8String, old.pointSize);
    NSString *t = @"The quick brown fox 1234567890.50 fits AVERAGE";
    double w0 = [t sizeWithAttributes:@{NSFontAttributeName: sys}].width, w1 = [t sizeWithAttributes:@{NSFontAttributeName: fixed}].width, w2 = [t sizeWithAttributes:@{NSFontAttributeName: old}].width;
    printf("display names: default \"%s\", fixed \"%s\"\n", sys.displayName.UTF8String, fixed.displayName.UTF8String);
    printf("width of a test sentence: default %.3f, after fix %.3f, before fix %.3f\n", w0, w1, w2);
    printf("ascender/descender/x-height: default %.3f %.3f %.3f, after fix %.3f %.3f %.3f\n", sys.ascender, sys.descender, sys.xHeight, fixed.ascender, fixed.descender, fixed.xHeight);
    printf("same metrics as default: %s\n", (w0 == w1 && sys.ascender == fixed.ascender && sys.descender == fixed.descender && sys.xHeight == fixed.xHeight && sys.pointSize == fixed.pointSize) ? "YES" : "NO");
} return 0; }
