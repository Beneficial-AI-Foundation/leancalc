# Formatting commands send data as Tcl arguments; workbook strings are not scripts.
proc calcSyncFormat {family size bold italic underline strike foreground background numberFormat {textLayout clip}} {
    set ::calcFont $family
    set ::calcFontSize $size
    set ::calcBold $bold
    set ::calcItalic $italic
    set ::calcUnderline $underline
    set ::calcStrike $strike
    set ::calcTextColor $foreground
    set ::calcFillColor $background
    set ::calcTextLayout $textLayout
    set ::calcNumberFormat [string totitle $numberFormat]
    if {[winfo exists .toolbar.text]} {.toolbar.text configure -foreground $foreground}
    if {[winfo exists .toolbar.fill]} {.toolbar.fill configure -background $background}
}
proc calcChooseColor {kind} {
    set initial [expr {$kind eq "textcolor" ? $::calcTextColor : $::calcFillColor}]
    set color [tk_chooseColor -initialcolor $initial -title [expr {$kind eq "textcolor" ? "Text color" : "Cell fill color"}]]
    if {$color ne {}} {calc format "$kind:$color"}
}
proc calcToolTip {widget text} {
    bind $widget <Enter> [list calcToolTipSchedule $widget $text]
    bind $widget <Leave> {catch {after cancel $::calcTipTimer}; catch {destroy .tooltip}}
    bind $widget <ButtonPress> {+catch {after cancel $::calcTipTimer}; catch {destroy .tooltip}}
}
proc calcToolTipSchedule {widget text} {
    catch {after cancel $::calcTipTimer}
    set ::calcTipTimer [after 600 [list calcToolTipShow $widget $text]]
}
proc calcToolTipShow {widget text} {
    catch {destroy .tooltip}
    toplevel .tooltip -background #303134
    wm overrideredirect .tooltip 1
    label .tooltip.label -text $text -background #303134 -foreground white -padx 7 -pady 4
    pack .tooltip.label
    wm geometry .tooltip +[winfo rootx $widget]+[expr {[winfo rooty $widget]+[winfo height $widget]+5}]
}
proc calcSetupToolbar {} {
    ttk::style configure Format.Toolbutton -padding {7 4}
    ttk::frame .toolbar -padding {8 5}
    foreach {id label action tip} {open Open open {Open spreadsheet (⌘O)} save Save save {Save (⌘S)} undo ↶ undo {Undo (⌘Z)} redo ↷ redo {Redo (⇧⌘Z)}} {
        ttk::button .toolbar.$id -text $label -style Format.Toolbutton -command [list calc $action] -takefocus 0
        pack .toolbar.$id -side left -padx 1
        calcToolTip .toolbar.$id $tip
    }
    ttk::separator .toolbar.sep -orient vertical
    pack .toolbar.sep -side left -fill y -padx 7
    ttk::combobox .toolbar.font -textvariable ::calcFont -values [lsort -dictionary -unique [font families]] -width 18 -state readonly
    ttk::combobox .toolbar.size -textvariable ::calcFontSize -values {6 8 9 10 11 12 13 14 16 18 20 24 28 32 36 48 72 96} -width 3
    pack .toolbar.font .toolbar.size -side left -padx 3
    bind .toolbar.font <<ComboboxSelected>> {calc format "font:$::calcFont"}
    bind .toolbar.size <<ComboboxSelected>> {calc format "size:$::calcFontSize"}
    bind .toolbar.size <Return> {calc format "size:$::calcFontSize"; focus .grid; break}
    calcToolTip .toolbar.font {Font family}
    calcToolTip .toolbar.size {Font size (6–96)}
    foreach {id text variable shortcut} {bold B calcBold ⌘B italic I calcItalic ⌘I underline U calcUnderline ⌘U strike S̶ calcStrike {Strikethrough}} {
        ttk::checkbutton .toolbar.$id -text $text -style Format.Toolbutton -variable ::$variable -command [list calc format $id] -takefocus 0
        pack .toolbar.$id -side left -padx 1
        calcToolTip .toolbar.$id "[string totitle $id] ($shortcut)"
    }
    button .toolbar.text -text A -relief flat -borderwidth 0 -command {calcChooseColor textcolor} -padx 7 -takefocus 0
    button .toolbar.fill -text ▧ -relief flat -borderwidth 0 -command {calcChooseColor fillcolor} -padx 7 -takefocus 0
    pack .toolbar.text .toolbar.fill -side left -padx 2
    calcToolTip .toolbar.text {Text color}
    calcToolTip .toolbar.fill {Cell fill color}
    ttk::separator .toolbar.sep2 -orient vertical
    pack .toolbar.sep2 -side left -fill y -padx 7
    ttk::combobox .toolbar.number -textvariable ::calcNumberFormat -values {General Number Currency Percent Date Fraction Scientific} -state readonly -width 10
    pack .toolbar.number -side left -padx 3
    bind .toolbar.number <<ComboboxSelected>> {calc format [string tolower $::calcNumberFormat]}
    calcToolTip .toolbar.number {Number format}
    foreach {id label align} {left ⏴ w center ☰ center right ⏵ e} {
        ttk::button .toolbar.$id -text $label -style Format.Toolbutton -command [list calc align $align] -takefocus 0
        pack .toolbar.$id -side left
        calcToolTip .toolbar.$id "Align selected columns $id"
    }
    grid .toolbar -row 0 -column 0 -columnspan 5 -sticky ew
    foreach w {.addr .fx .formula .apply} {grid configure $w -row 1}
    grid configure .grid -row 2
    grid configure .ys -row 2
    grid configure .xs -row 3
    grid configure .sheetbar -row 4
    grid configure .status -row 5
    grid rowconfigure . 1 -weight 0
    grid rowconfigure . 2 -weight 1
}
