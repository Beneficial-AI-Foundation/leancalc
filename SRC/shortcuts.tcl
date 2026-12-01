# Spreadsheet bindings are installed before the grid's catch-all KeyPress.
# Text editing keeps the entry widget's clipboard and selection semantics.
proc calcShortcut {widget args} {
    if {[winfo toplevel $widget] ne {.}} {return 0}
    set action [lindex $args 0]
    set textEditing [expr {$widget eq {.formula} || ($widget eq {.grid.editor} && $::calcEditing) || [winfo class $widget] in {TCombobox TSpinbox}}]
    if {$textEditing && $action in {copy cut paste selectall}} {
        if {$action eq {selectall}} {$widget selection range 0 end} else {
            event generate $widget <<[string totitle $action]>>
        }
        return 1
    }
    calc {*}$args
    return 1
}
proc calcBindShortcut {sequence args} {
    foreach widget {. .grid .formula .grid.editor} {
        bind $widget $sequence "if {\[calcShortcut %W $args\]} {break}"
    }
}
proc calcGridShortcut {widget args} {
    if {$widget eq {.grid.editor} && $::calcEditing} {return 0}
    calc {*}$args
    return 1
}
proc calcBindGridShortcut {sequence args} {
    foreach widget {.grid .grid.editor} {
        bind $widget $sequence "if {\[calcGridShortcut %W $args\]} {break}"
    }
}
# Aqua (Excel for Mac): Command is the command key, Control-U edits, Control-G goes to a cell.
# Windows and X11: Ctrl is the command key (Ctrl+U underlines; F2 edits). Tk 9 accepts Command
# everywhere: it is Control on Windows and Meta on X11. Without Tk (headless tests) the Mac
# table is installed.
proc calcMacShortcuts {} {
    expr {[catch {tk windowingsystem} system] || $system eq {aqua}}
}
proc calcSetupShortcuts {} {
    set mac [calcMacShortcuts]
    foreach {key action} {
        n new o open w close s save Shift-S saveas q quit
        z undo y redo Shift-Z redo c copy x cut v paste a selectall
        b {format bold} i {format italic} u {format underline} Shift-X {format strike}
        d filldown r fillright f find p print 1 formatcells
        equal recalculate Return fillentry Shift-Return up slash help
    } {
        foreach modifier {Command Control} {calcBindShortcut <$modifier-$key> {*}$action}
    }
    # Excel for Mac uses Control-U for editing and Control-G for Go To.
    if {$mac} {calcBindShortcut <Control-u> begin}
    calcBindShortcut <Control-g> goto
    # On Windows Command-G would be Control-G, which stays Go To as in Excel.
    if {$mac || [tk windowingsystem] ne {win32}} {calcBindShortcut <Command-g> findnext}
    calcBindShortcut <Control-5> format strike
    foreach {key action} {F1 help F5 goto F9 recalculate F12 saveas Shift-F5 find Shift-F11 quicksheet} {
        calcBindShortcut <$key> {*}$action
    }
    foreach {key format} {asciitilde general exclam number dollar currency percent percent asciicircum scientific numbersign date} {
        calcBindShortcut <Control-Shift-$key> format $format
    }
    foreach direction {Up Down Left Right} {
        foreach modifier {Command Control} {
            calcBindGridShortcut <$modifier-$direction> jump [string tolower $direction]
            calcBindGridShortcut <$modifier-Shift-$direction> jump [string tolower $direction] extend
        }
    }
    foreach {key target} {Home rowhome End rowend Control-Home home Control-End end Prior pageup Next pagedown} {
        calcBindGridShortcut <$key> jump $target
        calcBindGridShortcut <Shift-$key> jump $target extend
    }
    foreach {key action} {
        Control-space selectcolumn Shift-space selectrow
        Control-Shift-space selectall Command-Shift-space selectall
        Control-Next nextsheet Control-Prior prevsheet
        Option-Right nextsheet Option-Left prevsheet
    } {calcBindGridShortcut <$key> $action}
    if {$mac} {calcBindGridShortcut <Control-u> begin}
    # Display discoverable equivalents in the native menus.
    foreach {menu label shortcut} {
        file New Command-N file Open... Command-O file Close Command-W file Save Command-S file {Save As...} Shift-Command-S file Quit Command-Q
        edit Undo Command-Z edit Redo Command-Y edit {Cut cells} Command-X edit {Copy cells} Command-C edit {Paste cells} Command-V
        edit {Select all} Command-A edit {Fill Down} Command-D edit {Fill Right} Command-R
        format {Format Cells...} Command-1 format Bold Command-B format Italic Command-I format Underline Command-U format Strikethrough Shift-Command-X
        data Find... Command-F data {Go To...} Control-G
    } {.menu.$menu entryconfigure $label -accelerator $shortcut}
}
proc calcFormatDialog {} {
    if {[winfo exists .cellformat]} {raise .cellformat; return}
    toplevel .cellformat
    wm title .cellformat {Format Cells}
    wm transient .cellformat .
    ttk::frame .cellformat.body -padding 16
    pack .cellformat.body -fill both -expand 1
    set f .cellformat.body
    ttk::label $f.fl -text Font
    ttk::combobox $f.font -textvariable ::calcFont -values [lsort -dictionary -unique [font families]] -state readonly -width 24
    ttk::label $f.sl -text Size
    ttk::combobox $f.size -textvariable ::calcFontSize -values {6 8 9 10 11 12 13 14 16 18 20 24 28 32 36 48 72 96} -width 5 -state readonly
    grid $f.fl $f.font $f.sl $f.size -padx 4 -pady 5
    bind $f.font <<ComboboxSelected>> {calc format "font:$::calcFont"}
    bind $f.size <<ComboboxSelected>> {calc format "size:$::calcFontSize"}
    foreach {id label variable} {bold Bold calcBold italic Italic calcItalic underline Underline calcUnderline strike Strikethrough calcStrike} {
        ttk::checkbutton $f.$id -text $label -variable ::$variable -command [list calc format $id]
    }
    grid $f.bold $f.italic $f.underline $f.strike -padx 4 -pady 8
    ttk::label $f.nl -text {Number format}
    ttk::combobox $f.number -textvariable ::calcNumberFormat -values {General Number Currency Percent Date Fraction Scientific} -state readonly
    bind $f.number <<ComboboxSelected>> {calc format [string tolower $::calcNumberFormat]}
    grid $f.nl $f.number -padx 4 -pady 5
    ttk::label $f.tl -text {Text layout}
    foreach {id label} {wrap Wrap clip Clip overflow Overflow} {
        ttk::radiobutton $f.$id -text $label -variable ::calcTextLayout -value $id -command [list calc format $id]
    }
    grid $f.tl $f.wrap $f.clip $f.overflow -padx 4 -pady 8
    ttk::button $f.text -text {Text color…} -command {calcChooseColor textcolor}
    ttk::button $f.fill -text {Fill color…} -command {calcChooseColor fillcolor}
    ttk::button $f.done -text Done -command {destroy .cellformat; focus .grid}
    grid $f.text $f.fill $f.done -padx 4 -pady 10
    bind .cellformat <Escape> {destroy .cellformat; focus .grid; break}
    bind .cellformat <Return> {destroy .cellformat; focus .grid; break}
    focus $f.font
}
proc calcPageRows {} {
    set rowheight [ttk::style lookup LeanCalc.Treeview -rowheight]
    if {![string is integer -strict $rowheight] || $rowheight < 1} {set rowheight 28}
    return [expr {max(1, ([winfo height .grid]-$rowheight)/$rowheight)}]
}
# Clicking the Dock icon after Close shows a fresh workbook.
proc ::tk::mac::ReopenApplication {} {wm deiconify .; raise .; focus .grid}
proc ::tk::mac::Quit {} {calc quit}
