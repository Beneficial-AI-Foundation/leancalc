# Spreadsheet bindings are installed before the grid's catch-all KeyPress.
# Text editing keeps the entry widget's clipboard and selection semantics.
proc calcShortcut {widget args} {
    if {[winfo toplevel $widget] ne {.}} {return 0}
    set action [lindex $args 0]
    set textEditing [expr {$widget eq {.formula} || ($widget eq {.grid.editor} && $::calcEditing) || [winfo class $widget] in {TCombobox TSpinbox}}]
    if {$textEditing && $action eq {paste} && [calcPasteLines $widget]} {return 1}
    if {$textEditing && $action in {copy cut paste selectall}} {
        if {$action eq {selectall}} {$widget selection range 0 end} else {
            event generate $widget <<[string totitle $action]>>
        }
        return 1
    }
    calc {*}$args
    return 1
}
# Pasting text of several lines while a cell is being typed in. A cell holds
# one line, so the lines go into the cells below, one line each (tabs go
# across), exactly as Paste does when no cell is being edited. If the cell
# being edited already has text, ask first. Returns 1 when it handled the paste.
proc calcClipboardLines {text} {
    set body [string trimright [string map [list "\r\n" "\n" "\r" "\n"] $text] "\n"]
    if {[string first "\n" $body] < 0} {return 0}
    return [llength [split $body "\n"]]
}
proc calcPasteLines {widget} {
    if {$widget ni {.grid.editor .formula}} {return 0}
    if {[catch {clipboard get} text]} {return 0}
    set lines [calcClipboardLines $text]
    if {$lines < 2} {return 0}
    if {[$widget get] ne {}} {
        set answer [tk_messageBox -type yesnocancel -default yes -icon question -title LeanCalc \
            -message "Paste $lines lines into $lines cells going down?" \
            -detail "Yes replaces this cell and the cells below it. No keeps all the text in this one cell."]
        if {$answer eq {cancel}} {return 1}
        if {$answer ne {yes}} {return 0}
    }
    calc cancel
    calc paste
    return 1
}
# When Save is refused because another program changed the file, offer the
# ways out in the same window instead of a bare OK. Nothing has been written
# when this is shown. Each button sends an ordinary command, the same one as
# the menu: Save As, or Open on this workbook's own file, which asks about
# unsaved changes before it replaces anything.
set ::calcConflictMessage {File changed on disk. Use Save As to keep both versions.}
proc calcDocumentPath {} {
    if {[regexp {^(?:\* )?LeanCalc [0-9.]+ - (/.*)$} [wm title .] -> path]} {return $path}
    return {}
}
proc calcConflictChoice {choice path} {
    if {$choice == 0} {return [list calc saveas]}
    if {$choice == 1 && $path ne {}} {return [list calc opendocuments $path]}
    return {}
}
# A small window with a message and named buttons, for the places where the
# standard message box cannot name its buttons. The buttons are shown left to
# right in the order given. Returns the index of the button pressed; Return
# presses the default one, and Escape or closing the window gives the cancel one.
proc calcChoose {message detail default cancel args} {
    set w .choice
    catch {destroy $w}
    toplevel $w
    wm title $w LeanCalc
    wm resizable $w 0 0
    catch {wm transient $w .}
    ttk::frame $w.f -padding {22 18 22 16}
    pack $w.f -fill both -expand 1
    if {[lsearch -exact [image names] ::tk::icons::warning] >= 0} {
        ttk::label $w.f.icon -image ::tk::icons::warning
        grid $w.f.icon -row 0 -column 0 -rowspan 2 -sticky n -padx {0 16}
    }
    ttk::label $w.f.message -text $message -wraplength 400 -justify left -font TkCaptionFont
    grid $w.f.message -row 0 -column 1 -sticky w
    if {$detail ne {}} {
        ttk::label $w.f.detail -text $detail -wraplength 400 -justify left
        grid $w.f.detail -row 1 -column 1 -sticky w -pady {8 0}
    }
    ttk::frame $w.f.buttons
    grid $w.f.buttons -row 2 -column 0 -columnspan 2 -sticky e -pady {18 0}
    set index 0
    foreach label $args {
        ttk::button $w.f.buttons.b$index -text $label -command [list set ::calcChosen $index]
        if {$index == $default} {$w.f.buttons.b$index configure -default active}
        pack $w.f.buttons.b$index -side left -padx {8 0}
        incr index
    }
    bind $w <Return> [list set ::calcChosen $default]
    bind $w <Escape> [list set ::calcChosen $cancel]
    wm protocol $w WM_DELETE_WINDOW [list set ::calcChosen $cancel]
    catch {::tk::PlaceWindow $w widget .}
    catch {grab $w}
    focus $w
    vwait ::calcChosen
    catch {grab release $w}
    destroy $w
    return $::calcChosen
}
proc calcSaveConflict {} {
    set path [calcDocumentPath]
    set message "Another program changed this file after LeanCalc last read it."
    set detail "Nothing has been written. Save As keeps both versions."
    if {$path eq {}} {
        set choice [lindex {2 0} [calcChoose $message $detail 1 0 Cancel "Save As..."]]
    } else {
        append detail " Reload opens the version on disk in place of this workbook; LeanCalc first asks whether to save your changes."
        set choice [lindex {1 2 0} [calcChoose $message $detail 2 1 Reload Cancel "Save As..."]]
    }
    set next [calcConflictChoice $choice $path]
    if {$next ne {}} {after idle $next}
    return ok
}
# Close, Quit, New and Open ask about unsaved changes with the usual Mac choices.
proc calcSavePrompt {} {
    set answer [lindex {no cancel yes} [calcChoose "Do you want to save the changes to this workbook?" \
        "Your changes will be lost if you don't save them." 2 1 "Don't Save" Cancel Save]]
    # Anything unexpected counts as Cancel: never save or discard without a clear answer.
    return [expr {$answer in {yes no} ? $answer : "cancel"}]
}
if {[info commands calcPlainMessageBox] eq {} && [info commands tk_messageBox] ne {}} {
    rename tk_messageBox calcPlainMessageBox
    proc tk_messageBox {args} {
        if {[llength $args] % 2 == 0 && [dict exists $args -message] && [dict get $args -message] eq $::calcConflictMessage} {
            return [calcSaveConflict]
        }
        if {[llength $args] % 2 == 0 && [dict exists $args -message] && [dict get $args -message] eq {Save changes to this workbook?}} {
            return [calcSavePrompt]
        }
        return [calcPlainMessageBox {*}$args]
    }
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
proc calcSetupShortcuts {} {
    foreach {key action} {
        n new o open w close s save Shift-S saveas q quit
        z undo y redo Shift-Z redo c copy x cut v paste a selectall
        b {format bold} i {format italic} u {format underline} Shift-X {format strike}
        d filldown r fillright f find p print Key-1 formatcells
        equal recalculate Return fillentry Shift-Return up slash help
    } {
        foreach modifier {Command Control} {calcBindShortcut <$modifier-$key> {*}$action}
    }
    # Excel for Mac uses Control-U for editing and Control-G for Go To.
    calcBindShortcut <Control-u> begin
    calcBindShortcut <Control-g> goto
    calcBindShortcut <Command-g> findnext
    calcBindShortcut <Control-Key-5> format strike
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
        Control-u begin
    } {calcBindGridShortcut <$key> $action}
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
    # Bug 17 of 12 December 2026: once the dialog that held the keyboard is destroyed, a
    # plain "focus" does not make the main window the key window again on macOS, and no
    # key reaches the grid. "focus -force" does (Tk: TkSetFocusWin, TkpChangeFocus).
    ttk::button $f.done -text Done -command {destroy .cellformat; focus -force .grid}
    grid $f.text $f.fill $f.done -padx 4 -pady 10
    bind .cellformat <Escape> {destroy .cellformat; focus -force .grid; break}
    bind .cellformat <Return> {destroy .cellformat; focus -force .grid; break}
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
