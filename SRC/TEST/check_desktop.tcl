# Runs inside the real window of a Linux or Windows LeanCalc; see check_desktop.py.
# File dialogs and message boxes are answered here; everything else is the shipped program.
namespace eval check {variable errors {} messages {} dialogs {} answer 1 save {}}
proc check::that {name ok} {
    puts $::check::log "[expr {$ok ? {PASS} : {FAIL}}]: $name"
    flush $::check::log
}
# A window manager may take a moment to show a window again.
proc check::until {condition} {
    for {set i 0} {$i < 50 && ![uplevel 1 [list expr $condition]]} {incr i} {after 100; update}
}
proc check::type {text} {
    foreach character [split $text {}] {calcTyped $character 0}
    event generate [focus] <Return>
    update
}
proc check::key {sequence} {focus -force .grid; update; event generate .grid $sequence; update}
proc check::go {address} {set ::check::goto $address; check::key <Control-g>}
proc check::saveas {name} {
    set ::check::save [file join $::env(LEANCALC_CHECK_FOLDER) $name]
    .menu.file invoke {Save As...}
    update
}
proc check::run {} {
    variable messages; variable dialogs; variable answer
    proc ::bgerror {message} {lappend ::check::errors $message}
    proc ::tk_getSaveFile {args} {return $::check::save}
    proc ::calcPlainMessageBox {args} {lappend ::check::messages [dict get $args -message]; return yes}
    proc ::calcChoose {message detail default cancel args} {lappend ::check::dialogs $args; return $::check::answer}
    proc ::calcPrompt {title initial} {return $::check::goto}
    update
    set folder $::env(LEANCALC_CHECK_FOLDER)
    check::that "The window is open and shows the file named on the command line" \
        [expr {[wm state .] ne {withdrawn} && [winfo viewable .grid] && [string match "*$::env(LEANCALC_CHECK_NAME)" [wm title .]]}]
    check::that "The path of the open file is recognised" [expr {[file normalize [calcDocumentPath]] eq [file normalize [file join $folder $::env(LEANCALC_CHECK_NAME)]]}]
    check::that "The file's values are in the grid" [expr {[lrange [.grid item 1 -values] 0 2] eq {3 4 žaba}}]
    set accelerators {}
    foreach menu [winfo children .menu] {
        for {set i 0} {$i <= [$menu index end]} {incr i} {
            if {[$menu type $i] eq {command}} {lappend accelerators [$menu entrycget $i -accelerator]}
        }
    }
    check::that "Menus show Ctrl keys and no Mac keys" [expr {"Ctrl+Shift+S" in $accelerators && "Ctrl+G" in $accelerators && ![regexp {Command|Control-|⌘} $accelerators]}]
    calc help
    check::that "Help names no Mac keys" [expr {[string match {*Ctrl+Z / Ctrl+Shift+Z undo/redo*} $messages] && ![regexp {Cmd|Command|Ctrl\+U edits} $messages]}]
    calcToolTipShow .toolbar.save "Save (⌘S)"
    check::that "Toolbar hints name no Mac keys" [expr {[.tooltip.label cget -text] eq {Save (Ctrl+S)}}]
    destroy .tooltip
    check::go B7
    check::that "Ctrl+G goes to a cell" [expr {[.addr cget -text] eq {B7}}]
    check::type =SUM(A1:B2)
    check::that "A typed formula is calculated" [expr {[lindex [.grid item 6 -values] 1] == 10}]
    check::go B7
    check::key <Control-u>
    check::that "Ctrl+U underlines" [expr {$::calcUnderline && !$::calcEditing}]
    check::key <Control-b>
    check::that "Ctrl+B applies bold" $::calcBold
    check::key <F2>
    check::that "F2 edits the cell" [expr {$::calcEditing && $::calcDraft eq {=SUM(A1:B2)}}]
    event generate [focus] <Escape>; update
    check::key <Control-z>; check::key <Control-z>
    check::that "Ctrl+Z undoes both formats" [expr {!$::calcUnderline && !$::calcBold}]
    check::key <Control-y>; check::key <Control-y>
    check::that "Ctrl+Y redoes them" [expr {$::calcUnderline && $::calcBold}]
    check::go A1; set ::check::goto žaba; check::key <Control-f>
    set first [.addr cget -text]
    check::key <Shift-F4>
    check::that "Ctrl+F finds and Shift+F4 finds the next" [expr {$first eq {C2} && [.addr cget -text] eq {C4}}]
    if {[tk windowingsystem] eq {x11}} {
        check::go A1; check::key <Alt-w>
        check::that "Alt+W is left to the desktop" [expr {![string match *Untitled* [wm title .]]}]
    }
    check::go A1; check::type "Šćepan Łódź €5 (a\\b)"
    foreach name {book.lcalc book.xlsx book.ods} {
        check::saveas $name
        check::that "Save As writes $name" [expr {[file size [file join $folder $name]] > 0 && [string match "LeanCalc * - *$name" [wm title .]]}]
    }
    check::go A5; check::type "λ ≤ ∞"
    set ::check::save [file join $folder sheet.pdf]
    .menu.file invoke {Export PDF...}; update
    check::that "Export PDF writes a PDF" [expr {[file size [file join $folder sheet.pdf]] > 0}]
    check::go A3; check::type "Жук"
    set messages {}; set ::check::save [file join $folder cyrillic.pdf]
    .menu.file invoke {Export PDF...}; update
    check::that "Export PDF refuses text its fonts cannot show, and writes nothing" [expr {![file exists [file join $folder cyrillic.pdf]] && [string match {*Cell A3 contains*U+0416*Nothing was saved*} $messages]}]
    set messages {}; set answer 0
    calc opendocuments [file join $folder fake.numbers]; update
    check::that "Opening a Numbers file is refused in plain words" [string match {*Numbers*} $messages]
    set dialogs {}
    event generate .grid <Control-w>; update
    check::until {[winfo viewable .grid]}
    check::that "Ctrl+W asks about unsaved changes, then leaves an empty workbook in the window" \
        [expr {[llength $dialogs] >= 1 && [wm state .] ne {withdrawn} && [winfo viewable .grid] && [string match *Untitled [wm title .]] && [string trim [join [.grid item 0 -values] {}]] eq {}}]
    calc opendocuments [file join $folder book.xlsx]; update
    check::that "The saved XLSX opens again" [expr {[lindex [.grid item 0 -values] 0] eq "Šćepan Łódź €5 (a\\b)" && [lindex [.grid item 1 -values] 1] == 4}]
    calc opendocuments [file join $folder book.ods]; update
    check::that "The saved ODS opens again" [expr {[lindex [.grid item 0 -values] 0] eq "Šćepan Łódź €5 (a\\b)"}]
    check::that "No background errors" [expr {$::check::errors eq {}}]
    if {[info exists ::env(LEANCALC_CHECK_SCREENSHOT)]} {after 400 {set ::check::done 1}; vwait ::check::done; catch {exec {*}$::env(LEANCALC_CHECK_SCREENSHOT)}}
    puts $::check::log "DONE"; close $::check::log
    # The window's own close button must end the program.
    uplevel #0 [wm protocol . WM_DELETE_WINDOW]
}
set check::log [open $::env(LEANCALC_CHECK_RESULTS) w]
chan configure $check::log -encoding utf-8 -translation lf
if {[catch {check::run} problem options]} {
    puts $check::log "FAIL: the check stopped: [dict get $options -errorinfo]"
    exit 1
}
