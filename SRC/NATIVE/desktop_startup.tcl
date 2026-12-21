# Linux and Windows only; the macOS app does not contain this file. The release scripts put
# it after mac_documents.tcl in native-startup.tcl.
# The window is built by the same code on every system, with Mac keys, menu texts and the
# Mac habit of hiding the window on Close. When the window is ready, calcDesktopAdapt gives
# it the keys, texts and closing behaviour of Linux and Windows.
rename calcDocumentsReady calcDocumentsReadyMac
# The folder of native-startup.tcl (lib\ on Windows), which also holds icon.png on Windows.
set ::calcDesktopFolder [file dirname [file normalize [info script]]]
proc calcDocumentsReady {} {
    # Without Tk there is no window: the headless checks use the Mac key table as it is.
    if {[info commands ::tk] ne {}} {calcDesktopAdapt}
    calcDocumentsReadyMac
}
# Mac key names in visible text. Longer names come first.
proc calcDesktopText {text} {
    return [string map [list \
        "F2 or Ctrl+U edits" "F2 edits" \
        " (Ctrl+click on a Mac)" "" \
        "Shift+Cmd+" "Ctrl+Shift+" "Cmd+" "Ctrl+" \
        "Shift-Command-" "Ctrl+Shift+" "Command-" "Ctrl+" "Control-" "Ctrl+" \
        "\u21e7\u2318" "Ctrl+Shift+" "\u2318" "Ctrl+" \
        "XLS/Numbers conversion requires Apple Numbers." "XLS and Numbers files can be converted only on a Mac with Apple Numbers." \
        "README.md inside the app (LeanCalc.app/Contents/Resources) says what is proved and lists known limits." "README.md in the LeanCalc folder says what is proved and lists known limits." \
    ] $text]
}
# Mac apps stay in the Dock without a window. Here Close leaves an empty workbook in the
# window, and closing the window itself quits (both ask about unsaved changes first).
# The shared code ends Close with "wm withdraw .". That step is left out rather than undone:
# an X11 window manager can leave a window hidden that is shown again straight away.
proc calcDesktopClose {} {
    if {[info commands calcWmTk] ne {}} {return}
    set ::calcDesktopClosed 0
    rename wm calcWmTk
    proc wm {args} {
        if {$args eq {withdraw .}} {set ::calcDesktopClosed 1; return}
        return [uplevel 1 [list calcWmTk {*}$args]]
    }
    try {calc close} finally {
        rename wm {}
        rename calcWmTk wm
    }
    if {$::calcDesktopClosed} {focus .grid}
}
proc calcDesktopAdapt {} {
    set windows [expr {[tk windowingsystem] eq {win32}}]
    # Windows: the LeanCalc icon in the title bar and the taskbar, for every window.
    set icon [file join $::calcDesktopFolder icon.png]
    if {$windows && [file exists $icon]} {catch {wm iconphoto . -default [image create photo -file $icon]}}
    # Command is Alt/Meta on X11, where Alt belongs to the window manager and the menus, and
    # is Control itself on Windows. Remove the Mac copies and set the Control keys last.
    if {!$windows} {
        foreach widget {. .grid .formula .grid.editor} {
            foreach sequence [bind $widget] {
                if {[regexp {(^<|-)(Command|Meta|M)-} $sequence]} {bind $widget $sequence {}}
            }
        }
    }
    calcBindShortcut <Control-u> format underline
    calcBindShortcut <Control-g> goto
    calcBindShortcut <Shift-F4> findnext
    # The grid's own key binding ends with break, which kept F10 (and on Windows Alt,
    # Alt+letter and Alt+F4) from the menu bar and the window. These bindings are more
    # specific and let such keys go on to Tk's own handling.
    set menukeys {<Key-F10>}
    if {$windows} {lappend menukeys <Alt-Key> <Key-Alt_L> <Key-Alt_R>}
    foreach sequence $menukeys {bind .grid $sequence continue}
    # an underlined letter in each menu title lets Alt+letter open it (Alt+O for Format)
    if {$windows} {foreach {title at} {File 0 Edit 0 Format 1 Insert 0 Data 0 Sheet 0 Help 0} {.menu entryconfigure $title -underline $at}}
    foreach widget {. .grid .formula .grid.editor} {
        bind $widget <Control-w> "if {\[winfo toplevel %W\] eq {.}} {calcDesktopClose; break}"
    }
    .menu.file entryconfigure Close -command calcDesktopClose
    wm protocol . WM_DELETE_WINDOW {calc quit}
    foreach menu [winfo children .menu] {
        for {set i 0} {$i <= [$menu index end]} {incr i} {
            if {[$menu type $i] ne {command}} {continue}
            set keys [$menu entrycget $i -accelerator]
            if {$keys ne {}} {$menu entryconfigure $i -accelerator [calcDesktopText $keys]}
        }
    }
    .menu.data entryconfigure {Find next} -accelerator Shift+F4
    # The Mac app's arrow signs are missing from common Linux fonts.
    .toolbar.left configure -text \u25c0
    .toolbar.right configure -text \u25b6
    rename calcToolTipShow calcToolTipShowMac
    proc calcToolTipShow {widget text} {calcToolTipShowMac $widget [calcDesktopText $text]}
    rename tk_messageBox calcMessageBoxMac
    proc tk_messageBox {args} {
        if {[llength $args] % 2 == 0 && [dict exists $args -message]} {
            dict set args -message [calcDesktopText [dict get $args -message]]
        }
        return [calcMessageBoxMac {*}$args]
    }
    # The same rule as on the Mac, for paths such as C:/Work/book.lcalc too.
    proc calcDocumentPath {} {
        if {[regexp {^(?:\* )?LeanCalc [^ ]+ - (.+)$} [wm title .] -> path] && [file pathtype $path] eq {absolute}} {return $path}
        return {}
    }
}
