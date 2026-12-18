# Test the production layout procedures against deterministic widget primitives.
# Desktop painting and hit-testing are covered separately by --gui-self-test.
proc calcClick {args} {}
proc calcDrag {args} {}
proc calcRelease {args} {}
source [file join [file dirname [info script]] .. NATIVE grid_layout.tcl]
set ::calcEditing 0
set ::calcRow 0
set ::calcColumn A
set ::values [dict create 0 {Long text that must occupy several narrow cells}]
set ::widgets [dict create .grid {} .grid.editor {}]
set ::heights {}
set ::placements {}
proc calcQueuePlace {} {}
proc raise {args} {}
proc bind {args} {}
proc destroy {w} {dict unset ::widgets $w; rename $w {}}
proc winfo {op w} {
    switch $op {
        exists {return [dict exists $::widgets $w]}
        width {return 800}
        height {return 600}
    }
}
namespace eval ttk {}
proc ttk::style {args} {return 28}
set ::tagFont {Helvetica 13 normal roman}
proc font {op font args} {
    if {$op eq {metrics}} {return [expr {int([lindex $font 1]*1.2)}]}
    return [expr {[string length [lindex $args end]]*7}]
}
proc canvas {w args} {dict set ::widgets $w {}; interp alias {} $w {} canvasCommand $w}
proc canvasCommand {w action args} {
    switch $action {
        configure {dict set ::widgets $w config $args}
        delete {dict set ::widgets $w items {}}
        create {
            dict lappend ::widgets $w ignored {}
            set options [lrange $args 3 end]
            if {[lindex $args 0] eq {text}} {dict set ::widgets $w text $options}
            return 1
        }
        bbox {
            set text [dict get $::widgets $w text -text]
            set width [dict get $::widgets $w text -width]
            return [list 0 0 $width [expr {16*int(ceil(double([string length $text]*7)/max(1,$width)))}]]
        }
    }
}
proc place {w args} {dict set ::placements $w $args}
proc .grid {action args} {
    switch $action {
        exists {return [expr {[lindex $args 0] >= 0 && [lindex $args 0] < 100}]}
        set {
            lassign $args row col
            set i [expr {$row*26+[string range $col 1 end]-1}]
            return [expr {[dict exists $::values $i] ? [dict get $::values $i] : {}}]
        }
        column {if {[lindex $args 1] eq {-anchor}} {return w}; return 105}
        item {
            set row [lindex $args 0]
            if {[llength $args] == 3} {dict set ::heights $row [lindex $args 2]}
            return [expr {[dict exists $::heights $row] ? [dict get $::heights $row] : 1}]
        }
        bbox {
            lassign $args row col
            return [list [expr {55+([string range $col 1 end]-1)*105}] [expr {30+$row*28}] 105 [expr {28*[.grid item $row -height]}]]
        }
        tag {
            switch [lindex $args 0] {
                names {return {range formulaRange style0}}
                cell {return 0}
                configure {
                    switch [lindex $args 2] {-font {return $::tagFont} -foreground {return #202124} -background {return #ffffff}}
                }
            }
        }
    }
}
set ::passed 0
proc check {description condition} {
    if {![uplevel 1 [list expr $condition]]} {error "FAIL: $description"}
    incr ::passed
    puts "PASS: $description"
}
calcSetTextLayouts 0 wrap
calcSetOccupied 0
calcLayoutRows
check {Wrapping expands the row to fit all lines} {[.grid item 0 -height] == 3}
calcPaintText
check {Wrapped text uses the cell width and preserves its literal contents} {[dict get $::widgets .grid.text0 text -width] == 95 && [dict get $::widgets .grid.text0 text -text] eq [dict get $::values 0]}
check {Wrapped active cell uses its painted selection instead of a one-line editor} {[calcActiveTextOverlay]}
calcSetTextLayouts 0 clip
calcLayoutRows
calcPaintText
check {Clip restores the row and removes the wrapping overlay} {[.grid item 0 -height] == 1 && ![winfo exists .grid.text0] && ![calcActiveTextOverlay]}
calcSetTextLayouts 0 overflow
calcPaintText
check {Overflow spans empty cells} {[dict get $::placements .grid.text0 -width] > 105}
calcSetOccupied 0 1
calcPaintText
check {Overflow stops at cells with raw content even when displayed text is empty} {[dict get $::placements .grid.text0 -width] == 104}
calcSetTextLayouts
calcLayoutRows
calcPaintText
check {Clearing formatting removes stale overlays and heights} {![winfo exists .grid.text0] && [.grid item 0 -height] == 1}
set literal {[error {text must never execute}]}
dict set ::values 0 $literal
calcSetTextLayouts 0 wrap
calcLayoutRows
calcPaintText
check {Cell text remains literal Tcl data during painting} {[dict get $::widgets .grid.text0 text -text] eq $literal}
# Bug 10 of 12 December 2026: one line of large text must not be cut off.
dict set ::values 0 Big
foreach mode {clip overflow} {
    set ::tagFont {Helvetica 24 normal roman}
    calcSetTextLayouts 0 $mode
    calcLayoutRows
    set tall [.grid item 0 -height]
    set ::tagFont {Helvetica 13 normal roman}
    calcSetTextLayouts 0 $mode
    calcLayoutRows
    lappend ::grown $tall [.grid item 0 -height]
}
check {A row grows to fit one line of large text and shrinks back} {$::grown eq {2 1 2 1}}
puts "$::passed text-rendering adapter checks passed."
