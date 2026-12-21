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
# The right-click menu: a right-click selects what was clicked, with the command a left
# click there sends, unless it is inside the selection; then the menu is shown at the pointer.
destroy .grid.text0
set ::bound {}
proc bind {args} {lappend ::bound $args}
calcPaintText
check {Painted cell text passes a right-click on to the grid's menu} {[list .grid.text0 <Button-3> {calcContextFrom %W %x %y; break}] in $::bound}
proc tk {args} {return aqua}
set ::bound {}
calcSetupContextMenu
set macButtons [calcContextButtons]
proc tk {args} {return x11}
set otherButtons [calcContextButtons]
rename tk {}
check {A right-click on the grid or the cell editor shows the menu, and so does Control-click on a Mac only} {
    $macButtons eq {<Button-3> <Control-Button-1>} && $otherButtons eq {<Button-3>} && [calcContextButtons] eq {<Button-3>} &&
    [list .grid <Control-Button-1> {calcContextMenu %x %y; break}] in $::bound &&
    [list .grid.editor <Button-3> {calcContextFrom %W %x %y; break}] in $::bound && [llength $::bound] == 4
}
proc upto {n} {set out {}; for {set i 0} {$i < $n} {incr i} {lappend out $i}; return $out}
proc cells {rows columns} {
    set out {}
    foreach r $rows {foreach c $columns {lappend out [list $r #$c]}}
    return $out
}
set ::shown [upto 100]
set ::hidden {}
set ::range {}
proc .grid {action args} {
    switch $action {
        identify {return [dict get $::hit [lindex $args 0]]}
        tag {return [expr {[lindex $args 3] in $::range}]}
        children {return $::shown}
        detached {return $::hidden}
    }
}
proc winfo {op w} {
    switch $op {rootx {return 300} rooty {return 200} x {return 55} y {return 58}}
}
proc calc {args} {lappend ::sent $args}
proc tk_popup {menu x y} {lappend ::posted [list $menu $x $y]}
proc rightClick {region column row} {
    set ::hit [dict create region $region column $column row $row]
    set ::sent {}
    set ::posted {}
    calcContextMenu 120 100
}
set ::calcRow 0
set ::calcColumn A
rightClick cell #3 4
check {A right-click on a cell outside the selection selects it as a left click does, and shows the menu at the pointer} {$::sent eq {{select 4 3}} && $::posted eq {{.gridMenu 420 300}}}
set ::calcRow 4
set ::calcColumn C
set ::range [cells {4 5} {3 4}]
rightClick cell #4 5
set kept [list $::sent $::posted]
set ::range {}
rightClick cell #3 4
lappend kept $::sent $::posted
check {A right-click inside the selection, or on the active cell, keeps the selection} {$kept eq {{} {{.gridMenu 420 300}} {} {{.gridMenu 420 300}}}}
set ::calcRow 0
set ::calcColumn B
set ::range [cells [upto 50] 2]
rightClick heading #2 {}
set got [list $::sent]
set ::shown [upto 50]
set ::hidden [lrange [upto 100] 50 end]
rightClick heading #2 {}
lappend got $::sent
set ::shown [upto 100]
set ::hidden {}
set ::range [cells [upto 100] {2 3}]
rightClick heading #3 {}
lappend got $::sent
check {A right-click on a column header selects that column unless all of it is selected, counting rows a filter hides} {$got eq {{{headerselect column 1 0}} {{headerselect column 1 0}} {}}}
set ::range {}
rightClick tree #0 7
set got [list $::sent]
set ::calcRow 7
set ::calcColumn A
set ::range [cells 7 [lrange [upto 27] 1 end]]
rightClick tree #0 7
lappend got $::sent
check {A right-click on a row header selects that row unless all of it is selected} {$got eq {{{headerselect row 7 0}} {}}}
set results {}
foreach {region column row} {heading #0 {} separator #2 3 nothing #2 {}} {
    rightClick $region $column $row
    lappend results $::sent $::posted
}
set ::calcAway 1
rightClick cell #3 4
lappend results $::sent $::posted
unset ::calcAway
check {No menu on the corner, a column divider or below the last row, nor while a formula is built on another sheet} {$results eq {{} {} {} {} {} {} {} {}}}
set ::calcRow 0
set ::calcColumn A
set ::range {}
set ::hit [dict create region cell column #1 row 0]
set ::sent {}
set ::posted {}
calcContextFrom .grid.editor 10 5
check {A right-click on the cell editor shows the menu where it was clicked} {$::sent eq {} && $::posted eq {{.gridMenu 365 263}}}
puts "$::passed text-rendering and right-click adapter checks passed."
