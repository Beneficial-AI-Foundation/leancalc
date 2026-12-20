# Header gestures and text layout share the model's normal selection/undo paths.
set ::calcTextLayouts {}
set ::calcOccupied {}
set ::calcTallRows {}
set ::calcLayoutDirty 1
set ::calcTextCanvases {}
proc calcSetOccupied {args} {
    set ::calcOccupied {}
    foreach i $args {dict set ::calcOccupied $i 1}
    set ::calcLayoutDirty 1
}
proc calcSetTextLayouts {args} {
    set ::calcTextLayouts $args
    set ::calcLayoutDirty 1
}
proc calcTextMode {i} {
    if {[dict exists $::calcTextLayouts $i]} {return [dict get $::calcTextLayouts $i]}
    return clip
}
proc calcTextStyle {row column} {
    set i [expr {$row*26+$column-1}]
    set font TkDefaultFont
    set fg #202124
    set bg #ffffff
    if {[dict exists $::calcTextLayouts $i]} {
        set font [.grid tag configure style$i -font]
        set fg [.grid tag configure style$i -foreground]
        set bg [.grid tag configure style$i -background]
    }
    # Mirror the grid's tag priority, including conditional and range colors.
    foreach tag [.grid tag names] {
        if {[.grid tag cell has $tag [list $row #$column]]} {
            set color [.grid tag configure $tag -background]
            if {$color ne {}} {set bg $color; break}
        }
    }
    return [list $font $fg $bg]
}
proc calcLayoutRows {} {
    if {!$::calcLayoutDirty} {return}
    set ::calcLayoutDirty 0
    if {![winfo exists .grid.measure]} {canvas .grid.measure -highlightthickness 0}
    set heights {}
    set unit [ttk::style lookup LeanCalc.Treeview -rowheight]
    dict for {i mode} $::calcTextLayouts {
        set row [expr {$i/26}]
        set col [expr {$i%26+1}]
        if {![.grid exists $row]} {continue}
        set text [.grid set $row #$col]
        if {$text eq {}} {continue}
        lassign [calcTextStyle $row $col] font fg bg
        if {$mode ne {wrap}} {
            # One line of text still needs a row as tall as its font.
            set height [expr {max(1,int(ceil(double([font metrics $font -linespace]+6)/$unit)))}]
            if {$height > 1 && (![dict exists $heights $row] || $height > [dict get $heights $row])} {dict set heights $row $height}
            continue
        }
        .grid.measure delete all
        set item [.grid.measure create text 0 0 -anchor nw -text $text -font $font -width [expr {max(1,[.grid column #$col -width]-10)}]]
        lassign [.grid.measure bbox $item] x y right bottom
        set height [expr {max(1,int(ceil(double($bottom-$y+8)/$unit)))}]
        if {![dict exists $heights $row] || $height > [dict get $heights $row]} {dict set heights $row $height}
    }
    foreach row [lsort -unique [concat [dict keys $::calcTallRows] [dict keys $heights]]] {
        if {![.grid exists $row]} {continue}
        set height [expr {[dict exists $heights $row] ? [dict get $heights $row] : 1}]
        if {[.grid item $row -height] != $height} {.grid item $row -height $height}
    }
    set ::calcTallRows $heights
    calcQueuePlace
}
proc calcActiveTextOverlay {} {
    scan $::calcColumn %c code
    return [expr {[calcTextMode [expr {$::calcRow*26+$code-65}]] ne {clip}}]
}
proc calcForwardText {widget sequence x y state} {
    event generate .grid $sequence -x [expr {$x+[winfo x $widget]}] -y [expr {$y+[winfo y $widget]}] -state $state
}
proc calcPaintText {} {
    set used {}
    dict for {i mode} $::calcTextLayouts {
        if {$mode eq {clip}} {continue}
        set row [expr {$i/26}]
        set col [expr {$i%26+1}]
        if {![.grid exists $row]} {continue}
        set box [.grid bbox $row #$col]
        if {$box eq {}} {continue}
        lassign $box x y width height
        if {$y < 1 || $y >= [winfo height .grid]} {continue}
        set text [.grid set $row #$col]
        lassign [calcTextStyle $row $col] font fg bg
        set left $x
        set right [expr {$x+$width}]
        set align [.grid column #$col -anchor]
        if {$mode eq {overflow} && $text ne {}} {
            set need [expr {[font measure $font -displayof .grid [lindex [split $text \n] 0]]+10}]
            if {$align in {w center}} {
                for {set c [expr {$col+1}]} {$c <= 26 && $right-$x < $need} {incr c} {
                    if {[dict exists $::calcOccupied [expr {$row*26+$c-1}]]} {break}
                    incr right [.grid column #$c -width]
                }
            }
            if {$align in {e center}} {
                for {set c [expr {$col-1}]} {$c >= 1 && $x+$width-$left < $need} {incr c -1} {
                    if {[dict exists $::calcOccupied [expr {$row*26+$c-1}]]} {break}
                    incr left -[.grid column #$c -width]
                }
            }
        }
        set visibleLeft [expr {max(1,$left)}]
        set visibleRight [expr {min([winfo width .grid]-1,$right)}]
        if {$visibleRight <= $visibleLeft} {continue}
        set w .grid.text$i
        if {![winfo exists $w]} {
            canvas $w -highlightthickness 0 -borderwidth 0
            foreach sequence {<Button-1> <Shift-Button-1> <B1-Motion> <ButtonRelease-1>} {
                bind $w $sequence [format {calcForwardText %%W %s %%x %%y %%s; break} $sequence]
            }
            bind $w <Double-Button-1> {calcForwardText %W <Button-1> %x %y %s; if {!$::calcPicking} {calc begin}; break}
            bind $w <MouseWheel> {event generate .grid <MouseWheel> -delta %D -state %s; break}
            foreach sequence [calcContextButtons] {bind $w $sequence {calcContextFrom %W %x %y; break}}
        }
        dict set used $w 1
        $w configure -background $bg
        $w delete all
        set tx [expr {$x-$visibleLeft+5}]
        set anchor nw
        set justify left
        if {$align eq {e}} {set tx [expr {$x+$width-$visibleLeft-5}]; set anchor ne; set justify right}
        if {$align eq {center}} {set tx [expr {$x+$width/2-$visibleLeft}]; set anchor n; set justify center}
        set wrap [expr {$mode eq {wrap} ? max(1,$width-10) : 0}]
        if {$mode eq {overflow}} {set text [lindex [split $text \n] 0]}
        $w create text $tx 4 -anchor $anchor -justify $justify -text $text -font $font -fill $fg -width $wrap -tags text
        if {$row == $::calcRow && "[format %c [expr {64+$col}]]" eq $::calcColumn} {
            $w create rectangle [expr {$x-$visibleLeft+1}] 1 [expr {$x+$width-$visibleLeft-2}] [expr {$height-2}] -outline #217346 -width 2
        }
        place $w -x $visibleLeft -y $y -width [expr {$visibleRight-$visibleLeft-1}] -height [expr {min($height-1,[winfo height .grid]-$y-1)}]
        raise $w
    }
    dict for {w unused} $::calcTextCanvases {if {![dict exists $used $w]} {destroy $w}}
    set ::calcTextCanvases $used
    if {$::calcEditing} {raise .grid.editor}
}
rename calcClick calcBodyClick
proc calcClick {x y {extend 0}} {
    set region [.grid identify region $x $y]
    set column [.grid identify column $x $y]
    if {$region eq {separator} && $column ne {#0}} {
        set ::calcResizeColumn [expr {[string range $column 1 end]-1}]
        set ::calcResizeX $x
        set ::calcResizeWidth [.grid column $column -width]
        set ::calcResizeMoved 0
        set ::calcDragMode resize
        return 1
    }
    if {$region eq {heading}} {
        if {$column eq {#0}} {calc headerselect all 0} else {calc headerselect column [expr {[string range $column 1 end]-1}] $extend}
        set ::calcDragMode headercolumn
        return 1
    }
    if {$column eq {#0}} {
        set row [.grid identify row $x $y]
        if {$row ne {}} {calc headerselect row $row $extend; set ::calcDragMode headerrow; return 1}
    }
    return [calcBodyClick $x $y $extend]
}
rename calcDrag calcBodyDrag
proc calcDrag {x y} {
    set mode $::calcDragMode
    if {$mode eq {resize}} {
        if {abs($x-$::calcResizeX) >= 3} {set ::calcResizeMoved 1}
        if {$::calcResizeMoved} {
            .grid column #[expr {$::calcResizeColumn+1}] -width [expr {max(35,$::calcResizeWidth+$x-$::calcResizeX)}]
            set ::calcLayoutDirty 1
            calcLayoutRows
        }
        return 1
    }
    if {$mode in {headercolumn headerrow}} {
        if {$mode eq {headercolumn}} {
            set col [.grid identify column $x $y]
            if {$col ni {{} #0}} {calc headerselect column [expr {[string range $col 1 end]-1}] 1}
        } else {
            set row [.grid identify row $x $y]
            if {$row ne {}} {calc headerselect row $row 1}
        }
        set ::calcDragMode $mode
        return 1
    }
    return [calcBodyDrag $x $y]
}
rename calcRelease calcBodyRelease
proc calcRelease {x y} {
    if {$::calcDragMode eq {resize}} {
        calcDrag $x $y
        if {$::calcResizeMoved} {calc setcolumnwidth $::calcResizeColumn [.grid column #[expr {$::calcResizeColumn+1}] -width]} else {calc autofit $::calcResizeColumn}
        set ::calcDragMode none
        return 1
    }
    return [calcBodyRelease $x $y]
}

# The right-click menu (.gridMenu, filled by setupUI with the row and column commands).
# A right-click on a cell or on a row or column header first selects what was clicked,
# with the command a left click there sends, so that the menu acts on it. A click inside
# the selection keeps the selection. On a Mac, Control-click is a right-click too.
proc calcContextButtons {} {
    if {[info commands ::tk] ne {} && [tk windowingsystem] eq {aqua}} {return {<Button-3> <Control-Button-1>}}
    return {<Button-3>}
}
# Whether a cell is selected: it is the active cell, or it has the range tag, which marks
# the selection when it has more than one cell. Columns count from 1.
proc calcIsSelected {row column} {
    if {$row eq $::calcRow && [format %c [expr {64+$column}]] eq $::calcColumn} {return 1}
    return [.grid tag cell has range [list $row #$column]]
}
proc calcRowCount {} {
    set rows [llength [.grid children {}]]
    # A filter detaches the rows it hides; they are still rows of the sheet.
    if {![catch {.grid detached} hidden]} {incr rows [llength $hidden]}
    return $rows
}
# The selection command a right-click at x y sends first, as a list of words: {} when
# what was clicked is already selected, and none where there is no cell or header
# (the corner, a column divider, below the last row).
proc calcContextSelection {x y} {
    set region [.grid identify region $x $y]
    set column [.grid identify column $x $y]
    if {$region eq {separator}} {return none}
    if {$region eq {heading}} {
        if {$column in {{} #0}} {return none}
        set c [string range $column 1 end]
        if {[calcIsSelected 0 $c] && [calcIsSelected [expr {[calcRowCount]-1}] $c]} {return {}}
        return [list headerselect column [expr {$c-1}] 0]
    }
    set row [.grid identify row $x $y]
    if {$row eq {}} {return none}
    if {$column eq {#0}} {
        if {[calcIsSelected $row 1] && [calcIsSelected $row 26]} {return {}}
        return [list headerselect row $row 0]
    }
    if {$region ne {cell} || $column eq {}} {return none}
    set c [string range $column 1 end]
    if {[calcIsSelected $row $c]} {return {}}
    return [list select $row $c]
}
proc calcContextMenu {x y} {
    # While a formula is being built on another sheet, a cell clicked there is added to
    # the formula; selecting it would store the formula and go back to its own sheet.
    if {[info exists ::calcAway] && $::calcAway} {return}
    set selection [calcContextSelection $x $y]
    if {$selection eq {none}} {return}
    set ::calcDragMode none
    if {$selection ne {}} {calc {*}$selection}
    tk_popup .gridMenu [expr {[winfo rootx .grid]+$x}] [expr {[winfo rooty .grid]+$y}]
}
# A right-click on the cell editor or on painted text, which lie over the grid.
proc calcContextFrom {widget x y} {
    calcContextMenu [expr {$x+[winfo x $widget]}] [expr {$y+[winfo y $widget]}]
}
proc calcSetupContextMenu {} {
    foreach sequence [calcContextButtons] {
        bind .grid $sequence {calcContextMenu %x %y; break}
        bind .grid.editor $sequence {calcContextFrom %W %x %y; break}
    }
}

# Size and place the main window at start-up. The size is the one remembered
# from last time, or a standard size that grows with the screen; it is never
# larger than the main display, and the window is centred there so that it
# does not open small in a corner or on another display.
proc calcWindowPlacement {size screenWidth screenHeight} {
    if {![regexp {^([0-9]+)x([0-9]+)$} $size -> width height]} {
        set width [expr {max(1080, min(1600, int($screenWidth*0.75)))}]
        set height [expr {max(680, min(1000, int($screenHeight*0.78)))}]
    }
    set width [expr {max(640, min($width, $screenWidth-40))}]
    set height [expr {max(360, min($height, $screenHeight-120))}]
    set x [expr {max(0, ($screenWidth-$width)/2)}]
    set y [expr {max(30, ($screenHeight-$height)/3)}]
    return ${width}x${height}+$x+$y
}
proc calcPlaceWindow {size} {
    wm geometry . [calcWindowPlacement $size [winfo screenwidth .] [winfo screenheight .]]
}
