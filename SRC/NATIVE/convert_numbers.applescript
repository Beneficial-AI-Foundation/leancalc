-- Inputs are argv data, never interpolated into AppleScript source.
-- The caller passes a private temporary copy, never the user's open document.
on run argv
    set sourceFile to POSIX file (item 1 of argv)
    set outputFile to POSIX file (item 2 of argv)
    set outputKind to item 3 of argv
    -- Bug 13 of 12 December 2026: a Numbers that is waiting on a window of its own answers
    -- nothing. Ask it one small question first, so that this is reported in seconds and
    -- by name instead of as a two-minute timeout in the middle of the conversion.
    try
        with timeout of 15 seconds
            tell application "/Applications/Numbers.app" to count documents
        end timeout
    on error errorMessage number errorNumber
        if errorNumber is -1712 then
            error "Numbers is not responding. It may be waiting on a window of its own. Switch to Numbers, deal with it, and try again." number errorNumber
        end if
        error errorMessage number errorNumber
    end try
    with timeout of 120 seconds
        tell application "/Applications/Numbers.app"
            set convertedDocument to open sourceFile
            try
                if outputKind is "numbers" then
                    save convertedDocument in outputFile
                else
                    -- Leave out Numbers' own "Export Summary" index sheet: it is not part of the document.
                    try
                        export convertedDocument to outputFile as Microsoft Excel with properties {exclude summary worksheet:true}
                    on error
                        export convertedDocument to outputFile as Microsoft Excel
                    end try
                end if
                close convertedDocument saving no
            on error errorMessage number errorNumber
                try
                    close convertedDocument saving no
                end try
                error errorMessage number errorNumber
            end try
        end tell
    end timeout
end run
