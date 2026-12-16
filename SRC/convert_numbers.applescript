-- Inputs are argv data, never interpolated into AppleScript source.
-- The caller passes a private temporary copy, never the user's open document.
on run argv
    set sourceFile to POSIX file (item 1 of argv)
    set outputFile to POSIX file (item 2 of argv)
    set outputKind to item 3 of argv
    with timeout of 120 seconds
        tell application "/Applications/Numbers.app"
            set convertedDocument to open sourceFile
            try
                if outputKind is "numbers" then
                    save convertedDocument in outputFile
                else
                    export convertedDocument to outputFile as Microsoft Excel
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
