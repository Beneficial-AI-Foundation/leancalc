import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy_and_Security.FileAndNetworkAccess

namespace LeanCalcProofs

/-- If the contents of a .lcalc file have been loaded but turn out to be unreadable, the part of LeanCalc that interprets them only reports the error; it does not touch any file or the network. -/
theorem native_read_error_is_effect_free : LeanCalcSpec.native_read_error_is_effect_free := sorry

/-- If you close the Open window without choosing a file, LeanCalc does nothing at all: nothing it remembers changes, and it reads no file, writes no file and draws nothing. -/
theorem cancelled_open_does_nothing : LeanCalcSpec.cancelled_open_does_nothing := sorry

/-- LeanCalc's logic asks for a file to be written only during Save, Save As, an Export or Print to PDF, or when New, Open, Import ODS, Close or Quit first offer to save unsaved changes. No other command ever asks for a file to be written, whatever you type and whatever answers it receives. Starting the app is not covered by this promise. The promise is about what LeanCalc's own logic requests; the window toolkit and the file converters it calls are outside it. One thing is stored outside this promise: Close and Quit remember the window's size, through a separate tool that can store a window size and nothing else. -/
theorem only_save_and_export_write_files : LeanCalcSpec.only_save_and_export_write_files := sorry

/-- LeanCalc's logic asks to read a file's contents only while opening or importing a file, while inserting a PNG image (it reads the picture you choose), while saving (to check whether the file on disk has changed), when New, Close or Quit first offer to save, or when the app is started with a file. No other command ever asks to read a file, whatever you type and whatever answers it receives. The promise is about what LeanCalc's own logic requests; the window toolkit and the file converters it calls are outside it. -/
theorem only_open_import_and_save_read_files : LeanCalcSpec.only_open_import_and_save_read_files := sorry

/-- Your workbook is handed to a file converter, which is how it reaches Excel, OpenDocument and Apple Numbers formats, only while opening a file, saving, or importing or exporting ODS. That includes New, Close and Quit when they first offer to save, and starting the app with a file. No other command ever hands data to a converter, whatever you type and whatever answers it receives. What a converter then does is outside this promise. -/
theorem converters_run_only_when_opening_or_saving : LeanCalcSpec.converters_run_only_when_opening_or_saving := sorry

/-- Which file your workbook is tied to changes only when you open or import a file, save, or start a new workbook, close or quit. No other command changes the file name that a plain Save will write to, or what LeanCalc remembers about that file on disk, whatever you type and whatever answers it receives. Starting the app is not covered. -/
theorem only_file_commands_change_the_file_record : LeanCalcSpec.only_file_commands_change_the_file_record := sorry

end LeanCalcProofs
