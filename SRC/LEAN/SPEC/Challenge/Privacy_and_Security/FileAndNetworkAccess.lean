import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy_and_Security.FileAndNetworkAccess

namespace LeanCalcProofs

/-- If LeanCalc cannot make sense of a .lcalc file you open, for example because it is damaged, the part of LeanCalc that interprets its contents stops with an error and does nothing else. That part reads no other file, writes no file and uses no network. It runs after the file has been read, and this promise covers only that part. -/
theorem native_read_error_is_effect_free : LeanCalcSpec.native_read_error_is_effect_free := sorry

/-- If you cancel the Open window without choosing a file, LeanCalc does nothing more. It reads and writes no file, draws nothing, and leaves your workbook, selection, clipboard and file details as they were. -/
theorem cancelled_open_does_nothing : LeanCalcSpec.cancelled_open_does_nothing := sorry

/-- Once the app has started, LeanCalc's own logic asks for a file to be written only during Save, Save As, Export PDF or another Export, New, Open, Import ODS, Close or Quit. No other command ever does, whatever you type and whatever answers it receives. The last five are included because they may first offer to save your changes. What the window toolkit and the file converters do is not covered. Close and Quit also store the window's size, outside this promise. -/
theorem only_save_and_export_write_files : LeanCalcSpec.only_save_and_export_write_files := sorry

/-- Once the app has started, LeanCalc's own logic asks to read a file's contents only during Open, an Import command, Insert > PNG image, Save, Save As, New, Close or Quit. No other command ever does, whatever you type and whatever answers it receives. New, Close and Quit are included because they may first offer to save. What the window toolkit and the file converters do is not covered. -/
theorem only_open_import_and_save_read_files : LeanCalcSpec.only_open_import_and_save_read_files := sorry

/-- Once the app has started, LeanCalc's own logic hands your workbook or file contents to the Excel, OpenDocument and Numbers converters only during Open, Save, Save As, Import or Export ODS, New, Close or Quit. No other command ever does, whatever you type and whatever answers it receives. New, Close and Quit are included because they may first offer to save. What a converter then does is not covered. -/
theorem converters_run_only_when_opening_or_saving : LeanCalcSpec.converters_run_only_when_opening_or_saving := sorry

/-- Apart from starting the app, which is not covered, the file your workbook is tied to can change only when you use Open, Import ODS, Save, Save As, New, Close or Quit. No other command changes which file a plain Save writes to, or what LeanCalc remembers about that file, whatever you type and whatever answers it receives. -/
theorem only_file_commands_change_the_file_record : LeanCalcSpec.only_file_commands_change_the_file_record := sorry

end LeanCalcProofs
