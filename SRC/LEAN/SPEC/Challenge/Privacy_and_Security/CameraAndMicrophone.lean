import Challenge.Definitions.SPECS_FOR_HUMANS.Privacy_and_Security.CameraAndMicrophone

namespace LeanCalcProofs

/-- LeanCalc's security settings, as written in its source, turn on macOS's built-in app protection and do not ask for permission to use the camera or microphone. If the copy you run was built with exactly these settings, and macOS blocks camera and microphone use for apps without that permission, LeanCalc cannot record pictures or sound. The proof covers only the settings: not macOS, the build process, modified copies, or other apps such as Numbers. -/
theorem no_camera_or_microphone_capture : LeanCalcSpec.no_camera_or_microphone_capture := sorry

end LeanCalcProofs
