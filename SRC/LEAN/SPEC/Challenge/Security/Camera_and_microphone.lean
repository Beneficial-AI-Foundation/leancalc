import Challenge.Definitions.SPECS_FOR_HUMANS.Security.Devices

namespace LeanCalcProofs

/-- The checked build enables macOS protection without camera or microphone permission. If macOS enforces those signing settings, LeanCalc and libraries running inside its process cannot capture camera images or microphone audio. This does not cover separate apps such as Numbers, modified builds, or attempts that macOS refuses. -/
theorem no_camera_or_microphone_capture : LeanCalcSpec.no_camera_or_microphone_capture := sorry

end LeanCalcProofs
