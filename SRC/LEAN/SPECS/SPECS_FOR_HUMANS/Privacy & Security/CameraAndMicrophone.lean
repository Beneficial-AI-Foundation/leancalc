import CODE.DevicePolicy

/-!
# Camera and microphone: checked policy and conditional enforcement

The production signing settings come from CODE.DevicePolicy. The build checks
the executable's actual Hardened Runtime flag and signed entitlements against
that policy after final bundle assembly. These external checks are not Lean proofs.

The trace below represents successful capture events in the LeanCalc process,
including loaded libraries. OS enforcement is an explicit premise, not an axiom
or a proof of macOS. Separate processes (including Numbers), re-signed/tampered
builds, camera enumeration and attempted-but-denied requests are outside this
capture theorem. No correspondence theorem for the complete app's IO exists.
-/

namespace LeanCalcSpec

/-- Platform assumption: every successful capture in the observed process must
be allowed by its signing policy. This rule is parameterized by arbitrary policy;
it does not assume that the trace is empty or that capture is always denied. -/
def DevicePolicyEnforced (policy : DevicePolicy.Policy)
    (captures : List DevicePolicy.Device) : Prop :=
  ∀ device, device ∈ captures → DevicePolicy.permitsCapture policy device = true

/--PRIMARY SPEC
LeanCalc's security settings, as written in its source, turn on macOS's built-in app
protection and do not ask for permission to use the camera or microphone. If the copy you
run was built with exactly these settings, and macOS blocks camera and microphone use for
apps without that permission, LeanCalc cannot record pictures or sound. The proof covers
only the settings, not macOS, the build process, modified copies, or other apps such as
Numbers. This promise is about macOS only. Nothing about the camera or microphone is
proved on Windows or Linux. The same settings switch off library validation, so the app
may load libraries that its developer did not sign. They also let LeanCalc ask macOS for
permission to control other apps such as Numbers.
-/
def no_camera_or_microphone_capture : Prop :=
  (DevicePolicy.production.hardenedRuntime = true ∧
    ∀ device, DevicePolicy.permitsCapture DevicePolicy.production device = false) ∧
  (∀ captures, DevicePolicyEnforced DevicePolicy.production captures →
    DevicePolicy.Device.camera ∉ captures ∧ DevicePolicy.Device.microphone ∉ captures)

end LeanCalcSpec
