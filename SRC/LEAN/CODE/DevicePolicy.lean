import Lean

/- The build reads this policy through --device-policy and uses it when signing
   the executable. verify_device_policy.py checks the resulting code signature.
   This describes permissions, not the implementation of macOS enforcement. -/
namespace DevicePolicy

inductive Device where
  | camera
  | microphone
  deriving DecidableEq

structure Policy where
  hardenedRuntime : Bool
  entitlements : List String

def production : Policy :=
  { hardenedRuntime := true
    entitlements := [
      -- The bundled Tcl/Tk libraries are ad-hoc signed, without a Team ID.
      "com.apple.security.cs.disable-library-validation",
      -- Preserve explicit Numbers import/export through Apple events.
      "com.apple.security.automation.apple-events"] }

/-- Permission required for capture under the modeled macOS policy. The extra
microphone key is also rejected, so neither microphone permission is granted. -/
def permitsCapture (policy : Policy) (device : Device) : Bool :=
  !policy.hardenedRuntime || match device with
    | .camera => policy.entitlements.contains "com.apple.security.device.camera"
    | .microphone => policy.entitlements.contains "com.apple.security.device.audio-input" ||
        policy.entitlements.contains "com.apple.security.device.microphone"

def json : Lean.Json := Lean.Json.mkObj [
  ("hardenedRuntime", Lean.toJson production.hardenedRuntime),
  ("entitlements", Lean.toJson production.entitlements)]

end DevicePolicy
