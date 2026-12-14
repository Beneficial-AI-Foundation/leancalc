# Changelog

## 0.6.2-poc.4 (2026-12-14)

- macOS download for Apple silicon (`LeanCalc-macos-arm64.zip`), built by VeriLib next to the Linux one,
  signed with the Beneficial AI Foundation Apple Developer ID and notarized by Apple. Bundle identifier
  `org.baif.leancalc`, document type `org.baif.leancalc.workbook` (were `local.productivity.*`).
- From metegmark/leancalc (a644cce, ebaf1fc): the MIT licence, and the device policy: the app is signed
  with the hardened runtime and only the entitlements of `DevicePolicy.production` (no camera or
  microphone), proved in the Security.Devices specification and checked against the actual signature
  by `SRC/verify_device_policy.py`.

## 0.6.2-poc.3

- The Linux release VeriApps listed before.
