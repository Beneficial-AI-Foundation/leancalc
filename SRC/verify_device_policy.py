#!/usr/bin/env python3
"""Check actual signing restrictions, not just the requested build settings.

This is packaging evidence. It does not prove macOS, foreign code, or other apps.
No camera/microphone is opened, enumerated, or requested by this checker.
"""
from pathlib import Path
import copy
import json
import plistlib
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
APP = ROOT / 'dist/LeanCalc.app'
CS_RUNTIME = 0x10000
CAPTURE_KEYS = {'com.apple.security.device.camera',
                'com.apple.security.device.audio-input',
                'com.apple.security.device.microphone'}
REQUIRED_EXCEPTIONS = {'com.apple.security.cs.disable-library-validation',
                       'com.apple.security.automation.apple-events'}


def validate(policy, signed, flags, info):
    if policy.get('hardenedRuntime') is not True or not flags & CS_RUNTIME:
        raise RuntimeError('Hardened Runtime must be requested and present in the signature')
    keys = policy.get('entitlements')
    if not isinstance(keys, list) or len(keys) != len(set(keys)) or set(keys) != REQUIRED_EXCEPTIONS:
        raise RuntimeError('Unexpected production signing permissions')
    if signed != {key: True for key in keys} or any(type(v) is not bool for v in signed.values()):
        raise RuntimeError('Actual signed entitlements differ from the Lean production policy')
    if CAPTURE_KEYS.intersection(signed):
        raise RuntimeError('Camera/microphone permissions must be absent')
    if {'NSCameraUsageDescription', 'NSMicrophoneUsageDescription'}.intersection(info):
        raise RuntimeError('The app must not request camera or microphone access')


def negative_controls():
    policy = {'hardenedRuntime': True, 'entitlements': sorted(REQUIRED_EXCEPTIONS)}
    signed = {key: True for key in policy['entitlements']}
    validate(policy, signed, CS_RUNTIME, {})
    trials = [(policy, signed, 0, {}),
              ({**policy, 'hardenedRuntime': False}, signed, CS_RUNTIME, {}),
              (policy, signed, CS_RUNTIME, {'NSCameraUsageDescription': 'test'}),
              (policy, signed, CS_RUNTIME, {'NSMicrophoneUsageDescription': 'test'})]
    for key in CAPTURE_KEYS:
        trials.append((policy, {**signed, key: True}, CS_RUNTIME, {}))
        changed = copy.deepcopy(policy)
        changed['entitlements'].append(key)
        trials.append((changed, {**signed, key: True}, CS_RUNTIME, {}))
    for trial in trials:
        try:
            validate(*trial)
        except RuntimeError:
            continue
        raise RuntimeError('Device-policy negative control unexpectedly passed')
    return len(trials)


def verify(app=APP):
    app = Path(app)
    binary = app / 'Contents/MacOS/LeanCalc'
    subprocess.run(['/usr/bin/codesign', '--verify', '--deep', '--strict', str(app)], check=True)
    policy = json.loads(subprocess.check_output([str(binary), '--device-policy'], text=True))
    details = subprocess.run(['/usr/bin/codesign', '-dvv', str(app)],
                             check=True, capture_output=True, text=True).stderr
    found = re.search(r'flags=0x([0-9a-fA-F]+)', details)
    if not found:
        raise RuntimeError('Cannot read code-signing flags')
    flags = int(found[1], 16)
    xml = subprocess.run(['/usr/bin/codesign', '-d', '--entitlements', ':-', str(app)],
                         check=True, capture_output=True).stdout
    signed = plistlib.loads(xml) if xml.strip() else {}
    info = plistlib.loads((app / 'Contents/Info.plist').read_bytes())
    validate(policy, signed, flags, info)
    # Direct capture-framework dependencies would invalidate the source audit.
    # This is deliberately not described as an exhaustive behavioral proof.
    forbidden = ('AVFoundation.framework/', 'AVFAudio.framework/', 'CoreAudio.framework/',
                 'AudioUnit.framework/', 'CoreMediaIO.framework/', 'QTKit.framework/')
    inspected = [binary, *sorted((app / 'Contents/Frameworks').glob('*.dylib'))]
    for executable in inspected:
        linked = subprocess.check_output(['/usr/bin/otool', '-L', str(executable)], text=True)
        if any(name in linked for name in forbidden):
            raise RuntimeError(f'Capture-framework dependency requires review: {executable.name}')
    controls = negative_controls()
    print(f'Device policy verified: Hardened Runtime; no camera/microphone entitlements or usage requests; '
          f'{len(inspected)} binaries checked; {controls} negative controls passed.')


if __name__ == '__main__':
    verify()
