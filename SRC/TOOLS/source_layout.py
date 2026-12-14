"""Shared source graph: CODE is independently buildable; contracts never ship."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'SRC'
LEAN_SOURCE = SOURCE / 'LEAN'
CODE_MODULES = tuple('CODE.' + name for name in (
    'DevicePolicy', 'State', 'SparseGrid', 'LeanCalcCore', 'MathFunctions', 'Phase2', 'Phase2Tests',
    'AdvancedTests', 'Incremental', 'Features', 'Presentation', 'Stage3Tests',
    'OpenDocument', 'Excel', 'NativePersistence', 'Engine', 'FileFormats', 'Converters',
    'InterchangeTests', 'FeatureTests', 'View', 'Command', 'Loop', 'LeanCalc'))
SPEC_CATEGORIES = ('Privacy & Security', 'Stability', 'Correctness')
# Topological compile order; the reader-facing catalogue uses category order.
PRIMARY_SPEC_MODULES = tuple('SPECS.SPECS_FOR_HUMANS.' + name for name in (
    'Correctness.Arithmetic', 'Privacy & Security.CameraAndMicrophone', 'Privacy & Security.FileAndNetworkAccess',
    'Privacy & Security.SavingFiles',
    'Privacy & Security.Calculations', 'Stability.LimitsAndErrors', 'Correctness.SavingAndReopening',
    'Correctness.Editing'))
SECONDARY_SPEC_MODULES = tuple('SPECS.SECONDARY_SPECS.' + name for name in (
    'Correctness', 'Persistence', 'FilePrivacy', 'Privacy', 'Stability', 'Editing'))
SPEC_MODULES = (PRIMARY_SPEC_MODULES + ('SPECS.SPECS_FOR_HUMANS.LeanCalcSpec',) +
                SECONDARY_SPEC_MODULES + ('SPECS.LeanCalcSpec',))
PROOF_MODULES = ('PROOFS.LeanCalcProofs',)


def module_path(module, suffix='.lean'):
    return Path(*module.split('.')).with_suffix(suffix)


def check_layers():
    """Reject unlisted sources, wrong-layer imports, or an incomplete build order."""
    modules = CODE_MODULES + SPEC_MODULES + PROOF_MODULES
    # SPEC/Challenge.lean and SPEC/Challenge/ are the VeriApps Challenge (claims restated for
    # VeriLib's certificate), not part of the app's sources.
    actual = {p.relative_to(LEAN_SOURCE) for p in LEAN_SOURCE.rglob('*.lean') if '.lake' not in p.parts
              and p.relative_to(LEAN_SOURCE).parts[:2] not in (('SPEC', 'Challenge.lean'), ('SPEC', 'Challenge'))}
    expected = {module_path(module) for module in modules}
    if actual != expected:
        raise RuntimeError(f'Lean source manifest mismatch: extra={actual-expected}, missing={expected-actual}')
    seen = set()
    graph = {}
    allowed = {'CODE': {'CODE'}, 'SPECS': {'CODE', 'SPECS'}, 'PROOFS': {'CODE', 'SPECS', 'PROOFS'}}
    for module in modules:
        text = (LEAN_SOURCE / module_path(module)).read_text()
        imports = []
        for line in text.splitlines():
            line = line.split('--', 1)[0].strip()
            if line.startswith('import '):
                # One module per import line; «...» quotes a folder name containing spaces.
                imports.append(line.removeprefix('import ').strip().replace('«', '').replace('»', ''))
        layer = module.split('.')[0]
        for dependency in imports:
            if module.startswith('SPECS.SPECS_FOR_HUMANS.') and dependency.startswith('SPECS.'):
                if not dependency.startswith('SPECS.SPECS_FOR_HUMANS.'):
                    raise RuntimeError(f'User-facing specs must not import helper specs: {module} imports {dependency}')
            dep_layer = dependency.split('.')[0]
            if dep_layer in allowed:
                if dep_layer not in allowed[layer]:
                    raise RuntimeError(f'Forbidden dependency: {module} imports {dependency}')
                if dependency not in seen:
                    raise RuntimeError(f'Missing or out-of-order dependency: {module} imports {dependency}')
        graph[module] = imports
        seen.add(module)
    return graph
