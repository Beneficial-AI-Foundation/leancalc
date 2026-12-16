"""Shared source graph: CODE is independently buildable; contracts never ship."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
SOURCE = ROOT / 'SRC'
LEAN_SOURCE = SOURCE / 'LEAN'
CODE_MODULES = tuple('CODE.' + name for name in (
    'DevicePolicy', 'SparseGrid', 'LeanCalcCore', 'MathFunctions', 'Phase2', 'Phase2Tests',
    'AdvancedTests', 'Incremental', 'Features', 'Presentation', 'Stage3Tests',
    'OpenDocument', 'Excel', 'NativePersistence', 'FileFormats', 'InterchangeTests',
    'FeatureTests', 'LeanCalc'))
SPEC_CATEGORIES = ('Security', 'Privacy', 'Stability', 'Correctness')
# Topological compile order; the reader-facing catalogue uses category order.
PRIMARY_SPEC_MODULES = tuple('SPEC.SPECS_FOR_HUMANS.' + name for name in (
    'Correctness.Arithmetic', 'Security.Devices', 'Security.Effects', 'Privacy.FileSaving',
    'Privacy.Calculation', 'Stability.Bounds', 'Correctness.Persistence',
    'Correctness.Editing'))
SECONDARY_SPEC_MODULES = tuple('SPEC.SECONDARY_SPECS.' + name for name in (
    'Correctness', 'Persistence', 'FilePrivacy', 'Privacy', 'Stability', 'Editing'))
SPEC_MODULES = (PRIMARY_SPEC_MODULES + ('SPEC.SPECS_FOR_HUMANS.LeanCalcSpec',) +
                SECONDARY_SPEC_MODULES + ('SPEC.LeanCalcSpec',))
PROOF_MODULES = ('PROOF.LeanCalcProofs',)


def module_path(module, suffix='.lean'):
    return Path(*module.split('.')).with_suffix(suffix)


def check_layers():
    """Reject unlisted sources, wrong-layer imports, or an incomplete build order."""
    modules = CODE_MODULES + SPEC_MODULES + PROOF_MODULES
    # SPEC/Challenge.lean and SPEC/Challenge/ are the VeriApps Challenge (claims ending in
    # `:= sorry`, checked by VeriLib's Lean Comparator), not part of the app's sources.
    challenge = (Path('SPEC/Challenge.lean'), Path('SPEC/Challenge'))
    actual = {p.relative_to(LEAN_SOURCE) for p in LEAN_SOURCE.rglob('*.lean') if '.lake' not in p.parts
              and not any(p.relative_to(LEAN_SOURCE) == c or c in p.relative_to(LEAN_SOURCE).parents for c in challenge)}
    expected = {module_path(module) for module in modules}
    if actual != expected:
        raise RuntimeError(f'Lean source manifest mismatch: extra={actual-expected}, missing={expected-actual}')
    seen = set()
    graph = {}
    allowed = {'CODE': {'CODE'}, 'SPEC': {'CODE', 'SPEC'}, 'PROOF': {'CODE', 'SPEC', 'PROOF'}}
    for module in modules:
        text = (LEAN_SOURCE / module_path(module)).read_text(encoding='utf-8')
        imports = []
        for line in text.splitlines():
            line = line.split('--', 1)[0].strip()
            if line.startswith('import '):
                imports.extend(line.removeprefix('import ').split())
        layer = module.split('.')[0]
        for dependency in imports:
            if module.startswith('SPEC.SPECS_FOR_HUMANS.') and dependency.startswith('SPEC.'):
                if not dependency.startswith('SPEC.SPECS_FOR_HUMANS.'):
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
