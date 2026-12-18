#!/usr/bin/env python3
"""Rebuild SRC/specifications.json and specs.csv from the Lean spec files.
Run after adding, removing or rewording a spec."""
import json, re, subprocess, sys
from pathlib import Path
from source_layout import LEAN_SOURCE, SPEC_MODULES, module_path

ROOT = Path(__file__).resolve().parents[2]

def main():
    catalogue = ROOT / 'SRC/specifications.json'
    # A secondary spec keeps the group it was given by hand.
    groups = {item['name']: item['group'] for item in json.loads(catalogue.read_text()) if 'group' in item}
    items = []
    for module in SPEC_MODULES:
        text = (LEAN_SOURCE / module_path(module)).read_text()
        for kind, description, name in re.findall(
                r'/--(PRIMARY|SECONDARY) SPEC\s+((?:(?!-/).)*)-/\s*def (\w+) : Prop :=', text, re.S):
            item = {'name': name, 'group': groups.get(name, module.split('.')[2])}
            item.update(description=' '.join(description.split()), module=module, kind=kind.lower())
            items.append(item)
    (ROOT / 'SRC/specifications.json').write_text(json.dumps(items, indent=2, ensure_ascii=False) + '\n')
    subprocess.run([sys.executable, str(ROOT / 'SRC/TOOLS/specs_csv.py'), '--output', str(ROOT / 'specs.csv')], check=True)
    print(f'{len(items)} specs catalogued')

if __name__ == '__main__':
    main()
