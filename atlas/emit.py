"""Produce closed Lean verification obligations from the solver output."""
import argparse
from atlas import examples


def lean_list(items):
    return "[" + ", ".join(str(x).lower() for x in items) + "]"


def emit(row):
    name = row['case'] + str(row['dimension'])
    key = {v: i for i, v in enumerate(row['variables'])}
    lines = []
    for r in row['equations']:
        indices = lean_list(key[v] for v in r['variables'])
        lines.append(f"  ({indices}, {str(r['rhs']).lower()})")
    laws = ',\n'.join(lines)
    print(f"\nnamespace {name}\ndef laws : List Law := [\n{laws}]")
    support = set(row['certificate'])
    if row['result'] == 'witness':
        active = lean_list(sorted(key[v] for v in support))
        print(f"def assignment (i : Nat) : Bool := ({active} : List Nat).contains i")
        print("theorem checked : Nonempty (World laws) := ⟨⟨assignment, rfl⟩⟩")
    else:
        mask = lean_list(r['label'] in support for r in row['equations'])
        print(f"def mask : List Bool := {mask}")
        print("theorem checked : ¬ Nonempty (World laws) := obstruction laws mask rfl")
    print(f"#print axioms checked\nend {name}")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-dim', type=int, default=4)
    a = p.parse_args()
    if a.max_dim < 2:
        p.error('dimension must be at least two')
    print('import Worlds\nopen Worlds\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000')
    for row in examples(a.max_dim, systems=True):
        emit(row)
