# Comparing the Lean environment with the proof export

The two traversals agreed on every name for every root. One traversal read the Lean kernel environment of a fresh build and the other reconstructed references from the JSONL output of `leanexport`. The counts include Lean and Mathlib. Each row includes the root itself, and rows overlap.

| Theorem | All constants | Theorems | Project constants | Project theorems |
| --- | ---: | ---: | ---: | ---: |
| 1.1 | 77284 | 61040 | 13596 | 11298 |
| 1.2 | 77470 | 61204 | 13780 | 11460 |
| 1.3 | 77354 | 61017 | 13401 | 11071 |
| 1.4 | 73584 | 57878 | 9963 | 8240 |

The four lists contain 305,692 root–dependency pairs and 81,375 distinct constants, including 64,337 theorems. The export includes 1,095 additional recursors grouped with inductive types, giving 82,470 declarations. See the [checker comparison](ProofChecks.md).

This check covers dependencies. The kernel and the independent checkers establish type correctness. The [statement review](review/Delivery.md) addresses mathematical meaning. Each traversal starts from the full type and proof term. It includes constructors of inductive types and the inductive group associated with each recursor, following `ConstantInfo.getUsedConstantsAsSet` in Lean 4.36.0.

## Reproduce the comparison

After the [build](../README.md), run all three blocks in the same Bash session. They use Python 3 with its standard library. Temporary files stay outside the project and the full export passes through a pipe.

### 1. Read the kernel environment

```sh
set -euo pipefail
umask 077
export LEAN_NUM_THREADS=1
dir=$(mktemp -d)
echo "$dir"
cat > "$dir/Reach.lean" <<'LEAN'
import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let original ← importModules #[{ module := `NavierStokes }] {}
  let kernel := original.toKernelEnv
  for root in #[`NavierStokes.boundaryTracking, `NavierStokes.boundaryDensity,
      `NavierStokes.interiorTracking, `NavierStokes.interiorDensity] do
    let mut queue := #[root]
    let mut visited : Std.HashSet Name := {}
    let mut theorems := 0
    let mut axioms := 0
    while !queue.isEmpty do
      let n := queue.back!
      queue := queue.pop
      if visited.contains n then continue
      visited := visited.insert n
      let some c := kernel.find? n | throw <| IO.userError s!"missing declaration {n}"
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"unsafe or partial {n}"
      if c.isTheorem then
        unless (c.value? (allowOpaque := true)).isSome do
          throw <| IO.userError s!"missing body {n}"
        theorems := theorems + 1
      if let .axiomInfo _ := c then
        unless #[`propext, `Classical.choice, `Quot.sound].contains n do
          throw <| IO.userError s!"unexpected axiom {n}"
        axioms := axioms + 1
      for dep in c.getUsedConstantsAsSet do
        if !visited.contains dep then queue := queue.push dep
    for n in visited do
      IO.println s!"{root}\t{n.toString false}"
    IO.eprintln s!"{root} {visited.size} constants {theorems} theorems {axioms} axioms"
LEAN
lake env lean -j1 -DautoImplicit=false --run "$dir/Reach.lean" > "$dir/lean.tsv"
```

### 2. Parse the export one record at a time

The recorded export used integer indices for 15,986,670 expressions. Arrays store subexpression references. Each expression is visited at most once per root. Index zero is a `Sort` with no constant references. Universe levels and bound variables contain no constant references of their own.

```sh
cat > "$dir/ReadExport.py" <<'PYTHON'
"""Read the Lean 4.36.0 export one JSON record at a time."""
import array
import hashlib
import json
import sys

roots = ("boundaryTracking", "boundaryDensity", "interiorTracking", "interiorDensity")
names = {0: ""}
kinds, edges = {}, {}
left, right = array.array("i"), array.array("i")
other = {}
sha = hashlib.sha256()

# A negative index refers to a constant name. The rest refer to expressions.
def declare(kind, data):
    n = data["name"]
    assert n > 0 and n not in kinds
    assert not data.get("isUnsafe") and data.get("safety", "safe") == "safe"
    deps = [data["type"]]
    if kind in ("def", "opaque", "thm"):
        deps.append(data["value"])
    if kind == "types":
        deps.extend(-k for k in data["ctors"])
    if kind == "recs":
        deps.extend(-k for k in data["all"])
    kinds[n], edges[n] = kind, deps

for line in sys.stdin.buffer:
    sha.update(line)
    row = json.loads(line)
    if "in" in row:
        p = row.get("str") or row["num"]
        prefix = names[p["pre"]]
        leaf = p["str"] if "str" in p else str(p["i"])
        names[row["in"]] = (prefix + "." if prefix else "") + leaf
    elif "ie" in row:
        i = row.pop("ie")
        assert i == len(left)
        (kind, x), = row.items()
        if kind == "app":
            a, b = x["fn"], x["arg"]
        elif kind == "const":
            a, b = -x["name"], 0
        elif kind == "proj":
            a, b = -x["typeName"], x["struct"]
        elif kind in ("forallE", "lam", "letE"):
            a, b = x["type"], x["body"]
            if kind == "letE":
                other[i] = x["value"]
        else:
            assert kind in ("sort", "bvar", "natVal", "strVal")
            a, b = 0, 0
        assert i or kind == "sort"
        left.append(a)
        right.append(b)
    elif "inductive" in row:
        for kind, group in row["inductive"].items():
            assert kind in ("types", "ctors", "recs")
            for data in group:
                declare(kind, data)
    elif "il" not in row and "meta" not in row:
        (kind, data), = row.items()
        assert kind in ("def", "thm", "axiom", "opaque", "quot")
        declare(kind, data)

print("SHA-256", sha.hexdigest(), file=sys.stderr)
assert len(kinds) == 82470
reached = set()
for suffix in roots:
    root = "NavierStokes." + suffix
    n, = [k for k in kinds if names[k] == root]
    queue, used, seen = [-n], set(), bytearray(len(left))
    while queue:
        i = queue.pop()
        if i < 0:
            if -i not in used:
                used.add(-i)
                queue.extend(edges[-i])
        elif i and not seen[i]:
            seen[i] = 1
            queue.extend((left[i], right[i]))
            if i in other:
                queue.append(other[i])
    assert {names[k] for k in used if kinds[k] == "axiom"} == {
        "propext", "Classical.choice", "Quot.sound"}
    assert len({names[k] for k in used}) == len(used)
    print(root, len(used), sum(kinds[k] == "thm" for k in used), file=sys.stderr)
    for k in used:
        print(root, names[k], sep="\t")
    reached.update(used)
assert len(reached) == 81375
assert {kinds[k] for k in set(kinds) - reached} == {"recs"}
PYTHON
lake env leanexport NavierStokes -- \
  NavierStokes.boundaryTracking NavierStokes.boundaryDensity \
  NavierStokes.interiorTracking NavierStokes.interiorDensity |
  python3 -I "$dir/ReadExport.py" > "$dir/export.tsv"
```

### 3. Compare names

Each record contains a fully qualified root name, a tab, a fully qualified dependency name and a newline. Sort by byte value and check both the line count and uniqueness so that duplicates cannot hide an omission. The previous digest covered the proof stream. This one covers the sorted pairs.

```sh
for side in lean export; do
  LC_ALL=C sort -u "$dir/$side.tsv" > "$dir/$side.sorted"
  test "$(wc -l < "$dir/$side.tsv")" -eq 305692
  test "$(wc -l < "$dir/$side.sorted")" -eq 305692
done
cmp "$dir/lean.sorted" "$dir/export.sorted"
sha256sum "$dir/lean.sorted" "$dir/export.sorted"
```

Both sorted lists had SHA-256 `5c0e1e903934bde249884282e2a0de561385b981e940fa89526a29ab64f40cbb`. The comparison exited with status 0 and no output.
