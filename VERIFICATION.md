# Verification record

This file records the checks that were run on exactly the tree in the commit that adds this file
(the Lean sources, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` as committed).
All checks were run on 16 December 2026 on a Linux machine with 4 cores and 15 GB of RAM,
one heavy job at a time.

Toolchain: `leanprover/lean4:v4.33.1`. Mathlib: commit
`0df444a360eaa60ab8c11dca51a86af692955474` (with the dependency revisions in
`lake-manifest.json`), prebuilt.

## 1. Full build

```sh
rm -rf .lake/build
lake build
```

* Result: `Build completed successfully (8827 jobs)`, exit code 0.
* `error:` lines in the output: **0**. (There are 1270 linter warnings, mostly unused variables
  and long lines; none affects soundness.)
* All 120 library modules produced `.olean` files.
* Wall time **556 s** (about 9.3 minutes); peak memory of a single process **8.5 GB**.

## 2. Statements and axioms

```sh
lake env lean Statements.lean
```

Exit code 0, wall time 4.5 s. Output:

```
'OverfullStatements.overfull_conjecture_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'OverfullStatements.overfull_explicit_99' depends on axioms: [propext, Classical.choice, Quot.sound]
'OverfullStatements.one_factorization_conjecture_large' depends on axioms: [propext, Classical.choice, Quot.sound]
'OverfullStatements.one_factorization_94' depends on axioms: [propext, Classical.choice, Quot.sound]
'OverfullExplicit.SiteFormOF.site_forward_99' depends on axioms: [propext, Classical.choice, Quot.sound]
'OverfullExplicit.FinalE99.overfull_explicit_99' depends on axioms: [propext, Classical.choice, Quot.sound]
'OverfullExplicit.SiteForm1F.site_main_94' depends on axioms: [propext, Classical.choice, Quot.sound]
'OverfullExplicit.Palette.AbsGlue.DN.one_factorization_94' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Each theorem of `Statements.lean` is proved by `exact` with the corresponding library theorem,
so the restated statements (with the definitions written out in that file) are definitionally
those of the library.

## 3. Source scan

```sh
grep -rnE 'sorry|native_decide|^axiom|^\s*axiom\s|@\[extern|implemented_by' \
  --include=*.lean OverfullExplicit OverfullExplicit.lean Statements.lean
```

Result: **no matches**. (The sources use `decide +kernel` once, in
`OverfullExplicit/Leaves/Circuits.lean`; that tactic produces a proof term checked by the kernel
and introduces no axiom.)

## 4. Independent re-checking

The tools were built from source:

| tool | source | revision |
|---|---|---|
| `leanchecker` | ships with Lean v4.33.1 | toolchain |
| `lean4lean` | github.com/digama0/lean4lean | `61ff34d` (toolchain v4.33.1) |
| `lean4export` | github.com/leanprover/lean4export | `15f6055` (export format 3.1.0) |
| `nanoda` | github.com/ammkrn/nanoda_lib | `7aa17cf` |

### 4a. `leanchecker` (Lean's kernel, replaying the `.olean` files)

For each of the 120 library modules `M`, one at a time:

```sh
lake env leanchecker -v M
```

Result: **all 120 modules exit 0**. Total wall time about 645 s; at most 8.3 s and 6.6 GB per
module. Each run replays the declarations of module `M` through the kernel; together the runs
cover every declaration of the library. (Mathlib itself was not re-checked.) The root module
`OverfullExplicit`, which only imports the other modules and declares nothing, was not checked
separately: invoking `leanchecker` on it ran out of memory (about 13 GB) on this machine.

### 4b. `lean4lean` (a kernel reimplementation written in Lean)

For each of the 120 library modules `M`, one at a time:

```sh
lake env lean4lean -v M
```

Result: **all 120 modules exit 0**, reporting 9036 checked declarations in total. Total wall
time 614 s; at most 8.3 s and 6.1 GB per module.

### 4c. `nanoda` (an independent kernel written in Rust), on the headline theorems

```sh
lake env lean4export OverfullExplicit.SiteForm -- \
  OverfullExplicit.SiteFormOF.site_forward_99 OverfullExplicit.SiteForm1F.site_main_94 \
  OverfullExplicit.FinalE99.overfull_explicit_99 \
  OverfullExplicit.Palette.AbsGlue.DN.one_factorization_94 > export.ndjson
nanoda_bin nanoda.json
```

The export contains the four headline theorems and all their transitive dependencies, including
the parts of Lean core and Mathlib they use (487 MB; export took 31 s). `nanoda.json` sets
`permitted_axioms = ["propext", "Classical.choice", "Quot.sound"]`,
`unpermitted_axiom_hard_error = true`, `nat_extension = true`, `string_extension = true`,
`num_threads = 2`, and pretty-prints the four theorems.

Result: exit 0, wall time 33 s, peak memory 1.2 GB:

```
Checked 41426 declarations with no errors
```

The pretty-printed statements match those in the README, and the only axioms in the export are
`propext`, `Quot.sound` and `Classical.choice`.
