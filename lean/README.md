# Theorem 1 in Lean

Lean 4 and Mathlib v4.37.0-rc2. This is a complete formal proof of Theorem 1 and Corollaries 2 and 3 of the [paper](../paper/sixteenth.pdf), including the certificates.

**To compare with the paper, read [MainStatement.lean](Sixteenth/MainStatement.lean).** It is short, has definitions only and imports nothing but Mathlib.

| Theorem | Statement | Paper |
| --- | --- | --- |
| `UnionClosedSixteenth.theorem1` | `Theorem1` | Theorem 1 |
| `UnionClosedSixteenth.corollary2` | `Corollary2` | Corollary 2, the equality cases |
| `UnionClosedSixteenth.corollary3` | `Corollary3` | Corollary 3, Frankl's conjecture at density at least 1/16 |

Every ground set is a finite type, and the theorems hold for all of them.

## Build

With [elan](https://github.com/leanprover/elan) installed, run in this folder

```sh
lake exe cache get && lake build --log-level=error && lake env lean Sixteenth/Audit.lean
```

The last part prints the statements and then the axioms of each theorem, from [Audit.lean](Sixteenth/Audit.lean). The output ends with lines such as

```text
'UnionClosedSixteenth.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Plain `lake build` works too. It also prints several hundred thousand copies of a warning that these files import Mathlib without using Lean's module system. This has no effect on the proofs.

With a prebuilt Mathlib, `LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh` makes a clean build with warnings as errors and compares the statements and axioms with [audit.txt](audit.txt).

## What is trusted

- The definitions in `MainStatement.lean`, the Lean kernel and Mathlib.
- The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`.
- The kernel evaluates the certificate test itself, through `decide +kernel`. `gen.py`, which copies the numbers from `../checks/certificates` into Lean, is not trusted.
- The edge-isoperimetric inequality is proved here, not assumed.

## Where to find each step

| Paper | File |
| --- | --- |
| Section 2, cube estimates | `Cube`, `Iso` |
| Section 3, Lemma 6 and the transfer inequality | `Smooth`, `Down`, `Core`, `Transfer`, `Strict` |
| Section 4, the certificates and the estimates for one layer | `Statement`, `Check`, `DataLow`, `DataMain`, `DataFourth`, `Sound`, `Layer`, `Main` |
| Section 5, reduction | `Final` (identifying points, adding the empty set), `Normal`, `Count` (at most six points) |
| Section 6, small links and the order of deletion | `Cylinder`, `Chain` |
| Section 7, cuts and the sum over the layers | `Chain`, `Numeric` |
| Section 8, comparison with 1/16 | `Numeric`, `Count` (seven and eight points) |

The formal proof follows the paper with four changes of organization.

- Families on the remaining points are extended freely over the deleted ones, so all of them live on one cube.
- The sum over the layers is a recursion for the density and the score of the remaining family, one deleted point at a time.
- One-point members are treated together with the pairs instead of being factored out first.
- For 13 residual points the bound is computed exactly. From 14 on it is the estimate of Section 8.

The averaging argument and the count of residues follow [richcfno1's mathematical write-ups](https://github.com/richcfno1/formal-math-studies/tree/1380a1a24219bd3ab957440bea20a5d80328a0fe/studies/union-closed-cube-density). Their Lean files were not copied or consulted.
