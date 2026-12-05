# Stone's conjecture for n ≤ 7: Lean 4 formalization, STATUS

Started 2026-12-04. Last updated 2026-12-05.

Build: `export PATH=$HOME/.elan/bin:$PATH; lake build` (or `./build.sh`, which shows only errors).
Toolchain: leanprover/lean4:v4.37.0-rc2, Mathlib v4.37.0-rc2.

## Main theorem
`Stone.stone_conjecture_le_seven` in `Stone7/Main.lean`:

```lean
theorem stone_conjecture_le_seven {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 7)
    (A : Matrix ι ι ℝ) (hE : E0f A) (hQ : Q0 A) : P0 A
```

There is also `stone_conjecture_fin` for `Matrix (Fin n) (Fin n) ℝ` with `n ≤ 7`.

The definitions in `Stone7/Defs.lean` are the standard ones:
- `E0 A`: every nonzero `z ≥ 0` has an `i` with `z i > 0` and `(A z) i ≥ 0`.
- `E0f A`: every principal pivot transform of `A` is `E0`. A PPT is given by the graph-exchange relation `IsPivot`. `Pivot.E0f_iff` checks that this matches "every valid `ppt A S` is `E0`".
- `Q0 A`: if `LCP(q, A)` is feasible, it is solvable.
- `P0 A`: every principal minor is ≥ 0.

## Status
See the bottom of this file for the result of the latest full build and `#print axioms`.

- Every module is sorry-free and adds no axioms.
- `native_decide` is used only in `Stone7/Checks.lean`, three times: `check42`, `check52`, `check43`. Each one evaluates the Boolean checker `checkAll m p` of `Engine.lean`. This is the disclosed computational part. In this toolchain each `native_decide` call adds its own auxiliary axiom, `Stone.checkXY._native.native_decide.ax_1_1`, which asserts the result of the compiled evaluation (in effect, trust in the Lean compiler). The module comment in `Checks.lean` still says `Lean.ofReduceBool`, the name older toolchains used. Treat that comment as stale; it was left unedited so the 30-minute check build did not have to be re-run.

## Route (differs from the paper in the finite part; see "Deviations")
1. Canonical form (Cor. 3.7): a counterexample has a pivot which, after relabelling and row scaling, is a frame of size m.
2. The toolkit gives:
   - m ≥ 4 (Theorem 4.7);
   - p = n − m ≥ 2 (Theorem 4.10, p = 0 and p = 1).
3. For n ≤ 7 this leaves (m, p) ∈ {(4,2), (5,2), (4,3)}. A single checker, written for general m and p, excludes all three:
   - **Admissible row types** (Lemma 7.2): conditions R1–R3, using a Laplace-recursive sign calculus, plus the window form of Theorem 4.1.
   - **Chain conditions** R4–R6 (Lemma 7.3), applied in M and in the dual frame.
   - **LCP propagation** (Lemma 7.4) with Cao's test vectors q^(j).
   - **Deletion** (Section 6, which uses the induction hypothesis): zero columns whose pairs are settled. Version A uses order-3 minors on {i, Z, k} in M and M^α. Version B is the paper's Definition 6.4, via GP and DIAG.
   - **The two remaining form-(A) patterns** (`special_false`).
4. Strong induction on the order (`stone_below`).

## Modules
- `Defs`: minor, IsPivot, E0, E0f, Q0, P0, F1.
- `Pivot`:
  - pivot existence, uniqueness and composition; the principal minor identity;
  - invariance of E0f and Q0 under pivots; affine pivot; `E0f_iff`.
- `Block`: block formula (2.1) from a γ-inverse; minors of order 1–3; minors under embeddings.
- `Transport`: relabelling, positive row scaling, principal submatrices (Lemma 2.3).
- `Cycle`: least negative minor; proper minors vanish; cycle lemma (shortest closed walk).
- `Frame`: frames on `Fin m ⊕ κ`; det of the cycle matrix; `frame_of_core`; canonical form (Cor. 3.7).
- `FrameFormulas`: M^α explicitly; det(M^α)_J = −det M_{α∆J}; E1, E2; frames stable under pivots; dual frame.
- `Toolkit`: Lemma 4.6 (1)–(5): test vectors, chain-peeling, chain-breaking, boundedness; chains.
- `Jacobi`: adjacent positive arcs (Thm 4.7), m ≥ 4, support restriction (Thm 4.1).
- `Cut`: cut-peeling (Lemma 4.9).
- `Codim1`: parity of k₊ (Lemma 3.2), window form of Thm 4.1, p = 0 and p = 1 (Thm 4.10).
- `SignCalc`: sign sets `SS` and the Laplace-recursive sign of a determinant (`piDet`), with soundness.
- `Engine`: the computable checker (row types, chain features, L4 branches and closure, deletion rules, fast layer).
- `RowType`: soundness of admissible row types (Lemma 7.2, any m), including pure-cycle rigidity (`rigid`).
- `ChainSound`: soundness of R4–R6 in M and in the dual frame.
- `L4Sound`: soundness of LCP propagation (Lemma 7.4): closure bounds and the barrier argument.
- `Deletion`:
  - block deletion DEL/DEL0 (Lemma 6.1) under the induction hypothesis;
  - frame deletion;
  - settled pairs A and B (GP, DIAG via the minor identity), Theorem 6.5;
  - `special_core`/`special_false`.
- `EngineSound`: the fast layer is correct; sorting the extra indices; `no_frame_of_check`.
- `Checks`: the three `native_decide` checks.
- `Main`: `frame_impossible`, the induction, `stone_conjecture_le_seven`.

## Deviations from the paper (none is a gap in the paper)
- **Cao's bound.** Theorem 1.5 of Cao (p ≠ 2, Section 5) is not formalized by hand. Codimension 2 at m ∈ {4,5} is covered by the same checker as n = 7, which also adds a fifth sign vector set for m = 5. At (4,2) and (5,2) every multiset that survives R1–R6 and L4 is removed by deletion version A. This uses the induction hypothesis (orders ≤ 6), which the strong induction supplies.
- **Sign calculus.** It is the Laplace-recursive over-approximation of the paper's π, so it is coarser. The admissible type counts still agree with the paper: 205 for O and F at m = 4, and 567 at m = 5.
- **R2 at general m.** The order conditions are stated as order < m.
- **R3.** ArcsOK is "k₊ even, ≥ 2, and if k₊ = 2 the positive arcs are not adjacent". For m = 4 this is the paper's condition.
- **Form (A), Prop. 7.10.**
  - Settled pairs of version A (my rule: the order-3 minors on {i,Z,k} in M and M^α, both signs of d_kZ refuted) cover the 624 W,Z,Z patterns in which both Z rows have r_Z ≠ 0.
  - The 2 remaining patterns, r_W = 0, c_W = ±(1,1,1,1), r_Z1 = c_Z1 = 0, c_Z2 = 0, r_Z2 < 0, are excluded by `special_false`. That proof uses:
    - DEL for {W} and for {W, Z1};
    - one principal-minor identity, giving a negative 1×1 minor of the PPT on K;
    - the dual frame.
  - The paper's rank-one lemma is therefore not needed.
- **Window rule.** It is added to R1–R3; for m = 4 it is Theorem 1.2 of Cao.

## Gaps found in the paper
None so far. Every hand step formalized so far went through as written, up to the small rephrasings listed above. The paper's own finite counts were reproduced by the Lean checker (205 types; O: no survivors after L4; F: survivors covered by deletion).

## Credit
- The graph-exchange definition of principal pivot transforms (`IsPivot`), the pivot calculus in `Stone7/Pivot.lean`, and the shape of the class definitions are adapted from Asad Shahab's order-five formalization. They were generalised from `Fin 5` to arbitrary finite index types. Source: github.com/Asad-Shahab/math-results, folder `stone-5x5` (Apache-2.0).
- The mathematics is from the paper (Koegler, Stone's conjecture for n ≤ 7), building on Sen Cao's frame theory.

## Latest build (2026-12-05)
`lake build`: "Build completed successfully (18397 jobs)", 31 min wall time, nearly all of it spent compiling and running `Checks`. There are no `sorry` warnings. `grep` finds no `sorry` or `axiom` declarations in `Stone7/`, and `native_decide` appears only in `Checks.lean`.

`#print axioms Stone.stone_conjecture_le_seven` (the same for `stone_conjecture_fin`):
```
[propext, Classical.choice, Quot.sound,
 Stone.check42._native.native_decide.ax_1_1,
 Stone.check43._native.native_decide.ax_1_1,
 Stone.check52._native.native_decide.ax_1_1]
```
These are the three standard axioms plus exactly the three disclosed `native_decide` checks.

Cross-check with the interpreter (`#eval`, no compiler): `checkAll 4 2` = true (41 s) and `checkAll 5 2` = true (1520 s). Earlier, the interpreter found `checkS 3` true for both sign vectors at m = 4 (O 181 s, F 36 s). A kernel-checked `decide` replacement is not feasible at this size.
