# Lean formalization: what is verified and how

This folder is a Lean 4 + Mathlib proof of the main theorem of *Stone's conjecture for fully semimonotone Q₀-matrices of order seven* (Lean 4.37.0-rc2, Mathlib v4.37.0-rc2). Build it with `lake exe cache get && lake build`; it takes about 30 minutes, almost all of it the three finite checks.

## The theorem (`Stone7/Main.lean`)

```lean
theorem Stone.stone_conjecture_le_seven {ι : Type} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι ≤ 7) (A : Matrix ι ι ℝ) (hE : E0f A) (hQ : Q0 A) : P0 A
```

`Stone.stone_conjecture_fin` is the same statement for `Matrix (Fin n) (Fin n) ℝ` with n ≤ 7. The definitions in `Stone7/Defs.lean` are the standard ones: E₀ (every nonzero z ≥ 0 has an i with zᵢ > 0 and (Az)ᵢ ≥ 0), E₀ᶠ (every principal pivot transform is E₀, with pivots given by the exchange w = Az ⟺ w′ = A′z′), Q₀ (every feasible LCP is solvable) and P₀ (every principal minor is nonnegative). `Pivot.E0f_iff` shows that the pivot definition is the same as quantifying over the nonsingular principal submatrices.

## What is trusted

`#print axioms` gives Lean's three standard axioms and three finite computations evaluated with `native_decide`, which relies on Lean's compiler: `Stone.check42`, `Stone.check52` and `Stone.check43` in `Stone7/Checks.lean`, one for each remaining case (m, p) = (4,2), (5,2), (4,3). They also pass in Lean's interpreter. The soundness of the checker is proved in the kernel (`Stone7/EngineSound.lean`, `no_frame_of_check`). Nothing uses `sorry`, and nothing adds an axiom.

## How the proof goes

By induction on the order: a counterexample has a canonical frame of size m with p extra indices, and for n ≤ 7 only (m, p) ∈ {(4,2), (5,2), (4,3)} remain. Each is closed by one sign-level checker, whose rules are proved sound (row types, chain rules in the frame and its dual, LCP propagation), together with deletion under the induction hypothesis. Two steps differ from the paper, and neither affects the theorem:

- the codimension-two cases are closed by the checker and deletion, so the hand proof of Section 5 isn't needed;
- the family handled by the rank-one lemma is excluded by settled pairs and two short extra arguments.

The checker's sign calculus is coarser than the paper's, but it reproduces the paper's counts of admissible row types exactly.

## Credit

The graph-exchange definition of pivots, the pivot calculus and the shape of the class definitions are adapted from Asad Shahab's formalization of the order-five case (https://github.com/Asad-Shahab/math-results, folder `stone-5x5`, Apache-2.0); see `NOTICE`.

## Modules

| Module | Content |
|---|---|
| `Defs`, `Pivot`, `Block`, `Transport` | definitions, the pivot calculus, minors |
| `Cycle`, `Frame`, `FrameFormulas` | the cycle lemma, canonical frames, the dual frame |
| `Toolkit`, `Jacobi`, `Cut`, `Codim1` | Cao's toolkit |
| `SignCalc`, `Engine`, `RowType`, `ChainSound`, `L4Sound`, `EngineSound` | the checker and its soundness |
| `Deletion` | block and frame deletion, settled pairs |
| `Checks`, `Main` | the three finite checks and the main theorem |
