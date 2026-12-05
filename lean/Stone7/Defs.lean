/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Basic definitions: principal minors, principal pivot transforms (as graph exchanges),
and the matrix classes E₀, E₀ᶠ, Q₀, P₀.

The graph-exchange definition of a principal pivot transform (`IsPivot`) and the shape of
the definitions below follow the order-five formalization of Asad Shahab
(github.com/Asad-Shahab/math-results, folder stone-5x5, Apache-2.0), generalised here from
`Fin 5` to an arbitrary finite index type.
-/
import Mathlib

open scoped Matrix

namespace Stone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal minor of `A` on the index set `S` (with `minor A ∅ = 1`). -/
noncomputable def minor (A : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  (A.submatrix ((↑) : S → ι) ((↑) : S → ι)).det

/-- `mix S x y` takes the coordinates of `y` on `S` and those of `x` off `S`. -/
def mix (S : Finset ι) (x y : ι → ℝ) : ι → ℝ := fun i => if i ∈ S then y i else x i

/-- `X` is the principal pivot transform of `A` on `S`: exchanging the coordinates in `S`
of the graph `{(x, y) : y = A x}` gives exactly the graph of `X`. -/
def IsPivot (A : Matrix ι ι ℝ) (S : Finset ι) (X : Matrix ι ι ℝ) : Prop :=
  ∀ x y : ι → ℝ, y = A *ᵥ x ↔ mix S y x = X *ᵥ mix S x y

/-- Entrywise nonnegativity of a vector. -/
def NN (z : ι → ℝ) : Prop := ∀ i, 0 ≤ z i

/-- Complementarity. -/
def Compl (z w : ι → ℝ) : Prop := ∀ i, z i * w i = 0

/-- `Q₀`: `LCP(q, A)` is solvable whenever it is feasible. -/
def Q0 (A : Matrix ι ι ℝ) : Prop :=
  ∀ q : ι → ℝ, (∃ z, NN z ∧ NN (A *ᵥ z + q)) →
    ∃ z, NN z ∧ NN (A *ᵥ z + q) ∧ Compl z (A *ᵥ z + q)

/-- `E₀` (semimonotone): every nonzero `z ≥ 0` has `i` with `z i > 0` and `(A z) i ≥ 0`. -/
def E0 (A : Matrix ι ι ℝ) : Prop :=
  ∀ z : ι → ℝ, NN z → z ≠ 0 → ∃ i, 0 < z i ∧ 0 ≤ (A *ᵥ z) i

/-- `E₀ᶠ` (fully semimonotone): every principal pivot transform is in `E₀`. -/
def E0f (A : Matrix ι ι ℝ) : Prop := ∀ S X, IsPivot A S X → E0 X

/-- `P₀`: all principal minors are nonnegative. -/
def P0 (A : Matrix ι ι ℝ) : Prop := ∀ S, 0 ≤ minor A S

/-- Every principal minor of order less than `m` of every principal pivot transform of `A`
is nonnegative (condition (F1) of the paper). -/
def F1 (A : Matrix ι ι ℝ) (m : ℕ) : Prop :=
  ∀ S X, IsPivot A S X → ∀ T : Finset ι, T.card < m → 0 ≤ minor X T

end Stone
