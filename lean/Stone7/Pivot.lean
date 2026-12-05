/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Principal pivot calculus (Section 2 of the paper): existence, uniqueness, composition,
the principal minor identity, and invariance of E₀ᶠ and Q₀ under pivoting.

Adapted and generalised from `Pivots.lean` of Asad Shahab's order-five formalization
(github.com/Asad-Shahab/math-results, stone-5x5, Apache-2.0).
-/
import Stone7.Defs

open scoped Matrix symmDiff

namespace Stone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Vec (ι : Type*) := ι → ℝ
abbrev Mat (ι : Type*) := Matrix ι ι ℝ

/-- Rows from `B` on `S`, from `A` off `S`. -/
def rows (S : Finset ι) (A B : Mat ι) : Mat ι := fun i j => if i ∈ S then B i j else A i j
def Gm (A : Mat ι) (S : Finset ι) : Mat ι := rows S 1 A
def Hm (A : Mat ι) (S : Finset ι) : Mat ι := rows S A 1

theorem det_Gm (A : Mat ι) (S : Finset ι) : (Gm A S).det = minor A S := by
  let p := fun i : ι => i ∈ S
  have hzero (i : ι) (hi : ¬p i) (j : ι) (hj : p j) : Gm A S i j = 0 := by
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    simp only [Gm, rows, p] at *
    simp [hi, hne]
  rw [Matrix.twoBlockTriangular_det _ p hzero]
  have hb : (Gm A S).toBlock (fun i => ¬p i) (fun i => ¬p i) = 1 := by
    ext i j
    change (if (i : ι) ∈ S then _ else _) = _
    have hi : (i : ι) ∉ S := i.2
    rw [ite_eq_right hi, Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  rw [hb, Matrix.det_one, mul_one]
  unfold minor
  have : (Gm A S).toBlock p p = A.submatrix ((↑) : S → ι) ((↑) : S → ι) := by
    ext i j
    change (if (i : ι) ∈ S then _ else _) = _
    rw [ite_eq_left i.2]; rfl
  rw [this]; convert rfl

@[simp] theorem mix_apply (S : Finset ι) (x y : Vec ι) (i : ι) :
    mix S x y i = if i ∈ S then y i else x i := rfl

theorem mix_twice (S : Finset ι) (x y : Vec ι) : mix S (mix S x y) (mix S y x) = x := by
  funext i; by_cases h : i ∈ S <;> simp [mix, h]

theorem mix_compose (S T : Finset ι) (x y : Vec ι) :
    mix T (mix S x y) (mix S y x) = mix (S ∆ T) x y := by
  funext i; by_cases h : i ∈ S <;> by_cases k : i ∈ T <;> simp [mix, Finset.mem_symmDiff, h, k]

theorem rows_vec (S : Finset ι) (A B : Mat ι) (x : Vec ι) :
    rows S A B *ᵥ x = mix S (A *ᵥ x) (B *ᵥ x) := by
  funext i; by_cases h : i ∈ S <;> simp [Matrix.mulVec, dotProduct, rows, mix, h]

theorem Gm_vec (A : Mat ι) (S : Finset ι) (x : Vec ι) : Gm A S *ᵥ x = mix S x (A *ᵥ x) := by
  simp [Gm, rows_vec]

theorem Hm_vec (A : Mat ι) (S : Finset ι) (x : Vec ι) : Hm A S *ᵥ x = mix S (A *ᵥ x) x := by
  simp [Hm, rows_vec]

/-- The principal pivot transform, computed with an actual inverse. -/
noncomputable def ppt (A : Mat ι) (S : Finset ι) : Mat ι := Hm A S * (Gm A S)⁻¹

theorem ppt_spec (A : Mat ι) (S : Finset ι) (valid : minor A S ≠ 0) :
    IsPivot A S (ppt A S) := by
  have hu : IsUnit (Gm A S).det := isUnit_iff_ne_zero.mpr ((det_Gm A S).trans_ne valid)
  intro x y
  constructor
  · rintro rfl
    rw [← Gm_vec, ← Hm_vec, ppt, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  · intro eqn
    let u := (Gm A S)⁻¹ *ᵥ mix S x y
    have hG : mix S u (A *ᵥ u) = mix S x y := by
      rw [← Gm_vec]; dsimp [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have hH : mix S (A *ᵥ u) u = mix S y x := by
      rw [← Hm_vec, eqn, ppt, ← Matrix.mulVec_mulVec]
    have hxu := congrArg₂ (mix S) hG hH
    have hyu := congrArg₂ (mix S) hH hG
    rw [mix_twice, mix_twice] at hxu hyu
    rw [← hxu, hyu]

theorem empty_pivot (A : Mat ι) : IsPivot A ∅ A := by
  intro x y
  have e (a b : Vec ι) : mix ∅ a b = a := by funext i; simp [mix]
  rw [e, e]

theorem pivot_symm {A B : Mat ι} {S : Finset ι} (p : IsPivot A S B) : IsPivot B S A := by
  intro x y
  have h := (p (mix S x y) (mix S y x)).symm
  simpa only [mix_twice] using h

theorem pivot_comp {A B D : Mat ι} {S T : Finset ι} (p : IsPivot A S B) (q : IsPivot B T D) :
    IsPivot A (S ∆ T) D := by
  intro x y
  simpa only [mix_compose] using ((p x y).trans (q (mix S x y) (mix S y x)))

theorem E0f_pivot {A B : Mat ι} {S : Finset ι} (p : IsPivot A S B) (h : E0f A) : E0f B :=
  fun _ _ q => h _ _ (pivot_comp p q)

theorem E0_of_E0f {A : Mat ι} (h : E0f A) : E0 A := h _ _ (empty_pivot A)

theorem F1_pivot {A B : Mat ι} {S : Finset ι} {m : ℕ} (p : IsPivot A S B) (h : F1 A m) :
    F1 B m :=
  fun _ _ q => h _ _ (pivot_comp p q)

theorem F1_self {A : Mat ι} {m : ℕ} (h : F1 A m) (T : Finset ι) (hT : T.card < m) :
    0 ≤ minor A T := h _ _ (empty_pivot A) T hT

/-- The principal minor identity: `det (A^S)_T * det A_S = det A_{S ∆ T}`. -/
theorem pivot_minor {A B : Mat ι} {S : Finset ι} (p : IsPivot A S B) (T : Finset ι) :
    minor B T * minor A S = minor A (S ∆ T) := by
  have e : Gm B T * Gm A S = Gm A (S ∆ T) := by
    apply Matrix.mulVec_injective
    funext x
    rw [← Matrix.mulVec_mulVec, Gm_vec, Gm_vec, Gm_vec, ← (p x (A *ᵥ x)).mp rfl, mix_compose]
  rw [← det_Gm, ← det_Gm, ← det_Gm, ← Matrix.det_mul, e]

theorem mix_nn (S : Finset ι) {x y : Vec ι} (hx : NN x) (hy : NN y) : NN (mix S x y) := by
  intro i; by_cases h : i ∈ S <;> simp [mix, h, hx i, hy i]

theorem mix_compl (S : Finset ι) {x y : Vec ι} (hc : Compl x y) :
    Compl (mix S x y) (mix S y x) := by
  intro i; by_cases h : i ∈ S <;> simp [mix, h, mul_comm, hc i]

theorem mix_sub (S : Finset ι) (x y z w : Vec ι) :
    mix S (x - z) (y - w) = mix S x y - mix S z w := by
  funext i; by_cases h : i ∈ S <;> simp [mix, h]

theorem mix_add (S : Finset ι) (x y z w : Vec ι) :
    mix S (x + z) (y + w) = mix S x y + mix S z w := by
  funext i; by_cases h : i ∈ S <;> simp [mix, h]

theorem q0_iff_pairs (A : Mat ι) : Q0 A ↔
    ∀ z w : Vec ι, NN z → NN w → ∃ x y : Vec ι, NN x ∧ NN y ∧ Compl x y ∧ y - w = A *ᵥ (x - z) := by
  constructor
  · intro h z w hz hw
    have fw : A *ᵥ z + (w - A *ᵥ z) = w := by abel
    obtain ⟨x, hx, hy, hcomp⟩ := h (w - A *ᵥ z) ⟨z, hz, by rw [fw]; exact hw⟩
    exact ⟨x, _, hx, hy, hcomp, by rw [Matrix.mulVec_sub]; abel⟩
  · intro h q f
    obtain ⟨z, hz, hw⟩ := f
    obtain ⟨x, y, hx, hy, hc, he⟩ := h z (A *ᵥ z + q) hz hw
    rw [Matrix.mulVec_sub] at he
    have eqn : y = A *ᵥ x + q := by
      ext i; have e := congrFun he i
      simp only [Pi.sub_apply, Pi.add_apply] at e ⊢; linarith
    exact ⟨x, hx, eqn ▸ hy, eqn ▸ hc⟩

theorem Q0_pivot {A B : Mat ι} {S : Finset ι} (p : IsPivot A S B) (h : Q0 A) : Q0 B := by
  rw [q0_iff_pairs] at h ⊢
  intro z w hz hw
  obtain ⟨x, y, hx, hy, hc, he⟩ := h (mix S z w) (mix S w z) (mix_nn S hz hw) (mix_nn S hw hz)
  refine ⟨mix S x y, mix S y x, mix_nn S hx hy, mix_nn S hy hx, mix_compl S hc, ?_⟩
  have e := (p _ _).mp he
  simpa only [mix_sub, mix_twice] using e

@[simp] theorem minor_empty (A : Mat ι) : minor A ∅ = 1 := by
  have he : Gm A ∅ = 1 := by ext i j; simp [Gm, rows]
  rw [← det_Gm, he, Matrix.det_one]

theorem pivot_valid {A B : Mat ι} {S : Finset ι} (p : IsPivot A S B) : minor A S ≠ 0 := by
  have e := pivot_minor p S
  intro hz
  simp [hz] at e

theorem pivot_unique {A B : Mat ι} {S : Finset ι} (p : IsPivot A S B) : B = ppt A S := by
  have hu : IsUnit (Gm A S).det :=
    isUnit_iff_ne_zero.mpr ((det_Gm A S).trans_ne (pivot_valid p))
  have h : B * Gm A S = Hm A S := by
    apply Matrix.mulVec_injective; funext x
    rw [← Matrix.mulVec_mulVec, Gm_vec, Hm_vec, ← (p x (A *ᵥ x)).mp rfl]
  rw [ppt, ← h, Matrix.mul_nonsing_inv_cancel_right _ _ hu]

theorem pivot_eq {A B C : Mat ι} {S : Finset ι} (p : IsPivot A S B) (q : IsPivot A S C) :
    B = C := (pivot_unique p).trans (pivot_unique q).symm

/-- Sanity check of the definition: `E₀ᶠ` says exactly that `ppt A S ∈ E₀` for every valid `S`. -/
theorem E0f_iff (A : Mat ι) : E0f A ↔ ∀ S, minor A S ≠ 0 → E0 (ppt A S) := by
  constructor
  · intro h S hv; exact h S _ (ppt_spec _ _ hv)
  · intro h S B hp; rw [pivot_unique hp]; exact h S (pivot_valid hp)

/-- Affine form of the pivot: if `w = A z + q` then `v = X u + q̂` for the exchanged vectors. -/
theorem pivot_affine {A X : Mat ι} {S : Finset ι} (p : IsPivot A S X) (z w q : Vec ι)
    (h : w = A *ᵥ z + q) :
    mix S w z = X *ᵥ mix S z w + (mix S q 0 - X *ᵥ mix S 0 q) := by
  have h1 : w - q = A *ᵥ z := by rw [h]; abel
  have h2 := (p z (w - q)).mp h1
  have e1 : mix S (w - q) z = mix S w z - mix S q 0 := by
    rw [← mix_sub]; congr 1; funext i; simp
  have e2 : mix S z (w - q) = mix S z w - mix S 0 q := by
    rw [← mix_sub]; congr 1; funext i; simp
  rw [e1, e2, Matrix.mulVec_sub] at h2
  rw [sub_eq_iff_eq_add] at h2
  rw [h2]; abel

end Stone
