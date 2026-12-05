/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

The block formula (2.1) for principal pivot transforms, phrased with a "γ-inverse" `G`,
and formulas for small principal minors.
-/
import Stone7.Pivot

open scoped Matrix symmDiff

namespace Stone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `G` is an inverse of `A` on `γ` (only the entries of `G` on `γ × γ` matter). -/
structure GInv (A G : Mat ι) (γ : Finset ι) : Prop where
  left : ∀ i ∈ γ, ∀ j ∈ γ, ∑ a ∈ γ, G i a * A a j = if i = j then 1 else 0
  right : ∀ i ∈ γ, ∀ j ∈ γ, ∑ a ∈ γ, A i a * G a j = if i = j then 1 else 0

/-- The block formula (2.1) for the principal pivot transform. -/
def blockPPT (A G : Mat ι) (γ : Finset ι) : Mat ι := fun i j =>
  if i ∈ γ then (if j ∈ γ then G i j else -∑ a ∈ γ, G i a * A a j)
  else (if j ∈ γ then ∑ a ∈ γ, A i a * G a j else A i j - ∑ a ∈ γ, ∑ b ∈ γ, A i a * G a b * A b j)

theorem sum_split (γ : Finset ι) (f : ι → ℝ) : ∑ j, f j = ∑ j ∈ γ, f j + ∑ j ∈ γᶜ, f j :=
  (Finset.sum_add_sum_compl γ f).symm

/-- `G` applied on `γ`. -/
theorem GInv.apply_left {A G : Mat ι} {γ : Finset ι} (h : GInv A G γ) (x : Vec ι) (i : ι)
    (hi : i ∈ γ) : ∑ a ∈ γ, G i a * ∑ b ∈ γ, A a b * x b = x i := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun b hb => by rw [h.left i hi b hb])]
  simp [hi]

theorem GInv.apply_right {A G : Mat ι} {γ : Finset ι} (h : GInv A G γ) (x : Vec ι) (i : ι)
    (hi : i ∈ γ) : ∑ a ∈ γ, A i a * ∑ b ∈ γ, G a b * x b = x i := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun b hb => by rw [h.right i hi b hb])]
  simp [hi]

theorem blockPPT_apply_in {A G : Mat ι} {γ : Finset ι} (x y : Vec ι) (i : ι) (hi : i ∈ γ) :
    (blockPPT A G γ *ᵥ mix γ x y) i =
      ∑ a ∈ γ, G i a * (y a - ∑ j ∈ γᶜ, A a j * x j) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_split γ]
  have e1 : ∑ j ∈ γ, blockPPT A G γ i j * mix γ x y j = ∑ j ∈ γ, G i j * y j :=
    Finset.sum_congr rfl (fun j hj => by simp [blockPPT, hi, hj])
  have e2 : ∑ j ∈ γᶜ, blockPPT A G γ i j * mix γ x y j =
      ∑ j ∈ γᶜ, (-∑ a ∈ γ, G i a * A a j) * x j :=
    Finset.sum_congr rfl (fun j hj => by
      rw [Finset.mem_compl] at hj; simp [blockPPT, hi, hj])
  rw [e1, e2]
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := γᶜ)]
  simp_rw [mul_assoc]
  ring

theorem blockPPT_apply_out {A G : Mat ι} {γ : Finset ι} (x y : Vec ι) (i : ι) (hi : i ∉ γ) :
    (blockPPT A G γ *ᵥ mix γ x y) i =
      ∑ a ∈ γ, A i a * ∑ b ∈ γ, G a b * (y b - ∑ j ∈ γᶜ, A b j * x j) +
        ∑ j ∈ γᶜ, A i j * x j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_split γ]
  have e1 : ∑ j ∈ γ, blockPPT A G γ i j * mix γ x y j =
      ∑ j ∈ γ, (∑ a ∈ γ, A i a * G a j) * y j :=
    Finset.sum_congr rfl (fun j hj => by simp [blockPPT, hi, hj])
  have e2 : ∑ j ∈ γᶜ, blockPPT A G γ i j * mix γ x y j =
      ∑ j ∈ γᶜ, (A i j - ∑ a ∈ γ, ∑ b ∈ γ, A i a * G a b * A b j) * x j :=
    Finset.sum_congr rfl (fun j hj => by
      rw [Finset.mem_compl] at hj; simp [blockPPT, hi, hj])
  rw [e1, e2]
  have T1 : ∑ j ∈ γ, (∑ a ∈ γ, A i a * G a j) * y j = ∑ a ∈ γ, A i a * ∑ b ∈ γ, G a b * y b := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc]
  have T2 : ∑ j ∈ γᶜ, (∑ a ∈ γ, ∑ b ∈ γ, A i a * G a b * A b j) * x j =
      ∑ a ∈ γ, A i a * ∑ b ∈ γ, G a b * ∑ j ∈ γᶜ, A b j * x j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  have T3 : ∑ j ∈ γᶜ, (A i j - ∑ a ∈ γ, ∑ b ∈ γ, A i a * G a b * A b j) * x j =
      ∑ j ∈ γᶜ, A i j * x j - ∑ j ∈ γᶜ, (∑ a ∈ γ, ∑ b ∈ γ, A i a * G a b * A b j) * x j := by
    rw [← Finset.sum_sub_distrib]; simp_rw [sub_mul]
  have T4 : ∑ a ∈ γ, A i a * ∑ b ∈ γ, G a b * (y b - ∑ j ∈ γᶜ, A b j * x j) =
      ∑ a ∈ γ, A i a * ∑ b ∈ γ, G a b * y b -
        ∑ a ∈ γ, A i a * ∑ b ∈ γ, G a b * ∑ j ∈ γᶜ, A b j * x j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  rw [T3, T1, T2, T4]
  ring

/-- The block formula: a `γ`-inverse gives the principal pivot transform on `γ`. -/
theorem blockPPT_pivot {A G : Mat ι} {γ : Finset ι} (h : GInv A G γ) :
    IsPivot A γ (blockPPT A G γ) := by
  intro x y
  -- the residual
  set ξ : Vec ι := fun a => y a - ∑ j ∈ γᶜ, A a j * x j with hξ
  constructor
  · rintro rfl
    have hres : ∀ a ∈ γ, ξ a = ∑ b ∈ γ, A a b * x b := by
      intro a _
      simp only [hξ, Matrix.mulVec, dotProduct]
      rw [sum_split γ]; ring
    have hx : ∀ i ∈ γ, ∑ a ∈ γ, G i a * ξ a = x i := by
      intro i hi
      rw [Finset.sum_congr rfl (fun a ha => by rw [hres a ha])]
      exact h.apply_left x i hi
    funext i
    by_cases hi : i ∈ γ
    · rw [blockPPT_apply_in x _ i hi]; simp only [mix_apply, hi, if_true]
      exact (hx i hi).symm
    · rw [blockPPT_apply_out x _ i hi]; simp only [mix_apply, hi, if_false]
      rw [Finset.sum_congr rfl (fun a ha => by rw [hx a ha])]
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_split γ]
  · intro hmix
    have hx : ∀ i ∈ γ, x i = ∑ a ∈ γ, G i a * ξ a := by
      intro i hi
      have := congrFun hmix i
      rw [blockPPT_apply_in x y i hi] at this
      simpa [hi] using this
    have hy : ∀ c ∈ γ, y c = (A *ᵥ x) c := by
      intro c hc
      have e : ∑ i ∈ γ, A c i * x i = ξ c := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [hx i hi])]
        exact h.apply_right ξ c hc
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_split γ, e, hξ]; ring
    funext i
    by_cases hi : i ∈ γ
    · exact hy i hi
    · have := congrFun hmix i
      rw [blockPPT_apply_out x y i hi] at this
      simp only [mix_apply, hi, if_false] at this
      rw [this]
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_split γ]
      congr 1
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [hx a ha]

/-- A forward-only check suffices when the pivot is valid. -/
theorem pivot_of_forward {A Y : Mat ι} {γ : Finset ι} (hv : minor A γ ≠ 0)
    (h : ∀ x, mix γ (A *ᵥ x) x = Y *ᵥ mix γ x (A *ᵥ x)) : IsPivot A γ Y := by
  have hu : IsUnit (Gm A γ).det := isUnit_iff_ne_zero.mpr ((det_Gm A γ).trans_ne hv)
  have e : Y * Gm A γ = Hm A γ := by
    apply Matrix.mulVec_injective; funext x
    rw [← Matrix.mulVec_mulVec, Gm_vec, Hm_vec, h x]
  have : Y = ppt A γ := by rw [ppt, ← e, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  rw [this]; exact ppt_spec A γ hv

/-! ### Principal minors under embeddings -/

theorem minor_map {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Mat ι) (f : κ ↪ ι)
    (T : Finset κ) : minor A (T.map f) = minor (A.submatrix f f) T := by
  unfold minor
  let g : T → T.map f := fun i => ⟨f i, Finset.mem_map_of_mem f i.2⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j hij; exact Subtype.ext (f.injective (congrArg Subtype.val hij))
    · intro j; obtain ⟨i, hi, eqn⟩ := Finset.mem_map.mp j.2
      exact ⟨⟨i, hi⟩, Subtype.ext eqn⟩
  let E := Equiv.ofBijective g bij
  rw [← Matrix.det_submatrix_equiv_self E]
  rfl

theorem minor_univ {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Mat κ) :
    minor A Finset.univ = A.det := by
  unfold minor
  rw [← Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)).symm]
  rfl

theorem minor_image_fin {k : ℕ} (A : Mat ι) (f : Fin k ↪ ι) :
    minor A (Finset.univ.map f) = (A.submatrix f f).det := by
  rw [minor_map, minor_univ]

theorem minor_one (A : Mat ι) (a : ι) : minor A {a} = A a a := by
  have : ({a} : Finset ι) = Finset.univ.map ⟨![a], by intro i j _; exact Subsingleton.elim i j⟩ := by
    ext x; simp only [Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl; exact ⟨0, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i; rfl
  rw [this, minor_image_fin, Matrix.det_fin_one]; rfl

theorem minor_two (A : Mat ι) {a b : ι} (hab : a ≠ b) :
    minor A {a, b} = A a a * A b b - A a b * A b a := by
  have inj : Function.Injective ![a, b] := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have : ({a, b} : Finset ι) = Finset.univ.map ⟨![a, b], inj⟩ := by
    ext x; simp [Fin.exists_fin_two, eq_comm]
  rw [this, minor_image_fin, Matrix.det_fin_two]; rfl

theorem minor_three (A : Mat ι) {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    minor A {a, b, c} =
      A a a * A b b * A c c - A a a * A b c * A c b - A a b * A b a * A c c +
      A a b * A b c * A c a + A a c * A b a * A c b - A a c * A b b * A c a := by
  have inj : Function.Injective ![a, b, c] := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have : ({a, b, c} : Finset ι) = Finset.univ.map ⟨![a, b, c], inj⟩ := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  rw [this, minor_image_fin, Matrix.det_fin_three]; rfl

end Stone
