/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Lemma 2.3 (invariance): simultaneous relabelling, positive row scaling, principal submatrices.
-/
import Stone7.Block

open scoped Matrix symmDiff

namespace Stone

section Reindex

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- `A'` is `A` relabelled along `e`. -/
def Rel (e : ι ≃ ι') (A : Mat ι) (A' : Mat ι') : Prop := ∀ i j, A' (e i) (e j) = A i j

theorem Rel.symm {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') : Rel e.symm A' A := by
  intro i j; rw [← h]; simp

theorem rel_submatrix (e : ι ≃ ι') (A : Mat ι) : Rel e A (A.submatrix e.symm e.symm) := by
  intro i j; simp

theorem rel_submatrix' (e : ι ≃ ι') (A' : Mat ι') : Rel e (A'.submatrix e e) A' := by
  intro i j; rfl

theorem Rel.mulVec {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') (x : Vec ι') (i : ι) :
    (A' *ᵥ x) (e i) = (A *ᵥ (x ∘ e)) i := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl (fun k _ => by rw [h])

theorem vec_eq_iff_comp (e : ι ≃ ι') (u v : Vec ι') : u = v ↔ u ∘ e = v ∘ e := by
  constructor
  · rintro rfl; rfl
  · intro h; funext i'
    have := congrFun h (e.symm i'); simpa using this

theorem mix_comp (e : ι ≃ ι') (S : Finset ι) (a b : Vec ι') :
    mix (S.map e.toEmbedding) a b ∘ e = mix S (a ∘ e) (b ∘ e) := by
  funext i; simp [mix]

theorem Rel.mulVec_comp {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') (x : Vec ι') :
    (A' *ᵥ x) ∘ e = A *ᵥ (x ∘ e) := by
  funext i; exact h.mulVec x i

theorem Rel.pivot {e : ι ≃ ι'} {A X : Mat ι} {A' X' : Mat ι'} (hA : Rel e A A') (hX : Rel e X X')
    {S : Finset ι} (p : IsPivot A S X) : IsPivot A' (S.map e.toEmbedding) X' := by
  intro x y
  rw [vec_eq_iff_comp e, hA.mulVec_comp, vec_eq_iff_comp e (mix _ y x), hX.mulVec_comp,
    mix_comp, mix_comp]
  exact p _ _

theorem Rel.minor {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') (S : Finset ι) :
    Stone.minor A' (S.map e.toEmbedding) = Stone.minor A S := by
  rw [minor_map]
  congr 1
  ext i j; exact h i j

theorem Rel.E0 {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') (hA : E0 A) : E0 A' := by
  intro z hz hz0
  have hn : z ∘ e ≠ 0 := by
    intro h0; apply hz0; rw [vec_eq_iff_comp e]; simpa using h0
  obtain ⟨i, h1, h2⟩ := hA (z ∘ e) (fun i => hz _) hn
  exact ⟨e i, h1, by rw [h.mulVec]; exact h2⟩

theorem map_symm_map (e : ι ≃ ι') (S : Finset ι') :
    (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
  ext x; simp

theorem Rel.pivot_back {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') {S' : Finset ι'}
    {Y : Mat ι'} (p : IsPivot A' S' Y) :
    IsPivot A (S'.map e.symm.toEmbedding) (Y.submatrix e e) :=
  h.symm.pivot (rel_submatrix' e Y).symm p

theorem Rel.E0f {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') (hA : Stone.E0f A) :
    Stone.E0f A' := by
  intro S' Y p
  exact (rel_submatrix' e Y).E0 (hA _ _ (h.pivot_back p))

theorem Rel.Q0 {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') (hA : Stone.Q0 A) :
    Stone.Q0 A' := by
  intro q ⟨z, hz, hw⟩
  have key : ∀ x : Vec ι', (A' *ᵥ x + q) ∘ e = A *ᵥ (x ∘ e) + q ∘ e := by
    intro x; funext i; simp [h.mulVec]
  obtain ⟨x, hx, hxw, hc⟩ := hA (q ∘ e) ⟨z ∘ e, fun i => hz _, by
    rw [← key]; exact fun i => hw _⟩
  refine ⟨x ∘ e.symm, fun i => hx _, ?_, ?_⟩
  · intro i'
    have := congrFun (key (x ∘ e.symm)) (e.symm i')
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this]
    have h2 := hxw (e.symm i')
    have e3 : (x ∘ ⇑e.symm) ∘ ⇑e = x := by funext; simp
    rw [e3]; exact h2
  · intro i'
    have := congrFun (key (x ∘ e.symm)) (e.symm i')
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    rw [this]
    have e3 : (x ∘ ⇑e.symm) ∘ ⇑e = x := by funext; simp
    rw [e3]; exact hc (e.symm i')

theorem Rel.F1 {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') {m : ℕ}
    (hA : Stone.F1 A m) : Stone.F1 A' m := by
  intro S' Y p T hT
  have q := h.pivot_back p
  have := hA _ _ q (T.map e.symm.toEmbedding) (by simpa using hT)
  rw [← (rel_submatrix' e Y).minor, map_symm_map] at this
  exact this

theorem Rel.P0 {e : ι ≃ ι'} {A : Mat ι} {A' : Mat ι'} (h : Rel e A A') (hA : Stone.P0 A') :
    Stone.P0 A := by
  intro S; rw [← h.minor]; exact hA _

end Reindex

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two-sided diagonal scaling `diag(a) X diag(b)`. -/
def dscale (a b : Vec ι) (X : Mat ι) : Mat ι := fun i j => a i * X i j * b j

theorem minor_dscale (a b : Vec ι) (X : Mat ι) (T : Finset ι) :
    minor (dscale a b X) T = (∏ i ∈ T, (a i * b i)) * minor X T := by
  unfold minor
  have : (dscale a b X).submatrix ((↑) : T → ι) ((↑) : T → ι) =
      Matrix.diagonal (fun i : T => a i) * X.submatrix ((↑) : T → ι) ((↑) : T → ι) *
        Matrix.diagonal (fun i : T => b i) := by
    ext i j; simp [dscale, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  rw [Finset.prod_mul_distrib]
  have h1 : ∏ i : T, a i = ∏ i ∈ T, a i := Finset.prod_coe_sort T a
  have h2 : ∏ i : T, b i = ∏ i ∈ T, b i := Finset.prod_coe_sort T b
  rw [h1, h2]; ring

theorem dscale_mulVec (a b : Vec ι) (X : Mat ι) (z : Vec ι) (i : ι) :
    (dscale a b X *ᵥ z) i = a i * (X *ᵥ (fun j => b j * z j)) i := by
  simp only [Matrix.mulVec, dotProduct, dscale, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => by ring)

theorem E0_dscale {a b : Vec ι} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {X : Mat ι}
    (hX : E0 X) : E0 (dscale a b X) := by
  intro z hz hz0
  have hn : (fun j => b j * z j) ≠ 0 := by
    intro h0; apply hz0; funext j
    have := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (hb j).ne'
    · exact h
  obtain ⟨i, h1, h2⟩ := hX _ (fun j => mul_nonneg (hb j).le (hz j)) hn
  refine ⟨i, ?_, ?_⟩
  · exact pos_of_mul_pos_right h1 (hb i).le
  · rw [dscale_mulVec]; exact mul_nonneg (ha i).le h2

/-- Row scaling `diag(l) A`. -/
def rscale (l : Vec ι) (A : Mat ι) : Mat ι := fun i j => l i * A i j

theorem rscale_eq (l : Vec ι) (A : Mat ι) : rscale l A = dscale l 1 A := by
  ext i j; simp [rscale, dscale]

theorem minor_rscale (l : Vec ι) (A : Mat ι) (T : Finset ι) :
    minor (rscale l A) T = (∏ i ∈ T, l i) * minor A T := by
  rw [rscale_eq, minor_dscale]; simp

def sc1 (S : Finset ι) (l : Vec ι) : Vec ι := fun i => if i ∈ S then 1 else l i
noncomputable def sc2 (S : Finset ι) (l : Vec ι) : Vec ι := fun j => if j ∈ S then (l j)⁻¹ else 1

theorem pivot_rscale {l : Vec ι} (hl : ∀ i, 0 < l i) {A X : Mat ι} {S : Finset ι}
    (p : IsPivot A S X) : IsPivot (rscale l A) S (dscale (sc1 S l) (sc2 S l) X) := by
  intro x y
  have hne : ∀ i, l i ≠ 0 := fun i => (hl i).ne'
  set y0 : Vec ι := fun i => y i / l i
  have e1 : y = rscale l A *ᵥ x ↔ y0 = A *ᵥ x := by
    constructor
    · rintro rfl; funext i
      simp only [y0, Matrix.mulVec, dotProduct, rscale, mul_assoc]
      rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (hne i)]
    · intro h; funext i
      have := congrFun h i
      simp only [y0, Matrix.mulVec, dotProduct, rscale, mul_assoc] at this ⊢
      rw [← Finset.mul_sum, ← this, mul_div_cancel₀ _ (hne i)]
  have e2 : mix S x y0 = fun j => sc2 S l j * mix S x y j := by
    funext j; by_cases hj : j ∈ S <;> simp [mix, sc2, hj, y0, div_eq_inv_mul]
  have e3 : mix S y x = fun i => sc1 S l i * mix S y0 x i := by
    funext i; by_cases hi : i ∈ S <;> simp [mix, sc1, hi, y0, mul_div_cancel₀ _ (hne i)]
  rw [e1, p x y0, e3, e2]
  constructor
  · intro h; funext i
    rw [dscale_mulVec, h]
  · intro h; funext i
    have := congrFun h i
    rw [dscale_mulVec] at this
    have hs : sc1 S l i ≠ 0 := by
      unfold sc1; split_ifs
      · exact one_ne_zero
      · exact hne i
    exact mul_left_cancel₀ hs this

theorem sc1_pos {l : Vec ι} (hl : ∀ i, 0 < l i) (S : Finset ι) (i : ι) : 0 < sc1 S l i := by
  unfold sc1; split_ifs
  · exact one_pos
  · exact hl i

theorem sc2_pos {l : Vec ι} (hl : ∀ i, 0 < l i) (S : Finset ι) (i : ι) : 0 < sc2 S l i := by
  unfold sc2; split_ifs
  · exact inv_pos.mpr (hl i)
  · exact one_pos

theorem prod_pos' {l : Vec ι} (hl : ∀ i, 0 < l i) (T : Finset ι) : 0 < ∏ i ∈ T, l i :=
  Finset.prod_pos (fun i _ => hl i)

/-- Every pivot of a row-scaled matrix is a two-sided positive scaling of a pivot of `A`. -/
theorem pivot_rscale_inv {l : Vec ι} (hl : ∀ i, 0 < l i) {A Y : Mat ι} {S : Finset ι}
    (p : IsPivot (rscale l A) S Y) :
    ∃ X, IsPivot A S X ∧ Y = dscale (sc1 S l) (sc2 S l) X := by
  have hv : minor A S ≠ 0 := by
    have := pivot_valid p
    rw [minor_rscale] at this
    exact right_ne_zero_of_mul this
  refine ⟨ppt A S, ppt_spec A S hv, ?_⟩
  exact pivot_eq p (pivot_rscale hl (ppt_spec A S hv))

theorem E0f_rscale {l : Vec ι} (hl : ∀ i, 0 < l i) {A : Mat ι} (hA : E0f A) :
    E0f (rscale l A) := by
  intro S Y p
  obtain ⟨X, hX, rfl⟩ := pivot_rscale_inv hl p
  exact E0_dscale (sc1_pos hl S) (sc2_pos hl S) (hA _ _ hX)

theorem F1_rscale {l : Vec ι} (hl : ∀ i, 0 < l i) {A : Mat ι} {m : ℕ} (hA : F1 A m) :
    F1 (rscale l A) m := by
  intro S Y p T hT
  obtain ⟨X, hX, rfl⟩ := pivot_rscale_inv hl p
  rw [minor_dscale]
  exact mul_nonneg (Finset.prod_pos (fun i _ => mul_pos (sc1_pos hl S i) (sc2_pos hl S i))).le
    (hA _ _ hX T hT)

theorem Q0_rscale {l : Vec ι} (hl : ∀ i, 0 < l i) {A : Mat ι} (hA : Q0 A) : Q0 (rscale l A) := by
  intro q ⟨z, hz, hw⟩
  have key : ∀ x, rscale l A *ᵥ x + q = fun i => l i * (A *ᵥ x + fun j => q j / l j) i := by
    intro x; funext i
    simp only [Matrix.mulVec, dotProduct, rscale, Pi.add_apply]
    rw [mul_add, Finset.mul_sum, mul_div_cancel₀ _ (hl i).ne']
    congr 1; exact Finset.sum_congr rfl (fun j _ => by ring)
  have nn : ∀ x, NN (rscale l A *ᵥ x + q) ↔ NN (A *ᵥ x + fun j => q j / l j) := by
    intro x; rw [key]
    constructor
    · intro h i; exact nonneg_of_mul_nonneg_right (h i) (hl i)
    · intro h i; exact mul_nonneg (hl i).le (h i)
  obtain ⟨x, hx, h1, h2⟩ := hA _ ⟨z, hz, (nn z).mp hw⟩
  refine ⟨x, hx, (nn x).mpr h1, ?_⟩
  intro i; rw [key]
  have := h2 i
  calc x i * (l i * (A *ᵥ x + fun j => q j / l j) i)
      = l i * (x i * (A *ᵥ x + fun j => q j / l j) i) := by ring
    _ = 0 := by rw [this, mul_zero]

end Scale

section Principal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The principal submatrix on `T`. -/
def psub (A : Mat ι) (T : Finset ι) : Mat T := A.submatrix ((↑) : T → ι) ((↑) : T → ι)

/-- Extension by zero. -/
def ext0 (T : Finset ι) (x : Vec T) : Vec ι := fun i => if h : i ∈ T then x ⟨i, h⟩ else 0

theorem sum_ext0 (T : Finset ι) (f : ι → ℝ) (x : T → ℝ) :
    ∑ j : T, f j * x j = ∑ j : ι, f j * ext0 T x j := by
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => by simp [ext0, hj])]
  rw [← Finset.sum_coe_sort T]
  refine Finset.sum_congr rfl (fun j _ => by simp [ext0, j.2])

theorem psub_mulVec (A : Mat ι) (T : Finset ι) (x : Vec T) (i : T) :
    (psub A T *ᵥ x) i = (A *ᵥ ext0 T x) i := by
  simp only [Matrix.mulVec, dotProduct, psub, Matrix.submatrix_apply]
  exact sum_ext0 T _ x

theorem ext0_apply (T : Finset ι) (x : Vec T) (i : T) : ext0 T x i = x i := by
  simp [ext0, i.2]

theorem ext0_nn {T : Finset ι} {x : Vec T} (h : NN x) : NN (ext0 T x) := by
  intro i; unfold ext0; split_ifs
  · exact h _
  · exact le_refl 0

theorem E0_psub {A : Mat ι} (hA : E0 A) (T : Finset ι) : E0 (psub A T) := by
  intro z hz hz0
  have hn : ext0 T z ≠ 0 := by
    intro h0; apply hz0; funext i
    have := congrFun h0 i; rw [ext0_apply] at this; exact this
  obtain ⟨i, h1, h2⟩ := hA _ (ext0_nn hz) hn
  have hi : i ∈ T := by
    by_contra hi; simp [ext0, hi] at h1
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · have := ext0_apply T z ⟨i, hi⟩; simp only at this; rw [← this]; exact h1
  · rw [psub_mulVec]; exact h2

theorem pivot_psub {A X : Mat ι} {T : Finset ι} {γ : Finset T}
    (p : IsPivot A (γ.map (Function.Embedding.subtype _)) X) :
    IsPivot (psub A T) γ (psub X T) := by
  have hv : minor (psub A T) γ ≠ 0 := by
    have := pivot_valid p; rw [minor_map] at this; exact this
  apply pivot_of_forward hv
  intro x
  have h := (p (ext0 T x) (A *ᵥ ext0 T x)).mp rfl
  funext i
  have hi := congrFun h i
  have mem : ∀ j : T, (j : ι) ∈ γ.map (Function.Embedding.subtype _) ↔ j ∈ γ := by
    intro j; simp
  simp only [mix_apply, mem] at hi
  simp only [mix_apply]
  rw [← psub_mulVec, ext0_apply] at hi
  rw [hi]
  simp only [Matrix.mulVec, dotProduct, psub, Matrix.submatrix_apply]
  rw [sum_ext0 T (X i)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  change _ = ext0 T (mix γ x (psub A T *ᵥ x)) j
  by_cases hj : j ∈ T
  · have hm := mem ⟨j, hj⟩
    simp only [Subtype.coe_mk] at hm
    rw [show ext0 T (mix γ x (psub A T *ᵥ x)) j = mix γ x (psub A T *ᵥ x) ⟨j, hj⟩ from
      ext0_apply T _ ⟨j, hj⟩]
    simp only [mix_apply]
    by_cases hg : (⟨j, hj⟩ : T) ∈ γ
    · rw [if_pos (hm.mpr hg), if_pos hg, psub_mulVec]
    · rw [if_neg (fun h => hg (hm.mp h)), if_neg hg]; exact ext0_apply T x ⟨j, hj⟩
  · have : j ∉ γ.map (Function.Embedding.subtype _) := by simp [hj]
    simp only [mix_apply, if_neg this]; simp [ext0, hj]

theorem E0f_psub {A : Mat ι} (hA : E0f A) (T : Finset ι) : E0f (psub A T) := by
  intro γ Y p
  have hv : minor A (γ.map (Function.Embedding.subtype _)) ≠ 0 := by
    rw [minor_map]; exact pivot_valid p
  have q := ppt_spec A _ hv
  rw [pivot_eq p (pivot_psub q)]
  exact E0_psub (hA _ _ q) T

end Principal

end Stone
