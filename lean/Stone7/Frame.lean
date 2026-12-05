/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Frames (Definition 3.1), the canonical form (Corollary 3.7), and basic frame formulas.
A frame of size `m` lives on the index type `Fin m ⊕ κ`; `α = Fin m` (embedded by `inl`)
and `K = κ` (embedded by `inr`).
-/
import Stone7.Cycle

open scoped Matrix symmDiff
open Sum

namespace Stone

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The index set `α` inside `Fin m ⊕ κ`. -/
def alp (m : ℕ) (κ : Type) : Finset (Fin m ⊕ κ) := Finset.univ.map Function.Embedding.inl

@[simp] theorem mem_alp {x : Fin m ⊕ κ} : x ∈ alp m κ ↔ x.isLeft := by
  cases x <;> simp [alp]

theorem inl_mem_alp (i : Fin m) : (inl i : Fin m ⊕ κ) ∈ alp m κ := by simp
theorem inr_not_mem_alp (k : κ) : (inr k : Fin m ⊕ κ) ∉ alp m κ := by simp

/-- A frame of size `m` (Definition 3.1). -/
structure IsFrame (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) : Prop where
  e0f : E0f M
  q0 : Q0 M
  f1 : F1 M m
  spm : ∀ i, s i = 1 ∨ s i = -1
  hB : ∀ i j, M (inl i) (inl j) = if j = i + 1 then s i else 0
  hdet : minor M (alp m κ) = -1

theorem sum_alp (f : Fin m ⊕ κ → ℝ) : ∑ x ∈ alp m κ, f x = ∑ i, f (inl i) := by
  simp [alp, Finset.sum_map]

theorem sum_sum_type' (f : Fin m ⊕ κ → ℝ) : ∑ x, f x = ∑ i, f (inl i) + ∑ k, f (inr k) :=
  Fintype.sum_sum_type f

/-- The cycle matrix and its determinant `(-1)^(m-1) ∏ s`. -/
def cycMat (m : ℕ) [NeZero m] (s : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if j = i + 1 then s i else 0

theorem det_cycMat (hm : 2 ≤ m) (s : Fin m → ℝ) (hs : ∀ i, s i ≠ 0) :
    (cycMat m s).det = (-1) ^ (m - 1) * ∏ i, s i := by
  rw [det_eq_single _ (finRotate m).symm]
  · rw [Equiv.Perm.sign_symm, sign_finRotate]
    have : ∏ i, cycMat m s ((finRotate m).symm i) i = ∏ i, s i := by
      rw [← Equiv.prod_comp (finRotate m)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [cycMat, finRotate_apply]
    rw [this]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ (m - 1)) with h | h
    · rw [h]; simp only [one_smul]
      have h2 : ((-1 : ℝ)) ^ (m - 1) = 1 := by
        have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h; simpa using this
      rw [h2, one_mul]
    · rw [h]
      have h2 : ((-1 : ℝ)) ^ (m - 1) = -1 := by
        have := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h; simpa using this
      rw [h2]; simp
  · intro σ hσ
    ext1 i
    have h := hσ i
    simp only [cycMat] at h
    split_ifs at h with h1
    · rw [Equiv.eq_symm_apply, finRotate_apply]; exact h1.symm
    · exact absurd rfl h

theorem minor_alp_eq (M : Mat (Fin m ⊕ κ)) :
    minor M (alp m κ) = (Matrix.of fun i j : Fin m => M (inl i) (inl j)).det := by
  unfold alp; rw [minor_image_fin]; rfl

/-! ### The canonical form -/

theorem two_le_of_neg {X : Mat ι'} [Fintype ι'] [DecidableEq ι'] (hE : E0 X) {J : Finset ι'}
    (hJ : minor X J < 0) : 2 ≤ J.card := by
  by_contra h
  rcases (by omega : J.card = 0 ∨ J.card = 1) with h0 | h1
  · rw [Finset.card_eq_zero] at h0; subst h0; simp at hJ; linarith
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
    rw [minor_one] at hJ
    obtain ⟨i, hi, hx⟩ := hE (Pi.single j 1) (fun i => by
      by_cases h : i = j
      · subst h; simp
      · simp [h]) (by intro h; have := congrFun h j; simp at this)
    have : i = j := by by_contra h; simp [h] at hi
    subst this
    simp [Matrix.mulVec_single] at hx
    linarith

/-- Corollary 3.7 (canonical form): a matrix in `E₀ᶠ ∩ Q₀ \ P₀` has a pivot which, after
relabelling and positive row scaling, is a frame of size `m ≥ 2`. -/
theorem frame_of_core {ι : Type} [Fintype ι] [DecidableEq ι] (X : Mat ι) (hEX : E0f X)
    (hQX : Q0 X) {J : Finset ι} (hF : F1 X J.card) (hJ : minor X J < 0) :
    ∃ (hm : 2 ≤ J.card) (c : Fin J.card ↪ ι), Finset.univ.map c = J ∧
      (∀ a b, X (c a) (c b) ≠ 0 ↔ b = finRotate _ a) ∧
      ∃ (M : Mat (Fin J.card ⊕ {x // x ∉ J})) (s : Fin J.card → ℝ),
      haveI : NeZero J.card := ⟨by omega⟩
      IsFrame M s ∧ ∀ a, (s a = 1 ↔ 0 < X (c a) (c (finRotate _ a))) := by
  have hm := two_le_of_neg (E0_of_E0f hEX) hJ
  refine ⟨hm, ?_⟩
  haveI : NeZero J.card := ⟨by omega⟩
  set m := J.card with hmdef
  obtain ⟨c, hcJ, harc⟩ := cycle_structure X J hm
    (fun γ h1 h2 h3 => proper_minors_zero hJ hF γ h1 h2 h3) hJ.ne
  refine ⟨c, hcJ, harc, ?_⟩
  suffices H : ∃ (M : Mat (Fin m ⊕ {x // x ∉ J})) (s : Fin m → ℝ), IsFrame M s ∧
      ∀ a, (s a = 1 ↔ 0 < X (c a) (c (a + 1))) by
    obtain ⟨M, s, h1, h2⟩ := H
    exact ⟨M, s, h1, fun a => by rw [h2 a, finRotate_apply]⟩
  -- the relabelling
  have hcmem : ∀ a, c a ∈ J := fun a => by
    have := Finset.mem_map_of_mem c (Finset.mem_univ a); rwa [hcJ] at this
  let f : Fin m ⊕ {x // x ∉ J} → ι := Sum.elim c Subtype.val
  have fbij : Function.Bijective f := by
    constructor
    · rintro (a | ⟨x, hx⟩) (b | ⟨y, hy⟩) h <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
      · rw [c.injective h]
      · exact absurd (h ▸ hcmem a) hy
      · exact absurd (h.symm ▸ hcmem b) hx
      · subst h; rfl
    · intro x
      by_cases hx : x ∈ J
      · rw [← hcJ] at hx; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact ⟨inl a, rfl⟩
      · exact ⟨inr ⟨x, hx⟩, rfl⟩
  let e := Equiv.ofBijective f fbij
  let N : Mat (Fin m ⊕ {x // x ∉ J}) := X.submatrix e e
  have hrel : Rel e N X := rel_submatrix' e X
  have hrel' := hrel.symm
  have hEN : E0f N := hrel'.E0f hEX
  have hQN : Q0 N := hrel'.Q0 hQX
  have hFN : F1 N m := hrel'.F1 hF
  have hNarc : ∀ a b : Fin m, N (inl a) (inl b) ≠ 0 ↔ b = a + 1 := by
    intro a b; rw [← finRotate_apply]; exact harc a b
  -- scaling
  let β : Fin m → ℝ := fun a => |N (inl a) (inl (a + 1))|
  have hβ : ∀ a, 0 < β a := fun a => abs_pos.mpr ((hNarc a (a + 1)).mpr rfl)
  let l : Fin m ⊕ {x // x ∉ J} → ℝ := Sum.elim (fun a => (β a)⁻¹) (fun _ => 1)
  have hl : ∀ x, 0 < l x := by
    rintro (a | k)
    · exact inv_pos.mpr (hβ a)
    · exact one_pos
  let s : Fin m → ℝ := fun a => N (inl a) (inl (a + 1)) / β a
  have hs : ∀ a, s a = 1 ∨ s a = -1 := by
    intro a
    have hne := (hNarc a (a + 1)).mpr rfl
    simp only [s, β]
    rcases lt_or_gt_of_ne hne with h | h
    · right; rw [abs_of_neg h, div_neg, div_self h.ne]
    · left; rw [abs_of_pos h, div_self h.ne']
  have hsX : ∀ a, (s a = 1 ↔ 0 < X (c a) (c (a + 1))) := by
    intro a
    have hne := (hNarc a (a + 1)).mpr rfl
    have hN : N (inl a) (inl (a + 1)) = X (c a) (c (a + 1)) := rfl
    simp only [s, β]
    rw [← hN]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h, div_neg, div_self h.ne]; constructor <;> intro h' <;> linarith
    · rw [abs_of_pos h, div_self h.ne']; simp [h]
  refine ⟨rscale l N, s, ⟨E0f_rscale hl hEN, Q0_rscale hl hQN, F1_rscale hl hFN, hs, ?_, ?_⟩, hsX⟩
  · intro a b
    simp only [rscale, l, Sum.elim_inl]
    split_ifs with h
    · subst h; simp only [s]; field_simp
    · have : N (inl a) (inl b) = 0 := by
        by_contra hne; exact h ((hNarc a b).mp hne)
      rw [this, mul_zero]
  · -- the determinant
    have hneg : minor (rscale l N) (alp m _) < 0 := by
      rw [minor_rscale]
      apply mul_neg_of_pos_of_neg (prod_pos' hl _)
      have : (alp m {x // x ∉ J}).map e.toEmbedding = J := by
        ext x; rw [← Finset.ext_iff.mp hcJ x]
        simp only [alp, Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding,
          Function.Embedding.inl_apply]
        constructor
        · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
        · rintro ⟨a, rfl⟩; exact ⟨inl a, ⟨a, rfl⟩, rfl⟩
      rw [← hrel.minor, this]; exact hJ
    have hB : ∀ a b, rscale l N (inl a) (inl b) = if b = a + 1 then s a else 0 := by
      intro a b
      simp only [rscale, l, Sum.elim_inl]
      split_ifs with h
      · subst h; simp only [s]; field_simp
      · have : N (inl a) (inl b) = 0 := by
          by_contra hne; exact h ((hNarc a b).mp hne)
        rw [this, mul_zero]
    have hval : minor (rscale l N) (alp m _) = (-1) ^ (m - 1) * ∏ i, s i := by
      rw [minor_alp_eq, ← det_cycMat hm s (fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num)]
      congr 1; ext i j; simp [hB, cycMat]
    have hsq : ∀ i, s i ^ 2 = 1 := fun i => by rcases hs i with h | h <;> rw [h] <;> norm_num
    have hprod : (∏ i, s i) ^ 2 = 1 := by rw [← Finset.prod_pow]; simp [hsq]
    have hpm : ((-1 : ℝ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hsq2 : (minor (rscale l N) (alp m _)) ^ 2 = 1 := by rw [hval, mul_pow, hprod, hpm, one_mul]
    nlinarith [hsq2, hneg]

/-- Corollary 3.7 (canonical form): a matrix in `E₀ᶠ ∩ Q₀ \ P₀` has a pivot which, after
relabelling and positive row scaling, is a frame of size `m ≥ 2`. -/
theorem exists_frame {ι : Type} [Fintype ι] [DecidableEq ι] (A : Mat ι) (hE : E0f A)
    (hQ : Q0 A) (hn : ¬ P0 A) :
    ∃ (J : Finset ι) (hm : 2 ≤ J.card), ∃ (M : Mat (Fin J.card ⊕ {x // x ∉ J})) (s : Fin J.card → ℝ),
      haveI : NeZero J.card := ⟨by omega⟩
      IsFrame M s := by
  obtain ⟨S, X, J, p, hJ, hF⟩ := exists_least_neg hn
  obtain ⟨hm, c, _, _, M, s, hM, _⟩ := frame_of_core X (E0f_pivot p hE) (Q0_pivot p hQ) hF hJ
  exact ⟨J, hm, M, s, hM⟩

end Stone
