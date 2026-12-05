/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Frame formulas (Lemma 3.3), (E1), (E2), Lemma 3.2 (k₊ ≥ 2), the dual frame and Lemma 3.4.
-/
import Stone7.Frame

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem fin_add_one_ne (hm : 2 ≤ m) (i : Fin m) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin m) = 0 := by
    have := congrArg (· - i) h; simpa using this
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  exact absurd h1 (by simp [Fin.ext_iff])

theorem eq_add_one_iff (a c : Fin m) : a = c + 1 ↔ c = a - 1 := by
  constructor <;> rintro rfl <;> simp

section
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

theorem IsFrame.mulVec_inl (F : IsFrame M s) (z : Vec (Fin m ⊕ κ)) (i : Fin m) :
    (M *ᵥ z) (inl i) = s i * z (inl (i + 1)) + ∑ k, M (inl i) (inr k) * z (inr k) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_sum_type']
  congr 1
  simp only [F.hB, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem IsFrame.mulVec_inr (M : Mat (Fin m ⊕ κ)) (z : Vec (Fin m ⊕ κ)) (k : κ) :
    (M *ᵥ z) (inr k) = ∑ i, M (inr k) (inl i) * z (inl i) + ∑ l, M (inr k) (inr l) * z (inr l) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_sum_type']

theorem IsFrame.s_sq (F : IsFrame M s) (i : Fin m) : s i * s i = 1 := by
  rcases F.spm i with h | h <;> rw [h] <;> norm_num

theorem IsFrame.s_ne (F : IsFrame M s) (i : Fin m) : s i ≠ 0 := by
  rcases F.spm i with h | h <;> rw [h] <;> norm_num

theorem IsFrame.two_le (F : IsFrame M s) : 2 ≤ m := by
  by_contra h
  have : m = 1 := by have := NeZero.ne m; omega
  subst this
  have h := F.hdet
  rw [minor_alp_eq] at h
  rw [Matrix.det_fin_one] at h
  simp only [Matrix.of_apply, F.hB] at h
  rw [if_pos (Subsingleton.elim _ _)] at h
  -- B = (s 0), a 1×1 negative minor; contradicts E0
  have hE := E0_of_E0f F.e0f
  obtain ⟨i, hi, hx⟩ := hE (Pi.single (inl 0) 1) (fun i => by
      by_cases h : i = inl 0
      · subst h; simp
      · simp [h]) (by intro h; have := congrFun h (inl 0); simp at this)
  have : i = inl 0 := by by_contra hne; simp [hne] at hi
  subst this
  simp [Matrix.mulVec_single, F.hB] at hx
  linarith

theorem IsFrame.prod_s (F : IsFrame M s) : ∏ i, s i = (-1) ^ m := by
  have hm := F.two_le
  have h := F.hdet
  rw [minor_alp_eq] at h
  have e : (Matrix.of fun i j : Fin m => M (inl i) (inl j)) = cycMat m s := by
    ext i j; simp [F.hB, cycMat]
  rw [e, det_cycMat hm s F.s_ne] at h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  rw [pow_succ]
  have hu : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  calc ∏ i, s i = ((-1) ^ n * (-1) ^ n) * ∏ i, s i := by rw [hu, one_mul]
    _ = (-1) ^ n * ((-1) ^ n * ∏ i, s i) := by ring
    _ = (-1) ^ n * (-1) := by rw [h]

/-- Lemma 3.2: some arc is positive. -/
theorem IsFrame.exists_pos (F : IsFrame M s) : ∃ j, s j = 1 := by
  by_contra hc; push_neg at hc
  have hneg : ∀ i, s i = -1 := fun i => (F.spm i).resolve_left (hc i)
  let z : Vec (Fin m ⊕ κ) := Sum.elim (fun _ => 1) (fun _ => 0)
  obtain ⟨x, hx, hMx⟩ := E0_of_E0f F.e0f z (by rintro (i | k) <;> simp [z])
    (by intro h; have := congrFun h (inl 0); simp [z] at this)
  rcases x with i | k
  · rw [F.mulVec_inl] at hMx; simp [z, hneg] at hMx; linarith
  · simp [z] at hx

/-- Lemma 3.2: the number of positive arcs is even, so a positive arc has a positive partner. -/
theorem IsFrame.exists_other_pos (F : IsFrame M s) {j : Fin m} (hj : s j = 1) :
    ∃ l, l ≠ j ∧ s l = 1 := by
  by_contra hc; push_neg at hc
  have hneg : ∀ i, i ≠ j → s i = -1 := fun i hi => (F.spm i).resolve_left (hc i hi)
  have h := F.prod_s
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hj, one_mul,
    Finset.prod_congr rfl (fun i hi => hneg i (Finset.ne_of_mem_erase hi)),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin] at h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  simp only [Nat.add_sub_cancel, pow_succ] at h
  have : ((-1 : ℝ)) ^ n ≠ 0 := by simp
  apply this; linarith

/-- The γ-inverse of `B` on `α`. -/
def Ginv (s : Fin m → ℝ) : Mat (Fin m ⊕ κ) := fun x y =>
  match x, y with
  | inl a, inl b => if a = b + 1 then s b else 0
  | _, _ => 0

/-- The pivot `M^α` (Lemma 3.3). -/
def Mal (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) : Mat (Fin m ⊕ κ) := fun x y =>
  match x, y with
  | inl a, inl b => if a = b + 1 then s b else 0
  | inl a, inr k => -(s (a - 1)) * M (inl (a - 1)) (inr k)
  | inr k, inl b => s b * M (inr k) (inl (b + 1))
  | inr k, inr l => M (inr k) (inr l) - ∑ i, s i * M (inr k) (inl (i + 1)) * M (inl i) (inr l)

theorem sumG_left (s : Fin m → ℝ) (a : Fin m) (f : Fin m → ℝ) :
    ∑ c, (if a = c + 1 then s c else 0) * f c = s (a - 1) * f (a - 1) := by
  simp only [eq_add_one_iff, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem sumG_right (s : Fin m → ℝ) (b : Fin m) (f : Fin m → ℝ) :
    ∑ c, f c * (if c = b + 1 then s b else 0) = f (b + 1) * s b := by
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']; simp

theorem IsFrame.ginv (F : IsFrame M s) : GInv M (Ginv (κ := κ) s) (alp m κ) := by
  constructor
  · intro x hx y hy
    rcases x with a | k
    · rcases y with b | l
      · rw [sum_alp]
        simp only [Ginv, F.hB]
        rw [sumG_left]
        simp only [sub_add_cancel, inl.injEq]
        by_cases h : b = a
        · subst h; simp [F.s_sq]
        · simp [h, Ne.symm h]
      · simp at hy
    · simp at hx
  · intro x hx y hy
    rcases x with a | k
    · rcases y with b | l
      · rw [sum_alp]
        simp only [Ginv, F.hB]
        rw [sumG_right]
        simp only [inl.injEq]
        by_cases h : a = b
        · subst h; simp [F.s_sq]
        · rw [if_neg (by intro h'; exact h (add_right_cancel h').symm), if_neg h]; simp
      · simp at hy
    · simp at hx

theorem IsFrame.mal_eq (F : IsFrame M s) : blockPPT M (Ginv (κ := κ) s) (alp m κ) = Mal M s := by
  ext x y
  rcases x with a | k <;> rcases y with b | l
  · simp [blockPPT, Mal, Ginv]
  · simp only [blockPPT, Mal, inl_mem_alp, inr_not_mem_alp, if_true, if_false]
    rw [sum_alp]; simp only [Ginv]; rw [sumG_left]; ring
  · simp only [blockPPT, Mal, inl_mem_alp, inr_not_mem_alp, if_true, if_false]
    rw [sum_alp]; simp only [Ginv]; rw [sumG_right]; ring
  · simp only [blockPPT, Mal, inl_mem_alp, inr_not_mem_alp, if_true, if_false]
    congr 1
    rw [sum_alp]
    simp only [sum_alp, Ginv]
    have : ∀ c, ∑ d, M (inr k) (inl c) * (if c = d + 1 then s d else 0) * M (inl d) (inr l) =
        M (inr k) (inl c) * (s (c - 1) * M (inl (c - 1)) (inr l)) := by
      intro c
      simp only [mul_assoc]
      rw [← Finset.mul_sum, sumG_left]
    rw [Finset.sum_congr rfl (fun c _ => this c)]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin m))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Equiv.coe_addRight, add_sub_cancel_right]; ring

theorem IsFrame.pivot_alp (F : IsFrame M s) : IsPivot M (alp m κ) (Mal M s) := by
  rw [← F.mal_eq]; exact blockPPT_pivot F.ginv

/-- `det (M^α)_J = - det M_{α ∆ J}`. -/
theorem IsFrame.minor_mal (F : IsFrame M s) (J : Finset (Fin m ⊕ κ)) :
    minor (Mal M s) J = - minor M (alp m κ ∆ J) := by
  have := pivot_minor F.pivot_alp J
  rw [F.hdet] at this; linarith

/-- (E1) -/
theorem IsFrame.E1 (F : IsFrame M s) (hm : 3 ≤ m) (i : Fin m) (k : κ) :
    M (inl i) (inr k) * M (inr k) (inl i) ≤ 0 := by
  have h := F1_self F.f1 {inl i, inr k} (by rw [Finset.card_pair (by simp)]; omega)
  rw [minor_two _ (by simp), F.hB, if_neg (fin_add_one_ne F.two_le i).symm] at h
  linarith

/-- (E2), written at `i - 1 ↦ i + 1`: `s_i s_{i+1} c_{i,k} r_{k,i+2} ≥ 0`. -/
theorem IsFrame.E2 (F : IsFrame M s) (hm : 3 ≤ m) (i : Fin m) (k : κ) :
    0 ≤ s i * s (i + 1) * M (inl i) (inr k) * M (inr k) (inl (i + 1 + 1)) := by
  have h := F.f1 _ _ F.pivot_alp {inl (i + 1), inr k} (by rw [Finset.card_pair (by simp)]; omega)
  rw [minor_two _ (by simp)] at h
  simp only [Mal] at h
  rw [if_neg (fin_add_one_ne F.two_le (i + 1)).symm] at h
  simp only [add_sub_cancel_right] at h
  linarith

/-- Lemma 3.4(b): a pivot whose `α`-block is `B` is again a frame. -/
theorem IsFrame.of_pivot (F : IsFrame M s) {S : Finset (Fin m ⊕ κ)} {M' : Mat (Fin m ⊕ κ)}
    (p : IsPivot M S M') (hB : ∀ i j, M' (inl i) (inl j) = M (inl i) (inl j)) : IsFrame M' s where
  e0f := E0f_pivot p F.e0f
  q0 := Q0_pivot p F.q0
  f1 := F1_pivot p F.f1
  spm := F.spm
  hB := fun i j => by rw [hB, F.hB]
  hdet := by rw [minor_alp_eq, ← F.hdet, minor_alp_eq]; congr 1; ext i j; simp [hB]

/-! ### The dual frame (Lemma 3.4(a)) -/

/-- The relabelling `j ↦ -j` on `α`. -/
def negEquiv (m : ℕ) [NeZero m] (κ : Type) : (Fin m ⊕ κ) ≃ (Fin m ⊕ κ) :=
  Equiv.sumCongr (Equiv.neg (Fin m)) (Equiv.refl κ)

/-- The dual frame matrix: `M^α` relabelled by `j ↦ -j`. -/
def dualM (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) : Mat (Fin m ⊕ κ) :=
  (Mal M s).submatrix (negEquiv m κ) (negEquiv m κ)

def dualS (s : Fin m → ℝ) : Fin m → ℝ := fun a => s (-a - 1)

theorem dualM_inl_inl (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) (a b : Fin m) :
    dualM M s (inl a) (inl b) = if b = a + 1 then dualS s a else 0 := by
  simp only [dualM, negEquiv, Matrix.submatrix_apply, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.neg_apply, Mal, dualS]
  by_cases h : b = a + 1
  · subst h; rw [if_pos (by ring), if_pos rfl]; congr 1; ring
  · rw [if_neg, if_neg h]; intro h'; apply h
    linear_combination h'

theorem dualM_inl_inr (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) (a : Fin m) (k : κ) :
    dualM M s (inl a) (inr k) = -(s (-a - 1)) * M (inl (-a - 1)) (inr k) := by
  simp [dualM, negEquiv, Mal]

theorem dualM_inr_inl (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) (k : κ) (b : Fin m) :
    dualM M s (inr k) (inl b) = s (-b) * M (inr k) (inl (-b + 1)) := by
  simp [dualM, negEquiv, Mal]

theorem dualM_inr_inr (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) (k l : κ) :
    dualM M s (inr k) (inr l) = Mal M s (inr k) (inr l) := by
  simp [dualM, negEquiv]

theorem IsFrame.dual (F : IsFrame M s) : IsFrame (dualM M s) (dualS s) := by
  have p := F.pivot_alp
  have hrel : Rel (negEquiv m κ).symm (Mal M s) (dualM M s) := by
    intro x y; simp [dualM, negEquiv]
  refine ⟨hrel.E0f (E0f_pivot p F.e0f), hrel.Q0 (Q0_pivot p F.q0), hrel.F1 (F1_pivot p F.f1),
    fun a => F.spm _, dualM_inl_inl M s, ?_⟩
  have h1 := hrel.minor (alp m κ)
  have h2 : (alp m κ).map (negEquiv m κ).symm.toEmbedding = alp m κ := by
    ext x; rcases x with a | k <;> simp [alp, negEquiv]
  rw [h2] at h1; rw [h1, F.minor_mal]; simp [F.hdet]

end

end Stone
