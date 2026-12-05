/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Cao's test vectors (Lemma 4.6): solvability, (1) z_K ≠ 0 and z_j > 0, (2) the pivoted
solution, (3) chain-peeling, (4) chain-breaking, (5) the boundedness barrier.
-/
import Stone7.FrameFormulas

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `(z, w = M z + q)` solves `LCP(q, M)`. -/
def Sol (M : Mat ι) (q z : Vec ι) [Fintype ι] : Prop :=
  NN z ∧ NN (M *ᵥ z + q) ∧ Compl z (M *ᵥ z + q)

/-- A walk along the cycle starting at `j + 1` must stop at a positive arc. -/
theorem cycle_walk {s : Fin m → ℝ} (P : Fin m → Prop) (j : Fin m) (h0 : P (j + 1))
    (hstep : ∀ l, P l → s l ≠ 1 → P (l + 1)) (hstop : ∀ l, l ≠ j → P l → s l = 1 → False)
    (hother : ∃ l, l ≠ j ∧ s l = 1) : False := by
  have key : ∀ e : ℕ, e + 1 ≤ m → P (j + 1 + (e : Fin m)) := by
    intro e
    induction e with
    | zero => intro _; simpa using h0
    | succ e ih =>
      intro he
      have hp := ih (by omega)
      have hne : j + 1 + (e : Fin m) ≠ j := by
        intro h
        have h2 : ((e + 1 : ℕ) : Fin m) = 0 := by push_cast; linear_combination h
        have := congrArg Fin.val h2
        rw [Fin.val_cast_of_lt (by omega)] at this; simp at this
      have := hstep _ hp (fun h => hstop _ hne hp h)
      have e2 : j + 1 + ((e + 1 : ℕ) : Fin m) = j + 1 + (e : Fin m) + 1 := by push_cast; ring
      rw [e2]; exact this
  obtain ⟨l, hl, hsl⟩ := hother
  have hle : l = j + 1 + (((l - (j + 1)).val : ℕ) : Fin m) := by
    rw [Fin.cast_val_eq_self]; ring
  have := key (l - (j + 1)).val (by have := (l - (j + 1)).isLt; omega)
  rw [← hle] at this
  exact hstop l hl this hsl

/-- Cao's test vector `q^{(j)}(t)`. -/
def qv (j : Fin m) (t : ℝ) : Vec (Fin m ⊕ κ) := Sum.elim (fun l => if l = j then -1 else 1) (fun _ => t)

section
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

theorem exists_sol (F : IsFrame M s) {j : Fin m} (hj : s j = 1) {t : ℝ}
    (ht : ∀ k, 0 ≤ t + 2 * M (inr k) (inl (j + 1))) : ∃ z, Sol M (qv j t) z := by
  apply F.q0
  refine ⟨Pi.single (inl (j + 1)) 2, ?_, ?_⟩
  · intro x; by_cases h : x = inl (j + 1)
    · subst h; simp
    · simp [h]
  · rintro (l | k)
    · simp only [Pi.add_apply, F.mulVec_inl, qv, Sum.elim_inl]
      simp only [Pi.single_apply, inl.injEq, reduceCtorEq, if_false, mul_zero,
        Finset.sum_const_zero, add_zero, add_left_inj]
      by_cases h : l = j
      · subst h; simp [hj]
      · simp [h]
    · simp only [Pi.add_apply, IsFrame.mulVec_inr, qv, Sum.elim_inr]
      simp only [Pi.single_apply, inl.injEq, reduceCtorEq, if_false, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite]
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, if_true]
      linarith [ht k]

theorem Sol.z_nn {M : Mat ι} [Fintype ι] {q z : Vec ι} (h : Sol M q z) (i : ι) : 0 ≤ z i := h.1 i
theorem Sol.w_nn {M : Mat ι} [Fintype ι] {q z : Vec ι} (h : Sol M q z) (i : ι) :
    0 ≤ (M *ᵥ z + q) i := h.2.1 i
theorem Sol.w_zero {M : Mat ι} [Fintype ι] {q z : Vec ι} (h : Sol M q z) {i : ι} (hz : 0 < z i) :
    (M *ᵥ z + q) i = 0 := by
  have := h.2.2 i; rcases mul_eq_zero.mp this with h' | h'
  · linarith
  · exact h'
theorem Sol.z_zero {M : Mat ι} [Fintype ι] {q z : Vec ι} (h : Sol M q z) {i : ι}
    (hw : 0 < (M *ᵥ z + q) i) : z i = 0 := by
  have := h.2.2 i; rcases mul_eq_zero.mp this with h' | h'
  · exact h'
  · linarith

theorem w_inl (F : IsFrame M s) (z : Vec (Fin m ⊕ κ)) (q : Vec (Fin m ⊕ κ)) (l : Fin m) :
    (M *ᵥ z + q) (inl l) = s l * z (inl (l + 1)) + ∑ k, M (inl l) (inr k) * z (inr k) + q (inl l) := by
  simp [F.mulVec_inl]

theorem w_inr (z : Vec (Fin m ⊕ κ)) (q : Vec (Fin m ⊕ κ)) (k : κ) :
    (M *ᵥ z + q) (inr k) =
      ∑ i, M (inr k) (inl i) * z (inl i) + ∑ l, M (inr k) (inr l) * z (inr l) + q (inr k) := by
  simp [IsFrame.mulVec_inr]

theorem qv_inl (j l : Fin m) (t : ℝ) : (qv (κ := κ) j t) (inl l) = if l = j then -1 else 1 := rfl
theorem qv_inr (j : Fin m) (t : ℝ) (k : κ) : (qv (κ := κ) j t) (inr k) = t := rfl

/-- Lemma 4.6(1), first part: `C z_K ≠ 0`. -/
theorem tk1_C (F : IsFrame M s) {j : Fin m} (hj : s j = 1) {t : ℝ} {z : Vec (Fin m ⊕ κ)}
    (hz : Sol M (qv j t) z) : ¬ ∀ i, ∑ k, M (inl i) (inr k) * z (inr k) = 0 := by
  intro hC
  apply cycle_walk (s := s) (fun l => 0 < z (inl l)) j
  · have := hz.w_nn (inl j)
    rw [w_inl F, hC, qv_inl, if_pos rfl, hj] at this; linarith
  · intro l hl hs
    have hs' : s l = -1 := (F.spm l).resolve_left hs
    have hlj : l ≠ j := by intro h; subst h; exact hs hj
    have := hz.w_zero hl
    rw [w_inl F, hC, qv_inl, if_neg hlj, hs'] at this
    show 0 < z (inl (l + 1)); linarith
  · intro l hlj hl hs
    have := hz.w_zero hl
    rw [w_inl F, hC, qv_inl, if_neg hlj, hs] at this
    linarith [hz.z_nn (inl (l + 1))]
  · exact F.exists_other_pos hj

/-- `z_K ≠ 0`. -/
theorem tk1_K (F : IsFrame M s) {j : Fin m} (hj : s j = 1) {t : ℝ} {z : Vec (Fin m ⊕ κ)}
    (hz : Sol M (qv j t) z) : ∃ k, 0 < z (inr k) := by
  by_contra h; push_neg at h
  apply tk1_C F hj hz
  intro i
  apply Finset.sum_eq_zero
  intro k _
  rw [le_antisymm (h k) (hz.z_nn _), mul_zero]

/-- Lemma 4.6(1), second part: `z_j > 0` and `w_j = 0`. -/
theorem tk1_j (F : IsFrame M s) {j : Fin m} {t : ℝ} (ht : 0 < t) {z : Vec (Fin m ⊕ κ)}
    (hz : Sol M (qv j t) z) : 0 < z (inl j) := by
  by_contra hzj; push_neg at hzj
  have hz0 : z ≠ 0 := by
    intro h0
    have := hz.w_nn (inl j)
    rw [h0, Matrix.mulVec_zero, zero_add, qv_inl, if_pos rfl] at this; linarith
  obtain ⟨x, hx, hMx⟩ := E0_of_E0f F.e0f z hz.1 hz0
  have hw := hz.w_zero hx
  rcases x with l | k
  · have hlj : l ≠ j := by intro h; subst h; linarith
    simp only [Pi.add_apply, qv_inl, if_neg hlj] at hw; linarith
  · simp only [Pi.add_apply, qv_inr] at hw; linarith

theorem tk1_wj (F : IsFrame M s) {j : Fin m} {t : ℝ} (ht : 0 < t) {z : Vec (Fin m ⊕ κ)}
    (hz : Sol M (qv j t) z) : (M *ᵥ z + qv j t : Vec (Fin m ⊕ κ)) (inl j) = 0 :=
  hz.w_zero (tk1_j F ht hz)

/-- The right-hand side after pivoting on `α`. -/
theorem qhat_inl (F : IsFrame M s) (q : Vec (Fin m ⊕ κ)) (a : Fin m) :
    (mix (alp m κ) q 0 - Mal M s *ᵥ mix (alp m κ) 0 q) (inl a) = -(s (a - 1) * q (inl (a - 1))) := by
  simp only [Pi.sub_apply, mix_apply, inl_mem_alp, if_true, Pi.zero_apply, zero_sub]
  congr 1
  simp only [Matrix.mulVec, dotProduct, sum_sum_type', mix_apply, inl_mem_alp, inr_not_mem_alp,
    if_true, if_false, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  simp only [Mal]
  rw [sumG_left]

theorem qhat_inr (F : IsFrame M s) (q : Vec (Fin m ⊕ κ)) (k : κ) :
    (mix (alp m κ) q 0 - Mal M s *ᵥ mix (alp m κ) 0 q) (inr k) =
      q (inr k) - ∑ b, s b * M (inr k) (inl (b + 1)) * q (inl b) := by
  simp only [Pi.sub_apply, mix_apply, inr_not_mem_alp, if_false]
  congr 1
  simp only [Matrix.mulVec, dotProduct, sum_sum_type', mix_apply, inl_mem_alp, inr_not_mem_alp,
    if_true, if_false, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rfl

/-- The pivoted LCP: `v = M^α u + q̂` with `u = (w_α, z_K)`, `v = (z_α, w_K)`. -/
theorem pivoted (F : IsFrame M s) (q z : Vec (Fin m ⊕ κ)) :
    mix (alp m κ) (M *ᵥ z + q) z =
      Mal M s *ᵥ mix (alp m κ) z (M *ᵥ z + q) + (mix (alp m κ) q 0 - Mal M s *ᵥ mix (alp m κ) 0 q) :=
  pivot_affine F.pivot_alp z _ q rfl

/-- A large enough `t` makes `q̂_K` positive. -/
def tbig (M : Mat (Fin m ⊕ κ)) : ℝ := ∑ k, ∑ b, |M (inr k) (inl b)|

theorem tbig_nn (M : Mat (Fin m ⊕ κ)) : 0 ≤ tbig M :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem row_le_tbig (M : Mat (Fin m ⊕ κ)) (k : κ) : ∑ b, |M (inr k) (inl b)| ≤ tbig M :=
  Finset.single_le_sum (f := fun k => ∑ b, |M (inr k) (inl b)|)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ k)

theorem qhat_pos (F : IsFrame M s) (j : Fin m) {t : ℝ} (ht : tbig M < t) (k : κ) :
    0 < (mix (alp m κ) (qv j t) 0 - Mal M s *ᵥ mix (alp m κ) 0 (qv j t)) (inr k) := by
  rw [qhat_inr F]
  have hb : ∑ b, s b * M (inr k) (inl (b + 1)) * qv (κ := κ) j t (inl b) ≤ ∑ b, |M (inr k) (inl b)| := by
    calc ∑ b, s b * M (inr k) (inl (b + 1)) * qv (κ := κ) j t (inl b)
        ≤ ∑ b, |M (inr k) (inl (b + 1))| := by
          apply Finset.sum_le_sum; intro b _
          have h1 : |s b| = 1 := by rcases F.spm b with h | h <;> rw [h] <;> norm_num
          have h2 : |qv (κ := κ) j t (inl b)| = 1 := by
            rw [qv_inl]; split_ifs <;> norm_num
          calc s b * M (inr k) (inl (b + 1)) * qv (κ := κ) j t (inl b)
              ≤ |s b * M (inr k) (inl (b + 1)) * qv (κ := κ) j t (inl b)| := le_abs_self _
            _ = |M (inr k) (inl (b + 1))| := by rw [abs_mul, abs_mul, h1, h2]; ring
      _ = ∑ b, |M (inr k) (inl b)| :=
          Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun b => |M (inr k) (inl b)|)
  rw [qv_inr]; linarith [row_le_tbig M k]

/-- Lemma 4.6(2) (general form): some positive arc `i ≠ j` has `w_{i+1} > 0`. -/
theorem tk2 (F : IsFrame M s) {j : Fin m} (hj : s j = 1) {t : ℝ} (ht : tbig M < t)
    {z : Vec (Fin m ⊕ κ)} (hz : Sol M (qv j t) z) :
    ∃ i, i ≠ j ∧ s i = 1 ∧ 0 < (M *ᵥ z + qv j t : Vec (Fin m ⊕ κ)) (inl (i + 1)) := by
  have htpos : 0 < t := lt_of_le_of_lt (tbig_nn M) ht
  set w := M *ᵥ z + qv j t with hw
  set u := mix (alp m κ) z w
  set v := mix (alp m κ) w z
  have hv := pivoted F (qv j t) z
  have hu_nn : NN u := mix_nn _ hz.1 hz.2.1
  obtain ⟨k0, hk0⟩ := tk1_K F hj hz
  have hu0 : u ≠ 0 := by
    intro h; have := congrFun h (inr k0)
    simp only [u, mix_apply, inr_not_mem_alp, if_false, Pi.zero_apply] at this; linarith
  obtain ⟨x, hx, hMx⟩ := E0_of_E0f (E0f_pivot F.pivot_alp F.e0f) u hu_nn hu0
  have hcomp := mix_compl (alp m κ) hz.2.2
  have hvx : v x = 0 := by
    have := hcomp x; rcases mul_eq_zero.mp this with h | h
    · exact absurd h hx.ne'
    · exact h
  have hvx' := congrFun hv x
  simp only [Pi.add_apply] at hvx'
  rw [← hw] at hvx'
  change v x = _ at hvx'
  rcases x with a | k
  · rw [qhat_inl F] at hvx'
    refine ⟨a - 1, ?_, ?_, ?_⟩
    · intro h
      rw [h, qv_inl, if_pos rfl, hj] at hvx'; linarith
    · have hne : a - 1 ≠ j := by
        intro h; rw [h, qv_inl, if_pos rfl, hj] at hvx'; linarith
      rw [qv_inl, if_neg hne] at hvx'
      rcases F.spm (a - 1) with h | h
      · exact h
      · rw [h] at hvx'; linarith
    · rw [sub_add_cancel]
      simpa [u, mix_apply] using hx
  · have := qhat_pos F j ht k
    linarith

end

/-! ### Chains -/

/-- `u` lies in the chain `P(j)` ending at `j`. -/
def inChain (s : Fin m → ℝ) (j u : Fin m) : Prop :=
  ∃ e : ℕ, e < m ∧ u + (e : Fin m) = j ∧ ∀ e' < e, s (u + (e' : Fin m)) ≠ 1

/-- `u` lies in `P(next j) = {j+1, …, next j}`. -/
def inNext (s : Fin m → ℝ) (j u : Fin m) : Prop :=
  ∃ e : ℕ, e < m ∧ u = j + 1 + (e : Fin m) ∧ ∀ e' < e, s (j + 1 + (e' : Fin m)) ≠ 1

theorem chain_self (s : Fin m → ℝ) (j : Fin m) : inChain s j j :=
  ⟨0, Nat.pos_of_ne_zero (NeZero.ne m), by simp, fun e' h => absurd h (Nat.not_lt_zero _)⟩

theorem natCast_eq_zero_of_lt {e : ℕ} (he : e < m) (h : (e : Fin m) = 0) : e = 0 := by
  have := congrArg Fin.val h; rwa [Fin.val_cast_of_lt he] at this

theorem natCast_pred_add_one : ((m - 1 : ℕ) : Fin m) + 1 = 0 := by
  have h : (((m - 1 : ℕ) + 1 : ℕ) : Fin m) = 0 := by
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne m))]; exact Fin.natCast_self m
  push_cast at h; exact h

theorem chain_pred {s : Fin m → ℝ} {j l : Fin m} (h1 : inChain s j (l + 1)) (h2 : ¬ inChain s j l) :
    s l = 1 := by
  by_contra hs
  obtain ⟨e, he, heq, hall⟩ := h1
  by_cases hm : e + 1 < m
  · apply h2
    refine ⟨e + 1, hm, by rw [← heq]; push_cast; ring, fun e' he' => ?_⟩
    rcases e' with _ | e''
    · simpa using hs
    · have := hall e'' (by omega)
      rwa [show l + ((e'' + 1 : ℕ) : Fin m) = l + 1 + (e'' : Fin m) by push_cast; ring]
  · have hlj : l = j := by
      rw [← heq, show e = m - 1 by omega]
      have : ((m - 1 : ℕ) : Fin m) + 1 = 0 := natCast_pred_add_one
      linear_combination -this
    exact h2 (hlj ▸ chain_self s j)

theorem chain_unique {s : Fin m → ℝ} {j j' u : Fin m} (hj : s j = 1) (hj' : s j' = 1)
    (h : inChain s j u) (h' : inChain s j' u) : j = j' := by
  obtain ⟨e, he, heq, hall⟩ := h
  obtain ⟨e', he', heq', hall'⟩ := h'
  rcases lt_trichotomy e e' with hlt | rfl | hgt
  · exact absurd (heq ▸ hj) (hall' e hlt)
  · rw [← heq, ← heq']
  · exact absurd (heq' ▸ hj') (hall e' hgt)

section
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

/-- Lemma 4.6(3), chain-peeling. -/
theorem tk3 (F : IsFrame M s) {j : Fin m} (hj : s j = 1) {t : ℝ} (ht : 0 < t)
    {z : Vec (Fin m ⊕ κ)} (hz : Sol M (qv j t) z) :
    ∃ k u, 0 < z (inr k) ∧ inChain s j u ∧ M (inr k) (inl u) < 0 := by
  classical
  let z' : Vec (Fin m ⊕ κ) := fun x => match x with
    | inl u => if inChain s j u then 0 else z (inl u)
    | inr k => z (inr k)
  have hz'nn : NN z' := by
    rintro (u | k)
    · simp only [z']; split_ifs
      · exact le_refl 0
      · exact hz.z_nn _
    · exact hz.z_nn _
  obtain ⟨k0, hk0⟩ := tk1_K F hj hz
  have hz'0 : z' ≠ 0 := by
    intro h; have := congrFun h (inr k0); simp only [z', Pi.zero_apply] at this; linarith
  obtain ⟨x, hx, hMx⟩ := E0_of_E0f F.e0f z' hz'nn hz'0
  rcases x with l | k
  · exfalso
    simp only [z'] at hx
    split_ifs at hx with hl
    · exact lt_irrefl _ hx
    have hlj : l ≠ j := by intro h; subst h; exact hl (chain_self s l)
    have hw := hz.w_zero hx
    rw [w_inl F, qv_inl, if_neg hlj] at hw
    rw [F.mulVec_inl] at hMx
    simp only [z'] at hMx
    split_ifs at hMx with hl1
    · have := chain_pred hl1 hl
      rw [this] at hw hMx
      linarith [hz.z_nn (inl (l + 1))]
    · linarith
  · refine ⟨k, ?_⟩
    have hk : 0 < z (inr k) := hx
    have hw := hz.w_zero hk
    rw [w_inr, qv_inr] at hw
    rw [IsFrame.mulVec_inr] at hMx
    simp only [z'] at hMx
    have hsum : ∑ i, M (inr k) (inl i) * (z (inl i) - (if inChain s j i then 0 else z (inl i))) <
        ∑ i : Fin m, (0 : ℝ) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const_zero]; linarith
    obtain ⟨u, _, hu⟩ := Finset.exists_lt_of_sum_lt hsum
    by_cases hc : inChain s j u
    · rw [if_pos hc, sub_zero] at hu
      refine ⟨u, hk, hc, ?_⟩
      by_contra hR; push_neg at hR
      linarith [mul_nonneg hR (hz.z_nn (inl u))]
    · rw [if_neg hc, sub_self, mul_zero] at hu; exact absurd hu (lt_irrefl 0)

/-- Lemma 4.6(4), chain-breaking. -/
theorem tk4 (F : IsFrame M s) {j : Fin m} (hj : s j = 1) {t : ℝ} (ht : 0 < t)
    {z : Vec (Fin m ⊕ κ)} (hz : Sol M (qv j t) z) :
    ∃ k, 0 < M (inl j) (inr k) ∨ ∃ u, inNext s j u ∧ M (inl u) (inr k) < 0 := by
  by_contra hc
  push_neg at hc
  apply cycle_walk (s := s) (fun l => 0 < z (inl l) ∧ inNext s j l) j
  · refine ⟨?_, 0, Nat.pos_of_ne_zero (NeZero.ne m), by simp, fun e' h => absurd h (Nat.not_lt_zero _)⟩
    have hw := tk1_wj F ht hz
    rw [w_inl F, qv_inl, if_pos rfl, hj] at hw
    have : ∑ k, M (inl j) (inr k) * z (inr k) ≤ 0 :=
      Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc k).1 (hz.z_nn _))
    linarith
  · rintro l ⟨hl, e, he, rfl, hall⟩ hs
    have hs' := (F.spm _).resolve_left hs
    have hlj : j + 1 + (e : Fin m) ≠ j := by intro h; rw [h] at hs; exact hs hj
    have hw := hz.w_zero hl
    rw [w_inl F, qv_inl, if_neg hlj, hs'] at hw
    have : 0 ≤ ∑ k, M (inl (j + 1 + (e : Fin m))) (inr k) * z (inr k) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg ((hc k).2 _ ⟨e, he, rfl, hall⟩) (hz.z_nn _))
    refine ⟨by linarith, e + 1, ?_, by push_cast; ring, fun e' he' => ?_⟩
    · by_contra hm
      apply hlj
      rw [show e = m - 1 by omega]
      have : ((m - 1 : ℕ) : Fin m) + 1 = 0 := natCast_pred_add_one
      linear_combination this
    · rcases Nat.lt_or_ge e' e with h | h
      · exact hall e' h
      · rwa [show e' = e by omega]
  · rintro l hlj ⟨hl, hn⟩ hs
    have hw := hz.w_zero hl
    rw [w_inl F, qv_inl, if_neg hlj, hs] at hw
    have : 0 ≤ ∑ k, M (inl l) (inr k) * z (inr k) :=
      Finset.sum_nonneg (fun k _ => mul_nonneg ((hc k).2 _ hn) (hz.z_nn _))
    linarith [hz.z_nn (inl (l + 1))]
  · exact F.exists_other_pos hj

/-- Lemma 4.6(5), the boundedness barrier. -/
theorem tk5 (F : IsFrame M s) {q z : Vec (Fin m ⊕ κ)} (hz : Sol M q z) (hK : ∃ k, 0 < z (inr k))
    {t L : ℝ} (hq : ∀ k, t ≤ q (inr k)) (hL : ∀ k, -L ≤ ∑ i, M (inr k) (inl i) * z (inl i))
    (hLt : L < t) : False := by
  obtain ⟨k0, hk0⟩ := hK
  let z'' : Vec (Fin m ⊕ κ) := Sum.elim (fun _ => 0) (fun k => z (inr k))
  obtain ⟨x, hx, hMx⟩ := E0_of_E0f F.e0f z''
    (by rintro (i | k)
        · exact le_refl 0
        · exact hz.z_nn _)
    (by intro h; have := congrFun h (inr k0); simp [z''] at this; linarith)
  rcases x with i | k
  · simp [z''] at hx
  · have hk : 0 < z (inr k) := hx
    have hw := hz.w_zero hk
    rw [w_inr] at hw
    rw [IsFrame.mulVec_inr] at hMx
    simp [z''] at hMx
    linarith [hL k, hq k]

end

end Stone
