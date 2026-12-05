/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Lemma 4.9 (cut-peeling, Cao's Lemma 3.2).
-/
import Stone7.Jacobi

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

theorem mal_mulVec_inl (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) (u : Vec (Fin m ⊕ κ)) (l : Fin m) :
    (Mal M s *ᵥ u) (inl l) = s (l - 1) * u (inl (l - 1)) +
      ∑ k, -(s (l - 1)) * M (inl (l - 1)) (inr k) * u (inr k) := by
  simp only [Matrix.mulVec, dotProduct, sum_sum_type', Mal]
  congr 1
  rw [sumG_left]

theorem mal_mulVec_inr (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) (u : Vec (Fin m ⊕ κ)) (k : κ) :
    (Mal M s *ᵥ u) (inr k) = ∑ c, s c * M (inr k) (inl (c + 1)) * u (inl c) +
      ∑ l, Mal M s (inr k) (inr l) * u (inr l) := by
  simp only [Matrix.mulVec, dotProduct, sum_sum_type']
  rfl

theorem cast_inj_lt {i j : ℕ} (hi : i < m) (hj : j < m) (h : ((i : ℕ) : Fin m) = (j : ℕ)) :
    i = j := by
  have := congrArg Fin.val h
  rwa [Fin.val_cast_of_lt hi, Fin.val_cast_of_lt hj] at this

/-- Lemma 4.9 (cut-peeling). Here `I₊ = {a, b}` and the chain `P(b)` has length at least 2. -/
theorem cut (F : IsFrame M s) {a b : Fin m} (ha : s a = 1) (hb : s b = 1) (hab : a ≠ b)
    (honly : ∀ l, s l = 1 → l = a ∨ l = b) (hℓ : a + 1 ≠ b) :
    (∃ k u, inChain s b u ∧ u ≠ a + 1 ∧ M (inr k) (inl u) < 0) ∧
    (∃ k u, inChain s b u ∧ u ≠ a + 1 ∧ 0 < M (inr k) (inl u)) := by
  classical
  let pos : ℕ → Fin m := fun i => a + 1 + (i : Fin m)
  set ℓ := (b - (a + 1)).val with hℓdef
  have hbpos : pos ℓ = b := by simp only [pos, ℓ, Fin.cast_val_eq_self]; ring
  have hm1 : pos (m - 1) = a := by
    simp only [pos]; linear_combination (natCast_pred_add_one (m := m))
  have hℓm : ℓ < m := (b - (a + 1)).isLt
  have hpos_inj : ∀ i j, i < m → j < m → pos i = pos j → i = j := by
    intro i j hi hj h
    exact cast_inj_lt hi hj (by simpa [pos] using h)
  have hℓ1 : 1 ≤ ℓ := by
    by_contra h0
    have : ℓ = 0 := by omega
    apply hℓ; rw [← hbpos, this]; simp [pos]
  have hℓ2 : ℓ ≤ m - 2 := by
    by_contra h
    have : ℓ = m - 1 := by omega
    apply hab; rw [← hbpos, this, hm1]
  have hneg : ∀ i, i < ℓ → s (pos i) ≠ 1 := by
    intro i hi h
    rcases honly _ h with h' | h'
    · rw [← hm1] at h'; have := hpos_inj _ _ (by omega) (by omega) h'; omega
    · rw [← hbpos] at h'; have := hpos_inj _ _ (by omega) (by omega) h'; omega
  have hneg' : ∀ i, i < ℓ → s (pos i) = -1 := fun i hi => (F.spm _).resolve_left (hneg i hi)
  have hchain : ∀ i, i ≤ ℓ → inChain s b (pos i) := by
    intro i hi
    refine ⟨ℓ - i, by omega, ?_, fun e' he' => ?_⟩
    · rw [← hbpos]; simp only [pos]
      rw [show ((ℓ : ℕ) : Fin m) = (i : Fin m) + ((ℓ - i : ℕ) : Fin m) by
        rw [← Nat.cast_add, Nat.add_sub_cancel' hi]]; ring
    · have := hneg (i + e') (by omega)
      simpa [pos, add_assoc] using this
  have hne0 : ∀ i, 1 ≤ i → i ≤ ℓ → pos i ≠ a + 1 := by
    intro i h1 h2 h
    have := hpos_inj i 0 (by omega) (by omega) (by simpa [pos] using h)
    omega
  -- the solution
  obtain ⟨t, z, ht0, ht, hz⟩ := exists_sol_big F hb 0
  set w := M *ᵥ z + qv b t with hw
  have hzb : 0 < z (inl b) := tk1_j F ht0 hz
  have hwb : w (inl b) = 0 := tk1_wj F ht0 hz
  obtain ⟨i0, hi0b, hsi0, hwi0⟩ := tk2 F hb ht hz
  have hi0 : i0 = a := (honly i0 hsi0).resolve_right hi0b
  subst hi0
  have hza1 : z (inl (i0 + 1)) = 0 := hz.z_zero hwi0
  obtain ⟨k0, hk0⟩ := tk1_K F hb hz
  -- the first positive point of the chain after a + 1
  have hex : ∃ r, r + 1 ≤ ℓ ∧ 0 < z (inl (pos (r + 1))) := ⟨ℓ - 1, by omega, by
    rw [show ℓ - 1 + 1 = ℓ by omega, hbpos]; exact hzb⟩
  set r := Nat.find hex with hrdef
  obtain ⟨hrℓ, hzr⟩ := Nat.find_spec hex
  have hzle : ∀ i, i ≤ r → z (inl (pos i)) = 0 := by
    intro i hi
    rcases i with _ | i
    · simpa [pos] using hza1
    · have := Nat.find_min hex (show i < r by omega)
      push_neg at this
      exact le_antisymm (this (by omega)) (hz.z_nn _)
  have hwr : w (inl (pos (r + 1))) = 0 := hz.w_zero hzr
  have hqa : ∀ l, l ≠ i0 + 1 → l - 1 ≠ b → s (l - 1) = -1 := by
    intro l h1 h2
    rcases F.spm (l - 1) with h | h
    · rcases honly _ h with h' | h'
      · exact absurd (by rw [← h']; ring) h1
      · exact absurd h' h2
    · exact h
  constructor
  · -- a negative entry, in M
    let D1 : Fin m → Prop := fun u => ∃ i, r < i ∧ i ≤ ℓ ∧ u = pos i
    let z' : Vec (Fin m ⊕ κ) := fun x => match x with
      | inl u => if D1 u then 0 else z (inl u)
      | inr k => z (inr k)
    have hz'nn : NN z' := by
      rintro (u | k)
      · simp only [z']; split_ifs
        · exact le_refl 0
        · exact hz.z_nn _
      · exact hz.z_nn _
    have hz'0 : z' ≠ 0 := by
      intro h; have := congrFun h (inr k0); simp only [z', Pi.zero_apply] at this; linarith
    obtain ⟨x, hx, hMx⟩ := E0_of_E0f F.e0f z' hz'nn hz'0
    rcases x with l | k
    · exfalso
      simp only [z'] at hx
      split_ifs at hx with hl
      · exact lt_irrefl _ hx
      have hlb : l ≠ b := fun h => hl ⟨ℓ, by omega, le_refl _, by rw [hbpos, h]⟩
      have hwl := hz.w_zero hx
      rw [w_inl F, qv_inl, if_neg hlb] at hwl
      rw [F.mulVec_inl] at hMx
      simp only [z'] at hMx
      split_ifs at hMx with hl1
      · obtain ⟨i, hri, hiℓ, hi⟩ := hl1
        have hl' : l = pos (i - 1) := by
          have : l = l + 1 - 1 := by ring
          rw [this, hi]; simp only [pos]; rw [show i = (i - 1) + 1 by omega]; push_cast; ring
        rcases Nat.lt_or_ge r (i - 1) with h | h
        · exact hl ⟨i - 1, h, by omega, hl'⟩
        · rw [hl', hzle (i - 1) (by omega)] at hx; exact lt_irrefl _ hx
      · linarith
    · have hk : 0 < z (inr k) := hx
      have hwk := hz.w_zero hk
      rw [w_inr, qv_inr] at hwk
      rw [IsFrame.mulVec_inr] at hMx
      simp only [z'] at hMx
      have hsum : ∑ u, M (inr k) (inl u) * (z (inl u) - (if D1 u then 0 else z (inl u))) <
          ∑ u : Fin m, (0 : ℝ) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const_zero]; linarith
      obtain ⟨u, _, hu⟩ := Finset.exists_lt_of_sum_lt hsum
      by_cases hc : D1 u
      · rw [if_pos hc, sub_zero] at hu
        obtain ⟨i, hri, hiℓ, rfl⟩ := hc
        refine ⟨k, pos i, hchain i hiℓ, hne0 i (by omega) hiℓ, ?_⟩
        by_contra hR; push_neg at hR
        linarith [mul_nonneg hR (hz.z_nn (inl (pos i)))]
      · rw [if_neg hc, sub_self, mul_zero] at hu; exact absurd hu (lt_irrefl 0)
  · -- a positive entry, in M^α
    let D0 : Fin m → Prop := fun c => ∃ i, i ≤ r ∧ c = pos i
    set u := mix (alp m κ) z w
    set v := mix (alp m κ) w z
    have hv := pivoted F (qv b t) z
    rw [← hw] at hv
    have hcomp := mix_compl (alp m κ) hz.2.2
    let u' : Vec (Fin m ⊕ κ) := fun x => match x with
      | inl c => if D0 c then 0 else w (inl c)
      | inr k => z (inr k)
    have hu'nn : NN u' := by
      rintro (c | k)
      · simp only [u']; split_ifs
        · exact le_refl 0
        · exact hz.w_nn _
      · exact hz.z_nn _
    have hu'0 : u' ≠ 0 := by
      intro h; have := congrFun h (inr k0); simp only [u', Pi.zero_apply] at this; linarith
    obtain ⟨x, hx, hMx⟩ := E0_of_E0f (E0f_pivot F.pivot_alp F.e0f) u' hu'nn hu'0
    have hvx := congrFun hv
    rcases x with l | k
    · exfalso
      simp only [u'] at hx
      split_ifs at hx with hl
      · exact lt_irrefl _ hx
      have hzl : z (inl l) = 0 := hz.z_zero hx
      have hvl := hvx (inl l)
      simp only [Pi.add_apply, mix_apply, inl_mem_alp, if_true] at hvl
      rw [qhat_inl F, hzl, mal_mulVec_inl] at hvl
      rw [mal_mulVec_inl] at hMx
      simp only [u', mix_apply, inl_mem_alp, inr_not_mem_alp, if_true, if_false] at hMx hvl
      have hl1 : ¬ D0 (l - 1) := by
        rintro ⟨i, hir, hi⟩
        have hl' : l = pos (i + 1) := by
          have : l = l - 1 + 1 := by ring
          rw [this, hi]; simp only [pos]; push_cast; ring
        rcases Nat.lt_or_ge i r with h | h
        · exact hl ⟨i + 1, by omega, hl'⟩
        · rw [show i = r by omega] at hl'
          rw [hl', hwr] at hx; exact lt_irrefl _ hx
      rw [if_neg hl1] at hMx
      have hql : s (l - 1) * qv (κ := κ) b t (inl (l - 1)) < 0 := by
        by_cases hlb : l - 1 = b
        · rw [hlb, qv_inl, if_pos rfl, hb]; norm_num
        · rw [qv_inl, if_neg hlb, hqa l (fun h => hl ⟨0, Nat.zero_le _, by rw [h]; simp [pos]⟩) hlb]
          norm_num
      linarith
    · have hk : 0 < z (inr k) := hx
      have hwk : w (inr k) = 0 := hz.w_zero hk
      have hvk := hvx (inr k)
      simp only [Pi.add_apply, mix_apply, inr_not_mem_alp, if_false] at hvk
      rw [hwk, mal_mulVec_inr] at hvk
      rw [mal_mulVec_inr] at hMx
      have hq := qhat_pos F b ht k
      simp only [u', mix_apply, inl_mem_alp, inr_not_mem_alp, if_true, if_false] at hMx hvk
      have hsum : ∑ c, s c * M (inr k) (inl (c + 1)) * (w (inl c) - (if D0 c then 0 else w (inl c))) <
          ∑ c : Fin m, (0 : ℝ) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const_zero]; linarith
      obtain ⟨c, _, hc⟩ := Finset.exists_lt_of_sum_lt hsum
      by_cases hD : D0 c
      · rw [if_pos hD, sub_zero] at hc
        obtain ⟨i, hir, rfl⟩ := hD
        have hs := hneg' i (by omega)
        refine ⟨k, pos (i + 1), hchain (i + 1) (by omega), hne0 (i + 1) (by omega) (by omega), ?_⟩
        have e : pos i + 1 = pos (i + 1) := by simp only [pos]; push_cast; ring
        rw [hs, e] at hc
        by_contra hR; push_neg at hR
        nlinarith [hz.w_nn (inl (pos i))]
      · rw [if_neg hD, sub_self, mul_zero] at hc; exact absurd hc (lt_irrefl 0)

end Stone
