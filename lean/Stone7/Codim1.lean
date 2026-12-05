/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Lemma 3.2 (parity of k₊), the window form of Theorem 4.1, and Theorem 4.10 (p ≥ 2):
no frame of size `m ≥ 4` has `p ≤ 1`.
-/
import Stone7.Cut

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

/-- The set `I₊` of positive arcs. -/
noncomputable def Ipos (s : Fin m → ℝ) : Finset (Fin m) := by
  classical exact Finset.univ.filter (fun i => s i = 1)

theorem mem_Ipos {i : Fin m} : i ∈ Ipos s ↔ s i = 1 := by
  classical simp [Ipos]

/-- Lemma 3.2: `k₊` is even. -/
theorem IsFrame.Ipos_even (F : IsFrame M s) : Even (Ipos s).card := by
  classical
  have h := F.prod_s
  have e : ∏ i, s i = ∏ i, (if s i = 1 then (1 : ℝ) else -1) := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rcases F.spm i with h | h <;> simp [h]
  rw [e, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const] at h
  set N := (Finset.univ.filter (fun i => ¬ s i = 1)).card
  have hsum : N + (Ipos s).card = m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i => s i = 1)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [N, Ipos]; omega
  have hP : ((-1 : ℝ)) ^ (Ipos s).card = 1 := by
    have e2 : ((-1 : ℝ)) ^ m = (-1) ^ N * (-1) ^ (Ipos s).card := by rw [← pow_add, hsum]
    rw [e2] at h
    have hN : ((-1 : ℝ)) ^ N ≠ 0 := by simp
    exact (mul_eq_left₀ hN).mp h.symm
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp hP

/-- Theorem 4.1 in window form: `c_{u,k} ≠ 0 ≠ r_{k,x}` forces `x ∈ {u, u+1, u+2}`. -/
theorem window (F : IsFrame M s) (hm : 4 ≤ m) {u x : Fin m} {k : κ}
    (hC : M (inl u) (inr k) ≠ 0) (hR : M (inr k) (inl x) ≠ 0) :
    x = u ∨ x = u + 1 ∨ x = u + 1 + 1 := by
  set d := (u - x).val with hd
  have hdm : d < m := (u - x).isLt
  have hux : u = x + (d : Fin m) := by rw [hd, Fin.cast_val_eq_self]; ring
  by_cases h1 : 1 ≤ d ∧ d + 3 ≤ m
  · exfalso
    have := jacobi F x (d + 1) (by omega) (by omega) k
    rw [show d + 1 - 1 = d by omega, ← hux] at this
    exact mul_ne_zero hC hR this
  · rcases (by omega : d = 0 ∨ d = m - 1 ∨ d = m - 2) with h | h | h
    · left; rw [hux, h]; simp
    · right; left; rw [hux, h]; linear_combination -(natCast_pred_add_one (m := m))
    · right; right
      have e : ((m - 2 : ℕ) : Fin m) + 1 + 1 = 0 := by
        have h2 : (((m - 2 : ℕ) + 1 + 1 : ℕ) : Fin m) = 0 := by
          rw [show m - 2 + 1 + 1 = m by omega]; exact Fin.natCast_self m
        push_cast at h2; exact h2
      rw [hux, h]; linear_combination -e

/-- Theorem 4.10, `p = 0`. -/
theorem no_frame_p0 (F : IsFrame M s) (hκ : IsEmpty κ) : False := by
  obtain ⟨j, hj⟩ := F.exists_pos
  obtain ⟨t, z, ht0, ht, hz⟩ := exists_sol_big F hj 0
  obtain ⟨k, _⟩ := tk1_K F hj hz
  exact hκ.false k

/-- Two positive arcs exactly: get them, non-adjacent. -/
theorem IsFrame.two_pos (F : IsFrame M s) (h2 : (Ipos s).card = 2) :
    ∃ a b, s a = 1 ∧ s b = 1 ∧ a ≠ b ∧ (∀ l, s l = 1 → l = a ∨ l = b) ∧ a + 1 ≠ b ∧ b + 1 ≠ a := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp h2
  have ha : s a = 1 := mem_Ipos.mp (by rw [he]; simp)
  have hb : s b = 1 := mem_Ipos.mp (by rw [he]; simp)
  have honly : ∀ l, s l = 1 → l = a ∨ l = b := by
    intro l hl; have := mem_Ipos.mpr hl; rw [he] at this; simpa using this
  refine ⟨a, b, ha, hb, hab, honly, ?_, ?_⟩
  · intro h; subst h; exact no_adjacent F a ha hb honly
  · intro h; subst h
    exact no_adjacent F b hb ha (fun l hl => (honly l hl).symm)

/-- Theorem 4.10, `p = 1`. -/
theorem no_frame_p1 (F : IsFrame M s) (k : κ) (hκ : ∀ k', k' = k) : False := by
  classical
  have hm := F.four_le
  obtain ⟨j, hj⟩ := F.exists_pos
  obtain ⟨t, z, ht0, ht, hz⟩ := exists_sol_big F hj 0
  -- some entry of `c_k` is nonzero
  obtain ⟨u0, hu0⟩ : ∃ u, M (inl u) (inr k) ≠ 0 := by
    obtain ⟨k', hk'⟩ := tk4 F hj ht0 hz
    rw [hκ k'] at hk'
    rcases hk' with h | ⟨u, _, h⟩
    · exact ⟨j, h.ne'⟩
    · exact ⟨u, h.ne⟩
  -- the support of `r_k` lies in a 3-window
  let S := Finset.univ.filter (fun x => M (inr k) (inl x) ≠ 0)
  have hS : S ⊆ {u0, u0 + 1, u0 + 1 + 1} := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases window F hm hu0 hx with h | h | h <;> simp [h]
  have hS3 : S.card ≤ 3 := (Finset.card_le_card hS).trans (Finset.card_le_three)
  -- chain-peeling: an injection `I₊ → S`
  have hpeel : ∀ j' ∈ Ipos s, ∃ u, inChain s j' u ∧ M (inr k) (inl u) < 0 := by
    intro j' hj'
    obtain ⟨t', z', ht0', _, hz'⟩ := exists_sol_big F (mem_Ipos.mp hj') 0
    obtain ⟨k', u, _, hu, hR⟩ := tk3 F (mem_Ipos.mp hj') ht0' hz'
    rw [hκ k'] at hR; exact ⟨u, hu, hR⟩
  choose! f hf using hpeel
  have hinj : Set.InjOn f (Ipos s) := by
    intro j1 h1 j2 h2 heq
    exact chain_unique (mem_Ipos.mp h1) (mem_Ipos.mp h2) (hf j1 h1).1 (heq ▸ (hf j2 h2).1)
  have hmaps : Set.MapsTo f (Ipos s) S := by
    intro j' hj'; simp only [Finset.coe_filter, S, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact (hf j' hj').2.ne
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  have heven := F.Ipos_even
  have h2 : 2 ≤ (Ipos s).card := by
    obtain ⟨l, hl, hsl⟩ := F.exists_other_pos hj
    have : ({j, l} : Finset (Fin m)) ⊆ Ipos s := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact mem_Ipos.mpr hj
      · exact mem_Ipos.mpr hsl
    have := Finset.card_le_card this
    rwa [Finset.card_pair (Ne.symm hl)] at this
  have hk2 : (Ipos s).card = 2 := by
    rcases heven with ⟨c, hc⟩; omega
  obtain ⟨a, b, ha, hb, hab, honly, hab1, hba1⟩ := F.two_pos hk2
  obtain ⟨⟨k1, u1, hu1, hu1', hR1⟩, ⟨k2, u2, hu2, hu2', hR2⟩⟩ := cut F ha hb hab honly hab1
  obtain ⟨⟨k3, u3, hu3, hu3', hR3⟩, ⟨k4, u4, hu4, hu4', hR4⟩⟩ :=
    cut F hb ha (Ne.symm hab) (fun l hl => (honly l hl).symm) hba1
  rw [hκ k1] at hR1; rw [hκ k2] at hR2; rw [hκ k3] at hR3; rw [hκ k4] at hR4
  have hsub : ({u1, u2, u3, u4} : Finset (Fin m)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl
    · exact hR1.ne
    · exact hR2.ne'
    · exact hR3.ne
    · exact hR4.ne'
  have hne : ∀ x y, inChain s b x → inChain s a y → x ≠ y := by
    intro x y hx hy hxy; subst hxy; exact hab (chain_unique ha hb hy hx)
  have h12 : u1 ≠ u2 := by intro h; subst h; linarith
  have h34 : u3 ≠ u4 := by intro h; subst h; linarith
  have h4 : ({u1, u2, u3, u4} : Finset (Fin m)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ hu2 hu3, hne _ _ hu2 hu4⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, hne _ _ hu1 hu3, hne _ _ hu1 hu4⟩
  have := Finset.card_le_card hsub
  omega

end Stone
