/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Theorem 4.7 (no adjacent pair of positive arcs when k₊ = 2) and
Theorem 4.1 (Cao's support restriction).
-/
import Stone7.Toolkit

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

/-- Solutions of `LCP(q^{(j)}(t), M)` exist for arbitrarily large `t`. -/
theorem exists_sol_big (F : IsFrame M s) {j : Fin m} (hj : s j = 1) (T0 : ℝ) :
    ∃ t z, T0 < t ∧ tbig M < t ∧ Sol M (qv j t) z := by
  set t := |T0| + 2 * tbig M + 1
  have hT : T0 < t := by have := le_abs_self T0; have := tbig_nn M; simp only [t]; linarith
  have hb : tbig M < t := by have := abs_nonneg T0; have := tbig_nn M; simp only [t]; linarith
  obtain ⟨z, hz⟩ := exists_sol F hj (t := t) (fun k => by
    have h1 : |M (inr k) (inl (j + 1))| ≤ tbig M := by
      calc |M (inr k) (inl (j + 1))| ≤ ∑ b, |M (inr k) (inl b)| :=
            Finset.single_le_sum (f := fun b => |M (inr k) (inl b)|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ _)
        _ ≤ tbig M := row_le_tbig M k
    have := neg_abs_le (M (inr k) (inl (j + 1)))
    have := abs_nonneg T0
    simp only [t]; linarith)
  exact ⟨t, z, hT, hb, hz⟩

/-- Theorem 4.7: no frame has exactly two positive arcs, and they adjacent. -/
theorem no_adjacent (F : IsFrame M s) (a : Fin m) (ha : s a = 1) (hb : s (a + 1) = 1)
    (honly : ∀ l, s l = 1 → l = a ∨ l = a + 1) : False := by
  obtain ⟨t, z, ht0, ht, hz⟩ := exists_sol_big F hb 0
  have hw := tk1_wj F ht0 hz
  obtain ⟨i, hi, hsi, hwi⟩ := tk2 F hb ht hz
  rcases honly i hsi with h | h
  · subst h; linarith
  · exact hi h

/-- Frames have size at least 4 (Theorem 4.7, consequence). -/
theorem IsFrame.four_le (F : IsFrame M s) : 4 ≤ m := by
  have hm := F.two_le
  obtain ⟨j, hj⟩ := F.exists_pos
  obtain ⟨l, hlj, hl⟩ := F.exists_other_pos hj
  by_contra h
  have hprod := F.prod_s
  rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl
  · -- both arcs positive and adjacent
    have hlj' : l = j + 1 := by revert hlj; fin_cases l <;> fin_cases j <;> simp
    subst hlj'
    exact no_adjacent F j hj hl (fun x _ => by fin_cases x <;> fin_cases j <;> simp)
  · -- the third arc is negative, the two positive ones adjacent
    have hx : ∀ x, x ≠ j → x ≠ l → s x = -1 := by
      intro x hxj hxl
      rcases F.spm x with h1 | h1
      · exfalso
        have huniv : (Finset.univ : Finset (Fin 3)) = {j, l, x} := by
          revert hlj hxj hxl; fin_cases j <;> fin_cases l <;> fin_cases x <;> simp <;> decide
        rw [huniv, Finset.prod_insert (by simp [Ne.symm hlj, Ne.symm hxj]),
          Finset.prod_insert (by simp [Ne.symm hxl]), Finset.prod_singleton, hj, hl, h1] at hprod
        norm_num at hprod
      · exact h1
    have honly : ∀ y, s y = 1 → y = j ∨ y = l := by
      intro y hy
      by_contra hc; push_neg at hc
      rw [hx y hc.1 hc.2] at hy; norm_num at hy
    rcases (by revert hlj; fin_cases l <;> fin_cases j <;> simp : l = j + 1 ∨ j = l + 1) with h | h
    · subst h; exact no_adjacent F j hj hl honly
    · subst h; exact no_adjacent F l hl hj (fun y hy => (honly y hy).symm)

/-! ### The support restriction (Theorem 4.1) -/

/-- The embedding of the arc `{i, …, i+L-1}` together with `k`. -/
def arcEmb (i : Fin m) (L : ℕ) (hL : L < m) (k : κ) : Fin (L + 1) ↪ (Fin m ⊕ κ) :=
  ⟨fun e => if e.val < L then inl (i + (e.val : Fin m)) else inr k, by
    intro a b h
    simp only at h
    split_ifs at h with ha hb hb
    · have h2 := inl.inj h
      have h3 : ((a.val : ℕ) : Fin m) = (b.val : ℕ) := by linear_combination h2
      have h4 := congrArg Fin.val h3
      rw [Fin.val_cast_of_lt (by omega), Fin.val_cast_of_lt (by omega)] at h4
      exact Fin.ext h4
    all_goals first
      | exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      | (exfalso; simp at h)⟩

theorem arcEmb_apply (i : Fin m) (L : ℕ) (hL : L < m) (k : κ) (e : Fin (L + 1)) :
    arcEmb i L hL k e = if e.val < L then inl (i + (e.val : Fin m)) else inr k := rfl

theorem cast_add_one_eq {L a : ℕ} (hL : L < m) (ha : a < L) (b : ℕ) (hb : b < L)
    (i : Fin m) : i + (b : Fin m) = i + (a : Fin m) + 1 ↔ b = a + 1 := by
  constructor
  · intro h
    have h3 : ((b : ℕ) : Fin m) = ((a + 1 : ℕ) : Fin m) := by push_cast; linear_combination h
    have h4 := congrArg Fin.val h3
    rwa [Fin.val_cast_of_lt (by omega), Fin.val_cast_of_lt (by omega)] at h4
  · rintro rfl; push_cast; ring

/-- Theorem 4.1 (Cao's support restriction), arc form: for `2 ≤ L ≤ m - 2`,
`c_{i+L-1,k} r_{k,i} = 0`. -/
theorem jacobi (F : IsFrame M s) (i : Fin m) (L : ℕ) (hL2 : 2 ≤ L) (hLm : L + 2 ≤ m) (k : κ) :
    M (inl (i + ((L - 1 : ℕ) : Fin m))) (inr k) * M (inr k) (inl i) = 0 := by
  classical
  have hLlt : L < m := by omega
  set f := arcEmb (κ := κ) i L hLlt k
  set G := Finset.univ.map f
  -- the two inequalities
  have h1 : 0 ≤ minor M G := F1_self F.f1 G (by simp [G]; omega)
  set J := (alp m κ \ G) ∪ {inr k}
  have hsd : alp m κ ∆ J = G := by
    ext x
    rcases x with y | k'
    · simp only [Finset.mem_symmDiff, J, Finset.mem_union, Finset.mem_sdiff, inl_mem_alp,
        true_and, Finset.mem_singleton, reduceCtorEq, or_false]
      tauto
    · simp only [Finset.mem_symmDiff, J, Finset.mem_union, Finset.mem_sdiff, inr_not_mem_alp,
        false_and, Finset.mem_singleton, inr.injEq, false_or, true_and, and_true]
      simp only [G, Finset.mem_map, Finset.mem_univ, true_and, f, arcEmb_apply]
      constructor
      · rintro ⟨rfl, -⟩; exact ⟨Fin.last L, by simp⟩
      · rintro ⟨e, he⟩
        refine ⟨?_, not_false⟩
        by_cases he' : e.val < L
        · rw [if_pos he'] at he; simp at he
        · rw [if_neg he'] at he; exact (inr.inj he).symm
  have hJcard : J.card < m := by
    have hsub : ({inl i, inl (i + 1)} : Finset (Fin m ⊕ κ)) ⊆ G ∩ alp m κ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter]
      rcases hx with rfl | rfl
      · refine ⟨Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩, inl_mem_alp _⟩
        rw [arcEmb_apply, if_pos (by simp; omega)]; simp
      · refine ⟨Finset.mem_map.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩, inl_mem_alp _⟩
        rw [arcEmb_apply, if_pos (by simp; omega)]; simp
    have h2 : 2 ≤ (G ∩ alp m κ).card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair (by simp [fin_add_one_ne F.two_le i |>.symm])] at this
    have h3 : (alp m κ \ G).card = m - (G ∩ alp m κ).card := by
      rw [Finset.card_sdiff]; simp [alp]
    have h4 : J.card ≤ (alp m κ \ G).card + 1 := by
      have := Finset.card_union_le (alp m κ \ G) {inr k}
      rw [Finset.card_singleton] at this; exact this
    have : (G ∩ alp m κ).card ≤ m := by
      calc (G ∩ alp m κ).card ≤ (alp m κ).card := Finset.card_le_card Finset.inter_subset_right
        _ = m := by simp [alp]
    omega
  have h2 : 0 ≤ minor (Mal M s) J := F.f1 _ _ F.pivot_alp J hJcard
  rw [F.minor_mal, hsd] at h2
  have h0 : minor M G = 0 := by linarith
  -- the single Leibniz term
  by_contra hne
  have hC : M (inl (i + ((L - 1 : ℕ) : Fin m))) (inr k) ≠ 0 := left_ne_zero_of_mul hne
  have hR : M (inr k) (inl i) ≠ 0 := right_ne_zero_of_mul hne
  refine absurd h0 ?_
  rw [minor_image_fin]
  set Y := M.submatrix f f
  have hY : ∀ a b : Fin (L + 1), Y a b =
      if a.val < L then (if b.val < L then (if b.val = a.val + 1 then s (i + (a.val : Fin m)) else 0)
        else M (inl (i + (a.val : Fin m))) (inr k))
      else (if b.val < L then M (inr k) (inl (i + (b.val : Fin m))) else M (inr k) (inr k)) := by
    intro a b
    simp only [Y, Matrix.submatrix_apply, f, arcEmb_apply]
    by_cases ha : a.val < L <;> by_cases hb : b.val < L <;> simp only [ha, hb, if_true, if_false]
    rw [F.hB]
    by_cases h : b.val = a.val + 1
    · rw [if_pos ((cast_add_one_eq hLlt ha b.val hb i).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((cast_add_one_eq hLlt ha b.val hb i).mp h')), if_neg h]
  let R := finRotate (L + 1)
  have hRval : ∀ a : Fin (L + 1), (R a).val = if a.val = L then 0 else a.val + 1 := by
    intro a; rw [coe_finRotate]; simp [Fin.ext_iff]
  rw [det_eq_single Y R.symm]
  · apply sign_smul_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro x _
    set a := R.symm x
    have hx : R a = x := R.apply_symm_apply x
    have hv := hRval a
    rw [hx] at hv
    rw [hY]
    by_cases ha : a.val = L
    · rw [if_pos ha] at hv
      have hx0 : x.val = 0 := hv
      rw [if_neg (by omega), if_pos (by omega)]
      rw [show ((x.val : ℕ) : Fin m) = 0 by rw [hx0]; simp, add_zero]; exact hR
    · rw [if_neg ha] at hv
      have hal : a.val < L := by have := a.isLt; omega
      rw [if_pos hal]
      by_cases hxL : x.val < L
      · rw [if_pos hxL, if_pos (by omega)]; exact F.s_ne _
      · rw [if_neg hxL]
        have : a.val = L - 1 := by have := x.isLt; omega
        rw [this]; exact hC
  · intro σ hσ
    have key : ∀ x, Y (σ x) x ≠ 0 := hσ
    obtain ⟨z0, hz0⟩ : ∃ z0 : Fin (L + 1), z0.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    -- σ 0 = last
    have h0' : (σ z0).val = L := by
      by_contra hne
      have := key z0
      rw [hY] at this
      have hlt : (σ z0).val < L := by have := (σ z0).isLt; omega
      rw [if_pos hlt, if_pos (by omega), if_neg (by omega)] at this
      exact this rfl
    have hmid : ∀ x : Fin (L + 1), 1 ≤ x.val → x.val < L → (σ x).val + 1 = x.val := by
      intro x hx1 hxL
      have := key x
      rw [hY] at this
      by_cases hs : (σ x).val < L
      · rw [if_pos hs, if_pos hxL] at this
        split_ifs at this with h
        · omega
        · exact absurd rfl this
      · exfalso
        have : σ x = σ z0 := Fin.ext (by have := (σ x).isLt; omega)
        have := σ.injective this
        rw [Fin.ext_iff] at this; omega
    have hlast : (σ (Fin.last L)).val = L - 1 := by
      have hne0 : (σ (Fin.last L)).val ≠ L := by
        intro h
        have : σ (Fin.last L) = σ z0 := Fin.ext (by rw [h, h0'])
        have := σ.injective this
        rw [Fin.ext_iff, Fin.val_last] at this; omega
      by_contra hne
      have hlt : (σ (Fin.last L)).val + 1 < L := by have := (σ (Fin.last L)).isLt; omega
      have := hmid ⟨(σ (Fin.last L)).val + 1, by omega⟩ (by simp) hlt
      have h5 : σ ⟨(σ (Fin.last L)).val + 1, by omega⟩ = σ (Fin.last L) := Fin.ext (by
        simp only at this; omega)
      have := σ.injective h5
      rw [Fin.ext_iff] at this; simp at this; omega
    ext1 x
    rw [Equiv.eq_symm_apply]
    apply Fin.ext
    rw [hRval]
    by_cases hx0 : x.val = 0
    · rw [if_pos (by rw [show x = z0 from Fin.ext (by omega)]; exact h0'), hx0]
    · by_cases hxL : x.val < L
      · have := hmid x (by omega) hxL
        rw [if_neg (by omega)]; omega
      · have hxl : x = Fin.last L := Fin.ext (by have := x.isLt; simp; omega)
        subst hxl
        rw [hlast, if_neg (by omega)]; simp; omega

end Stone
