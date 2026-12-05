/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Soundness of LCP propagation (Lemma 7.4) for Cao's test vectors `q^{(j)}`: in every frame,
for every positive arc `j`, some branch satisfies (P1)–(P5).
-/
import Stone7.ChainSound

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

/-! ### Two elementary facts about linear equations with nonnegative unknowns -/

theorem no_one_sign {V : Type} [Fintype V] (c x : V → ℝ) (cst : ℝ) (h : ∑ v, c v * x v + cst = 0)
    (hx : ∀ v, 0 ≤ x v) (hc : ∀ v, 0 < x v → 0 ≤ c v) (hcst : 0 ≤ cst)
    (hpos : (∃ v, 0 < x v ∧ 0 < c v) ∨ 0 < cst) : False := by
  have hnn : ∀ v, 0 ≤ c v * x v := by
    intro v
    rcases (hx v).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
    · exact mul_nonneg (hc v h0) h0.le
  have hs := Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) => hnn v)
  rcases hpos with ⟨v, hxv, hcv⟩ | hc0
  · have : c v * x v ≤ ∑ v, c v * x v :=
      Finset.single_le_sum (fun v _ => hnn v) (Finset.mem_univ v)
    have := mul_pos hcv hxv
    linarith
  · linarith

theorem bound_one {V : Type} [Fintype V] [DecidableEq V] (c x : V → ℝ) (cst : ℝ)
    (h : ∑ v, c v * x v + cst = 0) (hx : ∀ v, 0 ≤ x v) (v : V) (hv : 0 < c v) {B : ℝ} (hB : 0 ≤ B)
    (hopp : ∀ v', c v' < 0 → x v' ≤ B) : x v ≤ (∑ v', |c v'| * B + |cst|) / c v := by
  rw [le_div_iff₀ hv]
  have hlow : ∀ v', -(|c v'| * B) ≤ c v' * x v' := by
    intro v'
    rcases le_or_gt 0 (c v') with h0 | h0
    · have := mul_nonneg h0 (hx v'); have := mul_nonneg (abs_nonneg (c v')) hB; linarith
    · rw [abs_of_neg h0]
      have := hopp v' h0
      nlinarith
  have hsplit := Finset.add_sum_erase Finset.univ (fun v' => c v' * x v') (Finset.mem_univ v)
  have hrest : -(∑ v' ∈ Finset.univ.erase v, |c v'| * B) ≤ ∑ v' ∈ Finset.univ.erase v, c v' * x v' := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum (fun v' _ => hlow v')
  have hsub : ∑ v' ∈ Finset.univ.erase v, |c v'| * B ≤ ∑ v', |c v'| * B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun v' _ _ => mul_nonneg (abs_nonneg _) hB)
  have := neg_abs_le cst
  linarith

/-- The boundedness barrier (the argument of Lemma 4.6(5)), for any `E₀` matrix in frame
coordinates. -/
theorem barrier {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ] {X : Mat (Fin m ⊕ κ)} (hE : E0 X)
    {q u : Vec (Fin m ⊕ κ)} (hz : Sol X q u) (hK : ∃ k, 0 < u (inr k)) {T L : ℝ}
    (hq : ∀ k, T ≤ q (inr k))
    (hL : ∀ k, 0 < u (inr k) → -L ≤ ∑ i, X (inr k) (inl i) * u (inl i)) (hLt : L < T) : False := by
  obtain ⟨k0, hk0⟩ := hK
  let z'' : Vec (Fin m ⊕ κ) := Sum.elim (fun _ => 0) (fun k => u (inr k))
  obtain ⟨x, hx, hMx⟩ := hE z''
    (by rintro (i | k)
        · exact le_refl 0
        · exact hz.z_nn _)
    (by intro h; have := congrFun h (inr k0); simp [z''] at this; linarith)
  rcases x with i | k
  · simp [z''] at hx
  · have hk : 0 < u (inr k) := hx
    have hw := hz.w_zero hk
    rw [w_inr] at hw
    rw [IsFrame.mulVec_inr] at hMx
    simp [z''] at hMx
    linarith [hL k hk, hq k]

/-! ### Branches of a solution -/

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ} {p : ℕ}

noncomputable def tauOf (z w : Vec (Fin m ⊕ κ)) (i : Fin m) : Tau :=
  if 0 < z (inl i) then .z else if 0 < w (inl i) then .w else .o

noncomputable def sgOf (e : Fin p ≃ κ) (z : Vec (Fin m ⊕ κ)) (k : Fin p) : Bool := decide (0 < z (inr (e k)))

def valOf (e : Fin p ≃ κ) (z w : Vec (Fin m ⊕ κ)) : LV m p → ℝ
  | .inl (.inl i) => z (inl i)
  | .inl (.inr i) => w (inl i)
  | .inr k => z (inr (e k))

def coefR (M : Mat (Fin m ⊕ κ)) (s : Fin m → ℝ) (e : Fin p ≃ κ) (i : Fin m) : LV m p → ℝ
  | .inl (.inl l) => if l = i + 1 then -s i else 0
  | .inl (.inr l) => if l = i then 1 else 0
  | .inr k => -M (inl i) (inr (e k))

theorem valOf_nn {e : Fin p ≃ κ} {q z : Vec (Fin m ⊕ κ)} (hz : Sol M q z) (v : LV m p) :
    0 ≤ valOf e z (M *ᵥ z + q) v := by
  rcases v with (i | i) | k
  · exact hz.z_nn _
  · exact hz.w_nn _
  · exact hz.z_nn _

theorem live_iff {e : Fin p ≃ κ} {q z : Vec (Fin m ⊕ κ)} (hz : Sol M q z) (v : LV m p) :
    live (tauOf z (M *ᵥ z + q)) (sgOf e z) v = true ↔ 0 < valOf e z (M *ᵥ z + q) v := by
  rcases v with (i | i) | k
  · simp only [live, tauOf, valOf]
    split_ifs with h1 h2 <;> simp [h1]
  · simp only [live, tauOf, valOf]
    split_ifs with h1 h2
    · simp only [beq_iff_eq, reduceCtorEq, false_iff, not_lt]
      exact le_of_eq (hz.w_zero h1)
    · simp only [beq_self_eq_true, true_iff]; exact h2
    · simp only [beq_iff_eq, reduceCtorEq, false_iff]; exact h2
  · simp [live, sgOf, valOf]

theorem dead_zero {e : Fin p ≃ κ} {q z : Vec (Fin m ⊕ κ)} (hz : Sol M q z) (v : LV m p)
    (h : live (tauOf z (M *ᵥ z + q)) (sgOf e z) v = false) : valOf e z (M *ᵥ z + q) v = 0 := by
  have h1 : ¬ 0 < valOf e z (M *ᵥ z + q) v := by rw [← live_iff hz]; simp [h]
  exact le_antisymm (not_lt.mp h1) (valOf_nn hz v)

theorem sign_coefR {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1) (hs : ∀ i, s i = (sv i : ℝ))
    (e : Fin p ≃ κ) (i : Fin m) (v : LV m p) :
    SignType.sign (coefR M s e i v) = coef sv (fun k => rtOf M (e k)) i v := by
  rcases v with (l | l) | k
  · simp only [coefR, coef]
    split_ifs
    · rw [Left.sign_neg, sign_s hsv hs]
    · simp
  · simp only [coefR, coef]; split_ifs <;> simp
  · simp [coefR, coef, rtOf, Left.sign_neg]

theorem sum_LV (f : LV m p → ℝ) :
    ∑ v, f v = ∑ i, f (.inl (.inl i)) + ∑ i, f (.inl (.inr i)) + ∑ k, f (.inr k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

/-- The equation `E_i` in branch form. -/
theorem eqn (F : IsFrame M s) (e : Fin p ≃ κ) {q z : Vec (Fin m ⊕ κ)} (i : Fin m) :
    ∑ v, coefR M s e i v * valOf e z (M *ᵥ z + q) v + -q (inl i) = 0 := by
  rw [sum_LV]
  simp only [coefR, valOf, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul,
    neg_mul]
  rw [w_inl F]
  have : ∑ k : Fin p, M (inl i) (inr (e k)) * z (inr (e k)) = ∑ k, M (inl i) (inr k) * z (inr k) :=
    Equiv.sum_comp e (fun k => M (inl i) (inr k) * z (inr k))
  rw [Finset.sum_neg_distrib, this]
  ring

theorem abs_qv (j i : Fin m) (t : ℝ) : |-(qv (κ := κ) j t (inl i))| = 1 := by
  rw [qv_inl]; split_ifs <;> norm_num

theorem sign_qc (j i : Fin m) (t : ℝ) : SignType.sign (-(qv (κ := κ) j t (inl i))) = qc j i := by
  rw [qv_inl, qc]; split_ifs <;> simp

theorem coef_ne_zero_iff {x : ℝ} : SignType.sign x ≠ 0 ↔ x ≠ 0 := by
  rw [Ne, sign_eq_zero_iff]

section bound

variable (F : IsFrame M s) {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1) (hs : ∀ i, s i = (sv i : ℝ))
  (e : Fin p ≃ κ) (j : Fin m)
include F hsv hs

/-- Every variable in the closure `𝔅` is bounded, independently of `t`. -/
theorem clos_bound (τ : Fin m → Tau) (sg : Fin p → Bool) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℝ) (z : Vec (Fin m ⊕ κ)), Sol M (qv j t) z →
      tauOf z (M *ᵥ z + qv j t) = τ → sgOf e z = sg →
      ∀ v ∈ bclos sv (fun k => rtOf M (e k)) τ sg n, valOf e z (M *ᵥ z + qv j t) v ≤ B := by
  induction n with
  | zero =>
    refine ⟨0, le_refl 0, fun t z hz hτ hsg v hv => ?_⟩
    simp only [bclos, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [← hτ, ← hsg] at hv
    rw [dead_zero hz v hv]
  | succ n ih =>
    obtain ⟨B, hB0, hB⟩ := ih
    let b : Fin m → LV m p → ℝ := fun i v => (∑ v', |coefR M s e i v'| * B + 1) / |coefR M s e i v|
    have hb0 : ∀ i v, 0 ≤ b i v := fun i v => div_nonneg (by
      have := Finset.sum_nonneg (fun v' (_ : v' ∈ Finset.univ) => mul_nonneg (abs_nonneg (coefR M s e i v')) hB0)
      linarith) (abs_nonneg _)
    refine ⟨B + ∑ i, ∑ v, b i v, by
      have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) => hb0 i v))
      linarith, fun t z hz hτ hsg v hv => ?_⟩
    have hBb : ∀ i v, b i v ≤ ∑ i, ∑ v, b i v := fun i v =>
      (Finset.single_le_sum (f := fun v => b i v) (fun v _ => hb0 i v) (Finset.mem_univ v)).trans
        (Finset.single_le_sum (f := fun i => ∑ v, b i v)
          (fun i _ => Finset.sum_nonneg (fun v _ => hb0 i v)) (Finset.mem_univ i))
    have hsum0 : 0 ≤ ∑ i, ∑ v, b i v :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ => hb0 i v))
    simp only [bclos, bstep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with hv | ⟨i, hlive, hc, hopp⟩
    · have := hB t z hz hτ hsg v hv; linarith
    set w := M *ᵥ z + qv j t
    have hE := eqn F e (q := qv j t) (z := z) i
    have hsgn := sign_coefR (M := M) hsv hs e i
    rw [← hsgn, coef_ne_zero_iff] at hc
    have hdead : ∀ v', live τ sg v' = false → valOf e z w v' = 0 := by
      intro v' h'; rw [← hτ, ← hsg] at h'; exact dead_zero hz v' h'
    suffices hx : valOf e z w v ≤ b i v by linarith [hBb i v]
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · -- negative coefficient: negate the equation
      have hE' : ∑ v', (-coefR M s e i v') * valOf e z w v' + qv (κ := κ) j t (inl i) = 0 := by
        simp only [neg_mul, Finset.sum_neg_distrib]; linarith
      have := bound_one (fun v' => -coefR M s e i v') (valOf e z w) _ hE' (valOf_nn hz) v
        (neg_pos.mpr hneg) hB0 (by
          intro v' hv'
          by_cases hl : live τ sg v' = true
          · apply hB t z hz hτ hsg
            apply hopp v' hl
            rw [← hsgn, ← hsgn, sign_neg hneg, sign_pos (by linarith)]; rfl
          · rw [hdead v' (by simpa using hl)]; exact hB0)
      simp only [abs_neg] at this
      have hq1 : |qv (κ := κ) j t (inl i)| = 1 := by rw [← abs_neg]; exact abs_qv j i t
      rw [hq1, ← abs_of_neg hneg] at this
      exact this
    · have := bound_one (coefR M s e i) (valOf e z w) _ hE (valOf_nn hz) v hpos hB0 (by
          intro v' hv'
          by_cases hl : live τ sg v' = true
          · apply hB t z hz hτ hsg
            apply hopp v' hl
            rw [← hsgn, ← hsgn, sign_pos hpos, sign_neg hv']
          · rw [hdead v' (by simpa using hl)]; exact hB0)
      rw [abs_qv, ← abs_of_pos hpos] at this
      exact this

theorem qhat_ge (j : Fin m) (t : ℝ) (k : κ) :
    t - tbig M ≤ (mix (alp m κ) (qv j t) 0 - Mal M s *ᵥ mix (alp m κ) 0 (qv j t)) (inr k) := by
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

/-- Lemma 7.4 for `q^{(j)}`: some branch satisfies (P1)–(P5). -/
theorem not_L4Dead (hj : sv j = 1) : ¬ L4Dead sv (fun k => rtOf M (e k)) j := by
  intro hdead
  have hs1 : ∀ x, s x = 1 ↔ sv x = 1 := fun x => by rw [hs, cast_sign_eq_one]
  have hj' : s j = 1 := (hs1 j).mpr hj
  choose B hB0 hB using fun (β : (Fin m → Tau) × (Fin p → Bool)) =>
    clos_bound F hsv hs e j β.1 β.2 (2 * m + p)
  set Bt := ∑ β, B β
  have hBt : ∀ β, B β ≤ Bt := fun β =>
    Finset.single_le_sum (f := B) (fun β _ => hB0 β) (Finset.mem_univ β)
  have hBt0 : 0 ≤ Bt := Finset.sum_nonneg (fun β _ => hB0 β)
  obtain ⟨t, z, hT, htb, hz⟩ := exists_sol_big F hj' (tbig M * Bt + tbig M + 1)
  have ht0 : 0 < t := lt_of_le_of_lt (tbig_nn M) htb
  set w := M *ᵥ z + qv j t with hw
  set τ := tauOf z w
  set sg := sgOf e z
  have hβ := hB (τ, sg) t z hz rfl rfl
  have hL0 : tbig M * Bt < t := by have := tbig_nn M; linarith
  apply hdead τ (mem_allFuns _ _ _ (fun i => by cases τ i <;> simp)) sg
    (mem_allFuns _ _ _ (fun i => by cases sg i <;> simp))
  obtain ⟨k0, hk0⟩ := tk1_K F hj' hz
  have hsgk : ∀ k, sg k = true ↔ 0 < z (inr (e k)) := fun k => by simp [sg, sgOf]
  have hE := eqn F e (q := qv j t) (z := z)
  have hsgn := sign_coefR (M := M) hsv hs e
  have hlive := live_iff (e := e) hz
  refine ⟨⟨e.symm k0, by rw [hsgk, Equiv.apply_symm_apply]; exact hk0⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [τ, tauOf, if_pos (tk1_j F ht0 hz)]
  · obtain ⟨i, hij, hsi, hwi⟩ := tk2 F hj' htb hz
    refine ⟨i, hij, (hs1 i).mp hsi, ?_⟩
    simp only [τ, tauOf, hz.z_zero hwi, lt_irrefl, if_false]
    rw [if_pos hwi]
  · intro i ⟨hc, hq, hp⟩
    apply no_one_sign (coefR M s e i) (valOf e z w) _ (hE i) (valOf_nn hz)
    · intro v hv
      have := hc v ((hlive v).mpr hv)
      rw [← hsgn] at this
      by_contra h; push_neg at h; exact this (sign_neg h)
    · rw [← sign_qc (κ := κ) j i t] at hq
      by_contra h; push_neg at h; exact hq (sign_neg h)
    · rcases hp with ⟨v, hv, h1⟩ | h1
      · left; refine ⟨v, (hlive v).mp hv, ?_⟩
        rw [← hsgn] at h1; exact sign_eq_one_iff.mp h1
      · right; rw [← sign_qc (κ := κ) j i t] at h1; exact sign_eq_one_iff.mp h1
  · intro i ⟨hc, hq, hp⟩
    have hE' : ∑ v', (-coefR M s e i v') * valOf e z w v' + qv (κ := κ) j t (inl i) = 0 := by
      have := hE i; simp only [neg_mul, Finset.sum_neg_distrib]; linarith
    apply no_one_sign (fun v => -coefR M s e i v) (valOf e z w) _ hE' (valOf_nn hz)
    · intro v hv
      have := hc v ((hlive v).mpr hv)
      rw [← hsgn] at this
      by_contra h; push_neg at h; exact this (sign_pos (by linarith))
    · rw [← sign_qc (κ := κ) j i t] at hq
      by_contra h; push_neg at h; exact hq (sign_pos (by linarith))
    · rcases hp with ⟨v, hv, h1⟩ | h1
      · left; refine ⟨v, (hlive v).mp hv, ?_⟩
        rw [← hsgn] at h1; have := sign_eq_neg_one_iff.mp h1; linarith
      · right; rw [← sign_qc (κ := κ) j i t] at h1; have := sign_eq_neg_one_iff.mp h1; linarith
  · -- (P4)
    by_contra h6
    push_neg at h6
    apply barrier (E0_of_E0f F.e0f) hz ⟨k0, hk0⟩ (T := t) (fun k => le_of_eq (qv_inr j t k).symm)
      (L := tbig M * Bt) _ hL0
    intro k hk
    have hsk : sg (e.symm k) = true := by rw [hsgk, Equiv.apply_symm_apply]; exact hk
    have hterm : ∀ i, -(|M (inr k) (inl i)| * Bt) ≤ M (inr k) (inl i) * z (inl i) := by
      intro i
      rcases le_or_gt 0 (M (inr k) (inl i)) with h0 | h0
      · have := mul_nonneg h0 (hz.z_nn (inl i)); have := mul_nonneg (abs_nonneg (M (inr k) (inl i))) hBt0
        linarith
      · have hmem := h6 (e.symm k) i hsk (by simp only [rtOf, Equiv.apply_symm_apply]; exact sign_neg h0)
        have h1 : z (inl i) ≤ Bt := (hβ _ hmem).trans (hBt _)
        rw [abs_of_neg h0]; nlinarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
    have := mul_le_mul_of_nonneg_right (row_le_tbig M k) hBt0
    linarith
  · -- (P5)
    by_contra h7
    push_neg at h7
    have pA := F.pivot_alp
    set u := mix (alp m κ) z w
    set qh := mix (alp m κ) (qv j t) 0 - Mal M s *ᵥ mix (alp m κ) 0 (qv j t)
    have hv := pivoted F (qv j t) z
    have hsol : Sol (Mal M s) qh u := by
      refine ⟨mix_nn _ hz.1 hz.2.1, ?_, ?_⟩
      · rw [← hv]; exact mix_nn _ hz.2.1 hz.1
      · rw [← hv]; exact mix_compl _ hz.2.2
    apply barrier (E0_of_E0f (E0f_pivot pA F.e0f)) hsol
      ⟨k0, by simp only [u, mix_apply, inr_not_mem_alp, if_false]; exact hk0⟩
      (T := t - tbig M) (fun k => qhat_ge F hsv hs j t k) (L := tbig M * Bt) _ (by linarith)
    intro k hk
    have hk' : 0 < z (inr k) := by simpa [u] using hk
    have hsk : sg (e.symm k) = true := by rw [hsgk, Equiv.apply_symm_apply]; exact hk'
    have hterm : ∀ i, -(|M (inr k) (inl (i + 1))| * Bt) ≤ Mal M s (inr k) (inl i) * u (inl i) := by
      intro i
      simp only [Mal, u, mix_apply, inl_mem_alp, if_true]
      have habs : |s i * M (inr k) (inl (i + 1))| = |M (inr k) (inl (i + 1))| := by
        rw [abs_mul]; rcases F.spm i with h | h <;> rw [h] <;> norm_num
      rcases le_or_gt 0 (s i * M (inr k) (inl (i + 1))) with h0 | h0
      · have := mul_nonneg h0 (hz.w_nn (inl i))
        have := mul_nonneg (abs_nonneg (M (inr k) (inl (i + 1)))) hBt0
        linarith
      · have hmem := h7 (e.symm k) i hsk (by
          simp only [rtOf, Equiv.apply_symm_apply]
          rw [← sign_s hsv hs i, ← sign_mul]; exact sign_neg h0)
        have h1 : w (inl i) ≤ Bt := (hβ _ hmem).trans (hBt _)
        rw [← habs, abs_of_neg h0]; nlinarith
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hre : ∑ i, |M (inr k) (inl (i + 1))| = ∑ b, |M (inr k) (inl b)| :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun b => |M (inr k) (inl b)|)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hre] at hsum
    have := mul_le_mul_of_nonneg_right (row_le_tbig M k) hBt0
    linarith

end bound

end Stone
