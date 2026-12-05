/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Section 3: least negative minors and the cycle lemma (Lemma 3.5), via a shortest closed walk
(which has no chord).
-/
import Stone7.Transport

open scoped Matrix symmDiff

namespace Stone

/-- A determinant supported on a single permutation. -/
theorem det_eq_single {n : Type*} [Fintype n] [DecidableEq n] (Y : Matrix n n ℝ)
    (σ0 : Equiv.Perm n) (huniq : ∀ σ : Equiv.Perm n, (∀ i, Y (σ i) i ≠ 0) → σ = σ0) :
    Y.det = Equiv.Perm.sign σ0 • ∏ i, Y (σ0 i) i := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_single σ0
  · intro σ _ hne
    have : ¬ ∀ i, Y (σ i) i ≠ 0 := fun h => hne (huniq σ h)
    push_neg at this
    obtain ⟨i, hi⟩ := this
    exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · intro h; exact absurd (Finset.mem_univ σ0) h

theorem sign_smul_ne_zero {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) {x : ℝ}
    (hx : x ≠ 0) : Equiv.Perm.sign σ • x ≠ 0 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, hx]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Least negative minors -/

theorem exists_least_neg {A : Mat ι} (hn : ¬ P0 A) :
    ∃ (S : Finset ι) (X : Mat ι) (J : Finset ι), IsPivot A S X ∧ minor X J < 0 ∧ F1 X J.card := by
  classical
  have ex : ∃ k, ∃ (S : Finset ι) (X : Mat ι) (J : Finset ι), IsPivot A S X ∧ J.card = k ∧
      minor X J < 0 := by
    unfold P0 at hn; push_neg at hn
    obtain ⟨J, hJ⟩ := hn
    exact ⟨J.card, ∅, A, J, empty_pivot A, rfl, hJ⟩
  obtain ⟨S, X, J, p, hcard, hc⟩ := Nat.find_spec ex
  refine ⟨S, X, J, p, hc, ?_⟩
  intro T Y q U hU
  by_contra! neg
  have := Nat.find_min ex (hcard ▸ hU)
  exact this ⟨_, Y, U, pivot_comp p q, rfl, neg⟩

/-- In a least negative minor, every nonempty proper principal minor vanishes. -/
theorem proper_minors_zero {X : Mat ι} {J : Finset ι} (hJ : minor X J < 0) (hF : F1 X J.card)
    (γ : Finset ι) (hsub : γ ⊆ J) (hne : γ.Nonempty) (hneq : γ ≠ J) : minor X γ = 0 := by
  have hs : γ ⊂ J := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩
  have h1 : 0 ≤ minor X γ := F1_self hF γ (Finset.card_lt_card hs)
  rcases h1.lt_or_eq with h1 | h1
  · exfalso
    have q := ppt_spec X γ h1.ne'
    have eqn := pivot_minor q (J \ γ)
    have hx : γ ∆ (J \ γ) = J := by
      ext i; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      constructor
      · rintro (⟨h, _⟩ | ⟨⟨h, _⟩, _⟩)
        · exact hsub h
        · exact h
      · intro h; by_cases hg : i ∈ γ
        · exact Or.inl ⟨hg, fun h' => h'.2 hg⟩
        · exact Or.inr ⟨⟨h, hg⟩, hg⟩
    rw [hx] at eqn
    have hcard : (J \ γ).card < J.card := by
      rw [Finset.card_sdiff_of_subset hsub]
      have := hne.card_pos; have := Finset.card_le_card hsub; omega
    have h2 := hF _ _ q _ hcard
    have : minor (ppt X γ) (J \ γ) * minor X γ ≥ 0 := mul_nonneg h2 h1.le
    linarith
  · exact h1.symm

/-! ### Closed walks -/

/-- A closed walk of length `g` in the digraph of `X` on `J`. -/
def IsCW (X : Mat ι) (J : Finset ι) (g : ℕ) (w : ℕ → ι) : Prop :=
  0 < g ∧ (∀ i, w i ∈ J) ∧ (∀ i, w (i + g) = w i) ∧ ∀ i, X (w i) (w (i + 1)) ≠ 0

theorem walk_close {X : Mat ι} {J : Finset ι} (s : ℕ → ι) (hs : ∀ i, X (s i) (s (i + 1)) ≠ 0)
    (hJ : ∀ i, s i ∈ J) (v L : ℕ) (hL : 0 < L) (hx : X (s (v + L - 1)) (s v) ≠ 0) :
    IsCW X J L (fun i => s (v + i % L)) := by
  refine ⟨hL, fun i => hJ _, fun i => by simp [Nat.add_mod_right], fun i => ?_⟩
  have hr : i % L < L := Nat.mod_lt _ hL
  have key : (i + 1) % L = (i % L + 1) % L := by
    conv_lhs => rw [Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  by_cases h : i % L + 1 < L
  · have : (i + 1) % L = i % L + 1 := by
      rw [key, Nat.mod_eq_of_lt h]
    simp only [this]
    exact hs _
  · have h1 : i % L + 1 = L := by omega
    have : (i + 1) % L = 0 := by
      rw [key, h1, Nat.mod_self]
    simp only [this, Nat.add_zero]
    have : v + i % L = v + L - 1 := by omega
    rw [this]; exact hx

theorem IsCW.periodic {X : Mat ι} {J : Finset ι} {g : ℕ} {w : ℕ → ι} (h : IsCW X J g w)
    (i k : ℕ) : w (i + g * k) = w i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h.2.2.1, ih]

theorem IsCW.mod {X : Mat ι} {J : Finset ι} {g : ℕ} {w : ℕ → ι} (h : IsCW X J g w) (i : ℕ) :
    w (i % g) = w i := by
  conv_rhs => rw [← Nat.mod_add_div i g]
  rw [h.periodic]

theorem exists_cw {X : Mat ι} {J : Finset ι} (hJ : J.Nonempty)
    (hout : ∀ u ∈ J, ∃ v ∈ J, X u v ≠ 0) : ∃ g w, IsCW X J g w := by
  classical
  obtain ⟨v0, hv0⟩ := hJ
  let f : ι → ι := fun u => if h : u ∈ J then (hout u h).choose else u
  have hf : ∀ u ∈ J, f u ∈ J ∧ X u (f u) ≠ 0 := by
    intro u hu; simp only [f, hu, dif_pos]; exact (hout u hu).choose_spec
  let s : ℕ → ι := fun n => f^[n] v0
  have hsJ : ∀ n, s n ∈ J := by
    intro n; induction n with
    | zero => exact hv0
    | succ n ih => simp only [s, Function.iterate_succ_apply']; exact (hf _ ih).1
  have hs : ∀ n, X (s n) (s (n + 1)) ≠ 0 := by
    intro n; simp only [s, Function.iterate_succ_apply']; exact (hf _ (hsJ n)).2
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨s n, hsJ n⟩ : J))
  simp only [Subtype.mk.injEq] at heq
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨b - a, _, walk_close s hs hsJ a (b - a) (by omega) ?_⟩
    have : a + (b - a) - 1 + 1 = b := by omega
    rw [heq]; have := hs (a + (b - a) - 1); rwa [‹a + (b - a) - 1 + 1 = b›] at this
  · refine ⟨a - b, _, walk_close s hs hsJ b (a - b) (by omega) ?_⟩
    have : b + (a - b) - 1 + 1 = a := by omega
    rw [← heq]; have := hs (b + (a - b) - 1); rwa [‹b + (a - b) - 1 + 1 = a›] at this

/-- The cycle lemma, combinatorial core: a matrix on `J` whose nonempty proper principal
minors vanish and whose determinant does not is supported on a single Hamiltonian cycle. -/
theorem cycle_structure (X : Mat ι) (J : Finset ι) (hm : 2 ≤ J.card)
    (hprop : ∀ γ ⊆ J, γ.Nonempty → γ ≠ J → minor X γ = 0) (hJ : minor X J ≠ 0) :
    ∃ c : Fin J.card ↪ ι, Finset.univ.map c = J ∧
      ∀ a b, X (c a) (c b) ≠ 0 ↔ b = finRotate _ a := by
  classical
  have hdiag : ∀ u ∈ J, X u u = 0 := by
    intro u hu
    have := hprop {u} (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
      (by intro h; rw [← h] at hm; simp at hm)
    rwa [minor_one] at this
  have hout : ∀ u ∈ J, ∃ v ∈ J, X u v ≠ 0 := by
    intro u hu; by_contra! hc
    apply hJ; unfold minor
    exact Matrix.det_eq_zero_of_row_eq_zero ⟨u, hu⟩ (fun j => hc j j.2)
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have ex := exists_cw hJne hout
  set g := Nat.find ex with hg
  obtain ⟨w, hw⟩ := Nat.find_spec ex
  rw [← hg] at hw
  have hmin : ∀ L w', IsCW X J L w' → g ≤ L := fun L w' h => hg ▸ Nat.find_min' ex ⟨w', h⟩
  clear_value g
  have hgpos := hw.1
  -- injectivity on a period
  have hinj : ∀ v d, 0 < d → d < g → w (v + d) ≠ w v := by
    intro v d hd hdg heq
    have hx : X (w (v + d - 1)) (w v) ≠ 0 := by
      have := hw.2.2.2 (v + d - 1)
      rwa [show v + d - 1 + 1 = v + d by omega, heq] at this
    have := hmin _ _ (walk_close w hw.2.2.2 hw.2.1 v d hd hx)
    omega
  -- no chords
  have hchord : ∀ v d, d + 1 < g → X (w (v + d)) (w v) = 0 := by
    intro v d hd
    by_contra hx
    have := hmin _ _ (walk_close w hw.2.2.2 hw.2.1 v (d + 1) (by omega)
      (by rwa [show v + (d + 1) - 1 = v + d by omega]))
    omega
  have hg2 : 2 ≤ g := by
    by_contra h
    have h1 : g = 1 := by omega
    have := hw.2.2.2 0
    rw [show (0 : ℕ) + 1 = 0 + g by omega, hw.2.2.1] at this
    exact this (hdiag _ (hw.2.1 0))
  -- the cycle as an embedding
  have hcinj : Function.Injective (fun a : Fin g => w a.val) := by
    intro a b hab
    simp only at hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hinj a.val (b.val - a.val) (by omega) (by omega)
        (by rw [show a.val + (b.val - a.val) = b.val by omega]; exact hab.symm)
    · exact hinj b.val (a.val - b.val) (by omega) (by omega)
        (by rw [show b.val + (a.val - b.val) = a.val by omega]; exact hab)
  let c : Fin g ↪ ι := ⟨fun a => w a.val, hcinj⟩
  have hrot : ∀ a : Fin g, w (finRotate g a).val = w (a.val + 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    intro a
    by_cases ha : a = Fin.last n
    · subst ha; rw [finRotate_last]; simp only [Fin.val_zero, Fin.val_last]
      rw [← hw.2.2.1 0]; simp
    · rw [coe_finRotate_of_ne_last ha]
  have harc : ∀ a b : Fin g, X (c a) (c b) ≠ 0 ↔ b = finRotate g a := by
    intro a b
    constructor
    · intro hx
      let d := if b.val ≤ a.val then a.val - b.val else a.val + g - b.val
      have hd : d < g := by
        simp only [d]; split_ifs <;> omega
      have hwa : w a.val = w (b.val + d) := by
        simp only [d]; split_ifs with h
        · rw [show b.val + (a.val - b.val) = a.val by omega]
        · rw [show b.val + (a.val + g - b.val) = a.val + g by omega, hw.2.2.1]
      have hd' : d = g - 1 := by
        by_contra hne
        exact hx (by simp only [c, Function.Embedding.coeFn_mk]; rw [hwa]
                     exact hchord _ _ (by omega))
      apply hcinj
      simp only
      rw [hrot]
      have : a.val + 1 + g * 0 = a.val + 1 := by simp
      -- w (a+1) = w (b + d + 1) = w (b + g) = w b
      have e1 : w (a.val + 1) = w (b.val + d + 1) := by
        rw [← hw.mod, ← hw.mod (b.val + d + 1)]
        congr 1
        simp only [d] at hd' ⊢
        split_ifs with h
        · congr 1; omega
        · rw [show b.val + (a.val + g - b.val) + 1 = (a.val + 1) + g by omega, Nat.add_mod_right]
      rw [e1, hd', show b.val + (g - 1) + 1 = b.val + g by omega, hw.2.2.1]
    · rintro rfl
      simp only [c, Function.Embedding.coeFn_mk]
      rw [hrot]; exact hw.2.2.2 _
  -- V = J
  have hV : Finset.univ.map c ⊆ J := by
    intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact hw.2.1 _
  have hdet : minor X (Finset.univ.map c) ≠ 0 := by
    rw [minor_image_fin]
    rw [det_eq_single _ (finRotate g).symm]
    · apply sign_smul_ne_zero
      rw [Finset.prod_ne_zero_iff]
      intro i _
      simp only [Matrix.submatrix_apply]
      rw [harc]; exact ((finRotate g).apply_symm_apply i).symm
    · intro σ hσ
      ext1 i
      have := (harc (σ i) i).mp (hσ i)
      exact (Equiv.eq_symm_apply _).mpr this.symm
  have hVJ : Finset.univ.map c = J := by
    by_contra hne
    haveI : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
    exact hdet (hprop _ hV (Finset.map_nonempty.mpr Finset.univ_nonempty) hne)
  have hgJ : g = J.card := by rw [← hVJ]; simp
  subst hgJ
  exact ⟨c, hVJ, harc⟩

end Stone
