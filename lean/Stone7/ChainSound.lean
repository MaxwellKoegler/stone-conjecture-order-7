/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Soundness of the chain conditions (R4)–(R6) (Lemma 7.3), in a frame and in its dual.
-/
import Stone7.RowType

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

theorem cast_sign_eq_one {v : SignType} : ((v : ℝ) = 1) ↔ v = 1 := by
  cases v <;> norm_num

theorem inChainB_of {sv : SV m} (hs : ∀ i, s i = (sv i : ℝ)) {j u : Fin m} (h : inChain s j u) :
    inChainB sv j u := by
  obtain ⟨e, he, hu, hne⟩ := h
  refine ⟨⟨e, he⟩, hu, fun e' he' => ?_⟩
  have := hne e'.val he'
  rwa [hs, Ne, cast_sign_eq_one] at this

theorem inNextB_of {sv : SV m} (hs : ∀ i, s i = (sv i : ℝ)) {j u : Fin m} (h : inNext s j u) :
    inNextB sv j u := by
  obtain ⟨e, he, hu, hne⟩ := h
  refine ⟨⟨e, he⟩, hu, fun e' he' => ?_⟩
  have := hne e'.val he'
  rwa [hs, Ne, cast_sign_eq_one] at this

theorem sign_lt {x : ℝ} (h : x < 0) : SignType.sign x = -1 := sign_neg h
theorem sign_gt {x : ℝ} (h : 0 < x) : SignType.sign x = 1 := sign_pos h

/-- Lemma 7.3 in `M`. -/
theorem chainOK_of_frame (F : IsFrame M s) {sv : SV m} (hs : ∀ i, s i = (sv i : ℝ))
    {p : ℕ} (e : Fin p ≃ κ) : ChainOK sv (fun i => rtOf M (e i)) := by
  have hs1 : ∀ x, s x = 1 ↔ sv x = 1 := fun x => by rw [hs, cast_sign_eq_one]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨t, z, ht0, _, hz⟩ := exists_sol_big F ((hs1 j).mpr hj) 0
    obtain ⟨k, u, _, hu, hR⟩ := tk3 F ((hs1 j).mpr hj) ht0 hz
    refine ⟨e.symm k, u, inChainB_of hs hu, ?_⟩
    simp only [rtOf, Equiv.apply_symm_apply]; exact sign_lt hR
  · intro j hj
    obtain ⟨t, z, ht0, _, hz⟩ := exists_sol_big F ((hs1 j).mpr hj) 0
    obtain ⟨k, hk⟩ := tk4 F ((hs1 j).mpr hj) ht0 hz
    refine ⟨e.symm k, ?_⟩
    simp only [rtOf, Equiv.apply_symm_apply]
    rcases hk with h | ⟨u, hu, h⟩
    · exact Or.inl (sign_gt h)
    · exact Or.inr ⟨u, inNextB_of hs hu, sign_lt h⟩
  · rintro a b ⟨ha, hb, hab, honly, hℓ⟩
    obtain ⟨⟨k1, u1, hu1, hu1', hR1⟩, ⟨k2, u2, hu2, hu2', hR2⟩⟩ :=
      cut F ((hs1 a).mpr ha) ((hs1 b).mpr hb) hab
        (fun l hl => honly l ((hs1 l).mp hl)) hℓ
    refine ⟨⟨e.symm k1, u1, inChainB_of hs hu1, hu1', ?_⟩, ⟨e.symm k2, u2, inChainB_of hs hu2, hu2', ?_⟩⟩
    · simp only [rtOf, Equiv.apply_symm_apply]; exact sign_lt hR1
    · simp only [rtOf, Equiv.apply_symm_apply]; exact sign_gt hR2

theorem sign_s {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1) (hs : ∀ i, s i = (sv i : ℝ)) (i : Fin m) :
    SignType.sign (s i) = sv i := sign_pm (hsv i) (hs i)

theorem rtOf_dual {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1) (hs : ∀ i, s i = (sv i : ℝ)) (k : κ) :
    rtOf (dualM M s) k = dualRT sv (rtOf M k) := by
  simp only [rtOf, dualRT, dualM_inr_inl, dualM_inl_inr, sign_mul, Left.sign_neg, sign_s hsv hs]

/-- Lemma 7.3 in the dual frame. -/
theorem chainOK_dual (F : IsFrame M s) {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1)
    (hs : ∀ i, s i = (sv i : ℝ)) {p : ℕ} (e : Fin p ≃ κ) :
    ChainOK (dualSV sv) (fun i => dualRT sv (rtOf M (e i))) := by
  have := chainOK_of_frame F.dual (sv := dualSV sv) (fun i => by simp [dualS, dualSV, hs]) e
  simpa only [rtOf_dual hsv hs] using this

end Stone
