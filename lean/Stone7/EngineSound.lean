/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Soundness of the checker: if `checkAll m p = true`, then no frame of size `m` with `p` extra
indices exists below a counterexample-free order.
-/
import Stone7.Deletion

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

variable {m : ℕ} [NeZero m]

/-! ### The fast layer -/

theorem featIdx_lt {c : ℕ} (hc : c < 8) (a b : Fin m) : featIdx m c a b < 8 * (m * m) := by
  unfold featIdx
  have ha := a.isLt; have hb := b.isLt
  have : a.val * m + b.val < m * m := by nlinarith
  nlinarith

theorem featIdx_div (c : ℕ) (a b : Fin m) : featIdx m c a b / (m * m) = c := by
  unfold featIdx
  have ha := a.isLt; have hb := b.isLt
  have hpos : 0 < m * m := by have := NeZero.pos m; positivity
  have : a.val * m + b.val < m * m := by nlinarith
  rw [show c * (m * m) + a.val * m + b.val = (a.val * m + b.val) + c * (m * m) by ring,
    Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt this, zero_add]

theorem featIdx_mod (c : ℕ) (a b : Fin m) : featIdx m c a b % (m * m) = a.val * m + b.val := by
  unfold featIdx
  have ha := a.isLt; have hb := b.isLt
  have : a.val * m + b.val < m * m := by nlinarith
  rw [show c * (m * m) + a.val * m + b.val = (a.val * m + b.val) + (m * m) * c by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]

theorem getF_feats (sv : SV m) (rt : RT m) {c : ℕ} (hc : c < 8) (a b : Fin m) :
    getF (feats sv rt) c a b = featF sv rt c a b := by
  have hlt := featIdx_lt hc a b
  have hm := NeZero.pos m
  unfold getF feats
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dif_pos hlt]
  simp only [Option.getD_some]
  have e1 := featIdx_div c a b
  have e2 := featIdx_mod c a b
  congr 1
  · ext; simp only; rw [e2, Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt b.isLt, zero_add]
  · ext; simp only
    rw [show featIdx m c a b % m = (featIdx m c a b % (m * m)) % m from (Nat.mod_mul_right_mod _ _ _).symm,
      e2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]

theorem chainFast_of {p : ℕ} (sv sv' : SV m) (g' : Fin p → RT m) (off : ℕ) (pos : List (Fin m))
    (cps : List (Fin m × Fin m)) (fs : Fin p → Array Bool)
    (hpos : ∀ j ∈ pos, sv' j = 1) (hcps : ∀ ab ∈ cps, CutPair sv' ab.1 ab.2)
    (hf0 : ∀ k j, getF (fs k) off 0 j = decide (Peel sv' (g' k) j))
    (hf1 : ∀ k j, getF (fs k) (off + 1) 0 j = decide (Brk sv' (g' k) j))
    (hf2 : ∀ k a b, getF (fs k) (off + 2) a b = decide (CutN sv' (g' k) a b))
    (hf3 : ∀ k a b, getF (fs k) (off + 3) a b = decide (CutP sv' (g' k) a b))
    (h : ChainOK sv' g') : chainFast sv off pos cps fs = true := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [chainFast, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange,
    true_and]
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, fun ab hab => ?_⟩
  · obtain ⟨k, hk⟩ := h1 j (hpos j hj); exact ⟨k, by rw [hf0]; exact decide_eq_true hk⟩
  · obtain ⟨k, hk⟩ := h2 j (hpos j hj); exact ⟨k, by rw [hf1]; exact decide_eq_true hk⟩
  · obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := h3 ab.1 ab.2 (hcps ab hab)
    exact ⟨⟨k, by rw [hf2]; exact decide_eq_true hk⟩, ⟨k', by rw [hf3]; exact decide_eq_true hk'⟩⟩

theorem mem_monoTuples (N : ℕ) : ∀ (p lo : ℕ) (f : Fin p → ℕ), Monotone f →
    (∀ k, lo ≤ f k ∧ f k < N) → f ∈ monoTuples N p lo
  | 0, lo, f, _, _ => by simp only [monoTuples, List.mem_singleton]; funext i; exact i.elim0
  | p + 1, lo, f, hf, hb => by
    simp only [monoTuples, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    refine ⟨f 0, ⟨(hb 0).1, by have := (hb 0).2; omega⟩, Fin.tail f,
      mem_monoTuples N p (f 0) _ (fun a b hab => hf (Fin.succ_le_succ_iff.mpr hab))
        (fun k => ⟨hf (Fin.zero_le _), (hb _).2⟩), Fin.cons_self_tail f⟩

/-- The checker at one sign vector covers every multiset of admissible row types. -/
theorem checkS_sound {p : ℕ} (sv : SV m) (hc : checkS p sv = true) (g0 : Fin p → RT m)
    (hg0 : ∀ k, g0 k ∈ types sv) :
    ∃ σ : Equiv.Perm (Fin p), ChainOK sv (g0 ∘ σ) →
      ChainOK (dualSV sv) (fun k => dualRT sv ((g0 ∘ σ) k)) → Killed sv (g0 ∘ σ) := by
  classical
  let idx : Fin p → ℕ := fun k => (types sv).idxOf (g0 k)
  have hidx : ∀ k, idx k < (types sv).length := fun k => List.idxOf_lt_length_iff.mpr (hg0 k)
  have hget : ∀ k, (types sv)[idx k]'(hidx k) = g0 k := fun k => List.getElem_idxOf (hidx k)
  refine ⟨Tuple.sort idx, fun hM hD => ?_⟩
  set σ := Tuple.sort idx
  have hmono : Monotone (idx ∘ σ) := Tuple.monotone_sort idx
  unfold checkS at hc
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  have hmem : idx ∘ σ ∈ monoTuples (types sv).toArray.size p 0 :=
    mem_monoTuples _ p 0 _ hmono (fun k => ⟨Nat.zero_le _, by simpa using hidx (σ k)⟩)
  have hts : ∀ k, (types sv).toArray.getD ((idx ∘ σ) k) (fun _ => 0, fun _ => 0) = g0 (σ k) := by
    intro k
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, Function.comp_apply,
      List.getElem?_eq_getElem (hidx (σ k))]
    simp only [Option.getD_some, Function.comp_apply]; exact hget _
  have hfa : ∀ k, ((types sv).toArray.map (feats sv)).getD ((idx ∘ σ) k) #[] = feats sv (g0 (σ k)) := by
    intro k
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray, Function.comp_apply,
      List.getElem?_eq_getElem (hidx (σ k))]
    simp only [Option.map_some, Option.getD_some, Function.comp_apply]; rw [hget]
  rcases hc _ hmem with (h | h) | h
  · exfalso
    simp only [hfa] at h
    rw [chainFast_of sv sv (g0 ∘ σ) 0 _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ hM] at h
    · exact Bool.noConfusion h
    · intro j hj; simpa using hj
    · intro ab hab; simpa using hab
    all_goals intros; rw [getF_feats _ _ (by norm_num)]; rfl
  · exfalso
    simp only [hfa] at h
    rw [chainFast_of sv (dualSV sv) (fun k => dualRT sv ((g0 ∘ σ) k)) 4 _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ hD] at h
    · exact Bool.noConfusion h
    · intro j hj; simpa using hj
    · intro ab hab; simpa using hab
    all_goals intros; rw [getF_feats _ _ (by norm_num)]; rfl
  · simp only [hts] at h
    exact h

/-! ### Assembling the soundness proofs -/

section Frames

variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

theorem killed_false (IH : StoneBelow (Fintype.card (Fin m ⊕ κ))) (F : IsFrame M s) {sv : SV m}
    (hsv : ∀ i, sv i = 1 ∨ sv i = -1) (hs : ∀ i, s i = (sv i : ℝ)) {p : ℕ} (e : Fin p ≃ κ)
    (h : Killed sv (fun i => rtOf M (e i))) : False := by
  rcases h with h | h | h | h | ⟨j, hj, h⟩
  · exact h (chainOK_of_frame F hs e)
  · exact h (chainOK_dual F hsv hs e)
  · exact coverZ_false IH F hsv hs e h
  · exact special_false IH F hsv hs e h
  · exact not_L4Dead F hsv hs e j hj h

/-- The checker excludes every frame of size `m` with `p` extra indices (given Stone's conjecture
below its order). -/
theorem no_frame_of_check (IH : StoneBelow (Fintype.card (Fin m ⊕ κ))) (F : IsFrame M s) {p : ℕ}
    (e : Fin p ≃ κ) (hchk : checkAll m p = true) : False := by
  classical
  let sv : SV m := fun i => if s i = 1 then 1 else -1
  have hsv : ∀ i, sv i = 1 ∨ sv i = -1 := fun i => by
    simp only [sv]; split_ifs <;> simp
  have hs : ∀ i, s i = (sv i : ℝ) := fun i => by
    simp only [sv]; split_ifs with h
    · rw [h]; simp
    · rcases F.spm i with h' | h'
      · exact absurd h' h
      · rw [h']; simp
  have hvalid : ValidS sv := ⟨hsv, ArcsOK_of_frame F sv (fun a => by
    rw [hs, cast_sign_eq_one])⟩
  have hmem : sv ∈ allFuns [1, -1] m := mem_allFuns _ _ _ (fun i => by
    rcases hsv i with h | h <;> simp [h])
  unfold checkAll at hchk
  rw [List.all_eq_true] at hchk
  have hS : checkS p sv = true := by
    have := hchk sv hmem
    simpa [hvalid] using this
  obtain ⟨σ, hσ⟩ := checkS_sound sv hS (fun k => rtOf M (e k))
    (fun k => mem_types sv _ (adm_rtOf F hsv hs (e k)))
  have e1 : ((fun k => rtOf M (e k)) ∘ σ) = fun k => rtOf M ((σ.trans e) k) := rfl
  rw [e1] at hσ
  exact killed_false IH F hsv hs (σ.trans e)
    (hσ (chainOK_of_frame F hs _) (chainOK_dual F hsv hs _))

end Frames

end Stone
