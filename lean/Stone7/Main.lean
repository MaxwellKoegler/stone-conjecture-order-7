/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

The Main Theorem: Stone's conjecture holds in orders up to `7`. Every fully semimonotone
`Q₀`-matrix of order at most `7` is a `P₀`-matrix.
-/
import Stone7.EngineSound
import Stone7.Checks

open Sum

namespace Stone

/-- No frame of order at most `7` exists, given Stone's conjecture below its order. -/
theorem frame_impossible {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
    {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ} (F : IsFrame M s)
    (IH : StoneBelow (Fintype.card (Fin m ⊕ κ))) (hn : Fintype.card (Fin m ⊕ κ) ≤ 7) : False := by
  have hm4 := F.four_le
  have hc : Fintype.card (Fin m ⊕ κ) = m + Fintype.card κ := by simp
  rcases (by omega : Fintype.card κ = 0 ∨ Fintype.card κ = 1 ∨ (m = 4 ∧ Fintype.card κ = 2) ∨
      (m = 5 ∧ Fintype.card κ = 2) ∨ (m = 4 ∧ Fintype.card κ = 3)) with h | h | h | h | h
  · exact no_frame_p0 F (Fintype.card_eq_zero_iff.mp h)
  · obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp h
    exact no_frame_p1 F k hk
  · obtain ⟨rfl, hp⟩ := h
    exact no_frame_of_check IH F (Fintype.equivFinOfCardEq hp).symm check42
  · obtain ⟨rfl, hp⟩ := h
    exact no_frame_of_check IH F (Fintype.equivFinOfCardEq hp).symm check52
  · obtain ⟨rfl, hp⟩ := h
    exact no_frame_of_check IH F (Fintype.equivFinOfCardEq hp).symm check43

/-- The induction step. -/
theorem stone_step {n : ℕ} (hn : n ≤ 7) (IH : StoneBelow n) (ι : Type) [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = n) (A : Mat ι) (hE : E0f A) (hQ : Q0 A) : P0 A := by
  by_contra hP
  obtain ⟨J, hm, M, s, F⟩ := exists_frame A hE hQ hP
  haveI : NeZero J.card := ⟨by omega⟩
  have hcard : Fintype.card (Fin J.card ⊕ {x // x ∉ J}) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, ← hι]
    have : J.card ≤ Fintype.card ι := by rw [← Finset.card_univ]; exact Finset.card_le_univ J
    omega
  exact frame_impossible F (hcard ▸ IH) (by omega)

theorem stone_below : ∀ n, n ≤ 8 → StoneBelow n
  | 0, _ => fun ι _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, hn => by
    intro ι _ _ hι A hE hQ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hι with h | h
    · exact stone_below n (by omega) ι h A hE hQ
    · exact stone_step (by omega) (stone_below n (by omega)) ι h A hE hQ

/-- **Main Theorem.** Stone's conjecture holds for real matrices of order at most `7`: every
fully semimonotone (`E₀ᶠ`) `Q₀`-matrix of order at most `7` is a `P₀`-matrix. -/
theorem stone_conjecture_le_seven {ι : Type} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι ≤ 7)
    (A : Matrix ι ι ℝ) (hE : E0f A) (hQ : Q0 A) : P0 A :=
  stone_below 8 le_rfl ι (by omega) A hE hQ

theorem stone_conjecture_fin {n : ℕ} (hn : n ≤ 7) (A : Matrix (Fin n) (Fin n) ℝ) (hE : E0f A)
    (hQ : Q0 A) : P0 A :=
  stone_conjecture_le_seven (by simpa using hn) A hE hQ

end Stone
