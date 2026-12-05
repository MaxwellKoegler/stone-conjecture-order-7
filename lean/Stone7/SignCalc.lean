/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

The sign calculus of Section 7.2: a computable over-approximation `piDet` of the set of
possible signs of a determinant whose entries have known signs, with a soundness proof.
-/
import Stone7.Block

open scoped Matrix

namespace Stone

/-- A set of possible signs: `{0}`, `{+}`, `{-}`, or all three. -/
inductive SS | zero | pos | neg | any
  deriving DecidableEq, Repr

namespace SS

/-- `x` has a sign in `a`. -/
def Has : SS → ℝ → Prop
  | zero, x => x = 0
  | pos, x => 0 < x
  | neg, x => x < 0
  | any, _ => True

def ofSign : SignType → SS
  | .zero => zero
  | .pos => pos
  | .neg => neg

def mul : SS → SS → SS
  | zero, _ => zero
  | _, zero => zero
  | any, _ => any
  | _, any => any
  | pos, b => b
  | neg, pos => neg
  | neg, neg => pos

def add : SS → SS → SS
  | zero, b => b
  | a, zero => a
  | pos, pos => pos
  | neg, neg => neg
  | _, _ => any

def negate : SS → SS
  | pos => neg
  | neg => pos
  | a => a

/-- Membership of a sign value. -/
def memB : SS → SignType → Bool
  | zero, s => s == 0
  | pos, s => s == 1
  | neg, s => s == -1
  | any, _ => true

theorem has_ofSign (x : ℝ) : Has (ofSign (SignType.sign x)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h]; exact h
  · rw [h, sign_zero]; rfl
  · rw [sign_pos h]; exact h

theorem has_mul {a b : SS} {x y : ℝ} (ha : Has a x) (hb : Has b y) : Has (mul a b) (x * y) := by
  cases a <;> cases b <;> simp only [Has, mul] at * <;>
    first
    | trivial
    | (subst_vars; simp)
    | exact mul_pos ha hb
    | exact mul_neg_of_pos_of_neg ha hb
    | exact mul_neg_of_neg_of_pos ha hb
    | exact mul_pos_of_neg_of_neg ha hb

theorem has_add {a b : SS} {x y : ℝ} (ha : Has a x) (hb : Has b y) : Has (add a b) (x + y) := by
  cases a <;> cases b <;> simp only [Has, add] at * <;>
    first
    | trivial
    | (subst_vars; simp; done)
    | (subst_vars; simpa using hb)
    | (subst_vars; simpa using ha)
    | linarith

theorem has_negate {a : SS} {x : ℝ} (ha : Has a x) : Has (negate a) (-x) := by
  cases a <;> simp only [Has, negate] at * <;> first | trivial | (subst_vars; simp; done) | linarith

/-- The sign of `x` lies in `a`. -/
theorem memB_sign {a : SS} {x : ℝ} (ha : Has a x) : memB a (SignType.sign x) = true := by
  cases a <;> simp only [Has, memB] at * <;>
    first | rfl | (subst ha; simp; done) | (rw [sign_pos ha]; rfl) | (rw [sign_neg ha]; rfl)

/-- Sums over `Fin n`. -/
def sumSS : (n : ℕ) → (Fin n → SS) → SS
  | 0, _ => zero
  | n + 1, f => add (f 0) (sumSS n (fun j => f j.succ))

theorem has_sumSS : ∀ (n : ℕ) (f : Fin n → SS) (g : Fin n → ℝ), (∀ j, Has (f j) (g j)) →
    Has (sumSS n f) (∑ j, g j)
  | 0, f, g, _ => by simp [sumSS, Has]
  | n + 1, f, g, h => by
    rw [Fin.sum_univ_succ]
    exact has_add (h 0) (has_sumSS n _ _ (fun j => h j.succ))

def parity (j : ℕ) : SS := if j % 2 = 0 then pos else neg

theorem has_parity (j : ℕ) : Has (parity j) ((-1 : ℝ) ^ j) := by
  unfold parity
  rcases Nat.even_or_odd j with h | h
  · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]; simp [Has]
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]; simp [Has]

/-- The sign set of a determinant, by Laplace expansion along the first row. -/
def piDet : (n : ℕ) → (Fin n → Fin n → SignType) → SS
  | 0, _ => pos
  | n + 1, P => sumSS (n + 1) (fun j =>
      mul (mul (parity j.val) (ofSign (P 0 j))) (piDet n (fun a b => P a.succ (j.succAbove b))))

/-- Soundness of the sign calculus. -/
theorem has_piDet : ∀ (n : ℕ) (P : Fin n → Fin n → SignType) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, SignType.sign (A i j) = P i j) → Has (piDet n P) A.det
  | 0, P, A, _ => by simp [piDet, Has]
  | n + 1, P, A, h => by
    rw [Matrix.det_succ_row_zero]
    apply has_sumSS
    intro j
    apply has_mul
    · apply has_mul (has_parity _)
      rw [← h]; exact has_ofSign _
    · exact has_piDet n _ _ (fun a b => by simp [h])

end SS

end Stone
