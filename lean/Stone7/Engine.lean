/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

The finite sign-level checker (Section 7 of the paper, generalised to any frame size `m` and
codimension `p`). Everything here is computable; the soundness proofs are in `EngineSound*.lean`.
-/
import Stone7.SignCalc

open Fin.CommRing

namespace Stone

/-! ### Enumeration helpers -/

def allSigns : List SignType := [0, 1, -1]

theorem mem_allSigns (x : SignType) : x ∈ allSigns := by cases x <;> simp [allSigns]

/-- All functions `Fin n → α` with values in a list. -/
def allFuns {α : Type} (l : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => (l.flatMap fun a => (allFuns l n).map fun f => Fin.cons a f)

theorem mem_allFuns {α : Type} (l : List α) : ∀ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ l) → f ∈ allFuns l n
  | 0, f, _ => by simp only [allFuns, List.mem_singleton]; funext i; exact i.elim0
  | n + 1, f, h => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, h 0, Fin.tail f, mem_allFuns l n _ (fun i => h _), Fin.cons_self_tail f⟩

/-! ### Patterns -/

variable {m : ℕ}

abbrev SV (m : ℕ) := Fin m → SignType

/-- A row type: the sign patterns of `r_k` and `c_k`. -/
abbrev RT (m : ℕ) := SV m × SV m

/-- The pattern of `M_{α ∪ k}` on `Fin (m+1)` (the index `m` is `k`). -/
def patP [NeZero m] (sv ρ κv : SV m) (δ : SignType) : Fin (m + 1) → Fin (m + 1) → SignType := fun a b =>
  if ha : a.val < m then
    if hb : b.val < m then (if (⟨b, hb⟩ : Fin m) = ⟨a, ha⟩ + 1 then sv ⟨a, ha⟩ else 0)
    else κv ⟨a, ha⟩
  else if hb : b.val < m then ρ ⟨b, hb⟩ else δ

/-- The pattern of `(M^α)_{α ∪ k}`. -/
def patQ [NeZero m] (sv ρ κv : SV m) (δ' : SignType) : Fin (m + 1) → Fin (m + 1) → SignType := fun a b =>
  if ha : a.val < m then
    if hb : b.val < m then (if (⟨a, ha⟩ : Fin m) = ⟨b, hb⟩ + 1 then sv ⟨b, hb⟩ else 0)
    else -(sv (⟨a, ha⟩ - 1)) * κv (⟨a, ha⟩ - 1)
  else if hb : b.val < m then sv ⟨b, hb⟩ * ρ (⟨b, hb⟩ + 1) else δ'

/-- The sign set of the principal minor on `T`. -/
def pT {n : ℕ} (P : Fin n → Fin n → SignType) (T : Finset (Fin n)) : SS :=
  SS.piDet T.card (fun a b => P (T.orderEmbOfFin rfl a) (T.orderEmbOfFin rfl b))

/-- `(α \ J) ∪ {k}` for `T = J ∪ {k}`. -/
def compT (T : Finset (Fin (m + 1))) : Finset (Fin (m + 1)) := insert (Fin.last m) (Finset.univ \ T)

/-- Signs of the `m`-cycle allowed in a frame: `k₊` even, at least `2`, and if `k₊ = 2` the two
positive arcs are not adjacent. -/
def ArcsOK [NeZero m] (σ : SV m) : Prop :=
  Even (Finset.univ.filter (fun a => σ a = 1)).card ∧ 2 ≤ (Finset.univ.filter (fun a => σ a = 1)).card ∧
  ((Finset.univ.filter (fun a => σ a = 1)).card = 2 → ∀ a, σ a = 1 → σ (a + 1) ≠ 1)

instance [NeZero m] (σ : SV m) : Decidable (ArcsOK σ) := by unfold ArcsOK; infer_instance

/-- A pure signed Hamiltonian cycle of length `m` inside `T` (condition (R3)). -/
def PureCycle [NeZero m] (P : Fin (m + 1) → Fin (m + 1) → SignType) (T : Finset (Fin (m + 1))) : Prop :=
  ∃ f : Fin m → Fin (m + 1), (∀ a, f a ∈ T) ∧ Function.Injective f ∧
    (∀ a b, P (f a) (f b) ≠ 0 ↔ b = a + 1) ∧ ArcsOK (fun a => P (f a) (f (a + 1)))

instance [NeZero m] (P : Fin (m + 1) → Fin (m + 1) → SignType) (T : Finset (Fin (m + 1))) :
    Decidable (PureCycle P T) := by unfold PureCycle; infer_instance

/-- The allowed signs of `det M_{J ∪ k}` (condition (R2)), `T = J ∪ {k}`. -/
def Allowed [NeZero m] (sv ρ κv : SV m) (δ δ' : SignType) (T : Finset (Fin (m + 1))) (σ : SignType) : Prop :=
  SS.memB (pT (patP sv ρ κv δ) T) σ = true ∧
  SS.memB (SS.negate (pT (patQ sv ρ κv δ') (compT T))) σ = true ∧
  ¬ (T.card < m ∧ σ = -1) ∧ ¬ ((compT T).card < m ∧ σ = 1)

instance [NeZero m] (sv ρ κv : SV m) (δ δ' : SignType) (T : Finset (Fin (m + 1))) (σ : SignType) :
    Decidable (Allowed sv ρ κv δ δ' T σ) := by unfold Allowed; infer_instance

/-- (R1): the sign of `d̃_kk = d_kk - Σ s_i r_{k,i+1} c_{i,k}`. -/
def dtilSS [NeZero m] (sv ρ κv : SV m) (δ : SignType) : SS :=
  SS.add (SS.ofSign δ) (SS.negate (SS.sumSS m (fun i =>
    SS.mul (SS.mul (SS.ofSign (sv i)) (SS.ofSign (ρ (i + 1)))) (SS.ofSign (κv i)))))

/-- The window condition (Theorem 4.1): `c_{u,k} ≠ 0 ≠ r_{k,x}` forces `x ∈ {u, u+1, u+2}`. -/
def WindowOK [NeZero m] (ρ κv : SV m) : Prop :=
  ∀ u x, κv u ≠ 0 → ρ x ≠ 0 → x = u ∨ x = u + 1 ∨ x = u + 1 + 1

instance [NeZero m] (ρ κv : SV m) : Decidable (WindowOK ρ κv) := by unfold WindowOK; infer_instance

/-- Definition 7.1: admissible row types, with witnesses `δ = sgn d_kk`, `δ' = sgn d̃_kk`. -/
def AdmW [NeZero m] (sv ρ κv : SV m) (δ δ' : SignType) : Prop :=
  SS.memB (dtilSS sv ρ κv δ) δ' = true ∧
  ∀ T : Finset (Fin (m + 1)), Fin.last m ∈ T →
    (∃ σ, Allowed sv ρ κv δ δ' T σ) ∧
    (T.card = m → (∀ σ, Allowed sv ρ κv δ δ' T σ → σ = -1) → PureCycle (patP sv ρ κv δ) T) ∧
    ((compT T).card = m → (∀ σ, Allowed sv ρ κv δ δ' T σ → σ = 1) →
      PureCycle (patQ sv ρ κv δ') (compT T))

instance [NeZero m] (sv ρ κv : SV m) (δ δ' : SignType) : Decidable (AdmW sv ρ κv δ δ') := by
  unfold AdmW; infer_instance

def Adm [NeZero m] (sv : SV m) (rt : RT m) : Prop :=
  WindowOK rt.1 rt.2 ∧ ∃ δ ∈ [0, 1], ∃ δ' ∈ [0, 1], AdmW sv rt.1 rt.2 δ δ'

instance [NeZero m] (sv : SV m) (rt : RT m) : Decidable (Adm sv rt) := by unfold Adm; infer_instance

/-- The list of admissible row types. -/
def types [NeZero m] (sv : SV m) : List (RT m) :=
  ((allFuns allSigns m).flatMap fun ρ => (allFuns allSigns m).map fun κv => (ρ, κv)).filter
    (fun rt => decide (Adm sv rt))

theorem mem_types [NeZero m] (sv : SV m) (rt : RT m) (h : Adm sv rt) : rt ∈ types sv := by
  simp only [types, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
  exact ⟨⟨rt.1, mem_allFuns _ _ _ (fun _ => mem_allSigns _), rt.2,
    mem_allFuns _ _ _ (fun _ => mem_allSigns _), rfl⟩, h⟩

/-! ### Chain conditions (R4)–(R6) -/

def inChainB [NeZero m] (sv : SV m) (j u : Fin m) : Prop :=
  ∃ e : Fin m, u + ((e.val : ℕ) : Fin m) = j ∧ ∀ e' : Fin m, e'.val < e.val → sv (u + ((e'.val : ℕ) : Fin m)) ≠ 1

instance [NeZero m] (sv : SV m) (j u : Fin m) : Decidable (inChainB sv j u) := by
  unfold inChainB; infer_instance

def inNextB [NeZero m] (sv : SV m) (j u : Fin m) : Prop :=
  ∃ e : Fin m, u = j + 1 + ((e.val : ℕ) : Fin m) ∧ ∀ e' : Fin m, e'.val < e.val → sv (j + 1 + ((e'.val : ℕ) : Fin m)) ≠ 1

instance [NeZero m] (sv : SV m) (j u : Fin m) : Decidable (inNextB sv j u) := by
  unfold inNextB; infer_instance

variable {p : ℕ}

def Peel [NeZero m] (sv : SV m) (rt : RT m) (j : Fin m) : Prop := ∃ u, inChainB sv j u ∧ rt.1 u = -1
def Brk [NeZero m] (sv : SV m) (rt : RT m) (j : Fin m) : Prop :=
  rt.2 j = 1 ∨ ∃ u, inNextB sv j u ∧ rt.2 u = -1
def CutN [NeZero m] (sv : SV m) (rt : RT m) (a b : Fin m) : Prop :=
  ∃ u, inChainB sv b u ∧ u ≠ a + 1 ∧ rt.1 u = -1
def CutP [NeZero m] (sv : SV m) (rt : RT m) (a b : Fin m) : Prop :=
  ∃ u, inChainB sv b u ∧ u ≠ a + 1 ∧ rt.1 u = 1
def CutPair [NeZero m] (sv : SV m) (a b : Fin m) : Prop :=
  sv a = 1 ∧ sv b = 1 ∧ a ≠ b ∧ (∀ l, sv l = 1 → l = a ∨ l = b) ∧ a + 1 ≠ b

instance [NeZero m] (sv : SV m) (rt : RT m) (j : Fin m) : Decidable (Peel sv rt j) := by
  unfold Peel; infer_instance
instance [NeZero m] (sv : SV m) (rt : RT m) (j : Fin m) : Decidable (Brk sv rt j) := by
  unfold Brk; infer_instance
instance [NeZero m] (sv : SV m) (rt : RT m) (a b : Fin m) : Decidable (CutN sv rt a b) := by
  unfold CutN; infer_instance
instance [NeZero m] (sv : SV m) (rt : RT m) (a b : Fin m) : Decidable (CutP sv rt a b) := by
  unfold CutP; infer_instance
instance [NeZero m] (sv : SV m) (a b : Fin m) : Decidable (CutPair sv a b) := by
  unfold CutPair; infer_instance

/-- The chain conditions (R4)–(R6) for row types `g`. -/
def ChainOK [NeZero m] (sv : SV m) (g : Fin p → RT m) : Prop :=
  (∀ j, sv j = 1 → ∃ k, Peel sv (g k) j) ∧ (∀ j, sv j = 1 → ∃ k, Brk sv (g k) j) ∧
  (∀ a b, CutPair sv a b → (∃ k, CutN sv (g k) a b) ∧ (∃ k, CutP sv (g k) a b))

instance [NeZero m] (sv : SV m) (g : Fin p → RT m) : Decidable (ChainOK sv g) := by
  unfold ChainOK; infer_instance

/-- The dual sign vector and row types (Lemma 3.4(a)). -/
def dualSV [NeZero m] (sv : SV m) : SV m := fun a => sv (-a - 1)

def dualRT [NeZero m] (sv : SV m) (rt : RT m) : RT m :=
  (fun b => sv (-b) * rt.1 (-b + 1), fun a => -(sv (-a - 1)) * rt.2 (-a - 1))

/-! ### LCP propagation (Lemma 7.4) for Cao's test vector `q^{(j)}` -/

/-- The state of an index of `α` in a branch. -/
inductive Tau | z | w | o
  deriving DecidableEq, Repr

instance : Fintype Tau := ⟨{Tau.z, Tau.w, Tau.o}, by intro x; cases x <;> simp⟩

/-- Variables: `z_i`, `w_i` (`i ∈ α`) and `z_k` (`k ∈ K`). -/
abbrev LV (m p : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin p

def live (τ : Fin m → Tau) (sg : Fin p → Bool) : LV m p → Bool
  | .inl (.inl i) => τ i == .z
  | .inl (.inr i) => τ i == .w
  | .inr k => sg k

/-- The coefficient sign of a variable in equation `E_i`:
`w_i - s_i z_{i+1} - Σ_k c_{ik} z_k - q_i = 0`. -/
def coef [NeZero m] (sv : SV m) (g : Fin p → RT m) (i : Fin m) : LV m p → SignType
  | .inl (.inl l) => if l = i + 1 then -(sv i) else 0
  | .inl (.inr l) => if l = i then 1 else 0
  | .inr k => -((g k).2 i)

/-- The constant `-q_i` of `E_i` for `q = q^{(j)}`. -/
def qc (j i : Fin m) : SignType := if i = j then 1 else -1

/-- One closure step. -/
def bstep [NeZero m] (sv : SV m) (g : Fin p → RT m) (τ : Fin m → Tau) (sg : Fin p → Bool)
    (B : Finset (LV m p)) : Finset (LV m p) :=
  B ∪ Finset.univ.filter (fun v => ∃ i : Fin m, live τ sg v = true ∧ coef sv g i v ≠ 0 ∧
    ∀ v', live τ sg v' = true → coef sv g i v' = - coef sv g i v → v' ∈ B)

def bclos [NeZero m] (sv : SV m) (g : Fin p → RT m) (τ : Fin m → Tau) (sg : Fin p → Bool) :
    ℕ → Finset (LV m p)
  | 0 => Finset.univ.filter (fun v => live τ sg v = false)
  | n + 1 => bstep sv g τ sg (bclos sv g τ sg n)

/-- A branch satisfies (P1)–(P5). -/
def BranchOK [NeZero m] (sv : SV m) (g : Fin p → RT m) (j : Fin m) (τ : Fin m → Tau)
    (sg : Fin p → Bool) : Prop :=
  (∃ k, sg k = true) ∧
  τ j = .z ∧
  (∃ i, i ≠ j ∧ sv i = 1 ∧ τ (i + 1) = .w) ∧
  (∀ i, ¬ ((∀ v, live τ sg v = true → coef sv g i v ≠ -1) ∧ qc j i ≠ -1 ∧
      ((∃ v, live τ sg v = true ∧ coef sv g i v = 1) ∨ qc j i = 1))) ∧
  (∀ i, ¬ ((∀ v, live τ sg v = true → coef sv g i v ≠ 1) ∧ qc j i ≠ 1 ∧
      ((∃ v, live τ sg v = true ∧ coef sv g i v = -1) ∨ qc j i = -1))) ∧
  (∃ k i, sg k = true ∧ (g k).1 i = -1 ∧ (.inl (.inl i)) ∉ bclos sv g τ sg (2 * m + p)) ∧
  (∃ k i, sg k = true ∧ sv i * (g k).1 (i + 1) = -1 ∧
      (.inl (.inr i)) ∉ bclos sv g τ sg (2 * m + p))

instance [NeZero m] (sv : SV m) (g : Fin p → RT m) (j : Fin m) (τ : Fin m → Tau) (sg : Fin p → Bool) :
    Decidable (BranchOK sv g j τ sg) := by
  unfold BranchOK
  refine instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance) (dq := instDecidableAnd (dp := inferInstance) (dq := inferInstance))))))

/-- Lemma 7.4 excludes `g` at the positive arc `j`. -/
def L4Dead [NeZero m] (sv : SV m) (g : Fin p → RT m) (j : Fin m) : Prop :=
  ∀ τ ∈ allFuns [Tau.z, Tau.w, Tau.o] m, ∀ sg ∈ allFuns [true, false] p, ¬ BranchOK sv g j τ sg

instance [NeZero m] (sv : SV m) (g : Fin p → RT m) (j : Fin m) : Decidable (L4Dead sv g j) := by
  unfold L4Dead; infer_instance

/-! ### Deletion rules -/

/-- The pair `(k, Z)` with `c_Z = 0` has `d_{kZ} = 0` by the order-3 minors on `{i, Z, k}` in `M`
and in `M^α` (both signs of `d_{kZ}` refuted). -/
def SettledA [NeZero m] (sv : SV m) (k Z : RT m) : Prop :=
  ∀ σ ∈ [(1 : SignType), -1], ∃ i : Fin m,
    (k.1 i = 0 ∧ k.2 i * Z.1 i * σ = -1) ∨
    (k.1 (i + 1 + 1) = 0 ∧ -(sv i * sv (i + 1)) * k.2 i * Z.1 (i + 1 + 1) * σ = -1)

instance [NeZero m] (sv : SV m) (k Z : RT m) : Decidable (SettledA sv k Z) := by
  unfold SettledA; infer_instance

/-- Definition 6.4 (settled pairs), with the window in place of `u - 1`. -/
def SettledB [NeZero m] (sv : SV m) (k Z : RT m) : Prop :=
  (∃ j, k.2 j ≠ 0 ∧ sv (j - 1) * Z.1 (j - 1) * Z.1 j = 1) ∧
  ((∀ i, k.1 i = 0) ∨ ∃ u x, k.2 u ≠ 0 ∧ Z.1 x ≠ 0 ∧ ¬ (x = u ∨ x = u + 1 ∨ x = u + 1 + 1))

instance [NeZero m] (sv : SV m) (k Z : RT m) : Decidable (SettledB sv k Z) := by
  unfold SettledB; infer_instance

def isZ (rt : RT m) : Prop := ∀ i, rt.2 i = 0

instance (rt : RT m) : Decidable (isZ rt) := by unfold isZ; infer_instance

/-- Theorem 6.5: deletion of the zero columns. -/
def CoverZ [NeZero m] (sv : SV m) (g : Fin p → RT m) : Prop :=
  (∃ Z, isZ (g Z)) ∧ ∀ k Z, isZ (g Z) → ¬ isZ (g k) → SettledA sv (g k) (g Z) ∨ SettledB sv (g k) (g Z)

instance [NeZero m] (sv : SV m) (g : Fin p → RT m) : Decidable (CoverZ sv g) := by
  unfold CoverZ; infer_instance

/-- The two remaining patterns (`s = F`, `p = 3`): rows `W` (`r_W = 0`, `c_W` full of one sign),
`Z₁` (`r = c = 0`) and `Z₂` (`c = 0`, `r < 0` entrywise). -/
def Special [NeZero m] (sv : SV m) (g : Fin p → RT m) : Prop :=
  (∀ i, sv i = 1) ∧ ∃ W Z1 Z2 : Fin p, W ≠ Z1 ∧ W ≠ Z2 ∧ Z1 ≠ Z2 ∧ (∀ k, k = W ∨ k = Z1 ∨ k = Z2) ∧
    (∀ i, (g W).1 i = 0) ∧ ((∀ i, (g W).2 i = 1) ∨ (∀ i, (g W).2 i = -1)) ∧
    (∀ i, (g Z1).1 i = 0) ∧ isZ (g Z1) ∧ (∀ i, (g Z2).1 i = -1) ∧ isZ (g Z2) ∧
    SettledA sv (g W) (g Z2)

instance [NeZero m] (sv : SV m) (g : Fin p → RT m) : Decidable (Special sv g) := by
  unfold Special; infer_instance

/-! ### The checker -/

def Killed [NeZero m] (sv : SV m) (g : Fin p → RT m) : Prop :=
  ¬ ChainOK sv g ∨ ¬ ChainOK (dualSV sv) (fun k => dualRT sv (g k)) ∨
  CoverZ sv g ∨ Special sv g ∨ (∃ j, sv j = 1 ∧ L4Dead sv g j)

instance [NeZero m] (sv : SV m) (g : Fin p → RT m) : Decidable (Killed sv g) := by
  unfold Killed
  exact instDecidableOr (dp := inferInstance) (dq := instDecidableOr (dp := inferInstance)
    (dq := instDecidableOr (dp := inferInstance) (dq := instDecidableOr (dp := inferInstance)
    (dq := inferInstance))))

/-- Sign vectors of frames. -/
def ValidS [NeZero m] (sv : SV m) : Prop := (∀ i, sv i = 1 ∨ sv i = -1) ∧ ArcsOK sv

instance [NeZero m] (sv : SV m) : Decidable (ValidS sv) := by unfold ValidS; infer_instance

/-! ### Fast evaluation

The chain conditions are precomputed per row type, as a feature array. -/

def featIdx (m : ℕ) : ℕ → ℕ → ℕ → ℕ := fun c a b => c * (m * m) + a * m + b

/-- Features of a row type: `Peel`, `Brk`, `CutN`, `CutP` in `M` (codes 0–3) and in the dual
(codes 4–7); `Peel`, `Brk` use `a = 0`. -/
def featF [NeZero m] (sv : SV m) (rt : RT m) (c : ℕ) (a b : Fin m) : Bool :=
  match c with
  | 0 => decide (Peel sv rt b)
  | 1 => decide (Brk sv rt b)
  | 2 => decide (CutN sv rt a b)
  | 3 => decide (CutP sv rt a b)
  | 4 => decide (Peel (dualSV sv) (dualRT sv rt) b)
  | 5 => decide (Brk (dualSV sv) (dualRT sv rt) b)
  | 6 => decide (CutN (dualSV sv) (dualRT sv rt) a b)
  | _ => decide (CutP (dualSV sv) (dualRT sv rt) a b)

def feats [NeZero m] (sv : SV m) (rt : RT m) : Array Bool :=
  Array.ofFn (n := 8 * (m * m)) fun x =>
    featF sv rt (x.val / (m * m)) ⟨x.val % (m * m) / m, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by
      have := NeZero.pos m; positivity))⟩ ⟨x.val % m, Nat.mod_lt _ (NeZero.pos m)⟩

def getF [NeZero m] (f : Array Bool) (c : ℕ) (a b : Fin m) : Bool := f.getD (featIdx m c a b) false

def chainFast [NeZero m] (sv : SV m) (off : ℕ) (pos : List (Fin m)) (cps : List (Fin m × Fin m))
    (fs : Fin p → Array Bool) : Bool :=
  pos.all (fun j => (List.finRange p).any fun k => getF (fs k) off 0 j) &&
  pos.all (fun j => (List.finRange p).any fun k => getF (fs k) (off + 1) 0 j) &&
  cps.all (fun ab => (List.finRange p).any (fun k => getF (fs k) (off + 2) ab.1 ab.2) &&
    (List.finRange p).any (fun k => getF (fs k) (off + 3) ab.1 ab.2))

/-- Monotone index tuples. -/
def monoTuples (N : ℕ) : (p : ℕ) → ℕ → List (Fin p → ℕ)
  | 0, _ => [Fin.elim0]
  | p + 1, lo => (List.range' lo (N - lo)).flatMap fun a =>
      (monoTuples N p a).map fun f => Fin.cons a f

def checkS [NeZero m] (p : ℕ) (sv : SV m) : Bool :=
  let ts := (types sv).toArray
  let fa := ts.map (feats sv)
  let pos := (List.finRange m).filter (fun j => sv j = 1)
  let dpos := (List.finRange m).filter (fun j => dualSV sv j = 1)
  let cps := ((List.finRange m).flatMap fun a => (List.finRange m).map fun b => (a, b)).filter
    (fun ab => decide (CutPair sv ab.1 ab.2))
  let dcps := ((List.finRange m).flatMap fun a => (List.finRange m).map fun b => (a, b)).filter
    (fun ab => decide (CutPair (dualSV sv) ab.1 ab.2))
  (monoTuples ts.size p 0).all fun ix =>
    let g : Fin p → RT m := fun k => ts.getD (ix k) (fun _ => 0, fun _ => 0)
    let fs : Fin p → Array Bool := fun k => fa.getD (ix k) #[]
    !chainFast sv 0 pos cps fs || !chainFast sv 4 dpos dcps fs || decide (Killed sv g)

def checkAll (m p : ℕ) [NeZero m] : Bool :=
  (allFuns [1, -1] m).all fun sv => !decide (ValidS sv) || checkS p sv

end Stone
