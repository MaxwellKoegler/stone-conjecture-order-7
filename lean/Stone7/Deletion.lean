/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Block deletion (Lemma 6.1) and its use under the induction hypothesis.
-/
import Stone7.L4Sound

open scoped Matrix symmDiff
open Sum

namespace Stone

/-- Stone's conjecture below order `n`. -/
def StoneBelow (n : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι < n → ∀ A : Mat ι, E0f A → Q0 A → P0 A

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem mulVec_split (A : Mat ι) (T : Finset ι) (z : Vec ι) (i : ι) :
    (A *ᵥ z) i = ∑ j ∈ T, A i j * z j + ∑ j ∈ Tᶜ, A i j * z j := by
  simp only [Matrix.mulVec, dotProduct]; exact sum_split T _

theorem sum_ext0' (T : Finset ι) (f : ι → ℝ) (x : T → ℝ) :
    ∑ j : ι, f j * ext0 T x j = ∑ j ∈ T, f j * ext0 T x j := by
  rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => by simp [ext0, hj])]

/-- Restriction of a solution that vanishes off `T`. -/
theorem sol_restrict {A : Mat ι} {T : Finset ι} {q : Vec ι} {z : Vec ι} (hz : Sol A q z)
    (h0 : ∀ i ∉ T, z i = 0) (hA : ∀ i ∈ T, (A *ᵥ z) i = ∑ j ∈ T, A i j * z j) :
    Sol (psub A T) (fun i => q i) (fun i => z i) := by
  have hext : ext0 T (fun i : T => z i) = z := by
    funext i; by_cases h : i ∈ T
    · simp [ext0, h]
    · simp [ext0, h, h0 i h]
  have key : ∀ i : T, (psub A T *ᵥ fun i : T => z i) i + q i = (A *ᵥ z + q) i := by
    intro i; rw [psub_mulVec, hext]; rfl
  refine ⟨fun i => hz.z_nn _, fun i => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply]; rw [key]; exact hz.w_nn _
  · simp only [Pi.add_apply]; rw [key]; exact hz.2.2 _

/-- Lemma 6.1(a) (DEL): if `A_{S, Sᶜ} ≥ 0` then `A_{Sᶜ}` is `Q₀` (here `T = Sᶜ`). -/
theorem Q0_del {A : Mat ι} (hE : E0f A) (hQ : Q0 A) (T : Finset ι)
    (hpos : ∀ i ∉ T, ∀ j ∈ T, 0 ≤ A i j) : Q0 (psub A T) := by
  rintro q' ⟨z', hz', hw'⟩
  let q : Vec ι := fun i => if h : i ∈ T then q' ⟨i, h⟩ else 1
  have hfeas : ∃ z, NN z ∧ NN (A *ᵥ z + q) := by
    refine ⟨ext0 T z', ext0_nn hz', fun i => ?_⟩
    by_cases hi : i ∈ T
    · have := hw' ⟨i, hi⟩
      simp only [Pi.add_apply, psub_mulVec] at this
      simp only [Pi.add_apply, q, dif_pos hi]; exact this
    · simp only [Pi.add_apply, q, dif_neg hi, Matrix.mulVec, dotProduct]
      rw [sum_ext0']
      have : 0 ≤ ∑ j ∈ T, A i j * ext0 T z' j :=
        Finset.sum_nonneg (fun j hj => mul_nonneg (hpos i hi j hj) (ext0_nn hz' j))
      linarith
  obtain ⟨z, hz⟩ := hQ q hfeas
  have hsol : Sol A q z := hz
  have h0 : ∀ i ∉ T, z i = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨i0, hi0, hzi0⟩ := hne
    have hET := E0_of_E0f (E0f_psub hE Tᶜ)
    let x : Vec (Tᶜ : Finset ι) := fun i => z i
    obtain ⟨i, hi, hMi⟩ := hET x (fun i => hsol.z_nn _) (by
      intro h; apply hzi0; simpa [x] using congrFun h ⟨i0, Finset.mem_compl.mpr hi0⟩)
    have hw := hsol.w_zero hi
    have hiT : (i : ι) ∉ T := Finset.mem_compl.mp i.2
    rw [psub_mulVec] at hMi
    have hext : ∀ j, ext0 Tᶜ x j = if j ∈ T then 0 else z j := by
      intro j; by_cases hj : j ∈ T
      · simp [ext0, hj]
      · simp [ext0, hj, x]
    have e1 : (A *ᵥ z) i = (A *ᵥ ext0 Tᶜ x) i + ∑ j ∈ T, A i j * z j := by
      rw [mulVec_split A T z, mulVec_split A T (ext0 Tᶜ x)]
      have : ∑ j ∈ T, A i j * ext0 Tᶜ x j = 0 :=
        Finset.sum_eq_zero (fun j hj => by rw [hext, if_pos hj, mul_zero])
      rw [this, zero_add, add_comm]
      congr 1
      exact Finset.sum_congr rfl (fun j hj => by rw [hext, if_neg (Finset.mem_compl.mp hj)])
    have e2 : 0 ≤ ∑ j ∈ T, A i j * z j :=
      Finset.sum_nonneg (fun j hj => mul_nonneg (hpos i hiT j hj) (hsol.z_nn j))
    simp only [Pi.add_apply, q, dif_neg hiT] at hw
    linarith
  have hA : ∀ i ∈ T, (A *ᵥ z) i = ∑ j ∈ T, A i j * z j := by
    intro i _
    rw [mulVec_split A T z]
    have : ∑ j ∈ Tᶜ, A i j * z j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [h0 j (Finset.mem_compl.mp hj), mul_zero])
    rw [this, add_zero]
  have := sol_restrict hsol h0 hA
  have hq : (fun i : T => q i) = q' := by funext i; simp [q, i.2]
  rw [hq] at this
  exact ⟨_, this⟩

/-- Lemma 6.1(b) (DEL0): if `A_{Sᶜ, S} = 0` then `A_{Sᶜ}` is `Q₀` (here `T = Sᶜ`). -/
theorem Q0_del0 {A : Mat ι} (hQ : Q0 A) (T : Finset ι) (hzero : ∀ i ∈ T, ∀ j ∉ T, A i j = 0) :
    Q0 (psub A T) := by
  rintro q' ⟨z', hz', hw'⟩
  set Λ := ∑ i, |(A *ᵥ ext0 T z') i|
  let q : Vec ι := fun i => if h : i ∈ T then q' ⟨i, h⟩ else Λ
  have hfeas : ∃ z, NN z ∧ NN (A *ᵥ z + q) := by
    refine ⟨ext0 T z', ext0_nn hz', fun i => ?_⟩
    by_cases hi : i ∈ T
    · have := hw' ⟨i, hi⟩
      simp only [Pi.add_apply, psub_mulVec] at this
      simp only [Pi.add_apply, q, dif_pos hi]; exact this
    · simp only [Pi.add_apply, q, dif_neg hi]
      have h1 : |(A *ᵥ ext0 T z') i| ≤ Λ :=
        Finset.single_le_sum (f := fun i => |(A *ᵥ ext0 T z') i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)
      have := neg_abs_le ((A *ᵥ ext0 T z') i)
      linarith
  obtain ⟨z, hz⟩ := hQ q hfeas
  have hsol : Sol A q z := hz
  -- restrict to `T`
  let zT : Vec ι := fun i => if i ∈ T then z i else 0
  have hA : ∀ i ∈ T, (A *ᵥ z) i = ∑ j ∈ T, A i j * z j := by
    intro i hi
    rw [mulVec_split A T z]
    have : ∑ j ∈ Tᶜ, A i j * z j = 0 :=
      Finset.sum_eq_zero (fun j hj => by rw [hzero i hi j (Finset.mem_compl.mp hj), zero_mul])
    rw [this, add_zero]
  have hsolT : Sol (psub A T) (fun i => q i) (fun i => z i) := by
    have key : ∀ i : T, (psub A T *ᵥ fun i : T => z i) i + q i = (A *ᵥ z + q) i := by
      intro i
      rw [psub_mulVec]
      simp only [Pi.add_apply]
      congr 1
      rw [hA i i.2, Matrix.mulVec, dotProduct, sum_ext0']
      exact Finset.sum_congr rfl (fun j hj => by simp [ext0, hj])
    refine ⟨fun i => hsol.z_nn _, fun i => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply]; rw [key]; exact hsol.w_nn _
    · simp only [Pi.add_apply]; rw [key]; exact hsol.2.2 _
  have hq : (fun i : T => q i) = q' := by funext i; simp [q, i.2]
  rw [hq] at hsolT
  exact ⟨_, hsolT⟩

/-- The consequence of Lemma 6.1: under the induction hypothesis, a proper principal submatrix
in `E₀ᶠ ∩ Q₀` containing a negative principal minor is impossible. -/
theorem del_contra (IH : StoneBelow (Fintype.card ι)) {A : Mat ι} (hE : E0f A) (T : Finset ι)
    (hT : T ≠ Finset.univ) (hQT : Q0 (psub A T)) {U : Finset ι} (hUT : U ⊆ T) (hneg : minor A U < 0) :
    False := by
  have hcard : Fintype.card T < Fintype.card ι := by
    rw [Fintype.card_coe, ← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hT)
  have hP := IH T hcard (psub A T) (E0f_psub hE T) hQT (U.subtype (· ∈ T))
  have e := minor_map A (Function.Embedding.subtype (· ∈ T)) (U.subtype (· ∈ T))
  have : (U.subtype (· ∈ T)).map (Function.Embedding.subtype (· ∈ T)) = U := by
    rw [Finset.subtype_map, Finset.filter_true_of_mem hUT]
  rw [this] at e
  have hP' : 0 ≤ minor A U := by rw [e]; exact hP
  linarith

theorem det4 (x : Fin 4 → Fin 4 → ℝ) : (Matrix.of x).det =
   x 0 0 * (x 1 1 * x 2 2 * x 3 3 - x 1 1 * x 2 3 * x 3 2 - x 1 2 * x 2 1 * x 3 3 + x 1 2 * x 2 3 * x 3 1 + x 1 3 * x 2 1 * x 3 2 - x 1 3 * x 2 2 * x 3 1)
 - x 0 1 * (x 1 0 * x 2 2 * x 3 3 - x 1 0 * x 2 3 * x 3 2 - x 1 2 * x 2 0 * x 3 3 + x 1 2 * x 2 3 * x 3 0 + x 1 3 * x 2 0 * x 3 2 - x 1 3 * x 2 2 * x 3 0)
 + x 0 2 * (x 1 0 * x 2 1 * x 3 3 - x 1 0 * x 2 3 * x 3 1 - x 1 1 * x 2 0 * x 3 3 + x 1 1 * x 2 3 * x 3 0 + x 1 3 * x 2 0 * x 3 1 - x 1 3 * x 2 1 * x 3 0)
 - x 0 3 * (x 1 0 * x 2 1 * x 3 2 - x 1 0 * x 2 2 * x 3 1 - x 1 1 * x 2 0 * x 3 2 + x 1 1 * x 2 2 * x 3 0 + x 1 2 * x 2 0 * x 3 1 - x 1 2 * x 2 1 * x 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem minor_four (A : Mat ι) {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    minor A {a, b, c, d} = (Matrix.of fun i j => A (![a, b, c, d] i) (![a, b, c, d] j)).det := by
  have inj : Function.Injective ![a, b, c, d] := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have : ({a, b, c, d} : Finset ι) = Finset.univ.map ⟨![a, b, c, d], inj⟩ := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  rw [this, minor_image_fin]; rfl

/-! ### Deletion in frames -/

section FrameDel

open Fin.CommRing

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

def inrE (κ : Type) (m : ℕ) : κ ↪ (Fin m ⊕ κ) := ⟨inr, inr_injective⟩

/-- (DEL0) in a frame: zero columns `S ⊆ K`, coupled to `K \ S` only through zero entries. -/
theorem frame_del0 (IH : StoneBelow (Fintype.card (Fin m ⊕ κ))) (F : IsFrame M s) (S : Finset κ)
    (hS : S.Nonempty) (hC : ∀ i, ∀ Z ∈ S, M (inl i) (inr Z) = 0)
    (hD : ∀ k ∉ S, ∀ Z ∈ S, M (inr k) (inr Z) = 0) : False := by
  set T := (S.map (inrE κ m))ᶜ
  have memT : ∀ x, x ∈ T ↔ ∀ Z ∈ S, x ≠ inr Z := by
    intro x; simp only [T, inrE, Finset.mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact forall₂_congr fun _ _ => ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  apply del_contra IH F.e0f T ?_ ?_ (U := alp m κ) ?_ (by rw [F.hdet]; norm_num)
  · obtain ⟨Z, hZ⟩ := hS
    intro h; have := (memT (inr Z)).mp (h ▸ Finset.mem_univ _) Z hZ; exact this rfl
  · apply Q0_del0 F.q0 T
    intro x hx y hy
    rw [memT] at hx; simp only [memT, not_forall, not_not] at hy
    obtain ⟨Z, hZ, rfl⟩ := hy
    rcases x with i | k
    · exact hC i Z hZ
    · exact hD k (fun hk => hx k hk rfl) Z hZ
  · intro x hx; rw [memT]; intro Z _ h; subst h; exact inr_not_mem_alp _ hx

/-- (DEL) in a frame: rows `S ⊆ K` that are nonnegative outside `S`. -/
theorem frame_del (IH : StoneBelow (Fintype.card (Fin m ⊕ κ))) (F : IsFrame M s) (S : Finset κ)
    (hS : S.Nonempty) (hR : ∀ Z ∈ S, ∀ i, 0 ≤ M (inr Z) (inl i))
    (hD : ∀ Z ∈ S, ∀ k ∉ S, 0 ≤ M (inr Z) (inr k)) : False := by
  set T := (S.map (inrE κ m))ᶜ
  have memT : ∀ x, x ∈ T ↔ ∀ Z ∈ S, x ≠ inr Z := by
    intro x; simp only [T, inrE, Finset.mem_compl, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]; exact forall₂_congr fun _ _ => ⟨fun h e => h e.symm, fun h e => h e.symm⟩
  apply del_contra IH F.e0f T ?_ ?_ (U := alp m κ) ?_ (by rw [F.hdet]; norm_num)
  · obtain ⟨Z, hZ⟩ := hS
    intro h; have := (memT (inr Z)).mp (h ▸ Finset.mem_univ _) Z hZ; exact this rfl
  · apply Q0_del F.e0f F.q0 T
    intro x hx y hy
    simp only [memT, not_forall, not_not] at hx
    rw [memT] at hy
    obtain ⟨Z, hZ, rfl⟩ := hx
    rcases y with i | k
    · exact hR Z hZ i
    · exact hD Z hZ k (fun hk => hy k hk rfl)
  · intro x hx; rw [memT]; intro Z _ h; subst h; exact inr_not_mem_alp _ hx

theorem neg_of_sign {x : ℝ} (h : SignType.sign x = -1) : x < 0 := sign_eq_neg_one_iff.mp h

/-- Settled pairs, version A: the order-3 minors on `{i, Z, k}` in `M` and in `M^α`. -/
theorem settledA_zero (F : IsFrame M s) {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1)
    (hs : ∀ i, s i = (sv i : ℝ)) {k Z : κ} (hkZ : k ≠ Z) (hZ : ∀ i, M (inl i) (inr Z) = 0)
    (h : SettledA sv (rtOf M k) (rtOf M Z)) : M (inr k) (inr Z) = 0 := by
  have hm4 := F.four_le
  by_contra hd
  have hσ : SignType.sign (M (inr k) (inr Z)) ∈ [(1 : SignType), -1] := by
    rcases lt_or_gt_of_ne hd with h' | h'
    · rw [sign_neg h']; simp
    · rw [sign_pos h']; simp
  obtain ⟨i, hi | hi⟩ := h _ hσ
  · obtain ⟨h0, hneg⟩ := hi
    simp only [rtOf] at h0 hneg
    rw [sign_eq_zero_iff] at h0
    rw [← sign_mul, ← sign_mul] at hneg
    have hlt := neg_of_sign hneg
    have hmin := F1_self F.f1 {inl i, inr Z, inr k} (by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simpa using hkZ.symm)]; omega)
    rw [minor_three _ (by simp) (by simp) (by simpa using hkZ.symm)] at hmin
    rw [F.hB i i, if_neg (fin_add_one_ne F.two_le i).symm, hZ i, h0] at hmin
    nlinarith
  · obtain ⟨h0, hneg⟩ := hi
    simp only [rtOf] at h0 hneg
    rw [sign_eq_zero_iff] at h0
    have e : -(sv i * sv (i + 1)) * SignType.sign (M (inl i) (inr k)) *
        SignType.sign (M (inr Z) (inl (i + 1 + 1))) * SignType.sign (M (inr k) (inr Z)) =
        SignType.sign ((-(s i) * M (inl i) (inr k)) * (s (i + 1) * M (inr Z) (inl (i + 1 + 1))) *
          M (inr k) (inr Z)) := by
      simp only [sign_mul, Left.sign_neg, sign_s hsv hs]
      generalize sv i = a; generalize sv (i + 1) = b
      generalize SignType.sign (M (inl i) (inr k)) = c
      generalize SignType.sign (M (inr Z) (inl (i + 1 + 1))) = d
      generalize SignType.sign (M (inr k) (inr Z)) = f
      revert a b c d f; decide
    rw [e] at hneg
    have hlt := neg_of_sign hneg
    have hFA : F1 (Mal M s) m := F1_pivot F.pivot_alp F.f1
    have hmin := F1_self hFA {inl (i + 1), inr Z, inr k} (by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simpa using hkZ.symm)]; omega)
    rw [minor_three _ (by simp) (by simp) (by simpa using hkZ.symm)] at hmin
    simp only [Mal, add_sub_cancel_right, hZ, mul_zero, neg_zero, h0, Finset.sum_const_zero,
      sub_zero] at hmin
    rw [if_neg (fin_add_one_ne F.two_le (i + 1)).symm] at hmin
    nlinarith

theorem sub_one_ne_add_one (hm : 3 ≤ m) (j : Fin m) : j - 1 ≠ j + 1 := by
  intro h
  have h2 : ((2 : ℕ) : Fin m) = 0 := by
    have : (j + 1) - (j - 1) = 0 := by rw [h]; ring
    rw [show (j + 1) - (j - 1) = ((2 : ℕ) : Fin m) by push_cast; ring] at this; exact this
  have := natCast_eq_zero_of_lt (by omega : 2 < m) h2
  omega

/-- Settled pairs, version B (Definition 6.4): Lemmas 6.2 (GP) and 6.3 (DIAG). -/
theorem settledB_zero (F : IsFrame M s) {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1)
    (hs : ∀ i, s i = (sv i : ℝ)) {k Z : κ} (hkZ : k ≠ Z) (hZ : ∀ i, M (inl i) (inr Z) = 0)
    (h : SettledB sv (rtOf M k) (rtOf M Z)) : M (inr k) (inr Z) = 0 := by
  have hm4 := F.four_le
  by_contra hd
  obtain ⟨⟨j, hcj, hsj⟩, hcase⟩ := h
  simp only [rtOf] at hcj hsj hcase
  rw [Ne, sign_eq_zero_iff] at hcj
  rw [← sign_s hsv hs, ← sign_mul, ← sign_mul] at hsj
  have hsj' := sign_eq_one_iff.mp hsj
  have hrZj : M (inr Z) (inl j) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsj'; exact lt_irrefl _ hsj'
  have hdZZ : 0 ≤ M (inr Z) (inr Z) := by
    have := F1_self F.f1 {inr Z} (by simp; omega); rwa [minor_one] at this
  by_cases hA : (∀ i, M (inr k) (inl i) = 0) ∨ M (inr Z) (inr Z) = 0
  · -- Lemma 6.3 (DIAG), via the principal minor identity
    have hprod : M (inr k) (inl j) * M (inr Z) (inr Z) = 0 ∧
        M (inr k) (inl (j - 1)) * M (inr Z) (inr Z) = 0 := by
      rcases hA with h | h <;> simp [h]
    set S : Finset (Fin m ⊕ κ) := {inl j, inr k, inr Z}
    have hS : minor M S = M (inl j) (inr k) * M (inr k) (inr Z) * M (inr Z) (inl j) := by
      rw [minor_three _ (by simp) (by simp) (by simpa using hkZ)]
      rw [F.hB j j, if_neg (fin_add_one_ne F.two_le j).symm, hZ j]
      linear_combination (-(M (inl j) (inr k))) * hprod.1
    have hSne : minor M S ≠ 0 := by rw [hS]; exact mul_ne_zero (mul_ne_zero hcj hd) hrZj
    have p := ppt_spec M S hSne
    have hX := F1_self (F1_pivot p F.f1) {inl (j - 1)} (by simp; omega)
    have hpm := pivot_minor p {inl (j - 1)}
    have hjj : j - 1 ≠ j := by
      intro h; have := fin_add_one_ne F.two_le (j - 1); rw [sub_add_cancel] at this; exact this h.symm
    have hnot : (inl (j - 1) : Fin m ⊕ κ) ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, inl.injEq, reduceCtorEq, or_false]
      exact hjj
    have e : S ∆ {inl (j - 1)} = {inl (j - 1), inl j, inr k, inr Z} := by
      rw [Disjoint.symmDiff_eq_sup (Finset.disjoint_singleton_right.mpr hnot), Finset.sup_eq_union,
        Finset.union_comm, ← Finset.insert_eq]
    rw [e, minor_four _ (by simpa using hjj) (by simp) (by simp) (by simp) (by simp)
      (by simpa using hkZ), det4] at hpm
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hpm
    have h1 : M (inl (j - 1)) (inl (j - 1)) = 0 := by
      rw [F.hB, if_neg (fin_add_one_ne F.two_le _).symm]
    have h2 : M (inl (j - 1)) (inl j) = s (j - 1) := by rw [F.hB, if_pos (by ring)]
    have h3 : M (inl j) (inl (j - 1)) = 0 := by
      rw [F.hB, if_neg (sub_one_ne_add_one (by omega) j)]
    have h4 : M (inl j) (inl j) = 0 := by rw [F.hB, if_neg (fin_add_one_ne F.two_le _).symm]
    rw [h1, h2, h3, h4, hZ, hZ, hS] at hpm
    set mX := minor (ppt M S) {inl (j - 1)}
    set c := M (inl j) (inr k)
    set d := M (inr k) (inr Z)
    set r := M (inr Z) (inl j)
    set r' := M (inr Z) (inl (j - 1))
    have key : mX * (c * d * r) = -(c * d) * (s (j - 1) * r') := by
      linear_combination hpm + c * s (j - 1) * hprod.2
    have hcd2 : 0 < (c * d) ^ 2 := by positivity
    have h5 : mX * (c * d * r) ^ 2 = -((c * d) ^ 2 * (s (j - 1) * r' * r)) := by
      linear_combination (c * d * r) * key
    have : 0 ≤ mX * (c * d * r) ^ 2 := mul_nonneg hX (sq_nonneg _)
    have : 0 < (c * d) ^ 2 * (s (j - 1) * r' * r) := mul_pos hcd2 hsj'
    linarith
  · -- Lemma 6.2 (GP): pivot on `{Z}`
    push_neg at hA
    obtain ⟨⟨i0, hi0⟩, hdZ⟩ := hA
    have hdpos : 0 < M (inr Z) (inr Z) := lt_of_le_of_ne hdZZ (Ne.symm hdZ)
    obtain ⟨u, x, hcu, hrx, hwin⟩ := hcase.resolve_left (by
      intro h0; apply hi0; have := h0 i0; rwa [sign_eq_zero_iff] at this)
    rw [Ne, sign_eq_zero_iff] at hcu hrx
    set dZ := M (inr Z) (inr Z)
    let G : Mat (Fin m ⊕ κ) := fun a b => if a = inr Z ∧ b = inr Z then 1 / dZ else 0
    have hG : GInv M G {inr Z} := by
      constructor <;> intro a ha b hb <;> simp only [Finset.mem_singleton] at ha hb <;> subst ha hb <;>
        simp [G, Finset.sum_singleton, dZ, hdpos.ne']
    have p := blockPPT_pivot hG
    have hent : ∀ a b, a ≠ inr Z → b ≠ inr Z →
        blockPPT M G {inr Z} a b = M a b - M a (inr Z) * (1 / dZ) * M (inr Z) b := by
      intro a b ha hb
      simp [blockPPT, ha, hb, G, Finset.sum_singleton]
    have FX : IsFrame (blockPPT M G {inr Z}) s := F.of_pivot p (fun a b => by
      rw [hent _ _ (by simp) (by simp), hZ]; ring)
    have hrkx : M (inr k) (inl x) = 0 := by
      by_contra h'; exact hwin (window F hm4 hcu h')
    have hX1 : blockPPT M G {inr Z} (inl u) (inr k) ≠ 0 := by
      rw [hent _ _ (by simp) (by simpa using hkZ), hZ]; simpa using hcu
    have hX2 : blockPPT M G {inr Z} (inr k) (inl x) = 0 := by
      by_contra h'; exact hwin (window FX hm4 hX1 h')
    rw [hent _ _ (by simpa using hkZ) (by simp), hrkx] at hX2
    have : M (inr k) (inr Z) * M (inr Z) (inl x) / dZ = 0 := by linear_combination -hX2
    rcases div_eq_zero_iff.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact hd h''
      · exact hrx h''
    · exact hdZ h'

/-- Theorem 6.5: deletion of the zero columns, with settled pairs of either version. -/
theorem coverZ_false (IH : StoneBelow (Fintype.card (Fin m ⊕ κ))) (F : IsFrame M s) {sv : SV m}
    (hsv : ∀ i, sv i = 1 ∨ sv i = -1) (hs : ∀ i, s i = (sv i : ℝ)) {p : ℕ} (e : Fin p ≃ κ)
    (h : CoverZ sv (fun i => rtOf M (e i))) : False := by
  classical
  obtain ⟨⟨Z0, hZ0⟩, hcov⟩ := h
  have hzero : ∀ Z, isZ (rtOf M (e Z)) → ∀ i, M (inl i) (inr (e Z)) = 0 := by
    intro Z hZ i; have := hZ i; simp only [rtOf] at this; rwa [sign_eq_zero_iff] at this
  set S := (Finset.univ.filter (fun Z => isZ (rtOf M (e Z)))).map e.toEmbedding
  have memS : ∀ x, x ∈ S ↔ isZ (rtOf M x) := by
    intro x; simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨Z, hZ, rfl⟩; exact hZ
    · intro hx; exact ⟨e.symm x, by simpa using hx, by simp⟩
  apply frame_del0 IH F S ⟨e Z0, (memS _).mpr hZ0⟩
  · intro i Z hZ
    have := hzero (e.symm Z) (by simpa using (memS Z).mp hZ) i; simpa using this
  · intro k hk Z hZ
    have hZ' : isZ (rtOf M (e (e.symm Z))) := by simpa using (memS Z).mp hZ
    have hk' : ¬ isZ (rtOf M (e (e.symm k))) := by simpa [memS] using hk
    have hkZ : k ≠ Z := by rintro rfl; exact hk hZ
    have hC : ∀ i, M (inl i) (inr Z) = 0 := by
      intro i; have := hzero _ hZ' i; simpa using this
    rcases hcov (e.symm k) (e.symm Z) hZ' hk' with h | h
    · simp only [Equiv.apply_symm_apply] at h; exact settledA_zero F hsv hs hkZ hC h
    · simp only [Equiv.apply_symm_apply] at h; exact settledB_zero F hsv hs hkZ hC h

/-- The rank-one obstruction behind Proposition 7.10, in minor form. -/
theorem special_core (F : IsFrame M s) {W Z1 Z2 : κ} (h1 : W ≠ Z1) (h2 : W ≠ Z2) (h3 : Z1 ≠ Z2)
    (l : Fin m) (c1 : M (inl l) (inr Z1) = 0) (c2 : M (inl l) (inr Z2) = 0)
    (rW : M (inr W) (inl l) = 0) (r1 : M (inr Z1) (inl l) = 0) (dW2 : M (inr W) (inr Z2) = 0)
    (cW : M (inl l) (inr W) < 0) (r2 : M (inr Z2) (inl l) < 0) (dW1 : M (inr W) (inr Z1) < 0)
    (d12 : M (inr Z1) (inr Z2) < 0) (hD : 0 < minor M {inr W, inr Z1, inr Z2}) : False := by
  have hm4 := F.four_le
  set K : Finset (Fin m ⊕ κ) := {inr W, inr Z1, inr Z2}
  have p := ppt_spec M K hD.ne'
  have hX := F1_self (F1_pivot p F.f1) {inl l} (by simp; omega)
  have hpm := pivot_minor p {inl l}
  have hnot : (inl l : Fin m ⊕ κ) ∉ K := by simp [K]
  have e : K ∆ {inl l} = {inl l, inr W, inr Z1, inr Z2} := by
    rw [Disjoint.symmDiff_eq_sup (Finset.disjoint_singleton_right.mpr hnot), Finset.sup_eq_union,
      Finset.union_comm, ← Finset.insert_eq]
  rw [e, minor_four _ (by simp) (by simp) (by simp) (by simpa using h1) (by simpa using h2)
    (by simpa using h3), det4] at hpm
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hpm
  rw [F.hB l l, if_neg (fin_add_one_ne F.two_le l).symm, c1, c2, rW, r1, dW2] at hpm
  have : 0 ≤ minor (ppt M K) {inl l} * minor M K := mul_nonneg hX hD.le
  have h4 : 0 < M (inl l) (inr W) * M (inr Z2) (inl l) := mul_pos_of_neg_of_neg cW r2
  have h5 : 0 < M (inr W) (inr Z1) * M (inr Z1) (inr Z2) := mul_pos_of_neg_of_neg dW1 d12
  nlinarith

/-- Proposition 7.10 (the remaining patterns of form (A)), via `special_core` in `M` or in the
dual frame. -/
theorem special_false (IH : StoneBelow (Fintype.card (Fin m ⊕ κ))) (F : IsFrame M s) {sv : SV m}
    (hsv : ∀ i, sv i = 1 ∨ sv i = -1) (hs : ∀ i, s i = (sv i : ℝ)) {p : ℕ} (e : Fin p ≃ κ)
    (h : Special sv (fun i => rtOf M (e i))) : False := by
  have hm4 := F.four_le
  obtain ⟨hall, W, Z1, Z2, hW1, hW2, h12, hcov, hrW, hcW, hrZ1, hcZ1, hrZ2, hcZ2, hset⟩ := h
  simp only [rtOf, isZ, sign_eq_zero_iff] at hrW hcW hrZ1 hcZ1 hrZ2 hcZ2 hset
  have s1 : ∀ i, s i = 1 := fun i => by rw [hs, hall]; simp
  have r2 : ∀ i, M (inr (e Z2)) (inl i) < 0 := fun i => neg_of_sign (hrZ2 i)
  have eW1 : e W ≠ e Z1 := e.injective.ne hW1
  have eW2 : e W ≠ e Z2 := e.injective.ne hW2
  have e12 : e Z1 ≠ e Z2 := e.injective.ne h12
  have hcovk : ∀ k, k = e W ∨ k = e Z1 ∨ k = e Z2 := by
    intro k; rcases hcov (e.symm k) with h | h | h <;> [left; (right; left); (right; right)] <;>
      rw [← h, Equiv.apply_symm_apply]
  have dW2 : M (inr (e W)) (inr (e Z2)) = 0 :=
    settledA_zero F hsv hs eW2 hcZ2 (by simpa [rtOf] using hset)
  have dW1 : M (inr (e W)) (inr (e Z1)) < 0 := by
    by_contra h0; push_neg at h0
    apply frame_del IH F {e W} (by simp)
    · intro Z hZ i; rw [Finset.mem_singleton] at hZ; subst hZ; rw [hrW]
    · intro Z hZ k hk; rw [Finset.mem_singleton] at hZ hk; subst hZ
      rcases hcovk k with rfl | rfl | rfl
      · exact absurd rfl hk
      · exact h0
      · rw [dW2]
  have d12 : M (inr (e Z1)) (inr (e Z2)) < 0 := by
    by_contra h0; push_neg at h0
    apply frame_del IH F {e W, e Z1} (by simp)
    · intro Z hZ i; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl
      · rw [hrW]
      · rw [hrZ1]
    · intro Z hZ k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hZ hk
      rcases hcovk k with rfl | rfl | rfl
      · exact absurd rfl hk.1
      · exact absurd rfl hk.2
      · rcases hZ with rfl | rfl
        · rw [dW2]
        · exact h0
  set K : Finset (Fin m ⊕ κ) := {inr (e W), inr (e Z1), inr (e Z2)}
  have hK3 : K.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [eW1, eW2]), Finset.card_pair (by simpa using e12)]
  have hDnn : 0 ≤ minor M K := F1_self F.f1 K (by omega)
  set σ := -∑ i, s i * M (inr (e Z2)) (inl (i + 1)) * M (inl i) (inr (e W))
  have hMal : minor (Mal M s) K = minor M K +
      σ * M (inr (e W)) (inr (e Z1)) * M (inr (e Z1)) (inr (e Z2)) := by
    simp only [K]
    rw [minor_three _ (by simpa using eW1) (by simpa using eW2) (by simpa using e12),
      minor_three _ (by simpa using eW1) (by simpa using eW2) (by simpa using e12)]
    simp only [Mal, hrW, hrZ1, hcZ1, hcZ2, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, dW2]
    simp only [σ]; ring
  have hFA : F1 (Mal M s) m := F1_pivot F.pivot_alp F.f1
  have hMalnn : 0 ≤ minor (Mal M s) K := F1_self hFA K (by omega)
  have hdd : 0 < M (inr (e W)) (inr (e Z1)) * M (inr (e Z1)) (inr (e Z2)) := mul_pos_of_neg_of_neg dW1 d12
  rcases hcW with hc | hc
  · -- `c_W > 0`: pass to the dual frame
    have hc' : ∀ i, 0 < M (inl i) (inr (e W)) := fun i => sign_eq_one_iff.mp (hc i)
    have hσ : 0 < σ := by
      simp only [σ, neg_pos]
      apply Finset.sum_neg (fun i _ => by rw [s1]; nlinarith [r2 (i + 1), hc' i]) Finset.univ_nonempty
    have hpos : 0 < minor (Mal M s) K := by rw [hMal]; nlinarith
    have FD := F.dual
    have hdual : minor (dualM M s) K = minor (Mal M s) K := by
      simp only [K]
      rw [minor_three _ (by simpa using eW1) (by simpa using eW2) (by simpa using e12),
        minor_three _ (by simpa using eW1) (by simpa using eW2) (by simpa using e12)]
      simp only [dualM_inr_inr]
    apply special_core FD eW1 eW2 e12 0
    · rw [dualM_inl_inr, hcZ1, mul_zero]
    · rw [dualM_inl_inr, hcZ2, mul_zero]
    · rw [dualM_inr_inl, hrW, mul_zero]
    · rw [dualM_inr_inl, hrZ1, mul_zero]
    · rw [dualM_inr_inr]; simp [Mal, hrW, dW2]
    · rw [dualM_inl_inr, s1]; linarith [hc' (-0 - 1)]
    · rw [dualM_inr_inl, s1, one_mul]; exact r2 _
    · rw [dualM_inr_inr]; simp [Mal, hrW, dW1]
    · rw [dualM_inr_inr]; simp [Mal, hrZ1, d12]
    · rw [hdual]; exact hpos
  · have hc' : ∀ i, M (inl i) (inr (e W)) < 0 := fun i => neg_of_sign (hc i)
    have hσ : σ < 0 := by
      simp only [σ, neg_lt_zero]
      apply Finset.sum_pos (fun i _ => by rw [s1]; nlinarith [r2 (i + 1), hc' i]) Finset.univ_nonempty
    rcases hDnn.eq_or_lt with h0 | h0
    · rw [hMal, ← h0] at hMalnn; nlinarith
    · exact special_core F eW1 eW2 e12 0 (hcZ1 0) (hcZ2 0) (hrW 0) (hrZ1 0) dW2 (hc' 0) (r2 0)
        dW1 d12 h0

end FrameDel

end Stone
