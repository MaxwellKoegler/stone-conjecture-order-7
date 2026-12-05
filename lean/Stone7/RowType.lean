/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

Soundness of admissible row types (Lemma 7.2, for any frame size `m`): every extra index `k`
of a frame has an admissible row type `(sgn r_k, sgn c_k)`.
-/
import Stone7.Codim1
import Stone7.Engine

open scoped Matrix symmDiff
open Sum
open Fin.CommRing

namespace Stone

/-! ### Pure-cycle rigidity (Corollary 3.8) in the form used by the checker -/

theorem ArcsOK_of_frame {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]
    {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ} (F : IsFrame M s) (σ : SV m) (hσ : ∀ a, σ a = 1 ↔ s a = 1) :
    ArcsOK σ := by
  classical
  have hI : Finset.univ.filter (fun a => σ a = 1) = Ipos s := by
    ext a; simp [mem_Ipos, hσ]
  refine ⟨by rw [hI]; exact F.Ipos_even, ?_, ?_⟩
  · rw [hI]
    obtain ⟨j, hj⟩ := F.exists_pos
    obtain ⟨l, hl, hsl⟩ := F.exists_other_pos hj
    have : ({j, l} : Finset (Fin m)) ⊆ Ipos s := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact mem_Ipos.mpr hj
      · exact mem_Ipos.mpr hsl
    have := Finset.card_le_card this
    rwa [Finset.card_pair (Ne.symm hl)] at this
  · intro h2 a ha ha1
    rw [hI] at h2
    obtain ⟨x, y, _, _, hxy, honly, hxy1, hyx1⟩ := F.two_pos h2
    have hne := fin_add_one_ne F.two_le a
    rcases honly a ((hσ a).mp ha) with rfl | rfl <;>
      rcases honly _ ((hσ _).mp ha1) with h | h
    · exact hne h
    · exact hxy1 h
    · exact hyx1 h
    · exact hne h

/-- A negative principal minor of order `m` of a matrix whose principal pivots satisfy (F1) at
`m` is a pure signed `m`-cycle whose signs are those of a frame. -/
theorem rigid {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m] (X : Mat ι) (hE : E0f X)
    (hQ : Q0 X) {J : Finset ι} (hJm : J.card = m) (hF : F1 X m) (hneg : minor X J < 0) :
    ∃ c : Fin m ↪ ι, Finset.univ.map c = J ∧ (∀ a b, X (c a) (c b) ≠ 0 ↔ b = a + 1) ∧
      ArcsOK (fun a => SignType.sign (X (c a) (c (a + 1)))) := by
  subst hJm
  obtain ⟨hm, c, hcJ, harc, M', s', hF', hs'⟩ := frame_of_core X hE hQ hF hneg
  refine ⟨c, hcJ, fun a b => by rw [harc, finRotate_apply], ?_⟩
  apply ArcsOK_of_frame hF'
  intro a
  rw [hs' a, finRotate_apply]
  constructor
  · intro h; by_contra h'; push_neg at h'
    rcases h'.lt_or_eq with h'' | h''
    · rw [sign_neg h''] at h; exact absurd h (by decide)
    · rw [h'', sign_zero] at h; exact absurd h (by decide)
  · intro h; rw [sign_pos h]

/-! ### The local index map -/

variable {m : ℕ} [NeZero m] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `Fin (m+1) → α ∪ {k}`. -/
def locE (k : κ) : Fin (m + 1) ↪ (Fin m ⊕ κ) :=
  ⟨fun a => if h : a.val < m then inl ⟨a, h⟩ else inr k, by
    intro a b hab
    simp only at hab
    split_ifs at hab with ha hb hb
    all_goals first
      | exact Fin.ext (by omega)
      | exact Fin.ext (by have := congrArg Fin.val (inl.inj hab); simpa using this)
      | (exfalso; simp at hab)⟩

theorem locE_lt (k : κ) (a : Fin (m + 1)) (h : a.val < m) : locE k a = inl ⟨a, h⟩ := by
  show (if h' : a.val < m then _ else _) = _; rw [dif_pos h]

theorem locE_ge (k : κ) (a : Fin (m + 1)) (h : ¬ a.val < m) : locE k a = inr k := by
  show (if h' : a.val < m then _ else _) = _; rw [dif_neg h]

theorem locE_last (k : κ) : locE k (Fin.last m) = inr k := locE_ge k _ (by simp)

theorem locE_castSucc (k : κ) (i : Fin m) : locE k i.castSucc = inl i := by
  rw [locE_lt k _ (by simp)]; rfl

theorem mem_map_locE_inl (k : κ) (T : Finset (Fin (m + 1))) (i : Fin m) :
    (inl i : Fin m ⊕ κ) ∈ T.map (locE k) ↔ i.castSucc ∈ T := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    by_cases h : a.val < m
    · rw [locE_lt k a h] at he
      have : a = i.castSucc := Fin.ext (by have := congrArg Fin.val (inl.inj he); simpa using this)
      rwa [← this]
    · rw [locE_ge k a h] at he; exact absurd he (by simp)
  · intro h; exact ⟨_, h, locE_castSucc k i⟩

theorem mem_map_locE_inr (k : κ) (T : Finset (Fin (m + 1))) (k' : κ) :
    (inr k' : Fin m ⊕ κ) ∈ T.map (locE k) ↔ k' = k ∧ Fin.last m ∈ T := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    by_cases h : a.val < m
    · rw [locE_lt k a h] at he; exact absurd he (by simp)
    · rw [locE_ge k a h] at he
      have : a = Fin.last m := Fin.ext (by simp; omega)
      exact ⟨(inr.inj he).symm, this ▸ ha⟩
  · rintro ⟨rfl, h⟩; exact ⟨_, h, locE_last k'⟩

theorem symmDiff_compT (k : κ) (T : Finset (Fin (m + 1))) (hT : Fin.last m ∈ T) :
    alp m κ ∆ (compT T).map (locE k) = T.map (locE k) := by
  ext x
  rcases x with i | k'
  · rw [Finset.mem_symmDiff, mem_map_locE_inl, mem_map_locE_inl]
    simp only [compT, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, inl_mem_alp,
      Fin.castSucc_ne_last, false_or]
    tauto
  · rw [Finset.mem_symmDiff, mem_map_locE_inr, mem_map_locE_inr]
    simp only [compT, Finset.mem_insert, true_or, and_true, inr_not_mem_alp, false_and, false_or]
    tauto

theorem card_compT (T : Finset (Fin (m + 1))) (hT : Fin.last m ∈ T) :
    (compT T).card = m + 2 - T.card := by
  unfold compT
  rw [Finset.card_insert_of_notMem (by simp [hT]), Finset.card_univ_diff, Fintype.card_fin]
  have := Finset.card_le_univ T; simp at this; omega

/-! ### Signs of the local patterns -/

theorem sign_pm {x : ℝ} {v : SignType} (hv : v = 1 ∨ v = -1) (h : x = (v : ℝ)) :
    SignType.sign x = v := by
  rcases hv with rfl | rfl <;> subst h <;> simp

variable {M : Mat (Fin m ⊕ κ)} {s : Fin m → ℝ}

/-- The row type of `k`. -/
noncomputable def rtOf (M : Mat (Fin m ⊕ κ)) (k : κ) : RT m :=
  (fun i => SignType.sign (M (inr k) (inl i)), fun i => SignType.sign (M (inl i) (inr k)))

theorem sign_patP (F : IsFrame M s) {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1)
    (hs : ∀ i, s i = (sv i : ℝ)) (k : κ) (a b : Fin (m + 1)) :
    SignType.sign (M (locE k a) (locE k b)) =
      patP sv (rtOf M k).1 (rtOf M k).2 (SignType.sign (M (inr k) (inr k))) a b := by
  unfold patP
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · rw [dif_pos ha, dif_pos hb, locE_lt k a ha, locE_lt k b hb, F.hB]
    split_ifs with h
    · exact sign_pm (hsv _) (hs _)
    · simp
  · rw [dif_pos ha, dif_neg hb, locE_lt k a ha, locE_ge k b hb]; rfl
  · rw [dif_neg ha, dif_pos hb, locE_ge k a ha, locE_lt k b hb]; rfl
  · rw [dif_neg ha, dif_neg hb, locE_ge k a ha, locE_ge k b hb]

theorem sign_patQ (F : IsFrame M s) {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1)
    (hs : ∀ i, s i = (sv i : ℝ)) (k : κ) (a b : Fin (m + 1)) :
    SignType.sign (Mal M s (locE k a) (locE k b)) =
      patQ sv (rtOf M k).1 (rtOf M k).2 (SignType.sign (Mal M s (inr k) (inr k))) a b := by
  unfold patQ
  by_cases ha : a.val < m <;> by_cases hb : b.val < m
  · rw [dif_pos ha, dif_pos hb, locE_lt k a ha, locE_lt k b hb]
    simp only [Mal]
    split_ifs with h
    · exact sign_pm (hsv _) (hs _)
    · simp
  · rw [dif_pos ha, dif_neg hb, locE_lt k a ha, locE_ge k b hb]
    simp only [Mal, rtOf]
    rw [sign_mul, Left.sign_neg, sign_pm (hsv _) (hs _)]
  · rw [dif_neg ha, dif_pos hb, locE_ge k a ha, locE_lt k b hb]
    simp only [Mal, rtOf]
    rw [sign_mul, sign_pm (hsv _) (hs _)]
  · rw [dif_neg ha, dif_neg hb, locE_ge k a ha, locE_ge k b hb]

/-- The minor on `T.map locE` lies in the computed sign set. -/
theorem has_pT {X : Mat (Fin m ⊕ κ)} (k : κ) {P : Fin (m + 1) → Fin (m + 1) → SignType}
    (hP : ∀ a b, SignType.sign (X (locE k a) (locE k b)) = P a b) (T : Finset (Fin (m + 1))) :
    SS.Has (pT P T) (minor X (T.map (locE k))) := by
  rw [minor_map]
  have hT : Finset.univ.map (T.orderEmbOfFin rfl).toEmbedding = T := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    have := Finset.range_orderEmbOfFin T (rfl : T.card = T.card)
    constructor
    · rintro ⟨a, rfl⟩
      rw [← Finset.mem_coe, ← this]; exact ⟨a, rfl⟩
    · intro hx
      rw [← Finset.mem_coe, ← this] at hx; exact hx
  have key : minor (X.submatrix (locE k) (locE k)) T =
      ((X.submatrix (locE k) (locE k)).submatrix (T.orderEmbOfFin rfl) (T.orderEmbOfFin rfl)).det := by
    conv_lhs => rw [← hT]
    exact minor_image_fin _ _
  rw [key]
  apply SS.has_piDet
  intro a b
  simp only [Matrix.submatrix_apply, RelEmbedding.coe_toEmbedding]
  exact hP _ _

theorem pure_of_neg {X : Mat (Fin m ⊕ κ)} (hE : E0f X) (hQ : Q0 X) (hF : F1 X m) (k : κ)
    {P : Fin (m + 1) → Fin (m + 1) → SignType}
    (hP : ∀ a b, SignType.sign (X (locE k a) (locE k b)) = P a b) (T : Finset (Fin (m + 1)))
    (hcard : T.card = m) (hneg : minor X (T.map (locE k)) < 0) : PureCycle P T := by
  obtain ⟨c, hcT, harc, hok⟩ := rigid X hE hQ (by rw [Finset.card_map, hcard]) hF hneg
  have hmem : ∀ a, ∃ x ∈ T, locE k x = c a := by
    intro a
    have : c a ∈ Finset.univ.map c := Finset.mem_map_of_mem _ (Finset.mem_univ a)
    rw [hcT, Finset.mem_map] at this; exact this
  choose f hfT hf using hmem
  have hPf : ∀ a b, P (f a) (f b) = SignType.sign (X (c a) (c b)) := by
    intro a b; rw [← hP, hf, hf]
  refine ⟨f, hfT, ?_, ?_, ?_⟩
  · intro a b h
    apply c.injective; rw [← hf, ← hf, h]
  · intro a b; rw [hPf, Ne, sign_eq_zero_iff, ← Ne]; exact harc a b
  · have : (fun a => P (f a) (f (a + 1))) = fun a => SignType.sign (X (c a) (c (a + 1))) := by
      funext a; exact hPf _ _
    rw [this]; exact hok

theorem sign_mem01 {x : ℝ} (hx : 0 ≤ x) : SignType.sign x ∈ [(0 : SignType), 1] := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, sign_zero]; simp
  · rw [sign_pos h]; simp

theorem sign_ne_neg_one {x : ℝ} (hx : 0 ≤ x) : SignType.sign x ≠ -1 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, sign_zero]; decide
  · rw [sign_pos h]; decide

theorem sign_ne_one {x : ℝ} (hx : x ≤ 0) : SignType.sign x ≠ 1 := by
  rcases hx.eq_or_lt with h | h
  · rw [h, sign_zero]; decide
  · rw [sign_neg h]; decide

/-- Lemma 7.2: every `k ∈ K` has an admissible row type. -/
theorem adm_rtOf (F : IsFrame M s) {sv : SV m} (hsv : ∀ i, sv i = 1 ∨ sv i = -1)
    (hs : ∀ i, s i = (sv i : ℝ)) (k : κ) : Adm sv (rtOf M k) := by
  have hm4 := F.four_le
  have pA := F.pivot_alp
  have hEA : E0f (Mal M s) := E0f_pivot pA F.e0f
  have hQA : Q0 (Mal M s) := Q0_pivot pA F.q0
  have hFA : F1 (Mal M s) m := F1_pivot pA F.f1
  refine ⟨?_, SignType.sign (M (inr k) (inr k)), ?_, SignType.sign (Mal M s (inr k) (inr k)), ?_, ?_⟩
  · intro u x hc hr
    simp only [rtOf, Ne, sign_eq_zero_iff] at hc hr
    exact window F hm4 hc hr
  · apply sign_mem01
    have := F1_self F.f1 {inr k} (by simp; omega); rwa [minor_one] at this
  · apply sign_mem01
    have := F1_self hFA {inr k} (by simp; omega); rwa [minor_one] at this
  refine ⟨?_, ?_⟩
  · -- (R1)
    apply SS.memB_sign
    have e : Mal M s (inr k) (inr k) = M (inr k) (inr k) +
        -(∑ i, s i * M (inr k) (inl (i + 1)) * M (inl i) (inr k)) := by simp [Mal]; ring
    rw [e]
    apply SS.has_add (SS.has_ofSign _)
    apply SS.has_negate
    apply SS.has_sumSS
    intro i
    apply SS.has_mul (SS.has_mul _ (SS.has_ofSign _)) (SS.has_ofSign _)
    rw [← sign_pm (hsv i) (hs i)]; exact SS.has_ofSign _
  intro T hT
  set T' := T.map (locE k)
  set C' := (compT T).map (locE k)
  have hPM : SS.Has (pT (patP sv (rtOf M k).1 (rtOf M k).2 (SignType.sign (M (inr k) (inr k)))) T)
      (minor M T') := has_pT k (sign_patP F hsv hs k) T
  have hPQ : SS.Has (pT (patQ sv (rtOf M k).1 (rtOf M k).2 (SignType.sign (Mal M s (inr k) (inr k))))
      (compT T)) (minor (Mal M s) C') := has_pT k (sign_patQ F hsv hs k) _
  have hid : minor M T' = - minor (Mal M s) C' := by
    rw [F.minor_mal C', symmDiff_compT k T hT]; ring
  have hall : Allowed sv (rtOf M k).1 (rtOf M k).2 (SignType.sign (M (inr k) (inr k)))
      (SignType.sign (Mal M s (inr k) (inr k))) T (SignType.sign (minor M T')) := by
    refine ⟨SS.memB_sign hPM, ?_, ?_, ?_⟩
    · rw [hid]; exact SS.memB_sign (SS.has_negate hPQ)
    · rintro ⟨hc, h⟩
      exact sign_ne_neg_one (F1_self F.f1 T' (by rw [Finset.card_map]; exact hc)) h
    · rintro ⟨hc, h⟩
      have := F1_self hFA C' (by rw [Finset.card_map]; exact hc)
      exact sign_ne_one (by rw [hid]; linarith) h
  refine ⟨⟨_, hall⟩, ?_, ?_⟩
  · intro hc hneg
    have h1 := hneg _ hall
    have : minor M T' < 0 := by
      rcases lt_trichotomy (minor M T') 0 with h | h | h
      · exact h
      · rw [h, sign_zero] at h1; exact absurd h1 (by decide)
      · rw [sign_pos h] at h1; exact absurd h1 (by decide)
    exact pure_of_neg F.e0f F.q0 F.f1 k (sign_patP F hsv hs k) T hc this
  · intro hc hpos
    have h1 := hpos _ hall
    have : minor (Mal M s) C' < 0 := by
      rcases lt_trichotomy (minor M T') 0 with h | h | h
      · rw [sign_neg h] at h1; exact absurd h1 (by decide)
      · rw [h, sign_zero] at h1; exact absurd h1 (by decide)
      · linarith
    exact pure_of_neg hEA hQA hFA k (sign_patQ F hsv hs k) _ hc this

end Stone
