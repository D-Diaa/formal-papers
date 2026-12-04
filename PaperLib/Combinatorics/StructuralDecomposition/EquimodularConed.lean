module

public import PaperLib.Combinatorics.StructuralDecomposition.EquimodularStaircase

/-!
# Mod-4 Sublattices and Coned-Staircase Triangulations

This module defines the mod-4 sublattices `modFourLattice d p` of `ℤ^{d+1}` and constructs the
regular unimodular Hilbert triangulation (`conedStaircase_spec`) whenever `onesVec (m + 2)` belongs
to `modFourLattice (m + 1) p` (covering `(n, p) = (4, 0)` and `(6, 1)`).
-/

@[expose] public section

namespace Matrix

open scoped BigOperators

/-- The mod-4 sublattice `L_{d+1, p}` of `ℤ^{d+1}` consisting of vectors whose entries share the
same parity and satisfy `4 ∣ (∑ i, y i) + 2 * p * y 0`. -/
def modFourLattice (d p : ℕ) : AddSubgroup (Fin (d + 1) → ℤ) where
  carrier := {y | (∀ i, (2 : ℤ) ∣ y i - y 0) ∧
    (4 : ℤ) ∣ (∑ i, y i) + 2 * (p : ℤ) * y 0}
  add_mem' {a b} ha hb := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · have h : (a i + b i) - (a 0 + b 0) = (a i - a 0) + (b i - b 0) := by ring
      change (2 : ℤ) ∣ (a i + b i) - (a 0 + b 0)
      rw [h]; exact dvd_add (ha.1 i) (hb.1 i)
    · change (4 : ℤ) ∣ (∑ i, (a i + b i)) + 2 * (p : ℤ) * (a 0 + b 0)
      rw [Finset.sum_add_distrib]
      have h : (∑ i, a i) + (∑ i, b i) + 2 * (p : ℤ) * (a 0 + b 0) =
          ((∑ i, a i) + 2 * (p : ℤ) * a 0) + ((∑ i, b i) + 2 * (p : ℤ) * b 0) := by ring
      rw [h]; exact dvd_add ha.2 hb.2
  zero_mem' := ⟨fun _ ↦ by simp, by simp⟩
  neg_mem' {a} ha := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · change (2 : ℤ) ∣ (-a i) - (-a 0)
      rw [show (-a i) - (-a 0) = -(a i - a 0) by ring]
      exact dvd_neg.mpr (ha.1 i)
    · change (4 : ℤ) ∣ (∑ i, (-a i)) + 2 * (p : ℤ) * (-a 0)
      rw [Finset.sum_neg_distrib,
        show -(∑ i, a i) + 2 * (p : ℤ) * (-a 0) = -((∑ i, a i) + 2 * (p : ℤ) * a 0) by ring]
      exact dvd_neg.mpr ha.2

@[simp]
lemma mem_modFourLattice_iff {d p : ℕ} {y : Fin (d + 1) → ℤ} :
    y ∈ modFourLattice d p ↔ (∀ i, (2 : ℤ) ∣ y i - y 0) ∧
      (4 : ℤ) ∣ (∑ i, y i) + 2 * (p : ℤ) * y 0 := Iff.rfl

/-- The all-ones vector in `ℤ^k`. -/
def onesVec (k : ℕ) : Fin k → ℤ := fun _ ↦ 1

lemma two_smul_pairVec_mem_modFour {d p : ℕ} (a b : Fin (d + 1)) :
    (2 : ℤ) • pairVec a b ∈ modFourLattice d p := by
  rw [mem_modFourLattice_iff]
  refine ⟨fun i ↦ ⟨pairVec a b i - pairVec a b 0, by simp; ring⟩, ?_⟩
  have hsum : ∑ i : Fin (d + 1), ((2 : ℤ) • pairVec a b) i = 4 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, pairVec_sum]; norm_num
  rw [hsum]
  exact ⟨1 + (p : ℤ) * pairVec a b 0, by simp; ring⟩

private lemma insertNth_zero_pairVec {k : ℕ} (r : Fin (k + 1)) (a b : Fin k) :
    Fin.insertNth r (0 : ℤ) (pairVec a b) = pairVec (r.succAbove a) (r.succAbove b) := by
  ext i
  refine Fin.succAboveCases r ?_ (fun j ↦ ?_) i
  · simp [pairVec_apply]
  · simp only [Fin.insertNth_apply_succAbove, pairVec_apply, Pi.single_apply]
    simp only [r.succAbove_right_injective.eq_iff]

/-- Lift a staircase subset `S : Finset (Fin m)` across coordinate `r : Fin (m + 2)` to a
staircase subset `S₂ : Finset (Fin (m + 1))` whose vertices are `r.succAbove` of `S`'s vertices
plus one extra vertex touching coordinate `r`. -/
private def liftStairSet {m : ℕ} (r : Fin (m + 2)) (S : Finset (Fin m)) :
    Finset (Fin (m + 1)) :=
  if _ : r.val ≤ S.card then
    let F := Finset.univ.filter (fun t : Fin (m + 1) ↦ (stairP S t).val = r.val)
    if hne : F.Nonempty then
      let t₀ := F.min' hne
      insert t₀ (S.image t₀.succAbove)
    else ∅
  else
    let F := Finset.univ.filter (fun t : Fin (m + 1) ↦ (stairQ S t).val = r.val - 1)
    if hne : F.Nonempty then
      let t₀ := F.max' hne
      S.image t₀.succAbove
    else ∅

private lemma liftStairSet_spec {m : ℕ} (r : Fin (m + 2)) (S : Finset (Fin m)) :
    (∀ t : Fin (m + 1),
      pairVec (r.succAbove (stairP S t)) (r.succAbove (stairQ S t)) ∈
        staircaseSimplex (m + 1) (liftStairSet r S)) ∧
    (∀ t' : Fin (m + 2),
      stairP (liftStairSet r S) t' = r ∨ stairQ (liftStairSet r S) t' = r ∨
        ∃ t : Fin (m + 1),
          stairP (liftStairSet r S) t' = r.succAbove (stairP S t) ∧
          stairQ (liftStairSet r S) t' = r.succAbove (stairQ S t)) := by
  by_cases hrc : r.val ≤ S.card
  · have hr_lt : r.val < m + 1 :=
      Nat.lt_succ_of_le (le_trans hrc (by simpa using S.card_le_univ))
    obtain ⟨lo, hi, hle, hiff, _, _, _, _⟩ := stairP_eq_interval S ⟨r.val, hr_lt⟩ hrc
    let F := Finset.univ.filter (fun t : Fin (m + 1) ↦ (stairP S t).val = r.val)
    have hF_eq : F = Finset.univ.filter
        (fun t : Fin (m + 1) ↦ stairP S t = ⟨r.val, hr_lt⟩) := by
      ext t; simp [F, Fin.ext_iff]
    have hF_ne : F.Nonempty := ⟨lo, by rw [hF_eq]; simp [(hiff lo).mpr ⟨le_refl _, hle⟩]⟩
    let t₀ := F.min' hF_ne
    have hS2_eq : liftStairSet r S = insert t₀ (S.image t₀.succAbove) := by
      have h : (if h : F.Nonempty then insert (F.min' h) (S.image (F.min' h).succAbove) else ∅) =
          insert t₀ (S.image t₀.succAbove) := by simp only [hF_ne, ↓reduceDIte]; rfl
      simp only [liftStairSet, hrc, ↓reduceDIte]
      exact h
    set S₂ := liftStairSet r S
    have hS2_card : S₂.card = S.card + 1 := by
      rw [hS2_eq, Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]),
        Finset.card_image_of_injective _ t₀.succAbove_right_injective]
    have hlt_t0 : ∀ t : Fin (m + 1), t < t₀ → (stairP S t).val < r.val := fun t ht ↦ by
      have hle_p : (stairP S t).val ≤ r.val := by
        have hp := stairP_mono S ht.le
        have ht0_p : (stairP S t₀).val = r.val := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
        omega
      have hne_p : (stairP S t).val ≠ r.val := fun heq ↦
        not_lt_of_ge (F.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) ht
      omega
    have hge_t0 : ∀ t : Fin (m + 1), t₀ ≤ t → r.val ≤ (stairP S t).val := fun t ht ↦ by
      have hp := stairP_mono S ht
      have ht0_p : (stairP S t₀).val = r.val := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
      omega
    have hP2_lt : ∀ t : Fin (m + 1), t.val ≤ t₀.val →
        (stairP S₂ t.castSucc).val = (stairP S t).val := fun t ht ↦ by
      simp only [stairP_val, hS2_eq, Fin.val_castSucc]
      have heq : (insert t₀ (S.image t₀.succAbove)).filter
            (fun x : Fin (m + 1) ↦ x.val < t.val) =
          (S.filter (fun x : Fin m ↦ x.val < t.val)).image t₀.succAbove := by
        ext x
        refine Fin.succAboveCases t₀ ?_ (fun y ↦ ?_) x
        · simp only [Finset.mem_filter, Finset.mem_insert, true_or, true_and, Finset.mem_image,
            Fin.succAbove_ne, and_false, exists_false, iff_false, not_lt]
          exact ht
        · simp only [Finset.mem_filter, Finset.mem_insert, Fin.succAbove_ne, false_or,
            Finset.mem_image, t₀.succAbove_right_injective.eq_iff, exists_eq_right,
            and_congr_right_iff]
          intro _
          by_cases hy : y.castSucc < t₀
          · rw [Fin.succAbove_of_castSucc_lt _ _ hy]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hy)]
            have : t₀.val ≤ y.val := not_lt.mp hy
            simp only [Fin.val_succ]; constructor <;> intro <;> omega
      rw [heq, Finset.card_image_of_injective _ t₀.succAbove_right_injective]
    have hP2_gt : ∀ t : Fin (m + 1), t₀.val ≤ t.val →
        (stairP S₂ t.succ).val = (stairP S t).val + 1 := fun t ht ↦ by
      simp only [stairP_val, hS2_eq, Fin.val_succ]
      have heq : (insert t₀ (S.image t₀.succAbove)).filter
          (fun x : Fin (m + 1) ↦ x.val < t.val + 1) =
          insert t₀ ((S.filter (fun x : Fin m ↦ x.val < t.val)).image t₀.succAbove) := by
        ext x
        refine Fin.succAboveCases t₀ ?_ (fun y ↦ ?_) x
        · simp only [Finset.mem_filter, Finset.mem_insert, true_or, true_and, iff_true]; omega
        · simp only [Finset.mem_filter, Finset.mem_insert, Fin.succAbove_ne, false_or,
            Finset.mem_image, t₀.succAbove_right_injective.eq_iff, exists_eq_right,
            and_congr_right_iff]
          intro _
          by_cases hy : y.castSucc < t₀
          · rw [Fin.succAbove_of_castSucc_lt _ _ hy]
            have : y.val < t₀.val := hy
            simp only [Fin.val_castSucc]; constructor <;> intro <;> omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hy)]
            simp only [Fin.val_succ]; constructor <;> intro <;> omega
      rw [heq, Finset.card_insert_of_notMem (by simp [Fin.succAbove_ne]),
        Finset.card_image_of_injective _ t₀.succAbove_right_injective]
    have hmatch_lt : ∀ t : Fin (m + 1), t < t₀ →
        stairP S₂ t.castSucc = r.succAbove (stairP S t) ∧
        stairQ S₂ t.castSucc = r.succAbove (stairQ S t) := fun t ht ↦ by
      have hp1 : (stairP S t).castSucc < r := Fin.lt_def.mpr (hlt_t0 t ht)
      have hq1 : r ≤ (stairQ S t).castSucc := Fin.le_def.mpr (le_trans hrc (card_le_stairQ S t))
      have hp_eq : stairP S₂ t.castSucc = r.succAbove (stairP S t) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hp1]
        exact Fin.ext (hP2_lt t ht.le)
      have hq_eq : stairQ S₂ t.castSucc = r.succAbove (stairQ S t) := by
        rw [Fin.succAbove_of_le_castSucc _ _ hq1]
        have hs1 := stairP_add_stairQ_sub S t
        have hs2 := stairP_add_stairQ_sub S₂ t.castSucc
        have hp2 := hP2_lt t ht.le
        exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hs2 ⊢; omega)
      exact ⟨hp_eq, hq_eq⟩
    have hmatch_ge : ∀ t : Fin (m + 1), t₀ ≤ t →
        stairP S₂ t.succ = r.succAbove (stairP S t) ∧
        stairQ S₂ t.succ = r.succAbove (stairQ S t) := fun t ht ↦ by
      have hp1 : r ≤ (stairP S t).castSucc := Fin.le_def.mpr (hge_t0 t ht)
      have hq1 : r ≤ (stairQ S t).castSucc := Fin.le_def.mpr (le_trans hrc (card_le_stairQ S t))
      have hp_eq : stairP S₂ t.succ = r.succAbove (stairP S t) := by
        rw [Fin.succAbove_of_le_castSucc _ _ hp1]
        exact Fin.ext (hP2_gt t ht)
      have hq_eq : stairQ S₂ t.succ = r.succAbove (stairQ S t) := by
        rw [Fin.succAbove_of_le_castSucc _ _ hq1]
        have hs1 := stairP_add_stairQ_sub S t
        have hs2 := stairP_add_stairQ_sub S₂ t.succ
        have hp2 := hP2_gt t ht
        exact Fin.ext (by simp only [Fin.val_succ] at hs2 ⊢; omega)
      exact ⟨hp_eq, hq_eq⟩
    constructor
    · intro t
      by_cases ht : t < t₀
      · obtain ⟨hp, hq⟩ := hmatch_lt t ht
        exact Finset.mem_image.mpr ⟨t.castSucc, Finset.mem_univ _, by simp [stairVert_def, hp, hq]⟩
      · obtain ⟨hp, hq⟩ := hmatch_ge t (not_lt.mp ht)
        exact Finset.mem_image.mpr ⟨t.succ, Finset.mem_univ _, by simp [stairVert_def, hp, hq]⟩
    · intro t'
      rcases lt_trichotomy t'.val t₀.val with hlt | heq | hgt
      · let t : Fin (m + 1) := ⟨t'.val, lt_trans hlt t₀.2⟩
        have ht_eq : t.castSucc = t' := Fin.ext rfl
        right; right; exact ⟨t, ht_eq ▸ hmatch_lt t hlt⟩
      · left
        have ht_eq : t₀.castSucc = t' := Fin.ext heq.symm
        rw [← ht_eq]
        have hp0 := hP2_lt t₀ (le_refl _)
        have ht0_p : (stairP S t₀).val = r.val := (Finset.mem_filter.mp (F.min'_mem hF_ne)).2
        exact Fin.ext (hp0.trans ht0_p)
      · obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), k.succ = t' :=
          ⟨⟨t'.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        have hk_ge : t₀ ≤ k := Fin.le_def.mpr (by
          have : k.val + 1 = t'.val := congrArg Fin.val hk; omega)
        right; right; exact ⟨k, hk ▸ hmatch_ge k hk_ge⟩
  · push Not at hrc
    have hrm1_lt : r.val - 1 < m + 1 := by omega
    obtain ⟨lo, hi, hle, hiff, _, _, _, _⟩ :=
      stairQ_eq_interval S ⟨r.val - 1, hrm1_lt⟩ (by change S.card ≤ r.val - 1; omega)
    let F := Finset.univ.filter (fun t : Fin (m + 1) ↦ (stairQ S t).val = r.val - 1)
    have hF_eq : F = Finset.univ.filter
        (fun t : Fin (m + 1) ↦ stairQ S t = ⟨r.val - 1, hrm1_lt⟩) := by
      ext t; simp [F, Fin.ext_iff]
    have hF_ne : F.Nonempty := ⟨hi, by rw [hF_eq]; simp [(hiff hi).mpr ⟨hle, le_refl _⟩]⟩
    let t₀ := F.max' hF_ne
    have hS2_eq : liftStairSet r S = S.image t₀.succAbove := by
      have h : (if h : F.Nonempty then S.image (F.max' h).succAbove else ∅) =
          S.image t₀.succAbove := by simp only [hF_ne, ↓reduceDIte]; rfl
      simp only [liftStairSet, not_le.mpr hrc, ↓reduceDIte]
      exact h
    set S₂ := liftStairSet r S
    have hS2_card : S₂.card = S.card := by
      rw [hS2_eq, Finset.card_image_of_injective _ t₀.succAbove_right_injective]
    have hle_t0 : ∀ t : Fin (m + 1), t ≤ t₀ → (stairQ S t).val < r.val := fun t ht ↦ by
      have hq := stairQ_mono S ht
      have ht0_q : (stairQ S t₀).val = r.val - 1 := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
      omega
    have hgt_t0 : ∀ t : Fin (m + 1), t₀ < t → r.val ≤ (stairQ S t).val := fun t ht ↦ by
      have hq := stairQ_mono S ht.le
      have ht0_q : (stairQ S t₀).val = r.val - 1 := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
      have hne_q : (stairQ S t).val ≠ r.val - 1 := fun heq ↦
        not_lt_of_ge (F.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)) ht
      omega
    have hP2_le : ∀ t : Fin (m + 1), t.val ≤ t₀.val →
        (stairP S₂ t.castSucc).val = (stairP S t).val := fun t ht ↦ by
      simp only [stairP_val, hS2_eq, Fin.val_castSucc]
      have heq : (S.image t₀.succAbove).filter (fun x : Fin (m + 1) ↦ x.val < t.val) =
          (S.filter (fun x : Fin m ↦ x.val < t.val)).image t₀.succAbove := by
        ext x
        refine Fin.succAboveCases t₀ ?_ (fun y ↦ ?_) x
        · simp [Fin.succAbove_ne]
        · simp only [Finset.mem_filter, Finset.mem_image, t₀.succAbove_right_injective.eq_iff,
            exists_eq_right, and_congr_right_iff]
          intro _
          by_cases hy : y.castSucc < t₀
          · rw [Fin.succAbove_of_castSucc_lt _ _ hy]; rfl
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hy)]
            have : t₀.val ≤ y.val := not_lt.mp hy
            simp only [Fin.val_succ]; constructor <;> intro <;> omega
      rw [heq, Finset.card_image_of_injective _ t₀.succAbove_right_injective]
    have hP2_gt : ∀ t : Fin (m + 1), t₀.val ≤ t.val →
        (stairP S₂ t.succ).val = (stairP S t).val := fun t ht ↦ by
      simp only [stairP_val, hS2_eq, Fin.val_succ]
      have heq : (S.image t₀.succAbove).filter (fun x : Fin (m + 1) ↦ x.val < t.val + 1) =
          (S.filter (fun x : Fin m ↦ x.val < t.val)).image t₀.succAbove := by
        ext x
        refine Fin.succAboveCases t₀ ?_ (fun y ↦ ?_) x
        · simp [Fin.succAbove_ne]
        · simp only [Finset.mem_filter, Finset.mem_image, t₀.succAbove_right_injective.eq_iff,
            exists_eq_right, and_congr_right_iff]
          intro _
          by_cases hy : y.castSucc < t₀
          · rw [Fin.succAbove_of_castSucc_lt _ _ hy]
            have : y.val < t₀.val := hy
            simp only [Fin.val_castSucc]; constructor <;> intro <;> omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hy)]
            simp only [Fin.val_succ]; constructor <;> intro <;> omega
      rw [heq, Finset.card_image_of_injective _ t₀.succAbove_right_injective]
    have hmatch_le : ∀ t : Fin (m + 1), t ≤ t₀ →
        stairP S₂ t.castSucc = r.succAbove (stairP S t) ∧
        stairQ S₂ t.castSucc = r.succAbove (stairQ S t) := fun t ht ↦ by
      have hp1 : (stairP S t).castSucc < r :=
        Fin.lt_def.mpr (lt_of_le_of_lt (stairP_le_card S t) hrc)
      have hq1 : (stairQ S t).castSucc < r := Fin.lt_def.mpr (hle_t0 t ht)
      have hp_eq : stairP S₂ t.castSucc = r.succAbove (stairP S t) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hp1]
        exact Fin.ext (hP2_le t ht)
      have hq_eq : stairQ S₂ t.castSucc = r.succAbove (stairQ S t) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hq1]
        have hs1 := stairP_add_stairQ_sub S t
        have hs2 := stairP_add_stairQ_sub S₂ t.castSucc
        have hp2 := hP2_le t ht
        exact Fin.ext (by simp only [Fin.val_castSucc] at hs2 ⊢; omega)
      exact ⟨hp_eq, hq_eq⟩
    have hmatch_gt : ∀ t : Fin (m + 1), t₀ < t →
        stairP S₂ t.succ = r.succAbove (stairP S t) ∧
        stairQ S₂ t.succ = r.succAbove (stairQ S t) := fun t ht ↦ by
      have hp1 : (stairP S t).castSucc < r :=
        Fin.lt_def.mpr (lt_of_le_of_lt (stairP_le_card S t) hrc)
      have hq1 : r ≤ (stairQ S t).castSucc := Fin.le_def.mpr (hgt_t0 t ht)
      have hp_eq : stairP S₂ t.succ = r.succAbove (stairP S t) := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hp1]
        exact Fin.ext (hP2_gt t ht.le)
      have hq_eq : stairQ S₂ t.succ = r.succAbove (stairQ S t) := by
        rw [Fin.succAbove_of_le_castSucc _ _ hq1]
        have hs1 := stairP_add_stairQ_sub S t
        have hs2 := stairP_add_stairQ_sub S₂ t.succ
        have hp2 := hP2_gt t ht.le
        exact Fin.ext (by simp only [Fin.val_succ] at hs2 ⊢; omega)
      exact ⟨hp_eq, hq_eq⟩
    constructor
    · intro t
      by_cases ht : t ≤ t₀
      · obtain ⟨hp, hq⟩ := hmatch_le t ht
        exact Finset.mem_image.mpr ⟨t.castSucc, Finset.mem_univ _, by simp [stairVert_def, hp, hq]⟩
      · obtain ⟨hp, hq⟩ := hmatch_gt t (not_le.mp ht)
        exact Finset.mem_image.mpr ⟨t.succ, Finset.mem_univ _, by simp [stairVert_def, hp, hq]⟩
    · intro t'
      rcases lt_trichotomy t'.val (t₀.val + 1) with hlt | heq | hgt
      · let t : Fin (m + 1) := ⟨t'.val, lt_of_le_of_lt (Nat.le_of_lt_succ hlt) t₀.2⟩
        have ht_eq : t.castSucc = t' := Fin.ext rfl
        right; right; exact ⟨t, ht_eq ▸ hmatch_le t (Nat.le_of_lt_succ hlt)⟩
      · right; left
        have ht_eq : t₀.succ = t' := Fin.ext heq.symm
        rw [← ht_eq]
        have hs1 := stairP_add_stairQ_sub S t₀
        have hs2 := stairP_add_stairQ_sub S₂ t₀.succ
        have hp2 := hP2_gt t₀ (le_refl _)
        have ht0_q : (stairQ S t₀).val = r.val - 1 := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
        exact Fin.ext (by simp only [Fin.val_succ] at hs2; omega)
      · obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), k.succ = t' :=
          ⟨⟨t'.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        have hk_gt : t₀ < k := Fin.lt_def.mpr (by
          have : k.val + 1 = t'.val := congrArg Fin.val hk; omega)
        right; right; exact ⟨k, hk ▸ hmatch_gt k hk_gt⟩

/-- The coned-staircase triangulation for `modFourLattice (m + 1) p` when `onesVec (m + 2)` lies in
the lattice (`4 ∣ (m + 2) + 2 * p`, `2 ≤ m`, covering `(n, p) = (4, 0)` and `(6, 1)`). -/
theorem conedStaircase_spec {m p : ℕ} (hm : 2 ≤ m)
    (hones : (4 : ℤ) ∣ (m + 2 : ℤ) + 2 * (p : ℤ)) :
    ∃ T : Finset (Finset (Fin (m + 2) → ℤ)),
      (∀ σ ∈ T, (σ : Set (Fin (m + 2) → ℤ)) ⊆
        (modFourLattice (m + 1) p : Set (Fin (m + 2) → ℤ))) ∧
      (∀ σ ∈ T, ∀ v ∈ σ, v ≠ 0 ∧ (fun i ↦ (v i : ℝ)) ∈ nonnegOrthant (m + 2) ∧
        ∀ u ∈ modFourLattice (m + 1) p, ∀ w ∈ modFourLattice (m + 1) p,
          (fun i ↦ (u i : ℝ)) ∈ nonnegOrthant (m + 2) →
          (fun i ↦ (w i : ℝ)) ∈ nonnegOrthant (m + 2) →
          v = u + w → u = 0 ∨ w = 0) ∧
      (∀ σ ∈ T, LinearIndependent ℝ (fun v : σ ↦ fun i ↦ (v.1 i : ℝ))) ∧
      (∀ σ ∈ T,
        (Submodule.span ℤ (σ : Set (Fin (m + 2) → ℤ)) : Set (Fin (m + 2) → ℤ)) =
          (modFourLattice (m + 1) p : Set (Fin (m + 2) → ℤ))) ∧
      ((⋃ σ ∈ T, finsetCone σ) = nonnegOrthant (m + 2)) ∧
      (∃ ω : (Fin (m + 2) → ℤ) → ℝ, ∀ σ ∈ T,
        ∃ l : (Fin (m + 2) → ℝ) →ₗ[ℝ] ℝ,
          (∀ v ∈ σ, l (fun i ↦ (v i : ℝ)) = ω v) ∧
          (∀ τ ∈ T, ∀ v ∈ τ, v ∉ σ → l (fun i ↦ (v i : ℝ)) < ω v)) := by
  classical
  let oneV : Fin (m + 2) → ℤ := onesVec (m + 2)
  have honeV_mem : oneV ∈ modFourLattice (m + 1) p := by
    rw [mem_modFourLattice_iff]
    refine ⟨fun _ ↦ by simp [oneV, onesVec], ?_⟩
    simp only [oneV, onesVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact_mod_cast hones
  let cell (r : Fin (m + 2)) (S : Finset (Fin m)) : Finset (Fin (m + 2) → ℤ) :=
    insert oneV ((staircaseSimplex m S).image (fun w ↦ (2 : ℤ) • Fin.insertNth r 0 w))
  let T : Finset (Finset (Fin (m + 2) → ℤ)) :=
    Finset.univ.image (fun pair : Fin (m + 2) × Finset (Fin m) ↦ cell pair.1 pair.2)
  have hcell_sub : ∀ r S, (cell r S : Set (Fin (m + 2) → ℤ)) ⊆
      (modFourLattice (m + 1) p : Set (Fin (m + 2) → ℤ)) := by
    intro r S v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact honeV_mem
    · rcases Finset.mem_image.mp hv' with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
      rw [stairVert_def, insertNth_zero_pairVec]
      exact two_smul_pairVec_mem_modFour _ _
  have hcell_hilb : ∀ r S, ∀ v ∈ cell r S,
      v ≠ 0 ∧ (fun i ↦ (v i : ℝ)) ∈ nonnegOrthant (m + 2) ∧
      ∀ u ∈ modFourLattice (m + 1) p, ∀ w ∈ modFourLattice (m + 1) p,
        (fun i ↦ (u i : ℝ)) ∈ nonnegOrthant (m + 2) →
        (fun i ↦ (w i : ℝ)) ∈ nonnegOrthant (m + 2) →
        v = u + w → u = 0 ∨ w = 0 := by
    intro r S v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · refine ⟨fun h0 ↦ by have := congrFun h0 0; simp [oneV, onesVec] at this,
        mem_nonnegOrthant_iff.mpr fun _ ↦ by simp [oneV, onesVec], ?_⟩
      intro u hu w hw hu0 hw0 heq
      rw [mem_nonnegOrthant_iff] at hu0 hw0
      have huZ : ∀ i, 0 ≤ u i := fun i ↦ by exact_mod_cast hu0 i
      have hwZ : ∀ i, 0 ≤ w i := fun i ↦ by exact_mod_cast hw0 i
      have h0 : u 0 + w 0 = 1 := by simpa [oneV, onesVec] using (congrFun heq 0).symm
      have hcases : u 0 = 0 ∨ w 0 = 0 := by have := huZ 0; have := hwZ 0; omega
      rcases hcases with hu0_eq | hw0_eq
      · left; ext i
        obtain ⟨k, hk⟩ := (mem_modFourLattice_iff.mp hu).1 i
        have hi : u i + w i = 1 := by simpa [oneV, onesVec] using (congrFun heq i).symm
        have := huZ i; have := hwZ i; simp only [Pi.zero_apply]; omega
      · right; ext i
        obtain ⟨k, hk⟩ := (mem_modFourLattice_iff.mp hw).1 i
        have hi : u i + w i = 1 := by simpa [oneV, onesVec] using (congrFun heq i).symm
        have := huZ i; have := hwZ i; simp only [Pi.zero_apply]; omega
    · rcases Finset.mem_image.mp hv' with ⟨w₀, hw₀, rfl⟩
      rcases Finset.mem_image.mp hw₀ with ⟨t, _, rfl⟩
      rw [stairVert_def, insertNth_zero_pairVec]
      set a := r.succAbove (stairP S t); set b := r.succAbove (stairQ S t)
      have ha_ne : a ≠ r := Fin.succAbove_ne r _
      have hb_ne : b ≠ r := Fin.succAbove_ne r _
      have hvr : ((2 : ℤ) • pairVec a b) r = 0 := by
        simp [pairVec_apply, ha_ne.symm, hb_ne.symm]
      refine ⟨fun h0 ↦ (pairVec_hilb a b).1 (by
          ext i; simpa using congrFun h0 i),
        mem_nonnegOrthant_iff.mpr fun i ↦ by
          have := mem_nonnegOrthant_iff.mp (pairVec_nonneg a b) i
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]; linarith, ?_⟩
      intro u hu w hw hu0 hw0 heq
      rw [mem_nonnegOrthant_iff] at hu0 hw0
      have huZ : ∀ i, 0 ≤ u i := fun i ↦ by exact_mod_cast hu0 i
      have hwZ : ∀ i, 0 ≤ w i := fun i ↦ by exact_mod_cast hw0 i
      have hr_sum : u r + w r = 0 := by
        have := congrFun heq r; rw [hvr] at this; simpa using this.symm
      have hur0 : u r = 0 := by have := huZ r; have := hwZ r; omega
      have hwr0 : w r = 0 := by have := huZ r; have := hwZ r; omega
      have hu_even : ∀ i, (2 : ℤ) ∣ u i := fun i ↦ by
        obtain ⟨k1, hk1⟩ := (mem_modFourLattice_iff.mp hu).1 i
        obtain ⟨k2, hk2⟩ := (mem_modFourLattice_iff.mp hu).1 r
        exact ⟨k1 - k2, by omega⟩
      have hw_even : ∀ i, (2 : ℤ) ∣ w i := fun i ↦ by
        obtain ⟨k1, hk1⟩ := (mem_modFourLattice_iff.mp hw).1 i
        obtain ⟨k2, hk2⟩ := (mem_modFourLattice_iff.mp hw).1 r
        exact ⟨k1 - k2, by omega⟩
      let u' : Fin (m + 2) → ℤ := fun i ↦ u i / 2
      let w' : Fin (m + 2) → ℤ := fun i ↦ w i / 2
      have hu_eq : u = (2 : ℤ) • u' := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, u']
        exact (Int.mul_ediv_cancel' (hu_even i)).symm
      have hw_eq : w = (2 : ℤ) • w' := by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, w']
        exact (Int.mul_ediv_cancel' (hw_even i)).symm
      have hu'_mem : u' ∈ checkerboardLattice (m + 2) := by
        rw [mem_checkerboardLattice_iff]
        obtain ⟨k, hk⟩ := (mem_modFourLattice_iff.mp hu).2
        have hsum_u : ∑ i, u i = 2 * ∑ i, u' i := by
          rw [hu_eq]; simp [Finset.mul_sum]
        obtain ⟨q0, hq0⟩ := hu_even 0
        rw [hsum_u, hq0] at hk
        exact ⟨k - (p : ℤ) * q0, by linarith⟩
      have hw'_mem : w' ∈ checkerboardLattice (m + 2) := by
        rw [mem_checkerboardLattice_iff]
        obtain ⟨k, hk⟩ := (mem_modFourLattice_iff.mp hw).2
        have hsum_w : ∑ i, w i = 2 * ∑ i, w' i := by
          rw [hw_eq]; simp [Finset.mul_sum]
        obtain ⟨q0, hq0⟩ := hw_even 0
        rw [hsum_w, hq0] at hk
        exact ⟨k - (p : ℤ) * q0, by linarith⟩
      have hpair_eq : pairVec a b = u' + w' := by
        ext i
        have hi := congrFun heq i
        rw [hu_eq, hw_eq] at hi
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢; omega
      have hu'_nn : (fun i ↦ (u' i : ℝ)) ∈ nonnegOrthant (m + 2) :=
        mem_nonnegOrthant_iff.mpr fun i ↦ by
          have := huZ i; have : u i = 2 * u' i := congrFun hu_eq i
          have : 0 ≤ u' i := by omega
          exact_mod_cast this
      have hw'_nn : (fun i ↦ (w' i : ℝ)) ∈ nonnegOrthant (m + 2) :=
        mem_nonnegOrthant_iff.mpr fun i ↦ by
          have := hwZ i; have : w i = 2 * w' i := congrFun hw_eq i
          have : 0 ≤ w' i := by omega
          exact_mod_cast this
      rcases (pairVec_hilb a b).2.2 u' hu'_mem w' hw'_mem hu'_nn hw'_nn hpair_eq with h0 | h0
      · left; rw [hu_eq, h0, smul_zero]
      · right; rw [hw_eq, h0, smul_zero]
  have hcell_li : ∀ r S,
      LinearIndependent ℝ (fun v : cell r S ↦ fun i ↦ (v.1 i : ℝ)) := by
    intro r S
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hone_in : oneV ∈ cell r S := Finset.mem_insert_self _ _
    have hcoeff_one : c ⟨oneV, hone_in⟩ = 0 := by
      have hr := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      rw [Finset.sum_eq_single ⟨oneV, hone_in⟩] at hr
      · simpa [oneV, onesVec] using hr
      · intro v _ hne
        have hv' : v.1 ∈ (staircaseSimplex m S).image
            (fun w ↦ (2 : ℤ) • Fin.insertNth r 0 w) :=
          (Finset.mem_insert.mp v.2).resolve_left (fun h ↦ hne (Subtype.ext h))
        rcases Finset.mem_image.mp hv' with ⟨w, _, hw⟩
        rw [← hw]; simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    let g : (staircaseSimplex m S) → (Fin (m + 2) → ℤ) :=
      fun w ↦ (2 : ℤ) • Fin.insertNth r 0 w.1
    have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ Subtype.ext (by
      ext j; simpa [g] using congrFun h (r.succAbove j))
    have hg_mem : ∀ w : staircaseSimplex m S, g w ∈ cell r S := fun w ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ w.2)
    have hzero_st : ∑ w : staircaseSimplex m S,
        ((2 : ℝ) * c ⟨g w, hg_mem w⟩) • (fun j : Fin (m + 1) ↦ (w.1 j : ℝ)) = 0 := by
      ext j
      have hj := congrFun hc (r.succAbove j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      rw [← hj]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun w : staircaseSimplex m S ↦
          (⟨g w, hg_mem w⟩ : cell r S))) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h ↦ hg_inj (congrArg Subtype.val h))]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [g, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, Int.cast_mul,
          Int.cast_ofNat]
        ring
      · intro v _ hv_not
        rcases Finset.mem_insert.mp v.2 with hv1 | hv2
        · have hv_eq : v = ⟨oneV, hone_in⟩ := Subtype.ext hv1
          rw [hv_eq, hcoeff_one, zero_mul]
        · rcases Finset.mem_image.mp hv2 with ⟨w, hw, heq⟩
          exact (hv_not (Finset.mem_image.mpr
            ⟨⟨w, hw⟩, Finset.mem_univ _, Subtype.ext heq⟩)).elim
    have hli_s := Fintype.linearIndependent_iff.mp (staircaseSimplex_li S) _ hzero_st
    intro v
    rcases Finset.mem_insert.mp v.2 with hv1 | hv2
    · rw [show v = ⟨oneV, hone_in⟩ from Subtype.ext hv1]; exact hcoeff_one
    · rcases Finset.mem_image.mp hv2 with ⟨w, hw, heq⟩
      have h2c := hli_s ⟨w, hw⟩
      have hv_eq : v = ⟨g ⟨w, hw⟩, hg_mem ⟨w, hw⟩⟩ := Subtype.ext heq.symm
      rw [hv_eq]; linarith
  have hcell_span : ∀ r S, (Submodule.span ℤ (cell r S : Set (Fin (m + 2) → ℤ)) :
      Set (Fin (m + 2) → ℤ)) = (modFourLattice (m + 1) p : Set (Fin (m + 2) → ℤ)) := by
    intro r S; ext y; constructor
    · intro hy
      exact Submodule.span_le.mpr
        (show (cell r S : Set (Fin (m + 2) → ℤ)) ⊆
          (modFourLattice (m + 1) p).toIntSubmodule from hcell_sub r S) hy
    · intro hy
      have hdiff_mem : y - y r • oneV ∈ modFourLattice (m + 1) p :=
        (modFourLattice (m + 1) p).sub_mem hy
          ((modFourLattice (m + 1) p).zsmul_mem honeV_mem (y r))
      have heven : ∀ i, (2 : ℤ) ∣ y i - y r := fun i ↦ by
        obtain ⟨k1, hk1⟩ := (mem_modFourLattice_iff.mp hy).1 i
        obtain ⟨k2, hk2⟩ := (mem_modFourLattice_iff.mp hy).1 r
        exact ⟨k1 - k2, by omega⟩
      let y' : Fin (m + 1) → ℤ := fun j ↦ (y (r.succAbove j) - y r) / 2
      have hy_decomp : y = y r • oneV + (2 : ℤ) • Fin.insertNth r 0 y' := by
        ext i
        refine Fin.succAboveCases r ?_ (fun j ↦ ?_) i
        · simp [oneV, onesVec]
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, oneV, onesVec, mul_one,
            Fin.insertNth_apply_succAbove, y']
          have h := Int.mul_ediv_cancel' (heven (r.succAbove j))
          omega
      have hy'_cb : y' ∈ checkerboardLattice (m + 1) := by
        rw [mem_checkerboardLattice_iff]
        have hd4 := (mem_modFourLattice_iff.mp hdiff_mem).2
        let z : Fin (m + 2) → ℤ := Fin.insertNth r 0 y'
        have hdiff_eq : y - y r • oneV = (2 : ℤ) • z :=
          sub_eq_of_eq_add' hy_decomp
        rw [hdiff_eq] at hd4
        have hsum_ins : ∑ i : Fin (m + 2), ((2 : ℤ) • z) i =
            2 * ∑ j : Fin (m + 1), y' j := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          congr 1
          rw [Fin.sum_univ_succAbove _ r]
          simp [z]
        obtain ⟨k, hk⟩ := hd4
        rw [hsum_ins] at hk
        exact ⟨k - (p : ℤ) * z 0, by simp only [Pi.smul_apply, smul_eq_mul] at hk; linarith⟩
      have hy'_span :
          y' ∈ Submodule.span ℤ (staircaseSimplex m S : Set (Fin (m + 1) → ℤ)) := by
        change y' ∈ (Submodule.span ℤ (staircaseSimplex m S : Set (Fin (m + 1) → ℤ)) :
          Set (Fin (m + 1) → ℤ))
        rw [staircaseSimplex_span_int S]; exact hy'_cb
      let φ : (Fin (m + 1) → ℤ) →ₗ[ℤ] (Fin (m + 2) → ℤ) :=
        { toFun := fun w ↦ (2 : ℤ) • Fin.insertNth r 0 w
          map_add' := fun a b ↦ by
            ext i; refine Fin.succAboveCases r ?_ (fun j ↦ ?_) i <;> simp [mul_add]
          map_smul' := fun c a ↦ by
            ext i; refine Fin.succAboveCases r ?_ (fun j ↦ ?_) i <;> simp [mul_left_comm] }
      have hφ_mem : φ y' ∈ Submodule.span ℤ (cell r S : Set (Fin (m + 2) → ℤ)) := by
        have hmap := Submodule.mem_map_of_mem (f := φ) hy'_span
        rw [Submodule.map_span] at hmap
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨w, hw, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
      rw [hy_decomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _))) hφ_mem
  have hcover : (⋃ σ ∈ T, finsetCone σ) = nonnegOrthant (m + 2) := by
    ext y; simp only [Set.mem_iUnion, exists_prop, T, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨⟨r, S⟩, rfl⟩, hy⟩
      rw [mem_finsetCone_iff] at hy
      obtain ⟨c, hc0, rfl⟩ := hy
      rw [mem_nonnegOrthant_iff]; intro i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (hc0 v hv)
        (mem_nonnegOrthant_iff.mp (hcell_hilb r S v hv).2.1 i)
    · intro hy
      rw [mem_nonnegOrthant_iff] at hy
      obtain ⟨r, _, hr_min⟩ := Finset.exists_min_image Finset.univ y Finset.univ_nonempty
      let y' : Fin (m + 1) → ℝ := fun j ↦ (y (r.succAbove j) - y r) / 2
      have hy'_nn : y' ∈ nonnegOrthant (m + 1) := mem_nonnegOrthant_iff.mpr fun j ↦ by
        have := hr_min (r.succAbove j) (Finset.mem_univ _); dsimp [y']; linarith
      rw [← staircase_cover m] at hy'_nn
      simp only [Set.mem_iUnion, exists_prop, staircaseTriangulation_def, Finset.mem_image,
        Finset.mem_univ, true_and] at hy'_nn
      obtain ⟨_, ⟨S, rfl⟩, hy'_cone⟩ := hy'_nn
      rw [mem_finsetCone_iff] at hy'_cone
      obtain ⟨c', hc'0, hy'_eq⟩ := hy'_cone
      refine ⟨cell r S, ⟨(r, S), rfl⟩, ?_⟩
      rw [mem_finsetCone_iff]
      let g : (Fin (m + 1) → ℤ) → (Fin (m + 2) → ℤ) :=
        fun w ↦ (2 : ℤ) • Fin.insertNth r 0 w
      have hg_inj : Function.Injective g := fun w₁ w₂ h ↦ by
        ext j; simpa [g] using congrFun h (r.succAbove j)
      have hone_not_img : oneV ∉ (staircaseSimplex m S).image g := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
        have := congrFun hw r; simp [g, oneV, onesVec] at this
      let c : (Fin (m + 2) → ℤ) → ℝ := fun v ↦
        if v = oneV then y r
        else if h : ∃ w ∈ staircaseSimplex m S, g w = v then c' h.choose else 0
      refine ⟨c, fun v _ ↦ ?_, ?_⟩
      · by_cases h1 : v = oneV
        · simp only [c, h1, ↓reduceIte]; exact hy r
        · simp only [c, h1, ↓reduceIte]
          split_ifs with h2
          · exact hc'0 _ h2.choose_spec.1
          · exact le_refl _
      · rw [show cell r S = insert oneV ((staircaseSimplex m S).image g) from rfl,
          Finset.sum_insert hone_not_img,
          Finset.sum_image (fun a _ b _ h ↦ hg_inj h)]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have hc_one : c oneV = y r := by simp [c]
        have hc_img : ∀ w ∈ staircaseSimplex m S, c (g w) = c' w := fun w hw ↦ by
          have hne : g w ≠ oneV := fun heq ↦ hone_not_img (heq ▸ Finset.mem_image_of_mem g hw)
          have hex : ∃ w' ∈ staircaseSimplex m S, g w' = g w := ⟨w, hw, rfl⟩
          simp only [c, hne, ↓reduceIte, hex, ↓reduceDIte]
          congr 1; exact hg_inj hex.choose_spec.2
        rw [hc_one]
        refine Fin.succAboveCases r ?_ (fun j ↦ ?_) i
        · simp [oneV, onesVec, g]
        · have hj := congrFun hy'_eq j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
          have hsum_j : ∑ w ∈ staircaseSimplex m S, c (g w) * (g w (r.succAbove j) : ℝ) =
              2 * ∑ w ∈ staircaseSimplex m S, c' w * (w j : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            rw [hc_img w hw]
            simp only [g, Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove, Int.cast_mul,
              Int.cast_ofNat]
            ring
          rw [hsum_j, ← hj]; simp only [oneV, onesVec, Int.cast_one, mul_one, y']; ring
  -- Regularity via lifted staircase functionals
  let M : ℝ := 15 * ((m + 2 : ℕ) : ℝ) ^ 3
  have hM_pos : 0 < M := by positivity
  let ω : (Fin (m + 2) → ℤ) → ℝ := fun v ↦
    if v = oneV then 0 else M + stairOmega (fun i ↦ v i / 2)
  refine ⟨T, ?_, ?_, ?_, ?_, hcover, ⟨ω, ?_⟩⟩
  · intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨⟨r, S⟩, _, rfl⟩; exact hcell_sub r S
  · intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨⟨r, S⟩, _, rfl⟩; exact hcell_hilb r S
  · intro σ hσ; rcases Finset.mem_image.mp hσ with ⟨⟨r, S⟩, _, rfl⟩; exact hcell_li r S
  · intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨⟨r, S⟩, _, rfl⟩; exact hcell_span r S
  · intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨⟨r, S⟩, _, rfl⟩
    let S₂ := liftStairSet r S
    let shift : (Fin (m + 2) → ℝ) →ₗ[ℝ] (Fin (m + 2) → ℝ) :=
      { toFun := fun y i ↦ y i - y r
        map_add' := fun x y ↦ by ext i; simp; ring
        map_smul' := fun c x ↦ by ext i; simp [mul_sub] }
    let sumLin : (Fin (m + 2) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ∑ i, y i
        map_add' := fun x y ↦ Finset.sum_add_distrib
        map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
    let l : (Fin (m + 2) → ℝ) →ₗ[ℝ] ℝ :=
      ((1 / 2 : ℝ) • stairLin S₂ + (M / 4) • sumLin).comp shift
    have hl_one : l (fun i ↦ (oneV i : ℝ)) = 0 := by
      have hsh : shift (fun i ↦ (oneV i : ℝ)) = 0 := by ext i; simp [shift, oneV, onesVec]
      simp [l, hsh]
    have hl_pair_zero : ∀ a b : Fin (m + 2), a ≠ r → b ≠ r →
        l (fun i ↦ (((2 : ℤ) • pairVec a b) i : ℝ)) =
          M + stairLin S₂ (fun i ↦ (pairVec a b i : ℝ)) := fun a b har hbr ↦ by
      have hvr : pairVec a b r = 0 := by
        simp [pairVec_apply, har.symm, hbr.symm]
      have hsh : shift (fun i ↦ (((2 : ℤ) • pairVec a b) i : ℝ)) =
          (2 : ℝ) • (fun i ↦ (pairVec a b i : ℝ)) := by
        ext i; simp [shift, hvr]
      have hsum : sumLin (fun i ↦ (pairVec a b i : ℝ)) = 2 := by
        simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk]
        exact_mod_cast pairVec_sum a b
      simp only [l, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hsh, map_smul, hsum]
      ring
    have hdiv2 : ∀ a b : Fin (m + 2), (fun i ↦ (((2 : ℤ) • pairVec a b) i / 2 : ℤ)) =
        pairVec a b := fun a b ↦ by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]
      exact Int.mul_ediv_cancel_left _ (by decide)
    have hne_one : ∀ a b : Fin (m + 2), (2 : ℤ) • pairVec a b ≠ oneV := fun a b heq ↦ by
      have h0 := congrFun heq 0; simp only [Pi.smul_apply, smul_eq_mul, oneV, onesVec] at h0; omega
    obtain ⟨hlift_in, hlift_only⟩ := liftStairSet_spec r S
    refine ⟨l, fun v hv ↦ ?_, fun τ hτ v hv hv_not ↦ ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp [ω, hl_one]
      · rcases Finset.mem_image.mp hv' with ⟨w, hw, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
        rw [stairVert_def, insertNth_zero_pairVec]
        set a := r.succAbove (stairP S t); set b := r.succAbove (stairQ S t)
        rw [hl_pair_zero a b (Fin.succAbove_ne r _) (Fin.succAbove_ne r _)]
        simp only [ω, hne_one a b, ↓reduceIte, hdiv2 a b]
        have hmem2 := hlift_in t
        rcases Finset.mem_image.mp hmem2 with ⟨t', _, ht'⟩
        rw [← ht', stairLin_eq_omega_of_mem S₂ t']
    · rcases Finset.mem_image.mp hτ with ⟨⟨r', S'⟩, _, rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (hv_not (Finset.mem_insert_self _ _)).elim
      · rcases Finset.mem_image.mp hv' with ⟨w, hw, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨t', _, rfl⟩
        rw [stairVert_def, insertNth_zero_pairVec] at hv_not ⊢
        set a := r'.succAbove (stairP S' t'); set b := r'.succAbove (stairQ S' t')
        have hab : a ≤ b := r'.succAbove_le_succAbove_iff.mpr (stairP_le_stairQ S' t')
        simp only [ω, hne_one a b, ↓reduceIte, hdiv2 a b]
        by_cases hr_hit : a = r ∨ b = r
        · have hvr_ge : (2 : ℝ) ≤ (((2 : ℤ) • pairVec a b) r : ℝ) := by
            have h1 : (1 : ℤ) ≤ pairVec a b r := by
              simp only [pairVec_apply, Pi.single_apply]
              rcases hr_hit with rfl | rfl <;> split_ifs <;> omega
            have h2 : (2 : ℤ) ≤ ((2 : ℤ) • pairVec a b) r := by
              simp only [Pi.smul_apply, smul_eq_mul]; omega
            exact_mod_cast h2
          have hvr_le : (((2 : ℤ) • pairVec a b) r : ℝ) ≤ 4 := by
            have h1 : pairVec a b r ≤ 2 := by
              simp only [pairVec_apply, Pi.single_apply]; split_ifs <;> omega
            have h2 : ((2 : ℤ) • pairVec a b) r ≤ 4 := by
              simp only [Pi.smul_apply, smul_eq_mul]; omega
            exact_mod_cast h2
          let ysh : Fin (m + 2) → ℝ := shift (fun i ↦ (((2 : ℤ) • pairVec a b) i : ℝ))
          have hsum_sh : sumLin ysh ≤ -4 := by
            have hsum_v : ∑ i : Fin (m + 2), (((2 : ℤ) • pairVec a b) i : ℝ) = 4 := by
              have : ∑ i : Fin (m + 2), ((2 : ℤ) • pairVec a b) i = 4 := by
                simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, pairVec_sum]; norm_num
              exact_mod_cast this
            have hm4 : (4 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
              exact_mod_cast (show 4 ≤ m + 2 by omega)
            simp only [sumLin, ysh, shift, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib,
              hsum_v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            nlinarith
          have hcoord_abs : ∀ i : Fin (m + 2), |ysh i| ≤ 4 := fun i ↦ by
            have hvi0 : (0 : ℝ) ≤ (((2 : ℤ) • pairVec a b) i : ℝ) := by
              have := mem_nonnegOrthant_iff.mp (pairVec_nonneg a b) i
              simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]; linarith
            have hvi4 : (((2 : ℤ) • pairVec a b) i : ℝ) ≤ 4 := by
              have h1 : pairVec a b i ≤ 2 := by
                simp only [pairVec_apply, Pi.single_apply]; split_ifs <;> omega
              have h2 : ((2 : ℤ) • pairVec a b) i ≤ 4 := by
                simp only [Pi.smul_apply, smul_eq_mul]; omega
              exact_mod_cast h2
            simp only [ysh, shift, LinearMap.coe_mk, AddHom.coe_mk]
            rw [abs_le]; constructor <;> linarith
          have hlin_bd := stairLin_bound S₂ (by norm_num : (0 : ℝ) ≤ 4) hcoord_abs
          have hom_nn := stairOmega_nonneg (pairVec a b)
          have hcube_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) ^ 3 := by positivity
          have hl_eval : l (fun i ↦ (((2 : ℤ) • pairVec a b) i : ℝ)) =
              (1 / 2 : ℝ) * stairLin S₂ ysh + (M / 4) * sumLin ysh := rfl
          rw [hl_eval]
          nlinarith
        · push Not at hr_hit
          rw [hl_pair_zero a b hr_hit.1 hr_hit.2]
          have hnot_S2 : pairVec a b ∉ staircaseSimplex (m + 1) S₂ := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨t₂, _, ht₂⟩
            have hpq := (pairVec_eq_iff (stairP_le_stairQ S₂ t₂) hab).mp ht₂
            rcases hlift_only t₂ with h1 | h2 | ⟨t, hp_t, hq_t⟩
            · exact hr_hit.1 (hpq.1 ▸ h1)
            · exact hr_hit.2 (hpq.2 ▸ h2)
            · apply hv_not
              refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨stairVert S t, Finset.mem_image_of_mem _ (Finset.mem_univ t), ?_⟩)
              rw [stairVert_def, insertNth_zero_pairVec, ← hp_t, ← hq_t, hpq.1, hpq.2]
          linarith [stairLin_lt_omega_of_not_mem S₂ hab hnot_S2]

end Matrix
