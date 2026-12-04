module

public import PaperLib.MeasureTheory.Geometric.BesselRieszCapacity
public import PaperLib.MeasureTheory.Geometric.ModulusIntervalTree

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Frostman's Lemma and Hausdorff Dimension for Modulus-Commensurate Parameterizations

This module proves compact, analytic, and Borel Frostman's lemma, Davies–Howroyd compact-subset
extraction, Frostman null-set equivalence, and the Frostman measure and Bessel–Riesz capacity
supremum characterizations of Hausdorff dimension on Borel metric spaces `X` admitting a
surjective modulus-commensurate parameterization `φ : ℝ≥0 → X` without assuming concavity or a
doubling condition on the modulus `γ` (following J. D. Howroyd 1995, *Proc. London Math. Soc.*
(3) 70, 581–604; S. J. Taylor and N. A. Watson 1985, *Math. Proc. Cambridge Philos. Soc.* 97,
325–344; and P. Mörters and Y. Peres 2010, *Brownian Motion*, Ch. 4).

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

All declarations below are in the `MeasureTheory` namespace:

- `IsModulusCommensurate.exists_frostmanMeasure_of_isCompact`: compact Frostman's lemma producing
  a global `α`-Frostman Borel probability measure supported on `K`.
- `IsModulusCommensurate.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet`,
  `IsModulusCommensurate.exists_isCompact_subset_hausdorffMeasure_pos_of_measurableSet`:
  Davies–Howroyd compact-subset extraction for analytic and Borel sets of positive `α`-Hausdorff
  measure.
- `IsModulusCommensurate.exists_frostmanMeasure_of_analyticSet`,
  `IsModulusCommensurate.exists_frostmanMeasure_of_measurableSet`,
  `IsModulusCommensurate.hausdorffMeasure_eq_zero_iff_of_analyticSet`,
  `IsModulusCommensurate.hausdorffMeasure_eq_zero_iff_of_measurableSet`: analytic and Borel
  Frostman's lemma and Frostman null-set equivalence.
- `IsModulusCommensurate.dimH_eq_iSup_isFrostmanMeasure_top`,
  `IsModulusCommensurate.dimH_eq_iSup_isFrostmanMeasure`,
  `IsModulusCommensurate.dimH_eq_iSup_besselRieszCapacity_pos`: Frostman measure and Bessel–Riesz
  capacity supremum characterizations of Hausdorff dimension for Borel sets.
- `exists_frostmanMeasure_unitInterval_nnreal`,
  `not_exists_frostmanMeasure_singleton_zero_nnreal`: positive and negative sharpness benchmarks
  on `ℝ≥0`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-! ### Compact Frostman's Lemma on Modulus-Commensurate Spaces -/

section CompactFrostman

variable {X : Type*}

private noncomputable def descFinset [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (m : ℕ)
    (Q : ModulusTreeCell h hB) (hQm : Q.1 ≤ m) : Finset (ModulusLevelIdx h hB m) := by
  classical
  exact Finset.univ.filter fun i ↦ modulusCellAncestor (⟨m, i⟩ : ModulusTreeCell h hB) Q.1 hQm = Q

private lemma mem_descFinset_iff [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} {m : ℕ}
    {Q : ModulusTreeCell h hB} {hQm : Q.1 ≤ m} {i : ModulusLevelIdx h hB m} :
    i ∈ descFinset m Q hQm ↔ modulusCellAncestor (⟨m, i⟩ : ModulusTreeCell h hB) Q.1 hQm = Q := by
  classical simp [descFinset]

private noncomputable def initWeight [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (α : ℝ) (K : Set X) (m : ℕ)
    (i : ModulusLevelIdx h hB m) : ℝ≥0∞ := by
  classical
  exact if (K ∩ modulusCellSet (⟨m, i⟩ : ModulusTreeCell h hB)).Nonempty then
    modulusCellWeight α (⟨m, i⟩ : ModulusTreeCell h hB) else 0

private noncomputable def rescaleAtLevel [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (α : ℝ)
    {m k : ℕ} (hk : k ≤ m) (w : ModulusLevelIdx h hB m → ℝ≥0∞)
    (i : ModulusLevelIdx h hB m) : ℝ≥0∞ :=
  let Q := modulusCellAncestor (⟨m, i⟩ : ModulusTreeCell h hB) k hk
  let S := ∑ d ∈ descFinset m Q hk, w d
  if modulusCellWeight α Q < S then w i * (modulusCellWeight α Q / S) else w i

private noncomputable def pushDownWeight [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (α : ℝ) (K : Set X)
    (m : ℕ) : ℕ → ModulusLevelIdx h hB m → ℝ≥0∞
  | 0 => initWeight α K m
  | j + 1 =>
    if j + 1 ≤ m then
      rescaleAtLevel α (Nat.sub_le m (j + 1)) (pushDownWeight α K m j)
    else pushDownWeight α K m j

private lemma rescaleAtLevel_le [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (α : ℝ) {m k : ℕ} (hk : k ≤ m)
    (w : ModulusLevelIdx h hB m → ℝ≥0∞) (i : ModulusLevelIdx h hB m) :
    rescaleAtLevel α hk w i ≤ w i := by
  dsimp only [rescaleAtLevel]; split_ifs with hlt
  · exact (mul_le_mul_right (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hlt.le)) _).trans_eq
      (mul_one _)
  · exact le_rfl

private lemma rescaleAtLevel_sum_eq [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (α : ℝ) {m k : ℕ} (hk : k ≤ m)
    {w : ModulusLevelIdx h hB m → ℝ≥0∞} (hw : ∀ i, w i ≠ ⊤)
    (Q : ModulusTreeCell h hB) (hQl : Q.1 = k) :
    ∑ i ∈ descFinset m Q (hQl ▸ hk), rescaleAtLevel α hk w i =
      min (∑ i ∈ descFinset m Q (hQl ▸ hk), w i) (modulusCellWeight α Q) := by
  rcases Q with ⟨k', q⟩; dsimp only at hQl; subst hQl
  have hcongr : ∑ i ∈ descFinset m ⟨k', q⟩ hk, rescaleAtLevel α hk w i =
      ∑ i ∈ descFinset m ⟨k', q⟩ hk,
        if modulusCellWeight α ⟨k', q⟩ < ∑ d ∈ descFinset m ⟨k', q⟩ hk, w d then
          w i * (modulusCellWeight α ⟨k', q⟩ / ∑ d ∈ descFinset m ⟨k', q⟩ hk, w d) else w i :=
    Finset.sum_congr rfl fun i hi ↦ by simp only [rescaleAtLevel, mem_descFinset_iff.mp hi]
  rw [hcongr]
  by_cases hlt : modulusCellWeight α ⟨k', q⟩ < ∑ d ∈ descFinset m ⟨k', q⟩ hk, w d
  · simp only [hlt, ↓reduceIte, ← Finset.sum_mul, min_eq_right hlt.le]
    rw [mul_comm, ENNReal.div_mul_cancel (lt_of_le_of_lt zero_le hlt).ne'
      (ENNReal.sum_ne_top.mpr fun d _ ↦ hw d)]
  · simp only [hlt, ↓reduceIte, min_eq_left (not_lt.mp hlt)]

private lemma pushDownWeight_ne_top [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α)
    (K : Set X) (m : ℕ) : ∀ j (i : ModulusLevelIdx h hB m), pushDownWeight α K m j i ≠ ⊤
  | 0, i => by
    classical dsimp only [pushDownWeight, initWeight]; split_ifs
    · rw [modulusCellWeight_apply]
      exact ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  | j + 1, i => by
    dsimp only [pushDownWeight]; split_ifs
    · exact ne_top_of_le_ne_top (pushDownWeight_ne_top hα K m j i) (rescaleAtLevel_le α _ _ i)
    · exact pushDownWeight_ne_top hα K m j i

private lemma pushDownWeight_zero_of_disjoint [PseudoMetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ}
    {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (α : ℝ) (K : Set X)
    (m : ℕ) : ∀ j (i : ModulusLevelIdx h hB m),
      ¬ (K ∩ modulusCellSet (⟨m, i⟩ : ModulusTreeCell h hB)).Nonempty →
        pushDownWeight α K m j i = 0
  | 0, i, hi => by classical simp [pushDownWeight, initWeight, hi]
  | j + 1, i, hi => by
    dsimp only [pushDownWeight]; split_ifs
    · exact le_bot_iff.mp ((rescaleAtLevel_le α _ _ i).trans_eq
        (pushDownWeight_zero_of_disjoint α K m j i hi))
    · exact pushDownWeight_zero_of_disjoint α K m j i hi

private lemma descFinset_self [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} (m : ℕ)
    (q : ModulusLevelIdx h hB m) :
    descFinset m (⟨m, q⟩ : ModulusTreeCell h hB) le_rfl = {q} := by
  ext i; rw [mem_descFinset_iff, modulusCellAncestor_self, Finset.mem_singleton]
  exact ⟨fun hEq ↦ eq_of_heq (Sigma.mk.inj_iff.mp hEq).2, fun hEq ↦ by subst hEq; rfl⟩

private lemma pushDownWeight_sum_le [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α)
    (K : Set X) (m : ℕ) : ∀ j (Q : ModulusTreeCell h hB), m - j ≤ Q.1 → ∀ (hhi : Q.1 ≤ m),
      ∑ i ∈ descFinset m Q hhi, pushDownWeight α K m j i ≤ modulusCellWeight α Q := by
  intro j; induction j with
  | zero =>
    rintro ⟨k, q⟩ hlo hhi
    have hkm : k = m := le_antisymm hhi hlo; subst hkm
    rw [descFinset_self k q, Finset.sum_singleton]
    classical
    dsimp only [pushDownWeight, initWeight]
    split_ifs <;> [exact le_rfl; exact zero_le]
  | succ j ih =>
    intro Q hlo hhi
    dsimp only [pushDownWeight]; split_ifs with hj1
    · rcases eq_or_lt_of_le hlo with hEq | _
      · rw [show hhi = (hEq.symm ▸ Nat.sub_le m (j + 1)) from Subsingleton.elim _ _,
          rescaleAtLevel_sum_eq α (Nat.sub_le m (j + 1)) (pushDownWeight_ne_top hα K m j) Q
            hEq.symm]
        exact min_le_right _ _
      · exact (Finset.sum_le_sum fun i _ ↦ rescaleAtLevel_le α _ _ i).trans
          (ih Q (by omega) hhi)
    · exact ih Q (by omega) hhi

private lemma exists_saturated_ancestor [MetricSpace X] {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ}
    {h : IsModulusCommensurate φ γ c₁ c₂} {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α)
    (K : Set X) (m : ℕ) : ∀ j, j ≤ m → ∀ (i : ModulusLevelIdx h hB m),
      (K ∩ modulusCellSet (⟨m, i⟩ : ModulusTreeCell h hB)).Nonempty →
      ∃ k, m - j ≤ k ∧ ∃ hkm : k ≤ m, ∃ Q : ModulusTreeCell h hB,
        Q = modulusCellAncestor (⟨m, i⟩ : ModulusTreeCell h hB) k hkm ∧
        ∃ hQm : Q.1 ≤ m,
          ∑ d ∈ descFinset m Q hQm, pushDownWeight α K m j d = modulusCellWeight α Q := by
  intro j; induction j with
  | zero =>
    intro _ i hi
    refine ⟨m, by omega, le_rfl, ⟨m, i⟩, (modulusCellAncestor_self _).symm, le_rfl, ?_⟩
    rw [descFinset_self m i, Finset.sum_singleton]
    classical simp [pushDownWeight, initWeight, hi]
  | succ j ih =>
    intro hj1 i hi
    have hstep : pushDownWeight (h := h) (hB := hB) α K m (j + 1) =
        rescaleAtLevel (h := h) (hB := hB) α (Nat.sub_le m (j + 1))
          (pushDownWeight (h := h) (hB := hB) α K m j) := by
      simp [pushDownWeight, hj1]
    let hk₀ : m - (j + 1) ≤ m := Nat.sub_le m (j + 1)
    let Q₀ := modulusCellAncestor (⟨m, i⟩ : ModulusTreeCell h hB) (m - (j + 1)) hk₀
    have hQ₀m : Q₀.1 ≤ m := hk₀
    by_cases hgt : modulusCellWeight α Q₀ < ∑ d ∈ descFinset m Q₀ hQ₀m, pushDownWeight α K m j d
    · refine ⟨m - (j + 1), le_rfl, hk₀, Q₀, rfl, hQ₀m, ?_⟩
      rw [hstep, rescaleAtLevel_sum_eq α hk₀ (pushDownWeight_ne_top hα K m j) Q₀ rfl,
        min_eq_right hgt.le]
    · obtain ⟨k, hklo, hkhi, Qk, hQk_eq, hQkm, hsat⟩ := ih (by omega) i hi
      refine ⟨k, by omega, hkhi, Qk, hQk_eq, hQkm, ?_⟩
      have hkl : m - (j + 1) ≤ Qk.1 := by rw [hQk_eq, modulusCellAncestor_fst]; omega
      have hcongr : ∑ d ∈ descFinset m Qk hQkm, pushDownWeight α K m (j + 1) d =
          ∑ d ∈ descFinset m Qk hQkm, pushDownWeight α K m j d :=
        Finset.sum_congr rfl fun d hd ↦ by
          have hanc_d :
              modulusCellAncestor (⟨m, d⟩ : ModulusTreeCell h hB) (m - (j + 1)) hk₀ = Q₀ := by
            calc modulusCellAncestor (⟨m, d⟩ : ModulusTreeCell h hB) (m - (j + 1)) hk₀
                = modulusCellAncestor (modulusCellAncestor ⟨m, d⟩ Qk.1 hQkm) (m - (j + 1)) hkl :=
                  (modulusCellAncestor_trans ⟨m, d⟩ hkl hQkm).symm
              _ = modulusCellAncestor Qk (m - (j + 1)) hkl := by
                  congr 1; exact mem_descFinset_iff.mp hd
              _ = Q₀ := by
                  subst hQk_eq; exact modulusCellAncestor_trans ⟨m, i⟩ (by omega) hkhi
          rw [hstep]; simp only [rescaleAtLevel, hanc_d, hgt, ↓reduceIte]
      exact hcongr.trans hsat

private noncomputable def approxAtom [PseudoMetricSpace X] [MeasurableSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    {B : ℝ} {hB : 0 < B} (α : ℝ) (K : Set X) (m : ℕ)
    (i : ModulusLevelIdx h hB m) : Measure X := by
  classical
  exact if hne : (K ∩ modulusCellSet (⟨m, i⟩ : ModulusTreeCell h hB)).Nonempty then
    pushDownWeight α K m m i • Measure.dirac (Classical.choose hne) else 0

private noncomputable def approxMeasure [PseudoMetricSpace X] [MeasurableSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    {B : ℝ} (hB : 0 < B) (α : ℝ) (K : Set X) (m : ℕ) : Measure X :=
  Measure.sum (approxAtom (h := h) (hB := hB) α K m)

private lemma approxMeasure_apply [PseudoMetricSpace X] [MeasurableSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    {B : ℝ} {hB : 0 < B} (α : ℝ) (K : Set X) (m : ℕ) {s : Set X} (hs : MeasurableSet s) :
    approxMeasure h hB α K m s = ∑ i : ModulusLevelIdx h hB m, approxAtom α K m i s := by
  rw [approxMeasure, Measure.sum_apply _ hs, tsum_fintype]

private lemma approxMeasure_apply_cellSet [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    (hsurj : Function.Surjective φ) {B : ℝ} {hB : 0 < B} (α : ℝ) (K : Set X) (m : ℕ)
    (Q : ModulusTreeCell h hB) (hQm : Q.1 ≤ m) :
    approxMeasure h hB α K m (modulusCellSet Q) =
      ∑ i ∈ descFinset m Q hQm, pushDownWeight α K m m i := by
  classical
  have hmeas := measurableSet_modulusCellSet hsurj Q
  rw [approxMeasure_apply α K m hmeas,
    ← Finset.sum_subset (Finset.subset_univ (descFinset m Q hQm))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [approxAtom]; split_ifs with hne
    · have hmem : Classical.choose hne ∈ modulusCellSet Q :=
        mem_descFinset_iff.mp hi ▸
          modulusCellSet_subset_modulusCellAncestor ⟨m, i⟩ hQm (Classical.choose_spec hne).2
      simp [Measure.dirac_apply' _ hmeas, hmem]
    · simp [pushDownWeight_zero_of_disjoint α K m m i hne]
  · intro i _ hinot
    dsimp only [approxAtom]; split_ifs with hne
    · have hdisj : Disjoint (modulusCellSet (⟨m, i⟩ : ModulusTreeCell h hB))
          (modulusCellSet Q) := by
        by_contra hnd
        obtain ⟨x, hxi, hxQ⟩ := Set.not_disjoint_iff_nonempty_inter.mp hnd
        exact hinot (mem_descFinset_iff.mpr (eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
          ⟨x, modulusCellSet_subset_modulusCellAncestor ⟨m, i⟩ hQm hxi, hxQ⟩))
      simp [Measure.dirac_apply' _ hmeas,
        Set.disjoint_left.mp hdisj (Classical.choose_spec hne).2]
    · simp

private lemma approxMeasure_compl_eq_zero [PseudoMetricSpace X] [MeasurableSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    {B : ℝ} {hB : 0 < B} (α : ℝ) {K : Set X} (hK : MeasurableSet K) (m : ℕ) :
    approxMeasure h hB α K m Kᶜ = 0 := by
  classical
  rw [approxMeasure_apply α K m hK.compl]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  dsimp only [approxAtom]; split_ifs with hne
  · simp [Measure.dirac_apply' _ hK.compl, (Classical.choose_spec hne).1]
  · simp

private lemma approxMeasure_univ_le_one [MetricSpace X] [MeasurableSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α) (K : Set X) (m : ℕ) :
    approxMeasure h hB α K m univ ≤ 1 := by
  classical
  have h0m : (modulusRootCell h hB).1 ≤ m := Nat.zero_le m
  have hroot : descFinset m (modulusRootCell h hB) h0m = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun i ↦ mem_descFinset_iff.mpr ?_
    obtain ⟨x, hx⟩ := modulusCellSet_nonempty (⟨m, i⟩ : ModulusTreeCell h hB)
    have hxroot : x ∈ modulusCellSet (modulusRootCell h hB) := by
      rw [modulusCellSet_rootCell]; exact modulusCellSet_subset_modulusBaseSet ⟨m, i⟩ hx
    exact eq_of_level_eq_of_modulusCellSet_inter_nonempty rfl
      ⟨x, modulusCellSet_subset_modulusCellAncestor ⟨m, i⟩ h0m hx, hxroot⟩
  have huniv : approxMeasure h hB α K m univ =
      ∑ i : ModulusLevelIdx h hB m, pushDownWeight α K m m i := by
    rw [approxMeasure_apply α K m MeasurableSet.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [approxAtom]; split_ifs with hne
    · simp
    · simp [pushDownWeight_zero_of_disjoint α K m m i hne]
  rw [huniv, ← hroot]
  exact (pushDownWeight_sum_le hα K m m (modulusRootCell h hB)
    (by simp [modulusRootCell_fst]) h0m).trans_eq (modulusCellWeight_rootCell h hB α)

private lemma treeContent_le_approxMeasure_univ [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    (hsurj : Function.Surjective φ) {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α)
    {K : Set X} (hKsub : K ⊆ modulusBaseSet φ B) (m : ℕ) :
    modulusTreeContent h hB α K ≤ approxMeasure h hB α K m univ := by
  classical
  let 𝒰 : Set (ModulusTreeCell h hB) :=
    {Q | Q.1 ≤ m ∧ approxMeasure h hB α K m (modulusCellSet Q) = modulusCellWeight α Q}
  have hcov : K ⊆ ⋃ Q ∈ 𝒰, modulusCellSet Q := fun x hxK ↦ by
    obtain ⟨i, hxi⟩ := exists_modulusLevelIdx_of_mem_modulusBaseSet m (hKsub hxK)
    obtain ⟨k, _, hkm, Q, hQeq, hQm, hsat⟩ :=
      exists_saturated_ancestor hα K m m le_rfl i ⟨x, hxK, hxi⟩
    exact mem_iUnion₂.mpr ⟨Q, ⟨hQm, (approxMeasure_apply_cellSet hsurj α K m Q hQm).trans hsat⟩,
      hQeq ▸ modulusCellSet_subset_modulusCellAncestor ⟨m, i⟩ hkm hxi⟩
  obtain ⟨ℳ, hℳ𝒰, hℳcov, hℳdisj, _, _⟩ := exists_pairwiseDisjoint_modulusTreeSubcover α 𝒰
  rw [modulusTreeContent_def]
  refine (iInf₂_le ℳ (hcov.trans hℳcov)).trans ?_
  have hfin : ℳ.Finite := by
    have hsub : ℳ ⊆ {Q : ModulusTreeCell h hB | Q.1 ≤ m} := fun Q hQ ↦ (hℳ𝒰 hQ).1
    refine Set.Finite.subset ?_ hsub
    have hbiU : {Q : ModulusTreeCell h hB | Q.1 ≤ m} =
        ⋃ k ∈ Finset.range (m + 1),
          range (fun i : ModulusLevelIdx h hB k ↦ (⟨k, i⟩ : ModulusTreeCell h hB)) := by
      ext ⟨k, i⟩; simp
    rw [hbiU]; exact (Finset.finite_toSet _).biUnion fun _ _ ↦ finite_range _
  lift ℳ to Finset (ModulusTreeCell h hB) using hfin
  have hsum_sort : (∑ Q : (ℳ : Set (ModulusTreeCell h hB)), modulusCellWeight α Q.1) =
      ∑ Q ∈ ℳ, modulusCellWeight α Q := Finset.sum_coe_sort ℳ (modulusCellWeight α)
  rw [tsum_fintype, hsum_sort, Finset.sum_congr rfl fun Q hQ ↦ (hℳ𝒰 hQ).2.symm,
    ← measure_biUnion_finset hℳdisj (fun Q _ ↦ measurableSet_modulusCellSet hsurj Q)]
  exact measure_mono (subset_univ _)

private lemma approxMeasure_ball_le [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} {h : IsModulusCommensurate φ γ c₁ c₂}
    (hsurj : Function.Surjective φ) {B : ℝ} {hB : 0 < B} {α : ℝ} (hα : 0 ≤ α)
    {K : Set X} (hKsub : K ⊆ modulusBaseSet φ B) (hKm : MeasurableSet K) {x : X} {r : ℝ} (m : ℕ)
    (hm : c₁ * γ B * (2 : ℝ) ^ (-(m : ℤ)) ≤ r) :
    approxMeasure h hB α K m (Metric.ball x r) ≤
      5 * ENNReal.ofReal (2 / (c₁ * γ B)) ^ α * ENNReal.ofReal r ^ α := by
  classical
  set cR : ℝ := c₁ * γ B; have hcR_pos : 0 < cR := mul_pos h.c₁_pos (h.gamma_pos_of_pos hB)
  by_cases hge : cR ≤ r
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 / cR) ^ α * ENNReal.ofReal r ^ α := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hα, ← ENNReal.ofReal_mul (by positivity)]
      have h2 : (1 : ℝ) ≤ (2 / cR) * r := by
        have : cR / cR ≤ (2 / cR) * r := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]; nlinarith [inv_pos.mpr hcR_pos]
        rwa [div_self hcR_pos.ne'] at this
      simpa using ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h2) hα
    exact ((measure_mono (subset_univ _)).trans (approxMeasure_univ_le_one hα K m)).trans
      ((h1.trans (by simpa using mul_le_mul_left (by norm_num : (1 : ℝ≥0∞) ≤ 5) _)).trans_eq
        (mul_assoc ..).symm)
  push Not at hge
  have hS : ∃ k : ℕ, cR * (2 : ℝ) ^ (-(k : ℤ)) ≤ r := ⟨m, hm⟩
  let k := Nat.find hS; have hk_le : cR * (2 : ℝ) ^ (-(k : ℤ)) ≤ r := Nat.find_spec hS
  have hkm : k ≤ m := Nat.find_min' hS hm
  have hk_pos : 0 < k := by
    by_contra hk0; rw [Nat.eq_zero_of_not_pos hk0] at hk_le; norm_num at hk_le; linarith
  let k' : ℕ := k - 1; have hk'm : k' ≤ m := by omega
  have hr_lt : r ≤ cR * (2 : ℝ) ^ (-(k' : ℤ)) :=
    le_of_not_ge (Nat.find_min hS (Nat.sub_lt hk_pos zero_lt_one))
  let ℱ : Finset (ModulusLevelIdx h hB k') :=
    Finset.univ.filter fun i ↦
      (Metric.ball x r ∩ modulusCellSet (⟨k', i⟩ : ModulusTreeCell h hB)).Nonempty
  have hcov : K ∩ Metric.ball x r ⊆
      ⋃ i ∈ ℱ, modulusCellSet (⟨k', i⟩ : ModulusTreeCell h hB) :=
    fun y ⟨hyK, hyB⟩ ↦ by
      obtain ⟨i, hyi⟩ := exists_modulusLevelIdx_of_mem_modulusBaseSet k' (hKsub hyK)
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨y, hyB, hyi⟩⟩, hyi⟩
  have hcard : ℱ.card ≤ 5 := card_modulusLevelIdx_inter_ball_le hsurj k' x hr_lt
  have hw_le : (2 : ℝ) ^ (-(k' : ℤ)) ≤ (2 / cR) * r := by
    have heq : (2 : ℝ) ^ (-(k' : ℤ)) = 2 * (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [show -(k' : ℤ) = -(k : ℤ) + 1 by omega, zpow_add₀ (by norm_num), zpow_one, mul_comm]
    rw [heq, div_mul_eq_mul_div, le_div_iff₀ hcR_pos]; linarith
  have hB_eq : approxMeasure h hB α K m (Metric.ball x r) =
      approxMeasure h hB α K m (K ∩ Metric.ball x r) := by
    refine le_antisymm ?_ (measure_mono inter_subset_right)
    have hsplit : Metric.ball x r ⊆ (K ∩ Metric.ball x r) ∪ Kᶜ := fun y hy ↦
      if hyK : y ∈ K then Or.inl ⟨hyK, hy⟩ else Or.inr hyK
    exact ((measure_mono hsplit).trans (measure_union_le _ _)).trans_eq
      (by rw [approxMeasure_compl_eq_zero α hKm m, add_zero])
  calc approxMeasure h hB α K m (Metric.ball x r)
      = approxMeasure h hB α K m (K ∩ Metric.ball x r) := hB_eq
    _ ≤ ∑ i ∈ ℱ, approxMeasure h hB α K m (modulusCellSet (⟨k', i⟩ : ModulusTreeCell h hB)) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le ℱ _)
    _ ≤ ∑ _i ∈ ℱ, ENNReal.ofReal ((2 / cR) * r) ^ α := Finset.sum_le_sum fun i _ ↦ by
        rw [approxMeasure_apply_cellSet hsurj α K m ⟨k', i⟩ hk'm]
        exact (pushDownWeight_sum_le hα K m m ⟨k', i⟩ (by simp) hk'm).trans
          (by simpa [modulusCellWeight_apply] using
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hw_le) hα)
    _ = (ℱ.card : ℝ≥0∞) * (ENNReal.ofReal (2 / cR) ^ α * ENNReal.ofReal r ^ α) := by
        simp [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 / cR),
          ENNReal.mul_rpow_of_nonneg _ _ hα]
    _ ≤ 5 * ENNReal.ofReal (2 / cR) ^ α * ENNReal.ofReal r ^ α :=
        (mul_le_mul_left (by exact_mod_cast hcard) _).trans_eq (mul_assoc ..).symm

/-- **Compact Frostman's Lemma on Modulus-Commensurate Spaces**: for any Borel metric space `X`
admitting a surjective modulus-commensurate parameterization `φ : ℝ≥0 → X`, exponent `0 ≤ α`, and
compact subset `K ⊆ X` with `0 < μH[α] K`, there exists a Borel probability measure `ν` supported
on `K` (`ν Kᶜ = 0`) that is a global `α`-Frostman measure (`IsFrostmanMeasure ν α C ⊤`). -/
theorem IsModulusCommensurate.exists_frostmanMeasure_of_isCompact
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {α : ℝ} (hα : 0 ≤ α)
    {K : Set X} (hK : IsCompact K) (hpos : 0 < μH[α] K) :
    ∃ (ν : Measure X) (C : ℝ≥0∞),
      IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ IsFrostmanMeasure ν α C ⊤ := by
  obtain ⟨R, hR⟩ := (hK.image (h.homeomorph hsurj).symm.continuous).isBounded.subset_closedBall 0
  let B : ℝ := max R 0 + 1
  have hB : 0 < B := by positivity
  have hKsub : K ⊆ modulusBaseSet φ B := fun x hxK ↦ by
    let s : ℝ≥0 := (h.homeomorph hsurj).symm x
    have hsR : (s : ℝ) ≤ R := by
      have hmem := Metric.mem_closedBall.mp (hR (mem_image_of_mem _ hxK))
      simpa [NNReal.dist_eq, abs_of_nonneg s.2] using hmem
    rw [mem_modulusBaseSet_iff]
    exact ⟨s, by dsimp [B]; linarith [le_max_left R 0], h.apply_homeomorph_symm_apply hsurj x⟩
  have hKm : MeasurableSet K := hK.measurableSet
  have hfin_m : ∀ m : ℕ, IsFiniteMeasure (approxMeasure h hB α K m) := fun m ↦
    ⟨(approxMeasure_univ_le_one hα K m).trans_lt ENNReal.one_lt_top⟩
  let μseq : ℕ → FiniteMeasure X := fun m ↦ ⟨approxMeasure h hB α K m, hfin_m m⟩
  have hS_compact : IsCompact {μ : FiniteMeasure X | μ.mass ≤ 1 ∧ μ Kᶜ = 0} :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hK
  have hmem : ∀ m : ℕ, μseq m ∈ {μ : FiniteMeasure X | μ.mass ≤ 1 ∧ μ Kᶜ = 0} := fun m ↦ by
    refine ⟨?_, ?_⟩
    · change (approxMeasure h hB α K m univ).toNNReal ≤ 1
      have huniv_le : approxMeasure h hB α K m univ ≤ (1 : ℝ≥0) := by
        simpa using approxMeasure_univ_le_one hα K m
      simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top huniv_le
    · change (approxMeasure h hB α K m Kᶜ).toNNReal = 0
      simp [approxMeasure_compl_eq_zero α hKm m]
  obtain ⟨μ_fin, hμ_mem, hcluster⟩ := hS_compact.exists_mapClusterPt_of_frequently
    (l := atTop) (Filter.Frequently.of_forall hmem)
  let L : Filter ℕ := atTop ⊓ comap μseq (𝓝 μ_fin)
  have hL_neBot : L.NeBot := by
    have hmap' : (map μseq atTop ⊓ 𝓝 μ_fin).NeBot := by rwa [inf_comm]
    rw [Filter.neBot_iff]; intro hbot
    have h2 : map μseq L = map μseq atTop ⊓ 𝓝 μ_fin := by dsimp only [L]; rw [Filter.push_pull]
    exact hmap'.ne (h2 ▸ by rw [hbot, map_bot])
  have hL_tendsto : Tendsto μseq L (𝓝 μ_fin) := tendsto_comap.mono_left inf_le_right
  let μ : Measure X := μ_fin
  have hμ_compl : μ Kᶜ = 0 := (FiniteMeasure.null_iff_toMeasure_null μ_fin Kᶜ).mp hμ_mem.2
  have huniv_lim : Tendsto (fun m ↦ approxMeasure h hB α K m univ) L (𝓝 (μ univ)) := by
    have h1 : Tendsto (fun m ↦ ((μseq m).mass : ℝ≥0∞)) L (𝓝 (μ_fin.mass : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.tendsto _).comp hL_tendsto.mass
    have hfun : (fun m ↦ ((μseq m).mass : ℝ≥0∞)) = fun m ↦ approxMeasure h hB α K m univ :=
      funext fun m ↦ FiniteMeasure.ennreal_mass (μ := μseq m)
    rw [hfun, FiniteMeasure.ennreal_mass] at h1; exact h1
  have hμ_univ_pos : 0 < μ univ :=
    (modulusTreeContent_pos_of_hausdorffMeasure_pos hα hpos).trans_le
      (ge_of_tendsto huniv_lim (Filter.Eventually.of_forall fun m ↦
        treeContent_le_approxMeasure_univ hsurj hα hKsub m))
  have hμ_univ_le : μ univ ≤ 1 := by
    rw [← FiniteMeasure.ennreal_mass (μ := μ_fin)]; exact_mod_cast hμ_mem.1
  set A₀ : ℝ≥0∞ := 5 * ENNReal.ofReal (2 / (c₁ * γ B)) ^ α
  have hA₀_top : A₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)
  have hμ_open_le : ∀ (x : X) (r : ℝ), 0 < r →
      μ (Metric.ball x r) ≤ A₀ * ENNReal.ofReal r ^ α := fun x r hr ↦ by
    have hlimsup : L.limsup (fun m ↦ approxMeasure h hB α K m (Metric.ball x r)ᶜ) ≤
        μ (Metric.ball x r)ᶜ :=
      FiniteMeasure.limsup_measure_closed_le_of_tendsto hL_tendsto
        (isClosed_compl_iff.mpr Metric.isOpen_ball)
    set Bnd : ℝ≥0∞ := A₀ * ENNReal.ofReal r ^ α
    have hev_m : ∀ᶠ m : ℕ in L, c₁ * γ B * (2 : ℝ) ^ (-(m : ℤ)) ≤ r := by
      have hpow_lim : Tendsto (fun m : ℕ ↦ c₁ * γ B * (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝 0) := by
        rw [show (fun m : ℕ ↦ c₁ * γ B * (2 : ℝ) ^ (-(m : ℤ))) =
          fun m ↦ (c₁ * γ B) * ((2 : ℝ)⁻¹) ^ m from
            funext fun m ↦ by rw [zpow_neg, zpow_natCast, inv_pow]]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (c₁ * γ B)
      exact (hpow_lim.eventually (ge_mem_nhds hr)).filter_mono inf_le_left
    have hev_le : ∀ᶠ m : ℕ in L,
        approxMeasure h hB α K m univ ≤ Bnd + approxMeasure h hB α K m (Metric.ball x r)ᶜ := by
      filter_upwards [hev_m] with m hm
      rw [← measure_add_measure_compl (μ := approxMeasure h hB α K m)
        Metric.isOpen_ball.measurableSet]
      exact add_le_add_left (approxMeasure_ball_le hsurj hα hKsub hKm m hm) _
    have hμ_le : μ univ ≤ Bnd + μ (Metric.ball x r)ᶜ := by
      calc μ univ = L.limsup (fun m ↦ approxMeasure h hB α K m univ) := huniv_lim.limsup_eq.symm
        _ ≤ L.limsup (fun m ↦ Bnd + approxMeasure h hB α K m (Metric.ball x r)ᶜ) :=
            limsup_le_limsup hev_le
        _ = Bnd + L.limsup (fun m ↦ approxMeasure h hB α K m (Metric.ball x r)ᶜ) := by
            have hcont : Continuous (fun t : ℝ≥0∞ ↦ Bnd + t) := continuous_const.add continuous_id
            have hmono : Monotone (fun t : ℝ≥0∞ ↦ Bnd + t) := fun _ _ ht ↦ add_le_add_right ht Bnd
            exact (hmono.map_limsup_of_continuousAt (F := L) _ hcont.continuousAt).symm
        _ ≤ Bnd + μ (Metric.ball x r)ᶜ := add_le_add_right hlimsup Bnd
    rw [← measure_add_measure_compl (μ := μ) Metric.isOpen_ball.measurableSet] at hμ_le
    exact (ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hμ_le
  let C₀ : ℝ≥0∞ := max 1 (A₀ * (2 : ℝ≥0∞) ^ α)
  have hC₀_top : C₀ ≠ ⊤ := max_ne_top ENNReal.one_ne_top
    (ENNReal.mul_ne_top hA₀_top (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofNat_ne_top))
  have hμ_frost : IsFrostmanMeasure μ α C₀ ⊤ := by
    refine ⟨ENNReal.zero_lt_top, hC₀_top, fun x r _ ↦ ?_⟩
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp only [ENNReal.rpow_zero, mul_one]
        exact ((measure_mono (subset_univ _)).trans hμ_univ_le).trans (le_max_left _ _)
      · have hC₀_ne0 : C₀ ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
        rw [ENNReal.top_rpow_of_pos hα_pos, ENNReal.mul_top hC₀_ne0]; exact le_top
    rcases eq_or_ne r 0 with rfl | hr_ne0
    · rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp only [ENNReal.rpow_zero, mul_one]
        exact ((measure_mono (subset_univ _)).trans hμ_univ_le).trans (le_max_left _ _)
      · simp only [ENNReal.zero_rpow_of_pos hα_pos, mul_zero]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
        have htend : Tendsto (fun t : ℝ ↦ A₀ * ENNReal.ofReal t ^ α) (𝓝[>] 0) (𝓝 0) := by
          have h2 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
            simpa [ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
          have h1 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t ^ α) (𝓝[>] 0) (𝓝 0) := by
            simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hα_pos] using
              ((ENNReal.continuous_rpow_const (y := α)).tendsto 0).comp h2
          simpa using ENNReal.Tendsto.const_mul h1 (Or.inr hA₀_top)
        obtain ⟨t, ht_lt, ht_pos⟩ :=
          ((htend.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))).and
            self_mem_nhdsWithin).exists
        have hsub : Metric.closedEBall x 0 ⊆ Metric.ball x t := fun y hy ↦ by
          rw [Metric.mem_closedEBall, nonpos_iff_eq_zero, edist_eq_zero] at hy
          subst hy; exact Metric.mem_ball_self ht_pos
        exact ((measure_mono hsub).trans (hμ_open_le x t ht_pos)).trans ht_lt.le
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hr_top
      have hsub : Metric.closedEBall x r ⊆ Metric.ball x (2 * r.toReal) := fun y hy ↦ by
        rw [Metric.mem_closedEBall, edist_dist] at hy
        have hle : dist y x ≤ r.toReal := by
          simpa [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hr_top hy
        rw [Metric.mem_ball]; linarith
      calc μ (Metric.closedEBall x r)
          ≤ A₀ * ENNReal.ofReal (2 * r.toReal) ^ α :=
              (measure_mono hsub).trans (hμ_open_le x (2 * r.toReal) (mul_pos two_pos hr_pos))
        _ = (A₀ * (2 : ℝ≥0∞) ^ α) * r ^ α := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
              ENNReal.ofReal_toReal hr_top, ENNReal.mul_rpow_of_nonneg _ _ hα]
            ac_rfl
        _ ≤ C₀ * r ^ α := mul_le_mul_left (le_max_right _ _) _
  let ν : Measure X := (μ univ)⁻¹ • μ
  have hinv_top : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hμ_univ_pos.ne'
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ_univ_pos.ne' (hμ_univ_le.trans_lt ENNReal.one_lt_top).ne⟩
  have hν_compl : ν Kᶜ = 0 := by simp [ν, hμ_compl]
  exact ⟨ν, (μ univ)⁻¹ * C₀, hprob, hν_compl, hμ_frost.smul hinv_top⟩

end CompactFrostman

/-! ### Davies–Howroyd Compact-Subset Extraction and Analytic / Borel Frostman's Lemma -/

section AnalyticFrostman

variable {X : Type*}

private lemma exists_prefixSet_subset_open_of_compact [TopologicalSpace X]
    {f : (ℕ → ℕ) → X} (hf_cont : Continuous f)
    {bound : ℕ → ℕ} {b : ∀ k : ℕ, Fin k → ℕ}
    (hb : ∀ (k : ℕ) (i : Fin k), b k i = bound i.1)
    {V : Set X} (hV : IsOpen V)
    (hK : f '' {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i} ⊆ V) :
    ∃ k : ℕ, f '' {σ : ℕ → ℕ | ∀ i : Fin k, σ i.1 ≤ b k i} ⊆ V := by
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by
      ext σ; simp [Cset, Pi.le_def]
    rw [hpi]
    exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  have hcyl : ∀ σ ∈ Cset, ∃ m : ℕ, ∀ τ : ℕ → ℕ, (∀ i < m, τ i = σ i) → f τ ∈ V := by
    intro σ hσ
    have hmem : σ ∈ f ⁻¹' V := hK (mem_image_of_mem f hσ)
    have hopen : IsOpen (f ⁻¹' V) := hV.preimage hf_cont
    rw [isOpen_iff_mem_nhds] at hopen
    have hnhds := hopen σ hmem
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, U, hU, hIU⟩ := hnhds
    let m : ℕ := I.sup (· + 1)
    refine ⟨m, fun τ hτ ↦ hIU ?_⟩
    intro i hi
    have him : i < m := by
      have : i + 1 ≤ I.sup (· + 1) := Finset.le_sup (f := (· + 1)) hi
      omega
    rw [hτ i him]
    exact mem_of_mem_nhds (hU i)
  choose mσ hmσ using fun σ : Cset ↦ hcyl σ.1 σ.2
  let cyl : Cset → Set (ℕ → ℕ) := fun σ ↦ {τ : ℕ → ℕ | ∀ i < mσ σ, τ i = σ.1 i}
  have hcyl_open : ∀ σ : Cset, IsOpen (cyl σ) := fun σ ↦ by
    have heq : cyl σ = ⋂ i ∈ Finset.range (mσ σ), (fun τ : ℕ → ℕ ↦ τ i) ⁻¹' {σ.1 i} := by
      ext τ; simp [cyl]
    rw [heq]
    exact isOpen_biInter_finset fun i _ ↦
      (isOpen_discrete {σ.1 i}).preimage (continuous_apply i)
  have hC_cov : Cset ⊆ ⋃ σ : Cset, cyl σ := fun σ hσ ↦
    mem_iUnion.mpr ⟨⟨σ, hσ⟩, fun _ _ ↦ rfl⟩
  obtain ⟨Fσ, hCFσ⟩ := hC_comp.elim_finite_subcover cyl hcyl_open hC_cov
  let k : ℕ := Fσ.sup mσ
  refine ⟨k, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  let τ : ℕ → ℕ := fun i ↦ if i < k then σ i else 0
  have hτC : τ ∈ Cset := fun i ↦ by
    dsimp only [τ]
    split_ifs with hi
    · have h1 := hσ ⟨i, hi⟩
      rwa [hb k ⟨i, hi⟩] at h1
    · exact Nat.zero_le _
  obtain ⟨σ₀, hσ₀F, hτcyl⟩ := mem_iUnion₂.mp (hCFσ hτC)
  refine hmσ σ₀ σ fun i hi ↦ ?_
  have hik : i < k := lt_of_lt_of_le hi (Finset.le_sup hσ₀F)
  have h1 := hτcyl i hi
  simpa [τ, hik] using h1

private lemma exists_finset_ball_cover_of_hausdorffMeasure_eq_zero
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (x_def : X) {α : ℝ} (hα : 0 < α)
    {K : Set X} (hK_comp : IsCompact K) (hHK0 : μH[α] K = 0)
    {δ : ℝ≥0∞} (hδ_pos : 0 < δ) (hδ_top : δ ≠ ⊤) :
    ∃ (J : Finset ℕ) (xb : ℕ → X) (rb : ℕ → ℝ),
      (∀ j, 0 < rb j) ∧ K ⊆ (⋃ j ∈ J, Metric.ball (xb j) (rb j)) ∧
        ∑ j ∈ J, ENNReal.ofReal (rb j) ^ α < δ := by
  let δ2 : ℝ≥0∞ := δ / (2 : ℝ≥0∞) ^ α / 2
  have h2α_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ α :=
    ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top
  have h2α_ne_top : (2 : ℝ≥0∞) ^ α ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hα.le ENNReal.ofNat_ne_top
  have hδ2_pos : 0 < δ2 :=
    ENNReal.half_pos (ENNReal.div_pos hδ_pos.ne' h2α_ne_top).ne'
  have hH_lt : (⨅ (t : ℕ → Set X) (_ : K ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ 1),
      ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) < δ2 := by
    have hle : (⨅ (t : ℕ → Set X) (_ : K ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ 1),
        ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) ≤ μH[α] K := by
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set X)
        (_ : K ⊆ ⋃ j, t j) (_ : ∀ j, Metric.ediam (t j) ≤ r),
        ∑' j, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) (1 : ℝ≥0∞) zero_lt_one
    rw [hHK0] at hle
    exact hle.trans_lt hδ2_pos
  rw [iInf_lt_iff] at hH_lt; obtain ⟨t, hH_lt⟩ := hH_lt
  rw [iInf_lt_iff] at hH_lt; obtain ⟨ht_cov, hH_lt⟩ := hH_lt
  rw [iInf_lt_iff] at hH_lt; obtain ⟨ht_diam, ht_sum⟩ := hH_lt
  have hball_pick : ∀ j : ℕ, ∃ (x : X) (r : ℝ),
      0 < r ∧ t j ⊆ Metric.ball x r ∧
      ENNReal.ofReal r ^ α ≤
        (2 : ℝ≥0∞) ^ α * (⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
          δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) := by
    intro j
    set η : ℝ≥0∞ := δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)
    have hη_pos : 0 < η := ENNReal.mul_pos hδ2_pos.ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    have hη_small : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ^ α ≤ η := by
      have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε ^ α) (𝓝[>] 0) (𝓝 0) := by
        have h2 : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
          simpa [ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hα] using
          ((ENNReal.continuous_rpow_const (y := α)).tendsto 0).comp h2
      obtain ⟨ε, hε_lt, hε_pos⟩ :=
        ((htend.eventually (gt_mem_nhds hη_pos)).and self_mem_nhdsWithin).exists
      exact ⟨ε, hε_pos, hε_lt.le⟩
    obtain ⟨ε, hε_pos, hε_le⟩ := hη_small
    rcases (t j).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · refine ⟨x_def, ε, hε_pos, by simp [hemp], ?_⟩
      exact hε_le.trans le_add_self
    · have hdiam_fin : Metric.ediam (t j) ≠ ⊤ :=
        ((ht_diam j).trans_lt ENNReal.one_lt_top).ne
      let r : ℝ := max (Metric.ediam (t j)).toReal (ε / 2) + ε / 2
      have hr_pos : 0 < r := by positivity
      have ht_sub : t j ⊆ Metric.ball x₀ r := fun y hy ↦ by
        rw [Metric.mem_ball, dist_edist]
        have hle : (edist y x₀).toReal ≤ (Metric.ediam (t j)).toReal :=
          ENNReal.toReal_mono hdiam_fin (Metric.edist_le_ediam_of_mem hy hx₀)
        have h1 : (Metric.ediam (t j)).toReal ≤ max (Metric.ediam (t j)).toReal (ε / 2) :=
          le_max_left _ _
        have hr_def : r = max (Metric.ediam (t j)).toReal (ε / 2) + ε / 2 := rfl
        linarith
      have hofReal_r : ENNReal.ofReal r ≤ max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) +
          ENNReal.ofReal (ε / 2) := by
        have hmax : ENNReal.ofReal (max (Metric.ediam (t j)).toReal (ε / 2)) =
            max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) := by
          rw [ENNReal.ofReal_max, ENNReal.ofReal_toReal hdiam_fin]
        rw [ENNReal.ofReal_add (le_trans (by positivity) (le_max_right _ _)) (by positivity),
          hmax]
      have hofReal_r' :
          ENNReal.ofReal r ≤ 2 * max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) := by
        refine hofReal_r.trans ?_
        rw [two_mul]
        exact add_le_add_right (le_max_right _ _) _
      have hrpow_le : ENNReal.ofReal r ^ α ≤
          (2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α + ENNReal.ofReal ε ^ α := by
        calc ENNReal.ofReal r ^ α
            ≤ (2 * max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2))) ^ α :=
              ENNReal.rpow_le_rpow hofReal_r' hα.le
          _ = (2 : ℝ≥0∞) ^ α * max (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) ^ α :=
              ENNReal.mul_rpow_of_nonneg _ _ hα.le
          _ = max ((2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α)
                ((2 : ℝ≥0∞) ^ α * ENNReal.ofReal (ε / 2) ^ α) := by
              rcases le_total (Metric.ediam (t j)) (ENNReal.ofReal (ε / 2)) with h | h
              · have hpow := mul_le_mul_right (ENNReal.rpow_le_rpow h hα.le) ((2 : ℝ≥0∞) ^ α)
                rw [max_eq_right h, max_eq_right hpow]
              · have hpow := mul_le_mul_right (ENNReal.rpow_le_rpow h hα.le) ((2 : ℝ≥0∞) ^ α)
                rw [max_eq_left h, max_eq_left hpow]
          _ = max ((2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α) (ENNReal.ofReal ε ^ α) := by
              congr 1
              rw [← ENNReal.mul_rpow_of_nonneg _ _ hα.le, ← ENNReal.ofReal_ofNat,
                ← ENNReal.ofReal_mul zero_le_two]
              congr 2; ring
          _ ≤ (2 : ℝ≥0∞) ^ α * Metric.ediam (t j) ^ α + ENNReal.ofReal ε ^ α :=
              max_le le_self_add le_add_self
      refine ⟨x₀, r, hr_pos, ht_sub, hrpow_le.trans ?_⟩
      have hne : (t j).Nonempty := ⟨x₀, hx₀⟩
      rw [ciSup_pos hne]
      exact add_le_add_right hε_le _
  choose xb rb hrb_pos ht_sub hrb_pow using hball_pick
  obtain ⟨J, hKJ⟩ := hK_comp.elim_finite_subcover (fun j ↦ Metric.ball (xb j) (rb j))
    (fun _ ↦ Metric.isOpen_ball) (ht_cov.trans (iUnion_mono ht_sub))
  have hgeom_half : (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) = 1 := by
    have h1 : (fun j : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) =
        fun j : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ j := funext fun j ↦ pow_succ' ..
    rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      have : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
      exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) this.symm
    rw [hsub, ENNReal.mul_inv_cancel (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.mpr two_ne_zero)]
  have hle1 : ∑ j ∈ J, ENNReal.ofReal (rb j) ^ α ≤
      ∑' j : ℕ, ((2 : ℝ≥0∞) ^ α * (⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
        δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) :=
    (Finset.sum_le_sum fun j _ ↦ hrb_pow j).trans (sum_le_tsum J)
  have htsum_eq : ∑' j : ℕ, ((2 : ℝ≥0∞) ^ α * (⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
        δ2 * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) =
      (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) + δ2 := by
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hgeom_half, mul_one]
  refine ⟨J, xb, rb, hrb_pos, hKJ, (hle1.trans_eq htsum_eq).trans_lt ?_⟩
  have hδ2_ne_top : (2 : ℝ≥0∞) ^ α * δ2 ≠ ⊤ := by
    have h1 : δ2 ≠ ⊤ := ENNReal.div_ne_top (ENNReal.div_ne_top hδ_top h2α_pos.ne') two_ne_zero
    exact ENNReal.mul_ne_top h2α_ne_top h1
  have hterm1 : (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) <
      (2 : ℝ≥0∞) ^ α * δ2 := by
    simpa [mul_comm] using ENNReal.mul_lt_mul_right h2α_pos.ne' h2α_ne_top ht_sum
  have hδ2_le : δ2 ≤ (2 : ℝ≥0∞) ^ α * δ2 := by
    have h1 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ α := by
      simpa using ENNReal.rpow_le_rpow (by norm_num : (1 : ℝ≥0∞) ≤ 2) hα.le
    simpa using mul_le_mul_left h1 δ2
  have hsum_eq2 : (2 : ℝ≥0∞) ^ α * δ2 + (2 : ℝ≥0∞) ^ α * δ2 = δ := by
    dsimp only [δ2]
    rw [← mul_add, ENNReal.add_halves, ENNReal.mul_div_cancel h2α_pos.ne' h2α_ne_top]
  calc (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) + δ2
      ≤ (2 : ℝ≥0∞) ^ α * (∑' j : ℕ, ⨆ (_ : (t j).Nonempty), Metric.ediam (t j) ^ α) +
          (2 : ℝ≥0∞) ^ α * δ2 := add_le_add_right hδ2_le _
    _ < (2 : ℝ≥0∞) ^ α * δ2 + (2 : ℝ≥0∞) ^ α * δ2 :=
        ENNReal.add_lt_add_right hδ2_ne_top hterm1
    _ = δ := hsum_eq2

private lemma exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet_subset_baseSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {B : ℝ} (hB : 0 < B) {α : ℝ} (hα : 0 ≤ α) {E : Set X}
    (hE_an : AnalyticSet E) (hE_sub : E ⊆ modulusBaseSet φ B)
    (hpos : 0 < modulusTreeContent h hB α E) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ E ∧ 0 < μH[α] K := by
  have hE_ne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp at hpos
    · exact hne
  obtain ⟨β, tβ, hβ_pol, g, hg_cont, hg_range⟩ :=
    analyticSet_iff_exists_polishSpace_range.mp hE_an
  let instTopβ : TopologicalSpace β := tβ
  have hβ_polish : PolishSpace β := hβ_pol
  have hβ_ne : Nonempty β := by
    obtain ⟨y, hy⟩ := hE_ne
    rw [← hg_range] at hy
    obtain ⟨b, _⟩ := hy
    exact ⟨b⟩
  obtain ⟨p, hp_cont, hp_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → X := g ∘ p
  have hf_cont : Continuous f := hg_cont.comp hp_cont
  have hf_range : range f = E := by rw [range_comp, hp_surj.range_eq, image_univ, hg_range]
  have hcontent_ne_top : modulusTreeContent h hB α E ≠ ⊤ :=
    ((modulusTreeContent_le_one h hB α hE_sub).trans_lt ENNReal.one_lt_top).ne
  let c : ℝ≥0∞ := modulusTreeContent h hB α E / 2
  have hc0 : 0 < c := ENNReal.div_pos hpos.ne' ENNReal.ofNat_ne_top
  have hc_lt : c < modulusTreeContent h hB α E := ENNReal.half_lt_self hpos.ne' hcontent_ne_top
  have hc_top : c ≠ ⊤ := (hc_lt.trans_le (le_of_lt hcontent_ne_top.lt_top)).ne
  let prefixSet : ∀ (k : ℕ), (Fin k → ℕ) → Set (ℕ → ℕ) :=
    fun k b ↦ {σ : ℕ → ℕ | ∀ i : Fin k, σ i.1 ≤ b i}
  have hstep : ∀ (k : ℕ) (b : Fin k → ℕ),
      c < modulusTreeContent h hB α (f '' prefixSet k b) →
      ∃ m : ℕ, c < modulusTreeContent h hB α
        (f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.1 ≤ b i) ∧ σ k ≤ m}) := by
    intro k b hb
    let Am : ℕ → Set X := fun m ↦ f '' {σ : ℕ → ℕ | (∀ i : Fin k, σ i.1 ≤ b i) ∧ σ k ≤ m}
    have hmono : Monotone Am := fun m₁ m₂ hm ↦
      image_mono fun σ hσ ↦ ⟨hσ.1, hσ.2.trans hm⟩
    have hsub_u : ∀ m, Am m ⊆ modulusBaseSet φ B := fun m _ ⟨σ, _, hfx⟩ ↦
      hfx ▸ hE_sub (hf_range ▸ mem_range_self σ)
    have hunion : (⋃ m, Am m) = f '' prefixSet k b := by
      ext y
      simp only [Am, prefixSet, mem_iUnion, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨m, σ, ⟨h1, _⟩, hy⟩ ↦ ⟨σ, h1, hy⟩,
        fun ⟨σ, h1, hy⟩ ↦ ⟨σ k, σ, ⟨h1, le_rfl⟩, hy⟩⟩
    have hsup : c < ⨆ m, modulusTreeContent h hB α (Am m) := by
      rw [← modulusTreeContent_iUnion_of_monotone hmono hsub_u, hunion]
      exact hb
    exact lt_iSup_iff.mp hsup
  let P : ℕ → Type := fun k ↦
    { b : Fin k → ℕ // c < modulusTreeContent h hB α (f '' prefixSet k b) }
  have hB0 : P 0 := ⟨Fin.elim0, by
    have heq : f '' prefixSet 0 Fin.elim0 = E := by
      rw [← hf_range]
      ext y; simp [prefixSet]
    rwa [heq]⟩
  let nextB : ∀ k, P k → P (k + 1) := fun k pk ↦
    let m := Classical.choose (hstep k pk.1 pk.2)
    have hm := Classical.choose_spec (hstep k pk.1 pk.2)
    ⟨Fin.snoc pk.1 m, by
      have heq : prefixSet (k + 1) (Fin.snoc pk.1 m) =
          {σ : ℕ → ℕ | (∀ i : Fin k, σ i.1 ≤ pk.1 i) ∧ σ k ≤ m} := by
        ext σ
        simp only [prefixSet, mem_ofPred_eq]
        constructor
        · intro hfn
          refine ⟨fun i ↦ ?_, ?_⟩
          · simpa [Fin.snoc_castSucc] using hfn i.castSucc
          · simpa [Fin.snoc_last] using hfn (Fin.last k)
        · rintro ⟨h1, h2⟩ j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simpa [Fin.snoc_last] using h2
          · simpa [Fin.snoc_castSucc] using h1 i
      rwa [heq]⟩
  let Bseq : ∀ k : ℕ, P k := fun k ↦ Nat.rec hB0 nextB k
  have hB_compat : ∀ (k : ℕ) (i : Fin k), (Bseq (k + 1)).1 i.castSucc = (Bseq k).1 i :=
    fun k i ↦ by simp [Bseq, nextB, Fin.snoc_castSucc]
  have hB_le : ∀ (k₁ k₂ : ℕ) (hle : k₁ ≤ k₂) (i : Fin k₁),
      (Bseq k₂).1 ⟨i.1, lt_of_lt_of_le i.2 hle⟩ = (Bseq k₁).1 i := by
    intro k₁ k₂ hle
    induction hle with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      exact (hB_compat m ⟨i.1, lt_of_lt_of_le i.2 hm⟩).trans (ih i)
  let bound : ℕ → ℕ := fun i ↦ (Bseq (i + 1)).1 (Fin.last i)
  have hB_eq_bound : ∀ (k : ℕ) (i : Fin k), (Bseq k).1 i = bound i.1 := fun k i ↦ by
    have h1 := hB_le (i.1 + 1) k i.2 (Fin.last i.1)
    have hi : (⟨(Fin.last i.1 : ℕ), lt_of_lt_of_le (Fin.last i.1).2 i.2⟩ : Fin k) = i :=
      Fin.ext rfl
    rwa [hi] at h1
  let Cset : Set (ℕ → ℕ) := {σ : ℕ → ℕ | ∀ i : ℕ, σ i ≤ bound i}
  have hC_comp : IsCompact Cset := by
    have hpi : Cset = Set.pi univ (fun i : ℕ ↦ Iic (bound i)) := by
      ext σ; simp [Cset, Pi.le_def]
    rw [hpi]
    exact isCompact_univ_pi fun i ↦ (Set.finite_Iic (bound i)).isCompact
  let K : Set X := f '' Cset
  have hK_comp : IsCompact K := hC_comp.image hf_cont
  have hK_sub_E : K ⊆ E := by rw [← hf_range]; exact image_subset_range f Cset
  refine ⟨K, hK_comp, hK_sub_E, ?_⟩
  by_contra hK0
  push Not at hK0
  have hHK0 : μH[α] K = 0 := le_bot_iff.mp hK0
  by_cases hα0 : α = 0
  · subst hα0
    have hCne : Cset.Nonempty := ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩
    have hKne : K.Nonempty := hCne.image f
    have h1 : (1 : ℝ≥0∞) ≤ μH[0] K := Measure.one_le_hausdorffMeasure_zero_of_nonempty hKne
    rw [hHK0] at h1
    exact not_lt_of_ge h1 zero_lt_one
  have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
  set M : ℝ≥0∞ := 5 * ENNReal.ofReal (2 / (c₁ * γ B)) ^ α
  have hdiv_pos : 0 < 2 / (c₁ * γ B) :=
    div_pos two_pos (mul_pos h.c₁_pos (h.gamma_pos_of_pos hB))
  have hM_ne0 : M ≠ 0 := mul_ne_zero (by norm_num)
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hdiv_pos) ENNReal.ofReal_ne_top).ne'
  have hM_top : M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)
  have hδ_pos : 0 < c / M := ENNReal.div_pos hc0.ne' hM_top
  have hδ_top : c / M ≠ ⊤ := ENNReal.div_ne_top hc_top hM_ne0
  obtain ⟨J, xb, rb, hrb_pos, hKJ, hsum_J⟩ :=
    exists_finset_ball_cover_of_hausdorffMeasure_eq_zero (φ 0) hα_pos hK_comp hHK0 hδ_pos hδ_top
  let V : Set X := ⋃ j ∈ J, Metric.ball (xb j) (rb j)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  obtain ⟨k, hpref_sub_V⟩ :=
    exists_prefixSet_subset_open_of_compact hf_cont hB_eq_bound hV_open hKJ
  have hpref_sub_u : f '' prefixSet k (Bseq k).1 ⊆ modulusBaseSet φ B :=
    fun _ ⟨σ, _, hfx⟩ ↦ hfx ▸ hE_sub (hf_range ▸ mem_range_self σ)
  have hcontra : c < c := by
    calc c < modulusTreeContent h hB α (f '' prefixSet k (Bseq k).1) := (Bseq k).2
      _ ≤ modulusTreeContent h hB α (modulusBaseSet φ B ∩ V) :=
          modulusTreeContent_mono (subset_inter hpref_sub_u hpref_sub_V)
      _ ≤ ∑ j ∈ J, M * ENNReal.ofReal (rb j) ^ α :=
          modulusTreeContent_inter_biUnion_ball_le hsurj hα J xb rb (fun j _ ↦ hrb_pos j)
      _ = M * ∑ j ∈ J, ENNReal.ofReal (rb j) ^ α := (Finset.mul_sum ..).symm
      _ ≤ M * (c / M) := mul_le_mul_right hsum_J.le M
      _ = c := ENNReal.mul_div_cancel hM_ne0 hM_top
  exact lt_irrefl c hcontra

/-- **Davies–Howroyd Compact-Subset Extraction for Analytic Sets**: on any Borel metric space `X`
admitting a surjective modulus-commensurate parameterization `φ : ℝ≥0 → X`, every analytic set
`E ⊆ X` with `0 < μH[α] E` (`0 ≤ α`) contains a compact subset `K ⊆ E` with `0 < μH[α] K`. -/
theorem IsModulusCommensurate.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {α : ℝ} (hα : 0 ≤ α)
    {E : Set X} (hE : AnalyticSet E) (hpos : 0 < μH[α] E) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ E ∧ 0 < μH[α] K := by
  have hpolX : PolishSpace X := h.polishSpace hsurj
  have hex_n : ∃ n : ℕ, 0 < μH[α] (E ∩ modulusBaseSet φ ((n : ℝ) + 1)) := by
    by_contra hall
    push Not at hall
    have hsub : E ⊆ ⋃ n : ℕ, E ∩ modulusBaseSet φ ((n : ℝ) + 1) := fun x hxE ↦ by
      have hxU : x ∈ ⋃ n : ℕ, modulusBaseSet φ ((n : ℝ) + 1) := by
        rw [iUnion_modulusBaseSet_nat hsurj]; exact mem_univ x
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
      exact mem_iUnion.mpr ⟨n, hxE, hxn⟩
    exact hpos.ne' (measure_mono_null hsub (measure_iUnion_null fun n ↦ le_bot_iff.mp (hall n)))
  obtain ⟨n, hn_pos⟩ := hex_n
  set B : ℝ := (n : ℝ) + 1
  have hB : 0 < B := by positivity
  have hB_meas : MeasurableSet (modulusBaseSet φ B) := h.measurableSet_modulusBaseSet hsurj B
  have hInter_an : AnalyticSet (E ∩ modulusBaseSet φ B) := by
    have hpair : E ∩ modulusBaseSet φ B =
        ⋂ b : Bool, if b then E else modulusBaseSet φ B := by
      ext x; simp [Bool.forall_bool, and_comm]
    rw [hpair]
    exact AnalyticSet.iInter fun b ↦ by cases b <;> [exact hB_meas.analyticSet; exact hE]
  obtain ⟨K, hK_comp, hK_sub, hK_pos⟩ :=
    exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet_subset_baseSet
      h hsurj hB hα hInter_an inter_subset_right
      (modulusTreeContent_pos_of_hausdorffMeasure_pos hα hn_pos)
  exact ⟨K, hK_comp, hK_sub.trans inter_subset_left, hK_pos⟩

/-- **Davies–Howroyd Compact-Subset Extraction for Borel Sets**: on any Borel metric space `X`
admitting a surjective modulus-commensurate parameterization `φ : ℝ≥0 → X`, every Borel measurable
set `E ⊆ X` with `0 < μH[α] E` (`0 ≤ α`) contains a compact subset `K ⊆ E` with `0 < μH[α] K`. -/
theorem IsModulusCommensurate.exists_isCompact_subset_hausdorffMeasure_pos_of_measurableSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {α : ℝ} (hα : 0 ≤ α)
    {E : Set X} (hE : MeasurableSet E) (hpos : 0 < μH[α] E) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ E ∧ 0 < μH[α] K := by
  have hpolX : PolishSpace X := h.polishSpace hsurj
  exact h.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hsurj hα hE.analyticSet hpos

/-- **Analytic Frostman's Lemma on Modulus-Commensurate Spaces**: for any Borel metric space `X`
admitting a surjective modulus-commensurate parameterization `φ : ℝ≥0 → X`, exponent `0 ≤ α`, and
analytic set `E ⊆ X` with `0 < μH[α] E`, there exists a global `α`-Frostman Borel probability
measure `ν` supported inside `E` (`ν Eᶜ = 0`). -/
theorem IsModulusCommensurate.exists_frostmanMeasure_of_analyticSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {α : ℝ} (hα : 0 ≤ α)
    {E : Set X} (hE : AnalyticSet E) (hpos : 0 < μH[α] E) :
    ∃ (ν : Measure X) (C : ℝ≥0∞),
      IsProbabilityMeasure ν ∧ ν Eᶜ = 0 ∧ IsFrostmanMeasure ν α C ⊤ := by
  obtain ⟨K, hK_comp, hKE, hK_pos⟩ :=
    h.exists_isCompact_subset_hausdorffMeasure_pos_of_analyticSet hsurj hα hE hpos
  obtain ⟨ν, C, hprob, hKcompl, hFrost⟩ :=
    h.exists_frostmanMeasure_of_isCompact hsurj hα hK_comp hK_pos
  exact ⟨ν, C, hprob, measure_mono_null (compl_subset_compl.mpr hKE) hKcompl, hFrost⟩

/-- **Borel Frostman's Lemma on Modulus-Commensurate Spaces**: for any Borel metric space `X`
admitting a surjective modulus-commensurate parameterization `φ : ℝ≥0 → X`, exponent `0 ≤ α`, and
Borel measurable set `E ⊆ X` with `0 < μH[α] E`, there exists a global `α`-Frostman Borel
probability measure `ν` supported inside `E` (`ν Eᶜ = 0`). -/
theorem IsModulusCommensurate.exists_frostmanMeasure_of_measurableSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {α : ℝ} (hα : 0 ≤ α)
    {E : Set X} (hE : MeasurableSet E) (hpos : 0 < μH[α] E) :
    ∃ (ν : Measure X) (C : ℝ≥0∞),
      IsProbabilityMeasure ν ∧ ν Eᶜ = 0 ∧ IsFrostmanMeasure ν α C ⊤ := by
  have hpolX : PolishSpace X := h.polishSpace hsurj
  exact h.exists_frostmanMeasure_of_analyticSet hsurj hα hE.analyticSet hpos

/-- **Frostman Null-Set Equivalence for Analytic Sets**: for `0 ≤ α`, any superset `S ⊆ X`, and
any analytic subset `E ⊆ S`, `μH[α] E = 0` if and only if every global `α`-Frostman Borel
probability measure supported on `S` assigns measure zero to `E`. -/
theorem IsModulusCommensurate.hausdorffMeasure_eq_zero_iff_of_analyticSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {α : ℝ} (hα : 0 ≤ α)
    {S E : Set X} (hES : E ⊆ S) (hE : AnalyticSet E) :
    μH[α] E = 0 ↔
      ∀ (ν : Measure X) (C : ℝ≥0∞),
        IsProbabilityMeasure ν → ν Sᶜ = 0 → IsFrostmanMeasure ν α C ⊤ → ν E = 0 := by
  constructor
  · intro hH0 ν C _ _ hFrost
    by_contra hνE
    exact hFrost.hausdorffMeasure_ne_zero hνE hH0
  · intro hall
    by_contra hHne
    obtain ⟨ν, C, hprob, hEcompl, hFrost⟩ :=
      h.exists_frostmanMeasure_of_analyticSet hsurj hα hE (pos_iff_ne_zero.mpr hHne)
    have hScompl : ν Sᶜ = 0 := measure_mono_null (compl_subset_compl.mpr hES) hEcompl
    have hνE_zero : ν E = 0 := hall ν C hprob hScompl hFrost
    have hprob_inst : IsProbabilityMeasure ν := hprob
    have huniv : ν univ ≤ ν E + ν Eᶜ := by
      rw [← union_compl_self E]
      exact measure_union_le E Eᶜ
    rw [measure_univ, hνE_zero, hEcompl, add_zero] at huniv
    exact not_lt_of_ge huniv zero_lt_one

/-- **Frostman Null-Set Equivalence for Borel Sets**: for `0 ≤ α`, any superset `S ⊆ X`, and any
Borel measurable subset `E ⊆ S`, `μH[α] E = 0` if and only if every global `α`-Frostman Borel
probability measure supported on `S` assigns measure zero to `E`. -/
theorem IsModulusCommensurate.hausdorffMeasure_eq_zero_iff_of_measurableSet
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {α : ℝ} (hα : 0 ≤ α)
    {S E : Set X} (hES : E ⊆ S) (hE : MeasurableSet E) :
    μH[α] E = 0 ↔
      ∀ (ν : Measure X) (C : ℝ≥0∞),
        IsProbabilityMeasure ν → ν Sᶜ = 0 → IsFrostmanMeasure ν α C ⊤ → ν E = 0 := by
  have hpolX : PolishSpace X := h.polishSpace hsurj
  exact h.hausdorffMeasure_eq_zero_iff_of_analyticSet hsurj hα hES hE.analyticSet

end AnalyticFrostman

/-! ### Frostman and Bessel–Riesz Capacity Characterizations of Hausdorff Dimension -/

section DimensionCharacterizations

variable {X : Type*}

/-- **Global Frostman Supremum Characterization of Hausdorff Dimension**: for every Borel
measurable subset `E` of a Borel metric space `X` admitting a surjective modulus-commensurate
parameterization `φ : ℝ≥0 → X`, `dimH E` equals the supremum of `ENNReal.ofReal β` over `β ≥ 0`
admitting a global `(β, C, ⊤)`-Frostman Borel probability measure `ν` with `ν Eᶜ = 0`. -/
theorem IsModulusCommensurate.dimH_eq_iSup_isFrostmanMeasure_top
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {E : Set X} (hE : MeasurableSet E) :
    dimH E = ⨆ (β : ℝ) (_ : 0 ≤ β)
      (_ : ∃ (ν : Measure X) (C : ℝ≥0∞),
        IsProbabilityMeasure ν ∧ ν Eᶜ = 0 ∧ IsFrostmanMeasure ν β C ⊤),
      ENNReal.ofReal β := by
  refine le_antisymm ?_ ?_
  · refine dimH_le fun d' hd' ↦ ?_
    have hpos : 0 < μH[(d' : ℝ)] E := by rw [hd']; exact ENNReal.zero_lt_top
    obtain ⟨ν, C, hprob, hcompl, hFrost⟩ :=
      h.exists_frostmanMeasure_of_measurableSet hsurj d'.2 hE hpos
    rw [← ENNReal.ofReal_coe_nnreal]
    exact le_iSup₂_of_le (d' : ℝ) d'.2 (le_iSup_of_le ⟨ν, C, hprob, hcompl, hFrost⟩ le_rfl)
  · refine iSup₂_le fun β _ ↦ iSup_le fun ⟨ν, C, hprob, hcompl, hFrost⟩ ↦ ?_
    have hprob_inst : IsProbabilityMeasure ν := hprob
    have hνE : ν E = 1 := (prob_compl_eq_zero_iff hE).mp hcompl
    exact hFrost.ofReal_le_dimH (hνE ▸ one_ne_zero)

/-- **Frostman Supremum Characterization of Hausdorff Dimension**: for every Borel measurable
subset `E` of a Borel metric space `X` admitting a surjective modulus-commensurate
parameterization `φ : ℝ≥0 → X`, `dimH E` equals the supremum of `ENNReal.ofReal β` over `β ≥ 0`
admitting a `(β, C, r₀)`-Frostman Borel probability measure `ν` with `ν Eᶜ = 0`. -/
theorem IsModulusCommensurate.dimH_eq_iSup_isFrostmanMeasure
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {E : Set X} (hE : MeasurableSet E) :
    dimH E = ⨆ (β : ℝ) (_ : 0 ≤ β)
      (_ : ∃ (ν : Measure X) (C r₀ : ℝ≥0∞),
        IsProbabilityMeasure ν ∧ ν Eᶜ = 0 ∧ IsFrostmanMeasure ν β C r₀),
      ENNReal.ofReal β := by
  refine le_antisymm ?_ ?_
  · rw [h.dimH_eq_iSup_isFrostmanMeasure_top hsurj hE]
    refine iSup₂_mono fun β _ ↦ iSup_le fun ⟨ν, C, hprob, hcompl, hFrost⟩ ↦
      le_iSup_of_le ⟨ν, C, ⊤, hprob, hcompl, hFrost⟩ le_rfl
  · refine iSup₂_le fun β _ ↦ iSup_le fun ⟨ν, C, r₀, hprob, hcompl, hFrost⟩ ↦ ?_
    have hprob_inst : IsProbabilityMeasure ν := hprob
    have hνE : ν E = 1 := (prob_compl_eq_zero_iff hE).mp hcompl
    exact hFrost.ofReal_le_dimH (hνE ▸ one_ne_zero)

/-- **Bessel–Riesz Capacity Characterization of Hausdorff Dimension**: for every Borel measurable
subset `E` of a Borel metric space `X` admitting a surjective modulus-commensurate
parameterization `φ : ℝ≥0 → X`,
`dimH E = ⨆ (β : ℝ) (_ : 0 < besselRieszCapacity β E), ENNReal.ofReal β`. -/
theorem IsModulusCommensurate.dimH_eq_iSup_besselRieszCapacity_pos
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {φ : ℝ≥0 → X} {γ : ℝ → ℝ} {c₁ c₂ : ℝ} (h : IsModulusCommensurate φ γ c₁ c₂)
    (hsurj : Function.Surjective φ) {E : Set X} (hE : MeasurableSet E) :
    dimH E = ⨆ (β : ℝ) (_ : 0 < besselRieszCapacity β E), ENNReal.ofReal β := by
  refine le_antisymm ?_ ?_
  · refine dimH_le fun d' hd' ↦ ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr_lt ↦ ?_
    have hrd : (r : ℝ) < (d' : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp hr_lt
    have hd'_pos : 0 < (d' : ℝ) := r.2.trans_lt hrd
    have hHpos : 0 < μH[(d' : ℝ)] E := by rw [hd']; exact ENNReal.zero_lt_top
    obtain ⟨ν, C, hprob, hcompl, hFrost⟩ :=
      h.exists_frostmanMeasure_of_measurableSet hsurj d'.2 hE hHpos
    have hprob_inst : IsProbabilityMeasure ν := hprob
    have hcap : 0 < besselRieszCapacity (r : ℝ) E :=
      hFrost.besselRieszCapacity_pos hcompl hd'_pos hrd
    rw [← ENNReal.ofReal_coe_nnreal]
    exact le_iSup₂_of_le (r : ℝ) hcap le_rfl
  · refine iSup₂_le fun β hcap ↦ ?_
    rcases lt_or_ge β 0 with hβ_neg | hβ_nonneg
    · simp [ENNReal.ofReal_of_nonpos hβ_neg.le]
    · exact ofReal_le_dimH_of_besselRieszCapacity_pos hβ_nonneg hE hcap

end DimensionCharacterizations

/-! ### Concrete Positive and Negative Sharpness Benchmarks on `ℝ≥0` -/

section Witnesses

/-- **Positive witness**: the compact unit interval `Icc (0 : ℝ≥0) 1` in `ℝ≥0` supports a global
`1`-Frostman Borel probability measure. -/
theorem exists_frostmanMeasure_unitInterval_nnreal :
    ∃ (ν : Measure ℝ≥0) (C : ℝ≥0∞),
      IsProbabilityMeasure ν ∧ ν (Icc (0 : ℝ≥0) 1)ᶜ = 0 ∧ IsFrostmanMeasure ν 1 C ⊤ := by
  have hiso : Isometry (Subtype.val : ℝ≥0 → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have himg : (Subtype.val : ℝ≥0 → ℝ) '' Icc (0 : ℝ≥0) 1 = Icc (0 : ℝ) 1 := by
    ext x
    simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨s, ⟨h0, h1⟩, hx⟩ ↦ ⟨hx ▸ NNReal.coe_nonneg s, hx ▸ by exact_mod_cast h1⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⟨x, hx0⟩, ⟨by exact_mod_cast hx0, by exact_mod_cast hx1⟩, rfl⟩⟩
  have hvol_ne : (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ) (Icc (0 : ℝ) 1) ≠ 0 := by
    rw [Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
  have hH_real : 0 < μH[1] (Icc (0 : ℝ) 1) :=
    pos_iff_ne_zero.mpr (isFrostmanMeasure_volume_restrict_Icc.hausdorffMeasure_ne_zero hvol_ne)
  have hH_nnreal : 0 < μH[1] (Icc (0 : ℝ≥0) 1) := by
    rwa [← himg, hiso.hausdorffMeasure_image (Or.inl zero_le_one)] at hH_real
  exact isModulusCommensurate_id_nnreal.exists_frostmanMeasure_of_isCompact
    Function.surjective_id zero_le_one isCompact_Icc hH_nnreal

/-- **Negative witness**: for every positive exponent `0 < α`, the singleton `{0} ⊆ ℝ≥0` cannot
support any `(α, C, r₀)`-Frostman probability measure. -/
theorem not_exists_frostmanMeasure_singleton_zero_nnreal {α : ℝ} (hα : 0 < α) :
    ¬ ∃ (ν : Measure ℝ≥0) (C r₀ : ℝ≥0∞),
      IsProbabilityMeasure ν ∧ ν ({0} : Set ℝ≥0)ᶜ = 0 ∧ IsFrostmanMeasure ν α C r₀ := by
  rintro ⟨ν, C, r₀, hprob, hcompl, hFrost⟩
  have hprob_inst : IsProbabilityMeasure ν := hprob
  have hν0 : ν ({0} : Set ℝ≥0) = 1 :=
    (prob_compl_eq_zero_iff isClosed_singleton.measurableSet).mp hcompl
  have hsub : ({0} : Set ℝ≥0) ⊆ Metric.closedEBall (0 : ℝ≥0) 0 := fun x hx ↦ by
    rw [mem_singleton_iff.mp hx, Metric.mem_closedEBall, edist_self]
  have hle : ν ({0} : Set ℝ≥0) ≤ 0 := by
    calc ν ({0} : Set ℝ≥0)
        ≤ ν (Metric.closedEBall (0 : ℝ≥0) 0) := measure_mono hsub
      _ ≤ C * (0 : ℝ≥0∞) ^ α := hFrost.measure_closedEBall_le 0 zero_le
      _ = 0 := by rw [ENNReal.zero_rpow_of_pos hα, mul_zero]
  rw [hν0] at hle
  exact not_lt_of_ge hle zero_lt_one

end Witnesses

end MeasureTheory
