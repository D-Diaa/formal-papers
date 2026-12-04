module

public import PaperLib.NumberTheory.Discrepancy.KoksmaHlawkaExt
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multidimensional Zaremba Identity and Hardy--Krause Koksma--Hlawka Inequality

This module develops the multidimensional Hardy--Krause smooth variation and proves Zaremba's
exact representation formula and the multidimensional Koksma--Hlawka quadrature error bound for
functions in `QMC.IsMixedSmooth 1` on the unit cube $[0, 1]^d$, together with open-domain mixed
smoothness closure (`IsMixedSmoothOn`) and separable-product smoothness API.

## Main declarations

* `NumberTheory.Discrepancy.subsetMultiIdx`, `NumberTheory.Discrepancy.anchorAtOne`:
  characteristic multi-index $\mathbf{1}_u \in \{0, 1\}^s$ and anchored point $(t_u, 1_{u^c})$.
* `NumberTheory.Discrepancy.hardyKrauseSmoothVariation`, `NumberTheory.Discrepancy.qmcQuadError`:
  Hardy--Krause smooth variation $V_{\mathrm{HK}}(f)$ and quasi-Monte Carlo quadrature error.
* `NumberTheory.Discrepancy.pointwise_eq_zaremba_sum`:
  Zaremba's exact pointwise representation identity for functions in `QMC.IsMixedSmooth 1`.
* `NumberTheory.Discrepancy.integral_sub_avg_eq_zaremba`:
  Zaremba's quadrature error identity expressing integration error as a sum of local discrepancy
  integrals over nonempty coordinate subsets.
* `NumberTheory.Discrepancy.abs_integral_sub_avg_le_hardyKrause_mul_starDiscrepancy`:
  multidimensional Hardy--Krause Koksma--Hlawka inequality
  `qmcQuadError d f P ≤ hardyKrauseSmoothVariation d f * BracketingCover.starDiscrepancy P`.
* `NumberTheory.Discrepancy.IsMixedSmoothOn`, `NumberTheory.Discrepancy.mixedPartialDeriv_add`,
  `NumberTheory.Discrepancy.isMixedSmooth_add`,
  `NumberTheory.Discrepancy.mixedPartialDeriv_const_mul`,
  `NumberTheory.Discrepancy.isMixedSmooth_const_mul`,
  `NumberTheory.Discrepancy.mixedPartialDeriv_const_mul_prod`,
  `NumberTheory.Discrepancy.isMixedSmooth_const_mul_prod`,
  `NumberTheory.Discrepancy.hardyKrauseSmoothVariation_mul_two_fin2`:
  algebraic closure, separable-product smoothness API, and an explicit 2D witness.
-/

public section

open MeasureTheory Set Filter
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal Topology Interval ContDiff

namespace NumberTheory.Discrepancy

/-! ### 1. Core Definitions and Basic API -/

/-- Characteristic multi-index $\mathbf{1}_u : \mathrm{Fin}\,s \to \mathbb{N}$ taking value $1$ on
$u$ and $0$ off $u$. -/
@[expose] def subsetMultiIdx {s : ℕ} (u : Finset (Fin s)) : Fin s → ℕ :=
  fun i ↦ if i ∈ u then 1 else 0

theorem subsetMultiIdx_def {s : ℕ} (u : Finset (Fin s)) :
    subsetMultiIdx u = fun i ↦ if i ∈ u then 1 else 0 := by rfl

@[simp, grind =]
theorem subsetMultiIdx_apply {s : ℕ} (u : Finset (Fin s)) (i : Fin s) :
    subsetMultiIdx u i = if i ∈ u then 1 else 0 := by rfl

@[simp]
theorem subsetMultiIdx_empty {s : ℕ} :
    subsetMultiIdx (∅ : Finset (Fin s)) = 0 := by
  ext i; simp

theorem subsetMultiIdx_le_one {s : ℕ} (u : Finset (Fin s)) (i : Fin s) :
    subsetMultiIdx u i ≤ 1 := by
  simp only [subsetMultiIdx_apply]; split_ifs <;> omega

/-- Coordinatewise anchoring $(t_u, 1_{u^c})$ taking $t_i$ for $i \in u$ and $1$ for
$i \notin u$. -/
@[expose] def anchorAtOne {s : ℕ} (u : Finset (Fin s)) (t : Fin s → ℝ) : Fin s → ℝ :=
  fun i ↦ if i ∈ u then t i else 1

theorem anchorAtOne_def {s : ℕ} (u : Finset (Fin s)) (t : Fin s → ℝ) :
    anchorAtOne u t = fun i ↦ if i ∈ u then t i else 1 := by rfl

@[simp, grind =]
theorem anchorAtOne_apply {s : ℕ} (u : Finset (Fin s)) (t : Fin s → ℝ) (i : Fin s) :
    anchorAtOne u t i = if i ∈ u then t i else 1 := by rfl

theorem anchorAtOne_mem_unitCube {s : ℕ} (u : Finset (Fin s)) {t : Fin s → ℝ}
    (ht : t ∈ QMC.unitCube s) : anchorAtOne u t ∈ QMC.unitCube s := by
  rw [QMC.unitCube_def] at ht ⊢
  intro i _
  simp only [anchorAtOne_apply]
  split_ifs
  · exact ht i (Set.mem_univ i)
  · exact ⟨zero_le_one, le_rfl⟩

theorem anchorAtOne_mem_closedUnitCube {s : ℕ} (u : Finset (Fin s)) {t : Fin s → ℝ}
    (ht : t ∈ QMC.unitCube s) : anchorAtOne u t ∈ BracketingCover.closedUnitCube s := by
  rw [BracketingCover.mem_closedUnitCube_iff]
  have hmem := anchorAtOne_mem_unitCube u ht
  rw [QMC.unitCube_def] at hmem
  exact fun i ↦ hmem i (Set.mem_univ i)

@[simp]
theorem anchorAtOne_empty {s : ℕ} (t : Fin s → ℝ) :
    anchorAtOne (∅ : Finset (Fin s)) t = 1 := by
  ext i; simp

@[simp]
theorem anchorAtOne_univ {s : ℕ} (t : Fin s → ℝ) :
    anchorAtOne (Finset.univ : Finset (Fin s)) t = t := by
  ext i; simp

/-- Smooth Hardy--Krause variation
$V_{\mathrm{HK}}(f) = \sum_{\emptyset \ne u \subseteq \mathrm{Fin}\,d}
  \int_{[0, 1]^d} |\partial^{\mathbf{1}_u} f(t_u, 1_{u^c})|\,dt$. -/
noncomputable def hardyKrauseSmoothVariation (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
    ∫ t in QMC.unitCube d, |QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t)|

theorem hardyKrauseSmoothVariation_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    hardyKrauseSmoothVariation d f =
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        ∫ t in QMC.unitCube d,
          |QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t)| := by rfl

theorem hardyKrauseSmoothVariation_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    0 ≤ hardyKrauseSmoothVariation d f := by
  rw [hardyKrauseSmoothVariation_def]
  exact Finset.sum_nonneg fun _ _ ↦
    setIntegral_nonneg (QMC.measurableSet_unitCube d) fun _ _ ↦ abs_nonneg _

@[simp]
theorem hardyKrauseSmoothVariation_const (d : ℕ) (c : ℝ) :
    hardyKrauseSmoothVariation d (fun _ : Fin d → ℝ ↦ c) = 0 := by
  rw [hardyKrauseSmoothVariation_def]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have hne : u ≠ ∅ := (Finset.mem_erase.mp hu).1
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hidx : subsetMultiIdx u ≠ 0 := fun h ↦ by
    have := congr_fun h i
    simp [hi] at this
  simp [QMC.mixedPartialDeriv_const, hidx]

/-- Quasi-Monte Carlo quadrature integration error on $[0, 1]^d$:
$\left|\int_{[0, 1]^d} f(x)\,dx - \frac{1}{N}\sum_{k=0}^{N-1} f(P_k)\right|$. -/
noncomputable def qmcQuadError (d : ℕ) (f : (Fin d → ℝ) → ℝ) {N : ℕ}
    (P : Fin N → Fin d → ℝ) : ℝ :=
  |(∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (P k)) / (N : ℝ)|

theorem qmcQuadError_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) {N : ℕ} (P : Fin N → Fin d → ℝ) :
    qmcQuadError d f P =
      |(∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (P k)) / (N : ℝ)| := by rfl

theorem qmcQuadError_nonneg (d : ℕ) (f : (Fin d → ℝ) → ℝ) {N : ℕ} (P : Fin N → Fin d → ℝ) :
    0 ≤ qmcQuadError d f P :=
  abs_nonneg _

/-! ### 2. Zaremba Identity and Multidimensional Koksma--Hlawka Inequality -/

private lemma subsetMultiIdx_image_succ {s : ℕ} (u' : Finset (Fin s)) :
    subsetMultiIdx (u'.image Fin.succ) = Fin.cons 0 (subsetMultiIdx u') := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp [Fin.succ_inj]

private lemma subsetMultiIdx_insert_zero_image_succ {s : ℕ} (u' : Finset (Fin s)) :
    subsetMultiIdx (insert 0 (u'.image Fin.succ)) = Fin.cons 1 (subsetMultiIdx u') := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp [Fin.succ_ne_zero, Fin.succ_inj]

private lemma anchorAtOne_image_succ {s : ℕ} (u' : Finset (Fin s)) (t₀ : ℝ) (t' : Fin s → ℝ) :
    anchorAtOne (u'.image Fin.succ) (Fin.cons t₀ t') = Fin.cons 1 (anchorAtOne u' t') := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp [Fin.succ_inj]

private lemma anchorAtOne_insert_zero_image_succ {s : ℕ} (u' : Finset (Fin s)) (t₀ : ℝ)
    (t' : Fin s → ℝ) :
    anchorAtOne (insert 0 (u'.image Fin.succ)) (Fin.cons t₀ t') =
      Fin.cons t₀ (anchorAtOne u' t') := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp [Fin.succ_ne_zero, Fin.succ_inj]

private lemma continuous_anchorAtOne {s : ℕ} (u : Finset (Fin s)) :
    Continuous (anchorAtOne u) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ u
  · simpa [anchorAtOne_apply, hi] using continuous_apply i
  · simpa [anchorAtOne_apply, hi] using continuous_const

private lemma continuousOn_mixedPartialDeriv_of_isMixedSmooth {s α : ℕ}
    {f : (Fin s → ℝ) → ℝ} (hf : QMC.IsMixedSmooth α f) {ν : Fin s → ℕ}
    (hν : ∀ i, ν i ≤ α) :
    ContinuousOn (QMC.mixedPartialDeriv ν f) (QMC.unitCube s) := by
  cases s with
  | zero => exact continuous_of_discreteTopology.continuousOn
  | succ s => exact hf.1 ν hν

private lemma continuousOn_mixedPartialDeriv_anchorAtOne {s α : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : QMC.IsMixedSmooth α f) {u : Finset (Fin s)} {ν : Fin s → ℕ} (hν : ∀ i, ν i ≤ α) :
    ContinuousOn (fun t ↦ QMC.mixedPartialDeriv ν f (anchorAtOne u t)) (QMC.unitCube s) :=
  (continuousOn_mixedPartialDeriv_of_isMixedSmooth hf hν).comp
    (continuous_anchorAtOne u).continuousOn fun _ ht ↦ anchorAtOne_mem_unitCube u ht

private lemma measurable_prod_lt_indicator {s : ℕ} (x : Fin s → ℝ) (u : Finset (Fin s)) :
    Measurable (fun t : Fin s → ℝ ↦ ∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) :=
  Finset.measurable_prod u fun i _ ↦
    Measurable.ite (measurableSet_lt measurable_const (continuous_apply i).measurable)
      measurable_const measurable_const

private lemma norm_prod_lt_indicator_le_one {s : ℕ} (x t : Fin s → ℝ) (u : Finset (Fin s)) :
    ‖∏ i ∈ u, if x i < t i then (1 : ℝ) else 0‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
  exact Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
    fun _ _ ↦ by split_ifs <;> norm_num

private lemma prod_lt_indicator_integrableOn_unitCube {s : ℕ} {f : (Fin s → ℝ) → ℝ}
    (hf : QMC.IsMixedSmooth 1 f) (x : Fin s → ℝ) (u : Finset (Fin s)) :
    IntegrableOn
      (fun t : Fin s → ℝ ↦
        (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
          QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t))
      (QMC.unitCube s) volume := by
  have hint : IntegrableOn
      (fun t ↦ QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t))
      (QMC.unitCube s) volume :=
    QMC.integrableOn_unitCube_of_continuousOn
      (continuousOn_mixedPartialDeriv_anchorAtOne hf (subsetMultiIdx_le_one u))
  exact hint.bdd_mul (measurable_prod_lt_indicator x u).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ norm_prod_lt_indicator_le_one x t u)

private lemma sum_finset_fin_succ {s : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Finset (Fin (s + 1)) → M) :
    ∑ u : Finset (Fin (s + 1)), F u =
      (∑ u' : Finset (Fin s), F (u'.image Fin.succ)) +
        ∑ u' : Finset (Fin s), F (insert 0 (u'.image Fin.succ)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (s + 1))))
    (fun u ↦ (0 : Fin (s + 1)) ∈ u), add_comm]
  congr 1
  · refine (Finset.sum_bij (fun u' _ ↦ u'.image Fin.succ)
      (fun u' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun u₁ _ u₂ _ h ↦ Finset.image_injective (Fin.succ_injective s) h)
      (fun u hu ↦ ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn, Finset.mem_univ _, ?_⟩)
      fun _ _ ↦ rfl).symm
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [(Finset.mem_filter.mp hu).2]
    · intro j; simp
  · refine (Finset.sum_bij (fun u' _ ↦ insert 0 (u'.image Fin.succ))
      (fun u' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun u₁ _ u₂ _ h ↦ ?_)
      (fun u hu ↦ ⟨u.preimage Fin.succ (Fin.succ_injective s).injOn, Finset.mem_univ _, ?_⟩)
      fun _ _ ↦ rfl).symm
    · ext j
      have hj := Finset.ext_iff.mp h j.succ
      simpa [Fin.succ_ne_zero, Fin.succ_inj] using hj
    · ext i
      refine Fin.cases ?_ ?_ i
      · simp [(Finset.mem_filter.mp hu).2]
      · intro j; simp

private lemma prod_lt_indicator_image_succ {s : ℕ} (x₀ t₀ : ℝ) (x' t' : Fin s → ℝ)
    (u' : Finset (Fin s)) :
    (∏ i ∈ u'.image Fin.succ,
        if (Fin.cons x₀ x' : Fin (s + 1) → ℝ) i <
          (Fin.cons t₀ t' : Fin (s + 1) → ℝ) i then (1 : ℝ) else 0) =
      ∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0 := by
  rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.succ_injective s hab)]
  refine Finset.prod_congr rfl fun j _ ↦ rfl

private lemma prod_lt_indicator_insert_zero_image_succ {s : ℕ} (x₀ t₀ : ℝ) (x' t' : Fin s → ℝ)
    (u' : Finset (Fin s)) :
    (∏ i ∈ insert 0 (u'.image Fin.succ),
        if (Fin.cons x₀ x' : Fin (s + 1) → ℝ) i <
          (Fin.cons t₀ t' : Fin (s + 1) → ℝ) i then (1 : ℝ) else 0) =
      (if x₀ < t₀ then (1 : ℝ) else 0) * ∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0 := by
  rw [Finset.prod_insert (by simp), prod_lt_indicator_image_succ]
  rfl

private lemma zaremba_slice_ftc {s : ℕ} {f : (Fin (s + 1) → ℝ) → ℝ} (hf : QMC.IsMixedSmooth 1 f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (u' : Finset (Fin s)) {t' : Fin s → ℝ}
    (ht' : t' ∈ QMC.unitCube s) :
    ∫ t₀ in (0 : ℝ)..1,
        (if x₀ < t₀ then (1 : ℝ) else 0) *
          QMC.mixedPartialDeriv (Fin.cons 1 (subsetMultiIdx u')) f
            (Fin.cons t₀ (anchorAtOne u' t')) =
      QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons 1 z)) (anchorAtOne u' t') -
        QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons x₀ z))
          (anchorAtOne u' t') := by
  let a' := anchorAtOne u' t'
  have ha' : a' ∈ QMC.unitCube s := anchorAtOne_mem_unitCube u' ht'
  let φ : ℝ → ℝ := fun r ↦
    QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons r z)) a'
  let φ' : ℝ → ℝ := fun r ↦
    QMC.mixedPartialDeriv (Fin.cons 1 (subsetMultiIdx u')) f (Fin.cons r a')
  have hφ_eq (r : ℝ) :
      φ r = QMC.mixedPartialDeriv (Fin.cons 0 (subsetMultiIdx u')) f (Fin.cons r a') := by
    rw [QMC.mixedPartialDeriv_cons, iteratedDeriv_zero]
  have hmap : Continuous (fun r : ℝ ↦ (Fin.cons r a' : Fin (s + 1) → ℝ)) :=
    QMC.continuous_finCons continuous_id continuous_const
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    refine (hf.1 (Fin.cons 0 (subsetMultiIdx u'))
      (Fin.cases (Nat.zero_le 1) (subsetMultiIdx_le_one u'))).comp hmap.continuousOn
      (fun r hr ↦ QMC.cons_mem_unitCube hr ha') |>.congr fun r _ ↦ hφ_eq r
  have hφ'_cont : ContinuousOn φ' (Set.Icc (0 : ℝ) 1) :=
    (hf.1 (Fin.cons 1 (subsetMultiIdx u'))
      (Fin.cases le_rfl (subsetMultiIdx_le_one u'))).comp hmap.continuousOn
      fun r hr ↦ QMC.cons_mem_unitCube hr ha'
  have hφ_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' r) r := fun r hr ↦ by
    have hd := hf.2.1 0 (subsetMultiIdx u') zero_lt_one (subsetMultiIdx_le_one u') a' ha' r hr
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ hφ_eq w)
  have hint_φ' : IntervalIntegrable φ' volume 0 1 := by
    rw [← Set.uIcc_of_le (zero_le_one' ℝ)] at hφ'_cont
    exact hφ'_cont.intervalIntegrable
  have hint_ind :
      IntervalIntegrable (fun t₀ : ℝ ↦ (if x₀ < t₀ then (1 : ℝ) else 0) * φ' t₀) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
    have hmeas : Measurable (fun t₀ : ℝ ↦ if x₀ < t₀ then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp hint_φ').bdd_mul
      hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t₀ ↦ by
        change ‖if x₀ < t₀ then (1 : ℝ) else 0‖ ≤ (1 : ℝ)
        split_ifs <;> norm_num)
  have hsub0 : Set.uIcc (0 : ℝ) x₀ ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hx₀.1, Set.uIcc_of_le (zero_le_one' ℝ)]
    exact Set.Icc_subset_Icc_right hx₀.2
  have hsub1 : Set.uIcc x₀ (1 : ℝ) ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le hx₀.2, Set.uIcc_of_le (zero_le_one' ℝ)]
    exact Set.Icc_subset_Icc_left hx₀.1
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint_ind.mono_set hsub0) (hint_ind.mono_set hsub1)).symm
  have hleft :
      ∫ t₀ in (0 : ℝ)..x₀, (if x₀ < t₀ then (1 : ℝ) else 0) * φ' t₀ = 0 := by
    rw [intervalIntegral.integral_of_le hx₀.1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t₀ ht₀ ↦ by
      have hle : ¬(x₀ < t₀) := not_lt.mpr ht₀.2
      simp [hle]
  have hright :
      ∫ t₀ in x₀..1, (if x₀ < t₀ then (1 : ℝ) else 0) * φ' t₀ = φ 1 - φ x₀ := by
    have hcongr :
        ∫ t₀ in x₀..1, (if x₀ < t₀ then (1 : ℝ) else 0) * φ' t₀ = ∫ t₀ in x₀..1, φ' t₀ := by
      rw [intervalIntegral.integral_of_le hx₀.2, intervalIntegral.integral_of_le hx₀.2]
      refine setIntegral_congr_fun measurableSet_Ioc fun t₀ ht₀ ↦ ?_
      simp [ht₀.1]
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀.2
      (hφ_cont.mono (Set.Icc_subset_Icc_left hx₀.1))
      (fun r hr ↦ hφ_deriv r (Set.Ioo_subset_Ioo_left hx₀.1 hr))
      (hint_φ'.mono_set hsub1)
  change ∫ t₀ in (0 : ℝ)..1, (if x₀ < t₀ then (1 : ℝ) else 0) * φ' t₀ = φ 1 - φ x₀
  rw [hsplit, hleft, hright, zero_add]

/-- **Zaremba identity** (Hlawka 1961 / Zaremba 1968): every function
$f \in \mathrm{IsMixedSmooth}\,1$ on $[0, 1]^s$ admits the exact representation
$$f(x) = \sum_{u \subseteq \mathrm{Fin}\,s} (-1)^{|u|}
  \int_{[0, 1]^s} \left(\prod_{i \in u} \mathbf{1}_{x_i < t_i}\right)
  \partial^{\mathbf{1}_u} f(t_u, 1_{u^c})\,dt$$
for all $x \in [0, 1]^s$. -/
theorem pointwise_eq_zaremba_sum {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : QMC.IsMixedSmooth 1 f)
    {x : Fin s → ℝ} (hx : x ∈ QMC.unitCube s) :
    f x = ∑ u : Finset (Fin s), (-1 : ℝ) ^ u.card *
      ∫ t in QMC.unitCube s,
        (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
          QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) := by
  induction s with
  | zero =>
    have heq : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty u
    rw [heq, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      QMC.setIntegral_unitCube_zero]
    simp only [Finset.prod_empty, one_mul, subsetMultiIdx_empty, QMC.mixedPartialDeriv_zero_order]
    exact congr_arg f (Subsingleton.elim x _)
  | succ s ih =>
    let x₀ : ℝ := x 0
    let x' : Fin s → ℝ := Fin.tail x
    have hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [QMC.unitCube_def] at hx; exact hx 0 (Set.mem_univ 0)
    have hx' : x' ∈ QMC.unitCube s := QMC.tail_mem_unitCube hx
    have hcons_x : (Fin.cons x₀ x' : Fin (s + 1) → ℝ) = x := Fin.cons_self_tail x
    have hf1 : QMC.IsMixedSmooth 1 (fun z : Fin s → ℝ ↦ f (Fin.cons 1 z)) :=
      hf.2.2 1 ⟨zero_le_one, le_rfl⟩
    have hfx₀ : QMC.IsMixedSmooth 1 (fun z : Fin s → ℝ ↦ f (Fin.cons x₀ z)) :=
      hf.2.2 x₀ hx₀
    rw [sum_finset_fin_succ]
    have hsum0 :
        ∑ u' : Finset (Fin s), (-1 : ℝ) ^ (u'.image Fin.succ).card *
          ∫ t in QMC.unitCube (s + 1),
            (∏ i ∈ u'.image Fin.succ, if x i < t i then (1 : ℝ) else 0) *
              QMC.mixedPartialDeriv (subsetMultiIdx (u'.image Fin.succ)) f
                (anchorAtOne (u'.image Fin.succ) t) =
          f (Fin.cons 1 x') := by
      rw [ih hf1 hx']
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.card_image_of_injective _ (Fin.succ_injective s)]
      congr 1
      rw [QMC.setIntegral_unitCube_succ (prod_lt_indicator_integrableOn_unitCube hf x _)]
      have hinner (t₀ : ℝ) :
          ∫ t' in QMC.unitCube s,
              (∏ i ∈ u'.image Fin.succ,
                if x i < (Fin.cons t₀ t' : Fin (s + 1) → ℝ) i then (1 : ℝ) else 0) *
                QMC.mixedPartialDeriv (subsetMultiIdx (u'.image Fin.succ)) f
                  (anchorAtOne (u'.image Fin.succ) (Fin.cons t₀ t')) =
            ∫ t' in QMC.unitCube s,
              (∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0) *
                QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons 1 z))
                  (anchorAtOne u' t') := by
        refine setIntegral_congr_fun (QMC.measurableSet_unitCube s) fun t' _ ↦ ?_
        rw [← hcons_x, prod_lt_indicator_image_succ, subsetMultiIdx_image_succ,
          anchorAtOne_image_succ, QMC.mixedPartialDeriv_cons, iteratedDeriv_zero]
      simp_rw [hinner]
      simp [intervalIntegral.integral_const]
    have hsum1 :
        ∑ u' : Finset (Fin s), (-1 : ℝ) ^ (insert 0 (u'.image Fin.succ)).card *
          ∫ t in QMC.unitCube (s + 1),
            (∏ i ∈ insert 0 (u'.image Fin.succ), if x i < t i then (1 : ℝ) else 0) *
              QMC.mixedPartialDeriv (subsetMultiIdx (insert 0 (u'.image Fin.succ))) f
                (anchorAtOne (insert 0 (u'.image Fin.succ)) t) =
          -f (Fin.cons 1 x') + f (Fin.cons x₀ x') := by
      have hterm (u' : Finset (Fin s)) :
          (-1 : ℝ) ^ (insert 0 (u'.image Fin.succ)).card *
            ∫ t in QMC.unitCube (s + 1),
              (∏ i ∈ insert 0 (u'.image Fin.succ), if x i < t i then (1 : ℝ) else 0) *
                QMC.mixedPartialDeriv (subsetMultiIdx (insert 0 (u'.image Fin.succ))) f
                  (anchorAtOne (insert 0 (u'.image Fin.succ)) t) =
            -((-1 : ℝ) ^ u'.card *
              ∫ t' in QMC.unitCube s,
                (∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0) *
                  QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons 1 z))
                    (anchorAtOne u' t')) +
              (-1 : ℝ) ^ u'.card *
                ∫ t' in QMC.unitCube s,
                  (∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0) *
                    QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons x₀ z))
                      (anchorAtOne u' t') := by
        have hcard : (insert 0 (u'.image Fin.succ)).card = u'.card + 1 := by
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (Fin.succ_injective s)]
        rw [hcard, pow_succ', neg_one_mul]
        rw [QMC.setIntegral_unitCube_succ_swap (prod_lt_indicator_integrableOn_unitCube hf x _)]
        have hslice_eq :
            ∫ t' in QMC.unitCube s, ∫ t₀ in (0 : ℝ)..1,
                (∏ i ∈ insert 0 (u'.image Fin.succ),
                  if x i < (Fin.cons t₀ t' : Fin (s + 1) → ℝ) i then (1 : ℝ) else 0) *
                  QMC.mixedPartialDeriv (subsetMultiIdx (insert 0 (u'.image Fin.succ))) f
                    (anchorAtOne (insert 0 (u'.image Fin.succ)) (Fin.cons t₀ t')) =
              ∫ t' in QMC.unitCube s,
                ((∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0) *
                    QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons 1 z))
                      (anchorAtOne u' t') -
                  (∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0) *
                    QMC.mixedPartialDeriv (subsetMultiIdx u') (fun z ↦ f (Fin.cons x₀ z))
                      (anchorAtOne u' t')) := by
          refine setIntegral_congr_fun (QMC.measurableSet_unitCube s) fun t' ht' ↦ ?_
          have hcongr :
              ∫ t₀ in (0 : ℝ)..1,
                  (∏ i ∈ insert 0 (u'.image Fin.succ),
                    if x i < (Fin.cons t₀ t' : Fin (s + 1) → ℝ) i then (1 : ℝ) else 0) *
                    QMC.mixedPartialDeriv (subsetMultiIdx (insert 0 (u'.image Fin.succ))) f
                      (anchorAtOne (insert 0 (u'.image Fin.succ)) (Fin.cons t₀ t')) =
                (∏ j ∈ u', if x' j < t' j then (1 : ℝ) else 0) *
                  ∫ t₀ in (0 : ℝ)..1,
                    (if x₀ < t₀ then (1 : ℝ) else 0) *
                      QMC.mixedPartialDeriv (Fin.cons 1 (subsetMultiIdx u')) f
                        (Fin.cons t₀ (anchorAtOne u' t')) := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t₀ _ ↦ ?_
            rw [← hcons_x, prod_lt_indicator_insert_zero_image_succ,
              subsetMultiIdx_insert_zero_image_succ, anchorAtOne_insert_zero_image_succ]
            ring
          rw [hcongr, zaremba_slice_ftc hf hx₀ u' ht']
          ring
        rw [hslice_eq, integral_sub
          (prod_lt_indicator_integrableOn_unitCube hf1 x' u')
          (prod_lt_indicator_integrableOn_unitCube hfx₀ x' u')]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← ih hf1 hx',
        ← ih hfx₀ hx']
    rw [hsum0, hsum1, ← hcons_x]
    ring

private lemma measurable_prod_lt_indicator_prod {d : ℕ} (u : Finset (Fin d)) :
    Measurable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ∏ i ∈ u, if p.1 i < p.2 i then (1 : ℝ) else 0) :=
  Finset.measurable_prod u fun i _ ↦
    Measurable.ite
      (measurableSet_lt ((continuous_apply i).comp continuous_fst).measurable
        ((continuous_apply i).comp continuous_snd).measurable)
      measurable_const measurable_const

private lemma integrable_zaremba_prod {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : QMC.IsMixedSmooth 1 f)
    (u : Finset (Fin d)) :
    Integrable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (∏ i ∈ u, if p.1 i < p.2 i then (1 : ℝ) else 0) *
          QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u p.2))
      ((volume.restrict (QMC.unitCube d)).prod (volume.restrict (QMC.unitCube d))) := by
  let μ : Measure (Fin d → ℝ) := volume.restrict (QMC.unitCube d)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, QMC.volume_unitCube]⟩
  have hcont : ContinuousOn
      (fun t ↦ QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t)) (QMC.unitCube d) :=
    continuousOn_mixedPartialDeriv_anchorAtOne hf (subsetMultiIdx_le_one u)
  obtain ⟨C, hC⟩ := ((QMC.isCompact_unitCube d).image_of_continuousOn
    (continuous_abs.comp_continuousOn hcont)).bddAbove
  have hmeas_D : AEStronglyMeasurable
      (fun t ↦ QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t)) μ :=
    hcont.aestronglyMeasurable (QMC.measurableSet_unitCube d)
  have hmeas_p : AEStronglyMeasurable
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (∏ i ∈ u, if p.1 i < p.2 i then (1 : ℝ) else 0) *
          QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u p.2))
      (μ.prod μ) :=
    (measurable_prod_lt_indicator_prod u).aestronglyMeasurable.mul
      (hmeas_D.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  refine Integrable.of_bound hmeas_p (max C 0) ?_
  have hae : ∀ᵐ p : (Fin d → ℝ) × (Fin d → ℝ) ∂(μ.prod μ), p.2 ∈ QMC.unitCube d :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (QMC.measurableSet_unitCube d))
  filter_upwards [hae] with p hp
  rw [norm_mul]
  have h1 : ‖∏ i ∈ u, if p.1 i < p.2 i then (1 : ℝ) else 0‖ ≤ 1 :=
    norm_prod_lt_indicator_le_one p.1 p.2 u
  have h2 : ‖QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u p.2)‖ ≤ max C 0 := by
    rw [Real.norm_eq_abs]
    exact (hC ⟨p.2, hp, rfl⟩).trans (le_max_left _ _)
  calc ‖∏ i ∈ u, if p.1 i < p.2 i then (1 : ℝ) else 0‖ *
        ‖QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u p.2)‖
      ≤ 1 * max C 0 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = max C 0 := one_mul _

private lemma integral_unitCube_prod_lt_eq_volume {d : ℕ} (u : Finset (Fin d)) {t : Fin d → ℝ}
    (ht : t ∈ QMC.unitCube d) :
    ∫ x in QMC.unitCube d, (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) =
      volume.real (axisBox 0 (anchorAtOne u t)) := by
  have hprod : (fun x : Fin d → ℝ ↦ ∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) =
      fun x ↦ ∏ i : Fin d, if i ∈ u then (if x i < t i then (1 : ℝ) else 0) else 1 := by
    ext x
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have ht01 (i : Fin d) : t i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [QMC.unitCube_def] at ht; exact ht i (Set.mem_univ i)
  have h0_anchor (i : Fin d) : 0 ≤ anchorAtOne u t i := by
    simp only [anchorAtOne_apply]; split_ifs
    · exact (ht01 i).1
    · exact zero_le_one
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hfub := MeasureTheory.integral_fin_nat_prod_eq_prod
    (E := fun _ : Fin d ↦ ℝ)
    (μ := fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
    (fun i r ↦ if i ∈ u then (if r < t i then (1 : ℝ) else 0) else 1)
  rw [hprod, QMC.volume_restrict_unitCube d, hfub, volume_real_axisBox_zero h0_anchor]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ u
  · simp only [hi, ↓reduceIte, anchorAtOne_apply]
    have hcongr : Set.EqOn (fun r : ℝ ↦ if r < t i then (1 : ℝ) else 0)
        ((Set.Ico (0 : ℝ) (t i)).indicator fun _ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
      intro r hr
      by_cases hlt : r < t i
      · have hmem : r ∈ Set.Ico (0 : ℝ) (t i) := ⟨hr.1, hlt⟩
        simp [hlt, Set.indicator_of_mem hmem]
      · simp [hlt]
    rw [setIntegral_congr_fun measurableSet_Icc hcongr,
      setIntegral_indicator measurableSet_Ico,
      Set.inter_eq_right.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right (ht01 i).2)),
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ico_of_le (ht01 i).1, sub_zero]
  · simp only [hi, ↓reduceIte, anchorAtOne_apply, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero]

private lemma prod_lt_eq_axisBox_indicator {d : ℕ} (u : Finset (Fin d)) {p t : Fin d → ℝ}
    (hp : p ∈ PaperLib.MeasureTheory.unitCube d) :
    (∏ i ∈ u, if p i < t i then (1 : ℝ) else 0) =
      (axisBox 0 (anchorAtOne u t)).indicator (1 : (Fin d → ℝ) → ℝ) p := by
  classical
  have hp01 (i : Fin d) : 0 ≤ p i ∧ p i < 1 := PaperLib.MeasureTheory.mem_unitCube.mp hp i
  by_cases hmem : p ∈ axisBox 0 (anchorAtOne u t)
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hlt := (mem_axisBox.mp hmem i).2
    simp only [anchorAtOne_apply, hi, ↓reduceIte] at hlt
    simp [hlt]
  · rw [Set.indicator_of_notMem hmem]
    rw [mem_axisBox] at hmem
    push Not at hmem
    obtain ⟨i, hi⟩ := hmem
    have hpi : ¬(p i < anchorAtOne u t i) := fun hlt ↦ hi ⟨(hp01 i).1, hlt⟩
    have hiu : i ∈ u := by
      by_contra hnot
      simp [anchorAtOne_apply, hnot] at hpi
      exact hpi.not_gt (hp01 i).2
    have hlt_not : ¬(p i < t i) := by simpa [anchorAtOne_apply, hiu] using hpi
    exact Finset.prod_eq_zero hiu (by simp [hlt_not])

private lemma normLocalDiscrepancy_unitCube_eq_zero {d N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) :
    BracketingCover.normLocalDiscrepancy P (axisBox (0 : Fin d → ℝ) 1) = 0 := by
  have hbox : axisBox (0 : Fin d → ℝ) 1 = PaperLib.MeasureTheory.unitCube d := by
    ext x; simp [mem_axisBox, PaperLib.MeasureTheory.mem_unitCube]
  have hcnt : pointCount P (axisBox (0 : Fin d → ℝ) 1) = N := by
    classical
    rw [pointCount_eq_card_filter, hbox]
    have hfilt : (Finset.univ.filter fun k : Fin N ↦ P k ∈ PaperLib.MeasureTheory.unitCube d) =
        Finset.univ := Finset.filter_true_of_mem fun k _ ↦ hP k
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hvol : volume.real (axisBox (0 : Fin d → ℝ) 1) = 1 := by
    rw [volume_real_axisBox_zero (t := (1 : Fin d → ℝ)) (fun _ ↦ zero_le_one)]
    simp
  rw [BracketingCover.normLocalDiscrepancy_eq_sub P _ hN.ne', hcnt, hvol,
    div_self (Nat.cast_pos.mpr hN).ne', sub_self]

/-- **Multidimensional Zaremba quadrature error identity**: for $N \ge 1$, points
$P_0, \dots, P_{N-1} \in [0, 1)^d$, and $f \in \mathrm{IsMixedSmooth}\,1$,
$$\int_{[0, 1]^d} f(x)\,dx - \frac{1}{N}\sum_{k=0}^{N-1} f(P_k)
  = \sum_{\emptyset \ne u \subseteq \mathrm{Fin}\,d} (-1)^{|u|}
    \int_{[0, 1]^d} \left(\lambda^d([0, (t_u, 1_{u^c})))
      - \frac{A(P, [0, (t_u, 1_{u^c})))}{N}\right)
    \partial^{\mathbf{1}_u} f(t_u, 1_{u^c})\,dt.$$ -/
theorem integral_sub_avg_eq_zaremba {d N : ℕ} (hN : 0 < N) {P : Fin N → Fin d → ℝ}
    (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) {f : (Fin d → ℝ) → ℝ}
    (hf : QMC.IsMixedSmooth 1 f) :
    (∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (P k)) / (N : ℝ) =
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, (-1 : ℝ) ^ u.card *
        ∫ t in QMC.unitCube d,
          BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) *
            QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hP_closed (k : Fin N) : P k ∈ QMC.unitCube d := by
    rw [QMC.unitCube_def]
    intro i _
    exact Set.Ico_subset_Icc_self (PaperLib.MeasureTheory.mem_unitCube.mp (hP k) i)
  have hint_zaremba (u : Finset (Fin d)) :
      IntegrableOn
        (fun x : Fin d → ℝ ↦ (-1 : ℝ) ^ u.card *
          ∫ t in QMC.unitCube d,
            (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
              QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t))
        (QMC.unitCube d) volume :=
    (integrable_zaremba_prod hf u).integral_prod_left.const_mul _
  have hint_vol_side (u : Finset (Fin d)) :
      IntegrableOn
        (fun t : Fin d → ℝ ↦
          volume.real (axisBox 0 (anchorAtOne u t)) *
            QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t))
        (QMC.unitCube d) volume := by
    have hcont : ContinuousOn
        (fun t ↦ QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t))
        (QMC.unitCube d) :=
      continuousOn_mixedPartialDeriv_anchorAtOne hf (subsetMultiIdx_le_one u)
    have hvol_cont : ContinuousOn (fun t : Fin d → ℝ ↦ ∏ i : Fin d, anchorAtOne u t i)
        (QMC.unitCube d) :=
      (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).comp (continuous_anchorAtOne u)).continuousOn
    have hprod_cont : ContinuousOn
        (fun t : Fin d → ℝ ↦
          (∏ i : Fin d, anchorAtOne u t i) *
            QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t))
        (QMC.unitCube d) := hvol_cont.mul hcont
    refine (QMC.integrableOn_unitCube_of_continuousOn hprod_cont).congr_fun ?_
      (QMC.measurableSet_unitCube d)
    intro t ht
    dsimp only
    rw [volume_real_axisBox_zero]
    intro i
    have hmem := anchorAtOne_mem_unitCube u ht
    rw [QMC.unitCube_def] at hmem
    exact (hmem i (Set.mem_univ i)).1
  have hint_avg_side (u : Finset (Fin d)) :
      IntegrableOn
        (fun t : Fin d → ℝ ↦
          ((pointCount P (axisBox 0 (anchorAtOne u t)) : ℝ) / (N : ℝ)) *
            QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t))
        (QMC.unitCube d) volume := by
    have hsum_int :
        IntegrableOn
          (fun t : Fin d → ℝ ↦
            ∑ k : Fin N,
              ((∏ i ∈ u, if P k i < t i then (1 : ℝ) else 0) *
                QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t)) / (N : ℝ))
          (QMC.unitCube d) volume :=
      integrable_finsetSum Finset.univ fun k _ ↦
        (prod_lt_indicator_integrableOn_unitCube hf (P k) u).div_const _
    refine hsum_int.congr_fun ?_ (QMC.measurableSet_unitCube d)
    intro t _
    dsimp only
    rw [cast_pointCount_eq_sum_indicator, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [prod_lt_eq_axisBox_indicator u (hP k)]
    ring
  have hI_eq :
      ∫ x in QMC.unitCube d, f x =
        ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
          ∫ t in QMC.unitCube d,
            volume.real (axisBox 0 (anchorAtOne u t)) *
              QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) := by
    have hcongr :
        ∫ x in QMC.unitCube d, f x =
          ∫ x in QMC.unitCube d, ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
            ∫ t in QMC.unitCube d,
              (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
                QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) :=
      setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun x hx ↦
        pointwise_eq_zaremba_sum hf hx
    rw [hcongr, integral_finsetSum _ fun u _ ↦ hint_zaremba u]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    let μ : Measure (Fin d → ℝ) := volume.restrict (QMC.unitCube d)
    have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, QMC.volume_unitCube]⟩
    have hfub :
        ∫ x, (∫ t, (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
            QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) ∂μ) ∂μ =
          ∫ t, (∫ x, (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
            QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) ∂μ) ∂μ := by
      rw [← integral_prod _ (integrable_zaremba_prod hf u),
        integral_prod_symm _ (integrable_zaremba_prod hf u)]
    rw [show ∫ x in QMC.unitCube d, ∫ t in QMC.unitCube d,
          (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
            QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) =
        ∫ x, ∫ t, (∏ i ∈ u, if x i < t i then (1 : ℝ) else 0) *
          QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) ∂μ ∂μ from rfl,
      hfub]
    refine setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun t ht ↦ ?_
    rw [integral_mul_const, integral_unitCube_prod_lt_eq_volume u ht]
  have hAvg_eq :
      (∑ k : Fin N, f (P k)) / (N : ℝ) =
        ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
          ∫ t in QMC.unitCube d,
            ((pointCount P (axisBox 0 (anchorAtOne u t)) : ℝ) / (N : ℝ)) *
              QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) := by
    simp_rw [fun k ↦ pointwise_eq_zaremba_sum hf (hP_closed k)]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    congr 1
    rw [← integral_finsetSum _ (fun k _ ↦ prod_lt_indicator_integrableOn_unitCube hf (P k) u),
      ← integral_div]
    refine setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun t _ ↦ ?_
    rw [cast_pointCount_eq_sum_indicator, ← Finset.sum_mul, div_mul_eq_mul_div]
    have hsum : (∑ k : Fin N, ∏ i ∈ u, if P k i < t i then (1 : ℝ) else 0) =
        ∑ k : Fin N, (axisBox 0 (anchorAtOne u t)).indicator (1 : (Fin d → ℝ) → ℝ) (P k) :=
      Finset.sum_congr rfl fun k _ ↦ prod_lt_eq_axisBox_indicator u (hP k)
    rw [hsum]
  have hfull_eq :
      (∫ x in QMC.unitCube d, f x) - (∑ k : Fin N, f (P k)) / (N : ℝ) =
        ∑ u : Finset (Fin d), (-1 : ℝ) ^ u.card *
          ∫ t in QMC.unitCube d,
            BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) *
              QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t) := by
    rw [hI_eq, hAvg_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← mul_sub, ← integral_sub (hint_vol_side u) (hint_avg_side u)]
    congr 1
    refine setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun t _ ↦ ?_
    rw [BracketingCover.normLocalDiscrepancy_eq_sub P _ hN.ne']
    ring
  rw [hfull_eq]
  have huniv : (Finset.univ : Finset (Finset (Fin d))) =
      (Finset.univ : Finset (Fin d)).powerset := by ext u; simp
  rw [huniv]
  have hemp_mem : (∅ : Finset (Fin d)) ∈ (Finset.univ : Finset (Fin d)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hemp_mem]
  have hzero :
      (-1 : ℝ) ^ (∅ : Finset (Fin d)).card *
        ∫ t in QMC.unitCube d,
          BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne ∅ t)) *
            QMC.mixedPartialDeriv (subsetMultiIdx ∅) f (anchorAtOne ∅ t) = 0 := by
    simp [anchorAtOne_empty, normLocalDiscrepancy_unitCube_eq_zero hN hP]
  rw [hzero, zero_add]

/-- **Multidimensional Hardy--Krause Koksma--Hlawka inequality**: for $N \ge 1$, points
$P_0, \dots, P_{N-1} \in [0, 1)^d$, and $f \in \mathrm{IsMixedSmooth}\,1$,
$$\left|\int_{[0, 1]^d} f(x)\,dx - \frac{1}{N}\sum_{k=0}^{N-1} f(P_k)\right|
  \le V_{\mathrm{HK}}(f)\, d^*_\infty(P).$$ -/
theorem abs_integral_sub_avg_le_hardyKrause_mul_starDiscrepancy {d N : ℕ} (hN : 0 < N)
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d)
    {f : (Fin d → ℝ) → ℝ} (hf : QMC.IsMixedSmooth 1 f) :
    qmcQuadError d f P ≤ hardyKrauseSmoothVariation d f * BracketingCover.starDiscrepancy P := by
  rw [qmcQuadError_def, integral_sub_avg_eq_zaremba hN hP hf, hardyKrauseSmoothVariation_def,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  let D : (Fin d → ℝ) → ℝ :=
    fun t ↦ QMC.mixedPartialDeriv (subsetMultiIdx u) f (anchorAtOne u t)
  have hD_cont : ContinuousOn D (QMC.unitCube d) :=
    continuousOn_mixedPartialDeriv_anchorAtOne hf (subsetMultiIdx_le_one u)
  have hD_int : IntegrableOn (fun t ↦ |D t|) (QMC.unitCube d) volume :=
    QMC.integrableOn_unitCube_of_continuousOn (continuous_abs.comp_continuousOn hD_cont)
  have hdisc_bd : ∀ t ∈ QMC.unitCube d,
      |BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t))| ≤
        BracketingCover.starDiscrepancy P := fun t ht ↦
    BracketingCover.abs_normLocalDiscrepancy_le_discrepancy P
      (BracketingCover.mem_anchoredBoxes_iff.mpr
        ⟨anchorAtOne u t, anchorAtOne_mem_closedUnitCube u ht,
          (BracketingCover.anchoredBox_def _).symm⟩)
      (BracketingCover.bddAbove_image_anchoredBoxes P)
  have hmeas_disc :
      AEStronglyMeasurable
        (fun t : Fin d → ℝ ↦
          BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)))
        (volume.restrict (QMC.unitCube d)) := by
    let g : (Fin d → ℝ) → ℝ := fun t ↦
      (∏ i : Fin d, anchorAtOne u t i) -
        (∑ k : Fin N, ∏ i ∈ u, if P k i < t i then (1 : ℝ) else 0) / (N : ℝ)
    have hg_meas : Measurable g :=
      (continuous_finsetProd Finset.univ fun i _ ↦
        (continuous_apply i).comp (continuous_anchorAtOne u)).measurable.sub
        ((Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_prod_lt_indicator (P k) u).div_const _)
    refine hg_meas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (QMC.measurableSet_unitCube d)] with t ht
    have h0 : ∀ i : Fin d, 0 ≤ anchorAtOne u t i := fun i ↦ by
      have hm := anchorAtOne_mem_unitCube u ht
      rw [QMC.unitCube_def] at hm
      exact (hm i (Set.mem_univ i)).1
    dsimp only [g]
    rw [BracketingCover.normLocalDiscrepancy_eq_sub P _ hN.ne', volume_real_axisBox_zero h0,
      cast_pointCount_eq_sum_indicator]
    have hsum : (∑ k : Fin N, ∏ i ∈ u, if P k i < t i then (1 : ℝ) else 0) =
        ∑ k : Fin N, (axisBox 0 (anchorAtOne u t)).indicator (1 : (Fin d → ℝ) → ℝ) (P k) :=
      Finset.sum_congr rfl fun k _ ↦ prod_lt_eq_axisBox_indicator u (hP k)
    rw [hsum]
  have hprod_int :
      IntegrableOn
        (fun t ↦ |BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) * D t|)
        (QMC.unitCube d) volume := by
    have hmeas_prod :
        AEStronglyMeasurable
          (fun t ↦ |BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) * D t|)
          (volume.restrict (QMC.unitCube d)) :=
      (hmeas_disc.mul (hD_cont.aestronglyMeasurable (QMC.measurableSet_unitCube d))).norm
    refine (hD_int.const_mul (BracketingCover.starDiscrepancy P)).mono' hmeas_prod ?_
    filter_upwards [ae_restrict_mem (QMC.measurableSet_unitCube d)] with t ht
    rw [Real.norm_eq_abs, abs_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hdisc_bd t ht) (abs_nonneg _)
  have hle_abs :
      |∫ t in QMC.unitCube d,
          BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) * D t| ≤
        ∫ t in QMC.unitCube d,
          |BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) * D t| := by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm
        (fun t ↦ BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) * D t)
        (μ := volume.restrict (QMC.unitCube d)))
  calc |∫ t in QMC.unitCube d,
          BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) * D t|
      ≤ ∫ t in QMC.unitCube d,
          |BracketingCover.normLocalDiscrepancy P (axisBox 0 (anchorAtOne u t)) * D t| := hle_abs
    _ ≤ ∫ t in QMC.unitCube d, BracketingCover.starDiscrepancy P * |D t| := by
        refine setIntegral_mono_on hprod_int (hD_int.const_mul _) (QMC.measurableSet_unitCube d)
          fun t ht ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hdisc_bd t ht) (abs_nonneg _)
    _ = (∫ t in QMC.unitCube d, |D t|) * BracketingCover.starDiscrepancy P := by
        rw [integral_const_mul, mul_comm]

/-! ### 3. Open-Domain Mixed Smoothness, Algebraic Closure, and Separable Products -/

/-- Mixed $C^\alpha$ smoothness of $F : (\mathrm{Fin}\,s \to \mathbb{R}) \to \mathbb{R}$ on an
open-cube domain $U^s$ ($U \subseteq \mathbb{R}$): unlike `QMC.IsMixedSmooth` on the closed cube
$[0, 1]^s$, differentiating on an open neighborhood $U \supseteq [0, 1]$ ensures two-sided
`iteratedDeriv` linearity at all boundary faces of $[0, 1]^s$. -/
def IsMixedSmoothOn (U : Set ℝ) : ∀ {s : ℕ}, ℕ → ((Fin s → ℝ) → ℝ) → Prop
  | 0, _, _ => True
  | s + 1, α, F =>
    (∀ ν : Fin (s + 1) → ℕ, (∀ i, ν i ≤ α) →
      ContinuousOn (QMC.mixedPartialDeriv ν F) (Set.pi Set.univ fun _ ↦ U)) ∧
    (∀ (j : ℕ) (ν' : Fin s → ℕ), j < α → (∀ i, ν' i ≤ α) →
      ∀ y ∈ Set.pi Set.univ (fun _ : Fin s ↦ U), ∀ t ∈ U,
        HasDerivAt
          (fun u ↦ QMC.mixedPartialDeriv (Fin.cons j ν') F (Fin.cons u y))
          (QMC.mixedPartialDeriv (Fin.cons (j + 1) ν') F (Fin.cons t y)) t) ∧
    (∀ t ∈ U, IsMixedSmoothOn U α (fun y : Fin s → ℝ ↦ F (Fin.cons t y)))

theorem isMixedSmoothOn_zero_dim (U : Set ℝ) (α : ℕ) (F : (Fin 0 → ℝ) → ℝ) :
    IsMixedSmoothOn U α F ↔ True := by rfl

@[simp]
theorem isMixedSmoothOn_zero_dim_trivial (U : Set ℝ) (α : ℕ) (F : (Fin 0 → ℝ) → ℝ) :
    IsMixedSmoothOn U α F := trivial

theorem isMixedSmoothOn_succ_iff {s : ℕ} (U : Set ℝ) (α : ℕ) (F : (Fin (s + 1) → ℝ) → ℝ) :
    IsMixedSmoothOn U α F ↔
      (∀ ν : Fin (s + 1) → ℕ, (∀ i, ν i ≤ α) →
        ContinuousOn (QMC.mixedPartialDeriv ν F) (Set.pi Set.univ fun _ ↦ U)) ∧
      (∀ (j : ℕ) (ν' : Fin s → ℕ), j < α → (∀ i, ν' i ≤ α) →
        ∀ y ∈ Set.pi Set.univ (fun _ : Fin s ↦ U), ∀ t ∈ U,
          HasDerivAt
            (fun u ↦ QMC.mixedPartialDeriv (Fin.cons j ν') F (Fin.cons u y))
            (QMC.mixedPartialDeriv (Fin.cons (j + 1) ν') F (Fin.cons t y)) t) ∧
      (∀ t ∈ U, IsMixedSmoothOn U α (fun y : Fin s → ℝ ↦ F (Fin.cons t y))) := by
  rfl

theorem isMixedSmoothOn_mono {U V : Set ℝ} (hUV : V ⊆ U) :
    ∀ {s α : ℕ} {F : (Fin s → ℝ) → ℝ}, IsMixedSmoothOn U α F → IsMixedSmoothOn V α F
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hF =>
    ⟨fun ν hν ↦ (hF.1 ν hν).mono (Set.pi_mono fun _ _ ↦ hUV),
     fun j ν' hj hν' y hy t ht ↦
      hF.2.1 j ν' hj hν' y (fun i hi ↦ hUV (hy i hi)) t (hUV ht),
     fun t ht ↦ isMixedSmoothOn_mono hUV (hF.2.2 t (hUV ht))⟩

theorem isMixedSmooth_of_isMixedSmoothOn {U : Set ℝ} (hU : Set.Icc (0 : ℝ) 1 ⊆ U) :
    ∀ {s α : ℕ} {F : (Fin s → ℝ) → ℝ}, IsMixedSmoothOn U α F → QMC.IsMixedSmooth α F
  | 0, _, _, _ => trivial
  | s + 1, _, _, hF =>
    ⟨fun ν hν ↦ (hF.1 ν hν).mono (by
      rw [QMC.unitCube_def]; exact Set.pi_mono fun _ _ ↦ hU),
     fun j ν' hj hν' y hy t ht ↦
      hF.2.1 j ν' hj hν' y (fun i _ ↦ by
        rw [QMC.unitCube_def] at hy; exact hU (hy i (Set.mem_univ i)))
        t (hU (Set.Ioo_subset_Icc_self ht)),
     fun t ht ↦ isMixedSmooth_of_isMixedSmoothOn hU (hF.2.2 t (hU ht))⟩

theorem isMixedSmoothOn_Ioo_of_isMixedSmooth :
    ∀ {s α : ℕ} {F : (Fin s → ℝ) → ℝ},
      QMC.IsMixedSmooth α F → IsMixedSmoothOn (Set.Ioo (0 : ℝ) 1) α F
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hF =>
    ⟨fun ν hν ↦ (hF.1 ν hν).mono (by
      rw [QMC.unitCube_def]; exact Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self),
     fun j ν' hj hν' y hy t ht ↦
      hF.2.1 j ν' hj hν' y (fun i _ ↦ Set.Ioo_subset_Icc_self (hy i (Set.mem_univ i))) t ht,
     fun t ht ↦ isMixedSmoothOn_Ioo_of_isMixedSmooth (hF.2.2 t (Set.Ioo_subset_Icc_self ht))⟩

private lemma contDiffOn_slice_of_isMixedSmoothOn {s α : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {F : (Fin (s + 1) → ℝ) → ℝ} (hF : IsMixedSmoothOn U α F)
    {ν' : Fin s → ℕ} (hν' : ∀ i, ν' i ≤ α)
    {y : Fin s → ℝ} (hy : y ∈ Set.pi Set.univ fun _ : Fin s ↦ U) :
    ContDiffOn ℝ α
      (fun u ↦ QMC.mixedPartialDeriv ν' (fun z ↦ F (Fin.cons u z)) y) U := by
  let φ : ℝ → ℝ := fun u ↦ QMC.mixedPartialDeriv ν' (fun z ↦ F (Fin.cons u z)) y
  have hφ_eq (m : ℕ) (u : ℝ) :
      iteratedDeriv m φ u = QMC.mixedPartialDeriv (Fin.cons m ν') F (Fin.cons u y) := by
    rw [QMC.mixedPartialDeriv_cons]
  have hmap : Continuous (fun u : ℝ ↦ (Fin.cons u y : Fin (s + 1) → ℝ)) :=
    QMC.continuous_finCons continuous_id continuous_const
  have hm_maps : ∀ u ∈ U, Fin.cons u y ∈ Set.pi Set.univ fun _ : Fin (s + 1) ↦ U := by
    intro u hu i _
    refine Fin.cases hu (fun j ↦ hy j (Set.mem_univ j)) i
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hU.uniqueDiffOn]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · refine ContinuousOn.congr ?_ (fun u hu ↦ iteratedDerivWithin_of_isOpen hU hu)
    have hc := (hF.1 (Fin.cons m ν') (Fin.cases hm hν')).comp hmap.continuousOn hm_maps
    exact hc.congr fun u _ ↦ hφ_eq m u
  · refine DifferentiableOn.congr ?_ (fun u hu ↦ iteratedDerivWithin_of_isOpen hU hu)
    intro t ht
    have hd := hF.2.1 m ν' hm hν' y hy t ht
    have hd' : HasDerivAt (iteratedDeriv m φ)
        (QMC.mixedPartialDeriv (Fin.cons (m + 1) ν') F (Fin.cons t y)) t :=
      hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ hφ_eq m u)
    exact hd'.differentiableAt.differentiableWithinAt

private lemma contDiffAt_slice_of_isMixedSmoothOn {s α : ℕ} {U : Set ℝ} (hU : IsOpen U)
    {F : (Fin (s + 1) → ℝ) → ℝ} (hF : IsMixedSmoothOn U α F)
    {ν' : Fin s → ℕ} (hν' : ∀ i, ν' i ≤ α)
    {y : Fin s → ℝ} (hy : y ∈ Set.pi Set.univ fun _ : Fin s ↦ U)
    {j : ℕ} (hj : j ≤ α) {t : ℝ} (ht : t ∈ U) :
    ContDiffAt ℝ j (fun u ↦ QMC.mixedPartialDeriv ν' (fun z ↦ F (Fin.cons u z)) y) t :=
  ((contDiffOn_slice_of_isMixedSmoothOn hU hF hν' hy).contDiffAt (hU.mem_nhds ht)).of_le
    (Nat.cast_le.mpr hj)

/-- Coordinatewise mixed partial derivatives are additive on open mixed-smoothness domains. -/
theorem mixedPartialDeriv_add :
    ∀ {s α : ℕ} {U : Set ℝ}, IsOpen U → ∀ {f g : (Fin s → ℝ) → ℝ},
      IsMixedSmoothOn U α f → IsMixedSmoothOn U α g →
      ∀ {ν : Fin s → ℕ}, (∀ i, ν i ≤ α) → ∀ {x : Fin s → ℝ}, (∀ i, x i ∈ U) →
        QMC.mixedPartialDeriv ν (f + g) x =
          QMC.mixedPartialDeriv ν f x + QMC.mixedPartialDeriv ν g x
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | s + 1, α, U, hU, f, g, hf, hg, ν, hν, x, hx => by
    let x' := Fin.tail x
    let ν' := Fin.tail ν
    have hx' : ∀ i : Fin s, x' i ∈ U := fun i ↦ hx i.succ
    have hx'_pi : x' ∈ Set.pi Set.univ fun _ : Fin s ↦ U := fun i _ ↦ hx' i
    have hν' : ∀ i : Fin s, ν' i ≤ α := fun i ↦ hν i.succ
    let φf : ℝ → ℝ := fun u ↦ QMC.mixedPartialDeriv ν' (fun z ↦ f (Fin.cons u z)) x'
    let φg : ℝ → ℝ := fun u ↦ QMC.mixedPartialDeriv ν' (fun z ↦ g (Fin.cons u z)) x'
    let φfg : ℝ → ℝ := fun u ↦ QMC.mixedPartialDeriv ν' (fun z ↦ (f + g) (Fin.cons u z)) x'
    have hev : φfg =ᶠ[𝓝 (x 0)] (φf + φg) := by
      refine Filter.eventually_of_mem (hU.mem_nhds (hx 0)) fun u hu ↦ ?_
      exact mixedPartialDeriv_add hU (hf.2.2 u hu) (hg.2.2 u hu) hν' hx'
    rw [QMC.mixedPartialDeriv_succ, QMC.mixedPartialDeriv_succ, QMC.mixedPartialDeriv_succ]
    change iteratedDeriv (ν 0) φfg (x 0) =
      iteratedDeriv (ν 0) φf (x 0) + iteratedDeriv (ν 0) φg (x 0)
    rw [hev.iteratedDeriv_eq (ν 0)]
    exact iteratedDeriv_add
      (contDiffAt_slice_of_isMixedSmoothOn hU hf hν' hx'_pi (hν 0) (hx 0))
      (contDiffAt_slice_of_isMixedSmoothOn hU hg hν' hx'_pi (hν 0) (hx 0))

/-- Interior additivity of `QMC.mixedPartialDeriv` on $(0, 1)^s$ directly from
`QMC.IsMixedSmooth`. -/
theorem mixedPartialDeriv_add_interior {s α : ℕ} {f g : (Fin s → ℝ) → ℝ}
    (hf : QMC.IsMixedSmooth α f) (hg : QMC.IsMixedSmooth α g) {ν : Fin s → ℕ}
    (hν : ∀ i, ν i ≤ α) {x : Fin s → ℝ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    QMC.mixedPartialDeriv ν (f + g) x =
      QMC.mixedPartialDeriv ν f x + QMC.mixedPartialDeriv ν g x :=
  mixedPartialDeriv_add isOpen_Ioo
    (isMixedSmoothOn_Ioo_of_isMixedSmooth hf)
    (isMixedSmoothOn_Ioo_of_isMixedSmooth hg) hν hx

/-- Additive closure of `IsMixedSmoothOn` on any open set $U \subseteq \mathbb{R}$. -/
theorem isMixedSmoothOn_add :
    ∀ {s α : ℕ} {U : Set ℝ}, IsOpen U → ∀ {f g : (Fin s → ℝ) → ℝ},
      IsMixedSmoothOn U α f → IsMixedSmoothOn U α g → IsMixedSmoothOn U α (f + g)
  | 0, _, _, _, _, _, _, _ => trivial
  | s + 1, α, U, hU, f, g, hf, hg => by
    refine ⟨fun ν hν ↦ ?_, fun j ν' hj hν' y hy t ht ↦ ?_, fun t ht ↦ ?_⟩
    · refine ((hf.1 ν hν).add (hg.1 ν hν)).congr fun x hx ↦ ?_
      exact mixedPartialDeriv_add hU hf hg hν (fun i ↦ hx i (Set.mem_univ i))
    · have hyU : ∀ i : Fin s, y i ∈ U := fun i ↦ hy i (Set.mem_univ i)
      have hsum_d :
          HasDerivAt
            (fun u ↦ QMC.mixedPartialDeriv (Fin.cons j ν') f (Fin.cons u y) +
              QMC.mixedPartialDeriv (Fin.cons j ν') g (Fin.cons u y))
            (QMC.mixedPartialDeriv (Fin.cons (j + 1) ν') f (Fin.cons t y) +
              QMC.mixedPartialDeriv (Fin.cons (j + 1) ν') g (Fin.cons t y)) t :=
        (hf.2.1 j ν' hj hν' y hy t ht).add (hg.2.1 j ν' hj hν' y hy t ht)
      have hcons_eq : ∀ u ∈ U,
          QMC.mixedPartialDeriv (Fin.cons j ν') (f + g) (Fin.cons u y) =
            QMC.mixedPartialDeriv (Fin.cons j ν') f (Fin.cons u y) +
              QMC.mixedPartialDeriv (Fin.cons j ν') g (Fin.cons u y) := fun u hu ↦
        mixedPartialDeriv_add hU hf hg (Fin.cases hj.le hν') (Fin.cases hu hyU)
      have hval_eq :
          QMC.mixedPartialDeriv (Fin.cons (j + 1) ν') (f + g) (Fin.cons t y) =
            QMC.mixedPartialDeriv (Fin.cons (j + 1) ν') f (Fin.cons t y) +
              QMC.mixedPartialDeriv (Fin.cons (j + 1) ν') g (Fin.cons t y) :=
        mixedPartialDeriv_add hU hf hg (Fin.cases (Nat.succ_le_of_lt hj) hν') (Fin.cases ht hyU)
      rw [hval_eq]
      exact hsum_d.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds ht) fun u hu ↦ hcons_eq u hu)
    · exact isMixedSmoothOn_add hU (hf.2.2 t ht) (hg.2.2 t ht)

/-- Additive closure of `QMC.IsMixedSmooth` when both summands are mixed $C^\alpha$ smooth on an
open neighborhood $U \supseteq [0, 1]$. -/
theorem isMixedSmooth_add {s α : ℕ} {U : Set ℝ} (hU : IsOpen U) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ U)
    {f g : (Fin s → ℝ) → ℝ} (hf : IsMixedSmoothOn U α f) (hg : IsMixedSmoothOn U α g) :
    QMC.IsMixedSmooth α (f + g) :=
  isMixedSmooth_of_isMixedSmoothOn hIcc (isMixedSmoothOn_add hU hf hg)

/-- Scalar homogeneity of `QMC.mixedPartialDeriv` (unconditional in $f$ and $c$). -/
theorem mixedPartialDeriv_const_mul (c : ℝ) :
    ∀ {s : ℕ} (ν : Fin s → ℕ) (f : (Fin s → ℝ) → ℝ) (x : Fin s → ℝ),
      QMC.mixedPartialDeriv ν (fun y ↦ c * f y) x = c * QMC.mixedPartialDeriv ν f x
  | 0, _, _, _ => rfl
  | s + 1, ν, f, x => by
    rw [QMC.mixedPartialDeriv_succ, QMC.mixedPartialDeriv_succ]
    have hfun :
        (fun t : ℝ ↦
            QMC.mixedPartialDeriv (Fin.tail ν) (fun y ↦ c * f (Fin.cons t y)) (Fin.tail x)) =
          fun t : ℝ ↦
            c * QMC.mixedPartialDeriv (Fin.tail ν) (fun y ↦ f (Fin.cons t y)) (Fin.tail x) :=
      funext fun t ↦ mixedPartialDeriv_const_mul c (Fin.tail ν) (fun y ↦ f (Fin.cons t y))
        (Fin.tail x)
    rw [hfun, iteratedDeriv_const_mul_field]

/-- Scalar-multiplication closure of `IsMixedSmoothOn`. -/
theorem isMixedSmoothOn_const_mul (U : Set ℝ) (c : ℝ) :
    ∀ {s α : ℕ} {f : (Fin s → ℝ) → ℝ}, IsMixedSmoothOn U α f →
      IsMixedSmoothOn U α (fun x ↦ c * f x)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hf =>
    ⟨fun ν hν ↦ (continuousOn_const.mul (hf.1 ν hν)).congr fun x _ ↦
        mixedPartialDeriv_const_mul c ν _ x,
     fun j ν' hj hν' y hy t ht ↦ by
        have hd := (hf.2.1 j ν' hj hν' y hy t ht).const_mul c
        rw [← mixedPartialDeriv_const_mul c (Fin.cons (j + 1) ν') _ (Fin.cons t y)] at hd
        exact hd.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦
            mixedPartialDeriv_const_mul c (Fin.cons j ν') _ (Fin.cons u y)),
     fun t ht ↦ isMixedSmoothOn_const_mul U c (hf.2.2 t ht)⟩

/-- Scalar-multiplication closure of `QMC.IsMixedSmooth`. -/
theorem isMixedSmooth_const_mul (c : ℝ) :
    ∀ {s α : ℕ} {f : (Fin s → ℝ) → ℝ}, QMC.IsMixedSmooth α f →
      QMC.IsMixedSmooth α (fun x ↦ c * f x)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hf =>
    ⟨fun ν hν ↦ (continuousOn_const.mul (hf.1 ν hν)).congr fun x _ ↦
        mixedPartialDeriv_const_mul c ν _ x,
     fun j ν' hj hν' y hy t ht ↦ by
        have hd := (hf.2.1 j ν' hj hν' y hy t ht).const_mul c
        rw [← mixedPartialDeriv_const_mul c (Fin.cons (j + 1) ν') _ (Fin.cons t y)] at hd
        exact hd.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦
            mixedPartialDeriv_const_mul c (Fin.cons j ν') _ (Fin.cons u y)),
     fun t ht ↦ isMixedSmooth_const_mul c (hf.2.2 t ht)⟩

/-- Exact formula for mixed partial derivatives of a scalar multiple of a separable product
$x \mapsto c \prod_{i \in \mathrm{Fin}\,s} g_i(x_i)$. -/
theorem mixedPartialDeriv_const_mul_prod (c : ℝ) :
    ∀ {s : ℕ} (ν : Fin s → ℕ) (g : Fin s → ℝ → ℝ) (x : Fin s → ℝ),
      QMC.mixedPartialDeriv ν (fun y ↦ c * ∏ i : Fin s, g i (y i)) x =
        c * ∏ i : Fin s, iteratedDeriv (ν i) (g i) (x i)
  | 0, _, _, _ => by simp [QMC.mixedPartialDeriv_zero_dim]
  | s + 1, ν, g, x => by
    rw [QMC.mixedPartialDeriv_succ]
    let K : ℝ := c * ∏ j : Fin s, iteratedDeriv (ν j.succ) (g j.succ) (x j.succ)
    have hinner (t : ℝ) :
        QMC.mixedPartialDeriv (Fin.tail ν)
            (fun y ↦ c * ∏ i : Fin (s + 1), g i ((Fin.cons t y : Fin (s + 1) → ℝ) i))
            (Fin.tail x) =
          g 0 t * K := by
      have hfun :
          (fun y : Fin s → ℝ ↦
              c * ∏ i : Fin (s + 1), g i ((Fin.cons t y : Fin (s + 1) → ℝ) i)) =
            fun y ↦ (c * g 0 t) * ∏ j : Fin s, g j.succ (y j) := by
        ext y; rw [Fin.prod_univ_succ]; simp [mul_assoc]
      rw [hfun, mixedPartialDeriv_const_mul_prod (c * g 0 t) (Fin.tail ν) (fun j ↦ g j.succ)
        (Fin.tail x)]
      dsimp only [K]; simp [Fin.tail]; ring
    simp_rw [hinner, iteratedDeriv_mul_const_field]
    dsimp only [K]
    rw [Fin.prod_univ_succ]
    ring

/-- Open-domain mixed $C^\alpha$ smoothness of a separable product
$x \mapsto c \prod_{i \in \mathrm{Fin}\,s} g_i(x_i)$ whenever each factor $g_i$ is
`ContDiff ℝ α`. -/
theorem isMixedSmoothOn_const_mul_prod (U : Set ℝ) (c : ℝ) :
    ∀ {s α : ℕ} {g : Fin s → ℝ → ℝ}, (∀ i, ContDiff ℝ α (g i)) →
      IsMixedSmoothOn U α (fun x ↦ c * ∏ i : Fin s, g i (x i))
  | 0, _, _, _ => trivial
  | s + 1, α, g, hg => by
    refine ⟨fun ν hν ↦ ?_, fun j ν' hj hν' y _ t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hcont : Continuous (fun x : Fin (s + 1) → ℝ ↦
          c * ∏ i : Fin (s + 1), iteratedDeriv (ν i) (g i) (x i)) :=
        continuous_const.mul (continuous_finsetProd Finset.univ fun i _ ↦
          ((hg i).continuous_iteratedDeriv (ν i) (Nat.cast_le.mpr (hν i))).comp
            (continuous_apply i))
      exact hcont.continuousOn.congr fun x _ ↦ mixedPartialDeriv_const_mul_prod c ν g x
    · let K : ℝ := c * ∏ i : Fin s, iteratedDeriv (ν' i) (g i.succ) (y i)
      have heq (u : ℝ) :
          QMC.mixedPartialDeriv (Fin.cons j ν')
              (fun x ↦ c * ∏ i : Fin (s + 1), g i (x i)) (Fin.cons u y) =
            iteratedDeriv j (g 0) u * K := by
        rw [mixedPartialDeriv_const_mul_prod, Fin.prod_univ_succ]
        dsimp only [K]; simp; ring
      have heq_succ :
          QMC.mixedPartialDeriv (Fin.cons (j + 1) ν')
              (fun x ↦ c * ∏ i : Fin (s + 1), g i (x i)) (Fin.cons t y) =
            iteratedDeriv (j + 1) (g 0) t * K := by
        rw [mixedPartialDeriv_const_mul_prod, Fin.prod_univ_succ]
        dsimp only [K]; simp; ring
      have hdiff : DifferentiableAt ℝ (iteratedDeriv j (g 0)) t :=
        ((hg 0).differentiable_iteratedDeriv j (Nat.cast_lt.mpr hj)).differentiableAt
      have hd : HasDerivAt (fun u ↦ iteratedDeriv j (g 0) u * K)
          (iteratedDeriv (j + 1) (g 0) t * K) t := by
        rw [iteratedDeriv_succ]
        exact hdiff.hasDerivAt.mul_const K
      rw [heq_succ]
      exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ heq u)
    · have hslice :
          (fun y : Fin s → ℝ ↦
              c * ∏ i : Fin (s + 1), g i ((Fin.cons t y : Fin (s + 1) → ℝ) i)) =
            fun y ↦ (c * g 0 t) * ∏ i : Fin s, g i.succ (y i) := by
        ext y; rw [Fin.prod_univ_succ]; simp [mul_assoc]
      rw [hslice]
      exact isMixedSmoothOn_const_mul_prod U (c * g 0 t) fun i ↦ hg i.succ

/-- Mixed $C^\alpha$ smoothness of a separable product
$x \mapsto c \prod_{i \in \mathrm{Fin}\,s} g_i(x_i)$ on $[0, 1]^s$ whenever each factor $g_i$ is
`ContDiff ℝ α`. -/
theorem isMixedSmooth_const_mul_prod {s α : ℕ} (c : ℝ) {g : Fin s → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ α (g i)) :
    QMC.IsMixedSmooth α (fun x ↦ c * ∏ i : Fin s, g i (x i)) :=
  isMixedSmooth_of_isMixedSmoothOn (Set.subset_univ _)
    (isMixedSmoothOn_const_mul_prod Set.univ c hg)

/-- Concrete 2D witness: $f(x_0, x_1) = x_0 x_1$ lies in `QMC.IsMixedSmooth 1` and has exact
Hardy--Krause smooth variation $V_{\mathrm{HK}}(f) = 3$. -/
theorem hardyKrauseSmoothVariation_mul_two_fin2 :
    QMC.IsMixedSmooth 1 (fun x : Fin 2 → ℝ ↦ x 0 * x 1) ∧
      hardyKrauseSmoothVariation 2 (fun x : Fin 2 → ℝ ↦ x 0 * x 1) = 3 := by
  have hrew : (fun x : Fin 2 → ℝ ↦ x 0 * x 1) =
      fun x ↦ (1 : ℝ) * ∏ i : Fin 2, (id : ℝ → ℝ) (x i) := by
    ext x; simp [Fin.prod_univ_two]
  refine ⟨?_, ?_⟩
  · rw [hrew]
    exact isMixedSmooth_const_mul_prod 1 fun _ ↦ contDiff_id
  · rw [hardyKrauseSmoothVariation_def, hrew]
    have hconst (u : Finset (Fin 2)) (t : Fin 2 → ℝ) :
        |QMC.mixedPartialDeriv (subsetMultiIdx u)
            (fun x ↦ (1 : ℝ) * ∏ i : Fin 2, (id : ℝ → ℝ) (x i)) (anchorAtOne u t)| = 1 := by
      rw [mixedPartialDeriv_const_mul_prod, one_mul]
      have hfac (i : Fin 2) :
          iteratedDeriv (subsetMultiIdx u i) id (anchorAtOne u t i) = 1 := by
        by_cases hi : i ∈ u
        · simp [hi, iteratedDeriv_one]
        · simp [hi, iteratedDeriv_zero]
      simp only [Fin.prod_univ_two, hfac, mul_one, abs_one]
    have hint : ∫ _ in QMC.unitCube 2, (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, QMC.volume_unitCube,
        ENNReal.toReal_one]
    simp_rw [hconst, hint]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Finset.univ : Finset (Fin 2)).powerset.erase ∅).card = 3 := by decide
    rw [hcard]
    norm_num

end NumberTheory.Discrepancy
