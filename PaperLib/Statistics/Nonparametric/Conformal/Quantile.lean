module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Probability.Exchangeability.Family

import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Finite-Sample Empirical Quantiles, Exchangeable Coverage, and Quantile Consistency

This module develops finite-sample empirical quantiles of nonempty finite score families via
canonical empirical measures (`empiricalMeasureOfFintype`), empirical cumulative distribution
functions (`empiricalCdfOfFintype`), and generalized quantile functions
(`MeasureTheory.Measure.quantile`), establishes exact finite-sample coverage lower bounds and
tie-free ceiling formulas under finite exchangeability (`ExchangeableFamily`), and proves general
perturbed empirical quantile consistency in probability at a unique continuity point of the
limiting cumulative distribution function.

## Main declarations

- `ProbabilityTheory.fintypeEmpiricalQuantile`,
  `ProbabilityTheory.fintypeEmpiricalQuantile_le_iff`,
  `ProbabilityTheory.fintypeEmpiricalQuantile_one`,
  `ProbabilityTheory.le_fintypeEmpiricalQuantile_iff`,
  `ProbabilityTheory.le_empiricalCdfOfFintype_fintypeEmpiricalQuantile`,
  `ProbabilityTheory.empiricalCdfOfFintype_fintypeEmpiricalQuantile_lt`,
  `ProbabilityTheory.empiricalCdfOfFintype_fintypeEmpiricalQuantile_eq_of_injective`,
  `ProbabilityTheory.measurable_fintypeEmpiricalQuantile`: finite-sample empirical quantiles, Galois
  characterization on `(0, 1]`, strict left-tail crossing characterization, exact fraction lower
  and distinct-score upper bounds, and Borel measurability.
- `ProbabilityTheory.exchangeableFamily_iff_forall_perm_map_eq`,
  `ProbabilityTheory.exchangeableFamily_of_equivariant`,
  `ProbabilityTheory.exchangeableFamily_of_comp`,
  `ProbabilityTheory.measureReal_le_fintypeEmpiricalQuantile_eq_integral`,
  `ProbabilityTheory.measureReal_le_fintypeEmpiricalQuantile_ge`,
  `ProbabilityTheory.measureReal_le_fintypeEmpiricalQuantile_eq_of_ae_ne`,
  `ProbabilityTheory.measureReal_le_fintypeEmpiricalQuantile_le_of_ae_ne`: exchangeability bridge to
  permutation invariance, exact finite-sample exchangeable quantile coverage lower bound, and
  tie-free exact ceiling formula and upper bound.
- `ProbabilityTheory.cdf_quantile_eq_of_continuousAt`,
  `ProbabilityTheory.quantile_eq_of_cdf_sub_lt_and_lt_cdf_add`,
  `ProbabilityTheory.unique_continuity_quantile_iff`,
  `ProbabilityTheory.sInf_mem_Icc_of_monotone`,
  `ProbabilityTheory.tendsto_sInf_le_in_measure_of_monotone`,
  `ProbabilityTheory.tendsto_fintypeEmpiricalQuantile_in_measure`,
  `ProbabilityTheory.tendsto_fintypeEmpiricalQuantile_in_measure_of_unique_quantile`,
  `ProbabilityTheory.tendsto_fintypeEmpiricalQuantile_const_in_measure`,
  `ProbabilityTheory.tendsto_fintypeEmpiricalQuantile_inflated_in_measure`: characterization of
  unique continuity-point quantiles and convergence in probability of empirical quantiles (at both
  constant and conformal-inflated levels) from pointwise convergence in probability of monotone
  random cumulative distribution functions.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Sample Empirical Quantiles -/

section EmpiricalQuantile

variable {κ κ' : Type*} [Fintype κ] [Nonempty κ] [Fintype κ'] [Nonempty κ']

/-- The finite-sample empirical quantile at level $u \in \mathbb{R}$ of a nonempty finite family
of real scores $s : \kappa \to \mathbb{R}$, defined as the generalized inverse cumulative
distribution function `MeasureTheory.Measure.quantile` of
`TauCeti.Probability.empiricalMeasureOfFintype s`. -/
def fintypeEmpiricalQuantile (s : κ → ℝ) (u : ℝ) : ℝ :=
  (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).quantile u

/-- Unfolding identity expressing `fintypeEmpiricalQuantile s u` as the quantile of
`TauCeti.Probability.empiricalMeasureOfFintype s`. -/
lemma fintypeEmpiricalQuantile_def (s : κ → ℝ) (u : ℝ) :
    fintypeEmpiricalQuantile s u =
      (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).quantile u :=
  rfl

/-- Infimum representation of `fintypeEmpiricalQuantile s u` in terms of
`empiricalCdfOfFintype s`. -/
theorem fintypeEmpiricalQuantile_eq_sInf (s : κ → ℝ) (u : ℝ) :
    fintypeEmpiricalQuantile s u = sInf {t : ℝ | u ≤ empiricalCdfOfFintype s t} := by
  rw [fintypeEmpiricalQuantile_def, Measure.quantile_def, empiricalCdfOfFintype_def]

/-- At any nonpositive level $u \le 0$, `fintypeEmpiricalQuantile s u` takes the default value
$0$. -/
@[simp]
theorem fintypeEmpiricalQuantile_of_nonpos (s : κ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    fintypeEmpiricalQuantile s u = 0 :=
  Measure.quantile_of_nonpos _ hu

/-- Above level $1$, `fintypeEmpiricalQuantile s u` takes the default value $0$. -/
@[simp]
theorem fintypeEmpiricalQuantile_of_one_lt (s : κ → ℝ) {u : ℝ} (hu : 1 < u) :
    fintypeEmpiricalQuantile s u = 0 :=
  Measure.quantile_of_one_lt _ hu

/-- Reindexing a nonempty finite score family along an equivalence $e : \kappa' \simeq \kappa$
leaves its empirical quantile unchanged at every level $u \in \mathbb{R}$. -/
@[simp]
theorem fintypeEmpiricalQuantile_comp_equiv (e : κ' ≃ κ) (s : κ → ℝ) (u : ℝ) :
    fintypeEmpiricalQuantile (s ∘ e) u = fintypeEmpiricalQuantile s u := by
  rw [fintypeEmpiricalQuantile_def, fintypeEmpiricalQuantile_def,
    TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv]

/-- Evaluation of the real-valued empirical probability measure on any measurable set $A \subseteq
\mathbb{R}$ as the normalized indicator sum $|\kappa|^{-1} \sum_{i \in \kappa} \mathbf{1}_A(s_i)$.
-/
theorem empiricalMeasureOfFintype_measureReal_apply (s : κ → ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real A =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, A.indicator (1 : ℝ → ℝ) (s i) := by
  rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply hA,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s i ∈ A <;> simp [hi]
  · intro i _
    by_cases hi : s i ∈ A <;> simp [hi]

/-- Cardinality representation of `empiricalCdfOfFintype s t` as
$|\{i \in \kappa : s_i \le t\}| / |\kappa|$. -/
theorem empiricalCdfOfFintype_eq_ncard_div (s : κ → ℝ) (t : ℝ) :
    empiricalCdfOfFintype s t =
      (({i : κ | s i ≤ t}).ncard : ℝ) / (Fintype.card κ : ℝ) := by
  classical
  rw [empiricalCdfOfFintype_apply, div_eq_inv_mul]
  congr 1
  have hsum : ∑ i : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (s i) =
      ((Finset.univ.filter fun i : κ ↦ s i ≤ t).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : s i ≤ t <;> simp [hi]
  rw [hsum]
  have hset : ({i : κ | s i ≤ t} : Set κ) =
      ((Finset.univ.filter fun i : κ ↦ s i ≤ t : Finset κ) : Set κ) := by
    ext i
    simp
  rw [hset, Set.ncard_coe_finset]

private lemma one_le_empiricalCdfOfFintype_iff (s : κ → ℝ) (t : ℝ) :
    1 ≤ empiricalCdfOfFintype s t ↔ Finset.univ.sup' Finset.univ_nonempty s ≤ t := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
  constructor
  · intro h
    rw [Finset.sup'_le_iff]
    intro i _
    by_contra hi
    have hsum_le : ∑ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (s j) ≤
        (Fintype.card κ : ℝ) - 1 := by
      have hle : ∑ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (s j) ≤
          ∑ j : κ, if j = i then (0 : ℝ) else 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp only [hji, ↓reduceIte]
          by_cases hj : s j ≤ t <;> simp [hj]
      have hcard_sum : (∑ j : κ, if j = i then (0 : ℝ) else (1 : ℝ)) =
          (Fintype.card κ : ℝ) - 1 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        have hfilt : (Finset.univ.filter fun j : κ ↦ ¬ j = i) = Finset.univ.erase i := by
          ext j
          simp [Finset.mem_erase]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
      exact hle.trans_eq hcard_sum
    have hlt : empiricalCdfOfFintype s t < 1 := by
      rw [empiricalCdfOfFintype_apply]
      calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (s j)
          ≤ (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card κ : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
        _ = 1 - (Fintype.card κ : ℝ)⁻¹ := by field_simp
        _ < 1 := sub_lt_self 1 (inv_pos.mpr hcard_pos)
    exact hlt.not_ge h
  · intro h
    rw [empiricalCdfOfFintype_apply]
    have hsum : ∑ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (s j) = (Fintype.card κ : ℝ) := by
      have hall : ∀ j : κ, (Set.Iic t).indicator (1 : ℝ → ℝ) (s j) = 1 := fun j ↦ by
        have hj : s j ≤ t := (Finset.le_sup' s (Finset.mem_univ j)).trans h
        simp [hj]
      simp [hall]
    rw [hsum, inv_mul_cancel₀ hcard_ne]

/-- At level $u = 1$, the empirical quantile equals the sample maximum
$\max_{i \in \kappa} s_i$. -/
@[simp, grind =]
theorem fintypeEmpiricalQuantile_one (s : κ → ℝ) :
    fintypeEmpiricalQuantile s 1 = Finset.univ.sup' Finset.univ_nonempty s := by
  rw [fintypeEmpiricalQuantile_eq_sInf]
  have hset : {t : ℝ | 1 ≤ empiricalCdfOfFintype s t} =
      Set.Ici (Finset.univ.sup' Finset.univ_nonempty s) := by
    ext t
    exact one_le_empiricalCdfOfFintype_iff s t
  rw [hset, csInf_Ici]

/-- Galois characterization of `fintypeEmpiricalQuantile` across all levels $u \in (0, 1]$:
`fintypeEmpiricalQuantile s u ≤ t ↔ u ≤ empiricalCdfOfFintype s t`. -/
theorem fintypeEmpiricalQuantile_le_iff (s : κ → ℝ) {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    fintypeEmpiricalQuantile s u ≤ t ↔ u ≤ empiricalCdfOfFintype s t := by
  rcases hu1.lt_or_eq with hlt | rfl
  · rw [fintypeEmpiricalQuantile_def, empiricalCdfOfFintype_def]
    exact Measure.quantile_le_iff _ hu0 hlt
  · rw [fintypeEmpiricalQuantile_one, one_le_empiricalCdfOfFintype_iff]

/-- Strict Galois characterization of `fintypeEmpiricalQuantile` across all levels $u \in (0, 1]$:
`t < fintypeEmpiricalQuantile s u ↔ empiricalCdfOfFintype s t < u`. -/
theorem lt_fintypeEmpiricalQuantile_iff (s : κ → ℝ) {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    t < fintypeEmpiricalQuantile s u ↔ empiricalCdfOfFintype s t < u := by
  simpa only [not_le] using (fintypeEmpiricalQuantile_le_iff s hu0 hu1 (t := t)).not

/-- Monotonicity of `fintypeEmpiricalQuantile s` in the level $u \in (0, 1]$. -/
theorem monotoneOn_fintypeEmpiricalQuantile (s : κ → ℝ) :
    MonotoneOn (fintypeEmpiricalQuantile s) (Set.Ioc 0 1) := by
  rintro u ⟨hu0, hu1⟩ v ⟨hv0, hv1⟩ huv
  exact (fintypeEmpiricalQuantile_le_iff s hu0 hu1).mpr
    (huv.trans ((fintypeEmpiricalQuantile_le_iff s hv0 hv1).mp le_rfl))

/-- Exact finite-sample empirical CDF lower bound at the empirical quantile: for every level
$u \le 1$, at least fraction $u$ of the scores satisfy
$s_i \le \mathrm{fintypeEmpiricalQuantile}(s, u)$. -/
theorem le_empiricalCdfOfFintype_fintypeEmpiricalQuantile (s : κ → ℝ) {u : ℝ} (hu : u ≤ 1) :
    u ≤ empiricalCdfOfFintype s (fintypeEmpiricalQuantile s u) := by
  rcases le_or_gt u 0 with h0 | h0
  · exact h0.trans (empiricalCdfOfFintype_nonneg s _)
  · exact (fintypeEmpiricalQuantile_le_iff s h0 hu).mp le_rfl

/-- Strict left-tail mass bound at an empirical quantile: for every nonempty finite score family
$s$ and every level $u \in (0, 1]$, the empirical mass strictly below
`fintypeEmpiricalQuantile s u` is strictly less than $u$. -/
theorem empiricalMeasureOfFintype_measureReal_Iio_fintypeEmpiricalQuantile_lt (s : κ → ℝ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real
      (Set.Iio (fintypeEmpiricalQuantile s u)) < u := by
  classical
  set q := fintypeEmpiricalQuantile s u
  by_contra hge
  push Not at hge
  set below := (Finset.univ.image s).filter (· < q)
  by_cases hne : below.Nonempty
  · set y := below.max' hne
    have hy_lt : y < q := (Finset.mem_filter.mp (below.max'_mem hne)).2
    have hcdf_eq : empiricalCdfOfFintype s y =
        (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real (Set.Iio q) := by
      rw [empiricalCdfOfFintype_apply,
        empiricalMeasureOfFintype_measureReal_apply s measurableSet_Iio]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiff : s i ≤ y ↔ s i < q := by
        refine ⟨fun h ↦ h.trans_lt hy_lt, fun h ↦ ?_⟩
        exact Finset.le_max' below (s i) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem s
          (Finset.mem_univ i), h⟩)
      by_cases hi : s i ≤ y
      · simp [hi, hiff.mp hi]
      · simp [hi, mt hiff.mpr hi]
    have hq_le : q ≤ y := (fintypeEmpiricalQuantile_le_iff s hu0 hu1).mpr (hcdf_eq.symm ▸ hge)
    exact hy_lt.not_ge hq_le
  · have hzero : (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real
        (Set.Iio q) = 0 := by
      rw [empiricalMeasureOfFintype_measureReal_apply s measurableSet_Iio]
      have hsum : ∑ i : κ, (Set.Iio q).indicator (1 : ℝ → ℝ) (s i) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hnotlt : ¬ s i < q := fun hi ↦ hne ⟨s i, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem s (Finset.mem_univ i), hi⟩⟩
        simp [hnotlt]
      rw [hsum, mul_zero]
    rw [hzero] at hge
    exact hu0.not_ge hge

/-- For every level $u \in (0, 1]$, `fintypeEmpiricalQuantile s u` is attained by some sample value
$s_i$. -/
theorem fintypeEmpiricalQuantile_mem_range (s : κ → ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    fintypeEmpiricalQuantile s u ∈ Set.range s := by
  by_contra hnot
  set q := fintypeEmpiricalQuantile s u
  have hcdf_eq : empiricalCdfOfFintype s q =
      (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real (Set.Iio q) := by
    rw [empiricalCdfOfFintype_apply,
      empiricalMeasureOfFintype_measureReal_apply s measurableSet_Iio]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : s i ≠ q := fun hi ↦ hnot ⟨i, hi⟩
    by_cases hi : s i < q
    · simp [hi, hi.le]
    · have hnotle : ¬ s i ≤ q := fun hle ↦ hi (hle.lt_of_ne hne)
      simp [hi, hnotle]
  have hlt := empiricalMeasureOfFintype_measureReal_Iio_fintypeEmpiricalQuantile_lt s hu0 hu1
  have hge := le_empiricalCdfOfFintype_fintypeEmpiricalQuantile s hu1
  linarith

/-- Exact non-strict comparison characterization below an empirical quantile: for every nonempty
finite score family $s$, every $r \in \mathbb{R}$, and every $u \in (0, 1]$, we have
$r \le \mathrm{fintypeEmpiricalQuantile}(s, u)$ if and only if the empirical mass strictly below
$r$ is strictly less than $u$. -/
theorem le_fintypeEmpiricalQuantile_iff (s : κ → ℝ) {r u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    r ≤ fintypeEmpiricalQuantile s u ↔
      (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real (Set.Iio r) < u := by
  constructor
  · intro hr
    exact (measureReal_mono (Set.Iio_subset_Iio hr)).trans_lt
      (empiricalMeasureOfFintype_measureReal_Iio_fintypeEmpiricalQuantile_lt s hu0 hu1)
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hsub : Set.Iic (fintypeEmpiricalQuantile s u) ⊆ Set.Iio r := Set.Iic_subset_Iio.mpr hnot
    have hle : u ≤ (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real
        (Set.Iio r) := by
      calc u ≤ empiricalCdfOfFintype s (fintypeEmpiricalQuantile s u) :=
            le_empiricalCdfOfFintype_fintypeEmpiricalQuantile s hu1
        _ = (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real
              (Set.Iic (fintypeEmpiricalQuantile s u)) := by
            rw [empiricalCdfOfFintype_def, cdf_eq_real]
        _ ≤ (TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).real (Set.Iio r) :=
            measureReal_mono hsub
    exact hlt.not_ge hle

/-- Distinct-scores upper bound on the empirical CDF at the empirical quantile: if $s : \kappa \to
\mathbb{R}$ is injective and $u \in (0, 1]$, then
$\hat{F}_s(\mathrm{fintypeEmpiricalQuantile}(s, u)) < u + |\kappa|^{-1}$. -/
theorem empiricalCdfOfFintype_fintypeEmpiricalQuantile_lt {s : κ → ℝ} (hs : Function.Injective s)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    empiricalCdfOfFintype s (fintypeEmpiricalQuantile s u) < u + (Fintype.card κ : ℝ)⁻¹ := by
  classical
  set q := fintypeEmpiricalQuantile s u
  set ν : Measure ℝ := ↑(TauCeti.Probability.empiricalMeasureOfFintype s)
  have hsplit : Set.Iic q = Set.Iio q ∪ {q} := Set.Iio_union_right.symm
  have hdisj : Disjoint (Set.Iio q) {q} := by
    simp
  have hcdf : empiricalCdfOfFintype s q = ν.real (Set.Iio q) + ν.real {q} := by
    rw [empiricalCdfOfFintype_def, cdf_eq_real, hsplit,
      measureReal_union hdisj (MeasurableSet.singleton q)]
  have hIio : ν.real (Set.Iio q) < u :=
    empiricalMeasureOfFintype_measureReal_Iio_fintypeEmpiricalQuantile_lt s hu0 hu1
  have hsing : ν.real {q} ≤ (Fintype.card κ : ℝ)⁻¹ := by
    rw [empiricalMeasureOfFintype_measureReal_apply s (MeasurableSet.singleton q)]
    have hsum_le : ∑ i : κ, ({q} : Set ℝ).indicator (1 : ℝ → ℝ) (s i) ≤ 1 := by
      by_cases hmem : ∃ i₀ : κ, s i₀ = q
      · obtain ⟨i₀, hi₀⟩ := hmem
        have hsum_eq : ∑ i : κ, ({q} : Set ℝ).indicator (1 : ℝ → ℝ) (s i) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro j _ hji
            have hne : s j ≠ q := fun h ↦ hji (hs (h.trans hi₀.symm))
            simp [hne]
          · simp
        exact hsum_eq.le
      · push Not at hmem
        have hsum_eq : ∑ i : κ, ({q} : Set ℝ).indicator (1 : ℝ → ℝ) (s i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [hmem i]
        linarith
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
      (mul_one _)
  linarith

/-- Exact empirical CDF value at the empirical quantile for distinct scores: if $s : \kappa \to
\mathbb{R}$ is injective and $u \in (0, 1]$, then
$\hat{F}_s(\mathrm{fintypeEmpiricalQuantile}(s, u)) = \lceil |\kappa| u \rceil / |\kappa|$. -/
theorem empiricalCdfOfFintype_fintypeEmpiricalQuantile_eq_of_injective {s : κ → ℝ}
    (hs : Function.Injective s) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    empiricalCdfOfFintype s (fintypeEmpiricalQuantile s u) =
      (⌈(Fintype.card κ : ℝ) * u⌉₊ : ℝ) / (Fintype.card κ : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
  set m : ℕ := ({i : κ | s i ≤ fintypeEmpiricalQuantile s u}).ncard
  have hcdf_eq : empiricalCdfOfFintype s (fintypeEmpiricalQuantile s u) =
      (m : ℝ) / (Fintype.card κ : ℝ) :=
    empiricalCdfOfFintype_eq_ncard_div s (fintypeEmpiricalQuantile s u)
  rw [hcdf_eq]
  congr 1
  have hlo : (Fintype.card κ : ℝ) * u ≤ (m : ℝ) := by
    have h := le_empiricalCdfOfFintype_fintypeEmpiricalQuantile s hu1
    rw [hcdf_eq, le_div_iff₀ hcard_pos] at h
    linarith
  have hhi : (m : ℝ) < (Fintype.card κ : ℝ) * u + 1 := by
    have h := empiricalCdfOfFintype_fintypeEmpiricalQuantile_lt hs hu0 hu1
    rw [hcdf_eq, div_lt_iff₀ hcard_pos] at h
    have hmul : (u + (Fintype.card κ : ℝ)⁻¹) * (Fintype.card κ : ℝ) =
        (Fintype.card κ : ℝ) * u + 1 := by
      field_simp
    linarith
  have hm_ge : ⌈(Fintype.card κ : ℝ) * u⌉₊ ≤ m := Nat.ceil_le.mpr hlo
  have hm_lt : m < ⌈(Fintype.card κ : ℝ) * u⌉₊ + 1 := by
    have hceil : (Fintype.card κ : ℝ) * u ≤ (⌈(Fintype.card κ : ℝ) * u⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hlt' : (m : ℝ) < ((⌈(Fintype.card κ : ℝ) * u⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hlt'
  have hm_eq : m = ⌈(Fintype.card κ : ℝ) * u⌉₊ := by omega
  exact_mod_cast hm_eq

/-- For every fixed level $u \in \mathbb{R}$, the empirical quantile map
$s \mapsto \mathrm{fintypeEmpiricalQuantile}(s, u)$ is Borel measurable on $\mathbb{R}^\kappa$. -/
@[fun_prop]
theorem measurable_fintypeEmpiricalQuantile (u : ℝ) :
    Measurable (fun s : κ → ℝ ↦ fintypeEmpiricalQuantile s u) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · simp_rw [fintypeEmpiricalQuantile_of_nonpos _ hu0]
    exact measurable_const
  · rcases le_or_gt u 1 with hu1 | hu1
    · refine measurable_of_Iic fun t ↦ ?_
      have hpre : (fun s : κ → ℝ ↦ fintypeEmpiricalQuantile s u) ⁻¹' Set.Iic t =
          {s : κ → ℝ | u ≤ empiricalCdfOfFintype s t} := by
        ext s
        exact fintypeEmpiricalQuantile_le_iff s hu0 hu1
      rw [hpre]
      exact measurableSet_le measurable_const (measurable_empiricalCdfOfFintype_apply t)
    · simp_rw [fintypeEmpiricalQuantile_of_one_lt _ hu1]
      exact measurable_const

end EmpiricalQuantile

/-! ### 2. Exchangeable Rank and Quantile Coverage -/

section ExchangeableCoverage

variable {Ω α β κ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- On a countable index type $\kappa$ (in particular any finite index type), an a.e.-measurable
family $X : \kappa \to \Omega \to \alpha$ under a finite measure $\mu$ is an
`ExchangeableFamily` if and only if its joint law on $\kappa \to \alpha$ is invariant under every
permutation $\sigma \in \mathrm{Perm}(\kappa)$. -/
theorem exchangeableFamily_iff_forall_perm_map_eq [Countable κ] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : κ → Ω → α} (hX : ∀ i, AEMeasurable (X i) μ) :
    TauCeti.Probability.ExchangeableFamily μ X ↔
      ∀ σ : Equiv.Perm κ, μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω) := by
  constructor
  · intro hexch σ
    exact hexch.map_eq_of_injective hX σ.injective Function.injective_id
  · intro hperm
    refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair l k hl hk
    have hproj : Measurable (fun y : κ → α ↦ fun j : Fin m ↦ y (l j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (l j)
    have hcomp_k : (fun ω j ↦ X (k j) ω) =
        (fun y : κ → α ↦ fun j : Fin m ↦ y (l j)) ∘ (fun ω i ↦ X (σ i) ω) := by
      ext ω j
      simp [hσ j]
    have hcomp_l : (fun ω j ↦ X (l j) ω) =
        (fun y : κ → α ↦ fun j : Fin m ↦ y (l j)) ∘ (fun ω i ↦ X i ω) := rfl
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def, hcomp_k, hcomp_l,
      ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
        (AEMeasurable.of_eval fun i ↦ hX (σ i)),
      ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (AEMeasurable.of_eval hX),
      hperm σ]

/-- Pushing a finite exchangeable family $Z : \kappa \to \Omega \to \alpha$ through a measurable
permutation-equivariant map $\Phi : (\kappa \to \alpha) \to (\kappa \to \beta)$ preserves
`ExchangeableFamily`. -/
theorem exchangeableFamily_of_equivariant [Countable κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : κ → Ω → α} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    {Φ : (κ → α) → (κ → β)} (hΦ : Measurable Φ)
    (hequiv : ∀ (σ : Equiv.Perm κ) (z : κ → α), Φ (z ∘ σ) = Φ z ∘ σ) :
    TauCeti.Probability.ExchangeableFamily μ (fun i ω ↦ Φ (fun k ↦ Z k ω) i) := by
  have hZ_joint : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.mpr hZ
  have hΦ_coord : ∀ i, Measurable (fun ω ↦ Φ (fun k ↦ Z k ω) i) := fun i ↦
    (measurable_pi_apply i).comp (hΦ.comp hZ_joint)
  rw [exchangeableFamily_iff_forall_perm_map_eq fun i ↦ (hΦ_coord i).aemeasurable]
  intro σ
  have hperm := (exchangeableFamily_iff_forall_perm_map_eq fun i ↦ (hZ i).aemeasurable).mp hexch σ
  have hcomp : (fun ω i ↦ Φ (fun k ↦ Z k ω) (σ i)) = Φ ∘ (fun ω i ↦ Z (σ i) ω) := by
    ext ω i
    exact (congrFun (hequiv σ (fun k ↦ Z k ω)) i).symm
  rw [hcomp, ← Measure.map_map hΦ (measurable_pi_iff.mpr fun i ↦ hZ (σ i)), hperm,
    Measure.map_map hΦ hZ_joint]
  rfl

/-- Applying a measurable map $f : \alpha \to \beta$ coordinatewise preserves
`ExchangeableFamily` on any countable index type. -/
theorem exchangeableFamily_of_comp [Countable κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : κ → Ω → α} (hZ : ∀ i, Measurable (Z i))
    (hexch : TauCeti.Probability.ExchangeableFamily μ Z)
    {f : α → β} (hf : Measurable f) :
    TauCeti.Probability.ExchangeableFamily μ (fun i ω ↦ f (Z i ω)) :=
  exchangeableFamily_of_equivariant hZ hexch
    (measurable_pi_iff.mpr fun i ↦ hf.comp (measurable_pi_apply i))
    (fun _ _ ↦ rfl)

variable [Fintype κ] [Nonempty κ] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exact expectation identity for exchangeable empirical-quantile coverage: for any measurable
exchangeable real family $(R_i)_{i \in \kappa}$, any level $u \in \mathbb{R}$, and any coordinate
$j \in \kappa$,
$$\mu(\{R_j \le \hat{q}_u(R)\}) = \mathbb{E}[\hat{F}_R(\hat{q}_u(R))].$$ -/
theorem measureReal_le_fintypeEmpiricalQuantile_eq_integral {R : κ → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    (u : ℝ) (j : κ) :
    μ.real {ω | R j ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) u} =
      ∫ ω, empiricalCdfOfFintype (fun i ↦ R i ω)
        (fintypeEmpiricalQuantile (fun i ↦ R i ω) u) ∂μ := by
  classical
  have hR_joint : Measurable (fun ω i ↦ R i ω) := measurable_pi_iff.mpr hR
  have hq : Measurable (fun ω ↦ fintypeEmpiricalQuantile (fun i ↦ R i ω) u) :=
    (measurable_fintypeEmpiricalQuantile u).comp hR_joint
  have hE_meas : ∀ i : κ, MeasurableSet {ω | R i ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u} :=
    fun i ↦ measurableSet_le (hR i) hq
  have hE_eq : ∀ i : κ,
      μ.real {ω | R i ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u} =
        μ.real {ω | R j ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u} := by
    intro i
    set σ : Equiv.Perm κ := Equiv.swap i j
    set S : Set (κ → ℝ) := {s : κ → ℝ | s i ≤ fintypeEmpiricalQuantile s u}
    have hS : MeasurableSet S :=
      measurableSet_le (measurable_pi_apply i) (measurable_fintypeEmpiricalQuantile u)
    have hpre1 : (fun ω k ↦ R k ω) ⁻¹' S =
        {ω | R i ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u} := rfl
    have hpre2 : (fun ω k ↦ R (σ k) ω) ⁻¹' S =
        {ω | R j ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u} := by
      ext ω
      simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, σ, Equiv.swap_apply_left]
      have hcomp : (fun k ↦ R (Equiv.swap i j k) ω) = (fun k ↦ R k ω) ∘ Equiv.swap i j := rfl
      rw [hcomp, fintypeEmpiricalQuantile_comp_equiv]
    have hperm := (exchangeableFamily_iff_forall_perm_map_eq fun k ↦ (hR k).aemeasurable).mp
      hexch σ
    rw [← hpre1, ← map_measureReal_apply hR_joint hS, ← hperm,
      map_measureReal_apply (measurable_pi_iff.mpr fun k ↦ hR (σ k)) hS, hpre2]
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : μ.real {ω | R j ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) u} =
      (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ, μ.real {ω | R i ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u} := by
    simp_rw [hE_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (inv_mul_cancel_left₀ hcard_ne _).symm
  rw [havg]
  have hint : ∀ i : κ,
      Integrable
        ({ω | R i ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u}.indicator (1 : Ω → ℝ)) μ :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hE_meas i)
  have hsum_int :
      ∑ i : κ, μ.real {ω | R i ω ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω) u} =
        ∫ ω, ∑ i : κ,
          ({ω' | R i ω' ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω') u}.indicator
            (1 : Ω → ℝ) ω) ∂μ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_indicator_one (hE_meas i)]
  rw [hsum_int, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [empiricalCdfOfFintype_apply]
  congr 1

/-- Exact finite-sample exchangeable coverage lower bound: for any measurable exchangeable real
family $(R_i)_{i \in \kappa}$, any $\alpha \in [0, 1]$, and any coordinate $j \in \kappa$,
$$1 - \alpha \le \mu(\{R_j \le \hat{q}_{1 - \alpha}(R)\}).$$ -/
theorem measureReal_le_fintypeEmpiricalQuantile_ge {R : κ → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (j : κ) :
    1 - α ≤ μ.real {ω | R j ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)} := by
  rw [measureReal_le_fintypeEmpiricalQuantile_eq_integral hR hexch (1 - α) j]
  have hR_joint : Measurable (fun ω i ↦ R i ω) := measurable_pi_iff.mpr hR
  have hq : Measurable (fun ω ↦ fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)) :=
    (measurable_fintypeEmpiricalQuantile (1 - α)).comp hR_joint
  have hint_rhs : Integrable (fun ω ↦ empiricalCdfOfFintype (fun i ↦ R i ω)
      (fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α))) μ := by
    have hmeas : Measurable (fun ω ↦ empiricalCdfOfFintype (fun i ↦ R i ω)
        (fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α))) := by
      have hrew : (fun ω ↦ empiricalCdfOfFintype (fun i ↦ R i ω)
          (fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α))) =
          fun ω ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
            ∑ i : κ, ({ω' | R i ω' ≤ fintypeEmpiricalQuantile (fun k ↦ R k ω') (1 - α)}.indicator
              (1 : Ω → ℝ) ω) := by
        ext ω
        rw [empiricalCdfOfFintype_apply]
        congr 1
      rw [hrew]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.indicator (measurableSet_le (hR i) hq))
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (empiricalCdfOfFintype_nonneg _ _)]
    exact empiricalCdfOfFintype_le_one _ _
  calc 1 - α = ∫ _ : Ω, (1 - α) ∂μ := by simp
    _ ≤ ∫ ω, empiricalCdfOfFintype (fun i ↦ R i ω)
          (fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)) ∂μ :=
        integral_mono (integrable_const _) hint_rhs fun ω ↦
          le_empiricalCdfOfFintype_fintypeEmpiricalQuantile (fun i ↦ R i ω) (by linarith [hα.1])

/-- Exact finite-sample tie-free exchangeable coverage formula: if $(R_i)_{i \in \kappa}$ is
measurable, exchangeable, and has zero pairwise tie probability, then for every $\alpha \in [0, 1)$
and every $j \in \kappa$,
$$\mu(\{R_j \le \hat{q}_{1 - \alpha}(R)\}) = \frac{\lceil |\kappa|(1 - \alpha) \rceil}{|\kappa|}.$$
-/
theorem measureReal_le_fintypeEmpiricalQuantile_eq_of_ae_ne {R : κ → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    (hties : ∀ i j : κ, i ≠ j → μ {ω | R i ω = R j ω} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (j : κ) :
    μ.real {ω | R j ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)} =
      (⌈(Fintype.card κ : ℝ) * (1 - α)⌉₊ : ℝ) / (Fintype.card κ : ℝ) := by
  rw [measureReal_le_fintypeEmpiricalQuantile_eq_integral hR hexch (1 - α) j]
  have hae_inj : ∀ᵐ ω ∂μ, Function.Injective (fun i ↦ R i ω) := by
    have hae_pair : ∀ i : κ, ∀ j : κ, ∀ᵐ ω ∂μ, i ≠ j → R i ω ≠ R j ω := by
      intro i k
      by_cases hik : i = k
      · exact ae_of_all _ fun _ h ↦ absurd hik h
      · have h0 : μ {ω | R i ω = R k ω} = 0 := hties i k hik
        filter_upwards [compl_mem_ae_iff.mpr h0] with ω hω _
        exact hω
    have hae_all : ∀ᵐ ω ∂μ, ∀ i k : κ, i ≠ k → R i ω ≠ R k ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ hae_pair i k
    filter_upwards [hae_all] with ω hω i k hik
    by_contra hne
    exact hω i k hne hik
  have hcongr : (fun ω ↦ empiricalCdfOfFintype (fun i ↦ R i ω)
      (fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α))) =ᵐ[μ]
      fun _ ↦ (⌈(Fintype.card κ : ℝ) * (1 - α)⌉₊ : ℝ) / (Fintype.card κ : ℝ) := by
    filter_upwards [hae_inj] with ω hω
    exact empiricalCdfOfFintype_fintypeEmpiricalQuantile_eq_of_injective hω
      (by linarith [hα.2]) (by linarith [hα.1])
  rw [integral_congr_ae hcongr]
  simp

/-- Strict tie-free exchangeable coverage upper bound: under exchangeability and zero pairwise tie
probability, for every $\alpha \in [0, 1)$ and every $j \in \kappa$,
$$\mu(\{R_j \le \hat{q}_{1 - \alpha}(R)\}) < 1 - \alpha + |\kappa|^{-1}.$$ -/
theorem measureReal_le_fintypeEmpiricalQuantile_lt_of_ae_ne {R : κ → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    (hties : ∀ i j : κ, i ≠ j → μ {ω | R i ω = R j ω} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (j : κ) :
    μ.real {ω | R j ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)} <
      1 - α + (Fintype.card κ : ℝ)⁻¹ := by
  rw [measureReal_le_fintypeEmpiricalQuantile_eq_of_ae_ne hR hexch hties hα j]
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
  have hceil : (⌈(Fintype.card κ : ℝ) * (1 - α)⌉₊ : ℝ) <
      (Fintype.card κ : ℝ) * (1 - α) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hcard_pos.le (by linarith [hα.2]))
  rw [div_lt_iff₀ hcard_pos]
  have hmul : (1 - α + (Fintype.card κ : ℝ)⁻¹) * (Fintype.card κ : ℝ) =
      (Fintype.card κ : ℝ) * (1 - α) + 1 := by
    field_simp
  linarith

/-- Non-strict tie-free exchangeable coverage upper bound: under exchangeability and zero pairwise
tie probability, for every $\alpha \in [0, 1)$ and every $j \in \kappa$,
$$\mu(\{R_j \le \hat{q}_{1 - \alpha}(R)\}) \le 1 - \alpha + |\kappa|^{-1}.$$ -/
theorem measureReal_le_fintypeEmpiricalQuantile_le_of_ae_ne {R : κ → Ω → ℝ}
    (hR : ∀ i, Measurable (R i)) (hexch : TauCeti.Probability.ExchangeableFamily μ R)
    (hties : ∀ i j : κ, i ≠ j → μ {ω | R i ω = R j ω} = 0)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (j : κ) :
    μ.real {ω | R j ω ≤ fintypeEmpiricalQuantile (fun i ↦ R i ω) (1 - α)} ≤
      1 - α + (Fintype.card κ : ℝ)⁻¹ :=
  (measureReal_le_fintypeEmpiricalQuantile_lt_of_ae_ne hR hexch hties hα j).le

end ExchangeableCoverage

/-! ### 3. Perturbed Empirical Quantile Consistency in Probability -/

section QuantileConsistency

private theorem cdf_quantile_eq_of_continuousAt_aux (Q : Measure ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hcont : ContinuousAt (cdf Q) (Q.quantile p)) :
    cdf Q (Q.quantile p) = p := by
  apply le_antisymm _ (Q.le_cdf_quantile hp.2)
  set q := Q.quantile p
  have hseq : Tendsto (fun n : ℕ ↦ q - ((n : ℝ) + 1)⁻¹) atTop (𝓝 q) := by
    simpa [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcdf_lim : Tendsto (fun n : ℕ ↦ cdf Q (q - ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (cdf Q q)) :=
    hcont.tendsto.comp hseq
  refine le_of_tendsto hcdf_lim (Eventually.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  exact ((Q.lt_quantile_iff hp.1 hp.2).mp (sub_lt_self q hpos)).le

/-- If $p \in (0, 1)$ and $q \in \mathbb{R}$ satisfies `cdf Q (q - δ) < p` and
`p < cdf Q (q + δ)` for every $\delta > 0$, then `Q.quantile p = q`. -/
theorem quantile_eq_of_cdf_sub_lt_and_lt_cdf_add (Q : Measure ℝ) {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ δ > 0, cdf Q (q - δ) < p ∧ p < cdf Q (q + δ)) :
    Q.quantile p = q := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hδ : 0 < (Q.quantile p - q) / 2 := by linarith
    have hle := (Q.quantile_le_iff hp.1 hp.2).mpr (h _ hδ).2.le
    linarith
  · by_contra hlt
    push Not at hlt
    have hδ : 0 < (q - Q.quantile p) / 2 := by linarith
    have hgt := (Q.lt_quantile_iff hp.1 hp.2).mpr (h _ hδ).1
    linarith

/-- Characterization of a unique continuity-point quantile: for any measure $Q$ on $\mathbb{R}$,
level $p \in (0, 1)$, and $q \in \mathbb{R}$, $q = Q.\mathrm{quantile}(p)$ is a continuity point
of `cdf Q` and the unique solution of `cdf Q t = p` if and only if `cdf Q` is continuous at $q$
and strictly crosses $p$ across every $\delta$-neighborhood of $q$, in which case `cdf Q q = p`. -/
theorem unique_continuity_quantile_iff (Q : Measure ℝ) {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (q = Q.quantile p ∧ ContinuousAt (cdf Q) q ∧ ∀ t, cdf Q t = p → t = q) ↔
      (ContinuousAt (cdf Q) q ∧ ∀ δ > 0, cdf Q (q - δ) < p ∧ p < cdf Q (q + δ)) := by
  constructor
  · rintro ⟨rfl, hcont, huniq⟩
    have hcdf_eq : cdf Q (Q.quantile p) = p := cdf_quantile_eq_of_continuousAt_aux Q hp hcont
    refine ⟨hcont, fun δ hδ ↦ ⟨?_, ?_⟩⟩
    · exact (Q.lt_quantile_iff hp.1 hp.2).mp (sub_lt_self _ hδ)
    · have hle : p ≤ cdf Q (Q.quantile p + δ) :=
        hcdf_eq.symm.trans_le ((cdf Q).mono (le_add_of_nonneg_right hδ.le))
      refine hle.lt_of_ne fun heq ↦ ?_
      have hadd_eq := huniq (Q.quantile p + δ) heq.symm
      linarith
  · rintro ⟨hcont, hcross⟩
    have hq_eq : Q.quantile p = q := quantile_eq_of_cdf_sub_lt_and_lt_cdf_add Q hp hcross
    refine ⟨hq_eq.symm, hcont, fun t ht ↦ ?_⟩
    rcases lt_trichotomy t q with hlt | rfl | hgt
    · have h1 := (hcross (q - t) (sub_pos.mpr hlt)).1
      rw [sub_sub_cancel, ht] at h1
      exact False.elim (lt_irrefl p h1)
    · rfl
    · have h2 := (hcross (t - q) (sub_pos.mpr hgt)).2
      rw [add_sub_cancel, ht] at h2
      exact False.elim (lt_irrefl p h2)

/-- Strict neighborhood crossing around a unique continuity-point quantile of `Q`. -/
theorem cdf_sub_lt_and_lt_cdf_add_of_unique_quantile (Q : Measure ℝ) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hcont : ContinuousAt (cdf Q) (Q.quantile p))
    (huniq : ∀ t, cdf Q t = p → t = Q.quantile p) :
    ∀ δ > 0, cdf Q (Q.quantile p - δ) < p ∧ p < cdf Q (Q.quantile p + δ) :=
  ((unique_continuity_quantile_iff Q hp).mp ⟨rfl, hcont, huniq⟩).2

private lemma exists_mem_Ioo_continuousAt_of_monotone {G : ℝ → ℝ} (hG : Monotone G)
    {a b : ℝ} (hab : a < b) : ∃ v ∈ Set.Ioo a b, ContinuousAt G v := by
  by_contra! h
  have hsub : Set.Ioo a b ⊆ {v : ℝ | ¬ ContinuousAt G v} := fun v hv ↦ h v hv
  have hzero : volume (Set.Ioo a b) = 0 :=
    (hG.countable_not_continuousAt.mono hsub).measure_zero volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- Deterministic bracketing for generalized inverses of monotone functions: if $F : \mathbb{R}
\to \mathbb{R}$ is monotone, $F(a) < u$, and $u \le F(b)$, then
$a \le \inf \{t \in \mathbb{R} : u \le F(t)\} \le b$. -/
theorem sInf_mem_Icc_of_monotone {F : ℝ → ℝ} (hF : Monotone F) {a b u : ℝ}
    (ha : F a < u) (hb : u ≤ F b) :
    sInf {t : ℝ | u ≤ F t} ∈ Set.Icc a b := by
  have hlb : ∀ t ∈ {t : ℝ | u ≤ F t}, a ≤ t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    exact (ha.trans_le ht).not_ge (hF hlt.le)
  exact ⟨le_csInf ⟨b, hb⟩ hlb, csInf_le ⟨a, hlb⟩ hb⟩

/-- General quantile consistency in probability for monotone random cumulative distribution
functions: if $G : \mathbb{R} \to \mathbb{R}$ is monotone with $G(q - \delta) < p < G(q + \delta)$
for all $\delta > 0$, $\hat{F}_n(\omega, \cdot)$ is monotone for every $(n, \omega)$ and converges
in $\mu_n$-probability to $G(v)$ at every continuity point $v$ of $G$, and $p_n \to p$, then
$\inf \{t \in \mathbb{R} : p_n \le \hat{F}_n(\omega, t)\}$ converges in $\mu_n$-probability to $q$.
-/
theorem tendsto_sInf_le_in_measure_of_monotone {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {F_hat : ∀ n, Ω n → ℝ → ℝ} (hF_mono : ∀ n ω, Monotone (F_hat n ω))
    {G : ℝ → ℝ} (hG_mono : Monotone G) {p q : ℝ}
    (hq : ∀ δ > 0, G (q - δ) < p ∧ p < G (q + δ))
    {p_seq : ℕ → ℝ} (hp_seq : Tendsto p_seq atTop (𝓝 p))
    (hconv : ∀ v, ContinuousAt G v → ∀ η > 0,
      Tendsto (fun n ↦ (μ n).real {ω | η ≤ |F_hat n ω v - G v|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |sInf {t : ℝ | p_seq n ≤ F_hat n ω t} - q|})
      atTop (𝓝 0) := by
  obtain ⟨a, ha_mem, ha_cont⟩ :=
    exists_mem_Ioo_continuousAt_of_monotone hG_mono (sub_lt_self q hε)
  obtain ⟨b, hb_mem, hb_cont⟩ :=
    exists_mem_Ioo_continuousAt_of_monotone hG_mono (lt_add_of_pos_right q hε)
  have hGa_lt : G a < p := by
    simpa [sub_sub_cancel] using (hq (q - a) (sub_pos.mpr ha_mem.2)).1
  have hGb_gt : p < G b := by
    simpa [add_sub_cancel] using (hq (b - q) (sub_pos.mpr hb_mem.1)).2
  set η : ℝ := min ((p - G a) / 3) ((G b - p) / 3)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hev_p : ∀ᶠ n in atTop, |p_seq n - p| < η := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hp_seq η hη
  have hbound : ∀ᶠ n in atTop,
      (μ n).real {ω | ε ≤ |sInf {t : ℝ | p_seq n ≤ F_hat n ω t} - q|} ≤
        (μ n).real {ω | η ≤ |F_hat n ω a - G a|} +
          (μ n).real {ω | η ≤ |F_hat n ω b - G b|} := by
    filter_upwards [hev_p] with n hn
    have hsub : {ω | ε ≤ |sInf {t : ℝ | p_seq n ≤ F_hat n ω t} - q|} ⊆
        {ω | η ≤ |F_hat n ω a - G a|} ∪ {ω | η ≤ |F_hat n ω b - G b|} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hp_abs := abs_lt.mp hn
      have ha_abs := abs_lt.mp hnot.1
      have hb_abs := abs_lt.mp hnot.2
      have hηa : η ≤ (p - G a) / 3 := min_le_left _ _
      have hηb : η ≤ (G b - p) / 3 := min_le_right _ _
      have hFa : F_hat n ω a < p_seq n := by linarith
      have hFb : p_seq n ≤ F_hat n ω b := by linarith
      have hmem := sInf_mem_Icc_of_monotone (hF_mono n ω) hFa hFb
      have habs_lt : |sInf {t : ℝ | p_seq n ≤ F_hat n ω t} - q| < ε :=
        abs_sub_lt_iff.mpr ⟨by linarith [hb_mem.2, hmem.2], by linarith [ha_mem.1, hmem.1]⟩
      exact habs_lt.not_ge hω
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hsum_lim : Tendsto
      (fun n ↦ (μ n).real {ω | η ≤ |F_hat n ω a - G a|} +
        (μ n).real {ω | η ≤ |F_hat n ω b - G b|})
      atTop (𝓝 0) := by
    simpa using (hconv a ha_cont η hη).add (hconv b hb_cont η hη)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound

/-- Empirical quantile consistency in probability for perturbed score arrays: if the empirical
cumulative distribution functions of $S_n : \kappa_n \to \Omega_n \to \mathbb{R}$ converge in
$\mu_n$-probability to a monotone function $G$ at every continuity point of $G$,
$G(q - \delta) < p < G(q + \delta)$ for all $\delta > 0$, and $p_n \to p$, then
`fintypeEmpiricalQuantile (fun i ↦ S n i ω) (p_seq n)` converges in $\mu_n$-probability to $q$. -/
theorem tendsto_fintypeEmpiricalQuantile_in_measure {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    (S : ∀ n, κ n → Ω n → ℝ)
    {G : ℝ → ℝ} (hG_mono : Monotone G) {p q : ℝ}
    (hq : ∀ δ > 0, G (q - δ) < p ∧ p < G (q + δ))
    {p_seq : ℕ → ℝ} (hp_seq : Tendsto p_seq atTop (𝓝 p))
    (hconv : ∀ v, ContinuousAt G v → ∀ η > 0,
      Tendsto (fun n ↦ (μ n).real
        {ω | η ≤ |empiricalCdfOfFintype (fun i ↦ S n i ω) v - G v|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real
      {ω | ε ≤ |fintypeEmpiricalQuantile (fun i ↦ S n i ω) (p_seq n) - q|}) atTop (𝓝 0) := by
  simp_rw [fintypeEmpiricalQuantile_eq_sInf]
  exact tendsto_sInf_le_in_measure_of_monotone μ
    (fun n ω ↦ monotone_empiricalCdfOfFintype (fun i ↦ S n i ω)) hG_mono hq hp_seq hconv hε

/-- Empirical quantile consistency in probability toward a unique continuity-point quantile
`Q.quantile p` ($p \in (0, 1)$) along any level sequence $p_n \to p$. -/
theorem tendsto_fintypeEmpiricalQuantile_in_measure_of_unique_quantile
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    (S : ∀ n, κ n → Ω n → ℝ) (Q : Measure ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (cdf Q) (Q.quantile p))
    (huniq : ∀ t, cdf Q t = p → t = Q.quantile p)
    {p_seq : ℕ → ℝ} (hp_seq : Tendsto p_seq atTop (𝓝 p))
    (hconv : ∀ v, ContinuousAt (cdf Q) v → ∀ η > 0,
      Tendsto (fun n ↦ (μ n).real
        {ω | η ≤ |empiricalCdfOfFintype (fun i ↦ S n i ω) v - cdf Q v|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real
      {ω | ε ≤ |fintypeEmpiricalQuantile (fun i ↦ S n i ω) (p_seq n) - Q.quantile p|})
      atTop (𝓝 0) :=
  tendsto_fintypeEmpiricalQuantile_in_measure μ S (cdf Q).mono
    (cdf_sub_lt_and_lt_cdf_add_of_unique_quantile Q hp hcont huniq) hp_seq hconv hε

/-- Empirical quantile consistency in probability at a fixed target level $p \in (0, 1)$ toward a
unique continuity-point quantile `Q.quantile p`. -/
theorem tendsto_fintypeEmpiricalQuantile_const_in_measure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    (S : ∀ n, κ n → Ω n → ℝ) (Q : Measure ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (cdf Q) (Q.quantile p))
    (huniq : ∀ t, cdf Q t = p → t = Q.quantile p)
    (hconv : ∀ v, ContinuousAt (cdf Q) v → ∀ η > 0,
      Tendsto (fun n ↦ (μ n).real
        {ω | η ≤ |empiricalCdfOfFintype (fun i ↦ S n i ω) v - cdf Q v|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real
      {ω | ε ≤ |fintypeEmpiricalQuantile (fun i ↦ S n i ω) p - Q.quantile p|}) atTop (𝓝 0) :=
  tendsto_fintypeEmpiricalQuantile_in_measure_of_unique_quantile μ S Q hp hcont huniq
    tendsto_const_nhds hconv hε

/-- Conformal-inflated empirical quantile consistency in probability: when $|\kappa_n| \to \infty$,
the empirical quantile at the inflated split-conformal level
$\frac{|\kappa_n| + 1}{|\kappa_n|} p$ converges in $\mu_n$-probability to a unique continuity-point
quantile `Q.quantile p` ($p \in (0, 1)$). -/
theorem tendsto_fintypeEmpiricalQuantile_inflated_in_measure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    (hm : Tendsto (fun n ↦ Fintype.card (κ n)) atTop atTop)
    (S : ∀ n, κ n → Ω n → ℝ) (Q : Measure ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (cdf Q) (Q.quantile p))
    (huniq : ∀ t, cdf Q t = p → t = Q.quantile p)
    (hconv : ∀ v, ContinuousAt (cdf Q) v → ∀ η > 0,
      Tendsto (fun n ↦ (μ n).real
        {ω | η ≤ |empiricalCdfOfFintype (fun i ↦ S n i ω) v - cdf Q v|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (μ n).real
      {ω | ε ≤ |fintypeEmpiricalQuantile (fun i ↦ S n i ω)
        (((Fintype.card (κ n) : ℝ) + 1) / (Fintype.card (κ n) : ℝ) * p) - Q.quantile p|})
      atTop (𝓝 0) := by
  have hp_seq : Tendsto
      (fun n ↦ ((Fintype.card (κ n) : ℝ) + 1) / (Fintype.card (κ n) : ℝ) * p) atTop (𝓝 p) := by
    have hrew : (fun n ↦ ((Fintype.card (κ n) : ℝ) + 1) / (Fintype.card (κ n) : ℝ) * p) =
        fun n ↦ (1 + (Fintype.card (κ n) : ℝ)⁻¹) * p := by
      ext n
      have hne : (Fintype.card (κ n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
    rw [hrew]
    have hinv : Tendsto (fun n ↦ (Fintype.card (κ n) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hm)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul (tendsto_const_nhds (x := p))
  exact tendsto_fintypeEmpiricalQuantile_in_measure_of_unique_quantile μ S Q hp hcont huniq
    hp_seq hconv hε

end QuantileConsistency

end ProbabilityTheory
