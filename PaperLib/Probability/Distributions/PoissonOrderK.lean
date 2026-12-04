module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Indicator
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# Adelson Compound Poisson Laws and the Poisson Distribution of Order $k$

Develops finitely supported discrete compound Poisson distributions on $\mathbb{N}$ in the sense
of Adelson (1966), specializes them to uniform rates on $\{1, \dots, k\}$ to define the Poisson
distribution of order $k$ (`ProbabilityTheory.poissonOrderKMeasure`), constructs the
Kwon–Philippou polynomials (`ProbabilityTheory.poissonOrderKPoly`), proves global
probability-generating function formulas on all of $\mathbb{R}$, derives the closed-form PMF via
the multinomial coefficient identity, and establishes exact degree and support bounds for the
Kwon–Philippou polynomials.

## Main declarations

- **Adelson compound Poisson laws**: `ProbabilityTheory.adelsonIntensity`,
  `ProbabilityTheory.adelsonCompoundPoissonMeasure`,
  `ProbabilityTheory.pgf_adelsonCompoundPoissonMeasure`.
- **Poisson distribution of order $k$**: `ProbabilityTheory.poissonOrderKWeights`,
  `ProbabilityTheory.poissonOrderKMeasure`, `ProbabilityTheory.poissonOrderKMeasure_zero_order`,
  `ProbabilityTheory.poissonOrderKMeasure_zero_rate`, `ProbabilityTheory.poissonOrderKMeasure_one`,
  `ProbabilityTheory.pgf_poissonOrderKMeasure`.
- **Kwon–Philippou polynomials & PMF**: `ProbabilityTheory.poissonOrderKPoly`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_eq_generating`,
  `ProbabilityTheory.poissonOrderKMeasure_real_singleton`,
  `ProbabilityTheory.poissonOrderKPoly_zero`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_zero_of_pos`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_self`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_eq_zero_of_gt`,
  `ProbabilityTheory.poissonOrderKPoly_natDegree`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_eq_zero_of_lt`,
  `ProbabilityTheory.poissonOrderKPoly_coeff_succ_pos`.
- **Sanity and non-vacuity checks**:
  `ProbabilityTheory.poissonOrderKMeasure_real_singleton_zero`,
  `ProbabilityTheory.poissonOrderKPoly_zero_order`, `ProbabilityTheory.poissonOrderKPoly_one_eq`,
  `ProbabilityTheory.poissonOrderKPoly_two_one`, `ProbabilityTheory.poissonOrderKPoly_two_two`,
  `ProbabilityTheory.poissonOrderKPoly_two_three`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Private convolution-power and intensity helpers -/

private lemma integrable_pow_convolutionPower {μ : Measure ℕ}
    {x : ℝ} (hx : Integrable (fun k : ℕ => x ^ k) μ) (n : ℕ) :
    Integrable (fun k : ℕ => x ^ k) (μ.convolutionPower n) := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero]
    exact integrable_dirac' (by fun_prop) (by simp)
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      integrable_map_measure .of_discrete .of_discrete]
    simpa only [Function.comp_def, pow_add] using ih.mul_prod hx

private lemma pgf_convolutionPower_of_integrable {μ : Measure ℕ}
    {x : ℝ} (hx : Integrable (fun k : ℕ => x ^ k) μ) (n : ℕ) :
    TauCeti.Probability.pgf id (μ.convolutionPower n) x =
      TauCeti.Probability.pgf id μ x ^ n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, TauCeti.Probability.pgf_def, integral_dirac]
    simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ,
      Measure.pgf_conv _ _ x (integrable_pow_convolutionPower hx n) hx, ih, pow_succ]

private lemma filter_piFinset_eq_filter_piAntidiag (k n d : ℕ) :
    (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
        (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n ∧ ∑ j : Fin k, m j = d) =
      (Finset.piAntidiag (Finset.univ : Finset (Fin k)) d).filter
        (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n) := by
  ext m
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
  refine ⟨fun ⟨_, hm1, hm2⟩ => ⟨hm2, hm1⟩, fun ⟨hm2, hm1⟩ => ⟨fun j => ?_, hm1, hm2⟩⟩
  have hj1 : m j ≤ (j.1 + 1) * m j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hj2 : (j.1 + 1) * m j ≤ ∑ i : Fin k, (i.1 + 1) * m i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le ((i.1 + 1) * m i)) (Finset.mem_univ j)
  omega

private lemma sum_Icc_X_pow_eq_sum_fin (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j =
      ∑ j : Fin k, (Polynomial.X : Polynomial ℤ) ^ (j.1 + 1) := by
  refine (Finset.sum_bij (fun (j : Fin k) _ => j.1 + 1) ?_ ?_ ?_ ?_).symm
  · intro j _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩
  · intro j₁ _ j₂ _ h
    ext
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _
    rfl

/-! ### Adelson compound Poisson laws -/

/-- The finite jump intensity measure `ν_a = ∑ i ∈ a.support, a(i) • δ_i` on `ℕ` associated with
a finitely supported rate sequence `a : ℕ →₀ ℝ≥0`. -/
def adelsonIntensity (a : ℕ →₀ ℝ≥0) : Measure ℕ :=
  ∑ i ∈ a.support, ((a i : ℝ≥0) : ℝ≥0∞) • Measure.dirac i

/-- Definitional unfolding of `ProbabilityTheory.adelsonIntensity`. -/
theorem adelsonIntensity_def (a : ℕ →₀ ℝ≥0) :
    adelsonIntensity a = ∑ i ∈ a.support, ((a i : ℝ≥0) : ℝ≥0∞) • Measure.dirac i :=
  rfl

/-- Total mass of `adelsonIntensity a`: `adelsonIntensity a Set.univ = ∑ i ∈ a.support, a i`. -/
@[simp, grind =]
theorem adelsonIntensity_univ (a : ℕ →₀ ℝ≥0) :
    adelsonIntensity a Set.univ = ∑ i ∈ a.support, (a i : ℝ≥0∞) := by
  rw [adelsonIntensity_def, sum_apply]
  simp [smul_apply]

/-- The jump intensity `adelsonIntensity a` is always a finite measure on `ℕ`. -/
instance isFiniteMeasure_adelsonIntensity (a : ℕ →₀ ℝ≥0) :
    IsFiniteMeasure (adelsonIntensity a) :=
  ⟨by rw [adelsonIntensity_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.coe_lt_top⟩

/-- The zero rate sequence induces the zero intensity measure. -/
@[simp, grind =]
theorem adelsonIntensity_zero : adelsonIntensity (0 : ℕ →₀ ℝ≥0) = 0 := by
  simp [adelsonIntensity_def]

private lemma integrable_adelsonIntensity (a : ℕ →₀ ℝ≥0) (f : ℕ → ℝ) :
    Integrable f (adelsonIntensity a) := by
  rw [adelsonIntensity_def, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac' (by fun_prop) (by simp)).smul_measure ENNReal.coe_ne_top

private lemma integral_adelsonIntensity (a : ℕ →₀ ℝ≥0) (f : ℕ → ℝ) :
    ∫ i, f i ∂adelsonIntensity a = ∑ i ∈ a.support, (a i : ℝ) * f i := by
  rw [adelsonIntensity_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
  · intro i _
    exact (integrable_dirac' (by fun_prop) (by simp)).smul_measure ENNReal.coe_ne_top

private lemma adelsonIntensity_univ_toNNReal (a : ℕ →₀ ℝ≥0) :
    (adelsonIntensity a Set.univ).toNNReal = ∑ i ∈ a.support, a i := by
  rw [adelsonIntensity_univ]
  have hsum : ∑ i ∈ a.support, (a i : ℝ≥0∞) = ((∑ i ∈ a.support, a i : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hsum, ENNReal.toNNReal_coe]

private lemma adelsonIntensity_univ_eq_zero_iff (a : ℕ →₀ ℝ≥0) :
    adelsonIntensity a Set.univ = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [adelsonIntensity_univ, Finset.sum_eq_zero_iff] at h
    ext i
    by_cases hi : i ∈ a.support
    · have hi0 : (a i : ℝ≥0∞) = 0 := h i hi
      exact_mod_cast hi0
    · simp [Finsupp.notMem_support_iff.mp hi]
  · rintro rfl
    simp

/-- The Adelson compound Poisson law on `ℕ` with finitely supported jump rates `a : ℕ →₀ ℝ≥0`,
defined as the compound Poisson measure of total rate `(adelsonIntensity a Set.univ).toNNReal`
and normalized jump law `cond (adelsonIntensity a) Set.univ` (reducing to `Measure.dirac 0` when
`a = 0`). -/
def adelsonCompoundPoissonMeasure (a : ℕ →₀ ℝ≥0) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure
    (adelsonIntensity a Set.univ).toNNReal (cond (adelsonIntensity a) Set.univ)

/-- Definitional unfolding of `ProbabilityTheory.adelsonCompoundPoissonMeasure`. -/
theorem adelsonCompoundPoissonMeasure_def (a : ℕ →₀ ℝ≥0) :
    adelsonCompoundPoissonMeasure a =
      TauCeti.Probability.compoundPoissonMeasure
        (adelsonIntensity a Set.univ).toNNReal (cond (adelsonIntensity a) Set.univ) :=
  rfl

/-- Every Adelson compound Poisson law is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_adelsonCompoundPoissonMeasure (a : ℕ →₀ ℝ≥0) :
    IsProbabilityMeasure (adelsonCompoundPoissonMeasure a) := by
  rw [adelsonCompoundPoissonMeasure_def]
  infer_instance

/-- The Adelson compound Poisson law with zero rates is `Measure.dirac 0`. -/
@[simp, grind =]
theorem adelsonCompoundPoissonMeasure_zero :
    adelsonCompoundPoissonMeasure (0 : ℕ →₀ ℝ≥0) = Measure.dirac 0 := by
  simp [adelsonCompoundPoissonMeasure_def]

/-- Global probability-generating function of an Adelson compound Poisson law, valid for every
real `x : ℝ`. -/
theorem pgf_adelsonCompoundPoissonMeasure (a : ℕ →₀ ℝ≥0) (x : ℝ) :
    TauCeti.Probability.pgf id (adelsonCompoundPoissonMeasure a) x =
      Real.exp (-∑ i ∈ a.support, (a i : ℝ)) *
        Real.exp (∑ i ∈ a.support, (a i : ℝ) * x ^ i) := by
  by_cases ha : a = 0
  · subst ha
    rw [adelsonCompoundPoissonMeasure_zero, TauCeti.Probability.pgf_def, integral_dirac]
    simp
  · have hν_ne : adelsonIntensity a Set.univ ≠ 0 :=
      (adelsonIntensity_univ_eq_zero_iff a).not.mpr ha
    set ν := adelsonIntensity a
    set r : ℝ≥0 := (ν Set.univ).toNNReal
    set ξ : Measure ℕ := cond ν Set.univ
    have hξ_eq : ξ = (ν Set.univ)⁻¹ • ν := by
      simp [ξ, ProbabilityTheory.cond]
    have hinv_ne : (ν Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hν_ne
    have hr_real : (r : ℝ) = ∑ i ∈ a.support, (a i : ℝ) := by
      dsimp only [r]
      rw [adelsonIntensity_univ_toNNReal]
      push_cast
      rfl
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      apply hν_ne
      rw [← ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)]
      simp [r, hr0]
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr_ne0)
    have hξ_int (y : ℝ) : Integrable (fun k : ℕ => y ^ k) ξ := by
      rw [hξ_eq]
      exact (integrable_adelsonIntensity a _).smul_measure hinv_ne
    have hξ_pgf (y : ℝ) :
        TauCeti.Probability.pgf id ξ y =
          (r : ℝ)⁻¹ * ∑ i ∈ a.support, (a i : ℝ) * y ^ i := by
      rw [TauCeti.Probability.pgf_def, hξ_eq, integral_smul_measure]
      simp only [id_eq, smul_eq_mul, ENNReal.toReal_inv]
      rw [integral_adelsonIntensity, ← ENNReal.coe_toNNReal (measure_ne_top ν Set.univ),
        ENNReal.coe_toReal]
    have hcp_int : Integrable (fun k : ℕ => x ^ k)
        (TauCeti.Probability.compoundPoissonMeasure r ξ) := by
      rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum]
      refine integrable_sum_measure
        (fun n => (integrable_pow_convolutionPower (hξ_int x) n).smul_measure
          ENNReal.ofReal_lt_top.ne) ?_
      have hsumm := (TauCeti.Probability.hasSum_pow_poissonMeasure r
        (TauCeti.Probability.pgf id ξ |x|)).summable
      refine hsumm.congr fun n => ?_
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
      have hnorm : ∫ k : ℕ, ‖x ^ k‖ ∂ξ.convolutionPower n =
          TauCeti.Probability.pgf id (ξ.convolutionPower n) |x| := by
        simp only [TauCeti.Probability.pgf_def, id_eq, Real.norm_eq_abs, abs_pow]
      rw [hnorm, pgf_convolutionPower_of_integrable (hξ_int |x|) n]
    rw [adelsonCompoundPoissonMeasure_def]
    change TauCeti.Probability.pgf id (TauCeti.Probability.compoundPoissonMeasure r ξ) x = _
    rw [TauCeti.Probability.pgf_def]
    simp only [id_eq]
    rw [TauCeti.Probability.compoundPoissonMeasure_eq_sum] at hcp_int ⊢
    rw [integral_sum_measure hcp_int]
    have htsum : (∑' n, ∫ k : ℕ, x ^ k ∂(ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n !) •
        ξ.convolutionPower n)) =
        ∑' n, Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n ! *
          (TauCeti.Probability.pgf id ξ x) ^ n := by
      refine tsum_congr fun n => ?_
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (by positivity),
        ← pgf_convolutionPower_of_integrable (hξ_int x) n, TauCeti.Probability.pgf_def]
      rfl
    rw [htsum, (TauCeti.Probability.hasSum_pow_poissonMeasure r
      (TauCeti.Probability.pgf id ξ x)).tsum_eq, hξ_pgf x]
    rw [← Real.exp_add]
    congr 1
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    rw [← hr_real]
    field_simp
    ring

/-! ### The Poisson distribution of order $k$ and its PGF -/

/-- The finitely supported weight sequence `a^{(k, r)}` assigning `r` to every `j ∈ {1, ..., k}`
and `0` elsewhere. -/
def poissonOrderKWeights (k : ℕ) (r : ℝ≥0) : ℕ →₀ ℝ≥0 :=
  Finsupp.indicator (Finset.Icc 1 k) (fun _ _ => r)

/-- Pointwise evaluation of `ProbabilityTheory.poissonOrderKWeights`. -/
@[simp, grind =]
theorem poissonOrderKWeights_apply (k : ℕ) (r : ℝ≥0) (j : ℕ) :
    poissonOrderKWeights k r j = if 1 ≤ j ∧ j ≤ k then r else 0 := by
  rw [poissonOrderKWeights, Finsupp.indicator_apply]
  by_cases hj : j ∈ Finset.Icc 1 k
  · rw [dite_eq_left hj, ite_eq_left (Finset.mem_Icc.mp hj)]
  · rw [dite_eq_right hj, ite_eq_right (mt Finset.mem_Icc.mpr hj)]

/-- At order `k = 0`, `poissonOrderKWeights 0 r` is identically zero. -/
@[simp, grind =]
theorem poissonOrderKWeights_zero_order (r : ℝ≥0) : poissonOrderKWeights 0 r = 0 := by
  ext j
  simp only [poissonOrderKWeights_apply, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with h
  · omega
  · rfl

/-- At rate `r = 0`, `poissonOrderKWeights k 0` is identically zero. -/
@[simp, grind =]
theorem poissonOrderKWeights_zero_rate (k : ℕ) : poissonOrderKWeights k 0 = 0 := by
  ext j
  simp

private lemma support_poissonOrderKWeights_of_ne_zero (k : ℕ) {r : ℝ≥0} (hr : r ≠ 0) :
    (poissonOrderKWeights k r).support = Finset.Icc 1 k := by
  ext j
  simp only [Finsupp.mem_support_iff, poissonOrderKWeights_apply, Finset.mem_Icc]
  split_ifs with h
  · exact iff_of_true hr h
  · exact iff_of_false (by simp) h

/-- The Poisson distribution of order `k` with rate `r : ℝ≥0`, defined as the Adelson compound
Poisson law `adelsonCompoundPoissonMeasure (poissonOrderKWeights k r)`. -/
def poissonOrderKMeasure (k : ℕ) (r : ℝ≥0) : Measure ℕ :=
  adelsonCompoundPoissonMeasure (poissonOrderKWeights k r)

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderKMeasure`. -/
theorem poissonOrderKMeasure_def (k : ℕ) (r : ℝ≥0) :
    poissonOrderKMeasure k r = adelsonCompoundPoissonMeasure (poissonOrderKWeights k r) :=
  rfl

/-- Every Poisson distribution of order `k` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_poissonOrderKMeasure (k : ℕ) (r : ℝ≥0) :
    IsProbabilityMeasure (poissonOrderKMeasure k r) := by
  rw [poissonOrderKMeasure_def]
  infer_instance

/-- At order `k = 0`, the Poisson distribution of order `0` reduces to `Measure.dirac 0`. -/
@[simp, grind =]
theorem poissonOrderKMeasure_zero_order (r : ℝ≥0) :
    poissonOrderKMeasure 0 r = Measure.dirac 0 := by
  rw [poissonOrderKMeasure_def, poissonOrderKWeights_zero_order,
    adelsonCompoundPoissonMeasure_zero]

/-- At rate `r = 0`, the Poisson distribution of order `k` reduces to `Measure.dirac 0`. -/
@[simp, grind =]
theorem poissonOrderKMeasure_zero_rate (k : ℕ) :
    poissonOrderKMeasure k 0 = Measure.dirac 0 := by
  rw [poissonOrderKMeasure_def, poissonOrderKWeights_zero_rate,
    adelsonCompoundPoissonMeasure_zero]

/-- At order `k = 1`, the Poisson distribution of order `1` coincides with the classical
Poisson distribution `poissonMeasure r`. -/
@[simp, grind =]
theorem poissonOrderKMeasure_one (r : ℝ≥0) :
    poissonOrderKMeasure 1 r = poissonMeasure r := by
  by_cases hr : r = 0
  · subst hr
    simp [TauCeti.Probability.poissonMeasure_zero]
  · have hsupp : (poissonOrderKWeights 1 r).support = {1} := by
      rw [support_poissonOrderKWeights_of_ne_zero 1 hr, Finset.Icc_self]
    have hν : adelsonIntensity (poissonOrderKWeights 1 r) = (r : ℝ≥0∞) • Measure.dirac 1 := by
      rw [adelsonIntensity_def, hsupp, Finset.sum_singleton, poissonOrderKWeights_apply]
      simp
    have huniv : adelsonIntensity (poissonOrderKWeights 1 r) Set.univ = (r : ℝ≥0∞) := by
      rw [hν, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (by simp),
        Pi.one_apply, smul_eq_mul, mul_one]
    have hcond : cond (adelsonIntensity (poissonOrderKWeights 1 r)) Set.univ = Measure.dirac 1 := by
      rw [ProbabilityTheory.cond, Measure.restrict_univ, huniv, hν, ← mul_smul,
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hr) ENNReal.coe_ne_top, one_smul]
    rw [poissonOrderKMeasure_def, adelsonCompoundPoissonMeasure_def, huniv, ENNReal.toNNReal_coe,
      hcond, TauCeti.Probability.compoundPoissonMeasure_dirac]
    simp

/-- Global probability-generating function of the Poisson distribution of order `k` at any real
`x : ℝ`. -/
theorem pgf_poissonOrderKMeasure (k : ℕ) (r : ℝ≥0) (x : ℝ) :
    TauCeti.Probability.pgf id (poissonOrderKMeasure k r) x =
      Real.exp (-(k : ℝ) * (r : ℝ)) * Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, x ^ j) := by
  rw [poissonOrderKMeasure_def, pgf_adelsonCompoundPoissonMeasure]
  by_cases hr : r = 0
  · subst hr
    simp
  · have hsupp := support_poissonOrderKWeights_of_ne_zero k hr
    rw [hsupp]
    have hsum1 : ∑ i ∈ Finset.Icc 1 k, (poissonOrderKWeights k r i : ℝ) = (k : ℝ) * (r : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi => by
        rw [poissonOrderKWeights_apply, ite_eq_left (Finset.mem_Icc.mp hi)]]
      simp [Nat.card_Icc]
    have hsum2 : ∑ i ∈ Finset.Icc 1 k, (poissonOrderKWeights k r i : ℝ) * x ^ i =
        (r : ℝ) * ∑ j ∈ Finset.Icc 1 k, x ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [poissonOrderKWeights_apply, ite_eq_left (Finset.mem_Icc.mp hi)]
    rw [hsum1, hsum2, neg_mul]

/-! ### Kwon–Philippou polynomials, multinomial identity, and PMF formula -/

/-- The Kwon–Philippou polynomial `P_{k, n}(X) ∈ ℝ[X]` of order `k` and index `n`. -/
def poissonOrderKPoly (k n : ℕ) : Polynomial ℝ :=
  ∑ m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
      (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n),
    Polynomial.C ((1 : ℝ) / ∏ j : Fin k, ((m j).factorial : ℝ)) *
      Polynomial.X ^ (∑ j : Fin k, m j)

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderKPoly`. -/
theorem poissonOrderKPoly_def (k n : ℕ) :
    poissonOrderKPoly k n =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
          (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n),
        Polynomial.C ((1 : ℝ) / ∏ j : Fin k, ((m j).factorial : ℝ)) *
          Polynomial.X ^ (∑ j : Fin k, m j) :=
  rfl

/-- Explicit coefficient formula for `ProbabilityTheory.poissonOrderKPoly`. -/
theorem poissonOrderKPoly_coeff (k n d : ℕ) :
    (poissonOrderKPoly k n).coeff d =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
          (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n ∧ ∑ j : Fin k, m j = d),
        (1 : ℝ) / ∏ j : Fin k, ((m j).factorial : ℝ) := by
  rw [poissonOrderKPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h1 : ∑ j : Fin k, (j.1 + 1) * m j = n
  · by_cases h2 : ∑ j : Fin k, m j = d
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
  · simp [h1]

/-- Generating-polynomial coefficient identity:
`d! * [X^d] P_{k, n}(X) = [x^n] (∑ j ∈ Icc 1 k, x^j)^d`. -/
theorem poissonOrderKPoly_coeff_eq_generating (k n d : ℕ) :
    (d.factorial : ℝ) * (poissonOrderKPoly k n).coeff d =
      (((∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j) ^ d).coeff n : ℝ) := by
  rw [sum_Icc_X_pow_eq_sum_fin, Finset.sum_pow_eq_sum_piAntidiag]
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_eq_natCast]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hfilter :
      (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) d,
          if n = ∑ j : Fin k, (j.1 + 1) * m j then (Nat.multinomial Finset.univ m : ℤ) else 0) =
        ∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) d).filter
            (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n),
          (Nat.multinomial Finset.univ m : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by simp [eq_comm]
  rw [hfilter, Int.cast_sum]
  rw [poissonOrderKPoly_coeff, filter_piFinset_eq_filter_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_sum : ∑ j : Fin k, m j = d :=
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hm).1).1
  have hspec : (∏ j : Fin k, ((m j).factorial : ℝ)) * (Nat.multinomial Finset.univ m : ℝ) =
      (d.factorial : ℝ) := by
    rw [← hm_sum]
    exact_mod_cast Nat.multinomial_spec Finset.univ m
  have hprod_ne : (∏ j : Fin k, ((m j).factorial : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [Int.cast_natCast]
  rw [mul_one_div, div_eq_iff hprod_ne, mul_comm, ← hspec]

/-- At `n = 0`, the Kwon–Philippou polynomial equals `1` for every order `k`. -/
@[simp, grind =]
theorem poissonOrderKPoly_zero (k : ℕ) : poissonOrderKPoly k 0 = 1 := by
  have hfilt : (Fintype.piFinset fun _ : Fin k => Finset.range 1).filter
      (fun m => ∑ j : Fin k, (j.1 + 1) * m j = 0) = {(fun _ : Fin k => 0)} := by
    ext m
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_one_iff,
      Finset.mem_singleton, funext_iff]
    constructor
    · intro ⟨hm, _⟩ j
      exact hm j
    · intro hm
      simp [hm]
  rw [poissonOrderKPoly_def, Nat.zero_add, hfilt, Finset.sum_singleton]
  simp

/-- For every `n > 0`, the constant term `[X^0] P_{k, n}(X)` vanishes. -/
theorem poissonOrderKPoly_coeff_zero_of_pos (k : ℕ) {n : ℕ} (hn : 0 < n) :
    (poissonOrderKPoly k n).coeff 0 = 0 := by
  rw [poissonOrderKPoly_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
  have hm0 : ∀ j : Fin k, m j = 0 := fun j =>
    Finset.sum_eq_zero_iff.mp h2 j (Finset.mem_univ j)
  have hsum0 : ∑ j : Fin k, (j.1 + 1) * m j = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hm0 j]
  omega

/-- Every coefficient `[X^d] P_{k, n}(X)` with `d > n` vanishes. -/
theorem poissonOrderKPoly_coeff_eq_zero_of_gt {k n d : ℕ} (hd : n < d) :
    (poissonOrderKPoly k n).coeff d = 0 := by
  rw [poissonOrderKPoly_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
  have hle : ∑ j : Fin k, m j ≤ ∑ j : Fin k, (j.1 + 1) * m j :=
    Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- Degree upper bound: `(poissonOrderKPoly k n).natDegree ≤ n` for all `k, n`. -/
theorem poissonOrderKPoly_natDegree_le (k n : ℕ) : (poissonOrderKPoly k n).natDegree ≤ n := by
  rw [poissonOrderKPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have h1 : ∑ j : Fin k, (j.1 + 1) * m j = n := (Finset.mem_filter.mp hm).2
  have hle : ∑ j : Fin k, m j ≤ n := by
    rw [← h1]
    exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hle

/-- At order `k = 0`, `poissonOrderKPoly 0 n` equals `1` if `n = 0` and `0` if `n > 0`. -/
theorem poissonOrderKPoly_zero_order (n : ℕ) :
    poissonOrderKPoly 0 n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    exact poissonOrderKPoly_zero 0
  · rw [poissonOrderKPoly_def]
    refine Finset.sum_eq_zero fun m hm => ?_
    exfalso
    have h1 : ∑ j : Fin 0, (j.1 + 1) * m j = n := (Finset.mem_filter.mp hm).2
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact hn h1.symm

/-- Closed-form probability mass function for the Poisson distribution of order `k`:
`Pois_k(r)({n}) = exp(-k r) * P_{k, n}(r)`. -/
theorem poissonOrderKMeasure_real_singleton (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    (poissonOrderKMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * (r : ℝ)) * (poissonOrderKPoly k n).eval (r : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [poissonOrderKMeasure_zero_order, poissonOrderKPoly_zero_order]
    cases n <;> simp [measureReal_def]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hr : r = 0
    · subst hr
      rw [poissonOrderKMeasure_zero_rate, NNReal.coe_zero, mul_zero, Real.exp_zero,
        one_mul, ← Polynomial.coeff_zero_eq_eval_zero]
      cases n with
      | zero => simp [measureReal_def]
      | succ m =>
        rw [poissonOrderKPoly_coeff_zero_of_pos k (Nat.succ_pos m)]
        simp [measureReal_def]
    · set ν := adelsonIntensity (poissonOrderKWeights k r)
      set ξ : Measure ℕ := cond ν Set.univ
      have hsupp : (poissonOrderKWeights k r).support = Finset.Icc 1 k :=
        support_poissonOrderKWeights_of_ne_zero k hr
      have huniv : ν Set.univ = (((k : ℝ≥0) * r : ℝ≥0) : ℝ≥0∞) := by
        rw [adelsonIntensity_univ, hsupp]
        have hsum : ∑ i ∈ Finset.Icc 1 k, (poissonOrderKWeights k r i : ℝ≥0∞) =
            ∑ _ ∈ Finset.Icc 1 k, (r : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [poissonOrderKWeights_apply, ite_eq_left (Finset.mem_Icc.mp hi)]
        rw [hsum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ENNReal.coe_mul, ENNReal.coe_natCast]
      have huniv_ne : ν Set.univ ≠ 0 := by
        rw [huniv]
        exact ENNReal.coe_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hk0) hr)
      let _ : IsProbabilityMeasure ξ := cond_isProbabilityMeasure huniv_ne
      have hξ_real (j : ℕ) :
          ξ.real {j} = if j ∈ Finset.Icc 1 k then (k : ℝ)⁻¹ else 0 := by
        dsimp only [ξ]
        simp only [measureReal_def, ProbabilityTheory.cond, Measure.restrict_univ, smul_apply,
          smul_eq_mul, ENNReal.toReal_mul, huniv]
        dsimp only [ν]
        rw [adelsonIntensity_def, sum_apply]
        simp only [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero,
          smul_eq_mul]
        rw [hsupp, Finset.sum_ite_eq']
        have hr_ne : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hr
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        split_ifs with hj
        · rw [poissonOrderKWeights_apply, ite_eq_left (Finset.mem_Icc.mp hj), ENNReal.toReal_inv,
            ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_natCast]
          field_simp
        · simp
      let P : Polynomial ℤ := ∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j
      have hP_coeff (j : ℕ) : P.coeff j = if j ∈ Finset.Icc 1 k then (1 : ℤ) else 0 := by
        dsimp only [P]
        rw [Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_X_pow]
        rw [Finset.sum_ite_eq]
      have hconv_pow (d m : ℕ) :
          (ξ.convolutionPower d).real {m} = (k : ℝ)⁻¹ ^ d * ((P ^ d).coeff m : ℝ) := by
        induction d generalizing m with
        | zero =>
          rw [Measure.convolutionPower_zero, pow_zero, pow_zero, one_mul, Polynomial.coeff_one]
          cases m <;> simp [measureReal_def]
        | succ d ih =>
          rw [Measure.convolutionPower_succ, measureReal_def, Measure.conv_apply_singleton_nat,
            ENNReal.toReal_sum (fun _ _ => by finiteness)]
          simp_rw [ENNReal.toReal_mul, ← measureReal_def, ih, hξ_real]
          have hsum_eq :
              ∑ j ∈ Finset.range (m + 1),
                  ((k : ℝ)⁻¹ ^ d * ((P ^ d).coeff j : ℝ)) *
                    (if m - j ∈ Finset.Icc 1 k then (k : ℝ)⁻¹ else 0) =
                (k : ℝ)⁻¹ ^ (d + 1) *
                  ∑ j ∈ Finset.range (m + 1), ((P ^ d).coeff j : ℝ) * (P.coeff (m - j) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hP_coeff (m - j)]
            split_ifs with hj <;> simp [pow_succ]; ring
          rw [hsum_eq, pow_succ P d, Polynomial.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P ^ d).coeff i * P.coeff j)]
          push_cast
          rfl
      have hcp : poissonOrderKMeasure k r =
          TauCeti.Probability.compoundPoissonMeasure ((k : ℝ≥0) * r) ξ := by
        rw [poissonOrderKMeasure_def, adelsonCompoundPoissonMeasure_def, huniv,
          ENNReal.toNNReal_coe]
      rw [hcp, TauCeti.Probability.compoundPoissonMeasure_real_singleton]
      have htsum :
          (∑' d : ℕ, (Real.exp (-(((k : ℝ≥0) * r : ℝ≥0) : ℝ)) *
              (((k : ℝ≥0) * r : ℝ≥0) : ℝ) ^ d / (d.factorial : ℝ)) *
              (ξ.convolutionPower d).real {n}) =
            ∑' d : ℕ, Real.exp (-(k : ℝ) * (r : ℝ)) *
              ((poissonOrderKPoly k n).coeff d * (r : ℝ) ^ d) := by
        refine tsum_congr fun d => ?_
        rw [hconv_pow d n, ← poissonOrderKPoly_coeff_eq_generating k n d]
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
        have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have hk_pow : (k : ℝ) ^ d * (k : ℝ)⁻¹ ^ d = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hk_ne, one_pow]
        rw [NNReal.coe_mul, NNReal.coe_natCast, mul_pow]
        calc
          Real.exp (-((k : ℝ) * (r : ℝ))) * ((k : ℝ) ^ d * (r : ℝ) ^ d) / (d.factorial : ℝ) *
              ((k : ℝ)⁻¹ ^ d * ((d.factorial : ℝ) * (poissonOrderKPoly k n).coeff d))
            = Real.exp (-((k : ℝ) * (r : ℝ))) * ((k : ℝ) ^ d * (k : ℝ)⁻¹ ^ d) *
                ((d.factorial : ℝ) / (d.factorial : ℝ)) *
                ((poissonOrderKPoly k n).coeff d * (r : ℝ) ^ d) := by ring
          _ = Real.exp (-(k : ℝ) * (r : ℝ)) *
                ((poissonOrderKPoly k n).coeff d * (r : ℝ) ^ d) := by
              rw [hk_pow, div_self hd_ne, mul_one, mul_one, neg_mul]
      rw [htsum, tsum_eq_sum (s := Finset.range (n + 1))]
      · rw [← Finset.mul_sum, Polynomial.eval_eq_sum_range'
          (Nat.lt_succ_iff.mpr (poissonOrderKPoly_natDegree_le k n))]
      · intro d hd
        have hgt : n < d := by simpa [Finset.mem_range, not_lt] using hd
        rw [poissonOrderKPoly_coeff_eq_zero_of_gt hgt, zero_mul, mul_zero]

/-! ### Degree, leading coefficient, and support bounds -/

/-- When `k ≥ 1`, `[X^n] P_{k, n}(X) = 1 / n!`. -/
theorem poissonOrderKPoly_coeff_self (k : ℕ) {n : ℕ} (hk : 1 ≤ k) :
    (poissonOrderKPoly k n).coeff n = 1 / (n.factorial : ℝ) := by
  let j₀ : Fin k := ⟨0, hk⟩
  let m₀ : Fin k → ℕ := fun j => if j = j₀ then n else 0
  have hfilt : (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
      (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n ∧ ∑ j : Fin k, m j = n) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩
      have hsplit : ∑ j : Fin k, (j.1 + 1) * m j =
          (∑ j : Fin k, j.1 * m j) + ∑ j : Fin k, m j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hzero : ∑ j : Fin k, j.1 * m j = 0 := by omega
      have hm_zero : ∀ j : Fin k, j ≠ j₀ → m j = 0 := fun j hj => by
        have hterm := Finset.sum_eq_zero_iff.mp hzero j (Finset.mem_univ j)
        have hjpos : 0 < j.1 := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        exact (mul_eq_zero.mp hterm).resolve_left hjpos.ne'
      have hmj₀ : m j₀ = n := by
        rw [← h2, Finset.sum_eq_single j₀ (fun j _ hj => hm_zero j hj) (by simp)]
      ext j
      dsimp only [m₀]
      split_ifs with hj
      · subst hj; exact hmj₀
      · exact hm_zero j hj
    · rintro rfl
      refine ⟨fun j => ?_, ?_, ?_⟩
      · dsimp only [m₀]; split_ifs <;> omega
      · rw [Finset.sum_eq_single j₀]
        · simp [m₀, j₀]
        · intro j _ hj; simp [m₀, hj]
        · simp
      · rw [Finset.sum_eq_single j₀]
        · simp [m₀]
        · intro j _ hj; simp [m₀, hj]
        · simp
  rw [poissonOrderKPoly_coeff, hfilt, Finset.sum_singleton]
  have hprod : ∏ j : Fin k, ((m₀ j).factorial : ℝ) = (n.factorial : ℝ) := by
    rw [Finset.prod_eq_single j₀]
    · simp [m₀]
    · intro j _ hj; simp [m₀, hj]
    · simp
  rw [hprod]

/-- When `k ≥ 1` and `n > 0`, `deg P_{k, n} = n`. -/
theorem poissonOrderKPoly_natDegree {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    (poissonOrderKPoly k n).natDegree = n := by
  rw [← Polynomial.degree_eq_iff_natDegree_eq_of_pos hn]
  refine le_antisymm ?_ ?_
  · exact Polynomial.degree_le_natDegree.trans
      (WithBot.coe_le_coe.mpr (poissonOrderKPoly_natDegree_le k n))
  · exact Polynomial.le_degree_of_ne_zero (by rw [poissonOrderKPoly_coeff_self k hk]; positivity)

/-- Lower coefficient vanishing: for `r * k + 1 ≤ n`, every coefficient `[X^d] P_{k, n}` with
`d < r + 1` vanishes. -/
theorem poissonOrderKPoly_coeff_eq_zero_of_lt {k n r d : ℕ}
    (hn_lo : r * k + 1 ≤ n) (hd : d < r + 1) :
    (poissonOrderKPoly k n).coeff d = 0 := by
  rw [poissonOrderKPoly_coeff]
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  rcases (Finset.mem_filter.mp hm).2 with ⟨h1, h2⟩
  have hle1 : ∑ j : Fin k, (j.1 + 1) * m j ≤ ∑ j : Fin k, k * m j :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ j.2
  have hle2 : ∑ j : Fin k, k * m j = k * ∑ j : Fin k, m j :=
    (Finset.mul_sum _ _ _).symm
  have hle3 : k * d ≤ k * r := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp hd)
  rw [h1, hle2, h2] at hle1
  nlinarith

private lemma poissonOrderKPoly_coeff_pos_of_exists {k n d : ℕ}
    (hex : ∃ m : Fin k → ℕ, (∑ j : Fin k, (j.1 + 1) * m j = n) ∧ (∑ j : Fin k, m j = d)) :
    0 < (poissonOrderKPoly k n).coeff d := by
  obtain ⟨m, hm1, hm2⟩ := hex
  rw [poissonOrderKPoly_coeff]
  have hmem : m ∈ (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
      (fun m => ∑ j : Fin k, (j.1 + 1) * m j = n ∧ ∑ j : Fin k, m j = d) := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => Finset.mem_range.mpr ?_, hm1, hm2⟩
    have hj1 : m j ≤ (j.1 + 1) * m j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hj2 : (j.1 + 1) * m j ≤ ∑ i : Fin k, (i.1 + 1) * m i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le ((i.1 + 1) * m i)) (Finset.mem_univ j)
    omega
  have hpos : 0 < (1 : ℝ) / ∏ j : Fin k, ((m j).factorial : ℝ) := by positivity
  refine hpos.trans_le (Finset.single_le_sum
    (fun m' _ => show (0 : ℝ) ≤ 1 / ∏ j : Fin k, ((m' j).factorial : ℝ) by positivity) hmem)

/-- Minimal-degree witness: for `k ≥ 1` and `r * k + 1 ≤ n ≤ (r + 1) * k`, the coefficient
`[X^{r + 1}] P_{k, n}(X)` is strictly positive. -/
theorem poissonOrderKPoly_coeff_succ_pos {k n r : ℕ} (hk : 1 ≤ k)
    (hn_lo : r * k + 1 ≤ n) (hn_hi : n ≤ (r + 1) * k) :
    0 < (poissonOrderKPoly k n).coeff (r + 1) := by
  have hrem_lo : 1 ≤ n - r * k := by omega
  have hrem_hi : n - r * k ≤ k := by
    have hmul : (r + 1) * k = r * k + k := by ring
    omega
  let j₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let j₁ : Fin k := ⟨n - r * k - 1, by omega⟩
  let m : Fin k → ℕ := fun j => (if j = j₀ then r else 0) + (if j = j₁ then 1 else 0)
  refine poissonOrderKPoly_coeff_pos_of_exists ⟨m, ?_, ?_⟩
  · have hsum_distrib :
        ∑ j : Fin k, (j.1 + 1) * m j =
          (∑ j : Fin k, if j = j₀ then (j.1 + 1) * r else 0) +
            ∑ j : Fin k, if j = j₁ then (j.1 + 1) * 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [m]
      split_ifs <;> ring
    rw [hsum_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, mul_one, j₀, j₁]
    have hj0_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hj1_eq : n - r * k - 1 + 1 = n - r * k := Nat.sub_add_cancel hrem_lo
    rw [hj0_eq, hj1_eq]
    rw [mul_comm k r]
    omega
  · simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### Concrete sanity and non-vacuity checks -/

/-- Probability mass at `0` for any order `k` and rate `r`. -/
theorem poissonOrderKMeasure_real_singleton_zero (k : ℕ) (r : ℝ≥0) :
    (poissonOrderKMeasure k r).real {0} = Real.exp (-(k : ℝ) * (r : ℝ)) := by
  simp [poissonOrderKMeasure_real_singleton]

/-- Explicit Kwon–Philippou polynomial for `k = 1`: `P_{1, n}(X) = (1 / n!) X^n`. -/
theorem poissonOrderKPoly_one_eq (n : ℕ) :
    poissonOrderKPoly 1 n = Polynomial.C (1 / (n.factorial : ℝ)) * Polynomial.X ^ n := by
  ext d
  by_cases hd : d = n
  · subst hd
    rw [poissonOrderKPoly_coeff_self 1 le_rfl, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hd]
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact poissonOrderKPoly_coeff_eq_zero_of_lt (r := d) (by omega) (Nat.lt_succ_self d)
    · exact poissonOrderKPoly_coeff_eq_zero_of_gt hgt

private lemma mem_filter_fin_two (n : ℕ) (m : Fin 2 → ℕ) :
    m ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range (n + 1)).filter
        (fun m => ∑ j : Fin 2, (j.1 + 1) * m j = n) ↔
      m 0 ≤ n ∧ m 1 ≤ n ∧ m 0 + 2 * m 1 = n := by
  simp [Fin.sum_univ_two, Fin.forall_fin_two, and_assoc]

/-- Concrete check: `P_{2, 1}(X) = X`. -/
theorem poissonOrderKPoly_two_one : poissonOrderKPoly 2 1 = Polynomial.X := by
  have hfilt : (Fintype.piFinset fun _ : Fin 2 => Finset.range 2).filter
      (fun m => ∑ j : Fin 2, (j.1 + 1) * m j = 1) = {![1, 0]} := by
    ext m
    rw [mem_filter_fin_two, Finset.mem_singleton, funext_iff, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  rw [poissonOrderKPoly_def, hfilt, Finset.sum_singleton]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]

/-- Concrete check: `P_{2, 2}(X) = (1 / 2) X^2 + X`. -/
theorem poissonOrderKPoly_two_two :
    poissonOrderKPoly 2 2 = Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.X := by
  have hfilt : (Fintype.piFinset fun _ : Fin 2 => Finset.range 3).filter
      (fun m => ∑ j : Fin 2, (j.1 + 1) * m j = 2) = {![2, 0], ![0, 1]} := by
    ext m
    rw [mem_filter_fin_two, Finset.mem_insert, Finset.mem_singleton, funext_iff, funext_iff,
      Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hne : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by
    intro h
    have := congr_fun h 0
    simp at this
  rw [poissonOrderKPoly_def, hfilt, Finset.sum_pair hne]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]

/-- Concrete check: `P_{2, 3}(X) = (1 / 6) X^3 + X^2`. -/
theorem poissonOrderKPoly_two_three :
    poissonOrderKPoly 2 3 = Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  have hfilt : (Fintype.piFinset fun _ : Fin 2 => Finset.range 4).filter
      (fun m => ∑ j : Fin 2, (j.1 + 1) * m j = 3) = {![3, 0], ![1, 1]} := by
    ext m
    rw [mem_filter_fin_two, Finset.mem_insert, Finset.mem_singleton, funext_iff, funext_iff,
      Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hne : (![3, 0] : Fin 2 → ℕ) ≠ ![1, 1] := by
    intro h
    have := congr_fun h 0
    simp at this
  rw [poissonOrderKPoly_def, hfilt, Finset.sum_pair hne]
  simp [Fin.prod_univ_two, Fin.sum_univ_two]
  norm_num

end ProbabilityTheory
