/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.DenjoyCarleman
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

import PaperLib.Probability.Moments.Hamburger
import PaperLib.Probability.Moments.MultivariateNussbaum
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy

/-!
# Univariate Carleman Determinacy and the Method of Moments

This module develops general infrastructure for univariate moment determinacy, Carleman's
determinacy criteria (Hamburger on $\mathbb{R}$ and Stieltjes on $[0, \infty)$), Billingsley's
unrestricted method of moments for weak convergence of probability measures on $\mathbb{R}$, and
process-level method-of-moments limit theorems in the Lévy–Prokhorov uniform topology on
$C(K, \mathcal{P}(\mathbb{R}))$ for compact spaces $K$.

## Main declarations

- **Univariate moment determinacy**: `MeasureTheory.IsMomentDeterminateOn`,
  `MeasureTheory.IsMomentDeterminate`, `MeasureTheory.isMomentDeterminate_dirac`,
  `MeasureTheory.isMomentDeterminate_dirac_one`,
  `MeasureTheory.isMomentDeterminateOn_Ici_dirac_one`,
  `MeasureTheory.exists_isProbabilityMeasure_not_isMomentDeterminate`,
  `MeasureTheory.exists_isProbabilityMeasure_not_isMomentDeterminateOn_Ici`.
- **Univariate Carleman theorems**: `MeasureTheory.isMomentDeterminate_of_carleman`,
  `MeasureTheory.isMomentDeterminate_of_not_summable_rpow`,
  `MeasureTheory.isMomentDeterminateOn_Ici_of_stieltjesCarleman`,
  `MeasureTheory.isMomentDeterminateOn_Ici_of_not_summable_rpow`.
- **General method of moments**:
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn`,
  `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate`,
  `MeasureTheory.ProbabilityMeasure.exists_integral_pow_eq_of_tendsto_integral_pow`,
  `MeasureTheory.ProbabilityMeasure.exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman`.
- **Process-level method of moments on $C(K, \mathcal{P}(\mathbb{R}))$**:
  `MeasureTheory.ProbabilityMeasure.continuous_of_continuous_moments_of_isMomentDeterminateOn`,
  `MeasureTheory.ProbabilityMeasure.continuous_levyProkhorov_of_continuous_moments`,
  `MeasureTheory.ProbabilityMeasure.tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments`,
  `MeasureTheory.ProbabilityMeasure.exists_finset_moment_bound_levyProkhorov`,
  `MeasureTheory.ProbabilityMeasure.tendsto_measure_sup_levyProkhorov_of_moments`,
  `MeasureTheory.ProbabilityMeasure.tendsto_measureReal_sup_levyProkhorov_of_moments`,
  `MeasureTheory.ProbabilityMeasure.tendstoInMeasure_continuousMap_levyProkhorov_of_moments`.

## References

* T. Carleman, *Les fonctions quasi-analytiques*, Gauthier–Villars (1926).
* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley (1995), Theorem 30.2.
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer (2017).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace MeasureTheory

/-! ## Section 1: Univariate Moment Determinacy -/

section MomentDeterminacy

/-- A Borel measure $\mu$ on $\mathbb{R}$ is *moment-determinate on $s \subseteq \mathbb{R}$* if
$\mu$ is a finite measure supported on $s$ ($\mu(s^c) = 0$) with all polynomial moments integrable,
and every finite Borel measure $\nu$ supported on $s$ with all polynomial moments integrable and
matching $\int x^k \, d\nu = \int x^k \, d\mu$ for all $k \in \mathbb{N}$ satisfies $\nu = \mu$. -/
@[expose] def IsMomentDeterminateOn (s : Set ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ μ sᶜ = 0 ∧ (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
    ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν sᶜ = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
      (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ

/-- Definitional unfolding of `MeasureTheory.IsMomentDeterminateOn`. -/
lemma isMomentDeterminateOn_def (s : Set ℝ) (μ : Measure ℝ) :
    IsMomentDeterminateOn s μ =
      (IsFiniteMeasure μ ∧ μ sᶜ = 0 ∧ (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
        ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν sᶜ = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
          (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ) := rfl

theorem isMomentDeterminateOn_iff {s : Set ℝ} {μ : Measure ℝ} :
    IsMomentDeterminateOn s μ ↔
      IsFiniteMeasure μ ∧ μ sᶜ = 0 ∧ (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
        ∀ ν : Measure ℝ, IsFiniteMeasure ν → ν sᶜ = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
          (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ := Iff.rfl

theorem IsMomentDeterminateOn.isFiniteMeasure {s : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) : IsFiniteMeasure μ := hμ.1

theorem IsMomentDeterminateOn.measure_compl_eq_zero {s : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) : μ sᶜ = 0 := hμ.2.1

theorem IsMomentDeterminateOn.integrable_pow {s : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ := hμ.2.2.1 k

theorem IsMomentDeterminateOn.eq_of_forall_integral_pow_eq {s : Set ℝ} {μ ν : Measure ℝ}
    (hμ : IsMomentDeterminateOn s μ) [IsFiniteMeasure ν] (hνs : ν sᶜ = 0)
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) : ν = μ :=
  hμ.2.2.2 ν ‹IsFiniteMeasure ν› hνs hν_int hmom

/-- Moment determinacy transfers to any smaller support set carrying full $\mu$-measure. -/
theorem IsMomentDeterminateOn.mono {s t : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminateOn t μ) (hst : s ⊆ t) (hμs : μ sᶜ = 0) :
    IsMomentDeterminateOn s μ := by
  refine ⟨hμ.1, hμs, hμ.2.2.1, fun ν hνfin hνs hν_int hmom ↦ ?_⟩
  exact hμ.2.2.2 ν hνfin (measure_mono_null (compl_subset_compl.mpr hst) hνs) hν_int hmom

/-- For a probability measure $\mu$ supported on $s$ with all polynomial moments integrable,
uniqueness among probability measures supported on $s$ implies `IsMomentDeterminateOn s μ`. -/
theorem IsMomentDeterminateOn.of_probabilityMeasure {s : Set ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμs : μ sᶜ = 0)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (huniq : ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν sᶜ = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
      (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ) :
    IsMomentDeterminateOn s μ := by
  refine ⟨inferInstance, hμs, hμ_int, fun ν hνfin hνs hν_int hmom ↦ ?_⟩
  have h0 := hmom 0
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
    ENNReal.toReal_one] at h0
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), h0, ENNReal.ofReal_one]⟩
  exact huniq ν hν_prob hνs hν_int hmom

/-- A Borel measure $\mu$ on $\mathbb{R}$ is *moment-determinate* (Hamburger determinate) if it is
moment-determinate on `Set.univ`. -/
@[expose] def IsMomentDeterminate (μ : Measure ℝ) : Prop :=
  IsMomentDeterminateOn Set.univ μ

/-- Definitional unfolding of `MeasureTheory.IsMomentDeterminate`. -/
lemma isMomentDeterminate_def (μ : Measure ℝ) :
    IsMomentDeterminate μ = IsMomentDeterminateOn Set.univ μ := rfl

theorem isMomentDeterminate_iff {μ : Measure ℝ} :
    IsMomentDeterminate μ ↔
      IsFiniteMeasure μ ∧ (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
        ∀ ν : Measure ℝ, IsFiniteMeasure ν →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν) →
          (∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) → ν = μ := by
  simp [IsMomentDeterminate, isMomentDeterminateOn_iff]

theorem isMomentDeterminate_iff_isMomentDeterminateOn_univ {μ : Measure ℝ} :
    IsMomentDeterminate μ ↔ IsMomentDeterminateOn Set.univ μ := Iff.rfl

theorem IsMomentDeterminate.isFiniteMeasure {μ : Measure ℝ} (hμ : IsMomentDeterminate μ) :
    IsFiniteMeasure μ := (isMomentDeterminate_iff.mp hμ).1

theorem IsMomentDeterminate.integrable_pow {μ : Measure ℝ} (hμ : IsMomentDeterminate μ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) μ := (isMomentDeterminate_iff.mp hμ).2.1 k

theorem IsMomentDeterminate.eq_of_forall_integral_pow_eq {μ ν : Measure ℝ}
    (hμ : IsMomentDeterminate μ) [IsFiniteMeasure ν]
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) : ν = μ :=
  (isMomentDeterminate_iff.mp hμ).2.2 ν ‹IsFiniteMeasure ν› hν_int hmom

theorem IsMomentDeterminate.isMomentDeterminateOn {s : Set ℝ} {μ : Measure ℝ}
    (hμ : IsMomentDeterminate μ) (hμs : μ sᶜ = 0) : IsMomentDeterminateOn s μ :=
  (isMomentDeterminate_iff_isMomentDeterminateOn_univ.mp hμ).mono (subset_univ s) hμs

/-- Every Dirac probability measure `Measure.dirac a` on $\mathbb{R}$ is moment-determinate. -/
theorem isMomentDeterminate_dirac (a : ℝ) : IsMomentDeterminate (Measure.dirac a) := by
  refine isMomentDeterminate_iff_isMomentDeterminateOn_univ.mpr <|
    IsMomentDeterminateOn.of_probabilityMeasure (by simp)
      (fun k ↦ integrable_dirac (by simp)) (fun ν hνprob _ hν_int hmom ↦ ?_)
  have hmom_a (k : ℕ) : ∫ x, x ^ k ∂ν = a ^ k := by
    simpa [integral_dirac] using hmom k
  have h1_int : Integrable (fun x : ℝ ↦ x) ν := by simpa only [pow_one] using hν_int 1
  have hfun : (fun x : ℝ ↦ (x - a) ^ 2) =
      fun x : ℝ ↦ (x ^ 2 - (2 * a) * x) + a ^ 2 := by ext x; ring
  have hsub_int : Integrable (fun x : ℝ ↦ x ^ 2 - (2 * a) * x) ν :=
    (hν_int 2).sub (h1_int.const_mul (2 * a))
  have hsq_int : Integrable (fun x : ℝ ↦ (x - a) ^ 2) ν := by
    rw [hfun]
    exact hsub_int.add (integrable_const (a ^ 2))
  have hsq_zero : ∫ x : ℝ, (x - a) ^ 2 ∂ν = 0 := by
    rw [hfun, integral_add hsub_int (integrable_const _),
      integral_sub (hν_int 2) (h1_int.const_mul (2 * a)), integral_const_mul,
      integral_const, smul_eq_mul, probReal_univ, one_mul, hmom_a 2,
      show ∫ x : ℝ, x ∂ν = a ^ 1 by simpa only [pow_one] using hmom_a 1]
    ring
  have hae : ∀ᵐ x ∂ν, x = a := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (x - a)) hsq_int).mp hsq_zero
    filter_upwards [h0] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  ext t ht
  by_cases hat : a ∈ t
  · rw [Measure.dirac_apply' _ ht, Set.indicator_of_mem hat, Pi.one_apply]
    have hsub : tᶜ ⊆ {x : ℝ | x ≠ a} := fun x hxt hxa ↦ hxt (hxa ▸ hat)
    have htc : ν tᶜ = 0 := measure_mono_null hsub (ae_iff.mp hae)
    have hadd := measure_add_measure_compl (μ := ν) ht
    rw [htc, add_zero, measure_univ] at hadd
    exact hadd
  · rw [Measure.dirac_apply' _ ht, Set.indicator_of_notMem hat]
    refine measure_mono_null (t := {x : ℝ | x ≠ a}) (fun x hxt hxa ↦ hat ?_) (ae_iff.mp hae)
    exact hxa ▸ hxt

/-- The Dirac probability measure at $1$ is moment-determinate on $\mathbb{R}$. -/
theorem isMomentDeterminate_dirac_one : IsMomentDeterminate (Measure.dirac (1 : ℝ)) :=
  isMomentDeterminate_dirac 1

/-- The Dirac probability measure at $1$ is moment-determinate on $[0, \infty)$. -/
theorem isMomentDeterminateOn_Ici_dirac_one :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ)) (Measure.dirac (1 : ℝ)) :=
  isMomentDeterminate_dirac_one.isMomentDeterminateOn (by
    rw [Measure.dirac_apply' _ isClosed_Ici.isOpen_compl.measurableSet]
    simp)

/-- There exists a Borel probability measure on $\mathbb{R}$ with all polynomial moments
integrable that is not moment-determinate (realized by the standard log-normal law via
Heyde's perturbation). -/
theorem exists_isProbabilityMeasure_not_isMomentDeterminate :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧ ¬ IsMomentDeterminate μ := by
  obtain ⟨μ₁, μ₂, hprob₁, hprob₂, hne, hrep₁, hrep₂⟩ :=
    ProbabilityTheory.exists_ne_probabilityMeasure_representsHamburgerMoment_exp_sq_div_two
  refine ⟨μ₁, hprob₁, fun k ↦ hrep₁.integrable_pow k, fun hdet ↦ hne ?_⟩
  exact (hdet.eq_of_forall_integral_pow_eq (fun k ↦ hrep₂.integrable_pow k) fun k ↦
    (hrep₂.integral_pow_eq k).trans (hrep₁.integral_pow_eq k).symm).symm

/-- There exists a Borel probability measure supported on $[0, \infty)$ with all polynomial
moments integrable that is not moment-determinate on $[0, \infty)$ (realized by the standard
log-normal law). -/
theorem exists_isProbabilityMeasure_not_isMomentDeterminateOn_Ici :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Set.Iio 0) = 0 ∧
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ) ∧
      ¬ IsMomentDeterminateOn (Set.Ici (0 : ℝ)) μ := by
  let μ₁ : Measure ℝ := TauCeti.Probability.logNormalMomentPerturbation 0
  let μ₂ : Measure ℝ := TauCeti.Probability.logNormalMomentPerturbation (1 / 2)
  have h0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hhalf : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hprob₁ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation h0
  have hprob₂ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation hhalf
  have hsupp (ε : ℝ) : TauCeti.Probability.logNormalMomentPerturbation ε (Set.Iio 0) = 0 := by
    rw [TauCeti.Probability.logNormalMomentPerturbation_eq_withDensity_logNormal]
    exact withDensity_absolutelyContinuous _ _
      (measure_mono_null Iio_subset_Iic_self (TauCeti.Probability.logNormalMeasure_Iic_zero 0 1))
  refine ⟨μ₁, hprob₁, hsupp 0,
    fun k ↦ TauCeti.Probability.integrable_pow_logNormalMomentPerturbation h0 k,
    fun hdet ↦ ?_⟩
  have heq : μ₂ = μ₁ := hdet.eq_of_forall_integral_pow_eq
    (by simpa only [compl_Ici] using hsupp (1 / 2))
    (fun k ↦ TauCeti.Probability.integrable_pow_logNormalMomentPerturbation hhalf k)
    (fun k ↦ (TauCeti.Probability.integral_pow_logNormalMomentPerturbation hhalf k).trans
      (TauCeti.Probability.integral_pow_logNormalMomentPerturbation h0 k).symm)
  have hinj := TauCeti.Probability.injOn_logNormalMomentPerturbation
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1) (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) heq
  norm_num at hinj

end MomentDeterminacy

/-! ## Section 2: Univariate Carleman Determinacy (Hamburger and Stieltjes) -/

section CarlemanDeterminacy

private lemma mvPolynomial_unit_eval_eq (p : MvPolynomial Unit ℝ) (x : ℝ) :
    MvPolynomial.eval (fun _ : Unit ↦ x) p =
      (MvPolynomial.aeval (fun _ : Unit ↦ (Polynomial.X : Polynomial ℝ)) p).eval x := by
  have hcomp := MvPolynomial.comp_aeval_apply (f := fun _ : Unit ↦ (Polynomial.X : Polynomial ℝ))
    (φ := Polynomial.aeval x) p
  simpa [MvPolynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    hcomp.symm

private lemma integrable_mvPolynomial_eval_const {ρ : Measure ℝ}
    (hρ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (p : MvPolynomial Unit ℝ) :
    Integrable (fun x : ℝ ↦ MvPolynomial.eval (fun _ : Unit ↦ x) p) ρ := by
  simp_rw [mvPolynomial_unit_eval_eq, Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun k _ ↦ (hρ_int k).const_mul _

private lemma integral_mvPolynomial_eval_const_eq {μ ν : Measure ℝ}
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hν_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν)
    (hmom : ∀ k : ℕ, ∫ x, x ^ k ∂ν = ∫ x, x ^ k ∂μ) (p : MvPolynomial Unit ℝ) :
    ∫ x : ℝ, MvPolynomial.eval (fun _ : Unit ↦ x) p ∂ν =
      ∫ x : ℝ, MvPolynomial.eval (fun _ : Unit ↦ x) p ∂μ := by
  simp_rw [mvPolynomial_unit_eval_eq, Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ fun k _ ↦ (hν_int k).const_mul _,
    integral_finsetSum _ fun k _ ↦ (hμ_int k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, integral_const_mul, hmom k]

/-- **Univariate Carleman's theorem (Hamburger moment problem on $\mathbb{R}$)**: if $\mu$ is a
finite Borel measure on $\mathbb{R}$ with all polynomial moments integrable and
`ProbabilityTheory.SatisfiesCarlemanSeries (fun n ↦ Real.sqrt (∫ x, x ^ (2 * n) ∂μ))`, then $\mu$
is moment-determinate on $\mathbb{R}$. -/
theorem isMomentDeterminate_of_carleman {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hcarl : ProbabilityTheory.SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂μ))) :
    IsMomentDeterminate μ := by
  rw [isMomentDeterminate_iff]
  refine ⟨‹IsFiniteMeasure μ›, hμ_int, fun ν hνfin hν_int hmom ↦ ?_⟩
  let e : ℝ ≃ₜ (Unit → ℝ) := (Homeomorph.funUnique Unit ℝ).symm
  have he_apply (x : ℝ) : e x = fun _ : Unit ↦ x := rfl
  let L : MvPolynomial Unit ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ ∫ x : ℝ, MvPolynomial.eval (fun _ : Unit ↦ x) p ∂μ
      map_add' := fun p q ↦ by
        simp only [map_add]
        exact integral_add (integrable_mvPolynomial_eval_const hμ_int p)
          (integrable_mvPolynomial_eval_const hμ_int q)
      map_smul' := fun c p ↦ by
        simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, RingHom.id_apply,
          smul_eq_mul]
        exact integral_const_mul c _ }
  have hL_nonneg : ∀ q ∈ AddSubmonoid.sumSq (MvPolynomial Unit ℝ), 0 ≤ L q := fun q hq ↦
    integral_nonneg fun x ↦
      MvPolynomial.isSumSq_eval_nonneg (AddSubmonoid.mem_sumSq.mp hq) (fun _ ↦ x)
  have hL_carl : ∀ i : Unit, ProbabilityTheory.SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (L ((MvPolynomial.X i) ^ (2 * n)))) := fun i ↦ by
    simpa [L] using hcarl
  obtain ⟨_, _, huniq⟩ :=
    ProbabilityTheory.existsUnique_isMvMomentMeasure_of_satisfiesCarlemanSeries
      (Q := AddSubmonoid.sumSq (MvPolynomial Unit ℝ))
      AddSubmonoid.isQuadraticModule_sumSq hL_nonneg hL_carl
  have hK_univ :
      MvPolynomial.basicClosedSet
        (AddSubmonoid.sumSq (MvPolynomial Unit ℝ) : Set (MvPolynomial Unit ℝ)) = Set.univ := by
    ext x
    simp only [MvPolynomial.mem_basicClosedSet_iff, mem_univ, iff_true]
    intro p hp
    exact MvPolynomial.isSumSq_eval_nonneg (AddSubmonoid.mem_sumSq.mp hp) x
  have hmap_rep : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) →
      (∀ k : ℕ, ∫ x, x ^ k ∂ρ = ∫ x, x ^ k ∂μ) →
      ProbabilityTheory.IsMvMomentMeasure L
        (MvPolynomial.basicClosedSet
          (AddSubmonoid.sumSq (MvPolynomial Unit ℝ) : Set (MvPolynomial Unit ℝ)))
        (ρ.map e) := fun ρ _ hρ_int hρ_mom ↦ by
    have hfin_map : IsFiniteMeasure (ρ.map e) := Measure.isFiniteMeasure_map ρ e
    rw [ProbabilityTheory.isMvMomentMeasure_iff, hK_univ, compl_univ]
    refine ⟨inferInstance, inferInstance, hfin_map, by simp, fun p ↦ ?_⟩
    have hint_map : Integrable (fun y : Unit → ℝ ↦ MvPolynomial.eval y p) (ρ.map e) :=
      (integrable_map_measure p.continuous_eval.aestronglyMeasurable
        e.continuous.aemeasurable).mpr (integrable_mvPolynomial_eval_const hρ_int p)
    refine ⟨hint_map, ?_⟩
    rw [integral_map e.continuous.aemeasurable p.continuous_eval.aestronglyMeasurable]
    exact (integral_mvPolynomial_eval_const_eq hμ_int hρ_int hρ_mom p).symm
  have hμ_map := hmap_rep μ hμ_int fun _ ↦ rfl
  have hν_map := hmap_rep ν hν_int hmom
  have heq_map : ν.map e = μ.map e := (huniq _ hν_map).trans (huniq _ hμ_map).symm
  calc ν = (ν.map e).map e.symm := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]; simp
    _ = (μ.map e).map e.symm := by rw [heq_map]
    _ = μ := by
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]; simp

/-- **Hamburger Carleman determinacy via divergent inverse-root series**: if $\mu$ is a finite
Borel measure on $\mathbb{R}$ with all polynomial moments integrable and
$\sum_{n=1}^\infty (\int x^{2n} \, d\mu)^{-1/(2n)} = \infty$, then $\mu$ is moment-determinate. -/
theorem isMomentDeterminate_of_not_summable_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hdiv : ¬ Summable (fun n : ℕ ↦
      (∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ) ^ (-(1 : ℝ) / (2 * ((n : ℝ) + 1))))) :
    IsMomentDeterminate μ := by
  refine isMomentDeterminate_of_carleman hμ_int (Or.inr ?_)
  have hterm : (fun n : ℕ ↦
      (Real.sqrt (∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ (∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ) ^ (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
    ext n
    have hnn : 0 ≤ ∫ x : ℝ, x ^ (2 * (n + 1)) ∂μ :=
      integral_nonneg fun x ↦ (even_two_mul (n + 1)).pow_nonneg x
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1
    field_simp
  rwa [hterm]

/-- Square-root symmetrization of a measure on $[0, \infty)$:
$\mu_{\mathrm{sym}} = \tfrac{1}{2}(\mu \circ \sqrt{\cdot}^{-1} +
\mu \circ (-\sqrt{\cdot})^{-1})$. -/
private noncomputable def symSqrtMeasure (ρ : Measure ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • (ρ.map Real.sqrt + ρ.map (fun x : ℝ ↦ -Real.sqrt x))

private lemma ae_nonneg_of_measure_Iio_zero {ρ : Measure ℝ} (hρ_supp : ρ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂ρ, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp [not_le]
  rw [hset]
  exact hρ_supp

private lemma continuous_neg_sqrt : Continuous (fun x : ℝ ↦ -Real.sqrt x) :=
  continuous_neg.comp Real.continuous_sqrt

private lemma isFiniteMeasure_symSqrtMeasure (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (symSqrtMeasure ρ) := by
  refine ⟨?_⟩
  simp only [symSqrtMeasure, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
    Measure.map_apply continuous_neg_sqrt.measurable MeasurableSet.univ, preimage_univ]
  exact ENNReal.mul_lt_top (by simp)
    (ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, measure_lt_top _ _⟩)

private lemma integrable_sqrt_pow {ρ : Measure ℝ} (hρ_supp : ρ (Set.Iio 0) = 0)
    (hρ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (Real.sqrt x) ^ n) ρ := by
  have hae : ∀ᵐ x ∂ρ, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hρ_supp
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine (hρ_int k).congr ?_
    filter_upwards [hae] with x hx
    rw [pow_mul, Real.sq_sqrt hx]
  · refine ((hρ_int k).add (hρ_int (k + 1))).mono'
      (Real.continuous_sqrt.pow _).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg x) _),
      pow_succ, pow_mul, Real.sq_sqrt hx]
    have hsqrt_le : Real.sqrt x ≤ 1 + x := by
      nlinarith [sq_nonneg (Real.sqrt x - 1), Real.sq_sqrt hx]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hx k)
    simpa [mul_add, pow_succ] using hmul

private lemma integrable_pow_map_sqrt_pair {ρ : Measure ℝ} (hρ_supp : ρ (Set.Iio 0) = 0)
    (hρ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (n : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ n) (ρ.map Real.sqrt) ∧
      Integrable (fun y : ℝ ↦ y ^ n) (ρ.map (fun x : ℝ ↦ -Real.sqrt x)) := by
  refine ⟨(integrable_map_measure (continuous_pow n).aestronglyMeasurable
      Real.continuous_sqrt.aemeasurable).mpr (integrable_sqrt_pow hρ_supp hρ_int n),
    (integrable_map_measure (continuous_pow n).aestronglyMeasurable
      continuous_neg_sqrt.aemeasurable).mpr ?_⟩
  have hfun : ((fun y : ℝ ↦ y ^ n) ∘ fun x : ℝ ↦ -Real.sqrt x) =
      fun x : ℝ ↦ (-1 : ℝ) ^ n * (Real.sqrt x) ^ n := by
    ext x; simp only [Function.comp_apply]; rw [neg_eq_neg_one_mul, mul_pow]
  rw [hfun]
  exact (integrable_sqrt_pow hρ_supp hρ_int n).const_mul ((-1 : ℝ) ^ n)

private lemma integrable_pow_symSqrtMeasure {ρ : Measure ℝ} (hρ_supp : ρ (Set.Iio 0) = 0)
    (hρ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (n : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ n) (symSqrtMeasure ρ) := by
  obtain ⟨hpos, hneg⟩ := integrable_pow_map_sqrt_pair hρ_supp hρ_int n
  exact (hpos.add_measure hneg).smul_measure (by simp)

private lemma integral_pow_even_symSqrtMeasure {ρ : Measure ℝ} (hρ_supp : ρ (Set.Iio 0) = 0)
    (hρ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k) ∂(symSqrtMeasure ρ) = ∫ x : ℝ, x ^ k ∂ρ := by
  obtain ⟨hpos, hneg⟩ := integrable_pow_map_sqrt_pair hρ_supp hρ_int (2 * k)
  have hae : ∀ᵐ x ∂ρ, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hρ_supp
  rw [symSqrtMeasure, integral_smul_measure, integral_add_measure hpos hneg,
    integral_map Real.continuous_sqrt.aemeasurable (continuous_pow _).aestronglyMeasurable,
    integral_map continuous_neg_sqrt.aemeasurable (continuous_pow _).aestronglyMeasurable]
  have heq1 : ∫ x : ℝ, (Real.sqrt x) ^ (2 * k) ∂ρ = ∫ x : ℝ, x ^ k ∂ρ :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [pow_mul, Real.sq_sqrt hx])
  have heq2 : ∫ x : ℝ, (-Real.sqrt x) ^ (2 * k) ∂ρ = ∫ x : ℝ, x ^ k ∂ρ :=
    integral_congr_ae (hae.mono fun x hx ↦ by
      dsimp only; rw [(even_two_mul k).neg_pow, pow_mul, Real.sq_sqrt hx])
  rw [heq1, heq2, smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  ring

private lemma integral_pow_odd_symSqrtMeasure {ρ : Measure ℝ} (hρ_supp : ρ (Set.Iio 0) = 0)
    (hρ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ρ) (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k + 1) ∂(symSqrtMeasure ρ) = 0 := by
  obtain ⟨hpos, hneg⟩ := integrable_pow_map_sqrt_pair hρ_supp hρ_int (2 * k + 1)
  rw [symSqrtMeasure, integral_smul_measure, integral_add_measure hpos hneg,
    integral_map Real.continuous_sqrt.aemeasurable (continuous_pow _).aestronglyMeasurable,
    integral_map continuous_neg_sqrt.aemeasurable (continuous_pow _).aestronglyMeasurable]
  have hneg_eq : ∫ x : ℝ, (-Real.sqrt x) ^ (2 * k + 1) ∂ρ =
      -∫ x : ℝ, (Real.sqrt x) ^ (2 * k + 1) ∂ρ := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (odd_two_mul_add_one k).neg_pow (Real.sqrt x))
  rw [hneg_eq, add_neg_cancel, smul_zero]

private lemma map_sq_symSqrtMeasure {ρ : Measure ℝ} (hρ_supp : ρ (Set.Iio 0) = 0) :
    (symSqrtMeasure ρ).map (fun y : ℝ ↦ y ^ 2) = ρ := by
  have hae : ∀ᵐ x ∂ρ, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hρ_supp
  have hsq_meas : Measurable (fun y : ℝ ↦ y ^ 2) := (continuous_pow 2).measurable
  rw [symSqrtMeasure, Measure.map_smul, Measure.map_add _ _ hsq_meas,
    Measure.map_map hsq_meas Real.continuous_sqrt.measurable,
    Measure.map_map hsq_meas continuous_neg_sqrt.measurable]
  · have h1 : ρ.map ((fun y : ℝ ↦ y ^ 2) ∘ Real.sqrt) = ρ :=
      (Measure.map_congr (hae.mono fun x hx ↦ by
        simp only [Function.comp_apply, id_eq]; exact Real.sq_sqrt hx)).trans Measure.map_id
    have h2 : ρ.map ((fun y : ℝ ↦ y ^ 2) ∘ fun x : ℝ ↦ -Real.sqrt x) = ρ :=
      (Measure.map_congr (hae.mono fun x hx ↦ by
        simp only [Function.comp_apply, id_eq, neg_sq]; exact Real.sq_sqrt hx)).trans Measure.map_id
    rw [h1, h2]
    ext t _
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      one_div]
    rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp),
      one_mul]
  · exact hsq_meas.aemeasurable

/-- **Univariate Carleman's theorem (Stieltjes moment problem on $[0, \infty)$)**: if $\mu$ is a
finite Borel measure on $\mathbb{R}$ with $\mu((-\infty, 0)) = 0$, all polynomial moments
integrable, and
`ProbabilityTheory.SatisfiesCarlemanSeries (fun k ↦ Real.sqrt (∫ x, x ^ k ∂μ))`, then $\mu$ is
moment-determinate on `Set.Ici 0`. -/
theorem isMomentDeterminateOn_Ici_of_stieltjesCarleman {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_supp : μ (Set.Iio 0) = 0)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hcarl : ProbabilityTheory.SatisfiesCarlemanSeries
      (fun k : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ k ∂μ))) :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ)) μ := by
  have : IsFiniteMeasure (symSqrtMeasure μ) := isFiniteMeasure_symSqrtMeasure μ
  have hsym_det : IsMomentDeterminate (symSqrtMeasure μ) := by
    refine isMomentDeterminate_of_carleman (integrable_pow_symSqrtMeasure hμ_supp hμ_int) ?_
    simpa only [integral_pow_even_symSqrtMeasure hμ_supp hμ_int] using hcarl
  refine ⟨‹IsFiniteMeasure μ›, by simpa only [compl_Ici] using hμ_supp, hμ_int,
    fun ν hνfin hν_supp hν_int hmom ↦ ?_⟩
  have hν_Iio : ν (Set.Iio 0) = 0 := by simpa only [compl_Ici] using hν_supp
  have : IsFiniteMeasure (symSqrtMeasure ν) := isFiniteMeasure_symSqrtMeasure ν
  have hsym_eq : symSqrtMeasure ν = symSqrtMeasure μ := by
    refine hsym_det.eq_of_forall_integral_pow_eq
      (integrable_pow_symSqrtMeasure hν_Iio hν_int) fun n ↦ ?_
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [integral_pow_even_symSqrtMeasure hν_Iio hν_int,
        integral_pow_even_symSqrtMeasure hμ_supp hμ_int, hmom k]
    · rw [integral_pow_odd_symSqrtMeasure hν_Iio hν_int,
        integral_pow_odd_symSqrtMeasure hμ_supp hμ_int]
  calc ν = (symSqrtMeasure ν).map (fun y : ℝ ↦ y ^ 2) := (map_sq_symSqrtMeasure hν_Iio).symm
    _ = (symSqrtMeasure μ).map (fun y : ℝ ↦ y ^ 2) := by rw [hsym_eq]
    _ = μ := map_sq_symSqrtMeasure hμ_supp

/-- **Stieltjes Carleman determinacy via divergent $m_k^{-1/(2k)}$ series**: if $\mu$ is a finite
Borel measure on $\mathbb{R}$ with $\mu((-\infty, 0)) = 0$, all polynomial moments integrable, and
$\sum_{k=1}^\infty (\int x^k \, d\mu)^{-1/(2k)} = \infty$, then $\mu$ is moment-determinate on
`Set.Ici 0`. -/
theorem isMomentDeterminateOn_Ici_of_not_summable_rpow {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ_supp : μ (Set.Iio 0) = 0)
    (hμ_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hdiv : ¬ Summable (fun k : ℕ ↦
      (∫ x : ℝ, x ^ (k + 1) ∂μ) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))))) :
    IsMomentDeterminateOn (Set.Ici (0 : ℝ)) μ := by
  refine isMomentDeterminateOn_Ici_of_stieltjesCarleman hμ_supp hμ_int (Or.inr ?_)
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hμ_supp
  have hterm : (fun k : ℕ ↦
      (Real.sqrt (∫ x : ℝ, x ^ (k + 1) ∂μ)) ^ (-(1 : ℝ) / ((k : ℝ) + 1))) =
      fun k : ℕ ↦ (∫ x : ℝ, x ^ (k + 1) ∂μ) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))) := by
    ext k
    have hnn : 0 ≤ ∫ x : ℝ, x ^ (k + 1) ∂μ :=
      integral_nonneg_of_ae (hae.mono fun x hx ↦ pow_nonneg hx (k + 1))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1
    field_simp
  rwa [hterm]

end CarlemanDeterminacy

/-! ## Section 3: General Method of Moments for Weak Convergence -/

namespace ProbabilityMeasure

section GeneralMethodOfMoments

/-- Tightness of a family of probability measures on $\mathbb{R}$ with uniformly bounded second
moments, via Markov's inequality on $[-R, R]^c$. -/
private lemma isTightMeasureSet_of_integral_sq_le {S : Set (ProbabilityMeasure ℝ)} {C : ℝ}
    (hC : ∀ ν ∈ S, Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) ≤ C) :
    IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let M : ℝ := max 1 ((|C| + 1) / ε.toReal)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R : ℝ := Real.sqrt M
  have hR_sq : R ^ 2 = M := Real.sq_sqrt hM_pos.le
  refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
  rintro _ ⟨ν, hνS, rfl⟩
  obtain ⟨hν_int, hν_le⟩ := hC ν hνS
  have hmeas : MeasurableSet (Set.Icc (-R) R)ᶜ := isClosed_Icc.isOpen_compl.measurableSet
  have hmarkov : M * (ν : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤ C := by
    calc M * (ν : Measure ℝ).real (Set.Icc (-R) R)ᶜ
      _ = ∫ _ in (Set.Icc (-R) R)ᶜ, M ∂(ν : Measure ℝ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in (Set.Icc (-R) R)ᶜ, x ^ 2 ∂(ν : Measure ℝ) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hν_int.integrableOn hmeas fun x hx ↦ ?_
          have hgt : R < |x| := by
            rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with hlt | hgt
            · exact lt_of_lt_of_le (lt_neg.mp hlt) (neg_le_abs x)
            · exact lt_of_lt_of_le hgt (le_abs_self x)
          rw [← hR_sq, ← sq_abs x]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg M) hgt.le 2
      _ ≤ ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) :=
          setIntegral_le_integral hν_int (ae_of_all _ fun x ↦ sq_nonneg x)
      _ ≤ C := hν_le
  have hreal_le : (ν : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤ ε.toReal := by
    have h1 : (ν : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤ C / M := (le_div_iff₀' hM_pos).mpr hmarkov
    have h2 : C / M ≤ (|C| + 1) / M :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self C]) hM_pos.le
    have h3 : (|C| + 1) / M ≤ ε.toReal := by
      rw [div_le_iff₀ hM_pos]
      have hM_ge := (div_le_iff₀ hε_pos).mp (le_max_right 1 ((|C| + 1) / ε.toReal))
      linarith
    exact h1.trans (h2.trans h3)
  calc (ν : Measure ℝ) (Set.Icc (-R) R)ᶜ
    _ = ENNReal.ofReal ((ν : Measure ℝ).real (Set.Icc (-R) R)ᶜ) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hreal_le
    _ = ε := ENNReal.ofReal_toReal hε_top

/-- Closed support is preserved under weak convergence along any nontrivial filter. -/
private lemma measure_compl_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {s : Set ℝ} (hs : IsClosed s) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (htend : Tendsto μs l (𝓝 ν)) (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0) :
    (ν : Measure ℝ) sᶜ = 0 := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend hs.isOpen_compl
  have hzero : Tendsto (fun i ↦ (μs i : Measure ℝ) sᶜ) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hsupp.mono fun i hi ↦ hi.symm)
  rw [hzero.liminf_eq] at hport
  exact nonpos_iff_eq_zero.mp hport

/-- Clamped bounded continuous truncation $x \mapsto \max(-r, \min(r, x^k))$. -/
private noncomputable def clampPowBCF (k : ℕ) (r : ℝ) (hr : 0 < r) : ℝ →ᵇ ℝ :=
  ⟨⟨fun x ↦ max (-r) (min r (x ^ k)),
    continuous_const.max (continuous_const.min (continuous_pow k))⟩,
    ⟨2 * r, fun x y ↦ by
      have hbd (z : ℝ) : |max (-r) (min r (z ^ k))| ≤ r := by
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])⟩⟩

private lemma abs_clampPowBCF_le (k : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |clampPowBCF k r hr x| ≤ |x ^ k| := by
  change |max (-r) (min r (x ^ k))| ≤ |x ^ k|
  rcases le_total (x ^ k) (-r) with hlo | hge
  · have hmin : min r (x ^ k) = x ^ k := min_eq_right (by linarith)
    rw [hmin, max_eq_left hlo, abs_neg, abs_of_pos hr, abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total (x ^ k) r with hmid | hhi
    · rw [min_eq_right hmid, max_eq_right hge]
    · rw [min_eq_left hhi, max_eq_right (by linarith), abs_of_pos hr,
        abs_of_nonneg (by linarith)]
      exact hhi

private lemma abs_sub_clampPowBCF_le (k : ℕ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |x ^ k - clampPowBCF k r hr x| ≤ x ^ (2 * k) / r := by
  change |x ^ k - max (-r) (min r (x ^ k))| ≤ x ^ (2 * k) / r
  have hsq : x ^ (2 * k) = (x ^ k) ^ 2 := by rw [mul_comm, pow_mul]
  rw [hsq]
  rcases le_total (x ^ k) (-r) with hlo | hge
  · have hmin : min r (x ^ k) = x ^ k := min_eq_right (by linarith)
    rw [hmin, max_eq_left hlo, sub_neg_eq_add, abs_of_nonpos (by linarith), le_div_iff₀ hr]
    nlinarith
  · rcases le_total (x ^ k) r with hmid | hhi
    · rw [min_eq_right hmid, max_eq_right hge, sub_self, abs_zero]
      exact div_nonneg (sq_nonneg _) hr.le
    · rw [min_eq_left hhi, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        le_div_iff₀ hr]
      nlinarith

/-- Weak limits inherit integrability and exact values of all polynomial moments when all moments
converge along a nontrivial filter. -/
private lemma integrable_and_integral_pow_eq_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (htend : Tendsto μs l (𝓝 ν))
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k))) :
    ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x, x ^ k ∂(ν : Measure ℝ) = m k := by
  have hν_even (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ (2 * k)) (ν : Measure ℝ) := by
    let g (R : ℕ) : ℝ →ᵇ ℝ :=
      ⟨⟨fun x ↦ min (R : ℝ) (x ^ (2 * k)), continuous_const.min (continuous_pow _)⟩,
        ⟨2 * (R : ℝ), fun x y ↦ by
          have hbd (z : ℝ) : |min (R : ℝ) (z ^ (2 * k))| ≤ (R : ℝ) := by
            rw [abs_of_nonneg (le_min (Nat.cast_nonneg R) ((even_two_mul k).pow_nonneg z))]
            exact min_le_left _ _
          rw [Real.dist_eq]
          exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])⟩⟩
    have hlint_R (R : ℕ) :
        ∫⁻ x : ℝ, ENNReal.ofReal (g R x) ∂(ν : Measure ℝ) ≤ ENNReal.ofReal (m (2 * k)) := by
      have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (g R)
      have hle : ∫ x, g R x ∂(ν : Measure ℝ) ≤ m (2 * k) := by
        refine le_of_tendsto_of_tendsto hweak (hμs_lim (2 * k)) ?_
        filter_upwards [hμs_int (2 * k)] with i hint
        exact integral_mono ((g R).integrable _) hint fun x ↦ min_le_right _ _
      rw [← ofReal_integral_eq_lintegral_ofReal ((g R).integrable _)
        (ae_of_all _ fun x ↦ le_min (Nat.cast_nonneg R) ((even_two_mul k).pow_nonneg x))]
      exact ENNReal.ofReal_le_ofReal hle
    have hliminf (x : ℝ) : ENNReal.ofReal (x ^ (2 * k)) =
        atTop.liminf fun R : ℕ ↦ ENNReal.ofReal (g R x) := by
      refine (Tendsto.liminf_eq ?_).symm
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (x ^ (2 * k))
      filter_upwards [eventually_ge_atTop N] with R hR
      congr 1
      exact (min_eq_right (hN.trans (Nat.cast_le.mpr hR))).symm
    have hlint_le : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 * k)) ∂(ν : Measure ℝ) ≤
        ENNReal.ofReal (m (2 * k)) :=
      (lintegral_congr hliminf).trans_le
        ((lintegral_liminf_le fun R ↦ (g R).continuous.measurable.ennreal_ofReal).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall hlint_R)))
    refine ⟨(continuous_pow (2 * k)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      show (fun x : ℝ ↦ ‖x ^ (2 * k)‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * k)) from
        funext fun x ↦ Real.eNorm_eq_ofReal ((even_two_mul k).pow_nonneg x)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hν_int (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) := by
    refine ((integrable_const (1 : ℝ)).add (hν_even k)).mono'
      (continuous_pow k).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have hsq : x ^ (2 * k) = (x ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    nlinarith [sq_nonneg (|x ^ k| - 1), sq_abs (x ^ k), hsq]
  intro k
  refine ⟨hν_int k, ?_⟩
  let fR (R : ℕ) : ℝ →ᵇ ℝ := clampPowBCF k ((R : ℝ) + 1) (by positivity)
  have hdiff (R : ℕ) :
      |m k - ∫ x, fR R x ∂(ν : Measure ℝ)| ≤ m (2 * k) / ((R : ℝ) + 1) := by
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (fR R)
    refine le_of_tendsto_of_tendsto ((hμs_lim k).sub hweak).abs
      ((hμs_lim (2 * k)).div_const ((R : ℝ) + 1)) ?_
    filter_upwards [hμs_int k, hμs_int (2 * k)] with i hik hi2k
    rw [← integral_sub hik ((fR R).integrable _)]
    calc |∫ x, (x ^ k - fR R x) ∂(μs i : Measure ℝ)|
      _ ≤ ∫ x, |x ^ k - fR R x| ∂(μs i : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ x, x ^ (2 * k) / ((R : ℝ) + 1) ∂(μs i : Measure ℝ) :=
          integral_mono (hik.sub ((fR R).integrable _)).abs (hi2k.div_const _) fun x ↦
            abs_sub_clampPowBCF_le k (by positivity) x
      _ = (∫ x, x ^ (2 * k) ∂(μs i : Measure ℝ)) / ((R : ℝ) + 1) := integral_div _ _
  have htend_ν : Tendsto (fun R : ℕ ↦ ∫ x, fR R x ∂(ν : Measure ℝ)) atTop
      (𝓝 (∫ x, x ^ k ∂(ν : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |x ^ k|)
      (fun R ↦ (fR R).continuous.aestronglyMeasurable) (hν_int k).abs
      (fun R ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_clampPowBCF_le k (by positivity) x)
      (ae_of_all _ fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge |x ^ k|
    filter_upwards [eventually_ge_atTop N] with R hR
    have hle : |x ^ k| ≤ (R : ℝ) + 1 := hN.trans (by exact_mod_cast (hR.trans (Nat.le_succ R)))
    obtain ⟨h1, h2⟩ := abs_le.mp hle
    change x ^ k = max (-((R : ℝ) + 1)) (min ((R : ℝ) + 1) (x ^ k))
    rw [min_eq_right h2, max_eq_right h1]
  have htend_m : Tendsto (fun R : ℕ ↦ ∫ x, fR R x ∂(ν : Measure ℝ)) atTop (𝓝 (m k)) := by
    have hsub : Tendsto (fun R : ℕ ↦ m k - ∫ x, fR R x ∂(ν : Measure ℝ)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun R ↦ by rw [Real.norm_eq_abs]; exact hdiff R)
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using (tendsto_const_nhds (x := m k)).sub hsub
  exact tendsto_nhds_unique htend_ν htend_m

/-- Eventually bounded second moments produce a compact set containing `μs i` eventually. -/
private lemma exists_isCompact_eventually_mem_of_tendsto_integral_sq
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} {c : ℝ}
    (h2_int : ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ 2) (μs i : Measure ℝ))
    (h2_lim : Tendsto (fun i ↦ ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ)) l (𝓝 c)) :
    ∃ K : Set (ProbabilityMeasure ℝ), IsCompact K ∧ ∀ᶠ i in l, μs i ∈ K := by
  let E : Set ι := {i | Integrable (fun x : ℝ ↦ x ^ 2) (μs i : Measure ℝ) ∧
    ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ) ≤ c + 1}
  have hE : ∀ᶠ i in l, i ∈ E := by
    filter_upwards [h2_int, h2_lim.eventually (gt_mem_nhds (lt_add_one c))] with i hint hbound
    exact ⟨hint, hbound.le⟩
  refine ⟨closure (μs '' E), isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_of_integral_sq_le (C := c + 1) (by rintro _ ⟨i, hi, rfl⟩; exact hi)),
    hE.mono fun i hi ↦ subset_closure ⟨i, hi, rfl⟩⟩

/-- **General Method of Moments (Billingsley's Theorem 30.2 on a closed support set)**: if $s
\subseteq \mathbb{R}$ is closed, $\mu$ is moment-determinate on $s$, and probability measures
$\mu_i$ eventually supported on $s$ have all polynomial moments eventually integrable and
converging to the moments of $\mu$ along a filter $l$, then $\mu_i \to \mu$ weakly along $l$. -/
theorem tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn
    {ι : Type*} {l : Filter ι} {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0)
    (hdet : IsMomentDeterminateOn s (μ : Measure ℝ))
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) := by
  by_cases hl : l = ⊥
  · simp [hl]
  have : NeBot l := ⟨hl⟩
  obtain ⟨K, hK, hK_ev⟩ :=
    exists_isCompact_eventually_mem_of_tendsto_integral_sq (hμs_int 2) (hμs_lim 2)
  refine hK.tendsto_nhds_of_unique_mapClusterPt hK_ev fun ν _ hcl ↦ ?_
  obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hν_supp := measure_compl_eq_zero_of_tendsto hs hU_tend (hμs_supp.filter_mono hU_le)
  have hν_mom := integrable_and_integral_pow_eq_of_tendsto hU_tend
    (fun k ↦ (hμs_int k).filter_mono hU_le) (fun k ↦ (hμs_lim k).mono_left hU_le)
  exact Subtype.ext (hdet.2.2.2 (ν : Measure ℝ) inferInstance hν_supp
    (fun k ↦ (hν_mom k).1) (fun k ↦ (hν_mom k).2))

/-- **General Method of Moments on $\mathbb{R}$**: if $\mu$ is moment-determinate on $\mathbb{R}$,
and probability measures $\mu_i$ have all polynomial moments eventually integrable and converging to
the moments of $\mu$ along a filter $l$, then $\mu_i \to \mu$ weakly along $l$. -/
theorem tendsto_of_tendsto_integral_pow_of_isMomentDeterminate
    {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hdet : IsMomentDeterminate (μ : Measure ℝ))
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) :=
  tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn isClosed_univ
    (Eventually.of_forall fun _ ↦ by simp)
    (isMomentDeterminate_iff_isMomentDeterminateOn_univ.mp hdet) hμs_int hμs_lim

/-- **Existence of a limiting probability measure realizing converging moments**: if $s \subseteq
\mathbb{R}$ is closed and probability measures $\mu_i$ eventually supported on $s$ have all
polynomial moments eventually integrable and converging along a nontrivial filter $l$ to $m(k)$,
then there exists a probability measure $\mu$ supported on $s$ with all moments integrable and
equal to $m(k)$. -/
theorem exists_integral_pow_eq_of_tendsto_integral_pow
    {ι : Type*} {l : Filter ι} [NeBot l] {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k))) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) sᶜ = 0 ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) ∧
        ∫ x, x ^ k ∂(μ : Measure ℝ) = m k := by
  obtain ⟨K, hK, hK_ev⟩ :=
    exists_isCompact_eventually_mem_of_tendsto_integral_sq (hμs_int 2) (hμs_lim 2)
  obtain ⟨μ, -, hcl⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hK_ev)
  obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  exact ⟨μ, measure_compl_eq_zero_of_tendsto hs hU_tend (hμs_supp.filter_mono hU_le),
    integrable_and_integral_pow_eq_of_tendsto hU_tend
      (fun k ↦ (hμs_int k).filter_mono hU_le) (fun k ↦ (hμs_lim k).mono_left hU_le)⟩

/-- **Existence, Stieltjes Carleman determinacy, and weak convergence from converging nonnegative
moments**: if probability measures $\mu_i$ eventually supported on $[0, \infty)$ have moments
converging along a nontrivial filter $l$ to $m(k)$ satisfying Stieltjes' Carleman condition, then
there exists a unique moment-determinate limit probability measure $\mu$ on $[0, \infty)$ realizing
$m$ with $\mu_i \to \mu$ weakly. -/
theorem exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μs : ι → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Iio 0) = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k)))
    (hcarl : ProbabilityTheory.SatisfiesCarlemanSeries (fun k : ℕ ↦ Real.sqrt (m k))) :
    ∃ μ : ProbabilityMeasure ℝ,
      IsMomentDeterminateOn (Set.Ici (0 : ℝ)) (μ : Measure ℝ) ∧
      (∀ k : ℕ, ∫ x, x ^ k ∂(μ : Measure ℝ) = m k) ∧
      Tendsto μs l (𝓝 μ) := by
  obtain ⟨μ, hμ_supp, hμ_mom⟩ := exists_integral_pow_eq_of_tendsto_integral_pow isClosed_Ici
    (by simpa only [compl_Ici] using hμs_supp) hμs_int hμs_lim
  have hμ_Iio : (μ : Measure ℝ) (Set.Iio 0) = 0 := by simpa only [compl_Ici] using hμ_supp
  have hdet : IsMomentDeterminateOn (Set.Ici (0 : ℝ)) (μ : Measure ℝ) :=
    isMomentDeterminateOn_Ici_of_stieltjesCarleman hμ_Iio (fun k ↦ (hμ_mom k).1)
      (by simpa only [fun k ↦ (hμ_mom k).2] using hcarl)
  refine ⟨μ, hdet, fun k ↦ (hμ_mom k).2,
    tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn isClosed_Ici
      (by simpa only [compl_Ici] using hμs_supp) hdet hμs_int
      (fun k ↦ by simpa only [(hμ_mom k).2] using hμs_lim k)⟩

end GeneralMethodOfMoments

/-! ## Section 4: Process-Level Method of Moments on `C(K, LevyProkhorov (ProbabilityMeasure ℝ))` -/

section ProcessLevelMethodOfMoments

/-- **Continuity of a measure-valued curve from continuity of its moments**: if $s \subseteq
\mathbb{R}$ is closed, every $\mu(t)$ is moment-determinate on $s$, and each moment curve
$t \mapsto \int x^k \, d\mu(t)$ is continuous on a topological space $K$, then $\mu$ is continuous
in the weak topology on `ProbabilityMeasure ℝ`. -/
theorem continuous_of_continuous_moments_of_isMomentDeterminateOn
    {K : Type*} [TopologicalSpace K] {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ}
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hcont : ∀ k : ℕ, Continuous (fun t : K ↦ ∫ x, x ^ k ∂(μ t : Measure ℝ))) :
    Continuous μ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  exact tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn hs
    (Eventually.of_forall fun t ↦ (hdet t).measure_compl_eq_zero) (hdet t₀)
    (fun k ↦ Eventually.of_forall fun t ↦ (hdet t).integrable_pow k)
    (fun k ↦ (hcont k).continuousAt)

/-- **Continuity in the Lévy–Prokhorov metric from continuity of moments**: under the hypotheses of
`continuous_of_continuous_moments_of_isMomentDeterminateOn`, the curve
$t \mapsto \mathrm{LevyProkhorov.ofMeasure}(\mu(t))$ is continuous. -/
theorem continuous_levyProkhorov_of_continuous_moments
    {K : Type*} [TopologicalSpace K] {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ}
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hcont : ∀ k : ℕ, Continuous (fun t : K ↦ ∫ x, x ^ k ∂(μ t : Measure ℝ))) :
    Continuous (fun t : K ↦ LevyProkhorov.ofMeasure (μ t)) :=
  LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
    (continuous_of_continuous_moments_of_isMomentDeterminateOn hs hdet hcont)

/-- **Deterministic process-level method of moments on a compact space $K$**: if $s \subseteq
\mathbb{R}$ is closed, each limiting marginal $\mu(t)$ is moment-determinate on $s$ with continuous
moment curves $m(k)$, and the moments of $\mu_i(t)$ converge uniformly on $K$ to $m(k)$ along a
filter $l$, then $\mu$ is continuous and $\mu_i \to \mu$ uniformly on $K$ in the Lévy–Prokhorov
metric. -/
theorem tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → K → ProbabilityMeasure ℝ} {μ : K → ProbabilityMeasure ℝ} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hμs_supp : ∀ᶠ i in l, ∀ t : K, (μs i t : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) (μs i t : Measure ℝ))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂(μ t : Measure ℝ) = m k t)
    (hunif : ∀ k : ℕ,
      TendstoUniformly (fun i t ↦ ∫ x, x ^ k ∂(μs i t : Measure ℝ)) (m k) l) :
    Continuous μ ∧
      TendstoUniformly (fun i t ↦ LevyProkhorov.ofMeasure (μs i t))
        (fun t ↦ LevyProkhorov.ofMeasure (μ t)) l := by
  classical
  have hμ_cont : Continuous μ :=
    continuous_of_continuous_moments_of_isMomentDeterminateOn hs hdet fun k ↦ by
      simpa only [hμ_mom k] using hm_cont k
  refine ⟨hμ_cont, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hnot
  have hfreq : ∃ᶠ i in l,
      ∃ t : K, ε ≤ dist (LevyProkhorov.ofMeasure (μ t)) (LevyProkhorov.ofMeasure (μs i t)) := by
    rw [Filter.Frequently]
    intro hev
    exact hnot (hev.mono fun i hi t ↦ lt_of_not_ge fun hge ↦ hi ⟨t, hge⟩)
  let A : Set ι :=
    {i | ∃ t : K, ε ≤ dist (LevyProkhorov.ofMeasure (μ t)) (LevyProkhorov.ofMeasure (μs i t))}
  have hne : NeBot (l ⊓ 𝓟 A) := by
    rw [Filter.inf_principal_neBot_iff]
    intro B hB
    have hfre := hfreq.and_eventually hB
    rcases hfre.exists with ⟨i, hiA, hiB⟩
    exact ⟨i, hiB, hiA⟩
  obtain ⟨t_def⟩ : Nonempty K := by
    rcases hfreq.exists with ⟨_, t, _⟩
    exact ⟨t⟩
  let tOf : ι → K := fun i ↦ if h : i ∈ A then Classical.choose h else t_def
  obtain ⟨U, hU_le⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 A)
  have hU_l : (U : Filter ι) ≤ l := hU_le.trans inf_le_left
  have hU_A : ∀ᶠ i in (U : Filter ι), i ∈ A :=
    hU_le (Filter.mem_inf_of_right (Filter.mem_principal_self A))
  have hU_ge : ∀ᶠ i in (U : Filter ι),
      ε ≤ dist (LevyProkhorov.ofMeasure (μ (tOf i))) (LevyProkhorov.ofMeasure (μs i (tOf i))) :=
    hU_A.mono fun i hi ↦ by
      simp only [tOf, dite_eq_left hi]
      exact Classical.choose_spec hi
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.ultrafilter_le_nhds (U.map tOf)
    (by simp)
  have ht_tend : Tendsto tOf (U : Filter ι) (𝓝 t₀) := ht₀
  have hmom_U (k : ℕ) :
      Tendsto (fun i ↦ ∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) (U : Filter ι)
        (𝓝 (∫ x, x ^ k ∂(μ t₀ : Measure ℝ))) := by
    rw [hμ_mom k t₀, Metric.tendsto_nhds]
    intro η hη
    have h1 : ∀ᶠ i in (U : Filter ι),
        dist (m k (tOf i)) (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) < η / 2 :=
      ((Metric.tendstoUniformly_iff.mp (hunif k) (η / 2) (half_pos hη)).filter_mono hU_l).mono
        fun i hi ↦ hi (tOf i)
    have h2 : ∀ᶠ i in (U : Filter ι), dist (m k (tOf i)) (m k t₀) < η / 2 :=
      Metric.tendsto_nhds.mp (((hm_cont k).tendsto t₀).comp ht_tend) (η / 2) (half_pos hη)
    filter_upwards [h1, h2] with i hi1 hi2
    calc dist (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) (m k t₀)
      _ ≤ dist (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) (m k (tOf i)) +
            dist (m k (tOf i)) (m k t₀) := dist_triangle _ _ _
      _ = dist (m k (tOf i)) (∫ x, x ^ k ∂(μs i (tOf i) : Measure ℝ)) +
            dist (m k (tOf i)) (m k t₀) := by rw [dist_comm]
      _ < η / 2 + η / 2 := add_lt_add hi1 hi2
      _ = η := add_halves η
  have hweak_U : Tendsto (fun i ↦ μs i (tOf i)) (U : Filter ι) (𝓝 (μ t₀)) :=
    tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn hs
      ((hμs_supp.filter_mono hU_l).mono fun i hi ↦ hi (tOf i))
      (hdet t₀)
      (fun k ↦ ((hμs_int k).filter_mono hU_l).mono fun i hi ↦ hi (tOf i))
      hmom_U
  have hLP_cont : Continuous (fun t : K ↦ LevyProkhorov.ofMeasure (μ t)) :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp hμ_cont
  have hdist_zero :
      Tendsto (fun i ↦ dist (LevyProkhorov.ofMeasure (μ (tOf i)))
        (LevyProkhorov.ofMeasure (μs i (tOf i)))) (U : Filter ι) (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μ (tOf i))) (U : Filter ι)
        (𝓝 (LevyProkhorov.ofMeasure (μ t₀))) := (hLP_cont.tendsto t₀).comp ht_tend
    have h2 : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μs i (tOf i))) (U : Filter ι)
        (𝓝 (LevyProkhorov.ofMeasure (μ t₀))) :=
      (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto (μ t₀)).comp hweak_U
    simpa only [dist_self] using h1.dist h2
  have hU_lt : ∀ᶠ i in (U : Filter ι),
      dist (LevyProkhorov.ofMeasure (μ (tOf i))) (LevyProkhorov.ofMeasure (μs i (tOf i))) < ε :=
    hdist_zero.eventually (gt_mem_nhds hε)
  rcases (hU_ge.and hU_lt).exists with ⟨_, hge, hlt⟩
  exact not_lt_of_ge hge hlt

/-- **Finite-moment Lévy–Prokhorov neighborhood lemma on a compact space $K$**: under the
hypotheses of `tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments`, for every
$\varepsilon > 0$ there exist $K_0 \in \mathbb{N}$ and $\delta > 0$ such that any curve
$\nu : K \to \mathcal{P}(\mathbb{R})$ supported on $s$ with integrable moments within $\delta$ of
$m(k)$ uniformly on $K$ for all $k \le K_0$ lies within $\varepsilon$ of $\mu$ uniformly on $K$ in
the Lévy–Prokhorov metric. -/
theorem exists_finset_moment_bound_levyProkhorov
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {s : Set ℝ} (hs : IsClosed s)
    {μ : K → ProbabilityMeasure ℝ} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s (μ t : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂(μ t : Measure ℝ) = m k t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K₀ : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ ν : K → ProbabilityMeasure ℝ,
        (∀ t : K, (ν t : Measure ℝ) sᶜ = 0) →
        (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) (ν t : Measure ℝ)) →
        (∀ k ≤ K₀, ∀ t : K, |∫ x, x ^ k ∂(ν t : Measure ℝ) - m k t| < δ) →
        ∀ t : K, dist (LevyProkhorov.ofMeasure (ν t)) (LevyProkhorov.ofMeasure (μ t)) < ε := by
  by_contra hnot
  push Not at hnot
  have hbad (n : ℕ) : ∃ ν : K → ProbabilityMeasure ℝ,
      (∀ t : K, (ν t : Measure ℝ) sᶜ = 0) ∧
      (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) (ν t : Measure ℝ)) ∧
      (∀ k ≤ n, ∀ t : K, |∫ x, x ^ k ∂(ν t : Measure ℝ) - m k t| < 1 / ((n : ℝ) + 1)) ∧
      ∃ t : K, ε ≤ dist (LevyProkhorov.ofMeasure (ν t)) (LevyProkhorov.ofMeasure (μ t)) :=
    hnot n (1 / ((n : ℝ) + 1)) (by positivity)
  choose ν hν_supp hν_int hν_close hν_far using hbad
  have hunif (k : ℕ) :
      TendstoUniformly (fun n t ↦ ∫ x, x ^ k ∂(ν n t : Measure ℝ)) (m k) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
    filter_upwards [eventually_ge_atTop (max k N)] with n hn t
    have hkn : k ≤ n := (le_max_left k N).trans hn
    have hNn : N ≤ n := (le_max_right k N).trans hn
    have hlt : 1 / ((n : ℝ) + 1) < η := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h1 : 1 / η < (n : ℝ) + 1 :=
        hN.trans_le (by exact_mod_cast (hNn.trans (Nat.le_succ n)))
      have h2 := (div_lt_iff₀ hη).mp h1
      linarith
    rw [Real.dist_eq, abs_sub_comm]
    exact (hν_close n k hkn t).trans hlt
  have hLP_unif := (tendstoUniformly_levyProkhorov_of_tendstoUniformly_moments hs hm_cont
    (Eventually.of_forall hν_supp) (fun k ↦ Eventually.of_forall fun n ↦ hν_int n k)
    hdet hμ_mom hunif).2
  have hev := Metric.tendstoUniformly_iff.mp hLP_unif ε hε
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨t, ht⟩ := hν_far n
  exact not_lt_of_ge ht (by rw [dist_comm]; exact hn t)

/-- **Probabilistic process-level method of moments on varying measure spaces** (`ℝ≥0∞`-measure
version): if random continuous measure-valued processes $\mu_i(\omega) \in
C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ on $(\Omega_i, P_i)$ are eventually
$P_i$-a.e. supported on a closed set $s$ with all polynomial moments integrable, and for every
$k \in \mathbb{N}$ the uniform moment deviation on $K$ converges to $0$ in $P_i$-measure, then the
uniform Lévy–Prokhorov distance $\mathrm{edist}(\mu_i(\omega), \mu)$ converges to $0$ in
$P_i$-measure. -/
theorem tendsto_measure_sup_levyProkhorov_of_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s ((μ t).toMeasure : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ∀ i, Ω i → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ P i {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ P i {ω | ENNReal.ofReal ε ≤ edist (μs i ω) μ}) l (𝓝 0) := by
  obtain ⟨K₀, δ, hδ, hbound⟩ := exists_finset_moment_bound_levyProkhorov hs hm_cont
    (μ := fun t ↦ (μ t).toMeasure) hdet hμ_mom hε
  have hsum_zero : Tendsto (fun i ↦ ∑ k ∈ Finset.range (K₀ + 1), P i {ω | ENNReal.ofReal δ ≤
      ⨆ t : K, ENNReal.ofReal
        |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (K₀ + 1)) fun k _ ↦ hmom k δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hμs_supp, hμs_int] with i hsupp hint
  let N : Set (Ω i) :=
    {ω | ¬ ((∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0) ∧
      (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ)))}
  have hN : P i N = 0 := by
    have hae := hsupp.and hint
    rwa [ae_iff] at hae
  have hsub : {ω : Ω i | ENNReal.ofReal ε ≤ edist (μs i ω) μ} ⊆
      N ∪ ⋃ k ∈ Finset.range (K₀ + 1), {ω : Ω i | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|} := by
    intro ω hω
    by_cases hgood : (∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0) ∧
        (∀ k : ℕ, ∀ t : K, Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    · refine Or.inr ?_
      have hdist_ge : ε ≤ dist (μs i ω) μ := by
        simp only [mem_ofPred_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hω
        exact hω
      have hnot_all : ¬ ∀ k ≤ K₀, ∀ t : K,
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t| < δ := by
        intro hall
        have hlt_all : ∀ t : K, dist (μs i ω t) (μ t) < ε :=
          hbound (fun t ↦ (μs i ω t).toMeasure) hgood.1 hgood.2 hall
        have hlt_sup : dist (μs i ω) μ < ε := (ContinuousMap.dist_lt_iff hε).mpr hlt_all
        exact not_lt_of_ge hdist_ge hlt_sup
      push Not at hnot_all
      obtain ⟨k, hk, t, ht⟩ := hnot_all
      refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
      exact (ENNReal.ofReal_le_ofReal ht).trans (le_iSup (fun t' : K ↦
        ENNReal.ofReal |∫ x, x ^ k ∂((μs i ω t').toMeasure : Measure ℝ) - m k t'|) t)
    · exact Or.inl hgood
  calc P i {ω | ENNReal.ofReal ε ≤ edist (μs i ω) μ}
    _ ≤ P i (N ∪ ⋃ k ∈ Finset.range (K₀ + 1), {ω : Ω i | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) := measure_mono hsub
    _ ≤ P i N + P i (⋃ k ∈ Finset.range (K₀ + 1), {ω : Ω i | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) := measure_union_le _ _
    _ ≤ ∑ k ∈ Finset.range (K₀ + 1), P i {ω : Ω i | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|} := by
        rw [hN, zero_add]
        exact measure_biUnion_finset_le _ _

/-- **Probabilistic process-level method of moments on varying finite-measure spaces**
(`Measure.real` and `dist` version). -/
theorem tendsto_measureReal_sup_levyProkhorov_of_moments
    {ι K : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsFiniteMeasure (P i)]
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → K → ℝ}
    (hm_cont : ∀ k : ℕ, Continuous (m k))
    (hdet : ∀ t : K, IsMomentDeterminateOn s ((μ t).toMeasure : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ∀ i, Ω i → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ (P i).real {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (μs i ω) μ}) l (𝓝 0) := by
  have hmom_enn : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ P i {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0) := fun k δ hδ ↦ by
    have h := hmom k δ hδ
    simp_rw [measureReal_def, ENNReal.tendsto_toReal_zero_iff (fun i ↦ measure_ne_top (P i) _)] at h
    exact h
  have htend := tendsto_measure_sup_levyProkhorov_of_moments hs hm_cont hdet hμ_mom
    hμs_supp hμs_int hmom_enn hε
  have hset (i : ι) : {ω : Ω i | ε ≤ dist (μs i ω) μ} =
      {ω : Ω i | ENNReal.ofReal ε ≤ edist (μs i ω) μ} := by
    ext ω
    simp only [mem_ofPred_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  simp_rw [hset, measureReal_def,
    ENNReal.tendsto_toReal_zero_iff (fun i ↦ measure_ne_top (P i) _)]
  exact htend

/-- **Process-level method of moments in `MeasureTheory.TendstoInMeasure`**: on a fixed measure
space $(\Omega, P)$, if continuous measure-valued processes
$\mu_i : \Omega \to C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ are eventually $P$-a.e.
supported on a closed set $s$ with all polynomial moments integrable and each continuous moment
process $M_k(i) : \Omega \to C(K, \mathbb{R})$ converges in $P$-measure to
$m_k \in C(K, \mathbb{R})$ along $l$, then $\mu_i \to \mu$ in $P$-measure in
$C(K, \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$. -/
theorem tendstoInMeasure_continuousMap_levyProkhorov_of_moments
    {ι K Ω : Type*} [TopologicalSpace K] [CompactSpace K] {l : Filter ι}
    [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set ℝ} (hs : IsClosed s)
    {μ : C(K, LevyProkhorov (ProbabilityMeasure ℝ))} {m : ℕ → C(K, ℝ)}
    (hdet : ∀ t : K, IsMomentDeterminateOn s ((μ t).toMeasure : Measure ℝ))
    (hμ_mom : ∀ k : ℕ, ∀ t : K, ∫ x, x ^ k ∂((μ t).toMeasure : Measure ℝ) = m k t)
    {μs : ι → Ω → C(K, LevyProkhorov (ProbabilityMeasure ℝ))}
    {M : ℕ → ι → Ω → C(K, ℝ)}
    (hM : ∀ k i ω t, M k i ω t = ∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ))
    (hμs_supp : ∀ᶠ i in l, ∀ᵐ ω ∂P, ∀ t : K, ((μs i ω t).toMeasure : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ᶠ i in l, ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : K,
      Integrable (fun x : ℝ ↦ x ^ k) ((μs i ω t).toMeasure : Measure ℝ))
    (hM_tend : ∀ k : ℕ, TendstoInMeasure P (M k) l (fun _ ↦ m k)) :
    TendstoInMeasure P μs l (fun _ ↦ μ) := by
  refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  have hmom : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i ↦ P {ω | ENNReal.ofReal δ ≤
        ⨆ t : K, ENNReal.ofReal
          |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|}) l (𝓝 0) := fun k δ hδ ↦ by
    have h := hM_tend k (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    have hset (i : ι) : {ω : Ω | ENNReal.ofReal δ ≤ edist (M k i ω) (m k)} =
        {ω : Ω | ENNReal.ofReal δ ≤
          ⨆ t : K, ENNReal.ofReal
            |∫ x, x ^ k ∂((μs i ω t).toMeasure : Measure ℝ) - m k t|} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [ContinuousMap.edist_eq_iSup]
      simp_rw [edist_dist, Real.dist_eq, hM]
    simpa only [hset] using h
  have htend := tendsto_measure_sup_levyProkhorov_of_moments (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    hs (fun k ↦ (m k).continuous) hdet hμ_mom hμs_supp hμs_int hmom hεr
  simpa only [ENNReal.ofReal_toReal hε_top] using htend

end ProcessLevelMethodOfMoments

end ProbabilityMeasure

end MeasureTheory
