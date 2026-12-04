module

public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration

/-!
# Entrywise Sample Covariance Concentration for Sub-Gaussian Random Vectors

This module establishes non-asymptotic entrywise concentration inequalities for empirical
second-moment and sample covariance matrices of independent random vectors with sub-Gaussian
standardized coordinates, following Ravikumar, Wainwright, Raskutti, and Yu (*Electronic Journal
of Statistics* 5 (2011), 935–980, Lemma 1 and Corollary 1), under standard Lean axioms:

1. **Quadratic exponential moments and centered-square sub-gamma bounds**:
   non-independent difference/sum scaling (`ProbabilityTheory.HasSubgaussianMGF.sub`,
   `ProbabilityTheory.HasSubgaussianMGF.add_four_mul`,
   `ProbabilityTheory.HasSubgaussianMGF.sub_four_mul`), exact Hubbard–Stratonovich quadratic
   exponential moment control $\mathbb{E}[\exp(t U^2)] \le (1 - 2 \beta t)^{-1/2}$ for
   $0 \le t < (2 \beta)^{-1}$
   (`ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le_subgaussian_covariance_ext` and
   `ProbabilityTheory.HasSubgaussianMGF.integral_exp_sq_div_four_mul_le`), and two-sided
   sub-gamma cumulant bounds for centered squares $U^2 - \mathbb{E}[U^2]$ with variance factor
   $64 \beta^2$ and scale $4 \beta$
   (`ProbabilityTheory.HasSubgaussianMGF.hasTwoSidedSubGammaMGF_sq_sub_integral`).
2. **Ravikumar covariance scale and high-dimensional error radius**:
   `ProbabilityTheory.sampleSecondMomentRavikumarScale`
   ($\gamma_* = 8\sqrt{2}(1 + 4\sigma^2)\max_i |S_{ii}|$) and
   `ProbabilityTheory.sampleSecondMomentErrorRadius`
   ($\gamma_* \sqrt{(\tau \log p + \log 4) / N}$), together with positivity and positive
   semidefinite diagonal characterizations.
3. **Entrywise and uniform $\ell_\infty$ sample covariance concentration**:
   diagonal (`2 \exp(-N \delta^2 / \gamma_*^2)`) and general (`4 \exp(-N \delta^2 / \gamma_*^2)`)
   single-entry Chernoff–Bernstein tail bounds via quadratic polarization, plus the symmetric
   unordered-pair union bound (`2 p + 4 \binom{p}{2} = 2 p^2`) yielding bad-event probability at
   most $\frac{1}{2} p^{2 - \tau} < p^{2 - \tau}$ and good-event probability strictly exceeding
   $1 - p^{2 - \tau}$, specialized also to positive definite covariance matrices and
   `Matrix.sampleCovariance`.
4. **Constructive Rademacher non-vacuity witness**: an explicit three-sample product Rademacher
   ensemble in dimension two instantiating all hypotheses with strictly positive high-probability
   guarantee exceeding $1 / 2$.

## Main declarations

* `ProbabilityTheory.HasSubgaussianMGF.sub`,
  `ProbabilityTheory.HasSubgaussianMGF.add_four_mul`,
  `ProbabilityTheory.HasSubgaussianMGF.sub_four_mul`
* `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_mul_sq`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_mul_sq_le_subgaussian_covariance_ext`,
  `ProbabilityTheory.HasSubgaussianMGF.integrable_exp_sq_div_four_mul`,
  `ProbabilityTheory.HasSubgaussianMGF.integral_exp_sq_div_four_mul_le`,
  `ProbabilityTheory.HasSubgaussianMGF.hasTwoSidedSubGammaMGF_sq_sub_integral`
* `ProbabilityTheory.sampleSecondMomentRavikumarScale`,
  `ProbabilityTheory.sampleSecondMomentRavikumarScale_eq_mul_sup'_diag`,
  `ProbabilityTheory.sampleSecondMomentErrorRadius`
* `ProbabilityTheory.measureReal_abs_sampleSecondMoment_diag_sub_ge_le`,
  `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_ge_le`,
  `ProbabilityTheory.measureReal_abs_sampleSecondMoment_sub_gt_le`
* `ProbabilityTheory.measureReal_sampleSecondMoment_sub_gt_le_half`,
  `ProbabilityTheory.measureReal_sampleSecondMoment_sub_gt_lt`,
  `ProbabilityTheory.measureReal_forall_abs_sampleSecondMoment_sub_le`,
  `ProbabilityTheory.measureReal_forall_abs_sampleSecondMoment_sub_le_of_posDef`,
  `ProbabilityTheory.measureReal_forall_abs_sampleCovariance_sub_le`
* `ProbabilityTheory.exists_rademacher_sampleSecondMoment_concentration_fin_two`

## Source correspondence

* Ravikumar, Wainwright, Raskutti, and Yu, *Electronic Journal of Statistics* 5 (2011), 935–980,
  Lemma 1 and Corollary 1:
  `\label{sec:subgcov:main}`, `\label{prop:subgcov:sq-exp-moment}`,
  `\label{thm:subgcov:sq-subgamma}`, `\label{def:subgcov:ravikumar-scale}`,
  `\label{lem:subgcov:entrywise-tail}`, `\label{thm:subgcov:uniform-concentration}`,
  `\label{prop:subgcov:rademacher-witness}`.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian quadratic exponential moments and centered-square sub-gamma bounds -/

namespace HasSubgaussianMGF

section QuadraticMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Difference of two (not necessarily independent) sub-Gaussian random variables with variance
proxies `cX` and `cY` is sub-Gaussian with variance proxy `(cX.sqrt + cY.sqrt) ^ 2`. -/
theorem sub {X Y : Ω → ℝ} {cX cY : ℝ≥0}
    (hX : HasSubgaussianMGF X cX μ) (hY : HasSubgaussianMGF Y cY μ) :
    HasSubgaussianMGF (fun ω ↦ X ω - Y ω) ((cX.sqrt + cY.sqrt) ^ 2) μ := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using hX.add hY.neg

/-- Sum of two (not necessarily independent) `c`-sub-Gaussian random variables is
`(4 * c)`-sub-Gaussian. -/
theorem add_four_mul {X Y : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hY : HasSubgaussianMGF Y c μ) :
    HasSubgaussianMGF (fun ω ↦ X ω + Y ω) (4 * c) μ := by
  have h4 : (c.sqrt + c.sqrt) ^ 2 = 4 * c := by
    calc (c.sqrt + c.sqrt) ^ 2 = 4 * c.sqrt ^ 2 := by ring
      _ = 4 * c := by rw [NNReal.sq_sqrt]
  exact h4 ▸ hX.add hY

/-- Difference of two (not necessarily independent) `c`-sub-Gaussian random variables is
`(4 * c)`-sub-Gaussian. -/
theorem sub_four_mul {X Y : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hY : HasSubgaussianMGF Y c μ) :
    HasSubgaussianMGF (fun ω ↦ X ω - Y ω) (4 * c) μ := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using hX.add_four_mul hY.neg

private lemma lintegral_exp_mul_sq_le_of_measurable {U : Ω → ℝ} {β : ℝ≥0}
    (hU_meas : Measurable U) (hU : HasSubgaussianMGF U β μ) {t : ℝ}
    (ht : 0 ≤ t) (hβt : 2 * (β : ℝ) * t < 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * U ω ^ 2)) ∂μ ≤
      ENNReal.ofReal ((√(1 - 2 * (β : ℝ) * t))⁻¹) := by
  let _ : IsFiniteMeasure μ := hU.isFiniteMeasure
  have hhub : ∀ x : ℝ, ENNReal.ofReal (Real.exp (t * x ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp ((√(2 * t) * g) * x)) ∂(gaussianReal 0 1) := fun x ↦ by
    have hmgf : ∫ g, Real.exp ((√(2 * t) * x) * g) ∂(gaussianReal 0 1) =
        Real.exp (t * x ^ 2) := by
      have hm := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (√(2 * t) * x)
      simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at hm
      rw [hm]; congr 1
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← hmgf, ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_gaussianReal (√(2 * t) * x))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact lintegral_congr fun g ↦ by congr 2; ring
  have hprod_meas : Measurable (fun p : Ω × ℝ ↦
      ENNReal.ofReal (Real.exp ((√(2 * t) * p.2) * U p.1))) := by fun_prop
  have hswap : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * U ω ^ 2)) ∂μ =
      ∫⁻ g, (∫⁻ ω, ENNReal.ofReal (Real.exp ((√(2 * t) * g) * U ω)) ∂μ)
        ∂(gaussianReal 0 1) := by
    simp_rw [hhub]
    exact lintegral_lintegral_swap hprod_meas.aemeasurable
  rw [hswap]
  have hinner : ∀ g : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((√(2 * t) * g) * U ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp (((β : ℝ) * t) * g ^ 2)) := fun g ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hU.integrable_exp_mul (√(2 * t) * g))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((hU.mgf_le (√(2 * t) * g)).trans_eq ?_)
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  refine (lintegral_mono hinner).trans ?_
  set b : ℝ := (1 - 2 * (β : ℝ) * t) / 2
  have hb : 0 < b := by dsimp [b]; linarith
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
      (by fun_prop)]
  have hpt : ∀ g : ℝ,
      gaussianPDF 0 1 g * ENNReal.ofReal (Real.exp (((β : ℝ) * t) * g ^ 2)) =
        ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-b * g ^ 2)) := fun g ↦ by
    rw [gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 g)]
    congr 1
    rw [gaussianPDFReal_def]
    change (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(g - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) *
        Real.exp ((β : ℝ) * t * g ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-b * g ^ 2)
    rw [NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
    congr 2; dsimp [b]; ring
  have hlint_eq :
      ∫⁻ g, (gaussianPDF 0 1 * fun a ↦ ENNReal.ofReal (Real.exp (((β : ℝ) * t) * a ^ 2))) g =
        ∫⁻ g, ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * Real.exp (-b * g ^ 2)) :=
    lintegral_congr fun g ↦ hpt g
  rw [hlint_eq]
  have hint_gauss : Integrable (fun g : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-b * g ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_gauss (ae_of_all _ fun _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_const_mul, integral_gaussian b]
  have h1 : 0 < 1 - 2 * (β : ℝ) * t := by linarith
  have hsq : ((√(2 * Real.pi))⁻¹ * √(Real.pi / b)) ^ 2 = ((√(1 - 2 * (β : ℝ) * t))⁻¹) ^ 2 := by
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt h1.le]
    dsimp [b]; field_simp
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

/-- **Hubbard–Stratonovich quadratic exponential integrability**: if `U` has a `β`-sub-Gaussian
moment-generating function under `μ`, then `ω ↦ exp (t * U ω ^ 2)` is `μ`-integrable for every
`0 ≤ t` satisfying `2 * β * t < 1`. -/
private theorem integrable_exp_mul_sq {U : Ω → ℝ} {β : ℝ≥0}
    (hU : HasSubgaussianMGF U β μ) {t : ℝ} (ht : 0 ≤ t) (hβt : 2 * (β : ℝ) * t < 1) :
    Integrable (fun ω ↦ Real.exp (t * U ω ^ 2)) μ := by
  let U' : Ω → ℝ := hU.aemeasurable.mk U
  have hU'_meas : Measurable U' := hU.aemeasurable.measurable_mk
  have heq : U =ᵐ[μ] U' := hU.aemeasurable.ae_eq_mk
  have hU' : HasSubgaussianMGF U' β μ := hU.congr heq
  have hlint := lintegral_exp_mul_sq_le_of_measurable hU'_meas hU' ht hβt
  have hint' : Integrable (fun ω ↦ Real.exp (t * U' ω ^ 2)) μ := by
    refine ⟨(by fun_prop : Measurable (fun ω ↦ Real.exp (t * U' ω ^ 2))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  exact hint'.congr (heq.symm.mono fun ω hω ↦ by simp only [hω])

/-- **Hubbard–Stratonovich quadratic exponential moment bound**: if `U` has a `β`-sub-Gaussian
moment-generating function under `μ`, then for every `0 ≤ t` satisfying `2 * β * t < 1`,
`∫ ω, exp (t * U ω ^ 2) ∂μ ≤ (√(1 - 2 * β * t))⁻¹`. -/
theorem integral_exp_mul_sq_le_subgaussian_covariance_ext {U : Ω → ℝ} {β : ℝ≥0}
    (hU : HasSubgaussianMGF U β μ) {t : ℝ} (ht : 0 ≤ t) (hβt : 2 * (β : ℝ) * t < 1) :
    ∫ ω, Real.exp (t * U ω ^ 2) ∂μ ≤ (√(1 - 2 * (β : ℝ) * t))⁻¹ := by
  let U' : Ω → ℝ := hU.aemeasurable.mk U
  have hU'_meas : Measurable U' := hU.aemeasurable.measurable_mk
  have heq : U =ᵐ[μ] U' := hU.aemeasurable.ae_eq_mk
  have hU' : HasSubgaussianMGF U' β μ := hU.congr heq
  have hlint := lintegral_exp_mul_sq_le_of_measurable hU'_meas hU' ht hβt
  have hint' : Integrable (fun ω ↦ Real.exp (t * U' ω ^ 2)) μ :=
    hU'.integrable_exp_mul_sq ht hβt
  have hcongr : ∫ ω, Real.exp (t * U ω ^ 2) ∂μ = ∫ ω, Real.exp (t * U' ω ^ 2) ∂μ :=
    integral_congr_ae (heq.mono fun ω hω ↦ by simp only [hω])
  rw [hcongr]
  have hnn : 0 ≤ (√(1 - 2 * (β : ℝ) * t))⁻¹ := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hnn,
    ofReal_integral_eq_lintegral_ofReal hint' (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact hlint

/-- Quarter-scale quadratic exponential integrability: for `β > 0`, `exp (U ^ 2 / (4 * β))` is
`μ`-integrable whenever `HasSubgaussianMGF U β μ`. -/
theorem integrable_exp_sq_div_four_mul {U : Ω → ℝ} {β : ℝ≥0}
    (hU : HasSubgaussianMGF U β μ) (hβ : 0 < β) :
    Integrable (fun ω ↦ Real.exp (U ω ^ 2 / (4 * (β : ℝ)))) μ := by
  have hβ' : (0 : ℝ) < β := hβ
  have hhalf : 2 * (β : ℝ) * (4 * (β : ℝ))⁻¹ = 1 / 2 := by field_simp; ring
  have hlt : 2 * (β : ℝ) * (4 * (β : ℝ))⁻¹ < 1 := by linarith
  simpa only [div_eq_inv_mul] using hU.integrable_exp_mul_sq (by positivity) hlt

/-- Quarter-scale quadratic exponential moment bound: for `β > 0`, if `HasSubgaussianMGF U β μ`,
then `∫ ω, exp (U ω ^ 2 / (4 * β)) ∂μ ≤ √2`. -/
theorem integral_exp_sq_div_four_mul_le {U : Ω → ℝ} {β : ℝ≥0}
    (hU : HasSubgaussianMGF U β μ) (hβ : 0 < β) :
    ∫ ω, Real.exp (U ω ^ 2 / (4 * (β : ℝ))) ∂μ ≤ √2 := by
  have hβ' : (0 : ℝ) < β := hβ
  have hhalf : 2 * (β : ℝ) * (4 * (β : ℝ))⁻¹ = 1 / 2 := by field_simp; ring
  have hlt : 2 * (β : ℝ) * (4 * (β : ℝ))⁻¹ < 1 := by linarith
  have hle : ∫ ω, Real.exp (U ω ^ 2 / (4 * (β : ℝ))) ∂μ ≤
      (√(1 - 2 * (β : ℝ) * (4 * (β : ℝ))⁻¹))⁻¹ := by
    simpa only [div_eq_inv_mul] using
      hU.integral_exp_mul_sq_le_subgaussian_covariance_ext (by positivity) hlt
  refine hle.trans_eq ?_
  rw [hhalf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one,
    one_div, inv_inv]

private lemma exp_mul_sub_le_one_add_geometric {y a s : ℝ}
    (hy : 0 ≤ y) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : |s| < 1) :
    Real.exp (s * (y - a)) ≤ 1 + s * (y - a) + s ^ 2 / (1 - |s|) * (Real.exp y + 1 / 2) := by
  set z : ℝ := s * (y - a)
  have hsum_exp : Summable (fun k : ℕ ↦ z ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial z
  have hexp_eq : Real.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsplit := hsum_exp.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    at hsplit
  have hrem_eq : Real.exp z - (1 + z) = ∑' k : ℕ, z ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    linarith
  have habs_ya : ∀ n : ℕ, |y - a| ^ (n + 2) ≤ y ^ (n + 2) + 1 := fun n ↦ by
    rcases le_total a y with hay | hya
    · have hle : |y - a| ≤ y := by rw [abs_of_nonneg (sub_nonneg.mpr hay)]; linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) hle _).trans (by linarith [pow_nonneg hy (n + 2)])
    · have hle : |y - a| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hya)]; linarith
      exact (pow_le_pow_left₀ (abs_nonneg _) hle _).trans
        (by rw [one_pow]; linarith [pow_nonneg hy (n + 2)])
  have hterm : ∀ k : ℕ, z ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
      (s ^ 2 * (Real.exp y + 1 / 2)) * |s| ^ k := fun k ↦ by
    have hfac_ge : (2 : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left 2 k)
    have hfac_pos : (0 : ℝ) < ((k + 2).factorial : ℝ) := by linarith
    have h1 : z ^ (k + 2) / ((k + 2).factorial : ℝ) ≤
        |z| ^ (k + 2) / ((k + 2).factorial : ℝ) := by
      refine (le_abs_self _).trans_eq ?_
      rw [abs_div, abs_pow, abs_of_pos hfac_pos]
    have h2 : |z| ^ (k + 2) / ((k + 2).factorial : ℝ) =
        (s ^ 2 * |s| ^ k) * (|y - a| ^ (k + 2) / ((k + 2).factorial : ℝ)) := by
      dsimp [z]; rw [abs_mul, mul_pow, pow_add, sq_abs]; ring
    have h3 : |y - a| ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ Real.exp y + 1 / 2 := by
      calc |y - a| ^ (k + 2) / ((k + 2).factorial : ℝ)
          ≤ (y ^ (k + 2) + 1) / ((k + 2).factorial : ℝ) :=
            div_le_div_of_nonneg_right (habs_ya k) hfac_pos.le
        _ = y ^ (k + 2) / ((k + 2).factorial : ℝ) + 1 / ((k + 2).factorial : ℝ) := add_div _ _ _
        _ ≤ Real.exp y + 1 / 2 := add_le_add (Real.pow_div_factorial_le_exp y hy (k + 2))
            (one_div_le_one_div_of_le zero_lt_two hfac_ge)
    calc z ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ (s ^ 2 * |s| ^ k) * (|y - a| ^ (k + 2) / ((k + 2).factorial : ℝ)) := h1.trans_eq h2
      _ ≤ (s ^ 2 * |s| ^ k) * (Real.exp y + 1 / 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (s ^ 2 * (Real.exp y + 1 / 2)) * |s| ^ k := by ring
  have hgeom : Summable (fun k : ℕ ↦ (s ^ 2 * (Real.exp y + 1 / 2)) * |s| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg s) hs).mul_left _
  have htsum_le := (hsum_exp.comp_injective (add_left_injective 2)).tsum_le_tsum hterm hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg s) hs] at htsum_le
  have hrew : s ^ 2 * (Real.exp y + 1 / 2) * (1 - |s|)⁻¹ =
      s ^ 2 / (1 - |s|) * (Real.exp y + 1 / 2) := by ring
  linarith

/-- **Sub-gamma cumulant bound for centered sub-Gaussian squares**: on a probability space, if
`HasSubgaussianMGF U β μ`, then the centered square `ω ↦ U ω ^ 2 - ∫ ω', U ω' ^ 2 ∂μ` satisfies
`HasTwoSidedSubGammaMGF` with variance factor `64 * β ^ 2` and scale parameter `4 * β`. -/
theorem hasTwoSidedSubGammaMGF_sq_sub_integral [IsProbabilityMeasure μ] {U : Ω → ℝ} {β : ℝ≥0}
    (hU : HasSubgaussianMGF U β μ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ U ω ^ 2 - ∫ ω', U ω' ^ 2 ∂μ) (64 * β ^ 2) (4 * β) μ := by
  set m : ℝ := ∫ ω', U ω' ^ 2 ∂μ
  rcases eq_or_ne β 0 with rfl | hβ0
  · have hzero : U =ᵐ[μ] 0 := hU.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hsq_zero : (fun ω ↦ U ω ^ 2) =ᵐ[μ] 0 := hzero.mono fun ω hω ↦ by simp [hω]
    have hm0 : m = 0 := by dsimp [m]; rw [integral_congr_ae hsq_zero]; simp
    have hW0 : (fun ω ↦ U ω ^ 2 - m) =ᵐ[μ] fun _ ↦ 0 :=
      hsq_zero.mono fun ω hω ↦ by simp [hm0, hω]
    simpa using HasTwoSidedSubGammaMGF.fun_zero.congr hW0.symm
  · have hβ : 0 < β := pos_iff_ne_zero.mpr hβ0
    have hβ' : (0 : ℝ) < β := hβ
    have hU_meas : AEMeasurable U μ := hU.aemeasurable
    have hint_sq : Integrable (fun ω ↦ U ω ^ 2) μ := (hU.memLp 2).integrable_sq
    have hint_exp : Integrable (fun ω ↦ Real.exp (U ω ^ 2 / (4 * (β : ℝ)))) μ :=
      hU.integrable_exp_sq_div_four_mul hβ
    have hexp_le : ∫ ω, Real.exp (U ω ^ 2 / (4 * (β : ℝ))) ∂μ ≤ √2 :=
      hU.integral_exp_sq_div_four_mul_le hβ
    have hsqrt2_lt : (√2 : ℝ) ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    set a : ℝ := m / (4 * (β : ℝ))
    have ha0 : 0 ≤ a := div_nonneg (integral_nonneg fun ω ↦ sq_nonneg (U ω)) (by positivity)
    have ha1 : a ≤ 1 := by
      have h1a : 1 + a ≤ ∫ ω, Real.exp (U ω ^ 2 / (4 * (β : ℝ))) ∂μ := by
        have hlhs : 1 + a = ∫ ω, (1 + U ω ^ 2 / (4 * (β : ℝ))) ∂μ := by
          rw [integral_add (integrable_const 1) (hint_sq.div_const _), integral_const,
            probReal_univ, smul_eq_mul, one_mul, integral_div]
        rw [hlhs]
        exact integral_mono ((integrable_const 1).add (hint_sq.div_const _)) hint_exp
          fun ω ↦ by linarith [Real.add_one_le_exp (U ω ^ 2 / (4 * (β : ℝ)))]
      linarith
    rw [hasTwoSidedSubGammaMGF_iff_abs]
    have hint_all : ∀ t : ℝ, ((4 * β : ℝ≥0) : ℝ) * |t| < 1 →
        Integrable (fun ω ↦ Real.exp (t * (U ω ^ 2 - m))) μ := fun t hct ↦ by
      have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * (U ω ^ 2 - m))) μ := by
        fun_prop
      rcases le_or_gt 0 t with ht0 | ht0
      · have ht_le : t ≤ (4 * (β : ℝ))⁻¹ := by
          rw [abs_of_nonneg ht0] at hct; push_cast at hct
          rw [← one_div, le_div_iff₀' (by positivity)]; linarith
        refine (hint_exp.const_mul (Real.exp (-t * m))).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmul : t * U ω ^ 2 ≤ U ω ^ 2 / (4 * (β : ℝ)) := by
          rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
        linarith
      · refine (integrable_const (Real.exp (-t * m))).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (U ω)])
    refine ⟨hint_all, fun t hct ↦ ?_⟩
    set s : ℝ := 4 * (β : ℝ) * t
    have hs : |s| < 1 := by
      dsimp [s]; rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (β : ℝ))]
      push_cast at hct; exact hct
    have h1s : 0 < 1 - |s| := sub_pos.mpr hs
    let y : Ω → ℝ := fun ω ↦ U ω ^ 2 / (4 * (β : ℝ))
    have hint_y : Integrable y μ := hint_sq.div_const _
    have hint_ya : Integrable (fun ω ↦ y ω - a) μ := hint_y.sub (integrable_const a)
    have hint_lin : Integrable (fun ω ↦ 1 + s * (y ω - a)) μ :=
      (integrable_const (1 : ℝ)).add (hint_ya.const_mul s)
    have hint_quad : Integrable (fun ω ↦ s ^ 2 / (1 - |s|) * (Real.exp (y ω) + 1 / 2)) μ :=
      (hint_exp.add (integrable_const (1 / 2 : ℝ))).const_mul _
    have hpt : ∀ ω : Ω, Real.exp (t * (U ω ^ 2 - m)) ≤
        (1 + s * (y ω - a)) + s ^ 2 / (1 - |s|) * (Real.exp (y ω) + 1 / 2) := fun ω ↦ by
      have hz : t * (U ω ^ 2 - m) = s * (y ω - a) := by dsimp [s, y, a]; field_simp
      rw [hz]
      exact exp_mul_sub_le_one_add_geometric (by dsimp [y]; positivity) ha0 ha1 hs
    have hmgf_le : mgf (fun ω ↦ U ω ^ 2 - m) μ t ≤
        ∫ ω, ((1 + s * (y ω - a)) + s ^ 2 / (1 - |s|) * (Real.exp (y ω) + 1 / 2)) ∂μ :=
      integral_mono (hint_all t hct) (hint_lin.add hint_quad) hpt
    have hlin_int : ∫ ω, (1 + s * (y ω - a)) ∂μ = 1 := by
      rw [integral_add (integrable_const (1 : ℝ)) (hint_ya.const_mul s),
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        integral_sub hint_y (integrable_const a), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
      have hy_mean : ∫ ω, y ω ∂μ = a := by dsimp [y, a, m]; rw [integral_div]
      rw [hy_mean, sub_self, mul_zero, add_zero]
    have hquad_int : ∫ ω, (s ^ 2 / (1 - |s|) * (Real.exp (y ω) + 1 / 2)) ∂μ ≤
        2 * s ^ 2 / (1 - |s|) := by
      rw [integral_const_mul, integral_add hint_exp (integrable_const (1 / 2 : ℝ)),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      have h2 : ∫ ω, Real.exp (y ω) ∂μ + 1 / 2 ≤ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
    have hrhs_val :
        ∫ ω, ((1 + s * (y ω - a)) + s ^ 2 / (1 - |s|) * (Real.exp (y ω) + 1 / 2)) ∂μ ≤
          1 + 2 * s ^ 2 / (1 - |s|) := by
      rw [integral_add hint_lin hint_quad, hlin_int]; linarith
    calc mgf (fun ω ↦ U ω ^ 2 - m) μ t
        ≤ 1 + 2 * s ^ 2 / (1 - |s|) := hmgf_le.trans hrhs_val
      _ ≤ Real.exp (2 * s ^ 2 / (1 - |s|)) := by
          linarith [Real.add_one_le_exp (2 * s ^ 2 / (1 - |s|))]
      _ = Real.exp (((64 * β ^ 2 : ℝ≥0) : ℝ) * t ^ 2 /
            (2 * (1 - ((4 * β : ℝ≥0) : ℝ) * |t|))) := by
          congr 1; dsimp [s]
          rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (β : ℝ))]
          field_simp; ring

end QuadraticMoments

end HasSubgaussianMGF

/-! ### 2. Ravikumar covariance concentration scale and error radius -/

section RavikumarScale

/-- The Ravikumar–Wainwright–Raskutti–Yu sample second-moment concentration scale
`8 * √2 * (1 + 4 * σ ^ 2) * max_i |S i i|` associated with a population matrix `S` and
standardized coordinate sub-Gaussian parameter `σ`. -/
noncomputable def sampleSecondMomentRavikumarScale {J : Type*} [Fintype J]
    (S : Matrix J J ℝ) (σ : ℝ≥0) : ℝ :=
  8 * √2 * (1 + 4 * (σ : ℝ) ^ 2) * ↑(Finset.univ.sup fun i : J ↦ ‖S i i‖₊)

/-- Definitional unfolding of `sampleSecondMomentRavikumarScale`. -/
lemma sampleSecondMomentRavikumarScale_def {J : Type*} [Fintype J]
    (S : Matrix J J ℝ) (σ : ℝ≥0) :
    sampleSecondMomentRavikumarScale S σ =
      8 * √2 * (1 + 4 * (σ : ℝ) ^ 2) * ↑(Finset.univ.sup fun i : J ↦ ‖S i i‖₊) := by rfl

/-- Nonnegativity of `sampleSecondMomentRavikumarScale`. -/
theorem sampleSecondMomentRavikumarScale_nonneg {J : Type*} [Fintype J]
    (S : Matrix J J ℝ) (σ : ℝ≥0) :
    0 ≤ sampleSecondMomentRavikumarScale S σ := by
  rw [sampleSecondMomentRavikumarScale_def]; positivity

/-- Strict positivity of `sampleSecondMomentRavikumarScale` whenever `S` has at least one nonzero
diagonal entry. -/
theorem sampleSecondMomentRavikumarScale_pos {J : Type*} [Fintype J]
    {S : Matrix J J ℝ} (σ : ℝ≥0) (hdiag : ∃ i : J, S i i ≠ 0) :
    0 < sampleSecondMomentRavikumarScale S σ := by
  rcases hdiag with ⟨i₀, hi₀⟩
  have hsup : 0 < (Finset.univ.sup fun i : J ↦ ‖S i i‖₊) :=
    lt_of_lt_of_le (nnNorm_pos.mpr hi₀) (Finset.le_sup (f := fun i : J ↦ ‖S i i‖₊)
      (Finset.mem_univ i₀))
  have hsup' : (0 : ℝ) < ↑(Finset.univ.sup fun i : J ↦ ‖S i i‖₊) := hsup
  rw [sampleSecondMomentRavikumarScale_def]; positivity

/-- When `J` is nonempty and every diagonal entry of `S` is nonnegative (for example when
`S.PosSemidef`), `sampleSecondMomentRavikumarScale` equals
`8 * √2 * (1 + 4 * σ ^ 2) * max_i S i i`. -/
theorem sampleSecondMomentRavikumarScale_eq_mul_sup'_diag {J : Type*} [Fintype J] [Nonempty J]
    {S : Matrix J J ℝ} (σ : ℝ≥0) (hdiag : ∀ i : J, 0 ≤ S i i) :
    sampleSecondMomentRavikumarScale S σ =
      8 * √2 * (1 + 4 * (σ : ℝ) ^ 2) *
        Finset.univ.sup' Finset.univ_nonempty (fun i : J ↦ S i i) := by
  rw [sampleSecondMomentRavikumarScale_def]; congr 1
  obtain ⟨i₀, _, hmax⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i : J ↦ ‖S i i‖₊)
  apply le_antisymm
  · rw [hmax, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (hdiag i₀)]
    exact Finset.le_sup' (fun i : J ↦ S i i) (Finset.mem_univ i₀)
  · refine Finset.sup'_le Finset.univ_nonempty (fun i : J ↦ S i i) fun i hi ↦ ?_
    have hle : ‖S i i‖₊ ≤ Finset.univ.sup fun k : J ↦ ‖S k k‖₊ :=
      Finset.le_sup (f := fun k : J ↦ ‖S k k‖₊) hi
    exact (le_abs_self (S i i)).trans (by simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle)

/-- The high-dimensional entrywise error radius
`sampleSecondMomentRavikumarScale S σ * √((τ * log |J| + log 4) / N)` at tail exponent parameter
`τ` and sample size `N`. -/
noncomputable def sampleSecondMomentErrorRadius {J : Type*} [Fintype J]
    (S : Matrix J J ℝ) (σ : ℝ≥0) (τ : ℝ) (N : ℕ) : ℝ :=
  sampleSecondMomentRavikumarScale S σ *
    √((τ * Real.log (Fintype.card J : ℝ) + Real.log 4) / (N : ℝ))

/-- Definitional unfolding of `sampleSecondMomentErrorRadius`. -/
lemma sampleSecondMomentErrorRadius_def {J : Type*} [Fintype J]
    (S : Matrix J J ℝ) (σ : ℝ≥0) (τ : ℝ) (N : ℕ) :
    sampleSecondMomentErrorRadius S σ τ N =
      sampleSecondMomentRavikumarScale S σ *
        √((τ * Real.log (Fintype.card J : ℝ) + Real.log 4) / (N : ℝ)) := by rfl

/-- Nonnegativity of `sampleSecondMomentErrorRadius`. -/
theorem sampleSecondMomentErrorRadius_nonneg {J : Type*} [Fintype J]
    (S : Matrix J J ℝ) (σ : ℝ≥0) (τ : ℝ) (N : ℕ) :
    0 ≤ sampleSecondMomentErrorRadius S σ τ N :=
  mul_nonneg (sampleSecondMomentRavikumarScale_nonneg S σ) (Real.sqrt_nonneg _)

/-- Strict positivity of `sampleSecondMomentErrorRadius` under positive diagonal entries, positive
sample size, and positive logarithmic factor `τ * log |J| + log 4 > 0`. -/
theorem sampleSecondMomentErrorRadius_pos {J : Type*} [Fintype J] [Nonempty J]
    {S : Matrix J J ℝ} (σ : ℝ≥0) {τ : ℝ} {N : ℕ}
    (hdiag : ∀ i : J, 0 < S i i) (hN : 1 ≤ N)
    (hA : 0 < τ * Real.log (Fintype.card J : ℝ) + Real.log 4) :
    0 < sampleSecondMomentErrorRadius S σ τ N := by
  have ⟨i₀⟩ := ‹Nonempty J›
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact mul_pos (sampleSecondMomentRavikumarScale_pos σ ⟨i₀, (hdiag i₀).ne'⟩)
    (Real.sqrt_pos.mpr (div_pos hA hN_pos))

end RavikumarScale

/-! ### 3. Entrywise and uniform sample second-moment concentration -/

section Concentration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma measureReal_mean_sq_sub_ge_le {N : ℕ} (hN : 1 ≤ N)
    {U : Fin N → Ω → ℝ} {β : ℝ≥0} (hβ : 1 ≤ β)
    (h_indep : iIndepFun (fun n ω ↦ U n ω ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ) μ)
    (hU : ∀ n : Fin N, HasSubgaussianMGF (U n) β μ)
    {u : ℝ} (hu0 : 0 ≤ u) (hu_hi : u ≤ 24 * (β : ℝ)) :
    μ.real {ω | 2 * u ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, (U n ω ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ)|} ≤
      2 * Real.exp (-(N : ℝ) * u ^ 2 / (128 * (β : ℝ) ^ 2)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hβ_pos : (0 : ℝ) < β := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hβ)
  let W : Fin N → Ω → ℝ := fun n ω ↦ U n ω ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ
  have hW_sg : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      HasTwoSidedSubGammaMGF (W n) (64 * β ^ 2) (4 * β) μ :=
    fun n _ ↦ (hU n).hasTwoSidedSubGammaMGF_sq_sub_integral
  have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ n : Fin N, W n ω)
      (∑ _n : Fin N, 64 * β ^ 2) (4 * β) μ :=
    (HasTwoSidedSubGammaMGF.sum_of_iIndepFun h_indep hW_sg).mono le_rfl Finset.sup_const_le
  set r : ℝ := 2 * u
  have hr0 : 0 ≤ (N : ℝ) * r := by dsimp [r]; positivity
  have htail := hsum_sg.measureReal_abs_ge_le hr0
  have hset : {ω | 2 * u ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, W n ω|} =
      {ω | (N : ℝ) * r ≤ |∑ n : Fin N, W n ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hN_pos]
    dsimp [r]; rw [← div_eq_inv_mul, le_div_iff₀' hN_pos]
  rw [hset]
  refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hsum_v : ((∑ _n : Fin N, 64 * β ^ 2 : ℝ≥0) : ℝ) = (N : ℝ) * (64 * (β : ℝ) ^ 2) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_v]
  have hden_le : 2 * ((N : ℝ) * (64 * (β : ℝ) ^ 2) + ((4 * β : ℝ≥0) : ℝ) * ((N : ℝ) * r)) ≤
      512 * (N : ℝ) * (β : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hu_hi (by positivity : 0 ≤ (N : ℝ) * (β : ℝ))
    push_cast; dsimp [r]; linarith
  have hden_pos :
      0 < 2 * ((N : ℝ) * (64 * (β : ℝ) ^ 2) + ((4 * β : ℝ≥0) : ℝ) * ((N : ℝ) * r)) := by
    push_cast; dsimp [r]; positivity
  have hfrac : (((N : ℝ) * r) ^ 2) / (512 * (N : ℝ) * (β : ℝ) ^ 2) ≤
      (((N : ℝ) * r) ^ 2) /
        (2 * ((N : ℝ) * (64 * (β : ℝ) ^ 2) + ((4 * β : ℝ≥0) : ℝ) * ((N : ℝ) * r))) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have heq : (((N : ℝ) * r) ^ 2) / (512 * (N : ℝ) * (β : ℝ) ^ 2) =
      (N : ℝ) * u ^ 2 / (128 * (β : ℝ) ^ 2) := by
    dsimp [r]; field_simp; ring
  rw [show -((N : ℝ) * r) ^ 2 /
        (2 * ((N : ℝ) * (64 * (β : ℝ) ^ 2) + ((4 * β : ℝ≥0) : ℝ) * ((N : ℝ) * r))) =
      -((((N : ℝ) * r) ^ 2) /
        (2 * ((N : ℝ) * (64 * (β : ℝ) ^ 2) + ((4 * β : ℝ≥0) : ℝ) * ((N : ℝ) * r)))) by ring,
    show -(N : ℝ) * u ^ 2 / (128 * (β : ℝ) ^ 2) =
      -((N : ℝ) * u ^ 2 / (128 * (β : ℝ) ^ 2)) by ring]
  linarith

private lemma diag_le_sup_nnnorm {J : Type*} [Fintype J] (S : Matrix J J ℝ) (i : J) :
    S i i ≤ ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊) := by
  have hle : ‖S i i‖₊ ≤ Finset.univ.sup fun k : J ↦ ‖S k k‖₊ :=
    Finset.le_sup (f := fun k : J ↦ ‖S k k‖₊) (Finset.mem_univ i)
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hle)

private lemma neg_mul_div_sup_sq_eq_ravikumarScale {J : Type*} [Fintype J]
    {S : Matrix J J ℝ} {σ : ℝ≥0} {N : ℕ} {δ : ℝ}
    (hM_pos : 0 < (↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊) : ℝ)) :
    -(N : ℝ) * (δ / ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)) ^ 2 /
        (128 * (1 + 4 * (σ : ℝ) ^ 2) ^ 2) =
      -(N : ℝ) * δ ^ 2 / sampleSecondMomentRavikumarScale S σ ^ 2 := by
  set M : ℝ := ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)
  set b : ℝ := 1 + 4 * (σ : ℝ) ^ 2
  rw [sampleSecondMomentRavikumarScale_def]
  change -(N : ℝ) * (δ / M) ^ 2 / (128 * b ^ 2) = -(N : ℝ) * δ ^ 2 / (8 * √2 * b * M) ^ 2
  have hscale_sq : (8 * √2 * b * M) ^ 2 = 128 * b ^ 2 * M ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hscale_sq, div_pow]; field_simp [hM_pos.ne']

/-- **Diagonal entrywise tail bound for empirical second-moment matrices**: for `N ≥ 1`
independent sample vectors `Z : Fin N → Ω → J → ℝ` whose standardized `i`-th coordinate
`Z n ω i / √(S i i)` is `(σ ^ 2)`-sub-Gaussian with second moment `S i i > 0`, every threshold
`0 ≤ δ ≤ 24 * (1 + 4 * σ ^ 2) * max_k |S k k|` satisfies
`μ.real {ω | δ ≤ |sampleSecondMoment Z i i - S i i|} ≤ 2 * exp (-N * δ ^ 2 / γ_* ^ 2)`. -/
theorem measureReal_abs_sampleSecondMoment_diag_sub_ge_le {J : Type*} [Fintype J]
    {N : ℕ} (hN : 1 ≤ N) {Z : Fin N → Ω → J → ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0}
    (h_indep : iIndepFun Z μ) {i : J} (hii : 0 < S i i)
    (hcov : ∀ n : Fin N, ∫ ω, Z n ω i * Z n ω i ∂μ = S i i)
    (hsubG : ∀ n : Fin N, HasSubgaussianMGF (fun ω ↦ Z n ω i / √(S i i)) (σ ^ 2) μ)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ 24 * (1 + 4 * (σ : ℝ) ^ 2) * ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)) :
    μ.real {ω | δ ≤ |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i i - S i i|} ≤
      2 * Real.exp (-(N : ℝ) * δ ^ 2 / sampleSecondMomentRavikumarScale S σ ^ 2) := by
  set M : ℝ := ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)
  have hii_le_M : S i i ≤ M := diag_le_sup_nnnorm S i
  have hM_pos : 0 < M := lt_of_lt_of_le hii hii_le_M
  set β : ℝ≥0 := 1 + 4 * σ ^ 2
  have hβ1 : 1 ≤ β := le_self_add
  have hβ_coe : (β : ℝ) = 1 + 4 * (σ : ℝ) ^ 2 := by push_cast [β]; rfl
  let U : Fin N → Ω → ℝ := fun n ω ↦ Z n ω i / √(S i i) + Z n ω i / √(S i i)
  have hU_sg : ∀ n : Fin N, HasSubgaussianMGF (U n) β μ := fun n ↦
    ((hsubG n).add_four_mul (hsubG n)).mono (by dsimp [β]; exact le_add_self)
  have hU_sq_eq : ∀ (n : Fin N) (ω : Ω), U n ω ^ 2 = 4 * (Z n ω i * Z n ω i) / S i i :=
    fun n ω ↦ by
      dsimp [U]
      rw [show Z n ω i / √(S i i) + Z n ω i / √(S i i) = (2 * Z n ω i) / √(S i i) by ring,
        div_pow, mul_pow, Real.sq_sqrt hii.le]
      ring
  have hU_mean : ∀ n : Fin N, ∫ ω, U n ω ^ 2 ∂μ = 4 := fun n ↦ by
    simp_rw [hU_sq_eq n]; rw [integral_div, integral_const_mul, hcov n]; field_simp [hii.ne']
  have hW_indep : iIndepFun (fun n ω ↦ U n ω ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ) μ := by
    have hg : ∀ n : Fin N, Measurable (fun v : J → ℝ ↦
        (v i / √(S i i) + v i / √(S i i)) ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ) := fun _ ↦ by fun_prop
    exact h_indep.comp _ hg
  set u : ℝ := δ / M
  have hu0 : 0 ≤ u := div_nonneg hδ0 hM_pos.le
  have hu_hi : u ≤ 24 * (β : ℝ) := by rw [div_le_iff₀ hM_pos, hβ_coe]; exact hδ_hi
  have hsub : {ω | δ ≤ |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i i - S i i|} ⊆
      {ω | 2 * u ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, (U n ω ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hid : TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i i - S i i =
        (S i i / 4) * ((N : ℝ)⁻¹ * ∑ n : Fin N, (U n ω ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ)) := by
      rw [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]
      simp only [Fintype.card_fin, star_trivial, smul_eq_mul]
      have hterm : ∀ n : Fin N, U n ω ^ 2 - ∫ ω', U n ω' ^ 2 ∂μ =
          4 * (Z n ω i * Z n ω i / S i i - 1) := fun n ↦ by rw [hU_mean n, hU_sq_eq n]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hii.ne', hN_pos.ne']
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < S i i / 4)] at hω
    have hδ_le := hω.trans (mul_le_mul_of_nonneg_right (show S i i / 4 ≤ M / 2 by linarith)
      (abs_nonneg _))
    dsimp [u]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2)] at hδ_le
    rw [mul_div_assoc', div_le_iff₀' hM_pos]; linarith
  refine (measureReal_mono hsub).trans ((measureReal_mean_sq_sub_ge_le hN hβ1 hW_indep hU_sg hu0
    hu_hi).trans_eq ?_)
  congr 2; rw [hβ_coe]; exact neg_mul_div_sup_sq_eq_ravikumarScale hM_pos

/-- **General entrywise tail bound for empirical second-moment matrices**: for `N ≥ 1`
independent sample vectors `Z : Fin N → Ω → J → ℝ` whose standardized coordinates `i` and `j` are
`(σ ^ 2)`-sub-Gaussian with `S i i > 0`, `S j j > 0`, and cross-moment `S i j`, every threshold
`0 ≤ δ ≤ 24 * (1 + 4 * σ ^ 2) * max_k |S k k|` satisfies
`μ.real {ω | δ ≤ |sampleSecondMoment Z i j - S i j|} ≤ 4 * exp (-N * δ ^ 2 / γ_* ^ 2)`. -/
theorem measureReal_abs_sampleSecondMoment_sub_ge_le {J : Type*} [Fintype J]
    {N : ℕ} (hN : 1 ≤ N) {Z : Fin N → Ω → J → ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0}
    (h_indep : iIndepFun Z μ) {i j : J} (hii : 0 < S i i) (hjj : 0 < S j j)
    (hcov : ∀ n : Fin N, ∫ ω, Z n ω i * Z n ω j ∂μ = S i j)
    (hsubGi : ∀ n : Fin N, HasSubgaussianMGF (fun ω ↦ Z n ω i / √(S i i)) (σ ^ 2) μ)
    (hsubGj : ∀ n : Fin N, HasSubgaussianMGF (fun ω ↦ Z n ω j / √(S j j)) (σ ^ 2) μ)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ 24 * (1 + 4 * (σ : ℝ) ^ 2) * ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)) :
    μ.real {ω | δ ≤ |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} ≤
      4 * Real.exp (-(N : ℝ) * δ ^ 2 / sampleSecondMomentRavikumarScale S σ ^ 2) := by
  set M : ℝ := ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)
  have hii_le_M : S i i ≤ M := diag_le_sup_nnnorm S i
  have hjj_le_M : S j j ≤ M := diag_le_sup_nnnorm S j
  have hM_pos : 0 < M := lt_of_lt_of_le hii hii_le_M
  have hsqrt_le_M : √(S i i) * √(S j j) ≤ M :=
    (mul_le_mul (Real.sqrt_le_sqrt hii_le_M) (Real.sqrt_le_sqrt hjj_le_M)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hM_pos.le)
  set β : ℝ≥0 := 1 + 4 * σ ^ 2
  have hβ1 : 1 ≤ β := le_self_add
  have hβ_coe : (β : ℝ) = 1 + 4 * (σ : ℝ) ^ 2 := by push_cast [β]; rfl
  let Upos : Fin N → Ω → ℝ := fun n ω ↦ Z n ω i / √(S i i) + Z n ω j / √(S j j)
  let Uneg : Fin N → Ω → ℝ := fun n ω ↦ Z n ω i / √(S i i) - Z n ω j / √(S j j)
  have hUpos_sg : ∀ n : Fin N, HasSubgaussianMGF (Upos n) β μ := fun n ↦
    ((hsubGi n).add_four_mul (hsubGj n)).mono (by dsimp [β]; exact le_add_self)
  have hUneg_sg : ∀ n : Fin N, HasSubgaussianMGF (Uneg n) β μ := fun n ↦
    ((hsubGi n).sub_four_mul (hsubGj n)).mono (by dsimp [β]; exact le_add_self)
  have hpol_mean : ∀ n : Fin N,
      ∫ ω, Upos n ω ^ 2 ∂μ - ∫ ω, Uneg n ω ^ 2 ∂μ =
        4 * S i j / (√(S i i) * √(S j j)) := fun n ↦ by
    have hdiff : (fun ω ↦ Upos n ω ^ 2 - Uneg n ω ^ 2) =
        fun ω ↦ 4 * (Z n ω i * Z n ω j) / (√(S i i) * √(S j j)) := by
      funext ω; dsimp [Upos, Uneg]
      field_simp [Real.sqrt_ne_zero'.mpr hii, Real.sqrt_ne_zero'.mpr hjj]; ring
    rw [← integral_sub ((hUpos_sg n).memLp 2).integrable_sq
      ((hUneg_sg n).memLp 2).integrable_sq, hdiff, integral_div, integral_const_mul, hcov n]
  have hWpos_indep : iIndepFun (fun n ω ↦ Upos n ω ^ 2 - ∫ ω', Upos n ω' ^ 2 ∂μ) μ := by
    have hg : ∀ n : Fin N, Measurable (fun v : J → ℝ ↦
        (v i / √(S i i) + v j / √(S j j)) ^ 2 - ∫ ω', Upos n ω' ^ 2 ∂μ) := fun _ ↦ by fun_prop
    exact h_indep.comp _ hg
  have hWneg_indep : iIndepFun (fun n ω ↦ Uneg n ω ^ 2 - ∫ ω', Uneg n ω' ^ 2 ∂μ) μ := by
    have hg : ∀ n : Fin N, Measurable (fun v : J → ℝ ↦
        (v i / √(S i i) - v j / √(S j j)) ^ 2 - ∫ ω', Uneg n ω' ^ 2 ∂μ) := fun _ ↦ by fun_prop
    exact h_indep.comp _ hg
  set u : ℝ := δ / M
  have hu0 : 0 ≤ u := div_nonneg hδ0 hM_pos.le
  have hu_hi : u ≤ 24 * (β : ℝ) := by rw [div_le_iff₀ hM_pos, hβ_coe]; exact hδ_hi
  have hsub : {ω | δ ≤ |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} ⊆
      {ω | 2 * u ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, (Upos n ω ^ 2 - ∫ ω', Upos n ω' ^ 2 ∂μ)|} ∪
        {ω | 2 * u ≤ |(N : ℝ)⁻¹ * ∑ n : Fin N, (Uneg n ω ^ 2 - ∫ ω', Uneg n ω' ^ 2 ∂μ)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set Apos : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, (Upos n ω ^ 2 - ∫ ω', Upos n ω' ^ 2 ∂μ)
    set Aneg : ℝ := (N : ℝ)⁻¹ * ∑ n : Fin N, (Uneg n ω ^ 2 - ∫ ω', Uneg n ω' ^ 2 ∂μ)
    have hid : TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j =
        (√(S i i) * √(S j j) / 4) * (Apos - Aneg) := by
      rw [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum]
      simp only [Fintype.card_fin, star_trivial, smul_eq_mul]
      have hterm : ∀ n : Fin N,
          (Upos n ω ^ 2 - ∫ ω', Upos n ω' ^ 2 ∂μ) -
              (Uneg n ω ^ 2 - ∫ ω', Uneg n ω' ^ 2 ∂μ) =
            4 * (Z n ω i * Z n ω j - S i j) / (√(S i i) * √(S j j)) := fun n ↦ by
        rw [show (Upos n ω ^ 2 - ∫ ω', Upos n ω' ^ 2 ∂μ) -
            (Uneg n ω ^ 2 - ∫ ω', Uneg n ω' ^ 2 ∂μ) = (Upos n ω ^ 2 - Uneg n ω ^ 2) -
            (∫ ω', Upos n ω' ^ 2 ∂μ - ∫ ω', Uneg n ω' ^ 2 ∂μ) by ring, hpol_mean n]
        dsimp [Upos, Uneg]
        field_simp [Real.sqrt_ne_zero'.mpr hii, Real.sqrt_ne_zero'.mpr hjj]; ring
      rw [show Apos - Aneg = (N : ℝ)⁻¹ * ∑ n : Fin N,
          ((Upos n ω ^ 2 - ∫ ω', Upos n ω' ^ 2 ∂μ) -
            (Uneg n ω ^ 2 - ∫ ω', Uneg n ω' ^ 2 ∂μ)) by
        dsimp [Apos, Aneg]; rw [← mul_sub, ← Finset.sum_sub_distrib]]
      simp_rw [hterm]
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [(Real.sqrt_pos.mpr hii).ne', (Real.sqrt_pos.mpr hjj).ne', hN_pos.ne']
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < √(S i i) * √(S j j) / 4)] at hω
    have hδ_le := hω.trans (mul_le_mul (show √(S i i) * √(S j j) / 4 ≤ M / 4 by linarith)
      (abs_sub Apos Aneg) (abs_nonneg _) (by positivity))
    have h4u : 4 * u ≤ |Apos| + |Aneg| := by
      dsimp [u]; rw [mul_div_assoc', div_le_iff₀' hM_pos]; linarith
    by_contra! hlt; linarith [hlt.1, hlt.2]
  have hpos_le := measureReal_mean_sq_sub_ge_le hN hβ1 hWpos_indep hUpos_sg hu0 hu_hi
  have hneg_le := measureReal_mean_sq_sub_ge_le hN hβ1 hWneg_indep hUneg_sg hu0 hu_hi
  have hexp_eq : -(N : ℝ) * u ^ 2 / (128 * (β : ℝ) ^ 2) =
      -(N : ℝ) * δ ^ 2 / sampleSecondMomentRavikumarScale S σ ^ 2 := by
    rw [hβ_coe]; exact neg_mul_div_sup_sq_eq_ravikumarScale hM_pos
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hexp_eq ▸ hpos_le, hexp_eq ▸ hneg_le]

/-- Strict-threshold single-entry tail bound for empirical second-moment matrices:
`μ.real {ω | δ < |sampleSecondMoment Z i j - S i j|} ≤ 4 * exp (-N * δ ^ 2 / γ_* ^ 2)`. -/
theorem measureReal_abs_sampleSecondMoment_sub_gt_le {J : Type*} [Fintype J]
    {N : ℕ} (hN : 1 ≤ N) {Z : Fin N → Ω → J → ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0}
    (h_indep : iIndepFun Z μ) {i j : J} (hii : 0 < S i i) (hjj : 0 < S j j)
    (hcov : ∀ n : Fin N, ∫ ω, Z n ω i * Z n ω j ∂μ = S i j)
    (hsubGi : ∀ n : Fin N, HasSubgaussianMGF (fun ω ↦ Z n ω i / √(S i i)) (σ ^ 2) μ)
    (hsubGj : ∀ n : Fin N, HasSubgaussianMGF (fun ω ↦ Z n ω j / √(S j j)) (σ ^ 2) μ)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_hi : δ ≤ 24 * (1 + 4 * (σ : ℝ) ^ 2) * ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)) :
    μ.real {ω | δ < |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} ≤
      4 * Real.exp (-(N : ℝ) * δ ^ 2 / sampleSecondMomentRavikumarScale S σ ^ 2) := by
  have hsub : {ω | δ < |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} ⊆
      {ω | δ ≤ |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
  exact (measureReal_mono hsub).trans
    (measureReal_abs_sampleSecondMoment_sub_ge_le hN h_indep hii hjj hcov hsubGi hsubGj hδ0 hδ_hi)

private lemma two_mul_card_add_four_mul_card_lt_eq {J : Type*} [Fintype J]
    (e : J ≃ Fin (Fintype.card J)) :
    2 * (Fintype.card J : ℝ) +
        4 * ((Finset.univ.filter fun p : J × J ↦ e p.1 < e p.2).card : ℝ) =
      2 * (Fintype.card J : ℝ) ^ 2 := by
  classical
  let Slt : Finset (J × J) := Finset.univ.filter fun p : J × J ↦ e p.1 < e p.2
  let Sgt : Finset (J × J) := Finset.univ.filter fun p : J × J ↦ e p.2 < e p.1
  let Sdiag : Finset (J × J) := Finset.univ.filter fun p : J × J ↦ e p.1 = e p.2
  have hcard_diag : Sdiag.card = Fintype.card J := by
    have himg : Sdiag = Finset.univ.image (fun i : J ↦ (i, i)) := by
      ext ⟨i, j⟩
      simp only [Sdiag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, e.injective.eq_iff]
      exact ⟨fun h ↦ ⟨i, rfl, h⟩, fun ⟨k, hk1, hk2⟩ ↦ hk1.symm.trans hk2⟩
    rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_univ]
  have hcard_gt : Sgt.card = Slt.card := by
    have himg : Sgt = Slt.image Prod.swap := by
      ext ⟨i, j⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨j, i, h, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab⟩
    rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdisj1 : Disjoint Sdiag Slt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_lt h2
  have hdisj2 : Disjoint (Sdiag ∪ Slt) Sgt := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.symm.not_lt h2,
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2⟩
  have hunion : (Sdiag ∪ Slt) ∪ Sgt = (Finset.univ : Finset (J × J)) := by
    ext p; simp only [Sdiag, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy (e p.1) (e p.2) with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  have hpart : Sdiag.card + Slt.card + Sgt.card = Fintype.card J * Fintype.card J := by
    have hc := congr_arg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ, Fintype.card_prod] at hc
  have hpart_real : (Sdiag.card : ℝ) + (Slt.card : ℝ) + (Sgt.card : ℝ) =
      (Fintype.card J : ℝ) * (Fintype.card J : ℝ) := by exact_mod_cast hpart
  rw [hcard_diag, hcard_gt] at hpart_real
  linarith [sq (Fintype.card J : ℝ)]

/-- **Uniform entrywise bad-event upper bound (half-prefactor)**: under independent samples with
`(σ ^ 2)`-sub-Gaussian standardized coordinates and sample size satisfying
`0 < τ * log |J| + log 4 ≤ 2 * N`, the symmetric unordered-pair union bound yields
`μ.real {ω | ∃ i j, errorRadius < |sampleSecondMoment Z i j - S i j|} ≤ (1 / 2) * |J| ^ (2 - τ)`.
-/
theorem measureReal_sampleSecondMoment_sub_gt_le_half {J : Type*} [Fintype J] [Nonempty J]
    {N : ℕ} {Z : Fin N → Ω → J → ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0} {τ : ℝ}
    (h_indep : iIndepFun Z μ)
    (hdiag : ∀ i : J, 0 < S i i)
    (hcov : ∀ (n : Fin N) (i j : J), ∫ ω, Z n ω i * Z n ω j ∂μ = S i j)
    (hsubG : ∀ (n : Fin N) (i : J), HasSubgaussianMGF (fun ω ↦ Z n ω i / √(S i i)) (σ ^ 2) μ)
    (hA_pos : 0 < τ * Real.log (Fintype.card J : ℝ) + Real.log 4)
    (hN : τ * Real.log (Fintype.card J : ℝ) + Real.log 4 ≤ 2 * (N : ℝ)) :
    μ.real {ω | ∃ i j : J, sampleSecondMomentErrorRadius S σ τ N <
        |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} ≤
      (1 / 2) * (Fintype.card J : ℝ) ^ ((2 : ℝ) - τ) := by
  classical
  have hN_pos_real : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp hN_pos_real)
  set A : ℝ := τ * Real.log (Fintype.card J : ℝ) + Real.log 4
  set δ : ℝ := sampleSecondMomentErrorRadius S σ τ N
  set γ : ℝ := sampleSecondMomentRavikumarScale S σ
  set M : ℝ := ↑(Finset.univ.sup fun k : J ↦ ‖S k k‖₊)
  have ⟨i₀⟩ := ‹Nonempty J›
  have hγ_pos : 0 < γ := sampleSecondMomentRavikumarScale_pos σ ⟨i₀, (hdiag i₀).ne'⟩
  have hδ0 : 0 ≤ δ := sampleSecondMomentErrorRadius_nonneg S σ τ N
  have hsqrt_le : √(A / (N : ℝ)) ≤ √2 :=
    Real.sqrt_le_sqrt ((div_le_iff₀ hN_pos_real).mpr (by linarith))
  have hδ_hi : δ ≤ 24 * (1 + 4 * (σ : ℝ) ^ 2) * M := by
    have h1 : δ ≤ γ * √2 :=
      mul_le_mul_of_nonneg_left hsqrt_le (sampleSecondMomentRavikumarScale_nonneg S σ)
    have h2 : γ * √2 = 16 * (1 + 4 * (σ : ℝ) ^ 2) * M := by
      dsimp [γ]; rw [sampleSecondMomentRavikumarScale_def]
      calc 8 * √2 * (1 + 4 * (σ : ℝ) ^ 2) * M * √2
          = 8 * (√2 * √2) * (1 + 4 * (σ : ℝ) ^ 2) * M := by ring
        _ = 16 * (1 + 4 * (σ : ℝ) ^ 2) * M := by rw [Real.mul_self_sqrt zero_le_two]; ring
    nlinarith [NNReal.coe_nonneg (Finset.univ.sup fun k : J ↦ ‖S k k‖₊), sq_nonneg (σ : ℝ)]
  have hexp_eq : Real.exp (-(N : ℝ) * δ ^ 2 / γ ^ 2) = Real.exp (-A) := by
    congr 1; dsimp [δ]
    rw [sampleSecondMomentErrorRadius_def, mul_pow,
      Real.sq_sqrt (div_nonneg hA_pos.le hN_pos_real.le)]
    change -(N : ℝ) * (γ ^ 2 * (A / (N : ℝ))) / γ ^ 2 = -A
    field_simp [hγ_pos.ne', hN_pos_real.ne']
  have hS_symm : ∀ i j : J, S i j = S j i := fun i j ↦ by
    rw [← hcov ⟨0, hN1⟩ i j, ← hcov ⟨0, hN1⟩ j i]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
  let E : J → J → Set Ω := fun i j ↦
    {ω | δ < |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|}
  have hE_symm : ∀ i j : J, E i j = E j i := fun i j ↦ by
    ext ω; dsimp [E]
    have hsm : TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j =
        TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) j i := by
      simp only [TauCeti.sampleSecondMoment_apply, star_trivial, mul_comm]
    rw [hsm, hS_symm i j]
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let Slt : Finset (J × J) := Finset.univ.filter fun p : J × J ↦ e p.1 < e p.2
  have hcover : {ω | ∃ i j : J, δ <
      |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} ⊆
      (⋃ i ∈ (Finset.univ : Finset J), E i i) ∪ (⋃ p ∈ Slt, E p.1 p.2) := by
    rintro ω ⟨i, j, hω⟩
    simp only [mem_union, mem_iUnion]
    rcases lt_trichotomy (e i) (e j) with hij | heq | hji
    · exact Or.inr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hω⟩
    · obtain rfl := e.injective heq; exact Or.inl ⟨i, Finset.mem_univ i, hω⟩
    · exact Or.inr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hE_symm j i ▸ hω⟩
  have hdiag_sum : ∑ i ∈ (Finset.univ : Finset J), μ.real (E i i) ≤
      (Fintype.card J : ℝ) * (2 * Real.exp (-A)) := by
    refine (Finset.sum_le_sum (g := fun _ : J ↦ 2 * Real.exp (-A)) fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsub_i : E i i ⊆
        {ω | δ ≤ |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i i - S i i|} := by
      intro ω hω; simp only [E, Set.mem_ofPred_eq] at hω ⊢; exact hω.le
    exact (measureReal_mono hsub_i).trans
      ((measureReal_abs_sampleSecondMoment_diag_sub_ge_le hN1 h_indep (hdiag i)
        (fun n ↦ hcov n i i) (fun n ↦ hsubG n i) hδ0 hδ_hi).trans_eq (by rw [hexp_eq]))
  have hoff_sum : ∑ p ∈ Slt, μ.real (E p.1 p.2) ≤ (Slt.card : ℝ) * (4 * Real.exp (-A)) :=
    (Finset.sum_le_sum fun p _ ↦
      (measureReal_abs_sampleSecondMoment_sub_gt_le hN1 h_indep (hdiag p.1) (hdiag p.2)
        (fun n ↦ hcov n p.1 p.2) (fun n ↦ hsubG n p.1) (fun n ↦ hsubG n p.2) hδ0
        hδ_hi).trans_eq (by rw [hexp_eq])).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have hp_pos : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hexp_A : Real.exp (-A) = (1 / 4 : ℝ) * (Fintype.card J : ℝ) ^ (-τ) := by
    dsimp [A]
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 4), Real.exp_log (by norm_num : (0 : ℝ) < 4),
      Real.rpow_def_of_pos hp_pos,
      show -(τ * Real.log (Fintype.card J : ℝ)) = Real.log (Fintype.card J : ℝ) * -τ by ring]
    ring
  calc μ.real {ω | ∃ i j : J, δ <
          |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|}
      ≤ μ.real ((⋃ i ∈ (Finset.univ : Finset J), E i i) ∪ (⋃ p ∈ Slt, E p.1 p.2)) :=
        measureReal_mono hcover
    _ ≤ (∑ i ∈ (Finset.univ : Finset J), μ.real (E i i)) + ∑ p ∈ Slt, μ.real (E p.1 p.2) :=
        (measureReal_union_le _ _).trans
          (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))
    _ ≤ (Fintype.card J : ℝ) * (2 * Real.exp (-A)) + (Slt.card : ℝ) * (4 * Real.exp (-A)) :=
        add_le_add hdiag_sum hoff_sum
    _ = 2 * (Fintype.card J : ℝ) ^ 2 * ((1 / 4 : ℝ) * (Fintype.card J : ℝ) ^ (-τ)) := by
        rw [show (Fintype.card J : ℝ) * (2 * Real.exp (-A)) +
              (Slt.card : ℝ) * (4 * Real.exp (-A)) =
            (2 * (Fintype.card J : ℝ) + 4 * (Slt.card : ℝ)) * Real.exp (-A) by ring,
          two_mul_card_add_four_mul_card_lt_eq e, hexp_A]
    _ = (1 / 2) * (Fintype.card J : ℝ) ^ ((2 : ℝ) - τ) := by
        rw [ ← Real.rpow_two, show 2 * (Fintype.card J : ℝ) ^ (2 : ℝ) *
            ((1 / 4 : ℝ) * (Fintype.card J : ℝ) ^ (-τ)) =
          (1 / 2) * ((Fintype.card J : ℝ) ^ (2 : ℝ) * (Fintype.card J : ℝ) ^ (-τ)) by ring,
          ← Real.rpow_add hp_pos, sub_eq_add_neg]

/-- **Strict uniform entrywise bad-event tail bound for empirical second-moment matrices**: under
independent samples with `(σ ^ 2)`-sub-Gaussian standardized coordinates and
`0 < τ * log |J| + log 4 ≤ 2 * N`, the probability that any entry of the empirical second-moment
matrix deviates from `S` by more than `sampleSecondMomentErrorRadius S σ τ N` is strictly less
than `|J| ^ (2 - τ)`. -/
theorem measureReal_sampleSecondMoment_sub_gt_lt {J : Type*} [Fintype J] [Nonempty J]
    {N : ℕ} {Z : Fin N → Ω → J → ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0} {τ : ℝ}
    (h_indep : iIndepFun Z μ)
    (hdiag : ∀ i : J, 0 < S i i)
    (hcov : ∀ (n : Fin N) (i j : J), ∫ ω, Z n ω i * Z n ω j ∂μ = S i j)
    (hsubG : ∀ (n : Fin N) (i : J), HasSubgaussianMGF (fun ω ↦ Z n ω i / √(S i i)) (σ ^ 2) μ)
    (hA_pos : 0 < τ * Real.log (Fintype.card J : ℝ) + Real.log 4)
    (hN : τ * Real.log (Fintype.card J : ℝ) + Real.log 4 ≤ 2 * (N : ℝ)) :
    μ.real {ω | ∃ i j : J, sampleSecondMomentErrorRadius S σ τ N <
        |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} <
      (Fintype.card J : ℝ) ^ ((2 : ℝ) - τ) := by
  have hle := measureReal_sampleSecondMoment_sub_gt_le_half h_indep hdiag hcov hsubG hA_pos hN
  have hp_pos : 0 < (Fintype.card J : ℝ) ^ ((2 : ℝ) - τ) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  linarith

/-- **Uniform high-probability entrywise concentration for empirical second-moment matrices**:
under independent samples with `(σ ^ 2)`-sub-Gaussian standardized coordinates and
`0 < τ * log |J| + log 4 ≤ 2 * N`, the empirical second-moment matrix approximates `S` within
`sampleSecondMomentErrorRadius S σ τ N` across all entries `(i, j)` simultaneously with
probability strictly greater than `1 - |J| ^ (2 - τ)`. -/
theorem measureReal_forall_abs_sampleSecondMoment_sub_le {J : Type*} [Fintype J] [Nonempty J]
    {N : ℕ} {Z : Fin N → Ω → J → ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0} {τ : ℝ}
    (h_indep : iIndepFun Z μ)
    (hdiag : ∀ i : J, 0 < S i i)
    (hcov : ∀ (n : Fin N) (i j : J), ∫ ω, Z n ω i * Z n ω j ∂μ = S i j)
    (hsubG : ∀ (n : Fin N) (i : J), HasSubgaussianMGF (fun ω ↦ Z n ω i / √(S i i)) (σ ^ 2) μ)
    (hA_pos : 0 < τ * Real.log (Fintype.card J : ℝ) + Real.log 4)
    (hN : τ * Real.log (Fintype.card J : ℝ) + Real.log 4 ≤ 2 * (N : ℝ)) :
    1 - (Fintype.card J : ℝ) ^ ((2 : ℝ) - τ) <
      μ.real {ω | ∀ i j : J,
        |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j| ≤
          sampleSecondMomentErrorRadius S σ τ N} := by
  set G : Set Ω := {ω | ∀ i j : J,
    |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j| ≤
      sampleSecondMomentErrorRadius S σ τ N}
  have hcompl : Gᶜ = {ω | ∃ i j : J, sampleSecondMomentErrorRadius S σ τ N <
      |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j|} := by
    ext ω; simp only [G, mem_compl_iff, Set.mem_ofPred_eq]; push Not; rfl
  have hsubadd : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
    simpa only [G.union_compl_self, probReal_univ] using measureReal_union_le (μ := μ) G Gᶜ
  have hbad := measureReal_sampleSecondMoment_sub_gt_lt h_indep hdiag hcov hsubG hA_pos hN
  rw [← hcompl] at hbad
  linarith

/-- Positive-definite specialization of `measureReal_forall_abs_sampleSecondMoment_sub_le` for
`S.PosDef` and `0 ≤ τ` (which automatically ensure `0 < S i i` and `0 < τ * log |J| + log 4`). -/
theorem measureReal_forall_abs_sampleSecondMoment_sub_le_of_posDef
    {J : Type*} [Fintype J] [Nonempty J]
    {N : ℕ} {Z : Fin N → Ω → J → ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0} {τ : ℝ}
    (h_indep : iIndepFun Z μ)
    (hS : S.PosDef)
    (hcov : ∀ (n : Fin N) (i j : J), ∫ ω, Z n ω i * Z n ω j ∂μ = S i j)
    (hsubG : ∀ (n : Fin N) (i : J), HasSubgaussianMGF (fun ω ↦ Z n ω i / √(S i i)) (σ ^ 2) μ)
    (hτ : 0 ≤ τ)
    (hN : τ * Real.log (Fintype.card J : ℝ) + Real.log 4 ≤ 2 * (N : ℝ)) :
    1 - (Fintype.card J : ℝ) ^ ((2 : ℝ) - τ) <
      μ.real {ω | ∀ i j : J,
        |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j - S i j| ≤
          sampleSecondMomentErrorRadius S σ τ N} := by
  have hcard1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card J : ℝ) := Real.log_nonneg hcard1
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  exact measureReal_forall_abs_sampleSecondMoment_sub_le h_indep (fun _ ↦ hS.diag_pos) hcov hsubG
    (by nlinarith) hN

/-- Specialization of uniform entrywise covariance concentration to `Matrix.sampleCovariance` for
a random data matrix `X : Ω → Matrix J (Fin N) ℝ` with independent columns. -/
theorem measureReal_forall_abs_sampleCovariance_sub_le
    {J : Type*} [Fintype J] [Nonempty J]
    {N : ℕ} {X : Ω → Matrix J (Fin N) ℝ} {S : Matrix J J ℝ} {σ : ℝ≥0} {τ : ℝ}
    (h_indep : iIndepFun (fun (n : Fin N) ω (i : J) ↦ X ω i n) μ)
    (hdiag : ∀ i : J, 0 < S i i)
    (hcov : ∀ (n : Fin N) (i j : J), ∫ ω, X ω i n * X ω j n ∂μ = S i j)
    (hsubG : ∀ (n : Fin N) (i : J), HasSubgaussianMGF (fun ω ↦ X ω i n / √(S i i)) (σ ^ 2) μ)
    (hA_pos : 0 < τ * Real.log (Fintype.card J : ℝ) + Real.log 4)
    (hN : τ * Real.log (Fintype.card J : ℝ) + Real.log 4 ≤ 2 * (N : ℝ)) :
    1 - (Fintype.card J : ℝ) ^ ((2 : ℝ) - τ) <
      μ.real {ω | ∀ i j : J,
        |Matrix.sampleCovariance (X ω) i j - S i j| ≤
          sampleSecondMomentErrorRadius S σ τ N} := by
  simpa only [Matrix.sampleCovariance_eq_sampleSecondMoment] using
    measureReal_forall_abs_sampleSecondMoment_sub_le h_indep hdiag hcov hsubG hA_pos hN

end Concentration

/-! ### 4. Constructive Rademacher non-vacuity witness -/

section NonVacuity

/-- **Constructive two-dimensional Rademacher non-vacuity witness**: on the nontrivial three-sample
product coin space `Fin 3 → Fin 2 → Bool`, mutually independent Rademacher vectors instantiate all
hypotheses of `measureReal_forall_abs_sampleSecondMoment_sub_le_of_posDef` with covariance
`1 : Matrix (Fin 2) (Fin 2) ℝ`, sub-Gaussian parameter `σ = 1`, and tail parameter `τ = 3`,
yielding an explicit uniform entrywise error bound holding with probability strictly above `1 / 2`.
-/
theorem exists_rademacher_sampleSecondMoment_concentration_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (Z : Fin 3 → Ω → Fin 2 → ℝ),
      iIndepFun Z μ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (∀ (n : Fin 3) (i j : Fin 2),
        ∫ ω, Z n ω i * Z n ω j ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) ∧
      (∀ (n : Fin 3) (i : Fin 2),
        HasSubgaussianMGF (fun ω ↦ Z n ω i / √((1 : Matrix (Fin 2) (Fin 2) ℝ) i i)) (1 ^ 2) μ) ∧
      3 * Real.log (Fintype.card (Fin 2) : ℝ) + Real.log 4 ≤ 2 * (3 : ℝ) ∧
      (1 / 2 : ℝ) < μ.real {ω | ∀ i j : Fin 2,
        |TauCeti.sampleSecondMoment (fun n k ↦ Z n ω k) i j -
            (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
          sampleSecondMomentErrorRadius (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 3 3} := by
  let ν : Measure (Fin 2 → Bool) := rademacherProductMeasure (Fin 2)
  let μ : Measure (Fin 3 → Fin 2 → Bool) := Measure.pi fun _ : Fin 3 ↦ ν
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ψ : (Fin 2 → Bool) → Fin 2 → ℝ := fun v i ↦ φ (v i)
  let Z : Fin 3 → (Fin 3 → Fin 2 → Bool) → Fin 2 → ℝ := fun n ω ↦ ψ (ω n)
  have hψ_meas : Measurable ψ := Measurable.of_discrete
  have h_indep : iIndepFun Z μ := iIndepFun_pi fun _ ↦ hψ_meas.aemeasurable
  have hposDef : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial]
    rcases ne_or_eq (x 0) 0 with h0 | h0
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1)]
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      nlinarith [mul_self_nonneg (x 0), mul_self_pos.mpr h1]
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hcoord_indep : iIndepFun (fun (i : Fin 2) (v : Fin 2 → Bool) ↦ φ (v i)) ν := by
    dsimp [ν]; rw [rademacherProductMeasure_def]
    exact iIndepFun_pi fun _ ↦ hφ_meas.aemeasurable
  have hcoord_mean : ∀ i : Fin 2, ∫ v, φ (v i) ∂ν = 0 := fun i ↦ by
    let μ₀ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    have hmap : ∫ v : Fin 2 → Bool, φ (v i) ∂Measure.pi (fun _ : Fin 2 ↦ μ₀) = ∫ b, φ b ∂μ₀ := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) i).map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable).symm
    dsimp [ν]; rw [rademacherProductMeasure_def, hmap]; dsimp [μ₀, φ]
    rw [integral_bernoulliMeasure]; norm_num
  have hcov : ∀ (n : Fin 3) (i j : Fin 2),
      ∫ ω, Z n ω i * Z n ω j ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun n i j ↦ by
    let g : (Fin 2 → Bool) → ℝ := fun v ↦ φ (v i) * φ (v j)
    have hg_meas : Measurable g := Measurable.of_discrete
    have hmap : ∫ ω : Fin 3 → Fin 2 → Bool, g (ω n) ∂μ = ∫ v, g v ∂ν := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin 3 ↦ ν) n).map_eq]
      exact (integral_map (measurable_pi_apply n).aemeasurable hg_meas.aestronglyMeasurable).symm
    change ∫ ω, g (ω n) ∂μ = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [hmap]
    by_cases hij : i = j
    · subst hij
      have h1 : g = fun _ ↦ (1 : ℝ) := by funext v; dsimp [g, φ]; cases v i <;> norm_num
      rw [h1, integral_const, probReal_univ, smul_eq_mul, one_mul, Matrix.one_apply_eq]
    · have hind := hcoord_indep.indepFun hij
      dsimp [g]
      rw [hind.integral_fun_mul_eq_mul_integral
        (hφ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hφ_meas.comp (measurable_pi_apply j)).aestronglyMeasurable,
        hcoord_mean i, hcoord_mean j, mul_zero, Matrix.one_apply_ne hij]
  have hsubG : ∀ (n : Fin 3) (i : Fin 2),
      HasSubgaussianMGF (fun ω ↦ Z n ω i / √((1 : Matrix (Fin 2) (Fin 2) ℝ) i i)) (1 ^ 2) μ :=
    fun n i ↦ by
      have hcoord_sg : HasSubgaussianMGF (fun v : Fin 2 → Bool ↦ φ (v i)) 1 ν := by
        simpa [rademacherEuclideanVec_apply, φ] using
          (isSubgaussianVec_rademacherEuclideanVec (Fin 2)).hasSubgaussianMGF_coord_euclideanSpace i
      have hpull : HasSubgaussianMGF (fun ω : Fin 3 → Fin 2 → Bool ↦ φ (ω n i)) 1 μ := by
        have hmp := (measurePreserving_eval (fun _ : Fin 3 ↦ ν) n).map_eq
        exact HasSubgaussianMGF.of_map (measurable_pi_apply n).aemeasurable
          (by rwa [hmp])
      simpa only [Z, ψ, Matrix.one_apply_eq, Real.sqrt_one, div_one, one_pow] using hpull
  have hN_cond : 3 * Real.log (Fintype.card (Fin 2) : ℝ) + Real.log 4 ≤ 2 * (3 : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    simp only [Fintype.card_fin, Nat.cast_ofNat, h4, Real.log_pow]
    linarith
  have hprob := measureReal_forall_abs_sampleSecondMoment_sub_le_of_posDef
    h_indep hposDef hcov hsubG (by norm_num : (0 : ℝ) ≤ 3) hN_cond
  have hrpow : (Fintype.card (Fin 2) : ℝ) ^ ((2 : ℝ) - 3) = 1 / 2 := by
    simp only [Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) - 3 = -(1 : ℝ) by norm_num]
    rw [Real.rpow_neg zero_le_two, Real.rpow_one]; norm_num
  rw [hrpow, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hprob
  exact ⟨Fin 3 → Fin 2 → Bool, inferInstance, inferInstance, μ, inferInstance, Z,
    h_indep, hposDef, hcov, hsubG, hN_cond, hprob⟩

end NonVacuity

end ProbabilityTheory
