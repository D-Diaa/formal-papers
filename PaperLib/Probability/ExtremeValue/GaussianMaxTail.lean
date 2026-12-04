module

public import PaperLib.Probability.GaussianTail.NormalComparison

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Lower-Tail Asymptotics for Maxima of Dependent Gaussian Vectors

This module formalizes unconditional lower-tail bounds and high-dimensional vanishing-probability
asymptotics for the coordinatewise maximum $\max_{1 \le i \le N} X_i$ of centered multivariate
Gaussian random vectors $X \sim \mathcal{N}(0, S)$ with equal marginal variances
$S_{ii} = \sigma^2$, under standard Lean axioms:

1. **Equicorrelated and Slepian-dominated lower-tail bounds**:
   `PaperLib.ProbabilityTheory.probReal_forall_le_equicorrMatrix_le`,
   `PaperLib.ProbabilityTheory.probReal_forall_le_multivariateGaussian_le_of_corr_le`, and
   `PaperLib.ProbabilityTheory.exists_const_probReal_forall_le_multivariateGaussian_le_of_corr_le`
   combine Slepian's normal comparison inequality and the one-dimensional Gaussian mixture
   representation of equicorrelated vectors (`PaperLib.Probability.GaussianTail.NormalComparison`)
   with Mills' ratio bounds (`PaperLib.Probability.GaussianTail.MillsRatio`) to derive explicit and
   polynomial-decay lower-tail bounds whenever off-diagonal covariances satisfy $S_{ij} \le
   \rho_0 \sigma^2$ with $\rho_0 \in (0, 1)$.
2. **High-dimensional lower-tail asymptotics below the $\sqrt{2 \log N}$ threshold**:
   `PaperLib.ProbabilityTheory.tendsto_prob_max_gaussian_le_zero_of_corr_le` proves unconditionally
   that under a uniform correlation cap $\rho_0 \in (0, 1)$,
   $\mathbb{P}(\max_i X_{p,i} \le \delta_0 \sigma_p \sqrt{2(1-\rho_0)\log N_p}) \to 0$ as
   $N_p \to \infty$; `PaperLib.ProbabilityTheory.tendsto_prob_max_gaussian_le_zero_of_corr_lt`
   deduces that whenever the off-diagonal correlation bound $\rho_p \to 0$,
   $\mathbb{P}(\max_i X_{p,i} \le (1 - \varepsilon) \sigma_p \sqrt{2 \log N_p}) \to 0$ for every
   $\varepsilon \in (0, 1)$.
3. **Independent case and equicorrelated sharpness**:
   `PaperLib.ProbabilityTheory.tendsto_prob_max_gaussian_le_zero_of_smul_one` handles the
   uncorrelated case $S_p = \sigma_p^2 I_{N_p}$ directly via coordinate independence, while
   `PaperLib.ProbabilityTheory.half_le_prob_max_gaussian_of_const_cov` and
   `PaperLib.ProbabilityTheory.not_tendsto_prob_max_gaussian_zero_of_corr_eq_one` show that at unit
   correlation $\rho_p \equiv 1$ ($S_{p,ij} = \sigma_p^2$), the lower-tail probability stays at
   least $1/2$ and fails to converge to $0$.

## Main declarations

* `PaperLib.ProbabilityTheory.probReal_forall_le_equicorrMatrix_le`,
  `PaperLib.ProbabilityTheory.probReal_forall_le_multivariateGaussian_le_of_corr_le`,
  `PaperLib.ProbabilityTheory.exists_const_probReal_forall_le_multivariateGaussian_le_of_corr_le`.
* `PaperLib.ProbabilityTheory.tendsto_prob_max_gaussian_le_zero_of_corr_le`,
  `PaperLib.ProbabilityTheory.tendsto_prob_max_gaussian_le_zero_of_corr_lt`.
* `PaperLib.ProbabilityTheory.tendsto_prob_max_gaussian_le_zero_of_smul_one`,
  `PaperLib.ProbabilityTheory.half_le_prob_max_gaussian_of_const_cov`,
  `PaperLib.ProbabilityTheory.not_tendsto_prob_max_gaussian_zero_of_corr_eq_one`.

## References

* D. Slepian, *The One-Sided Barrier Problem for Gaussian Noise*, Bell System Technical Journal
  **41** (1962), 463–501, DOI `10.1002/j.1538-7305.1962.tb02419.x`.
* S. M. Berman, *Limit Theorems for the Maximum Term in Stationary Sequences*, Annals of
  Mathematical Statistics **35** (1964), 502–516, DOI `10.1214/aoms/1177703551`.
* M. R. Leadbetter, G. Lindgren, and H. Rootzén, *Extremes and Related Properties of Random
  Sequences and Processes*, Springer-Verlag, New York, 1983, DOI `10.1007/978-1-4612-5449-2`.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs **148**, AMS, 2012, DOI `10.1090/mmono/148`.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

universe v

/-! ### 1. Equicorrelated and Slepian-Dominated Lower-Tail Bounds -/

private lemma measurableSet_forall_coord_le (N : ℕ) (t : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ t} := by
  have heq : {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ t} =
      ⋂ i : Fin N, (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) ⁻¹' Iic t := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (by fun_prop)

private lemma measureReal_forall_coord_le_eq_of_hasLaw {N : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin N)}
    (hX : HasLaw X μ P) (t : ℝ) :
    P.real {ω | ∀ i : Fin N, X ω i ≤ t} =
      μ.real {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ t} := by
  have hpre : {ω | ∀ i : Fin N, X ω i ≤ t} =
      X ⁻¹' {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ t} := rfl
  rw [hpre, Measure.real, Measure.real,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_forall_coord_le N t),
    hX.map_eq]

private lemma one_sub_pow_le_exp_neg_mul {a : ℝ} (ha1 : a ≤ 1) (n : ℕ) :
    (1 - a) ^ n ≤ Real.exp (-(n : ℝ) * a) := by
  have h1 : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  calc
    (1 - a) ^ n ≤ (Real.exp (-a)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr ha1) h1 n
    _ = Real.exp (-(n : ℝ) * a) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

private lemma map_smul_multivariateGaussian {N : ℕ} (σ : ℝ)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin N) ↦ σ • x) =
      multivariateGaussian 0 ((σ ^ 2) • S) := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ σ • x) := by fun_prop
  have hpsd : ((σ ^ 2) • S).PosSemidef := hS.smul (sq_nonneg σ)
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin N))
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hinner_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦ Complex.exp (↑⟪σ • x, t⟫ * Complex.I)) =
      fun x : EuclideanSpace ℝ (Fin N) ↦ Complex.exp (↑⟪x, σ • t⟫ * Complex.I) := by
    ext x
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [hinner_eq, ← charFun_apply, charFun_multivariateGaussian hS,
    charFun_multivariateGaussian hpsd]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hquad : (σ • t).ofLp ⬝ᵥ S *ᵥ (σ • t).ofLp = σ ^ 2 * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) := by
    have hof : (σ • t).ofLp = σ • t.ofLp := rfl
    rw [hof, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  rw [hquad]

private lemma probReal_forall_le_multivariateGaussian_smul {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef) (u : ℝ) :
    (multivariateGaussian 0 ((σ ^ 2) • S)).real
        {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ σ * u} =
      (multivariateGaussian 0 S).real
        {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ u} := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ σ • x) := by fun_prop
  have hpre : (fun x : EuclideanSpace ℝ (Fin N) ↦ σ • x) ⁻¹'
      {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ σ * u} =
      {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ u} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    exact forall_congr' fun i ↦ mul_le_mul_iff_right₀ hσ
  rw [← map_smul_multivariateGaussian σ hS, Measure.real,
    Measure.map_apply hmeas (measurableSet_forall_coord_le N (σ * u)), hpre, Measure.real]

/-- **Equicorrelated Gaussian maximum lower-tail bound**: for `0 ≤ ρ₀ < 1`, any threshold
`u : ℝ`, and any cutoff `c ≥ 0`,
`(multivariateGaussian 0 (equicorrMatrix N ρ₀)).real {x | ∀ i, x i ≤ u} ≤
  exp (-N * gaussianQ ((u + √ρ₀ * c) / √(1 - ρ₀))) + (1 / 2) * exp (-c ^ 2 / 2)`. -/
theorem probReal_forall_le_equicorrMatrix_le {N : ℕ} {ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₁ : ρ₀ < 1) (u : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (multivariateGaussian 0 (equicorrMatrix N ρ₀)).real
        {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ u} ≤
      Real.exp (-(N : ℝ) * gaussianQ ((u + Real.sqrt ρ₀ * c) / Real.sqrt (1 - ρ₀))) +
        (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) := by
  rw [probReal_forall_le_equicorrMatrix_eq N hρ₀ hρ₁ u]
  let f : ℝ → ℝ := fun g ↦
    (cdf (gaussianReal 0 1) ((u - Real.sqrt ρ₀ * g) / Real.sqrt (1 - ρ₀))) ^ N
  let a : ℝ := gaussianQ ((u + Real.sqrt ρ₀ * c) / Real.sqrt (1 - ρ₀))
  have hf_bound (g : ℝ) :
      f g ≤ Real.exp (-(N : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g := by
    by_cases hg : g < -c
    · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hg)]
      have hf1 : f g ≤ 1 := pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _)
      linarith [Real.exp_pos (-(N : ℝ) * a)]
    · push Not at hg
      rw [Set.indicator_of_notMem (by simp [not_lt.mpr hg]), add_zero]
      have harg : (u - Real.sqrt ρ₀ * g) / Real.sqrt (1 - ρ₀) ≤
          (u + Real.sqrt ρ₀ * c) / Real.sqrt (1 - ρ₀) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        nlinarith [Real.sqrt_nonneg ρ₀]
      have hcdf :
          cdf (gaussianReal 0 1) ((u - Real.sqrt ρ₀ * g) / Real.sqrt (1 - ρ₀)) ≤ 1 - a := by
        have hmono := monotone_cdf (gaussianReal 0 1) harg
        have hq : a = 1 - cdf (gaussianReal 0 1) ((u + Real.sqrt ρ₀ * c) / Real.sqrt (1 - ρ₀)) :=
          gaussianQ_eq_one_sub_cdf _
        linarith
      calc
        f g ≤ (1 - a) ^ N := pow_le_pow_left₀ (cdf_nonneg _ _) hcdf N
        _ ≤ Real.exp (-(N : ℝ) * a) := one_sub_pow_le_exp_neg_mul (gaussianQ_lt_one _).le N
  have hf_int : Integrable f (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun g ↦ ?_)
    · have hmeas : Measurable f :=
        (((monotone_cdf (gaussianReal 0 1)).measurable.comp
          ((measurable_const.sub (measurable_const.mul measurable_id)).div_const _)).pow_const N)
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cdf_nonneg _ _) _)]
      exact pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _)
  have hrhs_int : Integrable
      (fun g ↦ Real.exp (-(N : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g)
      (gaussianReal 0 1) :=
    (integrable_const _).add ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
  have hint_le :
      ∫ g, f g ∂gaussianReal 0 1 ≤
        Real.exp (-(N : ℝ) * a) + (gaussianReal 0 1).real (Set.Iio (-c)) := by
    calc
      ∫ g, f g ∂gaussianReal 0 1
          ≤ ∫ g, (Real.exp (-(N : ℝ) * a) + (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g)
              ∂gaussianReal 0 1 := integral_mono hf_int hrhs_int hf_bound
      _ = (∫ _, Real.exp (-(N : ℝ) * a) ∂gaussianReal 0 1) +
            ∫ g, (Set.Iio (-c)).indicator (fun _ ↦ (1 : ℝ)) g ∂gaussianReal 0 1 :=
          integral_add (integrable_const _) ((integrable_const (1 : ℝ)).indicator measurableSet_Iio)
      _ = Real.exp (-(N : ℝ) * a) + (gaussianReal 0 1).real (Set.Iio (-c)) := by
          simp [integral_indicator_const _ measurableSet_Iio]
  have htail : (gaussianReal 0 1).real (Set.Iio (-c)) ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) := by
    calc
      (gaussianReal 0 1).real (Set.Iio (-c))
          ≤ (gaussianReal 0 1).real (Set.Iic (-c)) := measureReal_mono Set.Iio_subset_Iic_self
      _ = gaussianQ c := by rw [← cdf_eq_real, ← gaussianQ_eq_cdf_neg]
      _ ≤ (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) := gaussianQ_le_half_mul_exp_neg_sq_div_two hc
  exact hint_le.trans (add_le_add_right htail _)

/-- **Slepian-dominated Gaussian maximum lower-tail bound**: if `S : Matrix (Fin N) (Fin N) ℝ` is
positive semidefinite with marginal variances `S i i = σ ^ 2` (`σ > 0`) and off-diagonal
covariances `S i j ≤ ρ₀ * σ ^ 2` (`0 ≤ ρ₀ < 1`), then for every `u : ℝ` and `c ≥ 0`,
`(multivariateGaussian 0 S).real {x | ∀ i, x i ≤ σ * u} ≤
  exp (-N * gaussianQ ((u + √ρ₀ * c) / √(1 - ρ₀))) + (1 / 2) * exp (-c ^ 2 / 2)`. -/
theorem probReal_forall_le_multivariateGaussian_le_of_corr_le {N : ℕ} {σ ρ₀ : ℝ}
    (hσ : 0 < σ) (hρ₀ : 0 ≤ ρ₀) (hρ₁ : ρ₀ < 1)
    {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : Fin N, S i i = σ ^ 2)
    (hoff : ∀ i j : Fin N, i ≠ j → S i j ≤ ρ₀ * σ ^ 2) (u : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (multivariateGaussian 0 S).real
        {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ σ * u} ≤
      Real.exp (-(N : ℝ) * gaussianQ ((u + Real.sqrt ρ₀ * c) / Real.sqrt (1 - ρ₀))) +
        (1 / 2 : ℝ) * Real.exp (-c ^ 2 / 2) := by
  have hequi_psd : ((σ ^ 2) • equicorrMatrix N ρ₀).PosSemidef :=
    (posSemidef_equicorrMatrix hρ₀ hρ₁.le).smul (sq_nonneg σ)
  have hslepian :
      (multivariateGaussian 0 S).real
          {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ σ * u} ≤
        (multivariateGaussian 0 ((σ ^ 2) • equicorrMatrix N ρ₀)).real
          {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, x i ≤ σ * u} := by
    refine probReal_forall_le_multivariateGaussian_le hS hequi_psd ?_ ?_ (fun _ ↦ σ * u)
    · intro i
      simp [hdiag i]
    · intro i j hij
      rw [Matrix.smul_apply, equicorrMatrix_apply, ite_eq_right hij, smul_eq_mul, mul_comm]
      exact hoff i j hij
  rw [probReal_forall_le_multivariateGaussian_smul hσ (posSemidef_equicorrMatrix hρ₀ hρ₁.le) u]
    at hslepian
  exact hslepian.trans (probReal_forall_le_equicorrMatrix_le hρ₀ hρ₁ u hc)

private lemma gaussianPDFReal_div_add_two_lt_gaussianQ {x : ℝ} (hx : 0 ≤ x) :
    gaussianPDFReal 0 1 x / (x + 2) < gaussianQ x := by
  have hsqrt : Real.sqrt (x ^ 2 + 4) ≤ x + 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsum_pos : 0 < Real.sqrt (x ^ 2 + 4) + x := by positivity
  have hden : Real.sqrt (x ^ 2 + 4) + x ≤ 2 * (x + 2) := by linarith
  have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 x := (gaussianPDFReal_pos 0 1 x one_ne_zero).le
  have hfrac : gaussianPDFReal 0 1 x / (x + 2) ≤
      2 * gaussianPDFReal 0 1 x / (Real.sqrt (x ^ 2 + 4) + x) := by
    have heq : gaussianPDFReal 0 1 x / (x + 2) = 2 * gaussianPDFReal 0 1 x / (2 * (x + 2)) := by
      have hx2 : x + 2 ≠ 0 := by linarith
      field_simp [hx2]
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hsum_pos hden
  exact hfrac.trans_lt (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x)

private lemma tendsto_rpow_mul_exp_neg_nat_mul_gaussianQ (ξ : ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ ξ * Real.exp (-(n : ℝ) * gaussianQ (β * Real.sqrt (2 * Real.log n))))
      atTop (𝓝 0) := by
  have hdiff_pos : 0 < 1 - β ^ 2 := by nlinarith
  set γ : ℝ := (1 - β ^ 2) / 2 with hγ_def
  have hγ_pos : 0 < γ := half_pos hdiff_pos
  have hlog_div :
      Tendsto (fun n : ℕ ↦ (2 * Real.sqrt (2 * Real.log n) + 2) / (n : ℝ) ^ γ)
        atTop (𝓝 0) := by
    have hlog_rpow : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / 2 : ℝ) / x ^ γ) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (1 / 2) hγ_pos).tendsto_div_nhds_zero
    have hinv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ γ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ γ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop)
      simpa only [mul_zero, div_eq_mul_inv] using h0.const_mul (2 : ℝ)
    have h1 : Tendsto
        (fun n : ℕ ↦ 2 * Real.sqrt 2 * ((Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ γ))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((hlog_rpow.comp tendsto_natCast_atTop_atTop).const_mul (2 * Real.sqrt 2))
    have hsum : Tendsto
        (fun n : ℕ ↦ 2 * Real.sqrt 2 * ((Real.log n) ^ (1 / 2 : ℝ) / (n : ℝ) ^ γ) +
          (2 : ℝ) / (n : ℝ) ^ γ) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add hinv
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    rw [Real.sqrt_mul zero_le_two, ← Real.sqrt_eq_rpow]
    ring
  have hev_lb : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ γ ≤
        (n : ℝ) * gaussianQ (β * Real.sqrt (2 * Real.log n)) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hlog_div.eventually_le_const one_half_pos]
      with n hn hdiv
    refine ⟨hn, ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    set x : ℝ := β * Real.sqrt (2 * Real.log n)
    have hx_nn : 0 ≤ x := mul_nonneg hβ₀ (Real.sqrt_nonneg _)
    have hx_le : x + 2 ≤ 2 * Real.sqrt (2 * Real.log n) + 2 := by
      have : β * Real.sqrt (2 * Real.log n) ≤ 2 * Real.sqrt (2 * Real.log n) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hden_le : x + 2 ≤ (n : ℝ) ^ γ := by
      have hγ_n_pos : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
      have h1 : 2 * Real.sqrt (2 * Real.log n) + 2 ≤ 1 / 2 * (n : ℝ) ^ γ := by
        rwa [div_le_iff₀ hγ_n_pos] at hdiv
      linarith
    have hexp_eq : Real.exp (-x ^ 2 / 2) = (n : ℝ) ^ (-β ^ 2) := by
      have hsq : x ^ 2 = β ^ 2 * (2 * Real.log n) := by
        dsimp only [x]
        rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hlog_nn)]
      rw [hsq, Real.rpow_def_of_pos hn_pos]
      congr 1
      ring
    have hq_lb : (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ ≤
        gaussianQ x := by
      have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ (-β ^ 2) := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← hexp_eq]
        congr 1
        ring_nf
      have h1 := (gaussianPDFReal_div_add_two_lt_gaussianQ hx_nn).le
      rw [hpdf] at h1
      have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ ≤
          (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ (-β ^ 2) / (x + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hden_le
      exact h2.trans h1
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ γ
        = (n : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ) := by
          have hpow : (n : ℝ) * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ = (n : ℝ) ^ γ := by
            calc (n : ℝ) * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 + -β ^ 2 - γ) := by
                  rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
              _ = (n : ℝ) ^ γ := by
                  congr 1
                  rw [hγ_def]
                  ring
          calc (Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ γ
              = (Real.sqrt (2 * Real.pi))⁻¹ *
                  ((n : ℝ) * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ) := by rw [hpow]
            _ = (n : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ (-β ^ 2) / (n : ℝ) ^ γ) := by
                ring
      _ ≤ (n : ℝ) * gaussianQ x := mul_le_mul_of_nonneg_left hq_lb hn_pos.le
  have hupper : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ ξ * Real.exp (-((Real.sqrt (2 * Real.pi))⁻¹ * (n : ℝ) ^ γ))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun y : ℝ ↦ y ^ (ξ / γ) * Real.exp (-((Real.sqrt (2 * Real.pi))⁻¹ * y)))
        atTop (𝓝 0) := by
      have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos)
      have hpow : Tendsto (fun y : ℝ ↦ y ^ (ξ / γ) * Real.exp (-(Real.sqrt (2 * Real.pi))⁻¹ * y))
          atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ξ / γ) _ hc
      refine hpow.congr fun y ↦ ?_
      ring_nf
    refine (hexp.comp ((tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp only [Function.comp_apply, ← Real.rpow_mul hn_pos.le]
    rw [mul_comm γ (ξ / γ), div_mul_cancel₀ _ hγ_pos.ne']
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hupper
  filter_upwards [hev_lb] with n ⟨_, hn_lb⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- **Polynomial lower-tail decay bound for dependent Gaussian maxima**: for every correlation
cap `ρ₀ ∈ (0, 1)`, threshold factor `δ₀ ∈ (0, 1)`, and exponent `ξ` strictly below
`((1 - ρ₀) / ρ₀) * (1 - δ₀) ^ 2`, there exists `C > 0` such that for every `N ≥ 2`, `σ > 0`, and
positive semidefinite `S : Matrix (Fin N) (Fin N) ℝ` with `S i i = σ ^ 2` and `S i j ≤ ρ₀ * σ ^ 2`
(`i ≠ j`), `(multivariateGaussian 0 S).real` on
`{x | ∀ i, x i ≤ σ * δ₀ * √(2 * (1 - ρ₀) * log N)}` is bounded by `C * N ^ (-ξ)`. -/
theorem exists_const_probReal_forall_le_multivariateGaussian_le_of_corr_le
    {ρ₀ δ₀ ξ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ < 1) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ < 1)
    (hξ₀ : 0 < ξ) (hξ₁ : ξ < (1 - ρ₀) / ρ₀ * (1 - δ₀) ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 2 ≤ N →
        ∀ {σ : ℝ}, 0 < σ →
          ∀ {S : Matrix (Fin N) (Fin N) ℝ}, S.PosSemidef →
            (∀ i : Fin N, S i i = σ ^ 2) →
            (∀ i j : Fin N, i ≠ j → S i j ≤ ρ₀ * σ ^ 2) →
            (multivariateGaussian 0 S).real
                {x : EuclideanSpace ℝ (Fin N) |
                  ∀ i : Fin N, x i ≤ σ * δ₀ * Real.sqrt (2 * (1 - ρ₀) * Real.log N)} ≤
              C * (N : ℝ) ^ (-ξ) := by
  have h1mρ_pos : 0 < 1 - ρ₀ := sub_pos.mpr hρ₁
  set θ : ℝ := Real.sqrt (ξ * ρ₀ / (1 - ρ₀)) with hθ_def
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_sq : θ ^ 2 = ξ * ρ₀ / (1 - ρ₀) := Real.sq_sqrt (by positivity)
  have hθ_lt : θ < 1 - δ₀ := by
    have h1 : ξ * ρ₀ / (1 - ρ₀) < (1 - δ₀) ^ 2 := by
      rw [div_lt_iff₀ h1mρ_pos]
      nlinarith [mul_div_cancel₀ (1 - ρ₀) hρ₀.ne',
        show (1 - ρ₀) / ρ₀ * (1 - δ₀) ^ 2 * ρ₀ = (1 - ρ₀) * (1 - δ₀) ^ 2 by
          field_simp [hρ₀.ne']]
    have h2 : θ < Real.sqrt ((1 - δ₀) ^ 2) := by
      rw [hθ_def]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    rwa [Real.sqrt_sq (sub_nonneg.mpr hδ₁.le)] at h2
  have hβ₀ : 0 ≤ δ₀ + θ := by linarith
  have hβ₁ : δ₀ + θ < 1 := by linarith
  have hlim := tendsto_rpow_mul_exp_neg_nat_mul_gaussianQ ξ hβ₀ hβ₁
  obtain ⟨N₀, hN₀⟩ := (Filter.eventually_atTop.mp (hlim.eventually_le_const zero_lt_one))
  refine ⟨(max 1 N₀ : ℝ) ^ ξ + 1 / 2, by positivity,
    fun {N} hN {σ} hσ {S} hS hdiag hoff ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases hle : N₀ ≤ N
  · set u : ℝ := δ₀ * Real.sqrt (2 * (1 - ρ₀) * Real.log N)
    set c : ℝ := θ * Real.sqrt ((1 - ρ₀) / ρ₀) * Real.sqrt (2 * Real.log N)
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hbase := probReal_forall_le_multivariateGaussian_le_of_corr_le hσ hρ₀.le hρ₁ hS hdiag
      hoff u hc_nn
    have hmul_thr : σ * u = σ * δ₀ * Real.sqrt (2 * (1 - ρ₀) * Real.log N) := by
      dsimp only [u]; ring
    rw [hmul_thr] at hbase
    have harg : (u + Real.sqrt ρ₀ * c) / Real.sqrt (1 - ρ₀) =
        (δ₀ + θ) * Real.sqrt (2 * Real.log N) := by
      dsimp only [u, c]
      have h1 : Real.sqrt (2 * (1 - ρ₀) * Real.log N) =
          Real.sqrt (1 - ρ₀) * Real.sqrt (2 * Real.log N) := by
        rw [show 2 * (1 - ρ₀) * Real.log N = (1 - ρ₀) * (2 * Real.log N) by ring,
          Real.sqrt_mul h1mρ_pos.le]
      have h2 : Real.sqrt ρ₀ * (θ * Real.sqrt ((1 - ρ₀) / ρ₀) * Real.sqrt (2 * Real.log N)) =
          θ * Real.sqrt (1 - ρ₀) * Real.sqrt (2 * Real.log N) := by
        rw [Real.sqrt_div h1mρ_pos.le,
          show Real.sqrt ρ₀ * (θ * (Real.sqrt (1 - ρ₀) / Real.sqrt ρ₀) *
              Real.sqrt (2 * Real.log N)) =
            θ * Real.sqrt (1 - ρ₀) * Real.sqrt (2 * Real.log N) *
              (Real.sqrt ρ₀ / Real.sqrt ρ₀) by ring,
          div_self (Real.sqrt_pos.mpr hρ₀).ne', mul_one]
      rw [h1, h2]
      have hne : Real.sqrt (1 - ρ₀) ≠ 0 := (Real.sqrt_pos.mpr h1mρ_pos).ne'
      field_simp [hne]
    have hcsq : -c ^ 2 / 2 = -ξ * Real.log N := by
      dsimp only [c]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg h1mρ_pos.le hρ₀.le),
        Real.sq_sqrt (mul_nonneg zero_le_two hlog_nn), hθ_sq]
      field_simp [hρ₀.ne', h1mρ_pos.ne']
    have hexp_tail : Real.exp (-c ^ 2 / 2) = (N : ℝ) ^ (-ξ) := by
      rw [hcsq, Real.rpow_def_of_pos hN_pos, mul_comm]
    have hexp_cut : Real.exp (-(N : ℝ) * gaussianQ ((δ₀ + θ) * Real.sqrt (2 * Real.log N))) ≤
        (N : ℝ) ^ (-ξ) := by
      have hN₀_le := hN₀ N hle
      rw [Real.rpow_neg hN_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hN_pos ξ), mul_comm]
      exact hN₀_le
    have hC_ge : 1 ≤ (max 1 N₀ : ℝ) ^ ξ := by
      have hmax : (1 : ℝ) ≤ (max 1 N₀ : ℝ) := by simp
      exact Real.one_le_rpow hmax hξ₀.le
    have hmono : (N : ℝ) ^ (-ξ) ≤ (max 1 N₀ : ℝ) ^ ξ * (N : ℝ) ^ (-ξ) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hN_pos.le _) hC_ge
    rw [harg, hexp_tail] at hbase
    linarith
  · have hlt : N < N₀ := lt_of_not_ge hle
    have hprob_le :
        (multivariateGaussian 0 S).real
            {x : EuclideanSpace ℝ (Fin N) |
              ∀ i : Fin N, x i ≤ σ * δ₀ * Real.sqrt (2 * (1 - ρ₀) * Real.log N)} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hN_le_max : (N : ℝ) ≤ (max 1 N₀ : ℝ) := by
      have : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt.le
      exact this.trans (by simp)
    have hrpow_le : (N : ℝ) ^ ξ ≤ (max 1 N₀ : ℝ) ^ ξ :=
      Real.rpow_le_rpow hN_pos.le hN_le_max hξ₀.le
    have h1_le : 1 ≤ (max 1 N₀ : ℝ) ^ ξ * (N : ℝ) ^ (-ξ) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
        one_le_div (Real.rpow_pos_of_pos hN_pos ξ)]
      exact hrpow_le
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-ξ) := by positivity
    linarith

/-! ### 2. High-Dimensional Lower-Tail Asymptotics for Weakly Correlated Gaussians -/

/-- **Uniform-correlation-gap Gaussian maximum lower-tail theorem**: for any sequence of centered
Gaussian vectors `X p ~ multivariateGaussian 0 (S p)` of diverging dimension `N p → ∞` with common
coordinate variance `(σ p) ^ 2` (`σ p > 0`) and off-diagonal covariances eventually bounded above by
`ρ₀ * (σ p) ^ 2` for a fixed `ρ₀ ∈ (0, 1)`, the probability that all coordinates fall below
`δ₀ * σ p * √(2 * (1 - ρ₀) * log (N p))` converges to `0` for every `δ₀ ∈ (0, 1)`. -/
theorem tendsto_prob_max_gaussian_le_zero_of_corr_le
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {σ : ℕ → ℝ} (hσ : ∀ p, 0 < σ p)
    {S : ∀ p, Matrix (Fin (N p)) (Fin (N p)) ℝ}
    (hS : ∀ p, (S p).PosSemidef)
    (hS_diag : ∀ p (i : Fin (N p)), S p i i = (σ p) ^ 2)
    {ρ₀ δ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ < 1) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ < 1)
    (hS_off : ∀ᶠ p in atTop, ∀ i j : Fin (N p), i ≠ j → S p i j ≤ ρ₀ * (σ p) ^ 2)
    {Ω : ℕ → Type v} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → EuclideanSpace ℝ (Fin (N p))}
    (hX : ∀ p, HasLaw (X p) (multivariateGaussian 0 (S p)) (P p)) :
    Tendsto (fun p ↦ (P p).real {ω | ∀ i : Fin (N p),
        X p ω i ≤ δ₀ * σ p * Real.sqrt (2 * (1 - ρ₀) * Real.log (N p))}) atTop (𝓝 0) := by
  set ξ : ℝ := (1 - ρ₀) / (4 * ρ₀) * (1 - δ₀) ^ 2
  have h1mρ : 0 < 1 - ρ₀ := sub_pos.mpr hρ₁
  have h1mδ : 0 < 1 - δ₀ := sub_pos.mpr hδ₁
  have hξ₀ : 0 < ξ := by dsimp only [ξ]; positivity
  have hξ₁ : ξ < (1 - ρ₀) / ρ₀ * (1 - δ₀) ^ 2 := by
    dsimp only [ξ]
    have hbase : 0 < (1 - ρ₀) / ρ₀ * (1 - δ₀) ^ 2 := by positivity
    linarith [show (1 - ρ₀) / (4 * ρ₀) * (1 - δ₀) ^ 2 =
        (1 / 4 : ℝ) * ((1 - ρ₀) / ρ₀ * (1 - δ₀) ^ 2) by ring]
  obtain ⟨C, _, hC⟩ := exists_const_probReal_forall_le_multivariateGaussian_le_of_corr_le
    hρ₀ hρ₁ hδ₀ hδ₁ hξ₀ hξ₁
  have hupper : Tendsto (fun p ↦ C * (N p : ℝ) ^ (-ξ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ξ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ ξ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hξ₀).comp tendsto_natCast_atTop_atTop)
      exact hinv.congr fun n ↦ by rw [Real.rpow_neg (Nat.cast_nonneg n)]
    simpa only [mul_zero, Function.comp_apply] using (hpow.comp hN).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun p ↦ measureReal_nonneg) ?_ hupper
  filter_upwards [hN.eventually_ge_atTop 2, hS_off] with p hpN hpoff
  rw [measureReal_forall_coord_le_eq_of_hasLaw (hX p)]
  have hev : {x : EuclideanSpace ℝ (Fin (N p)) | ∀ i : Fin (N p),
      x i ≤ δ₀ * σ p * Real.sqrt (2 * (1 - ρ₀) * Real.log (N p))} =
    {x : EuclideanSpace ℝ (Fin (N p)) | ∀ i : Fin (N p),
      x i ≤ σ p * δ₀ * Real.sqrt (2 * (1 - ρ₀) * Real.log (N p))} := by
    ext x; simp only [Set.mem_ofPred_eq, mul_comm δ₀ (σ p)]
  rw [hev]
  exact hC hpN (hσ p) (hS p) (hS_diag p) hpoff

/-- **Vanishing-correlation Gaussian maximum lower-tail theorem**: if
`X p ~ multivariateGaussian 0 (S p)` is a sequence of centered Gaussian vectors of diverging
dimension `N p → ∞` with equal coordinate variances `S p i i = (σ p) ^ 2` (`σ p > 0`) and
off-diagonal covariances `S p i j ≤ ρ p * (σ p) ^ 2` where `ρ p → 0`, then for every `ε ∈ (0, 1)`,
`P(∀ i, X p ω i ≤ (1 - ε) * σ p * √(2 * log (N p))) → 0` as `p → ∞`. -/
theorem tendsto_prob_max_gaussian_le_zero_of_corr_lt
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {σ : ℕ → ℝ} (hσ : ∀ p, 0 < σ p)
    {S : ∀ p, Matrix (Fin (N p)) (Fin (N p)) ℝ}
    (hS : ∀ p, (S p).PosSemidef)
    (hS_diag : ∀ p (i : Fin (N p)), S p i i = (σ p) ^ 2)
    {ρ : ℕ → ℝ} (hS_off : ∀ p (i j : Fin (N p)), i ≠ j → S p i j ≤ ρ p * (σ p) ^ 2)
    (hρ : Tendsto ρ atTop (𝓝 0))
    {Ω : ℕ → Type v} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → EuclideanSpace ℝ (Fin (N p))}
    (hX : ∀ p, HasLaw (X p) (multivariateGaussian 0 (S p)) (P p))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun p ↦ (P p).real {ω | ∀ i : Fin (N p),
        X p ω i ≤ (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p))}) atTop (𝓝 0) := by
  set δ₀ : ℝ := 1 - ε / 2 with hδ₀_def
  have hδ₀ : 0 < δ₀ := by linarith only [hδ₀_def, hε₁]
  have hδ₁ : δ₀ < 1 := by linarith only [hδ₀_def, hε₀]
  have hq_pos : 0 < (1 - ε) / δ₀ := div_pos (by linarith only [hε₁]) hδ₀
  have hq_lt : (1 - ε) / δ₀ < 1 := (div_lt_one hδ₀).mpr (by linarith only [hδ₀_def, hε₀])
  set ρ₀ : ℝ := 1 - ((1 - ε) / δ₀) ^ 2 with hρ₀_def
  have hρ₀ : 0 < ρ₀ := by
    have hsq : ((1 - ε) / δ₀) ^ 2 < 1 := by nlinarith only [hq_pos, hq_lt]
    linarith only [hρ₀_def, hsq]
  have hρ₁ : ρ₀ < 1 := by
    have hsq : 0 < ((1 - ε) / δ₀) ^ 2 := sq_pos_of_pos hq_pos
    linarith only [hρ₀_def, hsq]
  have hev_off : ∀ᶠ p in atTop, ∀ i j : Fin (N p), i ≠ j → S p i j ≤ ρ₀ * (σ p) ^ 2 := by
    filter_upwards [hρ.eventually (gt_mem_nhds hρ₀)] with p hp i j hij
    exact (hS_off p i j hij).trans (mul_le_mul_of_nonneg_right hp.le (sq_nonneg (σ p)))
  have hbase := tendsto_prob_max_gaussian_le_zero_of_corr_le hN hσ hS hS_diag
    hρ₀ hρ₁ hδ₀ hδ₁ hev_off hX
  refine hbase.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 2] with p hpN
  have h1ρ : 1 - ρ₀ = ((1 - ε) / δ₀) ^ 2 := by rw [hρ₀_def]; ring
  have hthr : δ₀ * σ p * Real.sqrt (2 * (1 - ρ₀) * Real.log (N p)) =
      (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p)) := by
    rw [h1ρ, show 2 * (((1 - ε) / δ₀) ^ 2) * Real.log (N p) =
        (((1 - ε) / δ₀) ^ 2) * (2 * Real.log (N p)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq_pos.le]
    field_simp [hδ₀.ne']
  simp only [hthr]

/-! ### 3. Independent Case and Equicorrelated Sharpness -/

private lemma hasLaw_smul_stdGaussian_pi {N : ℕ} (σ : ℝ) :
    HasLaw (fun z : Fin N → ℝ ↦ toLp 2 (fun i : Fin N ↦ σ * z i))
      (multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)))
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  have hcomp : (fun z : Fin N → ℝ ↦ toLp 2 (fun i : Fin N ↦ σ * z i)) =
      (fun x : EuclideanSpace ℝ (Fin N) ↦ σ • x) ∘ (toLp 2) := by
    ext z i; simp
  have hmeas_toLp : Measurable (toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable
  have hmeas_smul : Measurable (fun x : EuclideanSpace ℝ (Fin N) ↦ σ • x) := by fun_prop
  refine ⟨(hmeas_smul.comp hmeas_toLp).aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map hmeas_smul hmeas_toLp, map_pi_eq_stdGaussian]
  have hpsd : (((σ ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ))).PosSemidef :=
    PosSemidef.one.smul (sq_nonneg σ)
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin N))
  ext t
  rw [charFun_apply, integral_map hmeas_smul.aemeasurable (by fun_prop)]
  have hinner_eq : (fun x : EuclideanSpace ℝ (Fin N) ↦ Complex.exp (↑⟪σ • x, t⟫ * Complex.I)) =
      fun x : EuclideanSpace ℝ (Fin N) ↦ Complex.exp (↑⟪x, σ • t⟫ * Complex.I) := by
    ext x
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [hinner_eq, ← charFun_apply, charFun_stdGaussian, charFun_multivariateGaussian hpsd]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hnorm : ‖σ • t‖ ^ 2 = σ ^ 2 * (t.ofLp ⬝ᵥ t.ofLp) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq]
    congr 1
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [← Complex.ofReal_pow, hnorm]
  push_cast
  ring

/-- **Independent Gaussian maximum lower-tail theorem**: when `S p = (σ p ^ 2) • 1` (independent
coordinates, `ρ = 0`), the high-dimensional lower-tail convergence
`P(∀ i, X p ω i ≤ (1 - ε) * σ p * √(2 * log (N p))) → 0` holds under standard Lean axioms. -/
theorem tendsto_prob_max_gaussian_le_zero_of_smul_one
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {σ : ℕ → ℝ} (hσ : ∀ p, 0 < σ p)
    {Ω : ℕ → Type v} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → EuclideanSpace ℝ (Fin (N p))}
    (hX : ∀ p, HasLaw (X p)
      (multivariateGaussian 0 (((σ p) ^ 2) • (1 : Matrix (Fin (N p)) (Fin (N p)) ℝ))) (P p))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    Tendsto (fun p ↦ (P p).real {ω | ∀ i : Fin (N p),
        X p ω i ≤ (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p))}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦
      Real.exp (-(n : ℝ) * gaussianQ ((1 - ε) * Real.sqrt (2 * Real.log n)))) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      tendsto_rpow_mul_exp_neg_nat_mul_gaussianQ 0 (sub_nonneg.mpr hε₁.le) (by linarith)
  refine squeeze_zero' (Eventually.of_forall fun p ↦ measureReal_nonneg) ?_ (hlim.comp hN)
  filter_upwards [hN.eventually_ge_atTop 2] with p _
  rw [measureReal_forall_coord_le_eq_of_hasLaw (hX p),
    ← measureReal_forall_coord_le_eq_of_hasLaw (hasLaw_smul_stdGaussian_pi (σ p))]
  set s : ℝ := (1 - ε) * Real.sqrt (2 * Real.log (N p)) with hs_def
  have hset : {z : Fin (N p) → ℝ | ∀ i : Fin (N p),
      (toLp 2 fun j ↦ σ p * z j) i ≤ (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p))} =
      Set.univ.pi (fun _ : Fin (N p) ↦ Iic s) := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_univ_pi, mem_Iic]
    refine forall_congr' fun i ↦ ?_
    rw [hs_def, show (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p)) =
        σ p * ((1 - ε) * Real.sqrt (2 * Real.log (N p))) by ring]
    exact mul_le_mul_iff_right₀ (hσ p)
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← measureReal_def]
  have hcompl : (gaussianReal 0 1).real (Iic s) = 1 - gaussianQ s := by
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      gaussianQ_eq_measureReal_Ioi]
  calc ((gaussianReal 0 1).real (Iic s)) ^ N p
      ≤ (Real.exp (-gaussianQ s)) ^ N p := by
        refine pow_le_pow_left₀ measureReal_nonneg ?_ _
        rw [hcompl]
        linarith [Real.one_sub_le_exp_neg (gaussianQ s)]
    _ = Real.exp (-(N p : ℝ) * gaussianQ s) := by
        rw [← Real.exp_nat_mul, mul_neg, neg_mul]

private lemma posSemidef_const_sq (N : ℕ) (σ : ℝ) :
    (Matrix.of fun _ _ : Fin N ↦ σ ^ 2).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun _ _ ↦ rfl, fun x ↦ ?_⟩
  have hdot : star x ⬝ᵥ (Matrix.of fun _ _ : Fin N ↦ σ ^ 2) *ᵥ x =
      (σ * ∑ i : Fin N, x i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, of_apply, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hdot]
  exact sq_nonneg _

private lemma hasLaw_const_cov_gaussianReal (N : ℕ) (σ : ℝ) :
    HasLaw (fun z : ℝ ↦ toLp 2 (fun _ : Fin N ↦ σ * z))
      (multivariateGaussian 0 (Matrix.of fun _ _ : Fin N ↦ σ ^ 2))
      (gaussianReal 0 1) := by
  have hmeas : Measurable (fun z : ℝ ↦ toLp 2 (fun _ : Fin N ↦ σ * z)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun _ ↦ by fun_prop)
  refine ⟨hmeas.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin N))
  ext t
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian (posSemidef_const_sq N σ)]
  have hint : (fun z : ℝ ↦ Complex.exp (↑⟪toLp 2 (fun _ : Fin N ↦ σ * z), t⟫ * Complex.I)) =
      fun z : ℝ ↦ Complex.exp (↑(σ * ∑ i : Fin N, t.ofLp i) * ↑z * Complex.I) := by
    ext z
    have hinner : ⟪toLp 2 (fun _ : Fin N ↦ σ * z), t⟫ = (σ * ∑ i : Fin N, t.ofLp i) * z := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change t.ofLp i * (σ * z) = σ * t.ofLp i * z
      ring
    rw [hinner, Complex.ofReal_mul]
  rw [hint, ← charFun_apply_real, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub, inner_zero_right]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (Matrix.of fun _ _ : Fin N ↦ σ ^ 2) *ᵥ t.ofLp =
      (σ * ∑ i : Fin N, t.ofLp i) ^ 2 := by
    simp only [dotProduct, mulVec, of_apply, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hquad]
  push_cast
  ring

/-- **Equicorrelated (`ρ = 1`) lower-tail bound**: when `S = Matrix.of (fun _ _ ↦ σ ^ 2)` (`σ > 0`),
every coordinate of `X ~ multivariateGaussian 0 S` equals a single centered normal variable of
variance `σ ^ 2`, so for any nonnegative threshold `u ≥ 0`,
`1 / 2 ≤ P.real {ω | ∀ i : Fin N, X ω i ≤ u}`. -/
theorem half_le_prob_max_gaussian_of_const_cov {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin N)}
    (hX : HasLaw X (multivariateGaussian 0 (Matrix.of fun _ _ : Fin N ↦ σ ^ 2)) P)
    {u : ℝ} (hu : 0 ≤ u) :
    1 / 2 ≤ P.real {ω | ∀ i : Fin N, X ω i ≤ u} := by
  rw [measureReal_forall_coord_le_eq_of_hasLaw hX,
    ← measureReal_forall_coord_le_eq_of_hasLaw (hasLaw_const_cov_gaussianReal N σ)]
  have hsub : Iic (0 : ℝ) ⊆
      {z : ℝ | ∀ i : Fin N, (toLp 2 fun _ : Fin N ↦ σ * z) i ≤ u} := by
    intro z hz i
    simp only [mem_Iic] at hz
    exact (mul_nonpos_of_nonneg_of_nonpos hσ.le hz).trans hu
  calc (1 / 2 : ℝ) = gaussianQ 0 := gaussianQ_zero.symm
    _ = cdf (gaussianReal 0 1) (-0) := gaussianQ_eq_cdf_neg 0
    _ = (gaussianReal 0 1).real (Iic 0) := by rw [neg_zero, cdf_eq_real]
    _ ≤ (gaussianReal 0 1).real {z : ℝ | ∀ i : Fin N, (toLp 2 fun _ : Fin N ↦ σ * z) i ≤ u} :=
        measureReal_mono hsub

/-- **Sharpness of the correlation gap (`ρ < 1`)**: at unit correlation (`S p i j = (σ p) ^ 2`, i.e.
`ρ p = 1`), all matrix-positivity and marginal-variance hypotheses of
`tendsto_prob_max_gaussian_le_zero_of_corr_lt` hold except `ρ p < 1`, yet for every `ε ≤ 1` and
diverging `N p → ∞`, the lower-tail probability at `(1 - ε) * σ p * √(2 * log (N p))` does **not**
converge to `0`. -/
theorem not_tendsto_prob_max_gaussian_zero_of_corr_eq_one
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {σ : ℕ → ℝ} (hσ : ∀ p, 0 < σ p)
    {Ω : ℕ → Type v} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → EuclideanSpace ℝ (Fin (N p))}
    (hX : ∀ p, HasLaw (X p)
      (multivariateGaussian 0 (Matrix.of fun _ _ : Fin (N p) ↦ (σ p) ^ 2)) (P p))
    {ε : ℝ} (hε₁ : ε ≤ 1) :
    ¬ Tendsto (fun p ↦ (P p).real {ω | ∀ i : Fin (N p),
        X p ω i ≤ (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p))}) atTop (𝓝 0) := by
  intro hlim
  have hev1 : ∀ᶠ p in atTop,
      (P p).real {ω | ∀ i : Fin (N p),
        X p ω i ≤ (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p))} < 1 / 2 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev2 : ∀ᶠ p in atTop,
      1 / 2 ≤ (P p).real {ω | ∀ i : Fin (N p),
        X p ω i ≤ (1 - ε) * σ p * Real.sqrt (2 * Real.log (N p))} := by
    filter_upwards [hN.eventually_ge_atTop 1] with p _
    refine half_le_prob_max_gaussian_of_const_cov (hσ p) (hX p) ?_
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hε₁) (hσ p).le) (Real.sqrt_nonneg _)
  obtain ⟨p, hp_lt, hp_ge⟩ := (hev1.and hev2).exists
  linarith

end PaperLib.ProbabilityTheory
