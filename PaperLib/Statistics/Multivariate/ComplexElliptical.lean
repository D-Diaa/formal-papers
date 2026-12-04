module

public import PaperLib.Statistics.Multivariate.ComplexMahalanobis
public import TauCeti.Probability.Distributions.InverseGamma.Basic

import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Complex Elliptically Symmetric Scale Mixtures, Huber Calibration, and Complex MVT Kurtosis

This module develops reusable multivariate theory for Complex Elliptically Symmetric (CES) Gaussian
scale mixtures on `ι → ℂ`, complex multivariate-$t$ (MVT) marginal densities, Huber consistency
calibration, and Fisher-information kurtosis parameters:

1. **Gaussian scale-mixture CES density generators and marginal densities**:
   `cesScaleMixtureDensityGen`, `cesDensity`, Inverse-Gamma mixture evaluation, complex MVT
   generator `complexMvtDensityGen` and its logarithmic loss, and the scale-mixture pushforward
   density theorems.
2. **Chi-squared moment shift, Huber consistency factor, and MVT kurtosis $\psi_1^{\mathrm{MVT}}$**:
   truncated first-moment tail-shift identity, closed-form Huber consistency factor, and
   $\psi_1^{\mathrm{MVT}} = (2 N + \nu) / (2 (N + 1) + \nu)$.
3. **Nontrivial `Fin 2` sanity example**: non-diagonal complex Hermitian `PosDef` matrix `S`
   (`S 0 1 ≠ 0`) with exact evaluations of `complexMahalanobisForm`, `complexMvtDensityGen`, and
   `cesDensity`.

All results in this module are proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.cesScaleMixtureDensityGen`: Gaussian scale-mixture CES density
  generator in complex dimension `N`.
* `PaperLib.ProbabilityTheory.cesDensity`: Complex Elliptically Symmetric density on `ι → ℂ` for
  scatter matrix `S` and generator `g`.
* `PaperLib.ProbabilityTheory.complexMvtDensityGen`: complex multivariate-$t$ (MVT) density
  generator with `ν` degrees of freedom in complex dimension `N`.

## Main results

* `PaperLib.ProbabilityTheory.cesScaleMixtureDensityGen_inverseGammaPDFReal`,
  `PaperLib.ProbabilityTheory.cesScaleMixtureDensityGen_inverseGammaPDFReal_mvt`,
  `PaperLib.ProbabilityTheory.neg_log_complexMvtDensityGen`,
  `PaperLib.ProbabilityTheory.map_scaleMixture_properComplexGaussianMeasure_eq_withDensity`,
  `PaperLib.ProbabilityTheory.map_mvtScaleMixture_properComplexGaussianMeasure_eq_withDensity`.
* `PaperLib.ProbabilityTheory.integral_Ioo_mul_chiSquaredPDFReal_two_mul`,
  `PaperLib.ProbabilityTheory.huberConsistency_chiSquared`,
  `PaperLib.ProbabilityTheory.huberConsistency_properComplexGaussian`,
  `PaperLib.ProbabilityTheory.psi1_complexMvt`.

## References

* P. J. Huber, *Robust Statistics*, John Wiley & Sons, 1981, doi:10.1002/0471725250.
* S. Kotz and S. Nadarajah, *Multivariate t-Distributions and Their Applications*, Cambridge
  University Press, 2004, doi:10.1017/CBO9780511550683.
* R. A. Maronna, *Robust M-Estimators of Multivariate Location and Scatter*, Ann. Statist.
  **4** (1976), no. 1, 51–67, doi:10.1214/aos/1176343347.
* E. Ollila, D. E. Tyler, V. Koivunen, and H. V. Poor, *Complex Elliptically Symmetric
  Distributions: Survey, New Results and Applications*, IEEE Trans. Signal Process. **60** (2012),
  no. 11, 5597–5625, doi:10.1109/TSP.2012.2212433.
* P. J. Schreier and L. L. Scharf, *Statistical Signal Processing of Complex-Valued Data*,
  Cambridge University Press, 2010.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Real Set
open scoped ComplexOrder ENNReal Matrix MatrixOrder NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Gaussian Scale-Mixture CES Density Generators and Complex MVT Laws -/

section ScaleMixtureCES

/-- The **Gaussian scale-mixture CES density generator**
`g(t) = π⁻ᴺ ∫₀^∞ τ⁻ᴺ exp(-t / τ) pτ(τ) dτ` in complex dimension `N`. -/
def cesScaleMixtureDensityGen (N : ℕ) (pτ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.pi ^ N)⁻¹ * ∫ τ in Set.Ioi (0 : ℝ), (τ ^ N)⁻¹ * Real.exp (-t / τ) * pτ τ

/-- Unfolding lemma for `cesScaleMixtureDensityGen`. -/
theorem cesScaleMixtureDensityGen_def (N : ℕ) (pτ : ℝ → ℝ) (t : ℝ) :
    cesScaleMixtureDensityGen N pτ t =
      (Real.pi ^ N)⁻¹ * ∫ τ in Set.Ioi (0 : ℝ), (τ ^ N)⁻¹ * Real.exp (-t / τ) * pτ τ := by rfl

/-- Evaluating `cesScaleMixtureDensityGen` at the zero mixing weight yields `0`. -/
@[simp, grind =]
theorem cesScaleMixtureDensityGen_zero_right (N : ℕ) (t : ℝ) :
    cesScaleMixtureDensityGen N 0 t = 0 := by simp [cesScaleMixtureDensityGen_def]

/-- Nonnegativity of `cesScaleMixtureDensityGen` when the mixing density is nonnegative on
`(0, ∞)`. -/
theorem cesScaleMixtureDensityGen_nonneg {N : ℕ} {pτ : ℝ → ℝ}
    (hpτ : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ pτ τ) (t : ℝ) :
    0 ≤ cesScaleMixtureDensityGen N pτ t := by
  rw [cesScaleMixtureDensityGen_def]
  refine mul_nonneg (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le N))
    (setIntegral_nonneg measurableSet_Ioi fun τ hτ ↦ ?_)
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (Set.mem_Ioi.mp hτ).le N))
    (Real.exp_pos _).le) (hpτ τ hτ)

/-- Measurability of `cesScaleMixtureDensityGen N pτ` when `pτ` is measurable. -/
@[fun_prop]
theorem measurable_cesScaleMixtureDensityGen (N : ℕ) {pτ : ℝ → ℝ} (hpτ : Measurable pτ) :
    Measurable (cesScaleMixtureDensityGen N pτ) := by
  have hF : Measurable fun q : ℝ × ℝ ↦ (q.2 ^ N)⁻¹ * Real.exp (-q.1 / q.2) * pτ q.2 := by fun_prop
  rw [funext (cesScaleMixtureDensityGen_def N pτ)]
  exact measurable_const.mul hF.stronglyMeasurable.integral_prod_right'.measurable

/-- The **Complex Elliptically Symmetric (CES) density**
`p(y) = (Re (det S))⁻¹ * g (complexMahalanobisForm S y)` for scatter matrix `S` and density
generator `g`. -/
def cesDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (g : ℝ → ℝ)
    (y : ι → ℂ) : ℝ :=
  (S.det.re)⁻¹ * g (complexMahalanobisForm S y)

/-- Unfolding lemma for `cesDensity`. -/
theorem cesDensity_def {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (g : ℝ → ℝ)
    (y : ι → ℂ) :
    cesDensity S g y = (S.det.re)⁻¹ * g (complexMahalanobisForm S y) := by rfl

/-- Evaluating `cesDensity S g` at `0` yields `(S.det.re)⁻¹ * g 0`. -/
@[simp, grind =]
theorem cesDensity_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (g : ℝ → ℝ) :
    cesDensity S g 0 = (S.det.re)⁻¹ * g 0 := by simp [cesDensity_def]

/-- Even parity of `cesDensity S g`. -/
@[simp, grind =]
theorem cesDensity_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (g : ℝ → ℝ)
    (y : ι → ℂ) : cesDensity S g (-y) = cesDensity S g y := by simp [cesDensity_def]

/-- Nonnegativity of `cesDensity` when `S.PosDef` and `g` is nonnegative at
`complexMahalanobisForm S y`. -/
theorem cesDensity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S.PosDef) {g : ℝ → ℝ} {y : ι → ℂ} (hg : 0 ≤ g (complexMahalanobisForm S y)) :
    0 ≤ cesDensity S g y :=
  mul_nonneg (inv_nonneg.mpr (Complex.pos_iff.mp hS.det_pos).1.le) hg

/-- Measurability of `cesDensity S g` when `g` is measurable. -/
@[fun_prop]
theorem measurable_cesDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ)
    {g : ℝ → ℝ} (hg : Measurable g) : Measurable (cesDensity S g) := by
  rw [funext (cesDensity_def S g)]
  exact measurable_const.mul (hg.comp (measurable_complexMahalanobisForm S))

/-- **Inverse-Gamma scale-mixture integral evaluation**: mixing a complex Gaussian scale parameter
`τ` under `inverseGammaPDFReal α β` (`α > 0`, `β > 0`, `0 < t + β`) evaluates explicitly to
`(β ^ α / (π ^ N * Γ α)) * (Γ (N + α) / (t + β) ^ (N + α))`. -/
theorem cesScaleMixtureDensityGen_inverseGammaPDFReal {N : ℕ} {α β t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (htβ : 0 < t + β) :
    cesScaleMixtureDensityGen N (inverseGammaPDFReal α β) t =
      (β ^ α / (Real.pi ^ N * Real.Gamma α)) *
        (Real.Gamma (N + α) / (t + β) ^ (N + α)) := by
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ),
        (τ ^ N)⁻¹ * Real.exp (-t / τ) * inverseGammaPDFReal α β τ =
      ∫ τ, inverseGammaPDFReal α β τ * ((τ ^ N)⁻¹ * Real.exp (-t / τ)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Set.Ioi (0 : ℝ))]
    · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    · intro τ hτ
      rw [inverseGammaPDFReal_of_nonpos (not_lt.mp (mt Set.mem_Ioi.mpr hτ)), zero_mul]
  have hinv_law : ∫ τ, inverseGammaPDFReal α β τ * ((τ ^ N)⁻¹ * Real.exp (-t / τ)) =
      ∫ τ, (τ ^ N)⁻¹ * Real.exp (-t / τ) ∂inverseGammaMeasure α β := by
    rw [inverseGammaMeasure_eq_withDensity α β,
      show inverseGammaPDF α β = fun τ ↦ ENNReal.ofReal (inverseGammaPDFReal α β τ)
        from funext (inverseGammaPDF_eq_ofReal α β)]
    exact (integral_withDensity_ofReal (measurable_inverseGammaPDFReal α β).aemeasurable
      (ae_of_all _ (inverseGammaPDFReal_nonneg α β)) _).symm
  have hgamma_law : ∫ τ, (τ ^ N)⁻¹ * Real.exp (-t / τ) ∂inverseGammaMeasure α β =
      ∫ w, w ^ N * Real.exp (-t * w) ∂gammaMeasure α β := by
    rw [inverseGammaMeasure_of_pos hα hβ, integral_map measurable_inv.aemeasurable (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by simp only [inv_pow, inv_inv, div_inv_eq_mul])
  have hIoi : ∫ w, w ^ N * Real.exp (-t * w) ∂gammaMeasure α β =
      (β ^ α / Real.Gamma α) * ∫ w in Set.Ioi (0 : ℝ),
        w ^ (((N : ℝ) + α) - 1) * Real.exp (-((t + β) * w)) := by
    rw [integral_gammaMeasure_eq_integral_Ioi hα hβ]; simp only [smul_eq_mul]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hpow : w ^ (α - 1) * w ^ N = w ^ (((N : ℝ) + α) - 1) := by
      rw [← Real.rpow_natCast w N, ← Real.rpow_add (Set.mem_Ioi.mp hw)]; congr 1; ring
    have hexp : Real.exp (-(β * w)) * Real.exp (-t * w) = Real.exp (-((t + β) * w)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show β ^ α / Real.Gamma α * w ^ (α - 1) * Real.exp (-(β * w)) *
        (w ^ N * Real.exp (-t * w)) = β ^ α / Real.Gamma α * ((w ^ (α - 1) * w ^ N) *
          (Real.exp (-(β * w)) * Real.exp (-t * w))) by ring, hpow, hexp]
  rw [cesScaleMixtureDensityGen_def, hsplit, hinv_law, hgamma_law, hIoi,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) htβ, one_div, Real.inv_rpow htβ.le]
  ring

/-- The **complex multivariate-$t$ (MVT) density generator**
`g(t) = (2 / (π ν)) ^ N * (Γ(N + ν / 2) / Γ(ν / 2)) * (1 + 2 t / ν) ^ (-N - ν / 2)`. -/
def complexMvtDensityGen (N : ℕ) (ν t : ℝ) : ℝ :=
  (2 / (Real.pi * ν)) ^ N * (Real.Gamma (N + ν / 2) / Real.Gamma (ν / 2)) *
    (1 + 2 * t / ν) ^ (-(N : ℝ) - ν / 2)

/-- Unfolding lemma for `complexMvtDensityGen`. -/
theorem complexMvtDensityGen_def (N : ℕ) (ν t : ℝ) :
    complexMvtDensityGen N ν t =
      (2 / (Real.pi * ν)) ^ N * (Real.Gamma (N + ν / 2) / Real.Gamma (ν / 2)) *
        (1 + 2 * t / ν) ^ (-(N : ℝ) - ν / 2) := by rfl

/-- Evaluating `complexMvtDensityGen N ν` at `0`. -/
@[simp, grind =]
theorem complexMvtDensityGen_zero (N : ℕ) (ν : ℝ) :
    complexMvtDensityGen N ν 0 =
      (2 / (Real.pi * ν)) ^ N * (Real.Gamma (N + ν / 2) / Real.Gamma (ν / 2)) := by
  simp [complexMvtDensityGen_def]

/-- Positivity of `complexMvtDensityGen N ν t` for `ν > 0` and `0 ≤ t`. -/
theorem complexMvtDensityGen_pos {N : ℕ} {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    0 < complexMvtDensityGen N ν t := by
  rw [complexMvtDensityGen_def]
  refine mul_pos (mul_pos (pow_pos (by positivity) N) ?_) (Real.rpow_pos_of_pos (by positivity) _)
  exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (half_pos hν))

/-- Measurability of `complexMvtDensityGen N ν`. -/
@[fun_prop]
theorem measurable_complexMvtDensityGen (N : ℕ) (ν : ℝ) :
    Measurable (complexMvtDensityGen N ν) := by
  rw [funext (complexMvtDensityGen_def N ν)]; fun_prop

/-- **Complex MVT generator from an Inverse-Gamma scale prior**: specializing
`cesScaleMixtureDensityGen N (inverseGammaPDFReal (ν / 2) (ν / 2)) t` (`ν > 0`, `0 ≤ t`) yields
`complexMvtDensityGen N ν t`. -/
theorem cesScaleMixtureDensityGen_inverseGammaPDFReal_mvt (N : ℕ) {ν t : ℝ} (hν : 0 < ν)
    (ht : 0 ≤ t) :
    cesScaleMixtureDensityGen N (inverseGammaPDFReal (ν / 2) (ν / 2)) t =
      complexMvtDensityGen N ν t := by
  have hν2 : 0 < ν / 2 := half_pos hν
  have htν2 : 0 < t + ν / 2 := by linarith
  have hbase : 0 < 1 + 2 * t / ν := by positivity
  rw [cesScaleMixtureDensityGen_inverseGammaPDFReal hν2 hν2 htν2, complexMvtDensityGen_def]
  have hsplit : t + ν / 2 = (ν / 2) * (1 + 2 * t / ν) := by field_simp; ring
  have hpow : (t + ν / 2) ^ ((N : ℝ) + ν / 2) =
      (ν / 2) ^ N * (ν / 2) ^ (ν / 2) * (1 + 2 * t / ν) ^ ((N : ℝ) + ν / 2) := by
    rw [hsplit, Real.mul_rpow hν2.le hbase.le, Real.rpow_add hν2, Real.rpow_natCast]
  have hnegpow : (1 + 2 * t / ν) ^ (-(N : ℝ) - ν / 2) =
      ((1 + 2 * t / ν) ^ ((N : ℝ) + ν / 2))⁻¹ := by
    rw [show -(N : ℝ) - ν / 2 = -((N : ℝ) + ν / 2) by ring, Real.rpow_neg hbase.le]
  have hpi : (2 / (Real.pi * ν)) ^ N = (Real.pi ^ N * (ν / 2) ^ N)⁻¹ := by
    rw [div_pow, mul_pow, div_pow]; field_simp
  rw [hpow, hnegpow, hpi]
  have hνpow_ne : (ν / 2) ^ (ν / 2) ≠ 0 := (Real.rpow_pos_of_pos hν2 _).ne'
  field_simp

/-- **Logarithmic loss of the complex MVT density generator**: for `ν > 0` and `0 ≤ t`,
`-Real.log (complexMvtDensityGen N ν t)` equals `((ν + 2 * N) / 2) * Real.log (ν + 2 * t)` minus
an explicit constant independent of `t`. -/
theorem neg_log_complexMvtDensityGen (N : ℕ) {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    -Real.log (complexMvtDensityGen N ν t) =
      ((ν + 2 * N) / 2) * Real.log (ν + 2 * t) -
        Real.log ((2 / Real.pi) ^ N * ν ^ (ν / 2) *
          (Real.Gamma (N + ν / 2) / Real.Gamma (ν / 2))) := by
  have hν2t : 0 < ν + 2 * t := by positivity
  have hC1 : 0 < (2 / (Real.pi * ν)) ^ N := by positivity
  have hC2 : 0 < Real.Gamma ((N : ℝ) + ν / 2) / Real.Gamma (ν / 2) :=
    div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (half_pos hν))
  have hC3 : 0 < (2 / Real.pi) ^ N * ν ^ (ν / 2) := by positivity
  have hpow1 : (1 + 2 * t / ν) ^ (-(N : ℝ) - ν / 2) =
      ((ν + 2 * t) / ν) ^ (-((ν + 2 * N) / 2)) := by
    congr 1; · field_simp
    · ring
  have hlog_quot : Real.log ((ν + 2 * t) / ν) = Real.log (ν + 2 * t) - Real.log ν :=
    Real.log_div hν2t.ne' hν.ne'
  have hlog_const : Real.log ((2 / (Real.pi * ν)) ^ N) =
      Real.log ((2 / Real.pi) ^ N) - (N : ℝ) * Real.log ν := by
    have hsplit : (2 / (Real.pi * ν)) ^ N = (2 / Real.pi) ^ N / ν ^ N := by
      rw [div_pow, div_pow, mul_pow, div_div]
    rw [hsplit, Real.log_div (by positivity) (pow_pos hν N).ne']
    simp only [Real.log_pow]
  rw [complexMvtDensityGen_def, hpow1,
    Real.log_mul (mul_pos hC1 hC2).ne' (Real.rpow_pos_of_pos (div_pos hν2t hν) _).ne',
    Real.log_mul hC1.ne' hC2.ne', Real.log_rpow (div_pos hν2t hν), hlog_quot, hlog_const,
    Real.log_mul hC3.ne' hC2.ne', Real.log_mul (by positivity) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_rpow hν]
  simp only [Real.log_pow]
  ring

private lemma volume_singleton_complex_pi_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (y₀ : ι → ℂ) : (volume : Measure (ι → ℂ)) {y₀} = 0 := by
  classical
  have hvol : (volume : Measure (ι → ℂ)).map (complexToRealEuclidean ι) = volume :=
    volume_preserving_complexToRealEuclidean.map_eq
  have he : ({y₀} : Set (ι → ℂ)) =
      (complexToRealEuclidean ι) ⁻¹' {complexToRealEuclidean ι y₀} := by ext y; simp
  have hnt : Nontrivial (EuclideanSpace ℝ (ι ⊕ ι)) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    let x : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (fun k ↦ if k = Sum.inl i then 1 else 0)
    refine ⟨x, 0, fun h ↦ ?_⟩
    have hx := congrArg (fun v : EuclideanSpace ℝ (ι ⊕ ι) ↦ v (Sum.inl i)) h
    simp [x] at hx
  rw [he, ← Measure.map_apply (complexToRealEuclidean ι).continuous.measurable
    (measurableSet_singleton _), hvol, measure_singleton]

private lemma integrableOn_scaleMixture_kernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℂ} (hS : S.PosDef) {pτ : ℝ → ℝ} (hpτ_meas : Measurable pτ)
    (hpτ_nonneg : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ pτ τ)
    (hpτ_int : ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (pτ τ) = 1) :
    ∀ᵐ y ∂(volume : Measure (ι → ℂ)),
      IntegrableOn (fun τ : ℝ ↦
        (τ ^ Fintype.card ι)⁻¹ * Real.exp (-complexMahalanobisForm S y / τ) * pτ τ)
        (Set.Ioi (0 : ℝ)) := by
  have hpτ_intOn : IntegrableOn pτ (Set.Ioi (0 : ℝ)) := by
    refine ⟨hpτ_meas.aestronglyMeasurable.restrict, ?_⟩
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] pτ :=
      ae_restrict_mem measurableSet_Ioi |>.mono fun τ hτ ↦ hpτ_nonneg τ hτ
    rw [hasFiniteIntegral_iff_ofReal hnn, hpτ_int]
    exact ENNReal.one_lt_top
  by_cases hcard : Fintype.card ι = 0
  · refine ae_of_all _ fun y ↦ ?_
    have hy0 : y = 0 := by
      rw [Fintype.card_eq_zero_iff] at hcard
      ext i; exact isEmptyElim i
    subst hy0
    simpa [hcard, complexMahalanobisForm_zero] using hpτ_intOn
  · have hne_card : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
    have : Nonempty ι := Fintype.card_pos_iff.mp hne_card
    have hae_ne : ∀ᵐ y ∂(volume : Measure (ι → ℂ)), y ≠ 0 := by
      rw [ae_iff]; simp [volume_singleton_complex_pi_eq_zero (0 : ι → ℂ)]
    filter_upwards [hae_ne] with y hy
    set t := complexMahalanobisForm S y
    have ht : 0 < t := complexMahalanobisForm_pos_of_ne_zero hS hy
    let C : ℝ := (Fintype.card ι).factorial / t ^ Fintype.card ι
    refine Integrable.mono' (hpτ_intOn.const_mul C) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
    have hfact := Real.pow_div_factorial_le_exp (t / τ) (div_pos ht hτpos).le (Fintype.card ι)
    have hbound_ker : (τ ^ Fintype.card ι)⁻¹ * Real.exp (-t / τ) ≤ C := by
      have hfac_pos : (0 : ℝ) < (Fintype.card ι).factorial :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hmul_fact :
          (t / τ) ^ Fintype.card ι * Real.exp (-t / τ) ≤ (Fintype.card ι).factorial := by
        rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        rwa [div_le_iff₀' hfac_pos] at hfact
      calc
        (τ ^ Fintype.card ι)⁻¹ * Real.exp (-t / τ) =
            ((t / τ) ^ Fintype.card ι * Real.exp (-t / τ)) / t ^ Fintype.card ι := by
          rw [div_pow]; field_simp [ht.ne', hτpos.ne']
        _ ≤ C := div_le_div_of_nonneg_right hmul_fact (pow_nonneg ht.le _)
    have hpτ_nn : 0 ≤ pτ τ := hpτ_nonneg τ hτ
    have hnn_ker : 0 ≤ (τ ^ Fintype.card ι)⁻¹ * Real.exp (-t / τ) := by positivity
    rw [Real.norm_of_nonneg (mul_nonneg hnn_ker hpτ_nn)]
    exact mul_le_mul_of_nonneg_right hbound_ker hpτ_nn

/-- **Gaussian scale-mixture CES marginal density theorem**: for `S.PosDef` and a measurable
mixing probability density `pτ` on `(0, ∞)`, pushing `(properComplexGaussianMeasure 0 S).prod` of
`(volume.restrict (Set.Ioi 0)).withDensity (fun τ ↦ ENNReal.ofReal (pτ τ))` forward along
`(v, τ) ↦ (Real.sqrt τ : ℂ) • v` yields
`volume.withDensity (fun y ↦ ENNReal.ofReal (cesDensity S ...))`. -/
theorem map_scaleMixture_properComplexGaussianMeasure_eq_withDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : S.PosDef)
    {pτ : ℝ → ℝ} (hpτ_meas : Measurable pτ)
    (hpτ_nonneg : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ pτ τ)
    (hpτ_int : ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (pτ τ) = 1) :
    ((properComplexGaussianMeasure 0 S).prod
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun τ ↦ ENNReal.ofReal (pτ τ)))).map
        (fun p : (ι → ℂ) × ℝ ↦ (Real.sqrt p.2 : ℂ) • p.1) =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (cesDensity S (cesScaleMixtureDensityGen (Fintype.card ι) pτ) y)) := by
  -- Step 1: Set up the mixing probability measure `ρ` and joint density kernel `K τ y`.
  let μ : Measure (ι → ℂ) := properComplexGaussianMeasure 0 S
  let ρ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun τ ↦ ENNReal.ofReal (pτ τ))
  have : IsProbabilityMeasure ρ := ⟨by
    dsimp only [ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hpτ_int⟩
  have hSdet : 0 < S.det.re := (Complex.pos_iff.mp hS.det_pos).1
  let f : (ι → ℂ) × ℝ → ι → ℂ := fun p ↦ (Real.sqrt p.2 : ℂ) • p.1
  have hf : Measurable f := by fun_prop
  let K : ℝ → (ι → ℂ) → ℝ≥0∞ := fun τ y ↦
    ENNReal.ofReal (pτ τ * ((S.det.re)⁻¹ * (Real.pi ^ Fintype.card ι)⁻¹ *
      (τ ^ Fintype.card ι)⁻¹ * Real.exp (-complexMahalanobisForm S y / τ)))
  have hK : Measurable K.uncurry := by dsimp only [Function.uncurry, K]; fun_prop
  -- Step 2: Identify the conditional slice law of `(Real.sqrt τ : ℂ) • v` for fixed `τ > 0`.
  have hmap_slice : ∀ τ ∈ Set.Ioi (0 : ℝ),
      μ.map (fun v ↦ f (v, τ)) =
        volume.withDensity (fun y ↦ ENNReal.ofReal ((S.det.re)⁻¹ * (Real.pi ^ Fintype.card ι)⁻¹ *
          (τ ^ Fintype.card ι)⁻¹ * Real.exp (-complexMahalanobisForm S y / τ))) := by
    intro τ hτ
    have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
    have hL : ((Real.sqrt τ : ℂ) • (1 : Matrix ι ι ℂ)) * S *
        ((Real.sqrt τ : ℂ) • (1 : Matrix ι ι ℂ))ᴴ = (τ : ℂ) • S := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.star_def,
        Complex.conj_ofReal]
      congr 1; norm_cast; exact Real.mul_self_sqrt hτpos.le
    have hLv : ∀ v : ι → ℂ, ((Real.sqrt τ : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v = f (v, τ) := fun v ↦ by
      simp [f, Matrix.smul_mulVec, Matrix.one_mulVec]
    have haff := map_affine_properComplexGaussianMeasure (0 : ι → ℂ) hS.posSemidef
      ((Real.sqrt τ : ℂ) • (1 : Matrix ι ι ℂ)) 0
    simp only [Matrix.mulVec_zero, add_zero, hL] at haff
    rw [funext hLv] at haff
    have hτS_smul : (τ : ℂ) • S = τ • S := by ext i j; simp [Complex.real_smul]
    have hτS : ((τ : ℂ) • S).PosDef := by rw [hτS_smul]; exact hS.smul hτpos
    rw [haff, properComplexGaussianMeasure_eq_withDensity 0 hτS,
      properComplexGaussianPDF_eq_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [properComplexGaussianPDFReal_of_posDef 0 y hτS]
    have hdet : ((τ : ℂ) • S).det.re = τ ^ Fintype.card ι * S.det.re := by
      rw [Matrix.det_smul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hquad : (star (y - 0) ⬝ᵥ ((τ : ℂ) • S)⁻¹ *ᵥ (y - 0)).re =
        complexMahalanobisForm S y / τ := by
      simp only [sub_zero]
      rw [← complexMahalanobisForm_def, complexMahalanobisForm_smul_left hτpos, div_eq_inv_mul]
    rw [hdet, hquad]; congr 1; rw [neg_div]; field_simp
  -- Step 3: Match the `τ`-marginal lintegral of `K τ y` with `cesDensity` almost everywhere.
  have hae_marg : ∀ᵐ y ∂(volume : Measure (ι → ℂ)),
      (∫⁻ τ in Set.Ioi (0 : ℝ), K τ y) =
        ENNReal.ofReal (cesDensity S (cesScaleMixtureDensityGen (Fintype.card ι) pτ) y) := by
    filter_upwards [integrableOn_scaleMixture_kernel hS hpτ_meas hpτ_nonneg hpτ_int] with y hy
    have hconst : (fun τ : ℝ ↦ pτ τ * ((S.det.re)⁻¹ * (Real.pi ^ Fintype.card ι)⁻¹ *
          (τ ^ Fintype.card ι)⁻¹ * Real.exp (-complexMahalanobisForm S y / τ))) =
        (fun τ : ℝ ↦ ((S.det.re)⁻¹ * (Real.pi ^ Fintype.card ι)⁻¹) *
          ((τ ^ Fintype.card ι)⁻¹ * Real.exp (-complexMahalanobisForm S y / τ) * pτ τ)) := by
      funext τ; ring
    have hint_y : IntegrableOn (fun τ : ℝ ↦ pτ τ * ((S.det.re)⁻¹ *
          (Real.pi ^ Fintype.card ι)⁻¹ * (τ ^ Fintype.card ι)⁻¹ *
          Real.exp (-complexMahalanobisForm S y / τ))) (Set.Ioi (0 : ℝ)) :=
      hconst ▸ hy.const_mul _
    have hnn_y : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun τ : ℝ ↦ pτ τ * ((S.det.re)⁻¹ *
          (Real.pi ^ Fintype.card ι)⁻¹ * (τ ^ Fintype.card ι)⁻¹ *
          Real.exp (-complexMahalanobisForm S y / τ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
      exact mul_nonneg (hpτ_nonneg τ hτ) (by positivity)
    dsimp only [K]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y, hconst, integral_const_mul,
      cesDensity_def, cesScaleMixtureDensityGen_def, mul_assoc]
  -- Step 4: Disintegrate the product measure and swap integrals via Tonelli.
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs), withDensity_apply _ hs]
  calc
    ∫⁻ τ, μ ((fun v : ι → ℂ ↦ (v, τ)) ⁻¹' (f ⁻¹' s)) ∂ρ =
        ∫⁻ τ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (pτ τ) * μ ((fun v : ι → ℂ ↦ (v, τ)) ⁻¹' (f ⁻¹' s)) := by
      dsimp only [ρ]
      exact lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
        (measurable_measure_prodMk_right (μ := μ) (hf hs))
    _ = ∫⁻ τ in Set.Ioi (0 : ℝ), ∫⁻ y in s, K τ y := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτ_set : μ ((fun v : ι → ℂ ↦ (v, τ)) ⁻¹' (f ⁻¹' s)) =
          (μ.map (fun v ↦ f (v, τ))) s := (Measure.map_apply (by fun_prop) hs).symm
      rw [hτ_set, hmap_slice τ hτ, withDensity_apply _ hs, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hs fun y _ ↦ ?_
      dsimp only [K]
      rw [ENNReal.ofReal_mul (hpτ_nonneg τ hτ)]
    _ = ∫⁻ y in s, ∫⁻ τ in Set.Ioi (0 : ℝ), K τ y := lintegral_lintegral_swap hK.aemeasurable
    _ = ∫⁻ y in s, ENNReal.ofReal
          (cesDensity S (cesScaleMixtureDensityGen (Fintype.card ι) pτ) y) :=
      lintegral_congr_ae (ae_restrict_of_ae hae_marg)

/-- **Complex MVT scale-mixture marginal density theorem**: for `S.PosDef` and `ν > 0`, pushing
`(properComplexGaussianMeasure 0 S).prod (chiSquaredMeasure ν)` forward along
`(v, s) ↦ (Real.sqrt (ν / s) : ℂ) • v` yields
`volume.withDensity (fun y ↦ ENNReal.ofReal (cesDensity S (complexMvtDensityGen |ι| ν) y))`. -/
theorem map_mvtScaleMixture_properComplexGaussianMeasure_eq_withDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ} (hS : S.PosDef)
    {ν : ℝ} (hν : 0 < ν) :
    ((properComplexGaussianMeasure 0 S).prod (chiSquaredMeasure ν)).map
        (fun p : (ι → ℂ) × ℝ ↦ (Real.sqrt (ν / p.2) : ℂ) • p.1) =
      volume.withDensity (fun y ↦
        ENNReal.ofReal (cesDensity S (complexMvtDensityGen (Fintype.card ι) ν) y)) := by
  have : IsProbabilityMeasure (chiSquaredMeasure ν) :=
    isProbabilityMeasure_chiSquaredMeasure hν.le
  have hν2 : 0 < ν / 2 := half_pos hν
  -- Step 1: Identify the pushforward law of `τ = ν / s` as `inverseGammaMeasure (ν / 2) (ν / 2)`.
  have hchi_inv : (chiSquaredMeasure ν).map (fun s : ℝ ↦ ν / s) =
      inverseGammaMeasure (ν / 2) (ν / 2) := by
    have hcomp : (fun s : ℝ ↦ ν / s) = (ν * ·) ∘ Inv.inv := by funext s; simp [div_eq_mul_inv]
    rw [chiSquaredMeasure_eq_gammaMeasure hν, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← inverseGammaMeasure_of_pos hν2 one_half_pos, inverseGammaMeasure_map_const_mul hν]
    ring_nf
  have hinv_dens : inverseGammaMeasure (ν / 2) (ν / 2) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun τ ↦ ENNReal.ofReal (inverseGammaPDFReal (ν / 2) (ν / 2) τ)) := by
    have h_eq : inverseGammaPDF (ν / 2) (ν / 2) =
        fun τ ↦ ENNReal.ofReal (inverseGammaPDFReal (ν / 2) (ν / 2) τ) :=
      funext (inverseGammaPDF_eq_ofReal _ _)
    rw [inverseGammaMeasure_eq_withDensity, h_eq, ← restrict_withDensity measurableSet_Ioi,
      Measure.restrict_eq_self_of_ae_mem]
    rw [← h_eq, ← inverseGammaMeasure_eq_withDensity]
    exact ae_pos_inverseGammaMeasure (ν / 2) (ν / 2)
  have hprod : ((properComplexGaussianMeasure 0 S).prod (chiSquaredMeasure ν)).map
        (Prod.map id (fun s : ℝ ↦ ν / s)) =
      (properComplexGaussianMeasure 0 S).prod
        ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
          (fun τ ↦ ENNReal.ofReal (inverseGammaPDFReal (ν / 2) (ν / 2) τ))) := by
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, hchi_inv,
      hinv_dens]
  have hcomp_f : (fun p : (ι → ℂ) × ℝ ↦ (Real.sqrt (ν / p.2) : ℂ) • p.1) =
      (fun p : (ι → ℂ) × ℝ ↦ (Real.sqrt p.2 : ℂ) • p.1) ∘
        Prod.map id (fun s : ℝ ↦ ν / s) := rfl
  have hpτ_int : ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (inverseGammaPDFReal (ν / 2) (ν / 2) τ) =
      1 := by
    have huniv := (isProbabilityMeasure_inverseGammaMeasure hν2 hν2).measure_univ
    rwa [hinv_dens, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  -- Step 2: Apply the general scale-mixture theorem and simplify the Inverse-Gamma generator.
  rw [hcomp_f, ← Measure.map_map (by fun_prop) (by fun_prop), hprod,
    map_scaleMixture_properComplexGaussianMeasure_eq_withDensity hS
      (measurable_inverseGammaPDFReal _ _)
      (fun τ _ ↦ inverseGammaPDFReal_nonneg _ _ τ) hpτ_int]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [cesDensity_def, cesScaleMixtureDensityGen_inverseGammaPDFReal_mvt
    (Fintype.card ι) hν (complexMahalanobisForm_nonneg hS.posSemidef y)]

end ScaleMixtureCES

/-! ### 2. Chi-Squared Moment Shift, Huber Consistency Factor, and MVT Kurtosis -/

section MomentsAndKurtosis

private lemma integrable_chiSquaredPDFReal_of_pos {k : ℝ} (hk : 0 < k) :
    Integrable (chiSquaredPDFReal k) := by
  rw [show chiSquaredPDFReal k = gammaPDFReal (k / 2) (1 / 2)
    from funext (chiSquaredPDFReal_eq_gammaPDFReal k)]
  exact integrable_gammaPDFReal (half_pos hk) one_half_pos

/-- **Chi-squared truncated first-moment tail-shift identity**: for `N > 0` and any `c : ℝ`,
`(1 / (2 * N)) * ∫ t in Ioo 0 (2 * c ^ 2), t * chiSquaredPDFReal (2 * N) t` equals
`cdf (chiSquaredMeasure (2 * (N + 1))) (2 * c ^ 2)`. -/
theorem integral_Ioo_mul_chiSquaredPDFReal_two_mul (N : ℕ) (hN : 0 < N) (c : ℝ) :
    (1 / (2 * N : ℝ)) *
        ∫ t in Set.Ioo 0 (2 * c ^ 2), t * chiSquaredPDFReal (2 * N) t =
      cdf (chiSquaredMeasure (2 * (N + 1))) (2 * c ^ 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  -- Step 1: Identify the scaled integrand with `chiSquaredPDFReal (2 * (N + 1))` on `(0, 2c²)`.
  have hker : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * c ^ 2),
      (1 / (2 * N : ℝ)) * (t * chiSquaredPDFReal (2 * N) t) =
        chiSquaredPDFReal (2 * (N + 1)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    rw [chiSquaredPDFReal_of_nonneg ht0.le, chiSquaredPDFReal_of_nonneg ht0.le]
    have hpow_t : t * t ^ ((N : ℝ) - 1) = t ^ (N : ℝ) := by
      rw [Real.rpow_sub_one ht0.ne']; field_simp
    have hpow_2 : (2 : ℝ) ^ ((N : ℝ) + 1) = (2 : ℝ) ^ (N : ℝ) * 2 :=
      Real.rpow_add_one two_ne_zero (N : ℝ)
    have hGam : Real.Gamma ((N : ℝ) + 1) = (N : ℝ) * Real.Gamma (N : ℝ) :=
      Real.Gamma_add_one hN_pos.ne'
    have hGamN : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hN_pos).ne'
    have h2pow_ne : (2 : ℝ) ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [show 2 * (N : ℝ) / 2 = (N : ℝ) by ring,
      show 2 * ((N : ℝ) + 1) / 2 = (N : ℝ) + 1 by ring,
      show (N : ℝ) + 1 - 1 = (N : ℝ) by ring, ← hpow_t, hpow_2, hGam]
    field_simp
  -- Step 2: Extend `(0, 2 * c ^ 2)` to `Iic (2 * c ^ 2)` and match with the chi-squared CDF.
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo hker,
    ← integral_Ioc_eq_integral_Ioo]
  have hint_pdf : Integrable (chiSquaredPDFReal (2 * (N + 1))) :=
    integrable_chiSquaredPDFReal_of_pos (by positivity)
  have hIic0 : ∫ t in Set.Iic (0 : ℝ), chiSquaredPDFReal (2 * (N + 1)) t = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦ chiSquaredPDFReal_of_neg ht
  have hsplit_int : ∫ t in Set.Ioc 0 (2 * c ^ 2), chiSquaredPDFReal (2 * (N + 1)) t =
      ∫ t in Set.Iic (2 * c ^ 2), chiSquaredPDFReal (2 * (N + 1)) t := by
    rw [← Set.Iic_union_Ioc_eq_Iic (by positivity : (0 : ℝ) ≤ 2 * c ^ 2),
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_pdf.integrableOn hint_pdf.integrableOn, hIic0, zero_add]
  rw [hsplit_int]
  have hcdf : cdf (chiSquaredMeasure (2 * (N + 1))) (2 * c ^ 2) =
      ∫ t in Set.Iic (2 * c ^ 2), chiSquaredPDFReal (2 * (N + 1)) t := by
    rw [chiSquaredMeasure_eq_gammaMeasure (by positivity),
      show (2 * ((N : ℝ) + 1)) / 2 = (N : ℝ) + 1 by ring,
      cdf_gammaMeasure_eq_integral hNp1 one_half_pos]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
    rw [chiSquaredPDFReal_eq_gammaPDFReal]; congr 1; ring
  exact hcdf.symm

/-- **Huber consistency factor closed form** under `chiSquaredMeasure (2 * N)`: for `N > 0` and
any `c : ℝ`, with `ψ(t) = if t ≤ c ^ 2 then t else c ^ 2`,
`N⁻¹ * ∫ t, ψ (t / 2) ∂chiSquaredMeasure (2 * N)` equals
`cdf (chiSquaredMeasure (2 * (N + 1))) (2 * c ^ 2) + c ^ 2 * (1 - cdf ...) / N`. -/
theorem huberConsistency_chiSquared (N : ℕ) (hN : 0 < N) (c : ℝ) :
    (N : ℝ)⁻¹ * ∫ t, (if t / 2 ≤ c ^ 2 then t / 2 else c ^ 2) ∂chiSquaredMeasure (2 * N) =
      cdf (chiSquaredMeasure (2 * (N + 1))) (2 * c ^ 2) +
        c ^ 2 * (1 - cdf (chiSquaredMeasure (2 * N)) (2 * c ^ 2)) / N := by
  have hk : (0 : ℝ) < 2 * N := by positivity
  have : IsProbabilityMeasure (chiSquaredMeasure (2 * N)) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  -- Step 1: Rewrite the `chiSquaredMeasure (2 * N)` integral as a Lebesgue integral on `(0, ∞)`.
  let g : ℝ → ℝ := fun t ↦ if t / 2 ≤ c ^ 2 then t / 2 else c ^ 2
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le (measurable_id.div_const 2) measurable_const)
      (measurable_id.div_const 2) measurable_const
  have hg_le : ∀ t, g t ≤ c ^ 2 := fun t ↦ by
    dsimp only [g]; split_ifs with h <;> [exact h; exact le_rfl]
  have hg_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ g t := fun t ht ↦ by
    dsimp only [g]; split_ifs <;> [exact (half_pos (Set.mem_Ioi.mp ht)).le; exact sq_nonneg c]
  have hint_pdf : Integrable (chiSquaredPDFReal (2 * N)) := integrable_chiSquaredPDFReal_of_pos hk
  have hint_g : IntegrableOn (fun t ↦ chiSquaredPDFReal (2 * N) t * g t) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' (hint_pdf.const_mul (c ^ 2)).integrableOn
      ((measurable_chiSquaredPDFReal _).mul hg_meas).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hpdf_nn : 0 ≤ chiSquaredPDFReal (2 * N) t := chiSquaredPDFReal_nonneg hk.le t
    rw [Real.norm_of_nonneg (mul_nonneg hpdf_nn (hg_nonneg t ht)), mul_comm (c ^ 2)]
    exact mul_le_mul_of_nonneg_left (hg_le t) hpdf_nn
  have htrans : ∫ t, g t ∂chiSquaredMeasure (2 * N) =
      ∫ t in Set.Ioi (0 : ℝ), chiSquaredPDFReal (2 * N) t * g t := by
    rw [chiSquaredMeasure_eq_withDensity hk,
      show chiSquaredPDF (2 * N) = fun t ↦ ENNReal.ofReal (chiSquaredPDFReal (2 * N) t)
        from funext (chiSquaredPDF_eq_ofReal _),
      integral_withDensity_ofReal (measurable_chiSquaredPDFReal _).aemeasurable
        (ae_of_all _ (chiSquaredPDFReal_nonneg hk.le)),
      ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Set.Ioi (0 : ℝ))]
    · exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ rfl
    · filter_upwards [Measure.ae_ne volume 0] with t ht0 ht
      rw [chiSquaredPDFReal_of_neg (lt_of_le_of_ne (not_lt.mp ht) ht0), smul_eq_mul, zero_mul]
  -- Step 2: Split `(0, ∞)` at `2 * c ^ 2` into the truncated moment term and the tail term.
  rw [show (∫ t, (if t / 2 ≤ c ^ 2 then t / 2 else c ^ 2) ∂chiSquaredMeasure (2 * N)) =
      ∫ t, g t ∂chiSquaredMeasure (2 * N) from rfl, htrans]
  have hsplit_union : Set.Ioc (0 : ℝ) (2 * c ^ 2) ∪ Set.Ioi (2 * c ^ 2) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi (by positivity)
  rw [← hsplit_union, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_g.mono_set (hsplit_union ▸ Set.subset_union_left))
    (hint_g.mono_set (hsplit_union ▸ Set.subset_union_right)), mul_add]
  have hleft : (N : ℝ)⁻¹ * ∫ t in Set.Ioc (0 : ℝ) (2 * c ^ 2),
        chiSquaredPDFReal (2 * N) t * g t =
      cdf (chiSquaredMeasure (2 * (N + 1))) (2 * c ^ 2) := by
    have hfun : Set.EqOn (fun t ↦ chiSquaredPDFReal (2 * N) t * g t)
        (fun t ↦ (2 : ℝ)⁻¹ * (t * chiSquaredPDFReal (2 * N) t)) (Set.Ioc (0 : ℝ) (2 * c ^ 2)) :=
      fun t ht ↦ by
        dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [ht.2]) h]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hfun, integral_const_mul,
      integral_Ioc_eq_integral_Ioo, ← mul_assoc,
      ← integral_Ioo_mul_chiSquaredPDFReal_two_mul N hN c]
    congr 1; field_simp
  have hright_tail : ∫ t in Set.Ioi (2 * c ^ 2), chiSquaredPDFReal (2 * N) t =
      1 - cdf (chiSquaredMeasure (2 * N)) (2 * c ^ 2) := by
    have hmeas : (chiSquaredMeasure (2 * N)).real (Set.Ioi (2 * c ^ 2)) =
        ∫ t in Set.Ioi (2 * c ^ 2), chiSquaredPDFReal (2 * N) t := by
      rw [chiSquaredMeasure_eq_withDensity hk,
        show chiSquaredPDF (2 * N) = fun t ↦ ENNReal.ofReal (chiSquaredPDFReal (2 * N) t)
          from funext (chiSquaredPDF_eq_ofReal _)]
      exact measureReal_withDensity_ofReal (ae_of_all _ (chiSquaredPDFReal_nonneg hk.le))
        measurableSet_Ioi (measurable_chiSquaredPDFReal _).aemeasurable.restrict
    rw [← hmeas, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hright : (N : ℝ)⁻¹ * ∫ t in Set.Ioi (2 * c ^ 2),
        chiSquaredPDFReal (2 * N) t * g t =
      c ^ 2 * (1 - cdf (chiSquaredMeasure (2 * N)) (2 * c ^ 2)) / N := by
    have hfun : Set.EqOn (fun t ↦ chiSquaredPDFReal (2 * N) t * g t)
        (fun t ↦ c ^ 2 * chiSquaredPDFReal (2 * N) t) (Set.Ioi (2 * c ^ 2)) := fun t ht ↦ by
      dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [Set.mem_Ioi.mp ht])]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul, hright_tail]; ring
  rw [hleft, hright]

/-- **Huber consistency factor closed form** under `properComplexGaussianMeasure 0 S` (`S.PosDef`,
`0 < |ι|`): `(|ι| : ℝ)⁻¹ * ∫ y, ψ (complexMahalanobisForm S y) ∂properComplexGaussianMeasure 0 S`
equals `cdf (chiSquaredMeasure (2 * (|ι| + 1))) (2 * c ^ 2) + c ^ 2 * (1 - cdf ...) / |ι|`,
where `ψ(t) = if t ≤ c ^ 2 then t else c ^ 2`. -/
theorem huberConsistency_properComplexGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {S : Matrix ι ι ℂ} (hS : S.PosDef) (c : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ *
        ∫ y, (if complexMahalanobisForm S y ≤ c ^ 2 then complexMahalanobisForm S y else c ^ 2)
          ∂properComplexGaussianMeasure 0 S =
      cdf (chiSquaredMeasure (2 * (Fintype.card ι + 1))) (2 * c ^ 2) +
        c ^ 2 * (1 - cdf (chiSquaredMeasure (2 * Fintype.card ι)) (2 * c ^ 2)) /
          Fintype.card ι := by
  let ψ : ℝ → ℝ := fun t ↦ if t ≤ c ^ 2 then t else c ^ 2
  have hψ : Measurable ψ :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id measurable_const
  rw [show (∫ y, (if complexMahalanobisForm S y ≤ c ^ 2
        then complexMahalanobisForm S y else c ^ 2) ∂properComplexGaussianMeasure 0 S) =
      ∫ y, ψ (complexMahalanobisForm S y) ∂properComplexGaussianMeasure 0 S from rfl,
    integral_comp_complexMahalanobisForm_properComplexGaussian hS hψ]
  exact huberConsistency_chiSquared (Fintype.card ι) hι c

/-- **Exact complex MVT Fisher-information kurtosis parameter $\psi_1^{\mathrm{MVT}}$**:
for `0 < Fintype.card ι`, `S.PosDef`, and `0 < ν`, under the scale-mixture MVT law of
`(Real.sqrt (ν / s) : ℂ) • v` with `v ~ properComplexGaussianMeasure 0 S` and
`s ~ chiSquaredMeasure ν` independently, letting `ψ_MVT(t) = t * ((ν + 2 * N) / (ν + 2 * t))`,
`(∫ p, (ψ_MVT (complexMahalanobisForm S ((Real.sqrt (ν / p.2) : ℂ) • p.1))) ^ 2 ∂(...))`
divided by `N * (N + 1)` equals `(2 * N + ν) / (2 * (N + 1) + ν)`. -/
theorem psi1_complexMvt {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι)
    {S : Matrix ι ι ℂ} (hS : S.PosDef) {ν : ℝ} (hν : 0 < ν) :
    (∫ p : (ι → ℂ) × ℝ,
        (complexMahalanobisForm S ((Real.sqrt (ν / p.2) : ℂ) • p.1) *
          ((ν + 2 * Fintype.card ι) /
            (ν + 2 * complexMahalanobisForm S ((Real.sqrt (ν / p.2) : ℂ) • p.1)))) ^ 2
        ∂((properComplexGaussianMeasure 0 S).prod (chiSquaredMeasure ν))) /
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 1)) =
      (2 * Fintype.card ι + ν) / (2 * (Fintype.card ι + 1) + ν) := by
  let N : ℕ := Fintype.card ι
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hι
  have : IsProbabilityMeasure (chiSquaredMeasure ν) :=
    isProbabilityMeasure_chiSquaredMeasure hν.le
  -- Step 1: Express the integrand almost everywhere as `((ν + 2 * N) / 2) ^ 2 * ratio ^ 2`.
  let μ : Measure (ι → ℂ) := properComplexGaussianMeasure 0 S
  let χ : Measure ℝ := chiSquaredMeasure ν
  let ratio : (ι → ℂ) × ℝ → ℝ := fun p ↦
    (2 * complexMahalanobisForm S p.1) / (2 * complexMahalanobisForm S p.1 + p.2)
  have hratio_meas : Measurable ratio := by dsimp only [ratio]; fun_prop
  have hae_eq : (fun p : (ι → ℂ) × ℝ ↦
        (complexMahalanobisForm S ((Real.sqrt (ν / p.2) : ℂ) • p.1) *
          ((ν + 2 * N) /
            (ν + 2 * complexMahalanobisForm S ((Real.sqrt (ν / p.2) : ℂ) • p.1)))) ^ 2)
      =ᵐ[μ.prod χ]
      (fun p : (ι → ℂ) × ℝ ↦ ((ν + 2 * N) / 2) ^ 2 * (ratio p) ^ 2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_pos_chiSquaredMeasure hν)] with p hp
    have hs : 0 < p.2 := hp
    have hq_nn : 0 ≤ complexMahalanobisForm S p.1 := complexMahalanobisForm_nonneg hS.posSemidef p.1
    have hws_pos : 0 < 2 * complexMahalanobisForm S p.1 + p.2 := by linarith
    have hform : complexMahalanobisForm S ((Real.sqrt (ν / p.2) : ℂ) • p.1) =
        (ν / p.2) * complexMahalanobisForm S p.1 := by
      rw [complexMahalanobisForm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (div_pos hν hs).le]
    have hdenom : ν + 2 * ((ν / p.2) * complexMahalanobisForm S p.1) =
        ν * (2 * complexMahalanobisForm S p.1 + p.2) / p.2 := by field_simp [hs.ne']; ring
    rw [hform, hdenom]
    dsimp only [ratio]
    have hterm : (ν / p.2) * complexMahalanobisForm S p.1 *
          ((ν + 2 * N) / (ν * (2 * complexMahalanobisForm S p.1 + p.2) / p.2)) =
        ((ν + 2 * N) / 2) *
          ((2 * complexMahalanobisForm S p.1) / (2 * complexMahalanobisForm S p.1 + p.2)) := by
      field_simp [hν.ne', hs.ne', hws_pos.ne']
    rw [hterm, mul_pow]
  -- Step 2: Identify the law of `ratio` as `betaMeasure N (ν / 2)`.
  have hmap_beta : (μ.prod χ).map ratio = betaMeasure (N : ℝ) (ν / 2) := by
    have hcomp : ratio = (fun q : ℝ × ℝ ↦ q.1 / (q.1 + q.2)) ∘
        Prod.map (fun v : ι → ℂ ↦ 2 * complexMahalanobisForm S v) id := rfl
    have hprod : (μ.prod χ).map (Prod.map (fun v : ι → ℂ ↦ 2 * complexMahalanobisForm S v) id) =
        (gammaMeasure (N : ℝ) (1 / 2)).prod (gammaMeasure (ν / 2) (1 / 2)) := by
      rw [← Measure.map_prod_map μ χ
        (by fun_prop : Measurable fun v : ι → ℂ ↦ 2 * complexMahalanobisForm S v) measurable_id]
      dsimp only [μ, χ]
      rw [Measure.map_id, map_two_mul_complexMahalanobisForm_properComplexGaussian hS,
        chiSquaredMeasure_eq_gammaMeasure (by positivity : (0 : ℝ) < 2 * N),
        chiSquaredMeasure_eq_gammaMeasure hν, show (2 * (N : ℝ)) / 2 = (N : ℝ) by ring]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hprod,
      map_div_add_gammaMeasure hN_pos (half_pos hν) one_half_pos]
  -- Step 3: Evaluate the second Beta moment and simplify Gamma factors.
  have hint_ratio : ∫ p, (ratio p) ^ 2 ∂(μ.prod χ) = ∫ u, u ^ 2 ∂betaMeasure (N : ℝ) (ν / 2) := by
    rw [← hmap_beta, integral_map hratio_meas.aemeasurable (by fun_prop)]
  rw [integral_congr_ae hae_eq, integral_const_mul, hint_ratio,
    integral_pow_betaMeasure hN_pos (half_pos hν) 2]
  have hGN : Real.Gamma ((N : ℝ) + 2) = ((N : ℝ) + 1) * (N : ℝ) * Real.Gamma (N : ℝ) := by
    rw [show (N : ℝ) + 2 = ((N : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one hN_pos.ne']; ring
  have hGNν : Real.Gamma ((N : ℝ) + ν / 2 + 2) =
      ((N : ℝ) + ν / 2 + 1) * ((N : ℝ) + ν / 2) * Real.Gamma ((N : ℝ) + ν / 2) := by
    rw [show (N : ℝ) + ν / 2 + 2 = ((N : ℝ) + ν / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]; ring
  norm_num only [Nat.cast_ofNat]
  rw [hGN, hGNν]
  have hGN_ne : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hN_pos).ne'
  have hGNν_ne : Real.Gamma ((N : ℝ) + ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsum1 : (N : ℝ) + ν / 2 ≠ 0 := by positivity
  have hsum2 : (N : ℝ) + ν / 2 + 1 ≠ 0 := by positivity
  have hd_ne : 2 * ((N : ℝ) + 1) + ν ≠ 0 := by positivity
  field_simp [hGN_ne, hGNν_ne, hsum1, hsum2, hd_ne]; ring

end MomentsAndKurtosis

/-! ### 3. Nontrivial `Fin 2` Complex Hermitian Witness -/

section NonVacuityWitness

private theorem exists_fin2_complex_hermitian_ces_witness :
    Nontrivial (Fin 2 → ℂ) ∧
      ∃ (S : Matrix (Fin 2) (Fin 2) ℂ) (y : Fin 2 → ℂ),
        S.PosDef ∧ S 0 1 ≠ 0 ∧ y ≠ 0 ∧
        complexMahalanobisForm S y = 2 ∧
        complexMvtDensityGen 2 2 (complexMahalanobisForm S y) = 2 / (27 * Real.pi ^ 2) ∧
        cesDensity S (complexMvtDensityGen 2 2) y = 2 / (81 * Real.pi ^ 2) := by
  obtain ⟨hnt, S, y, hS_pd, hS01, hy, hdet, hform, _⟩ :=
    exists_fin2_complexMahalanobisForm_witness
  have hmvt : complexMvtDensityGen 2 2 (complexMahalanobisForm S y) = 2 / (27 * Real.pi ^ 2) := by
    rw [hform, complexMvtDensityGen_def]
    have hG3 : Real.Gamma ((2 : ℕ) + (2 : ℝ) / 2) = 2 := by
      norm_num [show (2 : ℝ) + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    have hG1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by simp
    have hbase : 1 + 2 * (2 : ℝ) / 2 = 3 := by norm_num
    have hexp : -(↑(2 : ℕ) : ℝ) - 2 / 2 = -3 := by norm_num
    rw [hG3, hG1, hbase, hexp, Real.rpow_neg (by norm_num),
      show (3 : ℝ) ^ (3 : ℝ) = 27 by norm_num]
    field_simp
  have hces : cesDensity S (complexMvtDensityGen 2 2) y = 2 / (81 * Real.pi ^ 2) := by
    rw [cesDensity_def, hdet, hmvt]
    ring
  exact ⟨hnt, S, y, hS_pd, hS01, hy, hform, hmvt, hces⟩

end NonVacuityWitness

end PaperLib.ProbabilityTheory

end
