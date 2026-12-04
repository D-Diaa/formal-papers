module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Minimum Relative Entropy Moment Projection and Exponential Tilting

Reusable measure-theoretic and variational theory for minimum relative entropy moment projection
(exponential-family tilting and Csiszár's I-projection) on general measurable spaces:

1. **Moment operator and exponential tilting**: `momentVec R μ`, `expTiltDensity R lam`, and
   `expTiltMeasure μ R lam`, with mutual absolute continuity, Bochner reweighting, and
   probability-normalization characterization.
2. **Csiszár's Pythagorean identity and unique KL projection**: log-likelihood ratios for
   `expTiltMeasure`, Csiszár's Pythagorean identity `klDiv φ μ = klDiv φ μ* + klDiv μ* μ`,
   its `.toReal` form, and global unique minimality (including the unit-mass specialization).
3. **Dual residual, Jacobian definiteness, differentiability, and Newton step**: `momentResidual`,
   symmetric negative-definite `momentResidualJacobian` under `μ`-a.e. linear independence,
   Fréchet and directional differentiability (`HasFDerivAt`, `HasDerivAt`), `momentNewtonStep`,
   and global uniqueness of Lagrange multipliers.
4. **Finite weighted discrete ensembles and convex-hull obstruction**: exact finite-sum formulas
   for `empiricalEnsembleMeasure w X`, conic and hyperplane feasibility obstructions, and a
   concrete two-point benchmark witness on `Fin 2`.

## Main declarations

All declarations live in `namespace PaperLib.InformationTheory.KullbackLeibler`:

* `momentVec`, `expTiltDensity`, `expTiltMeasure`, `expTiltMeasure_absolutelyContinuous`,
  `absolutelyContinuous_expTiltMeasure`, `integral_expTiltMeasure`,
  `isProbabilityMeasure_expTiltMeasure_iff`.
* `llr_expTiltMeasure_left_ae`, `llr_expTiltMeasure_right_ae`,
  `klDiv_eq_klDiv_expTiltMeasure_add`, `toReal_klDiv_eq_toReal_klDiv_expTiltMeasure_add`,
  `klDiv_expTiltMeasure_le_klDiv`, `klDiv_eq_klDiv_expTiltMeasure_iff`,
  `isProbabilityMeasure_expTiltMeasure_and_klDiv_eq_iff_of_const_one`.
* `momentResidual`, `momentResidualJacobian`, `isSymm_momentResidualJacobian`,
  `dotProduct_momentResidualJacobian_mulVec`, `dotProduct_momentResidualJacobian_mulVec_neg`,
  `posDef_neg_momentResidualJacobian`, `isUnit_det_momentResidualJacobian`,
  `isUnit_momentResidualJacobian`, `hasFDerivAt_momentResidual`,
  `hasDerivAt_momentResidual_line`, `momentNewtonStep`, `momentNewtonStep_zero`,
  `eq_of_expTiltMeasure_eq`, `eq_of_momentResidual_eq_zero`.
* `empiricalEnsembleMeasure`, `momentVec_empiricalEnsembleMeasure`,
  `expTiltMeasure_empiricalEnsembleMeasure`, `momentResidual_empiricalEnsembleMeasure`,
  `momentResidualJacobian_empiricalEnsembleMeasure`, `momentResidual_ne_zero_of_conic_sep`,
  `momentResidual_ne_zero_of_hyperplane_sep`,
  `momentResidual_ne_zero_of_const_one_hyperplane_sep`, `twoPointUniformMeasure`, `twoPointObs`,
  `twoPointTarget`, `twoPoint_momentProjection_benchmark`.
-/

public section

open InformationTheory MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory.KullbackLeibler

/-! ### 1. Moment operator and exponential tilting -/

section MomentVec

variable {α ι : Type*} [MeasurableSpace α]

/-- The moment vector `i ↦ ∫ x, R i x ∂μ` of real observables `R : ι → α → ℝ` under `μ`. -/
noncomputable def momentVec (R : ι → α → ℝ) (μ : Measure α) : ι → ℝ :=
  fun i ↦ ∫ x, R i x ∂μ

/-- Definitional unfolding of `momentVec`. -/
theorem momentVec_def (R : ι → α → ℝ) (μ : Measure α) :
    momentVec R μ = fun i ↦ ∫ x, R i x ∂μ := by rfl

/-- Coordinate evaluation of `momentVec`. -/
@[simp, grind =]
theorem momentVec_apply (R : ι → α → ℝ) (μ : Measure α) (i : ι) :
    momentVec R μ i = ∫ x, R i x ∂μ := by rw [momentVec_def]

@[simp, grind =]
theorem momentVec_zero_measure (R : ι → α → ℝ) :
    momentVec R (0 : Measure α) = 0 := by ext i; simp [momentVec_apply]

@[simp, grind =]
theorem momentVec_zero_fun (μ : Measure α) :
    momentVec (0 : ι → α → ℝ) μ = 0 := by ext i; simp [momentVec_apply]

/-- Scaling a measure by a nonnegative real scales `momentVec` linearly. -/
theorem momentVec_smul (R : ι → α → ℝ) (c : ℝ≥0) (μ : Measure α) :
    momentVec R (c • μ) = c • momentVec R μ := by
  ext i; simp [momentVec_apply, integral_smul_nnreal_measure]

/-- Scaling a measure by an extended nonnegative real scales `momentVec` by `c.toReal`. -/
theorem momentVec_ennreal_smul (R : ι → α → ℝ) (c : ℝ≥0∞) (μ : Measure α) :
    momentVec R (c • μ) = c.toReal • momentVec R μ := by
  ext i; simp [momentVec_apply, integral_smul_measure]

/-- Additivity of `momentVec` with respect to measure addition under integrability. -/
theorem momentVec_add {R : ι → α → ℝ} {μ ν : Measure α}
    (hμ : ∀ i, Integrable (R i) μ) (hν : ∀ i, Integrable (R i) ν) :
    momentVec R (μ + ν) = momentVec R μ + momentVec R ν := by
  ext i; simp [momentVec_apply, integral_add_measure (hμ i) (hν i)]

/-- Additivity of `momentVec` over a finite sum of measures. -/
theorem momentVec_sum_measure {J : Type*} (s : Finset J) {R : ι → α → ℝ} {μs : J → Measure α}
    (h : ∀ j ∈ s, ∀ i, Integrable (R i) (μs j)) :
    momentVec R (∑ j ∈ s, μs j) = ∑ j ∈ s, momentVec R (μs j) := by
  ext i; rw [momentVec_apply, integral_finsetSum_measure fun j hj ↦ h j hj i, Finset.sum_apply]
  rfl

/-- Scalar homogeneity of `momentVec` in the observable family. -/
theorem momentVec_smul_fun (c : ℝ) (R : ι → α → ℝ) (μ : Measure α) :
    momentVec (c • R) μ = c • momentVec R μ := by
  ext i; simp [momentVec_apply, integral_const_mul]

/-- Additivity of `momentVec` in the observable family under integrability. -/
theorem momentVec_add_fun {R₁ R₂ : ι → α → ℝ} {μ : Measure α}
    (h₁ : ∀ i, Integrable (R₁ i) μ) (h₂ : ∀ i, Integrable (R₂ i) μ) :
    momentVec (R₁ + R₂) μ = momentVec R₁ μ + momentVec R₂ μ := by
  ext i; simp [momentVec_apply, integral_add (h₁ i) (h₂ i)]

/-- `momentVec` respects `μ`-a.e. equality of each observable coordinate. -/
theorem momentVec_congr_ae {R₁ R₂ : ι → α → ℝ} {μ : Measure α}
    (h : ∀ i, R₁ i =ᵐ[μ] R₂ i) : momentVec R₁ μ = momentVec R₂ μ := by
  ext i; exact integral_congr_ae (h i)

end MomentVec

section ExpTiltNoMeas

variable {α ι : Type*} [Fintype ι]

/-- Unnormalized exponential tilting density `x ↦ exp (∑ i, lam i * R i x)`. -/
noncomputable def expTiltDensity (R : ι → α → ℝ) (lam : ι → ℝ) (x : α) : ℝ :=
  Real.exp (∑ i, lam i * R i x)

/-- Definitional unfolding of `expTiltDensity` as a function of `x`. -/
theorem expTiltDensity_def (R : ι → α → ℝ) (lam : ι → ℝ) :
    expTiltDensity R lam = fun x ↦ Real.exp (∑ i, lam i * R i x) := by rfl

/-- Pointwise formula for `expTiltDensity`. -/
@[simp, grind =]
theorem expTiltDensity_apply (R : ι → α → ℝ) (lam : ι → ℝ) (x : α) :
    expTiltDensity R lam x = Real.exp (∑ i, lam i * R i x) := by rw [expTiltDensity_def]

/-- Strict positivity of `expTiltDensity` everywhere. -/
theorem expTiltDensity_pos (R : ι → α → ℝ) (lam : ι → ℝ) (x : α) :
    0 < expTiltDensity R lam x := by rw [expTiltDensity_apply]; exact Real.exp_pos _

/-- Nonnegativity of `expTiltDensity` everywhere. -/
theorem expTiltDensity_nonneg (R : ι → α → ℝ) (lam : ι → ℝ) (x : α) :
    0 ≤ expTiltDensity R lam x := (expTiltDensity_pos R lam x).le

/-- At multiplier `lam = 0`, `expTiltDensity` equals `1` everywhere. -/
@[simp high, grind =]
theorem expTiltDensity_zero (R : ι → α → ℝ) (x : α) :
    expTiltDensity R 0 x = 1 := by rw [expTiltDensity_apply]; simp

/-- Multiplicativity of `expTiltDensity` under addition of multiplier vectors. -/
theorem expTiltDensity_add (R : ι → α → ℝ) (lam₁ lam₂ : ι → ℝ) (x : α) :
    expTiltDensity R (lam₁ + lam₂) x = expTiltDensity R lam₁ x * expTiltDensity R lam₂ x := by
  simp only [expTiltDensity_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, Real.exp_add]

/-- Negating the multiplier vector inverts `expTiltDensity`. -/
theorem expTiltDensity_neg (R : ι → α → ℝ) (lam : ι → ℝ) (x : α) :
    expTiltDensity R (-lam) x = (expTiltDensity R lam x)⁻¹ := by
  simp only [expTiltDensity_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Real.exp_neg]

/-- Natural logarithm of `expTiltDensity`. -/
theorem log_expTiltDensity (R : ι → α → ℝ) (lam : ι → ℝ) (x : α) :
    Real.log (expTiltDensity R lam x) = ∑ i, lam i * R i x := by
  rw [expTiltDensity_apply, Real.log_exp]

private lemma sq_sum_mul_expTiltDensity_eq {R : ι → α → ℝ} {lam v : ι → ℝ} (x : α) :
    (∑ i, v i * R i x) ^ 2 * expTiltDensity R lam x =
      ∑ k, ∑ l, (v k * v l) * (R k x * R l x * expTiltDensity R lam x) := by
  rw [sq, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma expTiltDensity_le_of_mem_ball {R : ι → α → ℝ} {lam₀ lam : ι → ℝ} {M' : ℝ}
    (hball : lam ∈ Metric.ball lam₀ 1) {x : α} (hx : ∀ i, |R i x| ≤ M') :
    expTiltDensity R lam x ≤ Real.exp ((Fintype.card ι : ℝ) * (‖lam₀‖ + 1) * M') := by
  rw [expTiltDensity_apply, Real.exp_le_exp]
  calc
    ∑ i, lam i * R i x ≤ ∑ i, |lam i * R i x| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ ≤ ∑ _i : ι, (‖lam₀‖ + 1) * M' := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul]
      have hd : ‖lam - lam₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hball
      have h1 : |lam i - lam₀ i| ≤ ‖lam - lam₀‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (lam - lam₀) i
      have h0 : |lam₀ i| ≤ ‖lam₀‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm lam₀ i
      have hlam : |lam i| ≤ ‖lam₀‖ + 1 := calc
        |lam i| = |(lam i - lam₀ i) + lam₀ i| := by ring_nf
        _ ≤ |lam i - lam₀ i| + |lam₀ i| := abs_add_le _ _
        _ ≤ 1 + ‖lam₀‖ := add_le_add (h1.trans hd.le) h0
        _ = ‖lam₀‖ + 1 := add_comm _ _
      exact mul_le_mul hlam (hx i) (abs_nonneg _) (by positivity)
    _ = (Fintype.card ι : ℝ) * (‖lam₀‖ + 1) * M' := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_sum_smul_proj_le {R : ι → α → ℝ} {lam₀ lam : ι → ℝ} {M' : ℝ}
    (hM' : 0 ≤ M') (hball : lam ∈ Metric.ball lam₀ 1) {x : α} (hx : ∀ i, |R i x| ≤ M')
    (l : ι) :
    ‖∑ k : ι, (R l x * R k x * expTiltDensity R lam x) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k‖ ≤
      (Fintype.card ι : ℝ) * (M' ^ 2 * Real.exp ((Fintype.card ι : ℝ) * (‖lam₀‖ + 1) * M')) := by
  let B₀ := Real.exp ((Fintype.card ι : ℝ) * (‖lam₀‖ + 1) * M')
  have hexp_le : expTiltDensity R lam x ≤ B₀ := expTiltDensity_le_of_mem_ball hball hx
  have hproj : ∀ k : ι, ‖ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k‖ ≤ 1 := fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa only [ContinuousLinearMap.proj_apply, Real.norm_eq_abs, one_mul] using
        norm_le_pi_norm v k
  calc
    ‖∑ k : ι, (R l x * R k x * expTiltDensity R lam x) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k‖
        ≤ ∑ k : ι, ‖(R l x * R k x * expTiltDensity R lam x) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, (M' ^ 2 * B₀) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hcoef : |R l x * R k x * expTiltDensity R lam x| ≤ M' ^ 2 * B₀ := by
        rw [abs_mul, abs_mul, abs_of_pos (expTiltDensity_pos R lam x)]
        exact (mul_le_mul (mul_le_mul (hx l) (hx k) (abs_nonneg _) hM') hexp_le
          (expTiltDensity_nonneg _ _ _) (mul_nonneg hM' hM')).trans_eq (by ring)
      exact (mul_le_mul hcoef (hproj k) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    _ = (Fintype.card ι : ℝ) * (M' ^ 2 * B₀) := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_mul_empirical_moment {J : Type*} [Fintype J]
    (R : ι → α → ℝ) (X : J → α) (p : J → ℝ) (v : ι → ℝ) :
    ∑ i, v i * (∑ j, R i (X j) * p j) = ∑ j, p j * (∑ i, v i * R i (X j)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end ExpTiltNoMeas

section ExpTilt

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- Dual pairing `v ⬝ᵥ momentVec R μ` expressed as `∫ x, ∑ i, v i * R i x ∂μ`. -/
theorem dotProduct_momentVec {R : ι → α → ℝ} {μ : Measure α}
    (hR : ∀ i, Integrable (R i) μ) (v : ι → ℝ) :
    dotProduct v (momentVec R μ) = ∫ x, (∑ i, v i * R i x) ∂μ := by
  rw [dotProduct, integral_finsetSum _ fun i _ ↦ (hR i).const_mul (v i)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [momentVec_apply, integral_const_mul]

/-- Measurability of `expTiltDensity R lam` when each `R i` is measurable. -/
@[fun_prop]
theorem measurable_expTiltDensity {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) (lam : ι → ℝ) :
    Measurable (expTiltDensity R lam) := by
  rw [expTiltDensity_def]
  exact (Finset.measurable_fun_sum _ fun i _ ↦ (hR i).const_mul (lam i)).exp

/-- `AEMeasurable` regularity of `expTiltDensity R lam` when each `R i` is `μ`-a.e. measurable. -/
theorem aemeasurable_expTiltDensity {μ : Measure α} {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) (lam : ι → ℝ) :
    AEMeasurable (expTiltDensity R lam) μ := by
  rw [expTiltDensity_def]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hR i).const_mul (lam i)).exp

/-- `AEStronglyMeasurable` regularity of `expTiltDensity R lam` under `μ`-a.e. measurability. -/
theorem aestronglyMeasurable_expTiltDensity {μ : Measure α} {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) (lam : ι → ℝ) :
    AEStronglyMeasurable (expTiltDensity R lam) μ :=
  (aemeasurable_expTiltDensity hR lam).aestronglyMeasurable

/-- Unnormalized exponentially tilted measure
`μ.withDensity (fun x ↦ ENNReal.ofReal (expTiltDensity R lam x))`. -/
noncomputable def expTiltMeasure (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) : Measure α :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (expTiltDensity R lam x))

/-- Definitional unfolding of `expTiltMeasure`. -/
theorem expTiltMeasure_def (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) :
    expTiltMeasure μ R lam =
      μ.withDensity (fun x ↦ ENNReal.ofReal (expTiltDensity R lam x)) := by rfl

@[simp, grind =]
theorem expTiltMeasure_zero (μ : Measure α) (R : ι → α → ℝ) :
    expTiltMeasure μ R 0 = μ := by
  rw [expTiltMeasure_def]
  have h1 : (fun x ↦ ENNReal.ofReal (expTiltDensity R 0 x)) = 1 := by ext x; simp
  rw [h1, withDensity_one]

@[simp, grind =]
theorem expTiltMeasure_zero_measure (R : ι → α → ℝ) (lam : ι → ℝ) :
    expTiltMeasure (0 : Measure α) R lam = 0 := by simp [expTiltMeasure_def]

/-- `expTiltMeasure` depends only on the `μ`-a.e. equivalence classes of `R i`. -/
theorem expTiltMeasure_congr_ae {μ : Measure α} {R₁ R₂ : ι → α → ℝ} (lam : ι → ℝ)
    (h : ∀ i, R₁ i =ᵐ[μ] R₂ i) :
    expTiltMeasure μ R₁ lam = expTiltMeasure μ R₂ lam := by
  rw [expTiltMeasure_def, expTiltMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [expTiltDensity_apply]
  exact congrArg (ENNReal.ofReal ∘ Real.exp) (Finset.sum_congr rfl fun i _ ↦ by rw [hx i])

/-- Composing two exponential tilts adds their multiplier vectors when `R` is `μ`-a.e.
measurable. -/
theorem expTiltMeasure_add {μ : Measure α} {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) (lam₁ lam₂ : ι → ℝ) :
    expTiltMeasure (expTiltMeasure μ R lam₁) R lam₂ = expTiltMeasure μ R (lam₁ + lam₂) := by
  rw [expTiltMeasure_def, expTiltMeasure_def, expTiltMeasure_def,
    ← withDensity_mul₀ (aemeasurable_expTiltDensity hR lam₁).ennreal_ofReal
      (aemeasurable_expTiltDensity hR lam₂).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (expTiltDensity_nonneg R lam₁ x), expTiltDensity_add]

/-- Every exponentially tilted measure is absolutely continuous with respect to `μ`. -/
theorem expTiltMeasure_absolutelyContinuous (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) :
    expTiltMeasure μ R lam ≪ μ := withDensity_absolutelyContinuous _ _

/-- Conversely, `μ ≪ expTiltMeasure μ R lam` whenever every `R i` is `μ`-a.e. measurable. -/
theorem absolutelyContinuous_expTiltMeasure {μ : Measure α} {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) (lam : ι → ℝ) :
    μ ≪ expTiltMeasure μ R lam := by
  rw [expTiltMeasure_def]
  refine withDensity_absolutelyContinuous' (aemeasurable_expTiltDensity hR lam).ennreal_ofReal ?_
  exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (expTiltDensity_pos R lam x)).ne'

/-- `expTiltMeasure μ R lam` inherits `SigmaFinite` from `μ`. -/
instance instSigmaFiniteExpTiltMeasure (μ : Measure α) [SigmaFinite μ]
    (R : ι → α → ℝ) (lam : ι → ℝ) : SigmaFinite (expTiltMeasure μ R lam) :=
  SigmaFinite.withDensity_ofReal _

/-- `expTiltMeasure μ R lam` is finite whenever `expTiltDensity R lam` is `μ`-integrable. -/
theorem isFiniteMeasure_expTiltMeasure {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hexp : Integrable (expTiltDensity R lam) μ) :
    IsFiniteMeasure (expTiltMeasure μ R lam) :=
  isFiniteMeasure_withDensity_ofReal hexp.hasFiniteIntegral

/-- Integrability against `expTiltMeasure μ R lam` matches integrability of the reweighted map
against `μ`. -/
theorem integrable_expTiltMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {R : ι → α → ℝ} (hR : ∀ i, AEMeasurable (R i) μ)
    (lam : ι → ℝ) (g : α → E) :
    Integrable g (expTiltMeasure μ R lam) ↔
      Integrable (fun x ↦ expTiltDensity R lam x • g x) μ := by
  rw [expTiltMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    (aemeasurable_expTiltDensity hR lam).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (expTiltDensity_nonneg R lam x)])

/-- Bochner integration against `expTiltMeasure μ R lam` multiplies the integrand by
`expTiltDensity R lam`. -/
theorem integral_expTiltMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {R : ι → α → ℝ} (hR : ∀ i, AEMeasurable (R i) μ)
    (lam : ι → ℝ) (g : α → E) :
    ∫ x, g x ∂(expTiltMeasure μ R lam) = ∫ x, expTiltDensity R lam x • g x ∂μ := by
  let w : α → ℝ≥0 := fun x ↦ (expTiltDensity R lam x).toNNReal
  have hw_meas : AEMeasurable w μ := (aemeasurable_expTiltDensity hR lam).real_toNNReal
  have hw_eq : (fun x ↦ ENNReal.ofReal (expTiltDensity R lam x)) = fun x ↦ (w x : ℝ≥0∞) := rfl
  rw [expTiltMeasure_def, hw_eq, integral_withDensity_eq_integral_smul₀ hw_meas g]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [NNReal.smul_def, w]
  rw [Real.coe_toNNReal _ (expTiltDensity_nonneg R lam x)]

/-- Coordinate moment evaluation under `expTiltMeasure μ R lam`. -/
theorem momentVec_expTiltMeasure {μ : Measure α} {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) (lam : ι → ℝ) (i : ι) :
    momentVec R (expTiltMeasure μ R lam) i = ∫ x, R i x * expTiltDensity R lam x ∂μ := by
  rw [momentVec_apply, integral_expTiltMeasure hR lam (R i)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm]

/-- Total `ℝ≥0∞`-mass of `expTiltMeasure μ R lam` when `expTiltDensity R lam` is `μ`-integrable. -/
theorem expTiltMeasure_univ {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hexp : Integrable (expTiltDensity R lam) μ) :
    expTiltMeasure μ R lam Set.univ = ENNReal.ofReal (∫ x, expTiltDensity R lam x ∂μ) := by
  rw [expTiltMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hexp (ae_of_all _ fun _ ↦ expTiltDensity_nonneg ..)]

/-- Total real mass of `expTiltMeasure μ R lam` when `expTiltDensity R lam` is `μ`-integrable. -/
theorem expTiltMeasure_real_univ {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hexp : Integrable (expTiltDensity R lam) μ) :
    (expTiltMeasure μ R lam).real Set.univ = ∫ x, expTiltDensity R lam x ∂μ := by
  rw [Measure.real, expTiltMeasure_univ hexp,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ expTiltDensity_nonneg R lam x)]

/-- `expTiltMeasure μ R lam` is a probability measure iff `∫ x, expTiltDensity R lam x ∂μ = 1`. -/
theorem isProbabilityMeasure_expTiltMeasure_iff {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hexp : Integrable (expTiltDensity R lam) μ) :
    IsProbabilityMeasure (expTiltMeasure μ R lam) ↔ ∫ x, expTiltDensity R lam x ∂μ = 1 := by
  rw [isProbabilityMeasure_iff, expTiltMeasure_univ hexp]; exact ENNReal.ofReal_eq_one

/-- If one observable `R i₀` is identically `1` and `expTiltMeasure μ R lam` matches moment `1`
at `i₀`, then `expTiltMeasure μ R lam` is a probability measure. -/
theorem isProbabilityMeasure_expTiltMeasure_of_const_one {μ : Measure α} {R : ι → α → ℝ}
    {lam : ι → ℝ} (hexp : Integrable (expTiltDensity R lam) μ) (i₀ : ι)
    (hR₀ : R i₀ = fun _ ↦ 1) (hm₀ : momentVec R (expTiltMeasure μ R lam) i₀ = 1) :
    IsProbabilityMeasure (expTiltMeasure μ R lam) := by
  have hfin : IsFiniteMeasure (expTiltMeasure μ R lam) := isFiniteMeasure_expTiltMeasure hexp
  have huniv : (expTiltMeasure μ R lam).real Set.univ = 1 := by
    have hconst : ∫ _ : α, (1 : ℝ) ∂(expTiltMeasure μ R lam) =
        (expTiltMeasure μ R lam).real Set.univ := by simp [integral_const]
    rw [← hconst]; simpa [momentVec_apply, hR₀] using hm₀
  rw [isProbabilityMeasure_iff, ← ofReal_measureReal, huniv, ENNReal.ofReal_one]

end ExpTilt

/-! ### 2. Log-likelihood ratios, Csiszár's Pythagorean identity, and unique KL projection -/

section PythagoreanAndMinimization

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- Log-likelihood ratio of `expTiltMeasure μ R lam` against `μ` agrees `μ`-a.e. with
`x ↦ ∑ i, lam i * R i x`. -/
theorem llr_expTiltMeasure_left_ae {μ : Measure α} [SigmaFinite μ] {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) (lam : ι → ℝ) :
    llr (expTiltMeasure μ R lam) μ =ᵐ[μ] fun x ↦ ∑ i, lam i * R i x := by
  rw [expTiltMeasure_def]
  have hmeas : AEMeasurable (fun x ↦ ∑ i, lam i * R i x) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hR i).const_mul (lam i)
  simpa only [expTiltDensity_apply] using TauCeti.llr_withDensity_exp hmeas

/-- Log-likelihood ratio of any `φ ≪ μ` against `expTiltMeasure μ R lam` splits `φ`-a.e. as
`llr φ μ x - ∑ i, lam i * R i x`. -/
theorem llr_expTiltMeasure_right_ae {μ φ : Measure α} [SigmaFinite μ] [SigmaFinite φ]
    {R : ι → α → ℝ} (hφμ : φ ≪ μ) (hR : ∀ i, AEMeasurable (R i) μ) (lam : ι → ℝ) :
    llr φ (expTiltMeasure μ R lam) =ᵐ[φ] fun x ↦ llr φ μ x - ∑ i, lam i * R i x := by
  have hφ_tilt : φ ≪ expTiltMeasure μ R lam :=
    hφμ.trans (absolutelyContinuous_expTiltMeasure hR lam)
  filter_upwards [TauCeti.llr_add_llr hφ_tilt hφμ,
    hφμ.ae_le (llr_expTiltMeasure_left_ae hR lam)] with x hchain hleft
  have hsum : llr φ (expTiltMeasure μ R lam) x + llr (expTiltMeasure μ R lam) μ x = llr φ μ x :=
    hchain
  linarith

/-- Under `expTiltMeasure μ R lam`, `llr (expTiltMeasure μ R lam) μ` is integrable whenever each
`R i` is integrable under `expTiltMeasure μ R lam`. -/
theorem integrable_llr_expTiltMeasure {μ : Measure α} [SigmaFinite μ] {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) {lam : ι → ℝ}
    (hR_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam)) :
    Integrable (llr (expTiltMeasure μ R lam) μ) (expTiltMeasure μ R lam) := by
  refine (integrable_congr ((expTiltMeasure_absolutelyContinuous μ R lam).ae_le
    (llr_expTiltMeasure_left_ae hR lam))).mpr ?_
  exact integrable_finsetSum _ fun i _ ↦ (hR_int i).const_mul (lam i)

/-- Relative entropy `klDiv (expTiltMeasure μ R lam) μ` is finite whenever each `R i` is `μ`-a.e.
measurable and integrable under `expTiltMeasure μ R lam`. -/
theorem klDiv_expTiltMeasure_ne_top {μ : Measure α} [SigmaFinite μ] {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) {lam : ι → ℝ}
    (hR_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam)) :
    klDiv (expTiltMeasure μ R lam) μ ≠ ∞ :=
  klDiv_ne_top (expTiltMeasure_absolutelyContinuous μ R lam)
    (integrable_llr_expTiltMeasure hR hR_int)

/-- Closed-form real value of `klDiv (expTiltMeasure μ R lam) μ` for finite `μ`. -/
theorem toReal_klDiv_expTiltMeasure {μ : Measure α} [IsFiniteMeasure μ] {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) {lam : ι → ℝ}
    (hexp : Integrable (expTiltDensity R lam) μ)
    (hR_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam)) :
    (klDiv (expTiltMeasure μ R lam) μ).toReal =
      dotProduct lam (momentVec R (expTiltMeasure μ R lam)) +
        μ.real Set.univ - (expTiltMeasure μ R lam).real Set.univ := by
  have hfin : IsFiniteMeasure (expTiltMeasure μ R lam) := isFiniteMeasure_expTiltMeasure hexp
  have hac : expTiltMeasure μ R lam ≪ μ := expTiltMeasure_absolutelyContinuous μ R lam
  rw [toReal_klDiv hac (integrable_llr_expTiltMeasure hR hR_int),
    integral_congr_ae (hac.ae_le (llr_expTiltMeasure_left_ae hR lam)),
    ← dotProduct_momentVec hR_int lam]

/-- Equal-mass specialization of `toReal_klDiv_expTiltMeasure`. -/
theorem toReal_klDiv_expTiltMeasure_of_measure_eq {μ : Measure α} [IsFiniteMeasure μ]
    {R : ι → α → ℝ} (hR : ∀ i, AEMeasurable (R i) μ) {lam : ι → ℝ}
    (hexp : Integrable (expTiltDensity R lam) μ)
    (hR_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam))
    (huniv : expTiltMeasure μ R lam Set.univ = μ Set.univ) :
    (klDiv (expTiltMeasure μ R lam) μ).toReal =
      dotProduct lam (momentVec R (expTiltMeasure μ R lam)) := by
  rw [toReal_klDiv_expTiltMeasure hR hexp hR_int, Measure.real, Measure.real, huniv]; ring

/-- **Csiszár's Pythagorean identity for exponential tilting**: for finite measures `μ` and `φ`
such that `μ* := expTiltMeasure μ R lam` is finite, each `R i` is `μ`-a.e. measurable and
integrable under both `φ` and `μ*`, and `momentVec R φ = momentVec R μ*`, we have
`klDiv φ μ = klDiv φ μ* + klDiv μ* μ` in `ℝ≥0∞`. -/
theorem klDiv_eq_klDiv_expTiltMeasure_add {μ φ : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure φ] {R : ι → α → ℝ} {lam : ι → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ)
    (hexp : Integrable (expTiltDensity R lam) μ)
    (hφ_int : ∀ i, Integrable (R i) φ)
    (hμ_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam))
    (hmom : momentVec R φ = momentVec R (expTiltMeasure μ R lam)) :
    klDiv φ μ = klDiv φ (expTiltMeasure μ R lam) + klDiv (expTiltMeasure μ R lam) μ := by
  have hfin_tilt : IsFiniteMeasure (expTiltMeasure μ R lam) :=
    isFiniteMeasure_expTiltMeasure hexp
  by_cases hφμ : φ ≪ μ
  · have hφ_tilt : φ ≪ expTiltMeasure μ R lam :=
      hφμ.trans (absolutelyContinuous_expTiltMeasure hR lam)
    have h_tilt_μ : expTiltMeasure μ R lam ≪ μ := expTiltMeasure_absolutelyContinuous μ R lam
    have hllr_φ : llr (expTiltMeasure μ R lam) μ =ᵐ[φ] fun x ↦ ∑ i, lam i * R i x :=
      hφμ.ae_le (llr_expTiltMeasure_left_ae hR lam)
    have hllr_tilt : llr (expTiltMeasure μ R lam) μ =ᵐ[expTiltMeasure μ R lam]
        fun x ↦ ∑ i, lam i * R i x := h_tilt_μ.ae_le (llr_expTiltMeasure_left_ae hR lam)
    have hint_φ : Integrable (llr (expTiltMeasure μ R lam) μ) φ :=
      (integrable_congr hllr_φ).mpr (integrable_finsetSum _ fun i _ ↦ (hφ_int i).const_mul _)
    refine TauCeti.klDiv_eq_klDiv_add_klDiv hφ_tilt h_tilt_μ hint_φ
      (integrable_llr_expTiltMeasure hR hμ_int) ?_
    rw [integral_congr_ae hllr_φ, integral_congr_ae hllr_tilt,
      ← dotProduct_momentVec hφ_int lam, ← dotProduct_momentVec hμ_int lam, hmom]
  · have hφ_not_tilt : ¬ φ ≪ expTiltMeasure μ R lam :=
      fun h ↦ hφμ (h.trans (expTiltMeasure_absolutelyContinuous μ R lam))
    rw [klDiv_of_not_ac hφμ, klDiv_of_not_ac hφ_not_tilt, _root_.top_add]

/-- Real-valued Csiszár Pythagorean identity when `klDiv φ μ ≠ ∞`. -/
theorem toReal_klDiv_eq_toReal_klDiv_expTiltMeasure_add {μ φ : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure φ] {R : ι → α → ℝ} {lam : ι → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ)
    (hexp : Integrable (expTiltDensity R lam) μ)
    (hφ_int : ∀ i, Integrable (R i) φ)
    (hμ_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam))
    (hmom : momentVec R φ = momentVec R (expTiltMeasure μ R lam))
    (hfin : klDiv φ μ ≠ ∞) :
    (klDiv φ μ).toReal =
      (klDiv φ (expTiltMeasure μ R lam)).toReal + (klDiv (expTiltMeasure μ R lam) μ).toReal := by
  have hpyth := klDiv_eq_klDiv_expTiltMeasure_add hR hexp hφ_int hμ_int hmom
  have h1 : klDiv φ (expTiltMeasure μ R lam) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hpyth ▸ le_self_add)
  have h2 : klDiv (expTiltMeasure μ R lam) μ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (hpyth ▸ le_add_self)
  rw [hpyth, ENNReal.toReal_add h1 h2]

/-- **Global minimum-relative-entropy optimality of exponential tilting**: among finite measures
`φ` with integrable observables matching the moments of `μ* := expTiltMeasure μ R lam`,
`μ*` minimizes `klDiv · μ`. -/
theorem klDiv_expTiltMeasure_le_klDiv {μ φ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure φ]
    {R : ι → α → ℝ} {lam m : ι → ℝ} (hR : ∀ i, AEMeasurable (R i) μ)
    (hexp : Integrable (expTiltDensity R lam) μ) (hφ_int : ∀ i, Integrable (R i) φ)
    (hμ_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam))
    (hφ_mom : momentVec R φ = m) (hμ_mom : momentVec R (expTiltMeasure μ R lam) = m) :
    klDiv (expTiltMeasure μ R lam) μ ≤ klDiv φ μ := by
  rw [klDiv_eq_klDiv_expTiltMeasure_add hR hexp hφ_int hμ_int (hφ_mom.trans hμ_mom.symm)]
  exact le_add_self

/-- **Unique global minimizer characterization**: among finite measures `φ` with integrable
observables matching the moments of `μ* := expTiltMeasure μ R lam`,
`klDiv φ μ = klDiv μ* μ ↔ φ = μ*`. -/
theorem klDiv_eq_klDiv_expTiltMeasure_iff {μ φ : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure φ] {R : ι → α → ℝ} {lam m : ι → ℝ} (hR : ∀ i, AEMeasurable (R i) μ)
    (hexp : Integrable (expTiltDensity R lam) μ) (hφ_int : ∀ i, Integrable (R i) φ)
    (hμ_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam))
    (hφ_mom : momentVec R φ = m) (hμ_mom : momentVec R (expTiltMeasure μ R lam) = m) :
    klDiv φ μ = klDiv (expTiltMeasure μ R lam) μ ↔ φ = expTiltMeasure μ R lam := by
  have hfin_tilt : IsFiniteMeasure (expTiltMeasure μ R lam) := isFiniteMeasure_expTiltMeasure hexp
  have hne : klDiv (expTiltMeasure μ R lam) μ ≠ ∞ := klDiv_expTiltMeasure_ne_top hR hμ_int
  refine ⟨fun heq ↦ ?_, fun h_eq ↦ by rw [h_eq]⟩
  rw [klDiv_eq_klDiv_expTiltMeasure_add hR hexp hφ_int hμ_int (hφ_mom.trans hμ_mom.symm)] at heq
  nth_rw 2 [← zero_add (klDiv (expTiltMeasure μ R lam) μ)] at heq
  exact klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj hne).mp heq)

/-- Probability-measure specialization via a unit-mass coordinate: if `R i₀ = const 1` and
`m i₀ = 1`, then `expTiltMeasure μ R lam` is a probability measure uniquely minimizing `klDiv · μ`
over probability measures `φ` with integrable moments matching `m`. -/
theorem isProbabilityMeasure_expTiltMeasure_and_klDiv_eq_iff_of_const_one
    {μ φ : Measure α} [IsFiniteMeasure μ] [IsProbabilityMeasure φ]
    {R : ι → α → ℝ} {lam m : ι → ℝ} (i₀ : ι) (hR₀ : R i₀ = fun _ ↦ 1) (hm₀ : m i₀ = 1)
    (hR : ∀ i, AEMeasurable (R i) μ) (hexp : Integrable (expTiltDensity R lam) μ)
    (hφ_int : ∀ i, Integrable (R i) φ) (hμ_int : ∀ i, Integrable (R i) (expTiltMeasure μ R lam))
    (hφ_mom : momentVec R φ = m) (hμ_mom : momentVec R (expTiltMeasure μ R lam) = m) :
    IsProbabilityMeasure (expTiltMeasure μ R lam) ∧
      klDiv (expTiltMeasure μ R lam) μ ≤ klDiv φ μ ∧
      (klDiv φ μ = klDiv (expTiltMeasure μ R lam) μ ↔ φ = expTiltMeasure μ R lam) :=
  ⟨isProbabilityMeasure_expTiltMeasure_of_const_one hexp i₀ hR₀ (hμ_mom ▸ hm₀),
    klDiv_expTiltMeasure_le_klDiv hR hexp hφ_int hμ_int hφ_mom hμ_mom,
    klDiv_eq_klDiv_expTiltMeasure_iff hR hexp hφ_int hμ_int hφ_mom hμ_mom⟩

/-- Zero-multiplier moment identity: `momentVec R (expTiltMeasure μ R 0) = momentVec R μ`. -/
theorem momentVec_expTiltMeasure_zero (μ : Measure α) (R : ι → α → ℝ) :
    momentVec R (expTiltMeasure μ R 0) = momentVec R μ := by rw [expTiltMeasure_zero]

/-- At `lam = 0`, `klDiv (expTiltMeasure μ R 0) μ = 0`. -/
theorem klDiv_expTiltMeasure_zero (μ : Measure α) [SigmaFinite μ] (R : ι → α → ℝ) :
    klDiv (expTiltMeasure μ R 0) μ = 0 := by rw [expTiltMeasure_zero, klDiv_self]

end PythagoreanAndMinimization

/-! ### 3. Dual residual, Jacobian definiteness, differentiability, and Newton step -/

section DualResidualAndNewton

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- Dual moment-matching residual `l ↦ m l - momentVec R (expTiltMeasure μ R lam) l`. -/
noncomputable def momentResidual (μ : Measure α) (R : ι → α → ℝ) (m lam : ι → ℝ) : ι → ℝ :=
  fun l ↦ m l - momentVec R (expTiltMeasure μ R lam) l

/-- Definitional unfolding of `momentResidual`. -/
theorem momentResidual_def (μ : Measure α) (R : ι → α → ℝ) (m lam : ι → ℝ) :
    momentResidual μ R m lam = fun l ↦ m l - momentVec R (expTiltMeasure μ R lam) l := by rfl

/-- Coordinate evaluation of `momentResidual`. -/
@[simp, grind =]
theorem momentResidual_apply (μ : Measure α) (R : ι → α → ℝ) (m lam : ι → ℝ) (l : ι) :
    momentResidual μ R m lam l = m l - momentVec R (expTiltMeasure μ R lam) l := by
  rw [momentResidual_def]

/-- Vanishing of `momentResidual` characterizes exact moment matching. -/
theorem momentResidual_eq_zero_iff (μ : Measure α) (R : ι → α → ℝ) (m lam : ι → ℝ) :
    momentResidual μ R m lam = 0 ↔ momentVec R (expTiltMeasure μ R lam) = m := by
  simp only [funext_iff, Pi.zero_apply, momentResidual_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

/-- At `m = momentVec R μ`, the zero multiplier `lam = 0` gives zero residual. -/
@[simp, grind =]
theorem momentResidual_zero (μ : Measure α) (R : ι → α → ℝ) :
    momentResidual μ R (momentVec R μ) 0 = 0 := by ext l; simp [momentResidual_apply]

/-- Integral representation of `momentResidual` under `μ`-a.e. measurability of `R`. -/
theorem momentResidual_eq_sub_integral {μ : Measure α} {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ) (m lam : ι → ℝ) (l : ι) :
    momentResidual μ R m lam l = m l - ∫ x, R l x * expTiltDensity R lam x ∂μ := by
  rw [momentResidual_apply, momentVec_expTiltMeasure hR lam l]

/-- Jacobian matrix `(k, l) ↦ - ∫ x, R k x * R l x * expTiltDensity R lam x ∂μ` of the dual
residual map `lam ↦ momentResidual μ R m lam`. -/
noncomputable def momentResidualJacobian (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun k l ↦ -∫ x, R k x * R l x * expTiltDensity R lam x ∂μ

/-- Definitional unfolding of `momentResidualJacobian`. -/
theorem momentResidualJacobian_def (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) :
    momentResidualJacobian μ R lam =
      Matrix.of fun k l ↦ -∫ x, R k x * R l x * expTiltDensity R lam x ∂μ := by rfl

/-- Entrywise evaluation of `momentResidualJacobian`. -/
@[simp, grind =]
theorem momentResidualJacobian_apply (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) (k l : ι) :
    momentResidualJacobian μ R lam k l = -∫ x, R k x * R l x * expTiltDensity R lam x ∂μ := by
  rw [momentResidualJacobian_def, Matrix.of_apply]

/-- `momentResidualJacobian μ R lam` is symmetric unconditionally. -/
theorem isSymm_momentResidualJacobian (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) :
    (momentResidualJacobian μ R lam).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, momentResidualJacobian_apply]
  exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x ↦ by ring))

/-- `momentResidualJacobian μ R lam` is Hermitian over `ℝ`. -/
theorem isHermitian_momentResidualJacobian (μ : Measure α) (R : ι → α → ℝ) (lam : ι → ℝ) :
    (momentResidualJacobian μ R lam).IsHermitian :=
  isSymm_momentResidualJacobian μ R lam

/-- Quadratic form identity for `momentResidualJacobian`:
`v ⬝ᵥ (J *ᵥ v) = - ∫ x, (∑ i, v i * R i x) ^ 2 * expTiltDensity R lam x ∂μ`. -/
theorem dotProduct_momentResidualJacobian_mulVec {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hint : ∀ k l, Integrable (fun x ↦ R k x * R l x * expTiltDensity R lam x) μ)
    (v : ι → ℝ) :
    dotProduct v ((momentResidualJacobian μ R lam).mulVec v) =
      -∫ x, (∑ i, v i * R i x) ^ 2 * expTiltDensity R lam x ∂μ := by
  have hterm : ∀ k l : ι,
      Integrable (fun x ↦ (v k * v l) * (R k x * R l x * expTiltDensity R lam x)) μ :=
    fun k l ↦ (hint k l).const_mul _
  have hrow : ∀ k : ι,
      Integrable (fun x ↦ ∑ l, (v k * v l) * (R k x * R l x * expTiltDensity R lam x)) μ :=
    fun k ↦ integrable_finsetSum _ fun l _ ↦ hterm k l
  simp_rw [sq_sum_mul_expTiltDensity_eq]
  rw [integral_finsetSum _ fun k _ ↦ hrow k]
  simp_rw [dotProduct, Matrix.mulVec, dotProduct, momentResidualJacobian_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hterm k l, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc
    v k * ((-∫ x, R k x * R l x * expTiltDensity R lam x ∂μ) * v l)
        = -((v k * v l) * ∫ x, R k x * R l x * expTiltDensity R lam x ∂μ) := by ring
    _ = -∫ x, (v k * v l) * (R k x * R l x * expTiltDensity R lam x) ∂μ := by
          rw [← integral_const_mul]

/-- Negative semidefiniteness of `momentResidualJacobian μ R lam`. -/
theorem dotProduct_momentResidualJacobian_mulVec_nonpos {μ : Measure α} {R : ι → α → ℝ}
    {lam : ι → ℝ} (hint : ∀ k l, Integrable (fun x ↦ R k x * R l x * expTiltDensity R lam x) μ)
    (v : ι → ℝ) : dotProduct v ((momentResidualJacobian μ R lam).mulVec v) ≤ 0 := by
  rw [dotProduct_momentResidualJacobian_mulVec hint v, neg_nonpos]
  exact integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (expTiltDensity_nonneg R lam x)

/-- `-momentResidualJacobian μ R lam` is positive semidefinite. -/
theorem posSemidef_neg_momentResidualJacobian {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hint : ∀ k l, Integrable (fun x ↦ R k x * R l x * expTiltDensity R lam x) μ) :
    (-momentResidualJacobian μ R lam).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg]
    exact congrArg Neg.neg (isSymm_momentResidualJacobian μ R lam)
  · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    exact neg_nonneg.mpr (dotProduct_momentResidualJacobian_mulVec_nonpos hint v)

/-- Strict negative definiteness of `momentResidualJacobian μ R lam` whenever `{R i}` are `μ`-a.e.
linearly independent. -/
theorem dotProduct_momentResidualJacobian_mulVec_neg {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hint : ∀ k l, Integrable (fun x ↦ R k x * R l x * expTiltDensity R lam x) μ)
    (hli : ∀ v : ι → ℝ, (∀ᵐ x ∂μ, ∑ i, v i * R i x = 0) → v = 0)
    ⦃v : ι → ℝ⦄ (hv : v ≠ 0) :
    dotProduct v ((momentResidualJacobian μ R lam).mulVec v) < 0 := by
  rw [dotProduct_momentResidualJacobian_mulVec hint v, neg_lt_zero]
  have hg_int : Integrable (fun x ↦ (∑ i, v i * R i x) ^ 2 * expTiltDensity R lam x) μ := by
    simp_rw [sq_sum_mul_expTiltDensity_eq]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hint k l).const_mul _
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _)
    (expTiltDensity_nonneg R lam x)) ?_
  intro hzero
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (expTiltDensity_nonneg R lam x)) hg_int).mp
    hzero.symm
  have hlin : ∀ᵐ x ∂μ, ∑ i, v i * R i x = 0 := by
    filter_upwards [hae] with x hx
    rcases mul_eq_zero.mp hx with hxsq | hexp
    · exact sq_eq_zero_iff.mp hxsq
    · exact False.elim ((expTiltDensity_pos R lam x).ne' hexp)
  exact hv (hli v hlin)

/-- `-momentResidualJacobian μ R lam` is positive definite under `μ`-a.e. linear
independence of `{R i}`. -/
theorem posDef_neg_momentResidualJacobian {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hint : ∀ k l, Integrable (fun x ↦ R k x * R l x * expTiltDensity R lam x) μ)
    (hli : ∀ v : ι → ℝ, (∀ᵐ x ∂μ, ∑ i, v i * R i x = 0) → v = 0) :
    (-momentResidualJacobian μ R lam).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_neg]
    exact congrArg Neg.neg (isSymm_momentResidualJacobian μ R lam)
  · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
    exact neg_pos.mpr (dotProduct_momentResidualJacobian_mulVec_neg hint hli hv)

section MatrixInvertibility

variable [DecidableEq ι]

/-- Invertibility of `(momentResidualJacobian μ R lam).det` under `μ`-a.e. linear
independence of `{R i}`. -/
theorem isUnit_det_momentResidualJacobian {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hint : ∀ k l, Integrable (fun x ↦ R k x * R l x * expTiltDensity R lam x) μ)
    (hli : ∀ v : ι → ℝ, (∀ᵐ x ∂μ, ∑ i, v i * R i x = 0) → v = 0) :
    IsUnit (momentResidualJacobian μ R lam).det := by
  have hpos : 0 < (-momentResidualJacobian μ R lam).det :=
    (posDef_neg_momentResidualJacobian hint hli).det_pos
  rw [Matrix.det_neg] at hpos
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos

/-- Invertibility of `momentResidualJacobian μ R lam` in `Matrix ι ι ℝ`. -/
theorem isUnit_momentResidualJacobian {μ : Measure α} {R : ι → α → ℝ} {lam : ι → ℝ}
    (hint : ∀ k l, Integrable (fun x ↦ R k x * R l x * expTiltDensity R lam x) μ)
    (hli : ∀ v : ι → ℝ, (∀ᵐ x ∂μ, ∑ i, v i * R i x = 0) → v = 0) :
    IsUnit (momentResidualJacobian μ R lam) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_momentResidualJacobian hint hli)

/-- One Newton–Raphson step
`lam - (momentResidualJacobian μ R lam)⁻¹ *ᵥ momentResidual μ R m lam`. -/
noncomputable def momentNewtonStep (μ : Measure α) (R : ι → α → ℝ) (m lam : ι → ℝ) : ι → ℝ :=
  lam - (momentResidualJacobian μ R lam)⁻¹.mulVec (momentResidual μ R m lam)

/-- Definitional unfolding of `momentNewtonStep`. -/
theorem momentNewtonStep_def (μ : Measure α) (R : ι → α → ℝ) (m lam : ι → ℝ) :
    momentNewtonStep μ R m lam =
      lam - (momentResidualJacobian μ R lam)⁻¹.mulVec (momentResidual μ R m lam) := by rfl

/-- Coordinate evaluation of `momentNewtonStep`. -/
@[simp, grind =]
theorem momentNewtonStep_apply (μ : Measure α) (R : ι → α → ℝ) (m lam : ι → ℝ) (i : ι) :
    momentNewtonStep μ R m lam i =
      lam i - ((momentResidualJacobian μ R lam)⁻¹.mulVec (momentResidual μ R m lam)) i := by
  rw [momentNewtonStep_def, Pi.sub_apply]

/-- Any solution of `momentResidual μ R m lam = 0` is a fixed point of `momentNewtonStep`. -/
theorem momentNewtonStep_eq_self_of_momentResidual_eq_zero {μ : Measure α} {R : ι → α → ℝ}
    {m lam : ι → ℝ} (hres : momentResidual μ R m lam = 0) :
    momentNewtonStep μ R m lam = lam := by
  rw [momentNewtonStep_def, hres, Matrix.mulVec_zero, sub_zero]

/-- Fixed-point property at `m = momentVec R μ`: `momentNewtonStep μ R (momentVec R μ) 0 = 0`. -/
@[simp, grind =]
theorem momentNewtonStep_zero (μ : Measure α) (R : ι → α → ℝ) :
    momentNewtonStep μ R (momentVec R μ) 0 = 0 :=
  momentNewtonStep_eq_self_of_momentResidual_eq_zero (momentResidual_zero μ R)

end MatrixInvertibility

/-- **Fréchet differentiability of the dual residual**: for any finite measure `μ` and `μ`-a.e.
bounded measurable observables `R`, `lam ↦ momentResidual μ R m lam` is Fréchet differentiable
everywhere on `ι → ℝ` with derivative
`LinearMap.toContinuousLinearMap (Matrix.mulVecLin (momentResidualJacobian μ R lam₀))`. -/
theorem hasFDerivAt_momentResidual {μ : Measure α} [IsFiniteMeasure μ]
    (R : ι → α → ℝ) (m : ι → ℝ) {M : ℝ} (hR : ∀ i, AEMeasurable (R i) μ)
    (hbd : ∀ i, ∀ᵐ x ∂μ, |R i x| ≤ M) (lam₀ : ι → ℝ) :
    HasFDerivAt (momentResidual μ R m)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (momentResidualJacobian μ R lam₀))) lam₀ := by
  classical
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hbd' : ∀ᵐ x ∂μ, ∀ i, |R i x| ≤ M' :=
    ae_all_iff.mpr fun i ↦ (hbd i).mono fun _ hx ↦ hx.trans (le_max_left M 0)
  let B₀ : ℝ := Real.exp ((Fintype.card ι : ℝ) * (‖lam₀‖ + 1) * M')
  let C : ℝ := (Fintype.card ι : ℝ) * (M' ^ 2 * B₀)
  let proj : ι → (ι → ℝ) →L[ℝ] ℝ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) k
  let F : ι → (ι → ℝ) → α → ℝ := fun l lam x ↦ R l x * expTiltDensity R lam x
  let F' : ι → (ι → ℝ) → α → (ι → ℝ) →L[ℝ] ℝ := fun l lam x ↦
    ∑ k, (R l x * R k x * expTiltDensity R lam x) • proj k
  have hF'_meas : ∀ l : ι, AEStronglyMeasurable (F' l lam₀) μ := fun l ↦ by
    simpa only [F', Finset.sum_apply, Pi.mul_apply] using
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (((hR l).mul (hR k)).mul
          (aemeasurable_expTiltDensity hR lam₀)).aestronglyMeasurable.smul_const (proj k)
  have hF_coord : ∀ l : ι,
      HasFDerivAt (fun lam ↦ ∫ x, F l lam x ∂μ) (∫ x, F' l lam₀ x ∂μ) lam₀ := by
    intro l
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds lam₀ one_pos)
      (Eventually.of_forall fun lam ↦ (hR l).aestronglyMeasurable.mul
        (aestronglyMeasurable_expTiltDensity hR lam))
      ?_ (hF'_meas l) ?_ (integrable_const C) ?_
    · refine (integrable_const (M' * B₀)).mono'
        ((hR l).aestronglyMeasurable.mul (aestronglyMeasurable_expTiltDensity hR lam₀)) ?_
      filter_upwards [hbd'] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (expTiltDensity_pos R lam₀ x)]
      exact mul_le_mul (hx l) (expTiltDensity_le_of_mem_ball (Metric.mem_ball_self one_pos) hx)
        (expTiltDensity_nonneg _ _ _) hM'
    · filter_upwards [hbd'] with x hx lam hlam
      exact norm_sum_smul_proj_le hM' hlam hx l
    · refine ae_of_all _ fun x lam _ ↦ ?_
      have hsum_d : HasFDerivAt (fun lam' ↦ ∑ k, lam' k * R k x) (∑ k, R k x • proj k) lam := by
        simpa only [smul_eq_mul] using
          HasFDerivAt.fun_sum fun k _ ↦ (hasFDerivAt_apply k lam).mul_const (R k x)
      have hexp_d : HasFDerivAt (fun lam' ↦ expTiltDensity R lam' x)
          (expTiltDensity R lam x • ∑ k, R k x • proj k) lam := by
        simpa only [expTiltDensity_def] using hsum_d.exp
      convert hexp_d.const_mul (R l x) using 1
      ext v
      simp only [F', FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, proj, ContinuousLinearMap.proj_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hF'_int : ∀ l : ι, Integrable (F' l lam₀) μ := fun l ↦
    (integrable_const C).mono' (hF'_meas l)
      (hbd'.mono fun _ hx ↦ norm_sum_smul_proj_le hM' (Metric.mem_ball_self one_pos) hx l)
  refine hasFDerivAt_pi'.mpr fun l ↦ ?_
  have heq_fun : (fun lam ↦ momentResidual μ R m lam l) = fun lam ↦ m l - ∫ x, F l lam x ∂μ := by
    ext lam; exact momentResidual_eq_sub_integral hR m lam l
  rw [heq_fun]
  have hsub := ((hF_coord l).neg).const_add (m l)
  simp only [sub_eq_add_neg]
  convert hsub using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, neg_apply, ContinuousLinearMap.integral_apply (hF'_int l), F', proj,
    ContinuousLinearMap.proj_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, momentResidualJacobian_apply]
  have hterm_int : ∀ k : ι,
      Integrable (fun x ↦ (R l x * R k x * expTiltDensity R lam₀ x) * v k) μ := by
    intro k
    refine (integrable_const (M' ^ 2 * B₀ * |v k|)).mono'
      ((((hR l).mul (hR k)).mul
        (aemeasurable_expTiltDensity hR lam₀)).mul_const (v k)).aestronglyMeasurable ?_
    filter_upwards [hbd'] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (expTiltDensity_pos R lam₀ x)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (mul_le_mul (hx l) (hx k) (abs_nonneg _) hM')
        (expTiltDensity_le_of_mem_ball (Metric.mem_ball_self one_pos) hx)
        (expTiltDensity_nonneg _ _ _) (mul_nonneg hM' hM')).trans_eq (by ring)) (abs_nonneg _)
  rw [integral_finsetSum _ fun k _ ↦ hterm_int k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const]; ring

/-- Directional derivative `HasDerivAt` of `t ↦ momentResidual μ R m (lam₀ + t • v)` along `v`. -/
theorem hasDerivAt_momentResidual_line {μ : Measure α} [IsFiniteMeasure μ]
    (R : ι → α → ℝ) (m : ι → ℝ) {M : ℝ} (hR : ∀ i, AEMeasurable (R i) μ)
    (hbd : ∀ i, ∀ᵐ x ∂μ, |R i x| ≤ M) (lam₀ v : ι → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ momentResidual μ R m (lam₀ + t • v))
      ((momentResidualJacobian μ R (lam₀ + t₀ • v)).mulVec v) t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ lam₀ + t • v) v t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const v).const_add lam₀
  have hf := (hasFDerivAt_momentResidual R m hR hbd (lam₀ + t₀ • v)).comp_hasDerivAt t₀ hline
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply] using hf

/-- **Multiplier uniqueness from measure equality**: if `μ` is `σ`-finite and `{R i}` are
`μ`-a.e. linearly independent, then `expTiltMeasure μ R lam₁ = expTiltMeasure μ R lam₂` implies
`lam₁ = lam₂`. -/
theorem eq_of_expTiltMeasure_eq {μ : Measure α} [SigmaFinite μ] {R : ι → α → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ)
    (hli : ∀ v : ι → ℝ, (∀ᵐ x ∂μ, ∑ i, v i * R i x = 0) → v = 0)
    {lam₁ lam₂ : ι → ℝ} (heq : expTiltMeasure μ R lam₁ = expTiltMeasure μ R lam₂) :
    lam₁ = lam₂ := by
  have h1 := llr_expTiltMeasure_left_ae hR lam₁
  have h2 := llr_expTiltMeasure_left_ae hR lam₂
  rw [heq] at h1
  have hdiff : ∀ᵐ x ∂μ, ∑ i, (lam₁ i - lam₂ i) * R i x = 0 := by
    filter_upwards [h1, h2] with x hx₁ hx₂
    simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact hx₁.symm.trans hx₂
  exact sub_eq_zero.mp (hli (lam₁ - lam₂) hdiff)

/-- Any two solutions `lam₁, lam₂` of `momentResidual μ R m lam = 0` with integrable tilted
densities and moments induce the exact same tilted measure. -/
theorem expTiltMeasure_eq_of_momentResidual_eq_zero {μ : Measure α} [IsFiniteMeasure μ]
    {R : ι → α → ℝ} {m lam₁ lam₂ : ι → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ)
    (hexp₁ : Integrable (expTiltDensity R lam₁) μ)
    (hexp₂ : Integrable (expTiltDensity R lam₂) μ)
    (hR₁ : ∀ i, Integrable (R i) (expTiltMeasure μ R lam₁))
    (hR₂ : ∀ i, Integrable (R i) (expTiltMeasure μ R lam₂))
    (hres₁ : momentResidual μ R m lam₁ = 0) (hres₂ : momentResidual μ R m lam₂ = 0) :
    expTiltMeasure μ R lam₁ = expTiltMeasure μ R lam₂ := by
  have hfin₁ : IsFiniteMeasure (expTiltMeasure μ R lam₁) := isFiniteMeasure_expTiltMeasure hexp₁
  have hfin₂ : IsFiniteMeasure (expTiltMeasure μ R lam₂) := isFiniteMeasure_expTiltMeasure hexp₂
  have hmom₁ := (momentResidual_eq_zero_iff μ R m lam₁).mp hres₁
  have hmom₂ := (momentResidual_eq_zero_iff μ R m lam₂).mp hres₂
  have hpyth₁ := klDiv_eq_klDiv_expTiltMeasure_add hR hexp₂ hR₁ hR₂ (hmom₁.trans hmom₂.symm)
  have hpyth₂ := klDiv_eq_klDiv_expTiltMeasure_add hR hexp₁ hR₂ hR₁ (hmom₂.trans hmom₁.symm)
  have hsum_ne : klDiv (expTiltMeasure μ R lam₁) μ + klDiv (expTiltMeasure μ R lam₂) μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨klDiv_expTiltMeasure_ne_top hR hR₁, klDiv_expTiltMeasure_ne_top hR hR₂⟩
  have hsum_eq :
      klDiv (expTiltMeasure μ R lam₁) μ + klDiv (expTiltMeasure μ R lam₂) μ =
        (klDiv (expTiltMeasure μ R lam₁) (expTiltMeasure μ R lam₂) +
          klDiv (expTiltMeasure μ R lam₂) (expTiltMeasure μ R lam₁)) +
        (klDiv (expTiltMeasure μ R lam₁) μ + klDiv (expTiltMeasure μ R lam₂) μ) := by
    nth_rw 1 [hpyth₁, hpyth₂]; abel
  nth_rw 1 [← zero_add (klDiv (expTiltMeasure μ R lam₁) μ + klDiv (expTiltMeasure μ R lam₂) μ)]
    at hsum_eq
  have hzero : klDiv (expTiltMeasure μ R lam₁) (expTiltMeasure μ R lam₂) = 0 :=
    (add_eq_zero.mp ((ENNReal.add_left_inj hsum_ne).mp hsum_eq).symm).1
  exact klDiv_eq_zero_iff.mp hzero

/-- **Global uniqueness of Lagrange multipliers**: under `μ`-a.e. linear independence of `{R i}`,
any two integrable solutions `lam₁, lam₂` of `momentResidual μ R m lam = 0` are equal. -/
theorem eq_of_momentResidual_eq_zero {μ : Measure α} [IsFiniteMeasure μ]
    {R : ι → α → ℝ} {m lam₁ lam₂ : ι → ℝ}
    (hR : ∀ i, AEMeasurable (R i) μ)
    (hli : ∀ v : ι → ℝ, (∀ᵐ x ∂μ, ∑ i, v i * R i x = 0) → v = 0)
    (hexp₁ : Integrable (expTiltDensity R lam₁) μ)
    (hexp₂ : Integrable (expTiltDensity R lam₂) μ)
    (hR₁ : ∀ i, Integrable (R i) (expTiltMeasure μ R lam₁))
    (hR₂ : ∀ i, Integrable (R i) (expTiltMeasure μ R lam₂))
    (hres₁ : momentResidual μ R m lam₁ = 0) (hres₂ : momentResidual μ R m lam₂ = 0) :
    lam₁ = lam₂ :=
  eq_of_expTiltMeasure_eq hR hli
    (expTiltMeasure_eq_of_momentResidual_eq_zero hR hexp₁ hexp₂ hR₁ hR₂ hres₁ hres₂)

end DualResidualAndNewton

/-! ### 4. Finite weighted discrete ensembles, feasibility obstruction, and 2-point witness -/

section EmpiricalEnsembleBase

variable {α J : Type*} [MeasurableSpace α] [Fintype J]

/-- Finite weighted empirical ensemble measure
`∑ j, ENNReal.ofReal (w j) • Measure.dirac (X j)` at particle locations `X : J → α`. -/
noncomputable def empiricalEnsembleMeasure (w : J → ℝ) (X : J → α) : Measure α :=
  ∑ j, ENNReal.ofReal (w j) • Measure.dirac (X j)

/-- Definitional unfolding of `empiricalEnsembleMeasure`. -/
theorem empiricalEnsembleMeasure_def (w : J → ℝ) (X : J → α) :
    empiricalEnsembleMeasure w X = ∑ j, ENNReal.ofReal (w j) • Measure.dirac (X j) := by rfl

@[simp, grind =]
theorem empiricalEnsembleMeasure_zero (X : J → α) :
    empiricalEnsembleMeasure (0 : J → ℝ) X = 0 := by simp [empiricalEnsembleMeasure_def]

/-- Every finite weighted empirical ensemble measure is finite. -/
instance instIsFiniteMeasureEmpiricalEnsembleMeasure (w : J → ℝ) (X : J → α) :
    IsFiniteMeasure (empiricalEnsembleMeasure w X) := by
  refine ⟨?_⟩
  rw [empiricalEnsembleMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ ENNReal.ofReal_lt_top

/-- Total `ℝ≥0∞`-mass of `empiricalEnsembleMeasure w X` for nonnegative weights `w`. -/
theorem empiricalEnsembleMeasure_univ {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (X : J → α) :
    empiricalEnsembleMeasure w X Set.univ = ENNReal.ofReal (∑ j, w j) := by
  rw [empiricalEnsembleMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hw j]

/-- Total real mass of `empiricalEnsembleMeasure w X` for nonnegative weights `w`. -/
theorem empiricalEnsembleMeasure_real_univ {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (X : J → α) :
    (empiricalEnsembleMeasure w X).real Set.univ = ∑ j, w j := by
  rw [Measure.real, empiricalEnsembleMeasure_univ hw X,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hw j)]

/-- `empiricalEnsembleMeasure w X` is a probability measure iff nonnegative weights sum to `1`. -/
theorem isProbabilityMeasure_empiricalEnsembleMeasure_iff {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (X : J → α) :
    IsProbabilityMeasure (empiricalEnsembleMeasure w X) ↔ ∑ j, w j = 1 := by
  rw [isProbabilityMeasure_iff, empiricalEnsembleMeasure_univ hw X]; exact ENNReal.ofReal_eq_one

/-- Every measurable real-valued function is integrable under `empiricalEnsembleMeasure w X`. -/
theorem integrable_empiricalEnsembleMeasure (w : J → ℝ) (X : J → α) {f : α → ℝ}
    (hf : Measurable f) :
    Integrable f (empiricalEnsembleMeasure w X) := by
  rw [empiricalEnsembleMeasure_def]
  refine integrable_finsetSum_measure.mpr fun j _ ↦ ?_
  exact (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Bochner integration against `empiricalEnsembleMeasure w X` reduces to a finite weighted sum. -/
theorem integral_empiricalEnsembleMeasure {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (X : J → α)
    {f : α → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(empiricalEnsembleMeasure w X) = ∑ j, w j * f (X j) := by
  rw [empiricalEnsembleMeasure_def, integral_finsetSum_measure fun j _ ↦
    (integrable_dirac' hf.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' f (X j) hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (hw j), smul_eq_mul]

/-- Exact finite-sum formula for `momentVec R (empiricalEnsembleMeasure w X)`. -/
theorem momentVec_empiricalEnsembleMeasure {ι : Type*} {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (X : J → α) {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) (l : ι) :
    momentVec R (empiricalEnsembleMeasure w X) l = ∑ j, w j * R l (X j) := by
  rw [momentVec_apply, integral_empiricalEnsembleMeasure hw X (hR l)]

end EmpiricalEnsembleBase

section EmpiricalEnsembleTilt

variable {α ι J : Type*} [MeasurableSpace α] [Fintype ι] [Fintype J]

/-- Exponential tilting of an empirical ensemble measure multiplies each particle weight `w j`
by `exp (∑ k, lam k * R k (X j))`. -/
theorem expTiltMeasure_empiricalEnsembleMeasure (w : J → ℝ) (X : J → α)
    {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) (lam : ι → ℝ) :
    expTiltMeasure (empiricalEnsembleMeasure w X) R lam =
      empiricalEnsembleMeasure (fun j ↦ Real.exp (∑ k, lam k * R k (X j)) * w j) X := by
  classical
  ext s hs
  have hexp_meas : Measurable fun x ↦ ENNReal.ofReal (expTiltDensity R lam x) :=
    (measurable_expTiltDensity hR lam).ennreal_ofReal
  rw [expTiltMeasure_def, empiricalEnsembleMeasure_def, withDensity_apply _ hs,
    ← Measure.sum_fintype, Measure.restrict_sum _ hs, lintegral_sum_measure, tsum_fintype,
    empiricalEnsembleMeasure_def, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.restrict_smul, lintegral_smul_measure, smul_apply, smul_eq_mul,
    setLIntegral_dirac' hexp_meas hs, ENNReal.ofReal_mul (exp_pos _).le, expTiltDensity_apply]
  by_cases hmem : X j ∈ s <;>
    simp [hmem, Measure.dirac_apply' _ hs, Set.indicator, mul_comm]

/-- Exact finite-sum formula for `momentResidual (empiricalEnsembleMeasure w X) R m lam l`. -/
theorem momentResidual_empiricalEnsembleMeasure {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (X : J → α)
    {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) (m lam : ι → ℝ) (l : ι) :
    momentResidual (empiricalEnsembleMeasure w X) R m lam l =
      m l - ∑ j, R l (X j) * Real.exp (∑ k, lam k * R k (X j)) * w j := by
  rw [momentResidual_apply, expTiltMeasure_empiricalEnsembleMeasure w X hR lam,
    momentVec_empiricalEnsembleMeasure (fun j ↦ mul_nonneg (exp_pos _).le (hw j)) X hR l]
  exact congrArg (m l - ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Exact finite-sum formula for
`momentResidualJacobian (empiricalEnsembleMeasure w X) R lam k l`. -/
theorem momentResidualJacobian_empiricalEnsembleMeasure {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (X : J → α) {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) (lam : ι → ℝ) (k l : ι) :
    momentResidualJacobian (empiricalEnsembleMeasure w X) R lam k l =
      -∑ j, R k (X j) * R l (X j) * Real.exp (∑ r, lam r * R r (X j)) * w j := by
  have hf : Measurable fun x ↦ R k x * R l x * expTiltDensity R lam x :=
    ((hR k).mul (hR l)).mul (measurable_expTiltDensity hR lam)
  rw [momentResidualJacobian_apply, integral_empiricalEnsembleMeasure hw X hf]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by rw [expTiltDensity_apply]; ring)

/-- Fréchet differentiability of `momentResidual` on an empirical ensemble measure for arbitrary
measurable observables `R` (no boundedness assumption required). -/
theorem hasFDerivAt_momentResidual_empiricalEnsembleMeasure (w : J → ℝ) (X : J → α)
    {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) (m lam₀ : ι → ℝ) :
    HasFDerivAt (momentResidual (empiricalEnsembleMeasure w X) R m)
      (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (momentResidualJacobian (empiricalEnsembleMeasure w X) R lam₀)))
      lam₀ := by
  let M : ℝ := ∑ j : J, ∑ i : ι, |R i (X j)|
  have hbd : ∀ i, ∀ᵐ x ∂(empiricalEnsembleMeasure w X), |R i x| ≤ M := by
    intro i
    have hset : MeasurableSet {x | ¬ |R i x| ≤ M} :=
      ((continuous_abs.measurable.comp (hR i)) measurableSet_Iic).compl
    rw [ae_iff, empiricalEnsembleMeasure_def, sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hset]
    have h1 : |R i (X j)| ≤ ∑ i' : ι, |R i' (X j)| :=
      Finset.single_le_sum (f := fun i' ↦ |R i' (X j)|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have h2 : (∑ i' : ι, |R i' (X j)|) ≤ M :=
      Finset.single_le_sum (f := fun j' ↦ ∑ i' : ι, |R i' (X j')|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    simp [Set.indicator, h1.trans h2]
  exact hasFDerivAt_momentResidual R m (fun i ↦ (hR i).aemeasurable) hbd lam₀

/-- Characterization of `empiricalEnsembleMeasure w X`-a.e. linear independence as linear
independence on the active particles `{X j | 0 < w j}`. -/
theorem ae_linearIndependent_empiricalEnsembleMeasure_iff {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (X : J → α) {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) :
    (∀ v : ι → ℝ, (∀ᵐ x ∂(empiricalEnsembleMeasure w X), ∑ i, v i * R i x = 0) → v = 0) ↔
      (∀ v : ι → ℝ, (∀ j, 0 < w j → ∑ i, v i * R i (X j) = 0) → v = 0) := by
  have hae_iff : ∀ v : ι → ℝ,
      (∀ᵐ x ∂(empiricalEnsembleMeasure w X), ∑ i, v i * R i x = 0) ↔
        ∀ j, 0 < w j → ∑ i, v i * R i (X j) = 0 := by
    intro v
    have hmeas : Measurable fun x ↦ ∑ i, v i * R i x :=
      Finset.measurable_fun_sum _ fun i _ ↦ (hR i).const_mul (v i)
    have hset : MeasurableSet {x | ∑ i, v i * R i x ≠ 0} :=
      (hmeas (measurableSet_singleton 0)).compl
    rw [ae_iff, empiricalEnsembleMeasure_def, sum_apply, Finset.sum_eq_zero_iff]
    constructor
    · intro h j hj
      have hj0 := h j (Finset.mem_univ j)
      rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero,
        Measure.dirac_apply' _ hset] at hj0
      rcases hj0 with hw0 | hdir
      · exact False.elim (hj.not_ge hw0)
      · by_contra hne; simp [Set.indicator, hne] at hdir
    · intro h j _
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hset]
      rcases (hw j).eq_or_lt with hw0 | hwpos
      · simp [← hw0]
      · simp [Set.indicator, h j hwpos]
  simp_rw [hae_iff]

/-- **Conic convex-hull feasibility obstruction**: if `0 < ∑ i, v i * m i` while
`∑ i, v i * R i (X j) ≤ 0` at every positively weighted particle `X j`, then no `lam : ι → ℝ`
solves `momentResidual (empiricalEnsembleMeasure w X) R m lam = 0`. -/
theorem momentResidual_ne_zero_of_conic_sep {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (X : J → α)
    {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) {m : ι → ℝ} (v : ι → ℝ)
    (hv_pos : 0 < ∑ i, v i * m i) (hv_nonpos : ∀ j, 0 < w j → ∑ i, v i * R i (X j) ≤ 0)
    (lam : ι → ℝ) :
    momentResidual (empiricalEnsembleMeasure w X) R m lam ≠ 0 := by
  intro hres
  let p : J → ℝ := fun j ↦ Real.exp (∑ k, lam k * R k (X j)) * w j
  have hmom : ∀ i, m i = ∑ j, R i (X j) * p j := fun i ↦ by
    have hi := congrFun hres i
    rw [momentResidual_empiricalEnsembleMeasure hw X hR m lam i, Pi.zero_apply, sub_eq_zero] at hi
    simpa [p, mul_assoc] using hi
  have hsum : ∑ i, v i * m i = ∑ j, p j * (∑ i, v i * R i (X j)) := by
    simp_rw [hmom]; exact sum_mul_empirical_moment R X p v
  have hle : ∑ i, v i * m i ≤ 0 := by
    rw [hsum]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rcases (hw j).eq_or_lt with hw0 | hwpos
    · simp [p, ← hw0]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos _).le hwpos.le) (hv_nonpos j hwpos)
  exact hv_pos.not_ge hle

/-- **Separating-hyperplane obstruction under probability normalization**: if `expTiltMeasure` has
total mass `1` and `v` strictly separates `m` from every positively weighted particle `X j`, then
`momentResidual (empiricalEnsembleMeasure w X) R m lam ≠ 0`. -/
theorem momentResidual_ne_zero_of_hyperplane_sep {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (X : J → α)
    {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) {m lam : ι → ℝ}
    (hprob : expTiltMeasure (empiricalEnsembleMeasure w X) R lam Set.univ = 1)
    (v : ι → ℝ) (hv_lt : ∀ j, 0 < w j → ∑ i, v i * R i (X j) < ∑ i, v i * m i) :
    momentResidual (empiricalEnsembleMeasure w X) R m lam ≠ 0 := by
  intro hres
  let p : J → ℝ := fun j ↦ Real.exp (∑ k, lam k * R k (X j)) * w j
  have hp_nonneg : ∀ j, 0 ≤ p j := fun j ↦ mul_nonneg (exp_pos _).le (hw j)
  have hmass : ∑ j, p j = 1 := by
    rwa [expTiltMeasure_empiricalEnsembleMeasure w X hR lam,
      empiricalEnsembleMeasure_univ hp_nonneg X, ENNReal.ofReal_eq_one] at hprob
  obtain ⟨j₀, _, hj₀_pos⟩ : ∃ j₀ ∈ Finset.univ, 0 < p j₀ := by
    by_contra hnone; push Not at hnone
    have hsum0 := Finset.sum_nonpos fun j hj ↦ hnone j hj
    linarith
  have hw₀ : 0 < w j₀ := by
    by_contra hle
    have hw_eq0 : w j₀ = 0 := le_antisymm (not_lt.mp hle) (hw j₀)
    simp [p, hw_eq0] at hj₀_pos
  have hmom : ∀ i, m i = ∑ j, R i (X j) * p j := fun i ↦ by
    have hi := congrFun hres i
    rw [momentResidual_empiricalEnsembleMeasure hw X hR m lam i, Pi.zero_apply, sub_eq_zero] at hi
    simpa [p, mul_assoc] using hi
  have hgap : 0 < ∑ j, p j * (∑ i, v i * m i - ∑ i, v i * R i (X j)) := by
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · rcases (hw j).eq_or_lt with hw0 | hwpos
      · simp [p, ← hw0]
      · exact mul_nonneg (hp_nonneg j) (sub_nonneg.mpr (hv_lt j hwpos).le)
    · exact mul_pos hj₀_pos (sub_pos.mpr (hv_lt j₀ hw₀))
  have hrhs : ∑ j, p j * (∑ i, v i * R i (X j)) = ∑ i, v i * m i := by
    rw [← sum_mul_empirical_moment R X p v]; simp_rw [hmom]
  have hident : ∑ j, p j * (∑ i, v i * m i - ∑ i, v i * R i (X j)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul, hrhs, sub_self]
  linarith

/-- **Convex-hull feasibility obstruction with a unit-mass coordinate**: when `R i₀ = const 1`
with `m i₀ = 1` and a hyperplane strictly separates `m` from all active particles `{R · (X j)}`,
no `lam : ι → ℝ` solves `momentResidual (empiricalEnsembleMeasure w X) R m lam = 0`. -/
theorem momentResidual_ne_zero_of_const_one_hyperplane_sep {w : J → ℝ} (hw : ∀ j, 0 ≤ w j)
    (X : J → α) {R : ι → α → ℝ} (hR : ∀ i, Measurable (R i)) {m : ι → ℝ} (i₀ : ι)
    (hR₀ : R i₀ = fun _ ↦ 1) (hm₀ : m i₀ = 1) (v : ι → ℝ)
    (hv_lt : ∀ j, 0 < w j → ∑ i, v i * R i (X j) < ∑ i, v i * m i) (lam : ι → ℝ) :
    momentResidual (empiricalEnsembleMeasure w X) R m lam ≠ 0 := by
  intro hres
  have hm_tilt : momentVec R (expTiltMeasure (empiricalEnsembleMeasure w X) R lam) i₀ = 1 := by
    rw [(momentResidual_eq_zero_iff _ _ _ _).mp hres, hm₀]
  have hexp : Integrable (expTiltDensity R lam) (empiricalEnsembleMeasure w X) :=
    integrable_empiricalEnsembleMeasure w X (measurable_expTiltDensity hR lam)
  have hprob : IsProbabilityMeasure (expTiltMeasure (empiricalEnsembleMeasure w X) R lam) :=
    isProbabilityMeasure_expTiltMeasure_of_const_one hexp i₀ hR₀ hm_tilt
  exact momentResidual_ne_zero_of_hyperplane_sep hw X hR hprob.measure_univ v hv_lt hres

/-- Uniform empirical probability measure on `Fin 2`. -/
noncomputable def twoPointUniformMeasure : Measure (Fin 2) :=
  empiricalEnsembleMeasure (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) id

/-- Definitional unfolding of `twoPointUniformMeasure`. -/
theorem twoPointUniformMeasure_def :
    twoPointUniformMeasure = empiricalEnsembleMeasure (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) id := by rfl

/-- `twoPointUniformMeasure` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureTwoPointUniformMeasure :
    IsProbabilityMeasure twoPointUniformMeasure := by
  rw [twoPointUniformMeasure_def, isProbabilityMeasure_empiricalEnsembleMeasure_iff]
  · norm_num
  · intro _; norm_num

/-- Two-point observable family on `Fin 2`: `R 0 x = 1` (mass) and `R 1 x = x` (mean). -/
def twoPointObs (i x : Fin 2) : ℝ := if i = 0 then 1 else (x : ℝ)

/-- Definitional unfolding of `twoPointObs`. -/
theorem twoPointObs_def :
    twoPointObs = fun i x : Fin 2 ↦ if i = 0 then (1 : ℝ) else (x : ℝ) := by rfl

/-- Evaluation of `twoPointObs`. -/
@[simp, grind =]
theorem twoPointObs_apply (i x : Fin 2) :
    twoPointObs i x = if i = 0 then 1 else (x : ℝ) := by rw [twoPointObs_def]

/-- Target moment vector `(1, p)` for the two-point benchmark on `Fin 2`. -/
def twoPointTarget (p : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else p

/-- Definitional unfolding of `twoPointTarget`. -/
theorem twoPointTarget_def (p : ℝ) :
    twoPointTarget p = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else p := by rfl

/-- Evaluation of `twoPointTarget`. -/
@[simp, grind =]
theorem twoPointTarget_apply (p : ℝ) (i : Fin 2) :
    twoPointTarget p i = if i = 0 then 1 else p := by rw [twoPointTarget_def]

private lemma twoPointObs_measurable (i : Fin 2) : Measurable (twoPointObs i) := by
  measurability

private lemma twoPointObs_linearIndependent :
    ∀ v : Fin 2 → ℝ,
      (∀ᵐ x ∂twoPointUniformMeasure, ∑ i, v i * twoPointObs i x = 0) → v = 0 := by
  rw [twoPointUniformMeasure_def, ae_linearIndependent_empiricalEnsembleMeasure_iff
    (fun _ ↦ by norm_num) id twoPointObs_measurable]
  intro v hv
  have h0 := hv 0 (by norm_num)
  have h1 := hv 1 (by norm_num)
  simp only [Fin.sum_univ_two, id_eq, twoPointObs_apply, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, Fin.val_zero, CharP.cast_eq_zero, mul_one, mul_zero, add_zero,
    Fin.val_one, Nat.cast_one] at h0 h1
  have hv1 : v 1 = 0 := by linarith
  ext i; fin_cases i <;> assumption

/-- **Two-point benchmark witness on `Fin 2`**:
1. `momentResidualJacobian twoPointUniformMeasure twoPointObs lam` has invertible determinant
   at every `lam : Fin 2 → ℝ`.
2. For `p ∈ (0, 1)`, there is a unique multiplier `lam` solving `momentResidual = 0`, whose
   exponential tilt is a probability measure uniquely minimizing `klDiv · twoPointUniformMeasure`.
3. For `p ∉ [0, 1]`, no `lam : Fin 2 → ℝ` solves `momentResidual = 0`. -/
theorem twoPoint_momentProjection_benchmark :
    (∀ lam : Fin 2 → ℝ,
      IsUnit (momentResidualJacobian twoPointUniformMeasure twoPointObs lam).det) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃! lam : Fin 2 → ℝ,
        momentResidual twoPointUniformMeasure twoPointObs (twoPointTarget p) lam = 0 ∧
        IsProbabilityMeasure (expTiltMeasure twoPointUniformMeasure twoPointObs lam) ∧
        ∀ φ : Measure (Fin 2), IsProbabilityMeasure φ →
          momentVec twoPointObs φ = twoPointTarget p →
          klDiv (expTiltMeasure twoPointUniformMeasure twoPointObs lam)
              twoPointUniformMeasure ≤
            klDiv φ twoPointUniformMeasure ∧
          (klDiv φ twoPointUniformMeasure =
              klDiv (expTiltMeasure twoPointUniformMeasure twoPointObs lam)
                twoPointUniformMeasure ↔
            φ = expTiltMeasure twoPointUniformMeasure twoPointObs lam)) ∧
    (∀ p : ℝ, p ∉ Set.Icc (0 : ℝ) 1 →
      ∀ lam : Fin 2 → ℝ,
        momentResidual twoPointUniformMeasure twoPointObs (twoPointTarget p) lam ≠ 0) := by
  have hw : ∀ j : Fin 2, 0 ≤ (2⁻¹ : ℝ) := fun _ ↦ by norm_num
  refine ⟨fun lam ↦ ?_, fun p hp ↦ ?_, fun p hp lam ↦ ?_⟩
  · refine isUnit_det_momentResidualJacobian (fun k l ↦ integrable_empiricalEnsembleMeasure _ _
      (((twoPointObs_measurable k).mul (twoPointObs_measurable l)).mul
        (measurable_expTiltDensity twoPointObs_measurable lam))) twoPointObs_linearIndependent
  · obtain ⟨hp0, hp1⟩ := hp
    let lamStar : Fin 2 → ℝ := fun i ↦
      if i = 0 then Real.log (2 * (1 - p)) else Real.log (p / (1 - p))
    have h1mp : 0 < 1 - p := sub_pos.mpr hp1
    have hres :
        momentResidual twoPointUniformMeasure twoPointObs (twoPointTarget p) lamStar = 0 := by
      ext l
      rw [twoPointUniformMeasure_def,
        momentResidual_empiricalEnsembleMeasure hw id twoPointObs_measurable]
      simp only [Fin.sum_univ_two, id_eq, twoPointObs_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, Fin.val_zero, CharP.cast_eq_zero, mul_one, mul_zero, add_zero,
        Fin.val_one, Nat.cast_one, Pi.zero_apply, sub_eq_zero]
      have hexp0 : Real.exp (lamStar 0) = 2 * (1 - p) := by
        simp only [lamStar, ↓reduceIte]
        exact Real.exp_log (by positivity)
      have hexp01 : Real.exp (lamStar 0 + lamStar 1) = 2 * p := by
        rw [Real.exp_add, hexp0]
        have hexp1 : Real.exp (lamStar 1) = p / (1 - p) := by
          simp only [lamStar, Fin.reduceEq, ↓reduceIte, Real.exp_log (div_pos hp0 h1mp)]
        rw [hexp1]; field_simp [h1mp.ne']
      fin_cases l
      · simp [twoPointTarget_apply, hexp0, hexp01]; ring
      · simp [twoPointTarget_apply, hexp01]; ring
    have hexp_int : Integrable (expTiltDensity twoPointObs lamStar) twoPointUniformMeasure :=
      integrable_empiricalEnsembleMeasure _ _ (measurable_expTiltDensity twoPointObs_measurable _)
    have hm_tilt := (momentResidual_eq_zero_iff _ _ _ _).mp hres
    have hprob_tilt :
        IsProbabilityMeasure (expTiltMeasure twoPointUniformMeasure twoPointObs lamStar) :=
      isProbabilityMeasure_expTiltMeasure_of_const_one hexp_int 0
        (by ext x; simp [twoPointObs_apply]) (by rw [hm_tilt, twoPointTarget_apply]; simp)
    refine ⟨lamStar, ⟨hres, hprob_tilt, fun φ _ hφ_mom ↦ ?_⟩, ?_⟩
    · exact ⟨klDiv_expTiltMeasure_le_klDiv (fun i ↦ (twoPointObs_measurable i).aemeasurable)
          hexp_int (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hφ_mom hm_tilt,
        klDiv_eq_klDiv_expTiltMeasure_iff (fun i ↦ (twoPointObs_measurable i).aemeasurable)
          hexp_int (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hφ_mom hm_tilt⟩
    · rintro lam ⟨hres_lam, _, _⟩
      exact eq_of_momentResidual_eq_zero (fun i ↦ (twoPointObs_measurable i).aemeasurable)
        twoPointObs_linearIndependent
        (integrable_empiricalEnsembleMeasure _ _
          (measurable_expTiltDensity twoPointObs_measurable _))
        hexp_int (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hres_lam hres
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hp
    rcases hp with hp_lt | hp_gt
    · refine momentResidual_ne_zero_of_conic_sep hw id twoPointObs_measurable
        (fun i ↦ if i = 0 then 0 else -1) ?_ ?_ lam
      · simp [Fin.sum_univ_two, twoPointTarget_apply, hp_lt]
      · intro j _; fin_cases j <;> simp [Fin.sum_univ_two, twoPointObs_apply]
    · refine momentResidual_ne_zero_of_const_one_hyperplane_sep hw id twoPointObs_measurable 0
        (by ext x; simp [twoPointObs_apply]) (by simp [twoPointTarget_apply])
        (fun i ↦ if i = 0 then 0 else 1) ?_ lam
      intro j _
      fin_cases j <;> simp [Fin.sum_univ_two, twoPointObs_apply, twoPointTarget_apply] <;>
        linarith

end EmpiricalEnsembleTilt

end PaperLib.InformationTheory.KullbackLeibler
