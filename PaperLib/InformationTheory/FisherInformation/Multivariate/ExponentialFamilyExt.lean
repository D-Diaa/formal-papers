module

public import PaperLib.Probability.LargeDeviations.GibbsConditioning
public import PaperLib.Probability.LargeDeviations.MultivariateCramer
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Multivariate Exponential Families, Cumulant Calculus, and KL Mean-Parameter Geometry

Classical Fréchet calculus, covariance Hessian geometry, mean-value diffeomorphism properties, and
relative-entropy Legendre duality for natural multivariate exponential families `mvTilt μ θ` on
`EuclideanSpace ℝ (Fin d)` following Barndorff-Nielsen (1978) and Brown (1986):

1. **Moments and mutual absolute continuity on `interior (mvIntegrableExpSet μ)`**:
   translation invariance of `interior (mvIntegrableExpSet (mvTilt μ θ))`, mutual absolute
   continuity of exponential tilts, and finite `Lᵖ` moments `MemLp id p (mvTilt μ θ)` for all
   `p : ℝ≥0` (`memLp_id_mvTilt_of_mem_interior`, `integrable_id_mvTilt_of_mem_interior`).
2. **First and second Fréchet derivatives of `mvCgf` and the mean-value map**:
   dominated differentiation under the Bochner integral establishing
   `fderiv ℝ (mvCgf μ) θ = innerSL ℝ (∫ x, x ∂mvTilt μ θ)` (`hasFDerivAt_mvCgf`),
   `fderiv ℝ (fun η ↦ ∫ x, x ∂mvTilt μ η) θ = toEuclideanCLM (covMatrix (mvTilt μ θ))`
   (`hasFDerivAt_integral_mvTilt`), continuity of `η ↦ covMatrix (mvTilt μ η)`, `C¹` smoothness
   and strict Fréchet differentiability of the mean map (`contDiffOn_integral_mvTilt`,
   `hasStrictFDerivAt_integral_mvTilt`), and `C²` smoothness of `mvCgf μ` (`contDiffOn_mvCgf_two`).
3. **Strict monotonicity, injectivity, open mean image, and inverse function theorem**:
   parameter invariance of `(covMatrix (mvTilt μ θ)).PosDef` (`posDef_covMatrix_mvTilt_iff`),
   strict monotonicity `0 < ⟪θ₁ - θ₂, m(θ₁) - m(θ₂)⟫_ℝ` (`inner_sub_integral_mvTilt_pos`),
   strict convexity of `mvCgf μ` (`strictConvexOn_mvCgf`), global injectivity on convex domains
   (`injOn_integral_mvTilt`), openness of the mean-value image (`isOpen_image_integral_mvTilt`),
   and inverse Fréchet derivative `toEuclideanCLM (covMatrix (mvTilt μ θ))⁻¹` of
   `Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U` (`hasFDerivAt_invFunOn_integral_mvTilt`).
4. **Relative-entropy gradient in the mean parameterization**:
   exact finite identity `(klDiv (mvTilt μ θ) μ).toReal = ⟪θ, m(θ)⟫_ℝ - mvCgf μ θ`
   (`toReal_klDiv_mvTilt`) and Legendre gradient identity
   `HasFDerivAt (fun m ↦ (klDiv (mvTilt μ (invMean m)) μ).toReal) (innerSL ℝ θ) m₀`
   (`hasFDerivAt_toReal_klDiv_mvTilt`).
5. **Explicit multivariate Gaussian benchmark**:
   closed-form verification on `multivariateGaussian m S` and explicit non-vacuity benchmark on
   `multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)`
   (`multivariateGaussian_std_fin_two_expFamily_benchmark`).

## Main declarations

- `ProbabilityTheory.memLp_id_mvTilt_of_mem_interior`,
  `ProbabilityTheory.integrable_id_mvTilt_of_mem_interior`
- `ProbabilityTheory.hasFDerivAt_mvCgf`, `ProbabilityTheory.fderiv_mvCgf`,
  `ProbabilityTheory.hasFDerivAt_integral_mvTilt`, `ProbabilityTheory.fderiv_integral_mvTilt`,
  `ProbabilityTheory.contDiffOn_integral_mvTilt`, `ProbabilityTheory.contDiffOn_mvCgf_two`
- `ProbabilityTheory.posDef_covMatrix_mvTilt_iff`,
  `ProbabilityTheory.inner_sub_integral_mvTilt_pos`, `ProbabilityTheory.strictConvexOn_mvCgf`,
  `ProbabilityTheory.injOn_integral_mvTilt`, `ProbabilityTheory.isOpen_image_integral_mvTilt`,
  `ProbabilityTheory.hasStrictFDerivAt_invFunOn_integral_mvTilt`,
  `ProbabilityTheory.hasFDerivAt_invFunOn_integral_mvTilt`
- `ProbabilityTheory.toReal_klDiv_mvTilt`, `ProbabilityTheory.hasFDerivAt_toReal_klDiv_mvTilt`,
  `ProbabilityTheory.fderiv_toReal_klDiv_mvTilt`
- `ProbabilityTheory.multivariateGaussian_std_fin_two_expFamily_benchmark`
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### 1. Exponential Tilts, Mutual Absolute Continuity, and `MemLp` Moments -/

section Moments

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {θ η : EuclideanSpace ℝ (Fin d)}

/-- Interior membership in `mvIntegrableExpSet (mvTilt μ θ)` shifts by `θ`. -/
theorem mem_interior_mvIntegrableExpSet_mvTilt_iff (hθ : θ ∈ mvIntegrableExpSet μ) :
    η ∈ interior (mvIntegrableExpSet (mvTilt μ θ)) ↔
      θ + η ∈ interior (mvIntegrableExpSet μ) := by
  rw [mvIntegrableExpSet_mvTilt hθ]
  change η ∈ interior ((Homeomorph.addLeft θ) ⁻¹' mvIntegrableExpSet μ) ↔ _
  rw [← (Homeomorph.addLeft θ).preimage_interior]
  rfl

/-- If `θ ∈ interior (mvIntegrableExpSet μ)`, then `0` lies in
`interior (mvIntegrableExpSet (mvTilt μ θ))`. -/
theorem zero_mem_interior_mvIntegrableExpSet_mvTilt
    (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (mvIntegrableExpSet (mvTilt μ θ)) := by
  rw [mem_interior_mvIntegrableExpSet_mvTilt_iff (interior_subset hθ), add_zero]
  exact hθ

/-- Any exponential tilt `mvTilt μ θ₁` is absolutely continuous with respect to `mvTilt μ θ₂`
whenever `θ₂ ∈ mvIntegrableExpSet μ`. -/
theorem mvTilt_absolutelyContinuous (θ₁ : EuclideanSpace ℝ (Fin d))
    {θ₂ : EuclideanSpace ℝ (Fin d)} (hθ₂ : θ₂ ∈ mvIntegrableExpSet μ) :
    mvTilt μ θ₁ ≪ mvTilt μ θ₂ := by
  rw [mvTilt_def, mvTilt_def]
  exact (tilted_absolutelyContinuous μ _).trans
    (absolutelyContinuous_tilted (mem_mvIntegrableExpSet_iff.mp hθ₂))

private lemma zero_mem_interior_integrableExpSet_coord
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) (i : Fin d) :
    (0 : ℝ) ∈ interior (integrableExpSet (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) μ) := by
  have hsingle : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ) =
      fun x ↦ x i := by ext x; simp [EuclideanSpace.inner_single_left]
  rw [← hsingle, mem_interior_iff_mem_nhds]
  have h0' : mvIntegrableExpSet μ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) :=
    mem_interior_iff_mem_nhds.mp h0
  rw [← show (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ)) ⁻¹' mvIntegrableExpSet μ = _ from
    Set.ext fun _ ↦ smul_mem_mvIntegrableExpSet_iff _ _]
  exact (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds (by simpa using h0')

/-- If `0 ∈ interior (mvIntegrableExpSet μ)`, then `id` belongs to `Lᵖ(μ)` for every `p : ℝ≥0`. -/
theorem memLp_id_of_zero_mem_interior_mvIntegrableExpSet
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ)) (p : ℝ≥0) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p μ := by
  have hcoord (i : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) p μ :=
    memLp_of_mem_interior_integrableExpSet (zero_mem_interior_integrableExpSet_coord h0 i) p
  have hid : (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      fun x ↦ ∑ i : Fin d,
        (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)) (x i) := by
    ext x j; simp [Pi.single_apply]
  rw [hid]
  exact memLp_finsetSum Finset.univ fun i _ ↦
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp_memLp'
      (hcoord i)

/-- Every interior natural parameter `θ ∈ interior (mvIntegrableExpSet μ)` yields finite `Lᵖ`
moments `MemLp id p (mvTilt μ θ)` of all orders `p : ℝ≥0`. -/
theorem memLp_id_mvTilt_of_mem_interior (hθ : θ ∈ interior (mvIntegrableExpSet μ)) (p : ℝ≥0) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p (mvTilt μ θ) :=
  memLp_id_of_zero_mem_interior_mvIntegrableExpSet
    (zero_mem_interior_mvIntegrableExpSet_mvTilt hθ) p

/-- Every interior natural parameter `θ ∈ interior (mvIntegrableExpSet μ)` yields an integrable
mean vector under `mvTilt μ θ`. -/
theorem integrable_id_mvTilt_of_mem_interior (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (mvTilt μ θ) :=
  integrable_id_of_zero_mem_interior_mvIntegrableExpSet
    (zero_mem_interior_mvIntegrableExpSet_mvTilt hθ)

end Moments

/-! ### 2. Fréchet Calculus of `mvCgf` and the Exponential-Family Mean Map -/

section Calculus

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)}

private lemma norm_le_sum_abs_eval (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : Fin d ↦ |x i|) fun _ _ ↦ abs_nonneg _

private lemma exists_exp_add_norm_dominator (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    ∃ α > 0, ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable G μ ∧ ∀ x, Real.exp (⟪θ, x⟫_ℝ + α * ‖x‖) ≤ G x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ hθ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun x ↦ Real.exp ⟪θ, x⟫_ℝ,
      mem_mvIntegrableExpSet_iff.mp (interior_subset hθ), fun x ↦ ?_⟩
    simp [Subsingleton.elim x 0]
  · let s : ℝ := r / 2
    have hs : 0 < s := half_pos hr
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hmem (c : ℝ) (hc : |c| < r) (i : Fin d) :
        Integrable (fun x ↦ Real.exp ⟪θ + c • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ) μ := by
      rw [← mem_mvIntegrableExpSet_iff]
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        PiLp.norm_single, norm_one, mul_one]
      exact hc
    have hs_lt : |s| < r := by rw [abs_of_pos hs]; exact half_lt_self hr
    have hns_lt : |-s| < r := by rw [abs_neg, abs_of_pos hs]; exact half_lt_self hr
    let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∑ i : Fin d, (d : ℝ)⁻¹ *
        (Real.exp ⟪θ + s • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ +
          Real.exp ⟪θ + (-s) • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ)
    have hG_int : Integrable G μ := integrable_finsetSum Finset.univ fun i _ ↦
      ((hmem s hs_lt i).add (hmem (-s) hns_lt i)).const_mul _
    refine ⟨s / d, div_pos hs hd_pos, G, hG_int, fun x ↦ ?_⟩
    have hle1 : ⟪θ, x⟫_ℝ + (s / d) * ‖x‖ ≤
        ∑ i : Fin d, (d : ℝ)⁻¹ * (⟪θ, x⟫_ℝ + s * |x i|) := by
      have hsum : ∑ i : Fin d, (d : ℝ)⁻¹ * (⟪θ, x⟫_ℝ + s * |x i|) =
          ⟪θ, x⟫_ℝ + (s / d) * ∑ i : Fin d, |x i| := by
        have hne : (d : ℝ) ≠ 0 := hd_pos.ne'
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hsum]
      linarith [mul_le_mul_of_nonneg_left (norm_le_sum_abs_eval x) (div_pos hs hd_pos).le]
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin d)), (d : ℝ)⁻¹ = 1 := by
      simp [hd_pos.ne']
    have hconv : Real.exp (∑ i ∈ (Finset.univ : Finset (Fin d)),
          (d : ℝ)⁻¹ * (⟪θ, x⟫_ℝ + s * |x i|)) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin d)),
          (d : ℝ)⁻¹ * Real.exp (⟪θ, x⟫_ℝ + s * |x i|) := by
      simpa only [smul_eq_mul] using convexOn_exp.map_sum_le
        (fun _ _ ↦ inv_nonneg.mpr hd_pos.le) hw_sum (fun _ _ ↦ mem_univ _)
    refine (Real.exp_le_exp.mpr hle1).trans (hconv.trans (Finset.sum_le_sum fun i _ ↦ ?_))
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hd_pos.le)
    have hpos_i : ⟪θ + s • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = ⟪θ, x⟫_ℝ + s * x i := by
      simp [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
    have hneg_i : ⟪θ + (-s) • EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = ⟪θ, x⟫_ℝ - s * x i := by
      simp [inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]; ring
    rw [hpos_i, hneg_i]
    rcases le_total 0 (x i) with hxi | hxi
    · rw [abs_of_nonneg hxi]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hxi, mul_neg, ← sub_eq_add_neg]
      exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma exists_exp_norm_pow_dominator (hθ : θ ∈ interior (mvIntegrableExpSet μ)) (k : ℕ) :
    ∃ δ > 0, Metric.ball θ δ ⊆ interior (mvIntegrableExpSet μ) ∧
      ∃ B : EuclideanSpace ℝ (Fin d) → ℝ, Integrable B μ ∧
        ∀ x, ∀ η ∈ Metric.ball θ δ, ‖x‖ ^ k * Real.exp ⟪η, x⟫_ℝ ≤ B x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ hθ
  obtain ⟨α, hα, G, hG_int, hG_le⟩ := exists_exp_add_norm_dominator hθ
  let δ : ℝ := min (r / 2) (α / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hα)
  have hsub : Metric.ball θ δ ⊆ interior (mvIntegrableExpSet μ) :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hr).le)).trans hball
  let c : ℝ := α / (2 * ((k : ℝ) + 1))
  have hc : 0 < c := by positivity
  refine ⟨δ, hδ, hsub, fun x ↦ (c ^ k)⁻¹ * G x, hG_int.const_mul _, fun x η hη ↦ ?_⟩
  have hη_dist : ‖η - θ‖ ≤ α / 2 := by
    have hlt : dist η θ < δ := Metric.mem_ball.mp hη
    rw [dist_eq_norm] at hlt
    exact hlt.le.trans (min_le_right _ _)
  have hinner : ⟪η, x⟫_ℝ ≤ ⟪θ, x⟫_ℝ + (α / 2) * ‖x‖ := by
    have hsplit : ⟪η, x⟫_ℝ = ⟪θ, x⟫_ℝ + ⟪η - θ, x⟫_ℝ := by rw [inner_sub_left]; ring
    have hcs : ⟪η - θ, x⟫_ℝ ≤ ‖η - θ‖ * ‖x‖ := real_inner_le_norm _ _
    have hmul : ‖η - θ‖ * ‖x‖ ≤ (α / 2) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hη_dist (norm_nonneg x)
    linarith
  have hpow : ‖x‖ ^ k ≤ (c ^ k)⁻¹ * Real.exp ((α / 2) * ‖x‖) := by
    have h1 : c * ‖x‖ ≤ Real.exp (c * ‖x‖) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h2 : (c * ‖x‖) ^ k ≤ (Real.exp (c * ‖x‖)) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    rw [mul_pow, ← Real.exp_nat_mul] at h2
    have h3 : (k : ℝ) * (c * ‖x‖) ≤ (α / 2) * ‖x‖ := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
      dsimp only [c]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h4 : c ^ k * ‖x‖ ^ k ≤ Real.exp ((α / 2) * ‖x‖) :=
      h2.trans (Real.exp_le_exp.mpr h3)
    rwa [← le_inv_mul_iff₀ (pow_pos hc k)] at h4
  calc ‖x‖ ^ k * Real.exp ⟪η, x⟫_ℝ
      ≤ ((c ^ k)⁻¹ * Real.exp ((α / 2) * ‖x‖)) * Real.exp (⟪θ, x⟫_ℝ + (α / 2) * ‖x‖) :=
        mul_le_mul hpow (Real.exp_le_exp.mpr hinner) (Real.exp_pos _).le (by positivity)
    _ = (c ^ k)⁻¹ * Real.exp (⟪θ, x⟫_ℝ + α * ‖x‖) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ (c ^ k)⁻¹ * G x :=
        mul_le_mul_of_nonneg_left (hG_le x) (inv_nonneg.mpr (pow_pos hc k).le)

private lemma hasFDerivAt_exp_inner (x η : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun ζ ↦ Real.exp ⟪ζ, x⟫_ℝ) (Real.exp ⟪η, x⟫_ℝ • innerSL ℝ x) η := by
  have hlin : HasFDerivAt (fun ζ ↦ ⟪x, ζ⟫_ℝ) (innerSL ℝ x) η := (innerSL ℝ x).hasFDerivAt
  have hlin' : HasFDerivAt (fun ζ ↦ ⟪ζ, x⟫_ℝ) (innerSL ℝ x) η := by
    simpa only [real_inner_comm x] using hlin
  exact (Real.hasDerivAt_exp ⟪η, x⟫_ℝ).comp_hasFDerivAt η hlin'

private lemma integral_mvTilt_id_eq (η : EuclideanSpace ℝ (Fin d)) :
    ∫ x, x ∂mvTilt μ η =
      (∫ x, Real.exp ⟪η, x⟫_ℝ ∂μ)⁻¹ • ∫ x, Real.exp ⟪η, x⟫_ℝ • x ∂μ := by
  rw [mvTilt_def, integral_tilted]
  simp_rw [div_eq_inv_mul, mul_smul]
  exact integral_smul _ _

private lemma hasFDerivAt_integral_exp_inner (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    HasFDerivAt (fun η ↦ ∫ x, Real.exp ⟪η, x⟫_ℝ ∂μ)
      (innerSL ℝ (∫ x, Real.exp ⟪θ, x⟫_ℝ • x ∂μ)) θ := by
  obtain ⟨δ, hδ, _, B, hB_int, hB⟩ := exists_exp_norm_pow_dominator hθ 1
  have h_int_smul : Integrable (fun x ↦ Real.exp ⟪θ, x⟫_ℝ • x) μ := by
    refine hB_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, ← pow_one ‖x‖]
    exact hB x θ (Metric.mem_ball_self hδ)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun η x ↦ Real.exp ⟪η, x⟫_ℝ)
    (F' := fun η x ↦ Real.exp ⟪η, x⟫_ℝ • innerSL ℝ x)
    (Metric.ball_mem_nhds θ hδ)
    (Eventually.of_forall fun η ↦ by fun_prop)
    (mem_mvIntegrableExpSet_iff.mp (interior_subset hθ))
    (by fun_prop)
    (ae_of_all _ fun x η hη ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, innerSL_apply_norm,
        mul_comm, ← pow_one ‖x‖]
      exact hB x η hη)
    hB_int
    (ae_of_all _ fun x η _ ↦ hasFDerivAt_exp_inner x η)
  have hcomm : ∫ x, Real.exp ⟪θ, x⟫_ℝ • innerSL ℝ x ∂μ =
      innerSL ℝ (∫ x, Real.exp ⟪θ, x⟫_ℝ • x ∂μ) := by
    have hmap : (fun x ↦ Real.exp ⟪θ, x⟫_ℝ • innerSL ℝ x) =
        fun x ↦ (innerSL ℝ).toContinuousLinearMap (Real.exp ⟪θ, x⟫_ℝ • x) := by
      ext x v; simp
    rw [hmap]
    exact (innerSL ℝ).toContinuousLinearMap.integral_comp_comm h_int_smul
  rwa [hcomm] at hderiv

/-- **First Fréchet derivative of `mvCgf`**: at every `θ ∈ interior (mvIntegrableExpSet μ)`, the
Fréchet derivative of `mvCgf μ` is Riesz pairing `innerSL ℝ (∫ x, x ∂mvTilt μ θ)` with the
exponentially tilted mean vector. -/
theorem hasFDerivAt_mvCgf [NeZero μ] (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    HasFDerivAt (mvCgf μ) (innerSL ℝ (∫ x, x ∂mvTilt μ θ)) θ := by
  have hZ_pos : 0 < ∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ :=
    integral_exp_pos (mem_mvIntegrableExpSet_iff.mp (interior_subset hθ))
  have hcomp := (Real.hasDerivAt_log hZ_pos.ne').comp_hasFDerivAt θ
    (hasFDerivAt_integral_exp_inner hθ)
  have heq : (∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ)⁻¹ • innerSL ℝ (∫ x, Real.exp ⟪θ, x⟫_ℝ • x ∂μ) =
      innerSL ℝ (∫ x, x ∂mvTilt μ θ) := by
    rw [integral_mvTilt_id_eq, map_smul]
  rwa [heq] at hcomp

/-- `fderiv` form of `hasFDerivAt_mvCgf`. -/
theorem fderiv_mvCgf [NeZero μ] (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    fderiv ℝ (mvCgf μ) θ = innerSL ℝ (∫ x, x ∂mvTilt μ θ) :=
  (hasFDerivAt_mvCgf hθ).fderiv

private lemma hasFDerivAt_integral_exp_mul_coord (hθ : θ ∈ interior (mvIntegrableExpSet μ))
    (i : Fin d) :
    HasFDerivAt (fun η ↦ ∫ x, x i * Real.exp ⟪η, x⟫_ℝ ∂μ)
      (innerSL ℝ (∫ x, (x i * Real.exp ⟪θ, x⟫_ℝ) • x ∂μ)) θ := by
  obtain ⟨δ₁, hδ₁, _, B₁, hB₁_int, hB₁⟩ := exists_exp_norm_pow_dominator hθ 1
  obtain ⟨δ₂, hδ₂, _, B₂, hB₂_int, hB₂⟩ := exists_exp_norm_pow_dominator hθ 2
  have hxi_le (x : EuclideanSpace ℝ (Fin d)) : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have h_int_0 : Integrable (fun x ↦ x i * Real.exp ⟪θ, x⟫_ℝ) μ := by
    refine hB₁_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right (hxi_le x) (Real.exp_pos _).le).trans
      (by rw [← pow_one ‖x‖]; exact hB₁ x θ (Metric.mem_ball_self hδ₁))
  have h_int_smul : Integrable (fun x ↦ (x i * Real.exp ⟪θ, x⟫_ℝ) • x) μ := by
    refine hB₂_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle : |x i| * Real.exp ⟪θ, x⟫_ℝ * ‖x‖ ≤ ‖x‖ ^ 2 * Real.exp ⟪θ, x⟫_ℝ := by
      calc |x i| * Real.exp ⟪θ, x⟫_ℝ * ‖x‖
          = (|x i| * ‖x‖) * Real.exp ⟪θ, x⟫_ℝ := by ring
        _ ≤ (‖x‖ * ‖x‖) * Real.exp ⟪θ, x⟫_ℝ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hxi_le x) (norm_nonneg x))
            (Real.exp_pos _).le
        _ = ‖x‖ ^ 2 * Real.exp ⟪θ, x⟫_ℝ := by rw [sq]
    exact hle.trans (hB₂ x θ (Metric.mem_ball_self hδ₂))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun η x ↦ x i * Real.exp ⟪η, x⟫_ℝ)
    (F' := fun η x ↦ (x i * Real.exp ⟪η, x⟫_ℝ) • innerSL ℝ x)
    (Metric.ball_mem_nhds θ hδ₂)
    (Eventually.of_forall fun η ↦ by fun_prop)
    h_int_0
    (by fun_prop)
    (ae_of_all _ fun x η hη ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), innerSL_apply_norm]
      have hle : |x i| * Real.exp ⟪η, x⟫_ℝ * ‖x‖ ≤ ‖x‖ ^ 2 * Real.exp ⟪η, x⟫_ℝ := by
        calc |x i| * Real.exp ⟪η, x⟫_ℝ * ‖x‖
            = (|x i| * ‖x‖) * Real.exp ⟪η, x⟫_ℝ := by ring
          _ ≤ (‖x‖ * ‖x‖) * Real.exp ⟪η, x⟫_ℝ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hxi_le x) (norm_nonneg x))
              (Real.exp_pos _).le
          _ = ‖x‖ ^ 2 * Real.exp ⟪η, x⟫_ℝ := by rw [sq]
      exact hle.trans (hB₂ x η hη))
    hB₂_int
    (ae_of_all _ fun x η _ ↦ by
      simpa only [smul_smul] using (hasFDerivAt_exp_inner x η).const_mul (x i))
  have hcomm : ∫ x, (x i * Real.exp ⟪θ, x⟫_ℝ) • innerSL ℝ x ∂μ =
      innerSL ℝ (∫ x, (x i * Real.exp ⟪θ, x⟫_ℝ) • x ∂μ) := by
    have hmap : (fun x ↦ (x i * Real.exp ⟪θ, x⟫_ℝ) • innerSL ℝ x) =
        fun x ↦ (innerSL ℝ).toContinuousLinearMap ((x i * Real.exp ⟪θ, x⟫_ℝ) • x) := by
      ext x v; simp
    rw [hmap]
    exact (innerSL ℝ).toContinuousLinearMap.integral_comp_comm h_int_smul
  rwa [hcomm] at hderiv

/-- **Fréchet derivative of the exponential-family mean-value map**: at every
`θ ∈ interior (mvIntegrableExpSet μ)`, the Fréchet derivative of `η ↦ ∫ x, x ∂mvTilt μ η` is the
tilted covariance operator `Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ))`. -/
theorem hasFDerivAt_integral_mvTilt [NeZero μ] (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    HasFDerivAt (fun η ↦ ∫ x, x ∂mvTilt μ η)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ))) θ := by
  have hθ_mem : θ ∈ mvIntegrableExpSet μ := interior_subset hθ
  have : IsProbabilityMeasure (mvTilt μ θ) := isProbabilityMeasure_mvTilt hθ_mem
  have hZ_pos : 0 < ∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ :=
    integral_exp_pos (mem_mvIntegrableExpSet_iff.mp hθ_mem)
  let Z : EuclideanSpace ℝ (Fin d) → ℝ := fun η ↦ ∫ x, Real.exp ⟪η, x⟫_ℝ ∂μ
  let M : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun η ↦ ∫ x, Real.exp ⟪η, x⟫_ℝ • x ∂μ
  let N : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i η ↦ ∫ x, x i * Real.exp ⟪η, x⟫_ℝ ∂μ
  let C : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ))
  have hZ_inv : HasFDerivAt ((fun y : ℝ ↦ y⁻¹) ∘ Z)
      (-((Z θ) ^ 2)⁻¹ • innerSL ℝ (M θ)) θ :=
    (hasDerivAt_inv hZ_pos.ne').comp_hasFDerivAt θ (hasFDerivAt_integral_exp_inner hθ)
  have hLp2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (mvTilt μ θ) :=
    memLp_id_mvTilt_of_mem_interior hθ 2
  have hcoord_Lp (k : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) 2 (mvTilt μ θ) := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hLp2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  obtain ⟨δ₂, hδ₂, hsub₂, B₂, hB₂_int, hB₂⟩ := exists_exp_norm_pow_dominator hθ 2
  have hq_coord (i : Fin d) :
      HasFDerivAt (fun η ↦ (Z η)⁻¹ * N i η) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp C) θ := by
    have hprod : HasFDerivAt (fun η ↦ (Z η)⁻¹ * N i η)
        ((Z θ)⁻¹ • innerSL ℝ (∫ x, (x i * Real.exp ⟪θ, x⟫_ℝ) • x ∂μ) +
          N i θ • (-((Z θ) ^ 2)⁻¹ • innerSL ℝ (M θ))) θ :=
      hZ_inv.mul (hasFDerivAt_integral_exp_mul_coord hθ i)
    convert hprod using 1
    let W : EuclideanSpace ℝ (Fin d) := ∫ x, (x i * Real.exp ⟪θ, x⟫_ℝ) • x ∂μ
    have h_int_smul : Integrable (fun x ↦ (x i * Real.exp ⟪θ, x⟫_ℝ) • x) μ := by
      refine hB₂_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hxi_le : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hle : |x i| * Real.exp ⟪θ, x⟫_ℝ * ‖x‖ ≤ ‖x‖ ^ 2 * Real.exp ⟪θ, x⟫_ℝ := by
        calc |x i| * Real.exp ⟪θ, x⟫_ℝ * ‖x‖
            = (|x i| * ‖x‖) * Real.exp ⟪θ, x⟫_ℝ := by ring
          _ ≤ (‖x‖ * ‖x‖) * Real.exp ⟪θ, x⟫_ℝ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxi_le (norm_nonneg x))
              (Real.exp_pos _).le
          _ = ‖x‖ ^ 2 * Real.exp ⟪θ, x⟫_ℝ := by rw [sq]
      exact hle.trans (hB₂ x θ (Metric.mem_ball_self hδ₂))
    have hm_coord (k : Fin d) : (Z θ)⁻¹ * (M θ k) = ∫ x, x k ∂(mvTilt μ θ) := by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
        (integrable_id_mvTilt_of_mem_interior hθ)
      have hproj' : ∫ x, x k ∂(mvTilt μ θ) = (∫ x, x ∂(mvTilt μ θ)) k := by
        simpa only [EuclideanSpace.coe_proj, id_eq] using hproj
      rw [hproj', integral_mvTilt_id_eq]; rfl
    have hNi : (Z θ)⁻¹ * N i θ = ∫ x, x i ∂(mvTilt μ θ) := by
      rw [mvTilt_def, integral_tilted]
      simp_rw [smul_eq_mul, div_eq_inv_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    have hW_coord (j : Fin d) :
        (Z θ)⁻¹ * (W j) = ∫ x, x i * x j ∂(mvTilt μ θ) := by
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm h_int_smul
      have hproj' : W j = ∫ x, x i * Real.exp ⟪θ, x⟫_ℝ * x j ∂μ := by
        simpa only [W, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] using hproj.symm
      rw [hproj', mvTilt_def, integral_tilted]
      simp_rw [smul_eq_mul, div_eq_inv_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    ext v
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ)) v) i =
      (Z θ)⁻¹ * ⟪W, v⟫_ℝ + N i θ * (-((Z θ) ^ 2)⁻¹ * ⟪M θ, v⟫_ℝ)
    rw [Matrix.toEuclideanCLM_apply_apply]
    have hWv : (Z θ)⁻¹ * ⟪W, v⟫_ℝ =
        ∑ j : Fin d, (∫ x, x i * x j ∂(mvTilt μ θ)) * v j := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [← hW_coord j]; ring
    have hMv : N i θ * (-((Z θ) ^ 2)⁻¹ * ⟪M θ, v⟫_ℝ) =
        -∑ j : Fin d, ((∫ x, x i ∂(mvTilt μ θ)) * (∫ x, x j ∂(mvTilt μ θ))) * v j := by
      have hrew : N i θ * (-((Z θ) ^ 2)⁻¹ * ⟪M θ, v⟫_ℝ) =
          -(((Z θ)⁻¹ * N i θ) * ((Z θ)⁻¹ * ⟪M θ, v⟫_ℝ)) := by ring
      rw [hrew, hNi, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [← hm_coord j]; ring
    rw [hWv, hMv, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TauCeti.covMatrix_apply, covariance_eq_sub (hcoord_Lp i) (hcoord_Lp j)]
    simp only [Pi.mul_apply]; ring
  have hpi : HasFDerivAt (fun η i ↦ (Z η)⁻¹ * N i η)
      (ContinuousLinearMap.pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp C) θ :=
    hasFDerivAt_pi.mpr hq_coord
  have hequiv :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpi
  have hclm : (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp C) = C := by
    ext v i; rfl
  rw [hclm] at hequiv
  refine hequiv.congr_of_eventuallyEq ?_
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds θ hδ₂) fun η hη ↦ ?_
  ext i
  change (∫ x, x ∂mvTilt μ η) i = (Z η)⁻¹ * N i η
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (integrable_id_mvTilt_of_mem_interior (hsub₂ hη))
  have hproj' : (∫ x, x ∂mvTilt μ η) i = ∫ x, x i ∂mvTilt μ η := by
    simpa only [EuclideanSpace.coe_proj, id_eq] using hproj.symm
  rw [hproj', mvTilt_def, integral_tilted]
  simp_rw [smul_eq_mul, div_eq_inv_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- `fderiv` form of `hasFDerivAt_integral_mvTilt`. -/
theorem fderiv_integral_mvTilt [NeZero μ] (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    fderiv ℝ (fun η ↦ ∫ x, x ∂mvTilt μ η) θ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ)) :=
  (hasFDerivAt_integral_mvTilt hθ).fderiv

/-- The tilted covariance matrix `η ↦ TauCeti.covMatrix (mvTilt μ η)` is continuous on
`interior (mvIntegrableExpSet μ)`. -/
theorem continuousOn_covMatrix_mvTilt [NeZero μ] :
    ContinuousOn (fun η ↦ TauCeti.covMatrix (mvTilt μ η)) (interior (mvIntegrableExpSet μ)) := by
  intro θ hθ
  refine ContinuousAt.continuousWithinAt ?_
  change ContinuousAt (fun η (i j : Fin d) ↦ TauCeti.covMatrix (mvTilt μ η) i j) θ
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro j
  obtain ⟨δ, hδ, hsub, B₂, hB₂_int, hB₂⟩ := exists_exp_norm_pow_dominator hθ 2
  have hZ_cont : ContinuousAt (fun η ↦ ∫ x, Real.exp ⟪η, x⟫_ℝ ∂μ) θ :=
    (hasFDerivAt_integral_exp_inner hθ).continuousAt
  have hZ_pos : 0 < ∫ x, Real.exp ⟪θ, x⟫_ℝ ∂μ :=
    integral_exp_pos (mem_mvIntegrableExpSet_iff.mp (interior_subset hθ))
  have hprod_cont : ContinuousAt (fun η ↦ ∫ x, Real.exp ⟪η, x⟫_ℝ * (x i * x j) ∂μ) θ := by
    refine continuousAt_of_dominated
      (Eventually.of_forall fun η ↦ by fun_prop)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds θ hδ) fun η hη ↦ ae_of_all _ fun x ↦ ?_)
      hB₂_int
      (ae_of_all _ fun x ↦ by fun_prop)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
    have hxi : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hxj : |x j| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hij : |x i| * |x j| ≤ ‖x‖ ^ 2 := by
      rw [sq]; exact mul_le_mul hxi hxj (abs_nonneg _) (norm_nonneg x)
    exact (mul_le_mul_of_nonneg_left hij (Real.exp_pos _).le).trans
      (by rw [mul_comm]; exact hB₂ x η hη)
  have hm_cont (k : Fin d) : ContinuousAt (fun η ↦ ∫ x, x k ∂mvTilt μ η) θ := by
    have heq : ∀ᶠ η in 𝓝 θ, ∫ x, x k ∂mvTilt μ η = (∫ x, x ∂mvTilt μ η) k := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds θ hδ) fun η hη ↦ ?_
      simpa only [EuclideanSpace.coe_proj, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm
          (integrable_id_mvTilt_of_mem_interior (hsub hη))
    exact ContinuousAt.congr
      (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).comp
        (hasFDerivAt_integral_mvTilt hθ).continuousAt)
      (EventuallyEq.symm heq)
  have hcov_eq : ∀ᶠ η in 𝓝 θ, TauCeti.covMatrix (mvTilt μ η) i j =
      (∫ x, Real.exp ⟪η, x⟫_ℝ ∂μ)⁻¹ * (∫ x, Real.exp ⟪η, x⟫_ℝ * (x i * x j) ∂μ) -
        (∫ x, x i ∂mvTilt μ η) * (∫ x, x j ∂mvTilt μ η) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds θ hδ) fun η hη ↦ ?_
    have hη_int : η ∈ interior (mvIntegrableExpSet μ) := hsub hη
    have : IsProbabilityMeasure (mvTilt μ η) :=
      isProbabilityMeasure_mvTilt (interior_subset hη_int)
    have hLp2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 (mvTilt μ η) :=
      memLp_id_mvTilt_of_mem_interior hη_int 2
    have hc (k : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) 2 (mvTilt μ η) := by
      simpa only [id_eq, EuclideanSpace.coe_proj] using
        hLp2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
    rw [TauCeti.covMatrix_apply, covariance_eq_sub (hc i) (hc j)]
    congr 1
    simp only [Pi.mul_apply, mvTilt_def, integral_tilted, smul_eq_mul, div_eq_inv_mul, mul_assoc]
    exact integral_const_mul _ _
  exact ContinuousAt.congr
    (((hZ_cont.inv₀ hZ_pos.ne').mul hprod_cont).sub ((hm_cont i).mul (hm_cont j)))
    (EventuallyEq.symm hcov_eq)

/-- Strict Fréchet derivative of the exponential-family mean-value map at
`θ ∈ interior (mvIntegrableExpSet μ)`. -/
theorem hasStrictFDerivAt_integral_mvTilt [NeZero μ] (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    HasStrictFDerivAt (fun η ↦ ∫ x, x ∂mvTilt μ η)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ))) θ := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.eventually_of_mem (isOpen_interior.mem_nhds hθ) fun η hη ↦
      hasFDerivAt_integral_mvTilt hη) ?_
  exact Matrix.continuous_toEuclideanCLM.continuousAt.comp
    (continuousOn_covMatrix_mvTilt.continuousAt (isOpen_interior.mem_nhds hθ))

/-- The exponential-family mean-value map `η ↦ ∫ x, x ∂mvTilt μ η` is `C¹` on
`interior (mvIntegrableExpSet μ)`. -/
theorem contDiffOn_integral_mvTilt [NeZero μ] :
    ContDiffOn ℝ 1 (fun η ↦ ∫ x, x ∂mvTilt μ η) (interior (mvIntegrableExpSet μ)) := by
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun η hη ↦ (hasFDerivAt_integral_mvTilt hη).differentiableAt.differentiableWithinAt)
    (fun hω ↦ by simp at hω) ?_
  rw [contDiffOn_zero]
  refine ContinuousOn.congr
    (Matrix.continuous_toEuclideanCLM.comp_continuousOn continuousOn_covMatrix_mvTilt)
    fun η hη ↦ ?_
  rw [fderivWithin_of_isOpen isOpen_interior hη, fderiv_integral_mvTilt hη]
  rfl

/-- The multivariate cumulant-generating function `mvCgf μ` is `C²` on
`interior (mvIntegrableExpSet μ)`. -/
theorem contDiffOn_mvCgf_two [NeZero μ] :
    ContDiffOn ℝ 2 (mvCgf μ) (interior (mvIntegrableExpSet μ)) := by
  change ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (mvCgf μ) (interior (mvIntegrableExpSet μ))
  refine contDiffOn_succ_of_fderivWithin (n := 1)
    (fun η hη ↦ (hasFDerivAt_mvCgf hη).differentiableAt.differentiableWithinAt)
    (fun hω ↦ by simp at hω) ?_
  refine ContDiffOn.congr
    ((innerSL ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn contDiffOn_integral_mvTilt)
    fun η hη ↦ ?_
  rw [fderivWithin_of_isOpen isOpen_interior hη, fderiv_mvCgf hη]
  rfl

end Calculus

/-! ### 3. Covariance Positivity, Strict Monotonicity, Open Image, and Inverse Function Theorem -/

section Diffeomorphism

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {U : Set (EuclideanSpace ℝ (Fin d))} {θ θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}

private lemma posDef_covMatrix_iff_forall_ne_zero {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν]
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν) :
    (TauCeti.covMatrix ν).PosDef ↔
      ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ¬∃ c : ℝ, ∀ᵐ x ∂ν, ⟪v, x⟫_ℝ = c := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ v hv ⟨c, hc⟩ ↦ ?_,
    fun h ↦ ⟨TauCeti.isHermitian_covMatrix ν, fun w hw ↦ ?_⟩⟩
  · have hw : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
    have hq_pos : 0 < ⟪v, (TauCeti.covMatrix ν).toEuclideanLin v⟫_ℝ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct_comm] using hpos hw
    have hvar0 : Var[fun _ : EuclideanSpace ℝ (Fin d) ↦ c; ν] = 0 := by
      simp [variance_eq_integral aemeasurable_const]
    rw [← TauCeti.covarianceBilin_eq_covMatrix ν hν v v, covarianceBilin_self hν v,
      variance_congr hc, hvar0] at hq_pos
    exact lt_irrefl 0 hq_pos
  · let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    have hv : v ≠ 0 := fun h0 ↦ hw (by simpa [v] using congrArg WithLp.ofLp h0)
    have hvar_nonneg : 0 ≤ Var[fun x ↦ ⟪v, x⟫_ℝ; ν] := variance_nonneg _ _
    have hvar_ne : Var[fun x ↦ ⟪v, x⟫_ℝ; ν] ≠ 0 := by
      intro hzero
      have hLp_v : MemLp (fun x ↦ ⟪v, x⟫_ℝ) 2 ν := (innerSL ℝ v).comp_memLp' hν
      exact h v hv ⟨∫ x, ⟪v, x⟫_ℝ ∂ν, ae_eq_integral_of_variance_eq_zero hLp_v hzero⟩
    have hvar_pos : 0 < ⟪v, (TauCeti.covMatrix ν).toEuclideanLin v⟫_ℝ := by
      rw [← TauCeti.covarianceBilin_eq_covMatrix ν hν v v, covarianceBilin_self hν v]
      exact lt_of_le_of_ne hvar_nonneg hvar_ne.symm
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      dotProduct_comm] using hvar_pos

private lemma inner_toEuclideanLin_covMatrix_pos {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hpos : (TauCeti.covMatrix ν).PosDef) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < ⟪v, (TauCeti.covMatrix ν).toEuclideanLin v⟫_ℝ := by
  have hw : v.ofLp ≠ 0 := fun h0 ↦ hv (WithLp.ofLp_injective 2 h0)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    dotProduct_comm] using hpos.dotProduct_mulVec_pos hw

private lemma posDef_covMatrix_mvTilt_of_posDef [NeZero μ]
    (hθ₁ : θ₁ ∈ interior (mvIntegrableExpSet μ))
    (hθ₂ : θ₂ ∈ interior (mvIntegrableExpSet μ))
    (h : (TauCeti.covMatrix (mvTilt μ θ₁)).PosDef) :
    (TauCeti.covMatrix (mvTilt μ θ₂)).PosDef := by
  have : IsProbabilityMeasure (mvTilt μ θ₁) := isProbabilityMeasure_mvTilt (interior_subset hθ₁)
  have : IsProbabilityMeasure (mvTilt μ θ₂) := isProbabilityMeasure_mvTilt (interior_subset hθ₂)
  rw [posDef_covMatrix_iff_forall_ne_zero (memLp_id_mvTilt_of_mem_interior hθ₁ 2)] at h
  rw [posDef_covMatrix_iff_forall_ne_zero (memLp_id_mvTilt_of_mem_interior hθ₂ 2)]
  intro v hv ⟨c, hc⟩
  exact h v hv ⟨c, (mvTilt_absolutelyContinuous θ₁ (interior_subset hθ₂)).ae_le hc⟩

/-- Positive definiteness of `TauCeti.covMatrix (mvTilt μ θ)` is invariant across all interior
natural parameters `θ ∈ interior (mvIntegrableExpSet μ)`. -/
theorem posDef_covMatrix_mvTilt_iff [NeZero μ]
    (hθ₁ : θ₁ ∈ interior (mvIntegrableExpSet μ))
    (hθ₂ : θ₂ ∈ interior (mvIntegrableExpSet μ)) :
    (TauCeti.covMatrix (mvTilt μ θ₁)).PosDef ↔ (TauCeti.covMatrix (mvTilt μ θ₂)).PosDef :=
  ⟨posDef_covMatrix_mvTilt_of_posDef hθ₁ hθ₂, posDef_covMatrix_mvTilt_of_posDef hθ₂ hθ₁⟩

/-- When `μ` is a probability measure with `0 ∈ interior (mvIntegrableExpSet μ)`, positive
definiteness of `TauCeti.covMatrix (mvTilt μ θ)` is equivalent to `(TauCeti.covMatrix μ).PosDef`. -/
theorem posDef_covMatrix_mvTilt_iff_base [IsProbabilityMeasure μ]
    (h0 : 0 ∈ interior (mvIntegrableExpSet μ))
    (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    (TauCeti.covMatrix (mvTilt μ θ)).PosDef ↔ (TauCeti.covMatrix μ).PosDef := by
  simpa only [mvTilt_zero] using posDef_covMatrix_mvTilt_iff hθ h0

private lemma hasDerivAt_segment (a b : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s • (b - a)) (b - a) t := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • (b - a)) ((1 : ℝ) • (b - a)) t :=
    (hasDerivAt_id' t).smul_const (b - a)
  rw [one_smul] at hsmul
  exact hsmul.const_add a

private lemma segment_mem_of_convex (hU_conv : Convex ℝ U) (ha : θ₁ ∈ U) (hb : θ₂ ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : θ₁ + t • (θ₂ - θ₁) ∈ U := by
  have hcomb : (1 - t) • θ₁ + t • θ₂ ∈ U :=
    hU_conv ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have heq : θ₁ + t • (θ₂ - θ₁) = (1 - t) • θ₁ + t • θ₂ := by module
  rwa [heq]

/-- **Strict monotonicity of the exponential-family mean-value map** on any convex subset
`U ⊆ interior (mvIntegrableExpSet μ)` with positive-definite tilted covariance matrices. -/
theorem inner_sub_integral_mvTilt_pos [NeZero μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_conv : Convex ℝ U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef)
    (hθ₁ : θ₁ ∈ U) (hθ₂ : θ₂ ∈ U) (hne : θ₁ ≠ θ₂) :
    0 < ⟪θ₁ - θ₂, (∫ x, x ∂mvTilt μ θ₁) - ∫ x, x ∂mvTilt μ θ₂⟫_ℝ := by
  let v : EuclideanSpace ℝ (Fin d) := θ₁ - θ₂
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ θ₂ + t • (θ₁ - θ₂)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    segment_mem_of_convex hU_conv hθ₂ hθ₁ ht
  let φ : ℝ → ℝ := fun t ↦ ⟪v, ∫ x, x ∂mvTilt μ (γ t)⟫_ℝ
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪v, (TauCeti.covMatrix (mvTilt μ (γ t))).toEuclideanLin v⟫_ℝ t := by
    intro t ht
    have hm_deriv : HasDerivAt (fun s ↦ ∫ x, x ∂mvTilt μ (γ s))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ (γ t))) v) t :=
      (hasFDerivAt_integral_mvTilt (hU_sub (hγ_mem t ht))).comp_hasDerivAt t
        (hasDerivAt_segment θ₂ θ₁ t)
    have hcomp := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hm_deriv
    rw [innerSL_apply_apply, Matrix.toEuclideanCLM_apply] at hcomp
    exact hcomp
  have hφ_cont : ContinuousOn φ (Icc 0 1) := fun t ht ↦
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ ⟪v, (TauCeti.covMatrix (mvTilt μ (γ t))).toEuclideanLin v⟫_ℝ) zero_lt_one hφ_cont
    fun t ht ↦ hφ_deriv t (Ioo_subset_Icc_self ht)
  have hc_pos : 0 < ⟪v, (TauCeti.covMatrix (mvTilt μ (γ c))).toEuclideanLin v⟫_ℝ :=
    inner_toEuclideanLin_covMatrix_pos (hpos (γ c) (hγ_mem c (Ioo_subset_Icc_self hc))) hv
  have hγ0 : γ 0 = θ₂ := by simp [γ]
  have hγ1 : γ 1 = θ₁ := by simp [γ]
  have hdiff : φ 1 - φ 0 = ⟪θ₁ - θ₂, (∫ x, x ∂mvTilt μ θ₁) - ∫ x, x ∂mvTilt μ θ₂⟫_ℝ := by
    dsimp only [φ]
    rw [hγ1, hγ0, ← inner_sub_right]
  rw [sub_zero, div_one] at hslope
  linarith

/-- **Strict convexity of `mvCgf μ`** on any convex subset `U ⊆ interior (mvIntegrableExpSet μ)`
with positive-definite tilted covariance matrices. -/
theorem strictConvexOn_mvCgf [NeZero μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_conv : Convex ℝ U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef) :
    StrictConvexOn ℝ U (mvCgf μ) := by
  refine ⟨hU_conv, fun θ₁ hθ₁ θ₂ hθ₂ hne a b ha hb hab ↦ ?_⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ θ₁ + t • (θ₂ - θ₁)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦
    segment_mem_of_convex hU_conv hθ₁ hθ₂ ht
  let g : ℝ → ℝ := fun t ↦ mvCgf μ (γ t)
  let g' : ℝ → ℝ := fun t ↦ ⟪∫ x, x ∂mvTilt μ (γ t), θ₂ - θ₁⟫_ℝ
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦
    (hasFDerivAt_mvCgf (hU_sub (hγ_mem t ht))).comp_hasDerivAt t (hasDerivAt_segment θ₁ θ₂ t)
  have hg'_strictMono : StrictMonoOn g' (Icc 0 1) := by
    intro s hs t ht hst
    have hγ_diff : γ t - γ s = (t - s) • (θ₂ - θ₁) := by dsimp only [γ]; module
    have hγ_ne : γ t ≠ γ s := by
      intro heq
      have hsub_eq : (t - s) • (θ₂ - θ₁) = 0 := by rw [← hγ_diff, sub_eq_zero.mpr heq]
      rcases smul_eq_zero.mp hsub_eq with hts | hθ_eq
      · linarith
      · exact hne (sub_eq_zero.mp hθ_eq).symm
    have hpos_inner := inner_sub_integral_mvTilt_pos hU_sub hU_conv hpos
      (hγ_mem t ht) (hγ_mem s hs) hγ_ne
    rw [hγ_diff, inner_smul_left, RCLike.conj_to_real] at hpos_inner
    have hpos' : 0 < ⟪θ₂ - θ₁, (∫ x, x ∂mvTilt μ (γ t)) - ∫ x, x ∂mvTilt μ (γ s)⟫_ℝ :=
      pos_of_mul_pos_right hpos_inner (sub_pos.mpr hst).le
    rw [real_inner_comm, inner_sub_left] at hpos'
    dsimp only [g']
    linarith
  have hderiv_mono : StrictMonoOn (deriv g) (interior (Icc 0 1)) := by
    intro s hs t ht hst
    rw [(hg_deriv s (interior_subset hs)).deriv, (hg_deriv t (interior_subset ht)).deriv]
    exact hg'_strictMono (interior_subset hs) (interior_subset ht) hst
  have hg_sc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) g :=
    hderiv_mono.strictConvexOn_of_deriv (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
  have hb_lt : b < 1 := by linarith
  have h1 : g (a * 0 + b * 1) < a * g 0 + b * g 1 :=
    hg_sc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one ha hb hab
  have hγ0 : γ 0 = θ₁ := by simp [γ]
  have hγ1 : γ 1 = θ₂ := by simp [γ]
  have hγb : γ (a * 0 + b * 1) = a • θ₁ + b • θ₂ := by
    dsimp only [γ]
    rw [mul_zero, zero_add, mul_one]
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    module
  dsimp only [g] at h1
  rwa [hγb, hγ0, hγ1] at h1

/-- **Global injectivity of the exponential-family mean-value map** on any convex subset
`U ⊆ interior (mvIntegrableExpSet μ)` with positive-definite tilted covariance matrices. -/
theorem injOn_integral_mvTilt [NeZero μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_conv : Convex ℝ U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef) :
    Set.InjOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  dsimp only at heq
  by_contra hne
  have hlt := inner_sub_integral_mvTilt_pos hU_sub hU_conv hpos hθ₁ hθ₂ hne
  rw [heq, sub_self, inner_zero_right] at hlt
  exact lt_irrefl 0 hlt

/-- **Openness of the mean-value image** `(fun η ↦ ∫ x, x ∂mvTilt μ η) '' U` for every open subset
`U ⊆ interior (mvIntegrableExpSet μ)` with positive-definite tilted covariance matrices. -/
theorem isOpen_image_integral_mvTilt [NeZero μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_open : IsOpen U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef) :
    IsOpen ((fun η ↦ ∫ x, x ∂mvTilt μ η) '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨θ, hθ, rfl⟩
  let A : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix (mvTilt μ θ)
  have hdet : A.det ≠ 0 := (hpos θ hθ).det_pos.ne'
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := A.toEuclideanCLE hdet
  have hf : HasStrictFDerivAt (fun η ↦ ∫ x, x ∂mvTilt μ η)
      (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) θ := by
    rw [Matrix.coe_toEuclideanCLE A hdet]
    exact hasStrictFDerivAt_integral_mvTilt (hU_sub hθ)
  rw [← hf.map_nhds_eq_of_equiv]
  exact Filter.image_mem_map (hU_open.mem_nhds hθ)

/-- **Inverse function theorem (strict Fréchet derivative)** for the inverse mean-value map
`Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U` on an open convex parameter domain `U`. -/
theorem hasStrictFDerivAt_invFunOn_integral_mvTilt [NeZero μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef) (hθ : θ ∈ U) :
    HasStrictFDerivAt (Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ))⁻¹)
      (∫ x, x ∂mvTilt μ θ) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun η ↦ ∫ x, x ∂mvTilt μ η
  let A : Matrix (Fin d) (Fin d) ℝ := TauCeti.covMatrix (mvTilt μ θ)
  have hdet : A.det ≠ 0 := (hpos θ hθ).det_pos.ne'
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := A.toEuclideanCLE hdet
  have hf : HasStrictFDerivAt f
      (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) θ := by
    rw [Matrix.coe_toEuclideanCLE A hdet]
    exact hasStrictFDerivAt_integral_mvTilt (hU_sub hθ)
  have hinj : Set.InjOn f U := injOn_integral_mvTilt hU_sub hU_conv hpos
  have hleft : ∀ᶠ η in 𝓝 θ, Function.invFunOn f U (f η) = η := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hθ) fun η hη ↦ ?_
    obtain ⟨hmem, hfeq⟩ := Function.invFunOn_pos (f := f) (s := U) ⟨η, hη, rfl⟩
    exact hinj hmem hη hfeq
  have hsymm : (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    change (A.toEuclideanCLE hdet).symm y = Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ y
    rw [Matrix.toEuclideanCLE_symm_apply, Matrix.toEuclideanCLM_apply]
  simpa only [hsymm] using hf.to_local_left_inverse hleft

/-- **Inverse function theorem (`HasFDerivAt` form)** for the inverse mean-value map
`Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U` on an open convex parameter domain `U`. -/
theorem hasFDerivAt_invFunOn_integral_mvTilt [NeZero μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef) (hθ : θ ∈ U) :
    HasFDerivAt (Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ))⁻¹)
      (∫ x, x ∂mvTilt μ θ) :=
  (hasStrictFDerivAt_invFunOn_integral_mvTilt hU_sub hU_open hU_conv hpos hθ).hasFDerivAt

end Diffeomorphism

/-! ### 4. KL Divergence Legendre Identity and Gradient in the Mean Parameterization -/

section KLDivergence

variable {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
  {U : Set (EuclideanSpace ℝ (Fin d))} {θ : EuclideanSpace ℝ (Fin d)}

/-- For a probability measure `μ` and `θ ∈ interior (mvIntegrableExpSet μ)`, the real-valued
Kullback–Leibler divergence `(InformationTheory.klDiv (mvTilt μ θ) μ).toReal` equals
`⟪θ, ∫ x, x ∂mvTilt μ θ⟫_ℝ - mvCgf μ θ`. -/
theorem toReal_klDiv_mvTilt [IsProbabilityMeasure μ] (hθ : θ ∈ interior (mvIntegrableExpSet μ)) :
    (InformationTheory.klDiv (mvTilt μ θ) μ).toReal =
      ⟪θ, ∫ x, x ∂mvTilt μ θ⟫_ℝ - mvCgf μ θ := by
  have hθ_mem : θ ∈ mvIntegrableExpSet μ := interior_subset hθ
  have hint : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (mvTilt μ θ) := integrable_id_mvTilt_of_mem_interior hθ
  rw [TauCeti.Probability.klDiv_mvTilt_eq_ofReal hθ_mem hint]
  have : IsProbabilityMeasure (mvTilt μ θ) := isProbabilityMeasure_mvTilt hθ_mem
  have h0_mem : θ + (-θ) ∈ mvIntegrableExpSet μ := by
    rw [add_neg_cancel]; exact zero_mem_mvIntegrableExpSet μ
  have hjensen := inner_integral_le_mvCgf hint
    ((mem_mvIntegrableExpSet_mvTilt_iff hθ_mem).mpr h0_mem)
  rw [mvCgf_mvTilt hθ_mem h0_mem, add_neg_cancel, mvCgf_zero, zero_sub, inner_neg_left] at hjensen
  exact ENNReal.toReal_ofReal (by linarith)

/-- **Fréchet gradient of relative entropy in the mean parameterization**: on the open image of an
open convex natural-parameter domain `U ⊆ interior (mvIntegrableExpSet μ)` with positive-definite
tilted covariance matrices, differentiating `m ↦ (klDiv (mvTilt μ (invMean m)) μ).toReal` at
`m₀ = ∫ x, x ∂mvTilt μ θ` yields `innerSL ℝ θ`. -/
theorem hasFDerivAt_toReal_klDiv_mvTilt [IsProbabilityMeasure μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef) (hθ : θ ∈ U) :
    HasFDerivAt
      (fun m ↦ (InformationTheory.klDiv
        (mvTilt μ (Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U m)) μ).toReal)
      (innerSL ℝ θ) (∫ x, x ∂mvTilt μ θ) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun η ↦ ∫ x, x ∂mvTilt μ η
  let invMean : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Function.invFunOn f U
  let m₀ : EuclideanSpace ℝ (Fin d) := f θ
  have hinj : Set.InjOn f U := injOn_integral_mvTilt hU_sub hU_conv hpos
  have hinv_m₀ : invMean m₀ = θ := by
    obtain ⟨hmem, hfeq⟩ := Function.invFunOn_pos (f := f) (s := U) ⟨θ, hθ, rfl⟩
    exact hinj hmem hθ hfeq
  have hV_nhds : f '' U ∈ 𝓝 m₀ :=
    (isOpen_image_integral_mvTilt hU_sub hU_open hpos).mem_nhds (mem_image_of_mem f hθ)
  have heq : (fun m ↦ (InformationTheory.klDiv (mvTilt μ (invMean m)) μ).toReal) =ᶠ[𝓝 m₀]
      fun m ↦ ⟪invMean m, m⟫_ℝ - mvCgf μ (invMean m) := by
    refine Filter.eventually_of_mem hV_nhds fun m hm ↦ ?_
    dsimp only
    obtain ⟨hmem_U, hfm⟩ := Function.invFunOn_pos (f := f) (s := U) hm
    rw [toReal_klDiv_mvTilt (hU_sub hmem_U)]
    change ⟪invMean m, f (invMean m)⟫_ℝ - mvCgf μ (invMean m) = _
    rw [hfm]
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.covMatrix (mvTilt μ θ))⁻¹
  have h_inv : HasFDerivAt invMean L m₀ :=
    hasFDerivAt_invFunOn_integral_mvTilt hU_sub hU_open hU_conv hpos hθ
  have h_inner : HasFDerivAt (fun m ↦ ⟪invMean m, m⟫_ℝ)
      ((fderivInnerCLM ℝ (invMean m₀, m₀)).comp (L.prod (ContinuousLinearMap.id ℝ _))) m₀ :=
    h_inv.inner ℝ (hasFDerivAt_id m₀)
  have h_cgf : HasFDerivAt (fun m ↦ mvCgf μ (invMean m)) ((innerSL ℝ m₀).comp L) m₀ := by
    have hcgf_θ : HasFDerivAt (mvCgf μ) (innerSL ℝ m₀) (invMean m₀) := by
      rw [hinv_m₀]; exact hasFDerivAt_mvCgf (hU_sub hθ)
    exact hcgf_θ.comp m₀ h_inv
  have h_diff := h_inner.sub h_cgf
  have hL_cancel :
      (fderivInnerCLM ℝ (invMean m₀, m₀)).comp (L.prod (ContinuousLinearMap.id ℝ _)) -
        (innerSL ℝ m₀).comp L = innerSL ℝ θ := by
    ext v
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, hinv_m₀, real_inner_comm m₀ (L v)]
    ring
  rw [hL_cancel] at h_diff
  exact h_diff.congr_of_eventuallyEq heq

/-- `fderiv` form of `hasFDerivAt_toReal_klDiv_mvTilt`. -/
theorem fderiv_toReal_klDiv_mvTilt [IsProbabilityMeasure μ]
    (hU_sub : U ⊆ interior (mvIntegrableExpSet μ)) (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hpos : ∀ η ∈ U, (TauCeti.covMatrix (mvTilt μ η)).PosDef) (hθ : θ ∈ U) :
    fderiv ℝ
      (fun m ↦ (InformationTheory.klDiv
        (mvTilt μ (Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt μ η) U m)) μ).toReal)
      (∫ x, x ∂mvTilt μ θ) = innerSL ℝ θ :=
  (hasFDerivAt_toReal_klDiv_mvTilt hU_sub hU_open hU_conv hpos hθ).fderiv

end KLDivergence

/-! ### 5. Explicit Multivariate Gaussian Benchmark -/

section GaussianBenchmark

private lemma mvIntegrableExpSet_multivariateGaussian {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    mvIntegrableExpSet (multivariateGaussian m S) = Set.univ := by
  ext θ
  have h1 : (1 : ℝ) • θ ∈ mvIntegrableExpSet (multivariateGaussian m S) ↔
      (1 : ℝ) ∈ integrableExpSet (fun x ↦ ⟪θ, x⟫_ℝ) (multivariateGaussian m S) :=
    smul_mem_mvIntegrableExpSet_iff θ 1
  rw [one_smul, TauCeti.Probability.integrableExpSet_inner_multivariateGaussian] at h1
  simpa using h1

private lemma mvCgf_multivariateGaussian {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (θ : EuclideanSpace ℝ (Fin d)) :
    mvCgf (multivariateGaussian m S) θ = ⟪θ, m⟫_ℝ + 2⁻¹ * ⟪θ, S.toEuclideanLin θ⟫_ℝ := by
  have hsmul := mvCgf_smul (multivariateGaussian m S) θ 1
  rw [one_smul, TauCeti.Probability.cgf_inner_multivariateGaussian m θ hS 1] at hsmul
  linarith

/-- **Non-vacuity benchmark on the 2D standard multivariate Gaussian**: for
`γ = multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)` and all `θ : EuclideanSpace ℝ (Fin 2)`,
`mvIntegrableExpSet γ = Set.univ`, `(covMatrix (mvTilt γ θ)).PosDef`, `∫ x, x ∂mvTilt γ θ = θ`, and
the Fréchet derivatives of `mvCgf γ`, the mean-value map, and the mean-parameterized KL divergence
coincide with `innerSL ℝ θ`, `ContinuousLinearMap.id`, and `innerSL ℝ θ`. -/
theorem multivariateGaussian_std_fin_two_expFamily_benchmark
    (θ : EuclideanSpace ℝ (Fin 2)) :
    let γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    mvIntegrableExpSet γ = Set.univ ∧
      (TauCeti.covMatrix (mvTilt γ θ)).PosDef ∧
      ∫ x, x ∂mvTilt γ θ = θ ∧
      HasFDerivAt (mvCgf γ) (innerSL ℝ θ) θ ∧
      HasFDerivAt (fun η ↦ ∫ x, x ∂mvTilt γ η)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) θ ∧
      HasFDerivAt
        (fun m ↦ (InformationTheory.klDiv
          (mvTilt γ (Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt γ η) Set.univ m)) γ).toReal)
        (innerSL ℝ θ) θ := by
  intro γ
  have h_dom : mvIntegrableExpSet γ = Set.univ := mvIntegrableExpSet_multivariateGaussian 0 1
  have h_int_univ : interior (mvIntegrableExpSet γ) = Set.univ := by simp [h_dom]
  have hθ_int : ∀ η : EuclideanSpace ℝ (Fin 2), η ∈ interior (mvIntegrableExpSet γ) := by
    simp [h_int_univ]
  have h1_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hcov_γ : TauCeti.covMatrix γ = 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 h1_pd.posSemidef
  have hpos_tilt : ∀ η : EuclideanSpace ℝ (Fin 2), (TauCeti.covMatrix (mvTilt γ η)).PosDef := by
    intro η
    rw [posDef_covMatrix_mvTilt_iff_base (hθ_int 0) (hθ_int η), hcov_γ]
    exact h1_pd
  have hcgf_eq : mvCgf γ = fun η : EuclideanSpace ℝ (Fin 2) ↦ 2⁻¹ * ‖η‖ ^ 2 := by
    ext η
    rw [mvCgf_multivariateGaussian 0 h1_pd.posSemidef η]
    have h1_lin : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin η = η := by
      ext i; simp
    rw [h1_lin, inner_zero_right, zero_add, real_inner_self_eq_norm_sq]
  have hcgf_quad (η : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (mvCgf γ) (innerSL ℝ η) η := by
    rw [hcgf_eq]
    have hmul := (hasStrictFDerivAt_norm_sq η).hasFDerivAt.const_mul (2⁻¹ : ℝ)
    convert hmul using 1
    ext v
    simp only [innerSL_apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hmean_eq (η : EuclideanSpace ℝ (Fin 2)) : ∫ x, x ∂mvTilt γ η = η := by
    have huniq := (hasFDerivAt_mvCgf (hθ_int η)).unique (hcgf_quad η)
    let w : EuclideanSpace ℝ (Fin 2) := (∫ x, x ∂mvTilt γ η) - η
    have hw : ⟪w, w⟫_ℝ = 0 := by
      have happ := DFunLike.congr_fun huniq w
      simp only [innerSL_apply_apply] at happ
      dsimp only [w]
      rw [inner_sub_left, happ, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw)
  have hmean_fderiv : HasFDerivAt (fun η ↦ ∫ x, x ∂mvTilt γ η)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) θ := by
    have hfun : (fun η ↦ ∫ x, x ∂mvTilt γ η) = id := funext hmean_eq
    rw [hfun]
    exact hasFDerivAt_id θ
  have hkl_fderiv : HasFDerivAt
      (fun m ↦ (InformationTheory.klDiv
        (mvTilt γ (Function.invFunOn (fun η ↦ ∫ x, x ∂mvTilt γ η) Set.univ m)) γ).toReal)
      (innerSL ℝ θ) θ := by
    have h := hasFDerivAt_toReal_klDiv_mvTilt (μ := γ) (U := Set.univ)
      (by simp [h_int_univ]) isOpen_univ convex_univ (fun η _ ↦ hpos_tilt η) (mem_univ θ)
    rwa [hmean_eq θ] at h
  exact ⟨h_dom, hpos_tilt θ, hmean_eq θ, hcgf_quad θ, hmean_fderiv, hkl_fderiv⟩

end GaussianBenchmark

end ProbabilityTheory
