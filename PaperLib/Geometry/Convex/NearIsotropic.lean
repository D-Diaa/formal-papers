/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Probability.Moments.Variance

/-!
# Near-Isotropic Measures and Affine Covariance Identities

Affine pushforward, variance, trace, and operator-norm bounds for the canonical centered
covariance operator (`ProbabilityTheory.centeredCovarianceOperator`), together with the theory of
$s$-near-isotropic probability measures on real Hilbert spaces, proved under standard Lean axioms.

## Main definitions

- `MeasureTheory.IsNearIsotropicMeasure`: predicate asserting that a measure $\mu$ on a real
  Hilbert space is a finite-second-moment probability measure with $1 \le s$ and
  $s^{-1} \|v\|^2 \le \langle \Sigma_\mu v, v\rangle \le s \|v\|^2$ for all $v \in H$.

## Main results

- `ProbabilityTheory.inner_centeredCovarianceOperator_self`,
  `ProbabilityTheory.inner_centeredCovarianceOperator_self_eq_variance`,
  `ProbabilityTheory.centeredCovarianceOperator_map_add_const`,
  `ProbabilityTheory.centeredCovarianceOperator_map_affine`,
  `ProbabilityTheory.inner_centeredCovarianceOperator_self_le_opNorm`,
  `ProbabilityTheory.centeredCovarianceOperator_toLinearMap_eq_measureCovarianceOp_of_isCentered`,
  `ProbabilityTheory.trace_centeredCovarianceOperator_eq_integral_norm_sq`,
  `ProbabilityTheory.opNorm_centeredCovarianceOperator_le_trace`:
  quadratic-form, variance, affine equivariance, trace, and operator-norm bounds for
  `ProbabilityTheory.centeredCovarianceOperator`.
- `MeasureTheory.isNearIsotropicMeasure_def`, `MeasureTheory.isNearIsotropicMeasure_iff`,
  `MeasureTheory.IsNearIsotropicMeasure.isProbabilityMeasure`,
  `MeasureTheory.IsNearIsotropicMeasure.memLp_two_id`,
  `MeasureTheory.IsNearIsotropicMeasure.one_le`,
  `MeasureTheory.IsNearIsotropicMeasure.mono`,
  `MeasureTheory.IsNearIsotropicMeasure.opNorm_le`,
  `MeasureTheory.IsNearIsotropicMeasure.trace_le`,
  `MeasureTheory.IsNearIsotropicMeasure.integral_norm_sq_sub_mean_le`,
  `MeasureTheory.isNearIsotropicMeasure_one_iff_isProbIsotropicMeasure`,
  `MeasureTheory.IsNearIsotropicMeasure.map_add_const`,
  `MeasureTheory.IsNearIsotropicMeasure.map_linearIsometryEquiv`:
  characterizations, monotonicity, spectral/trace bounds, and invariance properties of
  near-isotropic measures.
- `MeasureTheory.isNearIsotropicMeasure_stdGaussian`,
  `MeasureTheory.isNearIsotropicMeasure_map_smul_stdGaussian`,
  `MeasureTheory.isNearIsotropicMeasure_four_map_two_smul_stdGaussian`,
  `MeasureTheory.not_isNearIsotropicMeasure_two_map_two_smul_stdGaussian`:
  Gaussian near-isotropy and scaling sharpness witnesses.

## References

- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
- S. Artstein-Avidan, A. Giannopoulos, and V. D. Milman, *Asymptotic Geometric Analysis, Part I*,
  Mathematical Surveys and Monographs 202, Amer. Math. Soc., Providence, RI, 2015,
  doi:10.1090/surv/202.
- R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge Series in Statistical and Probabilistic Mathematics 47, Cambridge University Press,
  2018, ISBN 978-1-108-41519-4.

## Tags

near-isotropic measure, centered covariance operator, Hilbert space, operator norm, trace,
Gaussian measure
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

private lemma trace_eq_sum_inner_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (T : E →ₗ[ℝ] E) (b : OrthonormalBasis ι ℝ E) :
    LinearMap.trace ℝ E T = ∑ i, ⟪T (b i), b i⟫ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, real_inner_comm]

private lemma opNorm_le_of_isSymmetric_quad_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H}
    (hsym : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hnonneg : ∀ v : H, 0 ≤ ⟪T v, v⟫) {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ v : H, ⟪T v, v⟫ ≤ C * ‖v‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun u ↦ ?_
  have hsym_u : ⟪T u, T u⟫ = ‖T u‖ ^ 2 := real_inner_self_eq_norm_sq (T u)
  have hsym_tu : ⟪T (T u), u⟫ = ‖T u‖ ^ 2 := (hsym (T u) u).trans (real_inner_self_eq_norm_sq _)
  by_cases hC0 : C = 0
  · subst hC0
    have hTu0 : ⟪T u, u⟫ = 0 := le_antisymm (by simpa using hupper u) (hnonneg u)
    have hTT0 : ⟪T (T u), T u⟫ = 0 := le_antisymm (by simpa using hupper (T u)) (hnonneg (T u))
    have h0 := hnonneg (u - T u)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      hTu0, hsym_u, hsym_tu, hTT0] at h0
    have hnorm0 : ‖T u‖ = 0 := by nlinarith [norm_nonneg (T u)]
    simp [hnorm0]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h0 := hnonneg (C • u - T u)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right] at h0
    simp only [RCLike.conj_to_real] at h0
    rw [hsym_u, hsym_tu] at h0
    have hu := hupper u
    have hTu := hupper (T u)
    have hC2u : C * (C * ⟪T u, u⟫) ≤ C * (C * (C * ‖u‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hC) hC
    have hmul : C * ‖T u‖ ^ 2 ≤ C * (C * ‖u‖) ^ 2 := by linarith
    have hsq : ‖T u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := le_of_mul_le_mul_left hmul hCpos
    have hnonneg_rhs : 0 ≤ C * ‖u‖ := mul_nonneg hC (norm_nonneg u)
    nlinarith [norm_nonneg (T u), sq_nonneg (‖T u‖ - C * ‖u‖)]

namespace ProbabilityTheory

section HilbertCovariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- Quadratic form of the centered covariance operator for a finite measure with finite second
moment. -/
theorem inner_centeredCovarianceOperator_self {μ : Measure H} [IsFiniteMeasure μ]
    (hμ : MemLp (id : H → H) 2 μ) (v : H) :
    ⟪centeredCovarianceOperator μ v, v⟫ = ∫ x, ⟪x - μ[id], v⟫ ^ 2 ∂μ := by
  rw [inner_centeredCovarianceOperator_eq_integral hμ v v]
  congr 1
  ext x
  ring

/-- The quadratic form of `centeredCovarianceOperator μ` along $v$ equals the variance of the
linear functional $x \mapsto \langle x, v\rangle$. -/
theorem inner_centeredCovarianceOperator_self_eq_variance {μ : Measure H} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : H → H) 2 μ) (v : H) :
    ⟪centeredCovarianceOperator μ v, v⟫ = variance (fun x : H ↦ ⟪x, v⟫) μ := by
  rw [inner_centeredCovarianceOperator_self hμ v,
    variance_eq_integral (by fun_prop)]
  have hmean : ∫ y, ⟪y, v⟫ ∂μ = ⟪μ[id], v⟫ := by
    simpa [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ v).integral_comp_comm (hμ.integrable one_le_two)
  congr 1
  ext x
  rw [hmean, inner_sub_left]

/-- Affine pushforward formula for the centered covariance operator on a separable real Hilbert
space: $\Sigma_{(A \cdot + b)_\# \mu} = A \circ \Sigma_\mu \circ A^*$. -/
theorem centeredCovarianceOperator_map_affine [SecondCountableTopology H] {μ : Measure H}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : H → H) 2 μ) (A : H →L[ℝ] H) (b : H) :
    centeredCovarianceOperator (μ.map (fun x ↦ A x + b)) =
      A.comp ((centeredCovarianceOperator μ).comp A.adjoint) := by
  have hm_aff : Measurable (fun x : H ↦ A x + b) :=
    (A.continuous.add continuous_const).measurable
  have hprob : IsProbabilityMeasure (μ.map (fun x ↦ A x + b)) :=
    (Measure.isProbabilityMeasure_map_iff hm_aff.aemeasurable).mpr inferInstance
  have h2map : MemLp (id : H → H) 2 (μ.map (fun x ↦ A x + b)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hm_aff.aemeasurable).mpr
      ((hμ.continuousLinearMap_comp A).add (memLp_const b))
  have hint : Integrable (fun x : H ↦ x) μ := hμ.integrable one_le_two
  have hintA : Integrable (fun x : H ↦ A x) μ := A.integrable_comp hint
  have hmean : (μ.map (fun x ↦ A x + b))[id] = A (μ[id]) + b := by
    rw [integral_map hm_aff.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_add hintA (integrable_const b), integral_const, probReal_univ, one_smul]
    congr 1
    exact A.integral_comp_comm hint
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [inner_centeredCovarianceOperator_eq_integral h2map u v, hmean]
  have hcont : Continuous (fun w : H ↦ ⟪w - (A (μ[id]) + b), u⟫ * ⟪w - (A (μ[id]) + b), v⟫) := by
    fun_prop
  rw [integral_map hm_aff.aemeasurable hcont.aestronglyMeasurable]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right A,
    inner_centeredCovarianceOperator_eq_integral hμ (A.adjoint u) (A.adjoint v)]
  congr 1
  ext z
  rw [ContinuousLinearMap.adjoint_inner_right A, ContinuousLinearMap.adjoint_inner_right A]
  have hsub : A z + b - (A (μ[id]) + b) = A (z - μ[id]) := by
    rw [map_sub]
    abel
  rw [hsub]

/-- Translation invariance of the centered covariance operator on a separable real Hilbert space. -/
theorem centeredCovarianceOperator_map_add_const [SecondCountableTopology H] {μ : Measure H}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : H → H) 2 μ) (a : H) :
    centeredCovarianceOperator (μ.map (· + a)) = centeredCovarianceOperator μ := by
  have h := centeredCovarianceOperator_map_affine hμ (ContinuousLinearMap.id ℝ H) a
  simpa [ContinuousLinearMap.adjoint_id] using h

/-- The quadratic form of the centered covariance operator is bounded by its operator norm. -/
theorem inner_centeredCovarianceOperator_self_le_opNorm (μ : Measure H) (v : H) :
    ⟪centeredCovarianceOperator μ v, v⟫ ≤ ‖centeredCovarianceOperator μ‖ * ‖v‖ ^ 2 := by
  calc ⟪centeredCovarianceOperator μ v, v⟫
      ≤ |⟪centeredCovarianceOperator μ v, v⟫| := le_abs_self _
    _ ≤ ‖centeredCovarianceOperator μ v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖centeredCovarianceOperator μ‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((centeredCovarianceOperator μ).le_opNorm v) (norm_nonneg v)
    _ = ‖centeredCovarianceOperator μ‖ * ‖v‖ ^ 2 := by ring

end HilbertCovariance

section FinDimCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a centered probability measure with finite second moment on a finite-dimensional inner
product space, `ProbabilityTheory.centeredCovarianceOperator` coincides with
`MeasureTheory.measureCovarianceOp`. -/
theorem centeredCovarianceOperator_toLinearMap_eq_measureCovarianceOp_of_isCentered
    {μ : Measure E} (hc : IsCenteredMeasure μ) (hμ : MemLp (id : E → E) 2 μ) :
    (centeredCovarianceOperator μ : E →ₗ[ℝ] E) = measureCovarianceOp μ := by
  have : IsProbabilityMeasure μ := hc.isProbabilityMeasure
  apply LinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  change ⟪centeredCovarianceOperator μ u, v⟫ = ⟪measureCovarianceOp μ u, v⟫
  rw [inner_centeredCovarianceOperator_eq_integral hμ u v, inner_measureCovarianceOp hμ u v]
  simp only [id_eq, hc.integral_id, sub_zero]

/-- The finite-dimensional linear trace of `centeredCovarianceOperator μ` equals the centered
second moment $\int \|x - \int y\,d\mu\|^2\,d\mu$. -/
theorem trace_centeredCovarianceOperator_eq_integral_norm_sq {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : MemLp (id : E → E) 2 μ) :
    LinearMap.trace ℝ E (centeredCovarianceOperator μ).toLinearMap =
      ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ := by
  let b := stdOrthonormalBasis ℝ E
  rw [trace_eq_sum_inner_orthonormalBasis _ b]
  have htsum := tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq hμ b.toHilbertBasis
  rw [tsum_fintype] at htsum
  simpa using htsum

/-- The operator norm of `centeredCovarianceOperator μ` is bounded above by its linear trace. -/
theorem opNorm_centeredCovarianceOperator_le_trace {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp (id : E → E) 2 μ) :
    ‖centeredCovarianceOperator μ‖ ≤
      LinearMap.trace ℝ E (centeredCovarianceOperator μ).toLinearMap := by
  have hsym := isSymmetric_centeredCovarianceOperator μ
  have hnonneg (v : E) : 0 ≤ ⟪centeredCovarianceOperator μ v, v⟫ :=
    (isPositive_centeredCovarianceOperator μ).inner_nonneg_left v
  have htr_eq := trace_centeredCovarianceOperator_eq_integral_norm_sq hμ
  have htr_nonneg : 0 ≤ LinearMap.trace ℝ E (centeredCovarianceOperator μ).toLinearMap := by
    rw [htr_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  refine opNorm_le_of_isSymmetric_quad_bounds hsym hnonneg htr_nonneg fun v ↦ ?_
  rw [inner_centeredCovarianceOperator_self hμ v, htr_eq, ← integral_mul_const]
  have hint_sub : MemLp (fun x : E ↦ x - ∫ y, y ∂μ) 2 μ :=
    hμ.sub (memLp_const (∫ y, y ∂μ))
  have hint_lhs : Integrable (fun x : E ↦ ⟪x - ∫ y, y ∂μ, v⟫ ^ 2) μ := by
    have hlin : MemLp (fun x : E ↦ ⟪x - ∫ y, y ∂μ, v⟫) 2 μ := by
      simpa [innerSL_apply_apply, real_inner_comm] using
        hint_sub.continuousLinearMap_comp (innerSL ℝ v)
    exact (hlin.integrable_mul hlin).congr (Filter.Eventually.of_forall fun _ ↦ (pow_two _).symm)
  have hint_norm_sq : Integrable (fun x : E ↦ ‖x - ∫ y, y ∂μ‖ ^ 2) μ :=
    (hint_sub.norm.integrable_mul hint_sub.norm).congr
      (Filter.Eventually.of_forall fun _ ↦ (pow_two _).symm)
  have hint_rhs : Integrable (fun x : E ↦ ‖x - ∫ y, y ∂μ‖ ^ 2 * ‖v‖ ^ 2) μ :=
    hint_norm_sq.mul_const (‖v‖ ^ 2)
  refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
  have hcs : |⟪x - ∫ y, y ∂μ, v⟫| ≤ ‖x - ∫ y, y ∂μ‖ * ‖v‖ := abs_real_inner_le_norm _ _
  calc ⟪x - ∫ y, y ∂μ, v⟫ ^ 2
      = |⟪x - ∫ y, y ∂μ, v⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (‖x - ∫ y, y ∂μ‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ‖x - ∫ y, y ∂μ‖ ^ 2 * ‖v‖ ^ 2 := by ring

end FinDimCovariance

end ProbabilityTheory

namespace MeasureTheory

section NearIsotropicHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- A measure $\mu$ on a real Hilbert space $H$ is **$s$-near-isotropic** ($s \ge 1$) if it is a
probability measure with finite second moment whose centered covariance operator satisfies
$s^{-1} \|v\|^2 \le \langle \Sigma_\mu v, v\rangle \le s \|v\|^2$ for all $v \in H$. -/
@[expose]
def IsNearIsotropicMeasure (s : ℝ) (μ : Measure H) : Prop :=
  IsProbabilityMeasure μ ∧ MemLp (id : H → H) 2 μ ∧ 1 ≤ s ∧
    ∀ v : H, s⁻¹ * ‖v‖ ^ 2 ≤ ⟪centeredCovarianceOperator μ v, v⟫ ∧
      ⟪centeredCovarianceOperator μ v, v⟫ ≤ s * ‖v‖ ^ 2

/-- Definitional unfolding of `MeasureTheory.IsNearIsotropicMeasure`. -/
theorem isNearIsotropicMeasure_def (s : ℝ) (μ : Measure H) :
    IsNearIsotropicMeasure s μ ↔
      IsProbabilityMeasure μ ∧ MemLp (id : H → H) 2 μ ∧ 1 ≤ s ∧
        ∀ v : H, s⁻¹ * ‖v‖ ^ 2 ≤ ⟪centeredCovarianceOperator μ v, v⟫ ∧
          ⟪centeredCovarianceOperator μ v, v⟫ ≤ s * ‖v‖ ^ 2 := by
  rfl

/-- Characterization of `MeasureTheory.IsNearIsotropicMeasure`. -/
@[simp, grind =]
theorem isNearIsotropicMeasure_iff {s : ℝ} {μ : Measure H} :
    IsNearIsotropicMeasure s μ ↔
      IsProbabilityMeasure μ ∧ MemLp (id : H → H) 2 μ ∧ 1 ≤ s ∧
        ∀ v : H, s⁻¹ * ‖v‖ ^ 2 ≤ ⟪centeredCovarianceOperator μ v, v⟫ ∧
          ⟪centeredCovarianceOperator μ v, v⟫ ≤ s * ‖v‖ ^ 2 := by
  rfl

/-- An $s$-near-isotropic measure is a probability measure. -/
theorem IsNearIsotropicMeasure.isProbabilityMeasure {s : ℝ} {μ : Measure H}
    (hμ : IsNearIsotropicMeasure s μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- An $s$-near-isotropic measure has finite second moment. -/
theorem IsNearIsotropicMeasure.memLp_two_id {s : ℝ} {μ : Measure H}
    (hμ : IsNearIsotropicMeasure s μ) : MemLp (id : H → H) 2 μ :=
  hμ.2.1

/-- The distortion parameter of a near-isotropic measure satisfies $1 \le s$. -/
theorem IsNearIsotropicMeasure.one_le {s : ℝ} {μ : Measure H}
    (hμ : IsNearIsotropicMeasure s μ) : 1 ≤ s :=
  hμ.2.2.1

/-- Monotonicity of near-isotropy in the distortion parameter $s$. -/
theorem IsNearIsotropicMeasure.mono {s s' : ℝ} {μ : Measure H}
    (hμ : IsNearIsotropicMeasure s μ) (hs : s ≤ s') :
    IsNearIsotropicMeasure s' μ := by
  rw [isNearIsotropicMeasure_def] at hμ ⊢
  rcases hμ with ⟨hprob, h2, h1s, hbd⟩
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one h1s
  refine ⟨hprob, h2, le_trans h1s hs, fun v ↦ ⟨?_, ?_⟩⟩
  · exact le_trans (mul_le_mul_of_nonneg_right
      (inv_anti₀ hs_pos hs) (sq_nonneg ‖v‖)) (hbd v).1
  · exact le_trans (hbd v).2 (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖))

/-- Operator norm bound for an $s$-near-isotropic probability measure on a real Hilbert space. -/
theorem IsNearIsotropicMeasure.opNorm_le {s : ℝ} {μ : Measure H}
    (hμ : IsNearIsotropicMeasure s μ) :
    ‖centeredCovarianceOperator μ‖ ≤ s := by
  rw [isNearIsotropicMeasure_def] at hμ
  rcases hμ with ⟨_, _, h1s, hbd⟩
  exact opNorm_le_of_isSymmetric_quad_bounds (isSymmetric_centeredCovarianceOperator μ)
    (fun v ↦ (isPositive_centeredCovarianceOperator μ).inner_nonneg_left v)
    (le_trans zero_le_one h1s) (fun v ↦ (hbd v).2)

/-- Translation invariance of near-isotropy on a separable real Hilbert space. -/
theorem IsNearIsotropicMeasure.map_add_const [SecondCountableTopology H] {s : ℝ} {μ : Measure H}
    (hμ : IsNearIsotropicMeasure s μ) (a : H) :
    IsNearIsotropicMeasure s (μ.map (· + a)) := by
  rw [isNearIsotropicMeasure_def] at hμ ⊢
  rcases hμ with ⟨hprob, h2, h1s, hbd⟩
  have hm : AEMeasurable (fun x : H ↦ x + a) μ :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).mpr hprob,
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr (h2.add (memLp_const a)), h1s,
    fun v ↦ ?_⟩
  rw [centeredCovarianceOperator_map_add_const h2 a]
  exact hbd v

/-- Orthogonal invariance of near-isotropy under linear isometry equivalences on a separable real
Hilbert space. -/
theorem IsNearIsotropicMeasure.map_linearIsometryEquiv [SecondCountableTopology H] {s : ℝ}
    {μ : Measure H} (hμ : IsNearIsotropicMeasure s μ) (e : H ≃ₗᵢ[ℝ] H) :
    IsNearIsotropicMeasure s (μ.map e) := by
  rw [isNearIsotropicMeasure_def] at hμ ⊢
  rcases hμ with ⟨hprob, h2, h1s, hbd⟩
  let ec : H →L[ℝ] H := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hm : AEMeasurable (⇑e) μ := e.continuous.measurable.aemeasurable
  have hcov : centeredCovarianceOperator (μ.map e) =
      ec.comp ((centeredCovarianceOperator μ).comp ec.adjoint) := by
    have h0 : (⇑e : H → H) = fun x ↦ ec x + 0 := by
      ext x
      simp [ec]
    rw [h0]
    exact centeredCovarianceOperator_map_affine h2 ec 0
  have hadj (v : H) : ec.adjoint v = e.symm v := by
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact e.inner_map_eq_flip u v
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).mpr hprob,
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr
      (h2.continuousLinearMap_comp ec), h1s, fun v ↦ ?_⟩
  rw [hcov, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right, hadj v, ← e.symm.norm_map v]
  exact hbd (e.symm v)

end NearIsotropicHilbert

section NearIsotropicFinDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Trace bound for an $s$-near-isotropic probability measure on a finite-dimensional space:
$\mathrm{tr}(\Sigma_\mu) \le s \dim E$. -/
theorem IsNearIsotropicMeasure.trace_le {s : ℝ} {μ : Measure E}
    (hμ : IsNearIsotropicMeasure s μ) :
    LinearMap.trace ℝ E (centeredCovarianceOperator μ).toLinearMap ≤ s * Module.finrank ℝ E := by
  rw [isNearIsotropicMeasure_def] at hμ
  rcases hμ with ⟨_, _, _, hbd⟩
  let b := stdOrthonormalBasis ℝ E
  rw [trace_eq_sum_inner_orthonormalBasis _ b]
  calc ∑ i : Fin (Module.finrank ℝ E), ⟪centeredCovarianceOperator μ (b i), b i⟫
      ≤ ∑ i : Fin (Module.finrank ℝ E), s * ‖b i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (hbd (b i)).2
    _ = ∑ _i : Fin (Module.finrank ℝ E), s := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [b.orthonormal.1 i]
        ring
    _ = s * Module.finrank ℝ E := by
        simp [mul_comm]

/-- Centered second-moment bound for an $s$-near-isotropic probability measure:
$\int \|x - \int y\,d\mu\|^2\,d\mu \le s \dim E$. -/
theorem IsNearIsotropicMeasure.integral_norm_sq_sub_mean_le {s : ℝ} {μ : Measure E}
    (hμ : IsNearIsotropicMeasure s μ) :
    ∫ x, ‖x - ∫ y, y ∂μ‖ ^ 2 ∂μ ≤ s * Module.finrank ℝ E := by
  have hprob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [← trace_centeredCovarianceOperator_eq_integral_norm_sq hμ.memLp_two_id]
  exact hμ.trace_le

private lemma inner_centeredCovarianceOperator_self_eq_integral_sq_of_isCentered
    {μ : Measure E} (hc : IsCenteredMeasure μ) (h2 : MemLp (id : E → E) 2 μ) (v : E) :
    ⟪centeredCovarianceOperator μ v, v⟫ = ∫ x, ⟪x, v⟫ ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := hc.isProbabilityMeasure
  rw [inner_centeredCovarianceOperator_self h2 v]
  simp only [id_eq, hc.integral_id, sub_zero]

/-- A centered measure on a finite-dimensional inner product space is $1$-near-isotropic if and
only if it is probabilistically isotropic. -/
theorem isNearIsotropicMeasure_one_iff_isProbIsotropicMeasure {μ : Measure E}
    (hc : IsCenteredMeasure μ) :
    IsNearIsotropicMeasure 1 μ ↔ IsProbIsotropicMeasure μ := by
  rw [isNearIsotropicMeasure_def, isProbIsotropicMeasure_def]
  constructor
  · rintro ⟨_, h2, _, hbd⟩
    refine ⟨hc, h2, fun v ↦ ?_⟩
    have hv := hbd v
    rw [inner_centeredCovarianceOperator_self_eq_integral_sq_of_isCentered hc h2 v,
      inv_one, one_mul] at hv
    exact le_antisymm hv.2 hv.1
  · rintro ⟨_, h2, hiso⟩
    refine ⟨hc.isProbabilityMeasure, h2, le_rfl, fun v ↦ ?_⟩
    rw [inner_centeredCovarianceOperator_self_eq_integral_sq_of_isCentered hc h2 v,
      hiso v, inv_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩

end NearIsotropicFinDim

section Witnesses

/-- Every standard Gaussian measure is $s$-near-isotropic for all $s \ge 1$. -/
theorem isNearIsotropicMeasure_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 1 ≤ s) :
    IsNearIsotropicMeasure s (stdGaussian E) :=
  ((isNearIsotropicMeasure_one_iff_isProbIsotropicMeasure
    (isCenteredMeasure_stdGaussian E)).mpr (isProbIsotropicMeasure_stdGaussian E)).mono hs

private lemma inner_centeredCovarianceOperator_map_smul_stdGaussian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (c : ℝ) (v : E) :
    ⟪centeredCovarianceOperator ((stdGaussian E).map (fun x : E ↦ c • x)) v, v⟫ =
      c ^ 2 * ‖v‖ ^ 2 := by
  let A : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hfun : (fun x : E ↦ c • x) = fun x ↦ A x + 0 := by
    ext x
    simp [A]
  have hstd : centeredCovarianceOperator (stdGaussian E) = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro u
    have heq := centeredCovarianceOperator_toLinearMap_eq_measureCovarianceOp_of_isCentered
      (isCenteredMeasure_stdGaussian E) (isProbIsotropicMeasure_stdGaussian E).memLp_two_id
    have h1 := LinearMap.congr_fun heq u
    have h2 := LinearMap.congr_fun
      (isProbIsotropicMeasure_stdGaussian E).measureCovarianceOp_eq_id u
    exact h1.trans h2
  have hadj : A.adjoint = A := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [A, inner_smul_left, inner_smul_right]
  rw [hfun,
    centeredCovarianceOperator_map_affine (isProbIsotropicMeasure_stdGaussian E).memLp_two_id A 0,
    hstd, hadj]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, A,
    FunLike.coe_smul, Pi.smul_apply, inner_smul_left, real_inner_self_eq_norm_sq,
    RCLike.conj_to_real]
  ring

/-- A nonzero scalar multiple $c \cdot G$ of a standard Gaussian $G$ is
$\max(c^2, c^{-2})$-near-isotropic. -/
theorem isNearIsotropicMeasure_map_smul_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : c ≠ 0) :
    IsNearIsotropicMeasure (max (c ^ 2) (c ^ 2)⁻¹)
      ((stdGaussian E).map (fun x : E ↦ c • x)) := by
  rw [isNearIsotropicMeasure_def]
  have hm : AEMeasurable (fun x : E ↦ c • x) (stdGaussian E) :=
    (continuous_const.smul continuous_id).measurable.aemeasurable
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have h1 : 1 ≤ max (c ^ 2) (c ^ 2)⁻¹ := by
    rcases le_total 1 (c ^ 2) with hle | hge
    · exact le_trans hle (le_max_left _ _)
    · exact le_trans ((one_le_inv₀ hc2_pos).mpr hge) (le_max_right _ _)
  have hinv_le : (max (c ^ 2) (c ^ 2)⁻¹)⁻¹ ≤ c ^ 2 := by
    have hmax_ge : (c ^ 2)⁻¹ ≤ max (c ^ 2) (c ^ 2)⁻¹ := le_max_right _ _
    have h := inv_anti₀ (inv_pos.mpr hc2_pos) hmax_ge
    rwa [inv_inv] at h
  have hmem : MemLp (id : E → E) 2 (stdGaussian E) :=
    (isProbIsotropicMeasure_stdGaussian E).memLp_two_id
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance,
    (memLp_map_measure_iff aestronglyMeasurable_id hm).mpr (hmem.const_smul c), h1, fun v ↦ ?_⟩
  rw [inner_centeredCovarianceOperator_map_smul_stdGaussian c v]
  exact ⟨mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖v‖)⟩

/-- Sharpness positive witness: scaling the $1$-dimensional standard Gaussian by $2$ yields a
$4$-near-isotropic measure. -/
theorem isNearIsotropicMeasure_four_map_two_smul_stdGaussian :
    IsNearIsotropicMeasure 4
      ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun x ↦ (2 : ℝ) • x)) := by
  have h := isNearIsotropicMeasure_map_smul_stdGaussian
    (EuclideanSpace ℝ (Fin 1)) (c := 2) (by norm_num)
  have hmax : max ((2 : ℝ) ^ 2) ((2 : ℝ) ^ 2)⁻¹ = 4 := by norm_num
  rwa [hmax] at h

/-- Sharpness negative witness: scaling the $1$-dimensional standard Gaussian by $2$ is not
$2$-near-isotropic. -/
theorem not_isNearIsotropicMeasure_two_map_two_smul_stdGaussian :
    ¬ IsNearIsotropicMeasure 2
      ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun x ↦ (2 : ℝ) • x)) := by
  intro h
  rw [isNearIsotropicMeasure_def] at h
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hv_norm : ‖v‖ = 1 := by
    simp [v]
  have hupper := (h.2.2.2 v).2
  rw [inner_centeredCovarianceOperator_map_smul_stdGaussian 2 v, hv_norm] at hupper
  norm_num at hupper

end Witnesses

end MeasureTheory
