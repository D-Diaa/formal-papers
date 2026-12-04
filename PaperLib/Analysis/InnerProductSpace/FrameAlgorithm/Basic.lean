module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.WeightedNorm
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import PaperLib.Analysis.InnerProductSpace.SemiHilbert
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Operator-Weighted Norms, Commuting Norm Invariance, and Optimal Frame Bounds

For a positive operator `S : H →L[𝕜] H` (`0 ≤ S`) on an inner product space `H` over `𝕜`
(`[RCLike 𝕜]`), this module develops the metric and topological equivalence theory of the
`S`-weighted norm `S.deformedNorm`, proves that the `S`-weighted operator norm
`S.deformedOpSeminorm T` coincides with the ambient operator norm `‖T‖` whenever `S` is strictly
positive and `Commute S T` (in particular for all polynomials `Polynomial.aeval S p` and affine
relaxations `1 - α • S`), and establishes the theory of optimal lower and upper frame bounds
`PaperLib.InnerProductSpace.optimalLowerFrameBound`,
`PaperLib.InnerProductSpace.optimalUpperFrameBound` together with the canonical least-squares
synthesis-inversion approximation `PaperLib.InnerProductSpace.IsHilbertFrame.leastSquaresApprox`
onto the closed range of the analysis operator.

## Main definitions

* `PaperLib.InnerProductSpace.optimalLowerFrameBound`: optimal lower frame bound `A_opt(v)` of an
  indexed family `v : ι → H`.
* `PaperLib.InnerProductSpace.optimalUpperFrameBound`: optimal upper frame bound (Bessel constant)
  `B_opt(v)` of an indexed family `v : ι → H`.
* `PaperLib.InnerProductSpace.IsHilbertFrame.leastSquaresApprox`: canonical least-squares
  synthesis-inversion approximation `S_v⁻¹ (T_v^* c)` for `c : ℓ²(ι, 𝕜)`.
* `PaperLib.InnerProductSpace.diagOneFourFrame`: explicit anisotropic `(1, 4)`-Hilbert frame
  `(e₀, 2 e₁)` on `EuclideanSpace ℂ (Fin 2)`.

## Main results

* `S`-norm metric & coercive equivalence (`PaperLib.ContinuousLinearMap`):
  `PaperLib.ContinuousLinearMap.sq_deformedNorm_eq_re_inner_left`,
  `PaperLib.ContinuousLinearMap.deformedNorm_eq_sqrt_re_inner_left`,
  `PaperLib.ContinuousLinearMap.deformedNorm_sub_rev`,
  `PaperLib.ContinuousLinearMap.deformedNorm_sub_le`,
  `PaperLib.ContinuousLinearMap.deformedNorm_sub_le_deformedNorm_sub_add`,
  `PaperLib.ContinuousLinearMap.sqrt_mul_norm_le_deformedNorm`,
  `PaperLib.ContinuousLinearMap.deformedNorm_eq_zero_iff_of_lowerBound`,
  `PaperLib.ContinuousLinearMap.deformedOpSeminorm_le_of_lowerBound`,
  `PaperLib.ContinuousLinearMap.tendsto_iff_tendsto_deformedNorm_sub`,
  `PaperLib.ContinuousLinearMap.deformedNorm_eq_norm_cfcSqrt`.
* Commuting & polynomial operator-norm invariance (`PaperLib.ContinuousLinearMap`):
  `PaperLib.ContinuousLinearMap.commute_cfcSqrt_of_commute`,
  `PaperLib.ContinuousLinearMap.deformedNorm_map_eq_norm_map_cfcSqrt_of_commute`,
  `PaperLib.ContinuousLinearMap.deformedNorm_map_le_opNorm_mul_deformedNorm_of_commute`,
  `PaperLib.ContinuousLinearMap.deformedOpSeminorm_le_opNorm_of_commute`,
  `PaperLib.ContinuousLinearMap.deformedOpSeminorm_eq_opNorm_of_commute`,
  `PaperLib.ContinuousLinearMap.deformedOpSeminorm_aeval_eq_opNorm`,
  `PaperLib.ContinuousLinearMap.deformedOpSeminorm_one_sub_smul_eq_opNorm`,
  `PaperLib.ContinuousLinearMap.deformedOpSeminorm_aeval_real_eq_opNorm`,
  `PaperLib.ContinuousLinearMap.deformedOpSeminorm_one_sub_real_smul_eq_opNorm`,
  `PaperLib.ContinuousLinearMap.exists_isStrictlyPositive_not_commute_deformedOpSeminorm_ne_finTwo`.
* Optimal frame bounds & least-squares projection (`PaperLib.InnerProductSpace`):
  `PaperLib.InnerProductSpace.IsBesselFamily.isBesselFamily_optimalUpperFrameBound`,
  `PaperLib.InnerProductSpace.IsBesselFamily.optimalUpperFrameBound_eq_norm_frameCLM`,
  `PaperLib.InnerProductSpace.IsBesselFamily.optimalUpperFrameBound_eq_sq_norm_analysisCLM`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.isHilbertFrame_optimalBounds`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.optimalLowerFrameBound_eq_inv_norm_frameEquiv_symm`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.isStrictlyPositive_frameCLM`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.isClosed_range_analysisCLM`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.analysisCLM_leastSquaresApprox_eq_starProjection`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.norm_analysisCLM_sub_sq_eq`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.norm_analysisCLM_leastSquaresApprox_sub_le`,
  `PaperLib.InnerProductSpace.isHilbertFrame_diagOneFourFrame`,
  `PaperLib.InnerProductSpace.optimalLowerFrameBound_diagOneFourFrame`,
  `PaperLib.InnerProductSpace.optimalUpperFrameBound_diagOneFourFrame`.

## References

* O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003,
  DOI `10.1007/978-0-8176-8224-8`.
* O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016,
  DOI `10.1007/978-3-319-25613-9`.
* I. Daubechies, A. Grossmann, and Y. Meyer, *Painless nonorthogonal expansions*,
  J. Math. Phys. 27 (1986), 1271–1283, DOI `10.1063/1.527388`.
* R. J. Duffin and A. C. Schaeffer, *A class of nonharmonic Fourier series*,
  Trans. Amer. Math. Soc. 72 (1952), 341–366, DOI `10.1090/s0002-9947-1952-0047179-6`.
* K. Gröchenig, *Acceleration of the frame algorithm*,
  IEEE Trans. Signal Process. 41 (1993), 3331–3340, DOI `10.1109/78.258077`.
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001,
  DOI `10.1007/978-1-4612-0003-1`.
* C. Heil, *A Basis Theory Primer*, Expanded ed., Birkhäuser, 2011,
  DOI `10.1007/978-0-8176-4687-5`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate InnerProduct InnerProductSpace NNReal ENNReal lp

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

/-! ### Operator-Weighted Seminorm Metric and Coercive Norm Equivalence -/

section DeformedNormMetric

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- For `0 ≤ S`, squaring `S.deformedNorm x` gives `RCLike.re ⟪S x, x⟫_𝕜`. -/
theorem sq_deformedNorm_eq_re_inner_left {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    S.deformedNorm x ^ 2 = RCLike.re ⟪S x, x⟫_𝕜 := by
  rw [sq_deformedNorm hS, (nonneg_iff_isPositive.mp hS).inner_left_eq_inner_right]

/-- For `0 ≤ S`, `S.deformedNorm x = √(RCLike.re ⟪S x, x⟫_𝕜)`. -/
theorem deformedNorm_eq_sqrt_re_inner_left {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    S.deformedNorm x = Real.sqrt (RCLike.re ⟪S x, x⟫_𝕜) := by
  rw [deformedNorm_def, deformedInner_apply,
    (nonneg_iff_isPositive.mp hS).inner_left_eq_inner_right]

/-- Symmetry of `S.deformedNorm` on differences. -/
theorem deformedNorm_sub_rev (S : H →L[𝕜] H) (x y : H) :
    S.deformedNorm (x - y) = S.deformedNorm (y - x) := by
  rw [← neg_sub, deformedNorm_neg]

/-- Subtraction triangle inequality `S.deformedNorm (x - y) ≤ S.deformedNorm x + S.deformedNorm y`
for `0 ≤ S`. -/
theorem deformedNorm_sub_le {S : H →L[𝕜] H} (hS : 0 ≤ S) (x y : H) :
    S.deformedNorm (x - y) ≤ S.deformedNorm x + S.deformedNorm y := by
  simpa only [sub_eq_add_neg, deformedNorm_neg] using deformedNorm_add_le hS x (-y)

/-- Metric triangle inequality for `S.deformedNorm` on differences when `0 ≤ S`. -/
theorem deformedNorm_sub_le_deformedNorm_sub_add {S : H →L[𝕜] H} (hS : 0 ≤ S) (x y z : H) :
    S.deformedNorm (x - z) ≤ S.deformedNorm (x - y) + S.deformedNorm (y - z) := by
  simpa only [sub_add_sub_cancel] using deformedNorm_add_le hS (x - y) (y - z)

/-- Lower `S`-norm bound `√A * ‖x‖ ≤ S.deformedNorm x` from a uniform quadratic lower bound
`A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜` with `0 ≤ A` and `0 ≤ S`. -/
theorem sqrt_mul_norm_le_deformedNorm {S : H →L[𝕜] H} (hS : 0 ≤ S) {A : ℝ} (hA : 0 ≤ A)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜) (x : H) :
    Real.sqrt A * ‖x‖ ≤ S.deformedNorm x := by
  rw [deformedNorm_eq_sqrt_re_inner_left hS, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt (hlo x)

/-- Definiteness `S.deformedNorm x = 0 ↔ x = 0` when `0 ≤ S` is coercive with constant `A > 0`. -/
theorem deformedNorm_eq_zero_iff_of_lowerBound {S : H →L[𝕜] H} (hS : 0 ≤ S) {A : ℝ} (hA : 0 < A)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜) (x : H) :
    S.deformedNorm x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ S.deformedNorm_zero⟩
  have hle := (sqrt_mul_norm_le_deformedNorm hS hA.le hlo x).trans_eq hx
  have hpos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (norm_nonneg x))

/-- When `0 ≤ S` satisfies `A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜` (`0 < A`), every bounded operator
`X : H →L[𝕜] H` has `S.deformedOpSeminorm X ≤ √(‖S‖ / A) * ‖X‖`. -/
theorem deformedOpSeminorm_le_of_lowerBound {S : H →L[𝕜] H} (hS : 0 ≤ S) {A : ℝ} (hA : 0 < A)
    (hlo : ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪S x, x⟫_𝕜) (X : H →L[𝕜] H) :
    S.deformedOpSeminorm X ≤ Real.sqrt (‖S‖ / A) * ‖X‖ := by
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  refine deformedOpSeminorm_le (by positivity) fun x ↦ ?_
  have hx := sqrt_mul_norm_le_deformedNorm hS hA.le hlo x
  have hnorm : ‖x‖ ≤ (Real.sqrt A)⁻¹ * S.deformedNorm x :=
    (le_inv_mul_iff₀ hsqrtA).mpr (by linarith)
  calc S.deformedNorm (X x)
      ≤ Real.sqrt ‖S‖ * ‖X x‖ := S.deformedNorm_le (X x)
    _ ≤ Real.sqrt ‖S‖ * (‖X‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (X.le_opNorm x) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ‖S‖ * (‖X‖ * ((Real.sqrt A)⁻¹ * S.deformedNorm x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm (norm_nonneg X))
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt ‖S‖ / Real.sqrt A) * ‖X‖ * S.deformedNorm x := by
        rw [div_eq_mul_inv]; ring
    _ = Real.sqrt (‖S‖ / A) * ‖X‖ * S.deformedNorm x := by
        rw [Real.sqrt_div (norm_nonneg S)]

/-- Filter convergence equivalence: when `0 ≤ S` is coercive (`0 < A` and
`∀ z, A * ‖z‖ ^ 2 ≤ RCLike.re ⟪S z, z⟫_𝕜`), `Tendsto u l (𝓝 x)` holds if and only if
`Tendsto (fun n ↦ S.deformedNorm (x - u n)) l (𝓝 0)`. -/
theorem tendsto_iff_tendsto_deformedNorm_sub {ι : Type*} {l : Filter ι} {S : H →L[𝕜] H}
    (hS : 0 ≤ S) {A : ℝ} (hA : 0 < A) (hlo : ∀ z : H, A * ‖z‖ ^ 2 ≤ RCLike.re ⟪S z, z⟫_𝕜)
    {u : ι → H} {x : H} :
    Tendsto u l (𝓝 x) ↔ Tendsto (fun n ↦ S.deformedNorm (x - u n)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_sub_rev _ x]
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  refine ⟨fun h ↦ squeeze_zero (g := fun n ↦ Real.sqrt ‖S‖ * ‖x - u n‖)
      (fun n ↦ S.deformedNorm_nonneg (x - u n)) (fun n ↦ S.deformedNorm_le (x - u n))
      (by simpa only [mul_zero] using h.const_mul (Real.sqrt ‖S‖)),
    fun h ↦ squeeze_zero (g := fun n ↦ (Real.sqrt A)⁻¹ * S.deformedNorm (x - u n))
      (fun n ↦ norm_nonneg (x - u n))
      (fun n ↦ (le_inv_mul_iff₀ hsqrtA).mpr
        (by linarith [sqrt_mul_norm_le_deformedNorm hS hA.le hlo (x - u n)]))
      (by simpa only [mul_zero] using h.const_mul (Real.sqrt A)⁻¹)⟩

end DeformedNormMetric

/-! ### Square-Root Isometric Factorization and Commuting Operator-Norm Invariance -/

section SquareRootCommute

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]

/-- On a complete Hilbert space with `0 ≤ S`, `S.deformedNorm x = ‖CFC.sqrt S x‖`. -/
theorem deformedNorm_eq_norm_cfcSqrt {S : H →L[𝕜] H} (hS : 0 ≤ S) (x : H) :
    S.deformedNorm x = ‖CFC.sqrt S x‖ := by
  rw [deformedNorm_def, deformedInner_apply, inner_apply_eq_inner_cfcSqrt hS,
    inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Any bounded operator `T` commuting with a positive operator `S` (`0 ≤ S`) commutes with its
positive square root `CFC.sqrt S`. -/
theorem commute_cfcSqrt_of_commute {S T : H →L[𝕜] H} (hS : 0 ≤ S) (hST : Commute S T) :
    Commute (CFC.sqrt S) T := by
  rw [CFC.sqrt_eq_real_sqrt S hS]
  exact hST.cfcₙ_real Real.sqrt

/-- If `0 ≤ S` and `Commute S T`, then `S.deformedNorm (T x) = ‖T (CFC.sqrt S x)‖` for all `x`. -/
theorem deformedNorm_map_eq_norm_map_cfcSqrt_of_commute {S T : H →L[𝕜] H} (hS : 0 ≤ S)
    (hST : Commute S T) (x : H) :
    S.deformedNorm (T x) = ‖T (CFC.sqrt S x)‖ := by
  rw [deformedNorm_eq_norm_cfcSqrt hS]
  have hcomm : CFC.sqrt S (T x) = T (CFC.sqrt S x) :=
    DFunLike.congr_fun (commute_cfcSqrt_of_commute hS hST).eq x
  exact congrArg norm hcomm

end SquareRootCommute

section CommuteDeformedOpNorm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

attribute [local instance]
  _root_.ContinuousLinearMap.realAlgebra _root_.ContinuousLinearMap.realIsScalarTower

/-- If `0 ≤ S` and `Commute S T` on a complete Hilbert space, then
`S.deformedNorm (T x) ≤ ‖T‖ * S.deformedNorm x` for every `x : H`. -/
theorem deformedNorm_map_le_opNorm_mul_deformedNorm_of_commute {S T : H →L[𝕜] H} (hS : 0 ≤ S)
    (hST : Commute S T) (x : H) :
    S.deformedNorm (T x) ≤ ‖T‖ * S.deformedNorm x := by
  rw [deformedNorm_map_eq_norm_map_cfcSqrt_of_commute hS hST, deformedNorm_eq_norm_cfcSqrt hS]
  exact T.le_opNorm (CFC.sqrt S x)

/-- If `0 ≤ S` and `Commute S T` on a complete Hilbert space, then
`S.deformedOpSeminorm T ≤ ‖T‖`. -/
theorem deformedOpSeminorm_le_opNorm_of_commute {S T : H →L[𝕜] H} (hS : 0 ≤ S)
    (hST : Commute S T) :
    S.deformedOpSeminorm T ≤ ‖T‖ :=
  deformedOpSeminorm_le (norm_nonneg T)
    (deformedNorm_map_le_opNorm_mul_deformedNorm_of_commute hS hST)

/-- **Commuting operator-norm invariance**: if `S : H →L[𝕜] H` is strictly positive on a complete
Hilbert space and `Commute S T`, then `S.deformedOpSeminorm T = ‖T‖`. -/
theorem deformedOpSeminorm_eq_opNorm_of_commute {S T : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (hST : Commute S T) :
    S.deformedOpSeminorm T = ‖T‖ := by
  refine le_antisymm (deformedOpSeminorm_le_opNorm_of_commute hS.nonneg hST) ?_
  refine opNorm_le_bound T (deformedOpSeminorm_nonneg S T) fun y ↦ ?_
  have hb := deformedNorm_map_le_deformedOpSeminorm
    ⟨‖T‖, norm_nonneg T, deformedNorm_map_le_opNorm_mul_deformedNorm_of_commute hS.nonneg hST⟩
    (invSqrt S y)
  rwa [deformedNorm_map_eq_norm_map_cfcSqrt_of_commute hS.nonneg hST,
    deformedNorm_eq_norm_cfcSqrt hS.nonneg, cfcSqrt_apply_invSqrt hS] at hb

/-- **Polynomial operator-norm invariance**: for any strictly positive operator `S : H →L[𝕜] H`
on a complete Hilbert space and any `p : Polynomial 𝕜`,
`S.deformedOpSeminorm (Polynomial.aeval S p) = ‖Polynomial.aeval S p‖`. -/
theorem deformedOpSeminorm_aeval_eq_opNorm {S : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (p : Polynomial 𝕜) :
    S.deformedOpSeminorm (Polynomial.aeval S p) = ‖Polynomial.aeval S p‖ := by
  refine deformedOpSeminorm_eq_opNorm_of_commute hS ?_
  refine p.induction_on' (fun q r hq hr ↦ by rw [map_add]; exact hq.add_right hr) fun n a ↦ ?_
  rw [Polynomial.aeval_monomial]
  exact (Algebra.commute_algebraMap_right a S).mul_right ((Commute.refl S).pow_right n)

/-- **Affine relaxation operator-norm invariance**: for any strictly positive `S : H →L[𝕜] H` on a
complete Hilbert space and any scalar `α : 𝕜`,
`S.deformedOpSeminorm (1 - α • S) = ‖1 - α • S‖`. -/
theorem deformedOpSeminorm_one_sub_smul_eq_opNorm {S : H →L[𝕜] H} (hS : IsStrictlyPositive S)
    (α : 𝕜) :
    S.deformedOpSeminorm ((1 : H →L[𝕜] H) - α • S) = ‖(1 : H →L[𝕜] H) - α • S‖ :=
  deformedOpSeminorm_eq_opNorm_of_commute hS
    ((Commute.one_right S).sub_right ((Commute.refl S).smul_right α))

end CommuteDeformedOpNorm

section RealPolynomialDeformedOpNorm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Real-polynomial operator-norm invariance: for strictly positive `S : H →L[𝕜] H` and
`p : Polynomial ℝ`, `S.deformedOpSeminorm (Polynomial.aeval S p) = ‖Polynomial.aeval S p‖`. -/
theorem deformedOpSeminorm_aeval_real_eq_opNorm [Algebra ℝ (H →L[𝕜] H)] {S : H →L[𝕜] H}
    (hS : IsStrictlyPositive S) (p : Polynomial ℝ) :
    S.deformedOpSeminorm (Polynomial.aeval S p) = ‖Polynomial.aeval S p‖ := by
  refine deformedOpSeminorm_eq_opNorm_of_commute hS ?_
  refine p.induction_on' (fun q r hq hr ↦ by rw [map_add]; exact hq.add_right hr) fun n a ↦ ?_
  rw [Polynomial.aeval_monomial]
  exact (Algebra.commute_algebraMap_right a S).mul_right ((Commute.refl S).pow_right n)

/-- Real-scalar affine relaxation operator-norm invariance: for strictly positive `S : H →L[𝕜] H`
and `α : ℝ`, `S.deformedOpSeminorm (1 - α • S) = ‖1 - α • S‖`. -/
theorem deformedOpSeminorm_one_sub_real_smul_eq_opNorm [Module ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] {S : H →L[𝕜] H} (hS : IsStrictlyPositive S) (α : ℝ) :
    S.deformedOpSeminorm ((1 : H →L[𝕜] H) - α • S) = ‖(1 : H →L[𝕜] H) - α • S‖ := by
  rw [← algebraMap_smul 𝕜 α S]
  exact deformedOpSeminorm_one_sub_smul_eq_opNorm hS (algebraMap ℝ 𝕜 α)

end RealPolynomialDeformedOpNorm

/-! ### Sharpness of Commutativity in Operator-Norm Invariance -/

section CommuteSharpnessWitness

private abbrev E2ℂ := EuclideanSpace ℂ (Fin 2)

private def matFinTwoℂ (a b c d : ℂ) : E2ℂ →L[ℂ] E2ℂ :=
  (Matrix.toEuclideanLin (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d)).toContinuousLinearMap

private lemma matFinTwoℂ_apply_zero (a b c d : ℂ) (x : E2ℂ) :
    matFinTwoℂ a b c d x 0 = a * x 0 + b * x 1 := by
  simp [matFinTwoℂ, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matFinTwoℂ_apply_one (a b c d : ℂ) (x : E2ℂ) :
    matFinTwoℂ a b c d x 1 = c * x 0 + d * x 1 := by
  simp [matFinTwoℂ, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma inner_matFinTwoℂ_left (a b c d : ℂ) (x y : E2ℂ) :
    ⟪matFinTwoℂ a b c d x, y⟫_ℂ =
      y 0 * conj (a * x 0 + b * x 1) + y 1 * conj (c * x 0 + d * x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, matFinTwoℂ_apply_zero, matFinTwoℂ_apply_one]

private lemma inner_matFinTwoℂ_right (a b c d : ℂ) (x y : E2ℂ) :
    ⟪x, matFinTwoℂ a b c d y⟫_ℂ =
      (a * y 0 + b * y 1) * conj (x 0) + (c * y 0 + d * y 1) * conj (x 1) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, RCLike.star_def, matFinTwoℂ_apply_zero, matFinTwoℂ_apply_one]

/-- **Sharpness of `Commute S T` in
`PaperLib.ContinuousLinearMap.deformedOpSeminorm_eq_opNorm_of_commute`**: on
`EuclideanSpace ℂ (Fin 2)`, `S = diag(1, 4)` is strictly positive while the non-commuting shift
`T = [[0, 1], [0, 0]]` satisfies `S.deformedOpSeminorm T = 1 / 2` and `‖T‖ = 1`
(hence `S.deformedOpSeminorm T ≠ ‖T‖`). -/
theorem exists_isStrictlyPositive_not_commute_deformedOpSeminorm_ne_finTwo :
    ∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsStrictlyPositive S ∧ ¬ Commute S T ∧
        S.deformedOpSeminorm T = 1 / 2 ∧ ‖T‖ = 1 ∧ S.deformedOpSeminorm T ≠ ‖T‖ := by
  let S : E2ℂ →L[ℂ] E2ℂ := matFinTwoℂ 1 0 0 4
  let T : E2ℂ →L[ℂ] E2ℂ := matFinTwoℂ 0 1 0 0
  let e₁ : E2ℂ := EuclideanSpace.single 1 1
  have hre (x : E2ℂ) : RCLike.re ⟪S x, x⟫_ℂ = ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 := by
    have h0 (z : ℂ) : RCLike.re (z * conj z) = ‖z‖ ^ 2 := by
      rw [mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have h4 (z : ℂ) : RCLike.re (z * conj (4 * z)) = 4 * ‖z‖ ^ 2 := by
      have hc : z * conj ((4 : ℂ) * z) = z * conj z + z * conj z + z * conj z + z * conj z := by
        rw [RingHom.map_mul, map_ofNat]; ring
      rw [hc, map_add, map_add, map_add, h0]; ring
    rw [inner_matFinTwoℂ_left]
    simp only [one_mul, zero_mul, add_zero, zero_add, map_add, h0, h4]
  have hsa : IsSelfAdjoint S := by
    rw [isSelfAdjoint_iff_isSymmetric]
    intro x y
    simp only [S, coe_coe, inner_matFinTwoℂ_left, inner_matFinTwoℂ_right,
      one_mul, zero_mul, add_zero, zero_add, map_mul, map_ofNat]
    ring
  have hS : IsStrictlyPositive S := by
    refine isStrictlyPositive_of_lowerFormBoundOn hsa zero_lt_one ?_
    rw [lowerFormBoundOn_iff]
    intro x _
    rw [one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hre]
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2
    nlinarith [sq_nonneg ‖x 1‖]
  have hnc : ¬ Commute S T := fun hc ↦ by
    have heq : S (T e₁) 0 = T (S e₁) 0 :=
      congrArg (fun v : E2ℂ ↦ v 0) (DFunLike.congr_fun hc.eq e₁)
    simp only [S, T, matFinTwoℂ_apply_zero, matFinTwoℂ_apply_one] at heq
    simp [e₁] at heq
  have hnormT : ‖T‖ = 1 := by
    refine le_antisymm (opNorm_le_bound T zero_le_one fun x ↦ ?_) ?_
    · rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      change ‖T x 0‖ ^ 2 + ‖T x 1‖ ^ 2 ≤ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      simp only [T, matFinTwoℂ_apply_zero, matFinTwoℂ_apply_one, zero_mul, one_mul, zero_add,
        add_zero, norm_zero]
      nlinarith [sq_nonneg ‖x 0‖]
    · have he1 : ‖e₁‖ = 1 := by simp [e₁]
      have hTe1 : ‖T e₁‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖T e₁ 0‖ ^ 2 + ‖T e₁ 1‖ ^ 2 = 1 ^ 2
        simp [T, e₁, matFinTwoℂ_apply_zero, matFinTwoℂ_apply_one]
      simpa [he1, hTe1] using T.le_opNorm e₁
  have hbound (x : E2ℂ) : S.deformedNorm (T x) ≤ (1 / 2 : ℝ) * S.deformedNorm x := by
    refine (sq_le_sq₀ (S.deformedNorm_nonneg _)
      (mul_nonneg (by norm_num) (S.deformedNorm_nonneg _))).mp ?_
    rw [mul_pow, sq_deformedNorm_eq_re_inner_left hS.nonneg,
      sq_deformedNorm_eq_re_inner_left hS.nonneg, hre, hre]
    simp only [T, matFinTwoℂ_apply_zero, matFinTwoℂ_apply_one, zero_mul, one_mul, zero_add,
      add_zero, norm_zero]
    nlinarith [sq_nonneg ‖x 0‖]
  have hsemi : S.deformedOpSeminorm T = 1 / 2 := by
    refine le_antisymm (deformedOpSeminorm_le (by norm_num) hbound) ?_
    have h1 := deformedNorm_map_le_deformedOpSeminorm ⟨1 / 2, by norm_num, hbound⟩ e₁
    have hdn_e1 : S.deformedNorm e₁ = 2 := by
      rw [deformedNorm_eq_sqrt_re_inner_left hS.nonneg, hre]
      simp only [e₁, PiLp.single_apply, Fin.reduceEq, ↓reduceIte, norm_zero, norm_one]
      rw [show (0 ^ 2 + 4 * 1 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hdn_Te1 : S.deformedNorm (T e₁) = 1 := by
      rw [deformedNorm_eq_sqrt_re_inner_left hS.nonneg, hre]
      simp [T, e₁, matFinTwoℂ_apply_zero, matFinTwoℂ_apply_one]
    rw [hdn_e1, hdn_Te1] at h1
    linarith
  exact ⟨S, T, hS, hnc, hsemi, hnormT, by rw [hsemi, hnormT]; norm_num⟩

end CommuteSharpnessWitness

end PaperLib.ContinuousLinearMap

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

/-! ### Optimal Lower and Upper Frame Bounds -/

section OptimalBounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- The **optimal lower frame bound** of an indexed family `v : ι → H` over `𝕜`, defined as the
supremum of all `A ≥ 0` such that `(‖⟪v i, x⟫_𝕜‖ ^ 2)` is summable with sum at least
`A * ‖x‖ ^ 2` for every `x : H`. -/
def optimalLowerFrameBound (v : ι → H) : ℝ :=
  sSup { A : ℝ | 0 ≤ A ∧ ∀ x : H,
    Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 }

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.optimalLowerFrameBound`. -/
theorem optimalLowerFrameBound_def (v : ι → H) :
    optimalLowerFrameBound 𝕜 v =
      sSup { A : ℝ | 0 ≤ A ∧ ∀ x : H,
        Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 } := by
  rw [optimalLowerFrameBound]

variable (𝕜) in
/-- The **optimal upper frame bound** (optimal Bessel constant) of an indexed family `v : ι → H`
over `𝕜`, defined as `sInf { B : ℝ | IsBesselFamily 𝕜 v B }`. -/
def optimalUpperFrameBound (v : ι → H) : ℝ :=
  sInf { B : ℝ | IsBesselFamily 𝕜 v B }

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.optimalUpperFrameBound`. -/
theorem optimalUpperFrameBound_def (v : ι → H) :
    optimalUpperFrameBound 𝕜 v = sInf { B : ℝ | IsBesselFamily 𝕜 v B } := by
  rw [optimalUpperFrameBound]

variable (𝕜) in
/-- `optimalLowerFrameBound 𝕜 v` is always nonnegative. -/
theorem optimalLowerFrameBound_nonneg (v : ι → H) : 0 ≤ optimalLowerFrameBound 𝕜 v := by
  rw [optimalLowerFrameBound_def]
  exact Real.sSup_nonneg fun _ hA ↦ hA.1

variable (𝕜) in
/-- `optimalUpperFrameBound 𝕜 v` is always nonnegative. -/
theorem optimalUpperFrameBound_nonneg (v : ι → H) : 0 ≤ optimalUpperFrameBound 𝕜 v := by
  rw [optimalUpperFrameBound_def]
  exact Real.sInf_nonneg fun _ hB ↦ hB.nonneg

/-- Any Bessel bound `B` for `v` bounds `optimalUpperFrameBound 𝕜 v` from above. -/
theorem IsBesselFamily.optimalUpperFrameBound_le {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    optimalUpperFrameBound 𝕜 v ≤ B := by
  rw [optimalUpperFrameBound_def]
  exact csInf_le ⟨0, fun _ hB' ↦ hB'.nonneg⟩ hv

/-- Every `B`-Bessel family is itself `optimalUpperFrameBound 𝕜 v`-Bessel. -/
theorem IsBesselFamily.isBesselFamily_optimalUpperFrameBound {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    IsBesselFamily 𝕜 v (optimalUpperFrameBound 𝕜 v) := by
  rw [isBesselFamily_iff]
  refine ⟨optimalUpperFrameBound_nonneg 𝕜 v, fun x ↦ ⟨hv.summable x, ?_⟩⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [← div_le_iff₀ hpos, optimalUpperFrameBound_def]
    exact le_csInf ⟨B, hv⟩ fun B' hB' ↦ (div_le_iff₀ hpos).mpr (hB'.tsum_le x)

private lemma lowerFrameBound_le_of_isBesselFamily [Nontrivial H] {v : ι → H} {A B : ℝ}
    (hv : IsBesselFamily 𝕜 v B)
    (hA : ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) :
    A ≤ B := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hpos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  exact le_of_mul_le_mul_right ((hA x₀).2.trans (hv.tsum_le x₀)) hpos

/-- On a nontrivial inner product space, any lower frame bound `A` of an `(A, B)`-Hilbert frame
satisfies `A ≤ optimalLowerFrameBound 𝕜 v`. -/
theorem IsHilbertFrame.le_optimalLowerFrameBound [Nontrivial H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    A ≤ optimalLowerFrameBound 𝕜 v := by
  obtain ⟨hA, _, hx⟩ := isHilbertFrame_iff.mp hf
  rw [optimalLowerFrameBound_def]
  exact le_csSup
    ⟨B, fun A' hA' ↦ lowerFrameBound_le_of_isBesselFamily hf.isBesselFamily hA'.2⟩
    ⟨hA.le, fun x ↦ ⟨(hx x).1, (hx x).2.1⟩⟩

/-- On a nontrivial inner product space, `0 < optimalLowerFrameBound 𝕜 v` for any Hilbert frame. -/
theorem IsHilbertFrame.optimalLowerFrameBound_pos [Nontrivial H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    0 < optimalLowerFrameBound 𝕜 v :=
  (isHilbertFrame_iff.mp hf).1.trans_le (IsHilbertFrame.le_optimalLowerFrameBound hf)

/-- On a nontrivial inner product space, `optimalLowerFrameBound 𝕜 v ≤ optimalUpperFrameBound 𝕜 v`
for any Hilbert frame `v`. -/
theorem IsHilbertFrame.optimalLowerFrameBound_le_optimalUpperFrameBound [Nontrivial H] {v : ι → H}
    {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    optimalLowerFrameBound 𝕜 v ≤ optimalUpperFrameBound 𝕜 v := by
  obtain ⟨hA, _, hx⟩ := isHilbertFrame_iff.mp hf
  rw [optimalLowerFrameBound_def]
  exact csSup_le ⟨A, hA.le, fun x ↦ ⟨(hx x).1, (hx x).2.1⟩⟩ fun A' hA' ↦
    lowerFrameBound_le_of_isBesselFamily
      (IsBesselFamily.isBesselFamily_optimalUpperFrameBound hf.isBesselFamily) hA'.2

/-- On a nontrivial inner product space, every `(A, B)`-Hilbert frame is itself an
`(optimalLowerFrameBound 𝕜 v, optimalUpperFrameBound 𝕜 v)`-Hilbert frame. -/
theorem IsHilbertFrame.isHilbertFrame_optimalBounds [Nontrivial H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsHilbertFrame 𝕜 v (optimalLowerFrameBound 𝕜 v) (optimalUpperFrameBound 𝕜 v) := by
  obtain ⟨hA, _, hx⟩ := isHilbertFrame_iff.mp hf
  have hv_opt := IsBesselFamily.isBesselFamily_optimalUpperFrameBound hf.isBesselFamily
  rw [isHilbertFrame_iff]
  refine ⟨IsHilbertFrame.optimalLowerFrameBound_pos hf,
    IsHilbertFrame.optimalLowerFrameBound_le_optimalUpperFrameBound hf,
    fun x ↦ ⟨hv_opt.summable x, ?_, hv_opt.tsum_le x⟩⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    rw [← le_div_iff₀ hpos, optimalLowerFrameBound_def]
    exact csSup_le ⟨A, hA.le, fun y ↦ ⟨(hx y).1, (hx y).2.1⟩⟩ fun A' hA' ↦
      (le_div_iff₀ hpos).mpr (hA'.2 x).2

/-- For an `A`-tight frame on a nontrivial inner product space,
`optimalLowerFrameBound 𝕜 v = A`. -/
theorem IsTightFrame.optimalLowerFrameBound_eq [Nontrivial H] {v : ι → H} {A : ℝ}
    (ht : IsTightFrame 𝕜 v A) :
    optimalLowerFrameBound 𝕜 v = A := by
  have hf : IsHilbertFrame 𝕜 v A A := isTightFrame_iff.mp ht
  exact le_antisymm
    ((IsHilbertFrame.optimalLowerFrameBound_le_optimalUpperFrameBound hf).trans
      (IsBesselFamily.optimalUpperFrameBound_le hf.isBesselFamily))
    (IsHilbertFrame.le_optimalLowerFrameBound hf)

/-- For an `A`-tight frame on a nontrivial inner product space,
`optimalUpperFrameBound 𝕜 v = A`. -/
theorem IsTightFrame.optimalUpperFrameBound_eq [Nontrivial H] {v : ι → H} {A : ℝ}
    (ht : IsTightFrame 𝕜 v A) :
    optimalUpperFrameBound 𝕜 v = A := by
  have hf : IsHilbertFrame 𝕜 v A A := isTightFrame_iff.mp ht
  exact le_antisymm (IsBesselFamily.optimalUpperFrameBound_le hf.isBesselFamily)
    ((IsHilbertFrame.le_optimalLowerFrameBound hf).trans
      (IsHilbertFrame.optimalLowerFrameBound_le_optimalUpperFrameBound hf))

/-- For a Parseval frame on a nontrivial inner product space,
`optimalLowerFrameBound 𝕜 v = 1`. -/
@[grind =]
theorem IsParsevalFrame.optimalLowerFrameBound_eq_one [Nontrivial H] {v : ι → H}
    (hp : IsParsevalFrame 𝕜 v) :
    optimalLowerFrameBound 𝕜 v = 1 := by
  have ht : IsTightFrame 𝕜 v 1 := isTightFrame_iff.mpr (isParsevalFrame_iff.mp hp)
  exact IsTightFrame.optimalLowerFrameBound_eq ht

/-- For a Parseval frame on a nontrivial inner product space,
`optimalUpperFrameBound 𝕜 v = 1`. -/
@[grind =]
theorem IsParsevalFrame.optimalUpperFrameBound_eq_one [Nontrivial H] {v : ι → H}
    (hp : IsParsevalFrame 𝕜 v) :
    optimalUpperFrameBound 𝕜 v = 1 := by
  have ht : IsTightFrame 𝕜 v 1 := isTightFrame_iff.mpr (isParsevalFrame_iff.mp hp)
  exact IsTightFrame.optimalUpperFrameBound_eq ht

end OptimalBounds

/-! ### Frame-Operator Norm Identities and Least-Squares Range Projection -/

section CompleteFrameAlgorithmBasic

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma analysisCLM_eq_of_isBesselFamily {v : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v B₁) (hv₂ : IsBesselFamily 𝕜 v B₂) :
    hv₁.analysisCLM = hv₂.analysisCLM := by
  ext x i
  simp

/-- The analysis operator `hf.isBesselFamily.analysisCLM` of an `(A, B)`-Hilbert frame is
`(√A)⁻¹`-antilipschitz. -/
theorem IsHilbertFrame.antilipschitz_analysisCLM {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    AntilipschitzWith (Real.toNNReal (Real.sqrt A))⁻¹
      hf.isBesselFamily.analysisCLM := by
  obtain ⟨hA, _, hx⟩ := isHilbertFrame_iff.mp hf
  refine hf.isBesselFamily.analysisCLM.antilipschitz_of_bound fun x ↦ ?_
  rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg A)]
  refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA)).mpr ?_
  rw [← Real.sqrt_sq (norm_nonneg (hf.isBesselFamily.analysisCLM x)),
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hA.le,
    hf.isBesselFamily.norm_analysisCLM_apply_sq]
  exact Real.sqrt_le_sqrt (hx x).2.1

variable [CompleteSpace H]

attribute [local instance]
  _root_.ContinuousLinearMap.realAlgebra _root_.ContinuousLinearMap.realIsScalarTower

private lemma frameCLM_eq_of_isBesselFamily {v : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v B₁) (hv₂ : IsBesselFamily 𝕜 v B₂) :
    hv₁.frameCLM = hv₂.frameCLM := by
  rw [_root_.InnerProductSpace.IsBesselFamily.frameCLM_def,
    _root_.InnerProductSpace.IsBesselFamily.frameCLM_def,
    _root_.InnerProductSpace.IsBesselFamily.synthesisCLM_def,
    _root_.InnerProductSpace.IsBesselFamily.synthesisCLM_def,
    analysisCLM_eq_of_isBesselFamily hv₁ hv₂]

/-- For a Bessel family `v` on a complete Hilbert space, the `S_v`-weighted norm coincides with the
`ℓ²` norm of the analysis coefficients: `hv.frameCLM.deformedNorm x = ‖hv.analysisCLM x‖`. -/
theorem IsBesselFamily.deformedNorm_frameCLM_eq_norm_analysisCLM {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (x : H) :
    hv.frameCLM.deformedNorm x = ‖hv.analysisCLM x‖ := by
  rw [PaperLib.ContinuousLinearMap.deformedNorm_eq_sqrt_re_inner_left
      (_root_.ContinuousLinearMap.nonneg_iff_isPositive.mpr hv.isPositive_frameCLM),
    hv.re_inner_frameCLM_self, ← hv.norm_analysisCLM_apply_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- For a Bessel family `v` on a complete Hilbert space, `‖hv.frameCLM‖ = ‖hv.analysisCLM‖ ^ 2`. -/
theorem IsBesselFamily.norm_frameCLM_eq_sq_norm_analysisCLM {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    ‖hv.frameCLM‖ = ‖hv.analysisCLM‖ ^ 2 := by
  rw [hv.frameCLM_def, hv.synthesisCLM_def, _root_.ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- **Optimal upper frame bound formula**: for any Bessel family `v` on a complete Hilbert space,
`optimalUpperFrameBound 𝕜 v = ‖hv.frameCLM‖`. -/
theorem IsBesselFamily.optimalUpperFrameBound_eq_norm_frameCLM {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    optimalUpperFrameBound 𝕜 v = ‖hv.frameCLM‖ := by
  refine le_antisymm ?_ ?_
  · have hv_norm : IsBesselFamily 𝕜 v ‖hv.frameCLM‖ := by
      rw [isBesselFamily_iff]
      refine ⟨norm_nonneg _, fun x ↦ ⟨hv.summable x, ?_⟩⟩
      rw [← hv.norm_analysisCLM_apply_sq, IsBesselFamily.norm_frameCLM_eq_sq_norm_analysisCLM hv,
        ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv.analysisCLM.le_opNorm x) 2
    exact IsBesselFamily.optimalUpperFrameBound_le hv_norm
  · have hv_opt := IsBesselFamily.isBesselFamily_optimalUpperFrameBound hv
    rw [frameCLM_eq_of_isBesselFamily hv hv_opt]
    exact hv_opt.norm_frameCLM_le

/-- For any Bessel family `v` on a complete Hilbert space,
`optimalUpperFrameBound 𝕜 v = ‖hv.analysisCLM‖ ^ 2`. -/
theorem IsBesselFamily.optimalUpperFrameBound_eq_sq_norm_analysisCLM {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    optimalUpperFrameBound 𝕜 v = ‖hv.analysisCLM‖ ^ 2 := by
  rw [IsBesselFamily.optimalUpperFrameBound_eq_norm_frameCLM hv,
    IsBesselFamily.norm_frameCLM_eq_sq_norm_analysisCLM hv]

/-- The frame operator `hf.isBesselFamily.frameCLM` of any `(A, B)`-Hilbert frame on a complete
Hilbert space is strictly positive. -/
theorem IsHilbertFrame.isStrictlyPositive_frameCLM {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsStrictlyPositive hf.isBesselFamily.frameCLM := by
  obtain ⟨hA, _, hx⟩ := isHilbertFrame_iff.mp hf
  refine _root_.ContinuousLinearMap.isStrictlyPositive_of_lowerFormBoundOn
    hf.isBesselFamily.isSelfAdjoint_frameCLM hA ?_
  rw [_root_.ContinuousLinearMap.lowerFormBoundOn_iff]
  intro x _
  rw [hf.isBesselFamily.re_inner_frameCLM_self]
  exact (hx x).2.1

/-- **Optimal lower frame bound formula**: for an `(A, B)`-Hilbert frame `v` on a complete
nontrivial Hilbert space, `optimalLowerFrameBound 𝕜 v = ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖⁻¹`. -/
theorem IsHilbertFrame.optimalLowerFrameBound_eq_inv_norm_frameEquiv_symm [Nontrivial H]
    {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) :
    optimalLowerFrameBound 𝕜 v = ‖(hf.frameEquiv.symm : H →L[𝕜] H)‖⁻¹ := by
  set S := hf.isBesselFamily.frameCLM
  set e := hf.frameEquiv
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hex₀ : e.symm x₀ ≠ 0 := fun h0 ↦ hx₀ (by simpa using congrArg e h0)
  have hnorm_pos : 0 < ‖(e.symm : H →L[𝕜] H)‖ := by
    have h1 : 0 < ‖(e.symm : H →L[𝕜] H) x₀‖ := norm_pos_iff.mpr hex₀
    have h2 := (e.symm : H →L[𝕜] H).le_opNorm x₀
    exact pos_of_mul_pos_left (h1.trans_le h2) (norm_nonneg x₀)
  refine le_antisymm ?_ ?_
  · have hf_opt := IsHilbertFrame.isHilbertFrame_optimalBounds hf
    have hsymm_eq : (e.symm : H →L[𝕜] H) = (hf_opt.frameEquiv.symm : H →L[𝕜] H) := by
      ext y
      apply e.injective
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply,
        show e = hf.frameEquiv from rfl, hf.frameEquiv_apply,
        frameCLM_eq_of_isBesselFamily hf.isBesselFamily hf_opt.isBesselFamily,
        hf_opt.frameCLM_frameEquiv_symm]
    have hle := hf_opt.norm_frameEquiv_symm_le
    rw [← hsymm_eq] at hle
    exact (le_inv_comm₀ (IsHilbertFrame.optimalLowerFrameBound_pos hf) hnorm_pos).mpr hle
  · have hS : IsStrictlyPositive S := IsHilbertFrame.isStrictlyPositive_frameCLM hf
    set R := _root_.ContinuousLinearMap.invSqrt S
    have hRR : (e.symm : H →L[𝕜] H) = R.adjoint.comp R := by
      ext y
      rw [_root_.ContinuousLinearMap.adjoint_invSqrt]
      apply e.injective
      rw [ContinuousLinearEquiv.coe_coe, e.apply_symm_apply,
        show e = hf.frameEquiv from rfl, hf.frameEquiv_apply]
      exact (DFunLike.congr_fun
        (_root_.ContinuousLinearMap.self_comp_invSqrt_comp_invSqrt hS) y).symm
    have hnormR : ‖(e.symm : H →L[𝕜] H)‖ = ‖R‖ ^ 2 := by
      rw [hRR, _root_.ContinuousLinearMap.norm_adjoint_comp_self, sq]
    rw [optimalLowerFrameBound_def]
    refine le_csSup
      ⟨B, fun A' hA' ↦ lowerFrameBound_le_of_isBesselFamily hf.isBesselFamily hA'.2⟩
      ⟨inv_nonneg.mpr hnorm_pos.le, fun x ↦ ⟨hf.isBesselFamily.summable x, ?_⟩⟩
    have hx_norm : ‖x‖ ≤ ‖R‖ * ‖hf.isBesselFamily.analysisCLM x‖ := by
      calc ‖x‖ = ‖R (CFC.sqrt S x)‖ := by
            rw [_root_.ContinuousLinearMap.invSqrt_apply_cfcSqrt hS]
        _ ≤ ‖R‖ * ‖CFC.sqrt S x‖ := R.le_opNorm _
        _ = ‖R‖ * S.deformedNorm x := by
            rw [← PaperLib.ContinuousLinearMap.deformedNorm_eq_norm_cfcSqrt hS.nonneg]
        _ = ‖R‖ * ‖hf.isBesselFamily.analysisCLM x‖ := by
            rw [IsBesselFamily.deformedNorm_frameCLM_eq_norm_analysisCLM hf.isBesselFamily]
    have hx_sq : ‖x‖ ^ 2 ≤ ‖(e.symm : H →L[𝕜] H)‖ * ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
      calc ‖x‖ ^ 2 ≤ (‖R‖ * ‖hf.isBesselFamily.analysisCLM x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg x) hx_norm 2
        _ = ‖(e.symm : H →L[𝕜] H)‖ * ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
            rw [mul_pow, ← hnormR, hf.isBesselFamily.norm_analysisCLM_apply_sq]
    exact (inv_mul_le_iff₀ hnorm_pos).mpr hx_sq

/-- For an `(A, B)`-Hilbert frame on a complete Hilbert space, the range of
`hf.isBesselFamily.analysisCLM` is a closed subspace of `ℓ²(ι, 𝕜)`. -/
theorem IsHilbertFrame.isClosed_range_analysisCLM {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    IsClosed
      (LinearMap.range hf.isBesselFamily.analysisCLM.toLinearMap : Set (lp (fun _ : ι ↦ 𝕜) 2)) := by
  rw [LinearMap.coe_range]
  exact (IsHilbertFrame.antilipschitz_analysisCLM hf).isClosed_range
    hf.isBesselFamily.analysisCLM.uniformContinuous

/-- Canonical least-squares frame approximation `S_v⁻¹ (T_v^* c) ∈ H` associated with an arbitrary
sequence `c : ℓ²(ι, 𝕜)`. -/
def IsHilbertFrame.leastSquaresApprox {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B)
    (c : lp (fun _ : ι ↦ 𝕜) 2) : H :=
  hf.frameEquiv.symm (hf.isBesselFamily.synthesisCLM c)

/-- Definitional equation for `PaperLib.InnerProductSpace.IsHilbertFrame.leastSquaresApprox`. -/
theorem IsHilbertFrame.leastSquaresApprox_def {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    IsHilbertFrame.leastSquaresApprox hf c =
      hf.frameEquiv.symm (hf.isBesselFamily.synthesisCLM c) := by
  rw [IsHilbertFrame.leastSquaresApprox]

/-- Normal equation `S_v (IsHilbertFrame.leastSquaresApprox hf c) = T_v^* c`. -/
@[simp, grind =]
theorem IsHilbertFrame.frameCLM_leastSquaresApprox {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hf.isBesselFamily.frameCLM (IsHilbertFrame.leastSquaresApprox hf c) =
      hf.isBesselFamily.synthesisCLM c :=
  hf.frameCLM_frameEquiv_symm (hf.isBesselFamily.synthesisCLM c)

/-- Exactness of `leastSquaresApprox` on true frame coefficients `T_v x`. -/
@[simp, grind =]
theorem IsHilbertFrame.leastSquaresApprox_analysisCLM {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    IsHilbertFrame.leastSquaresApprox hf (hf.isBesselFamily.analysisCLM x) = x := by
  rw [IsHilbertFrame.leastSquaresApprox_def,
    ← _root_.InnerProductSpace.IsBesselFamily.frameCLM_apply, hf.frameEquiv_symm_frameCLM]

/-- The least-squares residual `c - T_v (IsHilbertFrame.leastSquaresApprox hf c)` lies in
`ker T_v^*`. -/
@[simp, grind =]
theorem IsHilbertFrame.synthesisCLM_sub_analysisCLM_leastSquaresApprox {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hf.isBesselFamily.synthesisCLM
      (c - hf.isBesselFamily.analysisCLM (IsHilbertFrame.leastSquaresApprox hf c)) = 0 := by
  rw [map_sub, ← _root_.InnerProductSpace.IsBesselFamily.frameCLM_apply,
    IsHilbertFrame.frameCLM_leastSquaresApprox, sub_self]

/-- Orthogonality of the residual `c - T_v (IsHilbertFrame.leastSquaresApprox hf c)` to
`ran T_v`. -/
theorem IsHilbertFrame.inner_analysisCLM_sub_leastSquaresApprox {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (c : lp (fun _ : ι ↦ 𝕜) 2) (x : H) :
    ⟪hf.isBesselFamily.analysisCLM x,
      c - hf.isBesselFamily.analysisCLM (IsHilbertFrame.leastSquaresApprox hf c)⟫_𝕜 = 0 := by
  rw [← inner_conj_symm, ← hf.isBesselFamily.inner_synthesisCLM_left,
    IsHilbertFrame.synthesisCLM_sub_analysisCLM_leastSquaresApprox, inner_zero_left, map_zero]

/-- **Orthogonal range projection identity**: `T_v (IsHilbertFrame.leastSquaresApprox hf c)` equals
the orthogonal projection
`(LinearMap.range hf.isBesselFamily.analysisCLM.toLinearMap).starProjection c` in `ℓ²(ι, 𝕜)`. -/
theorem IsHilbertFrame.analysisCLM_leastSquaresApprox_eq_starProjection {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    have : CompleteSpace (LinearMap.range hf.isBesselFamily.analysisCLM.toLinearMap) :=
      (IsHilbertFrame.isClosed_range_analysisCLM hf).completeSpace_coe
    hf.isBesselFamily.analysisCLM (IsHilbertFrame.leastSquaresApprox hf c) =
      (LinearMap.range hf.isBesselFamily.analysisCLM.toLinearMap).starProjection c := by
  have : CompleteSpace (LinearMap.range hf.isBesselFamily.analysisCLM.toLinearMap) :=
    (IsHilbertFrame.isClosed_range_analysisCLM hf).completeSpace_coe
  dsimp only
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ⟨IsHilbertFrame.leastSquaresApprox hf c, rfl⟩ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x, rfl⟩
  exact IsHilbertFrame.inner_analysisCLM_sub_leastSquaresApprox hf c x

/-- **Pythagorean decomposition for least-squares frame approximation**: for every `c : ℓ²(ι, 𝕜)`
and `x : H`, `‖T_v x - c‖ ^ 2 = ‖T_v (x - x̃)‖ ^ 2 + ‖T_v x̃ - c‖ ^ 2` where
`x̃ = IsHilbertFrame.leastSquaresApprox hf c`. -/
theorem IsHilbertFrame.norm_analysisCLM_sub_sq_eq {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (c : lp (fun _ : ι ↦ 𝕜) 2) (x : H) :
    ‖hf.isBesselFamily.analysisCLM x - c‖ ^ 2 =
      ‖hf.isBesselFamily.analysisCLM (x - IsHilbertFrame.leastSquaresApprox hf c)‖ ^ 2 +
        ‖hf.isBesselFamily.analysisCLM (IsHilbertFrame.leastSquaresApprox hf c) - c‖ ^ 2 := by
  set u := hf.isBesselFamily.analysisCLM (x - IsHilbertFrame.leastSquaresApprox hf c)
  set w := hf.isBesselFamily.analysisCLM (IsHilbertFrame.leastSquaresApprox hf c) - c
  have horth : ⟪u, w⟫_𝕜 = 0 := by
    have hneg : w = -(c - hf.isBesselFamily.analysisCLM
        (IsHilbertFrame.leastSquaresApprox hf c)) := by
      simp [w]
    rw [hneg, inner_neg_right,
      IsHilbertFrame.inner_analysisCLM_sub_leastSquaresApprox hf c
        (x - IsHilbertFrame.leastSquaresApprox hf c),
      neg_zero]
  have hsum : u + w = hf.isBesselFamily.analysisCLM x - c := by
    simp only [u, w, map_sub]
    abel
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w horth
  rw [hsum] at hpyth
  simpa only [sq] using hpyth

/-- **Least-squares optimality**: `IsHilbertFrame.leastSquaresApprox hf c` minimizes `‖T_v x - c‖`
over all `x : H`. -/
theorem IsHilbertFrame.norm_analysisCLM_leastSquaresApprox_sub_le {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (c : lp (fun _ : ι ↦ 𝕜) 2) (x : H) :
    ‖hf.isBesselFamily.analysisCLM (IsHilbertFrame.leastSquaresApprox hf c) - c‖ ≤
      ‖hf.isBesselFamily.analysisCLM x - c‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [IsHilbertFrame.norm_analysisCLM_sub_sq_eq hf c x]
  exact le_add_of_nonneg_left (sq_nonneg _)

end CompleteFrameAlgorithmBasic

/-! ### Anisotropic Frame Witness on `EuclideanSpace ℂ (Fin 2)` -/

section FrameBoundsWitness

/-- Anisotropic orthogonal frame `(e₀, 2 e₁)` on `EuclideanSpace ℂ (Fin 2)` with optimal bounds
`A_opt = 1` and `B_opt = 4`. -/
def diagOneFourFrame : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

private lemma tsum_inner_diagOneFourFrame_sq (x : EuclideanSpace ℂ (Fin 2)) :
    (∑' i : Fin 2, ‖⟪diagOneFourFrame i, x⟫_ℂ‖ ^ 2) = ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 := by
  rw [tsum_fintype, Fin.sum_univ_two]
  have h0 : ⟪diagOneFourFrame 0, x⟫_ℂ = x 0 := by
    simp [diagOneFourFrame, PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : ⟪diagOneFourFrame 1, x⟫_ℂ = 2 * x 1 := by
    simp [diagOneFourFrame, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]
    ring
  rw [h0, h1, norm_mul, RCLike.norm_ofNat, mul_pow]
  ring

/-- `diagOneFourFrame` is a `(1, 4)`-Hilbert frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isHilbertFrame_diagOneFourFrame : IsHilbertFrame ℂ diagOneFourFrame 1 4 := by
  rw [isHilbertFrame_iff]
  refine ⟨zero_lt_one, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
  · rw [one_mul, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, tsum_inner_diagOneFourFrame_sq]
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2
    nlinarith [sq_nonneg ‖x 1‖]
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, tsum_inner_diagOneFourFrame_sq]
    change ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 ≤ 4 * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
    nlinarith [sq_nonneg ‖x 0‖]

/-- The optimal lower frame bound of `diagOneFourFrame` is `1`. -/
@[simp, grind =]
theorem optimalLowerFrameBound_diagOneFourFrame :
    optimalLowerFrameBound ℂ diagOneFourFrame = 1 := by
  refine le_antisymm ?_
    (IsHilbertFrame.le_optimalLowerFrameBound isHilbertFrame_diagOneFourFrame)
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hf_opt := IsHilbertFrame.isHilbertFrame_optimalBounds isHilbertFrame_diagOneFourFrame
  have hlo := ((isHilbertFrame_iff.mp hf_opt).2.2 e₀).2.1
  rw [he₀, one_pow, mul_one, tsum_inner_diagOneFourFrame_sq] at hlo
  simpa [e₀] using hlo

/-- The optimal upper frame bound of `diagOneFourFrame` is `4`. -/
@[simp, grind =]
theorem optimalUpperFrameBound_diagOneFourFrame :
    optimalUpperFrameBound ℂ diagOneFourFrame = 4 := by
  refine le_antisymm
    (IsBesselFamily.optimalUpperFrameBound_le isHilbertFrame_diagOneFourFrame.isBesselFamily) ?_
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hhi := (IsBesselFamily.isBesselFamily_optimalUpperFrameBound
    isHilbertFrame_diagOneFourFrame.isBesselFamily).tsum_le e₁
  rw [he₁, one_pow, mul_one, tsum_inner_diagOneFourFrame_sq] at hhi
  simpa [e₁] using hhi

end FrameBoundsWitness

end PaperLib.InnerProductSpace
