module

public import PaperLib.Combinatorics.SpectralGraph.NetworkSheaf.Basic
public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Network Subcomplexes, Relative Cohomology, and Weighted Hodge Extensions

General weighted Hodge theory for bounded operators between complete real Hilbert spaces and its
specialization to directed network sheaves equipped with a boundary subcomplex `B`:
* Part 1 (complete real Hilbert spaces `E₀, E₁`): `metricLaplacian`, coercivity criteria, closed
  range, `weightedDiffusiveOp`, `weightedHarmonicProj`, `M`-orthogonal Hodge decomposition and
  quotient isomorphism, `weightedHarmonic_tfae`, weighted Penrose identities, and coincidence with
  `ContinuousLinearMap.moorePenrose` when `M = 1`.
* Part 2 (directed network sheaves with boundary subcomplexes `B`): `NetworkSubcomplex`,
  `piLpSplitEquiv`, `cochain0SplitEquiv`, `cochain1SplitEquiv`, block-triangular `splitCoboundary`
  (`δ^{BU} = 0`), `relH0`, `relH1`, `blockMetric`, `splitLaplacian`, `relLaplacian` (`L^{UU}`),
  `diffusiveOp`, `harmonicProj`, `IsHarmonicExtension`, `harmonicExtension_existsUnique`,
  `harmonicExtension_tfae`, `extensionResidual_eq_harmonicProj`, and `relHarmonicQuotientEquiv`.

## Main definitions

* `PaperLib.NetworkSheaf.metricLaplacian`, `PaperLib.NetworkSheaf.weightedDiffusiveOp`,
  `PaperLib.NetworkSheaf.weightedHarmonicProj`,
  `PaperLib.NetworkSheaf.weightedHarmonicQuotientEquiv`.
* `PaperLib.NetworkSheaf.NetworkSubcomplex`, `PaperLib.NetworkSheaf.FreeZeroCochain`,
  `PaperLib.NetworkSheaf.BoundaryZeroCochain`, `PaperLib.NetworkSheaf.FreeOneCochain`,
  `PaperLib.NetworkSheaf.BoundaryOneCochain`, `PaperLib.NetworkSheaf.piLpSplitEquiv`,
  `PaperLib.NetworkSheaf.cochain0SplitEquiv`, `PaperLib.NetworkSheaf.cochain1SplitEquiv`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf.splitCoboundary`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.relCoboundary`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.boundaryToFreeCoboundary`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.boundaryCoboundary`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.relH0`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.relH1`, `PaperLib.NetworkSheaf.blockMetric`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.splitLaplacian`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.relLaplacian`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.diffusiveOp`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.harmonicProj`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.IsHarmonicExtension`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.relHarmonicQuotientEquiv`.

## Main results

* `PaperLib.NetworkSheaf.isStrictlyPositive_metricLaplacian_iff_isUnit`,
  `PaperLib.NetworkSheaf.isStrictlyPositive_metricLaplacian_of_forall_norm_le`,
  `PaperLib.NetworkSheaf.isStrictlyPositive_metricLaplacian_iff_forall_norm_le`,
  `PaperLib.NetworkSheaf.isClosed_range_of_isStrictlyPositive_metricLaplacian`,
  `PaperLib.NetworkSheaf.isStrictlyPositive_metricLaplacian_of_finiteDimensional`,
  `PaperLib.NetworkSheaf.isStrictlyPositive_metricLaplacian_iff_ker_eq_bot`.
* `PaperLib.NetworkSheaf.weightedDiffusiveOp_comp_self`,
  `PaperLib.NetworkSheaf.weightedHarmonicProj_comp_self`,
  `PaperLib.NetworkSheaf.weightedHarmonicProj_comp_idem`,
  `PaperLib.NetworkSheaf.adjoint_comp_metric_comp_weightedHarmonicProj`,
  `PaperLib.NetworkSheaf.inner_map_metric_weightedHarmonicProj`,
  `PaperLib.NetworkSheaf.weightedHarmonicProj_eq_zero_iff`,
  `PaperLib.NetworkSheaf.metric_comp_weightedHarmonicProj_eq`,
  `PaperLib.NetworkSheaf.isCompl_range_self_range_weightedHarmonicProj`,
  `PaperLib.NetworkSheaf.weightedHarmonic_tfae`,
  `PaperLib.NetworkSheaf.eq_neg_weightedDiffusiveOp_of_forall_inner_le`,
  `PaperLib.NetworkSheaf.weightedDiffusiveOp_isLeastSquares`,
  `PaperLib.NetworkSheaf.eq_weightedDiffusiveOp_of_forall_inner_sub_le`,
  `PaperLib.NetworkSheaf.weightedDiffusiveOp_weightedPenrose`,
  `PaperLib.NetworkSheaf.weightedDiffusiveOp_unique_of_weightedPenrose`,
  `PaperLib.NetworkSheaf.weightedDiffusiveOp_one_eq_moorePenrose`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf.boundaryOfFreeCoboundary_eq_zero`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.splitCoboundary_eq_blockOp`,
  `PaperLib.NetworkSheaf.isSelfAdjoint_blockMetric_iff`,
  `PaperLib.NetworkSheaf.isStrictlyPositive_blockMetric_iff`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.splitLaplacian_blockMetric`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.isStrictlyPositive_relLaplacian_iff_isUnit`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.isStrictlyPositive_relLaplacian_iff_forall_norm_le`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.isStrictlyPositive_relLaplacian_iff_relH0_eq_bot`.
* `PaperLib.NetworkSheaf.DirectedNetworkSheaf.harmonicExtension_existsUnique`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.weightedNormSq_add_eq_of_isHarmonicExtension`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.harmonicExtension_tfae`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.extensionResidual_eq_harmonicProj`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.extensionResidual_eq_zero_iff_relH1_mk_eq_zero`,
  `PaperLib.NetworkSheaf.DirectedNetworkSheaf.isCompl_range_relCoboundary_range_harmonicProj`.

## References

* L.-H. Lim, *Hodge Laplacians on Graphs*, SIAM Rev. 62 (2020), no. 3, 685–715,
  doi:10.1137/18m1223101.
* J. Hansen and R. Ghrist, *Toward a spectral theory of cellular sheaves*,
  J. Appl. Comput. Topol. 3 (2019), no. 4, 315–358, doi:10.1007/s41468-019-00038-7.
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics, vol. 170,
  Springer, New York, 1997, doi:10.1007/978-1-4612-0647-7.
-/

public section
noncomputable section

open scoped InnerProductSpace

namespace PaperLib.NetworkSheaf

private lemma isStrictlyPositive_clm_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : IsStrictlyPositive (1 : H →L[ℝ] H) :=
  isUnit_one.isStrictlyPositive
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)

private lemma comp_ringInverse_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →L[ℝ] H} (hL : IsStrictlyPositive L) (x : H) :
    L (Ring.inverse L x) = x := by
  simpa [ContinuousLinearMap.mul_def] using
    DFunLike.congr_fun (Ring.mul_inverse_cancel L hL.isUnit) x

private lemma ringInverse_comp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →L[ℝ] H} (hL : IsStrictlyPositive L) (x : H) :
    Ring.inverse L (L x) = x := by
  simpa [ContinuousLinearMap.mul_def] using
    DFunLike.congr_fun (Ring.inverse_mul_cancel L hL.isUnit) x

/-! ### Part 1: General Weighted Relative Hodge Theory on Hilbert Spaces -/

section GeneralWeightedHodge

variable {E₀ E₁ : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [CompleteSpace E₀]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- The `M`-weighted Laplacian `D† ∘L M ∘L D : E₀ →L[ℝ] E₀`. -/
def metricLaplacian (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) : E₀ →L[ℝ] E₀ := D.adjoint ∘L M ∘L D

/-- Definitional unfolding of `metricLaplacian`. -/
theorem metricLaplacian_def (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) :
    metricLaplacian D M = D.adjoint ∘L M ∘L D := by rfl

/-- Pointwise evaluation of `metricLaplacian D M`. -/
@[simp, grind =] theorem metricLaplacian_apply (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) (x : E₀) :
    metricLaplacian D M x = D.adjoint (M (D x)) := by rfl

/-- `metricLaplacian D M` is self-adjoint whenever `M` is self-adjoint. -/
theorem isSelfAdjoint_metricLaplacian (D : E₀ →L[ℝ] E₁) {M : E₁ →L[ℝ] E₁}
    (hM : IsSelfAdjoint M) : IsSelfAdjoint (metricLaplacian D M) := by
  rw [metricLaplacian_def, ContinuousLinearMap.isSelfAdjoint_iff',
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, hM.adjoint_eq, ContinuousLinearMap.comp_assoc]

/-- Quadratic form identity `⟪x, metricLaplacian D M x⟫ = ⟪D x, M (D x)⟫`. -/
theorem inner_metricLaplacian_self (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) (x : E₀) :
    ⟪x, metricLaplacian D M x⟫_ℝ = ⟪D x, M (D x)⟫_ℝ := by
  rw [metricLaplacian_apply, ContinuousLinearMap.adjoint_inner_right]

/-- `metricLaplacian D M` is positive whenever `M` is positive. -/
theorem isPositive_metricLaplacian (D : E₀ →L[ℝ] E₁) {M : E₁ →L[ℝ] E₁} (hM : M.IsPositive) :
    (metricLaplacian D M).IsPositive := hM.adjoint_conj D

/-- For positive `M`, `metricLaplacian D M` is strictly positive iff it is a bounded unit. -/
theorem isStrictlyPositive_metricLaplacian_iff_isUnit (D : E₀ →L[ℝ] E₁) {M : E₁ →L[ℝ] E₁}
    (hM : M.IsPositive) :
    IsStrictlyPositive (metricLaplacian D M) ↔ IsUnit (metricLaplacian D M) := by
  rw [IsStrictlyPositive.iff_of_unital]
  exact and_iff_right
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_metricLaplacian D hM))

/-- If `M` is strictly positive and `c * ‖x‖ ≤ ‖D x‖` (`0 < c`), then `metricLaplacian D M` is
strictly positive. -/
theorem isStrictlyPositive_metricLaplacian_of_forall_norm_le {D : E₀ →L[ℝ] E₁} {M : E₁ →L[ℝ] E₁}
    (hM : IsStrictlyPositive M) (hD : ∃ c : ℝ, 0 < c ∧ ∀ x : E₀, c * ‖x‖ ≤ ‖D x‖) :
    IsStrictlyPositive (metricLaplacian D M) := by
  obtain ⟨hMsa, α, hα, hMcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hM
  obtain ⟨c, hc, hDcoer⟩ := hD
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨isSelfAdjoint_metricLaplacian D hMsa, α * c ^ 2, mul_pos hα (sq_pos_of_pos hc), fun x ↦ ?_⟩
  rw [inner_metricLaplacian_self]
  have h1 : (c * ‖x‖) ^ 2 ≤ ‖D x‖ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg x)) (hDcoer x) 2
  calc α * c ^ 2 * ‖x‖ ^ 2 = α * (c * ‖x‖) ^ 2 := by ring
    _ ≤ α * ‖D x‖ ^ 2 := mul_le_mul_of_nonneg_left h1 hα.le
    _ ≤ ⟪D x, M (D x)⟫_ℝ := by simpa using hMcoer (D x)

/-- Strict positivity of `metricLaplacian D M` iff `D` is bounded below (for strictly positive
`M`). -/
theorem isStrictlyPositive_metricLaplacian_iff_forall_norm_le {D : E₀ →L[ℝ] E₁}
    {M : E₁ →L[ℝ] E₁} (hM : IsStrictlyPositive M) :
    IsStrictlyPositive (metricLaplacian D M) ↔ ∃ c : ℝ, 0 < c ∧ ∀ x : E₀, c * ‖x‖ ≤ ‖D x‖ := by
  refine ⟨fun hL ↦ ?_, isStrictlyPositive_metricLaplacian_of_forall_norm_le hM⟩
  obtain ⟨_, β, hβ, hLcoer⟩ := ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hL
  set K : ℝ := ‖M‖ + 1; have hK : 0 < K := by positivity
  refine ⟨Real.sqrt (β / K), Real.sqrt_pos.mpr (div_pos hβ hK), fun x ↦ ?_⟩
  have h1 : β * ‖x‖ ^ 2 ≤ ⟪D x, M (D x)⟫_ℝ := by rw [← inner_metricLaplacian_self]; exact hLcoer x
  have h2 : ⟪D x, M (D x)⟫_ℝ ≤ K * ‖D x‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)).trans
        (by nlinarith [sq_nonneg ‖D x‖])
  have h3 : (Real.sqrt (β / K) * ‖x‖) ^ 2 ≤ ‖D x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_pos hβ hK).le, div_mul_eq_mul_div, div_le_iff₀ hK]
    nlinarith [h1.trans h2]
  exact le_of_sq_le_sq h3 (norm_nonneg _)

omit [CompleteSpace E₁] in
/-- Any bounded operator bounded below on a complete space has closed range. -/
theorem isClosed_range_of_forall_norm_le {D : E₀ →L[ℝ] E₁}
    (hD : ∃ c : ℝ, 0 < c ∧ ∀ x : E₀, c * ‖x‖ ≤ ‖D x‖) : IsClosed (D.range : Set E₁) := by
  obtain ⟨c, hc, hcoer⟩ := hD
  exact (AddMonoidHomClass.antilipschitz_of_bound D (K := Real.toNNReal c⁻¹) fun x ↦ by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hcoer x).isClosed_range D.uniformContinuous

/-- If `M` and `metricLaplacian D M` are strictly positive, then `D` has closed range. -/
theorem isClosed_range_of_isStrictlyPositive_metricLaplacian {D : E₀ →L[ℝ] E₁}
    {M : E₁ →L[ℝ] E₁} (hM : IsStrictlyPositive M)
    (hL : IsStrictlyPositive (metricLaplacian D M)) : IsClosed (D.range : Set E₁) :=
  isClosed_range_of_forall_norm_le
    ((isStrictlyPositive_metricLaplacian_iff_forall_norm_le hM).mp hL)

/-- On finite-dimensional `E₀`, injectivity of `D` and strict positivity of `M` imply strict
positivity of `metricLaplacian D M`. -/
theorem isStrictlyPositive_metricLaplacian_of_finiteDimensional [FiniteDimensional ℝ E₀]
    {D : E₀ →L[ℝ] E₁} {M : E₁ →L[ℝ] E₁} (hM : IsStrictlyPositive M)
    (hker : LinearMap.ker D.toLinearMap = ⊥) : IsStrictlyPositive (metricLaplacian D M) := by
  refine isStrictlyPositive_metricLaplacian_of_forall_norm_le hM ?_
  have hinj : Function.Injective D.toLinearMap := LinearMap.ker_eq_bot.mp hker
  have : FiniteDimensional ℝ D.range := Module.Finite.range D.toLinearMap
  let invCLM : D.range →L[ℝ] E₀ :=
    (LinearEquiv.ofInjective D.toLinearMap hinj).symm.toLinearMap.toContinuousLinearMap
  refine ⟨(‖invCLM‖ + 1)⁻¹, by positivity, fun x ↦ ?_⟩
  have hleft : invCLM ⟨D x, LinearMap.mem_range_self _ x⟩ = x :=
    (LinearEquiv.ofInjective D.toLinearMap hinj).symm_apply_apply x
  have hnorm : ‖x‖ ≤ (‖invCLM‖ + 1) * ‖D x‖ := by
    calc ‖x‖ = ‖invCLM ⟨D x, LinearMap.mem_range_self _ x⟩‖ := by rw [hleft]
      _ ≤ ‖invCLM‖ * ‖(⟨D x, LinearMap.mem_range_self _ x⟩ : D.range)‖ := invCLM.le_opNorm _
      _ ≤ (‖invCLM‖ + 1) * ‖D x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rwa [inv_mul_le_iff₀ (by positivity)]

/-- Finite-dimensional characterization: `IsStrictlyPositive (metricLaplacian D M)` iff
`LinearMap.ker D.toLinearMap = ⊥` when `IsStrictlyPositive M`. -/
theorem isStrictlyPositive_metricLaplacian_iff_ker_eq_bot [FiniteDimensional ℝ E₀]
    {D : E₀ →L[ℝ] E₁} {M : E₁ →L[ℝ] E₁} (hM : IsStrictlyPositive M) :
    IsStrictlyPositive (metricLaplacian D M) ↔ LinearMap.ker D.toLinearMap = ⊥ := by
  refine ⟨fun hL ↦ ?_, isStrictlyPositive_metricLaplacian_of_finiteDimensional hM⟩
  obtain ⟨c, hc, hcoer⟩ := (isStrictlyPositive_metricLaplacian_iff_forall_norm_le hM).mp hL
  rw [LinearMap.ker_eq_bot']; intro x hx
  have hcx : c * ‖x‖ ≤ ‖D x‖ := hcoer x
  have hx0 : D x = 0 := hx; rw [hx0, norm_zero] at hcx
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hcx hc) (norm_nonneg x))

/-- The weighted diffusive operator `(D† ∘L M ∘L D)⁻¹ ∘L D† ∘L M : E₁ →L[ℝ] E₀`. -/
def weightedDiffusiveOp (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) : E₁ →L[ℝ] E₀ :=
  Ring.inverse (metricLaplacian D M) ∘L D.adjoint ∘L M

/-- Definitional unfolding of `weightedDiffusiveOp`. -/
theorem weightedDiffusiveOp_def (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) :
    weightedDiffusiveOp D M = Ring.inverse (metricLaplacian D M) ∘L D.adjoint ∘L M := by rfl

/-- Pointwise evaluation of `weightedDiffusiveOp D M`. -/
@[simp, grind =] theorem weightedDiffusiveOp_apply (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) (c : E₁) :
    weightedDiffusiveOp D M c = Ring.inverse (metricLaplacian D M) (D.adjoint (M c)) := by rfl

/-- The weighted harmonic projector `1 - D ∘L weightedDiffusiveOp D M : E₁ →L[ℝ] E₁`. -/
def weightedHarmonicProj (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) : E₁ →L[ℝ] E₁ :=
  1 - D ∘L weightedDiffusiveOp D M

/-- Definitional unfolding of `weightedHarmonicProj`. -/
theorem weightedHarmonicProj_def (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) :
    weightedHarmonicProj D M = 1 - D ∘L weightedDiffusiveOp D M := by rfl

/-- Pointwise evaluation of `weightedHarmonicProj D M`. -/
@[simp, grind =] theorem weightedHarmonicProj_apply (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁) (c : E₁) :
    weightedHarmonicProj D M c = c - D (weightedDiffusiveOp D M c) := by rfl

/-- Algebraic decomposition `y = D (weightedDiffusiveOp D M y) + weightedHarmonicProj D M y`. -/
theorem eq_map_weightedDiffusiveOp_add_weightedHarmonicProj (D : E₀ →L[ℝ] E₁) (M : E₁ →L[ℝ] E₁)
    (y : E₁) : y = D (weightedDiffusiveOp D M y) + weightedHarmonicProj D M y := by
  rw [weightedHarmonicProj_apply, add_sub_cancel]

section WeightedProjectorAlgebra

variable {D : E₀ →L[ℝ] E₁} {M : E₁ →L[ℝ] E₁} (hL : IsStrictlyPositive (metricLaplacian D M))
include hL

/-- Left-inverse identity `weightedDiffusiveOp D M ∘L D = 1`. -/
theorem weightedDiffusiveOp_comp_self : weightedDiffusiveOp D M ∘L D = 1 := by
  rw [weightedDiffusiveOp_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]
  exact Ring.inverse_mul_cancel (metricLaplacian D M) hL.isUnit

/-- Pointwise left-inverse identity `weightedDiffusiveOp D M (D x) = x`. -/
@[grind =] theorem weightedDiffusiveOp_apply_self (x : E₀) :
    weightedDiffusiveOp D M (D x) = x := DFunLike.congr_fun (weightedDiffusiveOp_comp_self hL) x

/-- Annihilation identity `weightedHarmonicProj D M ∘L D = 0`. -/
theorem weightedHarmonicProj_comp_self : weightedHarmonicProj D M ∘L D = 0 := by
  ext x; simp [weightedHarmonicProj_apply, weightedDiffusiveOp_apply_self hL]

/-- Pointwise annihilation `weightedHarmonicProj D M (D x) = 0`. -/
@[grind =] theorem weightedHarmonicProj_apply_self (x : E₀) :
    weightedHarmonicProj D M (D x) = 0 := DFunLike.congr_fun (weightedHarmonicProj_comp_self hL) x

/-- Idempotence `weightedHarmonicProj D M ∘L weightedHarmonicProj D M =
weightedHarmonicProj D M`. -/
theorem weightedHarmonicProj_comp_idem :
    weightedHarmonicProj D M ∘L weightedHarmonicProj D M = weightedHarmonicProj D M := by
  ext c
  rw [ContinuousLinearMap.comp_apply, weightedHarmonicProj_apply, weightedHarmonicProj_apply,
    map_sub, weightedDiffusiveOp_apply_self hL, sub_self, map_zero, sub_zero]

/-- Pointwise idempotence of `weightedHarmonicProj D M`. -/
theorem weightedHarmonicProj_apply_idem (c : E₁) :
    weightedHarmonicProj D M (weightedHarmonicProj D M c) = weightedHarmonicProj D M c :=
  DFunLike.congr_fun (weightedHarmonicProj_comp_idem hL) c

/-- Kernel-image containment `D† ∘L M ∘L weightedHarmonicProj D M = 0`. -/
theorem adjoint_comp_metric_comp_weightedHarmonicProj :
    D.adjoint ∘L M ∘L weightedHarmonicProj D M = 0 := by
  ext c
  simp only [ContinuousLinearMap.comp_apply, weightedHarmonicProj_apply, map_sub,
    weightedDiffusiveOp_apply, zero_apply]
  change D.adjoint (M c) -
    (metricLaplacian D M) (Ring.inverse (metricLaplacian D M) (D.adjoint (M c))) = 0
  rw [comp_ringInverse_apply hL, sub_self]

/-- Weighted orthogonality `⟪D x, M (weightedHarmonicProj D M c)⟫ = 0`. -/
theorem inner_map_metric_weightedHarmonicProj (x : E₀) (c : E₁) :
    ⟪D x, M (weightedHarmonicProj D M c)⟫_ℝ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right D]
  have h0 := DFunLike.congr_fun (adjoint_comp_metric_comp_weightedHarmonicProj hL) c
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h0; rw [h0, inner_zero_right]

/-- The harmonic projector vanishes at `c` iff `c ∈ LinearMap.range D.toLinearMap`. -/
theorem weightedHarmonicProj_eq_zero_iff (c : E₁) :
    weightedHarmonicProj D M c = 0 ↔ c ∈ LinearMap.range D.toLinearMap := by
  refine ⟨fun hc ↦ ⟨weightedDiffusiveOp D M c, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · rw [weightedHarmonicProj_apply, sub_eq_zero] at hc; exact hc.symm
  · change D x = c at hx; rw [← hx]; exact weightedHarmonicProj_apply_self hL x

/-- `M`-self-adjointness `M ∘L weightedHarmonicProj D M = (weightedHarmonicProj D M)† ∘L M`. -/
theorem metric_comp_weightedHarmonicProj_eq (hMsa : IsSelfAdjoint M) :
    M ∘L weightedHarmonicProj D M = (weightedHarmonicProj D M).adjoint ∘L M := by
  have hinv_sa : (Ring.inverse (metricLaplacian D M)).adjoint =
      Ring.inverse (metricLaplacian D M) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (ContinuousLinearMap.IsStrictlyPositive.ringInverse hL).nonneg).isSelfAdjoint.adjoint_eq
  rw [weightedHarmonicProj_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id, map_sub, ← ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_one, ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp, weightedDiffusiveOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hinv_sa,
    ContinuousLinearMap.adjoint_adjoint, hMsa.adjoint_eq]
  simp only [ContinuousLinearMap.comp_assoc]

/-- Inner-product `M`-self-adjointness of `weightedHarmonicProj D M`. -/
theorem inner_weightedHarmonicProj_metric (hMsa : IsSelfAdjoint M) (u v : E₁) :
    ⟪weightedHarmonicProj D M u, M v⟫_ℝ = ⟪u, M (weightedHarmonicProj D M v)⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.comp_apply (weightedHarmonicProj D M).adjoint M v,
    ← metric_comp_weightedHarmonicProj_eq hL hMsa, ContinuousLinearMap.comp_apply]

/-- Range of `weightedHarmonicProj D M` equals `ker (D† ∘L M)`. -/
theorem range_weightedHarmonicProj_eq_ker :
    LinearMap.range (weightedHarmonicProj D M).toLinearMap =
      LinearMap.ker (D.adjoint ∘L M).toLinearMap := by
  ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hy ↦ ⟨y, ?_⟩⟩
  · change weightedHarmonicProj D M c = y at hc; rw [← hc]
    exact DFunLike.congr_fun (adjoint_comp_metric_comp_weightedHarmonicProj hL) c
  · rw [weightedHarmonicProj_apply, weightedDiffusiveOp_apply,
      ← ContinuousLinearMap.comp_apply D.adjoint M y, hy, map_zero, map_zero, sub_zero]

/-- `weightedHarmonicProj D M` fixes `y` iff `y ∈ ker (D† ∘L M)`. -/
theorem weightedHarmonicProj_apply_eq_self_iff (y : E₁) :
    weightedHarmonicProj D M y = y ↔ y ∈ LinearMap.ker (D.adjoint ∘L M).toLinearMap := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [← range_weightedHarmonicProj_eq_ker hL]; exact ⟨y, hy⟩
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply] at hy
    rw [weightedHarmonicProj_apply, weightedDiffusiveOp_apply, hy, map_zero, map_zero, sub_zero]

/-- Complementary direct-sum decomposition `E₁ = im D ⊕ im (weightedHarmonicProj D M)`. -/
theorem isCompl_range_self_range_weightedHarmonicProj :
    IsCompl (LinearMap.range D.toLinearMap)
      (LinearMap.range (weightedHarmonicProj D M).toLinearMap) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; refine ⟨?_, ?_⟩
  · rw [Submodule.eq_bot_iff]; rintro y ⟨⟨x, hx⟩, ⟨c, hc⟩⟩
    change D x = y at hx; change weightedHarmonicProj D M c = y at hc
    have h0 := weightedHarmonicProj_apply_self hL x
    rwa [hx, ← hc, weightedHarmonicProj_apply_idem hL c, hc] at h0
  · rw [Submodule.eq_top_iff']; intro y; rw [Submodule.mem_sup]
    exact ⟨D (weightedDiffusiveOp D M y), LinearMap.mem_range_self _ _,
      weightedHarmonicProj D M y, LinearMap.mem_range_self _ _,
      (eq_map_weightedDiffusiveOp_add_weightedHarmonicProj D M y).symm⟩

/-- Quotient projection restricts to `im (weightedHarmonicProj D M) ≃ₗ[ℝ] E₁ ⧸ im D`. -/
def weightedHarmonicQuotientEquiv :
    LinearMap.range (weightedHarmonicProj D M).toLinearMap ≃ₗ[ℝ]
      (E₁ ⧸ LinearMap.range D.toLinearMap) where
  toLinearMap := (LinearMap.range D.toLinearMap).mkQ.comp
    (LinearMap.range (weightedHarmonicProj D M).toLinearMap).subtype
  invFun := (LinearMap.range D.toLinearMap).liftQ
    ((weightedHarmonicProj D M).toLinearMap.codRestrict
      (LinearMap.range (weightedHarmonicProj D M).toLinearMap) fun c ↦ ⟨c, rfl⟩) fun c hc ↦ by
      rw [LinearMap.mem_ker]; apply Subtype.ext
      exact (weightedHarmonicProj_eq_zero_iff hL c).mpr hc
  left_inv y := by
    obtain ⟨c, hc⟩ := y.2; apply Subtype.ext; change weightedHarmonicProj D M y.1 = y.1
    rw [← hc]; exact weightedHarmonicProj_apply_idem hL c
  right_inv q := by
    refine Quotient.inductionOn' q fun c ↦ ?_
    change Submodule.Quotient.mk (weightedHarmonicProj D M c) = Submodule.Quotient.mk c
    rw [Submodule.Quotient.eq, weightedHarmonicProj_apply, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)

/-- Evaluation of `weightedHarmonicQuotientEquiv` returns `⟦y.1⟧`. -/
@[simp, grind =] theorem weightedHarmonicQuotientEquiv_apply
    (y : LinearMap.range (weightedHarmonicProj D M).toLinearMap) :
    weightedHarmonicQuotientEquiv hL y = Submodule.Quotient.mk y.1 := by rfl

/-- Evaluation of `(weightedHarmonicQuotientEquiv hL).symm` on `⟦c⟧` returns
`weightedHarmonicProj D M c`. -/
@[simp, grind =] theorem weightedHarmonicQuotientEquiv_symm_mk (c : E₁) :
    ((weightedHarmonicQuotientEquiv hL).symm (Submodule.Quotient.mk c) : E₁) =
      weightedHarmonicProj D M c := by rfl

end WeightedProjectorAlgebra

section VariationalAndPenrose

variable {D : E₀ →L[ℝ] E₁} {M : E₁ →L[ℝ] E₁}

/-- Exact quadratic expansion around any solution `z` of `(D† ∘L M ∘L D) z + D† (M c) = 0`. -/
theorem inner_map_add_eq_of_metricLaplacian_add_eq (hMsa : IsSelfAdjoint M)
    {c : E₁} {z : E₀} (hz : metricLaplacian D M z + D.adjoint (M c) = 0) (w : E₀) :
    ⟪D w + c, M (D w + c)⟫_ℝ = ⟪D z + c, M (D z + c)⟫_ℝ + ⟪D (w - z), M (D (w - z))⟫_ℝ := by
  have hsplit : D w + c = (D z + c) + D (w - z) := by rw [map_sub]; abel
  have hcross : ⟪D (w - z), M (D z + c)⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right D, map_add, map_add]
    change ⟪w - z, metricLaplacian D M z + D.adjoint (M c)⟫_ℝ = 0; rw [hz, inner_zero_right]
  have hcross' : ⟪D z + c, M (D (w - z))⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left M, hMsa.adjoint_eq, real_inner_comm, hcross]
  rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, hcross, hcross']; ring

/-- Three-way variational equivalence for `M`-weighted harmonic minimization. -/
theorem weightedHarmonic_tfae (hM : M.IsPositive)
    (hL : IsStrictlyPositive (metricLaplacian D M)) (c : E₁) (z : E₀) :
    [ metricLaplacian D M z + D.adjoint (M c) = 0,
      ∀ w : E₀, ⟪D z + c, M (D z + c)⟫_ℝ ≤ ⟪D w + c, M (D w + c)⟫_ℝ,
      z = -weightedDiffusiveOp D M c ].TFAE := by
  tfae_have 1 ↔ 3 := by
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have h2 := congrArg (⇑(Ring.inverse (metricLaplacian D M))) (eq_neg_of_add_eq_zero_left hz)
      rw [ringInverse_comp_apply hL, map_neg] at h2; exact h2
    · rw [hz, map_neg, weightedDiffusiveOp_apply, comp_ringInverse_apply hL, neg_add_cancel]
  tfae_have 1 → 2 := fun hz w ↦ by
    rw [inner_map_add_eq_of_metricLaplacian_add_eq hM.isSelfAdjoint hz w]
    exact le_add_of_nonneg_right (hM.re_inner_nonneg_right _)
  tfae_have 2 → 1 := by
    intro hmin
    set r : E₀ := metricLaplacian D M z + D.adjoint (M c)
    set a : ℝ := ‖r‖ ^ 2; set b : ℝ := ⟪D r, M (D r)⟫_ℝ
    have hb : 0 ≤ b := hM.re_inner_nonneg_right (D r)
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := fun t ↦ by
      have ht := hmin (z + t • r)
      have hexp : D (z + t • r) + c = (D z + c) + t • D r := by rw [map_add, map_smul]; abel
      have hcross : ⟪D r, M (D z + c)⟫_ℝ = a := by
        rw [← ContinuousLinearMap.adjoint_inner_right D, map_add, map_add]
        exact real_inner_self_eq_norm_sq r
      have hcross' : ⟪D z + c, M (D r)⟫_ℝ = a := by
        rw [← ContinuousLinearMap.adjoint_inner_left M, hM.isSelfAdjoint.adjoint_eq,
          real_inner_comm, hcross]
      rw [hexp, map_add M (D z + c) (t • D r), map_smul M t (D r),
        inner_add_left (D z + c) (t • D r), inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial, hcross, hcross'] at ht
      linarith
    have hden : 0 < b + 1 := by linarith
    have hspec := hquad (-(a / (b + 1)))
    have halg : 2 * (-(a / (b + 1))) * a + (-(a / (b + 1))) ^ 2 * b =
        -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
      have hne : b + 1 ≠ 0 := hden.ne'; field_simp [hne]; ring
    rw [halg] at hspec
    have hsqpos : 0 < (b + 1) ^ 2 := sq_pos_of_pos hden
    have hnum : a ^ 2 * (b + 2) ≤ 0 := by
      have hm := mul_nonneg hspec hsqpos.le
      rw [div_mul_cancel₀ _ hsqpos.ne'] at hm; linarith
    have ha0 : a = 0 := by
      nlinarith [sq_nonneg a, nonpos_of_mul_nonpos_left hnum (show 0 < b + 2 by linarith)]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
  tfae_finish

/-- Uniqueness of the variational minimizer `z = -weightedDiffusiveOp D M c`. -/
theorem eq_neg_weightedDiffusiveOp_of_forall_inner_le (hM : M.IsPositive)
    (hL : IsStrictlyPositive (metricLaplacian D M)) {c : E₁} {z : E₀}
    (hz : ∀ w : E₀, ⟪D z + c, M (D z + c)⟫_ℝ ≤ ⟪D w + c, M (D w + c)⟫_ℝ) :
    z = -weightedDiffusiveOp D M c := ((weightedHarmonic_tfae hM hL c z).out 2 3).mp hz

/-- Weighted least-squares optimality: `weightedDiffusiveOp D M y` minimizes
`z ↦ ⟪D z - y, M (D z - y)⟫` over `E₀`. -/
theorem weightedDiffusiveOp_isLeastSquares (hM : M.IsPositive)
    (hL : IsStrictlyPositive (metricLaplacian D M)) (y : E₁) (z : E₀) :
    ⟪D (weightedDiffusiveOp D M y) - y, M (D (weightedDiffusiveOp D M y) - y)⟫_ℝ ≤
      ⟪D z - y, M (D z - y)⟫_ℝ := by
  have h3 : weightedDiffusiveOp D M y = -weightedDiffusiveOp D M (-y) := by
    simp [weightedDiffusiveOp_apply]
  have hz : ∀ w : E₀, ⟪D (weightedDiffusiveOp D M y) + (-y),
        M (D (weightedDiffusiveOp D M y) + (-y))⟫_ℝ ≤
      ⟪D w + (-y), M (D w + (-y))⟫_ℝ :=
    ((weightedHarmonic_tfae hM hL (-y) (weightedDiffusiveOp D M y)).out 3 2).mp h3
  simpa only [sub_eq_add_neg] using hz z

/-- Uniqueness of the weighted least-squares minimizer `z = weightedDiffusiveOp D M y`. -/
theorem eq_weightedDiffusiveOp_of_forall_inner_sub_le (hM : M.IsPositive)
    (hL : IsStrictlyPositive (metricLaplacian D M)) {y : E₁} {z : E₀}
    (hz : ∀ w : E₀, ⟪D z - y, M (D z - y)⟫_ℝ ≤ ⟪D w - y, M (D w - y)⟫_ℝ) :
    z = weightedDiffusiveOp D M y := by
  have h := eq_neg_weightedDiffusiveOp_of_forall_inner_le hM hL
    (c := -y) (fun w ↦ by simpa [sub_eq_add_neg] using hz w)
  simpa [weightedDiffusiveOp_apply] using h

/-- Weighted Penrose identities for `G := weightedDiffusiveOp D M`. -/
theorem weightedDiffusiveOp_weightedPenrose (hL : IsStrictlyPositive (metricLaplacian D M))
    (hMsa : IsSelfAdjoint M) :
    D ∘L weightedDiffusiveOp D M ∘L D = D ∧
      weightedDiffusiveOp D M ∘L D ∘L weightedDiffusiveOp D M = weightedDiffusiveOp D M ∧
      M ∘L (D ∘L weightedDiffusiveOp D M) = (D ∘L weightedDiffusiveOp D M).adjoint ∘L M ∧
      (weightedDiffusiveOp D M ∘L D).adjoint = weightedDiffusiveOp D M ∘L D := by
  have hGD : weightedDiffusiveOp D M ∘L D = 1 := weightedDiffusiveOp_comp_self hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hGD, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  · rw [← ContinuousLinearMap.comp_assoc, hGD, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp]
  · have hH := metric_comp_weightedHarmonicProj_eq hL hMsa
    rw [weightedHarmonicProj_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, map_sub, ← ContinuousLinearMap.one_def,
      ContinuousLinearMap.adjoint_one, ContinuousLinearMap.sub_comp, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp] at hH
    simpa only [sub_sub_cancel] using congrArg (M - ·) hH
  · rw [hGD, ContinuousLinearMap.adjoint_one]

/-- Uniqueness of the weighted generalized inverse satisfying the weighted Penrose equations. -/
theorem weightedDiffusiveOp_unique_of_weightedPenrose
    (hL : IsStrictlyPositive (metricLaplacian D M)) {X : E₁ →L[ℝ] E₀}
    (h1 : D ∘L X ∘L D = D) (h3 : M ∘L (D ∘L X) = (D ∘L X).adjoint ∘L M) :
    X = weightedDiffusiveOp D M := by
  have hnormal : metricLaplacian D M ∘L X = D.adjoint ∘L M := by
    calc metricLaplacian D M ∘L X = D.adjoint ∘L (M ∘L (D ∘L X)) := by
          simp only [metricLaplacian_def, ContinuousLinearMap.comp_assoc]
      _ = D.adjoint ∘L ((D ∘L X).adjoint ∘L M) := by rw [h3]
      _ = ((D ∘L X ∘L D).adjoint) ∘L M := by
          simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
      _ = D.adjoint ∘L M := by rw [h1]
  ext y
  have h := congrArg (⇑(Ring.inverse (metricLaplacian D M))) (DFunLike.congr_fun hnormal y)
  simp only [ContinuousLinearMap.comp_apply, ringInverse_comp_apply hL] at h
  rw [weightedDiffusiveOp_apply]; exact h

/-- When `M = 1` and `metricLaplacian D 1` is strictly positive, `weightedDiffusiveOp D 1`
equals `D.moorePenrose hclosed`. -/
theorem weightedDiffusiveOp_one_eq_moorePenrose (hL : IsStrictlyPositive (metricLaplacian D 1))
    (hclosed : IsClosed (D.range : Set E₁)) :
    weightedDiffusiveOp D 1 = D.moorePenrose hclosed := by
  have hmp := D.isMoorePenroseInverse_moorePenrose hclosed
  have h1 : D ∘L D.moorePenrose hclosed ∘L D = D :=
    ContinuousLinearMap.coe_injective hmp.comp_comp_self
  have h3 : (1 : E₁ →L[ℝ] E₁) ∘L (D ∘L D.moorePenrose hclosed) =
      (D ∘L D.moorePenrose hclosed).adjoint ∘L 1 := by
    have hadj : (D ∘L D.moorePenrose hclosed).adjoint = D ∘L D.moorePenrose hclosed := by
      ext x; refine ext_inner_right ℝ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]; exact (hmp.isSymmetric_comp x y).symm
    rw [hadj, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  exact (weightedDiffusiveOp_unique_of_weightedPenrose hL h1 h3).symm

end VariationalAndPenrose

end GeneralWeightedHodge

/-! ### Part 2: Network Subcomplexes, Block Splitting, and Relative Hodge Theory -/

section Subcomplexes

/-- A boundary subcomplex `B = (V_B, E_B)` of a directed network sheaf `F`. -/
@[ext] structure NetworkSubcomplex {V E : Type*} {F_V : V → Type*} {F_E : E → Type*}
    [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
    [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
    (F : DirectedNetworkSheaf F_V F_E) where
  /-- Set of boundary vertices `V_B ⊆ V`. -/
  boundaryVertex : Set V
  /-- Set of boundary edges `E_B ⊆ E`. -/
  boundaryEdge : Set E
  /-- Every boundary edge has its source vertex in `V_B`. -/
  src_mem : ∀ e, e ∈ boundaryEdge → F.src e ∈ boundaryVertex
  /-- Every boundary edge has its target vertex in `V_B`. -/
  tgt_mem : ∀ e, e ∈ boundaryEdge → F.tgt e ∈ boundaryVertex

section CochainAliases

variable {V E : Type*} {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
  {F : DirectedNetworkSheaf F_V F_E}

/-- Free `0`-cochains `C⁰_U`, supported on complement vertices `v ∉ V_B`. -/
abbrev FreeZeroCochain (B : NetworkSubcomplex F) :=
  ZeroCochain (fun v : {v : V // v ∉ B.boundaryVertex} ↦ F_V v.1)

/-- Boundary `0`-cochains `C⁰_B`, supported on boundary vertices `v ∈ V_B`. -/
abbrev BoundaryZeroCochain (B : NetworkSubcomplex F) :=
  ZeroCochain (fun v : {v : V // v ∈ B.boundaryVertex} ↦ F_V v.1)

/-- Free `1`-cochains `C¹_U`, supported on complement edges `e ∉ E_B`. -/
abbrev FreeOneCochain (B : NetworkSubcomplex F) :=
  OneCochain (fun e : {e : E // e ∉ B.boundaryEdge} ↦ F_E e.1)

/-- Boundary `1`-cochains `C¹_B`, supported on boundary edges `e ∈ E_B`. -/
abbrev BoundaryOneCochain (B : NetworkSubcomplex F) :=
  OneCochain (fun e : {e : E // e ∈ B.boundaryEdge} ↦ F_E e.1)

end CochainAliases

section PiLpSplit

variable {ι : Type*} [Fintype ι] (G : ι → Type*)
  [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
  (p : ι → Prop) [DecidablePred p]

/-- Linear isometric equivalence splitting `PiLp 2 G` along `p : ι → Prop`. -/
def piLpSplitEquiv : PiLp 2 G ≃ₗᵢ[ℝ]
    WithLp 2 (PiLp 2 (fun i : {i : ι // ¬ p i} ↦ G i.1) ×
      PiLp 2 (fun i : {i : ι // p i} ↦ G i.1)) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ x i.1), WithLp.toLp 2 (fun i ↦ x i.1))
  invFun z := WithLp.toLp 2 fun i ↦ if h : p i then z.snd ⟨i, h⟩ else z.fst ⟨i, h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; by_cases h : p i <;> simp [h]
  right_inv z := by
    refine WithLp.ofLp_injective 2 <| Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_) <;>
      simp [i.2]
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (WithLp.toLp 2 (fun i : {i : ι // ¬ p i} ↦ x i.1),
        WithLp.toLp 2 (fun i : {i : ι // p i} ↦ x i.1))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      change (∑ i : {i : ι // ¬ p i}, ‖x i.1‖ ^ 2) + (∑ i : {i : ι // p i}, ‖x i.1‖ ^ 2) =
        ∑ i : ι, ‖x i‖ ^ 2
      rw [add_comm, Fintype.sum_subtype_add_sum_subtype p (fun i ↦ ‖x i‖ ^ 2)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for `piLpSplitEquiv G p x`. -/
theorem piLpSplitEquiv_apply (x : PiLp 2 G) : piLpSplitEquiv G p x = WithLp.toLp 2
    (WithLp.toLp 2 (fun i : {i : ι // ¬ p i} ↦ x i.1),
      WithLp.toLp 2 (fun i : {i : ι // p i} ↦ x i.1)) := by rfl

/-- First (complement) component of `piLpSplitEquiv G p x`. -/
@[simp, grind =] theorem piLpSplitEquiv_apply_fst (x : PiLp 2 G) (i : {i : ι // ¬ p i}) :
    (piLpSplitEquiv G p x).fst i = x i.1 := by rfl

/-- Second (subset) component of `piLpSplitEquiv G p x`. -/
@[simp, grind =] theorem piLpSplitEquiv_apply_snd (x : PiLp 2 G) (i : {i : ι // p i}) :
    (piLpSplitEquiv G p x).snd i = x i.1 := by rfl

/-- Inverse evaluation of `piLpSplitEquiv G p`. -/
@[simp, grind =] theorem piLpSplitEquiv_symm_apply
    (z : WithLp 2 (PiLp 2 (fun i : {i : ι // ¬ p i} ↦ G i.1) ×
      PiLp 2 (fun i : {i : ι // p i} ↦ G i.1))) (i : ι) :
    (piLpSplitEquiv G p).symm z i = if h : p i then z.snd ⟨i, h⟩ else z.fst ⟨i, h⟩ := by rfl

end PiLpSplit

section CochainSplit

variable {V E : Type*} {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
  {F : DirectedNetworkSheaf F_V F_E} (B : NetworkSubcomplex F)

/-- Orthogonal splitting `C⁰(F) ≃ₗᵢ[ℝ] C⁰_U ⊕ C⁰_B` along `B.boundaryVertex`. -/
def cochain0SplitEquiv [Fintype V] [DecidablePred (· ∈ B.boundaryVertex)] :
    ZeroCochain F_V ≃ₗᵢ[ℝ] WithLp 2 (FreeZeroCochain B × BoundaryZeroCochain B) :=
  piLpSplitEquiv F_V (· ∈ B.boundaryVertex)

/-- Definitional unfolding of `cochain0SplitEquiv`. -/
theorem cochain0SplitEquiv_def [Fintype V] [DecidablePred (· ∈ B.boundaryVertex)] :
    cochain0SplitEquiv B = piLpSplitEquiv F_V (· ∈ B.boundaryVertex) := by rfl

/-- First (free) component of `cochain0SplitEquiv B x`. -/
@[simp, grind =] theorem cochain0SplitEquiv_apply_fst [Fintype V]
    [DecidablePred (· ∈ B.boundaryVertex)]
    (x : ZeroCochain F_V) (v : {v : V // v ∉ B.boundaryVertex}) :
    (cochain0SplitEquiv B x).fst v = x v.1 := by rfl

/-- Second (boundary) component of `cochain0SplitEquiv B x`. -/
@[simp, grind =] theorem cochain0SplitEquiv_apply_snd [Fintype V]
    [DecidablePred (· ∈ B.boundaryVertex)]
    (x : ZeroCochain F_V) (v : {v : V // v ∈ B.boundaryVertex}) :
    (cochain0SplitEquiv B x).snd v = x v.1 := by rfl

/-- Inverse evaluation of `cochain0SplitEquiv B`. -/
@[simp, grind =] theorem cochain0SplitEquiv_symm_apply [Fintype V]
    [DecidablePred (· ∈ B.boundaryVertex)]
    (z : WithLp 2 (FreeZeroCochain B × BoundaryZeroCochain B)) (v : V) :
    (cochain0SplitEquiv B).symm z v =
      if h : v ∈ B.boundaryVertex then z.snd ⟨v, h⟩ else z.fst ⟨v, h⟩ := by rfl

/-- Orthogonal splitting `C¹(F) ≃ₗᵢ[ℝ] C¹_U ⊕ C¹_B` along `B.boundaryEdge`. -/
def cochain1SplitEquiv [Fintype E] [DecidablePred (· ∈ B.boundaryEdge)] :
    OneCochain F_E ≃ₗᵢ[ℝ] WithLp 2 (FreeOneCochain B × BoundaryOneCochain B) :=
  piLpSplitEquiv F_E (· ∈ B.boundaryEdge)

/-- Definitional unfolding of `cochain1SplitEquiv`. -/
theorem cochain1SplitEquiv_def [Fintype E] [DecidablePred (· ∈ B.boundaryEdge)] :
    cochain1SplitEquiv B = piLpSplitEquiv F_E (· ∈ B.boundaryEdge) := by rfl

/-- First (free) component of `cochain1SplitEquiv B y`. -/
@[simp, grind =] theorem cochain1SplitEquiv_apply_fst [Fintype E]
    [DecidablePred (· ∈ B.boundaryEdge)]
    (y : OneCochain F_E) (e : {e : E // e ∉ B.boundaryEdge}) :
    (cochain1SplitEquiv B y).fst e = y e.1 := by rfl

/-- Second (boundary) component of `cochain1SplitEquiv B y`. -/
@[simp, grind =] theorem cochain1SplitEquiv_apply_snd [Fintype E]
    [DecidablePred (· ∈ B.boundaryEdge)]
    (y : OneCochain F_E) (e : {e : E // e ∈ B.boundaryEdge}) :
    (cochain1SplitEquiv B y).snd e = y e.1 := by rfl

/-- Inverse evaluation of `cochain1SplitEquiv B`. -/
@[simp, grind =] theorem cochain1SplitEquiv_symm_apply [Fintype E]
    [DecidablePred (· ∈ B.boundaryEdge)]
    (y : WithLp 2 (FreeOneCochain B × BoundaryOneCochain B)) (e : E) :
    (cochain1SplitEquiv B).symm y e =
      if h : e ∈ B.boundaryEdge then y.snd ⟨e, h⟩ else y.fst ⟨e, h⟩ := by rfl

end CochainSplit

end Subcomplexes

namespace DirectedNetworkSheaf

section BlockCoboundary

variable {V E : Type*} [Fintype V] [Fintype E] {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
  (F : DirectedNetworkSheaf F_V F_E) (B : NetworkSubcomplex F)
  [DecidablePred (· ∈ B.boundaryVertex)] [DecidablePred (· ∈ B.boundaryEdge)]

/-- Coboundary operator conjugated into `C⁰_U ⊕ C⁰_B → C¹_U ⊕ C¹_B`. -/
def splitCoboundary : WithLp 2 (FreeZeroCochain B × BoundaryZeroCochain B) →L[ℝ]
    WithLp 2 (FreeOneCochain B × BoundaryOneCochain B) :=
  (cochain1SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap ∘L F.coboundary ∘L
    (cochain0SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `DirectedNetworkSheaf.splitCoboundary`. -/
theorem splitCoboundary_def : F.splitCoboundary B =
    (cochain1SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap ∘L F.coboundary ∘L
      (cochain0SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `F.splitCoboundary B`. -/
@[simp, grind =] theorem splitCoboundary_apply
    (z : WithLp 2 (FreeZeroCochain B × BoundaryZeroCochain B)) :
    F.splitCoboundary B z =
      cochain1SplitEquiv B (F.coboundary ((cochain0SplitEquiv B).symm z)) := by
  rfl

/-- The relative coboundary `δ^{UU} : C⁰_U →L[ℝ] C¹_U`. -/
def relCoboundary : FreeZeroCochain B →L[ℝ] FreeOneCochain B := (F.splitCoboundary B).blockEntry11

/-- Definitional unfolding of `DirectedNetworkSheaf.relCoboundary`. -/
theorem relCoboundary_def : F.relCoboundary B = (F.splitCoboundary B).blockEntry11 := by rfl

/-- Coordinate evaluation of `F.relCoboundary B z` on a free edge `e ∉ E_B`. -/
@[simp, grind =] theorem relCoboundary_apply
    (z : FreeZeroCochain B) (e : {e : E // e ∉ B.boundaryEdge}) :
    F.relCoboundary B z e =
      (if ht : F.tgt e.1 ∈ B.boundaryVertex then 0 else F.tgtMap e.1 (z ⟨F.tgt e.1, ht⟩)) -
        (if hs : F.src e.1 ∈ B.boundaryVertex then 0 else F.srcMap e.1 (z ⟨F.src e.1, hs⟩)) := by
  rw [relCoboundary_def, ContinuousLinearMap.blockEntry11_apply, splitCoboundary_apply,
    cochain1SplitEquiv_apply_fst, F.coboundary_apply, cochain0SplitEquiv_symm_apply,
    cochain0SplitEquiv_symm_apply]
  split_ifs <;> simp

/-- The boundary-to-free coboundary `δ^{UB} : C⁰_B →L[ℝ] C¹_U`. -/
def boundaryToFreeCoboundary : BoundaryZeroCochain B →L[ℝ] FreeOneCochain B :=
  (F.splitCoboundary B).blockEntry12

/-- Definitional unfolding of `DirectedNetworkSheaf.boundaryToFreeCoboundary`. -/
theorem boundaryToFreeCoboundary_def :
    F.boundaryToFreeCoboundary B = (F.splitCoboundary B).blockEntry12 := by rfl

/-- Coordinate evaluation of `F.boundaryToFreeCoboundary B s` on a free edge `e ∉ E_B`. -/
@[simp, grind =] theorem boundaryToFreeCoboundary_apply
    (s : BoundaryZeroCochain B) (e : {e : E // e ∉ B.boundaryEdge}) :
    F.boundaryToFreeCoboundary B s e =
      (if ht : F.tgt e.1 ∈ B.boundaryVertex then F.tgtMap e.1 (s ⟨F.tgt e.1, ht⟩) else 0) -
        (if hs : F.src e.1 ∈ B.boundaryVertex then F.srcMap e.1 (s ⟨F.src e.1, hs⟩) else 0) := by
  rw [boundaryToFreeCoboundary_def, ContinuousLinearMap.blockEntry12_apply, splitCoboundary_apply,
    cochain1SplitEquiv_apply_fst, F.coboundary_apply, cochain0SplitEquiv_symm_apply,
    cochain0SplitEquiv_symm_apply]
  split_ifs <;> simp

/-- The boundary coboundary `δ^{BB} : C⁰_B →L[ℝ] C¹_B`. -/
def boundaryCoboundary : BoundaryZeroCochain B →L[ℝ] BoundaryOneCochain B :=
  (F.splitCoboundary B).blockEntry22

/-- Definitional unfolding of `DirectedNetworkSheaf.boundaryCoboundary`. -/
theorem boundaryCoboundary_def :
    F.boundaryCoboundary B = (F.splitCoboundary B).blockEntry22 := by rfl

/-- Coordinate evaluation of `F.boundaryCoboundary B s` on a boundary edge `e ∈ E_B`. -/
@[simp, grind =] theorem boundaryCoboundary_apply
    (s : BoundaryZeroCochain B) (e : {e : E // e ∈ B.boundaryEdge}) :
    F.boundaryCoboundary B s e = F.tgtMap e.1 (s ⟨F.tgt e.1, B.tgt_mem e.1 e.2⟩) -
      F.srcMap e.1 (s ⟨F.src e.1, B.src_mem e.1 e.2⟩) := by
  rw [boundaryCoboundary_def, ContinuousLinearMap.blockEntry22_apply, splitCoboundary_apply,
    cochain1SplitEquiv_apply_snd, F.coboundary_apply, cochain0SplitEquiv_symm_apply,
    cochain0SplitEquiv_symm_apply]
  simp [B.tgt_mem e.1 e.2, B.src_mem e.1 e.2]

/-- Subcomplex closure forces the lower-left block `δ^{BU}` of `F.splitCoboundary B` to vanish. -/
theorem boundaryOfFreeCoboundary_eq_zero : (F.splitCoboundary B).blockEntry21 = 0 := by
  ext z e
  rw [ContinuousLinearMap.blockEntry21_apply, splitCoboundary_apply,
    cochain1SplitEquiv_apply_snd, F.coboundary_apply, cochain0SplitEquiv_symm_apply,
    cochain0SplitEquiv_symm_apply]
  simp [B.tgt_mem e.1 e.2, B.src_mem e.1 e.2]

/-- Upper-triangular block decomposition of `F.splitCoboundary B`. -/
theorem splitCoboundary_eq_blockOp : F.splitCoboundary B =
    ContinuousLinearMap.blockOp (F.relCoboundary B) (F.boundaryToFreeCoboundary B)
      0 (F.boundaryCoboundary B) := by
  rw [← (F.splitCoboundary B).blockOp_blockEntries, F.boundaryOfFreeCoboundary_eq_zero]; rfl

/-- Compatibility of boundary restriction with the coboundary: `π¹_B ∘ δ = δ^{BB} ∘ π⁰_B`. -/
theorem boundary_comp_coboundary_eq :
    WithLp.sndL 2 ℝ (FreeOneCochain B) (BoundaryOneCochain B) ∘L
        (cochain1SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap ∘L F.coboundary =
      F.boundaryCoboundary B ∘L WithLp.sndL 2 ℝ (FreeZeroCochain B) (BoundaryZeroCochain B) ∘L
        (cochain0SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x e
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.sndL_apply,
    cochain1SplitEquiv_apply_snd, boundaryCoboundary_apply, cochain0SplitEquiv_apply_snd,
    F.coboundary_apply]

/-- Relative `0`-cohomology `H⁰(G, B; F) := ker δ^{UU}`. -/
def relH0 : Submodule ℝ (FreeZeroCochain B) := LinearMap.ker (F.relCoboundary B).toLinearMap

/-- Definitional unfolding of `DirectedNetworkSheaf.relH0`. -/
theorem relH0_def : F.relH0 B = LinearMap.ker (F.relCoboundary B).toLinearMap := by rfl

/-- Membership characterization for `F.relH0 B`. -/
@[simp, grind =] theorem mem_relH0_iff {z : FreeZeroCochain B} :
    z ∈ F.relH0 B ↔ F.relCoboundary B z = 0 := by exact Iff.rfl

/-- Relative `1`-cohomology `H¹(G, B; F) := C¹_U / im δ^{UU}`. -/
abbrev relH1 : Type _ := FreeOneCochain B ⧸ LinearMap.range (F.relCoboundary B).toLinearMap

/-- Zero-class characterization in `F.relH1 B`: `⟦c⟧ = 0 ↔ c ∈ im δ^{UU}`. -/
theorem relH1_mk_eq_zero_iff (c : FreeOneCochain B) :
    (Submodule.Quotient.mk c : F.relH1 B) = 0 ↔
      c ∈ LinearMap.range (F.relCoboundary B).toLinearMap := Submodule.Quotient.mk_eq_zero _

end BlockCoboundary

end DirectedNetworkSheaf

section SplitPrecision

variable {V E : Type*} {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)]
  {F : DirectedNetworkSheaf F_V F_E} (B : NetworkSubcomplex F)
  [Fintype E] [DecidablePred (· ∈ B.boundaryEdge)]

/-- Split precision operator `M_U ⊕ M_B` transported from `C¹_U ⊕ C¹_B` back to `C¹(F)`. -/
def blockMetric (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) :
    OneCochain F_E →L[ℝ] OneCochain F_E :=
  (cochain1SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.blockOp M_U 0 0 M_B ∘L
    (cochain1SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `blockMetric`. -/
theorem blockMetric_def (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) : blockMetric B M_U M_B =
      (cochain1SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        ContinuousLinearMap.blockOp M_U 0 0 M_B ∘L
        (cochain1SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Conjugation of `blockMetric B M_U M_B` into `C¹_U ⊕ C¹_B` recovers `blockOp M_U 0 0 M_B`. -/
@[simp, grind =] theorem cochain1SplitEquiv_comp_blockMetric
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) :
    (cochain1SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        blockMetric B M_U M_B ∘L
        (cochain1SplitEquiv B).toContinuousLinearEquiv.symm.toContinuousLinearMap =
      ContinuousLinearMap.blockOp M_U 0 0 M_B := by ext y; simp [blockMetric_def]

/-- `blockMetric B M_U M_B` equals `(cochain1SplitEquiv B).symm.conjStarAlgEquiv` of
`blockOp M_U 0 0 M_B`. -/
theorem blockMetric_eq_conjStarAlgEquiv [∀ e, CompleteSpace (F_E e)]
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) :
    blockMetric B M_U M_B =
      (cochain1SplitEquiv B).symm.conjStarAlgEquiv (ContinuousLinearMap.blockOp M_U 0 0 M_B) := by
  ext y; rfl

/-- Weighted quadratic form of `blockMetric B M_U M_B` splits additively over `C¹_U` and `C¹_B`. -/
theorem weightedNormSq_blockMetric (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) (y : OneCochain F_E) :
    weightedNormSq (blockMetric B M_U M_B) y =
      ⟪(cochain1SplitEquiv B y).fst, M_U (cochain1SplitEquiv B y).fst⟫_ℝ +
        ⟪(cochain1SplitEquiv B y).snd, M_B (cochain1SplitEquiv B y).snd⟫_ℝ := by
  rw [weightedNormSq_apply, blockMetric_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change ⟪y, (cochain1SplitEquiv B).symm
      (ContinuousLinearMap.blockOp M_U 0 0 M_B (cochain1SplitEquiv B y))⟫_ℝ = _
  rw [← (cochain1SplitEquiv B).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, add_zero]

/-- `blockMetric B M_U M_B` is self-adjoint iff both `M_U` and `M_B` are self-adjoint. -/
theorem isSelfAdjoint_blockMetric_iff [∀ e, CompleteSpace (F_E e)]
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    {M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B} :
    IsSelfAdjoint (blockMetric B M_U M_B) ↔ IsSelfAdjoint M_U ∧ IsSelfAdjoint M_B := by
  rw [blockMetric_eq_conjStarAlgEquiv, IsSelfAdjoint, ← map_star, EmbeddingLike.apply_eq_iff_eq]
  change IsSelfAdjoint (ContinuousLinearMap.blockOp M_U 0 0 M_B) ↔ _
  simp [ContinuousLinearMap.isSelfAdjoint_blockOp_iff]

/-- `blockMetric B M_U M_B` is strictly positive iff both `M_U` and `M_B` are strictly positive. -/
theorem isStrictlyPositive_blockMetric_iff [∀ e, CompleteSpace (F_E e)]
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    {M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B} :
    IsStrictlyPositive (blockMetric B M_U M_B) ↔
      IsStrictlyPositive M_U ∧ IsStrictlyPositive M_B := by
  have hadj0 : (0 : BoundaryOneCochain B →L[ℝ] FreeOneCochain B).adjoint = 0 := map_zero _
  have hunit : IsUnit (blockMetric B M_U M_B) ↔
      IsUnit (ContinuousLinearMap.blockOp M_U 0 0 M_B) := by
    rw [blockMetric_eq_conjStarAlgEquiv]
    exact MulEquiv.isUnit_map (cochain1SplitEquiv B).symm.conjStarAlgEquiv.toMulEquiv
  have hnonneg : (0 : OneCochain F_E →L[ℝ] OneCochain F_E) ≤ blockMetric B M_U M_B ↔
      0 ≤ ContinuousLinearMap.blockOp M_U 0 0 M_B := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.nonneg_iff_isPositive,
      ← ContinuousLinearMap.isPositive_toLinearMap_iff,
      ← ContinuousLinearMap.isPositive_toLinearMap_iff]
    change (((cochain1SplitEquiv B).symm.toLinearMap ∘ₗ
        (ContinuousLinearMap.blockOp M_U 0 0 M_B).toLinearMap ∘ₗ
        (cochain1SplitEquiv B).symm.symm.toLinearMap).IsPositive) ↔ _
    exact LinearMap.isPositive_linearIsometryEquiv_conj_iff (cochain1SplitEquiv B).symm
  rw [IsStrictlyPositive.iff_of_unital, hnonneg, hunit, ← IsStrictlyPositive.iff_of_unital]
  have hsp := ContinuousLinearMap.isStrictlyPositive_blockOp_iff_11 M_U
    (0 : BoundaryOneCochain B →L[ℝ] FreeOneCochain B) M_B
  rw [hadj0] at hsp; rw [hsp]
  have hschur : ContinuousLinearMap.opSchurComplement11 (Ring.inverse M_U)
      (0 : BoundaryOneCochain B →L[ℝ] FreeOneCochain B) 0 M_B = M_B := by
    ext b; simp [ContinuousLinearMap.opSchurComplement11_apply]
  rw [hschur]

end SplitPrecision

namespace DirectedNetworkSheaf

section RelativeHodgeTheory

variable {V E : Type*} [Fintype V] [Fintype E] {F_V : V → Type*} {F_E : E → Type*}
  [∀ v, NormedAddCommGroup (F_V v)] [∀ v, InnerProductSpace ℝ (F_V v)] [∀ v, CompleteSpace (F_V v)]
  [∀ e, NormedAddCommGroup (F_E e)] [∀ e, InnerProductSpace ℝ (F_E e)] [∀ e, CompleteSpace (F_E e)]
  (F : DirectedNetworkSheaf F_V F_E) (B : NetworkSubcomplex F)
  [DecidablePred (· ∈ B.boundaryVertex)]

/-- The sheaf Laplacian `F.sheafLaplacian M` conjugated into `C⁰_U ⊕ C⁰_B`. -/
def splitLaplacian (M : OneCochain F_E →L[ℝ] OneCochain F_E) :
    WithLp 2 (FreeZeroCochain B × BoundaryZeroCochain B) →L[ℝ]
      WithLp 2 (FreeZeroCochain B × BoundaryZeroCochain B) :=
  (cochain0SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap ∘L F.sheafLaplacian M ∘L
    (cochain0SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `DirectedNetworkSheaf.splitLaplacian`. -/
theorem splitLaplacian_def (M : OneCochain F_E →L[ℝ] OneCochain F_E) : F.splitLaplacian B M =
    (cochain0SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap ∘L F.sheafLaplacian M ∘L
      (cochain0SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap := by rfl

variable [DecidablePred (· ∈ B.boundaryEdge)]

private lemma adjoint_splitCoboundary :
    (F.splitCoboundary B).adjoint =
      (cochain0SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        F.coboundary.adjoint ∘L
        (cochain1SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [splitCoboundary_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp]
  have h0 : ((cochain0SplitEquiv B).symm.toContinuousLinearEquiv :
      WithLp 2 (FreeZeroCochain B × BoundaryZeroCochain B) →L[ℝ] ZeroCochain F_V).adjoint =
      (cochain0SplitEquiv B).toContinuousLinearEquiv.toContinuousLinearMap := by
    simpa [LinearIsometryEquiv.symm_symm] using
      LinearIsometryEquiv.adjoint_eq_symm (cochain0SplitEquiv B).symm
  have h1 : ((cochain1SplitEquiv B).toContinuousLinearEquiv :
      OneCochain F_E →L[ℝ] WithLp 2 (FreeOneCochain B × BoundaryOneCochain B)).adjoint =
      (cochain1SplitEquiv B).symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    LinearIsometryEquiv.adjoint_eq_symm (cochain1SplitEquiv B)
  rw [h0, h1, ContinuousLinearMap.comp_assoc]

/-- Exact `2 × 2` block matrix formula for `F.splitLaplacian B (blockMetric B M_U M_B)`. -/
theorem splitLaplacian_blockMetric (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) :
    F.splitLaplacian B (blockMetric B M_U M_B) = ContinuousLinearMap.blockOp
        ((F.relCoboundary B).adjoint ∘L M_U ∘L (F.relCoboundary B))
        ((F.relCoboundary B).adjoint ∘L M_U ∘L (F.boundaryToFreeCoboundary B))
        ((F.boundaryToFreeCoboundary B).adjoint ∘L M_U ∘L (F.relCoboundary B))
        ((F.boundaryToFreeCoboundary B).adjoint ∘L M_U ∘L (F.boundaryToFreeCoboundary B) +
          (F.boundaryCoboundary B).adjoint ∘L M_B ∘L (F.boundaryCoboundary B)) := by
  have hfac : F.splitLaplacian B (blockMetric B M_U M_B) = (F.splitCoboundary B).adjoint ∘L
      ContinuousLinearMap.blockOp M_U 0 0 M_B ∘L F.splitCoboundary B := by
    rw [splitLaplacian_def, F.sheafLaplacian_def, adjoint_splitCoboundary, splitCoboundary_def,
      blockMetric_def]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hfac, F.splitCoboundary_eq_blockOp, ContinuousLinearMap.adjoint_blockOp,
    ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_comp_blockOp]
  simp only [map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero,
    zero_add]

/-- The `(1, 1)` block of `F.splitLaplacian B (blockMetric B M_U M_B)` is `L^{UU}`. -/
@[simp, grind =] theorem blockEntry11_splitLaplacian_blockMetric
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) :
    (F.splitLaplacian B (blockMetric B M_U M_B)).blockEntry11 =
      (F.relCoboundary B).adjoint ∘L M_U ∘L (F.relCoboundary B) := by
  rw [F.splitLaplacian_blockMetric B M_U M_B, ContinuousLinearMap.blockEntry11_blockOp]

/-- The `(1, 2)` block of `F.splitLaplacian B (blockMetric B M_U M_B)` is `L^{UB}`. -/
@[simp, grind =] theorem blockEntry12_splitLaplacian_blockMetric
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) :
    (F.splitLaplacian B (blockMetric B M_U M_B)).blockEntry12 =
      (F.relCoboundary B).adjoint ∘L M_U ∘L (F.boundaryToFreeCoboundary B) := by
  rw [F.splitLaplacian_blockMetric B M_U M_B, ContinuousLinearMap.blockEntry12_blockOp]

/-- The free-to-free relative Laplacian `L^{UU} := (δ^{UU})† ∘L M_U ∘L δ^{UU}`. -/
def relLaplacian (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) :
    FreeZeroCochain B →L[ℝ] FreeZeroCochain B := metricLaplacian (F.relCoboundary B) M_U

/-- Explicit operator formula `F.relLaplacian B M_U = (δ^{UU})† ∘L M_U ∘L δ^{UU}`. -/
theorem relLaplacian_eq (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) :
    F.relLaplacian B M_U = (F.relCoboundary B).adjoint ∘L M_U ∘L (F.relCoboundary B) := by rfl

/-- Pointwise evaluation of `F.relLaplacian B M_U`. -/
@[simp, grind =] theorem relLaplacian_apply
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) (z : FreeZeroCochain B) :
    F.relLaplacian B M_U z = (F.relCoboundary B).adjoint (M_U (F.relCoboundary B z)) := by rfl

/-- `F.relLaplacian B M_U` agrees with the `(1, 1)` block of `F.splitLaplacian`. -/
theorem relLaplacian_eq_blockEntry11 (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (M_B : BoundaryOneCochain B →L[ℝ] BoundaryOneCochain B) :
    F.relLaplacian B M_U = (F.splitLaplacian B (blockMetric B M_U M_B)).blockEntry11 :=
  (F.blockEntry11_splitLaplacian_blockMetric B M_U M_B).symm

/-- For positive `M_U`, `F.relLaplacian B M_U` is strictly positive iff it is a unit. -/
theorem isStrictlyPositive_relLaplacian_iff_isUnit
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B} (hM_U : M_U.IsPositive) :
    IsStrictlyPositive (F.relLaplacian B M_U) ↔ IsUnit (F.relLaplacian B M_U) :=
  isStrictlyPositive_metricLaplacian_iff_isUnit (F.relCoboundary B) hM_U

/-- Coercivity criterion for `F.relLaplacian B M_U` in arbitrary Hilbert stalks. -/
theorem isStrictlyPositive_relLaplacian_iff_forall_norm_le
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B} (hM_U : IsStrictlyPositive M_U) :
    IsStrictlyPositive (F.relLaplacian B M_U) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ z : FreeZeroCochain B, c * ‖z‖ ≤ ‖F.relCoboundary B z‖ :=
  isStrictlyPositive_metricLaplacian_iff_forall_norm_le hM_U

/-- Finite-dimensional coercivity of `F.relLaplacian B M_U`: `IsStrictlyPositive` iff
`F.relH0 B = ⊥`. -/
theorem isStrictlyPositive_relLaplacian_iff_relH0_eq_bot [FiniteDimensional ℝ (FreeZeroCochain B)]
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B} (hM_U : IsStrictlyPositive M_U) :
    IsStrictlyPositive (F.relLaplacian B M_U) ↔ F.relH0 B = ⊥ :=
  isStrictlyPositive_metricLaplacian_iff_ker_eq_bot hM_U

/-- The relative diffusive operator `G := (L^{UU})⁻¹ ∘L (δ^{UU})† ∘L M_U : C¹_U →L[ℝ] C⁰_U`. -/
def diffusiveOp (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) :
    FreeOneCochain B →L[ℝ] FreeZeroCochain B := weightedDiffusiveOp (F.relCoboundary B) M_U

/-- Definitional unfolding of `DirectedNetworkSheaf.diffusiveOp`. -/
theorem diffusiveOp_def (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) :
    F.diffusiveOp B M_U = weightedDiffusiveOp (F.relCoboundary B) M_U := by rfl

/-- Pointwise evaluation of `F.diffusiveOp B M_U`. -/
@[simp, grind =] theorem diffusiveOp_apply
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) (c : FreeOneCochain B) :
    F.diffusiveOp B M_U c =
      Ring.inverse (F.relLaplacian B M_U) ((F.relCoboundary B).adjoint (M_U c)) := by rfl

/-- The relative harmonic projector `H := 1 - δ^{UU} ∘L G : C¹_U →L[ℝ] C¹_U`. -/
def harmonicProj (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) :
    FreeOneCochain B →L[ℝ] FreeOneCochain B := weightedHarmonicProj (F.relCoboundary B) M_U

/-- Definitional unfolding of `DirectedNetworkSheaf.harmonicProj`. -/
theorem harmonicProj_def (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) :
    F.harmonicProj B M_U = weightedHarmonicProj (F.relCoboundary B) M_U := by rfl

/-- Pointwise evaluation of `F.harmonicProj B M_U`. -/
@[simp, grind =] theorem harmonicProj_apply
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) (c : FreeOneCochain B) :
    F.harmonicProj B M_U c = c - F.relCoboundary B (F.diffusiveOp B M_U c) := by rfl

/-- Predicate asserting `L^{UU} z + L^{UB} s = 0` for boundary datum `s` and extension `z`. -/
def IsHarmonicExtension (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
    (s : BoundaryZeroCochain B) (z : FreeZeroCochain B) : Prop :=
  (F.relLaplacian B M_U) z +
    ((F.relCoboundary B).adjoint ∘L M_U ∘L F.boundaryToFreeCoboundary B) s = 0

/-- Definitional characterization of `DirectedNetworkSheaf.IsHarmonicExtension`. -/
@[grind =] theorem isHarmonicExtension_iff
    (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B) (s : BoundaryZeroCochain B)
    (z : FreeZeroCochain B) :
    F.IsHarmonicExtension B M_U s z ↔ (F.relLaplacian B M_U) z +
      ((F.relCoboundary B).adjoint ∘L M_U ∘L F.boundaryToFreeCoboundary B) s = 0 := by
  exact Iff.rfl

/-- Existence and uniqueness of the harmonic extension when `L^{UU}` is strictly positive. -/
theorem harmonicExtension_existsUnique {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hL : IsStrictlyPositive (F.relLaplacian B M_U)) (s : BoundaryZeroCochain B) :
    ∃! z : FreeZeroCochain B, F.IsHarmonicExtension B M_U s z := by
  refine ⟨-F.diffusiveOp B M_U (F.boundaryToFreeCoboundary B s), ?_, fun z hz ↦ ?_⟩
  · change (F.relLaplacian B M_U) (-F.diffusiveOp B M_U (F.boundaryToFreeCoboundary B s)) +
        ((F.relCoboundary B).adjoint ∘L M_U ∘L F.boundaryToFreeCoboundary B) s = 0
    rw [map_neg, diffusiveOp_apply, comp_ringInverse_apply hL]
    simp only [ContinuousLinearMap.comp_apply, neg_add_cancel]
  · change (F.relLaplacian B M_U) z +
        ((F.relCoboundary B).adjoint ∘L M_U ∘L F.boundaryToFreeCoboundary B) s = 0 at hz
    have h1 := congrArg (⇑(Ring.inverse (F.relLaplacian B M_U))) (eq_neg_of_add_eq_zero_left hz)
    rw [ringInverse_comp_apply hL, map_neg] at h1; simpa [diffusiveOp_apply] using h1

/-- Exact quadratic expansion of `M_U`-weighted slice energy around a harmonic extension. -/
theorem weightedNormSq_add_eq_of_isHarmonicExtension
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B} (hMsa : IsSelfAdjoint M_U)
    {s : BoundaryZeroCochain B} {z : FreeZeroCochain B}
    (hz : F.IsHarmonicExtension B M_U s z) (w : FreeZeroCochain B) :
    weightedNormSq M_U (F.relCoboundary B w + F.boundaryToFreeCoboundary B s) =
      weightedNormSq M_U (F.relCoboundary B z + F.boundaryToFreeCoboundary B s) +
        weightedNormSq M_U (F.relCoboundary B (w - z)) := by
  simp only [weightedNormSq_apply]; exact inner_map_add_eq_of_metricLaplacian_add_eq hMsa hz w

/-- Three-way variational equivalence for harmonic extension. -/
theorem harmonicExtension_tfae {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hM_U : M_U.IsPositive) (hL : IsStrictlyPositive (F.relLaplacian B M_U))
    (s : BoundaryZeroCochain B) (z : FreeZeroCochain B) :
    [ F.IsHarmonicExtension B M_U s z,
      ∀ w : FreeZeroCochain B,
        weightedNormSq M_U (F.relCoboundary B z + F.boundaryToFreeCoboundary B s) ≤
          weightedNormSq M_U (F.relCoboundary B w + F.boundaryToFreeCoboundary B s),
      z = -F.diffusiveOp B M_U (F.boundaryToFreeCoboundary B s) ].TFAE := by
  simpa only [isHarmonicExtension_iff, weightedNormSq_apply, diffusiveOp_def, relLaplacian_apply,
    metricLaplacian_apply, ContinuousLinearMap.comp_apply] using
    weightedHarmonic_tfae hM_U hL (F.boundaryToFreeCoboundary B s) z

/-- The extension residual `δ^{UU} z + c` of a harmonic extension equals
`F.harmonicProj B M_U c`. -/
theorem extensionResidual_eq_harmonicProj {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hL : IsStrictlyPositive (F.relLaplacian B M_U)) {s : BoundaryZeroCochain B}
    {z : FreeZeroCochain B} (hz : F.IsHarmonicExtension B M_U s z) :
    F.relCoboundary B z + F.boundaryToFreeCoboundary B s =
      F.harmonicProj B M_U (F.boundaryToFreeCoboundary B s) := by
  have hz_eq : z = -F.diffusiveOp B M_U (F.boundaryToFreeCoboundary B s) :=
    (F.harmonicExtension_existsUnique B hL s).unique hz (by
      rw [isHarmonicExtension_iff, map_neg, diffusiveOp_apply, comp_ringInverse_apply hL]
      simp only [ContinuousLinearMap.comp_apply, neg_add_cancel])
  rw [hz_eq, map_neg, harmonicProj_apply, neg_add_eq_sub]

/-- Vanishing of the harmonic extension residual characterizes triviality in `H¹(G, B; F)`. -/
theorem extensionResidual_eq_zero_iff_relH1_mk_eq_zero
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hL : IsStrictlyPositive (F.relLaplacian B M_U)) {s : BoundaryZeroCochain B}
    {z : FreeZeroCochain B} (hz : F.IsHarmonicExtension B M_U s z) :
    F.relCoboundary B z + F.boundaryToFreeCoboundary B s = 0 ↔
      (Submodule.Quotient.mk (F.boundaryToFreeCoboundary B s) : F.relH1 B) = 0 := by
  rw [F.extensionResidual_eq_harmonicProj B hL hz, harmonicProj_def,
    weightedHarmonicProj_eq_zero_iff hL, F.relH1_mk_eq_zero_iff]

/-- Hodge decomposition `C¹_U = im δ^{UU} ⊕ im (F.harmonicProj B M_U)`. -/
theorem isCompl_range_relCoboundary_range_harmonicProj
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hL : IsStrictlyPositive (F.relLaplacian B M_U)) :
    IsCompl (LinearMap.range (F.relCoboundary B).toLinearMap)
      (LinearMap.range (F.harmonicProj B M_U).toLinearMap) :=
  isCompl_range_self_range_weightedHarmonicProj hL

/-- Linear isomorphism `im (F.harmonicProj B M_U) ≃ₗ[ℝ] H¹(G, B; F)`. -/
def relHarmonicQuotientEquiv {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hL : IsStrictlyPositive (F.relLaplacian B M_U)) :
    LinearMap.range (F.harmonicProj B M_U).toLinearMap ≃ₗ[ℝ] F.relH1 B :=
  weightedHarmonicQuotientEquiv hL

/-- Evaluation of `F.relHarmonicQuotientEquiv B hL` returns `⟦y.1⟧`. -/
@[simp, grind =] theorem relHarmonicQuotientEquiv_apply
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hL : IsStrictlyPositive (F.relLaplacian B M_U))
    (y : LinearMap.range (F.harmonicProj B M_U).toLinearMap) :
    F.relHarmonicQuotientEquiv B hL y = Submodule.Quotient.mk y.1 := by rfl

/-- Evaluation of `(F.relHarmonicQuotientEquiv B hL).symm` on `⟦c⟧` returns
`F.harmonicProj B M_U c`. -/
@[simp, grind =] theorem relHarmonicQuotientEquiv_symm_mk
    {M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B}
    (hL : IsStrictlyPositive (F.relLaplacian B M_U)) (c : FreeOneCochain B) :
    ((F.relHarmonicQuotientEquiv B hL).symm (Submodule.Quotient.mk c) : FreeOneCochain B) =
      F.harmonicProj B M_U c := by rfl

end RelativeHodgeTheory

end DirectedNetworkSheaf

/-! ### Concrete Relative Hodge and Weighted Diffusive Witnesses -/

section Witnesses

private def finThreeSheaf : DirectedNetworkSheaf (fun _ : Fin 3 ↦ ℝ) (fun _ : Fin 3 ↦ ℝ) where
  src e := match e with | 0 => 0 | 1 => 0 | 2 => 1
  tgt e := match e with | 0 => 2 | 1 => 1 | 2 => 2
  srcMap _ := 1
  tgtMap _ := 1

private def finThreeSubcomplex : NetworkSubcomplex finThreeSheaf where
  boundaryVertex := {v | v = 0 ∨ v = 2}
  boundaryEdge := {e | e = 0}
  src_mem e he := by subst he; left; rfl
  tgt_mem e he := by subst he; right; rfl

private local instance instDecidablePredFinThreeBoundaryVertex :
    DecidablePred (· ∈ finThreeSubcomplex.boundaryVertex) :=
  fun v ↦ inferInstanceAs (Decidable (v = 0 ∨ v = 2))

private local instance instDecidablePredFinThreeBoundaryEdge :
    DecidablePred (· ∈ finThreeSubcomplex.boundaryEdge) :=
  fun e ↦ inferInstanceAs (Decidable (e = 0))

/-- Active `Fin 3` witness: 3-vertex, 3-edge directed network sheaf with nonempty boundary edge,
`M_U ≠ 1`, `δ^{BU} = 0`, `M_U`-self-adjoint but Euclidean non-self-adjoint `H`, unique harmonic
extension lowering slice energy, nonzero frustration `[c] ≠ 0`, and zero-frustration contrast
`[c₀] = 0`. -/
private theorem exists_networkSubcomplex_harmonicExtension_witness_finThree :
    ∃ (F : DirectedNetworkSheaf (fun _ : Fin 3 ↦ ℝ) (fun _ : Fin 3 ↦ ℝ))
      (B : NetworkSubcomplex F) (_instV : DecidablePred (· ∈ B.boundaryVertex))
      (_instE : DecidablePred (· ∈ B.boundaryEdge))
      (M_U : FreeOneCochain B →L[ℝ] FreeOneCochain B)
      (s s₀ : BoundaryZeroCochain B) (z : FreeZeroCochain B),
      M_U ≠ 1 ∧ (F.splitCoboundary B).blockEntry21 = 0 ∧
        IsStrictlyPositive (F.relLaplacian B M_U) ∧
        M_U ∘L F.harmonicProj B M_U = (F.harmonicProj B M_U).adjoint ∘L M_U ∧
        ¬ IsSelfAdjoint (F.harmonicProj B M_U) ∧ F.IsHarmonicExtension B M_U s z ∧
        weightedNormSq M_U (F.relCoboundary B z + F.boundaryToFreeCoboundary B s) <
          weightedNormSq M_U (F.boundaryToFreeCoboundary B s) ∧
        F.harmonicProj B M_U (F.boundaryToFreeCoboundary B s) ≠ 0 ∧
        (Submodule.Quotient.mk (F.boundaryToFreeCoboundary B s) : F.relH1 B) ≠ 0 ∧
        F.harmonicProj B M_U (F.boundaryToFreeCoboundary B s₀) = 0 ∧
        (Submodule.Quotient.mk (F.boundaryToFreeCoboundary B s₀) : F.relH1 B) = 0 := by
  let M_U : FreeOneCochain finThreeSubcomplex →L[ℝ] FreeOneCochain finThreeSubcomplex :=
    blockDiagEdgeOp (fun e ↦ if e.1 = 1 then (1 : ℝ →L[ℝ] ℝ) else (3 : ℝ) • (1 : ℝ →L[ℝ] ℝ))
  have hM_U : IsStrictlyPositive M_U := by
    rw [isStrictlyPositive_blockDiagEdgeOp_iff]; intro e; split_ifs
    · exact isStrictlyPositive_clm_one
    · exact isStrictlyPositive_clm_one.smul (by norm_num)
  have hMsa : IsSelfAdjoint M_U :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hM_U.nonneg).isSelfAdjoint
  have hL : IsStrictlyPositive (finThreeSheaf.relLaplacian finThreeSubcomplex M_U) := by
    rw [finThreeSheaf.isStrictlyPositive_relLaplacian_iff_relH0_eq_bot finThreeSubcomplex hM_U,
      Submodule.eq_bot_iff]
    intro z hz; rw [finThreeSheaf.mem_relH0_iff] at hz
    have h1 := congrArg (fun y : FreeOneCochain finThreeSubcomplex ↦ y ⟨1, by decide⟩) hz
    rw [finThreeSheaf.relCoboundary_apply, PiLp.zero_apply] at h1
    have hb0 : (0 : Fin 3) ∈ finThreeSubcomplex.boundaryVertex := by decide
    have hb1 : (1 : Fin 3) ∉ finThreeSubcomplex.boundaryVertex := by decide
    dsimp [finThreeSheaf] at h1
    simp only [hb0, hb1, dite_true, dite_false, sub_zero, one_apply_eq_self] at h1
    ext ⟨v, hv⟩
    have hv1 : v = 1 := by fin_cases v <;> simp_all [finThreeSubcomplex]
    subst hv1; rw [PiLp.zero_apply]; exact h1
  let s : BoundaryZeroCochain finThreeSubcomplex :=
    WithLp.toLp 2 (fun v ↦ if v.1 = 2 then (4 : ℝ) else 0)
  let s₀ : BoundaryZeroCochain finThreeSubcomplex := WithLp.toLp 2 (fun _ ↦ (4 : ℝ))
  let z : FreeZeroCochain finThreeSubcomplex := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  have hMne : M_U ≠ 1 := by
    intro h
    have hval := congrArg (fun T : FreeOneCochain finThreeSubcomplex →L[ℝ]
        FreeOneCochain finThreeSubcomplex ↦ (T (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))) ⟨2, by decide⟩) h
    simp [M_U, blockDiagEdgeOp_apply] at hval
  have huniv : (Finset.univ : Finset {e : Fin 3 // e ∉ finThreeSubcomplex.boundaryEdge}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨e, he⟩; fin_cases e <;> (first | exact absurd rfl he | simp)
  have h12 : (⟨1, by decide⟩ : {e : Fin 3 // e ∉ finThreeSubcomplex.boundaryEdge}) ≠
      ⟨2, by decide⟩ := by decide
  have hHE : finThreeSheaf.IsHarmonicExtension finThreeSubcomplex M_U s z := by
    rw [finThreeSheaf.isHarmonicExtension_iff]; refine ext_inner_left ℝ fun w ↦ ?_
    rw [inner_zero_right, inner_add_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, DirectedNetworkSheaf.relLaplacian_apply,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_add_right, ← map_add, PiLp.inner_apply, huniv, Finset.sum_pair h12]
    simp only [M_U, blockDiagEdgeOp_apply, PiLp.add_apply, DirectedNetworkSheaf.relCoboundary_apply,
      DirectedNetworkSheaf.boundaryToFreeCoboundary_apply, RCLike.inner_apply, conj_trivial]
    dsimp [finThreeSheaf, finThreeSubcomplex, s, z]; norm_num
  have hnotSa : ¬ IsSelfAdjoint (finThreeSheaf.harmonicProj finThreeSubcomplex M_U) := by
    intro hsa
    let w : FreeZeroCochain finThreeSubcomplex := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hcomm : ⟪finThreeSheaf.relCoboundary finThreeSubcomplex w,
          finThreeSheaf.harmonicProj finThreeSubcomplex M_U
            (finThreeSheaf.boundaryToFreeCoboundary finThreeSubcomplex s)⟫_ℝ =
        ⟪finThreeSheaf.harmonicProj finThreeSubcomplex M_U
            (finThreeSheaf.relCoboundary finThreeSubcomplex w),
          finThreeSheaf.boundaryToFreeCoboundary finThreeSubcomplex s⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hsa.adjoint_eq]
    rw [← finThreeSheaf.extensionResidual_eq_harmonicProj finThreeSubcomplex hL hHE,
      finThreeSheaf.harmonicProj_def, weightedHarmonicProj_apply_self hL, inner_zero_left,
      PiLp.inner_apply, huniv, Finset.sum_pair h12] at hcomm
    simp only [PiLp.add_apply, DirectedNetworkSheaf.relCoboundary_apply,
      DirectedNetworkSheaf.boundaryToFreeCoboundary_apply, RCLike.inner_apply, conj_trivial]
      at hcomm
    dsimp [finThreeSheaf, finThreeSubcomplex, w, s, z] at hcomm
    norm_num at hcomm
  have hdrop : weightedNormSq M_U (finThreeSheaf.relCoboundary finThreeSubcomplex z +
        finThreeSheaf.boundaryToFreeCoboundary finThreeSubcomplex s) <
      weightedNormSq M_U (finThreeSheaf.boundaryToFreeCoboundary finThreeSubcomplex s) := by
    simp only [weightedNormSq_apply, PiLp.inner_apply, huniv, Finset.sum_pair h12, M_U,
      blockDiagEdgeOp_apply, PiLp.add_apply, DirectedNetworkSheaf.relCoboundary_apply,
      DirectedNetworkSheaf.boundaryToFreeCoboundary_apply, RCLike.inner_apply, conj_trivial]
    dsimp [finThreeSheaf, finThreeSubcomplex, s, z]; norm_num
  have hHne : finThreeSheaf.harmonicProj finThreeSubcomplex M_U
      (finThreeSheaf.boundaryToFreeCoboundary finThreeSubcomplex s) ≠ 0 := by
    rw [← finThreeSheaf.extensionResidual_eq_harmonicProj finThreeSubcomplex hL hHE]
    intro h0
    have h1 := congrArg (fun y : FreeOneCochain finThreeSubcomplex ↦ y ⟨1, by decide⟩) h0
    simp only [PiLp.add_apply, PiLp.zero_apply, DirectedNetworkSheaf.relCoboundary_apply,
      DirectedNetworkSheaf.boundaryToFreeCoboundary_apply] at h1
    dsimp [finThreeSheaf, finThreeSubcomplex, s, z] at h1; norm_num at h1
  have hQne : (Submodule.Quotient.mk (finThreeSheaf.boundaryToFreeCoboundary finThreeSubcomplex s) :
      finThreeSheaf.relH1 finThreeSubcomplex) ≠ 0 := by
    intro h0
    rw [finThreeSheaf.relH1_mk_eq_zero_iff, ← weightedHarmonicProj_eq_zero_iff (M := M_U) hL] at h0
    exact hHne h0
  have hs0_exact : finThreeSheaf.boundaryToFreeCoboundary finThreeSubcomplex s₀ =
      finThreeSheaf.relCoboundary finThreeSubcomplex (WithLp.toLp 2 (fun _ ↦ (-4 : ℝ))) := by
    ext ⟨e, he⟩
    rw [DirectedNetworkSheaf.boundaryToFreeCoboundary_apply,
      DirectedNetworkSheaf.relCoboundary_apply]
    fin_cases e <;> (first | exact absurd rfl he | simp [finThreeSheaf, finThreeSubcomplex, s₀])
  refine ⟨finThreeSheaf, finThreeSubcomplex, inferInstance, inferInstance, M_U, s, s₀, z,
    hMne, finThreeSheaf.boundaryOfFreeCoboundary_eq_zero finThreeSubcomplex, hL,
    metric_comp_weightedHarmonicProj_eq hL hMsa, hnotSa, hHE, hdrop, hHne, hQne, ?_, ?_⟩
  · rw [hs0_exact]; exact weightedHarmonicProj_apply_self hL _
  · rw [finThreeSheaf.relH1_mk_eq_zero_iff]; exact ⟨_, hs0_exact.symm⟩

private def finTwoVecSheaf :
    DirectedNetworkSheaf (fun _ : Fin 2 ↦ ℝ) (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)) where
  src _ := 0
  tgt _ := 1
  srcMap _ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) !₂[1, 0]
  tgtMap _ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) !₂[1, -1]

private def finTwoVecSubcomplex : NetworkSubcomplex finTwoVecSheaf where
  boundaryVertex := {v | v = 0}
  boundaryEdge := ∅
  src_mem _ h := h.elim
  tgt_mem _ h := h.elim

private local instance instDecidablePredFinTwoVecBoundaryVertex :
    DecidablePred (· ∈ finTwoVecSubcomplex.boundaryVertex) :=
  fun v ↦ inferInstanceAs (Decidable (v = 0))

private local instance instDecidablePredFinTwoVecBoundaryEdge :
    DecidablePred (· ∈ finTwoVecSubcomplex.boundaryEdge) :=
  fun _ ↦ inferInstanceAs (Decidable False)

private def diagOneThreeCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[x 0, 3 * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }

private lemma isStrictlyPositive_diagOneThreeCLM : IsStrictlyPositive diagOneThreeCLM := by
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr ⟨?_, 1, one_pos, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
    simp only [ContinuousLinearMap.coe_coe, diagOneThreeCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial]
    norm_num; ring
  · simp only [RCLike.re_to_real, one_mul, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, diagOneThreeCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    norm_num; nlinarith [sq_nonneg (x 1)]

/-- Active `Fin 2` vector-stalk witness (`V = Fin 2`, `E = Fin 1`, edge stalk `ℝ²`):
unweighted `weightedDiffusiveOp D 1 = D.moorePenrose _` vs weighted `weightedDiffusiveOp D M ≠
D.moorePenrose _`. -/
private theorem exists_weightedDiffusiveOp_witness_finTwo :
    ∃ (F : DirectedNetworkSheaf (fun _ : Fin 2 ↦ ℝ) (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin 2)))
      (B : NetworkSubcomplex F) (_instV : DecidablePred (· ∈ B.boundaryVertex))
      (_instE : DecidablePred (· ∈ B.boundaryEdge))
      (M : FreeOneCochain B →L[ℝ] FreeOneCochain B)
      (hclosed : IsClosed ((F.relCoboundary B).range : Set (FreeOneCochain B))),
      IsStrictlyPositive M ∧ IsStrictlyPositive (metricLaplacian (F.relCoboundary B) 1) ∧
        IsStrictlyPositive (metricLaplacian (F.relCoboundary B) M) ∧
        weightedDiffusiveOp (F.relCoboundary B) 1 = (F.relCoboundary B).moorePenrose hclosed ∧
        weightedDiffusiveOp (F.relCoboundary B) M ≠ (F.relCoboundary B).moorePenrose hclosed := by
  let D : FreeZeroCochain finTwoVecSubcomplex →L[ℝ] FreeOneCochain finTwoVecSubcomplex :=
    finTwoVecSheaf.relCoboundary finTwoVecSubcomplex
  let M : FreeOneCochain finTwoVecSubcomplex →L[ℝ] FreeOneCochain finTwoVecSubcomplex :=
    blockDiagEdgeOp (fun _ ↦ diagOneThreeCLM)
  have hM : IsStrictlyPositive M := by
    rw [isStrictlyPositive_blockDiagEdgeOp_iff]; intro _; exact isStrictlyPositive_diagOneThreeCLM
  have hker : LinearMap.ker D.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hz
    have h0 := congrArg
      (fun y : FreeOneCochain finTwoVecSubcomplex ↦ y ⟨0, by simp [finTwoVecSubcomplex]⟩ 0) hz
    rw [DirectedNetworkSheaf.relCoboundary_apply, PiLp.zero_apply, PiLp.zero_apply] at h0
    have hb0 : (0 : Fin 2) ∈ finTwoVecSubcomplex.boundaryVertex := rfl
    have hb1 : (1 : Fin 2) ∉ finTwoVecSubcomplex.boundaryVertex := by decide
    dsimp [finTwoVecSheaf] at h0
    simp only [hb0, hb1, dite_true, dite_false, one_apply_eq_self] at h0
    ext ⟨v, hv⟩
    have hv1 : v = 1 := by fin_cases v <;> simp_all [finTwoVecSubcomplex]
    subst hv1; rw [PiLp.zero_apply]; simpa using h0
  have hL1 : IsStrictlyPositive (metricLaplacian D 1) :=
    isStrictlyPositive_metricLaplacian_of_finiteDimensional isStrictlyPositive_clm_one hker
  have hLM : IsStrictlyPositive (metricLaplacian D M) :=
    isStrictlyPositive_metricLaplacian_of_finiteDimensional hM hker
  have hclosed : IsClosed (D.range : Set (FreeOneCochain finTwoVecSubcomplex)) :=
    isClosed_range_of_isStrictlyPositive_metricLaplacian isStrictlyPositive_clm_one hL1
  have hmp : weightedDiffusiveOp D 1 = D.moorePenrose hclosed :=
    weightedDiffusiveOp_one_eq_moorePenrose hL1 hclosed
  let y : FreeOneCochain finTwoVecSubcomplex := WithLp.toLp 2 (fun _ ↦ !₂[0, 1])
  let z1 : FreeZeroCochain finTwoVecSubcomplex := WithLp.toLp 2 (fun _ ↦ (-(1 / 2 : ℝ)))
  let zM : FreeZeroCochain finTwoVecSubcomplex := WithLp.toLp 2 (fun _ ↦ (-(3 / 4 : ℝ)))
  have huniv : (Finset.univ : Finset {e : Fin 1 // e ∉ finTwoVecSubcomplex.boundaryEdge}) =
      {⟨0, by simp [finTwoVecSubcomplex]⟩} := by ext ⟨e, _⟩; fin_cases e; simp
  have hz1 : metricLaplacian D 1 z1 = D.adjoint ((1 : FreeOneCochain finTwoVecSubcomplex →L[ℝ]
      FreeOneCochain finTwoVecSubcomplex) y) := by
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [metricLaplacian_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self, one_apply_eq_self,
      PiLp.inner_apply, PiLp.inner_apply, huniv, Finset.sum_singleton, Finset.sum_singleton]
    simp only [D, DirectedNetworkSheaf.relCoboundary_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    dsimp [finTwoVecSheaf, finTwoVecSubcomplex, y, z1]; simp only [one_apply_eq_self]; ring
  have hzM : metricLaplacian D M zM = D.adjoint (M y) := by
    refine ext_inner_left ℝ fun w ↦ ?_
    rw [metricLaplacian_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
      huniv, Finset.sum_singleton, Finset.sum_singleton]
    simp only [D, M, blockDiagEdgeOp_apply, DirectedNetworkSheaf.relCoboundary_apply,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    dsimp [finTwoVecSheaf, finTwoVecSubcomplex, diagOneThreeCLM, y, zM]
    simp only [one_apply_eq_self]; ring
  have hG1y : weightedDiffusiveOp D 1 y = z1 := by
    have h := congrArg (⇑(Ring.inverse (metricLaplacian D 1))) hz1
    rw [ringInverse_comp_apply hL1] at h; exact h.symm
  have hGMy : weightedDiffusiveOp D M y = zM := by
    have h := congrArg (⇑(Ring.inverse (metricLaplacian D M))) hzM
    rw [ringInverse_comp_apply hLM] at h; exact h.symm
  have hne : weightedDiffusiveOp D M ≠ D.moorePenrose hclosed := by
    intro heq
    have hy := congrArg (fun T : FreeOneCochain finTwoVecSubcomplex →L[ℝ]
        FreeZeroCochain finTwoVecSubcomplex ↦ (T y) ⟨1, by simp [finTwoVecSubcomplex]⟩) heq
    rw [hGMy, ← hmp, hG1y] at hy; dsimp [zM, z1] at hy; norm_num at hy
  exact ⟨finTwoVecSheaf, finTwoVecSubcomplex, inferInstance, inferInstance, M, hclosed,
    hM, hL1, hLM, hmp, hne⟩

end Witnesses

end PaperLib.NetworkSheaf
