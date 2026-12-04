/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.LumerRange
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import PaperLib.Analysis.InnerProductSpace.CompactNumericalRange
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Bridges Between Restricted Point Spectra, Normal Subspaces, and Numerical Ranges

This module bridges the restricted point-spectrum and spectral-separation framework of
`TauCeti.Analysis.InnerProductSpace.PointSpectrum` and the normal-operator eigenspace theory of
`TauCeti.Analysis.InnerProductSpace.NormalOperator` with the numerical-range, Toeplitz–Hausdorff
convexity, Lumer support-function, and compact-operator dichotomy theory of
`PaperLib.Analysis.InnerProductSpace.NumericalRange`,
`PaperLib.Analysis.InnerProductSpace.LumerRange`, and
`PaperLib.Analysis.InnerProductSpace.CompactNumericalRange`. All results are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.OperatorTheory.signFlipFinTwo`: the self-adjoint diagonal sign-flip
  operator `diag(1, -1)` on `EuclideanSpace ℂ (Fin 2)`.

## Main results

1. **Point-spectrum inclusions and numerical-range separation**:
   - `PaperLib.Analysis.OperatorTheory.mem_numericalRange_of_hasEigenvector`,
     `PaperLib.Analysis.OperatorTheory.mem_numericalRange_of_hasEigenvalue`,
     `PaperLib.Analysis.OperatorTheory.pointSpectrum_subset_numericalRange`: every eigenvalue of a
     bounded linear operator lies in its numerical range.
   - `PaperLib.Analysis.OperatorTheory.mem_numericalRange_of_mem_restrictedPointSpectrum`,
     `PaperLib.Analysis.OperatorTheory.restrictedPointSpectrum_subset_numericalRange`,
     `PaperLib.Analysis.OperatorTheory.abs_le_numericalRadius_of_mem_restrictedPointSpectrum`,
     `PaperLib.Analysis.OperatorTheory.pointSpectrumIn_closedBall_numericalRadius`: restricted point
     spectra embed into the numerical range and satisfy `|μ| ≤ T.numericalRadius`.
   - `PaperLib.Analysis.OperatorTheory.le_supRe_of_mem_restrictedPointSpectrum`,
     `PaperLib.Analysis.OperatorTheory.neg_supRe_neg_le_of_mem_restrictedPointSpectrum`,
     `PaperLib.Analysis.OperatorTheory.pointSpectrumIn_Icc_of_lumerSupport`: containment of
     restricted point spectra in the Lumer real-part interval `[-((-T).supRe), T.supRe]`.
   - `PaperLib.Analysis.OperatorTheory.pointSpectraSeparated_of_numericalRange_sep`,
     `PaperLib.Analysis.OperatorTheory.pointOrderedGap_of_lumerSupport`,
     `PaperLib.Analysis.OperatorTheory.pointSpectraSeparated_of_lumerSupport`,
     `PaperLib.Analysis.OperatorTheory.pointIntervalExteriorGap_of_lumerSupport_above`,
     `PaperLib.Analysis.OperatorTheory.pointIntervalExteriorGap_of_lumerSupport_below`: sufficient
     numerical-range and Lumer-support conditions for `Module.End.PointSpectraSeparated`,
     `Module.End.PointOrderedGap`, and `Module.End.PointIntervalExteriorGap`.

2. **Normal operators and orthogonality of point-spectral subspaces**:
   - `PaperLib.Analysis.OperatorTheory.isStarNormal_sub_smul_one`,
     `PaperLib.Analysis.OperatorTheory.isStarNormal_adjoint`,
     `PaperLib.Analysis.OperatorTheory.hasEigenvalue_adjoint_iff_star_of_isStarNormal`,
     `PaperLib.Analysis.OperatorTheory.eigenspace_orth_of_isStarNormal`: normal scalar shifts,
     adjoints, conjugate-eigenvalue equivalences, and orthogonality of distinct eigenspaces.
   - `PaperLib.Analysis.OperatorTheory.pointSpectralSubspaces_orth_of_normal`,
     `PaperLib.Analysis.OperatorTheory.map_adjoint_pointSpectralSubspace_le_of_normal`,
     `PaperLib.Analysis.OperatorTheory.pointSpectralSubspace_adjoint_eq_of_normal`,
     `PaperLib.Analysis.OperatorTheory.restrictedPointSpectrum_adjoint_eq_of_normal`: disjoint real
     sets select mutually orthogonal point-spectral subspaces invariant under `T.adjoint`.

3. **Toeplitz–Hausdorff convexity, Lumer support functions, and numerical radius equivalence**:
   - `PaperLib.Analysis.OperatorTheory.toeplitzHausdorff_convex_numericalRange`,
     `PaperLib.Analysis.OperatorTheory.toeplitzHausdorff_convex_closure_numericalRange`: convexity
     of `W(T)` and `closure W(T)`.
   - `PaperLib.Analysis.OperatorTheory.lumerSupport_eq_supportFun_numericalRangeConvexBody`,
     `PaperLib.Analysis.OperatorTheory.mem_closure_numericalRange_iff_forall_lumerSupport`,
     `PaperLib.Analysis.OperatorTheory.mem_closure_numericalRange_iff_forall_real_lumerSupport`:
     exponential-direction support characterization of `closure W(T)`.
   - `PaperLib.Analysis.OperatorTheory.lumerSupport_bounds_numericalRadius`,
     `PaperLib.Analysis.OperatorTheory.numericalRadius_equiv_opNorm`,
     `PaperLib.Analysis.OperatorTheory.numericalRadius_equiv_opNorm_sharp`: Lumer support supremum
     representation and sharp two-sided norm equivalence `r(T) ≤ ‖T‖ ≤ 2 * r(T)`.

4. **Compact-operator point spectrum and numerical range compactness**:
   - `PaperLib.Analysis.OperatorTheory.isCompact_numericalRange_of_hasEigenvalue_zero`,
     `isCompact_numericalRange_of_zero_mem_restrictedPointSpectrum`,
     `zero_notMem_restrictedPointSpectrum_of_not_isCompact_numericalRange`, and
     `isCompact_closure_numericalRange_of_isCompactOperator_infDim`:
     bridging zero in the restricted point spectrum with compactness of `W(T)` and `closure W(T)`.

## References

* [J. B. Conway, *A Course in Functional Analysis*][conway1990] (1990), Graduate Texts in
  Mathematics 96, Ch. II, Ch. VI, Ch. IX, ISBN 0-387-97245-5, Zbl 0706.46003.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), McGraw-Hill, New York, Ch. 12, ISBN
  0-07-054236-8, Zbl 0867.46001.

## Tags

numerical range, point spectrum, normal operator, Lumer support, Toeplitz-Hausdorff,
compact operator
-/

public section

open Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace PaperLib.Analysis.OperatorTheory

/-! ### Private Unit-Normalization and Restricted-Spectrum Helpers -/

section Helpers

private noncomputable def normalizeUnit {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x : E) : E :=
  ((‖x‖ : 𝕜)⁻¹) • x

private lemma norm_normalizeUnit {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {x : E} (hx : x ≠ 0) :
    ‖normalizeUnit (𝕜 := 𝕜) x‖ = 1 := by
  rw [normalizeUnit, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma inner_apply_self_normalizeUnit_of_eigenvector {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {T : E →L[𝕜] E} {μ : 𝕜} {x : E}
    (hx0 : x ≠ 0) (hx : T x = μ • x) :
    ⟪normalizeUnit (𝕜 := 𝕜) x, T (normalizeUnit (𝕜 := 𝕜) x)⟫_𝕜 = μ := by
  have hu : ‖normalizeUnit (𝕜 := 𝕜) x‖ = 1 := norm_normalizeUnit hx0
  have hTu : T (normalizeUnit (𝕜 := 𝕜) x) = μ • normalizeUnit (𝕜 := 𝕜) x := by
    rw [normalizeUnit, map_smul, hx, smul_comm]
  rw [hTu, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow, mul_one]

private lemma hasEigenvalue_of_mem_restrictedPointSpectrum {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {T : E →ₗ[𝕜] E} {U : Submodule 𝕜 E} {μ : ℝ}
    (hμ : μ ∈ Module.End.restrictedPointSpectrum T U) :
    Module.End.HasEigenvalue T (μ : 𝕜) := by
  have htop : μ ∈ Module.End.restrictedPointSpectrum T ⊤ :=
    Module.End.restrictedPointSpectrum_mono le_top hμ
  rwa [Module.End.restrictedPointSpectrum_top] at htop

end Helpers

/-! ### Point-Spectrum Inclusions and Numerical-Range Separation -/

section PointSpectrumNumericalRange

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Every eigenvalue associated with an eigenvector of `(T : E →ₗ[𝕜] E)` lies in
`T.numericalRange`. -/
theorem mem_numericalRange_of_hasEigenvector {T : E →L[𝕜] E} {μ : 𝕜} {x : E}
    (hx : Module.End.HasEigenvector (T : E →ₗ[𝕜] E) μ x) : μ ∈ T.numericalRange := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hx
  rcases hx with ⟨hTx, hx0⟩
  change T x = μ • x at hTx
  refine ContinuousLinearMap.mem_numericalRange_iff.mpr ⟨normalizeUnit (𝕜 := 𝕜) x, ?_, ?_⟩
  · exact norm_normalizeUnit hx0
  · exact inner_apply_self_normalizeUnit_of_eigenvector hx0 hTx

/-- Every eigenvalue of `(T : E →ₗ[𝕜] E)` lies in `T.numericalRange`. -/
theorem mem_numericalRange_of_hasEigenvalue {T : E →L[𝕜] E} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ) : μ ∈ T.numericalRange := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  exact mem_numericalRange_of_hasEigenvector hx

/-- The entire point spectrum of `(T : E →ₗ[𝕜] E)` is contained in `T.numericalRange`. -/
theorem pointSpectrum_subset_numericalRange (T : E →L[𝕜] E) :
    {μ : 𝕜 | Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ} ⊆ T.numericalRange :=
  fun _ hμ ↦ mem_numericalRange_of_hasEigenvalue hμ

/-- Every real eigenvalue in `Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U` embeds into
`T.numericalRange`. -/
theorem mem_numericalRange_of_mem_restrictedPointSpectrum {T : E →L[𝕜] E}
    {U : Submodule 𝕜 E} {μ : ℝ}
    (hμ : μ ∈ Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U) :
    (μ : 𝕜) ∈ T.numericalRange :=
  mem_numericalRange_of_hasEigenvalue (hasEigenvalue_of_mem_restrictedPointSpectrum hμ)

/-- The coerced image of `Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U` in `𝕜` is
contained in `T.numericalRange`. -/
theorem restrictedPointSpectrum_subset_numericalRange (T : E →L[𝕜] E) (U : Submodule 𝕜 E) :
    ((↑) : ℝ → 𝕜) '' Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U ⊆ T.numericalRange := by
  rintro _ ⟨μ, hμ, rfl⟩
  exact mem_numericalRange_of_mem_restrictedPointSpectrum hμ

/-- Every eigenvalue of `(T : E →ₗ[𝕜] E)` has norm bounded by `T.numericalRadius`. -/
theorem norm_le_numericalRadius_of_hasEigenvalue {T : E →L[𝕜] E} {μ : 𝕜}
    (hμ : Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ) : ‖μ‖ ≤ T.numericalRadius :=
  le_csSup T.bddAbove_norm_image_numericalRange ⟨μ, mem_numericalRange_of_hasEigenvalue hμ, rfl⟩

/-- Every real eigenvalue in `Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U` has absolute
value bounded by `T.numericalRadius`. -/
theorem abs_le_numericalRadius_of_mem_restrictedPointSpectrum {T : E →L[𝕜] E}
    {U : Submodule 𝕜 E} {μ : ℝ}
    (hμ : μ ∈ Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U) :
    |μ| ≤ T.numericalRadius := by
  have hnorm : ‖(μ : 𝕜)‖ ≤ T.numericalRadius :=
    norm_le_numericalRadius_of_hasEigenvalue (hasEigenvalue_of_mem_restrictedPointSpectrum hμ)
  simpa [RCLike.norm_ofReal] using hnorm

/-- The restricted point spectrum of `(T : E →ₗ[𝕜] E)` on any subspace `U` lies in the closed
interval `[-T.numericalRadius, T.numericalRadius]`. -/
theorem pointSpectrumIn_closedBall_numericalRadius (T : E →L[𝕜] E) (U : Submodule 𝕜 E) :
    Module.End.PointSpectrumIn (T : E →ₗ[𝕜] E) U (Metric.closedBall (0 : ℝ) T.numericalRadius) := by
  rw [Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset]
  intro μ hμ
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact abs_le_numericalRadius_of_mem_restrictedPointSpectrum hμ

/-- The restricted point spectra of `S` on `U` and `T` on `V` are separated by `δ` whenever
their numerical ranges are separated by `δ`. -/
theorem pointSpectraSeparated_of_numericalRange_sep {S : E →L[𝕜] E} (U : Submodule 𝕜 E)
    {T : F →L[𝕜] F} (V : Submodule 𝕜 F) {δ : ℝ}
    (hsep : ∀ z ∈ S.numericalRange, ∀ w ∈ T.numericalRange, δ ≤ ‖z - w‖) :
    Module.End.PointSpectraSeparated (S : E →ₗ[𝕜] E) U (T : F →ₗ[𝕜] F) V δ := by
  rw [Module.End.pointSpectraSeparated_iff]
  intro μ hμ ν hν
  have hS : (μ : 𝕜) ∈ S.numericalRange := mem_numericalRange_of_mem_restrictedPointSpectrum hμ
  have hT : (ν : 𝕜) ∈ T.numericalRange := mem_numericalRange_of_mem_restrictedPointSpectrum hν
  have hdist := hsep (μ : 𝕜) hS (ν : 𝕜) hT
  rw [← RCLike.ofReal_sub, RCLike.norm_ofReal] at hdist
  exact hdist

/-- Separation of the closed numerical ranges of `S` and `T` by `δ` implies separation of their
restricted point spectra by `δ`. -/
theorem pointSpectraSeparated_of_closure_numericalRange_sep {S : E →L[𝕜] E} (U : Submodule 𝕜 E)
    {T : F →L[𝕜] F} (V : Submodule 𝕜 F) {δ : ℝ}
    (hsep : ∀ z ∈ closure S.numericalRange, ∀ w ∈ closure T.numericalRange, δ ≤ ‖z - w‖) :
    Module.End.PointSpectraSeparated (S : E →ₗ[𝕜] E) U (T : F →ₗ[𝕜] F) V δ :=
  pointSpectraSeparated_of_numericalRange_sep U V fun _ hz _ hw ↦
    hsep _ (subset_closure hz) _ (subset_closure hw)

end PointSpectrumNumericalRange

section ComplexLumerPointSpectrum

variable {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Every complex eigenvalue `μ` of `(T : H →ₗ[ℂ] H)` satisfies `μ.re ≤ T.supRe`. -/
theorem re_le_supRe_of_hasEigenvalue [Nontrivial H] {T : H →L[ℂ] H} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (T : H →ₗ[ℂ] H) μ) : μ.re ≤ T.supRe := by
  have hmem : μ ∈ T.numericalRangeConvexBody :=
    subset_closure (mem_numericalRange_of_hasEigenvalue hμ)
  rw [T.supRe_eq_supportFun_reCLM]
  exact T.numericalRangeConvexBody.apply_le_supportFun Complex.reCLM hmem

/-- Every complex eigenvalue `μ` of `(T : H →ₗ[ℂ] H)` satisfies `-((-T).supRe) ≤ μ.re`. -/
theorem neg_supRe_neg_le_re_of_hasEigenvalue [Nontrivial H] {T : H →L[ℂ] H} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (T : H →ₗ[ℂ] H) μ) : -((-T).supRe) ≤ μ.re := by
  have hmem : -μ ∈ (-T).numericalRangeConvexBody := by
    refine subset_closure ?_
    rw [ContinuousLinearMap.numericalRange_neg, Set.mem_neg, neg_neg]
    exact mem_numericalRange_of_hasEigenvalue hμ
  have hle : (-μ).re ≤ (-T).supRe := by
    rw [(-T).supRe_eq_supportFun_reCLM]
    exact (-T).numericalRangeConvexBody.apply_le_supportFun Complex.reCLM hmem
  rw [Complex.neg_re] at hle
  linarith

/-- Every real eigenvalue `μ` in `Module.End.restrictedPointSpectrum (T : H →ₗ[ℂ] H) U` satisfies
`μ ≤ T.supRe`. -/
theorem le_supRe_of_mem_restrictedPointSpectrum [Nontrivial H] {T : H →L[ℂ] H}
    {U : Submodule ℂ H} {μ : ℝ}
    (hμ : μ ∈ Module.End.restrictedPointSpectrum (T : H →ₗ[ℂ] H) U) : μ ≤ T.supRe := by
  simpa using re_le_supRe_of_hasEigenvalue (hasEigenvalue_of_mem_restrictedPointSpectrum hμ)

/-- Every real eigenvalue `μ` in `Module.End.restrictedPointSpectrum (T : H →ₗ[ℂ] H) U` satisfies
`-((-T).supRe) ≤ μ`. -/
theorem neg_supRe_neg_le_of_mem_restrictedPointSpectrum [Nontrivial H] {T : H →L[ℂ] H}
    {U : Submodule ℂ H} {μ : ℝ}
    (hμ : μ ∈ Module.End.restrictedPointSpectrum (T : H →ₗ[ℂ] H) U) : -((-T).supRe) ≤ μ := by
  simpa using
    neg_supRe_neg_le_re_of_hasEigenvalue (hasEigenvalue_of_mem_restrictedPointSpectrum hμ)

/-- The restricted point spectrum of `(T : H →ₗ[ℂ] H)` on any subspace `U` is contained in the
Lumer support interval `[-((-T).supRe), T.supRe]`. -/
theorem pointSpectrumIn_Icc_of_lumerSupport [Nontrivial H] (T : H →L[ℂ] H)
    (U : Submodule ℂ H) :
    Module.End.PointSpectrumIn (T : H →ₗ[ℂ] H) U (Set.Icc (-((-T).supRe)) T.supRe) := by
  rw [Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset]
  intro μ hμ
  exact ⟨neg_supRe_neg_le_of_mem_restrictedPointSpectrum hμ,
    le_supRe_of_mem_restrictedPointSpectrum hμ⟩

/-- Every complex eigenvalue `μ` of `(T : H →ₗ[ℂ] H)` satisfies the rotated Lumer support bound
`Re(e^{i θ} μ) ≤ (e^{i θ} • T).supRe`. -/
theorem directional_re_le_lumerSupport_of_hasEigenvalue [Nontrivial H] {T : H →L[ℂ] H}
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (T : H →ₗ[ℂ] H) μ) (θ : ℝ) :
    (Complex.exp (Complex.I * θ) * μ).re ≤ (Complex.exp (Complex.I * θ) • T).supRe := by
  have hmem : μ ∈ T.numericalRangeConvexBody :=
    subset_closure (mem_numericalRange_of_hasEigenvalue hμ)
  rw [T.supRe_eq_supportFun_numericalRangeConvexBody (Complex.exp (Complex.I * θ))]
  simpa [Complex.reMulDual_apply] using
    T.numericalRangeConvexBody.apply_le_supportFun
      (Complex.reMulDual (Complex.exp (Complex.I * θ))) hmem

/-- Every positive operator `T : H →L[ℂ] H` has nonnegative restricted point spectrum on every
subspace `U`. -/
theorem pointSpectrumIn_nonneg_of_isPositive {T : H →L[ℂ] H} (hT : T.IsPositive)
    (U : Submodule ℂ H) : Module.End.PointSpectrumIn (T : H →ₗ[ℂ] H) U (Set.Ici 0) := by
  rw [Module.End.pointSpectrumIn_iff_restrictedPointSpectrum_subset]
  intro μ hμ
  have hmem : (μ : ℂ) ∈ T.numericalRange := mem_numericalRange_of_mem_restrictedPointSpectrum hμ
  have hpos := (ContinuousLinearMap.isPositive_iff_numericalRange T).mp hT (μ : ℂ) hmem
  simpa using hpos.2

/-- If `S.supRe + δ ≤ -((-T).supRe)`, then the restricted point spectra of `S` on `U` and `T` on
`V` satisfy an ordered gap with margin `δ`. -/
theorem pointOrderedGap_of_lumerSupport [Nontrivial H₁] [Nontrivial H₂]
    {S : H₁ →L[ℂ] H₁} (U : Submodule ℂ H₁) {T : H₂ →L[ℂ] H₂} (V : Submodule ℂ H₂) {δ : ℝ}
    (hgap : S.supRe + δ ≤ -((-T).supRe)) :
    Module.End.PointOrderedGap (S : H₁ →ₗ[ℂ] H₁) U (T : H₂ →ₗ[ℂ] H₂) V δ := by
  refine Module.End.PointOrderedGap.of_pointSpectrumIn (a := S.supRe) ?_ ?_
  · exact (pointSpectrumIn_Icc_of_lumerSupport S U).mono le_rfl fun _ h ↦ h.2
  · exact (pointSpectrumIn_Icc_of_lumerSupport T V).mono le_rfl fun _ h ↦ hgap.trans h.1

/-- If `S.supRe + δ ≤ -((-T).supRe)`, then the restricted point spectra of `S` on `U` and `T` on
`V` are separated by `δ`. -/
theorem pointSpectraSeparated_of_lumerSupport [Nontrivial H₁] [Nontrivial H₂]
    {S : H₁ →L[ℂ] H₁} (U : Submodule ℂ H₁) {T : H₂ →L[ℂ] H₂} (V : Submodule ℂ H₂) {δ : ℝ}
    (hgap : S.supRe + δ ≤ -((-T).supRe)) :
    Module.End.PointSpectraSeparated (S : H₁ →ₗ[ℂ] H₁) U (T : H₂ →ₗ[ℂ] H₂) V δ :=
  (pointOrderedGap_of_lumerSupport U V hgap).pointSpectraSeparated

/-- Lumer support bounds above yield an interval/exterior gap when `[-((-S).supRe), S.supRe] ⊆
[a, b]` and `b + δ ≤ -((-T).supRe)`. -/
theorem pointIntervalExteriorGap_of_lumerSupport_above [Nontrivial H₁] [Nontrivial H₂]
    {S : H₁ →L[ℂ] H₁} (U : Submodule ℂ H₁) {T : H₂ →L[ℂ] H₂} (V : Submodule ℂ H₂)
    {a b δ : ℝ} (ha : a ≤ -((-S).supRe)) (hb : S.supRe ≤ b)
    (hgap : b + δ ≤ -((-T).supRe)) :
    Module.End.PointIntervalExteriorGap (S : H₁ →ₗ[ℂ] H₁) U (T : H₂ →ₗ[ℂ] H₂) V a b δ := by
  refine ⟨?_, ?_⟩
  · exact (pointSpectrumIn_Icc_of_lumerSupport S U).mono le_rfl
      (Set.Icc_subset_Icc ha hb)
  · refine (pointSpectrumIn_Icc_of_lumerSupport T V).mono le_rfl fun ν hν ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
    exact fun _ ↦ by linarith [hν.1]

/-- Lumer support bounds below yield an interval/exterior gap when `[-((-S).supRe), S.supRe] ⊆
[a, b]` and `T.supRe ≤ a - δ`. -/
theorem pointIntervalExteriorGap_of_lumerSupport_below [Nontrivial H₁] [Nontrivial H₂]
    {S : H₁ →L[ℂ] H₁} (U : Submodule ℂ H₁) {T : H₂ →L[ℂ] H₂} (V : Submodule ℂ H₂)
    {a b δ : ℝ} (ha : a ≤ -((-S).supRe)) (hb : S.supRe ≤ b)
    (hgap : T.supRe ≤ a - δ) :
    Module.End.PointIntervalExteriorGap (S : H₁ →ₗ[ℂ] H₁) U (T : H₂ →ₗ[ℂ] H₂) V a b δ := by
  refine ⟨?_, ?_⟩
  · exact (pointSpectrumIn_Icc_of_lumerSupport S U).mono le_rfl
      (Set.Icc_subset_Icc ha hb)
  · refine (pointSpectrumIn_Icc_of_lumerSupport T V).mono le_rfl fun ν hν ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
    exact fun _ ↦ by linarith [hν.2]

end ComplexLumerPointSpectrum

/-! ### Normal Operators and Orthogonality of Point-Spectral Subspaces -/

section NormalOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- Shifting a normal continuous linear operator by a scalar multiple of the identity remains
normal. -/
theorem isStarNormal_sub_smul_one (T : E →L[𝕜] E) [IsStarNormal T] (μ : 𝕜) :
    IsStarNormal (T - μ • (1 : E →L[𝕜] E)) :=
  Commute.isStarNormal_sub (by simpa using (Commute.one_right T).smul_right (star μ))

/-- The adjoint of a normal bounded linear operator is normal. -/
theorem isStarNormal_adjoint (T : E →L[𝕜] E) [IsStarNormal T] : IsStarNormal T.adjoint := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  infer_instance

/-- For a normal operator `T`, `T.adjoint` has eigenvalue `star μ` if and only if `T` has
eigenvalue `μ`. -/
theorem hasEigenvalue_adjoint_iff_star_of_isStarNormal (T : E →L[𝕜] E) [IsStarNormal T] (μ : 𝕜) :
    Module.End.HasEigenvalue (T.adjoint : E →ₗ[𝕜] E) (star μ) ↔
      Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) μ := by
  change Module.End.eigenspace (T.adjoint : E →ₗ[𝕜] E) (star μ) ≠ ⊥ ↔
    Module.End.eigenspace (T : E →ₗ[𝕜] E) μ ≠ ⊥
  rw [RCLike.star_def, IsStarNormal.eigenspace_adjoint inferInstance μ]

/-- Distinct eigenspaces of a normal operator `T` are mutually orthogonal. -/
theorem eigenspace_orth_of_isStarNormal (T : E →L[𝕜] E) [IsStarNormal T] {μ ν : 𝕜}
    (hμν : μ ≠ ν) :
    Module.End.eigenspace (T : E →ₗ[𝕜] E) μ ⟂ Module.End.eigenspace (T : E →ₗ[𝕜] E) ν :=
  (IsStarNormal.orthogonalFamily_eigenspaces inferInstance).isOrtho hμν

/-- Point-spectral subspaces of a normal operator `T` selected by disjoint real sets are mutually
orthogonal. -/
theorem pointSpectralSubspaces_orth_of_normal (T : E →L[𝕜] E) [IsStarNormal T]
    {Ω Ω' : Set ℝ} (h : Disjoint Ω Ω') :
    Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω ⟂
      Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω' := by
  rw [Module.End.pointSpectralSubspace_eq_iSup, Module.End.pointSpectralSubspace_eq_iSup]
  refine Submodule.isOrtho_iSup_left.mpr fun μ ↦ Submodule.isOrtho_iSup_left.mpr fun hμ ↦
    Submodule.isOrtho_iSup_right.mpr fun ν ↦ Submodule.isOrtho_iSup_right.mpr fun hν ↦ ?_
  refine eigenspace_orth_of_isStarNormal T ?_
  rw [Ne, RCLike.ofReal_inj]
  rintro rfl
  exact Set.disjoint_left.mp h hμ hν

/-- Every point-spectral subspace of a normal operator is orthogonal to the point-spectral
subspace of the complement. -/
theorem pointSpectralSubspace_le_orthogonal_compl_of_normal (T : E →L[𝕜] E) [IsStarNormal T]
    (Ω : Set ℝ) :
    Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω ≤
      (Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ωᶜ)ᗮ :=
  Submodule.isOrtho_iff_le.mp
    (pointSpectralSubspaces_orth_of_normal T disjoint_compl_right)

/-- Every point-spectral subspace of a normal operator `T` is invariant under `T.adjoint`. -/
theorem map_adjoint_pointSpectralSubspace_le_of_normal (T : E →L[𝕜] E) [IsStarNormal T]
    (Ω : Set ℝ) :
    (Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω).map (T.adjoint : E →ₗ[𝕜] E) ≤
      Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω := by
  refine Module.End.map_pointSpectralSubspace_le_of_commute ?_
  change (T : E →ₗ[𝕜] E) ∘ₗ (T.adjoint : E →ₗ[𝕜] E) =
    (T.adjoint : E →ₗ[𝕜] E) ∘ₗ (T : E →ₗ[𝕜] E)
  have hcomm : star T * T = T * star T := star_comm_self' T
  rw [ContinuousLinearMap.star_eq_adjoint] at hcomm
  ext x
  exact DFunLike.congr_fun hcomm.symm x

/-- For a normal operator `T`, `T.adjoint` and `T` share the exact same point-spectral subspaces
for real eigenvalue sets `Ω ⊆ ℝ`. -/
theorem pointSpectralSubspace_adjoint_eq_of_normal (T : E →L[𝕜] E) [IsStarNormal T]
    (Ω : Set ℝ) :
    Module.End.pointSpectralSubspace (T.adjoint : E →ₗ[𝕜] E) Ω =
      Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω := by
  rw [Module.End.pointSpectralSubspace_eq_iSup, Module.End.pointSpectralSubspace_eq_iSup]
  have heq (μ : ℝ) :
      Module.End.eigenspace (T.adjoint : E →ₗ[𝕜] E) (μ : 𝕜) =
        Module.End.eigenspace (T : E →ₗ[𝕜] E) (μ : 𝕜) := by
    simpa [RCLike.conj_ofReal] using IsStarNormal.eigenspace_adjoint inferInstance (μ : 𝕜)
  simp only [heq]

/-- For a normal operator `T` and any subspace `U`, `T.adjoint` and `T` have the exact same
restricted point spectrum on `U`. -/
theorem restrictedPointSpectrum_adjoint_eq_of_normal (T : E →L[𝕜] E) [IsStarNormal T]
    (U : Submodule 𝕜 E) :
    Module.End.restrictedPointSpectrum (T.adjoint : E →ₗ[𝕜] E) U =
      Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U := by
  ext μ
  simp only [Module.End.mem_restrictedPointSpectrum_iff]
  refine ⟨fun ⟨x, hxU, hx0, hx⟩ ↦ ⟨x, hxU, hx0, ?_⟩,
    fun ⟨x, hxU, hx0, hx⟩ ↦ ⟨x, hxU, hx0, ?_⟩⟩
  · exact (IsStarNormal.adjoint_apply_eq_smul_iff inferInstance (μ : 𝕜) x).mp
      (by simpa [RCLike.conj_ofReal] using hx)
  · simpa [RCLike.conj_ofReal] using
      (IsStarNormal.adjoint_apply_eq_smul_iff inferInstance (μ : 𝕜) x).mpr hx

end NormalOperators

/-! ### Toeplitz–Hausdorff Convexity, Lumer Support Functions, and Numerical Radius -/

section ToeplitzHausdorffLumer

/-- **Toeplitz–Hausdorff convexity theorem**: the numerical range `T.numericalRange` is real-convex
on every normed inner product space over `ℝ` or `ℂ`. -/
theorem toeplitzHausdorff_convex_numericalRange {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) :
    Convex ℝ T.numericalRange :=
  T.convex_numericalRange

/-- The closure of the numerical range `closure T.numericalRange` is real-convex on every normed
inner product space over `ℝ` or `ℂ`. -/
theorem toeplitzHausdorff_convex_closure_numericalRange {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (T : E →L[𝕜] E) :
    Convex ℝ (closure T.numericalRange) :=
  T.convex_numericalRange.closure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Lumer directional real-part supremum `(exp (I * θ) • T).supRe` coincides with the support
function of `T.numericalRangeConvexBody` evaluated at `Complex.reMulDual (exp (I * θ))`. -/
theorem lumerSupport_eq_supportFun_numericalRangeConvexBody [Nontrivial H]
    (T : H →L[ℂ] H) (θ : ℝ) :
    (Complex.exp (Complex.I * θ) • T).supRe =
      T.numericalRangeConvexBody.supportFun (Complex.reMulDual (Complex.exp (Complex.I * θ))) :=
  T.supRe_eq_supportFun_numericalRangeConvexBody (Complex.exp (Complex.I * θ))

private lemma directional_re_le_lumerSupport_of_mem_closure [Nontrivial H]
    {T : H →L[ℂ] H} {z : ℂ} (hz : z ∈ closure T.numericalRange) (θ : ℝ) :
    (Complex.exp (Complex.I * θ) * z).re ≤ (Complex.exp (Complex.I * θ) • T).supRe := by
  rw [lumerSupport_eq_supportFun_numericalRangeConvexBody]
  have hzK : z ∈ T.numericalRangeConvexBody := hz
  simpa [Complex.reMulDual_apply] using
    T.numericalRangeConvexBody.apply_le_supportFun
      (Complex.reMulDual (Complex.exp (Complex.I * θ))) hzK

/-- **Support-function membership criterion for `closure T.numericalRange`**: a complex scalar `z`
lies in `closure T.numericalRange` if and only if `(exp (I * θ) * z).re ≤ (exp (I * θ) • T).supRe`
for every angle `θ ∈ [-π, π]`. -/
theorem mem_closure_numericalRange_iff_forall_lumerSupport [Nontrivial H]
    (T : H →L[ℂ] H) (z : ℂ) :
    z ∈ closure T.numericalRange ↔
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        (Complex.exp (Complex.I * θ) * z).re ≤ (Complex.exp (Complex.I * θ) • T).supRe := by
  refine ⟨fun hz θ _ ↦ directional_re_le_lumerSupport_of_mem_closure hz θ, fun h ↦ ?_⟩
  let K : ConvexBody ℂ :=
    { carrier := {z}
      convex' := convex_singleton z
      isCompact' := isCompact_singleton
      nonempty' := Set.singleton_nonempty z }
  have hsub : (K : Set ℂ) ⊆ (T.numericalRangeConvexBody : Set ℂ) := by
    refine ConvexBody.coe_subset_of_forall_supportFun_reMulDual_exp_le fun θ hθ ↦ ?_
    have hK_sup :
        K.supportFun (Complex.reMulDual (Complex.exp (Complex.I * θ))) =
          (Complex.exp (Complex.I * θ) * z).re := by
      rw [ConvexBody.supportFun_def]
      change sSup (Complex.reMulDual (Complex.exp (Complex.I * θ)) '' {z}) = _
      rw [Set.image_singleton, csSup_singleton, Complex.reMulDual_apply]
    rw [hK_sup, ← lumerSupport_eq_supportFun_numericalRangeConvexBody]
    exact h θ hθ
  exact hsub (Set.mem_singleton z)

/-- Unbounded-angle form of the support-function membership criterion for
`closure T.numericalRange`. -/
theorem mem_closure_numericalRange_iff_forall_real_lumerSupport [Nontrivial H]
    (T : H →L[ℂ] H) (z : ℂ) :
    z ∈ closure T.numericalRange ↔
      ∀ θ : ℝ, (Complex.exp (Complex.I * θ) * z).re ≤ (Complex.exp (Complex.I * θ) • T).supRe :=
  ⟨fun hz θ ↦ directional_re_le_lumerSupport_of_mem_closure hz θ,
    fun h ↦ (mem_closure_numericalRange_iff_forall_lumerSupport T z).mpr fun θ _ ↦ h θ⟩

/-- Rotated-shift covariance of the Lumer directional real-part supremum. -/
theorem lumerSupport_add_smul_one_exp [Nontrivial H] (T : H →L[ℂ] H) (c : ℂ) (θ : ℝ) :
    (Complex.exp (Complex.I * θ) • (T + c • (1 : H →L[ℂ] H))).supRe =
      (Complex.exp (Complex.I * θ) • T).supRe + (Complex.exp (Complex.I * θ) * c).re := by
  rw [smul_add, smul_smul, ContinuousLinearMap.supRe_add_smul_one]

/-- For every angle `θ : ℝ`, `|(exp (I * θ) • T).supRe| ≤ T.numericalRadius`. -/
theorem abs_lumerSupport_le_numericalRadius [Nontrivial H] (T : H →L[ℂ] H) (θ : ℝ) :
    |(Complex.exp (Complex.I * θ) • T).supRe| ≤ T.numericalRadius := by
  set ζ : ℂ := Complex.exp (Complex.I * θ)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have hhi : (ζ • T).supRe ≤ T.numericalRadius := by
    calc (ζ • T).supRe ≤ (ζ • T).numericalRadius :=
          ContinuousLinearMap.supRe_le_numericalRadius _
      _ = ‖ζ‖ * T.numericalRadius := ContinuousLinearMap.numericalRadius_smul ζ T
      _ = T.numericalRadius := by rw [hζ_norm, one_mul]
  have hlo : -T.numericalRadius ≤ (ζ • T).supRe := by
    obtain ⟨z, hz⟩ := T.numericalRange_nonempty
    have hz_rad : ‖z‖ ≤ T.numericalRadius :=
      le_csSup T.bddAbove_norm_image_numericalRange ⟨z, hz, rfl⟩
    have hsmul_mem : ζ * z ∈ (ζ • T).numericalRange := by
      rw [ContinuousLinearMap.numericalRange_smul]
      exact ⟨z, hz, rfl⟩
    have hre_le := ContinuousLinearMap.re_le_supRe_of_mem_numericalRange hsmul_mem
    have habs_le : |(ζ * z).re| ≤ T.numericalRadius := by
      calc |(ζ * z).re| ≤ ‖ζ * z‖ := Complex.abs_re_le_norm _
        _ = ‖ζ‖ * ‖z‖ := norm_mul ζ z
        _ = ‖z‖ := by rw [hζ_norm, one_mul]
        _ ≤ T.numericalRadius := hz_rad
    linarith [neg_abs_le (ζ * z).re]
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Lumer's exponential supremum formula for the numerical radius:
`T.numericalRadius = ⨆ φ : ℝ, (exp (I * φ) • T).supRe`. -/
theorem numericalRadius_eq_iSup_lumerSupport [Nontrivial H] (T : H →L[ℂ] H) :
    T.numericalRadius = ⨆ φ : ℝ, (Complex.exp (Complex.I * φ) • T).supRe := by
  rw [T.numericalRadius_eq_sSup_supRe, ← sSup_range]
  congr 1
  ext r
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_range]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    refine ⟨ζ.arg, ?_⟩
    have hζ_eq : Complex.exp (Complex.I * (ζ.arg : ℂ)) = ζ := by
      have h0 := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ, Complex.ofReal_one, one_mul, mul_comm (ζ.arg : ℂ) Complex.I] at h0
      exact h0
    rw [hζ_eq]
  · rintro ⟨φ, rfl⟩
    exact ⟨Complex.exp (Complex.I * φ), Complex.norm_exp_I_mul_ofReal φ, rfl⟩

/-- Combined Lumer support bound and supremum characterization of `T.numericalRadius`. -/
theorem lumerSupport_bounds_numericalRadius [Nontrivial H] (T : H →L[ℂ] H) (θ : ℝ) :
    |(Complex.exp (Complex.I * θ) • T).supRe| ≤ T.numericalRadius ∧
      T.numericalRadius = ⨆ φ : ℝ, (Complex.exp (Complex.I * φ) • T).supRe :=
  ⟨abs_lumerSupport_le_numericalRadius T θ, numericalRadius_eq_iSup_lumerSupport T⟩

/-- Two-sided equivalence between numerical radius and operator norm on complex inner product
spaces: `T.numericalRadius ≤ ‖T‖` and `‖T‖ ≤ 2 * T.numericalRadius`. -/
theorem numericalRadius_equiv_opNorm (T : H →L[ℂ] H) :
    T.numericalRadius ≤ ‖T‖ ∧ ‖T‖ ≤ 2 * T.numericalRadius :=
  ⟨T.numericalRadius_le_opNorm, T.opNorm_le_two_mul_numericalRadius⟩

/-- Existential sharpness of both inequalities in `numericalRadius_equiv_opNorm` on
`EuclideanSpace ℂ (Fin 2)`: `1` attains `r(T) = ‖T‖` and `ContinuousLinearMap.jordanShiftFinTwo`
attains `‖T‖ = 2 * r(T)`. -/
theorem numericalRadius_equiv_opNorm_sharp :
    (∃ T₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T₁ ≠ 0 ∧ T₁.numericalRadius = ‖T₁‖) ∧
    (∃ T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T₂ ≠ 0 ∧ ‖T₂‖ = 2 * T₂.numericalRadius) := by
  refine ⟨⟨(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)), one_ne_zero, ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.numericalRadius_one, norm_one]
  · exact ContinuousLinearMap.exists_opNorm_eq_two_mul_numericalRadius

end ToeplitzHausdorffLumer

/-! ### Compact-Operator Point Spectrum and Numerical Range Compactness -/

section CompactNumericalRangeBridge

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E]

/-- If `T` is a compact operator on a complete Hilbert space and `0` lies in the restricted point
spectrum of `T` on some subspace `U`, then `T.numericalRange` is compact. -/
theorem isCompact_numericalRange_of_zero_mem_restrictedPointSpectrum {T : E →L[𝕜] E}
    {U : Submodule 𝕜 E} (hT : IsCompactOperator T)
    (h0 : (0 : ℝ) ∈ Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U) :
    IsCompact T.numericalRange := by
  have hmem : (0 : 𝕜) ∈ T.numericalRange := by
    simpa using mem_numericalRange_of_mem_restrictedPointSpectrum (𝕜 := 𝕜) h0
  exact ContinuousLinearMap.isCompact_numericalRange_of_zero_mem hT hmem

/-- If `T` is a compact operator on a complete Hilbert space and `0` is an eigenvalue of `T`,
then `T.numericalRange` is compact. -/
theorem isCompact_numericalRange_of_hasEigenvalue_zero {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) (h0 : Module.End.HasEigenvalue (T : E →ₗ[𝕜] E) 0) :
    IsCompact T.numericalRange :=
  ContinuousLinearMap.isCompact_numericalRange_of_zero_mem hT
    (mem_numericalRange_of_hasEigenvalue h0)

/-- Contrapositive compactness bridge: if `T` is a compact operator on a complete Hilbert space
whose numerical range is not compact, then `0` cannot lie in
`Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U` for any subspace `U`. -/
theorem zero_notMem_restrictedPointSpectrum_of_not_isCompact_numericalRange {T : E →L[𝕜] E}
    (U : Submodule 𝕜 E) (hT : IsCompactOperator T) (hnc : ¬ IsCompact T.numericalRange) :
    (0 : ℝ) ∉ Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U :=
  fun h0 ↦ hnc (isCompact_numericalRange_of_zero_mem_restrictedPointSpectrum hT h0)

/-- If `T` is a compact operator on a complete Hilbert space whose numerical range is not closed,
then `0` cannot lie in `Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U` for any
subspace `U`. -/
theorem zero_notMem_restrictedPointSpectrum_of_not_isClosed_numericalRange {T : E →L[𝕜] E}
    (U : Submodule 𝕜 E) (hT : IsCompactOperator T) (hnc : ¬ IsClosed T.numericalRange) :
    (0 : ℝ) ∉ Module.End.restrictedPointSpectrum (T : E →ₗ[𝕜] E) U := by
  intro h0
  have hcomp := isCompact_numericalRange_of_zero_mem_restrictedPointSpectrum hT h0
  exact hnc hcomp.isClosed

/-- On an infinite-dimensional complete Hilbert space, the closure of the numerical range of any
compact operator is compact. -/
theorem isCompact_closure_numericalRange_of_isCompactOperator_infDim
    (hE : ¬ FiniteDimensional 𝕜 E) {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    IsCompact (closure T.numericalRange) :=
  ContinuousLinearMap.isCompact_closure_numericalRange_of_isCompactOperator hE hT

/-- On an infinite-dimensional complete Hilbert space, `0` lies in the closure of the numerical
range of every compact operator. -/
theorem zero_mem_closure_numericalRange_of_isCompactOperator_infDim
    (hE : ¬ FiniteDimensional 𝕜 E) {T : E →L[𝕜] E} (hT : IsCompactOperator T) :
    (0 : 𝕜) ∈ closure T.numericalRange :=
  ContinuousLinearMap.zero_mem_closure_numericalRange_of_isCompactOperator hE hT

end CompactNumericalRangeBridge

/-! ### Concrete Sign-Flip Operator and Non-Vacuity / Sharpness Examples -/

section SignFlipAndExamples

/-- Diagonal sign-flip operator `diag(1, -1)` on `EuclideanSpace ℂ (Fin 2)`, constructed as the
difference of rank-one projections onto the canonical orthonormal basis vectors `e₀` and `e₁`. -/
@[expose] noncomputable def signFlipFinTwo :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) -
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `signFlipFinTwo`. -/
theorem signFlipFinTwo_def :
    signFlipFinTwo =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) -
        InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) :=
  rfl

private lemma inner_single_finTwo (i : Fin 2) (x : EuclideanSpace ℂ (Fin 2)) :
    ⟪EuclideanSpace.single i (1 : ℂ), x⟫_ℂ = x.ofLp i := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma single_finTwo_ne_zero (i : Fin 2) :
    EuclideanSpace.single i (1 : ℂ) ≠ 0 := by
  intro h
  have hn := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 i
  dsimp only at hn
  change ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 at hn
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- Action of `signFlipFinTwo` on a vector `x : EuclideanSpace ℂ (Fin 2)`. -/
theorem signFlipFinTwo_apply (x : EuclideanSpace ℂ (Fin 2)) :
    signFlipFinTwo x =
      x.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
        x.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rw [signFlipFinTwo_def, sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_single_finTwo 0 x, inner_single_finTwo 1 x]

/-- First coordinate of `signFlipFinTwo x`. -/
@[simp] theorem signFlipFinTwo_ofLp_zero (x : EuclideanSpace ℂ (Fin 2)) :
    (signFlipFinTwo x).ofLp 0 = x.ofLp 0 := by
  rw [signFlipFinTwo_apply]
  simp

/-- Second coordinate of `signFlipFinTwo x`. -/
@[simp] theorem signFlipFinTwo_ofLp_one (x : EuclideanSpace ℂ (Fin 2)) :
    (signFlipFinTwo x).ofLp 1 = -x.ofLp 1 := by
  rw [signFlipFinTwo_apply]
  simp

/-- `signFlipFinTwo` is self-adjoint. -/
theorem isSelfAdjoint_signFlipFinTwo : IsSelfAdjoint signFlipFinTwo := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, signFlipFinTwo_def, map_sub,
    InnerProductSpace.adjoint_rankOne, InnerProductSpace.adjoint_rankOne]

/-- `signFlipFinTwo` is a normal operator. -/
theorem isStarNormal_signFlipFinTwo : IsStarNormal signFlipFinTwo :=
  isSelfAdjoint_signFlipFinTwo.isStarNormal

/-- The operator norm of `signFlipFinTwo` equals `1`. -/
@[simp] theorem norm_signFlipFinTwo : ‖signFlipFinTwo‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  · let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    have he₀_map : signFlipFinTwo e₀ = e₀ := by
      ext i; fin_cases i <;> simp [e₀]
    have hle := signFlipFinTwo.le_opNorm e₀
    rw [he₀_map, he₀_norm, mul_one] at hle
    exact hle

/-- The numerical radius of `signFlipFinTwo` equals `1`. -/
@[simp] theorem numericalRadius_signFlipFinTwo : signFlipFinTwo.numericalRadius = 1 := by
  rw [isSelfAdjoint_signFlipFinTwo.numericalRadius_eq_opNorm, norm_signFlipFinTwo]

-- Concrete normal finite-dimensional sanity example for `signFlipFinTwo`:
-- normal with eigenvalues `1` and `-1`, orthogonal point-spectral subspaces for `{1}` and `{-1}`,
-- `{1, -1} ⊆ numericalRange`, and `r(T) = ‖T‖ = 1`.
example :
    IsStarNormal signFlipFinTwo ∧
      (1 : ℝ) ∈ Module.End.restrictedPointSpectrum (signFlipFinTwo :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ⊤ ∧
      (-1 : ℝ) ∈ Module.End.restrictedPointSpectrum (signFlipFinTwo :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ⊤ ∧
      Module.End.pointSpectralSubspace (signFlipFinTwo :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) {(1 : ℝ)} ⟂
        Module.End.pointSpectralSubspace (signFlipFinTwo :
          EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) {(-1 : ℝ)} ∧
      ({(1 : ℂ), -1} : Set ℂ) ⊆ signFlipFinTwo.numericalRange ∧
      signFlipFinTwo.numericalRadius = 1 ∧
      ‖signFlipFinTwo‖ = 1 := by
  have : IsStarNormal signFlipFinTwo := isStarNormal_signFlipFinTwo
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_ne : e₀ ≠ 0 := single_finTwo_ne_zero 0
  have he₁_ne : e₁ ≠ 0 := single_finTwo_ne_zero 1
  have heig0 : (1 : ℝ) ∈ Module.End.restrictedPointSpectrum (signFlipFinTwo :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ⊤ := by
    refine Module.End.mem_restrictedPointSpectrum Submodule.mem_top he₀_ne ?_
    ext i; fin_cases i <;> simp [e₀]
  have heig1 : (-1 : ℝ) ∈ Module.End.restrictedPointSpectrum (signFlipFinTwo :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ⊤ := by
    refine Module.End.mem_restrictedPointSpectrum Submodule.mem_top he₁_ne ?_
    ext i; fin_cases i <;> simp [e₁]
  have hdisj : Disjoint ({(1 : ℝ)} : Set ℝ) {(-1 : ℝ)} := by
    rw [Set.disjoint_singleton]
    norm_num
  have hortho := pointSpectralSubspaces_orth_of_normal signFlipFinTwo hdisj
  have hsub : ({(1 : ℂ), -1} : Set ℂ) ⊆ signFlipFinTwo.numericalRange := by
    intro z hz
    rcases hz with rfl | rfl
    · simpa using mem_numericalRange_of_mem_restrictedPointSpectrum (𝕜 := ℂ) heig0
    · simpa using mem_numericalRange_of_mem_restrictedPointSpectrum (𝕜 := ℂ) heig1
  exact ⟨isStarNormal_signFlipFinTwo, heig0, heig1, hortho, hsub,
    numericalRadius_signFlipFinTwo, norm_signFlipFinTwo⟩

-- Concrete Lumer-support and numerical-radius sharpness example for
-- `ContinuousLinearMap.jordanShiftFinTwo`.
example :
    (0 : ℝ) ∈ Module.End.restrictedPointSpectrum (ContinuousLinearMap.jordanShiftFinTwo :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ⊤ ∧
      ‖ContinuousLinearMap.jordanShiftFinTwo‖ = 1 ∧
      ‖ContinuousLinearMap.jordanShiftFinTwo‖ =
        2 * ContinuousLinearMap.jordanShiftFinTwo.numericalRadius ∧
      (Complex.exp (Complex.I * (0 : ℝ)) • ContinuousLinearMap.jordanShiftFinTwo).supRe =
        1 / 2 ∧
      (Complex.exp (Complex.I * (0 : ℝ)) • ContinuousLinearMap.jordanShiftFinTwo).supRe =
        ContinuousLinearMap.jordanShiftFinTwo.numericalRadius := by
  let J := ContinuousLinearMap.jordanShiftFinTwo
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀_ne : e₀ ≠ 0 := single_finTwo_ne_zero 0
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 0]
    simp
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1]
    simp
  have hzero : (0 : ℝ) ∈ Module.End.restrictedPointSpectrum (J :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ⊤ := by
    refine Module.End.mem_restrictedPointSpectrum Submodule.mem_top he₀_ne ?_
    change J e₀ = ((0 : ℝ) : ℂ) • e₀
    dsimp only [J]
    rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
    change ⟪e₁, e₀⟫_ℂ • e₀ = ((0 : ℝ) : ℂ) • e₀
    rw [h10]
    simp
  have hsup_eq : J.supRe = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · calc J.supRe ≤ J.numericalRadius := J.supRe_le_numericalRadius
        _ = 1 / 2 := ContinuousLinearMap.numericalRadius_jordanShiftFinTwo
    · let u : EuclideanSpace ℂ (Fin 2) := ((Real.sqrt 2)⁻¹ : ℂ) • (e₀ + e₁)
      have hnorm_sum : ‖e₀ + e₁‖ = Real.sqrt 2 := by
        have hsq : ‖e₀ + e₁‖ ^ 2 = 2 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (e₀ + e₁), inner_add_left, inner_add_right,
            inner_add_right, h00, h01, h10, h11]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg (e₀ + e₁)), hsq]
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg 2), hnorm_sum,
          inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
      have hu_inner : ⟪u, J u⟫_ℂ = 1 / 2 := by
        have hJu : J u = ((Real.sqrt 2)⁻¹ : ℂ) • e₀ := by
          dsimp only [J]
          rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
          change ⟪e₁, u⟫_ℂ • e₀ = _
          rw [inner_smul_right, inner_add_right, h10, h11, zero_add, mul_one]
        rw [hJu]
        dsimp only [u]
        rw [inner_smul_left, inner_smul_right, inner_add_left, h00, h10, add_zero, mul_one,
          map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hre := J.re_inner_le_supRe hu_norm
      rw [hu_inner] at hre
      simpa using hre
  have hexp : Complex.exp (Complex.I * (0 : ℝ)) = 1 := by simp
  rw [hexp, one_smul]
  refine ⟨hzero, ContinuousLinearMap.norm_jordanShiftFinTwo, ?_, hsup_eq, ?_⟩
  · rw [ContinuousLinearMap.norm_jordanShiftFinTwo,
      ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]
    norm_num
  · rw [hsup_eq, ContinuousLinearMap.numericalRadius_jordanShiftFinTwo]

-- Concrete infinite-dimensional compact-operator dichotomy example on `lp (fun _ : ℕ ↦ ℂ) 2`.
example :
    IsCompactOperator (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)) ∧
      (0 : ℝ) ∉ Module.End.restrictedPointSpectrum (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ) :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ⊤ ∧
      ¬ IsCompact (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)).numericalRange ∧
      IsCompactOperator (InnerProductSpace.rankOne ℂ
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))) ∧
      (0 : ℝ) ∈ Module.End.restrictedPointSpectrum (InnerProductSpace.rankOne ℂ
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ)) :
          lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ⊤ ∧
      IsCompact (InnerProductSpace.rankOne ℂ
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))).numericalRange := by
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 1
  let R := InnerProductSpace.rankOne ℂ e₀ e₁
  have hK_comp : IsCompactOperator (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)) :=
    ContinuousLinearMap.isCompactOperator_invSuccDiagLp
  have hK_nc : ¬ IsCompact (ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)).numericalRange :=
    ContinuousLinearMap.not_isCompact_numericalRange_invSuccDiagLp
  have hK_not0 :=
    zero_notMem_restrictedPointSpectrum_of_not_isCompact_numericalRange ⊤ hK_comp hK_nc
  have hR_comp : IsCompactOperator R := ContinuousLinearMap.isCompactOperator_rankOne e₀ e₁
  have hR_zero : (0 : ℝ) ∈ Module.End.restrictedPointSpectrum (R :
      lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ⊤ := by
    have he₀_ne : e₀ ≠ 0 := by
      intro h
      have hn : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single]
      rw [h, norm_zero] at hn
      exact zero_ne_one hn
    have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by
      have hsum : HasSum (fun n : ℕ ↦ ⟪e₁ n, e₀ n⟫_ℂ) ⟪e₁, e₀⟫_ℂ := lp.hasSum_inner e₁ e₀
      have hzero_term : ∀ n : ℕ, ⟪e₁ n, e₀ n⟫_ℂ = 0 := fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [e₁]
        · simp [e₀, hn0]
      rw [← hsum.tsum_eq]
      simp only [hzero_term, tsum_zero]
    refine Module.End.mem_restrictedPointSpectrum Submodule.mem_top he₀_ne ?_
    change R e₀ = ((0 : ℝ) : ℂ) • e₀
    rw [InnerProductSpace.rankOne_apply, h10]
    simp
  have hR_comp_nr : IsCompact R.numericalRange :=
    isCompact_numericalRange_of_zero_mem_restrictedPointSpectrum hR_comp hR_zero
  exact ⟨hK_comp, hK_not0, hK_nc, hR_comp, hR_zero, hR_comp_nr⟩

-- Concrete Lumer-support ordered-gap example comparing `ContinuousLinearMap.jordanShiftFinTwo`
-- with `(2 : ℂ) • 1` on `EuclideanSpace ℂ (Fin 2)` (gap margin `3 / 2`).
example :
    Module.End.PointOrderedGap (ContinuousLinearMap.jordanShiftFinTwo :
      EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ⊤
      (((2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      ⊤ (3 / 2 : ℝ) := by
  let J := ContinuousLinearMap.jordanShiftFinTwo
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • 1
  have hJ : J.supRe ≤ 1 / 2 :=
    J.supRe_le_numericalRadius.trans_eq ContinuousLinearMap.numericalRadius_jordanShiftFinTwo
  have hT_neg : (-T).supRe = -2 := by
    have h0 : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).supRe = 0 := by
      simp [ContinuousLinearMap.supRe_def, ContinuousLinearMap.numericalRange_zero]
    have heq : -T = 0 + (-2 : ℂ) • (1 :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      ext x
      simp [T]
    rw [heq, ContinuousLinearMap.supRe_add_smul_one, h0]
    norm_num
  refine pointOrderedGap_of_lumerSupport (S := J) ⊤ (T := T) ⊤ ?_
  rw [hT_neg]
  linarith

end SignFlipAndExamples

end PaperLib.Analysis.OperatorTheory
