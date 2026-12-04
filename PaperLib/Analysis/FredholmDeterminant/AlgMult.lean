module

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Analysis.Spectral.RieszProjection.SimplePole

import PaperLib.Analysis.FredholmDeterminant.Carleman
import PaperLib.Analysis.FredholmDeterminant.PlemeljSmithies
import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.Spectral.CollectivelyCompact
import PaperLib.Analysis.Spectral.CompactInvariance
import PaperLib.Analysis.Spectral.RieszPerturbation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Analysis.Normed.Operator.IdempotentRange

/-!
# Algebraic Multiplicity, Zero-Order Identification, and Weyl Eigenvalue Inequalities

This module develops the point Riesz spectral projection and algebraic multiplicity theory of
compact, Hilbert–Schmidt, and trace-class operators on complete complex Hilbert spaces:

1. **Riesz spectral projections and algebraic multiplicity** (`spectralProjectionAt`, `algMult`):
   generalized eigenspace characterization, positivity equivalence, geometric-vs-algebraic
   multiplicity bounds, unitary and commutation invariance, power multiplicity formula, and local
   rank stability under norm perturbations.
2. **Orthogonal block-triangular determinant factorization and zero-order identification**:
   multiplicativity of `fredholmDet` along closed `A`-invariant subspaces and equality of
   analytic zero order at `-μ⁻¹` with `A.algMult μ`.
3. **Schur unitary triangularization and Weyl's eigenvalue inequalities**:
   orthonormal upper triangularization in finite dimensions, Hilbert–Schmidt `ℓ²` inequality, and
   trace-class `ℓ¹` Weyl inequality `∑ μ ∈ F, (A.algMult μ : ℝ) * ‖μ‖ ≤ A.nuclearENorm.toReal`.

## Main declarations

- `ContinuousLinearMap.spectralProjectionAt`, `ContinuousLinearMap.spectralProjectionAt_def`,
  `ContinuousLinearMap.finiteDimensional_range_spectralProjectionAt`,
  `ContinuousLinearMap.algMult`, `ContinuousLinearMap.algMult_def`,
  `ContinuousLinearMap.algMult_zero`, `ContinuousLinearMap.algMult_eq_zero_of_notMem_spectrum`,
  `ContinuousLinearMap.algMult_pos_iff`, `ContinuousLinearMap.finrank_ker_sub_smul_le_algMult`,
  `ContinuousLinearMap.finrank_ker_sub_smul_eq_one_of_algMult_eq_one`,
  `ContinuousLinearMap.algMult_conj_linearIsometryEquiv`, `ContinuousLinearMap.algMult_comp_comm`,
  `ContinuousLinearMap.algMult_pow`, `ContinuousLinearMap.exists_isSpectralCycle_finrank_range_eq`,
  `ContinuousLinearMap.algMult_eq_const_of_isConnected`.
- `ContinuousLinearMap.fredholmDet_eq_mul_of_invariant`,
  `ContinuousLinearMap.analyticOrderNatAt_fredholmDet_smul`.
- `LinearMap.exists_orthonormal_upperTriangular`,
  `ContinuousLinearMap.sum_algMult_mul_norm_sq_le_hilbertSchmidtNorm_sq`,
  `ContinuousLinearMap.summable_algMult_mul_norm_sq`,
  `ContinuousLinearMap.sum_algMult_mul_norm_le_nuclearENorm`,
  `ContinuousLinearMap.summable_algMult_mul_norm`.
-/

public section

open Filter Finset Topology InnerProductSpace Metric Set Complex TauCeti.Contour
open scoped ENNReal NNReal InnerProductSpace Matrix BigOperators

/-! ## Section 1: Riesz spectral projections and algebraic multiplicity -/

namespace ContinuousLinearMap

section SpectralProjectionDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **point Riesz spectral projection** of `A : H →L[ℂ] H` at `μ : ℂ`. -/
noncomputable def spectralProjectionAt (A : H →L[ℂ] H) (μ : ℂ) : H →L[ℂ] H :=
  if μ = 0 then 0 else (A.toLinearMap.toPMap ⊤).pointRieszProjection μ

/-- Definitional unfolding of `ContinuousLinearMap.spectralProjectionAt`. -/
theorem spectralProjectionAt_def (A : H →L[ℂ] H) (μ : ℂ) :
    A.spectralProjectionAt μ =
      if μ = 0 then 0 else (A.toLinearMap.toPMap ⊤).pointRieszProjection μ := by
  rw [spectralProjectionAt]

@[simp]
theorem spectralProjectionAt_zero (A : H →L[ℂ] H) : A.spectralProjectionAt 0 = 0 := by
  simp [spectralProjectionAt_def]

/-- `spectralProjectionAt` vanishes outside `spectrum ℂ A`. -/
theorem spectralProjectionAt_eq_zero_of_notMem_spectrum {A : H →L[ℂ] H} {μ : ℂ}
    (hμ : μ ∉ spectrum ℂ A) : A.spectralProjectionAt μ = 0 := by
  classical
  rw [spectralProjectionAt_def]; split_ifs with h0
  · rfl
  · rw [LinearPMap.pointRieszProjection_def]
    exact dite_eq_right fun hiso ↦ hμ (by simpa only [spectrum_toPMap_top] using hiso.mem_spectrum)

/-- **Algebraic multiplicity** of `μ : ℂ` for `A : H →L[ℂ] H`. -/
noncomputable def algMult (A : H →L[ℂ] H) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range (A.spectralProjectionAt μ).toLinearMap)

/-- Definitional unfolding of `ContinuousLinearMap.algMult`. -/
theorem algMult_def (A : H →L[ℂ] H) (μ : ℂ) :
    A.algMult μ = Module.finrank ℂ (LinearMap.range (A.spectralProjectionAt μ).toLinearMap) := by
  rw [algMult]

@[simp]
theorem algMult_zero (A : H →L[ℂ] H) : A.algMult 0 = 0 := by
  rw [algMult_def, spectralProjectionAt_zero, toLinearMap_zero, LinearMap.range_zero, finrank_bot]

/-- `A.algMult μ = 0` whenever `μ ∉ spectrum ℂ A`. -/
theorem algMult_eq_zero_of_notMem_spectrum {A : H →L[ℂ] H} {μ : ℂ} (hμ : μ ∉ spectrum ℂ A) :
    A.algMult μ = 0 := by
  rw [algMult_def, spectralProjectionAt_eq_zero_of_notMem_spectrum hμ, toLinearMap_zero,
    LinearMap.range_zero, finrank_bot]

end SpectralProjectionDefs

section SpectralProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSpectralCycle_circleCycle_of_closedBall {A : H →L[ℂ] H} {μ : ℂ} {r : ℝ}
    (hr : 0 < r) (hclosed : Metric.closedBall μ r ∩ spectrum ℂ A = {μ}) :
    (A.toLinearMap.toPMap ⊤).IsSpectralCycle {μ} (circleCycle μ r) := by
  have hmem : ∀ z, z ∈ Metric.closedBall μ r → z ∈ spectrum ℂ A → z = μ :=
    fun z h1 h2 ↦ mem_singleton_iff.mp (hclosed ▸ ⟨h1, h2⟩)
  exact
    { isIn_resolventSet := by
        rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr]; intro z hz
        rw [mem_resolventSet_toPMap_top_iff, spectrum.mem_resolventSet_iff, ← spectrum.notMem_iff]
        intro hzs; have := hmem z (Metric.sphere_subset_closedBall hz) hzs
        rw [this, Metric.mem_sphere, dist_self] at hz; linarith
      subset_spectrum := by
        rw [spectrum_toPMap_top]; exact singleton_subset_iff.mpr (hclosed.symm ▸ mem_singleton μ).2
      isCompact := isCompact_singleton
      isClosed_sdiff := by
        rw [spectrum_toPMap_top, show spectrum ℂ A \ {μ} = spectrum ℂ A ∩ (Metric.ball μ r)ᶜ by
          ext z; simp only [Set.mem_sdiff, mem_singleton_iff, mem_inter_iff, mem_compl_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hb ↦ h2 (hmem z (Metric.ball_subset_closedBall hb) h1)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, fun heq ↦ h2 (heq ▸ Metric.mem_ball_self hr)⟩⟩]
        exact (spectrum.isClosed A).inter Metric.isOpen_ball.isClosed_compl
      windingNumber_eq_one := fun s hs ↦ by
        rw [mem_singleton_iff.mp hs]
        exact Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr)
      windingNumber_eq_zero := fun s hs ↦ by
        rw [spectrum_toPMap_top] at hs
        exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr.le
          (not_le.mp (Metric.mem_closedBall.not.mp fun hcb ↦ hs.2 (hmem s hcb hs.1))) }

/-- Every nonzero spectral point of a compact operator is an isolated spectral point. -/
theorem isIsolatedSpectralPoint_of_isCompactOperator {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ A) :
    (A.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ := by
  have hnot : ¬ AccPt μ (𝓟 (spectrum ℂ A)) := fun hacc ↦ hμ0 (hA.eq_zero_of_accPt_spectrum hacc)
  rw [accPt_iff_frequently_nhdsNE, not_frequently] at hnot
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnot)
  refine LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, ?_⟩
  rw [spectrum_toPMap_top]; ext z; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
  exact ⟨fun ⟨hzb, hzs⟩ ↦ by_contra fun hne ↦ hball (mem_ball.mpr hzb) hne hzs,
    fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, hμ⟩⟩

/-- For compact `A` and nonzero `μ ∈ spectrum ℂ A`, some `closedBall μ r` isolates `μ` from `0`. -/
theorem exists_closedBall_isolating_of_isCompactOperator {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ∈ spectrum ℂ A) :
    ∃ r > 0, Metric.closedBall μ r ∩ spectrum ℂ A = {μ} ∧ (0 : ℂ) ∉ Metric.closedBall μ r := by
  obtain ⟨r₀, hr₀, hball⟩ := LinearPMap.isIsolatedSpectralPoint_iff.mp
    (isIsolatedSpectralPoint_of_isCompactOperator hA hμ0 hμ)
  rw [spectrum_toPMap_top] at hball; let r := min (r₀ / 2) (‖μ‖ / 2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos (norm_pos_iff.mpr hμ0))
  refine ⟨r, hr, ?_, by simp only [mem_closedBall, dist_zero_left, not_le]; exact
    (min_le_right _ _).trans_lt (half_lt_self (norm_pos_iff.mpr hμ0))⟩
  ext z; simp only [mem_inter_iff, mem_closedBall, mem_singleton_iff]
  exact ⟨fun ⟨hzb, hzs⟩ ↦ mem_singleton_iff.mp (hball ▸
      ⟨hzb.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀)), hzs⟩),
    fun h ↦ by subst h; exact ⟨Metric.mem_closedBall_self hr.le, hμ⟩⟩

/-- Radius independence: `A.spectralProjectionAt μ` equals the Riesz projection on a circle. -/
theorem spectralProjectionAt_eq_circleCycle {A : H →L[ℂ] H} {μ : ℂ} {r : ℝ}
    (hμ0 : μ ≠ 0) (hr : 0 < r) (hclosed : Metric.closedBall μ r ∩ spectrum ℂ A = {μ}) :
    A.spectralProjectionAt μ = (A.toLinearMap.toPMap ⊤).rieszProjection (circleCycle μ r) := by
  have hμs : μ ∈ spectrum ℂ A := (hclosed.symm ▸ mem_singleton μ).2
  have hiso : (A.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint μ :=
    LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨r, hr, by
      rw [spectrum_toPMap_top]; ext z; simp only [mem_inter_iff, mem_singleton_iff]
      exact ⟨fun ⟨hb, hzs⟩ ↦ mem_singleton_iff.mp
        (hclosed ▸ ⟨Metric.ball_subset_closedBall hb, hzs⟩),
        fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hr, hμs⟩⟩⟩
  rw [spectralProjectionAt_def, ite_eq_right hμ0]
  exact LinearPMap.pointRieszProjection_eq_rieszProjection hiso
    (isSpectralCycle_circleCycle_of_closedBall hr hclosed)

/-- For compact `A` and `μ ≠ 0`, `range (A.spectralProjectionAt μ) = maxGenEigenspace A μ`. -/
theorem range_spectralProjectionAt_eq_maxGenEigenspace {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) :
    LinearMap.range (A.spectralProjectionAt μ).toLinearMap =
      Module.End.maxGenEigenspace A.toLinearMap μ := by
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hA hμ0
  rw [hα.maxGenEigenspace_eq_iteratedKernel]
  by_cases hμs : μ ∈ spectrum ℂ A
  · have hiso := isIsolatedSpectralPoint_of_isCompactOperator hA hμ0 hμs
    obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
    rw [spectralProjectionAt_def, ite_eq_right hμ0,
      LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC,
      range_rieszProjection_eq_generalizedEigenspace hA hμ0 hα (by ext z; simp [hμs]) hC,
      generalizedEigenspace_def]
  · rw [spectralProjectionAt_eq_zero_of_notMem_spectrum hμs, toLinearMap_zero, LinearMap.range_zero]
    symm; have hunit : IsUnit (algebraMap ℂ (H →L[ℂ] H) μ - A) :=
      by_contra fun hnot ↦ hμs (spectrum.mem_iff.mpr hnot)
    ext x; simp only [mem_iteratedKernel_iff, Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
    have heq := DFunLike.congr_fun (hunit.pow α).val_inv_mul x
    change ((↑((hunit.pow α).unit⁻¹) : H →L[ℂ] H) * shiftedCLM A μ ^ α) x = x at heq
    rw [mul_apply_eq_comp, hx, map_zero] at heq; exact heq.symm

/-- For compact `A` and `μ ≠ 0`, `range (A.spectralProjectionAt μ)` is finite-dimensional. -/
theorem finiteDimensional_range_spectralProjectionAt {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) :
    FiniteDimensional ℂ (LinearMap.range (A.spectralProjectionAt μ).toLinearMap) := by
  obtain ⟨α, hα⟩ := exists_hasAscent_of_isCompactOperator hA hμ0
  rw [range_spectralProjectionAt_eq_maxGenEigenspace hA hμ0, hα.maxGenEigenspace_eq_iteratedKernel]
  exact finiteDimensional_iteratedKernel_of_isCompactOperator hA hμ0 α

/-- For compact `A` and `μ ≠ 0`, `A.algMult μ = finrank ℂ (maxGenEigenspace A μ)`. -/
theorem algMult_eq_finrank_maxGenEigenspace {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) :
    A.algMult μ = Module.finrank ℂ (Module.End.maxGenEigenspace A.toLinearMap μ) := by
  rw [algMult_def, range_spectralProjectionAt_eq_maxGenEigenspace hA hμ0]

/-- For compact `A` and `μ ≠ 0`, `0 < A.algMult μ ↔ μ ∈ spectrum ℂ A`. -/
theorem algMult_pos_iff {A : H →L[ℂ] H} (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) :
    0 < A.algMult μ ↔ μ ∈ spectrum ℂ A := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ hpos.ne' (algMult_eq_zero_of_notMem_spectrum hnot),
    fun hμs ↦ ?_⟩
  have := finiteDimensional_range_spectralProjectionAt hA hμ0
  rw [algMult_def, Module.finrank_pos_iff]
  have hne : A.spectralProjectionAt μ ≠ 0 := by
    rw [spectralProjectionAt_def, ite_eq_right hμ0]
    exact LinearPMap.pointRieszProjection_ne_zero
      (isIsolatedSpectralPoint_of_isCompactOperator hA hμ0 hμs)
  obtain ⟨x, hx⟩ : ∃ x : H, A.spectralProjectionAt μ x ≠ 0 := by
    by_contra h; push Not at h; exact hne (ContinuousLinearMap.ext h)
  exact ⟨⟨⟨A.spectralProjectionAt μ x, ⟨x, rfl⟩⟩, 0, fun heq ↦ hx (congrArg Subtype.val heq)⟩⟩

/-- **Geometric multiplicity is at most algebraic multiplicity.** -/
theorem finrank_ker_sub_smul_le_algMult {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (A - μ • 1).toLinearMap) ≤ A.algMult μ := by
  have := finiteDimensional_range_spectralProjectionAt hA hμ0
  rw [algMult_def, range_spectralProjectionAt_eq_maxGenEigenspace hA hμ0]
  have : FiniteDimensional ℂ (Module.End.maxGenEigenspace A.toLinearMap μ) := by
    rwa [← range_spectralProjectionAt_eq_maxGenEigenspace hA hμ0]
  exact Submodule.finrank_mono fun x hx ↦
    (Module.End.mem_maxGenEigenspace _ _ _).mpr
      ⟨1, by rw [pow_one]; simpa [LinearMap.mem_ker] using hx⟩

/-- Algebraic multiplicity `1` implies geometric multiplicity `1`. -/
theorem finrank_ker_sub_smul_eq_one_of_algMult_eq_one {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) {μ : ℂ} (hμ0 : μ ≠ 0) (h1 : A.algMult μ = 1) :
    Module.finrank ℂ (LinearMap.ker (A - μ • 1).toLinearMap) = 1 := by
  have heig := (hA.hasEigenvalue_iff_mem_spectrum hμ0).mpr ((algMult_pos_iff hA hμ0).mp (by omega))
  have hfd_ker : FiniteDimensional ℂ (LinearMap.ker (A - μ • 1).toLinearMap) := by
    rw [show LinearMap.ker (A - μ • 1).toLinearMap = Module.End.eigenspace A.toLinearMap μ by
      ext x; simp [sub_eq_zero]]
    exact hA.finiteDimensional_eigenspace hμ0
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (A - μ • 1).toLinearMap) := by
    rw [Module.finrank_pos_iff]; obtain ⟨v, hv_mem, hv_ne⟩ := heig.exists_hasEigenvector
    exact ⟨⟨⟨v, by simpa [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, sub_eq_zero] using
      hv_mem⟩, 0, fun heq ↦ hv_ne (congrArg Subtype.val heq)⟩⟩
  have hle := finrank_ker_sub_smul_le_algMult hA hμ0; omega

/-- **Unitary invariance of algebraic multiplicity.** -/
theorem algMult_conj_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') {A : H →L[ℂ] H}
    (hA : IsCompactOperator A) (μ : ℂ) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).algMult μ = A.algMult μ := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  set B : H' →L[ℂ] H' := U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap
  have hB : IsCompactOperator B :=
    (hA.clm_comp U.toLinearIsometry.toContinuousLinearMap).comp_clm
      U.symm.toLinearIsometry.toContinuousLinearMap
  rw [algMult_eq_finrank_maxGenEigenspace hB hμ0, algMult_eq_finrank_maxGenEigenspace hA hμ0]
  have hpow (k : ℕ) (x : H) :
      ((B.toLinearMap - μ • 1) ^ k) (U x) = U (((A.toLinearMap - μ • 1) ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; simp [B]
  exact (LinearEquiv.ofBijective
    ((U.toLinearEquiv.toLinearMap).restrict fun x hx ↦ by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
      change ((B.toLinearMap - μ • 1) ^ k) (U x) = 0; rw [hpow k x, hk, map_zero])
    ⟨fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (U.injective (congrArg Subtype.val hxy)),
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
      exact ⟨⟨U.symm y, (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, U.injective (by
        rw [map_zero, ← hpow k (U.symm y), U.apply_symm_apply]; exact hk)⟩⟩,
        Subtype.ext (U.apply_symm_apply y)⟩⟩).finrank_eq.symm

/-- **Commutation invariance of algebraic multiplicity.** -/
theorem algMult_comp_comm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₂} {B : H₂ →L[ℂ] H₁}
    (hAB : IsCompactOperator (A ∘L B)) (hBA : IsCompactOperator (B ∘L A)) (μ : ℂ) :
    (A ∘L B).algMult μ = (B ∘L A).algMult μ := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  rw [algMult_eq_finrank_maxGenEigenspace hAB hμ0, algMult_eq_finrank_maxGenEigenspace hBA hμ0]
  exact finrank_maxGenEigenspace_comp_comm A B hμ0

private lemma finrank_biSup_eq_sum_of_iSupIndep {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Finset ι} {f : ι → Submodule ℂ V} (hind : iSupIndep f)
    (hfd : ∀ i ∈ S, FiniteDimensional ℂ (f i)) :
    FiniteDimensional ℂ (↥(⨆ i ∈ S, f i)) ∧
      Module.finrank ℂ (↥(⨆ i ∈ S, f i)) = ∑ i ∈ S, Module.finrank ℂ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [show (⨆ i ∈ (∅ : Finset ι), f i) = ⊥ by simp]; exact ⟨inferInstance, by simp⟩
  | @insert a S ha ih =>
    have := hfd a (Finset.mem_insert_self a S)
    obtain ⟨_, hdim_S⟩ := ih fun i hi ↦ hfd i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (f a) (⨆ i ∈ S, f i) :=
      (hind a).mono_right (iSup₂_le fun i hi ↦
        le_iSup₂ (f := fun j (_ : j ≠ a) ↦ f j) i (fun h ↦ ha (h ▸ hi)))
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    refine ⟨Submodule.finiteDimensional_sup (f a) (⨆ i ∈ S, f i), ?_⟩
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ S, f i)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hdim; rw [hdim, hdim_S]

private lemma mem_iSup_maxGenEigenspace_of_aeval_prod_eq_zero {V : Type*} [AddCommGroup V]
    [Module ℂ V] (T : V →ₗ[ℂ] V) (m : ℕ) (S : Finset ℂ) (y : V)
    (hy : Polynomial.aeval T (∏ μ ∈ S, (Polynomial.X - Polynomial.C μ) ^ m) y = 0) :
    y ∈ ⨆ μ ∈ S, Module.End.maxGenEigenspace T μ := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.prod_empty, map_one] at hy
    have hy0 : y = 0 := hy
    rw [hy0]
    exact Submodule.zero_mem _
  | @insert μ S hμS ih =>
    rw [Finset.prod_insert hμS] at hy
    let q₁ : Polynomial ℂ := (Polynomial.X - Polynomial.C μ) ^ m
    let q₂ : Polynomial ℂ := ∏ μ' ∈ S, (Polynomial.X - Polynomial.C μ') ^ m
    have hcop_S : IsCoprime q₁ q₂ := IsCoprime.prod_right fun μ' hμ' ↦
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (Ne.isUnit (sub_ne_zero.mpr fun (heq : μ = μ') ↦ hμS (heq ▸ hμ')))).pow
    obtain ⟨u, v, huv⟩ := hcop_S
    have hdecomp : y = Polynomial.aeval T (u * q₁) y + Polynomial.aeval T (v * q₂) y := by
      have h1 := LinearMap.congr_fun (congrArg (Polynomial.aeval T) huv) y
      rw [map_add, LinearMap.add_apply, map_one] at h1
      exact h1.symm
    have hy₁ : Polynomial.aeval T (v * q₂) y ∈ Module.End.maxGenEigenspace T μ :=
      (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨m, by
        rw [show (T - μ • 1) ^ m = Polynomial.aeval T q₁ by
            simp [q₁, Algebra.algebraMap_eq_smul_one],
          ← mul_apply_eq_comp, ← map_mul, show q₁ * (v * q₂) = v * (q₁ * q₂) by ring,
          map_mul, mul_apply_eq_comp, hy, map_zero]⟩
    have hy₂ : Polynomial.aeval T (u * q₁) y ∈ ⨆ μ' ∈ S, Module.End.maxGenEigenspace T μ' :=
      ih _ (by
        rw [← mul_apply_eq_comp, ← map_mul, show q₂ * (u * q₁) = u * (q₁ * q₂) by ring,
          map_mul, mul_apply_eq_comp, hy, map_zero])
    rw [hdecomp, Finset.iSup_insert]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hy₂) (Submodule.mem_sup_left hy₁)

/-- **Power formula for algebraic multiplicity:** for compact `A`, `k ≥ 1`, and `ν ≠ 0`,
`(A ^ k).algMult ν = ∑' μ : ℂ, if μ ^ k = ν then A.algMult μ else 0`. -/
theorem algMult_pow {A : H →L[ℂ] H} (hA : IsCompactOperator A) {k : ℕ} (hk : 1 ≤ k)
    {ν : ℂ} (hν : ν ≠ 0) :
    (A ^ k).algMult ν = ∑' μ : ℂ, if μ ^ k = ν then A.algMult μ else 0 := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hAk : IsCompactOperator (A ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_succ]; exact hA.mul_left (A ^ m)
  let P : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C ν
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff k) h0
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_C, hk0] at hc
  let R : Finset ℂ := P.roots.toFinset
  have hmemR (μ : ℂ) : μ ∈ R ↔ μ ^ k = ν := by
    simp [R, P, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, sub_eq_zero]
  have hR_ne0 : ∀ μ ∈ R, μ ≠ 0 := fun μ hμ h0 ↦
    hν ((by have := (hmemR μ).mp hμ; rwa [h0, zero_pow hk0] at this : (0 : ℂ) = ν).symm)
  rw [show (∑' μ : ℂ, if μ ^ k = ν then A.algMult μ else 0) = ∑ μ ∈ R, A.algMult μ by
    rw [tsum_eq_sum (s := R) fun μ hμ ↦ ite_eq_right (by rwa [← hmemR])]
    exact Finset.sum_congr rfl fun μ hμ ↦ ite_eq_left ((hmemR μ).mp hμ),
    algMult_eq_finrank_maxGenEigenspace hAk hν]
  have hfin_each : ∀ μ ∈ R, FiniteDimensional ℂ (Module.End.maxGenEigenspace A.toLinearMap μ) :=
    fun μ hμ ↦ by
      rw [← range_spectralProjectionAt_eq_maxGenEigenspace hA (hR_ne0 μ hμ)]
      exact finiteDimensional_range_spectralProjectionAt hA (hR_ne0 μ hμ)
  have hP_prod : P = ∏ μ ∈ R, (Polynomial.X - Polynomial.C μ) := by
    have h1 := (IsAlgClosed.splits P).eq_prod_roots_of_monic
      (by simpa [P] using Polynomial.monic_X_pow_sub_C ν hk0)
    have hnodup : P.roots.Nodup :=
      Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C ν (Nat.cast_ne_zero.mpr hk0) hν)
    rwa [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have haeval_P (m : ℕ) : Polynomial.aeval A.toLinearMap (P ^ m) =
      (A.toLinearMap ^ k - ν • 1) ^ m := by
    rw [map_pow]; congr 1; simp [P, Algebra.algebraMap_eq_smul_one]
  have hsup_eq : Module.End.maxGenEigenspace (A ^ k).toLinearMap ν =
      ⨆ μ ∈ R, Module.End.maxGenEigenspace A.toLinearMap μ := by
    apply le_antisymm
    · intro x hx
      obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
      rw [toLinearMap_pow, ← haeval_P m, hP_prod, ← Finset.prod_pow] at hm
      exact mem_iSup_maxGenEigenspace_of_aeval_prod_eq_zero A.toLinearMap m R x hm
    · refine iSup₂_le fun μ hμ x hx ↦ ?_
      obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨m, ?_⟩
      rw [toLinearMap_pow, ← haeval_P m, hP_prod, ← Finset.prod_pow]
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun μ' ↦ (Polynomial.X - Polynomial.C μ') ^ m) hμ
      rw [hq, mul_comm, map_mul, mul_apply_eq_comp,
        show Polynomial.aeval A.toLinearMap ((Polynomial.X - Polynomial.C μ) ^ m) =
          (A.toLinearMap - μ • 1) ^ m by simp [Algebra.algebraMap_eq_smul_one], hm, map_zero]
  rw [hsup_eq, (finrank_biSup_eq_sum_of_iSupIndep
    (Module.End.independent_maxGenEigenspace A.toLinearMap) hfin_each).2]
  exact Finset.sum_congr rfl fun μ hμ ↦ (algMult_eq_finrank_maxGenEigenspace hA (hR_ne0 μ hμ)).symm

/-- **Local stability of Riesz projection rank under norm perturbation.** -/
theorem exists_isSpectralCycle_finrank_range_eq {A : H →L[ℂ] H} {W : Set ℂ} {C : Cycle}
    (hC : (A.toLinearMap.toPMap ⊤).IsSpectralCycle W C) :
    ∃ δ > 0, ∀ B : H →L[ℂ] H, ‖B - A‖ < δ →
      ((B.toLinearMap.toPMap ⊤).IsSpectralCycle
          (spectrum ℂ B ∩ {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1}) C) ∧
        Module.finrank ℂ
            (LinearMap.range ((B.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) =
          Module.finrank ℂ
            (LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) := by
  have hC_res : C.IsIn (resolventSet ℂ A) := Cycle.isIn_iff.mpr fun z hz ↦
    (mem_resolventSet_toPMap_top_iff A z).mp (Cycle.isIn_iff.mp hC.isIn_resolventSet hz)
  have hev_sc := eventually_isSpectralCycle_of_tendsto (A := id) tendsto_id hC
  let P : (H →L[ℂ] H) → (H →L[ℂ] H) := fun B ↦ (B.toLinearMap.toPMap ⊤).rieszProjection C
  have hcont_P : ContinuousAt P A := tendsto_rieszProjection_of_tendsto tendsto_id hC_res
  have hPA_idem : IsIdempotentElem (P A) := LinearPMap.rieszProjection_mul_self hC
  have hev_unit : ∀ᶠ B in 𝓝 A, IsUnit (P B * P A + (1 - P B) * (1 - P A)) :=
    ((hcont_P.mul continuousAt_const).add
      ((continuousAt_const.sub hcont_P).mul continuousAt_const)).eventually
      (Units.isOpen.mem_nhds (IsIdempotentElem.isUnit_mul_self_add_one_sub_mul_one_sub hPA_idem))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hev_sc.and hev_unit)
  refine ⟨δ, hδ, fun B hBA ↦ ?_⟩
  obtain ⟨hBC, hBunit⟩ := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hBA)
  exact ⟨hBC, (IsIdempotentElem.rangeEquiv hPA_idem (LinearPMap.rieszProjection_mul_self hBC)
    hBunit).toLinearEquiv.finrank_eq.symm⟩

/-- **Constancy of algebraic multiplicity along a continuous isospectral compact family.** -/
theorem algMult_eq_const_of_isConnected {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {A : X → H →L[ℂ] H} (hA_cont : Continuous A) (hA_comp : ∀ x, IsCompactOperator (A x))
    (hspec : ∀ x y : X, spectrum ℂ (A x) = spectrum ℂ (A y)) (μ : ℂ) (x y : X) :
    (A x).algMult μ = (A y).algMult μ := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  by_cases hμs : μ ∈ spectrum ℂ (A x)
  · obtain ⟨r, hr, hcb, _⟩ := exists_closedBall_isolating_of_isCompactOperator (hA_comp x) hμ0 hμs
    have hcb_all (z : X) : Metric.closedBall μ r ∩ spectrum ℂ (A z) = {μ} := by rwa [hspec z x]
    have hproj_eq (z : X) : (A z).spectralProjectionAt μ =
        ((A z).toLinearMap.toPMap ⊤).rieszProjection (circleCycle μ r) :=
      spectralProjectionAt_eq_circleCycle hμ0 hr (hcb_all z)
    have hC_all (z : X) := isSpectralCycle_circleCycle_of_closedBall hr (hcb_all z)
    have hcontP : Continuous (fun z : X ↦ (A z).spectralProjectionAt μ) :=
      continuous_iff_continuousAt.mpr fun z ↦ by
        have hres : (circleCycle μ r).IsIn (resolventSet ℂ (A z)) := Cycle.isIn_iff.mpr fun w hw ↦
          (mem_resolventSet_toPMap_top_iff (A z) w).mp
            (Cycle.isIn_iff.mp (hC_all z).isIn_resolventSet hw)
        simpa only [ContinuousAt, hproj_eq] using
          tendsto_rieszProjection_of_tendsto (hA_cont.continuousAt (x := z)) hres
    exact (TauCeti.isLocallyConstant_finrank_range hcontP fun z ↦ by
      rw [hproj_eq z]; exact LinearPMap.rieszProjection_mul_self
        (hC_all z)).apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)
  · rw [algMult_eq_zero_of_notMem_spectrum hμs,
      algMult_eq_zero_of_notMem_spectrum (by rwa [hspec y x])]

end SpectralProjection

/-! ## Section 2: Block-triangular Fredholm determinant factorization and zero order = `algMult` -/

section BlockTriangularAndZeroOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Orthogonal block-triangular multiplicativity of the Fredholm determinant.** -/
theorem fredholmDet_eq_mul_of_invariant {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (M : Submodule ℂ H) [M.HasOrthogonalProjection] [CompleteSpace M] [CompleteSpace Mᗮ]
    (hinv : ∀ x ∈ M, A x ∈ M)
    (A_M : M →L[ℂ] M) (hAM : ∀ x : M, (A_M x : H) = A (x : H))
    (A_perp : Mᗮ →L[ℂ] Mᗮ)
    (hAp : ∀ y : Mᗮ, A_perp y = Mᗮ.orthogonalProjectionOnto (A (y : H))) :
    A.fredholmDet = A_M.fredholmDet * A_perp.fredholmDet := by
  classical
  obtain ⟨ιM, bM, -⟩ := exists_hilbertBasis ℂ M; obtain ⟨ιP, bP, -⟩ := exists_hilbertBasis ℂ Mᗮ
  let v : ιM ⊕ ιP → H := Sum.elim (fun i ↦ (bM i : H)) (fun j ↦ (bP j : H))
  have hv_on : Orthonormal ℂ v :=
    ⟨fun k ↦ match k with | Sum.inl i => bM.orthonormal.1 i | Sum.inr j => bP.orthonormal.1 j,
    fun k₁ k₂ hne ↦ by
      rcases k₁ with i₁ | j₁ <;> rcases k₂ with i₂ | j₂
      · exact bM.orthonormal.2 fun h ↦ hne (congrArg Sum.inl h)
      · exact Submodule.inner_right_of_mem_orthogonal (bM i₁).2 (bP j₂).2
      · exact Submodule.inner_left_of_mem_orthogonal (bM i₂).2 (bP j₁).2
      · exact bP.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)⟩
  have hv_orth : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
    have hM : ∀ y ∈ M, ⟪x, y⟫_ℂ = 0 := fun y hy ↦
      HilbertBasis.inner_eq_zero_of_forall_inner_eq_zero bM (fun i ↦ by
        rw [← inner_conj_symm, map_eq_zero]
        exact hx (bM i : H) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)) hy
    have hP : ∀ z ∈ Mᗮ, ⟪x, z⟫_ℂ = 0 := fun z hz ↦
      HilbertBasis.inner_eq_zero_of_forall_inner_eq_zero bP (fun j ↦ by
        rw [← inner_conj_symm, map_eq_zero]
        exact hx (bP j : H) (Submodule.subset_span ⟨Sum.inr j, rfl⟩)) hz
    exact inner_self_eq_zero.mp
      (hP x fun y hy ↦ by rw [← inner_conj_symm, map_eq_zero]; exact hM y hy)
  let b : HilbertBasis (ιM ⊕ ιP) ℂ H := HilbertBasis.mkOfOrthogonalEqBot hv_on hv_orth
  have hb_inl (i : ιM) : b (Sum.inl i) = (bM i : H) := by
    simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot, v]
  have hb_inr (j : ιP) : b (Sum.inr j) = (bP j : H) := by
    simp [b, HilbertBasis.coe_mkOfOrthogonalEqBot, v]
  have hAM_eq : A_M = M.orthogonalProjectionOnto ∘L A ∘L M.subtypeL := by
    ext x; rw [hAM x, comp_apply, comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
      Submodule.coe_orthogonalProjectionOnto_apply,
      (Submodule.starProjection_eq_self_iff (K := M)).mpr (hinv x.1 x.2)]
  have hAp_eq : A_perp = Mᗮ.orthogonalProjectionOnto ∘L A ∘L Mᗮ.subtypeL := by
    ext y; exact congrArg Subtype.val (hAp y)
  have hAM_tc : A_M.nuclearENorm < ∞ := hAM_eq ▸ (nuclearENorm_comp_comp_le _ A _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hA) eNorm_lt_top)
  have hAp_tc : A_perp.nuclearENorm < ∞ := hAp_eq ▸ (nuclearENorm_comp_comp_le _ A _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hA) eNorm_lt_top)
  let φ : Finset ιM × Finset ιP → Finset (ιM ⊕ ιP) := fun p ↦ p.1.disjSum p.2
  have hφ_cof : Tendsto φ atTop atTop := tendsto_atTop_atTop.mpr fun S ↦
    ⟨(S.toLeft, S.toRight), fun ⟨S₁, S₂⟩ ⟨h₁, h₂⟩ k hk ↦ by
      rcases k with i | j
      · exact Finset.mem_disjSum.mpr (Or.inl ⟨i, h₁ (Finset.mem_toLeft.mpr hk), rfl⟩)
      · exact Finset.mem_disjSum.mpr (Or.inr ⟨j, h₂ (Finset.mem_toRight.mpr hk), rfl⟩)⟩
  have hlim_rhs : Tendsto (fun p : Finset ιM × Finset ιP ↦
      ((1 : Matrix p.1 p.1 ℂ) + Matrix.of fun i j : p.1 ↦ ⟪bM i, A_M (bM j)⟫_ℂ).det *
      ((1 : Matrix p.2 p.2 ℂ) + Matrix.of fun i j : p.2 ↦ ⟪bP i, A_perp (bP j)⟫_ℂ).det)
      atTop (𝓝 (A_M.fredholmDet * A_perp.fredholmDet)) := by
    rw [← Filter.prod_atTop_atTop_eq]
    exact ((tendsto_det_one_add_matrix_hilbertBasis bM hAM_tc).comp tendsto_fst).mul
      ((tendsto_det_one_add_matrix_hilbertBasis bP hAp_tc).comp tendsto_snd)
  refine tendsto_nhds_unique ((tendsto_det_one_add_matrix_hilbertBasis b hA).comp hφ_cof)
    (hlim_rhs.congr fun ⟨S₁, S₂⟩ ↦ ?_)
  let e : (S₁ ⊕ S₂) ≃ ↥(S₁.disjSum S₂) :=
    { toFun := Sum.elim (fun i ↦ ⟨Sum.inl i.1, Finset.inl_mem_disjSum.mpr i.2⟩)
        (fun j ↦ ⟨Sum.inr j.1, Finset.inr_mem_disjSum.mpr j.2⟩)
      invFun := fun k ↦ match hk : k.1 with
        | Sum.inl i => Sum.inl ⟨i, Finset.inl_mem_disjSum.mp (hk ▸ k.2)⟩
        | Sum.inr j => Sum.inr ⟨j, Finset.inr_mem_disjSum.mp (hk ▸ k.2)⟩
      left_inv := fun s ↦ by rcases s with ⟨i, hi⟩ | ⟨j, hj⟩ <;> rfl
      right_inv := fun ⟨k, hk⟩ ↦ by rcases k with i | j <;> rfl }
  let M₁₁ : Matrix S₁ S₁ ℂ :=
    (1 : Matrix S₁ S₁ ℂ) + Matrix.of fun i j : S₁ ↦ ⟪bM i, A_M (bM j)⟫_ℂ
  let M₂₂ : Matrix S₂ S₂ ℂ :=
    (1 : Matrix S₂ S₂ ℂ) + Matrix.of fun i j : S₂ ↦ ⟪bP i, A_perp (bP j)⟫_ℂ
  let M₁₂ : Matrix S₁ S₂ ℂ := Matrix.of fun i j ↦ ⟪(bM i.1 : H), A (bP j.1 : H)⟫_ℂ
  have hblock : Matrix.reindex e.symm e.symm
      ((1 : Matrix (φ (S₁, S₂)) (φ (S₁, S₂)) ℂ) +
        Matrix.of fun i j : φ (S₁, S₂) ↦ ⟪b i, A (b j)⟫_ℂ) =
      Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂ := by
    ext r c; rcases r with ⟨i, hi⟩ | ⟨j, hj⟩ <;> rcases c with ⟨i', hi'⟩ | ⟨j', hj'⟩
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, M₁₁]
      change (if (⟨Sum.inl i, _⟩ : φ (S₁, S₂)) = ⟨Sum.inl i', _⟩ then (1 : ℂ) else 0) +
          ⟪b (Sum.inl i), A (b (Sum.inl i'))⟫_ℂ =
        (if (⟨i, hi⟩ : S₁) = ⟨i', hi'⟩ then 1 else 0) + ⟪bM i, A_M (bM i')⟫_ℂ
      rw [hb_inl, hb_inl, Submodule.coe_inner, hAM (bM i')]
      exact congrArg (· + _) (if_congr (by simp only [Subtype.mk.injEq, Sum.inl.injEq]) rfl rfl)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, M₁₂]
      change (if (⟨Sum.inl i, _⟩ : φ (S₁, S₂)) = ⟨Sum.inr j', _⟩ then (1 : ℂ) else 0) +
          ⟪b (Sum.inl i), A (b (Sum.inr j'))⟫_ℂ = ⟪(bM i : H), A (bP j' : H)⟫_ℂ
      rw [hb_inl, hb_inr]; simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      change (if (⟨Sum.inr j, _⟩ : φ (S₁, S₂)) = ⟨Sum.inl i', _⟩ then (1 : ℂ) else 0) +
          ⟪b (Sum.inr j), A (b (Sum.inl i'))⟫_ℂ = 0
      rw [hb_inr, hb_inl,
        Submodule.inner_left_of_mem_orthogonal (hinv (bM i' : H) (bM i').2) (bP j).2]; simp
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, M₂₂]
      change (if (⟨Sum.inr j, _⟩ : φ (S₁, S₂)) = ⟨Sum.inr j', _⟩ then (1 : ℂ) else 0) +
          ⟪b (Sum.inr j), A (b (Sum.inr j'))⟫_ℂ =
        (if (⟨j, hj⟩ : S₂) = ⟨j', hj'⟩ then 1 else 0) + ⟪bP j, A_perp (bP j')⟫_ℂ
      rw [hb_inr, hb_inr, Submodule.coe_inner, hAp (bP j'),
        Submodule.coe_orthogonalProjectionOnto_apply,
        ← Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff (K := Mᗮ)).mpr (bP j).2]
      exact congrArg (· + _) (if_congr (by simp only [Subtype.mk.injEq, Sum.inr.injEq]) rfl rfl)
  symm; change ((1 : Matrix (φ (S₁, S₂)) (φ (S₁, S₂)) ℂ) +
      Matrix.of fun i j : φ (S₁, S₂) ↦ ⟪b i, A (b j)⟫_ℂ).det = M₁₁.det * M₂₂.det
  rw [← Matrix.det_reindex_self e.symm, hblock, Matrix.det_fromBlocks_zero₂₁]

/-- **Analytic zero order of `z ↦ (z • A).fredholmDet` equals algebraic multiplicity.** -/
theorem analyticOrderNatAt_fredholmDet_smul {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    {μ : ℂ} (hμ0 : μ ≠ 0) :
    analyticOrderNatAt (fun z : ℂ ↦ (z • A).fredholmDet) (-μ⁻¹) = A.algMult μ := by
  have hcomp : IsCompactOperator A := A.isCompactOperator_of_nuclearENorm_ne_top hA.ne
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ (z • A).fredholmDet) :=
    differentiable_fredholmDet_smul hA
  by_cases hμs : μ ∈ spectrum ℂ A
  · let M : Submodule ℂ H := LinearMap.range (A.spectralProjectionAt μ).toLinearMap
    have hM_fd : FiniteDimensional ℂ M := finiteDimensional_range_spectralProjectionAt hcomp hμ0
    have hM_comp : CompleteSpace M := FiniteDimensional.completeSpace ℂ M
    have hM_orth : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
    have hMp_comp : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
    have hiso := isIsolatedSpectralPoint_of_isCompactOperator hcomp hμ0 hμs
    obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
    have hP_eq : A.spectralProjectionAt μ = (A.toLinearMap.toPMap ⊤).rieszProjection C := by
      rw [spectralProjectionAt_def, ite_eq_right hμ0]
      exact LinearPMap.pointRieszProjection_eq_rieszProjection hiso hC
    have hM_inv : ∀ x ∈ M, A x ∈ M := fun x hx ↦ by
      rw [show M = Module.End.maxGenEigenspace A.toLinearMap μ from
        range_spectralProjectionAt_eq_maxGenEigenspace hcomp hμ0] at hx ⊢
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
      have hcomm : Commute A.toLinearMap (A.toLinearMap - μ • 1) :=
        (Commute.refl _).sub_right ((Commute.one_right _).smul_right μ)
      change ((A.toLinearMap - μ • 1) ^ k * A.toLinearMap) x = 0
      rw [← LinearMap.congr_fun (hcomm.pow_right k).eq x, mul_apply_eq_comp, hk, map_zero]
    let A_M : M →L[ℂ] M := (A.comp M.subtypeL).codRestrict M fun x ↦ hM_inv x.1 x.2
    let A_perp : Mᗮ →L[ℂ] Mᗮ := Mᗮ.orthogonalProjectionOnto ∘L A ∘L Mᗮ.subtypeL
    have hAp_tc : A_perp.nuclearENorm < ∞ := (nuclearENorm_comp_comp_le _ A _).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hA) eNorm_lt_top)
    have hfac (z : ℂ) : (z • A).fredholmDet = (z • A_M).fredholmDet * (z • A_perp).fredholmDet :=
      fredholmDet_eq_mul_of_invariant
        (by rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA)
        M (fun x hx ↦ M.smul_mem z (hM_inv x hx))
        (z • A_M) (fun _ ↦ rfl) (z • A_perp) (fun _ ↦ by simp [A_perp])
    have hdet_M (z : ℂ) : (z • A_M).fredholmDet = (1 + z * μ) ^ A.algMult μ := by
      have hAM_spec : spectrum ℂ A_M = {μ} := by
        let eM : M ≃L[ℂ]
            LinearMap.range ((A.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap :=
          { LinearEquiv.ofEq _ _
              (congrArg (fun T : H →L[ℂ] H ↦ LinearMap.range T.toLinearMap) hP_eq) with
            continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val
            continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val }
        rw [show A_M = eM.symm.conjContinuousAlgEquiv (LinearPMap.spectralPartOnRange hC) by
          ext x; change (A_M x : H) = (LinearPMap.spectralPartOnRange hC (eM x) : H)
          rw [LinearPMap.coe_spectralPartOnRange_apply]; rfl]
        exact (AlgEquiv.spectrum_eq eM.symm.conjContinuousAlgEquiv.toAlgEquiv _).trans
          (LinearPMap.spectrum_spectralPartOnRange hC)
      rw [fredholmDet_eq_det_restrict (W := (⊤ : Submodule ℂ M)) le_top]
      let bM := stdOrthonormalBasis ℂ M
      let matA : Matrix (Fin (Module.finrank ℂ M)) (Fin (Module.finrank ℂ M)) ℂ :=
        LinearMap.toMatrix bM.toBasis bM.toBasis A_M.toLinearMap
      obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular matA
      have hdiag_eq (i : Fin (Module.finrank ℂ M)) : (star U * matA * U) i i = μ := by
        have hroot : (star U * matA * U) i i ∈ matA.charpoly.roots := by
          rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri]
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
        rw [LinearMap.charpoly_toMatrix] at hroot
        have hmem := (mem_spectrum_iff_mem_roots_charpoly A_M _).mpr hroot
        rwa [hAM_spec, mem_singleton_iff] at hmem
      have hmat_eq : LinearMap.det ((1 + z • A_M).toLinearMap.restrict (p := ⊤)
          (fun _ _ ↦ Submodule.mem_top)) = ((1 : Matrix _ _ ℂ) + z • matA).det := by
        have hconj : LinearMap.det ((1 + z • A_M).toLinearMap.restrict (p := ⊤)
            (fun _ _ ↦ Submodule.mem_top)) = LinearMap.det (1 + z • A_M).toLinearMap := by
          rw [← LinearMap.det_conj (1 + z • A_M).toLinearMap Submodule.topEquiv.symm]; rfl
        rw [hconj, ← LinearMap.det_toMatrix bM.toBasis]
        congr 1; simp [matA, map_add, map_smul, LinearMap.toMatrix_one]
      have hconj_z : star U * (1 + z • matA) * U = 1 + z • (star U * matA * U) := by
        rw [mul_add, add_mul, Matrix.mul_one, Unitary.star_mul_self_of_mem hU,
          Matrix.mul_smul, Matrix.smul_mul]
      rw [hmat_eq, Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU (by
        rw [hconj_z]; intro i j hij
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
          htri hij, mul_zero, add_zero]
        exact ite_eq_right (ne_of_gt hij))]
      simp only [hconj_z, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        hdiag_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
    have hAp_ne : ((-μ⁻¹) • A_perp).fredholmDet ≠ 0 := by
      have hAp_smul_tc : ((-μ⁻¹) • A_perp).nuclearENorm < ∞ := by
        rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hAp_tc
      rw [← isUnit_one_add_iff_fredholmDet_ne_zero hAp_smul_tc]
      have hAp_comp := A_perp.isCompactOperator_of_nuclearENorm_ne_top hAp_tc.ne
      have hnot_eig : ¬ Module.End.HasEigenvalue A_perp.toLinearMap μ := fun heig ↦ by
        obtain ⟨y, hy_mem, hy_ne⟩ := heig.exists_hasEigenvector
        have hAy : A_perp y = μ • y := by simpa [Module.End.mem_eigenspace_iff] using hy_mem
        have hdiff_M : A (y : H) - μ • (y : H) ∈ M := by
          have hproj0 : Mᗮ.orthogonalProjectionOnto (A (y : H) - μ • (y : H)) = 0 := by
            rw [map_sub, map_smul, show Mᗮ.orthogonalProjectionOnto (A (y : H)) = A_perp y from rfl,
              hAy, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y, sub_self]
          have := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hproj0
          rwa [Submodule.orthogonal_orthogonal] at this
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp
          (by rwa [← range_spectralProjectionAt_eq_maxGenEigenspace hcomp hμ0] :
            A (y : H) - μ • (y : H) ∈ Module.End.maxGenEigenspace A.toLinearMap μ)
        have hy_M : (y : H) ∈ M := by
          change (y : H) ∈ LinearMap.range (A.spectralProjectionAt μ).toLinearMap
          rw [range_spectralProjectionAt_eq_maxGenEigenspace hcomp hμ0]
          exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
            ⟨k + 1, by rw [pow_succ, mul_apply_eq_comp]; exact hk⟩
        exact hy_ne (Subtype.ext (inner_self_eq_zero.mp
          (Submodule.inner_right_of_mem_orthogonal hy_M y.2)))
      rw [show (1 : Mᗮ →L[ℂ] Mᗮ) + (-μ⁻¹) • A_perp =
          algebraMap ℂ (Mᗮ →L[ℂ] Mᗮ) μ⁻¹ * (algebraMap ℂ (Mᗮ →L[ℂ] Mᗮ) μ - A_perp) by
        ext v; simp [Algebra.algebraMap_eq_smul_one, smul_smul, hμ0, sub_eq_add_neg]]
      exact (IsUnit.map (algebraMap ℂ (Mᗮ →L[ℂ] Mᗮ)) (Ne.isUnit (inv_ne_zero hμ0))).mul
        (spectrum.mem_resolventSet_iff.mp
          ((hAp_comp.hasEigenvalue_or_mem_resolventSet hμ0).resolve_left hnot_eig))
    let g₁ : ℂ → ℂ := fun z ↦ 1 + z * μ
    let f₁ : ℂ → ℂ := g₁ ^ A.algMult μ
    let f₂ : ℂ → ℂ := fun z ↦ (z • A_perp).fredholmDet
    rw [show (fun z : ℂ ↦ (z • A).fredholmDet) = f₁ * f₂ from
      funext fun z ↦ by rw [Pi.mul_apply, hfac z, hdet_M z]; rfl]
    have hg₁ : AnalyticAt ℂ g₁ (-μ⁻¹) := analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    have hg₁_ord : analyticOrderAt g₁ (-μ⁻¹) = 1 := by
      refine hg₁.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [g₁, inv_mul_cancel₀ hμ0]) ?_
      have hd : HasDerivAt g₁ (0 + 1 * μ) (-μ⁻¹) :=
        (hasDerivAt_const (-μ⁻¹) (1 : ℂ)).add ((hasDerivAt_id (-μ⁻¹)).mul_const μ)
      rw [hd.deriv, zero_add, one_mul]; exact hμ0
    have hf₁_ne : analyticOrderAt f₁ (-μ⁻¹) ≠ ⊤ := by
      rw [analyticOrderAt_pow hg₁, hg₁_ord, nsmul_eq_mul, mul_one]; exact ENat.natCast_ne_top _
    have hf₂ : AnalyticAt ℂ f₂ (-μ⁻¹) := (differentiable_fredholmDet_smul hAp_tc).analyticAt _
    have hf₂_zero : analyticOrderAt f₂ (-μ⁻¹) = 0 := hf₂.analyticOrderAt_eq_zero.mpr hAp_ne
    rw [analyticOrderNatAt_mul (hg₁.pow _) hf₂ hf₁_ne (by rw [hf₂_zero]; exact ENat.zero_ne_top),
      show analyticOrderNatAt f₂ (-μ⁻¹) = 0 by simp [analyticOrderNatAt, hf₂_zero], add_zero,
      analyticOrderNatAt_pow hg₁,
      show analyticOrderNatAt g₁ (-μ⁻¹) = 1 by simp [analyticOrderNatAt, hg₁_ord],
      smul_eq_mul, mul_one]
  · rw [algMult_eq_zero_of_notMem_spectrum hμs]
    have hsmul_tc : ((-μ⁻¹) • A).nuclearENorm < ∞ := by
      rw [nuclearENorm_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hA
    have hne : ((-μ⁻¹) • A).fredholmDet ≠ 0 := by
      rw [← isUnit_one_add_iff_fredholmDet_ne_zero hsmul_tc,
        show (1 : H →L[ℂ] H) + (-μ⁻¹) • A =
          algebraMap ℂ (H →L[ℂ] H) μ⁻¹ * (algebraMap ℂ (H →L[ℂ] H) μ - A) by
          ext v; simp [Algebra.algebraMap_eq_smul_one, smul_smul, hμ0, sub_eq_add_neg]]
      exact (IsUnit.map (algebraMap ℂ (H →L[ℂ] H)) (Ne.isUnit (inv_ne_zero hμ0))).mul
        (by_contra fun hnot ↦ hμs (spectrum.mem_iff.mpr hnot))
    simp [analyticOrderNatAt, (hdiff.analyticAt (-μ⁻¹)).analyticOrderAt_eq_zero.mpr hne]

end BlockTriangularAndZeroOrder

end ContinuousLinearMap

/-! ## Section 3: Schur unitary triangularization and Weyl's eigenvalue inequalities -/

section SchurTriangularization

/-- **Finite-dimensional Schur upper-triangularization.** -/
theorem LinearMap.exists_orthonormal_upperTriangular {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    ∃ v : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      (∀ i j : Fin (Module.finrank ℂ V), j < i → ⟪v i, T (v j)⟫_ℂ = 0) ∧
      ∀ μ : ℂ, (Finset.univ.filter fun i ↦ ⟪v i, T (v i)⟫_ℂ = μ).card =
        Module.finrank ℂ (Module.End.maxGenEigenspace T μ) := by
  classical
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let b := stdOrthonormalBasis ℂ V; let d := Module.finrank ℂ V
  let M : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b.toBasis b.toBasis T
  obtain ⟨U, hU, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  let u : Fin d → V := fun j ↦ ∑ k : Fin d, U k j • b k
  have hu_inner (j₁ j₂ : Fin d) : ⟪u j₁, u j₂⟫_ℂ = (star U * U) j₁ j₂ := by
    simp only [u, inner_sum, sum_inner, inner_smul_left, inner_smul_right, Matrix.mul_apply,
      Matrix.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k, mul_comm]
    · intro l _ hlk; rw [b.orthonormal.2 hlk, mul_zero]
    · simp
  have hu_on : Orthonormal ℂ u :=
    ⟨fun j ↦ by
      have h1 := hu_inner j j
      rw [Unitary.star_mul_self_of_mem hU, Matrix.one_apply_eq, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_one] at h1
      have hsq : ‖u j‖ ^ 2 = 1 := RCLike.ofReal_injective h1
      nlinarith [norm_nonneg (u j)],
    fun j₁ j₂ hne ↦ by
      change ⟪u j₁, u j₂⟫_ℂ = 0
      rw [hu_inner j₁ j₂, Unitary.star_mul_self_of_mem hU, Matrix.one_apply_ne hne]⟩
  let v : OrthonormalBasis (Fin d) ℂ V := OrthonormalBasis.mk hu_on
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hu_on.linearIndependent, Fintype.card_fin])).ge
  have hinner_eq (i j : Fin d) : ⟪v i, T (v j)⟫_ℂ = (star U * M * U) i j := by
    have hv (k : Fin d) : v k = u k := by simp [v]
    rw [hv, hv]
    simp only [u, map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      Matrix.mul_apply, Matrix.star_apply, RCLike.star_def]
    have hMb (k l : Fin d) : ⟪b k, T (b l)⟫_ℂ = M k l := by
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    simp_rw [hMb]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨v, fun i j hij ↦ by rw [hinner_eq, htri hij], fun μ ↦ ?_⟩
  rw [LinearMap.finrank_maxGenEigenspace_eq, ← LinearMap.charpoly_toMatrix T b.toBasis]
  change (Finset.univ.filter fun i ↦ ⟪v i, T (v i)⟫_ℂ = μ).card = M.charpoly.rootMultiplicity μ
  rw [← Polynomial.count_roots,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU htri,
    Multiset.count_map]
  simp_rw [← hinner_eq, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ eq_comm)

end SchurTriangularization

namespace ContinuousLinearMap

section WeylInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_hilbertBasis_schur_finset {A : H →L[ℂ] H} (hA : IsCompactOperator A)
    (F : Finset ℂ) :
    ∃ (d : ℕ) (s : Set H) (b : HilbertBasis s ℂ H) (emb : Fin d ↪ s),
      (∑ i : Fin d, ‖⟪b (emb i), A (b (emb i))⟫_ℂ‖ ^ 2 = ∑ μ ∈ F, (A.algMult μ : ℝ) * ‖μ‖ ^ 2) ∧
      (∑ i : Fin d, ‖⟪b (emb i), A (b (emb i))⟫_ℂ‖ = ∑ μ ∈ F, (A.algMult μ : ℝ) * ‖μ‖) := by
  classical
  let F' := F.erase 0; have hF0 : ∀ μ ∈ F', μ ≠ 0 := fun _ hμ ↦ Finset.ne_of_mem_erase hμ
  let W : Submodule ℂ H := ⨆ μ ∈ F', Module.End.maxGenEigenspace A.toLinearMap μ
  have hfin_each : ∀ μ ∈ F', FiniteDimensional ℂ (Module.End.maxGenEigenspace A.toLinearMap μ) :=
    fun μ hμ ↦ by
      rw [← range_spectralProjectionAt_eq_maxGenEigenspace hA (hF0 μ hμ)]
      exact finiteDimensional_range_spectralProjectionAt hA (hF0 μ hμ)
  obtain ⟨hW_fd, hW_dim⟩ := finrank_biSup_eq_sum_of_iSupIndep
    (Module.End.independent_maxGenEigenspace A.toLinearMap) hfin_each
  have hW_inv : ∀ x ∈ W, A x ∈ W := fun x hx ↦
    (show Submodule.map A.toLinearMap W ≤ W by
      simp only [W, Submodule.map_iSup]
      refine iSup₂_le fun μ hμ ↦ (Submodule.map_le_iff_le_comap.mpr ?_).trans
        (le_biSup (f := fun μ' ↦ Module.End.maxGenEigenspace A.toLinearMap μ') hμ)
      intro y hy; obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
      refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
      have hcomm : Commute A.toLinearMap (A.toLinearMap - μ • 1) :=
        (Commute.refl _).sub_right ((Commute.one_right _).smul_right μ)
      change ((A.toLinearMap - μ • 1) ^ k * A.toLinearMap) y = 0
      rw [← LinearMap.congr_fun (hcomm.pow_right k).eq y, mul_apply_eq_comp, hk, map_zero])
    ⟨x, hx, rfl⟩
  let T : W →ₗ[ℂ] W := A.toLinearMap.restrict hW_inv
  obtain ⟨v, _, hv_mult⟩ := LinearMap.exists_orthonormal_upperTriangular T
  let d := Module.finrank ℂ W; let w : Fin d → H := fun i ↦ (v i : H)
  have hw_on : Orthonormal ℂ w := ⟨fun i ↦ v.orthonormal.1 i, fun i j hij ↦ v.orthonormal.2 hij⟩
  have hT_mult (μ : ℂ) (hμ : μ ∈ F') :
      Module.finrank ℂ (Module.End.maxGenEigenspace T μ) = A.algMult μ := by
    rw [algMult_eq_finrank_maxGenEigenspace hA (hF0 μ hμ)]
    have hpow_T (k : ℕ) (x : W) : (((T - μ • 1) ^ k) x : H) = ((A.toLinearMap - μ • 1) ^ k) x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change A (((T - μ • 1) ^ k) x : H) - μ • (((T - μ • 1) ^ k) x : H) = _; rw [ih]; rfl
    exact (LinearEquiv.ofBijective
      ((W.subtype.comp (Module.End.maxGenEigenspace T μ).subtype).codRestrict _ fun ⟨x, hx⟩ ↦ by
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
        refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
        change ((A.toLinearMap - μ • 1) ^ k) (x : H) = 0; rw [← hpow_T k x, hk]; rfl)
      ⟨fun ⟨x, _⟩ ⟨y, _⟩ hxy ↦ Subtype.ext (Subtype.ext (by
        simpa only [LinearMap.codRestrict_apply, LinearMap.comp_apply,
          Submodule.coe_subtype] using congrArg Subtype.val hxy)),
      fun ⟨y, hy⟩ ↦ by
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
        exact ⟨⟨⟨y, le_biSup (f := fun μ' ↦ Module.End.maxGenEigenspace A.toLinearMap μ') hμ hy⟩,
          (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, Subtype.ext (by rw [hpow_T]; exact hk)⟩⟩,
          rfl⟩⟩).finrank_eq
  have hcard_sum :
      ∑ μ ∈ F', (Finset.univ.filter fun i : Fin d ↦ ⟪v i, T (v i)⟫_ℂ = μ).card = d := by
    calc ∑ μ ∈ F', (Finset.univ.filter fun i : Fin d ↦ ⟪v i, T (v i)⟫_ℂ = μ).card
        = ∑ μ ∈ F', A.algMult μ := Finset.sum_congr rfl fun μ hμ ↦ (hv_mult μ).trans (hT_mult μ hμ)
      _ = ∑ μ ∈ F', Module.finrank ℂ (Module.End.maxGenEigenspace A.toLinearMap μ) :=
          Finset.sum_congr rfl fun μ hμ ↦ algMult_eq_finrank_maxGenEigenspace hA (hF0 μ hμ)
      _ = d := hW_dim.symm
  have hdiag_mem (i : Fin d) : ⟪v i, T (v i)⟫_ℂ ∈ F' := by
    by_contra hnot
    have hlt : (Finset.univ.filter fun j : Fin d ↦ ⟪v j, T (v j)⟫_ℂ ∈ F').card < d := by
      simpa [d] using Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦
          hnot (Finset.mem_filter.mp (h.symm ▸ Finset.mem_univ i :
            i ∈ Finset.univ.filter fun j : Fin d ↦ ⟪v j, T (v j)⟫_ℂ ∈ F')).2⟩)
    have hpart : (Finset.univ.filter fun j : Fin d ↦ ⟪v j, T (v j)⟫_ℂ ∈ F').card =
        ∑ μ ∈ F', (Finset.univ.filter fun j : Fin d ↦ ⟪v j, T (v j)⟫_ℂ = μ).card := by
      rw [← Finset.card_biUnion (fun μ₁ _ μ₂ _ hne ↦ Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
        hne (h1.symm.trans h2))]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨⟪v j, T (v j)⟫_ℂ, h, rfl⟩, fun ⟨a, ha, hja⟩ ↦ hja ▸ ha⟩
    omega
  have hsum_gen (f : ℂ → ℝ) :
      ∑ i : Fin d, f ⟪w i, A (w i)⟫_ℂ = ∑ μ ∈ F, (A.algMult μ : ℝ) * f μ := by
    have herase : ∑ μ ∈ F, (A.algMult μ : ℝ) * f μ = ∑ μ ∈ F', (A.algMult μ : ℝ) * f μ := by
      by_cases h0 : (0 : ℂ) ∈ F
      · rw [← Finset.add_sum_erase F _ h0, algMult_zero]; simp [F']
      · simp [F', Finset.erase_eq_of_notMem h0]
    rw [herase]; change ∑ i : Fin d, f ⟪v i, T (v i)⟫_ℂ = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin d ↦ ⟪v i, T (v i)⟫_ℂ)
      (fun i _ ↦ hdiag_mem i)]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ congrArg f (Finset.mem_filter.mp hi).2),
      Finset.sum_const, nsmul_eq_mul, hv_mult μ, hT_mult μ hμ]
  have hw_set_on : Orthonormal ℂ ((↑) : Set.range w → H) :=
    ⟨fun x ↦ by obtain ⟨i, hi⟩ := x.2; rw [← hi]; exact hw_on.1 i,
    fun x y hne ↦ by
      obtain ⟨i, hi⟩ := x.2; obtain ⟨j, hj⟩ := y.2
      rw [← hi, ← hj]; exact hw_on.2 fun hij ↦ hne (Subtype.ext (by rw [← hi, ← hj, hij]))⟩
  obtain ⟨s, b, hws, hb_coe⟩ := hw_set_on.exists_hilbertBasis_extension
  let emb : Fin d ↪ s := ⟨fun i ↦ ⟨w i, hws ⟨i, rfl⟩⟩, fun i j (h : (⟨w i, hws ⟨i, rfl⟩⟩ : s) =
      ⟨w j, hws ⟨j, rfl⟩⟩) ↦ hw_on.linearIndependent.injective (Subtype.mk.inj h)⟩
  have hbw (i : Fin d) : b (emb i) = w i := by rw [hb_coe]; rfl
  exact ⟨d, s, b, emb, by simp_rw [hbw]; exact hsum_gen (fun z ↦ ‖z‖ ^ 2),
    by simp_rw [hbw]; exact hsum_gen (fun z ↦ ‖z‖)⟩

/-- **Weyl–Schur `ℓ²` eigenvalue inequality for Hilbert–Schmidt operators.** -/
theorem sum_algMult_mul_norm_sq_le_hilbertSchmidtNorm_sq {A : H →L[ℂ] H}
    (hA : A.IsHilbertSchmidt) (F : Finset ℂ) :
    ∑ μ ∈ F, (A.algMult μ : ℝ) * ‖μ‖ ^ 2 ≤ A.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis ℂ H
  obtain ⟨d, s, b, emb, hsq, -⟩ := exists_hilbertBasis_schur_finset
    (A.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (hA.hilbertSchmidtEnergy_ne_top b₀)) F
  rw [← hsq]
  calc ∑ i : Fin d, ‖⟪b (emb i), A (b (emb i))⟫_ℂ‖ ^ 2
      ≤ ∑ i : Fin d, ‖A (b (emb i))‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) (b (emb i)) (A (b (emb i)))
        rw [b.orthonormal.1 _, one_mul] at hcs; exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ∑ u ∈ Finset.univ.map emb, ‖A (b u)‖ ^ 2 :=
        (Finset.sum_map Finset.univ emb fun u ↦ ‖A (b u)‖ ^ 2).symm
    _ ≤ ∑' u : s, ‖A (b u)‖ ^ 2 := (hA.summable_norm_sq_apply b).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    _ = A.hilbertSchmidtNorm ^ 2 := hA.tsum_norm_sq_apply b

/-- **Summability of squared eigenvalues with algebraic multiplicity.** -/
theorem summable_algMult_mul_norm_sq {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) :
    Summable (fun μ : ℂ ↦ (A.algMult μ : ℝ) * ‖μ‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ by positivity) (sum_algMult_mul_norm_sq_le_hilbertSchmidtNorm_sq hA)

/-- **Weyl's `ℓ¹` eigenvalue inequality for trace-class operators.** -/
theorem sum_algMult_mul_norm_le_nuclearENorm {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞)
    (F : Finset ℂ) :
    ∑ μ ∈ F, (A.algMult μ : ℝ) * ‖μ‖ ≤ A.nuclearENorm.toReal := by
  obtain ⟨d, s, b, emb, -, hlin⟩ :=
    exists_hilbertBasis_schur_finset (A.isCompactOperator_of_nuclearENorm_ne_top hA.ne) F
  have hA_mem :
      A ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA
  rw [← hlin]
  calc ∑ i : Fin d, ‖⟪b (emb i), A (b (emb i))⟫_ℂ‖
      = ∑ u ∈ Finset.univ.map emb, ‖⟪b u, A (b u)⟫_ℂ‖ :=
        (Finset.sum_map Finset.univ emb fun u ↦ ‖⟪b u, A (b u)⟫_ℂ‖).symm
    _ ≤ ∑' u : s, ‖⟪b u, A (b u)⟫_ℂ‖ :=
        (summable_norm_inner_apply_of_mem_traceClass hA_mem b).sum_le_tsum _ fun _ _ ↦ norm_nonneg _
    _ ≤ A.nuclearENorm.toReal := tsum_norm_inner_apply_le_nuclearENorm hA_mem b

/-- **Summability of eigenvalues with algebraic multiplicity** for trace-class operators. -/
theorem summable_algMult_mul_norm {A : H →L[ℂ] H} (hA : A.nuclearENorm < ∞) :
    Summable (fun μ : ℂ ↦ (A.algMult μ : ℝ) * ‖μ‖) :=
  summable_of_sum_le (fun _ ↦ by positivity) (sum_algMult_mul_norm_le_nuclearENorm hA)

end WeylInequalities


end ContinuousLinearMap
