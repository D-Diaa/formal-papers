/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.ComplexCoercive.SolutionOperator
public import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Order.Northcott.Enumeration

/-!
# Complex Variational Eigenvalues, Sectorial Bounds, and `ℕ`-Indexed Spectral Sequences

Non-Hermitian sectorial localization of variational eigenvalues in the open right half-plane,
reciprocal eigenvalue equivalence with `formSolutionOperator`, and Hermitian compact coercive
Hilbert basis and `ℕ`-indexed monotone divergent spectral sequence theorems (dense-range,
range-closure, algebraic, and PDE-order forms).

## Main declarations

* `ContinuousLinearMap.IsSesqCoercive.re_pos_of_forall_apply_eq_smul_inner`,
  `ContinuousLinearMap.IsSesqCoercive.abs_im_le_of_forall_apply_eq_smul_inner`,
  `ContinuousLinearMap.IsSesqCoercive.le_re_of_forall_apply_eq_smul_inner`,
  `ContinuousLinearMap.IsSesqCoercive.eq_ofReal_re_of_forall_apply_eq_smul_inner`,
  `ContinuousLinearMap.IsSesqCoercive.hasEigenvalue_formSolutionOperator_iff`,
  `ContinuousLinearMap.IsSesqCoercive.hasEigenvalue_formSolutionOperator_ofReal_iff`,
  `ContinuousLinearMap.IsSesqCoercive.re_pos_of_mem_spectrum_formSolutionOperator_ne_zero`,
  `ContinuousLinearMap.IsSesqCoercive.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner`,
  `ContinuousLinearMap.IsSesqCoercive.exists_ne_zero_forall_apply_eq_smul_inner`: sectorial bounds,
  reciprocal correspondence, and attainment of the first variational eigenvalue.
* `ContinuousLinearMap.IsSesqCoercive`:
  `orthogonalComplement_iSup_eigenspaces_formSolutionOperator_eq_bot`,
  `exists_hilbertBasis_forall_apply_eq_smul_inner`,
  `exists_hilbertBasis_nat_forall_apply_eq_smul_inner`,
  `exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner`,
  `exists_hilbertBasis_nat_of_sesqLinear_reBound`,
  `exists_hilbertBasis_nat_of_hermitian_diagBound`,
  `exists_hilbertBasis_nat_of_pdeOrder`: Hilbert basis and `ℕ`-indexed monotone divergent spectral
  sequences.
-/

@[expose] public section

noncomputable section

open Filter Module.End Topology UniformSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap.IsSesqCoercive

section EigenvaluesBasic

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

/-- **Open right half-plane containment**: even without Hermitian symmetry, every variational
eigenvalue `κ : 𝕜` of a coercive sesquilinear form satisfies `0 < RCLike.re κ`. -/
theorem re_pos_of_forall_apply_eq_smul_inner (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) {κ : 𝕜}
    {u : V} (hu : u ≠ 0) (heq : ∀ v : V, B u v = κ * ⟪J u, J v⟫_𝕜) : 0 < RCLike.re κ := by
  have henergy := hB.re_apply_self_pos hu
  rw [heq u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal] at henergy
  exact pos_of_mul_pos_left henergy (sq_nonneg ‖J u‖)

/-- **Sectorial cone bound**: if `c * ‖w‖ ^ 2 ≤ RCLike.re (B w w)` with `0 < c`, then any
variational eigenvalue `κ : 𝕜` satisfies `|RCLike.im κ| ≤ (‖B‖ / c) * RCLike.re κ`. -/
theorem abs_im_le_of_forall_apply_eq_smul_inner (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ w : V, c * ‖w‖ ^ 2 ≤ RCLike.re (B w w)) {κ : 𝕜} {u : V}
    (hu : u ≠ 0) (heq : ∀ v : V, B u v = κ * ⟪J u, J v⟫_𝕜) :
    |RCLike.im κ| ≤ (‖B‖ / c) * RCLike.re κ := by
  have hnorm_Ju : 0 < ‖J u‖ ^ 2 := by
    have henergy := hB.re_apply_self_pos hu
    rw [heq u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal] at henergy
    exact pos_of_mul_pos_right henergy (hB.re_pos_of_forall_apply_eq_smul_inner J hu heq).le
  have him_le : |RCLike.im κ| * ‖J u‖ ^ 2 ≤ ‖B u u‖ := by
    have him : RCLike.im (B u u) = RCLike.im κ * ‖J u‖ ^ 2 := by
      rw [heq u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.im_mul_ofReal]
    rw [← abs_of_pos hnorm_Ju, ← abs_mul, ← him]
    exact RCLike.abs_im_le_norm (B u u)
  have hBuu_le : ‖B u u‖ ≤ ‖B‖ * ‖u‖ ^ 2 := by
    calc ‖B u u‖ ≤ ‖B u‖ * ‖u‖ := (B u).le_opNorm u
      _ ≤ (‖B‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg u)
      _ = ‖B‖ * ‖u‖ ^ 2 := by ring
  have hre_Buu : c * ‖u‖ ^ 2 ≤ RCLike.re κ * ‖J u‖ ^ 2 := by
    have h1 := hcoer u
    rwa [heq u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal] at h1
  have hmul : |RCLike.im κ| * ‖J u‖ ^ 2 ≤ ((‖B‖ / c) * RCLike.re κ) * ‖J u‖ ^ 2 := by
    calc |RCLike.im κ| * ‖J u‖ ^ 2 ≤ ‖B‖ * ‖u‖ ^ 2 := him_le.trans hBuu_le
      _ = (‖B‖ / c) * (c * ‖u‖ ^ 2) := by field_simp [hc.ne']
      _ ≤ (‖B‖ / c) * (RCLike.re κ * ‖J u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hre_Buu (div_nonneg (norm_nonneg B) hc.le)
      _ = ((‖B‖ / c) * RCLike.re κ) * ‖J u‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right hmul hnorm_Ju

/-- **Coercivity lower bound on variational eigenvalues**: if `C * ‖w‖ ^ 2 ≤ RCLike.re (B w w)`
and `J` is contractive, then every variational eigenvalue `κ : 𝕜` satisfies `C ≤ RCLike.re κ`. -/
theorem le_re_of_forall_apply_eq_smul_inner (hB : B.IsSesqCoercive) {J : V →L[𝕜] H} {C : ℝ}
    (hlower : ∀ w : V, C * ‖w‖ ^ 2 ≤ RCLike.re (B w w)) (hJ : ∀ w : V, ‖J w‖ ≤ ‖w‖)
    {κ : 𝕜} {u : V} (hu : u ≠ 0) (heq : ∀ v : V, B u v = κ * ⟪J u, J v⟫_𝕜) :
    C ≤ RCLike.re κ := by
  have hκ : 0 < RCLike.re κ := hB.re_pos_of_forall_apply_eq_smul_inner J hu heq
  have hself : RCLike.re (B u u) = RCLike.re κ * ‖J u‖ ^ 2 := by
    rw [heq u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal]
  have hJu : ‖J u‖ ^ 2 ≤ ‖u‖ ^ 2 := by have := hJ u; nlinarith [norm_nonneg (J u)]
  have hstep : RCLike.re κ * ‖J u‖ ^ 2 ≤ RCLike.re κ * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hJu hκ.le
  exact le_of_mul_le_mul_right (by linarith [hlower u]) (sq_pos_of_pos (norm_pos_iff.mpr hu))

/-- A variational eigenfunction has nonzero image in `H`. -/
theorem apply_ne_zero_of_forall_apply_eq_smul_inner (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    {κ : 𝕜} {u : V} (hu : u ≠ 0) (heq : ∀ v : V, B u v = κ * ⟪J u, J v⟫_𝕜) : J u ≠ 0 := by
  intro hzero
  have hpos := hB.re_apply_self_pos hu
  rw [heq u, hzero, inner_zero_left, mul_zero, map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Reality and positivity of Hermitian variational eigenvalues**: when `B` is Hermitian
(`∀ u v, B u v = starRingEnd 𝕜 (B v u)`), every variational eigenvalue `κ : 𝕜` is positive real. -/
theorem eq_ofReal_re_of_forall_apply_eq_smul_inner (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) {κ : 𝕜} {u : V} (hu : u ≠ 0)
    (heq : ∀ v : V, B u v = κ * ⟪J u, J v⟫_𝕜) :
    κ = (RCLike.re κ : 𝕜) ∧ 0 < RCLike.re κ := by
  have hpos := hB.re_pos_of_forall_apply_eq_smul_inner J hu heq
  have hnorm_sq : 0 < ‖J u‖ ^ 2 := by
    have henergy := hB.re_apply_self_pos hu
    rw [heq u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal] at henergy
    exact pos_of_mul_pos_right henergy hpos.le
  have hBuu_im : RCLike.im (B u u) = 0 := RCLike.conj_eq_iff_im.mp (hsymm u u).symm
  have hκ_im : RCLike.im κ * ‖J u‖ ^ 2 = 0 := by
    rwa [heq u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.im_mul_ofReal] at hBuu_im
  have him0 : RCLike.im κ = 0 := (mul_eq_zero.mp hκ_im).resolve_right hnorm_sq.ne'
  refine ⟨?_, hpos⟩
  have hre := RCLike.re_add_im κ
  rw [him0, RCLike.ofReal_zero, zero_mul, add_zero] at hre
  exact hre.symm

end EigenvaluesBasic

section EigenvaluesCorrespondence

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

/-- A variational eigenfunction for `κ` produces an eigenvector of `hB.formSolutionOperator J`
with eigenvalue `(starRingEnd 𝕜 κ)⁻¹` at `(starRingEnd 𝕜 κ) • J u`. -/
theorem hasEigenvector_formSolutionOperator (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) {κ : 𝕜}
    {u : V} (hu : u ≠ 0) (heq : ∀ v : V, B u v = κ * ⟪J u, J v⟫_𝕜) :
    HasEigenvector (hB.formSolutionOperator J : H →ₗ[𝕜] H) (starRingEnd 𝕜 κ)⁻¹
      ((starRingEnd 𝕜 κ) • J u) := by
  have hκ_re : RCLike.re κ ≠ 0 := (hB.re_pos_of_forall_apply_eq_smul_inner J hu heq).ne'
  have hκ : κ ≠ 0 := fun hz ↦ hκ_re (by rw [hz, map_zero])
  have hκ_conj : starRingEnd 𝕜 κ ≠ 0 := (map_ne_zero (starRingEnd 𝕜)).mpr hκ
  have hsol : u = hB.formSolutionMap J ((starRingEnd 𝕜 κ) • J u) :=
    hB.eq_formSolutionMap J fun v ↦ by
      rw [heq v, inner_smul_left, starRingEnd_self_apply]
  refine ⟨mem_eigenspace_iff.mpr ?_,
    smul_ne_zero hκ_conj (hB.apply_ne_zero_of_forall_apply_eq_smul_inner J hu heq)⟩
  rw [ContinuousLinearMap.coe_coe, formSolutionOperator_apply, ← hsol, smul_smul,
    inv_mul_cancel₀ hκ_conj, one_smul]

/-- An eigenvector of `hB.formSolutionOperator J` with nonzero eigenvalue `μ` produces a
variational eigenfunction with eigenvalue `(starRingEnd 𝕜 μ)⁻¹`. -/
theorem exists_forall_apply_eq_smul_inner (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) {μ : 𝕜}
    (hμ : μ ≠ 0) (h : HasEigenvalue (hB.formSolutionOperator J : H →ₗ[𝕜] H) μ) :
    ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = (starRingEnd 𝕜 μ)⁻¹ * ⟪J u, J v⟫_𝕜 := by
  obtain ⟨w, hw, hwne⟩ := h.exists_hasEigenvector
  have hSw : J (hB.formSolutionMap J w) = μ • w := by
    have := mem_eigenspace_iff.mp hw
    rwa [ContinuousLinearMap.coe_coe, formSolutionOperator_apply] at this
  refine ⟨hB.formSolutionMap J w, ?_, fun v ↦ ?_⟩
  · intro hzero
    rw [hzero, map_zero] at hSw
    rcases smul_eq_zero.mp hSw.symm with hz | hz <;> [exact hμ hz; exact hwne hz]
  · have hw_eq : w = μ⁻¹ • J (hB.formSolutionMap J w) := by
      rw [hSw, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    rw [hB.apply_formSolutionMap J w v]
    conv_lhs => rw [hw_eq]
    rw [inner_smul_left, map_inv₀]

/-- **Complex reciprocal eigenvalue equivalence**: for `κ ≠ 0`, `hB.formSolutionOperator J` has
eigenvalue `(starRingEnd 𝕜 κ)⁻¹` if and only if `κ` is a variational eigenvalue. -/
theorem hasEigenvalue_formSolutionOperator_iff (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) {κ : 𝕜}
    (hκ : κ ≠ 0) :
    HasEigenvalue (hB.formSolutionOperator J : H →ₗ[𝕜] H) (starRingEnd 𝕜 κ)⁻¹ ↔
      ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = κ * ⟪J u, J v⟫_𝕜 := by
  constructor
  · intro h
    obtain ⟨u, hu, heq⟩ :=
      hB.exists_forall_apply_eq_smul_inner J (inv_ne_zero ((map_ne_zero (starRingEnd 𝕜)).mpr hκ)) h
    refine ⟨u, hu, ?_⟩
    simpa only [map_inv₀, starRingEnd_self_apply, inv_inv] using heq
  · rintro ⟨u, hu, heq⟩
    exact hasEigenvalue_of_hasEigenvector (hasEigenvector_formSolutionOperator hB J hu heq)

/-- For real `κ ≠ 0`, `hB.formSolutionOperator J` has eigenvalue `(κ : 𝕜)⁻¹` iff `(κ : 𝕜)` is a
variational eigenvalue. -/
theorem hasEigenvalue_formSolutionOperator_ofReal_iff (hB : B.IsSesqCoercive) (J : V →L[𝕜] H)
    {κ : ℝ} (hκ : κ ≠ 0) :
    HasEigenvalue (hB.formSolutionOperator J : H →ₗ[𝕜] H) (κ : 𝕜)⁻¹ ↔
      ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = (κ : 𝕜) * ⟪J u, J v⟫_𝕜 := by
  have h := hB.hasEigenvalue_formSolutionOperator_iff J (κ := (κ : 𝕜))
    (RCLike.ofReal_ne_zero.mpr hκ)
  simpa only [RCLike.conj_ofReal] using h

end EigenvaluesCorrespondence

section SpectralTheorem

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {B : V →L⋆[𝕜] V →L[𝕜] 𝕜}

/-- When `H` is complete and `J` is compact, every nonzero element in
`spectrum 𝕜 (hB.formSolutionOperator J)` lies in the open right half-plane, even without Hermitian
symmetry. -/
theorem re_pos_of_mem_spectrum_formSolutionOperator_ne_zero [CompleteSpace H]
    (hB : B.IsSesqCoercive) {J : V →L[𝕜] H} (hJ : IsCompactOperator J) {μ : 𝕜} (hμ0 : μ ≠ 0)
    (hμ : μ ∈ spectrum 𝕜 (hB.formSolutionOperator J)) : 0 < RCLike.re μ := by
  have hcompact : IsCompactOperator (hB.formSolutionOperator J) :=
    hB.isCompactOperator_formSolutionOperator hJ
  have heig : HasEigenvalue (hB.formSolutionOperator J : H →ₗ[𝕜] H) μ :=
    (hcompact.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ
  obtain ⟨u, hu, heq⟩ := hB.exists_forall_apply_eq_smul_inner J hμ0 heig
  have hre_inv : 0 < RCLike.re (starRingEnd 𝕜 μ)⁻¹ :=
    hB.re_pos_of_forall_apply_eq_smul_inner J hu heq
  have hden : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hμ0)
  have hre_eq : RCLike.re (starRingEnd 𝕜 μ)⁻¹ = RCLike.re μ / ‖μ‖ ^ 2 := by
    rw [RCLike.inv_re, RCLike.conj_re, RCLike.normSq_eq_def', RCLike.norm_conj, div_eq_mul_inv]
  rw [hre_eq] at hre_inv
  exact pos_of_mul_pos_left hre_inv (inv_nonneg.mpr hden.le)

private theorem exists_ne_zero_forall_apply_eq_inv_norm_smul_inner_of_completeSpace
    [CompleteSpace H] (hB : B.IsSesqCoercive) {J : V →L[𝕜] H} (hJ : IsCompactOperator J)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) (hJne : J ≠ 0) :
    ∃ u : V, u ≠ 0 ∧
      ∀ v : V, B u v = ((‖hB.formSolutionOperator J‖⁻¹ : ℝ) : 𝕜) * ⟪J u, J v⟫_𝕜 := by
  obtain ⟨w, hw⟩ : ∃ w : V, J w ≠ 0 := by
    simpa only [zero_apply] using DFunLike.ne_iff.mp hJne
  have hH : Nontrivial H := nontrivial_of_ne (J w) 0 hw
  set S := hB.formSolutionOperator J with hS
  have hSne : S ≠ 0 := hS ▸ hB.formSolutionOperator_ne_zero hJne
  have hnorm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hSne
  have hcompact : IsCompactOperator S := hB.isCompactOperator_formSolutionOperator hJ
  have hsym : LinearMap.IsSymmetric (S : H →ₗ[𝕜] H) :=
    hB.isSymmetric_formSolutionOperator J hsymm
  have hnorm_or_neg : (‖S‖ : 𝕜) ∈ spectrum 𝕜 S ∨ -(‖S‖ : 𝕜) ∈ spectrum 𝕜 S := by
    simp_rw [spectrum, Set.mem_compl_iff]
    by_contra! h
    obtain ⟨d, _, hle⟩ := S.abs_rayleighQuotient_le_of_norm_mem_resolventSet
      (by simpa [RCLike.algebraMap_eq_ofReal] using h.1)
      (by simpa [RCLike.algebraMap_eq_ofReal] using h.2)
    have hsup := ciSup_le hle
    have heq := ContinuousLinearMap.norm_eq_iSup_rayleighQuotient S hsym
    linarith
  have hnorm_mem : (‖S‖ : 𝕜) ∈ spectrum 𝕜 S := hnorm_or_neg.resolve_right fun hneg ↦ by
    have hneg_eigen : HasEigenvalue (S : H →ₗ[𝕜] H) ((-(‖S‖) : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_neg]
      exact (hcompact.hasEigenvalue_iff_mem_spectrum
        (neg_ne_zero.mpr (RCLike.ofReal_ne_zero.mpr hnorm_pos.ne'))).mpr hneg
    have hnonneg : 0 ≤ -‖S‖ := eigenvalue_nonneg_of_nonneg hneg_eigen fun f ↦ by
      simpa [hS] using hB.re_inner_formSolutionOperator_self_nonneg J f
    linarith
  have hnorm_eigen : HasEigenvalue (S : H →ₗ[𝕜] H) (‖S‖ : 𝕜) :=
    (hcompact.hasEigenvalue_iff_mem_spectrum
      (RCLike.ofReal_ne_zero.mpr hnorm_pos.ne')).mpr hnorm_mem
  have hres := (hB.hasEigenvalue_formSolutionOperator_ofReal_iff J (inv_ne_zero hnorm_pos.ne')).mp
    (by simpa only [hS, RCLike.ofReal_inv, inv_inv] using hnorm_eigen)
  simpa only [← RCLike.ofReal_inv] using hres

/-- **Attainment of the first variational eigenvalue**: even when `H` is incomplete, for any
nonzero compact `J` and Hermitian coercive form `B`, `‖hB.formSolutionOperator J‖⁻¹` is a
variational eigenvalue. -/
theorem exists_ne_zero_forall_apply_eq_inv_norm_smul_inner (hB : B.IsSesqCoercive)
    {J : V →L[𝕜] H} (hJ : IsCompactOperator J)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) (hJne : J ≠ 0) :
    ∃ u : V, u ≠ 0 ∧
      ∀ v : V, B u v = ((‖hB.formSolutionOperator J‖⁻¹ : ℝ) : 𝕜) * ⟪J u, J v⟫_𝕜 := by
  have hJc : (Completion.toComplL : H →L[𝕜] Completion H).comp J ≠ 0 := by
    intro hz
    apply hJne
    ext v
    apply Completion.coe_injective
    simpa only [ContinuousLinearMap.comp_apply, Completion.coe_toComplL, zero_apply,
      Completion.coe_zero] using DFunLike.congr_fun hz v
  simpa only [norm_formSolutionOperator_toComplL, ContinuousLinearMap.comp_apply,
    Completion.coe_toComplL, Completion.inner_coe] using
    hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner_of_completeSpace
      (hJ.clm_comp (Completion.toComplL : H →L[𝕜] Completion H)) hsymm hJc

/-- **Existence of a variational eigenvalue**: for a Hermitian coercive sesquilinear form `B` and
nonzero compact `J`, there exists `κ > 0` with `u ≠ 0` solving `B u v = (κ : 𝕜) * ⟪J u, J v⟫_𝕜`. -/
theorem exists_ne_zero_forall_apply_eq_smul_inner (hB : B.IsSesqCoercive) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u))
    (hJne : J ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ u : V, u ≠ 0 ∧ ∀ v : V, B u v = (κ : 𝕜) * ⟪J u, J v⟫_𝕜 := by
  obtain ⟨u, hu, heq⟩ := hB.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ hsymm hJne
  exact ⟨_, inv_pos.mpr (norm_pos_iff.mpr (hB.formSolutionOperator_ne_zero hJne)), u, hu, heq⟩

/-- Eigenspaces of the solution operator at nonzero eigenvalues are finite dimensional. -/
theorem finiteDimensional_eigenspace_formSolutionOperator (hB : B.IsSesqCoercive) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) {μ : 𝕜} (hμ : μ ≠ 0) :
    FiniteDimensional 𝕜 (eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) μ) :=
  IsCompactOperator.finiteDimensional_eigenspace
    (hB.isCompactOperator_formSolutionOperator hJ) hμ

/-- Every eigenvector at a nonzero eigenvalue of the completed solution operator lifts to `H`. -/
theorem exists_mem_eigenspace_formSolutionOperator_of_mem_eigenspace_toComplL
    (hB : B.IsSesqCoercive) (J : V →L[𝕜] H) {μ : 𝕜} {w : Completion H} (hμ : μ ≠ 0)
    (hw : w ∈ eigenspace
      (hB.formSolutionOperator
        ((Completion.toComplL : H →L[𝕜] Completion H).comp J) :
          Completion H →ₗ[𝕜] Completion H) μ) :
    ∃ y ∈ eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) μ, (y : Completion H) = w := by
  let Jc : V →L[𝕜] Completion H := (Completion.toComplL : H →L[𝕜] Completion H).comp J
  have heq : hB.formSolutionOperator Jc w = μ • w := mem_eigenspace_iff.mp hw
  let y : H := μ⁻¹ • J (hB.formSolutionMap Jc w)
  have hy : (y : Completion H) = w := by
    have hfactor : (J (hB.formSolutionMap Jc w) : Completion H) =
        hB.formSolutionOperator Jc w := by
      simp only [formSolutionOperator_apply, Jc, ContinuousLinearMap.comp_apply,
        Completion.coe_toComplL]
    simp only [y, Completion.coe_smul, hfactor, heq, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  refine ⟨y, mem_eigenspace_iff.mpr ?_, hy⟩
  apply Completion.coe_injective
  simpa only [ContinuousLinearMap.coe_coe, ← formSolutionOperator_toComplL_apply, hy,
    Completion.coe_smul] using heq

/-- **Spectral theorem for the solution operator**: its eigenspaces have trivial orthogonal
complement in `H`, even when `H` is incomplete. -/
theorem orthogonalComplement_iSup_eigenspaces_formSolutionOperator_eq_bot (hB : B.IsSesqCoercive)
    {J : V →L[𝕜] H} (hJ : IsCompactOperator J)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) :
    (⨆ μ : 𝕜, eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) μ)ᗮ = ⊥ := by
  let Jc : V →L[𝕜] Completion H := (Completion.toComplL : H →L[𝕜] Completion H).comp J
  let Sc := hB.formSolutionOperator Jc
  have hsym := hB.isSymmetric_formSolutionOperator Jc hsymm
  have htotal := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (hB.isCompactOperator_formSolutionOperator
      (hJ.clm_comp (Completion.toComplL : H →L[𝕜] Completion H))) hsym
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  have hScx : Sc (x : Completion H) = 0 := by
    apply (Submodule.mem_bot 𝕜).mp
    rw [← htotal, ← Submodule.iInf_orthogonal]
    simp only [Submodule.mem_iInf, Submodule.mem_orthogonal']
    intro μ w hw
    have heq : Sc w = μ • w := mem_eigenspace_iff.mp hw
    have hinner : ⟪Sc (x : Completion H), w⟫_𝕜 = ⟪(x : Completion H), Sc w⟫_𝕜 := hsym _ _
    rw [hinner, heq, inner_smul_right]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp
    · obtain ⟨y, hy_eigen, hy⟩ :=
        hB.exists_mem_eigenspace_formSolutionOperator_of_mem_eigenspace_toComplL J hμ hw
      have hxy := (Submodule.mem_orthogonal' _ x).mp hx y (Submodule.mem_iSup_of_mem μ hy_eigen)
      rw [← hy, Completion.inner_coe, hxy, mul_zero]
  have hx_eigen : x ∈ eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) 0 := by
    apply mem_eigenspace_iff.mpr
    apply Completion.coe_injective
    simpa only [ContinuousLinearMap.coe_coe, Sc, Jc, formSolutionOperator_toComplL_apply,
      Completion.coe_smul, zero_smul, Completion.coe_zero] using hScx
  exact (Submodule.mem_bot 𝕜).mpr (inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal' _ x).mp hx x (Submodule.mem_iSup_of_mem 0 hx_eigen)))

/-- When the solution operator has trivial kernel, its nonzero eigenspaces have trivial
orthogonal complement. -/
theorem orthogonalComplement_iSup_eigenspaces_ne_zero_formSolutionOperator_eq_bot
    (hB : B.IsSesqCoercive) {J : V →L[𝕜] H} (hJ : IsCompactOperator J)
    (hzero : eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) 0 = ⊥)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) :
    (⨆ μ : 𝕜, ⨆ _ : μ ≠ 0,
      eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) μ)ᗮ = ⊥ := by
  refine le_bot_iff.mp ?_
  rw [← hB.orthogonalComplement_iSup_eigenspaces_formSolutionOperator_eq_bot hJ hsymm]
  refine Submodule.orthogonal_le (iSup_le fun μ ↦ ?_)
  rcases eq_or_ne μ 0 with rfl | hne
  · rw [hzero]; exact bot_le
  · exact le_iSup₂ (f := fun μ (_ : μ ≠ 0) ↦
      eigenspace (hB.formSolutionOperator J : H →ₗ[𝕜] H) μ) μ hne

/-- **Hilbert basis of variational eigenfunctions (arbitrary dimension)**: for a Hermitian coercive
sesquilinear form `B` on `V` and a compact dense-range map `J : V →L[𝕜] H` into a `𝕜`-Hilbert
space `H`, `H` admits an orthonormal basis `b` of `J`-images of eigenfunctions `u x` with
positive real eigenvalues `κ x > 0`, and `hB.formSolutionOperator J` expands diagonally. -/
theorem exists_hilbertBasis_forall_apply_eq_smul_inner [CompleteSpace H] (hB : B.IsSesqCoercive)
    {J : V →L[𝕜] H} (hJ : IsCompactOperator J) (hJdense : DenseRange J)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) :
    ∃ (s : Set H) (b : HilbertBasis s 𝕜 H) (κ : s → ℝ) (u : s → V),
      ⇑b = ((↑) : s → H) ∧ (∀ x : s, 0 < κ x) ∧ (∀ x : s, u x ≠ 0) ∧
      (∀ x : s, J (u x) = (x : H)) ∧
      (∀ (x : s) (v : V), B (u x) v = (κ x : 𝕜) * ⟪J (u x), J v⟫_𝕜) ∧
      ∀ h : H, HasSum (fun x : s ↦ ((κ x)⁻¹ : 𝕜) • b.repr h x • b x)
        (hB.formSolutionOperator J h) := by
  have hker : LinearMap.ker (hB.formSolutionOperator J : H →ₗ[𝕜] H) = ⊥ := by
    rw [← eigenspace_zero]; exact hB.eigenspace_formSolutionOperator_zero_eq_bot hJdense
  have hsym := hB.isSymmetric_formSolutionOperator J hsymm
  obtain ⟨s, b, ν, hb, hν, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (hB.isCompactOperator_formSolutionOperator hJ) hsym hker
  have hdiag : ∀ x : s, hB.formSolutionOperator J (b x) = ν x • b x := fun x ↦ by
    rw [hb]; simpa only [ContinuousLinearMap.coe_coe] using mem_eigenspace_iff.mp (hev x).1
  have hν_real : ∀ x : s, (RCLike.re (ν x) : 𝕜) = ν x := fun x ↦ by
    have hconj := hsym.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector (hev x))
    have hre := RCLike.re_add_im (ν x)
    rw [RCLike.conj_eq_iff_im.mp hconj, RCLike.ofReal_zero, zero_mul, add_zero] at hre
    exact hre
  have hSx : ∀ x : s, J (hB.formSolutionMap J (x : H)) = ν x • (x : H) := fun x ↦ by
    simpa only [ContinuousLinearMap.coe_coe, formSolutionOperator_apply] using
      mem_eigenspace_iff.mp (hev x).1
  have hJu : ∀ x : s, J ((ν x)⁻¹ • hB.formSolutionMap J (x : H)) = (x : H) := fun x ↦ by
    rw [map_smul, hSx, smul_smul, inv_mul_cancel₀ (hν x), one_smul]
  let κ : s → ℝ := fun x ↦ (RCLike.re (ν x))⁻¹
  have hκ_coe : ∀ x : s, (κ x : 𝕜) = (ν x)⁻¹ := fun x ↦ by
    dsimp [κ]; rw [RCLike.ofReal_inv, hν_real x]
  have hν_conj : ∀ x : s, starRingEnd 𝕜 (ν x)⁻¹ = (ν x)⁻¹ := fun x ↦ by
    rw [← hκ_coe x, RCLike.conj_ofReal]
  have heq : ∀ (x : s) (v : V), B ((ν x)⁻¹ • hB.formSolutionMap J (x : H)) v =
      (κ x : 𝕜) * ⟪J ((ν x)⁻¹ • hB.formSolutionMap J (x : H)), J v⟫_𝕜 := fun x v ↦ by
    rw [hJu, map_smulₛₗ, smul_apply, smul_eq_mul, hν_conj x, ← hκ_coe x, apply_formSolutionMap]
  have hune : ∀ x : s, (ν x)⁻¹ • hB.formSolutionMap J (x : H) ≠ 0 := by
    intro x hzero
    have h0 := hJu x
    rw [hzero, map_zero] at h0
    exact (hev x).2 h0.symm
  refine ⟨s, b, κ, fun x ↦ (ν x)⁻¹ • hB.formSolutionMap J (x : H), hb,
    fun x ↦ by simpa only [RCLike.ofReal_re] using
      hB.re_pos_of_forall_apply_eq_smul_inner J (hune x) (heq x),
    hune, hJu, heq, fun h ↦ ?_⟩
  refine ((hB.formSolutionOperator J).hasSum_smul_repr_of_apply_eq_smul b ν hdiag h).congr_fun
    fun x ↦ ?_
  rw [RCLike.ofReal_inv, hν_real x, inv_inv]

/-- **Dense-range `ℕ`-indexed monotone variational spectral sequence**: for a Hermitian coercive
sesquilinear form `B : V →L⋆[𝕜] V →L[𝕜] 𝕜` and a compact dense-range operator `J : V →L[𝕜] H`
into an infinite-dimensional `𝕜`-Hilbert space `H`, there exist an `ℕ`-indexed Hilbert basis
`basis` of `H`, positive nondecreasing divergent eigenvalues `eigval : ℕ → ℝ`, and eigenfunctions
`eigvec : ℕ → V` with `J (eigvec n) = basis n`, variational eigenvalue identity, and diagonal
`HasSum` expansion of `hB.formSolutionOperator J`. -/
theorem exists_hilbertBasis_nat_forall_apply_eq_smul_inner [CompleteSpace H]
    (hB : B.IsSesqCoercive) {J : V →L[𝕜] H} (hJ : IsCompactOperator J) (hdense : DenseRange J)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) (hinf : ¬ FiniteDimensional 𝕜 H) :
    ∃ (basis : HilbertBasis ℕ 𝕜 H) (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (v : V), B (eigvec n) v = (eigval n : 𝕜) * ⟪J (eigvec n), J v⟫_𝕜) ∧
      ∀ x : H, HasSum (fun n ↦ ((eigval n)⁻¹ : 𝕜) • basis.repr x n • basis n)
        (hB.formSolutionOperator J x) := by
  obtain ⟨s, b, κ, u, hb, hpos, _, hJu, heq, hsum⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJ hdense hsymm
  have hS (g : s) : hB.formSolutionOperator J (b g) = ((κ g)⁻¹ : 𝕜) • b g := by
    classical
    refine (hsum (b g)).unique ?_
    convert hasSum_single (f := fun g' ↦ ((κ g')⁻¹ : 𝕜) • b.repr (b g) g' • b g') g
      (fun g' hg' ↦ by simp [b.repr_self, hg']) using 1
    simp [b.repr_self]
  have hfin (R : ℝ) : {g : s | κ g ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact Set.finite_empty.subset fun g hg ↦ absurd ((hpos g).trans_le hg) hR.not_gt
    · refine (b.orthonormal.finite_setOf_le_norm_apply
        (hB.isCompactOperator_formSolutionOperator hJ) (inv_pos.2 hR)).subset
        fun g (hg : κ g ≤ R) ↦ ?_
      rw [Set.mem_ofPred_eq, hS, norm_smul, b.orthonormal.1 g, mul_one, ← RCLike.ofReal_inv,
        RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hpos g))]
      exact inv_anti₀ (hpos g) hg
  have hsInf : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have hft := Fintype.ofFinite s
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le κ hfin
  let basis : HilbertBasis ℕ 𝕜 H :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, b.dense_span])
  have hbasis (n : ℕ) : basis n = b (e n) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  have hrepr (x : H) (n : ℕ) : basis.repr x n = b.repr x (e n) := by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hbasis]
  refine ⟨basis, κ ∘ e, u ∘ e, fun n ↦ hpos (e n), he,
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective,
    fun n ↦ by rw [Function.comp_apply, hJu, hbasis, hb],
    fun n v ↦ heq (e n) v, fun x ↦ ?_⟩
  convert e.hasSum_iff.2 (hsum x) using 1
  funext n; simp only [Function.comp_apply, hrepr, hbasis]

/-- **Unconditional range-closure variational spectral sequence**: without dense range of `J`,
whenever `M := (LinearMap.range (J : V →ₗ[𝕜] H)).topologicalClosure` is infinite-dimensional,
variational eigenfunctions exist whose `J`-images form an `ℕ`-indexed Hilbert basis of `M`. -/
theorem exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner [CompleteSpace H]
    (hB : B.IsSesqCoercive) {J : V →L[𝕜] H} (hJ : IsCompactOperator J)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u))
    (hinf : ¬ FiniteDimensional 𝕜 (LinearMap.range (J : V →ₗ[𝕜] H)).topologicalClosure) :
    ∃ (basis : HilbertBasis ℕ 𝕜 (LinearMap.range (J : V →ₗ[𝕜] H)).topologicalClosure)
      (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = (basis n : H)) ∧
      ∀ (n : ℕ) (v : V), B (eigvec n) v = (eigval n : 𝕜) * ⟪J (eigvec n), J v⟫_𝕜 := by
  let M : Submodule 𝕜 H := (LinearMap.range (J : V →ₗ[𝕜] H)).topologicalClosure
  have hMclosed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have hMcomp : CompleteSpace M := hMclosed.completeSpace_coe
  let J_M : V →L[𝕜] M :=
    J.codRestrict M fun v ↦
      Submodule.le_topologicalClosure (LinearMap.range (J : V →ₗ[𝕜] H)) ⟨v, rfl⟩
  have hJM_compact : IsCompactOperator J_M :=
    hJ.codRestrict
      (fun v ↦ Submodule.le_topologicalClosure (LinearMap.range (J : V →ₗ[𝕜] H)) ⟨v, rfl⟩)
      hMclosed
  have hJM_dense : DenseRange J_M := by
    intro ⟨y, hy⟩
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
    have himg : ((↑) : M → H) '' Set.range J_M = (LinearMap.range (J : V →ₗ[𝕜] H) : Set H) := by
      ext z; simp [J_M]
    change y ∈ closure (((↑) : M → H) '' Set.range J_M)
    rw [himg]; exact hy
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, -⟩ :=
    hB.exists_hilbertBasis_nat_forall_apply_eq_smul_inner hJM_compact hJM_dense hsymm hinf
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend,
    fun n ↦ congrArg Subtype.val (hJeq n),
    fun n v ↦ by simpa [J_M, Submodule.coe_inner] using heig n v⟩

/-- **Algebraic one-sided real-part bounded variational spectral sequence** for
`B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜`. -/
theorem exists_hilbertBasis_nat_of_sesqLinear_reBound [CompleteSpace H]
    (B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜) {c₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hbound : ∀ u v : V, RCLike.re (B u v) ≤ c₀ * ‖u‖ * ‖v‖)
    (hcoerc : ∀ u : V, γ₀ * ‖u‖ ^ 2 ≤ RCLike.re (B u u))
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional 𝕜 H) :
    ∃ (basis : HilbertBasis ℕ 𝕜 H) (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = basis n) ∧
      ∀ (n : ℕ) (v : V), B (eigvec n) v = (eigval n : 𝕜) * ⟪J (eigvec n), J v⟫_𝕜 := by
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, -⟩ :=
    (isSesqCoercive_mkContinuousOfReBound B hbound hγ₀
      hcoerc).exists_hilbertBasis_nat_forall_apply_eq_smul_inner hJ hdense hsymm hinf
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig⟩

/-- **Algebraic Hermitian diagonal-bounded variational spectral sequence** for
`B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜` satisfying `γ₀ * ‖u‖ ^ 2 ≤ RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2`. -/
theorem exists_hilbertBasis_nat_of_hermitian_diagBound [CompleteSpace H]
    (B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜) {c₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hc₀ : 0 ≤ c₀)
    (hcoerc : ∀ u : V, γ₀ * ‖u‖ ^ 2 ≤ RCLike.re (B u u))
    (hdiag : ∀ u : V, RCLike.re (B u u) ≤ c₀ * ‖u‖ ^ 2)
    (hsymm : ∀ u v : V, B u v = starRingEnd 𝕜 (B v u)) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional 𝕜 H) :
    ∃ (basis : HilbertBasis ℕ 𝕜 H) (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = basis n) ∧
      ∀ (n : ℕ) (v : V), B (eigvec n) v = (eigval n : 𝕜) * ⟪J (eigvec n), J v⟫_𝕜 := by
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, -⟩ :=
    (isSesqCoercive_mkContinuousOfHermitianDiagBound B hsymm hγ₀ hc₀ hcoerc
      hdiag).exists_hilbertBasis_nat_forall_apply_eq_smul_inner hJ hdense hsymm hinf
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig⟩

/-- **Physics/PDE-order `ℕ`-indexed variational spectral sequence** for Hermitian coercive
`A : V →L[𝕜] V →L⋆[𝕜] 𝕜` (`A (eigvec n) v = (eigval n : 𝕜) * ⟪J v, J (eigvec n)⟫_𝕜`). -/
theorem exists_hilbertBasis_nat_of_pdeOrder [CompleteSpace H] (A : V →L[𝕜] V →L⋆[𝕜] 𝕜)
    {c : ℝ} (hc : 0 < c) (hcoer : ∀ w : V, c * ‖w‖ ^ 2 ≤ RCLike.re (A w w))
    (hsymm : ∀ u v : V, A u v = starRingEnd 𝕜 (A v u)) {J : V →L[𝕜] H}
    (hJ : IsCompactOperator J) (hdense : DenseRange J) (hinf : ¬ FiniteDimensional 𝕜 H) :
    ∃ (basis : HilbertBasis ℕ 𝕜 H) (eigval : ℕ → ℝ) (eigvec : ℕ → V),
      (∀ n, 0 < eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, J (eigvec n) = basis n) ∧
      ∀ (n : ℕ) (v : V), A (eigvec n) v = (eigval n : 𝕜) * ⟪J v, J (eigvec n)⟫_𝕜 := by
  have hB : A.flip.IsSesqCoercive :=
    ⟨c, hc, fun w ↦ by rw [ContinuousLinearMap.flip_apply]; exact hcoer w⟩
  have hsymm' : ∀ u v : V, A.flip u v = starRingEnd 𝕜 (A.flip v u) := fun u v ↦ by
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, hsymm v u]
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, heig, -⟩ :=
    hB.exists_hilbertBasis_nat_forall_apply_eq_smul_inner hJ hdense hsymm' hinf
  refine ⟨basis, eigval, eigvec, hpos, hmono, htend, hJeq, fun n v ↦ ?_⟩
  have h1 := congrArg (starRingEnd 𝕜) (heig n v)
  rw [ContinuousLinearMap.flip_apply, ← hsymm (eigvec n) v, map_mul, RCLike.conj_ofReal,
    inner_conj_symm] at h1
  exact h1

end SpectralTheorem

end ContinuousLinearMap.IsSesqCoercive
