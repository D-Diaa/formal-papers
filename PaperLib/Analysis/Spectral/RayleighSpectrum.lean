/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Spectrum
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
public import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum

import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Rayleigh-Quotient Extremal Characterization of Self-Adjoint Spectra

For a bounded self-adjoint operator `A : E →L[𝕜] E` on a complete Hilbert space `E` over
`RCLike 𝕜`, the real spectrum `spectrum ℝ A` (with respect to `ContinuousLinearMap.realAlgebra`)
is compact, and nonempty whenever `E` is nontrivial. Its infimum and supremum coincide with the
infimum and supremum of the Rayleigh quotient `A.rayleighQuotient` on the unit sphere (and on
`E \ {0}`), yielding the sharp quadratic-form envelope
`sInf (spectrum ℝ A) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 ≤ sSup (spectrum ℝ A) * ‖x‖ ^ 2`.

At the spectral endpoints, a nonzero vector attains the global minimum (respectively maximum) of
the Rayleigh quotient if and only if it is an eigenvector for `sInf (spectrum ℝ A)` (respectively
`sSup (spectrum ℝ A)`), so the bottom (respectively top) of the spectrum is an eigenvalue if and
only if the Rayleigh quotient attains its infimum (respectively supremum) on the unit sphere. When
`0 < sInf (spectrum ℝ A)`, the dual quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}` is
bounded in norm by `(sInf (spectrum ℝ A))⁻¹` from above and `(sSup (spectrum ℝ A))⁻¹` from below,
with equality attained precisely on the corresponding extremal eigenspaces.

## Main declarations

* `ContinuousLinearMap.isCompact_spectrum_real_of_isSelfAdjoint` and
  `ContinuousLinearMap.spectrum_real_nonempty_of_isSelfAdjoint`: compactness and nonemptiness
  (for nontrivial `E`) of `spectrum ℝ A` via realification and complexification.
* `ContinuousLinearMap.sInf_spectrum_real_mul_norm_sq_le` and
  `ContinuousLinearMap.le_sSup_spectrum_real_mul_norm_sq`: tight quadratic-form spectral bounds.
* `ContinuousLinearMap.sInf_spectrum_real_eq_iInf_rayleigh_sphere`,
  `ContinuousLinearMap.sInf_spectrum_real_eq_iInf_rayleigh`,
  `ContinuousLinearMap.sSup_spectrum_real_eq_iSup_rayleigh_sphere`, and
  `ContinuousLinearMap.sSup_spectrum_real_eq_iSup_rayleigh`: variational characterization of the
  spectral endpoints via the Rayleigh quotient on the unit sphere and on `E \ {0}`.
* `ContinuousLinearMap.hasEigenvalue_sInf_spectrum_iff_exists_isMinOn_sphere`,
  `ContinuousLinearMap.mem_eigenspace_sInf_spectrum_iff_isMinOn`,
  `ContinuousLinearMap.hasEigenvalue_sSup_spectrum_iff_exists_isMaxOn_sphere`, and
  `ContinuousLinearMap.mem_eigenspace_sSup_spectrum_iff_isMaxOn`: characterization of eigenvalues
  and eigenvectors at the spectral endpoints via Rayleigh-quotient extrema.
* `ContinuousLinearMap.norm_sq_le_inv_sInf_spectrum_of_re_inner_eq_one`,
  `ContinuousLinearMap.norm_sq_eq_inv_sInf_spectrum_iff_mem_eigenspace`,
  `ContinuousLinearMap.inv_sSup_spectrum_le_norm_sq_of_re_inner_eq_one`, and
  `ContinuousLinearMap.norm_sq_eq_inv_sSup_spectrum_iff_mem_eigenspace`: dual quadratic-level-set
  bounds and eigenvector rigidity when `0 < sInf (spectrum ℝ A)`.
* `RayleighSpectrum.harmonicShiftOp`: positive diagonal operator on `lp (fun _ : ℕ ↦ ℝ) 2`
  with spectrum `{1} ∪ {1 + 1 / (n + 1) | n : ℕ}`, attaining `sSup = 2` as an eigenvalue at `e₀`
  while failing to attain `sInf = 1` on the unit sphere or as an eigenvalue.
-/

open scoped InnerProductSpace NNReal Pointwise
open Metric Module.End

namespace ContinuousLinearMap

private lemma realAlgebra_complex_eq_algebra (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    (ContinuousLinearMap.realAlgebra (𝕜 := ℂ) (E := H)) = ContinuousLinearMap.algebra :=
  Algebra.algebra_ext _ _ fun r ↦ by
    rw [@IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) _ _ _ _ _
      ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower r,
      ← IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H) r]

section General

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma re_inner_self_of_mem_eigenspace {A : E →L[𝕜] E} {μ : ℝ} {x : E}
    (hx : x ∈ eigenspace (A : E →ₗ[𝕜] E) (μ : 𝕜)) :
    RCLike.re ⟪A x, x⟫_𝕜 = μ * ‖x‖ ^ 2 := by
  have hAx : A x = (μ : 𝕜) • x := mem_eigenspace_iff.mp hx
  rw [hAx, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

private lemma rayleighQuotient_of_mem_eigenspace {A : E →L[𝕜] E} {μ : ℝ} {x : E} (hx0 : x ≠ 0)
    (hx : x ∈ eigenspace (A : E →ₗ[𝕜] E) (μ : 𝕜)) :
    A.rayleighQuotient x = μ := by
  rw [rayleighQuotient, reApplyInnerSelf_apply, re_inner_self_of_mem_eigenspace hx,
    mul_div_cancel_right₀ _ (by positivity)]

private lemma bddBelow_rayleighQuotient_ne_zero (A : E →L[𝕜] E) :
    BddBelow (Set.range fun x : {x : E // x ≠ 0} ↦ A.rayleighQuotient x) :=
  ⟨-‖A‖, by rintro _ ⟨x, rfl⟩; exact neg_le_of_abs_le (A.rayleighQuotient_le_norm x)⟩

variable [CompleteSpace E]

private lemma isSelfAdjoint_algebraMap (r : ℝ) :
    IsSelfAdjoint (algebraMap ℝ (E →L[𝕜] E) r) := by
  rw [isSelfAdjoint_iff_isSymmetric]
  intro x y
  rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul 𝕜,
    RCLike.algebraMap_eq_ofReal]
  simp only [coe_coe, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
  rfl

/-! ### Compactness and nonemptiness of the real spectrum -/

/-- The real spectrum of a bounded self-adjoint operator on a complete Hilbert space over
`RCLike 𝕜` is compact. -/
public theorem isCompact_spectrum_real_of_isSelfAdjoint (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    IsCompact (spectrum ℝ A) := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  rw [← spectrum_restrictScalars A,
    ← spectrum_complexifyL2 (isSelfAdjoint_restrictScalars_iff.2 hA)]
  have hc := ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ)
    (A.restrictScalars ℝ).complexifyL2
  rwa [realAlgebra_complex_eq_algebra] at hc

/-- The real spectrum of a bounded self-adjoint operator on a nontrivial complete Hilbert space
over `RCLike 𝕜` is nonempty. -/
public theorem spectrum_real_nonempty_of_isSelfAdjoint [Nontrivial E] (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) : (spectrum ℝ A).Nonempty := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  have hA_real : IsSelfAdjoint (A.restrictScalars ℝ) := isSelfAdjoint_restrictScalars_iff.2 hA
  have hA_complex : IsSelfAdjoint (A.restrictScalars ℝ).complexifyL2 :=
    isSelfAdjoint_complexifyL2_iff.2 hA_real
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  have hnt : Nontrivial (WithLp 2 (TauCeti.Complexification E)) :=
    ⟨⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal x₀), 0, fun h ↦
      hx₀ (by simpa using congrArg (fun z ↦ z.ofLp.re) h)⟩⟩
  obtain ⟨z, hz⟩ := spectrum.nonempty (A.restrictScalars ℝ).complexifyL2
  refine ⟨z.re, ?_⟩
  rw [← spectrum_restrictScalars A, ← spectrum_complexifyL2 hA_real,
    ← realAlgebra_complex_eq_algebra (WithLp 2 (TauCeti.Complexification E))]
  have hz_eq : ((z.re : ℝ) : ℂ) = z := (hA_complex.mem_spectrum_eq_re hz).symm
  rw [spectrum.mem_iff] at hz ⊢
  have halg : algebraMap ℝ
      (WithLp 2 (TauCeti.Complexification E) →L[ℂ] WithLp 2 (TauCeti.Complexification E)) z.re =
      algebraMap ℂ
        (WithLp 2 (TauCeti.Complexification E) →L[ℂ] WithLp 2 (TauCeti.Complexification E)) z := by
    rw [IsScalarTower.algebraMap_apply ℝ ℂ
      (WithLp 2 (TauCeti.Complexification E) →L[ℂ] WithLp 2 (TauCeti.Complexification E)),
      Complex.coe_algebraMap, hz_eq]
  rwa [halg]

/-- The real spectrum of a bounded self-adjoint operator on a complete Hilbert space is closed. -/
theorem isClosed_spectrum_real_of_isSelfAdjoint (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    IsClosed (spectrum ℝ A) :=
  (A.isCompact_spectrum_real_of_isSelfAdjoint hA).isClosed

/-- The real spectrum of a bounded self-adjoint operator on a complete Hilbert space is bounded
below. -/
theorem bddBelow_spectrum_real_of_isSelfAdjoint (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    BddBelow (spectrum ℝ A) :=
  (A.isCompact_spectrum_real_of_isSelfAdjoint hA).bddBelow

/-- The real spectrum of a bounded self-adjoint operator on a complete Hilbert space is bounded
above. -/
theorem bddAbove_spectrum_real_of_isSelfAdjoint (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    BddAbove (spectrum ℝ A) :=
  (A.isCompact_spectrum_real_of_isSelfAdjoint hA).bddAbove

/-- For a bounded self-adjoint operator on a nontrivial complete Hilbert space, the infimum of its
real spectrum belongs to the spectrum. -/
theorem sInf_spectrum_real_mem_of_isSelfAdjoint [Nontrivial E] (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) : sInf (spectrum ℝ A) ∈ spectrum ℝ A :=
  (A.isClosed_spectrum_real_of_isSelfAdjoint hA).csInf_mem
    (A.spectrum_real_nonempty_of_isSelfAdjoint hA)
    (A.bddBelow_spectrum_real_of_isSelfAdjoint hA)

/-- For a bounded self-adjoint operator on a nontrivial complete Hilbert space, the supremum of its
real spectrum belongs to the spectrum. -/
theorem sSup_spectrum_real_mem_of_isSelfAdjoint [Nontrivial E] (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) : sSup (spectrum ℝ A) ∈ spectrum ℝ A :=
  (A.isClosed_spectrum_real_of_isSelfAdjoint hA).csSup_mem
    (A.spectrum_real_nonempty_of_isSelfAdjoint hA)
    (A.bddAbove_spectrum_real_of_isSelfAdjoint hA)

/-- For a bounded self-adjoint operator on a nontrivial complete Hilbert space,
`sInf (spectrum ℝ A) ≤ sSup (spectrum ℝ A)`. -/
theorem sInf_spectrum_real_le_sSup_spectrum_real [Nontrivial E] (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) : sInf (spectrum ℝ A) ≤ sSup (spectrum ℝ A) :=
  csInf_le_csSup (A.spectrum_real_nonempty_of_isSelfAdjoint hA)
    (A.bddBelow_spectrum_real_of_isSelfAdjoint hA)
    (A.bddAbove_spectrum_real_of_isSelfAdjoint hA)

/-! ### Quadratic-form bounds from spectral endpoints -/

/-- Lower quadratic-form bound by the infimum of the real spectrum:
`sInf (spectrum ℝ A) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜`. -/
theorem sInf_spectrum_real_mul_norm_sq_le (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) (x : E) :
    sInf (spectrum ℝ A) * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 :=
  le_re_inner_of_spectrum_subset_Ici A hA
    (fun _ hr ↦ csInf_le (A.bddBelow_spectrum_real_of_isSelfAdjoint hA) hr) x

/-- Upper quadratic-form bound by the supremum of the real spectrum:
`RCLike.re ⟪A x, x⟫_𝕜 ≤ sSup (spectrum ℝ A) * ‖x‖ ^ 2`. -/
theorem le_sSup_spectrum_real_mul_norm_sq (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) (x : E) :
    RCLike.re ⟪A x, x⟫_𝕜 ≤ sSup (spectrum ℝ A) * ‖x‖ ^ 2 :=
  re_inner_le_of_spectrum_subset_Iic A hA
    (fun _ hr ↦ le_csSup (A.bddAbove_spectrum_real_of_isSelfAdjoint hA) hr) x

/-- For every nonzero vector `x`, the Rayleigh quotient of a self-adjoint operator is bounded
below by `sInf (spectrum ℝ A)`. -/
theorem sInf_spectrum_real_le_rayleighQuotient (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ≠ 0) : sInf (spectrum ℝ A) ≤ A.rayleighQuotient x :=
  (le_div_iff₀ (by positivity)).2 (A.sInf_spectrum_real_mul_norm_sq_le hA x)

/-- For every nonzero vector `x`, the Rayleigh quotient of a self-adjoint operator is bounded
above by `sSup (spectrum ℝ A)`. -/
theorem rayleighQuotient_le_sSup_spectrum_real (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ≠ 0) : A.rayleighQuotient x ≤ sSup (spectrum ℝ A) :=
  (div_le_iff₀ (by positivity)).2 (A.le_sSup_spectrum_real_mul_norm_sq hA x)

/-! ### Rayleigh-quotient characterization of spectral endpoints -/

/-- The infimum of the real spectrum of a bounded self-adjoint operator equals the infimum of its
Rayleigh quotient over the unit sphere. -/
theorem sInf_spectrum_real_eq_iInf_rayleigh_sphere (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    sInf (spectrum ℝ A) = ⨅ x : sphere (0 : E) 1, A.rayleighQuotient x := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hsub_op : Subsingleton (E →L[𝕜] E) := ⟨fun f g ↦ ext fun x ↦ Subsingleton.elim _ _⟩
    have hspec : spectrum ℝ A = ∅ := by
      ext μ
      simp only [spectrum.mem_iff, Set.mem_empty_iff_false, iff_false, not_not]
      rw [Subsingleton.elim (algebraMap ℝ (E →L[𝕜] E) μ - A) 1]
      exact isUnit_one
    have hempty : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun ⟨x, hx⟩ ↦ by simpa [Subsingleton.elim x 0] using mem_sphere_zero_iff_norm.mp hx⟩
    rw [hspec, Real.sInf_empty, iInf_of_isEmpty, Real.sInf_empty]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hsph : Nonempty (sphere (0 : E) 1) :=
      ⟨⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, mem_sphere_zero_iff_norm.mpr
        (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩⟩
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun x ↦ A.sInf_spectrum_real_le_rayleighQuotient hA
        (ne_zero_of_mem_sphere one_ne_zero x)
    · set r : ℝ := ⨅ x : sphere (0 : E) 1, A.rayleighQuotient x
      have hr_mul : ∀ y : E, r * ‖y‖ ^ 2 ≤ RCLike.re ⟪A y, y⟫_𝕜 := by
        intro y
        by_cases hy : y = 0
        · simp [hy]
        · have hr_eq : r = ⨅ x : {x : E // x ≠ 0}, A.rayleighQuotient x :=
            (A.iInf_rayleigh_eq_iInf_rayleigh_sphere one_pos).symm
          have hr_le : r ≤ A.rayleighQuotient y := by
            rw [hr_eq]
            exact ciInf_le (A.bddBelow_rayleighQuotient_ne_zero) ⟨y, hy⟩
          exact (le_div_iff₀ (by positivity)).1 hr_le
      set B : E →L[𝕜] E := A - algebraMap ℝ (E →L[𝕜] E) r
      have hB_pos : B.IsPositive := by
        refine ⟨(hA.sub (isSelfAdjoint_algebraMap r)).isSymmetric, fun y ↦ ?_⟩
        simp only [B, reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
          re_inner_algebraMap_apply]
        linarith [hr_mul y]
      have hB_nonneg : 0 ≤ B := ContinuousLinearMap.le_def.mpr (by simpa using hB_pos)
      refine le_csInf (A.spectrum_real_nonempty_of_isSelfAdjoint hA) fun μ hμ ↦ ?_
      have hμr : μ - r ∈ spectrum ℝ B := by
        rw [spectrum.mem_iff] at hμ ⊢
        have heq : algebraMap ℝ (E →L[𝕜] E) (μ - r) - B = algebraMap ℝ (E →L[𝕜] E) μ - A := by
          simp only [B, map_sub]
          abel
        rwa [heq]
      linarith [spectrum_nonneg_of_nonneg hB_nonneg hμr]

/-- The infimum of the real spectrum of a bounded self-adjoint operator equals the infimum of its
Rayleigh quotient over nonzero vectors. -/
theorem sInf_spectrum_real_eq_iInf_rayleigh (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    sInf (spectrum ℝ A) = ⨅ x : { x : E // x ≠ 0 }, A.rayleighQuotient x :=
  (A.sInf_spectrum_real_eq_iInf_rayleigh_sphere hA).trans
    (A.iInf_rayleigh_eq_iInf_rayleigh_sphere one_pos).symm

/-- The supremum of the real spectrum of a bounded self-adjoint operator equals the supremum of its
Rayleigh quotient over the unit sphere. -/
theorem sSup_spectrum_real_eq_iSup_rayleigh_sphere (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    sSup (spectrum ℝ A) = ⨆ x : sphere (0 : E) 1, A.rayleighQuotient x := by
  have h := (-A).sInf_spectrum_real_eq_iInf_rayleigh_sphere hA.neg
  have hneg_sp : spectrum ℝ (-A) = -spectrum ℝ A := (spectrum.neg_eq A).symm
  have hrange : (Set.range fun x : sphere (0 : E) 1 ↦ (-A).rayleighQuotient x) =
      -Set.range (fun x : sphere (0 : E) 1 ↦ A.rayleighQuotient x) := by
    ext y
    simp only [Set.mem_range, Subtype.exists, mem_sphere_zero_iff_norm, Set.mem_neg,
      rayleighQuotient_neg_apply]
    refine exists_congr fun a ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, neg_eq_iff_eq_neg.mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, neg_eq_iff_eq_neg.mpr h2⟩⟩
  rw [hneg_sp, Real.sInf_neg, iInf, hrange, Real.sInf_neg] at h
  change -sSup (spectrum ℝ A) = -⨆ x : sphere (0 : E) 1, A.rayleighQuotient x at h
  linarith

/-- The supremum of the real spectrum of a bounded self-adjoint operator equals the supremum of its
Rayleigh quotient over nonzero vectors. -/
theorem sSup_spectrum_real_eq_iSup_rayleigh (A : E →L[𝕜] E) (hA : IsSelfAdjoint A) :
    sSup (spectrum ℝ A) = ⨆ x : { x : E // x ≠ 0 }, A.rayleighQuotient x :=
  (A.sSup_spectrum_real_eq_iSup_rayleigh_sphere hA).trans
    (A.iSup_rayleigh_eq_iSup_rayleigh_sphere one_pos).symm

/-! ### Eigenvector and eigenvalue characterization at spectral endpoints -/

/-- A nonzero vector `x` belongs to the eigenspace of `A` for `sInf (spectrum ℝ A)` if and only
if `x` minimizes `A.rayleighQuotient` on `E \ {0}`. -/
theorem mem_eigenspace_sInf_spectrum_iff_isMinOn (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ≠ 0) :
    x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) ↔
      IsMinOn A.rayleighQuotient {y : E | y ≠ 0} x := by
  refine ⟨fun hx_eig y hy ↦ ?_, fun hmin ↦ ?_⟩
  · rw [rayleighQuotient_of_mem_eigenspace hx hx_eig]
    exact A.sInf_spectrum_real_le_rayleighQuotient hA hy
  · have hmin_sph : IsMinOn A.reApplyInnerSelf (sphere (0 : E) ‖x‖) x := by
      intro y hy
      have hy_norm : ‖y‖ = ‖x‖ := mem_sphere_zero_iff_norm.mp hy
      have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (hy_norm ▸ norm_ne_zero_iff.mpr hx)
      have hq : A.rayleighQuotient x ≤ A.rayleighQuotient y := hmin hy_ne
      simp only [rayleighQuotient, hy_norm] at hq
      exact (div_le_div_iff_of_pos_right (by positivity)).1 hq
    have heig := (hA.hasEigenvector_of_isMinOn hx hmin_sph).1
    rwa [← A.sInf_spectrum_real_eq_iInf_rayleigh hA] at heig

/-- A unit vector `x ∈ sphere 0 1` belongs to the eigenspace of `A` for `sInf (spectrum ℝ A)` if
and only if `x` minimizes `A.rayleighQuotient` on the unit sphere. -/
theorem mem_eigenspace_sInf_spectrum_iff_isMinOn_sphere (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ∈ sphere (0 : E) 1) :
    x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) ↔
      IsMinOn A.rayleighQuotient (sphere (0 : E) 1) x := by
  have hx_ne : x ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  refine ⟨fun hx_eig y hy ↦ ?_, fun hmin ↦ ?_⟩
  · rw [rayleighQuotient_of_mem_eigenspace hx_ne hx_eig]
    exact A.sInf_spectrum_real_le_rayleighQuotient hA (ne_zero_of_mem_sphere one_ne_zero ⟨y, hy⟩)
  · have hmin_sph : IsMinOn A.reApplyInnerSelf (sphere (0 : E) ‖x‖) x := by
      intro y hy
      have hy1 : y ∈ sphere (0 : E) 1 := by simpa [hx_norm] using hy
      have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy1
      have hq : A.rayleighQuotient x ≤ A.rayleighQuotient y := hmin hy1
      simpa [rayleighQuotient, hx_norm, hy_norm] using hq
    have heig := (hA.hasEigenvector_of_isMinOn hx_ne hmin_sph).1
    rwa [← A.sInf_spectrum_real_eq_iInf_rayleigh hA] at heig

/-- The bottom of the real spectrum `sInf (spectrum ℝ A)` is an eigenvalue of `A` if and only if
`A.rayleighQuotient` attains its minimum on the unit sphere. -/
theorem hasEigenvalue_sInf_spectrum_iff_exists_isMinOn_sphere (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) :
    HasEigenvalue (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) ↔
      ∃ x ∈ sphere (0 : E) 1, IsMinOn A.rayleighQuotient (sphere (0 : E) 1) x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hmin⟩ ↦ ?_⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := h.exists_hasEigenvector
    set u : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hu_sph : u ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr
      (by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])
    have hu_eig : u ∈ eigenspace (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) :=
      Submodule.smul_mem _ ((‖v‖⁻¹ : ℝ) : 𝕜) hv_eig
    exact ⟨u, hu_sph, (A.mem_eigenspace_sInf_spectrum_iff_isMinOn_sphere hA hu_sph).1 hu_eig⟩
  · exact hasEigenvalue_of_hasEigenvector
      ⟨(A.mem_eigenspace_sInf_spectrum_iff_isMinOn_sphere hA hx).2 hmin,
        ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩⟩

/-- The bottom of the real spectrum `sInf (spectrum ℝ A)` is an eigenvalue of `A` if and only if
`A.rayleighQuotient` attains its minimum on `E \ {0}`. -/
theorem hasEigenvalue_sInf_spectrum_iff_exists_isMinOn (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) :
    HasEigenvalue (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) ↔
      ∃ x ≠ 0, IsMinOn A.rayleighQuotient {y : E | y ≠ 0} x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hmin⟩ ↦ ?_⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := h.exists_hasEigenvector
    exact ⟨v, hv_ne, (A.mem_eigenspace_sInf_spectrum_iff_isMinOn hA hv_ne).1 hv_eig⟩
  · exact hasEigenvalue_of_hasEigenvector
      ⟨(A.mem_eigenspace_sInf_spectrum_iff_isMinOn hA hx).2 hmin, hx⟩

/-- A nonzero vector `x` belongs to the eigenspace of `A` for `sSup (spectrum ℝ A)` if and only
if `x` maximizes `A.rayleighQuotient` on `E \ {0}`. -/
theorem mem_eigenspace_sSup_spectrum_iff_isMaxOn (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ≠ 0) :
    x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) ↔
      IsMaxOn A.rayleighQuotient {y : E | y ≠ 0} x := by
  refine ⟨fun hx_eig y hy ↦ ?_, fun hmax ↦ ?_⟩
  · rw [rayleighQuotient_of_mem_eigenspace hx hx_eig]
    exact A.rayleighQuotient_le_sSup_spectrum_real hA hy
  · have hmax_sph : IsMaxOn A.reApplyInnerSelf (sphere (0 : E) ‖x‖) x := by
      intro y hy
      have hy_norm : ‖y‖ = ‖x‖ := mem_sphere_zero_iff_norm.mp hy
      have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (hy_norm ▸ norm_ne_zero_iff.mpr hx)
      have hq : A.rayleighQuotient y ≤ A.rayleighQuotient x := hmax hy_ne
      simp only [rayleighQuotient, hy_norm] at hq
      exact (div_le_div_iff_of_pos_right (by positivity)).1 hq
    have heig := (hA.hasEigenvector_of_isMaxOn hx hmax_sph).1
    rwa [← A.sSup_spectrum_real_eq_iSup_rayleigh hA] at heig

/-- A unit vector `x ∈ sphere 0 1` belongs to the eigenspace of `A` for `sSup (spectrum ℝ A)` if
and only if `x` maximizes `A.rayleighQuotient` on the unit sphere. -/
theorem mem_eigenspace_sSup_spectrum_iff_isMaxOn_sphere (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ∈ sphere (0 : E) 1) :
    x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) ↔
      IsMaxOn A.rayleighQuotient (sphere (0 : E) 1) x := by
  have hx_ne : x ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩
  have hx_norm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  refine ⟨fun hx_eig y hy ↦ ?_, fun hmax ↦ ?_⟩
  · rw [rayleighQuotient_of_mem_eigenspace hx_ne hx_eig]
    exact A.rayleighQuotient_le_sSup_spectrum_real hA (ne_zero_of_mem_sphere one_ne_zero ⟨y, hy⟩)
  · have hmax_sph : IsMaxOn A.reApplyInnerSelf (sphere (0 : E) ‖x‖) x := by
      intro y hy
      have hy1 : y ∈ sphere (0 : E) 1 := by simpa [hx_norm] using hy
      have hy_norm : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy1
      have hq : A.rayleighQuotient y ≤ A.rayleighQuotient x := hmax hy1
      simpa [rayleighQuotient, hx_norm, hy_norm] using hq
    have heig := (hA.hasEigenvector_of_isMaxOn hx_ne hmax_sph).1
    rwa [← A.sSup_spectrum_real_eq_iSup_rayleigh hA] at heig

/-- The top of the real spectrum `sSup (spectrum ℝ A)` is an eigenvalue of `A` if and only if
`A.rayleighQuotient` attains its maximum on the unit sphere. -/
theorem hasEigenvalue_sSup_spectrum_iff_exists_isMaxOn_sphere (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) :
    HasEigenvalue (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) ↔
      ∃ x ∈ sphere (0 : E) 1, IsMaxOn A.rayleighQuotient (sphere (0 : E) 1) x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hmax⟩ ↦ ?_⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := h.exists_hasEigenvector
    set u : E := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hu_sph : u ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr
      (by simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)])
    have hu_eig : u ∈ eigenspace (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) :=
      Submodule.smul_mem _ ((‖v‖⁻¹ : ℝ) : 𝕜) hv_eig
    exact ⟨u, hu_sph, (A.mem_eigenspace_sSup_spectrum_iff_isMaxOn_sphere hA hu_sph).1 hu_eig⟩
  · exact hasEigenvalue_of_hasEigenvector
      ⟨(A.mem_eigenspace_sSup_spectrum_iff_isMaxOn_sphere hA hx).2 hmax,
        ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩⟩

/-- The top of the real spectrum `sSup (spectrum ℝ A)` is an eigenvalue of `A` if and only if
`A.rayleighQuotient` attains its maximum on `E \ {0}`. -/
theorem hasEigenvalue_sSup_spectrum_iff_exists_isMaxOn (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) :
    HasEigenvalue (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) ↔
      ∃ x ≠ 0, IsMaxOn A.rayleighQuotient {y : E | y ≠ 0} x := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx, hmax⟩ ↦ ?_⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := h.exists_hasEigenvector
    exact ⟨v, hv_ne, (A.mem_eigenspace_sSup_spectrum_iff_isMaxOn hA hv_ne).1 hv_eig⟩
  · exact hasEigenvalue_of_hasEigenvector
      ⟨(A.mem_eigenspace_sSup_spectrum_iff_isMaxOn hA hx).2 hmax, hx⟩

/-- For a nonzero vector `x`, `A x = ((sInf (spectrum ℝ A) : ℝ) : 𝕜) • x` if and only if `x`
minimizes `A.rayleighQuotient` on `E \ {0}`. -/
theorem apply_eq_sInf_spectrum_smul_iff_isMinOn (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ≠ 0) :
    A x = ((sInf (spectrum ℝ A) : ℝ) : 𝕜) • x ↔
      IsMinOn A.rayleighQuotient {y : E | y ≠ 0} x := by
  rw [← A.mem_eigenspace_sInf_spectrum_iff_isMinOn hA hx, mem_eigenspace_iff]
  rfl

/-- For a unit vector `x ∈ sphere 0 1`, `A x = ((sInf (spectrum ℝ A) : ℝ) : 𝕜) • x` if and only
if `x` minimizes `A.rayleighQuotient` on the unit sphere. -/
theorem apply_eq_sInf_spectrum_smul_iff_isMinOn_sphere (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ∈ sphere (0 : E) 1) :
    A x = ((sInf (spectrum ℝ A) : ℝ) : 𝕜) • x ↔
      IsMinOn A.rayleighQuotient (sphere (0 : E) 1) x := by
  rw [← A.mem_eigenspace_sInf_spectrum_iff_isMinOn_sphere hA hx, mem_eigenspace_iff]
  rfl

/-- For a nonzero vector `x`, `A x = ((sSup (spectrum ℝ A) : ℝ) : 𝕜) • x` if and only if `x`
maximizes `A.rayleighQuotient` on `E \ {0}`. -/
theorem apply_eq_sSup_spectrum_smul_iff_isMaxOn (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ≠ 0) :
    A x = ((sSup (spectrum ℝ A) : ℝ) : 𝕜) • x ↔
      IsMaxOn A.rayleighQuotient {y : E | y ≠ 0} x := by
  rw [← A.mem_eigenspace_sSup_spectrum_iff_isMaxOn hA hx, mem_eigenspace_iff]
  rfl

/-- For a unit vector `x ∈ sphere 0 1`, `A x = ((sSup (spectrum ℝ A) : ℝ) : 𝕜) • x` if and only
if `x` maximizes `A.rayleighQuotient` on the unit sphere. -/
theorem apply_eq_sSup_spectrum_smul_iff_isMaxOn_sphere (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    {x : E} (hx : x ∈ sphere (0 : E) 1) :
    A x = ((sSup (spectrum ℝ A) : ℝ) : 𝕜) • x ↔
      IsMaxOn A.rayleighQuotient (sphere (0 : E) 1) x := by
  rw [← A.mem_eigenspace_sSup_spectrum_iff_isMaxOn_sphere hA hx, mem_eigenspace_iff]
  rfl

/-! ### Dual quadratic-level-set extrema for strictly positive operators -/

private lemma sInf_le_sSup_of_sInf_pos {A : E →L[𝕜] E} (hA : IsSelfAdjoint A)
    (hpos : 0 < sInf (spectrum ℝ A)) :
    sInf (spectrum ℝ A) ≤ sSup (spectrum ℝ A) := by
  have hne : (spectrum ℝ A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sInf_empty] at hpos
    exact lt_irrefl 0 hpos
  exact csInf_le_csSup hne (A.bddBelow_spectrum_real_of_isSelfAdjoint hA)
    (A.bddAbove_spectrum_real_of_isSelfAdjoint hA)

private lemma re_inner_apply_eq_re_inner {A : E →L[𝕜] E} (hA : IsSelfAdjoint A) (x : E) :
    RCLike.re ⟪A x, x⟫_𝕜 = RCLike.re ⟪x, A x⟫_𝕜 := by
  rw [hA.isSymmetric.apply_clm x x]

omit [CompleteSpace E] in
private lemma re_inner_smul_inv_sqrt_eq_one (A : E →L[𝕜] E) {z : E}
    (hz : 0 < RCLike.re ⟪z, A z⟫_𝕜) :
    let c : ℝ := (Real.sqrt (RCLike.re ⟪z, A z⟫_𝕜))⁻¹
    RCLike.re ⟪(c : 𝕜) • z, A ((c : 𝕜) • z)⟫_𝕜 = 1 := by
  intro c
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hz.le, inv_mul_cancel₀ hz.ne']

/-- Upper norm-squared bound on the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}`
when `0 < sInf (spectrum ℝ A)`: `‖x‖ ^ 2 ≤ (sInf (spectrum ℝ A))⁻¹`. -/
theorem norm_sq_le_inv_sInf_spectrum_of_re_inner_eq_one (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    (hpos : 0 < sInf (spectrum ℝ A)) {x : E} (hx : RCLike.re ⟪x, A x⟫_𝕜 = 1) :
    ‖x‖ ^ 2 ≤ (sInf (spectrum ℝ A))⁻¹ := by
  have hle : sInf (spectrum ℝ A) * ‖x‖ ^ 2 ≤ 1 := by
    simpa [re_inner_apply_eq_re_inner hA x, hx] using A.sInf_spectrum_real_mul_norm_sq_le hA x
  rw [inv_eq_one_div]
  exact (le_div_iff₀' hpos).2 hle

/-- On the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}` (for `0 < sInf (spectrum ℝ A)`),
`‖x‖ ^ 2 = (sInf (spectrum ℝ A))⁻¹` if and only if `x` is an eigenvector for
`sInf (spectrum ℝ A)`. -/
theorem norm_sq_eq_inv_sInf_spectrum_iff_mem_eigenspace (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    (hpos : 0 < sInf (spectrum ℝ A)) {x : E} (hx : RCLike.re ⟪x, A x⟫_𝕜 = 1) :
    ‖x‖ ^ 2 = (sInf (spectrum ℝ A))⁻¹ ↔
      x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) := by
  refine ⟨fun hnorm ↦ ?_, fun heig ↦ ?_⟩
  · have hx_pos : 0 < ‖x‖ ^ 2 := hnorm ▸ inv_pos.mpr hpos
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp hx_pos)
    rw [A.mem_eigenspace_sInf_spectrum_iff_isMinOn hA hx_ne]
    intro y hy
    have hray : A.rayleighQuotient x = sInf (spectrum ℝ A) := by
      rw [rayleighQuotient, reApplyInnerSelf_apply, re_inner_apply_eq_re_inner hA x, hx, hnorm,
        one_div, inv_inv]
    rw [hray]
    exact A.sInf_spectrum_real_le_rayleighQuotient hA hy
  · have hmul : sInf (spectrum ℝ A) * ‖x‖ ^ 2 = 1 := by
      rw [← re_inner_self_of_mem_eigenspace heig, re_inner_apply_eq_re_inner hA x, hx]
    exact eq_inv_of_mul_eq_one_right hmul

/-- On the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}` (for `0 < sInf (spectrum ℝ A)`),
a point maximizes `‖·‖ ^ 2` if and only if it belongs to the eigenspace for
`sInf (spectrum ℝ A)`. -/
theorem isMaxOn_norm_sq_re_inner_eq_one_iff_mem_eigenspace (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) (hpos : 0 < sInf (spectrum ℝ A)) {x : E}
    (hx : RCLike.re ⟪x, A x⟫_𝕜 = 1) :
    IsMaxOn (fun y : E ↦ ‖y‖ ^ 2) {y : E | RCLike.re ⟪y, A y⟫_𝕜 = 1} x ↔
      x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) := by
  rw [← A.norm_sq_eq_inv_sInf_spectrum_iff_mem_eigenspace hA hpos hx]
  refine ⟨fun hmax ↦ le_antisymm (A.norm_sq_le_inv_sInf_spectrum_of_re_inner_eq_one hA hpos hx) ?_,
    fun hnorm y hy ↦ by
      change ‖y‖ ^ 2 ≤ ‖x‖ ^ 2
      rw [hnorm]
      exact A.norm_sq_le_inv_sInf_spectrum_of_re_inner_eq_one hA hpos hy⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hx_pos : 0 < ‖x‖ ^ 2 := by positivity
  have : Nonempty {z : E // z ≠ 0} := ⟨⟨x, hx_ne⟩⟩
  rw [inv_le_comm₀ hpos hx_pos, A.sInf_spectrum_real_eq_iInf_rayleigh hA]
  refine le_ciInf fun ⟨z, hz⟩ ↦ ?_
  have hz_inner : 0 < RCLike.re ⟪z, A z⟫_𝕜 := by
    rw [← re_inner_apply_eq_re_inner hA z]
    exact lt_of_lt_of_le (by positivity) (A.sInf_spectrum_real_mul_norm_sq_le hA z)
  set c : ℝ := (Real.sqrt (RCLike.re ⟪z, A z⟫_𝕜))⁻¹
  have hc_pos : 0 < c := by positivity
  have hle : ‖(c : 𝕜) • z‖ ^ 2 ≤ ‖x‖ ^ 2 := hmax (re_inner_smul_inv_sqrt_eq_one A hz_inner)
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos, mul_pow, inv_pow,
    Real.sq_sqrt hz_inner.le, inv_mul_le_iff₀ hz_inner] at hle
  rw [rayleighQuotient, reApplyInnerSelf_apply, re_inner_apply_eq_re_inner hA z,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ hx_pos]
  linarith

/-- When `0 < sInf (spectrum ℝ A)`, `sInf (spectrum ℝ A)` is an eigenvalue of `A` if and only if
some point on the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}` attains the upper
norm-squared bound `(sInf (spectrum ℝ A))⁻¹`. -/
theorem hasEigenvalue_sInf_spectrum_iff_exists_norm_sq_eq_inv (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) (hpos : 0 < sInf (spectrum ℝ A)) :
    HasEigenvalue (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) ↔
      ∃ x : E, RCLike.re ⟪x, A x⟫_𝕜 = 1 ∧ ‖x‖ ^ 2 = (sInf (spectrum ℝ A))⁻¹ := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx_in, hx_norm⟩ ↦ ?_⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := h.exists_hasEigenvector
    have hv_inner : 0 < RCLike.re ⟪v, A v⟫_𝕜 := by
      rw [← re_inner_apply_eq_re_inner hA v, re_inner_self_of_mem_eigenspace hv_eig]
      positivity
    set c : ℝ := (Real.sqrt (RCLike.re ⟪v, A v⟫_𝕜))⁻¹
    have hx_in : RCLike.re ⟪(c : 𝕜) • v, A ((c : 𝕜) • v)⟫_𝕜 = 1 :=
      re_inner_smul_inv_sqrt_eq_one A hv_inner
    have hx_eig : (c : 𝕜) • v ∈ eigenspace (A : E →ₗ[𝕜] E) ((sInf (spectrum ℝ A) : ℝ) : 𝕜) :=
      Submodule.smul_mem _ (c : 𝕜) hv_eig
    exact ⟨(c : 𝕜) • v, hx_in,
      (A.norm_sq_eq_inv_sInf_spectrum_iff_mem_eigenspace hA hpos hx_in).2 hx_eig⟩
  · have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_in
    exact hasEigenvalue_of_hasEigenvector
      ⟨(A.norm_sq_eq_inv_sInf_spectrum_iff_mem_eigenspace hA hpos hx_in).1 hx_norm, hx_ne⟩

/-- Lower norm-squared bound on the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}`
when `0 < sInf (spectrum ℝ A)`: `(sSup (spectrum ℝ A))⁻¹ ≤ ‖x‖ ^ 2`. -/
theorem inv_sSup_spectrum_le_norm_sq_of_re_inner_eq_one (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    (hpos : 0 < sInf (spectrum ℝ A)) {x : E} (hx : RCLike.re ⟪x, A x⟫_𝕜 = 1) :
    (sSup (spectrum ℝ A))⁻¹ ≤ ‖x‖ ^ 2 := by
  have hsup_pos : 0 < sSup (spectrum ℝ A) := lt_of_lt_of_le hpos (sInf_le_sSup_of_sInf_pos hA hpos)
  have hle : 1 ≤ sSup (spectrum ℝ A) * ‖x‖ ^ 2 := by
    simpa [re_inner_apply_eq_re_inner hA x, hx] using A.le_sSup_spectrum_real_mul_norm_sq hA x
  rw [inv_eq_one_div]
  exact (div_le_iff₀' hsup_pos).2 hle

/-- On the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}` (for `0 < sInf (spectrum ℝ A)`),
`‖x‖ ^ 2 = (sSup (spectrum ℝ A))⁻¹` if and only if `x` is an eigenvector for
`sSup (spectrum ℝ A)`. -/
theorem norm_sq_eq_inv_sSup_spectrum_iff_mem_eigenspace (A : E →L[𝕜] E) (hA : IsSelfAdjoint A)
    (hpos : 0 < sInf (spectrum ℝ A)) {x : E} (hx : RCLike.re ⟪x, A x⟫_𝕜 = 1) :
    ‖x‖ ^ 2 = (sSup (spectrum ℝ A))⁻¹ ↔
      x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) := by
  have hsup_pos : 0 < sSup (spectrum ℝ A) := lt_of_lt_of_le hpos (sInf_le_sSup_of_sInf_pos hA hpos)
  refine ⟨fun hnorm ↦ ?_, fun heig ↦ ?_⟩
  · have hx_pos : 0 < ‖x‖ ^ 2 := hnorm ▸ inv_pos.mpr hsup_pos
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (sq_pos_iff.mp hx_pos)
    rw [A.mem_eigenspace_sSup_spectrum_iff_isMaxOn hA hx_ne]
    intro y hy
    have hray : A.rayleighQuotient x = sSup (spectrum ℝ A) := by
      rw [rayleighQuotient, reApplyInnerSelf_apply, re_inner_apply_eq_re_inner hA x, hx, hnorm,
        one_div, inv_inv]
    rw [hray]
    exact A.rayleighQuotient_le_sSup_spectrum_real hA hy
  · have hmul : sSup (spectrum ℝ A) * ‖x‖ ^ 2 = 1 := by
      rw [← re_inner_self_of_mem_eigenspace heig, re_inner_apply_eq_re_inner hA x, hx]
    exact eq_inv_of_mul_eq_one_right hmul

/-- On the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}` (for `0 < sInf (spectrum ℝ A)`),
a point minimizes `‖·‖ ^ 2` if and only if it belongs to the eigenspace for
`sSup (spectrum ℝ A)`. -/
theorem isMinOn_norm_sq_re_inner_eq_one_iff_mem_eigenspace (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) (hpos : 0 < sInf (spectrum ℝ A)) {x : E}
    (hx : RCLike.re ⟪x, A x⟫_𝕜 = 1) :
    IsMinOn (fun y : E ↦ ‖y‖ ^ 2) {y : E | RCLike.re ⟪y, A y⟫_𝕜 = 1} x ↔
      x ∈ eigenspace (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) := by
  rw [← A.norm_sq_eq_inv_sSup_spectrum_iff_mem_eigenspace hA hpos hx]
  refine ⟨fun hmin ↦ le_antisymm ?_ (A.inv_sSup_spectrum_le_norm_sq_of_re_inner_eq_one hA hpos hx),
    fun hnorm y hy ↦ by
      change ‖x‖ ^ 2 ≤ ‖y‖ ^ 2
      rw [hnorm]
      exact A.inv_sSup_spectrum_le_norm_sq_of_re_inner_eq_one hA hpos hy⟩
  have hsup_pos : 0 < sSup (spectrum ℝ A) := lt_of_lt_of_le hpos (sInf_le_sSup_of_sInf_pos hA hpos)
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  have hx_pos : 0 < ‖x‖ ^ 2 := by positivity
  have : Nonempty {z : E // z ≠ 0} := ⟨⟨x, hx_ne⟩⟩
  rw [le_inv_comm₀ hx_pos hsup_pos, A.sSup_spectrum_real_eq_iSup_rayleigh hA]
  refine ciSup_le fun ⟨z, hz⟩ ↦ ?_
  have hz_inner : 0 < RCLike.re ⟪z, A z⟫_𝕜 := by
    rw [← re_inner_apply_eq_re_inner hA z]
    exact lt_of_lt_of_le (by positivity) (A.sInf_spectrum_real_mul_norm_sq_le hA z)
  set c : ℝ := (Real.sqrt (RCLike.re ⟪z, A z⟫_𝕜))⁻¹
  have hc_pos : 0 < c := by positivity
  have hle : ‖x‖ ^ 2 ≤ ‖(c : 𝕜) • z‖ ^ 2 := hmin (re_inner_smul_inv_sqrt_eq_one A hz_inner)
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos, mul_pow, inv_pow,
    Real.sq_sqrt hz_inner.le, le_inv_mul_iff₀ hz_inner] at hle
  rw [rayleighQuotient, reApplyInnerSelf_apply, re_inner_apply_eq_re_inner hA z,
    div_le_iff₀ (by positivity), le_inv_mul_iff₀ hx_pos]
  linarith

/-- When `0 < sInf (spectrum ℝ A)`, `sSup (spectrum ℝ A)` is an eigenvalue of `A` if and only if
some point on the quadratic level set `{x : E | RCLike.re ⟪x, A x⟫_𝕜 = 1}` attains the lower
norm-squared bound `(sSup (spectrum ℝ A))⁻¹`. -/
theorem hasEigenvalue_sSup_spectrum_iff_exists_norm_sq_eq_inv (A : E →L[𝕜] E)
    (hA : IsSelfAdjoint A) (hpos : 0 < sInf (spectrum ℝ A)) :
    HasEigenvalue (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) ↔
      ∃ x : E, RCLike.re ⟪x, A x⟫_𝕜 = 1 ∧ ‖x‖ ^ 2 = (sSup (spectrum ℝ A))⁻¹ := by
  have hsup_pos : 0 < sSup (spectrum ℝ A) := lt_of_lt_of_le hpos (sInf_le_sSup_of_sInf_pos hA hpos)
  refine ⟨fun h ↦ ?_, fun ⟨x, hx_in, hx_norm⟩ ↦ ?_⟩
  · obtain ⟨v, hv_eig, hv_ne⟩ := h.exists_hasEigenvector
    have hv_inner : 0 < RCLike.re ⟪v, A v⟫_𝕜 := by
      rw [← re_inner_apply_eq_re_inner hA v, re_inner_self_of_mem_eigenspace hv_eig]
      positivity
    set c : ℝ := (Real.sqrt (RCLike.re ⟪v, A v⟫_𝕜))⁻¹
    have hx_in : RCLike.re ⟪(c : 𝕜) • v, A ((c : 𝕜) • v)⟫_𝕜 = 1 :=
      re_inner_smul_inv_sqrt_eq_one A hv_inner
    have hx_eig : (c : 𝕜) • v ∈ eigenspace (A : E →ₗ[𝕜] E) ((sSup (spectrum ℝ A) : ℝ) : 𝕜) :=
      Submodule.smul_mem _ (c : 𝕜) hv_eig
    exact ⟨(c : 𝕜) • v, hx_in,
      (A.norm_sq_eq_inv_sSup_spectrum_iff_mem_eigenspace hA hpos hx_in).2 hx_eig⟩
  · have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_in
    exact hasEigenvalue_of_hasEigenvector
      ⟨(A.norm_sq_eq_inv_sSup_spectrum_iff_mem_eigenspace hA hpos hx_in).1 hx_norm, hx_ne⟩

end General

end ContinuousLinearMap

/-! ### Sharpness and non-attainment witness on `ℓ²(ℕ, ℝ)` -/

namespace RayleighSpectrum

open Filter
open scoped lp ENNReal Topology

/-- The bounded diagonal sequence `n ↦ 1 + 1 / (n + 1)` in `ℓ^∞(ℕ, ℝ)`. -/
noncomputable def harmonicShiftSeq : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ 1 + 1 / ((n : ℝ) + 1), memℓp_infty ⟨2, by
    rintro _ ⟨n, rfl⟩
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith⟩⟩

@[simp]
theorem harmonicShiftSeq_apply (n : ℕ) :
    harmonicShiftSeq n = 1 + 1 / ((n : ℝ) + 1) := rfl

/-- The positive self-adjoint diagonal operator `e_n ↦ (1 + 1 / (n + 1)) e_n` on
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def harmonicShiftOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2) harmonicShiftSeq

@[simp]
theorem harmonicShiftOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    harmonicShiftOp x n = (1 + 1 / ((n : ℝ) + 1)) * x n :=
  lp.diagonalCLM_apply harmonicShiftSeq x n

private noncomputable def basisZero : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)

private lemma basisZero_apply (n : ℕ) :
    basisZero n = if n = 0 then 1 else 0 := by
  simp [basisZero, Pi.single_apply]

private lemma norm_basisZero : ‖basisZero‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, basisZero, lp.inner_single_left]
  simp

/-- `harmonicShiftOp` is self-adjoint on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isSelfAdjoint_harmonicShiftOp : IsSelfAdjoint harmonicShiftOp :=
  (lp.isSelfAdjoint_diagonalCLM_iff harmonicShiftSeq).2 fun _ ↦ star_trivial _

/-- The real spectrum of `harmonicShiftOp` is
`closure (Set.range (fun n : ℕ ↦ 1 + 1 / (n + 1)))`. -/
theorem spectrum_harmonicShiftOp :
    spectrum ℝ harmonicShiftOp = closure (Set.range (harmonicShiftSeq : ℕ → ℝ)) :=
  lp.spectrum_diagonalCLM harmonicShiftSeq

/-- The infimum of the real spectrum of `harmonicShiftOp` equals `1`. -/
theorem sInf_spectrum_harmonicShiftOp : sInf (spectrum ℝ harmonicShiftOp) = 1 := by
  rw [spectrum_harmonicShiftOp]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨n, rfl⟩)
  · intro μ hμ
    have hsub : closure (Set.range (harmonicShiftSeq : ℕ → ℝ)) ⊆ Set.Ici 1 :=
      closure_minimal (by
        rintro _ ⟨n, rfl⟩
        simp only [Set.mem_Ici, harmonicShiftSeq_apply]
        exact le_add_of_nonneg_right (by positivity)) isClosed_Ici
    exact hsub hμ

/-- The supremum of the real spectrum of `harmonicShiftOp` equals `2`. -/
theorem sSup_spectrum_harmonicShiftOp : sSup (spectrum ℝ harmonicShiftOp) = 2 := by
  rw [spectrum_harmonicShiftOp]
  refine IsGreatest.csSup_eq ⟨subset_closure ⟨0, by norm_num⟩, ?_⟩
  intro μ hμ
  have hsub : closure (Set.range (harmonicShiftSeq : ℕ → ℝ)) ⊆ Set.Iic 2 :=
    closure_minimal (by
      rintro _ ⟨n, rfl⟩
      simp only [Set.mem_Iic, harmonicShiftSeq_apply]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith) isClosed_Iic
  exact hsub hμ

private lemma harmonicShiftOp_basisZero :
    harmonicShiftOp basisZero = (2 : ℝ) • basisZero := by
  ext n
  simp only [harmonicShiftOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisZero_apply]
  split_ifs with h
  · subst h; norm_num
  · simp

/-- The top of the spectrum `sSup (spectrum ℝ harmonicShiftOp) = 2` is an eigenvalue attained on
the unit coordinate vector `lp.single 2 0 1`. -/
theorem hasEigenvalue_sSup_spectrum_harmonicShiftOp :
    HasEigenvalue (harmonicShiftOp :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (sSup (spectrum ℝ harmonicShiftOp)) := by
  rw [sSup_spectrum_harmonicShiftOp]
  refine hasEigenvalue_of_hasEigenvector (x := basisZero) ⟨?_, ?_⟩
  · rw [mem_eigenspace_iff, ContinuousLinearMap.coe_coe]
    exact harmonicShiftOp_basisZero
  · intro h0
    have hnorm := norm_basisZero
    rw [h0, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm

private lemma realAlgebra_lp_eq_algebra :
    (ContinuousLinearMap.realAlgebra (𝕜 := ℝ) (E := lp (fun _ : ℕ ↦ ℝ) 2)) =
      ContinuousLinearMap.algebra :=
  Algebra.algebra_ext _ _ fun r ↦ by
    rw [@IsScalarTower.algebraMap_apply ℝ ℝ
      (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) _ _ _ _ _
      ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower r]
    simp

/-- The unit coordinate vector `lp.single 2 0 1` maximizes the Rayleigh quotient of
`harmonicShiftOp` on the unit sphere. -/
theorem isMaxOn_rayleighQuotient_harmonicShiftOp_single_zero :
    lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ) ∈
      Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
    IsMaxOn harmonicShiftOp.rayleighQuotient
      (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) := by
  change basisZero ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
    IsMaxOn harmonicShiftOp.rayleighQuotient
      (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) basisZero
  have hsph : basisZero ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
    mem_sphere_zero_iff_norm.mpr norm_basisZero
  refine ⟨hsph, (harmonicShiftOp.mem_eigenspace_sSup_spectrum_iff_isMaxOn_sphere
    isSelfAdjoint_harmonicShiftOp hsph).1 ?_⟩
  rw [realAlgebra_lp_eq_algebra, sSup_spectrum_harmonicShiftOp, mem_eigenspace_iff]
  exact harmonicShiftOp_basisZero

/-- The bottom of the spectrum `sInf (spectrum ℝ harmonicShiftOp) = 1` is not an eigenvalue of
`harmonicShiftOp`. -/
theorem not_hasEigenvalue_sInf_spectrum_harmonicShiftOp :
    ¬ HasEigenvalue (harmonicShiftOp :
      lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (sInf (spectrum ℝ harmonicShiftOp)) := by
  rw [sInf_spectrum_harmonicShiftOp]
  intro h
  obtain ⟨x, hx_eig, hx_ne⟩ := h.exists_hasEigenvector
  have hx_eq : harmonicShiftOp x = x := by
    simpa using mem_eigenspace_iff.mp hx_eig
  apply hx_ne
  ext n
  have hcoord : (1 + 1 / ((n : ℝ) + 1)) * x n = x n := by
    simpa [harmonicShiftOp_apply] using congrArg (fun y : lp (fun _ : ℕ ↦ ℝ) 2 ↦ y n) hx_eq
  have hdiv : (1 / ((n : ℝ) + 1)) * x n = 0 := by linarith
  have hne0 : (1 : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
  simp [(mul_eq_zero.mp hdiv).resolve_left hne0]

/-- The Rayleigh quotient of `harmonicShiftOp` does not attain its infimum `1` on the unit
sphere. -/
theorem not_exists_isMinOn_sphere_harmonicShiftOp :
    ¬ ∃ x ∈ Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
      IsMinOn harmonicShiftOp.rayleighQuotient
        (Metric.sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) x := by
  have h1 := harmonicShiftOp.hasEigenvalue_sInf_spectrum_iff_exists_isMinOn_sphere
    isSelfAdjoint_harmonicShiftOp
  rw [realAlgebra_lp_eq_algebra] at h1
  rw [← h1]
  exact not_hasEigenvalue_sInf_spectrum_harmonicShiftOp

/-- On the quadratic level set `{x | ⟪x, harmonicShiftOp x⟫_ℝ = 1}`, the minimum squared norm
`(sSup (spectrum ℝ harmonicShiftOp))⁻¹ = 1 / 2` is attained at `(√2)⁻¹ • basisZero`. -/
theorem exists_inner_eq_one_norm_sq_eq_inv_sSup_harmonicShiftOp :
    ∃ x : lp (fun _ : ℕ ↦ ℝ) 2, ⟪x, harmonicShiftOp x⟫_ℝ = 1 ∧
      ‖x‖ ^ 2 = (sSup (spectrum ℝ harmonicShiftOp))⁻¹ := by
  set c : ℝ := (Real.sqrt 2)⁻¹
  refine ⟨c • basisZero, ?_, ?_⟩
  · have hmul : harmonicShiftOp (c • basisZero) = (2 : ℝ) • (c • basisZero) := by
      rw [map_smul, harmonicShiftOp_basisZero, smul_comm]
    rw [hmul, inner_smul_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_basisZero]
    simp only [starRingEnd_apply, star_trivial, one_pow, mul_one, c]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  · rw [sSup_spectrum_harmonicShiftOp, norm_smul, norm_basisZero, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_one, inv_pow, Real.sq_sqrt (by norm_num)]

/-- On the quadratic level set `{x | ⟪x, harmonicShiftOp x⟫_ℝ = 1}`, every vector has squared
norm strictly below `(sInf (spectrum ℝ harmonicShiftOp))⁻¹ = 1`. -/
theorem norm_sq_lt_inv_sInf_harmonicShiftOp_of_inner_eq_one
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : ⟪x, harmonicShiftOp x⟫_ℝ = 1) :
    ‖x‖ ^ 2 < (sInf (spectrum ℝ harmonicShiftOp))⁻¹ := by
  have hpos : 0 < sInf (@spectrum ℝ (lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      _ _ ContinuousLinearMap.realAlgebra harmonicShiftOp) := by
    rw [realAlgebra_lp_eq_algebra, sInf_spectrum_harmonicShiftOp]
    exact zero_lt_one
  have hle := harmonicShiftOp.norm_sq_le_inv_sInf_spectrum_of_re_inner_eq_one
    isSelfAdjoint_harmonicShiftOp hpos (by simpa using hx)
  rw [realAlgebra_lp_eq_algebra] at hle
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heig := (harmonicShiftOp.norm_sq_eq_inv_sInf_spectrum_iff_mem_eigenspace
    isSelfAdjoint_harmonicShiftOp hpos (by simpa using hx)).1
    (by rw [realAlgebra_lp_eq_algebra]; exact heq)
  rw [realAlgebra_lp_eq_algebra] at heig
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx
  exact not_hasEigenvalue_sInf_spectrum_harmonicShiftOp
    (hasEigenvalue_of_hasEigenvector ⟨heig, hx_ne⟩)

end RayleighSpectrum
