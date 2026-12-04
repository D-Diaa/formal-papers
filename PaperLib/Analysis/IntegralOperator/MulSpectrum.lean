/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum
public import PaperLib.Analysis.IntegralOperator.Multiplier

import TauCeti.Analysis.Fredholm.Prod

/-!
# Essential Spectra of Multiplication Operators and Block-Diagonal Reductions

This module develops four connected components of Fredholm and essential spectral theory for
bounded operators, orthogonal reducing decompositions, and $L^\infty$ multiplication operators:

1. **Separated approximate-eigenvector obstruction to Fredholmness**:
   `ContinuousLinearMap.not_isFredholm_of_exists_separated_tendsto` and
   `ContinuousLinearMap.mem_essentialSpectrum_of_exists_separated_tendsto` establish via
   Atkinson's theorem and precompactness of compact operators on bounded sets that any bounded,
   uniformly separated sequence along which $T$ (or $T - \mu I$) tends to $0$ prevents
   Fredholmness and forces $\mu \in \sigma_{\mathrm{ess}}(T)$.
2. **Block-diagonal, conjugation, and reducing-subspace spectral decomposition**:
   `ContinuousLinearMap.isFredholm_blockOp_diag_iff`,
   `ContinuousLinearMap.essentialSpectrum_blockOp_diag`,
   `ContinuousLinearMap.spectrum_blockOp_diag`, conjugation invariance under continuous linear
   equivalences and linear isometry equivalences
   (`ContinuousLinearMap.isFredholm_conj_continuousLinearEquiv_iff`,
   `ContinuousLinearMap.isFredholm_conj_linearIsometryEquiv_iff`), and reducing-subspace splittings
   (`ContinuousLinearMap.isFredholm_iff_restrict_of_isReducing`,
   `ContinuousLinearMap.essentialSpectrum_eq_union_restrict_of_isReducing`,
   `ContinuousLinearMap.spectrum_eq_union_restrict_of_isReducing`,
   `IsSelfAdjoint.restrict_of_forall_mem`, `IsSelfAdjoint.isReducing_of_forall_mem`).
3. **Essential image and essential spectrum of bounded multiplication operators**:
   `MeasureTheory.Lp.essentialImage` (with `_def` and `mem_essentialImage_iff`), closedness
   (`isClosed_essentialImage`), range-closure characterizations
   (`essentialImage_subset_closure_range`,
   `essentialImage_eq_closure_image_of_continuousOn`, `essentialImage_eq_closure_range_of_ae_eq`,
   `essentialImage_eq_closure_range`), exact spectrum identification
   (`spectrum_mulOp_eq_essentialImage`), general essential-spectrum inclusion
   (`essentialSpectrum_mulOp_subset_essentialImage`), and full essential-spectrum equality for
   continuous symbols on atomless open-positive $\sigma$-finite Hausdorff spaces
   (`essentialImage_subset_essentialSpectrum_mulOp_of_continuousOn`,
   `essentialSpectrum_mulOp_eq_essentialImage_of_continuousOn`,
   `essentialImage_subset_essentialSpectrum_mulOp_of_ae_eq`,
   `essentialSpectrum_mulOp_eq_essentialImage_of_ae_eq`,
   `essentialImage_subset_essentialSpectrum_mulOp`,
   `essentialSpectrum_mulOp_eq_essentialImage`).
4. **Concrete positive and sharpness witnesses**:
   continuous multiplication on $(0, 1)$, piecewise-constant multiplication
   `Lp.unitIccIndicatorLinfty` on $(\mathbb{R}, \mathrm{volume})$, a block-diagonal and
   reducing-subspace separation witness on `WithLp 2 (ℝ × Lp ℝ 2 volume)`, and sharpness witnesses
   showing that `[NullSingletonClass μ]` cannot be dropped (`Measure.dirac 0` and
   `Measure.count` on `Unit`).

## Main declarations

* `ContinuousLinearMap.not_isFredholm_of_exists_separated_tendsto`,
  `ContinuousLinearMap.mem_essentialSpectrum_of_exists_separated_tendsto`
* `ContinuousLinearMap.isFredholm_blockOp_diag_iff`,
  `ContinuousLinearMap.essentialSpectrum_blockOp_diag`,
  `ContinuousLinearMap.spectrum_blockOp_diag`,
  `ContinuousLinearMap.isFredholm_conj_continuousLinearEquiv_iff`,
  `ContinuousLinearMap.isFredholm_conj_linearIsometryEquiv_iff`,
  `ContinuousLinearMap.isFredholm_iff_restrict_of_isReducing`,
  `ContinuousLinearMap.essentialSpectrum_eq_union_restrict_of_isReducing`,
  `ContinuousLinearMap.spectrum_eq_union_restrict_of_isReducing`,
  `IsSelfAdjoint.restrict_of_forall_mem`, `IsSelfAdjoint.isReducing_of_forall_mem`
* `MeasureTheory.Lp.essentialImage`, `MeasureTheory.Lp.essentialImage_def`,
  `MeasureTheory.Lp.mem_essentialImage_iff`, `MeasureTheory.Lp.isClosed_essentialImage`,
  `MeasureTheory.Lp.mem_essentialImage_iff_of_ae_eq`,
  `MeasureTheory.Lp.essentialImage_subset_closure_range_of_ae_eq`,
  `MeasureTheory.Lp.essentialImage_subset_closure_range`,
  `MeasureTheory.Lp.essentialImage_eq_closure_image_of_continuousOn`,
  `MeasureTheory.Lp.essentialImage_eq_closure_range_of_ae_eq`,
  `MeasureTheory.Lp.essentialImage_eq_closure_range`,
  `MeasureTheory.Lp.spectrum_mulOp_subset_essentialImage`,
  `MeasureTheory.Lp.spectrum_mulOp_eq_essentialImage`,
  `MeasureTheory.Lp.essentialSpectrum_mulOp_subset_essentialImage`,
  `MeasureTheory.Lp.essentialImage_subset_essentialSpectrum_mulOp_of_continuousOn`,
  `MeasureTheory.Lp.essentialSpectrum_mulOp_eq_essentialImage_of_continuousOn`,
  `MeasureTheory.Lp.essentialImage_subset_essentialSpectrum_mulOp_of_ae_eq`,
  `MeasureTheory.Lp.essentialSpectrum_mulOp_eq_essentialImage_of_ae_eq`,
  `MeasureTheory.Lp.essentialImage_subset_essentialSpectrum_mulOp`,
  `MeasureTheory.Lp.essentialSpectrum_mulOp_eq_essentialImage`
* `MeasureTheory.Lp.iooMeasure`, `MeasureTheory.Lp.iooMeasure_def`,
  `MeasureTheory.Lp.iooValLinfty`, `MeasureTheory.Lp.iooValLinfty_def`,
  `MeasureTheory.Lp.essentialSpectrum_mulOp_iooValLinfty`,
  `MeasureTheory.Lp.spectrum_mulOp_iooValLinfty`,
  `MeasureTheory.Lp.essentialSpectrum_mulOp_unitIccIndicatorLinfty`,
  `MeasureTheory.Lp.spectrum_mulOp_unitIccIndicatorLinfty`,
  `ContinuousLinearMap.blockOp_reducing_spectral_witness`,
  `MeasureTheory.Lp.exists_essentialSpectrum_mulOp_ne_essentialImage_unit_count`,
  `MeasureTheory.Lp.essentialSpectrum_mulOp_one_dirac_ne`

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VII.
* R. G. Douglas, *Banach Algebra Techniques in Operator Theory*, Springer (1998), Chapter 5.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), Chapter XI.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

/-! ### Section 1: Separated approximate-eigenvector obstruction to Fredholmness -/

namespace ContinuousLinearMap

section SeparatedApproxEigenvector

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A norm-bounded, uniformly separated sequence mapped to `0` by `T : E →L[𝕜] F` obstructs
Fredholmness of `T`. -/
theorem not_isFredholm_of_exists_separated_tendsto {T : E →L[𝕜] F} {u : ℕ → E} {C δ : ℝ}
    (hδ : 0 < δ) (hbd : ∀ n, ‖u n‖ ≤ C) (hsep : ∀ m n, m ≠ n → δ ≤ ‖u m - u n‖)
    (htend : Tendsto (fun n ↦ T (u n)) atTop (𝓝 0)) : ¬ T.IsFredholm := by
  intro hF
  let _ := IsRCLikeNormedField.rclike 𝕜
  obtain ⟨S, hST, _⟩ := hF.exists_isCompactOperator_comp_sub_one
  have hStend : Tendsto (fun n ↦ S (T (u n))) atTop (𝓝 0) :=
    (map_zero S ▸ S.continuous.tendsto 0).comp htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hStend).eventually
      (gt_mem_nhds (by positivity : 0 < δ / 3)))
  obtain ⟨m, n, hmn, hdist⟩ := hST.exists_dist_lt_of_norm_le
    (fun k ↦ hbd (N + k)) (ε := δ / 3) (by positivity)
  have hsep_mn : δ ≤ ‖u (N + m) - u (N + n)‖ := hsep (N + m) (N + n) (by omega)
  have hSm : ‖S (T (u (N + m)))‖ < δ / 3 := hN (N + m) (Nat.le_add_right N m)
  have hSn : ‖S (T (u (N + n)))‖ < δ / 3 := hN (N + n) (Nat.le_add_right N n)
  have hid (k : ℕ) : u k = S (T (u k)) - (S.comp T - 1) (u k) := by
    simp only [sub_apply, comp_apply, one_apply_eq_self, sub_sub_cancel]
  have hdiff : u (N + m) - u (N + n) =
      (S (T (u (N + m))) - S (T (u (N + n)))) -
        ((S.comp T - 1) (u (N + m)) - (S.comp T - 1) (u (N + n))) := by
    conv_lhs => rw [hid (N + m), hid (N + n)]
    abel
  have hle : ‖u (N + m) - u (N + n)‖ ≤
      ‖S (T (u (N + m)))‖ + ‖S (T (u (N + n)))‖ +
        dist ((S.comp T - 1) (u (N + m))) ((S.comp T - 1) (u (N + n))) := by
    rw [hdiff]
    refine (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
    rw [_root_.dist_eq_norm]
  have hdist' : dist ((S.comp T - 1) (u (N + m))) ((S.comp T - 1) (u (N + n))) < δ / 3 := hdist
  linarith

/-- Any scalar `μ` admitting a norm-bounded, uniformly separated approximate-eigenvector sequence
for `T` belongs to `essentialSpectrum 𝕜 T`. -/
theorem mem_essentialSpectrum_of_exists_separated_tendsto {T : E →L[𝕜] E} {u : ℕ → E}
    {C δ : ℝ} {μ : 𝕜} (hδ : 0 < δ) (hbd : ∀ n, ‖u n‖ ≤ C)
    (hsep : ∀ m n, m ≠ n → δ ≤ ‖u m - u n‖)
    (htend : Tendsto (fun n ↦ (T - μ • 1) (u n)) atTop (𝓝 0)) :
    μ ∈ essentialSpectrum 𝕜 T := by
  rw [mem_essentialSpectrum_iff]
  exact not_isFredholm_of_exists_separated_tendsto hδ hbd hsep htend

end SeparatedApproxEigenvector

/-! ### Section 2: Block-diagonal, conjugation, and reducing-subspace decompositions -/

section BlockDiag

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
  [Module 𝕜 E₁] [Module 𝕜 E₂] [Module 𝕜 F₁] [Module 𝕜 F₂]

/-- A `2 × 2` block-diagonal operator on `WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (F₁ × F₂)` is
Fredholm if and only if both diagonal blocks are Fredholm. -/
@[simp, grind =]
theorem isFredholm_blockOp_diag_iff (A : E₁ →L[𝕜] F₁) (D : E₂ →L[𝕜] F₂) :
    (blockOp A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D).IsFredholm ↔
      A.IsFredholm ∧ D.IsFredholm := by
  let e₁ := WithLp.prodContinuousLinearEquiv 2 𝕜 E₁ E₂
  let e₂ := WithLp.prodContinuousLinearEquiv 2 𝕜 F₁ F₂
  have hconj : (e₂ : WithLp 2 (F₁ × F₂) →L[𝕜] F₁ × F₂).comp
      (blockOp A (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) D) =
      (A.prodMap D).comp (e₁ : WithLp 2 (E₁ × E₂) →L[𝕜] E₁ × E₂) := by
    ext x <;> simp [e₁, e₂]
  rw [isFredholm_iff_of_comp_eq e₁ e₂ hconj, isFredholm_prodMap_iff]

end BlockDiag

section BlockDiagSpectrum

variable {𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
  [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 E₂]

/-- The Fredholm essential spectrum of a `2 × 2` block-diagonal operator is the union of the
essential spectra of its diagonal blocks. -/
@[simp, grind =]
theorem essentialSpectrum_blockOp_diag (A : E₁ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂) :
    essentialSpectrum 𝕜 (blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) D) =
      essentialSpectrum 𝕜 A ∪ essentialSpectrum 𝕜 D := by
  ext μ
  simp only [mem_essentialSpectrum_iff, Set.mem_union]
  have hsub : blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) D - μ • 1 =
      blockOp (A - μ • 1) (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) (D - μ • 1) := by
    simp only [← blockOp_one, ← blockOp_smul, ← blockOp_sub, smul_zero, sub_zero]
  rw [hsub, isFredholm_blockOp_diag_iff, not_and_or]

/-- The spectrum of a `2 × 2` block-diagonal operator is the union of the spectra of its diagonal
blocks. -/
@[simp, grind =]
theorem spectrum_blockOp_diag (A : E₁ →L[𝕜] E₁) (D : E₂ →L[𝕜] E₂) :
    spectrum 𝕜 (blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) D) =
      spectrum 𝕜 A ∪ spectrum 𝕜 D := by
  ext μ
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_union]
  have hsub : μ • (1 : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂)) -
        blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) D =
      blockOp (μ • 1 - A) (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) (μ • 1 - D) := by
    simp only [← blockOp_one, ← blockOp_smul, ← blockOp_sub, smul_zero, sub_zero]
  rw [hsub, isUnit_blockOp_diag_iff, not_and_or]

end BlockDiagSpectrum

section Conjugation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [Module 𝕜 F]

/-- Conjugating a continuous linear endomorphism by a continuous linear equivalence preserves
Fredholmness. -/
theorem isFredholm_conj_continuousLinearEquiv_iff (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)).IsFredholm ↔ T.IsFredholm := by
  have hcomp : (e : E →L[𝕜] F).comp T =
      ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)).comp (e : E →L[𝕜] F) := by
    ext x
    simp
  exact (isFredholm_iff_of_comp_eq e e hcomp).symm

private lemma isUnit_conj_continuousLinearEquiv_iff (e : E ≃L[𝕜] F) (A : E →L[𝕜] E) :
    IsUnit ((e : E →L[𝕜] F) ∘L A ∘L (e.symm : F →L[𝕜] E)) ↔ IsUnit A := by
  rw [isUnit_iff_exists, isUnit_iff_exists]
  constructor
  · rintro ⟨B, hAB, hBA⟩
    refine ⟨(e.symm : F →L[𝕜] E) ∘L B ∘L (e : E →L[𝕜] F), ?_, ?_⟩ <;> ext x
    · have h := DFunLike.congr_fun hAB (e x)
      simpa [mul_apply_eq_comp] using congrArg e.symm h
    · have h := DFunLike.congr_fun hBA (e x)
      simpa [mul_apply_eq_comp] using congrArg e.symm h
  · rintro ⟨B, hAB, hBA⟩
    refine ⟨(e : E →L[𝕜] F) ∘L B ∘L (e.symm : F →L[𝕜] E), ?_, ?_⟩ <;> ext x
    · have h := DFunLike.congr_fun hAB (e.symm x)
      simpa [mul_apply_eq_comp] using congrArg e h
    · have h := DFunLike.congr_fun hBA (e.symm x)
      simpa [mul_apply_eq_comp] using congrArg e h

variable [IsTopologicalAddGroup E] [ContinuousConstSMul 𝕜 E]
  [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]

private lemma conj_continuousLinearEquiv_sub_smul (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) (μ : 𝕜) :
    ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) - μ • (1 : F →L[𝕜] F) =
      (e : E →L[𝕜] F) ∘L (T - μ • (1 : E →L[𝕜] E)) ∘L (e.symm : F →L[𝕜] E) := by
  ext x
  simp

private theorem essentialSpectrum_conj_continuousLinearEquiv (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) =
      essentialSpectrum 𝕜 T := by
  ext μ
  rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff,
    conj_continuousLinearEquiv_sub_smul, isFredholm_conj_continuousLinearEquiv_iff]

private theorem spectrum_conj_continuousLinearEquiv (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    spectrum 𝕜 ((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E)) = spectrum 𝕜 T := by
  ext μ
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  have h1 : μ • (1 : F →L[𝕜] F) - (e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E) =
      -((e : E →L[𝕜] F) ∘L T ∘L (e.symm : F →L[𝕜] E) - μ • 1) := (neg_sub _ _).symm
  have h2 : μ • (1 : E →L[𝕜] E) - T = -(T - μ • 1) := (neg_sub _ _).symm
  rw [h1, h2, IsUnit.neg_iff, IsUnit.neg_iff, conj_continuousLinearEquiv_sub_smul,
    isUnit_conj_continuousLinearEquiv_iff]

end Conjugation

section LinearIsometryEquivConj

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Conjugating a continuous linear endomorphism by a linear isometry equivalence preserves
Fredholmness. -/
theorem isFredholm_conj_linearIsometryEquiv_iff (U : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    ((U : E →L[𝕜] F) ∘L T ∘L (U.symm : F →L[𝕜] E)).IsFredholm ↔ T.IsFredholm :=
  isFredholm_conj_continuousLinearEquiv_iff U.toContinuousLinearEquiv T

private theorem essentialSpectrum_conj_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    essentialSpectrum 𝕜 ((U : E →L[𝕜] F) ∘L T ∘L (U.symm : F →L[𝕜] E)) =
      essentialSpectrum 𝕜 T :=
  essentialSpectrum_conj_continuousLinearEquiv U.toContinuousLinearEquiv T

private theorem spectrum_conj_linearIsometryEquiv (U : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    spectrum 𝕜 ((U : E →L[𝕜] F) ∘L T ∘L (U.symm : F →L[𝕜] E)) = spectrum 𝕜 T :=
  spectrum_conj_continuousLinearEquiv U.toContinuousLinearEquiv T

end LinearIsometryEquivConj

section ReducingSubspace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- A bounded operator `T` on a Hilbert space `H` is Fredholm on `H` if and only if its
restrictions to a reducing subspace `M` and its orthogonal complement `Mᗮ` are both Fredholm. -/
theorem isFredholm_iff_restrict_of_isReducing (T : H →L[𝕜] H) (M : Submodule 𝕜 H)
    [CompleteSpace M] (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    T.IsFredholm ↔
      (T.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        hM.mem_invtSubmodule)).IsFredholm ∧
      (T.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
        hM.orthogonal_mem_invtSubmodule)).IsFredholm := by
  rw [← isFredholm_conj_linearIsometryEquiv_iff M.orthogonalDecomposition T,
    conj_orthogonalDecomposition_of_isReducing T M hM, isFredholm_blockOp_diag_iff]

/-- The Fredholm essential spectrum of `T` splits as the union of the essential spectra of its
restrictions to a reducing subspace `M` and `Mᗮ`. -/
theorem essentialSpectrum_eq_union_restrict_of_isReducing (T : H →L[𝕜] H) (M : Submodule 𝕜 H)
    [CompleteSpace M] (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    essentialSpectrum 𝕜 T =
      essentialSpectrum 𝕜 (T.restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hM.mem_invtSubmodule)) ∪
      essentialSpectrum 𝕜 (T.restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hM.orthogonal_mem_invtSubmodule)) := by
  rw [← essentialSpectrum_conj_linearIsometryEquiv M.orthogonalDecomposition T,
    conj_orthogonalDecomposition_of_isReducing T M hM, essentialSpectrum_blockOp_diag]

/-- The spectrum of `T` splits as the union of the spectra of its restrictions to a reducing
subspace `M` and `Mᗮ`. -/
theorem spectrum_eq_union_restrict_of_isReducing (T : H →L[𝕜] H) (M : Submodule 𝕜 H)
    [CompleteSpace M] (hM : M.IsReducing (T : Module.End 𝕜 H)) :
    spectrum 𝕜 T =
      spectrum 𝕜 (T.restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp hM.mem_invtSubmodule)) ∪
      spectrum 𝕜 (T.restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mp
          hM.orthogonal_mem_invtSubmodule)) := by
  rw [← spectrum_conj_linearIsometryEquiv M.orthogonalDecomposition T,
    conj_orthogonalDecomposition_of_isReducing T M hM, spectrum_blockOp_diag]

/-- The restriction of a self-adjoint Hilbert-space operator to an invariant subspace is
self-adjoint. -/
theorem _root_.IsSelfAdjoint.restrict_of_forall_mem {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    {M : Submodule 𝕜 H} [CompleteSpace M] (hM : ∀ x ∈ M, T x ∈ M) :
    IsSelfAdjoint (T.restrict hM) := by
  rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
  intro x y
  change ⟪T (x : H), (y : H)⟫_𝕜 = ⟪(x : H), T (y : H)⟫_𝕜
  exact (isSelfAdjoint_iff_isSymmetric.mp hT) (x : H) (y : H)

/-- Every invariant subspace of a self-adjoint Hilbert-space operator reduces it. -/
theorem _root_.IsSelfAdjoint.isReducing_of_forall_mem {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    {M : Submodule 𝕜 H} (hM : ∀ x ∈ M, T x ∈ M) :
    M.IsReducing (T : Module.End 𝕜 H) :=
  ((isSelfAdjoint_iff_isSymmetric.mp hT).isReducing_iff_mem_invtSubmodule M).mpr
    ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr hM)

end ReducingSubspace

end ContinuousLinearMap

/-! ### Section 3: Essential image and essential spectrum of $L^\infty$ multiplication operators -/

namespace MeasureTheory.Lp

section EssentialImage

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup 𝕜]

/-- The **essential image** of an essentially bounded function `a : Lp 𝕜 ∞ μ`: the set of
scalars `z : 𝕜` every open ball around which has nonzero `μ`-preimage measure. -/
@[expose] def essentialImage (a : Lp 𝕜 ∞ μ) : Set 𝕜 :=
  {z : 𝕜 | ∀ ε > 0, μ {x | ‖a x - z‖ < ε} ≠ 0}

/-- Definitional unfolding lemma for `MeasureTheory.Lp.essentialImage`. -/
theorem essentialImage_def (a : Lp 𝕜 ∞ μ) :
    essentialImage a = {z : 𝕜 | ∀ ε > 0, μ {x | ‖a x - z‖ < ε} ≠ 0} := rfl

/-- Membership characterization of `MeasureTheory.Lp.essentialImage`. -/
@[simp, grind =]
theorem mem_essentialImage_iff (a : Lp 𝕜 ∞ μ) (z : 𝕜) :
    z ∈ essentialImage a ↔ ∀ ε > 0, μ {x | ‖a x - z‖ < ε} ≠ 0 := Iff.rfl

/-- The essential image of any `a : Lp 𝕜 ∞ μ` is closed in `𝕜`. -/
theorem isClosed_essentialImage (a : Lp 𝕜 ∞ μ) : IsClosed (essentialImage a) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  simp only [mem_compl_iff, mem_essentialImage_iff, not_forall, not_not] at hz
  obtain ⟨ε, hε, hzero⟩ := hz
  refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_⟩
  simp only [mem_compl_iff, mem_essentialImage_iff, not_forall, not_not]
  refine ⟨ε / 2, half_pos hε, measure_mono_null (fun x hx ↦ ?_) hzero⟩
  have hw' : ‖w - z‖ < ε / 2 := (_root_.dist_eq_norm w z).symm ▸ hw
  calc ‖a x - z‖ = ‖(a x - w) + (w - z)‖ := by abel_nf
    _ ≤ ‖a x - w‖ + ‖w - z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hx hw'
    _ = ε := add_halves ε

/-- Membership in `essentialImage a` depends only on the `μ`-almost-everywhere class of `a`. -/
theorem mem_essentialImage_iff_of_ae_eq {a : Lp 𝕜 ∞ μ} {f : α → 𝕜}
    (ha : (a : α → 𝕜) =ᵐ[μ] f) (z : 𝕜) :
    z ∈ essentialImage a ↔ ∀ ε > 0, μ {x | ‖f x - z‖ < ε} ≠ 0 := by
  have hnull : μ {x | (a : α → 𝕜) x ≠ f x} = 0 := ae_iff.mp ha
  simp only [mem_essentialImage_iff]
  refine forall₂_congr fun ε _ ↦ not_iff_not.mpr ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 hnull)
    by_cases hax : (a : α → 𝕜) x = f x
    · exact Or.inl (by simpa [hax] using hx)
    · exact Or.inr hax
  · refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 hnull)
    by_cases hax : (a : α → 𝕜) x = f x
    · exact Or.inl (by simpa [hax] using hx)
    · exact Or.inr hax

/-- If `a =ᵐ[μ] f`, then `essentialImage a` is contained in `closure (Set.range f)`. -/
theorem essentialImage_subset_closure_range_of_ae_eq {a : Lp 𝕜 ∞ μ} {f : α → 𝕜}
    (ha : (a : α → 𝕜) =ᵐ[μ] f) : essentialImage a ⊆ closure (Set.range f) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hne : μ {x | ‖f x - z‖ < ε} ≠ 0 :=
    (mem_essentialImage_iff_of_ae_eq ha z).mp hz ε hε
  have hnonempty : {x | ‖f x - z‖ < ε}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (by simp [hempty])
  obtain ⟨x, hx⟩ := hnonempty
  refine ⟨f x, ⟨x, rfl⟩, ?_⟩
  rw [dist_comm, _root_.dist_eq_norm]
  exact hx

/-- For any `a : Lp 𝕜 ∞ μ`, `essentialImage a ⊆ closure (Set.range a)`. -/
theorem essentialImage_subset_closure_range (a : Lp 𝕜 ∞ μ) :
    essentialImage a ⊆ closure (Set.range (a : α → 𝕜)) :=
  essentialImage_subset_closure_range_of_ae_eq EventuallyEq.rfl

/-- If `f` is continuous on an open full-measure set `s` whose nonempty open subsets all have
nonzero `μ`-measure and `a =ᵐ[μ] f`, then `essentialImage a = closure (f '' s)`. -/
theorem essentialImage_eq_closure_image_of_continuousOn [TopologicalSpace α]
    {a : Lp 𝕜 ∞ μ} {f : α → 𝕜} {s : Set α} (hs_open : IsOpen s) (hs_full : μ sᶜ = 0)
    (hpos : ∀ U : Set α, IsOpen U → U ⊆ s → U.Nonempty → μ U ≠ 0)
    (hf : ContinuousOn f s) (ha : (a : α → 𝕜) =ᵐ[μ] f) :
    essentialImage a = closure (f '' s) := by
  refine subset_antisymm ?_ (closure_minimal ?_ (isClosed_essentialImage a))
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hne : μ ({x | ‖f x - z‖ < ε} ∩ s) ≠ 0 := by
      intro h0
      apply (mem_essentialImage_iff_of_ae_eq ha z).mp hz ε hε
      refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 hs_full)
      by_cases hxs : x ∈ s
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr hxs
    have hnonempty : ({x | ‖f x - z‖ < ε} ∩ s).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hne (by simp [hempty])
    obtain ⟨x, hx, hxs⟩ := hnonempty
    refine ⟨f x, ⟨x, hxs, rfl⟩, ?_⟩
    rw [dist_comm, _root_.dist_eq_norm]
    exact hx
  · rintro _ ⟨x, hxs, rfl⟩
    rw [mem_essentialImage_iff_of_ae_eq ha]
    intro ε hε
    let U : Set α := s ∩ f ⁻¹' Metric.ball (f x) ε
    have hU_open : IsOpen U := hf.isOpen_inter_preimage hs_open Metric.isOpen_ball
    have hU_le : U ⊆ {y | ‖f y - f x‖ < ε} := fun y hy ↦ by
      have hy' : dist (f y) (f x) < ε := hy.2
      rw [_root_.dist_eq_norm] at hy'
      exact hy'
    exact fun h0 ↦ hpos U hU_open Set.inter_subset_left ⟨x, hxs, Metric.mem_ball_self hε⟩
      (measure_mono_null hU_le h0)

/-- If `f` is continuous, `μ` is positive on nonempty open sets, and `a =ᵐ[μ] f`, then
`essentialImage a = closure (Set.range f)`. -/
theorem essentialImage_eq_closure_range_of_ae_eq [TopologicalSpace α] [Measure.IsOpenPosMeasure μ]
    {a : Lp 𝕜 ∞ μ} {f : α → 𝕜} (hf : Continuous f) (ha : (a : α → 𝕜) =ᵐ[μ] f) :
    essentialImage a = closure (Set.range f) := by
  simpa [Set.image_univ] using essentialImage_eq_closure_image_of_continuousOn
    isOpen_univ (by simp) (fun U hU _ hUne ↦ (hU.measure_pos μ hUne).ne')
    hf.continuousOn ha

/-- For a continuous representative `a : Lp 𝕜 ∞ μ` under `[IsOpenPosMeasure μ]`,
`essentialImage a = closure (Set.range a)`. -/
theorem essentialImage_eq_closure_range [TopologicalSpace α] [Measure.IsOpenPosMeasure μ]
    (a : Lp 𝕜 ∞ μ) (ha : Continuous (a : α → 𝕜)) :
    essentialImage a = closure (Set.range (a : α → 𝕜)) :=
  essentialImage_eq_closure_range_of_ae_eq ha EventuallyEq.rfl

end EssentialImage

section SpectrumAndEssentialSpectrum

open ContinuousLinearMap

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α}
variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma norm_mulOp_sub_smul_le_of_ae {a : Lp 𝕜 ∞ μ} {z : 𝕜} {u : Lp E p μ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hbound : ∀ᵐ x ∂μ,
      ‖((mulOp (E := E) (p := p) a - z • 1) u : α → E) x‖ ≤ ε * ‖(u : α → E) x‖) :
    ‖(mulOp (E := E) (p := p) a - z • 1) u‖ ≤ ε * ‖u‖ := by
  have h1 : eLpNorm (⇑((mulOp (E := E) (p := p) a - z • 1) u)) p μ ≤
      ENNReal.ofReal ε * eLpNorm (u : α → E) p μ := by
    calc eLpNorm (⇑((mulOp (E := E) (p := p) a - z • 1) u)) p μ
        ≤ eLpNorm (fun x ↦ ε * ‖(u : α → E) x‖) p μ :=
          eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hbound
      _ = ENNReal.ofReal ε * eLpNorm (u : α → E) p μ := by
          have hsm : (fun x ↦ ε * ‖(u : α → E) x‖) = ε • (fun x ↦ ‖(u : α → E) x‖) := rfl
          rw [hsm, eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable u), eNorm_eq_nnNorm,
            Real.nnNorm_of_nonneg hε, ENNReal.ofReal_eq_coe_nnreal hε]
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hε, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) h1

/-- On any measure space and any normed space `E`, `spectrum 𝕜 (mulOp a) ⊆ essentialImage a`. -/
theorem spectrum_mulOp_subset_essentialImage (a : Lp 𝕜 ∞ μ) :
    spectrum 𝕜 (mulOp (E := E) (p := p) a) ⊆ essentialImage a := by
  intro z hz
  by_contra hnot
  simp only [mem_essentialImage_iff, not_forall, not_not] at hnot
  obtain ⟨ε, hε, hzero⟩ := hnot
  have hae : ∀ᵐ x ∂μ, ε ≤ ‖a x - z‖ := by
    have hae_not : ∀ᵐ x ∂μ, ¬ ‖a x - z‖ < ε := by
      rw [ae_iff]
      simpa using hzero
    exact hae_not.mono fun _ hx ↦ not_lt.mp hx
  let bFun : α → 𝕜 := fun x ↦ (a x - z)⁻¹
  have hb_meas : AEStronglyMeasurable bFun μ :=
    ((Lp.aestronglyMeasurable a).sub aestronglyMeasurable_const).inv₀
  have hb_bdd : ∀ᵐ x ∂μ, ‖bFun x‖ ≤ ε⁻¹ := by
    filter_upwards [hae] with x hx
    dsimp only [bFun]
    rw [norm_inv]
    exact inv_anti₀ hε hx
  let b : Lp 𝕜 ∞ μ := (memLp_top_of_bound hb_meas ε⁻¹ hb_bdd).toLp bFun
  have hba_one : b * (a - algebraMap 𝕜 (Lp 𝕜 ∞ μ) z) = 1 := by
    ext
    filter_upwards [coeFn_mul b (a - algebraMap 𝕜 (Lp 𝕜 ∞ μ) z),
      coeFn_sub a (algebraMap 𝕜 (Lp 𝕜 ∞ μ) z),
      (memLp_top_of_bound hb_meas ε⁻¹ hb_bdd).coeFn_toLp,
      coeFn_algebraMap (R := 𝕜) (μ := μ) z, coeFn_one (E := 𝕜) (μ := μ), hae]
      with x hmul hsub hb hmap h1 hbd
    have hne : a x - z ≠ 0 := norm_pos_iff.mp (hε.trans_le hbd)
    rw [hmul, Pi.mul_apply, hsub, Pi.sub_apply, hb, hmap, Algebra.algebraMap_self,
      RingHom.id_apply, h1, Pi.one_apply]
    exact inv_mul_cancel₀ hne
  have hab_one : (a - algebraMap 𝕜 (Lp 𝕜 ∞ μ) z) * b = 1 := by
    rw [mul_comm]
    exact hba_one
  have hunit : IsUnit (algebraMap 𝕜 (Lp E p μ →L[𝕜] Lp E p μ) z - mulOp a) := by
    have hneg : algebraMap 𝕜 (Lp E p μ →L[𝕜] Lp E p μ) z - mulOp a =
        -mulOp (a - algebraMap 𝕜 (Lp 𝕜 ∞ μ) z) := by
      rw [← mulOp_algebraMap, ← mulOp_sub, ← mulOp_neg, neg_sub]
    rw [hneg]
    refine IsUnit.neg ⟨⟨mulOp (a - algebraMap 𝕜 (Lp 𝕜 ∞ μ) z), mulOp b, ?_, ?_⟩, rfl⟩
    · rw [← mulOp_mul, hab_one, mulOp_one]
    · rw [← mulOp_mul, hba_one, mulOp_one]
  exact (spectrum.mem_iff.mp hz) hunit

/-- **Spectrum of a bounded multiplication operator**: on a `SigmaFinite` measure space with
nontrivial target `E`, `spectrum 𝕜 (mulOp a) = essentialImage a` for all `1 ≤ p ≤ ∞`. -/
theorem spectrum_mulOp_eq_essentialImage [SigmaFinite μ] [Nontrivial E] (a : Lp 𝕜 ∞ μ) :
    spectrum 𝕜 (mulOp (E := E) (p := p) a) = essentialImage a := by
  refine Subset.antisymm (spectrum_mulOp_subset_essentialImage a) fun z hz ↦ ?_
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rintro ⟨u, hu⟩
  let S : Lp E p μ →L[𝕜] Lp E p μ := -u.inv
  have hST : S * (mulOp (E := E) (p := p) a - z • 1) = 1 := by
    have hneg : mulOp (E := E) (p := p) a - z • (1 : Lp E p μ →L[𝕜] Lp E p μ) =
        -(u : Lp E p μ →L[𝕜] Lp E p μ) := by
      rw [hu, neg_sub]
    dsimp only [S]
    rw [hneg]
    exact (neg_mul_neg u.inv (u : Lp E p μ →L[𝕜] Lp E p μ)).trans u.inv_val
  let M : ℝ := ‖S‖ + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := (2 * M)⁻¹
  have hε_pos : 0 < ε := by positivity
  let a' : α → 𝕜 := (Lp.aestronglyMeasurable a).mk a
  have ha' : (a : α → 𝕜) =ᵐ[μ] a' := (Lp.aestronglyMeasurable a).ae_eq_mk
  let E_set : Set α := {x | ‖a' x - z‖ < ε}
  have hE_meas : MeasurableSet E_set :=
    measurableSet_lt ((Lp.aestronglyMeasurable a).stronglyMeasurable_mk.sub
      stronglyMeasurable_const).norm.measurable measurable_const
  have hE_ne : μ E_set ≠ 0 := (mem_essentialImage_iff_of_ae_eq ha' z).mp hz ε hε_pos
  obtain ⟨t, ht_meas, ht_sub, ht_pos, ht_top⟩ :=
    Measure.exists_subset_measure_lt_top hE_meas (pos_iff_ne_zero.mpr hE_ne)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let f : Lp E p μ := indicatorConstLp p ht_meas ht_top.ne v₀
  have hp_ne : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hf_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp' hp_ne ht_pos.ne']
    exact mul_pos (norm_pos_iff.mpr hv₀)
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos ht_pos.ne' ht_top.ne) _)
  have hTf_le : ‖(mulOp (E := E) (p := p) a - z • 1) f‖ ≤ ε * ‖f‖ := by
    refine norm_mulOp_sub_smul_le_of_ae hε_pos.le ?_
    filter_upwards [coeFn_sub (mulOp (E := E) (p := p) a f) (z • f),
      coeFn_mulOp a f, coeFn_smul z f,
      indicatorConstLp_coeFn (p := p) (hs := ht_meas) (hμs := ht_top.ne) (c := v₀), ha']
      with x hsub hmul hsmul hfx hax
    change ‖((mulOp (E := E) (p := p) a f - z • f : Lp E p μ) : α → E) x‖ ≤ _
    rw [hsub, Pi.sub_apply, hmul, hsmul, Pi.smul_apply, ← sub_smul, norm_smul, hax]
    by_cases hx : x ∈ t
    · exact mul_le_mul_of_nonneg_right (ht_sub hx).le (norm_nonneg _)
    · have hfx0 : (f : α → E) x = 0 := by rw [hfx, Set.indicator_of_notMem hx]
      simp [hfx0]
  have hlower : ‖f‖ ≤ M * ‖(mulOp (E := E) (p := p) a - z • 1) f‖ := by
    calc ‖f‖ = ‖(S * (mulOp (E := E) (p := p) a - z • 1)) f‖ := by rw [hST, one_apply_eq_self]
      _ = ‖S ((mulOp (E := E) (p := p) a - z • 1) f)‖ := rfl
      _ ≤ ‖S‖ * ‖(mulOp (E := E) (p := p) a - z • 1) f‖ := S.le_opNorm _
      _ ≤ M * ‖(mulOp (E := E) (p := p) a - z • 1) f‖ := by gcongr; linarith
  have hMc : M * ε = 1 / 2 := by
    dsimp only [ε]
    field_simp [hM_pos.ne']
  have hcontra : ‖f‖ ≤ (1 / 2 : ℝ) * ‖f‖ :=
    (hlower.trans (mul_le_mul_of_nonneg_left hTf_le hM_pos.le)).trans_eq (by rw [← mul_assoc, hMc])
  linarith

/-- On any measure space and any normed space `E`,
`essentialSpectrum 𝕜 (mulOp a) ⊆ essentialImage a`. -/
theorem essentialSpectrum_mulOp_subset_essentialImage (a : Lp 𝕜 ∞ μ) :
    essentialSpectrum 𝕜 (mulOp (E := E) (p := p) a) ⊆ essentialImage a :=
  (essentialSpectrum_subset_spectrum _).trans (spectrum_mulOp_subset_essentialImage a)

private lemma exists_pairwise_disjoint_open_near_of_continuousOn [TopologicalSpace α]
    [T2Space α] [NullSingletonClass μ] {f : α → 𝕜} {s : Set α} (hs_open : IsOpen s)
    (hs_full : μ sᶜ = 0) (hpos : ∀ U : Set α, IsOpen U → U ⊆ s → U.Nonempty → μ U ≠ 0)
    (hf : ContinuousOn f s) {z : 𝕜} (hz : ∀ ε > 0, μ {x | ‖f x - z‖ < ε} ≠ 0) :
    ∃ W : ℕ → Set α, (∀ n, IsOpen (W n)) ∧ (∀ n, (W n).Nonempty) ∧ (∀ n, W n ⊆ s) ∧
      Pairwise (fun m n ↦ Disjoint (W m) (W n)) ∧
      (∀ n, ∀ x ∈ W n, ‖f x - z‖ < ((n : ℝ) + 1)⁻¹) := by
  by_cases hhit : ∃ x₀ ∈ s, f x₀ = z
  · obtain ⟨x₀, hx₀s, hfx₀⟩ := hhit
    let U : ℕ → Set α := fun n ↦ s ∩ f ⁻¹' Metric.ball z ((n : ℝ) + 1)⁻¹
    have hU_open (n : ℕ) : IsOpen (U n) :=
      hf.isOpen_inter_preimage hs_open Metric.isOpen_ball
    have hx₀U (n : ℕ) : x₀ ∈ U n := by
      refine ⟨hx₀s, ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, hfx₀, dist_self]
      positivity
    have step : ∀ (V : Set α) (n : ℕ), IsOpen V → x₀ ∈ V → V ⊆ s →
        ∃ V' W : Set α, IsOpen V' ∧ x₀ ∈ V' ∧ V' ⊆ V ∧
          IsOpen W ∧ W.Nonempty ∧ W ⊆ U n ∧ W ⊆ V ∧ Disjoint W V' := by
      intro V n hV_open hx₀V hV_sub
      let V₀ : Set α := V ∩ U n
      have hV₀_open : IsOpen V₀ := hV_open.inter (hU_open n)
      have hx₀V₀ : x₀ ∈ V₀ := ⟨hx₀V, hx₀U n⟩
      have hV₀_sub : V₀ ⊆ s := Set.inter_subset_left.trans hV_sub
      have hV₀_ne : μ V₀ ≠ 0 := hpos V₀ hV₀_open hV₀_sub ⟨x₀, hx₀V₀⟩
      have hy_ex : ∃ y ∈ V₀, y ≠ x₀ := by
        by_contra hnot
        push Not at hnot
        exact hV₀_ne (measure_mono_null (fun y hy ↦ by simp [hnot y hy]) (measure_singleton x₀))
      obtain ⟨y, hyV₀, hy_ne⟩ := hy_ex
      obtain ⟨A, B, hA_open, hB_open, hx₀A, hyB, hAB⟩ := t2_separation hy_ne.symm
      refine ⟨V₀ ∩ A, V₀ ∩ B, hV₀_open.inter hA_open, ⟨hx₀V₀, hx₀A⟩,
        Set.inter_subset_left.trans Set.inter_subset_left,
        hV₀_open.inter hB_open, ⟨y, hyV₀, hyB⟩,
        Set.inter_subset_left.trans Set.inter_subset_right,
        Set.inter_subset_left.trans Set.inter_subset_left,
        hAB.symm.mono Set.inter_subset_right Set.inter_subset_right⟩
    choose nextV nextW hnextV_open hx₀_nextV hnextV_sub hnextW_open hnextW_ne hnextW_U
      hnextW_V hnext_disj using fun (p : {V : Set α // IsOpen V ∧ x₀ ∈ V ∧ V ⊆ s}) (n : ℕ) ↦
        step p.1 n p.2.1 p.2.2.1 p.2.2.2
    let seq : ℕ → {V : Set α // IsOpen V ∧ x₀ ∈ V ∧ V ⊆ s} :=
      Nat.rec ⟨s, hs_open, hx₀s, Subset.rfl⟩ fun n cur ↦
        ⟨nextV cur n, hnextV_open cur n, hx₀_nextV cur n, (hnextV_sub cur n).trans cur.2.2.2⟩
    let W : ℕ → Set α := fun n ↦ nextW (seq n) n
    have hV_anti : Antitone (fun n ↦ (seq n).1) :=
      antitone_nat_of_succ_le fun n ↦ hnextV_sub (seq n) n
    refine ⟨W, fun n ↦ hnextW_open (seq n) n, fun n ↦ hnextW_ne (seq n) n,
      fun n ↦ (hnextW_V (seq n) n).trans (seq n).2.2.2, fun m n hmn ↦ ?_,
      fun n x hx ↦ ?_⟩
    · rcases lt_or_gt_of_ne hmn with hlt | hlt
      · have hWn_sub : W n ⊆ (seq (m + 1)).1 :=
          (hnextW_V (seq n) n).trans (hV_anti (Nat.succ_le_of_lt hlt))
        exact (hnext_disj (seq m) m).mono_right hWn_sub
      · have hWm_sub : W m ⊆ (seq (n + 1)).1 :=
          (hnextW_V (seq m) m).trans (hV_anti (Nat.succ_le_of_lt hlt))
        exact ((hnext_disj (seq n) n).mono_right hWm_sub).symm
    · have hxU : dist (f x) z < ((n : ℝ) + 1)⁻¹ := (hnextW_U (seq n) n hx).2
      rwa [← _root_.dist_eq_norm]
  · push Not at hhit
    have step : ∀ (r : ℝ) (n : ℕ), 0 < r →
        ∃ r' : ℝ, 0 < r' ∧ r' < r ∧ r' ≤ ((n : ℝ) + 2)⁻¹ ∧
          ∃ W : Set α, IsOpen W ∧ W.Nonempty ∧ W ⊆ s ∧
            ∀ x ∈ W, r' < ‖f x - z‖ ∧ ‖f x - z‖ < r := by
      intro r n hr
      have hne : μ ({x | ‖f x - z‖ < r} ∩ s) ≠ 0 := by
        intro h0
        apply hz r hr
        refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h0 hs_full)
        by_cases hxs : x ∈ s
        · exact Or.inl ⟨hx, hxs⟩
        · exact Or.inr hxs
      have hnonempty : ({x | ‖f x - z‖ < r} ∩ s).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        exact hne (by simp [hempty])
      obtain ⟨x, hx_lt, hxs⟩ := hnonempty
      have hx_pos : 0 < ‖f x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hhit x hxs))
      let r' : ℝ := min ((n : ℝ) + 2)⁻¹ (‖f x - z‖ / 2)
      have hr'_pos : 0 < r' := lt_min (by positivity) (by positivity)
      have hr'_lt : r' < ‖f x - z‖ := (min_le_right _ _).trans_lt (half_lt_self hx_pos)
      let W : Set α := s ∩ f ⁻¹' {w : 𝕜 | r' < ‖w - z‖ ∧ ‖w - z‖ < r}
      have hopen_ann : IsOpen {w : 𝕜 | r' < ‖w - z‖ ∧ ‖w - z‖ < r} :=
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
      refine ⟨r', hr'_pos, hr'_lt.trans hx_lt, min_le_left _ _, W,
        hf.isOpen_inter_preimage hs_open hopen_ann, ⟨x, hxs, hr'_lt, hx_lt⟩,
        Set.inter_subset_left, fun y hy ↦ hy.2⟩
    choose nextR nextR_pos nextR_lt nextR_inv nextW nextW_open nextW_ne nextW_sub nextW_bd
      using fun (p : {r : ℝ // 0 < r}) (n : ℕ) ↦ step p.1 n p.2
    let seq : ℕ → {r : ℝ // 0 < r} :=
      Nat.rec ⟨1, zero_lt_one⟩ fun n cur ↦ ⟨nextR cur n, nextR_pos cur n⟩
    let W : ℕ → Set α := fun n ↦ nextW (seq n) n
    have hseq_strict : StrictAnti (fun n ↦ (seq n).1) :=
      strictAnti_nat_of_succ_lt fun n ↦ nextR_lt (seq n) n
    have hseq_le (n : ℕ) : (seq n).1 ≤ ((n : ℝ) + 1)⁻¹ := by
      cases n with
      | zero => simp [seq]
      | succ k =>
        simpa only [seq, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          nextR_inv (seq k) k
    refine ⟨W, fun n ↦ nextW_open (seq n) n, fun n ↦ nextW_ne (seq n) n,
      fun n ↦ nextW_sub (seq n) n, fun m n hmn ↦ ?_, fun n x hx ↦ ?_⟩
    · rcases lt_or_gt_of_ne hmn with hlt | hlt
      · rw [Set.disjoint_left]
        intro x hxm hxn
        have hm_lt : (seq (m + 1)).1 < ‖f x - z‖ := (nextW_bd (seq m) m x hxm).1
        have hn_lt : ‖f x - z‖ < (seq n).1 := (nextW_bd (seq n) n x hxn).2
        have hle : (seq n).1 ≤ (seq (m + 1)).1 := hseq_strict.antitone (Nat.succ_le_of_lt hlt)
        linarith
      · rw [Set.disjoint_left]
        intro x hxm hxn
        have hn_lt : (seq (n + 1)).1 < ‖f x - z‖ := (nextW_bd (seq n) n x hxn).1
        have hm_lt : ‖f x - z‖ < (seq m).1 := (nextW_bd (seq m) m x hxm).2
        have hle : (seq m).1 ≤ (seq (n + 1)).1 := hseq_strict.antitone (Nat.succ_le_of_lt hlt)
        linarith
    · exact (nextW_bd (seq n) n x hx).2.trans_le (hseq_le n)

/-- On a `[T2Space α] [OpensMeasurableSpace α]` space with a `[SigmaFinite μ]` measure
`[NullSingletonClass μ]`, if `f` is continuous on an open full-measure set `s` whose nonempty open
subsets all have nonzero `μ`-measure and `a =ᵐ[μ] f`, then
`essentialImage a ⊆ essentialSpectrum 𝕜 (mulOp a)`. -/
theorem essentialImage_subset_essentialSpectrum_mulOp_of_continuousOn
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NullSingletonClass μ] [SigmaFinite μ] [IsRCLikeNormedField 𝕜] [Nontrivial E]
    {a : Lp 𝕜 ∞ μ} {f : α → 𝕜} {s : Set α} (hs_open : IsOpen s) (hs_full : μ sᶜ = 0)
    (hpos : ∀ U : Set α, IsOpen U → U ⊆ s → U.Nonempty → μ U ≠ 0)
    (hf : ContinuousOn f s) (ha : (a : α → 𝕜) =ᵐ[μ] f) :
    essentialImage a ⊆ essentialSpectrum 𝕜 (mulOp (E := E) (p := p) a) := by
  let _ := IsRCLikeNormedField.rclike 𝕜
  intro z hz
  obtain ⟨W, hW_open, hW_ne, hW_sub, hW_disj, hW_bd⟩ :=
    exists_pairwise_disjoint_open_near_of_continuousOn hs_open hs_full hpos hf
      ((mem_essentialImage_iff_of_ae_eq ha z).mp hz)
  have hT_ex (n : ℕ) : ∃ T : Set α, MeasurableSet T ∧ T ⊆ W n ∧ 0 < μ T ∧ μ T < ⊤ :=
    Measure.exists_subset_measure_lt_top (hW_open n).measurableSet
      (pos_iff_ne_zero.mpr (hpos (W n) (hW_open n) (hW_sub n) (hW_ne n)))
  choose T hT_meas hT_sub hT_pos hT_top using hT_ex
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let g : ℕ → Lp E p μ := fun n ↦ indicatorConstLp p (hT_meas n) (hT_top n).ne v₀
  have hp_ne : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hg_pos (n : ℕ) : 0 < ‖g n‖ := by
    rw [norm_indicatorConstLp' hp_ne (hT_pos n).ne']
    exact mul_pos (norm_pos_iff.mpr hv₀)
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hT_pos n).ne' (hT_top n).ne) _)
  let u : ℕ → Lp E p μ := fun n ↦ ((‖g n‖⁻¹ : ℝ) : 𝕜) • g n
  have hu_norm (n : ℕ) : ‖u n‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hg_pos n)),
      inv_mul_cancel₀ (hg_pos n).ne']
  have hu_supp (n : ℕ) : ∀ᵐ x ∂μ, x ∉ T n → (u n : α → E) x = 0 := by
    filter_upwards [coeFn_smul ((‖g n‖⁻¹ : ℝ) : 𝕜) (g n),
      indicatorConstLp_coeFn_notMem (p := p) (hs := hT_meas n) (hμs := (hT_top n).ne)
        (c := v₀)] with x hsmul hg0 hx
    rw [hsmul, Pi.smul_apply, hg0 hx, smul_zero]
  have hu_sep (m n : ℕ) (hmn : m ≠ n) : (1 : ℝ) ≤ ‖u m - u n‖ := by
    rw [← hu_norm m]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [coeFn_sub (u m) (u n), hu_supp m, hu_supp n] with x hsub hm0 hn0
    rw [hsub, Pi.sub_apply]
    by_cases hxm : x ∈ T m
    · have hxn : x ∉ T n := Set.disjoint_left.mp
        ((hW_disj hmn).mono (hT_sub m) (hT_sub n)) hxm
      rw [hn0 hxn, sub_zero]
    · rw [hm0 hxm]
      simp
  have hmul_bd (n : ℕ) : ‖(mulOp (E := E) (p := p) a - z • 1) (u n)‖ ≤ ((n : ℝ) + 1)⁻¹ := by
    have hle : ‖(mulOp (E := E) (p := p) a - z • 1) (u n)‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖u n‖ := by
      refine norm_mulOp_sub_smul_le_of_ae (by positivity) ?_
      filter_upwards [coeFn_sub (mulOp (E := E) (p := p) a (u n)) (z • u n),
        coeFn_mulOp a (u n), coeFn_smul z (u n), ha, hu_supp n]
        with x hsub hmul hsmul hax hu0
      change ‖((mulOp (E := E) (p := p) a (u n) - z • u n : Lp E p μ) : α → E) x‖ ≤ _
      rw [hsub, Pi.sub_apply, hmul, hsmul, Pi.smul_apply, ← sub_smul, norm_smul, hax]
      by_cases hxn : x ∈ T n
      · exact mul_le_mul_of_nonneg_right (hW_bd n x (hT_sub n hxn)).le (norm_nonneg _)
      · simp [hu0 hxn]
    simpa [hu_norm n] using hle
  have htend : Tendsto (fun n ↦ (mulOp (E := E) (p := p) a - z • 1) (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hmul_bd
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact mem_essentialSpectrum_of_exists_separated_tendsto zero_lt_one
    (fun n ↦ (hu_norm n).le) hu_sep htend

/-- **Essential spectrum of a multiplication operator (piecewise-continuous symbol)**:
under `[T2Space α] [OpensMeasurableSpace α] [NullSingletonClass μ] [SigmaFinite μ]` and
`[IsRCLikeNormedField 𝕜] [Nontrivial E]`, if `f` is continuous on an open full-measure set `s`
whose nonempty open subsets all have nonzero `μ`-measure and `a =ᵐ[μ] f`, then
`essentialSpectrum 𝕜 (mulOp a) = essentialImage a`. -/
theorem essentialSpectrum_mulOp_eq_essentialImage_of_continuousOn
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NullSingletonClass μ] [SigmaFinite μ] [IsRCLikeNormedField 𝕜] [Nontrivial E]
    {a : Lp 𝕜 ∞ μ} {f : α → 𝕜} {s : Set α} (hs_open : IsOpen s) (hs_full : μ sᶜ = 0)
    (hpos : ∀ U : Set α, IsOpen U → U ⊆ s → U.Nonempty → μ U ≠ 0)
    (hf : ContinuousOn f s) (ha : (a : α → 𝕜) =ᵐ[μ] f) :
    essentialSpectrum 𝕜 (mulOp (E := E) (p := p) a) = essentialImage a :=
  Subset.antisymm (essentialSpectrum_mulOp_subset_essentialImage a)
    (essentialImage_subset_essentialSpectrum_mulOp_of_continuousOn hs_open hs_full hpos hf ha)

/-- For a continuous symbol `f` with `a =ᵐ[μ] f` on a `[T2Space α] [OpensMeasurableSpace α]`
space with `[NullSingletonClass μ] [Measure.IsOpenPosMeasure μ] [SigmaFinite μ]`,
`essentialImage a ⊆ essentialSpectrum 𝕜 (mulOp a)`. -/
theorem essentialImage_subset_essentialSpectrum_mulOp_of_ae_eq
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ] [SigmaFinite μ]
    [IsRCLikeNormedField 𝕜] [Nontrivial E]
    {a : Lp 𝕜 ∞ μ} {f : α → 𝕜} (hf : Continuous f) (ha : (a : α → 𝕜) =ᵐ[μ] f) :
    essentialImage a ⊆ essentialSpectrum 𝕜 (mulOp (E := E) (p := p) a) :=
  essentialImage_subset_essentialSpectrum_mulOp_of_continuousOn isOpen_univ (by simp)
    (fun U hU _ hUne ↦ (hU.measure_pos μ hUne).ne') hf.continuousOn ha

/-- **Essential spectrum of continuous multiplication (a.e. continuous symbol)**:
under `[T2Space α] [OpensMeasurableSpace α] [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ]`
and `[SigmaFinite μ]`, if `f` is continuous and `a =ᵐ[μ] f`, then
`essentialSpectrum 𝕜 (mulOp a) = essentialImage a`. -/
theorem essentialSpectrum_mulOp_eq_essentialImage_of_ae_eq
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ] [SigmaFinite μ]
    [IsRCLikeNormedField 𝕜] [Nontrivial E]
    {a : Lp 𝕜 ∞ μ} {f : α → 𝕜} (hf : Continuous f) (ha : (a : α → 𝕜) =ᵐ[μ] f) :
    essentialSpectrum 𝕜 (mulOp (E := E) (p := p) a) = essentialImage a :=
  Subset.antisymm (essentialSpectrum_mulOp_subset_essentialImage a)
    (essentialImage_subset_essentialSpectrum_mulOp_of_ae_eq hf ha)

/-- For a continuous representative `a : Lp 𝕜 ∞ μ` on `[T2Space α] [OpensMeasurableSpace α]`
with `[NullSingletonClass μ] [Measure.IsOpenPosMeasure μ] [SigmaFinite μ]`,
`essentialImage a ⊆ essentialSpectrum 𝕜 (mulOp a)`. -/
theorem essentialImage_subset_essentialSpectrum_mulOp
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ] [SigmaFinite μ]
    [IsRCLikeNormedField 𝕜] [Nontrivial E]
    (a : Lp 𝕜 ∞ μ) (ha : Continuous (a : α → 𝕜)) :
    essentialImage a ⊆ essentialSpectrum 𝕜 (mulOp (E := E) (p := p) a) :=
  essentialImage_subset_essentialSpectrum_mulOp_of_ae_eq ha EventuallyEq.rfl

/-- **Essential spectrum of continuous multiplication**: for a continuous representative
`a : Lp 𝕜 ∞ μ` on `[T2Space α] [OpensMeasurableSpace α] [NullSingletonClass μ]` with
`[Measure.IsOpenPosMeasure μ] [SigmaFinite μ]` and `[IsRCLikeNormedField 𝕜] [Nontrivial E]`,
`essentialSpectrum 𝕜 (mulOp a) = essentialImage a` for all `1 ≤ p ≤ ∞`. -/
theorem essentialSpectrum_mulOp_eq_essentialImage
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NullSingletonClass μ] [Measure.IsOpenPosMeasure μ] [SigmaFinite μ]
    [IsRCLikeNormedField 𝕜] [Nontrivial E]
    (a : Lp 𝕜 ∞ μ) (ha : Continuous (a : α → 𝕜)) :
    essentialSpectrum 𝕜 (mulOp (E := E) (p := p) a) = essentialImage a :=
  essentialSpectrum_mulOp_eq_essentialImage_of_ae_eq ha EventuallyEq.rfl

end SpectrumAndEssentialSpectrum

end MeasureTheory.Lp

/-! ### Section 4: Concrete positive and sharpness witnesses -/

section Witnesses

open MeasureTheory

namespace MeasureTheory.Lp

/-- Restricted Lebesgue measure on `(0, 1)`. -/
@[expose] def iooMeasure : Measure (Set.Ioo (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap Subtype.val

/-- Definitional unfolding lemma for `MeasureTheory.Lp.iooMeasure`. -/
theorem iooMeasure_def : iooMeasure = (volume : Measure ℝ).comap Subtype.val := rfl

private lemma isFiniteMeasure_iooMeasure : IsFiniteMeasure iooMeasure := by
  refine ⟨?_⟩
  rw [iooMeasure_def, (isOpen_Ioo.isOpenEmbedding_subtypeVal).measurableEmbedding.comap_apply,
    Set.image_univ, Subtype.range_coe, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

private lemma nullSingletonClass_iooMeasure : NullSingletonClass iooMeasure := by
  refine ⟨fun x ↦ ?_⟩
  rw [iooMeasure_def, (isOpen_Ioo.isOpenEmbedding_subtypeVal).measurableEmbedding.comap_apply]
  simp

private lemma isOpenPosMeasure_iooMeasure : Measure.IsOpenPosMeasure iooMeasure := by
  rw [iooMeasure_def]
  exact Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- The coordinate inclusion `x ↦ x.1` in `Lp ℝ ∞ iooMeasure` on `(0, 1)`. -/
@[expose] def iooValLinfty : Lp ℝ ∞ iooMeasure :=
  (memLp_top_of_bound continuous_subtype_val.aestronglyMeasurable 1
    (Eventually.of_forall fun x : Set.Ioo (0 : ℝ) 1 ↦ by
      rw [Real.norm_eq_abs, abs_of_pos x.2.1]
      exact x.2.2.le)).toLp Subtype.val

/-- Definitional unfolding lemma for `MeasureTheory.Lp.iooValLinfty`. -/
theorem iooValLinfty_def :
    iooValLinfty =
      (memLp_top_of_bound continuous_subtype_val.aestronglyMeasurable 1
        (Eventually.of_forall fun x : Set.Ioo (0 : ℝ) 1 ↦ by
          rw [Real.norm_eq_abs, abs_of_pos x.2.1]
          exact x.2.2.le)).toLp Subtype.val := rfl

private lemma coeFn_iooValLinfty :
    (iooValLinfty : Set.Ioo (0 : ℝ) 1 → ℝ) =ᵐ[iooMeasure] Subtype.val := by
  rw [iooValLinfty_def]
  exact MemLp.coeFn_toLp _

private lemma essentialImage_iooValLinfty :
    essentialImage iooValLinfty = Set.Icc (0 : ℝ) 1 := by
  have hopen : Measure.IsOpenPosMeasure iooMeasure := isOpenPosMeasure_iooMeasure
  rw [essentialImage_eq_closure_range_of_ae_eq continuous_subtype_val coeFn_iooValLinfty,
    Subtype.range_coe]
  exact closure_Ioo zero_ne_one

/-- Positive continuous-multiplication witness on `(0, 1)` (finite atomless open-positive measure):
`essentialSpectrum ℝ (mulOp iooValLinfty) = [0, 1]` for all `1 ≤ p ≤ ∞`. -/
theorem essentialSpectrum_mulOp_iooValLinfty {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ContinuousLinearMap.essentialSpectrum ℝ
        (mulOp (E := ℝ) (p := p) iooValLinfty) = Set.Icc (0 : ℝ) 1 := by
  have hnull : NullSingletonClass iooMeasure := nullSingletonClass_iooMeasure
  have hopen : Measure.IsOpenPosMeasure iooMeasure := isOpenPosMeasure_iooMeasure
  have hfin : IsFiniteMeasure iooMeasure := isFiniteMeasure_iooMeasure
  rw [essentialSpectrum_mulOp_eq_essentialImage_of_ae_eq continuous_subtype_val coeFn_iooValLinfty,
    essentialImage_iooValLinfty]

/-- Positive continuous-multiplication spectrum witness on `(0, 1)`:
`spectrum ℝ (mulOp iooValLinfty) = [0, 1]` for all `1 ≤ p ≤ ∞`. -/
theorem spectrum_mulOp_iooValLinfty {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    spectrum ℝ (mulOp (E := ℝ) (p := p) iooValLinfty) = Set.Icc (0 : ℝ) 1 := by
  have hfin : IsFiniteMeasure iooMeasure := isFiniteMeasure_iooMeasure
  rw [spectrum_mulOp_eq_essentialImage, essentialImage_iooValLinfty]

private lemma coeFn_unitIccIndicatorLinfty :
    (unitIccIndicatorLinfty : ℝ → ℝ) =ᵐ[volume] (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) := by
  rw [unitIccIndicatorLinfty_def]
  exact indicatorConstLp_coeFn

private lemma unitIcc_continuousOn_setup :
    let s : Set ℝ := Set.Ioo 0 1 ∪ (Set.Iio 0 ∪ Set.Ioi 1)
    let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    IsOpen s ∧ (volume : Measure ℝ) sᶜ = 0 ∧
      (∀ U : Set ℝ, IsOpen U → U ⊆ s → U.Nonempty → (volume : Measure ℝ) U ≠ 0) ∧
      ContinuousOn f s := by
  intro s f
  have hs_open : IsOpen s := isOpen_Ioo.union (isOpen_Iio.union isOpen_Ioi)
  have hs_compl : sᶜ = ({0, 1} : Set ℝ) := by
    ext x
    simp only [s, Set.mem_compl_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and, not_lt]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        exact le_antisymm h3 (h1 (lt_of_le_of_ne h2 (Ne.symm hx0)))
    · rintro (rfl | rfl) <;> norm_num
  have hs_full : (volume : Measure ℝ) sᶜ = 0 := by
    rw [hs_compl]
    exact (Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume
  have hpos : ∀ U : Set ℝ, IsOpen U → U ⊆ s → U.Nonempty → (volume : Measure ℝ) U ≠ 0 :=
    fun U hU _ hUne ↦ (hU.measure_pos volume hUne).ne'
  have hf_cont : ContinuousOn f s := by
    intro x hx
    rcases hx with hx01 | hx0 | hx1
    · have hU : s ∩ Set.Ioo 0 1 ∈ 𝓝[s] x :=
        inter_mem_nhdsWithin s (isOpen_Ioo.mem_nhds hx01)
      refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ ↦ (1 : ℝ)) s x).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hU] with y hy
        exact Set.indicator_of_mem (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy.2.1.le, hy.2.2.le⟩) _
      · exact Set.indicator_of_mem
          (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx01.1.le, hx01.2.le⟩) _
    · have hU : s ∩ Set.Iio 0 ∈ 𝓝[s] x :=
        inter_mem_nhdsWithin s (isOpen_Iio.mem_nhds hx0)
      refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) s x).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hU] with y hy
        exact Set.indicator_of_notMem
          (fun (h0 : y ∈ Set.Icc (0 : ℝ) 1) ↦ not_le.mpr hy.2 h0.1) _
      · exact Set.indicator_of_notMem
          (fun (h0 : x ∈ Set.Icc (0 : ℝ) 1) ↦ not_le.mpr hx0 h0.1) _
    · have hU : s ∩ Set.Ioi 1 ∈ 𝓝[s] x :=
        inter_mem_nhdsWithin s (isOpen_Ioi.mem_nhds hx1)
      refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) s x).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hU] with y hy
        exact Set.indicator_of_notMem
          (fun (h0 : y ∈ Set.Icc (0 : ℝ) 1) ↦ not_le.mpr hy.2 h0.2) _
      · exact Set.indicator_of_notMem
          (fun (h0 : x ∈ Set.Icc (0 : ℝ) 1) ↦ not_le.mpr hx1 h0.2) _
  exact ⟨hs_open, hs_full, hpos, hf_cont⟩

private lemma essentialImage_unitIccIndicatorLinfty :
    essentialImage unitIccIndicatorLinfty = ({0, 1} : Set ℝ) := by
  obtain ⟨hs_open, hs_full, hpos, hf_cont⟩ := unitIcc_continuousOn_setup
  let s : Set ℝ := Set.Ioo 0 1 ∪ (Set.Iio 0 ∪ Set.Ioi 1)
  let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
  rw [essentialImage_eq_closure_image_of_continuousOn hs_open hs_full hpos hf_cont
    coeFn_unitIccIndicatorLinfty]
  have him : f '' s = ({0, 1} : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simp [f, Set.indicator_of_mem hx]
      · simp [f, Set.indicator_of_notMem hx]
    · rintro (rfl | rfl)
      · refine ⟨(-1 : ℝ), Or.inr (Or.inl (by norm_num)), ?_⟩
        simp [f]
      · refine ⟨(1 / 2 : ℝ), Or.inl ⟨by norm_num, by norm_num⟩, ?_⟩
        simp only [f, Set.indicator_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)]
  rw [him]
  exact (Set.toFinite ({0, 1} : Set ℝ)).isClosed.closure_eq

/-- Positive witness on `(ℝ, volume)`: `essentialSpectrum ℝ (mulOp unitIccIndicatorLinfty) = {0, 1}`
for all `1 ≤ p ≤ ∞`. -/
theorem essentialSpectrum_mulOp_unitIccIndicatorLinfty {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ContinuousLinearMap.essentialSpectrum ℝ
        (mulOp (E := ℝ) (p := p) unitIccIndicatorLinfty) = ({0, 1} : Set ℝ) := by
  obtain ⟨hs_open, hs_full, hpos, hf_cont⟩ := unitIcc_continuousOn_setup
  rw [essentialSpectrum_mulOp_eq_essentialImage_of_continuousOn hs_open hs_full hpos hf_cont
    coeFn_unitIccIndicatorLinfty, essentialImage_unitIccIndicatorLinfty]

/-- Spectrum of `mulOp unitIccIndicatorLinfty` on `Lp ℝ p volume`: `{0, 1}` for all `1 ≤ p ≤ ∞`. -/
theorem spectrum_mulOp_unitIccIndicatorLinfty {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    spectrum ℝ (mulOp (E := ℝ) (p := p) unitIccIndicatorLinfty) = ({0, 1} : Set ℝ) := by
  rw [spectrum_mulOp_eq_essentialImage, essentialImage_unitIccIndicatorLinfty]

/-- Sharpness witness showing `[NullSingletonClass μ]` cannot be dropped from
`essentialSpectrum_mulOp_eq_essentialImage`: on `Unit` with counting measure `μ = Measure.count`
(which satisfies `[T2Space Unit]`, `[OpensMeasurableSpace Unit]`, `[Measure.IsOpenPosMeasure μ]`,
and `[IsFiniteMeasure μ]`), the continuous symbol `1 : Lp ℝ ∞ μ` has `essentialImage = {1}`, yet
`essentialSpectrum ℝ (mulOp (E := ℝ) (p := 2) 1) = ∅`. -/
theorem exists_essentialSpectrum_mulOp_ne_essentialImage_unit_count :
    ∃ a : Lp ℝ ∞ (Measure.count : Measure Unit),
      Continuous (a : Unit → ℝ) ∧
      essentialImage a = ({1} : Set ℝ) ∧
      ContinuousLinearMap.essentialSpectrum ℝ
        (mulOp (E := ℝ) (p := 2) a) = ∅ ∧
      ContinuousLinearMap.essentialSpectrum ℝ
        (mulOp (E := ℝ) (p := 2) a) ≠ essentialImage a := by
  let μ : Measure Unit := Measure.count
  let a : Lp ℝ ∞ μ := (1 : Lp ℝ ∞ μ)
  have ha_cont : Continuous (a : Unit → ℝ) := continuous_of_discreteTopology
  have ha_ae : (a : Unit → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := coeFn_one
  have him : essentialImage a = ({1} : Set ℝ) := by
    rw [essentialImage_eq_closure_range_of_ae_eq continuous_const ha_ae]
    simp
  have hfin : FiniteDimensional ℝ (Lp ℝ 2 μ) := by
    let φ : Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f ()
        map_add' := fun f g ↦ by
          have h := coeFn_add f g
          rw [EventuallyEq] at h
          exact (Measure.ae_count_iff.mp h) ()
        map_smul' := fun c f ↦ by
          have h := coeFn_smul c f
          rw [EventuallyEq] at h
          exact (Measure.ae_count_iff.mp h) () }
    have hinj : Function.Injective φ := fun f g hfg ↦ Lp.ext <| by
      rw [EventuallyEq, Measure.ae_count_iff]
      rintro ⟨⟩
      exact hfg
    exact FiniteDimensional.of_injective φ hinj
  have hess : ContinuousLinearMap.essentialSpectrum ℝ (mulOp (E := ℝ) (p := 2) a) = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false, ContinuousLinearMap.mem_essentialSpectrum_iff,
      not_not]
    exact ContinuousLinearMap.isFredholm_of_finiteDimensional _
  exact ⟨a, ha_cont, him, hess, by rw [hess, him]; simp⟩

/-- Sharpness witness on `(ℝ, Measure.dirac 0)`: for `a = 1 : Lp ℝ ∞ (Measure.dirac 0)`,
`essentialSpectrum ℝ (mulOp (E := ℝ) (p := 2) a) = ∅ ≠ {1} = essentialImage a`. -/
theorem essentialSpectrum_mulOp_one_dirac_ne :
    ContinuousLinearMap.essentialSpectrum ℝ
        (mulOp (E := ℝ) (p := 2) (1 : Lp ℝ ∞ (Measure.dirac (0 : ℝ)))) = ∅ ∧
      essentialImage (1 : Lp ℝ ∞ (Measure.dirac (0 : ℝ))) = ({1} : Set ℝ) := by
  let μ : Measure ℝ := Measure.dirac (0 : ℝ)
  have h1_ae : ((1 : Lp ℝ ∞ μ) : ℝ → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := coeFn_one
  have him : essentialImage (1 : Lp ℝ ∞ μ) = ({1} : Set ℝ) := by
    ext z
    rw [mem_essentialImage_iff_of_ae_eq h1_ae]
    constructor
    · intro hz
      by_contra hne
      have hpos : 0 < ‖(1 : ℝ) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have h0 := hz (‖(1 : ℝ) - z‖) hpos
      apply h0
      rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_const)]
      simp [Set.indicator_of_notMem]
    · rintro rfl ε hε
      rw [Measure.dirac_apply' _ (measurableSet_lt measurable_const measurable_const)]
      simp [hε]
  have hfin : FiniteDimensional ℝ (Lp ℝ 2 μ) := by
    let φ : Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f 0
        map_add' := fun f g ↦ by
          have h : (f + g : Lp ℝ 2 (Measure.dirac (0 : ℝ))) =ᵐ[Measure.dirac 0]
              fun x ↦ f x + g x := coeFn_add f g
          simpa only [EventuallyEq, ae_dirac_eq, Filter.eventually_pure] using h
        map_smul' := fun c f ↦ by
          have h : (c • f : Lp ℝ 2 (Measure.dirac (0 : ℝ))) =ᵐ[Measure.dirac 0]
              fun x ↦ c • f x := coeFn_smul c f
          simpa only [EventuallyEq, ae_dirac_eq, Filter.eventually_pure,
            RingHom.id_apply] using h }
    have hinj : Function.Injective φ := fun f g hfg ↦ Lp.ext <| by
      have h0 : (f : ℝ → ℝ) 0 = (g : ℝ → ℝ) 0 := hfg
      change (f : ℝ → ℝ) =ᵐ[Measure.dirac 0] (g : ℝ → ℝ)
      simpa only [EventuallyEq, ae_dirac_eq, Filter.eventually_pure] using h0
    exact FiniteDimensional.of_injective φ hinj
  refine ⟨?_, him⟩
  ext z
  simp only [Set.mem_empty_iff_false, iff_false, ContinuousLinearMap.mem_essentialSpectrum_iff,
    not_not]
  exact ContinuousLinearMap.isFredholm_of_finiteDimensional _

end MeasureTheory.Lp

namespace ContinuousLinearMap

/-- Concrete block-diagonal and reducing-subspace spectral separation witness on
`H := WithLp 2 (ℝ × Lp ℝ 2 (volume : Measure ℝ))`:
for `T := blockOp ((2 : ℝ) • 1) 0 0 (Lp.mulOp Lp.unitIccIndicatorLinfty)` and the
1-dimensional reducing subspace `M = span {toLp 2 (1, 0)}`, we have
`essentialSpectrum ℝ T = {0, 1}`, `spectrum ℝ T = {0, 1, 2}`, and `2 ∈ spectrum ℝ T \
essentialSpectrum ℝ T`, matching the reducing-subspace spectral decomposition. -/
theorem blockOp_reducing_spectral_witness :
    let H := WithLp 2 (ℝ × MeasureTheory.Lp ℝ 2 (volume : Measure ℝ))
    let A : ℝ →L[ℝ] ℝ := (2 : ℝ) • 1
    let D : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
        MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
      MeasureTheory.Lp.mulOp (E := ℝ) (p := 2) MeasureTheory.Lp.unitIccIndicatorLinfty
    let T : H →L[ℝ] H := blockOp A 0 0 D
    let M : Submodule ℝ H :=
      Submodule.span ℝ {WithLp.toLp 2 (1, (0 : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)))}
    M.IsReducing (T : Module.End ℝ H) ∧
      essentialSpectrum ℝ T = ({0, 1} : Set ℝ) ∧
      spectrum ℝ T = ({0, 1, 2} : Set ℝ) ∧
      (2 : ℝ) ∈ spectrum ℝ T \ essentialSpectrum ℝ T := by
  intro H A D T M
  have hM_inv : ∀ x ∈ M, T x ∈ M := by
    rintro x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Submodule.mem_span_singleton]
    refine ⟨2 * c, ?_⟩
    rw [map_smul]
    have hv : T (WithLp.toLp 2 (1, (0 : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)))) =
        (2 : ℝ) • WithLp.toLp 2 (1, 0) := by
      dsimp only [T, A]
      rw [blockOp_apply, ← WithLp.toLp_smul]
      refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
      · simp
      · simp
    rw [hv, smul_smul, mul_comm]
  have hT_sa : IsSelfAdjoint T := by
    rw [isSelfAdjoint_blockOp_iff]
    refine ⟨?_, ?_, by simp⟩
    · rw [isSelfAdjoint_iff', map_smul, adjoint_one]
    · rw [isSelfAdjoint_iff', eq_comm, eq_adjoint_iff]
      intro f g
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [MeasureTheory.Lp.coeFn_mulOp MeasureTheory.Lp.unitIccIndicatorLinfty f,
        MeasureTheory.Lp.coeFn_mulOp MeasureTheory.Lp.unitIccIndicatorLinfty g] with x hf hg
      change ⟪(MeasureTheory.Lp.mulOp MeasureTheory.Lp.unitIccIndicatorLinfty f :
        ℝ → ℝ) x, (g : ℝ → ℝ) x⟫_ℝ = ⟪(f : ℝ → ℝ) x, (MeasureTheory.Lp.mulOp
        MeasureTheory.Lp.unitIccIndicatorLinfty g : ℝ → ℝ) x⟫_ℝ
      rw [hf, hg]
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
  have hred : M.IsReducing (T : Module.End ℝ H) := hT_sa.isReducing_of_forall_mem hM_inv
  have hessA : essentialSpectrum ℝ A = ∅ := by
    ext z
    simp only [Set.mem_empty_iff_false, iff_false, mem_essentialSpectrum_iff, not_not]
    exact isFredholm_of_finiteDimensional _
  have hspecA : spectrum ℝ A = ({2} : Set ℝ) := by
    ext z
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Set.mem_singleton_iff, A]
    have heq : z • (1 : ℝ →L[ℝ] ℝ) - (2 : ℝ) • 1 = (z - 2) • (1 : ℝ →L[ℝ] ℝ) := by
      refine ContinuousLinearMap.ext fun r ↦ ?_
      simp [sub_mul]
    rw [heq]
    constructor
    · intro hnu
      by_contra hne
      apply hnu
      have hnz : z - 2 ≠ 0 := sub_ne_zero.mpr hne
      exact ⟨⟨(z - 2) • 1, (z - 2)⁻¹ • 1,
        ContinuousLinearMap.ext fun r ↦ by simp [hnz],
        ContinuousLinearMap.ext fun r ↦ by simp [hnz]⟩, rfl⟩
    · rintro rfl ⟨u, hu⟩
      have h0 : u.val 1 = 0 := by
        simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) hu
      have h1 : u.inv (u.val 1) = 1 := DFunLike.congr_fun u.inv_val 1
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
  have hessT : essentialSpectrum ℝ T = ({0, 1} : Set ℝ) := by
    rw [show T = blockOp A 0 0 D from rfl, essentialSpectrum_blockOp_diag, hessA, empty_union]
    exact MeasureTheory.Lp.essentialSpectrum_mulOp_unitIccIndicatorLinfty
  have hspecT : spectrum ℝ T = ({0, 1, 2} : Set ℝ) := by
    rw [show T = blockOp A 0 0 D from rfl, spectrum_blockOp_diag, hspecA,
      MeasureTheory.Lp.spectrum_mulOp_unitIccIndicatorLinfty]
    ext x
    simp
  refine ⟨hred, hessT, hspecT, ?_⟩
  rw [hessT, hspecT]
  norm_num

end ContinuousLinearMap

end Witnesses

end
