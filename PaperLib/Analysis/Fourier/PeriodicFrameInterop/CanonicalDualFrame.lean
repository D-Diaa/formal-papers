module

public import TauCeti.Analysis.InnerProductSpace.Frame
public import TauCeti.Analysis.Fourier.Adjoint
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Frame Operator, Canonical Dual Reconstruction, and Fourier Adjoint Interop

Bridge connecting finite-indexed frames (`TauCeti.Analysis.InnerProductSpace.Frame`),
infinite-dimensional Hilbert frames and canonical dual frames
(`PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame`), Loewner positive-operator theory
(`Mathlib.Analysis.InnerProductSpace.Positive`), and operator-valued Fourier adjoints
(`TauCeti.Analysis.Fourier.Adjoint`).

## Main declarations

- **Finite-to-Hilbert frame interop**:
  `isBesselFamily_of_fintype`, `euclideanToLpTwo`, `euclideanToLpTwo_apply`,
  `euclideanToLpTwo_symm_apply`, `euclideanToLpTwo_single`, `euclideanToLpTwo_symm_single`,
  `analysisCLM_apply_eq_euclideanToLpTwo`, `analysisCLM_eq_comp_analysisMap`,
  `synthesisCLM_euclideanToLpTwo`, `synthesisCLM_apply_eq_synthesisMap_symm`,
  `synthesisCLM_eq_synthesisMap_comp_symm`, `frameCLM_apply_eq_tauCeti_frameOperator`,
  `frameCLM_eq_tauCeti_frameOperator`, `analysisCLM_synthesisCLM_euclideanToLpTwo`,
  `gramOperator_toCLM_eq_conj`, `adjoint_analysisCLM_eq_synthesisCLM`,
  `adjoint_synthesisCLM_eq_analysisCLM`, `adjoint_analysisMap_eq_synthesisMap`,
  `adjoint_synthesisMap_eq_analysisMap`, `isHilbertFrame_iff_fintype_bounds`.
- **Positive self-adjointness & Loewner bounds**:
  `loewner_bounds_iff_re_inner`, `loewner_bounds_frameCLM_iff`,
  `isHilbertFrame_iff_frameCLM_loewner`, `frameOperator_posSelfAdjoint_bounds`,
  `tauCeti_frameOperator_loewner_bounds`.
- **Canonical dual reconstruction & involution**:
  `hasSum_primal_dualFamily`, `hasSum_dualFamily_primal`, `canonicalDualFrame_reconstruction`,
  `frameEquiv_dualFamily`, `dualFamily_dualFamily`.
- **Parseval, tight frames & Naimark dilation**:
  `isParsevalFrame_iff_frameBounds_one`, `isParsevalFrame_iff_forall_hasSum_norm_sq`,
  `isParsevalFrame_of_forall_hasSum`, `isParsevalFrame_tfae`,
  `isTightFrame_iff_frameCLM_eq_smul_one`, `isParsevalFrame_inv_sqrt_smul`,
  `hasOrthogonalProjection_range_linearIsometry`,
  `range_starProjection_eq_linearIsometry_adjoint`, `naimark_dilation_of_isParsevalFrame`,
  `isParsevalFrame_of_hilbertBasis_adjoint`, `isParsevalFrame_of_orthonormal_projection`,
  `isParsevalFrame_iff_naimark_dilation`.
- **Operator-valued Fourier adjoint interop**:
  `fourier_synthesisCLM_eq_adjoint_fourier_analysisCLM`,
  `fourier_analysisCLM_eq_adjoint_fourier_synthesisCLM`,
  `isSelfAdjoint_fourier_of_hermitian_symm`, `isSelfAdjoint_fourier_of_even_isSelfAdjoint`,
  `isSelfAdjoint_fourier_frameCLM_of_even`.
- **Concrete examples**:
  `normalizedMercedesBenzFrame`, `isParsevalFrame_normalizedMercedesBenzFrame`,
  `frameCLM_normalizedMercedesBenzFrame_eq_one`, `naimark_dilation_normalizedMercedesBenzFrame`,
  `not_isRieszBasis_normalizedMercedesBenzFrame`, `diagTwoFrame`, `isHilbertFrame_diagTwoFrame`,
  `frameCLM_diagTwoFrame_apply`, `frameEquiv_symm_diagTwoFrame_apply`, `dualFamily_diagTwoFrame`,
  `diagTwoFrame_posSelfAdjoint_and_reconstruction`, `exists_infiniteDimensional_parsevalFrame`.
-/

public noncomputable section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp FourierTransform

namespace Analysis.FourierFrameInterop

/-! ### Section 1: Finite-to-Hilbert Frame Interop -/

section FiniteInterop

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every finite indexed family `v : ι → H` is a Bessel family with Bessel bound
`∑ i, ‖v i‖ ^ 2`. -/
theorem isBesselFamily_of_fintype [Fintype ι] (v : ι → H) :
    IsBesselFamily 𝕜 v (∑ i, ‖v i‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun x ↦
    ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ (‖v i‖ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (v i) x) 2
    _ = ‖v i‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2

private lemma memℓp_two_of_finite [Finite ι] (a : ι → 𝕜) : Memℓp a 2 :=
  memℓp_gen Summable.of_finite

/-- Explicit linear isometric equivalence between `EuclideanSpace 𝕜 ι` and `lp (fun _ : ι ↦ 𝕜) 2`
for a finite index type `ι`. -/
def euclideanToLpTwo [Fintype ι] :
    EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 where
  toFun a := ⟨fun i ↦ a i, memℓp_two_of_finite fun i ↦ a i⟩
  invFun c := WithLp.toLp 2 fun i ↦ c i
  left_inv a := by ext i; rfl
  right_inv c := by ext i; rfl
  map_add' a b := by ext i; rfl
  map_smul' r a := by ext i; rfl
  norm_map' a := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hl : ‖(⟨fun i ↦ a i, memℓp_two_of_finite fun i ↦ a i⟩ :
        lp (fun _ : ι ↦ 𝕜) 2)‖ ^ 2 = ‖a‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity)
        (⟨fun i ↦ a i, memℓp_two_of_finite fun i ↦ a i⟩ : lp (fun _ : ι ↦ 𝕜) 2)
      rw [h2] at hn
      simp only [Real.rpow_two, tsum_fintype] at hn
      rw [hn, EuclideanSpace.norm_sq_eq]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hl

/-- Definitional equation for `euclideanToLpTwo`. -/
theorem euclideanToLpTwo_def [Fintype ι] :
    (euclideanToLpTwo : EuclideanSpace 𝕜 ι → lp (fun _ : ι ↦ 𝕜) 2) =
      fun a ↦ ⟨fun i ↦ a i, memℓp_gen Summable.of_finite⟩ := by rfl

/-- Coordinate evaluation for `euclideanToLpTwo`. -/
@[simp]
theorem euclideanToLpTwo_apply [Fintype ι] (a : EuclideanSpace 𝕜 ι) (i : ι) :
    (euclideanToLpTwo a : ι → 𝕜) i = a i := by rfl

/-- Coordinate evaluation for `euclideanToLpTwo.symm`. -/
@[simp]
theorem euclideanToLpTwo_symm_apply [Fintype ι] (c : lp (fun _ : ι ↦ 𝕜) 2) (i : ι) :
    (euclideanToLpTwo.symm c : EuclideanSpace 𝕜 ι) i = c i := by rfl

/-- `euclideanToLpTwo` sends standard basis vectors `EuclideanSpace.single` to `lp.single`. -/
@[simp]
theorem euclideanToLpTwo_single [Fintype ι] [DecidableEq ι] (i : ι) (c : 𝕜) :
    euclideanToLpTwo (EuclideanSpace.single i c) = lp.single 2 i c := by
  ext j
  simp [EuclideanSpace.single, PiLp.single_apply, lp.single_apply, Pi.single_apply]

/-- `euclideanToLpTwo.symm` sends `lp.single` to `EuclideanSpace.single`. -/
@[simp]
theorem euclideanToLpTwo_symm_single [Fintype ι] [DecidableEq ι] (i : ι) (c : 𝕜) :
    euclideanToLpTwo.symm (lp.single 2 i c) = EuclideanSpace.single i c := by
  rw [LinearIsometryEquiv.symm_apply_eq, euclideanToLpTwo_single]

/-- For a finite Bessel family, `hv.analysisCLM` intertwines `TauCeti.analysisMap` via
`euclideanToLpTwo`. -/
theorem analysisCLM_apply_eq_euclideanToLpTwo [Fintype ι] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (x : H) :
    hv.analysisCLM x = euclideanToLpTwo (TauCeti.analysisMap 𝕜 v x) := by
  ext i
  simp [IsBesselFamily.analysisCLM_apply, TauCeti.analysisMap_apply]

/-- On finite-dimensional `H`, `hv.analysisCLM` factors through `TauCeti.analysisMap 𝕜 v`. -/
theorem analysisCLM_eq_comp_analysisMap [Fintype ι] [FiniteDimensional 𝕜 H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    hv.analysisCLM =
      ((euclideanToLpTwo (𝕜 := 𝕜) (ι := ι)) :
        EuclideanSpace 𝕜 ι →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2).comp
        (TauCeti.analysisMap 𝕜 v).toContinuousLinearMap := by
  ext x i
  simp [analysisCLM_apply_eq_euclideanToLpTwo]

/-- For a finite Bessel family in a complete space `H`, `hv.synthesisCLM` intertwines
`TauCeti.synthesisMap` via `euclideanToLpTwo`. -/
theorem synthesisCLM_euclideanToLpTwo [Fintype ι] [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (a : EuclideanSpace 𝕜 ι) :
    hv.synthesisCLM (euclideanToLpTwo a) = TauCeti.synthesisMap 𝕜 v a := by
  rw [TauCeti.synthesisMap_apply]
  have hsum := hv.hasSum_synthesisCLM (euclideanToLpTwo a)
  simp only [euclideanToLpTwo_apply] at hsum
  exact hsum.unique (hasSum_fintype _)

/-- `hv.synthesisCLM` factors through `TauCeti.synthesisMap` and `euclideanToLpTwo.symm`. -/
theorem synthesisCLM_apply_eq_synthesisMap_symm [Fintype ι] [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    hv.synthesisCLM c = TauCeti.synthesisMap 𝕜 v (euclideanToLpTwo.symm c) := by
  simpa using synthesisCLM_euclideanToLpTwo hv (euclideanToLpTwo.symm c)

/-- For a finite family in a complete space `H`, `hv.synthesisCLM` equals the composition of
`TauCeti.synthesisMap` and `euclideanToLpTwo.symm`. -/
theorem synthesisCLM_eq_synthesisMap_comp_symm [Fintype ι]
    [CompleteSpace H] {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    hv.synthesisCLM =
      (TauCeti.synthesisMap 𝕜 v).toContinuousLinearMap.comp
        ((euclideanToLpTwo (𝕜 := 𝕜) (ι := ι)).symm :
          lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] EuclideanSpace 𝕜 ι) := by
  ext c
  exact synthesisCLM_apply_eq_synthesisMap_symm hv c

/-- Pointwise agreement of `hv.frameCLM` and `TauCeti.frameOperator` for finite families. -/
theorem frameCLM_apply_eq_tauCeti_frameOperator [Fintype ι] [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (x : H) :
    hv.frameCLM x = TauCeti.frameOperator 𝕜 v x :=
  hv.frameCLM_apply_eq_tauCeti_frameOperator x

/-- On finite-dimensional `H`, `hv.frameCLM` equals `TauCeti.frameOperator 𝕜 v` as a continuous
linear map. -/
theorem frameCLM_eq_tauCeti_frameOperator [Fintype ι] [FiniteDimensional 𝕜 H] [CompleteSpace H]
    {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    hv.frameCLM = (TauCeti.frameOperator 𝕜 v).toContinuousLinearMap := by
  ext x
  exact hv.frameCLM_apply_eq_tauCeti_frameOperator x

/-- For a finite Bessel family in a complete space `H`,
`hv.analysisCLM (hv.synthesisCLM (euclideanToLpTwo a))` equals
`euclideanToLpTwo (TauCeti.gramOperator 𝕜 v a)`. -/
theorem analysisCLM_synthesisCLM_euclideanToLpTwo [Fintype ι] [CompleteSpace H] {v : ι → H}
    {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (a : EuclideanSpace 𝕜 ι) :
    hv.analysisCLM (hv.synthesisCLM (euclideanToLpTwo a)) =
      euclideanToLpTwo (TauCeti.gramOperator 𝕜 v a) := by
  rw [synthesisCLM_euclideanToLpTwo, analysisCLM_apply_eq_euclideanToLpTwo,
    TauCeti.gramOperator_def, LinearMap.comp_apply]

/-- Conjugating `hv.analysisCLM.comp hv.synthesisCLM` by `euclideanToLpTwo` yields
`TauCeti.gramOperator 𝕜 v` for any finite Bessel family in a complete space `H`. -/
theorem gramOperator_toCLM_eq_conj [Fintype ι] [CompleteSpace H]
    {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    (TauCeti.gramOperator 𝕜 v).toContinuousLinearMap =
      ((euclideanToLpTwo (𝕜 := 𝕜) (ι := ι)).symm :
        lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] EuclideanSpace 𝕜 ι).comp
        ((hv.analysisCLM.comp hv.synthesisCLM).comp
          ((euclideanToLpTwo (𝕜 := 𝕜) (ι := ι)) :
            EuclideanSpace 𝕜 ι →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2)) := by
  ext a i
  simp [analysisCLM_synthesisCLM_euclideanToLpTwo]

/-- Adjoint identity `hv.analysisCLM.adjoint = hv.synthesisCLM`. -/
theorem adjoint_analysisCLM_eq_synthesisCLM [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    hv.analysisCLM.adjoint = hv.synthesisCLM :=
  hv.synthesisCLM_def.symm

/-- Adjoint identity `hv.synthesisCLM.adjoint = hv.analysisCLM`. -/
theorem adjoint_synthesisCLM_eq_analysisCLM [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) :
    hv.synthesisCLM.adjoint = hv.analysisCLM :=
  hv.adjoint_synthesisCLM

/-- Intertwining between `LinearMap.adjoint (TauCeti.analysisMap 𝕜 v)` and `hv.analysisCLM.adjoint`
on finite-dimensional spaces. -/
theorem adjoint_analysisMap_eq_synthesisMap [Fintype ι] [FiniteDimensional 𝕜 H] [CompleteSpace H]
    {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    LinearMap.adjoint (TauCeti.analysisMap 𝕜 v) = TauCeti.synthesisMap 𝕜 v ∧
      (hv.analysisCLM.adjoint : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) ∘ₗ
          euclideanToLpTwo.toLinearMap =
        LinearMap.adjoint (TauCeti.analysisMap 𝕜 v) := by
  refine ⟨TauCeti.adjoint_analysisMap v, ?_⟩
  ext a
  rw [TauCeti.adjoint_analysisMap]
  simpa [hv.synthesisCLM_def] using synthesisCLM_euclideanToLpTwo hv a

/-- Intertwining between `LinearMap.adjoint (TauCeti.synthesisMap 𝕜 v)` and
`hv.synthesisCLM.adjoint` on finite-dimensional spaces. -/
theorem adjoint_synthesisMap_eq_analysisMap [Fintype ι] [FiniteDimensional 𝕜 H] [CompleteSpace H]
    {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    LinearMap.adjoint (TauCeti.synthesisMap 𝕜 v) = TauCeti.analysisMap 𝕜 v ∧
      euclideanToLpTwo.symm.toLinearMap ∘ₗ
          (hv.synthesisCLM.adjoint : H →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) =
        LinearMap.adjoint (TauCeti.synthesisMap 𝕜 v) := by
  refine ⟨TauCeti.adjoint_synthesisMap v, ?_⟩
  ext x i
  rw [TauCeti.adjoint_synthesisMap, hv.adjoint_synthesisCLM]
  simp [analysisCLM_apply_eq_euclideanToLpTwo]

/-- Finite-family frame characterization in terms of the quadratic form of
`TauCeti.frameOperator`. -/
theorem isHilbertFrame_iff_fintype_bounds [Fintype ι] {v : ι → H} {A B : ℝ} :
    IsHilbertFrame 𝕜 v A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x : H,
        A * ‖x‖ ^ 2 ≤ RCLike.re ⟪TauCeti.frameOperator 𝕜 v x, x⟫_𝕜 ∧
          RCLike.re ⟪TauCeti.frameOperator 𝕜 v x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2 := by
  simp only [isHilbertFrame_iff, TauCeti.re_inner_frameOperator_apply_self, tsum_fintype,
    Summable.of_finite, true_and]

end FiniteInterop

/-! ### Section 2: Positive Self-Adjointness, Loewner Bounds, and Positive Invertibility -/

section LoewnerAndBounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma isSymmetric_ofReal_smul_one (r : ℝ) :
    ((r : 𝕜) • (1 : H →L[𝕜] H)).IsSymmetric :=
  (LinearMap.IsSymmetric.one (𝕜 := 𝕜) (E := H)).smul (RCLike.conj_ofReal r)

private lemma re_inner_ofReal_smul_one_self (r : ℝ) (x : H) :
    RCLike.re ⟪((r : 𝕜) • (1 : H →L[𝕜] H)) x, x⟫_𝕜 = r * ‖x‖ ^ 2 := by
  simp only [smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal, RCLike.mul_re,
    RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, inner_self_eq_norm_sq]

/-- A symmetric operator `T : H →L[𝕜] H` satisfies two-sided Loewner bounds
`(A : 𝕜) • 1 ≤ T ≤ (B : 𝕜) • 1` iff its real quadratic form satisfies
`A * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2` for all `x : H`. -/
theorem loewner_bounds_iff_re_inner {T : H →L[𝕜] H} (hT : T.IsSymmetric) {A B : ℝ} :
    ((A : 𝕜) • (1 : H →L[𝕜] H) ≤ T ∧ T ≤ (B : 𝕜) • (1 : H →L[𝕜] H)) ↔
      ∀ x : H, A * ‖x‖ ^ 2 ≤ RCLike.re ⟪T x, x⟫_𝕜 ∧ RCLike.re ⟪T x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2 := by
  constructor
  · rintro ⟨hAT, hTB⟩ x
    have h1 := hAT.2 x
    have h2 := hTB.2 x
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
      re_inner_ofReal_smul_one_self, sub_nonneg] at h1 h2
    exact ⟨h1, h2⟩
  · intro h
    refine ⟨⟨hT.sub (isSymmetric_ofReal_smul_one A), fun x ↦ ?_⟩,
      ⟨(isSymmetric_ofReal_smul_one B).sub hT, fun x ↦ ?_⟩⟩
    · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
        re_inner_ofReal_smul_one_self, sub_nonneg]
      exact (h x).1
    · simp only [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub,
        re_inner_ofReal_smul_one_self, sub_nonneg]
      exact (h x).2

/-- Two-sided Loewner bounds on `hv.frameCLM` in terms of the frame quadratic form bounds. -/
theorem loewner_bounds_frameCLM_iff [CompleteSpace H] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) {A B' : ℝ} :
    ((A : 𝕜) • (1 : H →L[𝕜] H) ≤ hv.frameCLM ∧ hv.frameCLM ≤ (B' : 𝕜) • (1 : H →L[𝕜] H)) ↔
      ∀ x : H, A * ‖x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B' * ‖x‖ ^ 2 := by
  rw [loewner_bounds_iff_re_inner hv.isPositive_frameCLM.isSymmetric]
  simp_rw [hv.re_inner_frameCLM_self]

/-- For a `B`-Bessel family with `0 < A ≤ B`, `v` is an `(A, B)`-Hilbert frame iff its frame
operator satisfies the two-sided Loewner bounds `(A : 𝕜) • 1 ≤ hv.frameCLM ≤ (B : 𝕜) • 1`. -/
theorem isHilbertFrame_iff_frameCLM_loewner [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (hA : 0 < A) (hAB : A ≤ B) :
    IsHilbertFrame 𝕜 v A B ↔
      (A : 𝕜) • (1 : H →L[𝕜] H) ≤ hv.frameCLM ∧ hv.frameCLM ≤ (B : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [loewner_bounds_frameCLM_iff hv, isHilbertFrame_iff]
  refine ⟨fun ⟨_, _, hx⟩ x ↦ (hx x).2, fun hx ↦ ⟨hA, hAB, fun x ↦ ⟨hv.summable x, hx x⟩⟩⟩

/-- **Frame Operator Positivity, Self-Adjointness, Loewner Bounds, and Positive Invertibility.**
For any `(A, B)`-Hilbert frame `v` in a complete inner product space `H`:
1. `S := hf.isBesselFamily.frameCLM` is self-adjoint and positive;
2. `(A : 𝕜) • 1 ≤ S` and `S ≤ (B : 𝕜) • 1` in the Loewner partial order;
3. `S` is invertible (`IsUnit S`) with continuous inverse `S⁻¹ := (hf.frameEquiv.symm : H →L[𝕜] H)`;
4. `S⁻¹` is self-adjoint, positive, and satisfies `((B⁻¹ : ℝ) : 𝕜) • 1 ≤ S⁻¹ ≤ ((A⁻¹ : ℝ) : 𝕜) • 1`;
5. `‖S‖ ≤ B` and `‖S⁻¹‖ ≤ A⁻¹`. -/
theorem frameOperator_posSelfAdjoint_bounds [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    let S : H →L[𝕜] H := hf.isBesselFamily.frameCLM
    let Sinv : H →L[𝕜] H := hf.frameEquiv.symm
    IsSelfAdjoint S ∧
      S.IsPositive ∧
      ((A : 𝕜) • (1 : H →L[𝕜] H) ≤ S ∧ S ≤ (B : 𝕜) • (1 : H →L[𝕜] H)) ∧
      (IsUnit S ∧ S.comp Sinv = 1 ∧ Sinv.comp S = 1) ∧
      IsSelfAdjoint Sinv ∧
      Sinv.IsPositive ∧
      (((B⁻¹ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) ≤ Sinv ∧
        Sinv ≤ ((A⁻¹ : ℝ) : 𝕜) • (1 : H →L[𝕜] H)) ∧
      (‖S‖ ≤ B ∧ ‖Sinv‖ ≤ A⁻¹) := by
  intro S Sinv
  have hhf := isHilbertFrame_iff.mp hf
  have hS_loewner :
      (A : 𝕜) • (1 : H →L[𝕜] H) ≤ S ∧ S ≤ (B : 𝕜) • (1 : H →L[𝕜] H) :=
    (isHilbertFrame_iff_frameCLM_loewner hf.isBesselFamily hhf.1 hhf.2.1).mp hf
  have hS_unit : IsUnit S ∧ S.comp Sinv = 1 ∧ Sinv.comp S = 1 := by
    have hcomp1 : S.comp Sinv = 1 := by
      ext x; exact hf.frameCLM_frameEquiv_symm x
    have hcomp2 : Sinv.comp S = 1 := by
      ext x; exact hf.frameEquiv_symm_frameCLM x
    let u : (H →L[𝕜] H)ˣ := ⟨S, Sinv, hcomp1, hcomp2⟩
    exact ⟨⟨u, rfl⟩, hcomp1, hcomp2⟩
  have hSinv_loewner :
      ((B⁻¹ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) ≤ Sinv ∧
        Sinv ≤ ((A⁻¹ : ℝ) : 𝕜) • (1 : H →L[𝕜] H) :=
    (loewner_bounds_iff_re_inner hf.isPositive_frameEquiv_symm.isSymmetric).mpr
      fun x ↦ hf.re_inner_frameEquiv_symm_bounds x
  exact ⟨hf.isBesselFamily.isSelfAdjoint_frameCLM, hf.isBesselFamily.isPositive_frameCLM,
    hS_loewner, hS_unit, hf.isSelfAdjoint_frameEquiv_symm, hf.isPositive_frameEquiv_symm,
    hSinv_loewner, hf.isBesselFamily.norm_frameCLM_le, hf.norm_frameEquiv_symm_le⟩

/-- Two-sided Loewner bounds for `TauCeti.frameOperator` in the `LinearMap` Loewner order
(without completeness of `H`). -/
theorem tauCeti_frameOperator_loewner_bounds [Fintype ι] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) :
    (A : 𝕜) • (LinearMap.id : H →ₗ[𝕜] H) ≤ TauCeti.frameOperator 𝕜 v ∧
      TauCeti.frameOperator 𝕜 v ≤ (B : 𝕜) • (LinearMap.id : H →ₗ[𝕜] H) := by
  have hsymm := TauCeti.isSymmetric_frameOperator (𝕜 := 𝕜) v
  have hsymmA : ((A : 𝕜) • (LinearMap.id : H →ₗ[𝕜] H)).IsSymmetric :=
    (LinearMap.IsSymmetric.id (𝕜 := 𝕜) (E := H)).smul (RCLike.conj_ofReal A)
  have hsymmB : ((B : 𝕜) • (LinearMap.id : H →ₗ[𝕜] H)).IsSymmetric :=
    (LinearMap.IsSymmetric.id (𝕜 := 𝕜) (E := H)).smul (RCLike.conj_ofReal B)
  have hbounds := (isHilbertFrame_iff_fintype_bounds.mp hf).2.2
  refine ⟨⟨hsymm.sub hsymmA, fun x ↦ ?_⟩, ⟨hsymmB.sub hsymm, fun x ↦ ?_⟩⟩
  · simpa [LinearMap.sub_apply, inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal,
      RCLike.mul_re, inner_self_eq_norm_sq, sub_nonneg] using (hbounds x).1
  · simpa [LinearMap.sub_apply, inner_sub_left, map_sub, inner_smul_left, RCLike.conj_ofReal,
      RCLike.mul_re, inner_self_eq_norm_sq, sub_nonneg] using (hbounds x).2

end LoewnerAndBounds

/-! ### Section 3: Canonical Dual Frame Reconstruction & Minimal `ℓ²`-Coefficient Energy -/

section CanonicalDual

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {v : ι → H} {A B : ℝ}

/-- Unconditional primal reconstruction `x = ∑' i, ⟪hf.dualFamily i, x⟫_𝕜 • v i`. -/
theorem hasSum_primal_dualFamily (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪hf.dualFamily i, x⟫_𝕜 • v i) x := by
  have h := hf.isBesselFamily.hasSum_synthesisCLM
    (hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x)
  rw [hf.synthesisCLM_dualFamily_analysisCLM x] at h
  simpa only [IsBesselFamily.analysisCLM_apply] using h

/-- Unconditional dual reconstruction `x = ∑' i, ⟪v i, x⟫_𝕜 • hf.dualFamily i`. -/
theorem hasSum_dualFamily_primal (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • hf.dualFamily i) x := by
  have h := hf.isHilbertFrame_dualFamily.isBesselFamily.hasSum_synthesisCLM
    (hf.isBesselFamily.analysisCLM x)
  rw [hf.dualFamily_synthesisCLM_analysisCLM x] at h
  simpa only [IsBesselFamily.analysisCLM_apply] using h

/-- **Canonical Dual Frame Reconstruction & Minimal `ℓ²`-Energy Theorem.**
For an `(A, B)`-Hilbert frame `v` in a complete Hilbert space `H` and any `x : H`:
(a) `HasSum (fun i ↦ ⟪hf.dualFamily i, x⟫_𝕜 • v i) x`;
(b) `HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • hf.dualFamily i) x`;
(c) For every `c : lp (fun _ : ι ↦ 𝕜) 2` with `hf.isBesselFamily.synthesisCLM c = x`,
    the Pythagorean energy identity, minimal-norm inequality, and uniqueness hold. -/
theorem canonicalDualFrame_reconstruction (hf : IsHilbertFrame 𝕜 v A B) (x : H) :
    HasSum (fun i ↦ ⟪hf.dualFamily i, x⟫_𝕜 • v i) x ∧
      HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • hf.dualFamily i) x ∧
      ∀ c : lp (fun _ : ι ↦ 𝕜) 2, hf.isBesselFamily.synthesisCLM c = x →
        ‖c‖ ^ 2 = ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ^ 2 +
          ‖c - hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ^ 2 ∧
        ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ≤ ‖c‖ ∧
        (‖c‖ = ‖hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x‖ ↔
          c = hf.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM x) :=
  ⟨hasSum_primal_dualFamily hf x, hasSum_dualFamily_primal hf x, fun _ hc ↦
    ⟨hf.norm_sq_eq_add_norm_sub_dual_sq hc, hf.norm_dualFamily_analysisCLM_le hc,
      hf.norm_eq_norm_dualFamily_analysisCLM_iff hc⟩⟩

/-- The frame isomorphism of the canonical dual frame equals `hf.frameEquiv.symm`. -/
@[simp]
theorem frameEquiv_dualFamily (hf : IsHilbertFrame 𝕜 v A B) :
    hf.isHilbertFrame_dualFamily.frameEquiv = hf.frameEquiv.symm := by
  apply ContinuousLinearEquiv.coe_injective
  rw [IsHilbertFrame.coe_frameEquiv, hf.frameCLM_dualFamily]

/-- The canonical dual of the canonical dual frame recovers the original family `v`. -/
@[simp]
theorem dualFamily_dualFamily (hf : IsHilbertFrame 𝕜 v A B) :
    hf.isHilbertFrame_dualFamily.dualFamily = v := by
  ext i
  rw [IsHilbertFrame.dualFamily_apply, frameEquiv_dualFamily, ContinuousLinearEquiv.symm_symm,
    IsHilbertFrame.dualFamily_apply, ContinuousLinearEquiv.apply_symm_apply]

end CanonicalDual

/-! ### Section 4: Parseval, Tight Frame, and Naimark Dilation Characterizations -/

section ParsevalTightNaimark

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Characterization of Parseval frames as `(1, 1)`-Hilbert frames. -/
theorem isParsevalFrame_iff_frameBounds_one {v : ι → H} :
    IsParsevalFrame 𝕜 v ↔ IsHilbertFrame 𝕜 v 1 1 :=
  isParsevalFrame_iff

/-- A family `v : ι → H` is a Parseval frame iff `HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2)`
for all `x : H`. -/
theorem isParsevalFrame_iff_forall_hasSum_norm_sq {v : ι → H} :
    IsParsevalFrame 𝕜 v ↔ ∀ x : H, HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  rw [isParsevalFrame_iff_frameBounds_one, isHilbertFrame_iff]
  refine ⟨fun ⟨_, _, hx⟩ x ↦ ?_, fun hx ↦ ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
  · have hsum := (hx x).1
    have heq : ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 = ‖x‖ ^ 2 :=
      le_antisymm (by simpa using (hx x).2.2) (by simpa using (hx x).2.1)
    exact heq ▸ hsum.hasSum
  · exact ⟨(hx x).summable, by simp [(hx x).tsum_eq]⟩

/-- Any family admitting unconditional reconstruction `x = ∑' i, ⟪v i, x⟫_𝕜 • v i` is a
Parseval frame. -/
theorem isParsevalFrame_of_forall_hasSum {v : ι → H}
    (hv : ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x) :
    IsParsevalFrame 𝕜 v := by
  refine isParsevalFrame_iff_forall_hasSum_norm_sq.mpr fun x ↦ ?_
  have h1 : HasSum (fun i ↦ RCLike.re ⟪x, ⟪v i, x⟫_𝕜 • v i⟫_𝕜) (RCLike.re ⟪x, x⟫_𝕜) :=
    RCLike.reCLM.hasSum ((innerSL 𝕜 x).hasSum (hv x))
  rw [inner_self_eq_norm_sq] at h1
  refine h1.congr_fun fun i ↦ ?_
  rw [inner_smul_right, ← inner_conj_symm x (v i), mul_comm, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Five-way TFAE characterization of Parseval frames in a complete inner product space. -/
theorem isParsevalFrame_tfae [CompleteSpace H] (v : ι → H) :
    [IsParsevalFrame 𝕜 v,
      ∀ x : H, HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2),
      ∃ hv : IsBesselFamily 𝕜 v 1, hv.frameCLM = 1,
      ∃ hv : IsBesselFamily 𝕜 v 1, ∀ x : H, ‖hv.analysisCLM x‖ = ‖x‖,
      ∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x].TFAE := by
  tfae_have 1 ↔ 2 := isParsevalFrame_iff_forall_hasSum_norm_sq
  tfae_have 1 → 4 := by
    intro hp
    have hv := (isParsevalFrame_iff_frameBounds_one.mp hp).isBesselFamily
    refine ⟨hv, fun x ↦ ?_⟩
    have hsq := hv.norm_analysisCLM_apply_sq x
    rw [(isParsevalFrame_iff_forall_hasSum_norm_sq.mp hp x).tsum_eq] at hsq
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
  tfae_have 4 → 3 := by
    rintro ⟨hv, hiso⟩
    refine ⟨hv, ?_⟩
    rw [IsBesselFamily.frameCLM_def, hv.synthesisCLM_def]
    exact hv.analysisCLM.norm_map_iff_adjoint_comp_self.mp hiso
  tfae_have 3 → 5 := by
    rintro ⟨hv, hframe⟩ x
    have h := hv.hasSum_synthesisCLM (hv.analysisCLM x)
    rw [← hv.frameCLM_apply, hframe, one_apply_eq_self] at h
    simpa only [IsBesselFamily.analysisCLM_apply] using h
  tfae_have 5 → 1 := isParsevalFrame_of_forall_hasSum
  tfae_finish

/-- Tight frame characterization: for `hv : IsBesselFamily 𝕜 v A` with `0 < A`, `v` is an
`A`-tight frame iff `hv.frameCLM = (A : 𝕜) • 1`. -/
theorem isTightFrame_iff_frameCLM_eq_smul_one [CompleteSpace H] {v : ι → H} {A : ℝ}
    (hv : IsBesselFamily 𝕜 v A) (hA : 0 < A) :
    IsTightFrame 𝕜 v A ↔ hv.frameCLM = (A : 𝕜) • (1 : H →L[𝕜] H) := by
  rw [isTightFrame_iff, isHilbertFrame_iff_frameCLM_loewner hv hA le_rfl]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Scaling an `A`-tight frame by `(√A)⁻¹` produces a Parseval frame. -/
theorem isParsevalFrame_inv_sqrt_smul {v : ι → H} {A : ℝ} (ht : IsTightFrame 𝕜 v A) :
    IsParsevalFrame 𝕜 (fun i ↦ (((√A)⁻¹ : ℝ) : 𝕜) • v i) := by
  have htight := isHilbertFrame_iff.mp (isTightFrame_iff.mp ht)
  have hA : 0 < A := htight.1
  have hfor : ∀ x : H, HasSum (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) (A * ‖x‖ ^ 2) := fun x ↦ by
    have hx := htight.2.2 x
    have heq : ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2 := le_antisymm hx.2.2 hx.2.1
    exact heq ▸ hx.1.hasSum
  refine isParsevalFrame_iff_forall_hasSum_norm_sq.mpr fun x ↦ ?_
  have hmul : HasSum (fun i ↦ A⁻¹ * ‖⟪v i, x⟫_𝕜‖ ^ 2) (A⁻¹ * (A * ‖x‖ ^ 2)) :=
    (hfor x).mul_left A⁻¹
  rw [inv_mul_cancel_left₀ hA.ne'] at hmul
  refine hmul.congr_fun fun i ↦ ?_
  rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg A)), mul_pow, inv_pow,
    Real.sq_sqrt hA.le]

/-- The range of a linear isometry out of a complete inner product space admits an orthogonal
projection. -/
theorem hasOrthogonalProjection_range_linearIsometry [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] (j : H →ₗᵢ[𝕜] K) :
    (LinearMap.range j.toLinearMap).HasOrthogonalProjection := by
  have hc : IsComplete (LinearMap.range j.toLinearMap : Set K) := by
    simpa [LinearMap.coe_range] using j.isometry.isUniformInducing.isComplete_range
  have : CompleteSpace (LinearMap.range j.toLinearMap) := hc.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal projection onto the range of a linear isometry `j : H →ₗᵢ[𝕜] K` satisfies
`P_{range j} c = j (j† c)`. -/
theorem range_starProjection_eq_linearIsometry_adjoint [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (j : H →ₗᵢ[𝕜] K) [(LinearMap.range j.toLinearMap).HasOrthogonalProjection] (c : K) :
    (LinearMap.range j.toLinearMap).starProjection c =
      j (j.toContinuousLinearMap.adjoint c) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ⟨_, rfl⟩ fun w hw ↦ ?_
  rcases hw with ⟨x, rfl⟩
  change ⟪c - j (j.toContinuousLinearMap.adjoint c), j x⟫_𝕜 = 0
  rw [inner_sub_left, j.inner_map_map, ← j.coe_toContinuousLinearMap,
    ContinuousLinearMap.adjoint_inner_left, sub_self]

/-- **Naimark's Dilation Theorem (forward direction).**
Every Parseval frame `v : ι → H` in a complete inner product space dilates to the standard
orthonormal basis `lp.single 2 i 1` of `lp (fun _ : ι ↦ 𝕜) 2` via the isometric analysis
embedding `j : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem naimark_dilation_of_isParsevalFrame [CompleteSpace H] [DecidableEq ι] {v : ι → H}
    (hp : IsParsevalFrame 𝕜 v) :
    ∃ (j : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
      (_ : (LinearMap.range j.toLinearMap).HasOrthogonalProjection),
      (∀ i : ι, (LinearMap.range j.toLinearMap).starProjection (lp.single 2 i 1) = j (v i)) ∧
        (∀ i : ι, j.toContinuousLinearMap.adjoint (lp.single 2 i 1) = v i) := by
  have hv : IsBesselFamily 𝕜 v 1 := (isParsevalFrame_iff_frameBounds_one.mp hp).isBesselFamily
  have hiso : ∀ x : H, ‖hv.analysisCLM x‖ = ‖x‖ := by
    have ht := (isParsevalFrame_tfae (𝕜 := 𝕜) v).out 1 4
    obtain ⟨hv', hnorm⟩ := ht.mp hp
    intro x
    have heq : hv.analysisCLM x = hv'.analysisCLM x := by ext i; rfl
    rw [heq, hnorm x]
  let j : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
    { hv.analysisCLM.toLinearMap with norm_map' := hiso }
  have hj_coe : j.toContinuousLinearMap = hv.analysisCLM := by ext x; rfl
  have hP : (LinearMap.range j.toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_range_linearIsometry j
  have hadj : ∀ i : ι, j.toContinuousLinearMap.adjoint (lp.single 2 i 1) = v i := fun i ↦ by
    rw [hj_coe, ← hv.synthesisCLM_def, hv.synthesisCLM_single, one_smul]
  refine ⟨j, hP, fun i ↦ ?_, hadj⟩
  rw [range_starProjection_eq_linearIsometry_adjoint j, hadj i]

/-- **Naimark's Dilation Theorem (converse via adjoint of an isometric embedding).**
If `j : H →ₗᵢ[𝕜] K` is a linear isometry and `b : HilbertBasis ι 𝕜 K`, then
`i ↦ j† (b i)` is a Parseval frame for `H`. -/
theorem isParsevalFrame_of_hilbertBasis_adjoint [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (j : H →ₗᵢ[𝕜] K) (b : HilbertBasis ι 𝕜 K) {v : ι → H}
    (hv : ∀ i : ι, j.toContinuousLinearMap.adjoint (b i) = v i) :
    IsParsevalFrame 𝕜 v := by
  refine isParsevalFrame_iff_forall_hasSum_norm_sq.mpr fun x ↦ ?_
  have hb := isParsevalFrame_iff_forall_hasSum_norm_sq.mp b.isParsevalFrame (j x)
  rw [j.norm_map] at hb
  refine hb.congr_fun fun i ↦ ?_
  rw [← hv i, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- **Naimark's Dilation Theorem (converse via orthogonal projection).**
If `j : H →ₗᵢ[𝕜] K` is a linear isometry and `b : HilbertBasis ι 𝕜 K` projects onto `j (v i)`
under `(LinearMap.range j.toLinearMap).starProjection`, then `v` is a Parseval frame for `H`. -/
theorem isParsevalFrame_of_orthonormal_projection [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    (j : H →ₗᵢ[𝕜] K) [(LinearMap.range j.toLinearMap).HasOrthogonalProjection]
    (b : HilbertBasis ι 𝕜 K) {v : ι → H}
    (hproj : ∀ i : ι, (LinearMap.range j.toLinearMap).starProjection (b i) = j (v i)) :
    IsParsevalFrame 𝕜 v := by
  refine isParsevalFrame_of_hilbertBasis_adjoint j b fun i ↦ ?_
  apply j.injective
  rw [← range_starProjection_eq_linearIsometry_adjoint j, hproj i]

/-- **Naimark's Dilation Characterization.**
In a complete inner product space `H`, `v : ι → H` is a Parseval frame iff it dilates to the
canonical orthonormal basis `lp.single 2 i 1` of `lp (fun _ : ι ↦ 𝕜) 2` via a linear isometry
`j : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem isParsevalFrame_iff_naimark_dilation [CompleteSpace H] [DecidableEq ι] {v : ι → H} :
    IsParsevalFrame 𝕜 v ↔
      ∃ (j : H →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
        (_ : (LinearMap.range j.toLinearMap).HasOrthogonalProjection),
        (∀ i : ι, (LinearMap.range j.toLinearMap).starProjection (lp.single 2 i 1) = j (v i)) ∧
          (∀ i : ι, j.toContinuousLinearMap.adjoint (lp.single 2 i 1) = v i) := by
  refine ⟨naimark_dilation_of_isParsevalFrame, ?_⟩
  rintro ⟨j, hP, hproj, _⟩
  let b : HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  have hb : ∀ i : ι, b i = lp.single 2 i 1 := fun i ↦ by
    rw [← b.repr_symm_single]; rfl
  exact isParsevalFrame_of_orthonormal_projection j b fun i ↦ by simpa [hb i] using hproj i

end ParsevalTightNaimark

/-! ### Section 5: Operator-Valued Fourier Adjoint Interop -/

section FourierAdjointInterop

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fourier transform of an `E`-indexed family of synthesis operators equals the adjoint of the
reflected Fourier transform of the corresponding analysis operators. -/
theorem fourier_synthesisCLM_eq_adjoint_fourier_analysisCLM {v : E → ι → H} {B : E → ℝ}
    (hv : ∀ z : E, IsBesselFamily ℂ (v z) (B z)) (w : E) :
    𝓕 (fun z ↦ (hv z).synthesisCLM) w =
      ContinuousLinearMap.adjoint (𝓕 (fun z ↦ (hv z).analysisCLM) (-w)) := by
  simpa only [IsBesselFamily.synthesisCLM_def] using
    Real.fourier_adjoint (fun z ↦ (hv z).analysisCLM) w

/-- The Fourier transform of an `E`-indexed family of analysis operators equals the adjoint of the
reflected Fourier transform of the corresponding synthesis operators. -/
theorem fourier_analysisCLM_eq_adjoint_fourier_synthesisCLM {v : E → ι → H} {B : E → ℝ}
    (hv : ∀ z : E, IsBesselFamily ℂ (v z) (B z)) (w : E) :
    𝓕 (fun z ↦ (hv z).analysisCLM) w =
      ContinuousLinearMap.adjoint (𝓕 (fun z ↦ (hv z).synthesisCLM) (-w)) := by
  simpa only [IsBesselFamily.adjoint_synthesisCLM] using
    Real.fourier_adjoint (fun z ↦ (hv z).synthesisCLM) w

/-- An operator-valued function `f : E → H →L[ℂ] H` satisfying Hermitian inversion symmetry
`f (-z) = (f z).adjoint` has self-adjoint Fourier transform `𝓕 f w` at every frequency `w`. -/
theorem isSelfAdjoint_fourier_of_hermitian_symm {f : E → H →L[ℂ] H}
    (hf : ∀ z : E, f (-z) = ContinuousLinearMap.adjoint (f z)) (w : E) :
    IsSelfAdjoint (𝓕 f w) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hadj := (Real.fourier_adjoint f (-w)).symm
  rw [neg_neg] at hadj
  rw [hadj]
  have hcomp : (fun z : E ↦ ContinuousLinearMap.adjoint (f z)) = fun z ↦ f (-z) :=
    funext fun z ↦ (hf z).symm
  rw [hcomp, ← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg, neg_neg]

/-- An even family of self-adjoint operators `f : E → H →L[ℂ] H` has self-adjoint Fourier
transform `𝓕 f w` at every frequency `w`. -/
theorem isSelfAdjoint_fourier_of_even_isSelfAdjoint {f : E → H →L[ℂ] H}
    (heven : ∀ z : E, f (-z) = f z) (hsa : ∀ z : E, IsSelfAdjoint (f z)) (w : E) :
    IsSelfAdjoint (𝓕 f w) :=
  isSelfAdjoint_fourier_of_hermitian_symm
    (fun z ↦ (heven z).trans (hsa z).adjoint_eq.symm) w

/-- If an `E`-indexed family of Bessel families `v : E → ι → H` is even (`v (-z) = v z`), then the
Fourier transform of its frame operators is self-adjoint at every frequency `w`. -/
theorem isSelfAdjoint_fourier_frameCLM_of_even {v : E → ι → H} {B : E → ℝ}
    (hv : ∀ z : E, IsBesselFamily ℂ (v z) (B z))
    (heven : ∀ z : E, v (-z) = v z) (w : E) :
    IsSelfAdjoint (𝓕 (fun z ↦ (hv z).frameCLM) w) := by
  refine isSelfAdjoint_fourier_of_hermitian_symm (fun z ↦ ?_) w
  rw [((hv z).isSelfAdjoint_frameCLM).adjoint_eq]
  ext x
  simp only [IsBesselFamily.frameCLM_apply]
  have hana : (hv (-z)).analysisCLM x = (hv z).analysisCLM x := by
    ext i
    simp [IsBesselFamily.analysisCLM_apply, heven z]
  rw [hana]
  exact (((hv (-z)).hasSum_synthesisCLM ((hv z).analysisCLM x)).congr_fun
    fun i ↦ by rw [heven z]).unique
    ((hv z).hasSum_synthesisCLM ((hv z).analysisCLM x))

end FourierAdjointInterop

/-! ### Section 6: Concrete Examples -/

section Witnesses

/-- Normalized Mercedes-Benz frame in `EuclideanSpace ℂ (Fin 2)` obtained by scaling
`InnerProductSpace.mercedesBenzFrame` by `√(2 / 3)`. -/
def normalizedMercedesBenzFrame : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
  fun i ↦ ((√(2 / 3) : ℝ) : ℂ) • mercedesBenzFrame i

/-- Definitional equation for `normalizedMercedesBenzFrame`. -/
theorem normalizedMercedesBenzFrame_def :
    normalizedMercedesBenzFrame = fun i ↦ ((√(2 / 3) : ℝ) : ℂ) • mercedesBenzFrame i := by rfl

/-- Pointwise evaluation of `normalizedMercedesBenzFrame`. -/
@[simp]
theorem normalizedMercedesBenzFrame_apply (i : Fin 3) :
    normalizedMercedesBenzFrame i = ((√(2 / 3) : ℝ) : ℂ) • mercedesBenzFrame i := by rfl

/-- The normalized Mercedes-Benz family is a Parseval frame in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isParsevalFrame_normalizedMercedesBenzFrame :
    IsParsevalFrame ℂ normalizedMercedesBenzFrame := by
  have hsq : (√(3 / 2 : ℝ))⁻¹ = √(2 / 3 : ℝ) := by
    rw [← Real.sqrt_inv, inv_div]
  simpa [normalizedMercedesBenzFrame_def, hsq] using
    isParsevalFrame_inv_sqrt_smul isTightFrame_mercedesBenzFrame

/-- The frame operator of the normalized Mercedes-Benz frame is the identity. -/
theorem frameCLM_normalizedMercedesBenzFrame_eq_one :
    (isParsevalFrame_iff_frameBounds_one.mp
      isParsevalFrame_normalizedMercedesBenzFrame).isBesselFamily.frameCLM = 1 := by
  have h1 := ((isParsevalFrame_tfae (𝕜 := ℂ) normalizedMercedesBenzFrame).out 1 3).mp
    isParsevalFrame_normalizedMercedesBenzFrame
  rcases h1 with ⟨hv', hframe⟩
  ext x
  have hana : (isParsevalFrame_iff_frameBounds_one.mp
      isParsevalFrame_normalizedMercedesBenzFrame).isBesselFamily.analysisCLM x =
      hv'.analysisCLM x := by ext i; rfl
  rw [IsBesselFamily.frameCLM_apply, hana]
  have hsum1 := (isParsevalFrame_iff_frameBounds_one.mp
    isParsevalFrame_normalizedMercedesBenzFrame).isBesselFamily.hasSum_synthesisCLM
    (hv'.analysisCLM x)
  have hsum2 := hv'.hasSum_synthesisCLM (hv'.analysisCLM x)
  rw [← hsum1.unique hsum2, ← hv'.frameCLM_apply, hframe]

/-- Explicit Naimark dilation of the normalized Mercedes-Benz Parseval frame into
`lp (fun _ : Fin 3 ↦ ℂ) 2`, with strictly proper range (`range j ≠ ⊤`). -/
theorem naimark_dilation_normalizedMercedesBenzFrame :
    ∃ (j : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] lp (fun _ : Fin 3 ↦ ℂ) 2)
      (_ : (LinearMap.range j.toLinearMap).HasOrthogonalProjection),
      (∀ i : Fin 3, (LinearMap.range j.toLinearMap).starProjection (lp.single 2 i 1) =
        j (normalizedMercedesBenzFrame i)) ∧
        (∀ i : Fin 3, j.toContinuousLinearMap.adjoint (lp.single 2 i 1) =
          normalizedMercedesBenzFrame i) ∧
        LinearMap.range j.toLinearMap ≠ ⊤ := by
  obtain ⟨j, hP, hproj, hadj⟩ :=
    naimark_dilation_of_isParsevalFrame isParsevalFrame_normalizedMercedesBenzFrame
  refine ⟨j, hP, hproj, hadj, fun htop ↦ ?_⟩
  have hle : Module.finrank ℂ (LinearMap.range j.toLinearMap) ≤
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.finrank_range_le j.toLinearMap
  have heq : Module.finrank ℂ (LinearMap.range j.toLinearMap) =
      Module.finrank ℂ (lp (fun _ : Fin 3 ↦ ℂ) 2) := by
    rw [htop]
    exact finrank_top ℂ _
  have hcod : Module.finrank ℂ (lp (fun _ : Fin 3 ↦ ℂ) 2) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) :=
    (euclideanToLpTwo (𝕜 := ℂ) (ι := Fin 3)).symm.toLinearEquiv.finrank_eq
  rw [heq, hcod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hle
  omega

/-- The normalized Mercedes-Benz Parseval frame is linearly dependent and hence not a Riesz basis
for any bounds `A, B`. -/
theorem not_isRieszBasis_normalizedMercedesBenzFrame (A B : ℝ) :
    ¬ IsRieszBasis ℂ normalizedMercedesBenzFrame A B := by
  intro hb
  have hr := (isRieszBasis_iff.mp hb).1
  have hA : 0 < A := (isRieszSequence_iff.mp hr).1
  have hAB : A ≤ B := (isRieszSequence_iff.mp hr).2.1
  let c : ℂ := ((√(2 / 3 : ℝ) : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, Complex.ofReal_eq_zero]
    positivity
  have hc_norm_sq : ‖c‖ ^ 2 = 2 / 3 := by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sq_sqrt (by norm_num)
  have hinv_norm_sq : ‖c⁻¹‖ ^ 2 = 3 / 2 := by
    rw [norm_inv, inv_pow, hc_norm_sq]
    norm_num
  have hriesz : IsRieszSequence ℂ mercedesBenzFrame (A * (3 / 2)) (B * (3 / 2)) := by
    refine isRieszSequence_iff_finset.mpr ⟨by positivity, by linarith, fun s a ↦ ?_⟩
    have hsum_eq : ∑ i ∈ s, a i • mercedesBenzFrame i =
        ∑ i ∈ s, (c⁻¹ * a i) • normalizedMercedesBenzFrame i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : (c⁻¹ * a i) * ((√(2 / 3) : ℝ) : ℂ) = a i := by
        change (c⁻¹ * a i) * c = a i
        rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]
      rw [normalizedMercedesBenzFrame_apply, smul_smul, hmul]
    have hcoeff : (∑ i ∈ s, ‖c⁻¹ * a i‖ ^ 2) = (3 / 2 : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
      simp_rw [norm_mul, mul_pow, hinv_norm_sq, ← Finset.mul_sum]
    have h1 := hr.le_norm_sum_sq s (fun i ↦ c⁻¹ * a i)
    have h2 := hr.norm_sum_sq_le s (fun i ↦ c⁻¹ * a i)
    rw [← hsum_eq, hcoeff] at h1 h2
    refine ⟨by linarith, by linarith⟩
  exact not_isRieszSequence_mercedesBenzFrame (A * (3 / 2)) (B * (3 / 2)) hriesz

/-- Anisotropic diagonal two-vector frame `(e₀, 2 e₁)` in `EuclideanSpace ℂ (Fin 2)` with optimal
frame bounds `A = 1` and `B = 4`. -/
def diagTwoFrame : Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 2]

/-- Definitional equation for `diagTwoFrame`. -/
theorem diagTwoFrame_def :
    diagTwoFrame = fun i : Fin 2 ↦ match i with
      | 0 => WithLp.toLp 2 ![1, 0]
      | 1 => WithLp.toLp 2 ![0, 2] := by rfl

/-- Evaluation of `diagTwoFrame` at `0`. -/
@[simp]
theorem diagTwoFrame_apply_zero : diagTwoFrame 0 = WithLp.toLp 2 ![1, 0] := by rfl

/-- Evaluation of `diagTwoFrame` at `1`. -/
@[simp]
theorem diagTwoFrame_apply_one : diagTwoFrame 1 = WithLp.toLp 2 ![0, 2] := by rfl

/-- `diagTwoFrame` is a `(1, 4)`-Hilbert frame in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isHilbertFrame_diagTwoFrame : IsHilbertFrame ℂ diagTwoFrame 1 4 := by
  refine isHilbertFrame_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
  rw [tsum_fintype, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0 : ⟪diagTwoFrame 0, x⟫_ℂ = x 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : ⟪diagTwoFrame 1, x⟫_ℂ = 2 * x 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
  rw [h0, h1, norm_mul, RCLike.norm_ofNat, mul_pow]
  have h2sq : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h2sq]
  constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

/-- Explicit evaluation of the frame operator of `diagTwoFrame`. -/
theorem frameCLM_diagTwoFrame_apply (x : EuclideanSpace ℂ (Fin 2)) :
    isHilbertFrame_diagTwoFrame.isBesselFamily.frameCLM x = WithLp.toLp 2 ![x 0, 4 * x 1] := by
  rw [isHilbertFrame_diagTwoFrame.isBesselFamily.frameCLM_apply_eq_tauCeti_frameOperator,
    TauCeti.frameOperator_apply, Fin.sum_univ_two]
  have h0 : ⟪diagTwoFrame 0, x⟫_ℂ = x 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : ⟪diagTwoFrame 1, x⟫_ℂ = 2 * x 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
  rw [h0, h1]
  ext k
  fin_cases k
  · simp
  · simp; ring

/-- Explicit evaluation of the inverse frame operator `S⁻¹` for `diagTwoFrame`. -/
theorem frameEquiv_symm_diagTwoFrame_apply (x : EuclideanSpace ℂ (Fin 2)) :
    isHilbertFrame_diagTwoFrame.frameEquiv.symm x = WithLp.toLp 2 ![x 0, (1 / 4 : ℂ) * x 1] := by
  apply isHilbertFrame_diagTwoFrame.frameEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, IsHilbertFrame.frameEquiv_apply,
    frameCLM_diagTwoFrame_apply]
  ext k
  fin_cases k <;> simp

/-- Explicit evaluation of the canonical dual frame of `diagTwoFrame`. -/
theorem dualFamily_diagTwoFrame :
    isHilbertFrame_diagTwoFrame.dualFamily 0 = WithLp.toLp 2 ![1, 0] ∧
      isHilbertFrame_diagTwoFrame.dualFamily 1 = WithLp.toLp 2 ![0, 1 / 2] := by
  simp only [IsHilbertFrame.dualFamily_apply, frameEquiv_symm_diagTwoFrame_apply]
  constructor <;> ext k <;> fin_cases k <;> simp
  norm_num

/-- Example verifying `frameOperator_posSelfAdjoint_bounds`,
`canonicalDualFrame_reconstruction`, and non-tightness for `diagTwoFrame`. -/
theorem diagTwoFrame_posSelfAdjoint_and_reconstruction (x : EuclideanSpace ℂ (Fin 2)) :
    let S := isHilbertFrame_diagTwoFrame.isBesselFamily.frameCLM
    let Sinv := (isHilbertFrame_diagTwoFrame.frameEquiv.symm :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    IsSelfAdjoint S ∧
      ((1 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ S ∧
        S ≤ (4 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      (((4⁻¹ : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤ Sinv ∧
        Sinv ≤ ((1⁻¹ : ℝ) : ℂ) •
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      HasSum (fun i ↦ ⟪isHilbertFrame_diagTwoFrame.dualFamily i, x⟫_ℂ • diagTwoFrame i) x ∧
      (∀ A : ℝ, ¬ IsTightFrame ℂ diagTwoFrame A) := by
  have hb := frameOperator_posSelfAdjoint_bounds isHilbertFrame_diagTwoFrame
  have hr := canonicalDualFrame_reconstruction isHilbertFrame_diagTwoFrame x
  refine ⟨hb.1, hb.2.2.1, hb.2.2.2.2.2.2.1, hr.1, fun A ht ↦ ?_⟩
  have htight := (isHilbertFrame_iff.mp (isTightFrame_iff.mp ht)).2.2
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hs₀ : (∑' i : Fin 2, ‖⟪diagTwoFrame i, e₀⟫_ℂ‖ ^ 2) = 1 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp [e₀, PiLp.inner_apply, Fin.sum_univ_two, he₀]
  have hs₁ : (∑' i : Fin 2, ‖⟪diagTwoFrame i, e₁⟫_ℂ‖ ^ 2) = 4 := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp [e₁, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]
    norm_num
  have h1 := (htight e₀).2.1
  have h2 := (htight e₁).2.2
  rw [hs₀, he₀, one_pow, mul_one] at h1
  rw [hs₁, he₁, one_pow, mul_one] at h2
  linarith

/-- Infinite-dimensional Parseval frame example via `fourierBasis` on
`Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))`. -/
theorem exists_infiniteDimensional_parsevalFrame :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (v : ℤ → H),
      ¬ FiniteDimensional ℂ H ∧
        IsParsevalFrame ℂ v ∧
        (∀ x : H, HasSum (fun n : ℤ ↦ ‖⟪v n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) ∧
        (∀ x : H, HasSum (fun n : ℤ ↦ ⟪v n, x⟫_ℂ • v n) x) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let H := MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))
  let b : HilbertBasis ℤ ℂ H := fourierBasis (T := (1 : ℝ))
  have hnotfd : ¬ FiniteDimensional ℂ H := by
    intro hfd
    have hfin : Finite ℤ := b.orthonormal.linearIndependent.finite
    exact not_finite ℤ
  have hp : IsParsevalFrame ℂ b := b.isParsevalFrame
  have hsum : ∀ x : H, HasSum (fun n : ℤ ↦ ‖⟪b n, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) :=
    isParsevalFrame_iff_forall_hasSum_norm_sq.mp hp
  have hrec : ∀ x : H, HasSum (fun n : ℤ ↦ ⟪b n, x⟫_ℂ • b n) x :=
    ((isParsevalFrame_tfae (𝕜 := ℂ) b).out 1 5).mp hp
  exact ⟨H, inferInstance, inferInstance, inferInstance, b, hnotfd, hp, hsum, hrec⟩

end Witnesses

end Analysis.FourierFrameInterop
