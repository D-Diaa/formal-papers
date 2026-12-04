module

public import PaperLib.Analysis.StokesOseenExterior.BruhatOseenSolver

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Derivatives and Distributional PDE for Annular Oseen Solutions

This module proves that the exact annular frequency-space Oseen solutions constructed in
`PaperLib.Analysis.StokesOseenExterior.BruhatOseenSolver` satisfy all slicewise and space-time
weak derivative identities and the distributional modified time-periodic Oseen system.
-/

@[expose] public section

namespace TauCeti.PDE

open MeasureTheory Filter Topology PaperLib.Analysis.StokesOseenExterior
open scoped ENNReal NNReal FourierTransform SchwartzMap LineDeriv
/-! ### Weak Derivatives and Distributional Oseen PDE -/

section WeakDerivativesAndDistributionalPDE

/-- Fixed-time spatial Schwartz slice of the annular Oseen velocity. -/
noncomputable def sliceU (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (t : AddCircle T) (j : Fin 3) : 𝓢(Euclid3, ℂ) :=
  ∑ k ∈ F,
    (fourier k t : ℂ) • (𝓕⁻ (annularUhat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ))

/-- Evaluation identity relating `sliceU` to `annularOseenU`. -/
lemma sliceU_apply (T lam s : ℝ) (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    (F : Finset ℤ) {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (t : AddCircle T) (j : Fin 3) (x : Euclid3) :
    sliceU T lam s hs F hψ t j x = annularOseenU T lam s hs F hψ (t, x) j := by
  change (∑ k ∈ F,
      (fourier k t : ℂ) • (𝓕⁻ (annularUhat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ))) x =
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularUhat T lam s hs hψ k j)) (t, x)
  rw [torusTrigEval_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]

private lemma lineDerivOp_finset_sum_smul {ι : Type*} (s : Finset ι) (v : Euclid3)
    (c : ι → ℂ) (f : ι → 𝓢(Euclid3, ℂ)) :
    ∂_{v} (∑ k ∈ s, c k • f k) = ∑ k ∈ s, c k • ∂_{v} (f k) := by
  change LineDeriv.lineDerivOpCLM ℂ 𝓢(Euclid3, ℂ) v (∑ k ∈ s, c k • f k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _

/-- First directional derivative identity relating `sliceU` to `annularOseenDu`. -/
lemma lineDerivOp_sliceU (T lam s : ℝ) (hs : s ∉ latticeMultipleSet (2 * Real.pi / T))
    (F : Finset ℤ) {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (t : AddCircle T) (j l : Fin 3) (x : Euclid3) :
    (∂_{EuclideanSpace.single l (1 : ℝ)} (sliceU T lam s hs F hψ t j) : 𝓢(Euclid3, ℂ)) x =
      annularOseenDu T lam s hs F hψ (t, x) (j, l) := by
  have heq : ∂_{EuclideanSpace.single l (1 : ℝ)} (sliceU T lam s hs F hψ t j) =
      ∑ k ∈ F, (fourier k t : ℂ) •
        (𝓕⁻ (annularDuHat T lam s hs hψ k j l) : 𝓢(Euclid3, ℂ)) := by
    rw [sliceU, lineDerivOp_finset_sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lineDerivOp_fourierInv_eq_freqDeriv]; rfl
  rw [heq]
  change (∑ k ∈ F, (fourier k t : ℂ) •
      (𝓕⁻ (annularDuHat T lam s hs hψ k j l) : 𝓢(Euclid3, ℂ))) x =
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularDuHat T lam s hs hψ k j l)) (t, x)
  rw [torusTrigEval_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]

/-- Second directional derivative identity relating `sliceU` to `annularOseenD2u`. -/
lemma lineDerivOp_two_sliceU (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (t : AddCircle T) (j l r : Fin 3) (x : Euclid3) :
    (∂_{EuclideanSpace.single r (1 : ℝ)}
        (∂_{EuclideanSpace.single l (1 : ℝ)} (sliceU T lam s hs F hψ t j)) :
        𝓢(Euclid3, ℂ)) x =
      annularOseenD2u T lam s hs F hψ (t, x) (j, l, r) := by
  have h1 : ∂_{EuclideanSpace.single l (1 : ℝ)} (sliceU T lam s hs F hψ t j) =
      ∑ k ∈ F, (fourier k t : ℂ) •
        (𝓕⁻ (annularDuHat T lam s hs hψ k j l) : 𝓢(Euclid3, ℂ)) := by
    rw [sliceU, lineDerivOp_finset_sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lineDerivOp_fourierInv_eq_freqDeriv]; rfl
  have h2 : ∂_{EuclideanSpace.single r (1 : ℝ)}
        (∂_{EuclideanSpace.single l (1 : ℝ)} (sliceU T lam s hs F hψ t j)) =
      ∑ k ∈ F, (fourier k t : ℂ) •
        (𝓕⁻ (annularD2uHat T lam s hs hψ k j l r) : 𝓢(Euclid3, ℂ)) := by
    rw [h1, lineDerivOp_finset_sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lineDerivOp_fourierInv_eq_freqDeriv]; rfl
  rw [h2]
  change (∑ k ∈ F, (fourier k t : ℂ) •
      (𝓕⁻ (annularD2uHat T lam s hs hψ k j l r) : 𝓢(Euclid3, ℂ))) x =
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularD2uHat T lam s hs hψ k j l r)) (t, x)
  rw [torusTrigEval_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]

/-- Fixed-time spatial Schwartz slice of the raw annular Oseen pressure. -/
noncomputable def sliceP (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (t : AddCircle T) :
    𝓢(Euclid3, ℂ) :=
  ∑ k ∈ F, (fourier k t : ℂ) • (𝓕⁻ (annularPhat hψ k) : 𝓢(Euclid3, ℂ))

/-- Evaluation identity relating `sliceP` to `annularOseenPRaw`. -/
lemma sliceP_apply (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (t : AddCircle T) (x : Euclid3) :
    sliceP T F hψ t x = annularOseenPRaw T F hψ (t, x) := by
  change (∑ k ∈ F, (fourier k t : ℂ) •
      (𝓕⁻ (annularPhat hψ k) : 𝓢(Euclid3, ℂ))) x =
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularPhat hψ k)) (t, x)
  rw [torusTrigEval_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]

/-- Directional derivative identity relating `sliceP` to `annularOseenDp`. -/
lemma lineDerivOp_sliceP (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ)
    (t : AddCircle T) (j : Fin 3) (x : Euclid3) :
    (∂_{EuclideanSpace.single j (1 : ℝ)} (sliceP T F hψ t) : 𝓢(Euclid3, ℂ)) x =
      annularOseenDp T F hψ (t, x) j := by
  have heq : ∂_{EuclideanSpace.single j (1 : ℝ)} (sliceP T F hψ t) =
      ∑ k ∈ F,
        (fourier k t : ℂ) • (𝓕⁻ (annularDpHat hψ k j) : 𝓢(Euclid3, ℂ)) := by
    rw [sliceP, lineDerivOp_finset_sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lineDerivOp_fourierInv_eq_freqDeriv]; rfl
  rw [heq]
  change (∑ k ∈ F, (fourier k t : ℂ) •
      (𝓕⁻ (annularDpHat hψ k j) : 𝓢(Euclid3, ℂ))) x =
    torusTrigEval T F (fun k ↦ 𝓕⁻ (annularDpHat hψ k j)) (t, x)
  rw [torusTrigEval_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_apply, smul_eq_mul]

/-- Slicewise weak spatial Hessian identity on $\mathbb{R}^3$ for the annular Oseen velocity. -/
theorem slice_hasWeakSpatialHessVec_annularOseen (T lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (t : AddCircle T) :
    HasWeakSpatialHessVec Set.univ
      (fun x ↦ annularOseenU T lam s hs F hψ (t, x))
      (fun x ↦ annularOseenDu T lam s hs F hψ (t, x))
      (fun x ↦ annularOseenD2u T lam s hs F hψ (t, x)) := by
  refine ⟨fun j k ↦ ?_, fun j k l ↦ ⟨?_, ?_⟩⟩
  · exact (hasComplexMultiIndexWeakDeriv_lineDerivOp k (sliceU T lam s hs F hψ t j)).congr_ae
      (EventuallyEq.of_eq (funext (sliceU_apply T lam s hs F hψ t j)))
      (EventuallyEq.of_eq (funext (lineDerivOp_sliceU T lam s hs F hψ t j k)))
  · have hsym (x : Euclid3) : annularOseenD2u T lam s hs F hψ (t, x) (j, l, k) =
        annularOseenD2u T lam s hs F hψ (t, x) (j, k, l) := by
      change (∑ m ∈ F, (fourier m t : ℂ) *
          (𝓕⁻ (annularD2uHat T lam s hs hψ m j l k) : 𝓢(Euclid3, ℂ)) x) =
        ∑ m ∈ F, (fourier m t : ℂ) *
          (𝓕⁻ (annularD2uHat T lam s hs hψ m j k l) : 𝓢(Euclid3, ℂ)) x
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [annularD2uHat_symm]
    exact (hasComplexMultiIndexWeakDeriv_lineDerivOp_two k l (sliceU T lam s hs F hψ t j)).congr_ae
      (EventuallyEq.of_eq (funext (sliceU_apply T lam s hs F hψ t j)))
      (EventuallyEq.of_eq (funext fun x ↦
        (lineDerivOp_two_sliceU T lam s hs F hψ t j l k x).trans (hsym x)))
  · exact (hasComplexMultiIndexWeakDeriv_lineDerivOp l
        (∂_{EuclideanSpace.single k (1 : ℝ)} (sliceU T lam s hs F hψ t j))).congr_ae
      (EventuallyEq.of_eq (funext (lineDerivOp_sliceU T lam s hs F hψ t j k)))
      (EventuallyEq.of_eq (funext (lineDerivOp_two_sliceU T lam s hs F hψ t j k l)))

/-- Slicewise weak spatial gradient identity on $\mathbb{R}^3$ for `annularOseenPRaw`. -/
theorem slice_hasWeakGradScalarOn_annularOseenPRaw (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (t : AddCircle T) :
    HasWeakGradScalarOn Set.univ
      (fun x ↦ annularOseenPRaw T F hψ (t, x))
      (fun x ↦ annularOseenDp T F hψ (t, x)) := fun k ↦
  (hasComplexMultiIndexWeakDeriv_lineDerivOp k (sliceP T F hψ t)).congr_ae
    (EventuallyEq.of_eq (funext (sliceP_apply T F hψ t)))
    (EventuallyEq.of_eq (funext (lineDerivOp_sliceP T F hψ t k)))

/-- Slicewise weak spatial gradient identity on $\mathbb{R}^3$ for `annularOseenPSubMean`. -/
theorem slice_hasWeakGradScalarOn_annularOseenPSubMean (T : ℝ) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) (t : AddCircle T) :
    HasWeakGradScalarOn Set.univ
      (fun x ↦ annularOseenPSubMean T F hψ (t, x))
      (fun x ↦ annularOseenDp T F hψ (t, x)) := fun k ↦
  hasComplexMultiIndexWeakDeriv_sub_const k
    (slice_hasWeakGradScalarOn_annularOseenPRaw T F hψ t k)
    (⨍ y in Metric.ball (0 : Euclid3) 1, annularOseenPRaw T F hψ (t, y))

/-- Space-time weak spatial Hessian identity on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$
for the annular Oseen velocity. -/
theorem hasSpaceTimeSpatialHessVec_annularOseen (T : ℝ) [Fact (0 < T)] (lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    HasSpaceTimeSpatialHessVec T
      (annularOseenU T lam s hs F hψ)
      (annularOseenDu T lam s hs F hψ)
      (annularOseenD2u T lam s hs F hψ) := by
  have hu_loc (j : Fin 3) : LocallyIntegrable
      (fun z ↦ annularOseenU T lam s hs F hψ z j) (torusSpaceMeasure T) :=
    ((PiLp.continuous_apply 2 _ j).comp
      (continuous_annularOseenU T lam s hs F hψ)).locallyIntegrable
  have hdu_loc (j k : Fin 3) : LocallyIntegrable
      (fun z ↦ annularOseenDu T lam s hs F hψ z (j, k)) (torusSpaceMeasure T) :=
    ((PiLp.continuous_apply 2 _ (j, k)).comp
      (continuous_annularOseenDu T lam s hs F hψ)).locallyIntegrable
  have hd2u_loc (j k l : Fin 3) : LocallyIntegrable
      (fun z ↦ annularOseenD2u T lam s hs F hψ z (j, k, l)) (torusSpaceMeasure T) :=
    ((PiLp.continuous_apply 2 _ (j, k, l)).comp
      (continuous_annularOseenD2u T lam s hs F hψ)).locallyIntegrable
  have hslice := slice_hasWeakSpatialHessVec_annularOseen T lam s hs F hψ
  refine ⟨fun j k ↦ hasSpaceTimeSpatialWeakDeriv_of_slicewise T (unitMultiIndex k)
      (hu_loc j) (hdu_loc j k) (Eventually.of_forall fun t ↦ (hslice t).1 j k),
    fun j k l ↦ ⟨hasSpaceTimeSpatialWeakDeriv_of_slicewise T
        (unitMultiIndex k + unitMultiIndex l)
        (hu_loc j) (hd2u_loc j k l)
        (Eventually.of_forall fun t ↦ ((hslice t).2 j k l).1),
      hasSpaceTimeSpatialWeakDeriv_of_slicewise T (unitMultiIndex l)
        (hdu_loc j k) (hd2u_loc j k l)
        (Eventually.of_forall fun t ↦ ((hslice t).2 j k l).2)⟩⟩

/-- Space-time weak spatial gradient identity on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$
for `annularOseenPRaw`. -/
theorem hasSpaceTimeSpatialGradScalar_annularOseenPRaw (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    HasSpaceTimeSpatialGradScalar T
      (annularOseenPRaw T F hψ) (annularOseenDp T F hψ) := fun k ↦
  hasSpaceTimeSpatialWeakDeriv_of_slicewise T (unitMultiIndex k)
    (continuous_annularOseenPRaw T F hψ).locallyIntegrable
    ((PiLp.continuous_apply 2 _ k).comp (continuous_annularOseenDp T F hψ)).locallyIntegrable
    (Eventually.of_forall fun t ↦ slice_hasWeakGradScalarOn_annularOseenPRaw T F hψ t k)

/-- Space-time weak spatial gradient identity on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$
for `annularOseenPSubMean`. -/
theorem hasSpaceTimeSpatialGradScalar_annularOseenPSubMean (T : ℝ) [Fact (0 < T)] (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    HasSpaceTimeSpatialGradScalar T
      (annularOseenPSubMean T F hψ) (annularOseenDp T F hψ) := fun k ↦
  hasSpaceTimeSpatialWeakDeriv_of_slicewise T (unitMultiIndex k)
    (continuous_annularOseenPSubMean T F hψ).locallyIntegrable
    ((PiLp.continuous_apply 2 _ k).comp (continuous_annularOseenDp T F hψ)).locallyIntegrable
    (Eventually.of_forall fun t ↦ slice_hasWeakGradScalarOn_annularOseenPSubMean T F hψ t k)

private lemma integral_haarAddCircle_fourier_mul_timePartial (T : ℝ) [Fact (0 < T)] (k : ℤ)
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) (x : Euclid3) :
    ∫ t : AddCircle T,
        (fourier k t : ℂ) *
          (liftPeriodicSpaceTime T (timePartialSpaceTime φ)
            (timePartialSpaceTime_periodic hφ.2.1) (t, x) : ℂ)
        ∂(@AddCircle.haarAddCircle T _) =
      -(Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) *
        ∫ t : AddCircle T,
          (fourier k t : ℂ) * (liftPeriodicSpaceTime T φ hφ.2.1 (t, x) : ℂ)
          ∂(@AddCircle.haarAddCircle T _) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ φ (τ, x)) :=
    hφ.1.comp (contDiff_id.prodMk contDiff_const)
  have hderiv_c (τ : ℝ) : HasDerivAt (fun r : ℝ ↦ (φ (r, x) : ℂ))
      ((deriv (fun r : ℝ ↦ φ (r, x)) τ : ℝ) : ℂ) τ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hd.differentiable (by simp) τ).hasDerivAt
  have hprod_deriv (τ : ℝ) :
      HasDerivAt (fun r : ℝ ↦ (fourier k (r : AddCircle T) : ℂ) * (φ (r, x) : ℂ))
        ((2 * Real.pi * Complex.I * (k : ℂ) / (T : ℂ) * (fourier k (τ : AddCircle T) : ℂ)) *
            (φ (τ, x) : ℂ) +
          (fourier k (τ : AddCircle T) : ℂ) *
            ((deriv (fun r : ℝ ↦ φ (r, x)) τ : ℝ) : ℂ)) τ :=
    (hasDerivAt_fourier T k τ).mul (hderiv_c τ)
  have hcont1 : Continuous (fun τ : ℝ ↦
      (2 * Real.pi * Complex.I * (k : ℂ) / (T : ℂ) * (fourier k (τ : AddCircle T) : ℂ)) *
        (φ (τ, x) : ℂ)) :=
    (continuous_const.mul ((fourier k).continuous.comp QuotientAddGroup.continuous_mk)).mul
      (Complex.continuous_ofReal.comp hd.continuous)
  have hcont_d : Continuous (fun τ : ℝ ↦ deriv (fun r : ℝ ↦ φ (r, x)) τ) :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ∞)).mp (hd.of_le (by simp))).2.2.continuous
  have hcont2 : Continuous (fun τ : ℝ ↦
      (fourier k (τ : AddCircle T) : ℂ) *
        ((deriv (fun r : ℝ ↦ φ (r, x)) τ : ℝ) : ℂ)) :=
    ((fourier k).continuous.comp QuotientAddGroup.continuous_mk).mul
      (Complex.continuous_ofReal.comp hcont_d)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hprod_deriv τ) ((hcont1.add hcont2).intervalIntegrable 0 T)
  have hper_end :
      (fourier k ((T : ℝ) : AddCircle T) : ℂ) * (φ (T, x) : ℂ) -
        (fourier k ((0 : ℝ) : AddCircle T) : ℂ) * (φ (0, x) : ℂ) = 0 := by
    have hT0 : ((T : ℝ) : AddCircle T) = ((0 : ℝ) : AddCircle T) := by simp
    have hφT : φ (T, x) = φ (0, x) := by simpa using hφ.periodic 0 x
    rw [hT0, hφT, sub_self]
  rw [hper_end, intervalIntegral.integral_add (hcont1.intervalIntegrable 0 T)
    (hcont2.intervalIntegrable 0 T)] at hftc
  have hT_pos : (0 : ℝ) < T := Fact.out
  let g1 : AddCircle T → ℂ := fun t ↦
    (fourier k t : ℂ) * (liftPeriodicSpaceTime T φ hφ.2.1 (t, x) : ℂ)
  let g2 : AddCircle T → ℂ := fun t ↦
    (fourier k t : ℂ) *
      (liftPeriodicSpaceTime T (timePartialSpaceTime φ)
        (timePartialSpaceTime_periodic hφ.2.1) (t, x) : ℂ)
  change ∫ t : AddCircle T, g2 t ∂(@AddCircle.haarAddCircle T _) =
    -(Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) *
      ∫ t : AddCircle T, g1 t ∂(@AddCircle.haarAddCircle T _)
  rw [AddCircle.integral_haarAddCircle, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage T 0 g2, ← AddCircle.intervalIntegral_preimage T 0 g1]
  simp only [zero_add, g1, g2, liftPeriodicSpaceTime_coe, timePartialSpaceTime_apply]
  have h1_eq : (∫ τ in (0 : ℝ)..T,
        (2 * Real.pi * Complex.I * (k : ℂ) / (T : ℂ) * (fourier k (τ : AddCircle T) : ℂ)) *
          (φ (τ, x) : ℂ)) =
      (Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) *
        ∫ τ in (0 : ℝ)..T, (fourier k (τ : AddCircle T) : ℂ) * (φ (τ, x) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    push_cast; ring
  rw [h1_eq] at hftc
  have hsolve :
      (∫ τ in (0 : ℝ)..T,
          (fourier k (τ : AddCircle T) : ℂ) *
            ((deriv (fun r : ℝ ↦ φ (r, x)) τ : ℝ) : ℂ)) =
        -(Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) *
          ∫ τ in (0 : ℝ)..T, (fourier k (τ : AddCircle T) : ℂ) * (φ (τ, x) : ℂ) := by
    linear_combination hftc
  rw [hsolve, Complex.real_smul, Complex.real_smul]
  ring

/-- Space-time weak shifted time-derivative identity $W = i s u + \partial_t u$ for the annular
Oseen solution. -/
theorem hasWeakShiftedTimeDerivVec_annularOseen (T : ℝ) [Fact (0 < T)] (lam s : ℝ)
    (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    HasWeakShiftedTimeDerivVec T s
      (annularOseenU T lam s hs F hψ) (annularOseenWt T lam s hs F hψ) := by
  refine ⟨(continuous_annularOseenU T lam s hs F hψ).locallyIntegrable,
    (continuous_annularOseenWt T lam s hs F hψ).locallyIntegrable, fun j φ hφ ↦ ?_⟩
  let uhat : ℤ → 𝓢(Euclid3, ℂ) := fun k ↦ 𝓕⁻ (annularUhat T lam s hs hψ k j)
  let Φt : AddCircle T × Euclid3 → ℂ := fun p ↦ (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ)
  let Φdt : AddCircle T × Euclid3 → ℂ := fun p ↦
    (liftPeriodicSpaceTime T (timePartialSpaceTime φ)
      (timePartialSpaceTime_periodic hφ.2.1) p : ℂ)
  have hΦt_c : Continuous Φt :=
    Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T hφ.1.continuous hφ.2.1)
  have hΦt_cs : HasCompactSupport Φt := by
    obtain ⟨_, _, hR⟩ := hφ.2.2
    exact (hasCompactSupport_liftPeriodicSpaceTime hφ.2.1 hR).comp_left Complex.ofReal_zero
  have hΦdt_c : Continuous Φdt :=
    Complex.continuous_ofReal.comp
      (continuous_liftPeriodicSpaceTime T hφ.timePartial.1.continuous hφ.timePartial.2.1)
  have hΦdt_cs : HasCompactSupport Φdt := by
    obtain ⟨_, _, hR⟩ := hφ.timePartial.2.2
    exact (hasCompactSupport_liftPeriodicSpaceTime hφ.timePartial.2.1 hR).comp_left
      Complex.ofReal_zero
  have hmode (k : ℤ) :
      ∫ p, ((fourier k p.1 : ℂ) * uhat k p.2) * ((Complex.I * (s : ℂ)) * Φt p - Φdt p)
          ∂(torusSpaceMeasure T) =
        ∫ p, ((fourier k p.1 : ℂ) *
            ((Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) * uhat k p.2)) * Φt p
          ∂(torusSpaceMeasure T) := by
    have hterm_c :
        Continuous (fun p : AddCircle T × Euclid3 ↦ (fourier k p.1 : ℂ) * uhat k p.2) :=
      ((fourier k).continuous.comp continuous_fst).mul ((uhat k).continuous.comp continuous_snd)
    have hterm_loc : LocallyIntegrable
        (fun p : AddCircle T × Euclid3 ↦ (fourier k p.1 : ℂ) * uhat k p.2)
        (torusSpaceMeasure T) := hterm_c.locallyIntegrable
    have hi1 : Integrable (fun p : AddCircle T × Euclid3 ↦
        ((fourier k p.1 : ℂ) * uhat k p.2) * ((Complex.I * (s : ℂ)) * Φt p))
        (torusSpaceMeasure T) := by
      have hi0 := hterm_loc.integrable_smul_right_of_hasCompactSupport hΦt_c hΦt_cs
      exact (hi0.const_mul (Complex.I * (s : ℂ))).congr (Eventually.of_forall fun p ↦ by
        simp only [smul_eq_mul]; ring)
    have hi2 : Integrable (fun p : AddCircle T × Euclid3 ↦
        ((fourier k p.1 : ℂ) * uhat k p.2) * Φdt p) (torusSpaceMeasure T) := by
      simpa only [smul_eq_mul] using
        hterm_loc.integrable_smul_right_of_hasCompactSupport hΦdt_c hΦdt_cs
    have hsplit : (fun p : AddCircle T × Euclid3 ↦
          ((fourier k p.1 : ℂ) * uhat k p.2) * ((Complex.I * (s : ℂ)) * Φt p - Φdt p)) =
        fun p ↦ ((fourier k p.1 : ℂ) * uhat k p.2) * ((Complex.I * (s : ℂ)) * Φt p) -
          ((fourier k p.1 : ℂ) * uhat k p.2) * Φdt p := by ext p; ring
    rw [hsplit, integral_sub hi1 hi2]
    have hswap2 : ∫ p, ((fourier k p.1 : ℂ) * uhat k p.2) * Φdt p ∂(torusSpaceMeasure T) =
        -(Complex.I * ((2 * Real.pi / T * (k : ℝ) : ℝ) : ℂ)) *
          ∫ p, ((fourier k p.1 : ℂ) * uhat k p.2) * Φt p ∂(torusSpaceMeasure T) := by
      have hi_t : Integrable (fun p : AddCircle T × Euclid3 ↦
          ((fourier k p.1 : ℂ) * uhat k p.2) * Φt p) (torusSpaceMeasure T) := by
        simpa only [smul_eq_mul] using
          hterm_loc.integrable_smul_right_of_hasCompactSupport hΦt_c hΦt_cs
      have hi2s : Integrable (fun z : Euclid3 × AddCircle T ↦
          ((fourier k z.2 : ℂ) * uhat k z.1) * Φdt (z.2, z.1))
          (volume.prod (@AddCircle.haarAddCircle T _)) := hi2.swap
      have hits : Integrable (fun z : Euclid3 × AddCircle T ↦
          ((fourier k z.2 : ℂ) * uhat k z.1) * Φt (z.2, z.1))
          (volume.prod (@AddCircle.haarAddCircle T _)) := hi_t.swap
      rw [torusSpaceMeasure_def,
        ← integral_prod_swap (fun p : AddCircle T × Euclid3 ↦
          ((fourier k p.1 : ℂ) * uhat k p.2) * Φdt p),
        ← integral_prod_swap (fun p : AddCircle T × Euclid3 ↦
          ((fourier k p.1 : ℂ) * uhat k p.2) * Φt p)]
      dsimp only [Prod.swap]
      rw [integral_prod (fun z : Euclid3 × AddCircle T ↦
          ((fourier k z.2 : ℂ) * uhat k z.1) * Φdt (z.2, z.1)) hi2s,
        integral_prod (fun z : Euclid3 × AddCircle T ↦
          ((fourier k z.2 : ℂ) * uhat k z.1) * Φt (z.2, z.1)) hits,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_def, Prod.swap]
      have hl : (∫ t : AddCircle T, ((fourier k t : ℂ) * uhat k x) * Φdt (t, x)
            ∂(@AddCircle.haarAddCircle T _)) =
          uhat k x * ∫ t : AddCircle T, (fourier k t : ℂ) * Φdt (t, x)
            ∂(@AddCircle.haarAddCircle T _) := by
        rw [← integral_const_mul]; congr 1; ext t; ring
      have hr : (∫ t : AddCircle T, ((fourier k t : ℂ) * uhat k x) * Φt (t, x)
            ∂(@AddCircle.haarAddCircle T _)) =
          uhat k x * ∫ t : AddCircle T, (fourier k t : ℂ) * Φt (t, x)
            ∂(@AddCircle.haarAddCircle T _) := by
        rw [← integral_const_mul]; congr 1; ext t; ring
      rw [hl, hr, integral_haarAddCircle_fourier_mul_timePartial T k hφ x]
      ring
    rw [hswap2]
    have hconst1 : ∫ p, ((fourier k p.1 : ℂ) * uhat k p.2) * ((Complex.I * (s : ℂ)) * Φt p)
          ∂(torusSpaceMeasure T) =
        (Complex.I * (s : ℂ)) * ∫ p, ((fourier k p.1 : ℂ) * uhat k p.2) * Φt p
          ∂(torusSpaceMeasure T) := by
      rw [← integral_const_mul]; congr 1; ext p; ring
    have hconstR : ∫ p, ((fourier k p.1 : ℂ) *
            ((Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) * uhat k p.2)) * Φt p
          ∂(torusSpaceMeasure T) =
        (Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) *
          ∫ p, ((fourier k p.1 : ℂ) * uhat k p.2) * Φt p ∂(torusSpaceMeasure T) := by
      rw [← integral_const_mul]; congr 1; ext p; ring
    rw [hconst1, hconstR]
    push_cast; ring
  have hlhs_eq : (fun p : AddCircle T × Euclid3 ↦
        annularOseenU T lam s hs F hψ p j * ((Complex.I * (s : ℂ)) * Φt p - Φdt p)) =
      fun p ↦ ∑ k ∈ F, ((fourier k p.1 : ℂ) * uhat k p.2) *
        ((Complex.I * (s : ℂ)) * Φt p - Φdt p) := by
    ext p; change (∑ k ∈ F, (fourier k p.1 : ℂ) * uhat k p.2) * _ = _; rw [Finset.sum_mul]
  have hrhs_eq : (fun p : AddCircle T × Euclid3 ↦
        annularOseenWt T lam s hs F hψ p j * Φt p) =
      fun p ↦ ∑ k ∈ F,
        ((fourier k p.1 : ℂ) *
          ((Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) * uhat k p.2)) *
        Φt p := by
    ext p
    change (∑ k ∈ F, (fourier k p.1 : ℂ) *
        (𝓕⁻ ((Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) •
          annularUhat T lam s hs hψ k j) : 𝓢(Euclid3, ℂ)) p.2) * Φt p = _
    simp only [FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
  have hintL (k : ℤ) : Integrable (fun p : AddCircle T × Euclid3 ↦
      ((fourier k p.1 : ℂ) * uhat k p.2) * ((Complex.I * (s : ℂ)) * Φt p - Φdt p))
      (torusSpaceMeasure T) := by
    have hterm_c :
        Continuous (fun p : AddCircle T × Euclid3 ↦ (fourier k p.1 : ℂ) * uhat k p.2) :=
      ((fourier k).continuous.comp continuous_fst).mul ((uhat k).continuous.comp continuous_snd)
    have htest_c : Continuous (fun p ↦ (Complex.I * (s : ℂ)) * Φt p - Φdt p) :=
      (continuous_const.mul hΦt_c).sub hΦdt_c
    have htest_cs : HasCompactSupport (fun p ↦ (Complex.I * (s : ℂ)) * Φt p - Φdt p) :=
      (hΦt_cs.mul_left).sub hΦdt_cs
    simpa only [smul_eq_mul] using
      hterm_c.locallyIntegrable.integrable_smul_right_of_hasCompactSupport htest_c htest_cs
  have hintR (k : ℤ) : Integrable (fun p : AddCircle T × Euclid3 ↦
      ((fourier k p.1 : ℂ) *
        ((Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) * uhat k p.2)) * Φt p)
      (torusSpaceMeasure T) := by
    have hterm_c : Continuous (fun p : AddCircle T × Euclid3 ↦
        (fourier k p.1 : ℂ) *
          ((Complex.I * ((s + (2 * Real.pi / T) * (k : ℝ) : ℝ) : ℂ)) * uhat k p.2)) :=
      ((fourier k).continuous.comp continuous_fst).mul
        (continuous_const.mul ((uhat k).continuous.comp continuous_snd))
    simpa only [smul_eq_mul] using
      hterm_c.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hΦt_c hΦt_cs
  change ∫ p, annularOseenU T lam s hs F hψ p j * ((Complex.I * (s : ℂ)) * Φt p - Φdt p)
      ∂(torusSpaceMeasure T) =
    ∫ p, annularOseenWt T lam s hs F hψ p j * Φt p ∂(torusSpaceMeasure T)
  rw [hlhs_eq, hrhs_eq, integral_finsetSum F fun k _ ↦ hintL k,
    integral_finsetSum F fun k _ ↦ hintR k]
  exact Finset.sum_congr rfl fun k _ ↦ hmode k

private lemma integrable_loc_mul_periodic (T : ℝ) [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → ℂ} (hu : LocallyIntegrable u (torusSpaceMeasure T))
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun q : AddCircle T × Euclid3 ↦
      u q * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ)) (torusSpaceMeasure T) := by
  obtain ⟨_, _, hR⟩ := hφ.2.2
  simpa only [smul_eq_mul, Function.comp_def] using
    hu.integrable_smul_right_of_hasCompactSupport
      (Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T hφ.1.continuous hφ.2.1))
      ((hasCompactSupport_liftPeriodicSpaceTime hφ.2.1 hR).comp_left Complex.ofReal_zero)

private lemma isDistributionalModifiedTimePeriodicOseen_of_weak (T : ℝ) [Fact (0 < T)]
    (lam s : ℝ) {f u Wt Dp : AddCircle T × Euclid3 → Vec3C}
    {Du : AddCircle T × Euclid3 → Mat3C} {D2u : AddCircle T × Euclid3 → Hess3C}
    {p : AddCircle T × Euclid3 → ℂ}
    (hf : LocallyIntegrable f (torusSpaceMeasure T))
    (hhess : HasSpaceTimeSpatialHessVec T u Du D2u)
    (hgrad : HasSpaceTimeSpatialGradScalar T p Dp)
    (htime : HasWeakShiftedTimeDerivVec T s u Wt)
    (hdiv : ∀ q : AddCircle T × Euclid3, ∑ k : Fin 3, Du q (k, k) = 0)
    (hpde : ∀ q : AddCircle T × Euclid3, ∀ j : Fin 3,
      Wt q j - (∑ k : Fin 3, D2u q (j, k, k)) - (lam : ℂ) * Du q (j, 0) + Dp q j = f q j) :
    IsDistributionalModifiedTimePeriodicOseen T lam s f u p := by
  refine ⟨htime.1, (hgrad 0).1, hf, fun φ hφ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · have hint (k : Fin 3) : Integrable (fun q : AddCircle T × Euclid3 ↦
        u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) φ)
          (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.2.1) q : ℂ))
        (torusSpaceMeasure T) :=
      integrable_loc_mul_periodic T (hhess.1 k k).1 (hφ.spaceMultiPartial (unitMultiIndex k))
    have hintR (k : Fin 3) : Integrable (fun q : AddCircle T × Euclid3 ↦
        (-1 : ℂ) * (Du q (k, k) * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ)))
        (torusSpaceMeasure T) :=
      (integrable_loc_mul_periodic T (hhess.1 k k).2.1 hφ).const_mul (-1 : ℂ)
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
    have hstep (k : Fin 3) :
        ∫ q, u q k * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime (unitMultiIndex k) φ)
            (spaceMultiPartialSpaceTime_periodic (unitMultiIndex k) hφ.2.1) q : ℂ)
          ∂(torusSpaceMeasure T) =
        ∫ q, (-1 : ℂ) * (Du q (k, k) * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ))
          ∂(torusSpaceMeasure T) := by
      rw [(hhess.1 k k).2.2 φ hφ, multiIndexAbs_unitMultiIndex, pow_one, integral_const_mul]
    simp_rw [hstep]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hintR k]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    have hfac : (∑ k : Fin 3, (-1 : ℂ) *
          (Du q (k, k) * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ))) =
        (-1 : ℂ) *
          ((∑ k : Fin 3, Du q (k, k)) * (liftPeriodicSpaceTime T φ hφ.2.1 q : ℂ)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hfac, hdiv q, zero_mul, mul_zero]; rfl
  · let Φt (j : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (fun r ↦ Φ r j) (hΦ j).2.1 q : ℂ)
    let Φdt (j : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T (timePartialSpaceTime (fun r ↦ Φ r j))
        (timePartialSpaceTime_periodic (hΦ j).2.1) q : ℂ)
    let Φd2 (j k : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T
        (spaceMultiPartialSpaceTime (unitMultiIndex k + unitMultiIndex k) (fun r ↦ Φ r j))
        (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)
    let Φd1 (j k : Fin 3) (q : AddCircle T × Euclid3) : ℂ :=
      (liftPeriodicSpaceTime T
        (spaceMultiPartialSpaceTime (unitMultiIndex k) (fun r ↦ Φ r j))
        (spaceMultiPartialSpaceTime_periodic _ (hΦ j).2.1) q : ℂ)
    have hL1_i (j : Fin 3) : Integrable (fun q ↦
        u q j * ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q)) (torusSpaceMeasure T) := by
      have ha := (integrable_loc_mul_periodic T (hhess.1 j 0).1 (hΦ j)).const_mul
        (Complex.I * (s : ℂ))
      have hb := integrable_loc_mul_periodic T (hhess.1 j 0).1 (hΦ j).timePartial
      exact (ha.sub hb).congr (Eventually.of_forall fun q ↦ by simp only [Pi.sub_apply]; ring)
    have hL2_i (j k : Fin 3) : Integrable (fun q ↦ u q j * Φd2 j k q) (torusSpaceMeasure T) :=
      integrable_loc_mul_periodic T (hhess.2 j k k).1.1 ((hΦ j).spaceMultiPartial _)
    have hL3_i (j : Fin 3) : Integrable (fun q ↦
        (lam : ℂ) * (u q j * Φd1 j 0 q)) (torusSpaceMeasure T) :=
      (integrable_loc_mul_periodic T (hhess.1 j 0).1 ((hΦ j).spaceMultiPartial _)).const_mul _
    have hL4_i (k : Fin 3) : Integrable (fun q ↦ p q * Φd1 k k q) (torusSpaceMeasure T) :=
      integrable_loc_mul_periodic T (hgrad k).1 ((hΦ k).spaceMultiPartial _)
    have hWt_loc (j : Fin 3) : LocallyIntegrable (fun q ↦ Wt q j) (torusSpaceMeasure T) :=
      htime.2.1.mono
        ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable
          htime.2.1.aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ PiLp.norm_apply_le (Wt q) j)
    have hR_i (j : Fin 3) : Integrable (fun q ↦
        (Wt q j - (∑ k : Fin 3, D2u q (j, k, k)) - (lam : ℂ) * Du q (j, 0) + Dp q j) * Φt j q)
        (torusSpaceMeasure T) := by
      have h1 := integrable_loc_mul_periodic T (hWt_loc j) (hΦ j)
      have h2 := integrable_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) ↦
        integrable_loc_mul_periodic T (hhess.2 j k k).1.2.1 (hΦ j)
      have h3 := (integrable_loc_mul_periodic T (hhess.1 j 0).2.1 (hΦ j)).const_mul (lam : ℂ)
      have h4 := integrable_loc_mul_periodic T (hgrad j).2.1 (hΦ j)
      exact (((h1.sub h2).sub h3).add h4).congr (Eventually.of_forall fun q ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, Fin.sum_univ_three]; ring)
    have hterm_eq (j : Fin 3) :
        ∫ q, (u q j * ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q) -
            (∑ k : Fin 3, u q j * Φd2 j k q) + (lam : ℂ) * (u q j * Φd1 j 0 q) -
            p q * Φd1 j j q) ∂(torusSpaceMeasure T) =
          ∫ q, (Wt q j - (∑ k : Fin 3, D2u q (j, k, k)) - (lam : ℂ) * Du q (j, 0) + Dp q j) *
            Φt j q ∂(torusSpaceMeasure T) := by
      have hsum2 : Integrable (fun q ↦ ∑ k : Fin 3, u q j * Φd2 j k q) (torusSpaceMeasure T) :=
        integrable_finsetSum Finset.univ fun k _ ↦ hL2_i j k
      have h12 : Integrable (fun q ↦ u q j * ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q) -
          ∑ k : Fin 3, u q j * Φd2 j k q) (torusSpaceMeasure T) := (hL1_i j).sub hsum2
      have h123 : Integrable (fun q ↦ u q j * ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q) -
          (∑ k : Fin 3, u q j * Φd2 j k q) + (lam : ℂ) * (u q j * Φd1 j 0 q))
          (torusSpaceMeasure T) := h12.add (hL3_i j)
      rw [integral_sub h123 (hL4_i j), integral_add h12 (hL3_i j), integral_sub (hL1_i j) hsum2,
        htime.2.2 j (fun r ↦ Φ r j) (hΦ j),
        integral_finsetSum Finset.univ fun k _ ↦ hL2_i j k, integral_const_mul]
      have hd2_eq (k : Fin 3) : ∫ q, u q j * Φd2 j k q ∂(torusSpaceMeasure T) =
          ∫ q, D2u q (j, k, k) * Φt j q ∂(torusSpaceMeasure T) := by
        have h2abs : multiIndexAbs (unitMultiIndex k + unitMultiIndex k) = 2 := by
          fin_cases k <;> decide
        rw [(hhess.2 j k k).1.2.2 _ (hΦ j), h2abs]; norm_num; rfl
      have hd1_eq : ∫ q, u q j * Φd1 j 0 q ∂(torusSpaceMeasure T) =
          -(∫ q, Du q (j, 0) * Φt j q ∂(torusSpaceMeasure T)) := by
        rw [(hhess.1 j 0).2.2 _ (hΦ j), multiIndexAbs_unitMultiIndex]; norm_num; rfl
      have hp_eq : ∫ q, p q * Φd1 j j q ∂(torusSpaceMeasure T) =
          -(∫ q, Dp q j * Φt j q ∂(torusSpaceMeasure T)) := by
        rw [(hgrad j).2.2 _ (hΦ j), multiIndexAbs_unitMultiIndex]; norm_num; rfl
      simp_rw [hd2_eq]
      rw [hd1_eq, hp_eq]
      have hWt_i : Integrable (fun q ↦ Wt q j * Φt j q) (torusSpaceMeasure T) :=
        integrable_loc_mul_periodic T (hWt_loc j) (hΦ j)
      have hD2_k (k : Fin 3) :
          Integrable (fun q ↦ D2u q (j, k, k) * Φt j q) (torusSpaceMeasure T) :=
        integrable_loc_mul_periodic T (hhess.2 j k k).1.2.1 (hΦ j)
      have hD2_i : Integrable (fun q ↦ ∑ k : Fin 3, D2u q (j, k, k) * Φt j q)
          (torusSpaceMeasure T) := integrable_finsetSum Finset.univ fun k _ ↦ hD2_k k
      have hDu_i : Integrable (fun q ↦ (lam : ℂ) * (Du q (j, 0) * Φt j q))
          (torusSpaceMeasure T) :=
        (integrable_loc_mul_periodic T (hhess.1 j 0).2.1 (hΦ j)).const_mul (lam : ℂ)
      have hDp_i : Integrable (fun q ↦ Dp q j * Φt j q) (torusSpaceMeasure T) :=
        integrable_loc_mul_periodic T (hgrad j).2.1 (hΦ j)
      have hWtD2 : Integrable (fun q ↦
          Wt q j * Φt j q - ∑ k : Fin 3, D2u q (j, k, k) * Φt j q)
          (torusSpaceMeasure T) := hWt_i.sub hD2_i
      have hWtD2Du : Integrable (fun q ↦ Wt q j * Φt j q -
          (∑ k : Fin 3, D2u q (j, k, k) * Φt j q) - (lam : ℂ) * (Du q (j, 0) * Φt j q))
          (torusSpaceMeasure T) := hWtD2.sub hDu_i
      change (∫ q, Wt q j * Φt j q ∂(torusSpaceMeasure T)) -
          (∑ k : Fin 3, ∫ q, D2u q (j, k, k) * Φt j q ∂(torusSpaceMeasure T)) +
          (lam : ℂ) * -(∫ q, Du q (j, 0) * Φt j q ∂(torusSpaceMeasure T)) -
          -(∫ q, Dp q j * Φt j q ∂(torusSpaceMeasure T)) = _
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hD2_k k,
        mul_neg, sub_neg_eq_add, ← integral_const_mul, ← sub_eq_add_neg,
        ← integral_sub hWt_i hD2_i, ← integral_sub hWtD2 hDu_i,
        ← integral_add hWtD2Du hDp_i]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      simp only [Fin.sum_univ_three]; ring
    have hL_tot (j : Fin 3) : Integrable (fun q ↦
        u q j * ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q) -
          (∑ k : Fin 3, u q j * Φd2 j k q) + (lam : ℂ) * (u q j * Φd1 j 0 q) -
          p q * Φd1 j j q) (torusSpaceMeasure T) :=
      (((hL1_i j).sub (integrable_finsetSum Finset.univ fun k _ ↦ hL2_i j k)).add
        (hL3_i j)).sub (hL4_i j)
    have hrewL : ∫ q, ((∑ j : Fin 3, u q j *
          ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q - (∑ k : Fin 3, Φd2 j k q) +
            (lam : ℂ) * Φd1 j 0 q)) - p q * ∑ k : Fin 3, Φd1 k k q) ∂(torusSpaceMeasure T) =
        ∫ q, ∑ j : Fin 3, (u q j * ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q) -
          (∑ k : Fin 3, u q j * Φd2 j k q) + (lam : ℂ) * (u q j * Φd1 j 0 q) -
          p q * Φd1 j j q) ∂(torusSpaceMeasure T) := by
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      simp only [Fin.sum_univ_three]; ring
    change ∫ q, ((∑ j : Fin 3, u q j *
          ((Complex.I * (s : ℂ)) * Φt j q - Φdt j q - (∑ k : Fin 3, Φd2 j k q) +
            (lam : ℂ) * Φd1 j 0 q)) - p q * ∑ k : Fin 3, Φd1 k k q) ∂(torusSpaceMeasure T) =
      ∫ q, ∑ j : Fin 3, f q j * Φt j q ∂(torusSpaceMeasure T)
    rw [hrewL, integral_finsetSum Finset.univ fun j _ ↦ hL_tot j]
    simp_rw [hterm_eq]
    rw [← integral_finsetSum Finset.univ fun j _ ↦ hR_i j]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hpde q j]

/-- Distributional modified time-periodic Oseen equation for `(annularOseenU, annularOseenPRaw)`.
-/
theorem isDistributionalModifiedTimePeriodicOseen_annularOseenPRaw (T : ℝ) [Fact (0 < T)]
    (lam s : ℝ) (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    IsDistributionalModifiedTimePeriodicOseen T lam s
      (annularOseenForcing T F ψ) (annularOseenU T lam s hs F hψ)
      (annularOseenPRaw T F hψ) :=
  isDistributionalModifiedTimePeriodicOseen_of_weak T lam s
    (continuous_annularOseenForcing T F ψ).locallyIntegrable
    (hasSpaceTimeSpatialHessVec_annularOseen T lam s hs F hψ)
    (hasSpaceTimeSpatialGradScalar_annularOseenPRaw T F hψ)
    (hasWeakShiftedTimeDerivVec_annularOseen T lam s hs F hψ)
    (annularOseen_div_free T lam s hs F hψ)
    (annularOseen_pointwise_pde T lam s hs F hψ)

/-- Distributional modified time-periodic Oseen equation for
`(annularOseenU, annularOseenPSubMean)`. -/
theorem isDistributionalModifiedTimePeriodicOseen_annularOseenPSubMean (T : ℝ) [Fact (0 < T)]
    (lam s : ℝ) (hs : s ∉ latticeMultipleSet (2 * Real.pi / T)) (F : Finset ℤ)
    {ψ : ℤ → Fin 3 → 𝓢(Euclid3, ℂ)} (hψ : IsAnnularSymbol ψ) :
    IsDistributionalModifiedTimePeriodicOseen T lam s
      (annularOseenForcing T F ψ) (annularOseenU T lam s hs F hψ)
      (annularOseenPSubMean T F hψ) :=
  isDistributionalModifiedTimePeriodicOseen_of_weak T lam s
    (continuous_annularOseenForcing T F ψ).locallyIntegrable
    (hasSpaceTimeSpatialHessVec_annularOseen T lam s hs F hψ)
    (hasSpaceTimeSpatialGradScalar_annularOseenPSubMean T F hψ)
    (hasWeakShiftedTimeDerivVec_annularOseen T lam s hs F hψ)
    (annularOseen_div_free T lam s hs F hψ)
    (annularOseen_pointwise_pde T lam s hs F hψ)

end WeakDerivativesAndDistributionalPDE


end TauCeti.PDE
