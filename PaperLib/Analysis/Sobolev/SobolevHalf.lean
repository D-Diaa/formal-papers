/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import PaperLib.Analysis.Sobolev.ComplexWkp

import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
import PaperLib.Analysis.EllipticBoundarySystems.HalfSpaceTrace
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.Trace.Extension
import TauCeti.Analysis.Sobolev.Trace.Hyperplane
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Intrinsic Fractional Complex Sobolev Spaces $H^{k + 1/2}(\mathbb{R}^m; \mathbb{C})$

Intrinsic complex Hilbert fractional Sobolev spaces $H^{k + 1/2}(\mathbb{R}^m; \mathbb{C})$ for
integer orders $k \in \mathbb{N}$ on `EuclideanSpace ℝ (Fin m)`, equipped with real/imaginary
projections, higher-order weak coordinate partial derivative maps, Hilbert norm axioms, the
lower $L^2(\mathbb{R}^m; \mathbb{C})$ embedding, classical test-function norm bounds, and a
smooth compactly supported non-vacuity witness.

## Main declarations

* `ComplexSobolev.lpTopToUniv`, `ComplexSobolev.lpTopToUniv_ae`,
  `ComplexSobolev.lpTopToUniv_symm_ae`.
* `ComplexSobolev.lpComplexReL`, `ComplexSobolev.lpComplexImL`,
  `ComplexSobolev.lpComplexReL_ae`, `ComplexSobolev.lpComplexImL_ae`,
  `ComplexSobolev.lpComplexReL_smul`, `ComplexSobolev.lpComplexImL_smul`,
  `ComplexSobolev.norm_sq_lpComplex_eq`.
* `ComplexSobolev.wkpPartialSeq`, `ComplexSobolev.wkpPartialAtL`,
  `ComplexSobolev.wkpPartialAtL_def`, `ComplexSobolev.norm_wkpPartialAtL_le`,
  `ComplexSobolev.wkpPartialAtL_zero_eq`, `ComplexSobolev.iteratedCoordPartial`,
  `ComplexSobolev.iteratedCoordPartial_zero`, `ComplexSobolev.iteratedCoordPartial_succ`,
  `ComplexSobolev.wkpPartialAtL_ofTestFunctionₗ_ae`,
  `ComplexSobolev.norm_ofTestFunctionₗ_le_sum_wkpPartialAtL`,
  `ComplexSobolev.iteratedCoordPartial_contDiff`,
  `ComplexSobolev.iteratedCoordPartial_hasCompactSupport`.
* `ComplexSobolev.MemRealSobolevHalf`, `ComplexSobolev.memRealSobolevHalf_iff`,
  `ComplexSobolev.MemSobolevHalf`,
  `ComplexSobolev.memSobolevHalf_def`, `ComplexSobolev.sobolevHalfNormSq`,
  `ComplexSobolev.sobolevHalfNorm`, `ComplexSobolev.sobolevHalfNorm_def`,
  `ComplexSobolev.sobolevHalfNorm_sq`, `ComplexSobolev.sobolevHalfNormSq_nonneg`,
  `ComplexSobolev.sobolevHalfNorm_nonneg`, `ComplexSobolev.sobolevHalfNormSq_eq_of_witness`,
  `ComplexSobolev.sobolevHalfNormSq_of_notMem`, `ComplexSobolev.sobolevHalfNorm_of_notMem`,
  `ComplexSobolev.memSobolevHalf_zero`, `ComplexSobolev.sobolevHalfNormSq_zero`,
  `ComplexSobolev.sobolevHalfNorm_zero`, `ComplexSobolev.memSobolevHalf_neg`,
  `ComplexSobolev.sobolevHalfNormSq_neg`, `ComplexSobolev.sobolevHalfNorm_neg`,
  `ComplexSobolev.memSobolevHalf_smul`, `ComplexSobolev.sobolevHalfNormSq_smul`,
  `ComplexSobolev.sobolevHalfNorm_smul`, `ComplexSobolev.memSobolevHalf_add`,
  `ComplexSobolev.sobolevHalfNorm_add_le`, `ComplexSobolev.norm_le_sobolevHalfNorm`,
  `ComplexSobolev.sobolevHalfNorm_eq_zero_iff`, `ComplexSobolev.exists_nonzero_memSobolevHalf`.
-/

public section

noncomputable section

namespace ComplexSobolev

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: $L^2$ Identifications and Complex Projections -/

section LpComplexMaps

private lemma le_one_smul_restrict_top {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) : μ ≤ (1 : ℝ≥0∞) • μ.restrict (⊤ : Opens E) := by
  rw [one_smul ℝ≥0∞, Opens.coe_top, Measure.restrict_univ]

private lemma restrict_top_le_one_smul {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) : μ.restrict (⊤ : Opens E) ≤ (1 : ℝ≥0∞) • μ := by
  rw [one_smul ℝ≥0∞]
  exact Measure.restrict_le_self

private lemma ae_of_ae_restrict_top {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂(μ.restrict (⊤ : Opens E)), p x) :
    ∀ᵐ x ∂μ, p x := by
  have h' : (μ.restrict (⊤ : Opens E)) {x | ¬ p x} = 0 := ae_iff.mp h
  rw [Opens.coe_top, Measure.restrict_univ] at h'
  exact ae_iff.mpr h'

private def lpTopToUnivCLM (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 (μ.restrict (⊤ : Opens E)) →L[ℝ] Lp 𝕜 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (E := 𝕜) (p := 2) (c := 1) ENNReal.one_ne_top
    (le_one_smul_restrict_top μ)

private def lpUnivToTopCLM (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 μ →L[ℝ] Lp 𝕜 2 (μ.restrict (⊤ : Opens E)) :=
  Lp.LpToLpOfMeasureLeSMul (E := 𝕜) (p := 2) (c := 1) ENNReal.one_ne_top
    (restrict_top_le_one_smul μ)

private lemma lpTopToUnivCLM_ae (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 (μ.restrict (⊤ : Opens E))) :
    (lpTopToUnivCLM E μ 𝕜 f : E → 𝕜) =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := 𝕜) (p := 2) (c := 1) ENNReal.one_ne_top
    (le_one_smul_restrict_top μ) f

private lemma lpUnivToTopCLM_ae (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (𝕜 : Type*) [RCLike 𝕜] (f : Lp 𝕜 2 μ) :
    (lpUnivToTopCLM E μ 𝕜 f : E → 𝕜) =ᵐ[μ] f :=
  ae_of_ae_restrict_top (Lp.coeFn_LpToLpOfMeasureLeSMul (E := 𝕜) (p := 2) (c := 1)
    ENNReal.one_ne_top (restrict_top_le_one_smul μ) f)

/-- Isometric identification between `Lp 𝕜 2 (μ.restrict ⊤)` and `Lp 𝕜 2 μ`. -/
def lpTopToUniv {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {𝕜 : Type*} [RCLike 𝕜] :
    Lp 𝕜 2 (μ.restrict (⊤ : Opens E)) ≃ₗᵢ[ℝ] Lp 𝕜 2 μ where
  toFun := lpTopToUnivCLM E μ 𝕜
  invFun := lpUnivToTopCLM E μ 𝕜
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv x := Lp.ext (ae_restrict_of_ae
    ((lpUnivToTopCLM_ae E μ 𝕜 (lpTopToUnivCLM E μ 𝕜 x)).trans
      (lpTopToUnivCLM_ae E μ 𝕜 x)))
  right_inv x := Lp.ext ((lpTopToUnivCLM_ae E μ 𝕜 (lpUnivToTopCLM E μ 𝕜 x)).trans
    (lpUnivToTopCLM_ae E μ 𝕜 x))
  norm_map' x := by
    have h1 : ‖lpTopToUnivCLM E μ 𝕜 x‖ ≤ ‖x‖ := by
      have hop : ‖lpTopToUnivCLM E μ 𝕜‖ ≤ 1 := by
        simpa [lpTopToUnivCLM] using
          (Lp.norm_LpToLpOfMeasureLeSMul_le (E := 𝕜) (p := 2) (c := 1) ENNReal.one_ne_top
            (le_one_smul_restrict_top μ))
      exact ((lpTopToUnivCLM E μ 𝕜).le_opNorm x).trans
        ((mul_le_mul_of_nonneg_right hop (norm_nonneg x)).trans_eq (one_mul _))
    have h2 : ‖x‖ ≤ ‖lpTopToUnivCLM E μ 𝕜 x‖ := by
      have hx : lpUnivToTopCLM E μ 𝕜 (lpTopToUnivCLM E μ 𝕜 x) = x :=
        Lp.ext (ae_restrict_of_ae
          ((lpUnivToTopCLM_ae E μ 𝕜 (lpTopToUnivCLM E μ 𝕜 x)).trans
            (lpTopToUnivCLM_ae E μ 𝕜 x)))
      have hop : ‖lpUnivToTopCLM E μ 𝕜‖ ≤ 1 := by
        simpa [lpUnivToTopCLM] using
          (Lp.norm_LpToLpOfMeasureLeSMul_le (E := 𝕜) (p := 2) (c := 1) ENNReal.one_ne_top
            (restrict_top_le_one_smul μ))
      calc ‖x‖ = ‖lpUnivToTopCLM E μ 𝕜 (lpTopToUnivCLM E μ 𝕜 x)‖ := by rw [hx]
        _ ≤ ‖lpUnivToTopCLM E μ 𝕜‖ * ‖lpTopToUnivCLM E μ 𝕜 x‖ :=
          (lpUnivToTopCLM E μ 𝕜).le_opNorm _
        _ ≤ 1 * ‖lpTopToUnivCLM E μ 𝕜 x‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
        _ = ‖lpTopToUnivCLM E μ 𝕜 x‖ := one_mul _
    exact le_antisymm h1 h2

theorem lpTopToUniv_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 (μ.restrict (⊤ : Opens E))) :
    (lpTopToUniv f : E → 𝕜) =ᵐ[μ] f :=
  lpTopToUnivCLM_ae E μ 𝕜 f

theorem lpTopToUniv_symm_ae {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {𝕜 : Type*} [RCLike 𝕜] (f : Lp 𝕜 2 μ) :
    (lpTopToUniv.symm f : E → 𝕜) =ᵐ[μ] f :=
  lpUnivToTopCLM_ae E μ 𝕜 f

/-- Pointwise real-part projection `Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν`. -/
def lpComplexReL {α : Type*} [MeasurableSpace α] (ν : Measure α) : Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  Complex.reCLM.compLpL 2 ν

/-- Pointwise imaginary-part projection `Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν`. -/
def lpComplexImL {α : Type*} [MeasurableSpace α] (ν : Measure α) : Lp ℂ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  Complex.imCLM.compLpL 2 ν

theorem lpComplexReL_ae {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : Lp ℂ 2 ν) :
    ∀ᵐ x ∂ν, lpComplexReL ν f x = (f x).re :=
  Complex.reCLM.coeFn_compLpL f

theorem lpComplexImL_ae {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : Lp ℂ 2 ν) :
    ∀ᵐ x ∂ν, lpComplexImL ν f x = (f x).im :=
  Complex.imCLM.coeFn_compLpL f

@[simp] theorem lpComplexReL_smul {α : Type*} [MeasurableSpace α] (ν : Measure α) (c : ℂ)
    (f : Lp ℂ 2 ν) :
    lpComplexReL ν (c • f) = c.re • lpComplexReL ν f - c.im • lpComplexImL ν f := by
  apply Lp.ext
  filter_upwards [lpComplexReL_ae ν (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_sub (c.re • lpComplexReL ν f) (c.im • lpComplexImL ν f),
    Lp.coeFn_smul c.re (lpComplexReL ν f), Lp.coeFn_smul c.im (lpComplexImL ν f),
    lpComplexReL_ae ν f, lpComplexImL_ae ν f] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_re, h3, Pi.sub_apply, h4, h5,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7]

@[simp] theorem lpComplexImL_smul {α : Type*} [MeasurableSpace α] (ν : Measure α) (c : ℂ)
    (f : Lp ℂ 2 ν) :
    lpComplexImL ν (c • f) = c.im • lpComplexReL ν f + c.re • lpComplexImL ν f := by
  apply Lp.ext
  filter_upwards [lpComplexImL_ae ν (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_add (c.im • lpComplexReL ν f) (c.re • lpComplexImL ν f),
    Lp.coeFn_smul c.im (lpComplexReL ν f), Lp.coeFn_smul c.re (lpComplexImL ν f),
    lpComplexReL_ae ν f, lpComplexImL_ae ν f] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, Complex.mul_im, h3, Pi.add_apply, h4, h5,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h6, h7]
  ring

theorem norm_sq_lpComplex_eq {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : Lp ℂ 2 ν) :
    ‖f‖ ^ 2 = ‖lpComplexReL ν f‖ ^ 2 + ‖lpComplexImL ν f‖ ^ 2 := by
  have hadd : ENNReal.ofReal (‖f‖ ^ 2) = ENNReal.ofReal (‖lpComplexReL ν f‖ ^ 2 +
      ‖lpComplexImL ν f‖ ^ 2) := by
    rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      TauCeti.PDE.ofReal_norm_sq_eq_lintegral f,
      TauCeti.PDE.ofReal_norm_sq_eq_lintegral (lpComplexReL ν f),
      TauCeti.PDE.ofReal_norm_sq_eq_lintegral (lpComplexImL ν f)]
    have hmeas1 : AEMeasurable (fun x ↦ ENNReal.ofReal (‖lpComplexReL ν f x‖ ^ 2)) ν :=
      ((Lp.aestronglyMeasurable _).aemeasurable.norm.pow_const 2).ennreal_ofReal
    rw [← lintegral_add_left' hmeas1]
    refine lintegral_congr_ae ?_
    filter_upwards [lpComplexReL_ae ν f, lpComplexImL_ae ν f] with x hre him
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hre, him]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      sq, sq]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hadd

end LpComplexMaps

/-! ### Section 2: Iterated Partial Derivatives on `W^{k,2}(ℝ^m)` and Test-Function Bounds -/

section WkpPartials

/-- Iterated weak coordinate partial derivative operator of order `j` along multi-index
`α : Fin j → Fin m` on `W^{j,2}(ℝ^m)`. -/
def wkpPartialSeq {m : ℕ} :
    (j : ℕ) → (Fin j → Fin m) →
    TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 j →L[ℝ]
      TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 0
  | 0, _ => ContinuousLinearMap.id ℝ _
  | j + 1, α => (wkpPartialSeq j (Fin.tail α)).comp
      (wkpPartialDerivL (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin m)))) (p := 2) (α 0) j)

/-- Weak coordinate partial derivative `∂^α` (`α : Fin j → Fin m`) from `W^{k,2}(ℝ^m)` into
`L²(ℝ^m)` for `j ≤ k`. -/
def wkpPartialAtL {m : ℕ} (k j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin m) :
    TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  ((lpTopToUniv (E := EuclideanSpace ℝ (Fin m))
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap).comp
    ((TauCeti.Wkp.valueL (E := EuclideanSpace ℝ (Fin m))
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin m))))
        (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin m)))) (p := 2) 0).comp
      ((wkpPartialSeq j α).comp
        (wkpCastLEL (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
          (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin m)))) (p := 2) hjk)))

theorem wkpPartialAtL_def {m : ℕ} (k j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin m) :
    wkpPartialAtL k j hjk α =
      ((lpTopToUniv (E := EuclideanSpace ℝ (Fin m))
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
          (𝕜 := ℝ)).toLinearIsometry.toContinuousLinearMap).comp
        ((TauCeti.Wkp.valueL (E := EuclideanSpace ℝ (Fin m))
            (mu := (volume : Measure (EuclideanSpace ℝ (Fin m))))
            (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin m)))) (p := 2) 0).comp
          ((wkpPartialSeq j α).comp
            (wkpCastLEL (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
              (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin m)))) (p := 2) hjk))) := by rfl

theorem norm_wkpPartialAtL_le {m : ℕ} (k j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin m)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k) :
    ‖wkpPartialAtL k j hjk α u‖ ≤ ‖u‖ := by
  have hseq : ∀ (l : ℕ) (β : Fin l → Fin m)
      (w : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 l),
      ‖wkpPartialSeq l β w‖ ≤ ‖w‖ := by
    intro l
    induction l with
    | zero => intro _ w; rw [wkpPartialSeq, ContinuousLinearMap.id_apply]
    | succ l ih =>
      intro β w
      rw [wkpPartialSeq, ContinuousLinearMap.comp_apply, wkpPartialDerivL_def]
      refine (ih (Fin.tail β) _).trans ?_
      have hbd := norm_wkpDirectionalDerivL_two_le (EuclideanSpace.single (β 0) (1 : ℝ)) l w
      have hn1 : ‖EuclideanSpace.single (β 0) (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
      exact hbd.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 (norm_nonneg w))
  rw [wkpPartialAtL_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
    ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_zero,
    ContinuousLinearMap.comp_apply]
  exact (hseq j α _).trans (norm_wkpCastLEL_le hjk u)

theorem wkpPartialAtL_zero_eq {m : ℕ} (k : ℕ) (α : Fin 0 → Fin m)
    (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k) :
    wkpPartialAtL k 0 (Nat.zero_le k) α u = lpTopToUniv (TauCeti.Wkp.value k u) := by
  rw [wkpPartialAtL_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, wkpPartialSeq, ContinuousLinearMap.id_apply,
    TauCeti.Wkp.valueL_apply, value_wkpCastLEL]

/-- Classical iterated coordinate partial derivative along `α : Fin j → Fin m` on
`EuclideanSpace ℝ (Fin m)`. -/
def iteratedCoordPartial {m : ℕ} :
    (j : ℕ) → (Fin j → Fin m) → (EuclideanSpace ℝ (Fin m) → ℝ) →
      (EuclideanSpace ℝ (Fin m) → ℝ)
  | 0, _, f => f
  | j + 1, α, f =>
    iteratedCoordPartial j (Fin.tail α) (PaperLib.Analysis.PDE.partialDeriv (α 0) f)

@[simp] theorem iteratedCoordPartial_zero {m : ℕ} (α : Fin 0 → Fin m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    iteratedCoordPartial 0 α f = f := by rfl

theorem iteratedCoordPartial_succ {m j : ℕ} (α : Fin (j + 1) → Fin m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    iteratedCoordPartial (j + 1) α f =
      iteratedCoordPartial j (Fin.tail α) (PaperLib.Analysis.PDE.partialDeriv (α 0) f) := by rfl

private lemma wkpPartialSeq_ofContDiff_ae {m : ℕ} :
    ∀ (j : ℕ) (α : Fin j → Fin m)
      (u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 j)
      {f : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ j f →
      (TauCeti.Wkp.value j u : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin m)))] f →
      (TauCeti.Wkp.value 0 (wkpPartialSeq j α u) : EuclideanSpace ℝ (Fin m) → ℝ)
        =ᵐ[volume] iteratedCoordPartial j α f
  | 0, α, u, f, _, hu => by
      rw [wkpPartialSeq, ContinuousLinearMap.id_apply, iteratedCoordPartial]
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu
  | j + 1, α, u, f, hf, hu => by
      rw [wkpPartialSeq, ContinuousLinearMap.comp_apply, iteratedCoordPartial]
      have hf1 : ContDiffOn ℝ 1 f (⊤ : Opens (EuclideanSpace ℝ (Fin m))) :=
        (hf.of_le (by exact_mod_cast (by omega : 1 ≤ j + 1))).contDiffOn
      have hderiv_ae := value_wkpPartialDerivL_ae_of_contDiffOn (α 0) j u hf1 hu
      have hf_tail : ContDiff ℝ j (PaperLib.Analysis.PDE.partialDeriv (α 0) f) :=
        PaperLib.Analysis.PDE.ContDiff.partialDeriv hf le_rfl (α 0)
      exact wkpPartialSeq_ofContDiff_ae j (Fin.tail α) (wkpPartialDerivL (α 0) j u)
        hf_tail hderiv_ae

/-- Weak partial derivative `wkpPartialAtL` of a test function agrees a.e. with
`iteratedCoordPartial`. -/
theorem wkpPartialAtL_ofTestFunctionₗ_ae {m : ℕ} (k j : ℕ) (hjk : j ≤ k) (α : Fin j → Fin m)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    (wkpPartialAtL k j hjk α (TauCeti.Wkp.ofTestFunctionₗ k φ) :
      EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[volume] iteratedCoordPartial j α (φ : _ → ℝ) := by
  rw [wkpPartialAtL_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply, ContinuousLinearMap.comp_apply]
  refine (lpTopToUniv_ae _).trans ?_
  have hval : (TauCeti.Wkp.value j (wkpCastLEL hjk (TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
      (Omega := ⊤) (p := 2) k φ)) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin m)))] (φ : _ → ℝ) := by
    rw [value_wkpCastLEL, TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ
  exact wkpPartialSeq_ofContDiff_ae j α _ ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)) hval

private lemma iteratedCoordPartial_succ_right {m : ℕ} :
    ∀ (j : ℕ) (α : Fin (j + 1) → Fin m) {f : EuclideanSpace ℝ (Fin m) → ℝ},
      ContDiff ℝ (j + 1) f →
      ∀ x : EuclideanSpace ℝ (Fin m),
        iteratedCoordPartial (j + 1) α f x =
          iteratedCoordPartial j (Fin.init α)
            (PaperLib.Analysis.PDE.partialDeriv (α (Fin.last j)) f) x
  | 0, α, f, _, x => by
      simp [iteratedCoordPartial]
  | j + 1, α, f, hf, x => by
      rw [iteratedCoordPartial]
      have h1 := iteratedCoordPartial_succ_right j (Fin.tail α)
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hf le_rfl (α 0)) x
      have hcomm : ∀ y, PaperLib.Analysis.PDE.partialDeriv ((Fin.tail α) (Fin.last j))
          (PaperLib.Analysis.PDE.partialDeriv (α 0) f) y =
          PaperLib.Analysis.PDE.partialDeriv (α 0)
            (PaperLib.Analysis.PDE.partialDeriv (α (Fin.last (j + 1))) f) y :=
        fun y ↦ PaperLib.Analysis.PDE.partialDeriv_comm
          ((hf.contDiffAt).of_le (by exact_mod_cast (by omega : 2 ≤ j + 2))) _ _
      have hfun : PaperLib.Analysis.PDE.partialDeriv ((Fin.tail α) (Fin.last j))
          (PaperLib.Analysis.PDE.partialDeriv (α 0) f) =
          PaperLib.Analysis.PDE.partialDeriv (α 0)
            (PaperLib.Analysis.PDE.partialDeriv (α (Fin.last (j + 1))) f) :=
        funext hcomm
      rw [h1, hfun]
      rfl

private lemma iteratedFDeriv_coord_eq_iteratedCoordPartial {m : ℕ} :
    ∀ (j : ℕ) (α : Fin j → Fin m) {f : EuclideanSpace ℝ (Fin m) → ℝ},
      ContDiff ℝ j f →
      ∀ x : EuclideanSpace ℝ (Fin m),
        iteratedFDeriv ℝ j f x (fun s ↦ EuclideanSpace.single (α s) (1 : ℝ)) =
          iteratedCoordPartial j α f x
  | 0, α, f, _, x => by
      simp [iteratedCoordPartial, iteratedFDeriv_zero_apply]
  | j + 1, α, f, hf, x => by
      rw [iteratedCoordPartial_succ_right j α hf x, iteratedFDeriv_succ_apply_right]
      let ev : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (α (Fin.last j)) (1 : ℝ))
      have hf' : ContDiff ℝ j (fderiv ℝ f) :=
        hf.fderiv_right (by exact_mod_cast (le_refl (j + 1)))
      have hev := ev.iteratedFDeriv_comp_left (n := j) (hf'.contDiffAt (x := x)) le_rfl
      have hcomp : ev ∘ fderiv ℝ f =
          PaperLib.Analysis.PDE.partialDeriv (α (Fin.last j)) f := by
        ext y; rfl
      have hev_app := congrArg
        (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin m)) ℝ ↦
          M (fun s : Fin j ↦ EuclideanSpace.single (α s.castSucc) (1 : ℝ))) hev
      rw [hcomp] at hev_app
      have hev_eq :
          (iteratedFDeriv ℝ j (fderiv ℝ f) x
              (fun s : Fin j ↦ EuclideanSpace.single (α s.castSucc) (1 : ℝ)))
              (EuclideanSpace.single (α (Fin.last j)) (1 : ℝ)) =
            iteratedFDeriv ℝ j (PaperLib.Analysis.PDE.partialDeriv (α (Fin.last j)) f) x
              (fun s : Fin j ↦ EuclideanSpace.single (α s.castSucc) (1 : ℝ)) :=
        hev_app.symm
      have hind := iteratedFDeriv_coord_eq_iteratedCoordPartial j (Fin.init α)
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hf le_rfl (α (Fin.last j))) x
      exact hev_eq.trans hind

private lemma norm_multilinear_le_sum_basis {m : ℕ} :
    ∀ (j : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin m)) ℝ),
      ‖M‖ ≤ ∑ α : Fin j → Fin m, |M (fun s ↦ EuclideanSpace.single (α s) (1 : ℝ))|
  | 0, M => by
      refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        fun v ↦ ?_
      let d0 : Fin 0 → Fin m := fun s ↦ Fin.elim0 s
      have hv : v = fun s ↦ EuclideanSpace.single (d0 s) (1 : ℝ) := Subsingleton.elim _ _
      have hle : |M (fun s ↦ EuclideanSpace.single (d0 s) (1 : ℝ))| ≤
          ∑ α : Fin 0 → Fin m, |M (fun s ↦ EuclideanSpace.single (α s) (1 : ℝ))| :=
        Finset.single_le_sum (f := fun α : Fin 0 → Fin m ↦
            |M (fun s ↦ EuclideanSpace.single (α s) (1 : ℝ))|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d0)
      simpa only [Real.norm_eq_abs, Fin.prod_univ_zero, mul_one, hv] using hle
  | j + 1, M => by
      refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        fun v ↦ ?_
      let L : EuclideanSpace ℝ (Fin m) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin m)) ℝ :=
        M.curryLeft
      have hv0 : v 0 = ∑ r : Fin m, (v 0 r) • EuclideanSpace.single r (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      have hM : M v = L (v 0) (Fin.tail v) := by
        change M v = M (Fin.cons (v 0) (Fin.tail v))
        congr 1; exact (Fin.cons_self_tail v).symm
      rw [hM, hv0, map_sum]
      simp only [sum_apply, map_smul, smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have htri : |∑ r : Fin m, v 0 r * L (EuclideanSpace.single r 1) (Fin.tail v)| ≤
          ∑ r : Fin m, |v 0 r| * |L (EuclideanSpace.single r 1) (Fin.tail v)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun r _ ↦ abs_mul _ _
      refine htri.trans ?_
      have hterm (r : Fin m) :
          |v 0 r| * |L (EuclideanSpace.single r 1) (Fin.tail v)| ≤
            ((∑ β : Fin j → Fin m,
              |M (Fin.cons (EuclideanSpace.single r 1)
                (fun s ↦ EuclideanSpace.single (β s) 1))|) *
              (‖v 0‖ * ∏ s : Fin j, ‖Fin.tail v s‖)) := by
        have hvr : |v 0 r| ≤ ‖v 0‖ := PiLp.norm_apply_le (v 0) r
        have htail : |L (EuclideanSpace.single r 1) (Fin.tail v)| ≤
            ‖L (EuclideanSpace.single r 1)‖ * ∏ s : Fin j, ‖Fin.tail v s‖ :=
          (L (EuclideanSpace.single r 1)).le_opNorm (Fin.tail v)
        have hrec := norm_multilinear_le_sum_basis j (L (EuclideanSpace.single r 1))
        have hprod_nn : 0 ≤ ∏ s : Fin j, ‖Fin.tail v s‖ :=
          Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        calc |v 0 r| * |L (EuclideanSpace.single r 1) (Fin.tail v)|
            ≤ ‖v 0‖ * (‖L (EuclideanSpace.single r 1)‖ * ∏ s : Fin j, ‖Fin.tail v s‖) :=
              mul_le_mul hvr htail (abs_nonneg _) (norm_nonneg _)
          _ ≤ ‖v 0‖ * ((∑ β : Fin j → Fin m,
                |L (EuclideanSpace.single r 1) (fun s ↦ EuclideanSpace.single (β s) 1)|) *
                ∏ s : Fin j, ‖Fin.tail v s‖) := by gcongr
          _ = _ := by
              simp only [L, ContinuousMultilinearMap.curryLeft_apply]; ring
      have hsum_le :
          ∑ r : Fin m, |v 0 r| * |L (EuclideanSpace.single r 1) (Fin.tail v)| ≤
            (∑ r : Fin m, ∑ β : Fin j → Fin m,
              |M (Fin.cons (EuclideanSpace.single r 1)
                (fun s ↦ EuclideanSpace.single (β s) 1))|) *
              ∏ s : Fin (j + 1), ‖v s‖ := by
        have hprod : ∏ s : Fin (j + 1), ‖v s‖ = ‖v 0‖ * ∏ s : Fin j, ‖Fin.tail v s‖ :=
          Fin.prod_univ_succ fun s ↦ ‖v s‖
        calc ∑ r : Fin m, |v 0 r| * |L (EuclideanSpace.single r 1) (Fin.tail v)|
            ≤ ∑ r : Fin m, ((∑ β : Fin j → Fin m,
                |M (Fin.cons (EuclideanSpace.single r 1)
                  (fun s ↦ EuclideanSpace.single (β s) 1))|) *
                (‖v 0‖ * ∏ s : Fin j, ‖Fin.tail v s‖)) :=
              Finset.sum_le_sum fun r _ ↦ hterm r
          _ = (∑ r : Fin m, ∑ β : Fin j → Fin m,
                |M (Fin.cons (EuclideanSpace.single r 1)
                  (fun s ↦ EuclideanSpace.single (β s) 1))|) *
                (‖v 0‖ * ∏ s : Fin j, ‖Fin.tail v s‖) := (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [hprod]
      let eCons : (Fin m × (Fin j → Fin m)) ≃ (Fin (j + 1) → Fin m) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun α ↦ (α 0, Fin.tail α)
          left_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl)
          right_inv := fun α ↦ Fin.cons_self_tail α }
      have hequiv :
          (∑ r : Fin m, ∑ β : Fin j → Fin m,
            |M (Fin.cons (EuclideanSpace.single r 1) (fun s ↦ EuclideanSpace.single (β s) 1))|) =
            ∑ α : Fin (j + 1) → Fin m, |M (fun s ↦ EuclideanSpace.single (α s) 1)| := by
        have hsp :
            (∑ p : Fin m × (Fin j → Fin m),
              |M (Fin.cons (EuclideanSpace.single p.1 1)
                (fun s ↦ EuclideanSpace.single (p.2 s) 1))|) =
              ∑ r : Fin m, ∑ β : Fin j → Fin m,
                |M (Fin.cons (EuclideanSpace.single r 1)
                  (fun s ↦ EuclideanSpace.single (β s) 1))| :=
          Fintype.sum_prod_type _
        rw [← hsp]
        refine Fintype.sum_equiv eCons _ _ fun p ↦ ?_
        congr 1
        refine congrArg M (funext fun s ↦ ?_)
        refine Fin.cases rfl (fun t ↦ rfl) s
      rwa [hequiv] at hsum_le

/-- Norm bound for a test function `TauCeti.Wkp.ofTestFunctionₗ k φ` in terms of its coordinate
partial derivatives `wkpPartialAtL`. -/
theorem norm_ofTestFunctionₗ_le_sum_wkpPartialAtL {m : ℕ} (k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    ‖TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k φ‖ ≤
      ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
        ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α (TauCeti.Wkp.ofTestFunctionₗ k φ)‖ := by
  let u := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k φ
  have hval : (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[volume.restrict ⊤]
      (φ : _ → ℝ) := by
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ
  have hcl := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k u
    ((φ.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)).contDiffOn hval
  refine hcl.trans ?_
  rw [Opens.coe_top, Measure.restrict_univ, Finset.sum_range]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hjle : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
  have hφj : ContDiff ℝ j.1 (φ : EuclideanSpace ℝ (Fin m) → ℝ) :=
    φ.contDiff.of_le (by simp)
  have hnorm_le (x : EuclideanSpace ℝ (Fin m)) :
      ‖iteratedFDeriv ℝ j.1 (φ : _ → ℝ) x‖ ≤
        ∑ α : Fin j.1 → Fin m, |iteratedCoordPartial j.1 α (φ : _ → ℝ) x| := by
    have h := norm_multilinear_le_sum_basis j.1 (iteratedFDeriv ℝ j.1 (φ : _ → ℝ) x)
    refine h.trans_eq (Finset.sum_congr rfl fun α _ ↦ ?_)
    rw [iteratedFDeriv_coord_eq_iteratedCoordPartial j.1 α hφj]
  have hmem (α : Fin j.1 → Fin m) :
      MemLp (iteratedCoordPartial j.1 α (φ : _ → ℝ)) 2 volume :=
    (Lp.memLp (wkpPartialAtL k j.1 hjle α u)).ae_eq
      (wkpPartialAtL_ofTestFunctionₗ_ae k j.1 hjle α φ)
  have heLp_mono :
      eLpNorm (iteratedFDeriv ℝ j.1 (φ : _ → ℝ)) 2 volume ≤
        eLpNorm (fun x ↦ ∑ α : Fin j.1 → Fin m, |iteratedCoordPartial j.1 α (φ : _ → ℝ) x|)
          2 volume := by
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ j.1 (φ : _ → ℝ)) volume :=
      (hφj.continuous_iteratedFDeriv (m := j.1) (by exact_mod_cast le_rfl)).aestronglyMeasurable
    refine eLpNorm_mono_ae_real hmeas (Eventually.of_forall hnorm_le)
  have heLp_sum :
      eLpNorm (fun x ↦ ∑ α : Fin j.1 → Fin m, |iteratedCoordPartial j.1 α (φ : _ → ℝ) x|)
          2 volume ≤
        ∑ α : Fin j.1 → Fin m, eLpNorm (iteratedCoordPartial j.1 α (φ : _ → ℝ)) 2 volume := by
    have h1 := eLpNorm_sum_le (p := 2) (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))
      (s := Finset.univ)
      (f := fun α x ↦ |iteratedCoordPartial j.1 α (φ : _ → ℝ) x|) (by norm_num)
    have hfun : (∑ α : Fin j.1 → Fin m, fun x ↦ |iteratedCoordPartial j.1 α (φ : _ → ℝ) x|) =
        fun x ↦ ∑ α : Fin j.1 → Fin m, |iteratedCoordPartial j.1 α (φ : _ → ℝ) x| := by
      ext x; simp
    rw [hfun] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun α _ ↦ ?_)
    exact eLpNorm_congr_norm_ae ((hmem α).aestronglyMeasurable.norm)
      (hmem α).aestronglyMeasurable (Eventually.of_forall fun x ↦ by simp)
  have hlp : lpNorm (iteratedFDeriv ℝ j.1 (φ : _ → ℝ)) 2 volume ≤
      ∑ α : Fin j.1 → Fin m, lpNorm (iteratedCoordPartial j.1 α (φ : _ → ℝ)) 2 volume := by
    have hle := heLp_mono.trans heLp_sum
    have hfin : ∑ α : Fin j.1 → Fin m,
        eLpNorm (iteratedCoordPartial j.1 α (φ : _ → ℝ)) 2 volume < ⊤ :=
      ENNReal.sum_lt_top.mpr fun α _ ↦ (hmem α).eLpNorm_lt_top
    simpa only [lpNorm, ENNReal.toReal_sum (fun α _ ↦ (hmem α).eLpNorm_lt_top.ne)] using
      ENNReal.toReal_mono hfin.ne hle
  refine hlp.trans_eq (Finset.sum_congr rfl fun α _ ↦ ?_)
  rw [Lp.norm_def, lpNorm]
  congr 1
  exact eLpNorm_congr_ae (wkpPartialAtL_ofTestFunctionₗ_ae k j.1 hjle α φ).symm

end WkpPartials

/-! ### Section 3: Intrinsic Spaces $H^{k + 1/2}(\mathbb{R}^m; \mathbb{C})$ and Norm Axioms -/

section HalfSpaceSobolev

/-- Real fractional Sobolev space membership `f ∈ H^{k + 1/2}(ℝ^m; ℝ)` for `f ∈ L²(ℝ^m)`. -/
def MemRealSobolevHalf (m k : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : Prop :=
  ∃ u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k,
    lpTopToUniv (TauCeti.Wkp.value k u) = f ∧
      ∀ α : Fin k → Fin m,
        gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
          (wkpPartialAtL k k le_rfl α u) < ⊤

/-- Characterization of `MemRealSobolevHalf m k f` in terms of a `W^{k,2}(ℝ^m)` lift. -/
theorem memRealSobolevHalf_iff {m k : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))} :
    MemRealSobolevHalf m k f ↔
      ∃ u : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
          (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k,
        lpTopToUniv (TauCeti.Wkp.value k u) = f ∧
          ∀ α : Fin k → Fin m,
            gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
              (wkpPartialAtL k k le_rfl α u) < ⊤ := by rfl

/-- Complex fractional Sobolev space membership `g ∈ H^{k + 1/2}(ℝ^m; ℂ)` for `g ∈ L²(ℝ^m; ℂ)`. -/
def MemSobolevHalf (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : Prop :=
  MemRealSobolevHalf m k (lpComplexReL volume g) ∧ MemRealSobolevHalf m k (lpComplexImL volume g)

theorem memSobolevHalf_def (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    MemSobolevHalf m k g = (MemRealSobolevHalf m k (lpComplexReL volume g) ∧
      MemRealSobolevHalf m k (lpComplexImL volume g)) := by rfl

private theorem wkp_top_unique_of_lpTopToUniv {m k : ℕ}
    {u₁ u₂ : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (h₁ : lpTopToUniv (TauCeti.Wkp.value k u₁) = f)
    (h₂ : lpTopToUniv (TauCeti.Wkp.value k u₂) = f) : u₁ = u₂ :=
  TauCeti.Wkp.ext k (lpTopToUniv.injective (h₁.trans h₂.symm))

/-- Squared intrinsic complex Hilbert norm on `H^{k + 1/2}(ℝ^m; ℂ)`. Returns `0` outside
`MemSobolevHalf m k`. -/
def sobolevHalfNormSq (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : ℝ :=
  @dite ℝ (MemSobolevHalf m k g) (Classical.propDecidable _)
    (fun h ↦
      let uRe := h.1.choose
      let uIm := h.2.choose
      (∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
          (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe‖ ^ 2 +
            ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm‖ ^ 2)) +
        ∑ α : Fin k → Fin m,
          ((gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
              (wkpPartialAtL k k le_rfl α uRe)).toReal ^ 2 +
            (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
              (wkpPartialAtL k k le_rfl α uIm)).toReal ^ 2))
    (fun _ ↦ 0)

/-- Intrinsic complex Hilbert norm `‖g‖_{H^{k + 1/2}(ℝ^m; ℂ)}` for `g ∈ L²(ℝ^m; ℂ)`. -/
def sobolevHalfNorm (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : ℝ :=
  Real.sqrt (sobolevHalfNormSq m k g)

/-- Definition of `sobolevHalfNorm` as the square root of `sobolevHalfNormSq`. -/
theorem sobolevHalfNorm_def (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    sobolevHalfNorm m k g = Real.sqrt (sobolevHalfNormSq m k g) := by rfl

theorem sobolevHalfNormSq_nonneg (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    0 ≤ sobolevHalfNormSq m k g := by
  rw [sobolevHalfNormSq]
  split_ifs
  · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

/-- Squaring `sobolevHalfNorm m k g` recovers `sobolevHalfNormSq m k g`. -/
theorem sobolevHalfNorm_sq (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    sobolevHalfNorm m k g ^ 2 = sobolevHalfNormSq m k g := by
  rw [sobolevHalfNorm_def, Real.sq_sqrt (sobolevHalfNormSq_nonneg m k g)]

theorem sobolevHalfNorm_nonneg (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    0 ≤ sobolevHalfNorm m k g := Real.sqrt_nonneg _

theorem sobolevHalfNormSq_of_notMem {m k : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))} (hg : ¬ MemSobolevHalf m k g) :
    sobolevHalfNormSq m k g = 0 := by
  rw [sobolevHalfNormSq]
  split_ifs
  rfl

theorem sobolevHalfNorm_of_notMem {m k : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))} (hg : ¬ MemSobolevHalf m k g) :
    sobolevHalfNorm m k g = 0 := by
  rw [sobolevHalfNorm, sobolevHalfNormSq_of_notMem hg, Real.sqrt_zero]

theorem sobolevHalfNormSq_eq_of_witness {m k : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    {uRe uIm : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k}
    (hRe : lpTopToUniv (TauCeti.Wkp.value k uRe) = lpComplexReL volume g)
    (hIm : lpTopToUniv (TauCeti.Wkp.value k uIm) = lpComplexImL volume g)
    (hgagRe : ∀ α : Fin k → Fin m,
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) (wkpPartialAtL k k le_rfl α uRe)
        < ⊤)
    (hgagIm : ∀ α : Fin k → Fin m,
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) (wkpPartialAtL k k le_rfl α uIm)
        < ⊤) :
    sobolevHalfNormSq m k g =
      (∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
        (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe‖ ^ 2 +
          ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm‖ ^ 2)) +
      ∑ α : Fin k → Fin m,
        ((gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
            (wkpPartialAtL k k le_rfl α uRe)).toReal ^ 2 +
          (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
            (wkpPartialAtL k k le_rfl α uIm)).toReal ^ 2) := by
  have hmem : MemSobolevHalf m k g := ⟨⟨uRe, hRe, hgagRe⟩, ⟨uIm, hIm, hgagIm⟩⟩
  rw [sobolevHalfNormSq]
  split_ifs
  have h1 : hmem.1.choose = uRe := wkp_top_unique_of_lpTopToUniv hmem.1.choose_spec.1 hRe
  have h2 : hmem.2.choose = uIm := wkp_top_unique_of_lpTopToUniv hmem.2.choose_spec.1 hIm
  rw [h1, h2]

private lemma gagliardoSeminorm_half_zero_eq (m : ℕ) :
    gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
      ((0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : _ → ℝ) = 0 := by
  have hz : ((0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : _ → ℝ)
      =ᵐ[volume.restrict univ] fun _ ↦ (0 : ℝ) := by
    rw [Measure.restrict_univ]; exact Lp.coeFn_zero ℝ 2 _
  rw [TauCeti.PDE.gagliardoSeminorm_congr_ae m (1 / 2) 2 univ _ hz,
    gagliardoSeminorm_const m (1 / 2) zero_lt_two]

private lemma wkp_value_zero (m k : ℕ) :
    TauCeti.Wkp.value k (0 : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k) = 0 := by
  rw [← TauCeti.Wkp.valueL_apply, map_zero]

theorem memSobolevHalf_zero (m k : ℕ) :
    MemSobolevHalf m k (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
  have h0 : ∀ α : Fin k → Fin m,
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (wkpPartialAtL k k le_rfl α (0 : TauCeti.Wkp _ _ _ _)) < ⊤ := fun α ↦ by
    rw [map_zero, gagliardoSeminorm_half_zero_eq]; exact ENNReal.zero_lt_top
  refine ⟨⟨0, by simp [wkp_value_zero], h0⟩, ⟨0, by simp [wkp_value_zero], h0⟩⟩

@[simp] theorem sobolevHalfNormSq_zero (m k : ℕ) :
    sobolevHalfNormSq m k (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) = 0 := by
  have h0 : ∀ α : Fin k → Fin m,
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
        (wkpPartialAtL k k le_rfl α (0 : TauCeti.Wkp _ _ _ _)) < ⊤ := fun α ↦ by
    rw [map_zero, gagliardoSeminorm_half_zero_eq]; exact ENNReal.zero_lt_top
  rw [sobolevHalfNormSq_eq_of_witness (uRe := 0) (uIm := 0)
    (by simp [wkp_value_zero]) (by simp [wkp_value_zero]) h0 h0]
  simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    gagliardoSeminorm_half_zero_eq, ENNReal.toReal_zero, add_zero, Finset.sum_const_zero]

@[simp] theorem sobolevHalfNorm_zero (m k : ℕ) :
    sobolevHalfNorm m k (0 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) = 0 := by
  simp [sobolevHalfNorm]

private lemma gagliardoSeminorm_half_neg {m : ℕ}
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((-f : Lp ℝ 2 _) : _ → ℝ) =
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m))) f := by
  have hae : ((-f : Lp ℝ 2 _) : _ → ℝ) =ᵐ[volume.restrict univ] -(f : _ → ℝ) := by
    rw [Measure.restrict_univ]; exact Lp.coeFn_neg f
  rw [TauCeti.PDE.gagliardoSeminorm_congr_ae m (1 / 2) 2 univ _ hae, gagliardoSeminorm_neg]

theorem memSobolevHalf_neg {m k : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : MemSobolevHalf m k g) : MemSobolevHalf m k (-g) := by
  obtain ⟨⟨uRe, hRe, hgagRe⟩, ⟨uIm, hIm, hgagIm⟩⟩ := hg
  refine ⟨⟨-uRe, ?_, fun α ↦ ?_⟩, ⟨-uIm, ?_, fun α ↦ ?_⟩⟩
  · rw [← TauCeti.Wkp.valueL_apply, map_neg, TauCeti.Wkp.valueL_apply, map_neg, map_neg, hRe]
  · rw [map_neg, gagliardoSeminorm_half_neg]; exact hgagRe α
  · rw [← TauCeti.Wkp.valueL_apply, map_neg, TauCeti.Wkp.valueL_apply, map_neg, map_neg, hIm]
  · rw [map_neg, gagliardoSeminorm_half_neg]; exact hgagIm α

theorem sobolevHalfNormSq_neg (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    sobolevHalfNormSq m k (-g) = sobolevHalfNormSq m k g := by
  by_cases hg : MemSobolevHalf m k g
  · obtain ⟨⟨uRe, hRe, hgagRe⟩, ⟨uIm, hIm, hgagIm⟩⟩ := hg
    have hre1 : lpTopToUniv (TauCeti.Wkp.value k (-uRe)) = lpComplexReL volume (-g) := by
      rw [← TauCeti.Wkp.valueL_apply, map_neg, TauCeti.Wkp.valueL_apply, map_neg, map_neg, hRe]
    have him1 : lpTopToUniv (TauCeti.Wkp.value k (-uIm)) = lpComplexImL volume (-g) := by
      rw [← TauCeti.Wkp.valueL_apply, map_neg, TauCeti.Wkp.valueL_apply, map_neg, map_neg, hIm]
    have hgag1 : ∀ α : Fin k → Fin m, gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        (wkpPartialAtL k k le_rfl α (-uRe)) < ⊤ := fun α ↦ by
      rw [map_neg, gagliardoSeminorm_half_neg]; exact hgagRe α
    have hgag2 : ∀ α : Fin k → Fin m, gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        (wkpPartialAtL k k le_rfl α (-uIm)) < ⊤ := fun α ↦ by
      rw [map_neg, gagliardoSeminorm_half_neg]; exact hgagIm α
    rw [sobolevHalfNormSq_eq_of_witness hRe hIm hgagRe hgagIm,
      sobolevHalfNormSq_eq_of_witness hre1 him1 hgag1 hgag2]
    simp only [map_neg, norm_neg, gagliardoSeminorm_half_neg]
  · have hneg : ¬ MemSobolevHalf m k (-g) := fun h ↦ hg (by simpa using memSobolevHalf_neg h)
    rw [sobolevHalfNormSq_of_notMem hg, sobolevHalfNormSq_of_notMem hneg]

@[simp] theorem sobolevHalfNorm_neg (m k : ℕ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    sobolevHalfNorm m k (-g) = sobolevHalfNorm m k g := by
  rw [sobolevHalfNorm, sobolevHalfNorm, sobolevHalfNormSq_neg]

private lemma gagliardoSeminorm_complex_smul_sq {m : ℕ} {c : ℂ}
    {f₁ f₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))} :
    gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        ((c.re • f₁ - c.im • f₂ : Lp ℝ 2 _) : _ → ℝ) ^ (2 : ℝ) +
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        ((c.im • f₁ + c.re • f₂ : Lp ℝ 2 _) : _ → ℝ) ^ (2 : ℝ) =
      ENNReal.ofReal (‖c‖ ^ 2) *
        (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) f₁ ^ (2 : ℝ) +
          gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) f₂ ^ (2 : ℝ)) := by
  rw [TauCeti.PDE.gagliardoSeminorm_half_sq_eq, TauCeti.PDE.gagliardoSeminorm_half_sq_eq,
    TauCeti.PDE.gagliardoSeminorm_half_sq_eq, TauCeti.PDE.gagliardoSeminorm_half_sq_eq]
  let ν : Measure (EuclideanSpace ℝ (Fin m)) := volume
  have h1 : ((c.re • f₁ - c.im • f₂ : Lp ℝ 2 ν) : _ → ℝ) =ᵐ[ν]
      fun x ↦ c.re * f₁ x - c.im * f₂ x := by
    filter_upwards [Lp.coeFn_sub (c.re • f₁) (c.im • f₂), Lp.coeFn_smul c.re f₁,
      Lp.coeFn_smul c.im f₂] with x hs hr hi
    rw [hs, Pi.sub_apply, hr, hi, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h2 : ((c.im • f₁ + c.re • f₂ : Lp ℝ 2 ν) : _ → ℝ) =ᵐ[ν]
      fun x ↦ c.im * f₁ x + c.re * f₂ x := by
    filter_upwards [Lp.coeFn_add (c.im • f₁) (c.re • f₂), Lp.coeFn_smul c.im f₁,
      Lp.coeFn_smul c.re f₂] with x ha hi hr
    rw [ha, Pi.add_apply, hi, hr, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have haeL : ∀ᵐ z ∂(ν.prod ν),
      ENNReal.ofReal (((c.re • f₁ - c.im • f₂ : Lp ℝ 2 ν) z.1 -
          (c.re • f₁ - c.im • f₂ : Lp ℝ 2 ν) z.2) ^ 2 / ‖z.1 - z.2‖ ^ (m + 1)) +
        ENNReal.ofReal (((c.im • f₁ + c.re • f₂ : Lp ℝ 2 ν) z.1 -
          (c.im • f₁ + c.re • f₂ : Lp ℝ 2 ν) z.2) ^ 2 / ‖z.1 - z.2‖ ^ (m + 1)) =
      ENNReal.ofReal (‖c‖ ^ 2) *
        (ENNReal.ofReal ((f₁ z.1 - f₁ z.2) ^ 2 / ‖z.1 - z.2‖ ^ (m + 1)) +
          ENNReal.ofReal ((f₂ z.1 - f₂ z.2) ^ 2 / ‖z.1 - z.2‖ ^ (m + 1))) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae h1,
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae h1,
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).ae h2,
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).ae h2] with z h11 h12 h21 h22
    rw [h11, h12, h21, h22, ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (by positivity))
      (div_nonneg (sq_nonneg _) (by positivity)),
      ← ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (by positivity))
        (div_nonneg (sq_nonneg _) (by positivity)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    ring
  have hm_fun (u : Lp ℝ 2 ν) :
      AEMeasurable (fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        ENNReal.ofReal ((u z.1 - u z.2) ^ 2 / ‖z.1 - z.2‖ ^ (m + 1))) (ν.prod ν) := by
    have ha := (Lp.aestronglyMeasurable u).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))
    have hb := (Lp.aestronglyMeasurable u).aemeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))
    have hd : Measurable (fun z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
        ‖z.1 - z.2‖ ^ (m + 1)) := (((continuous_fst.sub continuous_snd).norm).pow _).measurable
    exact (((ha.sub hb).pow_const 2).div hd.aemeasurable).ennreal_ofReal
  rw [← lintegral_add_left' (hm_fun _), ← lintegral_add_left' (hm_fun f₁),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae haeL

private lemma norm_sq_lp_complex_smul {α : Type*} [MeasurableSpace α] (ν : Measure α) (c : ℂ)
    (f₁ f₂ : Lp ℝ 2 ν) :
    ‖c.re • f₁ - c.im • f₂‖ ^ 2 + ‖c.im • f₁ + c.re • f₂‖ ^ 2 =
      ‖c‖ ^ 2 * (‖f₁‖ ^ 2 + ‖f₂‖ ^ 2) := by
  let g : Lp ℂ 2 ν :=
    Complex.ofRealCLM.compLpL 2 ν f₁ + Complex.I • Complex.ofRealCLM.compLpL 2 ν f₂
  have hre_g : lpComplexReL ν g = f₁ := by
    apply Lp.ext
    filter_upwards [lpComplexReL_ae ν g, Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 ν f₁)
        (Complex.I • Complex.ofRealCLM.compLpL 2 ν f₂),
      Complex.ofRealCLM.coeFn_compLpL f₁,
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 ν f₂),
      Complex.ofRealCLM.coeFn_compLpL f₂] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_eq_mul, h5]; simp
  have him_g : lpComplexImL ν g = f₂ := by
    apply Lp.ext
    filter_upwards [lpComplexImL_ae ν g, Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 ν f₁)
        (Complex.I • Complex.ofRealCLM.compLpL 2 ν f₂),
      Complex.ofRealCLM.coeFn_compLpL f₁,
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLpL 2 ν f₂),
      Complex.ofRealCLM.coeFn_compLpL f₂] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, smul_eq_mul, h5]; simp
  have h1 := norm_sq_lpComplex_eq ν (c • g)
  have h2 := norm_sq_lpComplex_eq ν g
  rw [lpComplexReL_smul, lpComplexImL_smul, hre_g, him_g] at h1
  rw [hre_g, him_g] at h2
  rw [← h1, ← h2, norm_smul, mul_pow]

private lemma lt_top_of_rpow_two_lt_top {x : ℝ≥0∞} (hx : x ^ (2 : ℝ) < ⊤) : x < ⊤ := by
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h, ENNReal.top_rpow_of_pos two_pos] at hx
  exact lt_irrefl ⊤ hx

private lemma ofReal_toReal_sq_add_sq {a b : ℝ≥0∞} (ha : a < ⊤) (hb : b < ⊤) :
    a ^ (2 : ℝ) + b ^ (2 : ℝ) = ENNReal.ofReal (a.toReal ^ 2 + b.toReal ^ 2) := by
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha.ne,
    ENNReal.ofReal_toReal hb.ne, ENNReal.rpow_two, ENNReal.rpow_two]

theorem memSobolevHalf_smul {m k : ℕ} (c : ℂ)
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : MemSobolevHalf m k g) : MemSobolevHalf m k (c • g) := by
  obtain ⟨⟨uRe, hRe, hgagRe⟩, ⟨uIm, hIm, hgagIm⟩⟩ := hg
  let wRe := c.re • uRe - c.im • uIm
  let wIm := c.im • uRe + c.re • uIm
  have hgag : ∀ α : Fin k → Fin m,
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
          (wkpPartialAtL k k le_rfl α wRe) < ⊤ ∧
        gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
          (wkpPartialAtL k k le_rfl α wIm) < ⊤ := by
    intro α
    have hsum : gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
          (wkpPartialAtL k k le_rfl α wRe) ^ (2 : ℝ) +
        gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
          (wkpPartialAtL k k le_rfl α wIm) ^ (2 : ℝ) < ⊤ := by
      have hre : wkpPartialAtL k k le_rfl α wRe =
          c.re • wkpPartialAtL k k le_rfl α uRe - c.im • wkpPartialAtL k k le_rfl α uIm := by
        simp [wRe]
      have him : wkpPartialAtL k k le_rfl α wIm =
          c.im • wkpPartialAtL k k le_rfl α uRe + c.re • wkpPartialAtL k k le_rfl α uIm := by
        simp [wIm]
      rw [hre, him, gagliardoSeminorm_complex_smul_sq]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hgagRe α).ne,
          ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hgagIm α).ne⟩)
    exact ⟨lt_top_of_rpow_two_lt_top (lt_of_le_of_lt le_self_add hsum),
      lt_top_of_rpow_two_lt_top (lt_of_le_of_lt le_add_self hsum)⟩
  refine ⟨⟨wRe, ?_, fun α ↦ (hgag α).1⟩, ⟨wIm, ?_, fun α ↦ (hgag α).2⟩⟩
  · rw [← TauCeti.Wkp.valueL_apply, map_sub, map_smul, map_smul, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.valueL_apply, map_sub, map_smul, map_smul, hRe, hIm, lpComplexReL_smul]
  · rw [← TauCeti.Wkp.valueL_apply, map_add, map_smul, map_smul, TauCeti.Wkp.valueL_apply,
      TauCeti.Wkp.valueL_apply, map_add, map_smul, map_smul, hRe, hIm, lpComplexImL_smul]

theorem sobolevHalfNormSq_smul (m k : ℕ) (c : ℂ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    sobolevHalfNormSq m k (c • g) = ‖c‖ ^ 2 * sobolevHalfNormSq m k g := by
  by_cases hc : c = 0
  · subst hc; simp
  by_cases hg : MemSobolevHalf m k g
  · obtain ⟨⟨uRe, hRe, hgagRe⟩, ⟨uIm, hIm, hgagIm⟩⟩ := hg
    let wRe := c.re • uRe - c.im • uIm
    let wIm := c.im • uRe + c.re • uIm
    have hwRe : lpTopToUniv (TauCeti.Wkp.value k wRe) = lpComplexReL volume (c • g) := by
      rw [← TauCeti.Wkp.valueL_apply, map_sub, map_smul, map_smul, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply, map_sub, map_smul, map_smul, hRe, hIm, lpComplexReL_smul]
    have hwIm : lpTopToUniv (TauCeti.Wkp.value k wIm) = lpComplexImL volume (c • g) := by
      rw [← TauCeti.Wkp.valueL_apply, map_add, map_smul, map_smul, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply, map_add, map_smul, map_smul, hRe, hIm, lpComplexImL_smul]
    have hsm := memSobolevHalf_smul c ⟨⟨uRe, hRe, hgagRe⟩, ⟨uIm, hIm, hgagIm⟩⟩
    have hgag1 : ∀ α : Fin k → Fin m, gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        (wkpPartialAtL k k le_rfl α wRe) < ⊤ := fun α ↦ by
      have hu := wkp_top_unique_of_lpTopToUniv hwRe hsm.1.choose_spec.1
      rw [hu]; exact hsm.1.choose_spec.2 α
    have hgag2 : ∀ α : Fin k → Fin m, gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        (wkpPartialAtL k k le_rfl α wIm) < ⊤ := fun α ↦ by
      have hu := wkp_top_unique_of_lpTopToUniv hwIm hsm.2.choose_spec.1
      rw [hu]; exact hsm.2.choose_spec.2 α
    rw [sobolevHalfNormSq_eq_of_witness hRe hIm hgagRe hgagIm,
      sobolevHalfNormSq_eq_of_witness hwRe hwIm hgag1 hgag2, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hre : wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α wRe =
          c.re • wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe -
            c.im • wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm := by simp [wRe]
      have him : wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α wIm =
          c.im • wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe +
            c.re • wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm := by simp [wIm]
      rw [hre, him, norm_sq_lp_complex_smul]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hre : wkpPartialAtL k k le_rfl α wRe =
          c.re • wkpPartialAtL k k le_rfl α uRe - c.im • wkpPartialAtL k k le_rfl α uIm := by
        simp [wRe]
      have him : wkpPartialAtL k k le_rfl α wIm =
          c.im • wkpPartialAtL k k le_rfl α uRe + c.re • wkpPartialAtL k k le_rfl α uIm := by
        simp [wIm]
      have heq := gagliardoSeminorm_complex_smul_sq (m := m) (c := c)
        (f₁ := wkpPartialAtL k k le_rfl α uRe) (f₂ := wkpPartialAtL k k le_rfl α uIm)
      rw [← hre, ← him, ofReal_toReal_sq_add_sq (hgag1 α) (hgag2 α),
        ofReal_toReal_sq_add_sq (hgagRe α) (hgagIm α), ← ENNReal.ofReal_mul (sq_nonneg _)] at heq
      exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))).mp heq
  · have hcg : ¬ MemSobolevHalf m k (c • g) := fun h ↦
      hg (by simpa [hc] using memSobolevHalf_smul c⁻¹ h)
    rw [sobolevHalfNormSq_of_notMem hg, sobolevHalfNormSq_of_notMem hcg, mul_zero]

theorem sobolevHalfNorm_smul (m k : ℕ) (c : ℂ)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    sobolevHalfNorm m k (c • g) = ‖c‖ * sobolevHalfNorm m k g := by
  rw [sobolevHalfNorm, sobolevHalfNorm, sobolevHalfNormSq_smul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

private lemma gagliardoSeminorm_half_add_le {m : ℕ}
    (f₁ f₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
        ((f₁ + f₂ : Lp ℝ 2 _) : _ → ℝ) ≤
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m))) f₁ +
        gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m))) f₂ := by
  have hae : ((f₁ + f₂ : Lp ℝ 2 _) : _ → ℝ) =ᵐ[volume.restrict univ] (f₁ : _ → ℝ) + f₂ := by
    rw [Measure.restrict_univ]; exact Lp.coeFn_add f₁ f₂
  rw [TauCeti.PDE.gagliardoSeminorm_congr_ae m (1 / 2) 2 univ _ hae]
  exact gagliardoSeminorm_two_add_le m (1 / 2) univ volume
    (by rw [Measure.restrict_univ]; exact (Lp.aestronglyMeasurable f₁).aemeasurable)
    (by rw [Measure.restrict_univ]; exact (Lp.aestronglyMeasurable f₂).aemeasurable)

theorem memSobolevHalf_add {m k : ℕ}
    {g₁ g₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg₁ : MemSobolevHalf m k g₁) (hg₂ : MemSobolevHalf m k g₂) :
    MemSobolevHalf m k (g₁ + g₂) := by
  obtain ⟨⟨uRe₁, hRe₁, hgagRe₁⟩, ⟨uIm₁, hIm₁, hgagIm₁⟩⟩ := hg₁
  obtain ⟨⟨uRe₂, hRe₂, hgagRe₂⟩, ⟨uIm₂, hIm₂, hgagIm₂⟩⟩ := hg₂
  have hadd_re : lpTopToUniv (TauCeti.Wkp.value k (uRe₁ + uRe₂)) =
      lpComplexReL volume (g₁ + g₂) := by
    rw [TauCeti.Wkp.value_add, map_add, map_add, hRe₁, hRe₂]
  have hadd_im : lpTopToUniv (TauCeti.Wkp.value k (uIm₁ + uIm₂)) =
      lpComplexImL volume (g₁ + g₂) := by
    rw [TauCeti.Wkp.value_add, map_add, map_add, hIm₁, hIm₂]
  refine ⟨⟨uRe₁ + uRe₂, hadd_re, fun α ↦ ?_⟩, ⟨uIm₁ + uIm₂, hadd_im, fun α ↦ ?_⟩⟩
  · rw [map_add]
    exact lt_of_le_of_lt (gagliardoSeminorm_half_add_le _ _)
      (ENNReal.add_lt_top.mpr ⟨hgagRe₁ α, hgagRe₂ α⟩)
  · rw [map_add]
    exact lt_of_le_of_lt (gagliardoSeminorm_half_add_le _ _)
      (ENNReal.add_lt_top.mpr ⟨hgagIm₁ α, hgagIm₂ α⟩)

private lemma sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] {a b c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hca : ∀ i, c i ≤ a i + b i)
    (_ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i) :
    Real.sqrt (∑ i, c i ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  have h1 : Real.sqrt (∑ i, c i ^ 2) ≤ Real.sqrt (∑ i, (a i + b i) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hc i) (hca i) 2)
  have hcs : ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
    have hpow : (∑ i, a i * b i) ^ 2 ≤
        (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hsq
    exact le_of_sq_le_sq hpow (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp : ∑ i, (a i + b i) ^ 2 ≤ (Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2 := by
    calc ∑ i, (a i + b i) ^ 2
        = ∑ i, (a i ^ 2 + 2 * (a i * b i) + b i ^ 2) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, a i ^ 2) + 2 * (∑ i, a i * b i) + ∑ i, b i ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ i, a i ^ 2) + 2 * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) +
          ∑ i, b i ^ 2 := by linarith
      _ = (Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
  exact h1.trans ((Real.sqrt_le_sqrt hexp).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

private lemma gagliardo_toReal_add_le {m : ℕ}
    {f₁ f₂ : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hf₁ : gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) f₁ < ⊤)
    (hf₂ : gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) f₂ < ⊤) :
    (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        ((f₁ + f₂ : Lp ℝ 2 _) : _ → ℝ)).toReal ≤
      (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) f₁).toReal +
        (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _) f₂).toReal := by
  rw [← ENNReal.toReal_add hf₁.ne hf₂.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁.ne, hf₂.ne⟩)
    (gagliardoSeminorm_half_add_le f₁ f₂)

theorem sobolevHalfNorm_add_le {m k : ℕ}
    {g₁ g₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg₁ : MemSobolevHalf m k g₁) (hg₂ : MemSobolevHalf m k g₂) :
    sobolevHalfNorm m k (g₁ + g₂) ≤ sobolevHalfNorm m k g₁ + sobolevHalfNorm m k g₂ := by
  have hg := memSobolevHalf_add hg₁ hg₂
  let ι₁ := Σ j : Fin (k + 1), Fin j.1 → Fin m
  let ι₂ := Fin k → Fin m
  let ι := (ι₁ ⊕ ι₁) ⊕ (ι₂ ⊕ ι₂)
  let uRe₁ := hg₁.1.choose
  let uIm₁ := hg₁.2.choose
  let uRe₂ := hg₂.1.choose
  let uIm₂ := hg₂.2.choose
  have hRe_eq : hg.1.choose = uRe₁ + uRe₂ := wkp_top_unique_of_lpTopToUniv hg.1.choose_spec.1
    (by rw [TauCeti.Wkp.value_add, map_add, map_add, hg₁.1.choose_spec.1, hg₂.1.choose_spec.1])
  have hIm_eq : hg.2.choose = uIm₁ + uIm₂ := wkp_top_unique_of_lpTopToUniv hg.2.choose_spec.1
    (by rw [TauCeti.Wkp.value_add, map_add, map_add, hg₁.2.choose_spec.1, hg₂.2.choose_spec.1])
  let coords (uRe uIm : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin m))) 2 k) : ι → ℝ := fun
    | .inl (.inl ⟨j, α⟩) => ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe‖
    | .inl (.inr ⟨j, α⟩) => ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm‖
    | .inr (.inl α) => (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        (wkpPartialAtL k k le_rfl α uRe)).toReal
    | .inr (.inr α) => (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
        (wkpPartialAtL k k le_rfl α uIm)).toReal
  have hsq_eq (w : Lp ℂ 2 _) (hw : MemSobolevHalf m k w) :
      sobolevHalfNormSq m k w = ∑ x : ι, coords hw.1.choose hw.2.choose x ^ 2 := by
    rw [sobolevHalfNormSq_eq_of_witness hw.1.choose_spec.1 hw.2.choose_spec.1
      hw.1.choose_spec.2 hw.2.choose_spec.2]
    have hrhs : ∑ x : ι, coords hw.1.choose hw.2.choose x ^ 2 =
        ((∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
            ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α hw.1.choose‖ ^ 2) +
          (∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
            ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α hw.2.choose‖ ^ 2)) +
        ((∑ α : Fin k → Fin m, (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
            (wkpPartialAtL k k le_rfl α hw.1.choose)).toReal ^ 2) +
          (∑ α : Fin k → Fin m, (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
            (wkpPartialAtL k k le_rfl α hw.2.choose)).toReal ^ 2)) := by
      simp only [ι, ι₁, ι₂, Fintype.sum_sum_type, Fintype.sum_sigma, coords]
    rw [hrhs]
    have hA : (∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
          ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α hw.1.choose‖ ^ 2) +
        (∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
          ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α hw.2.choose‖ ^ 2) =
        ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
          (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α hw.1.choose‖ ^ 2 +
            ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α hw.2.choose‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib).symm
    have hB : (∑ α : Fin k → Fin m, (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
            (wkpPartialAtL k k le_rfl α hw.1.choose)).toReal ^ 2) +
        (∑ α : Fin k → Fin m, (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
            (wkpPartialAtL k k le_rfl α hw.2.choose)).toReal ^ 2) =
        ∑ α : Fin k → Fin m,
          ((gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
              (wkpPartialAtL k k le_rfl α hw.1.choose)).toReal ^ 2 +
            (gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure _)
              (wkpPartialAtL k k le_rfl α hw.2.choose)).toReal ^ 2) :=
      (Finset.sum_add_distrib).symm
    rw [hA, hB]
  rw [sobolevHalfNorm, sobolevHalfNorm, sobolevHalfNorm, hsq_eq _ hg, hsq_eq _ hg₁, hsq_eq _ hg₂,
    hRe_eq, hIm_eq]
  refine sqrt_sum_sq_add_le ?_ ?_ ?_ ?_
  · rintro ((⟨j, α⟩ | ⟨j, α⟩) | (α | α)) <;>
      first | exact norm_nonneg _ | exact ENNReal.toReal_nonneg
  · rintro ((⟨j, α⟩ | ⟨j, α⟩) | (α | α))
    · simp only [coords, map_add]; exact norm_add_le _ _
    · simp only [coords, map_add]; exact norm_add_le _ _
    · simp only [coords, map_add]
      exact gagliardo_toReal_add_le (hg₁.1.choose_spec.2 α) (hg₂.1.choose_spec.2 α)
    · simp only [coords, map_add]
      exact gagliardo_toReal_add_le (hg₁.2.choose_spec.2 α) (hg₂.2.choose_spec.2 α)
  · rintro ((⟨j, α⟩ | ⟨j, α⟩) | (α | α)) <;>
      first | exact norm_nonneg _ | exact ENNReal.toReal_nonneg
  · rintro ((⟨j, α⟩ | ⟨j, α⟩) | (α | α)) <;>
      first | exact norm_nonneg _ | exact ENNReal.toReal_nonneg

theorem norm_le_sobolevHalfNorm {m k : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : MemSobolevHalf m k g) :
    ‖g‖ ≤ sobolevHalfNorm m k g := by
  let uRe := hg.1.choose
  let uIm := hg.2.choose
  have hsq : ‖g‖ ^ 2 ≤ sobolevHalfNormSq m k g := by
    rw [sobolevHalfNormSq_eq_of_witness hg.1.choose_spec.1 hg.2.choose_spec.1
      hg.1.choose_spec.2 hg.2.choose_spec.2]
    have hre0 : wkpPartialAtL k 0 (Nat.zero_le k) Fin.elim0 uRe = lpComplexReL volume g :=
      (wkpPartialAtL_zero_eq k Fin.elim0 uRe).trans hg.1.choose_spec.1
    have him0 : wkpPartialAtL k 0 (Nat.zero_le k) Fin.elim0 uIm = lpComplexImL volume g :=
      (wkpPartialAtL_zero_eq k Fin.elim0 uIm).trans hg.2.choose_spec.1
    have h0 : ‖lpComplexReL volume g‖ ^ 2 + ‖lpComplexImL volume g‖ ^ 2 ≤
        ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
          (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe‖ ^ 2 +
            ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm‖ ^ 2) := by
      let j0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
      have hterm0 :
          ‖wkpPartialAtL k 0 (Nat.zero_le k) Fin.elim0 uRe‖ ^ 2 +
            ‖wkpPartialAtL k 0 (Nat.zero_le k) Fin.elim0 uIm‖ ^ 2 ≤
          ∑ α : Fin j0.1 → Fin m,
            (‖wkpPartialAtL k j0.1 (Nat.lt_succ_iff.mp j0.2) α uRe‖ ^ 2 +
              ‖wkpPartialAtL k j0.1 (Nat.lt_succ_iff.mp j0.2) α uIm‖ ^ 2) :=
        Finset.single_le_sum (f := fun α : Fin j0.1 → Fin m ↦
            ‖wkpPartialAtL k j0.1 (Nat.lt_succ_iff.mp j0.2) α uRe‖ ^ 2 +
              ‖wkpPartialAtL k j0.1 (Nat.lt_succ_iff.mp j0.2) α uIm‖ ^ 2)
          (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ (Fin.elim0 : Fin j0.1 → Fin m))
      have houter :
          (∑ α : Fin j0.1 → Fin m,
            (‖wkpPartialAtL k j0.1 (Nat.lt_succ_iff.mp j0.2) α uRe‖ ^ 2 +
              ‖wkpPartialAtL k j0.1 (Nat.lt_succ_iff.mp j0.2) α uIm‖ ^ 2)) ≤
          ∑ j : Fin (k + 1), ∑ α : Fin j.1 → Fin m,
            (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe‖ ^ 2 +
              ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm‖ ^ 2) :=
        Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ ∑ α : Fin j.1 → Fin m,
            (‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uRe‖ ^ 2 +
              ‖wkpPartialAtL k j.1 (Nat.lt_succ_iff.mp j.2) α uIm‖ ^ 2))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_univ j0)
      rw [← hre0, ← him0]
      exact hterm0.trans houter
    rw [norm_sq_lpComplex_eq]
    exact le_add_of_le_of_nonneg h0
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (sobolevHalfNormSq_nonneg m k g)).symm)
    (sobolevHalfNorm_nonneg m k g)

theorem sobolevHalfNorm_eq_zero_iff {m k : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : MemSobolevHalf m k g) :
    sobolevHalfNorm m k g = 0 ↔ g = 0 :=
  ⟨fun h0 ↦ norm_eq_zero.mp (le_antisymm ((norm_le_sobolevHalfNorm hg).trans_eq h0)
    (norm_nonneg g)), fun h0 ↦ by rw [h0, sobolevHalfNorm_zero]⟩

end HalfSpaceSobolev

/-! ### Section 4: Non-Vacuity Witness on `ℝ^m` -/

section HalfSpaceWitness

private lemma gagliardoSeminorm_half_lt_top_of_testFunction {m : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin m))), ℝ)) :
    gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure (EuclideanSpace ℝ (Fin m)))
      (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 φ) < ⊤ := by
  let E := EuclideanSpace ℝ (Fin m)
  let ψ₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  let Ψ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ ψ₀ (WithLp.ofLp z).1 * φ (WithLp.ofLp z).2
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    (ψ₀.contDiff.comp (WithLp.fstL 2 ℝ ℝ E).contDiff).mul
      ((φ.contDiff (n := (⊤ : ℕ∞))).comp (WithLp.sndL 2 ℝ ℝ E).contDiff)
  have hΨ_cs : HasCompactSupport Ψ := by
    let e : ℝ × E ≃ₜ WithLp 2 (ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toHomeomorph
    have hcomp : IsCompact (e '' (tsupport (ψ₀ : ℝ → ℝ) ×ˢ tsupport (φ : E → ℝ))) :=
      (ψ₀.hasCompactSupport.prod φ.hasCompactSupport).image e.continuous
    refine HasCompactSupport.of_support_subset_isCompact hcomp fun z hz ↦ ?_
    change ψ₀ (WithLp.ofLp z).1 * φ (WithLp.ofLp z).2 ≠ 0 at hz
    refine ⟨((WithLp.ofLp z).1, (WithLp.ofLp z).2), ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩,
      rfl⟩
    · intro h0; apply hz; rw [h0, zero_mul]
    · intro h0; apply hz; rw [h0, mul_zero]
  let Ψ_test : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
    ⟨Ψ, hΨ_cd, hΨ_cs, Set.subset_univ _⟩
  let u_top := TauCeti.W1p.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) Ψ_test
  let u_hs := TauCeti.W1p.restrictL (le_top : TauCeti.normalHalfSpace (E := E) 0 ≤ ⊤) u_top
  have hφ_ae : (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 φ : E → ℝ)
      =ᵐ[volume] (φ : E → ℝ) :=
    ae_of_ae_restrict_top (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ)
  have htr : (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u_hs : E → ℝ) =ᵐ[volume]
      (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 φ : E → ℝ) := by
    rw [TauCeti.W1p.halfSpaceTrace_restrictL]
    filter_upwards [TauCeti.W1p.hyperplaneTrace_ofTestFunction_apply_ae (E := E) (p := 2)
        ENNReal.ofNat_ne_top 0 Ψ_test, hφ_ae] with y h1 h2
    have hψ0 : ψ₀ 0 = 1 := ψ₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    rw [h1, h2]
    change ψ₀ 0 * φ y = φ y
    rw [hψ0, one_mul]
  obtain ⟨C, hC, hbound⟩ := TauCeti.PDE.gagliardoSeminorm_halfSpaceTrace_le (E := E)
  have hbound' : gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure E)
      (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u_hs) ≤ ENNReal.ofReal (C * ‖u_hs‖) := by
    have h := hbound u_hs
    rwa [finrank_euclideanSpace_fin] at h
  have htr' : (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 φ : E → ℝ)
      =ᵐ[volume.restrict univ]
        (TauCeti.W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u_hs : E → ℝ) := by
    rw [Measure.restrict_univ]; exact htr.symm
  rw [TauCeti.PDE.gagliardoSeminorm_congr_ae m (1 / 2) 2 univ _ htr']
  exact lt_of_le_of_lt hbound' ENNReal.ofReal_lt_top

/-- Iterated classical coordinate partial derivatives preserve compact support. -/
theorem iteratedCoordPartial_hasCompactSupport {m : ℕ} :
    ∀ (j : ℕ) (α : Fin j → Fin m) {f : EuclideanSpace ℝ (Fin m) → ℝ},
      HasCompactSupport f → HasCompactSupport (iteratedCoordPartial j α f)
  | 0, _, _, hf => hf
  | j + 1, α, f, hf => by
      rw [iteratedCoordPartial]
      refine iteratedCoordPartial_hasCompactSupport j (Fin.tail α) ?_
      change HasCompactSupport (fun x ↦ fderiv ℝ f x (EuclideanSpace.single (α 0) 1))
      exact (hf.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ ↦ L (EuclideanSpace.single (α 0) 1)) rfl

/-- Iterated classical coordinate partial derivatives preserve `C^∞` smoothness. -/
theorem iteratedCoordPartial_contDiff {m : ℕ} :
    ∀ (j : ℕ) (α : Fin j → Fin m) {f : EuclideanSpace ℝ (Fin m) → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ (iteratedCoordPartial j α f)
  | 0, _, _, hf => hf
  | j + 1, α, f, hf => by
      rw [iteratedCoordPartial]
      exact iteratedCoordPartial_contDiff j (Fin.tail α)
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hf (by simp) (α 0))

/-- Non-vacuity witness: for every `m, k : ℕ`, there exists a nonzero element in
`H^{k + 1/2}(ℝ^m; ℂ)` with strictly positive `sobolevHalfNorm`. -/
theorem exists_nonzero_memSobolevHalf (m k : ℕ) :
    ∃ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      MemSobolevHalf m k g ∧ 0 < sobolevHalfNorm m k g := by
  let E := EuclideanSpace ℝ (Fin m)
  let φ₀ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  let φ : 𝓓((⊤ : Opens E), ℝ) := ⟨φ₀, φ₀.contDiff, φ₀.hasCompactSupport, Set.subset_univ _⟩
  let fLp : Lp ℝ 2 (volume : Measure E) :=
    lpTopToUniv (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 φ)
  let g : Lp ℂ 2 (volume : Measure E) := Complex.ofRealCLM.compLpL 2 volume fLp
  have hre : lpComplexReL volume g = fLp := by
    apply Lp.ext
    filter_upwards [lpComplexReL_ae volume g, Complex.ofRealCLM.coeFn_compLpL fLp] with x h1 h2
    rw [h1, h2]; simp
  have him : lpComplexImL volume g = 0 := by
    apply Lp.ext
    filter_upwards [lpComplexImL_ae volume g, Complex.ofRealCLM.coeFn_compLpL fLp,
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x h1 h2 h3
    rw [h1, h2, h3]; simp
  let u := TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) k φ
  have hu : lpTopToUniv (TauCeti.Wkp.value k u) = lpComplexReL volume g := by
    rw [hre, TauCeti.Wkp.value_ofTestFunctionₗ]
  have hgagRe : ∀ α : Fin k → Fin m,
      gagliardoSeminorm m (1 / 2) 2 univ (volume : Measure E)
        (wkpPartialAtL k k le_rfl α u) < ⊤ := by
    intro α
    let ψ : 𝓓((⊤ : Opens E), ℝ) :=
      ⟨iteratedCoordPartial k α (φ : E → ℝ),
        iteratedCoordPartial_contDiff k α (φ.contDiff (n := (⊤ : ℕ∞))),
        iteratedCoordPartial_hasCompactSupport k α φ.hasCompactSupport, Set.subset_univ _⟩
    have hψ_ae : (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 ψ : E → ℝ)
        =ᵐ[volume] (ψ : E → ℝ) :=
      ae_of_ae_restrict_top (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 ψ)
    have hae : (wkpPartialAtL k k le_rfl α u : E → ℝ) =ᵐ[volume.restrict univ]
        (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 ψ : E → ℝ) := by
      rw [Measure.restrict_univ]
      exact (wkpPartialAtL_ofTestFunctionₗ_ae k k le_rfl α φ).trans hψ_ae.symm
    rw [TauCeti.PDE.gagliardoSeminorm_congr_ae m (1 / 2) 2 univ _ hae]
    exact gagliardoSeminorm_half_lt_top_of_testFunction ψ
  have hmem : MemSobolevHalf m k g := ⟨⟨u, hu, hgagRe⟩, ⟨0, by rw [wkp_value_zero, map_zero, him],
    fun α ↦ by rw [map_zero, gagliardoSeminorm_half_zero_eq]; exact ENNReal.zero_lt_top⟩⟩
  have hne : g ≠ 0 := by
    intro h0
    have hre0 : fLp = 0 := by rw [← hre, h0, map_zero]
    have hae0 : (φ : E → ℝ) =ᵐ[volume] 0 := by
      have hφ_ae : (TauCeti.testFunctionLp (mu := volume) (Omega := ⊤) 2 φ : E → ℝ)
          =ᵐ[volume] (φ : E → ℝ) :=
        ae_of_ae_restrict_top (TauCeti.testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ)
      have h1 : (fLp : E → ℝ) =ᵐ[volume] (φ : E → ℝ) := (lpTopToUniv_ae _).trans hφ_ae
      filter_upwards [h1, hre0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx1 hx2
      exact hx1.symm.trans hx2
    have hpos_ball : 0 < (volume : Measure E) (Metric.ball 0 (1 / 2)) :=
      Metric.measure_ball_pos volume 0 (by positivity)
    have hsub : (Metric.ball (0 : E) (1 / 2)) ⊆ {x | (φ : E → ℝ) x ≠ 0} := fun x hx ↦ by
      have hx1 : φ₀ x = 1 := φ₀.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      change φ₀ x ≠ 0
      rw [hx1]; exact one_ne_zero
    have hzero_ball : (volume : Measure E) (Metric.ball 0 (1 / 2)) = 0 :=
      measure_mono_null hsub (ae_iff.mp (hae0.mono fun x hx ↦ hx))
    exact hpos_ball.ne' hzero_ball
  refine ⟨g, hmem, lt_of_le_of_ne (sobolevHalfNorm_nonneg m k g) fun h0 ↦
    hne ((sobolevHalfNorm_eq_zero_iff hmem).mp h0.symm)⟩

end HalfSpaceWitness

end ComplexSobolev

end
