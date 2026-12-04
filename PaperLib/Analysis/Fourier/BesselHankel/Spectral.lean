/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.HeatKernel
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Resolution, Bessel Semigroup Kernel, and Multiplier Plancherel Identity

This file builds the canonical spectral resolution (`TauCeti.ProjValMeasure`) of the
multi-dimensional Bessel operator `B_α` on `L²((0, ∞)^N, dμ_α)` via unitary conjugation of the
radial multiplication PVM by the Hankel transform `besselHankelTransform α hα`, proves that
`besselHeatKernel α` is its semigroup kernel (`IsSemigroupKernel`), establishes the global
one-dimensional Hankel kernel decay bound, and derives the Plancherel identity for compactly
supported radial spectral multipliers.

## Main Definitions

* `mulProjValMeasure`: the multiplication PVM `B ↦ M_{1_B}` on `Lp ℂ 2 μ`.
* `conjProjValMeasure`: unitary conjugation `B ↦ U (P B) U⁻¹` of a PVM.
* `mulBorelLp`: bounded Borel multiplication operator `f ↦ m · f` on `Lp ℂ 2 μ`.
* `besselProjValMeasure`: the spectral resolution `E_{B_α}` of the Bessel operator on
  `Lp ℂ 2 (besselMeasure α)`.
* `mulRadialLp`: radial Fourier-side multiplication `f ↦ (ξ ↦ m(‖ξ‖²) f(ξ))`.
* `besselMultiplierKernel`: the integral kernel `K_m(x, y) = H_α(m(‖·‖²) φ_α(y, ·))(x)` of a
  radial spectral multiplier `m(B_α)`.

## Main Results

* `isNonnegProjValMeasure_besselProjValMeasure` and `besselProjValMeasure_singleton_zero`:
  `E_{B_α}` is supported on `[0, ∞)` and assigns zero projection to `{0}` for `0 < N`.
* `besselProjValMeasure_integral_eq`: functional calculus identity
  `m(B_α) f = H_α (m(‖·‖²) H_α f)`.
* `isSemigroupKernel_besselHeatKernel`: `IsSemigroupKernel (besselProjValMeasure α hα)
  (besselHeatKernel α)`.
* `exists_abs_hankelKernel1D_le_one_add_rpow`: global 1D Hankel kernel decay
  `|φ_α(z)| ≤ C (1 + z)^(-α / 2)` for `z ≥ 0` and `-1 < α`.
* `besselMultiplierKernel_plancherel` and `besselProjValMeasure_integral_eq_besselMultiplierKernel`:
  Plancherel `L²`-norm identity and integral kernel representation for compactly supported radial
  multipliers.
-/

public section

open MeasureTheory Filter Topology Real Set PaperLib.Spectral PaperLib.MeasureTheory
open scoped NNReal ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Multiplication PVM and Unitary Conjugation -/

section GeneralPVM

variable {X : Type*} [MeasurableSpace X]

/-- Helper: `eLpNorm` bound for pointwise multiplication by a bounded Borel function. -/
private lemma eLpNorm_mulBorel_le (μ : Measure X) (m : TauCeti.BoundedBorelFunction X)
    (f : Lp ℂ 2 μ) :
    eLpNorm (fun x ↦ m x * f x) 2 μ ≤ ENNReal.ofReal ‖m‖ * eLpNorm (f : X → ℂ) 2 μ := by
  calc eLpNorm (fun x ↦ m x * f x) 2 μ
      ≤ eLpNorm (fun x ↦ (‖m‖ : ℂ) * f x) 2 μ := by
        refine eLpNorm_mono_eNorm
          (m.measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) fun x ↦ ?_
        rw [eNorm_mul, eNorm_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg (norm_nonneg m)]
        exact ENNReal.coe_le_coe.mpr (TauCeti.BoundedBorelFunction.norm_coe_le_norm m x)
    _ = ENNReal.ofReal ‖m‖ * eLpNorm (f : X → ℂ) 2 μ := by
        have hsm : (fun x ↦ (‖m‖ : ℂ) * f x) = (‖m‖ : ℂ) • (f : X → ℂ) := rfl
        rw [hsm, eLpNorm_const_smul, eNorm_eq_nnNorm, Complex.nnNorm_real,
          Real.nnNorm_of_nonneg (norm_nonneg m), ENNReal.ofReal_eq_coe_nnreal (norm_nonneg m)]

/-- Helper: pointwise multiplication by a bounded Borel function preserves `MemLp 2`. -/
private lemma memLp_mulBorel (μ : Measure X) (m : TauCeti.BoundedBorelFunction X)
    (f : Lp ℂ 2 μ) : MemLp (fun x ↦ m x * f x) 2 μ :=
  (eLpNorm_mulBorel_le μ m f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_ne_top f).lt_top)

/-- Pointwise multiplication on `Lp ℂ 2 μ` by a bounded Borel function `m`. -/
noncomputable def mulBorelLp (μ : Measure X) (m : TauCeti.BoundedBorelFunction X) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mulBorel μ m f).toLp (fun x ↦ m x * f x)
      map_add' := fun f g ↦ by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_mulBorel μ m (f + g)).coeFn_toLp, Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_mulBorel μ m f).toLp _) ((memLp_mulBorel μ m g).toLp _),
          (memLp_mulBorel μ m f).coeFn_toLp,
          (memLp_mulBorel μ m g).coeFn_toLp] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, mul_add, h3, Pi.add_apply, h4, h5]
      map_smul' := fun c f ↦ by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_mulBorel μ m (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_mulBorel μ m f).toLp _),
          (memLp_mulBorel μ m f).coeFn_toLp] with x h1 h2 h3 h4
        simp only [RingHom.id_apply] at h3 ⊢
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4]
        ring } ‖m‖ fun f ↦ by
    change ‖(memLp_mulBorel μ m f).toLp (fun x ↦ m x * f x)‖ ≤ ‖m‖ * ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    have h1 : eLpNorm (⇑((memLp_mulBorel μ m f).toLp (fun x ↦ m x * f x))) 2 μ =
        eLpNorm (fun x ↦ m x * f x) 2 μ := eLpNorm_congr_ae (memLp_mulBorel μ m f).coeFn_toLp
    rw [h1, ← ENNReal.toReal_ofReal (norm_nonneg m), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
      (eLpNorm_mulBorel_le μ m f)

/-- Almost-everywhere evaluation of `mulBorelLp μ m f`. -/
theorem coeFn_mulBorelLp (μ : Measure X) (m : TauCeti.BoundedBorelFunction X) (f : Lp ℂ 2 μ) :
    ⇑(mulBorelLp μ m f) =ᵐ[μ] fun x ↦ m x * f x :=
  (memLp_mulBorel μ m f).coeFn_toLp

/-- Operator-norm bound `‖mulBorelLp μ m‖ ≤ ‖m‖`. -/
theorem norm_mulBorelLp_le (μ : Measure X) (m : TauCeti.BoundedBorelFunction X) :
    ‖mulBorelLp μ m‖ ≤ ‖m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg m) fun f ↦ ?_
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (coeFn_mulBorelLp μ m f),
    ← ENNReal.toReal_ofReal (norm_nonneg m), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (eLpNorm_mulBorel_le μ m f)

/-- `mulBorelLp μ` is additive in the bounded Borel symbol. -/
theorem mulBorelLp_add (μ : Measure X) (m₁ m₂ : TauCeti.BoundedBorelFunction X) :
    mulBorelLp μ (m₁ + m₂) = mulBorelLp μ m₁ + mulBorelLp μ m₂ := by
  ext1 f
  refine Lp.ext_iff.mpr ?_
  rw [add_apply]
  filter_upwards [coeFn_mulBorelLp μ (m₁ + m₂) f,
    Lp.coeFn_add (mulBorelLp μ m₁ f) (mulBorelLp μ m₂ f),
    coeFn_mulBorelLp μ m₁ f, coeFn_mulBorelLp μ m₂ f] with x h1 h2 h3 h4
  rw [h1, TauCeti.BoundedBorelFunction.add_apply, add_mul, h2, Pi.add_apply, h3, h4]

/-- `mulBorelLp μ` is homogeneous in the bounded Borel symbol. -/
theorem mulBorelLp_smul (μ : Measure X) (c : ℂ) (m : TauCeti.BoundedBorelFunction X) :
    mulBorelLp μ (c • m) = c • mulBorelLp μ m := by
  ext1 f
  refine Lp.ext_iff.mpr ?_
  rw [smul_apply]
  filter_upwards [coeFn_mulBorelLp μ (c • m) f, Lp.coeFn_smul c (mulBorelLp μ m f),
    coeFn_mulBorelLp μ m f] with x h1 h2 h3
  rw [h1, TauCeti.BoundedBorelFunction.smul_apply, h2, Pi.smul_apply, smul_eq_mul, h3, mul_assoc]

/-- `mulBorelLp μ` is multiplicative in the bounded Borel symbol. -/
theorem mulBorelLp_mul (μ : Measure X) (m₁ m₂ : TauCeti.BoundedBorelFunction X) :
    mulBorelLp μ (m₁ * m₂) = mulBorelLp μ m₁ * mulBorelLp μ m₂ := by
  ext1 f
  refine Lp.ext_iff.mpr ?_
  change ⇑(mulBorelLp μ (m₁ * m₂) f) =ᵐ[μ] ⇑(mulBorelLp μ m₁ (mulBorelLp μ m₂ f))
  filter_upwards [coeFn_mulBorelLp μ (m₁ * m₂) f, coeFn_mulBorelLp μ m₁ (mulBorelLp μ m₂ f),
    coeFn_mulBorelLp μ m₂ f] with x h1 h2 h3
  rw [h1, TauCeti.BoundedBorelFunction.mul_apply, mul_assoc, h2, h3]

/-- `mulBorelLp μ 1 = id`. -/
@[simp] theorem mulBorelLp_one (μ : Measure X) :
    mulBorelLp μ 1 = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  ext1 f
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_mulBorelLp μ 1 f] with x hx
  rw [hx, TauCeti.BoundedBorelFunction.one_apply, one_mul, ContinuousLinearMap.id_apply]

/-- `mulBorelLp μ 0 = 0`. -/
@[simp] theorem mulBorelLp_zero (μ : Measure X) :
    mulBorelLp μ 0 = 0 := by
  ext1 f
  refine Lp.ext_iff.mpr ?_
  filter_upwards [coeFn_mulBorelLp μ 0 f, Lp.coeFn_zero ℂ 2 μ] with x h1 h2
  rw [h1, TauCeti.BoundedBorelFunction.zero_apply, zero_mul, zero_apply, h2, Pi.zero_apply]

/-- `mulBorelLp μ` is Lipschitz (hence continuous) in the bounded Borel symbol. -/
theorem continuous_mulBorelLp (μ : Measure X) : Continuous (mulBorelLp μ) := by
  let L : TauCeti.BoundedBorelFunction X →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    LinearMap.mkContinuous
      { toFun := mulBorelLp μ
        map_add' := mulBorelLp_add μ
        map_smul' := mulBorelLp_smul μ } 1 fun m ↦ by
      rw [one_mul]; exact norm_mulBorelLp_le μ m
  exact L.continuous

/-- The canonical multiplication projection-valued measure `B ↦ M_{1_B}` on `Lp ℂ 2 μ`. -/
noncomputable def mulProjValMeasure (μ : Measure X) :
    TauCeti.ProjValMeasure X (Lp ℂ 2 μ) where
  proj B hB := mulBorelLp μ (TauCeti.BoundedBorelFunction.indicator B hB 1)
  diag f := μ.withDensity (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2))
  diag_finite f := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    have heq : (fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2)) = fun x ↦ ‖‖f x‖ ^ 2‖ₑ := by
      ext x; rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact hsq.2
  inner_proj B hB f := by
    classical
    rw [L2.inner_def, withDensity_apply _ hB]
    have hcongr : (fun x ↦ ⟪f x, (mulBorelLp μ
        (TauCeti.BoundedBorelFunction.indicator B hB 1) f) x⟫_ℂ) =ᵐ[μ]
        B.indicator (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
      filter_upwards [coeFn_mulBorelLp μ
        (TauCeti.BoundedBorelFunction.indicator B hB 1) f] with x hx
      rw [hx, TauCeti.BoundedBorelFunction.indicator_apply, Set.indicator_apply,
        Set.indicator_apply]
      split_ifs
      · rw [TauCeti.BoundedBorelFunction.one_apply, one_mul, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
      · rw [zero_mul, inner_zero_right]
    rw [integral_congr_ae hcongr, integral_indicator hB, integral_complex_ofReal]
    congr 1
    have hsq : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _)
      hsq.aestronglyMeasurable.restrict]
  proj_univ := by
    rw [TauCeti.BoundedBorelFunction.indicator_univ, mulBorelLp_one]
  proj_inter B₁ B₂ hB₁ hB₂ := by
    rw [← mulBorelLp_mul, TauCeti.BoundedBorelFunction.indicator_mul_indicator, one_mul]

/-- Evaluating `mulProjValMeasure μ` on a measurable set gives multiplication by its indicator. -/
@[simp] theorem mulProjValMeasure_proj (μ : Measure X) (B : Set X) (hB : MeasurableSet B) :
    (mulProjValMeasure μ).proj B hB =
      mulBorelLp μ (TauCeti.BoundedBorelFunction.indicator B hB 1) := by
  rfl

/-- Integrating a bounded Borel symbol `m` against `mulProjValMeasure μ` yields `mulBorelLp μ m`. -/
theorem mulProjValMeasure_integral_eq (μ : Measure X) (m : TauCeti.BoundedBorelFunction X) :
    (mulProjValMeasure μ).integral m = mulBorelLp μ m := by
  refine (congrFun ((mulProjValMeasure μ).eq_integral_of_continuous
    (continuous_mulBorelLp μ) fun s ↦ ?_) m).symm
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    have h0 : SimpleFunc.const X (0 : ℂ) = 0 := rfl
    rw [h0, TauCeti.BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      map_smul, TauCeti.ProjValMeasure.integral_indicator, mulProjValMeasure_proj, mulBorelLp_smul]
  | add _ hs₁ hs₂ =>
    rw [map_add, map_add, mulBorelLp_add, hs₁, hs₂]

/-- Unitary conjugation of a projection-valued measure `P` by a linear isometry equivalence `U`. -/
noncomputable def conjProjValMeasure {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (P : TauCeti.ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') :
    TauCeti.ProjValMeasure X H' where
  proj B hB :=
    U.toLinearIsometry.toContinuousLinearMap.comp
      ((P.proj B hB).comp U.symm.toLinearIsometry.toContinuousLinearMap)
  diag ξ := P.diag (U.symm ξ)
  diag_finite ξ := P.diag_finite (U.symm ξ)
  inner_proj B hB ξ := by
    change ⟪ξ, U (P.proj B hB (U.symm ξ))⟫_ℂ = (((P.diag (U.symm ξ)) B).toReal : ℂ)
    have h1 : ⟪U (U.symm ξ), U (P.proj B hB (U.symm ξ))⟫_ℂ =
        ⟪U.symm ξ, P.proj B hB (U.symm ξ)⟫_ℂ :=
      U.inner_map_map (U.symm ξ) (P.proj B hB (U.symm ξ))
    rw [U.apply_symm_apply] at h1
    rw [h1]
    exact P.inner_proj B hB (U.symm ξ)
  proj_univ := by
    ext1 ξ
    simp only [ContinuousLinearMap.comp_apply, P.proj_univ, ContinuousLinearMap.id_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply]
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext1 ξ
    change U (P.proj B₁ hB₁ (U.symm (U (P.proj B₂ hB₂ (U.symm ξ))))) =
      U (P.proj (B₁ ∩ B₂) (hB₁.inter hB₂) (U.symm ξ))
    rw [U.symm_apply_apply]
    have h := congrFun (congrArg DFunLike.coe (P.proj_inter B₁ B₂ hB₁ hB₂)) (U.symm ξ)
    exact congrArg U h

/-- Evaluating `conjProjValMeasure P U` on a measurable set. -/
@[simp] theorem conjProjValMeasure_proj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (P : TauCeti.ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') (B : Set X) (hB : MeasurableSet B) :
    (conjProjValMeasure P U).proj B hB =
      U.toLinearIsometry.toContinuousLinearMap.comp
        ((P.proj B hB).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
  rfl

/-- Integrating a bounded Borel symbol against `conjProjValMeasure P U` conjugates `P.integral`. -/
theorem integral_conjProjValMeasure {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (P : TauCeti.ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') (m : TauCeti.BoundedBorelFunction X) :
    (conjProjValMeasure P U).integral m =
      U.toLinearIsometry.toContinuousLinearMap.comp
        ((P.integral m).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
  let Uclm : H →L[ℂ] H' := U.toLinearIsometry.toContinuousLinearMap
  let Uinv : H' →L[ℂ] H := U.symm.toLinearIsometry.toContinuousLinearMap
  let Φ : TauCeti.BoundedBorelFunction X → (H' →L[ℂ] H') := fun g ↦
    Uclm.comp ((P.integral g).comp Uinv)
  have hΦ_cont : Continuous Φ := by
    have hcompR : Continuous fun T : H →L[ℂ] H ↦ T.comp Uinv :=
      ((ContinuousLinearMap.compL ℂ H' H H).flip Uinv).continuous
    have hcompL : Continuous fun T : H' →L[ℂ] H ↦ Uclm.comp T :=
      (ContinuousLinearMap.compL ℂ H' H H' Uclm).continuous
    exact hcompL.comp (hcompR.comp P.continuous_integral)
  refine (congrFun ((conjProjValMeasure P U).eq_integral_of_continuous hΦ_cont fun s ↦ ?_) m).symm
  induction s using SimpleFunc.induction with
  | @const c B hB =>
    have h0 : SimpleFunc.const X (0 : ℂ) = 0 := rfl
    rw [h0, TauCeti.BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
      map_smul, TauCeti.ProjValMeasure.integral_indicator, conjProjValMeasure_proj]
    ext1 ξ
    simp [Φ, Uclm, Uinv, TauCeti.ProjValMeasure.integral_indicator]
  | add _ hs₁ hs₂ =>
    rw [map_add, map_add, ← hs₁, ← hs₂]
    ext1 ξ
    simp [Φ]

end GeneralPVM

/-! ### 2. The Bessel Operator Spectral Resolution `besselProjValMeasure` -/

/-- The radial frequency map `ξ ↦ ‖ξ.val‖ ^ 2` on `PosOrthant N` is measurable. -/
private lemma measurable_norm_sq_posOrthant (N : ℕ) :
    Measurable (fun ξ : PosOrthant N ↦ ‖ξ.val‖ ^ 2) := by
  fun_prop

/-- Radial Fourier-side multiplication `f ↦ (ξ ↦ m(‖ξ‖²) f(ξ))` on `Lp ℂ 2 (besselMeasure α)`. -/
noncomputable def mulRadialLp {N : ℕ} (α : Fin N → ℝ) (m : TauCeti.BoundedBorelFunction ℝ) :
    Lp ℂ 2 (besselMeasure α) →L[ℂ] Lp ℂ 2 (besselMeasure α) :=
  mulBorelLp (besselMeasure α)
    (TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun ξ : PosOrthant N ↦ ‖ξ.val‖ ^ 2) (measurable_norm_sq_posOrthant N) m)

/-- Almost-everywhere evaluation of `mulRadialLp α m f`. -/
theorem coeFn_mulRadialLp {N : ℕ} (α : Fin N → ℝ) (m : TauCeti.BoundedBorelFunction ℝ)
    (f : Lp ℂ 2 (besselMeasure α)) :
    ⇑(mulRadialLp α m f) =ᵐ[besselMeasure α] fun ξ ↦ m (‖ξ.val‖ ^ 2) * f ξ := by
  have h := coeFn_mulBorelLp (besselMeasure α)
    (TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun ξ : PosOrthant N ↦ ‖ξ.val‖ ^ 2) (measurable_norm_sq_posOrthant N) m) f
  filter_upwards [h] with ξ hξ
  simpa only [mulRadialLp, TauCeti.BoundedBorelFunction.compStarAlgHom'_apply] using hξ

/-- The canonical projection-valued spectral measure of the `N`-dimensional Bessel operator `B_α`
on `L²((0, ∞)^N, dμ_α)`, obtained by conjugating the radial multiplication PVM of `ξ ↦ ‖ξ‖²`
by the Hankel transform `besselHankelTransform α hα`. -/
noncomputable def besselProjValMeasure {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, -1 < α j) :
    TauCeti.ProjValMeasure ℝ (Lp ℂ 2 (besselMeasure α)) :=
  conjProjValMeasure
    ((mulProjValMeasure (besselMeasure α)).map
      (fun ξ : PosOrthant N ↦ ‖ξ.val‖ ^ 2) (measurable_norm_sq_posOrthant N))
    (besselHankelTransform α hα)

/-- The Bessel operator `B_α` is nonnegative: `E_{B_α}((-∞, 0)) = 0`. -/
theorem isNonnegProjValMeasure_besselProjValMeasure {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) :
    IsNonnegProjValMeasure (besselProjValMeasure α hα) := by
  rw [isNonnegProjValMeasure_iff]
  ext1 f
  have hpre : (fun ξ : PosOrthant N ↦ ‖ξ.val‖ ^ 2) ⁻¹' Set.Iio (0 : ℝ) = ∅ := by
    ext ξ; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
    exact sq_nonneg _
  simp only [besselProjValMeasure, conjProjValMeasure_proj, TauCeti.ProjValMeasure.map_proj,
    mulProjValMeasure_proj, hpre, TauCeti.BoundedBorelFunction.indicator_empty, mulBorelLp_zero,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero]

/-- For `0 < N`, the Bessel spectral measure has no point mass at `0`: `E_{B_α}({0}) = 0`. -/
theorem besselProjValMeasure_singleton_zero {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) :
    (besselProjValMeasure α hα).proj {0} (measurableSet_singleton 0) = 0 := by
  ext1 f
  have hpre : (fun ξ : PosOrthant N ↦ ‖ξ.val‖ ^ 2) ⁻¹' ({0} : Set ℝ) = ∅ := by
    ext ξ
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    intro h0
    have hnorm : ‖ξ.val‖ = 0 := sq_eq_zero_iff.mp h0
    have hval : ξ.val = 0 := norm_eq_zero.mp hnorm
    have hpos : 0 < ξ.val ⟨0, hN⟩ := ξ.property ⟨0, hN⟩
    rw [hval] at hpos
    exact lt_irrefl 0 hpos
  simp only [besselProjValMeasure, conjProjValMeasure_proj, TauCeti.ProjValMeasure.map_proj,
    mulProjValMeasure_proj, hpre, TauCeti.BoundedBorelFunction.indicator_empty, mulBorelLp_zero,
    ContinuousLinearMap.comp_apply, zero_apply, map_zero]

/-- Spectral functional calculus of the Bessel operator: for every bounded Borel symbol `m`,
`m(B_α) f = H_α (m(‖·‖²) H_α f)`. -/
theorem besselProjValMeasure_integral_eq {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (m : TauCeti.BoundedBorelFunction ℝ) (f : Lp ℂ 2 (besselMeasure α)) :
    (besselProjValMeasure α hα).integral m f =
      besselHankelTransform α hα (mulRadialLp α m (besselHankelTransform α hα f)) := by
  rw [besselProjValMeasure, integral_conjProjValMeasure, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.coe_toLinearIsometry, besselHankelTransform_symm_eq,
    TauCeti.ProjValMeasure.integral_map, mulProjValMeasure_integral_eq]
  rfl

/-! ### 3. `IsSemigroupKernel` for the Multi-Dimensional Bessel Heat Kernel -/

/-- For `t > 0` and `x : PosOrthant N`, `ξ ↦ exp (-t * ‖ξ‖²) * hankelKernel α x ξ` belongs to
`L²(besselMeasure α)`. -/
theorem memLp_exp_neg_mul_norm_sq_mul_hankelKernel {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) {t : ℝ} (ht : 0 < t) (x : PosOrthant N) :
    MemLp (fun ξ : PosOrthant N ↦
        ((Real.exp (-t * ‖ξ.val‖ ^ 2) * hankelKernel α x ξ : ℝ) : ℂ)) 2 (besselMeasure α) := by
  have hm : Measurable (fun ξ : PosOrthant N ↦
      ((Real.exp (-t * ‖ξ.val‖ ^ 2) * hankelKernel α x ξ : ℝ) : ℂ)) := by
    have h1 : Measurable fun ξ : PosOrthant N ↦ Real.exp (-t * ‖ξ.val‖ ^ 2) := by fun_prop
    have h2 : Measurable fun ξ : PosOrthant N ↦ hankelKernel α x ξ :=
      (measurable_hankelKernel α).comp (measurable_const.prodMk measurable_id)
    exact Complex.continuous_ofReal.measurable.comp (h1.mul h2)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have hfactor : ∀ ξ : PosOrthant N,
      ‖((Real.exp (-t * ‖ξ.val‖ ^ 2) * hankelKernel α x ξ : ℝ) : ℂ)‖ ^ 2 =
        ∏ j : Fin N, ‖((Real.exp (-t * (ξ.val j) ^ 2) *
          hankelKernel1D (α j) (x.val j * ξ.val j) : ℝ) : ℂ)‖ ^ 2 := by
    intro ξ
    have hnorm_sq : ‖ξ.val‖ ^ 2 = ∑ j : Fin N, (ξ.val j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq, Finset.mul_sum, Real.exp_sum, hankelKernel_def, ← Finset.prod_mul_distrib,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hm_prod : Measurable (fun ξ : PosOrthant N ↦
      ∏ j : Fin N, ‖((Real.exp (-t * (ξ.val j) ^ 2) *
        hankelKernel1D (α j) (x.val j * ξ.val j) : ℝ) : ℂ)‖ ^ 2) := by
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    have hcoord : Measurable fun ξ : PosOrthant N ↦ ξ.val j :=
      (EuclideanSpace.proj j).continuous.measurable.comp continuous_subtype_val.measurable
    have h1 : Measurable fun ξ : PosOrthant N ↦ Real.exp (-t * (ξ.val j) ^ 2) :=
      (by fun_prop : Measurable fun r : ℝ ↦ Real.exp (-t * r ^ 2)).comp hcoord
    have h2 : Measurable fun ξ : PosOrthant N ↦ hankelKernel1D (α j) (x.val j * ξ.val j) :=
      (measurable_hankelKernel1D (α j)).comp (measurable_const.mul hcoord)
    exact (Complex.continuous_ofReal.measurable.comp (h1.mul h2)).norm.pow_const 2
  simp_rw [hfactor]
  have : ∀ j : Fin N, SigmaFinite (besselMeasure1DSub (α j)) :=
    fun j ↦ sigmaFinite_besselMeasure1DSub (hα j)
  rw [besselMeasure_def, integrable_map_measure hm_prod.aestronglyMeasurable
    (posOrthantMeasurableEquiv N).measurable.aemeasurable]
  have h1d : ∀ j : Fin N, Integrable (fun u : PosHalfLine ↦
      ‖((Real.exp (-t * u.val ^ 2) * hankelKernel1D (α j) (x.val j * u.val) : ℝ) : ℂ)‖ ^ 2)
      (besselMeasure1DSub (α j)) := fun j ↦ by
    have hmem := memLp_exp_neg_mul_sq_mul_hankelKernel1D (hα j) ht (x.property j).le
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact (Integrable.fintype_prod h1d).congr (ae_of_all _ fun u ↦ by
    simp only [Function.comp_apply, posOrthantMeasurableEquiv_apply_val])

/-- Helper: finite Bessel measure of a closed norm ball `{ξ | ‖ξ‖ ≤ R}` for any `R ≥ 0`. -/
private lemma besselMeasure_norm_le_lt_top {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {R : ℝ} (hR : 0 ≤ R) :
    besselMeasure α {ξ : PosOrthant N | ‖ξ.val‖ ≤ R} < ∞ := by
  by_cases hN : N = 0
  · subst hN
    let x₀ : PosOrthant 0 := ⟨0, fun j ↦ j.elim0⟩
    have hsub : {ξ : PosOrthant 0 | ‖ξ.val‖ ≤ R} ⊆ Metric.ball x₀ 1 := fun ξ _ ↦ by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm,
        show ξ.val - x₀.val = 0 from Subsingleton.elim _ _, norm_zero]
      exact zero_lt_one
    exact (measure_mono hsub).trans_lt (besselMeasure_ball_ne_top hα x₀ zero_lt_one).lt_top
  · let x₀ : PosOrthant N := ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_lt_one⟩
    have hsub : {ξ : PosOrthant N | ‖ξ.val‖ ≤ R} ⊆ Metric.ball x₀ (R + ‖x₀.val‖ + 1) := by
      intro ξ hξ
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hξ' : ‖ξ.val‖ ≤ R := hξ
      calc ‖ξ.val - x₀.val‖ ≤ ‖ξ.val‖ + ‖x₀.val‖ := norm_sub_le _ _
        _ ≤ R + ‖x₀.val‖ := by linarith
        _ < R + ‖x₀.val‖ + 1 := lt_add_one _
    exact (measure_mono hsub).trans_lt
      (besselMeasure_ball_ne_top hα x₀ (by positivity)).lt_top

/-- Helper: if `u ∈ L²(besselMeasure α)` has `ξ ↦ u ξ * hankelKernel α ξ y` integrable for every
`y`, then `(besselHankelTransform α hα u) y = ∫ ξ, u ξ * hankelKernel α ξ y ∂(besselMeasure α)`
a.e. -/
private lemma besselHankelTransform_eq_hankelIntegral_of_integrable_mul_kernel {N : ℕ}
    {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) (u : Lp ℂ 2 (besselMeasure α))
    (hint : ∀ y : PosOrthant N,
      Integrable (fun ξ : PosOrthant N ↦ u ξ * (hankelKernel α ξ y : ℂ)) (besselMeasure α)) :
    ⇑(besselHankelTransform α hα u) =ᵐ[besselMeasure α]
      fun y : PosOrthant N ↦ hankelIntegral α (u : PosOrthant N → ℂ) y := by
  let uₙ : ℕ → PosOrthant N → ℂ := fun n ξ ↦ if ‖ξ.val‖ ≤ (n : ℝ) then u ξ else 0
  have huₙ_asm : ∀ n, AEStronglyMeasurable (uₙ n) (besselMeasure α) := fun n ↦ by
    have heq : uₙ n =
        ({ξ : PosOrthant N | ‖ξ.val‖ ≤ (n : ℝ)}).indicator (u : PosOrthant N → ℂ) := by
      ext ξ; simp [uₙ, Set.indicator_apply]
    rw [heq]
    exact (Lp.aestronglyMeasurable u).indicator (measurableSet_le (by fun_prop) measurable_const)
  have huₙ_mem : ∀ n, MemLp (uₙ n) 2 (besselMeasure α) := fun n ↦
    (Lp.memLp u).norm.mono' (huₙ_asm n) (ae_of_all _ fun ξ ↦ by
      dsimp [uₙ]; split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)
  have huₙ_int (n : ℕ) : Integrable (uₙ n) (besselMeasure α) := by
    have h1 : MemLp (fun ξ : PosOrthant N ↦ if ‖ξ.val‖ ≤ (n : ℝ) then (1 : ℂ) else 0) 2
        (besselMeasure α) := by
      have hm : Measurable (fun ξ : PosOrthant N ↦ if ‖ξ.val‖ ≤ (n : ℝ) then (1 : ℂ) else 0) :=
        Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
          measurable_const measurable_const
      rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
      have heq : (fun ξ : PosOrthant N ↦
            ‖if ‖ξ.val‖ ≤ (n : ℝ) then (1 : ℂ) else 0‖ ^ 2) =
          ({ξ : PosOrthant N | ‖ξ.val‖ ≤ (n : ℝ)}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ξ; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
      rw [heq]
      exact (integrable_indicator_iff (measurableSet_le (by fun_prop) measurable_const)).mpr
        (integrableOn_const (hs := (besselMeasure_norm_le_lt_top hα (Nat.cast_nonneg n)).ne))
    refine ((Lp.memLp u).integrable_mul h1).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp [uₙ]; split_ifs <;> simp
  have hL2_tendsto : Tendsto (fun n : ℕ ↦ (huₙ_mem n).toLp (uₙ n)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq (n : ℕ) : ‖(huₙ_mem n).toLp (uₙ n) - u‖ ^ 2 =
        ∫ ξ : PosOrthant N, ‖uₙ n ξ - u ξ‖ ^ 2 ∂(besselMeasure α) := by
      have hsub : ⇑((huₙ_mem n).toLp (uₙ n) - u) =ᵐ[besselMeasure α] fun ξ ↦ uₙ n ξ - u ξ := by
        filter_upwards [Lp.coeFn_sub ((huₙ_mem n).toLp (uₙ n)) u,
          (huₙ_mem n).coeFn_toLp] with ξ h1 h2
        rw [h1, Pi.sub_apply, h2]
      have hre : ‖(huₙ_mem n).toLp (uₙ n) - u‖ ^ 2 =
          (⟪(huₙ_mem n).toLp (uₙ n) - u, (huₙ_mem n).toLp (uₙ n) - u⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
      rw [hre, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
      refine integral_congr_ae (hsub.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, inner_self_eq_norm_sq_to_K, RCLike.re_eq_complex_re]
      simp [sq, Complex.mul_re]
    have hsq_tendsto : Tendsto (fun n : ℕ ↦ ‖(huₙ_mem n).toLp (uₙ n) - u‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [hnorm_sq]
      have hdom := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
      have hlim : Tendsto (fun n : ℕ ↦ ∫ ξ : PosOrthant N, ‖uₙ n ξ - u ξ‖ ^ 2 ∂(besselMeasure α))
          atTop (𝓝 (∫ _ : PosOrthant N, (0 : ℝ) ∂(besselMeasure α))) := by
        refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖u ξ‖ ^ 2)
          (fun n ↦ ((huₙ_asm n).sub (Lp.aestronglyMeasurable u)).norm.pow 2)
          hdom (fun n ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
        · rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp [uₙ]; split_ifs <;> simp
        · refine tendsto_const_nhds.congr' ?_
          obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖ξ.val‖
          filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
          dsimp [uₙ]
          rw [ite_eq_left (hN₀.trans (Nat.cast_le.mpr hn)), sub_self, norm_zero,
            zero_pow two_ne_zero]
      simpa using hlim
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (‖(huₙ_mem n).toLp (uₙ n) - u‖ ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hH_tendsto : Tendsto (fun n : ℕ ↦ besselHankelTransform α hα ((huₙ_mem n).toLp (uₙ n)))
      atTop (𝓝 (besselHankelTransform α hα u)) :=
    (besselHankelTransform α hα).continuous.continuousAt.tendsto.comp hL2_tendsto
  have hH_eq : ∀ n, ⇑(besselHankelTransform α hα ((huₙ_mem n).toLp (uₙ n))) =ᵐ[besselMeasure α]
      fun y : PosOrthant N ↦ hankelIntegral α (uₙ n) y := fun n ↦ by
    have h1 := besselHankelTransform_eq_hankelIntegral_of_boundedNorm hα ((huₙ_mem n).toLp (uₙ n))
      ((huₙ_int n).congr (huₙ_mem n).coeFn_toLp.symm) (R := (n : ℝ)) (by
        filter_upwards [(huₙ_mem n).coeFn_toLp] with ξ hξ hgt
        rw [hξ]; dsimp [uₙ]; exact ite_eq_right (not_le.mpr hgt))
    filter_upwards [h1] with y hy
    rw [hy, hankelIntegral_def, hankelIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [(huₙ_mem n).coeFn_toLp] with ξ hξ
    rw [hξ]
  have hpt_tendsto : ∀ y : PosOrthant N,
      Tendsto (fun n ↦ hankelIntegral α (uₙ n) y) atTop
        (𝓝 (hankelIntegral α (u : PosOrthant N → ℂ) y)) := fun y ↦ by
    have hkm : AEStronglyMeasurable (fun ξ : PosOrthant N ↦ (hankelKernel α ξ y : ℂ))
        (besselMeasure α) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_hankelKernel α).comp (measurable_id.prodMk measurable_const)))
        |>.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖u ξ * (hankelKernel α ξ y : ℂ)‖)
      (fun n ↦ (huₙ_asm n).mul hkm)
      (hint y).norm (fun n ↦ ae_of_all _ fun ξ ↦ ?_) (ae_of_all _ fun ξ ↦ ?_)
    · dsimp [uₙ]; split_ifs
      · exact le_rfl
      · rw [zero_mul, norm_zero]; exact norm_nonneg _
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖ξ.val‖
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      dsimp [uₙ]
      rw [ite_eq_left (hN₀.trans (Nat.cast_le.mpr hn))]
  have hsub : TendstoInMeasure (besselMeasure α)
      (fun n : ℕ ↦ ⇑(besselHankelTransform α hα ((huₙ_mem n).toLp (uₙ n))))
      atTop ⇑(besselHankelTransform α hα u) :=
    tendstoInMeasure_of_tendsto_Lp hH_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ := hsub.exists_seq_tendsto_ae
  filter_upwards [hns_ae, ae_all_iff.mpr hH_eq] with y hy hall
  have hy' : Tendsto (fun k ↦ hankelIntegral α (uₙ (ns k)) y)
      atTop (𝓝 ((besselHankelTransform α hα u) y)) :=
    hy.congr fun k ↦ hall (ns k)
  exact tendsto_nhds_unique hy' ((hpt_tendsto y).comp hns_mono.tendsto_atTop)

/-- For `t > 0` and `x : PosOrthant N`, the `N`-dimensional Hankel transform of
`ξ ↦ exp (-t * ‖ξ‖²) * hankelKernel α x ξ` equals `y ↦ besselHeatKernel α t x y` almost
everywhere. -/
theorem besselHankelTransform_exp_mul_hankelKernel {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) {t : ℝ} (ht : 0 < t) (x : PosOrthant N) :
    ⇑(besselHankelTransform α hα
      ((memLp_exp_neg_mul_norm_sq_mul_hankelKernel hα ht x).toLp _)) =ᵐ[besselMeasure α]
      fun y : PosOrthant N ↦ (besselHeatKernel α t x y : ℂ) := by
  let f : PosOrthant N → ℂ :=
    fun ξ ↦ ((Real.exp (-t * ‖ξ.val‖ ^ 2) * hankelKernel α x ξ : ℝ) : ℂ)
  have hf_mem : MemLp f 2 (besselMeasure α) :=
    memLp_exp_neg_mul_norm_sq_mul_hankelKernel hα ht x
  have hfac (y : PosOrthant N) (ξ : PosOrthant N) : f ξ * (hankelKernel α ξ y : ℂ) =
      ∏ j : Fin N, ((Real.exp (-t * (ξ.val j) ^ 2) *
        hankelKernel1D (α j) (x.val j * ξ.val j) *
        hankelKernel1D (α j) (y.val j * ξ.val j) : ℝ) : ℂ) := by
    have hnorm_sq : ‖ξ.val‖ ^ 2 = ∑ j : Fin N, (ξ.val j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    dsimp [f]
    rw [hnorm_sq, Finset.mul_sum, Real.exp_sum, hankelKernel_def, hankelKernel_def,
      ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_comm (ξ.val j) (y.val j)]
  have hprod_int (y : PosOrthant N) :
      Integrable (fun ξ : PosOrthant N ↦ f ξ * (hankelKernel α ξ y : ℂ)) (besselMeasure α) := by
    have : ∀ j : Fin N, SigmaFinite (besselMeasure1DSub (α j)) :=
      fun j ↦ sigmaFinite_besselMeasure1DSub (hα j)
    have h1d (j : Fin N) : Integrable (fun u : PosHalfLine ↦
        ((Real.exp (-t * u.val ^ 2) * hankelKernel1D (α j) (x.val j * u.val) *
          hankelKernel1D (α j) (y.val j * u.val) : ℝ) : ℂ)) (besselMeasure1DSub (α j)) := by
      have hm1 := memLp_exp_neg_mul_sq_mul_hankelKernel1D (hα j) (half_pos ht) (x.property j).le
      have hm2 := memLp_exp_neg_mul_sq_mul_hankelKernel1D (hα j) (half_pos ht) (y.property j).le
      refine (hm1.integrable_mul hm2).congr (ae_of_all _ fun u ↦ ?_)
      rw [Pi.mul_apply, ← Complex.ofReal_mul]
      congr 1
      calc Real.exp (-(t / 2) * u.val ^ 2) * hankelKernel1D (α j) (x.val j * u.val) *
              (Real.exp (-(t / 2) * u.val ^ 2) * hankelKernel1D (α j) (y.val j * u.val))
          = (Real.exp (-(t / 2) * u.val ^ 2) * Real.exp (-(t / 2) * u.val ^ 2)) *
              hankelKernel1D (α j) (x.val j * u.val) *
              hankelKernel1D (α j) (y.val j * u.val) := by ring
        _ = Real.exp (-t * u.val ^ 2) * hankelKernel1D (α j) (x.val j * u.val) *
              hankelKernel1D (α j) (y.val j * u.val) := by
            rw [← Real.exp_add]; congr 3; ring
    simp_rw [hfac y]
    rw [besselMeasure_def, integrable_map_measure (by
      have hm_each : ∀ j : Fin N, Measurable fun ξ : PosOrthant N ↦
          ((Real.exp (-t * (ξ.val j) ^ 2) * hankelKernel1D (α j) (x.val j * ξ.val j) *
            hankelKernel1D (α j) (y.val j * ξ.val j) : ℝ) : ℂ) := fun j ↦ by
        have hcoord : Measurable fun ξ : PosOrthant N ↦ ξ.val j :=
          (EuclideanSpace.proj j).continuous.measurable.comp continuous_subtype_val.measurable
        exact Complex.continuous_ofReal.measurable.comp
          ((((by fun_prop : Measurable fun r : ℝ ↦ Real.exp (-t * r ^ 2)).comp hcoord).mul
            ((measurable_hankelKernel1D (α j)).comp (measurable_const.mul hcoord))).mul
            ((measurable_hankelKernel1D (α j)).comp (measurable_const.mul hcoord)))
      exact (Finset.measurable_prod _ fun j _ ↦ hm_each j).aestronglyMeasurable)
      (posOrthantMeasurableEquiv N).measurable.aemeasurable]
    exact (Integrable.fintype_prod h1d).congr
      (ae_of_all _ fun u ↦ by simp only [Function.comp_apply, posOrthantMeasurableEquiv_apply_val])
  have hH := besselHankelTransform_eq_hankelIntegral_of_integrable_mul_kernel hα (hf_mem.toLp f)
    (fun y ↦ (hprod_int y).congr (hf_mem.coeFn_toLp.symm.mono fun ξ hξ ↦ by simp [hξ]))
  filter_upwards [hH] with y hy
  rw [hy, hankelIntegral_def]
  have hcongr : ∫ ξ : PosOrthant N, (hf_mem.toLp f) ξ * (hankelKernel α ξ y : ℂ)
        ∂(besselMeasure α) =
      ∫ ξ : PosOrthant N, f ξ * (hankelKernel α ξ y : ℂ) ∂(besselMeasure α) :=
    integral_congr_ae (hf_mem.coeFn_toLp.mono fun ξ hξ ↦ by simp only [hξ])
  rw [hcongr]
  have : ∀ j : Fin N, SigmaFinite (besselMeasure1DSub (α j)) :=
    fun j ↦ sigmaFinite_besselMeasure1DSub (hα j)
  simp_rw [hfac y]
  rw [besselMeasure_def, integral_map_equiv (posOrthantMeasurableEquiv N)]
  have heq_fn : (fun u : Fin N → PosHalfLine ↦ ∏ j : Fin N,
        ((Real.exp (-t * ((posOrthantMeasurableEquiv N u).val j) ^ 2) *
          hankelKernel1D (α j) (x.val j * (posOrthantMeasurableEquiv N u).val j) *
          hankelKernel1D (α j) (y.val j * (posOrthantMeasurableEquiv N u).val j) : ℝ) : ℂ)) =
      fun u : Fin N → PosHalfLine ↦ ∏ j : Fin N,
        ((Real.exp (-t * (u j).val ^ 2) * hankelKernel1D (α j) (x.val j * (u j).val) *
          hankelKernel1D (α j) (y.val j * (u j).val) : ℝ) : ℂ) := by
    ext u; refine Finset.prod_congr rfl fun j _ ↦ by simp
  rw [heq_fn, integral_fintype_prod_eq_prod (f := fun j (u : PosHalfLine) ↦
    ((Real.exp (-t * u.val ^ 2) * hankelKernel1D (α j) (x.val j * u.val) *
      hankelKernel1D (α j) (y.val j * u.val) : ℝ) : ℂ)),
    besselHeatKernel_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [integral_complex_ofReal, integral_besselMeasure1DSub_eq_setIntegral (α j)
    (fun ξ ↦ Real.exp (-t * ξ ^ 2) * hankelKernel1D (α j) (x.val j * ξ) *
      hankelKernel1D (α j) (y.val j * ξ))]
  have hcomm : (fun ξ : ℝ ↦ (ξ ^ α j) • (Real.exp (-t * ξ ^ 2) *
        hankelKernel1D (α j) (x.val j * ξ) * hankelKernel1D (α j) (y.val j * ξ))) =
      fun ξ : ℝ ↦ Real.exp (-t * ξ ^ 2) * hankelKernel1D (α j) (x.val j * ξ) *
        hankelKernel1D (α j) (y.val j * ξ) * ξ ^ α j := by
    ext ξ; rw [smul_eq_mul]; ring
  rw [hcomm, integral_exp_neg_mul_sq_mul_hankelKernel1D_mul (hα j) ht
    (x.property j) (y.property j)]

/-- **Semigroup kernel theorem for the Bessel operator**: `besselHeatKernel α` is the integral
kernel of the heat semigroup `exp(-t B_α)` associated with `besselProjValMeasure α hα`. -/
theorem isSemigroupKernel_besselHeatKernel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j) :
    IsSemigroupKernel (besselProjValMeasure α hα) (besselHeatKernel α) := by
  rw [isSemigroupKernel_iff]
  refine ⟨fun t _ x y ↦ besselHeatKernel_comm α t x y,
    fun t _ ↦ measurable_besselHeatKernel α t, fun t ht f _ ↦ ⟨?_, ?_⟩⟩
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    let hx_mem := memLp_exp_neg_mul_norm_sq_mul_hankelKernel hα ht x
    let hx_Lp := hx_mem.toLp (fun ξ : PosOrthant N ↦
      ((Real.exp (-t * ‖ξ.val‖ ^ 2) * hankelKernel α x ξ : ℝ) : ℂ))
    refine ((Lp.memLp (besselHankelTransform α hα hx_Lp)).integrable_mul (Lp.memLp f)).congr ?_
    filter_upwards [besselHankelTransform_exp_mul_hankelKernel hα ht x] with y hy
    rw [Pi.mul_apply, hy]
  · rw [semigroupOp_def, besselProjValMeasure_integral_eq]
    let u : Lp ℂ 2 (besselMeasure α) :=
      mulRadialLp α (semigroupSymbol (t : ℂ)) (besselHankelTransform α hα f)
    have hu_ae : ⇑u =ᵐ[besselMeasure α] fun ξ : PosOrthant N ↦
        (Real.exp (-t * ‖ξ.val‖ ^ 2) : ℂ) * (besselHankelTransform α hα f) ξ := by
      filter_upwards [coeFn_mulRadialLp α (semigroupSymbol (t : ℂ))
        (besselHankelTransform α hα f)] with ξ hξ
      rw [hξ, semigroupSymbol_apply_of_re_nonneg (by simp [ht.le]),
        ite_eq_left (sq_nonneg _), Complex.ofReal_exp]
      congr 2; push_cast; ring
    have hint (x : PosOrthant N) :
        Integrable (fun ξ : PosOrthant N ↦ u ξ * (hankelKernel α ξ x : ℂ)) (besselMeasure α) := by
      have hx_mem := memLp_exp_neg_mul_norm_sq_mul_hankelKernel hα ht x
      refine (hx_mem.integrable_mul (Lp.memLp (besselHankelTransform α hα f))).congr ?_
      filter_upwards [hu_ae] with ξ hξ
      rw [Pi.mul_apply, hξ, hankelKernel_comm α ξ x, Complex.ofReal_mul]
      ring
    filter_upwards
      [besselHankelTransform_eq_hankelIntegral_of_integrable_mul_kernel hα u hint] with x hx
    rw [hx, hankelIntegral_def]
    let hx_mem := memLp_exp_neg_mul_norm_sq_mul_hankelKernel hα ht x
    let hx_Lp := hx_mem.toLp (fun ξ : PosOrthant N ↦
      ((Real.exp (-t * ‖ξ.val‖ ^ 2) * hankelKernel α x ξ : ℝ) : ℂ))
    have h1 : ∫ ξ : PosOrthant N, u ξ * (hankelKernel α ξ x : ℂ) ∂(besselMeasure α) =
        ⟪hx_Lp, besselHankelTransform α hα f⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae, hx_mem.coeFn_toLp] with ξ hξ h2
      rw [hξ, h2, hankelKernel_comm α ξ x, RCLike.inner_apply, Complex.conj_ofReal,
        Complex.ofReal_mul]
      ring
    have h2 : ⟪hx_Lp, besselHankelTransform α hα f⟫_ℂ = ⟪besselHankelTransform α hα hx_Lp, f⟫_ℂ :=
      (inner_besselHankelTransform hα hx_Lp f).symm
    have h3 : ⟪besselHankelTransform α hα hx_Lp, f⟫_ℂ =
        ∫ y : PosOrthant N, (besselHeatKernel α t x y : ℂ) * f y ∂(besselMeasure α) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [besselHankelTransform_exp_mul_hankelKernel hα ht x] with y hy
      rw [hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
    rw [h1, h2, h3]

/-! ### 4. Global 1D Hankel Kernel Decay Bound -/

/-- **Global decay bound for the 1D Hankel kernel**: for `-1 < α`, there exists `C > 0` such that
`|hankelKernel1D α z| ≤ C * (1 + z) ^ (-α / 2)` for all `z ≥ 0`. -/
theorem exists_abs_hankelKernel1D_le_one_add_rpow {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ z : ℝ, 0 ≤ z → |hankelKernel1D α z| ≤ C * (1 + z) ^ (-α / 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    PaperLib.Real.exists_abs_rpow_neg_mul_besselJ_le (ν := (α - 1) / 2) (by linarith)
  refine ⟨max C₀ |hankelKernel1D α 0|, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz with rfl | hzpos
  · rw [add_zero, Real.one_rpow, mul_one]
    exact le_max_right _ _
  · rw [hankelKernel1D_of_ne_zero α hzpos.ne']
    have hneg : -(α - 1) / 2 = -((α - 1) / 2) := by ring
    have hpow : -((α - 1) / 2) - 1 / 2 = -α / 2 := by ring
    rw [hneg]
    calc |z ^ (-((α - 1) / 2)) * Real.besselJ ((α - 1) / 2) z|
        ≤ C₀ * (1 + z) ^ (-((α - 1) / 2) - 1 / 2) := hC₀ z hzpos
      _ = C₀ * (1 + z) ^ (-α / 2) := by rw [hpow]
      _ ≤ max C₀ |hankelKernel1D α 0| * (1 + z) ^ (-α / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)

/-- Strict-positivity specialization of `exists_abs_hankelKernel1D_le_one_add_rpow`. -/
theorem exists_abs_hankelKernel1D_le_one_add_rpow_of_pos {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ z : ℝ, 0 < z → |hankelKernel1D α z| ≤ C * (1 + z) ^ (-α / 2) := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_hankelKernel1D_le_one_add_rpow hα
  exact ⟨C, hC, fun z hz ↦ hbound z hz.le⟩

/-! ### 5. Compactly Supported Radial Multipliers and Plancherel Identity -/

/-- The formal integral kernel `K_m(x, y) = H_α(ξ ↦ m(‖ξ‖²) φ_α(y, ξ))(x)` associated with a
bounded Borel radial multiplier `m : BoundedBorelFunction ℝ`. -/
noncomputable def besselMultiplierKernel {N : ℕ} (α : Fin N → ℝ)
    (m : TauCeti.BoundedBorelFunction ℝ) (x y : PosOrthant N) : ℂ :=
  hankelIntegral α (fun ξ ↦ m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ)) x

/-- Definitional unfolding of `besselMultiplierKernel`. -/
theorem besselMultiplierKernel_def {N : ℕ} (α : Fin N → ℝ)
    (m : TauCeti.BoundedBorelFunction ℝ) (x y : PosOrthant N) :
    besselMultiplierKernel α m x y =
      ∫ ξ : PosOrthant N,
        m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ) * (hankelKernel α ξ x : ℂ)
        ∂(besselMeasure α) := by
  rw [besselMultiplierKernel, hankelIntegral_def]

/-- `besselMultiplierKernel α m` is symmetric in `x` and `y`. -/
theorem besselMultiplierKernel_comm {N : ℕ} (α : Fin N → ℝ)
    (m : TauCeti.BoundedBorelFunction ℝ) (x y : PosOrthant N) :
    besselMultiplierKernel α m x y = besselMultiplierKernel α m y x := by
  simp only [besselMultiplierKernel_def]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [hankelKernel_comm α y ξ, hankelKernel_comm α ξ x, mul_assoc,
    mul_comm (hankelKernel α ξ y : ℂ), ← mul_assoc]

/-- Helper: uniform bound on `|hankelKernel α y ξ|` for `‖ξ.val‖ ≤ R`. -/
private lemma exists_abs_hankelKernel_le_of_norm_le {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) (y : PosOrthant N) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C > 0, ∀ ξ : PosOrthant N, ‖ξ.val‖ ≤ R → |hankelKernel α y ξ| ≤ C := by
  have h1d (j : Fin N) : ∃ C > 0, ∀ ξ : PosOrthant N, ‖ξ.val‖ ≤ R →
      |hankelKernel1D (α j) (y.val j * ξ.val j)| ≤ C := by
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_hankelKernel1D_le_one_add_rpow (hα j)
    refine ⟨C₀ * max 1 ((1 + y.val j * R) ^ (-α j / 2)),
      mul_pos hC₀_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun ξ hξ ↦ ?_⟩
    have hξj : ξ.val j ≤ R := by
      have hsq : (ξ.val j) ^ 2 ≤ ‖ξ.val‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hle := Finset.single_le_sum (f := fun i : Fin N ↦ ‖ξ.val i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
        simpa [Real.norm_eq_abs, sq_abs] using hle
      have hsq' : (ξ.val j) ^ 2 ≤ R ^ 2 := hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hξ 2)
      nlinarith [(ξ.property j).le, hR]
    have hprod_le : y.val j * ξ.val j ≤ y.val j * R :=
      mul_le_mul_of_nonneg_left hξj (y.property j).le
    have h1_le : 1 ≤ 1 + y.val j * ξ.val j := by
      have := mul_nonneg (y.property j).le (ξ.property j).le; linarith
    calc |hankelKernel1D (α j) (y.val j * ξ.val j)|
        ≤ C₀ * (1 + y.val j * ξ.val j) ^ (-α j / 2) :=
          hC₀ _ (mul_nonneg (y.property j).le (ξ.property j).le)
      _ ≤ C₀ * max 1 ((1 + y.val j * R) ^ (-α j / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀_pos.le
          by_cases hneg : -α j / 2 ≤ 0
          · exact (Real.rpow_le_one_of_one_le_of_nonpos h1_le hneg).trans (le_max_left _ _)
          · push Not at hneg
            exact (Real.rpow_le_rpow (by linarith) (by linarith) hneg.le).trans (le_max_right _ _)
  choose C hC_pos hC using h1d
  refine ⟨∏ j : Fin N, C j, Finset.prod_pos fun j _ ↦ hC_pos j, fun ξ hξ ↦ ?_⟩
  rw [hankelKernel_def, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ hC j ξ hξ

/-- If `m : BoundedBorelFunction ℝ` vanishes on `(M, ∞)` (`M > 0`), then
`ξ ↦ m(‖ξ‖²) * hankelKernel α y ξ` belongs to `L¹(besselMeasure α)` for every `y`. -/
theorem integrable_mulRadial_hankelKernel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {m : TauCeti.BoundedBorelFunction ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ s : ℝ, M < s → m s = 0) (y : PosOrthant N) :
    Integrable (fun ξ : PosOrthant N ↦ m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ))
      (besselMeasure α) := by
  obtain ⟨Ck, _, hCk⟩ := exists_abs_hankelKernel_le_of_norm_le hα y (Real.sqrt_nonneg M)
  let S : Set (PosOrthant N) := {ξ | ‖ξ.val‖ ≤ Real.sqrt M}
  have hS_meas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hm_meas : Measurable (fun ξ : PosOrthant N ↦ m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ)) :=
    (m.measurable.comp (measurable_norm_sq_posOrthant N)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_hankelKernel α).comp (measurable_const.prodMk measurable_id)))
  have hdom : Integrable (S.indicator fun _ : PosOrthant N ↦ ‖m‖ * Ck) (besselMeasure α) :=
    (integrable_indicator_iff hS_meas).mpr
      (integrableOn_const (hs := (besselMeasure_norm_le_lt_top hα (Real.sqrt_nonneg M)).ne))
  refine hdom.mono' hm_meas.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Set.indicator_apply]
  by_cases hξ : ξ ∈ S
  · rw [ite_eq_left hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (TauCeti.BoundedBorelFunction.norm_coe_le_norm m _) (hCk ξ hξ)
      (abs_nonneg _) (norm_nonneg m)
  · rw [ite_eq_right hξ]
    have hgt : M < ‖ξ.val‖ ^ 2 := by
      have h1 : Real.sqrt M < ‖ξ.val‖ := not_le.mp hξ
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg M) h1
      rwa [Real.mul_self_sqrt hM.le, ← sq] at h2
    rw [hsupp _ hgt, zero_mul, norm_zero]

/-- If `m : BoundedBorelFunction ℝ` vanishes on `(M, ∞)` (`M > 0`), then
`ξ ↦ m(‖ξ‖²) * hankelKernel α y ξ` belongs to `L²(besselMeasure α)` for every `y`. -/
theorem memLp_mulRadial_hankelKernel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {m : TauCeti.BoundedBorelFunction ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ s : ℝ, M < s → m s = 0) (y : PosOrthant N) :
    MemLp (fun ξ : PosOrthant N ↦ m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ))
      2 (besselMeasure α) := by
  obtain ⟨Ck, _, hCk⟩ := exists_abs_hankelKernel_le_of_norm_le hα y (Real.sqrt_nonneg M)
  let S : Set (PosOrthant N) := {ξ | ‖ξ.val‖ ≤ Real.sqrt M}
  have hS_meas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hm_meas : Measurable (fun ξ : PosOrthant N ↦ m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ)) :=
    (m.measurable.comp (measurable_norm_sq_posOrthant N)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_hankelKernel α).comp (measurable_const.prodMk measurable_id)))
  rw [memLp_two_iff_integrable_sq_norm hm_meas.aestronglyMeasurable]
  have hdom : Integrable (S.indicator fun _ : PosOrthant N ↦ (‖m‖ * Ck) ^ 2) (besselMeasure α) :=
    (integrable_indicator_iff hS_meas).mpr
      (integrableOn_const (hs := (besselMeasure_norm_le_lt_top hα (Real.sqrt_nonneg M)).ne))
  refine hdom.mono' (hm_meas.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Set.indicator_apply]
  by_cases hξ : ξ ∈ S
  · rw [ite_eq_left hξ]
    have hle : ‖m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ)‖ ≤ ‖m‖ * Ck := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (TauCeti.BoundedBorelFunction.norm_coe_le_norm m _) (hCk ξ hξ)
        (abs_nonneg _) (norm_nonneg m)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  · rw [ite_eq_right hξ]
    have hgt : M < ‖ξ.val‖ ^ 2 := by
      have h1 : Real.sqrt M < ‖ξ.val‖ := not_le.mp hξ
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg M) h1
      rwa [Real.mul_self_sqrt hM.le, ← sq] at h2
    rw [hsupp _ hgt, zero_mul, norm_zero, zero_pow two_ne_zero]

/-- For a bounded Borel multiplier `m` supported in `(-∞, M]` (`M > 0`), the Hankel transform of
`ξ ↦ m(‖ξ‖²) * hankelKernel α y ξ` agrees almost everywhere with
`x ↦ besselMultiplierKernel α m x y`. -/
theorem besselHankelTransform_mulRadial_hankelKernel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {m : TauCeti.BoundedBorelFunction ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ s : ℝ, M < s → m s = 0) (y : PosOrthant N) :
    ⇑(besselHankelTransform α hα ((memLp_mulRadial_hankelKernel hα hM hsupp y).toLp _))
      =ᵐ[besselMeasure α] fun x : PosOrthant N ↦ besselMultiplierKernel α m x y := by
  let g : PosOrthant N → ℂ := fun ξ ↦ m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ)
  have hg_mem := memLp_mulRadial_hankelKernel hα hM hsupp y
  have hg_int := integrable_mulRadial_hankelKernel hα hM hsupp y
  have h1 := besselHankelTransform_eq_hankelIntegral_of_boundedNorm hα (hg_mem.toLp g)
    (hg_int.congr hg_mem.coeFn_toLp.symm) (R := Real.sqrt M) (by
      filter_upwards [hg_mem.coeFn_toLp] with ξ hξ hgt
      rw [hξ]
      have hsq : M < ‖ξ.val‖ ^ 2 := by
        have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg M) hgt
        rwa [Real.mul_self_sqrt hM.le, ← sq] at h2
      rw [hsupp _ hsq, zero_mul])
  filter_upwards [h1] with x hx
  rw [hx, besselMultiplierKernel, hankelIntegral_def, hankelIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
  rw [hξ]

/-- **Plancherel identity for compactly supported radial Bessel multiplier kernels**:
for `m : BoundedBorelFunction ℝ` vanishing on `(M, ∞)` (`M > 0`) and any `y : PosOrthant N`,
`∫ x, ‖K_m(x, y)‖² dμ_α(x) = ∫ ξ, ‖m(‖ξ‖²)‖² |φ_α(y, ξ)|² dμ_α(ξ)`. -/
theorem besselMultiplierKernel_plancherel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {m : TauCeti.BoundedBorelFunction ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ s : ℝ, M < s → m s = 0) (y : PosOrthant N) :
    ∫ x : PosOrthant N, ‖besselMultiplierKernel α m x y‖ ^ 2 ∂(besselMeasure α) =
      ∫ ξ : PosOrthant N, ‖m (‖ξ.val‖ ^ 2)‖ ^ 2 * |hankelKernel α y ξ| ^ 2
        ∂(besselMeasure α) := by
  let g : PosOrthant N → ℂ := fun ξ ↦ m (‖ξ.val‖ ^ 2) * (hankelKernel α y ξ : ℂ)
  have hg_mem := memLp_mulRadial_hankelKernel hα hM hsupp y
  let gLp : Lp ℂ 2 (besselMeasure α) := hg_mem.toLp g
  have hnorm_eq : ‖besselHankelTransform α hα gLp‖ ^ 2 = ‖gLp‖ ^ 2 := by
    rw [norm_besselHankelTransform]
  have hL2_sq (u : Lp ℂ 2 (besselMeasure α)) :
      ‖u‖ ^ 2 = ∫ z : PosOrthant N, ‖u z‖ ^ 2 ∂(besselMeasure α) := by
    have hre : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
    rw [hre, L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K, RCLike.re_eq_complex_re]; simp [sq, Complex.mul_re]
  rw [hL2_sq, hL2_sq] at hnorm_eq
  have hlhs : ∫ x : PosOrthant N, ‖besselMultiplierKernel α m x y‖ ^ 2 ∂(besselMeasure α) =
      ∫ x : PosOrthant N, ‖(besselHankelTransform α hα gLp) x‖ ^ 2 ∂(besselMeasure α) := by
    refine integral_congr_ae ?_
    filter_upwards [besselHankelTransform_mulRadial_hankelKernel hα hM hsupp y] with x hx
    rw [hx]
  have hrhs : ∫ ξ : PosOrthant N, ‖gLp ξ‖ ^ 2 ∂(besselMeasure α) =
      ∫ ξ : PosOrthant N, ‖m (‖ξ.val‖ ^ 2)‖ ^ 2 * |hankelKernel α y ξ| ^ 2
        ∂(besselMeasure α) := by
    refine integral_congr_ae ?_
    filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
    rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, hnorm_eq, hrhs]

/-- **Integral kernel representation for compactly supported radial multipliers**:
for `m : BoundedBorelFunction ℝ` vanishing on `(M, ∞)` (`M > 0`) and any `f ∈ L²(besselMeasure α)`,
`(m(B_α) f)(x) = ∫ y, besselMultiplierKernel α m x y * f y dμ_α(y)` almost everywhere. -/
theorem besselProjValMeasure_integral_eq_besselMultiplierKernel {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, -1 < α j) {m : TauCeti.BoundedBorelFunction ℝ} {M : ℝ} (hM : 0 < M)
    (hsupp : ∀ s : ℝ, M < s → m s = 0) (f : Lp ℂ 2 (besselMeasure α)) :
    ⇑((besselProjValMeasure α hα).integral m f) =ᵐ[besselMeasure α]
      fun x : PosOrthant N ↦
        ∫ y : PosOrthant N, besselMultiplierKernel α m x y * f y ∂(besselMeasure α) := by
  rw [besselProjValMeasure_integral_eq]
  let u : Lp ℂ 2 (besselMeasure α) := mulRadialLp α m (besselHankelTransform α hα f)
  have hu_ae : ⇑u =ᵐ[besselMeasure α] fun ξ : PosOrthant N ↦
      m (‖ξ.val‖ ^ 2) * (besselHankelTransform α hα f) ξ :=
    coeFn_mulRadialLp α m (besselHankelTransform α hα f)
  have hu_supp : ∀ᵐ ξ : PosOrthant N ∂(besselMeasure α), Real.sqrt M < ‖ξ.val‖ → u ξ = 0 := by
    filter_upwards [hu_ae] with ξ hξ hgt
    rw [hξ]
    have hsq : M < ‖ξ.val‖ ^ 2 := by
      have h2 := mul_self_lt_mul_self (Real.sqrt_nonneg M) hgt
      rwa [Real.mul_self_sqrt hM.le, ← sq] at h2
    rw [hsupp _ hsq, zero_mul]
  have hu_int : Integrable (u : PosOrthant N → ℂ) (besselMeasure α) := by
    let S : Set (PosOrthant N) := {ξ | ‖ξ.val‖ ≤ Real.sqrt M}
    have hS_meas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    have h1 : MemLp (S.indicator fun _ : PosOrthant N ↦ (1 : ℂ)) 2 (besselMeasure α) := by
      have hm : Measurable (S.indicator fun _ : PosOrthant N ↦ (1 : ℂ)) :=
        measurable_const.indicator hS_meas
      rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
      have heq : (fun ξ : PosOrthant N ↦ ‖S.indicator (fun _ ↦ (1 : ℂ)) ξ‖ ^ 2) =
          S.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ξ; simp only [Set.indicator_apply]
        split_ifs <;> simp
      rw [heq]
      exact (integrable_indicator_iff hS_meas).mpr
        (integrableOn_const (hs := (besselMeasure_norm_le_lt_top hα (Real.sqrt_nonneg M)).ne))
    refine ((Lp.memLp u).integrable_mul h1).congr ?_
    filter_upwards [hu_supp] with ξ hξ
    by_cases hmem : ξ ∈ S
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem, hξ (not_le.mp hmem)]
  have hH_eq := besselHankelTransform_eq_hankelIntegral_of_boundedNorm hα u hu_int hu_supp
  filter_upwards [hH_eq] with x hx
  rw [hx, hankelIntegral_def]
  have hstar_supp : ∀ s : ℝ, M < s → (star m) s = 0 := fun s hs ↦ by
    rw [TauCeti.BoundedBorelFunction.star_apply, hsupp s hs, star_zero]
  let gx_mem := memLp_mulRadial_hankelKernel hα hM hstar_supp x
  let gx_Lp := gx_mem.toLp (fun ξ : PosOrthant N ↦
    (star m) (‖ξ.val‖ ^ 2) * (hankelKernel α x ξ : ℂ))
  have h1 : ∫ ξ : PosOrthant N, u ξ * (hankelKernel α ξ x : ℂ) ∂(besselMeasure α) =
      ⟪gx_Lp, besselHankelTransform α hα f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae, gx_mem.coeFn_toLp] with ξ hξ h2
    rw [hξ, h2, hankelKernel_comm α ξ x, RCLike.inner_apply, map_mul,
      TauCeti.BoundedBorelFunction.star_apply, RCLike.star_def, starRingEnd_self_apply,
      Complex.conj_ofReal]
    ring
  have h2 : ⟪gx_Lp, besselHankelTransform α hα f⟫_ℂ = ⟪besselHankelTransform α hα gx_Lp, f⟫_ℂ :=
    (inner_besselHankelTransform hα gx_Lp f).symm
  have h3 : ⟪besselHankelTransform α hα gx_Lp, f⟫_ℂ =
      ∫ y : PosOrthant N, besselMultiplierKernel α m x y * f y ∂(besselMeasure α) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [besselHankelTransform_mulRadial_hankelKernel hα hM hstar_supp x] with y hy
    rw [hy, RCLike.inner_apply, mul_comm]
    congr 1
    rw [besselMultiplierKernel_def, besselMultiplierKernel_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [map_mul, map_mul, TauCeti.BoundedBorelFunction.star_apply, RCLike.star_def,
      starRingEnd_self_apply, Complex.conj_ofReal, Complex.conj_ofReal,
      hankelKernel_comm α x ξ, hankelKernel_comm α ξ y]
    ring
  rw [h1, h2, h3]

end MeasureTheory
