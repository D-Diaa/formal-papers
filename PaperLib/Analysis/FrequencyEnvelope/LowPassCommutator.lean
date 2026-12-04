module

public import PaperLib.Analysis.FrequencyEnvelope.Commutator
public import PaperLib.Analysis.FrequencyEnvelope.Envelope

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Uniform Low-Pass Commutator Estimate in `L²`

Building on the Littlewood–Paley low-pass projections in
`PaperLib.Analysis.FrequencyEnvelope.Envelope` and the Sobolev algebra and multiplier operators
in `PaperLib.Analysis.FrequencyEnvelope.Commutator`, this module proves the scale-invariant
`L²` commutator bound for `[P_{< N}, a] ∂_x w`:

* For `s > 3/2`, there exists `C ≥ 0` (depending only on the bump `φ`) such that for all
  `a, w ∈ H^{s}(ℝ)` and all `N : ℕ`,
  `‖[P_{< N}, a] ∂_x w‖_{L²} ≤ C ‖∂_x a‖_{L^∞} ‖w‖_{L²}`.

The proof expresses `P_{< M+1}` as convolution with the scaled Schwartz kernel
`K_M(z) = 2^M K_0(2^M z)`, integrates by parts on `ℝ` against `C¹ ∩ C₀` representatives,
and uses scale-invariance of `∫ |z| ‖K_M'(z)‖ dz` and `∫ ‖K_M(z)‖ dz` with Young's inequality.

## Main declarations

* `BesselPotentialSpace.exists_norm_lowPassCLM_commutator_derivCLM_le`: uniform-in-`N` low-pass
  commutator estimate `[P_{< N}, a] ∂_x w` in `L²`.
-/

public section

noncomputable section

open Distribution MeasureTheory FourierTransform TemperedDistribution Filter Topology Metric
  ContinuousLinearMap
open scoped ENNReal SchwartzMap BesselPotentialSpace Convolution ContDiff ZeroAtInfty LineDeriv

namespace BesselPotentialSpace

section LowPassCommutator

private theorem lp_eq_of_toDistr_eq_lp {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (h : (f : 𝓢'(ℝ, ℂ)) = (g : 𝓢'(ℝ, ℂ))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot h

/-- Pointwise bound `‖toZeroAtInftyCLM hs u x‖ ≤ ‖toLinftyCLM hs u‖`. -/
private theorem norm_toZeroAtInftyCLM_apply_le_norm_toLinftyCLM {s : ℝ}
    (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s) (u : H^{s}(ℝ)) (x : ℝ) :
    ‖toZeroAtInftyCLM hs u x‖ ≤ ‖toLinftyCLM hs u‖ := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {y : ℝ | ‖toLinftyCLM hs u‖ < ‖toZeroAtInftyCLM hs u y‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (toZeroAtInftyCLM hs u).continuous)
  have hpos : 0 < volume {y : ℝ | ‖toLinftyCLM hs u‖ < ‖toZeroAtInftyCLM hs u y‖} :=
    hopen.measure_pos volume ⟨x, hlt⟩
  have hae :
      ∀ᵐ y ∂(volume : Measure ℝ), ‖toZeroAtInftyCLM hs u y‖ ≤ ‖toLinftyCLM hs u‖ := by
    have htop := ae_le_eLpNormEssSup (f := (toLinftyCLM hs u : ℝ → ℂ)) (μ := volume)
    have hne : eLpNormEssSup (toLinftyCLM hs u : ℝ → ℂ) volume ≠ (∞ : ℝ≥0∞) := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]; exact Lp.eLpNorm_ne_top _
    filter_upwards [coeFn_toLinftyCLM hs u, htop] with y hy₁ hy₂
    rw [← hy₁, ← toReal_eNorm, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    exact ENNReal.toReal_mono hne hy₂
  have hzero : volume {y : ℝ | ‖toLinftyCLM hs u‖ < ‖toZeroAtInftyCLM hs u y‖} = 0 := by
    rw [ae_iff] at hae
    exact measure_mono_null (fun y hy ↦ not_le.2 hy) hae
  exact hpos.ne' hzero

/-- Classical Lipschitz bound for `toZeroAtInftyCLM hs a` in 1D (`s > 3/2`), with sharp constant
`‖toLinftyCLM hs1 (derivCLM s a)‖`. -/
private theorem norm_toZeroAtInftyCLM_sub_le {s : ℝ} (hs : (Module.finrank ℝ ℝ : ℝ) < 2 * s)
    (hs1 : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1)) (a : H^{s}(ℝ)) (x y : ℝ) :
    ‖toZeroAtInftyCLM hs a x - toZeroAtInftyCLM hs a y‖ ≤
      ‖toLinftyCLM hs1 (derivCLM s a)‖ * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := toZeroAtInftyCLM hs a) (f' := toZeroAtInftyCLM hs1 (derivCLM s a))
    (s := Set.univ) (C := ‖toLinftyCLM hs1 (derivCLM s a)‖)
    (fun z _ ↦ (hasDerivAt_toZeroAtInftyCLM hs hs1 a z).hasDerivWithinAt)
    (fun z _ ↦ norm_toZeroAtInftyCLM_apply_le_norm_toLinftyCLM hs1 (derivCLM s a) z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa using h


/-- For `s > 1/2`, the `L²` part of `mulOfAbsLtCLM` at order `r = 0` is pointwise multiplication by
`toZeroAtInftyCLM hs a`. -/
private theorem toLp_mulOfAbsLtCLM_zero_ae {s : ℝ}
    (h : (Module.finrank ℝ ℝ : ℝ) + 2 * |(0 : ℝ)| < 2 * s) (a : H^{s}(ℝ))
    (v : H^{0}(ℝ)) :
    ((mulOfAbsLtCLM h a v).toLp : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ toZeroAtInftyCLM (by linarith [abs_nonneg (0 : ℝ)]) a x * v.toLp x := by
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by linarith [abs_nonneg (0 : ℝ)]
  have hs0 : (0 : ℝ) ≤ s := by rw [Module.finrank_self, Nat.cast_one] at hs'; linarith
  have htoLp_cont : Continuous (fun w : H^{0}(ℝ) ↦ w.toLp) := by
    have heq : (fun w : H^{0}(ℝ) ↦ w.toLp) = ⇑(toLpₗᵢ ℝ ℂ 0 2) :=
      funext fun w ↦ (toLpₗᵢ_apply w).symm
    rw [heq]; exact (toLpₗᵢ ℝ ℂ 0 2).continuous
  let R_map : H^{0}(ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun w ↦
    (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (toLinftyCLM hs' a) w.toLp
  have hL_cont : Continuous (fun w : H^{0}(ℝ) ↦ (mulOfAbsLtCLM h a w).toLp) :=
    htoLp_cont.comp (mulOfAbsLtCLM h a).continuous
  have hR_cont : Continuous R_map :=
    ((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 (toLinftyCLM hs' a)).continuous.comp
      htoLp_cont
  have heq : (mulOfAbsLtCLM h a v).toLp = R_map v := by
    refine congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := ℝ) (F := ℂ)
      (p := 2)
      (0 : ℝ) ENNReal.ofNat_ne_top).equalizer hL_cont hR_cont (funext fun ψ ↦ ?_)) v
    set ws : H^{s}(ℝ) := SchwartzMap.toBesselPotentialSpaceCLM s 2 ψ
    have hinc : SchwartzMap.toBesselPotentialSpaceCLM (0 : ℝ) 2 ψ = inclusion hs0 ws :=
      (inclusion_toBesselPotentialSpaceCLM hs0 ψ).symm
    change (mulOfAbsLtCLM h a (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)).toLp =
      R_map (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)
    rw [hinc, mulOfAbsLtCLM_inclusion h hs0 a ws]
    refine Lp.ext ?_
    dsimp only [R_map]
    rw [ContinuousLinearMap.holderL_apply_apply]
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 (mulCLM hs' a ws),
      (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2) (μ := volume)
        (toLinftyCLM hs' a) (inclusion hs0 ws).toLp,
      coeFn_toLinftyCLM hs' a, inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 ws] with
      x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, mul_apply', toZeroAtInftyCLM_mulCLM]
  rw [heq]
  dsimp only [R_map]
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (p := ∞) (q := 2) (r := 2)
    (μ := volume) (toLinftyCLM hs' a) v.toLp, coeFn_toLinftyCLM hs' a] with x h₁ h₂
  rw [h₁, h₂, mul_apply']

/-- The low-pass multiplier symbol `ξ ↦ φ(2^{-M} ξ)` as a 1D complex Schwartz function. -/
private def lowPassSymbolSchwartz (φ : ContDiffBump (0 : ℝ)) (M : ℕ) : 𝓢(ℝ, ℂ) :=
  ((φ.hasCompactSupport.comp_smul (inv_ne_zero (pow_ne_zero M two_ne_zero))).comp_left
    Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul ((2 : ℝ) ^ M)⁻¹)))

private theorem coe_lowPassSymbolSchwartz (φ : ContDiffBump (0 : ℝ)) (M : ℕ) :
    (lowPassSymbolSchwartz φ M : ℝ → ℂ) = fun ξ ↦ (φ (((2 : ℝ) ^ M)⁻¹ • ξ) : ℂ) :=
  funext (HasCompactSupport.toSchwartzMap_toFun _ _)

/-- First-moment scaling of the derivative of the low-pass kernel `K_M = 𝓕⁻ σ_M`:
`∫ |z| * ‖deriv K_M z‖ dz = ∫ |y| * ‖deriv K_0 y‖ dy` (independent of `M`). -/
private theorem integral_norm_mul_norm_deriv_lowPassKernel (φ : ContDiffBump (0 : ℝ)) (M : ℕ) :
    ∫ z : ℝ, ‖z‖ * ‖deriv (𝓕⁻ (lowPassSymbolSchwartz φ M) : 𝓢(ℝ, ℂ)) z‖ =
      ∫ y : ℝ, ‖y‖ * ‖deriv (𝓕⁻ (lowPassSymbolSchwartz φ 0) : 𝓢(ℝ, ℂ)) y‖ := by
  set K₀ : 𝓢(ℝ, ℂ) := 𝓕⁻ (lowPassSymbolSchwartz φ 0)
  set K_M : 𝓢(ℝ, ℂ) := 𝓕⁻ (lowPassSymbolSchwartz φ M)
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos two_pos M
  have hK_eq : (K_M : ℝ → ℂ) = fun z ↦ (((2 : ℝ) ^ M : ℝ) : ℂ) * K₀ ((2 : ℝ) ^ M * z) := by
    ext z
    have h1 : (K_M : ℝ → ℂ) z = 𝓕⁻ (fun ξ : ℝ ↦ (φ (((2 : ℝ) ^ M)⁻¹ • ξ) : ℂ)) z := by
      rw [SchwartzMap.fourierInv_coe, coe_lowPassSymbolSchwartz]
    have h2 : (K₀ : ℝ → ℂ) ((2 : ℝ) ^ M * z) =
        𝓕⁻ (fun ξ : ℝ ↦ (φ ξ : ℂ)) (((2 : ℝ) ^ M)⁻¹⁻¹ • z) := by
      rw [SchwartzMap.fourierInv_coe, coe_lowPassSymbolSchwartz]
      simp [pow_zero]
    rw [h1, TauCeti.fourierInv_comp_smul (fun ξ : ℝ ↦ (φ ξ : ℂ)) ((2 : ℝ) ^ M)⁻¹ z, ← h2]
    simp [Module.finrank_self, abs_of_pos h2M_pos, Complex.real_smul]
  have hderiv_eq : ∀ z : ℝ,
      deriv (K_M : ℝ → ℂ) z =
        ((((2 : ℝ) ^ M) ^ 2 : ℝ) : ℂ) * deriv (K₀ : ℝ → ℂ) ((2 : ℝ) ^ M * z) :=
    fun z ↦ by
      have hd0 : HasDerivAt (K₀ : ℝ → ℂ) (deriv (K₀ : ℝ → ℂ) ((2 : ℝ) ^ M * z))
          ((2 : ℝ) ^ M * z) :=
        ((K₀.smooth 1).differentiable one_ne_zero _).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ M * x) ((2 : ℝ) ^ M) z := by
        simpa using (hasDerivAt_id z).const_mul ((2 : ℝ) ^ M)
      have hcomp := (hd0.scomp z hlin).const_mul (((2 : ℝ) ^ M : ℝ) : ℂ)
      have hcomp' : HasDerivAt (K_M : ℝ → ℂ)
          ((((2 : ℝ) ^ M : ℝ) : ℂ) * (((2 : ℝ) ^ M : ℝ) • deriv (K₀ : ℝ → ℂ) ((2 : ℝ) ^ M * z)))
          z := by
        convert hcomp using 1
        ext x; exact congrFun hK_eq x
      rw [hcomp'.deriv, Complex.real_smul]; push_cast; ring
  have hrew : (fun z : ℝ ↦ ‖z‖ * ‖deriv (K_M : ℝ → ℂ) z‖) =
      fun z : ℝ ↦ |(2 : ℝ) ^ M| * (‖(2 : ℝ) ^ M * z‖ * ‖deriv (K₀ : ℝ → ℂ) ((2 : ℝ) ^ M * z)‖) := by
    ext z
    rw [hderiv_eq z, norm_mul, Complex.norm_real, norm_mul,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h2M_pos.le, abs_of_pos h2M_pos]
    ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_mul_left (fun y : ℝ ↦ ‖y‖ * ‖deriv (K₀ : ℝ → ℂ) y‖) ((2 : ℝ) ^ M),
    smul_eq_mul, ← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 h2M_pos.ne'), one_mul]

/-- Integration by parts identity for a smooth Schwartz kernel `K` against `C¹ ∩ C₀` functions
`a_c, w_c`:
`∫ K(x - y) (a_c y - a_c x) w'_c y dy =`
`  ∫ K'(x - y) (a_c y - a_c x) w_c y dy - ∫ K(x - y) a'_c y w_c y dy`. -/
private theorem integral_schwartz_mul_sub_mul_deriv_eq (K : 𝓢(ℝ, ℂ))
    {a_c a'_c w_c w'_c : C₀(ℝ, ℂ)}
    (ha : ∀ y, HasDerivAt a_c (a'_c y) y) (hw : ∀ y, HasDerivAt w_c (w'_c y) y) (x : ℝ) :
    ∫ y : ℝ, K (x - y) * ((a_c y - a_c x) * w'_c y) =
      (∫ y : ℝ, deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y)) -
        ∫ y : ℝ, K (x - y) * (a'_c y * w_c y) := by
  let g : ℝ → ℂ := fun y ↦ K (x - y) * ((a_c y - a_c x) * w_c y)
  let g' : ℝ → ℂ := fun y ↦
    -deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y) +
      K (x - y) * (a'_c y * w_c y) + K (x - y) * ((a_c y - a_c x) * w'_c y)
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y ↦ by
    have hK_d : HasDerivAt (fun t : ℝ ↦ K (x - t)) (-deriv (K : ℝ → ℂ) (x - y)) y := by
      have h1 : HasDerivAt (K : ℝ → ℂ) (deriv (K : ℝ → ℂ) (x - y)) (x - y) :=
        ((K.smooth 1).differentiable one_ne_zero _).hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ x - t) (-1 : ℝ) y := by
        simpa using (hasDerivAt_id y).const_sub x
      have h12 : HasDerivAt ((K : ℝ → ℂ) ∘ fun t : ℝ ↦ x - t)
          ((-1 : ℝ) • deriv (K : ℝ → ℂ) (x - y)) y := h1.scomp y h2
      simpa [Function.comp_def, neg_smul, one_smul] using h12
    have hprod := hK_d.mul (((ha y).sub_const (a_c x)).mul (hw y))
    convert hprod using 1
    dsimp only [g', Pi.mul_apply]; ring
  have hK'_eq : (fun t : ℝ ↦ deriv (K : ℝ → ℂ) t) = ⇑(∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)) := by
    ext t; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; simp
  have hK'_int : Integrable (fun y : ℝ ↦ deriv (K : ℝ → ℂ) (x - y)) volume := by
    have h1 : Integrable (fun t : ℝ ↦ deriv (K : ℝ → ℂ) t) volume :=
      hK'_eq ▸ (∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)).integrable
    exact h1.comp_sub_left x
  have hK_int : Integrable (fun y : ℝ ↦ K (x - y)) volume := K.integrable.comp_sub_left x
  have hbdd (u : C₀(ℝ, ℂ)) : ∀ y : ℝ, ‖u y‖ ≤ ‖u‖ := fun y ↦ by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm u.toBCF y
  have hterm1_int : Integrable (fun y : ℝ ↦ deriv (K : ℝ → ℂ) (x - y) *
      ((a_c y - a_c x) * w_c y)) volume := by
    refine Integrable.mono' (hK'_int.norm.const_mul ((‖a_c‖ + ‖a_c x‖) * ‖w_c‖))
      (hK'_int.aestronglyMeasurable.mul
        (((a_c.continuous.sub continuous_const).mul w_c.continuous).aestronglyMeasurable))
      (.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul]
    have ha_bd : ‖a_c y - a_c x‖ ≤ ‖a_c‖ + ‖a_c x‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact hbdd a_c y)
    calc ‖deriv (K : ℝ → ℂ) (x - y)‖ * (‖a_c y - a_c x‖ * ‖w_c y‖)
        ≤ ‖deriv (K : ℝ → ℂ) (x - y)‖ * ((‖a_c‖ + ‖a_c x‖) * ‖w_c‖) := by gcongr; exact hbdd w_c y
      _ = (‖a_c‖ + ‖a_c x‖) * ‖w_c‖ * ‖deriv (K : ℝ → ℂ) (x - y)‖ := by ring
  have hterm2_int : Integrable (fun y : ℝ ↦ K (x - y) * (a'_c y * w_c y)) volume := by
    refine Integrable.mono' (hK_int.norm.const_mul (‖a'_c‖ * ‖w_c‖))
      (hK_int.aestronglyMeasurable.mul
        ((a'_c.continuous.mul w_c.continuous).aestronglyMeasurable))
      (.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul]
    calc ‖K (x - y)‖ * (‖a'_c y‖ * ‖w_c y‖)
        ≤ ‖K (x - y)‖ * (‖a'_c‖ * ‖w_c‖) := by gcongr <;> exact hbdd _ y
      _ = ‖a'_c‖ * ‖w_c‖ * ‖K (x - y)‖ := by ring
  have hterm3_int : Integrable (fun y : ℝ ↦ K (x - y) * ((a_c y - a_c x) * w'_c y)) volume := by
    refine Integrable.mono' (hK_int.norm.const_mul ((‖a_c‖ + ‖a_c x‖) * ‖w'_c‖))
      (hK_int.aestronglyMeasurable.mul
        (((a_c.continuous.sub continuous_const).mul w'_c.continuous).aestronglyMeasurable))
      (.of_forall fun y ↦ ?_)
    rw [norm_mul, norm_mul]
    have ha_bd : ‖a_c y - a_c x‖ ≤ ‖a_c‖ + ‖a_c x‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact hbdd a_c y)
    calc ‖K (x - y)‖ * (‖a_c y - a_c x‖ * ‖w'_c y‖)
        ≤ ‖K (x - y)‖ * ((‖a_c‖ + ‖a_c x‖) * ‖w'_c‖) := by gcongr; exact hbdd w'_c y
      _ = (‖a_c‖ + ‖a_c x‖) * ‖w'_c‖ * ‖K (x - y)‖ := by ring
  have hterm1_neg : Integrable (fun y : ℝ ↦
      -(deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y))) volume := hterm1_int.neg
  have hg'_eq : g' = fun y : ℝ ↦
      -(deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y)) +
        (K (x - y) * (a'_c y * w_c y) + K (x - y) * ((a_c y - a_c x) * w'_c y)) := by
    ext y; dsimp only [g']; ring
  have hg'_int : Integrable g' volume := by
    rw [hg'_eq]; exact hterm1_neg.add (hterm2_int.add hterm3_int)
  have hg_cont : Continuous g' := by
    have hd_cont : Continuous (fun y : ℝ ↦ deriv (K : ℝ → ℂ) (x - y)) :=
      ((∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)).continuous.comp (continuous_const.sub continuous_id)).congr
        fun y ↦ (congrFun hK'_eq (x - y)).symm
    exact ((hd_cont.neg.mul ((a_c.continuous.sub continuous_const).mul w_c.continuous)).add
      ((K.continuous.comp (continuous_const.sub continuous_id)).mul
        (a'_c.continuous.mul w_c.continuous))).add
      ((K.continuous.comp (continuous_const.sub continuous_id)).mul
        ((a_c.continuous.sub continuous_const).mul w'_c.continuous))
  have hg_zero : Tendsto (fun R : ℝ ↦ g R - g (-R)) atTop (𝓝 0) := by
    have hw_cocomp : Tendsto w_c (cocompact ℝ) (𝓝 0) := zero_at_infty w_c
    have hw_top : Tendsto w_c atTop (𝓝 0) := hw_cocomp.mono_left atTop_le_cocompact
    have hw_bot : Tendsto (fun R : ℝ ↦ w_c (-R)) atTop (𝓝 0) :=
      (hw_cocomp.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot
    obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, ∀ y : ℝ, ‖K y‖ ≤ CK := by
      obtain ⟨C, hC⟩ := K.decay' 0 0
      refine ⟨C, fun y ↦ ?_⟩
      have hy := hC y
      rw [pow_zero, norm_iteratedFDeriv_zero, one_mul] at hy
      exact hy
    have hg_top : Tendsto g atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim0 : Tendsto (fun y : ℝ ↦ max CK 0 * (‖a_c‖ + ‖a_c x‖) * ‖w_c y‖) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hw_top).const_mul
          (max CK 0 * (‖a_c‖ + ‖a_c x‖))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim0
      dsimp only [g]; rw [norm_mul, norm_mul]
      have ha_bd : ‖a_c y - a_c x‖ ≤ ‖a_c‖ + ‖a_c x‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact hbdd a_c y)
      calc ‖K (x - y)‖ * (‖a_c y - a_c x‖ * ‖w_c y‖)
          ≤ max CK 0 * ((‖a_c‖ + ‖a_c x‖) * ‖w_c y‖) :=
            mul_le_mul ((hCK _).trans (le_max_left _ _))
              (mul_le_mul_of_nonneg_right ha_bd (norm_nonneg _)) (by positivity) (le_max_right _ _)
        _ = max CK 0 * (‖a_c‖ + ‖a_c x‖) * ‖w_c y‖ := by ring
    have hg_bot : Tendsto (fun R : ℝ ↦ g (-R)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim0 : Tendsto (fun R : ℝ ↦ max CK 0 * (‖a_c‖ + ‖a_c x‖) * ‖w_c (-R)‖) atTop (𝓝 0) := by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hw_bot).const_mul
          (max CK 0 * (‖a_c‖ + ‖a_c x‖))
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hlim0
      dsimp only [g]; rw [norm_mul, norm_mul]
      have ha_bd : ‖a_c (-R) - a_c x‖ ≤ ‖a_c‖ + ‖a_c x‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact hbdd a_c (-R))
      calc ‖K (x - -R)‖ * (‖a_c (-R) - a_c x‖ * ‖w_c (-R)‖)
          ≤ max CK 0 * ((‖a_c‖ + ‖a_c x‖) * ‖w_c (-R)‖) :=
            mul_le_mul ((hCK _).trans (le_max_left _ _))
              (mul_le_mul_of_nonneg_right ha_bd (norm_nonneg _)) (by positivity) (le_max_right _ _)
        _ = max CK 0 * (‖a_c‖ + ‖a_c x‖) * ‖w_c (-R)‖ := by ring
    simpa using hg_top.sub hg_bot
  have hint_zero : ∫ y : ℝ, g' y = 0 := by
    have hlim_int : Tendsto (fun R : ℝ ↦ ∫ y in -R..R, g' y) atTop (𝓝 (∫ y : ℝ, g' y)) :=
      MeasureTheory.intervalIntegral_tendsto_integral hg'_int tendsto_neg_atTop_atBot tendsto_id
    have hftc : ∀ R : ℝ, ∫ y in -R..R, g' y = g R - g (-R) := fun R ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hg_deriv y)
        (hg_cont.intervalIntegrable _ _)
    simp_rw [hftc] at hlim_int
    exact tendsto_nhds_unique hlim_int hg_zero
  have hsplit : ∫ y : ℝ, g' y =
      -(∫ y : ℝ, deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y)) +
        ((∫ y : ℝ, K (x - y) * (a'_c y * w_c y)) +
          ∫ y : ℝ, K (x - y) * ((a_c y - a_c x) * w'_c y)) := by
    rw [hg'_eq]
    have h123 : ∫ y : ℝ, (-(deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y)) +
          (K (x - y) * (a'_c y * w_c y) + K (x - y) * ((a_c y - a_c x) * w'_c y))) =
        (∫ y : ℝ, -(deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y))) +
          ∫ y : ℝ, (K (x - y) * (a'_c y * w_c y) + K (x - y) * ((a_c y - a_c x) * w'_c y)) :=
      integral_add hterm1_neg (hterm2_int.add hterm3_int)
    have h23 : ∫ y : ℝ, (K (x - y) * (a'_c y * w_c y) +
          K (x - y) * ((a_c y - a_c x) * w'_c y)) =
        (∫ y : ℝ, K (x - y) * (a'_c y * w_c y)) +
          ∫ y : ℝ, K (x - y) * ((a_c y - a_c x) * w'_c y) :=
      integral_add hterm2_int hterm3_int
    rw [integral_neg, h23] at h123
    exact h123
  rw [hsplit] at hint_zero
  linear_combination hint_zero

/-- **Uniform low-pass commutator estimate in `L²`**: for `s > 3/2`, there exists `C ≥ 0`
(depending only on `φ`) such that for all `a, w ∈ H^{s}(ℝ)` and all `N : ℕ`,
`‖[P_{< N}, a] ∂_x w‖_{L²} ≤ C * ‖∂_x a‖_{L^∞} * ‖w‖_{L²}`. -/
theorem exists_norm_lowPassCLM_commutator_derivCLM_le (φ : ContDiffBump (0 : ℝ)) {s : ℝ}
    (hs : 3 < 2 * s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a w : H^{s}(ℝ)) (N : ℕ),
      ‖lowPassCLM φ 0 0 N
            (inclusion (by linarith : (0 : ℝ) ≤ s - 1)
              (mulCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith)
                (inclusion (by linarith : s - 1 ≤ s) a) (derivCLM s w))) -
          mulOfAbsLtCLM (by rw [Module.finrank_self, Nat.cast_one]; simp; linarith) a
            (lowPassCLM φ 0 0 N
              (inclusion (by linarith : (0 : ℝ) ≤ s - 1) (derivCLM s w)))‖ ≤
        C * ‖toLinftyCLM (by rw [Module.finrank_self, Nat.cast_one]; linarith) (derivCLM s a)‖ *
          ‖inclusion (by linarith : (0 : ℝ) ≤ s) w‖ := by
  set K₀ : 𝓢(ℝ, ℂ) := 𝓕⁻ (lowPassSymbolSchwartz φ 0)
  set I₀ : ℝ := ∫ y : ℝ, ‖K₀ y‖
  set I₁ : ℝ := ∫ y : ℝ, ‖y‖ * ‖deriv (K₀ : ℝ → ℂ) y‖
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun _ ↦ norm_nonneg _
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨I₁ + I₀, add_nonneg hI₁ hI₀, fun a w N ↦ ?_⟩
  rcases N with _ | M
  · simp only [lowPassCLM_zero, zero_apply, map_zero, sub_self, norm_zero]
    positivity
  have hs' : (Module.finrank ℝ ℝ : ℝ) < 2 * s := by rw [Module.finrank_self, Nat.cast_one]; linarith
  have hs1' : (Module.finrank ℝ ℝ : ℝ) < 2 * (s - 1) := by
    rw [Module.finrank_self, Nat.cast_one]; linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs10 : (0 : ℝ) ≤ s - 1 := by linarith
  have hlow_mul : (Module.finrank ℝ ℝ : ℝ) + 2 * |(0 : ℝ)| < 2 * s := by
    rw [Module.finrank_self, Nat.cast_one]; simp; linarith
  set σ : 𝓢(ℝ, ℂ) := lowPassSymbolSchwartz φ M
  set K : 𝓢(ℝ, ℂ) := 𝓕⁻ σ
  set a_c : C₀(ℝ, ℂ) := toZeroAtInftyCLM hs' a
  set a'_c : C₀(ℝ, ℂ) := toZeroAtInftyCLM hs1' (derivCLM s a)
  set w_c : C₀(ℝ, ℂ) := toZeroAtInftyCLM hs' w
  set w'_c : C₀(ℝ, ℂ) := toZeroAtInftyCLM hs1' (derivCLM s w)
  set L : ℝ := ‖toLinftyCLM hs1' (derivCLM s a)‖
  set u₁ : H^{0}(ℝ) := inclusion hs10 (mulCLM hs1' (inclusion (by linarith) a) (derivCLM s w))
  set u₂ : H^{0}(ℝ) := inclusion hs10 (derivCLM s w)
  obtain ⟨p₁, hp₁_dist, hp₁_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ u₁.toLp (q := 2) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  obtain ⟨p₂, hp₂_dist, hp₂_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq σ u₂.toLp (q := 2) (r := 1) le_rfl
      (by rw [inv_one, add_comm])
  have hlow_eq (u : H^{0}(ℝ)) (p : Lp ℂ 2 (volume : Measure ℝ))
      (hp : TemperedDistribution.fourierMultiplierCLM ℂ (σ : ℝ → ℂ) (u.toLp : 𝓢'(ℝ, ℂ)) =
        (p : 𝓢'(ℝ, ℂ))) :
      (lowPassCLM φ 0 0 (M + 1) u).toLp = p := by
    refine lp_eq_of_toDistr_eq_lp ?_
    have htoD : ∀ v : H^{0}(ℝ), (v.toLp : 𝓢'(ℝ, ℂ)) = v.toDistr :=
      toTemperedDistribution_toLp_zero
    rw [htoD, toDistr_lowPassCLM, ← _root_.sum_apply, sum_littlewoodPaleyBlock_range,
      ← coe_lowPassSymbolSchwartz φ M, ← htoD u, hp]
  have hcomm_toLp :
      (lowPassCLM φ 0 0 (M + 1) u₁ - mulOfAbsLtCLM hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂)).toLp =
        p₁ - (mulOfAbsLtCLM hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂)).toLp := by
    rw [toLp_sub, hlow_eq u₁ p₁ hp₁_dist]
  have hu₁_ae : (u₁.toLp : ℝ → ℂ) =ᵐ[volume] fun y ↦ a_c y * w'_c y := by
    filter_upwards [inclusion_toLp_ae_eq_toZeroAtInftyCLM hs1' hs10
      (mulCLM hs1' (inclusion (by linarith) a) (derivCLM s w))] with y hy
    rw [hy, toZeroAtInftyCLM_mulCLM, toZeroAtInftyCLM_inclusion]
  have hu₂_ae : (u₂.toLp : ℝ → ℂ) =ᵐ[volume] fun y ↦ w'_c y :=
    inclusion_toLp_ae_eq_toZeroAtInftyCLM hs1' hs10 (derivCLM s w)
  have hw_ae : ((inclusion hs0 w).toLp : ℝ → ℂ) =ᵐ[volume] fun y ↦ w_c y :=
    inclusion_toLp_ae_eq_toZeroAtInftyCLM hs' hs0 w
  have hcomm_ae :
      ((lowPassCLM φ 0 0 (M + 1) u₁ -
          mulOfAbsLtCLM hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂)).toLp : ℝ → ℂ) =ᵐ[volume]
        fun x : ℝ ↦
          (∫ y : ℝ, deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y)) -
            ∫ y : ℝ, K (x - y) * (a'_c y * w_c y) := by
    rw [hcomm_toLp]
    filter_upwards [Lp.coeFn_sub p₁ (mulOfAbsLtCLM hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂)).toLp,
      hp₁_ae, toLp_mulOfAbsLtCLM_zero_ae hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂),
      hlow_eq u₂ p₂ hp₂_dist ▸ hp₂_ae] with x hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, h2, h3, ← SchwartzMap.fourierInv_coe]
    have hconv₁ : ((K : ℝ → ℂ) ⋆[lsmul ℂ ℂ, volume] (u₁.toLp : ℝ → ℂ)) x =
        ∫ y : ℝ, K (x - y) * (a_c y * w'_c y) := by
      rw [convolution_eq_swap]
      refine integral_congr_ae (hu₁_ae.mono fun y hy ↦ by simp [hy])
    have hconv₂ : a_c x * ((K : ℝ → ℂ) ⋆[lsmul ℂ ℂ, volume] (u₂.toLp : ℝ → ℂ)) x =
        ∫ y : ℝ, K (x - y) * (a_c x * w'_c y) := by
      rw [convolution_eq_swap, ← integral_const_mul]
      refine integral_congr_ae (hu₂_ae.mono fun y hy ↦ by
        simp only [lsmul_apply, smul_eq_mul, hy]
        ring)
    have hint₁ : Integrable (fun y : ℝ ↦ K (x - y) * (a_c y * w'_c y)) volume := by
      have h := K.integrable_sub_smul (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp u₁.toLp) x
      exact h.congr (hu₁_ae.mono fun y hy ↦ by simp [hy])
    have hint₂ : Integrable (fun y : ℝ ↦ K (x - y) * (a_c x * w'_c y)) volume := by
      have h := (K.integrable_sub_smul (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (Lp.memLp u₂.toLp) x).const_mul (a_c x)
      exact h.congr (hu₂_ae.mono fun y hy ↦ by simp only [smul_eq_mul, hy]; ring)
    rw [hconv₁, hconv₂, ← integral_sub hint₁ hint₂]
    have hsub_eq : (∫ y : ℝ, K (x - y) * (a_c y * w'_c y) - K (x - y) * (a_c x * w'_c y)) =
        ∫ y : ℝ, K (x - y) * ((a_c y - a_c x) * w'_c y) :=
      integral_congr_ae (.of_forall fun y ↦ by ring)
    rw [hsub_eq]
    exact integral_schwartz_mul_sub_mul_deriv_eq K
      (hasDerivAt_toZeroAtInftyCLM hs' hs1' a) (hasDerivAt_toZeroAtInftyCLM hs' hs1' w) x
  -- Bound via Young's convolution inequality `L¹ * L² → L²`
  set k₁ : ℝ → ℝ≥0∞ := fun z ↦ ‖z‖ₑ * ‖deriv (K : ℝ → ℂ) z‖ₑ
  set k₀ : ℝ → ℝ≥0∞ := fun z ↦ ‖K z‖ₑ
  set W : ℝ → ℝ≥0∞ := fun y ↦ ‖w_c y‖ₑ
  have hk₁_m : AEMeasurable k₁ volume := by
    have hd : (fun t : ℝ ↦ deriv (K : ℝ → ℂ) t) = ⇑(∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)) := by
      ext t; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; simp
    have hcont : Continuous (fun z : ℝ ↦ deriv (K : ℝ → ℂ) z) :=
      hd ▸ (∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)).continuous
    exact continuous_id.eNorm.aemeasurable.mul hcont.eNorm.aemeasurable
  have hk₀_m : AEMeasurable k₀ volume := K.continuous.eNorm.aemeasurable
  have hW_m : AEMeasurable W volume := w_c.continuous.eNorm.aemeasurable
  have hpt : ∀ᵐ x ∂(volume : Measure ℝ),
      ‖((lowPassCLM φ 0 0 (M + 1) u₁ -
          mulOfAbsLtCLM hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂)).toLp : ℝ → ℂ) x‖ₑ ≤
        ENNReal.ofReal L * ((k₁ ⋆ₗ[volume] W) x + (k₀ ⋆ₗ[volume] W) x) := by
    filter_upwards [hcomm_ae] with x hx
    rw [hx, mul_add]
    refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
    · calc ‖∫ y : ℝ, deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y)‖ₑ
          ≤ ∫⁻ y : ℝ, ‖deriv (K : ℝ → ℂ) (x - y) * ((a_c y - a_c x) * w_c y)‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal L * (k₁ (x - y) * W y) := by
            refine lintegral_mono fun y ↦ ?_
            have hlip : ‖a_c y - a_c x‖ₑ ≤ ENNReal.ofReal L * ‖x - y‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (by
                simpa [norm_sub_rev] using norm_toZeroAtInftyCLM_sub_le hs' hs1' a y x)
            rw [eNorm_mul, eNorm_mul]
            calc ‖deriv (K : ℝ → ℂ) (x - y)‖ₑ * (‖a_c y - a_c x‖ₑ * ‖w_c y‖ₑ)
                ≤ ‖deriv (K : ℝ → ℂ) (x - y)‖ₑ * ((ENNReal.ofReal L * ‖x - y‖ₑ) * ‖w_c y‖ₑ) := by
                  gcongr
              _ = ENNReal.ofReal L * (k₁ (x - y) * W y) := by dsimp only [k₁, W]; ring
        _ = ENNReal.ofReal L * (k₁ ⋆ₗ[volume] W) x := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lconvolution_def]
            congr 1
            rw [← lintegral_sub_left_eq_self (fun y : ℝ ↦ k₁ y * W (-y + x)) x]
            refine lintegral_congr fun y ↦ by simp [sub_eq_add_neg]
    · calc ‖∫ y : ℝ, K (x - y) * (a'_c y * w_c y)‖ₑ
          ≤ ∫⁻ y : ℝ, ‖K (x - y) * (a'_c y * w_c y)‖ₑ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y : ℝ, ENNReal.ofReal L * (k₀ (x - y) * W y) := by
            refine lintegral_mono fun y ↦ ?_
            have ha' : ‖a'_c y‖ₑ ≤ ENNReal.ofReal L := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal
                (norm_toZeroAtInftyCLM_apply_le_norm_toLinftyCLM hs1' (derivCLM s a) y)
            rw [eNorm_mul, eNorm_mul]
            calc ‖K (x - y)‖ₑ * (‖a'_c y‖ₑ * ‖w_c y‖ₑ)
                ≤ ‖K (x - y)‖ₑ * (ENNReal.ofReal L * ‖w_c y‖ₑ) := by gcongr
              _ = ENNReal.ofReal L * (k₀ (x - y) * W y) := by dsimp only [k₀, W]; ring
        _ = ENNReal.ofReal L * (k₀ ⋆ₗ[volume] W) x := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lconvolution_def]
            congr 1
            rw [← lintegral_sub_left_eq_self (fun y : ℝ ↦ k₀ y * W (-y + x)) x]
            refine lintegral_congr fun y ↦ by simp [sub_eq_add_neg]
  have hW_eLp : eLpNorm W 2 volume = eLpNorm (inclusion hs0 w).toLp 2 volume := by
    rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
    exact eLpNorm_congr_ae (hw_ae.symm.mono fun y hy ↦ congrArg eNorm hy)
  have hk₁_int : eLpNorm k₁ 1 volume = ENNReal.ofReal I₁ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk₁_m.aestronglyMeasurable]
    have h1 : ∫⁻ z : ℝ, ‖k₁ z‖ₑ = ∫⁻ z : ℝ, ENNReal.ofReal (‖z‖ * ‖deriv (K : ℝ → ℂ) z‖) :=
      lintegral_congr fun z ↦ by
        dsimp only [k₁]; rw [ENNReal.ofReal_mul (norm_nonneg z), ofReal_norm, ofReal_norm]; rfl
    have hint_k₁ : Integrable (fun z : ℝ ↦ ‖z‖ * ‖deriv (K : ℝ → ℂ) z‖) volume := by
      have hd : (fun t : ℝ ↦ deriv (K : ℝ → ℂ) t) = ⇑(∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)) := by
        ext t; rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; simp
      have h := (∂_{(1 : ℝ)} K : 𝓢(ℝ, ℂ)).integrable_pow_mul volume 1
      simpa only [pow_one, ← hd] using h
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_k₁
      (.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      integral_norm_mul_norm_deriv_lowPassKernel φ M]
  have hk₀_int : eLpNorm k₀ 1 volume = ENNReal.ofReal I₀ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hk₀_m.aestronglyMeasurable]
    have h1 : ∫⁻ z : ℝ, ‖k₀ z‖ₑ = ∫⁻ z : ℝ, ENNReal.ofReal ‖K z‖ :=
      lintegral_congr fun z ↦ by dsimp only [k₀]; rw [ofReal_norm]; rfl
    have hscale : ∫ z : ℝ, ‖K z‖ = I₀ := by
      dsimp only [K, K₀, I₀]
      rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe,
        coe_lowPassSymbolSchwartz, coe_lowPassSymbolSchwartz]
      have h0 : (fun ξ : ℝ ↦ (φ (((2 : ℝ) ^ 0)⁻¹ • ξ) : ℂ)) = fun ξ : ℝ ↦ (φ ξ : ℂ) := by
        ext ξ; simp
      rw [h0]
      exact TauCeti.integral_norm_fourierInv_comp_smul (fun ξ : ℝ ↦ (φ ξ : ℂ))
        (inv_ne_zero (pow_ne_zero M two_ne_zero))
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal K.integrable.norm
      (.of_forall fun _ ↦ norm_nonneg _), hscale]
  have heLp : eLpNorm (lowPassCLM φ 0 0 (M + 1) u₁ -
        mulOfAbsLtCLM hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂)).toLp 2 volume ≤
      ENNReal.ofReal ((I₁ + I₀) * L) * eLpNorm (inclusion hs0 w).toLp 2 volume := by
    have hconv1 : eLpNorm (k₁ ⋆ₗ[volume] W) 2 volume ≤ eLpNorm k₁ 1 volume * eLpNorm W 2 volume :=
      eLpNorm_lconvolution_le le_rfl (by norm_num) (by rw [inv_one, add_comm]) hk₁_m hW_m
    have hconv0 : eLpNorm (k₀ ⋆ₗ[volume] W) 2 volume ≤ eLpNorm k₀ 1 volume * eLpNorm W 2 volume :=
      eLpNorm_lconvolution_le le_rfl (by norm_num) (by rw [inv_one, add_comm]) hk₀_m hW_m
    calc eLpNorm (lowPassCLM φ 0 0 (M + 1) u₁ -
            mulOfAbsLtCLM hlow_mul a (lowPassCLM φ 0 0 (M + 1) u₂)).toLp 2 volume
        ≤ ENNReal.ofReal L * eLpNorm (fun x ↦ (k₁ ⋆ₗ[volume] W) x + (k₀ ⋆ₗ[volume] W) x) 2 volume :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (Lp.aestronglyMeasurable _) hpt
      _ ≤ ENNReal.ofReal L *
            (eLpNorm (k₁ ⋆ₗ[volume] W) 2 volume + eLpNorm (k₀ ⋆ₗ[volume] W) 2 volume) := by
          gcongr
          exact eLpNorm_add_le (f := k₁ ⋆ₗ[volume] W) (g := k₀ ⋆ₗ[volume] W) one_le_two
      _ ≤ ENNReal.ofReal L *
            (ENNReal.ofReal I₁ * eLpNorm (inclusion hs0 w).toLp 2 volume +
              ENNReal.ofReal I₀ * eLpNorm (inclusion hs0 w).toLp 2 volume) := by
          gcongr
          · exact hconv1.trans_eq (by rw [hk₁_int, hW_eLp])
          · exact hconv0.trans_eq (by rw [hk₀_int, hW_eLp])
      _ = ENNReal.ofReal ((I₁ + I₀) * L) * eLpNorm (inclusion hs0 w).toLp 2 volume := by
          rw [← add_mul, ← ENNReal.ofReal_add hI₁ hI₀, ENNReal.ofReal_mul (add_nonneg hI₁ hI₀)]
          ring
  rw [← norm_toLp_eq, ← norm_toLp_eq (inclusion hs0 w), Lp.norm_def, Lp.norm_def]
  have hrhs_ne :
      ENNReal.ofReal ((I₁ + I₀) * L) * eLpNorm (inclusion hs0 w).toLp 2 volume ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)
  exact (ENNReal.toReal_mono hrhs_ne heLp).trans_eq (by
    rw [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hI₁ hI₀) (norm_nonneg _))])

end LowPassCommutator

end BesselPotentialSpace
