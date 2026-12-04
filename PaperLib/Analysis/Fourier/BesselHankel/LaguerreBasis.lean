/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Kernel
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Laguerre–Bessel Orthonormal Bases in 1D and `N` Dimensions

Constructs the normalized 1D Laguerre–Bessel functions
`ℓ_n^{(α)}(x) = √(2 / Γ((α + 1)/2)) * Q_n^{(α+1)/2, 1}(x²) * exp(-x² / 2)` on `(0, ∞)` where
`Q_n` is `Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n`, transports
`Polynomial.laguerreHilbertBasis` across the explicit unitary equivalence
`gammaToBesselEquiv : Lp ℂ 2 (gammaMeasure ((α + 1)/2) 1) ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure1DSub α)`
to obtain the complete 1D Hilbert basis `laguerreBesselBasis`, and constructs the complete
`N`-dimensional product Hilbert basis `laguerreBesselBasisPi` of `Lp ℂ 2 (besselMeasure α)`.

## Main declarations

* `MeasureTheory.laguerreBesselFun`, `MeasureTheory.laguerreBesselFun_def`,
  `MeasureTheory.laguerreBesselFun_zero`, `MeasureTheory.continuous_laguerreBesselFun`,
  `MeasureTheory.measurable_laguerreBesselFun`.
* `MeasureTheory.lintegral_Ioi_sq_subst`, `MeasureTheory.lintegral_gammaMeasure_sq_subst`,
  `MeasureTheory.ae_sq_besselMeasure1DSub_of_gammaMeasure`,
  `MeasureTheory.ae_sqrt_gammaMeasure_of_besselMeasure1DSub`.
* `MeasureTheory.gammaToBesselEquiv`, `MeasureTheory.coeFn_gammaToBesselEquiv`,
  `MeasureTheory.coeFn_gammaToBesselEquiv_symm`.
* `MeasureTheory.laguerreBesselBasis`, `MeasureTheory.coeFn_laguerreBesselBasis`.
* `MeasureTheory.laguerreBesselFunPi`, `MeasureTheory.laguerreBesselFunPi_def`,
  `MeasureTheory.laguerreBesselFunPi_zero_dim`, `MeasureTheory.measurable_laguerreBesselFunPi`,
  `MeasureTheory.besselPiEquiv`, `MeasureTheory.laguerreBesselBasisPi`,
  `MeasureTheory.coeFn_laguerreBesselBasisPi`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat Real ComplexInnerProductSpace

namespace MeasureTheory

/-! ### 1. Normalized 1D Laguerre–Bessel Functions -/

/-- Normalized `n`-th Laguerre–Bessel function on `(0, ∞)` for parameter `α > -1`:
`ℓ_n^{(α)}(x) = √(2 / Γ((α + 1) / 2)) * Q_n^{(α+1)/2, 1}(x²) * exp(-x² / 2)`. -/
@[expose] def laguerreBesselFun (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
    (Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).eval (x ^ 2) *
    Real.exp (-x ^ 2 / 2)

/-- Definitional unfolding of `laguerreBesselFun`. -/
theorem laguerreBesselFun_def (α : ℝ) (n : ℕ) (x : ℝ) :
    laguerreBesselFun α n x =
      Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
        (Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).eval (x ^ 2) *
        Real.exp (-x ^ 2 / 2) := rfl

/-- Zero-order Laguerre–Bessel function is the normalized Gaussian. -/
@[simp] theorem laguerreBesselFun_zero (α x : ℝ) :
    laguerreBesselFun α 0 x = Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x ^ 2 / 2) := by
  rw [laguerreBesselFun_def, Polynomial.orthonormalLaguerrePoly_zero, Polynomial.eval_one, mul_one]

/-- Continuity of `laguerreBesselFun α n`. -/
@[fun_prop] theorem continuous_laguerreBesselFun (α : ℝ) (n : ℕ) :
    Continuous (laguerreBesselFun α n) := by
  have heq : laguerreBesselFun α n = fun x ↦
      Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
        (Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).eval (x ^ 2) *
        Real.exp (-x ^ 2 / 2) := funext (laguerreBesselFun_def α n)
  rw [heq]
  exact (continuous_const.mul
    ((Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).continuous.comp
      (continuous_pow 2))).mul
    (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))

/-- Measurability of `laguerreBesselFun α n`. -/
@[fun_prop] theorem measurable_laguerreBesselFun (α : ℝ) (n : ℕ) :
    Measurable (laguerreBesselFun α n) :=
  (continuous_laguerreBesselFun α n).measurable

/-! ### 2. Substitution `u = x²` and Unitary `gammaToBesselEquiv` -/

/-- Substitution `u = x²` for Lebesgue integrals on `(0, ∞)`. -/
theorem lintegral_Ioi_sq_subst (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Set.Ioi (0 : ℝ), g u =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * x) * g (x ^ 2) := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ pow_pos hx 2,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ 2) (Set.Ioi (0 : ℝ)) := fun x hx y hy h ↦ by
    nlinarith [sq_nonneg (x - y), mem_Ioi.mp hx, mem_Ioi.mp hy]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x)
    (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt) hinj g
  rw [himg] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [abs_of_pos (mul_pos two_pos (mem_Ioi.mp hx))]

/-- `lintegral` against `gammaMeasure r rate` expressed via `u = x²` on `(0, ∞)`. -/
theorem lintegral_gammaMeasure_sq_subst {r rate : ℝ} (hr : 0 < r) (hrate : 0 < rate)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ u, g u ∂(gammaMeasure r rate) =
      ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ (2 * r - 1) *
          Real.exp (-(rate * x ^ 2))) * g (x ^ 2) := by
  have hfin : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), gammaPDF r rate x < ∞ :=
    ae_of_all _ fun x ↦ by rw [gammaPDF_eq]; exact ENNReal.ofReal_lt_top
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (TauCeti.Probability.measurable_gammaPDF r rate) hfin,
    lintegral_Ioi_sq_subst]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  simp only [Pi.mul_apply]
  rw [gammaPDF_of_nonneg hx2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpow : x * (x ^ 2) ^ (r - 1) = x ^ (2 * r - 1) := by
    rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul hx0.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hrat : 0 < rate ^ r / Real.Gamma r :=
    div_pos (Real.rpow_pos_of_pos hrate r) (Real.Gamma_pos_of_pos hr)
  congr 1; congr 1
  linear_combination 2 * (rate ^ r / Real.Gamma r) * Real.exp (-(rate * x ^ 2)) * hpow

/-- Transfer a.e. properties from `gammaMeasure ((α + 1)/2) rate` to `besselMeasure1DSub α`
along `x ↦ x.val ^ 2`. -/
theorem ae_sq_besselMeasure1DSub_of_gammaMeasure {α rate : ℝ} (hα : -1 < α) (hrate : 0 < rate)
    {p : ℝ → Prop} (hp : ∀ᵐ u ∂(gammaMeasure ((α + 1) / 2) rate), p u) :
    ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), p (x.val ^ 2) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hαr : 2 * r - 1 = α := by dsimp [r]; ring
  let μg := gammaMeasure r rate
  let t : Set ℝ := toMeasurable μg {u : ℝ | ¬ p u}
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable μg _
  have ht_sub : {u : ℝ | ¬ p u} ⊆ t := subset_toMeasurable μg _
  have ht_zero : μg t = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hp
  have hlint0 : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ α * Real.exp (-(rate * x ^ 2))) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2) = 0 := by
    have h1 := lintegral_gammaMeasure_sq_subst hr hrate (t.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    rw [lintegral_indicator ht_meas, lintegral_const, one_mul, Measure.restrict_apply_univ,
      ht_zero] at h1
    rw [← hαr]; exact h1.symm
  have hmeas_int : Measurable fun x : ℝ ↦
      ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ α * Real.exp (-(rate * x ^ 2))) *
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2) := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul ?_
    · fun_prop
    · exact (measurable_const.indicator ht_meas).comp (measurable_id.pow_const 2)
  have hae_vol : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2) = 0 := by
    have h := (lintegral_eq_zero_iff hmeas_int).mp hlint0
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
    have hx0 : 0 < x := mem_Ioi.mp hxpos
    have hdens_pos : 0 < 2 * (rate ^ r / Real.Gamma r) * x ^ α * Real.exp (-(rate * x ^ 2)) := by
      have hrp := Real.rpow_pos_of_pos hrate r
      have hGp := Real.Gamma_pos_of_pos hr
      have hxp := Real.rpow_pos_of_pos hx0 α
      positivity
    rcases mul_eq_zero.mp hx with h0 | h0
    · exact absurd h0 (ENNReal.ofReal_pos.mpr hdens_pos).ne'
    · exact h0
  rw [ae_iff]
  refine measure_mono_null (t := {x : PosHalfLine | x.val ^ 2 ∈ t}) (fun x hx ↦ ht_sub hx) ?_
  have hset_meas : MeasurableSet {x : PosHalfLine | x.val ^ 2 ∈ t} :=
    ht_meas.preimage (continuous_subtype_val.pow 2).measurable
  have hcalc : besselMeasure1DSub α {x : PosHalfLine | x.val ^ 2 ∈ t} =
      ∫⁻ x : PosHalfLine, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.val ^ 2) ∂(besselMeasure1DSub α) := by
    have heq : (fun x : PosHalfLine ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.val ^ 2)) =
        ({x : PosHalfLine | x.val ^ 2 ∈ t}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x.val ^ 2 ∈ t <;> simp [hx]
    rw [heq, lintegral_indicator hset_meas, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [hcalc]
  rw [lintegral_besselMeasure1DSub_eq_setLIntegral α
    (f := fun y : ℝ ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y ^ 2))
    ((measurable_const.indicator ht_meas).comp (measurable_id.pow_const 2))]
  have hae0 : (fun x : ℝ ↦ ENNReal.ofReal (x ^ α) * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2))
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun _ ↦ 0 := by
    filter_upwards [hae_vol] with x hx; simp [hx]
  rw [lintegral_congr_ae hae0, lintegral_zero]

/-- Transfer a.e. properties from `besselMeasure1DSub α` to `gammaMeasure ((α + 1)/2) rate`
along `u ↦ ⟨√u, _⟩`. -/
theorem ae_sqrt_gammaMeasure_of_besselMeasure1DSub {α rate : ℝ} (hα : -1 < α) (hrate : 0 < rate)
    {p : PosHalfLine → Prop} (hp : ∀ᵐ x : PosHalfLine ∂(besselMeasure1DSub α), p x) :
    ∀ᵐ u ∂(gammaMeasure ((α + 1) / 2) rate),
      ∀ hu : 0 < u, p ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let t : Set PosHalfLine := toMeasurable (besselMeasure1DSub α) {x : PosHalfLine | ¬ p x}
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable (besselMeasure1DSub α) _
  have ht_sub : {x : PosHalfLine | ¬ p x} ⊆ t := subset_toMeasurable (besselMeasure1DSub α) _
  have ht_zero : besselMeasure1DSub α t = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hp
  let S : Set ℝ := Subtype.val '' t
  have hS_meas : MeasurableSet S :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr ht_meas
  have hlint0 : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (x ^ α) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    rw [← lintegral_besselMeasure1DSub_eq_setLIntegral α (measurable_const.indicator hS_meas)]
    have heq : (fun x : PosHalfLine ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x.val) =
        t.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      have hx : x.val ∈ S ↔ x ∈ t := Subtype.val_injective.mem_set_image
      by_cases hxt : x ∈ t <;> simp [hxt, hx]
    rw [heq, lintegral_indicator ht_meas, lintegral_const, one_mul, Measure.restrict_apply_univ,
      ht_zero]
  have hmeas_b : Measurable fun x : ℝ ↦
      ENNReal.ofReal (x ^ α) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const α)).mul
      (measurable_const.indicator hS_meas)
  have hae_vol : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x = 0 := by
    have h := (lintegral_eq_zero_iff hmeas_b).mp hlint0
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
    rcases mul_eq_zero.mp hx with h0 | h0
    · exact absurd h0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (mem_Ioi.mp hxpos) α)).ne'
    · exact h0
  let U : Set ℝ := Set.Ioi (0 : ℝ) ∩ (Real.sqrt ⁻¹' S)
  have hU_meas : MeasurableSet U :=
    measurableSet_Ioi.inter (hS_meas.preimage Real.continuous_sqrt.measurable)
  rw [ae_iff]
  refine measure_mono_null (t := U) ?_ ?_
  · intro u hu
    simp only [Set.mem_ofPred_eq, not_forall] at hu
    rcases hu with ⟨hu0, hnp⟩
    exact ⟨hu0, ⟨⟨Real.sqrt u, Real.sqrt_pos.mpr hu0⟩, ht_sub hnp, rfl⟩⟩
  · have hcalc : gammaMeasure r rate U =
        ∫⁻ u, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂(gammaMeasure r rate) := by
      rw [lintegral_indicator hU_meas, lintegral_const, one_mul, Measure.restrict_apply_univ]
    rw [hcalc, lintegral_gammaMeasure_sq_subst hr hrate]
    have hae0 : (fun x : ℝ ↦
        ENNReal.ofReal (2 * (rate ^ r / Real.Gamma r) * x ^ (2 * r - 1) *
          Real.exp (-(rate * x ^ 2))) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x ^ 2))
        =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fun _ ↦ 0 := by
      filter_upwards [hae_vol, ae_restrict_mem measurableSet_Ioi] with x hx hxpos
      have hx0 : 0 < x := mem_Ioi.mp hxpos
      have hxU : x ^ 2 ∈ U ↔ x ∈ S := by
        simp [U, pow_pos hx0 2, Real.sqrt_sq hx0.le]
      have hxnotS : x ∉ S := fun hmem ↦ by simp [hmem] at hx
      simp [hxU, hxnotS]
    rw [lintegral_congr_ae hae0, lintegral_zero]

private def sqrtPosHalf (u : ℝ) : PosHalfLine :=
  if hu : 0 < u then ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else ⟨1, zero_lt_one⟩

private theorem measurable_sqrtPosHalf : Measurable sqrtPosHalf := by
  have hm : Measurable fun u : ℝ ↦ (sqrtPosHalf u).val := by
    have hfun : (fun u : ℝ ↦ (sqrtPosHalf u).val) =
        fun u : ℝ ↦ if 0 < u then Real.sqrt u else 1 := by
      ext u; dsimp [sqrtPosHalf]; split_ifs <;> rfl
    rw [hfun]
    exact Measurable.ite measurableSet_Ioi Real.continuous_sqrt.measurable measurable_const
  exact hm.subtype_mk

private theorem eLpNorm_bessel_weight_fwd {α : ℝ} (hα : -1 < α)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (gammaMeasure ((α + 1) / 2) 1)) :
    eLpNorm (fun x : PosHalfLine ↦
        ((Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
          g (x.val ^ 2))
      2 (besselMeasure1DSub α) = eLpNorm g 2 (gammaMeasure ((α + 1) / 2) 1) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hαr : 2 * r - 1 = α := by dsimp [r]; ring
  set w : ℝ → ℝ := fun x ↦ Real.sqrt (2 / Real.Gamma r) * Real.exp (-x ^ 2 / 2)
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2))
  let g' : ℝ → ℂ := hg.mk g
  have hg'_meas : StronglyMeasurable g' := hg.stronglyMeasurable_mk
  have hgg' : g =ᵐ[gammaMeasure r 1] g' := hg.ae_eq_mk
  have hae_eq : (fun x : PosHalfLine ↦ (w x.val : ℂ) * g (x.val ^ 2)) =ᵐ[besselMeasure1DSub α]
      (fun x : PosHalfLine ↦ (w x.val : ℂ) * g' (x.val ^ 2)) := by
    filter_upwards [ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos hgg'] with x hx
    rw [hx]
  have hsm' : StronglyMeasurable fun x : PosHalfLine ↦ (w x.val : ℂ) * g' (x.val ^ 2) :=
    ((Complex.continuous_ofReal.comp (hw_cont.comp continuous_subtype_val)).stronglyMeasurable).mul
      (hg'_meas.comp_measurable (continuous_subtype_val.pow 2).measurable)
  rw [eLpNorm_congr_ae hae_eq, eLpNorm_congr_ae hgg',
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hsm'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg'_meas.aestronglyMeasurable]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2, one_div]
  congr 1
  have hf_meas : Measurable fun x : ℝ ↦ ‖(w x : ℂ) * g' (x ^ 2)‖ₑ ^ (2 : ℝ) :=
    (((Complex.continuous_ofReal.comp hw_cont).measurable.mul
      (hg'_meas.measurable.comp (measurable_id.pow_const 2))).eNorm).pow_const (2 : ℝ)
  rw [lintegral_besselMeasure1DSub_eq_setLIntegral α hf_meas,
    lintegral_gammaMeasure_sq_subst hr one_pos]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hw_nn : 0 ≤ w x := by dsimp [w]; positivity
  have hwx_enorm : ‖(w x : ℂ)‖ₑ = ENNReal.ofReal (w x) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw_nn]
  have hw_rpow : ENNReal.ofReal (w x) ^ (2 : ℝ) = ENNReal.ofReal (w x ^ 2) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow hw_nn]
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    hwx_enorm, hw_rpow, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le α)]
  congr 1; congr 1
  have hwsq : w x ^ 2 = (2 / Real.Gamma r) * Real.exp (-(1 * x ^ 2)) := by
    dsimp [w]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 1; congr 1; ring
  rw [hwsq, hαr, Real.one_rpow]; ring

private theorem bessel_weight_fwd_memLp {α : ℝ} (hα : -1 < α)
    {g : ℝ → ℂ} (hg : MemLp g 2 (gammaMeasure ((α + 1) / 2) 1)) :
    MemLp (fun x : PosHalfLine ↦
        ((Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
          g (x.val ^ 2))
      2 (besselMeasure1DSub α) := by
  rw [memLp_iff, eLpNorm_bessel_weight_fwd hα hg.aestronglyMeasurable]
  exact hg.eLpNorm_lt_top

private theorem bessel_weight_bwd_memLp {α : ℝ} (hα : -1 < α)
    {f : PosHalfLine → ℂ} (hf : MemLp f 2 (besselMeasure1DSub α)) :
    MemLp (fun u : ℝ ↦
        if hu : 0 < u then
          ((Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2) : ℝ) : ℂ) *
            f ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩
        else 0)
      2 (gammaMeasure ((α + 1) / 2) 1) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let f' : PosHalfLine → ℂ := hf.aestronglyMeasurable.mk f
  have hf'_meas : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[besselMeasure1DSub α] f' := hf.aestronglyMeasurable.ae_eq_mk
  let bwd (h : PosHalfLine → ℂ) (u : ℝ) : ℂ :=
    if hu : 0 < u then
      ((Real.sqrt (Real.Gamma r / 2) * Real.exp (u / 2) : ℝ) : ℂ) *
        h ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩
    else 0
  have hbwd_sm : StronglyMeasurable (bwd f') := by
    have heq : bwd f' = (Set.Ioi (0 : ℝ)).indicator (fun u ↦
        ((Real.sqrt (Real.Gamma r / 2) * Real.exp (u / 2) : ℝ) : ℂ) * f' (sqrtPosHalf u)) := by
      ext u
      by_cases hu : 0 < u
      · simp [bwd, sqrtPosHalf, hu]
      · simp [bwd, hu]
    rw [heq]
    refine StronglyMeasurable.indicator ?_ measurableSet_Ioi
    exact ((Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.div_const 2)))).stronglyMeasurable).mul
      (hf'_meas.comp_measurable measurable_sqrtPosHalf)
  have hae_bwd : bwd f =ᵐ[gammaMeasure r 1] bwd f' := by
    filter_upwards [ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα one_pos hff'] with u hu
    by_cases hu0 : 0 < u
    · simp only [bwd, dite_eq_left hu0]; rw [hu hu0]
    · simp only [bwd, dite_eq_right hu0]
  have hae_inv : (fun x : PosHalfLine ↦
      ((Real.sqrt (2 / Real.Gamma r) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
        bwd f' (x.val ^ 2)) = f' := by
    ext x
    have hx0 : 0 < x.val := mem_Ioi.mp x.prop
    have hx2 : 0 < x.val ^ 2 := pow_pos hx0 2
    have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
    simp only [bwd, dite_eq_left hx2]
    have hsub : (⟨Real.sqrt (x.val ^ 2), Real.sqrt_pos.mpr hx2⟩ : PosHalfLine) = x :=
      Subtype.ext (Real.sqrt_sq hx0.le)
    rw [hsub, ← mul_assoc, ← Complex.ofReal_mul]
    have h1 : (Real.sqrt (2 / Real.Gamma r) * Real.exp (-x.val ^ 2 / 2)) *
        (Real.sqrt (Real.Gamma r / 2) * Real.exp (x.val ^ 2 / 2)) = 1 := by
      calc (Real.sqrt (2 / Real.Gamma r) * Real.exp (-x.val ^ 2 / 2)) *
            (Real.sqrt (Real.Gamma r / 2) * Real.exp (x.val ^ 2 / 2))
          = (Real.sqrt (2 / Real.Gamma r) * Real.sqrt (Real.Gamma r / 2)) *
              (Real.exp (-x.val ^ 2 / 2) * Real.exp (x.val ^ 2 / 2)) := by ring
        _ = Real.sqrt ((2 / Real.Gamma r) * (Real.Gamma r / 2)) *
              Real.exp (-x.val ^ 2 / 2 + x.val ^ 2 / 2) := by
            rw [← Real.sqrt_mul (by positivity), ← Real.exp_add]
        _ = 1 := by field_simp [hΓpos.ne']; norm_num
    rw [h1, Complex.ofReal_one, one_mul]
  rw [memLp_iff, eLpNorm_congr_ae hae_bwd,
    ← eLpNorm_bessel_weight_fwd hα hbwd_sm.aestronglyMeasurable,
    hae_inv, ← eLpNorm_congr_ae hff']
  exact hf.eLpNorm_lt_top

/-- **Unitary equivalence** `L²(gammaMeasure ((α + 1)/2) 1) ≃ₗᵢ[ℂ] L²(besselMeasure1DSub α)`
induced by `g ↦ (x ↦ √(2 / Γ((α + 1)/2)) * exp(-x² / 2) * g(x²))`. -/
def gammaToBesselEquiv (α : ℝ) (hα : -1 < α) :
    Lp ℂ 2 (gammaMeasure ((α + 1) / 2) 1) ≃ₗᵢ[ℂ] Lp ℂ 2 (besselMeasure1DSub α) :=
  { toFun := fun g ↦ (bessel_weight_fwd_memLp hα (Lp.memLp g)).toLp _
    invFun := fun f ↦ (bessel_weight_bwd_memLp hα (Lp.memLp f)).toLp _
    map_add' := fun g₁ g₂ ↦ by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp (g₁ + g₂))),
        Lp.coeFn_add ((bessel_weight_fwd_memLp hα (Lp.memLp g₁)).toLp _)
          ((bessel_weight_fwd_memLp hα (Lp.memLp g₂)).toLp _),
        MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g₁)),
        MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g₂)),
        ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos (Lp.coeFn_add g₁ g₂)]
        with x h1 h2 h3 h4 h5
      simp only [Pi.add_apply] at h2 h5
      rw [h1, h2, h3, h4, h5, mul_add]
    map_smul' := fun c g ↦ by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp (c • g))),
        Lp.coeFn_smul c ((bessel_weight_fwd_memLp hα (Lp.memLp g)).toLp _),
        MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g)),
        ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos (Lp.coeFn_smul c g)]
        with x h1 h2 h3 h4
      simp only [Pi.smul_apply, smul_eq_mul] at h2 h4
      simp only [RingHom.id_apply]
      rw [h1, h2, h3, h4]; ring
    left_inv := fun g ↦ by
      have hr : (0 : ℝ) < (α + 1) / 2 := by linarith
      have hΓpos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos hr
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_bwd_memLp hα (Lp.memLp _)),
        ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα one_pos
          (MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g))),
        TauCeti.Probability.ae_pos_gammaMeasure ((α + 1) / 2) 1] with u h1 h2 hu0
      rw [h1, dite_eq_left hu0, h2 hu0, Real.sq_sqrt hu0.le, ← mul_assoc, ← Complex.ofReal_mul]
      have hinv : (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2)) *
          (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-u / 2)) = 1 := by
        calc (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2)) *
              (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-u / 2))
            = (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) *
                Real.sqrt (2 / Real.Gamma ((α + 1) / 2))) *
                (Real.exp (u / 2) * Real.exp (-u / 2)) := by ring
          _ = Real.sqrt ((Real.Gamma ((α + 1) / 2) / 2) * (2 / Real.Gamma ((α + 1) / 2))) *
                Real.exp (u / 2 + -u / 2) := by
              rw [← Real.sqrt_mul (by positivity), ← Real.exp_add]
          _ = 1 := by field_simp [hΓpos.ne']; norm_num
      rw [hinv, Complex.ofReal_one, one_mul]
    right_inv := fun f ↦ by
      have hr : (0 : ℝ) < (α + 1) / 2 := by linarith
      have hΓpos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos hr
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp _)),
        ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos
          (MemLp.coeFn_toLp (bessel_weight_bwd_memLp hα (Lp.memLp f)))] with x h1 h2
      have hx0 : 0 < x.val := mem_Ioi.mp x.prop
      have hx2 : 0 < x.val ^ 2 := pow_pos hx0 2
      rw [h1, h2, dite_eq_left hx2]
      have hsub : (⟨Real.sqrt (x.val ^ 2), Real.sqrt_pos.mpr hx2⟩ : PosHalfLine) = x :=
        Subtype.ext (Real.sqrt_sq hx0.le)
      rw [hsub, ← mul_assoc, ← Complex.ofReal_mul]
      have hinv : (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2)) *
          (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (x.val ^ 2 / 2)) = 1 := by
        calc (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2)) *
              (Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (x.val ^ 2 / 2))
            = (Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) *
                Real.sqrt (Real.Gamma ((α + 1) / 2) / 2)) *
                (Real.exp (-x.val ^ 2 / 2) * Real.exp (x.val ^ 2 / 2)) := by ring
          _ = Real.sqrt ((2 / Real.Gamma ((α + 1) / 2)) * (Real.Gamma ((α + 1) / 2) / 2)) *
                Real.exp (-x.val ^ 2 / 2 + x.val ^ 2 / 2) := by
              rw [← Real.sqrt_mul (by positivity), ← Real.exp_add]
          _ = 1 := by field_simp [hΓpos.ne']; norm_num
      rw [hinv, Complex.ofReal_one, one_mul]
    norm_map' := fun g ↦ by
      change ‖(bessel_weight_fwd_memLp hα (Lp.memLp g)).toLp _‖ = ‖g‖
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g))),
        eLpNorm_bessel_weight_fwd hα (Lp.aestronglyMeasurable g)] }

/-- Element-level formula for `gammaToBesselEquiv`. -/
theorem coeFn_gammaToBesselEquiv {α : ℝ} (hα : -1 < α)
    (g : Lp ℂ 2 (gammaMeasure ((α + 1) / 2) 1)) :
    ⇑(gammaToBesselEquiv α hα g) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦
        ((Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) * Real.exp (-x.val ^ 2 / 2) : ℝ) : ℂ) *
          g (x.val ^ 2) :=
  MemLp.coeFn_toLp (bessel_weight_fwd_memLp hα (Lp.memLp g))

/-- Element-level formula for `(gammaToBesselEquiv α hα).symm`. -/
theorem coeFn_gammaToBesselEquiv_symm {α : ℝ} (hα : -1 < α)
    (f : Lp ℂ 2 (besselMeasure1DSub α)) :
    ⇑((gammaToBesselEquiv α hα).symm f) =ᵐ[gammaMeasure ((α + 1) / 2) 1]
      fun u : ℝ ↦
        if hu : 0 < u then
          ((Real.sqrt (Real.Gamma ((α + 1) / 2) / 2) * Real.exp (u / 2) : ℝ) : ℂ) *
            f ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩
        else 0 :=
  MemLp.coeFn_toLp (bessel_weight_bwd_memLp hα (Lp.memLp f))

/-- Complete orthonormal Hilbert basis of `Lp ℂ 2 (besselMeasure1DSub α)` formed by the
normalized 1D Laguerre–Bessel functions `ℓ_n^{(α)}`. -/
def laguerreBesselBasis (α : ℝ) (hα : -1 < α) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (besselMeasure1DSub α)) :=
  (Polynomial.laguerreHilbertBasis ℂ (by linarith : (0 : ℝ) < (α + 1) / 2) one_pos).mapₗᵢ
    (gammaToBesselEquiv α hα)

/-- Element-level characterization of `laguerreBesselBasis α hα n`: it is represented a.e. by
`x ↦ (laguerreBesselFun α n x.val : ℂ)`. -/
theorem coeFn_laguerreBesselBasis {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ⇑(laguerreBesselBasis α hα n) =ᵐ[besselMeasure1DSub α]
      fun x : PosHalfLine ↦ (laguerreBesselFun α n x.val : ℂ) := by
  have hr : (0 : ℝ) < (α + 1) / 2 := by linarith
  have hmap : laguerreBesselBasis α hα n =
      gammaToBesselEquiv α hα (Polynomial.laguerreHilbertBasis ℂ hr one_pos n) := by
    simp [laguerreBesselBasis]
  rw [hmap]
  filter_upwards [coeFn_gammaToBesselEquiv hα (Polynomial.laguerreHilbertBasis ℂ hr one_pos n),
    ae_sq_besselMeasure1DSub_of_gammaMeasure hα one_pos
      (Polynomial.coeFn_laguerreHilbertBasis ℂ hr one_pos n)] with x hx1 hx2
  rw [hx1, hx2, laguerreBesselFun_def, Complex.coe_algebraMap]
  simp only [Complex.ofReal_mul]
  ring

/-- `MemLp` of `laguerreBesselFun α n` in `Lp ℂ 2 (besselMeasure1DSub α)`. -/
theorem memLp_laguerreBesselFun {α : ℝ} (hα : -1 < α) (n : ℕ) :
    MemLp (fun x : PosHalfLine ↦ (laguerreBesselFun α n x.val : ℂ)) 2 (besselMeasure1DSub α) :=
  (Lp.memLp (laguerreBesselBasis α hα n)).ae_eq (coeFn_laguerreBesselBasis hα n)

/-! ### 3. `N`-Dimensional Product Laguerre–Bessel Basis -/

/-- Multidimensional product Laguerre–Bessel function `∏_{j=1}^N ℓ_{n_j}^{(α_j)}(x_j)`. -/
@[expose] def laguerreBesselFunPi {N : ℕ} (α : Fin N → ℝ) (n : Fin N → ℕ) (x : PosOrthant N) : ℝ :=
  ∏ j : Fin N, laguerreBesselFun (α j) (n j) (x.val j)

/-- Definitional unfolding of `laguerreBesselFunPi`. -/
theorem laguerreBesselFunPi_def {N : ℕ} (α : Fin N → ℝ) (n : Fin N → ℕ) (x : PosOrthant N) :
    laguerreBesselFunPi α n x = ∏ j : Fin N, laguerreBesselFun (α j) (n j) (x.val j) := rfl

/-- In dimension `0`, the empty product `laguerreBesselFunPi` equals `1`. -/
@[simp] theorem laguerreBesselFunPi_zero_dim (α : Fin 0 → ℝ) (n : Fin 0 → ℕ)
    (x : PosOrthant 0) : laguerreBesselFunPi α n x = 1 := by
  rw [laguerreBesselFunPi_def, Finset.univ_eq_empty, Finset.prod_empty]

/-- Measurability of `laguerreBesselFunPi α n`. -/
@[fun_prop] theorem measurable_laguerreBesselFunPi {N : ℕ} (α : Fin N → ℝ) (n : Fin N → ℕ) :
    Measurable (laguerreBesselFunPi α n) := by
  have heq : laguerreBesselFunPi α n =
      fun x : PosOrthant N ↦ ∏ j : Fin N, laguerreBesselFun (α j) (n j) (x.val j) :=
    funext fun x ↦ laguerreBesselFunPi_def α n x
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_laguerreBesselFun (α j) (n j)).comp
      ((EuclideanSpace.proj j).continuous.comp continuous_subtype_val).measurable

private theorem measurePreserving_posOrthant {N : ℕ} (α : Fin N → ℝ) :
    MeasurePreserving (posOrthantMeasurableEquiv N)
      (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) (besselMeasure α) :=
  ⟨(posOrthantMeasurableEquiv N).measurable, by rw [besselMeasure_def]⟩

/-- Unitary equivalence between `L²` of the product measure `Measure.pi (besselMeasure1DSub ∘ α)`
and `L²(besselMeasure α)` via `posOrthantMeasurableEquiv N`. -/
def besselPiEquiv {N : ℕ} (α : Fin N → ℝ) :
    Lp ℂ 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (besselMeasure α) :=
  let e := posOrthantMeasurableEquiv N
  let hmp := measurePreserving_posOrthant α
  let hmps := hmp.symm e
  let fwd := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ e.symm hmps
  let bwd := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ e hmp
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun g ↦ by
      apply Lp.ext
      have h1 : (bwd (fwd g) : (Fin N → PosHalfLine) → ℂ) =ᵐ[
          Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)] (fwd g) ∘ e :=
        Lp.coeFn_compMeasurePreserving (fwd g) hmp
      have h2 : (fwd g : PosOrthant N → ℂ) =ᵐ[besselMeasure α] g ∘ e.symm :=
        Lp.coeFn_compMeasurePreserving g hmps
      filter_upwards [h1, hmp.quasiMeasurePreserving.ae h2] with x hx1 hx2
      change (bwd (fwd g) : (Fin N → PosHalfLine) → ℂ) x = g x
      rw [hx1]
      exact hx2.trans (by simp [e])
    right_inv := fun f ↦ by
      apply Lp.ext
      have h1 : (fwd (bwd f) : PosOrthant N → ℂ) =ᵐ[besselMeasure α] (bwd f) ∘ e.symm :=
        Lp.coeFn_compMeasurePreserving (bwd f) hmps
      have h2 : (bwd f : (Fin N → PosHalfLine) → ℂ) =ᵐ[
          Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)] f ∘ e :=
        Lp.coeFn_compMeasurePreserving f hmp
      filter_upwards [h1, hmps.quasiMeasurePreserving.ae h2] with x hx1 hx2
      change (fwd (bwd f) : PosOrthant N → ℂ) x = f x
      rw [hx1]
      exact hx2.trans (by simp [e])
    norm_map' := fwd.norm_map }

/-- Element-level formula for `besselPiEquiv`. -/
theorem coeFn_besselPiEquiv {N : ℕ} (α : Fin N → ℝ)
    (g : Lp ℂ 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))) :
    ⇑(besselPiEquiv α g) =ᵐ[besselMeasure α] fun x : PosOrthant N ↦
      g ((posOrthantMeasurableEquiv N).symm x) :=
  Lp.coeFn_compMeasurePreserving g
    ((measurePreserving_posOrthant α).symm (posOrthantMeasurableEquiv N))

private theorem memLp_prod_laguerreBessel {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) :
    MemLp (fun x : Fin N → PosHalfLine ↦
        ∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ))
      2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  have hsm : StronglyMeasurable fun x : Fin N → PosHalfLine ↦
      ∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ) := by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).stronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_laguerreBesselFun (α j) (n j)).comp continuous_subtype_val.measurable)).comp
      (measurable_pi_apply j)
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  have hprod : (fun x : Fin N → PosHalfLine ↦
      ‖∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ)‖ ^ 2) =
      fun x : Fin N → PosHalfLine ↦
        ∏ j : Fin N, ‖(laguerreBesselFun (α j) (n j) (x j).val : ℂ)‖ ^ 2 := by
    ext x; rw [norm_prod, Finset.prod_pow]
  rw [hprod]
  exact Integrable.fin_nat_prod (E := fun _ : Fin N ↦ PosHalfLine)
    (μ := fun j : Fin N ↦ besselMeasure1DSub (α j))
    (f := fun j x ↦ ‖(laguerreBesselFun (α j) (n j) x.val : ℂ)‖ ^ 2) fun j ↦ by
      have hj := memLp_laguerreBesselFun (hα j) (n j)
      exact (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj

private theorem orthogonal_laguerreBessel_pi_ae_zero :
    ∀ {N : ℕ} {α : Fin N → ℝ}, (∀ j, -1 < α j) →
      ∀ {f : (Fin N → PosHalfLine) → ℂ},
      MemLp f 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) →
      (∀ n : Fin N → ℕ,
        ∫ x, (∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ)) * f x
          ∂(Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) = 0) →
      f =ᵐ[Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)] 0 := by
  intro N
  induction N with
  | zero =>
    intro α _ f _ horth
    have h0 := horth Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h0
    have hconst : f = fun _ ↦ f Fin.elim0 := funext fun x ↦ by
      congr 1; exact Subsingleton.elim x Fin.elim0
    rw [hconst, integral_const, measureReal_def, Measure.pi_empty_univ] at h0
    simp only [ENNReal.toReal_one, one_smul] at h0
    exact Filter.Eventually.of_forall fun x ↦ by rw [hconst, h0]; rfl
  | succ N ih =>
    intro α hα f hf horth
    have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
      sigmaFinite_besselMeasure1DSub (hα j)
    set μ₀ : Measure PosHalfLine := besselMeasure1DSub (α 0)
    set μ' : Measure (Fin N → PosHalfLine) :=
      Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j.succ)
    set μAll : Measure (Fin (N + 1) → PosHalfLine) :=
      Measure.pi fun j : Fin (N + 1) ↦ besselMeasure1DSub (α j)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ PosHalfLine) 0
    have he : MeasurePreserving e μAll (μ₀.prod μ') :=
      measurePreserving_piFinSuccAbove (fun j : Fin (N + 1) ↦ besselMeasure1DSub (α j)) 0
    have hes : MeasurePreserving e.symm (μ₀.prod μ') μAll := he.symm e
    let g : PosHalfLine × (Fin N → PosHalfLine) → ℂ := f ∘ e.symm
    have hg : MemLp g 2 (μ₀.prod μ') := hf.comp_measurePreserving hes
    let g' : PosHalfLine × (Fin N → PosHalfLine) → ℂ := hg.aestronglyMeasurable.mk g
    have hg'_sm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
    have hgg' : g =ᵐ[μ₀.prod μ'] g' := hg.aestronglyMeasurable.ae_eq_mk
    have hg'_mem : MemLp g' 2 (μ₀.prod μ') := hg.ae_eq hgg'
    have hg'_lint : ∫⁻ x₀, (∫⁻ y, ‖g' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') ∂μ₀ < ∞ := by
      have hm : Measurable fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ ‖g' p‖ₑ ^ (2 : ℝ) :=
        hg'_sm.measurable.eNorm.pow_const (2 : ℝ)
      rw [← lintegral_prod _ hm.aemeasurable]
      have hlt := hg'_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hg'_sm.aestronglyMeasurable] at hlt
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp only [h2, one_div] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).mp hlt
    have hae_slice_lt : ∀ᵐ x₀ ∂μ₀, ∫⁻ y, ‖g' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ' < ∞ :=
      ae_lt_top (hg'_sm.measurable.eNorm.pow_const (2 : ℝ)).lintegral_prod_right' hg'_lint.ne
    have hslice_zero (n' : Fin N → ℕ) :
        ∀ᵐ x₀ ∂μ₀, ∫ y, (∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)) *
          g' (x₀, y) ∂μ' = 0 := by
      let ψ : (Fin N → PosHalfLine) → ℂ := fun y ↦
        ∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)
      have hψ_mem : MemLp ψ 2 μ' := memLp_prod_laguerreBessel (fun j ↦ hα j.succ) n'
      have hψ_meas : Measurable ψ := Finset.measurable_prod Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_laguerreBesselFun (α j.succ) (n' j)).comp
            continuous_subtype_val.measurable)).comp (measurable_pi_apply j)
      have hψ_lint_lt : ∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ' < ∞ := by
        have hlt := hψ_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hψ_meas.aestronglyMeasurable] at hlt
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        simp only [h2, one_div] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).mp hlt
      let H : PosHalfLine → ℂ := fun x₀ ↦ ∫ y, ψ y * g' (x₀, y) ∂μ'
      have hH_sm : StronglyMeasurable H :=
        ((hψ_meas.comp measurable_snd).stronglyMeasurable.mul hg'_sm).integral_prod_right'
      have hH_mem : MemLp H 2 μ₀ := by
        rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hH_sm.aestronglyMeasurable]
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        simp only [h2, one_div]
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
        have hle (x₀ : PosHalfLine) : ‖H x₀‖ₑ ^ (2 : ℝ) ≤
            (∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ') * (∫⁻ y, ‖g' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') := by
          have h1 : ‖H x₀‖ₑ ≤ ∫⁻ y, ‖ψ y‖ₑ * ‖g' (x₀, y)‖ₑ ∂μ' :=
            (eNorm_integral_le_lintegral_eNorm _).trans_eq (by
              refine lintegral_congr fun y ↦ eNorm_mul (ψ y) (g' (x₀, y)))
          have hg'_slice : AEMeasurable (fun y : Fin N → PosHalfLine ↦ ‖g' (x₀, y)‖ₑ) μ' :=
            (hg'_sm.measurable.comp (measurable_prodMk_left (x := x₀))).eNorm.aemeasurable
          have h2h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ' Real.HolderConjugate.two_two
            hψ_meas.eNorm.aemeasurable hg'_slice
          have h3 := ENNReal.rpow_le_rpow (h1.trans h2h) (by positivity : (0 : ℝ) ≤ 2)
          calc ‖H x₀‖ₑ ^ (2 : ℝ)
              ≤ ((∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ') ^ (1 / 2 : ℝ) *
                  (∫⁻ y, ‖g' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := h3
            _ = (∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ') * (∫⁻ y, ‖g' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  ← ENNReal.rpow_mul]
                norm_num
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono hle) ?_)
        rw [lintegral_const_mul _ (hg'_sm.measurable.eNorm.pow_const (2 : ℝ)).lintegral_prod_right']
        exact ENNReal.mul_lt_top hψ_lint_lt hg'_lint
      let HLp : Lp ℂ 2 μ₀ := hH_mem.toLp H
      have hbasis_zero (n₀ : ℕ) : ⟪laguerreBesselBasis (α 0) (hα 0) n₀, HLp⟫ = 0 := by
        rw [L2.inner_def]
        have heq1 : ∫ x₀, ⟪(laguerreBesselBasis (α 0) (hα 0) n₀) x₀, HLp x₀⟫ ∂μ₀ =
            ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * H x₀ ∂μ₀ := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_laguerreBesselBasis (hα 0) n₀, hH_mem.coeFn_toLp] with x₀ hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
        rw [heq1]
        let Φ : PosHalfLine × (Fin N → PosHalfLine) → ℂ := fun p ↦
          (laguerreBesselFun (α 0) n₀ p.1.val : ℂ) * ψ p.2
        let m : Fin (N + 1) → ℕ := Fin.cons n₀ n'
        have hΦ_mem : MemLp Φ 2 (μ₀.prod μ') := by
          have h1 := memLp_prod_laguerreBessel hα m
          have h2 := h1.comp_measurePreserving hes
          refine h2.ae_eq (Filter.Eventually.of_forall fun p ↦ ?_)
          simp [Φ, ψ, m, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ]
        have hint : Integrable (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ Φ p * g' p)
            (μ₀.prod μ') := hΦ_mem.integrable_mul hg'_mem
        have hfub : ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * H x₀ ∂μ₀ =
            ∫ p, Φ p * g' p ∂(μ₀.prod μ') := by
          rw [integral_prod _ hint]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
          dsimp [H, Φ]
          rw [← integral_const_mul]
          congr 1; ext y; ring
        rw [hfub]
        have hcongr : ∫ p, Φ p * g' p ∂(μ₀.prod μ') = ∫ p, Φ p * g p ∂(μ₀.prod μ') := by
          refine integral_congr_ae ?_
          filter_upwards [hgg'] with p hp; rw [hp]
        rw [hcongr]
        have hback := hes.integral_comp' (g := fun x : Fin (N + 1) → PosHalfLine ↦
          (∏ j : Fin (N + 1), (laguerreBesselFun (α j) (m j) (x j).val : ℂ)) * f x)
        have hpt : (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ Φ p * g p) =
            fun p ↦ (∏ j : Fin (N + 1),
              (laguerreBesselFun (α j) (m j) ((e.symm p) j).val : ℂ)) * f (e.symm p) := by
          ext p
          simp [Φ, ψ, m, g, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ]
        rw [hpt, hback, horth m]
      have hHLp0 : HLp = 0 := by
        have hrepr : (laguerreBesselBasis (α 0) (hα 0)).repr HLp = 0 := by
          ext n₀; rw [HilbertBasis.repr_apply_apply, hbasis_zero n₀]; rfl
        exact (laguerreBesselBasis (α 0) (hα 0)).repr.injective (by simp [hrepr])
      filter_upwards [hH_mem.coeFn_toLp, hHLp0 ▸ Lp.coeFn_zero ℂ 2 μ₀] with x₀ hx1 hx2
      simpa only [Pi.zero_apply] using hx1.symm.trans hx2
    have hae_all : ∀ᵐ x₀ ∂μ₀, ∀ n' : Fin N → ℕ,
        ∫ y, (∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)) *
          g' (x₀, y) ∂μ' = 0 := ae_all_iff.mpr hslice_zero
    have hae_slice_zero : ∀ᵐ x₀ ∂μ₀, ∫⁻ y, ‖g' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ' = 0 := by
      filter_upwards [hae_slice_lt, hae_all] with x₀ hlt h0
      have hslice_sm : StronglyMeasurable (fun y : Fin N → PosHalfLine ↦ g' (x₀, y)) :=
        hg'_sm.comp_measurable (measurable_prodMk_left (x := x₀))
      have hmem : MemLp (fun y ↦ g' (x₀, y)) 2 μ' := by
        rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hslice_sm.aestronglyMeasurable]
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        simp only [h2, one_div]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
      have hzero := ih (fun j ↦ hα j.succ) hmem h0
      have hcongr : (fun y ↦ ‖g' (x₀, y)‖ₑ ^ (2 : ℝ)) =ᵐ[μ'] fun _ ↦ 0 := by
        filter_upwards [hzero] with y hy; simp [hy]
      rw [lintegral_congr_ae hcongr, lintegral_zero]
    have hprod_zero : ∫⁻ p, ‖g' p‖ₑ ^ (2 : ℝ) ∂(μ₀.prod μ') = 0 := by
      rw [lintegral_prod _ (hg'_sm.measurable.eNorm.pow_const (2 : ℝ)).aemeasurable,
        lintegral_congr_ae hae_slice_zero, lintegral_zero]
    have hg'_zero : g' =ᵐ[μ₀.prod μ'] 0 := by
      have hz := (lintegral_eq_zero_iff (hg'_sm.measurable.eNorm.pow_const (2 : ℝ))).mp hprod_zero
      filter_upwards [hz] with p hp
      have h0 : ‖g' p‖ₑ = 0 := by
        by_contra hne
        have hpos := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne) (eNorm_lt_top.ne) (p := (2 : ℝ))
        exact hpos.ne' hp
      simpa using h0
    have hg_zero : g =ᵐ[μ₀.prod μ'] 0 := hgg'.trans hg'_zero
    have hf_ae := he.quasiMeasurePreserving.ae hg_zero
    filter_upwards [hf_ae] with x hx
    simpa [g, Function.comp_def, e.symm_apply_apply] using hx

private def laguerreBesselVecPi {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, -1 < α j) (n : Fin N → ℕ) :
    Lp ℂ 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) :=
  (memLp_prod_laguerreBessel hα n).toLp _

private theorem orthonormal_laguerreBesselVecPi {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, -1 < α j) :
    Orthonormal ℂ (laguerreBesselVecPi α hα) := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have h1 : ∫ x, ⟪(laguerreBesselVecPi α hα m) x, (laguerreBesselVecPi α hα n) x⟫
      ∂(Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) =
      ∫ x, ∏ j : Fin N, ((laguerreBesselFun (α j) (m j) (x j).val : ℂ) *
        (laguerreBesselFun (α j) (n j) (x j).val : ℂ))
      ∂(Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_prod_laguerreBessel hα m),
      MemLp.coeFn_toLp (memLp_prod_laguerreBessel hα n)] with x hxm hxn
    change ⟪((memLp_prod_laguerreBessel hα m).toLp _) x,
      ((memLp_prod_laguerreBessel hα n).toLp _) x⟫ = _
    rw [hxm, hxn, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.conj_ofReal, mul_comm]
  rw [h1, integral_fin_nat_prod_eq_prod (E := fun _ : Fin N ↦ PosHalfLine)
    (μ := fun j : Fin N ↦ besselMeasure1DSub (α j))
    (fun j xj ↦ (laguerreBesselFun (α j) (m j) xj.val : ℂ) *
      (laguerreBesselFun (α j) (n j) xj.val : ℂ))]
  have hcoord (j : Fin N) :
      ∫ xj : PosHalfLine, (laguerreBesselFun (α j) (m j) xj.val : ℂ) *
          (laguerreBesselFun (α j) (n j) xj.val : ℂ) ∂(besselMeasure1DSub (α j)) =
        if m j = n j then (1 : ℂ) else 0 := by
    have ho := orthonormal_iff_ite.mp (laguerreBesselBasis (α j) (hα j)).orthonormal (m j) (n j)
    rw [L2.inner_def] at ho
    rw [← ho]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_laguerreBesselBasis (hα j) (m j),
      coeFn_laguerreBesselBasis (hα j) (n j)] with xj h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  simp_rw [hcoord]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [ite_eq_right hmn]
    have ⟨j, hj⟩ : ∃ j, m j ≠ n j := Function.ne_iff.mp hmn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem orthogonal_span_laguerreBesselVecPi {N : ℕ} (α : Fin N → ℝ)
    (hα : ∀ j, -1 < α j) :
    (Submodule.span ℂ (Set.range (laguerreBesselVecPi α hα)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  refine (orthogonal_laguerreBessel_pi_ae_zero hα (Lp.memLp f) fun n ↦ ?_).trans
    (Lp.coeFn_zero ℂ 2 _).symm
  have h0 : ⟪laguerreBesselVecPi α hα n, f⟫ = 0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self (f := laguerreBesselVecPi α hα) n)) hf
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_prod_laguerreBessel hα n)] with x hx
  change _ = ⟪((memLp_prod_laguerreBessel hα n).toLp _) x, f x⟫
  rw [hx, RCLike.inner_apply, map_prod]
  simp only [Complex.conj_ofReal, mul_comm]

private def laguerreBesselBasisPiRaw {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, -1 < α j) :
    HilbertBasis (Fin N → ℕ) ℂ
      (Lp ℂ 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_laguerreBesselVecPi α hα)
    (orthogonal_span_laguerreBesselVecPi α hα)

private theorem coeFn_laguerreBesselBasisPiRaw {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) :
    ⇑(laguerreBesselBasisPiRaw α hα n) =ᵐ[Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)]
      fun y : Fin N → PosHalfLine ↦ ∏ j : Fin N, (laguerreBesselFun (α j) (n j) (y j).val : ℂ) := by
  have hcoe : laguerreBesselBasisPiRaw α hα n = laguerreBesselVecPi α hα n :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_laguerreBesselVecPi α hα)
      (orthogonal_span_laguerreBesselVecPi α hα)) n
  rw [hcoe]
  exact MemLp.coeFn_toLp (memLp_prod_laguerreBessel hα n)

/-- Complete orthonormal Hilbert basis of `Lp ℂ 2 (besselMeasure α)` indexed by `Fin N → ℕ`
consisting of the product Laguerre–Bessel functions `∏_j ℓ_{n_j}^{(α_j)}(x_j)`. -/
def laguerreBesselBasisPi {N : ℕ} (α : Fin N → ℝ) (hα : ∀ j, -1 < α j) :
    HilbertBasis (Fin N → ℕ) ℂ (Lp ℂ 2 (besselMeasure α)) :=
  (laguerreBesselBasisPiRaw α hα).mapₗᵢ (besselPiEquiv α)

/-- Element-level characterization of `laguerreBesselBasisPi α hα n`: it is represented a.e. by
`x ↦ (laguerreBesselFunPi α n x : ℂ)`. -/
theorem coeFn_laguerreBesselBasisPi {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) :
    ⇑(laguerreBesselBasisPi α hα n) =ᵐ[besselMeasure α]
      fun x : PosOrthant N ↦ (laguerreBesselFunPi α n x : ℂ) := by
  let e := posOrthantMeasurableEquiv N
  have hmps := (measurePreserving_posOrthant α).symm e
  have hmap : laguerreBesselBasisPi α hα n =
      besselPiEquiv α (laguerreBesselBasisPiRaw α hα n) := by
    simp [laguerreBesselBasisPi]
  rw [hmap]
  filter_upwards [coeFn_besselPiEquiv α (laguerreBesselBasisPiRaw α hα n),
    hmps.quasiMeasurePreserving.ae (coeFn_laguerreBesselBasisPiRaw hα n)] with x hx1 hx2
  rw [hx1, hx2, laguerreBesselFunPi_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [posOrthantMeasurableEquiv_symm_apply_val]

end MeasureTheory
