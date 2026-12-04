/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Sobolev Spaces $W^{s,p}(\mathbb{T})$ on the Circle

Fractional Gagliardo--Sobolev Banach spaces $W^{s,p}(\mathbb{T}; F)$ on `AddCircle (2 * Real.pi)`
with Lebesgue volume (`2 * Real.pi`) and chordal kernel distance.

## Main declarations
* `Complex.circleChordDist`: chordal distance, sine formula, bilipschitz arc-norm bounds.
* `Complex.gagliardoCircleESeminorm`, `Complex.gagliardoCircleSeminorm`: Gagliardo seminorms,
  Minkowski inequality, difference/interval integrals, component, Lipschitz, and Fatou bounds.
* `Complex.CircleFracSobolev`: Banach space `W^{s,p}(\mathbb{T}; F)` (`1 ≤ p < ∞`), `const`,
  `toCircleChar`, `toLpCLM`, `toLpCLMComplex`, `mapCLM`, `reCLM`, `imCLM`, `ofRealCLM`.
* `Complex.CircleFracSobolev.surjective_inclusionInDoubleDual`,
  `Complex.CircleFracSobolev.exists_subseq_tendsto_toWeakSpace`,
  `Complex.CircleFracSobolev.mem_of_bdd_tendsto_Lp`: reflexivity (`1 < p < ∞`), weak compactness.
* `Complex.circleMean`, `Complex.circlePoincareConst`, `Complex.eLpNorm_sub_circleMean_le`,
  `Complex.CircleFracSobolev.norm_toLp_sub_circleMean_le`: fractional Poincaré inequality.
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Chord distance on `AddCircle (2 * Real.pi)` -/

section ChordDist

/-- Chordal Euclidean distance on `AddCircle (2 * Real.pi)` embedded into `Circle`. -/
def circleChordDist (ξ σ : AddCircle (2 * Real.pi)) : ℝ :=
  ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖
theorem circleChordDist_def (ξ σ : AddCircle (2 * Real.pi)) :
    circleChordDist ξ σ = ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ := rfl
theorem circleChordDist_nonneg (ξ σ : AddCircle (2 * Real.pi)) : 0 ≤ circleChordDist ξ σ :=
  norm_nonneg _
theorem circleChordDist_symm (ξ σ : AddCircle (2 * Real.pi)) :
    circleChordDist ξ σ = circleChordDist σ ξ := norm_sub_rev _ _
@[simp, grind =] theorem circleChordDist_self (ξ : AddCircle (2 * Real.pi)) :
    circleChordDist ξ ξ = 0 := by simp [circleChordDist_def]
@[simp, grind =] theorem circleChordDist_translate (ξ σ θ : AddCircle (2 * Real.pi)) :
    circleChordDist (ξ + θ) (σ + θ) = circleChordDist ξ σ := by
  rw [circleChordDist_def, circleChordDist_def, AddCircle.toCircle_add, AddCircle.toCircle_add,
    Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
/-- The chordal distance on the unit circle is at most `2`. -/
theorem circleChordDist_le_two (ξ σ : AddCircle (2 * Real.pi)) : circleChordDist ξ σ ≤ 2 :=
  (norm_sub_le _ _).trans (by simp only [Circle.norm_coe]; norm_num)
@[simp, grind =] theorem circleChordDist_eq_zero_iff (ξ σ : AddCircle (2 * Real.pi)) :
    circleChordDist ξ σ = 0 ↔ ξ = σ := by
  rw [circleChordDist_def, norm_sub_eq_zero_iff, Circle.coe_inj,
    (AddCircle.injective_toCircle Real.two_pi_pos.ne').eq_iff]
private lemma circleChordDist_sub_zero (ξ σ : AddCircle (2 * Real.pi)) :
    circleChordDist ξ σ = circleChordDist (ξ - σ) 0 := by
  have h := circleChordDist_translate (ξ - σ) 0 σ; rwa [sub_add_cancel, zero_add] at h

/-- Exact chord-sine identity `circleChordDist x y = 2 * |Real.sin ((x - y) / 2)|`. -/
theorem circleChordDist_eq_two_mul_abs_sin (x y : ℝ) :
    circleChordDist (x : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi)) =
      2 * |Real.sin ((x - y) / 2)| := by
  rw [circleChordDist_sub_zero, ← AddCircle.coe_sub, circleChordDist_def,
    AddCircle.toCircle_zero, Circle.coe_one, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, mul_comm ((x - y : ℝ) : ℂ) I,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat, Real.norm_eq_abs]

private lemma norm_sub_eq_abs_equivIoc (ξ σ : AddCircle (2 * Real.pi)) :
    ∃ t : ℝ, t ∈ Ioc (-Real.pi) Real.pi ∧ (t : AddCircle (2 * Real.pi)) = ξ - σ ∧
      ‖ξ - σ‖ = |t| := by
  let x := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (ξ - σ)
  have hx : (x : ℝ) ∈ Ioc (-Real.pi) Real.pi := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using x.2
  have hcoe : ((x : ℝ) : AddCircle (2 * Real.pi)) = ξ - σ := AddCircle.coe_equivIoc
  have habs : |(x : ℝ)| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]
    exact abs_le.mpr ⟨hx.1.le, hx.2⟩
  exact ⟨x, hx, hcoe, by
    rw [← hcoe, (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs]⟩

/-- Lower bilipschitz bound `(2 / π) * ‖ξ - σ‖ ≤ circleChordDist ξ σ`. -/
theorem two_div_pi_mul_norm_sub_le_circleChordDist (ξ σ : AddCircle (2 * Real.pi)) :
    2 / Real.pi * ‖ξ - σ‖ ≤ circleChordDist ξ σ := by
  obtain ⟨t, ht, hcoe, hnorm⟩ := norm_sub_eq_abs_equivIoc ξ σ
  rw [hnorm, circleChordDist_sub_zero, ← hcoe, ← AddCircle.coe_zero,
    circleChordDist_eq_two_mul_abs_sin, sub_zero]
  have habs : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.le, ht.2⟩
  have hsin := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith)
  have hnn : 0 ≤ Real.sin (|t| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_eq : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hnn ⊢; exact (abs_of_nonneg hnn).symm
    · rw [← abs_neg (Real.sin (t / 2)), ← Real.sin_neg, ← neg_div, ← abs_of_nonpos ht0,
        abs_of_nonneg hnn]
  rw [hsin_eq] at hsin; linarith

/-- Upper bilipschitz bound `circleChordDist ξ σ ≤ ‖ξ - σ‖`. -/
theorem circleChordDist_le_norm_sub (ξ σ : AddCircle (2 * Real.pi)) :
    circleChordDist ξ σ ≤ ‖ξ - σ‖ := by
  obtain ⟨t, _, hcoe, hnorm⟩ := norm_sub_eq_abs_equivIoc ξ σ
  rw [hnorm, circleChordDist_sub_zero, ← hcoe, ← AddCircle.coe_zero,
    circleChordDist_eq_two_mul_abs_sin, sub_zero]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq
    (by rw [abs_div, Nat.abs_ofNat]; ring)

end ChordDist

/-! ### Gagliardo energy and real seminorm on `AddCircle (2 * Real.pi)` -/

section Seminorms

private lemma measure_singleton_addCircle (x : AddCircle (2 * Real.pi)) :
    (volume : Measure (AddCircle (2 * Real.pi))) {x} = 0 := by
  simp

private lemma measurable_chordKernel {F : Type*} [NormedAddCommGroup F] (s p : ℝ)
    {u : AddCircle (2 * Real.pi) → F} (hu : StronglyMeasurable u) :
    Measurable fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ ‖u z.1 - u z.2‖ₑ ^ p /
      ‖(AddCircle.toCircle z.1 : ℂ) - (AddCircle.toCircle z.2 : ℂ)‖ₑ ^ (1 + s * p) :=
  ((((hu.comp_measurable measurable_fst).sub
    (hu.comp_measurable measurable_snd)).eNorm).pow_const p).div
    ((((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).sub
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        continuous_snd))).measurable.eNorm).pow_const _)

private def chordWeight (s p : ℝ) (z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :
    ℝ≥0∞ := (‖(AddCircle.toCircle z.1 : ℂ) - (AddCircle.toCircle z.2 : ℂ)‖ₑ ^ (1 + s * p))⁻¹
private lemma measurable_chordWeight (s p : ℝ) : Measurable (chordWeight s p) :=
  (((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).sub
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      continuous_snd))).measurable.eNorm.pow_const _).inv
private def circleProdMeasure (s p : ℝ) :
    Measure (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) :=
  ((volume : Measure (AddCircle (2 * Real.pi))).prod volume).withDensity (chordWeight s p)

section GenericF

variable {s p : ℝ} {F : Type*} [NormedAddCommGroup F]

variable (s p) in
/-- Extended `ℝ≥0∞`-valued Gagliardo fractional Sobolev seminorm to the `p`-th power. -/
def gagliardoCircleESeminorm (u : AddCircle (2 * Real.pi) → F) : ℝ≥0∞ :=
  ∫⁻ ξ : AddCircle (2 * Real.pi), ∫⁻ σ : AddCircle (2 * Real.pi),
    ‖u ξ - u σ‖ₑ ^ p / ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)
theorem gagliardoCircleESeminorm_def (s p : ℝ) (u : AddCircle (2 * Real.pi) → F) :
    gagliardoCircleESeminorm s p u = ∫⁻ ξ : AddCircle (2 * Real.pi),
      ∫⁻ σ : AddCircle (2 * Real.pi), ‖u ξ - u σ‖ₑ ^ p /
        ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) := rfl
theorem gagliardoCircleESeminorm_congr_ae (s p : ℝ) {u v : AddCircle (2 * Real.pi) → F}
    (h : u =ᵐ[volume] v) : gagliardoCircleESeminorm s p u = gagliardoCircleESeminorm s p v :=
  lintegral_congr_ae (h.mono fun _ hξ ↦ lintegral_congr_ae (h.mono fun _ hσ ↦ by
    dsimp only; rw [hξ, hσ]))
@[simp] theorem gagliardoCircleESeminorm_const (s : ℝ) (hp : 0 < p) (c : F) :
    gagliardoCircleESeminorm s p (fun _ ↦ c) = 0 := by
  simp [gagliardoCircleESeminorm_def, ENNReal.zero_rpow_of_pos hp]
@[simp] theorem gagliardoCircleESeminorm_zero (s : ℝ) (hp : 0 < p) :
    gagliardoCircleESeminorm s p (0 : AddCircle (2 * Real.pi) → F) = 0 :=
  gagliardoCircleESeminorm_const s hp 0
@[simp] theorem gagliardoCircleESeminorm_neg (s p : ℝ) (u : AddCircle (2 * Real.pi) → F) :
    gagliardoCircleESeminorm s p (-u) = gagliardoCircleESeminorm s p u :=
  lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]

/-- Scalar multiplication scales `Complex.gagliardoCircleESeminorm` by `‖c‖ₑ ^ p` (`0 ≤ p`). -/
theorem gagliardoCircleESeminorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (s : ℝ) (hp : 0 ≤ p) (c : 𝕜) (u : AddCircle (2 * Real.pi) → F) :
    gagliardoCircleESeminorm s p (c • u) = ‖c‖ₑ ^ p * gagliardoCircleESeminorm s p u := by
  have hc : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne
  rw [gagliardoCircleESeminorm_def, gagliardoCircleESeminorm_def, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun ξ ↦ ?_; rw [← lintegral_const_mul' _ _ hc]
  exact lintegral_congr fun σ ↦ by
    simp only [Pi.smul_apply, ← smul_sub, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp,
      mul_div_assoc]

private lemma gagliardoCircleESeminorm_le_mul_add {G H : Type*} [NormedAddCommGroup G]
    [NormedAddCommGroup H] {w : AddCircle (2 * Real.pi) → F} {u : AddCircle (2 * Real.pi) → G}
    {v : AddCircle (2 * Real.pi) → H} (hu : StronglyMeasurable u) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hpt : ∀ ξ σ, ‖w ξ - w σ‖ₑ ^ p ≤ C * (‖u ξ - u σ‖ₑ ^ p + ‖v ξ - v σ‖ₑ ^ p)) :
    gagliardoCircleESeminorm s p w ≤
      C * (gagliardoCircleESeminorm s p u + gagliardoCircleESeminorm s p v) := by
  have hF := measurable_chordKernel s p hu
  rw [gagliardoCircleESeminorm_def, gagliardoCircleESeminorm_def, gagliardoCircleESeminorm_def]
  calc ∫⁻ ξ, ∫⁻ σ, ‖w ξ - w σ‖ₑ ^ p /
        ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)
      ≤ ∫⁻ ξ, ∫⁻ σ, C * (‖u ξ - u σ‖ₑ ^ p /
          ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) +
          ‖v ξ - v σ‖ₑ ^ p /
          ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) :=
        lintegral_mono fun ξ ↦ lintegral_mono fun σ ↦
          (ENNReal.div_le_div_right (hpt ξ σ) _).trans_eq (by rw [mul_div_assoc, ENNReal.add_div])
    _ = ∫⁻ ξ, C * ((∫⁻ σ, ‖u ξ - u σ‖ₑ ^ p /
          ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) +
          ∫⁻ σ, ‖v ξ - v σ‖ₑ ^ p /
          ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) :=
        lintegral_congr fun ξ ↦ by
          have hm : Measurable fun σ : AddCircle (2 * Real.pi) ↦ ‖u ξ - u σ‖ₑ ^ p /
              ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) :=
            hF.comp (measurable_prodMk_left (x := ξ))
          rw [lintegral_const_mul' _ _ hC, lintegral_add_left hm]
    _ = C * ((∫⁻ ξ, ∫⁻ σ, ‖u ξ - u σ‖ₑ ^ p /
          ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) +
          ∫⁻ ξ, ∫⁻ σ, ‖v ξ - v σ‖ₑ ^ p /
          ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) := by
        rw [lintegral_const_mul' _ _ hC, lintegral_add_left hF.lintegral_prod_right']

/-- Convexity-based triangle bound for `Complex.gagliardoCircleESeminorm` (`1 ≤ p`). -/
theorem gagliardoCircleESeminorm_add_le (s : ℝ) (hp : 1 ≤ p) {u v : AddCircle (2 * Real.pi) → F}
    (hu : AEStronglyMeasurable u volume) :
    gagliardoCircleESeminorm s p (u + v) ≤
      (2 : ℝ≥0∞) ^ (p - 1) * (gagliardoCircleESeminorm s p u + gagliardoCircleESeminorm s p v) := by
  have hc : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by norm_num)
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  rw [gagliardoCircleESeminorm_congr_ae s p (hu_eq.add EventuallyEq.rfl),
    gagliardoCircleESeminorm_congr_ae s p hu_eq]
  refine gagliardoCircleESeminorm_le_mul_add hu.stronglyMeasurable_mk hc fun ξ σ ↦ ?_
  rw [show (hu.mk u + v) ξ - (hu.mk u + v) σ = (hu.mk u ξ - hu.mk u σ) + (v ξ - v σ) by
    simp only [Pi.add_apply]; abel]
  exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) (zero_le_one.trans hp)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)

/-- Difference-variable representation of `Complex.gagliardoCircleESeminorm`. -/
theorem gagliardoCircleESeminorm_eq_lintegral_diff (s p : ℝ) {u : AddCircle (2 * Real.pi) → F}
    (hu : AEStronglyMeasurable u volume) :
    gagliardoCircleESeminorm s p u = ∫⁻ t : AddCircle (2 * Real.pi),
      (∫⁻ θ : AddCircle (2 * Real.pi), ‖u (θ + t) - u θ‖ₑ ^ p) /
        ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p) := by
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  have hcongr : (∫⁻ t, (∫⁻ θ, ‖u (θ + t) - u θ‖ₑ ^ p) /
      ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p)) = ∫⁻ t, (∫⁻ θ,
        ‖hu.mk u (θ + t) - hu.mk u θ‖ₑ ^ p) / ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p) :=
    lintegral_congr fun t ↦ congrArg (· / _) (lintegral_congr_ae (by
      have hs := (measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq_comp hu_eq
      filter_upwards [hu_eq, hs] with θ h1 h2
      simp only [Function.comp_apply] at h2; rw [h1, h2]))
  rw [gagliardoCircleESeminorm_congr_ae s p hu_eq, hcongr]
  generalize hu' : hu.mk u = u'
  have hu'_m : StronglyMeasurable u' := hu' ▸ hu.stronglyMeasurable_mk
  rw [gagliardoCircleESeminorm_def]
  have hinner : ∀ θ : AddCircle (2 * Real.pi), ∫⁻ σ, ‖u' θ - u' σ‖ₑ ^ p /
      ‖(AddCircle.toCircle θ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) =
      ∫⁻ t, ‖u' (θ + t) - u' θ‖ₑ ^ p / ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p) :=
    fun θ ↦ by
      rw [← lintegral_add_left_eq_self (μ := (volume : Measure (AddCircle (2 * Real.pi))))
        (fun σ ↦ ‖u' θ - u' σ‖ₑ ^ p /
          ‖(AddCircle.toCircle θ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) θ]
      refine lintegral_congr fun t ↦ ?_; rw [add_comm θ t, eNorm_sub_rev (u' θ) (u' (t + θ))]
      have htr : ‖(AddCircle.toCircle θ : ℂ) - (AddCircle.toCircle (t + θ) : ℂ)‖ =
          ‖(AddCircle.toCircle t : ℂ) - 1‖ := by
        simpa [circleChordDist_def, norm_sub_rev (1 : ℂ)] using circleChordDist_translate 0 t θ
      rw [show ‖(AddCircle.toCircle θ : ℂ) - (AddCircle.toCircle (t + θ) : ℂ)‖ₑ =
        ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ by rw [← ofReal_norm, ← ofReal_norm, htr]]
  simp_rw [hinner]
  have hjoint : Measurable fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖u' (z.1 + z.2) - u' z.1‖ₑ ^ p / ‖(AddCircle.toCircle z.2 : ℂ) - 1‖ₑ ^ (1 + s * p) :=
    ((((hu'_m.comp_measurable (measurable_fst.add measurable_snd)).sub
      (hu'_m.comp_measurable measurable_fst)).eNorm).pow_const p).div
      ((((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
        continuous_snd)).sub continuous_const).measurable.eNorm).pow_const _)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun t ↦ ?_; simp_rw [div_eq_mul_inv]
  exact lintegral_mul_const _ ((((hu'_m.comp_measurable (measurable_id.add measurable_const)).sub
    hu'_m).eNorm).pow_const p)

private lemma lintegral_enorm_addCircle_rpow_le {α : ℝ} (hα : -1 < α) :
    ∫⁻ t : AddCircle (2 * Real.pi), ‖t‖ₑ ^ α ≤
      ENNReal.ofReal (2 * Real.pi ^ (1 + α) / (1 + α)) := by
  rw [← AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  calc ∫⁻ x in Ioc (-Real.pi) Real.pi, ‖(x : AddCircle (2 * Real.pi))‖ₑ ^ α
      = ∫⁻ x in Ioc (-Real.pi) Real.pi, ‖(0 : ℝ) - x‖ₑ ^ α :=
        setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          have hx_abs : |x| ≤ |2 * Real.pi| / 2 := by
            rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]
            exact abs_le.mpr ⟨hx.1.le, hx.2⟩
          rw [← ofReal_norm, ← ofReal_norm,
            (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr hx_abs,
            zero_sub, norm_neg, Real.norm_eq_abs]
    _ ≤ ∫⁻ x in closedBall (0 : ℝ) Real.pi, ‖(0 : ℝ) - x‖ₑ ^ α :=
        lintegral_mono_set fun _ hx ↦ by simpa [Real.closedBall_eq_Icc] using ⟨hx.1.le, hx.2⟩
    _ = ENNReal.ofReal (2 * Real.pi ^ (1 + α) / (1 + α)) := by
        rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by simpa using hα) Real.pi_pos.le 0]
        have hvol : (volume : Measure ℝ).real (ball 0 1) = 2 := by
          rw [measureReal_def, Real.volume_ball]; norm_num
        simp [hvol, mul_div_assoc]

/-- Explicit Lipschitz upper bound for `Complex.gagliardoCircleESeminorm` (`0 < s < 1`, `1 ≤ p`).
-/
theorem gagliardoCircleESeminorm_le_of_lipschitz (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p)
    {u : AddCircle (2 * Real.pi) → F} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ ξ σ : AddCircle (2 * Real.pi), ‖u ξ - u σ‖ ≤ L * ‖ξ - σ‖) :
    gagliardoCircleESeminorm s p u ≤ ENNReal.ofReal (2 * Real.pi / (2 / Real.pi) ^ (1 + s * p) *
        (2 * Real.pi ^ (p * (1 - s)) / (p * (1 - s)))) * ENNReal.ofReal L ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have h1sp_pos : 0 < 1 + s * p := by nlinarith
  have hcont : Continuous u := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (L + 1), by positivity, fun y hy ↦ by
      calc dist (u y) (u x) = ‖u y - u x‖ := dist_eq_norm _ _
        _ ≤ (L + 1) * ‖y - x‖ := (hu y x).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hy) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  rw [gagliardoCircleESeminorm_eq_lintegral_diff s p hcont.aestronglyMeasurable]
  set α : ℝ := p * (1 - s) - 1; have h2pi : (0 : ℝ) < 2 / Real.pi := div_pos zero_lt_two Real.pi_pos
  set C₀ : ℝ := 2 * Real.pi / (2 / Real.pi) ^ (1 + s * p)
  have hpt : ∀ᵐ t : AddCircle (2 * Real.pi) ∂volume,
      (∫⁻ θ, ‖u (θ + t) - u θ‖ₑ ^ p) / ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p) ≤
      (ENNReal.ofReal C₀ * ENNReal.ofReal L ^ p) * ‖t‖ₑ ^ α := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton_addCircle 0)] with t ht
    have hnum : ∫⁻ θ, ‖u (θ + t) - u θ‖ₑ ^ p ≤
        ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal L ^ p * ‖t‖ₑ ^ p) := by
      refine (lintegral_mono fun θ ↦ ?_).trans_eq
        (by rw [lintegral_const, AddCircle.measure_univ, mul_comm])
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]; refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hL]
      exact ENNReal.ofReal_le_ofReal (by simpa [add_sub_cancel_left] using hu (θ + t) θ)
    have hden : ENNReal.ofReal (2 / Real.pi) ^ (1 + s * p) * ‖t‖ₑ ^ (1 + s * p) ≤
        ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ h1sp_pos.le]; refine ENNReal.rpow_le_rpow ?_ h1sp_pos.le
      have hbd := two_div_pi_mul_norm_sub_le_circleChordDist t 0
      rw [sub_zero, circleChordDist_def, AddCircle.toCircle_zero, Circle.coe_one] at hbd
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul h2pi.le]
      exact ENNReal.ofReal_le_ofReal hbd
    refine (ENNReal.div_le_div hnum hden).trans_eq ?_
    have h2pi_ne : ENNReal.ofReal (2 / Real.pi) ^ (1 + s * p) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr h2pi) ENNReal.ofReal_ne_top).ne'
    have h2pi_top : ENNReal.ofReal (2 / Real.pi) ^ (1 + s * p) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg h1sp_pos.le ENNReal.ofReal_ne_top
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h2pi_ne) (Or.inl h2pi_top)]
    have hC : ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 / Real.pi) ^ (1 + s * p))⁻¹ =
        ENNReal.ofReal C₀ := by
      rw [ENNReal.ofReal_rpow_of_pos h2pi, ← div_eq_mul_inv,
        ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos h2pi _)]
    have hα : ‖t‖ₑ ^ p * (‖t‖ₑ ^ (1 + s * p))⁻¹ = ‖t‖ₑ ^ α := by
      rw [← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ (eNorm_ne_zero.mpr ht) eNorm_lt_top.ne]
      congr 1; dsimp [α]; ring
    calc ((ENNReal.ofReal (2 / Real.pi) ^ (1 + s * p))⁻¹ * (‖t‖ₑ ^ (1 + s * p))⁻¹) *
          (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal L ^ p * ‖t‖ₑ ^ p))
        = (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 / Real.pi) ^ (1 + s * p))⁻¹) *
            ENNReal.ofReal L ^ p * (‖t‖ₑ ^ p * (‖t‖ₑ ^ (1 + s * p))⁻¹) := by ring
      _ = (ENNReal.ofReal C₀ * ENNReal.ofReal L ^ p) * ‖t‖ₑ ^ α := by rw [hC, hα]
  calc ∫⁻ t, (∫⁻ θ, ‖u (θ + t) - u θ‖ₑ ^ p) / ‖(AddCircle.toCircle t : ℂ) - 1‖ₑ ^ (1 + s * p)
      ≤ ∫⁻ t, (ENNReal.ofReal C₀ * ENNReal.ofReal L ^ p) * ‖t‖ₑ ^ α := lintegral_mono_ae hpt
    _ = (ENNReal.ofReal C₀ * ENNReal.ofReal L ^ p) * ∫⁻ t, ‖t‖ₑ ^ α :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top))
    _ ≤ (ENNReal.ofReal C₀ * ENNReal.ofReal L ^ p) *
          ENNReal.ofReal (2 * Real.pi ^ (1 + α) / (1 + α)) :=
        mul_le_mul_of_nonneg_left (lintegral_enorm_addCircle_rpow_le (by dsimp [α]; nlinarith))
          zero_le
    _ = ENNReal.ofReal (C₀ * (2 * Real.pi ^ (p * (1 - s)) / (p * (1 - s)))) *
          ENNReal.ofReal L ^ p := by
        rw [show 1 + α = p * (1 - s) by dsimp [α]; ring, mul_right_comm,
          ← ENNReal.ofReal_mul (by dsimp [C₀]; positivity)]

/-- **Fatou's lemma** for `Complex.gagliardoCircleESeminorm` under `a.e.` pointwise convergence. -/
theorem gagliardoCircleESeminorm_liminf_le_of_ae_tendsto (s : ℝ)
    {u : ℕ → AddCircle (2 * Real.pi) → F} {v : AddCircle (2 * Real.pi) → F}
    (hu : ∀ n, AEStronglyMeasurable (u n) volume)
    (h_ae : ∀ᵐ θ ∂volume, Tendsto (fun n ↦ u n θ) atTop (𝓝 (v θ))) :
    gagliardoCircleESeminorm s p v ≤ liminf (fun n ↦ gagliardoCircleESeminorm s p (u n)) atTop := by
  let u' : ℕ → AddCircle (2 * Real.pi) → F := fun n ↦ (hu n).mk (u n)
  have hu'_ae : ∀ n, u n =ᵐ[volume] u' n := fun n ↦ (hu n).ae_eq_mk
  simp_rw [fun n ↦ gagliardoCircleESeminorm_congr_ae s p (hu'_ae n)]
  have h_ae' : ∀ᵐ θ ∂volume, Tendsto (fun n ↦ u' n θ) atTop (𝓝 (v θ)) := by
    filter_upwards [h_ae, ae_all_iff.mpr hu'_ae] with θ hθ hn; exact hθ.congr hn
  have hinner : ∀ᵐ ξ ∂volume, ∫⁻ σ, ‖v ξ - v σ‖ₑ ^ p /
      ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) ≤
      liminf (fun n ↦ ∫⁻ σ, ‖u' n ξ - u' n σ‖ₑ ^ p /
        ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) atTop := by
    filter_upwards [h_ae'] with ξ hξ
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le' fun n ↦
      ((measurable_chordKernel s p (hu n).stronglyMeasurable_mk).comp
        measurable_prodMk_left).aemeasurable)
    filter_upwards [h_ae', compl_mem_ae_iff.mpr (measure_singleton_addCircle ξ)] with σ hσ hne
    have hd0 : ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) ≠ 0 := by
      have hpos : 0 < circleChordDist ξ σ := lt_of_le_of_ne (circleChordDist_nonneg ξ σ)
        (Ne.symm (mt (circleChordDist_eq_zero_iff ξ σ).mp (Ne.symm hne)))
      rw [← ofReal_norm]
      exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_ne_top).ne'
    have hsub : Tendsto (fun n ↦ ‖u' n ξ - u' n σ‖ₑ ^ p) atTop (𝓝 (‖v ξ - v σ‖ₑ ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto _).comp (hξ.sub hσ))
    exact (by simpa only [div_eq_mul_inv] using
      ENNReal.Tendsto.mul_const hsub (Or.inr (ENNReal.inv_ne_top.mpr hd0)) :
      Tendsto (fun n ↦ ‖u' n ξ - u' n σ‖ₑ ^ p /
          ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p))
        atTop _).liminf_eq.ge
  rw [gagliardoCircleESeminorm_def]
  exact (lintegral_mono_ae hinner).trans (lintegral_liminf_le' fun n ↦
    (measurable_chordKernel s p (hu n).stronglyMeasurable_mk).lintegral_prod_right'.aemeasurable)

variable (s p) in
/-- Real-valued fractional Gagliardo seminorm on `AddCircle (2 * Real.pi)`. -/
def gagliardoCircleSeminorm (u : AddCircle (2 * Real.pi) → F) : ℝ :=
  (gagliardoCircleESeminorm s p u).toReal ^ (1 / p)
theorem gagliardoCircleSeminorm_def (s p : ℝ) (u : AddCircle (2 * Real.pi) → F) :
    gagliardoCircleSeminorm s p u = (gagliardoCircleESeminorm s p u).toReal ^ (1 / p) := rfl
theorem gagliardoCircleSeminorm_nonneg (s p : ℝ) (u : AddCircle (2 * Real.pi) → F) :
    0 ≤ gagliardoCircleSeminorm s p u := Real.rpow_nonneg ENNReal.toReal_nonneg _
theorem gagliardoCircleSeminorm_congr_ae (s p : ℝ) {u v : AddCircle (2 * Real.pi) → F}
    (h : u =ᵐ[volume] v) : gagliardoCircleSeminorm s p u = gagliardoCircleSeminorm s p v := by
  simp only [gagliardoCircleSeminorm_def, gagliardoCircleESeminorm_congr_ae s p h]
@[simp] theorem gagliardoCircleSeminorm_const (s : ℝ) (hp : 0 < p) (c : F) :
    gagliardoCircleSeminorm s p (fun _ ↦ c) = 0 := by
  rw [gagliardoCircleSeminorm_def, gagliardoCircleESeminorm_const s hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_pos.mpr hp).ne']
@[simp] theorem gagliardoCircleSeminorm_zero (s : ℝ) (hp : 0 < p) :
    gagliardoCircleSeminorm s p (0 : AddCircle (2 * Real.pi) → F) = 0 :=
  gagliardoCircleSeminorm_const s hp 0
@[simp] theorem gagliardoCircleSeminorm_neg (s p : ℝ) (u : AddCircle (2 * Real.pi) → F) :
    gagliardoCircleSeminorm s p (-u) = gagliardoCircleSeminorm s p u := by
  simp only [gagliardoCircleSeminorm_def, gagliardoCircleESeminorm_neg]

/-- Positive homogeneity of `Complex.gagliardoCircleSeminorm` (`0 < p`). -/
theorem gagliardoCircleSeminorm_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (s : ℝ) (hp : 0 < p) (c : 𝕜) (u : AddCircle (2 * Real.pi) → F) :
    gagliardoCircleSeminorm s p (c • u) = ‖c‖ * gagliardoCircleSeminorm s p u := by
  rw [gagliardoCircleSeminorm_def, gagliardoCircleESeminorm_smul s hp.le, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, toReal_eNorm,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one,
    gagliardoCircleSeminorm_def]

private lemma gagliardoCircleESeminorm_eq_lintegral_circleProdMeasure (s p : ℝ)
    {u : AddCircle (2 * Real.pi) → F} (hu : AEStronglyMeasurable u volume) :
    gagliardoCircleESeminorm s p u = ∫⁻ z, ‖u z.1 - u z.2‖ₑ ^ p ∂(circleProdMeasure s p) := by
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  have hu_prod : (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖u z.1 - u z.2‖ₑ ^ p) =ᵐ[circleProdMeasure s p]
      fun z ↦ ‖hu.mk u z.1 - hu.mk u z.2‖ₑ ^ p :=
    (withDensity_absolutelyContinuous _ _).ae_eq (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hu_eq,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hu_eq] with z hz1 hz2
      simp only [Function.comp_apply] at hz1 hz2; rw [hz1, hz2])
  rw [gagliardoCircleESeminorm_congr_ae s p hu_eq, lintegral_congr_ae hu_prod]
  generalize hu' : hu.mk u = u'
  have hu'_m : StronglyMeasurable u' := hu' ▸ hu.stronglyMeasurable_mk
  have hnum_m : Measurable fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖u' z.1 - u' z.2‖ₑ ^ p :=
    (((hu'_m.comp_measurable measurable_fst).sub
      (hu'_m.comp_measurable measurable_snd)).eNorm).pow_const p
  rw [circleProdMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_chordWeight s p) hnum_m,
    gagliardoCircleESeminorm_def,
    ← lintegral_prod _ (measurable_chordKernel s p hu'_m).aemeasurable]
  exact lintegral_congr fun z ↦ by simp only [Pi.mul_apply, chordWeight, div_eq_mul_inv, mul_comm]

/-- **Minkowski triangle inequality** for `Complex.gagliardoCircleSeminorm` (`1 ≤ p`). -/
theorem gagliardoCircleSeminorm_add_le (s : ℝ) (hp : 1 ≤ p) {u v : AddCircle (2 * Real.pi) → F}
    (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume)
    (hu_fin : gagliardoCircleESeminorm s p u ≠ ⊤)
    (hv_fin : gagliardoCircleESeminorm s p v ≠ ⊤) :
    gagliardoCircleSeminorm s p (u + v) ≤
      gagliardoCircleSeminorm s p u + gagliardoCircleSeminorm s p v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hf_m : AEMeasurable (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖u z.1 - u z.2‖ₑ) (circleProdMeasure s p) :=
    ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mono_ac
      (withDensity_absolutelyContinuous _ _) |>.eNorm
  have hg_m : AEMeasurable (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖v z.1 - v z.2‖ₑ) (circleProdMeasure s p) :=
    ((hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mono_ac
      (withDensity_absolutelyContinuous _ _) |>.eNorm
  have huv_le : gagliardoCircleESeminorm s p (u + v) ^ (1 / p) ≤
      gagliardoCircleESeminorm s p u ^ (1 / p) + gagliardoCircleESeminorm s p v ^ (1 / p) := by
    rw [gagliardoCircleESeminorm_eq_lintegral_circleProdMeasure s p (hu.add hv),
      gagliardoCircleESeminorm_eq_lintegral_circleProdMeasure s p hu,
      gagliardoCircleESeminorm_eq_lintegral_circleProdMeasure s p hv]
    refine (ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
      (one_div_pos.mpr hp0).le).trans (ENNReal.lintegral_Lp_add_le hf_m hg_m hp)
    simpa only [Pi.add_apply, show u z.1 + v z.1 - (u z.2 + v z.2) =
      (u z.1 - u z.2) + (v z.1 - v z.2) by abel] using eNorm_add_le (u z.1 - u z.2) (v z.1 - v z.2)
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg h1p hu_fin, ENNReal.rpow_ne_top_of_nonneg h1p hv_fin⟩) huv_le
  rwa [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg h1p hu_fin)
    (ENNReal.rpow_ne_top_of_nonneg h1p hv_fin),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hreal

/-- Iterated `(-π, π) × (-π, π)` interval-integral formula for `gagliardoCircleSeminorm s p u ^ p`.
-/
theorem gagliardoCircleSeminorm_rpow_eq_intervalIntegral (hp : 0 < p)
    {u : AddCircle (2 * Real.pi) → F} (hu : AEStronglyMeasurable u volume)
    (hu_fin : gagliardoCircleESeminorm s p u ≠ ⊤) :
    gagliardoCircleSeminorm s p u ^ p =
      ∫ ξ in (-Real.pi)..Real.pi, ∫ σ in (-Real.pi)..Real.pi,
        ‖u (ξ : AddCircle (2 * Real.pi)) - u (σ : AddCircle (2 * Real.pi))‖ ^ p /
          (2 * |Real.sin ((ξ - σ) / 2)|) ^ (1 + s * p) := by
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hu_coe : (fun x : ℝ ↦ u (x : AddCircle (2 * Real.pi))) =ᵐ[
      volume.restrict (Ioc (-Real.pi) Real.pi)]
      fun x : ℝ ↦ hu.mk u (x : AddCircle (2 * Real.pi)) := by
    have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
    rw [hpi] at hmp; exact hmp.quasiMeasurePreserving.ae_eq_comp hu_eq
  have hcongr_rhs :
      (∫ ξ in (-Real.pi)..Real.pi, ∫ σ in (-Real.pi)..Real.pi,
        ‖u (ξ : AddCircle (2 * Real.pi)) - u (σ : AddCircle (2 * Real.pi))‖ ^ p /
          (2 * |Real.sin ((ξ - σ) / 2)|) ^ (1 + s * p)) =
      ∫ ξ in (-Real.pi)..Real.pi, ∫ σ in (-Real.pi)..Real.pi,
        ‖hu.mk u (ξ : AddCircle (2 * Real.pi)) - hu.mk u (σ : AddCircle (2 * Real.pi))‖ ^ p /
          (2 * |Real.sin ((ξ - σ) / 2)|) ^ (1 + s * p) := by
    simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    refine integral_congr_ae (hu_coe.mono fun ξ hξ ↦ integral_congr_ae
      (hu_coe.mono fun σ hσ ↦ ?_))
    dsimp only at hξ hσ ⊢; rw [hξ, hσ]
  rw [gagliardoCircleSeminorm_congr_ae s p hu_eq, hcongr_rhs]
  rw [gagliardoCircleESeminorm_congr_ae s p hu_eq] at hu_fin
  generalize hu' : hu.mk u = u' at *
  have hu'_m : StronglyMeasurable u' := hu' ▸ hu.stronglyMeasurable_mk
  let μ₀ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  let K : ℝ × ℝ → ℝ := fun z ↦
    ‖u' (z.1 : AddCircle (2 * Real.pi)) - u' (z.2 : AddCircle (2 * Real.pi))‖ ^ p /
      (2 * |Real.sin ((z.1 - z.2) / 2)|) ^ (1 + s * p)
  have hu_r : StronglyMeasurable fun x : ℝ ↦ u' (x : AddCircle (2 * Real.pi)) :=
    hu'_m.comp_measurable AddCircle.measurable_mk'
  have hK_m : Measurable K := ((((hu_r.comp_measurable measurable_fst).sub
      (hu_r.comp_measurable measurable_snd)).norm.measurable).pow_const p).div
      (((continuous_const.mul (Real.continuous_sin.comp
        ((continuous_fst.sub continuous_snd).div_const 2)).abs).measurable).pow_const _)
  have hK_nn : ∀ z, 0 ≤ K z := fun z ↦ by dsimp [K]; positivity
  have hdiag_null : (μ₀.prod μ₀) {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine (lintegral_congr fun ξ ↦ ?_).trans lintegral_zero
    rw [show Prod.mk ξ ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {ξ} by ext σ; simp [eq_comm]]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton ξ)) bot_le
  have hE_eq : gagliardoCircleESeminorm s p u' = ∫⁻ z, ENNReal.ofReal (K z) ∂(μ₀.prod μ₀) := by
    have hker : Measurable fun z : ℝ × ℝ ↦
        ‖u' (z.1 : AddCircle (2 * Real.pi)) - u' (z.2 : AddCircle (2 * Real.pi))‖ₑ ^ p /
          ‖(AddCircle.toCircle (z.1 : AddCircle (2 * Real.pi)) : ℂ) -
            (AddCircle.toCircle (z.2 : AddCircle (2 * Real.pi)) : ℂ)‖ₑ ^ (1 + s * p) :=
      (measurable_chordKernel s p hu'_m).comp ((AddCircle.measurable_mk'.comp measurable_fst).prodMk
        (AddCircle.measurable_mk'.comp measurable_snd))
    have hprod_eq : gagliardoCircleESeminorm s p u' = ∫⁻ z : ℝ × ℝ,
        ‖u' (z.1 : AddCircle (2 * Real.pi)) - u' (z.2 : AddCircle (2 * Real.pi))‖ₑ ^ p /
          ‖(AddCircle.toCircle (z.1 : AddCircle (2 * Real.pi)) : ℂ) -
            (AddCircle.toCircle (z.2 : AddCircle (2 * Real.pi)) : ℂ)‖ₑ ^ (1 + s * p)
          ∂(μ₀.prod μ₀) := by
      rw [lintegral_prod _ hker.aemeasurable, gagliardoCircleESeminorm_def,
        ← AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi), hpi]
      refine setLIntegral_congr_fun measurableSet_Ioc fun ξ _ ↦ ?_
      rw [← AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi), hpi]
    rw [hprod_eq]; refine lintegral_congr_ae ?_
    have hIoc_ae : ∀ᵐ x : ℝ ∂μ₀, x ∈ Ioc (-Real.pi) Real.pi := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst.ae hIoc_ae).and
      (Measure.quasiMeasurePreserving_snd.ae hIoc_ae), compl_mem_ae_iff.mpr hdiag_null]
      with z hz hne
    have hsin_ne : Real.sin ((z.1 - z.2) / 2) ≠ 0 := by
      intro h0; obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
      have hlt : -Real.pi < (z.1 - z.2) / 2 ∧ (z.1 - z.2) / 2 < Real.pi :=
        ⟨by linarith [hz.1.1, hz.2.2], by linarith [hz.1.2, hz.2.1]⟩
      have hk0 : k = 0 := by
        have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
        have hk_lt : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact (show z.1 ≠ z.2 from hne) (by linarith)
    have hden_pos : 0 < 2 * |Real.sin ((z.1 - z.2) / 2)| :=
      mul_pos zero_lt_two (abs_pos.mpr hsin_ne)
    have hchord := circleChordDist_eq_two_mul_abs_sin z.1 z.2
    rw [circleChordDist_def] at hchord; dsimp only [K]
    rw [← ofReal_norm, ← ofReal_norm, hchord, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ENNReal.ofReal_rpow_of_pos hden_pos,
      ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hden_pos _)]
  have hK_int : Integrable K (μ₀.prod μ₀) :=
    ⟨hK_m.aestronglyMeasurable, by
      simpa [HasFiniteIntegral, Real.eNorm_of_nonneg (hK_nn _), ← hE_eq] using hu_fin.lt_top⟩
  rw [gagliardoCircleSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one, hE_eq,
    ← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ hK_nn),
    ENNReal.toReal_ofReal (integral_nonneg hK_nn), integral_prod _ hK_int]
  simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]; rfl

/-- Real Lipschitz upper bound for `Complex.gagliardoCircleSeminorm` (`0 < s < 1`, `1 ≤ p`). -/
theorem gagliardoCircleSeminorm_le_of_lipschitz (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p)
    {u : AddCircle (2 * Real.pi) → F} {L : ℝ} (hL : 0 ≤ L)
    (hu : ∀ ξ σ : AddCircle (2 * Real.pi), ‖u ξ - u σ‖ ≤ L * ‖ξ - σ‖) :
    gagliardoCircleSeminorm s p u ≤ (2 * Real.pi / (2 / Real.pi) ^ (1 + s * p) *
        (2 * Real.pi ^ (p * (1 - s)) / (p * (1 - s)))) ^ (1 / p) * L := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set C : ℝ := 2 * Real.pi / (2 / Real.pi) ^ (1 + s * p) *
    (2 * Real.pi ^ (p * (1 - s)) / (p * (1 - s)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top))
    (gagliardoCircleESeminorm_le_of_lipschitz hs0 hs1 hp hL hu)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hL] at hreal
  rw [gagliardoCircleSeminorm_def]
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (one_div_pos.mpr hp0).le).trans_eq
    (by rw [Real.mul_rpow hC (Real.rpow_nonneg hL _), ← Real.rpow_mul hL,
      mul_one_div_cancel hp0.ne', Real.rpow_one])

end GenericF

section ComplexCase

variable {s p : ℝ}

/-- Real part does not increase `Complex.gagliardoCircleESeminorm` (`0 ≤ p`). -/
theorem gagliardoCircleESeminorm_re_le (s : ℝ) (hp : 0 ≤ p) (u : AddCircle (2 * Real.pi) → ℂ) :
    gagliardoCircleESeminorm s p (fun θ ↦ (u θ).re) ≤ gagliardoCircleESeminorm s p u := by
  refine lintegral_mono fun ξ ↦ lintegral_mono fun σ ↦ ENNReal.div_le_div_right ?_ _
  refine ENNReal.rpow_le_rpow ?_ hp; rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (by simpa using Complex.abs_re_le_norm (u ξ - u σ))

/-- Imaginary part does not increase `Complex.gagliardoCircleESeminorm` (`0 ≤ p`). -/
theorem gagliardoCircleESeminorm_im_le (s : ℝ) (hp : 0 ≤ p) (u : AddCircle (2 * Real.pi) → ℂ) :
    gagliardoCircleESeminorm s p (fun θ ↦ (u θ).im) ≤ gagliardoCircleESeminorm s p u := by
  refine lintegral_mono fun ξ ↦ lintegral_mono fun σ ↦ ENNReal.div_le_div_right ?_ _
  refine ENNReal.rpow_le_rpow ?_ hp; rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (by simpa using Complex.abs_im_le_norm (u ξ - u σ))

/-- Complex Gagliardo energy bound from real and imaginary parts (`1 ≤ p`). -/
theorem gagliardoCircleESeminorm_complex_le (s : ℝ) (hp : 1 ≤ p)
    {u : AddCircle (2 * Real.pi) → ℂ} (hu : AEStronglyMeasurable u volume) :
    gagliardoCircleESeminorm s p u ≤ (2 : ℝ≥0∞) ^ (p - 1) *
      (gagliardoCircleESeminorm s p (fun θ ↦ (u θ).re) +
       gagliardoCircleESeminorm s p (fun θ ↦ (u θ).im)) := by
  have hc : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by norm_num)
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  rw [gagliardoCircleESeminorm_congr_ae s p hu_eq,
    gagliardoCircleESeminorm_congr_ae s p (hu_eq.mono fun _ h ↦ congrArg Complex.re h),
    gagliardoCircleESeminorm_congr_ae s p (hu_eq.mono fun _ h ↦ congrArg Complex.im h)]
  refine gagliardoCircleESeminorm_le_mul_add (s := s) (p := p)
    (u := fun θ ↦ (hu.mk u θ).re) (v := fun θ ↦ (hu.mk u θ).im)
    (Complex.continuous_re.comp_stronglyMeasurable hu.stronglyMeasurable_mk) hc fun ξ σ ↦ ?_
  have hnorm : ‖hu.mk u ξ - hu.mk u σ‖ₑ ≤
      ‖(hu.mk u ξ).re - (hu.mk u σ).re‖ₑ + ‖(hu.mk u ξ).im - (hu.mk u σ).im‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [Real.norm_eq_abs] using Complex.norm_le_abs_re_add_abs_im (hu.mk u ξ - hu.mk u σ))
  exact (ENNReal.rpow_le_rpow hnorm (zero_le_one.trans hp)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)

/-- Real part does not increase `Complex.gagliardoCircleSeminorm` (`0 < p`, finite). -/
theorem gagliardoCircleSeminorm_re_le (s : ℝ) (hp : 0 < p) {u : AddCircle (2 * Real.pi) → ℂ}
    (hu_fin : gagliardoCircleESeminorm s p u ≠ ⊤) :
    gagliardoCircleSeminorm s p (fun θ ↦ (u θ).re) ≤ gagliardoCircleSeminorm s p u :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hu_fin (gagliardoCircleESeminorm_re_le s hp.le u))
    (one_div_pos.mpr hp).le

/-- Imaginary part does not increase `Complex.gagliardoCircleSeminorm` (`0 < p`, finite). -/
theorem gagliardoCircleSeminorm_im_le (s : ℝ) (hp : 0 < p) {u : AddCircle (2 * Real.pi) → ℂ}
    (hu_fin : gagliardoCircleESeminorm s p u ≠ ⊤) :
    gagliardoCircleSeminorm s p (fun θ ↦ (u θ).im) ≤ gagliardoCircleSeminorm s p u :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_mono hu_fin (gagliardoCircleESeminorm_im_le s hp.le u))
    (one_div_pos.mpr hp).le

/-- Complex Gagliardo seminorm power bound from real and imaginary parts (`1 ≤ p`). -/
theorem gagliardoCircleSeminorm_complex_rpow_le (s : ℝ) (hp : 1 ≤ p)
    {u : AddCircle (2 * Real.pi) → ℂ} (hu : AEStronglyMeasurable u volume)
    (hre : gagliardoCircleESeminorm s p (fun θ ↦ (u θ).re) ≠ ⊤)
    (him : gagliardoCircleESeminorm s p (fun θ ↦ (u θ).im) ≠ ⊤) :
    gagliardoCircleSeminorm s p u ^ p ≤
      2 ^ (p - 1) * (gagliardoCircleSeminorm s p (fun θ ↦ (u θ).re) ^ p +
        gagliardoCircleSeminorm s p (fun θ ↦ (u θ).im) ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : (2 : ℝ≥0∞) ^ (p - 1) * (gagliardoCircleESeminorm s p (fun θ ↦ (u θ).re) +
      gagliardoCircleESeminorm s p (fun θ ↦ (u θ).im)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp) (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hre, him⟩)
  have hreal := ENNReal.toReal_mono hfin (gagliardoCircleESeminorm_complex_le s hp hu)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hre him] at hreal
  simp_rw [gagliardoCircleSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  exact hreal

end ComplexCase

end Seminorms

/-! ### The fractional Sobolev Banach space `CircleFracSobolev s p F` -/

/-- The fractional Gagliardo--Sobolev Banach space `W^{s,p}(\mathbb{T}; F)` on
`AddCircle (2 * Real.pi)` with Lebesgue volume. -/
@[ext]
structure CircleFracSobolev (s p : ℝ) (F : Type*) [NormedAddCommGroup F] where
  /-- Underlying `L^p` equivalence class on `AddCircle (2 * Real.pi)`. -/
  toLp : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))
  /-- Finiteness of the fractional Gagliardo energy. -/
  finite_energy : gagliardoCircleESeminorm s p toLp ≠ ⊤

namespace CircleFracSobolev

scoped instance instFactOneLeOfReal {p : ℝ} [Fact (1 ≤ p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal Fact.out⟩

section Core

variable {s p : ℝ} {F : Type*} [NormedAddCommGroup F]

/-- Injectivity of `CircleFracSobolev.toLp`. -/
theorem toLp_injective : Function.Injective (toLp : CircleFracSobolev s p F →
    Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))) :=
  fun f g h ↦ by cases f; cases g; cases h; rfl

/-- Construct an element of `CircleFracSobolev s p F` from a `MemLp` function. -/
def mkOfMemLp (u : AddCircle (2 * Real.pi) → F)
    (hu_lp : MemLp u (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))))
    (hu_fin : gagliardoCircleESeminorm s p u ≠ ⊤) : CircleFracSobolev s p F where
  toLp := hu_lp.toLp u
  finite_energy := by rw [gagliardoCircleESeminorm_congr_ae s p hu_lp.coeFn_toLp]; exact hu_fin
theorem mkOfMemLp_def (u : AddCircle (2 * Real.pi) → F)
    (hu_lp : MemLp u (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))))
    (hu_fin : gagliardoCircleESeminorm s p u ≠ ⊤) :
    (mkOfMemLp (s := s) u hu_lp hu_fin).toLp = hu_lp.toLp u := rfl
@[simp, grind =] theorem toLp_mkOfMemLp (u : AddCircle (2 * Real.pi) → F)
    (hu_lp : MemLp u (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))))
    (hu_fin : gagliardoCircleESeminorm s p u ≠ ⊤) :
    (mkOfMemLp (s := s) u hu_lp hu_fin).toLp = hu_lp.toLp u := rfl

/-- The real-valued Gagliardo seminorm of `f : CircleFracSobolev s p F`. -/
def seminorm (f : CircleFracSobolev s p F) : ℝ := gagliardoCircleSeminorm s p f.toLp
theorem seminorm_def (f : CircleFracSobolev s p F) :
    f.seminorm = gagliardoCircleSeminorm s p f.toLp := rfl
theorem seminorm_nonneg (f : CircleFracSobolev s p F) : 0 ≤ f.seminorm :=
  gagliardoCircleSeminorm_nonneg s p f.toLp

/-- `ENNReal.ofReal (f.seminorm ^ p)` recovers `gagliardoCircleESeminorm s p f.toLp` (`0 < p`). -/
theorem ofReal_seminorm_rpow (hp : 0 < p) (f : CircleFracSobolev s p F) :
    ENNReal.ofReal (f.seminorm ^ p) = gagliardoCircleESeminorm s p f.toLp := by
  rw [seminorm_def, gagliardoCircleSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one, ENNReal.ofReal_toReal f.finite_energy]

/-- Characterization of `f.seminorm ≤ C` for `0 < p` and `0 ≤ C`. -/
theorem seminorm_le_iff (hp : 0 < p) (f : CircleFracSobolev s p F) {C : ℝ} (hC : 0 ≤ C) :
    f.seminorm ≤ C ↔ gagliardoCircleESeminorm s p f.toLp ≤ ENNReal.ofReal (C ^ p) := by
  rw [← f.ofReal_seminorm_rpow hp, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC p)]
  exact ⟨fun h ↦ Real.rpow_le_rpow f.seminorm_nonneg h hp.le, fun h ↦ by
    have := Real.rpow_le_rpow (Real.rpow_nonneg f.seminorm_nonneg p) h (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul f.seminorm_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one,
      ← Real.rpow_mul hC, mul_one_div_cancel hp.ne', Real.rpow_one] at this⟩

/-- Negation on `CircleFracSobolev s p F`. -/
instance instNeg : Neg (CircleFracSobolev s p F) where
  neg f := ⟨-f.toLp, by
    rw [gagliardoCircleESeminorm_congr_ae s p (Lp.coeFn_neg f.toLp), gagliardoCircleESeminorm_neg]
    exact f.finite_energy⟩
@[simp, grind =] theorem toLp_neg (f : CircleFracSobolev s p F) : (-f).toLp = -f.toLp := rfl
@[simp] theorem seminorm_neg (f : CircleFracSobolev s p F) : (-f).seminorm = f.seminorm := by
  rw [seminorm_def, toLp_neg, gagliardoCircleSeminorm_congr_ae s p (Lp.coeFn_neg f.toLp),
    gagliardoCircleSeminorm_neg, seminorm_def]

end Core

section BanachSpace

variable {s p : ℝ} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F]

/-- Zero element of `CircleFracSobolev s p F`. -/
instance instZero : Zero (CircleFracSobolev s p F) where
  zero := ⟨0, by
    rw [gagliardoCircleESeminorm_congr_ae s p (Lp.coeFn_zero F (ENNReal.ofReal p) volume),
      gagliardoCircleESeminorm_zero s (zero_lt_one.trans_le Fact.out)]
    exact ENNReal.zero_ne_top⟩
/-- Pointwise addition on `CircleFracSobolev s p F`. -/
instance instAdd : Add (CircleFracSobolev s p F) where
  add f g := ⟨f.toLp + g.toLp, by
    have hp1 : 1 ≤ p := Fact.out
    rw [gagliardoCircleESeminorm_congr_ae s p (Lp.coeFn_add f.toLp g.toLp)]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨f.finite_energy, g.finite_energy⟩))
      (gagliardoCircleESeminorm_add_le s hp1 (Lp.aestronglyMeasurable f.toLp))⟩
/-- Pointwise subtraction on `CircleFracSobolev s p F`. -/
instance instSub : Sub (CircleFracSobolev s p F) where
  sub f g := ⟨f.toLp - g.toLp, by rw [sub_eq_add_neg]; exact (f + -g).finite_energy⟩
/-- Scalar multiplication on `CircleFracSobolev s p F`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] :
    SMul 𝕜 (CircleFracSobolev s p F) where
  smul c f := ⟨c • f.toLp, by
    have hp : 0 ≤ p := (zero_lt_one.trans_le Fact.out).le
    rw [gagliardoCircleESeminorm_congr_ae s p (Lp.coeFn_smul c f.toLp),
      gagliardoCircleESeminorm_smul s hp]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne) f.finite_energy⟩
@[simp, grind =] theorem toLp_zero : (0 : CircleFracSobolev s p F).toLp = 0 := rfl
@[simp, grind =] theorem toLp_add (f g : CircleFracSobolev s p F) :
    (f + g).toLp = f.toLp + g.toLp := rfl
@[simp, grind =] theorem toLp_sub (f g : CircleFracSobolev s p F) :
    (f - g).toLp = f.toLp - g.toLp := rfl
@[simp, grind =] theorem toLp_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] (c : 𝕜)
    (f : CircleFracSobolev s p F) : (c • f).toLp = c • f.toLp := rfl

/-- Additive commutative group structure on `CircleFracSobolev s p F`. -/
instance instAddCommGroup : AddCommGroup (CircleFracSobolev s p F) where
  add_assoc _ _ _ := toLp_injective (add_assoc _ _ _)
  zero_add _ := toLp_injective (zero_add _)
  add_zero _ := toLp_injective (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := toLp_injective (neg_add_cancel _)
  sub_eq_add_neg _ _ := toLp_injective (sub_eq_add_neg _ _)
  add_comm _ _ := toLp_injective (add_comm _ _)

@[simp] theorem seminorm_zero : (0 : CircleFracSobolev s p F).seminorm = 0 := by
  rw [seminorm_def, toLp_zero,
    gagliardoCircleSeminorm_congr_ae s p (Lp.coeFn_zero F (ENNReal.ofReal p) volume),
    gagliardoCircleSeminorm_zero s (zero_lt_one.trans_le Fact.out)]
theorem seminorm_add_le (f g : CircleFracSobolev s p F) :
    (f + g).seminorm ≤ f.seminorm + g.seminorm := by
  rw [seminorm_def, toLp_add, gagliardoCircleSeminorm_congr_ae s p (Lp.coeFn_add f.toLp g.toLp)]
  exact gagliardoCircleSeminorm_add_le s Fact.out (Lp.aestronglyMeasurable f.toLp)
    (Lp.aestronglyMeasurable g.toLp) f.finite_energy g.finite_energy
theorem seminorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] (c : 𝕜)
    (f : CircleFracSobolev s p F) : (c • f).seminorm = ‖c‖ * f.seminorm := by
  rw [seminorm_def, toLp_smul, gagliardoCircleSeminorm_congr_ae s p (Lp.coeFn_smul c f.toLp),
    gagliardoCircleSeminorm_smul s (zero_lt_one.trans_le Fact.out) c f.toLp, seminorm_def]

/-- Normed additive commutative group structure on `CircleFracSobolev s p F`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (CircleFracSobolev s p F) where
  toAddCommGroup := instAddCommGroup
  norm f := ‖f.toLp‖ + f.seminorm
  dist f g := ‖(-f + g).toLp‖ + (-f + g).seminorm
  dist_self f := by simp [neg_add_cancel, seminorm_zero]
  dist_comm f g := by rw [show -f + g = -(-g + f) by abel, toLp_neg, norm_neg, seminorm_neg]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel, toLp_add]
    linarith [norm_add_le (-f + g).toLp (-g + h).toLp, seminorm_add_le (-f + g) (-g + h)]
  eq_of_dist_eq_zero {f g} h := by
    have h0 : (-f + g).toLp = 0 := norm_eq_zero.mp
      (le_antisymm (by linarith [(-f + g).seminorm_nonneg]) (norm_nonneg _))
    exact neg_add_eq_zero.mp (toLp_injective h0)
  dist_eq _ _ := rfl

theorem norm_def (f : CircleFracSobolev s p F) : ‖f‖ = ‖f.toLp‖ + f.seminorm := rfl
theorem norm_toLp_le (f : CircleFracSobolev s p F) : ‖f.toLp‖ ≤ ‖f‖ := by
  rw [norm_def]; linarith [f.seminorm_nonneg]
theorem seminorm_le_norm (f : CircleFracSobolev s p F) : f.seminorm ≤ ‖f‖ := by
  rw [norm_def]; linarith [norm_nonneg f.toLp]

/-- Normed vector space structure on `CircleFracSobolev s p F`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] :
    NormedSpace 𝕜 (CircleFracSobolev s p F) where
  one_smul x := toLp_injective (one_smul 𝕜 x.toLp)
  mul_smul a b x := toLp_injective (mul_smul a b x.toLp)
  smul_zero a := toLp_injective (smul_zero a)
  smul_add a x y := toLp_injective (smul_add a x.toLp y.toLp)
  add_smul a b x := toLp_injective (add_smul a b x.toLp)
  zero_smul x := toLp_injective (zero_smul 𝕜 x.toLp)
  norm_smul_le c f := by
    change ‖(c • f).toLp‖ + (c • f).seminorm ≤ ‖c‖ * (‖f.toLp‖ + f.seminorm)
    rw [toLp_smul, norm_smul, seminorm_smul, mul_add]

/-- Scalar tower compatibility on `CircleFracSobolev s p F`. -/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [NormedSpace 𝕜₁ F] [NormedSpace 𝕜₂ F] [SMul 𝕜₁ 𝕜₂] [IsScalarTower 𝕜₁ 𝕜₂ F] :
    IsScalarTower 𝕜₁ 𝕜₂ (CircleFracSobolev s p F) where
  smul_assoc c₁ c₂ f := toLp_injective (smul_assoc c₁ c₂ f.toLp)

/-- Fatou-type energy finiteness from norm boundedness and strong `L^p` convergence of `toLp`. -/
theorem mem_of_bdd_tendsto_Lp {u : ℕ → CircleFracSobolev s p F} {M : ℝ}
    (hu_bdd : ∀ n, ‖u n‖ ≤ M)
    {g : Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi)))}
    (hg : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 g)) :
    gagliardoCircleESeminorm s p g ≠ ⊤ := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  obtain ⟨φ, -, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hu_bdd 0)
  have hfatou := gagliardoCircleESeminorm_liminf_le_of_ae_tendsto s (p := p)
    (fun k ↦ Lp.aestronglyMeasurable (u (φ k)).toLp) hφ_ae
  have hlim_le : liminf (fun k ↦ gagliardoCircleESeminorm s p (u (φ k)).toLp) atTop ≤
      ENNReal.ofReal (M ^ p) :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦
      ((u (φ k)).seminorm_le_iff hp hM0).mp ((u (φ k)).seminorm_le_norm.trans (hu_bdd _)))
      (by isBoundedDefault) (by isBoundedDefault)).trans_eq (liminf_const _)
  exact (hfatou.trans hlim_le |>.trans_lt ENNReal.ofReal_lt_top).ne

/-- Completeness of `CircleFracSobolev s p F` (`1 ≤ p < ∞`, `[CompleteSpace F]`). -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (CircleFracSobolev s p F) := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_lp : CauchySeq (fun n ↦ (u n).toLp) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn; rw [dist_eq_norm] at hmn ⊢
      simpa only [← toLp_sub] using (u m - u n).norm_toLp_le.trans_lt hmn
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu_lp
  obtain ⟨M, hM⟩ := hu.norm_bddAbove
  let f : CircleFracSobolev s p F := ⟨g, mem_of_bdd_tendsto_Lp (fun n ↦ hM ⟨n, rfl⟩) hg⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hsub_lp : Tendsto (fun k ↦ (u (k + N) - u m).toLp) atTop (𝓝 (f - u m).toLp) := by
    simp only [toLp_sub]; exact (hg.comp (tendsto_add_atTop_nat N)).sub_const (u m).toLp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hsub_lp).exists_seq_tendsto_ae
  have hnorm_le : ∀ k, ‖(u (φ k + N) - u m).toLp‖ + (u (φ k + N) - u m).seminorm ≤ ε / 2 :=
    fun k ↦ by
      have h := (hN (φ k + N) (Nat.le_add_left N (φ k)) m hm).le; rwa [dist_eq_norm, norm_def] at h
  have hlp_le : ‖(f - u m).toLp‖ ≤ ε / 2 :=
    le_of_tendsto (hsub_lp.comp hφ_mono.tendsto_atTop).norm
      (Eventually.of_forall fun k ↦ ((u (φ k + N) - u m).norm_toLp_le).trans (hnorm_le k))
  have hfatou := gagliardoCircleESeminorm_liminf_le_of_ae_tendsto s (p := p)
    (fun k ↦ Lp.aestronglyMeasurable (u (φ k + N) - u m).toLp) hφ_ae
  have hsem_le : (f - u m).seminorm ≤ ε / 2 - ‖(f - u m).toLp‖ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hev : ∀ᶠ k in atTop, ‖(f - u m).toLp‖ - δ ≤ ‖(u (φ k + N) - u m).toLp‖ :=
      ((hsub_lp.comp hφ_mono.tendsto_atTop).norm.eventually
        (Ioi_mem_nhds (by linarith))).mono fun _ hk ↦ hk.le
    set C : ℝ := ε / 2 - ‖(f - u m).toLp‖ + δ
    have hC0 : 0 ≤ C := by linarith [hlp_le, hδ, show C = ε / 2 - ‖(f - u m).toLp‖ + δ from rfl]
    have hlim_le : liminf (fun k ↦ gagliardoCircleESeminorm s p (u (φ k + N) - u m).toLp) atTop ≤
        ENNReal.ofReal (C ^ p) :=
      (liminf_le_liminf (hev.mono fun k hk ↦
        ((u (φ k + N) - u m).seminorm_le_iff hp hC0).mp
          (by linarith [hnorm_le k, hk, show C = ε / 2 - ‖(f - u m).toLp‖ + δ from rfl]))
        (by isBoundedDefault) (by isBoundedDefault)).trans_eq (liminf_const _)
    exact ((f - u m).seminorm_le_iff hp hC0).mpr (hfatou.trans hlim_le)
  rw [dist_comm, dist_eq_norm, norm_def]; linarith

end BanachSpace

/-! #### Inhabitants, nontriviality, and continuous linear maps -/

section Maps

/-- Constant function in `CircleFracSobolev s p F`. -/
def const (s p : ℝ) [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (c : F) :
    CircleFracSobolev s p F where
  toLp := Lp.const (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) c
  finite_energy := by
    have hcoe : (⇑(Lp.const (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) c) :
        AddCircle (2 * Real.pi) → F) =ᵐ[volume] fun _ ↦ c :=
      Lp.coeFn_const (p := ENNReal.ofReal p) (μ := volume) c
    rw [gagliardoCircleESeminorm_congr_ae s p hcoe,
      gagliardoCircleESeminorm_const s (zero_lt_one.trans_le Fact.out)]
    exact ENNReal.zero_ne_top
theorem const_def (s p : ℝ) [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (c : F) :
    (const s p c).toLp =
      Lp.const (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) c := rfl
@[simp, grind =] theorem toLp_const (s p : ℝ) [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] (c : F) : (const s p c).toLp =
      Lp.const (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) c := rfl
@[simp] theorem seminorm_const (s p : ℝ) [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] (c : F) : (const s p c).seminorm = 0 := by
  have hcoe : (⇑(Lp.const (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) c) :
      AddCircle (2 * Real.pi) → F) =ᵐ[volume] fun _ ↦ c :=
    Lp.coeFn_const (p := ENNReal.ofReal p) (μ := volume) c
  rw [seminorm_def, toLp_const, gagliardoCircleSeminorm_congr_ae s p hcoe,
    gagliardoCircleSeminorm_const s (zero_lt_one.trans_le Fact.out)]

/-- Nontriviality of `CircleFracSobolev s p F` when `F` is nontrivial. -/
instance instNontrivial {s p : ℝ} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F]
    [Nontrivial F] : Nontrivial (CircleFracSobolev s p F) := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  obtain ⟨c, hc⟩ := exists_ne (0 : F)
  refine ⟨⟨const s p c, 0, fun h ↦ ?_⟩⟩
  have hpos : 0 < ‖(const s p c).toLp‖ := by
    rw [toLp_const, Lp.norm_const (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) c
        (ENNReal.ofReal_pos.mpr hp).ne', measureReal_def, AddCircle.measure_univ,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, ENNReal.toReal_ofReal hp.le]
    exact mul_pos (norm_pos_iff.mpr hc) (Real.rpow_pos_of_pos Real.two_pi_pos _)
  rw [h, toLp_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- Non-constant canonical inhabitant `θ ↦ e^{iθ}` in `CircleFracSobolev s p ℂ`. -/
def toCircleChar (s p : ℝ) (hs0 : 0 < s) (hs1 : s < 1) [Fact (1 ≤ p)] :
    CircleFracSobolev s p ℂ :=
  mkOfMemLp (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ))
    (MemLp.of_bound
      (continuous_subtype_val.comp AddCircle.continuous_toCircle :
        Continuous fun θ : AddCircle (2 * Real.pi) ↦
          (AddCircle.toCircle θ : ℂ)).aestronglyMeasurable
      1 (ae_of_all _ fun θ ↦ (Circle.norm_coe (AddCircle.toCircle θ)).le))
    (by
      have hp1 : 1 ≤ p := Fact.out
      exact ((gagliardoCircleESeminorm_le_of_lipschitz hs0 hs1 hp1 zero_le_one fun ξ σ ↦ by
        simpa only [one_mul, ← circleChordDist_def] using
          circleChordDist_le_norm_sub ξ σ).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans_le hp1).le
            ENNReal.ofReal_ne_top).lt_top)).ne)
theorem toCircleChar_def (s p : ℝ) (hs0 : 0 < s) (hs1 : s < 1) [Fact (1 ≤ p)] :
    (toCircleChar s p hs0 hs1).toLp =
      (MemLp.of_bound
        (continuous_subtype_val.comp AddCircle.continuous_toCircle :
          Continuous fun θ : AddCircle (2 * Real.pi) ↦
            (AddCircle.toCircle θ : ℂ)).aestronglyMeasurable
        1 (ae_of_all _ fun θ ↦ (Circle.norm_coe (AddCircle.toCircle θ)).le)).toLp
        (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) := rfl
theorem toLp_toCircleChar (s p : ℝ) (hs0 : 0 < s) (hs1 : s < 1) [Fact (1 ≤ p)] :
    (toCircleChar s p hs0 hs1).toLp =ᵐ[volume]
      fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ) :=
  (MemLp.of_bound
    (continuous_subtype_val.comp AddCircle.continuous_toCircle :
      Continuous fun θ : AddCircle (2 * Real.pi) ↦
        (AddCircle.toCircle θ : ℂ)).aestronglyMeasurable
    1 (ae_of_all _ fun θ ↦ (Circle.norm_coe (AddCircle.toCircle θ)).le)).coeFn_toLp

/-- The canonical character `e^{iθ}` has strictly positive Gagliardo seminorm. -/
theorem seminorm_toCircleChar_pos {s p : ℝ} [Fact (1 ≤ p)] (hs0 : 0 < s) (hs1 : s < 1) :
    0 < (toCircleChar s p hs0 hs1).seminorm := by
  have hp : 0 < p := zero_lt_one.trans_le Fact.out; have h1sp : 0 ≤ 1 + s * p := by nlinarith
  let π₀ : AddCircle (2 * Real.pi) := (Real.pi : AddCircle (2 * Real.pi))
  have hcont : Continuous fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      circleChordDist z.1 z.2 :=
    ((continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).sub
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd))).norm
  have hval : circleChordDist 0 π₀ = 2 := by
    rw [show (0 : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) from rfl,
      circleChordDist_eq_two_mul_abs_sin, zero_sub, neg_div, Real.sin_neg, abs_neg,
      Real.sin_pi_div_two, abs_one, mul_one]
  have hmem0 : (0, π₀) ∈ {z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) |
      1 < circleChordDist z.1 z.2} := by dsimp; rw [hval]; norm_num
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    ((isOpen_lt continuous_const hcont).mem_nhds hmem0)
  have hU_pos : 0 < (volume : Measure (AddCircle (2 * Real.pi))) (interior U) :=
    isOpen_interior.measure_pos volume ⟨0, mem_interior_iff_mem_nhds.mpr hU⟩
  have hV_pos : 0 < (volume : Measure (AddCircle (2 * Real.pi))) (interior V) :=
    isOpen_interior.measure_pos volume ⟨π₀, mem_interior_iff_mem_nhds.mpr hV⟩
  let c₀ : ℝ≥0∞ := 1 / (2 : ℝ≥0∞) ^ (1 + s * p)
  have hc₀ : 0 < c₀ :=
    ENNReal.div_pos one_ne_zero (ENNReal.rpow_ne_top_of_nonneg h1sp (by norm_num))
  have he_pos : 0 < gagliardoCircleESeminorm s p
      (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) := by
    refine lt_of_lt_of_le (ENNReal.mul_pos hU_pos.ne' (ENNReal.mul_pos hV_pos.ne' hc₀.ne').ne') ?_
    rw [gagliardoCircleESeminorm_def]
    calc volume (interior U) * (volume (interior V) * c₀)
        = ∫⁻ _ in interior U, ∫⁻ _ in interior V, c₀ := by
          rw [setLIntegral_const, setLIntegral_const, mul_comm _ c₀, mul_comm]
      _ ≤ ∫⁻ ξ in interior U, ∫⁻ σ in interior V,
            ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ p /
              ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) := by
          refine setLIntegral_mono' isOpen_interior.measurableSet fun ξ hξ ↦
            setLIntegral_mono' isOpen_interior.measurableSet fun σ hσ ↦ ?_
          have hmem := hUV (Set.mk_mem_prod (interior_subset hξ) (interior_subset hσ))
          have h1le : (1 : ℝ≥0∞) ≤
              ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ := by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal
              (by exact_mod_cast (show (1 : ℝ) ≤ circleChordDist ξ σ from hmem.le))
          have hle2 : ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ≤ 2 := by
            rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
            exact ENNReal.ofReal_le_ofReal (circleChordDist_le_two ξ σ)
          exact ENNReal.div_le_div (ENNReal.one_le_rpow h1le hp) (ENNReal.rpow_le_rpow hle2 h1sp)
      _ ≤ ∫⁻ ξ, ∫⁻ σ, ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ p /
            ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p) :=
          (setLIntegral_le_lintegral _ _).trans
            (lintegral_mono fun _ ↦ setLIntegral_le_lintegral _ _)
  rw [seminorm_def, gagliardoCircleSeminorm_congr_ae s p (toLp_toCircleChar s p hs0 hs1),
    gagliardoCircleSeminorm_def]
  have hfin : gagliardoCircleESeminorm s p
      (fun θ : AddCircle (2 * Real.pi) ↦ (AddCircle.toCircle θ : ℂ)) ≠ ⊤ := by
    rw [← gagliardoCircleESeminorm_congr_ae s p (toLp_toCircleChar s p hs0 hs1)]
    exact (toCircleChar s p hs0 hs1).finite_energy
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos he_pos.ne' hfin) _

/-- Continuous `ℝ`-linear embedding `CircleFracSobolev s p F →L[ℝ] Lp F (ENNReal.ofReal p) volume`.
-/
def toLpCLM (s p : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Fact (1 ≤ p)] :
    CircleFracSobolev s p F →L[ℝ]
      Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) :=
  let L : CircleFracSobolev s p F →ₗ[ℝ]
      Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) :=
    { toFun := fun f ↦ f.toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous 1 fun f ↦ by
    change ‖f.toLp‖ ≤ 1 * ‖f‖; simpa only [one_mul] using f.norm_toLp_le
theorem toLpCLM_def {s p : ℝ} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : CircleFracSobolev s p F) : toLpCLM s p F f = f.toLp := rfl
@[simp, grind =] theorem toLpCLM_apply {s p : ℝ} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : CircleFracSobolev s p F) : toLpCLM s p F f = f.toLp := rfl
theorem norm_toLpCLM_apply_le {s p : ℝ} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : CircleFracSobolev s p F) : ‖toLpCLM s p F f‖ ≤ ‖f‖ := f.norm_toLp_le

/-- Continuous `ℂ`-linear embedding `CircleFracSobolev s p F →L[ℂ] Lp F (ENNReal.ofReal p) volume`.
-/
def toLpCLMComplex (s p : ℝ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Fact (1 ≤ p)] : CircleFracSobolev s p F →L[ℂ]
      Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) :=
  let L : CircleFracSobolev s p F →ₗ[ℂ]
      Lp F (ENNReal.ofReal p) (volume : Measure (AddCircle (2 * Real.pi))) :=
    { toFun := fun f ↦ f.toLp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  L.mkContinuous 1 fun f ↦ by
    change ‖f.toLp‖ ≤ 1 * ‖f‖; simpa only [one_mul] using f.norm_toLp_le
theorem toLpCLMComplex_def {s p : ℝ} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : CircleFracSobolev s p F) : toLpCLMComplex s p F f = f.toLp := rfl
@[simp, grind =] theorem toLpCLMComplex_apply {s p : ℝ} [Fact (1 ≤ p)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : CircleFracSobolev s p F) :
    toLpCLMComplex s p F f = f.toLp := rfl
theorem norm_toLpCLMComplex_apply_le {s p : ℝ} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (f : CircleFracSobolev s p F) : ‖toLpCLMComplex s p F f‖ ≤ ‖f‖ :=
  f.norm_toLp_le

private lemma gagliardoCircleESeminorm_comp_le {s p : ℝ} (hp : 0 ≤ p) {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] G) (u : AddCircle (2 * Real.pi) → E) :
    gagliardoCircleESeminorm s p (fun θ ↦ T (u θ)) ≤
      ENNReal.ofReal ‖T‖ ^ p * gagliardoCircleESeminorm s p u := by
  have hc : ENNReal.ofReal ‖T‖ ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top
  rw [gagliardoCircleESeminorm_def, gagliardoCircleESeminorm_def, ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun ξ ↦ ?_; rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun σ ↦ ?_; rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _; rw [← map_sub, ← ENNReal.mul_rpow_of_nonneg _ _ hp]
  refine ENNReal.rpow_le_rpow ?_ hp
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg T)]
  exact ENNReal.ofReal_le_ofReal (T.le_opNorm _)

/-- Pushforward of `CircleFracSobolev s p E` along a continuous `ℝ`-linear map `T : E →L[ℝ] G`. -/
def mapCLM (s p : ℝ) [Fact (1 ≤ p)] {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G) :
    CircleFracSobolev s p E →L[ℝ] CircleFracSobolev s p G :=
  let hp : 0 < p := zero_lt_one.trans_le Fact.out
  let hc : ENNReal.ofReal ‖T‖ ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  let L : CircleFracSobolev s p E →ₗ[ℝ] CircleFracSobolev s p G :=
    { toFun := fun f ↦ ⟨T.compLpL (ENNReal.ofReal p) volume f.toLp, by
        rw [gagliardoCircleESeminorm_congr_ae s p (T.coeFn_compLpL f.toLp)]
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc f.finite_energy)
          (gagliardoCircleESeminorm_comp_le hp.le T f.toLp)⟩
      map_add' := fun f g ↦ toLp_injective
        ((T.compLpL (ENNReal.ofReal p) volume).map_add f.toLp g.toLp)
      map_smul' := fun r f ↦ toLp_injective
        ((T.compLpL (ENNReal.ofReal p) volume).map_smul r f.toLp) }
  L.mkContinuous ‖T‖ fun f ↦ by
    have h1 : ‖T.compLpL (ENNReal.ofReal p) volume f.toLp‖ ≤ ‖T‖ * ‖f.toLp‖ :=
      ((T.compLpL (ENNReal.ofReal p) volume).le_opNorm f.toLp).trans
        (mul_le_mul_of_nonneg_right T.norm_compLpL_le (norm_nonneg _))
    have h2 : gagliardoCircleSeminorm s p (T.compLpL (ENNReal.ofReal p) volume f.toLp) ≤
        ‖T‖ * f.seminorm := by
      rw [gagliardoCircleSeminorm_congr_ae s p (T.coeFn_compLpL f.toLp),
        gagliardoCircleSeminorm_def]
      have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hc f.finite_energy)
        (gagliardoCircleESeminorm_comp_le hp.le T f.toLp)
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg T)] at hr
      exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hr (one_div_pos.mpr hp).le).trans_eq (by
        rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg T) p) ENNReal.toReal_nonneg,
          ← Real.rpow_mul (norm_nonneg T), mul_one_div_cancel hp.ne', Real.rpow_one,
          seminorm_def, gagliardoCircleSeminorm_def])
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_def, norm_def, mul_add]; exact add_le_add h1 h2
theorem mapCLM_def {s p : ℝ} [Fact (1 ≤ p)] {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] G)
    (f : CircleFracSobolev s p E) :
    (mapCLM s p T f).toLp = T.compLpL (ENNReal.ofReal p) volume f.toLp := rfl
@[simp, grind =] theorem toLp_mapCLM {s p : ℝ} [Fact (1 ≤ p)] {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] G) (f : CircleFracSobolev s p E) :
    (mapCLM s p T f).toLp = T.compLpL (ENNReal.ofReal p) volume f.toLp := rfl

/-- Continuous `ℝ`-linear real-part projection
`CircleFracSobolev s p ℂ →L[ℝ] CircleFracSobolev s p ℝ`. -/
def reCLM (s p : ℝ) [Fact (1 ≤ p)] : CircleFracSobolev s p ℂ →L[ℝ] CircleFracSobolev s p ℝ :=
  mapCLM s p Complex.reCLM
theorem reCLM_def {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℂ) :
    (reCLM s p f).toLp = Complex.reCLM.compLpL (ENNReal.ofReal p) volume f.toLp := rfl
@[simp, grind =] theorem toLp_reCLM {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℂ) :
    (reCLM s p f).toLp = Complex.reCLM.compLpL (ENNReal.ofReal p) volume f.toLp := rfl
theorem reCLM_apply_ae {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℂ) :
    (reCLM s p f).toLp =ᵐ[volume] fun θ ↦ (f.toLp θ).re := by
  rw [toLp_reCLM]; simpa only [Complex.reCLM_apply] using Complex.reCLM.coeFn_compLpL f.toLp

/-- Continuous `ℝ`-linear imaginary-part projection
`CircleFracSobolev s p ℂ →L[ℝ] CircleFracSobolev s p ℝ`. -/
def imCLM (s p : ℝ) [Fact (1 ≤ p)] : CircleFracSobolev s p ℂ →L[ℝ] CircleFracSobolev s p ℝ :=
  mapCLM s p Complex.imCLM
theorem imCLM_def {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℂ) :
    (imCLM s p f).toLp = Complex.imCLM.compLpL (ENNReal.ofReal p) volume f.toLp := rfl
@[simp, grind =] theorem toLp_imCLM {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℂ) :
    (imCLM s p f).toLp = Complex.imCLM.compLpL (ENNReal.ofReal p) volume f.toLp := rfl
theorem imCLM_apply_ae {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℂ) :
    (imCLM s p f).toLp =ᵐ[volume] fun θ ↦ (f.toLp θ).im := by
  rw [toLp_imCLM]; simpa only [Complex.imCLM_apply] using Complex.imCLM.coeFn_compLpL f.toLp

/-- Continuous `ℝ`-linear real-to-complex inclusion
`CircleFracSobolev s p ℝ →L[ℝ] CircleFracSobolev s p ℂ`. -/
def ofRealCLM (s p : ℝ) [Fact (1 ≤ p)] : CircleFracSobolev s p ℝ →L[ℝ] CircleFracSobolev s p ℂ :=
  mapCLM s p Complex.ofRealCLM
theorem ofRealCLM_def {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℝ) :
    (ofRealCLM s p f).toLp = Complex.ofRealCLM.compLpL (ENNReal.ofReal p) volume f.toLp := rfl
@[simp, grind =] theorem toLp_ofRealCLM {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℝ) :
    (ofRealCLM s p f).toLp = Complex.ofRealCLM.compLpL (ENNReal.ofReal p) volume f.toLp := rfl
theorem ofRealCLM_apply_ae {s p : ℝ} [Fact (1 ≤ p)] (f : CircleFracSobolev s p ℝ) :
    (ofRealCLM s p f).toLp =ᵐ[volume] fun θ ↦ (f.toLp θ : ℂ) := by
  rw [toLp_ofRealCLM]
  simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.coeFn_compLpL f.toLp

end Maps

/-! #### Reflexivity and weak sequential compactness (`1 < p < ∞`) -/

section Reflexive

private theorem prod_surjective_inclusionInDoubleDual {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (X × Y)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hX (Φ.comp ((ContinuousLinearMap.fst 𝕜 X Y).precomp 𝕜))
  obtain ⟨y, hy⟩ := hY (Φ.comp ((ContinuousLinearMap.snd 𝕜 X Y).precomp 𝕜))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl 𝕜 X Y)).comp (ContinuousLinearMap.fst 𝕜 X Y) +
      (f.comp (ContinuousLinearMap.inr 𝕜 X Y)).comp (ContinuousLinearMap.snd 𝕜 X Y) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
  have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl 𝕜 X Y))) hx
  have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr 𝕜 X Y))) hy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [NormedSpace.dual_def]; conv_rhs => rw [hf]; rw [map_add, ← h1, ← h2, ← map_add]; simp

/-- Reflexivity of `CircleFracSobolev s p F` (`1 < p < ∞`) when `F` is a uniformly convex real
Banach space. -/
theorem surjective_inclusionInDoubleDual {s p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [UniformConvexSpace F] [CompleteSpace F] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (CircleFracSobolev s p F)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let ν := circleProdMeasure s p; let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq : 1 < q := by simpa [q] using ENNReal.one_lt_ofReal.mpr hp
  have hdiff_mem : ∀ f : CircleFracSobolev s p F,
      MemLp (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ f.toLp z.1 - f.toLp z.2)
        q ν := fun f ↦ by
    have hm : AEStronglyMeasurable
        (fun z : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ f.toLp z.1 - f.toLp z.2) ν :=
      (((Lp.aestronglyMeasurable f.toLp).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).sub
        ((Lp.aestronglyMeasurable f.toLp).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mono_ac (withDensity_absolutelyContinuous _ _)
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp0.le,
      ← gagliardoCircleESeminorm_eq_lintegral_circleProdMeasure s p
          (Lp.aestronglyMeasurable f.toLp)]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le f.finite_energy
  let diffLp : CircleFracSobolev s p F → Lp F q ν := fun f ↦ (hdiff_mem f).toLp _
  have hdiff_norm : ∀ f : CircleFracSobolev s p F, ‖diffLp f‖ = f.seminorm := fun f ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hdiff_mem f).coeFn_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (hdiff_mem f).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      ← gagliardoCircleESeminorm_eq_lintegral_circleProdMeasure s p
          (Lp.aestronglyMeasurable f.toLp),
      ← ENNReal.toReal_rpow, seminorm_def, gagliardoCircleSeminorm_def]
  let ι : CircleFracSobolev s p F →ₗ[ℝ]
      (Lp F q (volume : Measure (AddCircle (2 * Real.pi))) × Lp F q ν) :=
    { toFun := fun f ↦ (f.toLp, diffLp f)
      map_add' := fun f g ↦ Prod.ext rfl (Lp.ext <| by
        filter_upwards [(hdiff_mem (f + g)).coeFn_toLp, Lp.coeFn_add (diffLp f) (diffLp g),
          (hdiff_mem f).coeFn_toLp, (hdiff_mem g).coeFn_toLp,
          (withDensity_absolutelyContinuous _ _).ae_eq
            (Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add f.toLp g.toLp)),
          (withDensity_absolutelyContinuous _ _).ae_eq
            (Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add f.toLp g.toLp))]
          with z hfg hadd hf hg h1 h2
        change (diffLp (f + g)) z = (diffLp f + diffLp g) z
        rw [show diffLp (f + g) = (hdiff_mem (f + g)).toLp _ from rfl, hfg, hadd,
          Pi.add_apply, hf, hg, toLp_add]
        simp only [Function.comp_apply, Pi.add_apply] at h1 h2; rw [h1, h2]; abel)
      map_smul' := fun r f ↦ Prod.ext (toLp_smul r f) (Lp.ext <| by
        filter_upwards [(hdiff_mem (r • f)).coeFn_toLp, Lp.coeFn_smul r (diffLp f),
          (hdiff_mem f).coeFn_toLp,
          (withDensity_absolutelyContinuous _ _).ae_eq
            (Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul r f.toLp)),
          (withDensity_absolutelyContinuous _ _).ae_eq
            (Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul r f.toLp))]
          with z hrf hsm hf h1 h2
        change (diffLp (r • f)) z = (r • diffLp f) z
        rw [show diffLp (r • f) = (hdiff_mem (r • f)).toLp _ from rfl, hrf, hsm,
          Pi.smul_apply, hf, toLp_smul]
        simp only [Function.comp_apply, Pi.smul_apply] at h1 h2; rw [h1, h2, smul_sub]) }
  have hι_le : ∀ f : CircleFracSobolev s p F, ‖ι f‖ ≤ 1 * ‖f‖ := fun f ↦ by
    rw [one_mul, Prod.norm_def, max_le_iff]
    exact ⟨f.norm_toLp_le, (hdiff_norm f).symm ▸ f.seminorm_le_norm⟩
  have hι_ge : ∀ f : CircleFracSobolev s p F, ‖f‖ ≤ 2 * ‖ι f‖ := fun f ↦ by
    rw [norm_def, Prod.norm_def, ← hdiff_norm f]
    change ‖f.toLp‖ + ‖diffLp f‖ ≤ 2 * max ‖f.toLp‖ ‖diffLp f‖
    linarith [le_max_left ‖f.toLp‖ ‖diffLp f‖, le_max_right ‖f.toLp‖ ‖diffLp f‖]
  have hι_inj : Function.Injective ι := fun f g h ↦ toLp_injective (congrArg Prod.fst h)
  have hanti : AntilipschitzWith 2 ι := AntilipschitzWith.of_le_mul_dist fun f g ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; simpa [NNReal.coe_ofNat] using hι_ge (f - g)
  have hclosed : IsClosed ((LinearMap.range ι : Submodule ℝ _) :
      Set (Lp F q (volume : Measure (AddCircle (2 * Real.pi))) × Lp F q ν)) := by
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range (AddMonoidHomClass.lipschitz_of_bound ι 1 hι_le).uniformContinuous
  let elin := LinearEquiv.ofInjective ι hι_inj
  let e : CircleFracSobolev s p F ≃L[ℝ] LinearMap.range ι :=
    elin.toContinuousLinearEquivOfBounds 1 2 hι_le fun ⟨y, f, hf⟩ ↦ by
      rw [elin.symm_apply_eq.mpr (Subtype.ext hf.symm)]
      exact (hι_ge f).trans_eq (by rw [hf]; rfl)
  exact e.surjective_inclusionInDoubleDual_iff.mpr
    ((LinearMap.range ι).surjective_inclusionInDoubleDual hclosed
      (prod_surjective_inclusionInDoubleDual
        (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq ENNReal.ofReal_ne_top)
        (MeasureTheory.Lp.surjective_inclusionInDoubleDual hq ENNReal.ofReal_ne_top)))

/-- Every norm-bounded subset of `CircleFracSobolev s p F` (`1 < p < ∞`) has weakly compact
closure. -/
theorem isCompact_closure_toWeakSpace {s p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [UniformConvexSpace F] [CompleteSpace F]
    {S : Set (CircleFracSobolev s p F)} (hS : IsBounded S) :
    IsCompact (closure (toWeakSpace ℝ (CircleFracSobolev s p F) '' S)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded (surjective_inclusionInDoubleDual hp) hS

/-- Weak sequential compactness of `CircleFracSobolev s p F` (`1 < p < ∞`). -/
theorem exists_subseq_tendsto_toWeakSpace {s p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [UniformConvexSpace F] [CompleteSpace F]
    {u : ℕ → CircleFracSobolev s p F} (hu : IsBounded (range u)) :
    ∃ f : CircleFracSobolev s p F, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (CircleFracSobolev s p F) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (CircleFracSobolev s p F) f)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (𝕜 := ℝ) (E := CircleFracSobolev s p F)
    (isCompact_closure_toWeakSpace hp hu) (fun n ↦ mem_range_self n)

end Reflexive

end CircleFracSobolev

/-! ### Fractional Poincaré inequality on `AddCircle (2 * Real.pi)` -/

section Poincare

/-- The mean value `(2 * π)⁻¹ • ∫ θ, u θ` on `AddCircle (2 * Real.pi)`. -/
def circleMean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : AddCircle (2 * Real.pi) → F) : F :=
  (2 * Real.pi)⁻¹ • ∫ θ : AddCircle (2 * Real.pi), u θ
theorem circleMean_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : AddCircle (2 * Real.pi) → F) :
    circleMean u = (2 * Real.pi)⁻¹ • ∫ θ : AddCircle (2 * Real.pi), u θ := rfl
theorem circleMean_congr_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : AddCircle (2 * Real.pi) → F} (h : u =ᵐ[volume] v) :
    circleMean u = circleMean v := by simp only [circleMean_def, integral_congr_ae h]
@[simp] theorem circleMean_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (c : F) : circleMean (fun _ : AddCircle (2 * Real.pi) ↦ c) = c := by
  rw [circleMean_def, integral_const, measureReal_def, AddCircle.measure_univ,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, inv_smul_smul₀ Real.two_pi_pos.ne']

/-- Fractional Poincaré constant `(2 ^ (1 + s * p) / (2 * Real.pi)) ^ (1 / p)` on the circle. -/
def circlePoincareConst (s p : ℝ) : ℝ := (2 ^ (1 + s * p) / (2 * Real.pi)) ^ (1 / p)
theorem circlePoincareConst_def (s p : ℝ) :
    circlePoincareConst s p = (2 ^ (1 + s * p) / (2 * Real.pi)) ^ (1 / p) := rfl
theorem circlePoincareConst_pos (s p : ℝ) : 0 < circlePoincareConst s p :=
  Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) Real.two_pi_pos) _

/-- **Fractional Poincaré inequality (`eLpNorm` form)** on `AddCircle (2 * Real.pi)`. -/
theorem eLpNorm_sub_circleMean_le {s p : ℝ} (hp : 1 ≤ p) (hsp : 0 ≤ 1 + s * p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {u : AddCircle (2 * Real.pi) → F} (hu : MemLp u (ENNReal.ofReal p) volume) :
    eLpNorm (fun θ ↦ u θ - circleMean u) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (circlePoincareConst s p) * gagliardoCircleESeminorm s p u ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq1 : 1 ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hu_int : Integrable u volume := hu.integrable hq1
  have hpt : ∀ ξ : AddCircle (2 * Real.pi),
      ‖u ξ - circleMean u‖ₑ ^ p ≤
        (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ σ : AddCircle (2 * Real.pi), ‖u ξ - u σ‖ₑ ^ p :=
    fun ξ ↦ by
      have hdiff_eq : u ξ - circleMean u = (2 * Real.pi)⁻¹ • ∫ σ, (u ξ - u σ) := by
        rw [integral_sub (integrable_const _) hu_int, integral_const, measureReal_def,
          AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_sub,
          inv_smul_smul₀ Real.two_pi_pos.ne', circleMean_def]
      have hen_le : ‖u ξ - circleMean u‖ₑ ≤
          (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ σ, ‖u ξ - u σ‖ₑ := by
        rw [hdiff_eq, eNorm_smul, ← ofReal_norm,
          Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le),
          ENNReal.ofReal_inv_of_pos Real.two_pi_pos]
        exact mul_le_mul_of_nonneg_left (eNorm_integral_le_lintegral_eNorm _) zero_le
      have hpow_int : (∫⁻ σ, ‖u ξ - u σ‖ₑ) ^ p ≤
          ENNReal.ofReal (2 * Real.pi) ^ (p - 1) * ∫⁻ σ, ‖u ξ - u σ‖ₑ ^ p := by
        rcases eq_or_lt_of_le hp with rfl | hp_lt
        · simp
        · let q := Real.conjExponent p; have hpq := Real.HolderConjugate.conjExponent hp_lt
          have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
            (f := fun σ ↦ ‖u ξ - u σ‖ₑ) (g := fun _ ↦ 1)
            (aestronglyMeasurable_const.sub hu.aestronglyMeasurable).eNorm aemeasurable_const
          simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
            AddCircle.measure_univ] at hhol
          have hrp := ENNReal.rpow_le_rpow hhol hp0.le
          have hinv : 1 / q = 1 - 1 / p := by
            have := hpq.inv_add_inv_eq_one; simp only [one_div] at this ⊢; linarith
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one, hinv,
            show (1 - 1 / p) * p = p - 1 by field_simp [hp0.ne']] at hrp
          exact hrp.trans_eq (mul_comm _ _)
      refine ((ENNReal.rpow_le_rpow hen_le hp0.le).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)).trans
          ((mul_le_mul_of_nonneg_left hpow_int zero_le).trans_eq ?_)
      rw [← mul_assoc, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top,
        show (-1 : ℝ) * p + (p - 1) = -1 by ring, ENNReal.rpow_neg_one]
  have hchord_bd : ∀ ξ σ : AddCircle (2 * Real.pi), ‖u ξ - u σ‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ (1 + s * p) *
      (‖u ξ - u σ‖ₑ ^ p /
        ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)) := fun ξ σ ↦ by
    set d : ℝ≥0∞ := ‖(AddCircle.toCircle ξ : ℂ) - (AddCircle.toCircle σ : ℂ)‖ₑ ^ (1 + s * p)
    set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 + s * p)
    have hdc : d ≤ c := ENNReal.rpow_le_rpow (by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (circleChordDist_le_two ξ σ)) hsp
    have hc0 : c ≠ 0 := (ENNReal.rpow_pos (by norm_num) ENNReal.ofNat_ne_top).ne'
    by_cases ha : ‖u ξ - u σ‖ₑ ^ p = 0
    · simp [ha]
    by_cases hd0 : d = 0
    · simp [hd0, ENNReal.div_zero ha, ENNReal.mul_top hc0]
    have hd_top : d ≠ ⊤ :=
      (hdc.trans_lt (ENNReal.rpow_ne_top_of_nonneg hsp (by norm_num)).lt_top).ne
    exact (ENNReal.mul_div_cancel hd0 hd_top).symm.trans_le (mul_le_mul_of_nonneg_right hdc zero_le)
  have hint_bd : ∫⁻ ξ, ‖u ξ - circleMean u‖ₑ ^ p ≤
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ * (2 : ℝ≥0∞) ^ (1 + s * p)) *
        gagliardoCircleESeminorm s p u := by
    rw [gagliardoCircleESeminorm_def, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne')
      (ENNReal.rpow_ne_top_of_nonneg hsp (by norm_num)))]
    refine lintegral_mono fun ξ ↦ (hpt ξ).trans ?_; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hsp (by norm_num))]
    exact lintegral_mono (hchord_bd ξ)
  have hsub_meas : AEStronglyMeasurable (fun θ ↦ u θ - circleMean u) volume :=
    hu.aestronglyMeasurable.sub (aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ ↦ circleMean u) volume)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hsub_meas, ENNReal.toReal_ofReal hp0.le]
  refine (ENNReal.rpow_le_rpow hint_bd (one_div_pos.mpr hp0).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le]; congr 1
  rw [← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_ofNat,
    ENNReal.ofReal_rpow_of_pos zero_lt_two, ← ENNReal.ofReal_div_of_pos Real.two_pi_pos,
    ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos zero_lt_two _) Real.two_pi_pos),
    circlePoincareConst_def]

/-- **Fractional Poincaré inequality** on `CircleFracSobolev s p F`. -/
theorem CircleFracSobolev.norm_toLp_sub_circleMean_le {s p : ℝ} [Fact (1 ≤ p)]
    (hsp : 0 ≤ 1 + s * p) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : CircleFracSobolev s p F) :
    ‖f.toLp - Lp.const (ENNReal.ofReal p) volume (circleMean f.toLp)‖ ≤
      circlePoincareConst s p * f.seminorm := by
  have hp1 : (1 : ℝ) ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hle := eLpNorm_sub_circleMean_le (s := s) hp1 hsp (Lp.memLp f.toLp)
  have hae : (fun θ ↦ (f.toLp - Lp.const (ENNReal.ofReal p)
        (volume : Measure (AddCircle (2 * Real.pi))) (circleMean f.toLp)) θ) =ᵐ[volume]
      fun θ ↦ f.toLp θ - circleMean f.toLp := by
    filter_upwards [Lp.coeFn_sub f.toLp (Lp.const (ENNReal.ofReal p)
        (volume : Measure (AddCircle (2 * Real.pi))) (circleMean f.toLp)),
      Lp.coeFn_const (p := ENNReal.ofReal p) (μ := (volume : Measure (AddCircle (2 * Real.pi))))
        (circleMean f.toLp)] with θ h1 h2
    rw [h1, Pi.sub_apply, h2, Function.const_apply]
  have hrhs_fin : ENNReal.ofReal (circlePoincareConst s p) *
      gagliardoCircleESeminorm s p f.toLp ^ (1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le f.finite_energy)
  have hreal := ENNReal.toReal_mono hrhs_fin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (circlePoincareConst_pos s p).le,
    ← ENNReal.toReal_rpow, ← gagliardoCircleSeminorm_def, ← CircleFracSobolev.seminorm_def,
    ← eLpNorm_congr_ae hae, ← Lp.norm_def] at hreal

end Poincare

end Complex
