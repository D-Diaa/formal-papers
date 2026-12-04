module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularForms.Congruence.HolomorphicProjection
public import PaperLib.NumberTheory.ModularForms.Congruence.HalfWeightTheta
public import PaperLib.NumberTheory.ModularForms.Congruence.RatInt
public import TauCeti.NumberTheory.HurwitzClassNumber

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Zagier's Weight-$3/2$ Hurwitz Eisenstein Series and $\Gamma_0(4)$ Modularity

This module constructs Zagier's weight-$3/2$ non-holomorphic Hurwitz Eisenstein series
$E_{3/2}(\tau)$ (`PaperLib.ModularForm.zagierEisensteinSeries`) as the sum of its holomorphic
class-number generating series `PaperLib.ModularForm.zagierHolPart` and its incomplete-Gamma
non-holomorphic completion `PaperLib.ModularForm.zagierNonholPart`, proves its analytic
convergence, holomorphy, periodicity, cusp asymptotics, base cases, and $S$-sharpness
counterexample, and registers the canonical pillar megatheorem
`PaperLib.ModularForm.zagier_hurwitzEisenstein_modular`.

## Main declarations

- Definitions & analytic theory:
  `PaperLib.ModularForm.zagierHolPart`, `PaperLib.ModularForm.zagierNonholPart`,
  `PaperLib.ModularForm.zagierEisensteinSeries`,
  `PaperLib.ModularForm.norm_hurwitzClassNumber_le`,
  `PaperLib.ModularForm.summable_zagierHolPart`,
  `PaperLib.ModularForm.zagierHolPart_mdifferentiable`,
  `PaperLib.ModularForm.zagierHolPart_continuous`, `PaperLib.ModularForm.zagierHolPart_periodic`,
  `PaperLib.ModularForm.zagierHolPart_isBoundedAtImInfty`,
  `PaperLib.ModularForm.qExpansion_zagierHolPart_coeff`,
  `PaperLib.ModularForm.upperIncompleteGamma_neg_half_le`,
  `PaperLib.ModularForm.norm_zagierNonholTerm_le_geom`,
  `PaperLib.ModularForm.summable_zagierNonholPart`,
  `PaperLib.ModularForm.zagierNonholPart_continuous`,
  `PaperLib.ModularForm.zagierNonholPart_periodic`,
  `PaperLib.ModularForm.zagierNonholPart_asymptotic`,
  `PaperLib.ModularForm.zagierEisensteinSeries_continuous`,
  `PaperLib.ModularForm.zagierEisensteinSeries_periodic`,
  `PaperLib.ModularForm.progProj_isBoundedAtImInfty`,
  `PaperLib.ModularForm.zagierEisensteinSeries_holPart_qExpansion_progProj`.
- Base cases & sharpness witnesses:
  `PaperLib.ModularForm.zagierEisensteinSeries_T_smul`,
  `PaperLib.ModularForm.zagierEisensteinSeries_neg_one_smul`,
  `PaperLib.ModularForm.zagierEisensteinSeries_slash_one_asymptotic`,
  `PaperLib.ModularForm.zagierHolPart_qExpansion_coeffs_small`,
  `PaperLib.ModularForm.zagierNonholPart_I_ne_zero`,
  `PaperLib.ModularForm.zagierEisensteinSeries_ne_zagierHolPart`,
  `PaperLib.ModularForm.zagierEisensteinSeries_not_S_modular_fourth_root`.
- Canonical megatheorem pillar:
  `PaperLib.ModularForm.zagier_hurwitzEisenstein_modular`.
-/

public noncomputable section

open Asymptotics Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup MeasureTheory
open Real Set
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups ModularForm Topology

open ModularForm

namespace PaperLib.ModularForm

/-! ### 1. Zagier's Weight-$3/2$ Hurwitz Eisenstein Series -/

section HurwitzEisensteinDef

/-- The holomorphic part $\sum_{D=0}^\infty H(D) q^D$ of Zagier's weight-$3/2$ Eisenstein
series. -/
def zagierHolPart (τ : ℍ) : ℂ :=
  ∑' D : ℕ, (TauCeti.hurwitzClassNumber D : ℂ) * cexp (2 * π * I * (D : ℂ) * (τ : ℂ))

/-- Defining formula for `PaperLib.ModularForm.zagierHolPart`. -/
theorem zagierHolPart_def (τ : ℍ) :
    zagierHolPart τ =
      ∑' D : ℕ, (TauCeti.hurwitzClassNumber D : ℂ) * cexp (2 * π * I * (D : ℂ) * (τ : ℂ)) := by
  rfl

/-- The non-holomorphic part of Zagier's weight-$3/2$ Eisenstein series. -/
def zagierNonholPart (τ : ℍ) : ℂ :=
  ((1 / (8 * π) : ℝ) : ℂ) * ((τ.im ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
    ((1 / (4 * Real.sqrt π) : ℝ) : ℂ) * ∑' m : ℕ,
      if m = 0 then 0
      else (m : ℂ) *
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
        cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))

/-- Defining formula for `PaperLib.ModularForm.zagierNonholPart`. -/
theorem zagierNonholPart_def (τ : ℍ) :
    zagierNonholPart τ =
      ((1 / (8 * π) : ℝ) : ℂ) * ((τ.im ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
        ((1 / (4 * Real.sqrt π) : ℝ) : ℂ) * ∑' m : ℕ,
          if m = 0 then 0
          else (m : ℂ) *
            (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
            cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ)) := by
  rfl

/-- Zagier's weight-$3/2$ non-holomorphic Hurwitz Eisenstein series $E_{3/2}$. -/
def zagierEisensteinSeries (τ : ℍ) : ℂ :=
  zagierHolPart τ + zagierNonholPart τ

/-- Defining formula for `PaperLib.ModularForm.zagierEisensteinSeries`. -/
theorem zagierEisensteinSeries_def (τ : ℍ) :
    zagierEisensteinSeries τ = zagierHolPart τ + zagierNonholPart τ := by
  rfl

private lemma reducedFormWeight_bounds (f : TauCeti.BinaryQuadraticForm ℤ) :
    0 ≤ TauCeti.reducedFormWeight f ∧ TauCeti.reducedFormWeight f ≤ 1 := by
  obtain ⟨a, b, c⟩ := f
  by_cases h1 : b = 0 ∧ a = c
  · obtain ⟨rfl, rfl⟩ := h1
    rw [TauCeti.reducedFormWeight_self_zero_self]; constructor <;> norm_num
  · by_cases h2 : a = b ∧ b = c
    · obtain ⟨rfl, rfl⟩ := h2
      by_cases ha0 : a = 0
      · subst ha0; exact absurd ⟨rfl, rfl⟩ h1
      · rw [TauCeti.reducedFormWeight_self_self_self ha0]; constructor <;> norm_num
    · rw [TauCeti.reducedFormWeight_eq_one h1 h2]; norm_num

/-- Elementary polynomial bound `‖(TauCeti.hurwitzClassNumber D : ℂ)‖ ≤ (D + 1) * (2 * D + 1)`
valid for every `D : ℕ`. -/
theorem norm_hurwitzClassNumber_le (D : ℕ) :
    ‖(TauCeti.hurwitzClassNumber D : ℂ)‖ ≤ ((D : ℝ) + 1) * (2 * (D : ℝ) + 1) := by
  rcases eq_or_ne D 0 with rfl | hD
  · rw [TauCeti.hurwitzClassNumber_zero]; norm_num
  · let box : Finset (ℤ × ℤ) := Finset.Icc 1 (D : ℤ) ×ˢ Finset.Icc (-(D : ℤ)) (D : ℤ)
    have hmap : ∀ f ∈ TauCeti.reducedForms D, (f.a, f.b) ∈ box := by
      intro f hf
      obtain ⟨hd, hred⟩ := (TauCeti.mem_reducedForms hD).mp hf
      have ha_pos : 0 < f.a := TauCeti.a_pos_of_mem_reducedForms hf
      obtain ⟨hba, hac, -⟩ := (TauCeti.isReducedForm_iff).mp hred
      have hdisc : f.b ^ 2 - 4 * f.a * f.c = -(D : ℤ) := by
        simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using hd
      have hbb : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos ha_pos] using hba)
      have h3ac : 3 * (f.a * f.c) ≤ (D : ℤ) := by nlinarith
      have hc_le : f.c ≤ (D : ℤ) := by nlinarith
      have ha_le : f.a ≤ (D : ℤ) := hac.trans hc_le
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ha_le⟩,
        Finset.mem_Icc.mpr (abs_le.mp (hba.trans ha_le))⟩
    have hinj : Set.InjOn (fun f : TauCeti.BinaryQuadraticForm ℤ ↦ (f.a, f.b))
        (TauCeti.reducedForms D) := by
      intro f hf g hg hfg
      have ha_eq : f.a = g.a := congrArg Prod.fst hfg
      have hb_eq : f.b = g.b := congrArg Prod.snd hfg
      have hf_disc := ((TauCeti.mem_reducedForms hD).mp hf).1
      have hg_disc := ((TauCeti.mem_reducedForms hD).mp hg).1
      have ha_pos : 0 < f.a := TauCeti.a_pos_of_mem_reducedForms hf
      have h4ac : 4 * f.a * f.c = 4 * f.a * g.c := by
        rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hf_disc hg_disc
        rw [hb_eq] at hf_disc; rw [← ha_eq] at hg_disc; linarith
      exact TauCeti.BinaryQuadraticForm.ext ha_eq hb_eq
        (mul_left_cancel₀ (mul_ne_zero (by norm_num) ha_pos.ne') h4ac)
    have hcard : (TauCeti.reducedForms D).card ≤ D * (2 * D + 1) := by
      have h1 := Finset.card_le_card_of_injOn _ hmap hinj
      have h2 : box.card = D * (2 * D + 1) := by
        simp only [box, Finset.card_product, Int.card_Icc]
        rw [show ((D : ℤ) + 1 - 1).toNat = D by omega,
          show ((D : ℤ) + 1 - -(D : ℤ)).toNat = 2 * D + 1 by omega]
      exact h1.trans_eq h2
    have hnn : (0 : ℚ) ≤ TauCeti.hurwitzClassNumber D := by
      rw [TauCeti.hurwitzClassNumber_of_ne_zero hD]
      exact Finset.sum_nonneg fun f _ ↦ (reducedFormWeight_bounds f).1
    have hleQ : TauCeti.hurwitzClassNumber D ≤ ((D + 1) * (2 * D + 1) : ℕ) := by
      rw [TauCeti.hurwitzClassNumber_of_ne_zero hD]
      calc ∑ f ∈ TauCeti.reducedForms D, TauCeti.reducedFormWeight f
          ≤ ∑ _f ∈ TauCeti.reducedForms D, (1 : ℚ) :=
            Finset.sum_le_sum fun f _ ↦ (reducedFormWeight_bounds f).2
        _ = ((TauCeti.reducedForms D).card : ℚ) := by simp
        _ ≤ ((D * (2 * D + 1) : ℕ) : ℚ) := by exact_mod_cast hcard
        _ ≤ (((D + 1) * (2 * D + 1) : ℕ) : ℚ) := by
            exact_mod_cast Nat.mul_le_mul_right (2 * D + 1) (Nat.le_succ D)
    have hnorm : ‖(TauCeti.hurwitzClassNumber D : ℂ)‖ = ((TauCeti.hurwitzClassNumber D : ℝ)) := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real,
        Real.norm_of_nonneg (Rat.cast_nonneg.mpr hnn)]
    rw [hnorm]; exact_mod_cast hleQ

private lemma re_two_pi_I_mul (r : ℝ) (z : ℂ) :
    (2 * (π : ℂ) * I * (r : ℂ) * z).re = -2 * π * r * z.im := by
  rw [show (2 : ℂ) * π * I * (r : ℂ) * z = (((2 * π * r : ℝ) : ℂ) * z) * I by
      push_cast; ring,
    Complex.mul_I_re, Complex.im_ofReal_mul]
  ring

private lemma summable_poly_mul_exp {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Summable (fun D : ℕ ↦
      (((D : ℝ) + 1) * (2 * (D : ℝ) + 1)) * Real.exp (-2 * π * (D : ℝ) * y₀)) := by
  let r : ℝ := Real.exp (-2 * π * y₀)
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos]
  have heq : (fun D : ℕ ↦
        (((D : ℝ) + 1) * (2 * (D : ℝ) + 1)) * Real.exp (-2 * π * (D : ℝ) * y₀)) =
      fun D : ℕ ↦ 2 * ((D : ℝ) ^ 2 * r ^ D) + 3 * ((D : ℝ) ^ 1 * r ^ D) + r ^ D := by
    ext D
    rw [show Real.exp (-2 * π * (D : ℝ) * y₀) = r ^ D by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    ring
  rw [heq]
  exact (((summable_pow_mul_geometric_of_norm_lt_one 2 hr_norm).mul_left 2).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr_norm).mul_left 3)).add
    (summable_geometric_of_norm_lt_one hr_norm)

private lemma norm_zagierHolTerm_le (D : ℕ) {w : ℂ} {y₀ : ℝ} (hy₀ : y₀ ≤ w.im) :
    ‖(TauCeti.hurwitzClassNumber D : ℂ) * cexp (2 * π * I * (D : ℂ) * w)‖ ≤
      (((D : ℝ) + 1) * (2 * (D : ℝ) + 1)) * Real.exp (-2 * π * (D : ℝ) * y₀) := by
  rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_natCast, re_two_pi_I_mul (D : ℝ) w]
  exact mul_le_mul (norm_hurwitzClassNumber_le D)
    (Real.exp_le_exp.mpr (by
      have h2piD : 0 ≤ 2 * π * (D : ℝ) := by positivity
      nlinarith))
    (Real.exp_pos _).le (by positivity)

/-- Summability of the defining series of `PaperLib.ModularForm.zagierHolPart` on `ℍ`. -/
theorem summable_zagierHolPart (τ : ℍ) :
    Summable (fun D : ℕ ↦
      (TauCeti.hurwitzClassNumber D : ℂ) * cexp (2 * π * I * (D : ℂ) * (τ : ℂ))) :=
  (summable_poly_mul_exp τ.im_pos).of_norm_bounded fun D ↦ norm_zagierHolTerm_le D le_rfl

/-- `PaperLib.ModularForm.zagierHolPart` is holomorphic on `ℍ`. -/
theorem zagierHolPart_mdifferentiable : MDiff zagierHolPart := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro w₀ hw₀
  let y₀ : ℝ := w₀.im / 2
  change 0 < w₀.im at hw₀
  have hy₀ : 0 < y₀ := half_pos hw₀
  have hball_sub : Metric.ball w₀ y₀ ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    have him : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have hlt :=
      (abs_lt.mp (him.trans_lt (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw))).1
    dsimp only [y₀] at hlt; change 0 < w.im; linarith
  have hdiff : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' D : ℕ,
        (TauCeti.hurwitzClassNumber D : ℂ) * cexp (2 * π * I * (D : ℂ) * w))
      (Metric.ball w₀ y₀) := by
    refine differentiableOn_tsum_of_summable_norm (summable_poly_mul_exp hy₀)
      (fun D ↦ by fun_prop) Metric.isOpen_ball fun D w hw ↦ ?_
    have him : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have hlt :=
      (abs_lt.mp (him.trans_lt (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw))).1
    have hge : y₀ ≤ w.im := by dsimp only [y₀] at hlt ⊢; linarith
    exact norm_zagierHolTerm_le D hge
  have hcongr : Set.EqOn (zagierHolPart ∘ UpperHalfPlane.ofComplex)
      (fun w : ℂ ↦ ∑' D : ℕ,
        (TauCeti.hurwitzClassNumber D : ℂ) * cexp (2 * π * I * (D : ℂ) * w))
      (Metric.ball w₀ y₀) := fun w hw ↦ by
    simp only [Function.comp_apply, zagierHolPart_def,
      UpperHalfPlane.ofComplex_apply_of_im_pos (hball_sub hw)]
  exact ((hdiff.congr hcongr).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hy₀))).differentiableWithinAt

/-- `PaperLib.ModularForm.zagierHolPart` is continuous on `ℍ`. -/
theorem zagierHolPart_continuous : Continuous zagierHolPart :=
  zagierHolPart_mdifferentiable.continuous

/-- `PaperLib.ModularForm.zagierHolPart` is `1`-periodic on `ℍ`. -/
@[simp, grind =]
theorem zagierHolPart_periodic (τ : ℍ) : zagierHolPart ((1 : ℝ) +ᵥ τ) = zagierHolPart τ := by
  rw [zagierHolPart_def, zagierHolPart_def]
  refine tsum_congr fun D ↦ ?_
  rw [UpperHalfPlane.coe_vadd, show 2 * π * I * (D : ℂ) * (((1 : ℝ) : ℂ) + (τ : ℂ)) =
      2 * π * I * (D : ℂ) * (τ : ℂ) + (D : ℤ) * (2 * π * I) by push_cast; ring,
    cexp_add_int_mul_two_pi_I]

/-- `PaperLib.ModularForm.zagierHolPart ∘ ofComplex` is `1`-periodic on `ℂ`. -/
theorem zagierHolPart_periodic_comp_ofComplex :
    Function.Periodic (zagierHolPart ∘ UpperHalfPlane.ofComplex) 1 :=
  UpperHalfPlane.periodic_comp_ofComplex zagierHolPart_periodic

private lemma hasSum_qExpansion_zagierHolPart (τ : ℍ) :
    HasSum (fun D : ℕ ↦
      (TauCeti.hurwitzClassNumber D : ℂ) • Function.Periodic.qParam (1 : ℝ) (τ : ℂ) ^ D)
      (zagierHolPart τ) := by
  refine (summable_zagierHolPart τ).hasSum.congr_fun fun D ↦ ?_
  rw [smul_eq_mul, Function.Periodic.qParam, ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 2; ring

/-- `PaperLib.ModularForm.zagierHolPart` is bounded at `i∞`. -/
theorem zagierHolPart_isBoundedAtImInfty : IsBoundedAtImInfty zagierHolPart :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos hasSum_qExpansion_zagierHolPart

/-- The `D`-th `q`-expansion coefficient of `PaperLib.ModularForm.zagierHolPart` is
`(TauCeti.hurwitzClassNumber D : ℂ)`. -/
@[simp, grind =]
theorem qExpansion_zagierHolPart_coeff (D : ℕ) :
    (UpperHalfPlane.qExpansion 1 zagierHolPart).coeff D = (TauCeti.hurwitzClassNumber D : ℂ) := by
  have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 zagierHolPart) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos zagierHolPart_periodic_comp_ofComplex
      zagierHolPart_mdifferentiable zagierHolPart_isBoundedAtImInfty
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana
    hasSum_qExpansion_zagierHolPart D).symm

/-- Upper incomplete Gamma bound at $-1/2$: $\Gamma(-1/2, A) \le 2 A^{-1/2} e^{-A}$ for $A > 0$. -/
theorem upperIncompleteGamma_neg_half_le {A : ℝ} (hA : 0 < A) :
    Real.upperIncompleteGamma (-(1 / 2 : ℝ)) A ≤ 2 * (Real.sqrt A)⁻¹ * Real.exp (-A) := by
  have h := Real.upperIncompleteGamma_add_one_of_pos_right (-(1 / 2 : ℝ)) hA
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num, Real.rpow_neg hA.le,
    ← Real.sqrt_eq_rpow] at h
  linarith [Real.upperIncompleteGamma_nonneg (1 / 2 : ℝ) A]

private lemma norm_zagierNonholTerm_le (m : ℕ) (τ : ℍ) :
    ‖if m = 0 then (0 : ℂ)
      else (m : ℂ) *
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
        cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))‖ ≤
      (Real.sqrt π * Real.sqrt τ.im)⁻¹ * Real.exp (-2 * π * (m : ℝ) ^ 2 * τ.im) := by
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte, norm_zero]; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hA : 0 < 4 * π * (m : ℝ) ^ 2 * τ.im := by positivity [Real.pi_pos, τ.im_pos]
    have hsqrtA : Real.sqrt (4 * π * (m : ℝ) ^ 2 * τ.im) =
        2 * Real.sqrt π * (m : ℝ) * Real.sqrt τ.im := by
      rw [show 4 * π * (m : ℝ) ^ 2 * τ.im = (2 * Real.sqrt π * (m : ℝ)) ^ 2 * τ.im by
            rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hΓ := (upperIncompleteGamma_neg_half_le hA).trans_eq (by rw [hsqrtA])
    have hnorm_cexp : ‖cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))‖ =
        Real.exp (2 * π * (m : ℝ) ^ 2 * τ.im) := by
      rw [Complex.norm_exp, show -2 * (π : ℂ) * I * ((m : ℂ) ^ 2) * (τ : ℂ) =
          2 * π * I * (((-((m : ℝ) ^ 2) : ℝ) : ℂ)) * (τ : ℂ) by push_cast; ring,
        re_two_pi_I_mul, UpperHalfPlane.coe_im]
      congr 1; ring
    rw [ite_eq_right hm, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (Real.upperIncompleteGamma_nonneg _ _), hnorm_cexp]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ hm_pos.le)
      (Real.exp_pos _).le).trans_eq ?_
    have hexp_mul : Real.exp (-(4 * π * (m : ℝ) ^ 2 * τ.im)) *
        Real.exp (2 * π * (m : ℝ) ^ 2 * τ.im) = Real.exp (-2 * π * (m : ℝ) ^ 2 * τ.im) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have him : Real.sqrt τ.im ≠ 0 := (Real.sqrt_pos.mpr τ.im_pos).ne'
    calc (m : ℝ) * (2 * (2 * Real.sqrt π * (m : ℝ) * Real.sqrt τ.im)⁻¹ *
            Real.exp (-(4 * π * (m : ℝ) ^ 2 * τ.im))) * Real.exp (2 * π * (m : ℝ) ^ 2 * τ.im)
        = ((m : ℝ) * (2 * (2 * Real.sqrt π * (m : ℝ) * Real.sqrt τ.im)⁻¹)) *
            (Real.exp (-(4 * π * (m : ℝ) ^ 2 * τ.im)) *
              Real.exp (2 * π * (m : ℝ) ^ 2 * τ.im)) := by
          ring
      _ = (Real.sqrt π * Real.sqrt τ.im)⁻¹ * Real.exp (-2 * π * (m : ℝ) ^ 2 * τ.im) := by
          rw [hexp_mul]; congr 1; field_simp [hm_pos.ne', hpi, him]

/-- Geometric upper bound for the $m$-th non-holomorphic term of `zagierNonholPart`
on `y₀ ≤ τ.im`. -/
theorem norm_zagierNonholTerm_le_geom {y₀ : ℝ} (hy₀ : 0 < y₀) (m : ℕ) {τ : ℍ}
    (hτ : y₀ ≤ τ.im) :
    ‖if m = 0 then (0 : ℂ)
      else (m : ℂ) *
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
        cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))‖ ≤
      (Real.sqrt π * Real.sqrt y₀)⁻¹ * (Real.exp (-2 * π * y₀)) ^ m := by
  refine (norm_zagierNonholTerm_le m τ).trans ?_
  have h1 : (Real.sqrt π * Real.sqrt τ.im)⁻¹ ≤ (Real.sqrt π * Real.sqrt y₀)⁻¹ := by gcongr
  have hm_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero m
  have h2 : Real.exp (-2 * π * (m : ℝ) ^ 2 * τ.im) ≤ (Real.exp (-2 * π * y₀)) ^ m := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hprod : (m : ℝ) * y₀ ≤ (m : ℝ) ^ 2 * τ.im :=
      mul_le_mul hm_sq hτ hy₀.le (sq_nonneg _)
    nlinarith [Real.pi_pos]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

private lemma summable_geom_exp_neg_two_pi {y₀ : ℝ} (hy₀ : 0 < y₀) :
    Summable (fun m : ℕ ↦ (Real.sqrt π * Real.sqrt y₀)⁻¹ * (Real.exp (-2 * π * y₀)) ^ m) := by
  refine Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_pos _).le ?_)
  rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

/-- Summability of the defining series of `PaperLib.ModularForm.zagierNonholPart` on `ℍ`. -/
theorem summable_zagierNonholPart (τ : ℍ) :
    Summable (fun m : ℕ ↦
      if m = 0 then (0 : ℂ)
      else (m : ℂ) *
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
        cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))) :=
  (summable_geom_exp_neg_two_pi τ.im_pos).of_norm_bounded fun m ↦
    norm_zagierNonholTerm_le_geom τ.im_pos m le_rfl

/-- `PaperLib.ModularForm.zagierNonholPart` is continuous on `ℍ`. -/
theorem zagierNonholPart_continuous : Continuous zagierNonholPart := by
  have hcont_im : Continuous (fun τ : ℍ ↦ ((τ.im ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Continuous.rpow_const UpperHalfPlane.continuous_im
      (fun τ ↦ Or.inl τ.im_pos.ne'))
  have hcont_tsum : Continuous (fun τ : ℍ ↦ ∑' m : ℕ,
      if m = 0 then (0 : ℂ)
      else (m : ℂ) *
        (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
        cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun τ₀ ↦ ?_
    let y₀ : ℝ := τ₀.im / 2
    have hy₀ : 0 < y₀ := half_pos τ₀.im_pos
    let U : Set ℍ := {τ : ℍ | y₀ < τ.im}
    have hcontOn : ContinuousOn (fun τ : ℍ ↦ ∑' m : ℕ,
        if m = 0 then (0 : ℂ)
        else (m : ℂ) *
          (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
          cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))) U := by
      refine continuousOn_tsum (fun m ↦ ?_) (summable_geom_exp_neg_two_pi hy₀) fun m τ hτ ↦
        norm_zagierNonholTerm_le_geom hy₀ m (le_of_lt hτ)
      by_cases hm : m = 0
      · simp [hm, continuousOn_const]
      · have hΓ : ContinuousOn (fun τ : ℍ ↦
            Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im)) U :=
          (Real.continuousOn_upperIncompleteGamma_Ioi _).comp
            (continuous_const.mul UpperHalfPlane.continuous_im).continuousOn
            fun τ _ ↦ by
              have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
              exact mul_pos (by positivity) τ.im_pos
        have hexp :
            ContinuousOn (fun τ : ℍ ↦ cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))) U :=
          (Complex.continuous_exp.comp
            (continuous_const.mul UpperHalfPlane.continuous_coe)).continuousOn
        have hc : ContinuousOn (fun τ : ℍ ↦
            ((m : ℂ) * (Real.upperIncompleteGamma (-(1 / 2 : ℝ))
              (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ)) *
              cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))) U :=
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hΓ)).mul hexp
        exact hc.congr fun _ _ ↦ by simp [hm]
    exact hcontOn.continuousAt ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds
      (show y₀ < τ₀.im by change τ₀.im / 2 < τ₀.im; linarith [τ₀.im_pos]))
  exact (continuous_const.mul hcont_im).add (continuous_const.mul hcont_tsum)

/-- `PaperLib.ModularForm.zagierNonholPart` is `1`-periodic on `ℍ`. -/
@[simp, grind =]
theorem zagierNonholPart_periodic (τ : ℍ) :
    zagierNonholPart ((1 : ℝ) +ᵥ τ) = zagierNonholPart τ := by
  rw [zagierNonholPart_def, zagierNonholPart_def, show ((1 : ℝ) +ᵥ τ).im = τ.im by simp]
  congr 2
  refine tsum_congr fun m ↦ ?_
  split_ifs with hm
  · rfl
  · rw [UpperHalfPlane.coe_vadd, show -2 * π * I * ((m : ℂ) ^ 2) * (((1 : ℝ) : ℂ) + (τ : ℂ)) =
        -2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ) + (-((m : ℤ) ^ 2) : ℤ) * (2 * π * I) by
      push_cast; ring, cexp_add_int_mul_two_pi_I]

/-- Decay asymptotic of `PaperLib.ModularForm.zagierNonholPart`:
`zagierNonholPart τ = O(τ.im ^ (-(1 / 2 : ℝ)))` as `τ.im → ∞`. -/
theorem zagierNonholPart_asymptotic :
    zagierNonholPart =O[atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let r₀ : ℝ := Real.exp (-2 * π)
  have hr₀_pos : 0 < r₀ := Real.exp_pos _
  have hr₀_lt : r₀ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let C : ℝ := 1 / (8 * π) + (1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * (r₀ / (1 - r₀)))
  refine IsBigO.of_bound C ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : 1 ≤ τ.im)
  rw [Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _), zagierNonholPart_def]
  set r : ℝ := Real.exp (-2 * π * τ.im)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ r₀ := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hr_lt : r < 1 := hr_le.trans_lt hr₀_lt
  have hgeom : HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r / (1 - r)) := by
    simp_rw [pow_succ', div_eq_mul_inv, hasSum_mul_left_iff hr_pos.ne']
    exact hasSum_geometric_of_lt_one hr_pos.le hr_lt
  have htsum_le :
      ‖∑' m : ℕ, if m = 0 then (0 : ℂ)
        else (m : ℂ) *
          (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
          cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))‖ ≤
        (Real.sqrt π * Real.sqrt τ.im)⁻¹ * (r / (1 - r)) := by
    have hsplit := (summable_zagierNonholPart τ).tsum_eq_zero_add
    rw [hsplit, ite_eq_left rfl, zero_add]
    have hs1 := ((summable_nat_add_iff 1).mpr (summable_zagierNonholPart τ)).norm
    have hmaj : Summable (fun n : ℕ ↦ (Real.sqrt π * Real.sqrt τ.im)⁻¹ * r ^ (n + 1)) :=
      hgeom.summable.mul_left _
    have hle := hs1.tsum_le_tsum (fun n ↦ by
      simpa [r] using norm_zagierNonholTerm_le_geom τ.im_pos (n + 1) le_rfl) hmaj
    rw [tsum_mul_left, hgeom.tsum_eq] at hle
    exact (norm_tsum_le_tsum_norm hs1).trans hle
  have hr_frac_le : r / (1 - r) ≤ r₀ / (1 - r₀) :=
    div_le_div₀ hr₀_pos.le hr_le (sub_pos.mpr hr₀_lt) (by linarith)
  have hsqrt_inv : (Real.sqrt τ.im)⁻¹ = τ.im ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg τ.im_pos.le, ← Real.sqrt_eq_rpow]
  have h1 : ‖((1 / (8 * π) : ℝ) : ℂ) * ((τ.im ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ =
      (1 / (8 * π)) * τ.im ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity [Real.pi_pos]),
      Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _)]
  have h2 :
      ‖((1 / (4 * Real.sqrt π) : ℝ) : ℂ) * ∑' m : ℕ,
        if m = 0 then (0 : ℂ)
        else (m : ℂ) *
          (Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2 * τ.im) : ℂ) *
          cexp (-2 * π * I * ((m : ℂ) ^ 2) * (τ : ℂ))‖ ≤
        ((1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * (r₀ / (1 - r₀)))) *
          τ.im ^ (-(1 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
    refine (mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans ?_
    rw [mul_inv, hsqrt_inv]
    calc (1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * τ.im ^ (-(1 / 2 : ℝ)) * (r / (1 - r)))
        = ((1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * (r / (1 - r)))) *
            τ.im ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ ((1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * (r₀ / (1 - r₀)))) *
            τ.im ^ (-(1 / 2 : ℝ)) := by gcongr
  calc ‖_ + _‖ ≤ _ := norm_add_le _ _
    _ ≤ (1 / (8 * π)) * τ.im ^ (-(1 / 2 : ℝ)) +
          ((1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * (r₀ / (1 - r₀)))) *
            τ.im ^ (-(1 / 2 : ℝ)) := add_le_add h1.le h2
    _ = C * τ.im ^ (-(1 / 2 : ℝ)) := by dsimp only [C]; ring

/-- `PaperLib.ModularForm.zagierEisensteinSeries` is continuous on `ℍ`. -/
theorem zagierEisensteinSeries_continuous : Continuous zagierEisensteinSeries :=
  zagierHolPart_continuous.add zagierNonholPart_continuous

/-- `PaperLib.ModularForm.zagierEisensteinSeries` is `1`-periodic on `ℍ`. -/
@[simp, grind =]
theorem zagierEisensteinSeries_periodic (τ : ℍ) :
    zagierEisensteinSeries ((1 : ℝ) +ᵥ τ) = zagierEisensteinSeries τ := by
  rw [zagierEisensteinSeries_def, zagierEisensteinSeries_def, zagierHolPart_periodic,
    zagierNonholPart_periodic]

/-- `progProj a b` preserves boundedness at `i∞`. -/
theorem progProj_isBoundedAtImInfty {a : ℕ} (b : ℤ) {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (progProj a b f) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [show progProj 0 b f = 0 from funext fun τ ↦ progProj_zero_left b f τ]
    exact UpperHalfPlane.zero_form_isBoundedAtImInfty
  · rw [show progProj a b f = fun z : ℍ ↦ ((a : ℂ))⁻¹ *
        (∑ j : Fin a, fun w : ℍ ↦
          cexp (-2 * π * I * ((j : ℕ) : ℂ) * (b : ℂ) / (a : ℂ)) *
            f (UpperHalfPlane.ofComplex ((w : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) z by
      ext z; rw [progProj_def, ite_eq_right ha.ne', Finset.sum_apply]]
    have hterm (j : Fin a) :
        (fun z : ℍ ↦ f (UpperHalfPlane.ofComplex ((z : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)))) =O[atImInfty]
          (fun _ : ℍ ↦ (1 : ℝ)) := by
      refine hf.comp_tendsto ?_
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
      have him : (fun z : ℍ ↦
          (UpperHalfPlane.ofComplex ((z : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ))).im) =
          UpperHalfPlane.im := by
        ext z
        have hpos : 0 < ((z : ℂ) + ((j : ℕ) : ℂ) / (a : ℂ)).im := by
          rw [add_im, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_im, add_zero]
          exact z.im_pos
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
      rw [Function.comp_def, him]; exact tendsto_comap
    exact (IsBigO.sum fun j _ ↦ (hterm j).const_mul_left _).const_mul_left _

/-- The `D`-th `q`-expansion coefficient of `progProj a b zagierHolPart` (`a > 0`) selects
`TauCeti.hurwitzClassNumber D` when `D ≡ b [ZMOD a]` and `0` otherwise. -/
theorem zagierEisensteinSeries_holPart_qExpansion_progProj {a : ℕ} (ha : 0 < a) (b : ℤ) (D : ℕ) :
    (UpperHalfPlane.qExpansion 1 (progProj a b zagierHolPart)).coeff D =
      if (D : ℤ) ≡ b [ZMOD a] then (TauCeti.hurwitzClassNumber D : ℂ) else 0 := by
  rw [qExpansion_progProj_coeff ha b zagierHolPart_periodic_comp_ofComplex
      zagierHolPart_mdifferentiable zagierHolPart_isBoundedAtImInfty D,
    qExpansion_zagierHolPart_coeff]

end HurwitzEisensteinDef

/-! ### 3. Base Cases and Sharpness Counterexamples -/

section BaseCasesAndSharpness

/-- **base case 1 (`T`-invariance)**: `zagierEisensteinSeries` is invariant under
`ModularGroup.T ∈ Gamma0 4`. -/
theorem zagierEisensteinSeries_T_smul (τ : ℍ) :
    zagierEisensteinSeries (ModularGroup.T • τ) = zagierEisensteinSeries τ := by
  rw [UpperHalfPlane.modular_T_smul, zagierEisensteinSeries_periodic]

/-- **base case 2 (`-1`-invariance)**: `zagierEisensteinSeries` satisfies the exact
weight-$3/2$ $\Gamma_0(4)$ transformation law under `-1 ∈ Gamma0 4`. -/
theorem zagierEisensteinSeries_neg_one_smul (τ : ℍ) :
    zagierEisensteinSeries ((-1 : SL(2, ℤ)) • τ) =
      thetaMultiplier (-1) ^ 3 *
        (UpperHalfPlane.denom ((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ) ^ ((3 : ℂ) / 2) *
        zagierEisensteinSeries τ := by
  rw [sl_neg_smul, one_smul, thetaMultiplier_neg_one, sl_denom_neg,
    show UpperHalfPlane.denom ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = 1 by simp]
  have h1 : (-1 : ℂ) ^ ((3 : ℂ) / 2) = -I := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log, norm_neg, norm_one,
      Real.log_one, ofReal_zero, zero_add, Complex.arg_neg_one,
      show (π : ℂ) * I * ((3 : ℂ) / 2) = (π * I) + (π / 2 : ℂ) * I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
    ring
  have h2 : (-I : ℂ) ^ 3 * (-I : ℂ) = 1 := by
    calc (-I : ℂ) ^ 3 * (-I : ℂ) = I ^ 4 := by ring
      _ = 1 := I_pow_four
  rw [h1, h2, one_mul]

/-- **base case 3 (cusp asymptotic at `1`)**: at the identity cusp `γ = 1`,
`halfWeightSLSlash 3 1 zagierEisensteinSeries τ - (-1 / 12 : ℂ)` is
`O((Im τ)^(-1/2))` as `Im τ → ∞`. -/
theorem zagierEisensteinSeries_slash_one_asymptotic :
    (fun τ : ℍ ↦ halfWeightSLSlash 3 1 zagierEisensteinSeries τ - (-1 / 12 : ℂ))
      =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hval : UpperHalfPlane.valueAtInfty zagierHolPart = (-1 / 12 : ℂ) := by
    rw [← UpperHalfPlane.qExpansion_coeff_zero one_pos
      (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos zagierHolPart_periodic_comp_ofComplex
        zagierHolPart_mdifferentiable zagierHolPart_isBoundedAtImInfty)
      zagierHolPart_periodic_comp_ofComplex, qExpansion_zagierHolPart_coeff,
      TauCeti.hurwitzClassNumber_zero]
    norm_num
  have hhol_exp := UpperHalfPlane.exp_decay_sub_atImInfty one_pos
    zagierHolPart_periodic_comp_ofComplex zagierHolPart_mdifferentiable
    zagierHolPart_isBoundedAtImInfty
  rw [hval] at hhol_exp
  have hexp_rpow : (fun τ : ℍ ↦ Real.exp (-2 * π * τ.im / 1))
      =O[UpperHalfPlane.atImInfty] (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))) := by
    refine IsBigO.of_bound (2 * π)⁻¹ ?_
    filter_upwards [preimage_mem_comap (Ici_mem_atTop (1 : ℝ))] with τ (hτ : 1 ≤ τ.im)
    rw [div_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (rpow_nonneg τ.im_pos.le _)]
    have hle1 : (τ.im : ℝ)⁻¹ ≤ (τ.im : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hτ (by norm_num)
    have hexp : Real.exp (-2 * π * τ.im) ≤ (2 * π * τ.im)⁻¹ := by
      rw [show -2 * π * τ.im = -(2 * π * τ.im) by ring, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      linarith [Real.add_one_le_exp (2 * π * τ.im)]
    calc Real.exp (-2 * π * τ.im) ≤ (2 * π * τ.im)⁻¹ := hexp
      _ = (2 * π)⁻¹ * (τ.im)⁻¹ := mul_inv (2 * π) τ.im
      _ ≤ (2 * π)⁻¹ * τ.im ^ (-(1 / 2 : ℝ)) := by gcongr
  have hrew : (fun τ : ℍ ↦ halfWeightSLSlash 3 1 zagierEisensteinSeries τ - (-1 / 12 : ℂ)) =
      fun τ : ℍ ↦ (zagierHolPart τ - (-1 / 12 : ℂ)) + zagierNonholPart τ := by
    ext τ; rw [halfWeightSLSlash_one, zagierEisensteinSeries_def]; ring
  rw [hrew]; exact (hhol_exp.trans hexp_rpow).add zagierNonholPart_asymptotic

/-- **base case 4 (small Hurwitz class numbers)**: the leading `q`-expansion
coefficients of `zagierHolPart` match `H(0) = -1/12`, `H(3) = 1/3`, `H(4) = 1/2`, `H(7) = 1`. -/
theorem zagierHolPart_qExpansion_coeffs_small :
    (UpperHalfPlane.qExpansion 1 zagierHolPart).coeff 0 = (-1 / 12 : ℂ) ∧
    (UpperHalfPlane.qExpansion 1 zagierHolPart).coeff 3 = (1 / 3 : ℂ) ∧
    (UpperHalfPlane.qExpansion 1 zagierHolPart).coeff 4 = (1 / 2 : ℂ) ∧
    (UpperHalfPlane.qExpansion 1 zagierHolPart).coeff 7 = 1 := by
  simp only [qExpansion_zagierHolPart_coeff, TauCeti.hurwitzClassNumber_zero,
    TauCeti.hurwitzClassNumber_three, TauCeti.hurwitzClassNumber_four,
    TauCeti.hurwitzClassNumber_seven]
  norm_num

/-- **non-holomorphic witness**: `zagierNonholPart UpperHalfPlane.I ≠ 0`, showing
`zagierEisensteinSeries ≠ zagierHolPart`. -/
theorem zagierNonholPart_I_ne_zero : zagierNonholPart UpperHalfPlane.I ≠ 0 := by
  have hre : 1 / (8 * π) ≤ (zagierNonholPart UpperHalfPlane.I).re := by
    rw [zagierNonholPart_def]
    have him : UpperHalfPlane.I.im = 1 := UpperHalfPlane.I_im
    let fR : ℕ → ℝ := fun m ↦
      if m = 0 then 0
      else (m : ℝ) * Real.upperIncompleteGamma (-(1 / 2 : ℝ)) (4 * π * (m : ℝ) ^ 2) *
        Real.exp (2 * π * (m : ℝ) ^ 2)
    have hterm_real (m : ℕ) :
        (if m = 0 then (0 : ℂ)
         else (m : ℂ) *
           (Real.upperIncompleteGamma (-(1 / 2 : ℝ))
             (4 * π * (m : ℝ) ^ 2 * UpperHalfPlane.I.im) : ℂ) *
           cexp (-2 * π * I * ((m : ℂ) ^ 2) * (UpperHalfPlane.I : ℂ))) = (fR m : ℂ) := by
      by_cases hm : m = 0
      · simp [hm, fR]
      · simp only [hm, ↓reduceIte, fR, him, mul_one]
        rw [show (UpperHalfPlane.I : ℂ) = I from rfl,
          show -2 * π * I * ((m : ℂ) ^ 2) * I = ((2 * π * (m : ℝ) ^ 2 : ℝ) : ℂ) by
            push_cast; linear_combination -2 * (π : ℂ) * (m : ℂ) ^ 2 * I_sq,
          ← Complex.ofReal_exp]
        push_cast; ring
    simp_rw [hterm_real, ← Complex.ofReal_tsum, him, Real.one_rpow, Complex.ofReal_one, mul_one,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    have htsum_nn : 0 ≤ ∑' m : ℕ, fR m := tsum_nonneg fun m ↦ by
      dsimp only [fR]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.upperIncompleteGamma_nonneg _ _)) (Real.exp_pos _).le
    linarith [mul_nonneg (by positivity : 0 ≤ 1 / (4 * Real.sqrt π)) htsum_nn]
  intro h0
  have hpi : (0 : ℝ) < 1 / (8 * π) := by positivity
  have hre0 : (zagierNonholPart UpperHalfPlane.I).re = 0 := by rw [h0]; rfl
  linarith

/-- `zagierEisensteinSeries ≠ zagierHolPart`. -/
theorem zagierEisensteinSeries_ne_zagierHolPart : zagierEisensteinSeries ≠ zagierHolPart := by
  intro h
  have hI := congrFun h UpperHalfPlane.I
  rw [zagierEisensteinSeries_def] at hI
  exact zagierNonholPart_I_ne_zero (by linear_combination hI)

/-- **sharpness counterexample**: `zagierEisensteinSeries` does NOT transform of weight
$3/2$ under $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \notin \Gamma_0(4)$ for ANY fourth
root of unity $\omega$ ($\omega^4 = 1$), demonstrating sharpness of the $\Gamma_0(4)$ hypothesis. -/
theorem zagierEisensteinSeries_not_S_modular_fourth_root :
    ∀ ω : ℂ, ω ^ 4 = 1 →
      zagierEisensteinSeries (ModularGroup.S • UpperHalfPlane.I) ≠
        ω * ((UpperHalfPlane.I : ℂ) ^ ((3 : ℂ) / 2)) * zagierEisensteinSeries UpperHalfPlane.I := by
  have hS : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.modular_S_smul]; ext; simp [UpperHalfPlane.coe_I]
  have hI_neg : (zagierEisensteinSeries UpperHalfPlane.I).re < 0 := by
    let r : ℝ := Real.exp (-2 * π)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt_300 : r < 1 / 300 := by
      have hexp6 : (300 : ℝ) < Real.exp 6 := by
        have h1 : (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
        rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * 1 = 6 by norm_num] at h1
        linarith [show (300 : ℝ) < (2.7 : ℝ) ^ 6 by norm_num]
      have hexp2pi : (300 : ℝ) < Real.exp (2 * π) :=
        hexp6.trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three]))
      dsimp only [r]
      rw [show -2 * π = -(2 * π) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hr_lt_1 : r < 1 := hr_lt_300.trans (by norm_num)
    have hpoly_le (D : ℕ) : (((D : ℝ) + 1) * (2 * (D : ℝ) + 1)) ≤ 3 * (3 : ℝ) ^ D := by
      induction D with
      | zero => norm_num
      | succ d ih =>
        cases d with
        | zero => norm_num
        | succ k =>
          push_cast at ih ⊢
          rw [show (3 : ℝ) * 3 ^ (k + 1 + 1) = 3 * (3 * 3 ^ (k + 1)) by ring]
          nlinarith [ih, Nat.cast_nonneg (α := ℝ) k]
    have hhol_re : (zagierHolPart UpperHalfPlane.I).re ≤ -1 / 12 + 1 / 30 := by
      have hsplit := (summable_zagierHolPart UpperHalfPlane.I).tsum_eq_zero_add
      have hhs := ((summable_nat_add_iff 1).mpr (summable_zagierHolPart UpperHalfPlane.I)).norm
      have hmaj : Summable (fun D : ℕ ↦ (9 * r) * (3 * r) ^ D) :=
        (summable_geometric_of_lt_one (by positivity) (by linarith : 3 * r < 1)).mul_left _
      have hbd (D : ℕ) :
          ‖(TauCeti.hurwitzClassNumber (D + 1) : ℂ) *
            cexp (2 * π * I * ((D + 1 : ℕ) : ℂ) * (UpperHalfPlane.I : ℂ))‖ ≤
            (9 * r) * (3 * r) ^ D := by
        have h1 := norm_zagierHolTerm_le (D + 1) (w := (UpperHalfPlane.I : ℂ)) (y₀ := 1)
          (by rw [UpperHalfPlane.coe_im, UpperHalfPlane.I_im])
        rw [show Real.exp (-2 * π * ((D + 1 : ℕ) : ℝ) * 1) = r ^ (D + 1) by
          dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring] at h1
        refine h1.trans ?_
        rw [pow_succ, mul_pow, show 9 * r * (3 ^ D * r ^ D) = (3 * 3 ^ (D + 1)) * (r ^ D * r) by
          ring]
        exact mul_le_mul_of_nonneg_right (hpoly_le (D + 1)) (by positivity)
      have htsum_maj : ∑' D : ℕ, (9 * r) * (3 * r) ^ D = 9 * r / (1 - 3 * r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith : 3 * r < 1)]
        ring
      have htail := (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hhs).trans
        ((hhs.tsum_le_tsum hbd hmaj).trans_eq htsum_maj))
      have hnum : 9 * r / (1 - 3 * r) ≤ 1 / 30 := by
        have h1 : 9 * r ≤ 9 * (1 / 300) := by linarith
        have h2 : 1 - 3 * r ≥ 297 / 300 := by linarith
        exact (div_le_div₀ (by positivity) h1 (by norm_num) h2).trans (by norm_num)
      rw [zagierHolPart_def, hsplit, Complex.add_re,
        show (TauCeti.hurwitzClassNumber 0 : ℂ) * cexp (2 * π * I * ((0 : ℕ) : ℂ) *
          (UpperHalfPlane.I : ℂ)) = (-1 / 12 : ℂ) by
          simp [TauCeti.hurwitzClassNumber_zero],
        show (-1 / 12 : ℂ).re = -1 / 12 by norm_num]
      linarith
    have hnonhol_re : (zagierNonholPart UpperHalfPlane.I).re ≤ 1 / 24 + 1 / 300 := by
      let term : ℕ → ℂ := fun m ↦
        if m = 0 then (0 : ℂ)
        else (m : ℂ) *
          (Real.upperIncompleteGamma (-(1 / 2 : ℝ))
            (4 * π * (m : ℝ) ^ 2 * UpperHalfPlane.I.im) : ℂ) *
          cexp (-2 * π * I * ((m : ℂ) ^ 2) * (UpperHalfPlane.I : ℂ))
      have hs1 := ((summable_nat_add_iff 1).mpr (summable_zagierNonholPart UpperHalfPlane.I)).norm
      have hmaj : Summable (fun m : ℕ ↦ ((Real.sqrt π)⁻¹ * r) * r ^ m) :=
        (summable_geometric_of_lt_one hr_pos.le hr_lt_1).mul_left _
      have hbd (m : ℕ) : ‖term (m + 1)‖ ≤ ((Real.sqrt π)⁻¹ * r) * r ^ m := by
        have h := norm_zagierNonholTerm_le_geom (y₀ := 1) one_pos (m + 1)
          (by rw [UpperHalfPlane.I_im])
        simpa [term, r, pow_succ', mul_assoc] using h
      have htsum_maj : ∑' m : ℕ, ((Real.sqrt π)⁻¹ * r) * r ^ m =
          (Real.sqrt π)⁻¹ * (r / (1 - r)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_1]; ring
      have hnorm_sum : ‖∑' m : ℕ, term m‖ ≤ (Real.sqrt π)⁻¹ * (r / (1 - r)) := by
        rw [(summable_zagierNonholPart UpperHalfPlane.I).tsum_eq_zero_add]
        have h0 : term 0 = 0 := ite_eq_left rfl
        change ‖term 0 + ∑' m : ℕ, term (m + 1)‖ ≤ _
        rw [h0, zero_add]
        exact (norm_tsum_le_tsum_norm hs1).trans ((hs1.tsum_le_tsum hbd hmaj).trans_eq htsum_maj)
      have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
      have hterm1 : (1 / (8 * π) : ℝ) ≤ 1 / 24 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      have hterm2 : (1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * (r / (1 - r))) ≤ 1 / 300 := by
        have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hsqrt_sq : (1 / (4 * Real.sqrt π)) * (Real.sqrt π)⁻¹ = 1 / (4 * π) := by
          field_simp [hpi]; rw [Real.sq_sqrt Real.pi_pos.le]
        have h4pi : 1 / (4 * π) ≤ 1 / 12 := by
          rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
        have hr_frac : r / (1 - r) ≤ (1 / 300) / (299 / 300) :=
          div_le_div₀ (by positivity) hr_lt_300.le (by norm_num) (by linarith)
        calc (1 / (4 * Real.sqrt π)) * ((Real.sqrt π)⁻¹ * (r / (1 - r)))
            = (1 / (4 * π)) * (r / (1 - r)) := by rw [← mul_assoc, hsqrt_sq]
          _ ≤ (1 / 12) * ((1 / 300) / (299 / 300)) :=
              mul_le_mul h4pi hr_frac (by positivity) (by positivity)
          _ ≤ 1 / 300 := by norm_num
      rw [zagierNonholPart_def, UpperHalfPlane.I_im, Real.one_rpow, Complex.ofReal_one, mul_one,
        Complex.add_re]
      have hre2 : (((1 / (4 * Real.sqrt π) : ℝ) : ℂ) * ∑' m : ℕ, term m).re ≤ 1 / 300 := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left hnorm_sum (by positivity)).trans hterm2
      have hre2' : (((1 / (4 * Real.sqrt π) : ℝ) : ℂ) * ∑' m : ℕ,
          if m = 0 then (0 : ℂ)
          else (m : ℂ) *
            (Real.upperIncompleteGamma (-(1 / 2 : ℝ))
              (4 * π * (m : ℝ) ^ 2 * 1) : ℂ) *
            cexp (-2 * π * I * ((m : ℂ) ^ 2) * (UpperHalfPlane.I : ℂ))).re ≤ 1 / 300 := by
        simpa [term, UpperHalfPlane.I_im] using hre2
      have hre1 : (((1 / (8 * π) : ℝ) : ℂ)).re = 1 / (8 * π) := Complex.ofReal_re _
      linarith
    rw [zagierEisensteinSeries_def, Complex.add_re]; linarith
  have hI_ne : zagierEisensteinSeries UpperHalfPlane.I ≠ 0 := fun h0 ↦ by
    have hre0 : (zagierEisensteinSeries UpperHalfPlane.I).re = 0 := by rw [h0]; rfl
    linarith
  intro ω hω heq
  rw [hS] at heq
  have hunit : ω * ((UpperHalfPlane.I : ℂ) ^ ((3 : ℂ) / 2)) = 1 :=
    mul_right_cancel₀ hI_ne (by simpa [one_mul] using heq.symm)
  have hpow4 : ((UpperHalfPlane.I : ℂ) ^ ((3 : ℂ) / 2)) ^ 4 = -1 := by
    have hlog : (UpperHalfPlane.I : ℂ) ^ ((3 : ℂ) / 2) = cexp ((3 * π / 4 : ℝ) * I) := by
      rw [show (UpperHalfPlane.I : ℂ) = I from rfl,
        Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]
      congr 1; push_cast; ring
    rw [hlog, ← Complex.exp_nat_mul,
      show ((4 : ℕ) : ℂ) * ((3 * π / 4 : ℝ) * I) = (2 * π * I) + π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
  have hcontra : (1 : ℂ) = -1 := by
    calc (1 : ℂ) = (ω * ((UpperHalfPlane.I : ℂ) ^ ((3 : ℂ) / 2))) ^ 4 := by rw [hunit, one_pow]
      _ = ω ^ 4 * ((UpperHalfPlane.I : ℂ) ^ ((3 : ℂ) / 2)) ^ 4 := by ring
      _ = -1 := by rw [hω, hpow4, one_mul]
  norm_num at hcontra

end BaseCasesAndSharpness

/-! ### 4. Canonical Weight-$3/2$ Megatheorem and Weight-$2$ Product Corollaries -/

section MegatheoremAndCorollaries

/-- **Zagier's non-holomorphic weight-$3/2$ Eisenstein series theorem** (Zagier 1975;
Hirzebruch–Zagier 1976): `zagierEisensteinSeries` transforms under $\Gamma_0(4)$ with
weight $3/2$ and multiplier $\nu_\theta^3$ (`thetaMultiplier γ ^ 3`), and at every cusp
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ its weight-$3/2$ slash approaches a constant with
error $O((\mathrm{Im}\,\tau)^{-1/2})$ as $\mathrm{Im}\,\tau \to \infty$. -/
public megatheorem zagier_hurwitzEisenstein_modular :
    (∀ γ ∈ CongruenceSubgroup.Gamma0 4, ∀ τ : ℍ,
      zagierEisensteinSeries (γ • τ) =
        thetaMultiplier γ ^ 3 *
          (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ ((3 : ℂ) / 2) *
          zagierEisensteinSeries τ) ∧
    (∀ γ : SL(2, ℤ), ∃ c₀ : ℂ,
      (fun τ : ℍ ↦ halfWeightSLSlash 3 γ zagierEisensteinSeries τ - c₀) =O[UpperHalfPlane.atImInfty]
        (fun τ : ℍ ↦ (τ.im : ℝ) ^ (-(1 / 2 : ℝ))))


end MegatheoremAndCorollaries

end PaperLib.ModularForm

end
