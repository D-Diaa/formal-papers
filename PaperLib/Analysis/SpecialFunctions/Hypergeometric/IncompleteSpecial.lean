module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bateman's `G`-Function and Complex Incomplete Gamma and Beta Functions

This module defines Bateman's `G`-function (`Complex.batemanG`, `Real.batemanG`), the Kummer
complex lower incomplete Gamma function (`Complex.lowerIncompleteGammaKummer`), and the complex
incomplete Beta function (`Complex.incompleteBeta`), and establishes their fundamental functional
equations, real bridges, and classical hypergeometric representations:

1. **Bateman's `G`-function** (`Complex.batemanG`, `Real.batemanG`):
   - definition `β(z) = (ψ((z + 1) / 2) - ψ(z / 2)) / 2` over `ℂ` and `ℝ`;
   - real-part bridge `Complex.batemanG_ofReal` and `Complex.batemanG_ofReal_re`;
   - unit-shift recurrence `Complex.batemanG_add_one_add` (`β(z + 1) + β(z) = 1 / z`) and special
     values `Complex.batemanG_one` (`log 2`) and `Complex.batemanG_two` (`1 - log 2`);
   - Gauss hypergeometric identity `Complex.ordinaryHypergeometric_self_add_one_half`:
     `₂F₁(a, a; a + 1; 1 / 2) = 2 ^ a * a * β(a)` for all `a ∉ -ℕ`.
2. **Complex lower incomplete Gamma function** (`Complex.lowerIncompleteGammaKummer`):
   - definition `γ(s, z) = (z ^ s / s) * ₁F₁(s; s + 1; -z)`;
   - Kummer evaluation `Complex.kummerM_add_one_neg_eq_mul_lowerIncompleteGammaKummer`
     (`₁F₁(a; a + 1; -z) = a * z ^ (-a) * γ(a, z)` for `a ≠ 0`, `z ≠ 0`), unit-parameter
     closed form `Complex.lowerIncompleteGammaKummer_one` (`1 - exp (-z)`), and positive-real
     bridge `Complex.ofReal_lowerIncompleteGammaKummer_of_pos` to `TauCeti.lowerIncompleteGamma`.
3. **Complex incomplete Beta function** (`Complex.incompleteBeta`):
   - definition `Β_z(a, b) = (z ^ a / a) * ₂F₁(a, 1 - b; a + 1; z)`;
   - Gauss evaluation `Complex.ordinaryHypergeometric_add_one_eq_mul_incompleteBeta`
     (`₂F₁(a, b; a + 1; z) = a * z ^ (-a) * Β_z(a, 1 - b)` for `a ≠ 0`, `z ≠ 0`), unit-argument
     Gamma and Euler Beta bridges `Complex.incompleteBeta_one_eq_gamma_div_gamma` and
     `Complex.incompleteBeta_one_eq_betaIntegral`, positive-real bridge
     `Complex.ofReal_incompleteBeta_of_pos` to
     `TauCeti.regularizedIncompleteBeta * ProbabilityTheory.beta`, and partial-fraction reduction
     `Hypergeometric.generalized_succ_eq_sum_incompleteBeta` for
     `_{m+1}F_m(a, b₁, …, bₘ; b₁ + 1, …, bₘ + 1; z)`.

## Main declarations

* `Complex.batemanG`, `Complex.batemanG_def`, `Real.batemanG`, `Real.batemanG_def`,
  `Complex.batemanG_ofReal`, `Complex.batemanG_ofReal_re`, `Complex.batemanG_add_one_add`,
  `Complex.batemanG_one`, `Complex.batemanG_two`,
  `Complex.ordinaryHypergeometric_self_add_one_half`.
* `Complex.lowerIncompleteGammaKummer`, `Complex.lowerIncompleteGammaKummer_def`,
  `Complex.kummerM_add_one_neg_eq_mul_lowerIncompleteGammaKummer`,
  `Complex.lowerIncompleteGammaKummer_one`, `Complex.ofReal_lowerIncompleteGammaKummer_of_pos`.
* `Complex.incompleteBeta`, `Complex.incompleteBeta_def`,
  `Complex.ordinaryHypergeometric_add_one_eq_mul_incompleteBeta`,
  `Complex.incompleteBeta_one_eq_gamma_div_gamma`, `Complex.incompleteBeta_one_eq_betaIntegral`,
  `Complex.ofReal_incompleteBeta_of_pos`, `Hypergeometric.generalized_succ_eq_sum_incompleteBeta`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Interval Nat Topology

/-! ### 1. Bateman's `G`-Function -/

namespace Complex

/-- Bateman's `G`-function `β(z) = (ψ((z + 1) / 2) - ψ(z / 2)) / 2` over `ℂ`. -/
@[pp_nodot]
def batemanG (z : ℂ) : ℂ :=
  (digamma ((z + 1) / 2) - digamma (z / 2)) / 2

/-- Definitional expansion of `Complex.batemanG`. -/
theorem batemanG_def (z : ℂ) :
    batemanG z = (digamma ((z + 1) / 2) - digamma (z / 2)) / 2 :=
  rfl

end Complex

namespace Real

/-- Bateman's `G`-function `β(x) = (ψ((x + 1) / 2) - ψ(x / 2)) / 2` over `ℝ`. -/
@[pp_nodot]
def batemanG (x : ℝ) : ℝ :=
  (digamma ((x + 1) / 2) - digamma (x / 2)) / 2

/-- Definitional expansion of `Real.batemanG`. -/
theorem batemanG_def (x : ℝ) :
    batemanG x = (digamma ((x + 1) / 2) - digamma (x / 2)) / 2 :=
  rfl

end Real

namespace Complex

/-- Along the real axis, `Complex.batemanG` is the coercion of `Real.batemanG`. -/
@[simp, grind =]
theorem batemanG_ofReal (x : ℝ) : batemanG (x : ℂ) = (Real.batemanG x : ℂ) := by
  rw [batemanG_def, Real.batemanG_def]
  have h1 : (((x : ℂ) + 1) / 2) = (((x + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : ((x : ℂ) / 2) = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, digamma_ofReal, digamma_ofReal]
  push_cast
  ring

/-- Along the real axis, `(Complex.batemanG x).re = Real.batemanG x`. -/
@[grind =]
theorem batemanG_ofReal_re (x : ℝ) : (batemanG (x : ℂ)).re = Real.batemanG x := by
  rw [batemanG_ofReal, ofReal_re]

/-- Unit-shift recurrence `β(z + 1) + β(z) = 1 / z` away from nonpositive integers. -/
theorem batemanG_add_one_add {z : ℂ} (hz : ∀ m : ℕ, z + (m : ℂ) ≠ 0) :
    batemanG (z + 1) + batemanG z = 1 / z := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hhalf : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m hm ↦
    hz (2 * m) (by push_cast; linear_combination 2 * hm)
  have hshift : (z + 1 + 1) / 2 = z / 2 + 1 := by ring
  rw [batemanG_def, batemanG_def, hshift, digamma_apply_add_one _ hhalf]
  field_simp [hz0]
  ring

/-- Special value `β(1) = log 2` over `ℂ`. -/
@[simp, grind =]
theorem batemanG_one : batemanG 1 = log 2 := by
  rw [batemanG_def, show ((1 : ℂ) + 1) / 2 = 1 by ring, digamma_one, digamma_one_half]
  ring

/-- Special value `β(2) = 1 - log 2` over `ℂ`. -/
@[simp, grind =]
theorem batemanG_two : batemanG 2 = 1 - log 2 := by
  have h := batemanG_add_one_add (z := 1) fun m hm ↦ by
    have : (1 + (m : ℝ)) ≠ 0 := by positivity
    exact this (by exact_mod_cast hm)
  rw [show (1 : ℂ) + 1 = 2 by ring, batemanG_one, one_div_one] at h
  linear_combination h

private lemma integral_rpow_div_one_add_eq_batemanG {a : ℝ} (ha : 0 < a) :
    ∫ u in (0 : ℝ)..1, u ^ (a - 1) / (1 + u) = Real.batemanG a := by
  have ha2 : 0 < a / 2 := half_pos ha
  have ha12 : 0 < (a + 1) / 2 := by linarith
  have hlap := Real.digamma_sub_digamma_eq_integral ha2 ha12
  have hchange :
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(a / 2) * t) - Real.exp (-((a + 1) / 2) * t)) /
        (1 - Real.exp (-t)) =
      2 * ∫ u in (0 : ℝ)..1, u ^ (a - 1) / (1 + u) := by
    have h1 :
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(a / 2) * t) - Real.exp (-((a + 1) / 2) * t)) /
          (1 - Real.exp (-t)) =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (u ^ (a / 2) - u ^ ((a + 1) / 2)) / (1 - u) * u⁻¹ := by
      have hφ : ∀ t ∈ Set.Ioi (0 : ℝ),
          HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Set.Ioi 0) t := by
        intro t _
        exact ((hasDerivAt_neg t).exp.congr_deriv (by ring)).hasDerivWithinAt
      have hinj : Set.InjOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioi 0) := by
        intro s₁ _ s₂ _ h
        linarith [Real.exp_injective h]
      have himg : (fun s : ℝ ↦ Real.exp (-s)) '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
        ext u
        simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
        · rintro ⟨hu0, hu1⟩
          refine ⟨-Real.log u, neg_pos.mpr (Real.log_neg hu0 hu1), ?_⟩
          rw [neg_neg, Real.exp_log hu0]
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hφ hinj]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      rw [abs_of_neg (neg_lt_zero.mpr hexp_pos), neg_neg, smul_eq_mul,
        Real.rpow_def_of_pos hexp_pos, Real.rpow_def_of_pos hexp_pos, Real.log_exp]
      have hmul : Real.exp (-t) * (Real.exp (-t))⁻¹ = 1 := mul_inv_cancel₀ hexp_pos.ne'
      calc
        (Real.exp (-(a / 2) * t) - Real.exp (-((a + 1) / 2) * t)) /
            (1 - Real.exp (-t)) =
          ((Real.exp (-t * (a / 2)) - Real.exp (-t * ((a + 1) / 2))) /
            (1 - Real.exp (-t))) * (Real.exp (-t) * (Real.exp (-t))⁻¹) := by
          rw [hmul, mul_one]; ring_nf
        _ = Real.exp (-t) *
              ((Real.exp (-t * (a / 2)) - Real.exp (-t * ((a + 1) / 2))) /
                (1 - Real.exp (-t)) * (Real.exp (-t))⁻¹) := by ring
    rw [h1, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsq :
        ∫ u in Set.Ioo (0 : ℝ) 1,
          (u ^ (a / 2) - u ^ ((a + 1) / 2)) / (1 - u) * u⁻¹ =
        ∫ x in Set.Ioo (0 : ℝ) 1, 2 * ((x ^ (a - 1) - x ^ a) / (1 - x ^ 2)) := by
      have hψ : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * x) (Set.Ioo 0 1) x := fun x _ ↦
        ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).hasDerivWithinAt
      have hinj2 : Set.InjOn (fun s : ℝ ↦ s ^ 2) (Set.Ioo (0 : ℝ) 1) := by
        intro x₁ hx₁ x₂ hx₂ h
        nlinarith [hx₁.1, hx₂.1]
      have himg2 : (fun s : ℝ ↦ s ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
        ext u
        simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
          exact ⟨sq_pos_of_pos hx0, by nlinarith⟩
        · rintro ⟨hu0, hu1⟩
          refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt hu0.le hu1
      conv_lhs => rw [← himg2]
      rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioo hψ hinj2]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [abs_of_pos (by linarith [hx.1]), smul_eq_mul]
      have hx_pos : 0 < x := hx.1
      have hp1 : (x ^ 2) ^ (a / 2) = x ^ a := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
        congr 1; ring
      have hp2 : (x ^ 2) ^ ((a + 1) / 2) = x ^ (a + 1) := by
        rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le]
        congr 1; ring
      have hp3 : x ^ (a - 1) = x ^ a * x⁻¹ := by
        rw [Real.rpow_sub hx_pos, Real.rpow_one, div_eq_mul_inv]
      have hp4 : x ^ (a + 1) = x ^ a * x := by
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have hp5 : (x ^ 2)⁻¹ = x⁻¹ * x⁻¹ := by ring
      rw [hp1, hp2, hp3, hp4, hp5]
      field_simp [hx_pos.ne']
    rw [hsq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx_pos : 0 < x := hx.1
    have hx_ne : 1 - x ≠ 0 := by linarith [hx.2]
    have hx1_ne : 1 + x ≠ 0 := by linarith [hx.1]
    have hpow : x ^ a = x ^ (a - 1) * x := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one, div_mul_cancel₀ _ hx_pos.ne']
    have hdiff : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
    rw [hpow, hdiff]
    field_simp [hx_pos.ne', hx_ne, hx1_ne]
  rw [Real.batemanG_def, hlap, hchange]
  ring

private lemma ascPochhammer_eval_ofReal (k : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ofReal_mul, ofReal_add,
      ofReal_natCast, ih]

private lemma ordinaryHypergeometric_self_add_one_half_of_real_pos {a : ℝ} (ha : 0 < a) :
    ordinaryHypergeometric (a : ℂ) (a : ℂ) ((a : ℂ) + 1) (1 / 2 : ℂ) =
      (2 : ℂ) ^ (a : ℂ) * (a : ℂ) * batemanG (a : ℂ) := by
  have hint := Real.integral_rpow_mul_one_sub_rpow_eq_ordinaryHypergeometric
    (a := a) (b := 1 - a) (x := 1 / 2) ha (by norm_num) (by norm_num)
  have hsub_exp : (1 : ℝ) - a - 1 = -a := by ring
  rw [hsub_exp, sub_sub_cancel] at hint
  have hsub :
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t ^ (a - 1) * (1 - t) ^ (-a) =
      ∫ u in (0 : ℝ)..1, u ^ (a - 1) / (1 + u) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hφ : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ s / (1 + s)) ((1 + u) ^ (-2 : ℤ)) (Set.Ioo 0 1) u := by
      intro u hu
      have hu1 : 1 + u ≠ 0 := by linarith [hu.1]
      have hd : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) ((1 + u) ^ (-2 : ℤ)) u := by
        refine ((hasDerivAt_id' u).div ((hasDerivAt_id' u).const_add 1) hu1).congr_deriv ?_
        simp only [zpow_neg, zpow_ofNat]
        field_simp [hu1]
        ring
      exact hd.hasDerivWithinAt
    have hinj : Set.InjOn (fun s : ℝ ↦ s / (1 + s)) (Set.Ioo (0 : ℝ) 1) := by
      intro u₁ hu₁ u₂ hu₂ h
      have h1 : 1 + u₁ ≠ 0 := by linarith [hu₁.1]
      have h2 : 1 + u₂ ≠ 0 := by linarith [hu₂.1]
      rw [div_eq_div_iff h1 h2] at h
      linarith
    have himg : (fun s : ℝ ↦ s / (1 + s)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        have hpos : 0 < 1 + u := by linarith
        refine ⟨div_pos hu0 hpos, ?_⟩
        rw [div_lt_div_iff₀ hpos zero_lt_two]
        linarith
      · rintro ⟨ht0, ht1⟩
        have h1t : 0 < 1 - t := by linarith
        refine ⟨t / (1 - t), ⟨div_pos ht0 h1t, ?_⟩, ?_⟩
        · rw [div_lt_one h1t]
          linarith
        · field_simp [h1t.ne']
          ring
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hφ hinj]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 + u := by linarith
    have h1sub : 1 - u / (1 + u) = (1 + u)⁻¹ := by
      field_simp [hu1.ne']
      ring
    rw [abs_of_pos (zpow_pos hu1 _), smul_eq_mul, h1sub,
      Real.div_rpow hu0.le hu1.le, Real.inv_rpow hu1.le, Real.rpow_neg hu1.le, inv_inv,
      Real.rpow_sub hu0, Real.rpow_one, Real.rpow_sub hu1, Real.rpow_one, zpow_neg, zpow_ofNat]
    field_simp [hu0.ne', hu1.ne']
  rw [hsub, integral_rpow_div_one_add_eq_batemanG ha] at hint
  have hreal : ordinaryHypergeometric a a (a + 1) (1 / 2) = (2 : ℝ) ^ a * a * Real.batemanG a := by
    have ha0 : a ≠ 0 := ha.ne'
    have hhalf : ((1 / 2 : ℝ) ^ a) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) a).ne'
    have hpow : ((1 / 2 : ℝ) ^ a)⁻¹ = (2 : ℝ) ^ a := by
      rw [one_div, Real.inv_rpow zero_le_two, inv_inv]
    calc
      ordinaryHypergeometric a a (a + 1) (1 / 2) =
          a * ((1 / 2 : ℝ) ^ a)⁻¹ * (((1 / 2 : ℝ) ^ a / a) *
            ordinaryHypergeometric a a (a + 1) (1 / 2)) := by
        field_simp [ha0, hhalf]
      _ = a * (2 : ℝ) ^ a * Real.batemanG a := by rw [← hint, hpow]
      _ = (2 : ℝ) ^ a * a * Real.batemanG a := by ring
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
  have h2f1_cast : ((ordinaryHypergeometric a a (a + 1) (1 / 2) : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (a : ℂ) ((a : ℂ) + 1) (1 / 2 : ℂ) := by
    rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    simp [smul_eq_mul, ascPochhammer_eval_ofReal]
  rw [h2f1_cast] at hcast
  push_cast [ofReal_cpow zero_le_two] at hcast
  rwa [← batemanG_ofReal] at hcast

private lemma ascPochhammer_succ_left_eval_complex (k : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (k + 1)).eval z = z * (ascPochhammer ℂ k).eval (z + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma analyticOnNhd_ordinaryHypergeometric_self_add_one_half :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ordinaryHypergeometric z z (z + 1) (1 / 2 : ℂ))
      {z : ℂ | ∀ m : ℕ, z + (m : ℂ) ≠ 0} := by
  let U : Set ℂ := {z : ℂ | ∀ m : ℕ, z + (m : ℂ) ≠ 0}
  let term : ℕ → ℂ → ℂ := fun k z ↦
    ((ascPochhammer ℂ k).eval z / (k ! : ℂ)) * (z / (z + (k : ℂ))) * (1 / 2 : ℂ) ^ k
  have hterm_eq : ∀ z ∈ U, ordinaryHypergeometric z z (z + 1) (1 / 2 : ℂ) = ∑' k : ℕ, term k z := by
    intro z hz
    rw [ordinaryHypergeometric_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp only [term, smul_eq_mul]
    have hpoch : (ascPochhammer ℂ k).eval (z + 1) * z =
        (ascPochhammer ℂ k).eval z * (z + (k : ℂ)) := by
      rw [mul_comm _ z, ← ascPochhammer_succ_left_eval_complex, ascPochhammer_succ_eval]
    have hzk : z + (k : ℂ) ≠ 0 := hz k
    have hpoch_ne : (ascPochhammer ℂ k).eval (z + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨r, _, hzr⟩
      exact hz (r + 1) (by push_cast; linear_combination hzr)
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    calc
      ((k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval z * (ascPochhammer ℂ k).eval z *
            ((ascPochhammer ℂ k).eval (z + 1))⁻¹) * (1 / 2 : ℂ) ^ k =
          ((ascPochhammer ℂ k).eval z * ((ascPochhammer ℂ k).eval z * (z + (k : ℂ))) /
            ((k ! : ℂ) * ((ascPochhammer ℂ k).eval (z + 1) * (z + (k : ℂ))))) *
            (1 / 2 : ℂ) ^ k := by
        field_simp [hkf, hpoch_ne, hzk]
      _ = ((ascPochhammer ℂ k).eval z * ((ascPochhammer ℂ k).eval (z + 1) * z) /
            ((k ! : ℂ) * ((ascPochhammer ℂ k).eval (z + 1) * (z + (k : ℂ))))) *
            (1 / 2 : ℂ) ^ k := by
        rw [hpoch]
      _ = ((ascPochhammer ℂ k).eval z / (k ! : ℂ)) * (z / (z + (k : ℂ))) * (1 / 2 : ℂ) ^ k := by
        field_simp [hkf, hpoch_ne, hzk]
  refine AnalyticOnNhd.congr isOpen_forall_add_natCast_ne_zero (fun z₀ hz₀ ↦ ?_)
    fun z hz ↦ (hterm_eq z hz).symm
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_ball_linear_lower_bound hz₀
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_forall_add_natCast_ne_zero z₀ hz₀
  let r : ℝ := min (min δ ε) (1 / 2)
  have hr : 0 < r := lt_min (lt_min hδ hε) (by norm_num)
  have hr_sub : Metric.ball z₀ r ⊆ U :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hball_sub
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let u : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval R / (k ! : ℝ)) * (R / c) * (1 / 2 : ℝ) ^ k
  have hu : Summable u := by
    have hs1 := (hasSum_ordinaryHypergeometric R (1 : ℝ) (1 : ℝ)
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
    have hsum_bin : Summable fun k : ℕ ↦
        ((ascPochhammer ℝ k).eval R / (k ! : ℝ)) * (1 / 2 : ℝ) ^ k := by
      refine hs1.congr fun k ↦ ?_
      have h1ne : (ascPochhammer ℝ k).eval (1 : ℝ) ≠ 0 :=
        (ascPochhammer_pos k (1 : ℝ) zero_lt_one).ne'
      field_simp [h1ne]
    exact (hsum_bin.mul_left (R / c)).congr fun k ↦ by dsimp only [u]; ring
  have hdiff_ball : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' k : ℕ, term k w) (Metric.ball z₀ r) := by
    refine differentiableOn_tsum_of_summable_norm hu (fun k z hz ↦ ?_) Metric.isOpen_ball
      (fun k w hw ↦ ?_)
    · have hzk : z + (k : ℂ) ≠ 0 := hr_sub hz k
      have hp : DifferentiableAt ℂ (fun w : ℂ ↦ (ascPochhammer ℂ k).eval w) z := by
        clear hzk
        induction k with
        | zero => simp
        | succ k ih =>
          simp only [ascPochhammer_succ_eval]
          exact ih.mul (differentiableAt_fun_id.add_const _)
      have hid : DifferentiableAt ℂ (fun w : ℂ ↦ w) z := differentiableAt_fun_id
      have hadd : DifferentiableAt ℂ (fun w : ℂ ↦ w + (k : ℂ)) z := hid.add_const _
      exact ((hp.div_const _).mul (hid.div hadd hzk)).mul_const _ |>.differentiableWithinAt
    · have hwδ : w ∈ Metric.ball z₀ δ :=
        Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw
      have hwhalf : ‖w - z₀‖ < 1 / 2 := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        exact hw.trans_le (min_le_right _ _)
      have hw_le_R : ‖w‖ ≤ R := by
        dsimp only [R]
        linarith [norm_le_insert' w z₀]
      have hpoch_le : ‖(ascPochhammer ℂ k).eval w‖ ≤ (ascPochhammer ℝ k).eval R := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
          have hstep : ‖w + (k : ℂ)‖ ≤ R + (k : ℝ) := by
            calc
              ‖w + (k : ℂ)‖ ≤ ‖w‖ + ‖(k : ℂ)‖ := norm_add_le _ _
              _ ≤ R + (k : ℝ) := by simpa using add_le_add_right hw_le_R (k : ℝ)
          have hpos_rhs : 0 ≤ (ascPochhammer ℝ k).eval R :=
            (ascPochhammer_pos k R hR).le
          exact mul_le_mul ih hstep (norm_nonneg _) hpos_rhs
      have hden_ge : c ≤ ‖w + (k : ℂ)‖ := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc
          c = c * 1 := (mul_one c).symm
          _ ≤ c * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hk1 hc.le
          _ ≤ ‖w + (k : ℂ)‖ := hbound w hwδ k
      have hquot_le : ‖w‖ / ‖w + (k : ℂ)‖ ≤ R / c :=
        div_le_div₀ (by positivity) hw_le_R hc hden_ge
      simp only [term, u, norm_mul, norm_div, Complex.norm_natCast, norm_pow, norm_one,
        Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (div_le_div_of_nonneg_right hpoch_le (by positivity)) hquot_le
          (by positivity) (div_nonneg (ascPochhammer_pos k R hR).le (Nat.cast_nonneg _)))
        (by positivity)
  exact hdiff_ball.analyticOnNhd Metric.isOpen_ball z₀ (Metric.mem_ball_self hr)

/-- Gauss hypergeometric evaluation `₂F₁(a, a; a + 1; 1 / 2) = 2 ^ a * a * β(a)` for all
`a ∈ ℂ \ {-ℕ}`. -/
theorem ordinaryHypergeometric_self_add_one_half {a : ℂ} (ha : ∀ m : ℕ, a + (m : ℂ) ≠ 0) :
    ordinaryHypergeometric a a (a + 1) (1 / 2 : ℂ) = (2 : ℂ) ^ a * a * batemanG a := by
  let U : Set ℂ := {z : ℂ | ∀ m : ℕ, z + (m : ℂ) ≠ 0}
  have hU_conn : IsConnected U := by
    have hcount : ({z : ℂ | ∃ m : ℕ, z = -(m : ℂ)} : Set ℂ).Countable := by
      refine (Set.countable_range fun m : ℕ ↦ -(m : ℂ)).mono fun z hz ↦ ?_
      obtain ⟨m, hm⟩ := hz
      exact ⟨m, hm.symm⟩
    have hcompl : U = ({z : ℂ | ∃ m : ℕ, z = -(m : ℂ)})ᶜ := by
      ext z
      simp only [U, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists]
      exact forall_congr' fun m ↦ ⟨fun h hm ↦ h (by linear_combination hm),
        fun h hm ↦ h (by linear_combination hm)⟩
    rw [hcompl]
    exact hcount.isConnected_compl_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis Complex.basisOneI]; simp)
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ ordinaryHypergeometric z z (z + 1) (1 / 2 : ℂ)) U :=
    analyticOnNhd_ordinaryHypergeometric_self_add_one_half
  have hg : AnalyticOnNhd ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z * z * batemanG z) U := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (2 : ℂ) ^ w * w) z :=
      (analyticAt_const.cpow analyticAt_id (Or.inl (by norm_num))).mul analyticAt_id
    have hhalf0 : ∀ m : ℕ, (z + 1) * (1 / 2 : ℂ) + (m : ℂ) ≠ 0 := fun m hm ↦
      hz (2 * m + 1) (by push_cast; linear_combination 2 * hm)
    have hhalf1 : ∀ m : ℕ, z * (1 / 2 : ℂ) + (m : ℂ) ≠ 0 := fun m hm ↦
      hz (2 * m) (by push_cast; linear_combination 2 * hm)
    have hdig0 : polygamma 0 = digamma := funext polygamma_zero
    have hg1 : AnalyticAt ℂ (fun w : ℂ ↦ (w + 1) * (1 / 2 : ℂ)) z :=
      ((analyticAt_id (𝕜 := ℂ)).add analyticAt_const).mul analyticAt_const
    have hg2 : AnalyticAt ℂ (fun w : ℂ ↦ w * (1 / 2 : ℂ)) z :=
      (analyticAt_id (𝕜 := ℂ)).mul analyticAt_const
    have hd1 : AnalyticAt ℂ (fun w : ℂ ↦ digamma ((w + 1) * (1 / 2 : ℂ))) z :=
      (hdig0 ▸ analyticAt_polygamma 0 hhalf0).comp
        (g := digamma) (f := fun w : ℂ ↦ (w + 1) * (1 / 2 : ℂ)) hg1
    have hd2 : AnalyticAt ℂ (fun w : ℂ ↦ digamma (w * (1 / 2 : ℂ))) z :=
      (hdig0 ▸ analyticAt_polygamma 0 hhalf1).comp
        (g := digamma) (f := fun w : ℂ ↦ w * (1 / 2 : ℂ)) hg2
    have hbg : AnalyticAt ℂ batemanG z := by
      have heq : batemanG = fun w : ℂ ↦
          (digamma ((w + 1) * (1 / 2 : ℂ)) - digamma (w * (1 / 2 : ℂ))) * (1 / 2 : ℂ) := by
        ext w; simp [batemanG_def, div_eq_mul_inv]
      rw [heq]
      exact (hd1.sub hd2).mul analyticAt_const
    exact h1.mul hbg
  have h1_mem : (1 : ℂ) ∈ U := fun m hm ↦ by
    have : (1 + (m : ℝ)) ≠ 0 := by positivity
    exact this (by exact_mod_cast hm)
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (1 : ℂ),
      ordinaryHypergeometric z z (z + 1) (1 / 2 : ℂ) = (2 : ℂ) ^ z * z * batemanG z := by
    have hreal_tendsto : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      exact ofReal_ne_one.mpr hx.ne'
    have hfreq_real : ∀ᶠ x : ℝ in 𝓝[>] (1 : ℝ),
        ordinaryHypergeometric (x : ℂ) (x : ℂ) ((x : ℂ) + 1) (1 / 2 : ℂ) =
          (2 : ℂ) ^ (x : ℂ) * (x : ℂ) * batemanG (x : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      exact ordinaryHypergeometric_self_add_one_half_of_real_pos (zero_lt_one.trans hx)
    exact hreal_tendsto.frequently hfreq_real.frequently
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU_conn.isPreconnected h1_mem hfreq ha

/-! ### 2. Complex Lower Incomplete Gamma Function -/

/-- The Kummer complex lower incomplete Gamma function
`γ(s, z) = (z ^ s / s) * ₁F₁(s; s + 1; -z)`. -/
@[pp_nodot]
def lowerIncompleteGammaKummer (s z : ℂ) : ℂ :=
  (z ^ s / s) * kummerM s (s + 1) (-z)

/-- Definitional expansion of `Complex.lowerIncompleteGammaKummer`. -/
theorem lowerIncompleteGammaKummer_def (s z : ℂ) :
    lowerIncompleteGammaKummer s z = (z ^ s / s) * kummerM s (s + 1) (-z) :=
  rfl

/-- Kummer evaluation `₁F₁(a; a + 1; -z) = a * z ^ (-a) * γ(a, z)` for `a ≠ 0` and `z ≠ 0`. -/
theorem kummerM_add_one_neg_eq_mul_lowerIncompleteGammaKummer {a z : ℂ} (ha : a ≠ 0)
    (hz : z ≠ 0) :
    kummerM a (a + 1) (-z) = a * z ^ (-a) * lowerIncompleteGammaKummer a z := by
  rw [lowerIncompleteGammaKummer_def, cpow_neg]
  have hza : z ^ a ≠ 0 := by simp [cpow_eq_zero_iff, hz]
  field_simp [ha, hza]

/-- Unit-parameter evaluation `γ(1, z) = 1 - exp (-z)` for `z ≠ 0`. -/
theorem lowerIncompleteGammaKummer_one {z : ℂ} (hz : z ≠ 0) :
    lowerIncompleteGammaKummer 1 z = 1 - exp (-z) := by
  rw [lowerIncompleteGammaKummer_def, cpow_one, div_one, show (1 : ℂ) + 1 = 2 by ring,
    kummerM_one_two (neg_ne_zero.mpr hz)]
  field_simp [hz]
  ring

/-- Bridge between `TauCeti.lowerIncompleteGamma` and `Complex.lowerIncompleteGammaKummer` for
positive real parameters `0 < s` and `0 < x`. -/
theorem ofReal_lowerIncompleteGammaKummer_of_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    (TauCeti.lowerIncompleteGamma s x : ℂ) = lowerIncompleteGammaKummer s x := by
  have hint :
      (TauCeti.lowerIncompleteGamma s x : ℂ) =
      ∫ t in (0 : ℝ)..x, ((t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral hx.le, intervalIntegral.integral_ofReal]
  have hpow :
      (∫ t in (0 : ℝ)..x, ((t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ)) =
      x ^ (s : ℂ) * ∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ ((s : ℂ) - 1) * exp (-(x : ℂ) * (u : ℂ)) := by
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hφ : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun r : ℝ ↦ x * r) x (Set.Ioo 0 1) u := fun u _ ↦
      ((hasDerivAt_id' u).const_mul x).congr_deriv (by ring) |>.hasDerivWithinAt
    have hinj : Set.InjOn (fun r : ℝ ↦ x * r) (Set.Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦
      mul_left_cancel₀ hx.ne' h
    have himg : (fun r : ℝ ↦ x * r) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) x := by
      ext t
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨mul_pos hx hu0, by nlinarith⟩
      · rintro ⟨ht0, ht1⟩
        refine ⟨t / x, ⟨div_pos ht0 hx, (div_lt_one hx).mpr ht1⟩, mul_div_cancel₀ _ hx.ne'⟩
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hφ hinj, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    rw [abs_of_pos hx, real_smul, Real.mul_rpow hx.le hu0.le,
      Real.rpow_sub hx, Real.rpow_one, ofReal_mul, ofReal_mul, ofReal_div,
      ofReal_cpow hx.le, ofReal_cpow hu0.le, ofReal_exp]
    have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have hsub : ((s - 1 : ℝ) : ℂ) = (s : ℂ) - 1 := by push_cast; ring
    rw [hsub, ofReal_neg, ofReal_mul, neg_mul]
    field_simp [hx_ne]
  have hk := kummerM_eq_euler_integral hs (lt_add_of_pos_right s zero_lt_one) (-(x : ℂ))
  have hs1 : ((s + 1 : ℝ) : ℂ) = (s : ℂ) + 1 := by push_cast; ring
  have hsub_real : s + 1 - s = 1 := by ring
  rw [hs1, hsub_real, Real.Gamma_add_one hs.ne', Real.Gamma_one,
    ofReal_mul, ofReal_one, mul_one, sub_self] at hk
  simp_rw [cpow_zero, mul_one] at hk
  have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hGs_ne : (Real.Gamma s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hs).ne'
  have hgam_ratio : ((s : ℂ) * (Real.Gamma s : ℂ)) / (Real.Gamma s : ℂ) = (s : ℂ) := by
    field_simp [hGs_ne]
  rw [hgam_ratio] at hk
  rw [hint, hpow, lowerIncompleteGammaKummer_def, hk]
  have hint_comm :
      (∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((s : ℂ) - 1) * exp (-(x : ℂ) * (u : ℂ))) =
      ∫ t in (0 : ℝ)..1, exp (-(x : ℂ) * (t : ℂ)) * (t : ℂ) ^ ((s : ℂ) - 1) := by
    refine intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _
  rw [hint_comm]
  field_simp [hs_ne]

/-! ### 3. Complex Incomplete Beta Function -/

/-- The complex incomplete Beta function `Β_z(a, b) = (z ^ a / a) * ₂F₁(a, 1 - b; a + 1; z)`. -/
@[pp_nodot]
def incompleteBeta (a b z : ℂ) : ℂ :=
  (z ^ a / a) * ordinaryHypergeometric a (1 - b) (a + 1) z

/-- Definitional expansion of `Complex.incompleteBeta`. -/
theorem incompleteBeta_def (a b z : ℂ) :
    incompleteBeta a b z = (z ^ a / a) * ordinaryHypergeometric a (1 - b) (a + 1) z :=
  rfl

/-- Gauss hypergeometric evaluation `₂F₁(a, b; a + 1; z) = a * z ^ (-a) * Β_z(a, 1 - b)` for
`a ≠ 0` and `z ≠ 0`. -/
theorem ordinaryHypergeometric_add_one_eq_mul_incompleteBeta {a b z : ℂ} (ha : a ≠ 0) (hz : z ≠ 0) :
    ordinaryHypergeometric a b (a + 1) z = a * z ^ (-a) * incompleteBeta a (1 - b) z := by
  rw [incompleteBeta_def, sub_sub_cancel, cpow_neg]
  have hza : z ^ a ≠ 0 := by simp [cpow_eq_zero_iff, hz]
  field_simp [ha, hza]

/-- Unit-argument Gamma quotient evaluation `Β_1(a, b) = Γ(a) * Γ(b) / Γ(a + b)` for
`a ∉ -ℕ` and `0 < b.re`. -/
theorem incompleteBeta_one_eq_gamma_div_gamma {a b : ℂ} (ha : ∀ m : ℕ, a + (m : ℂ) ≠ 0)
    (hb : 0 < b.re) :
    incompleteBeta a b 1 = Gamma a * Gamma b / Gamma (a + b) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hc : ∀ n : ℕ, a + 1 + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using ha (n + 1)
  have hre : 0 < ((a + 1) - a - (1 - b)).re := by
    have heq : (a + 1) - a - (1 - b) = b := by ring
    rwa [heq]
  have h1 : ordinaryHypergeometric a (1 - b) (a + 1) 1 =
      ∑' k : ℕ, ordinaryHypergeometricCoefficient a (1 - b) (a + 1) k := by
    rw [ordinaryHypergeometric_eq_tsum]
    simp
  rw [incompleteBeta_def, one_cpow, one_div, h1,
    tsum_ordinaryHypergeometricCoefficient (a := a) (b := 1 - b) (c := a + 1) hc hre]
  have hsub1 : (a + 1) - a = 1 := by ring
  have hsub2 : (a + 1) - (1 - b) = a + b := by ring
  rw [hsub1, hsub2, sub_sub_cancel, Gamma_one, one_mul, Gamma_add_one a ha0]
  field_simp [ha0]

/-- Unit-argument Euler Beta integral bridge `Β_1(a, b) = Β(a, b)` for `0 < a.re` and
`0 < b.re`. -/
theorem incompleteBeta_one_eq_betaIntegral {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    incompleteBeta a b 1 = betaIntegral a b := by
  have ha_pole : ∀ m : ℕ, a + (m : ℂ) ≠ 0 := fun m hm ↦ by
    have hre := congrArg re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hst : 0 < (a + b).re := by rw [add_re]; exact add_pos ha hb
  have hGab : Gamma (a + b) ≠ 0 := Gamma_ne_zero fun m hm ↦ by
    have hre := congrArg re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [incompleteBeta_one_eq_gamma_div_gamma ha_pole hb, div_eq_iff hGab,
    Gamma_mul_Gamma_eq_betaIntegral ha hb, mul_comm]

/-- Positive-real bridge `(I_x(a, b) * Β(a, b) : ℂ) = Β_x(a, b)` for `0 < a`, `0 < b`, and
`0 < x < 1`. -/
theorem ofReal_incompleteBeta_of_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ((TauCeti.regularizedIncompleteBeta a b x * ProbabilityTheory.beta a b : ℝ) : ℂ) =
      incompleteBeta a b x := by
  have h1 := TauCeti.regularizedIncompleteBeta_eq_ordinaryHypergeometric ha hb hx0.le hx1
  have hbeta_ne : ProbabilityTheory.beta a b ≠ 0 := (ProbabilityTheory.beta_pos ha hb).ne'
  have h2 : TauCeti.regularizedIncompleteBeta a b x * ProbabilityTheory.beta a b =
      (x ^ a / a) * ordinaryHypergeometric a (1 - b) (a + 1) x := by
    rw [h1]
    field_simp [hbeta_ne]
  have h3 := congrArg (fun r : ℝ ↦ (r : ℂ)) h2
  have h2f1_cast : ((ordinaryHypergeometric a (1 - b) (a + 1) x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (1 - (b : ℂ)) ((a : ℂ) + 1) (x : ℂ) := by
    rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    simp [smul_eq_mul, ascPochhammer_eval_ofReal]
  rw [ofReal_mul, ofReal_mul, ofReal_div, ofReal_cpow hx0.le, h2f1_cast] at h3
  simpa [incompleteBeta_def] using h3

end Complex

namespace Hypergeometric

private lemma ascPochhammer_succ_left_eval_complex (k : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (k + 1)).eval z = z * (ascPochhammer ℂ k).eval (z + 1) := by
  have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma lagrange_inv_prod_add {m : ℕ} (hm : 1 ≤ m) {b : Fin m → ℂ}
    (hb_inj : Function.Injective b)
    {w : ℂ} (hw : ∀ j : Fin m, b j + w ≠ 0) :
    (∏ s : Fin m, (b s + w)⁻¹) =
      ∑ j : Fin m, ((b j + w) * ∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹ := by
  let P : ℂ[X] := ∑ j : Fin m,
    Polynomial.C (∏ l ∈ Finset.univ.erase j, (b j - b l)⁻¹) *
      ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b l))
  have hdeg : P.natDegree < m := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hterm : ∀ j : Fin (m' + 1),
        (Polynomial.C (∏ l ∈ Finset.univ.erase j, (b j - b l)⁻¹) *
          ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b l))).natDegree < m' + 1 := by
      intro j
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
      have hprod_deg : ∀ t : Finset (Fin (m' + 1)),
          (∏ l ∈ t, (Polynomial.X - Polynomial.C (b l))).natDegree ≤ t.card := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          refine Polynomial.natDegree_mul_le.trans ?_
          rw [Polynomial.natDegree_X_sub_C]
          omega
      have hcard : (Finset.univ.erase j : Finset (Fin (m' + 1))).card = m' := by simp
      exact (hprod_deg (Finset.univ.erase j)).trans_lt (by omega)
    suffices h : ∀ s : Finset (Fin (m' + 1)),
        (∑ j ∈ s, Polynomial.C (∏ l ∈ Finset.univ.erase j, (b j - b l)⁻¹) *
          ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b l))).natDegree < m' + 1 from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hterm a) ih)
  have heval : ∀ i : Fin m, P.eval (b i) = 1 := by
    intro i
    simp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single i]
    · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      have hinv_prod : (∏ l ∈ Finset.univ.erase i, (b i - b l)⁻¹) =
          (∏ l ∈ Finset.univ.erase i, (b i - b l))⁻¹ :=
        Finset.prod_inv_distrib (fun l ↦ b i - b l)
      rw [hinv_prod]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr fun h ↦
        (Finset.ne_of_mem_erase hl) (hb_inj h.symm))
    · intro j _ hji
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero (f := fun l ↦ b i - b l) hi_mem (sub_self _))
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hP_eq : P = 1 := by
    by_contra hP_ne
    have hsub_ne : P - 1 ≠ 0 := sub_ne_zero.mpr hP_ne
    have hsub_deg : (P - 1).natDegree < m := by
      refine (Polynomial.natDegree_sub_le P 1).trans_lt ?_
      simpa using hdeg
    have hsubset : Finset.univ.image b ⊆ (P - 1).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_one, heval i, sub_self]
    have hcard_le : m ≤ (P - 1).natDegree := by
      calc
        m = (Finset.univ.image b).card := by
          rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
        _ ≤ (P - 1).roots.toFinset.card := Finset.card_le_card hsubset
        _ ≤ Multiset.card (P - 1).roots := Multiset.toFinset_card_le _
        _ ≤ (P - 1).natDegree := Polynomial.card_roots' _
    omega
  have hP_negw := congrArg (fun Q : ℂ[X] ↦ Q.eval (-w)) hP_eq
  simp only [P, Polynomial.eval_one] at hP_negw
  rw [← Polynomial.coe_evalRingHom, map_sum] at hP_negw
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at hP_negw
  have hterm_flip : ∀ j : Fin m,
      (∏ l ∈ Finset.univ.erase j, (b j - b l)⁻¹) * (∏ l ∈ Finset.univ.erase j, (-w - b l)) =
        (∏ s : Fin m, (b s + w)) *
          ((b j + w) * ∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹ := by
    intro j
    have hquot : ∀ l ∈ Finset.univ.erase j, (b j - b l)⁻¹ * (-w - b l) =
        (b l + w) * (b l - b j)⁻¹ := by
      intro l hl
      have hne : b l - b j ≠ 0 := sub_ne_zero.mpr fun h ↦
        (Finset.ne_of_mem_erase hl) (hb_inj h)
      have hne' : b j - b l ≠ 0 := fun h ↦ hne (by linear_combination -h)
      field_simp [hne, hne']
      ring
    have hprod_quot :
        (∏ l ∈ Finset.univ.erase j, (b j - b l)⁻¹) * (∏ l ∈ Finset.univ.erase j, (-w - b l)) =
        (∏ l ∈ Finset.univ.erase j, (b l + w)) * (∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹ := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hquot, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib]
    have hfull : (b j + w) * ∏ l ∈ Finset.univ.erase j, (b l + w) = ∏ s : Fin m, (b s + w) :=
      Finset.mul_prod_erase Finset.univ (fun s ↦ b s + w) (Finset.mem_univ j)
    have hbj_ne : b j + w ≠ 0 := hw j
    rw [hprod_quot, mul_inv]
    calc
      (∏ l ∈ Finset.univ.erase j, (b l + w)) * (∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹ =
          ((b j + w) * ∏ l ∈ Finset.univ.erase j, (b l + w)) *
            ((b j + w)⁻¹ * (∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹) := by
        field_simp [hbj_ne]
      _ = (∏ s : Fin m, (b s + w)) *
            ((b j + w)⁻¹ * (∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹) := by
        rw [hfull]
  have hsum_eq : (1 : ℂ) = (∏ s : Fin m, (b s + w)) *
      ∑ j : Fin m, ((b j + w) * ∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹ := by
    rw [← hP_negw]
    simp_rw [hterm_flip, ← Finset.mul_sum]
  have hprod_pos_ne : (∏ s : Fin m, (b s + w)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ hw s
  have hcancel : (∏ s : Fin m, (b s + w)) * (∏ s : Fin m, (b s + w)⁻¹) =
      (∏ s : Fin m, (b s + w)) *
        ∑ j : Fin m, ((b j + w) * ∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹ := by
    rw [Finset.prod_inv_distrib, mul_inv_cancel₀ hprod_pos_ne, ← hsum_eq]
  exact mul_left_cancel₀ hprod_pos_ne hcancel

/-- Partial-fraction reduction of `_{m+1}F_m(a, b₁, …, bₘ; b₁ + 1, …, bₘ + 1; z)` in terms of
`Complex.incompleteBeta` for `1 ≤ m`, distinct parameters `b_i ≠ b_j`, and `0 < ‖z‖ < 1`. -/
theorem generalized_succ_eq_sum_incompleteBeta {m : ℕ} (hm : 1 ≤ m) (a : ℂ) (b : Fin m → ℂ)
    (hb_inj : Function.Injective b) (hb_pole : ∀ j : Fin m, ∀ k : ℕ, b j + (k : ℂ) ≠ 0)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    generalized (Fin.cons a b) (fun j : Fin m ↦ b j + 1) z =
      (∏ s : Fin m, b s) * ∑ j : Fin m,
        z ^ (-b j) * Complex.incompleteBeta (b j) (1 - a) z /
          ∏ l ∈ Finset.univ.erase j, (b l - b j) := by
  have hterm : ∀ k : ℕ,
      generalizedCoeff (Fin.cons a b) (fun j : Fin m ↦ b j + 1) z k =
        (∏ s : Fin m, b s) * ∑ j : Fin m,
          (ordinaryHypergeometricCoefficient (b j) a (b j + 1) k * z ^ k) /
            (b j * ∏ l ∈ Finset.univ.erase j, (b l - b j)) := by
    intro k
    rw [generalizedCoeff_def, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hpoch_ratio : ∀ s : Fin m,
        (ascPochhammer ℂ k).eval (b s) / (ascPochhammer ℂ k).eval (b s + 1) =
          b s / (b s + (k : ℂ)) := by
      intro s
      have h1 : (ascPochhammer ℂ k).eval (b s + 1) * b s =
          (ascPochhammer ℂ k).eval (b s) * (b s + (k : ℂ)) := by
        rw [mul_comm _ (b s), ← ascPochhammer_succ_left_eval_complex, ascPochhammer_succ_eval]
      have hne1 : (ascPochhammer ℂ k).eval (b s + 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨r, _, hzr⟩
        exact hb_pole s (r + 1) (by push_cast; linear_combination hzr)
      have hne2 : b s + (k : ℂ) ≠ 0 := hb_pole s k
      rw [div_eq_div_iff hne1 hne2, mul_comm (b s)]
      exact h1.symm
    have hpart := lagrange_inv_prod_add hm hb_inj (w := (k : ℂ)) (fun j ↦ hb_pole j k)
    have hcoeff_j : ∀ j : Fin m,
        ordinaryHypergeometricCoefficient (b j) a (b j + 1) k / b j =
          ((ascPochhammer ℂ k).eval a / (k ! : ℂ)) * (b j + (k : ℂ))⁻¹ := by
      intro j
      simp only [ordinaryHypergeometricCoefficient]
      have hbj0 : b j ≠ 0 := fun h ↦ hb_pole j 0 (by simp [h])
      have h1 : (ascPochhammer ℂ k).eval (b j + 1) * b j =
          (ascPochhammer ℂ k).eval (b j) * (b j + (k : ℂ)) := by
        rw [mul_comm _ (b j), ← ascPochhammer_succ_left_eval_complex, ascPochhammer_succ_eval]
      have hne0 : (ascPochhammer ℂ k).eval (b j) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨r, _, hzr⟩
        exact hb_pole j r (by linear_combination hzr)
      have hne1 : (ascPochhammer ℂ k).eval (b j + 1) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨r, _, hzr⟩
        exact hb_pole j (r + 1) (by push_cast; linear_combination hzr)
      have hne2 : b j + (k : ℂ) ≠ 0 := hb_pole j k
      have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      calc
        (k ! : ℂ)⁻¹ * (ascPochhammer ℂ k).eval (b j) * (ascPochhammer ℂ k).eval a *
              ((ascPochhammer ℂ k).eval (b j + 1))⁻¹ / b j =
            ((ascPochhammer ℂ k).eval (b j) * (b j + (k : ℂ))) * (ascPochhammer ℂ k).eval a /
              ((k ! : ℂ) * ((ascPochhammer ℂ k).eval (b j + 1) * b j) * (b j + (k : ℂ))) := by
          field_simp [hbj0, hne0, hne1, hne2, hkf]
        _ = ((ascPochhammer ℂ k).eval a / (k ! : ℂ)) * (b j + (k : ℂ))⁻¹ := by
          rw [h1]
          field_simp [hbj0, hne0, hne1, hne2, hkf]
    have hprod_div :
        (∏ s : Fin m, (ascPochhammer ℂ k).eval (b s)) /
          (∏ s : Fin m, (ascPochhammer ℂ k).eval (b s + 1)) =
        (∏ s : Fin m, b s) * (∏ s : Fin m, (b s + (k : ℂ))⁻¹) := by
      rw [← Finset.prod_div_distrib]
      simp_rw [hpoch_ratio, div_eq_mul_inv, Finset.prod_mul_distrib]
    have hkf : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    calc
      (ascPochhammer ℂ k).eval a * (∏ s : Fin m, (ascPochhammer ℂ k).eval (b s)) * z ^ k /
            ((k ! : ℂ) * ∏ s : Fin m, (ascPochhammer ℂ k).eval (b s + 1)) =
          ((ascPochhammer ℂ k).eval a / (k ! : ℂ)) * z ^ k *
            ((∏ s : Fin m, (ascPochhammer ℂ k).eval (b s)) /
              (∏ s : Fin m, (ascPochhammer ℂ k).eval (b s + 1))) := by
        field_simp [hkf]
      _ = (∏ s : Fin m, b s) *
            (((ascPochhammer ℂ k).eval a / (k ! : ℂ)) * z ^ k *
              (∏ s : Fin m, (b s + (k : ℂ))⁻¹)) := by
        rw [hprod_div]; ring
      _ = (∏ s : Fin m, b s) * ∑ j : Fin m,
            (ordinaryHypergeometricCoefficient (b j) a (b j + 1) k * z ^ k) /
              (b j * ∏ l ∈ Finset.univ.erase j, (b l - b j)) := by
        rw [hpart, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hstep : ordinaryHypergeometricCoefficient (b j) a (b j + 1) k * z ^ k /
            (b j * ∏ l ∈ Finset.univ.erase j, (b l - b j)) =
            (ordinaryHypergeometricCoefficient (b j) a (b j + 1) k / b j) * z ^ k *
              (∏ l ∈ Finset.univ.erase j, (b l - b j))⁻¹ := by
          rw [div_mul_eq_mul_div, ← div_div, div_eq_mul_inv]
        rw [hstep, hcoeff_j j, mul_inv]
        ring
  have hsum_j : ∀ j : Fin m,
      Summable fun k : ℕ ↦
        (ordinaryHypergeometricCoefficient (b j) a (b j + 1) k * z ^ k) /
          (b j * ∏ l ∈ Finset.univ.erase j, (b l - b j)) := by
    intro j
    have hs := (hasSum_ordinaryHypergeometric (b j) a (b j + 1) hz1).summable
    exact (hs.div_const (b j * ∏ l ∈ Finset.univ.erase j, (b l - b j))).congr fun k ↦ by
      simp
  rw [generalized_def]
  simp_rw [hterm]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun j _ ↦ hsum_j j]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2f1_j : (∑' k : ℕ, ordinaryHypergeometricCoefficient (b j) a (b j + 1) k * z ^ k) =
      ordinaryHypergeometric (b j) a (b j + 1) z := by
    rw [ordinaryHypergeometric_eq_tsum]
    simp
  rw [tsum_div_const, h2f1_j]
  have hbj0 : b j ≠ 0 := fun h ↦ hb_pole j 0 (by simp [h])
  rw [Complex.ordinaryHypergeometric_add_one_eq_mul_incompleteBeta hbj0 hz0]
  field_simp [hbj0]

end Hypergeometric
