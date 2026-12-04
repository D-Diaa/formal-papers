/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P3.LeftHardy
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P3.LogExpDecay
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# Complements on the Mellin Transform and Left Half-Plane Hardy Spaces

This module develops vertical `L^p(ℝ, dy)` estimates and left half-plane Hardy space `H^p(ℂ_{<b})`
membership for Mellin transforms of functions on `(0, ∞)` with logarithmic-exponential decay,
together with meromorphicity and rapid vertical decay for shifted and reflected Mellin products,
all proved unconditionally under standard Lean axioms:

1. **Rapid vertical decay and vertical `L^p` bounds**: closed-strip `|y| ^ (-N)` decay, `L^p(ℝ, dy)`
   slice membership, and split `L^p` norm inequalities in both logarithmic and Haar `(0, ∞)`
   coordinates.
2. **Left half-plane Hardy membership**: for `φ` supported in `(1, ∞)` with `HasLogExpDecay φ`,
   `mellin φ` belongs to `H^p(ℂ_{<b})` for every `p ≥ 1` and `b : ℝ`.
3. **Shifted/reflected transforms and meromorphic products**: reduction of `s ↦ mellin φ (s + n)`
   and `s ↦ mellin φ (n - s)` to weighted/inverted Mellin transforms, entireness, strip
   boundedness, vertical `L^p` bounds, meromorphicity preservation, and rapid vertical decay for
   products `f(s) * mellin φ (s ± n)` when `f` has polynomial vertical growth.

## Main results

- `PaperLib.MeasureTheory.HasLogExpDecay.exists_norm_mellin_le_abs_zpow_neg`: rapid vertical
  decay on any closed vertical strip `a ≤ Re s ≤ b`.
- `PaperLib.MeasureTheory.HasLogExpDecay.memLp_mellin_vertical`,
  `PaperLib.MeasureTheory.HasLogExpDecay.lpNorm_mellin_vertical_le_sharp`,
  `PaperLib.MeasureTheory.HasLogExpDecay.lpNorm_mellin_vertical_le_Ioi_sharp`,
  `PaperLib.MeasureTheory.HasLogExpDecay.lpNorm_mellin_vertical_le`: vertical `L^p(ℝ, dy)`
  membership and split norm inequalities (with both `max |a| |b|` and `max |a| |b| + N` weights).
- `PaperLib.MeasureTheory.HasLogExpDecay.isLeftHalfPlaneHardy_mellin`: Hardy space `H^p(ℂ_{<b})`
  membership for `(1, ∞)`-supported `HasLogExpDecay` functions.
- `PaperLib.MeasureTheory.mellin_add_int_eq`, `PaperLib.MeasureTheory.mellin_int_sub_eq`,
  `PaperLib.MeasureTheory.HasLogExpDecay.differentiable_mellin_add_int`,
  `PaperLib.MeasureTheory.HasLogExpDecay.differentiable_mellin_int_sub`,
  `PaperLib.MeasureTheory.HasLogExpDecay.lpNorm_mellin_add_int_vertical_le`,
  `PaperLib.MeasureTheory.HasLogExpDecay.lpNorm_mellin_int_sub_vertical_le`,
  `PaperLib.MeasureTheory.HasLogExpDecay.exists_bound_mellin_add_int_on_strip`,
  `PaperLib.MeasureTheory.HasLogExpDecay.exists_bound_mellin_int_sub_on_strip`: shift/reflection
  identities, entireness, vertical `L^p` estimates, and strip boundedness.
- `PaperLib.MeasureTheory.HasLogExpDecay.meromorphicOn_mul_mellin_add_int`,
  `PaperLib.MeasureTheory.HasLogExpDecay.meromorphicOn_mul_mellin_int_sub`,
  `PaperLib.MeasureTheory.HasLogExpDecay.exists_norm_mul_mellin_add_int_le`,
  `PaperLib.MeasureTheory.HasLogExpDecay.exists_norm_mul_mellin_int_sub_le`: meromorphicity
  preservation and rapid vertical decay of `f(s) * mellin φ (s + n)` and
  `f(s) * mellin φ (n - s)` for functions `f` with polynomial vertical growth on `a < σ < b`.
- `PaperLib.MeasureTheory.exists_mellin_isLeftHalfPlaneHardy_ne_zero`,
  `PaperLib.MeasureTheory.meromorphicOn_inv_mul_mellin_gaussian_log`,
  `PaperLib.MeasureTheory.exists_norm_inv_mul_mellin_gaussian_log_le`: concrete evaluations.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Chapters 17
  and 19, ISBN 0-07-100276-6.
* [L. Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and
  Fourier Analysis*][hormander2003] (2003), Classics in Mathematics, Chapter VII (§7.1),
  doi:10.1007/978-3-642-61497-2, ISBN 978-3-642-61497-2.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications 53, Chapter 5 (§5.2), ISBN 978-0-8218-3633-0.

## Tags

Mellin transform, Hardy space, Schwartz space, meromorphic functions, vertical decay
-/

public section

open Filter Set Real Complex
open _root_.MeasureTheory
open scoped Topology

namespace PaperLib.MeasureTheory

/-! ### Rapid vertical decay, `L^p` bounds, and Hardy membership -/

section MellinVerticalLpAndHardy

private lemma integral_norm_comp_exp_mul_exp_nonneg (φ : ℝ → ℂ) (B : ℝ) :
    0 ≤ ∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp (B * |x|) :=
  integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

private lemma aestronglyMeasurable_mellin_vertical {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ) (σ : ℝ) :
    AEStronglyMeasurable (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)) volume :=
  (hφ.differentiable_mellin.continuous.comp
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable

/-- Existential form of rapid vertical decay on a closed strip `a ≤ σ ≤ b`: for every `N : ℕ`,
there exists `C ≥ 0` depending only on `φ, N, a, b` such that
`‖mellin φ (σ + i y)‖ ≤ C * |y| ^ (-(N : ℤ))` for all `σ ∈ [a, b]` and `y ≠ 0`. -/
theorem HasLogExpDecay.exists_norm_mellin_le_abs_zpow_neg {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (N : ℕ) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Icc a b, ∀ y : ℝ, y ≠ 0 →
      ‖mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * |y| ^ (-(N : ℤ)) :=
  ⟨expDecayConst φ N a b, expDecayConst_nonneg φ N a b,
    fun _ hσ _ hy ↦ hφ.norm_mellin_le_expDecayConst_mul_abs_zpow N hσ hy⟩

/-- For every `p ≥ 1` and `σ : ℝ`, the vertical slice `y ↦ mellin φ (σ + i y)` belongs to
`L^p(ℝ, dy)`. -/
theorem HasLogExpDecay.memLp_mellin_vertical {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) :
    MemLp (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp2 : 1 < p * ((2 : ℕ) : ℝ) := by norm_num; linarith
  exact Complex.memLp_of_le_and_inv_pow hp_pos hp2
    (integral_norm_comp_exp_mul_exp_nonneg φ (max |σ| |σ|)) (expDecayConst_nonneg φ 2 σ σ)
    (aestronglyMeasurable_mellin_vertical hφ σ)
    (fun y ↦ hφ.norm_mellin_le_integral_exp ⟨le_rfl, le_rfl⟩ y)
    (fun y hy ↦ hφ.norm_mellin_le_expDecayConst_div_abs_pow 2 ⟨le_rfl, le_rfl⟩ hy)

/-- Sharp vertical `L^p(ℝ, dy)` norm inequality in logarithmic coordinates: for `p ≥ 1`, `N > 1`,
and `σ ∈ [a, b]`, the `L^p` norm of `y ↦ mellin φ (σ + i y)` is bounded by
`((∫ ‖φ(e^x)‖ e^{max(|a|,|b|)|x|} dx)^p + C_{N,a,b}^p ∫_{|y| ≥ 1/2} |y|^{-pN} dy)^{1/p}`. -/
theorem HasLogExpDecay.lpNorm_mellin_vertical_le_sharp {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {p a b σ : ℝ} {N : ℕ} (hp : 1 ≤ p) (hN : 1 < N) (hσ : σ ∈ Set.Icc a b) :
    lpNorm (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ≤
      ((∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp (max |a| |b| * |x|)) ^ p +
        expDecayConst φ N a b ^ p *
          ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hN_real : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpN : 1 < p * (N : ℝ) := by nlinarith
  exact Complex.lpNorm_le_of_le_and_inv_pow hp_pos hpN
    (integral_norm_comp_exp_mul_exp_nonneg φ (max |a| |b|)) (expDecayConst_nonneg φ N a b)
    (aestronglyMeasurable_mellin_vertical hφ σ)
    (fun y ↦ hφ.norm_mellin_le_integral_exp hσ y)
    (fun y hy ↦ hφ.norm_mellin_le_expDecayConst_div_abs_pow N hσ hy)

/-- Sharp vertical `L^p(ℝ, dy)` norm inequality written in Haar `(0, ∞)` coordinates `(dt/t)`
with weight `exp (max |a| |b| * |log t|)`. -/
theorem HasLogExpDecay.lpNorm_mellin_vertical_le_Ioi_sharp {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {p a b σ : ℝ} {N : ℕ} (hp : 1 ≤ p) (hN : 1 < N) (hσ : σ ∈ Set.Icc a b) :
    lpNorm (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ≤
      ((∫ t in Set.Ioi (0 : ℝ), ‖φ t‖ * Real.exp (max |a| |b| * |Real.log t|) / t) ^ p +
        expDecayConst φ N a b ^ p *
          ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p) := by
  rw [← integral_norm_comp_exp_mul_exp_eq_Ioi φ (max |a| |b|)]
  exact HasLogExpDecay.lpNorm_mellin_vertical_le_sharp hφ hp hN hσ

/-- Vertical `L^p(ℝ, dy)` norm inequality in Haar `(0, ∞)` coordinates `(dt/t)` with weight
`exp ((max |a| |b| + N) * |log t|)`. -/
theorem HasLogExpDecay.lpNorm_mellin_vertical_le {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {p a b σ : ℝ} {N : ℕ} (hp : 1 ≤ p) (hN : 1 < N) (hσ : σ ∈ Set.Icc a b) :
    lpNorm (fun y : ℝ ↦ mellin φ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ≤
      ((∫ t in Set.Ioi (0 : ℝ),
          ‖φ t‖ * Real.exp ((max |a| |b| + (N : ℝ)) * |Real.log t|) / t) ^ p +
        expDecayConst φ N a b ^ p *
          ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine (HasLogExpDecay.lpNorm_mellin_vertical_le_Ioi_sharp hφ hp hN hσ).trans ?_
  rw [← integral_norm_comp_exp_mul_exp_eq_Ioi φ (max |a| |b|),
    ← integral_norm_comp_exp_mul_exp_eq_Ioi φ (max |a| |b| + (N : ℝ))]
  have hM1_nonneg : 0 ≤ ∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp (max |a| |b| * |x|) :=
    integral_norm_comp_exp_mul_exp_nonneg φ (max |a| |b|)
  have htail_nonneg :
      0 ≤ expDecayConst φ N a b ^ p *
        ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹ := by
    refine mul_nonneg (Real.rpow_nonneg (expDecayConst_nonneg φ N a b) p) ?_
    exact setIntegral_nonneg (isClosed_le continuous_const continuous_abs).measurableSet fun y _ ↦
      inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg y) _)
  have hint_le :
      (∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp (max |a| |b| * |x|)) ≤
        ∫ x : ℝ, ‖φ (Real.exp x)‖ * Real.exp ((max |a| |b| + (N : ℝ)) * |x|) := by
    have hint1 : Integrable (fun x : ℝ ↦ ‖φ (Real.exp x)‖ * Real.exp (max |a| |b| * |x|)) := by
      simpa only [iteratedDeriv_zero] using
        hφ.integrable_norm_iteratedDeriv_mul_exp 0 (max |a| |b|)
    have hint2 : Integrable (fun x : ℝ ↦
        ‖φ (Real.exp x)‖ * Real.exp ((max |a| |b| + (N : ℝ)) * |x|)) := by
      simpa only [iteratedDeriv_zero] using
        hφ.integrable_norm_iteratedDeriv_mul_exp 0 (max |a| |b| + (N : ℝ))
    refine integral_mono hint1 hint2 fun x ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    nlinarith [abs_nonneg x, (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
  refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hM1_nonneg p) htail_nonneg) ?_
    (by positivity)
  exact add_le_add_left (Real.rpow_le_rpow hM1_nonneg hint_le hp_pos.le) _

/-- If `φ` satisfies `HasLogExpDecay` and is supported in `(1, ∞)`, then its Mellin transform
belongs to the left half-plane Hardy space `H^p(ℂ_{<b})` for every `p ≥ 1` and `b : ℝ`. -/
theorem HasLogExpDecay.isLeftHalfPlaneHardy_mellin {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (hsupp : Function.support φ ⊆ Set.Ioi 1) {p : ℝ} (hp : 1 ≤ p) (b : ℝ) :
    Complex.IsLeftHalfPlaneHardy p b (mellin φ) :=
  Complex.isLeftHalfPlaneHardy_of_uniform_bound_and_inv_pow
    hφ.differentiable_mellin.differentiableOn hp (N := 2) (by decide)
    (integral_norm_comp_exp_mul_exp_nonneg φ |b|) (expDecayConstRight_nonneg φ 2 b)
    (fun σ hσ y ↦ hφ.norm_mellin_le_integral_exp_right hsupp hσ.le y)
    (fun σ hσ y hy ↦ hφ.norm_mellin_le_expDecayConstRight_div_abs_pow hsupp 2 hσ.le hy)

end MellinVerticalLpAndHardy

/-! ### Shifted Mellin transforms and meromorphic products -/

section ShiftedAndMeromorphic

/-- Shifting the Mellin variable by an integer `n : ℤ` corresponds to multiplying `φ` by
`(t : ℂ) ^ n`: `mellin φ (s + n) = mellin (fun t ↦ (t : ℂ) ^ n * φ t) s`. -/
theorem mellin_add_int_eq (φ : ℝ → ℂ) (n : ℤ) (s : ℂ) :
    mellin φ (s + (n : ℂ)) = mellin (fun t : ℝ ↦ (t : ℂ) ^ n * φ t) s := by
  simpa only [smul_eq_mul, Complex.cpow_intCast] using (mellin_cpow_smul φ s (n : ℂ)).symm

/-- Reflecting and shifting the Mellin variable by `n : ℤ` corresponds to inverting and
multiplying by `t ^ (-n)`:
`mellin φ (n - s) = mellin (fun t ↦ (t : ℂ) ^ (-n) * φ t⁻¹) s`. -/
theorem mellin_int_sub_eq (φ : ℝ → ℂ) (n : ℤ) (s : ℂ) :
    mellin φ ((n : ℂ) - s) = mellin (fun t : ℝ ↦ (t : ℂ) ^ (-n) * φ t⁻¹) s := by
  have hs : (n : ℂ) - s = -(s + ((-n : ℤ) : ℂ)) := by push_cast; ring
  rw [hs, ← mellin_comp_inv, ← mellin_cpow_smul (fun t ↦ φ t⁻¹) s ((-n : ℤ) : ℂ)]
  simp only [smul_eq_mul, Complex.cpow_intCast]

/-- The shifted transform `s ↦ mellin φ (s + n)` is entire for every `n : ℤ`. -/
theorem HasLogExpDecay.differentiable_mellin_add_int {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (n : ℤ) :
    Differentiable ℂ (fun s : ℂ ↦ mellin φ (s + (n : ℂ))) := by
  have heq : (fun s : ℂ ↦ mellin φ (s + (n : ℂ))) =
      mellin (fun t : ℝ ↦ (t : ℂ) ^ n * φ t) := funext (mellin_add_int_eq φ n)
  rw [heq]
  exact (hφ.zpow_mul n).differentiable_mellin

/-- The reflected-shifted transform `s ↦ mellin φ (n - s)` is entire for every `n : ℤ`. -/
theorem HasLogExpDecay.differentiable_mellin_int_sub {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (n : ℤ) :
    Differentiable ℂ (fun s : ℂ ↦ mellin φ ((n : ℂ) - s)) := by
  have heq : (fun s : ℂ ↦ mellin φ ((n : ℂ) - s)) =
      mellin (fun t : ℝ ↦ (t : ℂ) ^ (-n) * φ t⁻¹) := funext (mellin_int_sub_eq φ n)
  rw [heq]
  exact (hφ.comp_inv.zpow_mul (-n)).differentiable_mellin

/-- Vertical `L^p(ℝ, dy)` inequality for the shifted transform `s ↦ mellin φ (s + n)` on any
closed strip `a ≤ σ ≤ b`. -/
theorem HasLogExpDecay.lpNorm_mellin_add_int_vertical_le {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (n : ℤ) {p a b σ : ℝ} {N : ℕ} (hp : 1 ≤ p) (hN : 1 < N) (hσ : σ ∈ Set.Icc a b) :
    lpNorm (fun y : ℝ ↦ mellin φ (((σ : ℂ) + (y : ℂ) * Complex.I) + (n : ℂ)))
        (ENNReal.ofReal p) volume ≤
      ((∫ t in Set.Ioi (0 : ℝ),
          ‖(t : ℂ) ^ n * φ t‖ * Real.exp ((max |a| |b| + (N : ℝ)) * |Real.log t|) / t) ^ p +
        expDecayConst (fun t : ℝ ↦ (t : ℂ) ^ n * φ t) N a b ^ p *
          ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p) := by
  have heq : (fun y : ℝ ↦ mellin φ (((σ : ℂ) + (y : ℂ) * Complex.I) + (n : ℂ))) =
      fun y : ℝ ↦ mellin (fun t : ℝ ↦ (t : ℂ) ^ n * φ t) ((σ : ℂ) + (y : ℂ) * Complex.I) :=
    funext fun y ↦ mellin_add_int_eq φ n ((σ : ℂ) + (y : ℂ) * Complex.I)
  rw [heq]
  exact HasLogExpDecay.lpNorm_mellin_vertical_le (hφ.zpow_mul n) hp hN hσ

/-- Vertical `L^p(ℝ, dy)` inequality for the reflected-shifted transform `s ↦ mellin φ (n - s)`
on any closed strip `a ≤ σ ≤ b`. -/
theorem HasLogExpDecay.lpNorm_mellin_int_sub_vertical_le {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (n : ℤ) {p a b σ : ℝ} {N : ℕ} (hp : 1 ≤ p) (hN : 1 < N) (hσ : σ ∈ Set.Icc a b) :
    lpNorm (fun y : ℝ ↦ mellin φ ((n : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I)))
        (ENNReal.ofReal p) volume ≤
      ((∫ t in Set.Ioi (0 : ℝ),
          ‖(t : ℂ) ^ (-n) * φ t⁻¹‖ * Real.exp ((max |a| |b| + (N : ℝ)) * |Real.log t|) / t) ^ p +
        expDecayConst (fun t : ℝ ↦ (t : ℂ) ^ (-n) * φ t⁻¹) N a b ^ p *
          ∫ y : ℝ in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (|y| ^ (p * (N : ℝ)))⁻¹) ^ (1 / p) := by
  have heq : (fun y : ℝ ↦ mellin φ ((n : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I))) =
      fun y : ℝ ↦
        mellin (fun t : ℝ ↦ (t : ℂ) ^ (-n) * φ t⁻¹) ((σ : ℂ) + (y : ℂ) * Complex.I) :=
    funext fun y ↦ mellin_int_sub_eq φ n ((σ : ℂ) + (y : ℂ) * Complex.I)
  rw [heq]
  exact HasLogExpDecay.lpNorm_mellin_vertical_le (hφ.comp_inv.zpow_mul (-n)) hp hN hσ

private lemma exists_bound_mellin_on_strip {ψ : ℝ → ℂ} (hψ : HasLogExpDecay ψ) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖mellin ψ s‖ ≤ M := by
  refine ⟨∫ x : ℝ, ‖ψ (Real.exp x)‖ * Real.exp (max |a| |b| * |x|),
    integral_norm_comp_exp_mul_exp_nonneg ψ (max |a| |b|), fun s hs ↦ ?_⟩
  rw [← Complex.re_add_im s]
  exact hψ.norm_mellin_le_integral_exp hs s.im

/-- The shifted Mellin transform `s ↦ mellin φ (s + n)` is bounded on every closed vertical strip
`a ≤ Re s ≤ b`. -/
theorem HasLogExpDecay.exists_bound_mellin_add_int_on_strip {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (n : ℤ) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖mellin φ (s + (n : ℂ))‖ ≤ M := by
  simpa only [mellin_add_int_eq] using exists_bound_mellin_on_strip (hφ.zpow_mul n) a b

/-- The reflected-shifted Mellin transform `s ↦ mellin φ (n - s)` is bounded on every closed
vertical strip `a ≤ Re s ≤ b`. -/
theorem HasLogExpDecay.exists_bound_mellin_int_sub_on_strip {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    (n : ℤ) (a b : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, s.re ∈ Set.Icc a b → ‖mellin φ ((n : ℂ) - s)‖ ≤ M := by
  simpa only [mellin_int_sub_eq] using exists_bound_mellin_on_strip (hφ.comp_inv.zpow_mul (-n)) a b

private lemma meromorphicOn_mul_mellin_of_hasLogExpDecay {ψ : ℝ → ℂ} (hψ : HasLogExpDecay ψ)
    {f : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U) :
    MeromorphicOn (fun s : ℂ ↦ f s * mellin ψ s) U :=
  hf.mul (hψ.analyticOnNhd_mellin.mono (Set.subset_univ U)).meromorphicOn

/-- Multiplying a meromorphic function `f` on `U` by `s ↦ mellin φ (s + n)` preserves
meromorphicity on `U`. -/
theorem HasLogExpDecay.meromorphicOn_mul_mellin_add_int {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {f : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U) (n : ℤ) :
    MeromorphicOn (fun s : ℂ ↦ f s * mellin φ (s + (n : ℂ))) U := by
  simpa only [mellin_add_int_eq] using
    meromorphicOn_mul_mellin_of_hasLogExpDecay (hφ.zpow_mul n) hf

/-- Multiplying a meromorphic function `f` on `U` by `s ↦ mellin φ (n - s)` preserves
meromorphicity on `U`. -/
theorem HasLogExpDecay.meromorphicOn_mul_mellin_int_sub {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {f : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U) (n : ℤ) :
    MeromorphicOn (fun s : ℂ ↦ f s * mellin φ ((n : ℂ) - s)) U := by
  simpa only [mellin_int_sub_eq] using
    meromorphicOn_mul_mellin_of_hasLogExpDecay (hφ.comp_inv.zpow_mul (-n)) hf

private lemma exists_norm_mul_mellin_le_of_poly_growth {ψ : ℝ → ℂ} (hψ : HasLogExpDecay ψ)
    {f : ℂ → ℂ} {a b A B T₀ : ℝ} (hA : 0 ≤ A) (hT₀ : 0 < T₀)
    (hf : ∀ σ ∈ Set.Ioo a b, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A * |y| ^ B)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Ioo a b, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I) * mellin ψ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        C * |y| ^ (-(N : ℤ)) := by
  -- Step 1: Choose integer ceiling `M ≥ B` and strip decay order `K = N + M`.
  let M : ℕ := Nat.ceil B
  let K : ℕ := N + M
  have hB_le_M : B ≤ (M : ℝ) := Nat.le_ceil B
  let C : ℝ := A * expDecayConst ψ K a b * T₀ ^ (B - (M : ℝ))
  have hC_nonneg : 0 ≤ C :=
    mul_nonneg (mul_nonneg hA (expDecayConst_nonneg ψ K a b)) (Real.rpow_nonneg hT₀.le _)
  refine ⟨C, hC_nonneg, fun σ hσ y hy ↦ ?_⟩
  have hy_pos : 0 < |y| := lt_of_lt_of_le hT₀ hy
  have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
  have hσ_Icc : σ ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hσ
  -- Step 2: Combine polynomial growth of `f` with order-`K` vertical decay of `mellin ψ`.
  have hf_bd : ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A * |y| ^ B := hf σ hσ y hy
  have hψ_bd : ‖mellin ψ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      expDecayConst ψ K a b / |y| ^ K :=
    hψ.norm_mellin_le_expDecayConst_div_abs_pow K hσ_Icc hy_ne
  have hpow_eq : |y| ^ B / |y| ^ K = |y| ^ (B - (M : ℝ)) * |y| ^ (-(N : ℤ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_natCast |y| K, ← Real.rpow_neg hy_pos.le,
      ← Real.rpow_add hy_pos, ← Real.rpow_intCast |y| (-(N : ℤ)), ← Real.rpow_add hy_pos]
    congr 1
    simp only [K, Nat.cast_add, Int.cast_neg, Int.cast_natCast]
    ring
  -- Step 3: Bound `|y| ^ (B - M) ≤ T₀ ^ (B - M)` on `|y| ≥ T₀`.
  have hrpow_le : |y| ^ (B - (M : ℝ)) ≤ T₀ ^ (B - (M : ℝ)) := by
    have hnonneg : 0 ≤ (M : ℝ) - B := sub_nonneg.mpr hB_le_M
    have h1 : T₀ ^ ((M : ℝ) - B) ≤ |y| ^ ((M : ℝ) - B) :=
      Real.rpow_le_rpow hT₀.le hy hnonneg
    have hneg_eq : B - (M : ℝ) = -((M : ℝ) - B) := by ring
    rw [hneg_eq, Real.rpow_neg hy_pos.le, Real.rpow_neg hT₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hT₀ _) h1
  rw [norm_mul]
  calc
    ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ * ‖mellin ψ ((σ : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (A * |y| ^ B) * (expDecayConst ψ K a b / |y| ^ K) :=
        mul_le_mul hf_bd hψ_bd (norm_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hy_pos.le _))
    _ = A * expDecayConst ψ K a b * (|y| ^ B / |y| ^ K) := by ring
    _ = A * expDecayConst ψ K a b * (|y| ^ (B - (M : ℝ)) * |y| ^ (-(N : ℤ))) := by rw [hpow_eq]
    _ ≤ A * expDecayConst ψ K a b * (T₀ ^ (B - (M : ℝ)) * |y| ^ (-(N : ℤ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hA (expDecayConst_nonneg ψ K a b))
        exact mul_le_mul_of_nonneg_right hrpow_le (zpow_nonneg hy_pos.le _)
    _ = C * |y| ^ (-(N : ℤ)) := by ring

/-- Rapid vertical decay for `s ↦ f s * mellin φ (s + n)` on an open vertical strip `a < σ < b`
for any function `f` satisfying a uniform polynomial vertical growth bound
`‖f (σ + i y)‖ ≤ A * |y| ^ B` for `|y| ≥ T₀`. -/
theorem HasLogExpDecay.exists_norm_mul_mellin_add_int_le {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {f : ℂ → ℂ} {a b A B T₀ : ℝ} (hA : 0 ≤ A) (hT₀ : 0 < T₀)
    (hf : ∀ σ ∈ Set.Ioo a b, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A * |y| ^ B)
    (n : ℤ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Ioo a b, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I) *
          mellin φ (((σ : ℂ) + (y : ℂ) * Complex.I) + (n : ℂ))‖ ≤
        C * |y| ^ (-(N : ℤ)) := by
  simpa only [mellin_add_int_eq] using
    exists_norm_mul_mellin_le_of_poly_growth (hφ.zpow_mul n) hA hT₀ hf N

/-- Rapid vertical decay for `s ↦ f s * mellin φ (n - s)` on an open vertical strip `a < σ < b`
for any function `f` satisfying a uniform polynomial vertical growth bound
`‖f (σ + i y)‖ ≤ A * |y| ^ B` for `|y| ≥ T₀`. -/
theorem HasLogExpDecay.exists_norm_mul_mellin_int_sub_le {φ : ℝ → ℂ} (hφ : HasLogExpDecay φ)
    {f : ℂ → ℂ} {a b A B T₀ : ℝ} (hA : 0 ≤ A) (hT₀ : 0 < T₀)
    (hf : ∀ σ ∈ Set.Ioo a b, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A * |y| ^ B)
    (n : ℤ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Ioo a b, ∀ y : ℝ, T₀ ≤ |y| →
      ‖f ((σ : ℂ) + (y : ℂ) * Complex.I) *
          mellin φ ((n : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        C * |y| ^ (-(N : ℤ)) := by
  simpa only [mellin_int_sub_eq] using
    exists_norm_mul_mellin_le_of_poly_growth (hφ.comp_inv.zpow_mul (-n)) hA hT₀ hf N

end ShiftedAndMeromorphic

/-! ### Concrete non-vacuity evaluations -/

section ConcreteEvaluations

/-- Concrete Hardy membership witness: for every `p ≥ 1` and `b : ℝ`, there exists a function `φ`
satisfying `HasLogExpDecay φ` and supported in `(1, ∞)` whose Mellin transform belongs to
`H^p(ℂ_{<b})` and is nonzero at `0`. -/
theorem exists_mellin_isLeftHalfPlaneHardy_ne_zero {p : ℝ} (hp : 1 ≤ p) (b : ℝ) :
    ∃ φ : ℝ → ℂ, HasLogExpDecay φ ∧ Function.support φ ⊆ Set.Ioi 1 ∧
      Complex.IsLeftHalfPlaneHardy p b (mellin φ) ∧ mellin φ 0 ≠ 0 := by
  obtain ⟨φ, hφ, hsupp, hne⟩ := exists_hasLogExpDecay_support_Ioi_one
  exact ⟨φ, hφ, hsupp, HasLogExpDecay.isLeftHalfPlaneHardy_mellin hφ hsupp hp b, hne⟩

/-- Concrete meromorphic product: multiplying `s ↦ s⁻¹` (which has a simple pole at
`0 ∈ {z | -1 < z.re < 1}`) by the shifted Mellin transform of the log-Gaussian remains meromorphic
on `{z | -1 < z.re < 1}`. -/
theorem meromorphicOn_inv_mul_mellin_gaussian_log (n : ℤ) :
    MeromorphicOn
      (fun s : ℂ ↦ s⁻¹ * mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ)) (s + (n : ℂ)))
      {z : ℂ | (-1 : ℝ) < z.re ∧ z.re < 1} :=
  HasLogExpDecay.meromorphicOn_mul_mellin_add_int
    hasLogExpDecay_gaussian_log MeromorphicOn.id.inv n

/-- Concrete rapid vertical decay for meromorphic products: on the strip `-1 < σ < 1`, for
`|y| ≥ 1`, the product `s⁻¹ * mellin (exp (-(log ·)^2)) (s + n)` decays faster than `|y| ^ (-N)`
for every `N : ℕ`. -/
theorem exists_norm_inv_mul_mellin_gaussian_log_le (n : ℤ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Set.Ioo (-1 : ℝ) 1, ∀ y : ℝ, (1 : ℝ) ≤ |y| →
      ‖((σ : ℂ) + (y : ℂ) * Complex.I)⁻¹ *
          mellin (fun t : ℝ ↦ (Real.exp (-(Real.log t) ^ 2) : ℂ))
            (((σ : ℂ) + (y : ℂ) * Complex.I) + (n : ℂ))‖ ≤
        C * |y| ^ (-(N : ℤ)) := by
  refine HasLogExpDecay.exists_norm_mul_mellin_add_int_le hasLogExpDecay_gaussian_log
    (A := 1) (B := 0) (T₀ := 1) zero_le_one zero_lt_one ?_ n N
  intro σ _ y hy
  have hy_le : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] using
      Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
  rw [Real.rpow_zero, mul_one, norm_inv]
  exact inv_le_one_of_one_le₀ (hy.trans hy_le)

end ConcreteEvaluations

end PaperLib.MeasureTheory
