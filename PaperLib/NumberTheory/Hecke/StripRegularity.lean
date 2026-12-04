/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.MellinSchwartz

import PaperLib.NumberTheory.HeckeAnalytic.SecB_2_1P2.HardyBounds
import TauCeti.Analysis.MellinInversion

/-!
# Split-Exponential Hardy Bounds and Smooth Regularity for Converse Mellin Inversion

This module develops analytic complements for vertical-strip Mellin transforms:
1. **Split-exponential Hardy bounds and exact tail constant**:
   bounds `mellinL1Norm ϕ σ` by the split `[0, ∞)` / `(-∞, 0]` integral
   `B_{a,b} = ∫_{[0,∞)} ‖ϕ(eˣ) e^{bx}‖ dx + ∫_{(-∞,0]} ‖ϕ(eˣ) e^{ax}‖ dx`, evaluates the tail
   integral `∫_{|y| ≥ 1/2} |y| ^ (-r) dy = 2 ^ r / (r - 1)` for `1 < r`, and proves vertical `Lᵖ`
   membership and norm bounds directly from real `N > 1` Euler decay or split-exponential plus
   tail estimates.
2. **Converse Mellin inversion, abscissa independence, logarithmic moments, and `C^{N-2}`/`C^∞`
   regularity**: under holomorphy on `verticalStrip a b` and closed-substrip polynomial decay
   `‖s‖ ^ N * ‖f s‖ ≤ C` (`N ≥ 2`), proves abscissa independence of `mellinInv c f`, uniform
   bounds and Mellin convergence for all logarithmic moments `(Real.log t) ^ k * mellinInv c f t`,
   `ContDiffOn ℝ (N - 2) (mellinInv c f) (Ioi 0)` together with
   `eulerHomogOp^[k] (mellinInv c f) t = mellinInv c (fun s ↦ (-s) ^ k * f s) t` for `k ≤ N - 2`
   (by differentiation under the integral sign), `C^∞` and `IsMellinSchwartz` membership for
   `t ^ σ * mellinInv c f` when rapid decay holds for all `N : ℕ`, half-plane (`b = +∞`)
   versions, and continuous uniqueness `EqOn ϕ (mellinInv c f) (Ioi 0)`.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.NumberTheory.Hecke.mellinL1Norm_le_split_exp_integral`,
  `PaperLib.NumberTheory.Hecke.integral_inv_abs_rpow_ge_half`,
  `PaperLib.NumberTheory.Hecke.memLp_mellin_vertical_of_split_exp_and_tail`,
  `PaperLib.NumberTheory.Hecke.memLp_mellin_vertical_of_split_exp_eulerHomogOp`:
  split-exponential `L¹`/`Lᵖ` estimates and exact tail integral formula.
- `PaperLib.NumberTheory.Hecke.mellinInv_eq_of_poly_decay`,
  `PaperLib.NumberTheory.Hecke.exists_bound_log_pow_mul_rpow_mellinInv_of_poly_decay`,
  `PaperLib.NumberTheory.Hecke.mellinConvergent_log_pow_mul_mellinInv_of_poly_decay`,
  `PaperLib.NumberTheory.Hecke.hasDerivAt_mellinInv_of_poly_decay`,
  `PaperLib.NumberTheory.Hecke.eulerHomogOp_mellinInv_of_poly_decay`,
  `PaperLib.NumberTheory.Hecke.eulerHomogOp_iterate_mellinInv_of_poly_decay`,
  `PaperLib.NumberTheory.Hecke.contDiffOn_mellinInv_of_poly_decay`: finite-order `C^{N-2}`
  regularity, logarithmic moments, and Euler-operator differentiation under the integral sign.
- `PaperLib.NumberTheory.Hecke.contDiffOn_infty_mellinInv_of_rapid_decay`,
  `PaperLib.NumberTheory.Hecke.isMellinSchwartz_cpow_mul_mellinInv_of_rapid_decay`,
  `PaperLib.NumberTheory.Hecke.hasMellin_mellinInv_halfPlane_of_rapid_decay`,
  `PaperLib.NumberTheory.Hecke.eqOn_Ioi_of_hasMellin_poly_decay`: `C^∞` and `S(ℝ_{>0})`
  converse Mellin inversion on finite strips and half-planes and continuous uniqueness.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), Third Edition, McGraw-Hill Book
  Company, Chapters 8, 9, and 10, ISBN 0-07-100276-6.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York, Chapter 7,
  ISBN 0-07-054236-8, Zbl 0867.46001.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (1995), Cambridge
  Studies in Advanced Mathematics **46**, Cambridge University Press, Cambridge, Chapter II.1--II.2,
  ISBN 0-521-41261-7.
* [E. T. Whittaker and G. N. Watson, *A course of modern analysis*][WW21] (2021), 5th edition,
  Cambridge University Press, Chapters V and VI, doi:10.1017/9781009004091, ISBN
  978-1-316-51893-9, Zbl 1468.30001.

## Tags

Mellin transform, converse Mellin inversion, Hardy space, Schwartz space, vertical strip
-/

public section

noncomputable section

open Filter _root_.MeasureTheory PaperLib.Analysis.MellinTransform Set Real Complex
open scoped Topology ContDiff Pointwise

namespace PaperLib.NumberTheory.Hecke

/-! ### Split-exponential bounds and exact tail integral -/

section SplitExpTailBounds

private lemma exp_mul_le_of_Icc_Ici {a b σ x : ℝ} (hσ : σ ∈ Icc a b) (hx : 0 ≤ x) :
    Real.exp (σ * x) ≤ Real.exp (b * x) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hσ.2 hx)

private lemma exp_mul_le_of_Icc_Iic {a b σ x : ℝ} (hσ : σ ∈ Icc a b) (hx : x ≤ 0) :
    Real.exp (σ * x) ≤ Real.exp (a * x) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hσ.1 hx)

private lemma integrable_comp_exp_mul_exp_of_mellinConvergent {ϕ : ℝ → ℂ} {σ : ℝ}
    (hconv : MellinConvergent ϕ σ) :
    Integrable (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)) := by
  rw [mellinConvergent_ofReal_iff_integrable_mellinLogPullback] at hconv
  refine hconv.comp_neg.congr (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mellinLogPullback_apply, neg_neg, show -σ * -x = σ * x by ring, Complex.real_smul,
    mul_comm]

/-- Uniform vertical-strip `L¹` seminorm bound on `mellinL1Norm ϕ σ` across `σ ∈ Set.Icc a b`
via the split `[0, ∞)` norm integral at `b` and `(-∞, 0]` norm integral at `a`. -/
theorem mellinL1Norm_le_split_exp_integral {ϕ : ℝ → ℂ} {a b σ : ℝ} (hσ : σ ∈ Icc a b)
    (hpos : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)) (Ici 0))
    (hneg : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)) (Iic 0)) :
    mellinL1Norm ϕ σ ≤
      (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖) +
        (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖) := by
  have hσ_int := integrable_comp_exp_mul_exp_of_mellinConvergent
    (by simpa using mellinConvergent_of_split_exp_integrable hσ hpos hneg 0)
  have heq : mellinL1Norm ϕ σ = ∫ x : ℝ, ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖ := by
    rw [← integral_norm_mellinLogPullback, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_mellinLogPullback, neg_neg, show -σ * -x = σ * x by ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have hsplit : (∫ x : ℝ, ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) =
      (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) +
        (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hσ_int.norm.integrableOn hσ_int.norm.integrableOn,
      integral_Ici_eq_integral_Ioi]
  have hle_pos : (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) ≤
      ∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖ := by
    refine setIntegral_mono_on hσ_int.norm.integrableOn hpos.norm measurableSet_Ici fun x hx ↦ ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_of_Icc_Ici hσ hx) (norm_nonneg _)
  have hle_neg : (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)‖) ≤
      ∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖ := by
    refine setIntegral_mono_on hσ_int.norm.integrableOn hneg.norm measurableSet_Iic fun x hx ↦ ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_mul_le_of_Icc_Iic hσ hx) (norm_nonneg _)
  linarith [heq, hsplit, hle_pos, hle_neg]

/-- Exact evaluation of the symmetric vertical tail integral `∫_{|y| ≥ 1/2} |y|⁻ʳ dy = 2ʳ / (r - 1)`
for every `1 < r`. -/
theorem integral_inv_abs_rpow_ge_half {r : ℝ} (hr : 1 < r) :
    (∫ y in {y : ℝ | (1 / 2 : ℝ) ≤ |y|}, (1 : ℝ) / |y| ^ r) = 2 ^ r / (r - 1) := by
  have hset : {y : ℝ | (1 / 2 : ℝ) ≤ |y|} = Iic (-(1 / 2 : ℝ)) ∪ Ici (1 / 2 : ℝ) := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith)]
    · rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl h]
  have hdisj : Disjoint (Iic (-(1 / 2 : ℝ))) (Ici (1 / 2 : ℝ)) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ by
      simp only [mem_Iic, mem_Ici] at h1 h2
      linarith
  have hpos_int : IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / |y| ^ r) (Ici (1 / 2 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (a := -r) (c := 1 / 2)
      (by linarith) (by norm_num)).congr_fun (fun y hy ↦ ?_) measurableSet_Ioi
    have hy0 : 0 < y := lt_trans (by norm_num) hy
    dsimp only; rw [abs_of_pos hy0, one_div, Real.rpow_neg hy0.le]
  have hneg_int : IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / |y| ^ r) (Iic (-(1 / 2 : ℝ))) := by
    have hcomp := hpos_int.comp_neg
    have hpre : -Ici (1 / 2 : ℝ) = Iic (-(1 / 2 : ℝ)) := by ext y; simp [le_neg]
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun y _ ↦ by simp) measurableSet_Iic
  have heval_pos : (∫ y in Ici (1 / 2 : ℝ), (1 : ℝ) / |y| ^ r) =
      (1 / 2 : ℝ) ^ (1 - r) / (r - 1) := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : EqOn (fun y : ℝ ↦ (1 : ℝ) / |y| ^ r) (fun y : ℝ ↦ y ^ (-r)) (Ioi (1 / 2 : ℝ)) :=
      fun y hy ↦ by
        have hy0 : 0 < y := lt_trans (by norm_num) hy
        dsimp only; rw [abs_of_pos hy0, one_div, Real.rpow_neg hy0.le]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_rpow_of_lt (a := -r) (c := 1 / 2) (by linarith) (by norm_num)]
    rw [show -r + 1 = -(r - 1) by ring, neg_div_neg_eq, neg_sub]
  have heval_neg : (∫ y in Iic (-(1 / 2 : ℝ)), (1 : ℝ) / |y| ^ r) =
      ∫ y in Ici (1 / 2 : ℝ), (1 : ℝ) / |y| ^ r := by
    have h1 := integral_comp_neg_Iic (c := -(1 / 2 : ℝ)) (fun y : ℝ ↦ (1 : ℝ) / |y| ^ r)
    rw [neg_neg, ← integral_Ici_eq_integral_Ioi] at h1
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Iic fun y _ ↦ by simp
  rw [hset, setIntegral_union hdisj measurableSet_Ici hneg_int hpos_int, heval_neg, heval_pos]
  have h2r : (1 / 2 : ℝ) ^ (1 - r) = 2 ^ (r - 1) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
  rw [h2r, ← two_mul]
  have h2pow : (2 : ℝ) * 2 ^ (r - 1) = 2 ^ r := by
    calc (2 : ℝ) * 2 ^ (r - 1) = 2 ^ (1 : ℝ) * 2 ^ (r - 1) := by rw [Real.rpow_one]
      _ = 2 ^ (1 + (r - 1)) := by rw [Real.rpow_add two_pos]
      _ = 2 ^ r := by congr 1; ring
  rw [mul_div_assoc', h2pow]

/-- Uniform vertical `Lᵖ` membership and explicit norm bound for `mellin ϕ` across `σ ∈ [a, b]`
from split-exponential `L¹` integrability and real-order tail decay `C / |y| ^ N`
with `N > 1` and `p ≥ 1`. -/
theorem memLp_mellin_vertical_of_split_exp_and_tail {ϕ : ℝ → ℂ} {a b N C p σ : ℝ}
    (hC : 0 ≤ C) (hN : 1 < N) (hp : 1 ≤ p) (hσ : σ ∈ Icc a b)
    (hpos : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)) (Ici 0))
    (hneg : IntegrableOn (fun x : ℝ ↦ ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)) (Iic 0))
    (htail : ∀ τ ∈ Icc a b, ∀ y : ℝ, (1 / 2 : ℝ) ≤ |y| →
      ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / |y| ^ N) :
    let B : ℝ :=
      (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖) +
        (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖)
    MemLp (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ∧
      (eLpNorm (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
        (ENNReal.ofReal p) volume).toReal ≤
        B + C * (2 ^ (p * N) / (p * N - 1)) ^ (1 / p) := by
  dsimp only
  let B : ℝ :=
    (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖) +
      (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖)
  have hB : 0 ≤ B := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hpN : 1 < p * N := by nlinarith
  have hbdd : ∀ τ ∈ Icc a b, ∀ y : ℝ, ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ B :=
    fun τ hτ y ↦ norm_mellin_le_split_exp_integral hτ hpos hneg y
  have hconv : MellinConvergent ϕ σ := by
    simpa using mellinConvergent_of_split_exp_integrable hσ hpos hneg 0
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)) volume :=
    (continuous_mellin_vertical hconv.re).aestronglyMeasurable
  have hmem := memLp_vertical_of_strip_decay hB hC hp hpN hbdd htail hσ hmeas
  have hel := eLpNorm_vertical_le_of_strip_decay hB hC hp hpN hbdd htail hσ hmeas
  rw [integral_inv_abs_rpow_ge_half hpN] at hel
  exact ⟨hmem, hel⟩

/-- Split-exponential vertical `Lᵖ` theorem for `mellin ϕ`: combines the
split `[0, ∞)` / `(-∞, 0]` integral bound `B` for `ϕ` with `N ≥ 2` Euler-operator split
integrability to yield the explicit constant `2 ^ (p * N) / (p * N - 1)`. -/
theorem memLp_mellin_vertical_of_split_exp_eulerHomogOp {ϕ : ℝ → ℂ} {a b p σ : ℝ} {N : ℕ}
    (hp : 1 ≤ p) (hN : 2 ≤ N) (hσ : σ ∈ Icc a b)
    (hdiff : ∀ k < N, DifferentiableOn ℝ (eulerHomogOp^[k] ϕ) (Ioi 0))
    (hpos : ∀ k ≤ N, IntegrableOn
      (fun x : ℝ ↦ eulerHomogOp^[k] ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)) (Ici 0))
    (hneg : ∀ k ≤ N, IntegrableOn
      (fun x : ℝ ↦ eulerHomogOp^[k] ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)) (Iic 0)) :
    let B : ℝ :=
      (∫ x in Ici (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖) +
        (∫ x in Iic (0 : ℝ), ‖ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖)
    let C : ℝ :=
      (∫ x in Ici (0 : ℝ), ‖eulerHomogOp^[N] ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖) +
        (∫ x in Iic (0 : ℝ), ‖eulerHomogOp^[N] ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖)
    MemLp (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)) (ENNReal.ofReal p) volume ∧
      (eLpNorm (fun y : ℝ ↦ mellin ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
        (ENNReal.ofReal p) volume).toReal ≤
        B + C * (2 ^ (p * (N : ℝ)) / (p * (N : ℝ) - 1)) ^ (1 / p) := by
  dsimp only
  let C : ℝ :=
    (∫ x in Ici (0 : ℝ), ‖eulerHomogOp^[N] ϕ (Real.exp x) * (Real.exp (b * x) : ℂ)‖) +
      (∫ x in Iic (0 : ℝ), ‖eulerHomogOp^[N] ϕ (Real.exp x) * (Real.exp (a * x) : ℂ)‖)
  have hC : 0 ≤ C := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hconv : ∀ k ≤ N, ∀ τ ∈ Icc a b, MellinConvergent (eulerHomogOp^[k] ϕ) τ := fun k hk τ hτ ↦
    by simpa using mellinConvergent_of_split_exp_integrable hτ (hpos k hk) (hneg k hk) 0
  have htail : ∀ τ ∈ Icc a b, ∀ y : ℝ, (1 / 2 : ℝ) ≤ |y| →
      ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C / |y| ^ (N : ℝ) := by
    intro τ hτ y hy
    have hy_pos : 0 < |y| := lt_of_lt_of_le (by norm_num) hy
    have hy_le : |y| ≤ ‖(τ : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((τ : ℂ) + (y : ℂ) * Complex.I)
    have hpow : |y| ^ N ≤ ‖(τ : ℂ) + (y : ℂ) * Complex.I‖ ^ N :=
      pow_le_pow_left₀ (abs_nonneg y) hy_le N
    have hdec := norm_pow_mul_norm_mellin_vertical_le hdiff (fun k hk ↦ hconv k hk τ hτ) y
    have hsplit : mellinL1Norm (eulerHomogOp^[N] ϕ) τ ≤ C :=
      mellinL1Norm_le_split_exp_integral hτ (hpos N le_rfl) (hneg N le_rfl)
    rw [Real.rpow_natCast, le_div_iff₀ (pow_pos hy_pos N)]
    calc ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ * |y| ^ N
        ≤ ‖(τ : ℂ) + (y : ℂ) * Complex.I‖ ^ N * ‖mellin ϕ ((τ : ℂ) + (y : ℂ) * Complex.I)‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ mellinL1Norm (eulerHomogOp^[N] ϕ) τ := hdec
      _ ≤ C := hsplit
  exact memLp_mellin_vertical_of_split_exp_and_tail hC (by exact_mod_cast (by omega : 1 < N))
    hp hσ (hpos 0 (Nat.zero_le N)) (hneg 0 (Nat.zero_le N)) htail

-- Sanity check: `ϕ(t) = (Real.exp (-t) : ℂ)` on `[1, 2]` with `p = 2` and `N = 2` satisfies all
-- split-exponential hypotheses and yields `MemLp (y ↦ mellin ϕ (3 / 2 + y * I))` in `L²`.
example :
    let ϕ : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
    (∀ k ≤ 2, IntegrableOn
      (fun x : ℝ ↦ eulerHomogOp^[k] ϕ (Real.exp x) * (Real.exp (2 * x) : ℂ)) (Ici 0)) ∧
    (∀ k ≤ 2, IntegrableOn
      (fun x : ℝ ↦ eulerHomogOp^[k] ϕ (Real.exp x) * (Real.exp (1 * x) : ℂ)) (Iic 0)) ∧
    MemLp (fun y : ℝ ↦ mellin ϕ ((3 / 2 : ℝ) + (y : ℂ) * Complex.I))
      (ENNReal.ofReal 2) volume := by
  dsimp only
  let ϕ : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  have hdiff : ∀ k < 2, DifferentiableOn ℝ (eulerHomogOp^[k] ϕ) (Ioi 0) := fun k hk ↦ by
    rcases k with _ | _ | k
    · exact (Complex.ofRealCLM.differentiable.comp
        (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
    · rw [eulerHomogOp_iterate_one]
      have heq : eulerHomogOp ϕ = fun t : ℝ ↦ -((t : ℂ) * (Real.exp (-t) : ℂ)) :=
        funext eulerHomogOp_exp_neg
      rw [heq]
      exact (Complex.ofRealCLM.differentiable.mul
        (Complex.ofRealCLM.differentiable.comp
          (Real.differentiable_exp.comp differentiable_neg))).neg.differentiableOn
    · omega
  have hconv_split : ∀ (k : ℕ) (σ : ℝ), (0 : ℝ) < σ →
      Integrable (fun x : ℝ ↦ eulerHomogOp^[k] ϕ (Real.exp x) * (Real.exp (σ * x) : ℂ)) :=
    fun k σ hσ ↦ integrable_comp_exp_mul_exp_of_mellinConvergent <|
      mellinConvergent_eulerHomogOp_iterate_of_cpow_mul_isMellinSchwartz
        (a := σ / 2) (b := σ + 1) (fun τ hτ ↦
          isMellinSchwartz_cpow_mul_exp_neg (by linarith [hτ.1])) k ⟨by linarith, lt_add_one σ⟩
  have hpos : ∀ k ≤ 2, IntegrableOn
      (fun x : ℝ ↦ eulerHomogOp^[k] ϕ (Real.exp x) * (Real.exp (2 * x) : ℂ)) (Ici 0) :=
    fun k _ ↦ (hconv_split k 2 (by norm_num)).integrableOn
  have hneg : ∀ k ≤ 2, IntegrableOn
      (fun x : ℝ ↦ eulerHomogOp^[k] ϕ (Real.exp x) * (Real.exp (1 * x) : ℂ)) (Iic 0) :=
    fun k _ ↦ (hconv_split k 1 (by norm_num)).integrableOn
  have hmem := (memLp_mellin_vertical_of_split_exp_eulerHomogOp (a := 1) (b := 2) (p := 2)
    (σ := 3 / 2) (N := 2) (by norm_num) le_rfl (by norm_num : (3 / 2 : ℝ) ∈ Icc 1 2)
    hdiff hpos hneg).1
  exact ⟨hpos, hneg, hmem⟩

end SplitExpTailBounds

/-! ### Abscissa independence, logarithmic moments, and `C^{N-2}`/`C^∞` converse regularity -/

section ConverseRegularity

private lemma verticalIntegrable_of_strip_decay {a b c : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hc : c ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    Complex.VerticalIntegrable f c := by
  simpa using Complex.verticalIntegrable_iteratedDeriv_of_strip_decay hN hf hdecay 0 hc

private lemma differentiableOn_neg_pow_mul {a b : ℝ} {f : ℂ → ℂ} (k : ℕ)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b)) :
    DifferentiableOn ℂ (fun s : ℂ ↦ (-s) ^ k * f s)
      (Complex.HadamardThreeLines.verticalStrip a b) :=
  ((differentiable_id.neg.pow k).differentiableOn).mul hf

private lemma verticalClosedStrip_decay_neg_pow_mul {a b : ℝ} {f : ℂ → ℂ} {M k : ℕ}
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂,
        ‖s‖ ^ (M + k) * ‖f s‖ ≤ C) :
    ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂,
        ‖s‖ ^ M * ‖(-s) ^ k * f s‖ ≤ C := by
  intro c₁ c₂ hac hcd hdb
  obtain ⟨C, hC_nn, hC⟩ := hdecay c₁ c₂ hac hcd hdb
  refine ⟨C, hC_nn, fun s hs ↦ ?_⟩
  rw [norm_mul, norm_pow, norm_neg, ← mul_assoc, ← pow_add]
  exact hC s hs

private lemma exists_poly_decay_uniform_ε {a b : ℝ} {f : ℂ → ℂ} {N : ℕ} (hN : 1 ≤ N)
    (hdecay : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    ∀ σ₁ σ₂, a < σ₁ → σ₂ < b → ∀ ε > 0, ∃ T₀ : ℝ, ∀ y : ℝ, T₀ ≤ |y| →
      ∀ σ ∈ Icc σ₁ σ₂, ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ ε := by
  intro σ₁ σ₂ h1 h2 ε hε
  by_cases h12 : σ₁ ≤ σ₂
  · obtain ⟨C, _, hC⟩ := hdecay σ₁ σ₂ h1 h12 h2
    refine ⟨max (C / ε + 1) 1, fun y hy σ hσ ↦ ?_⟩
    have hy1 : 1 ≤ |y| := (le_max_right _ _).trans hy
    have hy_pos : 0 < |y| := lt_of_lt_of_le zero_lt_one hy1
    have hmem : ((σ : ℂ) + (y : ℂ) * Complex.I) ∈
        Complex.HadamardThreeLines.verticalClosedStrip σ₁ σ₂ := by
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
      simpa using hσ
    have hy_le : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((σ : ℂ) + (y : ℂ) * Complex.I)
    have hpow : |y| ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ N := by
      calc |y| = |y| ^ 1 := (pow_one _).symm
        _ ≤ |y| ^ N := pow_le_pow_right₀ hy1 hN
        _ ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ N := pow_le_pow_left₀ hy_pos.le hy_le N
    have hmul : |y| * ‖f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C :=
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hC _ hmem)
    have hC_le : C ≤ ε * |y| := by
      have hlt : C / ε < |y| := lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans hy)
      rw [div_lt_iff₀ hε, mul_comm] at hlt
      exact hlt.le
    nlinarith
  · exact ⟨0, fun _ _ σ hσ ↦ absurd (hσ.1.trans hσ.2) h12⟩

/-- Abscissa independence of `mellinInv c f t` under strip holomorphy and polynomial decay of
order `N ≥ 2`: `mellinInv c₁ f t = mellinInv c₂ f t` for all `c₁, c₂ ∈ (a, b)` and `t > 0`. -/
theorem mellinInv_eq_of_poly_decay {a b c₁ c₂ t : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hc₁ : c₁ ∈ Ioo a b) (hc₂ : c₂ ∈ Ioo a b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c d : ℝ, a < c → c ≤ d → d < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c d, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    mellinInv c₁ f t = mellinInv c₂ f t := by
  have hstrip_eq :
      Complex.HadamardThreeLines.verticalStrip a b = {s : ℂ | a < s.re ∧ s.re < b} := rfl
  have hint₁ := verticalIntegrable_of_strip_decay hN hc₁ hf hdecay
  have hint₂ := verticalIntegrable_of_strip_decay hN hc₂ hf hdecay
  exact mellinInv_eq_of_differentiableOn_strip hc₁ hc₂ ht (hstrip_eq ▸ hf) hint₁ hint₂
    (exists_poly_decay_uniform_ε (by omega) hdecay (min c₁ c₂) (max c₁ c₂)
      (lt_min hc₁.1 hc₂.1) (max_lt hc₁.2 hc₂.2))

/-- Uniform logarithmic-moment and power bound for `mellinInv c f`: under holomorphy on
`verticalStrip a b` and polynomial decay of order `N ≥ 2`, for every `n : ℕ` and `σ ∈ (a, b)`
there exists `C ≥ 0` with `|Real.log t| ^ n * t ^ σ * ‖mellinInv c f t‖ ≤ C` for all `t > 0`. -/
theorem exists_bound_log_pow_mul_rpow_mellinInv_of_poly_decay
    {a b c σ : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hc : c ∈ Ioo a b) (hσ : σ ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C)
    (n : ℕ) :
    ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ),
      |Real.log t| ^ n * t ^ σ * ‖mellinInv c f t‖ ≤ C := by
  have hint := Complex.verticalIntegrable_iteratedDeriv_of_strip_decay hN hf hdecay n hσ
  refine ⟨(2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖iteratedDeriv n f ((σ : ℂ) + (y : ℂ) * Complex.I)‖,
    mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _),
    fun t ht ↦ ?_⟩
  rw [mellinInv_eq_of_poly_decay hN hc hσ ht hf hdecay,
    show |Real.log t| ^ n * t ^ σ * ‖mellinInv σ f t‖ =
      t ^ σ * ‖(Real.log t : ℂ) ^ n * mellinInv σ f t‖ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]; ring,
    ← mellinInv_iteratedDeriv_eq_log_pow_mul hN hσ ht hf hdecay n]
  have hle := norm_mellinInv_le σ (iteratedDeriv n f) ht
  have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos ht σ).le
  have hcancel : t ^ σ * t ^ (-σ) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc t ^ σ * ‖mellinInv σ (iteratedDeriv n f) t‖
      ≤ t ^ σ * ((2 * Real.pi)⁻¹ * t ^ (-σ) *
          ∫ y : ℝ, ‖iteratedDeriv n f ((σ : ℂ) + (y : ℂ) * Complex.I)‖) := hmul
    _ = (2 * Real.pi)⁻¹ * (t ^ σ * t ^ (-σ)) *
          ∫ y : ℝ, ‖iteratedDeriv n f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by ring
    _ = (2 * Real.pi)⁻¹ *
          ∫ y : ℝ, ‖iteratedDeriv n f ((σ : ℂ) + (y : ℂ) * Complex.I)‖ := by rw [hcancel, mul_one]

/-- Every logarithmic moment `t ↦ (Real.log t : ℂ) ^ n * mellinInv c f t` is Mellin convergent
throughout `(a, b)` when `f` is holomorphic on `verticalStrip a b` with polynomial decay of order
`N ≥ 2`. -/
theorem mellinConvergent_log_pow_mul_mellinInv_of_poly_decay
    {a b c σ : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hc : c ∈ Ioo a b) (hσ : σ ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C)
    (n : ℕ) :
    MellinConvergent (fun t : ℝ ↦ (Real.log t : ℂ) ^ n * mellinInv c f t) σ := by
  have hint_c := verticalIntegrable_of_strip_decay hN hc hf hdecay
  obtain ⟨C₀, _, hC₀⟩ := exists_bound_log_pow_mul_rpow_mellinInv_of_poly_decay hN hc hσ hf hdecay n
  obtain ⟨C₂, _, hC₂⟩ :=
    exists_bound_log_pow_mul_rpow_mellinInv_of_poly_decay hN hc hσ hf hdecay (n + 2)
  rw [mellinConvergent_ofReal_iff_integrable_mellinLogPullback]
  have hcont : Continuous
      (mellinLogPullback σ (fun t : ℝ ↦ (Real.log t : ℂ) ^ n * mellinInv c f t)) := by
    have heq : mellinLogPullback σ (fun t : ℝ ↦ (Real.log t : ℂ) ^ n * mellinInv c f t) =
        fun u : ℝ ↦ Real.exp (-σ * u) • (((-u : ℝ) : ℂ) ^ n * mellinInv c f (Real.exp (-u))) := by
      ext u; simp [mellinLogPullback_apply, Real.log_exp]
    rw [heq]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (((Complex.continuous_ofReal.comp continuous_neg).pow n).mul
        ((continuousOn_mellinInv hint_c).comp_continuous
          (Real.continuous_exp.comp continuous_neg) fun u ↦ Real.exp_pos (-u)))
  refine (integrable_inv_one_add_sq.const_mul (C₀ + C₂)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  set t : ℝ := Real.exp (-u)
  have ht : 0 < t := Real.exp_pos (-u)
  have hlog : Real.log t = -u := Real.log_exp (-u)
  have hnorm_pull :
      ‖mellinLogPullback σ (fun x : ℝ ↦ (Real.log x : ℂ) ^ n * mellinInv c f x) u‖ =
        |Real.log t| ^ n * t ^ σ * ‖mellinInv c f t‖ := by
    rw [norm_mellinLogPullback, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_def_of_pos ht, hlog]
    dsimp only [t]
    ring_nf
  have h0 : |Real.log t| ^ n * t ^ σ * ‖mellinInv c f t‖ ≤ C₀ := hC₀ t ht
  have h2 : u ^ 2 * (|Real.log t| ^ n * t ^ σ * ‖mellinInv c f t‖) ≤ C₂ := by
    have hsq : u ^ 2 * |Real.log t| ^ n = |Real.log t| ^ (n + 2) := by
      rw [hlog, abs_neg, pow_add, sq_abs, mul_comm]
    calc u ^ 2 * (|Real.log t| ^ n * t ^ σ * ‖mellinInv c f t‖)
        = (u ^ 2 * |Real.log t| ^ n) * t ^ σ * ‖mellinInv c f t‖ := by ring
      _ = |Real.log t| ^ (n + 2) * t ^ σ * ‖mellinInv c f t‖ := by rw [hsq]
      _ ≤ C₂ := hC₂ t ht
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [hnorm_pull, ← div_eq_mul_inv, le_div_iff₀' hpos]
  linarith

private lemma verticalIntegrable_cpow_mul_poly {a b c : ℝ} {f : ℂ → ℂ} {N k : ℕ}
    (hk2 : k + 2 ≤ N) (hc : c ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    Complex.VerticalIntegrable (fun s : ℂ ↦ (-s) ^ k * f s) c := by
  have hcont_f : Continuous fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * Complex.I) :=
    hf.continuousOn.comp_continuous (by fun_prop) fun y ↦ by
      rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; simpa using hc
  have hcont : Continuous fun y : ℝ ↦
      (-((c : ℂ) + (y : ℂ) * Complex.I)) ^ k * f ((c : ℂ) + (y : ℂ) * Complex.I) :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      (-((c : ℂ) + (y : ℂ) * Complex.I)) ^ k)).mul hcont_f
  obtain ⟨Cₖ, _, hCₖ⟩ := Complex.exists_bound_norm_pow_mul_iteratedDeriv_on_verticalClosedStrip
    hf hdecay 0 hk2 hc.1 le_rfl hc.2
  obtain ⟨C₀', _, hC₀'⟩ :=
    Complex.exists_bound_norm_pow_mul_iteratedDeriv_on_verticalClosedStrip
      hf hdecay 0 (show k ≤ N by omega) hc.1 le_rfl hc.2
  refine (integrable_inv_one_add_sq.const_mul (C₀' + Cₖ)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  have hmem : ((c : ℂ) + (y : ℂ) * Complex.I) ∈
      Complex.HadamardThreeLines.verticalClosedStrip c c := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]; simp
  have hbd_k : ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ k *
      ‖f ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₀' := by
    simpa [iteratedDeriv_zero] using hC₀' _ hmem
  have hbd_k2 : ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ (k + 2) *
      ‖f ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Cₖ := by
    simpa [iteratedDeriv_zero] using hCₖ _ hmem
  have hy_sq : y ^ 2 ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
    have h1 : |y| ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((c : ℂ) + (y : ℂ) * Complex.I)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) h1 2
  have h0 : ‖(-((c : ℂ) + (y : ℂ) * Complex.I)) ^ k *
      f ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C₀' := by
    rwa [norm_mul, norm_pow, norm_neg]
  have h2 : y ^ 2 * ‖(-((c : ℂ) + (y : ℂ) * Complex.I)) ^ k *
      f ((c : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Cₖ := by
    rw [norm_mul, norm_pow, norm_neg]
    calc y ^ 2 * (‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ k * ‖f ((c : ℂ) + (y : ℂ) * Complex.I)‖)
        ≤ ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 *
            (‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ k * ‖f ((c : ℂ) + (y : ℂ) * Complex.I)‖) :=
          mul_le_mul_of_nonneg_right hy_sq
            (mul_nonneg (pow_nonneg (norm_nonneg _) k) (norm_nonneg _))
      _ = ‖(c : ℂ) + (y : ℂ) * Complex.I‖ ^ (k + 2) * ‖f ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
          rw [pow_add]; ring
      _ ≤ Cₖ := hbd_k2
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀' hpos]
  linarith

/-- First-order derivative under the integral sign for `mellinInv`: when `f` is holomorphic on
`verticalStrip a b` and `‖s‖ ^ N * ‖f s‖` is bounded on every closed sub-strip with `3 ≤ N`,
`mellinInv c f` is real-differentiable at every `t > 0` with
`HasDerivAt (mellinInv c f) (t⁻¹ • mellinInv c (fun s ↦ (-s) * f s) t) t`. -/
theorem hasDerivAt_mellinInv_of_poly_decay {a b c t₀ : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 3 ≤ N) (hc : c ∈ Ioo a b) (ht₀ : 0 < t₀)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    HasDerivAt (mellinInv c f)
      ((t₀⁻¹ : ℝ) • mellinInv c (fun s : ℂ ↦ (-s) * f s) t₀) t₀ := by
  -- Step 1: Establish vertical integrability of `f` and `(-s) * f s` and dominated bounds.
  have hint₀ := verticalIntegrable_of_strip_decay (by omega : 2 ≤ N) hc hf hdecay
  have hint₁ : Complex.VerticalIntegrable (fun s : ℂ ↦ (-s) * f s) c := by
    simpa using verticalIntegrable_cpow_mul_poly (k := 1) hN hc hf hdecay
  have hlo : 0 < t₀ / 2 := half_pos ht₀
  let K : ℝ := max ((t₀ / 2) ^ (-c - 1)) ((3 * t₀ / 2) ^ (-c - 1))
  let F : ℝ → ℝ → ℂ := fun t y ↦
    (t : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) * f ((c : ℂ) + (y : ℂ) * Complex.I)
  let F' : ℝ → ℝ → ℂ := fun t y ↦
    (t : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1) *
      (-((c : ℂ) + (y : ℂ) * Complex.I) * f ((c : ℂ) + (y : ℂ) * Complex.I))
  let bound : ℝ → ℝ := fun y ↦
    K * ‖-((c : ℂ) + (y : ℂ) * Complex.I) * f ((c : ℂ) + (y : ℂ) * Complex.I)‖
  have hball : Ioo (t₀ / 2) (3 * t₀ / 2) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hrpow_bd : ∀ {t : ℝ}, t ∈ Ioo (t₀ / 2) (3 * t₀ / 2) → t ^ (-c - 1) ≤ K := fun ht ↦ by
    rcases le_total 0 (-c - 1) with hexp | hexp
    · exact (Real.rpow_le_rpow (hlo.trans ht.1).le ht.2.le hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos hlo ht.1.le hexp).trans (le_max_left _ _)
  have hF'_t₀ : F' t₀ = fun y : ℝ ↦ ((t₀⁻¹ : ℝ) : ℂ) *
      ((t₀ : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
        (-((c : ℂ) + (y : ℂ) * Complex.I) * f ((c : ℂ) + (y : ℂ) * Complex.I))) := by
    ext y; dsimp only [F']
    rw [← mul_assoc, sub_eq_add_neg, add_comm,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht₀.ne'),
      Complex.cpow_neg_one, ← Complex.ofReal_inv]
    ring
  -- Step 2: Differentiate under the integral sign on `(t₀ / 2, 3 * t₀ / 2)` and scale by `(2π)⁻¹`.
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) hball
    (Filter.Eventually.mono hball fun t ht ↦ by
      simpa only [F, smul_eq_mul] using
        (Complex.VerticalIntegrable.integrable_cpow_smul hint₀
          (hlo.trans ht.1)).aestronglyMeasurable)
    (by simpa only [F, smul_eq_mul] using Complex.VerticalIntegrable.integrable_cpow_smul hint₀ ht₀)
    (by
      rw [hF'_t₀]
      exact ((Complex.VerticalIntegrable.integrable_cpow_smul hint₁ ht₀).congr
        (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul])).const_mul _ |>.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y t ht ↦ by
      have ht_pos : 0 < t := hlo.trans ht.1
      dsimp only [F', bound]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-((c : ℂ) + (y : ℂ) * Complex.I) - 1).re = -c - 1 := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hrpow_bd ht) (norm_nonneg _))
    (hint₁.norm.const_mul K)
    (Filter.Eventually.of_forall fun y t ht ↦ by
      have ht_pos : 0 < t := hlo.trans ht.1
      have hcpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)))
          (-((c : ℂ) + (y : ℂ) * Complex.I) *
            (t : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)) t := by
        have h1 : HasDerivAt (fun x : ℂ ↦ x ^ (-((c : ℂ) + (y : ℂ) * Complex.I)))
            (-((c : ℂ) + (y : ℂ) * Complex.I) *
              (t : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I) - 1)) (t : ℂ) :=
          (Complex.hasStrictDerivAt_cpow_const
            (Complex.ofReal_mem_slitPlane.mpr ht_pos)).hasDerivAt
        exact h1.comp_ofReal
      simpa only [F, F', mul_assoc, mul_left_comm] using
        hcpow.mul_const (f ((c : ℂ) + (y : ℂ) * Complex.I)))).2
  have hsmul := hderiv_int.const_smul (1 / (2 * Real.pi) : ℝ)
  have hev : (fun t : ℝ ↦ (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, F t y) =ᶠ[𝓝 t₀] mellinInv c f :=
    Filter.Eventually.of_forall fun t ↦ by simp [mellinInv, F, smul_eq_mul]
  refine (hsmul.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hpull : (∫ y : ℝ, F' t₀ y) = (t₀⁻¹ : ℝ) •
      ∫ y : ℝ, (t₀ : ℂ) ^ (-((c : ℂ) + (y : ℂ) * Complex.I)) *
        (-((c : ℂ) + (y : ℂ) * Complex.I) * f ((c : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [hF'_t₀, integral_const_mul, Complex.real_smul]
  rw [hpull, smul_comm, mellinInv]
  simp [smul_eq_mul]

/-- First-order Euler homogeneity identity for `mellinInv`: when `3 ≤ N`, for every `t > 0`,
`eulerHomogOp (mellinInv c f) t = mellinInv c (fun s ↦ (-s) * f s) t`. -/
theorem eulerHomogOp_mellinInv_of_poly_decay {a b c t : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 3 ≤ N) (hc : c ∈ Ioo a b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    eulerHomogOp (mellinInv c f) t = mellinInv c (fun s : ℂ ↦ (-s) * f s) t := by
  rw [eulerHomogOp_apply, (hasDerivAt_mellinInv_of_poly_decay hN hc ht hf hdecay).deriv,
    smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- Iterated Euler homogeneity identity for `mellinInv`: under `N ≥ 2` closed-substrip decay, for
every `k ≤ N - 2` and `t > 0`,
`eulerHomogOp^[k] (mellinInv c f) t = mellinInv c (fun s ↦ (-s) ^ k * f s) t`. -/
theorem eulerHomogOp_iterate_mellinInv_of_poly_decay {a b c t : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hc : c ∈ Ioo a b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    ∀ {k : ℕ}, k ≤ N - 2 →
      eulerHomogOp^[k] (mellinInv c f) t = mellinInv c (fun s : ℂ ↦ (-s) ^ k * f s) t := by
  intro k hk
  induction k generalizing f N t with
  | zero => simp
  | succ k ih =>
    have hkN : k + 3 ≤ N := by omega
    have ih_fun : EqOn (eulerHomogOp^[k] (mellinInv c f))
        (mellinInv c (fun s : ℂ ↦ (-s) ^ k * f s)) (Ioi 0) := fun u hu ↦
      ih hN hu hf hdecay (by omega)
    have hdiff_k := differentiableOn_neg_pow_mul k hf
    have hdecay_k := verticalClosedStrip_decay_neg_pow_mul (M := N - k) (k := k)
      (by simpa only [Nat.sub_add_cancel (by omega : k ≤ N)] using hdecay)
    have hstep := eulerHomogOp_mellinInv_of_poly_decay (N := N - k) (by omega) hc ht hdiff_k
      hdecay_k
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi ih_fun ht, hstep]
    congr 2; ext s; rw [pow_succ', mul_assoc]

/-- Finite-order `C^{N-2}` smoothness of `mellinInv c f` on `(0, ∞)` under strip holomorphy and
polynomial decay of order `N ≥ 2`. -/
theorem contDiffOn_mellinInv_of_poly_decay {a b c : ℝ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hc : c ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    ContDiffOn ℝ (N - 2 : ℕ) (mellinInv c f) (Ioi 0) := by
  suffices hgen : ∀ (n : ℕ) (g : ℂ → ℂ) (M : ℕ), n + 2 ≤ M →
      DifferentiableOn ℂ g (Complex.HadamardThreeLines.verticalStrip a b) →
      (∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
        ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ M * ‖g s‖ ≤ C) →
      ContDiffOn ℝ n (mellinInv c g) (Ioi 0) from
    hgen (N - 2) f N (by omega) hf hdecay
  intro n
  induction n with
  | zero =>
    intro g M hM hg hdec
    have hint := verticalIntegrable_of_strip_decay (by omega : 2 ≤ M) hc hg hdec
    simpa only [CharP.cast_eq_zero, contDiffOn_zero] using continuousOn_mellinInv hint
  | succ n ih =>
    intro g M hM hg hdec
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    have hdiff_g : DifferentiableOn ℝ (mellinInv c g) (Ioi 0) := fun t ht ↦
      (hasDerivAt_mellinInv_of_poly_decay (N := M) (by omega) hc ht hg hdec).differentiableAt
        |>.differentiableWithinAt
    have heq : EqOn (deriv (mellinInv c g))
        (fun t : ℝ ↦ t⁻¹ * mellinInv c (fun s : ℂ ↦ (-s) * g s) t) (Ioi 0) := fun t ht ↦ by
      rw [(hasDerivAt_mellinInv_of_poly_decay (N := M) (by omega) hc ht hg hdec).deriv,
        Complex.real_smul]
    have hinv_sm : ContDiffOn ℝ (n : ℕ∞ω) (fun t : ℝ ↦ ((t : ℂ)⁻¹)) (Ioi 0) :=
      ((Complex.ofRealCLM.contDiff (n := (n : ℕ∞ω))).contDiffOn).inv
        fun (_ : ℝ) (ht : _ ∈ Ioi (0 : ℝ)) ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hinv_sm' : ContDiffOn ℝ (n : ℕ∞ω) (fun t : ℝ ↦ ((t⁻¹ : ℝ) : ℂ)) (Ioi 0) :=
      hinv_sm.congr fun _ _ ↦ Complex.ofReal_inv _
    have hg1_diff : DifferentiableOn ℂ (fun s : ℂ ↦ (-s) * g s)
        (Complex.HadamardThreeLines.verticalStrip a b) := by
      simpa only [pow_one] using differentiableOn_neg_pow_mul 1 hg
    have hg1_dec : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
        ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂,
          ‖s‖ ^ (M - 1) * ‖(-s) * g s‖ ≤ C := by
      simpa only [pow_one] using verticalClosedStrip_decay_neg_pow_mul (M := M - 1) (k := 1)
        (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ M)] using hdec)
    have ih_step := ih (fun s : ℂ ↦ (-s) * g s) (M - 1) (by omega) hg1_diff hg1_dec
    refine ⟨hdiff_g, fun hω ↦ absurd hω (by simp), (hinv_sm'.mul ih_step).congr heq⟩

end ConverseRegularity

/-! ### Rapid-decay `S(ℝ_{>0})` converse theorem, half-planes, and uniqueness -/

section RapidConverse

/-- Under rapid vertical decay (for every `N : ℕ`) on closed sub-strips, `mellinInv c f` is
`C^∞` on `(0, ∞)`. -/
theorem contDiffOn_infty_mellinInv_of_rapid_decay {a b c : ℝ} {f : ℂ → ℂ} (hc : c ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ N : ℕ, ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    ContDiffOn ℝ ∞ (mellinInv c f) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_mellinInv_of_poly_decay (N := n + 2) (by omega) hc hf (hdecay (n + 2))

private lemma norm_eulerHomogOp_iterate_cpow_mul_le_sum {a b c σ t : ℝ} {f : ℂ → ℂ}
    (hc : c ∈ Ioo a b) (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ N : ℕ, ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    ∀ k : ℕ,
      eulerHomogOp^[k] (fun u : ℝ ↦ (u : ℂ) ^ (σ : ℂ) * mellinInv c f u) t =
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
          ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s : ℂ ↦ (-s) ^ j * f s) t) := by
  intro k
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have ih_on : EqOn
        (eulerHomogOp^[k] (fun u : ℝ ↦ (u : ℂ) ^ (σ : ℂ) * mellinInv c f u))
        (fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
          ((u : ℂ) ^ (σ : ℂ) * mellinInv c (fun s : ℂ ↦ (-s) ^ j * f s) u)) (Ioi 0) :=
      fun u hu ↦ ih hu
    rw [eulerHomogOp_iterate_succ, eulerHomogOp_congr_open isOpen_Ioi ih_on ht]
    let term : ℕ → ℝ → ℂ := fun j u ↦ (k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
      ((u : ℂ) ^ (σ : ℂ) * mellinInv c (fun s : ℂ ↦ (-s) ^ j * f s) u)
    -- Step 1: Establish differentiability and Euler-operator action on each binomial summand.
    have hp : DifferentiableAt ℝ (fun u : ℝ ↦ (u : ℂ) ^ (σ : ℂ)) t :=
      ((contDiffOn_ofReal_cpow_const σ).differentiableOn (by simp) t ht).differentiableAt
        (isOpen_Ioi.mem_nhds ht)
    have hm_diff : ∀ j, DifferentiableOn ℂ (fun s : ℂ ↦ (-s) ^ j * f s)
        (Complex.HadamardThreeLines.verticalStrip a b) := fun j ↦
      differentiableOn_neg_pow_mul j hf
    have hm_dec : ∀ j, ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
        ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂,
          ‖s‖ ^ 3 * ‖(-s) ^ j * f s‖ ≤ C := fun j ↦
      verticalClosedStrip_decay_neg_pow_mul (M := 3) (k := j) (fun c₁ c₂ hac hcd hdb ↦ by
        simpa only [add_comm 3 j] using hdecay (j + 3) c₁ c₂ hac hcd hdb)
    have hm_at : ∀ j, DifferentiableAt ℝ (mellinInv c (fun s : ℂ ↦ (-s) ^ j * f s)) t :=
      fun j ↦ (hasDerivAt_mellinInv_of_poly_decay (N := 3) le_rfl hc ht
        (hm_diff j) (hm_dec j)).differentiableAt
    have hterm_diff : ∀ j, DifferentiableAt ℝ (term j) t := fun j ↦
      (differentiableAt_const _).mul (hp.mul (hm_at j))
    have heuler_sum : eulerHomogOp (fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1), term j u) t =
        ∑ j ∈ Finset.range (k + 1), eulerHomogOp (term j) t := by
      rw [eulerHomogOp_apply]
      have hfun : (fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1), term j u) =
          ∑ j ∈ Finset.range (k + 1), term j := by ext u; simp
      have hderiv : deriv (fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1), term j u) t =
          ∑ j ∈ Finset.range (k + 1), deriv (term j) t := by
        rw [hfun]
        exact deriv_sum fun j _ ↦ hterm_diff j
      rw [hderiv, Finset.smul_sum]
      simp_rw [eulerHomogOp_apply]
    have heuler_term : ∀ j ∈ Finset.range (k + 1), eulerHomogOp (term j) t =
        (k.choose j : ℂ) * (σ : ℂ) ^ (k - j + 1) *
          ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s : ℂ ↦ (-s) ^ j * f s) t) +
        (k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
          ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s : ℂ ↦ (-s) ^ (j + 1) * f s) t) := by
      intro j _
      have heul := eulerHomogOp_mellinInv_of_poly_decay (N := 3) le_rfl hc ht
        (hm_diff j) (hm_dec j)
      have hmul := eulerHomogOp_mul hp (hm_at j)
      rw [eulerHomogOp_cpow ht (σ : ℂ), heul] at hmul
      change eulerHomogOp (((k.choose j : ℂ) * (σ : ℂ) ^ (k - j)) •
        fun u : ℝ ↦ (u : ℂ) ^ (σ : ℂ) * mellinInv c (fun s : ℂ ↦ (-s) ^ j * f s) u) t = _
      rw [eulerHomogOp_const_smul, Pi.smul_apply, smul_eq_mul, hmul]
      have heq_pow : (fun s : ℂ ↦ (-s) * ((-s) ^ j * f s)) =
          fun s : ℂ ↦ (-s) ^ (j + 1) * f s := by
        ext s; rw [pow_succ', mul_assoc]
      rw [heq_pow, pow_succ]
      ring
    -- Step 2: Reindex the shifted binomial sums and combine via Pascal's identity.
    rw [heuler_sum, Finset.sum_congr rfl heuler_term, Finset.sum_add_distrib]
    let A : ℕ → ℂ := fun j ↦
      (σ : ℂ) ^ (k + 1 - j) * ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s ↦ (-s) ^ j * f s) t)
    have hsplit1 : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (σ : ℂ) ^ (k - j + 1) *
        ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s ↦ (-s) ^ j * f s) t)) =
        ∑ j ∈ Finset.range (k + 2), (k.choose j : ℂ) * A j := by
      have hrhs : (∑ j ∈ Finset.range (k + 2), (k.choose j : ℂ) * A j) =
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * A j := by
        rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      rw [hrhs]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only [A]
      rw [show k + 1 - j = k - j + 1 by omega]; ring
    have hsplit2 : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
        ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s ↦ (-s) ^ (j + 1) * f s) t)) =
        ∑ j ∈ Finset.range (k + 2), (if j = 0 then (0 : ℂ) else (k.choose (j - 1) : ℂ)) * A j := by
      rw [Finset.sum_range_succ' _ (k + 1), ite_eq_left rfl, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      dsimp only [A]
      rw [show k + 1 - (j + 1) = k - j by omega]; ring
    rw [hsplit1, hsplit2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases j with _ | j
    · simp [A]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add, A]
      ring

/-- Under rapid vertical decay for all `N : ℕ`, `t ↦ (t : ℂ) ^ (σ : ℂ) * mellinInv c f t`
belongs to the multiplicative Schwartz space `S(ℝ_{>0})` for every `σ ∈ (a, b)`. -/
theorem isMellinSchwartz_cpow_mul_mellinInv_of_rapid_decay {a b c σ : ℝ} {f : ℂ → ℂ}
    (hc : c ∈ Ioo a b) (hσ : σ ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ N : ℕ, ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * mellinInv c f t) := by
  refine isMellinSchwartz_iff.mpr ⟨(contDiffOn_ofReal_cpow_const σ).mul
      (contDiffOn_infty_mellinInv_of_rapid_decay hc hf hdecay), fun n k ↦ ?_⟩
  -- Step 1: Bound each binomial term `(t^σ) * mellinInv c ((-s)^j * f s) t` by logarithmic moments.
  have hterm_bd : ∀ j ∈ Finset.range (k + 1),
      ∃ C ≥ 0, ∀ t ∈ Ioi (0 : ℝ),
        |Real.log t| ^ n * ‖(k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
          ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s : ℂ ↦ (-s) ^ j * f s) t)‖ ≤ C := by
    intro j _
    have hj_diff := differentiableOn_neg_pow_mul j hf
    have hj_dec := verticalClosedStrip_decay_neg_pow_mul (M := 2) (k := j)
      (fun c₁ c₂ hac hcd hdb ↦ by simpa only [add_comm 2 j] using hdecay (j + 2) c₁ c₂ hac hcd hdb)
    obtain ⟨Cⱼ, hCⱼ_nn, hCⱼ⟩ := exists_bound_log_pow_mul_rpow_mellinInv_of_poly_decay
      (N := 2) le_rfl hc hσ hj_diff hj_dec n
    let Kⱼ : ℝ := ‖(k.choose j : ℂ) * (σ : ℂ) ^ (k - j)‖
    refine ⟨Kⱼ * Cⱼ, mul_nonneg (norm_nonneg _) hCⱼ_nn, fun t ht ↦ ?_⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.ofReal_re]
    calc |Real.log t| ^ n * (‖(k.choose j : ℂ)‖ * ‖(σ : ℂ) ^ (k - j)‖ *
          (t ^ σ * ‖mellinInv c (fun s ↦ (-s) ^ j * f s) t‖))
        = Kⱼ * (|Real.log t| ^ n * t ^ σ * ‖mellinInv c (fun s ↦ (-s) ^ j * f s) t‖) := by
            dsimp only [Kⱼ]; rw [norm_mul]; ring
      _ ≤ Kⱼ * Cⱼ := mul_le_mul_of_nonneg_left (hCⱼ t ht) (norm_nonneg _)
  -- Step 2: Apply the Euler-Leibniz expansion and sum the termwise bounds.
  choose C hC_nn hC using hterm_bd
  refine ⟨∑ j ∈ Finset.range (k + 1), if hj : j ∈ Finset.range (k + 1) then C j hj else 0,
    Finset.sum_nonneg fun j _ ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hj : j ∈ Finset.range (k + 1)
    · rw [dite_eq_left hj]; exact hC_nn j hj
    · rw [dite_eq_right hj]
  rw [norm_eulerHomogOp_iterate_cpow_mul_le_sum hc ht hf hdecay k]
  calc |Real.log t| ^ n * ‖∑ j ∈ Finset.range (k + 1), _‖
      ≤ |Real.log t| ^ n * ∑ j ∈ Finset.range (k + 1),
          ‖(k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
            ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s ↦ (-s) ^ j * f s) t)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (abs_nonneg _) _)
    _ = ∑ j ∈ Finset.range (k + 1), |Real.log t| ^ n *
          ‖(k.choose j : ℂ) * (σ : ℂ) ^ (k - j) *
            ((t : ℂ) ^ (σ : ℂ) * mellinInv c (fun s ↦ (-s) ^ j * f s) t)‖ := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range (k + 1), if hj : j ∈ Finset.range (k + 1) then C j hj else 0 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [dite_eq_left hj]
        exact hC j hj t ht

/-- Half-plane (`b = +∞`) converse Mellin inversion theorem under rapid vertical decay: if `f` is
holomorphic on `{s : ℂ | a < s.re}` with `‖s‖ ^ N * ‖f s‖` bounded on every closed strip
`verticalClosedStrip c d` (`a < c ≤ d`), then for any `c > a`, `mellinInv c f` is abscissa-
independent, `C^∞` on `(0, ∞)`, satisfies `t ^ σ * mellinInv c f ∈ S(ℝ_{>0})` for all `σ > a`,
and satisfies `HasMellin (mellinInv c f) s (f s)` for all `s` with `a < s.re`. -/
theorem hasMellin_mellinInv_halfPlane_of_rapid_decay {a c : ℝ} {f : ℂ → ℂ} (hc : a < c)
    (hf : DifferentiableOn ℂ f {s : ℂ | a < s.re})
    (hdecay : ∀ N : ℕ, ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C) :
    ContDiffOn ℝ ∞ (mellinInv c f) (Ioi 0) ∧
    (∀ σ : ℝ, a < σ → IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * mellinInv c f t)) ∧
    (∀ d : ℝ, a < d → ∀ t : ℝ, 0 < t → mellinInv d f t = mellinInv c f t) ∧
    (∀ s : ℂ, a < s.re → HasMellin (mellinInv c f) s (f s)) := by
  have hsub : ∀ b : ℝ, Complex.HadamardThreeLines.verticalStrip a b ⊆ {s : ℂ | a < s.re} :=
    fun _ _ hs ↦ hs.1
  have hcont : ContDiffOn ℝ ∞ (mellinInv c f) (Ioi 0) :=
    contDiffOn_infty_mellinInv_of_rapid_decay (b := c + 1) ⟨hc, lt_add_one c⟩
      (hf.mono (hsub (c + 1))) (fun N c₁ c₂ h1 h12 _ ↦ hdecay N c₁ c₂ h1 h12)
  refine ⟨hcont, ?_, ?_, ?_⟩
  · intro σ hσ
    let b : ℝ := max c σ + 1
    exact isMellinSchwartz_cpow_mul_mellinInv_of_rapid_decay (a := a) (b := b)
      ⟨hc, lt_of_le_of_lt (le_max_left c σ) (lt_add_one _)⟩
      ⟨hσ, lt_of_le_of_lt (le_max_right c σ) (lt_add_one _)⟩
      (hf.mono (hsub b)) (fun N c₁ c₂ h1 h12 _ ↦ hdecay N c₁ c₂ h1 h12)
  · intro d hd t ht
    let b : ℝ := max c d + 1
    exact mellinInv_eq_of_poly_decay (a := a) (b := b) (N := 2) le_rfl
      ⟨hd, lt_of_le_of_lt (le_max_right c d) (lt_add_one _)⟩
      ⟨hc, lt_of_le_of_lt (le_max_left c d) (lt_add_one _)⟩ ht
      (hf.mono (hsub b)) (fun c₁ c₂ h1 h12 _ ↦ hdecay 2 c₁ c₂ h1 h12)
  · intro s hs
    let b : ℝ := max c s.re + 1
    exact hasMellin_mellinInv_of_poly_decay (a := a) (b := b) (N := 2) le_rfl
      ⟨hc, lt_of_le_of_lt (le_max_left c s.re) (lt_add_one _)⟩
      ⟨hs, lt_of_le_of_lt (le_max_right c s.re) (lt_add_one _)⟩
      (hf.mono (hsub b)) (fun c₁ c₂ h1 h12 _ ↦ hdecay 2 c₁ c₂ h1 h12)

/-- Continuous Mellin uniqueness on `(0, ∞)`: any continuous `ϕ : ℝ → ℂ` on `(0, ∞)` that is
Mellin convergent at `c ∈ (a, b)` and has Mellin transform `f` along `Re s = c` coincides on
`(0, ∞)` with `mellinInv c f`. -/
theorem eqOn_Ioi_of_hasMellin_poly_decay {a b c : ℝ} {ϕ : ℝ → ℂ} {f : ℂ → ℂ} {N : ℕ}
    (hN : 2 ≤ N) (hc : c ∈ Ioo a b)
    (hf : DifferentiableOn ℂ f (Complex.HadamardThreeLines.verticalStrip a b))
    (hdecay : ∀ c₁ c₂ : ℝ, a < c₁ → c₁ ≤ c₂ → c₂ < b →
      ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂, ‖s‖ ^ N * ‖f s‖ ≤ C)
    (hϕ_cont : ContinuousOn ϕ (Ioi 0))
    (hϕ_conv : MellinConvergent ϕ c)
    (hϕ_eq : ∀ y : ℝ, mellin ϕ ((c : ℂ) + (y : ℂ) * Complex.I) =
      f ((c : ℂ) + (y : ℂ) * Complex.I)) :
    EqOn ϕ (mellinInv c f) (Ioi 0) := by
  have hint_c := verticalIntegrable_of_strip_decay hN hc hf hdecay
  have hinv_conv : MellinConvergent (mellinInv c f) c :=
    mellinConvergent_mellinInv_of_poly_decay hN hc hf hdecay
  have hinv_eq : ∀ y : ℝ, mellin (mellinInv c f) ((c : ℂ) + (y : ℂ) * Complex.I) =
      f ((c : ℂ) + (y : ℂ) * Complex.I) := fun y ↦
    (hasMellin_mellinInv_of_poly_decay hN hc
      (by rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff]; simpa using hc)
      hf hdecay).2
  exact eqOn_Ioi_of_mellin_vertical_eq hϕ_conv hinv_conv hϕ_cont (continuousOn_mellinInv hint_c)
    fun y ↦ (hϕ_eq y).trans (hinv_eq y).symm

end RapidConverse

/-! ### Rapid-decay Gaussian converse witness -/

section Witness

private lemma norm_cexp_sq_poly_decay (N : ℕ) (c₁ c₂ : ℝ) :
    ∃ C ≥ 0, ∀ s ∈ Complex.HadamardThreeLines.verticalClosedStrip c₁ c₂,
      ‖s‖ ^ N * ‖Complex.exp (s ^ 2)‖ ≤ C := by
  let S : ℝ := max |c₁| |c₂|
  let M : ℝ := Real.exp (S ^ 2) * (N.factorial : ℝ)
  refine ⟨2 ^ N * (S ^ N * Real.exp (S ^ 2) + 2 * M), by positivity, fun s hs ↦ ?_⟩
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hs
  have hre_abs : |s.re| ≤ S := abs_le.mpr
    ⟨by linarith [hs.1, neg_abs_le c₁, le_max_left |c₁| |c₂|],
     by linarith [hs.2, le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
  have hre_sq : s.re ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs s.re]; exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
  have hnorm_exp : ‖Complex.exp (s ^ 2)‖ ≤ Real.exp (S ^ 2) * Real.exp (-s.im ^ 2) := by
    rw [Complex.norm_exp, show (s ^ 2).re = s.re ^ 2 - s.im ^ 2 by simp [sq, mul_re],
      Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre_sq) (Real.exp_pos _).le
  have hnorm_le : ‖s‖ ≤ S + |s.im| := (Complex.norm_le_abs_re_add_abs_im s).trans (by linarith)
  have hpow_le : ‖s‖ ^ N ≤ 2 ^ N * (S ^ N + |s.im| ^ N) := by
    have hsum : S + |s.im| ≤ 2 * max S |s.im| := by
      have h1 := le_max_left S |s.im|; have h2 := le_max_right S |s.im|; linarith
    calc ‖s‖ ^ N ≤ (S + |s.im|) ^ N := pow_le_pow_left₀ (norm_nonneg _) hnorm_le N
      _ ≤ (2 * max S |s.im|) ^ N := pow_le_pow_left₀ (by positivity) hsum N
      _ = 2 ^ N * (max S |s.im|) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (S ^ N + |s.im| ^ N) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total S |s.im| with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (by positivity) N)
        · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) N)
  have him_exp : |s.im| ^ N * Real.exp (-s.im ^ 2) ≤ 2 * (N.factorial : ℝ) := by
    have him_le : |s.im| ^ N ≤ (|s.im| ^ 2) ^ N + 1 := by
      by_cases h1 : |s.im| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg s.im) h1 (n := N),
          pow_nonneg (sq_nonneg |s.im|) N]
      · push Not at h1
        have h2 : |s.im| ≤ |s.im| ^ 2 := by nlinarith
        linarith [pow_le_pow_left₀ (abs_nonneg s.im) h2 N]
    have hfact : (s.im ^ 2) ^ N * Real.exp (-s.im ^ 2) ≤ (N.factorial : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp (s.im ^ 2) (sq_nonneg _) N
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial), mul_comm] at h1
      calc (s.im ^ 2) ^ N * Real.exp (-s.im ^ 2)
          ≤ ((N.factorial : ℝ) * Real.exp (s.im ^ 2)) * Real.exp (-s.im ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (N.factorial : ℝ) * (Real.exp (s.im ^ 2) * Real.exp (-s.im ^ 2)) := by ring
        _ = (N.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hfact1 : 1 * Real.exp (-s.im ^ 2) ≤ (N.factorial : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (N.factorial : ℝ) :=
        by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos N)
      have hexp1 : Real.exp (-s.im ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      linarith
    have hsq_abs : |s.im| ^ 2 = s.im ^ 2 := sq_abs _
    rw [hsq_abs] at him_le
    calc |s.im| ^ N * Real.exp (-s.im ^ 2)
        ≤ ((s.im ^ 2) ^ N + 1) * Real.exp (-s.im ^ 2) :=
          mul_le_mul_of_nonneg_right him_le (Real.exp_pos _).le
      _ = (s.im ^ 2) ^ N * Real.exp (-s.im ^ 2) + 1 * Real.exp (-s.im ^ 2) := by ring
      _ ≤ (N.factorial : ℝ) + (N.factorial : ℝ) := add_le_add hfact hfact1
      _ = 2 * (N.factorial : ℝ) := by ring
  calc ‖s‖ ^ N * ‖Complex.exp (s ^ 2)‖
      ≤ (2 ^ N * (S ^ N + |s.im| ^ N)) * (Real.exp (S ^ 2) * Real.exp (-s.im ^ 2)) :=
        mul_le_mul hpow_le hnorm_exp (norm_nonneg _) (by positivity)
    _ = 2 ^ N * (S ^ N * Real.exp (S ^ 2) * Real.exp (-s.im ^ 2) +
          Real.exp (S ^ 2) * (|s.im| ^ N * Real.exp (-s.im ^ 2))) := by ring
    _ ≤ 2 ^ N * (S ^ N * Real.exp (S ^ 2) * 1 +
          Real.exp (S ^ 2) * (2 * (N.factorial : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) (by positivity)
        · exact mul_le_mul_of_nonneg_left him_exp (Real.exp_pos _).le
    _ = 2 ^ N * (S ^ N * Real.exp (S ^ 2) + 2 * M) := by dsimp only [M]; ring

-- Sanity check: `f(s) = exp (s ^ 2)` has rapid vertical decay on every closed strip, so
-- `mellinInv 0 f` is `C^∞` on `(0, ∞)`, satisfies `t ^ σ * mellinInv 0 f ∈ S(ℝ_{>0})` for
-- all `σ : ℝ`, and has `mellin (mellinInv 0 f) s = exp (s ^ 2)` for all `s : ℂ`.
example :
    let f : ℂ → ℂ := fun s ↦ Complex.exp (s ^ 2)
    ContDiffOn ℝ ∞ (mellinInv 0 f) (Ioi 0) ∧
    (∀ σ : ℝ, IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * mellinInv 0 f t)) ∧
    (∀ s : ℂ, HasMellin (mellinInv 0 f) s (f s)) ∧
    mellin (mellinInv 0 f) 0 = 1 := by
  dsimp only
  let f : ℂ → ℂ := fun s ↦ Complex.exp (s ^ 2)
  have hhalf : ∀ a' : ℝ, a' < 0 →
      ContDiffOn ℝ ∞ (mellinInv 0 f) (Ioi 0) ∧
      (∀ σ : ℝ, a' < σ → IsMellinSchwartz (fun t : ℝ ↦ (t : ℂ) ^ (σ : ℂ) * mellinInv 0 f t)) ∧
      (∀ d : ℝ, a' < d → ∀ t : ℝ, 0 < t → mellinInv d f t = mellinInv 0 f t) ∧
      (∀ s : ℂ, a' < s.re → HasMellin (mellinInv 0 f) s (f s)) := fun a' ha' ↦
    hasMellin_mellinInv_halfPlane_of_rapid_decay (a := a') (c := 0) ha'
      (Complex.differentiable_exp.comp (differentiable_id.pow 2)).differentiableOn
      fun N c₁ c₂ _ _ ↦ norm_cexp_sq_poly_decay N c₁ c₂
  refine ⟨(hhalf (-1) (by norm_num)).1, fun σ ↦ ?_, fun s ↦ ?_, mellin_mellinInv_exp_sq_zero⟩
  · exact (hhalf (min (-1) (σ - 1))
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num))).2.1 σ
      (lt_of_le_of_lt (min_le_right _ _) (sub_one_lt σ))
  · exact (hhalf (min (-1) (s.re - 1))
      (lt_of_le_of_lt (min_le_left _ _) (by norm_num))).2.2.2 s
      (lt_of_le_of_lt (min_le_right _ _) (sub_one_lt s.re))

end Witness

end PaperLib.NumberTheory.Hecke
