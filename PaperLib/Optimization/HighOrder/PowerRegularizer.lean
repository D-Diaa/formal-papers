/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Power Regularizers, Bregman Lower Bounds, and Norm-Power Conjugates

This module develops the convex-analytic and calculus foundations of Euclidean norm-power
regularizers $\frac{1}{p}\|x - x_0\|^p$ ($p \ge 2$) on real inner product spaces, following
Y. Nesterov, "Accelerating the cubic regularization of Newton's method on convex problems,"
*Mathematical Programming*, vol. 112, no. 1, pp. 159--181, 2008, and S. Ghadimi, H. Liu, and
T. Zhang, "Second-order methods with cubic regularization under inexact information," 2017.

It establishes, under standard Lean axioms, Nesterov's uniform monotonicity inequality for the
gradient map $x \mapsto \|x\|^{p - 2} x$, Fréchet and Riesz-gradient derivatives of shifted norm
powers, uniform Bregman-divergence lower bounds, power-regularized strong convexity growth around
global minimizers (without assuming differentiability of the base objective), the Fenchel--Young
conjugate of scaled norm powers with quadratic and cubic specializations, global minimizer
existence and Fermat stationarity for cubic-regularized quadratic models, and sharpness witnesses.

## Main declarations

* `Optimization.inner_norm_pow_smul_sub_ge`, `Optimization.inner_norm_smul_sub_ge`,
  `Optimization.inner_norm_smul_sub_nonneg`
* `Optimization.hasFDerivAt_norm_pow_div`, `Optimization.hasFDerivAt_norm_sub_pow_div`,
  `Optimization.hasGradientAt_norm_sub_pow_div`
* `Optimization.norm_pow_div_sub_inner_ge`, `Optimization.norm_sub_pow_div_sub_inner_ge`,
  `Optimization.convexOn_norm_sub_pow_div`
* `Optimization.strongConvexOn_add_powerRegularizer_ge`,
  `Optimization.strongConvexOn_add_quad_cubic_ge`
* `Optimization.fenchelYoung_norm_rpow`, `Optimization.sSup_inner_sub_norm_rpow`,
  `Optimization.quad_add_inner_ge`, `Optimization.cubic_add_inner_ge`,
  `Optimization.div24_cubic_add_inner_ge`
* `Optimization.exists_isMinOn_of_quad_lower_add_cubic`,
  `Optimization.exists_isMinOn_cubicRegularizedQuad`,
  `Optimization.exists_isMinOn_quadSum_add_cubic`,
  `Optimization.fderiv_cubicRegularizedQuad_eq_zero_of_isMinOn`
* `Optimization.exists_antiparallel_norm_pow_smul_eq`,
  `Optimization.norm_pow_div_sub_inner_eq_at_two`
-/

@[expose] public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Power Monotonicity, Norm-Power Calculus, and Bregman Lower Bounds -/

section PowerMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Uniform monotonicity of Euclidean norm-power maps**: for every integer `p ≥ 2` and all
`x, y : E`, `(1 / 2) ^ (p - 2) * ‖x - y‖ ^ p ≤ ⟪‖x‖ ^ (p - 2) • x - ‖y‖ ^ (p - 2) • y, x - y⟫`. -/
theorem inner_norm_pow_smul_sub_ge {p : ℕ} (hp : 2 ≤ p) (x y : E) :
    (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p ≤
      ⟪‖x‖ ^ (p - 2) • x - ‖y‖ ^ (p - 2) • y, x - y⟫ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  have hxy_eq : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
    linarith [norm_sub_sq_real x y]
  have hexp : ⟪‖x‖ ^ q • x - ‖y‖ ^ q • y, x - y⟫ =
      (1 / 2 : ℝ) * (‖x‖ ^ q - ‖y‖ ^ q) * (‖x‖ ^ 2 - ‖y‖ ^ 2) +
        ((‖x‖ ^ q + ‖y‖ ^ q) / 2) * ‖x - y‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y, hxy_eq]
    ring
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * (‖x‖ ^ q - ‖y‖ ^ q) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
    rw [mul_assoc]
    refine mul_nonneg (by positivity) ?_
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hxy q))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg x) hxy 2))
    · exact mul_nonneg
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg y) hyx q))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg y) hyx 2))
  have hmid : (‖x - y‖ / 2) ^ q ≤ (‖x‖ ^ q + ‖y‖ ^ q) / 2 := by
    have htri : ‖x - y‖ / 2 ≤ (‖x‖ + ‖y‖) / 2 := by linarith [norm_sub_le x y]
    have hpow : (‖x - y‖ / 2) ^ q ≤ ((‖x‖ + ‖y‖) / 2) ^ q :=
      pow_le_pow_left₀ (by positivity) htri q
    have hconv := (convexOn_pow (𝕜 := ℝ) q).2 (Set.mem_Ici.mpr (norm_nonneg x))
      (Set.mem_Ici.mpr (norm_nonneg y)) (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    refine hpow.trans ?_
    convert hconv using 1 <;> ring
  have hterm2 : (1 / 2 : ℝ) ^ q * ‖x - y‖ ^ (q + 2) ≤
      ((‖x‖ ^ q + ‖y‖ ^ q) / 2) * ‖x - y‖ ^ 2 := by
    rw [show (1 / 2 : ℝ) ^ q * ‖x - y‖ ^ (q + 2) = (‖x - y‖ / 2) ^ q * ‖x - y‖ ^ 2 by
      rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_right hmid (sq_nonneg _)
  linarith

/-- Cubic power monotonicity specialization (`p = 3`):
`(1 / 2) * ‖x - y‖ ^ 3 ≤ ⟪‖x‖ • x - ‖y‖ • y, x - y⟫`. -/
theorem inner_norm_smul_sub_ge (x y : E) :
    (1 / 2 : ℝ) * ‖x - y‖ ^ 3 ≤ ⟪‖x‖ • x - ‖y‖ • y, x - y⟫ := by
  simpa using inner_norm_pow_smul_sub_ge (p := 3) (by omega) x y

/-- Monotonicity of the cubic regularizer gradient map `x ↦ ‖x‖ • x`. -/
theorem inner_norm_smul_sub_nonneg (x y : E) :
    0 ≤ ⟪‖x‖ • x - ‖y‖ • y, x - y⟫ :=
  (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) 3)).trans
    (inner_norm_smul_sub_ge x y)

/-- Fréchet derivative of the normalized norm power `z ↦ ‖z‖ ^ p / p` for `p ≥ 2`. -/
theorem hasFDerivAt_norm_pow_div {p : ℕ} (hp : 2 ≤ p) (x : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ p / (p : ℝ)) (innerSL ℝ (‖x‖ ^ (p - 2) • x)) x := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  convert (hasFDerivAt_norm_rpow x hp1).const_mul (p : ℝ)⁻¹ using 1
  · ext z
    rw [Real.rpow_natCast, div_eq_inv_mul]
  · ext v
    have hsub : (p : ℝ) - 2 = ((p - 2 : ℕ) : ℝ) := by
      have hadd : ((p - 2 : ℕ) : ℝ) + 2 = (p : ℝ) := by exact_mod_cast (by omega : p - 2 + 2 = p)
      linarith
    change ⟪‖x‖ ^ (p - 2) • x, v⟫ = (p : ℝ)⁻¹ * (((p : ℝ) * ‖x‖ ^ ((p : ℝ) - 2)) * ⟪x, v⟫)
    rw [real_inner_smul_left, hsub, Real.rpow_natCast]
    field_simp [hp0]

/-- Fréchet derivative of the shifted normalized norm power `z ↦ ‖z - x₀‖ ^ p / p` for `p ≥ 2`. -/
theorem hasFDerivAt_norm_sub_pow_div {p : ℕ} (hp : 2 ≤ p) (x₀ x : E) :
    HasFDerivAt (fun z : E ↦ ‖z - x₀‖ ^ p / (p : ℝ))
      (innerSL ℝ (‖x - x₀‖ ^ (p - 2) • (x - x₀))) x := by
  convert (hasFDerivAt_norm_pow_div hp (x - x₀)).comp x ((hasFDerivAt_id x).sub_const x₀) using 1
  · rfl
  · exact (ContinuousLinearMap.comp_id _).symm

end PowerMonotonicity

section NormPowGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Riesz gradient of the shifted normalized norm power `z ↦ ‖z - x₀‖ ^ p / p` on a real Hilbert
space for `p ≥ 2`. -/
theorem hasGradientAt_norm_sub_pow_div {p : ℕ} (hp : 2 ≤ p) (x₀ x : E) :
    HasGradientAt (fun z : E ↦ ‖z - x₀‖ ^ p / (p : ℝ))
      (‖x - x₀‖ ^ (p - 2) • (x - x₀)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hasFDerivAt_norm_sub_pow_div hp x₀ x)

end NormPowGradient

section BregmanBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Uniform Bregman-divergence lower bound for `z ↦ ‖z‖ ^ p / p`** (`p ≥ 2`):
`(1 / p) * (1 / 2) ^ (p - 2) * ‖x - y‖ ^ p` bounds
`‖x‖ ^ p / p - ‖y‖ ^ p / p - ‖y‖ ^ (p - 2) * ⟪y, x - y⟫` from below. -/
theorem norm_pow_div_sub_inner_ge {p : ℕ} (hp : 2 ≤ p) (x y : E) :
    (1 / (p : ℝ)) * (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p ≤
      ‖x‖ ^ p / (p : ℝ) - ‖y‖ ^ p / (p : ℝ) - ‖y‖ ^ (p - 2) * ⟪y, x - y⟫ := by
  let γ : ℝ → E := fun s ↦ y + s • (x - y)
  let φ : ℝ → ℝ := fun s ↦ ‖γ s‖ ^ p / (p : ℝ) - s * (‖y‖ ^ (p - 2) * ⟪y, x - y⟫)
  let φ' : ℝ → ℝ := fun s ↦ ⟪‖γ s‖ ^ (p - 2) • γ s - ‖y‖ ^ (p - 2) • y, x - y⟫
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s _ ↦ by
    have hγ : HasDerivAt γ (x - y) s := by
      convert (hasDerivAt_const s y).add ((hasDerivAt_id s).smul_const (x - y)) using 1
      · rfl
      · simp
    have h1 : HasDerivAt (fun t ↦ ‖γ t‖ ^ p / (p : ℝ)) ⟪‖γ s‖ ^ (p - 2) • γ s, x - y⟫ s :=
      (hasFDerivAt_norm_pow_div hp (γ s)).comp_hasDerivAt s hγ
    have h2 : HasDerivAt (fun t ↦ t * (‖y‖ ^ (p - 2) * ⟪y, x - y⟫))
        (‖y‖ ^ (p - 2) * ⟪y, x - y⟫) s := by
      simpa using (hasDerivAt_id s).mul_const (‖y‖ ^ (p - 2) * ⟪y, x - y⟫)
    convert h1.sub h2 using 1
    dsimp only [φ']
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hcont : Continuous φ' := by fun_prop
  have hftc : ∫ s in (0 : ℝ)..1, φ' s = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hφ_end : φ 1 - φ 0 =
      ‖x‖ ^ p / (p : ℝ) - ‖y‖ ^ p / (p : ℝ) - ‖y‖ ^ (p - 2) * ⟪y, x - y⟫ := by
    simp only [φ, γ, one_smul, zero_smul, add_zero, add_sub_cancel, one_mul, zero_mul, sub_zero]
    ring
  have hmono : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p * s ^ (p - 1) ≤ φ' s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hp1 : p - 1 ≠ 0 := by omega
      simp [φ', γ, zero_pow hp1]
    · have hstep := inner_norm_pow_smul_sub_ge hp (γ s) y
      have hdiff : γ s - y = s • (x - y) := by simp [γ]
      have hxy : x - y = s⁻¹ • (γ s - y) := by rw [hdiff, inv_smul_smul₀ hs_pos.ne']
      have hscale : φ' s = s⁻¹ * ⟪‖γ s‖ ^ (p - 2) • γ s - ‖y‖ ^ (p - 2) • y, γ s - y⟫ := by
        dsimp only [φ']
        conv_lhs => rw [hxy]
        rw [inner_smul_right]
      have hsp : s⁻¹ * s ^ p = s ^ (p - 1) := by
        obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ', inv_mul_cancel_left₀ hs_pos.ne']
      rw [hscale]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hs_pos.le))
      rw [hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, ← hsp]
      ring
  have hint_le : ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p * s ^ (p - 1) ≤
      ∫ s in (0 : ℝ)..1, φ' s :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1) (hcont.intervalIntegrable 0 1) hmono
  have hint_lhs : ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p * s ^ (p - 1) =
      (1 / (p : ℝ)) * (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hp_cast]
    ring
  linarith

/-- Shifted Bregman-divergence lower bound for `z ↦ ‖z - x₀‖ ^ p / p` (`p ≥ 2`). -/
theorem norm_sub_pow_div_sub_inner_ge {p : ℕ} (hp : 2 ≤ p) (x₀ x y : E) :
    (1 / (p : ℝ)) * (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p ≤
      ‖x - x₀‖ ^ p / (p : ℝ) - ‖y - x₀‖ ^ p / (p : ℝ) -
        ‖y - x₀‖ ^ (p - 2) * ⟪y - x₀, x - y⟫ := by
  simpa [sub_sub_sub_cancel_right] using norm_pow_div_sub_inner_ge hp (x - x₀) (y - x₀)

/-- Convexity of the shifted normalized norm power `z ↦ ‖z - x₀‖ ^ p / p` on `Set.univ` for
`p ≥ 2`. -/
theorem convexOn_norm_sub_pow_div {p : ℕ} (hp : 2 ≤ p) (x₀ : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ ‖z - x₀‖ ^ p / (p : ℝ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set w : E := a • x + b • y
  have h1 : 0 ≤ ‖x - x₀‖ ^ p / (p : ℝ) - ‖w - x₀‖ ^ p / (p : ℝ) -
      ‖w - x₀‖ ^ (p - 2) * ⟪w - x₀, x - w⟫ :=
    (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) p)).trans
      (norm_sub_pow_div_sub_inner_ge hp x₀ x w)
  have h2 : 0 ≤ ‖y - x₀‖ ^ p / (p : ℝ) - ‖w - x₀‖ ^ p / (p : ℝ) -
      ‖w - x₀‖ ^ (p - 2) * ⟪w - x₀, y - w⟫ :=
    (mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) p)).trans
      (norm_sub_pow_div_sub_inner_ge hp x₀ y w)
  have hcomb : a • (x - w) + b • (y - w) = 0 := by
    rw [smul_sub, smul_sub, show a • x - a • w + (b • y - b • w) =
      (a • x + b • y) - (a + b) • w by rw [add_smul]; abel, hab, one_smul]
    exact sub_self w
  have hinner : a * ⟪w - x₀, x - w⟫ + b * ⟪w - x₀, y - w⟫ = 0 := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hcomb, inner_zero_right]
  have hsum := add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  have hexp : a * (‖x - x₀‖ ^ p / (p : ℝ) - ‖w - x₀‖ ^ p / (p : ℝ) -
        ‖w - x₀‖ ^ (p - 2) * ⟪w - x₀, x - w⟫) +
      b * (‖y - x₀‖ ^ p / (p : ℝ) - ‖w - x₀‖ ^ p / (p : ℝ) -
        ‖w - x₀‖ ^ (p - 2) * ⟪w - x₀, y - w⟫) =
      a * (‖x - x₀‖ ^ p / (p : ℝ)) + b * (‖y - x₀‖ ^ p / (p : ℝ)) -
        (a + b) * (‖w - x₀‖ ^ p / (p : ℝ)) -
        ‖w - x₀‖ ^ (p - 2) * (a * ⟪w - x₀, x - w⟫ + b * ⟪w - x₀, y - w⟫) := by ring
  rw [hexp, hab, one_mul, hinner, mul_zero, sub_zero] at hsum
  simp only [smul_eq_mul]
  linarith

end BregmanBounds

/-! ### Section 2: Power-Regularized Strong Convexity Minimizer Inequality -/

section PowerRegularizedStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_add_powerRegularizer_ge_aux {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (x₀ : E) {p : ℕ} {θ : ℕ → ℝ}
    (hθ : ∀ i ∈ Finset.Icc 2 (p + 1), 0 ≤ θ i) {y : E}
    (hy : IsMinOn (fun z : E ↦ φ z +
      ∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i) Set.univ y) (x : E) :
    φ y + (∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖y - x₀‖ ^ i) +
      (∑ i ∈ Finset.Icc 2 (p + 1),
        (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i) ≤
      φ x + ∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖x - x₀‖ ^ i := by
  let R : E → ℝ := fun z ↦ ∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i
  let d : ℝ := ∑ i ∈ Finset.Icc 2 (p + 1), θ i * (‖y - x₀‖ ^ (i - 2) * ⟪y - x₀, x - y⟫)
  have hR_deriv : HasDerivAt (fun t : ℝ ↦ R (y + t • (x - y))) d 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) 0 := by
      convert (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const (x - y)) using 1
      · rfl
      · simp
    have hterm : ∀ i ∈ Finset.Icc 2 (p + 1),
        HasDerivAt (fun t : ℝ ↦ θ i / (i : ℝ) * ‖(y + t • (x - y)) - x₀‖ ^ i)
          (θ i * (‖y - x₀‖ ^ (i - 2) * ⟪y - x₀, x - y⟫)) 0 := fun i hi ↦ by
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hfd : HasFDerivAt (fun z : E ↦ θ i / (i : ℝ) * ‖z - x₀‖ ^ i)
          (θ i • innerSL ℝ (‖y - x₀‖ ^ (i - 2) • (y - x₀))) (y + (0 : ℝ) • (x - y)) := by
        convert (hasFDerivAt_norm_sub_pow_div hi2 x₀ y).const_mul (θ i) using 1
        · ext z; ring
        · simp
      convert hfd.comp_hasDerivAt 0 hpath using 1
      · rfl
      · change θ i * (‖y - x₀‖ ^ (i - 2) * ⟪y - x₀, x - y⟫) =
          θ i * ⟪‖y - x₀‖ ^ (i - 2) • (y - x₀), x - y⟫
        rw [real_inner_smul_left]
    exact HasDerivAt.fun_sum hterm
  have hslope_tendsto := (hasDerivAt_iff_tendsto_slope.mp hR_deriv).mono_left
    (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      -(φ x - φ y) ≤ slope (fun s : ℝ ↦ R (y + s • (x - y))) 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hseg : y + t • (x - y) = (1 - t) • y + t • x := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hmin : φ y + R y ≤ φ (y + t • (x - y)) + R (y + t • (x - y)) :=
      hy (Set.mem_univ _)
    have hconv : φ (y + t • (x - y)) ≤ (1 - t) * φ y + t * φ x := by
      rw [hseg]
      simpa [smul_eq_mul] using hφ.2 (Set.mem_univ y) (Set.mem_univ x)
        (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
    exact (le_div_iff₀ ht.1).mpr (by linarith)
  have hd_ge : -(φ x - φ y) ≤ d := ge_of_tendsto hslope_tendsto hslope_ge
  have hbreg : ∑ i ∈ Finset.Icc 2 (p + 1),
      (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i ≤ R x - R y - d := by
    have hsum : ∑ i ∈ Finset.Icc 2 (p + 1),
        (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i ≤
        ∑ i ∈ Finset.Icc 2 (p + 1),
          (θ i / (i : ℝ) * ‖x - x₀‖ ^ i - θ i / (i : ℝ) * ‖y - x₀‖ ^ i -
            θ i * (‖y - x₀‖ ^ (i - 2) * ⟪y - x₀, x - y⟫)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hmul := mul_le_mul_of_nonneg_left
        (norm_sub_pow_div_sub_inner_ge hi2 x₀ x y) (hθ i hi)
      exact (hmul.trans_eq' (by ring)).trans_eq (by ring)
    refine hsum.trans_eq ?_
    simp only [R, d, Finset.sum_sub_distrib]
  linarith

/-- **Power-regularized strong convexity growth around a global minimizer**: if `h : E → ℝ` is
`lam`-strongly convex (`0 ≤ lam`) without requiring differentiability, `θ i ≥ 0` for
`2 ≤ i ≤ p + 1` (`p ≥ 2`), and `y` globally minimizes
`z ↦ h z + ∑ i ∈ Icc 2 (p + 1), (θ i / i) * ‖z - x₀‖ ^ i`, then the regularized objective grows
above its value at `y` by at least
`(lam / 2) * ‖x - y‖ ^ 2 + ∑ i ∈ Icc 2 (p + 1), (1 / 2) ^ (i - 2) * (θ i / i) * ‖x - y‖ ^ i`. -/
theorem strongConvexOn_add_powerRegularizer_ge {h : E → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hh : StrongConvexOn Set.univ lam h) (x₀ : E) {p : ℕ} (hp : 2 ≤ p) {θ : ℕ → ℝ}
    (hθ : ∀ i ∈ Finset.Icc 2 (p + 1), 0 ≤ θ i) {y : E}
    (hy : IsMinOn (fun z : E ↦ h z +
      ∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i) Set.univ y) (x : E) :
    h y + (∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖y - x₀‖ ^ i) +
      lam / 2 * ‖x - y‖ ^ 2 +
      (∑ i ∈ Finset.Icc 2 (p + 1),
        (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i) ≤
      h x + ∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖x - x₀‖ ^ i := by
  let φ : E → ℝ := fun z ↦ h z - lam / 2 * ‖z - x₀‖ ^ 2
  have hφ : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hsc := hh.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul] at hsc ⊢
    have hquad : a * ‖u - x₀‖ ^ 2 + b * ‖v - x₀‖ ^ 2 - ‖(a • u + b • v) - x₀‖ ^ 2 =
        a * b * ‖u - v‖ ^ 2 := by
      have hshift : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
        conv_lhs => rw [show x₀ = a • x₀ + b • x₀ by rw [← add_smul, hab, one_smul]]
        rw [smul_sub, smul_sub]; abel
      rw [hshift, norm_add_sq_real, show u - v = (u - x₀) - (v - x₀) by abel,
        norm_sub_sq_real (u - x₀) (v - x₀), norm_smul, norm_smul, real_inner_smul_left,
        inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
      obtain rfl := eq_sub_of_add_eq hab
      ring
    dsimp only [φ]
    nlinarith
  let θ' : ℕ → ℝ := fun i ↦ if i = 2 then θ 2 + lam else θ i
  have h2_mem : 2 ∈ Finset.Icc 2 (p + 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hθ' : ∀ i ∈ Finset.Icc 2 (p + 1), 0 ≤ θ' i := fun i hi ↦ by
    dsimp only [θ']
    split_ifs with hi2
    · exact add_nonneg (hθ 2 h2_mem) hlam
    · exact hθ i hi
  have hsum_obj : ∀ z : E,
      ∑ i ∈ Finset.Icc 2 (p + 1), θ' i / (i : ℝ) * ‖z - x₀‖ ^ i =
        (∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i) +
          lam / 2 * ‖z - x₀‖ ^ 2 := fun z ↦ by
    have hdiff : ∑ i ∈ Finset.Icc 2 (p + 1),
        (θ' i / (i : ℝ) * ‖z - x₀‖ ^ i - θ i / (i : ℝ) * ‖z - x₀‖ ^ i) =
        lam / 2 * ‖z - x₀‖ ^ 2 := by
      have heq : ∀ i ∈ Finset.Icc 2 (p + 1),
          θ' i / (i : ℝ) * ‖z - x₀‖ ^ i - θ i / (i : ℝ) * ‖z - x₀‖ ^ i =
            if i = 2 then lam / 2 * ‖z - x₀‖ ^ 2 else 0 := fun i _ ↦ by
        dsimp only [θ']
        split_ifs with hi2
        · subst hi2; norm_num; ring
        · ring
      rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq' _ _ (fun _ ↦ lam / 2 * ‖z - x₀‖ ^ 2),
        ite_eq_left_iff.mpr fun h ↦ absurd h2_mem h]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hsum_step :
      ∑ i ∈ Finset.Icc 2 (p + 1), (1 / 2 : ℝ) ^ (i - 2) * (θ' i / (i : ℝ)) * ‖x - y‖ ^ i =
        (∑ i ∈ Finset.Icc 2 (p + 1), (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i) +
          lam / 2 * ‖x - y‖ ^ 2 := by
    have hdiff : ∑ i ∈ Finset.Icc 2 (p + 1),
        ((1 / 2 : ℝ) ^ (i - 2) * (θ' i / (i : ℝ)) * ‖x - y‖ ^ i -
          (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i) =
        lam / 2 * ‖x - y‖ ^ 2 := by
      have heq : ∀ i ∈ Finset.Icc 2 (p + 1),
          (1 / 2 : ℝ) ^ (i - 2) * (θ' i / (i : ℝ)) * ‖x - y‖ ^ i -
            (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i =
            if i = 2 then lam / 2 * ‖x - y‖ ^ 2 else 0 := fun i _ ↦ by
        dsimp only [θ']
        split_ifs with hi2
        · subst hi2; norm_num; ring
        · ring
      rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq' _ _ (fun _ ↦ lam / 2 * ‖x - y‖ ^ 2),
        ite_eq_left_iff.mpr fun h ↦ absurd h2_mem h]
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  have hy' : IsMinOn (fun z : E ↦ φ z +
      ∑ i ∈ Finset.Icc 2 (p + 1), θ' i / (i : ℝ) * ‖z - x₀‖ ^ i) Set.univ y := by
    intro z hz
    have h1 : h y + ∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖y - x₀‖ ^ i ≤
        h z + ∑ i ∈ Finset.Icc 2 (p + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i := hy hz
    change φ y + ∑ i ∈ Finset.Icc 2 (p + 1), θ' i / (i : ℝ) * ‖y - x₀‖ ^ i ≤
      φ z + ∑ i ∈ Finset.Icc 2 (p + 1), θ' i / (i : ℝ) * ‖z - x₀‖ ^ i
    dsimp only [φ]
    linarith [hsum_obj y, hsum_obj z]
  have hmain := convexOn_add_powerRegularizer_ge_aux hφ x₀ hθ' hy' x
  dsimp only [φ] at hmain
  linarith [hsum_obj y, hsum_obj x, hsum_step]

/-- Quadratic-cubic specialization of `strongConvexOn_add_powerRegularizer_ge` (`p = 2`): if `h`
is `lam`-strongly convex and `y` globally minimizes
`z ↦ h z + (κ₂ / 2) * ‖z - x₀‖ ^ 2 + (κ₃ / 6) * ‖z - x₀‖ ^ 3`, then the objective grows above `y`
by at least `((lam + κ₂) / 2) * ‖x - y‖ ^ 2 + (κ₃ / 12) * ‖x - y‖ ^ 3`. -/
theorem strongConvexOn_add_quad_cubic_ge {h : E → ℝ} {lam κ₂ κ₃ : ℝ}
    (hlam : 0 ≤ lam) (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 ≤ κ₃)
    (hh : StrongConvexOn Set.univ lam h) (x₀ : E) {y : E}
    (hy : IsMinOn (fun z : E ↦ h z + κ₂ / 2 * ‖z - x₀‖ ^ 2 + κ₃ / 6 * ‖z - x₀‖ ^ 3)
      Set.univ y) (x : E) :
    h y + κ₂ / 2 * ‖y - x₀‖ ^ 2 + κ₃ / 6 * ‖y - x₀‖ ^ 3 +
      (lam + κ₂) / 2 * ‖x - y‖ ^ 2 + κ₃ / 12 * ‖x - y‖ ^ 3 ≤
      h x + κ₂ / 2 * ‖x - x₀‖ ^ 2 + κ₃ / 6 * ‖x - x₀‖ ^ 3 := by
  let θ : ℕ → ℝ := fun i ↦ if i = 2 then κ₂ else κ₃ / 2
  have hθ2 : θ 2 = κ₂ := rfl
  have hθ3 : θ 3 = κ₃ / 2 := rfl
  have hIcc : Finset.Icc 2 (2 + 1) = {2, 3} := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hθ : ∀ i ∈ Finset.Icc 2 (2 + 1), 0 ≤ θ i := fun i _ ↦ by
    dsimp only [θ]; split_ifs <;> positivity
  have hobj : ∀ z : E,
      ∑ i ∈ Finset.Icc 2 (2 + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i =
        κ₂ / 2 * ‖z - x₀‖ ^ 2 + κ₃ / 6 * ‖z - x₀‖ ^ 3 := fun z ↦ by
    rw [hIcc, Finset.sum_pair (by omega), hθ2, hθ3]
    push_cast; ring
  have hstep :
      ∑ i ∈ Finset.Icc 2 (2 + 1), (1 / 2 : ℝ) ^ (i - 2) * (θ i / (i : ℝ)) * ‖x - y‖ ^ i =
        κ₂ / 2 * ‖x - y‖ ^ 2 + κ₃ / 12 * ‖x - y‖ ^ 3 := by
    rw [hIcc, Finset.sum_pair (by omega), hθ2, hθ3, Nat.sub_self, pow_zero,
      show 3 - 2 = 1 from rfl, pow_one]
    push_cast; ring
  have hy' : IsMinOn (fun z : E ↦ h z +
      ∑ i ∈ Finset.Icc 2 (2 + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i) Set.univ y := by
    intro z hz
    have h1 : h y + κ₂ / 2 * ‖y - x₀‖ ^ 2 + κ₃ / 6 * ‖y - x₀‖ ^ 3 ≤
        h z + κ₂ / 2 * ‖z - x₀‖ ^ 2 + κ₃ / 6 * ‖z - x₀‖ ^ 3 := hy hz
    change h y + ∑ i ∈ Finset.Icc 2 (2 + 1), θ i / (i : ℝ) * ‖y - x₀‖ ^ i ≤
      h z + ∑ i ∈ Finset.Icc 2 (2 + 1), θ i / (i : ℝ) * ‖z - x₀‖ ^ i
    linarith [hobj y, hobj z]
  have hmain := strongConvexOn_add_powerRegularizer_ge hlam hh x₀ le_rfl hθ hy' x
  linarith [hobj y, hobj x, hstep]

end PowerRegularizedStrongConvex

/-! ### Section 3: Fenchel--Young Conjugate of Scaled Norm Powers -/

section FenchelYoung

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fenchel--Young inequality for scaled Euclidean norm powers**: for every real exponent
`p ≥ 2`, scale `θ > 0`, and vectors `v, z : E`,
`⟪v, z⟫ ≤ (θ / p) * ‖z‖ ^ p + ((p - 1) / p) * (‖v‖ ^ p / θ) ^ (1 / (p - 1))`. -/
theorem fenchelYoung_norm_rpow {p θ : ℝ} (hp : 2 ≤ p) (hθ : 0 < θ) (v z : E) :
    ⟪v, z⟫ ≤ θ / p * ‖z‖ ^ p + (p - 1) / p * (‖v‖ ^ p / θ) ^ (1 / (p - 1)) := by
  have hp1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have hpm1_pos : 0 < p - 1 := by linarith
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp only [q]
    field_simp [hp_pos.ne', hpm1_pos.ne']
    ring
  let a : ℝ := θ ^ (1 / p) * ‖z‖
  let b : ℝ := (‖v‖ ^ p / θ) ^ (1 / p)
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : a * b = ‖v‖ * ‖z‖ := by
    dsimp only [a, b]
    rw [Real.div_rpow (by positivity) hθ.le, ← Real.rpow_mul (norm_nonneg v),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hθp : θ ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hθ (1 / p)).ne'
    field_simp [hθp]
  have hap : a ^ p / p = θ / p * ‖z‖ ^ p := by
    dsimp only [a]
    rw [Real.mul_rpow (by positivity) (norm_nonneg z), ← Real.rpow_mul hθ.le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    ring
  have hbq : b ^ q / q = (p - 1) / p * (‖v‖ ^ p / θ) ^ (1 / (p - 1)) := by
    dsimp only [b, q]
    rw [← Real.rpow_mul (by positivity),
      show 1 / p * (p / (p - 1)) = 1 / (p - 1) by field_simp [hp_pos.ne', hpm1_pos.ne']]
    field_simp [hp_pos.ne', hpm1_pos.ne']
  have hyoung := Real.young_inequality_of_nonneg ha0 hb0 hpq
  rw [hab, hap, hbq] at hyoung
  exact (real_inner_le_norm v z).trans hyoung

/-- **Exact Fenchel--Young conjugate of `(θ / p) * ‖·‖ ^ p`** for `p ≥ 2` and `θ > 0`:
`sSup {⟪v, z⟫ - (θ / p) * ‖z‖ ^ p | z : E} = ((p - 1) / p) * (‖v‖ ^ p / θ) ^ (1 / (p - 1))`. -/
theorem sSup_inner_sub_norm_rpow {p θ : ℝ} (hp : 2 ≤ p) (hθ : 0 < θ) (v : E) :
    sSup (Set.range fun z : E ↦ ⟪v, z⟫ - θ / p * ‖z‖ ^ p) =
      (p - 1) / p * (‖v‖ ^ p / θ) ^ (1 / (p - 1)) := by
  have hp_pos : 0 < p := by linarith
  have hpm1_pos : 0 < p - 1 := by linarith
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · by_cases hv : v = 0
    · refine ⟨0, ?_⟩
      subst hv
      dsimp only
      rw [inner_zero_left, norm_zero, Real.zero_rpow hp_pos.ne', zero_div,
        Real.zero_rpow (one_div_ne_zero hpm1_pos.ne')]
      ring
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let r : ℝ := (‖v‖ / θ) ^ (1 / (p - 1))
      have hr0 : 0 ≤ r := by positivity
      let t : ℝ := r / ‖v‖
      have ht0 : 0 ≤ t := by positivity
      refine ⟨t • v, ?_⟩
      have hnorm : ‖t • v‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        dsimp only [t]
        exact div_mul_cancel₀ r hv_pos.ne'
      have hr_mul : r * ‖v‖ = (‖v‖ ^ p / θ) ^ (1 / (p - 1)) := by
        dsimp only [r]
        rw [Real.div_rpow hv_pos.le hθ.le, Real.div_rpow (by positivity) hθ.le,
          div_mul_eq_mul_div]
        congr 1
        rw [← Real.rpow_mul hv_pos.le, ← Real.rpow_add_one hv_pos.ne']
        congr 1
        field_simp [hpm1_pos.ne']
        ring
      have hr_pow : θ * r ^ p = (‖v‖ ^ p / θ) ^ (1 / (p - 1)) := by
        have hexp_eq : 1 + 1 / (p - 1) = p * (1 / (p - 1)) := by
          field_simp [hpm1_pos.ne']
          ring
        dsimp only [r]
        rw [Real.div_rpow hv_pos.le hθ.le, Real.div_rpow (by positivity) (by positivity),
          Real.div_rpow (by positivity) hθ.le, ← Real.rpow_mul hv_pos.le,
          ← Real.rpow_mul hv_pos.le, ← Real.rpow_mul hθ.le,
          show 1 / (p - 1) * p = p * (1 / (p - 1)) by ring, mul_div_assoc', mul_comm θ]
        rw [div_eq_div_iff (Real.rpow_pos_of_pos hθ _).ne' (Real.rpow_pos_of_pos hθ _).ne',
          mul_assoc, ← Real.rpow_one_add' hθ.le (by positivity), hexp_eq]
      have hinner : ⟪v, t • v⟫ = r * ‖v‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
        dsimp only [t]
        rw [div_mul_cancel₀ r hv_pos.ne']
      dsimp only
      rw [hinner, hnorm, hr_mul, show θ / p * r ^ p = (θ * r ^ p) / p by ring, hr_pow]
      field_simp [hp_pos.ne']
  · rintro _ ⟨z, rfl⟩
    linarith [fenchelYoung_norm_rpow hp hθ v z]

/-- Quadratic lower bound `-(‖v‖ ^ 2 / (4 * a)) ≤ a * ‖w‖ ^ 2 + ⟪v, w⟫` for `a > 0`. -/
theorem quad_add_inner_ge {a : ℝ} (ha : 0 < a) (v w : E) :
    -(‖v‖ ^ 2 / (4 * a)) ≤ a * ‖w‖ ^ 2 + ⟪v, w⟫ := by
  have hsq : 0 ≤ a * (‖w‖ - ‖v‖ / (2 * a)) ^ 2 := by positivity
  have hexp : a * (‖w‖ - ‖v‖ / (2 * a)) ^ 2 =
      a * ‖w‖ ^ 2 - ‖v‖ * ‖w‖ + ‖v‖ ^ 2 / (4 * a) := by
    field_simp [ha.ne']; ring
  have hcs : -⟪v, w⟫ ≤ ‖v‖ * ‖w‖ := by
    simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-v) w
  linarith

/-- Cubic lower bound `-(2 / (3 * √(3 * b))) * ‖v‖ ^ (3 / 2) ≤ b * ‖w‖ ^ 3 + ⟪v, w⟫` for
`b > 0`. -/
theorem cubic_add_inner_ge {b : ℝ} (hb : 0 < b) (v w : E) :
    -(2 / (3 * Real.sqrt (3 * b))) * ‖v‖ ^ (3 / 2 : ℝ) ≤ b * ‖w‖ ^ 3 + ⟪v, w⟫ := by
  have hfy := fenchelYoung_norm_rpow (p := 3) (θ := 3 * b) (by norm_num) (by positivity) (-v) w
  have h1 : (3 * b) / (3 : ℝ) * ‖w‖ ^ (3 : ℝ) = b * ‖w‖ ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h2 : ((3 : ℝ) - 1) / 3 * (‖-v‖ ^ (3 : ℝ) / (3 * b)) ^ (1 / ((3 : ℝ) - 1)) =
      (2 / (3 * Real.sqrt (3 * b))) * ‖v‖ ^ (3 / 2 : ℝ) := by
    rw [norm_neg, show (3 : ℝ) - 1 = 2 by norm_num,
      Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg v), show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    ring
  rw [inner_neg_left, h1, h2] at hfy
  linarith

/-- Specialization of `cubic_add_inner_ge` at `b = c / 24` (`c > 0`):
`-(4 * √2 / (3 * √c)) * ‖v‖ ^ (3 / 2) ≤ (c / 24) * ‖w‖ ^ 3 + ⟪v, w⟫`. -/
theorem div24_cubic_add_inner_ge {c : ℝ} (hc : 0 < c) (v w : E) :
    -(4 * Real.sqrt 2 / (3 * Real.sqrt c)) * ‖v‖ ^ (3 / 2 : ℝ) ≤ c / 24 * ‖w‖ ^ 3 + ⟪v, w⟫ := by
  refine le_trans ?_ (cubic_add_inner_ge (b := c / 24) (by positivity) v w)
  refine le_of_eq ?_
  congr 1
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hc0 : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have h20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [show 3 * (c / 24) = c / 8 by ring, Real.sqrt_div hc.le, hsqrt8]
  field_simp [hc0, h20]
  ring

end FenchelYoung

/-! ### Section 4: Global Minimizer Existence and First-Order Stationarity -/

section CubicMinimizers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Global minimizer existence under quadratic lower growth plus cubic regularization**: on a
finite-dimensional real inner product space `E`, any continuous `h : E → ℝ` bounded below by
`a - b * ‖x - x₀‖ ^ 2` plus `(κ₃ / 6) * ‖x - x₀‖ ^ 3` (`κ₃ > 0`) attains a global minimum on
`Set.univ`. -/
theorem exists_isMinOn_of_quad_lower_add_cubic {h : E → ℝ} (hh_cont : Continuous h) {x₀ : E}
    (hh_low : ∃ a b : ℝ, ∀ x : E, a - b * ‖x - x₀‖ ^ 2 ≤ h x) {κ₃ : ℝ} (hκ₃ : 0 < κ₃) :
    ∃ y : E, IsMinOn (fun x : E ↦ h x + (κ₃ / 6) * ‖x - x₀‖ ^ 3) Set.univ y := by
  let F : E → ℝ := fun x ↦ h x + (κ₃ / 6) * ‖x - x₀‖ ^ 3
  have hF_cont : Continuous F :=
    hh_cont.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 3))
  obtain ⟨a, b, hlow⟩ := hh_low
  let B : ℝ := max b 0 + 1 + max (F x₀ - a) 0
  have hB_pos : 0 < B := by positivity
  let R : ℝ := max 1 (6 / κ₃ * B)
  have hR_pos : 0 < R := by positivity
  obtain ⟨y, _, hy_min⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
    ⟨x₀, Metric.mem_closedBall_self hR_pos.le⟩ hF_cont.continuousOn
  have hy_x0 : F y ≤ F x₀ := hy_min (Metric.mem_closedBall_self hR_pos.le)
  refine ⟨y, fun x _ ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall x₀ R
  · exact hy_min hx
  · rw [Metric.mem_closedBall, dist_eq_norm] at hx
    push Not at hx
    have hr1 : 1 < ‖x - x₀‖ := lt_of_le_of_lt (le_max_left _ _) hx
    have hrB : 6 / κ₃ * B < ‖x - x₀‖ := lt_of_le_of_lt (le_max_right _ _) hx
    have hlin : B < κ₃ / 6 * ‖x - x₀‖ := by
      have hmul := mul_lt_mul_of_pos_left hrB (by positivity : 0 < κ₃ / 6)
      rwa [show κ₃ / 6 * (6 / κ₃ * B) = B by field_simp [hκ₃.ne']] at hmul
    have hfactor : 1 + max (F x₀ - a) 0 ≤ κ₃ / 6 * ‖x - x₀‖ - b := by
      have hb_le : b ≤ max b 0 := le_max_left _ _
      dsimp only [B] at hlin
      linarith
    have hsq1 : 1 ≤ ‖x - x₀‖ ^ 2 := by nlinarith
    have hprod : 1 + max (F x₀ - a) 0 ≤ ‖x - x₀‖ ^ 2 * (κ₃ / 6 * ‖x - x₀‖ - b) := by
      calc 1 + max (F x₀ - a) 0
          = 1 * (1 + max (F x₀ - a) 0) := (one_mul _).symm
        _ ≤ ‖x - x₀‖ ^ 2 * (κ₃ / 6 * ‖x - x₀‖ - b) :=
            mul_le_mul hsq1 hfactor (by positivity) (by positivity)
    have hFx0_le : F x₀ - a ≤ max (F x₀ - a) 0 := le_max_left _ _
    have hFx : F x₀ ≤ F x := by
      have hlx := hlow x
      dsimp only [F] at hprod hFx0_le ⊢
      nlinarith
    exact hy_x0.trans hFx

/-- **Global minimizer existence for cubic-regularized quadratic models**: on a finite-dimensional
real inner product space `E`, for any `L > 0`, the cubic-regularized quadratic objective
`c + ⟪g, x - x₀⟫ + (1 / 2) * ⟪H (x - x₀), x - x₀⟫ + c₂ * ‖x - x₀‖ ^ 2 + (L / 6) * ‖x - x₀‖ ^ 3`
attains a global minimum on `Set.univ`. -/
theorem exists_isMinOn_cubicRegularizedQuad (c : ℝ) (g : E) (H : E →L[ℝ] E) (c₂ : ℝ)
    {L : ℝ} (hL : 0 < L) (x₀ : E) :
    ∃ y : E, IsMinOn (fun x : E ↦
      c + ⟪g, x - x₀⟫ + (1 / 2 : ℝ) * ⟪H (x - x₀), x - x₀⟫ +
        c₂ * ‖x - x₀‖ ^ 2 + (L / 6) * ‖x - x₀‖ ^ 3) Set.univ y := by
  refine exists_isMinOn_of_quad_lower_add_cubic (by fun_prop)
    ⟨c - ‖g‖ ^ 2 / 2, 1 / 2 + (1 / 2 : ℝ) * ‖H‖ + |c₂|, fun x ↦ ?_⟩ hL
  have hg_low : -(‖g‖ ^ 2 / 2 + ‖x - x₀‖ ^ 2 / 2) ≤ ⟪g, x - x₀⟫ := by
    have hcs : -⟪g, x - x₀⟫ ≤ ‖g‖ * ‖x - x₀‖ := by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-g) (x - x₀)
    nlinarith [sq_nonneg (‖g‖ - ‖x - x₀‖)]
  have hH_low : -(‖H‖ * ‖x - x₀‖ ^ 2) ≤ ⟪H (x - x₀), x - x₀⟫ := by
    have hcs : -⟪H (x - x₀), x - x₀⟫ ≤ ‖H (x - x₀)‖ * ‖x - x₀‖ := by
      have h1 := real_inner_le_norm (-H (x - x₀)) (x - x₀)
      rwa [inner_neg_left, norm_neg] at h1
    have hop : ‖H (x - x₀)‖ * ‖x - x₀‖ ≤ ‖H‖ * ‖x - x₀‖ ^ 2 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (H.le_opNorm (x - x₀)) (norm_nonneg _)
    linarith
  have hc2_low : -(|c₂| * ‖x - x₀‖ ^ 2) ≤ c₂ * ‖x - x₀‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le c₂) (sq_nonneg ‖x - x₀‖)
    linarith
  linarith

/-- **Global minimizer existence for weighted quadratic aggregates plus cubic regularization** on a
finite-dimensional real inner product space `E`. -/
theorem exists_isMinOn_quadSum_add_cubic {ι : Type*} (c : ℝ) (s : Finset ι) (w : ι → ℝ)
    (g : ι → E) (μ : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (hμ : ∀ j ∈ s, 0 ≤ μ j) (z : ι → E)
    {κ₂ κ₃ : ℝ} (hκ₂ : 0 ≤ κ₂) (hκ₃ : 0 < κ₃) (x₀ : E) :
    ∃ y : E, IsMinOn (fun x : E ↦
      c + (∑ j ∈ s, w j * (⟪g j, x - z j⟫ + (μ j / 2) * ‖x - z j‖ ^ 2)) +
        (κ₂ / 2) * ‖x - x₀‖ ^ 2 + (κ₃ / 6) * ‖x - x₀‖ ^ 3) Set.univ y := by
  refine exists_isMinOn_of_quad_lower_add_cubic (by fun_prop)
    ⟨c + ∑ j ∈ s, w j * (⟪g j, x₀ - z j⟫ - ‖g j‖ ^ 2 / 2),
      ∑ j ∈ s, w j / 2, fun x ↦ ?_⟩ hκ₃
  have hsum : ∑ j ∈ s,
      (w j * (⟪g j, x₀ - z j⟫ - ‖g j‖ ^ 2 / 2) - w j / 2 * ‖x - x₀‖ ^ 2) ≤
      ∑ j ∈ s, w j * (⟪g j, x - z j⟫ + (μ j / 2) * ‖x - z j‖ ^ 2) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hsplit : ⟪g j, x - z j⟫ = ⟪g j, x - x₀⟫ + ⟪g j, x₀ - z j⟫ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hcs : -(‖g j‖ ^ 2 / 2 + ‖x - x₀‖ ^ 2 / 2) ≤ ⟪g j, x - x₀⟫ := by
      have h1 : -⟪g j, x - x₀⟫ ≤ ‖g j‖ * ‖x - x₀‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-g j) (x - x₀)
      nlinarith [sq_nonneg (‖g j‖ - ‖x - x₀‖)]
    have hquad_nn : 0 ≤ (μ j / 2) * ‖x - z j‖ ^ 2 :=
      mul_nonneg (div_nonneg (hμ j hj) zero_le_two) (sq_nonneg _)
    have hterm : ⟪g j, x₀ - z j⟫ - ‖g j‖ ^ 2 / 2 - ‖x - x₀‖ ^ 2 / 2 ≤
        ⟪g j, x - z j⟫ + (μ j / 2) * ‖x - z j‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hterm (hw j hj)
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  have hκ₂_nn : 0 ≤ (κ₂ / 2) * ‖x - x₀‖ ^ 2 :=
    mul_nonneg (div_nonneg hκ₂ zero_le_two) (sq_nonneg _)
  linarith

end CubicMinimizers

section CubicStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **First-order stationarity of cubic-regularized symmetric quadratic models**: if `H` is a
symmetric continuous linear operator and `y` globally minimizes the cubic-regularized quadratic
model anchored at `x₀` with linear term `g`, Hessian `H`, quadratic weight `δ₂`, and cubic weight
`L`, then `g + H (y - x₀) + δ₂ • (y - x₀) + (L / 2 * ‖y - x₀‖) • (y - x₀) = 0`. -/
theorem fderiv_cubicRegularizedQuad_eq_zero_of_isMinOn {c : ℝ} {g : E} {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {δ₂ L : ℝ} {x₀ y : E}
    (hy : IsMinOn (fun x : E ↦
      c + ⟪g, x - x₀⟫ + (1 / 2 : ℝ) * ⟪H (x - x₀), x - x₀⟫ +
        (δ₂ / 2) * ‖x - x₀‖ ^ 2 + (L / 6) * ‖x - x₀‖ ^ 3) Set.univ y) :
    g + H (y - x₀) + δ₂ • (y - x₀) + (L / 2 * ‖y - x₀‖) • (y - x₀) = 0 := by
  let u : E := y - x₀
  let grad : E := g + H u + δ₂ • u + (L / 2 * ‖u‖) • u
  have hd_sub : HasFDerivAt (fun x : E ↦ x - x₀) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).sub_const x₀
  have hd_lin : HasFDerivAt (fun x : E ↦ ⟪g, x - x₀⟫) (innerSL ℝ g) y := by
    convert (innerSL ℝ g).hasFDerivAt.comp y hd_sub using 1
    · rfl
    · exact (ContinuousLinearMap.comp_id _).symm
  have hd_H : HasFDerivAt (fun x : E ↦ (1 / 2 : ℝ) * ⟪H (x - x₀), x - x₀⟫)
      (innerSL ℝ (H u)) y := by
    have h1 : HasFDerivAt (fun x : E ↦ H (x - x₀)) H y := by
      convert H.hasFDerivAt.comp y hd_sub using 1
      · rfl
      · exact (ContinuousLinearMap.comp_id _).symm
    convert (h1.inner ℝ hd_sub).const_mul (1 / 2 : ℝ) using 1
    ext v
    change ⟪H u, v⟫ = 1 / 2 * (⟪H u, v⟫ + ⟪H v, u⟫)
    have hsym : ⟪H v, u⟫ = ⟪H u, v⟫ := (hH v u).trans (real_inner_comm (H u) v)
    rw [hsym]; ring
  have hd_quad : HasFDerivAt (fun x : E ↦ (δ₂ / 2) * ‖x - x₀‖ ^ 2)
      (innerSL ℝ (δ₂ • u)) y := by
    convert (hasFDerivAt_norm_sub_pow_div (p := 2) le_rfl x₀ y).const_mul δ₂ using 1
    · ext x; ring
    · ext v; simp [u]
  have hd_cub : HasFDerivAt (fun x : E ↦ (L / 6) * ‖x - x₀‖ ^ 3)
      (innerSL ℝ ((L / 2 * ‖u‖) • u)) y := by
    convert (hasFDerivAt_norm_sub_pow_div (p := 3) (by omega) x₀ y).const_mul (L / 2) using 1
    · ext x; ring
    · ext v; simp [u, smul_smul, mul_assoc]
  have hd_total : HasFDerivAt (fun x : E ↦
      c + ⟪g, x - x₀⟫ + (1 / 2 : ℝ) * ⟪H (x - x₀), x - x₀⟫ +
        (δ₂ / 2) * ‖x - x₀‖ ^ 2 + (L / 6) * ‖x - x₀‖ ^ 3) (innerSL ℝ grad) y := by
    convert (((hasFDerivAt_const c y).add hd_lin).add hd_H |>.add hd_quad).add hd_cub using 1
    ext v
    simp [grad]
  have hloc : IsLocalMin (fun x : E ↦
      c + ⟪g, x - x₀⟫ + (1 / 2 : ℝ) * ⟪H (x - x₀), x - x₀⟫ +
        (δ₂ / 2) * ‖x - x₀‖ ^ 2 + (L / 6) * ‖x - x₀‖ ^ 3) y :=
    Filter.Eventually.of_forall fun x ↦ hy (Set.mem_univ x)
  have hzero := hloc.hasFDerivAt_eq_zero hd_total
  have hnorm_sq : ‖grad‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa using ContinuousLinearMap.ext_iff.mp hzero grad
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

end CubicStationarity

/-! ### Section 5: Sharpness and Non-Vacuity Witnesses -/

section SharpnessWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sharpness of the `(1 / 2) ^ (p - 2)` constant in `inner_norm_pow_smul_sub_ge`**: on any
nontrivial real inner product space `E` and for every `p ≥ 2`, antiparallel vectors `x = v` and
`y = -v` (`x ≠ y`) attain exact equality. -/
theorem exists_antiparallel_norm_pow_smul_eq [Nontrivial E] {p : ℕ} (hp : 2 ≤ p) :
    ∃ x y : E, x ≠ y ∧
      ⟪‖x‖ ^ (p - 2) • x - ‖y‖ ^ (p - 2) • y, x - y⟫ =
        (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, -v, fun h ↦ ?_, ?_⟩
  · have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      conv_lhs => arg 2; rw [h]
      exact add_neg_cancel v
    exact hv ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    rw [Nat.add_sub_cancel, norm_neg, smul_neg, sub_neg_eq_add, ← two_smul ℝ,
      sub_neg_eq_add, ← two_smul ℝ v, smul_smul, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg zero_le_two]
    simp only [conj_trivial]
    rw [mul_pow, pow_add, pow_add]
    have hcancel : (1 / 2 : ℝ) ^ q * (2 : ℝ) ^ q = 1 := by
      rw [← mul_pow]; norm_num
    calc 2 * ‖v‖ ^ q * (2 * ‖v‖ ^ 2)
        = 1 * 4 * (‖v‖ ^ q * ‖v‖ ^ 2) := by ring
      _ = ((1 / 2 : ℝ) ^ q * (2 : ℝ) ^ q) * (2 : ℝ) ^ 2 * (‖v‖ ^ q * ‖v‖ ^ 2) := by
            rw [hcancel]; norm_num
      _ = (1 / 2 : ℝ) ^ q * ((2 : ℝ) ^ q * (2 : ℝ) ^ 2 * (‖v‖ ^ q * ‖v‖ ^ 2)) := by ring

/-- **Exact quadratic Bregman identity at `p = 2`**: equality holds identically in
`norm_pow_div_sub_inner_ge` at `p = 2` for every pair `x, y : E`. -/
theorem norm_pow_div_sub_inner_eq_at_two (x y : E) :
    ‖x‖ ^ 2 / (2 : ℝ) - ‖y‖ ^ 2 / (2 : ℝ) - ⟪y, x - y⟫ = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm]
  ring

end SharpnessWitnesses

end Optimization
