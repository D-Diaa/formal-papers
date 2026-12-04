module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Generalized Unit-Circle Polynomials: Definitions and Calculus API

This module introduces generalized polynomials with all zeros on the unit circle,
$z \mapsto \prod_{k=1}^n |z - e^{i\theta_k}|^{s_k}$, their continuous derivative moduli,
their holomorphic branches $\prod_{k=1}^n (1 - e^{-i\theta_k} z)^{s_k}$ on the unit disk,
and their real trigonometric representations on $z = e^{ix}$. It establishes continuity,
holomorphicity, the Pythagorean trigonometric derivative identity, the lower bound for the
generalized Erdős–Lax theorem, and the reduction to distinct unit-circle zeros.

## Main declarations

- `Complex.genCircleMod`, `Complex.genCircleMod_def`, `Complex.genCircleMod_nonneg`,
  `Complex.continuous_genCircleMod`.
- `Complex.genCircleDerivMod`, `Complex.genCircleDerivMod_def`,
  `Complex.genCircleDerivMod_nonneg`, `Complex.continuous_genCircleDerivMod`,
  `Complex.genCircleDerivMod_eq_mul_norm_sum`.
- `Complex.genCirclePoly`, `Complex.genCirclePoly_def`, `Complex.norm_genCirclePoly`,
  `Complex.continuousOn_genCirclePoly`, `Complex.differentiableOn_genCirclePoly`,
  `Complex.deriv_genCirclePoly`, `Complex.norm_deriv_genCirclePoly`.
- `Complex.genTrigMod`, `Complex.genTrigMod_def`, `Complex.genCircleMod_exp_eq_genTrigMod`,
  `Complex.sq_deriv_genTrigMod_add_sq_eq_sq_genCircleDerivMod`.
- `Complex.range_genTrigMod_eq_image_sphere`, `Complex.bddAbove_genCircleMod_sphere`,
  `Complex.bddAbove_genCircleDerivMod_sphere`, `Complex.sSup_genCircleMod_sphere_pos`,
  `Complex.exists_max_genCircleMod_sphere`, `Complex.half_sum_mul_sSup_le_sSup_genCircleDerivMod`,
  `Complex.exists_distinct_genCircle_reduction`.
-/

@[expose] public section

noncomputable section

open scoped Real Topology
open Filter Set Metric

namespace Complex

/-! ### Definitions and Elementary Calculus API -/

section Definitions

/-- The modulus $\prod_{k=1}^n |z - e^{i\theta_k}|^{s_k}$ of a generalized polynomial with
unit-circle zeros $e^{i\theta_k}$ and real exponents $s_k$. -/
def genCircleMod {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) : ℝ :=
  ∏ k : Fin n, ‖z - exp (I * θ k)‖ ^ s k

/-- The continuous derivative modulus
$(\prod_{k=1}^n |z - e^{i\theta_k}|^{s_k - 1}) \cdot |\sum_{k=1}^n s_k \prod_{j \neq k}
(z - e^{i\theta_j})|$ of a generalized polynomial with unit-circle zeros $e^{i\theta_k}$ and
real exponents $s_k$. -/
def genCircleDerivMod {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) : ℝ :=
  (∏ k : Fin n, ‖z - exp (I * θ k)‖ ^ (s k - 1)) *
    ‖∑ k : Fin n, (s k : ℂ) * ∏ j ∈ Finset.univ.erase k, (z - exp (I * θ j))‖

/-- The holomorphic branch $\prod_{k=1}^n (1 - e^{-i\theta_k} z)^{s_k}$ on the unit disk
normalized to value $1$ at $z = 0$. -/
def genCirclePoly {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∏ k : Fin n, (1 - exp (-I * θ k) * z) ^ (s k : ℂ)

/-- The real trigonometric modulus $\prod_{k=1}^n (2 |\sin((x - \theta_k)/2)|)^{s_k}$
representing `Complex.genCircleMod` on the unit circle $z = e^{ix}$. -/
def genTrigMod {n : ℕ} (θ s : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∏ k : Fin n, (2 * |Real.sin ((x - θ k) / 2)|) ^ s k

lemma genCircleMod_def {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) :
    genCircleMod θ s z = ∏ k : Fin n, ‖z - exp (I * θ k)‖ ^ s k := rfl

lemma genCircleDerivMod_def {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) :
    genCircleDerivMod θ s z = (∏ k : Fin n, ‖z - exp (I * θ k)‖ ^ (s k - 1)) *
      ‖∑ k : Fin n, (s k : ℂ) * ∏ j ∈ Finset.univ.erase k, (z - exp (I * θ j))‖ := rfl

lemma genCirclePoly_def {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) :
    genCirclePoly θ s z = ∏ k : Fin n, (1 - exp (-I * θ k) * z) ^ (s k : ℂ) := rfl

lemma genTrigMod_def {n : ℕ} (θ s : Fin n → ℝ) (x : ℝ) :
    genTrigMod θ s x = ∏ k : Fin n, (2 * |Real.sin ((x - θ k) / 2)|) ^ s k := rfl

@[simp]
lemma genCircleMod_zero_dim (θ s : Fin 0 → ℝ) (z : ℂ) : genCircleMod θ s z = 1 := by
  simp [genCircleMod]

@[simp]
lemma genCircleDerivMod_zero_dim (θ s : Fin 0 → ℝ) (z : ℂ) : genCircleDerivMod θ s z = 0 := by
  simp [genCircleDerivMod]

@[simp]
lemma genCirclePoly_zero_dim (θ s : Fin 0 → ℝ) (z : ℂ) : genCirclePoly θ s z = 1 := by
  simp [genCirclePoly]

@[simp]
lemma genTrigMod_zero_dim (θ s : Fin 0 → ℝ) (x : ℝ) : genTrigMod θ s x = 1 := by
  simp [genTrigMod]

@[simp]
lemma genCirclePoly_zero {n : ℕ} (θ s : Fin n → ℝ) : genCirclePoly θ s 0 = 1 := by
  simp [genCirclePoly]

@[simp]
lemma genCircleMod_nonneg {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) : 0 ≤ genCircleMod θ s z :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _

@[simp]
lemma genCircleDerivMod_nonneg {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) : 0 ≤ genCircleDerivMod θ s z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)

@[simp]
lemma genTrigMod_nonneg {n : ℕ} (θ s : Fin n → ℝ) (x : ℝ) : 0 ≤ genTrigMod θ s x :=
  Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

private lemma norm_one_sub_exp_neg_I_mul (θ : ℝ) (z : ℂ) :
    ‖1 - exp (-I * θ) * z‖ = ‖z - exp (I * θ)‖ := by
  have h1 : 1 - exp (-I * θ) * z = -exp (-I * θ) * (z - exp (I * θ)) := by
    have hexp : exp (-I * θ) * exp (I * θ) = 1 := by rw [← exp_add]; simp
    linear_combination -hexp
  have hnorm : ‖exp (-I * θ)‖ = 1 := by
    have : (-I * (θ : ℂ)) = (-(θ : ℝ) : ℝ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  rw [h1, norm_mul, norm_neg, hnorm, one_mul]

private lemma norm_cpow_ofReal (w : ℂ) (r : ℝ) : ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  by_cases hw : w = 0
  · subst hw
    by_cases hr : r = 0
    · simp [hr]
    · simp [zero_cpow (ofReal_ne_zero.mpr hr), Real.zero_rpow hr]
  · rw [norm_cpow_of_ne_zero hw]; simp

/-- The modulus of `Complex.genCirclePoly` coincides with `Complex.genCircleMod` on all of
$\mathbb{C}$. -/
@[simp]
theorem norm_genCirclePoly {n : ℕ} (θ s : Fin n → ℝ) (z : ℂ) :
    ‖genCirclePoly θ s z‖ = genCircleMod θ s z := by
  rw [genCirclePoly_def, genCircleMod_def, norm_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [norm_cpow_ofReal, norm_one_sub_exp_neg_I_mul]

/-- The modulus `Complex.genCircleMod` is continuous on $\mathbb{C}$ whenever all exponents are
nonnegative. -/
theorem continuous_genCircleMod {n : ℕ} {θ s : Fin n → ℝ} (hs : ∀ k, 0 ≤ s k) :
    Continuous (genCircleMod θ s) := by
  unfold genCircleMod
  refine continuous_finsetProd _ fun k _ ↦ ?_
  exact (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr (hs k)

/-- The derivative modulus `Complex.genCircleDerivMod` is continuous on $\mathbb{C}$ whenever all
exponents satisfy $s_k \ge 1$. -/
theorem continuous_genCircleDerivMod {n : ℕ} {θ s : Fin n → ℝ} (hs : ∀ k, 1 ≤ s k) :
    Continuous (genCircleDerivMod θ s) := by
  unfold genCircleDerivMod
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun k _ ↦ ?_
    exact (continuous_id.sub continuous_const).norm.rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr (hs k))
  · refine Continuous.norm (continuous_finsetSum _ fun k _ ↦ ?_)
    exact continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦ continuous_id.sub continuous_const)

/-- Away from the unit-circle zeros $e^{i\theta_k}$, `Complex.genCircleDerivMod` factors as
`Complex.genCircleMod` times the norm of the logarithmic derivative
$\sum_k s_k / (z - e^{i\theta_k})$. -/
theorem genCircleDerivMod_eq_mul_norm_sum {n : ℕ} (θ s : Fin n → ℝ) {z : ℂ}
    (hz : ∀ k, z ≠ exp (I * θ k)) :
    genCircleDerivMod θ s z =
      genCircleMod θ s z * ‖∑ k : Fin n, (s k : ℂ) / (z - exp (I * θ k))‖ := by
  rw [genCircleDerivMod_def, genCircleMod_def]
  have hne : ∀ k : Fin n, z - exp (I * θ k) ≠ 0 := fun k ↦ sub_ne_zero.mpr (hz k)
  have hsum : ∑ k : Fin n, (s k : ℂ) * ∏ j ∈ Finset.univ.erase k, (z - exp (I * θ j)) =
      (∏ j : Fin n, (z - exp (I * θ j))) * ∑ k : Fin n, (s k : ℂ) / (z - exp (I * θ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - exp (I * θ j)) (Finset.mem_univ k)]
    field_simp [hne k]
  rw [hsum, norm_mul, ← mul_assoc, norm_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hpos : 0 < ‖z - exp (I * θ k)‖ := norm_pos_iff.mpr (hne k)
  rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]

private lemma one_sub_exp_neg_I_mul_re_pos_of_mem_ball (θ : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (1 - exp (-I * θ) * z).re := by
  have hnorm : ‖exp (-I * θ) * z‖ < 1 := by
    rw [norm_mul]
    have hexp : ‖exp (-I * θ)‖ = 1 := by
      have : (-I * (θ : ℂ)) = (-(θ : ℝ) : ℝ) * I := by push_cast; ring
      rw [this, norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hle : (exp (-I * θ) * z).re ≤ ‖exp (-I * θ) * z‖ := re_le_norm _
  simp only [sub_re, one_re]
  linarith

private lemma one_sub_exp_neg_I_mul_re_nonneg_of_mem_closedBall (θ : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ (1 - exp (-I * θ) * z).re := by
  have hnorm : ‖exp (-I * θ) * z‖ ≤ 1 := by
    rw [norm_mul]
    have hexp : ‖exp (-I * θ)‖ = 1 := by
      have : (-I * (θ : ℂ)) = (-(θ : ℝ) : ℝ) * I := by push_cast; ring
      rw [this, norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hle : (exp (-I * θ) * z).re ≤ ‖exp (-I * θ) * z‖ := re_le_norm _
  simp only [sub_re, one_re]
  linarith

/-- The holomorphic branch `Complex.genCirclePoly` is continuous on the closed unit disk whenever
all exponents are strictly positive. -/
theorem continuousOn_genCirclePoly {n : ℕ} {θ s : Fin n → ℝ} (hs : ∀ k, 0 < s k) :
    ContinuousOn (genCirclePoly θ s) (closedBall 0 1) := by
  unfold genCirclePoly
  refine continuousOn_finsetProd _ fun k _ z hz ↦ ?_
  have hcpow : ContinuousAt (fun w : ℂ ↦ w ^ (s k : ℂ)) (1 - exp (-I * θ k) * z) :=
    continuousAt_cpow_const_of_re_pos
      (Or.inl (one_sub_exp_neg_I_mul_re_nonneg_of_mem_closedBall (θ k) hz))
      (by simpa using hs k)
  have hlin : ContinuousAt (fun w : ℂ ↦ 1 - exp (-I * θ k) * w) z := by fun_prop
  exact (hcpow.comp_of_eq hlin rfl).continuousWithinAt

/-- The branch `Complex.genCirclePoly` is holomorphic on the open unit disk. -/
theorem differentiableOn_genCirclePoly {n : ℕ} (θ s : Fin n → ℝ) :
    DifferentiableOn ℂ (genCirclePoly θ s) (ball 0 1) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold genCirclePoly
  refine DifferentiableAt.fun_finsetProd fun k _ ↦ ?_
  have hslit : 1 - exp (-I * θ k) * z ∈ slitPlane :=
    Or.inl (one_sub_exp_neg_I_mul_re_pos_of_mem_ball (θ k) hz)
  have hf : HasDerivAt (fun w : ℂ ↦ 1 - exp (-I * θ k) * w) (-exp (-I * θ k)) z := by
    have h1 := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (exp (-I * θ k)))
    simpa [Pi.sub_def] using h1
  exact (hf.cpow_const hslit).differentiableAt

/-- Explicit logarithmic-derivative formula for `Complex.genCirclePoly` on the open unit disk. -/
theorem deriv_genCirclePoly {n : ℕ} (θ s : Fin n → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (genCirclePoly θ s) z =
      genCirclePoly θ s z * ∑ k : Fin n, (s k : ℂ) / (z - exp (I * θ k)) := by
  have hfactor : ∀ k : Fin n,
      HasDerivAt (fun w : ℂ ↦ (1 - exp (-I * θ k) * w) ^ (s k : ℂ))
        ((1 - exp (-I * θ k) * z) ^ (s k : ℂ) * ((s k : ℂ) / (z - exp (I * θ k)))) z := by
    intro k
    have hre : 0 < (1 - exp (-I * θ k) * z).re := one_sub_exp_neg_I_mul_re_pos_of_mem_ball (θ k) hz
    have hslit : 1 - exp (-I * θ k) * z ∈ slitPlane := Or.inl hre
    have hw_ne : 1 - exp (-I * θ k) * z ≠ 0 := slitPlane_ne_zero hslit
    have hz_ne : z - exp (I * θ k) ≠ 0 := by
      intro h0
      have := norm_one_sub_exp_neg_I_mul (θ k) z
      rw [h0, norm_zero, norm_eq_zero] at this
      exact hw_ne this
    have hf : HasDerivAt (fun w : ℂ ↦ 1 - exp (-I * θ k) * w) (-exp (-I * θ k)) z := by
      have h1 := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (exp (-I * θ k)))
      simpa [Pi.sub_def] using h1
    convert hf.cpow_const hslit using 1
    have hpow : (1 - exp (-I * θ k) * z) ^ ((s k : ℂ) - 1) =
        (1 - exp (-I * θ k) * z) ^ (s k : ℂ) / (1 - exp (-I * θ k) * z) := by
      rw [cpow_sub _ _ hw_ne, cpow_one]
    have hrel : 1 - exp (-I * θ k) * z = -exp (-I * θ k) * (z - exp (I * θ k)) := by
      have hexp : exp (-I * θ k) * exp (I * θ k) = 1 := by rw [← exp_add]; simp
      linear_combination -hexp
    rw [hpow, hrel]
    have hexp_ne : exp (-I * θ k) ≠ 0 := exp_ne_zero _
    field_simp [hexp_ne, hz_ne]
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun k w ↦ (1 - exp (-I * θ k) * w) ^ (s k : ℂ)) fun k _ ↦ hfactor k
  have hfun : genCirclePoly θ s = fun w ↦ ∏ k : Fin n, (1 - exp (-I * θ k) * w) ^ (s k : ℂ) :=
    rfl
  rw [hfun, hprod.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j ↦ (1 - exp (-I * θ j) * z) ^ (s j : ℂ)) (Finset.mem_univ k)]
  simp only [smul_eq_mul]
  ring

/-- On the open unit disk, the derivative norm of `Complex.genCirclePoly` equals
`Complex.genCircleDerivMod`. -/
theorem norm_deriv_genCirclePoly {n : ℕ} (θ s : Fin n → ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (genCirclePoly θ s) z‖ = genCircleDerivMod θ s z := by
  have hne : ∀ k : Fin n, z ≠ exp (I * θ k) := by
    intro k h0
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hnorm : ‖exp (I * θ k)‖ = 1 := by
      rw [mul_comm]; exact norm_exp_ofReal_mul_I (θ k)
    rw [h0, hnorm] at hz1
    exact lt_irrefl 1 hz1
  rw [deriv_genCirclePoly θ s hz, norm_mul, norm_genCirclePoly,
    genCircleDerivMod_eq_mul_norm_sum θ s hne]

private lemma exp_I_sub_exp_I_eq (x θ : ℝ) :
    exp (I * x) - exp (I * θ) =
      exp (I * ((x + θ) / 2 : ℝ)) * (2 * I * (Real.sin ((x - θ) / 2) : ℂ)) := by
  have h1 : exp (I * x) =
      exp (I * ((x + θ) / 2 : ℝ)) * exp ((((x - θ) / 2 : ℝ) : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have h2 : exp (I * θ) =
      exp (I * ((x + θ) / 2 : ℝ)) * exp (-((((x - θ) / 2 : ℝ) : ℂ) * I)) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have h3 : exp ((((x - θ) / 2 : ℝ) : ℂ) * I) - exp (-((((x - θ) / 2 : ℝ) : ℂ) * I)) =
      2 * I * (Real.sin ((x - θ) / 2) : ℂ) := by
    rw [exp_mul_I, ← neg_mul, exp_mul_I]
    simp only [cos_neg, sin_neg, ofReal_sin]
    ring
  rw [h1, h2, ← mul_sub, h3]

private lemma norm_exp_I_sub_exp_I (x θ : ℝ) :
    ‖exp (I * x) - exp (I * θ)‖ = 2 * |Real.sin ((x - θ) / 2)| := by
  rw [exp_I_sub_exp_I_eq, norm_mul]
  have hnorm1 : ‖exp (I * ((x + θ) / 2 : ℝ))‖ = 1 := by
    rw [mul_comm]; exact norm_exp_ofReal_mul_I _
  rw [hnorm1, one_mul, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- Evaluation of `Complex.genCircleMod` at $z = e^{ix}$ coincides with `Complex.genTrigMod`. -/
@[simp]
theorem genCircleMod_exp_eq_genTrigMod {n : ℕ} (θ s : Fin n → ℝ) (x : ℝ) :
    genCircleMod θ s (exp (I * x)) = genTrigMod θ s x := by
  rw [genCircleMod_def, genTrigMod_def]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [norm_exp_I_sub_exp_I]

private lemma hasDerivAt_genTrigMod_factor (θ s x : ℝ) (hsin : Real.sin ((x - θ) / 2) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (2 * |Real.sin ((t - θ) / 2)|) ^ s)
      ((2 * |Real.sin ((x - θ) / 2)|) ^ s * (s / 2 * (Real.cos ((x - θ) / 2) /
        Real.sin ((x - θ) / 2)))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - θ) / 2) (1 / 2) x := by
    simpa using ((hasDerivAt_id x).sub_const θ).div_const 2
  have hsin_deriv : HasDerivAt (fun t : ℝ ↦ Real.sin ((t - θ) / 2))
      (Real.cos ((x - θ) / 2) * (1 / 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin ((x - θ) / 2)).comp x hlin
  have hpos : 0 < 2 * |Real.sin ((x - θ) / 2)| := by positivity
  rcases lt_or_gt_of_ne hsin with hneg | hpos_sin
  · have h_ev : (fun t : ℝ ↦ 2 * |Real.sin ((t - θ) / 2)|) =ᶠ[𝓝 x]
        (fun t : ℝ ↦ -(2 * Real.sin ((t - θ) / 2))) := by
      filter_upwards [hsin_deriv.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)] with t ht
      rw [abs_of_neg ht]; ring
    have hinner : HasDerivAt (fun t : ℝ ↦ 2 * |Real.sin ((t - θ) / 2)|)
        (-(2 * (Real.cos ((x - θ) / 2) * (1 / 2)))) x :=
      ((hsin_deriv.const_mul 2).neg).congr_of_eventuallyEq h_ev
    have hrpow := hinner.rpow_const (p := s) (Or.inl hpos.ne')
    convert hrpow using 1
    rw [Real.rpow_sub hpos, Real.rpow_one, abs_of_neg hneg]
    field_simp [hsin]
  · have h_ev : (fun t : ℝ ↦ 2 * |Real.sin ((t - θ) / 2)|) =ᶠ[𝓝 x]
        (fun t : ℝ ↦ 2 * Real.sin ((t - θ) / 2)) := by
      filter_upwards [hsin_deriv.continuousAt.eventually (isOpen_Ioi.mem_nhds hpos_sin)] with t ht
      rw [abs_of_pos ht]
    have hinner : HasDerivAt (fun t : ℝ ↦ 2 * |Real.sin ((t - θ) / 2)|)
        (2 * (Real.cos ((x - θ) / 2) * (1 / 2))) x :=
      (hsin_deriv.const_mul 2).congr_of_eventuallyEq h_ev
    have hrpow := hinner.rpow_const (p := s) (Or.inl hpos.ne')
    convert hrpow using 1
    rw [Real.rpow_sub hpos, Real.rpow_one, abs_of_pos hpos_sin]
    field_simp [hsin]

private lemma exp_div_exp_sub_exp (x θ : ℝ) (hsin : Real.sin ((x - θ) / 2) ≠ 0) :
    exp (I * x) / (exp (I * x) - exp (I * θ)) =
      (1 / 2 : ℝ) - I * ((1 / 2 : ℝ) * (Real.cos ((x - θ) / 2) / Real.sin ((x - θ) / 2))) := by
  have hsin_c : (Real.sin ((x - θ) / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsin
  have hden : exp (I * x) - exp (I * θ) ≠ 0 := by
    rw [exp_I_sub_exp_I_eq]
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (by simp) hsin_c)
  rw [div_eq_iff hden, exp_I_sub_exp_I_eq]
  have h1 : exp (I * x) =
      exp (I * ((x + θ) / 2 : ℝ)) * exp ((((x - θ) / 2 : ℝ) : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have h2 : exp ((((x - θ) / 2 : ℝ) : ℂ) * I) =
      (Real.cos ((x - θ) / 2) : ℂ) + I * (Real.sin ((x - θ) / 2) : ℂ) := by
    rw [exp_mul_I, ofReal_cos, ofReal_sin]; ring
  rw [h1, h2]
  have hkey : ((1 / 2 : ℂ) - I * (1 / 2 * ((Real.cos ((x - θ) / 2) : ℂ) /
      (Real.sin ((x - θ) / 2) : ℂ)))) * (2 * I * (Real.sin ((x - θ) / 2) : ℂ)) =
      (Real.cos ((x - θ) / 2) : ℂ) + I * (Real.sin ((x - θ) / 2) : ℂ) := by
    field_simp [hsin_c]
    ring_nf
    simp [I_sq]
  simp only [ofReal_div, ofReal_one, ofReal_ofNat]
  rw [← hkey]
  ring

/-- Pythagorean trigonometric identity connecting `Complex.genTrigMod`, its derivative, and
`Complex.genCircleDerivMod` away from the unit-circle zeros $e^{i\theta_k}$. -/
theorem sq_deriv_genTrigMod_add_sq_eq_sq_genCircleDerivMod {n : ℕ} (θ s : Fin n → ℝ) {x : ℝ}
    (hx : ∀ k, exp (I * x) ≠ exp (I * θ k)) :
    (deriv (genTrigMod θ s) x) ^ 2 + ((∑ k, s k) / 2) ^ 2 * (genTrigMod θ s x) ^ 2 =
      (genCircleDerivMod θ s (exp (I * x))) ^ 2 := by
  have hsin : ∀ k, Real.sin ((x - θ k) / 2) ≠ 0 := by
    intro k h0
    have hnorm := norm_exp_I_sub_exp_I x (θ k)
    rw [h0, abs_zero, mul_zero, norm_eq_zero, sub_eq_zero] at hnorm
    exact hx k hnorm
  have hderiv : deriv (genTrigMod θ s) x =
      genTrigMod θ s x * ∑ k : Fin n,
        s k / 2 * (Real.cos ((x - θ k) / 2) / Real.sin ((x - θ k) / 2)) := by
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun k t ↦ (2 * |Real.sin ((t - θ k) / 2)|) ^ s k) fun k _ ↦
        hasDerivAt_genTrigMod_factor (θ k) (s k) x (hsin k)
    have hfun : genTrigMod θ s = fun t ↦ ∏ k : Fin n, (2 * |Real.sin ((t - θ k) / 2)|) ^ s k :=
      rfl
    rw [hfun, hprod.deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j ↦ (2 * |Real.sin ((x - θ j) / 2)|) ^ s j) (Finset.mem_univ k)]
    simp only [smul_eq_mul]
    ring
  rw [genCircleDerivMod_eq_mul_norm_sum θ s hx, genCircleMod_exp_eq_genTrigMod, mul_pow, hderiv,
    mul_pow]
  have hnorm_exp : ‖exp (I * x)‖ = 1 := by
    rw [mul_comm]; exact norm_exp_ofReal_mul_I x
  have hsum_norm : ‖∑ k : Fin n, (s k : ℂ) / (exp (I * x) - exp (I * θ k))‖ ^ 2 =
      ((∑ k, s k) / 2) ^ 2 +
        (∑ k : Fin n, s k / 2 * (Real.cos ((x - θ k) / 2) / Real.sin ((x - θ k) / 2))) ^ 2 := by
    have hmul : ‖∑ k : Fin n, (s k : ℂ) / (exp (I * x) - exp (I * θ k))‖ =
        ‖∑ k : Fin n, (s k : ℂ) * (exp (I * x) / (exp (I * x) - exp (I * θ k)))‖ := by
      have : (∑ k : Fin n, (s k : ℂ) * (exp (I * x) / (exp (I * x) - exp (I * θ k)))) =
          exp (I * x) * ∑ k : Fin n, (s k : ℂ) / (exp (I * x) - exp (I * θ k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [this, norm_mul, hnorm_exp, one_mul]
    rw [hmul]
    have heq : (∑ k : Fin n, (s k : ℂ) * (exp (I * x) / (exp (I * x) - exp (I * θ k)))) =
        (((∑ k, s k) / 2 : ℝ) : ℂ) -
          I * (((∑ k : Fin n, s k / 2 * (Real.cos ((x - θ k) / 2) /
            Real.sin ((x - θ k) / 2))) : ℝ) : ℂ) := by
      simp_rw [exp_div_exp_sub_exp _ _ (hsin _)]
      push_cast
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
      sub_im, mul_im, one_mul, zero_sub, neg_mul_neg]
    ring
  rw [hsum_norm]
  ring

end Definitions

/-! ### Sphere Extrema, Lower Bound, and Distinct-Point Reduction -/

section Reduction

/-- The image of `Complex.genCircleMod` on the unit circle is bounded above whenever all exponents
are nonnegative. -/
theorem bddAbove_genCircleMod_sphere {n : ℕ} {θ s : Fin n → ℝ} (hs : ∀ k, 0 ≤ s k) :
    BddAbove (genCircleMod θ s '' sphere (0 : ℂ) 1) :=
  ((isCompact_sphere (0 : ℂ) 1).image (continuous_genCircleMod hs)).bddAbove

/-- The image of `Complex.genCircleDerivMod` on the unit circle is bounded above whenever all
exponents satisfy $s_k \ge 1$. -/
theorem bddAbove_genCircleDerivMod_sphere {n : ℕ} {θ s : Fin n → ℝ} (hs : ∀ k, 1 ≤ s k) :
    BddAbove (genCircleDerivMod θ s '' sphere (0 : ℂ) 1) :=
  ((isCompact_sphere (0 : ℂ) 1).image (continuous_genCircleDerivMod hs)).bddAbove

private lemma sphere_eq_range_exp : sphere (0 : ℂ) 1 = range (fun x : ℝ ↦ exp (I * x)) := by
  ext z
  simp only [mem_sphere_iff_norm, sub_zero, mem_range]
  constructor
  · intro hz
    refine ⟨arg z, ?_⟩
    have h := norm_mul_exp_arg_mul_I z
    rw [hz] at h
    simpa [mul_comm] using h
  · rintro ⟨x, rfl⟩
    rw [mul_comm]; exact norm_exp_ofReal_mul_I x

/-- The range of `Complex.genTrigMod` equals the image of `Complex.genCircleMod` on the unit
circle. -/
theorem range_genTrigMod_eq_image_sphere {n : ℕ} (θ s : Fin n → ℝ) :
    range (genTrigMod θ s) = genCircleMod θ s '' sphere (0 : ℂ) 1 := by
  rw [sphere_eq_range_exp, ← range_comp]
  congr 1; ext x; exact (genCircleMod_exp_eq_genTrigMod θ s x).symm

/-- The unit-circle supremum of `Complex.genCircleMod` is strictly positive whenever all exponents
are nonnegative. -/
theorem sSup_genCircleMod_sphere_pos {n : ℕ} {θ s : Fin n → ℝ} (hs : ∀ k, 0 ≤ s k) :
    0 < sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  have hinf : (sphere (0 : ℂ) 1).Infinite := by
    refine Infinite.mono (s := (fun x : ℝ ↦ exp (I * x)) '' Ioo 0 (2 * π)) ?_ ?_
    · rintro _ ⟨x, _, rfl⟩
      simp only [mem_sphere_iff_norm, sub_zero]
      rw [mul_comm]; exact norm_exp_ofReal_mul_I x
    · refine (Set.Ioo_infinite (by positivity : (0 : ℝ) < 2 * π)).image ?_
      intro x hx y hy hxy
      dsimp only at hxy
      have harg : exp (I * x) * (exp (I * y))⁻¹ = 1 := by rw [hxy, mul_inv_cancel₀ (exp_ne_zero _)]
      rw [← exp_neg, ← exp_add] at harg
      have : I * (x : ℂ) + -(I * (y : ℂ)) = ((x - y : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, exp_eq_one_iff] at harg
      rcases harg with ⟨k, hk⟩
      have hreal : x - y = k * (2 * π) := by
        have := congrArg Complex.im hk
        simp at this
        linarith
      have hlt : -(2 * π) < x - y ∧ x - y < 2 * π :=
        ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hk0 : k = 0 := by
        by_contra hk'
        rcases lt_or_gt_of_ne hk' with hneg | hpos
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
          nlinarith [Real.pi_pos]
      subst hk0; simp at hreal; linarith
  have hfin : (Finset.univ.image fun k : Fin n ↦ exp (I * θ k) : Set ℂ).Finite :=
    Finset.finite_toSet _
  obtain ⟨z, hz_mem, hz_not⟩ := (hinf.sdiff hfin).nonempty
  have hne : ∀ k : Fin n, z ≠ exp (I * θ k) := fun k h0 ↦
    hz_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h0.symm⟩))
  have hpos : 0 < genCircleMod θ s z := by
    rw [genCircleMod_def]
    refine Finset.prod_pos fun k _ ↦
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k))) _
  exact lt_of_lt_of_le hpos (le_csSup (bddAbove_genCircleMod_sphere hs) ⟨z, hz_mem, rfl⟩)

/-- The unit-circle supremum of `Complex.genCircleMod` is attained at a point on the unit circle
whenever all exponents are nonnegative. -/
theorem exists_max_genCircleMod_sphere {n : ℕ} {θ s : Fin n → ℝ} (hs : ∀ k, 0 ≤ s k) :
    ∃ z₀ ∈ sphere (0 : ℂ) 1,
      genCircleMod θ s z₀ = sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := by
  have hne : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hne
    (continuous_genCircleMod hs).continuousOn
  refine ⟨z₀, hz₀, le_antisymm (le_csSup (bddAbove_genCircleMod_sphere hs) ⟨z₀, hz₀, rfl⟩) ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hmax hz

/-- Lower bound in the generalized Erdős–Lax equality: the unit-circle supremum of the derivative
modulus is at least $(\sum_k s_k / 2)$ times the unit-circle supremum of the modulus. -/
theorem half_sum_mul_sSup_le_sSup_genCircleDerivMod {n : ℕ} {θ s : Fin n → ℝ}
    (hs : ∀ k, 1 ≤ s k) :
    ((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) ≤
      sSup (genCircleDerivMod θ s '' sphere (0 : ℂ) 1) := by
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ by linarith [hs k]
  obtain ⟨z₀, hz₀, hM⟩ := exists_max_genCircleMod_sphere hs0
  have hM_pos : 0 < genCircleMod θ s z₀ := hM.symm ▸ sSup_genCircleMod_sphere_pos hs0
  have hne : ∀ k : Fin n, z₀ ≠ exp (I * θ k) := by
    intro k h0
    have hzero : genCircleMod θ s z₀ = 0 := by
      rw [genCircleMod_def]
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [h0, sub_self, norm_zero, Real.zero_rpow (by linarith [hs k])]
    linarith
  obtain ⟨x₀, rfl⟩ := sphere_eq_range_exp ▸ hz₀
  have hmax : IsLocalMax (genTrigMod θ s) x₀ := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [← genCircleMod_exp_eq_genTrigMod, ← genCircleMod_exp_eq_genTrigMod, hM]
    refine le_csSup (bddAbove_genCircleMod_sphere hs0) ⟨exp (I * x), ?_, rfl⟩
    simp only [mem_sphere_iff_norm, sub_zero]; rw [mul_comm]; exact norm_exp_ofReal_mul_I x
  have hderiv0 : deriv (genTrigMod θ s) x₀ = 0 := hmax.deriv_eq_zero
  have hpyth := sq_deriv_genTrigMod_add_sq_eq_sq_genCircleDerivMod θ s hne
  rw [hderiv0, zero_pow two_ne_zero, zero_add, ← genCircleMod_exp_eq_genTrigMod, hM] at hpyth
  have hS_nn : 0 ≤ (∑ k, s k) / 2 := by
    have : (0 : ℝ) ≤ ∑ k, s k := Finset.sum_nonneg fun k _ ↦ hs0 k
    linarith
  have hM_nn : 0 ≤ sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) := hM ▸ genCircleMod_nonneg θ s _
  have heq : ((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) =
      genCircleDerivMod θ s (exp (I * x₀)) := by
    have hsq : (((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1)) ^ 2 =
        (genCircleDerivMod θ s (exp (I * x₀))) ^ 2 := by
      rw [mul_pow, hpyth]
    nlinarith [sq_nonneg (((∑ k, s k) / 2) * sSup (genCircleMod θ s '' sphere (0 : ℂ) 1) -
      genCircleDerivMod θ s (exp (I * x₀))),
      mul_nonneg hS_nn hM_nn, genCircleDerivMod_nonneg θ s (exp (I * x₀))]
  rw [heq]
  exact le_csSup (bddAbove_genCircleDerivMod_sphere hs) ⟨exp (I * x₀), hz₀, rfl⟩

/-- Merging duplicate unit-circle zeros by summing their exponents preserves the total exponent
sum, `Complex.genCircleMod`, and `Complex.genCircleDerivMod` while making the zeros pairwise
distinct. -/
theorem exists_distinct_genCircle_reduction {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ)
    (hs : ∀ k, 1 ≤ s k) :
    ∃ (m : ℕ) (_ : 0 < m) (θ' s' : Fin m → ℝ),
      (∀ i, 1 ≤ s' i) ∧
      Function.Injective (fun i ↦ exp (I * θ' i)) ∧
      (∑ i, s' i = ∑ k, s k) ∧
      (∀ z, genCircleMod θ' s' z = genCircleMod θ s z) ∧
      (∀ z, genCircleDerivMod θ' s' z = genCircleDerivMod θ s z) := by
  classical
  let u : Fin n → ℂ := fun k ↦ exp (I * θ k)
  let A : Finset ℂ := Finset.univ.image u
  have hA_ne : A.Nonempty := ⟨u ⟨0, hn⟩, Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let θ' : Fin A.card → ℝ := fun i ↦ arg (e i).1
  let s' : Fin A.card → ℝ := fun i ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ u k = (e i).1), s k
  have hexp_eq : ∀ i : Fin A.card, exp (I * θ' i) = (e i).1 := by
    intro i
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e i).2
    have hnorm : ‖(e i).1‖ = 1 := by
      rw [← hk]; dsimp only [u]; rw [mul_comm]; exact norm_exp_ofReal_mul_I (θ k)
    have h := norm_mul_exp_arg_mul_I (e i).1
    rw [hnorm] at h
    simpa [θ', mul_comm] using h
  have hs' : ∀ i, 1 ≤ s' i := by
    intro i
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e i).2
    have hmem : k ∈ Finset.univ.filter (fun j ↦ u j = (e i).1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    calc (1 : ℝ) ≤ s k := hs k
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ u j = (e i).1), s j :=
        Finset.single_le_sum (fun j _ ↦ by linarith [hs j]) hmem
  have hinj : Function.Injective (fun i ↦ exp (I * θ' i)) := by
    intro i j hij
    dsimp only at hij
    rw [hexp_eq, hexp_eq] at hij
    exact e.injective (Subtype.ext hij)
  have hsum : ∑ i : Fin A.card, s' i = ∑ k : Fin n, s k := by
    have h1 : ∑ i : Fin A.card, s' i =
        ∑ ζ ∈ A, ∑ k ∈ Finset.univ.filter (fun k ↦ u k = ζ), s k := by
      rw [← Finset.sum_coe_sort A]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [h1]
    exact Finset.sum_fiberwise_of_maps_to
      (fun k _ ↦ Finset.mem_image_of_mem u (Finset.mem_univ k)) _
  have hmod : ∀ z, genCircleMod θ' s' z = genCircleMod θ s z := by
    intro z
    by_cases hz : ∃ k : Fin n, z = u k
    · rcases hz with ⟨k, rfl⟩
      have hR : genCircleMod θ s (u k) = 0 := by
        rw [genCircleMod_def]
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp only [u, sub_self, norm_zero]
        exact Real.zero_rpow (show s k ≠ 0 by linarith [hs k])
      have hmem : u k ∈ A := Finset.mem_image_of_mem u (Finset.mem_univ k)
      let i := e.symm ⟨u k, hmem⟩
      have hL : genCircleMod θ' s' (u k) = 0 := by
        rw [genCircleMod_def]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [hexp_eq i]
        simp only [i, Equiv.apply_symm_apply, sub_self, norm_zero]
        exact Real.zero_rpow (show s' i ≠ 0 by linarith [hs' i])
      rw [hL, hR]
    · push Not at hz
      rw [genCircleMod_def, genCircleMod_def]
      have h1 : ∏ i : Fin A.card, ‖z - exp (I * θ' i)‖ ^ s' i =
          ∏ ζ ∈ A, ‖z - ζ‖ ^ (∑ k ∈ Finset.univ.filter (fun k ↦ u k = ζ), s k) := by
        rw [← Finset.prod_coe_sort A]
        exact Fintype.prod_equiv e _ _ fun i ↦ by rw [hexp_eq i]
      rw [h1]
      have h2 : ∀ ζ ∈ A, ‖z - ζ‖ ^ (∑ k ∈ Finset.univ.filter (fun k ↦ u k = ζ), s k) =
          ∏ k ∈ Finset.univ.filter (fun k ↦ u k = ζ), ‖z - u k‖ ^ s k := by
        intro ζ hζ
        obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp hζ
        have hpos : 0 < ‖z - u k₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz k₀))
        rw [Real.rpow_sum_of_pos hpos]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [(Finset.mem_filter.mp hk).2]
      rw [Finset.prod_congr rfl h2]
      exact Finset.prod_fiberwise_of_maps_to
        (fun k _ ↦ Finset.mem_image_of_mem u (Finset.mem_univ k)) _
  have hderiv : ∀ z, genCircleDerivMod θ' s' z = genCircleDerivMod θ s z := by
    have hdense : Dense {z : ℂ | ∀ k : Fin n, z ≠ u k} := by
      rw [Metric.dense_iff]
      intro z r hr
      have hinf : (ball z r).Infinite := by
        refine Infinite.mono (s := (fun t : ℝ ↦ z + (t : ℂ)) '' Ioo 0 r) ?_ ?_
        · rintro _ ⟨t, ht, rfl⟩
          simp only [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ht.1]
          exact ht.2
        · refine (Set.Ioo_infinite hr).image fun a _ b _ hab ↦ ?_
          exact ofReal_injective (add_left_cancel hab)
      obtain ⟨w, hw_ball, hw_not⟩ := (hinf.sdiff (Finset.finite_toSet A)).nonempty
      refine ⟨w, hw_ball, fun k hk ↦ hw_not (Finset.mem_coe.mpr ?_)⟩
      rw [hk]; exact Finset.mem_image_of_mem u (Finset.mem_univ k)
    have heq_on : Set.EqOn (genCircleDerivMod θ' s') (genCircleDerivMod θ s)
        {z : ℂ | ∀ k : Fin n, z ≠ u k} := by
      intro z hz
      have hz' : ∀ i : Fin A.card, z ≠ exp (I * θ' i) := by
        intro i hi
        rw [hexp_eq i] at hi
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e i).2
        exact hz k (hi.trans hk.symm)
      rw [genCircleDerivMod_eq_mul_norm_sum θ' s' hz', genCircleDerivMod_eq_mul_norm_sum θ s hz,
        hmod z]
      congr 2
      have h1 : ∑ i : Fin A.card, (s' i : ℂ) / (z - exp (I * θ' i)) =
          ∑ ζ ∈ A, ((∑ k ∈ Finset.univ.filter (fun k ↦ u k = ζ), s k : ℝ) : ℂ) / (z - ζ) := by
        rw [← Finset.sum_coe_sort A]
        exact Fintype.sum_equiv e _ _ fun i ↦ by rw [hexp_eq i]
      rw [h1]
      have h2 : ∀ ζ ∈ A,
          ((∑ k ∈ Finset.univ.filter (fun k ↦ u k = ζ), s k : ℝ) : ℂ) / (z - ζ) =
          ∑ k ∈ Finset.univ.filter (fun k ↦ u k = ζ), (s k : ℂ) / (z - u k) := by
        intro ζ _
        rw [ofReal_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl h2]
      exact Finset.sum_fiberwise_of_maps_to
        (fun k _ ↦ Finset.mem_image_of_mem u (Finset.mem_univ k)) _
    intro z
    exact congrFun ((continuous_genCircleDerivMod hs').ext_on hdense
      (continuous_genCircleDerivMod hs) heq_on) z
  exact ⟨A.card, Finset.card_pos.mpr hA_ne, θ', s', hs', hinj, hsum, hmod, hderiv⟩

end Reduction

end Complex
