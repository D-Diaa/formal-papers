module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Phase Alignment and Entropic Mirror Ascent Subproblem Solvers

Reusable closed-form phase alignment and Kullback-Leibler entropic mirror-ascent subproblem solvers
for cyclic block minorization-maximization (BMM).

## Main definitions

- `PaperLib.Optimization.unitModulusPhaseOpt`: closed-form unit-modulus phase minimizer
  `j ↦ exp(I * arg(-b j))`.
- `PaperLib.Optimization.discretePhaseOpt`: coordinatewise discrete-constellation phase minimizer.
- `PaperLib.Optimization.circleAngleDist`: geodesic circle distance on `ℝ / 2πℤ`.
- `PaperLib.Optimization.klDivergence`: discrete Kullback-Leibler divergence `D_KL(s ‖ s₀)`.
- `PaperLib.Optimization.entropicMirrorAscentStep`: closed-form Kullback-Leibler entropic
  mirror-ascent step on the scaled simplex `Δ_c`.

## Main results

- **Continuous and discrete phase alignment**:
  - Minimum value `-∑ ‖b_j‖` (`PaperLib.Optimization.unitModulusPhaseOpt_min_val`), coordinatewise
    uniqueness on nonzero entries (`PaperLib.Optimization.eq_unitModulusPhaseOpt_of_isMinOn`), and
    unit polydisc/torus optimality (`PaperLib.Optimization.isMinOn_unitDiscPhaseOpt`,
    `PaperLib.Optimization.isMinOn_unitModulusPhaseOpt`).
  - Discrete-phase trigonometric identities (`PaperLib.Optimization.re_star_exp_mul_eq_cos`,
    `PaperLib.Optimization.re_star_exp_mul_eq_sinSq`) and `argmax cos` / `argmin circleAngleDist`
    characterizations (`PaperLib.Optimization.isMinOn_discretePhaseOpt_iff_cos`,
    `PaperLib.Optimization.isMinOn_discretePhaseOpt_iff_circleAngleDist`).
- **Kullback-Leibler divergence & entropic mirror ascent**:
  - Gibbs nonnegativity and definiteness (`PaperLib.Optimization.klDivergence_nonneg`,
    `PaperLib.Optimization.klDivergence_eq_zero_iff`).
  - Exact Bregman identity (`PaperLib.Optimization.entropicMirrorAscent_bregman_eq`), closed-form
    optimal value `(c / γ) * Real.log ((1 / c) * ∑ j, s₀ j * Real.exp (γ * g j))`
    (`PaperLib.Optimization.entropicMirrorAscent_opt_val`), global optimality
    (`PaperLib.Optimization.isMaxOn_entropicMirrorAscentStep`), and uniqueness
    (`PaperLib.Optimization.eq_entropicMirrorAscentStep_of_isMaxOn`,
    `PaperLib.Optimization.eq_entropicMirrorAscentStep_of_opt_val`).

## References

- A. Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017,
  DOI `10.1137/1.9781611974997`.
- A. Beck and M. Teboulle, *Mirror descent and nonlinear projected subgradient methods for convex
  optimization*, Operations Research Letters **31** (2003), no. 3, 167–175,
  DOI `10.1016/s0167-6377(02)00231-6`.
- D. R. Hunter and K. Lange, *A Tutorial on MM Algorithms*, The American Statistician **58**
  (2004), no. 1, 30–37, DOI `10.1198/0003130042836`.
- M. Razaviyayn, M. Hong, and Z.-Q. Luo, *A Unified Convergence Analysis of Block Successive
  Minimization Methods for Nonsmooth Optimization*, SIAM Journal on Optimization **23** (2013),
  no. 2, 1126–1153, DOI `10.1137/120891009`.
-/

public section
noncomputable section
open Set
namespace PaperLib.Optimization

private lemma re_star_self_eq_normSq_pm (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-! ### 1. Continuous and discrete phase alignment -/

section PhaseOpt

/-- Closed-form unit-modulus phase minimizer `j ↦ exp(I * arg(-b j))` of `∑ j, Re((b j)ᴴ x j)` over
the unit torus `{x | ∀ j, ‖x j‖ = 1}` and unit polydisc `{x | ∀ j, ‖x j‖ ≤ 1}`. -/
@[expose] def unitModulusPhaseOpt {n : Type*} (b : n → ℂ) (j : n) : ℂ :=
  Complex.exp (Complex.I * (Complex.arg (-b j) : ℂ))

/-- Defining equation for `PaperLib.Optimization.unitModulusPhaseOpt`. -/
theorem unitModulusPhaseOpt_def {n : Type*} (b : n → ℂ) :
    unitModulusPhaseOpt b = fun j ↦ Complex.exp (Complex.I * (Complex.arg (-b j) : ℂ)) := rfl

/-- Evaluation equation for `PaperLib.Optimization.unitModulusPhaseOpt`. -/
@[simp, grind =]
theorem unitModulusPhaseOpt_apply {n : Type*} (b : n → ℂ) (j : n) :
    unitModulusPhaseOpt b j = Complex.exp (Complex.I * (Complex.arg (-b j) : ℂ)) := rfl

/-- Every coordinate of `PaperLib.Optimization.unitModulusPhaseOpt b` has modulus `1`. -/
theorem unitModulusPhaseOpt_norm_eq_one {n : Type*} (b : n → ℂ) (j : n) :
    ‖unitModulusPhaseOpt b j‖ = 1 := by
  rw [unitModulusPhaseOpt_apply, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- At every coordinate `j`, `Re(star (unitModulusPhaseOpt b j) * b j) = -‖b j‖`. -/
theorem re_star_unitModulusPhaseOpt_mul {n : Type*} (b : n → ℂ) (j : n) :
    (star (unitModulusPhaseOpt b j) * b j).re = -‖b j‖ := by
  by_cases hbj : b j = 0
  · simp [hbj]
  · have hpolar := Complex.norm_mul_exp_arg_mul_I (-b j)
    have hopt_eq : unitModulusPhaseOpt b j = -b j / (‖b j‖ : ℂ) := by
      rw [unitModulusPhaseOpt_apply, mul_comm]
      have hneg_norm : ‖-b j‖ = ‖b j‖ := norm_neg _
      have hnorm_ne : (‖b j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hbj)
      calc Complex.exp ((Complex.arg (-b j) : ℂ) * Complex.I)
          = (‖b j‖ : ℂ)⁻¹ *
              ((‖-b j‖ : ℂ) * Complex.exp ((Complex.arg (-b j) : ℂ) * Complex.I)) := by
            rw [hneg_norm, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
        _ = (‖b j‖ : ℂ)⁻¹ * (-b j) := by rw [hpolar]
        _ = -b j / (‖b j‖ : ℂ) := by rw [div_eq_inv_mul]
    rw [hopt_eq, div_eq_mul_inv, star_mul, Complex.star_def, map_neg,
      show (starRingEnd ℂ) (Complex.ofReal ‖b j‖)⁻¹ = (Complex.ofReal ‖b j‖)⁻¹ by simp,
      mul_assoc, neg_mul, mul_neg, mul_comm (starRingEnd ℂ (b j)) (b j), Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_inv, mul_comm (Complex.ofReal (‖b j‖⁻¹)),
      ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
    rw [← div_eq_mul_inv, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hbj)]

/-- **Exact minimum value** of `∑ j, Re((b j)ᴴ x j)` attained by `unitModulusPhaseOpt b`:
`∑ j, (star (unitModulusPhaseOpt b j) * b j).re = -∑ j, ‖b j‖`. -/
theorem unitModulusPhaseOpt_min_val {n : Type*} [Fintype n] (b : n → ℂ) :
    ∑ j : n, (star (unitModulusPhaseOpt b j) * b j).re = -∑ j : n, ‖b j‖ := by
  simp_rw [re_star_unitModulusPhaseOpt_mul, Finset.sum_neg_distrib]

/-- **Coordinatewise uniqueness** for phase minimization on the unit polydisc
`{x | ∀ j, ‖x j‖ ≤ 1}`: any global minimizer `x` agrees with `unitModulusPhaseOpt b` (and equals
`-b j / ‖b j‖`) at every index `j` with `b j ≠ 0`. -/
theorem eq_unitModulusPhaseOpt_of_isMinOn {n : Type*} [Fintype n] (b : n → ℂ)
    {x : n → ℂ} (hx : ∀ j, ‖x j‖ ≤ 1)
    (hmin : IsMinOn (fun y : n → ℂ ↦ ∑ j : n, (star (y j) * b j).re) {y | ∀ j, ‖y j‖ ≤ 1} x)
    {j₀ : n} (hbj : b j₀ ≠ 0) :
    x j₀ = unitModulusPhaseOpt b j₀ ∧ x j₀ = -b j₀ / (‖b j₀‖ : ℂ) := by
  have hle_sum := hmin (fun j ↦ (unitModulusPhaseOpt_norm_eq_one b j).le)
  have hcoord : ∀ j : n, -‖b j‖ ≤ (star (x j) * b j).re := fun j ↦ by
    have h1 := Complex.abs_re_le_norm (star (x j) * b j)
    have h2 : ‖star (x j) * b j‖ ≤ ‖b j‖ := by
      rw [norm_mul, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _) (hx j)
    linarith [neg_abs_le (star (x j) * b j).re]
  have hsum_opt : ∑ j : n, (star (unitModulusPhaseOpt b j) * b j).re = ∑ j : n, -‖b j‖ :=
    Finset.sum_congr rfl fun j _ ↦ re_star_unitModulusPhaseOpt_mul b j
  have heq_sum : ∑ j : n, (star (x j) * b j).re = ∑ j : n, -‖b j‖ :=
    le_antisymm (hle_sum.trans_eq hsum_opt) (Finset.sum_le_sum fun j _ ↦ hcoord j)
  have hterm : (star (x j₀) * b j₀).re = -‖b j₀‖ := by
    by_contra hne
    have hlt : -‖b j₀‖ < (star (x j₀) * b j₀).re := (hcoord j₀).lt_of_ne' hne
    have hsum_lt : ∑ j : n, -‖b j‖ < ∑ j : n, (star (x j) * b j).re :=
      Finset.sum_lt_sum (fun j _ ↦ hcoord j) ⟨j₀, Finset.mem_univ j₀, hlt⟩
    linarith
  have hnorm_sq_diff : ‖b j₀ + (‖b j₀‖ : ℂ) * x j₀‖ ^ 2 ≤ 0 := by
    have hsq : ‖b j₀ + (‖b j₀‖ : ℂ) * x j₀‖ ^ 2 =
        ‖b j₀‖ ^ 2 + 2 * ‖b j₀‖ * (star (x j₀) * b j₀).re + ‖b j₀‖ ^ 2 * ‖x j₀‖ ^ 2 := by
      rw [← re_star_self_eq_normSq_pm]
      have hst : star (b j₀ + (‖b j₀‖ : ℂ) * x j₀) * (b j₀ + (‖b j₀‖ : ℂ) * x j₀) =
          star (b j₀) * b j₀ +
            (‖b j₀‖ : ℂ) * (star (b j₀) * x j₀ + star (x j₀) * b j₀) +
            ((‖b j₀‖ ^ 2 : ℝ) : ℂ) * (star (x j₀) * x j₀) := by
        simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hst, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        re_star_self_eq_normSq_pm, re_star_self_eq_normSq_pm, Complex.add_re,
        show (star (b j₀) * x j₀).re = (star (x j₀) * b j₀).re by
          have hst_eq := congrArg Complex.re
            (show star (star (b j₀) * x j₀) = star (x j₀) * b j₀ by
              rw [star_mul, star_star, mul_comm])
          simpa [Complex.star_def] using hst_eq]
      ring
    rw [hsq, hterm]
    have hxsq : ‖x j₀‖ ^ 2 ≤ 1 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg (x j₀)) (hx j₀) 2
      simpa using hpow
    nlinarith [mul_le_mul_of_nonneg_left hxsq (sq_nonneg ‖b j₀‖)]
  have hzero : b j₀ + (‖b j₀‖ : ℂ) * x j₀ = 0 := by
    have hnorm0 : ‖b j₀ + (‖b j₀‖ : ℂ) * x j₀‖ = 0 := by
      nlinarith [norm_nonneg (b j₀ + (‖b j₀‖ : ℂ) * x j₀)]
    exact norm_eq_zero.mp hnorm0
  have hnorm_ne : (‖b j₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hbj)
  have hx_eq : x j₀ = -b j₀ / (‖b j₀‖ : ℂ) := by
    calc x j₀ = (‖b j₀‖ : ℂ)⁻¹ * ((‖b j₀‖ : ℂ) * x j₀) := by
          rw [← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
      _ = (‖b j₀‖ : ℂ)⁻¹ * (-b j₀) := by rw [eq_neg_of_add_eq_zero_right hzero]
      _ = -b j₀ / (‖b j₀‖ : ℂ) := by rw [div_eq_inv_mul]
  have hopt_eq : unitModulusPhaseOpt b j₀ = -b j₀ / (‖b j₀‖ : ℂ) := by
    rw [unitModulusPhaseOpt_apply, mul_comm]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (-b j₀)
    calc Complex.exp ((Complex.arg (-b j₀) : ℂ) * Complex.I)
        = (‖b j₀‖ : ℂ)⁻¹ *
            ((‖-b j₀‖ : ℂ) * Complex.exp ((Complex.arg (-b j₀) : ℂ) * Complex.I)) := by
          rw [norm_neg, ← mul_assoc, inv_mul_cancel₀ hnorm_ne, one_mul]
      _ = (‖b j₀‖ : ℂ)⁻¹ * (-b j₀) := by rw [hpolar]
      _ = -b j₀ / (‖b j₀‖ : ℂ) := by rw [div_eq_inv_mul]
  exact ⟨hx_eq.trans hopt_eq.symm, hx_eq⟩

/-- `PaperLib.Optimization.unitModulusPhaseOpt b` minimizes `∑ j, Re((b j)ᴴ x j)` over the unit
polydisc `{x | ∀ j, ‖x j‖ ≤ 1}`. -/
theorem isMinOn_unitDiscPhaseOpt {n : Type*} [Fintype n] (b : n → ℂ) :
    IsMinOn (fun x : n → ℂ ↦ ∑ j : n, (star (x j) * b j).re)
      {x | ∀ j, ‖x j‖ ≤ 1} (unitModulusPhaseOpt b) := by
  intro x hx
  change ∑ j : n, (star (unitModulusPhaseOpt b j) * b j).re ≤ ∑ j : n, (star (x j) * b j).re
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [re_star_unitModulusPhaseOpt_mul]
  have h1 := Complex.abs_re_le_norm (star (x j) * b j)
  have h2 : ‖star (x j) * b j‖ ≤ ‖b j‖ := by
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (hx j)
  linarith [neg_abs_le (star (x j) * b j).re]

/-- `PaperLib.Optimization.unitModulusPhaseOpt b` minimizes `∑ j, Re((b j)ᴴ x j)` over the unit
torus `{x | ∀ j, ‖x j‖ = 1}`. -/
theorem isMinOn_unitModulusPhaseOpt {n : Type*} [Fintype n] (b : n → ℂ) :
    IsMinOn (fun x : n → ℂ ↦ ∑ j : n, (star (x j) * b j).re)
      {x | ∀ j, ‖x j‖ = 1} (unitModulusPhaseOpt b) :=
  fun _ h ↦ isMinOn_unitDiscPhaseOpt b fun j ↦ (h j).le

/-- Discrete phase minimizer selecting `z ∈ S j` minimizing `Re(star z * b j)` on each nonempty
finite constellation `S j`. -/
@[expose] def discretePhaseOpt {n : Type*} (S : n → Finset ℂ) (hS : ∀ j, (S j).Nonempty)
    (b : n → ℂ) (j : n) : ℂ :=
  (Finset.exists_min_image (S j) (fun z : ℂ ↦ (star z * b j).re) (hS j)).choose

/-- Defining equation for `PaperLib.Optimization.discretePhaseOpt`. -/
theorem discretePhaseOpt_def {n : Type*} (S : n → Finset ℂ) (hS : ∀ j, (S j).Nonempty)
    (b : n → ℂ) (j : n) :
    discretePhaseOpt S hS b j =
      (Finset.exists_min_image (S j) (fun z : ℂ ↦ (star z * b j).re) (hS j)).choose := rfl

/-- `PaperLib.Optimization.discretePhaseOpt S hS b` lies in the discrete product constellation
`{x | ∀ j, x j ∈ S j}`. -/
theorem discretePhaseOpt_mem {n : Type*} (S : n → Finset ℂ) (hS : ∀ j, (S j).Nonempty)
    (b : n → ℂ) (j : n) :
    discretePhaseOpt S hS b j ∈ S j :=
  (Finset.exists_min_image (S j) (fun z : ℂ ↦ (star z * b j).re) (hS j)).choose_spec.1

/-- Discrete phase cosine identity: writing `-b = ‖b‖ * exp(arg(-b) * I)`, for any `θ : ℝ`,
`(star (exp(θ * I)) * b).re = -‖b‖ * Real.cos (θ - Complex.arg (-b))`. -/
theorem re_star_exp_mul_eq_cos (b : ℂ) (θ : ℝ) :
    (star (Complex.exp ((θ : ℂ) * Complex.I)) * b).re =
      -‖b‖ * Real.cos (θ - Complex.arg (-b)) := by
  by_cases hb : b = 0
  · simp [hb]
  · set φ : ℝ := Complex.arg (-b)
    have hpolar := Complex.norm_mul_exp_arg_mul_I (-b)
    have hb_eq : b = -(‖b‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      have h := congrArg Neg.neg hpolar
      rw [neg_neg, norm_neg] at h
      calc b = -((‖b‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := h.symm
        _ = -(‖b‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by ring
    have hstar : star (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← neg_mul, Complex.ofReal_neg]
    rw [hb_eq, hstar, show -(‖b‖ : ℂ) = ((-‖b‖ : ℝ) : ℂ) by push_cast; rfl,
      show Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          (((-‖b‖ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        ((-‖b‖ : ℝ) : ℂ) * Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) by
        rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg,
      show -(φ - θ) = θ - φ by ring]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (norm_nonneg b)]

/-- Discrete phase half-angle sine identity:
`(star (exp(θ * I)) * b).re = ‖b‖ * (2 * Real.sin ((θ - Complex.arg (-b)) / 2) ^ 2 - 1)`. -/
theorem re_star_exp_mul_eq_sinSq (b : ℂ) (θ : ℝ) :
    (star (Complex.exp ((θ : ℂ) * Complex.I)) * b).re =
      ‖b‖ * (2 * Real.sin ((θ - Complex.arg (-b)) / 2) ^ 2 - 1) := by
  rw [re_star_exp_mul_eq_cos]
  have hcos : Real.cos (θ - Complex.arg (-b)) =
      1 - 2 * Real.sin ((θ - Complex.arg (-b)) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((θ - Complex.arg (-b)) / 2)
    rw [Real.cos_sq'] at h
    rw [show 2 * ((θ - Complex.arg (-b)) / 2) = θ - Complex.arg (-b) by ring] at h
    linarith
  rw [hcos]; ring

/-- Geodesic circle distance `dist_T(θ, φ) = ⨅ m : ℤ, |θ - φ - 2π m|` on `ℝ / 2πℤ`. -/
@[expose] def circleAngleDist (θ φ : ℝ) : ℝ :=
  ⨅ m : ℤ, |θ - φ - 2 * Real.pi * (m : ℝ)|

/-- Defining equation for `PaperLib.Optimization.circleAngleDist`. -/
theorem circleAngleDist_def (θ φ : ℝ) :
    circleAngleDist θ φ = ⨅ m : ℤ, |θ - φ - 2 * Real.pi * (m : ℝ)| := rfl

private lemma circleAngleDist_properties (θ φ : ℝ) :
    circleAngleDist θ φ ∈ Set.Icc (0 : ℝ) Real.pi ∧
      Real.cos (θ - φ) = Real.cos (circleAngleDist θ φ) := by
  let δ := toIocMod Real.two_pi_pos (-Real.pi) (θ - φ)
  have hδ_mem := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (θ - φ)
  have hδ_lt : -Real.pi < δ := by simpa only [neg_add_cancel_left] using hδ_mem.1
  have hδ_le : δ ≤ Real.pi := by
    have h2 := hδ_mem.2; linarith [Real.two_pi_pos]
  let m : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) (θ - φ)
  have hm_eq : δ = θ - φ - 2 * Real.pi * (m : ℝ) := by
    have hsub := self_sub_toIocDiv_mul Real.two_pi_pos (-Real.pi) (θ - φ)
    dsimp [δ, m]; linarith
  have hbdd : BddBelow (Set.range fun k : ℤ ↦ |θ - φ - 2 * Real.pi * (k : ℝ)|) :=
    ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ abs_nonneg _⟩
  have hle_k : ∀ k : ℤ, |δ| ≤ |θ - φ - 2 * Real.pi * (k : ℝ)| := by
    intro k
    by_cases hkm : k = m
    · subst hkm; rw [hm_eq]
    · have hk1_r : (1 : ℝ) ≤ |((k - m : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hkm)
      have hstep : 2 * Real.pi ≤ |2 * Real.pi * ((k - m : ℤ) : ℝ)| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        exact le_mul_of_one_le_right Real.two_pi_pos.le hk1_r
      have htri : |2 * Real.pi * ((k - m : ℤ) : ℝ)| ≤ |δ| + |θ - φ - 2 * Real.pi * (k : ℝ)| := by
        have hid : 2 * Real.pi * ((k - m : ℤ) : ℝ) =
            δ - (θ - φ - 2 * Real.pi * (k : ℝ)) := by
          rw [hm_eq]; push_cast; ring
        rw [hid]
        exact abs_sub _ _
      have hδ_le_pi : |δ| ≤ Real.pi := abs_le.mpr ⟨hδ_lt.le, hδ_le⟩
      linarith
  have hdist_eq : circleAngleDist θ φ = |δ| := by
    rw [circleAngleDist_def]
    refine le_antisymm ?_ (le_ciInf hle_k)
    calc ⨅ k : ℤ, |θ - φ - 2 * Real.pi * (k : ℝ)|
        ≤ |θ - φ - 2 * Real.pi * (m : ℝ)| := ciInf_le hbdd m
      _ = |δ| := by rw [hm_eq]
  have hcos_eq : Real.cos (θ - φ) = Real.cos (|δ|) := by
    have hθ_eq : θ - φ = δ + (m : ℝ) * (2 * Real.pi) := by rw [hm_eq]; ring
    rw [hθ_eq, Real.cos_add_int_mul_two_pi, Real.cos_abs]
  exact ⟨⟨hdist_eq ▸ abs_nonneg δ, hdist_eq ▸ abs_le.mpr ⟨hδ_lt.le, hδ_le⟩⟩, hdist_eq ▸ hcos_eq⟩

/-- The geodesic circle distance `PaperLib.Optimization.circleAngleDist θ φ` is nonnegative. -/
theorem circleAngleDist_nonneg (θ φ : ℝ) : 0 ≤ circleAngleDist θ φ :=
  (circleAngleDist_properties θ φ).1.1

/-- The geodesic circle distance `PaperLib.Optimization.circleAngleDist θ φ` is at most `π`. -/
theorem circleAngleDist_le_pi (θ φ : ℝ) : circleAngleDist θ φ ≤ Real.pi :=
  (circleAngleDist_properties θ φ).1.2

/-- Cosine invariance of `PaperLib.Optimization.circleAngleDist`:
`Real.cos (circleAngleDist θ φ) = Real.cos (θ - φ)`. -/
theorem cos_circleAngleDist (θ φ : ℝ) : Real.cos (circleAngleDist θ φ) = Real.cos (θ - φ) :=
  (circleAngleDist_properties θ φ).2.symm

/-- `PaperLib.Optimization.discretePhaseOpt S hS b` globally minimizes `∑ j, Re((b j)ᴴ x j)` over
the discrete product constellation `{x | ∀ j, x j ∈ S j}`. -/
theorem isMinOn_discretePhaseOpt {n : Type*} [Fintype n]
    (S : n → Finset ℂ) (hS : ∀ j, (S j).Nonempty) (b : n → ℂ) :
    IsMinOn (fun x : n → ℂ ↦ ∑ j : n, (star (x j) * b j).re)
      {x | ∀ j, x j ∈ S j} (discretePhaseOpt S hS b) := by
  intro x hx
  change ∑ j : n, (star (discretePhaseOpt S hS b j) * b j).re ≤ ∑ j : n, (star (x j) * b j).re
  exact Finset.sum_le_sum fun j _ ↦
    (Finset.exists_min_image (S j) (fun z : ℂ ↦ (star z * b j).re) (hS j)).choose_spec.2
      (x j) (hx j)

/-- For nonzero `b : ℂ` and angle set `Φ : Finset ℝ`, `exp(θ* * I)` minimizes `Re(bᴴ z)` over
`exp(Φ * I)` if and only if `θ* ∈ Φ` maximizes `Real.cos (θ - Complex.arg (-b))`. -/
theorem isMinOn_discretePhaseOpt_iff_cos {b : ℂ} (hb : b ≠ 0) (Φ : Finset ℝ) {θ₀ : ℝ}
    (_hθ₀ : θ₀ ∈ Φ) :
    IsMinOn (fun z : ℂ ↦ (star z * b).re)
        ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' (Φ : Set ℝ))
        (Complex.exp ((θ₀ : ℂ) * Complex.I)) ↔
      ∀ θ ∈ Φ, Real.cos (θ - Complex.arg (-b)) ≤ Real.cos (θ₀ - Complex.arg (-b)) := by
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  constructor
  · intro hmin θ hθ
    have hle := hmin ⟨θ, hθ, rfl⟩
    change (star (Complex.exp ((θ₀ : ℂ) * Complex.I)) * b).re ≤
      (star (Complex.exp ((θ : ℂ) * Complex.I)) * b).re at hle
    rw [re_star_exp_mul_eq_cos, re_star_exp_mul_eq_cos] at hle
    nlinarith
  · rintro hmax z ⟨θ, hθ, rfl⟩
    change (star (Complex.exp ((θ₀ : ℂ) * Complex.I)) * b).re ≤
      (star (Complex.exp ((θ : ℂ) * Complex.I)) * b).re
    rw [re_star_exp_mul_eq_cos, re_star_exp_mul_eq_cos]
    exact mul_le_mul_of_nonpos_left (hmax θ hθ) (neg_nonpos.mpr hb_pos.le)

/-- For nonzero `b : ℂ` and angle set `Φ : Finset ℝ`, `exp(θ* * I)` minimizes `Re(bᴴ z)` over
`exp(Φ * I)` if and only if `θ* ∈ Φ` minimizes the geodesic circle distance
`PaperLib.Optimization.circleAngleDist θ (Complex.arg (-b))`. -/
theorem isMinOn_discretePhaseOpt_iff_circleAngleDist {b : ℂ} (hb : b ≠ 0) (Φ : Finset ℝ)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Φ) :
    IsMinOn (fun z : ℂ ↦ (star z * b).re)
        ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' (Φ : Set ℝ))
        (Complex.exp ((θ₀ : ℂ) * Complex.I)) ↔
      ∀ θ ∈ Φ, circleAngleDist θ₀ (Complex.arg (-b)) ≤ circleAngleDist θ (Complex.arg (-b)) := by
  rw [isMinOn_discretePhaseOpt_iff_cos hb Φ hθ₀]
  have h0 := circleAngleDist_properties θ₀ (Complex.arg (-b))
  constructor
  · intro hmax θ hθ
    have hθp := circleAngleDist_properties θ (Complex.arg (-b))
    have hcos : Real.cos (circleAngleDist θ (Complex.arg (-b))) ≤
        Real.cos (circleAngleDist θ₀ (Complex.arg (-b))) := by
      rw [← hθp.2, ← h0.2]; exact hmax θ hθ
    exact (Real.strictAntiOn_cos.le_iff_ge hθp.1 h0.1).mp hcos
  · intro hmin θ hθ
    have hθp := circleAngleDist_properties θ (Complex.arg (-b))
    rw [h0.2, hθp.2]
    exact Real.strictAntiOn_cos.antitoneOn h0.1 hθp.1 (hmin θ hθ)

end PhaseOpt

/-! ### 2. Kullback-Leibler divergence & entropic mirror ascent -/

section EntropicMirrorAscent

/-- Discrete Kullback-Leibler divergence `D_KL(s ‖ s₀) = ∑ i, s i * Real.log (s i / s₀ i)`
(with `0 * log 0 = 0`). Because `Real.log (s i / 0) = 0` in `ℝ`, this real-valued formula is
intended for strictly positive reference distributions `∀ i, 0 < s₀ i`. -/
@[expose] def klDivergence {ι : Type*} [Fintype ι] (s s₀ : ι → ℝ) : ℝ :=
  ∑ i : ι, s i * Real.log (s i / s₀ i)

/-- Defining equation for `PaperLib.Optimization.klDivergence`. -/
theorem klDivergence_def {ι : Type*} [Fintype ι] (s s₀ : ι → ℝ) :
    klDivergence s s₀ = ∑ i : ι, s i * Real.log (s i / s₀ i) := rfl

private lemma kl_summand_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [hb.le]
  · have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hlog' : -Real.log (a / b) ≤ b / a - 1 := by
      rwa [← Real.log_inv, inv_div]
    have hmul := mul_le_mul_of_nonneg_left hlog' ha_pos.le
    rw [mul_neg, mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne'] at hmul
    linarith

private lemma kl_summand_eq_zero_iff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) - a + b = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp at h; linarith
  · have hlog_eq : Real.log (b / a) = b / a - 1 := by
      have h2 : a * (-Real.log (a / b)) = a * (b / a - 1) := by
        rw [mul_neg, mul_sub, mul_one, mul_div_cancel₀ _ ha_pos.ne']; linarith
      have h3 : -Real.log (a / b) = b / a - 1 := mul_left_cancel₀ ha_pos.ne' h2
      rwa [← Real.log_inv, inv_div] at h3
    have hba1 : b / a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hb ha_pos) hne
      linarith
    exact ((div_eq_one_iff_eq ha_pos.ne').mp hba1).symm

/-- **Gibbs nonnegativity** of discrete Kullback-Leibler divergence: for `s₀ > 0` and `s ≥ 0`
satisfying `∑ s = ∑ s₀`, `0 ≤ klDivergence s s₀`. -/
theorem klDivergence_nonneg {ι : Type*} [Fintype ι] {s s₀ : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hs₀ : ∀ i, 0 < s₀ i) (hsum : ∑ i : ι, s i = ∑ i : ι, s₀ i) :
    0 ≤ klDivergence s s₀ := by
  have hid : klDivergence s s₀ = ∑ i : ι, (s i * Real.log (s i / s₀ i) - s i + s₀ i) := by
    rw [klDivergence_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]; ring
  rw [hid]
  exact Finset.sum_nonneg fun i _ ↦ kl_summand_nonneg (s i) (s₀ i) (hs i) (hs₀ i)

/-- **Gibbs definiteness** of discrete Kullback-Leibler divergence: under `s₀ > 0`, `s ≥ 0`, and
`∑ s = ∑ s₀`, `klDivergence s s₀ = 0 ↔ s = s₀`. -/
theorem klDivergence_eq_zero_iff {ι : Type*} [Fintype ι] {s s₀ : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hs₀ : ∀ i, 0 < s₀ i) (hsum : ∑ i : ι, s i = ∑ i : ι, s₀ i) :
    klDivergence s s₀ = 0 ↔ s = s₀ := by
  have hid : klDivergence s s₀ = ∑ i : ι, (s i * Real.log (s i / s₀ i) - s i + s₀ i) := by
    rw [klDivergence_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]; ring
  rw [hid, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ kl_summand_nonneg (s i) (s₀ i) (hs i) (hs₀ i)]
  simp only [Finset.mem_univ, forall_true_left]
  exact ⟨fun h ↦ funext fun i ↦ (kl_summand_eq_zero_iff (s i) (s₀ i) (hs i) (hs₀ i)).mp (h i),
    fun h i ↦ by rw [h]; exact (kl_summand_eq_zero_iff _ _ (hs₀ i).le (hs₀ i)).mpr rfl⟩

/-- Closed-form Kullback-Leibler entropic mirror-ascent step on the scaled simplex `Δ_c`:
`s*(i) = c * s₀(i) * exp(γ * g(i)) / ∑ j, s₀(j) * exp(γ * g(j))`. -/
@[expose] def entropicMirrorAscentStep {ι : Type*} [Fintype ι] (c γ : ℝ) (s₀ g : ι → ℝ)
    (i : ι) : ℝ :=
  c * s₀ i * Real.exp (γ * g i) / ∑ j : ι, s₀ j * Real.exp (γ * g j)

/-- Defining equation for `PaperLib.Optimization.entropicMirrorAscentStep`. -/
theorem entropicMirrorAscentStep_def {ι : Type*} [Fintype ι] (c γ : ℝ) (s₀ g : ι → ℝ) :
    entropicMirrorAscentStep c γ s₀ g = fun i ↦
      c * s₀ i * Real.exp (γ * g i) / ∑ j : ι, s₀ j * Real.exp (γ * g j) := rfl

/-- Evaluation equation for `PaperLib.Optimization.entropicMirrorAscentStep`. -/
@[simp, grind =]
theorem entropicMirrorAscentStep_apply {ι : Type*} [Fintype ι]
    (c γ : ℝ) (s₀ g : ι → ℝ) (i : ι) :
    entropicMirrorAscentStep c γ s₀ g i =
      c * s₀ i * Real.exp (γ * g i) / ∑ j : ι, s₀ j * Real.exp (γ * g j) := rfl

private lemma entropicMirrorAscent_denom_pos {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) {s₀ : ι → ℝ} (hs₀ : ∀ i, 0 < s₀ i) (hsum : ∑ i : ι, s₀ i = c)
    (γ : ℝ) (g : ι → ℝ) :
    0 < ∑ j : ι, s₀ j * Real.exp (γ * g j) := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    linarith
  obtain ⟨i₀⟩ := hne
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hs₀ j).le (Real.exp_pos _).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hs₀ i₀) (Real.exp_pos _)⟩

/-- Positivity, nonnegativity, and simplex-sum invariance of
`PaperLib.Optimization.entropicMirrorAscentStep`. -/
theorem entropicMirrorAscentStep_mem_simplex {ι : Type*} [Fintype ι]
    {c : ℝ} (hc : 0 < c) (γ : ℝ) {s₀ : ι → ℝ} (hs₀ : ∀ i, 0 < s₀ i) (hsum : ∑ i : ι, s₀ i = c)
    (g : ι → ℝ) :
    (∀ i, 0 < entropicMirrorAscentStep c γ s₀ g i) ∧
      (∀ i, 0 ≤ entropicMirrorAscentStep c γ s₀ g i) ∧
      ∑ i : ι, entropicMirrorAscentStep c γ s₀ g i = c := by
  have hden : 0 < ∑ j : ι, s₀ j * Real.exp (γ * g j) :=
    entropicMirrorAscent_denom_pos hc hs₀ hsum γ g
  have hpos : ∀ i, 0 < entropicMirrorAscentStep c γ s₀ g i := fun i ↦
    div_pos (mul_pos (mul_pos hc (hs₀ i)) (Real.exp_pos _)) hden
  refine ⟨hpos, fun i ↦ (hpos i).le, ?_⟩
  simp_rw [entropicMirrorAscentStep_apply, ← Finset.sum_div, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_cancel_right₀ c hden.ne']

/-- **Exact Bregman identity** for KL entropic mirror ascent: for every feasible `s ∈ Δ_c`,
`∑ i, g i * s i - γ⁻¹ * klDivergence s s₀ = (c / γ) * log ((1 / c) * ∑ j, s₀ j * exp(γ g j)) -
γ⁻¹ * klDivergence s s*`. -/
theorem entropicMirrorAscent_bregman_eq {ι : Type*} [Fintype ι]
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {s₀ : ι → ℝ} (hs₀ : ∀ i, 0 < s₀ i)
    (hsum₀ : ∑ i : ι, s₀ i = c) (g : ι → ℝ) {s : ι → ℝ} (hsum_s : ∑ i : ι, s i = c) :
    let sStar := entropicMirrorAscentStep c γ s₀ g;
    (∑ i : ι, g i * s i - γ⁻¹ * klDivergence s s₀) =
      (c / γ) * Real.log ((1 / c) * ∑ j : ι, s₀ j * Real.exp (γ * g j)) -
        γ⁻¹ * klDivergence s sStar := by
  intro sStar
  set Z : ℝ := ∑ j : ι, s₀ j * Real.exp (γ * g j)
  have hZ : 0 < Z := entropicMirrorAscent_denom_pos hc hs₀ hsum₀ γ g
  have hterm : ∀ i : ι,
      g i * s i - γ⁻¹ * (s i * Real.log (s i / s₀ i)) =
        s i * γ⁻¹ * Real.log (Z / c) - γ⁻¹ * (s i * Real.log (s i / sStar i)) := by
    intro i
    rcases eq_or_ne (s i) 0 with h0 | hne
    · simp [h0]
    · have hratio : s i / sStar i = (s i / s₀ i) * ((Z / c) * Real.exp (-(γ * g i))) := by
        simp only [sStar, entropicMirrorAscentStep_apply]
        have he := (Real.exp_pos (γ * g i)).ne'
        rw [Real.exp_neg]; field_simp [hc.ne', (hs₀ i).ne', hZ.ne', he]
        simp [Z]
      have hlog : Real.log (s i / sStar i) =
          Real.log (s i / s₀ i) + Real.log (Z / c) - γ * g i := by
        rw [hratio, Real.log_mul (div_ne_zero hne (hs₀ i).ne')
            (mul_pos (div_pos hZ hc) (Real.exp_pos _)).ne',
          Real.log_mul (div_pos hZ hc).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      rw [hlog]
      have hgi : γ⁻¹ * (s i * (γ * g i)) = g i * s i := by field_simp [hγ.ne']
      calc g i * s i - γ⁻¹ * (s i * Real.log (s i / s₀ i))
          = s i * γ⁻¹ * Real.log (Z / c) -
              γ⁻¹ * (s i * (Real.log (s i / s₀ i) + Real.log (Z / c) - γ * g i)) := by
            rw [mul_sub, mul_add, mul_sub, mul_add, hgi]; ring
        _ = _ := rfl
  have hsum_eq : ∑ i : ι, (g i * s i - γ⁻¹ * (s i * Real.log (s i / s₀ i))) =
      ∑ i : ι, (s i * γ⁻¹ * Real.log (Z / c) - γ⁻¹ * (s i * Real.log (s i / sStar i))) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_s] at hsum_eq
  rw [klDivergence_def, klDivergence_def]
  change (∑ i : ι, g i * s i - γ⁻¹ * ∑ i : ι, s i * Real.log (s i / s₀ i)) =
    (c / γ) * Real.log ((1 / c) * Z) - γ⁻¹ * ∑ i : ι, s i * Real.log (s i / sStar i)
  rw [hsum_eq, show c / γ = c * γ⁻¹ by rw [div_eq_mul_inv],
    show (1 / c) * Z = Z / c by ring]

/-- **Global optimality** of `PaperLib.Optimization.entropicMirrorAscentStep c γ s₀ g` for
maximizing `∑ i, g i * s i - γ⁻¹ * klDivergence s s₀` over
`{s | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = c}`. -/
theorem isMaxOn_entropicMirrorAscentStep {ι : Type*} [Fintype ι]
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {s₀ : ι → ℝ} (hs₀ : ∀ i, 0 < s₀ i)
    (hsum₀ : ∑ i : ι, s₀ i = c) (g : ι → ℝ) :
    IsMaxOn (fun s : ι → ℝ ↦ ∑ i : ι, g i * s i - γ⁻¹ * klDivergence s s₀)
      {s | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = c} (entropicMirrorAscentStep c γ s₀ g) := by
  intro s hs
  set sStar := entropicMirrorAscentStep c γ s₀ g
  have hmem := entropicMirrorAscentStep_mem_simplex hc γ hs₀ hsum₀ g
  have hb₁ := entropicMirrorAscent_bregman_eq hc hγ hs₀ hsum₀ g hs.2
  have hb₂ := entropicMirrorAscent_bregman_eq hc hγ hs₀ hsum₀ g hmem.2.2
  dsimp only at hb₁ hb₂
  have hkl_zero : klDivergence sStar sStar = 0 :=
    (klDivergence_eq_zero_iff hmem.2.1 hmem.1 (by rfl)).mpr rfl
  have hkl_nonneg : 0 ≤ klDivergence s sStar :=
    klDivergence_nonneg hs.1 hmem.1 (hs.2.trans hmem.2.2.symm)
  change (∑ i : ι, g i * s i - γ⁻¹ * klDivergence s s₀) ≤
    (∑ i : ι, g i * sStar i - γ⁻¹ * klDivergence sStar s₀)
  rw [hb₁, hb₂, hkl_zero, mul_zero, sub_zero]
  nlinarith [inv_pos.mpr hγ]

/-- **Uniqueness** of the global maximizer of `∑ i, g i * s i - γ⁻¹ * klDivergence s s₀` over
`{s | (∀ i, 0 ≤ s i) ∧ ∑ i, s i = c}`. -/
theorem eq_entropicMirrorAscentStep_of_isMaxOn {ι : Type*} [Fintype ι]
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {s₀ : ι → ℝ} (hs₀ : ∀ i, 0 < s₀ i)
    (hsum₀ : ∑ i : ι, s₀ i = c) (g : ι → ℝ)
    {s : ι → ℝ} (hs : (∀ i, 0 ≤ s i) ∧ ∑ i, s i = c)
    (hmax : IsMaxOn (fun u : ι → ℝ ↦ ∑ i : ι, g i * u i - γ⁻¹ * klDivergence u s₀)
      {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = c} s) :
    s = entropicMirrorAscentStep c γ s₀ g := by
  set sStar := entropicMirrorAscentStep c γ s₀ g
  have hmem := entropicMirrorAscentStep_mem_simplex hc γ hs₀ hsum₀ g
  have hle : (∑ i : ι, g i * sStar i - γ⁻¹ * klDivergence sStar s₀) ≤
      (∑ i : ι, g i * s i - γ⁻¹ * klDivergence s s₀) := hmax ⟨hmem.2.1, hmem.2.2⟩
  have hb₁ := entropicMirrorAscent_bregman_eq hc hγ hs₀ hsum₀ g hs.2
  have hb₂ := entropicMirrorAscent_bregman_eq hc hγ hs₀ hsum₀ g hmem.2.2
  dsimp only at hb₁ hb₂
  have hkl_zero : klDivergence sStar sStar = 0 :=
    (klDivergence_eq_zero_iff hmem.2.1 hmem.1 (by rfl)).mpr rfl
  have hkl_nonneg : 0 ≤ klDivergence s sStar :=
    klDivergence_nonneg hs.1 hmem.1 (hs.2.trans hmem.2.2.symm)
  rw [hb₁, hb₂, hkl_zero, mul_zero, sub_zero] at hle
  have hkl_s : klDivergence s sStar = 0 := by
    have hprod_nonneg : 0 ≤ γ⁻¹ * klDivergence s sStar :=
      mul_nonneg (inv_nonneg.mpr hγ.le) hkl_nonneg
    have hprod_le : γ⁻¹ * klDivergence s sStar ≤ 0 := by linarith
    exact (mul_eq_zero.mp (le_antisymm hprod_le hprod_nonneg)).resolve_left (inv_ne_zero hγ.ne')
  exact (klDivergence_eq_zero_iff hs.1 hmem.1 (hs.2.trans hmem.2.2.symm)).mp hkl_s

/-- **Closed-form optimal objective value** of KL entropic mirror ascent:
`(c / γ) * Real.log ((1 / c) * ∑ j, s₀ j * Real.exp (γ * g j))`. -/
theorem entropicMirrorAscent_opt_val {ι : Type*} [Fintype ι]
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {s₀ : ι → ℝ} (hs₀ : ∀ i, 0 < s₀ i)
    (hsum₀ : ∑ i : ι, s₀ i = c) (g : ι → ℝ) :
    let sStar := entropicMirrorAscentStep c γ s₀ g;
    (∑ i : ι, g i * sStar i - γ⁻¹ * klDivergence sStar s₀) =
      (c / γ) * Real.log ((1 / c) * ∑ j : ι, s₀ j * Real.exp (γ * g j)) := by
  intro sStar
  have hmem := entropicMirrorAscentStep_mem_simplex hc γ hs₀ hsum₀ g
  have hb := entropicMirrorAscent_bregman_eq hc hγ hs₀ hsum₀ g hmem.2.2
  dsimp only at hb
  have hkl0 : klDivergence sStar sStar = 0 :=
    (klDivergence_eq_zero_iff hmem.2.1 hmem.1 (by rfl)).mpr rfl
  rw [hb, hkl0, mul_zero, sub_zero]

/-- **Uniqueness via optimal objective value**: any point in the simplex attaining the optimal value
`(c / γ) * Real.log ((1 / c) * ∑ j, s₀ j * Real.exp (γ * g j))` equals
`PaperLib.Optimization.entropicMirrorAscentStep c γ s₀ g`. -/
theorem eq_entropicMirrorAscentStep_of_opt_val {ι : Type*} [Fintype ι]
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {s₀ : ι → ℝ} (hs₀ : ∀ i, 0 < s₀ i)
    (hsum₀ : ∑ i : ι, s₀ i = c) (g : ι → ℝ)
    {s : ι → ℝ} (hs : (∀ i, 0 ≤ s i) ∧ ∑ i, s i = c)
    (hval : (∑ i : ι, g i * s i - γ⁻¹ * klDivergence s s₀) =
      (c / γ) * Real.log ((1 / c) * ∑ j : ι, s₀ j * Real.exp (γ * g j))) :
    s = entropicMirrorAscentStep c γ s₀ g := by
  refine eq_entropicMirrorAscentStep_of_isMaxOn hc hγ hs₀ hsum₀ g hs fun u hu ↦ ?_
  have hb := entropicMirrorAscent_bregman_eq hc hγ hs₀ hsum₀ g hu.2
  dsimp only at hb
  have hmem := entropicMirrorAscentStep_mem_simplex hc γ hs₀ hsum₀ g
  have hkl_nonneg : 0 ≤ klDivergence u (entropicMirrorAscentStep c γ s₀ g) :=
    klDivergence_nonneg hu.1 hmem.1 (hu.2.trans hmem.2.2.symm)
  change (∑ i : ι, g i * u i - γ⁻¹ * klDivergence u s₀) ≤
    (∑ i : ι, g i * s i - γ⁻¹ * klDivergence s s₀)
  rw [hb, hval]
  nlinarith [inv_pos.mpr hγ]

end EntropicMirrorAscent

end PaperLib.Optimization
