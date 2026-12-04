module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Unary Index-$m$ Jacobi Theta Series and Finite Weil Unitarity

This module formalizes the $2m$ unary residue-class Jacobi theta series $\theta_{m,\mu}(\tau, z)$
of positive integer index $m \ge 1$ following Eichler and Zagier, *The Theory of Jacobi Forms*
(1985), Chapter I, Section 5, equations (2)--(7).

## Main declarations

- `JacobiForm.indexThetaTerm`, `JacobiForm.indexTheta`, `JacobiForm.indexThetaClass`:
  the unary index-$m$ theta summand, infinite series $\theta_{m,\mu}(\tau, z)$, and its lift
  $\theta_{m,\bar{\mu}}(\tau, z)$ to residue classes $\bar{\mu} \in \mathrm{ZMod}(2m)$.
- `JacobiForm.summable_norm_indexThetaTerm`, `JacobiForm.summable_indexThetaTerm`,
  `JacobiForm.differentiable_indexTheta_z`, `JacobiForm.differentiable_deriv_indexTheta_z`,
  `JacobiForm.deriv_indexTheta_z`, `JacobiForm.deriv_deriv_indexTheta_z`,
  `JacobiForm.mdifferentiable_indexTheta_tau`, `JacobiForm.deriv_indexTheta_tau`:
  unconditional absolute convergence and termwise holomorphy in both $z \in \mathbb{C}$ and
  $\tau \in \mathbb{H}$.
- `JacobiForm.indexTheta_add_two_mul_int`, `JacobiForm.indexThetaClass_intCast`,
  `JacobiForm.indexTheta_neg_mu_neg_z`, `JacobiForm.indexThetaClass_neg`,
  `JacobiForm.indexTheta_add_elliptic`, `JacobiForm.indexThetaClass_add_elliptic`,
  `JacobiForm.indexTheta_add_int`, `JacobiForm.indexTheta_tau_add_one`,
  `JacobiForm.indexThetaClass_tau_add_one`:
  mod-$2m$ periodicity, reflection symmetry, the index-$m$ elliptic transformation law, and the
  fractional modular $T$-translation law.
- `JacobiForm.heat_eq_indexThetaTerm`, `JacobiForm.heat_eq_indexTheta`,
  `JacobiForm.heat_eq_indexThetaClass`:
  the $(1,2)$-heat partial differential equation
  $8\pi i m\,\partial_\tau \theta_{m,\mu} = \partial_z^2 \theta_{m,\mu}$.
- `JacobiForm.integral_indexTheta_mul_exp`, `JacobiForm.integral_indexThetaClass_mul_exp`,
  `JacobiForm.eq_zero_of_sum_indexThetaClass_eq_zero`,
  `JacobiForm.linearIndependent_indexThetaClass`,
  `JacobiForm.not_periodic_indexTheta_coe`, `JacobiForm.not_periodic_indexTheta_one_zero`,
  `JacobiForm.indexTheta_one_zero_I_ne`:
  $[0, 1]$ Fourier mode extraction, $\mathbb{C}$-linear independence of
  $\{\theta_{m,\bar{\mu}}(\tau, \cdot)\}_{\bar{\mu} \in \mathrm{ZMod}(2m)}$, and sharpness of the
  elliptic multiplier under $z \mapsto z + \tau$.
- `JacobiForm.weilDftMatrix`, `JacobiForm.weilDftMatrix_transpose`,
  `JacobiForm.weilDftMatrix_mul_conjTranspose`, `JacobiForm.conjTranspose_mul_weilDftMatrix`,
  `JacobiForm.weilDftMatrix_mem_unitaryGroup`:
  the symmetric unitary finite Weil discrete Fourier transform matrix on $\mathrm{ZMod}(2m)$.
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix MeasureTheory
open scoped Manifold Matrix Real Topology UpperHalfPlane

namespace JacobiForm

/-! ### 1. Definitions of the Unary Index-$m$ Theta Series and Finite Weil Matrix -/

/-- Summand $\exp(2\pi i (((2ms + \mu)^2 / (4m))\tau + (2ms + \mu)z))$ of the unary index-$m$
residue-class Jacobi theta series (`\label{def:index-theta-series}`). -/
def indexThetaTerm (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) : ℂ :=
  Complex.exp
    (2 * Real.pi * Complex.I *
      ((((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
        ((2 * (m : ℤ) * s + μ : ℤ) : ℂ) * z))

/-- Definitional unfolding of `JacobiForm.indexThetaTerm` (`\label{def:index-theta-series}`). -/
theorem indexThetaTerm_def (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    indexThetaTerm m μ τ z s =
      Complex.exp
        (2 * Real.pi * Complex.I *
          ((((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
            ((2 * (m : ℤ) * s + μ : ℤ) : ℂ) * z)) :=
  rfl

/-- Every summand of `indexThetaTerm` is nonzero (`\label{def:index-theta-series}`). -/
@[simp]
theorem indexThetaTerm_ne_zero (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    indexThetaTerm m μ τ z s ≠ 0 :=
  Complex.exp_ne_zero _

/-- At $\mu = 0$ and $s = 0$, the summand `indexThetaTerm` equals $1$
(`\label{def:index-theta-series}`). -/
@[simp]
theorem indexThetaTerm_zero_zero (m : ℕ) (τ : ℍ) (z : ℂ) :
    indexThetaTerm m 0 τ z 0 = 1 := by
  simp [indexThetaTerm]

/-- At $s = 0$ and $z = 0$, `indexThetaTerm` reduces to $\exp(2\pi i (\mu^2 / (4m)) \tau)$
(`\label{def:index-theta-series}`). -/
theorem indexThetaTerm_zero_z_zero_s (m : ℕ) (μ : ℤ) (τ : ℍ) :
    indexThetaTerm m μ τ 0 0 =
      Complex.exp (2 * Real.pi * Complex.I * (((μ : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ))) := by
  simp [indexThetaTerm]

/-- Unary index-$m$ Jacobi theta series $\theta_{m,\mu}(\tau, z) = \sum_{s \in \mathbb{Z}}
\vartheta_{m,\mu}(\tau, z; s)$ (`\label{def:index-theta-series}`). -/
def indexTheta (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) : ℂ :=
  ∑' s : ℤ, indexThetaTerm m μ τ z s

/-- Definitional unfolding of `JacobiForm.indexTheta` (`\label{def:index-theta-series}`). -/
theorem indexTheta_def (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    indexTheta m μ τ z = ∑' s : ℤ, indexThetaTerm m μ τ z s :=
  rfl

/-- Residue-class lift $\theta_{m,\bar{\mu}}(\tau, z)$ for $\bar{\mu} \in \mathrm{ZMod}(2m)$,
defined via the canonical representative `ZMod.val μ` (`\label{def:index-theta-series}`). -/
def indexThetaClass (m : ℕ) (μ : ZMod (2 * m)) (τ : ℍ) (z : ℂ) : ℂ :=
  indexTheta m (μ.val : ℤ) τ z

/-- Definitional unfolding of `JacobiForm.indexThetaClass` (`\label{def:index-theta-series}`). -/
theorem indexThetaClass_def (m : ℕ) (μ : ZMod (2 * m)) (τ : ℍ) (z : ℂ) :
    indexThetaClass m μ τ z = indexTheta m (μ.val : ℤ) τ z :=
  rfl

/-- At the zero residue class, `indexThetaClass` agrees with `indexTheta m 0`
(`\label{def:index-theta-series}`). -/
@[simp]
theorem indexThetaClass_zero (m : ℕ) (τ : ℍ) (z : ℂ) :
    indexThetaClass m 0 τ z = indexTheta m 0 τ z := by
  simp [indexThetaClass]

/-- Finite Weil discrete Fourier transform matrix on $\mathrm{ZMod}(2m)$ with entries
$(1 / \sqrt{2m}) \exp(-2\pi i \mu\nu / (2m))$ (`\label{def:index-theta-series}`). -/
def weilDftMatrix (m : ℕ) : Matrix (ZMod (2 * m)) (ZMod (2 * m)) ℂ :=
  Matrix.of fun μ ν ↦
    ((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) *
      Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * (((μ.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ))))

/-- Entrywise formula for `JacobiForm.weilDftMatrix` (`\label{def:index-theta-series}`). -/
@[simp]
theorem weilDftMatrix_apply (m : ℕ) (μ ν : ZMod (2 * m)) :
    weilDftMatrix m μ ν =
      ((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) *
        Complex.exp
          (-2 * (Real.pi : ℂ) * Complex.I * (((μ.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ)))) :=
  rfl

/-- First-row entries of `weilDftMatrix` equal $1 / \sqrt{2m}$
(`\label{def:index-theta-series}`). -/
theorem weilDftMatrix_zero_left (m : ℕ) (ν : ZMod (2 * m)) :
    weilDftMatrix m 0 ν = ((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) := by simp [weilDftMatrix]

/-- First-column entries of `weilDftMatrix` equal $1 / \sqrt{2m}$
(`\label{def:index-theta-series}`). -/
theorem weilDftMatrix_zero_right (m : ℕ) (μ : ZMod (2 * m)) :
    weilDftMatrix m μ 0 = ((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) := by simp [weilDftMatrix]

/-! ### 2. Gaussian Norm Bounds, Unconditional Summability, and Joint Holomorphy -/

private lemma norm_indexThetaTerm_eq (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    ‖indexThetaTerm m μ τ z s‖ =
      Real.exp
        (-Real.pi * ((2 * (m : ℝ) * (s : ℝ) + (μ : ℝ)) ^ 2 / (2 * (m : ℝ))) * τ.im -
          2 * Real.pi * (2 * (m : ℝ) * (s : ℝ) + (μ : ℝ)) * z.im) := by
  rw [indexThetaTerm, Complex.norm_exp]
  congr 1
  set rR : ℝ := 2 * (m : ℝ) * (s : ℝ) + (μ : ℝ)
  have hrC : ((2 * (m : ℤ) * s + μ : ℤ) : ℂ) = (rR : ℂ) := by
    simp [rR]
  have hrew :
      2 * (Real.pi : ℂ) * Complex.I *
          ((((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
            ((2 * (m : ℤ) * s + μ : ℤ) : ℂ) * z) =
        ((Real.pi * (rR ^ 2 / (2 * (m : ℝ))) : ℝ) : ℂ) * (τ : ℂ) * Complex.I +
          ((2 * Real.pi * rR : ℝ) : ℂ) * z * Complex.I := by
    rw [hrC]
    push_cast
    ring
  rw [hrew, Complex.add_re, Complex.mul_I_re, Complex.im_ofReal_mul, UpperHalfPlane.coe_im,
    Complex.mul_I_re, Complex.im_ofReal_mul]
  ring

private lemma exists_summable_majorant_indexThetaTerm {m : ℕ} (hm : 0 < m) (μ : ℤ)
    {T : ℝ} (hT : 0 < T) (S : ℝ) (k : ℕ) :
    ∃ u : ℤ → ℝ, Summable u ∧
      ∀ (s : ℤ) (τ : ℍ) (z : ℂ),
        T ≤ τ.im → |z.im| ≤ S →
          |2 * (m : ℝ) * (s : ℝ) + (μ : ℝ)| ^ k * ‖indexThetaTerm m μ τ z s‖ ≤ u s := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set C₀ : ℝ := Real.pi * T * ((μ : ℝ) ^ 2 / (2 * (m : ℝ))) + 2 * Real.pi * |(μ : ℝ)| * S
  set M : ℝ := 2 * (m : ℝ) + |(μ : ℝ)| + 1
  have hTm : 0 < T * (m : ℝ) := mul_pos hT hmR
  let g : ℕ → ℤ → ℝ := fun j s ↦
    |(s : ℝ)| ^ j * Real.exp (-Real.pi * (T * (m : ℝ) * (s : ℝ) ^ 2 -
      2 * (2 * (m : ℝ) * S) * |(s : ℝ)|))
  have hg_sum : ∀ j : ℕ, Summable (g j) := by
    intro j
    refine (summable_pow_mul_jacobiTheta₂_term_bound (2 * (m : ℝ) * S) hTm j).congr ?_
    intro s
    simp [g, Int.cast_abs]
  let u : ℤ → ℝ := fun s ↦
    M ^ k * Real.exp C₀ *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * g j s
  have hu_sum : Summable u := by
    refine Summable.mul_left (M ^ k * Real.exp C₀) ?_
    refine summable_sum fun j _ ↦ ?_
    exact (hg_sum j).mul_left (k.choose j : ℝ)
  refine ⟨u, hu_sum, ?_⟩
  intro s τ z hτ hz
  set r : ℝ := 2 * (m : ℝ) * (s : ℝ) + (μ : ℝ)
  have hr_abs : |r| ≤ M * (1 + |(s : ℝ)|) := by
    have htri : |r| ≤ |2 * (m : ℝ) * (s : ℝ)| + |(μ : ℝ)| := abs_add_le _ _
    have hmul : |2 * (m : ℝ) * (s : ℝ)| = 2 * (m : ℝ) * |(s : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_nonneg (s : ℝ), abs_nonneg (μ : ℝ)]
  have hr_pow : |r| ^ k ≤ M ^ k * (1 + |(s : ℝ)|) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hr_abs k
  have hquad_num : (2 * (m : ℝ) * (s : ℝ)) ^ 2 ≤ 2 * r ^ 2 + 2 * (μ : ℝ) ^ 2 := by
    have hsq : 0 ≤ (2 * (m : ℝ) * (s : ℝ) + 2 * (μ : ℝ)) ^ 2 := sq_nonneg _
    nlinarith [show r = 2 * (m : ℝ) * (s : ℝ) + (μ : ℝ) from rfl]
  have hquad : (m : ℝ) * (s : ℝ) ^ 2 - (μ : ℝ) ^ 2 / (2 * (m : ℝ)) ≤ r ^ 2 / (2 * (m : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hquad_num (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ))
    have hleft : (2 * (m : ℝ) * (s : ℝ)) ^ 2 / (4 * (m : ℝ)) = (m : ℝ) * (s : ℝ) ^ 2 := by
      field_simp [hmR.ne']
      ring
    have hright :
        (2 * r ^ 2 + 2 * (μ : ℝ) ^ 2) / (4 * (m : ℝ)) =
          r ^ 2 / (2 * (m : ℝ)) + (μ : ℝ) ^ 2 / (2 * (m : ℝ)) := by
      field_simp [hmR.ne']
      ring
    linarith
  have htau_le :
      -Real.pi * (r ^ 2 / (2 * (m : ℝ))) * τ.im ≤
        -Real.pi * (T * (m : ℝ) * (s : ℝ) ^ 2) +
          Real.pi * T * ((μ : ℝ) ^ 2 / (2 * (m : ℝ))) := by
    have hr_nn : 0 ≤ r ^ 2 / (2 * (m : ℝ)) := by positivity
    have h1 : T * (r ^ 2 / (2 * (m : ℝ))) ≤ τ.im * (r ^ 2 / (2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_right hτ hr_nn
    have h2 : Real.pi * (T * (r ^ 2 / (2 * (m : ℝ)))) ≤
        Real.pi * (τ.im * (r ^ 2 / (2 * (m : ℝ)))) :=
      mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    have h3 : Real.pi * T * ((m : ℝ) * (s : ℝ) ^ 2 - (μ : ℝ) ^ 2 / (2 * (m : ℝ))) ≤
        Real.pi * T * (r ^ 2 / (2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hquad (by positivity)
    linarith
  have hlin_le :
      -2 * Real.pi * r * z.im ≤
        2 * Real.pi * (2 * (m : ℝ) * S) * |(s : ℝ)| + 2 * Real.pi * |(μ : ℝ)| * S := by
    have habs1 : -(r * z.im) ≤ |r * z.im| := neg_le_abs _
    rw [abs_mul] at habs1
    have habs2 : |r| * |z.im| ≤ (2 * (m : ℝ) * |(s : ℝ)| + |(μ : ℝ)|) * S := by
      have hr_tri : |r| ≤ 2 * (m : ℝ) * |(s : ℝ)| + |(μ : ℝ)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul hr_tri hz (abs_nonneg _) (by positivity)
    have hprod : -2 * Real.pi * r * z.im ≤
        2 * Real.pi * ((2 * (m : ℝ) * |(s : ℝ)| + |(μ : ℝ)|) * S) := by
      have hnonneg : 0 ≤ 2 * Real.pi := by positivity
      nlinarith
    linarith
  have hnorm_le :
      ‖indexThetaTerm m μ τ z s‖ ≤
        Real.exp C₀ *
          Real.exp (-Real.pi * (T * (m : ℝ) * (s : ℝ) ^ 2 -
            2 * (2 * (m : ℝ) * S) * |(s : ℝ)|)) := by
    rw [norm_indexThetaTerm_eq, ← Real.exp_add, Real.exp_le_exp]
    dsimp only [r, C₀] at htau_le hlin_le ⊢
    linarith
  have hcomb :
      |r| ^ k * ‖indexThetaTerm m μ τ z s‖ ≤
        M ^ k * (1 + |(s : ℝ)|) ^ k *
          (Real.exp C₀ *
            Real.exp (-Real.pi * (T * (m : ℝ) * (s : ℝ) ^ 2 -
              2 * (2 * (m : ℝ) * S) * |(s : ℝ)|))) :=
    mul_le_mul hr_pow hnorm_le (norm_nonneg _) (by positivity)
  refine hcomb.trans_eq ?_
  have hbinom :
      (1 + |(s : ℝ)|) ^ k = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |(s : ℝ)| ^ j := by
    rw [add_comm 1 |(s : ℝ)|, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one]
    ring
  dsimp only [u, g]
  rw [hbinom, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Unconditional summability of the norm series `s ↦ ‖indexThetaTerm m μ τ z s‖` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem summable_norm_indexThetaTerm {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    Summable (fun s : ℤ ↦ ‖indexThetaTerm m μ τ z s‖) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_indexThetaTerm hm μ τ.im_pos |z.im| 0
  refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  simpa using hle s τ z le_rfl le_rfl

/-- Unconditional absolute summability of `indexThetaTerm m μ τ z` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem summable_indexThetaTerm {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    Summable (indexThetaTerm m μ τ z) :=
  (summable_norm_indexThetaTerm hm μ τ z).of_norm

private lemma hasDerivAt_indexThetaTerm_z (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    HasDerivAt (fun w : ℂ ↦ indexThetaTerm m μ τ w s)
      ((2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
        indexThetaTerm m μ τ z s) z := by
  set rC : ℂ := ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)
  set c₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ((rC ^ 2 / (4 * (m : ℂ))) * (τ : ℂ))
  set c₁ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * rC
  have hfun : (fun w : ℂ ↦ indexThetaTerm m μ τ w s) = fun w : ℂ ↦ Complex.exp (c₀ + c₁ * w) := by
    ext w
    simp only [indexThetaTerm, rC, c₀, c₁]
    congr 1
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w) c₁ z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
  convert hlin.cexp using 1
  simp only [indexThetaTerm, rC, c₀, c₁]
  ring_nf

private lemma deriv_indexThetaTerm_z_eq (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    deriv (fun w : ℂ ↦ indexThetaTerm m μ τ w s) z =
      (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
        indexThetaTerm m μ τ z s :=
  (hasDerivAt_indexThetaTerm_z m μ τ z s).deriv

private lemma hasDerivAt_deriv_indexThetaTerm_z (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    HasDerivAt (deriv (fun w : ℂ ↦ indexThetaTerm m μ τ w s))
      ((2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) ^ 2 *
        indexThetaTerm m μ τ z s) z := by
  have hfun : deriv (fun w : ℂ ↦ indexThetaTerm m μ τ w s) =
      fun w : ℂ ↦
        (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
          indexThetaTerm m μ τ w s := by
    ext w
    exact deriv_indexThetaTerm_z_eq m μ τ w s
  rw [hfun]
  convert (hasDerivAt_indexThetaTerm_z m μ τ z s).const_mul
    (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) using 1
  ring

private lemma isOpen_strip (R : ℝ) : IsOpen {w : ℂ | |w.im| < R} :=
  isOpen_lt (_root_.continuous_abs.comp Complex.continuous_im) continuous_const

private lemma isPreconnected_strip (R : ℝ) : IsPreconnected {w : ℂ | |w.im| < R} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [show (a • x + b • y).im = a * x.im + b * y.im by
    simp [Complex.add_im, Complex.real_smul, Complex.mul_im]]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb,
      show a * R + b * R = R by linear_combination R * hab]

private lemma norm_two_pi_I_linear_eq (m : ℕ) (μ s : ℤ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)‖ =
      2 * Real.pi * |2 * (m : ℝ) * (s : ℝ) + (μ : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  push_cast
  rfl

/-- Termwise first `z`-derivative of `indexTheta` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem hasDerivAt_indexTheta_z {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    HasDerivAt (indexTheta m μ τ)
      (∑' s : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
          indexThetaTerm m μ τ z s) z := by
  set R : ℝ := |z.im| + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_indexThetaTerm hm μ τ.im_pos R 1
  have hzU : z ∈ {w : ℂ | |w.im| < R} := by simp [R]
  have hbound : ∀ (s : ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < R} →
      ‖(2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
        indexThetaTerm m μ τ w s‖ ≤ (2 * Real.pi) * u s := by
    intro s w hw
    rw [norm_mul, norm_two_pi_I_linear_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa using hle s τ w le_rfl hw.le
  rw [show indexTheta m μ τ = fun w : ℂ ↦ ∑' s : ℤ, indexThetaTerm m μ τ w s from rfl]
  exact hasDerivAt_tsum_of_isPreconnected (hu.mul_left (2 * Real.pi)) (isOpen_strip R)
    (isPreconnected_strip R) (fun s w _ ↦ hasDerivAt_indexThetaTerm_z m μ τ w s) hbound hzU
    (summable_indexThetaTerm hm μ τ z) hzU

/-- Entire holomorphy of `z ↦ indexTheta m μ τ z` on $\mathbb{C}$ for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem differentiable_indexTheta_z {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) :
    Differentiable ℂ (indexTheta m μ τ) :=
  fun z ↦ (hasDerivAt_indexTheta_z hm μ τ z).differentiableAt

/-- Explicit series formula for $\partial_z \theta_{m,\mu}(\tau, z)$ when $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem deriv_indexTheta_z {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    deriv (indexTheta m μ τ) z =
      ∑' s : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
          indexThetaTerm m μ τ z s :=
  (hasDerivAt_indexTheta_z hm μ τ z).deriv

/-- Summability of the first `z`-derivative series of `indexTheta` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem summable_indexTheta_z_deriv_term {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    Summable (fun s : ℤ ↦
      (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
        indexThetaTerm m μ τ z s) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_indexThetaTerm hm μ τ.im_pos |z.im| 1
  refine (hu.mul_left (2 * Real.pi)).of_norm_bounded fun s ↦ ?_
  rw [norm_mul, norm_two_pi_I_linear_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using hle s τ z le_rfl le_rfl

/-- Termwise second `z`-derivative of `indexTheta` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem hasDerivAt_deriv_indexTheta_z {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    HasDerivAt (deriv (indexTheta m μ τ))
      (∑' s : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) ^ 2 *
          indexThetaTerm m μ τ z s) z := by
  set R : ℝ := |z.im| + 1
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_indexThetaTerm hm μ τ.im_pos R 2
  have hzU : z ∈ {w : ℂ | |w.im| < R} := by simp [R]
  have hderiv_eq : deriv (indexTheta m μ τ) =
      fun w : ℂ ↦ ∑' s : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
          indexThetaTerm m μ τ w s :=
    funext (deriv_indexTheta_z hm μ τ)
  have hterm_deriv : ∀ (s : ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < R} →
      HasDerivAt
        (fun y : ℂ ↦
          (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) *
            indexThetaTerm m μ τ y s)
        ((2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) ^ 2 *
          indexThetaTerm m μ τ w s) w := by
    intro s w _
    convert (hasDerivAt_indexThetaTerm_z m μ τ w s).const_mul
      (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) using 1
    ring
  have hbound : ∀ (s : ℤ) (w : ℂ), w ∈ {w : ℂ | |w.im| < R} →
      ‖(2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) ^ 2 *
        indexThetaTerm m μ τ w s‖ ≤ (2 * Real.pi) ^ 2 * u s := by
    intro s w hw
    rw [norm_mul, norm_pow, norm_two_pi_I_linear_eq, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hle s τ w le_rfl hw.le) (by positivity)
  rw [hderiv_eq]
  exact hasDerivAt_tsum_of_isPreconnected (hu.mul_left ((2 * Real.pi) ^ 2)) (isOpen_strip R)
    (isPreconnected_strip R) hterm_deriv hbound hzU
    (summable_indexTheta_z_deriv_term hm μ τ z) hzU

/-- Entire holomorphy of `deriv (indexTheta m μ τ)` on $\mathbb{C}$ for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem differentiable_deriv_indexTheta_z {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) :
    Differentiable ℂ (deriv (indexTheta m μ τ)) :=
  fun z ↦ (hasDerivAt_deriv_indexTheta_z hm μ τ z).differentiableAt

/-- Explicit series formula for $\partial_z^2 \theta_{m,\mu}(\tau, z)$ when $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem deriv_deriv_indexTheta_z {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    deriv (deriv (indexTheta m μ τ)) z =
      ∑' s : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) ^ 2 *
          indexThetaTerm m μ τ z s :=
  (hasDerivAt_deriv_indexTheta_z hm μ τ z).deriv

/-- Summability of the second `z`-derivative series of `indexTheta` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem summable_indexTheta_z_deriv2_term {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    Summable (fun s : ℤ ↦
      (2 * (Real.pi : ℂ) * Complex.I * ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)) ^ 2 *
        indexThetaTerm m μ τ z s) := by
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_indexThetaTerm hm μ τ.im_pos |z.im| 2
  refine (hu.mul_left ((2 * Real.pi) ^ 2)).of_norm_bounded fun s ↦ ?_
  rw [norm_mul, norm_pow, norm_two_pi_I_linear_eq, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle s τ z le_rfl le_rfl) (by positivity)

private lemma hasDerivAt_indexThetaTerm_tau (m : ℕ) (μ : ℤ) {w : ℂ} (hw : 0 < w.im)
    (z : ℂ) (s : ℤ) :
    HasDerivAt (fun u : ℂ ↦ indexThetaTerm m μ (UpperHalfPlane.ofComplex u) z s)
      ((2 * (Real.pi : ℂ) * Complex.I *
          (((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)))) *
        indexThetaTerm m μ (UpperHalfPlane.ofComplex w) z s) w := by
  set rC : ℂ := ((2 * (m : ℤ) * s + μ : ℤ) : ℂ)
  set a₁ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (rC ^ 2 / (4 * (m : ℂ)))
  set a₀ : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (rC * z)
  have hev : (fun u : ℂ ↦ indexThetaTerm m μ (UpperHalfPlane.ofComplex u) z s) =ᶠ[𝓝 w]
      fun u : ℂ ↦ Complex.exp (a₁ * u + a₀) := by
    filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex hw] with u hu
    simp only [Function.comp_apply, id_eq] at hu
    simp only [indexThetaTerm, hu, rC, a₁, a₀]
    congr 1
    ring
  have hlin : HasDerivAt (fun u : ℂ ↦ a₁ * u + a₀) a₁ w := by
    simpa using ((hasDerivAt_id w).const_mul a₁).add_const a₀
  have hexp : HasDerivAt (fun u : ℂ ↦ Complex.exp (a₁ * u + a₀))
      (a₁ * Complex.exp (a₁ * w + a₀)) w := by
    convert hlin.cexp using 1
    ring
  convert hexp.congr_of_eventuallyEq hev using 1
  rw [hev.eq_of_nhds]

private lemma isOpen_upperSlice (T : ℝ) : IsOpen {w : ℂ | T < w.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma isPreconnected_upperSlice (T : ℝ) : IsPreconnected {w : ℂ | T < w.im} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [show (a • x + b • y).im = a * x.im + b * y.im by
    simp [Complex.add_im, Complex.real_smul, Complex.mul_im]]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb,
      show a * T + b * T = T by linear_combination T * hab]

/-- Termwise complex `τ`-derivative of `indexTheta` composed with `UpperHalfPlane.ofComplex`
for $m > 0$ (`\label{prop:index-theta-convergence}`). -/
theorem hasDerivAt_indexTheta_tau {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ indexTheta m μ (UpperHalfPlane.ofComplex w) z)
      (∑' s : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I *
            (((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)))) *
          indexThetaTerm m μ τ z s) (τ : ℂ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set T : ℝ := τ.im / 2
  have hT : 0 < T := half_pos τ.im_pos
  obtain ⟨u, hu, hle⟩ := exists_summable_majorant_indexThetaTerm hm μ hT |z.im| 2
  have hτU : (τ : ℂ) ∈ {w : ℂ | T < w.im} := by
    simp only [Set.mem_ofPred_eq, UpperHalfPlane.coe_im, T]
    linarith [τ.im_pos]
  set C : ℝ := Real.pi / (2 * (m : ℝ))
  have hC : 0 ≤ C := by positivity
  have hterm : ∀ (s : ℤ) (w : ℂ), w ∈ {w : ℂ | T < w.im} →
      HasDerivAt (fun y : ℂ ↦ indexThetaTerm m μ (UpperHalfPlane.ofComplex y) z s)
        ((2 * (Real.pi : ℂ) * Complex.I *
            (((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)))) *
          indexThetaTerm m μ (UpperHalfPlane.ofComplex w) z s) w := by
    intro s w hw
    exact hasDerivAt_indexThetaTerm_tau m μ (hT.trans hw) z s
  have hbound : ∀ (s : ℤ) (w : ℂ), w ∈ {w : ℂ | T < w.im} →
      ‖(2 * (Real.pi : ℂ) * Complex.I *
            (((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)))) *
          indexThetaTerm m μ (UpperHalfPlane.ofComplex w) z s‖ ≤ C * u s := by
    intro s w hw
    have hw0 : 0 < w.im := hT.trans hw
    have hw_im : (UpperHalfPlane.ofComplex w).im = w.im := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw0]
      rfl
    have hwT : T ≤ (UpperHalfPlane.ofComplex w).im := by
      rw [hw_im]
      exact hw.le
    have hcoef :
        ‖2 * (Real.pi : ℂ) * Complex.I *
            (((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)))‖ =
          C * |2 * (m : ℝ) * (s : ℝ) + (μ : ℝ)| ^ 2 := by
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_two,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        show ‖(4 : ℂ)‖ = 4 by norm_num, Complex.norm_natCast]
      dsimp only [C]
      push_cast
      field_simp [hmR.ne']
      ring
    rw [norm_mul, hcoef, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact hle s (UpperHalfPlane.ofComplex w) z hwT le_rfl
  have hsum0 :
      Summable (fun s : ℤ ↦ indexThetaTerm m μ (UpperHalfPlane.ofComplex (τ : ℂ)) z s) := by
    rw [UpperHalfPlane.ofComplex_apply]
    exact summable_indexThetaTerm hm μ τ z
  have hd := hasDerivAt_tsum_of_isPreconnected (hu.mul_left C) (isOpen_upperSlice T)
    (isPreconnected_upperSlice T) hterm hbound hτU hsum0 hτU
  rw [UpperHalfPlane.ofComplex_apply] at hd
  exact hd

/-- Holomorphy of `τ ↦ indexTheta m μ τ z` as a manifold map `ℍ → ℂ` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem mdifferentiable_indexTheta_tau {m : ℕ} (hm : 0 < m) (μ : ℤ) (z : ℂ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ indexTheta m μ τ z) := by
  intro τ
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  exact (hasDerivAt_indexTheta_tau hm μ τ z).differentiableAt

/-- Explicit series formula for $\partial_\tau \theta_{m,\mu}(\tau, z)$ when $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem deriv_indexTheta_tau {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    deriv (fun w : ℂ ↦ indexTheta m μ (UpperHalfPlane.ofComplex w) z) (τ : ℂ) =
      ∑' s : ℤ,
        (2 * (Real.pi : ℂ) * Complex.I *
            (((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ)))) *
          indexThetaTerm m μ τ z s :=
  (hasDerivAt_indexTheta_tau hm μ τ z).deriv

/-! ### 3. Mod-$2m$ Periodicity, Reflection, Elliptic Law, and $T$-Transformation -/

/-- Shifting $\mu$ by $2mk$ shifts the summation index $s$ by $k$ in `indexThetaTerm`
(`\label{thm:index-theta-transformations}`). -/
theorem indexThetaTerm_add_two_mul_int (m : ℕ) (μ k : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    indexThetaTerm m (μ + 2 * (m : ℤ) * k) τ z s = indexThetaTerm m μ τ z (s + k) := by
  simp only [indexThetaTerm]
  have hlin : (2 * (m : ℤ) * s + (μ + 2 * (m : ℤ) * k) : ℤ) = 2 * (m : ℤ) * (s + k) + μ := by
    ring
  rw [hlin]

/-- Periodicity of `indexTheta m μ τ z` in $\mu$ modulo $2m$
(`\label{thm:index-theta-transformations}`). -/
theorem indexTheta_add_two_mul_int (m : ℕ) (μ k : ℤ) (τ : ℍ) (z : ℂ) :
    indexTheta m (μ + 2 * (m : ℤ) * k) τ z = indexTheta m μ τ z := by
  rw [indexTheta, indexTheta]
  simp_rw [indexThetaTerm_add_two_mul_int]
  exact (Equiv.addRight k).tsum_eq (indexThetaTerm m μ τ z)

/-- The residue-class lift `indexThetaClass` agrees with `indexTheta` on every integer cast
when $m > 0$ (`\label{thm:index-theta-transformations}`). -/
@[simp]
theorem indexThetaClass_intCast {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    indexThetaClass m (μ : ZMod (2 * m)) τ z = indexTheta m μ τ z := by
  have hNe : NeZero (2 * m) := ⟨by omega⟩
  rw [indexThetaClass]
  have hval : (((μ : ZMod (2 * m)).val : ℕ) : ℤ) = μ % (2 * (m : ℤ)) := by
    simpa [Nat.cast_mul] using ZMod.val_intCast (n := 2 * m) μ
  have hdecomp : μ = ((μ : ZMod (2 * m)).val : ℤ) + 2 * (m : ℤ) * (μ / (2 * (m : ℤ))) := by
    rw [hval]
    have hdiv := Int.emod_add_mul_ediv μ (2 * (m : ℤ))
    linarith
  conv_rhs => rw [hdecomp]
  exact (indexTheta_add_two_mul_int m ((μ : ZMod (2 * m)).val : ℤ)
    (μ / (2 * (m : ℤ))) τ z).symm

/-- Natural-number cast compatibility for `indexThetaClass` when $m > 0$
(`\label{thm:index-theta-transformations}`). -/
@[simp]
theorem indexThetaClass_natCast {m : ℕ} (hm : 0 < m) (μ : ℕ) (τ : ℍ) (z : ℂ) :
    indexThetaClass m (μ : ZMod (2 * m)) τ z = indexTheta m (μ : ℤ) τ z := by
  simpa using indexThetaClass_intCast hm (μ : ℤ) τ z

/-- Entire holomorphy of `z ↦ indexThetaClass m μ τ z` for $m > 0$
(`\label{prop:index-theta-convergence}`). -/
theorem differentiable_indexThetaClass_z {m : ℕ} (hm : 0 < m) (μ : ZMod (2 * m)) (τ : ℍ) :
    Differentiable ℂ (indexThetaClass m μ τ) :=
  differentiable_indexTheta_z hm (μ.val : ℤ) τ

/-- Termwise reflection symmetry of `indexThetaTerm` under $(\mu, z, s) \mapsto (-\mu, -z, -s)$
(`\label{thm:index-theta-transformations}`). -/
theorem indexThetaTerm_neg_mu_neg_z (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    indexThetaTerm m (-μ) τ (-z) (-s) = indexThetaTerm m μ τ z s := by
  simp only [indexThetaTerm]
  congr 1
  push_cast
  ring

/-- Simultaneous reflection symmetry $\theta_{m,-\mu}(\tau, -z) = \theta_{m,\mu}(\tau, z)$
(`\label{thm:index-theta-transformations}`). -/
theorem indexTheta_neg_mu_neg_z (m : ℕ) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    indexTheta m (-μ) τ (-z) = indexTheta m μ τ z := by
  rw [indexTheta, indexTheta, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun s ↦ ?_
  exact indexThetaTerm_neg_mu_neg_z m μ τ z s

/-- Simultaneous reflection symmetry $\theta_{m,-\bar{\mu}}(\tau, -z) =
\theta_{m,\bar{\mu}}(\tau, z)$ on $\mathrm{ZMod}(2m)$ for $m > 0$
(`\label{thm:index-theta-transformations}`). -/
theorem indexThetaClass_neg {m : ℕ} (hm : 0 < m) (μ : ZMod (2 * m)) (τ : ℍ) (z : ℂ) :
    indexThetaClass m (-μ) τ (-z) = indexThetaClass m μ τ z := by
  have hNe : NeZero (2 * m) := ⟨by omega⟩
  have hcast : (-μ : ZMod (2 * m)) = (((-(μ.val : ℤ)) : ℤ) : ZMod (2 * m)) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, indexThetaClass_intCast hm, indexTheta_neg_mu_neg_z, indexThetaClass_def]

/-- Exact index-$m$ elliptic transformation law for `indexTheta` (`Eichler–Zagier Ch. I §5`,
`\label{thm:index-theta-transformations}`). -/
theorem indexTheta_add_elliptic {m : ℕ} (hm : 0 < m) (μ lam nu : ℤ) (τ : ℍ) (z : ℂ) :
    indexTheta m μ τ (z + (lam : ℂ) * (τ : ℂ) + (nu : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * indexTheta m μ τ z := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set factor : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
    ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z))
  have hterm : ∀ s : ℤ,
      indexThetaTerm m μ τ (z + (lam : ℂ) * (τ : ℂ) + (nu : ℂ)) s =
        factor * indexThetaTerm m μ τ z (s + lam) := by
    intro s
    set r : ℤ := 2 * (m : ℤ) * s + μ
    have hr_shift : (2 * (m : ℤ) * (s + lam) + μ : ℤ) = r + 2 * (m : ℤ) * lam := by
      dsimp only [r]
      ring
    have halg :
        2 * (Real.pi : ℂ) * Complex.I *
            (((r : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
              (r : ℂ) * (z + (lam : ℂ) * (τ : ℂ) + (nu : ℂ))) =
          (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
              ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((((r + 2 * (m : ℤ) * lam : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
                ((r + 2 * (m : ℤ) * lam : ℤ) : ℂ) * z)) +
            ((r * nu : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hmC]
      ring
    simp only [indexThetaTerm, factor]
    rw [hr_shift]
    dsimp only [r] at halg
    rw [halg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  rw [indexTheta, indexTheta]
  simp_rw [hterm]
  rw [tsum_mul_left]
  exact congrArg (factor * ·) ((Equiv.addRight lam).tsum_eq (indexThetaTerm m μ τ z))

/-- Exact index-$m$ elliptic transformation law for `indexThetaClass` when $m > 0$
(`\label{thm:index-theta-transformations}`). -/
theorem indexThetaClass_add_elliptic {m : ℕ} (hm : 0 < m) (μ : ZMod (2 * m)) (lam nu : ℤ)
    (τ : ℍ) (z : ℂ) :
    indexThetaClass m μ τ (z + (lam : ℂ) * (τ : ℂ) + (nu : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * indexThetaClass m μ τ z :=
  indexTheta_add_elliptic hm (μ.val : ℤ) lam nu τ z

/-- Integer translation periodicity $\theta_{m,\mu}(\tau, z + \nu) = \theta_{m,\mu}(\tau, z)$
for $\nu \in \mathbb{Z}$ and $m > 0$ (`\label{thm:index-theta-transformations}`). -/
theorem indexTheta_add_int {m : ℕ} (hm : 0 < m) (μ nu : ℤ) (τ : ℍ) (z : ℂ) :
    indexTheta m μ τ (z + (nu : ℂ)) = indexTheta m μ τ z := by
  simpa using indexTheta_add_elliptic hm μ 0 nu τ z

/-- Fractional modular $T$-translation law $\theta_{m,\mu}(\tau + 1, z) =
\exp(2\pi i \mu^2 / (4m)) \theta_{m,\mu}(\tau, z)$ for $m > 0$
(`\label{thm:index-theta-transformations}`). -/
theorem indexTheta_tau_add_one {m : ℕ} (hm : 0 < m) (μ : ℤ) {τ τ' : ℍ}
    (hτ : (τ' : ℂ) = (τ : ℂ) + 1) (z : ℂ) :
    indexTheta m μ τ' z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((μ : ℂ) ^ 2 / (4 * (m : ℂ)))) *
        indexTheta m μ τ z := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set phase : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((μ : ℂ) ^ 2 / (4 * (m : ℂ))))
  have hterm : ∀ s : ℤ, indexThetaTerm m μ τ' z s = phase * indexThetaTerm m μ τ z s := by
    intro s
    set q : ℤ := (m : ℤ) * s ^ 2 + s * μ
    have halg :
        2 * (Real.pi : ℂ) * Complex.I *
            ((((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) * ((τ : ℂ) + 1) +
              ((2 * (m : ℤ) * s + μ : ℤ) : ℂ) * z) =
          (2 * (Real.pi : ℂ) * Complex.I * ((μ : ℂ) ^ 2 / (4 * (m : ℂ))) +
            2 * (Real.pi : ℂ) * Complex.I *
              ((((2 * (m : ℤ) * s + μ : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ) +
                ((2 * (m : ℤ) * s + μ : ℤ) : ℂ) * z)) +
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [q]
      push_cast
      field_simp [hmC]
      ring
    simp only [indexThetaTerm, hτ, phase]
    rw [halg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  rw [indexTheta, indexTheta]
  simp_rw [hterm]
  exact tsum_mul_left

/-- Fractional modular $T$-translation law for `indexThetaClass` when $m > 0$
(`\label{thm:index-theta-transformations}`). -/
theorem indexThetaClass_tau_add_one {m : ℕ} (hm : 0 < m) (μ : ZMod (2 * m)) {τ τ' : ℍ}
    (hτ : (τ' : ℂ) = (τ : ℂ) + 1) (z : ℂ) :
    indexThetaClass m μ τ' z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((μ.val : ℕ) : ℂ) ^ 2 / (4 * (m : ℂ)))) *
        indexThetaClass m μ τ z := by
  simpa [indexThetaClass] using indexTheta_tau_add_one hm (μ.val : ℤ) hτ z

/-! ### 4. The $(1, 2)$-Heat Partial Differential Equation -/

/-- Termwise $(1, 2)$-heat PDE $8\pi i m\,\partial_\tau \vartheta_{m,\mu} =
\partial_z^2 \vartheta_{m,\mu}$ for $m > 0$ (`\label{thm:index-theta-heat}`). -/
theorem heat_eq_indexThetaTerm {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) (s : ℤ) :
    8 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        deriv (fun w : ℂ ↦ indexThetaTerm m μ (UpperHalfPlane.ofComplex w) z s) (τ : ℂ) =
      deriv (deriv (fun w : ℂ ↦ indexThetaTerm m μ τ w s)) z := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdtau := (hasDerivAt_indexThetaTerm_tau m μ τ.im_pos z s).deriv
  rw [UpperHalfPlane.ofComplex_apply] at hdtau
  have hdz2 := (hasDerivAt_deriv_indexThetaTerm_z m μ τ z s).deriv
  rw [hdtau, hdz2]
  field_simp [hmC]
  ring

/-- Full analytic $(1, 2)$-heat partial differential equation
$8\pi i m\,\partial_\tau \theta_{m,\mu}(\tau, z) = \partial_z^2 \theta_{m,\mu}(\tau, z)$
for $m > 0$ (`\label{thm:index-theta-heat}`). -/
theorem heat_eq_indexTheta {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) (z : ℂ) :
    8 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        deriv (fun w : ℂ ↦ indexTheta m μ (UpperHalfPlane.ofComplex w) z) (τ : ℂ) =
      deriv (deriv (indexTheta m μ τ)) z := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [deriv_indexTheta_tau hm μ τ z, deriv_deriv_indexTheta_z hm μ τ z, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  field_simp [hmC]
  ring

/-- Full analytic $(1, 2)$-heat partial differential equation for `indexThetaClass` when $m > 0$
(`\label{thm:index-theta-heat}`). -/
theorem heat_eq_indexThetaClass {m : ℕ} (hm : 0 < m) (μ : ZMod (2 * m)) (τ : ℍ) (z : ℂ) :
    8 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        deriv (fun w : ℂ ↦ indexThetaClass m μ (UpperHalfPlane.ofComplex w) z) (τ : ℂ) =
      deriv (deriv (indexThetaClass m μ τ)) z :=
  heat_eq_indexTheta hm (μ.val : ℤ) τ z

/-! ### 5. $[0, 1]$ Fourier Mode Extraction, Linear Independence, and Sharpness -/

private lemma integral_exp_two_pi_I_int_mul (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [ite_eq_right hk]
    set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    rw [show (fun x : ℝ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) from rfl]
    rw [integral_exp_mul_complex hc]
    have hc1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show c * ((1 : ℝ) : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        dsimp only [c]
        push_cast
        ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hc0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [hc1, hc0, sub_self, zero_div]

private lemma norm_exp_neg_two_pi_I_int_real (r : ℤ) (x : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp,
    show -2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * (r : ℝ) * x : ℝ) : ℂ) * Complex.I by
      push_cast
      ring,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma integral_indexTheta_mul_exp_int {m : ℕ} (hm : 0 < m) (μ r : ℤ) (τ : ℍ) :
    (∫ x in (0 : ℝ)..1,
        indexTheta m μ τ (x : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (x : ℂ))) =
      ∑' s : ℤ,
        indexThetaTerm m μ τ 0 s *
          (if 2 * (m : ℤ) * s + μ - r = 0 then (1 : ℂ) else 0) := by
  let F : ℤ → ℝ → ℂ := fun s x ↦
    indexThetaTerm m μ τ (x : ℂ) s *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (x : ℂ))
  have hmeas : ∀ s : ℤ, AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc 0 1)) := by
    intro s
    refine Continuous.aestronglyMeasurable ?_
    dsimp only [F, indexThetaTerm]
    fun_prop
  have hnorm_eq : ∀ (s : ℤ) (x : ℝ), ‖F s x‖ = ‖indexThetaTerm m μ τ 0 s‖ := by
    intro s x
    dsimp only [F]
    rw [norm_mul, norm_exp_neg_two_pi_I_int_real, mul_one,
      norm_indexThetaTerm_eq, norm_indexThetaTerm_eq, Complex.ofReal_im, Complex.zero_im]
  have hsum_bound : Summable (fun s : ℤ ↦ ‖indexThetaTerm m μ τ 0 s‖) :=
    summable_norm_indexThetaTerm hm μ τ 0
  have hlim : ∀ x : ℝ,
      HasSum (fun s : ℤ ↦ F s x)
        (indexTheta m μ τ (x : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (x : ℂ))) := by
    intro x
    exact ((summable_indexThetaTerm hm μ τ (x : ℂ)).hasSum).mul_right _
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun s (_ : ℝ) ↦ ‖indexThetaTerm m μ τ 0 s‖) hmeas
    (fun s ↦ ae_of_all _ fun x _ ↦ (hnorm_eq s x).le)
    (ae_of_all _ fun _ _ ↦ hsum_bound)
    intervalIntegrable_const
    (ae_of_all _ fun x _ ↦ hlim x)
  rw [← hswap.tsum_eq]
  refine tsum_congr fun s ↦ ?_
  have hF_split : ∀ x : ℝ,
      F s x =
        indexThetaTerm m μ τ 0 s *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((2 * (m : ℤ) * s + μ - r : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    dsimp only [F, indexThetaTerm]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hF_split]
  rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int_mul]

/-- Fourier mode extraction on $[0, 1]$ isolates the single summand `indexThetaTerm m μ τ 0 s₀`
for $m > 0$ (`\label{thm:index-theta-linear-independence}`). -/
theorem integral_indexTheta_mul_exp {m : ℕ} (hm : 0 < m) (μ s₀ : ℤ) (τ : ℍ) :
    (∫ x in (0 : ℝ)..1,
        indexTheta m μ τ (x : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            ((2 * (m : ℤ) * s₀ + μ : ℤ) : ℂ) * (x : ℂ))) =
      indexThetaTerm m μ τ 0 s₀ := by
  rw [integral_indexTheta_mul_exp_int hm μ (2 * (m : ℤ) * s₀ + μ) τ]
  have hcond : ∀ s : ℤ,
      (if 2 * (m : ℤ) * s + μ - (2 * (m : ℤ) * s₀ + μ) = 0 then (1 : ℂ) else 0) =
        if s = s₀ then 1 else 0 := by
    intro s
    have hiff : 2 * (m : ℤ) * s + μ - (2 * (m : ℤ) * s₀ + μ) = 0 ↔ s = s₀ := by
      have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
      constructor
      · intro h
        have hmul : 2 * (m : ℤ) * (s - s₀) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h2m | hsub
        · linarith
        · omega
      · intro h
        subst h
        ring
    by_cases hs : s = s₀
    · rw [ite_eq_left hs, ite_eq_left (hiff.mpr hs)]
    · rw [ite_eq_right hs, ite_eq_right (fun h0 ↦ hs (hiff.mp h0))]
  simp_rw [hcond, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq s₀ (indexThetaTerm m μ τ 0)

/-- Residue-class $[0, 1]$ Fourier orthogonality of `indexThetaClass` across
$\mathrm{ZMod}(2m)$ for $m > 0$ (`\label{thm:index-theta-linear-independence}`). -/
theorem integral_indexThetaClass_mul_exp {m : ℕ} (hm : 0 < m) (τ : ℍ)
    (μ ν : ZMod (2 * m)) :
    (∫ x in (0 : ℝ)..1,
        indexThetaClass m μ τ (x : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ν.val : ℕ) : ℂ) * (x : ℂ))) =
      if μ = ν then
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ((((ν.val : ℕ) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ)))
      else 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    rw [ite_eq_left rfl]
    simp_rw [indexThetaClass_def]
    have hcast : ((μ.val : ℕ) : ℂ) = ((2 * (m : ℤ) * 0 + (μ.val : ℤ) : ℤ) : ℂ) := by
      simp
    rw [hcast, integral_indexTheta_mul_exp hm (μ.val : ℤ) 0 τ, indexThetaTerm_zero_z_zero_s]
    simp
  · rw [ite_eq_right hμν]
    simp_rw [indexThetaClass_def, show ((ν.val : ℕ) : ℂ) = ((ν.val : ℤ) : ℂ) by simp]
    rw [integral_indexTheta_mul_exp_int hm (μ.val : ℤ) (ν.val : ℤ) τ]
    have hNe : NeZero (2 * m) := ⟨by omega⟩
    have hne : ∀ s : ℤ, 2 * (m : ℤ) * s + (μ.val : ℤ) - (ν.val : ℤ) ≠ 0 := by
      intro s h0
      apply hμν
      have h1 := ZMod.val_lt μ
      have h2 := ZMod.val_lt ν
      have hμ_lt : (μ.val : ℤ) < 2 * (m : ℤ) := by omega
      have hν_lt : (ν.val : ℤ) < 2 * (m : ℤ) := by omega
      have hμ0 : (0 : ℤ) ≤ (μ.val : ℤ) := Int.natCast_nonneg μ.val
      have hν0 : (0 : ℤ) ≤ (ν.val : ℤ) := Int.natCast_nonneg ν.val
      have hs_gt : -1 < s := by nlinarith
      have hs_lt : s < 1 := by nlinarith
      have hs0 : s = 0 := by omega
      subst hs0
      have hval_eq : μ.val = ν.val := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod (2 * m)) hval_eq
      simpa [ZMod.natCast_zmod_val] using hcast
    have hzero : ∀ s : ℤ,
        indexThetaTerm m (μ.val : ℤ) τ 0 s *
          (if 2 * (m : ℤ) * s + (μ.val : ℤ) - (ν.val : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
      intro s
      rw [ite_eq_right (hne s), mul_zero]
    simp_rw [hzero, tsum_zero]

/-- Vanishing of a linear combination $\sum_{\mu \in \mathrm{ZMod}(2m)} c(\mu)\,
\theta_{m,\mu}(\tau, z) = 0$ forces every coefficient $c(\mu) = 0$
(`\label{thm:index-theta-linear-independence}`). -/
theorem eq_zero_of_sum_indexThetaClass_eq_zero {m : ℕ} [NeZero (2 * m)] (τ : ℍ)
    {c : ZMod (2 * m) → ℂ}
    (hc : ∀ z : ℂ, ∑ μ : ZMod (2 * m), c μ * indexThetaClass m μ τ z = 0)
    (ν : ZMod (2 * m)) :
    c ν = 0 := by
  have hm : 0 < m := by
    have hne := NeZero.ne (2 * m)
    omega
  let e : ℝ → ℂ := fun x ↦
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((ν.val : ℕ) : ℂ) * (x : ℂ))
  have hint : ∀ μ : ZMod (2 * m),
      IntervalIntegrable (fun x : ℝ ↦ c μ * (indexThetaClass m μ τ (x : ℂ) * e x)) volume 0 1 := by
    intro μ
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont_theta : Continuous (fun x : ℝ ↦ indexThetaClass m μ τ (x : ℂ)) :=
      (differentiable_indexThetaClass_z hm μ τ).continuous.comp Complex.continuous_ofReal
    have hcont_e : Continuous e := by
      dsimp only [e]
      fun_prop
    exact continuous_const.mul (hcont_theta.mul hcont_e)
  have hzero_int :
      (∫ x in (0 : ℝ)..1,
        ∑ μ : ZMod (2 * m), c μ * (indexThetaClass m μ τ (x : ℂ) * e x)) = 0 := by
    have hpt : ∀ x : ℝ,
        (∑ μ : ZMod (2 * m), c μ * (indexThetaClass m μ τ (x : ℂ) * e x)) = 0 := by
      intro x
      calc
        (∑ μ : ZMod (2 * m), c μ * (indexThetaClass m μ τ (x : ℂ) * e x))
          = (∑ μ : ZMod (2 * m), c μ * indexThetaClass m μ τ (x : ℂ)) * e x := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ ↦ ?_
            ring
        _ = 0 * e x := by rw [hc (x : ℂ)]
        _ = 0 := zero_mul _
    simp_rw [hpt]
    simp
  rw [intervalIntegral.integral_finsetSum fun μ _ ↦ hint μ] at hzero_int
  have hsum_eval :
      (∑ μ : ZMod (2 * m),
          ∫ x in (0 : ℝ)..1, c μ * (indexThetaClass m μ τ (x : ℂ) * e x)) =
        c ν * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I *
            ((((ν.val : ℕ) : ℂ) ^ 2 / (4 * (m : ℂ))) * (τ : ℂ))) := by
    simp_rw [intervalIntegral.integral_const_mul, e, integral_indexThetaClass_mul_exp hm τ _ ν,
      mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ ν, ite_eq_left (Finset.mem_univ ν)]
  rw [hsum_eval] at hzero_int
  exact (mul_eq_zero.mp hzero_int).resolve_right (Complex.exp_ne_zero _)

/-- $\mathbb{C}$-linear independence of the $2m$ residue-class theta functions
`fun (μ : ZMod (2 * m)) (z : ℂ) ↦ indexThetaClass m μ τ z` for every $m > 0$ and
$\tau \in \mathbb{H}$ (`Eichler–Zagier Ch. I §5`, `\label{thm:index-theta-linear-independence}`). -/
theorem linearIndependent_indexThetaClass {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    LinearIndependent ℂ (fun (μ : ZMod (2 * m)) (z : ℂ) ↦ indexThetaClass m μ τ z) := by
  have hNe : NeZero (2 * m) := ⟨by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc μ
  refine eq_zero_of_sum_indexThetaClass_eq_zero τ (fun z ↦ ?_) μ
  have hz := congrFun hc z
  simpa [Finset.sum_apply] using hz

/-- Sharpness of the elliptic factor: for every $m > 0$, $\mu \in \mathbb{Z}$, and
$\tau \in \mathbb{H}$, `z ↦ indexTheta m μ τ z` is not periodic with period $\tau$
(`\label{thm:index-theta-linear-independence}`). -/
theorem not_periodic_indexTheta_coe {m : ℕ} (hm : 0 < m) (μ : ℤ) (τ : ℍ) :
    ¬ Function.Periodic (indexTheta m μ τ) (τ : ℂ) := by
  intro hper
  have hx0 : ∀ x : ℝ, indexTheta m μ τ (x : ℂ) = 0 := by
    intro x
    have hshift := hper (x : ℂ)
    have hell := indexTheta_add_elliptic hm μ 1 0 τ (x : ℂ)
    simp only [Int.cast_one, Int.cast_zero, one_mul, mul_one, one_pow, add_zero] at hell
    rw [hshift] at hell
    set E : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
      ((τ : ℂ) + 2 * (x : ℂ)))
    have hnormE : 1 < ‖E‖ := by
      dsimp only [E]
      rw [Complex.norm_exp]
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((τ : ℂ) + 2 * (x : ℂ))).re =
          2 * Real.pi * (m : ℝ) * τ.im := by
        rw [show -2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * ((τ : ℂ) + 2 * (x : ℂ)) =
            ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * ((τ : ℂ) + 2 * (x : ℂ)) * Complex.I by
          push_cast
          ring]
        rw [Complex.mul_I_re, Complex.im_ofReal_mul]
        simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.mul_im, Complex.re_ofNat,
          Complex.ofReal_im, mul_zero, Complex.im_ofNat, Complex.ofReal_re]
        ring
      rw [hre, Real.one_lt_exp_iff]
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact mul_pos (mul_pos (by positivity) hmR) τ.im_pos
    have hE_ne : E - 1 ≠ 0 := by
      intro hsub
      have hEq : E = 1 := sub_eq_zero.mp hsub
      rw [hEq, norm_one] at hnormE
      exact lt_irrefl (1 : ℝ) hnormE
    have hmul0 : (E - 1) * indexTheta m μ τ (x : ℂ) = 0 := by
      linear_combination -hell
    exact (mul_eq_zero.mp hmul0).resolve_left hE_ne
  have hint := integral_indexTheta_mul_exp hm μ 0 τ
  simp only [mul_zero, zero_add] at hint
  simp_rw [hx0, zero_mul] at hint
  rw [intervalIntegral.integral_zero] at hint
  exact indexThetaTerm_ne_zero m μ τ 0 0 hint.symm

/-- Explicit non-periodicity witness for `indexTheta 1 0 τ` under $z \mapsto z + \tau$
(`\label{thm:index-theta-linear-independence}`). -/
theorem not_periodic_indexTheta_one_zero (τ : ℍ) :
    ¬ Function.Periodic (indexTheta 1 0 τ) (τ : ℂ) :=
  not_periodic_indexTheta_coe Nat.one_pos 0 τ

/-- Strict positivity of the real part of $\theta_{1,0}(i, 0)$
(`\label{thm:index-theta-linear-independence}`). -/
theorem re_indexTheta_one_zero_I_pos :
    0 < (indexTheta 1 0 UpperHalfPlane.I 0).re := by
  have hsum : Summable (indexThetaTerm 1 0 UpperHalfPlane.I 0) :=
    summable_indexThetaTerm Nat.one_pos 0 UpperHalfPlane.I 0
  have hre_sum :
      (indexTheta 1 0 UpperHalfPlane.I 0).re =
        ∑' s : ℤ, (indexThetaTerm 1 0 UpperHalfPlane.I 0 s).re :=
    Complex.reCLM.map_tsum hsum
  have hterm_re : ∀ s : ℤ,
      (indexThetaTerm 1 0 UpperHalfPlane.I 0 s).re = Real.exp (-2 * Real.pi * (s : ℝ) ^ 2) := by
    intro s
    rw [indexThetaTerm_def, UpperHalfPlane.coe_I]
    have hexp :
        2 * (Real.pi : ℂ) * Complex.I *
            ((((2 * ((1 : ℕ) : ℤ) * s + 0 : ℤ) : ℂ) ^ 2 / (4 * ((1 : ℕ) : ℂ))) * Complex.I +
              ((2 * ((1 : ℕ) : ℤ) * s + 0 : ℤ) : ℂ) * 0) =
          ((-2 * Real.pi * (s : ℝ) ^ 2 : ℝ) : ℂ) := by
      have hstep :
          2 * (Real.pi : ℂ) * Complex.I *
              ((((2 * ((1 : ℕ) : ℤ) * s + 0 : ℤ) : ℂ) ^ 2 / (4 * ((1 : ℕ) : ℂ))) * Complex.I +
                ((2 * ((1 : ℕ) : ℤ) * s + 0 : ℤ) : ℂ) * 0) =
            (2 * (Real.pi : ℂ) * (s : ℂ) ^ 2) * (Complex.I * Complex.I) := by
        push_cast
        ring
      rw [hstep, Complex.I_mul_I]
      push_cast
      ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hre_sum]
  simp_rw [hterm_re]
  have hsum_real : Summable (fun s : ℤ ↦ Real.exp (-2 * Real.pi * (s : ℝ) ^ 2)) := by
    have hr := (hsum.hasSum.map Complex.reCLM Complex.reCLM.continuous).summable
    simpa [Function.comp_def, hterm_re] using hr
  have hle := Summable.le_tsum hsum_real (0 : ℤ) fun s _ ↦ (Real.exp_pos _).le
  have h0 : Real.exp (-2 * Real.pi * ((0 : ℤ) : ℝ) ^ 2) = 1 := by
    simp
  linarith

/-- Pointwise sharpness witness at $\tau = i, z = 0$: $\theta_{1,0}(i, i) \neq \theta_{1,0}(i, 0)$
without the $\exp(-2\pi i(\tau + 2z))$ multiplier
(`\label{thm:index-theta-linear-independence}`). -/
theorem indexTheta_one_zero_I_ne :
    indexTheta 1 0 UpperHalfPlane.I (UpperHalfPlane.I : ℂ) ≠
      indexTheta 1 0 UpperHalfPlane.I 0 := by
  intro heq
  rw [UpperHalfPlane.coe_I] at heq
  have hell := indexTheta_add_elliptic Nat.one_pos 0 1 0 UpperHalfPlane.I 0
  simp only [zero_add, Int.cast_one, Int.cast_zero, one_mul, Nat.cast_one, one_pow, mul_zero,
    add_zero, UpperHalfPlane.coe_I] at hell
  have htheta_ne : indexTheta 1 0 UpperHalfPlane.I 0 ≠ 0 := by
    intro hz
    have hpos := re_indexTheta_one_zero_I_pos
    rw [hz, Complex.zero_re] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  have hexp_eq :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * Complex.I) =
        ((Real.exp (2 * Real.pi) : ℝ) : ℂ) := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * Complex.I =
        ((-2 * (Real.pi : ℂ)) * (Complex.I * Complex.I)) by ring]
    rw [Complex.I_mul_I, show (-2 * (Real.pi : ℂ)) * (-1) = ((2 * Real.pi : ℝ) : ℂ) by
      push_cast
      ring]
    exact (Complex.ofReal_exp (2 * Real.pi)).symm
  rw [heq] at hell
  simp only [mul_one] at hell
  rw [hexp_eq] at hell
  have hsub : (((Real.exp (2 * Real.pi) : ℝ) : ℂ) - 1) * indexTheta 1 0 UpperHalfPlane.I 0 = 0 := by
    linear_combination -hell
  have hexp1 : (((Real.exp (2 * Real.pi) : ℝ) : ℂ) - 1) = 0 :=
    (mul_eq_zero.mp hsub).resolve_right htheta_ne
  have hreal1 : Real.exp (2 * Real.pi) = 1 :=
    Complex.ofReal_injective (sub_eq_zero.mp hexp1)
  have hgt1 : 1 < Real.exp (2 * Real.pi) := Real.one_lt_exp_iff.mpr (by positivity)
  linarith

/-! ### 6. Symmetry and Unitarity of the Finite Weil DFT Matrix -/

/-- Symmetry `(weilDftMatrix m)ᵀ = weilDftMatrix m` of the finite Weil matrix
(`\label{thm:weil-dft-unitary}`). -/
@[simp]
theorem weilDftMatrix_transpose (m : ℕ) :
    (weilDftMatrix m).transpose = weilDftMatrix m := by
  ext μ ν
  simp only [Matrix.transpose_apply, weilDftMatrix_apply, mul_comm μ.val ν.val]

private lemma sum_zmod_val {N : ℕ} [NeZero N] {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    (∑ ν : ZMod N, g ν.val) = ∑ k ∈ Finset.range N, g k := by
  rcases N with _ | n
  · exact (NeZero.ne 0 rfl).elim
  · exact Fin.sum_univ_eq_sum_range g (n + 1)

/-- Right unitarity `weilDftMatrix m * (weilDftMatrix m).conjTranspose = 1` for $2m \neq 0$
(`Eichler–Zagier Ch. I §5`, `\label{thm:weil-dft-unitary}`). -/
@[simp]
theorem weilDftMatrix_mul_conjTranspose {m : ℕ} [NeZero (2 * m)] :
    weilDftMatrix m * (weilDftMatrix m).conjTranspose = 1 := by
  have hN_ne : 2 * m ≠ 0 := NeZero.ne (2 * m)
  have hN_pos : 0 < 2 * m := Nat.pos_of_ne_zero hN_ne
  have hNR_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr hN_pos
    simpa [Nat.cast_mul] using hpos
  have hNC_ne : (2 * (m : ℂ) : ℂ) ≠ 0 := by
    have hne : ((2 * m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
    simpa [Nat.cast_mul] using hne
  ext μ₁ μ₂
  rw [Matrix.mul_apply]
  set d : ℤ := (μ₂.val : ℤ) - (μ₁.val : ℤ)
  set ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (2 * (m : ℂ))))
  have hterm : ∀ ν : ZMod (2 * m),
      weilDftMatrix m μ₁ ν * (weilDftMatrix m).conjTranspose ν μ₂ =
        (1 / (2 * (m : ℂ))) * ω ^ ν.val := by
    intro ν
    rw [Matrix.conjTranspose_apply, RCLike.star_def, weilDftMatrix_apply, weilDftMatrix_apply]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hsqrt :
        ((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) =
          1 / (2 * (m : ℂ)) := by
      rw [← Complex.ofReal_mul]
      have hsq : (1 / Real.sqrt (2 * (m : ℝ))) * (1 / Real.sqrt (2 * (m : ℝ))) =
          1 / (2 * (m : ℝ)) := by
        rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hNR_pos.le]
      rw [hsq]
      push_cast
      rfl
    have hconj_arg :
        (starRingEnd ℂ)
            (-2 * (Real.pi : ℂ) * Complex.I * (((μ₂.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ)))) =
          2 * (Real.pi : ℂ) * Complex.I * (((μ₂.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ))) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_div₀,
        Complex.conj_natCast]
      ring
    rw [hconj_arg]
    calc
      (((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (((μ₁.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ))))) *
          (((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((μ₂.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ)))))
        = (((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ) *
              ((1 / Real.sqrt (2 * (m : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                (((μ₁.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ)))) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((μ₂.val * ν.val : ℕ) : ℂ) / (2 * (m : ℂ))))) := by
          ring
      _ = (1 / (2 * (m : ℂ))) *
            Complex.exp ((ν.val : ℂ) *
              (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (2 * (m : ℂ))))) := by
          rw [hsqrt, ← Complex.exp_add]
          congr 2
          dsimp only [d]
          push_cast
          field_simp [hNC_ne]
          ring
      _ = (1 / (2 * (m : ℂ))) * ω ^ ν.val := by
          dsimp only [ω]
          rw [Complex.exp_nat_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_zmod_val (fun k ↦ ω ^ k)]
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    rw [Matrix.one_apply_eq]
    have hd0 : d = 0 := sub_self _
    have hω1 : ω = 1 := by
      simp [ω, hd0]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [hω1, one_pow]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    exact one_div_mul_cancel hNC_ne
  · rw [Matrix.one_apply_ne hμ]
    have hd_ne : d ≠ 0 := by
      intro hd0
      apply hμ
      have hval_eq : μ₁.val = μ₂.val := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod (2 * m)) hval_eq
      simpa [ZMod.natCast_zmod_val] using hcast
    have hd_lt : |d| < ((2 * m : ℕ) : ℤ) := by
      have h1 := ZMod.val_lt μ₁
      have h2 := ZMod.val_lt μ₂
      exact abs_lt.mpr ⟨by omega, by omega⟩
    have hω_ne_one : ω ≠ 1 := by
      intro hω1
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hω1
      have htwo_pi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv_eq : (d : ℂ) / (2 * (m : ℂ)) = (q : ℂ) :=
        mul_left_cancel₀ htwo_pi (by linear_combination hq)
      have hcast_eq : (d : ℂ) = ((q * ((2 * m : ℕ) : ℤ) : ℤ) : ℂ) := by
        rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← hdiv_eq,
          div_mul_cancel₀ _ hNC_ne]
      have hd_mul : d = q * ((2 * m : ℕ) : ℤ) := Int.cast_injective hcast_eq
      rw [hd_mul, abs_mul,
        abs_of_pos (a := ((2 * m : ℕ) : ℤ)) (Nat.cast_pos.mpr hN_pos)] at hd_lt
      have hq_abs : |q| < 1 := by
        nlinarith [show (0 : ℤ) < ((2 * m : ℕ) : ℤ) from Nat.cast_pos.mpr hN_pos]
      have hq0 : q = 0 := by
        rw [abs_lt] at hq_abs
        omega
      apply hd_ne
      rw [hd_mul, hq0, zero_mul]
    have hω_pow : ω ^ (2 * m) = 1 := by
      have hmC_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [ω]
      rw [← Complex.exp_nat_mul,
        show ((2 * m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (2 * (m : ℂ)))) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast
          field_simp [hmC_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq hω_ne_one, hω_pow, sub_self, zero_div, mul_zero]

/-- Left unitarity `(weilDftMatrix m).conjTranspose * weilDftMatrix m = 1` for $2m \neq 0$
(`\label{thm:weil-dft-unitary}`). -/
@[simp]
theorem conjTranspose_mul_weilDftMatrix {m : ℕ} [NeZero (2 * m)] :
    (weilDftMatrix m).conjTranspose * weilDftMatrix m = 1 :=
  mul_eq_one_comm.mp weilDftMatrix_mul_conjTranspose

/-- Membership of `weilDftMatrix m` in the finite unitary group
`Matrix.unitaryGroup (ZMod (2 * m)) ℂ` for $2m \neq 0$
(`\label{thm:weil-dft-unitary}`). -/
theorem weilDftMatrix_mem_unitaryGroup {m : ℕ} [NeZero (2 * m)] :
    weilDftMatrix m ∈ Matrix.unitaryGroup (ZMod (2 * m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact weilDftMatrix_mul_conjTranspose

end JacobiForm

