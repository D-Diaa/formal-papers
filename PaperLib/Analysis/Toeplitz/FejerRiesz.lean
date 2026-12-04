/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Toeplitz.OuterFunction

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Herglotz

/-!
# Schwarz–Herglotz Evaluation on Nonvanishing Polynomials and Fejér–Riesz Factorization

Outer-function evaluation for polynomials without roots in the closed unit disc
$\overline{\mathbb{D}} = \{z \in \mathbb{C} : |z| \le 1\}$, identification of their Szegő Taylor
coefficients with polynomial coefficients, and the complex Fejér–Riesz outer polynomial
factorization for strictly positive Hermitian trigonometric polynomials on $[0, 1]$.

## Main definitions

- `PaperLib.Complex.hermitianTrigPoly`: real-valued Hermitian trigonometric polynomial on $[0, 1]$.

## Main results

- `PaperLib.Complex.isSzegoWeight_norm_eval_sq_of_ne_zero_closedBall`: any polynomial nonvanishing
  on $\overline{\mathbb{D}}$ induces a Szegő weight $t \mapsto |P(e^{2\pi i t})|^2$ with
  integrable reciprocal on $[0, 1]$.
- `PaperLib.Complex.szegoOuter_norm_eval_sq_of_ne_zero_closedBall` and
  `PaperLib.Complex.invSzegoOuter_norm_eval_sq_of_ne_zero_closedBall`: Schwarz–Herglotz evaluation
  on $\mathbb{D}$ for polynomials nonvanishing on $\overline{\mathbb{D}}$.
- `PaperLib.Complex.szegoOuter_norm_eval_sq_eq_self`,
  `PaperLib.Complex.invSzegoOuter_norm_eval_sq_eq_inv`, and
  `PaperLib.Complex.szegoCoeff_norm_eval_sq_eq_coeff`: exact outer-function and Taylor-coefficient
  recovery when $P(0) > 0$.
- `PaperLib.Complex.existsUnique_fejerRiesz_poly_of_pos`,
  `PaperLib.Complex.szegoOuter_eq_fejerRiesz_poly`,
  `PaperLib.Complex.szegoCoeff_eq_fejerRiesz_poly_coeff`, and
  `PaperLib.Complex.szegoCoeff_eq_zero_of_fejerRiesz_poly_of_gt`: complex Fejér–Riesz outer
  polynomial factorization and exact Szegő outer / Taylor-coefficient identification.

## References

- Leopold Fejér, *Über trigonometrische Polynome*, J. Reine Angew. Math. 146 (1916), 53–82,
  DOI `10.1515/crll.1916.146.53`.
- Barry Simon, *Orthogonal Polynomials on the Unit Circle*, AMS Colloquium Publications 54
  (2005), DOI `10.1090/coll/054.2`.
- Ulf Grenander and Gábor Szegő, *Toeplitz Forms and Their Applications*, Univ. California Press
  (1958), DOI `10.1525/9780520355408`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TauCeti Topology

namespace PaperLib

namespace Complex
open _root_.Complex

private abbrev unitCircleExp (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

private lemma unitCircleExp_eq_ofReal_mul_I (t : ℝ) :
    unitCircleExp t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  change Complex.exp _ = Complex.exp _; congr 1; push_cast; ring

private lemma norm_unitCircleExp (t : ℝ) : ‖unitCircleExp t‖ = 1 := by
  rw [unitCircleExp_eq_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]

private lemma unitCircleExp_mem_closedBall (t : ℝ) :
    unitCircleExp t ∈ Metric.closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall (by rw [mem_sphere_zero_iff_norm, norm_unitCircleExp])

private lemma continuous_unitCircleExp : Continuous unitCircleExp := by
  unfold unitCircleExp; fun_prop

private lemma szegoOuter_eq_exp_neg_szegoLogPotential (φ : ℝ → ℝ) (z : ℂ) :
    szegoOuter φ z = Complex.exp (-szegoLogPotential φ z) := by
  rw [szegoOuter_def, szegoLogPotential_def, neg_mul_eq_neg_mul, neg_neg]

/-! ### Schwarz–Herglotz evaluation on polynomials nonvanishing on `closedBall 0 1` -/

/-- If `P : Polynomial ℂ` has no roots in `Metric.closedBall (0 : ℂ) 1`, then
`t ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2` is a Szegő weight on `[0, 1]` and
its reciprocal is integrable on `[0, 1]`. -/
theorem isSzegoWeight_norm_eval_sq_of_ne_zero_closedBall {P : Polynomial ℂ}
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0) :
    MeasureTheory.IsSzegoWeight
        (fun t : ℝ ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) ∧
      MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2)⁻¹)
        (Set.Icc (0 : ℝ) 1) := by
  let φ : ℝ → ℝ := fun t ↦ ‖P.eval (unitCircleExp t)‖ ^ 2
  have hcont : Continuous φ := ((P.continuous.comp continuous_unitCircleExp).norm).pow 2
  obtain ⟨t₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  have hc : 0 < φ t₀ := sq_pos_of_pos (norm_pos_iff.mpr
    (hP (unitCircleExp t₀) (unitCircleExp_mem_closedBall t₀)))
  refine MeasureTheory.isSzegoWeight_of_ae_Icc_ge hc ?_ hcont.integrableOn_Icc
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hmin ht

private lemma exists_radius_gt_one_ne_zero_ball {P : Polynomial ℂ}
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0) :
    ∃ R : ℝ, 1 < R ∧ ∀ w ∈ Metric.ball (0 : ℂ) R, P.eval w ≠ 0 := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_ne.preimage P.continuous) hP
  refine ⟨1 + δ, by linarith, fun w hw ↦ hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  by_cases hw1 : ‖w‖ ≤ 1
  · exact ⟨w, mem_closedBall_zero_iff.mpr hw1, by simpa using hδ⟩
  · push Not at hw1
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    let ζ : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
    have hζ : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul,
        Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    refine ⟨ζ, hζ, ?_⟩
    have hsub : w - ζ = ((1 - ‖w‖⁻¹ : ℝ) : ℂ) * w := by dsimp [ζ]; push_cast; ring
    rw [dist_eq_norm, hsub, norm_mul,
      Complex.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hw1.le)),
      sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hwR : ‖w‖ < 1 + δ := mem_ball_zero_iff.mp hw
    linarith

/-- For a polynomial `P : Polynomial ℂ` nonvanishing on `Metric.closedBall (0 : ℂ) 1`, the Szegő
outer function of `t ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2` evaluates on
`Metric.ball (0 : ℂ) 1` to `((‖P.eval 0‖ : ℂ) / P.eval 0) * P.eval z`. -/
theorem szegoOuter_norm_eval_sq_of_ne_zero_closedBall {P : Polynomial ℂ}
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    szegoOuter (fun t : ℝ ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) z =
      ((‖P.eval 0‖ : ℂ) / P.eval 0) * P.eval z := by
  obtain ⟨R, hR1, hR_ne⟩ := exists_radius_gt_one_ne_zero_ball hP
  have hR0 : 0 < R := by linarith
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) R) :=
    @SimplyConnectedSpace.ofContractible _ _
      (Convex.contractibleSpace (convex_ball (0 : ℂ) R) (Metric.nonempty_ball.mpr hR0))
  obtain ⟨H, hHd, hHeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball
    P.differentiable.differentiableOn (by rintro ⟨w, hw, hw0⟩; exact hR_ne w hw hw0)
  have hcl : DiffContOnCl ℂ H (Metric.ball (0 : ℂ) 1) := DifferentiableOn.diffContOnCl (by
    rw [closure_ball 0 one_ne_zero]; exact hHd.mono (closedBall_subset_ball hR1))
  have hherg := hcl.circleAverage_herglotzRieszKernel_smul_re_add hz
  have hre_log : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (H w).re = (1 / 2 : ℝ) * Real.log (‖P.eval w‖ ^ 2) := by
    intro w hw
    have hHw : Complex.exp (H w) = P.eval w := hHeq (closedBall_subset_ball hR1 hw)
    rw [Real.log_pow, show ‖P.eval w‖ = Real.exp ((H w).re) by rw [← hHw, Complex.norm_exp],
      Real.log_exp]
    push_cast; ring
  have havg : Real.circleAverage
      (fun ζ ↦ herglotzRieszKernel 0 z ζ • ((H ζ).re : ℂ)) 0 1 =
      -szegoLogPotential (fun t : ℝ ↦ ‖P.eval (unitCircleExp t)‖ ^ 2) z := by
    have hcomp := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (f := fun θ : ℝ ↦
        herglotzRieszKernel 0 z (circleMap 0 1 θ) • ((H (circleMap 0 1 θ)).re : ℂ))
      (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    rw [mul_zero, mul_one] at hcomp
    rw [Real.circleAverage_def, ← hcomp, szegoLogPotential_def, neg_mul_eq_neg_mul, neg_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hmap : circleMap 0 1 (2 * Real.pi * t) = unitCircleExp t := by
      simp [circleMap, unitCircleExp_eq_ofReal_mul_I]
    rw [hmap, hre_log (unitCircleExp t) (unitCircleExp_mem_closedBall t),
      herglotzRieszKernel_def, sub_zero, sub_zero, smul_eq_mul]
    push_cast; ring
  rw [havg] at hherg
  have hexp_eq := congrArg Complex.exp hherg
  have hHz : Complex.exp (H z) = P.eval z := by
    simpa [Function.comp_apply] using hHeq (ball_subset_ball hR1.le hz)
  rw [Complex.exp_add, ← szegoOuter_eq_exp_neg_szegoLogPotential, hHz] at hexp_eq
  have hP0_ne : P.eval 0 ≠ 0 := hP 0 (mem_closedBall_self zero_le_one)
  have h0eq : Complex.exp (H 0) = P.eval 0 := hHeq (mem_ball_self hR0)
  have hH0 : P.eval 0 = (‖P.eval 0‖ : ℂ) * Complex.exp ((H 0).im * Complex.I) := by
    conv_lhs => rw [← h0eq, ← Complex.re_add_im (H 0), Complex.exp_add, ← Complex.ofReal_exp]
    conv_rhs => rw [← h0eq, Complex.norm_exp]
  have him0 : Complex.exp ((H 0).im * Complex.I) = P.eval 0 / (‖P.eval 0‖ : ℂ) := by
    rw [hH0, norm_mul, Complex.norm_of_nonneg (norm_nonneg _), Complex.norm_exp_ofReal_mul_I,
      mul_one, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hP0_ne))]
  rw [him0] at hexp_eq
  have hn0 : (‖P.eval 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hP0_ne)
  calc szegoOuter (fun t : ℝ ↦ ‖P.eval (unitCircleExp t)‖ ^ 2) z
      = (szegoOuter (fun t : ℝ ↦ ‖P.eval (unitCircleExp t)‖ ^ 2) z *
          (P.eval 0 / (‖P.eval 0‖ : ℂ))) * ((‖P.eval 0‖ : ℂ) / P.eval 0) := by
        field_simp [hP0_ne, hn0]
    _ = ((‖P.eval 0‖ : ℂ) / P.eval 0) * P.eval z := by rw [hexp_eq]; ring

/-- For a polynomial `P : Polynomial ℂ` nonvanishing on `Metric.closedBall (0 : ℂ) 1`, the
reciprocal Szegő outer function of `t ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2`
evaluates on `Metric.ball (0 : ℂ) 1` to `(P.eval 0 / (‖P.eval 0‖ : ℂ)) * (P.eval z)⁻¹`. -/
theorem invSzegoOuter_norm_eval_sq_of_ne_zero_closedBall {P : Polynomial ℂ}
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    invSzegoOuter (fun t : ℝ ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) z =
      (P.eval 0 / (‖P.eval 0‖ : ℂ)) * (P.eval z)⁻¹ := by
  rw [invSzegoOuter_eq_inv, szegoOuter_norm_eval_sq_of_ne_zero_closedBall hP hz,
    mul_inv, inv_div]

private lemma ofReal_norm_div_self_eq_one {P : Polynomial ℂ}
    (hre0 : 0 < (P.eval 0).re) (him0 : (P.eval 0).im = 0) :
    ((‖P.eval 0‖ : ℂ) / P.eval 0) = 1 := by
  have hP0 : P.eval 0 = ((P.eval 0).re : ℂ) := Complex.ext rfl him0
  have hne : ((P.eval 0).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hre0.ne'
  rw [hP0, Complex.norm_of_nonneg hre0.le, div_self hne]

/-- When `P : Polynomial ℂ` is nonvanishing on `Metric.closedBall (0 : ℂ) 1` and `P.eval 0 > 0`,
`szegoOuter` recovers `P.eval z` identically on `Metric.ball (0 : ℂ) 1`. -/
theorem szegoOuter_norm_eval_sq_eq_self {P : Polynomial ℂ}
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0)
    (hre0 : 0 < (P.eval 0).re) (him0 : (P.eval 0).im = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    szegoOuter (fun t : ℝ ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) z =
      P.eval z := by
  rw [szegoOuter_norm_eval_sq_of_ne_zero_closedBall hP hz,
    ofReal_norm_div_self_eq_one hre0 him0, one_mul]

/-- When `P : Polynomial ℂ` is nonvanishing on `Metric.closedBall (0 : ℂ) 1` and `P.eval 0 > 0`,
`invSzegoOuter` recovers `(P.eval z)⁻¹` identically on `Metric.ball (0 : ℂ) 1`. -/
theorem invSzegoOuter_norm_eval_sq_eq_inv {P : Polynomial ℂ}
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0)
    (hre0 : 0 < (P.eval 0).re) (him0 : (P.eval 0).im = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    invSzegoOuter (fun t : ℝ ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) z =
      (P.eval z)⁻¹ := by
  rw [invSzegoOuter_eq_inv, szegoOuter_norm_eval_sq_eq_self hP hre0 him0 hz]

private lemma iteratedDeriv_pow_zero_nat (n k : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ z ^ k) 0 = if k = n then (n.factorial : ℂ) else 0 := by
  induction n generalizing k with
  | zero =>
    rw [iteratedDeriv_zero, zero_pow_eq]
    split_ifs <;> simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun z : ℂ ↦ z ^ k) = fun z : ℂ ↦ (k : ℂ) * z ^ (k - 1) := by
      funext z; simp
    rw [hd, iteratedDeriv_const_mul_field, ih (k - 1)]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.succ_inj, Nat.cast_add, Nat.cast_one, Nat.factorial_succ,
        Nat.cast_mul]
      split_ifs with hmn
      · subst hmn; ring
      · ring

private lemma iteratedDeriv_poly_eval_zero (P : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ P.eval z) 0 = (n.factorial : ℂ) * P.coeff n := by
  have heq : (fun z : ℂ ↦ P.eval z) =
      ∑ k ∈ Finset.range (P.natDegree + 1), fun z : ℂ ↦ P.coeff k * z ^ k := by
    funext z; rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
  rw [heq, iteratedDeriv_sum (fun _ _ ↦ by fun_prop)]
  have hterm (k : ℕ) : iteratedDeriv n (fun z : ℂ ↦ P.coeff k * z ^ k) 0 =
      if k = n then (n.factorial : ℂ) * P.coeff n else 0 := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero_nat]
    split_ifs with hkn
    · subst hkn; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hlt
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hlt), mul_zero]

/-- When `P : Polynomial ℂ` is nonvanishing on `Metric.closedBall (0 : ℂ) 1` and `P.eval 0 > 0`,
the `n`-th Szegő Taylor coefficient `szegoCoeff` equals `P.coeff n` for every `n : ℕ` (and in
particular vanishes for `n > P.natDegree`). -/
theorem szegoCoeff_norm_eval_sq_eq_coeff {P : Polynomial ℂ}
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0)
    (hre0 : 0 < (P.eval 0).re) (him0 : (P.eval 0).im = 0) (n : ℕ) :
    szegoCoeff (fun t : ℝ ↦ ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2) n =
      P.coeff n := by
  have hev : szegoOuter (fun t : ℝ ↦ ‖P.eval (unitCircleExp t)‖ ^ 2) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ P.eval z :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun z hz ↦
      szegoOuter_norm_eval_sq_eq_self hP hre0 him0 hz
  rw [szegoCoeff_def, hev.iteratedDeriv_eq n, iteratedDeriv_poly_eval_zero,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-! ### Complex Fejér–Riesz outer polynomial factorization -/

/-- Real part of a symmetric degree-`d` trigonometric polynomial `∑_{k=-d}^d a_k e^{2π i k t}` on
`[0, 1]`. -/
def hermitianTrigPoly (d : ℕ) (a : ℤ → ℂ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
    a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)).re

/-- Explicit formula for `Complex.hermitianTrigPoly`. -/
theorem hermitianTrigPoly_def (d : ℕ) (a : ℤ → ℂ) (t : ℝ) :
    hermitianTrigPoly d a t =
      (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)).re := (rfl)

@[simp, grind =] theorem hermitianTrigPoly_apply (d : ℕ) (a : ℤ → ℂ) (t : ℝ) :
    hermitianTrigPoly d a t =
      (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)).re := (rfl)

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical exact Finset.induction_on s (by simp) fun _ _ hi _ ↦ by simp [Finset.sum_insert hi]

private lemma multiset_prod_ne_zero (s : Multiset ℂ) : (∀ x ∈ s, x ≠ 0) → s.prod ≠ 0 :=
  Multiset.induction_on s (fun _ ↦ by simp) fun a s ih hs ↦ by
    rw [Multiset.prod_cons]
    exact mul_ne_zero (hs a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma multiset_prod_pos (s : Multiset ℝ) : (∀ x ∈ s, 0 < x) → 0 < s.prod :=
  Multiset.induction_on s (fun _ ↦ by simp) fun a s ih hs ↦ by
    rw [Multiset.prod_cons]
    exact mul_pos (hs a (Multiset.mem_cons_self _ _))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma multiset_prod_map_const_mul (s : Multiset ℂ) (c : ℂ) (f : ℂ → ℂ) :
    (s.map fun r ↦ c * f r).prod = c ^ s.card * (s.map f).prod :=
  Multiset.induction_on s (by simp) fun _ _ ih ↦ by simp [ih]; ring

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod :=
  Multiset.induction_on s (by simp) fun _ _ ih ↦ by simp [ih]

private lemma conj_ne_zero {z : ℂ} (hz : z ≠ 0) : starRingEnd ℂ z ≠ 0 := by simpa using hz

private def fejerRieszAuxPoly (d : ℕ) (a : ℤ → ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (2 * d + 1), Polynomial.monomial m (a ((m : ℤ) - (d : ℤ)))

private lemma fejerRieszAuxPoly_coeff (d : ℕ) (a : ℤ → ℂ) (m : ℕ) :
    (fejerRieszAuxPoly d a).coeff m = if m ≤ 2 * d then a ((m : ℤ) - (d : ℤ)) else 0 := by
  rw [fejerRieszAuxPoly, poly_coeff_sum]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

private lemma fejerRieszAuxPoly_natDegree_le (d : ℕ) (a : ℤ → ℂ) :
    (fejerRieszAuxPoly d a).natDegree ≤ 2 * d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
    rw [fejerRieszAuxPoly_coeff, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hm))]

private lemma fejerRieszAuxPoly_coeff_symm (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k)) {m : ℕ} (hm : m ≤ 2 * d) :
    (fejerRieszAuxPoly d a).coeff (2 * d - m) =
      starRingEnd ℂ ((fejerRieszAuxPoly d a).coeff m) := by
  rw [fejerRieszAuxPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le (2 * d) m) h),
    fejerRieszAuxPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
    show ((2 * d - m : ℕ) : ℤ) - (d : ℤ) = -((m : ℤ) - (d : ℤ)) by omega, ha]

private lemma unitCircleExp_zpow (t : ℝ) (k : ℤ) :
    (unitCircleExp t) ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t) := by
  dsimp [unitCircleExp]; rw [← Complex.exp_int_mul]; congr 1; ring

private lemma hermitianTrigPoly_ofReal_eq (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k)) (t : ℝ) :
    (hermitianTrigPoly d a t : ℂ) =
      ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), a k * (unitCircleExp t) ^ k := by
  let S : ℂ := ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), a k * (unitCircleExp t) ^ k
  have hconj_ζ : starRingEnd ℂ (unitCircleExp t) = (unitCircleExp t)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', norm_unitCircleExp]; norm_num)
  have hconj : starRingEnd ℂ S = S := by
    dsimp [S]; rw [map_sum]
    refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ neg_injective h)
      (fun k hk ↦ ⟨-k, ?_, neg_neg k⟩) (fun k _ ↦ ?_)
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hk ⊢; omega
    · rw [map_mul, map_zpow₀, hconj_ζ, inv_zpow, ← zpow_neg, ← ha k]
  rw [hermitianTrigPoly_def,
    show (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * t)) = S from
      Finset.sum_congr rfl fun k _ ↦ by rw [unitCircleExp_zpow]]
  exact Complex.conj_eq_iff_re.mp hconj

private lemma fejerRieszAuxPoly_eval_unitCircleExp (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k)) (t : ℝ) :
    (fejerRieszAuxPoly d a).eval (unitCircleExp t) =
      (unitCircleExp t) ^ d * (hermitianTrigPoly d a t : ℂ) := by
  rw [hermitianTrigPoly_ofReal_eq d ha t, Finset.mul_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (fejerRieszAuxPoly_natDegree_le d a))]
  refine Finset.sum_bij (fun (m : ℕ) _ ↦ (m : ℤ) - (d : ℤ)) (fun m hm ↦ ?_)
    (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
  · simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
  · simp only [Finset.mem_Icc] at hk
    exact ⟨(k + (d : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · simp only [Finset.mem_range, Nat.lt_succ_iff] at hm
    rw [fejerRieszAuxPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ← zpow_natCast,
      ← zpow_natCast (unitCircleExp t) d, mul_left_comm, ← zpow_add₀ (Complex.exp_ne_zero _)]
    congr 2; omega

private lemma fejerRieszAuxPoly_ne_zero_of_pos (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k))
    (hpos : ∀ t : ℝ, 0 < hermitianTrigPoly d a t) :
    fejerRieszAuxPoly d a ≠ 0 := by
  intro h0
  have hev := fejerRieszAuxPoly_eval_unitCircleExp d ha 0
  rw [h0, Polynomial.eval_zero] at hev
  exact mul_ne_zero (pow_ne_zero d (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (hpos 0).ne') hev.symm

private lemma fejerRieszAuxPoly_ne_zero_sphere (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k))
    (hpos : ∀ t : ℝ, 0 < hermitianTrigPoly d a t)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) :
    (fejerRieszAuxPoly d a).eval ζ ≠ 0 := by
  have hnorm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
  set t : ℝ := Complex.arg ζ / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hζ_eq : unitCircleExp t = ζ := by
    rw [unitCircleExp, show 2 * Real.pi * Complex.I * (t : ℂ) = (Complex.arg ζ : ℂ) * Complex.I by
      dsimp [t]; push_cast; field_simp [h2pi]]
    simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I ζ
  rw [← hζ_eq, fejerRieszAuxPoly_eval_unitCircleExp d ha t]
  exact mul_ne_zero (pow_ne_zero d (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr (hpos t).ne')

private lemma fejerRieszAuxPoly_eval_functional (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k)) {z : ℂ} (hz : z ≠ 0) :
    (fejerRieszAuxPoly d a).eval z =
      z ^ (2 * d) * starRingEnd ℂ ((fejerRieszAuxPoly d a).eval ((starRingEnd ℂ z)⁻¹)) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (fejerRieszAuxPoly_natDegree_le d a)),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (fejerRieszAuxPoly_natDegree_le d a)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ 2 * d - m)
    (fun m hm ↦ Finset.mem_range.mpr (by simp only [Finset.mem_range] at hm; omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_range] at hm₁ hm₂; omega)
    (fun m hm ↦ ⟨2 * d - m, Finset.mem_range.mpr (by simp only [Finset.mem_range] at hm; omega),
      by simp only [Finset.mem_range] at hm; omega⟩)
    (fun m hm ↦ ?_)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hm
  rw [map_mul, map_pow, map_inv₀, starRingEnd_self_apply,
    fejerRieszAuxPoly_coeff_symm d ha hm, starRingEnd_self_apply, ← mul_assoc,
    mul_comm (z ^ (2 * d)), mul_assoc, inv_pow, ← pow_sub₀ z hz (Nat.sub_le (2 * d) m),
    Nat.sub_sub_self hm]

private lemma exists_fejerRiesz_roots_inv_symm (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k))
    (hpos : ∀ t : ℝ, 0 < hermitianTrigPoly d a t) :
    ∃ (Q₁ : Polynomial ℂ) (M : Multiset ℂ) (m₀ : ℕ),
      m₀ ≤ d ∧ (a d ≠ 0 → m₀ = 0) ∧
      fejerRieszAuxPoly d a = Polynomial.X ^ m₀ * Q₁ ∧
      Q₁ = Polynomial.C (fejerRieszAuxPoly d a).leadingCoeff *
        (M.map fun r ↦ Polynomial.X - Polynomial.C r).prod ∧
      M.card = 2 * (d - m₀) ∧ (∀ r ∈ M, r ≠ 0 ∧ ‖r‖ ≠ 1) ∧
      M = M.map (fun r ↦ (starRingEnd ℂ r)⁻¹) := by
  let Q := fejerRieszAuxPoly d a
  have hQ_ne : Q ≠ 0 := fejerRieszAuxPoly_ne_zero_of_pos d ha hpos
  have hQ_splits : Q.Splits := IsAlgClosed.splits Q
  set m₀ : ℕ := Q.roots.count 0
  let M : Multiset ℂ := Q.roots.filter (fun r : ℂ ↦ r ≠ 0)
  have hroots_split : Q.roots = Multiset.replicate m₀ 0 + M := by
    ext x; by_cases hx : x = 0 <;> simp [m₀, M, hx, Multiset.mem_replicate]
  let Q₁ : Polynomial ℂ :=
    Polynomial.C Q.leadingCoeff * (M.map fun r ↦ Polynomial.X - Polynomial.C r).prod
  have hQ_eq : Q = Polynomial.X ^ m₀ * Q₁ := by
    calc Q = Polynomial.C Q.leadingCoeff *
          ((Multiset.replicate m₀ (0 : ℂ) + M).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
          rw [← hroots_split]; exact hQ_splits.eq_prod_roots
      _ = Polynomial.X ^ m₀ * Q₁ := by
          dsimp [Q₁]; rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
            Multiset.prod_replicate]; simp; ring
  have hQ₁_ne : Q₁ ≠ 0 := right_ne_zero_of_mul (hQ_eq ▸ hQ_ne)
  have hQ₁_roots : Q₁.roots = M := by
    dsimp [Q₁]
    rw [Polynomial.roots_C_mul _ (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne),
      Polynomial.roots_multiset_prod_X_sub_C]
  have hM_ne_zero : ∀ r ∈ M, r ≠ 0 := fun _ hr ↦ (Multiset.mem_filter.mp hr).2
  have hQ₁_zero : Q₁.eval 0 ≠ 0 := fun h0 ↦
    hM_ne_zero 0 (hQ₁_roots ▸ (Polynomial.mem_roots hQ₁_ne).mpr h0) rfl
  have hm₀_le_2d : m₀ ≤ 2 * d := by
    by_contra hgt
    have hc : Q.coeff m₀ = 0 := by
      dsimp [Q]; rw [fejerRieszAuxPoly_coeff, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hgt)]
    rw [hQ_eq, Polynomial.coeff_X_pow_mul'] at hc
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero] at hc
    exact hQ₁_zero hc
  have hQ_coeff_m₀ : Q.coeff m₀ ≠ 0 := by
    rw [hQ_eq, Polynomial.coeff_X_pow_mul']
    simp [Polynomial.coeff_zero_eq_eval_zero, hQ₁_zero]
  have hQ_natDeg : Q.natDegree = 2 * d - m₀ := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · by_cases hk2d : k ≤ 2 * d
      · have hsymm := fejerRieszAuxPoly_coeff_symm d ha (Nat.sub_le (2 * d) k)
        dsimp [Q] at hsymm ⊢
        rw [← Nat.sub_sub_self hk2d, hsymm]
        change starRingEnd ℂ (Q.coeff (2 * d - k)) = 0
        rw [hQ_eq, Polynomial.coeff_X_pow_mul',
          ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega)), map_zero]
      · dsimp [Q]; rw [fejerRieszAuxPoly_coeff, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hk2d)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      dsimp [Q]; rw [fejerRieszAuxPoly_coeff_symm d ha hm₀_le_2d]
      exact conj_ne_zero hQ_coeff_m₀
  have hM_card_eq : m₀ + M.card = 2 * d - m₀ := by
    rw [← hQ_natDeg, hQ_splits.natDegree_eq_card_roots, hroots_split, Multiset.card_add,
      Multiset.card_replicate]
  have hm₀_le_d : m₀ ≤ d := by omega
  set k₀ : ℕ := d - m₀
  have hM_card : M.card = 2 * k₀ := by omega
  have hQ₁_fun : ∀ z : ℂ, z ≠ 0 →
      Q₁.eval z = z ^ (2 * k₀) * starRingEnd ℂ (Q₁.eval ((starRingEnd ℂ z)⁻¹)) := by
    intro z hz
    have hQ_fun := fejerRieszAuxPoly_eval_functional d ha hz
    change Q.eval z = z ^ (2 * d) * starRingEnd ℂ (Q.eval ((starRingEnd ℂ z)⁻¹)) at hQ_fun
    rw [hQ_eq] at hQ_fun
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow,
      map_inv₀, starRingEnd_self_apply] at hQ_fun
    have hinv : z ^ m₀ * (z⁻¹) ^ m₀ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    rw [show 2 * d = m₀ + (m₀ + 2 * k₀) by omega, pow_add, pow_add] at hQ_fun
    have hrearr : z ^ m₀ * (z ^ m₀ * z ^ (2 * k₀)) *
        ((z⁻¹) ^ m₀ * starRingEnd ℂ (Q₁.eval ((starRingEnd ℂ z)⁻¹))) =
        (z ^ m₀ * (z⁻¹) ^ m₀) *
          (z ^ m₀ * (z ^ (2 * k₀) * starRingEnd ℂ (Q₁.eval ((starRingEnd ℂ z)⁻¹)))) := by ring
    rw [hrearr, hinv, one_mul] at hQ_fun
    exact mul_left_cancel₀ (pow_ne_zero m₀ hz) hQ_fun
  let R_poly : Polynomial ℂ :=
    Polynomial.C (starRingEnd ℂ Q.leadingCoeff * (M.map fun r ↦ -starRingEnd ℂ r).prod) *
      (M.map fun r ↦ Polynomial.X - Polynomial.C ((starRingEnd ℂ r)⁻¹)).prod
  have hR_eval : ∀ z : ℂ, z ≠ 0 → R_poly.eval z = Q₁.eval z := by
    intro z hz
    dsimp [R_poly]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, mul_assoc, ← Multiset.prod_map_mul]
    dsimp only [Function.comp_apply]
    have h1 : (M.map fun r ↦ (-starRingEnd ℂ r) *
          (Polynomial.X - Polynomial.C ((starRingEnd ℂ r)⁻¹)).eval z) =
        M.map fun r ↦ z * starRingEnd ℂ
          ((Polynomial.X - Polynomial.C r).eval ((starRingEnd ℂ z)⁻¹)) := by
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      have hcr : starRingEnd ℂ r ≠ 0 := conj_ne_zero (hM_ne_zero r hr)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub, map_inv₀,
        starRingEnd_self_apply]
      field_simp [hz, hcr]; ring
    have hmap_conj : (M.map fun r ↦ starRingEnd ℂ
        (Polynomial.eval ((starRingEnd ℂ z)⁻¹) (Polynomial.X - Polynomial.C r))) =
        (M.map fun r ↦ Polynomial.eval ((starRingEnd ℂ z)⁻¹) (Polynomial.X - Polynomial.C r)).map
          (starRingEnd ℂ) := by
      rw [Multiset.map_map]; rfl
    rw [h1, multiset_prod_map_const_mul, hM_card, hmap_conj, ← map_multiset_prod, hQ₁_fun z hz]
    dsimp [Q₁]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      map_mul]
    simp only [Function.comp_apply]; ring
  have hR_eq_Q₁ : R_poly = Q₁ :=
    Polynomial.eq_of_infinite_eval_eq R_poly Q₁
      ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono fun z hz ↦
        hR_eval z (by simpa using hz))
  have hR_lead : starRingEnd ℂ Q.leadingCoeff * (M.map fun r ↦ -starRingEnd ℂ r).prod ≠ 0 := by
    refine mul_ne_zero (conj_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne))
      (multiset_prod_ne_zero _ fun x hx ↦ ?_)
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    exact neg_ne_zero.mpr (conj_ne_zero (hM_ne_zero r hr))
  have hM_inv_symm : M = M.map (fun r ↦ (starRingEnd ℂ r)⁻¹) := by
    have h1 := congrArg Polynomial.roots hR_eq_Q₁
    dsimp [R_poly] at h1
    rw [Polynomial.roots_C_mul _ hR_lead,
      show (M.map fun r ↦ Polynomial.X - Polynomial.C ((starRingEnd ℂ r)⁻¹)) =
        (M.map fun r ↦ (starRingEnd ℂ r)⁻¹).map (fun w ↦ Polynomial.X - Polynomial.C w) by
        rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C, hQ₁_roots] at h1
    exact h1.symm
  have hM_ne_one : ∀ r ∈ M, ‖r‖ ≠ 1 := fun r hr hnorm1 ↦
    fejerRieszAuxPoly_ne_zero_sphere d ha hpos (mem_sphere_zero_iff_norm.mpr hnorm1) (by
      change Q.eval r = 0
      rw [hQ_eq, Polynomial.eval_mul, (Polynomial.mem_roots hQ₁_ne).mp (hQ₁_roots ▸ hr),
        mul_zero])
  refine ⟨Q₁, M, m₀, hm₀_le_d, fun had ↦ ?_, hQ_eq, rfl, hM_card,
    fun r hr ↦ ⟨hM_ne_zero r hr, hM_ne_one r hr⟩, hM_inv_symm⟩
  have h2d_le : 2 * d ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero (by
    dsimp [Q]; rw [fejerRieszAuxPoly_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
      show ((2 * d : ℕ) : ℤ) - (d : ℤ) = (d : ℤ) by omega]; exact had)
  omega

private lemma exists_fejerRiesz_monic_factor (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k))
    (hpos : ∀ t : ℝ, 0 < hermitianTrigPoly d a t) :
    ∃ (P₀ : Polynomial ℂ) (C₀ : ℝ),
      0 < C₀ ∧
      (P₀.natDegree ≤ d ∧ (a d ≠ 0 → P₀.natDegree = d)) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, P₀.eval z ≠ 0) ∧
      (∀ t : ℝ, ‖P₀.eval (unitCircleExp t)‖ ^ 2 = C₀⁻¹ * hermitianTrigPoly d a t) := by
  obtain ⟨Q₁, M, m₀, hm₀_le_d, hm₀_zero, hQ_eq, hQ₁_def, hM_card, hM_prop, hM_inv_symm⟩ :=
    exists_fejerRiesz_roots_inv_symm d ha hpos
  have hQ_ne : fejerRieszAuxPoly d a ≠ 0 := fejerRieszAuxPoly_ne_zero_of_pos d ha hpos
  let R_in : Multiset ℂ := M.filter (fun r : ℂ ↦ ‖r‖ < 1)
  let R_out : Multiset ℂ := M.filter (fun r : ℂ ↦ 1 < ‖r‖)
  have hM_part : M = R_in + R_out := by
    have h2 : M.filter (fun r : ℂ ↦ ¬‖r‖ < 1) = R_out := Multiset.filter_congr fun r hr ↦
      ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hM_prop r hr).2.symm, fun h ↦ not_lt.mpr h.le⟩
    rw [← h2]; exact (Multiset.filter_add_not (fun r : ℂ ↦ ‖r‖ < 1) M).symm
  have hRout_eq : R_out = R_in.map (fun r ↦ (starRingEnd ℂ r)⁻¹) := by
    have h1 : R_out = (M.map (fun r ↦ (starRingEnd ℂ r)⁻¹)).filter (fun w : ℂ ↦ 1 < ‖w‖) := by
      conv_lhs => dsimp [R_out]; rw [hM_inv_symm]
    rw [h1, Multiset.filter_map]; congr 1
    refine Multiset.filter_congr fun r hr ↦ ?_
    rw [Function.comp_apply, norm_inv, Complex.norm_conj]
    exact one_lt_inv_iff₀.trans (and_iff_right_of_imp fun _ ↦ norm_pos_iff.mpr (hM_prop r hr).1)
  have hRin_card : R_in.card = d - m₀ := by
    have h1 : M.card = R_in.card + R_out.card := by rw [hM_part, Multiset.card_add]
    rw [hRout_eq, Multiset.card_map, hM_card] at h1; omega
  let P₀ : Polynomial ℂ :=
    (R_in.map fun r ↦ Polynomial.X - Polynomial.C ((starRingEnd ℂ r)⁻¹)).prod
  have hP₀_deg : P₀.natDegree = d - m₀ := by
    dsimp [P₀]; rw [Polynomial.natDegree_multiset_prod_of_monic _ _]
    · have hmap1 : ((R_in.map fun r ↦ Polynomial.X - Polynomial.C ((starRingEnd ℂ r)⁻¹)).map
          Polynomial.natDegree) = R_in.map (fun _ ↦ 1) := by
        rw [Multiset.map_map]; exact Multiset.map_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _
      rw [hmap1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, hRin_card]
    · intro q hq; obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq; exact Polynomial.monic_X_sub_C _
  let c₁ : ℂ := (fejerRieszAuxPoly d a).leadingCoeff
  let C₀ : ℝ := ‖c₁‖ * (R_in.map fun r ↦ ‖r‖).prod
  have hC₀_pos : 0 < C₀ := mul_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne))
    (multiset_prod_pos _ fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_pos_iff.mpr (hM_prop r (Multiset.mem_of_mem_filter hr)).1)
  refine ⟨P₀, C₀, hC₀_pos, ⟨by omega, fun had ↦ by have := hm₀_zero had; omega⟩,
    fun z hz ↦ ?_, fun t ↦ ?_⟩
  · dsimp [P₀]; rw [Polynomial.eval_multiset_prod]
    refine multiset_prod_ne_zero _ fun x hx ↦ ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
    have hr_in := Multiset.mem_filter.mp hr
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    intro heq
    have hnorm_z : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rw [heq, norm_inv, Complex.norm_conj] at hnorm_z
    linarith [one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr (hM_prop r hr_in.1).1, hr_in.2⟩]
  · set ζ : ℂ := unitCircleExp t
    have hζ_norm : ‖ζ‖ = 1 := norm_unitCircleExp t
    have hζ_conj : ζ * starRingEnd ℂ ζ = 1 := by rw [Complex.mul_conj', hζ_norm]; norm_num
    have hfactor : ∀ r ∈ R_in, ‖r‖ * ‖ζ - (starRingEnd ℂ r)⁻¹‖ = ‖ζ - r‖ := by
      intro r hr
      have hcr : starRingEnd ℂ r ≠ 0 := conj_ne_zero (hM_prop r (Multiset.mem_of_mem_filter hr)).1
      have hid : (-starRingEnd ℂ r * starRingEnd ℂ ζ) * (ζ - (starRingEnd ℂ r)⁻¹) =
          starRingEnd ℂ (ζ - r) := by
        calc (-starRingEnd ℂ r * starRingEnd ℂ ζ) * (ζ - (starRingEnd ℂ r)⁻¹)
            = -starRingEnd ℂ r * (ζ * starRingEnd ℂ ζ) +
                starRingEnd ℂ ζ * (starRingEnd ℂ r * (starRingEnd ℂ r)⁻¹) := by ring
          _ = starRingEnd ℂ (ζ - r) := by rw [hζ_conj, mul_inv_cancel₀ hcr, map_sub]; ring
      simpa only [norm_mul, norm_neg, Complex.norm_conj, hζ_norm, mul_one] using congrArg norm hid
    have hP₀_norm : ‖P₀.eval ζ‖ = (R_in.map fun r ↦ ‖ζ - (starRingEnd ℂ r)⁻¹‖).prod := by
      dsimp [P₀]
      rw [Polynomial.eval_multiset_prod, norm_multiset_prod_eq, Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hQ₁_norm : ‖Q₁.eval ζ‖ = ‖c₁‖ * (R_in.map fun r ↦ ‖ζ - r‖).prod *
        (R_in.map fun r ↦ ‖ζ - (starRingEnd ℂ r)⁻¹‖).prod := by
      rw [hQ₁_def, hM_part, hRout_eq, Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Polynomial.eval_multiset_prod, norm_mul, norm_mul, norm_multiset_prod_eq,
        norm_multiset_prod_eq, Multiset.map_map, Multiset.map_map, Multiset.map_map,
        Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      change ‖c₁‖ * _ = _; ring
    have hprod_mul : (R_in.map fun r ↦ ‖r‖).prod * ‖P₀.eval ζ‖ =
        (R_in.map fun r ↦ ‖ζ - r‖).prod := by
      rw [hP₀_norm, ← Multiset.prod_map_mul]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ hfactor r hr)
    have hQ_norm : ‖(fejerRieszAuxPoly d a).eval ζ‖ = hermitianTrigPoly d a t := by
      dsimp [ζ]; rw [fejerRieszAuxPoly_eval_unitCircleExp d ha t, norm_mul, norm_pow,
        norm_unitCircleExp, one_pow, one_mul, Complex.norm_of_nonneg (hpos t).le]
    have hQ_eq_Q₁_norm : ‖(fejerRieszAuxPoly d a).eval ζ‖ = ‖Q₁.eval ζ‖ := by
      rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul,
        norm_pow, hζ_norm, one_pow, one_mul]
    have hC₀_mul : C₀ * ‖P₀.eval ζ‖ ^ 2 = hermitianTrigPoly d a t := by
      calc C₀ * ‖P₀.eval ζ‖ ^ 2
          = ‖c₁‖ * ((R_in.map fun r ↦ ‖r‖).prod * ‖P₀.eval ζ‖) * ‖P₀.eval ζ‖ := by
            dsimp [C₀]; ring
        _ = ‖Q₁.eval ζ‖ := by rw [hprod_mul, hP₀_norm, hQ₁_norm]
        _ = hermitianTrigPoly d a t := hQ_eq_Q₁_norm.symm.trans hQ_norm
    rw [← hC₀_mul, ← mul_assoc, inv_mul_cancel₀ hC₀_pos.ne', one_mul]

/-- **Complex Fejér–Riesz Factorization Theorem.** For any degree `d : ℕ` and Hermitian-symmetric
coefficients `a : ℤ → ℂ` (`a (-k) = starRingEnd ℂ (a k)`) whose trigonometric polynomial
`φ(t) = Re ∑_{k=-d}^d a_k e^{2π i k t}` is strictly positive on `ℝ`, there exists a unique
polynomial `P : Polynomial ℂ` such that:
1. `P.natDegree ≤ d` (with `P.natDegree = d` whenever `a d ≠ 0`),
2. `0 < (P.eval 0).re` and `(P.eval 0).im = 0`,
3. `P` has no roots in the closed unit disc `Metric.closedBall (0 : ℂ) 1`, and
4. `‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 = φ t` for all `t : ℝ`. -/
theorem existsUnique_fejerRiesz_poly_of_pos (d : ℕ) {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k))
    (hpos : ∀ t : ℝ, 0 < hermitianTrigPoly d a t) :
    ∃! P : Polynomial ℂ,
      (P.natDegree ≤ d ∧ (a d ≠ 0 → P.natDegree = d)) ∧
      (0 < (P.eval 0).re ∧ (P.eval 0).im = 0) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, P.eval z ≠ 0) ∧
      (∀ t : ℝ, ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 =
        hermitianTrigPoly d a t) := by
  obtain ⟨P₀, C₀, hC₀_pos, hP₀_deg, hP₀_ball, hP₀_eval⟩ := exists_fejerRiesz_monic_factor d ha hpos
  have hP₀_zero : P₀.eval 0 ≠ 0 := hP₀_ball 0 (mem_closedBall_self zero_le_one)
  have hnorm0_pos : 0 < ‖P₀.eval 0‖ := norm_pos_iff.mpr hP₀_zero
  have hsqrt_pos : 0 < Real.sqrt C₀ := Real.sqrt_pos.mpr hC₀_pos
  let α : ℂ := ((Real.sqrt C₀ * ‖P₀.eval 0‖ : ℝ) : ℂ) / P₀.eval 0
  have hα_ne : α ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hsqrt_pos hnorm0_pos).ne') hP₀_zero
  have hα_norm : ‖α‖ = Real.sqrt C₀ := by
    dsimp [α]; rw [norm_div, Complex.norm_of_nonneg (mul_nonneg hsqrt_pos.le (norm_nonneg _)),
      mul_div_cancel_right₀ _ hnorm0_pos.ne']
  have hball : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (Polynomial.C α * P₀).eval z ≠ 0 := fun z hz ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_ne_zero hα_ne (hP₀_ball z hz)
  have hev0 : (Polynomial.C α * P₀).eval 0 = ((Real.sqrt C₀ * ‖P₀.eval 0‖ : ℝ) : ℂ) := by
    dsimp [α]; rw [Polynomial.eval_mul, Polynomial.eval_C, div_mul_cancel₀ _ hP₀_zero]
  have hre0 : 0 < ((Polynomial.C α * P₀).eval 0).re := by
    rw [hev0, Complex.ofReal_re]; exact mul_pos hsqrt_pos hnorm0_pos
  have him0 : ((Polynomial.C α * P₀).eval 0).im = 0 := by rw [hev0, Complex.ofReal_im]
  have heval0 : ∀ t : ℝ,
      ‖(Polynomial.C α * P₀).eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 =
        hermitianTrigPoly d a t := fun t ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mul_pow, hα_norm,
      Real.sq_sqrt hC₀_pos.le, hP₀_eval t, ← mul_assoc, mul_inv_cancel₀ hC₀_pos.ne', one_mul]
  refine ⟨Polynomial.C α * P₀, ⟨by rwa [Polynomial.natDegree_C_mul hα_ne],
    ⟨hre0, him0⟩, hball, heval0⟩, fun P ⟨_, ⟨hreP, himP⟩, hballP, hevalP⟩ ↦ ?_⟩
  ext n
  rw [← szegoCoeff_norm_eval_sq_eq_coeff hballP hreP himP n,
    ← szegoCoeff_norm_eval_sq_eq_coeff hball hre0 him0 n, funext hevalP, funext heval0]

/-- For the unique Fejér–Riesz outer polynomial `P` of `φ = hermitianTrigPoly d a`,
`Complex.szegoOuter φ` agrees with `P.eval` on `Metric.ball (0 : ℂ) 1`. -/
theorem szegoOuter_eq_fejerRiesz_poly {d : ℕ} {a : ℤ → ℂ} {P : Polynomial ℂ}
    (hre0 : 0 < (P.eval 0).re) (him0 : (P.eval 0).im = 0)
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0)
    (heval : ∀ t : ℝ, ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 =
      hermitianTrigPoly d a t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    szegoOuter (hermitianTrigPoly d a) z = P.eval z := by
  rw [← funext heval]; exact szegoOuter_norm_eval_sq_eq_self hP hre0 him0 hz

/-- For the unique Fejér–Riesz outer polynomial `P` of `φ = hermitianTrigPoly d a`,
`Complex.szegoCoeff φ n` coincides with `P.coeff n` for every `n : ℕ`. -/
theorem szegoCoeff_eq_fejerRiesz_poly_coeff {d : ℕ} {a : ℤ → ℂ} {P : Polynomial ℂ}
    (hre0 : 0 < (P.eval 0).re) (him0 : (P.eval 0).im = 0)
    (hP : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, P.eval ζ ≠ 0)
    (heval : ∀ t : ℝ, ‖P.eval (Complex.exp (2 * Real.pi * Complex.I * t))‖ ^ 2 =
      hermitianTrigPoly d a t)
    (n : ℕ) :
    szegoCoeff (hermitianTrigPoly d a) n = P.coeff n := by
  rw [← funext heval]; exact szegoCoeff_norm_eval_sq_eq_coeff hP hre0 him0 n

/-- Every Szegő Taylor coefficient `Complex.szegoCoeff (hermitianTrigPoly d a) n` of a strictly
positive Hermitian trigonometric polynomial of degree `d` vanishes for `n > d`. -/
theorem szegoCoeff_eq_zero_of_fejerRiesz_poly_of_gt {d : ℕ} {a : ℤ → ℂ}
    (ha : ∀ k : ℤ, a (-k) = starRingEnd ℂ (a k)) (hpos : ∀ t : ℝ, 0 < hermitianTrigPoly d a t)
    {n : ℕ} (hn : d < n) : szegoCoeff (hermitianTrigPoly d a) n = 0 := by
  obtain ⟨P, ⟨⟨hdeg, _⟩, ⟨hre0, him0⟩, hball, heval⟩, _⟩ :=
    existsUnique_fejerRiesz_poly_of_pos d ha hpos
  rw [szegoCoeff_eq_fejerRiesz_poly_coeff hre0 him0 hball heval n]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn)

end Complex

end PaperLib
