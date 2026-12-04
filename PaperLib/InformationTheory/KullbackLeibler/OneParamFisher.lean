/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# One-Parameter Exponential Families, Fisher Integral, and Path-Ordered Monotonicity

This module formalizes one-parameter finite discrete exponential families (`oneParamExpPotential`,
`oneParamExpFamily`), their mean parameter (`oneParamExpMean`) and Fisher information
(`oneParamExpFisher`), first and second cumulant derivative formulas, the fundamental theorem of
calculus Bregman–Fisher integral representations of `InformationTheory.discreteKLDiv`, exact
three-point divergence gap identities, path-ordered divergence monotonicity, and a strict binary
witness. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `InformationTheory.oneParamExpPotential`: log-partition potential $\psi(t)$.
- `InformationTheory.oneParamExpFamily`: exponentially tilted `PMF X` at parameter $t$.
- `InformationTheory.oneParamExpMean`: mean parameter $\mu(t) = \mathbb{E}_{P_t}[f]$.
- `InformationTheory.oneParamExpFisher`: Fisher information $I(t) = \mathrm{Var}_{P_t}(f)$.

## Main results

- `InformationTheory.oneParamExpPotential_zero`, `InformationTheory.oneParamExpFamily_apply`,
  `InformationTheory.toReal_oneParamExpFamily_apply`, `InformationTheory.support_oneParamExpFamily`,
  `InformationTheory.oneParamExpFamily_zero`: normalization, evaluation, and support invariance.
- `InformationTheory.hasDerivAt_oneParamExpPotential`,
  `InformationTheory.hasDerivAt_oneParamExpMean`, `InformationTheory.oneParamExpFisher_nonneg`,
  `InformationTheory.continuous_oneParamExpFisher`, `InformationTheory.monotone_oneParamExpMean`:
  cumulant derivative laws $\psi'(t) = \mu(t)$ and $\mu'(t) = I(t) \ge 0$, continuity of $I$, and
  monotonicity of $\mu$.
- `InformationTheory.discreteKLDiv_oneParamExpFamily_eq_bregman`,
  `InformationTheory.discreteKLDiv_oneParamExpFamily_eq_integral`,
  `InformationTheory.discreteKLDiv_oneParamExpFamily_eq_integral_rev`: Bregman divergence and
  Fisher integral representations of `InformationTheory.discreteKLDiv`.
- `InformationTheory.discreteKLDiv_oneParamExpFamily_sub_add_eq`,
  `InformationTheory.discreteKLDiv_oneParamExpFamily_sub_add_eq_rev`,
  `InformationTheory.discreteKLDiv_oneParamExpFamily_add_le`,
  `InformationTheory.discreteKLDiv_oneParamExpFamily_add_le_rev`: exact three-point divergence gap
  identities and forward/reversed path-ordered superadditivity.
- `InformationTheory.exists_oneParamExpFisher_pos_and_strict_path_lt_bool`: strict binary witness.

## References

- L. D. Brown, *Fundamentals of Statistical Exponential Families with Applications in Statistical
  Decision Theory*, IMS Lecture Notes—Monograph Series **9**, Institute of Mathematical Statistics,
  1986, `doi:10.1214/lnms/1215466757`.
- S.-i. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs **191**, American Mathematical Society, 2007, `doi:10.1090/mmono/191`.
- L. M. Bregman, *The relaxation method of finding the common point of convex sets and its
  application to the solution of problems in convex programming*, USSR Comput. Math. Math. Phys.
  **7** (1967), 200–217, `doi:10.1016/0041-5553(67)90040-7`.

## Tags

exponential family, Fisher information, Bregman divergence, Kullback-Leibler divergence,
information geometry
-/

public section

open MeasureTheory Real Set
open scoped BigOperators ENNReal

namespace InformationTheory

section OneParamExpFamily

variable {X : Type*}

private lemma oneParamExpSum_pos [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    0 < ∑ x : X, (P₀ x).toReal * Real.exp (t * f x) := by
  obtain ⟨x₀, hx₀⟩ := P₀.support_nonempty
  have hq_pos : 0 < (P₀ x₀).toReal :=
    ENNReal.toReal_pos ((P₀.mem_support_iff x₀).1 hx₀) (P₀.apply_ne_top x₀)
  exact lt_of_lt_of_le (mul_pos hq_pos (Real.exp_pos (t * f x₀)))
    (Finset.single_le_sum (f := fun x : X ↦ (P₀ x).toReal * Real.exp (t * f x))
      (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ x₀))

/-- One-parameter log-partition potential
$\psi(t) = \log \sum_{x \in X} P_0(x) \exp(t f(x))$. -/
noncomputable def oneParamExpPotential [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) : ℝ :=
  Real.log (∑ x : X, (P₀ x).toReal * Real.exp (t * f x))

/-- Unfolding formula for `InformationTheory.oneParamExpPotential`. -/
lemma oneParamExpPotential_def [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    oneParamExpPotential P₀ f t = Real.log (∑ x : X, (P₀ x).toReal * Real.exp (t * f x)) := by rfl

/-- At parameter $t = 0$, the one-parameter log-partition potential vanishes. -/
@[simp, grind =]
theorem oneParamExpPotential_zero [Fintype X] (P₀ : PMF X) (f : X → ℝ) :
    oneParamExpPotential P₀ f 0 = 0 := by
  simp [oneParamExpPotential_def, P₀.sum_toReal_eq_one]

/-- One-parameter exponential family `PMF X` generated by reference `P₀` and statistic `f`. -/
noncomputable def oneParamExpFamily [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((P₀ x).toReal *
    Real.exp (t * f x - oneParamExpPotential P₀ f t))) (by
    set Z : ℝ := ∑ y : X, (P₀ y).toReal * Real.exp (t * f y)
    have hZ : 0 < Z := oneParamExpSum_pos P₀ f t
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le]
    have hsum :
        ∑ x : X, (P₀ x).toReal * Real.exp (t * f x - oneParamExpPotential P₀ f t) = 1 := by
      simp_rw [oneParamExpPotential_def, Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
      rw [Real.exp_log hZ, div_self hZ.ne']
    rw [hsum, ENNReal.ofReal_one])

/-- Unfolding formula for `InformationTheory.oneParamExpFamily`. -/
lemma oneParamExpFamily_def [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    oneParamExpFamily P₀ f t = PMF.ofFintype (fun x ↦ ENNReal.ofReal ((P₀ x).toReal *
      Real.exp (t * f x - oneParamExpPotential P₀ f t))) (by
      set Z : ℝ := ∑ y : X, (P₀ y).toReal * Real.exp (t * f y)
      have hZ : 0 < Z := oneParamExpSum_pos P₀ f t
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le]
      have hsum : ∑ x : X,
          (P₀ x).toReal * Real.exp (t * f x - oneParamExpPotential P₀ f t) = 1 := by
        simp_rw [oneParamExpPotential_def, Real.exp_sub, ← mul_div_assoc, ← Finset.sum_div]
        rw [Real.exp_log hZ, div_self hZ.ne']
      rw [hsum, ENNReal.ofReal_one]) := by rfl

/-- Pointwise `ℝ≥0∞` mass of `oneParamExpFamily P₀ f t` at `x`. -/
@[simp, grind =]
theorem oneParamExpFamily_apply [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) (x : X) :
    oneParamExpFamily P₀ f t x =
      ENNReal.ofReal ((P₀ x).toReal * Real.exp (t * f x - oneParamExpPotential P₀ f t)) := by rfl

/-- Pointwise real probability mass `(oneParamExpFamily P₀ f t x).toReal`. -/
theorem toReal_oneParamExpFamily_apply [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) (x : X) :
    (oneParamExpFamily P₀ f t x).toReal =
      (P₀ x).toReal * Real.exp (t * f x - oneParamExpPotential P₀ f t) := by
  rw [oneParamExpFamily_apply,
    ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le)]

/-- Support invariance for `oneParamExpFamily`. -/
@[simp]
theorem support_oneParamExpFamily [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    (oneParamExpFamily P₀ f t).support = P₀.support := by
  ext x
  rw [PMF.mem_support_iff, PMF.mem_support_iff, oneParamExpFamily_apply, ne_eq,
    ENNReal.ofReal_eq_zero, not_le]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_pos (ENNReal.toReal_pos h (P₀.apply_ne_top x)) (exp_pos _)⟩
  by_contra hpx
  simp [hpx] at h

/-- At parameter $t = 0$, `oneParamExpFamily P₀ f 0` equals `P₀`. -/
@[simp, grind =]
theorem oneParamExpFamily_zero [Fintype X] (P₀ : PMF X) (f : X → ℝ) :
    oneParamExpFamily P₀ f 0 = P₀ := by
  ext x
  simp [ENNReal.ofReal_toReal (P₀.apply_ne_top x)]

/-- Mean expectation $\mu(t) = \sum_{x \in X} p_t(x) f(x)$ under `oneParamExpFamily P₀ f t`. -/
noncomputable def oneParamExpMean [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) : ℝ :=
  ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * f x

/-- Unfolding formula for `InformationTheory.oneParamExpMean`. -/
lemma oneParamExpMean_def [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    oneParamExpMean P₀ f t = ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * f x := by rfl

/-- Fisher information $I(t) = \sum_{x \in X} p_t(x) (f(x) - \mu(t))^2$ of the one-parameter
exponential family `oneParamExpFamily P₀ f`. -/
noncomputable def oneParamExpFisher [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) : ℝ :=
  ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * (f x - oneParamExpMean P₀ f t) ^ 2

/-- Unfolding formula for `InformationTheory.oneParamExpFisher`. -/
lemma oneParamExpFisher_def [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    oneParamExpFisher P₀ f t =
      ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * (f x - oneParamExpMean P₀ f t) ^ 2 := by rfl

/-- First derivative of the one-parameter log-partition potential: $\psi'(t) = \mu(t)$. -/
theorem hasDerivAt_oneParamExpPotential [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    HasDerivAt (oneParamExpPotential P₀ f) (oneParamExpMean P₀ f t) t := by
  let Z : ℝ → ℝ := fun s ↦ ∑ x : X, (P₀ x).toReal * Real.exp (s * f x)
  let Z' : ℝ := ∑ x : X, (P₀ x).toReal * Real.exp (t * f x) * f x
  have hZ_deriv : HasDerivAt Z Z' t := by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    exact ((((hasDerivAt_id' t).mul_const (f x)).congr_deriv
      (one_mul _)).exp.const_mul (P₀ x).toReal).congr_deriv (mul_assoc _ _ _).symm
  have hZ_pos : 0 < Z t := oneParamExpSum_pos P₀ f t
  refine (hZ_deriv.log hZ_pos.ne').congr_deriv ?_
  dsimp only [Z, Z']
  rw [Finset.sum_div, oneParamExpMean_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_oneParamExpFamily_apply, oneParamExpPotential_def, Real.exp_sub,
    Real.exp_log hZ_pos, mul_div_assoc']
  ring

/-- Second derivative of the log-partition potential: $\mu'(t) = I(t)$. -/
theorem hasDerivAt_oneParamExpMean [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    HasDerivAt (oneParamExpMean P₀ f) (oneParamExpFisher P₀ f t) t := by
  -- Step 1: Differentiate the tilted sum defining `oneParamExpMean P₀ f` termwise.
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ x : X, (P₀ x).toReal * Real.exp (s * f x - oneParamExpPotential P₀ f s) * f x)
      (∑ x : X, (P₀ x).toReal * (Real.exp (t * f x - oneParamExpPotential P₀ f t) *
        (f x - oneParamExpMean P₀ f t)) * f x) t := by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have harg : HasDerivAt (fun s : ℝ ↦ s * f x - oneParamExpPotential P₀ f s)
        (f x - oneParamExpMean P₀ f t) t :=
      (((hasDerivAt_id t).mul_const (f x)).congr_deriv (one_mul _)).sub
        (hasDerivAt_oneParamExpPotential P₀ f t)
    exact ((harg.exp).const_mul (P₀ x).toReal).mul_const (f x)
  have heq : (fun s : ℝ ↦ ∑ x : X,
      (P₀ x).toReal * Real.exp (s * f x - oneParamExpPotential P₀ f s) * f x) =
      oneParamExpMean P₀ f := by
    ext s; rw [oneParamExpMean_def]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [toReal_oneParamExpFamily_apply]
  rw [heq] at hsum
  refine hsum.congr_deriv ?_
  -- Step 2: Center the derivative sum around `oneParamExpMean P₀ f t` for `oneParamExpFisher`.
  have hmean_cent :
      ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * (f x - oneParamExpMean P₀ f t) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (oneParamExpFamily P₀ f t).sum_toReal_eq_one, one_mul, ← oneParamExpMean_def, sub_self]
  rw [oneParamExpFisher_def]
  calc
    ∑ x : X, (P₀ x).toReal * (Real.exp (t * f x - oneParamExpPotential P₀ f t) *
        (f x - oneParamExpMean P₀ f t)) * f x
      = ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * (f x - oneParamExpMean P₀ f t) * f x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mul_assoc, ← toReal_oneParamExpFamily_apply]
    _ = ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * (f x - oneParamExpMean P₀ f t) ^ 2 +
          oneParamExpMean P₀ f t *
            ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * (f x - oneParamExpMean P₀ f t) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
    _ = ∑ x : X, (oneParamExpFamily P₀ f t x).toReal * (f x - oneParamExpMean P₀ f t) ^ 2 := by
          rw [hmean_cent, mul_zero, add_zero]

/-- Fisher information `oneParamExpFisher P₀ f t` is always nonnegative. -/
theorem oneParamExpFisher_nonneg [Fintype X] (P₀ : PMF X) (f : X → ℝ) (t : ℝ) :
    0 ≤ oneParamExpFisher P₀ f t :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Continuity of `oneParamExpFisher P₀ f`. -/
@[fun_prop]
theorem continuous_oneParamExpFisher [Fintype X] (P₀ : PMF X) (f : X → ℝ) :
    Continuous (oneParamExpFisher P₀ f) := by
  have hpot : Continuous (oneParamExpPotential P₀ f) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_oneParamExpPotential P₀ f t).continuousAt
  have hmean : Continuous (oneParamExpMean P₀ f) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_oneParamExpMean P₀ f t).continuousAt
  have heq : oneParamExpFisher P₀ f = fun t ↦
      ∑ x : X, (P₀ x).toReal * Real.exp (t * f x - oneParamExpPotential P₀ f t) *
        (f x - oneParamExpMean P₀ f t) ^ 2 := by
    ext t; rw [oneParamExpFisher_def]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [toReal_oneParamExpFamily_apply]
  rw [heq]
  exact continuous_finsetSum _ fun x _ ↦
    (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).sub hpot))).mul ((continuous_const.sub hmean).pow 2)

/-- Monotonicity of the mean parameter `t ↦ oneParamExpMean P₀ f t`. -/
theorem monotone_oneParamExpMean [Fintype X] (P₀ : PMF X) (f : X → ℝ) :
    Monotone (oneParamExpMean P₀ f) :=
  monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_oneParamExpMean P₀ f t).differentiableAt)
    fun t ↦ (hasDerivAt_oneParamExpMean P₀ f t).deriv.symm ▸ oneParamExpFisher_nonneg P₀ f t

/-- Bregman divergence identity for one-parameter exponential families:
`D(P_t ‖ P_{t'}) = ψ(t') - ψ(t) - (t' - t) μ(t)`. -/
theorem discreteKLDiv_oneParamExpFamily_eq_bregman [Fintype X]
    (P₀ : PMF X) (f : X → ℝ) (t t' : ℝ) :
    discreteKLDiv (oneParamExpFamily P₀ f t).toProbDist (oneParamExpFamily P₀ f t').toProbDist =
      oneParamExpPotential P₀ f t' - oneParamExpPotential P₀ f t -
        (t' - t) * oneParamExpMean P₀ f t := by
  rw [discreteKLDiv_eq_sum]
  have hterm : ∀ x : X,
      (oneParamExpFamily P₀ f t).toProbDist x *
        Real.log ((oneParamExpFamily P₀ f t).toProbDist x /
          (oneParamExpFamily P₀ f t').toProbDist x) =
        (oneParamExpFamily P₀ f t x).toReal *
          (oneParamExpPotential P₀ f t' - oneParamExpPotential P₀ f t) -
          (t' - t) * ((oneParamExpFamily P₀ f t x).toReal * f x) := fun x ↦ by
    by_cases hx : P₀ x = 0
    · simp [PMF.toProbDist_apply, hx]
    · have hp_pos : 0 < (P₀ x).toReal := ENNReal.toReal_pos hx (P₀.apply_ne_top x)
      simp_rw [PMF.toProbDist_apply, toReal_oneParamExpFamily_apply]
      rw [mul_div_mul_left _ _ hp_pos.ne', ← Real.exp_sub, Real.log_exp]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    (oneParamExpFamily P₀ f t).sum_toReal_eq_one, one_mul, ← oneParamExpMean_def]

/-- **FTC Bregman–Fisher integral representation**:
`D(P_t ‖ P_{t'}) = ∫ s in t..t', (t' - s) * oneParamExpFisher P₀ f s`. -/
theorem discreteKLDiv_oneParamExpFamily_eq_integral [Fintype X]
    (P₀ : PMF X) (f : X → ℝ) (t t' : ℝ) :
    discreteKLDiv (oneParamExpFamily P₀ f t).toProbDist (oneParamExpFamily P₀ f t').toProbDist =
      ∫ s in t..t', (t' - s) * oneParamExpFisher P₀ f s := by
  let g : ℝ → ℝ := fun s ↦
    discreteKLDiv (oneParamExpFamily P₀ f s).toProbDist (oneParamExpFamily P₀ f t').toProbDist
  have hg_deriv : ∀ s ∈ uIcc t t',
      HasDerivAt g (-((t' - s) * oneParamExpFisher P₀ f s)) s := fun s _ ↦ by
    have heq : g = fun u ↦ oneParamExpPotential P₀ f t' - oneParamExpPotential P₀ f u -
        (t' - u) * oneParamExpMean P₀ f u := by
      ext u; exact discreteKLDiv_oneParamExpFamily_eq_bregman P₀ f u t'
    rw [heq]
    have hd := ((hasDerivAt_const s (oneParamExpPotential P₀ f t')).sub
      (hasDerivAt_oneParamExpPotential P₀ f s)).sub
      (((hasDerivAt_const s t').sub (hasDerivAt_id s)).mul (hasDerivAt_oneParamExpMean P₀ f s))
    refine hd.congr_deriv ?_; simp only [Pi.sub_apply, id_eq]; ring
  have hint : IntervalIntegrable (fun s ↦ -((t' - s) * oneParamExpFisher P₀ f s)) volume t t' :=
    ((continuous_const.sub continuous_id).mul
      (continuous_oneParamExpFisher P₀ f)).neg.intervalIntegrable t t'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint
  rw [intervalIntegral.integral_neg] at hftc
  have hgt' : g t' = 0 := discreteKLDiv_self _
  linarith

/-- Reversed-limits Fisher integral representation:
`D(P_t ‖ P_{t'}) = ∫ s in t'..t, (s - t') * oneParamExpFisher P₀ f s`. -/
theorem discreteKLDiv_oneParamExpFamily_eq_integral_rev [Fintype X]
    (P₀ : PMF X) (f : X → ℝ) (t t' : ℝ) :
    discreteKLDiv (oneParamExpFamily P₀ f t).toProbDist (oneParamExpFamily P₀ f t').toProbDist =
      ∫ s in t'..t, (s - t') * oneParamExpFisher P₀ f s := by
  rw [discreteKLDiv_oneParamExpFamily_eq_integral, intervalIntegral.integral_symm,
    ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- Exact three-point divergence gap identity (forward order):
`D(P_{t₁} ‖ P_{t₃}) - (D(P_{t₁} ‖ P_{t₂}) + D(P_{t₂} ‖ P_{t₃})) = (t₃ - t₂) ∫_{t₁}^{t₂} I(s)`. -/
theorem discreteKLDiv_oneParamExpFamily_sub_add_eq [Fintype X]
    (P₀ : PMF X) (f : X → ℝ) (t₁ t₂ t₃ : ℝ) :
    discreteKLDiv (oneParamExpFamily P₀ f t₁).toProbDist (oneParamExpFamily P₀ f t₃).toProbDist -
        (discreteKLDiv (oneParamExpFamily P₀ f t₁).toProbDist
          (oneParamExpFamily P₀ f t₂).toProbDist +
          discreteKLDiv (oneParamExpFamily P₀ f t₂).toProbDist
            (oneParamExpFamily P₀ f t₃).toProbDist) =
      (t₃ - t₂) * ∫ s in t₁..t₂, oneParamExpFisher P₀ f s := by
  rw [discreteKLDiv_oneParamExpFamily_eq_bregman, discreteKLDiv_oneParamExpFamily_eq_bregman,
    discreteKLDiv_oneParamExpFamily_eq_bregman, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_oneParamExpMean P₀ f s)
      ((continuous_oneParamExpFisher P₀ f).intervalIntegrable t₁ t₂)]
  ring

/-- Exact three-point divergence gap identity (reversed order):
`D(P_{t₃} ‖ P_{t₁}) - (D(P_{t₃} ‖ P_{t₂}) + D(P_{t₂} ‖ P_{t₁})) = (t₂ - t₁) ∫_{t₂}^{t₃} I(s)`. -/
theorem discreteKLDiv_oneParamExpFamily_sub_add_eq_rev [Fintype X]
    (P₀ : PMF X) (f : X → ℝ) (t₁ t₂ t₃ : ℝ) :
    discreteKLDiv (oneParamExpFamily P₀ f t₃).toProbDist (oneParamExpFamily P₀ f t₁).toProbDist -
        (discreteKLDiv (oneParamExpFamily P₀ f t₃).toProbDist
          (oneParamExpFamily P₀ f t₂).toProbDist +
          discreteKLDiv (oneParamExpFamily P₀ f t₂).toProbDist
            (oneParamExpFamily P₀ f t₁).toProbDist) =
      (t₂ - t₁) * ∫ s in t₂..t₃, oneParamExpFisher P₀ f s := by
  rw [discreteKLDiv_oneParamExpFamily_eq_bregman, discreteKLDiv_oneParamExpFamily_eq_bregman,
    discreteKLDiv_oneParamExpFamily_eq_bregman, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_oneParamExpMean P₀ f s)
      ((continuous_oneParamExpFisher P₀ f).intervalIntegrable t₂ t₃)]
  ring

/-- **Path-ordered divergence monotonicity (forward)**: for `t₁ ≤ t₂ ≤ t₃`,
`D(P_{t₁} ‖ P_{t₂}) + D(P_{t₂} ‖ P_{t₃}) ≤ D(P_{t₁} ‖ P_{t₃})`. -/
theorem discreteKLDiv_oneParamExpFamily_add_le [Fintype X]
    (P₀ : PMF X) (f : X → ℝ) {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    discreteKLDiv (oneParamExpFamily P₀ f t₁).toProbDist (oneParamExpFamily P₀ f t₂).toProbDist +
        discreteKLDiv (oneParamExpFamily P₀ f t₂).toProbDist
          (oneParamExpFamily P₀ f t₃).toProbDist ≤
      discreteKLDiv (oneParamExpFamily P₀ f t₁).toProbDist
        (oneParamExpFamily P₀ f t₃).toProbDist := by
  have hdiff := discreteKLDiv_oneParamExpFamily_sub_add_eq P₀ f t₁ t₂ t₃
  linarith [mul_nonneg (sub_nonneg.2 h23)
    (intervalIntegral.integral_nonneg (μ := volume) h12 fun s _ ↦ oneParamExpFisher_nonneg P₀ f s)]

/-- **Path-ordered divergence monotonicity (reversed)**: for `t₁ ≤ t₂ ≤ t₃`,
`D(P_{t₃} ‖ P_{t₂}) + D(P_{t₂} ‖ P_{t₁}) ≤ D(P_{t₃} ‖ P_{t₁})`. -/
theorem discreteKLDiv_oneParamExpFamily_add_le_rev [Fintype X]
    (P₀ : PMF X) (f : X → ℝ) {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) :
    discreteKLDiv (oneParamExpFamily P₀ f t₃).toProbDist (oneParamExpFamily P₀ f t₂).toProbDist +
        discreteKLDiv (oneParamExpFamily P₀ f t₂).toProbDist
          (oneParamExpFamily P₀ f t₁).toProbDist ≤
      discreteKLDiv (oneParamExpFamily P₀ f t₃).toProbDist
        (oneParamExpFamily P₀ f t₁).toProbDist := by
  have hdiff := discreteKLDiv_oneParamExpFamily_sub_add_eq_rev P₀ f t₁ t₂ t₃
  linarith [mul_nonneg (sub_nonneg.2 h12)
    (intervalIntegral.integral_nonneg (μ := volume) h23 fun s _ ↦ oneParamExpFisher_nonneg P₀ f s)]

private lemma bool_exp_mean_eq_true (t : ℝ) :
    oneParamExpMean (PMF.uniformFintype Bool) (fun b ↦ if b then 1 else 0) t =
      (oneParamExpFamily (PMF.uniformFintype Bool) (fun b ↦ if b then 1 else 0) t true).toReal := by
  simp [oneParamExpMean_def]

private lemma bool_exp_fisher_pos (t : ℝ) :
    0 < oneParamExpFisher (PMF.uniformFintype Bool) (fun b ↦ if b then 1 else 0) t := by
  let P₀ := PMF.uniformFintype Bool
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hp_pos : ∀ b : Bool, 0 < (oneParamExpFamily P₀ f t b).toReal := fun b ↦ by
    rw [toReal_oneParamExpFamily_apply]
    exact mul_pos (ENNReal.toReal_pos (by simp [P₀]) (P₀.apply_ne_top b)) (Real.exp_pos _)
  have hsum1 : (oneParamExpFamily P₀ f t true).toReal +
      (oneParamExpFamily P₀ f t false).toReal = 1 := by
    simpa [Fintype.sum_bool] using (oneParamExpFamily P₀ f t).sum_toReal_eq_one
  have hlt1 : (oneParamExpFamily P₀ f t true).toReal < 1 := by linarith [hp_pos false]
  rw [oneParamExpFisher_def, Fintype.sum_bool, bool_exp_mean_eq_true t]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact add_pos (mul_pos (hp_pos true) (sq_pos_of_ne_zero (sub_ne_zero.2 hlt1.ne')))
    (mul_pos (hp_pos false) (sq_pos_of_ne_zero (sub_ne_zero.2 (hp_pos true).ne)))

/-- On `Bool`, there exist a prior `P₀ : PMF Bool` and observable `f : Bool → ℝ` (witnessed by
the symmetric Bernoulli exponential family) whose Fisher information is strictly positive at every
parameter `t : ℝ` and which exhibit strict inequality `<` in both forward and reversed
path-ordered divergence monotonicity along `0 < 1 < 2`. -/
theorem exists_oneParamExpFisher_pos_and_strict_path_lt_bool :
    ∃ (P₀ : PMF Bool) (f : Bool → ℝ),
      (∀ t : ℝ, 0 < oneParamExpFisher P₀ f t) ∧
      discreteKLDiv (oneParamExpFamily P₀ f 0).toProbDist (oneParamExpFamily P₀ f 1).toProbDist +
          discreteKLDiv (oneParamExpFamily P₀ f 1).toProbDist
            (oneParamExpFamily P₀ f 2).toProbDist <
        discreteKLDiv (oneParamExpFamily P₀ f 0).toProbDist
          (oneParamExpFamily P₀ f 2).toProbDist ∧
      discreteKLDiv (oneParamExpFamily P₀ f 2).toProbDist (oneParamExpFamily P₀ f 1).toProbDist +
          discreteKLDiv (oneParamExpFamily P₀ f 1).toProbDist
            (oneParamExpFamily P₀ f 0).toProbDist <
        discreteKLDiv (oneParamExpFamily P₀ f 2).toProbDist
          (oneParamExpFamily P₀ f 0).toProbDist := by
  let P₀ := PMF.uniformFintype Bool
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hstrict_mean : ∀ {a b : ℝ}, a < b → oneParamExpMean P₀ f a < oneParamExpMean P₀ f b := by
    intro a b hab
    have htrue_eq : ∀ s : ℝ, (oneParamExpFamily P₀ f s true).toReal =
        Real.exp s / (Real.exp s + 1) := fun s ↦ by
      rw [toReal_oneParamExpFamily_apply, oneParamExpPotential_def, Fintype.sum_bool]
      simp only [P₀, PMF.uniformFintype_apply, ENNReal.toReal_inv, Fintype.card_bool,
        Nat.cast_ofNat, ENNReal.toReal_ofNat, f, ↓reduceIte, mul_one, Bool.false_eq_true, mul_zero,
        Real.exp_zero]
      rw [Real.exp_sub, Real.exp_log (by positivity)]
      field_simp
    rw [bool_exp_mean_eq_true, bool_exp_mean_eq_true, htrue_eq, htrue_eq,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_strictMono hab]
  refine ⟨P₀, f, bool_exp_fisher_pos, ?_, ?_⟩
  · have hdiff := discreteKLDiv_oneParamExpFamily_sub_add_eq P₀ f 0 1 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_oneParamExpMean P₀ f s)
      ((continuous_oneParamExpFisher P₀ f).intervalIntegrable 0 1)] at hdiff
    linarith [hstrict_mean (by norm_num : (0 : ℝ) < 1)]
  · have hdiff := discreteKLDiv_oneParamExpFamily_sub_add_eq_rev P₀ f 0 1 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_oneParamExpMean P₀ f s)
      ((continuous_oneParamExpFisher P₀ f).intervalIntegrable 1 2)] at hdiff
    linarith [hstrict_mean (by norm_num : (1 : ℝ) < 2)]

end OneParamExpFamily

end InformationTheory
