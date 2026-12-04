/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interval Sobolev Coefficient Hypotheses, Hyperbolic Regularization, and Sign-Linear Inverses

This module provides two reusable analytical building blocks for one-dimensional variational
problems and nonhomogeneous total-variation regularizations, established entirely under standard
Lean axioms:

1. **Interval Sobolev coefficient hypotheses (`PaperLib.SobolevH1`)**:
   For any bounded open interval `(a, b) ⊂ ℝ` (`a < b`) and exponent `p ∈ [1, ∞]`, the predicate
   `PaperLib.SobolevH1.CoeffHypothesis hab α β` expresses that a pair of Sobolev functions
   `α, β ∈ W^{1,p}(a, b)` has continuous representatives on `[a, b]` satisfying `α ≥ 0` and
   `β > 0`. Compactness of `[a, b]` yields uniform two-sided bounds on the continuous
   representatives and almost-everywhere bounds on `TauCeti.W1p.value α` and
   `TauCeti.W1p.value β`, together with stability under constants, addition, positive scalar
   multiplication, a nontrivial smooth witness on `(-1, 1)`, and a sharpness counterexample.
2. **Hyperbolic regularization, set-valued sign graph, and sign-linear inverse
   (`PaperLib.Convex`)**:
   The smooth convex regularization `hyperbolicAbs ε y = √(ε² + y²)` and its piecewise derivative
   `hyperbolicAbsDeriv ε y` (`y / √(ε² + y²)` for `(ε, y) ≠ (0, 0)` and `0` at `(0, 0)`)
   approximate `|y|` uniformly within `ε`, satisfy global convexity and subgradient inequalities,
   and have singleton subdifferentials for `ε > 0`.
   The maximal monotone set-valued sign graph `sgnSet` coincides with `∂|·|`, and the shifted
   monotone graph `sgnLinearMap a b r = a · Sgn(r) + b · r` (`a ≥ 0`, `b > 0`) admits the exact
   single-valued piecewise-linear inverse
   `sgnLinearInv a b r = (max (r - a) 0 - max (-(r + a)) 0) / b`.

## Main definitions

* `PaperLib.SobolevH1.CoeffHypothesis`: nonnegativity of `α` and strict positivity of `β` via
  their continuous representatives on `[a, b]`.
* `PaperLib.Convex.hyperbolicAbs`, `PaperLib.Convex.hyperbolicAbsDeriv`: hyperbolic smooth
  regularization `√(ε² + y²)` of `|y|` and its piecewise derivative (`0` at `(0, 0)`,
  `y / √(ε² + y²)` otherwise).
* `PaperLib.Convex.sgnSet`: set-valued sign graph `Sgn : ℝ → 2^ℝ` matching `∂|·|`.
* `PaperLib.Convex.sgnLinearMap`, `PaperLib.Convex.sgnLinearInv`: shifted monotone sign-linear
  graph `r ↦ a · Sgn(r) + b · r` and its single-valued piecewise-linear inverse.

## Main results

* `PaperLib.SobolevH1.exists_intervalRepresentativeL_abs_le`,
  `PaperLib.SobolevH1.ae_abs_value_le_of_intervalRepresentativeL_le`: uniform and a.e. bounds from
  the continuous representative on `[a, b]`.
* `PaperLib.SobolevH1.CoeffHypothesis.exists_beta_pos_min`,
  `PaperLib.SobolevH1.CoeffHypothesis.ae_alpha_nonneg`,
  `PaperLib.SobolevH1.CoeffHypothesis.ae_beta_pos`,
  `PaperLib.SobolevH1.CoeffHypothesis.exists_ae_alpha_bounds`,
  `PaperLib.SobolevH1.CoeffHypothesis.exists_ae_beta_bounds`: uniform positivity and two-sided
  almost-everywhere bounds under `CoeffHypothesis`.
* `PaperLib.SobolevH1.CoeffHypothesis.of_const`, `PaperLib.SobolevH1.CoeffHypothesis.add`,
  `PaperLib.SobolevH1.CoeffHypothesis.smul`,
  `PaperLib.SobolevH1.exists_nontrivial_coeffHypothesis`,
  `PaperLib.SobolevH1.not_coeffHypothesis_zero_right`: cone closure, nontrivial smooth witness on
  `(-1, 1)`, and zero-right sharpness.
* `PaperLib.Convex.hyperbolicAbs_zero`, `PaperLib.Convex.hyperbolicAbs_sub_abs_le`,
  `PaperLib.Convex.continuous_hyperbolicAbs`, `PaperLib.Convex.abs_hyperbolicAbsDeriv_le_one`,
  `PaperLib.Convex.hasDerivAt_hyperbolicAbs`, `PaperLib.Convex.hyperbolicAbs_add_deriv_mul_sub_le`,
  `PaperLib.Convex.convexOn_hyperbolicAbs`,
  `PaperLib.Convex.subdifferential_hyperbolicAbs_eq_singleton`: approximation, differentiability,
  global convexity, and singleton subdifferential of `hyperbolicAbs`.
* `PaperLib.Convex.mem_sgnSet_iff`, `PaperLib.Convex.subdifferential_abs_eq_sgnSet`,
  `PaperLib.Convex.sgnLinearInv_eq_of_mem_sgnLinearMap`,
  `PaperLib.Convex.mem_sgnLinearMap_sgnLinearInv`: subdifferential identification `∂|·| = Sgn`
  and exact two-sided sign-linear inversion.

## References

* Giovanni Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics
  181, American Mathematical Society, 2017, ISBN 9781470429218, doi:10.1090/gsm/181.
* Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer, 2011, ISBN 9780387709130, doi:10.1007/978-0-387-70914-7.
* Enrico Giusti, *Direct Methods in the Calculus of Variations*, World Scientific, 2003,
  ISBN 9789812380432, doi:10.1142/5002.
* Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  Chapman and Hall/CRC, 2025, ISBN 9781003583004, doi:10.1201/9781003583004.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace PaperLib

namespace SobolevH1

/-! ### Interval Sobolev Coefficient Hypotheses -/

/-- Lebesgue measure restricted to a bounded open interval `(a, b)` is finite. -/
local instance instIsFiniteMeasureVolumeRestrictIoo {a b : ℝ} :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

/-- Nonnegativity and strict positivity of a coefficient pair `(α, β)` in `W^{1,p}(a, b)`
via their continuous representatives on `[a, b]`: `α(x) ≥ 0` and `β(x) > 0` for all
`x ∈ [a, b]`. -/
structure CoeffHypothesis {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    (α β : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) : Prop where
  /-- Pointwise nonnegativity `0 ≤ α(x)` of the continuous representative on `[a, b]`. -/
  alpha_nonneg : ∀ x : Icc a b, 0 ≤ TauCeti.W1p.intervalRepresentativeL hab α x
  /-- Pointwise strict positivity `0 < β(x)` of the continuous representative on `[a, b]`. -/
  beta_pos : ∀ x : Icc a b, 0 < TauCeti.W1p.intervalRepresentativeL hab β x

/-- Compactness of `[a, b]` yields a uniform upper bound on the continuous representative
of any `u ∈ W^{1,p}(a, b)`. -/
theorem exists_intervalRepresentativeL_abs_le {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Icc a b, |TauCeti.W1p.intervalRepresentativeL hab u x| ≤ M := by
  refine ⟨‖TauCeti.W1p.intervalRepresentativeL hab u‖, norm_nonneg _, fun x ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (TauCeti.W1p.intervalRepresentativeL hab u).norm_coe_le_norm x

/-- A uniform pointwise bound on `intervalRepresentativeL hab u` over `[a, b]` transfers to an
almost-everywhere bound on `TauCeti.W1p.value u` over `(a, b)`. -/
theorem ae_abs_value_le_of_intervalRepresentativeL_le {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hab : a < b) (u : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) {M : ℝ}
    (hM : ∀ x : Icc a b, |TauCeti.W1p.intervalRepresentativeL hab u x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), |TauCeti.W1p.value u x| ≤ M := by
  have h1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u
  filter_upwards [h1] with x hx
  simpa only [hx] using hM (projIcc a b hab.le x)

/-- Compactness of `[a, b]` yields a strictly positive uniform lower bound for `β` under
`CoeffHypothesis`. -/
theorem CoeffHypothesis.exists_beta_pos_min {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {α β : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hcoeff : CoeffHypothesis hab α β) :
    ∃ βmin : ℝ, 0 < βmin ∧ ∀ x : Icc a b, βmin ≤ TauCeti.W1p.intervalRepresentativeL hab β x := by
  let g : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL hab β (projIcc a b hab.le x)
  have hg_cont : Continuous g :=
    (TauCeti.W1p.intervalRepresentativeL hab β).continuous.comp continuous_projIcc
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hg_cont.continuousOn
  have hx₀_eq : g x₀ = TauCeti.W1p.intervalRepresentativeL hab β ⟨x₀, hx₀_mem⟩ := by
    simp only [g, projIcc_of_mem hab.le hx₀_mem]
  refine ⟨TauCeti.W1p.intervalRepresentativeL hab β ⟨x₀, hx₀_mem⟩,
    hcoeff.beta_pos ⟨x₀, hx₀_mem⟩, fun x ↦ ?_⟩
  rw [← hx₀_eq]
  have hle : g x₀ ≤ g x := hx₀ x.2
  simpa only [g, projIcc_of_mem hab.le x.2] using hle

/-- Under `CoeffHypothesis`, `0 ≤ TauCeti.W1p.value α x` almost everywhere on `(a, b)`. -/
theorem CoeffHypothesis.ae_alpha_nonneg {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {α β : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hcoeff : CoeffHypothesis hab α β) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ TauCeti.W1p.value α x := by
  have h1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab α
  filter_upwards [h1] with x hx
  simpa only [hx] using hcoeff.alpha_nonneg (projIcc a b hab.le x)

/-- Under `CoeffHypothesis`, `0 < TauCeti.W1p.value β x` almost everywhere on `(a, b)`. -/
theorem CoeffHypothesis.ae_beta_pos {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {α β : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hcoeff : CoeffHypothesis hab α β) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), 0 < TauCeti.W1p.value β x := by
  have h1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab β
  filter_upwards [h1] with x hx
  simpa only [hx] using hcoeff.beta_pos (projIcc a b hab.le x)

/-- Under `CoeffHypothesis`, `0 ≤ TauCeti.W1p.value α x ≤ αmax` almost everywhere on `(a, b)` for
some constant `αmax ≥ 0`. -/
theorem CoeffHypothesis.exists_ae_alpha_bounds {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {α β : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hcoeff : CoeffHypothesis hab α β) :
    ∃ αmax : ℝ, 0 ≤ αmax ∧ ∀ᵐ x ∂volume.restrict (Ioo a b),
      0 ≤ TauCeti.W1p.value α x ∧ TauCeti.W1p.value α x ≤ αmax := by
  obtain ⟨αmax, hαmax_nn, hαmax⟩ := exists_intervalRepresentativeL_abs_le hab α
  refine ⟨αmax, hαmax_nn, ?_⟩
  filter_upwards [hcoeff.ae_alpha_nonneg,
    ae_abs_value_le_of_intervalRepresentativeL_le hab α hαmax] with x h0 hle
  exact ⟨h0, (abs_le.1 hle).2⟩

/-- Under `CoeffHypothesis`, `0 < βmin ≤ TauCeti.W1p.value β x ≤ βmax` almost everywhere on
`(a, b)` for constants `0 < βmin ≤ βmax`. -/
theorem CoeffHypothesis.exists_ae_beta_bounds {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {α β : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} (hcoeff : CoeffHypothesis hab α β) :
    ∃ βmin βmax : ℝ, 0 < βmin ∧ βmin ≤ βmax ∧
      ∀ᵐ x ∂volume.restrict (Ioo a b),
        βmin ≤ TauCeti.W1p.value β x ∧ TauCeti.W1p.value β x ≤ βmax := by
  obtain ⟨βmin, hβmin_pos, hβmin⟩ := hcoeff.exists_beta_pos_min
  obtain ⟨βmax, _, hβmax⟩ := exists_intervalRepresentativeL_abs_le hab β
  have hxa : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have hmin_le_max : βmin ≤ βmax :=
    (hβmin ⟨a, hxa⟩).trans ((le_abs_self _).trans (hβmax ⟨a, hxa⟩))
  have h1 := TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab β
  refine ⟨βmin, βmax, hβmin_pos, hmin_le_max, ?_⟩
  filter_upwards [h1] with x hx
  set q := projIcc a b hab.le x
  have hb : βmin ≤ TauCeti.W1p.intervalRepresentativeL hab β q ∧
      TauCeti.W1p.intervalRepresentativeL hab β q ≤ βmax :=
    ⟨hβmin q, (le_abs_self _).trans (hβmax q)⟩
  simpa only [hx] using hb

/-- Constant functions `c₁ ≥ 0` and `c₂ > 0` satisfy `CoeffHypothesis` on `(a, b)`. -/
theorem CoeffHypothesis.of_const {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b) {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) :
    CoeffHypothesis hab
      (TauCeti.W1p.const c₁ : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p)
      (TauCeti.W1p.const c₂ : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [TauCeti.W1p.intervalRepresentativeL_const]
    exact hc₁
  · rw [TauCeti.W1p.intervalRepresentativeL_const]
    exact hc₂

/-- `CoeffHypothesis` is closed under componentwise addition. -/
theorem CoeffHypothesis.add {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {α₁ β₁ α₂ β₂ : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p}
    (h₁ : CoeffHypothesis hab α₁ β₁) (h₂ : CoeffHypothesis hab α₂ β₂) :
    CoeffHypothesis hab (α₁ + α₂) (β₁ + β₂) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [map_add, ContinuousMap.add_apply]
    exact add_nonneg (h₁.alpha_nonneg x) (h₂.alpha_nonneg x)
  · rw [map_add, ContinuousMap.add_apply]
    exact add_pos (h₁.beta_pos x) (h₂.beta_pos x)

/-- `CoeffHypothesis` is closed under positive scalar multiplication. -/
theorem CoeffHypothesis.smul {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a < b}
    {α β : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p} {c : ℝ} (hc : 0 < c)
    (h : CoeffHypothesis hab α β) :
    CoeffHypothesis hab (c • α) (c • β) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le (h.alpha_nonneg x)
  · rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_pos hc (h.beta_pos x)

private lemma memLp_of_bdd_Ioo_neg_one_one {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}
    {f : ℝ → F} (hf : Continuous f) (C : ℝ) (hC : ∀ x ∈ Ioo (-1 : ℝ) 1, ‖f x‖ ≤ C) :
    MemLp f p (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x hx

/-- Nontrivial smooth witness: for every `p ∈ [1, ∞]`, the nonconstant functions `α(x) = 1 + x²`
and `β(x) = 2 + x` belong to `W^{1,p}(-1, 1)` and satisfy `CoeffHypothesis`. -/
theorem exists_nontrivial_coeffHypothesis {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ (α β : TauCeti.W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ p),
      CoeffHypothesis (neg_lt_self (zero_lt_one : (0 : ℝ) < 1)) α β ∧
      (∀ x : Icc (-1 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL (neg_lt_self (zero_lt_one : (0 : ℝ) < 1)) α x =
          1 + (x : ℝ) ^ 2) ∧
      (∀ x : Icc (-1 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL (neg_lt_self (zero_lt_one : (0 : ℝ) < 1)) β x =
          2 + (x : ℝ)) := by
  let Ω : Opens ℝ := ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  have h1 : (-1 : ℝ) < 1 := neg_lt_self zero_lt_one
  -- Step 1: verify `L^p` integrability and weak gradient for `α(x) = 1 + x²`.
  have hα_0 : MemLp (fun x : ℝ ↦ 1 + x ^ 2) p (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_of_bdd_Ioo_neg_one_one (continuous_const.add (continuous_id.pow 2)) 2 fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith [sq_nonneg x])]
      nlinarith [hx.1, hx.2]
  have hα_1 : MemLp (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x))
      p (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have heq : (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)) =
        fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      ext x; simp [mul_comm]
    rw [heq]
    exact memLp_of_bdd_Ioo_neg_one_one
      ((continuous_const.mul continuous_id).smul continuous_const) 2 fun x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
          abs_mul, Nat.abs_ofNat]
        have hx' := abs_lt.2 hx
        linarith
  have hα_weak : TauCeti.HasWeakFDerivOn volume Ω
      (fun x : ℝ ↦ 1 + x ^ 2)
      (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (2 * x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hd : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x : ℝ ↦ 1 + x ^ 2) (fun x : ℝ ↦ 2 * x) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((continuous_const.add (continuous_id.pow 2)).continuousOn.locallyIntegrableOn
          measurableSet_Ioo)
        ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn
          measurableSet_Ioo) fun x _ ↦ by
          have h := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
          simpa using h.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have hsmul := hd.smul_direction v
    have heq : (v • fun x : ℝ ↦ 2 * x) =
        fun x : ℝ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (2 * x)) v := by
      ext x; simp [mul_comm]
    rw [heq, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  -- Step 2: verify `L^p` integrability and weak gradient for `β(x) = 2 + x`.
  have hβ_0 : MemLp (fun x : ℝ ↦ 2 + x) p (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_of_bdd_Ioo_neg_one_one (continuous_const.add continuous_id) 3 fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
  have hβ_1 : MemLp (fun _ : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ))
      p (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    memLp_of_bdd_Ioo_neg_one_one continuous_const 1 fun _ _ ↦ by
      simp [ContinuousLinearMap.norm_toSpanSingleton]
  have hβ_weak : TauCeti.HasWeakFDerivOn volume Ω
      (fun x : ℝ ↦ 2 + x)
      (fun _ : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hd : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x : ℝ ↦ 2 + x) (fun _ : ℝ ↦ (1 : ℝ)) 1 :=
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        ((continuous_const.add continuous_id).continuousOn.locallyIntegrableOn
          measurableSet_Ioo)
        (continuous_const.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
          have h := (hasDerivAt_id x).const_add (2 : ℝ)
          simpa using h.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have hsmul := hd.smul_direction v
    have heq : (v • fun _ : ℝ ↦ (1 : ℝ)) =
        fun _ : ℝ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) v := by
      ext x; simp
    rw [heq, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  -- Step 3: package `α, β ∈ W^{1,p}(-1, 1)` and identify their continuous representatives.
  obtain ⟨α, hα_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := Ω) (p := p) hα_0 hα_1 hα_weak
  obtain ⟨β, hβ_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := Ω) (p := p) hβ_0 hβ_1 hβ_weak
  have hα_rep : TauCeti.W1p.intervalRepresentativeL h1 α =
      ⟨fun x : Icc (-1 : ℝ) 1 ↦ 1 + (x : ℝ) ^ 2,
        (continuous_const.add (continuous_id.pow 2)).continuousOn.domRestrict⟩ := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff _ _ _).2
    filter_upwards [hα_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simp only [projIcc_of_mem h1.le (Ioo_subset_Icc_self hmem)]
    exact ht
  have hβ_rep : TauCeti.W1p.intervalRepresentativeL h1 β =
      ⟨fun x : Icc (-1 : ℝ) 1 ↦ 2 + (x : ℝ),
        (continuous_const.add continuous_id).continuousOn.domRestrict⟩ := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff _ _ _).2
    filter_upwards [hβ_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simp only [projIcc_of_mem h1.le (Ioo_subset_Icc_self hmem)]
    exact ht
  have hα_eval : ∀ x : Icc (-1 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL h1 α x = 1 + (x : ℝ) ^ 2 := fun x ↦ by
    rw [hα_rep]; rfl
  have hβ_eval : ∀ x : Icc (-1 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL h1 β x = 2 + (x : ℝ) := fun x ↦ by
    rw [hβ_rep]; rfl
  refine ⟨α, β, ⟨fun x ↦ ?_, fun x ↦ ?_⟩, hα_eval, hβ_eval⟩
  · rw [hα_eval]
    nlinarith [sq_nonneg (x : ℝ)]
  · rw [hβ_eval]
    have hx := x.2.1
    linarith

/-- Sharpness witness: the zero function cannot serve as the strictly positive coefficient `β`
in `CoeffHypothesis`. -/
theorem not_coeffHypothesis_zero_right {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hab : a < b)
    (α : TauCeti.W1p volume ⟨Ioo a b, isOpen_Ioo⟩ p) :
    ¬ CoeffHypothesis hab α 0 := by
  intro h
  have hpos := h.beta_pos ⟨a, left_mem_Icc.2 hab.le⟩
  rw [map_zero, ContinuousMap.zero_apply] at hpos
  exact lt_irrefl 0 hpos

end SobolevH1

namespace Convex

/-! ### Hyperbolic Regularization of `|·|` -/

/-- The hyperbolic smooth convex regularization `y ↦ √(ε² + y²)` of `|·|`. -/
@[expose]
def hyperbolicAbs (ε y : ℝ) : ℝ := Real.sqrt (ε ^ 2 + y ^ 2)

/-- Definitional unfolding of `hyperbolicAbs`. -/
theorem hyperbolicAbs_def (ε y : ℝ) : hyperbolicAbs ε y = Real.sqrt (ε ^ 2 + y ^ 2) := rfl

/-- At `ε = 0`, `hyperbolicAbs 0 y = |y|`. -/
@[simp]
theorem hyperbolicAbs_zero (y : ℝ) : hyperbolicAbs 0 y = |y| := by
  simp [hyperbolicAbs, Real.sqrt_sq_eq_abs]

/-- Evenness `hyperbolicAbs ε (-y) = hyperbolicAbs ε y`. -/
theorem hyperbolicAbs_neg (ε y : ℝ) : hyperbolicAbs ε (-y) = hyperbolicAbs ε y := by
  simp [hyperbolicAbs]

/-- Nonnegativity `0 ≤ hyperbolicAbs ε y`. -/
theorem hyperbolicAbs_nonneg (ε y : ℝ) : 0 ≤ hyperbolicAbs ε y := Real.sqrt_nonneg _

/-- Lower bound `|y| ≤ hyperbolicAbs ε y`. -/
theorem abs_le_hyperbolicAbs (ε y : ℝ) : |y| ≤ hyperbolicAbs ε y := by
  rw [← hyperbolicAbs_zero]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

/-- Upper bound `hyperbolicAbs ε y ≤ |ε| + |y|`. -/
theorem hyperbolicAbs_le_abs_add_abs (ε y : ℝ) : hyperbolicAbs ε y ≤ |ε| + |y| := by
  rw [hyperbolicAbs, Real.sqrt_le_left (by positivity)]
  have h1 : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
  have h2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  nlinarith [abs_nonneg ε, abs_nonneg y]

/-- Uniform approximation bound `hyperbolicAbs ε y - |y| ≤ ε` for `ε ≥ 0`. -/
theorem hyperbolicAbs_sub_abs_le {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    hyperbolicAbs ε y - |y| ≤ ε := by
  have h1 := hyperbolicAbs_le_abs_add_abs ε y
  rw [abs_of_nonneg hε] at h1
  linarith

/-- Continuity of `y ↦ hyperbolicAbs ε y`. -/
@[fun_prop]
theorem continuous_hyperbolicAbs (ε : ℝ) : Continuous (hyperbolicAbs ε) := by
  unfold hyperbolicAbs
  exact Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))

/-- The piecewise derivative of `hyperbolicAbs ε`, equal to `0` at `(ε, y) = (0, 0)` and
`y / √(ε² + y²)` otherwise. -/
@[expose]
def hyperbolicAbsDeriv (ε y : ℝ) : ℝ :=
  if ε = 0 ∧ y = 0 then 0 else y / Real.sqrt (ε ^ 2 + y ^ 2)

/-- Definitional unfolding of `hyperbolicAbsDeriv`. -/
theorem hyperbolicAbsDeriv_def (ε y : ℝ) :
    hyperbolicAbsDeriv ε y = if ε = 0 ∧ y = 0 then 0 else y / Real.sqrt (ε ^ 2 + y ^ 2) := rfl

/-- Uniform derivative bound `|hyperbolicAbsDeriv ε y| ≤ 1` for all `ε, y ∈ ℝ`. -/
theorem abs_hyperbolicAbsDeriv_le_one (ε y : ℝ) : |hyperbolicAbsDeriv ε y| ≤ 1 := by
  rw [hyperbolicAbsDeriv]
  split_ifs with h
  · simp
  · have hpos : 0 < ε ^ 2 + y ^ 2 := by
      rcases not_and_or.1 h with hε | hy <;> positivity
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (Real.sqrt_pos.2 hpos)]
    exact abs_le_hyperbolicAbs ε y

/-- Differentiability of `hyperbolicAbs ε` for every `ε ≠ 0`. -/
theorem hasDerivAt_hyperbolicAbs {ε : ℝ} (hε : ε ≠ 0) (y : ℝ) :
    HasDerivAt (hyperbolicAbs ε) (hyperbolicAbsDeriv ε y) y := by
  have hinner : HasDerivAt (fun t : ℝ ↦ ε ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (ε ^ 2)
  have hpos_val : 0 < ε ^ 2 + y ^ 2 := by positivity
  have hsq := HasDerivAt.sqrt hinner hpos_val.ne'
  have heq : (2 * y) / (2 * Real.sqrt (ε ^ 2 + y ^ 2)) = hyperbolicAbsDeriv ε y := by
    rw [hyperbolicAbsDeriv, ite_eq_right (by simp [hε])]
    field_simp [Real.sqrt_ne_zero'.2 hpos_val]
  rwa [heq] at hsq

private lemma add_mul_le_sqrt_mul (ε x y : ℝ) :
    ε ^ 2 + x * y ≤ Real.sqrt (ε ^ 2 + x ^ 2) * Real.sqrt (ε ^ 2 + y ^ 2) := by
  by_cases hnum : ε ^ 2 + x * y ≤ 0
  · exact hnum.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · push Not at hnum
    have hsq : (ε ^ 2 + x * y) ^ 2 ≤ (ε ^ 2 + x ^ 2) * (ε ^ 2 + y ^ 2) := by
      nlinarith [sq_nonneg (ε * (x - y))]
    have hsqrt : ε ^ 2 + x * y ≤ Real.sqrt ((ε ^ 2 + x ^ 2) * (ε ^ 2 + y ^ 2)) :=
      (Real.le_sqrt hnum.le (by positivity)).2 hsq
    rwa [Real.sqrt_mul (by positivity)] at hsqrt

/-- Pointwise subgradient inequality for `hyperbolicAbs ε` when `ε > 0`. -/
theorem hyperbolicAbs_add_deriv_mul_sub_le {ε : ℝ} (hε : 0 < ε) (y z : ℝ) :
    hyperbolicAbs ε y + hyperbolicAbsDeriv ε y * (z - y) ≤ hyperbolicAbs ε z := by
  have hs_pos : 0 < Real.sqrt (ε ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs_sq : Real.sqrt (ε ^ 2 + y ^ 2) ^ 2 = ε ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h1 : hyperbolicAbs ε y + hyperbolicAbsDeriv ε y * (z - y) =
      (ε ^ 2 + y * z) / Real.sqrt (ε ^ 2 + y ^ 2) := by
    rw [hyperbolicAbs, hyperbolicAbsDeriv, ite_eq_right (by simp [hε.ne'])]
    field_simp [hs_pos.ne']
    nlinarith [hs_sq]
  rw [h1, div_le_iff₀ hs_pos, hyperbolicAbs]
  exact mul_comm (Real.sqrt (ε ^ 2 + y ^ 2)) (Real.sqrt (ε ^ 2 + z ^ 2)) ▸
    add_mul_le_sqrt_mul ε y z

/-- Global convexity of `hyperbolicAbs ε` on `ℝ` for every `ε ∈ ℝ`. -/
theorem convexOn_hyperbolicAbs (ε : ℝ) : ConvexOn ℝ Set.univ (hyperbolicAbs ε) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, hyperbolicAbs]
  have hrhs_nn : 0 ≤ a * Real.sqrt (ε ^ 2 + x ^ 2) + b * Real.sqrt (ε ^ 2 + y ^ 2) :=
    add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _)) (mul_nonneg hb (Real.sqrt_nonneg _))
  rw [Real.sqrt_le_left hrhs_nn]
  have hcs := add_mul_le_sqrt_mul ε x y
  have hsqx : Real.sqrt (ε ^ 2 + x ^ 2) ^ 2 = ε ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsqy : Real.sqrt (ε ^ 2 + y ^ 2) ^ 2 = ε ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hcomb : (a * Real.sqrt (ε ^ 2 + x ^ 2) + b * Real.sqrt (ε ^ 2 + y ^ 2)) ^ 2 -
      (ε ^ 2 + (a * x + b * y) ^ 2) =
      2 * a * b * (Real.sqrt (ε ^ 2 + x ^ 2) * Real.sqrt (ε ^ 2 + y ^ 2) - (ε ^ 2 + x * y)) := by
    calc (a * Real.sqrt (ε ^ 2 + x ^ 2) + b * Real.sqrt (ε ^ 2 + y ^ 2)) ^ 2 -
          (ε ^ 2 + (a * x + b * y) ^ 2)
      _ = a ^ 2 * Real.sqrt (ε ^ 2 + x ^ 2) ^ 2 + b ^ 2 * Real.sqrt (ε ^ 2 + y ^ 2) ^ 2 +
          2 * a * b * (Real.sqrt (ε ^ 2 + x ^ 2) * Real.sqrt (ε ^ 2 + y ^ 2)) -
          ((a + b) ^ 2 * ε ^ 2 + (a * x + b * y) ^ 2) := by rw [hab]; ring
      _ = 2 * a * b * (Real.sqrt (ε ^ 2 + x ^ 2) * Real.sqrt (ε ^ 2 + y ^ 2) - (ε ^ 2 +
        x * y)) := by
          rw [hsqx, hsqy]; ring
  have hnonneg : 0 ≤ 2 * a * b *
      (Real.sqrt (ε ^ 2 + x ^ 2) * Real.sqrt (ε ^ 2 + y ^ 2) - (ε ^ 2 + x * y)) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hcs)
  linarith

/-- Identification of the scalar subdifferential `∂(hyperbolicAbs ε)(y) = {hyperbolicAbsDeriv ε y}`
for `ε > 0`. -/
theorem subdifferential_hyperbolicAbs_eq_singleton {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ (hyperbolicAbs ε z : EReal)) y =
      {hyperbolicAbsDeriv ε y} := by
  ext s
  refine (TauCeti.mem_subdifferential_coe_iff (B := innerₗ ℝ) (f := hyperbolicAbs ε)
    (x := y) (y := s)).trans (mem_singleton_iff.symm.trans ?_).symm
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · -- Step 1: the derivative satisfies the subgradient inequality.
    rintro rfl z
    have h := hyperbolicAbs_add_deriv_mul_sub_le hε y z
    linarith [mul_comm (hyperbolicAbsDeriv ε y) (z - y)]
  · -- Step 2: any subgradient is squeezed by right and left difference quotients as `δ → 0⁺`.
    intro h
    have hdiff : HasDerivAt (hyperbolicAbs ε) (hyperbolicAbsDeriv ε y) y :=
      hasDerivAt_hyperbolicAbs hε.ne' y
    have hle : ∀ t : ℝ, s * (t - y) ≤ hyperbolicAbs ε t - hyperbolicAbs ε y :=
      fun t ↦ by linarith [h t]
    have hslope_pos : ∀ δ : ℝ, 0 < δ → s ≤ δ⁻¹ * (hyperbolicAbs ε (y + δ) - hyperbolicAbs ε y) :=
      fun δ hδ ↦ by
        rw [inv_mul_eq_div, le_div_iff₀ hδ]
        have h1 := hle (y + δ)
        linarith
    have hslope_neg : ∀ δ : ℝ, 0 < δ →
        (-δ)⁻¹ * (hyperbolicAbs ε (y + -δ) - hyperbolicAbs ε y) ≤ s :=
      fun δ hδ ↦ by
        rw [inv_mul_eq_div, div_le_iff_of_neg (neg_lt_zero.2 hδ)]
        have h1 := hle (y + -δ)
        linarith
    have htend0 := hasDerivAt_iff_tendsto_slope_zero.1 hdiff
    have htend_pos : Filter.Tendsto
        (fun δ : ℝ ↦ δ⁻¹ * (hyperbolicAbs ε (y + δ) - hyperbolicAbs ε y))
        (nhdsWithin 0 (Ioi 0)) (nhds (hyperbolicAbsDeriv ε y)) := by
      have hsub : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
        nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
      simpa [smul_eq_mul] using htend0.mono_left hsub
    have htend_neg : Filter.Tendsto
        (fun δ : ℝ ↦ (-δ)⁻¹ * (hyperbolicAbs ε (y + -δ) - hyperbolicAbs ε y))
        (nhdsWithin 0 (Ioi 0)) (nhds (hyperbolicAbsDeriv ε y)) := by
      have hcomp : Filter.Tendsto (fun δ : ℝ ↦ -δ) (nhdsWithin 0 (Ioi 0))
          (nhdsWithin (0 : ℝ) {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact mem_compl_singleton_iff.2 (neg_ne_zero.2 hδ.ne')
      simpa [Function.comp_def, smul_eq_mul] using htend0.comp hcomp
    have hmem_ioi : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hle1 : s ≤ hyperbolicAbsDeriv ε y :=
      ge_of_tendsto htend_pos (hmem_ioi.mono fun δ hδ ↦ hslope_pos δ hδ)
    have hle2 : hyperbolicAbsDeriv ε y ≤ s :=
      le_of_tendsto htend_neg (hmem_ioi.mono fun δ hδ ↦ hslope_neg δ hδ)
    exact le_antisymm hle1 hle2

/-! ### Set-Valued Sign Graph and Monotone Sign-Linear Inverse -/

/-- The set-valued sign graph `Sgn : ℝ → 2^ℝ`, equal to `{ξ / |ξ|}` for `ξ ≠ 0` and
`[-1, 1]` at `ξ = 0`. -/
@[expose]
def sgnSet (ξ : ℝ) : Set ℝ :=
  if ξ ≠ 0 then {ξ / |ξ|} else Icc (-1) 1

/-- Definitional unfolding of `sgnSet`. -/
theorem sgnSet_def (ξ : ℝ) :
    sgnSet ξ = if ξ ≠ 0 then {ξ / |ξ|} else Icc (-1) 1 := rfl

/-- Characterization `s ∈ sgnSet ξ ↔ |s| ≤ 1 ∧ s * ξ = |ξ|`. -/
theorem mem_sgnSet_iff {ξ s : ℝ} : s ∈ sgnSet ξ ↔ |s| ≤ 1 ∧ s * ξ = |ξ| := by
  rw [sgnSet_def]
  split_ifs with hξ
  · simp only [mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hξ)]
      · rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq,
          mul_div_cancel_left₀ _ (abs_ne_zero.2 hξ)]
    · rintro ⟨_, hmul⟩
      have hsq : s * |ξ| = ξ := by
        rcases le_or_gt 0 ξ with hge | hlt
        · rw [abs_of_nonneg hge] at hmul ⊢
          exact hmul
        · rw [abs_of_neg hlt] at hmul ⊢
          linarith
      exact eq_div_of_mul_eq (abs_ne_zero.2 hξ) hsq
  · push Not at hξ
    subst hξ
    simp [abs_le]

/-- At `ξ > 0`, `sgnSet ξ = {1}`. -/
theorem sgnSet_of_pos {ξ : ℝ} (hξ : 0 < ξ) : sgnSet ξ = {1} := by
  rw [sgnSet_def, ite_eq_left_iff.2 fun h ↦ absurd hξ.ne' h, abs_of_pos hξ, div_self hξ.ne']

/-- At `ξ < 0`, `sgnSet ξ = {-1}`. -/
theorem sgnSet_of_neg {ξ : ℝ} (hξ : ξ < 0) : sgnSet ξ = {-1} := by
  rw [sgnSet_def, ite_eq_left_iff.2 fun h ↦ absurd hξ.ne h, abs_of_neg hξ,
    div_neg, div_self hξ.ne]

/-- At `ξ = 0`, `sgnSet 0 = [-1, 1]`. -/
@[simp]
theorem sgnSet_zero : sgnSet 0 = Icc (-1) 1 := by
  simp [sgnSet_def]

/-- Pointwise subgradient inequality for `|·|`: if `s ∈ sgnSet ξ`, then
`|ξ| + s * (η - ξ) ≤ |η|`. -/
theorem abs_add_mul_sub_le_of_mem_sgnSet {ξ s : ℝ} (hs : s ∈ sgnSet ξ) (η : ℝ) :
    |ξ| + s * (η - ξ) ≤ |η| := by
  obtain ⟨hs1, hmul⟩ := mem_sgnSet_iff.1 hs
  have h1 : |ξ| + s * (η - ξ) = s * η := by linarith
  rw [h1]
  calc
    s * η ≤ |s * η| := le_abs_self _
    _ = |s| * |η| := abs_mul s η
    _ ≤ 1 * |η| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg η)
    _ = |η| := one_mul _

/-- Identification of the scalar subdifferential `∂|·|(y) = sgnSet y`. -/
theorem subdifferential_abs_eq_sgnSet (y : ℝ) :
    TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) y = sgnSet y := by
  ext s
  refine (TauCeti.mem_subdifferential_coe_iff (B := innerₗ ℝ) (f := fun z : ℝ ↦ |z|)
    (x := y) (y := s)).trans ((mem_sgnSet_iff (ξ := y) (s := s)).trans ?_).symm
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  constructor
  · rintro ⟨hs1, hmul⟩ z
    have h := abs_add_mul_sub_le_of_mem_sgnSet (mem_sgnSet_iff.2 ⟨hs1, hmul⟩) z
    linarith [mul_comm s (z - y)]
  · intro h
    have h0 : |y| + s * (0 - y) ≤ |0| := h 0
    have h2 : |y| + s * (2 * y - y) ≤ |2 * y| := h (2 * y)
    have hpos : |y| + s * (y + 1 - y) ≤ |y + 1| := h (y + 1)
    have hneg : |y| + s * (y - 1 - y) ≤ |y - 1| := h (y - 1)
    simp only [zero_sub, mul_neg, abs_zero] at h0
    have hmul : s * y = |y| := by
      rw [show 2 * y - y = y by ring, abs_mul, Nat.abs_ofNat] at h2
      linarith
    have hs_le : s ≤ 1 := by
      rw [show y + 1 - y = 1 by ring, mul_one] at hpos
      linarith [abs_add_le y 1, abs_one (α := ℝ)]
    have hs_ge : -1 ≤ s := by
      rw [show y - 1 - y = -1 by ring, mul_neg_one] at hneg
      have habs : |y - 1| ≤ |y| + 1 := by
        simpa [sub_eq_add_neg] using abs_add_le y (-1)
      linarith
    exact ⟨abs_le.2 ⟨hs_ge, hs_le⟩, hmul⟩

/-- The monotone set-valued graph `r ↦ a · Sgn(r) + b · r`. -/
@[expose]
def sgnLinearMap (a b r : ℝ) : Set ℝ :=
  {y : ℝ | ∃ s ∈ sgnSet r, y = a * s + b * r}

/-- Definitional unfolding of `sgnLinearMap`. -/
theorem sgnLinearMap_def (a b r : ℝ) :
    sgnLinearMap a b r = {y : ℝ | ∃ s ∈ sgnSet r, y = a * s + b * r} := rfl

/-- The single-valued piecewise-linear inverse `(max (r - a) 0 - max (-(r + a)) 0) / b`
of `sgnLinearMap a b` (for `a ≥ 0`, `b > 0`). -/
@[expose]
def sgnLinearInv (a b r : ℝ) : ℝ :=
  (max (r - a) 0 - max (-(r + a)) 0) / b

/-- Definitional unfolding of `sgnLinearInv`. -/
theorem sgnLinearInv_def (a b r : ℝ) :
    sgnLinearInv a b r = (max (r - a) 0 - max (-(r + a)) 0) / b := rfl

/-- Exact left-inverse identity: if `0 ≤ a`, `0 < b`, and `y ∈ sgnLinearMap a b r`, then
`sgnLinearInv a b y = r`. -/
theorem sgnLinearInv_eq_of_mem_sgnLinearMap {a b r y : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hy : y ∈ sgnLinearMap a b r) :
    sgnLinearInv a b y = r := by
  obtain ⟨s, hs, rfl⟩ := hy
  rw [sgnLinearInv_def]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [sgnSet_of_neg hr_neg, mem_singleton_iff] at hs
    subst hs
    have h1 : a * -1 + b * r - a ≤ 0 := by nlinarith
    have h2 : 0 ≤ -(a * -1 + b * r + a) := by nlinarith
    rw [max_eq_right h1, max_eq_left h2]
    field_simp [hb.ne']
    ring
  · rw [sgnSet_zero, Set.mem_Icc] at hs
    have h1 : a * s + b * 0 - a ≤ 0 := by nlinarith [hs.2]
    have h2 : -(a * s + b * 0 + a) ≤ 0 := by nlinarith [hs.1]
    rw [max_eq_right h1, max_eq_right h2]
    simp
  · rw [sgnSet_of_pos hr_pos, mem_singleton_iff] at hs
    subst hs
    have h1 : 0 ≤ a * 1 + b * r - a := by nlinarith
    have h2 : -(a * 1 + b * r + a) ≤ 0 := by nlinarith
    rw [max_eq_left h1, max_eq_right h2]
    field_simp [hb.ne']
    ring

/-- Forward membership `y ∈ sgnLinearMap a b (sgnLinearInv a b y)` for `0 ≤ a` and `0 < b`. -/
theorem mem_sgnLinearMap_sgnLinearInv {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    y ∈ sgnLinearMap a b (sgnLinearInv a b y) := by
  rw [sgnLinearMap_def, sgnLinearInv_def, mem_ofPred_eq]
  by_cases hgt : a < y
  · -- Step 1: positive outer branch `y > a`.
    have h1 : 0 < y - a := sub_pos.2 hgt
    have h2 : -(y + a) ≤ 0 := by linarith
    rw [max_eq_left h1.le, max_eq_right h2, sub_zero]
    have hr : 0 < (y - a) / b := div_pos h1 hb
    refine ⟨1, by rw [sgnSet_of_pos hr]; exact mem_singleton 1, ?_⟩
    field_simp [hb.ne']
    ring
  · push Not at hgt
    by_cases hlt : y < -a
    · -- Step 2: negative outer branch `y < -a`.
      have h1 : y - a ≤ 0 := by linarith
      have h2 : 0 < -(y + a) := by linarith
      rw [max_eq_right h1, max_eq_left h2.le, zero_sub]
      have hr : -(-(y + a)) / b < 0 := div_neg_of_neg_of_pos (by linarith) hb
      refine ⟨-1, by rw [sgnSet_of_neg hr]; exact mem_singleton (-1), ?_⟩
      field_simp [hb.ne']
      ring
    · -- Step 3: dead-zone branch `-a ≤ y ≤ a`.
      push Not at hlt
      have h1 : y - a ≤ 0 := sub_nonpos.2 hgt
      have h2 : -(y + a) ≤ 0 := by linarith
      rw [max_eq_right h1, max_eq_right h2, sub_self, zero_div]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hy0 : y = 0 := by linarith
        subst hy0
        exact ⟨0, by simp, by ring⟩
      · refine ⟨y / a, ?_, ?_⟩
        · rw [sgnSet_zero, Set.mem_Icc, le_div_iff₀ ha_pos, div_le_iff₀ ha_pos]
          constructor <;> linarith
        · field_simp [ha_pos.ne']
          ring

example :
    (0 : ℝ) ∈ sgnSet 0 ∧
      (1 : ℝ) ∉ sgnSet (-1) ∧
      sgnLinearInv 1 2 5 = 2 ∧
      sgnLinearInv 1 2 0 = 0 ∧
      sgnLinearInv 1 2 (-5) = -2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [sgnSet_of_neg (by norm_num : (-1 : ℝ) < 0), mem_singleton_iff]
    norm_num
  · rw [sgnLinearInv_def]
    norm_num
  · rw [sgnLinearInv_def]
    norm_num
  · rw [sgnLinearInv_def]
    norm_num

end Convex

end PaperLib

end
