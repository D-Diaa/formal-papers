/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Sequential.Ville
public import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic

/-!
# Vector-Valued Sub-$\psi$ Processes, Canonical CGF Generators, and Quadratic Betting

This module develops the paper-independent theory of vector-valued sub-$\psi$ processes over a
real inner product space $E$, canonical cumulant-generating-function (CGF) bounds, predictable
exponential supermartingale processes, admissible parameter domains, and quadratic betting
functions under standard Lean axioms:

1. **Canonical CGF generators ($\psi_N$, $\psi_{E,c}$, $\psi_{G,c}$)** and maximal scale
   $\lambda_{\max}(c)$: `psiNormal`, `psiExp`, `psiGamma`, and `psiMaxScale`, together with
   nonnegativity, monotonicity, and the sub-exponential / sub-gamma comparison and symmetry
   bounds.
2. **Sub-$\psi$ generator axioms**: `IsSubPsiGenerator`, its monotonicity, slope limit at zero,
   and right-continuity at zero, plus verification for `psiNormal`, `psiGamma c`, and `psiExp c`.
3. **Quadratic operator scaling and exponential processes**: `gammaPsi`, `subPsiExpProcess`,
   `subPsiDomain`, and `IsSubPsiProcess`, together with a concrete Rademacher coin-flip witness on
   `Bool` for `psiNormal` and identity variance increment.
4. **Quadratic betting functions**: `chiBetting` and `quadBettingJ`, proving positivity of the
   quadratic denominator `1 + u + u ^ 2 / 3`, the universal quadratic upper bound `u ^ 2 / 6`, and
   the two-sided envelope inequality `chiBetting u ≤ quadBettingJ b` for `|u| ≤ b`.

## Main declarations

* `ProbabilityTheory.psiNormal`, `ProbabilityTheory.psiExp`, `ProbabilityTheory.psiGamma`,
  `ProbabilityTheory.psiMaxScale`: canonical sub-Gaussian, sub-exponential, and sub-gamma CGF
  generators and maximal scale function.
* `ProbabilityTheory.IsSubPsiGenerator`, `ProbabilityTheory.isSubPsiGenerator_psiNormal`,
  `ProbabilityTheory.isSubPsiGenerator_psiGamma`, `ProbabilityTheory.isSubPsiGenerator_psiExp`:
  sub-$\psi$ generator predicate, structural properties, and canonical instantiations.
* `ProbabilityTheory.gammaPsi`, `ProbabilityTheory.subPsiExpProcess`,
  `ProbabilityTheory.subPsiDomain`, `ProbabilityTheory.IsSubPsiProcess`,
  `ProbabilityTheory.exists_nontrivial_isSubPsiProcess`: Hilbert-space operator quadratic form,
  predictable exponential process, admissible domain, sub-$\psi$ process predicate, and concrete
  witness.
* `ProbabilityTheory.chiBetting`, `ProbabilityTheory.quadBettingJ`: quadratic betting and
  two-sided envelope functions with their `u ^ 2 / 6` bounds.
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Private analytic helpers -/

section PrivateHelpers

private lemma strictConvexOn_of_hasDerivAt_two {S U : Set ℝ} {f f' f'' : ℝ → ℝ}
    (hS : Convex ℝ S) (hSU : S ⊆ U) (hU : IsOpen U)
    (hf' : ∀ x ∈ U, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x)
    (hpos : ∀ x ∈ S, 0 < f'' x) :
    StrictConvexOn ℝ S f := by
  refine strictConvexOn_of_deriv2_pos' hS
    (fun x hx ↦ (hf' x (hSU hx)).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have heq : deriv f =ᶠ[𝓝 x] f' :=
    Filter.eventually_of_mem (hU.mem_nhds (hSU hx)) fun y hy ↦ (hf' y hy).deriv
  change 0 < deriv (deriv f) x
  rw [heq.deriv_eq, (hf'' x (hSU hx)).deriv]
  exact hpos x hx

private lemma neg_log_one_sub_sub_sq_div_two_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |-Real.log (1 - x) - x - x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
  let g' : ℝ → ℝ := fun t ↦ t ^ 2 / (1 - t)
  have hderiv : ∀ t, |t| ≤ 1 / 2 → HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : (1 : ℝ) - t ≠ 0 := by linarith [(abs_le.mp ht).2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (-((-1) / (1 - t))) t :=
      (hd1.log h1).neg
    have hd3 : HasDerivAt g (-((-1) / (1 - t)) - 1 - 2 * t / 2) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      exact (hd2.fun_sub (hasDerivAt_id t)).fun_sub hpow
    refine hd3.congr_deriv ?_
    change -((-1) / (1 - t)) - 1 - 2 * t / 2 = t ^ 2 / (1 - t)
    field_simp
    ring
  have hbound : ∀ t, |t| ≤ |x| → |g' t| ≤ 2 * x ^ 2 := by
    intro t ht
    have ht_half : |t| ≤ 1 / 2 := ht.trans hx
    have ht1 : (1 : ℝ) / 2 ≤ 1 - t := by linarith [(abs_le.mp ht_half).2]
    have hsq : t ^ 2 ≤ x ^ 2 := sq_le_sq.mpr ht
    change |t ^ 2 / (1 - t)| ≤ 2 * x ^ 2
    rw [abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (by linarith)]
    calc
      t ^ 2 / (1 - t) ≤ t ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by norm_num) ht1
      _ = 2 * t ^ 2 := by ring
      _ ≤ 2 * x ^ 2 := by linarith
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have hcont : ContinuousOn g (Set.Icc x 0) := fun t ht ↦
      (hderiv t (by
        have htx : |t| ≤ |x| := by
          rw [abs_of_nonpos ht.2, abs_of_neg hx_neg]
          linarith [ht.1]
        exact htx.trans hx)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x 0, HasDerivAt g (g' t) t := fun t ht ↦
      hderiv t (by
        have htx : |t| ≤ |x| := by
          rw [abs_of_neg ht.2, abs_of_neg hx_neg]
          linarith [ht.1]
        exact htx.trans hx)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hx_neg hcont hdiff
    have hgx : g x = x * g' c := by
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0] at hslope
      have hx0 : x ≠ 0 := hx_neg.ne
      field_simp [hx0] at hslope ⊢
      linarith
    have hcx : |c| ≤ |x| := by
      rw [abs_of_neg hc.2, abs_of_neg hx_neg]
      linarith [hc.1]
    calc
      |-Real.log (1 - x) - x - x ^ 2 / 2| = |g x| := rfl
      _ = |x| * |g' c| := by rw [hgx, abs_mul]
      _ ≤ |x| * (2 * x ^ 2) := mul_le_mul_of_nonneg_left (hbound c hcx) (abs_nonneg x)
      _ = 2 * |x| ^ 3 := by rw [← sq_abs x]; ring
  · simp
  · have hcont : ContinuousOn g (Set.Icc 0 x) := fun t ht ↦
      (hderiv t (by
        have htx : |t| ≤ |x| := by
          rw [abs_of_nonneg ht.1, abs_of_pos hx_pos]
          exact ht.2
        exact htx.trans hx)).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo 0 x, HasDerivAt g (g' t) t := fun t ht ↦
      hderiv t (by
        have htx : |t| ≤ |x| := by
          rw [abs_of_pos ht.1, abs_of_pos hx_pos]
          exact ht.2.le
        exact htx.trans hx)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hx_pos hcont hdiff
    have hgx : g x = x * g' c := by
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0] at hslope
      have hx0 : x ≠ 0 := hx_pos.ne'
      field_simp [hx0] at hslope ⊢
      linarith
    have hcx : |c| ≤ |x| := by
      rw [abs_of_pos hc.1, abs_of_pos hx_pos]
      exact hc.2.le
    calc
      |-Real.log (1 - x) - x - x ^ 2 / 2| = |g x| := rfl
      _ = |x| * |g' c| := by rw [hgx, abs_mul]
      _ ≤ |x| * (2 * x ^ 2) := mul_le_mul_of_nonneg_left (hbound c hcx) (abs_nonneg x)
      _ = 2 * |x| ^ 3 := by rw [← sq_abs x]; ring

private lemma cosh_le_exp_sq_div_two (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hsinh : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let k : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
    have hmono : MonotoneOn k (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (fun s _ ↦ ?_) (fun s _ ↦ ?_)
        (fun s hs ↦ ?_)
      · exact ((continuous_id.mul Real.continuous_cosh).sub
          Real.continuous_sinh).continuousWithinAt
      · exact (((hasDerivAt_id s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
          (Real.hasDerivAt_sinh s)).differentiableAt.differentiableWithinAt
      · have hs0 : 0 ≤ s := (interior_Ici.subset hs).le
        have hdk : HasDerivAt k (1 * Real.cosh s + s * Real.sinh s - Real.cosh s) s :=
          ((hasDerivAt_id s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub (Real.hasDerivAt_sinh s)
        rw [hdk.deriv]
        have hsn : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.mpr hs0
        nlinarith
    have hk0 : k 0 ≤ k t := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have hk0_eq : k 0 = 0 := by simp [k]
    rw [hk0_eq] at hk0
    linarith [show k t = t * Real.cosh t - Real.sinh t from rfl]
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.exp (-(t ^ 2 / 2)) * Real.cosh t ≤ 1 := by
    intro t ht
    let h : ℝ → ℝ := fun s ↦ Real.exp (-(s ^ 2 / 2)) * Real.cosh s
    have hd : ∀ s : ℝ, HasDerivAt h
        ((Real.exp (-(s ^ 2 / 2)) * (-s)) * Real.cosh s +
          Real.exp (-(s ^ 2 / 2)) * Real.sinh s) s := fun s ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 2)) (-s) s := by
        simpa using (((hasDerivAt_pow 2 s).div_const (2 : ℝ)).fun_neg).congr_deriv (by ring)
      exact hd1.exp.fun_mul (Real.hasDerivAt_cosh s)
    have hanti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
        (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (interior_Ici.subset hs).le
      rw [(hd s).deriv]
      have hst := hsinh s hs0
      have hepos : 0 < Real.exp (-(s ^ 2 / 2)) := Real.exp_pos _
      nlinarith
    have hh0 : h t ≤ h 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simpa [h] using hh0
  have hmul : Real.exp (-(x ^ 2 / 2)) * Real.cosh x ≤ 1 := by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have h1 := hnonneg (-x) (neg_nonneg.mpr hx)
      simpa [neg_sq, Real.cosh_neg] using h1
  calc
    Real.cosh x = Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (x ^ 2 / 2) * 1 :=
      mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = Real.exp (x ^ 2 / 2) := mul_one _

end PrivateHelpers

/-! ### Canonical CGF generators -/

section CanonicalGenerators

/-- The standard normal (sub-Gaussian) CGF generator $\psi_N(\lambda) = \lambda^2 / 2$. -/
noncomputable def psiNormal (l : ℝ) : ℝ := l ^ 2 / 2

/-- Definitional equality for `psiNormal`. -/
theorem psiNormal_def : psiNormal = fun l : ℝ ↦ l ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `psiNormal`. -/
@[simp, grind =]
theorem psiNormal_apply (l : ℝ) : psiNormal l = l ^ 2 / 2 := by rfl

/-- Evaluation of `psiNormal` at zero. -/
theorem psiNormal_zero : psiNormal 0 = 0 := by norm_num

/-- Nonnegativity of `psiNormal`. -/
theorem psiNormal_nonneg (l : ℝ) : 0 ≤ psiNormal l := by
  rw [psiNormal_apply]
  positivity

/-- Monotonicity of `psiNormal` on $[0, \infty)$. -/
theorem psiNormal_monotoneOn : MonotoneOn psiNormal (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [psiNormal_apply, psiNormal_apply]
  nlinarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]

/-- The sub-gamma CGF generator $\psi_{G,c}(\lambda) = \lambda^2 / (2(1 - c\lambda))$. -/
noncomputable def psiGamma (c l : ℝ) : ℝ := l ^ 2 / (2 * (1 - c * l))

/-- Definitional equality for `psiGamma`. -/
theorem psiGamma_def : psiGamma = fun c l : ℝ ↦ l ^ 2 / (2 * (1 - c * l)) := by rfl

/-- Pointwise evaluation of `psiGamma`. -/
@[simp, grind =]
theorem psiGamma_apply (c l : ℝ) : psiGamma c l = l ^ 2 / (2 * (1 - c * l)) := by rfl

/-- At scale parameter `c = 0`, `psiGamma 0` agrees with `psiNormal`. -/
theorem psiGamma_zero_left (l : ℝ) : psiGamma 0 l = l ^ 2 / 2 := by simp

/-- Evaluation of `psiGamma` at `l = 0`. -/
theorem psiGamma_zero_right (c : ℝ) : psiGamma c 0 = 0 := by simp

/-- Nonnegativity of `psiGamma c l` whenever `c * l < 1`. -/
theorem psiGamma_nonneg {c l : ℝ} (hcl : c * l < 1) : 0 ≤ psiGamma c l := by
  rw [psiGamma_apply]
  exact div_nonneg (sq_nonneg l) (by linarith)

/-- The sub-exponential CGF generator $\psi_{E,c}(\lambda)$, equal to $\lambda^2 / 2$ for
$c = 0$ and $(-\log(1 - c\lambda) - c\lambda) / c^2$ for $c \ne 0$. -/
noncomputable def psiExp (c l : ℝ) : ℝ :=
  if c = 0 then l ^ 2 / 2 else (-Real.log (1 - c * l) - c * l) / c ^ 2

/-- Definitional equality for `psiExp`. -/
theorem psiExp_def :
    psiExp = fun c l : ℝ ↦
      if c = 0 then l ^ 2 / 2 else (-Real.log (1 - c * l) - c * l) / c ^ 2 := by
  rfl

/-- Pointwise evaluation of `psiExp`. -/
theorem psiExp_apply (c l : ℝ) :
    psiExp c l = if c = 0 then l ^ 2 / 2 else (-Real.log (1 - c * l) - c * l) / c ^ 2 := by
  rfl

/-- At scale parameter `c = 0`, `psiExp 0 l = l ^ 2 / 2`. -/
@[simp, grind =]
theorem psiExp_zero_left (l : ℝ) : psiExp 0 l = l ^ 2 / 2 := by
  rw [psiExp_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Formula for `psiExp c l` when `c ≠ 0`. -/
theorem psiExp_of_ne_zero {c : ℝ} (hc : c ≠ 0) (l : ℝ) :
    psiExp c l = (-Real.log (1 - c * l) - c * l) / c ^ 2 := by
  rw [psiExp_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hc h).elim

/-- Evaluation of `psiExp c` at `l = 0`. -/
@[simp, grind =]
theorem psiExp_zero_right (c : ℝ) : psiExp c 0 = 0 := by
  by_cases hc : c = 0 <;> simp [psiExp_apply, hc]

/-- Nonnegativity of `psiExp c l` whenever `c * l < 1`. -/
theorem psiExp_nonneg {c l : ℝ} (hcl : c * l < 1) : 0 ≤ psiExp c l := by
  by_cases hc : c = 0
  · subst hc
    rw [psiExp_zero_left]
    positivity
  · rw [psiExp_of_ne_zero hc]
    exact div_nonneg (Real.neg_log_one_sub_sub_nonneg hcl) (sq_nonneg c)

/-- Domination of the sub-exponential CGF generator by the sub-gamma CGF generator on
`0 ≤ c * l < 1`. -/
theorem psiExp_le_psiGamma {c l : ℝ} (h0 : 0 ≤ c * l) (hcl : c * l < 1) :
    psiExp c l ≤ psiGamma c l := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [psiExp_of_ne_zero hc, psiGamma_apply]
    have hle := Real.neg_log_one_sub_sub_le h0 hcl
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    calc
      (-Real.log (1 - c * l) - c * l) / c ^ 2
          ≤ ((c * l) ^ 2 / (2 * (1 - c * l))) / c ^ 2 :=
        div_le_div_of_nonneg_right hle hc2.le
      _ = l ^ 2 / (2 * (1 - c * l)) := by
        field_simp

/-- Evaluation of `psiExp` at unit scale `c = 1`. -/
theorem psiExp_one_eq (x : ℝ) : psiExp 1 x = -Real.log (1 - x) - x := by
  rw [psiExp_of_ne_zero one_ne_zero]
  simp

/-- Quadratic symmetry bound for `psiExp 1`: for `|x| ≤ b < 1`,
`psiExp 1 x ≤ (x / b) ^ 2 * psiExp 1 b`. -/
theorem psiExp_one_symm_le {x b : ℝ} (hx : |x| ≤ b) (hb : b < 1) :
    psiExp 1 x ≤ (x / b) ^ 2 * psiExp 1 b := by
  rcases eq_or_lt_of_le ((abs_nonneg x).trans hx) with rfl | hb_pos
  · have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg x))
    subst hx0
    simp
  · have hxb1 : |x| < 1 := hx.trans_lt hb
    have hbb1 : |b| < 1 := by rwa [abs_of_pos hb_pos]
    have hsx : HasSum (fun m : ℕ ↦ x ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) (psiExp 1 x) := by
      have h0 := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_natCast hxb1)
      have htail : -Real.log (1 - x) - ∑ i ∈ Finset.range 2, x ^ i / (i : ℝ) = psiExp 1 x := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, psiExp_one_eq]
        simp [sub_eq_add_neg]
      simpa [htail] using h0
    have hsb : HasSum (fun m : ℕ ↦ b ^ (m + 2) / ((m + 2 : ℕ) : ℝ)) (psiExp 1 b) := by
      have h0 := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_natCast hbb1)
      have htail : -Real.log (1 - b) - ∑ i ∈ Finset.range 2, b ^ i / (i : ℝ) = psiExp 1 b := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, psiExp_one_eq]
        simp [sub_eq_add_neg]
      simpa [htail] using h0
    have hsb_mul := hsb.mul_left ((x / b) ^ 2)
    refine hsx.tsum_eq.symm.trans_le (hsb_mul.tsum_eq.symm ▸ ?_)
    refine hsx.summable.tsum_le_tsum (fun m ↦ ?_) hsb_mul.summable
    have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hpow : x ^ m ≤ b ^ m := by
      calc
        x ^ m ≤ |x ^ m| := le_abs_self _
        _ = |x| ^ m := abs_pow x m
        _ ≤ b ^ m := pow_le_pow_left₀ (abs_nonneg x) hx m
    have hterm : x ^ (m + 2) / ((m + 2 : ℕ) : ℝ) ≤
        x ^ 2 * b ^ m / ((m + 2 : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hm_pos.le
      rw [pow_add, mul_comm (x ^ m) (x ^ 2)]
      exact mul_le_mul_of_nonneg_left hpow (sq_nonneg x)
    refine hterm.trans_eq ?_
    have hb0 : b ≠ 0 := hb_pos.ne'
    field_simp
    ring

/-- The maximal scale $\lambda_{\max}(c) \in (0, \infty]$, equal to $\infty$ for $c \le 0$ and
$1 / c$ for $c > 0$. -/
noncomputable def psiMaxScale (c : ℝ) : ℝ≥0∞ :=
  if c ≤ 0 then ⊤ else ENNReal.ofReal (1 / c)

/-- Definitional equality for `psiMaxScale`. -/
theorem psiMaxScale_def :
    psiMaxScale = fun c : ℝ ↦ if c ≤ 0 then ⊤ else ENNReal.ofReal (1 / c) := by
  rfl

/-- Pointwise evaluation of `psiMaxScale`. -/
theorem psiMaxScale_apply (c : ℝ) :
    psiMaxScale c = if c ≤ 0 then ⊤ else ENNReal.ofReal (1 / c) := by
  rfl

/-- Maximal scale equals `⊤` when `c ≤ 0`. -/
theorem psiMaxScale_of_nonpos {c : ℝ} (hc : c ≤ 0) : psiMaxScale c = ⊤ := by
  rw [psiMaxScale_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h hc).elim

/-- Maximal scale equals `ENNReal.ofReal (1 / c)` when `0 < c`. -/
theorem psiMaxScale_of_pos {c : ℝ} (hc : 0 < c) : psiMaxScale c = ENNReal.ofReal (1 / c) := by
  rw [psiMaxScale_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hc.not_ge h).elim

/-- Positivity of `psiMaxScale c` for every real `c`. -/
theorem psiMaxScale_pos (c : ℝ) : 0 < psiMaxScale c := by
  by_cases hc : c ≤ 0
  · simp [psiMaxScale_of_nonpos hc]
  · rw [psiMaxScale_of_pos (lt_of_not_ge hc)]
    exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr (lt_of_not_ge hc))

/-- Any nonnegative real `l` strictly below `psiMaxScale c` satisfies `c * l < 1`. -/
theorem mul_lt_one_of_coe_lt_psiMaxScale {c l : ℝ} (hl : 0 ≤ l)
    (hlt : ENNReal.ofReal l < psiMaxScale c) :
    c * l < 1 := by
  by_cases hc : c ≤ 0
  · have hcl : c * l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hl
    linarith
  · have hc_pos : 0 < c := lt_of_not_ge hc
    rw [psiMaxScale_of_pos hc_pos, ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hc_pos)] at hlt
    exact (lt_div_iff₀' hc_pos).mp hlt

end CanonicalGenerators

/-! ### Sub-$\psi$ generator predicate and canonical instances -/

section IsSubPsiGenerator

/-- Predicate characterizing a canonical sub-$\psi$ CGF generator `ψ : ℝ → ℝ` on `[0, lmax)`. -/
def IsSubPsiGenerator (ψ : ℝ → ℝ) (lmax : ℝ≥0∞) : Prop :=
  0 < lmax ∧
  ψ 0 = 0 ∧
  (∀ l : ℝ, 0 ≤ l → ENNReal.ofReal l < lmax → 0 ≤ ψ l) ∧
  StrictConvexOn ℝ {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax} ψ ∧
  HasDerivWithinAt ψ 0 (Set.Ici 0) 0 ∧
  ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun l : ℝ ↦ 2 * ψ l / l ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds c)

/-- Definitional equality for `IsSubPsiGenerator`. -/
theorem isSubPsiGenerator_def :
    IsSubPsiGenerator = fun ψ lmax ↦
      0 < lmax ∧
      ψ 0 = 0 ∧
      (∀ l : ℝ, 0 ≤ l → ENNReal.ofReal l < lmax → 0 ≤ ψ l) ∧
      StrictConvexOn ℝ {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax} ψ ∧
      HasDerivWithinAt ψ 0 (Set.Ici 0) 0 ∧
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto (fun l : ℝ ↦ 2 * ψ l / l ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  rfl

/-- Characterization of `IsSubPsiGenerator`. -/
@[simp, grind =]
theorem isSubPsiGenerator_iff (ψ : ℝ → ℝ) (lmax : ℝ≥0∞) :
    IsSubPsiGenerator ψ lmax ↔
      0 < lmax ∧
      ψ 0 = 0 ∧
      (∀ l : ℝ, 0 ≤ l → ENNReal.ofReal l < lmax → 0 ≤ ψ l) ∧
      StrictConvexOn ℝ {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax} ψ ∧
      HasDerivWithinAt ψ 0 (Set.Ici 0) 0 ∧
      ∃ c : ℝ, 0 < c ∧
        Filter.Tendsto (fun l : ℝ ↦ 2 * ψ l / l ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  rfl

namespace IsSubPsiGenerator

variable {ψ : ℝ → ℝ} {lmax : ℝ≥0∞}

/-- Every sub-$\psi$ generator has a strictly positive maximal scale `lmax`. -/
theorem lmax_pos (h : IsSubPsiGenerator ψ lmax) : 0 < lmax := h.1

/-- Every sub-$\psi$ generator vanishes at zero. -/
theorem map_zero (h : IsSubPsiGenerator ψ lmax) : ψ 0 = 0 := h.2.1

/-- Every sub-$\psi$ generator is nonnegative on `[0, lmax)`. -/
theorem nonneg (h : IsSubPsiGenerator ψ lmax) {l : ℝ} (hl : 0 ≤ l)
    (hlmax : ENNReal.ofReal l < lmax) :
    0 ≤ ψ l :=
  h.2.2.1 l hl hlmax

/-- Every sub-$\psi$ generator is strictly convex on `[0, lmax)`. -/
theorem strictConvexOn (h : IsSubPsiGenerator ψ lmax) :
    StrictConvexOn ℝ {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax} ψ :=
  h.2.2.2.1

/-- Every sub-$\psi$ generator has zero right derivative at `0`. -/
theorem hasDerivWithinAt_zero (h : IsSubPsiGenerator ψ lmax) :
    HasDerivWithinAt ψ 0 (Set.Ici 0) 0 :=
  h.2.2.2.2.1

/-- Every sub-$\psi$ generator has a positive quadratic second-order limit at `0+`. -/
theorem exists_second_order_limit (h : IsSubPsiGenerator ψ lmax) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun l : ℝ ↦ 2 * ψ l / l ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) :=
  h.2.2.2.2.2

/-- Every sub-$\psi$ generator is monotone on `[0, lmax)`. -/
theorem monotoneOn (h : IsSubPsiGenerator ψ lmax) :
    MonotoneOn ψ {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax} := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  rcases eq_or_lt_of_le hx.1 with hx0 | hx_pos
  · rw [← hx0, h.map_zero]
    exact h.nonneg hy.1 hy.2
  · have h0mem : (0 : ℝ) ∈ {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax} :=
      ⟨le_rfl, by simpa using h.lmax_pos⟩
    have hy_pos : 0 < y := hx_pos.trans hlt
    have ha : 0 ≤ 1 - x / y := sub_nonneg.mpr ((div_le_one hy_pos).mpr hxy)
    have hb : 0 ≤ x / y := div_nonneg hx.1 hy_pos.le
    have hab : (1 - x / y) + x / y = 1 := by ring
    have hcomb : (1 - x / y) • (0 : ℝ) + (x / y) • y = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ x hy_pos.ne'
    have hconv := h.strictConvexOn.convexOn.2 h0mem hy ha hb hab
    rw [hcomb, h.map_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
    calc
      ψ x ≤ (x / y) * ψ y := hconv
      _ ≤ 1 * ψ y :=
        mul_le_mul_of_nonneg_right ((div_le_one hy_pos).mpr hxy) (h.nonneg hy.1 hy.2)
      _ = ψ y := one_mul _

/-- The secant slope `ψ l / l` converges to `0` as `l → 0+`. -/
theorem tendsto_div_zero (h : IsSubPsiGenerator ψ lmax) :
    Filter.Tendsto (fun l : ℝ ↦ ψ l / l) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp h.hasDerivWithinAt_zero
  have hs : (Set.Ici (0 : ℝ)) \ {0} = Set.Ioi 0 := by
    ext x
    simp [lt_iff_le_and_ne, ne_comm]
  rw [hs] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l _
  simp only [slope_def_field, h.map_zero, sub_zero]

/-- Every sub-$\psi$ generator is continuous from the right at `0`. -/
theorem continuousWithinAt_zero (h : IsSubPsiGenerator ψ lmax) :
    ContinuousWithinAt ψ (Set.Ici 0) 0 :=
  h.hasDerivWithinAt_zero.continuousWithinAt

end IsSubPsiGenerator

private lemma convex_subPsiDomain_psiMaxScale (c : ℝ) :
    Convex ℝ {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < psiMaxScale c} := by
  by_cases hc : c ≤ 0
  · have hset : {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < psiMaxScale c} = Set.Ici 0 := by
      ext l
      simp [psiMaxScale_of_nonpos hc]
    rw [hset]
    exact convex_Ici (0 : ℝ)
  · have hc_pos : 0 < c := lt_of_not_ge hc
    have hset : {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < psiMaxScale c} = Set.Ico 0 (1 / c) := by
      ext l
      change (0 ≤ l ∧ ENNReal.ofReal l < psiMaxScale c) ↔ l ∈ Set.Ico 0 (1 / c)
      rw [Set.mem_Ico, psiMaxScale_of_pos hc_pos]
      constructor
      · rintro ⟨hl, hlt⟩
        rw [ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hc_pos)] at hlt
        exact ⟨hl, hlt⟩
      · rintro ⟨hl, hlt⟩
        exact ⟨hl, (ENNReal.ofReal_lt_ofReal_iff (one_div_pos.mpr hc_pos)).mpr hlt⟩
    rw [hset]
    exact convex_Ico 0 (1 / c)

/-- `psiNormal` is a sub-$\psi$ generator on `[0, ⊤)`. -/
theorem isSubPsiGenerator_psiNormal : IsSubPsiGenerator psiNormal ⊤ := by
  refine ⟨(by simp : (0 : ℝ≥0∞) < ⊤), psiNormal_zero, fun l _ _ ↦ psiNormal_nonneg l, ?_, ?_,
    ⟨1, one_pos, ?_⟩⟩
  · have hset : {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < (⊤ : ℝ≥0∞)} = Set.Ici 0 := by
      ext l; simp
    rw [hset]
    have hf' : ∀ x : ℝ, HasDerivAt psiNormal x x := fun x ↦ by
      rw [psiNormal_def]
      simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    exact strictConvexOn_of_hasDerivAt_two (convex_Ici (0 : ℝ)) (Set.subset_univ _) isOpen_univ
      (fun x _ ↦ hf' x) (fun x _ ↦ hasDerivAt_id x) fun _ _ ↦ one_pos
  · have hd : HasDerivAt psiNormal 0 0 := by
      rw [psiNormal_def]
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const (2 : ℝ)
    exact hd.hasDerivWithinAt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl0 : l ≠ 0 := (Set.mem_Ioi.mp hl).ne'
    rw [psiNormal_apply]
    field_simp [hl0]

/-- For every `c : ℝ`, `psiGamma c` is a sub-$\psi$ generator on `[0, psiMaxScale c)`. -/
theorem isSubPsiGenerator_psiGamma (c : ℝ) :
    IsSubPsiGenerator (psiGamma c) (psiMaxScale c) := by
  let S : Set ℝ := {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < psiMaxScale c}
  let U : Set ℝ := {x : ℝ | c * x < 1}
  have hS_conv : Convex ℝ S := convex_subPsiDomain_psiMaxScale c
  have hSU : S ⊆ U := fun l hl ↦ mul_lt_one_of_coe_lt_psiMaxScale hl.1 hl.2
  have hU_open : IsOpen U := isOpen_lt (continuous_const.mul continuous_id) continuous_const
  let f' : ℝ → ℝ := fun x ↦ x * (2 - c * x) / (2 * (1 - c * x) ^ 2)
  let f'' : ℝ → ℝ := fun x ↦ 1 / (1 - c * x) ^ 3
  have hf' : ∀ x ∈ U, HasDerivAt (psiGamma c) (f' x) x := by
    intro x hx
    have hcx : 1 - c * x ≠ 0 := by
      have hx' : c * x < 1 := hx
      linarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - c * t)) (-2 * c) x := by
      have hd2a : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) x := by
        simpa using ((hasDerivAt_id x).const_mul c).const_sub (1 : ℝ)
      simpa [mul_neg] using hd2a.const_mul (2 : ℝ)
    have hdiv := hd1.fun_div hd2 (mul_ne_zero two_ne_zero hcx)
    refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      rw [psiGamma_apply])).congr_deriv ?_
    change (2 * x * (2 * (1 - c * x)) - x ^ 2 * (-2 * c)) / (2 * (1 - c * x)) ^ 2 = f' x
    simp only [f']
    field_simp
    ring
  have hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x := by
    intro x hx
    have hcx : 1 - c * x ≠ 0 := by
      have hx' : c * x < 1 := hx
      linarith
    have hd_num : HasDerivAt (fun t : ℝ ↦ t * (2 - c * t)) (2 - 2 * c * x) x := by
      have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 - c * t) (-c) x := by
        simpa using ((hasDerivAt_id x).const_mul c).const_sub (2 : ℝ)
      refine ((hasDerivAt_id x).fun_mul hd_lin).congr_deriv ?_
      simp only [id_eq]
      ring
    have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * (1 - c * t) ^ 2)
        (-4 * c * (1 - c * x)) x := by
      have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) x := by
        simpa using ((hasDerivAt_id x).const_mul c).const_sub (1 : ℝ)
      have hd_sq : HasDerivAt (fun t : ℝ ↦ (1 - c * t) ^ 2)
          (2 * (1 - c * x) ^ 1 * (-c)) x := hd_lin.pow 2
      refine (hd_sq.const_mul (2 : ℝ)).congr_deriv ?_
      ring
    have hden0 : 2 * (1 - c * x) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hcx)
    have hdiv := hd_num.fun_div hd_den hden0
    refine hdiv.congr_deriv ?_
    change ((2 - 2 * c * x) * (2 * (1 - c * x) ^ 2) -
        x * (2 - c * x) * (-4 * c * (1 - c * x))) / (2 * (1 - c * x) ^ 2) ^ 2 = f'' x
    simp only [f'']
    field_simp
    ring
  have hpos : ∀ x ∈ S, 0 < f'' x := fun x hx ↦ by
    have hxU : c * x < 1 := hSU hx
    exact one_div_pos.mpr (pow_pos (by linarith) 3)
  refine ⟨psiMaxScale_pos c, psiGamma_zero_right c,
    fun l hl hlt ↦ psiGamma_nonneg (mul_lt_one_of_coe_lt_psiMaxScale hl hlt),
    strictConvexOn_of_hasDerivAt_two hS_conv hSU hU_open hf' hf'' hpos, ?_, ⟨1, one_pos, ?_⟩⟩
  · have h0U : (0 : ℝ) ∈ U := by simp [U]
    have hd0 := hf' 0 h0U
    simp only [f', zero_mul, zero_div] at hd0
    exact hd0.hasDerivWithinAt
  · have hcont : ContinuousAt (fun l : ℝ ↦ 1 / (1 - c * l)) 0 := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by norm_num)
    have hlim : Filter.Tendsto (fun l : ℝ ↦ 1 / (1 - c * l))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using hcont.continuousWithinAt.tendsto
    refine hlim.congr' ?_
    have hnhds : {l : ℝ | c * l < 1} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      nhdsWithin_le_nhds (hU_open.mem_nhds (by simp [U]))
    filter_upwards [self_mem_nhdsWithin, hnhds] with l hl hcl
    have hl0 : l ≠ 0 := (Set.mem_Ioi.mp hl).ne'
    have h1cl : 1 - c * l ≠ 0 := by
      have : c * l < 1 := hcl
      linarith
    rw [psiGamma_apply]
    field_simp [hl0, h1cl]

/-- For every `c : ℝ`, `psiExp c` is a sub-$\psi$ generator on `[0, psiMaxScale c)`. -/
theorem isSubPsiGenerator_psiExp (c : ℝ) :
    IsSubPsiGenerator (psiExp c) (psiMaxScale c) := by
  by_cases hc : c = 0
  · subst hc
    have hfn : psiExp 0 = psiNormal := by
      ext l
      simp
    rw [hfn, psiMaxScale_of_nonpos le_rfl]
    exact isSubPsiGenerator_psiNormal
  · let S : Set ℝ := {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < psiMaxScale c}
    let U : Set ℝ := {x : ℝ | c * x < 1}
    have hS_conv : Convex ℝ S := convex_subPsiDomain_psiMaxScale c
    have hSU : S ⊆ U := fun l hl ↦ mul_lt_one_of_coe_lt_psiMaxScale hl.1 hl.2
    have hU_open : IsOpen U := isOpen_lt (continuous_const.mul continuous_id) continuous_const
    let f' : ℝ → ℝ := fun x ↦ x / (1 - c * x)
    let f'' : ℝ → ℝ := fun x ↦ 1 / (1 - c * x) ^ 2
    have hf' : ∀ x ∈ U, HasDerivAt (psiExp c) (f' x) x := by
      intro x hx
      have hcx : 1 - c * x ≠ 0 := by
        have hx' : c * x < 1 := hx
        linarith
      have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) x := by
        simpa using ((hasDerivAt_id x).const_mul c).const_sub (1 : ℝ)
      have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - c * t)) (-((-c) / (1 - c * x))) x :=
        (hd_lin.log hcx).neg
      have hd_num : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - c * t) - c * t)
          (-((-c) / (1 - c * x)) - c) x :=
        hd_log.fun_sub (by simpa using (hasDerivAt_id x).const_mul c)
      have hd_div := hd_num.div_const (c ^ 2)
      refine (hd_div.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        rw [psiExp_of_ne_zero hc])).congr_deriv ?_
      simp only [f']
      field_simp [hc, hcx]
      ring
    have hf'' : ∀ x ∈ U, HasDerivAt f' (f'' x) x := by
      intro x hx
      have hcx : 1 - c * x ≠ 0 := by
        have hx' : c * x < 1 := hx
        linarith
      have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - c * t) (-c) x := by
        simpa using ((hasDerivAt_id x).const_mul c).const_sub (1 : ℝ)
      have hdiv := (hasDerivAt_id x).fun_div hd_den hcx
      refine hdiv.congr_deriv ?_
      change (1 * (1 - c * x) - x * (-c)) / (1 - c * x) ^ 2 = f'' x
      simp only [f'']
      field_simp [hcx]
      ring
    have hpos : ∀ x ∈ S, 0 < f'' x := fun x hx ↦ by
      have hxU : c * x < 1 := hSU hx
      exact one_div_pos.mpr (pow_pos (by linarith) 2)
    refine ⟨psiMaxScale_pos c, psiExp_zero_right c,
      fun l hl hlt ↦ psiExp_nonneg (mul_lt_one_of_coe_lt_psiMaxScale hl hlt),
      strictConvexOn_of_hasDerivAt_two hS_conv hSU hU_open hf' hf'' hpos, ?_, ⟨1, one_pos, ?_⟩⟩
    · have h0U : (0 : ℝ) ∈ U := by simp [U]
      have hd0 := hf' 0 h0U
      simp only [f', zero_div] at hd0
      exact hd0.hasDerivWithinAt
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let δ := min (1 / (2 * |c|)) (ε / (4 * |c|))
      have hc_abs : 0 < |c| := abs_pos.mpr hc
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      refine ⟨δ, hδ_pos, fun {l} hl_pos hdist ↦ ?_⟩
      have hl_pos' : 0 < l := Set.mem_Ioi.mp hl_pos
      have hl_lt : l < δ := by
        simpa [Real.dist_eq, abs_of_pos hl_pos'] using hdist
      have hcl_half : |c * l| ≤ 1 / 2 := by
        have h1 : l ≤ 1 / (2 * |c|) := hl_lt.le.trans (min_le_left _ _)
        rw [abs_mul, abs_of_pos hl_pos']
        calc
          |c| * l ≤ |c| * (1 / (2 * |c|)) := mul_le_mul_of_nonneg_left h1 hc_abs.le
          _ = 1 / 2 := by field_simp [hc_abs.ne']
      have hrem := neg_log_one_sub_sub_sq_div_two_abs_le hcl_half
      have heq : 2 * psiExp c l / l ^ 2 - 1 =
          2 / (c ^ 2 * l ^ 2) * (-Real.log (1 - c * l) - c * l - (c * l) ^ 2 / 2) := by
        rw [psiExp_of_ne_zero hc]
        field_simp [hc, hl_pos'.ne']
      rw [Real.dist_eq, heq, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 / (c ^ 2 * l ^ 2))]
      calc
        2 / (c ^ 2 * l ^ 2) * |-Real.log (1 - c * l) - c * l - (c * l) ^ 2 / 2|
            ≤ 2 / (c ^ 2 * l ^ 2) * (2 * |c * l| ^ 3) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
        _ = 4 * |c| * l := by
          rw [abs_mul, abs_of_pos hl_pos', ← sq_abs c]
          field_simp [hc_abs.ne', hl_pos'.ne']
          ring
        _ < 4 * |c| * (ε / (4 * |c|)) :=
          mul_lt_mul_of_pos_left (hl_lt.trans_le (min_le_right _ _)) (by positivity)
        _ = ε := by field_simp [hc_abs.ne']

end IsSubPsiGenerator

/-! ### Quadratic operator scaling, exponential process, and sub-$\psi$ processes -/

section SubPsiProcessDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic operator-scaled CGF map
$\Gamma_\psi(A, \theta) = \frac{\psi(\|\theta\|)}{\|\theta\|^2} \langle \theta, A\theta \rangle$
with $\Gamma_\psi(A, 0) = 0$ (tested via the equivalent norm condition `‖θ‖ = 0`). -/
noncomputable def gammaPsi (ψ : ℝ → ℝ) (A : E →L[ℝ] E) (θ : E) : ℝ :=
  if ‖θ‖ = 0 then 0 else (ψ ‖θ‖ / ‖θ‖ ^ 2) * ⟪θ, A θ⟫_ℝ

/-- Definitional equality for `gammaPsi`. -/
theorem gammaPsi_def (ψ : ℝ → ℝ) (A : E →L[ℝ] E) :
    gammaPsi ψ A = fun θ : E ↦ if ‖θ‖ = 0 then 0 else (ψ ‖θ‖ / ‖θ‖ ^ 2) * ⟪θ, A θ⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `gammaPsi`. -/
theorem gammaPsi_apply (ψ : ℝ → ℝ) (A : E →L[ℝ] E) (θ : E) :
    gammaPsi ψ A θ = if ‖θ‖ = 0 then 0 else (ψ ‖θ‖ / ‖θ‖ ^ 2) * ⟪θ, A θ⟫_ℝ := by
  rfl

/-- Evaluation of `gammaPsi` at `θ = 0`. -/
@[simp, grind =]
theorem gammaPsi_zero (ψ : ℝ → ℝ) (A : E →L[ℝ] E) : gammaPsi ψ A 0 = 0 := by
  rw [gammaPsi_apply, norm_zero]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Formula for `gammaPsi` when `θ ≠ 0`. -/
theorem gammaPsi_of_ne_zero (ψ : ℝ → ℝ) (A : E →L[ℝ] E) {θ : E} (hθ : θ ≠ 0) :
    gammaPsi ψ A θ = (ψ ‖θ‖ / ‖θ‖ ^ 2) * ⟪θ, A θ⟫_ℝ := by
  rw [gammaPsi_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hθ (norm_eq_zero.mp h)).elim

/-- Nonnegativity of `gammaPsi ψ A θ` when `0 ≤ ψ ‖θ‖` and `0 ≤ ⟪θ, A θ⟫_ℝ`. -/
theorem gammaPsi_nonneg {ψ : ℝ → ℝ} {A : E →L[ℝ] E} {θ : E}
    (hψ : 0 ≤ ψ ‖θ‖) (hA : 0 ≤ ⟪θ, A θ⟫_ℝ) :
    0 ≤ gammaPsi ψ A θ := by
  by_cases hθ : θ = 0
  · simp [hθ]
  · rw [gammaPsi_of_ne_zero _ _ hθ]
    positivity

/-- Domination of `gammaPsi ψ A θ` under a quadratic operator bound `⟪x, A x⟫_ℝ ≤ ν * ‖x‖ ^ 2`
with nonnegative scalar `ν ≥ 0`. -/
theorem gammaPsi_le_mul_psi {ψ : ℝ → ℝ} {A : E →L[ℝ] E} {ν : ℝ} (hν : 0 ≤ ν)
    (hA : ∀ x, ⟪x, A x⟫_ℝ ≤ ν * ‖x‖ ^ 2) {θ : E} (hψ : 0 ≤ ψ ‖θ‖) :
    gammaPsi ψ A θ ≤ ν * ψ ‖θ‖ := by
  by_cases hθ : θ = 0
  · subst hθ
    rw [gammaPsi_zero, norm_zero]
    rw [norm_zero] at hψ
    exact mul_nonneg hν hψ
  · rw [gammaPsi_of_ne_zero _ _ hθ]
    have hnorm : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ
    calc
      (ψ ‖θ‖ / ‖θ‖ ^ 2) * ⟪θ, A θ⟫_ℝ
          ≤ (ψ ‖θ‖ / ‖θ‖ ^ 2) * (ν * ‖θ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hA θ) (div_nonneg hψ (sq_nonneg ‖θ‖))
      _ = ν * ψ ‖θ‖ := by
        field_simp [hnorm]

/-- Operator-norm bound `gammaPsi ψ A θ ≤ ‖A‖ * ψ ‖θ‖` whenever `0 ≤ ψ ‖θ‖`. -/
theorem gammaPsi_le_opNorm_mul_psi {ψ : ℝ → ℝ} {A : E →L[ℝ] E} {θ : E}
    (hψ : 0 ≤ ψ ‖θ‖) :
    gammaPsi ψ A θ ≤ ‖A‖ * ψ ‖θ‖ := by
  refine gammaPsi_le_mul_psi (norm_nonneg A) (fun x ↦ ?_) hψ
  calc
    ⟪x, A x⟫_ℝ ≤ ‖x‖ * ‖A x‖ := real_inner_le_norm x (A x)
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

/-- The predictable sub-$\psi$ exponential process
`exp (∑ s ∈ Ico 1 (t + 1), (l * ⟪v s ω, ξ s ω⟫ - gammaPsi ψ (ΔV s ω) (l • v s ω)))`. -/
noncomputable def subPsiExpProcess {Ω : Type*} (ψ : ℝ → ℝ) (ξ : ℕ → Ω → E)
    (ΔV : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E) (l : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (∑ s ∈ Finset.Ico 1 (t + 1),
    (l * ⟪v s ω, ξ s ω⟫_ℝ - gammaPsi ψ (ΔV s ω) (l • v s ω)))

/-- Definitional equality for `subPsiExpProcess`. -/
theorem subPsiExpProcess_def {Ω : Type*} (ψ : ℝ → ℝ) (ξ : ℕ → Ω → E)
    (ΔV : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E) (l : ℝ) :
    subPsiExpProcess ψ ξ ΔV v l = fun t ω ↦ Real.exp (∑ s ∈ Finset.Ico 1 (t + 1),
      (l * ⟪v s ω, ξ s ω⟫_ℝ - gammaPsi ψ (ΔV s ω) (l • v s ω))) := by
  rfl

/-- Pointwise evaluation of `subPsiExpProcess`. -/
@[simp, grind =]
theorem subPsiExpProcess_apply {Ω : Type*} (ψ : ℝ → ℝ) (ξ : ℕ → Ω → E)
    (ΔV : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E) (l : ℝ) (t : ℕ) (ω : Ω) :
    subPsiExpProcess ψ ξ ΔV v l t ω = Real.exp (∑ s ∈ Finset.Ico 1 (t + 1),
      (l * ⟪v s ω, ξ s ω⟫_ℝ - gammaPsi ψ (ΔV s ω) (l • v s ω))) := by
  rfl

/-- At time `t = 0`, `subPsiExpProcess ψ ξ ΔV v l 0` equals `fun _ ↦ 1`. -/
@[simp, grind =]
theorem subPsiExpProcess_zero {Ω : Type*} (ψ : ℝ → ℝ) (ξ : ℕ → Ω → E)
    (ΔV : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E) (l : ℝ) :
    subPsiExpProcess ψ ξ ΔV v l 0 = fun _ ↦ 1 := by
  ext ω
  simp

/-- Multiplicative one-step update for `subPsiExpProcess`. -/
theorem subPsiExpProcess_succ {Ω : Type*} (ψ : ℝ → ℝ) (ξ : ℕ → Ω → E)
    (ΔV : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E) (l : ℝ) (t : ℕ) (ω : Ω) :
    subPsiExpProcess ψ ξ ΔV v l (t + 1) ω =
      subPsiExpProcess ψ ξ ΔV v l t ω *
        Real.exp (l * ⟪v (t + 1) ω, ξ (t + 1) ω⟫_ℝ -
          gammaPsi ψ (ΔV (t + 1) ω) (l • v (t + 1) ω)) := by
  rw [subPsiExpProcess_apply, subPsiExpProcess_apply, ← Real.exp_add]
  congr 1
  exact Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1) _

/-- Strict positivity of `subPsiExpProcess`. -/
theorem subPsiExpProcess_pos {Ω : Type*} (ψ : ℝ → ℝ) (ξ : ℕ → Ω → E)
    (ΔV : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E) (l : ℝ) (t : ℕ) (ω : Ω) :
    0 < subPsiExpProcess ψ ξ ΔV v l t ω :=
  Real.exp_pos _

/-- Nonnegativity of `subPsiExpProcess`. -/
theorem subPsiExpProcess_nonneg {Ω : Type*} (ψ : ℝ → ℝ) (ξ : ℕ → Ω → E)
    (ΔV : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E) (l : ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ subPsiExpProcess ψ ξ ΔV v l t ω :=
  (subPsiExpProcess_pos ψ ξ ΔV v l t ω).le

end SubPsiProcessDefs

section SubPsiDomainAndProcess

/-- Admissible scale parameter domain $\Lambda_t(M)$ up to horizon `t` given scale weights `M`. -/
def subPsiDomain (lmax : ℝ≥0∞) (M : ℕ → ℝ) (t : ℕ) : Set ℝ :=
  {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax ∧
    ∀ s ∈ Finset.Ico 1 (t + 1), ENNReal.ofReal (l * M s) < lmax}

/-- Definitional equality for `subPsiDomain`. -/
theorem subPsiDomain_def (lmax : ℝ≥0∞) (M : ℕ → ℝ) (t : ℕ) :
    subPsiDomain lmax M t = {l : ℝ | 0 ≤ l ∧ ENNReal.ofReal l < lmax ∧
      ∀ s ∈ Finset.Ico 1 (t + 1), ENNReal.ofReal (l * M s) < lmax} := by
  rfl

/-- Membership characterization for `subPsiDomain`. -/
@[simp, grind =]
theorem mem_subPsiDomain_iff {lmax : ℝ≥0∞} {M : ℕ → ℝ} {t : ℕ} {l : ℝ} :
    l ∈ subPsiDomain lmax M t ↔
      0 ≤ l ∧ ENNReal.ofReal l < lmax ∧
        ∀ s ∈ Finset.Ico 1 (t + 1), ENNReal.ofReal (l * M s) < lmax := by
  rfl

/-- Admissible scale domains shrink monotonically with horizon `t`. -/
theorem subPsiDomain_antitone (lmax : ℝ≥0∞) (M : ℕ → ℝ) :
    Antitone (subPsiDomain lmax M) := by
  intro t₁ t₂ hle l hl
  refine ⟨hl.1, hl.2.1, fun s hs ↦ hl.2.2 s ?_⟩
  exact Finset.Ico_subset_Ico le_rfl (Nat.succ_le_succ hle) hs

/-- Zero always belongs to `subPsiDomain lmax M t` whenever `0 < lmax`. -/
theorem zero_mem_subPsiDomain {lmax : ℝ≥0∞} (hlmax : 0 < lmax) (M : ℕ → ℝ) (t : ℕ) :
    0 ∈ subPsiDomain lmax M t := by
  refine ⟨le_rfl, by simpa using hlmax, fun s _ ↦ by simpa using hlmax⟩

/-- A pair `(ξ, ΔV)` of `E`-valued increments and positive semidefinite operator increments forms
a vector-valued sub-$\psi$ process with maximal scale `lmax` if for every unit direction `u` and
admissible scale `0 ≤ l < lmax`, the predictable exponential process is a `P`-supermartingale. -/
def IsSubPsiProcess {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (ψ : ℝ → ℝ) (lmax : ℝ≥0∞)
    (ξ : ℕ → Ω → E) (ΔV : ℕ → Ω → (E →L[ℝ] E)) : Prop :=
  0 < lmax ∧
  (∀ t, StronglyMeasurable[ℱ t] (ξ t)) ∧
  (∀ t, StronglyMeasurable[ℱ t] (ΔV t)) ∧
  (∀ t ω u, 0 ≤ ⟪u, ΔV t ω u⟫_ℝ) ∧
  ∀ u : E, ‖u‖ = 1 → ∀ l : ℝ, 0 ≤ l → ENNReal.ofReal l < lmax →
    MeasureTheory.Supermartingale (subPsiExpProcess ψ ξ ΔV (fun _ _ ↦ u) l) ℱ P

/-- Definitional equality for `IsSubPsiProcess`. -/
theorem isSubPsiProcess_def {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (ψ : ℝ → ℝ) (lmax : ℝ≥0∞)
    (ξ : ℕ → Ω → E) (ΔV : ℕ → Ω → (E →L[ℝ] E)) :
    IsSubPsiProcess ℱ P ψ lmax ξ ΔV =
      (0 < lmax ∧
      (∀ t, StronglyMeasurable[ℱ t] (ξ t)) ∧
      (∀ t, StronglyMeasurable[ℱ t] (ΔV t)) ∧
      (∀ t ω u, 0 ≤ ⟪u, ΔV t ω u⟫_ℝ) ∧
      ∀ u : E, ‖u‖ = 1 → ∀ l : ℝ, 0 ≤ l → ENNReal.ofReal l < lmax →
        MeasureTheory.Supermartingale (subPsiExpProcess ψ ξ ΔV (fun _ _ ↦ u) l) ℱ P) := by
  rfl

/-- Characterization of `IsSubPsiProcess`. -/
@[simp, grind =]
theorem isSubPsiProcess_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (ψ : ℝ → ℝ) (lmax : ℝ≥0∞)
    (ξ : ℕ → Ω → E) (ΔV : ℕ → Ω → (E →L[ℝ] E)) :
    IsSubPsiProcess ℱ P ψ lmax ξ ΔV ↔
      0 < lmax ∧
      (∀ t, StronglyMeasurable[ℱ t] (ξ t)) ∧
      (∀ t, StronglyMeasurable[ℱ t] (ΔV t)) ∧
      (∀ t ω u, 0 ≤ ⟪u, ΔV t ω u⟫_ℝ) ∧
      ∀ u : E, ‖u‖ = 1 → ∀ l : ℝ, 0 ≤ l → ENNReal.ofReal l < lmax →
        MeasureTheory.Supermartingale (subPsiExpProcess ψ ξ ΔV (fun _ _ ↦ u) l) ℱ P := by
  rfl

namespace IsSubPsiProcess

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {ψ : ℝ → ℝ} {lmax : ℝ≥0∞}
  {ξ : ℕ → Ω → E} {ΔV : ℕ → Ω → (E →L[ℝ] E)}

/-- Positivity of the maximal scale `lmax` for a sub-$\psi$ process. -/
theorem lmax_pos (h : IsSubPsiProcess ℱ P ψ lmax ξ ΔV) : 0 < lmax := h.1

/-- Adaptedness of the increment sequence `ξ`. -/
theorem stronglyMeasurable_xi (h : IsSubPsiProcess ℱ P ψ lmax ξ ΔV) (t : ℕ) :
    StronglyMeasurable[ℱ t] (ξ t) :=
  h.2.1 t

/-- Adaptedness of the variance operator sequence `ΔV`. -/
theorem stronglyMeasurable_deltaV (h : IsSubPsiProcess ℱ P ψ lmax ξ ΔV) (t : ℕ) :
    StronglyMeasurable[ℱ t] (ΔV t) :=
  h.2.2.1 t

/-- Positive semidefiniteness of every variance operator `ΔV t ω`. -/
theorem inner_nonneg (h : IsSubPsiProcess ℱ P ψ lmax ξ ΔV) (t : ℕ) (ω : Ω) (u : E) :
    0 ≤ ⟪u, ΔV t ω u⟫_ℝ :=
  h.2.2.2.1 t ω u

/-- Supermartingale property of the directional exponential process along unit directions `u` and
admissible scales `l`. -/
theorem supermartingale (h : IsSubPsiProcess ℱ P ψ lmax ξ ΔV)
    {u : E} (hu : ‖u‖ = 1) {l : ℝ} (hl : 0 ≤ l) (hlmax : ENNReal.ofReal l < lmax) :
    MeasureTheory.Supermartingale (subPsiExpProcess ψ ξ ΔV (fun _ _ ↦ u) l) ℱ P :=
  h.2.2.2.2 u hu l hl hlmax

end IsSubPsiProcess

section Witness

private noncomputable abbrev rademacherCoin : Measure Bool :=
  bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩

private def rademacherFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with
      | zero => omega
      | succ _ => exact le_rfl
  le' i := by
    cases i with
    | zero => exact bot_le
    | succ _ => exact le_rfl

private def rademacherXi : ℕ → Bool → ℝ
  | 1, b => if b then 1 else -1
  | _, _ => 0

private noncomputable def rademacherDeltaV : ℕ → Bool → (ℝ →L[ℝ] ℝ) :=
  fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ

/-- Concrete nontrivial witness of `IsSubPsiProcess` on `Bool` with a symmetric Rademacher coin
flip at time `1`, `E = ℝ`, `ψ = psiNormal`, `lmax = ⊤`, and `ΔV = id`. -/
theorem exists_nontrivial_isSubPsiProcess :
    Nontrivial Bool ∧
      ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (ξ : ℕ → Bool → ℝ) (ΔV : ℕ → Bool → (ℝ →L[ℝ] ℝ)),
        IsProbabilityMeasure P ∧
        IsSubPsiProcess ℱ P psiNormal ⊤ ξ ΔV ∧
        (∀ t ω, ΔV t ω = ContinuousLinearMap.id ℝ ℝ) ∧
        ξ 1 true ≠ ξ 1 false ∧
        ∫ b, ξ 1 b ∂P = 0 := by
  refine ⟨inferInstance, rademacherCoin, rademacherFiltration, rademacherXi, rademacherDeltaV,
    inferInstance, ?_, fun _ _ ↦ rfl, by norm_num [rademacherXi], ?_⟩
  · refine ⟨(by simp : (0 : ℝ≥0∞) < ⊤), ?_, fun _ ↦ stronglyMeasurable_const,
      fun _ _ u ↦ real_inner_self_nonneg, ?_⟩
    · intro t
      cases t with
      | zero =>
        change StronglyMeasurable[⊥] (fun _ : Bool ↦ (0 : ℝ))
        exact stronglyMeasurable_const
      | succ k =>
        change StronglyMeasurable[⊤] (rademacherXi (k + 1))
        exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
    · intro u hu l hl _
      let f := subPsiExpProcess psiNormal rademacherXi rademacherDeltaV (fun _ _ ↦ u) l
      have hu2 : u ^ 2 = 1 := by
        have h1 : |u| = 1 := by simpa [Real.norm_eq_abs] using hu
        rw [← sq_abs u, h1, one_pow]
      have hgamma : ∀ t ω,
          gammaPsi psiNormal (rademacherDeltaV t ω) (l • u) = l ^ 2 / 2 := by
        intro t ω
        by_cases hl0 : l = 0
        · simp [hl0]
        · have hlu0 : l • u ≠ 0 := by
            intro h
            have hnorm := congrArg norm h
            rw [norm_smul, hu, Real.norm_eq_abs, mul_one, norm_zero, abs_eq_zero] at hnorm
            exact hl0 hnorm
          rw [gammaPsi_of_ne_zero _ _ hlu0]
          have hnorm : ‖l • u‖ = l := by
            rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hl, mul_one]
          have hinn : ⟪l • u, rademacherDeltaV t ω (l • u)⟫_ℝ = l ^ 2 := by
            simp only [rademacherDeltaV, ContinuousLinearMap.id_apply]
            rw [real_inner_self_eq_norm_sq, hnorm]
          rw [hnorm, psiNormal_apply, hinn]
          field_simp [hl0]
      have hadp : StronglyAdapted rademacherFiltration f := fun t ↦ by
        cases t with
        | zero =>
          change StronglyMeasurable[⊥] (f 0)
          simp only [f, subPsiExpProcess_zero]
          exact stronglyMeasurable_const
        | succ k =>
          change StronglyMeasurable[⊤] (f (k + 1))
          exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
      refine supermartingale_of_setIntegral_succ_le hadp (fun _ ↦ Integrable.of_finite) ?_
      intro t s hs
      cases t with
      | zero =>
        change MeasurableSet[⊥] s at hs
        rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
        · simp
        · simp only [Measure.restrict_univ, subPsiExpProcess_zero, integral_const,
            probReal_univ, one_smul]
          have hf1 : ∀ b : Bool,
              subPsiExpProcess psiNormal rademacherXi rademacherDeltaV (fun _ _ ↦ u) l 1 b =
                Real.exp (l * (u * rademacherXi 1 b) - l ^ 2 / 2) := by
            intro b
            rw [subPsiExpProcess_succ,
              show subPsiExpProcess psiNormal rademacherXi rademacherDeltaV
                (fun _ _ ↦ u) l 0 b = 1 by simp,
              one_mul, hgamma 1 b, RCLike.inner_apply, conj_trivial,
              mul_comm (rademacherXi 1 b) u]
          simp only [Nat.zero_add, hf1, integral_bernoulliMeasure, smul_eq_mul]
          have hxt : rademacherXi 1 true = 1 := rfl
          have hxf : rademacherXi 1 false = -1 := rfl
          have hexp :
              (2⁻¹ : ℝ) * Real.exp (l * (u * rademacherXi 1 true) - l ^ 2 / 2) +
                (1 - (2⁻¹ : ℝ)) * Real.exp (l * (u * rademacherXi 1 false) - l ^ 2 / 2) =
              Real.cosh (l * u) * Real.exp (-(l ^ 2 / 2)) := by
            rw [hxt, hxf]
            simp only [mul_one, mul_neg, sub_eq_add_neg, Real.exp_add, Real.cosh_eq]
            ring
          rw [hexp]
          have hcosh : Real.cosh (l * u) ≤ Real.exp (l ^ 2 / 2) := by
            have hle := cosh_le_exp_sq_div_two (l * u)
            rwa [mul_pow, hu2, mul_one] at hle
          calc
            Real.cosh (l * u) * Real.exp (-(l ^ 2 / 2))
                ≤ Real.exp (l ^ 2 / 2) * Real.exp (-(l ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right hcosh (Real.exp_pos _).le
            _ = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      | succ k =>
        refine setIntegral_mono_on (Integrable.of_finite.integrableOn)
          (Integrable.of_finite.integrableOn) (rademacherFiltration.le (k + 1) s hs) ?_
        intro b _
        have hstep : f (k + 1 + 1) b = f (k + 1) b * Real.exp (-(l ^ 2 / 2)) := by
          simp only [f, subPsiExpProcess_succ]
          have hxi0 : rademacherXi (k + 1 + 1) b = 0 := by simp [rademacherXi]
          rw [hxi0, inner_zero_right, mul_zero, zero_sub, hgamma (k + 1 + 1) b]
        change f (k + 1 + 1) b ≤ f (k + 1) b
        rw [hstep]
        have hexp_le : Real.exp (-(l ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg l])
        calc
          f (k + 1) b * Real.exp (-(l ^ 2 / 2)) ≤ f (k + 1) b * 1 :=
            mul_le_mul_of_nonneg_left hexp_le (subPsiExpProcess_nonneg _ _ _ _ _ _ _)
          _ = f (k + 1) b := mul_one _
  · rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul, rademacherXi]
    norm_num

end Witness

end SubPsiDomainAndProcess

/-! ### Quadratic betting functions -/

section QuadraticBetting

/-- Quadratic logarithmic betting function $\chi(u) = u - \log(1 + u + u^2 / 3)$. -/
noncomputable def chiBetting (u : ℝ) : ℝ := u - Real.log (1 + u + u ^ 2 / 3)

/-- Definitional equality for `chiBetting`. -/
theorem chiBetting_def : chiBetting = fun u : ℝ ↦ u - Real.log (1 + u + u ^ 2 / 3) := by rfl

/-- Pointwise evaluation of `chiBetting`. -/
@[simp, grind =]
theorem chiBetting_apply (u : ℝ) : chiBetting u = u - Real.log (1 + u + u ^ 2 / 3) := by rfl

/-- Two-sided quadratic betting envelope $j(b) = \max(\chi(b), \chi(-\min(b, 1)))$. -/
noncomputable def quadBettingJ (b : ℝ) : ℝ := max (chiBetting b) (chiBetting (-min b 1))

/-- Definitional equality for `quadBettingJ`. -/
theorem quadBettingJ_def :
    quadBettingJ = fun b : ℝ ↦ max (chiBetting b) (chiBetting (-min b 1)) := by
  rfl

/-- Pointwise evaluation of `quadBettingJ`. -/
@[simp, grind =]
theorem quadBettingJ_apply (b : ℝ) :
    quadBettingJ b = max (chiBetting b) (chiBetting (-min b 1)) := by
  rfl

/-- Positivity of the quadratic denominator `1 + u + u ^ 2 / 3` for all real `u`. -/
theorem one_add_add_sq_div_three_pos : ∀ u : ℝ, 0 < 1 + u + u ^ 2 / 3 := fun u ↦ by
  nlinarith [sq_nonneg (u + 3 / 2)]

/-- Universal quadratic upper bound `chiBetting u ≤ u ^ 2 / 6` for all `u : ℝ`. -/
theorem chiBetting_le_sq_div_six : ∀ u : ℝ, chiBetting u ≤ u ^ 2 / 6 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 6 - chiBetting t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ 3 / (9 * (1 + t + t ^ 2 / 3))) t := by
    intro t
    have hpos := (one_add_add_sq_div_three_pos t).ne'
    have hd_q : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 3) (1 + 2 * t / 3) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 3) (2 * t / 3) t := by
        simpa using (hasDerivAt_pow 2 t).div_const (3 : ℝ)
      exact hd1.fun_add hd2
    have hd_chi : HasDerivAt chiBetting (1 - (1 + 2 * t / 3) / (1 + t + t ^ 2 / 3)) t := by
      have h := (hasDerivAt_id t).fun_sub (hd_q.log hpos)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        rw [chiBetting_apply]; rfl)
    have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 6) (2 * t / 6) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (6 : ℝ)
    refine (hd_sq.fun_sub hd_chi).congr_deriv ?_
    rw [eq_div_iff (mul_ne_zero (by norm_num) hpos)]
    have hcancel : (1 + 2 * t / 3) / (1 + t + t ^ 2 / 3) * (9 * (1 + t + t ^ 2 / 3)) =
        9 * (1 + 2 * t / 3) := by
      rw [mul_comm (9 : ℝ), ← mul_assoc, div_mul_cancel₀ _ hpos, mul_comm]
    rw [sub_mul, sub_mul, hcancel]
    ring
  have hg0 : g 0 = 0 := by simp [g, chiBetting_apply]
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
  intro u
  rcases le_total 0 u with hu | hu
  · have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hcont.continuousOn
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (interior_Ici.subset ht).le
      rw [(hderiv t).deriv]
      have hpos := one_add_add_sq_div_three_pos t
      exact div_nonneg (pow_nonneg ht0 3) (by positivity)
    have hgu : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    rw [hg0] at hgu
    linarith [show g u = u ^ 2 / 6 - chiBetting u from rfl]
  · have hanti : AntitoneOn g (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic (0 : ℝ)) hcont.continuousOn
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      have ht0 : t ≤ 0 := (interior_Iic.subset ht).le
      rw [(hderiv t).deriv]
      have hpos := one_add_add_sq_div_three_pos t
      exact div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) ht0) (by positivity)
    have hgu : g 0 ≤ g u := hanti (Set.mem_Iic.mpr hu) (Set.mem_Iic.mpr le_rfl) hu
    rw [hg0] at hgu
    linarith [show g u = u ^ 2 / 6 - chiBetting u from rfl]

private lemma hasDerivAt_chiBetting (t : ℝ) :
    HasDerivAt chiBetting (t * (t + 1) / (3 * (1 + t + t ^ 2 / 3))) t := by
  have hpos := (one_add_add_sq_div_three_pos t).ne'
  have hd_q : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 3) (1 + 2 * t / 3) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 3) (2 * t / 3) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (3 : ℝ)
    exact hd1.fun_add hd2
  have h := (hasDerivAt_id t).fun_sub (hd_q.log hpos)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    rw [chiBetting_apply]; rfl)).congr_deriv ?_
  change 1 - (1 + 2 * t / 3) / (1 + t + t ^ 2 / 3) = t * (t + 1) / (3 * (1 + t + t ^ 2 / 3))
  rw [eq_div_iff (mul_ne_zero (by norm_num) hpos)]
  have hcancel : (1 + 2 * t / 3) / (1 + t + t ^ 2 / 3) * (3 * (1 + t + t ^ 2 / 3)) =
      3 * (1 + 2 * t / 3) := by
    rw [mul_comm (3 : ℝ), ← mul_assoc, div_mul_cancel₀ _ hpos, mul_comm]
  rw [sub_mul, hcancel]
  ring

/-- Envelope inequality: for any `|u| ≤ b`, `chiBetting u ≤ quadBettingJ b`. -/
theorem chiBetting_le_quadBettingJ {u b : ℝ} (hu : |u| ≤ b) :
    chiBetting u ≤ quadBettingJ b := by
  have hcont : Continuous chiBetting :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_chiBetting t).continuousAt
  have hdiff : Differentiable ℝ chiBetting := fun t ↦ (hasDerivAt_chiBetting t).differentiableAt
  have hmono_nonneg : MonotoneOn chiBetting (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hcont.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (interior_Ici.subset ht).le
    rw [(hasDerivAt_chiBetting t).deriv]
    have hpos := one_add_add_sq_div_three_pos t
    exact div_nonneg (mul_nonneg ht0 (by linarith)) (by positivity)
  have hmono_le_neg_one : MonotoneOn chiBetting (Set.Iic (-1)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic (-1 : ℝ)) hcont.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    have ht1 : t ≤ -1 := (interior_Iic.subset ht).le
    rw [(hasDerivAt_chiBetting t).deriv]
    have hpos := one_add_add_sq_div_three_pos t
    have hmul : 0 ≤ t * (t + 1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    exact div_nonneg hmul (by positivity)
  have hanti_mid : AntitoneOn chiBetting (Set.Icc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) hcont.continuousOn
      hdiff.differentiableOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_chiBetting t).deriv]
    have hpos := one_add_add_sq_div_three_pos t
    have hmul : t * (t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith [ht.1])
    exact div_nonpos_of_nonpos_of_nonneg hmul (by positivity)
  rw [quadBettingJ_apply]
  rcases le_total 0 u with hu0 | hu0
  · refine le_trans ?_ (le_max_left _ _)
    exact hmono_nonneg (Set.mem_Ici.mpr hu0)
      (Set.mem_Ici.mpr (hu0.trans (abs_le.mp hu).2)) (abs_le.mp hu).2
  · refine le_trans ?_ (le_max_right _ _)
    have hbu : -b ≤ u := (abs_le.mp hu).1
    by_cases hb1 : b ≤ 1
    · rw [min_eq_left hb1]
      exact hanti_mid ⟨by linarith, by linarith [(abs_nonneg u).trans hu]⟩
        ⟨by linarith, hu0⟩ hbu
    · have hb_ge : 1 ≤ b := le_of_not_ge hb1
      rw [min_eq_right hb_ge]
      rcases le_total u (-1) with hu1 | hu1
      · exact hmono_le_neg_one (Set.mem_Iic.mpr hu1) (Set.mem_Iic.mpr le_rfl) hu1
      · exact hanti_mid ⟨le_rfl, by norm_num⟩ ⟨hu1, hu0⟩ hu1

/-- Nonnegativity of `quadBettingJ b` for `0 ≤ b`. -/
theorem quadBettingJ_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ quadBettingJ b := by
  have h0 : chiBetting 0 = 0 := by simp [chiBetting_apply]
  simpa [h0] using chiBetting_le_quadBettingJ (u := 0) (by simpa using hb)

/-- Universal quadratic upper bound `quadBettingJ b ≤ b ^ 2 / 6` for `0 ≤ b`. -/
theorem quadBettingJ_le_sq_div_six {b : ℝ} (hb : 0 ≤ b) : quadBettingJ b ≤ b ^ 2 / 6 := by
  rw [quadBettingJ_apply]
  refine max_le (chiBetting_le_sq_div_six b) ?_
  have h1 := chiBetting_le_sq_div_six (-min b 1)
  have h2 : (-min b 1) ^ 2 / 6 ≤ b ^ 2 / 6 := by
    have hm_nonneg : 0 ≤ min b 1 := le_min hb zero_le_one
    have hm_le : min b 1 ≤ b := min_le_left b 1
    have hsq : (min b 1) ^ 2 ≤ b ^ 2 := by nlinarith
    rw [neg_sq]
    exact div_le_div_of_nonneg_right hsq (by norm_num)
  exact h1.trans h2

end QuadraticBetting

end ProbabilityTheory
