module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.FieldTheory.RatFunc.Derivative
public import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Approximation.WronskianTaylor
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic

/-!
# Asymptotic Expansion of Real Rational Functions at Logarithmic Arguments

This module develops asymptotic and analytic differentiation tools for real univariate rational
functions `r : RatFunc ℝ` evaluated via `RatFunc.evalAt`, defines the Hou–Li logarithmic-difference
coefficients `PaperLib.RatFunc.logDiffPlus` and `PaperLib.RatFunc.logDiffMinus`, and proves the
Hou–Li asymptotic difference and quotient expansions for $r(\log(n \pm 1))$ around $r(\log n)$.

## Main definitions

- `PaperLib.RatFunc.logDiffPlus`, `PaperLib.RatFunc.logDiffMinus`: the positive and negative
  Hou–Li logarithmic-difference coefficients of a real rational function.

## Main results

- `PaperLib.RatFunc.eventually_eval_ne_zero_of_ne_zero`,
  `PaperLib.RatFunc.eventually_eval_denom_ne_zero`, `PaperLib.RatFunc.eventually_evalAt_ne_zero`:
  eventual nonvanishing of nonzero real polynomials, reduced denominators, and nonzero rational
  functions at `Filter.atTop`.
- `PaperLib.RatFunc.isTheta_evalAt_zpow`, `PaperLib.RatFunc.intDegree_deriv_le`,
  `PaperLib.RatFunc.isBigO_evalAt_deriv_div`, `PaperLib.RatFunc.tendsto_evalAt_deriv_div`: exact
  power-law growth $r(x) = \Theta(x^{\deg r})$ in terms of `RatFunc.intDegree`, degree drop under
  formal differentiation over arbitrary fields, and $r'(x) / r(x) \to 0$.
- `PaperLib.RatFunc.hasDerivAt_evalAt`, `PaperLib.RatFunc.contDiffAt_evalAt`,
  `PaperLib.RatFunc.iteratedDeriv_evalAt`, `PaperLib.RatFunc.isBigO_evalAt_log_pow`,
  `PaperLib.RatFunc.isLittleO_evalAt_log_rpow_pos`,
  `PaperLib.RatFunc.isLittleO_rpow_neg_evalAt_log`: smooth evaluation and iterated-derivative
  bridge on the regular locus, and logarithmic-scale subpolynomial bounds at `Filter.atTop`.
- `PaperLib.RatFunc.logDiffPlus_def`, `PaperLib.RatFunc.logDiffMinus_def`,
  `PaperLib.RatFunc.logDiffPlus_zero`, `PaperLib.RatFunc.logDiffMinus_zero`,
  `PaperLib.RatFunc.logDiffPlus_one`, `PaperLib.RatFunc.logDiffMinus_one`,
  `PaperLib.RatFunc.logDiffPlus_two`, `PaperLib.RatFunc.logDiffMinus_two`,
  `PaperLib.RatFunc.denom_logDiffPlus_eq_one`, `PaperLib.RatFunc.denom_logDiffMinus_eq_one`,
  `PaperLib.RatFunc.intDegree_logDiffPlus_le`, `PaperLib.RatFunc.intDegree_logDiffMinus_le`:
  Hou–Li logarithmic-difference coefficient API, low-order formulas, polynomial preservation, and
  degree bounds.
- `PaperLib.RatFunc.isLittleO_evalAt_log_add_one_sub`,
  `PaperLib.RatFunc.isLittleO_evalAt_log_sub_one_sub`,
  `PaperLib.RatFunc.isLittleO_evalAt_log_add_one_div`,
  `PaperLib.RatFunc.isLittleO_evalAt_log_sub_one_div`: Hou–Li asymptotic difference and quotient
  expansion theorems for $r(\log(n \pm 1))$.

## References

- Q.-H. Hou and Z.-R. Zhang, *Asymptotic $r$-log-convexity and $P$-recursive sequences*,
  Journal of Symbolic Computation (2018), DOI `10.1016/j.jsc.2018.04.012`.
- W. Y. C. Chen, J. J. F. Guo, and L. X. W. Wang, *Infinitely log-monotonic combinatorial
  sequences*, Advances in Applied Mathematics (2013), DOI `10.1016/j.aam.2013.08.003`.
- L. L. Liu and Y. Wang, *On the log-convexity of combinatorial sequences*,
  Advances in Applied Mathematics (2007), DOI `10.1016/j.aam.2006.11.002`.
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge University Press (1997),
  DOI `10.1017/cbo9780511805967`.
- M. Aigner, *Combinatorial Theory*, Classics in Mathematics, Springer Berlin Heidelberg (1997),
  DOI `10.1007/978-3-642-59101-3`.
-/

public section

open Asymptotics Filter Finset
open scoped ContDiff Polynomial Topology

namespace PaperLib.RatFunc

open _root_.RatFunc

section AsymptoticsTools

/-- Every nonzero polynomial in `ℝ[X]` is eventually nonzero at `atTop`. -/
theorem eventually_eval_ne_zero_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    ∀ᶠ x : ℝ in atTop, p.eval x ≠ 0 := by
  simpa [Polynomial.IsRoot] using Polynomial.eventually_atTop_not_isRoot hp

/-- The reduced denominator of any rational function `r : RatFunc ℝ` is eventually nonzero at
`atTop`. -/
theorem eventually_eval_denom_ne_zero (r : RatFunc ℝ) :
    ∀ᶠ x : ℝ in atTop, r.denom.eval x ≠ 0 :=
  eventually_eval_ne_zero_of_ne_zero r.denom_ne_zero

/-- Any nonzero rational function `r : RatFunc ℝ` satisfies `evalAt x r ≠ 0` eventually at
`atTop`. -/
theorem eventually_evalAt_ne_zero {r : RatFunc ℝ} (hr : r ≠ 0) :
    ∀ᶠ x : ℝ in atTop, evalAt x r ≠ 0 := by
  filter_upwards [eventually_eval_ne_zero_of_ne_zero (num_ne_zero hr),
    eventually_eval_denom_ne_zero r] with x hnum hden
  rw [evalAt_def]
  exact div_ne_zero hnum hden

private lemma C_ne_zero_of_ne_zero {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    (C c : RatFunc K) ≠ 0 :=
  (map_ne_zero_iff C C_injective).mpr hc

private lemma intDegree_C_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (r : RatFunc K) :
    (C c * r).intDegree = r.intDegree := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [intDegree_mul (C_ne_zero_of_ne_zero hc) hr, intDegree_C, zero_add]

private lemma intDegree_sum_le {ι K : Type*} [Field K] (s : Finset ι) (g : ι → RatFunc K)
    (d : ℤ) (hg : ∀ i ∈ s, g i ≠ 0 → (g i).intDegree ≤ d) (hsum : ∑ i ∈ s, g i ≠ 0) :
    (∑ i ∈ s, g i).intDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum ⊢
    by_cases hga : g a = 0
    · simp only [hga, zero_add] at hsum ⊢
      exact ih (fun i hi hgi ↦ hg i (Finset.mem_insert_of_mem hi) hgi) hsum
    · by_cases hs : ∑ i ∈ s, g i = 0
      · simp only [hs, add_zero]
        exact hg a (Finset.mem_insert_self a s) hga
      · exact (intDegree_add_le hsum).trans
          (max_le (hg a (Finset.mem_insert_self a s) hga)
            (ih (fun i hi hgi ↦ hg i (Finset.mem_insert_of_mem hi) hgi) hs))

/-- Every nonzero rational function `r : RatFunc ℝ` satisfies
`evalAt x r =Θ[atTop] x ^ r.intDegree`. -/
theorem isTheta_evalAt_zpow {r : RatFunc ℝ} (hr : r ≠ 0) :
    (fun x : ℝ ↦ evalAt x r) =Θ[atTop] (fun x : ℝ ↦ x ^ r.intDegree) := by
  have heq : (fun x : ℝ ↦ evalAt x r) ~[atTop]
      (fun x : ℝ ↦ (r.num.leadingCoeff / r.denom.leadingCoeff) * x ^ r.intDegree) := by
    simpa only [evalAt_def, _root_.RatFunc.intDegree] using
      Polynomial.isEquivalent_atTop_div r.num r.denom
  have hlc : r.num.leadingCoeff / r.denom.leadingCoeff ≠ 0 :=
    div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (num_ne_zero hr))
      (Polynomial.leadingCoeff_ne_zero.mpr r.denom_ne_zero)
  exact heq.isTheta.trans ((isTheta_const_mul_left hlc).mpr (isTheta_refl _ _))

private lemma isBigO_evalAt_zpow (r : RatFunc ℝ) :
    (fun x : ℝ ↦ evalAt x r) =O[atTop] (fun x : ℝ ↦ x ^ r.intDegree) := by
  by_cases hr : r = 0
  · subst hr; simp only [evalAt_zero]; exact isBigO_zero _ _
  · exact (isTheta_evalAt_zpow hr).isBigO

private lemma natDegree_derivative_mul_le {K : Type*} [CommRing K] (p q : K[X]) :
    (p.derivative * q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  by_cases h1 : p.derivative = 0
  · simp [h1]
  · have hp : 1 ≤ p.natDegree := by
      by_contra h0
      have hpC : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      rw [hpC, Polynomial.derivative_C] at h1
      exact h1 rfl
    calc
      (p.derivative * q).natDegree ≤ p.derivative.natDegree + q.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ (p.natDegree - 1) + q.natDegree :=
        Nat.add_le_add_right (Polynomial.natDegree_derivative_le p) _
      _ = p.natDegree + q.natDegree - 1 := by omega

/-- Taking the formal derivative of a rational function drops its `intDegree` by at least `1`
whenever `deriv r ≠ 0`. -/
theorem intDegree_deriv_le {K : Type*} [Field K] (r : RatFunc K) (hd : _root_.RatFunc.deriv r ≠ 0) :
    (_root_.RatFunc.deriv r).intDegree ≤ r.intDegree - 1 := by
  set P : K[X] := r.num.derivative * r.denom - r.num * r.denom.derivative
  set Q : K[X] := r.denom ^ 2
  have hderiv : _root_.RatFunc.deriv r =
    algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q :=
    _root_.RatFunc.deriv_def r
  have hP : P ≠ 0 := fun h0 ↦ hd (by rw [hderiv, h0, map_zero, zero_div])
  have hQ : Q ≠ 0 := pow_ne_zero 2 r.denom_ne_zero
  have hpos : 1 ≤ r.num.natDegree + r.denom.natDegree := by
    by_contra h0
    have hn : r.num = Polynomial.C (r.num.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hm : r.denom = Polynomial.C (r.denom.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hdn : r.num.derivative = 0 := by rw [hn, Polynomial.derivative_C]
    have hdm : r.denom.derivative = 0 := by rw [hm, Polynomial.derivative_C]
    exact hP (by simp [P, hdn, hdm])
  have hdeg2 :
      (r.num * r.denom.derivative).natDegree ≤ r.num.natDegree + r.denom.natDegree - 1 := by
    rw [mul_comm, add_comm r.num.natDegree]
    exact natDegree_derivative_mul_le r.denom r.num
  have hP_deg : P.natDegree ≤ r.num.natDegree + r.denom.natDegree - 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_derivative_mul_le r.num r.denom) hdeg2)
  have hdeg_cross := congrArg Polynomial.natDegree ((num_mul_eq_mul_denom_iff hQ).mpr hderiv)
  rw [Polynomial.natDegree_mul (num_ne_zero hd) hQ,
    Polynomial.natDegree_mul hP (_root_.RatFunc.deriv r).denom_ne_zero,
      Polynomial.natDegree_pow] at hdeg_cross
  rw [_root_.RatFunc.intDegree, _root_.RatFunc.intDegree]
  omega

private lemma intDegree_iterate_deriv_le {K : Type*} [Field K] {r : RatFunc K} {j : ℕ}
    (hj : 1 ≤ j) (hd : _root_.RatFunc.deriv^[j] r ≠ 0) : (_root_.RatFunc.deriv^[j] r).intDegree ≤
      r.intDegree - j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hd ⊢
    by_cases hk : k = 0
    · subst hk; simpa using intDegree_deriv_le r hd
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hdk : _root_.RatFunc.deriv^[k] r ≠ 0 :=
        fun h0 ↦ hd (by rw [h0, _root_.RatFunc.deriv_zero])
      have h1 := intDegree_deriv_le (_root_.RatFunc.deriv^[k] r) hd
      have h2 := ih hk1 hdk
      omega

/-- For any nonzero rational function `r : RatFunc ℝ`, `evalAt x (deriv r) / evalAt x r` is
`O(x⁻¹)` as `x → ∞`. -/
theorem isBigO_evalAt_deriv_div {r : RatFunc ℝ} (hr : r ≠ 0) :
    (fun x : ℝ ↦ evalAt x (_root_.RatFunc.deriv r) / evalAt x r) =O[atTop] (fun x : ℝ ↦ x⁻¹) := by
  by_cases hd : _root_.RatFunc.deriv r = 0
  · simp only [hd, evalAt_zero, zero_div]; exact isBigO_zero _ _
  · have hnum := (isTheta_evalAt_zpow hd).isBigO
    have hden := (isTheta_evalAt_zpow hr).inv.isBigO
    refine ((hnum.mul hden).congr (fun x ↦ (div_eq_mul_inv _ _).symm)
      (fun _ ↦ rfl)).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hexp : (_root_.RatFunc.deriv r).intDegree - r.intDegree ≤ -1 := by
      have h := intDegree_deriv_le r hd; omega
    rw [one_mul, ← zpow_neg, ← zpow_add₀ hx_pos.ne', Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), ← zpow_neg_one]
    exact zpow_le_zpow_right₀ hx hexp

/-- For any rational function `r : RatFunc ℝ`, `evalAt x (deriv r) / evalAt x r → 0` as
`x → ∞`. -/
theorem tendsto_evalAt_deriv_div (r : RatFunc ℝ) :
    Tendsto (fun x : ℝ ↦ evalAt x (_root_.RatFunc.deriv r) / evalAt x r) atTop (𝓝 0) := by
  by_cases hr : r = 0
  · subst hr; simp [evalAt_zero]
  · exact (isBigO_evalAt_deriv_div hr).trans_tendsto tendsto_inv_atTop_zero

end AsymptoticsTools

section AnalyticBridge

private lemma denom_deriv_eval_ne_zero {r : RatFunc ℝ} {x : ℝ} (hx : r.denom.eval x ≠ 0) :
    (_root_.RatFunc.deriv r).denom.eval x ≠ 0 := by
  rw [_root_.RatFunc.deriv_def]
  obtain ⟨u, hu⟩ := denom_div_dvd
    (r.num.derivative * r.denom - r.num * r.denom.derivative) (r.denom ^ 2)
  intro h0
  have hsq : (r.denom ^ 2).eval x = 0 := by rw [hu, Polynomial.eval_mul, h0, zero_mul]
  rw [Polynomial.eval_pow] at hsq
  exact hx (eq_zero_of_pow_eq_zero hsq)

private lemma denom_iterate_deriv_eval_ne_zero {r : RatFunc ℝ} {x : ℝ} (hx : r.denom.eval x ≠ 0)
    (j : ℕ) : (_root_.RatFunc.deriv^[j] r).denom.eval x ≠ 0 := by
  induction j generalizing r with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih (denom_deriv_eval_ne_zero hx)

private lemma denom_add_eval_ne_zero {f g : RatFunc ℝ} {x : ℝ}
    (hf : f.denom.eval x ≠ 0) (hg : g.denom.eval x ≠ 0) : (f + g).denom.eval x ≠ 0 := by
  obtain ⟨u, hu⟩ := denom_add_dvd f g
  intro h0
  have hmul : (f.denom * g.denom).eval x = 0 := by rw [hu, Polynomial.eval_mul, h0, zero_mul]
  rw [Polynomial.eval_mul, mul_eq_zero] at hmul
  exact hmul.elim hf hg

private lemma denom_smul_eval_ne_zero {f : RatFunc ℝ} {c x : ℝ} (hf : f.denom.eval x ≠ 0) :
    (c • f).denom.eval x ≠ 0 := by
  rw [smul_eq_C_mul]
  obtain ⟨u, hu⟩ := denom_mul_dvd (C c) f
  intro h0
  have hmul : ((C c).denom * f.denom).eval x = 0 := by rw [hu, Polynomial.eval_mul, h0, zero_mul]
  rw [denom_C, one_mul] at hmul
  exact hf hmul

private lemma denom_sum_eval_ne_zero {ι : Type*} (s : Finset ι) {f : ι → RatFunc ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, (f i).denom.eval x ≠ 0) : (∑ i ∈ s, f i).denom.eval x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact denom_add_eval_ne_zero (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma evalAt_sum {ι : Type*} (s : Finset ι) {f : ι → RatFunc ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, (f i).denom.eval x ≠ 0) :
    evalAt x (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalAt_add (hf a (Finset.mem_insert_self a s))
        (denom_sum_eval_ne_zero s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma evalAt_inv_of_ne_zero {r : RatFunc ℝ} {x : ℝ} (hnum : r.num.eval x ≠ 0) :
    evalAt x r⁻¹ = (evalAt x r)⁻¹ := by
  have hinv : r⁻¹ =
      algebraMap ℝ[X] (RatFunc ℝ) r.denom / algebraMap ℝ[X] (RatFunc ℝ) r.num := by
    conv_lhs => rw [← r.num_div_denom, inv_div]
  rw [hinv, evalAt_div_of_eval_ne_zero r.denom hnum, evalAt_def, inv_div]

private lemma contDiff_eval (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ p.eval t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial k a => simp only [Polynomial.eval_monomial]; fun_prop

/-- At any regular point `x` where `r.denom.eval x ≠ 0`, `t ↦ evalAt t r` is differentiable with
derivative `evalAt x (deriv r)`. -/
theorem hasDerivAt_evalAt (r : RatFunc ℝ) {x : ℝ} (hx : r.denom.eval x ≠ 0) :
    HasDerivAt (fun t ↦ evalAt t r) (evalAt x (_root_.RatFunc.deriv r)) x := by
  have hfun : (fun t ↦ evalAt t r) = (fun t ↦ r.num.eval t / r.denom.eval t) :=
    funext fun t ↦ evalAt_def t r
  have hderiv_val : evalAt x (_root_.RatFunc.deriv r) =
      (r.num.derivative.eval x * r.denom.eval x - r.num.eval x * r.denom.derivative.eval x) /
        (r.denom.eval x) ^ 2 := by
    rw [_root_.RatFunc.deriv_def,
      evalAt_div_of_eval_ne_zero _ (by rw [Polynomial.eval_pow]; exact pow_ne_zero 2 hx)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
  rw [hfun, hderiv_val]
  exact (r.num.hasDerivAt x).fun_div (r.denom.hasDerivAt x) hx

/-- At any regular point `x` where `r.denom.eval x ≠ 0`, `t ↦ evalAt t r` is `C^n` for any
smoothness exponent `n : WithTop ℕ∞`. -/
theorem contDiffAt_evalAt (r : RatFunc ℝ) {n : WithTop ℕ∞} {x : ℝ} (hx : r.denom.eval x ≠ 0) :
    ContDiffAt ℝ n (fun t ↦ evalAt t r) x := by
  have hfun : (fun t ↦ evalAt t r) = (fun t ↦ r.num.eval t / r.denom.eval t) :=
    funext fun t ↦ evalAt_def t r
  rw [hfun]
  exact (contDiff_eval r.num n).contDiffAt.fun_div (contDiff_eval r.denom n).contDiffAt hx

/-- At any regular point `x` where `r.denom.eval x ≠ 0`, the `j`-th analytic derivative of
`t ↦ evalAt t r` agrees with `evalAt x (deriv^[j] r)`. -/
theorem iteratedDeriv_evalAt (r : RatFunc ℝ) (j : ℕ) {x : ℝ} (hx : r.denom.eval x ≠ 0) :
    iteratedDeriv j (fun t ↦ evalAt t r) x = evalAt x (_root_.RatFunc.deriv^[j] r) := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    have hnhds : ∀ᶠ t in 𝓝 x, r.denom.eval t ≠ 0 :=
      (r.denom.hasDerivAt x).continuousAt.eventually_ne hx
    have heq :
        _root_.deriv (fun t ↦ evalAt t r) =ᶠ[𝓝 x] fun t ↦ evalAt t (_root_.RatFunc.deriv r) :=
      hnhds.mono fun t ht ↦ (hasDerivAt_evalAt r ht).deriv
    rw [iteratedDeriv_succ', heq.iteratedDeriv_eq j,
      ih (_root_.RatFunc.deriv r) (denom_deriv_eval_ne_zero hx),
      Function.iterate_succ_apply]

private lemma isBigO_log_pow_of_le (r : RatFunc ℝ) {k : ℕ} (hk : r.intDegree ≤ k) :
    (fun n : ℕ ↦ evalAt (Real.log n) r) =O[atTop] (fun n : ℕ ↦ Real.log n ^ k) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ((isBigO_evalAt_zpow r).comp_tendsto hlog).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  have hlog_nonneg : 0 ≤ Real.log n := zero_le_one.trans hn
  have hk_int : r.intDegree ≤ (k : ℤ) := hk
  dsimp only [Function.comp_apply]
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg hlog_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hlog_nonneg _), ← zpow_natCast]
  exact zpow_le_zpow_right₀ hn hk_int

/-- For any rational function `r : RatFunc ℝ`, `evalAt (Real.log n) r = O((Real.log n) ^ k)` where
`k = r.intDegree.toNat`. -/
theorem isBigO_evalAt_log_pow (r : RatFunc ℝ) :
    (fun n : ℕ ↦ evalAt (Real.log n) r) =O[atTop]
      (fun n : ℕ ↦ Real.log n ^ r.intDegree.toNat) :=
  isBigO_log_pow_of_le r (Int.self_le_toNat _)

private lemma isLittleO_log_pow_rpow_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ Real.log n ^ d) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ε) := by
  have hlog := (_root_.isLittleO_log_rpow_rpow_atTop (d : ℝ) hε).comp_tendsto
    tendsto_natCast_atTop_atTop
  refine hlog.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    0] with n _
  exact Real.rpow_natCast _ _

/-- For any rational function `r : RatFunc ℝ` and `0 < ε`, `evalAt (Real.log n) r = o(n ^ ε)`. -/
theorem isLittleO_evalAt_log_rpow_pos (r : RatFunc ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ evalAt (Real.log n) r) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ε) :=
  (isBigO_evalAt_log_pow r).trans_isLittleO (isLittleO_log_pow_rpow_pos r.intDegree.toNat hε)

/-- For any nonzero rational function `r : RatFunc ℝ` and `0 < ε`,
`n ^ (-ε) = o(evalAt (Real.log n) r)`. -/
theorem isLittleO_rpow_neg_evalAt_log {r : RatFunc ℝ} (hr : r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-ε)) =o[atTop] (fun n : ℕ ↦ evalAt (Real.log n) r) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_o := isLittleO_evalAt_log_rpow_pos r⁻¹ hε
  have hnum : ∀ᶠ n : ℕ in atTop, r.num.eval (Real.log n) ≠ 0 :=
    hlog.eventually (eventually_eval_ne_zero_of_ne_zero (num_ne_zero hr))
  have hev_ne : ∀ᶠ n : ℕ in atTop, evalAt (Real.log n) r ≠ 0 :=
    hlog.eventually (eventually_evalAt_ne_zero hr)
  refine isLittleO_of_tendsto' (hev_ne.mono fun n hn h0 ↦ absurd h0 hn) ?_
  refine hinv_o.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hnum] with n hn hnum_n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [evalAt_inv_of_ne_zero hnum_n, Real.rpow_neg hn_pos.le]
  ring

end AnalyticBridge

section HouLiCoeffs

/-- The `i`-th positive Hou–Li logarithmic-difference coefficient of `r : RatFunc ℝ`,
$\sum_{j=1}^i \frac{s(i, j)}{i!} r^{(j)}$, appearing in the expansion of
$r(\log(n + 1)) - r(\log n)$. -/
@[expose] noncomputable def logDiffPlus (r : RatFunc ℝ) (i : ℕ) : RatFunc ℝ :=
  ∑ j ∈ Finset.Icc 1 i,
    C ((Nat.signedStirlingFirst i j : ℝ) / (i.factorial : ℝ)) * (_root_.RatFunc.deriv^[j] r)

/-- Definitional unfolding of `PaperLib.RatFunc.logDiffPlus`. -/
theorem logDiffPlus_def (r : RatFunc ℝ) (i : ℕ) :
    logDiffPlus r i = ∑ j ∈ Finset.Icc 1 i,
      C ((Nat.signedStirlingFirst i j : ℝ) / (i.factorial : ℝ)) * (_root_.RatFunc.deriv^[j] r) :=
  rfl

/-- The `i`-th negative Hou–Li logarithmic-difference coefficient `(-1)^i * logDiffPlus r i`,
appearing in the expansion of $r(\log(n - 1)) - r(\log n)$. -/
@[expose] noncomputable def logDiffMinus (r : RatFunc ℝ) (i : ℕ) : RatFunc ℝ :=
  C ((-1 : ℝ) ^ i) * logDiffPlus r i

/-- Definitional unfolding of `PaperLib.RatFunc.logDiffMinus`. -/
theorem logDiffMinus_def (r : RatFunc ℝ) (i : ℕ) :
    logDiffMinus r i = C ((-1 : ℝ) ^ i) * logDiffPlus r i :=
  rfl

/-- Zeroth positive Hou–Li coefficient: `logDiffPlus r 0 = 0`. -/
@[simp, grind =] theorem logDiffPlus_zero (r : RatFunc ℝ) : logDiffPlus r 0 = 0 := by
  simp [logDiffPlus_def]

/-- Zeroth negative Hou–Li coefficient: `logDiffMinus r 0 = 0`. -/
@[simp, grind =] theorem logDiffMinus_zero (r : RatFunc ℝ) : logDiffMinus r 0 = 0 := by
  simp [logDiffMinus_def]

/-- First positive Hou–Li coefficient: `logDiffPlus r 1 = deriv r`. -/
@[simp, grind =] theorem logDiffPlus_one (r : RatFunc ℝ) : logDiffPlus r 1 =
  _root_.RatFunc.deriv r := by
  simp [logDiffPlus_def]

/-- First negative Hou–Li coefficient: `logDiffMinus r 1 = -deriv r`. -/
@[simp, grind =] theorem logDiffMinus_one (r : RatFunc ℝ) : logDiffMinus r 1 =
  -_root_.RatFunc.deriv r := by
  simp [logDiffMinus_def]

/-- Second positive Hou–Li coefficient: `logDiffPlus r 2 = (deriv (deriv r) - deriv r) / C 2`. -/
@[simp, grind =]
theorem logDiffPlus_two (r : RatFunc ℝ) :
    logDiffPlus r 2 =
      (_root_.RatFunc.deriv (_root_.RatFunc.deriv r) - _root_.RatFunc.deriv r) / C 2 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hs21 : Nat.signedStirlingFirst 2 1 = -1 := by
    simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  have hs22 : Nat.signedStirlingFirst 2 2 = 1 := Nat.signedStirlingFirst_self 2
  rw [logDiffPlus_def, hIcc, Finset.sum_pair (by decide)]
  simp only [hs21, hs22, Nat.factorial_two, Nat.cast_ofNat, Int.cast_neg, Int.cast_one,
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [eq_div_iff (C_ne_zero_of_ne_zero (by norm_num))]
  calc
    (C (-1 / 2 : ℝ) * _root_.RatFunc.deriv r +
      C (1 / 2 : ℝ) * _root_.RatFunc.deriv (_root_.RatFunc.deriv r)) * C (2 : ℝ)
        = (C (-1 / 2 : ℝ) * C (2 : ℝ)) * _root_.RatFunc.deriv r +
            (C (1 / 2 : ℝ) * C (2 : ℝ)) * _root_.RatFunc.deriv (_root_.RatFunc.deriv r) := by ring
    _ = C (-1 : ℝ) * _root_.RatFunc.deriv r +
      C (1 : ℝ) * _root_.RatFunc.deriv (_root_.RatFunc.deriv r) := by
        simp only [← map_mul]; norm_num
    _ = _root_.RatFunc.deriv (_root_.RatFunc.deriv r) - _root_.RatFunc.deriv r := by
      simp only [map_neg, map_one]; ring

/-- Second negative Hou–Li coefficient:
`logDiffMinus r 2 = (deriv (deriv r) - deriv r) / C 2`. -/
@[simp, grind =]
theorem logDiffMinus_two (r : RatFunc ℝ) :
    logDiffMinus r 2 =
      (_root_.RatFunc.deriv (_root_.RatFunc.deriv r) - _root_.RatFunc.deriv r) / C 2 := by
  simp [logDiffMinus_def]

private lemma exists_algebraMap_of_denom_eq_one {r : RatFunc ℝ} (hr : r.denom = 1) :
    ∃ p : ℝ[X], r = algebraMap ℝ[X] (RatFunc ℝ) p :=
  ⟨r.num, by conv_lhs => rw [← r.num_div_denom, hr, map_one, div_one]⟩

private lemma denom_iterate_deriv_eq_one {r : RatFunc ℝ} (hr : r.denom = 1) (j : ℕ) :
    ∃ p : ℝ[X], _root_.RatFunc.deriv^[j] r = algebraMap ℝ[X] (RatFunc ℝ) p := by
  obtain ⟨p, rfl⟩ := exists_algebraMap_of_denom_eq_one hr
  clear hr
  induction j generalizing p with
  | zero => exact ⟨p, rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply, _root_.RatFunc.deriv_algebraMap]
    exact ih p.derivative

/-- If `r` is a polynomial (`r.denom = 1`), then `logDiffPlus r i` is also a polynomial
(`(logDiffPlus r i).denom = 1`). -/
theorem denom_logDiffPlus_eq_one {r : RatFunc ℝ} (hr : r.denom = 1) (i : ℕ) :
    (logDiffPlus r i).denom = 1 := by
  have hmem : ∃ p : ℝ[X], logDiffPlus r i = algebraMap ℝ[X] (RatFunc ℝ) p := by
    rw [logDiffPlus_def]
    refine Finset.induction_on (Finset.Icc 1 i) ⟨0, by simp⟩ fun a s has ih ↦ ?_
    obtain ⟨pa, hpa⟩ := denom_iterate_deriv_eq_one hr a
    obtain ⟨ps, hps⟩ := ih
    refine ⟨Polynomial.C ((Nat.signedStirlingFirst i a : ℝ) / (i.factorial : ℝ)) * pa + ps, ?_⟩
    rw [Finset.sum_insert has, hpa, hps, map_add, map_mul, algebraMap_C]
  obtain ⟨p, hp⟩ := hmem
  rw [hp, denom_algebraMap]

/-- If `r` is a polynomial (`r.denom = 1`), then `logDiffMinus r i` is also a polynomial
(`(logDiffMinus r i).denom = 1`). -/
theorem denom_logDiffMinus_eq_one {r : RatFunc ℝ} (hr : r.denom = 1) (i : ℕ) :
    (logDiffMinus r i).denom = 1 := by
  obtain ⟨p, hp⟩ := exists_algebraMap_of_denom_eq_one (denom_logDiffPlus_eq_one hr i)
  rw [logDiffMinus_def, hp, ← algebraMap_C, ← map_mul, denom_algebraMap]

/-- For `1 ≤ i`, any nonzero `logDiffPlus r i` has `intDegree` at most `r.intDegree - 1`. -/
theorem intDegree_logDiffPlus_le (r : RatFunc ℝ) {i : ℕ} (hi : 1 ≤ i) (h : logDiffPlus r i ≠ 0) :
    (logDiffPlus r i).intDegree ≤ r.intDegree - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [logDiffPlus_def] at h ⊢
  refine intDegree_sum_le (Finset.Icc 1 (m + 1)) _ (r.intDegree - 1) (fun j hj hterm ↦ ?_) h
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hc : (Nat.signedStirlingFirst (m + 1) j : ℝ) / ((m + 1).factorial : ℝ) ≠ 0 :=
    fun h0 ↦ hterm (by rw [h0, map_zero, zero_mul])
  have hd : _root_.RatFunc.deriv^[j] r ≠ 0 := fun h0 ↦ hterm (by rw [h0, mul_zero])
  rw [intDegree_C_mul hc]
  exact (intDegree_iterate_deriv_le hj1 hd).trans (by omega)

/-- For `1 ≤ i`, any nonzero `logDiffMinus r i` has `intDegree` at most `r.intDegree - 1`. -/
theorem intDegree_logDiffMinus_le (r : RatFunc ℝ) {i : ℕ} (hi : 1 ≤ i)
    (h : logDiffMinus r i ≠ 0) :
    (logDiffMinus r i).intDegree ≤ r.intDegree - 1 := by
  have hneg : (-1 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
  have hplus : logDiffPlus r i ≠ 0 := fun h0 ↦ h (by rw [logDiffMinus_def, h0, mul_zero])
  rw [logDiffMinus_def, intDegree_C_mul hneg]
  exact intDegree_logDiffPlus_le r hi hplus

end HouLiCoeffs

section HouLiAsymptotics

private lemma abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  have ht_bounds := abs_le.mp ht
  have hpos : 0 < 1 + t := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hlow := Real.one_sub_inv_le_log_of_pos hpos
    have hneg : -2 * |t| ≤ 1 - (1 + t)⁻¹ := by
      rw [← one_div, one_sub_div hpos.ne', add_sub_cancel_left]
      exact (le_div_iff₀ hpos).mpr (by nlinarith [neg_abs_le t, le_abs_self t])
    linarith
  · have hupp := Real.log_le_sub_one_of_pos hpos
    linarith [le_abs_self t, abs_nonneg t]

private lemma abs_signedStirlingFirst_le_factorial (i j : ℕ) :
    |(Nat.signedStirlingFirst i j : ℝ)| ≤ (i.factorial : ℝ) := by
  have hst : |(Nat.signedStirlingFirst i j : ℝ)| = (Nat.stirlingFirst i j : ℝ) := by
    rw [Nat.signedStirlingFirst_def]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  rw [hst]
  norm_cast
  by_cases hj : j ≤ i
  · calc
      Nat.stirlingFirst i j ≤ ∑ k ∈ Finset.range (i + 1), Nat.stirlingFirst i k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = i.factorial := Nat.sum_stirlingFirst i
  · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma range_succ_eq_insert_Icc (K : ℕ) :
    Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
  ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma abs_log_pow_div_factorial_sub_stirling_le {j K : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) ^ j / (j.factorial : ℝ) -
        ∑ i ∈ Finset.Icc 1 K, (Nat.signedStirlingFirst i j : ℝ) * t ^ i / (i.factorial : ℝ)| ≤
      2 * |t| ^ (K + 1) := by
  have ht1 : |t| < 1 := ht.trans_lt (by norm_num)
  let a : ℕ → ℝ := fun i ↦ (Nat.signedStirlingFirst i j : ℝ) * t ^ i / (i.factorial : ℝ)
  have ha0 : a 0 = 0 := by obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; simp [a]
  have hrange : ∑ i ∈ Finset.range (K + 1), a i = ∑ i ∈ Finset.Icc 1 K, a i := by
    rw [range_succ_eq_insert_Icc K, Finset.sum_insert (by simp), ha0, zero_add]
  have htail :=
    (hasSum_nat_add_iff' (K + 1)).mpr (Real.hasSum_signedStirlingFirst_div_factorial j ht1)
  rw [hrange] at htail
  have hgeom : HasSum (fun m : ℕ ↦ |t| ^ (K + 1) * |t| ^ m) (|t| ^ (K + 1) * (1 - |t|)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one (by simpa using ht1)).mul_left (|t| ^ (K + 1))
  have hbound : ∀ m : ℕ, ‖a (m + (K + 1))‖ ≤ |t| ^ (K + 1) * |t| ^ m := fun m ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hfac_pos : (0 : ℝ) < ((m + (K + 1)).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc
      |(Nat.signedStirlingFirst (m + (K + 1)) j : ℝ)| * |t| ^ (m + (K + 1)) /
          ((m + (K + 1)).factorial : ℝ)
          ≤ ((m + (K + 1)).factorial : ℝ) * |t| ^ (m + (K + 1)) /
              ((m + (K + 1)).factorial : ℝ) := by
            gcongr; exact abs_signedStirlingFirst_le_factorial (m + (K + 1)) j
      _ = |t| ^ (m + (K + 1)) := mul_div_cancel_left₀ _ hfac_pos.ne'
      _ = |t| ^ (K + 1) * |t| ^ m := by rw [add_comm m (K + 1), pow_add]
  have hnorm_sum : Summable (fun m ↦ ‖a (m + (K + 1))‖) :=
    hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  have htsum_le := (norm_tsum_le_tsum_norm hnorm_sum).trans
    (hnorm_sum.tsum_le_tsum hbound hgeom.summable)
  rw [htail.tsum_eq, hgeom.tsum_eq, Real.norm_eq_abs] at htsum_le
  have hinv : (1 - |t|)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  exact htsum_le.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hinv (by positivity))

private lemma isLittleO_one_div_pow_succ_atTop (K : ℕ) :
    (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (K + 1)) =o[atTop]
      (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((1 : ℝ) / (n : ℝ) ^ K)) := by
  refine isLittleO_of_tendsto ?_ ?_
  · intro n heq
    rw [mul_eq_zero] at heq
    rcases heq with h1 | h2
    · rw [inv_eq_zero] at h1
      by_cases hn : n = 0
      · subst hn; simp at h1 ⊢
      · exact absurd h1 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _).ne'
    · rw [div_eq_zero_iff] at h2
      rcases h2 with h10 | hpow
      · norm_num at h10
      · have hn : n = 0 := Nat.cast_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
        subst hn; simp
  · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      ((_root_.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hpow_ne : (n : ℝ) ^ K ≠ 0 := pow_ne_zero K hn_pos.ne'
    have hn_eq : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hn_pos.le]
    rw [pow_succ]; field_simp; exact hn_eq.symm

private lemma abs_div_natCast_le_half {c : ℝ} {n : ℕ} (hn : 2 * |c| + 2 ≤ (n : ℝ)) :
    |c / (n : ℝ)| ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := by linarith [abs_nonneg c]
  rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
  linarith [abs_nonneg c]

private lemma log_add_const_sub_log {c : ℝ} {n : ℕ} (hn : 2 * |c| + 2 ≤ (n : ℝ)) :
    Real.log ((n : ℝ) + c) - Real.log n = Real.log (1 + c / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by linarith [abs_nonneg c]
  have hnc_pos : 0 < (n : ℝ) + c := by linarith [neg_abs_le c, abs_nonneg c]
  rw [← Real.log_div hnc_pos.ne' hn_pos.ne']; congr 1; field_simp

private lemma isLittleO_taylor_evalAt_log_add_const (r : RatFunc ℝ) (c : ℝ) (K : ℕ) :
    (fun n : ℕ ↦ evalAt (Real.log ((n : ℝ) + c)) r -
        Real.taylorPolyAt (fun s ↦ evalAt s r) K (Real.log n) (Real.log ((n : ℝ) + c))) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ K) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventually_eval_denom_ne_zero r)
  set rRem := _root_.RatFunc.deriv^[K + 1] r
  obtain ⟨C₁, hC₁⟩ := (isBigO_evalAt_zpow rRem).bound
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hC₁
  let d : ℕ := rRem.intDegree.toNat
  have hC₁_nonneg : 0 ≤ C₁ := by
    have h := hX₁ (max X₁ 1) (le_max_left _ _)
    have hz_pos : 0 < (max X₁ 1) ^ rRem.intDegree := zpow_pos (by linarith [le_max_right X₁ 1]) _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hz_pos.le] at h
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hz_pos
  let B : ℝ := max (max X₀ X₁) 2
  let M_const : ℝ := C₁ * (2 : ℝ) ^ d * (2 * |c|) ^ (K + 1) / ((K + 1).factorial : ℝ)
  have hlog_o : (fun n : ℕ ↦ Real.log n ^ d * ((1 : ℝ) / (n : ℝ) ^ (K + 1))) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ K) := by
    refine ((isLittleO_log_pow_rpow_pos d (by norm_num : (0 : ℝ) < 1 / 2)).isBigO.mul_isLittleO
      (isLittleO_one_div_pow_succ_atTop K)).congr' (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp
  refine (IsBigO.of_bound M_const ?_).trans_isLittleO hlog_o
  filter_upwards [hlog.eventually_ge_atTop (B + 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * |c| + 2)] with n hln hn_c
  have hn_pos : (0 : ℝ) < n := by linarith [abs_nonneg c]
  have hx_ge_2 : 2 ≤ Real.log n := by linarith [le_max_right (max X₀ X₁) 2]
  have ht_abs : |c / (n : ℝ)| ≤ 1 / 2 := abs_div_natCast_le_half hn_c
  have hlog_eq := log_add_const_sub_log hn_c
  have hu_le : |Real.log (1 + c / (n : ℝ))| ≤ 2 * |c| / (n : ℝ) := by
    simpa [abs_div, abs_of_pos hn_pos, mul_div_assoc'] using abs_log_one_add_le ht_abs
  have hu_le_1 : |Real.log (1 + c / (n : ℝ))| ≤ 1 :=
    hu_le.trans ((div_le_one hn_pos).mpr (by linarith [abs_nonneg c]))
  have hx_mem : Real.log n ∈ Set.Icc (Real.log n - 1) (Real.log n + 1) :=
    ⟨by linarith, by linarith⟩
  have hy_mem : Real.log ((n : ℝ) + c) ∈ Set.Icc (Real.log n - 1) (Real.log n + 1) := by
    have hab := abs_le.mp hu_le_1
    exact ⟨by linarith, by linarith⟩
  have hreg : ∀ y ∈ Set.Icc (Real.log n - 1) (Real.log n + 1), r.denom.eval y ≠ 0 := fun y hy ↦
    hX₀ y (by linarith [hy.1, le_trans (le_max_left X₀ X₁) (le_max_left _ 2)])
  have hM : ∀ y ∈ Set.Icc (Real.log n - 1) (Real.log n + 1),
      |iteratedDeriv (K + 1) (fun s ↦ evalAt s r) y| ≤ C₁ * (2 : ℝ) ^ d * Real.log n ^ d := by
    intro y hy
    rw [iteratedDeriv_evalAt r (K + 1) (hreg y hy)]
    have hy_ge : X₁ ≤ y := by linarith [hy.1, le_trans (le_max_right X₀ X₁) (le_max_left _ 2)]
    have hy_ge_1 : 1 ≤ y := by linarith [hy.1]
    have hbound := hX₁ y hy_ge
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (zpow_nonneg (by linarith) _)] at hbound
    refine hbound.trans ?_
    have hzpow : y ^ rRem.intDegree ≤ (2 : ℝ) ^ d * Real.log n ^ d := by
      rw [← mul_pow]
      calc
        y ^ rRem.intDegree ≤ y ^ (d : ℤ) := zpow_le_zpow_right₀ hy_ge_1 (Int.self_le_toNat _)
        _ = y ^ d := zpow_natCast y d
        _ ≤ (2 * Real.log n) ^ d := pow_le_pow_left₀ (by positivity) (by linarith [hy.2]) d
    exact (mul_le_mul_of_nonneg_left hzpow hC₁_nonneg).trans (by ring_nf; rfl)
  have hrem := Real.abs_sub_taylorPolyAt_le hx_mem hy_mem
    (fun y hy ↦ contDiffAt_evalAt r (hreg y hy)) hM
  rw [hlog_eq] at hrem
  have hpow_le :
      |Real.log (1 + c / (n : ℝ))| ^ (K + 1) ≤ (2 * |c|) ^ (K + 1) / (n : ℝ) ^ (K + 1) := by
    rw [← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu_le (K + 1)
  have hrhs : C₁ * (2 : ℝ) ^ d * Real.log n ^ d * |Real.log (1 + c / (n : ℝ))| ^ (K + 1) /
      ((K + 1).factorial : ℝ) ≤
      M_const * |Real.log n ^ d * ((1 : ℝ) / (n : ℝ) ^ (K + 1))| := by
    have hlogn_nonneg : 0 ≤ Real.log n := by linarith
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hlogn_nonneg _) (by positivity))]
    calc
      C₁ * (2 : ℝ) ^ d * Real.log n ^ d * |Real.log (1 + c / (n : ℝ))| ^ (K + 1) /
          ((K + 1).factorial : ℝ)
          ≤ C₁ * (2 : ℝ) ^ d * Real.log n ^ d * ((2 * |c|) ^ (K + 1) / (n : ℝ) ^ (K + 1)) /
              ((K + 1).factorial : ℝ) := by gcongr
      _ = M_const * (Real.log n ^ d * ((1 : ℝ) / (n : ℝ) ^ (K + 1))) := by dsimp [M_const]; ring
  rw [Real.norm_eq_abs]
  exact hrem.trans hrhs

private lemma isLittleO_evalAt_log_add_const_sub (r : RatFunc ℝ) (c : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (fun n : ℕ ↦ evalAt (Real.log ((n : ℝ) + c)) r - evalAt (Real.log n) r -
        ∑ i ∈ Finset.Icc 1 K, c ^ i * evalAt (Real.log n) (logDiffPlus r i) / (n : ℝ) ^ i)
      =o[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hstirling_err :
      (fun n : ℕ ↦
          ∑ j ∈ Finset.Icc 1 (m + 1),
            evalAt (Real.log n) (_root_.RatFunc.deriv^[j] r) *
              (Real.log (1 + c / (n : ℝ)) ^ j / (j.factorial : ℝ) -
                ∑ i ∈ Finset.Icc 1 (m + 1),
                  (Nat.signedStirlingFirst i j : ℝ) * (c / (n : ℝ)) ^ i /
                    (i.factorial : ℝ))) =o[atTop]
        (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (m + 1)) := by
    refine IsLittleO.fun_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have herr : (fun n : ℕ ↦
          Real.log (1 + c / (n : ℝ)) ^ j / (j.factorial : ℝ) -
            ∑ i ∈ Finset.Icc 1 (m + 1),
              (Nat.signedStirlingFirst i j : ℝ) * (c / (n : ℝ)) ^ i / (i.factorial : ℝ)) =O[atTop]
        (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((1 : ℝ) / (n : ℝ) ^ (m + 1))) := by
      refine (IsBigO.of_bound (2 * |c| ^ (m + 2)) ?_).trans
        (isLittleO_one_div_pow_succ_atTop (m + 1)).isBigO
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * |c| + 2)]
        with n hn
      have hn_pos : (0 : ℝ) < n := by linarith [abs_nonneg c]
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      calc
        |Real.log (1 + c / (n : ℝ)) ^ j / (j.factorial : ℝ) -
            ∑ i ∈ Finset.Icc 1 (m + 1),
              (Nat.signedStirlingFirst i j : ℝ) * (c / (n : ℝ)) ^ i / (i.factorial : ℝ)|
            ≤ 2 * |c / (n : ℝ)| ^ (m + 2) :=
          abs_log_pow_div_factorial_sub_stirling_le hj1 (abs_div_natCast_le_half hn)
        _ = 2 * |c| ^ (m + 2) * (1 / (n : ℝ) ^ (m + 2)) := by
          rw [abs_div, abs_of_pos hn_pos, div_pow]; ring
    refine ((isLittleO_evalAt_log_rpow_pos (_root_.RatFunc.deriv^[j] r)
      (by norm_num : (0 : ℝ) < 1 / 2)).mul_isBigO herr).congr'
      (Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
    field_simp
  refine ((isLittleO_taylor_evalAt_log_add_const r c (m + 1)).add hstirling_err).congr'
    ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [hlog.eventually (eventually_eval_denom_ne_zero r),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * |c| + 2)] with n hden hn_c
  have hlog_eq := log_add_const_sub_log hn_c
  have htaylor_eq :
      Real.taylorPolyAt (fun s ↦ evalAt s r) (m + 1) (Real.log n) (Real.log ((n : ℝ) + c)) -
          evalAt (Real.log n) r =
        ∑ j ∈ Finset.Icc 1 (m + 1),
          evalAt (Real.log n) (_root_.RatFunc.deriv^[j] r) *
            (Real.log (1 + c / (n : ℝ)) ^ j / (j.factorial : ℝ)) := by
    rw [Real.taylorPolyAt_apply, range_succ_eq_insert_Icc (m + 1), Finset.sum_insert (by simp)]
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
      add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_evalAt r j hden, hlog_eq]; ring
  have hdouble_sum :
      ∑ j ∈ Finset.Icc 1 (m + 1),
        evalAt (Real.log n) (_root_.RatFunc.deriv^[j] r) *
          (∑ i ∈ Finset.Icc 1 (m + 1),
            (Nat.signedStirlingFirst i j : ℝ) * (c / (n : ℝ)) ^ i / (i.factorial : ℝ)) =
      ∑ i ∈ Finset.Icc 1 (m + 1),
        c ^ i * evalAt (Real.log n) (logDiffPlus r i) / (n : ℝ) ^ i := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : Finset.Icc 1 i ⊆ Finset.Icc 1 (m + 1) :=
      Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2
    have hsub_sum :
        ∑ j ∈ Finset.Icc 1 (m + 1), (Nat.signedStirlingFirst i j : ℝ) / (i.factorial : ℝ) *
            evalAt (Real.log n) (_root_.RatFunc.deriv^[j] r) =
          evalAt (Real.log n) (logDiffPlus r i) := by
      rw [← Finset.sum_subset hle]
      · rw [logDiffPlus_def]; simp_rw [← smul_eq_C_mul]
        rw [evalAt_sum _ fun j _ ↦
          denom_smul_eval_ne_zero (denom_iterate_deriv_eval_ne_zero hden j)]
        refine Finset.sum_congr rfl fun j _ ↦ (evalAt_smul _ _ _).symm
      · intro j hj hji
        simp only [Finset.mem_Icc, not_and, not_le] at hj hji
        simp [Nat.signedStirlingFirst_eq_zero_of_lt (hji hj.1)]
    have hmul_sum :
        ∑ j ∈ Finset.Icc 1 (m + 1), evalAt (Real.log n) (_root_.RatFunc.deriv^[j] r) *
            ((Nat.signedStirlingFirst i j : ℝ) * (c / (n : ℝ)) ^ i / (i.factorial : ℝ)) =
          (∑ j ∈ Finset.Icc 1 (m + 1), (Nat.signedStirlingFirst i j : ℝ) / (i.factorial : ℝ) *
            evalAt (Real.log n) (_root_.RatFunc.deriv^[j] r)) * (c / (n : ℝ)) ^ i := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_sum, hsub_sum, div_pow]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← htaylor_eq, hdouble_sum]
  ring

/-- **Hou–Li asymptotic difference theorem (positive shift)**: for any `r : RatFunc ℝ` and `K ≥ 1`,
`evalAt (Real.log (n + 1)) r - evalAt (Real.log n) r` equals
`∑ i ∈ Finset.Icc 1 K, evalAt (Real.log n) (logDiffPlus r i) / n ^ i + o(1 / n ^ K)`. -/
theorem isLittleO_evalAt_log_add_one_sub (r : RatFunc ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (fun n : ℕ ↦ evalAt (Real.log ((n : ℝ) + 1)) r - evalAt (Real.log n) r -
        ∑ i ∈ Finset.Icc 1 K, evalAt (Real.log n) (logDiffPlus r i) / (n : ℝ) ^ i) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ K) := by
  simpa only [one_pow, one_mul] using isLittleO_evalAt_log_add_const_sub r 1 hK

/-- **Hou–Li asymptotic difference theorem (negative shift)**: for any `r : RatFunc ℝ` and `K ≥ 1`,
`evalAt (Real.log (n - 1)) r - evalAt (Real.log n) r` equals
`∑ i ∈ Finset.Icc 1 K, evalAt (Real.log n) (logDiffMinus r i) / n ^ i + o(1 / n ^ K)`. -/
theorem isLittleO_evalAt_log_sub_one_sub (r : RatFunc ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (fun n : ℕ ↦ evalAt (Real.log ((n : ℝ) - 1)) r - evalAt (Real.log n) r -
        ∑ i ∈ Finset.Icc 1 K, evalAt (Real.log n) (logDiffMinus r i) / (n : ℝ) ^ i) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ K) := by
  refine (isLittleO_evalAt_log_add_const_sub r (-1) hK).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with n
  rw [← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [logDiffMinus_def, ← smul_eq_C_mul, evalAt_smul]

private lemma tendsto_evalAt_logDiffPlus_two_div (r : RatFunc ℝ) :
    Tendsto (fun n : ℕ ↦ evalAt (Real.log n) (logDiffPlus r 2) / evalAt (Real.log n) r)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := tendsto_evalAt_deriv_div r
  have h2 :
      Tendsto (fun x : ℝ ↦ evalAt x (_root_.RatFunc.deriv (_root_.RatFunc.deriv r)) / evalAt x r)
        atTop (𝓝 0) := by
    by_cases hdr : _root_.RatFunc.deriv r = 0
    · simp [hdr, evalAt_zero]
    · have hmul := (tendsto_evalAt_deriv_div (_root_.RatFunc.deriv r)).mul h1
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_evalAt_ne_zero hdr] with x hx; field_simp
  have hdiff : Tendsto (fun x : ℝ ↦
        (evalAt x (_root_.RatFunc.deriv (_root_.RatFunc.deriv r)) / evalAt x r -
          evalAt x (_root_.RatFunc.deriv r) / evalAt x r) / 2)
      atTop (𝓝 0) := by simpa using (h2.sub h1).div_const 2
  refine (hdiff.comp hlog).congr' ?_
  filter_upwards [hlog.eventually (eventually_eval_denom_ne_zero (_root_.RatFunc.deriv r)),
    hlog.eventually (eventually_eval_denom_ne_zero
      (_root_.RatFunc.deriv (_root_.RatFunc.deriv r)))] with n hd1 hd2
  dsimp only [Function.comp_apply]
  have h2_eq : (_root_.RatFunc.deriv (_root_.RatFunc.deriv r) -
    _root_.RatFunc.deriv r) / C (2 : ℝ) =
      (2 : ℝ)⁻¹ • (_root_.RatFunc.deriv (_root_.RatFunc.deriv r) +
        (-1 : ℝ) • _root_.RatFunc.deriv r) := by
    rw [smul_eq_C_mul, mul_comm, map_inv₀, ← div_eq_mul_inv, neg_one_smul, sub_eq_add_neg]
  rw [logDiffPlus_two, h2_eq, evalAt_smul, evalAt_add hd2 (denom_smul_eval_ne_zero hd1),
    evalAt_smul]
  ring

private lemma isLittleO_one_div_sq_of_tendsto {f : ℕ → ℝ}
    (hf : Tendsto (fun n : ℕ ↦ f n / ((1 : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 0)) :
    f =o[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  refine isLittleO_of_tendsto' ?_ hf
  filter_upwards [eventually_ge_atTop 1] with n hn h0
  exact absurd h0 (div_ne_zero one_ne_zero (pow_ne_zero 2 (Nat.cast_pos.mpr hn).ne'))

private lemma isLittleO_evalAt_log_add_const_div {r : RatFunc ℝ} (hr : r ≠ 0) (c : ℝ) :
    (fun n : ℕ ↦ evalAt (Real.log ((n : ℝ) + c)) r / evalAt (Real.log n) r -
        (1 + c * evalAt (Real.log n)
          (_root_.RatFunc.deriv r) / (evalAt (Real.log n) r * (n : ℝ)))) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  have hdiff3 := isLittleO_evalAt_log_add_const_sub r c (K := 3) (by decide)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_ne : ∀ᶠ n : ℕ in atTop, evalAt (Real.log n) r ≠ 0 :=
    hlog.eventually (eventually_evalAt_ne_zero hr)
  have herr3 : (fun n : ℕ ↦
        (evalAt (Real.log ((n : ℝ) + c)) r - evalAt (Real.log n) r -
          ∑ i ∈ Finset.Icc 1 3, c ^ i * evalAt (Real.log n) (logDiffPlus r i) / (n : ℝ) ^ i) /
          evalAt (Real.log n) r) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
    refine isLittleO_one_div_sq_of_tendsto ?_
    have hprod := hdiff3.tendsto_div_nhds_zero.mul
      (isLittleO_rpow_neg_evalAt_log hr zero_lt_one).tendsto_div_nhds_zero
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have _hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.rpow_neg_one]; field_simp
  have hterm2 : (fun n : ℕ ↦
        c ^ 2 * evalAt (Real.log n) (logDiffPlus r 2) / evalAt (Real.log n) r / (n : ℝ) ^ 2)
      =o[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
    refine isLittleO_one_div_sq_of_tendsto ?_
    have ht := (tendsto_evalAt_logDiffPlus_two_div r).const_mul (c ^ 2)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have _hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
  have hterm3 : (fun n : ℕ ↦
        c ^ 3 * evalAt (Real.log n) (logDiffPlus r 3) / evalAt (Real.log n) r / (n : ℝ) ^ 3)
      =o[atTop] (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
    refine isLittleO_one_div_sq_of_tendsto ?_
    have ha : Tendsto (fun n : ℕ ↦ evalAt (Real.log n) (logDiffPlus r 3) / (n : ℝ) ^ (1 / 2 : ℝ))
        atTop (𝓝 0) :=
      (isLittleO_evalAt_log_rpow_pos (logDiffPlus r 3) (by norm_num)).tendsto_div_nhds_zero
    have hb : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-1 / 2 : ℝ) / evalAt (Real.log n) r)
        atTop (𝓝 0) := by
      simpa [neg_div] using
        (isLittleO_rpow_neg_evalAt_log hr (ε := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
    have hprod := (ha.mul hb).const_mul (c ^ 3)
    rw [mul_zero, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_sub : (n : ℝ) ^ (-1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_sub hn_pos]; norm_num; exact Real.rpow_neg_one _
    have hmul : c ^ 3 * (evalAt (Real.log n) (logDiffPlus r 3) / (n : ℝ) ^ (1 / 2 : ℝ) *
        ((n : ℝ) ^ (-1 / 2 : ℝ) / evalAt (Real.log n) r)) =
        c ^ 3 * evalAt (Real.log n) (logDiffPlus r 3) / evalAt (Real.log n) r *
          ((n : ℝ) ^ (-1 / 2 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
    rw [hmul, h_sub]; field_simp
  refine ((herr3.add hterm2).add hterm3).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1, hev_ne] with n hn hne
  have _hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), logDiffPlus_one]
  field_simp; ring

/-- **Hou–Li quotient expansion (positive shift)**: for `r ≠ 0`,
`evalAt (Real.log (n + 1)) r / evalAt (Real.log n) r = 1 + evalAt (Real.log n) (deriv r) /
(evalAt (Real.log n) r * n) + o(1 / n ^ 2)`. -/
theorem isLittleO_evalAt_log_add_one_div {r : RatFunc ℝ} (hr : r ≠ 0) :
    (fun n : ℕ ↦ evalAt (Real.log ((n : ℝ) + 1)) r / evalAt (Real.log n) r -
        (1 + evalAt (Real.log n)
          (_root_.RatFunc.deriv r) / (evalAt (Real.log n) r * (n : ℝ)))) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  simpa only [one_mul] using isLittleO_evalAt_log_add_const_div hr 1

/-- **Hou–Li quotient expansion (negative shift)**: for `r ≠ 0`,
`evalAt (Real.log (n - 1)) r / evalAt (Real.log n) r = 1 - evalAt (Real.log n) (deriv r) /
(evalAt (Real.log n) r * n) + o(1 / n ^ 2)`. -/
theorem isLittleO_evalAt_log_sub_one_div {r : RatFunc ℝ} (hr : r ≠ 0) :
    (fun n : ℕ ↦ evalAt (Real.log ((n : ℝ) - 1)) r / evalAt (Real.log n) r -
        (1 - evalAt (Real.log n)
          (_root_.RatFunc.deriv r) / (evalAt (Real.log n) r * (n : ℝ)))) =o[atTop]
      (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  simpa only [sub_eq_add_neg, neg_one_mul, neg_div] using
    isLittleO_evalAt_log_add_const_div hr (-1)

end HouLiAsymptotics

section Witnesses

/-- Concrete Hou–Li coefficient witness: `logDiffPlus X 1 = 1`. -/
theorem logDiffPlus_X_one : logDiffPlus (X : RatFunc ℝ) 1 = 1 := by
  rw [logDiffPlus_one, _root_.RatFunc.deriv_X]

/-- Concrete Hou–Li coefficient witness: `logDiffMinus X 1 = -1`. -/
theorem logDiffMinus_X_one : logDiffMinus (X : RatFunc ℝ) 1 = -1 := by
  rw [logDiffMinus_one, _root_.RatFunc.deriv_X]

/-- Concrete Hou–Li coefficient witness: `logDiffPlus X 2 = -1 / 2`. -/
theorem logDiffPlus_X_two : logDiffPlus (X : RatFunc ℝ) 2 = -1 / 2 := by
  rw [logDiffPlus_two, _root_.RatFunc.deriv_X, _root_.RatFunc.deriv_one, zero_sub, neg_div,
    ← map_ofNat (C (K := ℝ)) 2, neg_div]

/-- Concrete Hou–Li coefficient witness: `logDiffMinus X 2 = -1 / 2`. -/
theorem logDiffMinus_X_two : logDiffMinus (X : RatFunc ℝ) 2 = -1 / 2 := by
  rw [logDiffMinus_two, _root_.RatFunc.deriv_X, _root_.RatFunc.deriv_one, zero_sub, neg_div,
    ← map_ofNat (C (K := ℝ)) 2, neg_div]

/-- Quadratic monomial Hou–Li coefficient witness: `logDiffPlus (X ^ 2) 1 = C 2 * X`. -/
theorem logDiffPlus_X_sq_one : logDiffPlus (X ^ 2 : RatFunc ℝ) 1 = C 2 * X := by
  rw [logDiffPlus_one, _root_.RatFunc.deriv_pow, _root_.RatFunc.deriv_X,
    mul_one]; simp [← map_ofNat (C (K := ℝ)) 2]

/-- Quadratic monomial Hou–Li coefficient witness: `logDiffPlus (X ^ 2) 2 = 1 - X`. -/
theorem logDiffPlus_X_sq_two : logDiffPlus (X ^ 2 : RatFunc ℝ) 2 = 1 - X := by
  have hd1 : _root_.RatFunc.deriv (X ^ 2 : RatFunc ℝ) = C 2 * X := by
    simpa [logDiffPlus_one] using logDiffPlus_X_sq_one
  have hd2 : _root_.RatFunc.deriv (_root_.RatFunc.deriv (X ^ 2 : RatFunc ℝ)) = C 2 := by
    rw [hd1, _root_.RatFunc.deriv_mul, _root_.RatFunc.deriv_C, zero_mul, zero_add,
      _root_.RatFunc.deriv_X, mul_one]
  rw [logDiffPlus_two, hd2, hd1, div_eq_iff (C_ne_zero_of_ne_zero (by norm_num))]; ring

/-- Sharpness witness for `intDegree_deriv_le` and `intDegree_logDiffPlus_le`: for `r = 1`,
`deriv 1 = 0` and `logDiffPlus 1 1 = 0`, while
`(0 : RatFunc ℝ).intDegree = 0 > -1 = (1 : RatFunc ℝ).intDegree - 1`. -/
theorem intDegree_deriv_one_sharpness :
    _root_.RatFunc.deriv (1 : RatFunc ℝ) = 0 ∧
      logDiffPlus (1 : RatFunc ℝ) 1 = 0 ∧
      (1 : RatFunc ℝ).intDegree - 1 < (_root_.RatFunc.deriv (1 : RatFunc ℝ)).intDegree := by
  simp

end Witnesses

end PaperLib.RatFunc
