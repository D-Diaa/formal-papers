module

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First- and Second-Order Divided Differences, Identric Means, and Polygamma Bounds

This module develops first- and second-order divided differences for real-valued functions,
integral representations, Mean Value Theorem and polynomial Taylor bounds, the identric mean on
positive intervals, and monotonicity/Lipschitz bounds for real polygamma functions:

1. **First-order divided differences (`dividedDiff₁`)**: defined on `ℝ × ℝ` by `deriv f x` on the
   diagonal `x = y` and `(f x - f y) / (x - y)` off the diagonal, with symmetry
   (`dividedDiff₁_comm`), denominator clearing (`dividedDiff₁_mul_sub`, `sub_mul_dividedDiff₁`),
   linearity (`dividedDiff₁_add`, `dividedDiff₁_smul`, `dividedDiff₁_const`, `dividedDiff₁_id`,
   `dividedDiff₁_sub`), integral representation (`dividedDiff₁_eq_integral`), joint continuity
   (`continuous_dividedDiff₁`), Mean Value Theorem bounds (`abs_dividedDiff₁_le_on_Icc`,
   `abs_dividedDiff₁_le`), and a polynomial Taylor bound (`abs_dividedDiff₁_polynomial_le`).
2. **Second-order divided differences (`dividedDiff₂`)**: defined via the Peano simplex integral
   `∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t),`
   `iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z)`, with symmetry, exact first-difference
   identities (`dividedDiff₁_sub_dividedDiff₁_left`, `dividedDiff₁_sub_dividedDiff₁_right`,
   `dividedDiff₂_eq_of_ne`), uniform second-derivative bound `|dividedDiff₂ f x y z| ≤ M / 2`
   (`abs_dividedDiff₂_le_of_iteratedDeriv_le`), and linear-growth first-divided-difference bound
   (`abs_dividedDiff₁_le_add_of_dividedDiff₂_le`).
3. **Identric mean and polygamma bounds (`dividedDiffIdentricMean`)**: interval containment
   (`dividedDiffIdentricMean_mem_Icc`) and positivity (`dividedDiffIdentricMean_pos`) via the
   Fundamental Theorem of Calculus on `Real.log`, antitonicity of `|Real.polygamma (k + 1) x|`
   on `(0, ∞)` (`antitoneOn_abs_polygamma_Ioi`), and uniform Lipschitz/identric-mean bounds on
   compact positive intervals (`abs_dividedDiff₁_polygamma_le`,
   `max_abs_polygamma_dividedDiffIdentricMean_le`).
4. **Explicit evaluations**: exact values on `x ^ 2`, `x ^ 3`, `dividedDiffIdentricMean 1 1`, and
   `dividedDiffIdentricMean 1 2`.

## Main definitions

* `PaperLib.Real.dividedDiff₁`: first-order divided difference of `f : ℝ → ℝ`.
* `PaperLib.Real.dividedDiff₂`: second-order divided difference via the simplex Peano integral.
* `PaperLib.Real.dividedDiffIdentricMean`: identric mean on `ℝ × ℝ`.

## Main results

* First-order properties: `PaperLib.Real.dividedDiff₁_def`, `PaperLib.Real.dividedDiff₁_self`,
  `PaperLib.Real.dividedDiff₁_of_ne`, `PaperLib.Real.dividedDiff₁_comm`,
  `PaperLib.Real.dividedDiff₁_mul_sub`, `PaperLib.Real.sub_mul_dividedDiff₁`,
  `PaperLib.Real.dividedDiff₁_add`, `PaperLib.Real.dividedDiff₁_smul`,
  `PaperLib.Real.dividedDiff₁_const`, `PaperLib.Real.dividedDiff₁_id`,
  `PaperLib.Real.dividedDiff₁_sub`, `PaperLib.Real.dividedDiff₁_eq_integral`,
  `PaperLib.Real.continuous_dividedDiff₁`, `PaperLib.Real.abs_dividedDiff₁_le_on_Icc`,
  `PaperLib.Real.abs_dividedDiff₁_le`, `PaperLib.Real.abs_dividedDiff₁_polynomial_le`.
* Second-order properties: `PaperLib.Real.dividedDiff₂_def`,
  `PaperLib.Real.dividedDiff₂_comm_left`, `PaperLib.Real.dividedDiff₂_comm_right`,
  `PaperLib.Real.dividedDiff₂_cycle`, `PaperLib.Real.dividedDiff₁_sub_dividedDiff₁_left`,
  `PaperLib.Real.dividedDiff₁_sub_dividedDiff₁_right`, `PaperLib.Real.dividedDiff₂_eq_of_ne`,
  `PaperLib.Real.dividedDiff₂_eq_div_of_ne`,
  `PaperLib.Real.abs_dividedDiff₂_le_of_iteratedDeriv_le`,
  `PaperLib.Real.abs_dividedDiff₁_le_add_of_dividedDiff₂_le`.
* Identric mean and polygamma bounds: `PaperLib.Real.dividedDiffIdentricMean_def`,
  `PaperLib.Real.dividedDiffIdentricMean_self`, `PaperLib.Real.dividedDiffIdentricMean_comm`,
  `PaperLib.Real.dividedDiffIdentricMean_mem_Icc`, `PaperLib.Real.dividedDiffIdentricMean_pos`,
  `PaperLib.Real.antitoneOn_abs_polygamma_Ioi`, `PaperLib.Real.abs_dividedDiff₁_polygamma_le`,
  `PaperLib.Real.max_abs_polygamma_dividedDiffIdentricMean_le`.
* Explicit evaluations: `PaperLib.Real.dividedDiff₁_sq`, `PaperLib.Real.dividedDiff₂_cube`,
  `PaperLib.Real.dividedDiffIdentricMean_one_one`,
  `PaperLib.Real.dividedDiffIdentricMean_one_two`.

## References

* Carl de Boor, *A Practical Guide to Splines*, Springer, 1978,
  `doi:10.1007/978-1-4612-6333-3`.
* Peter S. Bullen, *Handbook of Means and Their Inequalities*, Springer, 2003,
  `doi:10.1007/978-94-017-0399-4`.
* Mikhail Sh. Birman and Michael Solomyak, *Double Operator Integrals in a Hilbert Space*,
  Integral Equations Operator Theory, 2003, `doi:10.1007/s00020-003-1157-8`.
* Vladimir V. Peller, *Multiple operator integrals and higher operator derivatives*,
  J. Funct. Anal., 2006, `doi:10.1016/j.jfa.2005.09.003`.
* Kenneth B. Stolarsky, *Generalizations of the Logarithmic Mean*, Mathematics Magazine, 1975,
  `doi:10.2307/2689825`.
* Horst Alzer, *On some inequalities for the gamma and psi functions*, Mathematics of
  Computation, 1997, `doi:10.1090/s0025-5718-97-00807-7`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PaperLib.Real

/-! ### First-order divided differences -/

/-- First-order divided difference of `f : ℝ → ℝ` at `x, y : ℝ`, defined as `deriv f x` on the
diagonal `x = y` and `(f x - f y) / (x - y)` off the diagonal. -/
noncomputable def dividedDiff₁ (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then deriv f x else (f x - f y) / (x - y)

/-- Definitional unfolding of `dividedDiff₁`. -/
theorem dividedDiff₁_def (f : ℝ → ℝ) (x y : ℝ) :
    dividedDiff₁ f x y = if x = y then deriv f x else (f x - f y) / (x - y) := by
  rfl

/-- On the diagonal `x = y`, `dividedDiff₁ f x x` reduces to `deriv f x`. -/
@[simp, grind =]
theorem dividedDiff₁_self (f : ℝ → ℝ) (x : ℝ) : dividedDiff₁ f x x = deriv f x := by
  simp [dividedDiff₁_def]

/-- Off the diagonal `x ≠ y`, `dividedDiff₁ f x y` equals `(f x - f y) / (x - y)`. -/
theorem dividedDiff₁_of_ne (f : ℝ → ℝ) {x y : ℝ} (h : x ≠ y) :
    dividedDiff₁ f x y = (f x - f y) / (x - y) := by
  simp [dividedDiff₁_def, h]

/-- Symmetry of the first-order divided difference: `dividedDiff₁ f x y = dividedDiff₁ f y x`. -/
theorem dividedDiff₁_comm (f : ℝ → ℝ) (x y : ℝ) :
    dividedDiff₁ f x y = dividedDiff₁ f y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [dividedDiff₁_of_ne f hxy, dividedDiff₁_of_ne f (Ne.symm hxy),
      ← neg_sub y x, ← neg_sub (f y) (f x), neg_div_neg_eq]

/-- Clearing the denominator in `dividedDiff₁ f x y * (x - y) = f x - f y` (unconditional in
Lean since `x - x = 0` annihilates `deriv f x`). -/
theorem dividedDiff₁_mul_sub (f : ℝ → ℝ) (x y : ℝ) :
    dividedDiff₁ f x y * (x - y) = f x - f y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [dividedDiff₁_of_ne f hxy, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)]

/-- Left-multiplication form of `dividedDiff₁_mul_sub`: `(x - y) * dividedDiff₁ f x y = f x - f y`.
-/
theorem sub_mul_dividedDiff₁ (f : ℝ → ℝ) (x y : ℝ) :
    (x - y) * dividedDiff₁ f x y = f x - f y := by
  rw [mul_comm, dividedDiff₁_mul_sub]

/-- Additivity of `dividedDiff₁` when both functions are differentiable at `x` if `x = y`. -/
theorem dividedDiff₁_add {f g : ℝ → ℝ} {x y : ℝ}
    (hf : x = y → DifferentiableAt ℝ f x) (hg : x = y → DifferentiableAt ℝ g x) :
    dividedDiff₁ (f + g) x y = dividedDiff₁ f x y + dividedDiff₁ g x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [deriv_add (hf rfl) (hg rfl)]
  · rw [dividedDiff₁_of_ne _ hxy, dividedDiff₁_of_ne f hxy, dividedDiff₁_of_ne g hxy,
      Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_div]

/-- Scalar homogeneity of `dividedDiff₁` when `f` is differentiable at `x` if `x = y`. -/
theorem dividedDiff₁_smul (c : ℝ) {f : ℝ → ℝ} {x y : ℝ}
    (hf : x = y → DifferentiableAt ℝ f x) :
    dividedDiff₁ (c • f) x y = c * dividedDiff₁ f x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [deriv_const_smul c (hf rfl)]
  · rw [dividedDiff₁_of_ne _ hxy, dividedDiff₁_of_ne f hxy, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, ← mul_sub, mul_div_assoc]

/-- The first-order divided difference of a constant function vanishes identically. -/
@[simp]
theorem dividedDiff₁_const (c x y : ℝ) : dividedDiff₁ (fun _ ↦ c) x y = 0 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [dividedDiff₁_of_ne _ hxy, sub_self, zero_div]

/-- The first-order divided difference of the identity function is identically `1`. -/
@[simp, grind =]
theorem dividedDiff₁_id (x y : ℝ) : dividedDiff₁ id x y = 1 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [dividedDiff₁_of_ne _ hxy, id_eq, id_eq, div_self (sub_ne_zero.mpr hxy)]

/-- Subtractivity of `dividedDiff₁` when both functions are differentiable at `x` if `x = y`. -/
theorem dividedDiff₁_sub {f g : ℝ → ℝ} {x y : ℝ}
    (hf : x = y → DifferentiableAt ℝ f x) (hg : x = y → DifferentiableAt ℝ g x) :
    dividedDiff₁ (f - g) x y = dividedDiff₁ f x y - dividedDiff₁ g x y := by
  by_cases hxy : x = y
  · subst hxy
    simp [deriv_sub (hf rfl) (hg rfl)]
  · rw [dividedDiff₁_of_ne _ hxy, dividedDiff₁_of_ne f hxy, dividedDiff₁_of_ne g hxy,
      Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, sub_div]

/-- Integral representation of `dividedDiff₁` for `C¹` functions:
`dividedDiff₁ f x y = ∫ t in (0 : ℝ)..1, deriv f ((1 - t) * x + t * y)`. -/
theorem dividedDiff₁_eq_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    dividedDiff₁ f x y = ∫ t in (0 : ℝ)..1, deriv f ((1 - t) * x + t * y) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hcont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  rcases eq_or_ne x y with rfl | hxy
  · have hint : (fun t : ℝ ↦ deriv f ((1 - t) * x + t * x)) = fun _ ↦ deriv f x := by
      ext t; ring_nf
    rw [dividedDiff₁_self, hint, intervalIntegral.integral_const, sub_zero, one_smul]
  · let g : ℝ → ℝ := fun t ↦ f ((1 - t) * x + t * y)
    have hlin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 - s) * x + s * y) (y - x) t := fun t ↦ by
      have hd := (((hasDerivAt_id t).const_sub 1).mul_const x).add ((hasDerivAt_id t).mul_const y)
      exact hd.congr_deriv (by ring)
    have hg : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt g (deriv f ((1 - t) * x + t * y) * (y - x)) t :=
      fun t _ ↦ (hdiff _).hasDerivAt.comp t (hlin t)
    have hint : IntervalIntegrable (fun t : ℝ ↦ deriv f ((1 - t) * x + t * y) * (y - x))
        volume 0 1 :=
      ((hcont.comp (by fun_prop)).mul_const (y - x)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hint
    rw [intervalIntegral.integral_mul_const] at hftc
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    rw [dividedDiff₁_comm, dividedDiff₁_of_ne f (Ne.symm hxy), div_eq_iff hyx]
    simpa [g] using hftc.symm

/-- Joint continuity of `(x, y) ↦ dividedDiff₁ f x y` on `ℝ × ℝ` whenever `f` is `C¹`. -/
theorem continuous_dividedDiff₁ {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × ℝ ↦ dividedDiff₁ f p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ dividedDiff₁ f p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, deriv f ((1 - t) * p.1 + t * p.2) :=
    funext fun p ↦ dividedDiff₁_eq_integral hf p.1 p.2
  rw [heq]
  have hcont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ deriv f ((1 - q.2) * q.1.1 + q.2 * q.1.2)) :=
    (hf.continuous_deriv (by norm_num)).comp (by fun_prop)
  exact contDiff_zero.mp ((contDiff_zero.mpr hcont).parametric_intervalIntegral)

/-- Mean Value Theorem bound on a compact interval `[a, b]`: if `f` is differentiable on
`Set.Icc a b` and `|deriv f z| ≤ M` for all `z ∈ Set.Icc a b`, then
`|dividedDiff₁ f x y| ≤ M` for all `x, y ∈ Set.Icc a b`. -/
theorem abs_dividedDiff₁_le_on_Icc {f : ℝ → ℝ} {a b M x y : ℝ}
    (hf : DifferentiableOn ℝ f (Set.Icc a b))
    (hM : ∀ z ∈ Set.Icc a b, |deriv f z| ≤ M)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |dividedDiff₁ f x y| ≤ M := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hxy (hf.continuousOn.mono hsub)
      (hf.mono (Set.Ioo_subset_Icc_self.trans hsub))
    rw [dividedDiff₁_comm, dividedDiff₁_of_ne f hxy.ne', ← hslope]
    exact hM c (hsub (Set.Ioo_subset_Icc_self hc))
  · rw [dividedDiff₁_self]
    exact hM x hx
  · have hsub : Set.Icc y x ⊆ Set.Icc a b := Set.Icc_subset_Icc hy.1 hx.2
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hyx (hf.continuousOn.mono hsub)
      (hf.mono (Set.Ioo_subset_Icc_self.trans hsub))
    rw [dividedDiff₁_of_ne f hyx.ne', ← hslope]
    exact hM c (hsub (Set.Ioo_subset_Icc_self hc))

/-- Global Mean Value Theorem bound: if `f` is differentiable on `ℝ` and `|deriv f z| ≤ M`
for all `z : ℝ`, then `|dividedDiff₁ f x y| ≤ M` for all `x, y : ℝ`. -/
theorem abs_dividedDiff₁_le {f : ℝ → ℝ} {M : ℝ}
    (hf : Differentiable ℝ f) (hM : ∀ z, |deriv f z| ≤ M) (x y : ℝ) :
    |dividedDiff₁ f x y| ≤ M :=
  abs_dividedDiff₁_le_on_Icc hf.differentiableOn (fun z _ ↦ hM z)
    ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩

private lemma iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun z ↦ P.eval z) x = (Polynomial.derivative^[k] P).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv k (fun z ↦ P.eval z) =
        fun z ↦ (Polynomial.derivative^[k] P).eval z :=
      funext ih
    rw [hfun, Polynomial.deriv]

private lemma polynomial_eval_sub_eq_sum_taylor (P : Polynomial ℝ) (m : ℕ)
    (hdeg : P.degree ≤ m) (x y : ℝ) :
    P.eval x - P.eval y =
      ∑ k ∈ Finset.Icc 1 m,
        (iteratedDeriv k (fun z ↦ P.eval z) y / (k.factorial : ℝ)) * (x - y) ^ k := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hnat : P.natDegree ≤ m := by
    rw [Polynomial.degree_eq_natDegree hP] at hdeg
    exact Nat.cast_le.mp hdeg
  let Q : Polynomial ℝ := Polynomial.taylor y P
  have hQ_deg : Q.natDegree ≤ m := by simpa [Q] using hnat
  have hsum_supp : P.eval x = ∑ i ∈ Q.support, Q.coeff i * (x - y) ^ i := by
    have ht := congrArg (Polynomial.eval x) (Polynomial.sum_taylor_eq P y)
    rw [Polynomial.eval_sum] at ht
    simpa [Q, Polynomial.sum] using ht.symm
  have hsub : Q.support ⊆ Finset.range (m + 1) := fun i hi ↦
    Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hQ_deg))
  have hsum_range : P.eval x = ∑ i ∈ Finset.range (m + 1), Q.coeff i * (x - y) ^ i := by
    rw [hsum_supp]
    refine Finset.sum_subset hsub fun i _ hi ↦ ?_
    simp [Polynomial.notMem_support_iff.mp hi]
  rw [Finset.sum_range_succ'] at hsum_range
  have hQ0 : Q.coeff 0 * (x - y) ^ 0 = P.eval y := by
    simp [Q, Polynomial.taylor_coeff_zero]
  have hQ_coeff (k : ℕ) :
      Q.coeff (k + 1) =
        iteratedDeriv (k + 1) (fun z ↦ P.eval z) y / ((k + 1).factorial : ℝ) := by
    have hfac := congrArg (Polynomial.eval y)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) (k + 1)) P)
    rw [LinearMap.smul_apply, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
      ← Polynomial.taylor_coeff y P (k + 1), ← iteratedDeriv_polynomial_eval] at hfac
    have hne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_comm] at hfac
    exact eq_div_of_mul_eq hne hfac
  have hIcc : ∑ k ∈ Finset.range m, Q.coeff (k + 1) * (x - y) ^ (k + 1) =
      ∑ k ∈ Finset.Icc 1 m,
        (iteratedDeriv k (fun z ↦ P.eval z) y / (k.factorial : ℝ)) * (x - y) ^ k := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hQ_coeff k, add_comm 1 k]
  linarith [hsum_range, hQ0, hIcc]

/-- Polynomial divided-difference Taylor bound on `[a, b]`: for any polynomial `P : Polynomial ℝ`
of degree at most `m` and points `x, y ∈ Set.Icc a b`, `|dividedDiff₁ (fun z ↦ P.eval z) x y|` is
bounded by
`∑ k ∈ Finset.Icc 1 m, |iteratedDeriv k (fun z ↦ P.eval z) (xStar k)| * (b - a) ^ (k - 1) / k!`
whenever `xStar k ∈ Set.Icc a b` maximizes `|iteratedDeriv k (fun z ↦ P.eval z) ·|` on `[a, b]`.
For `m ≥ 1`, the `k = 1` term alone already bounds `|dividedDiff₁ (fun z ↦ P.eval z) x y|` by the
Mean Value Theorem (`abs_dividedDiff₁_le_on_Icc`). -/
theorem abs_dividedDiff₁_polynomial_le (P : Polynomial ℝ) (m : ℕ) (hdeg : P.degree ≤ m)
    {a b : ℝ} (hab : a ≤ b) (xStar : ℕ → ℝ)
    (hxStar : ∀ k ∈ Finset.Icc 1 m, xStar k ∈ Set.Icc a b ∧
      IsMaxOn (fun t ↦ |iteratedDeriv k (fun z ↦ P.eval z) t|) (Set.Icc a b) (xStar k))
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |dividedDiff₁ (fun z ↦ P.eval z) x y| ≤
      ∑ k ∈ Finset.Icc 1 m,
        |iteratedDeriv k (fun z ↦ P.eval z) (xStar k)| * (b - a) ^ (k - 1) / (k.factorial : ℝ) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hterm_nonneg : ∀ k ∈ Finset.Icc 1 m,
      0 ≤ |iteratedDeriv k (fun z ↦ P.eval z) (xStar k)| *
        (b - a) ^ (k - 1) / (k.factorial : ℝ) :=
    fun k _ ↦ div_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hba _)) (Nat.cast_nonneg _)
  by_cases hxy : x = y
  · subst hxy
    rw [dividedDiff₁_self]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Polynomial.eq_C_of_degree_le_zero hdeg]
      simp
    · have h1 : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
      have hsingle := Finset.single_le_sum hterm_nonneg h1
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one,
        div_one] at hsingle
      have hmax : |iteratedDeriv 1 (fun z ↦ P.eval z) x| ≤
          |iteratedDeriv 1 (fun z ↦ P.eval z) (xStar 1)| :=
        (hxStar 1 h1).2 hx
      rw [← iteratedDeriv_one]
      exact hmax.trans hsingle
  · have htaylor := polynomial_eval_sub_eq_sum_taylor P m hdeg x y
    have hdiv_eq : dividedDiff₁ (fun z ↦ P.eval z) x y =
        ∑ k ∈ Finset.Icc 1 m,
          (iteratedDeriv k (fun z ↦ P.eval z) y / (k.factorial : ℝ)) * (x - y) ^ (k - 1) := by
      rw [dividedDiff₁_of_ne _ hxy]
      have hpow : ∑ k ∈ Finset.Icc 1 m,
          (iteratedDeriv k (fun z ↦ P.eval z) y / (k.factorial : ℝ)) * (x - y) ^ k =
          (∑ k ∈ Finset.Icc 1 m,
            (iteratedDeriv k (fun z ↦ P.eval z) y / (k.factorial : ℝ)) *
              (x - y) ^ (k - 1)) * (x - y) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
      rw [htaylor, hpow, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxy)]
    rw [hdiv_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hmax : |iteratedDeriv k (fun z ↦ P.eval z) y| ≤
        |iteratedDeriv k (fun z ↦ P.eval z) (xStar k)| :=
      (hxStar k hk).2 hy
    have hxy_le : |x - y| ≤ b - a := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hpow_le : |x - y| ^ (k - 1) ≤ (b - a) ^ (k - 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hxy_le (k - 1)
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
    calc
      |iteratedDeriv k (fun z ↦ P.eval z) y| / (k.factorial : ℝ) * |x - y| ^ (k - 1)
        ≤ |iteratedDeriv k (fun z ↦ P.eval z) (xStar k)| / (k.factorial : ℝ) *
            (b - a) ^ (k - 1) := by
          gcongr
      _ = |iteratedDeriv k (fun z ↦ P.eval z) (xStar k)| *
            (b - a) ^ (k - 1) / (k.factorial : ℝ) := by
          ring

/-! ### Second-order divided differences -/

/-- Second-order divided difference of `f : ℝ → ℝ` at `x, y, z : ℝ`, defined via the Peano
simplex integral
`∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t),`
`iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z)`. For `C²` functions this coincides with
the algebraic second-order divided difference (see `dividedDiff₂_eq_div_of_ne`). -/
noncomputable def dividedDiff₂ (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t),
    iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z)

/-- Definitional unfolding of `dividedDiff₂`. -/
theorem dividedDiff₂_def (f : ℝ → ℝ) (x y z : ℝ) :
    dividedDiff₂ f x y z =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..(1 - t),
        iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z) := by
  rfl

/-- Symmetry of `dividedDiff₂` in its first two arguments:
`dividedDiff₂ f x y z = dividedDiff₂ f y x z`. -/
theorem dividedDiff₂_comm_left (f : ℝ → ℝ) (x y z : ℝ) :
    dividedDiff₂ f x y z = dividedDiff₂ f y x z := by
  simp only [dividedDiff₂_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z))
    (a := (0 : ℝ)) (b := 1 - t) (1 - t)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  congr 1
  ring

/-- Symmetry of `dividedDiff₂` in its last two arguments for `C²` functions:
`dividedDiff₂ f x y z = dividedDiff₂ f x z y`. -/
theorem dividedDiff₂_comm_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x y z : ℝ) :
    dividedDiff₂ f x y z = dividedDiff₂ f x z y := by
  have hcont2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  let F : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv 2 f ((1 - p.2 - p.1) * x + p.2 * y + p.1 * z)
  have hF_cont : Continuous F := hcont2.comp (by fun_prop)
  let G : ℝ → ℝ → ℝ := fun t s ↦ if s ≤ 1 - t then F (t, s) else 0
  have hrewrite (a b : ℝ) :
      dividedDiff₂ f x a b =
        ∫ t in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1,
          if s ≤ 1 - t then iteratedDeriv 2 f ((1 - s - t) * x + s * a + t * b) else 0 := by
    rw [dividedDiff₂_def, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsub : Ioc (0 : ℝ) (1 - t) ⊆ Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right (by linarith [ht.1])
    rw [intervalIntegral.integral_of_le ht0, ← Set.inter_eq_right.mpr hsub,
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    by_cases hst : s ≤ 1 - t
    · simp [Set.mem_Ioc, hs.1, hst]
    · simp [Set.mem_Ioc, hst]
  rw [hrewrite y z, hrewrite z y]
  have hG_meas : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
      hF_cont.measurable measurable_const
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hF_cont.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (F (0, 0))).trans
    (hC (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩)
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable C ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    have hp_Icc : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
    dsimp only [Function.uncurry, G]
    split_ifs
    · exact hC p hp_Icc
    · simpa using hC0
  have hswap : ∫ t in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, G t s =
      ∫ s in Ioc (0 : ℝ) 1, ∫ t in Ioc (0 : ℝ) 1, G t s :=
    integral_integral_swap hG_int
  refine hswap.trans (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_)
  dsimp only [G, F]
  have hiff : s ≤ 1 - t ↔ t ≤ 1 - s := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [hiff]
  congr 2
  ring

/-- Cyclic symmetry of `dividedDiff₂` for `C²` functions:
`dividedDiff₂ f x y z = dividedDiff₂ f y z x`. -/
theorem dividedDiff₂_cycle {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x y z : ℝ) :
    dividedDiff₂ f x y z = dividedDiff₂ f y z x := by
  rw [dividedDiff₂_comm_left, dividedDiff₂_comm_right hf]

/-- Exact left difference identity for all `x, y, z : ℝ` (including coinciding points) when
`f` is `C²`: `dividedDiff₁ f x z - dividedDiff₁ f y z = dividedDiff₂ f x y z * (x - y)`. -/
theorem dividedDiff₁_sub_dividedDiff₁_left {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x y z : ℝ) :
    dividedDiff₁ f x z - dividedDiff₁ f y z = dividedDiff₂ f x y z * (x - y) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdiff1 : Differentiable ℝ (deriv f) := by
    simpa [iteratedDeriv_one] using hf.differentiable_iteratedDeriv' 1
  have hcont2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  have hd2 : ∀ w : ℝ, HasDerivAt (deriv f) (iteratedDeriv 2 f w) w := fun w ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdiff1 w).hasDerivAt
  have hint_xz : IntervalIntegrable (fun t : ℝ ↦ deriv f ((1 - t) * x + t * z)) volume 0 1 :=
    ((hf1.continuous_deriv (by norm_num)).comp (by fun_prop)).intervalIntegrable 0 1
  have hint_yz : IntervalIntegrable (fun t : ℝ ↦ deriv f ((1 - t) * y + t * z)) volume 0 1 :=
    ((hf1.continuous_deriv (by norm_num)).comp (by fun_prop)).intervalIntegrable 0 1
  rw [dividedDiff₁_eq_integral hf1 x z, dividedDiff₁_eq_integral hf1 y z,
    ← intervalIntegral.integral_sub hint_xz hint_yz]
  have hinner (t : ℝ) :
      deriv f ((1 - t) * x + t * z) - deriv f ((1 - t) * y + t * z) =
        (∫ s in (0 : ℝ)..(1 - t),
          iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z)) * (x - y) := by
    let g : ℝ → ℝ := fun s ↦ iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z)
    let ψ : ℝ → ℝ := fun u ↦ deriv f ((1 - u * (1 - t) - t) * x + (u * (1 - t)) * y + t * z)
    have hψ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt ψ (g (u * (1 - t)) * ((1 - t) * (y - x))) u := fun u _ ↦ by
      have haff : HasDerivAt
          (fun v : ℝ ↦ (1 - v * (1 - t) - t) * x + (v * (1 - t)) * y + t * z)
          ((1 - t) * (y - x)) u := by
        have hlin : (fun v : ℝ ↦ (1 - v * (1 - t) - t) * x + (v * (1 - t)) * y + t * z) =
            fun v : ℝ ↦ ((1 - t) * x + t * z) + v * ((1 - t) * (y - x)) := by
          ext v; ring
        rw [hlin]
        simpa using ((hasDerivAt_id u).mul_const ((1 - t) * (y - x))).const_add
          ((1 - t) * x + t * z)
      exact (hd2 _).comp u haff
    have hint_u : IntervalIntegrable
        (fun u : ℝ ↦ g (u * (1 - t)) * ((1 - t) * (y - x))) volume 0 1 :=
      ((hcont2.comp (by fun_prop)).mul_const ((1 - t) * (y - x))).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hint_u
    rw [intervalIntegral.integral_mul_const] at hftc
    have hψ0 : ψ 0 = deriv f ((1 - t) * x + t * z) := by
      dsimp only [ψ]; congr 1; ring
    have hψ1 : ψ 1 = deriv f ((1 - t) * y + t * z) := by
      dsimp only [ψ]; congr 1; ring
    have hdiff_eq : deriv f ((1 - t) * x + t * z) - deriv f ((1 - t) * y + t * z) =
        (∫ u in (0 : ℝ)..1, g (u * (1 - t))) * ((1 - t) * (x - y)) := by
      rw [← hψ0, ← hψ1]
      linarith [hftc]
    rw [hdiff_eq]
    by_cases ht : 1 - t = 0
    · simp [ht]
    · rw [intervalIntegral.integral_comp_mul_right g ht, zero_mul, one_mul, smul_eq_mul]
      have hcancel : ∀ a b : ℝ, ((1 - t)⁻¹ * a) * ((1 - t) * b) = a * b := fun a b ↦ by
        field_simp [ht]
      exact hcancel _ _
  rw [intervalIntegral.integral_congr fun t _ ↦ hinner t, intervalIntegral.integral_mul_const,
    dividedDiff₂_def]

/-- Exact right difference identity for all `x, y, z : ℝ` (including coinciding points) when
`f` is `C²`: `dividedDiff₁ f x y - dividedDiff₁ f x z = dividedDiff₂ f x y z * (y - z)`. -/
theorem dividedDiff₁_sub_dividedDiff₁_right {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x y z : ℝ) :
    dividedDiff₁ f x y - dividedDiff₁ f x z = dividedDiff₂ f x y z * (y - z) := by
  rw [dividedDiff₁_comm f x y, dividedDiff₁_comm f x z,
    dividedDiff₁_sub_dividedDiff₁_left hf y z x, dividedDiff₂_cycle hf x y z]

/-- Two-stage divided-difference quotient formula when `x ≠ z` and `f` is `C²`:
`dividedDiff₂ f x y z = (dividedDiff₁ f y z - dividedDiff₁ f x y) / (z - x)`. -/
theorem dividedDiff₂_eq_of_ne {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y z : ℝ} (hxz : x ≠ z) :
    dividedDiff₂ f x y z = (dividedDiff₁ f y z - dividedDiff₁ f x y) / (z - x) := by
  have hzx : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
  rw [eq_div_iff hzx, dividedDiff₁_comm f x y, dividedDiff₂_cycle hf x y z]
  exact (dividedDiff₁_sub_dividedDiff₁_right hf y z x).symm

/-- Explicit three-node quotient formula for `dividedDiff₂ f x y z` when `x ≠ y`, `y ≠ z`,
and `x ≠ z`. -/
theorem dividedDiff₂_eq_div_of_ne {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y z : ℝ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    dividedDiff₂ f x y z = ((f y - f z) / (y - z) - (f x - f y) / (x - y)) / (z - x) := by
  rw [dividedDiff₂_eq_of_ne hf hxz, dividedDiff₁_of_ne f hyz, dividedDiff₁_of_ne f hxy]

/-- Uniform second-derivative bound on `dividedDiff₂`: if `f` is `C²` and
`∀ w, |iteratedDeriv 2 f w| ≤ M`, then `|dividedDiff₂ f x y z| ≤ M / 2`. -/
theorem abs_dividedDiff₂_le_of_iteratedDeriv_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ w, |iteratedDeriv 2 f w| ≤ M) (x y z : ℝ) :
    |dividedDiff₂ f x y z| ≤ M / 2 := by
  have hcont2 : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv' 2
  let g : ℝ → ℝ → ℝ := fun t s ↦ iteratedDeriv 2 f ((1 - s - t) * x + s * y + t * z)
  let H : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..(1 - t), g t s
  have hH_eq (t : ℝ) : H t = (1 - t) * ∫ u in (0 : ℝ)..1, g t (u * (1 - t)) := by
    by_cases ht : 1 - t = 0
    · simp [H, ht]
    · dsimp only [H]
      rw [intervalIntegral.integral_comp_mul_right (g t) ht, zero_mul, one_mul, smul_eq_mul,
        mul_inv_cancel_left₀ ht]
  have hH_cont : Continuous (fun t ↦ ∫ s in (0 : ℝ)..(1 - t), g t s) := by
    have hH_fun : (fun t ↦ ∫ s in (0 : ℝ)..(1 - t), g t s) =
        fun t ↦ (1 - t) * ∫ u in (0 : ℝ)..1, g t (u * (1 - t)) :=
      funext hH_eq
    rw [hH_fun]
    have hcont_u : Continuous (fun q : ℝ × ℝ ↦ g q.1 (q.2 * (1 - q.1))) :=
      hcont2.comp (by fun_prop)
    exact (continuous_const.sub continuous_id).mul
      (contDiff_zero.mp ((contDiff_zero.mpr hcont_u).parametric_intervalIntegral))
  have hH_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |H t| ≤ (1 - t) * M := fun t ht ↦ by
    have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have habs : |∫ s in (0 : ℝ)..(1 - t), g t s| ≤ ∫ s in (0 : ℝ)..(1 - t), |g t s| :=
      intervalIntegral.abs_integral_le_integral_abs ht0
    have hint_abs : IntervalIntegrable (fun s ↦ |g t s|) volume 0 (1 - t) :=
      ((hcont2.comp (by fun_prop)).abs).intervalIntegrable 0 (1 - t)
    have hmono : ∫ s in (0 : ℝ)..(1 - t), |g t s| ≤ ∫ _ in (0 : ℝ)..(1 - t), M :=
      intervalIntegral.integral_mono_on ht0 hint_abs intervalIntegrable_const fun s _ ↦ hM _
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact habs.trans hmono
  have habs_outer : |∫ t in (0 : ℝ)..1, H t| ≤ ∫ t in (0 : ℝ)..1, |H t| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have hmono_outer : ∫ t in (0 : ℝ)..1, |H t| ≤ ∫ t in (0 : ℝ)..1, (1 - t) * M :=
    intervalIntegral.integral_mono_on zero_le_one (hH_cont.abs.intervalIntegrable 0 1)
      ((continuous_const.sub continuous_id).mul continuous_const |>.intervalIntegrable 0 1)
      hH_bound
  have hint_half : ∫ t in (0 : ℝ)..1, (1 - t) * M = M / 2 := by
    rw [intervalIntegral.integral_mul_const]
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = (1 / 2 : ℝ) := by
      have hs := intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_self, sub_zero] at hs
      rw [hs, integral_id]
      norm_num
    rw [h1]
    ring
  rw [dividedDiff₂_def]
  exact (habs_outer.trans hmono_outer).trans_eq hint_half

/-- Linear-growth bound on `dividedDiff₁` from a uniform bound on `dividedDiff₂`:
if `f` is `C²` and `∀ x y z, |dividedDiff₂ f x y z| ≤ M`, then
`|dividedDiff₁ f x y| ≤ |deriv f 0| + M * (|x| + |y|)` for all `x, y : ℝ`. -/
theorem abs_dividedDiff₁_le_add_of_dividedDiff₂_le {f : ℝ → ℝ} {M : ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ x y z, |dividedDiff₂ f x y z| ≤ M) (x y : ℝ) :
    |dividedDiff₁ f x y| ≤ |deriv f 0| + M * (|x| + |y|) := by
  have h1 := dividedDiff₁_sub_dividedDiff₁_right hf x y 0
  have h2 := dividedDiff₁_sub_dividedDiff₁_left hf x 0 0
  rw [sub_zero] at h1 h2
  rw [dividedDiff₁_self] at h2
  have hdecomp : dividedDiff₁ f x y =
      deriv f 0 + dividedDiff₂ f x 0 0 * x + dividedDiff₂ f x y 0 * y := by
    linarith
  rw [hdecomp]
  have htri1 := abs_add_le (deriv f 0 + dividedDiff₂ f x 0 0 * x) (dividedDiff₂ f x y 0 * y)
  have htri2 := abs_add_le (deriv f 0) (dividedDiff₂ f x 0 0 * x)
  rw [abs_mul] at htri1
  rw [abs_mul] at htri2
  have hb1 : |dividedDiff₂ f x 0 0| * |x| ≤ M * |x| :=
    mul_le_mul_of_nonneg_right (hM x 0 0) (abs_nonneg x)
  have hb2 : |dividedDiff₂ f x y 0| * |y| ≤ M * |y| :=
    mul_le_mul_of_nonneg_right (hM x y 0) (abs_nonneg y)
  linarith

/-! ### Identric mean and polygamma bounds -/

/-- The identric mean of `x, y : ℝ`, defined as `x` on the diagonal `x = y` and
`Real.exp (-1 + (y * Real.log y - x * Real.log x) / (y - x))` for `x ≠ y`. -/
noncomputable def dividedDiffIdentricMean (x y : ℝ) : ℝ :=
  if x = y then x
  else _root_.Real.exp (-1 + (y * _root_.Real.log y - x * _root_.Real.log x) / (y - x))

/-- Definitional unfolding of `dividedDiffIdentricMean`. -/
theorem dividedDiffIdentricMean_def (x y : ℝ) :
    dividedDiffIdentricMean x y =
      if x = y then x
      else _root_.Real.exp (-1 + (y * _root_.Real.log y - x * _root_.Real.log x) / (y - x)) := by
  rfl

/-- On the diagonal `x = y`, `dividedDiffIdentricMean x x` equals `x`. -/
@[simp, grind =]
theorem dividedDiffIdentricMean_self (x : ℝ) : dividedDiffIdentricMean x x = x := by
  simp [dividedDiffIdentricMean_def]

/-- Symmetry of the identric mean: `dividedDiffIdentricMean x y = dividedDiffIdentricMean y x`. -/
theorem dividedDiffIdentricMean_comm (x y : ℝ) : dividedDiffIdentricMean x y =
    dividedDiffIdentricMean y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [dividedDiffIdentricMean_def, hxy, Ne.symm hxy, ↓reduceIte]
    rw [← neg_sub (x * _root_.Real.log x) (y * _root_.Real.log y), ← neg_sub x y,
      neg_div_neg_eq]

/-- Interval containment of the identric mean: for `0 < a₀` and `x, y ∈ [a₀, b₀]`,
`a₀ ≤ dividedDiffIdentricMean x y ∧ dividedDiffIdentricMean x y ≤ b₀`. -/
theorem dividedDiffIdentricMean_mem_Icc {a₀ b₀ x y : ℝ} (ha₀ : 0 < a₀)
    (hax : a₀ ≤ x) (hxb : x ≤ b₀) (hay : a₀ ≤ y) (hyb : y ≤ b₀) :
    a₀ ≤ dividedDiffIdentricMean x y ∧ dividedDiffIdentricMean x y ≤ b₀ := by
  wlog hxy : x ≤ y
  · rw [dividedDiffIdentricMean_comm]
    exact this ha₀ hay hyb hax hxb (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp [hax, hxb]
  have hx : 0 < x := ha₀.trans_le hax
  have hy : 0 < y := hx.trans hlt
  have hb₀ : 0 < b₀ := hy.trans_le hyb
  let g : ℝ → ℝ := fun t ↦ t * _root_.Real.log t - t
  have hg_deriv : ∀ t ∈ Set.uIcc x y, HasDerivAt g (_root_.Real.log t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hlt.le] at ht
    have ht_pos : 0 < t := hx.trans_le ht.1
    have hd :=
      ((hasDerivAt_id t).mul (_root_.Real.hasDerivAt_log ht_pos.ne')).sub (hasDerivAt_id t)
    refine hd.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [ht_pos.ne']
    ring
  have hint_log : IntervalIntegrable _root_.Real.log volume x y := by
    refine ContinuousOn.intervalIntegrable (_root_.Real.continuousOn_log.mono fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hlt.le] at ht
    exact ne_of_gt (hx.trans_le ht.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_log
  have hlog_lo : (y - x) * _root_.Real.log a₀ ≤ ∫ t in x..y, _root_.Real.log t := by
    have hm := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const hint_log
      fun t ht ↦ _root_.Real.log_le_log ha₀ (hax.trans ht.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hlog_hi : ∫ t in x..y, _root_.Real.log t ≤ (y - x) * _root_.Real.log b₀ := by
    have hm := intervalIntegral.integral_mono_on hlt.le hint_log intervalIntegrable_const
      fun t ht ↦ _root_.Real.log_le_log (hx.trans_le ht.1) (ht.2.trans hyb)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
  have hyx_pos : 0 < y - x := sub_pos.mpr hlt
  have hexp_eq :
      -1 + (y * _root_.Real.log y - x * _root_.Real.log x) / (y - x) =
        (∫ t in x..y, _root_.Real.log t) / (y - x) := by
    rw [hftc]
    dsimp only [g]
    field_simp [hyx_pos.ne']
    ring
  have hdiv_lo :
      _root_.Real.log a₀ ≤ -1 + (y * _root_.Real.log y - x * _root_.Real.log x) / (y - x) := by
    rw [hexp_eq, le_div_iff₀ hyx_pos]
    linarith
  have hdiv_hi :
      -1 + (y * _root_.Real.log y - x * _root_.Real.log x) / (y - x) ≤ _root_.Real.log b₀ := by
    rw [hexp_eq, div_le_iff₀ hyx_pos]
    linarith
  simp only [dividedDiffIdentricMean_def, hlt.ne, ↓reduceIte]
  exact ⟨(_root_.Real.exp_log ha₀).symm.trans_le (_root_.Real.exp_le_exp.mpr hdiv_lo),
    (_root_.Real.exp_le_exp.mpr hdiv_hi).trans_eq (_root_.Real.exp_log hb₀)⟩

/-- Positivity of the identric mean on `(0, ∞) × (0, ∞)`. -/
theorem dividedDiffIdentricMean_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < dividedDiffIdentricMean x y := by
  have ha₀ : 0 < min x y := lt_min hx hy
  exact ha₀.trans_le
    (dividedDiffIdentricMean_mem_Icc ha₀ (min_le_left x y) (le_max_left x y)
      (min_le_right x y) (le_max_right x y)).1

/-- Antitonicity of `x ↦ |Real.polygamma (k + 1) x|` on `(0, ∞)` for every `k : ℕ`. -/
theorem antitoneOn_abs_polygamma_Ioi (k : ℕ) :
    AntitoneOn (fun x ↦ |_root_.Real.polygamma (k + 1) x|) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  have hpos_x := _root_.Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ k + 1) hx
  have hpos_y := _root_.Real.neg_one_pow_mul_polygamma_pos (by omega : 1 ≤ k + 1) hy
  have habs_eq (u : ℝ)
      (hpos : 0 < (-1 : ℝ) ^ (k + 1 + 1) * _root_.Real.polygamma (k + 1) u) :
      |_root_.Real.polygamma (k + 1) u| =
        (-1 : ℝ) ^ (k + 1 + 1) * _root_.Real.polygamma (k + 1) u := by
    rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs_eq x hpos_x, habs_eq y hpos_y]
  have hsum (u : ℝ) (hu : 0 < u) :
      HasSum (fun j : ℕ ↦ ((k + 1).factorial : ℝ) / (u + j) ^ (k + 2))
        ((-1 : ℝ) ^ (k + 1 + 1) * _root_.Real.polygamma (k + 1) u) := by
    refine ((_root_.Real.hasSum_polygamma_of_pos (by omega : 1 ≤ k + 1) hu).mul_left
      ((-1 : ℝ) ^ (k + 1 + 1))).congr_fun fun j ↦ ?_
    rw [← mul_div_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  refine hasSum_le (fun j ↦ ?_) (hsum y hy) (hsum x hx)
  have hxj : 0 < x + j := by linarith [mem_Ioi.mp hx, Nat.cast_nonneg (α := ℝ) j]
  have hyj : x + j ≤ y + j := by linarith
  gcongr

private lemma abs_dividedDiff₁_le_at_left_of_antitoneOn {f : ℝ → ℝ} {a₀ b₀ x y : ℝ}
    (hf : DifferentiableOn ℝ f (Set.Icc a₀ b₀))
    (hant : AntitoneOn (fun z ↦ |deriv f z|) (Set.Icc a₀ b₀))
    (ha₀ : a₀ ∈ Set.Icc a₀ b₀) (hx : x ∈ Set.Icc a₀ b₀) (hy : y ∈ Set.Icc a₀ b₀) :
    |dividedDiff₁ f x y| ≤ |deriv f a₀| :=
  abs_dividedDiff₁_le_on_Icc hf (fun _ hz ↦ hant ha₀ hz hz.1) hx hy

/-- Lipschitz bound for `Real.polygamma k` on `[a₀, b₀] ⊆ (0, ∞)`:
`|dividedDiff₁ (Real.polygamma k) x y| ≤ |Real.polygamma (k + 1) a₀|`. -/
theorem abs_dividedDiff₁_polygamma_le (k : ℕ) {a₀ b₀ x y : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀) (hx : x ∈ Set.Icc a₀ b₀) (hy : y ∈ Set.Icc a₀ b₀) :
    |dividedDiff₁ (_root_.Real.polygamma k) x y| ≤ |_root_.Real.polygamma (k + 1) a₀| := by
  have hdiff : DifferentiableOn ℝ (_root_.Real.polygamma k) (Set.Icc a₀ b₀) := fun z hz ↦
    (_root_.Real.differentiableAt_polygamma k fun j ↦ by
      linarith [ha₀.trans_le hz.1, Nat.cast_nonneg (α := ℝ) j]).differentiableWithinAt
  have hant : AntitoneOn (fun z ↦ |deriv (_root_.Real.polygamma k) z|) (Set.Icc a₀ b₀) := by
    have heq : (fun z ↦ |deriv (_root_.Real.polygamma k) z|) =
        fun z ↦ |_root_.Real.polygamma (k + 1) z| := by
      ext z; rw [_root_.Real.polygamma_succ]
    rw [heq]
    exact (antitoneOn_abs_polygamma_Ioi k).mono fun z hz ↦ ha₀.trans_le hz.1
  have hle := abs_dividedDiff₁_le_at_left_of_antitoneOn hdiff hant
    (Set.left_mem_Icc.mpr hab) hx hy
  rw [← _root_.Real.polygamma_succ] at hle
  exact hle

/-- Uniform bound on `|Real.polygamma (k + 1)|` at `dividedDiffIdentricMean a b` and any point
`z ∈ [a₀, b₀]` for `0 < a₀ ≤ b₀`. -/
theorem max_abs_polygamma_dividedDiffIdentricMean_le (k : ℕ) {a₀ b₀ a b z : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ ≤ b₀)
    (ha : a ∈ Set.Icc a₀ b₀) (hb : b ∈ Set.Icc a₀ b₀) (hz : z ∈ Set.Icc a₀ b₀) :
    max |_root_.Real.polygamma (k + 1) (dividedDiffIdentricMean a b)|
      |_root_.Real.polygamma (k + 1) z| ≤ |_root_.Real.polygamma (k + 1) a₀| := by
  have hm : dividedDiffIdentricMean a b ∈ Set.Icc a₀ b₀ :=
    dividedDiffIdentricMean_mem_Icc ha₀ ha.1 ha.2 hb.1 hb.2
  have hant : AntitoneOn (fun t ↦ |_root_.Real.polygamma (k + 1) t|) (Set.Icc a₀ b₀) :=
    (antitoneOn_abs_polygamma_Ioi k).mono fun t ht ↦ ha₀.trans_le ht.1
  have ha₀_mem : a₀ ∈ Set.Icc a₀ b₀ := Set.left_mem_Icc.mpr hab
  exact max_le (hant ha₀_mem hm hm.1) (hant ha₀_mem hz hz.1)

/-! ### Explicit evaluations -/

/-- The first-order divided difference of `z ↦ z ^ 2` at `x, y` is `x + y`. -/
theorem dividedDiff₁_sq (x y : ℝ) : dividedDiff₁ (fun z : ℝ ↦ z ^ 2) x y = x + y := by
  by_cases hxy : x = y
  · subst hxy
    simp [two_mul]
  · rw [dividedDiff₁_of_ne _ hxy, sq_sub_sq, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxy)]

/-- The second-order divided difference of `w ↦ w ^ 3` at `x, y, z` is `x + y + z`. -/
theorem dividedDiff₂_cube (x y z : ℝ) :
    dividedDiff₂ (fun w : ℝ ↦ w ^ 3) x y z = x + y + z := by
  have hd2 : ∀ w : ℝ, iteratedDeriv 2 (fun u : ℝ ↦ u ^ 3) w = 6 * w := fun w ↦ by
    have hd1 : deriv (fun u : ℝ ↦ u ^ 3) = fun u : ℝ ↦ 3 * u ^ 2 := by
      ext u; simp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    simp
    ring
  rw [dividedDiff₂_def]
  have hinner (t : ℝ) :
      ∫ s in (0 : ℝ)..(1 - t),
        iteratedDeriv 2 (fun u : ℝ ↦ u ^ 3) ((1 - s - t) * x + s * y + t * z) =
        3 * (1 - t) ^ 2 * (x + y) + 6 * t * (1 - t) * z := by
    have heq : (fun s : ℝ ↦
        iteratedDeriv 2 (fun u : ℝ ↦ u ^ 3) ((1 - s - t) * x + s * y + t * z)) =
        fun s : ℝ ↦ (6 * (1 - t) * x + 6 * t * z) + (6 * (y - x)) * s := by
      ext s
      rw [hd2]
      ring
    rw [heq, intervalIntegral.integral_add
        (f := fun _ : ℝ ↦ 6 * (1 - t) * x + 6 * t * z)
        (g := fun s : ℝ ↦ (6 * (y - x)) * s)
        intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (1 - t)),
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul (6 * (y - x)) (fun s : ℝ ↦ s), integral_id]
    simp only [sub_zero, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    ring
  rw [intervalIntegral.integral_congr fun t _ ↦ hinner t]
  have houter : (fun t : ℝ ↦ 3 * (1 - t) ^ 2 * (x + y) + 6 * t * (1 - t) * z) =
      fun t : ℝ ↦ (3 * (x + y)) * (1 - t) ^ 2 + (6 * z) * (t - t ^ 2) := by
    ext t; ring
  rw [houter, intervalIntegral.integral_add
      (f := fun t : ℝ ↦ (3 * (x + y)) * (1 - t) ^ 2)
      (g := fun t : ℝ ↦ (6 * z) * (t - t ^ 2))
      ((continuous_const.sub continuous_id).pow 2 |>.const_mul _ |>.intervalIntegrable 0 1)
      ((continuous_id.sub (continuous_id.pow 2)).const_mul _ |>.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul (3 * (x + y)) (fun t : ℝ ↦ (1 - t) ^ 2),
    intervalIntegral.integral_const_mul (6 * z) (fun t : ℝ ↦ t - t ^ 2)]
  have hsq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = (1 / 3 : ℝ) := by
    have hs := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ 2) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_self, sub_zero] at hs
    rw [hs, integral_pow]
    norm_num
  have hquad : ∫ t in (0 : ℝ)..1, (t - t ^ 2) = (1 / 6 : ℝ) := by
    rw [intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t ^ 2)
        (continuous_id.intervalIntegrable 0 1)
        ((continuous_id.pow 2).intervalIntegrable 0 1),
      integral_id, integral_pow]
    norm_num
  rw [hsq, hquad]
  ring

/-- The identric mean of `1` and `1` is `1`. -/
theorem dividedDiffIdentricMean_one_one : dividedDiffIdentricMean 1 1 = 1 :=
  dividedDiffIdentricMean_self 1

/-- The identric mean of `1` and `2` is `Real.exp (-1 + 2 * Real.log 2)`. -/
theorem dividedDiffIdentricMean_one_two : dividedDiffIdentricMean 1 2 =
    _root_.Real.exp (-1 + 2 * _root_.Real.log 2) := by
  rw [dividedDiffIdentricMean_def]
  split_ifs with h_eq
  · norm_num at h_eq
  · simp only [_root_.Real.log_one, mul_zero, sub_zero]
    norm_num

end PaperLib.Real
