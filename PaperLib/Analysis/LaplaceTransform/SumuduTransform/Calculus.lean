module

public import PaperLib.Analysis.LaplaceTransform.SumuduTransform.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sumudu Transform: Operational Derivative Calculus, Cauchy Integrals, and Uniqueness

Develops the operational calculus and uniqueness theory for
`PaperLib.SumuduTransform.sumuduTransform`: first-order and $n$-th order derivative formulas under
exponential-order bounds, the iterated Cauchy integral operator
`PaperLib.SumuduTransform.cauchyIntegral` with its differentiation, Volterra kernel, exponential
growth, and Sumudu operational identities, and Lerch-type uniqueness on $(0, \infty)$ and
$[0, \infty)$.

## Main declarations

- `PaperLib.SumuduTransform.sumuduTransform_deriv`,
  `PaperLib.SumuduTransform.sumuduTransform_deriv_real`,
  `PaperLib.SumuduTransform.tendsto_exp_neg_smul_of_expBound`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_iteratedDeriv`,
  `PaperLib.SumuduTransform.sumuduTransform_iteratedDeriv_of_expBound`,
  `PaperLib.SumuduTransform.inv_pow_smul_sumuduTransform_sub_sum`,
  `PaperLib.SumuduTransform.inv_pow_mul_sumuduTransform_sub_sum`:
  first-order and higher-order operational derivative rules for the Sumudu transform.
- `PaperLib.SumuduTransform.cauchyIntegral`, `PaperLib.SumuduTransform.cauchyIntegral_def`,
  `PaperLib.SumuduTransform.cauchyIntegral_zero`, `PaperLib.SumuduTransform.cauchyIntegral_succ`,
  `PaperLib.SumuduTransform.cauchyIntegral_apply_zero`,
  `PaperLib.SumuduTransform.cauchyIntegral_apply_succ`,
  `PaperLib.SumuduTransform.cauchyIntegral_succ_zero`,
  `PaperLib.SumuduTransform.cauchyIntegral_add`:
  iterated Cauchy integral operator anchored at $0$ and its defining identities.
- `PaperLib.SumuduTransform.continuous_cauchyIntegral`,
  `PaperLib.SumuduTransform.hasDerivAt_cauchyIntegral`,
  `PaperLib.SumuduTransform.deriv_cauchyIntegral`,
  `PaperLib.SumuduTransform.contDiff_cauchyIntegral`,
  `PaperLib.SumuduTransform.iteratedDeriv_cauchyIntegral`,
  `PaperLib.SumuduTransform.iteratedDeriv_cauchyIntegral_zero`,
  `PaperLib.SumuduTransform.iteratedDeriv_cauchyIntegral_self`,
  `PaperLib.SumuduTransform.cauchyIntegral_succ_eq_integral_pow`,
  `PaperLib.SumuduTransform.norm_cauchyIntegral_le_of_expBound`,
  `PaperLib.SumuduTransform.norm_cauchyIntegral_le_exp_of_expBound`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_cauchyIntegral`,
  `PaperLib.SumuduTransform.sumuduTransform_cauchyIntegral`,
  `PaperLib.SumuduTransform.sumuduTransform_cauchyIntegral_real`:
  regularity, Volterra power-kernel representation, exponential bounds, and Sumudu operational rule
  for iterated Cauchy integrals.
- `PaperLib.SumuduTransform.eqOn_Ioi_of_sumuduTransform_eq`,
  `PaperLib.SumuduTransform.eqOn_Ici_of_sumuduTransform_eq`,
  `PaperLib.SumuduTransform.eqOn_Ici_zero_of_sumuduTransform_eq_zero`:
  Lerch-type uniqueness theorems for the Sumudu transform.
- Unnamed `example`s: concrete non-vacuity and boundary-term sharpness witnesses for the derivative
  formula.

## References

- G. K. Watugala, *Sumudu transform: a new integral transform to solve differential equations and
  control engineering problems*, Int. J. Math. Educ. Sci. Technol. 24(1) (1993), 35–43,
  DOI `10.1080/0020739930240105`.
- S. Weerakoon, *Application of Sumudu transform to partial differential equations*, Int. J. Math.
  Educ. Sci. Technol. 25(2) (1994), 277–283, DOI `10.1080/0020739940250214`.
- M. A. Asiru, *Further properties of the Sumudu transform and its applications*, Int. J. Math.
  Educ. Sci. Technol. 33(3) (2002), 441–449, DOI `10.1080/002073902760047940`.
- G. Gripenberg, S. O. Londen, and O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press (1990), DOI `10.1017/cbo9780511662805`.
- G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer (1974), DOI `10.1007/978-3-642-65690-3`.
- W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, Birkhäuser (2011), DOI `10.1007/978-3-0348-0087-7`.
-/

public section

namespace PaperLib.SumuduTransform

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Operational Derivative Rules -/

section DerivativeRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **First-order operational derivative formula** for
`PaperLib.SumuduTransform.sumuduTransform`: for `0 < u`, if `g` is continuous from the right at `0`
on $[0, \infty)$, differentiable on $(0, \infty)$ with derivative `g'`, both `g` and `g'` are Sumudu
integrable at `u`, and $\mathrm{e}^{-x} \bullet g(u x) \to 0$ as $x \to \infty$, then
$(\mathcal{S} g')(u) = u^{-1} \bullet ((\mathcal{S} g)(u) - g(0))$. -/
theorem sumuduTransform_deriv [CompleteSpace E] {g g' : ℝ → E} {u : ℝ} (hu : 0 < u)
    (hcont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hderiv : ∀ x > 0, HasDerivAt g (g' x) x)
    (hg : SumuduIntegrableAt g u) (hg' : SumuduIntegrableAt g' u)
    (htend : Tendsto (fun x : ℝ ↦ Real.exp (-x) • g (u * x)) atTop (𝓝 0)) :
    sumuduTransform g' u = u⁻¹ • (sumuduTransform g u - g 0) := by
  let F : ℝ → E := fun x ↦ Real.exp (-x) • g (u * x)
  let F' : ℝ → E := fun x ↦ -(Real.exp (-x) • g (u * x)) + u • (Real.exp (-x) • g' (u * x))
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    have hexp : ContinuousWithinAt (fun x : ℝ ↦ Real.exp (-x)) (Set.Ici 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    have hmul : ContinuousWithinAt (fun x : ℝ ↦ u * x) (Set.Ici 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    have hcont0 : ContinuousWithinAt g (Set.Ici 0) ((fun x : ℝ ↦ u * x) 0) := by
      simpa only [mul_zero] using hcont
    exact hexp.smul (hcont0.comp hmul fun x (hx : 0 ≤ x) ↦ mul_nonneg hu.le hx)
  have hF_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' x) x := by
    intro x hx
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hmul : HasDerivAt (fun t : ℝ ↦ u * t) u x := by
      simpa using (hasDerivAt_id x).const_mul u
    have hg_comp : HasDerivAt (fun t : ℝ ↦ g (u * t)) (u • g' (u * x)) x :=
      (hderiv (u * x) (mul_pos hu hx)).scomp x hmul
    refine (hexp.smul hg_comp).congr_deriv ?_
    simp only [F', neg_smul]
    rw [smul_comm, add_comm]
  have hg_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) • g (u * x)) (Set.Ioi 0) :=
    (sumuduIntegrableAt_iff g u).1 hg
  have hg'_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) • g' (u * x)) (Set.Ioi 0) :=
    (sumuduIntegrableAt_iff g' u).1 hg'
  have hF'_int : IntegrableOn F' (Set.Ioi 0) := hg_int.neg.add (hg'_int.smul u)
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int htend
  have hint_eval : (∫ x in Set.Ioi 0, F' x) = -sumuduTransform g u + u • sumuduTransform g' u := by
    rw [integral_add (f := fun x ↦ -(Real.exp (-x) • g (u * x)))
      (g := fun x ↦ u • (Real.exp (-x) • g' (u * x))) hg_int.neg (hg'_int.smul u),
      integral_neg, integral_smul, ← sumuduTransform_apply, ← sumuduTransform_apply]
  have hF0 : F 0 = g 0 := by simp [F]
  have hu_smul : u • sumuduTransform g' u = sumuduTransform g u - g 0 := by
    have h1 : -sumuduTransform g u + u • sumuduTransform g' u = -g 0 := by
      rw [← hint_eval, hint, hF0, zero_sub]
    calc
      u • sumuduTransform g' u
        = sumuduTransform g u + (-sumuduTransform g u + u • sumuduTransform g' u) := by abel
      _ = sumuduTransform g u + (-g 0) := by rw [h1]
      _ = sumuduTransform g u - g 0 := (sub_eq_add_neg _ _).symm
  calc
    sumuduTransform g' u = (u⁻¹ * u) • sumuduTransform g' u := by
      rw [inv_mul_cancel₀ hu.ne', one_smul]
    _ = u⁻¹ • (u • sumuduTransform g' u) := by rw [smul_smul]
    _ = u⁻¹ • (sumuduTransform g u - g 0) := by rw [hu_smul]

/-- Scalar `ℝ` specialization of `PaperLib.SumuduTransform.sumuduTransform_deriv`:
$(\mathcal{S} g')(u) = u^{-1} ((\mathcal{S} g)(u) - g(0))$. -/
theorem sumuduTransform_deriv_real {g g' : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hcont : ContinuousWithinAt g (Set.Ici 0) 0)
    (hderiv : ∀ x > 0, HasDerivAt g (g' x) x)
    (hg : SumuduIntegrableAt g u) (hg' : SumuduIntegrableAt g' u)
    (htend : Tendsto (fun x : ℝ ↦ Real.exp (-x) * g (u * x)) atTop (𝓝 0)) :
    sumuduTransform g' u = u⁻¹ * (sumuduTransform g u - g 0) := by
  simpa only [smul_eq_mul] using sumuduTransform_deriv hu hcont hderiv hg hg' htend

/-- Exponential-order growth $\|g(x)\| \le M \mathrm{e}^{c x}$ on $[0, \infty)$ with $c u < 1$
and $u > 0$ implies $\mathrm{e}^{-x} \bullet g(u x) \to 0$ as $x \to \infty$. -/
theorem tendsto_exp_neg_smul_of_expBound {g : ℝ → E} {M c u : ℝ}
    (hbound : ∀ x ≥ 0, ‖g x‖ ≤ M * Real.exp (c * x)) (hu : 0 < u) (hcu : c * u < 1) :
    Tendsto (fun x : ℝ ↦ Real.exp (-x) • g (u * x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrate : -(1 - c * u) < 0 := neg_neg_of_pos (sub_pos.mpr hcu)
  have hexp_tend : Tendsto (fun x : ℝ ↦ M * Real.exp (-(1 - c * u) * x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 - c * u) * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hrate)
    simpa only [mul_zero] using h0.const_mul M
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_tend
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (-x) * ‖g (u * x)‖
      ≤ Real.exp (-x) * (M * Real.exp (c * (u * x))) :=
        mul_le_mul_of_nonneg_left (hbound (u * x) (mul_nonneg hu.le hx)) (Real.exp_pos _).le
    _ = M * (Real.exp (-x) * Real.exp (c * (u * x))) := by ring
    _ = M * Real.exp (-(1 - c * u) * x) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- If $g \in C^n(\mathbb{R}; E)$ and $g^{[n]}$ satisfies an exponential bound
$\|g^{[n]}(x)\| \le M \mathrm{e}^{c x}$ on $[0, \infty)$ with $c u < 1$ and $u > 0$, then
$g^{[n]}$ is Sumudu integrable at $u$. -/
theorem sumuduIntegrableAt_iteratedDeriv {g : ℝ → E} {n : ℕ} {u : ℝ}
    (hg : ContDiff ℝ n g) (hu : 0 < u)
    (hbound : ∃ M c : ℝ, c * u < 1 ∧
      ∀ x ≥ 0, ‖iteratedDeriv n g x‖ ≤ M * Real.exp (c * x)) :
    SumuduIntegrableAt (iteratedDeriv n g) u := by
  obtain ⟨M, c, hcu, hb⟩ := hbound
  exact sumuduIntegrableAt_of_expBound (hg.continuous_iteratedDeriv' n).aestronglyMeasurable
    (fun x hx ↦ hb x hx.le) hu hcu

/-- **Higher-order operational derivative formula** for
`PaperLib.SumuduTransform.sumuduTransform`: for $g \in C^n(\mathbb{R}; E)$ and $u > 0$ such that
every $g^{[k]}$ ($k \le n$) satisfies an exponential bound
$\|g^{[k]}(x)\| \le M_k \mathrm{e}^{c_k x}$ on $[0, \infty)$ with $c_k u < 1$,
$(\mathcal{S} g^{[n]})(u) = u^{-n} \bullet \bigl((\mathcal{S} g)(u) -
\sum_{k=0}^{n-1} u^k \bullet g^{[k]}(0)\bigr)$. -/
theorem sumuduTransform_iteratedDeriv_of_expBound [CompleteSpace E] {g : ℝ → E} {n : ℕ} {u : ℝ}
    (hg : ContDiff ℝ n g) (hu : 0 < u)
    (hbound : ∀ k ≤ n, ∃ M c : ℝ, c * u < 1 ∧
      ∀ x ≥ 0, ‖iteratedDeriv k g x‖ ≤ M * Real.exp (c * x)) :
    sumuduTransform (iteratedDeriv n g) u =
      (u ^ n)⁻¹ • (sumuduTransform g u - ∑ k ∈ Finset.range n, u ^ k • iteratedDeriv k g 0) := by
  induction n with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ n ih =>
    have hg_n : ContDiff ℝ n g := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have ih_n := ih hg_n fun k hk ↦ hbound k (hk.trans (Nat.le_succ n))
    have hcont_n : ContinuousWithinAt (iteratedDeriv n g) (Set.Ici 0) 0 :=
      (hg_n.continuous_iteratedDeriv' n).continuousAt.continuousWithinAt
    have hderiv_n : ∀ x > 0, HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n + 1) g x) x := by
      intro x _
      rw [iteratedDeriv_succ]
      exact (hg.differentiable_iteratedDeriv' n x).hasDerivAt
    have hint_n : SumuduIntegrableAt (iteratedDeriv n g) u :=
      sumuduIntegrableAt_iteratedDeriv hg_n hu (hbound n (Nat.le_succ n))
    have hint_succ : SumuduIntegrableAt (iteratedDeriv (n + 1) g) u :=
      sumuduIntegrableAt_iteratedDeriv hg hu (hbound (n + 1) le_rfl)
    obtain ⟨M, c, hcu, hb⟩ := hbound n (Nat.le_succ n)
    have htend_n : Tendsto (fun x : ℝ ↦ Real.exp (-x) • iteratedDeriv n g (u * x)) atTop (𝓝 0) :=
      tendsto_exp_neg_smul_of_expBound hb hu hcu
    rw [sumuduTransform_deriv hu hcont_n hderiv_n hint_n hint_succ htend_n, ih_n]
    have hun : u ^ n ≠ 0 := pow_ne_zero n hu.ne'
    have hsub : (u ^ n)⁻¹ • (sumuduTransform g u -
        ∑ k ∈ Finset.range n, u ^ k • iteratedDeriv k g 0) - iteratedDeriv n g 0 =
        (u ^ n)⁻¹ • (sumuduTransform g u -
          ∑ k ∈ Finset.range (n + 1), u ^ k • iteratedDeriv k g 0) := by
      rw [Finset.sum_range_succ, ← sub_sub]
      nth_rw 2 [smul_sub]
      rw [smul_smul, inv_mul_cancel₀ hun, one_smul]
    rw [hsub, smul_smul, pow_succ', mul_inv]

/-- Expanded higher-order operational derivative identity for
`PaperLib.SumuduTransform.sumuduTransform`:
$u^{-n} \bullet (\mathcal{S} g)(u) - \sum_{k=0}^{n-1} u^{-(n-k)} \bullet g^{[k]}(0) =
(\mathcal{S} g^{[n]})(u)$. -/
theorem inv_pow_smul_sumuduTransform_sub_sum [CompleteSpace E] {g : ℝ → E} {n : ℕ} {u : ℝ}
    (hg : ContDiff ℝ n g) (hu : 0 < u)
    (hbound : ∀ k ≤ n, ∃ M c : ℝ, c * u < 1 ∧
      ∀ x ≥ 0, ‖iteratedDeriv k g x‖ ≤ M * Real.exp (c * x)) :
    (u ^ n)⁻¹ • sumuduTransform g u -
        ∑ k ∈ Finset.range n, (u ^ (n - k))⁻¹ • iteratedDeriv k g 0 =
      sumuduTransform (iteratedDeriv n g) u := by
  rw [sumuduTransform_iteratedDeriv_of_expBound hg hu hbound, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_range.mp hk).le
  rw [smul_smul]
  congr 1
  have huk : u ^ k ≠ 0 := pow_ne_zero k hu.ne'
  symm
  calc
    (u ^ n)⁻¹ * u ^ k
      = (u ^ (n - k) * u ^ k)⁻¹ * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
    _ = (u ^ (n - k))⁻¹ * ((u ^ k)⁻¹ * u ^ k) := by rw [mul_inv, mul_assoc]
    _ = (u ^ (n - k))⁻¹ := by rw [inv_mul_cancel₀ huk, mul_one]

/-- Scalar `ℝ` specialization of `PaperLib.SumuduTransform.inv_pow_smul_sumuduTransform_sub_sum`:
$u^{-n} (\mathcal{S} g)(u) - \sum_{k=0}^{n-1} u^{-(n-k)} g^{[k]}(0) = (\mathcal{S} g^{[n]})(u)$. -/
theorem inv_pow_mul_sumuduTransform_sub_sum {g : ℝ → ℝ} {n : ℕ} {u : ℝ}
    (hg : ContDiff ℝ n g) (hu : 0 < u)
    (hbound : ∀ k ≤ n, ∃ M c : ℝ, c * u < 1 ∧
      ∀ x ≥ 0, ‖iteratedDeriv k g x‖ ≤ M * Real.exp (c * x)) :
    (u ^ n)⁻¹ * sumuduTransform g u -
        ∑ k ∈ Finset.range n, (u ^ (n - k))⁻¹ * iteratedDeriv k g 0 =
      sumuduTransform (iteratedDeriv n g) u := by
  simpa only [smul_eq_mul] using inv_pow_smul_sumuduTransform_sub_sum hg hu hbound

end DerivativeRules

/-! ### 2. Iterated Cauchy Integral Operator -/

section CauchyIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $n$-fold iterated Cauchy integral operator $(\mathcal{J}^n h)(x)$ anchored at $0$,
defined recursively by $(\mathcal{J}^0 h)(x) = h(x)$ and
$(\mathcal{J}^{n+1} h)(x) = \int_0^x (\mathcal{J}^n h)(t)\,\mathrm{d}t$. -/
noncomputable def cauchyIntegral : ℕ → (ℝ → E) → (ℝ → E)
  | 0, h => h
  | n + 1, h => fun x ↦ ∫ t in (0 : ℝ)..x, cauchyIntegral n h t

/-- Definitional unfolding of `PaperLib.SumuduTransform.cauchyIntegral` via `Nat.rec`. -/
theorem cauchyIntegral_def :
    (cauchyIntegral : ℕ → (ℝ → E) → (ℝ → E)) =
      Nat.rec (fun h ↦ h) (fun _ ih h x ↦ ∫ t in (0 : ℝ)..x, ih h t) := by
  ext n h x
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp [cauchyIntegral, ih]

/-- Zero-fold iterated Cauchy integral is the identity operator. -/
@[simp, grind =]
theorem cauchyIntegral_zero (h : ℝ → E) : cauchyIntegral 0 h = h := by
  simp [cauchyIntegral]

/-- Successor step of `PaperLib.SumuduTransform.cauchyIntegral` as a function. -/
theorem cauchyIntegral_succ (n : ℕ) (h : ℝ → E) :
    cauchyIntegral (n + 1) h = fun x ↦ ∫ t in (0 : ℝ)..x, cauchyIntegral n h t := by
  simp [cauchyIntegral]

/-- Pointwise evaluation of `PaperLib.SumuduTransform.cauchyIntegral` at order `0`. -/
theorem cauchyIntegral_apply_zero (h : ℝ → E) (x : ℝ) : cauchyIntegral 0 h x = h x := by
  simp [cauchyIntegral]

/-- Pointwise evaluation of `PaperLib.SumuduTransform.cauchyIntegral` at successor order `n + 1`. -/
theorem cauchyIntegral_apply_succ (n : ℕ) (h : ℝ → E) (x : ℝ) :
    cauchyIntegral (n + 1) h x = ∫ t in (0 : ℝ)..x, cauchyIntegral n h t := by
  simp [cauchyIntegral]

/-- Every positive-order iterated Cauchy integral vanishes at $0$:
$(\mathcal{J}^{n+1} h)(0) = 0$. -/
@[simp, grind =]
theorem cauchyIntegral_succ_zero (n : ℕ) (h : ℝ → E) : cauchyIntegral (n + 1) h 0 = 0 := by
  rw [cauchyIntegral_apply_succ, intervalIntegral.integral_same]

/-- Composition law for iterated Cauchy integrals:
$\mathcal{J}^{m + n} h = \mathcal{J}^m(\mathcal{J}^n h)$. -/
theorem cauchyIntegral_add (m n : ℕ) (h : ℝ → E) :
    cauchyIntegral (m + n) h = cauchyIntegral m (cauchyIntegral n h) := by
  induction m with
  | zero => rw [zero_add, cauchyIntegral_zero]
  | succ m ih =>
    rw [Nat.succ_add, cauchyIntegral_succ, ih, ← cauchyIntegral_succ]

variable [CompleteSpace E]

/-- Continuity of `PaperLib.SumuduTransform.cauchyIntegral n h` for any continuous function
`h : ℝ → E`. -/
theorem continuous_cauchyIntegral {h : ℝ → E} (hh : Continuous h) (n : ℕ) :
    Continuous (cauchyIntegral n h) := by
  induction n with
  | zero => simpa only [cauchyIntegral_zero] using hh
  | succ n ih =>
    rw [cauchyIntegral_succ]
    exact (intervalIntegral.differentiable_integral_of_continuous ih).continuous

/-- Fundamental theorem of calculus for `PaperLib.SumuduTransform.cauchyIntegral`:
$(\mathcal{J}^{n+1} h)'(x) = (\mathcal{J}^n h)(x)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_cauchyIntegral {h : ℝ → E} (hh : Continuous h) (n : ℕ) (x : ℝ) :
    HasDerivAt (cauchyIntegral (n + 1) h) (cauchyIntegral n h x) x := by
  have hc : Continuous (cauchyIntegral n h) := continuous_cauchyIntegral hh n
  rw [cauchyIntegral_succ]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Derivative function identity for `PaperLib.SumuduTransform.cauchyIntegral`:
$\mathrm{deriv}(\mathcal{J}^{n+1} h) = \mathcal{J}^n h$. -/
theorem deriv_cauchyIntegral {h : ℝ → E} (hh : Continuous h) (n : ℕ) :
    deriv (cauchyIntegral (n + 1) h) = cauchyIntegral n h := by
  ext x
  exact (hasDerivAt_cauchyIntegral hh n x).deriv

/-- Higher-order smoothness of `PaperLib.SumuduTransform.cauchyIntegral`: for continuous `h`,
$\mathcal{J}^n h \in C^n(\mathbb{R}; E)$. -/
theorem contDiff_cauchyIntegral {h : ℝ → E} (hh : Continuous h) (n : ℕ) :
    ContDiff ℝ n (cauchyIntegral n h) := by
  induction n with
  | zero =>
    rw [cauchyIntegral_zero, Nat.cast_zero, contDiff_zero]
    exact hh
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_cauchyIntegral hh n x).differentiableAt, by simp, ?_⟩
    rw [deriv_cauchyIntegral hh n]
    exact ih

/-- Iterated derivative of `PaperLib.SumuduTransform.cauchyIntegral`: for `k ≤ n` and continuous
`h`, $(\mathcal{J}^n h)^{[k]} = \mathcal{J}^{n - k} h$. -/
theorem iteratedDeriv_cauchyIntegral {h : ℝ → E} (hh : Continuous h) {k n : ℕ} (hkn : k ≤ n) :
    iteratedDeriv k (cauchyIntegral n h) = cauchyIntegral (n - k) h := by
  induction k generalizing n with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      rw [iteratedDeriv_succ', deriv_cauchyIntegral hh m,
        ih (Nat.succ_le_succ_iff.mp hkn), Nat.succ_sub_succ]

/-- Vanishing of lower-order derivatives at $0$ for `PaperLib.SumuduTransform.cauchyIntegral`: for
`k < n` and continuous `h`, $(\mathcal{J}^n h)^{[k]}(0) = 0$. -/
theorem iteratedDeriv_cauchyIntegral_zero {h : ℝ → E} (hh : Continuous h) {k n : ℕ}
    (hkn : k < n) :
    iteratedDeriv k (cauchyIntegral n h) 0 = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hkn
  have hsub : n - k = m + 1 := by omega
  rw [iteratedDeriv_cauchyIntegral hh hkn.le, hsub, cauchyIntegral_succ_zero]

/-- $n$-th derivative of the $n$-fold Cauchy integral recovers `h`:
$(\mathcal{J}^n h)^{[n]} = h$. -/
theorem iteratedDeriv_cauchyIntegral_self {h : ℝ → E} (hh : Continuous h) (n : ℕ) :
    iteratedDeriv n (cauchyIntegral n h) = h := by
  rw [iteratedDeriv_cauchyIntegral hh le_rfl, Nat.sub_self, cauchyIntegral_zero]

/-- **Cauchy–Volterra power-kernel formula**: for continuous `h : ℝ → E`,
$(\mathcal{J}^{n+1} h)(x) = \int_0^x \frac{(x - t)^n}{n!} \bullet h(t)\,\mathrm{d}t$. -/
theorem cauchyIntegral_succ_eq_integral_pow {h : ℝ → E} (hh : Continuous h) (n : ℕ) (x : ℝ) :
    cauchyIntegral (n + 1) h x =
      ∫ t in (0 : ℝ)..x, ((x - t) ^ n / (n.factorial : ℝ)) • h t := by
  induction n generalizing h with
  | zero =>
    simp [cauchyIntegral_apply_succ]
  | succ n ih =>
    have hc1 : Continuous (cauchyIntegral 1 h) := continuous_cauchyIntegral hh 1
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, cauchyIntegral_add (n + 1) 1 h, ih hc1]
    let u : ℝ → ℝ := fun t ↦ -((x - t) ^ (n + 1) / ((n + 1).factorial : ℝ))
    let u' : ℝ → ℝ := fun t ↦ (x - t) ^ n / (n.factorial : ℝ)
    have hu_deriv : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt u (u' t) t := by
      intro t _
      have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (0 - 1) t :=
        (hasDerivAt_const t x).sub (hasDerivAt_id t)
      have hpow : HasDerivAt (fun s : ℝ ↦ -((x - s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
          (-(((n + 1 : ℕ) : ℝ) * (x - t) ^ n * (0 - 1) / ((n + 1).factorial : ℝ))) t :=
        ((hsub.pow (n + 1)).div_const ((n + 1).factorial : ℝ)).neg
      refine hpow.congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac]
      simp only [u']
      field_simp [hn1, hnf]
      ring
    have hv_deriv : ∀ t ∈ [[(0 : ℝ), x]], HasDerivAt (cauchyIntegral 1 h) (h t) t := by
      intro t _
      simpa only [cauchyIntegral_zero] using hasDerivAt_cauchyIntegral hh 0 t
    have hu'_int : IntervalIntegrable u' volume 0 x :=
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
    have hv'_int : IntervalIntegrable h volume 0 x := hh.intervalIntegrable 0 x
    have hibp := intervalIntegral.integral_smul_deriv_eq_deriv_smul
      hu_deriv hv_deriv hu'_int hv'_int
    have hux : u x = 0 := by
      simp [u, zero_pow (Nat.succ_ne_zero n)]
    have hv0 : cauchyIntegral 1 h 0 = 0 := cauchyIntegral_succ_zero 0 h
    rw [hux, hv0, zero_smul, smul_zero, sub_self, zero_sub] at hibp
    have hneg : (∫ t in (0 : ℝ)..x, u' t • cauchyIntegral 1 h t) =
        ∫ t in (0 : ℝ)..x, ((x - t) ^ (n + 1) / ((n + 1).factorial : ℝ)) • h t := by
      rw [← neg_eq_iff_eq_neg.mpr hibp, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [u]
    exact hneg

/-- Quantitative polynomial-exponential growth bound for
`PaperLib.SumuduTransform.cauchyIntegral`: if `h` is continuous and
$\|h(x)\| \le M \mathrm{e}^{c x}$ on $[0, \infty)$ with $M \ge 0$ and $c \ge 0$, then
$\|(\mathcal{J}^n h)(x)\| \le M \frac{x^n}{n!} \mathrm{e}^{c x}$ for all $x \ge 0$. -/
theorem norm_cauchyIntegral_le_of_expBound {h : ℝ → E} (hh : Continuous h) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hbound : ∀ x ≥ 0, ‖h x‖ ≤ M * Real.exp (c * x))
    (n : ℕ) :
    ∀ x ≥ 0, ‖cauchyIntegral n h x‖ ≤ M * (x ^ n / (n.factorial : ℝ)) * Real.exp (c * x) := by
  induction n with
  | zero =>
    intro x hx
    simpa [cauchyIntegral_zero] using hbound x hx
  | succ n ih =>
    intro x hx
    rw [cauchyIntegral_apply_succ]
    refine (intervalIntegral.norm_integral_le_integral_norm hx).trans ?_
    have hg1 : IntervalIntegrable (fun t : ℝ ↦ ‖cauchyIntegral n h t‖) volume 0 x :=
      (continuous_cauchyIntegral hh n).norm.intervalIntegrable 0 x
    have hg2 : IntervalIntegrable
        (fun t : ℝ ↦ (M * Real.exp (c * x)) * (t ^ n / (n.factorial : ℝ))) volume 0 x :=
      Continuous.intervalIntegrable (by fun_prop) 0 x
    have hmono : ∫ t in (0 : ℝ)..x, ‖cauchyIntegral n h t‖ ≤
        ∫ t in (0 : ℝ)..x, (M * Real.exp (c * x)) * (t ^ n / (n.factorial : ℝ)) := by
      refine intervalIntegral.integral_mono_on hx hg1 hg2 fun t ht ↦ ?_
      have hexp : Real.exp (c * t) ≤ Real.exp (c * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)
      have hnonneg : 0 ≤ M * (t ^ n / (n.factorial : ℝ)) := by positivity [ht.1]
      calc
        ‖cauchyIntegral n h t‖
          ≤ M * (t ^ n / (n.factorial : ℝ)) * Real.exp (c * t) := ih t ht.1
        _ ≤ M * (t ^ n / (n.factorial : ℝ)) * Real.exp (c * x) :=
            mul_le_mul_of_nonneg_left hexp hnonneg
        _ = (M * Real.exp (c * x)) * (t ^ n / (n.factorial : ℝ)) := by ring
    refine hmono.trans_eq ?_
    have hinv : ((n : ℝ) + 1)⁻¹ * (n.factorial : ℝ)⁻¹ = ((n + 1).factorial : ℝ)⁻¹ := by
      rw [← mul_inv]
      congr 1
      norm_cast
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, div_eq_mul_inv (x ^ (n + 1))]
    calc
      M * Real.exp (c * x) * (x ^ (n + 1) * ((n : ℝ) + 1)⁻¹ * (n.factorial : ℝ)⁻¹)
        = M * Real.exp (c * x) * (x ^ (n + 1) * (((n : ℝ) + 1)⁻¹ * (n.factorial : ℝ)⁻¹)) := by
          ring
      _ = M * Real.exp (c * x) * (x ^ (n + 1) * ((n + 1).factorial : ℝ)⁻¹) := by rw [hinv]
      _ = M * (x ^ (n + 1) * ((n + 1).factorial : ℝ)⁻¹) * Real.exp (c * x) := by ring

/-- Pure exponential growth bound for `PaperLib.SumuduTransform.cauchyIntegral`:
under $\|h(x)\| \le M \mathrm{e}^{c x}$ on $[0, \infty)$ with $M \ge 0$ and $c \ge 0$,
$\|(\mathcal{J}^n h)(x)\| \le M \mathrm{e}^{(c + 1) x}$ for all $x \ge 0$. -/
theorem norm_cauchyIntegral_le_exp_of_expBound {h : ℝ → E} (hh : Continuous h) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hbound : ∀ x ≥ 0, ‖h x‖ ≤ M * Real.exp (c * x))
    (n : ℕ) :
    ∀ x ≥ 0, ‖cauchyIntegral n h x‖ ≤ M * Real.exp ((c + 1) * x) := by
  intro x hx
  calc
    ‖cauchyIntegral n h x‖
      ≤ M * (x ^ n / (n.factorial : ℝ)) * Real.exp (c * x) :=
        norm_cauchyIntegral_le_of_expBound hh hM hc hbound n x hx
    _ ≤ M * Real.exp x * Real.exp (c * x) := by
        gcongr
        exact Real.pow_div_factorial_le_exp x hx n
    _ = M * Real.exp ((c + 1) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- Exponential-order admissibility of `PaperLib.SumuduTransform.cauchyIntegral n h` for
$u > 0$ with $(c + 1) u < 1$. -/
theorem sumuduIntegrableAt_cauchyIntegral {h : ℝ → E} (hh : Continuous h) {M c : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hbound : ∀ x ≥ 0, ‖h x‖ ≤ M * Real.exp (c * x))
    (n : ℕ) {u : ℝ} (hu : 0 < u) (hcu : (c + 1) * u < 1) :
    SumuduIntegrableAt (cauchyIntegral n h) u :=
  sumuduIntegrableAt_of_expBound (continuous_cauchyIntegral hh n).aestronglyMeasurable
    (fun x hx ↦ norm_cauchyIntegral_le_exp_of_expBound hh hM hc hbound n x hx.le) hu hcu

/-- **Operational rule for iterated Cauchy integrals**: for continuous `h : ℝ → E` satisfying
$\|h(x)\| \le M \mathrm{e}^{c x}$ on $[0, \infty)$ ($M \ge 0$, $c \ge 0$) and $u > 0$ with
$(c + 1) u < 1$, $(\mathcal{S}[\mathcal{J}^n h])(u) = u^n \bullet (\mathcal{S} h)(u)$. -/
theorem sumuduTransform_cauchyIntegral {h : ℝ → E} (hh : Continuous h)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hbound : ∀ x ≥ 0, ‖h x‖ ≤ M * Real.exp (c * x))
    (n : ℕ) {u : ℝ} (hu : 0 < u) (hcu : (c + 1) * u < 1) :
    sumuduTransform (cauchyIntegral n h) u = u ^ n • sumuduTransform h u := by
  have hcd : ContDiff ℝ n (cauchyIntegral n h) := contDiff_cauchyIntegral hh n
  have hkb : ∀ k ≤ n, ∃ M' c' : ℝ, c' * u < 1 ∧
      ∀ x ≥ 0, ‖iteratedDeriv k (cauchyIntegral n h) x‖ ≤ M' * Real.exp (c' * x) := by
    intro k hk
    refine ⟨M, c + 1, hcu, fun x hx ↦ ?_⟩
    rw [iteratedDeriv_cauchyIntegral hh hk]
    exact norm_cauchyIntegral_le_exp_of_expBound hh hM hc hbound (n - k) x hx
  have hderiv := sumuduTransform_iteratedDeriv_of_expBound hcd hu hkb
  rw [iteratedDeriv_cauchyIntegral_self hh n] at hderiv
  have hsum : (∑ k ∈ Finset.range n, u ^ k • iteratedDeriv k (cauchyIntegral n h) 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [iteratedDeriv_cauchyIntegral_zero hh (Finset.mem_range.mp hk), smul_zero]
  rw [hsum, sub_zero] at hderiv
  have hun : u ^ n ≠ 0 := pow_ne_zero n hu.ne'
  calc
    sumuduTransform (cauchyIntegral n h) u
      = (u ^ n * (u ^ n)⁻¹) • sumuduTransform (cauchyIntegral n h) u := by
        rw [mul_inv_cancel₀ hun, one_smul]
    _ = u ^ n • ((u ^ n)⁻¹ • sumuduTransform (cauchyIntegral n h) u) := by rw [smul_smul]
    _ = u ^ n • sumuduTransform h u := by rw [← hderiv]

/-- Scalar `ℝ` specialization of `PaperLib.SumuduTransform.sumuduTransform_cauchyIntegral`:
$(\mathcal{S}[\mathcal{J}^n h])(u) = u^n (\mathcal{S} h)(u)$. -/
theorem sumuduTransform_cauchyIntegral_real {h : ℝ → ℝ} (hh : Continuous h)
    {M c : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hbound : ∀ x ≥ 0, ‖h x‖ ≤ M * Real.exp (c * x))
    (n : ℕ) {u : ℝ} (hu : 0 < u) (hcu : (c + 1) * u < 1) :
    sumuduTransform (cauchyIntegral n h) u = u ^ n * sumuduTransform h u := by
  simpa only [smul_eq_mul] using sumuduTransform_cauchyIntegral hh hM hc hbound n hu hcu

end CauchyIntegral

/-! ### 3. Lerch-Type Uniqueness and Concrete Witnesses -/

section UniquenessAndWitnesses

/-- **Lerch-type uniqueness on $(0, \infty)$** for `PaperLib.SumuduTransform.sumuduTransform`: if
`f, g : ℝ → ℝ` are continuous on $(0, \infty)$, Sumudu integrable at $u_0 > 0$, and satisfy
$(\mathcal{S} f)(u) = (\mathcal{S} g)(u)$ for all $u \in (0, u_0]$, then $f(x) = g(x)$ for all
$x > 0$. -/
theorem eqOn_Ioi_of_sumuduTransform_eq {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hg_cont : ContinuousOn g (Set.Ioi 0))
    {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hf_int : SumuduIntegrableAt f u₀) (hg_int : SumuduIntegrableAt g u₀)
    (hsum : ∀ u ∈ Set.Ioc 0 u₀, sumuduTransform f u = sumuduTransform g u) :
    Set.EqOn f g (Set.Ioi 0) := by
  have hf_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u₀⁻¹ * t)) * f t) (Set.Ioi 0) := by
    simpa only [smul_eq_mul] using (sumuduIntegrableAt_iff_laplace f hu₀).1 hf_int
  have hg_lap : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u₀⁻¹ * t)) * g t) (Set.Ioi 0) := by
    simpa only [smul_eq_mul] using (sumuduIntegrableAt_iff_laplace g hu₀).1 hg_int
  refine eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_lap hg_lap fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr hu₀) hs
  have hsinv_mem : s⁻¹ ∈ Set.Ioc 0 u₀ := ⟨inv_pos.mpr hs_pos, inv_le_of_inv_le₀ hu₀ hs⟩
  have hf_eq : (∫ t in Set.Ioi 0, Real.exp (-(s * t)) * f t) = s⁻¹ * sumuduTransform f s⁻¹ := by
    simpa only [smul_eq_mul] using laplace_eq_inv_smul_sumuduTransform f hs_pos
  have hg_eq : (∫ t in Set.Ioi 0, Real.exp (-(s * t)) * g t) = s⁻¹ * sumuduTransform g s⁻¹ := by
    simpa only [smul_eq_mul] using laplace_eq_inv_smul_sumuduTransform g hs_pos
  rw [hf_eq, hg_eq, hsum s⁻¹ hsinv_mem]

/-- **Lerch-type uniqueness on $[0, \infty)$** for `PaperLib.SumuduTransform.sumuduTransform`: if
`f, g : ℝ → ℝ` are continuous on $[0, \infty)$, Sumudu integrable at $u_0 > 0$, and satisfy
$(\mathcal{S} f)(u) = (\mathcal{S} g)(u)$ for all $u \in (0, u_0]$, then $f(x) = g(x)$ for all
$x \ge 0$. -/
theorem eqOn_Ici_of_sumuduTransform_eq {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hg_cont : ContinuousOn g (Set.Ici 0))
    {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hf_int : SumuduIntegrableAt f u₀) (hg_int : SumuduIntegrableAt g u₀)
    (hsum : ∀ u ∈ Set.Ioc 0 u₀, sumuduTransform f u = sumuduTransform g u) :
    Set.EqOn f g (Set.Ici 0) := by
  have hIoi : Set.EqOn f g (Set.Ioi 0) :=
    eqOn_Ioi_of_sumuduTransform_eq (hf_cont.mono Set.Ioi_subset_Ici_self)
      (hg_cont.mono Set.Ioi_subset_Ici_self) hu₀ hf_int hg_int hsum
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      (hf_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hg0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      (hg_cont 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hev : f =ᶠ[𝓝[>] 0] g :=
      eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hIoi ht
    exact tendsto_nhds_unique_of_eventuallyEq hf0 hg0 hev
  · exact hIoi hx_pos

/-- **Zero-transform uniqueness on $[0, \infty)$**: if `f : ℝ → ℝ` is continuous on $[0, \infty)$,
Sumudu integrable at $u_0 > 0$, and $(\mathcal{S} f)(u) = 0$ for all $u \in (0, u_0]$, then
$f(x) = 0$ for all $x \ge 0$. -/
theorem eqOn_Ici_zero_of_sumuduTransform_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hf_int : SumuduIntegrableAt f u₀)
    (hsum : ∀ u ∈ Set.Ioc 0 u₀, sumuduTransform f u = 0) :
    Set.EqOn f 0 (Set.Ici 0) :=
  eqOn_Ici_of_sumuduTransform_eq hf_cont continuousOn_const hu₀ hf_int
    (sumuduIntegrableAt_zero u₀) fun u hu ↦ by rw [hsum u hu, sumuduTransform_zero]

-- Concrete non-vacuity witness for `PaperLib.SumuduTransform.sumuduTransform_deriv_real` on
-- `g x = Real.exp (2 * x)` at `u = 1 / 4`: `sumuduTransform g (1 / 4) = 2` and
-- `sumuduTransform g' (1 / 4) = 4 * (2 - 1) = 4`.
example :
    let g : ℝ → ℝ := fun x ↦ Real.exp (2 * x)
    let g' : ℝ → ℝ := fun x ↦ 2 * Real.exp (2 * x)
    sumuduTransform g (1 / 4) = 2 ∧
      sumuduTransform g' (1 / 4) = (1 / 4 : ℝ)⁻¹ * (sumuduTransform g (1 / 4) - g 0) ∧
      sumuduTransform g' (1 / 4) = 4 := by
  intro g g'
  have hg_val : sumuduTransform g (1 / 4) = 2 := by
    rw [sumuduTransform_exp (by norm_num) (by norm_num)]
    norm_num
  have hderiv_eq : sumuduTransform g' (1 / 4) =
      (1 / 4 : ℝ)⁻¹ * (sumuduTransform g (1 / 4) - g 0) := by
    refine sumuduTransform_deriv_real (by norm_num) (Continuous.continuousWithinAt (by fun_prop))
      (fun x _ ↦ ?_) (sumuduIntegrableAt_exp (by norm_num) (by norm_num))
      ((sumuduIntegrableAt_exp (by norm_num) (by norm_num)).const_mul 2) ?_
    · simpa [g, g', mul_comm] using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp
    · exact tendsto_exp_neg_smul_of_expBound (M := 1) (c := 2)
        (fun x _ ↦ by simp [g]) (by norm_num) (by norm_num)
  have hg'_val : sumuduTransform g' (1 / 4) = 4 := by
    rw [hderiv_eq, hg_val]
    simp only [g, mul_zero, Real.exp_zero]
    norm_num
  exact ⟨hg_val, hderiv_eq, hg'_val⟩

-- Sharpness witness showing that the initial-value boundary term `g 0` is essential in
-- `PaperLib.SumuduTransform.sumuduTransform_deriv`: for `g x = Real.exp x` and `u = 1 / 2`, all
-- derivative hypotheses hold with `g 0 = 1 ≠ 0`, and omitting `- g 0` gives `4 ≠ 2`.
example :
    let g : ℝ → ℝ := fun x ↦ Real.exp x
    g 0 ≠ 0 ∧
      sumuduTransform g (1 / 2) = (1 / 2 : ℝ)⁻¹ * (sumuduTransform g (1 / 2) - g 0) ∧
      sumuduTransform g (1 / 2) ≠ (1 / 2 : ℝ)⁻¹ * sumuduTransform g (1 / 2) := by
  intro g
  have hg_int : SumuduIntegrableAt g (1 / 2) := by
    simpa [g] using sumuduIntegrableAt_exp (lam := 1) (u := 1 / 2) (by norm_num) (by norm_num)
  have hg_val : sumuduTransform g (1 / 2) = 2 := by
    have h := sumuduTransform_exp (lam := 1) (u := 1 / 2) (by norm_num) (by norm_num)
    simp only [one_mul] at h
    rw [h]
    norm_num
  have hderiv_eq : sumuduTransform g (1 / 2) =
      (1 / 2 : ℝ)⁻¹ * (sumuduTransform g (1 / 2) - g 0) :=
    sumuduTransform_deriv_real (by norm_num) (Continuous.continuousWithinAt (by fun_prop))
      (fun x _ ↦ Real.hasDerivAt_exp x) hg_int hg_int
      (tendsto_exp_neg_smul_of_expBound (M := 1) (c := 1)
        (fun x _ ↦ by simp [g]) (by norm_num) (by norm_num))
  refine ⟨by simp [g], hderiv_eq, ?_⟩
  rw [hg_val]
  norm_num

end UniquenessAndWitnesses

end PaperLib.SumuduTransform
