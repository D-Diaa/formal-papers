module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal and Analytic Lagrange–Bürmann Inversion

This module extends formal Lagrange inversion
(`PaperLib.Combinatorics.Analytic.LagrangeInversion`) with:

1. **Formal Lagrange–Bürmann second form** over any commutative `ℚ`-algebra `R`: for
   `φ ∈ R⟦X⟧` with unit constant term and `T = PowerSeries.lagrangeSeries φ hφ`, the
   denominator `D = 1 - X * (d⁄dX φ).subst T` is a unit in `R⟦X⟧`, satisfies
   `D * d⁄dX T = φ.subst T`, and for every `f ∈ R⟦X⟧` and `n : ℕ`,
   `[X^n] (f.subst T * d⁄dX T) = [X^n] (f * φ ^ (n + 1))` and
   `[X^n] (f.subst T / D) = [X^n] (f * φ ^ n)`.
2. **Analytic complex Lagrange–Bürmann inversion** (first and second forms): for complex
   analytic functions `f, φ` at `0` with `φ 0 ≠ 0`, the local analytic solution `x(y)` of
   `x = y * φ(x)` with `x(0) = 0` yields convergent expansions for `f(x(y)) - f(0)` and
   `f(x(y)) / (1 - y * φ'(x(y)))` on a small open disk around `0`, together with the
   corresponding pointwise formulation in `x` with `y = x / φ(x)`.
3. **Weighted termwise integration of scalar complex power series**: for a function `g` with
   a convergent scalar power series `∑ a_n z^n` on `Metric.ball 0 R`, termwise integration of
   `t^m * g(t)` on `[0, x]` (`|x| < R`) produces the series `∑ a_n x^n / (n + m + 1)`.
4. **Concrete witnesses** for both formal and analytic forms, proved purely under standard
   Lean axioms.
-/

public section

open scoped PowerSeries Topology

/-! ### Part 1: Formal Lagrange–Bürmann Second Form -/

namespace PowerSeries

section FormalLagrangeBurmann

variable {R : Type*} [CommRing R]

/-- The formal Jacobian denominator `1 - X * (d⁄dX φ).subst (lagrangeSeries φ hφ)` arising in
the second form of the Lagrange–Bürmann inversion formula. -/
noncomputable def lagrangeDerivDenom (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) : R⟦X⟧ :=
  1 - X * (d⁄dX φ).subst (lagrangeSeries φ hφ)

/-- Unfolding formula for `lagrangeDerivDenom`. -/
theorem lagrangeDerivDenom_def (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    lagrangeDerivDenom φ hφ = 1 - X * (d⁄dX φ).subst (lagrangeSeries φ hφ) := by
  rfl

/-- The constant term of `lagrangeDerivDenom φ hφ` is `1`. -/
@[simp]
theorem constantCoeff_lagrangeDerivDenom (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    constantCoeff (lagrangeDerivDenom φ hφ) = 1 := by
  simp [lagrangeDerivDenom_def]

/-- The formal Jacobian denominator `lagrangeDerivDenom φ hφ` is a unit in `R⟦X⟧`. -/
theorem isUnit_lagrangeDerivDenom (φ : R⟦X⟧) (hφ : IsUnit (constantCoeff φ)) :
    IsUnit (lagrangeDerivDenom φ hφ) :=
  isUnit_iff_constantCoeff.2 (by rw [constantCoeff_lagrangeDerivDenom]; exact isUnit_one)

/-- Differentiating `T = X * φ.subst T` yields
`lagrangeDerivDenom φ hφ * d⁄dX T = φ.subst T`. -/
theorem lagrangeDerivDenom_mul_deriv_lagrangeSeries (φ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) :
    lagrangeDerivDenom φ hφ * d⁄dX (lagrangeSeries φ hφ) =
      φ.subst (lagrangeSeries φ hφ) := by
  set T : R⟦X⟧ := lagrangeSeries φ hφ
  have hT : T = X * φ.subst T := lagrangeSeries_eq_X_mul_subst φ hφ
  have hd : d⁄dX T = φ.subst T + X * ((d⁄dX φ).subst T * d⁄dX T) := by
    conv_lhs => rw [hT]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X, mul_one,
      derivative_subst (hasSubst_lagrangeSeries φ hφ), add_comm]
  rw [lagrangeDerivDenom_def, sub_mul, one_mul, mul_assoc]
  linear_combination hd

private lemma exists_derivative_eq [Algebra ℚ R] (f : R⟦X⟧) :
    ∃ H : R⟦X⟧, d⁄dX H = f := by
  refine ⟨PowerSeries.mk fun k ↦ match k with
    | 0 => 0
    | k + 1 => algebraMap ℚ R (1 / (k + 1 : ℚ)) * coeff k f, ?_⟩
  ext n
  rw [coeff_derivative, coeff_mk]
  have hcast : ((n : R) + 1) = algebraMap ℚ R (n + 1 : ℚ) := by
    rw [map_add, map_natCast, map_one]
  rw [mul_comm, ← mul_assoc, hcast, ← map_mul]
  have hq : ((n : ℚ) + 1) * (1 / ((n : ℚ) + 1)) = 1 :=
    mul_one_div_cancel (by positivity)
  rw [hq, map_one, one_mul]

/-- Formal derivative-weighted Lagrange–Bürmann identity:
`[X^n] (f.subst T * d⁄dX T) = [X^n] (f * φ ^ (n + 1))`. -/
theorem coeff_subst_lagrangeSeries_mul_deriv [Algebra ℚ R] (f φ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) (n : ℕ) :
    coeff n (f.subst (lagrangeSeries φ hφ) * d⁄dX (lagrangeSeries φ hφ)) =
      coeff n (f * φ ^ (n + 1)) := by
  obtain ⟨H, hH⟩ := exists_derivative_eq f
  have hd : d⁄dX (H.subst (lagrangeSeries φ hφ)) =
      f.subst (lagrangeSeries φ hφ) * d⁄dX (lagrangeSeries φ hφ) := by
    rw [derivative_subst (hasSubst_lagrangeSeries φ hφ), hH]
  rw [← hd, coeff_derivative]
  have hns : (n + 1) • coeff (n + 1) (H.subst (lagrangeSeries φ hφ)) =
      coeff n (f * φ ^ (n + 1)) := by
    simpa [hH] using nsmul_coeff_succ_subst_lagrangeSeries φ H hφ n
  simpa [nsmul_eq_mul, mul_comm, Nat.cast_add, Nat.cast_one] using hns

/-- **Formal Lagrange–Bürmann Second Form**: for any `f, φ ∈ R⟦X⟧` with unit constant term
`hφ` and `u = (isUnit_lagrangeDerivDenom φ hφ).unit`,
`[X^n] (f.subst (lagrangeSeries φ hφ) * u⁻¹) = [X^n] (f * φ ^ n)`. -/
theorem coeff_subst_lagrangeSeries_div_lagrangeDerivDenom [Algebra ℚ R] (f φ : R⟦X⟧)
    (hφ : IsUnit (constantCoeff φ)) (n : ℕ) :
    coeff n (f.subst (lagrangeSeries φ hφ) *
        (↑((isUnit_lagrangeDerivDenom φ hφ).unit⁻¹) : R⟦X⟧)) =
      coeff n (f * φ ^ n) := by
  set T : R⟦X⟧ := lagrangeSeries φ hφ
  set u := (isUnit_lagrangeDerivDenom φ hφ).unit
  set v := (isUnit_iff_constantCoeff.2 hφ).unit
  have hv_mul : (v : R⟦X⟧) * ↑(v⁻¹) = 1 := Units.mul_inv v
  have hv_eq : (v : R⟦X⟧) = φ := rfl
  have hT_subst : HasSubst T := hasSubst_lagrangeSeries φ hφ
  have hφv : φ.subst T * (↑(v⁻¹) : R⟦X⟧).subst T = 1 := by
    rw [← subst_mul hT_subst, ← hv_eq, hv_mul, subst_one]
  have hu_eq : (u : R⟦X⟧) * d⁄dX T = φ.subst T :=
    lagrangeDerivDenom_mul_deriv_lagrangeSeries φ hφ
  have hderiv_eq : (↑(v⁻¹) : R⟦X⟧).subst T * d⁄dX T = ↑(u⁻¹) := by
    have h1 : (↑(u⁻¹) : R⟦X⟧) * ((u : R⟦X⟧) * d⁄dX T) = d⁄dX T := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    calc
      (↑(v⁻¹) : R⟦X⟧).subst T * d⁄dX T
          = (↑(v⁻¹) : R⟦X⟧).subst T * ((↑(u⁻¹) : R⟦X⟧) * φ.subst T) := by
              rw [← hu_eq, h1]
      _ = (↑(u⁻¹) : R⟦X⟧) * (φ.subst T * (↑(v⁻¹) : R⟦X⟧).subst T) := by ring
      _ = ↑(u⁻¹) := by rw [hφv, mul_one]
  have hprod : f.subst T * (↑(u⁻¹) : R⟦X⟧) = (f * (↑(v⁻¹) : R⟦X⟧)).subst T * d⁄dX T := by
    rw [subst_mul hT_subst, mul_assoc, hderiv_eq]
  rw [hprod]
  dsimp only [T]
  rw [coeff_subst_lagrangeSeries_mul_deriv (f * (↑(v⁻¹) : R⟦X⟧)) φ hφ n]
  have hpow : f * (↑(v⁻¹) : R⟦X⟧) * φ ^ (n + 1) = f * φ ^ n := by
    rw [pow_succ']
    calc
      f * (↑(v⁻¹) : R⟦X⟧) * (φ * φ ^ n)
          = f * ((↑(v⁻¹) : R⟦X⟧) * (v : R⟦X⟧)) * φ ^ n := by rw [hv_eq]; ring
      _ = f * φ ^ n := by rw [Units.inv_mul, mul_one]
  rw [hpow]

/-! ### Concrete Formal Witnesses -/

private lemma coeff_one_add_X_pow (n k : ℕ) :
    coeff k ((1 + (X : R⟦X⟧)) ^ n) = (n.choose k : R) := by
  rw [add_comm, add_pow, map_sum]
  simp only [one_pow, mul_one, ← map_natCast C, coeff_X_pow_mul', coeff_C]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      split_ifs <;> first | rfl | omega
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hk
  · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn), Nat.cast_zero]
    intro b hb
    have hbn : b < n + 1 := Finset.mem_range.mp hb
    split_ifs <;> first | rfl | omega

/-- Concrete formal witness (`φ = 1 + X`, `f = 1`): every coefficient of
`1 / lagrangeDerivDenom (1 + X)` is `1`. -/
theorem coeff_subst_lagrangeSeries_one_add_X_one [Algebra ℚ R]
    (hφ : IsUnit (constantCoeff (1 + (X : R⟦X⟧)))) (n : ℕ) :
    coeff n ((1 : R⟦X⟧).subst (lagrangeSeries (1 + X) hφ) *
        (↑((isUnit_lagrangeDerivDenom (1 + X) hφ).unit⁻¹) : R⟦X⟧)) = 1 := by
  rw [coeff_subst_lagrangeSeries_div_lagrangeDerivDenom 1 (1 + X) hφ n, one_mul,
    coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one]

/-- Concrete formal witness (`φ = 1 + X`, `f = X`): the `(n + 1)`-st coefficient of
`lagrangeSeries (1 + X) / lagrangeDerivDenom (1 + X)` is `n + 1`. -/
theorem coeff_succ_subst_lagrangeSeries_one_add_X_X [Algebra ℚ R]
    (hφ : IsUnit (constantCoeff (1 + (X : R⟦X⟧)))) (n : ℕ) :
    coeff (n + 1) ((X : R⟦X⟧).subst (lagrangeSeries (1 + X) hφ) *
        (↑((isUnit_lagrangeDerivDenom (1 + X) hφ).unit⁻¹) : R⟦X⟧)) = (n + 1 : R) := by
  rw [coeff_subst_lagrangeSeries_div_lagrangeDerivDenom X (1 + X) hφ (n + 1),
    coeff_succ_X_mul, coeff_one_add_X_pow, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]

end FormalLagrangeBurmann

end PowerSeries

/-! ### Part 2: Analytic Complex Lagrange–Bürmann Inversion -/

namespace Complex

/-- The `n`-th term of the first form of the analytic Lagrange–Bürmann series:
`y ^ (n + 1) / (n + 1)! * iteratedDeriv n (fun z ↦ deriv f z * φ z ^ (n + 1)) 0`. -/
noncomputable def lagrangeBurmannFirstTerm (f φ : ℂ → ℂ) (n : ℕ) (y : ℂ) : ℂ :=
  y ^ (n + 1) / ((n + 1).factorial : ℂ) *
    iteratedDeriv n (fun z ↦ deriv f z * φ z ^ (n + 1)) 0

/-- Unfolding formula for `lagrangeBurmannFirstTerm`. -/
@[simp]
theorem lagrangeBurmannFirstTerm_def (f φ : ℂ → ℂ) (n : ℕ) (y : ℂ) :
    lagrangeBurmannFirstTerm f φ n y =
      y ^ (n + 1) / ((n + 1).factorial : ℂ) *
        iteratedDeriv n (fun z ↦ deriv f z * φ z ^ (n + 1)) 0 := by
  rfl

/-- The `n`-th term of the second form of the analytic Lagrange–Bürmann series:
`y ^ n / n! * iteratedDeriv n (fun z ↦ f z * φ z ^ n) 0`. -/
noncomputable def lagrangeBurmannSecondTerm (f φ : ℂ → ℂ) (n : ℕ) (y : ℂ) : ℂ :=
  y ^ n / (n.factorial : ℂ) * iteratedDeriv n (fun z ↦ f z * φ z ^ n) 0

/-- Unfolding formula for `lagrangeBurmannSecondTerm`. -/
@[simp]
theorem lagrangeBurmannSecondTerm_def (f φ : ℂ → ℂ) (n : ℕ) (y : ℂ) :
    lagrangeBurmannSecondTerm f φ n y =
      y ^ n / (n.factorial : ℂ) * iteratedDeriv n (fun z ↦ f z * φ z ^ n) 0 := by
  rfl

/-! #### Private Taylor-series bridge helpers -/

private lemma iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n g 0 = (n.factorial : ℂ) * PowerSeries.coeff n (TauCeti.taylorSeries g 0) := by
  induction n generalizing g with
  | zero =>
    simp [TauCeti.coeff_taylorSeries]
  | succ n ih =>
    rw [iteratedDeriv_succ', ih hg.deriv, ← hg.derivative_taylorSeries,
      PowerSeries.coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma coeff_taylorSeries_eq_iteratedDeriv_div_factorial {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries g 0) = iteratedDeriv n g 0 / (n.factorial : ℂ) := by
  rw [iteratedDeriv_zero_eq_factorial_mul_coeff_taylorSeries hg n]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

private lemma eq_sum_taylorSeries_add_pow_mul_iterate_dslope (g : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    g z = (∑ j ∈ Finset.range m, PowerSeries.coeff j (TauCeti.taylorSeries g 0) * z ^ j) +
      z ^ m * (Function.swap dslope 0)^[m] g z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (Function.swap dslope 0)^[m] g z =
        PowerSeries.coeff m (TauCeti.taylorSeries g 0) +
          z * (Function.swap dslope 0)^[m + 1] g z := by
      rw [TauCeti.coeff_taylorSeries, Function.iterate_succ_apply']
      have hd := sub_smul_dslope ((Function.swap dslope 0)^[m] g) 0 z
      simp only [sub_zero, smul_eq_mul, Function.swap] at hd ⊢
      linear_combination -hd
    rw [Finset.sum_range_succ, ih, hstep]
    ring

private lemma analyticAt_iterate_dslope_zero {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (m : ℕ) :
    AnalyticAt ℂ ((Function.swap dslope 0)^[m] g) 0 := by
  induction m with
  | zero => exact hg
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.dslope 0

private lemma taylorSeries_comp_zero {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (hh0 : h 0 = 0) :
    TauCeti.taylorSeries (g ∘ h) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries h 0) := by
  set G := TauCeti.taylorSeries g 0
  set H := TauCeti.taylorSeries h 0
  have hH0 : PowerSeries.constantCoeff H = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    exact hh0
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range G hH0 n]
  have hh_fac : ∀ w : ℂ, h w = w * dslope h 0 w := fun w ↦ by
    have hd := sub_smul_dslope h 0 w
    simp only [sub_zero, hh0, smul_eq_mul] at hd
    exact hd.symm
  let Rrem : ℂ → ℂ := (Function.swap dslope 0)^[n + 1] g
  have hRrem_an : AnalyticAt ℂ Rrem (h 0) := hh0.symm ▸ analyticAt_iterate_dslope_zero hg (n + 1)
  let Q : ℂ → ℂ := ((dslope h 0) ^ (n + 1)) * (Rrem ∘ h)
  have hQ_an : AnalyticAt ℂ Q 0 := ((hh.dslope 0).pow (n + 1)).mul (hRrem_an.comp hh)
  let F : ℕ → ℂ → ℂ := fun j ↦ (fun _ : ℂ ↦ PowerSeries.coeff j G) * (h ^ j)
  have hF_an : ∀ j ∈ Finset.range (n + 1), AnalyticAt ℂ (F j) 0 := fun j _ ↦
    analyticAt_const.mul (hh.pow j)
  have hdecomp : g ∘ h = (∑ j ∈ Finset.range (n + 1), F j) + ((fun w : ℂ ↦ w) ^ (n + 1)) * Q := by
    ext w
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
      F, Q, Rrem, eq_sum_taylorSeries_add_pow_mul_iterate_dslope g (n + 1) (h w)]
    congr 1
    conv_lhs => rw [hh_fac w, mul_pow, mul_assoc, ← hh_fac w]
  have hsum_an : AnalyticAt ℂ (∑ j ∈ Finset.range (n + 1), F j) 0 :=
    Finset.analyticAt_sum (Finset.range (n + 1)) hF_an
  have hid_an : AnalyticAt ℂ (fun w : ℂ ↦ w) 0 := analyticAt_id
  have hid_ts : TauCeti.taylorSeries (fun w : ℂ ↦ w) 0 = (PowerSeries.X : ℂ⟦X⟧) := by
    simpa using (TauCeti.taylorSeries_sub_const (a := (0 : ℂ)) :
      TauCeti.taylorSeries (fun z : ℂ ↦ z - 0) 0 = (PowerSeries.X : ℂ⟦X⟧))
  rw [hdecomp, TauCeti.taylorSeries_add hsum_an ((hid_an.pow (n + 1)).mul hQ_an),
    TauCeti.taylorSeries_mul (hid_an.pow (n + 1)) hQ_an, TauCeti.taylorSeries_pow hid_an (n + 1),
    hid_ts, map_add, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr (fun hle ↦ by omega), add_zero,
    TauCeti.taylorSeries_sum (Finset.range (n + 1)) F hF_an, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F]
  rw [TauCeti.taylorSeries_mul analyticAt_const (hh.pow j), TauCeti.taylorSeries_const,
    TauCeti.taylorSeries_pow hh j, PowerSeries.coeff_C_mul, smul_eq_mul]

private lemma exists_ball_hasSum_taylorSeries {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ PowerSeries.coeff n (TauCeti.taylorSeries g 0) * y ^ n) (g y) := by
  obtain ⟨p, ρ, hp⟩ := hg
  obtain ⟨r, _, hrρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
  have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hrρ.1
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  have hy_eball : y ∈ Metric.eball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hy).trans hrρ.2
  have hsum := hp.hasSum hy_eball
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm,
    hp.hasFPowerSeriesAt.coeff_taylorSeries]

private lemma exists_local_lagrange_homeomorph {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0)
    (hφ0 : φ 0 ≠ 0) :
    ∃ G : OpenPartialHomeomorph ℂ ℂ,
      (0 : ℂ) ∈ G.source ∧ (0 : ℂ) ∈ G.target ∧ G 0 = 0 ∧ G.symm 0 = 0 ∧
      (∀ z ∈ G.source, G z = z / φ z) ∧ AnalyticAt ℂ G.symm 0 := by
  let g : ℂ → ℂ := fun z ↦ z / φ z
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_id.div hφ hφ0
  have hdg : HasDerivAt g (1 / φ 0) 0 := by
    have h1 : HasDerivAt g ((1 * φ 0 - 0 * deriv φ 0) / φ 0 ^ 2) 0 :=
      (hasDerivAt_id (0 : ℂ)).div hφ.differentiableAt.hasDerivAt hφ0
    convert h1 using 1
    field_simp [hφ0]
    ring
  have hstrict_d : HasStrictDerivAt g (1 / φ 0) 0 := by
    have hsd := hg_an.hasStrictDerivAt
    rwa [hdg.deriv] at hsd
  have hne : (1 / φ 0 : ℂ) ≠ 0 := div_ne_zero one_ne_zero hφ0
  have hstrict_f : HasStrictFDerivAt g
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (1 / φ 0) hne) : ℂ →L[ℂ] ℂ) 0 :=
    hstrict_d.hasStrictFDerivAt_equiv hne
  let G : OpenPartialHomeomorph ℂ ℂ := hstrict_f.toOpenPartialHomeomorph g
  have h0_src : (0 : ℂ) ∈ G.source := hstrict_f.mem_toOpenPartialHomeomorph_source
  have hG0 : G 0 = 0 := by
    change g 0 = 0
    simp [g]
  have h0_tgt : (0 : ℂ) ∈ G.target := hG0 ▸ G.map_source h0_src
  have hsymm0 : G.symm 0 = 0 := by
    calc
      G.symm 0 = G.symm (G 0) := by rw [hG0]
      _ = 0 := G.left_inv h0_src
  have hG_an : AnalyticAt ℂ G 0 := hg_an
  have hG_fderiv : fderiv ℂ G 0 =
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (1 / φ 0) hne) : ℂ →L[ℂ] ℂ) :=
    hstrict_f.hasFDerivAt.fderiv
  have hsymm_an : AnalyticAt ℂ G.symm 0 := by
    have h := G.analyticAt_symm' h0_src hG_an hG_fderiv
    rwa [hG0] at h
  exact ⟨G, h0_src, h0_tgt, hG0, hsymm0, fun _ _ ↦ rfl, hsymm_an⟩

private lemma exists_lagrangeBurmann_core {f φ : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 ≠ 0) :
    ∃ (G : OpenPartialHomeomorph ℂ ℂ) (r : ℝ),
      0 < r ∧ (0 : ℂ) ∈ G.source ∧ (∀ z ∈ G.source, G z = z / φ z) ∧
      Metric.ball (0 : ℂ) r ⊆ G.target ∧
      AnalyticOnNhd ℂ G.symm (Metric.ball 0 r) ∧ G.symm 0 = 0 ∧
      ∀ y ∈ Metric.ball (0 : ℂ) r,
        G.symm y = y * φ (G.symm y) ∧
        φ (G.symm y) ≠ 0 ∧
        y = G.symm y / φ (G.symm y) ∧
        1 - y * deriv φ (G.symm y) ≠ 0 ∧
        HasSum (fun n : ℕ ↦ lagrangeBurmannFirstTerm f φ n y) (f (G.symm y) - f 0) ∧
        HasSum (fun n : ℕ ↦ lagrangeBurmannSecondTerm f φ n y)
          (f (G.symm y) / (1 - y * deriv φ (G.symm y))) := by
  obtain ⟨G, h0_src, h0_tgt, _, hsymm0, hG_eq, hsymm_an⟩ :=
    exists_local_lagrange_homeomorph hφ hφ0
  let x : ℂ → ℂ := G.symm
  have hx_an : AnalyticAt ℂ x 0 := hsymm_an
  have hx0 : x 0 = 0 := hsymm0
  have hφx_an : AnalyticAt ℂ (φ ∘ x) 0 := (hx0.symm ▸ hφ).comp hx_an
  have hfx_an : AnalyticAt ℂ (f ∘ x) 0 := (hx0.symm ▸ hf).comp hx_an
  let denom : ℂ → ℂ := fun y ↦ 1 - y * deriv φ (x y)
  have hdenom_an : AnalyticAt ℂ denom 0 :=
    analyticAt_const.sub (analyticAt_id.mul ((hx0.symm ▸ hφ.deriv).comp hx_an))
  have hdenom0 : denom 0 ≠ 0 := by simp [denom]
  let quot : ℂ → ℂ := fun y ↦ f (x y) / denom y
  have hquot_an : AnalyticAt ℂ quot 0 := hfx_an.div hdenom_an hdenom0
  -- Collect open-ball radii for all local analyticity, nonvanishing, and series conditions
  obtain ⟨r₁, hr₁, hball_tgt⟩ := Metric.isOpen_iff.mp G.open_target 0 h0_tgt
  obtain ⟨r₂, hr₂, hx_on⟩ : ∃ r₂ > 0, AnalyticOnNhd ℂ x (Metric.ball 0 r₂) := by
    obtain ⟨u, hu_mem, hu_an⟩ := hx_an.eventually_analyticAt.exists_mem
    obtain ⟨r₂, hr₂, hsub⟩ := Metric.mem_nhds_iff.mp hu_mem
    exact ⟨r₂, hr₂, fun y hy ↦ hu_an y (hsub hy)⟩
  obtain ⟨r₃, hr₃, hφx_ne⟩ : ∃ r₃ > 0, ∀ y ∈ Metric.ball (0 : ℂ) r₃, φ (x y) ≠ 0 := by
    have hcont : ContinuousAt (fun y ↦ φ (x y)) 0 := hφx_an.continuousAt
    have hne0 : φ (x 0) ≠ 0 := by simpa [hx0] using hφ0
    obtain ⟨r₃, hr₃, hsub⟩ := Metric.mem_nhds_iff.mp (hcont.eventually_ne hne0)
    exact ⟨r₃, hr₃, fun y hy ↦ hsub hy⟩
  obtain ⟨r₄, hr₄, hdenom_ne⟩ : ∃ r₄ > 0, ∀ y ∈ Metric.ball (0 : ℂ) r₄, denom y ≠ 0 := by
    obtain ⟨r₄, hr₄, hsub⟩ :=
      Metric.mem_nhds_iff.mp (hdenom_an.continuousAt.eventually_ne hdenom0)
    exact ⟨r₄, hr₄, fun y hy ↦ hsub hy⟩
  obtain ⟨r₅, hr₅, hfx_sum⟩ := exists_ball_hasSum_taylorSeries hfx_an
  obtain ⟨r₆, hr₆, hquot_sum⟩ := exists_ball_hasSum_taylorSeries hquot_an
  let r : ℝ := min (min (min r₁ r₂) (min r₃ r₄)) (min r₅ r₆)
  have hr_pos : 0 < r := by positivity
  have hr_le₁ : r ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr_le₂ : r ≤ r₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_le₃ : r ≤ r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le₄ : r ≤ r₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_le₅ : r ≤ r₅ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le₆ : r ≤ r₆ := (min_le_right _ _).trans (min_le_right _ _)
  have hxy_rel : ∀ y ∈ Metric.ball (0 : ℂ) r,
      x y = y * φ (x y) ∧ φ (x y) ≠ 0 ∧ y = x y / φ (x y) := fun y hy ↦ by
    have hy_tgt : y ∈ G.target := hball_tgt (Metric.ball_subset_ball hr_le₁ hy)
    have hxy_src : x y ∈ G.source := G.map_target hy_tgt
    have hφ_ne : φ (x y) ≠ 0 := hφx_ne y (Metric.ball_subset_ball hr_le₃ hy)
    have hy_div : x y / φ (x y) = y := by
      rw [← hG_eq (x y) hxy_src]
      exact G.right_inv hy_tgt
    exact ⟨(div_eq_iff hφ_ne).mp hy_div, hφ_ne, hy_div.symm⟩
  -- Identify the formal Taylor series of `x` with `PowerSeries.lagrangeSeries Φ hΦ`
  set F : ℂ⟦X⟧ := TauCeti.taylorSeries f 0
  set Φ : ℂ⟦X⟧ := TauCeti.taylorSeries φ 0
  set T : ℂ⟦X⟧ := TauCeti.taylorSeries x 0
  have hΦ0 : IsUnit (PowerSeries.constantCoeff Φ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    simpa [isUnit_iff_ne_zero] using hφ0
  have hT0 : PowerSeries.constantCoeff T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]
    simpa using hx0
  have hid_ts : TauCeti.taylorSeries (id : ℂ → ℂ) 0 = (PowerSeries.X : ℂ⟦X⟧) := by
    change TauCeti.taylorSeries (fun z : ℂ ↦ z) 0 = (PowerSeries.X : ℂ⟦X⟧)
    simpa using (TauCeti.taylorSeries_sub_const (a := (0 : ℂ)) :
      TauCeti.taylorSeries (fun z : ℂ ↦ z - 0) 0 = (PowerSeries.X : ℂ⟦X⟧))
  have hT_eq : T = PowerSeries.lagrangeSeries Φ hΦ0 := by
    rw [PowerSeries.eq_lagrangeSeries_iff Φ hΦ0]
    refine ⟨hT0, ?_⟩
    have hev : x =ᶠ[𝓝 (0 : ℂ)] id * (φ ∘ x) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_pos) fun y hy ↦ (hxy_rel y hy).1
    calc
      T = TauCeti.taylorSeries (id * (φ ∘ x)) 0 := TauCeti.taylorSeries_congr hev
      _ = PowerSeries.X * TauCeti.taylorSeries (φ ∘ x) 0 := by
          rw [TauCeti.taylorSeries_mul analyticAt_id hφx_an, hid_ts]
      _ = PowerSeries.X * Φ.subst T := by rw [taylorSeries_comp_zero hφ hx_an hx0]
  have hfx_ts : TauCeti.taylorSeries (f ∘ x) 0 = F.subst (PowerSeries.lagrangeSeries Φ hΦ0) := by
    rw [taylorSeries_comp_zero hf hx_an hx0]
    exact congrArg F.subst hT_eq
  have hdenom_ts : TauCeti.taylorSeries denom 0 = PowerSeries.lagrangeDerivDenom Φ hΦ0 := by
    have hdeq : denom = (1 : ℂ → ℂ) - id * (deriv φ ∘ x) := rfl
    have h1_an : AnalyticAt ℂ (1 : ℂ → ℂ) 0 := analyticAt_const
    rw [hdeq, TauCeti.taylorSeries_sub h1_an
        (analyticAt_id.mul ((hx0.symm ▸ hφ.deriv).comp hx_an)),
      TauCeti.taylorSeries_one,
      TauCeti.taylorSeries_mul analyticAt_id ((hx0.symm ▸ hφ.deriv).comp hx_an),
      hid_ts, taylorSeries_comp_zero hφ.deriv hx_an hx0, ← hφ.derivative_taylorSeries,
      PowerSeries.lagrangeDerivDenom_def]
    exact congrArg (fun S ↦ 1 - PowerSeries.X * (d⁄dX Φ).subst S) hT_eq
  have hquot_ts : TauCeti.taylorSeries quot 0 =
      F.subst (PowerSeries.lagrangeSeries Φ hΦ0) *
        (↑((PowerSeries.isUnit_lagrangeDerivDenom Φ hΦ0).unit⁻¹) : ℂ⟦X⟧) := by
    have hmul_ev : denom * quot =ᶠ[𝓝 (0 : ℂ)] (f ∘ x) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_pos) fun y hy ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, quot]
        exact mul_div_cancel₀ (f (x y)) (hdenom_ne y (Metric.ball_subset_ball hr_le₄ hy))
    have hmul_ts : PowerSeries.lagrangeDerivDenom Φ hΦ0 * TauCeti.taylorSeries quot 0 =
        F.subst (PowerSeries.lagrangeSeries Φ hΦ0) := by
      rw [← hdenom_ts, ← TauCeti.taylorSeries_mul hdenom_an hquot_an,
        TauCeti.taylorSeries_congr hmul_ev, hfx_ts]
    set u := (PowerSeries.isUnit_lagrangeDerivDenom Φ hΦ0).unit
    calc
      TauCeti.taylorSeries quot 0
          = (↑(u⁻¹) : ℂ⟦X⟧) * ((u : ℂ⟦X⟧) * TauCeti.taylorSeries quot 0) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑(u⁻¹) : ℂ⟦X⟧) * F.subst (PowerSeries.lagrangeSeries Φ hΦ0) :=
          congrArg (fun S ↦ (↑(u⁻¹) : ℂ⟦X⟧) * S) hmul_ts
      _ = F.subst (PowerSeries.lagrangeSeries Φ hΦ0) * ↑(u⁻¹) := mul_comm _ _
  refine ⟨G, r, hr_pos, h0_src, hG_eq, hball_tgt.trans' (Metric.ball_subset_ball hr_le₁),
    hx_on.mono (Metric.ball_subset_ball hr_le₂), hx0, fun y hy ↦ ?_⟩
  obtain ⟨hxy, hφy, hydiv⟩ := hxy_rel y hy
  have hdy : denom y ≠ 0 := hdenom_ne y (Metric.ball_subset_ball hr_le₄ hy)
  -- First form
  have hsum1 : HasSum (fun n : ℕ ↦ lagrangeBurmannFirstTerm f φ n y) (f (x y) - f 0) := by
    have hraw := hfx_sum y (Metric.ball_subset_ball hr_le₅ hy)
    have h0 : PowerSeries.coeff 0 (TauCeti.taylorSeries (f ∘ x) 0) * y ^ 0 = f 0 := by
      rw [pow_zero, mul_one, TauCeti.coeff_taylorSeries]
      simp [hx0]
    have hshift : HasSum
        (fun n : ℕ ↦ PowerSeries.coeff (n + 1) (TauCeti.taylorSeries (f ∘ x) 0) * y ^ (n + 1))
        (f (x y) - f 0) := by
      have hshift' := (hasSum_nat_add_iff' 1).mpr hraw
      simp only [Finset.sum_range_one, h0] at hshift'
      exact hshift'
    refine hshift.congr_fun fun n ↦ ?_
    rw [hfx_ts, PowerSeries.coeff_succ_subst_lagrangeSeries Φ F hΦ0 n]
    have hfn_an : AnalyticAt ℂ (fun z ↦ deriv f z * φ z ^ (n + 1)) 0 :=
      hf.deriv.mul (hφ.pow (n + 1))
    have hfn_ts : d⁄dX F * Φ ^ (n + 1) =
        TauCeti.taylorSeries (fun z ↦ deriv f z * φ z ^ (n + 1)) 0 := by
      rw [hf.derivative_taylorSeries, ← TauCeti.taylorSeries_pow hφ (n + 1),
        ← TauCeti.taylorSeries_mul hf.deriv (hφ.pow (n + 1))]
      rfl
    rw [hfn_ts, coeff_taylorSeries_eq_iteratedDeriv_div_factorial hfn_an n,
      lagrangeBurmannFirstTerm_def]
    have hrat : algebraMap ℚ ℂ (1 / (n + 1 : ℚ)) = 1 / ((n : ℂ) + 1) := by
      rw [map_div₀, map_one, map_add, map_natCast, map_one]
    have h1n : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hrat, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [h1n, hfac]
  -- Second form
  have hsum2 : HasSum (fun n : ℕ ↦ lagrangeBurmannSecondTerm f φ n y)
      (f (x y) / (1 - y * deriv φ (x y))) := by
    have hraw := hquot_sum y (Metric.ball_subset_ball hr_le₆ hy)
    refine hraw.congr_fun fun n ↦ ?_
    rw [hquot_ts, PowerSeries.coeff_subst_lagrangeSeries_div_lagrangeDerivDenom F Φ hΦ0 n]
    have hfn_an : AnalyticAt ℂ (fun z ↦ f z * φ z ^ n) 0 := hf.mul (hφ.pow n)
    have hfn_ts : F * Φ ^ n = TauCeti.taylorSeries (fun z ↦ f z * φ z ^ n) 0 := by
      rw [← TauCeti.taylorSeries_pow hφ n, ← TauCeti.taylorSeries_mul hf (hφ.pow n)]
      rfl
    rw [hfn_ts, coeff_taylorSeries_eq_iteratedDeriv_div_factorial hfn_an n,
      lagrangeBurmannSecondTerm_def]
    ring
  exact ⟨hxy, hφy, hydiv, hdy, hsum1, hsum2⟩

/-- **Analytic Complex Lagrange–Bürmann Inversion Theorem (First & Second Forms)**:
given complex analytic functions `f` and `φ` at `0` with `φ 0 ≠ 0`, there exist `r > 0`
and an analytic function `x` on `Metric.ball 0 r` with `x 0 = 0` such that for every
`y ∈ Metric.ball 0 r`:
- `x y = y * φ (x y)`, `φ (x y) ≠ 0`, `y = x y / φ (x y)`, and `1 - y * deriv φ (x y) ≠ 0`;
- the first Lagrange–Bürmann series converges to `f (x y) - f 0`;
- the second Lagrange–Bürmann series converges to `f (x y) / (1 - y * deriv φ (x y))`. -/
theorem exists_analytic_lagrangeBurmann {f φ : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 ≠ 0) :
    ∃ (r : ℝ) (x : ℂ → ℂ),
      0 < r ∧ AnalyticOnNhd ℂ x (Metric.ball 0 r) ∧ x 0 = 0 ∧
      ∀ y ∈ Metric.ball (0 : ℂ) r,
        x y = y * φ (x y) ∧
        φ (x y) ≠ 0 ∧
        y = x y / φ (x y) ∧
        1 - y * deriv φ (x y) ≠ 0 ∧
        HasSum (fun n : ℕ ↦ lagrangeBurmannFirstTerm f φ n y) (f (x y) - f 0) ∧
        HasSum (fun n : ℕ ↦ lagrangeBurmannSecondTerm f φ n y)
          (f (x y) / (1 - y * deriv φ (x y))) := by
  obtain ⟨G, r, hr, _, _, _, han, h0, hmain⟩ := exists_lagrangeBurmann_core hf hφ hφ0
  exact ⟨r, G.symm, hr, han, h0, hmain⟩

/-- **Pointwise Analytic Complex Lagrange–Bürmann Inversion Theorem**:
given complex analytic functions `f` and `φ` at `0` with `φ 0 ≠ 0`, there exists `δ > 0`
such that for all `x ∈ Metric.ball 0 δ`, setting `y := x / φ x`, we have `φ x ≠ 0`,
`1 - y * deriv φ x ≠ 0`, and both Lagrange–Bürmann series converge at `y` to `f x - f 0`
and `f x / (1 - y * deriv φ x)` respectively. -/
theorem exists_ball_lagrangeBurmann_of_analyticAt {f φ : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball (0 : ℂ) δ,
        let y : ℂ := x / φ x
        φ x ≠ 0 ∧
        1 - y * deriv φ x ≠ 0 ∧
        HasSum (fun n : ℕ ↦ lagrangeBurmannFirstTerm f φ n y) (f x - f 0) ∧
        HasSum (fun n : ℕ ↦ lagrangeBurmannSecondTerm f φ n y) (f x / (1 - y * deriv φ x)) := by
  obtain ⟨G, r, hr, h0_src, hG_eq, _, _, _, hmain⟩ := exists_lagrangeBurmann_core hf hφ hφ0
  have hg_cont : ContinuousAt (fun z : ℂ ↦ z / φ z) 0 :=
    (analyticAt_id.div hφ hφ0).continuousAt
  have hg_mem : ∀ᶠ z in 𝓝 (0 : ℂ), z / φ z ∈ Metric.ball (0 : ℂ) r := by
    have hmem : Metric.ball (0 : ℂ) r ∈ 𝓝 ((0 : ℂ) / φ 0) := by
      simpa using Metric.ball_mem_nhds (0 : ℂ) hr
    exact hg_cont.eventually hmem
  have hsrc_mem : G.source ∈ 𝓝 (0 : ℂ) := G.open_source.mem_nhds h0_src
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hsrc_mem hg_mem)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨hx_src, hy_ball⟩ := hsub hx
  have hGx : G x = x / φ x := hG_eq x hx_src
  have hsymm_eq : G.symm (x / φ x) = x := by
    rw [← hGx]
    exact G.left_inv hx_src
  obtain ⟨_, hφx, _, hdx, hsum1, hsum2⟩ := hmain (x / φ x) hy_ball
  rw [hsymm_eq] at hφx hdx hsum1 hsum2
  exact ⟨hφx, hdx, hsum1, hsum2⟩

/-! ### Part 3: Analytic Weighted Termwise Integration -/

/-- Weighted termwise integration of a scalar complex power series: if `g` has power series
`∑ a n * z ^ n` on `Metric.ball 0 R` (`0 < R`), then for any `m : ℕ` and `x : ℝ` with
`|x| < R`,
`∑' n, a n * x ^ (n + m + 1) / (n + m + 1) = ∫ t in 0..x, t ^ m * g t`. -/
theorem hasSum_mul_pow_div_nat_add_succ_of_hasFPowerSeriesOnBall {g : ℂ → ℂ} {a : ℕ → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R))
    (m : ℕ) {x : ℝ} (hx : |x| < R) :
    HasSum (fun n : ℕ ↦ a n * (x : ℂ) ^ (n + m + 1) / ((n + m + 1 : ℕ) : ℂ))
      (∫ t in (0 : ℝ)..x, (t : ℂ) ^ m * g (t : ℂ)) := by
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 x, isCompact_uIcc⟩
  let F : ℕ → C(ℝ, ℂ) := fun n ↦
    ⟨fun t : ℝ ↦ a n * (t : ℂ) ^ (n + m),
      continuous_const.mul ((Complex.continuous_ofReal).pow (n + m))⟩
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(F n).restrict K‖) := by
    have hrad : (x : ℂ) ∈ Metric.eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ a).radius := by
      have hlt : ENNReal.ofReal |x| < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr hx
      have hle : ENNReal.ofReal R ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := hg.r_le
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs]
      exact hlt.trans_le hle
    have hbase : Summable (fun n : ℕ ↦ ‖a n‖ * |x| ^ n) := by
      have hs := (FormalMultilinearSeries.ofScalars ℂ a).summable_norm_apply hrad
      refine hs.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
        FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hbase.mul_right (|x| ^ m))
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have ht_abs : |t.1| ≤ |x| := by
      have ht : (t : ℝ) ∈ Set.uIcc 0 x := t.2
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h0, htx⟩ | ⟨hxt, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans htx)]; exact htx
      · rw [abs_of_nonpos h0, abs_of_nonpos (hxt.trans h0)]; linarith
    change ‖a n * (t.1 : ℂ) ^ (n + m)‖ ≤ ‖a n‖ * |x| ^ n * |x| ^ m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_add, ← mul_assoc]
    gcongr
  have hterm := intervalIntegral.hasSum_intervalIntegral_of_summable_norm (a := (0 : ℝ)) (b := x)
    hnorm_sum
  have hterm_eval : ∀ n : ℕ, ∫ t in (0 : ℝ)..x, F n t =
      a n * (x : ℂ) ^ (n + m + 1) / ((n + m + 1 : ℕ) : ℂ) := fun n ↦ by
    change ∫ t in (0 : ℝ)..x, a n * (t : ℂ) ^ (n + m) = _
    rw [intervalIntegral.integral_const_mul]
    have hpow : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (n + m) =
        (x : ℂ) ^ (n + m + 1) / ((n + m + 1 : ℕ) : ℂ) := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (n + m + 1) / ((n + m + 1 : ℕ) : ℂ))
            ((t : ℂ) ^ (n + m)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
        have h2 := (h1.pow (n + m + 1)).div_const ((n + m + 1 : ℕ) : ℂ)
        have hne : ((n + m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        convert h2 using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (n + m)) MeasureTheory.volume 0 x :=
        ((Complex.continuous_ofReal).pow (n + m)).intervalIntegrable 0 x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp [zero_pow (Nat.succ_ne_zero _)]
    rw [hpow, mul_div_assoc]
  have hsum_eval : ∫ t in (0 : ℝ)..x, ∑' n : ℕ, F n t =
      ∫ t in (0 : ℝ)..x, (t : ℂ) ^ m * g (t : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_abs : |t| ≤ |x| := by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h0, htx⟩ | ⟨hxt, h0⟩
      · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans htx)]; exact htx
      · rw [abs_of_nonpos h0, abs_of_nonpos (hxt.trans h0)]; linarith
    have ht_eball : (t : ℂ) ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_eq_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (ht_abs.trans_lt hx)
    have hgt := hg.hasSum ht_eball
    simp only [zero_add] at hgt
    have hgt' : HasSum (fun n : ℕ ↦ a n * (t : ℂ) ^ n) (g (t : ℂ)) := by
      refine hgt.congr_fun fun n ↦ ?_
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
        FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]
    have hmul := hgt'.mul_left ((t : ℂ) ^ m)
    have hEq : (fun n : ℕ ↦ F n t) = fun n : ℕ ↦ (t : ℂ) ^ m * (a n * (t : ℂ) ^ n) := by
      ext n
      change a n * (t : ℂ) ^ (n + m) = (t : ℂ) ^ m * (a n * (t : ℂ) ^ n)
      rw [pow_add]
      ring
    rw [hEq, hmul.tsum_eq]
  rw [hsum_eval] at hterm
  exact hterm.congr_fun fun n ↦ (hterm_eval n).symm

/-- Divided weighted termwise integration: if `g` has power series `∑ a n * z ^ n` on
`Metric.ball 0 R` (`0 < R`), then for any `m : ℕ` and `x : ℝ` with `0 < |x|` and `|x| < R`,
`∑' n, a n * x ^ n / (n + m + 1) = (x ^ (m + 1))⁻¹ * ∫ t in 0..x, t ^ m * g t`. -/
theorem hasSum_div_nat_add_succ_of_hasFPowerSeriesOnBall {g : ℂ → ℂ} {a : ℕ → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R))
    (m : ℕ) {x : ℝ} (hx0 : 0 < |x|) (hx : |x| < R) :
    HasSum (fun n : ℕ ↦ a n * (x : ℂ) ^ n / ((n + m + 1 : ℕ) : ℂ))
      (((x : ℂ) ^ (m + 1))⁻¹ * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ m * g (t : ℂ)) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hx0)
  have hpow_ne : (x : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hx_ne
  have hbase := (hasSum_mul_pow_div_nat_add_succ_of_hasFPowerSeriesOnBall hR hg m hx).mul_left
    (((x : ℂ) ^ (m + 1))⁻¹)
  refine hbase.congr_fun fun n ↦ ?_
  have hsplit : (x : ℂ) ^ (n + m + 1) = (x : ℂ) ^ (m + 1) * (x : ℂ) ^ n := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  field_simp [hpow_ne]

/-- Termwise integration divided by `n + 1`: if `g` has power series `∑ a n * z ^ n` on
`Metric.ball 0 R` (`0 < R`), then for any `x : ℝ` with `0 < |x|` and `|x| < R`,
`∑' n, a n * x ^ n / (n + 1) = x⁻¹ * ∫ t in 0..x, g t`. -/
theorem hasSum_div_nat_add_one_of_hasFPowerSeriesOnBall {g : ℂ → ℂ} {a : ℕ → ℂ}
    {R : ℝ} (hR : 0 < R)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal R))
    {x : ℝ} (hx0 : 0 < |x|) (hx : |x| < R) :
    HasSum (fun n : ℕ ↦ a n * (x : ℂ) ^ n / ((n + 1 : ℕ) : ℂ))
      ((x : ℂ)⁻¹ * ∫ t in (0 : ℝ)..x, g (t : ℂ)) := by
  simpa using hasSum_div_nat_add_succ_of_hasFPowerSeriesOnBall hR hg 0 hx0 hx

/-! ### Concrete Analytic Witnesses -/

/-- Analytic witness (`φ = 1`): the second Lagrange–Bürmann form reduces to the classical
Taylor expansion `∑ x^n / n! * f^{(n)}(0) = f(x)` near `0`. -/
theorem exists_ball_taylor_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball (0 : ℂ) δ,
        HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℂ) * iteratedDeriv n f 0) (f x) := by
  obtain ⟨δ, hδ, hmain⟩ := exists_ball_lagrangeBurmann_of_analyticAt hf analyticAt_const one_ne_zero
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨_, _, _, hsum2⟩ := hmain x hx
  simpa [lagrangeBurmannSecondTerm_def] using hsum2

private lemma iteratedDeriv_one_add_pow_zero (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (1 + z) ^ n) 0 = (n.factorial : ℂ) := by
  have hgen : ∀ k m : ℕ, k ≤ m →
      iteratedDeriv k (fun z : ℂ ↦ (1 + z) ^ m) 0 = (Nat.descFactorial m k : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro m _
      simp
    | succ k ih =>
      intro m hkm
      cases m with
      | zero => omega
      | succ m =>
        have hderiv : deriv (fun z : ℂ ↦ (1 + z) ^ (m + 1)) =
            fun z : ℂ ↦ ((m + 1 : ℕ) : ℂ) * (1 + z) ^ m := by
          ext z
          have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 z := (hasDerivAt_id z).const_add (1 : ℂ)
          simpa using (h1.fun_pow (m + 1)).deriv
        rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field,
          ih m (Nat.le_of_succ_le_succ hkm), Nat.succ_descFactorial_succ, Nat.cast_mul]
  rw [hgen n n le_rfl, Nat.descFactorial_self]

/-- Analytic witness (`φ(z) = 1 + z`, `f(z) = 1`): the second Lagrange–Bürmann form recovers
the geometric series `∑ (x / (1 + x)) ^ n = 1 + x` on a neighborhood of `0`. -/
theorem exists_ball_hasSum_div_one_add_pow :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.ball (0 : ℂ) δ,
        HasSum (fun n : ℕ ↦ (x / (1 + x)) ^ n) (1 + x) := by
  have hφ : AnalyticAt ℂ (fun z : ℂ ↦ 1 + z) 0 := analyticAt_const.add analyticAt_id
  obtain ⟨δ, hδ, hmain⟩ := exists_ball_lagrangeBurmann_of_analyticAt
    (f := fun _ : ℂ ↦ (1 : ℂ)) (φ := fun z : ℂ ↦ 1 + z) analyticAt_const hφ (by norm_num)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨h1x, _, _, hsum2⟩ := hmain x hx
  have hd : deriv (fun z : ℂ ↦ 1 + z) x = 1 :=
    ((hasDerivAt_id x).const_add (1 : ℂ)).deriv
  have hrhs : (1 : ℂ) / (1 - x / (1 + x) * deriv (fun z : ℂ ↦ 1 + z) x) = 1 + x := by
    rw [hd, mul_one]
    have hne : (1 : ℂ) + x ≠ 0 := h1x
    field_simp [hne]
    ring
  rw [hrhs] at hsum2
  refine hsum2.congr_fun fun n ↦ ?_
  rw [lagrangeBurmannSecondTerm_def]
  simp only [one_mul, iteratedDeriv_one_add_pow_zero]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

end Complex
