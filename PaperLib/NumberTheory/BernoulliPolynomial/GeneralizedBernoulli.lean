module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution

/-!
# Generalized (Nörlund) Bernoulli Numbers

This module develops the generalized (Nörlund) Bernoulli numbers $B_n^{(m)} \in \mathbb{Q}$ of
integer order $m \in \mathbb{Z}$, characterized over any commutative $\mathbb{Q}$-algebra $R$ by
the formal exponential generating series
$\bigl(\frac{X}{e^X - 1}\bigr)^m = \sum_{n=0}^{\infty} B_n^{(m)} \frac{X^n}{n!}$.

## Main declarations

- `Bernoulli.expDivX`, `Bernoulli.expDivX_def`, `Bernoulli.coeff_expDivX`,
  `Bernoulli.constantCoeff_expDivX`, `Bernoulli.map_expDivX`, `Bernoulli.X_mul_expDivX`,
  `Bernoulli.expDivX_mul_bernoulliPowerSeries`, `Bernoulli.bernoulliPowerSeries_mul_expDivX`:
  divided exponential power series $\frac{e^X - 1}{X} = \sum_{n=0}^\infty \frac{X^n}{(n + 1)!}$
  and its multiplicative inverse relation with `bernoulliPowerSeries`
- `PowerSeries.bernoulliPowerSeriesUnit`, `PowerSeries.bernoulliPowerSeriesUnit_def`,
  `PowerSeries.val_bernoulliPowerSeriesUnit`, `Bernoulli.expDivXUnit`, `Bernoulli.expDivXUnit_def`,
  `Bernoulli.val_expDivXUnit`, `Bernoulli.inv_bernoulliPowerSeriesUnit`,
  `Bernoulli.inv_expDivXUnit`: unit packaging of `bernoulliPowerSeries` and `Bernoulli.expDivX`
  in $(R\llbracket X \rrbracket)^\times$
- `Bernoulli.generalized`, `Bernoulli.generalized_def`,
  `Bernoulli.coeff_bernoulliPowerSeriesUnit_zpow`, `Bernoulli.coeff_expDivXUnit_neg_zpow`:
  generalized (Nörlund) Bernoulli numbers $B_n^{(m)} \in \mathbb{Q}$ and generating series bridges
  over arbitrary commutative $\mathbb{Q}$-algebras
- `Bernoulli.generalized_zero_right`, `Bernoulli.generalized_zero_left`,
  `Bernoulli.generalized_one_left`, `Bernoulli.generalized_neg_one_left`,
  `Bernoulli.generalized_one_right`: basic evaluations $B_0^{(m)} = 1$, $B_n^{(0)} = \delta_{n,0}$,
  $B_n^{(1)} = B_n$, $B_n^{(-1)} = \frac{1}{n+1}$, and $B_1^{(m)} = -\frac{m}{2}$
- `Bernoulli.generalized_add_left`: binomial convolution additivity in the order parameter $k + m$
- `PowerSeries.derivative_units_zpow`,
  `Bernoulli.intCast_smul_bernoulliPowerSeriesUnit_zpow_add_one`,
  `Bernoulli.generalized_succ_order`: differential equation for integer powers of
  `PowerSeries.bernoulliPowerSeriesUnit` and Nörlund's order-shift recurrence
- `Bernoulli.X_pow_mul_expDivX_pow`, `Bernoulli.choose_mul_generalized_neg_eq_stirlingSecond`:
  Stirling bridge $\binom{n + k}{k} B_n^{(-k)} = \genfrac{\{}{\}}{0pt}{}{n + k}{k}$
- `Bernoulli.generalized_two_two`, `Bernoulli.generalized_neg_two_two`,
  `Bernoulli.generalized_two_four`, `Bernoulli.generalized_two_two_ne_neg_two_two`:
  explicit rational evaluations and non-vacuity witnesses
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Bernoulli

section ExpDivX

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The divided exponential power series
$\frac{e^X - 1}{X} = \sum_{n=0}^{\infty} \frac{X^n}{(n + 1)!} \in R\llbracket X \rrbracket$
over a commutative $\mathbb{Q}$-algebra $R$. -/
def expDivX : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n + 1).factorial : ℚ))

/-- Definitional formula for `Bernoulli.expDivX`. -/
theorem expDivX_def :
    expDivX R = PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) :=
  rfl

variable {R}

/-- Extracting the $n$-th coefficient of `Bernoulli.expDivX R` yields
$\frac{1}{(n + 1)!}$ in $R$. -/
@[simp, grind =]
theorem coeff_expDivX (n : ℕ) :
    PowerSeries.coeff n (expDivX R) = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

variable (R) in
/-- Constant term of `Bernoulli.expDivX R`: $[X^0] \frac{e^X - 1}{X} = 1$. -/
@[simp, grind =]
theorem constantCoeff_expDivX : PowerSeries.constantCoeff (expDivX R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expDivX]
  simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `Bernoulli.expDivX`. -/
@[simp]
theorem map_expDivX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (expDivX R) = expDivX S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

variable (R)

/-- Multiplying `Bernoulli.expDivX R` by `PowerSeries.X` recovers `PowerSeries.exp R - 1`. -/
theorem X_mul_expDivX :
    (PowerSeries.X : R⟦X⟧) * expDivX R = PowerSeries.exp R - 1 := by
  ext (_ | n) <;> simp [PowerSeries.coeff_succ_X_mul]

/-- The divided exponential series is the left inverse of `bernoulliPowerSeries R` in
$R\llbracket X \rrbracket$. -/
theorem expDivX_mul_bernoulliPowerSeries :
    expDivX R * bernoulliPowerSeries R = 1 := by
  refine PowerSeries.mul_X_cancel ?_
  calc
    (expDivX R * bernoulliPowerSeries R) * PowerSeries.X
        = bernoulliPowerSeries R * (PowerSeries.X * expDivX R) := by ring
    _ = bernoulliPowerSeries R * (PowerSeries.exp R - 1) := by rw [X_mul_expDivX]
    _ = 1 * PowerSeries.X := by rw [bernoulliPowerSeries_mul_exp_sub_one, one_mul]

/-- The Bernoulli power series is the left inverse of `Bernoulli.expDivX R` in
$R\llbracket X \rrbracket$. -/
theorem bernoulliPowerSeries_mul_expDivX :
    bernoulliPowerSeries R * expDivX R = 1 := by
  rw [mul_comm, expDivX_mul_bernoulliPowerSeries]

end ExpDivX

end Bernoulli

namespace PowerSeries

section Units

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The Bernoulli exponential generating series `bernoulliPowerSeries R` packaged as a unit in
$(R\llbracket X \rrbracket)^\times$, with inverse `Bernoulli.expDivX R`. -/
def bernoulliPowerSeriesUnit : (R⟦X⟧)ˣ where
  val := bernoulliPowerSeries R
  inv := Bernoulli.expDivX R
  val_inv := Bernoulli.bernoulliPowerSeries_mul_expDivX R
  inv_val := Bernoulli.expDivX_mul_bernoulliPowerSeries R

/-- Definitional formula for `PowerSeries.bernoulliPowerSeriesUnit`. -/
theorem bernoulliPowerSeriesUnit_def :
    bernoulliPowerSeriesUnit R =
      ⟨bernoulliPowerSeries R, Bernoulli.expDivX R,
        Bernoulli.bernoulliPowerSeries_mul_expDivX R,
        Bernoulli.expDivX_mul_bernoulliPowerSeries R⟩ :=
  rfl

/-- Underlying power series of `PowerSeries.bernoulliPowerSeriesUnit R`. -/
@[simp, grind =]
theorem val_bernoulliPowerSeriesUnit :
    ((bernoulliPowerSeriesUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = bernoulliPowerSeries R :=
  rfl

end Units

end PowerSeries

namespace Bernoulli

section Units

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The divided exponential power series `Bernoulli.expDivX R` packaged as a unit in
$(R\llbracket X \rrbracket)^\times$, inverse to `PowerSeries.bernoulliPowerSeriesUnit R`. -/
def expDivXUnit : (R⟦X⟧)ˣ where
  val := expDivX R
  inv := bernoulliPowerSeries R
  val_inv := expDivX_mul_bernoulliPowerSeries R
  inv_val := bernoulliPowerSeries_mul_expDivX R

/-- Definitional formula for `Bernoulli.expDivXUnit`. -/
theorem expDivXUnit_def :
    expDivXUnit R =
      ⟨expDivX R, bernoulliPowerSeries R,
        expDivX_mul_bernoulliPowerSeries R,
        bernoulliPowerSeries_mul_expDivX R⟩ :=
  rfl

/-- Underlying power series of `Bernoulli.expDivXUnit R`. -/
@[simp, grind =]
theorem val_expDivXUnit :
    ((expDivXUnit R : (R⟦X⟧)ˣ) : R⟦X⟧) = expDivX R :=
  rfl

/-- The multiplicative inverse of `PowerSeries.bernoulliPowerSeriesUnit R` is
`Bernoulli.expDivXUnit R`. -/
theorem inv_bernoulliPowerSeriesUnit :
    (PowerSeries.bernoulliPowerSeriesUnit R)⁻¹ = expDivXUnit R :=
  Units.ext rfl

/-- The multiplicative inverse of `Bernoulli.expDivXUnit R` is
`PowerSeries.bernoulliPowerSeriesUnit R`. -/
theorem inv_expDivXUnit :
    (expDivXUnit R)⁻¹ = PowerSeries.bernoulliPowerSeriesUnit R :=
  Units.ext rfl

end Units

section GeneralizedNumbers

/-- The $n$-th generalized (Nörlund) Bernoulli number $B_n^{(m)} \in \mathbb{Q}$ of integer order
$m \in \mathbb{Z}$, defined as $n!$ times the coefficient of $X^n$ in
$\bigl(\frac{X}{e^X - 1}\bigr)^m$. At $m = 1$, this agrees with `bernoulli n`
(so $B_1^{(1)} = -1/2$). -/
noncomputable def generalized (m : ℤ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) *
    PowerSeries.coeff n (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧))

/-- Definitional formula for `Bernoulli.generalized`. -/
theorem generalized_def (m : ℤ) (n : ℕ) :
    generalized m n =
      (n.factorial : ℚ) *
        PowerSeries.coeff n
          (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) :=
  rfl

private lemma map_bernoulliPowerSeries {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    PowerSeries.map f (bernoulliPowerSeries R) = bernoulliPowerSeries S := by
  ext n
  simp [bernoulliPowerSeries, RingHom.map_rat_algebraMap]

private lemma unitsMap_bernoulliPowerSeriesUnit {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    Units.map (PowerSeries.map f).toMonoidHom (PowerSeries.bernoulliPowerSeriesUnit R) =
      PowerSeries.bernoulliPowerSeriesUnit S := by
  ext1
  exact map_bernoulliPowerSeries f

/-- Generating series bridge over any commutative $\mathbb{Q}$-algebra $R$:
$[X^n]\bigl(\frac{X}{e^X - 1}\bigr)^m = \frac{B_n^{(m)}}{n!}$ in $R$. -/
theorem coeff_bernoulliPowerSeriesUnit_zpow {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((PowerSeries.bernoulliPowerSeriesUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      algebraMap ℚ R (generalized m n / (n.factorial : ℚ)) := by
  have hmap :
      ((PowerSeries.bernoulliPowerSeriesUnit R ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) =
        PowerSeries.map (algebraMap ℚ R)
          (((PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)) := by
    have hunit :
        Units.map (PowerSeries.map (algebraMap ℚ R)).toMonoidHom
            (PowerSeries.bernoulliPowerSeriesUnit ℚ ^ m) =
          PowerSeries.bernoulliPowerSeriesUnit R ^ m := by
      rw [map_zpow, unitsMap_bernoulliPowerSeriesUnit]
    have hval := congrArg Units.val hunit
    exact hval.symm.trans (Units.coe_map _ _)
  rw [hmap, PowerSeries.coeff_map, generalized_def]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_div_cancel_left₀ _ hfac]

private lemma expDivXUnit_neg_zpow {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℤ) :
    expDivXUnit R ^ (-m) = PowerSeries.bernoulliPowerSeriesUnit R ^ m := by
  rw [← inv_bernoulliPowerSeriesUnit, zpow_neg, inv_zpow, inv_inv]

/-- Generating series bridge for negative integer powers of `Bernoulli.expDivXUnit R` over any
commutative $\mathbb{Q}$-algebra $R$:
$[X^n]\bigl(\frac{e^X - 1}{X}\bigr)^{-m} = \frac{B_n^{(m)}}{n!}$ in $R$. -/
theorem coeff_expDivXUnit_neg_zpow {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℤ) (n : ℕ) :
    PowerSeries.coeff n (((expDivXUnit R ^ (-m) : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      algebraMap ℚ R (generalized m n / (n.factorial : ℚ)) := by
  rw [expDivXUnit_neg_zpow, coeff_bernoulliPowerSeriesUnit_zpow]

private lemma constantCoeff_units_zpow {R : Type*} [CommRing R] (u : (R⟦X⟧)ˣ)
    (hc : PowerSeries.constantCoeff (u : R⟦X⟧) = 1) (m : ℤ) :
    PowerSeries.constantCoeff (((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧)) = 1 := by
  let ψ : (R⟦X⟧)ˣ →* Rˣ := Units.map (PowerSeries.constantCoeff (R := R)).toMonoidHom
  have h1 : ψ u = 1 := Units.ext hc
  have hm : ψ (u ^ m) = 1 := by rw [map_zpow, h1, one_zpow]
  have hval := congrArg Units.val hm
  exact (Units.coe_map _ (u ^ m)).symm.trans hval

private lemma constantCoeff_bernoulliPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (bernoulliPowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [bernoulliPowerSeries]

/-- At degree $n = 0$, the generalized Bernoulli number is $B_0^{(m)} = 1$ for every
$m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem generalized_zero_right (m : ℤ) : generalized m 0 = 1 := by
  rw [generalized_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_units_zpow _ (constantCoeff_bernoulliPowerSeries ℚ) m]

/-- At order $m = 0$, $B_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =]
theorem generalized_zero_left (n : ℕ) : generalized 0 n = if n = 0 then 1 else 0 := by
  rw [generalized_def, zpow_zero, Units.val_one, PowerSeries.coeff_one]
  cases n <;> simp

/-- At order $m = 1$, $B_n^{(1)}$ coincides with the classical Bernoulli number `bernoulli n`. -/
@[simp, grind =]
theorem generalized_one_left (n : ℕ) : generalized 1 n = bernoulli n := by
  rw [generalized_def, zpow_one, PowerSeries.val_bernoulliPowerSeriesUnit]
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [bernoulliPowerSeries, mul_div_cancel₀ _ hfac]

/-- At order $m = -1$, $B_n^{(-1)} = \frac{1}{n + 1}$. -/
@[simp, grind =]
theorem generalized_neg_one_left (n : ℕ) : generalized (-1) n = 1 / (n + 1 : ℚ) := by
  rw [generalized_def, zpow_neg_one, inv_bernoulliPowerSeriesUnit, val_expDivXUnit,
    coeff_expDivX, Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ]
  push_cast
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma coeff_one_units_zpow {R : Type*} [CommRing R] (u : (R⟦X⟧)ˣ)
    (hc : PowerSeries.constantCoeff (u : R⟦X⟧) = 1) (m : ℤ) :
    PowerSeries.coeff 1 (((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      (m : R) * PowerSeries.coeff 1 (u : R⟦X⟧) := by
  refine Int.induction_on m ?_ ?_ ?_
  · simp
  · intro i ih
    let k : ℤ := (i : ℤ)
    change PowerSeries.coeff 1 (((u ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ((k + 1 : ℤ) : R) * PowerSeries.coeff 1 (u : R⟦X⟧)
    rw [zpow_add, zpow_one, Units.val_mul, PowerSeries.coeff_one_mul, ih,
      constantCoeff_units_zpow u hc k, hc, mul_one, mul_one, Int.cast_add, Int.cast_one]
    ring
  · intro i ih
    let k : ℤ := -(i : ℤ)
    change PowerSeries.coeff 1 (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) =
      ((k - 1 : ℤ) : R) * PowerSeries.coeff 1 (u : R⟦X⟧)
    have hmul : (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) * (u : R⟦X⟧) =
        (((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧)) := by
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    have h1 := congrArg (PowerSeries.coeff 1) hmul
    rw [PowerSeries.coeff_one_mul, constantCoeff_units_zpow u hc (k - 1), hc, mul_one, mul_one,
      ih] at h1
    rw [Int.cast_sub, Int.cast_one]
    linear_combination h1

/-- At degree $n = 1$, the generalized Bernoulli number is $B_1^{(m)} = -\frac{m}{2}$ for every
$m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem generalized_one_right (m : ℤ) : generalized m 1 = -(m : ℚ) / 2 := by
  rw [generalized_def, Nat.factorial_one, Nat.cast_one, one_mul,
    coeff_one_units_zpow _ (constantCoeff_bernoulliPowerSeries ℚ) m,
    PowerSeries.val_bernoulliPowerSeriesUnit]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.factorial_one, Nat.cast_one, div_one, bernoulli_one]
  ring

/-- Binomial convolution additivity in the order parameter:
$B_n^{(k + m)} = \sum_{i=0}^n \binom{n}{i} B_i^{(k)} B_{n - i}^{(m)}$ for all
$k, m \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem generalized_add_left (k m : ℤ) (n : ℕ) :
    generalized (k + m) n =
      ∑ i ∈ range (n + 1), (n.choose i : ℚ) * generalized k i * generalized m (n - i) := by
  rw [generalized_def, zpow_add, Units.val_mul, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  dsimp only
  have hle : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [coeff_bernoulliPowerSeriesUnit_zpow, coeff_bernoulliPowerSeriesUnit_zpow,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, Nat.cast_choose ℚ hle]
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hni0 : ((n - i).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
  field_simp

end GeneralizedNumbers

end Bernoulli

namespace PowerSeries

/-- Formal derivative power rule for integer powers of a unit power series $u \in (R\llbracket X
\rrbracket)^\times$: $\frac{\mathrm{d}}{\mathrm{d}X} (u^k) = k u^{k - 1} u'$ for all
$k \in \mathbb{Z}$. -/
theorem derivative_units_zpow {R : Type*} [CommRing R] (u : (R⟦X⟧)ˣ) (k : ℤ) :
    d⁄dX ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧) := by
  refine Int.induction_on k ?_ ?_ ?_
  · simp
  · intro i ih
    let m : ℤ := (i : ℤ)
    change d⁄dX ((u ^ (m + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C ((m + 1 : ℤ) : R) * ((u ^ (m + 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)
    rw [zpow_add, zpow_one, Units.val_mul, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
    have hu : (u : R⟦X⟧) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, mul_comm u, ← zpow_add_one, sub_add_cancel]
    have hsub : ((u ^ (m + 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) = ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [add_sub_cancel_right]
    rw [hsub, Int.cast_add, Int.cast_one, map_add, map_one]
    linear_combination (C (m : R) * d⁄dX (u : R⟦X⟧)) * hu
  · intro i ih
    let m : ℤ := -(i : ℤ)
    change d⁄dX ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      C ((m - 1 : ℤ) : R) * ((u ^ (m - 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧)
    have hmul : (((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧)) * (u : R⟦X⟧) =
        ((u ^ m : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
    have hd := congrArg (PowerSeries.derivative (R := R)) hmul
    rw [Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul] at hd
    have hstep : (u : R⟦X⟧) * d⁄dX ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        C ((m - 1 : ℤ) : R) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * d⁄dX (u : R⟦X⟧) := by
      rw [Int.cast_sub, Int.cast_one, map_sub, map_one]
      linear_combination hd
    have hres := congrArg (((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ·) hstep
    have hinv1 : ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hinv2 : ((u⁻¹ : (R⟦X⟧)ˣ) : R⟦X⟧) * ((u ^ (m - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
        ((u ^ (m - 1 - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
      rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add, add_comm (-1 : ℤ) (m - 1),
        ← sub_eq_add_neg]
    rw [← mul_assoc, hinv1, one_mul] at hres
    rw [hres]
    linear_combination (C ((m - 1 : ℤ) : R) * d⁄dX (u : R⟦X⟧)) * hinv2

end PowerSeries

namespace Bernoulli

section OrderShiftAndStirling

/-- Differential equation satisfied by integer powers of `PowerSeries.bernoulliPowerSeriesUnit R`
over any commutative $\mathbb{Q}$-algebra $R$: for every $k \in \mathbb{Z}$,
$k B(X)^{k + 1} = k(1 - X) B(X)^k - X \frac{\mathrm{d}}{\mathrm{d}X}(B(X)^k)$. -/
theorem intCast_smul_bernoulliPowerSeriesUnit_zpow_add_one (R : Type*) [CommRing R]
    [Algebra ℚ R] (k : ℤ) :
    (k : R) • ((PowerSeries.bernoulliPowerSeriesUnit R ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) =
      (k : R) • (1 - PowerSeries.X) *
          ((PowerSeries.bernoulliPowerSeriesUnit R ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) -
        PowerSeries.X *
          PowerSeries.derivative
            ((PowerSeries.bernoulliPowerSeriesUnit R ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
  let u := PowerSeries.bernoulliPowerSeriesUnit R
  have hsq : (u : R⟦X⟧) * (u : R⟦X⟧) =
      (1 - PowerSeries.X) * (u : R⟦X⟧) -
        PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) := by
    simpa [u] using PowerSeries.bernoulliPowerSeries_sq R
  have hmul : PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧) =
      (1 - PowerSeries.X) * (u : R⟦X⟧) - (u : R⟦X⟧) * (u : R⟦X⟧) := by
    linear_combination hsq
  have h1 : ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧) =
      ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [← Units.val_mul, ← zpow_add_one, sub_add_cancel]
  have h2 : ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * ((u : R⟦X⟧) * (u : R⟦X⟧)) =
      ((u ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧) := by
    rw [← mul_assoc, h1, ← Units.val_mul, ← zpow_add_one]
  rw [PowerSeries.derivative_units_zpow u k, PowerSeries.smul_eq_C_mul,
    PowerSeries.smul_eq_C_mul]
  calc
    PowerSeries.C (k : R) * ((u ^ (k + 1) : (R⟦X⟧)ˣ) : R⟦X⟧)
        = PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
            ((u : R⟦X⟧) * (u : R⟦X⟧)) := by rw [← h2]; ring
    _ = PowerSeries.C (k : R) * (1 - PowerSeries.X) *
            (((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) * (u : R⟦X⟧)) -
          PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
            (PowerSeries.X * PowerSeries.derivative (u : R⟦X⟧)) := by
          rw [hmul]; ring
    _ = PowerSeries.C (k : R) * (1 - PowerSeries.X) * ((u ^ k : (R⟦X⟧)ˣ) : R⟦X⟧) -
          PowerSeries.X *
            (PowerSeries.C (k : R) * ((u ^ (k - 1) : (R⟦X⟧)ˣ) : R⟦X⟧) *
              PowerSeries.derivative (u : R⟦X⟧)) := by
          rw [h1]; ring

/-- Nörlund's order-shift differential recurrence: for every nonzero $k \in \mathbb{Z}$ and
every $n \in \mathbb{N}$,
$B_n^{(k + 1)} = \left(1 - \frac{n}{k}\right) B_n^{(k)} - n B_{n - 1}^{(k)}$. -/
theorem generalized_succ_order {k : ℤ} (hk : k ≠ 0) (n : ℕ) :
    generalized (k + 1) n =
      (1 - (n : ℚ) / k) * generalized k n - (n : ℚ) * generalized k (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hcoeff := congrArg (PowerSeries.coeff (m + 1))
      (intCast_smul_bernoulliPowerSeriesUnit_zpow_add_one ℚ k)
    simp only [smul_mul_assoc, sub_mul, one_mul, map_sub, PowerSeries.coeff_smul, smul_eq_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hcoeff
    rw [coeff_bernoulliPowerSeriesUnit_zpow, coeff_bernoulliPowerSeriesUnit_zpow,
      coeff_bernoulliPowerSeriesUnit_zpow, Algebra.algebraMap_self, RingHom.id_apply,
      RingHom.id_apply, RingHom.id_apply] at hcoeff
    have hk0 : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hfac] at hcoeff
    rw [Nat.add_sub_cancel]
    push_cast at hcoeff ⊢
    field_simp [hk0, hm0] at hcoeff ⊢
    linarith

/-- Multiplication of powers: $X^k \bigl(\frac{e^X - 1}{X}\bigr)^k = (e^X - 1)^k$ in
$R\llbracket X \rrbracket$. -/
theorem X_pow_mul_expDivX_pow (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ k * expDivX R ^ k = (PowerSeries.exp R - 1) ^ k := by
  rw [← mul_pow, X_mul_expDivX]

/-- Stirling bridge for negative integer orders: for all $k, n \in \mathbb{N}$,
$\binom{n + k}{k} B_n^{(-k)} = \genfrac{\{}{\}}{0pt}{}{n + k}{k}$. -/
theorem choose_mul_generalized_neg_eq_stirlingSecond (k n : ℕ) :
    ((n + k).choose k : ℚ) * generalized (-(k : ℤ)) n =
      (Nat.stirlingSecond (n + k) k : ℚ) := by
  have hps :
      (PowerSeries.X : ℚ⟦X⟧) ^ k * expDivX ℚ ^ k =
        (k.factorial : ℚ) • PowerSeries.stirlingSecondPow ℚ k := by
    rw [X_pow_mul_expDivX_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  have hc := congrArg (PowerSeries.coeff (n + k)) hps
  have hexp : expDivX ℚ ^ k = ((expDivXUnit ℚ ^ (k : ℤ) : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, val_expDivXUnit]
  have hneg : expDivXUnit ℚ ^ (k : ℤ) = PowerSeries.bernoulliPowerSeriesUnit ℚ ^ (-(k : ℤ)) := by
    simpa [neg_neg] using expDivXUnit_neg_zpow (R := ℚ) (-(k : ℤ))
  rw [PowerSeries.coeff_X_pow_mul, hexp, hneg, coeff_bernoulliPowerSeriesUnit_zpow,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at hc
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n + k).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k))
  rw [Nat.cast_choose ℚ (Nat.le_add_left k n), Nat.add_sub_cancel]
  have hmul := congrArg (· * (((n + k).factorial : ℚ) / (k.factorial : ℚ))) hc
  field_simp [hn0, hk0, hnk0] at hmul ⊢
  linarith

end OrderShiftAndStirling

section Witnesses

/-- Concrete evaluation at order $2$, degree $2$: $B_2^{(2)} = \frac{5}{6}$. -/
theorem generalized_two_two : generalized 2 2 = 5 / 6 := by
  have h := generalized_succ_order (k := 1) one_ne_zero 2
  norm_num [bernoulli_two, bernoulli_one] at h
  exact h

/-- Concrete evaluation at order $-2$, degree $2$: $B_2^{(-2)} = \frac{7}{6}$. -/
theorem generalized_neg_two_two : generalized (-2) 2 = 7 / 6 := by
  have h := choose_mul_generalized_neg_eq_stirlingSecond 2 2
  have hst : Nat.stirlingSecond 4 2 = 7 := by decide
  have hch : (4 : ℕ).choose 2 = 6 := by decide
  norm_num [hst, hch] at h
  linarith

/-- Concrete evaluation at order $2$, degree $4$: $B_4^{(2)} = \frac{1}{10}$. -/
theorem generalized_two_four : generalized 2 4 = 1 / 10 := by
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have h := generalized_succ_order (k := 1) one_ne_zero 4
  norm_num [hb3, hb4] at h
  exact h

/-- Non-vacuity witness distinguishing positive and negative generalized Bernoulli orders:
$B_2^{(2)} \ne B_2^{(-2)}$. -/
theorem generalized_two_two_ne_neg_two_two : generalized 2 2 ≠ generalized (-2) 2 := by
  rw [generalized_two_two, generalized_neg_two_two]
  norm_num

end Witnesses

end Bernoulli
