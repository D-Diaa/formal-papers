module

public import PaperLib.NumberTheory.JensenPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import PaperLib.Analysis.OrthogonalPolynomials.HermiteZeros
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Finite Differences, Appell Polynomials, and Scaled Hermite Polynomials

This module develops the algebraic and generating-function foundations for Appell--Jensen
polynomials $H_{F, m}(X)$ and the monic Gaussian-scaled Hermite polynomials $H_d(X)$:

1. **Finite-difference vanishing and leading factorial law
   (`sum_alternating_choose_add_pow_eq_zero`, `sum_alternating_choose_add_pow_self`)**:
   For every $k, m, i \in \mathbb{N}$,
   $$\sum_{r=0}^m (-1)^r \binom{m}{r} (k + r)^i =
     \begin{cases} 0 & \text{if } i < m, \\ (-1)^m m! & \text{if } i = m. \end{cases}$$
2. **Appell polynomials (`Polynomial.appellJensenPoly`)**:
   For $F(t) = \sum_{i \ge 0} c_i t^i \in R\llbracket t \rrbracket$,
   $H_{F, m}(X) = m! \sum_{k=0}^m (-1)^{m-k} c_{m-k} X^k / k!$ satisfies the formal generating
   identity $F(-t)\,e^{X t} = \sum_{m \ge 0} H_{F, m}(X) t^m / m!$.
3. **Scaled Hermite polynomials (`Polynomial.jensenHermite`)**:
   Specializing to $F(t) = e^{-t^2}$ gives the monic orthogonal polynomials
   $H_d(X) = (\sqrt{2})^d \mathrm{He}_d(X / \sqrt{2})$ with convergent generating series
   $\sum_{d=0}^\infty H_d(x) t^d / d! = e^{-t^2 + x t}$, degree $d$, separability, and
   hyperbolicity.

## Main declarations

- `Polynomial.sum_alternating_choose_add_pow_eq_zero`,
  `Polynomial.sum_alternating_choose_add_pow_self`
- `Polynomial.appellJensenPoly`, `Polynomial.appellJensenPoly_def`,
  `Polynomial.powerSeries_mul_exp_eq_appellJensenPoly`
- `Polynomial.gaussianPowerSeries`, `Polynomial.jensenHermite`, `Polynomial.jensenHermite_def`,
  `Polynomial.appellJensenPoly_gaussianPowerSeries_eq_jensenHermite`
- `Polynomial.hasSum_jensenHermite_generating`, `Polynomial.isHyperbolic_jensenHermite`,
  `Polynomial.separable_jensenHermite`
-/

@[expose] public section

open Finset
open scoped Nat Polynomial

namespace Polynomial

/-! ### 1. Alternating Binomial Finite-Difference Identities -/

private lemma sum_alternating_choose_succ {R : Type*} [CommRing R] (f : ℕ → R) (k m : ℕ) :
    (∑ r ∈ Finset.range (m + 2), (-1 : R) ^ r * ((m + 1).choose r : R) * f (k + r)) =
      (∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * (m.choose r : R) * f (k + r)) -
        ∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * (m.choose r : R) * f (k + 1 + r) := by
  have hlhs : (∑ r ∈ Finset.range (m + 2), (-1 : R) ^ r * ((m + 1).choose r : R) * f (k + r)) =
      (∑ r ∈ Finset.range m,
        (-1 : R) ^ (r + 1) * (((m + 1).choose (r + 1) : ℕ) : R) * f (k + (r + 1))) +
      (-1 : R) ^ (m + 1) * f (k + (m + 1)) + f k := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, mul_one,
      add_zero]
  have hrhs1 : (∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * (m.choose r : R) * f (k + r)) =
      (∑ r ∈ Finset.range m,
        (-1 : R) ^ (r + 1) * ((m.choose (r + 1) : ℕ) : R) * f (k + (r + 1))) + f k := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero]
  have hrhs2 : (∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * (m.choose r : R) * f (k + 1 + r)) =
      (∑ r ∈ Finset.range m, (-1 : R) ^ r * (m.choose r : R) * f (k + 1 + r)) +
        (-1 : R) ^ m * f (k + 1 + m) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  have hmid : (∑ r ∈ Finset.range m,
      (-1 : R) ^ (r + 1) * (((m + 1).choose (r + 1) : ℕ) : R) * f (k + (r + 1))) =
      (∑ r ∈ Finset.range m,
        (-1 : R) ^ (r + 1) * ((m.choose (r + 1) : ℕ) : R) * f (k + (r + 1))) -
      ∑ r ∈ Finset.range m,
        (-1 : R) ^ r * ((m.choose r : ℕ) : R) * f (k + 1 + r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.choose_succ_succ m r]
    push_cast
    rw [show k + (r + 1) = k + 1 + r by omega, pow_succ]
    ring
  rw [hlhs, hrhs1, hrhs2, hmid, show k + (m + 1) = k + 1 + m by omega, pow_succ]
  ring

/-- Vanishing of the $m$-th alternating binomial difference of $(k + r)^i$ whenever $i < m$. -/
theorem sum_alternating_choose_add_pow_eq_zero {R : Type*} [CommRing R] (k : ℕ)
    {m i : ℕ} (him : i < m) :
    (∑ r ∈ Finset.range (m + 1),
      (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ i) = 0 := by
  induction m generalizing k i with
  | zero => omega
  | succ m ih =>
    rw [sum_alternating_choose_succ (fun n : ℕ ↦ (n : R) ^ i) k m]
    rcases Nat.eq_zero_or_pos i with rfl | _hi_pos
    · simp
    · have hexpand : ∀ r : ℕ, ((k + r : ℕ) : R) ^ i - ((k + 1 + r : ℕ) : R) ^ i =
          - ∑ s ∈ Finset.range i, (i.choose s : R) * ((k + r : ℕ) : R) ^ s := by
        intro r
        have hbin := add_pow ((k + r : ℕ) : R) (1 : R) i
        rw [Finset.sum_range_succ] at hbin
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hbin
        have hcomm : (∑ x ∈ Finset.range i, ((k + r : ℕ) : R) ^ x * (i.choose x : R)) =
            ∑ s ∈ Finset.range i, (i.choose s : R) * ((k + r : ℕ) : R) ^ s :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hcomm] at hbin
        have hk1 : ((k + 1 + r : ℕ) : R) = ((k + r : ℕ) : R) + 1 := by push_cast; ring
        rw [hk1, hbin]
        ring
      rw [← Finset.sum_sub_distrib]
      have hrew : (∑ r ∈ Finset.range (m + 1),
          ((-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ i -
            (-1 : R) ^ r * (m.choose r : R) * ((k + 1 + r : ℕ) : R) ^ i)) =
          - ∑ s ∈ Finset.range i, (i.choose s : R) *
              ∑ r ∈ Finset.range (m + 1),
                (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ s := by
        have h1 : ∀ r ∈ Finset.range (m + 1),
            (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ i -
              (-1 : R) ^ r * (m.choose r : R) * ((k + 1 + r : ℕ) : R) ^ i =
            - ∑ s ∈ Finset.range i,
                (i.choose s : R) * ((-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ s) := by
          intro r _
          calc
            (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ i -
                (-1 : R) ^ r * (m.choose r : R) * ((k + 1 + r : ℕ) : R) ^ i
              = (-1 : R) ^ r * (m.choose r : R) *
                  (((k + r : ℕ) : R) ^ i - ((k + 1 + r : ℕ) : R) ^ i) := by ring
            _ = (-1 : R) ^ r * (m.choose r : R) *
                  (- ∑ s ∈ Finset.range i, (i.choose s : R) * ((k + r : ℕ) : R) ^ s) := by
                rw [hexpand r]
            _ = - ∑ s ∈ Finset.range i,
                  (i.choose s : R) *
                    ((-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ s) := by
                rw [mul_neg, neg_inj, Finset.mul_sum]
                exact Finset.sum_congr rfl fun s _ ↦ by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hrew, neg_eq_zero]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsm : s < m := lt_of_lt_of_le (Finset.mem_range.mp hs) (Nat.lt_succ_iff.mp him)
      rw [ih k hsm, mul_zero]

/-- Leading factorial value of the $m$-th alternating binomial difference of $(k + r)^m$:
$\sum_{r=0}^m (-1)^r \binom{m}{r} (k + r)^m = (-1)^m m!$. -/
theorem sum_alternating_choose_add_pow_self {R : Type*} [CommRing R] (k m : ℕ) :
    (∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ m) =
      (-1 : R) ^ m * (m.factorial : R) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [sum_alternating_choose_succ (fun n : ℕ ↦ (n : R) ^ (m + 1)) k m, ← Finset.sum_sub_distrib]
    have hexpand : ∀ r : ℕ, ((k + r : ℕ) : R) ^ (m + 1) - ((k + 1 + r : ℕ) : R) ^ (m + 1) =
        - ∑ s ∈ Finset.range (m + 1), ((m + 1).choose s : R) * ((k + r : ℕ) : R) ^ s := by
      intro r
      have hbin := add_pow ((k + r : ℕ) : R) (1 : R) (m + 1)
      rw [Finset.sum_range_succ] at hbin
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hbin
      have hcomm : (∑ x ∈ Finset.range (m + 1),
          ((k + r : ℕ) : R) ^ x * ((m + 1).choose x : R)) =
          ∑ s ∈ Finset.range (m + 1), ((m + 1).choose s : R) * ((k + r : ℕ) : R) ^ s :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm] at hbin
      have hk1 : ((k + 1 + r : ℕ) : R) = ((k + r : ℕ) : R) + 1 := by push_cast; ring
      rw [hk1, hbin]
      ring
    have hrew : (∑ r ∈ Finset.range (m + 1),
        ((-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ (m + 1) -
          (-1 : R) ^ r * (m.choose r : R) * ((k + 1 + r : ℕ) : R) ^ (m + 1))) =
        - ∑ s ∈ Finset.range (m + 1), ((m + 1).choose s : R) *
            ∑ r ∈ Finset.range (m + 1),
              (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ s := by
      have h1 : ∀ r ∈ Finset.range (m + 1),
          (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ (m + 1) -
            (-1 : R) ^ r * (m.choose r : R) * ((k + 1 + r : ℕ) : R) ^ (m + 1) =
          - ∑ s ∈ Finset.range (m + 1),
              ((m + 1).choose s : R) *
                ((-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ s) := by
        intro r _
        calc
          (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ (m + 1) -
              (-1 : R) ^ r * (m.choose r : R) * ((k + 1 + r : ℕ) : R) ^ (m + 1)
            = (-1 : R) ^ r * (m.choose r : R) *
                (((k + r : ℕ) : R) ^ (m + 1) - ((k + 1 + r : ℕ) : R) ^ (m + 1)) := by ring
          _ = (-1 : R) ^ r * (m.choose r : R) *
                (- ∑ s ∈ Finset.range (m + 1),
                  ((m + 1).choose s : R) * ((k + r : ℕ) : R) ^ s) := by rw [hexpand r]
          _ = - ∑ s ∈ Finset.range (m + 1),
                ((m + 1).choose s : R) *
                  ((-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ s) := by
              rw [mul_neg, neg_inj, Finset.mul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, neg_inj, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hrew, Finset.sum_range_succ]
    have hzero : ∑ s ∈ Finset.range m, ((m + 1).choose s : R) *
        ∑ r ∈ Finset.range (m + 1),
          (-1 : R) ^ r * (m.choose r : R) * ((k + r : ℕ) : R) ^ s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [sum_alternating_choose_add_pow_eq_zero k (Finset.mem_range.mp hs), mul_zero]
    have hch_m1 : (m + 1).choose m = m + 1 := by
      have hsub1 : m + 1 - m = 1 := by omega
      rw [← Nat.choose_symm (Nat.le_succ m), hsub1, Nat.choose_one_right]
    rw [hzero, zero_add, hch_m1, ih k, Nat.factorial_succ, pow_succ]
    push_cast
    ring

/-! ### 2. Appell Polynomials $H_{F, m}(X)$ and Scaled Hermite Polynomials $H_d(X)$ -/

/-- **Appell--Jensen polynomial** $H_{F, m}(X) \in R[X]$ attached to a formal power series
$F(t) = \sum_{i=0}^\infty c_i t^i$ over a commutative $\mathbb{Q}$-algebra $R$:
$$H_{F, m}(X) := m! \sum_{k=0}^m (-1)^{m - k} c_{m - k} \frac{X^k}{k!}.$$ -/
noncomputable def appellJensenPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries R) (m : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (m + 1),
    monomial k ((m.factorial : R) * (-1 : R) ^ (m - k) * PowerSeries.coeff (m - k) F *
      algebraMap ℚ R (1 / (k.factorial : ℚ)))

/-- Definitional unfolding of `Polynomial.appellJensenPoly`. -/
theorem appellJensenPoly_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries R) (m : ℕ) :
    appellJensenPoly F m =
      ∑ k ∈ Finset.range (m + 1),
        monomial k ((m.factorial : R) * (-1 : R) ^ (m - k) * PowerSeries.coeff (m - k) F *
          algebraMap ℚ R (1 / (k.factorial : ℚ))) :=
  rfl

/-- Coefficient formula for `appellJensenPoly`: for $k \le m$,
$[X^k] H_{F, m}(X) = \frac{m!}{k!} (-1)^{m - k} c_{m - k}$. -/
theorem coeff_appellJensenPoly {R : Type*} [Field R] [CharZero R]
    (F : PowerSeries R) (m k : ℕ) :
    (appellJensenPoly F m).coeff k =
      if k ≤ m then
        ((m.factorial : R) / (k.factorial : R)) * (-1 : R) ^ (m - k) *
          PowerSeries.coeff (m - k) F
      else 0 := by
  rw [appellJensenPoly_def, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  split_ifs with hkm
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, one_div, map_inv₀, map_natCast]
      ring
    · intro b _ hbk; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hbk h)
    · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)))
  · refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun _hbk ↦ ?_
    have := Finset.mem_range.mp hb
    omega

theorem natDegree_appellJensenPoly_le {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries R) (m : ℕ) :
    (appellJensenPoly F m).natDegree ≤ m := by
  rw [appellJensenPoly_def]
  refine natDegree_sum_le_of_forall_le (Finset.range (m + 1)) _ fun k hk ↦ ?_
  exact natDegree_monomial_le _ |>.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- **Appell Formal Generating Function Identity**: in $R\llbracket t \rrbracket$,
$$F(-t)\,e^{x t} = \sum_{m=0}^\infty H_{F, m}(x)\,\frac{t^m}{m!}.$$ -/
theorem powerSeries_mul_exp_eq_appellJensenPoly {R : Type*} [Field R] [CharZero R]
    (F : PowerSeries R) (x : R) :
    PowerSeries.rescale (-1 : R) F * PowerSeries.rescale x (PowerSeries.exp R) =
      PowerSeries.mk fun m ↦ (appellJensenPoly F m).eval x / (m.factorial : R) := by
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hfact_ne : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [appellJensenPoly_def, eval_finsetSum]
  simp only [eval_monomial, one_div, map_inv₀, map_natCast]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  have hsum : (∑ k ∈ Finset.range (m + 1),
      (m.factorial : R) * (-1 : R) ^ (m - k) * (PowerSeries.coeff (m - k) F) *
        ((k.factorial : R)⁻¹) * x ^ k) / (m.factorial : R) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ (m - k) * (PowerSeries.coeff (m - k) F) * ((k.factorial : R)⁻¹ * x ^ k) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hfact_ne]
  rw [hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Nat.succ_sub_one]
  have hsub : m - (m - k) = k := Nat.sub_sub_self hkm
  rw [hsub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [one_div, map_inv₀, map_natCast]
  ring

/-- The formal Gaussian power series $F_{\mathrm{Gauss}}(t) = e^{-t^2} =
\sum_{r=0}^\infty \frac{(-1)^r}{r!} t^{2 r}$ over a field of characteristic zero. -/
noncomputable def gaussianPowerSeries (R : Type*) [Field R] : PowerSeries R :=
  PowerSeries.mk fun i ↦
    if Even i then (-1 : R) ^ (i / 2) / ((i / 2).factorial : R) else 0

/-- Definitional unfolding of `Polynomial.gaussianPowerSeries`. -/
theorem gaussianPowerSeries_def (R : Type*) [Field R] :
    gaussianPowerSeries R =
      PowerSeries.mk fun i ↦
        if Even i then (-1 : R) ^ (i / 2) / ((i / 2).factorial : R) else 0 :=
  rfl

@[simp]
theorem coeff_gaussianPowerSeries (R : Type*) [Field R] (i : ℕ) :
    PowerSeries.coeff i (gaussianPowerSeries R) =
      if Even i then (-1 : R) ^ (i / 2) / ((i / 2).factorial : R) else 0 :=
  PowerSeries.coeff_mk i _

/-- **Gaussian-Scaled Monic Hermite Polynomial** $H_d(X) \in \mathbb{R}[X]$, normalized by
$\sum_{d=0}^\infty H_d(X) \frac{t^d}{d!} = e^{-t^2 + X t}$:
$$H_d(X) = (\sqrt{2})^d \, \mathrm{He}_d\!\left(\frac{X}{\sqrt{2}}\right).$$ -/
noncomputable def jensenHermite (d : ℕ) : ℝ[X] :=
  C ((Real.sqrt 2) ^ d) * (TauCeti.hermiteℝ d).comp (C (1 / Real.sqrt 2) * X)

/-- Definitional unfolding of `Polynomial.jensenHermite`. -/
theorem jensenHermite_def (d : ℕ) :
    jensenHermite d =
      C ((Real.sqrt 2) ^ d) * (TauCeti.hermiteℝ d).comp (C (1 / Real.sqrt 2) * X) :=
  rfl

/-- Pointwise evaluation of `jensenHermite` via probabilists' `TauCeti.hermiteℝ`. -/
theorem eval_jensenHermite (d : ℕ) (x : ℝ) :
    (jensenHermite d).eval x =
      (Real.sqrt 2) ^ d * (TauCeti.hermiteℝ d).eval (x / Real.sqrt 2) := by
  rw [jensenHermite_def, eval_mul, eval_C, eval_comp]
  simp [div_eq_inv_mul]

/-- Explicit closed-form sum expansion of `jensenHermite`:
$$H_d(X) = \sum_{r=0}^{\lfloor d / 2 \rfloor}
  \frac{(-1)^r\, d!}{r!\, (d - 2 r)!}\, X^{d - 2 r}.$$ -/
theorem jensenHermite_eq_sum (d : ℕ) :
    jensenHermite d =
      ∑ r ∈ Finset.range (d / 2 + 1),
        C ((-1 : ℝ) ^ r * (d.factorial : ℝ) /
            ((r.factorial : ℝ) * ((d - 2 * r).factorial : ℝ))) *
          X ^ (d - 2 * r) := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs2_ne : Real.sqrt 2 ≠ 0 := hs2_pos.ne'
  rw [jensenHermite_def, hermiteℝ_eq_sum d, sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrd : 2 * r ≤ d := by
    have := Finset.mem_range.mp hr
    omega
  simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, C_pow]
  have hpow_s2 : (Real.sqrt 2) ^ d * (1 / Real.sqrt 2) ^ (d - 2 * r) = (2 : ℝ) ^ r := by
    have h1 : (Real.sqrt 2) ^ (d - 2 * r) * (1 / Real.sqrt 2) ^ (d - 2 * r) = 1 := by
      rw [← mul_pow, mul_one_div_cancel hs2_ne, one_pow]
    have h2 : (Real.sqrt 2) ^ (2 * r) = (2 : ℝ) ^ r := by
      rw [pow_mul, Real.sq_sqrt two_pos.le]
    have hsplit : (Real.sqrt 2) ^ d = (Real.sqrt 2) ^ (d - 2 * r) * (Real.sqrt 2) ^ (2 * r) := by
      rw [← pow_add, Nat.sub_add_cancel hrd]
    calc
      (Real.sqrt 2) ^ d * (1 / Real.sqrt 2) ^ (d - 2 * r)
        = ((Real.sqrt 2) ^ (d - 2 * r) * (1 / Real.sqrt 2) ^ (d - 2 * r)) *
            (Real.sqrt 2) ^ (2 * r) := by rw [hsplit]; ring
      _ = (2 : ℝ) ^ r := by rw [h1, one_mul, h2]
  have hdf_gen : ∀ n : ℕ, ((2 * n - 1)‼ : ℕ) * (2 ^ n * n.factorial) = (2 * n).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      calc
        ((2 * (m + 1) - 1)‼ : ℕ) * (2 ^ (m + 1) * (m + 1).factorial)
          = (2 * m + 1) * (2 * m + 2) * (((2 * m - 1)‼ : ℕ) * (2 ^ m * m.factorial)) := by
              rw [hsub, Nat.doubleFactorial_add_one, pow_succ, Nat.factorial_succ m]
              ring
        _ = (2 * m + 1) * (2 * m + 2) * (2 * m).factorial := by rw [ihm]
        _ = (2 * (m + 1)).factorial := by
              rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
                Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m)]
              ring
  have hdf := hdf_gen r
  have hcomb : (d.choose (2 * r) : ℝ) * ((2 * r - 1)‼ : ℝ) * (2 : ℝ) ^ r =
      (d.factorial : ℝ) / ((r.factorial : ℝ) * ((d - 2 * r).factorial : ℝ)) := by
    have hch := Nat.choose_mul_factorial_mul_factorial hrd
    have hchR : (d.choose (2 * r) : ℝ) * ((2 * r).factorial : ℝ) *
        ((d - 2 * r).factorial : ℝ) = (d.factorial : ℝ) := by exact_mod_cast hch
    have hdfR : ((2 * r - 1)‼ : ℝ) * ((2 : ℝ) ^ r * (r.factorial : ℝ)) =
        ((2 * r).factorial : ℝ) := by exact_mod_cast hdf
    have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hsub_ne : ((d - 2 * r).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff (mul_ne_zero hrf_ne hsub_ne)]
    calc
      (d.choose (2 * r) : ℝ) * ((2 * r - 1)‼ : ℝ) * (2 : ℝ) ^ r *
          ((r.factorial : ℝ) * ((d - 2 * r).factorial : ℝ))
        = (d.choose (2 * r) : ℝ) *
            (((2 * r - 1)‼ : ℝ) * ((2 : ℝ) ^ r * (r.factorial : ℝ))) *
            ((d - 2 * r).factorial : ℝ) := by ring
      _ = (d.factorial : ℝ) := by rw [hdfR, hchR]
  calc
    C (Real.sqrt 2) ^ d *
        (C ((-1 : ℝ) ^ r * (d.choose (2 * r) : ℝ) * ((2 * r - 1)‼ : ℝ)) *
          (C (1 / Real.sqrt 2) ^ (d - 2 * r) * X ^ (d - 2 * r)))
      = C ((-1 : ℝ) ^ r *
          ((d.choose (2 * r) : ℝ) * ((2 * r - 1)‼ : ℝ) *
            ((Real.sqrt 2) ^ d * (1 / Real.sqrt 2) ^ (d - 2 * r)))) * X ^ (d - 2 * r) := by
          simp only [← C_pow, ← mul_assoc, ← C_mul]
          congr 2; ring
    _ = C ((-1 : ℝ) ^ r * (d.factorial : ℝ) /
          ((r.factorial : ℝ) * ((d - 2 * r).factorial : ℝ))) * X ^ (d - 2 * r) := by
          rw [hpow_s2, hcomb, mul_div_assoc]

/-- `jensenHermite d` coincides with the Appell polynomial $H_{F, d}$ for $F(t) = e^{-t^2}$. -/
theorem appellJensenPoly_gaussianPowerSeries_eq_jensenHermite (d : ℕ) :
    appellJensenPoly (gaussianPowerSeries ℝ) d = jensenHermite d := by
  ext k
  rw [coeff_appellJensenPoly, jensenHermite_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hkd : k ≤ d
  · simp only [hkd, ↓reduceIte, coeff_gaussianPowerSeries]
    by_cases hev : Even (d - k)
    · simp only [hev, ↓reduceIte]
      obtain ⟨r, hr⟩ := hev
      have hrd : r ≤ d / 2 := by omega
      have hkr : k = d - 2 * r := by omega
      rw [Finset.sum_eq_single r]
      · have hsub2r : d - (d - 2 * r) = 2 * r := by omega
        have hdiv2 : (2 * r) / 2 = r := by omega
        simp only [hkr, ↓reduceIte, mul_one, hsub2r, hdiv2]
        have hrf_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hkf_ne : ((d - 2 * r).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpow_even : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
        rw [hpow_even]
        field_simp [hrf_ne, hkf_ne]
      · intro b hb _hbr
        have hbd : 2 * b ≤ d := by
          have := Finset.mem_range.mp hb
          omega
        have hne : k ≠ d - 2 * b := by omega
        simp [hne]
      · intro hr_not
        exact False.elim (hr_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hrd)))
    · simp only [hev, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have _hrd : 2 * r ≤ d := by
        have := Finset.mem_range.mp hr
        omega
      have hne : k ≠ d - 2 * r := by
        intro heq
        apply hev
        exact ⟨r, by omega⟩
      simp [hne]
  · simp only [hkd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : k ≠ d - 2 * r := by omega
    simp [hne]

@[simp]
theorem jensenHermite_zero : jensenHermite 0 = 1 := by
  rw [jensenHermite_eq_sum]
  simp

@[simp]
theorem jensenHermite_one : jensenHermite 1 = X := by
  rw [jensenHermite_eq_sum]
  simp

theorem jensenHermite_two : jensenHermite 2 = X ^ 2 - C 2 := by
  rw [jensenHermite_eq_sum]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  ext k
  rcases k with _ | _ | _ | k
  · norm_num
  · simp
  · norm_num
  · simp [coeff_X_pow]

theorem jensenHermite_three : jensenHermite 3 = X ^ 3 - C 6 * X := by
  rw [jensenHermite_eq_sum]
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  ext k
  rcases k with _ | _ | _ | _ | k
  · simp
  · norm_num
  · simp
  · norm_num
  · simp [coeff_X_pow]

@[simp]
theorem natDegree_jensenHermite (d : ℕ) : (jensenHermite d).natDegree = d := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [jensenHermite_def, natDegree_C_mul (pow_ne_zero d hs2_ne), natDegree_comp,
    natDegree_hermiteℝ, natDegree_C_mul_X _ (one_div_ne_zero hs2_ne), mul_one]

theorem monic_jensenHermite (d : ℕ) : (jensenHermite d).Monic := by
  rw [Monic, leadingCoeff, natDegree_jensenHermite, jensenHermite_eq_sum, finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp [Nat.factorial_ne_zero d]
  · intro r hr hr0
    have _hrd : 2 * r ≤ d := by
      have := Finset.mem_range.mp hr
      omega
    have hne : d ≠ d - 2 * r := by omega
    simp [hne]
  · simp

theorem jensenHermite_ne_zero (d : ℕ) : jensenHermite d ≠ 0 :=
  (monic_jensenHermite d).ne_zero

/-- Every scaled Hermite polynomial $H_d(X)$ is hyperbolic. -/
theorem isHyperbolic_jensenHermite (d : ℕ) : (jensenHermite d).IsHyperbolic := by
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hH : (TauCeti.hermiteℝ d).IsHyperbolic :=
    isHyperbolic_iff_ne_zero_and_splits.mpr ⟨hermiteℝ_ne_zero d, splits_hermiteℝ d⟩
  have hcomp := hH.comp_affine (a := 1 / Real.sqrt 2) (b := 0) (one_div_ne_zero hs2_ne)
  have hsm := hcomp.smul (pow_ne_zero d hs2_ne)
  simpa [jensenHermite_def, smul_eq_C_mul] using hsm

/-- Every scaled Hermite polynomial $H_d(X)$ is separable (all $d$ real roots are simple). -/
theorem separable_jensenHermite (d : ℕ) : (jensenHermite d).Separable := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hhyp := isHyperbolic_jensenHermite d
  have hsplits := (isHyperbolic_iff_ne_zero_and_splits.mp hhyp).2
  rw [← nodup_roots_iff_of_splits (jensenHermite_ne_zero d) hsplits,
    ← Multiset.toFinset_card_eq_card_iff_nodup, splits_iff_card_roots.mp hsplits,
    natDegree_jensenHermite]
  let rt : Fin d → ℝ := fun k ↦ Real.sqrt 2 * probabilistsHermiteZero d k
  have hrt_inj : Function.Injective rt := fun i j hij ↦
    (strictMono_probabilistsHermiteZero d).injective (mul_left_cancel₀ hs2_pos.ne' hij)
  have hsub : Finset.image rt Finset.univ ⊆ (jensenHermite d).roots.toFinset := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨k, _, rfl⟩ := hy
    rw [Multiset.mem_toFinset, mem_roots (jensenHermite_ne_zero d), IsRoot.def,
      eval_jensenHermite]
    have hdiv : Real.sqrt 2 * probabilistsHermiteZero d k / Real.sqrt 2 =
        probabilistsHermiteZero d k := mul_div_cancel_left₀ _ hs2_pos.ne'
    rw [hdiv, eval_probabilistsHermiteZero, mul_zero]
  have hle1 : d ≤ (jensenHermite d).roots.toFinset.card := by
    calc
      d = (Finset.image rt Finset.univ).card := by
          rw [Finset.card_image_of_injective _ hrt_inj, Finset.card_fin]
      _ ≤ (jensenHermite d).roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : (jensenHermite d).roots.toFinset.card ≤ d := by
    calc
      (jensenHermite d).roots.toFinset.card ≤ (jensenHermite d).roots.card :=
        Multiset.toFinset_card_le _
      _ = d := by rw [splits_iff_card_roots.mp hsplits, natDegree_jensenHermite]
  omega

/-- **Convergent Exponential Generating Series of $H_d(X)$**:
$$\sum_{d=0}^\infty H_d(x)\,\frac{t^d}{d!} = e^{-t^2 + x t} \qquad (x, t \in \mathbb{R}).$$ -/
theorem hasSum_jensenHermite_generating (x t : ℝ) :
    HasSum (fun d : ℕ ↦ (jensenHermite d).eval x * t ^ d / (d.factorial : ℝ))
      (Real.exp (-t ^ 2 + x * t)) := by
  let a : ℕ → ℝ := fun i ↦
    if Even i then (-1 : ℝ) ^ (i / 2) * t ^ i / ((i / 2).factorial : ℝ) else 0
  let b : ℕ → ℝ := fun k ↦ (x * t) ^ k / (k.factorial : ℝ)
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun r₁ r₂ h ↦ by
    have h' : 2 * r₁ = 2 * r₂ := h
    omega
  have ha_sum : HasSum a (Real.exp (-t ^ 2)) := by
    have hexp : HasSum (fun n : ℕ ↦ (-t ^ 2) ^ n / (n.factorial : ℝ)) (Real.exp (-t ^ 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (-t ^ 2)
    have hev_eq : ∀ r : ℕ, a (2 * r) = (-t ^ 2) ^ r / (r.factorial : ℝ) := by
      intro r
      have hev : Even (2 * r) := ⟨r, by ring⟩
      simp only [a, hev, ↓reduceIte, Nat.mul_div_cancel_left r two_pos]
      rw [show (-t ^ 2) ^ r = (-1 : ℝ) ^ r * t ^ (2 * r) by rw [pow_mul]; ring]
    have hodd_eq : ∀ r : ℕ, a (2 * r + 1) = 0 := by
      intro r
      have hnot : ¬ Even (2 * r + 1) := by rintro ⟨m, hm⟩; omega
      simp [a, hnot]
    rw [← hinj.hasSum_iff]
    · exact hexp.congr_fun hev_eq
    · intro n hn
      rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
      · exact False.elim (hn ⟨r, rfl⟩)
      · exact hodd_eq r
  have ha_abs : Summable (fun i ↦ ‖a i‖) := by
    have hexp_abs := (NormedSpace.expSeries_div_hasSum_exp (t ^ 2)).summable
    let g : ℕ → ℝ := fun i ↦ if Even i then (t ^ 2) ^ (i / 2) / ((i / 2).factorial : ℝ) else 0
    have hg_sum : Summable g := by
      refine (hinj.summable_iff (f := g) fun n hn ↦ ?_).mp ?_
      · rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
        · exact False.elim (hn ⟨r, rfl⟩)
        · have hnot : ¬ Even (2 * r + 1) := by rintro ⟨m, hm⟩; omega
          simp [g, hnot]
      · refine hexp_abs.congr fun r ↦ ?_
        have hev : Even (2 * r) := ⟨r, by ring⟩
        simp [g, hev]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hg_sum
    dsimp only [a, g]
    split_ifs with hev
    · obtain ⟨r, rfl⟩ := hev
      have hdiv : (r + r) / 2 = r := by omega
      rw [hdiv, Real.norm_eq_abs, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_pow,
        Nat.abs_cast]
      have : |t| ^ (r + r) = (t ^ 2) ^ r := by rw [← two_mul, pow_mul, sq_abs]
      rw [this]
    · simp
  have hb_sum : HasSum b (Real.exp (x * t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x * t)
  have hb_abs : Summable (fun k ↦ ‖b k‖) := by
    refine (NormedSpace.expSeries_div_hasSum_exp |x * t|).summable.congr fun k ↦ ?_
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hprod_sum := summable_mul_of_summable_norm hb_abs ha_abs
  have hcauchy_summable := summable_sum_mul_range_of_summable_mul hprod_sum
  have htsum_eq := hb_sum.summable.tsum_mul_tsum_eq_tsum_sum_range ha_sum.summable hprod_sum
  rw [hb_sum.tsum_eq, ha_sum.tsum_eq, ← Real.exp_add, add_comm (x * t)] at htsum_eq
  have hhas := hcauchy_summable.hasSum
  rw [← htsum_eq] at hhas
  refine hhas.congr_fun fun d ↦ ?_
  symm
  rw [← appellJensenPoly_gaussianPowerSeries_eq_jensenHermite, appellJensenPoly_def,
    eval_finsetSum]
  have hdf_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_monomial, coeff_gaussianPowerSeries, one_div, map_inv₀, map_natCast, b, a]
  split_ifs with hev
  · have hsub_ne : (((d - k) / 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hpow_t : t ^ d = t ^ k * t ^ (d - k) := by rw [← pow_add, Nat.add_sub_of_le hkd]
    rw [hev.neg_one_pow, mul_pow, hpow_t]
    field_simp [hdf_ne, hkf_ne, hsub_ne]
  · ring

end Polynomial
