module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spherical Funk–Hecke Zonal Mode Multipliers and Even Quadratic Inversion

This module formalizes the zonal Legendre polynomial kernel on $[-1, 1]$ via the affine pullback
$t \mapsto \widetilde{P}_n\!\left(\frac{1 - t}{2}\right)$ of upstream Mathlib's shifted Legendre
polynomials `Polynomial.shiftedLegendre`, the degree-$n$ spherical Funk–Hecke zonal mode
multipliers (Legendre moment functionals) $\mathcal{F}_n$ on $[-1, 1]$, their linearity on
interval-integrable profiles, their vanishing under opposite reflection parity, and the explicit
$\mathbb{R}$-linear isomorphism between even quadratic polynomials $\psi(t) = c_0 + c_2 t^2$ and
their Funk moment pairs $(\mathcal{F}_0(\psi), \mathcal{F}_2(\psi))$.

## Main declarations

- `Polynomial.aeval_add_one_div_two_shiftedLegendre_two`,
  `Polynomial.aeval_one_sub_div_two_shiftedLegendre_two`,
  `Polynomial.map_shiftedLegendre_two_comp_half_smul_X_add_one`: closed-form characterizations of
  the degree-$2$ Legendre polynomial $(3t^2 - 1) / 2$ from `Polynomial.shiftedLegendre`.
- `MeasureTheory.funkModeMultiplier`, `MeasureTheory.funkModeMultiplier_apply`,
  `MeasureTheory.funkModeMultiplier_zero`, `MeasureTheory.funkModeMultiplier_one`,
  `MeasureTheory.funkModeMultiplier_two`: degree-$n$ spherical Funk–Hecke zonal mode multipliers
  on $[-1, 1]$ and their degree-$0$, degree-$1$, and degree-$2$ specializations.
- `MeasureTheory.funkModeMultiplier_add`,
  `MeasureTheory.funkModeMultiplier_add_of_intervalIntegrable`: linearity of the degree-$n$
  Funk–Hecke mode multipliers on interval-integrable profiles.
- `MeasureTheory.funkModeMultiplier_eq_zero_of_even_of_odd_on`,
  `MeasureTheory.funkModeMultiplier_eq_zero_of_odd_of_even_on`: vanishing of $\mathcal{F}_n(\psi)$
  when $n$ and $\psi$ have opposite reflection parity on $[-1, 1]$.
- `MeasureTheory.evenQuadraticPoly`, `MeasureTheory.funkModeMultiplier_zero_evenQuadraticPoly`,
  `MeasureTheory.funkModeMultiplier_two_evenQuadraticPoly`,
  `MeasureTheory.funkMomentEvenQuadraticLinearEquiv`: explicit Funk moments, coefficient inversion
  formulas, and canonical $\mathbb{R}$-linear equivalence for even quadratic polynomials.
-/

@[expose] public section

section ShiftedLegendreZonal

namespace Polynomial

/-- The degree-$0$ shifted Legendre polynomial is $\widetilde{P}_0(X) = 1$ in $\mathbb{Z}[X]$. -/
@[simp, grind =]
theorem shiftedLegendre_zero : shiftedLegendre 0 = 1 := by
  simp [shiftedLegendre]

/-- The degree-$1$ shifted Legendre polynomial is $\widetilde{P}_1(X) = 1 - 2X$ in
$\mathbb{Z}[X]$. -/
theorem shiftedLegendre_one : shiftedLegendre 1 = 1 - 2 * X := by
  simp only [shiftedLegendre, Nat.reduceAdd, Int.reduceNeg, Nat.choose_one_right, Nat.cast_add,
    Nat.cast_one, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.choose_succ_self_right, zero_add, mul_one, CharP.cast_eq_zero, add_zero, pow_one,
    Nat.choose_self, neg_mul, one_mul]
  ring

/-- The degree-$2$ shifted Legendre polynomial is $\widetilde{P}_2(X) = 1 - 6X + 6X^2$ in
$\mathbb{Z}[X]$. -/
theorem shiftedLegendre_two : shiftedLegendre 2 = 1 - 6 * X + 6 * X ^ 2 := by
  have hc : Nat.choose 4 2 = 6 := by decide
  simp only [shiftedLegendre, Nat.reduceAdd, Int.reduceNeg, eq_intCast, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
    Nat.choose_self, pow_one, Nat.choose_succ_self_right, Nat.cast_ofNat, neg_mul, one_mul,
    even_two, Even.neg_pow, one_pow, hc, add_left_inj]
  ring

/-- Evaluating the degree-$1$ shifted Legendre polynomial in any commutative ring $R$ gives
$\widetilde{P}_1(x) = 1 - 2x$. -/
theorem aeval_shiftedLegendre_one {R : Type*} [CommRing R] (x : R) :
    aeval x (shiftedLegendre 1) = 1 - 2 * x := by
  rw [shiftedLegendre_one]
  simp only [map_sub, map_one, map_mul, map_ofNat, aeval_X]

/-- Evaluating the degree-$2$ shifted Legendre polynomial in any commutative ring $R$ gives
$\widetilde{P}_2(x) = 1 - 6x + 6x^2$. -/
theorem aeval_shiftedLegendre_two {R : Type*} [CommRing R] (x : R) :
    aeval x (shiftedLegendre 2) = 1 - 6 * x + 6 * x ^ 2 := by
  rw [shiftedLegendre_two]
  simp only [map_add, map_sub, map_one, map_mul, map_pow, map_ofNat, aeval_X]

/-- Over $\mathbb{R}[X]$, composing the degree-$2$ shifted Legendre polynomial $\widetilde{P}_2$
with $\frac{1}{2}(X + 1)$ yields the classical degree-$2$ Legendre polynomial
$\frac{3}{2}X^2 - \frac{1}{2}$. -/
theorem map_shiftedLegendre_two_comp_half_smul_X_add_one :
    ((shiftedLegendre 2).map (algebraMap ℤ ℝ)).comp ((1 / 2 : ℝ) • (X + 1)) =
      C (3 / 2 : ℝ) * X ^ 2 - C (1 / 2 : ℝ) := by
  apply Polynomial.funext
  intro t
  rw [shiftedLegendre_two]
  simp only [algebraMap_int_eq, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_ofNat, map_X, Polynomial.map_pow, one_div, Algebra.smul_def,
    algebraMap_eq, add_comp, sub_comp, one_comp, mul_comp, ofNat_comp, Nat.cast_ofNat, X_comp,
    pow_comp, eval_add, eval_sub, eval_one, eval_mul, eval_ofNat, eval_C, eval_X, eval_pow]
  ring

/-- Evaluating the composed real polynomial $\widetilde{P}_2\!\left(\frac{X + 1}{2}\right)$ at
$t \in \mathbb{R}$ gives $(3t^2 - 1) / 2$. -/
theorem eval_map_shiftedLegendre_two_comp_half_smul_X_add_one (t : ℝ) :
    (((shiftedLegendre 2).map (algebraMap ℤ ℝ)).comp ((1 / 2 : ℝ) • (X + 1))).eval t =
      (3 * t ^ 2 - 1) / 2 := by
  rw [map_shiftedLegendre_two_comp_half_smul_X_add_one]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Evaluating $\widetilde{P}_1$ at $(1 - t) / 2$ over $\mathbb{R}$ recovers the degree-$1$
Legendre polynomial $P_1(t) = t$. -/
@[simp, grind =]
theorem aeval_one_sub_div_two_shiftedLegendre_one (t : ℝ) :
    aeval ((1 - t) / 2) (shiftedLegendre 1) = t := by
  rw [aeval_shiftedLegendre_one]
  ring

/-- Evaluating $\widetilde{P}_2$ at $(t + 1) / 2$ over $\mathbb{R}$ yields the degree-$2$ Legendre
polynomial $P_2(t) = (3t^2 - 1) / 2$. -/
@[simp, grind =]
theorem aeval_add_one_div_two_shiftedLegendre_two (t : ℝ) :
    aeval ((t + 1) / 2) (shiftedLegendre 2) = (3 * t ^ 2 - 1) / 2 := by
  rw [aeval_shiftedLegendre_two]
  ring

/-- Evaluating $\widetilde{P}_2$ at $(1 - t) / 2$ over $\mathbb{R}$ yields the degree-$2$ Legendre
polynomial $P_2(t) = (3t^2 - 1) / 2$. -/
@[simp, grind =]
theorem aeval_one_sub_div_two_shiftedLegendre_two (t : ℝ) :
    aeval ((1 - t) / 2) (shiftedLegendre 2) = (3 * t ^ 2 - 1) / 2 := by
  rw [aeval_shiftedLegendre_two]
  ring

/-- Relating the two affine pullbacks of $\widetilde{P}_n$ on $[-1, 1]$: for all $n \in \mathbb{N}$
and $t \in \mathbb{R}$, $(-1)^n \widetilde{P}_n((t + 1) / 2) = \widetilde{P}_n((1 - t) / 2)$. -/
theorem neg_one_pow_mul_aeval_add_one_div_two_shiftedLegendre (n : ℕ) (t : ℝ) :
    (-1 : ℝ) ^ n * aeval ((t + 1) / 2) (shiftedLegendre n) =
      aeval ((1 - t) / 2) (shiftedLegendre n) := by
  have h := (shiftedLegendre_eval_symm n ((1 - t) / 2)).symm
  have hsub : 1 - (1 - t) / 2 = (t + 1) / 2 := by ring
  rwa [hsub] at h

/-- Reflection parity of the zonal Legendre kernel: for all $n \in \mathbb{N}$ and
$t \in \mathbb{R}$, $\widetilde{P}_n((1 - (-t)) / 2) = (-1)^n \widetilde{P}_n((1 - t) / 2)$. -/
theorem aeval_one_sub_neg_div_two_shiftedLegendre (n : ℕ) (t : ℝ) :
    aeval ((1 - -t) / 2) (shiftedLegendre n) =
      (-1 : ℝ) ^ n * aeval ((1 - t) / 2) (shiftedLegendre n) := by
  have h := shiftedLegendre_eval_symm n ((1 - -t) / 2)
  have hsub : 1 - (1 - -t) / 2 = (1 - t) / 2 := by ring
  rwa [hsub] at h

/-- When $n$ is even, the zonal Legendre kernel $t \mapsto \widetilde{P}_n((1 - t) / 2)$ is an even
function on $\mathbb{R}$. -/
theorem even_aeval_one_sub_div_two_shiftedLegendre_of_even {n : ℕ} (hn : Even n) :
    Function.Even (fun t : ℝ ↦ aeval ((1 - t) / 2) (shiftedLegendre n)) := fun t ↦ by
  dsimp only
  rw [aeval_one_sub_neg_div_two_shiftedLegendre, hn.neg_one_pow, one_mul]

/-- When $n$ is odd, the zonal Legendre kernel $t \mapsto \widetilde{P}_n((1 - t) / 2)$ is an odd
function on $\mathbb{R}$. -/
theorem odd_aeval_one_sub_div_two_shiftedLegendre_of_odd {n : ℕ} (hn : Odd n) :
    Function.Odd (fun t : ℝ ↦ aeval ((1 - t) / 2) (shiftedLegendre n)) := fun t ↦ by
  dsimp only
  rw [aeval_one_sub_neg_div_two_shiftedLegendre, hn.neg_one_pow, neg_one_mul]

/-- For every $n \in \mathbb{N}$, the zonal Legendre kernel
$t \mapsto \widetilde{P}_n((1 - t) / 2)$ is continuous on $\mathbb{R}$. -/
theorem continuous_aeval_one_sub_div_two_shiftedLegendre (n : ℕ) :
    Continuous (fun t : ℝ ↦ aeval ((1 - t) / 2) (shiftedLegendre n)) := by
  simp only [shiftedLegendre, map_sum, map_mul, map_pow, aeval_C, aeval_X]
  fun_prop

end Polynomial

end ShiftedLegendreZonal

namespace MeasureTheory

section FunkZonalDefs

/-- The degree-$n$ spherical Funk–Hecke zonal mode multiplier (Legendre moment functional)
$\mathcal{F}_n(\psi) = \int_{-1}^1 \psi(t)\,\widetilde{P}_n\!\left(\frac{1 - t}{2}\right) dt$ for
$n \in \mathbb{N}$ and $\psi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def funkModeMultiplier (n : ℕ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, ψ t * Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)

/-- Unapplied definitional unfolding of `MeasureTheory.funkModeMultiplier`. -/
lemma funkModeMultiplier_def (n : ℕ) :
    funkModeMultiplier n = fun ψ : ℝ → ℝ ↦
      ∫ t in (-1 : ℝ)..1, ψ t * Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n) :=
  rfl

/-- Pointwise integral formula for `MeasureTheory.funkModeMultiplier`. -/
@[simp, grind =]
lemma funkModeMultiplier_apply (n : ℕ) (ψ : ℝ → ℝ) :
    funkModeMultiplier n ψ =
      ∫ t in (-1 : ℝ)..1,
        ψ t * Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n) :=
  rfl

/-- Alternative integral formula for `MeasureTheory.funkModeMultiplier` in terms of the affine
pullback $t \mapsto (-1)^n \widetilde{P}_n\!\left(\frac{t + 1}{2}\right)$ on $[-1, 1]$. -/
theorem funkModeMultiplier_eq_integral_add_one_div_two (n : ℕ) (ψ : ℝ → ℝ) :
    funkModeMultiplier n ψ =
      ∫ t in (-1 : ℝ)..1,
        ψ t * ((-1 : ℝ) ^ n * Polynomial.aeval ((t + 1) / 2) (Polynomial.shiftedLegendre n)) := by
  simp only [funkModeMultiplier_apply,
    Polynomial.neg_one_pow_mul_aeval_add_one_div_two_shiftedLegendre]

/-- In degree $0$, the Funk–Hecke zonal mode multiplier reduces to the unweighted interval integral
$\mathcal{F}_0(\psi) = \int_{-1}^1 \psi(t)\,dt$. -/
theorem funkModeMultiplier_zero (ψ : ℝ → ℝ) :
    funkModeMultiplier 0 ψ = ∫ t in (-1 : ℝ)..1, ψ t := by
  simp

/-- In degree $1$, the Funk–Hecke zonal mode multiplier reduces to the first moment
$\mathcal{F}_1(\psi) = \int_{-1}^1 \psi(t)\,t\,dt$. -/
theorem funkModeMultiplier_one (ψ : ℝ → ℝ) :
    funkModeMultiplier 1 ψ = ∫ t in (-1 : ℝ)..1, ψ t * t := by
  simp

/-- In degree $2$, the Funk–Hecke zonal mode multiplier reduces to the degree-$2$ Legendre moment
$\mathcal{F}_2(\psi) = \int_{-1}^1 \psi(t)\,\frac{3t^2 - 1}{2}\,dt$. -/
theorem funkModeMultiplier_two (ψ : ℝ → ℝ) :
    funkModeMultiplier 2 ψ = ∫ t in (-1 : ℝ)..1, ψ t * ((3 * t ^ 2 - 1) / 2) := by
  simp

end FunkZonalDefs

section FunkLinearity

/-- For every degree $n \in \mathbb{N}$, the Funk–Hecke moment functional $\mathcal{F}_n$ maps the
zero function to $0$. -/
theorem funkModeMultiplier_zero_right (n : ℕ) :
    funkModeMultiplier n (fun _ ↦ 0) = 0 := by
  simp

/-- Scalar homogeneity of the degree-$n$ Funk–Hecke moment functional $\mathcal{F}_n$. -/
theorem funkModeMultiplier_const_mul (n : ℕ) (c : ℝ) (ψ : ℝ → ℝ) :
    funkModeMultiplier n (fun t ↦ c * ψ t) = c * funkModeMultiplier n ψ := by
  simp only [funkModeMultiplier_apply]
  have hmul : (fun t : ℝ ↦ c * ψ t *
        Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) =
      fun t : ℝ ↦ c * (ψ t *
        Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) := by
    ext t; ring
  rw [hmul, intervalIntegral.integral_const_mul]

/-- Compatibility of the degree-$n$ Funk–Hecke moment functional $\mathcal{F}_n$ with negation. -/
theorem funkModeMultiplier_neg (n : ℕ) (ψ : ℝ → ℝ) :
    funkModeMultiplier n (fun t ↦ -ψ t) = -funkModeMultiplier n ψ := by
  simp only [funkModeMultiplier_apply]
  have hneg : (fun t : ℝ ↦ -ψ t *
        Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) =
      fun t : ℝ ↦ -(ψ t *
        Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) := by
    ext t; ring
  rw [hneg, intervalIntegral.integral_neg]

/-- Additivity of $\mathcal{F}_n$ for profiles whose Legendre-weighted products are
interval-integrable on $[-1, 1]$. -/
theorem funkModeMultiplier_add (n : ℕ) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IntervalIntegrable (fun t ↦ ψ₁ t *
      Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) volume (-1 : ℝ) 1)
    (hψ₂ : IntervalIntegrable (fun t ↦ ψ₂ t *
      Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) volume (-1 : ℝ) 1) :
    funkModeMultiplier n (fun t ↦ ψ₁ t + ψ₂ t) =
      funkModeMultiplier n ψ₁ + funkModeMultiplier n ψ₂ := by
  simp only [funkModeMultiplier_apply]
  have hadd : (fun t : ℝ ↦ (ψ₁ t + ψ₂ t) *
        Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) =
      fun t : ℝ ↦ ψ₁ t * Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n) +
        ψ₂ t * Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n) := by
    ext t; ring
  rw [hadd]
  exact intervalIntegral.integral_add hψ₁ hψ₂

/-- Subtraction preservation of $\mathcal{F}_n$ for profiles whose Legendre-weighted products are
interval-integrable on $[-1, 1]$. -/
theorem funkModeMultiplier_sub (n : ℕ) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IntervalIntegrable (fun t ↦ ψ₁ t *
      Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) volume (-1 : ℝ) 1)
    (hψ₂ : IntervalIntegrable (fun t ↦ ψ₂ t *
      Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) volume (-1 : ℝ) 1) :
    funkModeMultiplier n (fun t ↦ ψ₁ t - ψ₂ t) =
      funkModeMultiplier n ψ₁ - funkModeMultiplier n ψ₂ := by
  simp only [funkModeMultiplier_apply]
  have hsub : (fun t : ℝ ↦ (ψ₁ t - ψ₂ t) *
        Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) =
      fun t : ℝ ↦ ψ₁ t * Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n) -
        ψ₂ t * Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n) := by
    ext t; ring
  rw [hsub]
  exact intervalIntegral.integral_sub hψ₁ hψ₂

/-- If $\psi$ is interval-integrable on $[-1, 1]$, then for every $n \in \mathbb{N}$ its
Legendre-weighted product $t \mapsto \psi(t)\,\widetilde{P}_n((1 - t) / 2)$ is interval-integrable
on $[-1, 1]$. -/
theorem intervalIntegrable_mul_shiftedLegendre (n : ℕ) {ψ : ℝ → ℝ}
    (hψ : IntervalIntegrable ψ volume (-1 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ ψ t *
      Polynomial.aeval ((1 - t) / 2) (Polynomial.shiftedLegendre n)) volume (-1 : ℝ) 1 :=
  hψ.mul_continuousOn (Polynomial.continuous_aeval_one_sub_div_two_shiftedLegendre n).continuousOn

/-- Additivity of $\mathcal{F}_n$ for interval-integrable profiles on $[-1, 1]$. -/
theorem funkModeMultiplier_add_of_intervalIntegrable (n : ℕ) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IntervalIntegrable ψ₁ volume (-1 : ℝ) 1)
    (hψ₂ : IntervalIntegrable ψ₂ volume (-1 : ℝ) 1) :
    funkModeMultiplier n (fun t ↦ ψ₁ t + ψ₂ t) =
      funkModeMultiplier n ψ₁ + funkModeMultiplier n ψ₂ :=
  funkModeMultiplier_add n (intervalIntegrable_mul_shiftedLegendre n hψ₁)
    (intervalIntegrable_mul_shiftedLegendre n hψ₂)

/-- Subtraction preservation of $\mathcal{F}_n$ for interval-integrable profiles on $[-1, 1]$. -/
theorem funkModeMultiplier_sub_of_intervalIntegrable (n : ℕ) {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : IntervalIntegrable ψ₁ volume (-1 : ℝ) 1)
    (hψ₂ : IntervalIntegrable ψ₂ volume (-1 : ℝ) 1) :
    funkModeMultiplier n (fun t ↦ ψ₁ t - ψ₂ t) =
      funkModeMultiplier n ψ₁ - funkModeMultiplier n ψ₂ :=
  funkModeMultiplier_sub n (intervalIntegrable_mul_shiftedLegendre n hψ₁)
    (intervalIntegrable_mul_shiftedLegendre n hψ₂)

end FunkLinearity

section FunkEvenInjectivity

/-- If $\psi : \mathbb{R} \to \mathbb{R}$ is odd on $[-1, 1]$ (meaning $\psi(-t) = -\psi(t)$ for
all $t \in [-1, 1]$), then its degree-$0$ Funk–Hecke moment $\mathcal{F}_0(\psi)$ vanishes. -/
theorem funkModeMultiplier_zero_eq_zero_of_odd_on {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ψ (-t) = -ψ t) :
    funkModeMultiplier 0 ψ = 0 := by
  rw [funkModeMultiplier_zero]
  have hcomp : ∫ t in (-1 : ℝ)..1, ψ (-t) = ∫ t in (-1 : ℝ)..1, ψ t := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hcongr : ∫ t in (-1 : ℝ)..1, ψ (-t) = ∫ t in (-1 : ℝ)..1, -ψ t :=
    intervalIntegral.integral_congr fun t ht ↦
      hψ t (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht)
  rw [hcongr, intervalIntegral.integral_neg] at hcomp
  linarith

/-- If $n \in \mathbb{N}$ is even and $\psi : \mathbb{R} \to \mathbb{R}$ is odd on $[-1, 1]$, then
$\mathcal{F}_n(\psi) = 0$. -/
theorem funkModeMultiplier_eq_zero_of_even_of_odd_on {n : ℕ} (hn : Even n) {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ψ (-t) = -ψ t) :
    funkModeMultiplier n ψ = 0 := by
  rw [funkModeMultiplier_apply, ← funkModeMultiplier_zero]
  refine funkModeMultiplier_zero_eq_zero_of_odd_on fun t ht ↦ ?_
  have heven := Polynomial.even_aeval_one_sub_div_two_shiftedLegendre_of_even hn t
  dsimp only at heven ⊢
  rw [hψ t ht, heven, neg_mul]

/-- If $n \in \mathbb{N}$ is even and $\psi : \mathbb{R} \to \mathbb{R}$ is an odd function, then
$\mathcal{F}_n(\psi) = 0$. -/
theorem funkModeMultiplier_eq_zero_of_even_of_odd {n : ℕ} (hn : Even n) {ψ : ℝ → ℝ}
    (hψ : Function.Odd ψ) :
    funkModeMultiplier n ψ = 0 :=
  funkModeMultiplier_eq_zero_of_even_of_odd_on hn fun t _ ↦ hψ t

/-- If $n \in \mathbb{N}$ is odd and $\psi : \mathbb{R} \to \mathbb{R}$ is even on $[-1, 1]$, then
$\mathcal{F}_n(\psi) = 0$. -/
theorem funkModeMultiplier_eq_zero_of_odd_of_even_on {n : ℕ} (hn : Odd n) {ψ : ℝ → ℝ}
    (hψ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ψ (-t) = ψ t) :
    funkModeMultiplier n ψ = 0 := by
  rw [funkModeMultiplier_apply, ← funkModeMultiplier_zero]
  refine funkModeMultiplier_zero_eq_zero_of_odd_on fun t ht ↦ ?_
  have hodd := Polynomial.odd_aeval_one_sub_div_two_shiftedLegendre_of_odd hn t
  dsimp only at hodd ⊢
  rw [hψ t ht, hodd, mul_neg]

/-- If $n \in \mathbb{N}$ is odd and $\psi : \mathbb{R} \to \mathbb{R}$ is an even function, then
$\mathcal{F}_n(\psi) = 0$. -/
theorem funkModeMultiplier_eq_zero_of_odd_of_even {n : ℕ} (hn : Odd n) {ψ : ℝ → ℝ}
    (hψ : Function.Even ψ) :
    funkModeMultiplier n ψ = 0 :=
  funkModeMultiplier_eq_zero_of_odd_of_even_on hn fun t _ ↦ hψ t

/-- An even quadratic polynomial $\psi(t) = c_0 + c_2 t^2$ parameterized by coefficients
$c_0, c_2 \in \mathbb{R}$. -/
def evenQuadraticPoly (c₀ c₂ t : ℝ) : ℝ :=
  c₀ + c₂ * t ^ 2

/-- Unapplied definitional unfolding of `MeasureTheory.evenQuadraticPoly`. -/
lemma evenQuadraticPoly_def (c₀ c₂ : ℝ) :
    evenQuadraticPoly c₀ c₂ = fun t : ℝ ↦ c₀ + c₂ * t ^ 2 :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.evenQuadraticPoly`:
$\psi_{c_0, c_2}(t) = c_0 + c_2 t^2$. -/
@[simp, grind =]
lemma evenQuadraticPoly_apply (c₀ c₂ t : ℝ) :
    evenQuadraticPoly c₀ c₂ t = c₀ + c₂ * t ^ 2 :=
  rfl

/-- An even quadratic polynomial $\psi(t) = c_0 + c_2 t^2$ is an even function. -/
theorem even_evenQuadraticPoly (c₀ c₂ : ℝ) :
    Function.Even (evenQuadraticPoly c₀ c₂) := fun t ↦ by simp [evenQuadraticPoly]

/-- For every odd degree $n \in \mathbb{N}$, the Funk–Hecke moment of an even quadratic polynomial
$\psi(t) = c_0 + c_2 t^2$ vanishes. -/
theorem funkModeMultiplier_evenQuadraticPoly_eq_zero_of_odd {n : ℕ} (hn : Odd n) (c₀ c₂ : ℝ) :
    funkModeMultiplier n (evenQuadraticPoly c₀ c₂) = 0 :=
  funkModeMultiplier_eq_zero_of_odd_of_even hn (even_evenQuadraticPoly c₀ c₂)

/-- Explicit degree-$0$ Funk–Hecke moment of $\psi(t) = c_0 + c_2 t^2$:
$\mathcal{F}_0(c_0 + c_2 t^2) = 2c_0 + \frac{2}{3}c_2$. -/
theorem funkModeMultiplier_zero_evenQuadraticPoly (c₀ c₂ : ℝ) :
    funkModeMultiplier 0 (evenQuadraticPoly c₀ c₂) = 2 * c₀ + 2 / 3 * c₂ := by
  rw [funkModeMultiplier_zero]
  simp only [evenQuadraticPoly_apply]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume (-1 : ℝ) 1 :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ c₂ * t ^ 2) volume (-1 : ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1 : ℝ) 1
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring

/-- Explicit degree-$2$ Funk–Hecke moment of $\psi(t) = c_0 + c_2 t^2$:
$\mathcal{F}_2(c_0 + c_2 t^2) = \frac{4}{15}c_2$. -/
theorem funkModeMultiplier_two_evenQuadraticPoly (c₀ c₂ : ℝ) :
    funkModeMultiplier 2 (evenQuadraticPoly c₀ c₂) = 4 / 15 * c₂ := by
  rw [funkModeMultiplier_two]
  simp only [evenQuadraticPoly_apply]
  have hexpand : (fun t : ℝ ↦ (c₀ + c₂ * t ^ 2) * ((3 * t ^ 2 - 1) / 2)) =
      fun t : ℝ ↦ (-c₀ / 2) + ((3 * c₀ - c₂) / 2 * t ^ 2 + (3 * c₂ / 2) * t ^ 4) := by
    ext t; ring
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ -c₀ / 2) volume (-1 : ℝ) 1 :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (3 * c₀ - c₂) / 2 * t ^ 2) volume (-1 : ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1 : ℝ) 1
  have hint4 : IntervalIntegrable (fun t : ℝ ↦ (3 * c₂ / 2) * t ^ 4) volume (-1 : ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1 : ℝ) 1
  rw [hexpand, intervalIntegral.integral_add hint0 (hint2.add hint4),
    intervalIntegral.integral_add hint2 hint4, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num
  ring

/-- Explicit inversion formula recovering $c_2 = \frac{15}{4}\mathcal{F}_2(\psi)$ for
$\psi(t) = c_0 + c_2 t^2$. -/
theorem evenQuadraticPoly_coeff2_eq_funkModeMultiplier (c₀ c₂ : ℝ) :
    c₂ = 15 / 4 * funkModeMultiplier 2 (evenQuadraticPoly c₀ c₂) := by
  rw [funkModeMultiplier_two_evenQuadraticPoly]; ring

/-- Explicit inversion formula recovering
$c_0 = \frac{1}{2}\mathcal{F}_0(\psi) - \frac{5}{4}\mathcal{F}_2(\psi)$ for
$\psi(t) = c_0 + c_2 t^2$. -/
theorem evenQuadraticPoly_coeff0_eq_funkModeMultiplier (c₀ c₂ : ℝ) :
    c₀ = 1 / 2 * funkModeMultiplier 0 (evenQuadraticPoly c₀ c₂) -
      5 / 4 * funkModeMultiplier 2 (evenQuadraticPoly c₀ c₂) := by
  rw [funkModeMultiplier_zero_evenQuadraticPoly, funkModeMultiplier_two_evenQuadraticPoly]; ring

/-- The degree-$2$ Funk moment $\mathcal{F}_2(c_0 + c_2 t^2)$ uniquely determines $c_2$. -/
theorem evenQuadraticPoly_coeff2_eq_of_funkModeMultiplier_eq {c₀ c₂ d₀ d₂ : ℝ}
    (h₂ : funkModeMultiplier 2 (evenQuadraticPoly c₀ c₂) =
      funkModeMultiplier 2 (evenQuadraticPoly d₀ d₂)) : c₂ = d₂ := by
  rw [evenQuadraticPoly_coeff2_eq_funkModeMultiplier c₀ c₂,
    evenQuadraticPoly_coeff2_eq_funkModeMultiplier d₀ d₂, h₂]

/-- The Funk moment pair $(\mathcal{F}_0(\psi), \mathcal{F}_2(\psi))$ uniquely determines $c_0$ for
an even quadratic polynomial $\psi(t) = c_0 + c_2 t^2$. -/
theorem evenQuadraticPoly_coeff0_eq_of_funkModeMultiplier_eq {c₀ c₂ d₀ d₂ : ℝ}
    (h₀ : funkModeMultiplier 0 (evenQuadraticPoly c₀ c₂) =
      funkModeMultiplier 0 (evenQuadraticPoly d₀ d₂))
    (h₂ : funkModeMultiplier 2 (evenQuadraticPoly c₀ c₂) =
      funkModeMultiplier 2 (evenQuadraticPoly d₀ d₂)) : c₀ = d₀ := by
  rw [evenQuadraticPoly_coeff0_eq_funkModeMultiplier c₀ c₂,
    evenQuadraticPoly_coeff0_eq_funkModeMultiplier d₀ d₂, h₀, h₂]

/-- Injectivity of the Funk moment pair $(\mathcal{F}_0, \mathcal{F}_2)$ on the space of even
quadratic polynomials $\psi(t) = c_0 + c_2 t^2$. -/
theorem evenQuadraticPoly_eq_of_funkModeMultiplier_eq {c₀ c₂ d₀ d₂ : ℝ}
    (h₀ : funkModeMultiplier 0 (evenQuadraticPoly c₀ c₂) =
      funkModeMultiplier 0 (evenQuadraticPoly d₀ d₂))
    (h₂ : funkModeMultiplier 2 (evenQuadraticPoly c₀ c₂) =
      funkModeMultiplier 2 (evenQuadraticPoly d₀ d₂)) :
    evenQuadraticPoly c₀ c₂ = evenQuadraticPoly d₀ d₂ := by
  rw [evenQuadraticPoly_coeff0_eq_of_funkModeMultiplier_eq h₀ h₂,
    evenQuadraticPoly_coeff2_eq_of_funkModeMultiplier_eq h₂]

/-- The canonical $\mathbb{R}$-linear equivalence between the coefficient space
$\mathbb{R} \times \mathbb{R}$ of even quadratic polynomials $\psi(t) = c_0 + c_2 t^2$ and their
Funk moment pairs $(\mathcal{F}_0(\psi), \mathcal{F}_2(\psi)) \in \mathbb{R} \times \mathbb{R}$,
with explicit inverse $(m_0, m_2) \mapsto (\frac{1}{2}m_0 - \frac{5}{4}m_2, \frac{15}{4}m_2)$. -/
noncomputable def funkMomentEvenQuadraticLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun c :=
    (funkModeMultiplier 0 (evenQuadraticPoly c.1 c.2),
      funkModeMultiplier 2 (evenQuadraticPoly c.1 c.2))
  map_add' c d := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, funkModeMultiplier_zero_evenQuadraticPoly,
      funkModeMultiplier_two_evenQuadraticPoly] <;> ring
  map_smul' r c := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
      funkModeMultiplier_zero_evenQuadraticPoly, funkModeMultiplier_two_evenQuadraticPoly] <;> ring
  invFun m := (1 / 2 * m.1 - 5 / 4 * m.2, 15 / 4 * m.2)
  left_inv c := by
    ext
    · exact (evenQuadraticPoly_coeff0_eq_funkModeMultiplier c.1 c.2).symm
    · exact (evenQuadraticPoly_coeff2_eq_funkModeMultiplier c.1 c.2).symm
  right_inv m := by
    ext <;> simp only [funkModeMultiplier_zero_evenQuadraticPoly,
      funkModeMultiplier_two_evenQuadraticPoly] <;> ring

/-- Forward action of `MeasureTheory.funkMomentEvenQuadraticLinearEquiv` sending $(c_0, c_2)$ to
its Funk moment pair $(\mathcal{F}_0(\psi_{c_0, c_2}), \mathcal{F}_2(\psi_{c_0, c_2}))$. -/
@[simp, grind =]
lemma funkMomentEvenQuadraticLinearEquiv_apply (c : ℝ × ℝ) :
    funkMomentEvenQuadraticLinearEquiv c =
      (funkModeMultiplier 0 (evenQuadraticPoly c.1 c.2),
        funkModeMultiplier 2 (evenQuadraticPoly c.1 c.2)) := rfl

/-- Inverse action of `MeasureTheory.funkMomentEvenQuadraticLinearEquiv` recovering
$(\frac{1}{2}m_0 - \frac{5}{4}m_2, \frac{15}{4}m_2)$ from $(m_0, m_2)$. -/
@[simp, grind =]
lemma funkMomentEvenQuadraticLinearEquiv_symm_apply (m : ℝ × ℝ) :
    funkMomentEvenQuadraticLinearEquiv.symm m =
      (1 / 2 * m.1 - 5 / 4 * m.2, 15 / 4 * m.2) := rfl

end FunkEvenInjectivity

end MeasureTheory
