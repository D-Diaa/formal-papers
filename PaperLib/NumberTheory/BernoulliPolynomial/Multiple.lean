module

public import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Generalized Multiple Bernoulli Polynomials and Reciprocal Difference Series

This module develops generalized multiple (Barnes-type) Bernoulli polynomials
$B_{r,n}(z \mid \omega_1, \dots, \omega_r)$ over arbitrary characteristic-zero fields $K$, their
formal exponential generating power series `PowerSeries.multiBernoulliSeries` built from
`PowerSeries.bernoulliFactor` and `PowerSeries.bernoulliPoly`, their complex analytic generating
kernel `Bernoulli.multiBernoulliGenKernel` on $\bigcap_{i=1}^r \{\| \omega_i x \| < 2\pi\}$, and
the second-order hyperbolic and trigonometric cotangent-derivative power series identities over
$\mathbb{C}$, following:
* the single-parameter reciprocal exponential factor `PowerSeries.bernoulliFactor`
  ($w^{-1} B(w X)$), the multiple Bernoulli generating series `PowerSeries.multiBernoulliSeries`,
  and the generalized multiple Bernoulli coefficients `Bernoulli.multiBernoulli`;
* special values ($r = 0$, $n = 0$, $r = 1$, $r = n = 2$, $r = n = 3$), formal EGF product
  identity and uniqueness, shift difference recurrence, reflection symmetries, Appell translation,
  and algebraic/analytic $\mathrm{d}/\mathrm{d}z$ derivative formulas;
* complex analytic EGF convergence, holomorphicity, iterated derivatives at $0$, Cauchy bounds,
  and uniform geometric remainder bounds on compact subsets via `GeneratingKernel.lean`;
* second-order hyperbolic $(\exp(X) + \exp(-X) - 2)$ and trigonometric $(\exp(i X) + \exp(-i X)
  - 2)$ reciprocal power series identities via `PowerSeries.bernoulliPowerSeries_sq`;
* `[Nontrivial]` non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

- `PowerSeries.bernoulliFactor`, `PowerSeries.multiBernoulliSeries`, `Bernoulli.multiBernoulli`,
  `Bernoulli.multiBernoulliPoly`: formal factors, multiple Bernoulli generating power series,
  coefficients $B_{r,n}(z \mid \underline{\omega})$, and polynomial lift in $z$
- `PowerSeries.exp_sub_one_mul_bernoulliFactor`,
  `PowerSeries.prod_exp_sub_one_mul_multiBernoulliSeries`,
  `Bernoulli.multiBernoulli_zero_rank`, `Bernoulli.multiBernoulli_zero_deg`,
  `Bernoulli.multiBernoulli_one`, `Bernoulli.multiBernoulli_two_two`,
  `Bernoulli.multiBernoulli_three_three`, `Bernoulli.multiBernoulli_succ_add_sub`,
  `Bernoulli.multiBernoulli_sum_sub`, `Bernoulli.multiBernoulli_neg`,
  `Bernoulli.derivative_multiBernoulliPoly`, `Bernoulli.hasDerivAt_multiBernoulli`: formal EGF,
  specializations, shift difference, reflections, and $\mathrm{d}/\mathrm{d}z$ derivatives
- `Bernoulli.multiBernoulliGenKernel`, `Bernoulli.differentiableOn_multiBernoulliGenKernel`,
  `Bernoulli.analyticOnNhd_multiBernoulliGenKernel`,
  `Bernoulli.hasSum_multiBernoulli_mul_pow_div_factorial`,
  `Bernoulli.tsum_multiBernoulli_mul_pow_div_factorial_of_ne_zero`,
  `Bernoulli.exists_norm_multiBernoulli_div_factorial_le`,
  `Bernoulli.exists_norm_multiBernoulliGenKernel_sub_sum_le`,
  `Bernoulli.tendstoUniformlyOn_multiBernoulli_gen`: analytic kernel, Taylor convergence, Cauchy
  bounds, and uniform remainder estimates on compact subsets
- `PowerSeries.exp_add_exp_neg_sub_two_mul_bernoulliQuot`,
  `PowerSeries.exp_add_exp_neg_sub_two_mul_bernoulliQuot_complex`,
  `PowerSeries.rescale_I_exp_add_neg_sub_two_mul_bernoulliQuot`: hyperbolic and trigonometric
  second-order reciprocal power series identities
- `Bernoulli.multiBernoulli_two_two_zero_ones_ne_zero`,
  `Bernoulli.not_exp_sub_one_mul_bernoulliFactor_zero`,
  `Bernoulli.not_multiBernoulli_succ_add_sub_of_zero`,
  `Bernoulli.not_multiBernoulli_sum_sub_eq_neg_one_pow_add_rank`: non-vacuity and sharpness
  witnesses
-/

@[expose] public section

open Finset Nat

section FormalMultipleBernoulli

namespace PowerSeries

private lemma bernoulliPoly_zero_eq_bernoulliPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.bernoulliPoly (0 : R) = bernoulliPowerSeries R := by
  rw [PowerSeries.bernoulliPoly_eq_mul_exp, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one]

private lemma rescale_C_self {R : Type*} [CommRing R] (a b : R) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
  ext n; cases n with
  | zero => simp [PowerSeries.coeff_rescale]
  | succ n => simp [PowerSeries.coeff_rescale]

private lemma constantCoeff_rescale_self {R : Type*} [CommRing R] (a : R) (f : PowerSeries R) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul]

section FactorAndSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The single-parameter reciprocal exponential factor $w^{-1} B(w X) \in K\llbracket X \rrbracket$,
representing $\frac{X}{e^{w X} - 1}$ when $w \ne 0$ (and $0$ at $w = 0$). -/
noncomputable def bernoulliFactor (w : K) : PowerSeries K :=
  w⁻¹ • PowerSeries.rescale w (PowerSeries.bernoulliPoly (0 : K))

/-- Definitional formula for `PowerSeries.bernoulliFactor`. -/
theorem bernoulliFactor_def (w : K) :
    bernoulliFactor w = w⁻¹ • PowerSeries.rescale w (PowerSeries.bernoulliPoly (0 : K)) := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.bernoulliFactor w`. -/
@[simp, grind =]
theorem coeff_bernoulliFactor (w : K) (n : ℕ) :
    PowerSeries.coeff n (bernoulliFactor w) =
      w⁻¹ * w ^ n * algebraMap ℚ K (_root_.bernoulli n / (n.factorial : ℚ)) := by
  rw [bernoulliFactor_def, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_bernoulliPoly, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero, smul_eq_mul, ← map_mul, one_div,
    mul_comm _ (_root_.bernoulli n), ← div_eq_mul_inv]
  ring

/-- At $w = 0$, `PowerSeries.bernoulliFactor 0` vanishes identically. -/
@[simp, grind =]
theorem bernoulliFactor_zero : bernoulliFactor (0 : K) = 0 := by
  simp [bernoulliFactor_def]

/-- Constant coefficient of `PowerSeries.bernoulliFactor w`: $[X^0] = w^{-1}$. -/
@[simp, grind =]
theorem constantCoeff_bernoulliFactor (w : K) :
    PowerSeries.constantCoeff (bernoulliFactor w) = w⁻¹ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_bernoulliFactor]
  simp

/-- At $w = 1$, `PowerSeries.bernoulliFactor 1` equals `PowerSeries.bernoulliPoly 0`. -/
theorem bernoulliFactor_one : bernoulliFactor (1 : K) = PowerSeries.bernoulliPoly (0 : K) := by
  simp [bernoulliFactor_def]

/-- Coefficient of $X^{n+1}$ in `PowerSeries.bernoulliFactor w` when $w \ne 0$:
$w^n B_{n+1} / (n + 1)!$. -/
theorem coeff_bernoulliFactor_succ {w : K} (hw : w ≠ 0) (n : ℕ) :
    PowerSeries.coeff (n + 1) (bernoulliFactor w) =
      w ^ n * algebraMap ℚ K (_root_.bernoulli (n + 1) / ((n + 1).factorial : ℚ)) := by
  rw [coeff_bernoulliFactor, pow_succ]
  have h1 : w⁻¹ * (w ^ n * w) = w ^ n := by
    rw [mul_comm (w ^ n) w, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  rw [h1]

/-- Multiplicative normalization of `PowerSeries.bernoulliFactor w` for $w \ne 0$:
$(\exp(w X) - 1)\,\mathrm{bernoulliFactor}(w) = X$ in $K\llbracket X \rrbracket$. -/
theorem exp_sub_one_mul_bernoulliFactor {w : K} (hw : w ≠ 0) :
    (PowerSeries.rescale w (PowerSeries.exp K) - 1) * bernoulliFactor w = PowerSeries.X := by
  rw [bernoulliFactor_def, PowerSeries.smul_eq_C_mul]
  have h0 : PowerSeries.bernoulliPoly (0 : K) * (PowerSeries.exp K - 1) = PowerSeries.X := by
    rw [bernoulliPoly_zero_eq_bernoulliPowerSeries]
    exact bernoulliPowerSeries_mul_exp_sub_one K
  have hr := congr_arg (PowerSeries.rescale w) h0
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hr
  calc
    (PowerSeries.rescale w (PowerSeries.exp K) - 1) *
        (PowerSeries.C w⁻¹ * PowerSeries.rescale w (PowerSeries.bernoulliPoly (0 : K)))
        = PowerSeries.C w⁻¹ *
            (PowerSeries.rescale w (PowerSeries.bernoulliPoly (0 : K)) *
              (PowerSeries.rescale w (PowerSeries.exp K) - 1)) := by ring
    _ = PowerSeries.C w⁻¹ * (PowerSeries.C w * PowerSeries.X) := by rw [hr]
    _ = PowerSeries.C (w⁻¹ * w) * PowerSeries.X := by rw [← mul_assoc, ← map_mul]
    _ = PowerSeries.X := by rw [inv_mul_cancel₀ hw, map_one, one_mul]

/-- Commuted multiplicative normalization of `PowerSeries.bernoulliFactor w` for $w \ne 0$:
$\mathrm{bernoulliFactor}(w)\,(\exp(w X) - 1) = X$ in $K\llbracket X \rrbracket$. -/
theorem bernoulliFactor_mul_exp_sub_one {w : K} (hw : w ≠ 0) :
    bernoulliFactor w * (PowerSeries.rescale w (PowerSeries.exp K) - 1) = PowerSeries.X := by
  rw [mul_comm, exp_sub_one_mul_bernoulliFactor hw]

/-- Exponential reflection identity for `PowerSeries.bernoulliFactor`:
$\mathrm{bernoulliFactor}(w)\,\exp(w X) = \mathrm{evalNegHom}(\mathrm{bernoulliFactor}(w))$. -/
theorem bernoulliFactor_mul_rescale_exp (w : K) :
    bernoulliFactor w * PowerSeries.rescale w (PowerSeries.exp K) =
      PowerSeries.evalNegHom (bernoulliFactor w) := by
  have h1 := PowerSeries.bernoulliPoly_eq_mul_exp (R := K) 1
  rw [PowerSeries.rescale_one, RingHom.id_apply] at h1
  ext n
  rw [bernoulliFactor_def, PowerSeries.smul_eq_C_mul, mul_assoc, ← map_mul,
    bernoulliPoly_zero_eq_bernoulliPowerSeries, ← h1, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_bernoulliPoly, PowerSeries.evalNegHom,
    PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    bernoulliPowerSeries, PowerSeries.coeff_mk, ← Polynomial.eval_map_algebraMap]
  simp only [Polynomial.eval_one_map, Polynomial.bernoulli_eval_one, bernoulli'_eq_bernoulli,
    map_mul, map_pow, map_neg, map_one, div_eq_mul_inv]
  ring

/-- Sign-reversal identity for `PowerSeries.bernoulliFactor`:
$\mathrm{bernoulliFactor}(-w) = -\mathrm{evalNegHom}(\mathrm{bernoulliFactor}(w))$. -/
theorem bernoulliFactor_neg (w : K) :
    bernoulliFactor (-w) = -PowerSeries.evalNegHom (bernoulliFactor w) := by
  ext n
  rw [map_neg, PowerSeries.evalNegHom, PowerSeries.coeff_rescale, coeff_bernoulliFactor,
    coeff_bernoulliFactor, inv_neg, neg_pow]
  ring

/-- Nonvanishing of `PowerSeries.bernoulliFactor w` whenever $w \ne 0$. -/
theorem bernoulliFactor_ne_zero {w : K} (hw : w ≠ 0) : bernoulliFactor w ≠ 0 := by
  intro h
  have hc := congr_arg PowerSeries.constantCoeff h
  rw [constantCoeff_bernoulliFactor, map_zero] at hc
  exact inv_ne_zero hw hc

/-- Field homomorphisms preserve `PowerSeries.bernoulliFactor`. -/
@[simp, grind =]
theorem map_bernoulliFactor {L : Type*} [Field L] [CharZero L] (f : K →+* L) (w : K) :
    PowerSeries.map f (bernoulliFactor w) = bernoulliFactor (f w) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_bernoulliFactor, coeff_bernoulliFactor, map_mul, map_mul,
    map_inv₀, map_pow, RingHom.map_rat_algebraMap]

/-- The exponential generating power series
$\exp(z X) \prod_{i=1}^r \mathrm{bernoulliFactor}(\omega_i) \in K\llbracket X \rrbracket$ of the
generalized multiple Bernoulli polynomials $B_{r,n}(z \mid \underline{\omega})$. -/
noncomputable def multiBernoulliSeries {r : ℕ} (z : K) (ω : Fin r → K) : PowerSeries K :=
  PowerSeries.rescale z (PowerSeries.exp K) * ∏ i : Fin r, bernoulliFactor (ω i)

/-- Definitional formula for `PowerSeries.multiBernoulliSeries`. -/
theorem multiBernoulliSeries_def {r : ℕ} (z : K) (ω : Fin r → K) :
    multiBernoulliSeries z ω =
      PowerSeries.rescale z (PowerSeries.exp K) * ∏ i : Fin r, bernoulliFactor (ω i) := rfl

/-- At rank $r = 0$, `PowerSeries.multiBernoulliSeries z ω` equals $\exp(z X)$. -/
@[simp, grind =]
theorem multiBernoulliSeries_zero_rank (z : K) (ω : Fin 0 → K) :
    multiBernoulliSeries z ω = PowerSeries.rescale z (PowerSeries.exp K) := by
  simp [multiBernoulliSeries_def]

/-- Constant coefficient of `PowerSeries.multiBernoulliSeries z ω`:
$[X^0] = (\prod_i \omega_i)^{-1}$. -/
@[simp, grind =]
theorem constantCoeff_multiBernoulliSeries {r : ℕ} (z : K) (ω : Fin r → K) :
    PowerSeries.constantCoeff (multiBernoulliSeries z ω) = (∏ i : Fin r, ω i)⁻¹ := by
  rw [multiBernoulliSeries_def, map_mul, constantCoeff_rescale_self,
    PowerSeries.constantCoeff_exp, one_mul, map_prod]
  simp only [constantCoeff_bernoulliFactor, Finset.prod_inv_distrib]

/-- Translation factorization in $z$:
`multiBernoulliSeries (z₁ + z₂) ω = rescale z₁ (exp K) * multiBernoulliSeries z₂ ω`. -/
theorem multiBernoulliSeries_add {r : ℕ} (z₁ z₂ : K) (ω : Fin r → K) :
    multiBernoulliSeries (z₁ + z₂) ω =
      PowerSeries.rescale z₁ (PowerSeries.exp K) * multiBernoulliSeries z₂ ω := by
  rw [multiBernoulliSeries_def, multiBernoulliSeries_def,
    ← PowerSeries.exp_mul_exp_eq_exp_add, mul_assoc]

/-- Rank-reduction factorization along `Fin.succAbove i`. -/
theorem multiBernoulliSeries_succAbove {r : ℕ} (z : K) (ω : Fin (r + 1) → K)
    (i : Fin (r + 1)) :
    multiBernoulliSeries z ω =
      multiBernoulliSeries z (ω ∘ Fin.succAbove i) * bernoulliFactor (ω i) := by
  rw [multiBernoulliSeries_def, multiBernoulliSeries_def, Fin.prod_univ_succAbove _ i]
  dsimp only [Function.comp_apply]
  ring

/-- Rank-1 identification of `PowerSeries.multiBernoulliSeries` with a rescaled Bernoulli
polynomial series. -/
theorem multiBernoulliSeries_one (z : K) (ω : Fin 1 → K) :
    multiBernoulliSeries z ω =
      (ω 0)⁻¹ • PowerSeries.rescale (ω 0) (PowerSeries.bernoulliPoly (z / ω 0)) := by
  by_cases hw : ω 0 = 0
  · simp [multiBernoulliSeries_def, hw]
  · have harg : (z / ω 0) * ω 0 = z := div_mul_cancel₀ z hw
    rw [multiBernoulliSeries_def, Fin.prod_univ_one, bernoulliFactor_def,
      PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      PowerSeries.bernoulliPoly_eq_mul_exp (z / ω 0), bernoulliPoly_zero_eq_bernoulliPowerSeries,
      ← bernoulliPoly_zero_eq_bernoulliPowerSeries, map_mul, PowerSeries.rescale_rescale, harg]
    ring

/-- Field homomorphisms preserve `PowerSeries.multiBernoulliSeries`. -/
@[simp, grind =]
theorem map_multiBernoulliSeries {L : Type*} [Field L] [CharZero L] (f : K →+* L) {r : ℕ}
    (z : K) (ω : Fin r → K) :
    PowerSeries.map f (multiBernoulliSeries z ω) = multiBernoulliSeries (f z) (f ∘ ω) := by
  rw [multiBernoulliSeries_def, multiBernoulliSeries_def, map_mul, ← PowerSeries.rescale_map,
    PowerSeries.map_exp, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ map_bernoulliFactor f (ω i)

/-- Formal exponential generating product identity for `PowerSeries.multiBernoulliSeries` when
all $\omega_i \ne 0$:
$\bigl(\prod_{i=1}^r (\exp(\omega_i X) - 1)\bigr)\,G_{r}(z \mid \underline{\omega}; X) =
X^r \exp(z X)$. -/
theorem prod_exp_sub_one_mul_multiBernoulliSeries {r : ℕ} (z : K) {ω : Fin r → K}
    (hω : ∀ i, ω i ≠ 0) :
    (∏ i : Fin r, (PowerSeries.rescale (ω i) (PowerSeries.exp K) - 1)) *
        multiBernoulliSeries z ω =
      PowerSeries.X ^ r * PowerSeries.rescale z (PowerSeries.exp K) := by
  rw [multiBernoulliSeries_def, mul_left_comm, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : Fin r,
      (PowerSeries.rescale (ω i) (PowerSeries.exp K) - 1) * bernoulliFactor (ω i)) =
      PowerSeries.X ^ r := by
    calc
      (∏ i : Fin r,
          (PowerSeries.rescale (ω i) (PowerSeries.exp K) - 1) * bernoulliFactor (ω i))
          = ∏ _i : Fin r, (PowerSeries.X : PowerSeries K) :=
            Finset.prod_congr rfl fun i _ ↦ exp_sub_one_mul_bernoulliFactor (hω i)
      _ = PowerSeries.X ^ r := by simp
  rw [hprod, mul_comm]

/-- Uniqueness of the formal exponential generating series when all $\omega_i \ne 0$: any power
series satisfying $\bigl(\prod_{i=1}^r (\exp(\omega_i X) - 1)\bigr) F = X^r \exp(z X)$ equals
`PowerSeries.multiBernoulliSeries z ω`. -/
theorem multiBernoulliSeries_eq_of_prod_exp_sub_one_mul {r : ℕ} (z : K) {ω : Fin r → K}
    (hω : ∀ i, ω i ≠ 0) {F : PowerSeries K}
    (hF : (∏ i : Fin r, (PowerSeries.rescale (ω i) (PowerSeries.exp K) - 1)) * F =
      PowerSeries.X ^ r * PowerSeries.rescale z (PowerSeries.exp K)) :
    F = multiBernoulliSeries z ω := by
  have hne : (∏ i : Fin r, (PowerSeries.rescale (ω i) (PowerSeries.exp K) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ hi ↦ ?_
    have hc1 := congr_arg (PowerSeries.coeff 1) hi
    simp only [map_sub, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, pow_one, Nat.factorial_one, Nat.cast_one, div_one, map_one, sub_zero,
      mul_one, map_zero] at hc1
    exact hω i hc1
  exact mul_left_cancel₀ hne (hF.trans (prod_exp_sub_one_mul_multiBernoulliSeries z hω).symm)

/-- Formal shift difference identity at the power series level: if $\omega_i \ne 0$, then
`multiBernoulliSeries (z + ω i) ω - multiBernoulliSeries z ω =
X * multiBernoulliSeries z (ω ∘ Fin.succAbove i)`. -/
theorem multiBernoulliSeries_add_sub {r : ℕ} (z : K) {ω : Fin (r + 1) → K}
    {i : Fin (r + 1)} (hω : ω i ≠ 0) :
    multiBernoulliSeries (z + ω i) ω - multiBernoulliSeries z ω =
      PowerSeries.X * multiBernoulliSeries z (ω ∘ Fin.succAbove i) := by
  rw [add_comm z (ω i), multiBernoulliSeries_add, multiBernoulliSeries_succAbove (z := z) ω i]
  have hsub : PowerSeries.rescale (ω i) (PowerSeries.exp K) *
      (multiBernoulliSeries z (ω ∘ Fin.succAbove i) * bernoulliFactor (ω i)) -
      multiBernoulliSeries z (ω ∘ Fin.succAbove i) * bernoulliFactor (ω i) =
      multiBernoulliSeries z (ω ∘ Fin.succAbove i) *
        ((PowerSeries.rescale (ω i) (PowerSeries.exp K) - 1) * bernoulliFactor (ω i)) := by
    ring
  rw [hsub, exp_sub_one_mul_bernoulliFactor hω, mul_comm]

/-- Formal reflection symmetry of `PowerSeries.multiBernoulliSeries`:
`multiBernoulliSeries (∑ i, ω i - z) ω = evalNegHom (multiBernoulliSeries z ω)`. -/
theorem multiBernoulliSeries_sum_sub {r : ℕ} (z : K) (ω : Fin r → K) :
    multiBernoulliSeries (∑ i, ω i - z) ω = PowerSeries.evalNegHom (multiBernoulliSeries z ω) := by
  rw [multiBernoulliSeries_def, multiBernoulliSeries_def, sub_eq_add_neg,
    ← PowerSeries.exp_mul_exp_eq_exp_add]
  have hsum : PowerSeries.rescale (∑ i, ω i) (PowerSeries.exp K) =
      ∏ i : Fin r, PowerSeries.rescale (ω i) (PowerSeries.exp K) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, ← PowerSeries.exp_mul_exp_eq_exp_add, ih]
  rw [hsum]
  have hre : (∏ i : Fin r, PowerSeries.rescale (ω i) (PowerSeries.exp K)) *
      PowerSeries.rescale (-z) (PowerSeries.exp K) * ∏ i : Fin r, bernoulliFactor (ω i) =
      PowerSeries.rescale (-z) (PowerSeries.exp K) *
        ∏ i : Fin r, PowerSeries.rescale (ω i) (PowerSeries.exp K) * bernoulliFactor (ω i) := by
    rw [Finset.prod_mul_distrib]; ring
  have hprod : (∏ i : Fin r,
      PowerSeries.rescale (ω i) (PowerSeries.exp K) * bernoulliFactor (ω i)) =
      PowerSeries.evalNegHom (∏ i : Fin r, bernoulliFactor (ω i)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_comm, bernoulliFactor_mul_rescale_exp]
  rw [hre, hprod, map_mul, PowerSeries.evalNegHom, PowerSeries.rescale_rescale, mul_neg_one]

/-- Simultaneous negation symmetry of `PowerSeries.multiBernoulliSeries`:
`multiBernoulliSeries (-z) (-ω) = (-1 : K) ^ r • evalNegHom (multiBernoulliSeries z ω)`. -/
theorem multiBernoulliSeries_neg {r : ℕ} (z : K) (ω : Fin r → K) :
    multiBernoulliSeries (-z) (-ω) =
      (-1 : K) ^ r • PowerSeries.evalNegHom (multiBernoulliSeries z ω) := by
  rw [multiBernoulliSeries_def, multiBernoulliSeries_def, map_mul, PowerSeries.evalNegHom,
    PowerSeries.rescale_rescale, mul_neg_one, ← PowerSeries.evalNegHom, map_prod,
    PowerSeries.smul_eq_C_mul]
  have hprod : (∏ i : Fin r, bernoulliFactor ((-ω) i)) =
      PowerSeries.C ((-1 : K) ^ r) *
        ∏ i : Fin r, PowerSeries.evalNegHom (bernoulliFactor (ω i)) := by
    have hfac : ∀ i : Fin r,
        bernoulliFactor ((-ω) i) = (-1 : K) • PowerSeries.evalNegHom (bernoulliFactor (ω i)) :=
      fun i ↦ by rw [Pi.neg_apply, bernoulliFactor_neg, neg_one_smul]
    simp_rw [hfac, PowerSeries.smul_eq_C_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin]
    simp only [map_pow, map_neg, map_one]
  rw [hprod, mul_left_comm]

end FactorAndSeries

end PowerSeries

namespace Bernoulli

variable {K : Type*} [Field K] [CharZero K]

/-- The generalized multiple Bernoulli polynomial $B_{r,n}(z \mid \omega_1, \dots, \omega_r)$ over
a characteristic-zero field $K$, defined as $n! [X^n]\,\bigl(\exp(z X)\prod_{i=1}^r
\mathrm{bernoulliFactor}(\omega_i)\bigr)$. -/
noncomputable def multiBernoulli (r n : ℕ) (z : K) (ω : Fin r → K) : K :=
  (n.factorial : K) * PowerSeries.coeff n (PowerSeries.multiBernoulliSeries z ω)

/-- Definitional formula for `Bernoulli.multiBernoulli`. -/
theorem multiBernoulli_def (r n : ℕ) (z : K) (ω : Fin r → K) :
    multiBernoulli r n z ω =
      (n.factorial : K) * PowerSeries.coeff n (PowerSeries.multiBernoulliSeries z ω) := rfl

/-- Extracting the $n$-th coefficient of `PowerSeries.multiBernoulliSeries z ω` recovers
$B_{r,n}(z \mid \underline{\omega}) / n!$. -/
theorem _root_.PowerSeries.coeff_multiBernoulliSeries {r : ℕ} (z : K) (ω : Fin r → K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.multiBernoulliSeries z ω) =
      multiBernoulli r n z ω / (n.factorial : K) := by
  rw [multiBernoulli_def, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Field homomorphisms preserve `Bernoulli.multiBernoulli`. -/
@[simp, grind =]
theorem map_multiBernoulli {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (r n : ℕ) (z : K) (ω : Fin r → K) :
    f (multiBernoulli r n z ω) = multiBernoulli r n (f z) (f ∘ ω) := by
  rw [multiBernoulli_def, multiBernoulli_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    PowerSeries.map_multiBernoulliSeries]

/-- At rank $r = 0$, $B_{0,n}(z \mid \underline{\omega}) = z^n$. -/
@[simp, grind =]
theorem multiBernoulli_zero_rank (n : ℕ) (z : K) (ω : Fin 0 → K) :
    multiBernoulli 0 n z ω = z ^ n := by
  rw [multiBernoulli_def, PowerSeries.multiBernoulliSeries_zero_rank, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast]
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

/-- At degree $n = 0$, $B_{r,0}(z \mid \underline{\omega}) = (\prod_{i=1}^r \omega_i)^{-1}$. -/
@[simp, grind =]
theorem multiBernoulli_zero_deg (r : ℕ) (z : K) (ω : Fin r → K) :
    multiBernoulli r 0 z ω = (∏ i : Fin r, ω i)⁻¹ := by
  rw [multiBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_multiBernoulliSeries]

/-- At rank $r = 1$, $B_{1,n}(z \mid \omega_0) = \omega_0^n / \omega_0 \cdot B_n(z / \omega_0)$. -/
@[simp, grind =]
theorem multiBernoulli_one (n : ℕ) (z : K) (ω : Fin 1 → K) :
    multiBernoulli 1 n z ω =
      (ω 0) ^ n / ω 0 * Polynomial.aeval (z / ω 0) (Polynomial.bernoulli n) := by
  rw [multiBernoulli_def, PowerSeries.multiBernoulliSeries_one, PowerSeries.coeff_smul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_bernoulliPoly, smul_eq_mul,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast]
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_mul_inv]
  field_simp [hfac]

/-- At rank $r = 1$ with unit parameter $\omega_0 = 1$, $B_{1,n}(z \mid 1)$ reduces to the
classical Bernoulli polynomial $B_n(z)$. -/
theorem multiBernoulli_one_ones (n : ℕ) (z : K) :
    multiBernoulli 1 n z (fun _ ↦ 1) = Polynomial.aeval z (Polynomial.bernoulli n) := by
  simp

private lemma coeff_bernoulliFactor_le_three {w : K} (hw : w ≠ 0) :
    PowerSeries.coeff 0 (PowerSeries.bernoulliFactor w) = w⁻¹ ∧
    PowerSeries.coeff 1 (PowerSeries.bernoulliFactor w) = algebraMap ℚ K (-1 / 2) ∧
    PowerSeries.coeff 2 (PowerSeries.bernoulliFactor w) = w * algebraMap ℚ K (1 / 12) ∧
    PowerSeries.coeff 3 (PowerSeries.bernoulliFactor w) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [PowerSeries.coeff_bernoulliFactor]
  · rw [PowerSeries.coeff_bernoulliFactor_succ hw 0]
    norm_num [pow_zero, one_mul, _root_.bernoulli_one]
  · rw [PowerSeries.coeff_bernoulliFactor_succ hw 1]
    norm_num [pow_one, _root_.bernoulli_two]
  · rw [PowerSeries.coeff_bernoulliFactor_succ hw 2,
      _root_.bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)]
    simp

/-- Explicit formula at $r = 2$, $n = 2$:
$B_{2,2}(z \mid \omega_0, \omega_1) =
\frac{z^2 - (\omega_0 + \omega_1) z + (\omega_0^2 + 3\omega_0\omega_1 + \omega_1^2) / 6}
{\omega_0 \omega_1}$. -/
@[simp, grind =]
theorem multiBernoulli_two_two (z : K) (ω : Fin 2 → K) :
    multiBernoulli 2 2 z ω =
      (z ^ 2 - (ω 0 + ω 1) * z + (ω 0 ^ 2 + 3 * ω 0 * ω 1 + ω 1 ^ 2) / 6) / (ω 0 * ω 1) := by
  by_cases h0 : ω 0 = 0
  · simp [multiBernoulli_def, PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_two, h0]
  by_cases h1 : ω 1 = 0
  · simp [multiBernoulli_def, PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_two, h1]
  have hc0 := coeff_bernoulliFactor_le_three h0
  have hc1 := coeff_bernoulliFactor_le_three h1
  rw [multiBernoulli_def, PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_two,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.reduceSub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [hc0.1, hc0.2.1, hc0.2.2.1, hc1.1, hc1.2.1, hc1.2.2.1]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, div_one, map_one, map_div₀, map_neg, map_ofNat]
  field_simp [h0, h1]
  ring

/-- Explicit formula at $r = 3$, $n = 3$:
$B_{3,3}(z \mid \omega_0, \omega_1, \omega_2) =
\frac{z^3 - \frac{3}{2} e_1 z^2 + \frac{1}{2}(\omega_0^2 + \omega_1^2 + \omega_2^2 + 3 e_2) z -
\frac{1}{4} e_1 e_2}{\omega_0 \omega_1 \omega_2}$ where $e_1 = \omega_0 + \omega_1 + \omega_2$
and $e_2 = \omega_0\omega_1 + \omega_1\omega_2 + \omega_2\omega_0$. -/
@[simp, grind =]
theorem multiBernoulli_three_three (z : K) (ω : Fin 3 → K) :
    multiBernoulli 3 3 z ω =
      (z ^ 3 - 3 / 2 * (ω 0 + ω 1 + ω 2) * z ^ 2 +
        (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 + 3 * (ω 0 * ω 1 + ω 1 * ω 2 + ω 2 * ω 0)) / 2 * z -
        (ω 0 + ω 1 + ω 2) * (ω 0 * ω 1 + ω 1 * ω 2 + ω 2 * ω 0) / 4) / (ω 0 * ω 1 * ω 2) := by
  by_cases h0 : ω 0 = 0
  · simp [multiBernoulli_def, PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_three, h0]
  by_cases h1 : ω 1 = 0
  · simp [multiBernoulli_def, PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_three, h1]
  by_cases h2 : ω 2 = 0
  · simp [multiBernoulli_def, PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_three, h2]
  have hc0 := coeff_bernoulliFactor_le_three h0
  have hc1 := coeff_bernoulliFactor_le_three h1
  have hc2 := coeff_bernoulliFactor_le_three h2
  rw [multiBernoulli_def, PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_three,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.reduceSub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [hc0.1, hc0.2.1, hc0.2.2.1, hc0.2.2.2,
    hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2, hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    show (3 : ℕ).factorial = 6 by decide, Nat.cast_one, Nat.cast_ofNat, div_one, map_one,
    map_div₀, map_neg, map_ofNat]
  field_simp [h0, h1, h2]
  ring

/-- Symmetry of `Bernoulli.multiBernoulli` under permutations of the parameter tuple $\omega$. -/
theorem multiBernoulli_perm (r n : ℕ) (z : K) (ω : Fin r → K) (σ : Equiv.Perm (Fin r)) :
    multiBernoulli r n z (ω ∘ σ) = multiBernoulli r n z ω := by
  rw [multiBernoulli_def, multiBernoulli_def, PowerSeries.multiBernoulliSeries_def,
    PowerSeries.multiBernoulliSeries_def]
  have hprod : (∏ i : Fin r, PowerSeries.bernoulliFactor ((ω ∘ σ) i)) =
      ∏ i : Fin r, PowerSeries.bernoulliFactor (ω i) :=
    Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  rw [hprod]

/-- Scaling homogeneity of `Bernoulli.multiBernoulli`:
$B_{r,n}(c z \mid c \underline{\omega}) = c^n / c^r \cdot B_{r,n}(z \mid \underline{\omega})$. -/
theorem multiBernoulli_smul (r n : ℕ) (c z : K) (ω : Fin r → K) :
    multiBernoulli r n (c * z) (fun i ↦ c * ω i) = c ^ n / c ^ r * multiBernoulli r n z ω := by
  by_cases hc : c = 0
  · subst hc
    cases r with
    | zero =>
      cases n with
      | zero => simp
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    | succ r =>
      have h0 : PowerSeries.multiBernoulliSeries (0 : K) (fun _ : Fin (r + 1) ↦ (0 : K)) = 0 := by
        rw [PowerSeries.multiBernoulliSeries_def, Fin.prod_univ_succ,
          PowerSeries.bernoulliFactor_zero, zero_mul, mul_zero]
      simp [multiBernoulli_def, h0, zero_pow (Nat.succ_ne_zero r)]
  · have hser : PowerSeries.multiBernoulliSeries (c * z) (fun i ↦ c * ω i) =
        (c ^ r)⁻¹ • PowerSeries.rescale c (PowerSeries.multiBernoulliSeries z ω) := by
      rw [PowerSeries.multiBernoulliSeries_def, PowerSeries.multiBernoulliSeries_def, map_mul,
        PowerSeries.rescale_rescale, mul_comm z c, PowerSeries.smul_eq_C_mul]
      have hprod : (∏ i : Fin r, PowerSeries.bernoulliFactor (c * ω i)) =
          PowerSeries.C (c ^ r)⁻¹ *
            PowerSeries.rescale c (∏ i : Fin r, PowerSeries.bernoulliFactor (ω i)) := by
        rw [map_prod]
        have hfac : ∀ i : Fin r, PowerSeries.bernoulliFactor (c * ω i) =
            PowerSeries.C c⁻¹ * PowerSeries.rescale c (PowerSeries.bernoulliFactor (ω i)) := by
          intro i
          rw [PowerSeries.bernoulliFactor_def, PowerSeries.bernoulliFactor_def,
            PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul,
            PowerSeries.rescale_C_self, PowerSeries.rescale_rescale, mul_comm (ω i) c, mul_inv_rev,
            map_mul]
          ring
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
          ← map_pow, inv_pow]
      rw [hprod]
      ring
    rw [multiBernoulli_def, multiBernoulli_def, hser, PowerSeries.coeff_smul,
      PowerSeries.coeff_rescale, smul_eq_mul, div_eq_mul_inv]
    ring

/-- Appell addition formula for `Bernoulli.multiBernoulli`:
$B_{r,n}(z_1 + z_2 \mid \underline{\omega}) =
\sum_{k=0}^n \binom{n}{k} B_{r,k}(z_1 \mid \underline{\omega}) z_2^{n-k}$. -/
theorem multiBernoulli_add (r n : ℕ) (z₁ z₂ : K) (ω : Fin r → K) :
    multiBernoulli r n (z₁ + z₂) ω =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * multiBernoulli r k z₁ ω * z₂ ^ (n - k) := by
  rw [multiBernoulli_def, add_comm z₁ z₂, PowerSeries.multiBernoulliSeries_add,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hk1 : n.succ - 1 - k = n - k := by omega
  have hk2 : n - (n - k) = k := by omega
  rw [hk1, hk2, PowerSeries.coeff_multiBernoulliSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
    Rat.cast_one, Rat.cast_natCast]
  have hch : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
      (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk0, hnk0]
  rw [← hch]; ring

/-- Monomial expansion of `Bernoulli.multiBernoulli` in $z$:
$B_{r,n}(z \mid \underline{\omega}) =
\sum_{k=0}^n \binom{n}{k} B_{r,k}(0 \mid \underline{\omega}) z^{n-k}$. -/
theorem multiBernoulli_eq_sum (r n : ℕ) (z : K) (ω : Fin r → K) :
    multiBernoulli r n z ω =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * multiBernoulli r k 0 ω * z ^ (n - k) := by
  simpa only [zero_add] using multiBernoulli_add r n 0 z ω

/-- Shift difference identity for `Bernoulli.multiBernoulli`: when $\omega_i \ne 0$,
$B_{r+1, n+1}(z + \omega_i \mid \underline{\omega}) - B_{r+1, n+1}(z \mid \underline{\omega}) =
(n + 1) B_{r, n}(z \mid \underline{\omega} \circ \mathrm{succAbove}(i))$. -/
theorem multiBernoulli_succ_add_sub {r : ℕ} (n : ℕ) (z : K) {ω : Fin (r + 1) → K}
    {i : Fin (r + 1)} (hω : ω i ≠ 0) :
    multiBernoulli (r + 1) (n + 1) (z + ω i) ω - multiBernoulli (r + 1) (n + 1) z ω =
      ((n + 1 : ℕ) : K) * multiBernoulli r n z (ω ∘ Fin.succAbove i) := by
  rw [multiBernoulli_def, multiBernoulli_def, multiBernoulli_def, ← mul_sub, ← map_sub,
    PowerSeries.multiBernoulliSeries_add_sub z hω, PowerSeries.coeff_succ_X_mul,
    Nat.factorial_succ, Nat.cast_mul]
  ring

/-- Reflection symmetry of `Bernoulli.multiBernoulli` under $z \mapsto \sum_i \omega_i - z$:
$B_{r,n}(\sum_i \omega_i - z \mid \underline{\omega}) =
(-1)^n B_{r,n}(z \mid \underline{\omega})$. -/
theorem multiBernoulli_sum_sub (r n : ℕ) (z : K) (ω : Fin r → K) :
    multiBernoulli r n (∑ i, ω i - z) ω = (-1 : K) ^ n * multiBernoulli r n z ω := by
  rw [multiBernoulli_def, multiBernoulli_def, PowerSeries.multiBernoulliSeries_sum_sub,
    PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  ring

/-- Simultaneous negation symmetry of `Bernoulli.multiBernoulli`:
$B_{r,n}(-z \mid -\underline{\omega}) = (-1)^{n + r} B_{r,n}(z \mid \underline{\omega})$. -/
theorem multiBernoulli_neg (r n : ℕ) (z : K) (ω : Fin r → K) :
    multiBernoulli r n (-z) (-ω) = (-1 : K) ^ (n + r) * multiBernoulli r n z ω := by
  rw [multiBernoulli_def, multiBernoulli_def, PowerSeries.multiBernoulliSeries_neg,
    PowerSeries.coeff_smul, PowerSeries.evalNegHom, PowerSeries.coeff_rescale, smul_eq_mul,
    pow_add]
  ring

/-- Parameter-negation identity for `Bernoulli.multiBernoulli`:
$B_{r,n}(z \mid -\underline{\omega}) =
(-1)^r B_{r,n}(z + \sum_i \omega_i \mid \underline{\omega})$. -/
theorem multiBernoulli_neg_param (r n : ℕ) (z : K) (ω : Fin r → K) :
    multiBernoulli r n z (-ω) = (-1 : K) ^ r * multiBernoulli r n (z + ∑ i, ω i) ω := by
  have h1 := multiBernoulli_neg r n (-z) ω
  rw [neg_neg] at h1
  have h2 := multiBernoulli_sum_sub r n (z + ∑ i, ω i) ω
  rw [show ∑ i, ω i - (z + ∑ i, ω i) = -z by ring] at h2
  have hsq : (-1 : K) ^ n * (-1 : K) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc multiBernoulli r n z (-ω)
    _ = (-1 : K) ^ (n + r) * multiBernoulli r n (-z) ω := h1
    _ = (-1 : K) ^ n * (-1 : K) ^ r * ((-1 : K) ^ n * multiBernoulli r n (z + ∑ i, ω i) ω) := by
        rw [pow_add, h2]
    _ = ((-1 : K) ^ n * (-1 : K) ^ n) * ((-1 : K) ^ r * multiBernoulli r n (z + ∑ i, ω i) ω) := by
        ring
    _ = (-1 : K) ^ r * multiBernoulli r n (z + ∑ i, ω i) ω := by rw [hsq, one_mul]

/-- The multiple Bernoulli polynomial in $K[X]$ whose evaluation at $z \in K$ is
`Bernoulli.multiBernoulli r n z ω`. -/
noncomputable def multiBernoulliPoly (r n : ℕ) (ω : Fin r → K) : Polynomial K :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.monomial (n - k) ((n.choose k : K) * multiBernoulli r k 0 ω)

/-- Definitional formula for `Bernoulli.multiBernoulliPoly`. -/
theorem multiBernoulliPoly_def (r n : ℕ) (ω : Fin r → K) :
    multiBernoulliPoly r n ω =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.monomial (n - k) ((n.choose k : K) * multiBernoulli r k 0 ω) := rfl

/-- Evaluating `Bernoulli.multiBernoulliPoly r n ω` at $z \in K$ returns
`Bernoulli.multiBernoulli r n z ω`. -/
@[simp, grind =]
theorem eval_multiBernoulliPoly (r n : ℕ) (z : K) (ω : Fin r → K) :
    (multiBernoulliPoly r n ω).eval z = multiBernoulli r n z ω := by
  rw [multiBernoulliPoly_def, Polynomial.eval_finsetSum, multiBernoulli_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- Algebraic derivative identity for `Bernoulli.multiBernoulliPoly`:
$\frac{\mathrm{d}}{\mathrm{d}X} B_{r, n+1}(X \mid \underline{\omega}) =
(n + 1) B_{r, n}(X \mid \underline{\omega})$. -/
theorem derivative_multiBernoulliPoly (r n : ℕ) (ω : Fin r → K) :
    (multiBernoulliPoly r (n + 1) ω).derivative =
      ((n + 1 : ℕ) : Polynomial K) * multiBernoulliPoly r n ω := by
  simp_rw [multiBernoulliPoly_def, Polynomial.derivative_sum, Polynomial.derivative_monomial,
    Nat.sub_sub, Nat.add_sub_add_right]
  rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self, tsub_self, Nat.cast_zero,
    mul_zero, map_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial]
  congr 1
  have hch : ((n + 1).choose k : K) * ((n + 1 - k : ℕ) : K) =
      ((n + 1 : ℕ) : K) * (n.choose k : K) := by
    have hnat : (n + 1).choose k * (n + 1 - k) = (n + 1) * n.choose k := by
      rw [mul_comm (n + 1), Nat.choose_mul_succ_eq n k]
    exact_mod_cast hnat
  linear_combination multiBernoulli r k 0 ω * hch

/-- Analytic $\mathrm{d}/\mathrm{d}z$ derivative identity for `Bernoulli.multiBernoulli` over any
characteristic-zero nontrivially normed field $K$ (in particular $\mathbb{R}$ and $\mathbb{C}$). -/
theorem hasDerivAt_multiBernoulli {F : Type*} [NontriviallyNormedField F] [CharZero F]
    (r n : ℕ) (z : F) (ω : Fin r → F) :
    HasDerivAt (fun w : F ↦ multiBernoulli r (n + 1) w ω)
      (((n + 1 : ℕ) : F) * multiBernoulli r n z ω) z := by
  have hfun : (fun w : F ↦ multiBernoulli r (n + 1) w ω) =
      fun w : F ↦ (multiBernoulliPoly r (n + 1) ω).eval w :=
    funext fun w ↦ (eval_multiBernoulliPoly r (n + 1) w ω).symm
  rw [hfun]
  refine (Polynomial.hasDerivAt (multiBernoulliPoly r (n + 1) ω) z).congr_deriv ?_
  rw [derivative_multiBernoulliPoly, Polynomial.eval_mul, Polynomial.eval_natCast,
    eval_multiBernoulliPoly]

/-- Analytic `deriv` identity for `Bernoulli.multiBernoulli` over any characteristic-zero
nontrivially normed field $F$. -/
theorem deriv_multiBernoulli {F : Type*} [NontriviallyNormedField F] [CharZero F]
    (r n : ℕ) (z : F) (ω : Fin r → F) :
    deriv (fun w : F ↦ multiBernoulli r (n + 1) w ω) z =
      ((n + 1 : ℕ) : F) * multiBernoulli r n z ω :=
  (hasDerivAt_multiBernoulli r n z ω).deriv

end Bernoulli

end FormalMultipleBernoulli

section AnalyticMultipleBernoulli

namespace Bernoulli

open Complex Topology
open scoped NNReal ENNReal

/-- The complex analytic generating kernel of the generalized multiple Bernoulli polynomials:
$G_r(z \mid \underline{\omega}; x) =
e^{z x} \prod_{i=1}^r \omega_i^{-1} g(0, \omega_i x)$, agreeing with
$\frac{x^r e^{z x}}{\prod_{i=1}^r (e^{\omega_i x} - 1)}$ when $x \ne 0$ and all $\omega_i \ne 0$. -/
noncomputable def multiBernoulliGenKernel {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (x : ℂ) : ℂ :=
  Complex.exp (z * x) * ∏ i : Fin r, (ω i)⁻¹ * bernoulliGenKernel 0 (ω i * x)

/-- Definitional formula for `Bernoulli.multiBernoulliGenKernel`. -/
theorem multiBernoulliGenKernel_def {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (x : ℂ) :
    multiBernoulliGenKernel z ω x =
      Complex.exp (z * x) * ∏ i : Fin r, (ω i)⁻¹ * bernoulliGenKernel 0 (ω i * x) := rfl

/-- At $x = 0$, `Bernoulli.multiBernoulliGenKernel z ω 0` equals $(\prod_i \omega_i)^{-1}$. -/
@[simp, grind =]
theorem multiBernoulliGenKernel_zero {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) :
    multiBernoulliGenKernel z ω 0 = (∏ i : Fin r, ω i)⁻¹ := by
  simp [multiBernoulliGenKernel_def, Finset.prod_inv_distrib]

/-- At rank $r = 0$, `Bernoulli.multiBernoulliGenKernel z ω x` equals $e^{z x}$. -/
@[simp, grind =]
theorem multiBernoulliGenKernel_zero_rank (z : ℂ) (ω : Fin 0 → ℂ) (x : ℂ) :
    multiBernoulliGenKernel z ω x = Complex.exp (z * x) := by
  simp [multiBernoulliGenKernel_def]

/-- Away from $x = 0$ when all $\omega_i \ne 0$, `Bernoulli.multiBernoulliGenKernel z ω x` equals
$\frac{x^r e^{z x}}{\prod_{i=1}^r (e^{\omega_i x} - 1)}$. -/
theorem multiBernoulliGenKernel_of_ne_zero {r : ℕ} (z : ℂ) {ω : Fin r → ℂ} (hω : ∀ i, ω i ≠ 0)
    {x : ℂ} (hx : x ≠ 0) :
    multiBernoulliGenKernel z ω x =
      x ^ r * Complex.exp (z * x) / ∏ i : Fin r, (Complex.exp (ω i * x) - 1) := by
  rw [multiBernoulliGenKernel_def]
  have hprod : (∏ i : Fin r, (ω i)⁻¹ * bernoulliGenKernel 0 (ω i * x)) =
      x ^ r / ∏ i : Fin r, (Complex.exp (ω i * x) - 1) := by
    calc
      (∏ i : Fin r, (ω i)⁻¹ * bernoulliGenKernel 0 (ω i * x))
          = ∏ i : Fin r, (x / (Complex.exp (ω i * x) - 1)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [bernoulliGenKernel_of_ne_zero 0 (mul_ne_zero (hω i) hx), zero_mul,
              Complex.exp_zero, mul_one, mul_div_assoc',
              inv_mul_cancel_left₀ (hω i)]
      _ = x ^ r / ∏ i : Fin r, (Complex.exp (ω i * x) - 1) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
  rw [hprod]
  ring

/-- Complex differentiability of $x \mapsto G_r(z \mid \underline{\omega}; x)$ at every point $x$
satisfying $\|\omega_i x\| < 2\pi$ for all $i$. -/
theorem differentiableAt_multiBernoulliGenKernel {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) {x : ℂ}
    (hx : ∀ i, ‖ω i * x‖ < 2 * Real.pi) :
    DifferentiableAt ℂ (multiBernoulliGenKernel z ω) x := by
  have heq : multiBernoulliGenKernel z ω = fun w : ℂ ↦
      Complex.exp (z * w) * ∏ i : Fin r, (ω i)⁻¹ * bernoulliGenKernel 0 (ω i * w) :=
    funext fun w ↦ multiBernoulliGenKernel_def z ω w
  rw [heq]
  refine ((differentiableAt_id.const_mul z).cexp).mul ?_
  refine DifferentiableAt.fun_finsetProd fun i _ ↦ ?_
  have hd : DifferentiableAt ℂ (fun w : ℂ ↦ bernoulliGenKernel 0 (ω i * w)) x :=
    (differentiableAt_bernoulliGenKernel 0 (hx i)).comp x (differentiableAt_id.const_mul (ω i))
  exact hd.const_mul (ω i)⁻¹

/-- Complex differentiability of $x \mapsto G_r(z \mid \underline{\omega}; x)$ on
$\bigcap_{i=1}^r \{x \in \mathbb{C} : \|\omega_i x\| < 2\pi\}$. -/
theorem differentiableOn_multiBernoulliGenKernel {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) :
    DifferentiableOn ℂ (multiBernoulliGenKernel z ω)
      {x : ℂ | ∀ i : Fin r, ‖ω i * x‖ < 2 * Real.pi} :=
  fun _ hx ↦ (differentiableAt_multiBernoulliGenKernel z ω hx).differentiableWithinAt

private lemma isOpen_multiBernoulliDisk {r : ℕ} (ω : Fin r → ℂ) :
    IsOpen {x : ℂ | ∀ i : Fin r, ‖ω i * x‖ < 2 * Real.pi} := by
  have heq : {x : ℂ | ∀ i : Fin r, ‖ω i * x‖ < 2 * Real.pi} =
      ⋂ i : Fin r, {x : ℂ | ‖ω i * x‖ < 2 * Real.pi} := by ext x; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const

/-- Complex analyticity of $x \mapsto G_r(z \mid \underline{\omega}; x)$ on
$\bigcap_{i=1}^r \{x \in \mathbb{C} : \|\omega_i x\| < 2\pi\}$. -/
theorem analyticOnNhd_multiBernoulliGenKernel {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) :
    AnalyticOnNhd ℂ (multiBernoulliGenKernel z ω)
      {x : ℂ | ∀ i : Fin r, ‖ω i * x‖ < 2 * Real.pi} :=
  (differentiableOn_multiBernoulliGenKernel z ω).analyticOnNhd (isOpen_multiBernoulliDisk ω)

/-- Joint continuity of $(z, x) \mapsto G_r(z \mid \underline{\omega}; x)$ on
$\mathbb{C} \times \bigcap_{i=1}^r \{x \in \mathbb{C} : \|\omega_i x\| < 2\pi\}$. -/
theorem continuousOn_uncurry_multiBernoulliGenKernel {r : ℕ} (ω : Fin r → ℂ) :
    ContinuousOn (fun q : ℂ × ℂ ↦ multiBernoulliGenKernel q.1 ω q.2)
      (Set.univ ×ˢ {x : ℂ | ∀ i : Fin r, ‖ω i * x‖ < 2 * Real.pi}) := by
  have heq : (fun q : ℂ × ℂ ↦ multiBernoulliGenKernel q.1 ω q.2) = fun q : ℂ × ℂ ↦
      Complex.exp (q.1 * q.2) * ∏ i : Fin r, (ω i)⁻¹ * bernoulliGenKernel 0 (ω i * q.2) :=
    funext fun q ↦ multiBernoulliGenKernel_def q.1 ω q.2
  rw [heq]
  have h1 : ContinuousOn (fun q : ℂ × ℂ ↦ Complex.exp (q.1 * q.2))
      (Set.univ ×ˢ {x : ℂ | ∀ i : Fin r, ‖ω i * x‖ < 2 * Real.pi}) :=
    (Complex.continuous_exp.comp (continuous_fst.mul continuous_snd)).continuousOn
  refine h1.mul (continuousOn_finsetProd Finset.univ fun i _ ↦ ?_)
  refine continuousOn_const.mul ?_
  have hkern : ContinuousOn (fun q : ℂ × ℂ ↦ bernoulliGenKernel 0 (ω i * q.2))
      (Set.univ ×ˢ {x : ℂ | ∀ j : Fin r, ‖ω j * x‖ < 2 * Real.pi}) := by
    refine continuousOn_uncurry_bernoulliGenKernel.comp
      ((continuous_const.prodMk (continuous_const.mul continuous_snd)).continuousOn) ?_
    intro q hq
    exact ⟨trivial, hq.2 i⟩
  exact hkern

private lemma hasSum_and_summable_norm_multiBernoulliSeries (r : ℕ) (z : ℂ) (ω : Fin r → ℂ)
    {x : ℂ} (hx : ∀ i, ‖ω i * x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.multiBernoulliSeries z ω) * x ^ n)
      (multiBernoulliGenKernel z ω x) ∧
    Summable
      (fun n : ℕ ↦ ‖PowerSeries.coeff n (PowerSeries.multiBernoulliSeries z ω) * x ^ n‖) := by
  induction r with
  | zero =>
    have hcoeff : ∀ n : ℕ,
        PowerSeries.coeff n (PowerSeries.multiBernoulliSeries z ω) * x ^ n =
          (z * x) ^ n / (n.factorial : ℂ) := fun n ↦ by
      rw [PowerSeries.multiBernoulliSeries_zero_rank, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
        mul_pow]
      ring
    simp_rw [hcoeff, multiBernoulliGenKernel_zero_rank]
    refine ⟨?_, ?_⟩
    · simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (z * x)
    · refine (Real.summable_pow_div_factorial ‖z * x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun n ↦ ?_
      rw [norm_div, norm_pow, Complex.norm_natCast]
  | succ r ih =>
    have hrec := ih (ω ∘ Fin.succ) fun i ↦ hx i.succ
    have hfac_sum : HasSum
        (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.bernoulliFactor (ω 0)) * x ^ n)
        ((ω 0)⁻¹ * bernoulliGenKernel 0 (ω 0 * x)) := by
      have h0 := (hasSum_aeval_bernoulli_mul_pow_div_factorial 0 (hx 0)).mul_left (ω 0)⁻¹
      refine h0.congr_fun fun n ↦ ?_
      rw [PowerSeries.coeff_bernoulliFactor, ← Polynomial.eval_map_algebraMap,
        Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero, mul_pow]
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
      ring
    have hfac_norm : Summable
        (fun n : ℕ ↦ ‖PowerSeries.coeff n (PowerSeries.bernoulliFactor (ω 0)) * x ^ n‖) := by
      have hn0 := (summable_norm_aeval_bernoulli_mul_pow_div_factorial 0 (hx 0)).mul_left
        ‖(ω 0)⁻¹‖
      refine hn0.congr fun n ↦ ?_
      rw [PowerSeries.coeff_bernoulliFactor, ← Polynomial.eval_map_algebraMap,
        Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero, mul_pow, ← norm_mul]
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
      congr 1
      ring
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hrec.2 hfac_norm
    rw [hrec.1.tsum_eq, hfac_sum.tsum_eq] at hcauchy
    have hterm : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1),
          (PowerSeries.coeff k (PowerSeries.multiBernoulliSeries z (ω ∘ Fin.succ)) * x ^ k) *
            (PowerSeries.coeff (n - k) (PowerSeries.bernoulliFactor (ω 0)) * x ^ (n - k))) =
          PowerSeries.coeff n (PowerSeries.multiBernoulliSeries z ω) * x ^ n := fun n ↦ by
      rw [PowerSeries.multiBernoulliSeries_succAbove z ω 0]
      have hsucc : (Fin.succAbove (0 : Fin (r + 1))) = Fin.succ := rfl
      rw [hsucc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk)]
    have hkern : multiBernoulliGenKernel z (ω ∘ Fin.succ) x *
        ((ω 0)⁻¹ * bernoulliGenKernel 0 (ω 0 * x)) = multiBernoulliGenKernel z ω x := by
      rw [multiBernoulliGenKernel_def, multiBernoulliGenKernel_def, Fin.prod_univ_succ]
      dsimp only [Function.comp_apply]
      ring
    have hnorm_sum := summable_norm_sum_mul_range_of_summable_norm hrec.2 hfac_norm
    refine ⟨?_, ?_⟩
    · rw [← hkern]
      exact hcauchy.congr_fun fun n ↦ (hterm n).symm
    · exact hnorm_sum.congr fun n ↦ by rw [hterm n]

/-- Convergent exponential generating series of `Bernoulli.multiBernoulli` on
$\bigcap_{i=1}^r \{x \in \mathbb{C} : \|\omega_i x\| < 2\pi\}$. -/
theorem hasSum_multiBernoulli_mul_pow_div_factorial {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) {x : ℂ}
    (hx : ∀ i, ‖ω i * x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ))
      (multiBernoulliGenKernel z ω x) := by
  refine (hasSum_and_summable_norm_multiBernoulliSeries r z ω hx).1.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_multiBernoulliSeries, div_mul_eq_mul_div]

/-- `tsum` evaluation of the multiple Bernoulli exponential generating series on
$\bigcap_{i=1}^r \{x \in \mathbb{C} : \|\omega_i x\| < 2\pi\}$. -/
theorem tsum_multiBernoulli_mul_pow_div_factorial {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) {x : ℂ}
    (hx : ∀ i, ‖ω i * x‖ < 2 * Real.pi) :
    (∑' n : ℕ, multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ)) =
      multiBernoulliGenKernel z ω x :=
  (hasSum_multiBernoulli_mul_pow_div_factorial z ω hx).tsum_eq

/-- Absolute summability of the multiple Bernoulli exponential generating series on
$\bigcap_{i=1}^r \{x \in \mathbb{C} : \|\omega_i x\| < 2\pi\}$. -/
theorem summable_norm_multiBernoulli_mul_pow_div_factorial {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) {x : ℂ}
    (hx : ∀ i, ‖ω i * x‖ < 2 * Real.pi) :
    Summable (fun n : ℕ ↦ ‖multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ)‖) := by
  refine (hasSum_and_summable_norm_multiBernoulliSeries r z ω hx).2.congr fun n ↦ ?_
  rw [PowerSeries.coeff_multiBernoulliSeries, div_mul_eq_mul_div]

/-- Convergent exponential generating series of `Bernoulli.multiBernoulli` in rational-function
form when all $\omega_i \ne 0$, $x \ne 0$, and $\|\omega_i x\| < 2\pi$:
$\sum_{n=0}^\infty B_{r,n}(z \mid \underline{\omega}) \frac{x^n}{n!} =
\frac{x^r e^{z x}}{\prod_{i=1}^r (e^{\omega_i x} - 1)}$. -/
theorem hasSum_multiBernoulli_mul_pow_div_factorial_of_ne_zero {r : ℕ} (z : ℂ) {ω : Fin r → ℂ}
    (hω : ∀ i, ω i ≠ 0) {x : ℂ} (hx0 : x ≠ 0) (hx : ∀ i, ‖ω i * x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ))
      (x ^ r * Complex.exp (z * x) / ∏ i : Fin r, (Complex.exp (ω i * x) - 1)) := by
  rw [← multiBernoulliGenKernel_of_ne_zero z hω hx0]
  exact hasSum_multiBernoulli_mul_pow_div_factorial z ω hx

/-- `tsum` form of the analytic multiple Bernoulli exponential generating identity for $x \ne 0$
with all $\omega_i \ne 0$ and $\|\omega_i x\| < 2\pi$:
$\frac{x^r e^{z x}}{\prod_{i=1}^r (e^{\omega_i x} - 1)} =
\sum_{n=0}^\infty B_{r,n}(z \mid \underline{\omega}) \frac{x^n}{n!}$. -/
theorem tsum_multiBernoulli_mul_pow_div_factorial_of_ne_zero {r : ℕ} (z : ℂ) {ω : Fin r → ℂ}
    (hω : ∀ i, ω i ≠ 0) {x : ℂ} (hx0 : x ≠ 0) (hx : ∀ i, ‖ω i * x‖ < 2 * Real.pi) :
    x ^ r * Complex.exp (z * x) / ∏ i : Fin r, (Complex.exp (ω i * x) - 1) =
      ∑' n : ℕ, multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ) :=
  (hasSum_multiBernoulli_mul_pow_div_factorial_of_ne_zero z hω hx0 hx).tsum_eq.symm

private lemma exists_radius_between {r : ℕ} (ω : Fin r → ℂ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i, ‖ω i‖ * R < 2 * Real.pi) :
    ∃ R' : ℝ, R < R' ∧ 0 < R' ∧ ∀ i, ‖ω i‖ * R' < 2 * Real.pi := by
  cases r with
  | zero => exact ⟨R + 1, by linarith, by linarith, fun i ↦ Fin.elim0 i⟩
  | succ r =>
    let b : Fin (r + 1) → ℝ := fun i ↦ if ω i = 0 then R + 1 else 2 * Real.pi / ‖ω i‖
    let S' : ℝ := Finset.univ.inf' Finset.univ_nonempty b
    have hRS' : R < S' := by
      rw [Finset.lt_inf'_iff]
      intro i _
      dsimp only [b]
      split_ifs with hi
      · linarith
      · exact (lt_div_iff₀' (norm_pos_iff.mpr hi)).mpr (hR i)
    refine ⟨(R + S') / 2, by linarith, by linarith, fun i ↦ ?_⟩
    by_cases hi : ω i = 0
    · simp [hi, Real.pi_pos]
    · have hS'le : S' ≤ 2 * Real.pi / ‖ω i‖ := by
        simpa [b, hi] using Finset.inf'_le (f := b) (Finset.mem_univ i)
      have hlt : (R + S') / 2 < 2 * Real.pi / ‖ω i‖ := by linarith
      exact (lt_div_iff₀' (norm_pos_iff.mpr hi)).mp hlt

private lemma hasFPowerSeriesOnBall_multiBernoulliGenKernel {r : ℕ} (z : ℂ) (ω : Fin r → ℂ)
    {R₁ : ℝ} (hR1_pos : 0 < R₁) (hR1 : ∀ i, ‖ω i‖ * R₁ < 2 * Real.pi) :
    HasFPowerSeriesOnBall (multiBernoulliGenKernel z ω)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ multiBernoulli r n z ω / (n.factorial : ℂ))
      0 (ENNReal.ofReal R₁) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ multiBernoulli r n z ω / (n.factorial : ℂ)
  have hrad : ENNReal.ofReal R₁ ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_
    have hs_lt : (s : ℝ) < R₁ := by
      rwa [← ENNReal.ofReal_lt_ofReal_iff hR1_pos, ENNReal.ofReal_coe_nnreal]
    have hx : ∀ i, ‖ω i * (s : ℂ)‖ < 2 * Real.pi := fun i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
      calc ‖ω i‖ * (s : ℝ)
        _ ≤ ‖ω i‖ * R₁ := mul_le_mul_of_nonneg_left hs_lt.le (norm_nonneg _)
        _ < 2 * Real.pi := hR1 i
    have hnorm :=
      (hasSum_multiBernoulli_mul_pow_div_factorial z ω hx).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg, Complex.norm_natCast, norm_div,
      Complex.norm_natCast]
    ring
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR1_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : ‖y‖ < R₁ := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff hR1_pos] at hy
  have hy_disk : ∀ i, ‖ω i * y‖ < 2 * Real.pi := fun i ↦ by
    rw [norm_mul]
    calc ‖ω i‖ * ‖y‖
      _ ≤ ‖ω i‖ * R₁ := mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg _)
      _ < 2 * Real.pi := hR1 i
  exact (hasSum_multiBernoulli_mul_pow_div_factorial z ω hy_disk).congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_div_right_comm]

/-- At $x = 0$, the $n$-th complex derivative of $x \mapsto G_r(z \mid \underline{\omega}; x)$
equals $B_{r,n}(z \mid \underline{\omega})$. -/
theorem iteratedDeriv_multiBernoulliGenKernel_zero {r : ℕ} (z : ℂ) (ω : Fin r → ℂ) (n : ℕ) :
    iteratedDeriv n (multiBernoulliGenKernel z ω) 0 = multiBernoulli r n z ω := by
  obtain ⟨R₁, _, hR1_pos, hR1⟩ := exists_radius_between ω (R := 0) le_rfl (by simp [Real.pi_pos])
  have hfac := (hasFPowerSeriesOnBall_multiBernoulliGenKernel z ω hR1_pos hR1).factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  rw [← hfac, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma cauchyPowerSeries_multiBernoulliGenKernel_apply {r : ℕ} (z : ℂ) (ω : Fin r → ℂ)
    {R' : ℝ} (hR0 : 0 < R') (hR : ∀ i, ‖ω i‖ * R' < 2 * Real.pi) (n : ℕ) :
    cauchyPowerSeries (multiBernoulliGenKernel z ω) 0 R' n (fun _ ↦ (1 : ℂ)) =
      multiBernoulli r n z ω / (n.factorial : ℂ) := by
  have hd : DifferentiableOn ℂ (multiBernoulliGenKernel z ω) (Metric.closedBall 0 R') := by
    refine (differentiableOn_multiBernoulliGenKernel z ω).mono fun w hw i ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt (hR i)
  have hRnn : (0 : ℝ≥0) < ⟨R', hR0.le⟩ := by exact_mod_cast hR0
  have hfac := (hd.hasFPowerSeriesOnBall hRnn).factorial_smul 1 n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    iteratedDeriv_multiBernoulliGenKernel_zero, nsmul_eq_mul] at hfac
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rwa [eq_div_iff hfn, mul_comm]

/-- Uniform Cauchy coefficient estimate for `Bernoulli.multiBernoulli` on bounded subsets
$\|z\| \le M$: for any radius $R' > 0$ satisfying $\|\omega_i\| R' < 2\pi$ for all $i$, there
exists $C > 0$ such that $\|B_{r,n}(z \mid \underline{\omega}) / n!\| \le C / (R')^n$ for all
$\|z\| \le M$ and all $n \in \mathbb{N}$. -/
theorem exists_norm_multiBernoulli_div_factorial_le {r : ℕ} (M : ℝ) (ω : Fin r → ℂ)
    {R' : ℝ} (hR0 : 0 < R') (hR : ∀ i, ‖ω i‖ * R' < 2 * Real.pi) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ M → ∀ n : ℕ,
      ‖multiBernoulli r n z ω / (n.factorial : ℂ)‖ ≤ C / R' ^ n := by
  let K : Set (ℂ × ℂ) := Metric.closedBall 0 M ×ˢ Metric.sphere 0 R'
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) M).prod (isCompact_sphere (0 : ℂ) R')
  have hK_cont : ContinuousOn (fun q : ℂ × ℂ ↦ multiBernoulliGenKernel q.1 ω q.2) K := by
    refine (continuousOn_uncurry_multiBernoulliGenKernel ω).mono fun q hq ↦ ⟨trivial, fun i ↦ ?_⟩
    have hsp : ‖q.2‖ = R' := by simpa [Metric.mem_sphere, dist_zero_right] using hq.2
    rw [norm_mul, hsp]
    exact hR i
  obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  let C : ℝ := max B 0 + 1
  refine ⟨C, by dsimp only [C]; positivity, fun z hz n ↦ ?_⟩
  have hcoeff := cauchyPowerSeries_multiBernoulliGenKernel_apply z ω hR0 hR n
  have hop : ‖cauchyPowerSeries (multiBernoulliGenKernel z ω) 0 R' n (fun _ ↦ (1 : ℂ))‖ ≤
      ‖cauchyPowerSeries (multiBernoulliGenKernel z ω) 0 R' n‖ := by
    simpa only [Finset.prod_const_one, norm_one, one_pow, mul_one] using
      (cauchyPowerSeries (multiBernoulliGenKernel z ω) 0 R' n).le_opNorm (fun _ ↦ (1 : ℂ))
  rw [← hcoeff]
  refine hop.trans ((norm_cauchyPowerSeries_le (multiBernoulliGenKernel z ω) 0 R' n).trans ?_)
  have hcircle : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      ‖multiBernoulliGenKernel z ω (circleMap 0 R' θ)‖ ≤ C := fun θ _ ↦ by
    have hmem : (z, circleMap 0 R' θ) ∈ K :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz, by simp [abs_of_pos hR0]⟩
    have hleB := hB (z, circleMap 0 R' θ) hmem
    dsimp only [C]; linarith [le_max_left B 0]
  have hint_le : (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
      ‖multiBernoulliGenKernel z ω (circleMap 0 R' θ)‖) ≤
      ∫ _ : ℝ in (0 : ℝ)..2 * Real.pi, C := by
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_ intervalIntegrable_const ?_
    · have hcont_z : ContinuousOn (multiBernoulliGenKernel z ω) (Metric.sphere 0 R') :=
        (differentiableOn_multiBernoulliGenKernel z ω).continuousOn.mono fun w hw i ↦ by
          have hsp : ‖w‖ = R' := by simpa [Metric.mem_sphere, dist_zero_right] using hw
          rw [norm_mul, hsp]
          exact hR i
      exact (continuous_norm.comp_continuousOn
        (hcont_z.comp (continuous_circleMap 0 R').continuousOn fun _ _ ↦ by
          simp [abs_of_pos hR0])).intervalIntegrable
    · intro θ hθ; exact hcircle θ (Set.uIcc_of_le Real.two_pi_pos.le ▸ hθ)
  have hint_const : (∫ _ : ℝ in (0 : ℝ)..2 * Real.pi, C) = 2 * Real.pi * C := by simp [mul_comm]
  have havg : (2 * Real.pi)⁻¹ *
      (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖multiBernoulliGenKernel z ω (circleMap 0 R' θ)‖) ≤ C := by
    calc (2 * Real.pi)⁻¹ *
          (∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖multiBernoulliGenKernel z ω (circleMap 0 R' θ)‖)
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * C) := by
          rw [← hint_const]
          exact mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = C := inv_mul_cancel_left₀ Real.two_pi_pos.ne' C
  calc ((2 * Real.pi)⁻¹ *
        ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖multiBernoulliGenKernel z ω (circleMap 0 R' θ)‖) *
        |R'|⁻¹ ^ n
    _ ≤ C * |R'|⁻¹ ^ n := mul_le_mul_of_nonneg_right havg (by positivity)
    _ = C / R' ^ n := by rw [abs_of_pos hR0, inv_pow, div_eq_mul_inv]

/-- Uniform geometric remainder bound on compact subsets $\{z : \|z\| \le M\} \times
\{x : \|x\| \le R\}$ whenever $0 \le R$ and $\|\omega_i\| R < 2\pi$ for all $i$. -/
theorem exists_norm_multiBernoulliGenKernel_sub_sum_le {r : ℕ} (M : ℝ) (ω : Fin r → ℂ)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ‖ω i‖ * R < 2 * Real.pi) :
    ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ z : ℂ, ‖z‖ ≤ M → ∀ x : ℂ, ‖x‖ ≤ R → ∀ N : ℕ,
        ‖multiBernoulliGenKernel z ω x -
          ∑ n ∈ Finset.range N, multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ)‖ ≤
          C * ρ ^ N := by
  obtain ⟨R', hRR', hR'0, hR'⟩ := exists_radius_between ω hR0 hR
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_multiBernoulli_div_factorial_le M ω hR'0 hR'
  let ρ : ℝ := R / R'
  have hρ0 : 0 ≤ ρ := div_nonneg hR0 hR'0.le
  have hρ1 : ρ < 1 := (div_lt_one hR'0).mpr hRR'
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  refine ⟨C₀ / (1 - ρ), div_pos hC₀_pos h1ρ, ρ, ⟨hρ0, hρ1⟩, fun z hz x hx N ↦ ?_⟩
  have hdisk : ∀ i, ‖ω i * x‖ < 2 * Real.pi := fun i ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_lt (hR i)
  have hsum := hasSum_multiBernoulli_mul_pow_div_factorial z ω hdisk
  have htail := (hasSum_nat_add_iff' N).mpr hsum
  have htail_eq : multiBernoulliGenKernel z ω x -
      ∑ n ∈ Finset.range N, multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ) =
      ∑' m : ℕ, multiBernoulli r (m + N) z ω * x ^ (m + N) / ((m + N).factorial : ℂ) :=
    htail.tsum_eq.symm
  have hterm_le : ∀ m : ℕ,
      ‖multiBernoulli r (m + N) z ω * x ^ (m + N) / ((m + N).factorial : ℂ)‖ ≤
        C₀ * ρ ^ N * ρ ^ m := fun m ↦ by
    rw [mul_div_right_comm, norm_mul, norm_pow]
    calc ‖multiBernoulli r (m + N) z ω / ((m + N).factorial : ℂ)‖ * ‖x‖ ^ (m + N)
      _ ≤ (C₀ / R' ^ (m + N)) * R ^ (m + N) :=
          mul_le_mul (hC₀ z hz (m + N)) (pow_le_pow_left₀ (norm_nonneg _) hx _)
            (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = C₀ * ρ ^ (m + N) := by dsimp only [ρ]; rw [div_pow]; ring
      _ = C₀ * ρ ^ N * ρ ^ m := by rw [pow_add]; ring
  have hgeom : HasSum (fun m : ℕ ↦ C₀ * ρ ^ N * ρ ^ m) (C₀ * ρ ^ N * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (C₀ * ρ ^ N)
  have hsumm : Summable
      (fun m : ℕ ↦ ‖multiBernoulli r (m + N) z ω * x ^ (m + N) / ((m + N).factorial : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable
  rw [htail_eq]
  calc ‖∑' m : ℕ, multiBernoulli r (m + N) z ω * x ^ (m + N) / ((m + N).factorial : ℂ)‖
    _ ≤ ∑' m : ℕ, ‖multiBernoulli r (m + N) z ω * x ^ (m + N) / ((m + N).factorial : ℂ)‖ :=
        norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' m : ℕ, C₀ * ρ ^ N * ρ ^ m := hsumm.tsum_le_tsum hterm_le hgeom.summable
    _ = C₀ / (1 - ρ) * ρ ^ N := by rw [hgeom.tsum_eq, div_eq_mul_inv]; ring

/-- Uniform geometric remainder bound in rational-function form on compact subsets
$\|z\| \le M$, $0 < \|x\| \le R$ whenever all $\omega_i \ne 0$, $0 \le R$, and
$\|\omega_i\| R < 2\pi$. -/
theorem exists_norm_multiBernoulli_div_sub_sum_le {r : ℕ} (M : ℝ) {ω : Fin r → ℂ}
    (hω : ∀ i, ω i ≠ 0) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ‖ω i‖ * R < 2 * Real.pi) :
    ∃ C > (0 : ℝ), ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      ∀ z : ℂ, ‖z‖ ≤ M → ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ R → ∀ N : ℕ,
        ‖x ^ r * Complex.exp (z * x) / ∏ i : Fin r, (Complex.exp (ω i * x) - 1) -
          ∑ n ∈ Finset.range N, multiBernoulli r n z ω * x ^ n / (n.factorial : ℂ)‖ ≤
          C * ρ ^ N := by
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := exists_norm_multiBernoulliGenKernel_sub_sum_le M ω hR0 hR
  refine ⟨C, hC, ρ, hρ, fun z hz x hx0 hx N ↦ ?_⟩
  rw [← multiBernoulliGenKernel_of_ne_zero z hω hx0]
  exact hbound z hz x hx N

/-- Uniform convergence of the partial sums of the multiple Bernoulli exponential generating series
to `Bernoulli.multiBernoulliGenKernel` on $\{z \in \mathbb{C} : \|z\| \le M\} \times
\{x \in \mathbb{C} : \|x\| \le R\}$ when $0 \le R$ and $\|\omega_i\| R < 2\pi$ for all $i$. -/
theorem tendstoUniformlyOn_multiBernoulli_gen {r : ℕ} (M : ℝ) (ω : Fin r → ℂ)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ i, ‖ω i‖ * R < 2 * Real.pi) :
    TendstoUniformlyOn
      (fun N (p : ℂ × ℂ) ↦
        ∑ n ∈ Finset.range N, multiBernoulli r n p.1 ω * p.2 ^ n / (n.factorial : ℂ))
      (fun p : ℂ × ℂ ↦ multiBernoulliGenKernel p.1 ω p.2)
      Filter.atTop {p : ℂ × ℂ | ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ R} := by
  obtain ⟨R', hRR', hR'0, hR'⟩ := exists_radius_between ω hR0 hR
  obtain ⟨C, _, hC⟩ := exists_norm_multiBernoulli_div_factorial_le M ω hR'0 hR'
  have hmaj : Summable (fun n : ℕ ↦ C * (R / R') ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hR0 hR'0.le) ((div_lt_one hR'0).mpr hRR')).mul_left C
  have hunif := tendstoUniformlyOn_tsum_nat
    (f := fun n (p : ℂ × ℂ) ↦ multiBernoulli r n p.1 ω * p.2 ^ n / (n.factorial : ℂ))
    hmaj (s := {p : ℂ × ℂ | ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ R}) fun n p hp ↦ by
      rw [mul_div_right_comm, norm_mul, norm_pow, div_pow]
      calc ‖multiBernoulli r n p.1 ω / (n.factorial : ℂ)‖ * ‖p.2‖ ^ n
        _ ≤ (C / R' ^ n) * R ^ n :=
            mul_le_mul (hC p.1 hp.1 n) (pow_le_pow_left₀ (norm_nonneg _) hp.2 n)
              (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = C * (R ^ n / R' ^ n) := by ring
  refine hunif.congr_right fun p hp ↦ tsum_multiBernoulli_mul_pow_div_factorial p.1 ω fun i ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hp.2 (norm_nonneg _)).trans_lt (hR i)

end Bernoulli
end AnalyticMultipleBernoulli
section HyperbolicCotangentSeries
namespace PowerSeries

private lemma bernoulliQuot_eq_bernoulliPowerSeries_sub (R : Type*) [CommRing R] [Algebra ℚ R] :
    (1 - PowerSeries.mk fun n ↦
      if 0 < n ∧ Even n then algebraMap ℚ R (_root_.bernoulli n / (n * (n - 2).factorial : ℚ))
      else 0) =
      bernoulliPowerSeries R - PowerSeries.X * PowerSeries.derivative (bernoulliPowerSeries R) := by
  ext n
  rcases n with _ | _ | n
  · simp [bernoulliPowerSeries]
  · simp [bernoulliPowerSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
  · have hpos : 0 < n + 2 := by omega
    rw [map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), zero_sub,
      PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, hpos, true_and]
    have hcast : ((n + 1 : ℕ) : R) + 1 = algebraMap ℚ R ((n + 2 : ℕ) : ℚ) := by
      rw [← Nat.cast_add_one, ← map_natCast (algebraMap ℚ R) (n + 2)]
    rw [hcast, ← map_mul, ← map_sub]
    rcases Nat.even_or_odd (n + 2) with hev | hodd
    · rw [ite_eq_left hev, ← map_neg]
      congr 1
      have hfac2 : ((n + 2).factorial : ℚ) =
          ((n + 2 : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [hfac2]; field_simp [hn0, hn1, hn2]; push_cast; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd),
        _root_.bernoulli_eq_zero_of_odd hodd (by omega : 1 < n + 2)]
      simp

private lemma exp_add_exp_neg_sub_two_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2 =
      (PowerSeries.exp R - 1) ^ 2 * PowerSeries.evalNegHom (PowerSeries.exp R) := by
  have hexp_inv : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  calc PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2
    _ = PowerSeries.exp R * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) +
          PowerSeries.evalNegHom (PowerSeries.exp R) -
          2 * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) := by
        rw [hexp_inv, mul_one, mul_one]
    _ = (PowerSeries.exp R - 1) ^ 2 * PowerSeries.evalNegHom (PowerSeries.exp R) := by ring

/-- Over any commutative $\mathbb{Q}$-algebra $R$, the second-order hyperbolic difference series
$(\exp(X) + \exp(-X) - 2)$ inverts the cotangent-derivative Bernoulli series:
$(\exp(X) + \exp(-X) - 2)\bigl(1 - \sum_{k \ge 1} \frac{B_{2k}}{2k\,(2k - 2)!} X^{2k}\bigr) =
X^2$. -/
theorem exp_add_exp_neg_sub_two_mul_bernoulliQuot (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) *
      (1 - PowerSeries.mk fun n ↦
        if 0 < n ∧ Even n then algebraMap ℚ R (_root_.bernoulli n / (n * (n - 2).factorial : ℚ))
        else 0) =
      PowerSeries.X ^ 2 := by
  rw [bernoulliQuot_eq_bernoulliPowerSeries_sub R]
  have hsq := PowerSeries.bernoulliPowerSeries_sq R
  have hB : bernoulliPowerSeries R -
      PowerSeries.X * PowerSeries.derivative (bernoulliPowerSeries R) =
      bernoulliPowerSeries R ^ 2 + PowerSeries.X * bernoulliPowerSeries R := by
    rw [sq]
    linear_combination -hsq
  rw [hB]
  have h1 := bernoulliPowerSeries_mul_exp_sub_one R
  have hexp_inv : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  have hprod : (PowerSeries.exp R - 1) ^ 2 *
      (bernoulliPowerSeries R ^ 2 + PowerSeries.X * bernoulliPowerSeries R) =
      PowerSeries.X ^ 2 * PowerSeries.exp R := by
    linear_combination
      (bernoulliPowerSeries R * (PowerSeries.exp R - 1) + PowerSeries.X +
        PowerSeries.X * (PowerSeries.exp R - 1)) * h1
  calc
    (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) *
        (bernoulliPowerSeries R ^ 2 + PowerSeries.X * bernoulliPowerSeries R)
        = PowerSeries.evalNegHom (PowerSeries.exp R) *
            ((PowerSeries.exp R - 1) ^ 2 *
              (bernoulliPowerSeries R ^ 2 + PowerSeries.X * bernoulliPowerSeries R)) := by
          rw [exp_add_exp_neg_sub_two_eq]; ring
    _ = PowerSeries.evalNegHom (PowerSeries.exp R) * (PowerSeries.X ^ 2 * PowerSeries.exp R) := by
        rw [hprod]
    _ = PowerSeries.X ^ 2 * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) := by
        ring
    _ = PowerSeries.X ^ 2 := by rw [hexp_inv, mul_one]

/-- Complex specialization of the hyperbolic cotangent-derivative power series identity:
$(\exp(X) + \exp(-X) - 2)\bigl(1 - \sum_{k \ge 1} \frac{B_{2k}}{2k\,(2k - 2)!} X^{2k}\bigr) =
X^2$ in $\mathbb{C}\llbracket X \rrbracket$. -/
theorem exp_add_exp_neg_sub_two_mul_bernoulliQuot_complex :
    (PowerSeries.exp ℂ + PowerSeries.evalNegHom (PowerSeries.exp ℂ) - 2) *
      (1 - PowerSeries.mk fun n ↦
        if 0 < n ∧ Even n then algebraMap ℚ ℂ (_root_.bernoulli n / (n * (n - 2).factorial : ℚ))
        else 0) =
      PowerSeries.X ^ 2 :=
  exp_add_exp_neg_sub_two_mul_bernoulliQuot ℂ

/-- Trigonometric ($i X$-rescaled) cotangent-derivative power series identity in
$\mathbb{C}\llbracket X \rrbracket$:
$(\exp(i X) + \exp(-i X) - 2)\bigl(1 + \sum_{k \ge 1} \frac{(-1)^{k-1} B_{2k}}{2k\,(2k - 2)!}
X^{2k}\bigr) = -X^2$. -/
theorem rescale_I_exp_add_neg_sub_two_mul_bernoulliQuot :
    (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ) - 2) *
      (1 + PowerSeries.mk fun n ↦
        if 0 < n ∧ Even n then
          algebraMap ℚ ℂ ((-1 : ℚ) ^ (n / 2 - 1) * _root_.bernoulli n / (n * (n - 2).factorial : ℚ))
        else 0) =
      -PowerSeries.X ^ 2 := by
  have h := congr_arg (PowerSeries.rescale Complex.I)
    exp_add_exp_neg_sub_two_mul_bernoulliQuot_complex
  have hleft : PowerSeries.rescale Complex.I
      (PowerSeries.exp ℂ + PowerSeries.evalNegHom (PowerSeries.exp ℂ) - 2) =
      PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ) - 2 := by
    rw [map_sub, map_add, PowerSeries.evalNegHom, PowerSeries.rescale_rescale, neg_one_mul,
      show (2 : PowerSeries ℂ) = PowerSeries.C 2 from rfl, PowerSeries.rescale_C_self]
  have hright : PowerSeries.rescale Complex.I (PowerSeries.X ^ 2 : PowerSeries ℂ) =
      -PowerSeries.X ^ 2 := by
    rw [map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one,
      neg_one_mul]
  have hmid : PowerSeries.rescale Complex.I
      (1 - PowerSeries.mk fun n ↦
        if 0 < n ∧ Even n then algebraMap ℚ ℂ (_root_.bernoulli n / (n * (n - 2).factorial : ℚ))
        else 0) =
      1 + PowerSeries.mk fun n ↦
        if 0 < n ∧ Even n then
          algebraMap ℚ ℂ ((-1 : ℚ) ^ (n / 2 - 1) * _root_.bernoulli n / (n * (n - 2).factorial : ℚ))
        else 0 := by
    ext n
    rw [PowerSeries.coeff_rescale, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte, zero_sub, zero_add]
      by_cases hev : Even n
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hm : 1 ≤ n / 2 := by obtain ⟨k, rfl⟩ := hev; omega
        have hn2 : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
        have hI : Complex.I ^ n = -((-1 : ℂ) ^ (n / 2 - 1)) := by
          calc Complex.I ^ n
            _ = Complex.I ^ (2 * (n / 2)) := by rw [hn2]
            _ = (Complex.I ^ 2) ^ (n / 2) := by rw [pow_mul]
            _ = (-1 : ℂ) ^ ((n / 2 - 1) + 1) := by rw [Complex.I_sq, Nat.sub_add_cancel hm]
            _ = -((-1 : ℂ) ^ (n / 2 - 1)) := by rw [pow_succ]; ring
        rw [ite_eq_left ⟨hpos, hev⟩, ite_eq_left ⟨hpos, hev⟩, hI]
        simp only [map_div₀, map_mul, map_pow, map_neg, map_one]
        ring
      · simp [hev]
  rw [map_mul, hleft, hmid, hright] at h
  exact h

/-- Identification of `PowerSeries.multiBernoulliSeries (1 : K) ![1, 1]` with the hyperbolic
cotangent-derivative Bernoulli series:
$G_2(1 \mid 1, 1; X) = 1 - \sum_{k \ge 1} \frac{B_{2k}}{2k\,(2k - 2)!} X^{2k}$. -/
theorem multiBernoulliSeries_one_ones_eq {K : Type*} [Field K] [CharZero K] :
    PowerSeries.multiBernoulliSeries (1 : K) ![1, 1] =
      1 - PowerSeries.mk fun n ↦
        if 0 < n ∧ Even n then algebraMap ℚ K (_root_.bernoulli n / (n * (n - 2).factorial : ℚ))
        else 0 := by
  have h1 := PowerSeries.prod_exp_sub_one_mul_multiBernoulliSeries (1 : K)
    (ω := ![(1 : K), 1]) (fun i ↦ by fin_cases i <;> exact one_ne_zero)
  have h2 := exp_add_exp_neg_sub_two_mul_bernoulliQuot K
  have hprod : (∏ i : Fin 2, (PowerSeries.rescale (![(1 : K), 1] i) (PowerSeries.exp K) - 1)) =
      (PowerSeries.exp K - 1) ^ 2 := by
    rw [Fin.prod_univ_two]
    simp [PowerSeries.rescale_one, sq]
  rw [hprod, PowerSeries.rescale_one, RingHom.id_apply] at h1
  have hexp_inv : PowerSeries.exp K * PowerSeries.evalNegHom (PowerSeries.exp K) = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  have hne : PowerSeries.exp K + PowerSeries.evalNegHom (PowerSeries.exp K) - 2 ≠ 0 := by
    intro h0
    have hc2 := congr_arg (PowerSeries.coeff 2) h0
    rw [map_sub, map_add, PowerSeries.coeff_exp, PowerSeries.evalNegHom,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      show (2 : PowerSeries K) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C,
      ite_eq_right (by decide : (2 : ℕ) ≠ 0)] at hc2
    norm_num [Nat.factorial] at hc2
  apply mul_left_cancel₀ hne
  calc (PowerSeries.exp K + PowerSeries.evalNegHom (PowerSeries.exp K) - 2) *
        PowerSeries.multiBernoulliSeries (1 : K) ![1, 1]
    _ = PowerSeries.evalNegHom (PowerSeries.exp K) *
          ((PowerSeries.exp K - 1) ^ 2 * PowerSeries.multiBernoulliSeries (1 : K) ![1, 1]) := by
        rw [exp_add_exp_neg_sub_two_eq]; ring
    _ = PowerSeries.evalNegHom (PowerSeries.exp K) * (PowerSeries.X ^ 2 * PowerSeries.exp K) := by
        rw [h1]
    _ = PowerSeries.X ^ 2 * (PowerSeries.exp K * PowerSeries.evalNegHom (PowerSeries.exp K)) := by
        ring
    _ = PowerSeries.X ^ 2 := by rw [hexp_inv, mul_one]
    _ = (PowerSeries.exp K + PowerSeries.evalNegHom (PowerSeries.exp K) - 2) *
          (1 - PowerSeries.mk fun n ↦ if 0 < n ∧ Even n then
            algebraMap ℚ K (_root_.bernoulli n / (n * (n - 2).factorial : ℚ)) else 0) := h2.symm

end PowerSeries
end HyperbolicCotangentSeries
section NonVacuityAndSharpness
namespace Bernoulli

/-- Non-vacuity witness at $r = 2$, $n = 2$, $z = 0$, $\omega = (1, 1)$ over any
characteristic-zero field $K$: $B_{2,2}(0 \mid 1, 1) = 5 / 6 \ne 0$. -/
theorem multiBernoulli_two_two_zero_ones_ne_zero {K : Type*} [Field K] [CharZero K] :
    multiBernoulli 2 2 (0 : K) ![1, 1] = algebraMap ℚ K (5 / 6) ∧
      multiBernoulli 2 2 (0 : K) ![1, 1] ≠ 0 := by
  have hval : multiBernoulli 2 2 (0 : K) ![1, 1] = algebraMap ℚ K (5 / 6) := by
    rw [multiBernoulli_two_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero, one_pow, mul_one, mul_zero, div_one,
      map_div₀, map_ofNat]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, ne_eq, map_eq_zero]
  norm_num

/-- Non-vacuity witness at $r = 3$, $n = 3$, $z = 0$, $\omega = (1, 1, 1)$ over any
characteristic-zero field $K$: $B_{3,3}(0 \mid 1, 1, 1) = -9 / 4 \ne 0$. -/
theorem multiBernoulli_three_three_zero_ones_ne_zero {K : Type*} [Field K] [CharZero K] :
    multiBernoulli 3 3 (0 : K) ![1, 1, 1] = algebraMap ℚ K (-9 / 4) ∧
      multiBernoulli 3 3 (0 : K) ![1, 1, 1] ≠ 0 := by
  have hval : multiBernoulli 3 3 (0 : K) ![1, 1, 1] = algebraMap ℚ K (-9 / 4) := by
    rw [multiBernoulli_three_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero, one_pow, mul_one,
      zero_sub, add_zero, div_one, map_div₀, map_neg, map_ofNat]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, ne_eq, map_eq_zero]
  norm_num

/-- Sharpness witness: the normalization $(\exp(w X) - 1)\,\mathrm{bernoulliFactor}(w) = X$
fails at $w = 0$ in $K\llbracket X \rrbracket$. -/
theorem not_exp_sub_one_mul_bernoulliFactor_zero (K : Type*) [Field K] [CharZero K] :
    (PowerSeries.rescale (0 : K) (PowerSeries.exp K) - 1) * PowerSeries.bernoulliFactor (0 : K) ≠
      PowerSeries.X := by
  intro h
  have hc := congr_arg (PowerSeries.coeff 1) h
  simp at hc

/-- Sharpness witness: the formal EGF product identity fails when some parameter $\omega_i = 0$
(for $r = 1$, $z = 0$, $\omega = (0)$). -/
theorem not_prod_exp_sub_one_mul_multiBernoulliSeries_of_zero (K : Type*) [Field K] [CharZero K] :
    (∏ i : Fin 1, (PowerSeries.rescale (![(0 : K)] i) (PowerSeries.exp K) - 1)) *
        PowerSeries.multiBernoulliSeries (0 : K) ![0] ≠
      PowerSeries.X ^ 1 * PowerSeries.rescale (0 : K) (PowerSeries.exp K) := by
  intro h
  have hc := congr_arg (PowerSeries.coeff 1) h
  simp [PowerSeries.multiBernoulliSeries_def] at hc

/-- Sharpness witness: the shift difference identity fails without $\omega_i \ne 0$
(at $r = 0$, $n = 0$, $z = 0$, $\omega = (0)$). -/
theorem not_multiBernoulli_succ_add_sub_of_zero (K : Type*) [Field K] [CharZero K] :
    multiBernoulli 1 1 ((0 : K) + ![0] 0) ![0] - multiBernoulli 1 1 0 ![0] ≠
      ((0 + 1 : ℕ) : K) * multiBernoulli 0 0 0 (![0] ∘ Fin.succAbove 0) := by
  simp

/-- Sharpness witness: the analytic rational-function EGF fails at $x = 0$ when $r = 1$: the
rational expression evaluates by division by zero to $0$, whereas the series evaluates to
$B_{1,0}(0 \mid 1) = 1 \ne 0$. -/
theorem not_multiBernoulliGenKernel_eq_div_at_zero :
    (0 : ℂ) ^ 1 * Complex.exp ((0 : ℂ) * 0) /
        ∏ i : Fin 1, (Complex.exp (![(1 : ℂ)] i * 0) - 1) ≠
      ∑' n : ℕ, multiBernoulli 1 n (0 : ℂ) ![1] * 0 ^ n / (n.factorial : ℂ) := by
  have htsum := (hasSum_multiBernoulli_mul_pow_div_factorial (0 : ℂ) ![(1 : ℂ)]
    (x := 0) (fun _ ↦ by simp [Real.pi_pos])).tsum_eq
  rw [htsum]
  simp

/-- Sharpness witness for the disk radius $\|\omega_i x\| < 2\pi$: at $\omega = (1)$ and
$x = 2\pi i$ ($\|\omega_0 x\| = 2\pi$), the denominator $e^{\omega_0 x} - 1$ vanishes. -/
theorem exists_norm_eq_two_pi_exp_sub_one_eq_zero :
    ∃ x : ℂ, ‖(1 : ℂ) * x‖ = 2 * Real.pi ∧ Complex.exp ((1 : ℂ) * x) - 1 = 0 :=
  ⟨2 * Real.pi * Complex.I, by
    rw [one_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one],
    by rw [one_mul, (exp_sub_one_eq_zero_iff _).mpr ⟨1, by simp⟩]⟩

/-- Sharpness witness for the reflection sign: under $z \mapsto \sum_i \omega_i - z$, the sign
is $(-1)^n$ rather than $(-1)^{n+r}$, failing for $r = 1$, $n = 0$, $z = 0$, $\omega = (1)$. -/
theorem not_multiBernoulli_sum_sub_eq_neg_one_pow_add_rank :
    multiBernoulli 1 0 (∑ i : Fin 1, ![(1 : ℚ)] i - 0) ![1] ≠
      (-1 : ℚ) ^ (0 + 1) * multiBernoulli 1 0 0 ![1] := by
  norm_num

end Bernoulli

end NonVacuityAndSharpness
