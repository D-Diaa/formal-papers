module

public import PaperLib.Probability.Distributions.ComplexWishart.Basic
public import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic

/-!
# $\beta$-Parameterized and Generalized Multivariate Gamma Functions

This module develops the real and complex $\beta$-parameterized multivariate Gamma functions
$\Gamma_m^{\beta}(a)$, the positive-weight and negative-weight (reversed-shift /
Khatri--Hassairi--Lajmi) generalized multivariate Gamma functions $\Gamma_m^{\beta}(a, \kappa)$
and $\Gamma_m^{\beta}(a, -\kappa)$, and the generalized Pochhammer symbol $[a]_\kappa^{\beta}$,
together with exact bridges to `TauCeti.multivariateGamma` ($\beta = 1$) and
`ProbabilityTheory.complexMultivariateGamma` ($\beta = 2$), exact absorption and Khatri reflection
identities, and nontrivial positivity, pole, and shift-reversal sharpness witnesses.

## Main declarations

* `Real.betaMultivariateGamma`, `Complex.betaMultivariateGamma`:
  the real and complex $\beta$-parameterized multivariate Gamma functions
  $\Gamma_m^{\beta}(a) = \pi^{m(m-1)\beta / 4} \prod_{i=0}^{m-1} \Gamma(a - i \beta / 2)$.
* `Real.betaMultivariateGamma_add`, `Complex.betaMultivariateGamma_add`,
  `Real.betaMultivariateGamma_succ`, `Complex.betaMultivariateGamma_succ`,
  `Real.betaMultivariateGamma_eq_prod`, `Complex.betaMultivariateGamma_eq_prod`,
  `Real.betaMultivariateGamma_pos`, `Real.betaMultivariateGamma_eq_zero_iff`,
  `Complex.betaMultivariateGamma_eq_zero_iff`, `Complex.betaMultivariateGamma_ofReal`,
  `Real.measurable_betaMultivariateGamma`:
  dimension-splitting, product, positivity, pole-locus, real-to-complex compatibility, and
  measurability API.
* `Real.betaMultivariateGamma_one_eq_multivariateGamma`,
  `Real.betaMultivariateGamma_two_eq_complexMultivariateGamma`:
  exact bridges to `TauCeti.multivariateGamma` and `ProbabilityTheory.complexMultivariateGamma`.
* `Real.genMultivariateGamma`, `Complex.genMultivariateGamma`,
  `Real.negGenMultivariateGamma`, `Complex.negGenMultivariateGamma`,
  `Real.negGenMultivariateGamma_eq_genMultivariateGamma_rev`,
  `Complex.negGenMultivariateGamma_eq_genMultivariateGamma_rev`:
  positive-weight and reversed-shift negative-weight generalized multivariate Gamma functions and
  their exact reversal duality.
* `Real.genPochhammer`, `Complex.genPochhammer`:
  the generalized Pochhammer symbol
  $[a]_\kappa^{\beta} = \prod_{i=0}^{m-1} (a - i \beta / 2)_{\kappa_i}$ built on `ascPochhammer`.
* `Real.genMultivariateGamma_nat_eq_genPochhammer_mul`,
  `Complex.genMultivariateGamma_nat_eq_genPochhammer_mul`,
  `Real.genMultivariateGamma_nat_div`, `Complex.genMultivariateGamma_nat_div`:
  positive-weight absorption identities for integer weights
  $\kappa : \mathrm{Fin}\, m \to \mathbb{N}$.
* `Real.genPochhammer_mul_negGenMultivariateGamma_nat`,
  `Complex.genPochhammer_mul_negGenMultivariateGamma_nat`,
  `Real.negGenMultivariateGamma_nat_eq_div`, `Complex.negGenMultivariateGamma_nat_eq_div`,
  `Real.genPochhammer_khatri_ne_zero_of_lt`, `Complex.genPochhammer_khatri_ne_zero_of_lt`:
  negative-weight Khatri reflection identities in product and ratio form, with nonvanishing on the
  positive shifted range.
* `Real.betaMultivariateGamma_one_two_two`, `Real.betaMultivariateGamma_one_two_half`,
  `Real.negGenMultivariateGamma_finTwo_ne_unreversed`:
  nontrivial positive, zero/pole, and reversed-shift sharpness witnesses.
-/

public section

noncomputable section

open scoped BigOperators

/-! ### Private one-dimensional Gamma–Pochhammer helpers -/

section PrivateHelpers

private theorem real_ascPochhammer_mul_Gamma {z : ℝ} {n : ℕ}
    (hz : ∀ j < n, z + (j : ℝ) ≠ 0) :
    (ascPochhammer ℝ n).eval z * Real.Gamma z = Real.Gamma (z + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : z + (n : ℝ) ≠ 0 := hz n (Nat.lt_succ_self n)
    have ih' := ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
    rw [ascPochhammer_succ_eval, mul_right_comm, ih', Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one hzn, mul_comm]

private theorem complex_ascPochhammer_mul_Gamma {z : ℂ} {n : ℕ}
    (hz : ∀ j < n, z + (j : ℂ) ≠ 0) :
    (ascPochhammer ℂ n).eval z * Complex.Gamma z = Complex.Gamma (z + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : z + (n : ℂ) ≠ 0 := hz n (Nat.lt_succ_self n)
    have ih' := ih fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)
    rw [ascPochhammer_succ_eval, mul_right_comm, ih', Nat.cast_succ, ← add_assoc,
      Complex.Gamma_add_one _ hzn, mul_comm]

private theorem real_ascPochhammer_one_sub_mul_Gamma_sub {z : ℝ} {n : ℕ}
    (hz : ∀ j < n, z - (n : ℝ) + (j : ℝ) ≠ 0) :
    (ascPochhammer ℝ n).eval (1 - z) * Real.Gamma (z - n) = (-1) ^ n * Real.Gamma z := by
  have h1 : (ascPochhammer ℝ n).eval (1 - z) =
      (-1) ^ n * (ascPochhammer ℝ n).eval (z - (n : ℝ)) := by
    have hneg := ascPochhammer_eval_neg_eq_descPochhammer (R := ℝ) (z - 1) n
    rw [show -(z - 1) = 1 - z by ring, descPochhammer_eval_eq_ascPochhammer] at hneg
    simpa only [show z - 1 - (n : ℝ) + 1 = z - (n : ℝ) by ring] using hneg
  rw [h1, mul_assoc, real_ascPochhammer_mul_Gamma hz, sub_add_cancel]

private theorem complex_ascPochhammer_one_sub_mul_Gamma_sub {z : ℂ} {n : ℕ}
    (hz : ∀ j < n, z - (n : ℂ) + (j : ℂ) ≠ 0) :
    (ascPochhammer ℂ n).eval (1 - z) * Complex.Gamma (z - n) = (-1) ^ n * Complex.Gamma z := by
  have h1 : (ascPochhammer ℂ n).eval (1 - z) =
      (-1) ^ n * (ascPochhammer ℂ n).eval (z - (n : ℂ)) := by
    have hneg := ascPochhammer_eval_neg_eq_descPochhammer (R := ℂ) (z - 1) n
    rw [show -(z - 1) = 1 - z by ring, descPochhammer_eval_eq_ascPochhammer] at hneg
    simpa only [show z - 1 - (n : ℂ) + 1 = z - (n : ℂ) by ring] using hneg
  rw [h1, mul_assoc, complex_ascPochhammer_mul_Gamma hz, sub_add_cancel]

private theorem fin_rev_val_real {m : ℕ} (i : Fin m) :
    ((i.rev : ℕ) : ℝ) = (m : ℝ) - 1 - (i : ℕ) := by
  rw [Fin.val_rev]
  have h1 : (i : ℕ) + 1 ≤ m := i.isLt
  have h2 : m - ((i : ℕ) + 1) + ((i : ℕ) + 1) = m := Nat.sub_add_cancel h1
  have h3 : (((m - ((i : ℕ) + 1) : ℕ) : ℝ) + (((i : ℕ) + 1 : ℕ) : ℝ)) = (m : ℝ) := by
    exact_mod_cast h2
  push_cast at h3
  linarith

private theorem fin_rev_val_complex {m : ℕ} (i : Fin m) :
    ((i.rev : ℕ) : ℂ) = (m : ℂ) - 1 - (i : ℕ) := by
  have h := congrArg ((↑) : ℝ → ℂ) (fin_rev_val_real i)
  simpa using h

private theorem complex_pi_cpow_ne_zero (x : ℝ) :
    (Real.pi : ℂ) ^ (x : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_cpow Real.pi_pos.le]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne'

private theorem complex_sub_shift_ne_neg_nat {z : ℂ} {n k : ℕ} {β : ℝ}
    (hz : (n : ℝ) * β / 2 < z.re) :
    z - (n : ℂ) * (β : ℂ) / 2 ≠ -(k : ℂ) := by
  intro hk
  have hre := congrArg Complex.re hk
  simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.mul_re, Complex.natCast_re,
    Complex.ofReal_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re] at hre
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

end PrivateHelpers

/-! ### Section 1: Real $\beta$-parameterized multivariate Gamma function -/

namespace Real

/-- The real $\beta$-parameterized multivariate Gamma function of dimension `m` and parameter `a`,
defined by $\Gamma_m^{\beta}(a) = \pi^{m(m-1)\beta / 4} \prod_{i=0}^{m-1} \Gamma(a - i \beta / 2)$.
Specializing $\beta = 1$ recovers `TauCeti.multivariateGamma` and $\beta = 2$ recovers
`ProbabilityTheory.complexMultivariateGamma`. -/
def betaMultivariateGamma (β : ℝ) (m : ℕ) (a : ℝ) : ℝ :=
  π ^ ((m : ℝ) * ((m : ℝ) - 1) * β / 4) * ∏ i : Fin m, Real.Gamma (a - (i : ℕ) * β / 2)

/-- The defining formula for `Real.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_def (β : ℝ) (m : ℕ) (a : ℝ) :
    betaMultivariateGamma β m a =
      π ^ ((m : ℝ) * ((m : ℝ) - 1) * β / 4) * ∏ i : Fin m, Real.Gamma (a - (i : ℕ) * β / 2) := by
  rfl

@[simp] theorem betaMultivariateGamma_zero (β a : ℝ) : betaMultivariateGamma β 0 a = 1 := by
  simp [betaMultivariateGamma_def]

@[simp] theorem betaMultivariateGamma_one (β a : ℝ) :
    betaMultivariateGamma β 1 a = Real.Gamma a := by simp [betaMultivariateGamma_def]

/-- Dimension-splitting identity for `Real.betaMultivariateGamma`:
$\Gamma_{p+q}^{\beta}(a) =
  \pi^{p q \beta / 2} \Gamma_p^{\beta}(a) \Gamma_q^{\beta}(a - p \beta / 2)$. -/
theorem betaMultivariateGamma_add (β : ℝ) (p q : ℕ) (a : ℝ) :
    betaMultivariateGamma β (p + q) a =
      π ^ ((p : ℝ) * (q : ℝ) * β / 2) *
        betaMultivariateGamma β p a * betaMultivariateGamma β q (a - (p : ℝ) * β / 2) := by
  have hprod : (∏ i : Fin (p + q), Real.Gamma (a - (i : ℕ) * β / 2)) =
      (∏ i : Fin p, Real.Gamma (a - (i : ℕ) * β / 2)) *
        ∏ j : Fin q, Real.Gamma (a - (p : ℝ) * β / 2 - (j : ℕ) * β / 2) := by
    rw [Fin.prod_univ_add]; simp only [Fin.val_castAdd, Fin.val_natAdd]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  have hexp : ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) * β / 4 =
      (p : ℝ) * (q : ℝ) * β / 2 +
        ((p : ℝ) * ((p : ℝ) - 1) * β / 4 + (q : ℝ) * ((q : ℝ) - 1) * β / 4) := by
    push_cast; ring
  rw [betaMultivariateGamma_def, betaMultivariateGamma_def, betaMultivariateGamma_def, hprod, hexp,
    Real.rpow_add pi_pos, Real.rpow_add pi_pos]
  ring

/-- One-step dimension recursion for `Real.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_succ (β : ℝ) (m : ℕ) (a : ℝ) :
    betaMultivariateGamma β (m + 1) a =
      π ^ ((m : ℝ) * β / 2) * betaMultivariateGamma β m a * Real.Gamma (a - (m : ℝ) * β / 2) := by
  rw [betaMultivariateGamma_add, betaMultivariateGamma_one]; norm_num

/-- Row-wise product expansion of `Real.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_eq_prod (β : ℝ) (m : ℕ) (a : ℝ) :
    betaMultivariateGamma β m a =
      ∏ i : Fin m, π ^ ((i : ℕ) * β / 2) * Real.Gamma (a - (i : ℕ) * β / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [betaMultivariateGamma_succ, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Positivity of `Real.betaMultivariateGamma` whenever every shifted argument `a - i * β / 2`
is strictly positive (requiring no sign restriction on `β`). -/
theorem betaMultivariateGamma_pos_of_forall {β : ℝ} {m : ℕ} {a : ℝ}
    (ha : ∀ i : Fin m, (i : ℕ) * β / 2 < a) :
    0 < betaMultivariateGamma β m a := by
  rw [betaMultivariateGamma_def]
  exact mul_pos (rpow_pos_of_pos pi_pos _)
    (Finset.prod_pos fun i _ ↦ Gamma_pos_of_pos (sub_pos.mpr (ha i)))

/-- Positivity of `Real.betaMultivariateGamma` on the classical range
`((m : ℝ) - 1) * β / 2 < a` for nonnegative `β`. -/
theorem betaMultivariateGamma_pos {β : ℝ} {m : ℕ} {a : ℝ} (hβ : 0 ≤ β)
    (ha : ((m : ℝ) - 1) * β / 2 < a) :
    0 < betaMultivariateGamma β m a := by
  refine betaMultivariateGamma_pos_of_forall fun i ↦ ?_
  have hlt : ((i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
  nlinarith

/-- Nonvanishing of `Real.betaMultivariateGamma` on the classical positive range. -/
theorem betaMultivariateGamma_ne_zero {β : ℝ} {m : ℕ} {a : ℝ} (hβ : 0 ≤ β)
    (ha : ((m : ℝ) - 1) * β / 2 < a) :
    betaMultivariateGamma β m a ≠ 0 :=
  (betaMultivariateGamma_pos hβ ha).ne'

/-- Exact pole-vanishing locus of `Real.betaMultivariateGamma`: it vanishes if and only if some
factor sits at a nonpositive integer. -/
theorem betaMultivariateGamma_eq_zero_iff (β : ℝ) (m : ℕ) (a : ℝ) :
    betaMultivariateGamma β m a = 0 ↔ ∃ i : Fin m, ∃ k : ℕ, a - (i : ℕ) * β / 2 = -k := by
  rw [betaMultivariateGamma_def, mul_eq_zero,
    or_iff_right (rpow_pos_of_pos pi_pos _).ne', Finset.prod_eq_zero_iff]
  simp [Real.Gamma_eq_zero_iff]

/-- Ratio of two real $\beta$-multivariate Gamma values of the same dimension cancels the power of
$\pi$. -/
theorem betaMultivariateGamma_div (β : ℝ) (m : ℕ) (a b : ℝ) :
    betaMultivariateGamma β m a / betaMultivariateGamma β m b =
      ∏ i : Fin m, Real.Gamma (a - (i : ℕ) * β / 2) / Real.Gamma (b - (i : ℕ) * β / 2) := by
  rw [betaMultivariateGamma_def, betaMultivariateGamma_def,
    mul_div_mul_left _ _ (rpow_pos_of_pos pi_pos _).ne', Finset.prod_div_distrib]

/-- `Real.betaMultivariateGamma β m` is Borel measurable in its shape parameter `a`. -/
@[fun_prop]
theorem measurable_betaMultivariateGamma (β : ℝ) (m : ℕ) :
    Measurable (betaMultivariateGamma β m) := by
  rw [funext (betaMultivariateGamma_def β m)]
  exact measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
    Real.measurable_Gamma.comp (measurable_id.sub_const _))

/-- Exact bridge to `TauCeti.multivariateGamma` at $\beta = 1$. -/
@[simp] theorem betaMultivariateGamma_one_eq_multivariateGamma (m : ℕ) (a : ℝ) :
    betaMultivariateGamma 1 m a = TauCeti.multivariateGamma m a := by
  rw [betaMultivariateGamma_def, TauCeti.multivariateGamma_def]; simp only [mul_one]

/-- Exact bridge to `ProbabilityTheory.complexMultivariateGamma` at $\beta = 2$. -/
@[simp] theorem betaMultivariateGamma_two_eq_complexMultivariateGamma (m : ℕ) (a : ℝ) :
    betaMultivariateGamma 2 m a = ProbabilityTheory.complexMultivariateGamma m a := by
  rw [betaMultivariateGamma_def, ProbabilityTheory.complexMultivariateGamma_def]
  have hpow : π ^ ((m : ℝ) * ((m : ℝ) - 1) * 2 / 4) = π ^ (m * (m - 1) / 2) := by
    rw [← Real.rpow_natCast]; congr 1
    cases m with
    | zero => simp
    | succ k =>
      have heven : 2 ∣ (k + 1) * k := by
        simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      rw [Nat.add_sub_cancel, Nat.cast_div heven (by norm_num)]; push_cast; ring
  rw [hpow]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring

end Real

/-! ### Section 2: Complex $\beta$-parameterized multivariate Gamma function -/

namespace Complex

/-- The complex $\beta$-parameterized multivariate Gamma function of dimension `m` and complex
parameter `a`, defined by
$\Gamma_m^{\beta}(a) = \pi^{m(m-1)\beta / 4} \prod_{i=0}^{m-1} \Gamma(a - i \beta / 2)$. -/
def betaMultivariateGamma (β : ℝ) (m : ℕ) (a : ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ (((m : ℝ) * ((m : ℝ) - 1) * β / 4 : ℝ) : ℂ)) *
    ∏ i : Fin m, Complex.Gamma (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2)

/-- The defining formula for `Complex.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_def (β : ℝ) (m : ℕ) (a : ℂ) :
    betaMultivariateGamma β m a =
      ((Real.pi : ℂ) ^ (((m : ℝ) * ((m : ℝ) - 1) * β / 4 : ℝ) : ℂ)) *
        ∏ i : Fin m, Complex.Gamma (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2) := by rfl

@[simp] theorem betaMultivariateGamma_zero (β : ℝ) (a : ℂ) :
    betaMultivariateGamma β 0 a = 1 := by simp [betaMultivariateGamma_def]

@[simp] theorem betaMultivariateGamma_one (β : ℝ) (a : ℂ) :
    betaMultivariateGamma β 1 a = Complex.Gamma a := by simp [betaMultivariateGamma_def]

/-- Dimension-splitting identity for `Complex.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_add (β : ℝ) (p q : ℕ) (a : ℂ) :
    betaMultivariateGamma β (p + q) a =
      ((Real.pi : ℂ) ^ (((p : ℝ) * (q : ℝ) * β / 2 : ℝ) : ℂ)) *
        betaMultivariateGamma β p a *
          betaMultivariateGamma β q (a - (p : ℂ) * (β : ℂ) / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hprod : (∏ i : Fin (p + q), Complex.Gamma (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2)) =
      (∏ i : Fin p, Complex.Gamma (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2)) *
        ∏ j : Fin q, Complex.Gamma (a - (p : ℂ) * (β : ℂ) / 2 - ((j : ℕ) : ℂ) * (β : ℂ) / 2) := by
    rw [Fin.prod_univ_add]; simp only [Fin.val_castAdd, Fin.val_natAdd]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  have hexp : ((((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) * β / 4 : ℝ) : ℂ) =
      (((p : ℝ) * (q : ℝ) * β / 2 : ℝ) : ℂ) +
        ((((p : ℝ) * ((p : ℝ) - 1) * β / 4 : ℝ) : ℂ) +
          (((q : ℝ) * ((q : ℝ) - 1) * β / 4 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [betaMultivariateGamma_def, betaMultivariateGamma_def, betaMultivariateGamma_def, hprod, hexp,
    Complex.cpow_add _ _ hpi, Complex.cpow_add _ _ hpi]
  ring

/-- One-step dimension recursion for `Complex.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_succ (β : ℝ) (m : ℕ) (a : ℂ) :
    betaMultivariateGamma β (m + 1) a =
      ((Real.pi : ℂ) ^ (((m : ℝ) * β / 2 : ℝ) : ℂ)) *
        betaMultivariateGamma β m a * Complex.Gamma (a - (m : ℂ) * (β : ℂ) / 2) := by
  rw [betaMultivariateGamma_add, betaMultivariateGamma_one]; norm_num

/-- Row-wise product expansion of `Complex.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_eq_prod (β : ℝ) (m : ℕ) (a : ℂ) :
    betaMultivariateGamma β m a =
      ∏ i : Fin m, ((Real.pi : ℂ) ^ ((((i : ℕ) : ℝ) * β / 2 : ℝ) : ℂ)) *
        Complex.Gamma (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [betaMultivariateGamma_succ, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Compatibility of `Complex.betaMultivariateGamma` with `Real.betaMultivariateGamma` along the
real axis. -/
@[simp]
theorem betaMultivariateGamma_ofReal (β : ℝ) (m : ℕ) (a : ℝ) :
    betaMultivariateGamma β m (a : ℂ) = (Real.betaMultivariateGamma β m a : ℂ) := by
  rw [betaMultivariateGamma_def, Real.betaMultivariateGamma_def, Complex.ofReal_mul,
    Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl

/-- Exact pole-vanishing locus of `Complex.betaMultivariateGamma`. -/
theorem betaMultivariateGamma_eq_zero_iff (β : ℝ) (m : ℕ) (a : ℂ) :
    betaMultivariateGamma β m a = 0 ↔
      ∃ i : Fin m, ∃ k : ℕ, a - ((i : ℕ) : ℂ) * (β : ℂ) / 2 = -k := by
  rw [betaMultivariateGamma_def, mul_eq_zero, or_iff_right (complex_pi_cpow_ne_zero _),
    Finset.prod_eq_zero_iff]
  simp [Complex.Gamma_eq_zero_iff]

/-- Nonvanishing of `Complex.betaMultivariateGamma` when every shifted argument has positive real
part. -/
theorem betaMultivariateGamma_ne_zero_of_forall_re {β : ℝ} {m : ℕ} {a : ℂ}
    (ha : ∀ i : Fin m, (i : ℕ) * β / 2 < a.re) :
    betaMultivariateGamma β m a ≠ 0 := by
  rw [ne_eq, betaMultivariateGamma_eq_zero_iff]
  exact fun ⟨i, _, hk⟩ ↦ complex_sub_shift_ne_neg_nat (ha i) hk

/-- Nonvanishing of `Complex.betaMultivariateGamma` on the right half-plane
`((m : ℝ) - 1) * β / 2 < a.re` for nonnegative `β`. -/
theorem betaMultivariateGamma_ne_zero {β : ℝ} {m : ℕ} {a : ℂ} (hβ : 0 ≤ β)
    (ha : ((m : ℝ) - 1) * β / 2 < a.re) :
    betaMultivariateGamma β m a ≠ 0 := by
  refine betaMultivariateGamma_ne_zero_of_forall_re fun i ↦ ?_
  have hlt : ((i : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
  nlinarith

/-- Ratio of two complex $\beta$-multivariate Gamma values of the same dimension cancels the power
of $\pi$. -/
theorem betaMultivariateGamma_div (β : ℝ) (m : ℕ) (a b : ℂ) :
    betaMultivariateGamma β m a / betaMultivariateGamma β m b =
      ∏ i : Fin m,
        Complex.Gamma (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2) /
          Complex.Gamma (b - ((i : ℕ) : ℂ) * (β : ℂ) / 2) := by
  rw [betaMultivariateGamma_def, betaMultivariateGamma_def,
    mul_div_mul_left _ _ (complex_pi_cpow_ne_zero _), Finset.prod_div_distrib]

end Complex

/-! ### Section 3: Generalized multivariate Gamma functions (real and complex) -/

namespace Real

/-- The positive-weight generalized multivariate Gamma function
$\Gamma_m^{\beta}(a, \kappa) =
  \pi^{m(m-1)\beta / 4} \prod_{i=0}^{m-1} \Gamma(a + \kappa_i - i \beta / 2)$. -/
def genMultivariateGamma (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) : ℝ :=
  π ^ ((m : ℝ) * ((m : ℝ) - 1) * β / 4) *
    ∏ i : Fin m, Real.Gamma (a + κ i - (i : ℕ) * β / 2)

/-- The defining formula for `Real.genMultivariateGamma`. -/
theorem genMultivariateGamma_def (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) :
    genMultivariateGamma β a κ =
      π ^ ((m : ℝ) * ((m : ℝ) - 1) * β / 4) *
        ∏ i : Fin m, Real.Gamma (a + κ i - (i : ℕ) * β / 2) := by
  rfl

/-- The negative-weight (reversed-shift / Khatri--Hassairi--Lajmi) generalized multivariate Gamma
function
$\Gamma_m^{\beta}(a, -\kappa) =
  \pi^{m(m-1)\beta / 4} \prod_{i=0}^{m-1} \Gamma(a - \kappa_i - (m - 1 - i)\beta / 2)$. -/
def negGenMultivariateGamma (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) : ℝ :=
  π ^ ((m : ℝ) * ((m : ℝ) - 1) * β / 4) *
    ∏ i : Fin m, Real.Gamma (a - κ i - (i.rev : ℕ) * β / 2)

/-- The defining formula for `Real.negGenMultivariateGamma`. -/
theorem negGenMultivariateGamma_def (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) :
    negGenMultivariateGamma β a κ =
      π ^ ((m : ℝ) * ((m : ℝ) - 1) * β / 4) *
        ∏ i : Fin m, Real.Gamma (a - κ i - (i.rev : ℕ) * β / 2) := by
  rfl

/-- Exact reversal duality between `Real.negGenMultivariateGamma` and `Real.genMultivariateGamma`:
reindexing the product via `Fin.revPerm` equates $\Gamma_m^{\beta}(a, -\kappa)$ with
$\Gamma_m^{\beta}(a, i \mapsto -\kappa_{m - 1 - i})$. -/
theorem negGenMultivariateGamma_eq_genMultivariateGamma_rev (β : ℝ) {m : ℕ} (a : ℝ)
    (κ : Fin m → ℝ) :
    negGenMultivariateGamma β a κ = genMultivariateGamma β a (fun i ↦ -κ i.rev) := by
  rw [negGenMultivariateGamma_def, genMultivariateGamma_def]
  congr 1
  refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, sub_eq_add_neg]

@[simp] theorem genMultivariateGamma_zero_dim (β a : ℝ) (κ : Fin 0 → ℝ) :
    genMultivariateGamma β a κ = 1 := by simp [genMultivariateGamma_def]

@[simp] theorem negGenMultivariateGamma_zero_dim (β a : ℝ) (κ : Fin 0 → ℝ) :
    negGenMultivariateGamma β a κ = 1 := by simp [negGenMultivariateGamma_def]

@[simp] theorem genMultivariateGamma_zero_weight (β : ℝ) (m : ℕ) (a : ℝ) :
    genMultivariateGamma β a (0 : Fin m → ℝ) = betaMultivariateGamma β m a := by
  simp [genMultivariateGamma_def, betaMultivariateGamma_def]

@[simp] theorem negGenMultivariateGamma_zero_weight (β : ℝ) (m : ℕ) (a : ℝ) :
    negGenMultivariateGamma β a (0 : Fin m → ℝ) = betaMultivariateGamma β m a := by
  rw [negGenMultivariateGamma_eq_genMultivariateGamma_rev]
  have h0 : (fun i : Fin m ↦ -(0 : Fin m → ℝ) i.rev) = (0 : Fin m → ℝ) := by ext i; simp
  rw [h0, genMultivariateGamma_zero_weight]

/-- Constant weight shifts the scalar parameter of `Real.betaMultivariateGamma`. -/
theorem genMultivariateGamma_const_weight (β : ℝ) (m : ℕ) (a p : ℝ) :
    genMultivariateGamma β a (fun _ : Fin m ↦ p) = betaMultivariateGamma β m (a + p) := by
  simp [genMultivariateGamma_def, betaMultivariateGamma_def]

/-- Constant negative weight shifts the scalar parameter of `Real.betaMultivariateGamma`
downward. -/
theorem negGenMultivariateGamma_const_weight (β : ℝ) (m : ℕ) (a p : ℝ) :
    negGenMultivariateGamma β a (fun _ : Fin m ↦ p) = betaMultivariateGamma β m (a - p) := by
  rw [negGenMultivariateGamma_eq_genMultivariateGamma_rev]
  simpa [sub_eq_add_neg] using genMultivariateGamma_const_weight β m a (-p)

/-- Positivity of `Real.genMultivariateGamma` when every shifted argument is strictly positive. -/
theorem genMultivariateGamma_pos {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℝ}
    (ha : ∀ i : Fin m, (i : ℕ) * β / 2 - κ i < a) :
    0 < genMultivariateGamma β a κ := by
  rw [genMultivariateGamma_def]
  exact mul_pos (rpow_pos_of_pos pi_pos _)
    (Finset.prod_pos fun i _ ↦ Gamma_pos_of_pos (by linarith [ha i]))

/-- Nonvanishing of `Real.genMultivariateGamma` when every shifted argument is strictly positive. -/
theorem genMultivariateGamma_ne_zero {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℝ}
    (ha : ∀ i : Fin m, (i : ℕ) * β / 2 - κ i < a) :
    genMultivariateGamma β a κ ≠ 0 :=
  (genMultivariateGamma_pos ha).ne'

/-- Sharp positivity criterion for `Real.genMultivariateGamma` when `κ` is antitone and `0 ≤ β`:
it suffices to check the last index `Fin.last n`. -/
theorem genMultivariateGamma_pos_of_antitone {β : ℝ} {n : ℕ} {a : ℝ} {κ : Fin (n + 1) → ℝ}
    (hβ : 0 ≤ β) (hκ : Antitone κ) (ha : (n : ℝ) * β / 2 - κ (Fin.last n) < a) :
    0 < genMultivariateGamma β a κ := by
  refine genMultivariateGamma_pos fun i ↦ ?_
  have hκ_le : κ (Fin.last n) ≤ κ i := hκ (Fin.le_last i)
  have hval : ((i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  nlinarith

/-- Positivity of `Real.negGenMultivariateGamma` when every reversed-shift argument is strictly
positive. -/
theorem negGenMultivariateGamma_pos {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℝ}
    (ha : ∀ i : Fin m, (i.rev : ℕ) * β / 2 + κ i < a) :
    0 < negGenMultivariateGamma β a κ := by
  rw [negGenMultivariateGamma_def]
  exact mul_pos (rpow_pos_of_pos pi_pos _)
    (Finset.prod_pos fun i _ ↦ Gamma_pos_of_pos (by linarith [ha i]))

/-- Nonvanishing of `Real.negGenMultivariateGamma` when every reversed-shift argument is strictly
positive. -/
theorem negGenMultivariateGamma_ne_zero {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℝ}
    (ha : ∀ i : Fin m, (i.rev : ℕ) * β / 2 + κ i < a) :
    negGenMultivariateGamma β a κ ≠ 0 :=
  (negGenMultivariateGamma_pos ha).ne'

/-- Sharp positivity criterion for `Real.negGenMultivariateGamma` when `κ` is antitone and `0 ≤ β`:
it suffices to check the leading index `0`, where both `(0 : Fin (n + 1)).rev = n` and `κ 0` attain
their maxima. -/
theorem negGenMultivariateGamma_pos_of_antitone {β : ℝ} {n : ℕ} {a : ℝ} {κ : Fin (n + 1) → ℝ}
    (hβ : 0 ≤ β) (hκ : Antitone κ) (ha : (n : ℝ) * β / 2 + κ 0 < a) :
    0 < negGenMultivariateGamma β a κ := by
  refine negGenMultivariateGamma_pos fun i ↦ ?_
  have hκ_le : κ i ≤ κ 0 := hκ (Fin.zero_le i)
  have hval : ((i.rev : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.rev.isLt
  nlinarith

/-- Exact pole-vanishing locus of `Real.genMultivariateGamma`. -/
theorem genMultivariateGamma_eq_zero_iff (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) :
    genMultivariateGamma β a κ = 0 ↔
      ∃ i : Fin m, ∃ k : ℕ, a + κ i - (i : ℕ) * β / 2 = -k := by
  rw [genMultivariateGamma_def, mul_eq_zero,
    or_iff_right (rpow_pos_of_pos pi_pos _).ne', Finset.prod_eq_zero_iff]
  simp [Real.Gamma_eq_zero_iff]

/-- Exact pole-vanishing locus of `Real.negGenMultivariateGamma`. -/
theorem negGenMultivariateGamma_eq_zero_iff (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) :
    negGenMultivariateGamma β a κ = 0 ↔
      ∃ i : Fin m, ∃ k : ℕ, a - κ i - (i.rev : ℕ) * β / 2 = -k := by
  rw [negGenMultivariateGamma_def, mul_eq_zero,
    or_iff_right (rpow_pos_of_pos pi_pos _).ne', Finset.prod_eq_zero_iff]
  simp [Real.Gamma_eq_zero_iff]

/-- `Real.genMultivariateGamma β · κ` is Borel measurable in its scalar parameter `a`. -/
@[fun_prop]
theorem measurable_genMultivariateGamma (β : ℝ) {m : ℕ} (κ : Fin m → ℝ) :
    Measurable (fun a : ℝ ↦ genMultivariateGamma β a κ) := by
  rw [funext fun a ↦ genMultivariateGamma_def β a κ]
  exact measurable_const.mul (Finset.measurable_prod _ fun i _ ↦
    Real.measurable_Gamma.comp ((measurable_id.add_const _).sub_const _))

/-- `Real.negGenMultivariateGamma β · κ` is Borel measurable in its scalar parameter `a`. -/
@[fun_prop]
theorem measurable_negGenMultivariateGamma (β : ℝ) {m : ℕ} (κ : Fin m → ℝ) :
    Measurable (fun a : ℝ ↦ negGenMultivariateGamma β a κ) := by
  rw [funext fun a ↦ negGenMultivariateGamma_eq_genMultivariateGamma_rev β a κ]
  exact measurable_genMultivariateGamma β _

end Real

namespace Complex

/-- The complex positive-weight generalized multivariate Gamma function
$\Gamma_m^{\beta}(a, \kappa) =
  \pi^{m(m-1)\beta / 4} \prod_{i=0}^{m-1} \Gamma(a + \kappa_i - i \beta / 2)$. -/
def genMultivariateGamma (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ (((m : ℝ) * ((m : ℝ) - 1) * β / 4 : ℝ) : ℂ)) *
    ∏ i : Fin m, Complex.Gamma (a + κ i - ((i : ℕ) : ℂ) * (β : ℂ) / 2)

/-- The defining formula for `Complex.genMultivariateGamma`. -/
theorem genMultivariateGamma_def (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℂ) :
    genMultivariateGamma β a κ =
      ((Real.pi : ℂ) ^ (((m : ℝ) * ((m : ℝ) - 1) * β / 4 : ℝ) : ℂ)) *
        ∏ i : Fin m, Complex.Gamma (a + κ i - ((i : ℕ) : ℂ) * (β : ℂ) / 2) := by
  rfl

/-- The complex negative-weight (reversed-shift / Khatri--Hassairi--Lajmi) generalized
multivariate Gamma function
$\Gamma_m^{\beta}(a, -\kappa) =
  \pi^{m(m-1)\beta / 4} \prod_{i=0}^{m-1} \Gamma(a - \kappa_i - (m - 1 - i)\beta / 2)$. -/
def negGenMultivariateGamma (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℂ) : ℂ :=
  ((Real.pi : ℂ) ^ (((m : ℝ) * ((m : ℝ) - 1) * β / 4 : ℝ) : ℂ)) *
    ∏ i : Fin m, Complex.Gamma (a - κ i - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2)

/-- The defining formula for `Complex.negGenMultivariateGamma`. -/
theorem negGenMultivariateGamma_def (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℂ) :
    negGenMultivariateGamma β a κ =
      ((Real.pi : ℂ) ^ (((m : ℝ) * ((m : ℝ) - 1) * β / 4 : ℝ) : ℂ)) *
        ∏ i : Fin m, Complex.Gamma (a - κ i - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2) := by
  rfl

/-- Exact reversal duality between `Complex.negGenMultivariateGamma` and
`Complex.genMultivariateGamma`. -/
theorem negGenMultivariateGamma_eq_genMultivariateGamma_rev (β : ℝ) {m : ℕ} (a : ℂ)
    (κ : Fin m → ℂ) :
    negGenMultivariateGamma β a κ = genMultivariateGamma β a (fun i ↦ -κ i.rev) := by
  rw [negGenMultivariateGamma_def, genMultivariateGamma_def]; congr 1
  exact Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by
    simp only [Fin.revPerm_apply, Fin.rev_rev, sub_eq_add_neg]

@[simp] theorem genMultivariateGamma_zero_dim (β : ℝ) (a : ℂ) (κ : Fin 0 → ℂ) :
    genMultivariateGamma β a κ = 1 := by simp [genMultivariateGamma_def]

@[simp] theorem negGenMultivariateGamma_zero_dim (β : ℝ) (a : ℂ) (κ : Fin 0 → ℂ) :
    negGenMultivariateGamma β a κ = 1 := by simp [negGenMultivariateGamma_def]

@[simp] theorem genMultivariateGamma_zero_weight (β : ℝ) (m : ℕ) (a : ℂ) :
    genMultivariateGamma β a (0 : Fin m → ℂ) = betaMultivariateGamma β m a := by
  simp [genMultivariateGamma_def, betaMultivariateGamma_def]

@[simp] theorem negGenMultivariateGamma_zero_weight (β : ℝ) (m : ℕ) (a : ℂ) :
    negGenMultivariateGamma β a (0 : Fin m → ℂ) = betaMultivariateGamma β m a := by
  rw [negGenMultivariateGamma_eq_genMultivariateGamma_rev]
  have h0 : (fun i : Fin m ↦ -(0 : Fin m → ℂ) i.rev) = (0 : Fin m → ℂ) := by ext i; simp
  rw [h0, genMultivariateGamma_zero_weight]

/-- Constant weight shifts the scalar parameter of `Complex.betaMultivariateGamma`. -/
theorem genMultivariateGamma_const_weight (β : ℝ) (m : ℕ) (a p : ℂ) :
    genMultivariateGamma β a (fun _ : Fin m ↦ p) = betaMultivariateGamma β m (a + p) := by
  simp [genMultivariateGamma_def, betaMultivariateGamma_def]

/-- Constant negative weight shifts the scalar parameter of `Complex.betaMultivariateGamma`
downward. -/
theorem negGenMultivariateGamma_const_weight (β : ℝ) (m : ℕ) (a p : ℂ) :
    negGenMultivariateGamma β a (fun _ : Fin m ↦ p) = betaMultivariateGamma β m (a - p) := by
  rw [negGenMultivariateGamma_eq_genMultivariateGamma_rev]
  simpa [sub_eq_add_neg] using genMultivariateGamma_const_weight β m a (-p)

/-- Compatibility of `Complex.genMultivariateGamma` with `Real.genMultivariateGamma` on real
arguments. -/
@[simp]
theorem genMultivariateGamma_ofReal (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) :
    genMultivariateGamma β (a : ℂ) (fun i ↦ (κ i : ℂ)) =
      (Real.genMultivariateGamma β a κ : ℂ) := by
  rw [genMultivariateGamma_def, Real.genMultivariateGamma_def, Complex.ofReal_mul,
    Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← Complex.Gamma_ofReal]; push_cast; rfl

/-- Compatibility of `Complex.negGenMultivariateGamma` with `Real.negGenMultivariateGamma` on real
arguments. -/
@[simp]
theorem negGenMultivariateGamma_ofReal (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℝ) :
    negGenMultivariateGamma β (a : ℂ) (fun i ↦ (κ i : ℂ)) =
      (Real.negGenMultivariateGamma β a κ : ℂ) := by
  rw [negGenMultivariateGamma_eq_genMultivariateGamma_rev,
    Real.negGenMultivariateGamma_eq_genMultivariateGamma_rev]
  simpa only [Complex.ofReal_neg] using genMultivariateGamma_ofReal β a (fun i ↦ -κ i.rev)

/-- Exact pole-vanishing locus of `Complex.genMultivariateGamma`. -/
theorem genMultivariateGamma_eq_zero_iff (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℂ) :
    genMultivariateGamma β a κ = 0 ↔
      ∃ i : Fin m, ∃ k : ℕ, a + κ i - ((i : ℕ) : ℂ) * (β : ℂ) / 2 = -k := by
  rw [genMultivariateGamma_def, mul_eq_zero, or_iff_right (complex_pi_cpow_ne_zero _),
    Finset.prod_eq_zero_iff]
  simp [Complex.Gamma_eq_zero_iff]

/-- Exact pole-vanishing locus of `Complex.negGenMultivariateGamma`. -/
theorem negGenMultivariateGamma_eq_zero_iff (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℂ) :
    negGenMultivariateGamma β a κ = 0 ↔
      ∃ i : Fin m, ∃ k : ℕ, a - κ i - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2 = -k := by
  rw [negGenMultivariateGamma_def, mul_eq_zero, or_iff_right (complex_pi_cpow_ne_zero _),
    Finset.prod_eq_zero_iff]
  simp [Complex.Gamma_eq_zero_iff]

/-- Nonvanishing of `Complex.genMultivariateGamma` when every shifted argument has positive real
part. -/
theorem genMultivariateGamma_ne_zero {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℂ}
    (ha : ∀ i : Fin m, (i : ℕ) * β / 2 < (a + κ i).re) :
    genMultivariateGamma β a κ ≠ 0 := by
  rw [ne_eq, genMultivariateGamma_eq_zero_iff]
  exact fun ⟨i, _, hk⟩ ↦ complex_sub_shift_ne_neg_nat (ha i) hk

/-- Nonvanishing of `Complex.negGenMultivariateGamma` when every reversed-shift argument has
positive real part. -/
theorem negGenMultivariateGamma_ne_zero {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℂ}
    (ha : ∀ i : Fin m, (i.rev : ℕ) * β / 2 < (a - κ i).re) :
    negGenMultivariateGamma β a κ ≠ 0 := by
  rw [ne_eq, negGenMultivariateGamma_eq_zero_iff]
  exact fun ⟨i, _, hk⟩ ↦ complex_sub_shift_ne_neg_nat (ha i) hk

end Complex

/-! ### Section 4: Generalized Pochhammer symbols and absorption / Khatri identities -/

namespace Real

/-- The real generalized Pochhammer symbol $[a]_\kappa^{\beta}$ for an integer weight vector
`κ : Fin m → ℕ`, defined via `ascPochhammer` by
$[a]_\kappa^{\beta} = \prod_{i=0}^{m-1} (a - i \beta / 2)_{\kappa_i}$. -/
def genPochhammer (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℕ) : ℝ :=
  ∏ i : Fin m, (ascPochhammer ℝ (κ i)).eval (a - (i : ℕ) * β / 2)

/-- The defining formula for `Real.genPochhammer`. -/
theorem genPochhammer_def (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℕ) :
    genPochhammer β a κ =
      ∏ i : Fin m, (ascPochhammer ℝ (κ i)).eval (a - (i : ℕ) * β / 2) := by rfl

@[simp] theorem genPochhammer_zero_dim (β a : ℝ) (κ : Fin 0 → ℕ) : genPochhammer β a κ = 1 := by
  simp [genPochhammer_def]

@[simp] theorem genPochhammer_zero_weight (β : ℝ) (m : ℕ) (a : ℝ) :
    genPochhammer β a (0 : Fin m → ℕ) = 1 := by simp [genPochhammer_def]

@[simp] theorem genPochhammer_one_dim (β a : ℝ) (κ : Fin 1 → ℕ) :
    genPochhammer β a κ = (ascPochhammer ℝ (κ 0)).eval a := by simp [genPochhammer_def]

/-- Positivity of `Real.genPochhammer` when every shifted parameter `a - i * β / 2` is strictly
positive. -/
theorem genPochhammer_pos {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, (i : ℕ) * β / 2 < a) :
    0 < genPochhammer β a κ := by
  rw [genPochhammer_def]
  exact Finset.prod_pos fun i _ ↦ ascPochhammer_pos (κ i) _ (sub_pos.mpr (ha i))

/-- Exact nonvanishing characterization of `Real.genPochhammer`. -/
theorem genPochhammer_ne_zero_iff (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℕ) :
    genPochhammer β a κ ≠ 0 ↔
      ∀ i : Fin m, ∀ j < κ i, a - (i : ℕ) * β / 2 + (j : ℝ) ≠ 0 := by
  rw [genPochhammer_def, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, ne_eq, ascPochhammer_eval_eq_zero_iff, not_exists,
    not_and]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h h' <;> apply h <;> linarith

/-- Nonvanishing of the Khatri-reflected generalized Pochhammer symbol
$[-a + (m - 1)\beta / 2 + 1]_\kappa^{\beta}$ on the positive reversed-shift range
`∀ i, (i.rev : ℕ) * β / 2 + κ i < a`. -/
theorem genPochhammer_khatri_ne_zero_of_lt {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, (i.rev : ℕ) * β / 2 + (κ i : ℝ) < a) :
    genPochhammer β (-a + ((m : ℝ) - 1) * β / 2 + 1) κ ≠ 0 := by
  rw [genPochhammer_ne_zero_iff]
  intro i j hj
  have hrev := fin_rev_val_real i
  have hj_le : (j : ℝ) + 1 ≤ (κ i : ℝ) := by exact_mod_cast hj
  have harg : -a + ((m : ℝ) - 1) * β / 2 + 1 - (i : ℕ) * β / 2 + (j : ℝ) =
      -((a - (i.rev : ℕ) * β / 2 - (κ i : ℝ)) + ((κ i : ℝ) - 1 - (j : ℝ))) := by
    rw [hrev]; ring
  rw [harg]; linarith [ha i]

/-- Positive-weight absorption identity for `Real.genMultivariateGamma`:
$\Gamma_m^{\beta}(a, \kappa) = [a]_\kappa^{\beta} \Gamma_m^{\beta}(a)$ under the sharp non-pole
condition `∀ i, ∀ j < κ i, a - i * β / 2 + j ≠ 0`. -/
theorem genMultivariateGamma_nat_eq_genPochhammer_mul {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, ∀ j < κ i, a - (i : ℕ) * β / 2 + (j : ℝ) ≠ 0) :
    genMultivariateGamma β a (fun i ↦ (κ i : ℝ)) =
      genPochhammer β a κ * betaMultivariateGamma β m a := by
  rw [genMultivariateGamma_def, genPochhammer_def, betaMultivariateGamma_def,
    mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [real_ascPochhammer_mul_Gamma (ha i)]; congr 1; ring

/-- Positive-weight absorption identity on the strictly positive shifted range
`∀ i, (i : ℕ) * β / 2 < a`. -/
theorem genMultivariateGamma_nat_eq_genPochhammer_mul_of_lt {β : ℝ} {m : ℕ} {a : ℝ}
    {κ : Fin m → ℕ} (ha : ∀ i : Fin m, (i : ℕ) * β / 2 < a) :
    genMultivariateGamma β a (fun i ↦ (κ i : ℝ)) =
      genPochhammer β a κ * betaMultivariateGamma β m a :=
  genMultivariateGamma_nat_eq_genPochhammer_mul fun i j _ ↦ by
    linarith [ha i, Nat.cast_nonneg (α := ℝ) j]

/-- Ratio form of the positive-weight absorption identity:
$\Gamma_m^{\beta}(a, \kappa) / \Gamma_m^{\beta}(a) = [a]_\kappa^{\beta}$ whenever
$\Gamma_m^{\beta}(a) \neq 0$ and the sharp non-pole condition holds. -/
theorem genMultivariateGamma_nat_div {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℕ}
    (hΓ : betaMultivariateGamma β m a ≠ 0)
    (ha : ∀ i : Fin m, ∀ j < κ i, a - (i : ℕ) * β / 2 + (j : ℝ) ≠ 0) :
    genMultivariateGamma β a (fun i ↦ (κ i : ℝ)) / betaMultivariateGamma β m a =
      genPochhammer β a κ := by
  rw [genMultivariateGamma_nat_eq_genPochhammer_mul ha, mul_div_cancel_right₀ _ hΓ]

/-- Negative-weight Khatri reflection identity in product form:
$[-a + (m - 1)\beta / 2 + 1]_\kappa^{\beta} \Gamma_m^{\beta}(a, -\kappa) =
(-1)^{\sum_i \kappa_i} \Gamma_m^{\beta}(a)$ under the sharp non-pole condition
`∀ i, ∀ j < κ i, a - κ i - i.rev * β / 2 + j ≠ 0`. -/
theorem genPochhammer_mul_negGenMultivariateGamma_nat {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, ∀ j < κ i, a - (κ i : ℝ) - (i.rev : ℕ) * β / 2 + (j : ℝ) ≠ 0) :
    genPochhammer β (-a + ((m : ℝ) - 1) * β / 2 + 1) κ *
        negGenMultivariateGamma β a (fun i ↦ (κ i : ℝ)) =
      (-1) ^ (∑ i : Fin m, κ i) * betaMultivariateGamma β m a := by
  rw [genPochhammer_def, negGenMultivariateGamma_def, betaMultivariateGamma_def,
    mul_left_comm, ← Finset.prod_mul_distrib]
  have hterm :
      (∏ i : Fin m,
        (ascPochhammer ℝ (κ i)).eval (-a + ((m : ℝ) - 1) * β / 2 + 1 - (i : ℕ) * β / 2) *
          Real.Gamma (a - (κ i : ℝ) - (i.rev : ℕ) * β / 2)) =
      ∏ i : Fin m, ((-1 : ℝ) ^ (κ i) * Real.Gamma (a - (i.rev : ℕ) * β / 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : -a + ((m : ℝ) - 1) * β / 2 + 1 - (i : ℕ) * β / 2 =
        1 - (a - (i.rev : ℕ) * β / 2) := by rw [fin_rev_val_real i]; ring
    have h2 : a - (κ i : ℝ) - (i.rev : ℕ) * β / 2 =
        (a - (i.rev : ℕ) * β / 2) - (κ i : ℝ) := by ring
    rw [h1, h2]
    exact real_ascPochhammer_one_sub_mul_Gamma_sub fun j hj ↦ by convert ha i j hj using 1; ring
  rw [hterm, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  have hrev_prod : (∏ i : Fin m, Real.Gamma (a - (i.rev : ℕ) * β / 2)) =
      ∏ i : Fin m, Real.Gamma (a - (i : ℕ) * β / 2) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by simp
  rw [hrev_prod]; ring

/-- Negative-weight Khatri reflection identity in division form:
$\Gamma_m^{\beta}(a, -\kappa) = (-1)^{\sum_i \kappa_i} \Gamma_m^{\beta}(a) /
[-a + (m - 1)\beta / 2 + 1]_\kappa^{\beta}$. -/
theorem negGenMultivariateGamma_nat_eq_div {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℕ}
    (hP : genPochhammer β (-a + ((m : ℝ) - 1) * β / 2 + 1) κ ≠ 0)
    (ha : ∀ i : Fin m, ∀ j < κ i, a - (κ i : ℝ) - (i.rev : ℕ) * β / 2 + (j : ℝ) ≠ 0) :
    negGenMultivariateGamma β a (fun i ↦ (κ i : ℝ)) =
      (-1) ^ (∑ i : Fin m, κ i) * betaMultivariateGamma β m a /
        genPochhammer β (-a + ((m : ℝ) - 1) * β / 2 + 1) κ := by
  rw [eq_div_iff hP, mul_comm, genPochhammer_mul_negGenMultivariateGamma_nat ha]

/-- Negative-weight Khatri reflection identity in division form on the positive reversed-shift
range `∀ i, (i.rev : ℕ) * β / 2 + κ i < a`, where both non-pole and denominator-nonvanishing
conditions hold automatically. -/
theorem negGenMultivariateGamma_nat_eq_div_of_lt {β : ℝ} {m : ℕ} {a : ℝ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, (i.rev : ℕ) * β / 2 + (κ i : ℝ) < a) :
    negGenMultivariateGamma β a (fun i ↦ (κ i : ℝ)) =
      (-1) ^ (∑ i : Fin m, κ i) * betaMultivariateGamma β m a /
        genPochhammer β (-a + ((m : ℝ) - 1) * β / 2 + 1) κ :=
  negGenMultivariateGamma_nat_eq_div (genPochhammer_khatri_ne_zero_of_lt ha) fun i j _ ↦ by
    linarith [ha i, Nat.cast_nonneg (α := ℝ) j]

end Real

namespace Complex

/-- The complex generalized Pochhammer symbol $[a]_\kappa^{\beta}$ for an integer weight vector
`κ : Fin m → ℕ`, defined via `ascPochhammer` by
$[a]_\kappa^{\beta} = \prod_{i=0}^{m-1} (a - i \beta / 2)_{\kappa_i}$. -/
def genPochhammer (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℕ) : ℂ :=
  ∏ i : Fin m, (ascPochhammer ℂ (κ i)).eval (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2)

/-- The defining formula for `Complex.genPochhammer`. -/
theorem genPochhammer_def (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℕ) :
    genPochhammer β a κ =
      ∏ i : Fin m, (ascPochhammer ℂ (κ i)).eval (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2) := by rfl

@[simp] theorem genPochhammer_zero_dim (β : ℝ) (a : ℂ) (κ : Fin 0 → ℕ) :
    genPochhammer β a κ = 1 := by simp [genPochhammer_def]

@[simp] theorem genPochhammer_zero_weight (β : ℝ) (m : ℕ) (a : ℂ) :
    genPochhammer β a (0 : Fin m → ℕ) = 1 := by simp [genPochhammer_def]

@[simp] theorem genPochhammer_one_dim (β : ℝ) (a : ℂ) (κ : Fin 1 → ℕ) :
    genPochhammer β a κ = (ascPochhammer ℂ (κ 0)).eval a := by simp [genPochhammer_def]

/-- Compatibility of `Complex.genPochhammer` with `Real.genPochhammer` on real parameters. -/
@[simp]
theorem genPochhammer_ofReal (β : ℝ) {m : ℕ} (a : ℝ) (κ : Fin m → ℕ) :
    genPochhammer β (a : ℂ) κ = (Real.genPochhammer β a κ : ℂ) := by
  rw [genPochhammer_def, Real.genPochhammer_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmap := ascPochhammer_map (algebraMap ℝ ℂ) (κ i)
  have harg : (a : ℂ) - ((i : ℕ) : ℂ) * (β : ℂ) / 2 = algebraMap ℝ ℂ (a - (i : ℕ) * β / 2) := by
    simp [Complex.coe_algebraMap]
  rw [← hmap, harg, Polynomial.eval_map_apply]; rfl

/-- Exact nonvanishing characterization of `Complex.genPochhammer`. -/
theorem genPochhammer_ne_zero_iff (β : ℝ) {m : ℕ} (a : ℂ) (κ : Fin m → ℕ) :
    genPochhammer β a κ ≠ 0 ↔
      ∀ i : Fin m, ∀ j < κ i, a - ((i : ℕ) : ℂ) * (β : ℂ) / 2 + (j : ℂ) ≠ 0 := by
  rw [genPochhammer_def, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, ne_eq, ascPochhammer_eval_eq_zero_iff, not_exists,
    not_and]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  exact ⟨fun h h' ↦ h (eq_neg_of_add_eq_zero_right h'), fun h h' ↦ h (by rw [h']; ring)⟩

/-- Nonvanishing of the complex Khatri-reflected generalized Pochhammer symbol on the right
half-plane `∀ i, (i.rev : ℕ) * β / 2 + κ i < a.re`. -/
theorem genPochhammer_khatri_ne_zero_of_lt {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, (i.rev : ℕ) * β / 2 + (κ i : ℝ) < a.re) :
    genPochhammer β (-a + (((m : ℝ) - 1) * β / 2 : ℝ) + 1) κ ≠ 0 := by
  rw [genPochhammer_ne_zero_iff]
  intro i j hj hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re,
    Complex.div_ofNat_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  have hj_le : (j : ℝ) + 1 ≤ (κ i : ℝ) := by exact_mod_cast hj
  have harg : -a.re + ((m : ℝ) - 1) * β / 2 + 1 - (i : ℕ) * β / 2 + (j : ℝ) =
      -((a.re - (i.rev : ℕ) * β / 2 - (κ i : ℝ)) + ((κ i : ℝ) - 1 - (j : ℝ))) := by
    rw [fin_rev_val_real i]; ring
  linarith [ha i]

/-- Positive-weight absorption identity for `Complex.genMultivariateGamma`:
$\Gamma_m^{\beta}(a, \kappa) = [a]_\kappa^{\beta} \Gamma_m^{\beta}(a)$. -/
theorem genMultivariateGamma_nat_eq_genPochhammer_mul {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, ∀ j < κ i, a - ((i : ℕ) : ℂ) * (β : ℂ) / 2 + (j : ℂ) ≠ 0) :
    genMultivariateGamma β a (fun i ↦ (κ i : ℂ)) =
      genPochhammer β a κ * betaMultivariateGamma β m a := by
  rw [genMultivariateGamma_def, genPochhammer_def, betaMultivariateGamma_def,
    mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [complex_ascPochhammer_mul_Gamma (ha i)]; congr 1; ring

/-- Positive-weight absorption identity on the right half-plane `∀ i, (i : ℕ) * β / 2 < a.re`. -/
theorem genMultivariateGamma_nat_eq_genPochhammer_mul_of_lt {β : ℝ} {m : ℕ} {a : ℂ}
    {κ : Fin m → ℕ} (ha : ∀ i : Fin m, (i : ℕ) * β / 2 < a.re) :
    genMultivariateGamma β a (fun i ↦ (κ i : ℂ)) =
      genPochhammer β a κ * betaMultivariateGamma β m a :=
  genMultivariateGamma_nat_eq_genPochhammer_mul fun i _ _ hzero ↦
    complex_sub_shift_ne_neg_nat (ha i) (eq_neg_of_add_eq_zero_left hzero)

/-- Ratio form of the complex positive-weight absorption identity. -/
theorem genMultivariateGamma_nat_div {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℕ}
    (hΓ : betaMultivariateGamma β m a ≠ 0)
    (ha : ∀ i : Fin m, ∀ j < κ i, a - ((i : ℕ) : ℂ) * (β : ℂ) / 2 + (j : ℂ) ≠ 0) :
    genMultivariateGamma β a (fun i ↦ (κ i : ℂ)) / betaMultivariateGamma β m a =
      genPochhammer β a κ := by
  rw [genMultivariateGamma_nat_eq_genPochhammer_mul ha, mul_div_cancel_right₀ _ hΓ]

/-- Complex negative-weight Khatri reflection identity in product form. -/
theorem genPochhammer_mul_negGenMultivariateGamma_nat {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, ∀ j < κ i, a - (κ i : ℂ) - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2 + (j : ℂ) ≠ 0) :
    genPochhammer β (-a + (((m : ℝ) - 1) * β / 2 : ℝ) + 1) κ *
        negGenMultivariateGamma β a (fun i ↦ (κ i : ℂ)) =
      (-1) ^ (∑ i : Fin m, κ i) * betaMultivariateGamma β m a := by
  rw [genPochhammer_def, negGenMultivariateGamma_def, betaMultivariateGamma_def,
    mul_left_comm, ← Finset.prod_mul_distrib]
  have hterm :
      (∏ i : Fin m,
        (ascPochhammer ℂ (κ i)).eval
            (-a + (((m : ℝ) - 1) * β / 2 : ℝ) + 1 - ((i : ℕ) : ℂ) * (β : ℂ) / 2) *
          Complex.Gamma (a - (κ i : ℂ) - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2)) =
      ∏ i : Fin m, ((-1 : ℂ) ^ (κ i) * Complex.Gamma (a - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : -a + (((m : ℝ) - 1) * β / 2 : ℝ) + 1 - ((i : ℕ) : ℂ) * (β : ℂ) / 2 =
        1 - (a - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2) := by
      push_cast; rw [fin_rev_val_complex i]; ring
    have h2 : a - (κ i : ℂ) - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2 =
        (a - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2) - (κ i : ℂ) := by ring
    rw [h1, h2]
    exact complex_ascPochhammer_one_sub_mul_Gamma_sub fun j hj ↦ by convert ha i j hj using 1; ring
  rw [hterm, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  have hrev_prod : (∏ i : Fin m, Complex.Gamma (a - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2)) =
      ∏ i : Fin m, Complex.Gamma (a - ((i : ℕ) : ℂ) * (β : ℂ) / 2) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ by simp
  rw [hrev_prod]; ring

/-- Complex negative-weight Khatri reflection identity in division form. -/
theorem negGenMultivariateGamma_nat_eq_div {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℕ}
    (hP : genPochhammer β (-a + (((m : ℝ) - 1) * β / 2 : ℝ) + 1) κ ≠ 0)
    (ha : ∀ i : Fin m, ∀ j < κ i, a - (κ i : ℂ) - ((i.rev : ℕ) : ℂ) * (β : ℂ) / 2 + (j : ℂ) ≠ 0) :
    negGenMultivariateGamma β a (fun i ↦ (κ i : ℂ)) =
      (-1) ^ (∑ i : Fin m, κ i) * betaMultivariateGamma β m a /
        genPochhammer β (-a + (((m : ℝ) - 1) * β / 2 : ℝ) + 1) κ := by
  rw [eq_div_iff hP, mul_comm, genPochhammer_mul_negGenMultivariateGamma_nat ha]

/-- Complex negative-weight Khatri reflection identity in division form on the right half-plane
`∀ i, (i.rev : ℕ) * β / 2 + κ i < a.re`. -/
theorem negGenMultivariateGamma_nat_eq_div_of_lt {β : ℝ} {m : ℕ} {a : ℂ} {κ : Fin m → ℕ}
    (ha : ∀ i : Fin m, (i.rev : ℕ) * β / 2 + (κ i : ℝ) < a.re) :
    negGenMultivariateGamma β a (fun i ↦ (κ i : ℂ)) =
      (-1) ^ (∑ i : Fin m, κ i) * betaMultivariateGamma β m a /
        genPochhammer β (-a + (((m : ℝ) - 1) * β / 2 : ℝ) + 1) κ :=
  negGenMultivariateGamma_nat_eq_div (genPochhammer_khatri_ne_zero_of_lt ha) fun i _ _ hzero ↦
    complex_sub_shift_ne_neg_nat (z := a - (κ i : ℂ))
      (by simp only [Complex.sub_re, Complex.natCast_re]; linarith [ha i])
      (eq_neg_of_add_eq_zero_left hzero)

end Complex

/-! ### Section 5: Nontrivial positive, zero/pole, and shift-reversal sharpness witnesses -/

namespace Real

private theorem gamma_three_halves : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

/-- Positive witness: $\Gamma_2^{1}(2) = \pi / 2$. -/
theorem betaMultivariateGamma_one_two_two : betaMultivariateGamma 1 2 2 = π / 2 := by
  rw [betaMultivariateGamma_def, Fin.prod_univ_two]
  norm_num [← Real.sqrt_eq_rpow, gamma_three_halves]
  rw [← mul_div_assoc, Real.mul_self_sqrt pi_pos.le]

/-- Zero/pole witness: $\Gamma_2^{1}(1 / 2) = 0$ because the $i = 1$ factor hits $\Gamma(0) = 0$. -/
theorem betaMultivariateGamma_one_two_half : betaMultivariateGamma 1 2 (1 / 2) = 0 := by
  rw [betaMultivariateGamma_eq_zero_iff]
  refine ⟨1, 0, ?_⟩
  norm_num

/-- Sharpness witness distinguishing the reversed-shift negative-weight generalized multivariate
Gamma function $\Gamma_2^{1}(2, -(1, 0)) = \pi$ from the naive unreversed product
$\pi^{1/2} \Gamma(2 - 1 - 0)\Gamma(2 - 0 - 1/2) = \pi / 2$. -/
theorem negGenMultivariateGamma_finTwo_ne_unreversed :
    negGenMultivariateGamma 1 2 (fun i ↦ ((![1, 0] : Fin 2 → ℕ) i : ℝ)) = π ∧
      π ^ ((2 : ℝ) * (2 - 1) * 1 / 4) *
          (∏ i : Fin 2, Real.Gamma (2 - ((![1, 0] : Fin 2 → ℕ) i : ℝ) - (i : ℕ) * 1 / 2)) =
        π / 2 ∧
      negGenMultivariateGamma 1 2 (fun i ↦ ((![1, 0] : Fin 2 → ℕ) i : ℝ)) ≠
        π ^ ((2 : ℝ) * (2 - 1) * 1 / 4) *
          ∏ i : Fin 2, Real.Gamma (2 - ((![1, 0] : Fin 2 → ℕ) i : ℝ) - (i : ℕ) * 1 / 2) := by
  have h1 : negGenMultivariateGamma 1 2 (fun i ↦ ((![1, 0] : Fin 2 → ℕ) i : ℝ)) = π := by
    rw [negGenMultivariateGamma_def, Fin.prod_univ_two]
    norm_num [Fin.rev, show (2 : ℝ) - 1 - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt pi_pos.le
  have h2 : π ^ ((2 : ℝ) * (2 - 1) * 1 / 4) *
      (∏ i : Fin 2, Real.Gamma (2 - ((![1, 0] : Fin 2 → ℕ) i : ℝ) - (i : ℕ) * 1 / 2)) = π / 2 := by
    rw [Fin.prod_univ_two]
    norm_num [← Real.sqrt_eq_rpow, gamma_three_halves]
    rw [← mul_div_assoc, Real.mul_self_sqrt pi_pos.le]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  linarith [pi_pos]

end Real
