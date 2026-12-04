module

public import PaperLib.AlgebraicGeometry.Enumerative.GromovWitten.WittenKontsevich
public import PaperLib.Combinatorics.Enumerative.SimpleHurwitzRecursion
public import PaperLib.Meta.Megatheorem
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mumford Hodge Bundle Relations, Linear Hodge Integrals, and the ELSV Formula

This module develops Mumford's Grothendieck--Riemann--Roch Chern character calculus for the rank-$g$
Hodge bundle $\mathbb{E} = \pi_* \omega_\pi$ on the moduli stack $\overline{\mathcal{M}}_{g,n}$ of
stable pointed curves, constructive linear Hodge intersection numbers
$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k \in \mathbb{Q}$,
ordered-branch-point simple Hurwitz numbers $H_{g,\mu}$, the genus-$0$ multinomial Hurwitz identity,
the Faber--Pandharipande $\lambda_g$-integral, and the Ekedahl--Lando--Shapiro--Vainshtein (ELSV)
formula.

## Main declarations

* `AlgebraicGeometry.hodgeChernLogSeries`, `AlgebraicGeometry.hodgeChernClass`,
  `AlgebraicGeometry.hodgeTotalChernSeries`, `AlgebraicGeometry.hodgeDualTotalChernSeries`:
  formal odd Chern character series, Newton--Chern class recursion, and total Chern power series
  $\Lambda(t)$ and $\Lambda^\vee(t) = \Lambda(-t)$ over any commutative $\mathbb{Q}$-algebra.
* `AlgebraicGeometry.hodgeTotalChernSeries_mul_dual`,
  `AlgebraicGeometry.hodgeChernClass_top_sq_eq_zero`: Mumford's identity
  $\Lambda(t)\Lambda^\vee(t) = 1$ in `PowerSeries A` and vanishing $\lambda_g^2 = 0$ for $g \ge 1$.
* `AlgebraicGeometry.simpleHurwitzNumber`, `AlgebraicGeometry.hurwitzPoleFactor`,
  `AlgebraicGeometry.simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber`: ordered-transposition
  simple Hurwitz numbers $H_{g,\mu}$, pole prefactor $\prod_i \mu_i^{\mu_i}/\mu_i!$, and exact
  bridge to `SimpleHurwitz.hurwitzNumber`.
* `AlgebraicGeometry.linearHodgeIntegral`, `AlgebraicGeometry.linearHodgeIntegralFun`,
  `AlgebraicGeometry.faberPandharipandeLambdaGConst`, `AlgebraicGeometry.elsvHodgeIntegral`,
  `AlgebraicGeometry.elsvRhs`: constructive Mumford--Newton linear Hodge integrals, the
  Faber--Pandharipande Bernoulli constant, and the ELSV Hodge polynomial generating functional.
* `AlgebraicGeometry.mumford_hodge_relation_hurwitz_g0`: Mumford's quadratic Chern relation,
  $\lambda_g^2 = 0$, and the genus-$0$ multinomial reduction
  $\mathrm{elsvHodgeIntegral}\;0\;\mu = (\sum_i \mu_i)^{n - 3}$.
* `AlgebraicGeometry.elsv_hurwitz_hodge_formula`,
  `AlgebraicGeometry.faber_pandharipande_lambda_g_integral`,
  `AlgebraicGeometry.elsv_faber_pandharipande_theorem`,
  `AlgebraicGeometry.cayley_hurwitz_tree_formula`: published literature pillars (Ekedahl, Lando,
  Shapiro, and Vainshtein 2001; Faber and Pandharipande 2003) and Cayley's tree specialization.
* `AlgebraicGeometry.elsv_g1_lambda1_witness`,
  `AlgebraicGeometry.elsv_stability_hypothesis_sharp`,
  `AlgebraicGeometry.elsv_part_pos_hypothesis_sharp`: non-degenerate evaluations under standard
  Lean axioms ($\int_{\overline{\mathcal{M}}_{1,1}} \lambda_1 = 1/24$, $H_{1,(2)} = 1/2$,
  $H_{0,(1,1,1)} = 24$) and hypothesis-sharpness counterexamples.
-/

@[expose] public section

open scoped BigOperators Nat

namespace AlgebraicGeometry

open PaperLib PaperLib.AlgebraicGeometry

/-! ### 1. Mumford's Odd Chern Character Series and $\Lambda(t)\Lambda(-t) = 1$ -/

section MumfordChernSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Formal logarithmic Chern series
$S(t) = \sum_{m \ge 0} (2m)! \, \mathrm{ch}_{2m+1}(\mathbb{E}) \, t^{2m+1} \in A[\![t]\!]$
associated to an odd Chern character sequence `chOdd : ℕ → A` (where `chOdd m` represents
$\mathrm{ch}_{2m+1}(\mathbb{E})$ and all positive even Chern characters vanish by Mumford's
Grothendieck--Riemann--Roch theorem). -/
noncomputable def hodgeChernLogSeries (chOdd : ℕ → A) : PowerSeries A :=
  PowerSeries.mk fun n ↦
    if n % 2 = 1 then algebraMap ℚ A (((n - 1)! : ℕ) : ℚ) * chOdd (n / 2) else 0

/-- Coefficient formula for `hodgeChernLogSeries`. -/
@[simp, grind =]
theorem coeff_hodgeChernLogSeries (chOdd : ℕ → A) (n : ℕ) :
    PowerSeries.coeff n (hodgeChernLogSeries chOdd) =
      if n % 2 = 1 then algebraMap ℚ A (((n - 1)! : ℕ) : ℚ) * chOdd (n / 2) else 0 :=
  PowerSeries.coeff_mk n _

/-- The constant term of `hodgeChernLogSeries` vanishes. -/
@[simp, grind =]
theorem constantCoeff_hodgeChernLogSeries (chOdd : ℕ → A) :
    PowerSeries.constantCoeff (hodgeChernLogSeries chOdd) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hodgeChernLogSeries]
  simp

/-- Recursive Newton--Girard definition of the Chern classes $\lambda_k = c_k(\mathbb{E}) \in A$
from the odd Chern character sequence `chOdd : ℕ → A` (`chOdd m = ch_{2m+1}`). -/
noncomputable def hodgeChernClass (chOdd : ℕ → A) : ℕ → A
  | 0 => 1
  | k + 1 =>
    algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) *
      ∑ m ∈ Finset.range (k / 2 + 1),
        have _h : k - 2 * m < k + 1 := by omega
        algebraMap ℚ A (((2 * m + 1)! : ℕ) : ℚ) * chOdd m * hodgeChernClass chOdd (k - 2 * m)

/-- Base normalization $\lambda_0 = 1$. -/
@[simp, grind =]
theorem hodgeChernClass_zero (chOdd : ℕ → A) : hodgeChernClass chOdd 0 = 1 := by
  rw [hodgeChernClass]

/-- First Chern class $\lambda_1 = \mathrm{ch}_1(\mathbb{E})$. -/
@[simp, grind =]
theorem hodgeChernClass_one (chOdd : ℕ → A) : hodgeChernClass chOdd 1 = chOdd 0 := by
  rw [hodgeChernClass]
  simp

/-- Unfolded Newton--Girard recursion for `hodgeChernClass chOdd (k + 1)`. -/
theorem hodgeChernClass_succ (chOdd : ℕ → A) (k : ℕ) :
    hodgeChernClass chOdd (k + 1) =
      algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) *
        ∑ m ∈ Finset.range (k / 2 + 1),
          algebraMap ℚ A (((2 * m + 1)! : ℕ) : ℚ) * chOdd m *
            hodgeChernClass chOdd (k - 2 * m) := by
  rw [hodgeChernClass]

/-- Total Chern power series $\Lambda(t) = \sum_{k \ge 0} \lambda_k t^k \in A[\![t]\!]$ of the
Hodge bundle generated by `chOdd`. -/
noncomputable def hodgeTotalChernSeries (chOdd : ℕ → A) : PowerSeries A :=
  PowerSeries.mk (hodgeChernClass chOdd)

/-- Dual total Chern power series
$\Lambda^\vee(t) = \Lambda(-t) = \sum_{k \ge 0} (-1)^k \lambda_k t^k \in A[\![t]\!]$. -/
noncomputable def hodgeDualTotalChernSeries (chOdd : ℕ → A) : PowerSeries A :=
  PowerSeries.rescale (-1 : A) (hodgeTotalChernSeries chOdd)

/-- Coefficient of `hodgeTotalChernSeries` at degree `k`. -/
@[simp, grind =]
theorem coeff_hodgeTotalChernSeries (chOdd : ℕ → A) (k : ℕ) :
    PowerSeries.coeff k (hodgeTotalChernSeries chOdd) = hodgeChernClass chOdd k :=
  PowerSeries.coeff_mk k _

/-- Constant coefficient of `hodgeTotalChernSeries` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_hodgeTotalChernSeries (chOdd : ℕ → A) :
    PowerSeries.constantCoeff (hodgeTotalChernSeries chOdd) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hodgeTotalChernSeries,
    hodgeChernClass_zero]

/-- Coefficient of `hodgeDualTotalChernSeries` at degree `k` equals `(-1)^k * hodgeChernClass`. -/
@[simp, grind =]
theorem coeff_hodgeDualTotalChernSeries (chOdd : ℕ → A) (k : ℕ) :
    PowerSeries.coeff k (hodgeDualTotalChernSeries chOdd) =
      (-1 : A) ^ k * hodgeChernClass chOdd k := by
  rw [hodgeDualTotalChernSeries, PowerSeries.coeff_rescale, coeff_hodgeTotalChernSeries]

/-- Constant coefficient of `hodgeDualTotalChernSeries` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_hodgeDualTotalChernSeries (chOdd : ℕ → A) :
    PowerSeries.constantCoeff (hodgeDualTotalChernSeries chOdd) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hodgeDualTotalChernSeries]
  simp

private lemma coeff_derivative_hodgeChernLogSeries (chOdd : ℕ → A) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.derivative (hodgeChernLogSeries chOdd)) =
      if j % 2 = 0 then algebraMap ℚ A (((j + 1)! : ℕ) : ℚ) * chOdd (j / 2) else 0 := by
  rw [PowerSeries.coeff_derivative, coeff_hodgeChernLogSeries]
  by_cases hj : j % 2 = 0
  · have hj1 : (j + 1) % 2 = 1 := by omega
    have hdiv : (j + 1) / 2 = j / 2 := by omega
    simp only [hj, hj1, ↓reduceIte, hdiv, Nat.add_sub_cancel]
    have hcast : ((j : A) + 1) = algebraMap ℚ A ((j + 1 : ℕ) : ℚ) := by push_cast; simp
    rw [mul_comm _ ((j : A) + 1), hcast, ← mul_assoc, ← map_mul]
    congr 1
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    ring
  · have hj1 : (j + 1) % 2 ≠ 1 := by omega
    simp [hj, hj1]

/-- Formal differential equation $\Lambda'(t) = S'(t) \Lambda(t)$ for `hodgeTotalChernSeries`. -/
theorem derivative_hodgeTotalChernSeries (chOdd : ℕ → A) :
    PowerSeries.derivative (hodgeTotalChernSeries chOdd) =
      PowerSeries.derivative (hodgeChernLogSeries chOdd) * hodgeTotalChernSeries chOdd := by
  ext k
  rw [PowerSeries.coeff_derivative, coeff_hodgeTotalChernSeries, hodgeChernClass_succ,
    PowerSeries.coeff_mul]
  have hunit : algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) * ((k : A) + 1) = 1 := by
    have hcast : ((k : A) + 1) = algebraMap ℚ A ((k + 1 : ℕ) : ℚ) := by push_cast; simp
    rw [hcast, ← map_mul]
    have hq : (1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ) = 1 :=
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    rw [hq, map_one]
  calc
    (algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) *
        ∑ m ∈ Finset.range (k / 2 + 1),
          algebraMap ℚ A (((2 * m + 1)! : ℕ) : ℚ) * chOdd m * hodgeChernClass chOdd (k - 2 * m)) *
        ((k : A) + 1)
      = (algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) * ((k : A) + 1)) *
          ∑ m ∈ Finset.range (k / 2 + 1),
            algebraMap ℚ A (((2 * m + 1)! : ℕ) : ℚ) * chOdd m *
              hodgeChernClass chOdd (k - 2 * m) := by ring
    _ = ∑ m ∈ Finset.range (k / 2 + 1),
          algebraMap ℚ A (((2 * m + 1)! : ℕ) : ℚ) * chOdd m *
            hodgeChernClass chOdd (k - 2 * m) := by rw [hunit, one_mul]
    _ = ∑ p ∈ Finset.antidiagonal k,
          PowerSeries.coeff p.1 (PowerSeries.derivative (hodgeChernLogSeries chOdd)) *
            PowerSeries.coeff p.2 (hodgeTotalChernSeries chOdd) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simp_rw [coeff_derivative_hodgeChernLogSeries, coeff_hodgeTotalChernSeries]
        let term : ℕ → A := fun m ↦
          algebraMap ℚ A (((2 * m + 1)! : ℕ) : ℚ) * chOdd m * hodgeChernClass chOdd (k - 2 * m)
        suffices hsum : ∀ n : ℕ,
            (∑ j ∈ Finset.range (n + 1),
              (if j % 2 = 0 then
                algebraMap ℚ A (((j + 1)! : ℕ) : ℚ) * chOdd (j / 2)
              else 0) * hodgeChernClass chOdd (k - j)) =
            ∑ m ∈ Finset.range (n / 2 + 1), term m by
          exact (hsum k).symm
        intro n
        induction n with
        | zero => simp [term]
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]
          by_cases hne : (n + 1) % 2 = 0
          · have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
            have hmul : 2 * (n / 2 + 1) = n + 1 := by omega
            rw [ite_eq_left hne, hdiv, Finset.sum_range_succ _ (n / 2 + 1)]
            congr 1
            dsimp [term]
            rw [hmul]
          · have hdiv : (n + 1) / 2 = n / 2 := by omega
            rw [ite_eq_right hne, zero_mul, hdiv, add_zero]

private lemma rescale_neg_one_derivative_hodgeChernLogSeries (chOdd : ℕ → A) :
    PowerSeries.rescale (-1 : A) (PowerSeries.derivative (hodgeChernLogSeries chOdd)) =
      PowerSeries.derivative (hodgeChernLogSeries chOdd) := by
  ext j
  rw [PowerSeries.coeff_rescale, coeff_derivative_hodgeChernLogSeries]
  by_cases hj : j % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    have hpow : (-1 : A) ^ (2 * m) = 1 := by rw [pow_mul]; simp
    simp [hj, hpow]
  · simp [hj]

omit [Algebra ℚ A] in
private lemma derivative_rescale_neg_one (f : PowerSeries A) :
    PowerSeries.derivative (PowerSeries.rescale (-1 : A) f) =
      -PowerSeries.rescale (-1 : A) (PowerSeries.derivative f) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, map_neg,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ]
  ring

/-- **Mumford's Hodge Chern series relation**: for every odd Chern character sequence
`chOdd : ℕ → A` over a commutative $\mathbb{Q}$-algebra `A`, the product of the total Chern series
and its dual equals `1` in `PowerSeries A`: $\Lambda(t) \Lambda(-t) = 1$. -/
theorem hodgeTotalChernSeries_mul_dual (chOdd : ℕ → A) :
    hodgeTotalChernSeries chOdd * hodgeDualTotalChernSeries chOdd = 1 := by
  let P := hodgeTotalChernSeries chOdd * hodgeDualTotalChernSeries chOdd
  have hderiv : PowerSeries.derivative P = 0 := by
    change PowerSeries.derivative
      (hodgeTotalChernSeries chOdd * PowerSeries.rescale (-1 : A) (hodgeTotalChernSeries chOdd)) = 0
    rw [Derivation.leibniz, derivative_hodgeTotalChernSeries, derivative_rescale_neg_one,
      derivative_hodgeTotalChernSeries, map_mul, rescale_neg_one_derivative_hodgeChernLogSeries]
    simp only [smul_eq_mul]
    ring
  ext n
  cases n with
  | zero =>
    change PowerSeries.coeff 0 P = PowerSeries.coeff 0 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_hodgeTotalChernSeries, constantCoeff_hodgeDualTotalChernSeries, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
  | succ k =>
    have hc : PowerSeries.coeff k (PowerSeries.derivative P) = 0 := by rw [hderiv, map_zero]
    rw [PowerSeries.coeff_derivative] at hc
    have hinv : algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) * ((k : A) + 1) = 1 := by
      have hcast : ((k : A) + 1) = algebraMap ℚ A ((k + 1 : ℕ) : ℚ) := by push_cast; simp
      rw [hcast, ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), map_one]
    have hk0 : PowerSeries.coeff (k + 1) P = 0 := by
      calc
        PowerSeries.coeff (k + 1) P
          = PowerSeries.coeff (k + 1) P *
              (algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) * ((k : A) + 1)) := by rw [hinv, mul_one]
        _ = algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) *
              (PowerSeries.coeff (k + 1) P * ((k : A) + 1)) := by ring
        _ = 0 := by rw [hc, mul_zero]
    rw [hk0, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]

/-- Alternating quadratic Chern class relation
$\sum_{j=0}^m (-1)^{m-j} \lambda_j \lambda_{m-j} = 0$ for every $m \ge 1$. -/
theorem hodgeChernClass_alternating_sum_eq_zero (chOdd : ℕ → A) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (m + 1),
      (-1 : A) ^ (m - j) * hodgeChernClass chOdd j * hodgeChernClass chOdd (m - j) = 0 := by
  have hc := congrArg (PowerSeries.coeff m) (hodgeTotalChernSeries_mul_dual chOdd)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (by omega : m ≠ 0)] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_hodgeTotalChernSeries, coeff_hodgeDualTotalChernSeries]
  ring

/-- **Mumford's top Hodge class nilpotency** ($\lambda_g^2 = 0$ for $g \ge 1$): whenever a
sequence `chOdd : ℕ → A` defines a rank-$g$ bundle (`∀ k > g, hodgeChernClass chOdd k = 0`) with
`1 ≤ g`, the top Chern class satisfies `hodgeChernClass chOdd g ^ 2 = 0`. -/
theorem hodgeChernClass_top_sq_eq_zero (chOdd : ℕ → A) {g : ℕ} (hg : 1 ≤ g)
    (hrank : ∀ k : ℕ, g < k → hodgeChernClass chOdd k = 0) :
    hodgeChernClass chOdd g ^ 2 = 0 := by
  have hsum := hodgeChernClass_alternating_sum_eq_zero chOdd (m := 2 * g) (by omega)
  have hsingle : ∑ j ∈ Finset.range (2 * g + 1),
      (-1 : A) ^ (2 * g - j) * hodgeChernClass chOdd j * hodgeChernClass chOdd (2 * g - j) =
      (-1 : A) ^ g * hodgeChernClass chOdd g ^ 2 := by
    rw [Finset.sum_eq_single g]
    · rw [show 2 * g - g = g by omega, sq]
      ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hrank (2 * g - j) (by omega), mul_zero]
      · rw [hrank j hgt, mul_zero, zero_mul]
    · intro hg_not
      exfalso
      exact hg_not (Finset.mem_range.mpr (by omega))
  rw [hsingle] at hsum
  calc
    hodgeChernClass chOdd g ^ 2
      = (-1 : A) ^ g * ((-1 : A) ^ g * hodgeChernClass chOdd g ^ 2) := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    _ = 0 := by rw [hsum, mul_zero]

end MumfordChernSeries

/-! ### 2. Ordered-Transposition Simple Hurwitz Numbers $H_{g,\mu}$ -/

section SimpleHurwitzNumbers

/-- **Ordered-branch-point simple Hurwitz number** $H_{g,\mu} \in \mathbb{Q}$ for genus `g` and
labeled pole profile `μ : Fin n → ℕ` over $\infty$, counting connected degree-$(\sum_i \mu_i)$
covers of $\mathbb{P}^1$ with $r = 2g - 2 + \sum_i \mu_i + n$ ordered simple finite branch points,
weighted by inverse automorphism factors (`1 / (∑ i, μ i)!`). -/
noncomputable def simpleHurwitzNumber (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  if (∀ i, 0 < μ i) ∧ 0 ≤ SimpleHurwitz.ramificationNumber g μ then
    (Nat.card (SimpleHurwitz.MonodromyFactorization
      (SimpleHurwitz.ramificationNumber g μ).toNat μ) : ℚ) /
      (((∑ i, μ i)! : ℕ) : ℚ)
  else 0

/-- Definitional unfolding of `simpleHurwitzNumber`. -/
theorem simpleHurwitzNumber_def (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) :
    simpleHurwitzNumber g μ =
      if (∀ i, 0 < μ i) ∧ 0 ≤ SimpleHurwitz.ramificationNumber g μ then
        (Nat.card (SimpleHurwitz.MonodromyFactorization
          (SimpleHurwitz.ramificationNumber g μ).toNat μ) : ℚ) /
          (((∑ i, μ i)! : ℕ) : ℚ)
      else 0 := rfl

/-- Exact bridge between the ordered-branch-point `simpleHurwitzNumber` and the $1/r!$-normalized
`SimpleHurwitz.hurwitzNumber`. -/
theorem simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) :
    simpleHurwitzNumber g μ =
      (((SimpleHurwitz.ramificationNumber g μ).toNat ! : ℕ) : ℚ) *
        SimpleHurwitz.hurwitzNumber g μ := by
  have hdef : SimpleHurwitz.hurwitzNumber g μ =
      if (∀ i, 0 < μ i) ∧ 0 ≤ SimpleHurwitz.ramificationNumber g μ then
        (Nat.card (SimpleHurwitz.MonodromyFactorization
          (SimpleHurwitz.ramificationNumber g μ).toNat μ) : ℚ) /
          (((∑ i, μ i).factorial : ℚ) *
            ((SimpleHurwitz.ramificationNumber g μ).toNat.factorial : ℚ))
      else 0 := rfl
  rw [simpleHurwitzNumber_def, hdef]
  split_ifs with h
  · have hrf : (((SimpleHurwitz.ramificationNumber g μ).toNat ! : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hrf]
  · simp

/-- Simple Hurwitz numbers are nonnegative rational numbers. -/
theorem simpleHurwitzNumber_nonneg (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) :
    0 ≤ simpleHurwitzNumber g μ := by
  rw [simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber]
  exact mul_nonneg (Nat.cast_nonneg _) (SimpleHurwitz.hurwitzNumber_nonneg g μ)

/-- Permutation invariance of `simpleHurwitzNumber` under relabeling the poles over $\infty$. -/
theorem simpleHurwitzNumber_comp_equiv (g : ℕ) {n m : ℕ} (e : Fin m ≃ Fin n) (μ : Fin n → ℕ) :
    simpleHurwitzNumber g (μ ∘ e) = simpleHurwitzNumber g μ := by
  have hmn : m = n := Fintype.card_fin m ▸ Fintype.card_fin n ▸ Fintype.card_congr e
  subst hmn
  have hsum : (∑ i, (μ ∘ e) i) = ∑ i, μ i := Equiv.sum_comp e μ
  have hram :
      SimpleHurwitz.ramificationNumber g (μ ∘ e) = SimpleHurwitz.ramificationNumber g μ := by
    rw [SimpleHurwitz.ramificationNumber_def, SimpleHurwitz.ramificationNumber_def, hsum]
  rw [simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber,
    simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber, hram,
    SimpleHurwitz.hurwitzNumber_comp_equiv g μ e]

/-- Multiplicative pole prefactor $\prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!} \in \mathbb{Q}$ in
the ELSV formula. -/
def hurwitzPoleFactor {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  ∏ i : Fin n, ((μ i : ℚ) ^ μ i) / (((μ i)! : ℕ) : ℚ)

/-- Unfolding equation for `hurwitzPoleFactor`. -/
@[simp, grind =]
theorem hurwitzPoleFactor_def {n : ℕ} (μ : Fin n → ℕ) :
    hurwitzPoleFactor μ = ∏ i : Fin n, ((μ i : ℚ) ^ μ i) / (((μ i)! : ℕ) : ℚ) := rfl

/-- On an unramified profile `(1, …, 1)`, `hurwitzPoleFactor` equals `1`. -/
@[grind =]
theorem hurwitzPoleFactor_ones (n : ℕ) : hurwitzPoleFactor (fun _ : Fin n ↦ 1) = 1 := by
  simp [hurwitzPoleFactor]

/-- Exact evaluation $H_{0,(1)} = 1$. -/
@[simp]
theorem simpleHurwitzNumber_zero_one : simpleHurwitzNumber 0 ![1] = 1 := by
  rw [simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber, SimpleHurwitz.hurwitzNumber_zero_one]
  have hr : (SimpleHurwitz.ramificationNumber 0 ![1]).toNat = 0 := by decide
  rw [hr]
  norm_num

/-- Exact evaluation $H_{0,(1,1,1)} = 24 = 4! \cdot 3^0$. -/
@[simp]
theorem simpleHurwitzNumber_zero_one_one_one : simpleHurwitzNumber 0 ![1, 1, 1] = 24 := by
  rw [simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber,
    SimpleHurwitz.hurwitzNumber_zero_one_one_one]
  have hr : (SimpleHurwitz.ramificationNumber 0 ![1, 1, 1]).toNat = 4 := by decide
  rw [hr]
  simp only [Nat.factorial]
  norm_num

/-- Exact evaluation $H_{1,(1)} = 0$ (no degree-$1$ genus-$1$ branched cover exists). -/
@[simp]
theorem simpleHurwitzNumber_one_one : simpleHurwitzNumber 1 ![1] = 0 := by
  rw [simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber, SimpleHurwitz.hurwitzNumber_one_one,
    mul_zero]

/-- Exact evaluation $H_{1,(2)} = 1 / 2$ (ordered-transposition genus-$1$ double cover of
$\mathbb{P}^1$ with $r = 3$ simple branch points and $|\mathrm{Aut}| = 2$). -/
@[simp]
theorem simpleHurwitzNumber_one_two : simpleHurwitzNumber 1 ![2] = 1 / 2 := by
  rw [simpleHurwitzNumber_eq_factorial_mul_hurwitzNumber, SimpleHurwitz.hurwitzNumber_one_two]
  have hr : (SimpleHurwitz.ramificationNumber 1 ![2]).toNat = 3 := by decide
  rw [hr]
  simp only [Nat.factorial]
  norm_num

end SimpleHurwitzNumbers

/-! ### 3. Constructive Linear Hodge Integrals via Mumford GRR & Genus-$0$ Multinomial Theorem -/

section LinearHodgeIntegrals

/-- **Constructive linear Hodge integral**
$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k \in \mathbb{Q}$
for genus `g : ℕ`, Hodge degree `k : ℕ`, and $\psi$-exponent multiset `b : Multiset ℕ`, defined by
well-founded recursion on `k` from `wittenKontsevichPsi` ($k = 0$) via Mumford's
Grothendieck--Riemann--Roch expression for $\mathrm{ch}_{2m-1}(\mathbb{E})$ and Newton's identity
$k \lambda_k = \sum_{2m-1 \le k} (2m-1)! \mathrm{ch}_{2m-1}(\mathbb{E}) \lambda_{k-2m+1}$. -/
noncomputable def linearHodgeIntegral (g k : ℕ) (b : Multiset ℕ) : ℚ :=
  if 2 * g + b.card ≤ 2 then 0
  else if g < k then 0
  else if b.sum + k + 3 ≠ 3 * g + b.card then 0
  else match k with
    | 0 => wittenKontsevichPsi g b
    | k₀ + 1 =>
      (1 / ((k₀ + 1 : ℕ) : ℚ)) *
        (Finset.range (k₀ / 2 + 1)).attach.sum fun m ↦
          have _hk : k₀ - 2 * m.1 < k₀ + 1 := by omega
          let r := 2 * m.1 + 1
          let kp := k₀ - 2 * m.1
          let pref : ℚ :=
            ((r ! : ℕ) : ℚ) * bernoulli' (2 * m.1 + 2) / (((2 * m.1 + 2)! : ℕ) : ℚ)
          let tKap : ℚ := linearHodgeIntegral g kp ((2 * m.1 + 2) ::ₘ b)
          let tPsi : ℚ := (b.map fun bi ↦ linearHodgeIntegral g kp ((bi + r) ::ₘ b.erase bi)).sum
          let tIrr : ℚ :=
            if 1 ≤ g then
              (1 / 2 : ℚ) * ∑ a ∈ Finset.range (2 * m.1 + 1),
                ((-1 : ℚ) ^ a) * linearHodgeIntegral (g - 1) kp (a ::ₘ (2 * m.1 - a) ::ₘ b)
            else 0
          let tSep : ℚ :=
            (1 / 2 : ℚ) * ∑ T ∈ (Finset.univ : Finset (Finset (Fin b.card))),
              ∑ g₁ ∈ Finset.range (g + 1),
                (Finset.range (kp + 1)).attach.sum fun k₁ ↦
                  have _hk1 : k₁.1 < k₀ + 1 := by
                    have := Finset.mem_range.mp k₁.2
                    omega
                  have _hk2 : kp - k₁.1 < k₀ + 1 := by omega
                  ∑ a ∈ Finset.range (2 * m.1 + 1),
                    ((-1 : ℚ) ^ a) *
                      linearHodgeIntegral g₁ k₁.1 (a ::ₘ sortedSubmultiset b T) *
                      linearHodgeIntegral (g - g₁) (kp - k₁.1)
                        ((2 * m.1 - a) ::ₘ sortedSubmultiset b Tᶜ)
          pref * (tKap - tPsi + tIrr + tSep)
termination_by k

/-- Indexed wrapper $\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_k$
for `b : Fin n → ℕ`. -/
noncomputable def linearHodgeIntegralFun (g k : ℕ) {n : ℕ} (b : Fin n → ℕ) : ℚ :=
  linearHodgeIntegral g k (Finset.univ.val.map b)

/-- Unfolding equation for `linearHodgeIntegralFun`. -/
@[simp, grind =]
theorem linearHodgeIntegralFun_def (g k : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    linearHodgeIntegralFun g k b = linearHodgeIntegral g k (Finset.univ.val.map b) := rfl

/-- Vanishing of `linearHodgeIntegral` on unstable curve parameters `2 * g + b.card ≤ 2`. -/
theorem linearHodgeIntegral_of_unstable {g k : ℕ} {b : Multiset ℕ} (h : 2 * g + b.card ≤ 2) :
    linearHodgeIntegral g k b = 0 := by
  rw [linearHodgeIntegral.eq_def]
  simp [h]

/-- Vanishing of `linearHodgeIntegral` when the Hodge degree exceeds the genus (`g < k`). -/
theorem linearHodgeIntegral_of_gt_genus {g k : ℕ} (h : g < k) (b : Multiset ℕ) :
    linearHodgeIntegral g k b = 0 := by
  rw [linearHodgeIntegral.eq_def]
  split_ifs <;> rfl

/-- Vanishing of `linearHodgeIntegral` off the virtual-dimension hyperplane
`b.sum + k + 3 = 3 * g + b.card`. -/
theorem linearHodgeIntegral_of_sum_ne {g k : ℕ} {b : Multiset ℕ}
    (h : b.sum + k + 3 ≠ 3 * g + b.card) :
    linearHodgeIntegral g k b = 0 := by
  rw [linearHodgeIntegral.eq_def]
  split_ifs <;> rfl

/-- At Hodge degree $k = 0$ ($\lambda_0 = 1$), `linearHodgeIntegral g 0 b` coincides identically
with the Witten--Kontsevich descendant correlator `wittenKontsevichPsi g b`. -/
@[simp, grind =]
theorem linearHodgeIntegral_zero_right (g : ℕ) (b : Multiset ℕ) :
    linearHodgeIntegral g 0 b = wittenKontsevichPsi g b := by
  rw [linearHodgeIntegral.eq_def]
  by_cases hstab : 2 * g + b.card ≤ 2
  · simp [hstab]
  · by_cases hdim : b.sum + 0 + 3 ≠ 3 * g + b.card
    · simp [hstab, hdim]
    · simp [hstab, hdim]

/-- At Hodge degree $k = 0$, `linearHodgeIntegralFun g 0 b` agrees with
`wittenKontsevichPsiFun g b`. -/
@[grind =]
theorem linearHodgeIntegralFun_zero_right (g : ℕ) {n : ℕ} (b : Fin n → ℕ) :
    linearHodgeIntegralFun g 0 b = wittenKontsevichPsiFun g b := by
  rw [linearHodgeIntegralFun_def, linearHodgeIntegral_zero_right, wittenKontsevichPsiFun_def]

/-- Symmetry of `linearHodgeIntegralFun` under marked-point permutations. -/
theorem linearHodgeIntegralFun_comp_equiv (g k : ℕ) {n m : ℕ} (e : Fin m ≃ Fin n)
    (b : Fin n → ℕ) :
    linearHodgeIntegralFun g k (b ∘ e) = linearHodgeIntegralFun g k b := by
  rw [linearHodgeIntegralFun_def, linearHodgeIntegralFun_def]
  have hmap : (Finset.univ : Finset (Fin m)).val.map (b ∘ e) =
      (Finset.univ : Finset (Fin n)).val.map b := by
    have hev : (Finset.univ : Finset (Fin m)).val.map e = (Finset.univ : Finset (Fin n)).val := by
      simp
    rw [← Multiset.map_map, hev]
  rw [hmap]

/-- Exact evaluation $\int_{\overline{\mathcal{M}}_{1,1}} \lambda_1 = 1 / 24$ proved directly from
Mumford's Grothendieck--Riemann--Roch recursion under standard Lean axioms. -/
@[simp]
theorem linearHodgeIntegral_one_one_zero : linearHodgeIntegral 1 1 {0} = 1 / 24 := by
  have hsep : ∑ T ∈ (Finset.univ : Finset (Finset (Fin ({0} : Multiset ℕ).card))),
      ∑ g₁ ∈ Finset.range 2,
        (Finset.range 1).attach.sum (fun k₁ ↦
          ∑ a ∈ Finset.range 1,
            ((-1 : ℚ) ^ a) *
              linearHodgeIntegral g₁ k₁.1 (a ::ₘ sortedSubmultiset {0} T) *
              linearHodgeIntegral (1 - g₁) (0 - k₁.1)
                ((0 - a) ::ₘ sortedSubmultiset {0} Tᶜ)) = 0 := by
    refine Finset.sum_eq_zero fun T _ ↦ Finset.sum_eq_zero fun g₁ hg₁ ↦ ?_
    rw [Finset.sum_attach (Finset.range 1) (fun k₁ ↦
      ∑ a ∈ Finset.range 1,
        ((-1 : ℚ) ^ a) *
          linearHodgeIntegral g₁ k₁ (a ::ₘ sortedSubmultiset {0} T) *
          linearHodgeIntegral (1 - g₁) (0 - k₁) ((0 - a) ::ₘ sortedSubmultiset {0} Tᶜ)),
      Finset.range_one, Finset.sum_singleton, Finset.sum_singleton]
    rw [Finset.mem_range] at hg₁
    have hTle : T.card ≤ 1 := by simpa using Finset.card_le_univ T
    have hTcle : Tᶜ.card ≤ 1 := by simpa using Finset.card_le_univ Tᶜ
    rcases (by omega : g₁ = 0 ∨ g₁ = 1) with rfl | rfl
    · have hu : 2 * 0 + (0 ::ₘ sortedSubmultiset {0} T).card ≤ 2 := by
        simp only [Multiset.card_cons, card_sortedSubmultiset]; omega
      rw [linearHodgeIntegral_of_unstable hu, mul_zero, zero_mul]
    · have hu : 2 * (1 - 1) + ((0 - 0) ::ₘ sortedSubmultiset {0} Tᶜ).card ≤ 2 := by
        simp only [Multiset.card_cons, card_sortedSubmultiset]; omega
      rw [linearHodgeIntegral_of_unstable hu, mul_zero]
  rw [linearHodgeIntegral.eq_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  dsimp only
  rw [show 0 / 2 + 1 = 1 from rfl, Finset.sum_attach (Finset.range 1) (fun m ↦
    let r := 2 * m + 1
    let kp := 0 - 2 * m
    let pref : ℚ := ((r ! : ℕ) : ℚ) * bernoulli' (2 * m + 2) / (((2 * m + 2)! : ℕ) : ℚ)
    let tKap : ℚ := linearHodgeIntegral 1 kp ((2 * m + 2) ::ₘ {0})
    let tPsi : ℚ := (({0} : Multiset ℕ).map fun bi ↦
      linearHodgeIntegral 1 kp ((bi + r) ::ₘ ({0} : Multiset ℕ).erase bi)).sum
    let tIrr : ℚ :=
      if 1 ≤ 1 then
        (1 / 2 : ℚ) * ∑ a ∈ Finset.range (2 * m + 1),
          ((-1 : ℚ) ^ a) * linearHodgeIntegral (1 - 1) kp (a ::ₘ (2 * m - a) ::ₘ {0})
      else 0
    let tSep : ℚ :=
      (1 / 2 : ℚ) * ∑ T ∈ (Finset.univ : Finset (Finset (Fin ({0} : Multiset ℕ).card))),
        ∑ g₁ ∈ Finset.range (1 + 1),
          (Finset.range (kp + 1)).attach.sum fun k₁ ↦
            ∑ a ∈ Finset.range (2 * m + 1),
              ((-1 : ℚ) ^ a) *
                linearHodgeIntegral g₁ k₁.1 (a ::ₘ sortedSubmultiset {0} T) *
                linearHodgeIntegral (1 - g₁) (kp - k₁.1)
                  ((2 * m - a) ::ₘ sortedSubmultiset {0} Tᶜ)
    pref * (tKap - tPsi + tIrr + tSep)), Finset.range_one, Finset.sum_singleton]
  dsimp only
  rw [show 0 - 2 * 0 = 0 from rfl, show 0 + 1 = 1 from rfl, hsep]
  rw [Finset.range_one, Finset.sum_singleton, Multiset.map_singleton, Multiset.erase_singleton,
    Multiset.sum_singleton, ite_eq_left (le_refl 1)]
  have hkap : linearHodgeIntegral 1 0 (2 ::ₘ {0}) = 1 / 24 := by
    rw [linearHodgeIntegral_zero_right, show (2 ::ₘ {0} : Multiset ℕ) = 0 ::ₘ {2} by
      simpa using Multiset.pair_comm 2 0, wittenKontsevichPsi_one_zero_two]
  have hpsi : linearHodgeIntegral 1 0 {1} = 1 / 24 := by
    rw [linearHodgeIntegral_zero_right, wittenKontsevichPsi_one_one]
  have hirr : linearHodgeIntegral 0 0 (0 ::ₘ 0 ::ₘ {0}) = 1 := by
    rw [linearHodgeIntegral_zero_right, wittenKontsevichPsi_zero_three]
  rw [show 2 * 0 + 2 = 2 from rfl, show 0 + (2 * 0 + 1) = 1 from rfl,
    show 2 * 0 - 0 = 0 from rfl, show (1 ::ₘ (0 : Multiset ℕ)) = {1} from rfl,
    hkap, hpsi, hirr, bernoulli'_two]
  simp only [Nat.factorial]
  norm_num

/-- Indexed genus-$1$ evaluation $\int_{\overline{\mathcal{M}}_{1,1}} \lambda_1 = 1 / 24$. -/
theorem linearHodgeIntegralFun_one_one_zero : linearHodgeIntegralFun 1 1 ![0] = 1 / 24 := by
  have hm : (Finset.univ : Finset (Fin 1)).val.map (![0] : Fin 1 → ℕ) = {0} := rfl
  rw [linearHodgeIntegralFun_def, hm, linearHodgeIntegral_one_one_zero]

/-- **Faber--Pandharipande $\lambda_g$ Bernoulli constant**
$C_g^{\mathrm{FP}} := \frac{2^{2g-1} - 1}{2^{2g-1}} \frac{|B_{2g}|}{(2g)!} \in \mathbb{Q}$
(with $C_0^{\mathrm{FP}} = 1$). -/
def faberPandharipandeLambdaGConst (g : ℕ) : ℚ :=
  if g = 0 then 1
  else (((2 : ℚ) ^ (2 * g - 1) - 1) / (2 : ℚ) ^ (2 * g - 1)) *
    (|bernoulli' (2 * g)| / (((2 * g)! : ℕ) : ℚ))

/-- Genus-$0$ normalization $C_0^{\mathrm{FP}} = 1$. -/
@[simp, grind =]
theorem faberPandharipandeLambdaGConst_zero : faberPandharipandeLambdaGConst 0 = 1 := rfl

/-- Genus-$1$ evaluation $C_1^{\mathrm{FP}} = 1 / 24$. -/
@[simp, grind =]
theorem faberPandharipandeLambdaGConst_one : faberPandharipandeLambdaGConst 1 = 1 / 24 := by
  simp [faberPandharipandeLambdaGConst, bernoulli'_two, Nat.factorial]
  norm_num

/-- Genus-$2$ evaluation $C_2^{\mathrm{FP}} = 7 / 5760$. -/
@[simp, grind =]
theorem faberPandharipandeLambdaGConst_two : faberPandharipandeLambdaGConst 2 = 7 / 5760 := by
  simp [faberPandharipandeLambdaGConst, bernoulli'_four, Nat.factorial]
  norm_num

/-- **ELSV Hodge integral functional**
$\int_{\overline{\mathcal{M}}_{g,n}} \Lambda_g^\vee(1) \prod_{i=1}^n (1 - \mu_i \psi_i)^{-1}$
in $\mathbb{Q}$, expanded as a finite polynomial sum over multi-indices `b`. -/
noncomputable def elsvHodgeIntegral (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  if 2 < 2 * g + n then
    ∑ k ∈ Finset.range (g + 1),
      ((-1 : ℚ) ^ k) *
        ∑ b ∈ Finset.piAntidiag Finset.univ (3 * g + n - (k + 3)),
          (∏ i : Fin n, ((μ i : ℚ) ^ b i)) * linearHodgeIntegralFun g k b
  else 0

/-- Full right-hand side $r! \prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!} \cdot
\mathrm{elsvHodgeIntegral}\;g\;\mu$ of the Ekedahl--Lando--Shapiro--Vainshtein formula. -/
noncomputable def elsvRhs (g : ℕ) {n : ℕ} (μ : Fin n → ℕ) : ℚ :=
  (((SimpleHurwitz.ramificationNumber g μ).toNat ! : ℕ) : ℚ) *
    hurwitzPoleFactor μ * elsvHodgeIntegral g μ

/-- In genus $0$ with $n \ge 3$ poles, `elsvHodgeIntegral 0 μ` evaluates by Witten's genus-$0$
multinomial theorem to $(\sum_i \mu_i)^{n - 3}$. -/
theorem elsvHodgeIntegral_zero {n : ℕ} (hn : 3 ≤ n) (μ : Fin n → ℕ) :
    elsvHodgeIntegral 0 μ = ((∑ i : Fin n, μ i : ℕ) : ℚ) ^ (n - 3) := by
  rw [elsvHodgeIntegral, ite_eq_left (by omega)]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, mul_zero]
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ (μ i : ℚ)) (n - 3)
  push_cast at hpow ⊢
  rw [hpow]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbsum : ∑ i : Fin n, b i = n - 3 := (Finset.mem_piAntidiag.mp hb).1
  rw [linearHodgeIntegralFun_zero_right,
    wittenKontsevichPsiFun_zero_eq_genusZeroPsiCorrelator,
    genusZeroPsiCorrelator_of_sum_add_three_eq (by rw [hbsum, Fintype.card_fin]; omega)]
  ring

/-- **Mumford Hodge Chern relation and genus-$0$ ELSV polynomial identity** (proved under standard
Lean axioms):
1. $\Lambda(t)\Lambda^\vee(t) = 1$ in `PowerSeries A` and $\lambda_g^2 = 0$ for every rank-$g$
   Hodge bundle with $g \ge 1$;
2. For $g = 0$ and $n \ge 3$ poles, the ELSV right-hand side `elsvRhs 0 μ` reduces identically to
   $r! \, (\sum_i \mu_i)^{n-3} \prod_{i=1}^n \frac{\mu_i^{\mu_i}}{\mu_i!}$. -/
theorem mumford_hodge_relation_hurwitz_g0 {A : Type*} [CommRing A] [Algebra ℚ A]
    (chOdd : ℕ → A) {g : ℕ} (hg : 1 ≤ g)
    (hrank : ∀ k : ℕ, g < k → hodgeChernClass chOdd k = 0)
    {n : ℕ} (hn : 3 ≤ n) (μ : Fin n → ℕ) :
    (hodgeTotalChernSeries chOdd * hodgeDualTotalChernSeries chOdd = 1 ∧
      hodgeChernClass chOdd g ^ 2 = 0) ∧
      elsvRhs 0 μ =
        (((SimpleHurwitz.ramificationNumber 0 μ).toNat ! : ℕ) : ℚ) *
          hurwitzPoleFactor μ * (((∑ i : Fin n, μ i : ℕ) : ℚ) ^ (n - 3)) :=
  ⟨⟨hodgeTotalChernSeries_mul_dual chOdd, hodgeChernClass_top_sq_eq_zero chOdd hg hrank⟩,
    by rw [elsvRhs, elsvHodgeIntegral_zero hn]⟩

end LinearHodgeIntegrals

/-! ### 4. ELSV Formula, Faber--Pandharipande $\lambda_g$-Theorem, and Concrete Witnesses -/

section ElsvAndFaberPandharipandePillars

/-- **Ekedahl--Lando--Shapiro--Vainshtein (ELSV) Hurwitz--Hodge Formula**
(T. Ekedahl, S. Lando, M. Shapiro, and A. Vainshtein, *Hurwitz numbers and intersections on moduli
spaces of curves*, Invent. Math. **146** (2001), 297--327, Theorem 1.1; T. Graber and R. Vakil,
*Hodge integrals and Hurwitz numbers via virtual localization*, Compos. Math. **135** (2003),
25--36): for every genus `g : ℕ`, positive number of labeled poles `0 < n`, stability condition
`2 < 2 * g + n`, and positive partition profile `μ : Fin n → ℕ` (`∀ i, 0 < μ i`), the simple
Hurwitz number $H_{g,\mu}$ equals `elsvRhs g μ`. -/
megatheorem elsv_hurwitz_hodge_formula (g : ℕ) {n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n)
    (μ : Fin n → ℕ) (hpos : ∀ i : Fin n, 0 < μ i) :
    simpleHurwitzNumber g μ = elsvRhs g μ

/-- **Faber--Pandharipande $\lambda_g$-Theorem**
(C. Faber and R. Pandharipande, *Hodge integrals, partition matrices, and the $\lambda_g$
conjecture*, Ann. of Math. (2) **157** (2003), 97--124, Theorem 1; C. Faber and R. Pandharipande,
*Hodge integrals and Gromov--Witten theory*, Invent. Math. **139** (2000), 173--199, Theorem 2):
for every `g n : ℕ` with `2 < 2 * g + n` and every exponent tuple `b : Fin n → ℕ` satisfying the
codimension identity `∑ i, b i + 3 = 2 * g + n`, the top Hodge integral
$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{b_1} \cdots \psi_n^{b_n} \lambda_g$ equals
$\binom{2g - 3 + n}{b_1, \dots, b_n} C_g^{\mathrm{FP}}$. -/
megatheorem faber_pandharipande_lambda_g_integral (g n : ℕ) (hstab : 2 < 2 * g + n)
    (b : Fin n → ℕ) (hb : (∑ i : Fin n, b i) + 3 = 2 * g + n) :
    linearHodgeIntegralFun g g b =
      (Nat.multinomial Finset.univ b : ℚ) * faberPandharipandeLambdaGConst g

/-- Combined **Ekedahl--Lando--Shapiro--Vainshtein and Faber--Pandharipande Theorem**
(Ekedahl, Lando, Shapiro, and Vainshtein, Invent. Math. **146** (2001), 297--327, Theorem 1.1;
Faber and Pandharipande, Ann. of Math. (2) **157** (2003), 97--124, Theorem 1). -/
@[megatheorem_corollary]
theorem elsv_faber_pandharipande_theorem (g : ℕ) {n : ℕ} (hn : 0 < n) (hstab : 2 < 2 * g + n)
    (μ : Fin n → ℕ) (hpos : ∀ i : Fin n, 0 < μ i)
    (b : Fin n → ℕ) (hb : (∑ i : Fin n, b i) + 3 = 2 * g + n) :
    simpleHurwitzNumber g μ = elsvRhs g μ ∧
      linearHodgeIntegralFun g g b =
        (Nat.multinomial Finset.univ b : ℚ) * faberPandharipandeLambdaGConst g :=
  ⟨elsv_hurwitz_hodge_formula g hn hstab μ hpos,
    faber_pandharipande_lambda_g_integral g n hstab b hb⟩

/-- **Cayley--Dénes Hurwitz Tree Formula** ($H_{0,(1^d)} = (2d - 2)! \, d^{d - 3}$ for $d \ge 3$),
derived as an immediate corollary of `elsv_hurwitz_hodge_formula` and `elsvHodgeIntegral_zero`. -/
@[megatheorem_corollary]
theorem cayley_hurwitz_tree_formula {d : ℕ} (hd : 3 ≤ d) :
    simpleHurwitzNumber 0 (fun _ : Fin d ↦ 1) =
      (((2 * d - 2)! : ℕ) : ℚ) * (d : ℚ) ^ (d - 3) := by
  rw [elsv_hurwitz_hodge_formula 0 (by omega) (by omega) (fun _ ↦ 1) (fun _ ↦ Nat.zero_lt_one),
    elsvRhs, hurwitzPoleFactor_ones, mul_one, elsvHodgeIntegral_zero hd]
  have hram : (SimpleHurwitz.ramificationNumber 0 (fun _ : Fin d ↦ 1)).toNat = 2 * d - 2 := by
    simp [SimpleHurwitz.ramificationNumber_def]
    omega
  have hsum : (∑ _i : Fin d, 1) = d := by simp
  rw [hram, hsum]

/-- **Non-degenerate genus-$1$ ELSV and $\lambda_1$ witness** (proved completely under standard Lean
axioms without megatheorems):
1. $\int_{\overline{\mathcal{M}}_{1,1}} \lambda_1 = 1 / 24 = C_1^{\mathrm{FP}}$;
2. $H_{1,(2)} = 1 / 2$ and `elsvRhs 1 ![2] = 1 / 2`, verifying `simpleHurwitzNumber 1 ![2] =
   elsvRhs 1 ![2]` unconditionally;
3. $H_{0,(1,1,1)} = 24 = 4! \cdot 3^0 = \mathrm{elsvRhs}\;0\;![1,1,1]$. -/
theorem elsv_g1_lambda1_witness :
    linearHodgeIntegralFun 1 1 ![0] = 1 / 24 ∧
      faberPandharipandeLambdaGConst 1 = 1 / 24 ∧
      simpleHurwitzNumber 1 ![2] = 1 / 2 ∧
      elsvRhs 1 ![2] = 1 / 2 ∧
      simpleHurwitzNumber 0 ![1, 1, 1] = 24 ∧
      elsvRhs 0 ![1, 1, 1] = 24 := by
  refine ⟨linearHodgeIntegralFun_one_one_zero, faberPandharipandeLambdaGConst_one,
    simpleHurwitzNumber_one_two, ?_, simpleHurwitzNumber_zero_one_one_one, ?_⟩
  · rw [elsvRhs]
    have hr : (SimpleHurwitz.ramificationNumber 1 ![2]).toNat = 3 := by decide
    have hp : hurwitzPoleFactor ![2] = 2 := by
      simp [hurwitzPoleFactor]
      norm_num
    have hi : elsvHodgeIntegral 1 ![2] = 1 / 24 := by
      rw [elsvHodgeIntegral, ite_eq_left (by decide)]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) 1 = {fun _ ↦ 1} := by
        ext f
        simp [funext_iff]
      have h1 : Finset.piAntidiag (Finset.univ : Finset (Fin 1)) 0 = {fun _ ↦ 0} := by
        ext f
        simp [funext_iff]
      change ((-1 : ℚ) ^ 0) *
          (∑ b ∈ Finset.piAntidiag Finset.univ 1,
            (∏ i : Fin 1, ((![2] i : ℚ) ^ b i)) * linearHodgeIntegralFun 1 0 b) +
        ((-1 : ℚ) ^ 1) *
          (∑ b ∈ Finset.piAntidiag Finset.univ 0,
            (∏ i : Fin 1, ((![2] i : ℚ) ^ b i)) * linearHodgeIntegralFun 1 1 b) = 1 / 24
      rw [h0, h1, Finset.sum_singleton, Finset.sum_singleton]
      have hl0 : linearHodgeIntegralFun 1 0 (fun _ : Fin 1 ↦ 1) = 1 / 24 := by
        rw [linearHodgeIntegralFun_zero_right]
        have hm : (Finset.univ : Finset (Fin 1)).val.map (fun _ : Fin 1 ↦ 1) = {1} := rfl
        rw [wittenKontsevichPsiFun_def, hm, wittenKontsevichPsi_one_one]
      have hl1 : linearHodgeIntegralFun 1 1 (fun _ : Fin 1 ↦ 0) = 1 / 24 := by
        have heq : (fun _ : Fin 1 ↦ 0) = ![0] := by ext i; fin_cases i; rfl
        rw [heq, linearHodgeIntegralFun_one_one_zero]
      rw [hl0, hl1]
      simp
      norm_num
    rw [hr, hp, hi]
    simp only [Nat.factorial]
    norm_num
  · rw [elsvRhs, elsvHodgeIntegral_zero (by decide)]
    have hr : (SimpleHurwitz.ramificationNumber 0 ![1, 1, 1]).toNat = 4 := by decide
    have hp : hurwitzPoleFactor ![1, 1, 1] = 1 := hurwitzPoleFactor_ones 3
    rw [hr, hp]
    simp [Nat.factorial]

/-- **Sharpness of the stability hypothesis `2 < 2 * g + n`** in `elsv_hurwitz_hodge_formula`: at
the unstable genus-$0$, $1$-pointed profile `(g, n) = (0, 1)` with `μ = ![1]`,
`simpleHurwitzNumber 0 ![1] = 1` whereas `elsvRhs 0 ![1] = 0`. -/
theorem elsv_stability_hypothesis_sharp :
    ¬(2 < 2 * 0 + 1) ∧ simpleHurwitzNumber 0 ![1] ≠ elsvRhs 0 ![1] := by
  refine ⟨by decide, ?_⟩
  rw [simpleHurwitzNumber_zero_one, elsvRhs, elsvHodgeIntegral, ite_eq_right (by decide), mul_zero]
  norm_num

/-- **Sharpness of the positive-pole hypothesis `∀ i, 0 < μ i`** in `elsv_hurwitz_hodge_formula`:
at `(g, n) = (0, 3)` with degenerate profile `μ = ![1, 1, 0]` (`2 < 2 * 0 + 3`),
`simpleHurwitzNumber 0 ![1, 1, 0] = 0` whereas `elsvRhs 0 ![1, 1, 0] = 6 ≠ 0`. -/
theorem elsv_part_pos_hypothesis_sharp :
    2 < 2 * 0 + 3 ∧ ¬(∀ i : Fin 3, 0 < (![1, 1, 0] : Fin 3 → ℕ) i) ∧
      simpleHurwitzNumber 0 ![1, 1, 0] ≠ elsvRhs 0 ![1, 1, 0] := by
  refine ⟨by decide, by decide, ?_⟩
  have h0 : simpleHurwitzNumber 0 ![1, 1, 0] = 0 := by
    rw [simpleHurwitzNumber_def, ite_eq_right (by rintro ⟨hp, _⟩; exact Nat.lt_irrefl 0 (hp 2))]
  have hrhs : elsvRhs 0 ![1, 1, 0] = 6 := by
    rw [elsvRhs, elsvHodgeIntegral_zero (by decide)]
    have hr : (SimpleHurwitz.ramificationNumber 0 ![1, 1, 0]).toNat = 3 := by decide
    have hp : hurwitzPoleFactor ![1, 1, 0] = 1 := by
      simp [hurwitzPoleFactor, Fin.prod_univ_three]
    rw [hr, hp]
    simp [Nat.factorial]
  rw [h0, hrhs]
  norm_num

end ElsvAndFaberPandharipandePillars

end AlgebraicGeometry
