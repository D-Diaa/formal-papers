module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.Combinatorics.SchwartzJanson

/-!
# Second-Order Inverse Moments of the Binomial Distribution

Second-order inverse rising-factorial moment identities and second inverse moment upper bounds for
Mathlib's binomial distribution `Bin(n, p)` and any `ℕ`-valued random variable satisfying
`HasLaw X Bin(n, p) P`:
1. Exact closed form and upper bound for the inverse rising-factorial moment
   $\mathbb{E}[((K + 1)(K + 2))^{-1}]$.
2. Non-asymptotic upper bounds $\mathbb{E}[(K + 1)^{-2}] \le 2 / (p^2 (n + 1)(n + 2))$
   (all $n \in \mathbb{N}$, $p \in (0, 1]$) and $\mathbb{E}[(K + 1)^{-2}] \le 2 / (p^2 n^2)$
   ($n \ge 1$, $p \in (0, 1]$), plus transfers via `HasLaw`.
3. Algebraic decomposition of $\mathbb{E}[K (K + 1)^{-2}] = \mathbb{E}[(K + 1)^{-1}] -
   \mathbb{E}[(K + 1)^{-2}]$ together with closed-form evaluation and upper bound for $p > 0$.
4. Concrete `[Nontrivial]` witness at $n = 2$, $p = 1/2$.

## Main declarations

- `ProbabilityTheory.integral_inv_add_one_mul_add_two_binomial`,
  `ProbabilityTheory.integral_inv_add_one_mul_add_two_of_hasLaw_binomial`,
  `ProbabilityTheory.integral_inv_add_one_mul_add_two_binomial_le`,
  `ProbabilityTheory.integral_inv_add_one_mul_add_two_le_of_hasLaw_binomial`:
  exact second-order inverse rising-factorial moment identity, `HasLaw` transfer, and upper bound.
- `ProbabilityTheory.integral_inv_add_one_sq_binomial_le_two_div`,
  `ProbabilityTheory.integral_inv_add_one_sq_binomial_le`,
  `ProbabilityTheory.integral_inv_add_one_sq_le_two_div_of_hasLaw_binomial`,
  `ProbabilityTheory.integral_inv_add_one_sq_of_hasLaw_binomial`:
  non-asymptotic upper bounds for $\mathbb{E}[(K + 1)^{-2}]$ under `Bin(n, p)` and `HasLaw`.
- `ProbabilityTheory.integral_mul_inv_add_one_sq_binomial`,
  `ProbabilityTheory.integral_mul_inv_add_one_sq_of_hasLaw_binomial`,
  `ProbabilityTheory.integral_mul_inv_add_one_sq_binomial_eq`,
  `ProbabilityTheory.integral_mul_inv_add_one_sq_binomial_le`:
  decomposition, closed-form identity, and upper bound for $\mathbb{E}[K (K + 1)^{-2}]$.
- `ProbabilityTheory.exists_nontrivial_inv_add_one_sq_binomial_witness`:
  concrete non-degenerate witness on `Bin(2, 1/2)`.
-/

public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped Finset ProbabilityTheory

/-! ### 1. Second-order inverse rising-factorial moment -/

section RisingFactorialMoment

/-- Exact second-order inverse rising-factorial moment identity for `Bin(n, p)`: for every
$n \in \mathbb{N}$ and $p \in (0, 1]$,
$\int ((k + 1)(k + 2))^{-1} \, \mathrm{d}\mathrm{Bin}(n, p)(k) =
(1 - (1 - p)^{n + 2} - (n + 2) p (1 - p)^{n + 1}) / (p^2 (n + 1)(n + 2))$. -/
theorem integral_inv_add_one_mul_add_two_binomial (n : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) =
      (1 - (1 - (p : ℝ)) ^ (n + 2) - ((n : ℝ) + 2) * (p : ℝ) * (1 - (p : ℝ)) ^ (n + 1)) /
        ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hden : (p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [eq_div_iff hden, integral_binomial, ← Nat.range_succ_eq_Iic, Finset.sum_mul]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) •
          (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ *
          ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        (p : ℝ) ^ (k + 2) * (1 - (p : ℝ)) ^ (n + 2 - (k + 2)) *
          ((n + 2).choose (k + 2) : ℝ) := by
    intro k _
    have habs1 : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have habs2 : ((n + 2 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
        ((n + 2).choose (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n + 1) (k + 1)
    push_cast at habs1 habs2
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hstep : (n.choose k : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
        (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ = ((n + 2).choose (k + 2) : ℝ) := by
      have hmid : (n.choose k : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) =
          ((n + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
        calc (n.choose k : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2)
            = (((n : ℝ) + 1) * (n.choose k : ℝ)) * ((n : ℝ) + 2) := by ring
          _ = (((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * ((n : ℝ) + 2) := by rw [habs1]
          _ = (((n : ℝ) + 2) * ((n + 1).choose (k + 1) : ℝ)) * ((k : ℝ) + 1) := by ring
          _ = ((n + 2).choose (k + 2) : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) := by rw [habs2]
      rw [hmid]
      field_simp [hk1, hk2]
    calc ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) •
            (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ *
            ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
        = ((n.choose k : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) *
            (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹) *
            ((p : ℝ) ^ k * (p : ℝ) ^ 2) * (1 - (p : ℝ)) ^ (n - k) := by
              simp only [smul_eq_mul]; ring
      _ = (p : ℝ) ^ (k + 2) * (1 - (p : ℝ)) ^ (n + 2 - (k + 2)) *
            ((n + 2).choose (k + 2) : ℝ) := by
              rw [hstep, ← pow_add, Nat.add_sub_add_right]
              ring
  rw [Finset.sum_congr rfl hterm]
  have hbinom := add_pow (p : ℝ) (1 - (p : ℝ)) (n + 2)
  rw [show ((p : ℝ) + (1 - (p : ℝ))) ^ (n + 2) = 1 by ring_nf,
    Finset.sum_range_succ', Finset.sum_range_succ'] at hbinom
  simp only [zero_add, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl, pow_zero, pow_one,
    one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    Nat.cast_add, Nat.cast_ofNat, mul_one, show n + 2 - 1 = n + 1 by omega] at hbinom
  linarith

/-- Exact second-order inverse rising-factorial moment identity for any random variable $X$ with
law `Bin(n, p)` ($p > 0$). -/
theorem integral_inv_add_one_mul_add_two_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) :
    ∫ ω, (((X ω : ℝ) + 1) * ((X ω : ℝ) + 2))⁻¹ ∂P =
      (1 - (1 - (p : ℝ)) ^ (n + 2) - ((n : ℝ) + 2) * (p : ℝ) * (1 - (p : ℝ)) ^ (n + 1)) /
        ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hcomp := hX.integral_comp
    (integrable_binomial (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)).aestronglyMeasurable
  change ∫ ω, (((X ω : ℝ) + 1) * ((X ω : ℝ) + 2))⁻¹ ∂P =
    ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) at hcomp
  rw [hcomp, integral_inv_add_one_mul_add_two_binomial n hp]

/-- Upper bound for the second-order inverse rising-factorial moment of `Bin(n, p)`: for every
$n \in \mathbb{N}$ and $p \in (0, 1]$,
$\int ((k + 1)(k + 2))^{-1} \, \mathrm{d}\mathrm{Bin}(n, p)(k) \le
(p^2 (n + 1)(n + 2))^{-1}$. -/
theorem integral_inv_add_one_mul_add_two_binomial_le (n : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) ≤
      ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
  rw [integral_inv_add_one_mul_add_two_binomial n hp, ← one_div]
  have hq : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hnum : 1 - (1 - (p : ℝ)) ^ (n + 2) -
      ((n : ℝ) + 2) * (p : ℝ) * (1 - (p : ℝ)) ^ (n + 1) ≤ 1 := by
    have h1 : 0 ≤ (1 - (p : ℝ)) ^ (n + 2) := pow_nonneg hq _
    have h2 : 0 ≤ ((n : ℝ) + 2) * (p : ℝ) * (1 - (p : ℝ)) ^ (n + 1) := by positivity
    linarith
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Upper bound for the second-order inverse rising-factorial moment of any random variable $X$
with law `Bin(n, p)` ($p > 0$). -/
theorem integral_inv_add_one_mul_add_two_le_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) :
    ∫ ω, (((X ω : ℝ) + 1) * ((X ω : ℝ) + 2))⁻¹ ∂P ≤
      ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
  have hcomp := hX.integral_comp
    (integrable_binomial (fun k : ℕ ↦ (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹)).aestronglyMeasurable
  change ∫ ω, (((X ω : ℝ) + 1) * ((X ω : ℝ) + 2))⁻¹ ∂P =
    ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) at hcomp
  rw [hcomp]
  exact integral_inv_add_one_mul_add_two_binomial_le n hp

end RisingFactorialMoment

/-! ### 2. Second inverse moment upper bounds -/

section SecondInverseMoment

private lemma inv_add_one_sq_le_two_mul_inv_add_one_mul_add_two (k : ℕ) :
    (((k : ℝ) + 1) ^ 2)⁻¹ ≤ 2 * (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
  simp only [inv_eq_one_div, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Sharper second inverse moment upper bound for `Bin(n, p)`: for every $n \in \mathbb{N}$ and
$p \in (0, 1]$,
$\int (k + 1)^{-2} \, \mathrm{d}\mathrm{Bin}(n, p)(k) \le 2 / (p^2 (n + 1)(n + 2))$. -/
theorem integral_inv_add_one_sq_binomial_le_two_div (n : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) ≤
      2 / ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hmono : ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) ≤
      ∫ k : ℕ, 2 * (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) :=
    integral_mono (integrable_binomial _) ((integrable_binomial _).const_mul 2)
      inv_add_one_sq_le_two_mul_inv_add_one_mul_add_two
  rw [integral_const_mul] at hmono
  calc ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p)
      ≤ 2 * ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) := hmono
    _ ≤ 2 * ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ :=
        mul_le_mul_of_nonneg_left (integral_inv_add_one_mul_add_two_binomial_le n hp) zero_le_two
    _ = 2 / ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := (div_eq_mul_inv _ _).symm

/-- Second inverse moment upper bound for `Bin(n, p)`: for every $n \ge 1$ and $p \in (0, 1]$,
$\int (k + 1)^{-2} \, \mathrm{d}\mathrm{Bin}(n, p)(k) \le 2 / (p^2 n^2)$. -/
theorem integral_inv_add_one_sq_binomial_le (n : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (hn : 1 ≤ n) :
    ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) ≤ 2 / ((p : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden_le : (p : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤
      (p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
    have hpoly : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by nlinarith
    have := mul_le_mul_of_nonneg_left hpoly (sq_nonneg (p : ℝ))
    linarith
  exact (integral_inv_add_one_sq_binomial_le_two_div n hp).trans
    (div_le_div_of_nonneg_left zero_le_two (by positivity) hden_le)

/-- Sharper second inverse moment upper bound for any random variable $X$ with law `Bin(n, p)`:
for every $n \in \mathbb{N}$ and $p \in (0, 1]$,
$\int (X(\omega) + 1)^{-2} \, \mathrm{d}P(\omega) \le 2 / (p^2 (n + 1)(n + 2))$. -/
theorem integral_inv_add_one_sq_le_two_div_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) :
    ∫ ω, (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P ≤
      2 / ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
  have hcomp := hX.integral_comp
    (integrable_binomial (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹)).aestronglyMeasurable
  change ∫ ω, (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P = ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) at hcomp
  rw [hcomp]
  exact integral_inv_add_one_sq_binomial_le_two_div n hp

/-- Second inverse moment upper bound for any random variable $X$ with law `Bin(n, p)`:
for every $n \ge 1$ and $p \in (0, 1]$,
$\int (X(\omega) + 1)^{-2} \, \mathrm{d}P(\omega) \le 2 / (p^2 n^2)$. -/
theorem integral_inv_add_one_sq_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) (hp : 0 < (p : ℝ)) (hn : 1 ≤ n) :
    ∫ ω, (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P ≤ 2 / ((p : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
  have hcomp := hX.integral_comp
    (integrable_binomial (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹)).aestronglyMeasurable
  change ∫ ω, (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P = ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) at hcomp
  rw [hcomp]
  exact integral_inv_add_one_sq_binomial_le n hp hn

end SecondInverseMoment

/-! ### 3. Weighted decomposition for $k (k + 1)^{-2}$ -/

section WeightedInverseSquare

/-- Decomposition of $\mathbb{E}[K (K + 1)^{-2}]$ under `Bin(n, p)` for all $n \in \mathbb{N}$
and $p \in [0, 1]$:
$\int k (k + 1)^{-2} \, \mathrm{d}\mathrm{Bin}(n, p)(k) =
\int (k + 1)^{-1} \, \mathrm{d}\mathrm{Bin}(n, p)(k) -
\int (k + 1)^{-2} \, \mathrm{d}\mathrm{Bin}(n, p)(k)$. -/
theorem integral_mul_inv_add_one_sq_binomial (n : ℕ) (p : unitInterval) :
    ∫ k : ℕ, (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) =
      ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂Bin(n, p) -
        ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) := by
  have hpt : ∀ k : ℕ, (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ =
      ((k : ℝ) + 1)⁻¹ - (((k : ℝ) + 1) ^ 2)⁻¹ := fun k ↦ by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring
  simp_rw [hpt]
  exact integral_sub (integrable_binomial _) (integrable_binomial _)

/-- Decomposition of $\mathbb{E}[X (X + 1)^{-2}]$ for any random variable $X$ with law
`Bin(n, p)` ($n \in \mathbb{N}$, $p \in [0, 1]$). -/
theorem integral_mul_inv_add_one_sq_of_hasLaw_binomial {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℕ} {n : ℕ} {p : unitInterval}
    (hX : HasLaw X Bin(n, p) P) :
    ∫ ω, (X ω : ℝ) * (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P =
      ∫ ω, ((X ω : ℝ) + 1)⁻¹ ∂P - ∫ ω, (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P := by
  have h1 := hX.integral_comp
    (integrable_binomial (fun k : ℕ ↦ (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹)).aestronglyMeasurable
  have h2 := hX.integral_comp
    (integrable_binomial (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹)).aestronglyMeasurable
  have h3 := hX.integral_comp
    (integrable_binomial (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹)).aestronglyMeasurable
  change ∫ ω, (X ω : ℝ) * (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P =
    ∫ k : ℕ, (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) at h1
  change ∫ ω, ((X ω : ℝ) + 1)⁻¹ ∂P = ∫ k : ℕ, ((k : ℝ) + 1)⁻¹ ∂Bin(n, p) at h2
  change ∫ ω, (((X ω : ℝ) + 1) ^ 2)⁻¹ ∂P = ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) at h3
  rw [h1, h2, h3]
  exact integral_mul_inv_add_one_sq_binomial n p

/-- Closed-form identity for $\mathbb{E}[K (K + 1)^{-2}]$ under `Bin(n, p)` ($p > 0$):
$\int k (k + 1)^{-2} \, \mathrm{d}\mathrm{Bin}(n, p)(k) =
(1 - (1 - p)^{n + 1}) / (p(n + 1)) - \int (k + 1)^{-2} \, \mathrm{d}\mathrm{Bin}(n, p)(k)$. -/
theorem integral_mul_inv_add_one_sq_binomial_eq (n : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∫ k : ℕ, (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) =
      (1 - (1 - (p : ℝ)) ^ (n + 1)) / ((p : ℝ) * ((n : ℝ) + 1)) -
        ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) := by
  rw [integral_mul_inv_add_one_sq_binomial n p, integral_inv_add_one_binomial n hp]

/-- Upper bound $\int k (k + 1)^{-2} \, \mathrm{d}\mathrm{Bin}(n, p)(k) \le (p(n + 1))^{-1}$ for
every $n \in \mathbb{N}$ and $p \in (0, 1]$. -/
theorem integral_mul_inv_add_one_sq_binomial_le (n : ℕ) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ∫ k : ℕ, (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) ≤ ((p : ℝ) * ((n : ℝ) + 1))⁻¹ := by
  rw [integral_mul_inv_add_one_sq_binomial_eq n hp]
  have h1 : (1 - (1 - (p : ℝ)) ^ (n + 1)) / ((p : ℝ) * ((n : ℝ) + 1)) ≤
      ((p : ℝ) * ((n : ℝ) + 1))⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (pow_nonneg (sub_nonneg.mpr p.2.2) _)) (by positivity)
  have h2 : 0 ≤ ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) :=
    integral_nonneg fun k ↦ by positivity
  linarith

end WeightedInverseSquare

/-! ### 4. Non-vacuity witness -/

section NonVacuityWitness

/-- Concrete `[Nontrivial]` witness for the second-order binomial inverse moments on
`Bin(2, 1/2)`:
$\mathbb{E}[((K + 1)(K + 2))^{-1}] = 11 / 48 < 1 / 3$,
$\mathbb{E}[(K + 1)^{-2}] = 29 / 72 < 2 / 3 < 2$, and
$\mathbb{E}[K (K + 1)^{-2}] = 13 / 72$. -/
theorem exists_nontrivial_inv_add_one_sq_binomial_witness :
    ∃ (n : ℕ) (p : unitInterval), 1 ≤ n ∧ 0 < (p : ℝ) ∧
      ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) = 11 / 48 ∧
      ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(n, p) <
        ((p : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ ∧
      ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) = 29 / 72 ∧
      ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) < 2 / ((p : ℝ) ^ 2 * (n : ℝ) ^ 2) ∧
      ∫ k : ℕ, (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(n, p) = 13 / 72 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhp : 0 < (half : ℝ) := by norm_num [half]
  have hrf : ∫ k : ℕ, (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ ∂Bin(2, half) = 11 / 48 := by
    rw [integral_inv_add_one_mul_add_two_binomial 2 hhp]
    norm_num [half]
  have hsq : ∫ k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(2, half) = 29 / 72 := by
    rw [integral_binomial, ← Nat.range_succ_eq_Iic]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul]
    norm_num [half, Nat.choose]
  have hmul : ∫ k : ℕ, (k : ℝ) * (((k : ℝ) + 1) ^ 2)⁻¹ ∂Bin(2, half) = 13 / 72 := by
    rw [integral_mul_inv_add_one_sq_binomial_eq 2 hhp, hsq]
    norm_num [half]
  refine ⟨2, half, by decide, hhp, hrf, ?_, hsq, ?_, hmul⟩
  · rw [hrf]; norm_num [half]
  · rw [hsq]; norm_num [half]

end NonVacuityWitness

end ProbabilityTheory
