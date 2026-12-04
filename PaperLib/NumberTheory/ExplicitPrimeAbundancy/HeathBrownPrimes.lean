module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalAsymptotic

/-!
# Heath-Brown's Short-Interval Prime Asymptotic Theorem and Consequences

This module proves D. R. Heath-Brown's / M. N. Huxley's short-interval prime asymptotic theorem
for every exponent $\theta \in (7 / 12, 1]$ unconditionally under standard Lean axioms, proves
base-case
witnesses and hypothesis-sharpness counterexamples at the boundary exponents $\theta \ge 1$ and
$\theta \le 0$, and derives the unconditional consequences under standard Lean axioms for
short-interval prime
counts, Chebyshev $\vartheta$ differences, prime-product lower bounds, and eventual prime
existence.

## Main declarations

- Base-case (under standard Lean axioms) witnesses and sharpness counterexamples:
  - `Nat.isShortIntervalPrimeAsymptotic_of_one_le`
  - `Nat.abs_theta_two_mul_sub_theta_sub_le`
  - `Nat.exists_prime_gt_and_le_two_mul_eventually`
  - `Nat.not_forall_nonneg_isShortIntervalPrimeAsymptotic`
  - `Nat.not_isShortIntervalPrimeAsymptotic_neg_one`
- Main short-interval prime asymptotic theorem (under standard Lean axioms):
  - `Nat.heathBrownShortIntervalPrimeAsymptotic`
- Unconditional consequences under standard Lean axioms:
  - `Nat.isShortIntervalPrimeAsymptotic_of_seven_twelfths_lt`
  - `Nat.isShortIntervalPrimeAsymptotic_of_lt`
  - `Nat.eventually_abs_card_primes_shortInterval_sub_le`
  - `Nat.tendsto_card_primes_shortInterval_div`
  - `Nat.tendsto_card_primes_half_shortInterval_div_log_half`
  - `Nat.tendsto_card_primes_half_shortInterval_div`
  - `Nat.abs_sum_log_primes_shortInterval_sub_le`
  - `Nat.abs_theta_add_sub_theta_sub_le`
  - `Nat.abs_log_prod_primes_shortInterval_sub_le`
  - `Nat.exp_one_sub_mul_le_prod_primes_shortInterval`
  - `Nat.tendsto_sum_log_primes_half_shortInterval_div`
  - `Nat.eventually_exp_one_sub_mul_le_prod_primes_half`
  - `Nat.exists_prime_shortInterval`
  - `Nat.exists_prime_gt_and_le_add_rpow`
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

section StandardAxiomsWitnesses

/-- Unconditional base case under standard Lean axioms for exponents $\theta \ge 1$:
`Nat.IsShortIntervalPrimeAsymptotic` holds for every $\theta \ge 1$ by monotonicity from the
full-interval case $\theta = 1$. -/
theorem isShortIntervalPrimeAsymptotic_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) :
    IsShortIntervalPrimeAsymptotic θ :=
  isShortIntervalPrimeAsymptotic_one.mono hθ

/-- Unconditional (under standard Lean axioms) dyadic Chebyshev $\vartheta$ asymptotic: for every
$\varepsilon > 0$,
there exists $X_0 \ge 2$ such that for all $x \ge X_0$,
$\lvert \vartheta(2 x) - \vartheta(x) - x \rvert \le \varepsilon x$. -/
theorem abs_theta_two_mul_sub_theta_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |Chebyshev.theta (2 * x) - Chebyshev.theta x - x| ≤ ε * x := by
  obtain ⟨X₀, hX₀, hbound⟩ :=
    abs_sum_log_primes_shortInterval_sub_le_of_isShortInterval
      isShortIntervalPrimeAsymptotic_one hε
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  have hx_nn : 0 ≤ x := by linarith
  have hsum := hbound x hx x (Real.rpow_one x).le le_rfl
  rw [sum_log_primes_Ioc_floor_eq_theta_sub x hx_nn, ← two_mul] at hsum
  exact hsum

/-- Unconditional (under standard Lean axioms) eventual dyadic prime existence: there exists $X_0
  \ge
2$ such that for
all $x \ge X_0$, there exists a prime $p \in \mathbb{N}$ satisfying $x < p \le 2 x$. -/
theorem exists_prime_gt_and_le_two_mul_eventually :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x := by
  obtain ⟨X₀, hX₀, hbound⟩ := isShortIntervalPrimeAsymptotic_one (1 / 2) (by norm_num)
  refine ⟨X₀, hX₀, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hX₀.trans hx
  have hx_pos : 0 < x := by linarith
  have hquot_pos : 0 < x / Real.log x := _root_.div_pos hx_pos (Real.log_pos (by linarith))
  have hb := (abs_sub_le_iff.mp (hbound x hx x (Real.rpow_one x).le le_rfl)).2
  have hcard_pos : 0 < (((Ioc ⌊x⌋₊ ⌊x + x⌋₊).filter Nat.Prime).card : ℝ) := by linarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hcard_pos)
  obtain ⟨hp_prime, hxp, hpxx⟩ := (mem_primes_Ioc_floor_iff hx_pos.le hx_pos.le).mp hp
  exact ⟨p, hp_prime, hxp, by linarith⟩

/-- Hypothesis-sharpness counterexample under standard Lean axioms: the exponent lower bound $7 /
12 < \theta$ in
`Nat.HeathBrownShortIntervalPrimeAsymptotic` cannot be weakened to $0 \le \theta$, since
`Nat.IsShortIntervalPrimeAsymptotic` fails at $\theta = 0$. -/
theorem not_forall_nonneg_isShortIntervalPrimeAsymptotic :
    ¬ ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → IsShortIntervalPrimeAsymptotic θ :=
  fun h ↦ not_isShortIntervalPrimeAsymptotic_zero (h 0 le_rfl zero_le_one)

/-- Hypothesis-sharpness counterexample under standard Lean axioms at a strictly negative
exponent:
`Nat.IsShortIntervalPrimeAsymptotic` fails at $\theta = -1$. -/
theorem not_isShortIntervalPrimeAsymptotic_neg_one :
    ¬ IsShortIntervalPrimeAsymptotic (-1) :=
  not_isShortIntervalPrimeAsymptotic_of_nonpos (by norm_num)

end StandardAxiomsWitnesses

/-! ### Main Short-Interval Prime Asymptotic Theorem -/

section MainTheorem

/-- **Heath-Brown's short-interval prime asymptotic theorem** (Huxley 1972 / Heath-Brown 1988,
*J. Reine Angew. Math.* 389, 22–63): for every real exponent $\theta \in (7 / 12, 1]$ and every
$\varepsilon > 0$, there exists $X_0 \ge 2$ such that for all $x \ge X_0$ and all
$y \in [x^\theta, x]$,
$\bigl\lvert \#\{p \in (\lfloor x \rfloor_+, \lfloor x + y \rfloor_+] : p \text{ prime}\} -
\frac{y}{\log x} \bigr\rvert \le \varepsilon \frac{y}{\log x}$. -/
theorem heathBrownShortIntervalPrimeAsymptotic : HeathBrownShortIntervalPrimeAsymptotic :=
  heathBrownShortIntervalPrimeAsymptotic_aux

end MainTheorem

/-! ### Unconditional Standard Corollaries -/

section UnconditionalCorollaries

/-- Unconditional short-interval prime asymptotic for every exponent $\theta \in (7 / 12, 1]$. -/
theorem isShortIntervalPrimeAsymptotic_of_seven_twelfths_lt {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    IsShortIntervalPrimeAsymptotic θ :=
  isShortIntervalPrimeAsymptotic_of_heathBrown heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le

/-- Unconditional short-interval prime asymptotic for every exponent $\theta > 7 / 12$, removing
the upper restriction $\theta \le 1$ by combining Heath-Brown's theorem on $(7 / 12, 1]$ with
monotonicity from $\theta = 1$. -/
theorem isShortIntervalPrimeAsymptotic_of_lt {θ : ℝ} (hθ_gt : 7 / 12 < θ) :
    IsShortIntervalPrimeAsymptotic θ := by
  rcases le_or_gt θ 1 with hθ_le | hθ_gt1
  · exact isShortIntervalPrimeAsymptotic_of_seven_twelfths_lt hθ_gt hθ_le
  · exact isShortIntervalPrimeAsymptotic_one.mono hθ_gt1.le

/-- Unconditional uniform short-interval prime count approximation along any real interval-length
function $\Delta : \mathbb{R} \to \mathbb{R}$ satisfying $c x^\theta \le \Delta(x) \le x$
eventually for $\theta \in (7 / 12, 1]$ and $c > 0$. -/
theorem eventually_abs_card_primes_shortInterval_sub_le {θ c ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) (hε : 0 < ε) {Δ : ℝ → ℝ}
    (hΔ_lo : ∀ᶠ x : ℝ in atTop, c * x ^ θ ≤ Δ x) (hΔ_hi : ∀ᶠ x : ℝ in atTop, Δ x ≤ x) :
    ∀ᶠ x : ℝ in atTop,
      |(((Ioc ⌊x⌋₊ ⌊x + Δ x⌋₊).filter Nat.Prime).card : ℝ) - Δ x / Real.log x| ≤
        ε * (Δ x / Real.log x) :=
  eventually_abs_card_primes_shortInterval_sub_le_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hc hε hΔ_lo hΔ_hi

/-- Unconditional asymptotic prime-count ratio along any real interval-length function $\Delta(x)$
satisfying $c x^\theta \le \Delta(x) \le x$ eventually for $\theta \in (7 / 12, 1]$ and $c > 0$:
$\frac{\#\{p \in (\lfloor x \rfloor_+, \lfloor x + \Delta(x) \rfloor_+] : p \text{ prime}\}}
{\Delta(x) / \log x} \to 1$ as $x \to \infty$. -/
theorem tendsto_card_primes_shortInterval_div {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℝ → ℝ}
    (hΔ_lo : ∀ᶠ x : ℝ in atTop, c * x ^ θ ≤ Δ x) (hΔ_hi : ∀ᶠ x : ℝ in atTop, Δ x ≤ x) :
    Tendsto
      (fun x : ℝ ↦ (((Ioc ⌊x⌋₊ ⌊x + Δ x⌋₊).filter Nat.Prime).card : ℝ) / (Δ x / Real.log x))
      atTop (𝓝 1) :=
  tendsto_card_primes_shortInterval_div_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hc hΔ_lo hΔ_hi

/-- Unconditional half-point short-interval prime count ratio with denominator
$\Delta(k) / \log(k / 2)$ for any sequence $\Delta : \mathbb{N} \to \mathbb{R}$ satisfying
$c k^\theta \le \Delta(k) \le k / 2$ eventually for $\theta \in (7 / 12, 1]$ and $c > 0$. -/
theorem tendsto_card_primes_half_shortInterval_div_log_half {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    Tendsto
      (fun k : ℕ ↦
        (((Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime).card : ℝ) /
          (Δ k / Real.log ((k : ℝ) / 2)))
      atTop (𝓝 1) :=
  tendsto_card_primes_half_shortInterval_div_log_half_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hc hΔ_lo hΔ_hi

/-- Unconditional half-point short-interval prime count ratio with denominator
$\Delta(k) / \log k$ for any sequence $\Delta : \mathbb{N} \to \mathbb{R}$ satisfying
$c k^\theta \le \Delta(k) \le k / 2$ eventually for $\theta \in (7 / 12, 1]$ and $c > 0$. -/
theorem tendsto_card_primes_half_shortInterval_div {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    Tendsto
      (fun k : ℕ ↦
        (((Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime).card : ℝ) /
          (Δ k / Real.log (k : ℝ)))
      atTop (𝓝 1) :=
  tendsto_card_primes_half_shortInterval_div_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hc hΔ_lo hΔ_hi

/-- Unconditional uniform short-interval Chebyshev prime-logarithm sum asymptotic for
$\theta \in (7 / 12, 1]$ and $\varepsilon > 0$. -/
theorem abs_sum_log_primes_shortInterval_sub_le {θ ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |(∑ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - y| ≤ ε * y :=
  abs_sum_log_primes_shortInterval_sub_le_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hε

/-- Unconditional uniform short-interval difference asymptotic for `Chebyshev.theta`: for every
$\theta \in (7 / 12, 1]$ and $\varepsilon > 0$, there exists $X_0 \ge 2$ such that for all
$x \ge X_0$ and all $y \in [x^\theta, x]$,
$\lvert \vartheta(x + y) - \vartheta(x) - y \rvert \le \varepsilon y$. -/
theorem abs_theta_add_sub_theta_sub_le {θ ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |Chebyshev.theta (x + y) - Chebyshev.theta x - y| ≤ ε * y :=
  abs_theta_add_sub_theta_sub_le_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hε

/-- Unconditional uniform short-interval prime-product logarithm asymptotic for
$\theta \in (7 / 12, 1]$ and $\varepsilon > 0$. -/
theorem abs_log_prod_primes_shortInterval_sub_le {θ ε : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      |Real.log ((∏ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, p : ℕ) : ℝ) - y| ≤ ε * y :=
  abs_log_prod_primes_shortInterval_sub_le_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hε

/-- Unconditional exponential lower bound on the product of primes in short intervals: for every
$\theta \in (7 / 12, 1]$ and $\eta > 0$, there exists $X_0 \ge 2$ such that for all $x \ge X_0$ and
all $y \in [x^\theta, x]$, the prime product over $(\lfloor x \rfloor_+, \lfloor x + y \rfloor_+]$
is at least $\exp((1 - \eta) y)$. -/
theorem exp_one_sub_mul_le_prod_primes_shortInterval {θ η : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hη : 0 < η) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      Real.exp ((1 - η) * y) ≤
        ((∏ p ∈ (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime, p : ℕ) : ℝ) :=
  exp_one_sub_mul_le_prod_primes_shortInterval_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hη

/-- Unconditional half-point short-interval Chebyshev $\vartheta$ ratio asymptotic for any sequence
$\Delta : \mathbb{N} \to \mathbb{R}$ satisfying $c k^\theta \le \Delta(k) \le k / 2$ eventually for
$\theta \in (7 / 12, 1]$ and $c > 0$. -/
theorem tendsto_sum_log_primes_half_shortInterval_div {θ c : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    Tendsto
      (fun k : ℕ ↦
        (∑ p ∈ (Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime, Real.log (p : ℝ)) /
          Δ k)
      atTop (𝓝 1) :=
  tendsto_sum_log_primes_half_shortInterval_div_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hc hΔ_lo hΔ_hi

/-- Unconditional half-point exponential prime-product lower bound for $\theta \in (7 / 12, 1]$,
$c > 0$, $\eta > 0$, and any sequence $\Delta : \mathbb{N} \to \mathbb{R}$ satisfying
$c k^\theta \le \Delta(k) \le k / 2$ eventually. -/
theorem eventually_exp_one_sub_mul_le_prod_primes_half {θ c η : ℝ} (hθ_gt : 7 / 12 < θ)
    (hθ_le : θ ≤ 1) (hc : 0 < c) (hη : 0 < η) {Δ : ℕ → ℝ}
    (hΔ_lo : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ^ θ ≤ Δ k)
    (hΔ_hi : ∀ᶠ k : ℕ in atTop, Δ k ≤ (k : ℝ) / 2) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp ((1 - η) * Δ k) ≤
        ((∏ p ∈ (Ioc ⌊(k : ℝ) / 2⌋₊ ⌊(k : ℝ) / 2 + Δ k⌋₊).filter Nat.Prime, p : ℕ) : ℝ) :=
  eventually_exp_one_sub_mul_le_prod_primes_half_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le hc hη hΔ_lo hΔ_hi

/-- Unconditional eventual existence of primes in short intervals $(x, x + y]$ for
$y \in [x^\theta, x]$ and $\theta \in (7 / 12, 1]$. -/
theorem exists_prime_shortInterval {θ : ℝ} (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ y : ℝ, x ^ θ ≤ y → y ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + y :=
  exists_prime_shortInterval_of_heathBrown heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le

/-- Unconditional eventual existence of primes in $(x, x + x^\theta]$ for
$\theta \in (7 / 12, 1]$. -/
theorem exists_prime_gt_and_le_add_rpow {θ : ℝ} (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∃ p : ℕ, Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + x ^ θ :=
  exists_prime_gt_and_le_add_rpow_of_heathBrown
    heathBrownShortIntervalPrimeAsymptotic hθ_gt hθ_le

end UnconditionalCorollaries

end Nat
