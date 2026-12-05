module

public import PaperLib.Data.Int.KPell
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Balancing, Cobalancing, Lucas-Balancing, Lucas-Cobalancing, and Pell Numbers

This module develops the arithmetic theory of standard Pell numbers (`PaperLib.Nat.pellNumber`),
balancing and cobalancing Diophantine predicates (`PaperLib.Nat.IsBalancingWith`,
`PaperLib.Nat.IsBalancing`, `PaperLib.Nat.IsCobalancingWith`, `PaperLib.Nat.IsCobalancing`), the
canonical balancing, Lucas-balancing, cobalancing, and Lucas-cobalancing sequences
(`PaperLib.Nat.balancingNumber`, `PaperLib.Nat.lucasBalancingNumber`,
`PaperLib.Nat.cobalancingNumber`, `PaperLib.Nat.lucasCobalancingNumber`), the associated balancer
and cobalancer sequences (`PaperLib.Nat.balancer`, `PaperLib.Nat.cobalancer`), their complete
Diophantine classifications and `Nat.nth` enumerations, their Binet formulas over $\mathbb{R}$,
their Pell-number correspondences, and the associated $\mathrm{SL}_2(\mathbb{Z})$ step-matrix power
identities (`PaperLib.Nat.balancingStepMatrix`, `PaperLib.Nat.cobalancingStepMatrix`).

## Main declarations

- **Standard Pell numbers**:
  `PaperLib.Nat.pellNumber`, `PaperLib.Nat.pellNumber_def`, `PaperLib.Nat.pellNumber_pos`,
  `PaperLib.Nat.pellNumber_lt_pellNumber_succ`, `PaperLib.Nat.pellNumber_strictMono`,
  `PaperLib.Nat.even_pellNumber_two_mul`, `PaperLib.Nat.odd_pellNumber_two_mul_add_one`,
  `PaperLib.Nat.intCast_pellNumber_eq_kPellStdSeq`, `PaperLib.Nat.pellNumber_binet`.
- **Balancing and cobalancing predicates**:
  `PaperLib.Nat.IsBalancingWith`, `PaperLib.Nat.isBalancingWith_iff_mul`,
  `PaperLib.Nat.isBalancingWith_iff_sq`, `PaperLib.Nat.IsBalancingWith.eq_real_formula`,
  `PaperLib.Nat.IsBalancing`, `PaperLib.Nat.isBalancing_iff_exists_isBalancingWith`,
  `PaperLib.Nat.isBalancing_iff_exists_pos_isBalancingWith`, `PaperLib.Nat.isBalancing_zero`,
  `PaperLib.Nat.isBalancing_one`, `PaperLib.Nat.isBalancing_six`,
  `PaperLib.Nat.not_isBalancing_two`, `PaperLib.Nat.IsCobalancingWith`,
  `PaperLib.Nat.isCobalancingWith_iff_sq`, `PaperLib.Nat.IsCobalancingWith.eq_real_formula`,
  `PaperLib.Nat.IsCobalancing`, `PaperLib.Nat.isCobalancing_iff_exists_isCobalancingWith`,
  `PaperLib.Nat.isCobalancing_iff_exists_pos_isCobalancingWith`, `PaperLib.Nat.isCobalancing_zero`,
  `PaperLib.Nat.isCobalancing_two`, `PaperLib.Nat.not_isCobalancing_one`.
- **Canonical sequences, recurrences, and cross-identities**:
  `PaperLib.Nat.balancingPair`, `PaperLib.Nat.balancingNumber`,
  `PaperLib.Nat.lucasBalancingNumber`, `PaperLib.Nat.cobalancingPair`,
  `PaperLib.Nat.cobalancingNumber`, `PaperLib.Nat.lucasCobalancingNumber`,
  `PaperLib.Nat.balancer`, `PaperLib.Nat.cobalancer`,
  `PaperLib.Nat.eight_mul_balancingNumber_sq_add_one`,
  `PaperLib.Nat.eight_mul_cobalancingNumber_sq_add`,
  `PaperLib.Nat.balancer_eq_cobalancingNumber`, `PaperLib.Nat.cobalancer_succ_eq_balancingNumber`,
  `PaperLib.Nat.isBalancingWith_balancingNumber_cobalancingNumber`,
  `PaperLib.Nat.isCobalancingWith_cobalancingNumber_balancingNumber`.
- **Diophantine characterizations, Binet formulas, Pell correspondences, and step matrices**:
  `PaperLib.Nat.isBalancing_iff_exists_balancingNumber`, `PaperLib.Nat.balancingNumber_eq_nth`,
  `PaperLib.Nat.isCobalancing_iff_exists_cobalancingNumber`,
  `PaperLib.Nat.cobalancingNumber_eq_nth`, `PaperLib.Nat.balancingNumber_binet`,
  `PaperLib.Nat.lucasBalancingNumber_binet`, `PaperLib.Nat.cobalancingNumber_binet`,
  `PaperLib.Nat.lucasCobalancingNumber_binet`, `PaperLib.Nat.two_mul_balancingNumber_eq_pellNumber`,
  `PaperLib.Nat.two_mul_cobalancingNumber_add_one_eq_pellNumber`,
  `PaperLib.Nat.lucasBalancingNumber_eq_pellNumber_add`,
  `PaperLib.Nat.lucasCobalancingNumber_eq_pellNumber_add`,
  `PaperLib.Nat.balancingStepMatrix`, `PaperLib.Nat.balancingStepMatrix_pow`,
  `PaperLib.Nat.balancingStepSL_zpow`, `PaperLib.Nat.cobalancingStepMatrix`,
  `PaperLib.Nat.cobalancingStepMatrix_pow`, `PaperLib.Nat.cobalancingStepSL_zpow`.
-/

public section

namespace PaperLib.Nat

/-! ### Standard Pell Numbers -/

section PellNumber

/-- The standard Pell sequence $P_n$ on $\mathbb{N}$, defined by $P_0 = 0$, $P_1 = 1$, and
$P_{n+2} = 2 P_{n+1} + P_n$. -/
@[expose]
def pellNumber : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pellNumber (n + 1) + pellNumber n

/-- Definitional unfolding of `PaperLib.Nat.pellNumber`. -/
theorem pellNumber_def (n : ℕ) :
    pellNumber n = match n with
      | 0 => 0
      | 1 => 1
      | k + 2 => 2 * pellNumber (k + 1) + pellNumber k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =] theorem pellNumber_zero : pellNumber 0 = 0 := rfl

@[simp, grind =] theorem pellNumber_one : pellNumber 1 = 1 := rfl

@[simp, grind =]
theorem pellNumber_add_two (n : ℕ) :
    pellNumber (n + 2) = 2 * pellNumber (n + 1) + pellNumber n := rfl

/-- The second standard Pell number $P_2 = 2$. -/
@[grind =] theorem pellNumber_two : pellNumber 2 = 2 := rfl

/-- The third standard Pell number $P_3 = 5$. -/
@[grind =] theorem pellNumber_three : pellNumber 3 = 5 := rfl

/-- Every standard Pell number with positive index is strictly positive. -/
theorem pellNumber_pos {n : ℕ} (hn : 0 < n) : 0 < pellNumber n := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pellNumber_add_two]
      have := ih (Nat.succ_pos m)
      omega

/-- The standard Pell sequence increases strictly at every step: $P_n < P_{n+1}$. -/
theorem pellNumber_lt_pellNumber_succ (n : ℕ) : pellNumber n < pellNumber (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pellNumber_add_two]
    have := pellNumber_pos (Nat.succ_pos k)
    omega

/-- The standard Pell sequence is strictly increasing on $\mathbb{N}$. -/
theorem pellNumber_strictMono : StrictMono pellNumber :=
  strictMono_nat_of_lt_succ pellNumber_lt_pellNumber_succ

/-- Even-indexed standard Pell numbers $P_{2n}$ are even. -/
theorem even_pellNumber_two_mul (n : ℕ) : Even (pellNumber (2 * n)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pellNumber_add_two]
    exact (even_two_mul _).add ih

/-- Odd-indexed standard Pell numbers $P_{2n+1}$ are odd. -/
theorem odd_pellNumber_two_mul_add_one (n : ℕ) : Odd (pellNumber (2 * n + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pellNumber_add_two]
    exact (even_two_mul _).add_odd ih

/-- Exact bridge identifying `PaperLib.Nat.pellNumber` with the canonical $2$-generalized Pell
sequence `Int.kPellStdSeq 2` on $\mathbb{N}$. -/
theorem intCast_pellNumber_eq_kPellStdSeq (n : ℕ) :
    (pellNumber n : ℤ) = Int.kPellStdSeq 2 n := by
  have h2 : Int.IsKPellSequence 2 (Int.kPellStdSeq 2) := Int.isKPellSequence_kPellStdSeq 2
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [pellNumber_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        ih (k + 1) (by omega), ih k (by omega)]
      have hrec := h2.apply_of_two_le (n := ((k + 2 : ℕ) : ℤ)) (by omega)
      have hIcc : Finset.Icc 2 2 = {2} := by decide
      rw [hIcc, Finset.sum_singleton] at hrec
      have h1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
      have h0 : ((k + 2 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = (k : ℤ) := by omega
      rw [h1, h0] at hrec
      linarith

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma alpha_sq : (1 + Real.sqrt 2) ^ 2 = 2 * (1 + Real.sqrt 2) + 1 := by
  nlinarith [sqrt_two_sq]

private lemma beta_sq : (1 - Real.sqrt 2) ^ 2 = 2 * (1 - Real.sqrt 2) + 1 := by
  nlinarith [sqrt_two_sq]

/-- Binet's closed-form formula for the standard Pell numbers:
$P_n = \frac{(1 + \sqrt{2})^n - (1 - \sqrt{2})^n}{2\sqrt{2}}$ for every $n \in \mathbb{N}$. -/
theorem pellNumber_binet (n : ℕ) :
    (pellNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ n - (1 - Real.sqrt 2) ^ n) / (2 * Real.sqrt 2) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      simp only [pellNumber_one, Nat.cast_one, pow_one]
      field_simp [hs]
      ring
    | k + 2 =>
      rw [pellNumber_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        ih (k + 1) (by omega), ih k (by omega)]
      have ha : (1 + Real.sqrt 2) ^ (k + 2) =
          2 * (1 + Real.sqrt 2) ^ (k + 1) + (1 + Real.sqrt 2) ^ k := by
        calc
          (1 + Real.sqrt 2) ^ (k + 2) = (1 + Real.sqrt 2) ^ k * (1 + Real.sqrt 2) ^ 2 := by ring
          _ = (1 + Real.sqrt 2) ^ k * (2 * (1 + Real.sqrt 2) + 1) := by rw [alpha_sq]
          _ = 2 * (1 + Real.sqrt 2) ^ (k + 1) + (1 + Real.sqrt 2) ^ k := by ring
      have hb : (1 - Real.sqrt 2) ^ (k + 2) =
          2 * (1 - Real.sqrt 2) ^ (k + 1) + (1 - Real.sqrt 2) ^ k := by
        calc
          (1 - Real.sqrt 2) ^ (k + 2) = (1 - Real.sqrt 2) ^ k * (1 - Real.sqrt 2) ^ 2 := by ring
          _ = (1 - Real.sqrt 2) ^ k * (2 * (1 - Real.sqrt 2) + 1) := by rw [beta_sq]
          _ = 2 * (1 - Real.sqrt 2) ^ (k + 1) + (1 - Real.sqrt 2) ^ k := by ring
      rw [ha, hb]
      ring

end PellNumber

/-! ### Balancing and Cobalancing Diophantine Predicates -/

section Predicates

private lemma two_mul_sum_Ico_one (n : ℕ) :
    2 * ∑ i ∈ Finset.Ico 1 n, i = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma two_mul_sum_Icc_one (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring

private lemma two_mul_sum_Icc_shift (n r : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 r, (n + j) = 2 * n * r + r * (r + 1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_add,
    two_mul_sum_Icc_one]
  simp only [Nat.add_sub_cancel]
  ring

/-- A natural number $n$ is a *balancing number with balancer $r$* if
$\sum_{i=1}^{n-1} i = \sum_{j=1}^{r} (n + j)$. -/
@[expose]
def IsBalancingWith (n r : ℕ) : Prop :=
  ∑ i ∈ Finset.Ico 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j)

/-- Definitional equality unfolding `PaperLib.Nat.IsBalancingWith`. -/
theorem isBalancingWith_def (n r : ℕ) :
    IsBalancingWith n r = (∑ i ∈ Finset.Ico 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j)) := rfl

@[simp, grind =]
theorem isBalancingWith_iff (n r : ℕ) :
    IsBalancingWith n r ↔ ∑ i ∈ Finset.Ico 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j) := Iff.rfl

/-- Multiplicative algebraic characterization of `PaperLib.Nat.IsBalancingWith`:
$n$ balances with balancer $r$ if and only if $n(n - 1) = 2nr + r(r + 1)$. -/
theorem isBalancingWith_iff_mul (n r : ℕ) :
    IsBalancingWith n r ↔ n * (n - 1) = 2 * n * r + r * (r + 1) := by
  rw [isBalancingWith_iff, ← two_mul_sum_Ico_one n, ← two_mul_sum_Icc_shift n r]
  exact (mul_right_inj' (by decide : (2 : ℕ) ≠ 0)).symm

/-- Quadratic Pell-type characterization of `PaperLib.Nat.IsBalancingWith`:
$n$ balances with balancer $r$ if and only if $(2r + 2n + 1)^2 = 8n^2 + 1$. -/
theorem isBalancingWith_iff_sq (n r : ℕ) :
    IsBalancingWith n r ↔ (2 * r + 2 * n + 1) ^ 2 = 8 * n ^ 2 + 1 := by
  rw [isBalancingWith_iff_mul]
  cases n with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, zero_pow (by decide : 2 ≠ 0), mul_zero]
    constructor <;>
    · intro h
      have hr : r = 0 := by nlinarith
      subst hr
      rfl
  | succ m =>
    simp only [Nat.add_sub_cancel]
    constructor <;> intro h <;> nlinarith

/-- Explicit real-radical formula expressing the balancer $r$ in terms of $n$:
$r = \frac{-2n - 1 + \sqrt{8n^2 + 1}}{2}$. -/
theorem IsBalancingWith.eq_real_formula {n r : ℕ} (h : IsBalancingWith n r) :
    (r : ℝ) = (-2 * (n : ℝ) - 1 + Real.sqrt (8 * (n : ℝ) ^ 2 + 1)) / 2 := by
  have hsq : ((2 * r + 2 * n + 1 : ℕ) : ℝ) ^ 2 = 8 * (n : ℝ) ^ 2 + 1 := by
    exact_mod_cast (isBalancingWith_iff_sq n r).mp h
  have hsqrt : Real.sqrt (8 * (n : ℝ) ^ 2 + 1) = (2 * r + 2 * n + 1 : ℕ) := by
    rw [← hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsqrt]; push_cast; ring

/-- A natural number $n$ is a *balancing number* if $8n^2 + 1$ is a perfect square. -/
@[expose]
def IsBalancing (n : ℕ) : Prop := IsSquare (8 * n ^ 2 + 1)

/-- Definitional equality unfolding `PaperLib.Nat.IsBalancing`. -/
theorem isBalancing_def (n : ℕ) : IsBalancing n = IsSquare (8 * n ^ 2 + 1) := rfl

@[simp, grind =]
theorem isBalancing_iff (n : ℕ) : IsBalancing n ↔ IsSquare (8 * n ^ 2 + 1) := Iff.rfl

/-- A natural number $n$ is a balancing number if and only if there exists a balancer $r \in
\mathbb{N}$ such that `PaperLib.Nat.IsBalancingWith n r`. -/
theorem isBalancing_iff_exists_isBalancingWith (n : ℕ) :
    IsBalancing n ↔ ∃ r : ℕ, IsBalancingWith n r := by
  rw [isBalancing_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hsq : k ^ 2 = 8 * n ^ 2 + 1 := by nlinarith
    have hodd : k % 2 = 1 := by
      have h1 : k ^ 2 % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
      · have : k ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
        omega
      · exact h0
    have hge : 2 * n + 1 ≤ k := by
      by_contra hlt; push Not at hlt
      have : k ≤ 2 * n := by omega
      nlinarith
    refine ⟨(k - (2 * n + 1)) / 2, (isBalancingWith_iff_sq n _).mpr ?_⟩
    have h2 : 2 * ((k - (2 * n + 1)) / 2) + 2 * n + 1 = k := by omega
    rw [h2, hsq]
  · rintro ⟨r, hr⟩
    refine ⟨2 * r + 2 * n + 1, ?_⟩
    rw [← sq]
    exact ((isBalancingWith_iff_sq n r).mp hr).symm

/-- For every $n \ge 2$, $n$ is a balancing number if and only if there exists a strictly positive
balancer $r > 0$ with `PaperLib.Nat.IsBalancingWith n r`. -/
theorem isBalancing_iff_exists_pos_isBalancingWith {n : ℕ} (hn : 2 ≤ n) :
    IsBalancing n ↔ ∃ r : ℕ, 0 < r ∧ IsBalancingWith n r := by
  rw [isBalancing_iff_exists_isBalancingWith]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, hr⟩
    by_contra h0; push Not at h0
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero h0
    subst hr0
    have hsq := (isBalancingWith_iff_sq n 0).mp hr
    nlinarith
  · rintro ⟨r, -, hr⟩; exact ⟨r, hr⟩

/-- $0$ is a balancing number (with trivial balancer $0$). -/
theorem isBalancing_zero : IsBalancing 0 := ⟨1, by norm_num⟩

/-- $1$ is a balancing number (with trivial balancer $0$). -/
theorem isBalancing_one : IsBalancing 1 := ⟨3, by norm_num⟩

/-- $6$ is a balancing number (with balancer $2$: $1 + 2 + 3 + 4 + 5 = 7 + 8$). -/
theorem isBalancing_six : IsBalancing 6 := ⟨17, by norm_num⟩

/-- $2$ is not a balancing number ($8 \cdot 2^2 + 1 = 33$ is not a perfect square). -/
theorem not_isBalancing_two : ¬ IsBalancing 2 := by
  rintro ⟨k, hk⟩
  have hsq : k * k = 33 := by omega
  have : k < 6 := by nlinarith
  have : 5 < k := by nlinarith
  omega

/-- A natural number $n$ is a *cobalancing number with cobalancer $r$* if
$\sum_{i=1}^{n} i = \sum_{j=1}^{r} (n + j)$. -/
@[expose]
def IsCobalancingWith (n r : ℕ) : Prop :=
  ∑ i ∈ Finset.Icc 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j)

/-- Definitional equality unfolding `PaperLib.Nat.IsCobalancingWith`. -/
theorem isCobalancingWith_def (n r : ℕ) :
    IsCobalancingWith n r = (∑ i ∈ Finset.Icc 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j)) := rfl

@[simp, grind =]
theorem isCobalancingWith_iff (n r : ℕ) :
    IsCobalancingWith n r ↔ ∑ i ∈ Finset.Icc 1 n, i = ∑ j ∈ Finset.Icc 1 r, (n + j) := Iff.rfl

/-- Quadratic Pell-type characterization of `PaperLib.Nat.IsCobalancingWith`:
$n$ cobalances with cobalancer $r$ if and only if $(2r + 2n + 1)^2 = 8n^2 + 8n + 1$. -/
theorem isCobalancingWith_iff_sq (n r : ℕ) :
    IsCobalancingWith n r ↔ (2 * r + 2 * n + 1) ^ 2 = 8 * n ^ 2 + 8 * n + 1 := by
  rw [isCobalancingWith_iff, ← mul_right_inj' (by decide : (2 : ℕ) ≠ 0),
    two_mul_sum_Icc_one, two_mul_sum_Icc_shift]
  constructor <;> intro h <;> nlinarith

/-- Explicit real-radical formula expressing the cobalancer $r$ in terms of $n$:
$r = \frac{-2n - 1 + \sqrt{8n^2 + 8n + 1}}{2}$. -/
theorem IsCobalancingWith.eq_real_formula {n r : ℕ} (h : IsCobalancingWith n r) :
    (r : ℝ) = (-2 * (n : ℝ) - 1 + Real.sqrt (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 1)) / 2 := by
  have hsq : ((2 * r + 2 * n + 1 : ℕ) : ℝ) ^ 2 = 8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 1 := by
    exact_mod_cast (isCobalancingWith_iff_sq n r).mp h
  have hsqrt : Real.sqrt (8 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 1) = (2 * r + 2 * n + 1 : ℕ) := by
    rw [← hsq, Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hsqrt]; push_cast; ring

/-- A natural number $n$ is a *cobalancing number* if $8n^2 + 8n + 1$ is a perfect square. -/
@[expose]
def IsCobalancing (n : ℕ) : Prop := IsSquare (8 * n ^ 2 + 8 * n + 1)

/-- Definitional equality unfolding `PaperLib.Nat.IsCobalancing`. -/
theorem isCobalancing_def (n : ℕ) : IsCobalancing n = IsSquare (8 * n ^ 2 + 8 * n + 1) := rfl

@[simp, grind =]
theorem isCobalancing_iff (n : ℕ) : IsCobalancing n ↔ IsSquare (8 * n ^ 2 + 8 * n + 1) := Iff.rfl

/-- A natural number $n$ is a cobalancing number if and only if there exists a cobalancer
$r \in \mathbb{N}$ such that `PaperLib.Nat.IsCobalancingWith n r`. -/
theorem isCobalancing_iff_exists_isCobalancingWith (n : ℕ) :
    IsCobalancing n ↔ ∃ r : ℕ, IsCobalancingWith n r := by
  rw [isCobalancing_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hsq : k ^ 2 = 8 * n ^ 2 + 8 * n + 1 := by nlinarith
    have hodd : k % 2 = 1 := by
      have h1 : k ^ 2 % 2 = 1 := by omega
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
      · have : k ^ 2 % 2 = 0 := by rw [sq, Nat.mul_mod, h0]
        omega
      · exact h0
    have hge : 2 * n + 1 ≤ k := by
      by_contra hlt; push Not at hlt
      have : k ≤ 2 * n := by omega
      nlinarith
    refine ⟨(k - (2 * n + 1)) / 2, (isCobalancingWith_iff_sq n _).mpr ?_⟩
    have h2 : 2 * ((k - (2 * n + 1)) / 2) + 2 * n + 1 = k := by omega
    rw [h2, hsq]
  · rintro ⟨r, hr⟩
    refine ⟨2 * r + 2 * n + 1, ?_⟩
    rw [← sq]
    exact ((isCobalancingWith_iff_sq n r).mp hr).symm

/-- For every $n \ge 1$, $n$ is a cobalancing number if and only if there exists a strictly
positive cobalancer $r > 0$ with `PaperLib.Nat.IsCobalancingWith n r`. -/
theorem isCobalancing_iff_exists_pos_isCobalancingWith {n : ℕ} (hn : 1 ≤ n) :
    IsCobalancing n ↔ ∃ r : ℕ, 0 < r ∧ IsCobalancingWith n r := by
  rw [isCobalancing_iff_exists_isCobalancingWith]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, ?_, hr⟩
    by_contra h0; push Not at h0
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero h0
    subst hr0
    have hsq := (isCobalancingWith_iff_sq n 0).mp hr
    nlinarith
  · rintro ⟨r, -, hr⟩; exact ⟨r, hr⟩

/-- $0$ is a cobalancing number (with trivial cobalancer $0$). -/
theorem isCobalancing_zero : IsCobalancing 0 := ⟨1, by norm_num⟩

/-- $2$ is a cobalancing number (with cobalancer $1$: $1 + 2 = 3$). -/
theorem isCobalancing_two : IsCobalancing 2 := ⟨7, by norm_num⟩

/-- $1$ is not a cobalancing number ($8 \cdot 1^2 + 8 \cdot 1 + 1 = 17$ is not a perfect square). -/
theorem not_isCobalancing_one : ¬ IsCobalancing 1 := by
  rintro ⟨k, hk⟩
  have hsq : k * k = 17 := by omega
  have : k < 5 := by nlinarith
  have : 4 < k := by nlinarith
  omega

end Predicates

/-! ### Canonical Balancing, Lucas-Balancing, Cobalancing, and Lucas-Cobalancing Sequences -/

section Sequences

/-- Addition-only pair recurrence generating $(B_n, C_n)$ via
$(B_0, C_0) = (0, 1)$ and $(B_{n+1}, C_{n+1}) = (3 B_n + C_n, 8 B_n + 3 C_n)$. -/
@[expose]
def balancingPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := balancingPair n
    (3 * p.1 + p.2, 8 * p.1 + 3 * p.2)

/-- Definitional recurrence for `PaperLib.Nat.balancingPair`. -/
theorem balancingPair_def (n : ℕ) :
    balancingPair n = match n with
      | 0 => (0, 1)
      | k + 1 =>
        let p := balancingPair k
        (3 * p.1 + p.2, 8 * p.1 + 3 * p.2) := by
  cases n <;> rfl

/-- The $n$-th balancing number $B_n$ ($B_0 = 0, B_1 = 1, B_2 = 6, B_3 = 35, \dots$). -/
@[expose]
def balancingNumber (n : ℕ) : ℕ := (balancingPair n).1

/-- Definitional equality unfolding `PaperLib.Nat.balancingNumber`. -/
theorem balancingNumber_def (n : ℕ) : balancingNumber n = (balancingPair n).1 := rfl

/-- The $n$-th Lucas-balancing number $C_n$ ($C_0 = 1, C_1 = 3, C_2 = 17, C_3 = 99, \dots$). -/
@[expose]
def lucasBalancingNumber (n : ℕ) : ℕ := (balancingPair n).2

/-- Definitional equality unfolding `PaperLib.Nat.lucasBalancingNumber`. -/
theorem lucasBalancingNumber_def (n : ℕ) : lucasBalancingNumber n = (balancingPair n).2 := rfl

/-- Addition-only pair recurrence generating $(b_n, c_n)$ via $(b_0, c_0) = (0, 1)$,
$(b_1, c_1) = (0, 1)$, and $(b_{n+2}, c_{n+2}) = (3 b_{n+1} + c_{n+1} + 1,
8 b_{n+1} + 3 c_{n+1} + 4)$. -/
@[expose]
def cobalancingPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | 1 => (0, 1)
  | n + 2 =>
    let p := cobalancingPair (n + 1)
    (3 * p.1 + p.2 + 1, 8 * p.1 + 3 * p.2 + 4)

/-- Definitional recurrence for `PaperLib.Nat.cobalancingPair`. -/
theorem cobalancingPair_def (n : ℕ) :
    cobalancingPair n = match n with
      | 0 => (0, 1)
      | 1 => (0, 1)
      | k + 2 =>
        let p := cobalancingPair (k + 1)
        (3 * p.1 + p.2 + 1, 8 * p.1 + 3 * p.2 + 4) := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- The $n$-th cobalancing number $b_n$ ($b_0 = 0, b_1 = 0, b_2 = 2, b_3 = 14, b_4 = 84, \dots$). -/
@[expose]
def cobalancingNumber (n : ℕ) : ℕ := (cobalancingPair n).1

/-- Definitional equality unfolding `PaperLib.Nat.cobalancingNumber`. -/
theorem cobalancingNumber_def (n : ℕ) : cobalancingNumber n = (cobalancingPair n).1 := rfl

/-- The $n$-th Lucas-cobalancing number $c_n$ ($c_0 = 1, c_1 = 1, c_2 = 7, c_3 = 41, \dots$). -/
@[expose]
def lucasCobalancingNumber (n : ℕ) : ℕ := (cobalancingPair n).2

/-- Definitional equality unfolding `PaperLib.Nat.lucasCobalancingNumber`. -/
theorem lucasCobalancingNumber_def (n : ℕ) : lucasCobalancingNumber n = (cobalancingPair n).2 :=
  rfl

/-- The $n$-th balancer $R_n := \lfloor (C_n - (2 B_n + 1)) / 2 \rfloor$ associated to $B_n$. -/
@[expose]
def balancer (n : ℕ) : ℕ :=
  (lucasBalancingNumber n - (2 * balancingNumber n + 1)) / 2

/-- Definitional equality unfolding `PaperLib.Nat.balancer`. -/
theorem balancer_def (n : ℕ) :
    balancer n = (lucasBalancingNumber n - (2 * balancingNumber n + 1)) / 2 := rfl

/-- The $n$-th cobalancer $r_n := \lfloor (c_n - (2 b_n + 1)) / 2 \rfloor$ associated to $b_n$. -/
@[expose]
def cobalancer (n : ℕ) : ℕ :=
  (lucasCobalancingNumber n - (2 * cobalancingNumber n + 1)) / 2

/-- Definitional equality unfolding `PaperLib.Nat.cobalancer`. -/
theorem cobalancer_def (n : ℕ) :
    cobalancer n = (lucasCobalancingNumber n - (2 * cobalancingNumber n + 1)) / 2 := rfl

@[simp, grind =] theorem balancingNumber_zero : balancingNumber 0 = 0 := rfl

@[simp, grind =] theorem balancingNumber_one : balancingNumber 1 = 1 := rfl

@[simp, grind =] theorem balancingNumber_two : balancingNumber 2 = 6 := rfl

/-- First-order coupled step $B_{n+1} = 3 B_n + C_n$. -/
theorem balancingNumber_succ (n : ℕ) :
    balancingNumber (n + 1) = 3 * balancingNumber n + lucasBalancingNumber n := rfl

@[simp, grind =] theorem lucasBalancingNumber_zero : lucasBalancingNumber 0 = 1 := rfl

@[simp, grind =] theorem lucasBalancingNumber_one : lucasBalancingNumber 1 = 3 := rfl

@[simp, grind =] theorem lucasBalancingNumber_two : lucasBalancingNumber 2 = 17 := rfl

/-- First-order coupled step $C_{n+1} = 8 B_n + 3 C_n$. -/
theorem lucasBalancingNumber_succ (n : ℕ) :
    lucasBalancingNumber (n + 1) = 8 * balancingNumber n + 3 * lucasBalancingNumber n := rfl

/-- Addition form of the second-order balancing recurrence: $B_{n+2} + B_n = 6 B_{n+1}$. -/
theorem balancingNumber_add_two_add (n : ℕ) :
    balancingNumber (n + 2) + balancingNumber n = 6 * balancingNumber (n + 1) := by
  simp only [balancingNumber_succ, lucasBalancingNumber_succ]; ring

/-- Second-order balancing recurrence over $\mathbb{N}$: $B_{n+2} = 6 B_{n+1} - B_n$. -/
theorem balancingNumber_add_two (n : ℕ) :
    balancingNumber (n + 2) = 6 * balancingNumber (n + 1) - balancingNumber n := by
  have := balancingNumber_add_two_add n; omega

/-- Second-order balancing recurrence over $\mathbb{Z}$: $B_{n+2} = 6 B_{n+1} - B_n$. -/
theorem intCast_balancingNumber_add_two (n : ℕ) :
    (balancingNumber (n + 2) : ℤ) =
      6 * (balancingNumber (n + 1) : ℤ) - (balancingNumber n : ℤ) := by
  have h : (balancingNumber (n + 2) + balancingNumber n : ℤ) =
      6 * (balancingNumber (n + 1) : ℤ) := by exact_mod_cast balancingNumber_add_two_add n
  linarith

/-- Addition form of the second-order Lucas-balancing recurrence:
$C_{n+2} + C_n = 6 C_{n+1}$. -/
theorem lucasBalancingNumber_add_two_add (n : ℕ) :
    lucasBalancingNumber (n + 2) + lucasBalancingNumber n = 6 * lucasBalancingNumber (n + 1) := by
  simp only [balancingNumber_succ, lucasBalancingNumber_succ]; ring

/-- Second-order Lucas-balancing recurrence over $\mathbb{N}$:
$C_{n+2} = 6 C_{n+1} - C_n$. -/
theorem lucasBalancingNumber_add_two (n : ℕ) :
    lucasBalancingNumber (n + 2) = 6 * lucasBalancingNumber (n + 1) - lucasBalancingNumber n := by
  have := lucasBalancingNumber_add_two_add n; omega

/-- Second-order Lucas-balancing recurrence over $\mathbb{Z}$:
$C_{n+2} = 6 C_{n+1} - C_n$. -/
theorem intCast_lucasBalancingNumber_add_two (n : ℕ) :
    (lucasBalancingNumber (n + 2) : ℤ) =
      6 * (lucasBalancingNumber (n + 1) : ℤ) - (lucasBalancingNumber n : ℤ) := by
  have h : (lucasBalancingNumber (n + 2) + lucasBalancingNumber n : ℤ) =
      6 * (lucasBalancingNumber (n + 1) : ℤ) := by
    exact_mod_cast lucasBalancingNumber_add_two_add n
  linarith

@[simp, grind =] theorem cobalancingNumber_zero : cobalancingNumber 0 = 0 := rfl

@[simp, grind =] theorem cobalancingNumber_one : cobalancingNumber 1 = 0 := rfl

@[simp, grind =] theorem cobalancingNumber_two : cobalancingNumber 2 = 2 := rfl

@[simp, grind =] theorem cobalancingNumber_three : cobalancingNumber 3 = 14 := rfl

/-- First-order coupled step $b_{n+2} = 3 b_{n+1} + c_{n+1} + 1$. -/
theorem cobalancingNumber_add_two_step (n : ℕ) :
    cobalancingNumber (n + 2) =
      3 * cobalancingNumber (n + 1) + lucasCobalancingNumber (n + 1) + 1 := rfl

@[simp, grind =] theorem lucasCobalancingNumber_zero : lucasCobalancingNumber 0 = 1 := rfl

@[simp, grind =] theorem lucasCobalancingNumber_one : lucasCobalancingNumber 1 = 1 := rfl

@[simp, grind =] theorem lucasCobalancingNumber_two : lucasCobalancingNumber 2 = 7 := rfl

@[simp, grind =] theorem lucasCobalancingNumber_three : lucasCobalancingNumber 3 = 41 := rfl

/-- First-order coupled step $c_{n+2} = 8 b_{n+1} + 3 c_{n+1} + 4$. -/
theorem lucasCobalancingNumber_add_two_step (n : ℕ) :
    lucasCobalancingNumber (n + 2) =
      8 * cobalancingNumber (n + 1) + 3 * lucasCobalancingNumber (n + 1) + 4 := rfl

/-- Addition form of the second-order cobalancing recurrence:
$b_{n+2} + b_n = 6 b_{n+1} + 2$ for all $n \in \mathbb{N}$. -/
theorem cobalancingNumber_add_two_add (n : ℕ) :
    cobalancingNumber (n + 2) + cobalancingNumber n = 6 * cobalancingNumber (n + 1) + 2 := by
  cases n with
  | zero => decide
  | succ k => simp only [cobalancingNumber_add_two_step, lucasCobalancingNumber_add_two_step]; ring

/-- Second-order cobalancing recurrence over $\mathbb{N}$:
$b_{n+2} = 6 b_{n+1} + 2 - b_n$ for all $n \in \mathbb{N}$. -/
theorem cobalancingNumber_add_two (n : ℕ) :
    cobalancingNumber (n + 2) = 6 * cobalancingNumber (n + 1) + 2 - cobalancingNumber n := by
  have := cobalancingNumber_add_two_add n; omega

/-- Second-order cobalancing recurrence over $\mathbb{Z}$:
$b_{n+2} = 6 b_{n+1} - b_n + 2$ for all $n \in \mathbb{N}$. -/
theorem intCast_cobalancingNumber_add_two (n : ℕ) :
    (cobalancingNumber (n + 2) : ℤ) =
      6 * (cobalancingNumber (n + 1) : ℤ) - (cobalancingNumber n : ℤ) + 2 := by
  have h : (cobalancingNumber (n + 2) + cobalancingNumber n : ℤ) =
      6 * (cobalancingNumber (n + 1) : ℤ) + 2 := by
    exact_mod_cast cobalancingNumber_add_two_add n
  linarith

/-- Addition form of the second-order Lucas-cobalancing recurrence:
$c_{n+2} + c_n = 6 c_{n+1}$ for all $n \ge 1$. -/
theorem lucasCobalancingNumber_add_two_add {n : ℕ} (hn : 1 ≤ n) :
    lucasCobalancingNumber (n + 2) + lucasCobalancingNumber n =
      6 * lucasCobalancingNumber (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [cobalancingNumber_add_two_step, lucasCobalancingNumber_add_two_step]; ring

/-- Second-order Lucas-cobalancing recurrence over $\mathbb{N}$:
$c_{n+2} = 6 c_{n+1} - c_n$ for all $n \ge 1$. -/
theorem lucasCobalancingNumber_add_two {n : ℕ} (hn : 1 ≤ n) :
    lucasCobalancingNumber (n + 2) =
      6 * lucasCobalancingNumber (n + 1) - lucasCobalancingNumber n := by
  have := lucasCobalancingNumber_add_two_add hn; omega

/-- Second-order Lucas-cobalancing recurrence over $\mathbb{Z}$:
$c_{n+2} = 6 c_{n+1} - c_n$ for all $n \ge 1$. -/
theorem intCast_lucasCobalancingNumber_add_two {n : ℕ} (hn : 1 ≤ n) :
    (lucasCobalancingNumber (n + 2) : ℤ) =
      6 * (lucasCobalancingNumber (n + 1) : ℤ) - (lucasCobalancingNumber n : ℤ) := by
  have h : (lucasCobalancingNumber (n + 2) + lucasCobalancingNumber n : ℤ) =
      6 * (lucasCobalancingNumber (n + 1) : ℤ) := by
    exact_mod_cast lucasCobalancingNumber_add_two_add hn
  linarith

/-- Every Lucas-balancing number is strictly positive. -/
theorem lucasBalancingNumber_pos (n : ℕ) : 0 < lucasBalancingNumber n := by
  induction n with
  | zero => simp
  | succ k ih => rw [lucasBalancingNumber_succ]; omega

/-- Every Lucas-cobalancing number is strictly positive. -/
theorem lucasCobalancingNumber_pos (n : ℕ) : 0 < lucasCobalancingNumber n := by
  cases n with
  | zero => simp
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih => rw [lucasCobalancingNumber_add_two_step]; omega

/-- The balancing sequence is strictly increasing on $\mathbb{N}$. -/
theorem balancingNumber_strictMono : StrictMono balancingNumber := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [balancingNumber_succ]
  have := lucasBalancingNumber_pos n; omega

/-- The Lucas-balancing sequence is strictly increasing on $\mathbb{N}$. -/
theorem lucasBalancingNumber_strictMono : StrictMono lucasBalancingNumber := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [lucasBalancingNumber_succ]
  have := lucasBalancingNumber_pos n; omega

/-- The cobalancing sequence is strictly increasing on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem cobalancingNumber_strictMonoOn :
    StrictMonoOn cobalancingNumber {n : ℕ | 1 ≤ n} := by
  have hshift : StrictMono fun k ↦ cobalancingNumber (k + 1) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [cobalancingNumber_add_two_step]; omega
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  exact hshift (by omega)

/-- The Lucas-cobalancing sequence is strictly increasing on $\{n \in \mathbb{N} \mid 1 \le n\}$. -/
theorem lucasCobalancingNumber_strictMonoOn :
    StrictMonoOn lucasCobalancingNumber {n : ℕ | 1 ≤ n} := by
  have hshift : StrictMono fun k ↦ lucasCobalancingNumber (k + 1) := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [lucasCobalancingNumber_add_two_step]; omega
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hb1 : 1 ≤ b := hb
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  exact hshift (by omega)

/-- Pell quadratic identity $8 B_n^2 + 1 = C_n^2$ for every $n \in \mathbb{N}$. -/
theorem eight_mul_balancingNumber_sq_add_one (n : ℕ) :
    8 * balancingNumber n ^ 2 + 1 = lucasBalancingNumber n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [balancingNumber_succ, lucasBalancingNumber_succ]; nlinarith

/-- Square-root formula $C_n = \sqrt{8 B_n^2 + 1}$ over $\mathbb{R}$. -/
theorem lucasBalancingNumber_eq_sqrt (n : ℕ) :
    (lucasBalancingNumber n : ℝ) = Real.sqrt (8 * (balancingNumber n : ℝ) ^ 2 + 1) := by
  have h : 8 * (balancingNumber n : ℝ) ^ 2 + 1 = (lucasBalancingNumber n : ℝ) ^ 2 := by
    exact_mod_cast eight_mul_balancingNumber_sq_add_one n
  rw [h, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Pell-type quadratic identity $8 b_n^2 + 8 b_n + 1 = c_n^2$ for every $n \in \mathbb{N}$. -/
theorem eight_mul_cobalancingNumber_sq_add (n : ℕ) :
    8 * cobalancingNumber n ^ 2 + 8 * cobalancingNumber n + 1 =
      lucasCobalancingNumber n ^ 2 := by
  cases n with
  | zero => simp
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih =>
      rw [cobalancingNumber_add_two_step, lucasCobalancingNumber_add_two_step]
      nlinarith

/-- Square-root formula $c_n = \sqrt{8 b_n^2 + 8 b_n + 1}$ over $\mathbb{R}$. -/
theorem lucasCobalancingNumber_eq_sqrt (n : ℕ) :
    (lucasCobalancingNumber n : ℝ) =
      Real.sqrt (8 * (cobalancingNumber n : ℝ) ^ 2 + 8 * (cobalancingNumber n : ℝ) + 1) := by
  have h : 8 * (cobalancingNumber n : ℝ) ^ 2 + 8 * (cobalancingNumber n : ℝ) + 1 =
      (lucasCobalancingNumber n : ℝ) ^ 2 := by
    exact_mod_cast eight_mul_cobalancingNumber_sq_add n
  rw [h, Real.sqrt_sq (Nat.cast_nonneg _)]

private lemma balancing_cobalancing_cross_aux (k : ℕ) :
    (2 * cobalancingNumber (k + 1) + 1 + 2 * balancingNumber (k + 1) =
        lucasBalancingNumber (k + 1)) ∧
    (lucasCobalancingNumber (k + 1) + lucasBalancingNumber (k + 1) =
        4 * balancingNumber (k + 1)) := by
  induction k with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨ih1, ih2⟩
    rw [show m + 1 + 1 = m + 2 from rfl,
      balancingNumber_succ (m + 1), lucasBalancingNumber_succ (m + 1),
      cobalancingNumber_add_two_step m, lucasCobalancingNumber_add_two_step m]
    constructor <;> omega

/-- Addition form of the balancing-cobalancing identity:
$2 b_n + 1 + 2 B_n = C_n$ for every $n \ge 1$. -/
theorem two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber {n : ℕ} (hn : 1 ≤ n) :
    2 * cobalancingNumber n + 1 + 2 * balancingNumber n = lucasBalancingNumber n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (balancing_cobalancing_cross_aux k).1

/-- Subtraction form of the balancing-cobalancing identity:
$2 b_n + 1 = C_n - 2 B_n$ for every $n \ge 1$. -/
theorem two_mul_cobalancingNumber_add_one {n : ℕ} (hn : 1 ≤ n) :
    2 * cobalancingNumber n + 1 = lucasBalancingNumber n - 2 * balancingNumber n := by
  have := two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber hn; omega

/-- Lucas-cobalancing and Lucas-balancing sum identity:
$c_n + C_n = 4 B_n$ for every $n \ge 1$. -/
theorem lucasCobalancingNumber_add_lucasBalancingNumber {n : ℕ} (hn : 1 ≤ n) :
    lucasCobalancingNumber n + lucasBalancingNumber n = 4 * balancingNumber n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (balancing_cobalancing_cross_aux k).2

/-- Expressing $2 B_n$ in terms of cobalancing and Lucas-cobalancing numbers:
$2 B_n = 2 b_n + 1 + c_n$ for every $n \ge 1$. -/
theorem two_mul_balancingNumber_eq_cobalancing {n : ℕ} (hn : 1 ≤ n) :
    2 * balancingNumber n = 2 * cobalancingNumber n + 1 + lucasCobalancingNumber n := by
  have := two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber hn
  have := lucasCobalancingNumber_add_lucasBalancingNumber hn
  omega

/-- Shifted relation $2 B_n + 2 b_{n+1} + 1 = c_{n+1}$ for all $n \in \mathbb{N}$. -/
theorem two_mul_balancingNumber_add_two_mul_cobalancingNumber_succ_add_one (n : ℕ) :
    2 * balancingNumber n + 2 * cobalancingNumber (n + 1) + 1 =
      lucasCobalancingNumber (n + 1) := by
  cases n with
  | zero => decide
  | succ k =>
    have := two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber (show 1 ≤ k + 1 by omega)
    have := lucasCobalancingNumber_add_lucasBalancingNumber (show 1 ≤ k + 1 by omega)
    rw [show k + 1 + 1 = k + 2 from rfl, cobalancingNumber_add_two_step k,
      lucasCobalancingNumber_add_two_step k]
    omega

/-- The $n$-th balancer equals the $n$-th cobalancing number: $R_n = b_n$ for all $n \in
\mathbb{N}$. -/
theorem balancer_eq_cobalancingNumber (n : ℕ) : balancer n = cobalancingNumber n := by
  rw [balancer_def]
  cases n with
  | zero => decide
  | succ k =>
    have := two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber (show 1 ≤ k + 1 by omega)
    omega

/-- The $(n + 1)$-th cobalancer equals the $n$-th balancing number: $r_{n+1} = B_n$ for all
$n \in \mathbb{N}$. -/
theorem cobalancer_succ_eq_balancingNumber (n : ℕ) :
    cobalancer (n + 1) = balancingNumber n := by
  rw [cobalancer_def]
  have := two_mul_balancingNumber_add_two_mul_cobalancingNumber_succ_add_one n
  omega

/-- Every balancing number $B_n$ balances with balancer $b_n$. -/
theorem isBalancingWith_balancingNumber_cobalancingNumber (n : ℕ) :
    IsBalancingWith (balancingNumber n) (cobalancingNumber n) := by
  rw [isBalancingWith_iff_sq]
  cases n with
  | zero => decide
  | succ k =>
    have := two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber (show 1 ≤ k + 1 by omega)
    have h2 := eight_mul_balancingNumber_sq_add_one (k + 1)
    rw [show 2 * cobalancingNumber (k + 1) + 2 * balancingNumber (k + 1) + 1 =
      lucasBalancingNumber (k + 1) by omega, h2]

/-- Every cobalancing number $b_n$ ($n \ge 1$) cobalances with cobalancer $B_{n-1}$. -/
theorem isCobalancingWith_cobalancingNumber_balancingNumber {n : ℕ} (hn : 1 ≤ n) :
    IsCobalancingWith (cobalancingNumber n) (balancingNumber (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [isCobalancingWith_iff_sq]
  have := two_mul_balancingNumber_add_two_mul_cobalancingNumber_succ_add_one k
  have h2 := eight_mul_cobalancingNumber_sq_add (k + 1)
  rw [show 2 * balancingNumber k + 2 * cobalancingNumber (k + 1) + 1 =
    lucasCobalancingNumber (k + 1) by omega, h2]

/-- Real-radical formula $b_n = \frac{-2 B_n - 1 + \sqrt{8 B_n^2 + 1}}{2}$ for all
$n \in \mathbb{N}$. -/
theorem cobalancingNumber_eq_real_formula (n : ℕ) :
    (cobalancingNumber n : ℝ) =
      (-2 * (balancingNumber n : ℝ) - 1 + Real.sqrt (8 * (balancingNumber n : ℝ) ^ 2 + 1)) / 2 :=
  (isBalancingWith_balancingNumber_cobalancingNumber n).eq_real_formula

/-- Real-radical formula $B_n = \frac{2 b_n + 1 + \sqrt{8 b_n^2 + 8 b_n + 1}}{2}$ for all
$n \ge 1$. -/
theorem balancingNumber_eq_real_formula {n : ℕ} (hn : 1 ≤ n) :
    (balancingNumber n : ℝ) =
      (2 * (cobalancingNumber n : ℝ) + 1 +
        Real.sqrt (8 * (cobalancingNumber n : ℝ) ^ 2 + 8 * (cobalancingNumber n : ℝ) + 1)) / 2 := by
  rw [← lucasCobalancingNumber_eq_sqrt n]
  have h : (2 * balancingNumber n : ℝ) =
      (2 * cobalancingNumber n + 1 + lucasCobalancingNumber n : ℕ) := by
    exact_mod_cast two_mul_balancingNumber_eq_cobalancing hn
  push_cast at h; linarith

end Sequences

/-! ### Complete Diophantine Classifications and `Nat.nth` Identifications -/

section Classification

private lemma pell_eight_descent {x y : ℕ} (h : 8 * x ^ 2 + 1 = y ^ 2) :
    ∃ n : ℕ, x = balancingNumber n ∧ y = lucasBalancingNumber n := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx
      exact ⟨0, rfl, by simp; nlinarith⟩
    · have hxpos : 1 ≤ x := Nat.pos_of_ne_zero hx
      have hy_gt : 2 * x < y := by nlinarith
      have h3x_ge_y : y ≤ 3 * x := by nlinarith
      have h3y_ge_8x : 8 * x ≤ 3 * y := by nlinarith
      set x' : ℕ := 3 * x - y
      set y' : ℕ := 3 * y - 8 * x
      have hx'_lt : x' < x := by omega
      have hsq' : 8 * x' ^ 2 + 1 = y' ^ 2 := by
        have hx'z : (x' : ℤ) = 3 * (x : ℤ) - (y : ℤ) := by omega
        have hy'z : (y' : ℤ) = 3 * (y : ℤ) - 8 * (x : ℤ) := by omega
        have hz : 8 * (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ 2 := by exact_mod_cast h
        have hz' : 8 * (x' : ℤ) ^ 2 + 1 = (y' : ℤ) ^ 2 := by rw [hx'z, hy'z]; nlinarith
        exact_mod_cast hz'
      obtain ⟨n, hxn, hyn⟩ := ih x' hx'_lt hsq'
      refine ⟨n + 1, ?_, ?_⟩
      · rw [balancingNumber_succ, ← hxn, ← hyn]; omega
      · rw [lucasBalancingNumber_succ, ← hxn, ← hyn]; omega

/-- Complete Diophantine classification of balancing numbers:
a natural number $x$ is a balancing number if and only if $x = B_n$ for some $n \in \mathbb{N}$. -/
theorem isBalancing_iff_exists_balancingNumber (x : ℕ) :
    IsBalancing x ↔ ∃ n : ℕ, x = balancingNumber n := by
  constructor
  · rintro ⟨y, hy⟩
    have hsq : 8 * x ^ 2 + 1 = y ^ 2 := by nlinarith
    obtain ⟨n, hxn, -⟩ := pell_eight_descent hsq
    exact ⟨n, hxn⟩
  · rintro ⟨n, rfl⟩
    refine ⟨lucasBalancingNumber n, ?_⟩
    rw [← sq]
    exact eight_mul_balancingNumber_sq_add_one n

/-- The $n$-th balancing number $B_n$ coincides with `Nat.nth PaperLib.Nat.IsBalancing n` for all
$n \in \mathbb{N}$. -/
theorem balancingNumber_eq_nth (n : ℕ) : balancingNumber n = Nat.nth IsBalancing n := by
  have hinf : (Set.ofPred IsBalancing).Infinite := by
    refine Set.infinite_of_injective_forall_mem balancingNumber_strictMono.injective fun k ↦ ?_
    rw [Set.mem_ofPred_eq, isBalancing_iff_exists_balancingNumber]
    exact ⟨k, rfl⟩
  have hset :
      {k : ℕ | ∀ hf : (Set.ofPred IsBalancing).Finite, k < hf.toFinset.card} = Set.univ := by
    ext k; simp [hinf]
  have hmaps : Set.MapsTo balancingNumber Set.univ (Set.ofPred IsBalancing) := by
    intro k _
    rw [Set.mem_ofPred_eq, isBalancing_iff_exists_balancingNumber]
    exact ⟨k, rfl⟩
  have hsurj : Set.SurjOn balancingNumber Set.univ (Set.ofPred IsBalancing) := by
    intro x hx
    rw [Set.mem_ofPred_eq, isBalancing_iff_exists_balancingNumber] at hx
    rcases hx with ⟨k, rfl⟩
    exact ⟨k, trivial, rfl⟩
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn balancingNumber
    (hset.symm ▸ hsurj) (hset.symm ▸ hmaps)
    (hset.symm ▸ balancingNumber_strictMono.strictMonoOn Set.univ)
  exact heq (by rw [hset]; trivial)

private lemma pell_two_descent {z y : ℕ} (hz1 : 1 ≤ z) (h : 2 * z ^ 2 = y ^ 2 + 1) :
    ∃ n : ℕ, 1 ≤ n ∧ z = 2 * cobalancingNumber n + 1 ∧ y = lucasCobalancingNumber n := by
  induction z using Nat.strong_induction_on generalizing y with
  | ind z ih =>
    by_cases hzeq : z = 1
    · subst hzeq
      have hy : y = 1 := by nlinarith
      exact ⟨1, le_rfl, by simp, by simp [hy]⟩
    · have hz2 : 2 ≤ z := by omega
      have h2y_lt_3z : 2 * y < 3 * z := by nlinarith
      have h4z_le_3y : 4 * z ≤ 3 * y := by nlinarith
      have hy_lt_2z : z < y := by nlinarith
      set z' : ℕ := 3 * z - 2 * y
      set y' : ℕ := 3 * y - 4 * z
      have hz'_pos : 1 ≤ z' := by omega
      have hz'_lt : z' < z := by omega
      have hsq' : 2 * z' ^ 2 = y' ^ 2 + 1 := by
        have hz'z : (z' : ℤ) = 3 * (z : ℤ) - 2 * (y : ℤ) := by omega
        have hy'z : (y' : ℤ) = 3 * (y : ℤ) - 4 * (z : ℤ) := by omega
        have hzz : 2 * (z : ℤ) ^ 2 = (y : ℤ) ^ 2 + 1 := by exact_mod_cast h
        have hzz' : 2 * (z' : ℤ) ^ 2 = (y' : ℤ) ^ 2 + 1 := by rw [hz'z, hy'z]; nlinarith
        exact_mod_cast hzz'
      obtain ⟨n, hn1, hzn, hyn⟩ := ih z' hz'_lt hz'_pos hsq'
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine ⟨k + 2, by omega, ?_, ?_⟩
      · rw [cobalancingNumber_add_two_step]; omega
      · rw [lucasCobalancingNumber_add_two_step]; omega

/-- Complete Diophantine classification of cobalancing numbers:
a natural number $x$ is a cobalancing number if and only if $x = b_n$ for some $n \ge 1$. -/
theorem isCobalancing_iff_exists_cobalancingNumber (x : ℕ) :
    IsCobalancing x ↔ ∃ n : ℕ, 1 ≤ n ∧ x = cobalancingNumber n := by
  constructor
  · rintro ⟨y, hy⟩
    have hsq : 2 * (2 * x + 1) ^ 2 = y ^ 2 + 1 := by nlinarith
    obtain ⟨n, hn1, hzn, -⟩ := pell_two_descent (by omega) hsq
    exact ⟨n, hn1, by omega⟩
  · rintro ⟨n, -, rfl⟩
    refine ⟨lucasCobalancingNumber n, ?_⟩
    rw [← sq]
    exact eight_mul_cobalancingNumber_sq_add n

/-- For every $n \ge 1$, the $n$-th cobalancing number $b_n$ coincides with
`Nat.nth PaperLib.Nat.IsCobalancing (n - 1)`. -/
theorem cobalancingNumber_eq_nth {n : ℕ} (hn : 1 ≤ n) :
    cobalancingNumber n = Nat.nth IsCobalancing (n - 1) := by
  let f : ℕ → ℕ := fun k ↦ cobalancingNumber (k + 1)
  have hf_strict : StrictMono f := fun a b hab ↦
    cobalancingNumber_strictMonoOn (by simp) (by simp) (by omega)
  have hinf : (Set.ofPred IsCobalancing).Infinite := by
    refine Set.infinite_of_injective_forall_mem hf_strict.injective fun k ↦ ?_
    rw [Set.mem_ofPred_eq, isCobalancing_iff_exists_cobalancingNumber]
    exact ⟨k + 1, by omega, rfl⟩
  have hset :
      {k : ℕ | ∀ hf : (Set.ofPred IsCobalancing).Finite, k < hf.toFinset.card} = Set.univ := by
    ext k; simp [hinf]
  have hmaps : Set.MapsTo f Set.univ (Set.ofPred IsCobalancing) := by
    intro k _
    rw [Set.mem_ofPred_eq, isCobalancing_iff_exists_cobalancingNumber]
    exact ⟨k + 1, by omega, rfl⟩
  have hsurj : Set.SurjOn f Set.univ (Set.ofPred IsCobalancing) := by
    intro x hx
    rw [Set.mem_ofPred_eq, isCobalancing_iff_exists_cobalancingNumber] at hx
    rcases hx with ⟨m, hm1, rfl⟩
    refine ⟨m - 1, trivial, ?_⟩
    change cobalancingNumber (m - 1 + 1) = cobalancingNumber m
    rw [Nat.sub_add_cancel hm1]
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f
    (hset.symm ▸ hsurj) (hset.symm ▸ hmaps)
    (hset.symm ▸ hf_strict.strictMonoOn Set.univ)
  have hval := heq (x := n - 1) (by rw [hset]; trivial)
  simpa only [f, Nat.sub_add_cancel hn] using hval

end Classification

/-! ### Binet Formulas and Pell-Number Correspondences -/

section BinetAndPell

private lemma alpha_four_eq : (1 + Real.sqrt 2) ^ 4 = 6 * (1 + Real.sqrt 2) ^ 2 - 1 := by
  have := alpha_sq
  nlinarith [sqrt_two_sq]

private lemma beta_four_eq : (1 - Real.sqrt 2) ^ 4 = 6 * (1 - Real.sqrt 2) ^ 2 - 1 := by
  have := beta_sq
  nlinarith [sqrt_two_sq]

private lemma alpha_even_rec (k : ℕ) :
    (1 + Real.sqrt 2) ^ (2 * (k + 2)) =
      6 * (1 + Real.sqrt 2) ^ (2 * (k + 1)) - (1 + Real.sqrt 2) ^ (2 * k) := by
  calc
    (1 + Real.sqrt 2) ^ (2 * (k + 2))
        = (1 + Real.sqrt 2) ^ (2 * k) * (1 + Real.sqrt 2) ^ 4 := by ring
    _ = (1 + Real.sqrt 2) ^ (2 * k) * (6 * (1 + Real.sqrt 2) ^ 2 - 1) := by rw [alpha_four_eq]
    _ = 6 * (1 + Real.sqrt 2) ^ (2 * (k + 1)) - (1 + Real.sqrt 2) ^ (2 * k) := by ring

private lemma beta_even_rec (k : ℕ) :
    (1 - Real.sqrt 2) ^ (2 * (k + 2)) =
      6 * (1 - Real.sqrt 2) ^ (2 * (k + 1)) - (1 - Real.sqrt 2) ^ (2 * k) := by
  calc
    (1 - Real.sqrt 2) ^ (2 * (k + 2))
        = (1 - Real.sqrt 2) ^ (2 * k) * (1 - Real.sqrt 2) ^ 4 := by ring
    _ = (1 - Real.sqrt 2) ^ (2 * k) * (6 * (1 - Real.sqrt 2) ^ 2 - 1) := by rw [beta_four_eq]
    _ = 6 * (1 - Real.sqrt 2) ^ (2 * (k + 1)) - (1 - Real.sqrt 2) ^ (2 * k) := by ring

/-- Binet formula for the balancing numbers:
$B_n = \frac{(1 + \sqrt{2})^{2n} - (1 - \sqrt{2})^{2n}}{4\sqrt{2}}$ for every $n \in \mathbb{N}$. -/
theorem balancingNumber_binet (n : ℕ) :
    (balancingNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * n) - (1 - Real.sqrt 2) ^ (2 * n)) / (4 * Real.sqrt 2) := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 =>
      simp only [balancingNumber_one, Nat.cast_one, mul_one]
      have ha : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [sqrt_two_sq]
      have hb : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by nlinarith [sqrt_two_sq]
      rw [ha, hb]; field_simp [hs]; ring
    | k + 2 =>
      have hrec : (balancingNumber (k + 2) : ℝ) =
          6 * (balancingNumber (k + 1) : ℝ) - (balancingNumber k : ℝ) := by
        exact_mod_cast intCast_balancingNumber_add_two k
      rw [hrec, ih (k + 1) (by omega), ih k (by omega), alpha_even_rec k, beta_even_rec k]
      ring

/-- Binet formula for the Lucas-balancing numbers:
$C_n = \frac{(1 + \sqrt{2})^{2n} + (1 - \sqrt{2})^{2n}}{2}$ for every $n \in \mathbb{N}$. -/
theorem lucasBalancingNumber_binet (n : ℕ) :
    (lucasBalancingNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * n) + (1 - Real.sqrt 2) ^ (2 * n)) / 2 := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => norm_num
    | 1 =>
      simp only [lucasBalancingNumber_one, Nat.cast_ofNat, mul_one]
      have ha : (1 + Real.sqrt 2) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [sqrt_two_sq]
      have hb : (1 - Real.sqrt 2) ^ 2 = 3 - 2 * Real.sqrt 2 := by nlinarith [sqrt_two_sq]
      rw [ha, hb]; ring
    | k + 2 =>
      have hrec : (lucasBalancingNumber (k + 2) : ℝ) =
          6 * (lucasBalancingNumber (k + 1) : ℝ) - (lucasBalancingNumber k : ℝ) := by
        exact_mod_cast intCast_lucasBalancingNumber_add_two k
      rw [hrec, ih (k + 1) (by omega), ih k (by omega), alpha_even_rec k, beta_even_rec k]
      ring

/-- Binet formula for the cobalancing numbers ($n \ge 1$):
$b_n = \frac{(1 + \sqrt{2})^{2n-1} - (1 - \sqrt{2})^{2n-1}}{4\sqrt{2}} - \frac{1}{2}$. -/
theorem cobalancingNumber_binet {n : ℕ} (hn : 1 ≤ n) :
    (cobalancingNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * n - 1) - (1 - Real.sqrt 2) ^ (2 * n - 1)) / (4 * Real.sqrt 2) -
        1 / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hcross : 2 * (cobalancingNumber n : ℝ) + 1 + 2 * (balancingNumber n : ℝ) =
      (lucasBalancingNumber n : ℝ) := by
    exact_mod_cast two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber hn
  rw [balancingNumber_binet n, lucasBalancingNumber_binet n] at hcross
  have ha : (1 + Real.sqrt 2) ^ (2 * n) =
      (1 + Real.sqrt 2) ^ (2 * n - 1) * (1 + Real.sqrt 2) := by
    rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
  have hb : (1 - Real.sqrt 2) ^ (2 * n) =
      (1 - Real.sqrt 2) ^ (2 * n - 1) * (1 - Real.sqrt 2) := by
    rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
  rw [ha, hb] at hcross
  set A := (1 + Real.sqrt 2) ^ (2 * n - 1)
  set B := (1 - Real.sqrt 2) ^ (2 * n - 1)
  have h4 : (4 * Real.sqrt 2) *
      (2 * (cobalancingNumber n : ℝ) + 1 +
        2 * ((A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) / (4 * Real.sqrt 2))) =
      (4 * Real.sqrt 2) * ((A * (1 + Real.sqrt 2) + B * (1 - Real.sqrt 2)) / 2) :=
    congrArg (4 * Real.sqrt 2 * ·) hcross
  have hleft : (4 * Real.sqrt 2) *
      (2 * (cobalancingNumber n : ℝ) + 1 +
        2 * ((A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) / (4 * Real.sqrt 2))) =
      4 * Real.sqrt 2 * (2 * (cobalancingNumber n : ℝ) + 1) +
        2 * (A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) := by
    field_simp [hs]
  have hright : (4 * Real.sqrt 2) * ((A * (1 + Real.sqrt 2) + B * (1 - Real.sqrt 2)) / 2) =
      2 * (A - B) + 2 * (A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) := by
    calc
      (4 * Real.sqrt 2) * ((A * (1 + Real.sqrt 2) + B * (1 - Real.sqrt 2)) / 2)
          = 2 * (A - B) * Real.sqrt 2 ^ 2 + 2 * (A + B) * Real.sqrt 2 := by ring
      _ = 2 * (A - B) * 2 + 2 * (A + B) * Real.sqrt 2 := by rw [sqrt_two_sq]
      _ = 2 * (A - B) + 2 * (A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) := by ring
  have hkey : 4 * Real.sqrt 2 * (2 * (cobalancingNumber n : ℝ) + 1) = 2 * (A - B) := by
    linarith [h4, hleft, hright]
  field_simp [hs]
  linarith [hkey]

/-- Binet formula for the Lucas-cobalancing numbers ($n \ge 1$):
$c_n = \frac{(1 + \sqrt{2})^{2n-1} + (1 - \sqrt{2})^{2n-1}}{2}$. -/
theorem lucasCobalancingNumber_binet {n : ℕ} (hn : 1 ≤ n) :
    (lucasCobalancingNumber n : ℝ) =
      ((1 + Real.sqrt 2) ^ (2 * n - 1) + (1 - Real.sqrt 2) ^ (2 * n - 1)) / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hcross : (lucasCobalancingNumber n : ℝ) + (lucasBalancingNumber n : ℝ) =
      4 * (balancingNumber n : ℝ) := by
    exact_mod_cast lucasCobalancingNumber_add_lucasBalancingNumber hn
  rw [balancingNumber_binet n, lucasBalancingNumber_binet n] at hcross
  have ha : (1 + Real.sqrt 2) ^ (2 * n) =
      (1 + Real.sqrt 2) ^ (2 * n - 1) * (1 + Real.sqrt 2) := by
    rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
  have hb : (1 - Real.sqrt 2) ^ (2 * n) =
      (1 - Real.sqrt 2) ^ (2 * n - 1) * (1 - Real.sqrt 2) := by
    rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
  rw [ha, hb] at hcross
  set A := (1 + Real.sqrt 2) ^ (2 * n - 1)
  set B := (1 - Real.sqrt 2) ^ (2 * n - 1)
  have hmul : (2 * Real.sqrt 2) *
      ((lucasCobalancingNumber n : ℝ) +
        (A * (1 + Real.sqrt 2) + B * (1 - Real.sqrt 2)) / 2) =
      (2 * Real.sqrt 2) *
        (4 * ((A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) / (4 * Real.sqrt 2))) :=
    congrArg (2 * Real.sqrt 2 * ·) hcross
  have hleft : (2 * Real.sqrt 2) *
      ((lucasCobalancingNumber n : ℝ) +
        (A * (1 + Real.sqrt 2) + B * (1 - Real.sqrt 2)) / 2) =
      2 * Real.sqrt 2 * (lucasCobalancingNumber n : ℝ) +
        (A - B) * Real.sqrt 2 ^ 2 + (A + B) * Real.sqrt 2 := by ring
  rw [sqrt_two_sq] at hleft
  have hright : (2 * Real.sqrt 2) *
      (4 * ((A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) / (4 * Real.sqrt 2))) =
      2 * (A * (1 + Real.sqrt 2) - B * (1 - Real.sqrt 2)) := by
    field_simp [hs]
  have hkey : Real.sqrt 2 * (2 * (lucasCobalancingNumber n : ℝ)) =
      Real.sqrt 2 * (A + B) := by
    linarith [hmul, hleft, hright]
  have hc : 2 * (lucasCobalancingNumber n : ℝ) = A + B :=
    mul_left_cancel₀ hs hkey
  linarith

/-- Pell-number correspondence for balancing numbers: $2 B_n = P_{2n}$ for all $n \in
\mathbb{N}$. -/
theorem two_mul_balancingNumber_eq_pellNumber (n : ℕ) :
    2 * balancingNumber n = pellNumber (2 * n) := by
  have hreal : 2 * (balancingNumber n : ℝ) = (pellNumber (2 * n) : ℝ) := by
    rw [balancingNumber_binet n, pellNumber_binet (2 * n)]; ring
  exact_mod_cast hreal

/-- Pell-number correspondence for cobalancing numbers ($n \ge 1$):
$2 b_n + 1 = P_{2n-1}$. -/
theorem two_mul_cobalancingNumber_add_one_eq_pellNumber {n : ℕ} (hn : 1 ≤ n) :
    2 * cobalancingNumber n + 1 = pellNumber (2 * n - 1) := by
  have hreal : 2 * (cobalancingNumber n : ℝ) + 1 = (pellNumber (2 * n - 1) : ℝ) := by
    rw [cobalancingNumber_binet hn, pellNumber_binet (2 * n - 1)]; ring
  exact_mod_cast hreal

/-- Pell-number correspondence for Lucas-balancing numbers ($n \ge 1$):
$C_n = P_{2n} + P_{2n-1}$. -/
theorem lucasBalancingNumber_eq_pellNumber_add {n : ℕ} (hn : 1 ≤ n) :
    lucasBalancingNumber n = pellNumber (2 * n) + pellNumber (2 * n - 1) := by
  have := two_mul_cobalancingNumber_add_one_add_two_mul_balancingNumber hn
  have := two_mul_balancingNumber_eq_pellNumber n
  have := two_mul_cobalancingNumber_add_one_eq_pellNumber hn
  omega

/-- Pell-number correspondence for Lucas-cobalancing numbers ($n \ge 1$):
$c_n = P_{2n-1} + P_{2n-2}$. -/
theorem lucasCobalancingNumber_eq_pellNumber_add {n : ℕ} (hn : 1 ≤ n) :
    lucasCobalancingNumber n = pellNumber (2 * n - 1) + pellNumber (2 * n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 := two_mul_balancingNumber_add_two_mul_cobalancingNumber_succ_add_one k
  have h2 := two_mul_balancingNumber_eq_pellNumber k
  have h3 := two_mul_cobalancingNumber_add_one_eq_pellNumber (show 1 ≤ k + 1 by omega)
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h3 ⊢
  rw [show 2 * (k + 1) - 2 = 2 * k by omega]
  omega

/-- Rational division form $B_n = P_{2n} / 2$ over $\mathbb{Q}$. -/
theorem balancingNumber_ratCast_eq_pellNumber_div_two (n : ℕ) :
    (balancingNumber n : ℚ) = (pellNumber (2 * n) : ℚ) / 2 := by
  have h : (2 * balancingNumber n : ℚ) = (pellNumber (2 * n) : ℚ) := by
    exact_mod_cast two_mul_balancingNumber_eq_pellNumber n
  linarith

/-- Rational division form $b_n = (P_{2n-1} - 1) / 2$ over $\mathbb{Q}$ for $n \ge 1$. -/
theorem cobalancingNumber_ratCast_eq_pellNumber_sub_one_div_two {n : ℕ} (hn : 1 ≤ n) :
    (cobalancingNumber n : ℚ) = ((pellNumber (2 * n - 1) : ℚ) - 1) / 2 := by
  have h : (2 * cobalancingNumber n + 1 : ℚ) = (pellNumber (2 * n - 1) : ℚ) := by
    exact_mod_cast two_mul_cobalancingNumber_add_one_eq_pellNumber hn
  linarith

end BinetAndPell

/-! ### $\mathrm{SL}_2(\mathbb{Z})$ Pell-Orbit Matrix Power Identities -/

section StepMatrices

open Matrix

/-- The balancing Pell-orbit step matrix
$\begin{pmatrix} 3 & 8 \\ 1 & 3 \end{pmatrix} \in M_2(\mathbb{Z})$. -/
@[expose]
def balancingStepMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 0, 1 => 8
    | 1, 0 => 1
    | 1, 1 => 3

/-- Definitional entry-by-entry formula for `PaperLib.Nat.balancingStepMatrix`. -/
theorem balancingStepMatrix_def :
    balancingStepMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 3
        | 0, 1 => 8
        | 1, 0 => 1
        | 1, 1 => 3 := rfl

@[simp, grind =]
theorem balancingStepMatrix_apply (i j : Fin 2) :
    balancingStepMatrix i j =
      match i, j with
      | 0, 0 => 3
      | 0, 1 => 8
      | 1, 0 => 1
      | 1, 1 => 3 := rfl

/-- The balancing step matrix has determinant $1$. -/
theorem det_balancingStepMatrix : balancingStepMatrix.det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Nonnegative powers of `PaperLib.Nat.balancingStepMatrix`:
$\begin{pmatrix} 3 & 8 \\ 1 & 3 \end{pmatrix}^n =
\begin{pmatrix} C_n & 8 B_n \\ B_n & C_n \end{pmatrix}$ for every $n \in \mathbb{N}$. -/
theorem balancingStepMatrix_pow (n : ℕ) :
    balancingStepMatrix ^ n =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber n : ℤ)
        | 0, 1 => 8 * (balancingNumber n : ℤ)
        | 1, 0 => (balancingNumber n : ℤ)
        | 1, 1 => (lucasBalancingNumber n : ℤ) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        balancingStepMatrix_apply, balancingNumber_succ, lucasBalancingNumber_succ] <;>
      push_cast <;> ring

/-- The balancing step matrix bundled as an element of $\mathrm{SL}_2(\mathbb{Z})$. -/
@[expose]
def balancingStepSL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨balancingStepMatrix, det_balancingStepMatrix⟩

/-- Definitional underlying matrix of `PaperLib.Nat.balancingStepSL`. -/
theorem balancingStepSL_def : (balancingStepSL : Matrix (Fin 2) (Fin 2) ℤ) = balancingStepMatrix :=
  rfl

@[simp, grind =]
theorem coe_balancingStepSL : (balancingStepSL : Matrix (Fin 2) (Fin 2) ℤ) = balancingStepMatrix :=
  rfl

/-- Nonnegative powers of `PaperLib.Nat.balancingStepSL` inside $M_2(\mathbb{Z})$. -/
theorem coe_balancingStepSL_pow (n : ℕ) :
    ((balancingStepSL ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber n : ℤ)
        | 0, 1 => 8 * (balancingNumber n : ℤ)
        | 1, 0 => (balancingNumber n : ℤ)
        | 1, 1 => (lucasBalancingNumber n : ℤ) := by
  simp [balancingStepMatrix_pow]

/-- Negative integer powers of `PaperLib.Nat.balancingStepSL` inside $M_2(\mathbb{Z})$:
$\begin{pmatrix} 3 & 8 \\ 1 & 3 \end{pmatrix}^{-n} =
\begin{pmatrix} C_n & -8 B_n \\ -B_n & C_n \end{pmatrix}$ for every $n \in \mathbb{N}$. -/
theorem coe_balancingStepSL_zpow_neg (n : ℕ) :
    ((balancingStepSL ^ (-(n : ℤ)) : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber n : ℤ)
        | 0, 1 => -(8 * (balancingNumber n : ℤ))
        | 1, 0 => -(balancingNumber n : ℤ)
        | 1, 1 => (lucasBalancingNumber n : ℤ) := by
  rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, coe_balancingStepSL_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- All integer powers $k \in \mathbb{Z}$ of `PaperLib.Nat.balancingStepSL` inside
$M_2(\mathbb{Z})$. -/
theorem balancingStepSL_zpow (k : ℤ) :
    ((balancingStepSL ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber k.natAbs : ℤ)
        | 0, 1 => k.sign * (8 * (balancingNumber k.natAbs : ℤ))
        | 1, 0 => k.sign * (balancingNumber k.natAbs : ℤ)
        | 1, 1 => (lucasBalancingNumber k.natAbs : ℤ) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · cases n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m =>
      rw [zpow_natCast, coe_balancingStepSL_pow, Int.natAbs_natCast,
        Int.sign_eq_one_of_pos (by omega)]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  · cases n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m =>
      rw [coe_balancingStepSL_zpow_neg, Int.natAbs_neg, Int.natAbs_natCast,
        Int.sign_eq_neg_one_of_neg (by omega)]
      ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The cobalancing Pell-orbit step matrix
$\begin{pmatrix} 3 & 4 \\ 2 & 3 \end{pmatrix} \in M_2(\mathbb{Z})$. -/
@[expose]
def cobalancingStepMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 0, 1 => 4
    | 1, 0 => 2
    | 1, 1 => 3

/-- Definitional entry-by-entry formula for `PaperLib.Nat.cobalancingStepMatrix`. -/
theorem cobalancingStepMatrix_def :
    cobalancingStepMatrix =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 3
        | 0, 1 => 4
        | 1, 0 => 2
        | 1, 1 => 3 := rfl

@[simp, grind =]
theorem cobalancingStepMatrix_apply (i j : Fin 2) :
    cobalancingStepMatrix i j =
      match i, j with
      | 0, 0 => 3
      | 0, 1 => 4
      | 1, 0 => 2
      | 1, 1 => 3 := rfl

/-- The cobalancing step matrix has determinant $1$. -/
theorem det_cobalancingStepMatrix : cobalancingStepMatrix.det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- Nonnegative powers of `PaperLib.Nat.cobalancingStepMatrix`:
$\begin{pmatrix} 3 & 4 \\ 2 & 3 \end{pmatrix}^n =
\begin{pmatrix} C_n & 4 B_n \\ 2 B_n & C_n \end{pmatrix}$ for every $n \in \mathbb{N}$. -/
theorem cobalancingStepMatrix_pow (n : ℕ) :
    cobalancingStepMatrix ^ n =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber n : ℤ)
        | 0, 1 => 4 * (balancingNumber n : ℤ)
        | 1, 0 => 2 * (balancingNumber n : ℤ)
        | 1, 1 => (lucasBalancingNumber n : ℤ) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        cobalancingStepMatrix_apply, balancingNumber_succ, lucasBalancingNumber_succ] <;>
      push_cast <;> ring

/-- The cobalancing step matrix bundled as an element of $\mathrm{SL}_2(\mathbb{Z})$. -/
@[expose]
def cobalancingStepSL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨cobalancingStepMatrix, det_cobalancingStepMatrix⟩

/-- Definitional underlying matrix of `PaperLib.Nat.cobalancingStepSL`. -/
theorem cobalancingStepSL_def :
    (cobalancingStepSL : Matrix (Fin 2) (Fin 2) ℤ) = cobalancingStepMatrix := rfl

@[simp, grind =]
theorem coe_cobalancingStepSL :
    (cobalancingStepSL : Matrix (Fin 2) (Fin 2) ℤ) = cobalancingStepMatrix := rfl

/-- Nonnegative powers of `PaperLib.Nat.cobalancingStepSL` inside $M_2(\mathbb{Z})$. -/
theorem coe_cobalancingStepSL_pow (n : ℕ) :
    ((cobalancingStepSL ^ n : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber n : ℤ)
        | 0, 1 => 4 * (balancingNumber n : ℤ)
        | 1, 0 => 2 * (balancingNumber n : ℤ)
        | 1, 1 => (lucasBalancingNumber n : ℤ) := by
  simp [cobalancingStepMatrix_pow]

/-- Negative integer powers of `PaperLib.Nat.cobalancingStepSL` inside $M_2(\mathbb{Z})$:
$\begin{pmatrix} 3 & 4 \\ 2 & 3 \end{pmatrix}^{-n} =
\begin{pmatrix} C_n & -4 B_n \\ -2 B_n & C_n \end{pmatrix}$ for every $n \in \mathbb{N}$. -/
theorem coe_cobalancingStepSL_zpow_neg (n : ℕ) :
    ((cobalancingStepSL ^ (-(n : ℤ)) : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
        Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber n : ℤ)
        | 0, 1 => -(4 * (balancingNumber n : ℤ))
        | 1, 0 => -(2 * (balancingNumber n : ℤ))
        | 1, 1 => (lucasBalancingNumber n : ℤ) := by
  rw [zpow_neg, zpow_natCast, Matrix.SpecialLinearGroup.coe_inv, coe_cobalancingStepSL_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- All integer powers $k \in \mathbb{Z}$ of `PaperLib.Nat.cobalancingStepSL` inside
$M_2(\mathbb{Z})$. -/
theorem cobalancingStepSL_zpow (k : ℤ) :
    ((cobalancingStepSL ^ k : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => (lucasBalancingNumber k.natAbs : ℤ)
        | 0, 1 => k.sign * (4 * (balancingNumber k.natAbs : ℤ))
        | 1, 0 => k.sign * (2 * (balancingNumber k.natAbs : ℤ))
        | 1, 1 => (lucasBalancingNumber k.natAbs : ℤ) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · cases n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m =>
      rw [zpow_natCast, coe_cobalancingStepSL_pow, Int.natAbs_natCast,
        Int.sign_eq_one_of_pos (by omega)]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  · cases n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ m =>
      rw [coe_cobalancingStepSL_zpow_neg, Int.natAbs_neg, Int.natAbs_natCast,
        Int.sign_eq_neg_one_of_neg (by omega)]
      ext i j; fin_cases i <;> fin_cases j <;> simp

end StepMatrices

end PaperLib.Nat
