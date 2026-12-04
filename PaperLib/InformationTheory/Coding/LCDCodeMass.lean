module

public import PaperLib.InformationTheory.Coding.EuclideanHull
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

/-!
# Carlet–Mesnager–Tang–Qi Mass Formulas for LCD Linear Codes

Over a finite field $K$ of odd order $q = |K|$ with quadratic character $\eta$ and
$\varepsilon = \eta(-1)$, this module formalizes the exact Carlet–Mesnager–Tang–Qi (2019)
enumeration formulas for $k$-dimensional linear complementary dual (LCD) codes in $K^\iota$ of
length $n = |\iota|$, both refined by Euclidean square class $\chi \in \{1, -1\}$
(`Submodule.lcdTypedMass`) and summed over both square classes (`Submodule.lcdMass`), together with
concrete counts over $\mathbb{F}_3$ and $\mathbb{F}_5$, all proved under standard Lean axioms.

## Main declarations

* `Submodule.lcdTypedMass`, `Submodule.lcdTypedMass_def`: closed-form count of $k$-dimensional
  LCD codes of Euclidean square class $\chi \in \{1, -1\}$.
* `Submodule.lcdMass`, `Submodule.lcdMass_def`: closed-form total count of $k$-dimensional LCD
  codes across all four parity regimes of $(k, n)$.
* `Submodule.lcdTypedMass_pos_add_neg`: algebraic sum identity
  `lcdTypedMass q ε n k 1 + lcdTypedMass q ε n k (-1) = lcdMass q ε n k`.
* `Submodule.natCard_isLCD_and_euclideanSquareClass_eq`: Carlet–Mesnager–Tang–Qi typed LCD mass
  formula (`Nat.card` over any finite coordinate type `ι`).
* `Submodule.natCard_isLCD_eq`: Carlet–Mesnager–Tang–Qi total LCD mass formula.
* `Submodule.natCard_isLCD_zmod_three_fin_three_one`,
  `Submodule.natCard_isLCD_zmod_five_fin_two_one`: concrete LCD count witnesses over `ZMod 3` and
  `ZMod 5`.
-/

public section

noncomputable section

open scoped Matrix

namespace Submodule

section LCDMassFormula

/-- Exact rational closed form for the number of $k$-dimensional LCD codes in $K^n$ with Euclidean
square class $\chi \in \{1, -1\}$ over a finite field of odd order $q$ with $\varepsilon =
\eta(-1)$ (Carlet–Mesnager–Tang–Qi, 2019). -/
def lcdTypedMass (q : ℕ) (ε : ℤ) (n k : ℕ) (χ : ℤ) : ℚ :=
  if k = 0 then if χ = 1 then 1 else 0
  else if n < k then 0
  else if k % 2 = 1 ∧ n % 2 = 0 then
    (1 / 2 : ℚ) * (q : ℚ) ^ ((k * (n - k) - 1) / 2) *
      ((q : ℚ) ^ (n / 2) - (ε : ℚ) ^ (n / 2)) *
      qBinom ((q : ℚ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
  else if k % 2 = 1 ∧ n % 2 = 1 then
    (1 / 2 : ℚ) * (q : ℚ) ^ (k * (n - k) / 2) *
      ((q : ℚ) ^ ((n - k) / 2) + (χ : ℚ) * (ε : ℚ) ^ ((n - k) / 2)) *
      qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((k - 1) / 2)
  else if k % 2 = 0 ∧ n % 2 = 1 then
    (1 / 2 : ℚ) * (q : ℚ) ^ (k * (n - k) / 2) *
      ((q : ℚ) ^ (k / 2) + (χ : ℚ) * (ε : ℚ) ^ (k / 2)) *
      qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) (k / 2)
  else
    (1 / 2 : ℚ) * (q : ℚ) ^ (k * (n - k) / 2) *
      (((q : ℚ) ^ (k / 2) + (χ : ℚ) * (ε : ℚ) ^ (k / 2)) *
        ((q : ℚ) ^ ((n - k) / 2) + (χ : ℚ) * (ε : ℚ) ^ ((n - k) / 2)) /
        ((q : ℚ) ^ (n / 2) + (ε : ℚ) ^ (n / 2))) *
      qBinom ((q : ℚ) ^ 2) (n / 2) (k / 2)

/-- Definitional expansion of `Submodule.lcdTypedMass`. -/
theorem lcdTypedMass_def (q : ℕ) (ε : ℤ) (n k : ℕ) (χ : ℤ) :
    lcdTypedMass q ε n k χ =
      if k = 0 then if χ = 1 then 1 else 0
      else if n < k then 0
      else if k % 2 = 1 ∧ n % 2 = 0 then
        (1 / 2 : ℚ) * (q : ℚ) ^ ((k * (n - k) - 1) / 2) *
          ((q : ℚ) ^ (n / 2) - (ε : ℚ) ^ (n / 2)) *
          qBinom ((q : ℚ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
      else if k % 2 = 1 ∧ n % 2 = 1 then
        (1 / 2 : ℚ) * (q : ℚ) ^ (k * (n - k) / 2) *
          ((q : ℚ) ^ ((n - k) / 2) + (χ : ℚ) * (ε : ℚ) ^ ((n - k) / 2)) *
          qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((k - 1) / 2)
      else if k % 2 = 0 ∧ n % 2 = 1 then
        (1 / 2 : ℚ) * (q : ℚ) ^ (k * (n - k) / 2) *
          ((q : ℚ) ^ (k / 2) + (χ : ℚ) * (ε : ℚ) ^ (k / 2)) *
          qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) (k / 2)
      else
        (1 / 2 : ℚ) * (q : ℚ) ^ (k * (n - k) / 2) *
          (((q : ℚ) ^ (k / 2) + (χ : ℚ) * (ε : ℚ) ^ (k / 2)) *
            ((q : ℚ) ^ ((n - k) / 2) + (χ : ℚ) * (ε : ℚ) ^ ((n - k) / 2)) /
            ((q : ℚ) ^ (n / 2) + (ε : ℚ) ^ (n / 2))) *
          qBinom ((q : ℚ) ^ 2) (n / 2) (k / 2) :=
  lcdTypedMass.eq_def q ε n k χ

/-- Exact rational closed form for the total number of $k$-dimensional LCD codes in $K^n$ over a
finite field of odd order $q$ with $\varepsilon = \eta(-1)$ (Carlet–Mesnager–Tang–Qi, 2019). -/
def lcdMass (q : ℕ) (ε : ℤ) (n k : ℕ) : ℚ :=
  if n < k then 0
  else if k % 2 = 1 ∧ n % 2 = 0 then
    (q : ℚ) ^ ((k * (n - k) - 1) / 2) * ((q : ℚ) ^ (n / 2) - (ε : ℚ) ^ (n / 2)) *
      qBinom ((q : ℚ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
  else if k % 2 = 1 ∧ n % 2 = 1 then
    (q : ℚ) ^ ((k + 1) * (n - k) / 2) * qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((k - 1) / 2)
  else if k % 2 = 0 ∧ n % 2 = 1 then
    (q : ℚ) ^ (k * (n - k + 1) / 2) * qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) (k / 2)
  else
    (q : ℚ) ^ (k * (n - k) / 2) * qBinom ((q : ℚ) ^ 2) (n / 2) (k / 2)

/-- Definitional expansion of `Submodule.lcdMass`. -/
theorem lcdMass_def (q : ℕ) (ε : ℤ) (n k : ℕ) :
    lcdMass q ε n k =
      if n < k then 0
      else if k % 2 = 1 ∧ n % 2 = 0 then
        (q : ℚ) ^ ((k * (n - k) - 1) / 2) * ((q : ℚ) ^ (n / 2) - (ε : ℚ) ^ (n / 2)) *
          qBinom ((q : ℚ) ^ 2) (n / 2 - 1) ((k - 1) / 2)
      else if k % 2 = 1 ∧ n % 2 = 1 then
        (q : ℚ) ^ ((k + 1) * (n - k) / 2) * qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((k - 1) / 2)
      else if k % 2 = 0 ∧ n % 2 = 1 then
        (q : ℚ) ^ (k * (n - k + 1) / 2) * qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) (k / 2)
      else
        (q : ℚ) ^ (k * (n - k) / 2) * qBinom ((q : ℚ) ^ 2) (n / 2) (k / 2) :=
  lcdMass.eq_def q ε n k

private def qFiberCount (q : ℕ) (ε : ℤ) (m : ℕ) (r a : ℤ) : ℚ :=
  if m % 2 = 1 then
    (q : ℚ) ^ (m - 1) + (r : ℚ) * (ε : ℚ) ^ (m / 2) * (a : ℚ) * (q : ℚ) ^ (m / 2)
  else
    (q : ℚ) ^ (m - 1) - (r : ℚ) * (ε : ℚ) ^ (m / 2) * (q : ℚ) ^ (m / 2 - 1)

private lemma natCard_fiber_eq_qFiberCount {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hm : 1 ≤ Module.finrank K V)
    {a : K} (ha : a ≠ 0) :
    (Nat.card {v : V // Q v = a} : ℚ) =
      qFiberCount (Nat.card K) (quadraticChar K (-1)) (Module.finrank K V) Q.detSquareClass
        (quadraticChar K a) := by
  have h := QuadraticForm.natCard_fiber_eq_of_nondegenerate Q hQ a
  have hq : (Nat.card {v : V // Q v = a} : ℚ) = ((Nat.card {v : V // Q v = a} : ℤ) : ℚ) := by
    norm_cast
  rw [hq, h]; dsimp only [qFiberCount]
  by_cases hmod : Module.finrank K V % 2 = 1
  · simp only [show Module.finrank K V ≠ 0 by omega, hmod, ↓reduceIte,
      show 2 * (Module.finrank K V / 2) = Module.finrank K V - 1 by omega]
    push_cast; ring
  · simp only [show Module.finrank K V ≠ 0 by omega, hmod, ha, ↓reduceIte,
      show 2 * (Module.finrank K V / 2) - 1 = Module.finrank K V - 1 by omega]
    push_cast; ring

private lemma pow_three_le_q_pow {q : ℕ} (hq : 3 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℚ) ≤ (q : ℚ) ^ m := by
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  calc (3 : ℚ) = (3 : ℚ) ^ 1 := (pow_one 3).symm
    _ ≤ (q : ℚ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq3 1
    _ ≤ (q : ℚ) ^ m := pow_le_pow_right₀ (by linarith) hm

private lemma sign_pow_sq_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    ((ε : ℚ) ^ j) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul]; rcases hε with rfl | rfl <;> norm_num

private lemma sign_pow_pm_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    (ε : ℚ) ^ j = 1 ∨ (ε : ℚ) ^ j = -1 := sq_eq_one_iff.mp (sign_pow_sq_one hε j)

private lemma q_pow_add_sign_ne_zero {q m : ℕ} {s : ℚ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) : (q : ℚ) ^ m + s ≠ 0 := by
  have hqm := pow_three_le_q_pow hq hm
  rcases hs with rfl | rfl <;> linarith

private lemma qFiberCount_pos {q m : ℕ} {ε r a : ℤ} (hq : 3 ≤ q) (hm : 2 ≤ m)
    (hε : ε = 1 ∨ ε = -1) (hr : r = 1 ∨ r = -1) (ha : a = 1 ∨ a = -1) :
    0 < qFiberCount q ε m r a := by
  dsimp only [qFiberCount]
  split_ifs with hmod
  · set j := m / 2
    have hpow : (q : ℚ) ^ (m - 1) = (q : ℚ) ^ j * (q : ℚ) ^ j := by
      rw [← pow_add, show j + j = m - 1 by omega]
    have hqj : (3 : ℚ) ≤ (q : ℚ) ^ j := pow_three_le_q_pow hq (by omega)
    rw [hpow]
    rcases hr with rfl | rfl <;> rcases sign_pow_pm_one hε j with h1 | h1 <;>
      rcases ha with rfl | rfl <;> rw [h1] <;> push_cast <;> nlinarith
  · set j := m / 2
    have hpow : (q : ℚ) ^ (m - 1) = (q : ℚ) ^ j * (q : ℚ) ^ (j - 1) := by
      rw [← pow_add, show j + (j - 1) = m - 1 by omega]
    have hqj : (3 : ℚ) ≤ (q : ℚ) ^ j := pow_three_le_q_pow hq (by omega)
    have hqjm1 : (0 : ℚ) < (q : ℚ) ^ (j - 1) := by
      have : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
      positivity
    rw [hpow]
    rcases hr with rfl | rfl <;> rcases sign_pow_pm_one hε j with h1 | h1 <;>
      rw [h1] <;> push_cast <;> nlinarith

private lemma qBinom_step_top_bottom (Q : ℚ) (m r : ℕ) :
    qBinom Q (m + 1) (r + 1) * (Q ^ (r + 1) - 1) = qBinom Q m r * (Q ^ (m + 1) - 1) := by
  induction m generalizing r with
  | zero => cases r <;> simp [qBinom_succ_succ]
  | succ n ih =>
    cases r with
    | zero =>
      have hstep := qBinom_mul_pow_sub_one_ring Q (n + 2) 0
      rw [qBinom_zero_right, one_mul, Nat.sub_zero] at hstep
      simpa using hstep
    | succ k =>
      have hmul := congrArg (· * (Q ^ (k + 2) - 1)) (qBinom_succ_succ Q (n + 1) (k + 1))
      rw [add_mul, mul_assoc, ih (k + 1)] at hmul
      have hsc := qBinom_succ_succ Q n k
      have hmul2 := ih k
      have hpow1 : Q ^ (n + 2) = Q ^ (n + 1) * Q ^ 1 := by ring
      have hpow2 : Q ^ (k + 2) = Q ^ (k + 1) * Q ^ 1 := by ring
      calc qBinom Q (n + 2) (k + 2) * (Q ^ (k + 2) - 1)
          = Q ^ (k + 2) * (qBinom Q n (k + 1) * (Q ^ (n + 1) - 1)) +
              qBinom Q (n + 1) (k + 1) * (Q ^ (k + 2) - 1) := hmul
        _ = (qBinom Q (n + 1) (k + 1) - qBinom Q n k) * (Q ^ (n + 1) - 1) * Q ^ 1 +
              qBinom Q (n + 1) (k + 1) * (Q ^ (k + 2) - 1) := by
            rw [hpow2]; linear_combination -Q ^ 1 * (Q ^ (n + 1) - 1) * hsc
        _ = qBinom Q (n + 1) (k + 1) * (Q ^ (n + 2) - 1) := by
            rw [hpow1, hpow2]; linear_combination Q ^ 1 * hmul2

private lemma pow_add_div_two_eq {α : Type*} [CommMonoid α] {q : α} {a b c : ℕ}
    (h : a + b = c) : q ^ a * q ^ b = q ^ c := by rw [← pow_add, h]

private lemma lcdTypedMass_step_eq {q n k : ℕ} {ε χ : ℤ} (hq : 3 ≤ q) (hk : 1 ≤ k) (hkn : k < n)
    (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1) :
    lcdTypedMass q ε n (k + 1) χ * qFiberCount q ε (k + 1) χ 1 =
      qFiberCount q ε n 1 1 * lcdTypedMass q ε (n - 1) k χ := by
  have hε2 := sign_pow_sq_one hε
  have hχ2 : (χ : ℚ) ^ 2 = 1 := by rcases hχ with rfl | rfl <;> norm_num
  have hqB : ∀ m r : ℕ, qBinom ((q : ℚ) ^ 2) (m + 1) (r + 1) * ((q : ℚ) ^ (2 * (r + 1)) - 1) =
      qBinom ((q : ℚ) ^ 2) m r * ((q : ℚ) ^ (2 * (m + 1)) - 1) := fun m r ↦ by
    have h := qBinom_step_top_bottom ((q : ℚ) ^ 2) m r; rwa [← pow_mul, ← pow_mul] at h
  dsimp only [lcdTypedMass, qFiberCount]
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hr1 : 1 ≤ r := by omega
    have hm1 : r + 1 ≤ m := by omega
    simp only [show r + r + 1 ≠ 0 by omega, show r + r ≠ 0 by omega,
      show ¬ (m + m < r + r + 1) by omega, show ¬ (m + m - 1 < r + r) by omega,
      show (r + r + 1) % 2 = 1 by omega, show (m + m) % 2 = 0 by omega,
      show (r + r) % 2 = 0 by omega, show (m + m - 1) % 2 = 1 by omega,
      zero_ne_one, one_ne_zero, and_self, and_true, ↓reduceIte,
      Int.cast_one, mul_one, one_mul]
    rw [show (m + m) / 2 = m by omega, show (r + r + 1) / 2 = r by omega,
      show (r + r) / 2 = r by omega, show (m + m - 1 - 1) / 2 = m - 1 by omega,
      show (r + r + 1 - 1) / 2 = r by omega,
      show ((r + r + 1) * (m + m - (r + r + 1)) - 1) / 2 = 2 * r * (m - r - 1) + m - 1 by
        have h1 : (r + r + 1) * (m + m - (r + r + 1)) - 1 = 2 * (2 * r * (m - r - 1) + m - 1) := by
          rw [show m + m - (r + r + 1) = 2 * (m - r - 1) + 1 by omega]; ring_nf; omega
        rw [h1, Nat.mul_div_right _ (by omega)],
      show (r + r) * (m + m - 1 - (r + r)) / 2 = r * (2 * (m - r - 1) + 1) by
        rw [show m + m - 1 - (r + r) = 2 * (m - r - 1) + 1 by omega,
          show (r + r) * (2 * (m - r - 1) + 1) = 2 * (r * (2 * (m - r - 1) + 1)) by ring,
          Nat.mul_div_right _ (by omega)]]
    have hp1 : (q : ℚ) ^ (r + r + 1 - 1) = (q : ℚ) ^ r * (q : ℚ) ^ r :=
      (pow_add_div_two_eq (by omega)).symm
    have hp2 : (q : ℚ) ^ (m + m - 1) = (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) :=
      (pow_add_div_two_eq (by omega)).symm
    have hp3 : (q : ℚ) ^ (2 * r * (m - r - 1) + m - 1) * (q : ℚ) ^ r =
        (q : ℚ) ^ (m - 1) * (q : ℚ) ^ (r * (2 * (m - r - 1) + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1
      have h1 : 1 ≤ m := by omega
      have h2 : 1 ≤ 2 * r * (m - r - 1) + m := by omega
      zify [h1, h2]; ring
    rw [hp1, hp2]
    linear_combination (1 / 2 : ℚ) * ((q : ℚ) ^ m - (ε : ℚ) ^ m) *
      ((q : ℚ) ^ r + (χ : ℚ) * (ε : ℚ) ^ r) * qBinom ((q : ℚ) ^ 2) (m - 1) r * hp3
  · have hm : r ≤ m := by omega
    have hm_pos : 1 ≤ m := by omega
    simp only [show r + r + 1 ≠ 0 by omega, show r + r ≠ 0 by omega,
      show ¬ (2 * m + 1 < r + r + 1) by omega, show ¬ (2 * m + 1 - 1 < r + r) by omega,
      show (r + r + 1) % 2 = 1 by omega, show (2 * m + 1) % 2 = 1 by omega,
      show (r + r) % 2 = 0 by omega, show (2 * m + 1 - 1) % 2 = 0 by omega,
      zero_ne_one, one_ne_zero, and_self, and_true, and_false, ↓reduceIte,
      Int.cast_one, mul_one, one_mul]
    rw [show (2 * m + 1 - 1) / 2 = m by omega, show (r + r + 1 - 1) / 2 = r by omega,
      show (2 * m + 1) / 2 = m by omega, show (r + r + 1) / 2 = r by omega,
      show (r + r) / 2 = r by omega,
      show (2 * m + 1 - (r + r + 1)) / 2 = m - r by omega,
      show (2 * m + 1 - 1 - (r + r)) / 2 = m - r by omega,
      show (r + r + 1) * (2 * m + 1 - (r + r + 1)) / 2 = (2 * r + 1) * (m - r) by
        rw [show 2 * m + 1 - (r + r + 1) = 2 * (m - r) by omega,
          show (r + r + 1) * (2 * (m - r)) = 2 * ((2 * r + 1) * (m - r)) by ring,
          Nat.mul_div_right _ (by omega)],
      show (r + r) * (2 * m + 1 - 1 - (r + r)) / 2 = 2 * r * (m - r) by
        rw [show 2 * m + 1 - 1 - (r + r) = 2 * (m - r) by omega,
          show (r + r) * (2 * (m - r)) = 2 * (2 * r * (m - r)) by ring,
          Nat.mul_div_right _ (by omega)]]
    have hp1 : (q : ℚ) ^ (r + r + 1 - 1) = (q : ℚ) ^ r * (q : ℚ) ^ r :=
      (pow_add_div_two_eq (by omega)).symm
    have hp2 : (q : ℚ) ^ (2 * m + 1 - 1) = (q : ℚ) ^ m * (q : ℚ) ^ m :=
      (pow_add_div_two_eq (by omega)).symm
    have hp3 : (q : ℚ) ^ ((2 * r + 1) * (m - r)) * (q : ℚ) ^ r =
        (q : ℚ) ^ m * (q : ℚ) ^ (2 * r * (m - r)) := by
      rw [← pow_add, ← pow_add]; congr 1; zify [hm]; ring
    have hdm : (q : ℚ) ^ m + (ε : ℚ) ^ m ≠ 0 :=
      q_pow_add_sign_ne_zero hq hm_pos (sign_pow_pm_one hε m)
    rw [hp1, hp2]
    have hcancel : ∀ a b : ℚ, ((q : ℚ) ^ m * (q : ℚ) ^ m + (ε : ℚ) ^ m * (q : ℚ) ^ m) *
        (a * (b / ((q : ℚ) ^ m + (ε : ℚ) ^ m)) * qBinom ((q : ℚ) ^ 2) m r) =
        (q : ℚ) ^ m * a * b * qBinom ((q : ℚ) ^ 2) m r := fun a b ↦ by
      have h1 : (q : ℚ) ^ m * (q : ℚ) ^ m + (ε : ℚ) ^ m * (q : ℚ) ^ m =
          (q : ℚ) ^ m * ((q : ℚ) ^ m + (ε : ℚ) ^ m) := by ring
      rw [h1]; field_simp [hdm]
    rw [hcancel]
    linear_combination (1 / 2 : ℚ) * ((q : ℚ) ^ (m - r) + (χ : ℚ) * (ε : ℚ) ^ (m - r)) *
      ((q : ℚ) ^ r + (χ : ℚ) * (ε : ℚ) ^ r) * qBinom ((q : ℚ) ^ 2) m r * hp3
  · have hm1 : r + 1 ≤ m := by omega
    have hm_pos : 1 ≤ m := by omega
    simp only [show 2 * r + 1 + 1 ≠ 0 by omega, show 2 * r + 1 ≠ 0 by omega,
      show ¬ (m + m < 2 * r + 1 + 1) by omega, show ¬ (m + m - 1 < 2 * r + 1) by omega,
      show (2 * r + 1 + 1) % 2 = 0 by omega, show (m + m) % 2 = 0 by omega,
      show (2 * r + 1) % 2 = 1 by omega, show (m + m - 1) % 2 = 1 by omega,
      zero_ne_one, one_ne_zero, and_self, and_true, and_false, ↓reduceIte,
      Int.cast_one, one_mul]
    rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (m + m) / 2 = m by omega,
      show (m + m - (2 * r + 1 + 1)) / 2 = m - r - 1 by omega,
      show (m + m - 1 - 1) / 2 = m - 1 by omega, show (2 * r + 1 - 1) / 2 = r by omega,
      show (m + m - 1 - (2 * r + 1)) / 2 = m - r - 1 by omega,
      show (2 * r + 1 + 1) * (m + m - (2 * r + 1 + 1)) / 2 = 2 * (r + 1) * (m - r - 1) by
        rw [show m + m - (2 * r + 1 + 1) = 2 * (m - r - 1) by omega,
          show (2 * r + 1 + 1) * (2 * (m - r - 1)) = 2 * (2 * (r + 1) * (m - r - 1)) by ring,
          Nat.mul_div_right _ (by omega)],
      show (2 * r + 1) * (m + m - 1 - (2 * r + 1)) / 2 = (2 * r + 1) * (m - r - 1) by
        rw [show m + m - 1 - (2 * r + 1) = 2 * (m - r - 1) by omega,
          show (2 * r + 1) * (2 * (m - r - 1)) = 2 * ((2 * r + 1) * (m - r - 1)) by ring,
          Nat.mul_div_right _ (by omega)]]
    have hqstep := hqB (m - 1) r; rw [show m - 1 + 1 = m by omega] at hqstep
    have hp1 : (q : ℚ) ^ (2 * r + 1 + 1 - 1) = (q : ℚ) ^ (r + 1) * (q : ℚ) ^ r :=
      (pow_add_div_two_eq (by omega)).symm
    have hp2 : (q : ℚ) ^ (m + m - 1) = (q : ℚ) ^ m * (q : ℚ) ^ (m - 1) :=
      (pow_add_div_two_eq (by omega)).symm
    have hp3 : (q : ℚ) ^ (2 * (r + 1) * (m - r - 1)) * (q : ℚ) ^ r =
        (q : ℚ) ^ (m - 1) * (q : ℚ) ^ ((2 * r + 1) * (m - r - 1)) := by
      rw [← pow_add, ← pow_add]; congr 1
      have hmr : r ≤ m := by omega
      have hmr1 : 1 ≤ m - r := by omega
      zify [hm_pos, hmr, hmr1]; ring
    have hdm : (q : ℚ) ^ m + (ε : ℚ) ^ m ≠ 0 :=
      q_pow_add_sign_ne_zero hq hm_pos (sign_pow_pm_one hε m)
    have hsq1 : ((q : ℚ) ^ (r + 1) + (χ : ℚ) * (ε : ℚ) ^ (r + 1)) *
        ((q : ℚ) ^ (r + 1) - (χ : ℚ) * (ε : ℚ) ^ (r + 1)) = (q : ℚ) ^ (2 * (r + 1)) - 1 := by
      rw [show (q : ℚ) ^ (2 * (r + 1)) = ((q : ℚ) ^ (r + 1)) ^ 2 by rw [← pow_mul, mul_comm]]
      linear_combination -((ε : ℚ) ^ (r + 1)) ^ 2 * hχ2 - hε2 (r + 1)
    have hsq2 : ((q : ℚ) ^ m - (ε : ℚ) ^ m) * ((q : ℚ) ^ m + (ε : ℚ) ^ m) =
        (q : ℚ) ^ (2 * m) - 1 := by
      rw [show (q : ℚ) ^ (2 * m) = ((q : ℚ) ^ m) ^ 2 by rw [← pow_mul, mul_comm]]
      linear_combination -hε2 m
    rw [hp1, hp2, show r + 1 - 1 = r by omega]
    have hclear : ∀ a b c : ℚ,
        a * (b / ((q : ℚ) ^ m + (ε : ℚ) ^ m)) * qBinom ((q : ℚ) ^ 2) m (r + 1) * c =
        (a * b * qBinom ((q : ℚ) ^ 2) m (r + 1) * c) / ((q : ℚ) ^ m + (ε : ℚ) ^ m) :=
      fun a b c ↦ by ring
    rw [hclear, div_eq_iff hdm]
    linear_combination
      (1 / 2 : ℚ) * (q : ℚ) ^ (2 * (r + 1) * (m - r - 1)) * (q : ℚ) ^ r *
        ((q : ℚ) ^ (m - r - 1) + (χ : ℚ) * (ε : ℚ) ^ (m - r - 1)) *
        (qBinom ((q : ℚ) ^ 2) m (r + 1) * hsq1 + hqstep - qBinom ((q : ℚ) ^ 2) (m - 1) r * hsq2) +
      (1 / 2 : ℚ) * ((q : ℚ) ^ m - (ε : ℚ) ^ m) * ((q : ℚ) ^ m + (ε : ℚ) ^ m) *
        ((q : ℚ) ^ (m - r - 1) + (χ : ℚ) * (ε : ℚ) ^ (m - r - 1)) *
        qBinom ((q : ℚ) ^ 2) (m - 1) r * hp3
  · have hm1 : r + 1 ≤ m := by omega
    have hm_pos : 1 ≤ m := by omega
    simp only [show 2 * r + 1 + 1 ≠ 0 by omega, show 2 * r + 1 ≠ 0 by omega,
      show ¬ (2 * m + 1 < 2 * r + 1 + 1) by omega, show ¬ (2 * m + 1 - 1 < 2 * r + 1) by omega,
      show (2 * r + 1 + 1) % 2 = 0 by omega, show (2 * m + 1) % 2 = 1 by omega,
      show (2 * r + 1) % 2 = 1 by omega, show (2 * m + 1 - 1) % 2 = 0 by omega,
      zero_ne_one, one_ne_zero, and_self, and_true, ↓reduceIte,
      Int.cast_one, mul_one, one_mul]
    rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * m + 1 - 1) / 2 = m by omega,
      show (2 * m + 1) / 2 = m by omega, show (2 * r + 1 - 1) / 2 = r by omega,
      show (2 * r + 1 + 1) * (2 * m + 1 - (2 * r + 1 + 1)) / 2 =
          (r + 1) * (2 * (m - r - 1) + 1) by
        rw [show 2 * m + 1 - (2 * r + 1 + 1) = 2 * (m - r - 1) + 1 by omega,
          show (2 * r + 1 + 1) * (2 * (m - r - 1) + 1) =
            2 * ((r + 1) * (2 * (m - r - 1) + 1)) by ring,
          Nat.mul_div_right _ (by omega)],
      show ((2 * r + 1) * (2 * m + 1 - 1 - (2 * r + 1)) - 1) / 2 =
          2 * r * (m - r - 1) + m - 1 by
        have h1 : (2 * r + 1) * (2 * m + 1 - 1 - (2 * r + 1)) - 1 =
            2 * (2 * r * (m - r - 1) + m - 1) := by
          rw [show 2 * m + 1 - 1 - (2 * r + 1) = 2 * (m - r - 1) + 1 by omega]; ring_nf; omega
        rw [h1, Nat.mul_div_right _ (by omega)]]
    have hqstep := hqB (m - 1) r; rw [show m - 1 + 1 = m by omega] at hqstep
    have hp1 : (q : ℚ) ^ (2 * r + 1 + 1 - 1) = (q : ℚ) ^ (r + 1) * (q : ℚ) ^ r :=
      (pow_add_div_two_eq (by omega)).symm
    have hp2 : (q : ℚ) ^ (2 * m + 1 - 1) = (q : ℚ) ^ m * (q : ℚ) ^ m :=
      (pow_add_div_two_eq (by omega)).symm
    have hp3 : (q : ℚ) ^ ((r + 1) * (2 * (m - r - 1) + 1)) * (q : ℚ) ^ r =
        (q : ℚ) ^ m * (q : ℚ) ^ (2 * r * (m - r - 1) + m - 1) := by
      rw [← pow_add, ← pow_add]; congr 1
      have h1 : 1 ≤ 2 * r * (m - r - 1) + m := by omega
      have hmr : r ≤ m := by omega
      have hmr1 : 1 ≤ m - r := by omega
      zify [h1, hmr, hmr1]; ring
    have hsq1 : ((q : ℚ) ^ (r + 1) + (χ : ℚ) * (ε : ℚ) ^ (r + 1)) *
        ((q : ℚ) ^ (r + 1) - (χ : ℚ) * (ε : ℚ) ^ (r + 1)) = (q : ℚ) ^ (2 * (r + 1)) - 1 := by
      rw [show (q : ℚ) ^ (2 * (r + 1)) = ((q : ℚ) ^ (r + 1)) ^ 2 by rw [← pow_mul, mul_comm]]
      linear_combination -((ε : ℚ) ^ (r + 1)) ^ 2 * hχ2 - hε2 (r + 1)
    have hsq2 : ((q : ℚ) ^ m + (ε : ℚ) ^ m) * ((q : ℚ) ^ m - (ε : ℚ) ^ m) =
        (q : ℚ) ^ (2 * m) - 1 := by
      rw [show (q : ℚ) ^ (2 * m) = ((q : ℚ) ^ m) ^ 2 by rw [← pow_mul, mul_comm]]
      linear_combination -hε2 m
    rw [hp1, hp2, show r + 1 - 1 = r by omega]
    linear_combination
      (1 / 2 : ℚ) * (q : ℚ) ^ ((r + 1) * (2 * (m - r - 1) + 1)) * (q : ℚ) ^ r *
        (qBinom ((q : ℚ) ^ 2) m (r + 1) * hsq1 + hqstep - qBinom ((q : ℚ) ^ 2) (m - 1) r * hsq2) +
      (1 / 2 : ℚ) * ((q : ℚ) ^ m + (ε : ℚ) ^ m) * ((q : ℚ) ^ m - (ε : ℚ) ^ m) *
        qBinom ((q : ℚ) ^ 2) (m - 1) r * hp3

private lemma isLCD_span_unit_vec {K ι : Type*} [Field K] [Fintype ι] {v : ι → K}
    (hc : v ⬝ᵥ v ≠ 0) : (K ∙ v).IsLCD := by
  rw [isLCD_iff_forall]; intro x hx hdot
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  have h1 := hdot v (mem_span_singleton_self v)
  rw [dotProduct_smul, smul_eq_mul, mul_eq_zero] at h1
  rw [h1.resolve_right hc, zero_smul]

private lemma quadraticChar_span_unit_vec {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] {v : ι → K} {c : K} (hc : c ≠ 0) (hv : v ⬝ᵥ v = c) :
    (K ∙ v).euclideanSquareClass = quadraticChar K c := by
  have hv0 : v ≠ 0 := fun h0 ↦ hc (by rw [← hv, h0, zero_dotProduct])
  have hL := isLCD_span_unit_vec (by rw [hv]; exact hc)
  let G : Matrix (Fin 1) ι K := Matrix.of fun _ ↦ v
  have hGg : G.generatedBy = K ∙ v := by
    rw [Matrix.generatedBy_eq_span_rows]; ext x
    rw [mem_span_range_iff_exists_fun, mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, by simpa [G, Fin.sum_univ_one] using ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, by simpa [G, Fin.sum_univ_one] using ha⟩⟩
  have hdet : (G * Gᵀ).det = c := by rw [Matrix.det_fin_one, Matrix.mul_apply]; exact hv
  rw [← quadraticChar_det_mul_transpose_eq_euclideanSquareClass hL hGg
    (linearIndependent_unique_iff.mpr hv0), hdet]

private lemma sup_inf_dual_eq_self {K ι : Type*} [Field K] [Fintype ι]
    {C : Submodule K (ι → K)} {v : ι → K} (hvC : v ∈ C) (hv1 : v ⬝ᵥ v = 1) :
    K ∙ v ⊔ (C ⊓ (K ∙ v).euclideanDual) = C := by
  refine le_antisymm (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hvC)) inf_le_left) ?_
  intro x hxC; rw [show x = (x ⬝ᵥ v) • v + (x - (x ⬝ᵥ v) • v) by abel]
  refine add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
    (mem_sup_right ⟨sub_mem hxC (smul_mem C _ hvC), mem_euclideanDual_span.mpr ?_⟩)
  rintro _ rfl
  rw [dotProduct_sub, dotProduct_smul, hv1, smul_eq_mul, mul_one, dotProduct_comm, sub_self]

private lemma lcd_step_split_data {K ι : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] {k : ℕ} {χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    {C : Submodule K (ι → K)} (hdim : Module.finrank K C = k + 2) (hlcd : C.IsLCD)
    (hχC : C.euclideanSquareClass = χ) {v : ι → K} (hvC : v ∈ C) (hv1 : v ⬝ᵥ v = 1) :
    let D := C ⊓ (K ∙ v).euclideanDual
    D ≤ (K ∙ v).euclideanDual ∧ Module.finrank K D = k + 1 ∧ D.IsLCD ∧
      D.euclideanSquareClass = χ := by
  cases nonempty_fintype K; classical
  have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hv1, h0, zero_dotProduct])
  have hLlcd : (K ∙ v).IsLCD := isLCD_span_unit_vec (by rw [hv1]; exact one_ne_zero)
  have hdisj : Disjoint (K ∙ v) (C ⊓ (K ∙ v).euclideanDual) :=
    disjoint_iff.mpr (le_bot_iff.mp fun x ⟨hxL, hxD⟩ ↦ hLlcd.disjoint.le_bot ⟨hxL, hxD.2⟩)
  have hsup := sup_inf_dual_eq_self hvC hv1
  have hDdim : Module.finrank K ↥(C ⊓ (K ∙ v).euclideanDual) = k + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) (C ⊓ (K ∙ v).euclideanDual)
    rw [hsup, disjoint_iff.mp hdisj, finrank_bot, add_zero, hdim, finrank_span_singleton hv0]
      at hsum
    omega
  have hdetL : QuadraticForm.detSquareClass
      ((euclideanQuadraticForm K ι).restrict (K ∙ v)) = 1 := by
    rw [← euclideanSquareClass_of_isLCD hLlcd, quadraticChar_span_unit_vec one_ne_zero hv1, map_one]
  have hdetD : QuadraticForm.detSquareClass
      ((euclideanQuadraticForm K ι).restrict (C ⊓ (K ∙ v).euclideanDual)) = χ := by
    have h := detSquareClass_restrict_sup (span_le.mpr (Set.singleton_subset_iff.mpr hvC))
      inf_le_left hdisj hsup fun _ hx _ hy ↦ mem_euclideanDual.mp hy.2 _ hx
    rw [← euclideanSquareClass_of_isLCD hlcd, hχC, hdetL, one_mul] at h; exact h.symm
  have hDlcd : (C ⊓ (K ∙ v).euclideanDual).IsLCD := by
    rw [← nondegenerate_restrict_euclideanQuadraticForm_iff,
      ← QuadraticForm.detSquareClass_ne_zero_iff, hdetD]
    rcases hχ with rfl | rfl <;> decide
  exact ⟨inf_le_right, hDdim, hDlcd, (euclideanSquareClass_of_isLCD hDlcd).trans hdetD⟩

private lemma lcd_step_glue_data {K ι : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] [Fintype ι] {k : ℕ} {χ : ℤ} (hχ : χ = 1 ∨ χ = -1)
    {v : ι → K} (hv1 : v ⬝ᵥ v = 1) {D : Submodule K (ι → K)} (hDle : D ≤ (K ∙ v).euclideanDual)
    (hDdim : Module.finrank K D = k + 1) (hDlcd : D.IsLCD) (hDχ : D.euclideanSquareClass = χ) :
    let C := K ∙ v ⊔ D
    Module.finrank K C = k + 2 ∧ C.IsLCD ∧ C.euclideanSquareClass = χ := by
  cases nonempty_fintype K; classical
  have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hv1, h0, zero_dotProduct])
  have hLlcd : (K ∙ v).IsLCD := isLCD_span_unit_vec (by rw [hv1]; exact one_ne_zero)
  have hdisj : Disjoint (K ∙ v) D :=
    disjoint_iff.mpr (le_bot_iff.mp fun x ⟨hxL, hxD⟩ ↦ hLlcd.disjoint.le_bot ⟨hxL, hDle hxD⟩)
  have hCdim : Module.finrank K ↥(K ∙ v ⊔ D) = k + 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) D
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hv0, hDdim] at hsum
    omega
  have hdetL : QuadraticForm.detSquareClass
      ((euclideanQuadraticForm K ι).restrict (K ∙ v)) = 1 := by
    rw [← euclideanSquareClass_of_isLCD hLlcd, quadraticChar_span_unit_vec one_ne_zero hv1, map_one]
  have hdetC : QuadraticForm.detSquareClass
      ((euclideanQuadraticForm K ι).restrict (K ∙ v ⊔ D)) = χ := by
    rw [detSquareClass_restrict_sup le_sup_left le_sup_right hdisj rfl
      (fun _ hx _ hy ↦ mem_euclideanDual.mp (hDle hy) _ hx),
      hdetL, one_mul, ← euclideanSquareClass_of_isLCD hDlcd, hDχ]
  have hClcd : (K ∙ v ⊔ D).IsLCD := by
    rw [← nondegenerate_restrict_euclideanQuadraticForm_iff,
      ← QuadraticForm.detSquareClass_ne_zero_iff, hdetC]
    rcases hχ with rfl | rfl <;> decide
  exact ⟨hCdim, hClcd, (euclideanSquareClass_of_isLCD hClcd).trans hdetC⟩

private lemma natCard_submodules_le_perp_eq {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] (n' k : ℕ) (χ : ℤ) {v : Fin (n' + 1) → K} (hv1 : v ⬝ᵥ v = 1) :
    Nat.card {D : Submodule K (Fin (n' + 1) → K) //
        D ≤ (K ∙ v).euclideanDual ∧ Module.finrank K D = k + 1 ∧ D.IsLCD ∧
          D.euclideanSquareClass = χ} =
      Nat.card {C₀ : Submodule K (Fin n' → K) //
        Module.finrank K C₀ = k + 1 ∧ C₀.IsLCD ∧ C₀.euclideanSquareClass = χ} := by
  cases nonempty_fintype K; classical
  let L : Submodule K (Fin (n' + 1) → K) := K ∙ v
  have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hv1, h0, zero_dotProduct])
  have hLlcd : L.IsLCD := isLCD_span_unit_vec (by rw [hv1]; exact one_ne_zero)
  let Q := euclideanQuadraticForm K (Fin (n' + 1))
  let Q' := euclideanQuadraticForm K (Fin n')
  have hLd_dim : Module.finrank K L.euclideanDual = n' := by
    have h1 := L.finrank_add_finrank_euclideanDual
    rw [finrank_span_singleton hv0, Fintype.card_fin] at h1; omega
  have hLd_det : QuadraticForm.detSquareClass (Q.restrict L.euclideanDual) = 1 := by
    have hLχ : L.euclideanSquareClass = 1 := by
      rw [quadraticChar_span_unit_vec one_ne_zero hv1, map_one]
    rw [← euclideanSquareClass_of_isLCD hLlcd.euclideanDual, euclideanSquareClass_euclideanDual,
      hLχ, euclideanHull_eq_bot_iff_isLCD.mpr hLlcd, finrank_bot, pow_zero, mul_one]
  obtain ⟨iso⟩ := (QuadraticForm.equivalent_iff_finrank_eq_and_detSquareClass_eq
    (Q.restrict L.euclideanDual)
    (nondegenerate_restrict_euclideanQuadraticForm_iff.mpr hLlcd.euclideanDual)
    Q' (nondegenerate_euclideanQuadraticForm K (Fin n'))).mpr
    ⟨by rw [hLd_dim, Module.finrank_fin_fun],
      hLd_det.trans (detSquareClass_euclideanQuadraticForm K (Fin n')).symm⟩
  let f : (Fin n' → K) →ₗ[K] (Fin (n' + 1) → K) :=
    L.euclideanDual.subtype.comp iso.symm.toLinearEquiv.toLinearMap
  have hf_inj : Function.Injective f :=
    L.euclideanDual.injective_subtype.comp iso.symm.toLinearEquiv.injective
  have hf_iso : ∀ x : Fin n' → K, f x ⬝ᵥ f x = x ⬝ᵥ x := fun x ↦ by
    rw [← euclideanQuadraticForm_apply, ← euclideanQuadraticForm_apply]; exact iso.symm.map_app x
  have hf_dot : ∀ x y : Fin n' → K, f x ⬝ᵥ f y = x ⬝ᵥ y := fun x y ↦ by
    rw [← associated_euclideanQuadraticForm_apply, ← associated_euclideanQuadraticForm_apply,
      QuadraticMap.associated_apply, QuadraticMap.associated_apply]
    dsimp [QuadraticMap.polar]; simp only [euclideanQuadraticForm_apply, ← map_add, hf_iso]
  have hmap_lcd : ∀ D₀ : Submodule K (Fin n' → K), (D₀.map f).IsLCD ↔ D₀.IsLCD := fun D₀ ↦ by
    rw [isLCD_iff_forall, isLCD_iff_forall]
    refine ⟨fun h x hx hdot ↦ hf_inj (map_zero f ▸ h (f x) (mem_map_of_mem hx) fun y hy ↦ ?_),
      fun h y hy hdot ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := hy; rw [hf_dot]; exact hdot u hu
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [h x hx fun u hu ↦ by rw [← hf_dot]; exact hdot (f u) (mem_map_of_mem hu), map_zero]
  have hmap_sq : ∀ D₀ : Submodule K (Fin n' → K), D₀.IsLCD →
      (D₀.map f).euclideanSquareClass = D₀.euclideanSquareClass := fun D₀ hD₀ ↦ by
    rw [euclideanSquareClass_of_isLCD ((hmap_lcd D₀).mpr hD₀), euclideanSquareClass_of_isLCD hD₀]
    let eD : (Q'.restrict D₀).IsometryEquiv (Q.restrict (D₀.map f)) :=
      ⟨Submodule.equivMapOfInjective f hf_inj D₀, fun x ↦ by
        change Q (f x.1) = Q' x.1; simp only [Q, Q', euclideanQuadraticForm_apply, hf_iso]⟩
    exact (QuadraticForm.Equivalent.detSquareClass_eq ⟨eD⟩).symm
  have hf_comp : f.comp iso.toLinearEquiv.toLinearMap = L.euclideanDual.subtype := by
    ext x; simp [f]
  let eqv : {C₀ : Submodule K (Fin n' → K) //
        Module.finrank K C₀ = k + 1 ∧ C₀.IsLCD ∧ C₀.euclideanSquareClass = χ} ≃
      {D : Submodule K (Fin (n' + 1) → K) //
        D ≤ L.euclideanDual ∧ Module.finrank K D = k + 1 ∧ D.IsLCD ∧
          D.euclideanSquareClass = χ} :=
    { toFun := fun C₀ ↦ ⟨C₀.1.map f, fun _ ⟨x, _, hx⟩ ↦ hx ▸ (iso.symm x).2,
        (Submodule.equivMapOfInjective f hf_inj C₀.1).finrank_eq.symm.trans C₀.2.1,
        (hmap_lcd C₀.1).mpr C₀.2.2.1, (hmap_sq C₀.1 C₀.2.2.1).trans C₀.2.2.2⟩
      invFun := fun D ↦
        let D₀ : Submodule K (Fin n' → K) :=
          (D.1.comap L.euclideanDual.subtype).map iso.toLinearEquiv.toLinearMap
        have hD₀_map : D₀.map f = D.1 := by
          rw [← Submodule.map_comp, hf_comp,
            Submodule.map_comap_eq_self (L.euclideanDual.range_subtype.symm ▸ D.2.1)]
        have hD₀_lcd : D₀.IsLCD := (hmap_lcd D₀).mp (hD₀_map.symm ▸ D.2.2.2.1)
        ⟨D₀, by rw [(Submodule.equivMapOfInjective f hf_inj D₀).finrank_eq, hD₀_map, D.2.2.1],
          hD₀_lcd, (hmap_sq D₀ hD₀_lcd).symm.trans (hD₀_map.symm ▸ D.2.2.2.2)⟩
      left_inv := fun C₀ ↦ Subtype.ext <| by
        apply Submodule.map_injective_of_injective hf_inj
        rw [← Submodule.map_comp, hf_comp, Submodule.map_comap_eq_self
          (L.euclideanDual.range_subtype.symm ▸ fun _ ⟨x, _, hx⟩ ↦ hx ▸ (iso.symm x).2)]
      right_inv := fun D ↦ Subtype.ext <| by
        change ((D.1.comap L.euclideanDual.subtype).map iso.toLinearEquiv.toLinearMap).map f = D.1
        rw [← Submodule.map_comp, hf_comp,
          Submodule.map_comap_eq_self (L.euclideanDual.range_subtype.symm ▸ D.2.1)] }
  exact (Nat.card_congr eqv).symm

private lemma natCard_isLCD_and_euclideanSquareClass_fin {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] :
    ∀ (k n : ℕ) (χ : ℤ), k ≤ n → (χ = 1 ∨ χ = -1) →
      (Nat.card {C : Submodule K (Fin n → K) //
          Module.finrank K C = k ∧ C.IsLCD ∧ C.euclideanSquareClass = χ} : ℚ) =
        lcdTypedMass (Nat.card K) (quadraticChar K (-1)) n k χ
  | 0, n, χ, _, _ => by
    rw [lcdTypedMass_def]; simp only [↓reduceIte]
    split_ifs with hχ
    · subst hχ
      have _ : Unique {C : Submodule K (Fin n → K) //
          Module.finrank K C = 0 ∧ C.IsLCD ∧ C.euclideanSquareClass = 1} :=
        { default := ⟨⊥, finrank_bot K _, isLCD_bot,
            euclideanSquareClass_of_isSelfOrthogonal isSelfOrthogonal_bot⟩
          uniq := fun C ↦ Subtype.ext (Submodule.finrank_eq_zero.mp C.2.1) }
      rw [Nat.card_unique, Nat.cast_one]
    · have : IsEmpty {C : Submodule K (Fin n → K) //
          Module.finrank K C = 0 ∧ C.IsLCD ∧ C.euclideanSquareClass = χ} :=
        ⟨fun C ↦ hχ (by
          rw [← C.2.2.2, Submodule.finrank_eq_zero.mp C.2.1,
            euclideanSquareClass_of_isSelfOrthogonal isSelfOrthogonal_bot])⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  | 1, n, χ, h1n, hχ => by
    have hring : ringChar K ≠ 2 := fun h ↦ not_ringChar_dvd_of_invertible (R := K) (t := 2) h.dvd
    obtain ⟨c, hc0, hcχ⟩ : ∃ c : K, c ≠ 0 ∧ quadraticChar K c = χ := by
      rcases hχ with rfl | rfl
      · exact ⟨1, one_ne_zero, map_one _⟩
      · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hring
        exact ⟨a, fun h0 ↦ ha (h0 ▸ IsSquare.zero), quadraticChar_neg_one_iff_not_isSquare.mpr ha⟩
    let S₁ := {C : Submodule K (Fin n → K) //
      Module.finrank K C = 1 ∧ C.IsLCD ∧ C.euclideanSquareClass = χ}
    let Vc := {v : Fin n → K // v ⬝ᵥ v = c}
    let P := {p : S₁ × Vc // p.2.1 ∈ p.1.1}
    have heqv : P ≃ Vc :=
      { toFun := fun p ↦ p.1.2
        invFun := fun v ↦
          have hv0 : v.1 ≠ 0 := fun h0 ↦ hc0 (by rw [← v.2, h0, zero_dotProduct])
          ⟨(⟨K ∙ v.1, finrank_span_singleton hv0, isLCD_span_unit_vec (by rw [v.2]; exact hc0),
              (quadraticChar_span_unit_vec hc0 v.2).trans hcχ⟩, v), mem_span_singleton_self v.1⟩
        left_inv := fun ⟨⟨⟨C, hdim, hlcd, hχC⟩, ⟨v, hvc⟩⟩, hvC⟩ ↦ Subtype.ext <| by
          have hv0 : v ≠ 0 := fun h0 ↦ hc0 (by rw [← hvc, h0, zero_dotProduct])
          have hspan : K ∙ v = C := Submodule.eq_of_le_of_finrank_eq
            (span_le.mpr (Set.singleton_subset_iff.mpr hvC))
            (by rw [finrank_span_singleton hv0, hdim])
          exact Prod.ext (Subtype.ext hspan) rfl
        right_inv := fun _ ↦ rfl }
    have heqP : P ≃ Σ C : S₁, {v : C.1 // (euclideanQuadraticForm K (Fin n)).restrict C.1 v = c} :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨⟨p.1.2.1, p.2⟩,
          by rw [QuadraticMap.restrict_apply, euclideanQuadraticForm_apply]; exact p.1.2.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, ⟨p.2.1.1, by
          have h := p.2.2
          rwa [QuadraticMap.restrict_apply, euclideanQuadraticForm_apply] at h⟩), p.2.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard_P : (Nat.card P : ℚ) = (Nat.card S₁ : ℚ) * 2 := by
      have : Finite P := Finite.of_equiv Vc heqv.symm
      have : Fintype S₁ := Fintype.ofFinite S₁
      rw [Nat.card_congr heqP, Nat.card_sigma, Nat.cast_sum]
      have hfib : ∀ C : S₁,
          (Nat.card {v : C.1 // (euclideanQuadraticForm K (Fin n)).restrict C.1 v = c} : ℚ) = 2 :=
        fun C ↦ by
          have h1 := natCard_fiber_eq_qFiberCount ((euclideanQuadraticForm K (Fin n)).restrict C.1)
            (nondegenerate_restrict_euclideanQuadraticForm_iff.mpr C.2.2.1) (by omega) hc0
          rw [C.2.1, ← euclideanSquareClass_of_isLCD C.2.2.1, C.2.2.2, hcχ] at h1
          dsimp only [qFiberCount] at h1
          simp only [Nat.one_mod, ↓reduceIte, Nat.sub_self, show 1 / 2 = 0 from rfl,
            pow_zero, mul_one] at h1
          have hχ2 : (χ : ℚ) ^ 2 = 1 := by rcases hχ with rfl | rfl <;> norm_num
          linear_combination h1 + hχ2
      rw [Finset.sum_congr rfl fun C _ ↦ hfib C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
    have hcard_Vc : (Nat.card Vc : ℚ) =
        qFiberCount (Nat.card K) (quadraticChar K (-1)) n 1 χ := by
      have h := natCard_fiber_eq_qFiberCount (euclideanQuadraticForm K (Fin n))
        (nondegenerate_euclideanQuadraticForm K (Fin n))
        (by rw [Module.finrank_fin_fun]; omega) hc0
      rw [Module.finrank_fin_fun, detSquareClass_euclideanQuadraticForm, hcχ] at h
      simpa [Vc] using h
    have h2S : (Nat.card S₁ : ℚ) * 2 = qFiberCount (Nat.card K) (quadraticChar K (-1)) n 1 χ := by
      rw [← hcard_P, Nat.card_congr heqv, hcard_Vc]
    rw [lcdTypedMass_def]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm1 : 1 ≤ m := by omega
      simp only [Nat.one_ne_zero, show ¬ (m + m < 1) by omega, Nat.one_mod,
        show (m + m) % 2 = 0 by omega, and_self, ↓reduceIte, Nat.sub_self, Nat.zero_div,
        qBinom_zero_right, mul_one, show (m + m) / 2 = m by omega,
        show (1 * (m + m - 1) - 1) / 2 = m - 1 by omega]
      dsimp only [qFiberCount] at h2S
      simp only [show (m + m) % 2 = 0 by omega, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte,
        show (m + m) / 2 = m by omega, Int.cast_one, one_mul] at h2S
      have hp : (Nat.card K : ℚ) ^ (m + m - 1) =
          (Nat.card K : ℚ) ^ m * (Nat.card K : ℚ) ^ (m - 1) :=
        (pow_add_div_two_eq (show m + (m - 1) = m + m - 1 by omega)).symm
      rw [hp] at h2S; linarith
    · simp only [Nat.one_ne_zero, show ¬ (2 * m + 1 < 1) by omega, Nat.one_mod,
        show (2 * m + 1) % 2 = 1 by omega, and_self, and_false, ↓reduceIte,
        Nat.sub_self, Nat.zero_div, qBinom_zero_right, mul_one,
        show (2 * m + 1 - 1) / 2 = m by omega, show 1 * (2 * m + 1 - 1) / 2 = m by omega]
      dsimp only [qFiberCount] at h2S
      simp only [show (2 * m + 1) % 2 = 1 by omega, ↓reduceIte,
        show (2 * m + 1) / 2 = m by omega, Int.cast_one, one_mul] at h2S
      have hp : (Nat.card K : ℚ) ^ (2 * m + 1 - 1) =
          (Nat.card K : ℚ) ^ m * (Nat.card K : ℚ) ^ m :=
        (pow_add_div_two_eq (show m + m = 2 * m + 1 - 1 by omega)).symm
      rw [hp] at h2S; linarith
  | k + 2, n, χ, hk2n, hχ => by
    have hn1 : 1 ≤ n := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn1).symm⟩
    let Sk1 := {C : Submodule K (Fin (n' + 1) → K) //
      Module.finrank K C = k + 2 ∧ C.IsLCD ∧ C.euclideanSquareClass = χ}
    let V1 := {v : Fin (n' + 1) → K // v ⬝ᵥ v = 1}
    let P := {p : Sk1 × V1 // p.2.1 ∈ p.1.1}
    have heqP : P ≃ Σ C : Sk1,
        {v : C.1 // (euclideanQuadraticForm K (Fin (n' + 1))).restrict C.1 v = 1} :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨⟨p.1.2.1, p.2⟩,
          by rw [QuadraticMap.restrict_apply, euclideanQuadraticForm_apply]; exact p.1.2.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, ⟨p.2.1.1, by
          have h := p.2.2
          rwa [QuadraticMap.restrict_apply, euclideanQuadraticForm_apply] at h⟩), p.2.1.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hP_left : (Nat.card P : ℚ) =
        (Nat.card Sk1 : ℚ) * qFiberCount (Nat.card K) (quadraticChar K (-1)) (k + 2) χ 1 := by
      have : Fintype Sk1 := Fintype.ofFinite Sk1
      rw [Nat.card_congr heqP, Nat.card_sigma, Nat.cast_sum]
      have hfib : ∀ C : Sk1,
          (Nat.card {v : C.1 // (euclideanQuadraticForm K (Fin (n' + 1))).restrict C.1 v = 1} : ℚ) =
            qFiberCount (Nat.card K) (quadraticChar K (-1)) (k + 2) χ 1 := fun C ↦ by
        have h := natCard_fiber_eq_qFiberCount
          ((euclideanQuadraticForm K (Fin (n' + 1))).restrict C.1)
          (nondegenerate_restrict_euclideanQuadraticForm_iff.mpr C.2.2.1)
          (by rw [C.2.1]; omega) one_ne_zero
        rwa [C.2.1, ← euclideanSquareClass_of_isLCD C.2.2.1, C.2.2.2, map_one] at h
      rw [Finset.sum_congr rfl fun C _ ↦ hfib C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
    let P' := Σ v : V1,
      {D : Submodule K (Fin (n' + 1) → K) //
        D ≤ (K ∙ v.1).euclideanDual ∧ Module.finrank K D = k + 1 ∧ D.IsLCD ∧
          D.euclideanSquareClass = χ}
    have hPP' : P ≃ P' :=
      { toFun := fun ⟨⟨⟨C, hdim, hlcd, hχC⟩, ⟨v, hv1⟩⟩, hvC⟩ ↦
          ⟨⟨v, hv1⟩, ⟨C ⊓ (K ∙ v).euclideanDual,
            lcd_step_split_data hχ hdim hlcd hχC hvC hv1⟩⟩
        invFun := fun ⟨⟨v, hv1⟩, ⟨D, hDle, hDdim, hDlcd, hDχ⟩⟩ ↦
          ⟨(⟨K ∙ v ⊔ D, lcd_step_glue_data hχ hv1 hDle hDdim hDlcd hDχ⟩, ⟨v, hv1⟩),
            mem_sup_left (mem_span_singleton_self v)⟩
        left_inv := fun ⟨⟨⟨C, hdim, hlcd, hχC⟩, ⟨v, hv1⟩⟩, hvC⟩ ↦ Subtype.ext <|
          Prod.ext (Subtype.ext (sup_inf_dual_eq_self hvC hv1)) rfl
        right_inv := fun ⟨⟨v, hv1⟩, ⟨D, hDle, hDdim, hDlcd, hDχ⟩⟩ ↦ by
          have hinf : (K ∙ v ⊔ D) ⊓ (K ∙ v).euclideanDual = D := by
            refine le_antisymm ?_ (le_inf le_sup_right hDle)
            rintro x ⟨hx_sup, hx_dual⟩
            obtain ⟨u, hu, d, hd, rfl⟩ := mem_sup.mp hx_sup
            obtain ⟨a, rfl⟩ := mem_span_singleton.mp hu
            have ha0 : a = 0 := by
              have h1 := mem_euclideanDual.mp hx_dual v (mem_span_singleton_self v)
              have h2 := mem_euclideanDual.mp (hDle hd) v (mem_span_singleton_self v)
              rw [dotProduct_add, dotProduct_smul, hv1, h2, smul_eq_mul, mul_one, add_zero] at h1
              exact h1
            simpa [ha0] using hd
          exact Sigma.ext rfl (by simp [hinf]) }
    have hP_right : (Nat.card P : ℚ) =
        qFiberCount (Nat.card K) (quadraticChar K (-1)) (n' + 1) 1 1 *
          (Nat.card {C₀ : Submodule K (Fin n' → K) //
            Module.finrank K C₀ = k + 1 ∧ C₀.IsLCD ∧ C₀.euclideanSquareClass = χ} : ℚ) := by
      have : Fintype V1 := Fintype.ofFinite V1
      rw [Nat.card_congr hPP', Nat.card_sigma, Nat.cast_sum]
      have hV1 : (Nat.card V1 : ℚ) =
          qFiberCount (Nat.card K) (quadraticChar K (-1)) (n' + 1) 1 1 := by
        have h := natCard_fiber_eq_qFiberCount (euclideanQuadraticForm K (Fin (n' + 1)))
          (nondegenerate_euclideanQuadraticForm K (Fin (n' + 1)))
          (by rw [Module.finrank_fin_fun]; omega) one_ne_zero
        rw [Module.finrank_fin_fun, detSquareClass_euclideanQuadraticForm, map_one] at h
        simpa [V1] using h
      have hinner : ∀ v : V1,
          (Nat.card {D : Submodule K (Fin (n' + 1) → K) //
              D ≤ (K ∙ v.1).euclideanDual ∧ Module.finrank K D = k + 1 ∧ D.IsLCD ∧
                D.euclideanSquareClass = χ} : ℚ) =
            Nat.card {C₀ : Submodule K (Fin n' → K) //
              Module.finrank K C₀ = k + 1 ∧ C₀.IsLCD ∧ C₀.euclideanSquareClass = χ} :=
        fun v ↦ congrArg ((↑) : ℕ → ℚ) (natCard_submodules_le_perp_eq n' k χ v.2)
      rw [Finset.sum_congr rfl fun v _ ↦ hinner v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, hV1]
    have hIH := natCard_isLCD_and_euclideanSquareClass_fin (K := K) (k + 1) n' χ (by omega) hχ
    have hstep := lcdTypedMass_step_eq (q := Nat.card K) (n := n' + 1) (k := k + 1)
      (ε := quadraticChar K (-1)) (χ := χ) (FiniteField.three_le_natCard (K := K))
      (by omega) (by omega) (quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)) hχ
    rw [Nat.add_sub_cancel] at hstep
    have hpos : 0 < qFiberCount (Nat.card K) (quadraticChar K (-1)) (k + 2) χ 1 :=
      qFiberCount_pos (FiniteField.three_le_natCard (K := K)) (by omega)
        (quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero)) hχ (Or.inl rfl)
    apply mul_right_cancel₀ (ne_of_gt hpos)
    rw [← hP_left, hP_right, hIH, hstep]

/-- **Carlet–Mesnager–Tang–Qi Typed LCD Mass Formula** ([CMTQ19, Thms. 25 & 31]): over a finite
field $K$ with $2 \in K^\times$, for $k \le |\iota|$ and $\chi \in \{1, -1\}$, the number of
$k$-dimensional LCD codes in $K^\iota$ with Euclidean square class $\chi$ equals
`lcdTypedMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k χ`. -/
theorem natCard_isLCD_and_euclideanSquareClass_eq {K ι : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] [Fintype ι] {k : ℕ} (hk : k ≤ Fintype.card ι)
    {χ : ℤ} (hχ : χ = 1 ∨ χ = -1) :
    (Nat.card {C : Submodule K (ι → K) //
        Module.finrank K C = k ∧ C.IsLCD ∧ C.euclideanSquareClass = χ} : ℚ) =
      lcdTypedMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k χ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ := TauCeti.signedEquiv (R := K) (1 : ι → ℤˣ) e
  have hmap : ∀ D : Submodule K (Fin (Fintype.card ι) → K),
      (D.map φ.symm.toLinearMap).map φ.toLinearMap = D := fun D ↦ by
    rw [← Submodule.map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, Submodule.map_id]
  have heqv : {C : Submodule K (ι → K) //
      Module.finrank K C = k ∧ C.IsLCD ∧ C.euclideanSquareClass = χ} ≃
      {C : Submodule K (Fin (Fintype.card ι) → K) //
        Module.finrank K C = k ∧ C.IsLCD ∧ C.euclideanSquareClass = χ} :=
    { toFun := fun C ↦ ⟨C.1.map φ.toLinearMap,
        by rw [φ.finrank_map_eq, C.2.1],
        by rw [← euclideanHull_eq_bot_iff_isLCD, euclideanHull_map_signedEquiv,
            euclideanHull_eq_bot_iff_isLCD.mpr C.2.2.1, Submodule.map_bot],
        (euclideanSquareClass_map_signedEquiv 1 e C.1).trans C.2.2.2⟩
      invFun := fun D ↦ ⟨D.1.map φ.symm.toLinearMap,
        by rw [φ.symm.finrank_map_eq, D.2.1],
        by
          rw [← euclideanHull_eq_bot_iff_isLCD]
          apply Submodule.map_injective_of_injective φ.injective
          rw [← euclideanHull_map_signedEquiv, hmap D.1, Submodule.map_bot,
            euclideanHull_eq_bot_iff_isLCD.mpr D.2.2.1],
        by rw [← euclideanSquareClass_map_signedEquiv 1 e, hmap D.1, D.2.2.2]⟩
      left_inv := fun C ↦ Subtype.ext <| by
        change (C.1.map φ.toLinearMap).map φ.symm.toLinearMap = C.1
        rw [← Submodule.map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, Submodule.map_id]
      right_inv := fun D ↦ Subtype.ext (hmap D.1) }
  rw [Nat.card_congr heqv]
  exact natCard_isLCD_and_euclideanSquareClass_fin k (Fintype.card ι) χ hk hχ

/-- Summing `Submodule.lcdTypedMass` over $\chi \in \{1, -1\}$ equals `Submodule.lcdMass`. -/
theorem lcdTypedMass_pos_add_neg {q n k : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hk : k ≤ n)
    (hε : ε = 1 ∨ ε = -1) :
    lcdTypedMass q ε n k 1 + lcdTypedMass q ε n k (-1) = lcdMass q ε n k := by
  have hε2 := sign_pow_sq_one hε
  dsimp only [lcdTypedMass, lcdMass]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.not_lt_zero, Nat.zero_mod, zero_ne_one, false_and, ↓reduceIte, zero_mul,
      Nat.zero_div, pow_zero, qBinom_zero_right, mul_one, add_zero, show (-1 : ℤ) ≠ 1 by decide]
    split_ifs <;> rfl
  · simp only [hk0, show ¬ (n < k) by omega, ↓reduceIte]
    split_ifs with h1 h2 h3
    · ring
    · have hexp : k * (n - k) / 2 + (n - k) / 2 = (k + 1) * (n - k) / 2 := by
        obtain ⟨a, ha⟩ : ∃ a, n - k = 2 * a := ⟨(n - k) / 2, by omega⟩
        have h1' : (k + 1) * (2 * a) = 2 * ((k + 1) * a) := by ring
        have h2' : k * (2 * a) = 2 * (k * a) := by ring
        rw [ha, h1', h2', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega),
          Nat.mul_div_right _ (by omega)]; ring
      have hpow : (q : ℚ) ^ (k * (n - k) / 2) * (q : ℚ) ^ ((n - k) / 2) =
          (q : ℚ) ^ ((k + 1) * (n - k) / 2) := pow_add_div_two_eq hexp
      push_cast; linear_combination qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) ((k - 1) / 2) * hpow
    · have hexp : k * (n - k) / 2 + k / 2 = k * (n - k + 1) / 2 := by
        obtain ⟨a, ha⟩ : ∃ a, k = 2 * a := ⟨k / 2, by omega⟩
        have h1' : 2 * a * (n - 2 * a) = 2 * (a * (n - 2 * a)) := by ring
        have h2' : 2 * a * (n - 2 * a + 1) = 2 * (a * (n - 2 * a + 1)) := by ring
        rw [ha, h1', h2', Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega),
          Nat.mul_div_right _ (by omega)]; ring
      have hpow : (q : ℚ) ^ (k * (n - k) / 2) * (q : ℚ) ^ (k / 2) =
          (q : ℚ) ^ (k * (n - k + 1) / 2) := pow_add_div_two_eq hexp
      push_cast; linear_combination qBinom ((q : ℚ) ^ 2) ((n - 1) / 2) (k / 2) * hpow
    · have hm : k / 2 + (n - k) / 2 = n / 2 := by omega
      have hqadd : (q : ℚ) ^ (k / 2) * (q : ℚ) ^ ((n - k) / 2) = (q : ℚ) ^ (n / 2) :=
        pow_add_div_two_eq hm
      have hεadd : (ε : ℚ) ^ (k / 2) * (ε : ℚ) ^ ((n - k) / 2) = (ε : ℚ) ^ (n / 2) :=
        pow_add_div_two_eq hm
      have hden : (q : ℚ) ^ (n / 2) + (ε : ℚ) ^ (n / 2) ≠ 0 :=
        q_pow_add_sign_ne_zero hq (by omega) (sign_pow_pm_one hε (n / 2))
      have hq_ne : (q : ℚ) ^ (k * (n - k) / 2) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))
      push_cast; field_simp [hden, hq_ne]
      linear_combination 2 * qBinom ((q : ℚ) ^ 2) (n / 2) (k / 2) * (hqadd + hεadd)

/-- **Carlet–Mesnager–Tang–Qi Total LCD Mass Formula** ([CMTQ19, Thm. 31 & Cor. 32]): over a finite
field $K$ with $2 \in K^\times$, for $k \le |\iota|$, the total number of $k$-dimensional LCD codes
in $K^\iota$ equals `lcdMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k`. -/
theorem natCard_isLCD_eq {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] [Fintype ι] {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (Nat.card {C : Submodule K (ι → K) // Module.finrank K C = k ∧ C.IsLCD} : ℚ) =
      lcdMass (Nat.card K) (quadraticChar K (-1)) (Fintype.card ι) k := by
  classical
  let S := {C : Submodule K (ι → K) // Module.finrank K C = k ∧ C.IsLCD}
  have hsplit : Nat.card S =
      Nat.card {C : S // C.1.euclideanSquareClass = 1} +
        Nat.card {C : S // ¬ C.1.euclideanSquareClass = 1} := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl (fun C : S ↦ C.1.euclideanSquareClass = 1))).symm
  have heq₁ : {C : S // C.1.euclideanSquareClass = 1} ≃
      {C : Submodule K (ι → K) //
        Module.finrank K C = k ∧ C.IsLCD ∧ C.euclideanSquareClass = 1} :=
    { toFun := fun C ↦ ⟨C.1.1, C.1.2.1, C.1.2.2, C.2⟩
      invFun := fun C ↦ ⟨⟨C.1, C.2.1, C.2.2.1⟩, C.2.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have heq₂ : {C : S // ¬ C.1.euclideanSquareClass = 1} ≃
      {C : Submodule K (ι → K) //
        Module.finrank K C = k ∧ C.IsLCD ∧ C.euclideanSquareClass = -1} :=
    { toFun := fun C ↦ ⟨C.1.1, C.1.2.1, C.1.2.2,
        (euclideanSquareClass_eq_one_or_neg_one C.1.1).resolve_left C.2⟩
      invFun := fun C ↦ ⟨⟨C.1, C.2.1, C.2.2.1⟩, by rw [C.2.2.2]; decide⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  change (Nat.card S : ℚ) = _
  rw [hsplit, Nat.cast_add, Nat.card_congr heq₁, Nat.card_congr heq₂,
    natCard_isLCD_and_euclideanSquareClass_eq hk (Or.inl rfl),
    natCard_isLCD_and_euclideanSquareClass_eq hk (Or.inr rfl),
    lcdTypedMass_pos_add_neg (FiniteField.three_le_natCard (K := K)) hk
      (quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero))]

end LCDMassFormula

section ConcreteWitnesses

/-- Over $\mathbb{F}_3$, there are $9$ one-dimensional LCD codes in $\mathbb{F}_3^3$, splitting as
$3$ of square class $+1$ and $6$ of square class $-1$. -/
theorem natCard_isLCD_zmod_three_fin_three_one :
    let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
    Nat.card {C : Submodule (ZMod 3) (Fin 3 → ZMod 3) //
        Module.finrank (ZMod 3) C = 1 ∧ C.IsLCD} = 9 ∧
      Nat.card {C : Submodule (ZMod 3) (Fin 3 → ZMod 3) //
        Module.finrank (ZMod 3) C = 1 ∧ C.IsLCD ∧ C.euclideanSquareClass = 1} = 3 ∧
      Nat.card {C : Submodule (ZMod 3) (Fin 3 → ZMod 3) //
        Module.finrank (ZMod 3) C = 1 ∧ C.IsLCD ∧ C.euclideanSquareClass = -1} = 6 := by
  let _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  dsimp only
  have hε : quadraticChar (ZMod 3) (-1) = -1 := by decide
  have ht := natCard_isLCD_eq (K := ZMod 3) (ι := Fin 3) (k := 1) (by decide)
  have hp := natCard_isLCD_and_euclideanSquareClass_eq (K := ZMod 3) (ι := Fin 3) (k := 1)
    (by decide) (χ := 1) (Or.inl rfl)
  have hm := natCard_isLCD_and_euclideanSquareClass_eq (K := ZMod 3) (ι := Fin 3) (k := 1)
    (by decide) (χ := -1) (Or.inr rfl)
  rw [Nat.card_zmod, Fintype.card_fin, hε] at ht hp hm
  rw [show lcdMass 3 (-1) 3 1 = 9 by rw [lcdMass_def]; norm_num [qBinom_zero_right]] at ht
  rw [show lcdTypedMass 3 (-1) 3 1 1 = 3 by
    rw [lcdTypedMass_def]; norm_num [qBinom_zero_right]] at hp
  rw [show lcdTypedMass 3 (-1) 3 1 (-1) = 6 by
    rw [lcdTypedMass_def]; norm_num [qBinom_zero_right]] at hm
  exact ⟨by exact_mod_cast ht, by exact_mod_cast hp, by exact_mod_cast hm⟩

/-- Over $\mathbb{F}_5$, there are $4$ one-dimensional LCD codes in $\mathbb{F}_5^2$, splitting as
$2$ of square class $+1$ and $2$ of square class $-1$. -/
theorem natCard_isLCD_zmod_five_fin_two_one :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
    Nat.card {C : Submodule (ZMod 5) (Fin 2 → ZMod 5) //
        Module.finrank (ZMod 5) C = 1 ∧ C.IsLCD} = 4 ∧
      Nat.card {C : Submodule (ZMod 5) (Fin 2 → ZMod 5) //
        Module.finrank (ZMod 5) C = 1 ∧ C.IsLCD ∧ C.euclideanSquareClass = 1} = 2 ∧
      Nat.card {C : Submodule (ZMod 5) (Fin 2 → ZMod 5) //
        Module.finrank (ZMod 5) C = 1 ∧ C.IsLCD ∧ C.euclideanSquareClass = -1} = 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  dsimp only
  have hε : quadraticChar (ZMod 5) (-1) = 1 := by decide
  have ht := natCard_isLCD_eq (K := ZMod 5) (ι := Fin 2) (k := 1) (by decide)
  have hp := natCard_isLCD_and_euclideanSquareClass_eq (K := ZMod 5) (ι := Fin 2) (k := 1)
    (by decide) (χ := 1) (Or.inl rfl)
  have hm := natCard_isLCD_and_euclideanSquareClass_eq (K := ZMod 5) (ι := Fin 2) (k := 1)
    (by decide) (χ := -1) (Or.inr rfl)
  rw [Nat.card_zmod, Fintype.card_fin, hε] at ht hp hm
  rw [show lcdMass 5 1 2 1 = 4 by rw [lcdMass_def]; norm_num [qBinom_zero_right]] at ht
  rw [show lcdTypedMass 5 1 2 1 1 = 2 by
    rw [lcdTypedMass_def]; norm_num [qBinom_zero_right]] at hp
  rw [show lcdTypedMass 5 1 2 1 (-1) = 2 by
    rw [lcdTypedMass_def]; norm_num [qBinom_zero_right]] at hm
  exact ⟨by exact_mod_cast ht, by exact_mod_cast hp, by exact_mod_cast hm⟩

end ConcreteWitnesses

end Submodule

end
