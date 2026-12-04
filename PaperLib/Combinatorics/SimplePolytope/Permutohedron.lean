module

public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Permutohedron γ-Polynomials, Buchstaber's Differential Recursion, and Eulerian Polynomials

This module develops the $\gamma$-numbers and $\gamma$-polynomials of the $n$-dimensional
permutohedron $Pe^n$, Buchstaber's differential recursion, positivity of $\gamma_i(Pe^n)$ (Gal's
conjecture for permutohedra), Frobenius's differential recurrence for the $(n + 1)$-st Eulerian
polynomial, and the exact $\gamma$-basis expansion identifying
$\sum_{i=0}^{\lfloor n/2 \rfloor} \gamma_i(Pe^n) t^i (1 + t)^{n - 2i}$ with the Eulerian
polynomial $A_{n+1}(t)$.

## Main declarations

- `permutohedronGamma`, `permutohedronGamma_eq_zero_of_gt`, `permutohedronGamma_pos`,
  `permutohedronGamma_nonneg`, `permutohedronGamma_eq_zero_iff`, `permutohedronGamma_pos_iff`,
  `permutohedronGamma_one_eq`: the permutohedron $\gamma$-vector $\gamma_i(Pe^n)$ defined via the
  Buchstaber--Foata--Strehl recurrence in $\mathbb{Z}$, vanishing for $i > \lfloor n/2 \rfloor$,
  strict positivity for $0 \le i \le \lfloor n/2 \rfloor$, and closed form at $i = 1$.
- `permutohedronGammaPoly`, `coeff_permutohedronGammaPoly`, `coeff_permutohedronGammaPoly_nonneg`,
  `natDegree_permutohedronGammaPoly`, `permutohedronGammaPoly_zero`, `permutohedronGammaPoly_one`,
  `permutohedronGammaPoly_two`, `permutohedronGammaPoly_three`, `permutohedronGammaPoly_succ`: the
  univariate $\gamma$-polynomial $\gamma(Pe^n)(\tau) \in \mathbb{Z}[\tau]$, low-dimensional
  evaluations ($0 \le n \le 4$), and Buchstaber's differential recursion.
- `permutohedronEulerianPoly`, `permutohedronEulerianPoly_eq_eulerianPoly`,
  `permutohedronEulerianPoly_eq_sum_perm_descentCount`, `permutohedronEulerianPoly_succ`: the
  $(n + 1)$-st Eulerian polynomial $A_{n+1}(t) \in \mathbb{Z}[t]$ built on `Nat.eulerianNumber`,
  its bridge to `Equiv.Perm.eulerianPoly` and permutation descent/excedance counts, and
  Frobenius's differential recurrence.
- `sum_permutohedronGamma_mul_X_pow_mul_one_add_X_pow`, `sum_permutohedronGamma_mul_two_pow`:
  the exact $\gamma$-basis expansion of `permutohedronEulerianPoly n` and the $(n + 1)!$
  specialization at $t = 1$.
-/

@[expose] public section

/-! ### Permutohedron γ-numbers and Buchstaber–Foata–Strehl positivity -/

section PermutohedronGamma

/-- The $i$-th $\gamma$-number $\gamma_i(Pe^n) \in \mathbb{Z}$ of the $n$-dimensional
permutohedron $Pe^n$, defined recursively via the Buchstaber--Foata--Strehl recurrence
$\gamma_0(Pe^n) = 1$, $\gamma_{i+1}(Pe^0) = 0$, and
$\gamma_{i+1}(Pe^{n+1}) = (i + 2)\gamma_{i+1}(Pe^n) + 2(n - 2i)\gamma_i(Pe^n)$. -/
def permutohedronGamma : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, i + 1 =>
      (i + 2 : ℤ) * permutohedronGamma n (i + 1) +
        2 * ((n : ℤ) - 2 * i) * permutohedronGamma n i

/-- Base value $\gamma_0(Pe^0) = 1$. -/
theorem permutohedronGamma_zero_zero : permutohedronGamma 0 0 = 1 := rfl

/-- Boundary evaluation $\gamma_0(Pe^{n+1}) = 1$. -/
theorem permutohedronGamma_succ_zero (n : ℕ) : permutohedronGamma (n + 1) 0 = 1 := rfl

/-- Constant-term evaluation $\gamma_0(Pe^n) = 1$ for every $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem permutohedronGamma_zero_right (n : ℕ) : permutohedronGamma n 0 = 1 := by
  cases n <;> rfl

/-- Boundary vanishing $\gamma_{i+1}(Pe^0) = 0$ for every $i \in \mathbb{N}$. -/
@[simp, grind =]
theorem permutohedronGamma_zero_succ (i : ℕ) : permutohedronGamma 0 (i + 1) = 0 := rfl

/-- Buchstaber--Foata--Strehl recurrence for permutohedron $\gamma$-numbers:
$\gamma_{i+1}(Pe^{n+1}) = (i + 2)\gamma_{i+1}(Pe^n) + 2(n - 2i)\gamma_i(Pe^n)$. -/
theorem permutohedronGamma_succ_succ (n i : ℕ) :
    permutohedronGamma (n + 1) (i + 1) =
      (i + 2 : ℤ) * permutohedronGamma n (i + 1) +
        2 * ((n : ℤ) - 2 * i) * permutohedronGamma n i := rfl

/-- Vanishing above half the dimension: for $i > \lfloor n/2 \rfloor$,
$\gamma_i(Pe^n) = 0$. -/
theorem permutohedronGamma_eq_zero_of_gt {n i : ℕ} (hi : n / 2 < i) :
    permutohedronGamma n i = 0 := by
  induction n generalizing i with
  | zero =>
    rcases i with _ | j
    · omega
    · exact permutohedronGamma_zero_succ j
  | succ n ih =>
    rcases i with _ | j
    · omega
    · rw [permutohedronGamma_succ_succ]
      have h1 : n / 2 < j + 1 := by omega
      rw [ih h1, mul_zero, zero_add]
      rcases eq_or_lt_of_le (show n / 2 ≤ j by omega) with hj | hj
      · have hzero : (n : ℤ) - 2 * j = 0 := by omega
        rw [hzero, mul_zero, zero_mul]
      · rw [ih hj, mul_zero]

/-- Strict positivity in range (Gal's conjecture for permutohedra): for
$0 \le i \le \lfloor n/2 \rfloor$, $\gamma_i(Pe^n) > 0$. -/
theorem permutohedronGamma_pos {n i : ℕ} (hi : i ≤ n / 2) :
    0 < permutohedronGamma n i := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ n ih =>
    rcases i with _ | j
    · simp
    · rw [permutohedronGamma_succ_succ]
      have hj : j ≤ n / 2 := by omega
      have hcoeff : (0 : ℤ) < 2 * ((n : ℤ) - 2 * j) := by omega
      have hterm1 : 0 ≤ (j + 2 : ℤ) * permutohedronGamma n (j + 1) := by
        refine mul_nonneg (by positivity) ?_
        rcases le_or_gt (j + 1) (n / 2) with hle | hgt
        · exact (ih hle).le
        · rw [permutohedronGamma_eq_zero_of_gt hgt]
      have hterm2 : 0 < 2 * ((n : ℤ) - 2 * j) * permutohedronGamma n j :=
        mul_pos hcoeff (ih hj)
      omega

/-- Every permutohedron $\gamma$-number $\gamma_i(Pe^n)$ is nonnegative. -/
theorem permutohedronGamma_nonneg (n i : ℕ) : 0 ≤ permutohedronGamma n i := by
  rcases le_or_gt i (n / 2) with hle | hgt
  · exact (permutohedronGamma_pos hle).le
  · rw [permutohedronGamma_eq_zero_of_gt hgt]

/-- Characterization of vanishing: $\gamma_i(Pe^n) = 0$ if and only if $i > \lfloor n/2 \rfloor$. -/
theorem permutohedronGamma_eq_zero_iff {n i : ℕ} :
    permutohedronGamma n i = 0 ↔ n / 2 < i := by
  refine ⟨fun hzero ↦ ?_, permutohedronGamma_eq_zero_of_gt⟩
  by_contra hle
  exact (permutohedronGamma_pos (not_lt.mp hle)).ne' hzero

/-- Characterization of positivity: $\gamma_i(Pe^n) > 0$ if and only if
$i \le \lfloor n/2 \rfloor$. -/
theorem permutohedronGamma_pos_iff {n i : ℕ} :
    0 < permutohedronGamma n i ↔ i ≤ n / 2 := by
  refine ⟨fun hpos ↦ ?_, permutohedronGamma_pos⟩
  by_contra hgt
  rw [permutohedronGamma_eq_zero_of_gt (not_le.mp hgt)] at hpos
  exact lt_irrefl 0 hpos

/-- Closed-form evaluation $\gamma_1(Pe^n) = 2(2^n - n - 1) = (2^{n+1} - 2) - 2n$ matching
$f_{n-1}(Pe^n) - 2n$ for $n \ge 1$ (and vanishing at $n = 0$). -/
theorem permutohedronGamma_one_eq (n : ℕ) :
    permutohedronGamma n 1 = 2 * ((2 : ℤ) ^ n - n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [permutohedronGamma_succ_succ, ih, permutohedronGamma_zero_right]
    push_cast
    ring

/-- Concrete evaluation $\gamma_1(Pe^1) = 0$. -/
theorem permutohedronGamma_one_one : permutohedronGamma 1 1 = 0 := by decide

/-- Concrete evaluation $\gamma_1(Pe^2) = 2$. -/
theorem permutohedronGamma_two_one : permutohedronGamma 2 1 = 2 := by decide

/-- Concrete evaluation $\gamma_1(Pe^3) = 8$. -/
theorem permutohedronGamma_three_one : permutohedronGamma 3 1 = 8 := by decide

/-- Concrete evaluation $\gamma_1(Pe^4) = 22$. -/
theorem permutohedronGamma_four_one : permutohedronGamma 4 1 = 22 := by decide

/-- Concrete evaluation $\gamma_2(Pe^4) = 16$. -/
theorem permutohedronGamma_four_two : permutohedronGamma 4 2 = 16 := by decide

end PermutohedronGamma

/-! ### Permutohedron γ-polynomials and Buchstaber's differential recursion -/

section PermutohedronGammaPoly

/-- The univariate $\gamma$-polynomial $\gamma(Pe^n)(\tau) = \sum_{i = 0}^{\lfloor n/2 \rfloor}
\gamma_i(Pe^n) \tau^i \in \mathbb{Z}[\tau]$ of the $n$-dimensional permutohedron. -/
noncomputable def permutohedronGammaPoly (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (permutohedronGamma n i) * Polynomial.X ^ i

/-- Definitional expansion of `permutohedronGammaPoly`. -/
theorem permutohedronGammaPoly_def (n : ℕ) :
    permutohedronGammaPoly n =
      ∑ i ∈ Finset.range (n / 2 + 1),
        Polynomial.C (permutohedronGamma n i) * Polynomial.X ^ i := rfl

/-- The $i$-th coefficient of `permutohedronGammaPoly n` is `permutohedronGamma n i` for all
$i \in \mathbb{N}$ (vanishing automatically when $i > \lfloor n/2 \rfloor$). -/
@[simp, grind =]
theorem coeff_permutohedronGammaPoly (n i : ℕ) :
    (permutohedronGammaPoly n).coeff i = permutohedronGamma n i := by
  rw [permutohedronGammaPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ Finset.range (n / 2 + 1)
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hnot
      exact absurd hi hnot
  · rw [Finset.sum_eq_zero]
    · have hgt : n / 2 < i := by
        rw [Finset.mem_range, not_lt] at hi
        omega
      exact (permutohedronGamma_eq_zero_of_gt hgt).symm
    · intro j hj
      have hne : i ≠ j := by
        intro heq
        subst heq
        exact hi hj
      simp [hne]

/-- Every coefficient of `permutohedronGammaPoly n` is nonnegative. -/
theorem coeff_permutohedronGammaPoly_nonneg (n i : ℕ) :
    0 ≤ (permutohedronGammaPoly n).coeff i := by
  rw [coeff_permutohedronGammaPoly]
  exact permutohedronGamma_nonneg n i

/-- Every coefficient of `permutohedronGammaPoly n` at degree $i \le \lfloor n/2 \rfloor$ is
strictly positive. -/
theorem coeff_permutohedronGammaPoly_pos {n i : ℕ} (hi : i ≤ n / 2) :
    0 < (permutohedronGammaPoly n).coeff i := by
  rw [coeff_permutohedronGammaPoly]
  exact permutohedronGamma_pos hi

/-- For every $n \in \mathbb{N}$, `permutohedronGammaPoly n` is nonzero (constant term $1$). -/
theorem permutohedronGammaPoly_ne_zero (n : ℕ) : permutohedronGammaPoly n ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  simp at hc

/-- The natural degree of `permutohedronGammaPoly n` equals $\lfloor n/2 \rfloor$. -/
theorem natDegree_permutohedronGammaPoly (n : ℕ) :
    (permutohedronGammaPoly n).natDegree = n / 2 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_permutohedronGammaPoly]
    exact permutohedronGamma_eq_zero_of_gt hk
  · rw [coeff_permutohedronGammaPoly]
    exact (permutohedronGamma_pos le_rfl).ne'

/-- Constant-term evaluation $\gamma(Pe^n)(0) = 1$. -/
@[simp]
theorem eval_zero_permutohedronGammaPoly (n : ℕ) :
    (permutohedronGammaPoly n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_permutohedronGammaPoly,
    permutohedronGamma_zero_right]

/-- Concrete evaluation $\gamma(Pe^0)(\tau) = 1$. -/
@[simp, grind =]
theorem permutohedronGammaPoly_zero : permutohedronGammaPoly 0 = 1 := by
  rw [permutohedronGammaPoly_def]
  simp

/-- Concrete evaluation $\gamma(Pe^1)(\tau) = 1$. -/
@[simp, grind =]
theorem permutohedronGammaPoly_one : permutohedronGammaPoly 1 = 1 := by
  rw [permutohedronGammaPoly_def]
  simp

/-- Concrete evaluation $\gamma(Pe^2)(\tau) = 1 + 2\tau$. -/
theorem permutohedronGammaPoly_two :
    permutohedronGammaPoly 2 = 1 + 2 * Polynomial.X := by
  rw [permutohedronGammaPoly_def]
  norm_num [Finset.sum_range_succ, permutohedronGamma_two_one]

/-- Concrete evaluation $\gamma(Pe^3)(\tau) = 1 + 8\tau$. -/
theorem permutohedronGammaPoly_three :
    permutohedronGammaPoly 3 = 1 + 8 * Polynomial.X := by
  rw [permutohedronGammaPoly_def]
  norm_num [Finset.sum_range_succ, permutohedronGamma_three_one]

/-- Concrete evaluation $\gamma(Pe^4)(\tau) = 1 + 22\tau + 16\tau^2$. -/
theorem permutohedronGammaPoly_four :
    permutohedronGammaPoly 4 = 1 + 22 * Polynomial.X + 16 * Polynomial.X ^ 2 := by
  rw [permutohedronGammaPoly_def]
  norm_num [Finset.sum_range_succ, permutohedronGamma_four_one, permutohedronGamma_four_two]

/-- **Buchstaber's differential recursion** for the permutohedron $\gamma$-polynomial:
$\gamma(Pe^{n+1})(\tau) = (1 + 2n\tau)\gamma(Pe^n)(\tau) +
\tau(1 - 4\tau)\frac{d}{d\tau}\gamma(Pe^n)(\tau)$. -/
theorem permutohedronGammaPoly_succ (n : ℕ) :
    permutohedronGammaPoly (n + 1) =
      (1 + Polynomial.C (2 * (n : ℤ)) * Polynomial.X) * permutohedronGammaPoly n +
        Polynomial.X * (1 - 4 * Polynomial.X) *
          Polynomial.derivative (permutohedronGammaPoly n) := by
  ext k
  have h1 : Polynomial.X * (1 - 4 * Polynomial.X) *
      Polynomial.derivative (permutohedronGammaPoly n) =
      Polynomial.X * Polynomial.derivative (permutohedronGammaPoly n) -
        Polynomial.C (4 : ℤ) *
          (Polynomial.X ^ 2 * Polynomial.derivative (permutohedronGammaPoly n)) := by
    simp only [map_ofNat]
    ring
  have h2 : (1 + Polynomial.C (2 * (n : ℤ)) * Polynomial.X) * permutohedronGammaPoly n =
      permutohedronGammaPoly n +
        Polynomial.C (2 * (n : ℤ)) * (Polynomial.X * permutohedronGammaPoly n) := by
    ring
  rw [Polynomial.coeff_add, h1, h2]
  rcases k with _ | j
  · simp
  · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, coeff_permutohedronGammaPoly, Polynomial.coeff_derivative,
      permutohedronGamma_succ_succ]
    rcases j with _ | m
    · simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]
      have h0 : (Polynomial.X ^ 2 * Polynomial.derivative (permutohedronGammaPoly n)).coeff 1 =
          0 := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, sq, mul_assoc, Polynomial.coeff_X_mul,
          Polynomial.coeff_X_mul_zero]
      rw [h0, mul_zero, sub_zero]
      ring
    · have hm : (Polynomial.X ^ 2 * Polynomial.derivative (permutohedronGammaPoly n)).coeff
          (m + 2) = (Polynomial.derivative (permutohedronGammaPoly n)).coeff m := by
        rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
      rw [hm, Polynomial.coeff_derivative, coeff_permutohedronGammaPoly]
      push_cast
      ring

end PermutohedronGammaPoly

/-! ### Eulerian polynomials and Frobenius's differential recurrence -/

section PermutohedronEulerianPoly

/-- The $(n + 1)$-st Eulerian polynomial
$A_{n+1}(t) = \sum_{k=0}^n E(n + 1, k) t^k \in \mathbb{Z}[t]$, matching $h(Pe^n)(t)$. -/
noncomputable def permutohedronEulerianPoly (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Nat.eulerianNumber (n + 1) k : ℤ) * Polynomial.X ^ k

/-- Definitional expansion of `permutohedronEulerianPoly`. -/
theorem permutohedronEulerianPoly_def (n : ℕ) :
    permutohedronEulerianPoly n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.eulerianNumber (n + 1) k : ℤ) * Polynomial.X ^ k := rfl

/-- The $k$-th coefficient of `permutohedronEulerianPoly n` is `(Nat.eulerianNumber (n + 1) k : ℤ)`
for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeff_permutohedronEulerianPoly (n k : ℕ) :
    (permutohedronEulerianPoly n).coeff k = (Nat.eulerianNumber (n + 1) k : ℤ) := by
  rw [permutohedronEulerianPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ∈ Finset.range (n + 1)
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hnot
      exact absurd hk hnot
  · rw [Finset.sum_eq_zero]
    · have hle : n + 1 ≤ k := by
        rw [Finset.mem_range, not_lt] at hk
        exact hk
      rw [Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos n) hle, Nat.cast_zero]
    · intro j hj
      have hne : k ≠ j := by
        intro heq
        subst heq
        exact hk hj
      simp [hne]

/-- Palindromic symmetry of the coefficients of `permutohedronEulerianPoly n` (Dehn--Sommerville
symmetry of $h(Pe^n)$): for $k \le n$, $[t^{n-k}] A_{n+1}(t) = [t^k] A_{n+1}(t)$. -/
theorem coeff_permutohedronEulerianPoly_symm {n k : ℕ} (hk : k ≤ n) :
    (permutohedronEulerianPoly n).coeff (n - k) = (permutohedronEulerianPoly n).coeff k := by
  simp only [coeff_permutohedronEulerianPoly]
  exact congrArg (Nat.cast : ℕ → ℤ)
    (Nat.eulerianNumber_sub (Nat.succ_pos n) (Nat.lt_succ_of_le hk))

/-- Identification of `permutohedronEulerianPoly n` with the univariate specialization
$A_{n+1}(X, 1)$ of `Equiv.Perm.eulerianPoly` over $\mathbb{Z}[X]$. -/
theorem permutohedronEulerianPoly_eq_eulerianPoly (n : ℕ) :
    permutohedronEulerianPoly n =
      Equiv.Perm.eulerianPoly Polynomial.X (1 : Polynomial ℤ) (n + 1) := by
  rw [Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber _ _ (Nat.succ_pos n),
    permutohedronEulerianPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Generating-polynomial form of `permutohedronEulerianPoly n` as the descent-count generating
function $\sum_{\sigma \in \mathfrak{S}_{n+1}} X^{\mathrm{des}(\sigma)}$. -/
theorem permutohedronEulerianPoly_eq_sum_perm_descentCount (n : ℕ) :
    permutohedronEulerianPoly n =
      ∑ σ : Equiv.Perm (Fin (n + 1)), Polynomial.X ^ σ.descentCount := by
  rw [permutohedronEulerianPoly_eq_eulerianPoly, Equiv.Perm.eulerianPoly_def]
  simp

/-- Equidistribution form of `permutohedronEulerianPoly n` as the excedance-count generating
function $\sum_{\sigma \in \mathfrak{S}_{n+1}} X^{\mathrm{exc}(\sigma)}$. -/
theorem permutohedronEulerianPoly_eq_sum_perm_excedanceCount (n : ℕ) :
    permutohedronEulerianPoly n =
      ∑ σ : Equiv.Perm (Fin (n + 1)), Polynomial.X ^ σ.excedanceCount := by
  rw [permutohedronEulerianPoly_eq_eulerianPoly,
    ← Equiv.Perm.sum_perm_excedanceCount_eq_eulerianPoly]
  simp

/-- Specialization at $t = 1$: $A_{n+1}(1) = (n + 1)!$. -/
@[simp]
theorem eval_one_permutohedronEulerianPoly (n : ℕ) :
    (permutohedronEulerianPoly n).eval 1 = ((n + 1).factorial : ℤ) := by
  rw [permutohedronEulerianPoly_eq_sum_perm_descentCount, Polynomial.eval_finsetSum]
  simp [Fintype.card_perm]

/-- Concrete evaluation $A_1(t) = 1$. -/
@[simp, grind =]
theorem permutohedronEulerianPoly_zero : permutohedronEulerianPoly 0 = 1 := by
  rw [permutohedronEulerianPoly_def]
  simp

/-- Concrete evaluation $A_2(t) = 1 + t$. -/
theorem permutohedronEulerianPoly_one :
    permutohedronEulerianPoly 1 = 1 + Polynomial.X := by
  rw [permutohedronEulerianPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [Nat.eulerianNumber_succ_succ]

/-- Concrete evaluation $A_3(t) = 1 + 4t + t^2$. -/
theorem permutohedronEulerianPoly_two :
    permutohedronEulerianPoly 2 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [permutohedronEulerianPoly_def]
  norm_num [Finset.sum_range_succ, Nat.eulerianNumber_succ_succ]

/-- Concrete evaluation $A_4(t) = 1 + 11t + 11t^2 + t^3$. -/
theorem permutohedronEulerianPoly_three :
    permutohedronEulerianPoly 3 =
      1 + 11 * Polynomial.X + 11 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [permutohedronEulerianPoly_def]
  norm_num [Finset.sum_range_succ, Nat.eulerianNumber_succ_succ]

/-- **Frobenius's differential recurrence** for Eulerian polynomials:
$A_{n+2}(t) = (1 + (n + 1)t) A_{n+1}(t) + t(1 - t) A_{n+1}'(t)$. -/
theorem permutohedronEulerianPoly_succ (n : ℕ) :
    permutohedronEulerianPoly (n + 1) =
      (1 + Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X) * permutohedronEulerianPoly n +
        Polynomial.X * (1 - Polynomial.X) *
          Polynomial.derivative (permutohedronEulerianPoly n) := by
  ext k
  have h1 : Polynomial.X * (1 - Polynomial.X) *
      Polynomial.derivative (permutohedronEulerianPoly n) =
      Polynomial.X * Polynomial.derivative (permutohedronEulerianPoly n) -
        Polynomial.X ^ 2 * Polynomial.derivative (permutohedronEulerianPoly n) := by
    ring
  have h2 : (1 + Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X) * permutohedronEulerianPoly n =
      permutohedronEulerianPoly n +
        Polynomial.C ((n + 1 : ℕ) : ℤ) * (Polynomial.X * permutohedronEulerianPoly n) := by
    ring
  rw [Polynomial.coeff_add, h1, h2]
  rcases k with _ | j
  · simp
  · simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul, coeff_permutohedronEulerianPoly, Polynomial.coeff_derivative]
    rw [Nat.eulerianNumber_succ_succ (n + 1) j]
    have hsq : (Polynomial.X ^ 2 * Polynomial.derivative (permutohedronEulerianPoly n)).coeff
        (j + 1) = (j : ℤ) * (Nat.eulerianNumber (n + 1) j : ℤ) := by
      rcases j with _ | m
      · rw [show (0 + 1 : ℕ) = 0 + 1 from rfl, sq, mul_assoc, Polynomial.coeff_X_mul,
          Polynomial.coeff_X_mul_zero, Nat.cast_zero, zero_mul]
      · rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
          Polynomial.coeff_derivative, coeff_permutohedronEulerianPoly]
        push_cast
        ring
    rw [hsq]
    have hsub : ((n + 1 - j : ℕ) : ℤ) * (Nat.eulerianNumber (n + 1) j : ℤ) =
        ((n + 1 : ℕ) - (j : ℤ)) * (Nat.eulerianNumber (n + 1) j : ℤ) := by
      rcases le_or_gt j (n + 1) with hle | hgt
      · rw [Nat.cast_sub hle]
      · rw [Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos n) hgt.le, Nat.cast_zero,
          mul_zero, mul_zero]
    push_cast
    rw [hsub]
    push_cast
    ring

end PermutohedronEulerianPoly

/-! ### The γ-basis expansion of Eulerian polynomials -/

section GammaBasisExpansion

private lemma X_mul_derivative_X_pow (i : ℕ) :
    Polynomial.X * Polynomial.derivative (Polynomial.X ^ i : Polynomial ℤ) =
      Polynomial.C (i : ℤ) * Polynomial.X ^ i := by
  rcases i with _ | j
  · simp
  · rw [Polynomial.derivative_X_pow_succ, ← mul_assoc, mul_comm Polynomial.X (Polynomial.C _),
      mul_assoc, ← pow_succ']
    simp

private lemma frobeniusOp_X_pow_mul_one_add_X_pow {n i : ℕ} (hi : 2 * i ≤ n) :
    (1 + Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X) *
        (Polynomial.X ^ i * (1 + Polynomial.X) ^ (n - 2 * i)) +
      Polynomial.X * (1 - Polynomial.X) *
        Polynomial.derivative (Polynomial.X ^ i * (1 + Polynomial.X) ^ (n - 2 * i)) =
      Polynomial.C ((i + 1 : ℕ) : ℤ) *
          (Polynomial.X ^ i * (1 + Polynomial.X) ^ (n + 1 - 2 * i)) +
        Polynomial.C (2 * ((n : ℤ) - 2 * i)) *
          (Polynomial.X ^ (i + 1) * (1 + Polynomial.X) ^ (n + 1 - 2 * (i + 1))) := by
  rcases eq_or_lt_of_le hi with heq | hlt
  · have hsub0 : n - 2 * i = 0 := by omega
    have hsub1 : n + 1 - 2 * i = 1 := by omega
    have hsubz : (n : ℤ) - 2 * i = 0 := by omega
    rw [hsub0, hsub1, hsubz, pow_zero, pow_one, mul_one, mul_zero, Polynomial.C_0, zero_mul,
      add_zero]
    have hder : Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (Polynomial.X ^ i) =
        (1 - Polynomial.X) * (Polynomial.C (i : ℤ) * Polynomial.X ^ i) := by
      rw [mul_comm Polynomial.X (1 - Polynomial.X), mul_assoc, X_mul_derivative_X_pow]
    rw [hder, ← heq]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_mul,
      map_ofNat, map_one]
    ring
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 2 * i + 1 ≤ n by omega)
    have hsub0 : n - 2 * i = m + 1 := by omega
    have hsub1 : n + 1 - 2 * i = m + 2 := by omega
    have hsub2 : n + 1 - 2 * (i + 1) = m := by omega
    rw [hsub0, hsub1, hsub2, Polynomial.derivative_mul]
    have hderPow : Polynomial.derivative ((1 + Polynomial.X) ^ (m + 1) : Polynomial ℤ) =
        Polynomial.C ((m + 1 : ℕ) : ℤ) * (1 + Polynomial.X) ^ m := by
      rw [show (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 by
        simp [add_comm], Polynomial.derivative_X_add_C_pow]
      simp
    rw [hderPow, mul_add]
    have hterm1 : Polynomial.X * (1 - Polynomial.X) *
        (Polynomial.derivative (Polynomial.X ^ i) * (1 + Polynomial.X) ^ (m + 1)) =
        (1 - Polynomial.X) * (1 + Polynomial.X) *
          (Polynomial.C (i : ℤ) * (Polynomial.X ^ i * (1 + Polynomial.X) ^ m)) := by
      calc Polynomial.X * (1 - Polynomial.X) *
            (Polynomial.derivative (Polynomial.X ^ i) * (1 + Polynomial.X) ^ (m + 1))
          = (1 - Polynomial.X) *
              ((Polynomial.X * Polynomial.derivative (Polynomial.X ^ i)) *
                (1 + Polynomial.X) ^ (m + 1)) := by ring
        _ = (1 - Polynomial.X) *
              ((Polynomial.C (i : ℤ) * Polynomial.X ^ i) *
                ((1 + Polynomial.X) * (1 + Polynomial.X) ^ m)) := by
            rw [X_mul_derivative_X_pow, pow_succ']
        _ = (1 - Polynomial.X) * (1 + Polynomial.X) *
              (Polynomial.C (i : ℤ) * (Polynomial.X ^ i * (1 + Polynomial.X) ^ m)) := by ring
    have hterm2 : Polynomial.X * (1 - Polynomial.X) *
        (Polynomial.X ^ i * (Polynomial.C ((m + 1 : ℕ) : ℤ) * (1 + Polynomial.X) ^ m)) =
        Polynomial.C ((m + 1 : ℕ) : ℤ) * Polynomial.X * (1 - Polynomial.X) *
          (Polynomial.X ^ i * (1 + Polynomial.X) ^ m) := by ring
    rw [hterm1, hterm2]
    have hn : n = m + 1 + 2 * i := by omega
    rw [hn]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, map_add, map_sub, map_mul,
      map_ofNat, map_one, pow_succ']
    ring

/-- **Permutohedron $\gamma$-basis expansion**: for every $n \in \mathbb{N}$, the $(n + 1)$-st
Eulerian polynomial expands in the $\gamma$-basis $\{t^i (1 + t)^{n - 2i}\}$ with coefficients
`permutohedronGamma n i`:
$\sum_{i = 0}^{\lfloor n/2 \rfloor} \gamma_i(Pe^n)\, t^i (1 + t)^{n - 2i} = A_{n+1}(t)$. -/
theorem sum_permutohedronGamma_mul_X_pow_mul_one_add_X_pow (n : ℕ) :
    ∑ i ∈ Finset.range (n / 2 + 1),
      Polynomial.C (permutohedronGamma n i) * Polynomial.X ^ i *
        (1 + Polynomial.X) ^ (n - 2 * i) = permutohedronEulerianPoly n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [permutohedronEulerianPoly_succ, ← ih]
    symm
    let T : ℕ → ℕ → Polynomial ℤ := fun m i ↦ Polynomial.X ^ i * (1 + Polynomial.X) ^ (m - 2 * i)
    have hlin : (1 + Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X) *
        (∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (permutohedronGamma n i) * T n i) +
        Polynomial.X * (1 - Polynomial.X) *
          Polynomial.derivative
            (∑ i ∈ Finset.range (n / 2 + 1), Polynomial.C (permutohedronGamma n i) * T n i) =
        ∑ i ∈ Finset.range (n / 2 + 1),
          (Polynomial.C ((i + 1 : ℕ) : ℤ) * Polynomial.C (permutohedronGamma n i) * T (n + 1) i +
            Polynomial.C (2 * ((n : ℤ) - 2 * i)) * Polynomial.C (permutohedronGamma n i) *
              T (n + 1) (i + 1)) := by
      rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Polynomial.derivative_C_mul]
      have h2i : 2 * i ≤ n := by
        rw [Finset.mem_range] at hi
        omega
      have hstep := frobeniusOp_X_pow_mul_one_add_X_pow h2i
      calc (1 + Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X) *
              (Polynomial.C (permutohedronGamma n i) * T n i) +
            Polynomial.X * (1 - Polynomial.X) *
              (Polynomial.C (permutohedronGamma n i) * Polynomial.derivative (T n i))
          = Polynomial.C (permutohedronGamma n i) *
              ((1 + Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.X) * T n i +
                Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (T n i)) := by ring
        _ = Polynomial.C (permutohedronGamma n i) *
              (Polynomial.C ((i + 1 : ℕ) : ℤ) * T (n + 1) i +
                Polynomial.C (2 * ((n : ℤ) - 2 * i)) * T (n + 1) (i + 1)) := by
            rw [hstep]
        _ = Polynomial.C ((i + 1 : ℕ) : ℤ) * Polynomial.C (permutohedronGamma n i) * T (n + 1) i +
              Polynomial.C (2 * ((n : ℤ) - 2 * i)) * Polynomial.C (permutohedronGamma n i) *
                T (n + 1) (i + 1) := by ring
    have hassoc : ∀ m : ℕ,
        ∑ i ∈ Finset.range (m / 2 + 1),
          Polynomial.C (permutohedronGamma m i) * Polynomial.X ^ i *
            (1 + Polynomial.X) ^ (m - 2 * i) =
        ∑ i ∈ Finset.range (m / 2 + 1), Polynomial.C (permutohedronGamma m i) * T m i := by
      intro m
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [T, mul_assoc]
    rw [hassoc n, hassoc (n + 1), hlin, Finset.sum_add_distrib]
    have hsum1 :
        ∑ i ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((i + 1 : ℕ) : ℤ) * Polynomial.C (permutohedronGamma n i) * T (n + 1) i =
        ∑ i ∈ Finset.range ((n + 1) / 2 + 1),
          Polynomial.C ((i + 1 : ℕ) : ℤ) * Polynomial.C (permutohedronGamma n i) *
            T (n + 1) i := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hdiv1 : n / 2 = k := by omega
        have hdiv2 : (n + 1) / 2 = k := by omega
        rw [hdiv1, hdiv2]
      · have hdiv1 : n / 2 = k := by omega
        have hdiv2 : (n + 1) / 2 = k + 1 := by omega
        rw [hdiv1, hdiv2, Finset.sum_range_succ (n := k + 1),
          permutohedronGamma_eq_zero_of_gt (by omega : n / 2 < k + 1), Polynomial.C_0, mul_zero,
          zero_mul, add_zero]
    have hsum2 :
        ∑ i ∈ Finset.range (n / 2 + 1),
          Polynomial.C (2 * ((n : ℤ) - 2 * i)) * Polynomial.C (permutohedronGamma n i) *
            T (n + 1) (i + 1) =
        ∑ i ∈ Finset.range ((n + 1) / 2),
          Polynomial.C (2 * ((n : ℤ) - 2 * i)) * Polynomial.C (permutohedronGamma n i) *
            T (n + 1) (i + 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hdiv1 : n / 2 = k := by omega
        have hdiv2 : (n + 1) / 2 = k := by omega
        have hz : (n : ℤ) - 2 * k = 0 := by omega
        rw [hdiv1, hdiv2, Finset.sum_range_succ, hz, mul_zero, Polynomial.C_0, zero_mul, zero_mul,
          add_zero]
      · have hdiv1 : n / 2 = k := by omega
        have hdiv2 : (n + 1) / 2 = k + 1 := by omega
        rw [hdiv1, hdiv2]
    rw [hsum1, hsum2, Finset.sum_range_succ', Finset.sum_range_succ' (n := (n + 1) / 2)]
    have h0 : Polynomial.C ((0 + 1 : ℕ) : ℤ) * Polynomial.C (permutohedronGamma n 0) *
        T (n + 1) 0 = Polynomial.C (permutohedronGamma (n + 1) 0) * T (n + 1) 0 := by
      simp
    rw [h0, add_assoc, add_comm (Polynomial.C (permutohedronGamma (n + 1) 0) * T (n + 1) 0),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [permutohedronGamma_succ_succ]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_ofNat, map_one]
    ring

/-- Evaluation of the $\gamma$-basis expansion at $t = 1$:
$\sum_{i = 0}^{\lfloor n/2 \rfloor} \gamma_i(Pe^n) 2^{n - 2i} = (n + 1)!$. -/
theorem sum_permutohedronGamma_mul_two_pow (n : ℕ) :
    ∑ i ∈ Finset.range (n / 2 + 1), permutohedronGamma n i * 2 ^ (n - 2 * i) =
      ((n + 1).factorial : ℤ) := by
  have heval := congrArg (fun p : Polynomial ℤ ↦ p.eval 1)
    (sum_permutohedronGamma_mul_X_pow_mul_one_add_X_pow n)
  rw [eval_one_permutohedronEulerianPoly, Polynomial.eval_finsetSum] at heval
  simpa [one_add_one_eq_two] using heval

/-- At $t = -1$, $A_{n+1}(-1) = 0$ for every odd $n$. -/
theorem eval_neg_one_permutohedronEulerianPoly_of_odd {n : ℕ} (hn : Odd n) :
    (permutohedronEulerianPoly n).eval (-1) = 0 := by
  rw [← sum_permutohedronGamma_mul_X_pow_mul_one_add_X_pow, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hlt : 2 * i < n := by
    rw [Finset.mem_range] at hi
    obtain ⟨k, rfl⟩ := hn
    omega
  have hne : n - 2 * i ≠ 0 := by omega
  simp [hne]

/-- At $t = -1$, for even $n = 2m$, $A_{2m+1}(-1) = (-1)^m \gamma_m(Pe^{2m})$. -/
theorem eval_neg_one_permutohedronEulerianPoly_two_mul (m : ℕ) :
    (permutohedronEulerianPoly (2 * m)).eval (-1) =
      (-1 : ℤ) ^ m * permutohedronGamma (2 * m) m := by
  rw [← sum_permutohedronGamma_mul_X_pow_mul_one_add_X_pow, Polynomial.eval_finsetSum]
  have hdiv : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
  rw [hdiv, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [mul_comm]
  · intro i hi
    rw [Finset.mem_range] at hi
    have hne : 2 * m - 2 * i ≠ 0 := by omega
    simp [hne]

end GammaBasisExpansion
