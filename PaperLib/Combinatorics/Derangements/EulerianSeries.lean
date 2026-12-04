module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Combinatorics.Derangements.Excedance
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Hirzebruch–Eulerian Polynomials, Worpitzky's Identity, and Generating Series

This module develops the univariate Hirzebruch–Eulerian polynomials $p_m(X) \in R[X]$, proves
Worpitzky's combinatorial power-expansion identity for Eulerian numbers, and establishes the
formal power series identity
$$
  (1 - X)^{m + 1} \sum_{r = 0}^\infty r^m X^r = X \cdot p_m(X) \qquad (m \ge 1),
$$
together with its inverse-factor form using `PowerSeries.invOneSubPow`, its explicit alternating-sum
extraction formula for `Nat.eulerianNumber`, the Hirzebruch differential recurrence, and
palindromic self-reciprocity via `Polynomial.IsSelfReciprocal`.

## Main declarations

* `Nat.eulerianNumber_zero_right`, `Nat.eulerianNumber_pred`, `Nat.eulerianNumber_pos`,
  `Nat.sum_eulerianNumber`: boundary values, positivity on $k < m$, and row-sum identity
  $\sum_{k=0}^{m-1} E(m, k) = m!$ for $m \ge 1$.
* `Nat.sum_eulerianNumber_mul_choose`, `Nat.worpitzky_identity`,
  `Nat.sum_eulerianNumber_mul_choose_zero_ne`, `Nat.worpitzky_identity_zero_ne`: Worpitzky's
  identity in both ascending and descending binomial forms for $m \ge 1$, together with sharpness
  witnesses showing failure at $m = 0$.
* `Polynomial.hirzebruchEulerianPoly`, `Polynomial.hirzebruchEulerianPoly_def`,
  `Polynomial.coeff_hirzebruchEulerianPoly`, `Polynomial.coeff_hirzebruchEulerianPoly_of_pos`:
  univariate Eulerian polynomial $p_m(X) = \sum_{k=0}^{m-1} E(m, k) X^k \in R[X]$ over any semiring
  $R$, with explicit low-degree evaluations ($m = 0, 1, 2, 3, 4, 5$).
* `Polynomial.map_hirzebruchEulerianPoly`, `Polynomial.natDegree_hirzebruchEulerianPoly_le`,
  `Polynomial.natDegree_hirzebruchEulerianPoly`, `Polynomial.degree_hirzebruchEulerianPoly`,
  `Polynomial.monic_hirzebruchEulerianPoly`, `Polynomial.leadingCoeff_hirzebruchEulerianPoly`,
  `Polynomial.hirzebruchEulerianPoly_ne_zero`, `Polynomial.eval_zero_hirzebruchEulerianPoly`,
  `Polynomial.eval_one_hirzebruchEulerianPoly`: base-change functoriality, degree, monicity, and
  boundary evaluations.
* `Polynomial.isSelfReciprocal_hirzebruchEulerianPoly`,
  `Polynomial.pow_mul_eval_unit_inv_hirzebruchEulerianPoly`,
  `Polynomial.eval_neg_one_hirzebruchEulerianPoly_of_even`,
  `Polynomial.X_add_one_dvd_hirzebruchEulerianPoly_of_even`: self-reciprocity (palindromicity),
  reciprocal unit functional equation, and vanishing at $-1$ / divisibility by $X + 1$ for even $m$.
* `Polynomial.hirzebruchEulerianPoly_eq_eulerianPoly`,
  `Polynomial.hirzebruchEulerianPoly_zero_ne_eulerianPoly`: bridge to the homogeneous bivariate
  polynomial `Equiv.Perm.eulerianPoly` for $m \ge 1$ and sharpness witness at $m = 0$.
* `Polynomial.hirzebruchEulerianPoly_succ_add_X_sq_mul_derivative`,
  `Polynomial.hirzebruchEulerianPoly_succ`: Hirzebruch differential recurrence over semirings and
  rings.
* `PowerSeries.X_mul_hirzebruchEulerianPoly_mul_mk_choose`,
  `PowerSeries.X_mul_hirzebruchEulerianPoly_mul_invOneSubPow`,
  `PowerSeries.X_mul_hirzebruchEulerianPoly_mul_invOfUnit`,
  `PowerSeries.one_sub_X_pow_mul_sum_pow`, `PowerSeries.one_sub_X_pow_mul_sum_pow_zero_ne`,
  `PowerSeries.mk_pow_eq_X_mul_hirzebruchEulerianPoly_mul_inv`: formal power series generating
  identities over commutative semirings, commutative rings, and fields, with sharpness at $m = 0$.
* `Nat.cast_eulerianNumber_eq_sum`: explicit alternating-sum formula
  $E(m, k) = \sum_{j=0}^k (-1)^j \binom{m+1}{j} (k + 1 - j)^m$ for $m \ge 1$ in any commutative
  ring $R$.
-/

@[expose] public section

open scoped Polynomial PowerSeries

/-! ### Eulerian number identities and Worpitzky's identity -/

namespace Nat

/-- For every $m \in \mathbb{N}$, the left boundary Eulerian number satisfies $E(m, 0) = 1$. -/
@[simp, grind =]
theorem eulerianNumber_zero_right (m : ℕ) : m.eulerianNumber 0 = 1 := by
  cases m with
  | zero => exact eulerianNumber_zero_zero
  | succ m => exact eulerianNumber_succ_zero m

/-- For $1 \le m$, the right boundary Eulerian number satisfies $E(m, m - 1) = 1$. -/
theorem eulerianNumber_pred {m : ℕ} (hm : 1 ≤ m) : m.eulerianNumber (m - 1) = 1 := by
  have hlt : 0 < m := hm
  rw [← Nat.sub_zero (m - 1), eulerianNumber_sub hm hlt, eulerianNumber_zero_right]

/-- Every interior Eulerian number $E(m, k)$ with $k < m$ is strictly positive. -/
theorem eulerianNumber_pos {m k : ℕ} (hk : k < m) : 0 < m.eulerianNumber k := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rw [eulerianNumber_succ_zero]; exact Nat.one_pos
    | succ k =>
      rw [eulerianNumber_succ_succ]
      have hkm : k < m := Nat.lt_of_succ_lt_succ hk
      exact Nat.add_pos_right _ (Nat.mul_pos (Nat.sub_pos_of_lt hkm) (ih hkm))

/-- For $1 \le m$, the Eulerian numbers in row $m$ sum to $m!$. -/
theorem sum_eulerianNumber {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, m.eulerianNumber k = m.factorial := by
  have h := Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber (1 : ℕ) 1 hm
  rw [Equiv.Perm.eulerianPoly_one_one] at h
  simpa using h.symm

private lemma worpitzky_choose_step {m k : ℕ} (hk : k ≤ m) (r : ℕ) :
    (k + 1) * (r + k).choose (m + 1) + (m - k) * (r + k + 1).choose (m + 1) =
      r * (r + k).choose m := by
  have hsum : (k + 1) + (m - k) = m + 1 := by omega
  have hmul : (m + 1) * (r + k + 1).choose (m + 1) = (r + k + 1) * (r + k).choose m := by
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (r + k) m).symm
  have hcancel :
      ((k + 1) * (r + k).choose (m + 1) + (m - k) * (r + k + 1).choose (m + 1)) +
        (k + 1) * (r + k).choose m =
      r * (r + k).choose m + (k + 1) * (r + k).choose m := by
    calc
      ((k + 1) * (r + k).choose (m + 1) + (m - k) * (r + k + 1).choose (m + 1)) +
          (k + 1) * (r + k).choose m
        = (k + 1) * ((r + k).choose m + (r + k).choose (m + 1)) +
            (m - k) * (r + k + 1).choose (m + 1) := by ring
      _ = (k + 1) * (r + k + 1).choose (m + 1) + (m - k) * (r + k + 1).choose (m + 1) := by
            rw [← Nat.choose_succ_succ]
      _ = ((k + 1) + (m - k)) * (r + k + 1).choose (m + 1) := by rw [← add_mul]
      _ = (m + 1) * (r + k + 1).choose (m + 1) := by rw [hsum]
      _ = (r + k + 1) * (r + k).choose m := hmul
      _ = r * (r + k).choose m + (k + 1) * (r + k).choose m := by ring
  exact Nat.add_right_cancel hcancel

/-- **Worpitzky's identity** (ascending binomial form): for every $m \ge 1$ and $r \in \mathbb{N}$,
$\sum_{k = 0}^{m - 1} E(m, k) \binom{r + k}{m} = r^m$. -/
theorem sum_eulerianNumber_mul_choose {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ k ∈ Finset.range m, m.eulerianNumber k * (r + k).choose m = r ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction n with
  | zero =>
    simp [Nat.choose_one_right]
  | succ n ih =>
    set d : ℕ := n + 1
    have hd : 1 ≤ d := Nat.succ_pos n
    calc
      ∑ k ∈ Finset.range (d + 1), (d + 1).eulerianNumber k * (r + k).choose (d + 1)
        = (d + 1).eulerianNumber 0 * (r + 0).choose (d + 1) +
            ∑ j ∈ Finset.range d,
              (d + 1).eulerianNumber (j + 1) * (r + (j + 1)).choose (d + 1) := by
          rw [Finset.sum_range_succ', add_comm]
      _ = d.eulerianNumber 0 * (r + 0).choose (d + 1) +
            (∑ j ∈ Finset.range d, (j + 2) * d.eulerianNumber (j + 1) * (r + j + 1).choose (d + 1) +
              ∑ j ∈ Finset.range d, (d - j) * d.eulerianNumber j * (r + j + 1).choose (d + 1)) := by
          rw [eulerianNumber_succ_zero, eulerianNumber_zero_right, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [eulerianNumber_succ_succ, add_mul, show r + (j + 1) = r + j + 1 by omega]
      _ = (∑ k ∈ Finset.range (d + 1), (k + 1) * d.eulerianNumber k * (r + k).choose (d + 1)) +
            ∑ j ∈ Finset.range d, (d - j) * d.eulerianNumber j * (r + j + 1).choose (d + 1) := by
          rw [← add_assoc]
          congr 1
          rw [Finset.sum_range_succ' (fun k ↦ (k + 1) * d.eulerianNumber k * (r + k).choose (d + 1))
            d, add_comm]
          simp [Nat.add_assoc]
      _ = (∑ k ∈ Finset.range d, (k + 1) * d.eulerianNumber k * (r + k).choose (d + 1)) +
            ∑ k ∈ Finset.range d, (d - k) * d.eulerianNumber k * (r + k + 1).choose (d + 1) := by
          rw [Finset.sum_range_succ, eulerianNumber_eq_zero_of_le hd le_rfl]
          simp
      _ = ∑ k ∈ Finset.range d,
            d.eulerianNumber k *
              ((k + 1) * (r + k).choose (d + 1) + (d - k) * (r + k + 1).choose (d + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.range d, d.eulerianNumber k * (r * (r + k).choose d) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [worpitzky_choose_step (Nat.le_of_lt (Finset.mem_range.mp hk)) r]
      _ = r * ∑ k ∈ Finset.range d, d.eulerianNumber k * (r + k).choose d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = r * r ^ d := by rw [ih]
      _ = r ^ (d + 1) := pow_succ'.symm

/-- **Worpitzky's identity** (descending binomial form): for every $m \ge 1$ and $r \in \mathbb{N}$,
$\sum_{k = 0}^{m - 1} E(m, k) \binom{r + m - 1 - k}{m} = r^m$. -/
theorem worpitzky_identity {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ∑ k ∈ Finset.range m, m.eulerianNumber k * (r + m - 1 - k).choose m = r ^ m := by
  have href :
      ∑ k ∈ Finset.range m, m.eulerianNumber k * (r + m - 1 - k).choose m =
        ∑ k ∈ Finset.range m, m.eulerianNumber (m - 1 - k) * (r + m - 1 - (m - 1 - k)).choose m :=
    (Finset.sum_range_reflect
      (fun k ↦ m.eulerianNumber k * (r + m - 1 - k).choose m) m).symm
  rw [href]
  have hcongr :
      ∑ k ∈ Finset.range m, m.eulerianNumber (m - 1 - k) * (r + m - 1 - (m - 1 - k)).choose m =
        ∑ k ∈ Finset.range m, m.eulerianNumber k * (r + k).choose m := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    rw [eulerianNumber_sub hm hkm, show r + m - 1 - (m - 1 - k) = r + k by omega]
  rw [hcongr, sum_eulerianNumber_mul_choose hm r]

/-- Sharpness witness for `Nat.sum_eulerianNumber_mul_choose`: the identity fails at $m = 0$. -/
theorem sum_eulerianNumber_mul_choose_zero_ne :
    (∑ k ∈ Finset.range 0, (0 : ℕ).eulerianNumber k * (0 + k).choose 0) ≠ 0 ^ 0 := by
  simp

/-- Sharpness witness for `Nat.worpitzky_identity`: the identity fails at $m = 0$. -/
theorem worpitzky_identity_zero_ne :
    (∑ k ∈ Finset.range 0, (0 : ℕ).eulerianNumber k * (0 + 0 - 1 - k).choose 0) ≠ 0 ^ 0 := by
  simp

end Nat

/-! ### Univariate Hirzebruch–Eulerian polynomials -/

namespace Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The univariate Hirzebruch–Eulerian polynomial
$p_m(X) = \sum_{k = 0}^{m - 1} E(m, k) X^k \in R[X]$ over a semiring $R$. For $m = 0$ this is $0$;
for $m \ge 1$ it is monic and self-reciprocal of degree $m - 1$ (over nontrivial $R$). -/
noncomputable def hirzebruchEulerianPoly (m : ℕ) : R[X] :=
  ∑ k ∈ Finset.range m, C (m.eulerianNumber k : R) * X ^ k

/-- Definitional sum expansion of `Polynomial.hirzebruchEulerianPoly`. -/
theorem hirzebruchEulerianPoly_def (m : ℕ) :
    hirzebruchEulerianPoly R m = ∑ k ∈ Finset.range m, C (m.eulerianNumber k : R) * X ^ k := rfl

/-- Coefficient extraction for `Polynomial.hirzebruchEulerianPoly`: the $k$-th coefficient is
$E(m, k)$ for $k < m$ and $0$ otherwise. -/
@[simp, grind =]
theorem coeff_hirzebruchEulerianPoly (m k : ℕ) :
    (hirzebruchEulerianPoly R m).coeff k = if k < m then (m.eulerianNumber k : R) else 0 := by
  rw [hirzebruchEulerianPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  simp

/-- For $m \ge 1$, the $k$-th coefficient of `hirzebruchEulerianPoly R m` equals
`(m.eulerianNumber k : R)` for all $k \in \mathbb{N}$. -/
theorem coeff_hirzebruchEulerianPoly_of_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (hirzebruchEulerianPoly R m).coeff k = (m.eulerianNumber k : R) := by
  rw [coeff_hirzebruchEulerianPoly]
  split_ifs with hlt
  · rfl
  · rw [Nat.eulerianNumber_eq_zero_of_le hm (Nat.le_of_not_lt hlt), Nat.cast_zero]

/-- At $m = 0$, `hirzebruchEulerianPoly R 0 = 0`. -/
@[simp, grind =]
theorem hirzebruchEulerianPoly_zero : hirzebruchEulerianPoly R 0 = 0 := by
  rw [hirzebruchEulerianPoly_def, Finset.range_zero, Finset.sum_empty]

/-- At $m = 1$, `hirzebruchEulerianPoly R 1 = 1`. -/
@[simp, grind =]
theorem hirzebruchEulerianPoly_one : hirzebruchEulerianPoly R 1 = 1 := by
  rw [hirzebruchEulerianPoly_def, Finset.sum_range_one]
  simp

private lemma eulerianNumber_two_one : Nat.eulerianNumber 2 1 = 1 :=
  Nat.eulerianNumber_pred (by omega)

private lemma eulerianNumber_three_one : Nat.eulerianNumber 3 1 = 4 := by
  rw [Nat.eulerianNumber_succ_succ, eulerianNumber_two_one]; simp

private lemma eulerianNumber_four_one : Nat.eulerianNumber 4 1 = 11 := by
  rw [Nat.eulerianNumber_succ_succ, eulerianNumber_three_one]; simp

private lemma eulerianNumber_four_two : Nat.eulerianNumber 4 2 = 11 := by
  rw [show (2 : ℕ) = 4 - 1 - 1 by rfl, Nat.eulerianNumber_sub (by omega) (by omega),
    eulerianNumber_four_one]

private lemma eulerianNumber_five_one : Nat.eulerianNumber 5 1 = 26 := by
  rw [Nat.eulerianNumber_succ_succ, eulerianNumber_four_one]; simp

private lemma eulerianNumber_five_two : Nat.eulerianNumber 5 2 = 66 := by
  rw [Nat.eulerianNumber_succ_succ, eulerianNumber_four_two, eulerianNumber_four_one]

private lemma eulerianNumber_five_three : Nat.eulerianNumber 5 3 = 26 := by
  rw [show (3 : ℕ) = 5 - 1 - 1 by rfl, Nat.eulerianNumber_sub (by omega) (by omega),
    eulerianNumber_five_one]

/-- At $m = 2$, `hirzebruchEulerianPoly R 2 = X + 1`. -/
theorem hirzebruchEulerianPoly_two : hirzebruchEulerianPoly R 2 = X + 1 := by
  rw [hirzebruchEulerianPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.eulerianNumber_zero_right, eulerianNumber_two_one]
  simp [add_comm]

/-- At $m = 3$, `hirzebruchEulerianPoly R 3 = X ^ 2 + 4 * X + 1`. -/
theorem hirzebruchEulerianPoly_three : hirzebruchEulerianPoly R 3 = X ^ 2 + 4 * X + 1 := by
  have h32 : Nat.eulerianNumber 3 2 = 1 := Nat.eulerianNumber_pred (by omega)
  rw [hirzebruchEulerianPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Nat.eulerianNumber_zero_right, eulerianNumber_three_one, h32]
  simp only [Nat.cast_one, map_one, pow_zero, mul_one, pow_one, Nat.cast_ofNat, C_ofNat, one_mul]
  ac_rfl

/-- At $m = 4$, `hirzebruchEulerianPoly R 4 = X ^ 3 + 11 * X ^ 2 + 11 * X + 1`. -/
theorem hirzebruchEulerianPoly_four :
    hirzebruchEulerianPoly R 4 = X ^ 3 + 11 * X ^ 2 + 11 * X + 1 := by
  have h43 : Nat.eulerianNumber 4 3 = 1 := Nat.eulerianNumber_pred (by omega)
  rw [hirzebruchEulerianPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.eulerianNumber_zero_right,
    eulerianNumber_four_one, eulerianNumber_four_two, h43]
  simp only [Nat.cast_one, map_one, pow_zero, mul_one, pow_one, Nat.cast_ofNat, C_ofNat, one_mul]
  ac_rfl

/-- At $m = 5$, `hirzebruchEulerianPoly R 5 = X ^ 4 + 26 * X ^ 3 + 66 * X ^ 2 + 26 * X + 1`. -/
theorem hirzebruchEulerianPoly_five :
    hirzebruchEulerianPoly R 5 = X ^ 4 + 26 * X ^ 3 + 66 * X ^ 2 + 26 * X + 1 := by
  have h54 : Nat.eulerianNumber 5 4 = 1 := Nat.eulerianNumber_pred (by omega)
  rw [hirzebruchEulerianPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.eulerianNumber_zero_right, eulerianNumber_five_one, eulerianNumber_five_two,
    eulerianNumber_five_three, h54]
  simp only [Nat.cast_one, map_one, pow_zero, mul_one, pow_one, Nat.cast_ofNat, C_ofNat, one_mul]
  ac_rfl

/-- For every $m \in \mathbb{N}$, the degree of `hirzebruchEulerianPoly R m` is at most $m - 1$. -/
theorem natDegree_hirzebruchEulerianPoly_le (m : ℕ) :
    (hirzebruchEulerianPoly R m).natDegree ≤ m - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [coeff_hirzebruchEulerianPoly]
  exact ite_eq_right (by omega)

/-- For $m \ge 1$, the coefficient of $X^{m - 1}$ in `hirzebruchEulerianPoly R m` is $1$. -/
theorem coeff_pred_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).coeff (m - 1) = 1 := by
  rw [coeff_hirzebruchEulerianPoly_of_pos R hm, Nat.eulerianNumber_pred hm, Nat.cast_one]

/-- For $m \ge 1$, the constant coefficient of `hirzebruchEulerianPoly R m` is $1$. -/
theorem coeff_zero_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).coeff 0 = 1 := by
  rw [coeff_hirzebruchEulerianPoly_of_pos R hm, Nat.eulerianNumber_zero_right, Nat.cast_one]

/-- Over a nontrivial semiring $R$, `hirzebruchEulerianPoly R m` is nonzero for every $m \ge 1$. -/
theorem hirzebruchEulerianPoly_ne_zero [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    hirzebruchEulerianPoly R m ≠ 0 := fun h ↦ by
  have h0 := congr_arg (fun p : R[X] ↦ p.coeff 0) h
  rw [coeff_zero_hirzebruchEulerianPoly R hm, coeff_zero] at h0
  exact one_ne_zero h0

/-- Over a nontrivial semiring $R$, `hirzebruchEulerianPoly R m` has `natDegree` equal to $m - 1$
for every $m \ge 1$. -/
theorem natDegree_hirzebruchEulerianPoly [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).natDegree = m - 1 := by
  refine le_antisymm (natDegree_hirzebruchEulerianPoly_le R m) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_pred_hirzebruchEulerianPoly R hm]
  exact one_ne_zero

/-- Over a nontrivial semiring $R$, `hirzebruchEulerianPoly R m` has `degree` equal to
`(m - 1 : ℕ)` for every $m \ge 1$. -/
theorem degree_hirzebruchEulerianPoly [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).degree = (m - 1 : ℕ) := by
  rw [degree_eq_natDegree (hirzebruchEulerianPoly_ne_zero R hm),
    natDegree_hirzebruchEulerianPoly R hm]

/-- Over any semiring $R$, `hirzebruchEulerianPoly R m` is monic for every $m \ge 1$. -/
theorem monic_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_hirzebruchEulerianPoly R hm,
    coeff_pred_hirzebruchEulerianPoly R hm]

/-- Over any semiring $R$, `hirzebruchEulerianPoly R m` has leading coefficient $1$ for
$m \ge 1$. -/
theorem leadingCoeff_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).leadingCoeff = 1 :=
  (monic_hirzebruchEulerianPoly R hm).leadingCoeff

/-- Over any semiring $R$, `hirzebruchEulerianPoly R m` is self-reciprocal (palindromic) for every
$m \in \mathbb{N}$. -/
theorem isSelfReciprocal_hirzebruchEulerianPoly (m : ℕ) :
    (hirzebruchEulerianPoly R m).IsSelfReciprocal := by
  rcases m with _ | n
  · rw [hirzebruchEulerianPoly_zero]; exact isSelfReciprocal_zero
  · nontriviality R
    rw [isSelfReciprocal_iff_coeff]
    intro k hk
    have hdeg : (hirzebruchEulerianPoly R (n + 1)).natDegree = n := by
      simpa using natDegree_hirzebruchEulerianPoly R (Nat.succ_pos n)
    rw [hdeg] at hk ⊢
    rw [coeff_hirzebruchEulerianPoly_of_pos R (Nat.succ_pos n),
      coeff_hirzebruchEulerianPoly_of_pos R (Nat.succ_pos n)]
    have hsub := Nat.eulerianNumber_sub (Nat.succ_pos n) (Nat.lt_succ_of_le hk)
    rw [Nat.succ_sub_one] at hsub
    rw [hsub]

/-- Non-vacuity witness: over any nontrivial semiring $R$, there exists $m \in \mathbb{N}$ such that
`hirzebruchEulerianPoly R m` has positive degree and is self-reciprocal. -/
theorem exists_hirzebruchEulerianPoly_pos_natDegree [Nontrivial R] :
    ∃ m : ℕ, 0 < (hirzebruchEulerianPoly R m).natDegree ∧
      (hirzebruchEulerianPoly R m).IsSelfReciprocal :=
  ⟨2, by rw [natDegree_hirzebruchEulerianPoly R (by omega)]; decide,
    isSelfReciprocal_hirzebruchEulerianPoly R 2⟩

/-- For $m \ge 1$, evaluating `hirzebruchEulerianPoly R m` at $0$ gives $1$. -/
@[simp, grind =]
theorem eval_zero_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_hirzebruchEulerianPoly R hm]

/-- For $m \ge 1$, evaluating `hirzebruchEulerianPoly R m` at $1$ gives $m!$. -/
@[simp, grind =]
theorem eval_one_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    (hirzebruchEulerianPoly R m).eval 1 = m.factorial := by
  have hlt : (hirzebruchEulerianPoly R m).natDegree < m :=
    lt_of_le_of_lt (natDegree_hirzebruchEulerianPoly_le R m) (by omega)
  rw [eval_eq_sum_range' hlt 1]
  simp_rw [coeff_hirzebruchEulerianPoly_of_pos R hm, one_pow, mul_one]
  rw [← Nat.cast_sum, Nat.sum_eulerianNumber hm]

/-- Semiring form of the Hirzebruch differential recurrence: for every $m \ge 1$,
$p_{m + 1}(X) + X^2 p_m'(X) = (1 + m X) p_m(X) + X p_m'(X)$ in $R[X]$. -/
theorem hirzebruchEulerianPoly_succ_add_X_sq_mul_derivative {m : ℕ} (hm : 1 ≤ m) :
    hirzebruchEulerianPoly R (m + 1) + X ^ 2 * derivative (hirzebruchEulerianPoly R m) =
      (1 + C (m : R) * X) * hirzebruchEulerianPoly R m + X * derivative (hirzebruchEulerianPoly R m)
      := by
  ext n
  have h1 : 1 ≤ m + 1 := Nat.succ_pos m
  rw [coeff_add, coeff_hirzebruchEulerianPoly_of_pos R h1, coeff_add, add_mul, one_mul, coeff_add,
    mul_assoc, coeff_C_mul]
  match n with
  | 0 =>
    simp [coeff_hirzebruchEulerianPoly_of_pos R hm]
  | 1 =>
    rw [coeff_X_pow_mul']
    have hcoeff : (X * derivative (hirzebruchEulerianPoly R m)).coeff 1 =
        (hirzebruchEulerianPoly R m).coeff 1 := by
      rw [coeff_X_mul, coeff_derivative]; simp
    rw [ite_eq_right (by omega), add_zero, hcoeff, coeff_X_mul,
      coeff_hirzebruchEulerianPoly_of_pos R hm, coeff_hirzebruchEulerianPoly_of_pos R hm,
      Nat.eulerianNumber_succ_succ]
    have hnat :
        (0 + 2) * m.eulerianNumber (0 + 1) + (m - 0) * m.eulerianNumber 0 =
          m.eulerianNumber 1 + m * m.eulerianNumber 0 + m.eulerianNumber 1 := by
      simp only [Nat.zero_add, Nat.sub_zero]
      omega
    simpa only [Nat.cast_add, Nat.cast_mul] using congr_arg (Nat.cast : ℕ → R) hnat
  | k + 2 =>
    rw [coeff_X_pow_mul' (p := derivative (hirzebruchEulerianPoly R m)) (n := 2) (d := k + 2),
      ite_eq_left (by omega), show k + 2 - 2 = k by omega, coeff_derivative,
      coeff_X_mul, coeff_X_mul, coeff_derivative, Nat.eulerianNumber_succ_succ]
    simp_rw [coeff_hirzebruchEulerianPoly_of_pos R hm]
    by_cases hkm : k + 1 ≤ m
    · have hsub : (m - (k + 1) : ℕ) + (k + 1) = m := Nat.sub_add_cancel hkm
      have hnat :
          ((k + 1 + 2) * m.eulerianNumber (k + 2) + (m - (k + 1)) * m.eulerianNumber (k + 1)) +
            m.eulerianNumber (k + 1) * (k + 1) =
          m.eulerianNumber (k + 2) + m * m.eulerianNumber (k + 1) +
            m.eulerianNumber (k + 2) * (k + 1 + 1) := by
        have h1' : (m - (k + 1)) * m.eulerianNumber (k + 1) +
            m.eulerianNumber (k + 1) * (k + 1) = m * m.eulerianNumber (k + 1) := by
          rw [mul_comm (m.eulerianNumber (k + 1)) (k + 1), ← add_mul, hsub]
        have h2' : (k + 1 + 2) * m.eulerianNumber (k + 2) =
            m.eulerianNumber (k + 2) + m.eulerianNumber (k + 2) * (k + 1 + 1) := by ring
        omega
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using congr_arg (Nat.cast : ℕ → R) hnat
    · have hle1 : m ≤ k + 1 := Nat.le_of_not_le hkm
      have hle2 : m ≤ k + 2 := Nat.le_succ_of_le hle1
      rw [Nat.eulerianNumber_eq_zero_of_le hm hle1, Nat.eulerianNumber_eq_zero_of_le hm hle2]
      simp

end Semiring

section Map

/-- Ring homomorphisms preserve `Polynomial.hirzebruchEulerianPoly`. -/
theorem map_hirzebruchEulerianPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) :
    (hirzebruchEulerianPoly R m).map f = hirzebruchEulerianPoly S m := by
  ext k
  rw [coeff_map, coeff_hirzebruchEulerianPoly, coeff_hirzebruchEulerianPoly]
  split_ifs <;> simp

end Map

section Ring

variable (R : Type*) [Ring R]

/-- **Hirzebruch differential recurrence**: over any ring $R$ and for every $m \ge 1$,
$p_{m + 1}(X) = (1 + m X) p_m(X) + X (1 - X) p_m'(X)$ in $R[X]$. -/
theorem hirzebruchEulerianPoly_succ {m : ℕ} (hm : 1 ≤ m) :
    hirzebruchEulerianPoly R (m + 1) =
      (1 + C (m : R) * X) * hirzebruchEulerianPoly R m +
        X * (1 - X) * derivative (hirzebruchEulerianPoly R m) := by
  have h := hirzebruchEulerianPoly_succ_add_X_sq_mul_derivative R hm
  have hmul : X * (1 - X) * derivative (hirzebruchEulerianPoly R m) =
      X * derivative (hirzebruchEulerianPoly R m) -
        X ^ 2 * derivative (hirzebruchEulerianPoly R m) := by
    rw [mul_sub, mul_one, ← sq, sub_mul]
  rw [hmul, ← add_sub_assoc]
  exact eq_sub_of_add_eq h

end Ring

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- For every $m \ge 1$, the univariate polynomial `hirzebruchEulerianPoly R m` coincides with the
homogeneous bivariate Eulerian polynomial `Equiv.Perm.eulerianPoly` evaluated at `(X, 1)`. -/
theorem hirzebruchEulerianPoly_eq_eulerianPoly {m : ℕ} (hm : 1 ≤ m) :
    hirzebruchEulerianPoly R m = Equiv.Perm.eulerianPoly (X : R[X]) 1 m := by
  rw [hirzebruchEulerianPoly_def, Equiv.Perm.eulerianPoly_eq_sum_eulerianNumber _ _ hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, map_natCast]

/-- Sharpness witness for `hirzebruchEulerianPoly_eq_eulerianPoly`: over any nontrivial commutative
semiring $R$, `hirzebruchEulerianPoly R 0` (`0`) differs from
`Equiv.Perm.eulerianPoly (X : R[X]) 1 0` (`1`). -/
theorem hirzebruchEulerianPoly_zero_ne_eulerianPoly [Nontrivial R] :
    hirzebruchEulerianPoly R 0 ≠ Equiv.Perm.eulerianPoly (X : R[X]) 1 0 := by
  rw [hirzebruchEulerianPoly_zero, Equiv.Perm.eulerianPoly_zero]
  exact zero_ne_one

/-- Functional equation of `hirzebruchEulerianPoly R m` at units $x \in R^\times$: for every
$m \ge 1$, $x^{m - 1} p_m(x^{-1}) = p_m(x)$. -/
theorem pow_mul_eval_unit_inv_hirzebruchEulerianPoly {m : ℕ} (hm : 1 ≤ m) (x : Rˣ) :
    (x : R) ^ (m - 1) * (hirzebruchEulerianPoly R m).eval ((x⁻¹ : Rˣ) : R) =
      (hirzebruchEulerianPoly R m).eval (x : R) := by
  nontriviality R
  have h := (isSelfReciprocal_hirzebruchEulerianPoly R m).pow_mul_eval_unit_inv x
  rwa [natDegree_hirzebruchEulerianPoly R hm] at h

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- For every even $m \in \mathbb{N}$, `hirzebruchEulerianPoly R m` vanishes at $-1$. -/
theorem eval_neg_one_hirzebruchEulerianPoly_of_even {m : ℕ} (hm : Even m) :
    (hirzebruchEulerianPoly R m).eval (-1) = 0 := by
  rcases m with _ | n
  · simp
  · nontriviality R
    have hodd : Odd (hirzebruchEulerianPoly R (n + 1)).natDegree := by
      rw [natDegree_hirzebruchEulerianPoly R (Nat.succ_pos n), Nat.succ_sub_one]
      obtain ⟨k, hk⟩ := hm
      exact ⟨k - 1, by omega⟩
    exact (isSelfReciprocal_hirzebruchEulerianPoly R (n + 1)).eval_neg_one_eq_zero_of_odd hodd

/-- For every even $m \in \mathbb{N}$, $X + 1$ divides `hirzebruchEulerianPoly R m` in $R[X]$. -/
theorem X_add_one_dvd_hirzebruchEulerianPoly_of_even {m : ℕ} (hm : Even m) :
    X + 1 ∣ hirzebruchEulerianPoly R m := by
  have hX1 : (X + 1 : R[X]) = X - C (-1) := by simp [sub_eq_add_neg]
  rw [hX1, dvd_iff_isRoot]
  exact eval_neg_one_hirzebruchEulerianPoly_of_even R hm

end CommRing

end Polynomial

/-! ### Formal power series identities for Hirzebruch–Eulerian polynomials -/

namespace PowerSeries

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Positive-coefficient generating series identity over any commutative semiring $R$: for every
$m \ge 1$,
$$
  X \cdot p_m(X) \cdot \sum_{n = 0}^\infty \binom{m + n}{m} X^n = \sum_{r = 0}^\infty r^m X^r.
$$ -/
theorem X_mul_hirzebruchEulerianPoly_mul_mk_choose {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) *
        PowerSeries.mk (fun n ↦ (Nat.choose (m + n) m : R)) =
      PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ m) := by
  ext r
  rw [coeff_mk]
  cases r with
  | zero =>
    rw [mul_assoc, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      Nat.cast_zero, zero_pow (by omega)]
  | succ n =>
    rw [mul_assoc, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        coeff i (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) *
          coeff j (mk fun n ↦ (Nat.choose (m + n) m : R)))]
    simp_rw [Polynomial.coeff_coe, Polynomial.coeff_hirzebruchEulerianPoly_of_pos R hm, coeff_mk]
    have hbig1 :
        ∑ k ∈ Finset.range (n + 1), (m.eulerianNumber k : R) * (Nat.choose (m + (n - k)) m : R) =
          ∑ k ∈ Finset.range (n + 1 + m),
            (m.eulerianNumber k : R) * (Nat.choose (n + 1 + m - 1 - k) m : R) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_right (n + 1) m))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [show m + (n - k) = n + 1 + m - 1 - k by omega]
      · intro k _ hnot
        have hkn : n + 1 ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
        have hlt : n + 1 + m - 1 - k < m := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    have hbig2 :
        ∑ k ∈ Finset.range m, (m.eulerianNumber k : R) * (Nat.choose (n + 1 + m - 1 - k) m : R) =
          ∑ k ∈ Finset.range (n + 1 + m),
            (m.eulerianNumber k : R) * (Nat.choose (n + 1 + m - 1 - k) m : R) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.le_add_left m (n + 1)))]
      intro k _ hnot
      have hkm : m ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hnot)
      rw [Nat.eulerianNumber_eq_zero_of_le hm hkm, Nat.cast_zero, zero_mul]
    rw [hbig1, ← hbig2]
    have hw := Nat.worpitzky_identity hm (n + 1)
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using congr_arg (Nat.cast : ℕ → R) hw

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

/-- Inverse-power generating series identity over any commutative ring $R$ expressed via
`PowerSeries.invOneSubPow`: for every $m \ge 1$,
$$
  X \cdot p_m(X) \cdot (1 - X)^{-(m + 1)} = \sum_{r = 0}^\infty r^m X^r.
$$ -/
theorem X_mul_hirzebruchEulerianPoly_mul_invOneSubPow {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) *
        (PowerSeries.invOneSubPow R (m + 1) : R⟦X⟧) =
      PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ m) := by
  rw [invOneSubPow_val_succ_eq_mk_add_choose]
  exact X_mul_hirzebruchEulerianPoly_mul_mk_choose R hm

/-- Generating series identity for Eulerian polynomials over any commutative ring $R$: for every
$m \ge 1$,
$$
  (1 - X)^{m + 1} \sum_{r = 0}^\infty r^m X^r = X \cdot p_m(X).
$$ -/
theorem one_sub_X_pow_mul_sum_pow {m : ℕ} (hm : 1 ≤ m) :
    (1 - PowerSeries.X) ^ (m + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ m) =
      PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) := by
  rw [← X_mul_hirzebruchEulerianPoly_mul_invOneSubPow R hm]
  calc
    (1 - PowerSeries.X) ^ (m + 1) *
        (PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) *
          (PowerSeries.invOneSubPow R (m + 1) : R⟦X⟧))
      = PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) *
          ((PowerSeries.invOneSubPow R (m + 1) : R⟦X⟧) * (1 - PowerSeries.X) ^ (m + 1)) := by ring
    _ = PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) * 1 := by
          rw [invOneSubPow_val_succ_eq_mk_add_choose, mk_add_choose_mul_one_sub_pow_eq_one]
    _ = PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) := mul_one _

/-- Generating series identity over any commutative ring $R$ expressed using
`PowerSeries.invOfUnit (1 - PowerSeries.X) 1`. -/
theorem X_mul_hirzebruchEulerianPoly_mul_invOfUnit {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R m : R⟦X⟧) *
        (PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ (m + 1) =
      PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ m) := by
  have hconst : constantCoeff (1 - PowerSeries.X : R⟦X⟧) = (1 : Rˣ) := by simp
  have hinv : invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 = (invOneSubPow R 1 : R⟦X⟧) := by
    have hmul : (1 - PowerSeries.X : R⟦X⟧) * invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 = 1 :=
      mul_invOfUnit (1 - PowerSeries.X) 1 hconst
    have h1 : (invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X : R⟦X⟧) = 1 := by
      have h := mk_add_choose_mul_one_sub_pow_eq_one R 0
      simpa [invOneSubPow_val_succ_eq_mk_add_choose, pow_one] using h
    calc
      invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1
        = 1 * invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 := (one_mul _).symm
      _ = ((invOneSubPow R 1 : R⟦X⟧) * (1 - PowerSeries.X : R⟦X⟧)) *
            invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1 := by rw [h1]
      _ = (invOneSubPow R 1 : R⟦X⟧) *
            ((1 - PowerSeries.X : R⟦X⟧) * invOfUnit (1 - PowerSeries.X : R⟦X⟧) 1) := mul_assoc _ _ _
      _ = (invOneSubPow R 1 : R⟦X⟧) := by rw [hmul, mul_one]
  have hpow : (invOneSubPow R 1 : R⟦X⟧) ^ (m + 1) = (invOneSubPow R (m + 1) : R⟦X⟧) := by
    rw [invOneSubPow_val_succ_eq_mk_add_choose, invOneSubPow_val_succ_eq_mk_add_choose]
    have h0 : (mk fun n ↦ ((0 + n).choose 0 : R) : R⟦X⟧) = mk 1 := by ext n; simp
    rw [h0, mk_one_pow_eq_mk_choose_add]
  rw [hinv, hpow]
  exact X_mul_hirzebruchEulerianPoly_mul_invOneSubPow R hm

/-- Sharpness witness for `one_sub_X_pow_mul_sum_pow`: over any nontrivial commutative ring $R$,
the identity fails at $m = 0$ (where the LHS has constant coefficient $1$ and the RHS is $0$). -/
theorem one_sub_X_pow_mul_sum_pow_zero_ne [Nontrivial R] :
    (1 - PowerSeries.X) ^ (0 + 1) * PowerSeries.mk (fun r : ℕ ↦ (r : R) ^ 0) ≠
      PowerSeries.X * (Polynomial.hirzebruchEulerianPoly R 0 : R⟦X⟧) := fun h ↦ by
  have h0 := congr_arg (coeff 0) h
  simp only [Polynomial.hirzebruchEulerianPoly_zero, Polynomial.coe_zero, mul_zero, map_zero,
    coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, map_sub, map_one, constantCoeff_X,
    sub_zero, one_pow, one_mul, constantCoeff_mk, pow_zero] at h0
  exact one_ne_zero h0

end CommRing

section Field

variable (K : Type*) [Field K]

/-- Over any field $K$, the formal power series $\sum_{r = 0}^\infty r^m X^r$ equals
$X \cdot p_m(X) \cdot ((1 - X)^{m + 1})^{-1}$ for every $m \ge 1$. -/
theorem mk_pow_eq_X_mul_hirzebruchEulerianPoly_mul_inv {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.mk (fun r : ℕ ↦ (r : K) ^ m) =
      PowerSeries.X * (Polynomial.hirzebruchEulerianPoly K m : K⟦X⟧) *
        ((1 - PowerSeries.X : K⟦X⟧) ^ (m + 1))⁻¹ := by
  have hconst : constantCoeff ((1 - PowerSeries.X : K⟦X⟧) ^ (m + 1)) ≠ 0 := by simp
  rw [eq_mul_inv_iff_mul_eq hconst, mul_comm]
  exact one_sub_X_pow_mul_sum_pow K hm

end Field

end PowerSeries

/-! ### Explicit alternating-sum formula for Eulerian numbers -/

namespace Nat

private lemma coeff_one_sub_X_pow {R : Type*} [CommRing R] (n j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : R⟦X⟧) ^ n) = (-1 : R) ^ j * (n.choose j : R) := by
  have hcoe : (1 - PowerSeries.X : R⟦X⟧) ^ n = (((1 - Polynomial.X : R[X]) ^ n).toPowerSeries) := by
    simp
  rw [hcoe, Polynomial.coeff_coe]
  have hbin : (1 - Polynomial.X : R[X]) ^ n =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C ((-1 : R) ^ i * (n.choose i : R)) *
        Polynomial.X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.C_mul]
    ring
  rw [hbin, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hlt
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun h ↦ hlt (Finset.mem_range.mpr
      (Nat.lt_succ_of_le h))), Nat.cast_zero, mul_zero]

/-- **Euler's explicit alternating-sum formula** for Eulerian numbers: in any commutative ring $R$,
for every $m \ge 1$ and $k \in \mathbb{N}$,
$$
  E(m, k) = \sum_{j = 0}^k (-1)^j \binom{m + 1}{j} (k + 1 - j)^m.
$$ -/
theorem cast_eulerianNumber_eq_sum {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (m.eulerianNumber k : R) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * ((m + 1).choose j : R) * ((k + 1 - j : ℕ) : R) ^ m := by
  have h := congr_arg (PowerSeries.coeff (k + 1)) (PowerSeries.one_sub_X_pow_mul_sum_pow R hm)
  rw [PowerSeries.coeff_succ_X_mul, Polynomial.coeff_coe,
    Polynomial.coeff_hirzebruchEulerianPoly_of_pos R hm] at h
  rw [← h, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ (m + 1)) *
        PowerSeries.coeff j (PowerSeries.mk fun r : ℕ ↦ (r : R) ^ m))]
  simp_rw [coeff_one_sub_X_pow, PowerSeries.coeff_mk]
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_pow (by omega), mul_zero, add_zero]

end Nat
