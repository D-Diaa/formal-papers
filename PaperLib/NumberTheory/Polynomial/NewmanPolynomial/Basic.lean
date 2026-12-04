module

public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic

import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Newman
import Mathlib.Algebra.Polynomial.CoeffList

/-!
# Newman Polynomials: Structure, Evaluation Bounds, Binary Digits, and Exponent Gaps

This module develops the foundational structural, arithmetic, and multiplicative theory of
Newman polynomials (`PaperLib.Polynomial.IsNewmanPoly`, defined in
`PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic` as nonzero integer polynomials with
coefficients in $\{0, 1\}$ and constant term $1$, with monicity and reversal invariance proved in
`PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Newman`):

1. **Structural API**: $\{0, 1\}$-coefficient extraction, leading coefficient $1$, binomials
   $X^r + 1$ ($r \ge 1$), lacunary geometric sums $\sum_{j=0}^{r} X^{jk}$ ($k \ge 1$), degree
   preservation under reversal (`Polynomial.reverse`), and shifted-sum closure (`shift_add` and
   `sum_shift`).
2. **Evaluation bounds and congruence**: lower and upper bounds on $p(b)$ for integer bases
   $b \ge 1$ and $b \ge 2$ (`b ^ p.natDegree ≤ p.eval b`, strictness for positive degree,
   `(b - 1) * p.eval b < b ^ (p.natDegree + 1)`, and the real bound
   `(p.eval b : ℝ) < b / (b - 1) * b ^ p.natDegree`), positivity for $b \ge 0$, and the
   congruence `p.eval b ≡ 1 [ZMOD b]`.
3. **Base-$b$ digit characterization**: equivalence between $n = p(b)$ ($b \ge 2$,
   $n \in \mathbb{N}$) and $n > 0$, $n \equiv 1 \pmod{b}$, with all base-$b$ digits in $\{0, 1\}$;
   binary consequences for odd and even integers and powers of $2$ times Newman values.
4. **Exponent gap sets and multiplication**: `PaperLib.Polynomial.exponentGaps` capturing positive
   differences between support exponents, disjointness criterion
   `IsNewmanPoly (s * t) ↔ Disjoint (exponentGaps s) (exponentGaps t)`, degree-gap sufficiency,
   shift-sum divisibility helpers (`sum_X_pow_mul_eq_mul_of_forall_eq_mul` and its evaluation and
   divisibility forms), and positive/negative witnesses.

## Main definitions

- `PaperLib.Polynomial.exponentGaps`: the finite set of positive exponent differences between
  distinct nonzero terms of a polynomial.

## Main results

- `PaperLib.Polynomial.IsNewmanPoly.coeff_eq_zero_or_one`,
  `PaperLib.Polynomial.IsNewmanPoly.leadingCoeff_eq_one`,
  `PaperLib.Polynomial.isNewmanPoly_X_pow_add_one`,
  `PaperLib.Polynomial.not_isNewmanPoly_X_pow_zero_add_one`,
  `PaperLib.Polynomial.isNewmanPoly_geomSum`,
  `PaperLib.Polynomial.not_isNewmanPoly_geomSum_zero`,
  `PaperLib.Polynomial.IsNewmanPoly.natDegree_reverse`,
  `PaperLib.Polynomial.IsNewmanPoly.shift_add`,
  `PaperLib.Polynomial.IsNewmanPoly.natDegree_shift_add`,
  `PaperLib.Polynomial.IsNewmanPoly.sum_shift`,
  `PaperLib.Polynomial.IsNewmanPoly.natDegree_sum_shift`,
  `PaperLib.Polynomial.IsNewmanPoly.sum_shift_of_natDegree_lt`.
- `PaperLib.Polynomial.IsNewmanPoly.eval_ge_pow`,
  `PaperLib.Polynomial.IsNewmanPoly.pow_lt_eval_of_natDegree_pos`,
  `PaperLib.Polynomial.IsNewmanPoly.eval_mul_sub_one_lt`,
  `PaperLib.Polynomial.IsNewmanPoly.eval_lt_div_sub_one_mul_pow`,
  `PaperLib.Polynomial.IsNewmanPoly.eval_modEq_one`,
  `PaperLib.Polynomial.IsNewmanPoly.eval_pos`.
- `PaperLib.Polynomial.exists_isNewmanPoly_eval_eq_iff`,
  `PaperLib.Polynomial.exists_isNewmanPoly_eval_two_of_odd`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_eval_two_of_even`,
  `PaperLib.Polynomial.not_exists_isNewmanPoly_eval_two_of_even_int`,
  `PaperLib.Polynomial.exists_pow_mul_isNewmanPoly_eval_two`.
- `PaperLib.Polynomial.exponentGaps_def`, `PaperLib.Polynomial.mem_exponentGaps_iff`,
  `PaperLib.Polynomial.exponentGaps_one`, `PaperLib.Polynomial.exponentGaps_X_pow_add_one`,
  `PaperLib.Polynomial.pos_of_mem_exponentGaps`,
  `PaperLib.Polynomial.le_natDegree_of_mem_exponentGaps`,
  `PaperLib.Polynomial.IsNewmanPoly.mul_isNewmanPoly_iff_disjoint_exponentGaps`,
  `PaperLib.Polynomial.IsNewmanPoly.mul_isNewmanPoly_of_natDegree_lt`,
  `PaperLib.Polynomial.sum_X_pow_mul_eq_mul_of_forall_eq_mul`,
  `PaperLib.Polynomial.eval_sum_X_pow_mul_eq_mul_of_forall_eq_mul`,
  `PaperLib.Polynomial.dvd_sum_X_pow_mul_of_forall_dvd`,
  `PaperLib.Polynomial.eval_dvd_eval_sum_X_pow_mul_of_forall_dvd`,
  `PaperLib.Polynomial.isNewmanPoly_X_pow_three_add_one_mul_X_add_one`,
  `PaperLib.Polynomial.not_isNewmanPoly_X_add_one_mul_self`.

## References

- P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*,
  Graduate Texts in Mathematics, Springer New York (1995), DOI: `10.1007/978-1-4612-0793-1`.
- A. Schinzel, *Polynomials with Special Regard to Reducibility*,
  Encyclopedia of Mathematics and its Applications **77**, Cambridge University Press (2000),
  DOI: `10.1017/cbo9780511542916`.
- P. Borwein, *Computational Excursions in Analysis and Number Theory*,
  Springer (2002), DOI: `10.1007/978-0-387-21652-2`.
- A. M. Odlyzko and B. Poonen, *Zeros of polynomials with 0, 1 coefficients*,
  L'Enseignement Mathématique (1993), DOI: `10.5169/seals-60430`.
- P. Borwein and K.-K. Choi, *Explicit merit factor formulae for Fekete and Turyn polynomials*,
  Transactions of the American Mathematical Society **354** (2001), 219–234,
  DOI: `10.1090/s0002-9947-01-02859-8`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Structural API for Newman Polynomials -/

section Structural

/-- Every coefficient of a Newman polynomial is $0$ or $1$. -/
theorem IsNewmanPoly.coeff_eq_zero_or_one {p : ℤ[X]} (hp : IsNewmanPoly p)
    (k : ℕ) : p.coeff k = 0 ∨ p.coeff k = 1 :=
  (isNewmanPoly_iff p).mp hp |>.1 k

/-- Every Newman polynomial has leading coefficient $1$. -/
theorem IsNewmanPoly.leadingCoeff_eq_one {p : ℤ[X]} (hp : IsNewmanPoly p) :
    p.leadingCoeff = 1 :=
  hp.coeff_natDegree_eq_one

/-- For every $r \ge 1$, the binomial $X^r + 1$ is a Newman polynomial. -/
theorem isNewmanPoly_X_pow_add_one {r : ℕ} (hr : 1 ≤ r) :
    IsNewmanPoly (X ^ r + 1 : ℤ[X]) := by
  rw [isNewmanPoly_iff]
  constructor
  · intro k
    rw [coeff_add, coeff_X_pow, coeff_one]
    split_ifs with hkr hk0
    · omega
    · simp
    · simp
    · simp
  · simp [Nat.ne_of_lt hr]

/-- Sharpness witness: $X^0 + 1 = 2$ is not a Newman polynomial. -/
theorem not_isNewmanPoly_X_pow_zero_add_one :
    ¬ IsNewmanPoly (X ^ 0 + 1 : ℤ[X]) := by
  intro h
  have hc0 := h.coeff_zero_eq_one
  simp at hc0

/-- For every $r \in \mathbb{N}$ and $k \ge 1$, the sparse geometric sum $\sum_{j=0}^{r} X^{j k}$
is a Newman polynomial. -/
theorem isNewmanPoly_geomSum (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    IsNewmanPoly (∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j * k)) := by
  rw [isNewmanPoly_iff]
  have hinj : Function.Injective (fun j : ℕ ↦ j * k) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_right hk hab
  constructor
  · intro m
    rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    by_cases hex : ∃ j ∈ Finset.range (r + 1), j * k = m
    · obtain ⟨j₀, hj₀, hjk⟩ := hex
      right
      rw [Finset.sum_eq_single j₀]
      · simp [hjk]
      · intro j _ hne
        have hne' : m ≠ j * k := fun h ↦ hne (hinj (h.symm.trans hjk.symm))
        rw [ite_eq_right hne']
      · intro hnot
        exact absurd hj₀ hnot
    · left
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : m ≠ j * k := fun h ↦ hex ⟨j, hj, h.symm⟩
      rw [ite_eq_right hne]
  · rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have hne : (0 : ℕ) ≠ j * k := (Nat.mul_ne_zero hj0 (by omega)).symm
      rw [ite_eq_right hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot

/-- Sharpness witness: for $k = 0$ and $r = 1$, $\sum_{j=0}^{1} X^{j \cdot 0} = 2$ is not a
Newman polynomial. -/
theorem not_isNewmanPoly_geomSum_zero :
    ¬ IsNewmanPoly (∑ j ∈ Finset.range 2, (X : ℤ[X]) ^ (j * 0)) := by
  intro h
  have hc0 := h.coeff_zero_eq_one
  simp at hc0

/-- Reversal preserves the natural degree of a Newman polynomial. -/
theorem IsNewmanPoly.natDegree_reverse {p : ℤ[X]} (hp : IsNewmanPoly p) :
    p.reverse.natDegree = p.natDegree := by
  have htr : p.natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]
    right
    rw [hp.coeff_zero_eq_one]
    exact one_ne_zero
  rw [reverse_natDegree, htr, Nat.sub_zero]

/-- If $p$ and $q$ are Newman polynomials and $\mathrm{natDegree}(p) < n$, then $p + X^n q$ is
a Newman polynomial. -/
theorem IsNewmanPoly.shift_add {p q : ℤ[X]} (hp : IsNewmanPoly p)
    (hq : IsNewmanPoly q) {n : ℕ} (hn : p.natDegree < n) :
    IsNewmanPoly (p + X ^ n * q) := by
  rw [isNewmanPoly_iff]
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
  constructor
  · intro k
    rw [coeff_add, coeff_X_pow_mul']
    by_cases hk : n ≤ k
    · have hpk : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hn hk)
      rw [hpk, zero_add, ite_eq_left hk]
      exact IsNewmanPoly.coeff_eq_zero_or_one hq (k - n)
    · rw [ite_eq_right hk, add_zero]
      exact IsNewmanPoly.coeff_eq_zero_or_one hp k
  · rw [coeff_add, coeff_X_pow_mul', ite_eq_right (Nat.not_le_of_gt hn_pos), add_zero]
    exact hp.coeff_zero_eq_one

/-- For any polynomial $p$ and Newman polynomial $q$ with $\mathrm{natDegree}(p) < n$, the
natural degree of $p + X^n q$ is $n + \mathrm{natDegree}(q)$. -/
theorem IsNewmanPoly.natDegree_shift_add {p q : ℤ[X]} (hq : IsNewmanPoly q)
    {n : ℕ} (hn : p.natDegree < n) : (p + X ^ n * q).natDegree = n + q.natDegree := by
  have hXq_ne : X ^ n * q ≠ 0 := mul_ne_zero (pow_ne_zero n X_ne_zero) hq.ne_zero
  have hXq_deg : (X ^ n * q).natDegree = n + q.natDegree := by
    rw [(monic_X_pow n).natDegree_mul' hq.ne_zero, natDegree_X_pow]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [zero_add, hXq_deg]
  · have hdeg_lt : p.degree < (X ^ n * q).degree := by
      rw [degree_eq_natDegree hp0, degree_eq_natDegree hXq_ne, hXq_deg, Nat.cast_lt]
      omega
    rw [natDegree_add_eq_right_of_degree_lt hdeg_lt, hXq_deg]

private lemma natDegree_sum_shift_aux {w : ℕ} {n : ℕ → ℕ}
    {p : ℕ → ℤ[X]} (hp : ∀ j < w, IsNewmanPoly (p j))
    (hgap : ∀ j, j + 1 < w → n j + (p j).natDegree < n (j + 1)) :
    ∀ m, 1 ≤ m → m ≤ w →
      (∑ j ∈ Finset.range m, X ^ n j * p j).natDegree = n (m - 1) + (p (m - 1)).natDegree := by
  intro m hm hmw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self]
    rw [(monic_X_pow (n 0)).natDegree_mul' (hp 0 hmw).ne_zero, natDegree_X_pow]
  | succ k ih =>
    have ihdeg := ih (by omega) (by omega)
    rw [Finset.sum_range_succ]
    have hlt : (∑ j ∈ Finset.range (k + 1), X ^ n j * p j).natDegree < n (k + 1) := by
      rw [ihdeg]
      simpa using hgap k (by omega)
    rw [IsNewmanPoly.natDegree_shift_add (hp (k + 1) hmw) hlt]
    simp

/-- A finite shifted sum $\sum_{j=0}^{w-1} X^{n_j} p_j$ of Newman polynomials is a Newman
polynomial whenever $w \ge 1$, $n_0 = 0$, and $n_j + \mathrm{natDegree}(p_j) < n_{j+1}$ for all
$j + 1 < w$. -/
theorem IsNewmanPoly.sum_shift {w : ℕ} (hw : 1 ≤ w) {n : ℕ → ℕ} (hn0 : n 0 = 0)
    {p : ℕ → ℤ[X]} (hp : ∀ j < w, IsNewmanPoly (p j))
    (hgap : ∀ j, j + 1 < w → n j + (p j).natDegree < n (j + 1)) :
    IsNewmanPoly (∑ j ∈ Finset.range w, X ^ n j * p j) := by
  suffices h : ∀ m, 1 ≤ m → m ≤ w →
      IsNewmanPoly (∑ j ∈ Finset.range m, X ^ n j * p j) from
    h w hw le_rfl
  intro m hm hmw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simpa [hn0] using hp 0 hmw
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlt : (∑ j ∈ Finset.range (k + 1), X ^ n j * p j).natDegree < n (k + 1) := by
      rw [natDegree_sum_shift_aux hp hgap (k + 1) (by omega) (by omega)]
      simpa using hgap k (by omega)
    exact IsNewmanPoly.shift_add (ih (by omega) (by omega)) (hp (k + 1) hmw) hlt

/-- Natural degree of a strictly separated shifted sum of Newman polynomials. -/
theorem IsNewmanPoly.natDegree_sum_shift {w : ℕ} (hw : 1 ≤ w) {n : ℕ → ℕ}
    {p : ℕ → ℤ[X]} (hp : ∀ j < w, IsNewmanPoly (p j))
    (hgap : ∀ j, j + 1 < w → n j + (p j).natDegree < n (j + 1)) :
    (∑ j ∈ Finset.range w, X ^ n j * p j).natDegree = n (w - 1) + (p (w - 1)).natDegree :=
  natDegree_sum_shift_aux hp hgap w hw le_rfl

/-- Shifted-sum Newman closure under explicit partial-sum degree separation
$\mathrm{natDegree}\bigl(\sum_{i < j} X^{n_i} p_i\bigr) < n_j$. -/
theorem IsNewmanPoly.sum_shift_of_natDegree_lt {w : ℕ} (hw : 1 ≤ w) {n : ℕ → ℕ} (hn0 : n 0 = 0)
    {p : ℕ → ℤ[X]} (hp : ∀ j < w, IsNewmanPoly (p j))
    (hgap : ∀ j, 0 < j → j < w → (∑ i ∈ Finset.range j, X ^ n i * p i).natDegree < n j) :
    IsNewmanPoly (∑ j ∈ Finset.range w, X ^ n j * p j) := by
  suffices h : ∀ m, 1 ≤ m → m ≤ w →
      IsNewmanPoly (∑ j ∈ Finset.range m, X ^ n j * p j) from
    h w hw le_rfl
  intro m hm hmw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simpa [hn0] using hp 0 hmw
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact IsNewmanPoly.shift_add (ih (by omega) (by omega)) (hp (k + 1) hmw)
      (hgap (k + 1) (by omega) hmw)

end Structural

/-! ### Evaluation Bounds and Congruences -/

section EvalBounds

/-- For any Newman polynomial $p$ and integer $b \ge 1$, $b^{\mathrm{natDegree}(p)} \le p(b)$. -/
theorem IsNewmanPoly.eval_ge_pow {p : ℤ[X]} (hp : IsNewmanPoly p)
    {b : ℤ} (hb : 1 ≤ b) : b ^ p.natDegree ≤ p.eval b := by
  rw [eval_eq_sum_range]
  have hterm_nonneg : ∀ k ∈ Finset.range (p.natDegree + 1), 0 ≤ p.coeff k * b ^ k := by
    intro k _
    have hc : 0 ≤ p.coeff k := by
      rcases IsNewmanPoly.coeff_eq_zero_or_one hp k with h | h <;> simp [h]
    exact mul_nonneg hc (pow_nonneg (by omega) k)
  have hle : p.coeff p.natDegree * b ^ p.natDegree ≤
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * b ^ k :=
    Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.lt_succ_self _))
  rwa [hp.coeff_natDegree_eq_one, one_mul] at hle

/-- If $p$ is a Newman polynomial of positive degree and $b \ge 1$, then
$b^{\mathrm{natDegree}(p)} < p(b)$. -/
theorem IsNewmanPoly.pow_lt_eval_of_natDegree_pos {p : ℤ[X]}
    (hp : IsNewmanPoly p) {b : ℤ} (hb : 1 ≤ b) (hdeg : 0 < p.natDegree) :
    b ^ p.natDegree < p.eval b := by
  rw [eval_eq_sum_range]
  let f : ℕ → ℤ := fun k ↦ p.coeff k * b ^ k
  have hf_nonneg : ∀ k ∈ Finset.range (p.natDegree + 1), 0 ≤ f k := by
    intro k _
    have hc : 0 ≤ p.coeff k := by
      rcases IsNewmanPoly.coeff_eq_zero_or_one hp k with h | h <;> simp [h]
    exact mul_nonneg hc (pow_nonneg (by omega) k)
  have hsub : ({0, p.natDegree} : Finset ℕ) ⊆ Finset.range (p.natDegree + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle : ∑ k ∈ ({0, p.natDegree} : Finset ℕ), f k ≤
      ∑ k ∈ Finset.range (p.natDegree + 1), f k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hf_nonneg k hk
  have hpair : ∑ k ∈ ({0, p.natDegree} : Finset ℕ), f k = 1 + b ^ p.natDegree := by
    rw [Finset.sum_pair (Nat.ne_of_lt hdeg)]
    simp [f, hp.coeff_zero_eq_one, hp.coeff_natDegree_eq_one]
  linarith

/-- For any Newman polynomial $p$ and integer $b \ge 2$,
$(b - 1) p(b) < b^{\mathrm{natDegree}(p) + 1}$. -/
theorem IsNewmanPoly.eval_mul_sub_one_lt {p : ℤ[X]} (hp : IsNewmanPoly p)
    {b : ℤ} (hb : 2 ≤ b) :
    (b - 1) * p.eval b < b ^ (p.natDegree + 1) := by
  rw [eval_eq_sum_range]
  have hsum_le :
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * b ^ k ≤
        ∑ k ∈ Finset.range (p.natDegree + 1), b ^ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hc : p.coeff k ≤ 1 := by
      rcases IsNewmanPoly.coeff_eq_zero_or_one hp k with h | h <;> simp [h]
    calc
      p.coeff k * b ^ k ≤ 1 * b ^ k :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (by omega) k)
      _ = b ^ k := one_mul _
  have hmul : (b - 1) * ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * b ^ k ≤
      (b - 1) * ∑ k ∈ Finset.range (p.natDegree + 1), b ^ k :=
    mul_le_mul_of_nonneg_left hsum_le (by omega)
  rw [mul_geom_sum] at hmul
  omega

/-- Real-valued upper bound: for any Newman polynomial $p$ and integer $b \ge 2$,
$p(b) < \frac{b}{b - 1} b^{\mathrm{natDegree}(p)}$. -/
theorem IsNewmanPoly.eval_lt_div_sub_one_mul_pow {p : ℤ[X]}
    (hp : IsNewmanPoly p) {b : ℤ} (hb : 2 ≤ b) :
    ((p.eval b : ℤ) : ℝ) < (b : ℝ) / ((b : ℝ) - 1) * (b : ℝ) ^ p.natDegree := by
  have hz : (b - 1) * p.eval b < b ^ (p.natDegree + 1) :=
    IsNewmanPoly.eval_mul_sub_one_lt hp hb
  have hr : ((b : ℝ) - 1) * ((p.eval b : ℤ) : ℝ) < (b : ℝ) * (b : ℝ) ^ p.natDegree := by
    have hr0 : (((b - 1) * p.eval b : ℤ) : ℝ) < ((b ^ (p.natDegree + 1) : ℤ) : ℝ) := by
      exact_mod_cast hz
    simpa [pow_succ'] using hr0
  have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  calc
    ((p.eval b : ℤ) : ℝ) < ((b : ℝ) * (b : ℝ) ^ p.natDegree) / ((b : ℝ) - 1) := by
      rw [lt_div_iff₀ hb1]
      linarith
    _ = (b : ℝ) / ((b : ℝ) - 1) * (b : ℝ) ^ p.natDegree :=
      (div_mul_eq_mul_div _ _ _).symm

/-- For every integer $b$, $p(b) \equiv 1 \pmod{b}$ for any Newman polynomial $p$. -/
theorem IsNewmanPoly.eval_modEq_one {p : ℤ[X]} (hp : IsNewmanPoly p) (b : ℤ) :
    p.eval b ≡ 1 [ZMOD b] := by
  rw [Int.modEq_iff_dvd]
  have hdvd : b - 0 ∣ p.eval b - p.eval 0 := sub_dvd_eval_sub b 0 p
  rw [sub_zero, ← coeff_zero_eq_eval_zero, hp.coeff_zero_eq_one] at hdvd
  simpa [neg_sub] using dvd_neg.mpr hdvd

/-- For every integer $b \ge 0$ and every Newman polynomial $p$, $0 < p(b)$. -/
theorem IsNewmanPoly.eval_pos {p : ℤ[X]} (hp : IsNewmanPoly p)
    {b : ℤ} (hb : 0 ≤ b) : 0 < p.eval b := by
  rw [eval_eq_sum_range]
  have hterm_nonneg : ∀ k ∈ Finset.range (p.natDegree + 1), 0 ≤ p.coeff k * b ^ k := by
    intro k _
    have hc : 0 ≤ p.coeff k := by
      rcases IsNewmanPoly.coeff_eq_zero_or_one hp k with h | h <;> simp [h]
    exact mul_nonneg hc (pow_nonneg hb k)
  have hle : p.coeff 0 * b ^ 0 ≤ ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * b ^ k :=
    Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr (Nat.succ_pos _))
  rw [hp.coeff_zero_eq_one, pow_zero, mul_one] at hle
  omega

end EvalBounds

/-! ### Base-$b$ Digit Characterization -/

section Digits

private lemma eval_ofCoeffList_map_natCast (b : ℕ) (L : List ℕ) :
    (ofCoeffList (L.map (Nat.cast : ℕ → ℤ))).eval (b : ℤ) = ((Nat.ofDigits b L : ℕ) : ℤ) := by
  induction L with
  | nil => simp
  | cons d t ih =>
    simp only [List.map_cons, ofCoeffList_cons, eval_add, eval_C, eval_mul, eval_X, ih]
    rw [Nat.ofDigits_cons]
    push_cast
    rfl

/-- For an integer base $b \ge 2$ and $n \in \mathbb{N}$, there exists a Newman polynomial $p$
with $p(b) = n$ if and only if $n > 0$, $n \equiv 1 \pmod{b}$, and every base-$b$ digit of $n$
is $0$ or $1$. -/
theorem exists_isNewmanPoly_eval_eq_iff {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (∃ p : ℤ[X], IsNewmanPoly p ∧ p.eval (b : ℤ) = n) ↔
      0 < n ∧ n % b = 1 ∧ ∀ d ∈ Nat.digits b n, d = 0 ∨ d = 1 := by
  constructor
  · rintro ⟨p, hp, heval⟩
    have hpos_int : (0 : ℤ) < (n : ℤ) := by
      rw [← heval]
      exact IsNewmanPoly.eval_pos hp (by positivity)
    have hpos : 0 < n := by omega
    have hmod_int : (n : ℤ) ≡ 1 [ZMOD (b : ℤ)] := by
      rw [← heval]
      exact IsNewmanPoly.eval_modEq_one hp (b : ℤ)
    have hmod : n % b = 1 := by
      have h1 : (n : ℤ) % (b : ℤ) = (1 : ℤ) % (b : ℤ) := hmod_int
      have h1' : ((n % b : ℕ) : ℤ) = ((1 % b : ℕ) : ℤ) := by
        simpa using h1
      exact (Int.ofNat.inj h1').trans (Nat.mod_eq_of_lt (by omega))
    let L : List ℕ := (List.range (p.natDegree + 1)).map fun i ↦ (p.coeff i).toNat
    have hof_poly : ofCoeffList (L.map (Nat.cast : ℕ → ℤ)) = p := by
      ext k
      rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
      by_cases hk : k < p.natDegree + 1
      · simp only [List.getElem?_range hk, Option.map_some, Option.getD_some]
        rcases IsNewmanPoly.coeff_eq_zero_or_one hp k with h_val | h_val <;> simp [h_val]
      · have hk_gt : p.natDegree < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt hk_gt, List.getElem?_eq_none (by simpa using hk)]
        simp
    have hof_digits : Nat.ofDigits b L = n := by
      have hcast : ((Nat.ofDigits b L : ℕ) : ℤ) = (n : ℤ) := by
        rw [← eval_ofCoeffList_map_natCast, hof_poly, heval]
      exact Int.ofNat.inj hcast
    have hL_lt : ∀ d ∈ L, d < b := by
      intro d hd
      simp only [L, List.mem_map, List.mem_range] at hd
      rcases hd with ⟨i, -, rfl⟩
      rcases IsNewmanPoly.coeff_eq_zero_or_one hp i with h_val | h_val <;> simp [h_val] <;> omega
    have hL_last : ∀ hne : L ≠ [], L.getLast hne ≠ 0 := by
      intro hne
      have hlast_eq : L.getLast hne = (p.coeff p.natDegree).toNat := by
        simp only [L, List.range_succ, List.map_append, List.map_singleton,
          List.getLast_append_singleton]
      rw [hlast_eq, hp.coeff_natDegree_eq_one]
      simp
    have hdig_eq : Nat.digits b n = L := by
      rw [← hof_digits]
      exact Nat.digits_ofDigits b (by omega) L hL_lt hL_last
    refine ⟨hpos, hmod, fun d hd ↦ ?_⟩
    rw [hdig_eq] at hd
    simp only [L, List.mem_map, List.mem_range] at hd
    rcases hd with ⟨i, -, rfl⟩
    rcases IsNewmanPoly.coeff_eq_zero_or_one hp i with h_val | h_val
    · left; simp [h_val]
    · right; simp [h_val]
  · rintro ⟨hn_pos, hn_mod, hdig⟩
    let L : List ℕ := Nat.digits b n
    refine ⟨ofCoeffList (L.map (Nat.cast : ℕ → ℤ)), ?_, ?_⟩
    · rw [isNewmanPoly_iff]
      constructor
      · intro k
        rw [coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases hget : L[k]? with
        | none => left; simp
        | some d =>
          have hd : d ∈ L := List.mem_of_getElem? hget
          rcases hdig d hd with rfl | rfl <;> simp
      · have hL : L = n % b :: Nat.digits b (n / b) := Nat.digits_of_two_le_of_pos hb hn_pos
        simp [hL, hn_mod]
    · rw [eval_ofCoeffList_map_natCast, Nat.ofDigits_digits]

/-- Every odd natural number is $p(2)$ for some Newman polynomial $p$. -/
theorem exists_isNewmanPoly_eval_two_of_odd {n : ℕ} (hn : Odd n) :
    ∃ p : ℤ[X], IsNewmanPoly p ∧ p.eval 2 = n := by
  refine (exists_isNewmanPoly_eval_eq_iff (b := 2) le_rfl n).mpr ⟨?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hn
    omega
  · exact Nat.odd_iff.mp hn
  · intro d hd
    have hlt : d < 2 := Nat.digits_lt_base Nat.one_lt_two hd
    omega

/-- No even natural number equals $p(2)$ for a Newman polynomial $p$. -/
theorem not_exists_isNewmanPoly_eval_two_of_even {n : ℕ} (hn : Even n) :
    ¬ ∃ p : ℤ[X], IsNewmanPoly p ∧ p.eval 2 = n := by
  intro h
  have hmod := ((exists_isNewmanPoly_eval_eq_iff (b := 2) le_rfl n).mp h).2.1
  have hev : n % 2 = 0 := Nat.even_iff.mp hn
  omega

/-- No even integer equals $p(2)$ for a Newman polynomial $p$. -/
theorem not_exists_isNewmanPoly_eval_two_of_even_int {n : ℤ} (hn : Even n) :
    ¬ ∃ p : ℤ[X], IsNewmanPoly p ∧ p.eval 2 = n := by
  rintro ⟨p, hp, heval⟩
  have hmod : p.eval 2 ≡ 1 [ZMOD 2] := IsNewmanPoly.eval_modEq_one hp 2
  rw [heval] at hmod
  obtain ⟨k, rfl⟩ := hn
  have h0 : (k + k) % 2 = 0 := by omega
  have h1 : (k + k) % 2 = 1 % 2 := hmod
  omega

/-- Every positive natural number equals $2^k p(2)$ for some $k \in \mathbb{N}$ and Newman
polynomial $p$. -/
theorem exists_pow_mul_isNewmanPoly_eval_two {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, ∃ p : ℤ[X], IsNewmanPoly p ∧ (n : ℤ) = 2 ^ k * p.eval 2 := by
  obtain ⟨k, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨p, hp, heval⟩ := exists_isNewmanPoly_eval_two_of_odd hm_odd
  refine ⟨k, p, hp, ?_⟩
  push_cast
  rw [heval]

end Digits

/-! ### Exponent Gap Sets and Multiplication of Newman Polynomials -/

section ExponentGaps

/-- The finite set of positive exponent differences between nonzero terms of a polynomial
$p \in R[X]$:
$\mathrm{exponentGaps}(p) = \{j - i \mid i, j \in \mathrm{supp}(p),\ i < j\}$. -/
def exponentGaps {R : Type*} [Semiring R] (p : R[X]) : Finset ℕ :=
  ((p.support ×ˢ p.support).filter fun xy ↦ xy.2 < xy.1).image fun xy ↦ xy.1 - xy.2

/-- Unfolding equation for `PaperLib.Polynomial.exponentGaps`. -/
theorem exponentGaps_def {R : Type*} [Semiring R] (p : R[X]) :
    exponentGaps p =
      ((p.support ×ˢ p.support).filter fun xy ↦ xy.2 < xy.1).image fun xy ↦ xy.1 - xy.2 := by
  unfold exponentGaps
  rfl

/-- Membership characterization for `PaperLib.Polynomial.exponentGaps`:
$d \in \mathrm{exponentGaps}(p)$ if and only if $d > 0$ and there exists $i \in \mathbb{N}$ such
that both the $i$-th and $(i + d)$-th coefficients of $p$ are nonzero. -/
@[grind =]
theorem mem_exponentGaps_iff {R : Type*} [Semiring R] (p : R[X]) (d : ℕ) :
    d ∈ exponentGaps p ↔ 0 < d ∧ ∃ i : ℕ, p.coeff i ≠ 0 ∧ p.coeff (i + d) ≠ 0 := by
  rw [exponentGaps_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨j, i⟩, hmem, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_support_iff] at hmem
    rcases hmem with ⟨⟨hj, hi⟩, hij⟩
    refine ⟨Nat.sub_pos_of_lt hij, i, hi, ?_⟩
    rwa [Nat.add_sub_of_le hij.le]
  · rintro ⟨hd, i, hi, hid⟩
    refine ⟨(i + d, i), ?_, Nat.add_sub_cancel_left i d⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_support_iff]
    exact ⟨⟨hid, hi⟩, Nat.lt_add_of_pos_right hd⟩

/-- The constant polynomial $1$ has no exponent gaps. -/
@[simp]
theorem exponentGaps_one {R : Type*} [Semiring R] : exponentGaps (1 : R[X]) = ∅ := by
  ext d
  simp only [mem_exponentGaps_iff, coeff_one, Finset.notMem_empty, iff_false, not_and]
  rintro hd ⟨i, hi, hid⟩
  split_ifs at hi hid with h1 h2
  · omega
  · exact hid rfl
  · exact hi rfl
  · exact hi rfl

/-- Over a nontrivial semiring, the binomial $X^r + 1$ ($r \ge 1$) has unique exponent gap $r$. -/
@[simp]
theorem exponentGaps_X_pow_add_one {R : Type*} [Semiring R] [Nontrivial R]
    {r : ℕ} (hr : 1 ≤ r) : exponentGaps (X ^ r + 1 : R[X]) = {r} := by
  ext d
  simp only [mem_exponentGaps_iff, coeff_add, coeff_X_pow, coeff_one, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, i, hi, hid⟩
    have hi_cases : i = r ∨ i = 0 := by
      by_cases h1 : i = r
      · exact Or.inl h1
      · by_cases h2 : i = 0
        · exact Or.inr h2
        · exfalso
          rw [ite_eq_right h1, ite_eq_right h2, add_zero] at hi
          exact hi rfl
    have hid_cases : i + d = r ∨ i + d = 0 := by
      by_cases h1 : i + d = r
      · exact Or.inl h1
      · by_cases h2 : i + d = 0
        · exact Or.inr h2
        · exfalso
          rw [ite_eq_right h1, ite_eq_right h2, add_zero] at hid
          exact hid rfl
    omega
  · rintro rfl
    refine ⟨hr, 0, ?_, ?_⟩
    · simp [Nat.ne_of_lt hr]
    · simp [Nat.ne_of_gt hr]

/-- Every element of `exponentGaps p` is strictly positive. -/
theorem pos_of_mem_exponentGaps {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (hd : d ∈ exponentGaps p) : 0 < d :=
  (mem_exponentGaps_iff p d).mp hd |>.1

/-- Every element of `exponentGaps p` is bounded above by `p.natDegree`. -/
theorem le_natDegree_of_mem_exponentGaps {R : Type*} [Semiring R] {p : R[X]} {d : ℕ}
    (hd : d ∈ exponentGaps p) : d ≤ p.natDegree := by
  obtain ⟨_, i, _, hid⟩ := (mem_exponentGaps_iff p d).mp hd
  exact le_trans (Nat.le_add_left d i) (le_natDegree_of_ne_zero hid)

/-- **Exponent-gap multiplication criterion**: for two Newman polynomials $s, t \in \mathbb{Z}[X]$,
their product $s t$ is a Newman polynomial if and only if $\mathrm{exponentGaps}(s)$ and
$\mathrm{exponentGaps}(t)$ are disjoint. -/
theorem IsNewmanPoly.mul_isNewmanPoly_iff_disjoint_exponentGaps {s t : ℤ[X]}
    (hs : IsNewmanPoly s) (ht : IsNewmanPoly t) :
    IsNewmanPoly (s * t) ↔ Disjoint (exponentGaps s) (exponentGaps t) := by
  classical
  let A : ℕ → Finset (ℕ × ℕ) := fun k ↦
    (Finset.antidiagonal k).filter fun xy ↦ s.coeff xy.1 ≠ 0 ∧ t.coeff xy.2 ≠ 0
  have hcoeff_card : ∀ k : ℕ, (s * t).coeff k = (A k).card := by
    intro k
    rw [coeff_mul]
    have hterm :
        ∀ xy ∈ Finset.antidiagonal k,
          s.coeff xy.1 * t.coeff xy.2 = if xy ∈ A k then 1 else 0 := by
      intro xy hxy
      have hs01 := IsNewmanPoly.coeff_eq_zero_or_one hs xy.1
      have ht01 := IsNewmanPoly.coeff_eq_zero_or_one ht xy.2
      simp only [A, Finset.mem_filter, hxy, true_and]
      rcases hs01 with hs_val | hs_val <;> rcases ht01 with ht_val | ht_val <;>
        simp [hs_val, ht_val]
    have hsum_eq :
        ∑ xy ∈ Finset.antidiagonal k, (if xy ∈ A k then (1 : ℤ) else 0) = ((A k).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 2
      ext xy
      simp [A]
    rw [Finset.sum_congr rfl hterm, hsum_eq]
  have hc0 : (s * t).coeff 0 = 1 := by
    rw [mul_coeff_zero, hs.coeff_zero_eq_one, ht.coeff_zero_eq_one, mul_one]
  constructor
  · intro hst
    rw [Finset.disjoint_left]
    intro d hds hdt
    obtain ⟨hd_pos, a, ha0, had⟩ := (mem_exponentGaps_iff s d).mp hds
    obtain ⟨_, b, hb0, hbd⟩ := (mem_exponentGaps_iff t d).mp hdt
    let k : ℕ := a + d + b
    let x : ℕ × ℕ := (a, b + d)
    let y : ℕ × ℕ := (a + d, b)
    have hxA : x ∈ A k := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ha0, hbd⟩
      dsimp [x, k]
      omega
    have hyA : y ∈ A k := by
      simp [A, y, k, had, hb0]
    have hxy : x ≠ y := by
      intro heq
      have hfst : a = a + d := congrArg Prod.fst heq
      omega
    have hcard : 2 ≤ (A k).card := by
      have hsub : ({x, y} : Finset (ℕ × ℕ)) ⊆ A k := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h2 := Finset.card_le_card hsub
      rwa [Finset.card_pair hxy] at h2
    have hck : (s * t).coeff k = 0 ∨ (s * t).coeff k = 1 :=
      IsNewmanPoly.coeff_eq_zero_or_one hst k
    rw [hcoeff_card k] at hck
    omega
  · intro hdisj
    rw [isNewmanPoly_iff]
    refine ⟨fun k ↦ ?_, hc0⟩
    by_cases hcard : (A k).card ≤ 1
    · rw [hcoeff_card k]
      have : (A k).card = 0 ∨ (A k).card = 1 := by omega
      rcases this with h0 | h1
      · left; simp [h0]
      · right; simp [h1]
    · exfalso
      have hgt : 1 < (A k).card := Nat.lt_of_not_ge hcard
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
      simp only [A, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
      rcases hx with ⟨hxsum, hxs, hxt⟩
      rcases hy with ⟨hysum, hys, hyt⟩
      have hne1 : x.1 ≠ y.1 := by
        intro heq
        apply hxy
        ext
        · exact heq
        · omega
      have hcontra :
          ∀ x₁ x₂ : ℕ × ℕ,
            x₁.1 + x₁.2 = k → x₂.1 + x₂.2 = k →
            s.coeff x₁.1 ≠ 0 → t.coeff x₁.2 ≠ 0 →
            s.coeff x₂.1 ≠ 0 → t.coeff x₂.2 ≠ 0 →
            x₁.1 < x₂.1 → False := by
        intro x₁ x₂ h1 h2 hs1 ht1 hs2 ht2 hlt
        set d := x₂.1 - x₁.1
        have hds : d ∈ exponentGaps s := by
          rw [mem_exponentGaps_iff]
          refine ⟨Nat.sub_pos_of_lt hlt, x₁.1, hs1, ?_⟩
          rwa [Nat.add_sub_of_le hlt.le]
        have hdt : d ∈ exponentGaps t := by
          rw [mem_exponentGaps_iff]
          refine ⟨Nat.sub_pos_of_lt hlt, x₂.2, ht2, ?_⟩
          have hx12 : x₂.2 + d = x₁.2 := by omega
          rwa [hx12]
        exact Finset.disjoint_left.mp hdisj hds hdt
      rcases lt_or_gt_of_ne hne1 with hlt | hgt'
      · exact hcontra x y hxsum hysum hxs hxt hys hyt hlt
      · exact hcontra y x hysum hxsum hys hyt hxs hxt hgt'

/-- If $s, t \in \mathbb{Z}[X]$ are Newman polynomials and $\mathrm{natDegree}(t) < d$ for every
$d \in \mathrm{exponentGaps}(s)$, then $s t$ is a Newman polynomial. -/
theorem IsNewmanPoly.mul_isNewmanPoly_of_natDegree_lt {s t : ℤ[X]}
    (hs : IsNewmanPoly s) (ht : IsNewmanPoly t)
    (hgap : ∀ d ∈ exponentGaps s, t.natDegree < d) :
    IsNewmanPoly (s * t) := by
  rw [IsNewmanPoly.mul_isNewmanPoly_iff_disjoint_exponentGaps hs ht, Finset.disjoint_left]
  intro d hds hdt
  have hlt : t.natDegree < d := hgap d hds
  have hle : d ≤ t.natDegree := le_natDegree_of_mem_exponentGaps hdt
  omega

/-- Shift-factoring identity: if $p_j = t \cdot q_j$ for every $j \in s$, then
$\sum_{j \in s} X^{n_j} p_j = t \sum_{j \in s} X^{n_j} q_j$. -/
theorem sum_X_pow_mul_eq_mul_of_forall_eq_mul {R ι : Type*} [Semiring R]
    {s : Finset ι} {n : ι → ℕ} {p q : ι → R[X]} {t : R[X]}
    (h : ∀ j ∈ s, p j = t * q j) :
    ∑ j ∈ s, X ^ n j * p j = t * ∑ j ∈ s, X ^ n j * q j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j hj, ← mul_assoc, (commute_X_pow t (n j)).eq, mul_assoc]

/-- Evaluation form of `PaperLib.Polynomial.sum_X_pow_mul_eq_mul_of_forall_eq_mul` over a
commutative semiring: if $p_j = t \cdot q_j$ for every $j \in s$, then
$\bigl(\sum_{j \in s} X^{n_j} p_j\bigr)(x) = t(x) \bigl(\sum_{j \in s} X^{n_j} q_j\bigr)(x)$. -/
theorem eval_sum_X_pow_mul_eq_mul_of_forall_eq_mul {R ι : Type*} [CommSemiring R]
    {s : Finset ι} {n : ι → ℕ} {p q : ι → R[X]} {t : R[X]}
    (h : ∀ j ∈ s, p j = t * q j) (x : R) :
    (∑ j ∈ s, X ^ n j * p j).eval x = t.eval x * (∑ j ∈ s, X ^ n j * q j).eval x := by
  rw [sum_X_pow_mul_eq_mul_of_forall_eq_mul h, eval_mul]

/-- Shift-divisibility: if $t \mid p_j$ for every $j \in s$, then
$t \mid \sum_{j \in s} X^{n_j} p_j$. -/
theorem dvd_sum_X_pow_mul_of_forall_dvd {R ι : Type*} [Semiring R]
    {s : Finset ι} {n : ι → ℕ} {p : ι → R[X]} {t : R[X]}
    (h : ∀ j ∈ s, t ∣ p j) :
    t ∣ ∑ j ∈ s, X ^ n j * p j := by
  refine Finset.dvd_sum fun j hj ↦ ?_
  rw [(commute_X_pow (p j) (n j)).eq]
  exact dvd_mul_of_dvd_left (h j hj) _

/-- Evaluation shift-divisibility: if $t \mid p_j$ for every $j \in s$, then
$t(x) \mid \bigl(\sum_{j \in s} X^{n_j} p_j\bigr)(x)$ for every $x \in R$. -/
theorem eval_dvd_eval_sum_X_pow_mul_of_forall_dvd {R ι : Type*} [CommSemiring R]
    {s : Finset ι} {n : ι → ℕ} {p : ι → R[X]} {t : R[X]}
    (h : ∀ j ∈ s, t ∣ p j) (x : R) :
    t.eval x ∣ (∑ j ∈ s, X ^ n j * p j).eval x := by
  obtain ⟨q, hq⟩ := dvd_sum_X_pow_mul_of_forall_dvd (n := n) h
  exact ⟨q.eval x, by rw [hq, eval_mul]⟩

/-- Positive witness: $(X^3 + 1)(X + 1)$ is a Newman polynomial, since $\mathrm{natDegree}(X + 1) =
1 < 3$ and $\mathrm{exponentGaps}(X^3 + 1) = \{3\}$. -/
theorem isNewmanPoly_X_pow_three_add_one_mul_X_add_one :
    IsNewmanPoly ((X ^ 3 + 1) * (X + 1) : ℤ[X]) := by
  refine IsNewmanPoly.mul_isNewmanPoly_of_natDegree_lt
    (isNewmanPoly_X_pow_add_one (by decide : 1 ≤ 3))
    isNewmanPoly_X_add_one fun d hd ↦ ?_
  rw [exponentGaps_X_pow_add_one (by decide : 1 ≤ 3), Finset.mem_singleton] at hd
  subst hd
  have hdeg : (X + 1 : ℤ[X]).natDegree = 1 := by simp
  omega

/-- Negative witness: $(X + 1)^2$ is not a Newman polynomial, since $1$ lies in
$\mathrm{exponentGaps}(X + 1) = \{1\}$. -/
theorem not_isNewmanPoly_X_add_one_mul_self :
    ¬ IsNewmanPoly ((X + 1) * (X + 1) : ℤ[X]) := by
  rw [IsNewmanPoly.mul_isNewmanPoly_iff_disjoint_exponentGaps
    isNewmanPoly_X_add_one isNewmanPoly_X_add_one]
  have hgap : exponentGaps (X + 1 : ℤ[X]) = {1} := by
    simpa using exponentGaps_X_pow_add_one (R := ℤ) le_rfl
  rw [hgap]
  simp

end ExponentGaps

end PaperLib.Polynomial
