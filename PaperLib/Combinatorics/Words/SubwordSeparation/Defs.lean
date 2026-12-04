module

public import PaperLib.Analysis.Polynomial.Norm
public import PaperLib.Combinatorics.Words.SubwordComplexity

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Subword Indicator Polynomials, Prefix Shifts, and Qualitative Arc Separation

This module introduces the univariate **subword indicator polynomial**
`PaperLib.Tuple.subwordIndicatorPoly`
($P_{x, w}^R(X) = \sum_{i \in \mathrm{Occ}(x, w)} X^i \in R[X]$)
encoding the starting positions of a contiguous length-$k$ factor $w : \mathrm{Fin}\ k \to \alpha$
inside a finite word $x : \mathrm{Fin}\ n \to \alpha$, and develops its algebraic, analytic, and
combinatorial theory:

1. **Coefficients, evaluations, functoriality, window partitions, and difference bounds**:
   vanishing when $n < k$, indicator formulas for `Polynomial.coeff` and `Polynomial.eval` (both
   over `Fin (n + 1 - k)` via `Tuple.subwordAt` and over `Finset.range (n + 1 - k)` via
   `Tuple.subwordOfLe`), evaluation at $1$ recovering `Tuple.subwordCount` and at $0$ testing the
   initial window, the degree bound `natDegree ≤ n - k`, ring-homomorphism and injective-alphabet
   functoriality, the window-partition identity $\sum_{w \in \alpha^k} P_{x, w}^R(X) =
   \sum_{i < n + 1 - k} X^i$, and $\{-1, 0, 1\}$ / unit-modulus / $\ell^1$ bounds on differences
   $P_{x, w} - P_{y, w}$.
2. **Left-extension decomposition and common-prefix shift identities**:
   the single-word recurrence $P_{x, w}^R(X) = \mathbf{1}_{x_{[0, k)} = w} + X \sum_{a \in \alpha}
   P_{x, a \cdot w}^R(X)$ for $k \le n$, its prefix-agreement difference form
   `PaperLib.Tuple.subwordIndicatorPoly_sub_eq_X_mul_sum_cons`, and the prepended-prefix shift
   identity `PaperLib.Tuple.subwordIndicatorPoly_append_sub` showing
   $P_{u \cdot x, w}^R - P_{u \cdot y, w}^R = X^m (P_{x, w}^R - P_{y, w}^R)$ whenever $x$ and $y$
   agree on indices $i$ with $i + 1 < k$.
3. **Qualitative short-arc separation, base cases, and hypothesis sharpness**:
   existence of a separating length-$k$ factor ($1 \le k \le n$) and nonvanishing of
   $(P_{x, w}^{\mathbb{C}} - P_{y, w}^{\mathbb{C}})(e^{i\theta})$ on any short arc
   $|\theta| \le \delta$, modulus-$1$ separation in the full-length ($k = n$) and
   initial-window disagreement ($x_{[0, k)} \ne y_{[0, k)}$) regimes via Cauchy's unit-circle
   coefficient bound, and hypothesis-sharpness results showing vanishing of subword indicator
   differences when $n < k$, when $x = y$ (ruling out any positive lower bound), or when $k = 0$.

## Main declarations

* `PaperLib.Tuple.subwordIndicatorPoly`, `PaperLib.Tuple.subwordIndicatorPoly_def`,
  `PaperLib.Tuple.subwordIndicatorPoly_of_lt`, `PaperLib.Tuple.coeff_subwordIndicatorPoly`,
  `PaperLib.Tuple.eval_subwordIndicatorPoly`,
  `PaperLib.Tuple.eval_subwordIndicatorPoly_eq_sum_range`,
  `PaperLib.Tuple.eval_subwordIndicatorPoly_eq_sum_attach_range`,
  `PaperLib.Tuple.eval_one_subwordIndicatorPoly`, `PaperLib.Tuple.eval_zero_subwordIndicatorPoly`,
  `PaperLib.Tuple.natDegree_subwordIndicatorPoly_le`:
  definition, coefficients, evaluations, and degree bound of $P_{x, w}^R(X)$.
* `PaperLib.Tuple.map_subwordIndicatorPoly`, `PaperLib.Tuple.comp_subwordIndicatorPoly`,
  `PaperLib.Tuple.sum_subwordIndicatorPoly`, `PaperLib.Tuple.coeff_subwordIndicatorPoly_sub_mem`,
  `PaperLib.Tuple.norm_coeff_subwordIndicatorPoly_sub_le_one`,
  `PaperLib.Tuple.l1Norm_subwordIndicatorPoly_sub_le`:
  functoriality, finite-alphabet window partition, and difference coefficient/$\ell^1$ bounds.
* `PaperLib.Tuple.subwordIndicatorPoly_eq_ite_add_X_mul_sum_cons`,
  `PaperLib.Tuple.subwordIndicatorPoly_sub_eq_X_mul_sum_cons`,
  `PaperLib.Tuple.subwordIndicatorPoly_append_sub`:
  left-extension decomposition and common-prefix concatenation shift identities.
* `PaperLib.Tuple.exists_subwordIndicatorPoly_ne_of_ne`,
  `PaperLib.Tuple.exists_arc_eval_subwordIndicatorPoly_sub_ne_zero`:
  qualitative polynomial and short-arc unit-circle separation for $1 \le k \le n$ and $x \ne y$.
* `PaperLib.Tuple.subwordIndicatorPoly_self_sub_of_ne`,
  `PaperLib.Tuple.norm_eval_exp_zero_subwordIndicatorPoly_self_sub`,
  `PaperLib.Tuple.one_le_circleSupNorm_subwordIndicatorPoly_sub`,
  `PaperLib.Tuple.exists_mem_Icc_one_le_norm_eval_subwordIndicatorPoly_sub`:
  modulus-$1$ separation for $k = n$ and for initial-window disagreement.
* `PaperLib.Tuple.eval_subwordIndicatorPoly_sub_eq_zero_of_lt`,
  `PaperLib.Tuple.eval_subwordIndicatorPoly_sub_self`,
  `PaperLib.Tuple.not_exists_pos_le_norm_eval_subwordIndicatorPoly_sub_self`,
  `PaperLib.Tuple.subwordIndicatorPoly_zero_len_eq`:
  hypothesis-sharpness vanishing results for $n < k$, $x = y$, and $k = 0$.

## References

* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  doi:10.1017/cbo9781107326019.
* P. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Springer, 1995,
  doi:10.1007/978-1-4612-0793-1.
* P. Borwein and T. Erdélyi, *Littlewood-type problems on subarcs of the unit circle*,
  Indiana Univ. Math. J. **46** (1997), doi:10.1512/iumj.1997.46.1435.
* P. Borwein, T. Erdélyi, and G. Kós, *Littlewood-Type Problems on $[0, 1]$*,
  Proc. London Math. Soc. (1999), doi:10.1112/s0024611599011831.
* N. J. Fine and H. S. Wilf, *Uniqueness theorems for periodic functions*,
  Proc. Amer. Math. Soc. (1965), doi:10.1090/s0002-9939-1965-0174934-9.
-/

public section

open scoped Polynomial

namespace PaperLib.Tuple

open _root_.Tuple

/-! ### Subword Indicator Polynomials over Semirings -/

section Semiring

/-- Given a semiring `R`, an alphabet `α` with decidable equality, a finite word
`x : Fin n → α`, and a target subword `w : Fin k → α`, `PaperLib.Tuple.subwordIndicatorPoly R x w`
is the univariate polynomial $P_{x, w}^R(X) = \sum_{i \in \mathrm{Occ}(x, w)} X^i \in R[X]$ whose
$j$-th coefficient indicates whether the length-$k$ window of $x$ at offset $j$ equals $w$. -/
noncomputable def subwordIndicatorPoly (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) : R[X] :=
  ∑ i ∈ subwordOccurrences x w, Polynomial.X ^ i.val

/-- Definitional unfolding of `PaperLib.Tuple.subwordIndicatorPoly R x w`. -/
theorem subwordIndicatorPoly_def (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) :
    subwordIndicatorPoly R x w = ∑ i ∈ subwordOccurrences x w, Polynomial.X ^ i.val := by
  rw [subwordIndicatorPoly]

/-- Expansion of `PaperLib.Tuple.subwordIndicatorPoly R x w` as a conditional sum over all window
indices `i : Fin (n + 1 - k)`. -/
theorem subwordIndicatorPoly_eq_sum_ite (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) :
    subwordIndicatorPoly R x w =
      ∑ i : Fin (n + 1 - k), if subwordAt x k i = w then Polynomial.X ^ i.val else 0 := by
  rw [subwordIndicatorPoly_def, subwordOccurrences_def, Finset.sum_filter]

/-- Whenever `n < k`, a word of length `n` contains no length-`k` windows, so
`PaperLib.Tuple.subwordIndicatorPoly R x w = 0`. -/
@[simp]
theorem subwordIndicatorPoly_of_lt (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} {x : Fin n → α} {w : Fin k → α} (h : n < k) :
    subwordIndicatorPoly R x w = 0 := by
  rw [subwordIndicatorPoly_eq_sum_ite]
  have hempty : IsEmpty (Fin (n + 1 - k)) := by
    rw [show n + 1 - k = 0 by omega]
    infer_instance
  exact Finset.sum_of_isEmpty _

/-- Explicit formula for the `j`-th coefficient of `PaperLib.Tuple.subwordIndicatorPoly R x w`: it
equals `1` if `j < n + 1 - k` and `Tuple.subwordAt x k ⟨j, _⟩ = w`, and `0` otherwise. -/
@[simp, grind =]
theorem coeff_subwordIndicatorPoly (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) (j : ℕ) :
    (subwordIndicatorPoly R x w).coeff j =
      if h : j < n + 1 - k then (if subwordAt x k ⟨j, h⟩ = w then 1 else 0) else 0 := by
  rw [subwordIndicatorPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  split_ifs with h hsub
  · have hmem : (⟨j, h⟩ : Fin (n + 1 - k)) ∈ subwordOccurrences x w :=
      (mem_subwordOccurrences x w ⟨j, h⟩).mpr hsub
    rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hi
      have hval : j ≠ i.val := fun heq ↦ hi (Fin.ext heq.symm)
      simp [hval]
    · intro hnotMem
      exact absurd hmem hnotMem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [mem_subwordOccurrences] at hi
    have hval : j ≠ i.val := by
      intro heq
      subst heq
      exact hsub hi
    simp [hval]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hval : j ≠ i.val := by omega
    simp [hval]

/-- Evaluating `PaperLib.Tuple.subwordIndicatorPoly R x w` at `z : R` sums `z ^ i.val` over
`Tuple.subwordOccurrences x w`. -/
theorem eval_subwordIndicatorPoly_eq_sum_subwordOccurrences {R : Type*} [Semiring R]
    {α : Type*} [DecidableEq α] {n k : ℕ} (x : Fin n → α) (w : Fin k → α) (z : R) :
    (subwordIndicatorPoly R x w).eval z = ∑ i ∈ subwordOccurrences x w, z ^ i.val := by
  rw [subwordIndicatorPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.monomial_one_right_eq_X_pow, Polynomial.eval_monomial, one_mul]

/-- Evaluating `PaperLib.Tuple.subwordIndicatorPoly R x w` at `z : R` expresses $P_{x, w}^R(z)$ as
an indicator sum over all window indices `i : Fin (n + 1 - k)`. -/
theorem eval_subwordIndicatorPoly {R : Type*} [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) (z : R) :
    (subwordIndicatorPoly R x w).eval z =
      ∑ i : Fin (n + 1 - k), (if subwordAt x k i = w then (1 : R) else 0) * z ^ i.val := by
  rw [eval_subwordIndicatorPoly_eq_sum_subwordOccurrences, subwordOccurrences_def,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Range-indexed evaluation formula for `PaperLib.Tuple.subwordIndicatorPoly R x w` in terms of
`Tuple.subwordOfLe` over `Finset.range (n + 1 - k)`. -/
theorem eval_subwordIndicatorPoly_eq_sum_range {R : Type*} [Semiring R]
    {α : Type*} [DecidableEq α] {n k : ℕ} (x : Fin n → α) (w : Fin k → α) (z : R) :
    (subwordIndicatorPoly R x w).eval z =
      ∑ j ∈ Finset.range (n + 1 - k),
        (if h : j + k ≤ n then (if subwordOfLe x h = w then (1 : R) else 0) else 0) * z ^ j := by
  rw [eval_subwordIndicatorPoly, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.val + k ≤ n := by omega
  simp only [hi, ↓reduceDIte]
  rw [subwordAt_eq_subwordOfLe x k i hi]

/-- Attached-range evaluation formula for `PaperLib.Tuple.subwordIndicatorPoly R x w` in terms of
`Tuple.subwordOfLe` on `(Finset.range (n + 1 - k)).attach`. -/
theorem eval_subwordIndicatorPoly_eq_sum_attach_range {R : Type*} [Semiring R]
    {α : Type*} [DecidableEq α] {n k : ℕ} (x : Fin n → α) (w : Fin k → α) (z : R) :
    (subwordIndicatorPoly R x w).eval z =
      ∑ j ∈ (Finset.range (n + 1 - k)).attach,
        (if subwordOfLe (i := j.1) x (by have := Finset.mem_range.mp j.2; omega) = w
          then (1 : R) else 0) * z ^ j.1 := by
  have hatt := Finset.sum_attach (Finset.range (n + 1 - k)) fun j ↦
    (if h : j + k ≤ n then (if subwordOfLe (i := j) x h = w then (1 : R) else 0) else 0) * z ^ j
  rw [eval_subwordIndicatorPoly_eq_sum_range, ← hatt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 + k ≤ n := by
    have := Finset.mem_range.mp j.2
    omega
  simp only [hj, ↓reduceDIte]

/-- Evaluating `PaperLib.Tuple.subwordIndicatorPoly R x w` at `1` recovers the occurrence count
`(Tuple.subwordCount x w : R)`. -/
@[simp, grind =]
theorem eval_one_subwordIndicatorPoly (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) :
    (subwordIndicatorPoly R x w).eval 1 = (subwordCount x w : R) := by
  rw [eval_subwordIndicatorPoly_eq_sum_subwordOccurrences, subwordCount_def]
  simp

/-- For `k ≤ n`, evaluating `PaperLib.Tuple.subwordIndicatorPoly R x w` at `0` equals `1` if the
initial length-`k` prefix `Tuple.subwordAt x k ⟨0, _⟩` equals `w`, and `0` otherwise. -/
theorem eval_zero_subwordIndicatorPoly (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) (hk : k ≤ n) :
    (subwordIndicatorPoly R x w).eval 0 =
      if subwordAt x k ⟨0, by omega⟩ = w then 1 else 0 := by
  have h0 : 0 < n + 1 - k := by omega
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_subwordIndicatorPoly]
  simp only [h0, ↓reduceDIte]

/-- The natural degree of `PaperLib.Tuple.subwordIndicatorPoly R x w` is at most `n - k`. -/
theorem natDegree_subwordIndicatorPoly_le (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) :
    (subwordIndicatorPoly R x w).natDegree ≤ n - k := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
  have hnot : ¬ j < n + 1 - k := by omega
  rw [coeff_subwordIndicatorPoly]
  simp only [hnot, ↓reduceDIte]

/-- Applying `Polynomial.map f` along a semiring homomorphism `f : R →+* S` carries
`PaperLib.Tuple.subwordIndicatorPoly R x w` to `PaperLib.Tuple.subwordIndicatorPoly S x w`. -/
@[simp, grind =]
theorem map_subwordIndicatorPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {α : Type*} [DecidableEq α] {n k : ℕ} (x : Fin n → α) (w : Fin k → α) :
    (subwordIndicatorPoly R x w).map f = subwordIndicatorPoly S x w := by
  rw [subwordIndicatorPoly_def, subwordIndicatorPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Composing both `x` and `w` with an injective alphabet map `f : α → β` preserves
`Tuple.subwordOccurrences`. -/
theorem subwordOccurrences_comp_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {n k : ℕ} (x : Fin n → α) (w : Fin k → α) :
    subwordOccurrences (f ∘ x) (f ∘ w) = subwordOccurrences x w := by
  ext i
  simp only [mem_subwordOccurrences, ← comp_subwordAt]
  exact ⟨fun h ↦ funext fun r ↦ hf (congr_fun h r), fun h ↦ h ▸ rfl⟩

/-- Composing both `x` and `w` with an injective alphabet map `f : α → β` preserves
`PaperLib.Tuple.subwordIndicatorPoly`. -/
theorem comp_subwordIndicatorPoly (R : Type*) [Semiring R]
    {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    {n k : ℕ} (x : Fin n → α) (w : Fin k → α) :
    subwordIndicatorPoly R (f ∘ x) (f ∘ w) = subwordIndicatorPoly R x w := by
  rw [subwordIndicatorPoly_def, subwordIndicatorPoly_def,
    subwordOccurrences_comp_of_injective hf x w]

/-- Reindexing the target factor `w` along `Fin.cast hk` preserves
`PaperLib.Tuple.subwordIndicatorPoly`. -/
theorem subwordIndicatorPoly_comp_cast (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : Fin n → α) (w : Fin k₂ → α) :
    subwordIndicatorPoly R x (w ∘ Fin.cast hk) = subwordIndicatorPoly R x w := by
  subst hk
  rfl

/-- Reindexing the ambient word `x` along `Fin.cast hn` preserves
`PaperLib.Tuple.subwordIndicatorPoly`. -/
theorem subwordIndicatorPoly_comp_cast_left (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n₁ n₂ k : ℕ} (hn : n₁ = n₂) (x : Fin n₂ → α) (w : Fin k → α) :
    subwordIndicatorPoly R (x ∘ Fin.cast hn) w = subwordIndicatorPoly R x w := by
  subst hn
  rfl

/-- Window-partition identity: over a finite alphabet `α`, summing
`PaperLib.Tuple.subwordIndicatorPoly R x w` over all `w : Fin k → α` yields
`∑ i : Fin (n + 1 - k), X ^ i.val`. -/
@[simp]
theorem sum_subwordIndicatorPoly (R : Type*) [Semiring R] {α : Type*} [Fintype α] [DecidableEq α]
    {n k : ℕ} (x : Fin n → α) :
    ∑ w : Fin k → α, subwordIndicatorPoly R x w =
      ∑ i : Fin (n + 1 - k), (Polynomial.X : R[X]) ^ i.val := by
  simp_rw [subwordIndicatorPoly_eq_sum_ite]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Single-word left-extension decomposition: over a finite alphabet `α`, for `k ≤ n`,
`PaperLib.Tuple.subwordIndicatorPoly R x w` splits into its window-`0` constant term plus `X`
times the sum of `PaperLib.Tuple.subwordIndicatorPoly R x (Fin.cons a w)` over all `a : α`. -/
theorem subwordIndicatorPoly_eq_ite_add_X_mul_sum_cons (R : Type*) [Semiring R]
    {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ} (hk : k ≤ n) (x : Fin n → α)
    (w : Fin k → α) :
    subwordIndicatorPoly R x w =
      (if subwordAt x k ⟨0, by omega⟩ = w then 1 else 0) +
        Polynomial.X * ∑ a : α, subwordIndicatorPoly R x (Fin.cons a w) := by
  ext j
  rw [Polynomial.coeff_add]
  cases j with
  | zero =>
    have h0 : 0 < n + 1 - k := by omega
    rw [Polynomial.coeff_X_mul_zero, add_zero, coeff_subwordIndicatorPoly]
    simp only [h0, ↓reduceDIte]
    by_cases hw : subwordAt x k ⟨0, h0⟩ = w <;> simp [hw]
  | succ j =>
    have hite : (if subwordAt x k ⟨0, by omega⟩ = w then (1 : R[X]) else 0).coeff (j + 1) = 0 := by
      split_ifs <;> simp [Polynomial.coeff_one]
    rw [hite, zero_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
    simp only [coeff_subwordIndicatorPoly]
    by_cases hj : j + 1 < n + 1 - k
    · have hj' : j < n + 1 - (k + 1) := by omega
      simp only [hj, hj', ↓reduceDIte]
      have hcons : ∀ a : α,
          (subwordAt x (k + 1) ⟨j, hj'⟩ = Fin.cons a w) ↔
            (x ⟨j, by omega⟩ = a ∧ subwordAt x k ⟨j + 1, hj⟩ = w) := by
        intro a
        rw [funext_iff, Fin.forall_fin_succ]
        simp only [subwordAt_apply, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
        have h0eq : (⟨j + (0 : Fin (k + 1)).val, by omega⟩ : Fin n) = ⟨j, by omega⟩ := by
          ext
          simp
        rw [h0eq]
        refine ⟨fun ⟨h0, hs⟩ ↦ ⟨h0, funext fun r ↦ ?_⟩,
          fun ⟨h0, hs⟩ ↦ ⟨h0, fun r ↦ ?_⟩⟩
        · rw [subwordAt_apply]
          have hreq : (⟨j + 1 + r.val, by omega⟩ : Fin n) = ⟨j + (r.val + 1), by omega⟩ := by
            ext
            dsimp
            omega
          rw [hreq]
          exact hs r
        · have hs' := congr_fun hs r
          rw [subwordAt_apply] at hs'
          have hreq : (⟨j + (r.val + 1), by omega⟩ : Fin n) = ⟨j + 1 + r.val, by omega⟩ := by
            ext
            dsimp
            omega
          rw [hreq]
          exact hs'
      simp_rw [hcons]
      by_cases hw : subwordAt x k ⟨j + 1, hj⟩ = w
      · simp [hw]
      · simp [hw]
    · have hj' : ¬ j < n + 1 - (k + 1) := by omega
      simp only [hj, hj', ↓reduceDIte, Finset.sum_const_zero]

end Semiring

/-! ### Difference Bounds and Prefix-Agreement Shift Identities over Rings -/

section Ring

/-- Every coefficient of `subwordIndicatorPoly R x w - subwordIndicatorPoly R y w` over a ring `R`
lies in `{-1, 0, 1}`. -/
theorem coeff_subwordIndicatorPoly_sub_mem (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (x y : Fin n → α) (w : Fin k → α) (j : ℕ) :
    (subwordIndicatorPoly R x w - subwordIndicatorPoly R y w).coeff j ∈ ({-1, 0, 1} : Set R) := by
  rw [Polynomial.coeff_sub, coeff_subwordIndicatorPoly, coeff_subwordIndicatorPoly]
  split_ifs <;> simp

/-- Left-extension difference identity: over a ring `R` and finite alphabet `α`, for any `n, k : ℕ`,
words `x, y : Fin n → α`, and `w : Fin k → α`, if `x` and `y` agree on all indices `< k`, then
$P_{x, w}^R(X) - P_{y, w}^R(X) = X \sum_{a \in \alpha} (P_{x, a \cdot w}^R(X) -
P_{y, a \cdot w}^R(X))$. -/
theorem subwordIndicatorPoly_sub_eq_X_mul_sum_cons (R : Type*) [Ring R]
    {α : Type*} [Fintype α] [DecidableEq α] {n k : ℕ} {x y : Fin n → α}
    (hxy : ∀ i : Fin n, i.val < k → x i = y i) (w : Fin k → α) :
    subwordIndicatorPoly R x w - subwordIndicatorPoly R y w =
      Polynomial.X * ∑ a : α,
        (subwordIndicatorPoly R x (Fin.cons a w) - subwordIndicatorPoly R y (Fin.cons a w)) := by
  by_cases hk : k ≤ n
  · have h0 : subwordAt x k ⟨0, by omega⟩ = subwordAt y k ⟨0, by omega⟩ := by
      ext r
      simp only [subwordAt_apply, zero_add]
      exact hxy ⟨r.val, by omega⟩ r.isLt
    rw [subwordIndicatorPoly_eq_ite_add_X_mul_sum_cons R hk x w,
      subwordIndicatorPoly_eq_ite_add_X_mul_sum_cons R hk y w, h0, Finset.sum_sub_distrib,
      mul_sub, add_sub_add_left_eq_sub]
  · have hlt : n < k := by omega
    have hlt' : n < k + 1 := by omega
    simp [subwordIndicatorPoly_of_lt R hlt, subwordIndicatorPoly_of_lt R hlt']

/-- Common-prefix concatenation shift identity: over a ring `R`, prepending a common prefix
`u : Fin m → α` to `x, y : Fin n → α` multiplies `subwordIndicatorPoly R x w -
subwordIndicatorPoly R y w` by `X ^ m` whenever `x` and `y` agree on all indices `i` satisfying
`i.val + 1 < k`. -/
theorem subwordIndicatorPoly_append_sub (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    {m n k : ℕ} (u : Fin m → α) {x y : Fin n → α}
    (hxy : ∀ i : Fin n, i.val + 1 < k → x i = y i) (w : Fin k → α) :
    subwordIndicatorPoly R (Fin.append u x) w - subwordIndicatorPoly R (Fin.append u y) w =
      Polynomial.X ^ m * (subwordIndicatorPoly R x w - subwordIndicatorPoly R y w) := by
  ext j
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_sub, Polynomial.coeff_sub]
  by_cases hmj : m ≤ j
  · simp only [hmj, ↓reduceIte, coeff_subwordIndicatorPoly]
    by_cases hj : j - m < n + 1 - k
    · have hj' : j < m + n + 1 - k := by omega
      simp only [hj, hj', ↓reduceDIte]
      have hsub_x : subwordAt (Fin.append u x) k ⟨j, hj'⟩ = subwordAt x k ⟨j - m, hj⟩ := by
        ext r
        simp only [subwordAt_apply]
        have heq : (⟨j + r.val, by omega⟩ : Fin (m + n)) =
            Fin.natAdd m ⟨j - m + r.val, by omega⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [heq, Fin.append_right]
      have hsub_y : subwordAt (Fin.append u y) k ⟨j, hj'⟩ = subwordAt y k ⟨j - m, hj⟩ := by
        ext r
        simp only [subwordAt_apply]
        have heq : (⟨j + r.val, by omega⟩ : Fin (m + n)) =
            Fin.natAdd m ⟨j - m + r.val, by omega⟩ := by
          ext
          simp only [Fin.val_natAdd]
          omega
        rw [heq, Fin.append_right]
      rw [hsub_x, hsub_y]
    · have hj' : ¬ j < m + n + 1 - k := by omega
      simp only [hj, hj', ↓reduceDIte]
  · simp only [hmj, ↓reduceIte, coeff_subwordIndicatorPoly]
    by_cases hj' : j < m + n + 1 - k
    · simp only [hj', ↓reduceDIte]
      have hagree : subwordAt (Fin.append u x) k ⟨j, hj'⟩ =
          subwordAt (Fin.append u y) k ⟨j, hj'⟩ := by
        ext r
        simp only [subwordAt_apply]
        by_cases hlt : j + r.val < m
        · have heq : (⟨j + r.val, by omega⟩ : Fin (m + n)) = Fin.castAdd n ⟨j + r.val, hlt⟩ := by
            ext
            simp
          rw [heq, Fin.append_left, Fin.append_left]
        · have heq : (⟨j + r.val, by omega⟩ : Fin (m + n)) =
              Fin.natAdd m ⟨j + r.val - m, by omega⟩ := by
            ext
            simp only [Fin.val_natAdd]
            omega
          rw [heq, Fin.append_right, Fin.append_right]
          exact hxy ⟨j + r.val - m, by omega⟩ (by dsimp; omega)
      rw [hagree, sub_self]
    · simp only [hj', ↓reduceDIte, sub_self]

end Ring

/-! ### Complex Coefficient, $\ell^1$, and Unit-Circle Bounds -/

section ComplexBounds

/-- Every coefficient of `subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w` has complex
modulus at most `1`. -/
theorem norm_coeff_subwordIndicatorPoly_sub_le_one {α : Type*} [DecidableEq α]
    {n k : ℕ} (x y : Fin n → α) (w : Fin k → α) (j : ℕ) :
    ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).coeff j‖ ≤ 1 := by
  have hmem := coeff_subwordIndicatorPoly_sub_mem ℂ x y w j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> rw [h] <;> norm_num

/-- The $\ell^1$ coefficient norm of `subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w` is
at most the number of length-`k` windows `n + 1 - k`. -/
theorem l1Norm_subwordIndicatorPoly_sub_le {α : Type*} [DecidableEq α]
    {n k : ℕ} (x y : Fin n → α) (w : Fin k → α) :
    (subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).l1Norm ≤ (n + 1 - k : ℕ) := by
  let p := subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w
  have hsupp : p.support ⊆ Finset.range (n + 1 - k) := by
    intro j hj
    rw [Finset.mem_range]
    by_contra hnot
    refine Polynomial.mem_support_iff.mp hj ?_
    simp [p, coeff_subwordIndicatorPoly, hnot]
  rw [p.l1Norm_eq_sum_of_support_subset hsupp]
  exact (Finset.sum_le_sum fun j _ ↦ norm_coeff_subwordIndicatorPoly_sub_le_one x y w j).trans_eq
    (by simp)

/-- The unit-circle supremum norm of `subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w` is
at most `n + 1 - k`. -/
theorem circleSupNorm_subwordIndicatorPoly_sub_le {α : Type*} [DecidableEq α]
    {n k : ℕ} (x y : Fin n → α) (w : Fin k → α) :
    (subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).circleSupNorm ≤ (n + 1 - k : ℕ) :=
  (Polynomial.circleSupNorm_le_l1Norm _).trans (l1Norm_subwordIndicatorPoly_sub_le x y w)

end ComplexBounds

/-! ### Qualitative Polynomial and Short-Arc Separation -/

section QualitativeSeparation

/-- Over any nontrivial semiring `R`, whenever `1 ≤ k`, `k ≤ n`, and `x ≠ y : Fin n → α`, there
exists a length-`k` factor `w : Fin k → α` with
`PaperLib.Tuple.subwordIndicatorPoly R x w ≠ PaperLib.Tuple.subwordIndicatorPoly R y w`. -/
theorem exists_subwordIndicatorPoly_ne_of_ne (R : Type*) [Semiring R] [Nontrivial R]
    {α : Type*} [DecidableEq α] {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {x y : Fin n → α} (hxy : x ≠ y) :
    ∃ w : Fin k → α, subwordIndicatorPoly R x w ≠ subwordIndicatorPoly R y w := by
  have hex : ∃ m : Fin n, x m ≠ y m := by
    by_contra! hall
    exact hxy (funext hall)
  obtain ⟨m, hm⟩ := hex
  let j₀ : ℕ := min m.val (n - k)
  let i : Fin (n + 1 - k) := ⟨j₀, by omega⟩
  let r : Fin k := ⟨m.val - j₀, by omega⟩
  refine ⟨subwordAt x k i, fun heq ↦ ?_⟩
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff i.val) heq
  rw [coeff_subwordIndicatorPoly, coeff_subwordIndicatorPoly] at hcoeff
  have hy_ne : subwordAt y k i ≠ subwordAt x k i := by
    intro hyx
    have hr := congr_fun hyx r
    simp only [subwordAt_apply] at hr
    have hidx : (⟨i.val + r.val, by omega⟩ : Fin n) = m := by
      ext
      dsimp [i, r, j₀]
      omega
    rw [hidx] at hr
    exact hm hr.symm
  simp only [i.isLt, ↓reduceDIte, ↓reduceIte, hy_ne] at hcoeff
  exact one_ne_zero hcoeff

/-- Qualitative short-arc separation: for `1 ≤ k ≤ n`, distinct words `x ≠ y : Fin n → α`, and any
`δ > 0`, there exist `w : Fin k → α` and `θ : ℝ` with `|θ| ≤ δ` such that
`(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval (exp (θ * I)) ≠ 0`. -/
theorem exists_arc_eval_subwordIndicatorPoly_sub_ne_zero {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x y : Fin n → α} (hxy : x ≠ y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : Fin k → α) (θ : ℝ), |θ| ≤ δ ∧
      (subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval
        (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_subwordIndicatorPoly_ne_of_ne ℂ hk hkn hxy
  let p : ℂ[X] := subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w
  have hp : p ≠ 0 := sub_ne_zero.mpr hw
  by_contra! hall
  let ε : ℝ := min δ Real.pi
  have hε_pos : 0 < ε := lt_min hδ Real.pi_pos
  have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) (Set.Icc 0 ε) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hexp
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have him : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using congrArg Complex.im hm
    have hε_le : ε ≤ Real.pi := min_le_right δ Real.pi
    have h1 : 0 ≤ θ₁ ∧ θ₁ ≤ Real.pi := ⟨hθ₁.1, hθ₁.2.trans hε_le⟩
    have h2 : 0 ≤ θ₂ ∧ θ₂ ≤ Real.pi := ⟨hθ₂.1, hθ₂.2.trans hε_le⟩
    have hm0 : m = 0 := by
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.pi_pos]
      · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
        nlinarith [Real.pi_pos]
    subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    exact him
  have hinf : ((fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc 0 ε).Infinite :=
    (Set.Icc_infinite hε_pos).image hinj
  have hsub_roots :
      (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' Set.Icc 0 ε ⊆
        (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    have habs : |θ| ≤ δ := by
      rw [abs_of_nonneg hθ.1]
      exact hθ.2.trans (min_le_left δ Real.pi)
    exact hall w θ habs
  exact hinf (p.roots.toFinset.finite_toSet.subset hsub_roots)

end QualitativeSeparation

/-! ### Full-Length and Initial-Window Base Cases -/

section BaseCases

/-- The full-length indicator polynomial `PaperLib.Tuple.subwordIndicatorPoly R x x` of `x` with
respect to itself equals `1`. -/
@[simp, grind =]
theorem subwordIndicatorPoly_self (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n : ℕ} (x : Fin n → α) :
    subwordIndicatorPoly R x x = 1 := by
  ext j
  rw [coeff_subwordIndicatorPoly]
  cases j with
  | zero =>
    have h0 : 0 < n + 1 - n := by omega
    have hx : subwordAt x n ⟨0, h0⟩ = x := by
      ext r
      simp
    simp only [h0, ↓reduceDIte, hx, ↓reduceIte, AddMonoidAlgebra.coeff_one_zero]
  | succ j =>
    have hnot : ¬ j + 1 < n + 1 - n := by omega
    simp only [hnot, ↓reduceDIte, Polynomial.coeff_one]
    simp

/-- For distinct words `y ≠ x` of equal length `n`,
`PaperLib.Tuple.subwordIndicatorPoly R y x = 0`. -/
theorem subwordIndicatorPoly_eq_zero_of_ne (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n : ℕ} {x y : Fin n → α} (hyx : y ≠ x) :
    subwordIndicatorPoly R y x = 0 := by
  ext j
  rw [coeff_subwordIndicatorPoly, Polynomial.coeff_zero]
  split_ifs with hj hy
  · have hj0 : j = 0 := by omega
    subst hj0
    have hy' : subwordAt y n ⟨0, hj⟩ = y := by
      ext r
      simp
    exact absurd (hy'.symm.trans hy) hyx
  · rfl
  · rfl

/-- Full-length separation over any ring `R`: for distinct words `x ≠ y : Fin n → α`,
`subwordIndicatorPoly R x x - subwordIndicatorPoly R y x = 1`. -/
theorem subwordIndicatorPoly_self_sub_of_ne (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    {n : ℕ} {x y : Fin n → α} (hxy : x ≠ y) :
    subwordIndicatorPoly R x x - subwordIndicatorPoly R y x = 1 := by
  rw [subwordIndicatorPoly_self, subwordIndicatorPoly_eq_zero_of_ne R hxy.symm, sub_zero]

/-- Full-length arc separation at `θ = 0`: for distinct words `x ≠ y : Fin n → α`, evaluating
`subwordIndicatorPoly ℂ x x - subwordIndicatorPoly ℂ y x` at `exp (0 * I) = 1` achieves exact
modulus `1`. -/
theorem norm_eval_exp_zero_subwordIndicatorPoly_self_sub {α : Type*} [DecidableEq α]
    {n : ℕ} {x y : Fin n → α} (hxy : x ≠ y) :
    ‖(subwordIndicatorPoly ℂ x x - subwordIndicatorPoly ℂ y x).eval
        (Complex.exp ((0 : ℂ) * Complex.I))‖ = 1 := by
  rw [subwordIndicatorPoly_self_sub_of_ne ℂ hxy]
  simp

/-- Initial-window disagreement at `0`: if `k ≤ n` and `x` and `y` disagree on their initial
length-`k` prefix, then setting `w = subwordAt x k ⟨0, _⟩` gives
`(subwordIndicatorPoly R x w - subwordIndicatorPoly R y w).eval 0 = 1`. -/
theorem eval_zero_subwordIndicatorPoly_sub_of_ne (R : Type*) [Ring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : k ≤ n) {x y : Fin n → α}
    (h0 : subwordAt x k ⟨0, by omega⟩ ≠ subwordAt y k ⟨0, by omega⟩) :
    (subwordIndicatorPoly R x (subwordAt x k ⟨0, by omega⟩) -
      subwordIndicatorPoly R y (subwordAt x k ⟨0, by omega⟩)).eval 0 = 1 := by
  rw [Polynomial.eval_sub, eval_zero_subwordIndicatorPoly R x _ hk,
    eval_zero_subwordIndicatorPoly R y _ hk]
  simp [h0.symm]

/-- Initial-window disagreement on the unit circle (`circleSupNorm` form): if `k ≤ n` and
`subwordAt x k ⟨0, _⟩ ≠ subwordAt y k ⟨0, _⟩`, then taking `w = subwordAt x k ⟨0, _⟩` gives
`1 ≤ (subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).circleSupNorm`. -/
theorem one_le_circleSupNorm_subwordIndicatorPoly_sub {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : k ≤ n) {x y : Fin n → α}
    (h0 : subwordAt x k ⟨0, by omega⟩ ≠ subwordAt y k ⟨0, by omega⟩) :
    1 ≤ (subwordIndicatorPoly ℂ x (subwordAt x k ⟨0, by omega⟩) -
      subwordIndicatorPoly ℂ y (subwordAt x k ⟨0, by omega⟩)).circleSupNorm := by
  let p := subwordIndicatorPoly ℂ x (subwordAt x k ⟨0, by omega⟩) -
    subwordIndicatorPoly ℂ y (subwordAt x k ⟨0, by omega⟩)
  have hc0 : p.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact eval_zero_subwordIndicatorPoly_sub_of_ne ℂ hk h0
  calc
    (1 : ℝ) = ‖p.coeff 0‖ := by simp [hc0]
    _ ≤ p.circleSupNorm := p.norm_coeff_le_circleSupNorm 0

/-- Initial-window disagreement on `[-π, π]`: if `k ≤ n` and
`subwordAt x k ⟨0, _⟩ ≠ subwordAt y k ⟨0, _⟩`, then for `w = subwordAt x k ⟨0, _⟩` there exists
`θ ∈ Set.Icc (-Real.pi) Real.pi` such that
`1 ≤ ‖(subwordIndicatorPoly ℂ x w - subwordIndicatorPoly ℂ y w).eval (exp (θ * I))‖`. -/
theorem exists_mem_Icc_one_le_norm_eval_subwordIndicatorPoly_sub {α : Type*} [DecidableEq α]
    {n k : ℕ} (hk : k ≤ n) {x y : Fin n → α}
    (h0 : subwordAt x k ⟨0, by omega⟩ ≠ subwordAt y k ⟨0, by omega⟩) :
    ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
      1 ≤ ‖(subwordIndicatorPoly ℂ x (subwordAt x k ⟨0, by omega⟩) -
        subwordIndicatorPoly ℂ y (subwordAt x k ⟨0, by omega⟩)).eval
          (Complex.exp ((θ : ℂ) * Complex.I))‖ := by
  let p := subwordIndicatorPoly ℂ x (subwordAt x k ⟨0, by omega⟩) -
    subwordIndicatorPoly ℂ y (subwordAt x k ⟨0, by omega⟩)
  obtain ⟨z, hz_norm, hz_eq⟩ := p.exists_norm_eq_one_norm_eval_eq_circleSupNorm
  refine ⟨z.arg, Set.Ioc_subset_Icc_self (Complex.arg_mem_Ioc z), ?_⟩
  have hexp : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz_norm, Complex.ofReal_one, one_mul] at h
  rw [hexp, hz_eq]
  exact one_le_circleSupNorm_subwordIndicatorPoly_sub hk h0

end BaseCases

/-! ### Hypothesis-Sharpness Vanishing Results -/

section Sharpness

/-- Sharpness of `k ≤ n`: whenever `n < k`, `(subwordIndicatorPoly R x w -
subwordIndicatorPoly R y w).eval z = 0` for all `x, y : Fin n → α`, `w : Fin k → α`, and `z : R`.
-/
theorem eval_subwordIndicatorPoly_sub_eq_zero_of_lt {R : Type*} [Ring R]
    {α : Type*} [DecidableEq α] {n k : ℕ} (h : n < k) (x y : Fin n → α)
    (w : Fin k → α) (z : R) :
    (subwordIndicatorPoly R x w - subwordIndicatorPoly R y w).eval z = 0 := by
  simp [subwordIndicatorPoly_of_lt R h]

/-- Necessity of `x ≠ y` (algebraic form): when `x = y`, the difference polynomial evaluates to `0`
for every `w : Fin k → α` and every `z : R`. -/
theorem eval_subwordIndicatorPoly_sub_self {R : Type*} [Ring R] {α : Type*} [DecidableEq α]
    {n k : ℕ} {x y : Fin n → α} (hxy : x = y) (w : Fin k → α) (z : R) :
    (subwordIndicatorPoly R x w - subwordIndicatorPoly R y w).eval z = 0 := by
  subst hxy
  simp

/-- Necessity of `x ≠ y` (normed-ring refutation): for identical words `x = y` over any
normed ring `R`, no positive lower bound `0 < c` can satisfy
`c ≤ ‖(subwordIndicatorPoly R x w - subwordIndicatorPoly R y w).eval z‖` for any `w : Fin k → α`
and `z : R`. -/
theorem not_exists_pos_le_norm_eval_subwordIndicatorPoly_sub_self {R : Type*} [NormedRing R]
    {α : Type*} [DecidableEq α] {n k : ℕ} {x y : Fin n → α} (hxy : x = y)
    {c : ℝ} (hc : 0 < c) :
    ¬ ∃ (w : Fin k → α) (z : R),
      c ≤ ‖(subwordIndicatorPoly R x w - subwordIndicatorPoly R y w).eval z‖ := by
  rintro ⟨w, z, hle⟩
  rw [eval_subwordIndicatorPoly_sub_self hxy w z, norm_zero] at hle
  exact hc.not_ge hle

/-- Necessity of `1 ≤ k` in subword separation: at subword length `k = 0`, every two words
`x, y : Fin n → α` have identical indicator polynomial `subwordIndicatorPoly R x w =
subwordIndicatorPoly R y w` for every `w : Fin 0 → α`. -/
theorem subwordIndicatorPoly_zero_len_eq (R : Type*) [Semiring R] {α : Type*} [DecidableEq α]
    {n : ℕ} (x y : Fin n → α) (w : Fin 0 → α) :
    subwordIndicatorPoly R x w = subwordIndicatorPoly R y w := by
  have hw : w = Fin.elim0 := funext fun r ↦ r.elim0
  rw [hw, subwordIndicatorPoly_eq_sum_ite, subwordIndicatorPoly_eq_sum_ite]
  simp

end Sharpness

end PaperLib.Tuple
