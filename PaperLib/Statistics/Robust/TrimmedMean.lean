module

public import PaperLib.Statistics.Nonparametric.SampleMedian

/-!
# Symmetrically Trimmed Mean and Coordinate-Wise Trimmed Mean

This module develops the univariate symmetrically trimmed mean `ProbabilityTheory.trimmedMean` and
its multivariate Euclidean counterpart `ProbabilityTheory.coordTrimmedMean` under standard Lean
axioms, building directly on `TauCeti.orderStatistic`, `ProbabilityTheory.sampleMean`, and
`ProbabilityTheory.centralSampleMedian`.

Given a finite real sample `x : Fin n → ℝ` and a trimming parameter `f : ℕ`, when `2 * f < n` the
symmetrically `f`-trimmed mean discards the `f` smallest and `f` largest order statistics and
averages the remaining `n - 2 * f` central order statistics `TauCeti.orderStatistic k x` for
`f ≤ k < n - f` (returning `0` in the degenerate regime `n ≤ 2 * f`). In `d`-dimensional Euclidean
space `EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.coordTrimmedMean` applies the univariate
`f`-trimmed mean independently to each coordinate.

## Main declarations

- `ProbabilityTheory.trimmedMean`, `ProbabilityTheory.trimmedMean_def`,
  `ProbabilityTheory.trimmedMean_apply`, `ProbabilityTheory.trimmedMean_apply_of_lt`,
  `ProbabilityTheory.trimmedMean_of_le`: univariate symmetrically `f`-trimmed mean and its valid
  and degenerate regime evaluations.
- `ProbabilityTheory.trimmedMean_eq_sum_of_monotone_comp`,
  `ProbabilityTheory.trimmedMean_eq_sum_symm_of_monotone_comp`: equivalence with averaging over any
  sorting permutation `σ : Equiv.Perm (Fin n)` satisfying `Monotone (x ∘ σ)`.
- `ProbabilityTheory.trimmedMean_const`, `ProbabilityTheory.trimmedMean_comp_perm`,
  `ProbabilityTheory.trimmedMean_mono`, `ProbabilityTheory.le_trimmedMean_of_forall_le`,
  `ProbabilityTheory.trimmedMean_le_of_forall_le`, `ProbabilityTheory.trimmedMean_lt_of_forall_lt`,
  `ProbabilityTheory.trimmedMean_affine`, `ProbabilityTheory.trimmedMean_add_const`,
  `ProbabilityTheory.trimmedMean_sub_const`, `ProbabilityTheory.trimmedMean_smul_nonneg`,
  `ProbabilityTheory.trimmedMean_neg`, `ProbabilityTheory.trimmedMean_const_mul`,
  `ProbabilityTheory.trimmedMean_zero_trim`, `ProbabilityTheory.trimmedMean_middle_odd`,
  `ProbabilityTheory.measurable_trimmedMean`: algebraic, order, boundary-parameter (`f = 0` sample
  mean and `n = 2 * m + 1, f = m` central sample median), and Borel measurability properties.
- `ProbabilityTheory.exists_sub_le_trimmedMean_sub_and_le_sub`,
  `ProbabilityTheory.abs_trimmedMean_sub_le_max_abs`,
  `ProbabilityTheory.abs_trimmedMean_sub_le_sum_abs`,
  `ProbabilityTheory.abs_trimmedMean_sub_le_l2`,
  `ProbabilityTheory.lipschitzWith_trimmedMean_euclidean`,
  `ProbabilityTheory.continuous_trimmedMean_euclidean`: coordinate-difference sandwich bounds and
  sharp `ℓ∞`, `ℓ¹`, and Euclidean `ℓ²` Lipschitz stability.
- `ProbabilityTheory.coordTrimmedMean`, `ProbabilityTheory.coordTrimmedMean_def`,
  `ProbabilityTheory.coordTrimmedMean_apply`, `ProbabilityTheory.coordTrimmedMean_of_le`,
  `ProbabilityTheory.coordTrimmedMean_const`, `ProbabilityTheory.coordTrimmedMean_comp_perm`,
  `ProbabilityTheory.coordTrimmedMean_add_const`, `ProbabilityTheory.coordTrimmedMean_sub_const`,
  `ProbabilityTheory.coordTrimmedMean_smul`, `ProbabilityTheory.coordTrimmedMean_neg`,
  `ProbabilityTheory.coordTrimmedMean_zero_trim`, `ProbabilityTheory.norm_coordTrimmedMean_sub_le`,
  `ProbabilityTheory.exists_trimmedMean_midpoint_ne`,
  `ProbabilityTheory.exists_coordTrimmedMean_midpoint_ne`,
  `ProbabilityTheory.exists_linearMap_coordTrimmedMean_ne`: multivariate coordinate-wise trimmed
  mean, equivariance, Euclidean perturbation bound, and `Fin 3` witnesses of non-affinity and
  failure of general linear equivariance.
-/

public section

namespace ProbabilityTheory

section OrderStatisticHelpers

private lemma orderStatistic_const {n : ℕ} (k : Fin n) (c : ℝ) :
    TauCeti.orderStatistic k (fun _ : Fin n ↦ c) = c := by
  rw [TauCeti.orderStatistic_def]

private lemma orderStatistic_mono {n : ℕ} (k : Fin n) {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) :
    TauCeti.orderStatistic k x ≤ TauCeti.orderStatistic k y := by
  rw [TauCeti.orderStatistic_le_iff]
  have hy : (k : ℕ) < Finset.card (Finset.univ.filter fun i : Fin n ↦
      y i ≤ TauCeti.orderStatistic k y) :=
    (TauCeti.orderStatistic_le_iff k y (TauCeti.orderStatistic k y)).mp le_rfl
  exact lt_of_lt_of_le hy <| Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi

private lemma orderStatistic_neg {n : ℕ} (k : Fin n) (x : Fin n → ℝ) :
    TauCeti.orderStatistic k (-x) = -TauCeti.orderStatistic k.rev x := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [TauCeti.orderStatistic_le_iff, neg_le, ← not_lt, TauCeti.orderStatistic_lt_iff]
  have hcompl :
      Finset.card (Finset.univ.filter fun i : Fin n ↦ x i < -t) +
        Finset.card (Finset.univ.filter fun i : Fin n ↦ ¬ x i < -t) = n := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ x i < -t)
  have hfilter :
      (Finset.univ.filter fun i : Fin n ↦ (-x) i ≤ t) =
        Finset.univ.filter fun i : Fin n ↦ ¬ x i < -t := by
    ext i
    simp [Pi.neg_apply, neg_le, not_lt]
  rw [hfilter, Fin.val_rev]
  omega

private lemma sum_orderStatistic {n : ℕ} (x : Fin n → ℝ) :
    ∑ k : Fin n, TauCeti.orderStatistic k x = ∑ i : Fin n, x i := by
  simp only [TauCeti.orderStatistic_def]
  exact Equiv.sum_comp (Tuple.sort x) x

private lemma card_trimWindow {n f : ℕ} (hf : 2 * f ≤ n) :
    Finset.card (Finset.univ.filter fun k : Fin n ↦ f ≤ (k : ℕ) ∧ (k : ℕ) < n - f) =
      n - 2 * f := by
  have hmap :
      Finset.map ⟨Fin.val, Fin.val_injective⟩
        (Finset.univ.filter fun k : Fin n ↦ f ≤ (k : ℕ) ∧ (k : ℕ) < n - f) =
        Finset.Ico f (n - f) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hm
      exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Nat.card_Ico]
  omega

private lemma cast_sub_two_mul {n f : ℕ} (hf : 2 * f ≤ n) :
    ((n - 2 * f : ℕ) : ℝ) = (n : ℝ) - 2 * (f : ℝ) := by
  rw [Nat.cast_sub hf, Nat.cast_mul, Nat.cast_ofNat]

private lemma sub_two_mul_pos {n f : ℕ} (hf : 2 * f < n) :
    (0 : ℝ) < (n : ℝ) - 2 * (f : ℝ) := by
  rw [← cast_sub_two_mul hf.le]
  exact Nat.cast_pos.mpr (by omega)

end OrderStatisticHelpers

/-! ### Univariate symmetrically trimmed mean -/

section UnivariateTrimmedMean

/-- The symmetrically `f`-trimmed mean of a finite real tuple `x : Fin n → ℝ`. When `2 * f < n`,
it discards the `f` smallest and `f` largest order statistics and averages the central `n - 2 * f`
order statistics `TauCeti.orderStatistic k x` over `f ≤ k < n - f`; when `n ≤ 2 * f`, all entries
would be trimmed and the estimator defaults to `0`. -/
noncomputable def trimmedMean {n : ℕ} (f : ℕ) (x : Fin n → ℝ) : ℝ :=
  if 2 * f < n then
    ((n - 2 * f : ℕ) : ℝ)⁻¹ *
      ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f, TauCeti.orderStatistic k x
  else 0

/-- Unapplied unfolding equation for `ProbabilityTheory.trimmedMean`. -/
theorem trimmedMean_def {n : ℕ} (f : ℕ) :
    (trimmedMean f : (Fin n → ℝ) → ℝ) = fun x ↦
      if 2 * f < n then
        ((n - 2 * f : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f, TauCeti.orderStatistic k x
      else 0 :=
  (rfl)

/-- Pointwise unfolding equation for `ProbabilityTheory.trimmedMean`. -/
theorem trimmedMean_apply {n : ℕ} (f : ℕ) (x : Fin n → ℝ) :
    trimmedMean f x =
      if 2 * f < n then
        ((n - 2 * f : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f, TauCeti.orderStatistic k x
      else 0 :=
  (rfl)

/-- In the non-degenerate regime `2 * f < n`, `ProbabilityTheory.trimmedMean f x` equals the
average of the central `n - 2 * f` order statistics. -/
@[simp]
theorem trimmedMean_apply_of_lt {n f : ℕ} (hf : 2 * f < n) (x : Fin n → ℝ) :
    trimmedMean f x =
      (n - 2 * f : ℝ)⁻¹ *
        ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f, TauCeti.orderStatistic k x := by
  rw [trimmedMean_apply, ite_eq_left_iff.mpr fun h ↦ absurd hf h, cast_sub_two_mul hf.le]

/-- In the degenerate regime `n ≤ 2 * f`, `ProbabilityTheory.trimmedMean f x` evaluates to `0`. -/
@[simp]
theorem trimmedMean_of_le {n f : ℕ} (h : n ≤ 2 * f) (x : Fin n → ℝ) :
    trimmedMean f x = 0 := by
  rw [trimmedMean_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- Representation of `ProbabilityTheory.trimmedMean` along any sorting permutation
`σ : Equiv.Perm (Fin n)` satisfying `Monotone (x ∘ σ)`: the `k`-th sorted value `x (σ k)` agrees
with `TauCeti.orderStatistic k x` for every `k : Fin n`, regardless of how ties are broken. -/
theorem trimmedMean_eq_sum_of_monotone_comp {n f : ℕ} (hf : 2 * f < n) {x : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    trimmedMean f x =
      (n - 2 * f : ℝ)⁻¹ *
        ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f, x (σ k) := by
  have hsort : x ∘ σ = x ∘ Tuple.sort x := Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ
  rw [trimmedMean_apply_of_lt hf]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [TauCeti.orderStatistic_def, Function.comp_apply] using
    (congrFun hsort k).symm

/-- Sample-index representation of `ProbabilityTheory.trimmedMean` via the inverse of any sorting
permutation `σ : Equiv.Perm (Fin n)` with `Monotone (x ∘ σ)`: summing over ranks `f ≤ k < n - f`
is equivalent to summing `x i` over sample indices `i` whose rank `σ.symm i` satisfies
`f ≤ σ.symm i < n - f`. -/
theorem trimmedMean_eq_sum_symm_of_monotone_comp {n f : ℕ} (hf : 2 * f < n) {x : Fin n → ℝ}
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) :
    trimmedMean f x =
      (n - 2 * f : ℝ)⁻¹ *
        ∑ i : Fin n with f ≤ (σ.symm i : ℕ) ∧ (σ.symm i : ℕ) < n - f, x i := by
  rw [trimmedMean_eq_sum_of_monotone_comp hf hσ]
  congr 1
  refine Finset.sum_equiv σ (fun k ↦ ?_) (fun k _ ↦ rfl)
  simp

/-- When `2 * f < n`, the `f`-trimmed mean of a constant tuple equals that constant. -/
theorem trimmedMean_const {n f : ℕ} (hf : 2 * f < n) (c : ℝ) :
    trimmedMean f (fun _ : Fin n ↦ c) = c := by
  have hpos : ((n : ℝ) - 2 * (f : ℝ)) ≠ 0 := (sub_two_mul_pos hf).ne'
  rw [trimmedMean_apply_of_lt hf]
  simp only [orderStatistic_const, Finset.sum_const, card_trimWindow hf.le, nsmul_eq_mul,
    cast_sub_two_mul hf.le]
  exact inv_mul_cancel_left₀ hpos c

/-- `ProbabilityTheory.trimmedMean` is invariant under arbitrary permutations of the sample
indices. -/
@[simp, grind =]
theorem trimmedMean_comp_perm {n : ℕ} (f : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    trimmedMean f (x ∘ σ) = trimmedMean f x := by
  simp only [trimmedMean_apply, TauCeti.orderStatistic_comp_perm]

/-- Coordinatewise monotonicity of `ProbabilityTheory.trimmedMean`. -/
theorem trimmedMean_mono {n f : ℕ} {x y : Fin n → ℝ} (h : ∀ i, x i ≤ y i) :
    trimmedMean f x ≤ trimmedMean f y := by
  by_cases hf : 2 * f < n
  · rw [trimmedMean_apply_of_lt hf, trimmedMean_apply_of_lt hf]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ orderStatistic_mono k h) ?_
    exact inv_nonneg.mpr (sub_two_mul_pos hf).le
  · rw [trimmedMean_of_le (not_lt.mp hf), trimmedMean_of_le (not_lt.mp hf)]

/-- Uniform lower bound: when `2 * f < n`, if every entry of `x` is at least `c`, then so is
`ProbabilityTheory.trimmedMean f x`. -/
theorem le_trimmedMean_of_forall_le {n f : ℕ} (hf : 2 * f < n) {c : ℝ} {x : Fin n → ℝ}
    (h : ∀ i, c ≤ x i) : c ≤ trimmedMean f x := by
  simpa [trimmedMean_const hf] using trimmedMean_mono (f := f) h

/-- Uniform upper bound: when `2 * f < n`, if every entry of `x` is at most `c`, then so is
`ProbabilityTheory.trimmedMean f x`. -/
theorem trimmedMean_le_of_forall_le {n f : ℕ} (hf : 2 * f < n) {c : ℝ} {x : Fin n → ℝ}
    (h : ∀ i, x i ≤ c) : trimmedMean f x ≤ c := by
  simpa [trimmedMean_const hf] using trimmedMean_mono (f := f) h

/-- Positive affine equivariance of `ProbabilityTheory.trimmedMean`: when `2 * f < n` and `0 ≤ a`,
applying `t ↦ a * t + b` entrywise transforms the `f`-trimmed mean by `a * · + b`. -/
theorem trimmedMean_affine {n f : ℕ} (hf : 2 * f < n) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (x : Fin n → ℝ) :
    trimmedMean f (fun i ↦ a * x i + b) = a * trimmedMean f x + b := by
  have hm : Monotone (fun t : ℝ ↦ a * t + b) := fun _ _ hle ↦
    add_le_add (mul_le_mul_of_nonneg_left hle ha) le_rfl
  have hpos : ((n : ℝ) - 2 * (f : ℝ)) ≠ 0 := (sub_two_mul_pos hf).ne'
  change trimmedMean f ((fun t : ℝ ↦ a * t + b) ∘ x) = a * trimmedMean f x + b
  rw [trimmedMean_apply_of_lt hf, trimmedMean_apply_of_lt hf]
  simp only [TauCeti.orderStatistic_comp_of_monotone _ hm, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, card_trimWindow hf.le, nsmul_eq_mul,
    cast_sub_two_mul hf.le]
  rw [mul_add, inv_mul_cancel_left₀ hpos b]
  ring

/-- Translation equivariance of `ProbabilityTheory.trimmedMean` under adding a constant `c`. -/
theorem trimmedMean_add_const {n f : ℕ} (hf : 2 * f < n) (x : Fin n → ℝ) (c : ℝ) :
    trimmedMean f (fun i ↦ x i + c) = trimmedMean f x + c := by
  simpa using trimmedMean_affine hf (zero_le_one (α := ℝ)) c x

/-- Translation equivariance of `ProbabilityTheory.trimmedMean` under subtracting a constant
`c`. -/
theorem trimmedMean_sub_const {n f : ℕ} (hf : 2 * f < n) (x : Fin n → ℝ) (c : ℝ) :
    trimmedMean f (fun i ↦ x i - c) = trimmedMean f x - c := by
  simpa [sub_eq_add_neg] using trimmedMean_add_const hf x (-c)

/-- Strict coordinatewise monotonicity of `ProbabilityTheory.trimmedMean` in the non-degenerate
regime `2 * f < n`: if `x i < y i` for all `i : Fin n`, then `trimmedMean f x < trimmedMean f y`. -/
theorem trimmedMean_lt_of_forall_lt {n f : ℕ} (hf : 2 * f < n) {x y : Fin n → ℝ}
    (h : ∀ i, x i < y i) : trimmedMean f x < trimmedMean f y := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let δ : ℝ := Finset.univ.inf' hne fun i ↦ y i - x i
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ sub_pos.mpr (h i)
  have hle : ∀ i, x i + δ ≤ y i := fun i ↦ by
    have hi := Finset.inf'_le (fun j : Fin n ↦ y j - x j) (Finset.mem_univ i)
    linarith
  have hm := trimmedMean_mono (f := f) hle
  rw [trimmedMean_add_const hf] at hm
  linarith

/-- Positive homogeneity of `ProbabilityTheory.trimmedMean` under nonnegative scalar
multiplication (valid for all `n` and `f`, including `n ≤ 2 * f`). -/
theorem trimmedMean_smul_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (f : ℕ) (x : Fin n → ℝ) :
    trimmedMean f (fun i ↦ a * x i) = a * trimmedMean f x := by
  by_cases hf : 2 * f < n
  · simpa using trimmedMean_affine hf ha 0 x
  · simp [trimmedMean_of_le (not_lt.mp hf)]

/-- Sign antisymmetry of `ProbabilityTheory.trimmedMean`: negating all observations negates the
symmetrically `f`-trimmed mean. -/
theorem trimmedMean_neg {n : ℕ} (f : ℕ) (x : Fin n → ℝ) :
    trimmedMean f (-x) = -trimmedMean f x := by
  by_cases hf : 2 * f < n
  · rw [trimmedMean_apply_of_lt hf, trimmedMean_apply_of_lt hf]
    simp only [orderStatistic_neg, Finset.sum_neg_distrib, mul_neg]
    congr 2
    refine Finset.sum_equiv Fin.revPerm (fun k ↦ ?_) (fun k _ ↦ rfl)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
    omega
  · simp [trimmedMean_of_le (not_lt.mp hf)]

/-- Full scalar homogeneity of `ProbabilityTheory.trimmedMean` for arbitrary real scalars `a : ℝ`,
combining nonnegative homogeneity with sign antisymmetry of symmetric trimming. -/
theorem trimmedMean_const_mul {n : ℕ} (a : ℝ) (f : ℕ) (x : Fin n → ℝ) :
    trimmedMean f (fun i ↦ a * x i) = a * trimmedMean f x := by
  rcases le_total 0 a with ha | ha
  · exact trimmedMean_smul_nonneg ha f x
  · have hneg : (fun i ↦ a * x i) = fun i ↦ (-a) * (-x) i := by
      ext i
      simp [Pi.neg_apply]
    rw [hneg, trimmedMean_smul_nonneg (neg_nonneg.mpr ha), trimmedMean_neg]
    ring

/-- With zero trimming (`f = 0`) on a nonempty sample (`[NeZero n]`),
`ProbabilityTheory.trimmedMean` coincides with `ProbabilityTheory.sampleMean`. -/
theorem trimmedMean_zero_trim {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    trimmedMean 0 x = sampleMean x := by
  have hn : 2 * 0 < n := by
    have := NeZero.pos n
    omega
  rw [trimmedMean_apply_of_lt hn, sampleMean_apply, Fintype.card_fin]
  have hfilter :
      (Finset.univ.filter fun k : Fin n ↦ 0 ≤ (k : ℕ) ∧ (k : ℕ) < n - 0) = Finset.univ := by
    ext k
    simp
  rw [hfilter, sum_orderStatistic]
  ring

/-- Maximal symmetric trimming (`f = m`) on an odd-sized sample `Fin (2 * m + 1)` retains only the
single central order statistic and coincides with `ProbabilityTheory.centralSampleMedian`. -/
theorem trimmedMean_middle_odd (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    trimmedMean m x = centralSampleMedian x := by
  have hm : 2 * m < 2 * m + 1 := by omega
  rw [trimmedMean_apply_of_lt hm, centralSampleMedian_two_mul_add_one]
  have hfilter :
      (Finset.univ.filter fun k : Fin (2 * m + 1) ↦
        m ≤ (k : ℕ) ∧ (k : ℕ) < 2 * m + 1 - m) = {⟨m, by omega⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_singleton]
  have hsub : ((2 * m + 1 : ℕ) : ℝ) - 2 * (m : ℝ) = 1 := by
    push_cast
    ring
  rw [hsub]
  ring

/-- `ProbabilityTheory.trimmedMean f` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_trimmedMean {n : ℕ} (f : ℕ) :
    Measurable (trimmedMean f : (Fin n → ℝ) → ℝ) := by
  by_cases hf : 2 * f < n
  · have hfun :
        (trimmedMean f : (Fin n → ℝ) → ℝ) = fun x ↦
          (n - 2 * f : ℝ)⁻¹ *
            ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f, TauCeti.orderStatistic k x := by
      ext x
      exact trimmedMean_apply_of_lt hf x
    rw [hfun]
    exact (Finset.measurable_sum _ fun k _ ↦ TauCeti.measurable_orderStatistic k).const_mul _
  · have hfun : (trimmedMean f : (Fin n → ℝ) → ℝ) = fun _ ↦ 0 := by
      ext x
      exact trimmedMean_of_le (not_lt.mp hf) x
    rw [hfun]
    exact measurable_const

end UnivariateTrimmedMean

/-! ### Coordinate-difference sandwich and `ℓ∞` / `ℓ¹` / `ℓ²` Lipschitz stability -/

section LipschitzBounds

/-- Coordinate-difference sandwich for `ProbabilityTheory.trimmedMean`: whenever `2 * f < n`, the
difference `trimmedMean f x - trimmedMean f y` is bracketed between the minimum and maximum
coordinatewise differences `x i - y i`. -/
theorem exists_sub_le_trimmedMean_sub_and_le_sub {n f : ℕ} (hf : 2 * f < n)
    (x y : Fin n → ℝ) :
    ∃ α β : Fin n,
      x β - y β ≤ trimmedMean f x - trimmedMean f y ∧
        trimmedMean f x - trimmedMean f y ≤ x α - y α := by
  have hupper : ∀ u v : Fin n → ℝ, ∃ α : Fin n, trimmedMean f u - trimmedMean f v ≤ u α - v α := by
    intro u v
    by_contra hcontra
    push Not at hcontra
    let d := trimmedMean f u - trimmedMean f v
    have hlt : ∀ i : Fin n, u i < v i + d := fun i ↦ by linarith [hcontra i]
    have htm := trimmedMean_lt_of_forall_lt (f := f) hf hlt
    rw [trimmedMean_add_const hf] at htm
    dsimp [d] at htm
    linarith
  obtain ⟨α, hα⟩ := hupper x y
  obtain ⟨β, hβ⟩ := hupper y x
  exact ⟨α, β, by linarith, hα⟩

/-- `ℓ∞` non-expansiveness of `ProbabilityTheory.trimmedMean`: whenever `2 * f < n`, there exists
a sample coordinate `i : Fin n` with `|trimmedMean f x - trimmedMean f y| ≤ |x i - y i|`. -/
theorem abs_trimmedMean_sub_le_max_abs {n f : ℕ} (hf : 2 * f < n) (x y : Fin n → ℝ) :
    ∃ i : Fin n, |trimmedMean f x - trimmedMean f y| ≤ |x i - y i| := by
  obtain ⟨α, β, hβ, hα⟩ := exists_sub_le_trimmedMean_sub_and_le_sub hf x y
  rcases le_total 0 (trimmedMean f x - trimmedMean f y) with hnonneg | hnonpos
  · refine ⟨α, ?_⟩
    rw [abs_of_nonneg hnonneg]
    exact hα.trans (le_abs_self _)
  · refine ⟨β, ?_⟩
    calc
      |trimmedMean f x - trimmedMean f y| = -(trimmedMean f x - trimmedMean f y) :=
        abs_of_nonpos hnonpos
      _ ≤ y β - x β := by linarith
      _ ≤ |y β - x β| := le_abs_self _
      _ = |x β - y β| := abs_sub_comm _ _

private noncomputable def trimmedSum {n : ℕ} (f : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f, TauCeti.orderStatistic k x

private lemma trimmedSum_sub_le_of_eq_off_of_le {n f : ℕ} {x y : Fin n → ℝ} {i₀ : Fin n}
    (hoff : ∀ j, j ≠ i₀ → x j = y j) (hle : x i₀ ≤ y i₀) :
    |trimmedSum f x - trimmedSum f y| ≤ |x i₀ - y i₀| := by
  have hcoord : ∀ j : Fin n, x j ≤ y j := fun j ↦ by
    by_cases hj : j = i₀
    · exact hj ▸ hle
    · exact (hoff j hj).le
  have hterm : ∀ k : Fin n, 0 ≤ TauCeti.orderStatistic k y - TauCeti.orderStatistic k x :=
    fun k ↦ sub_nonneg.mpr (orderStatistic_mono k hcoord)
  have hsub_nonneg : 0 ≤ trimmedSum f y - trimmedSum f x := by
    rw [trimmedSum, trimmedSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun k _ ↦ hterm k
  have hsub_le : trimmedSum f y - trimmedSum f x ≤ y i₀ - x i₀ := by
    calc
      trimmedSum f y - trimmedSum f x
        = ∑ k : Fin n with f ≤ k.val ∧ k.val < n - f,
            (TauCeti.orderStatistic k y - TauCeti.orderStatistic k x) := by
          rw [trimmedSum, trimmedSum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ k : Fin n, (TauCeti.orderStatistic k y - TauCeti.orderStatistic k x) :=
          Finset.sum_le_univ_sum_of_nonneg hterm
      _ = (∑ i : Fin n, y i) - ∑ i : Fin n, x i := by
          rw [Finset.sum_sub_distrib, sum_orderStatistic, sum_orderStatistic]
      _ = ∑ i : Fin n, (y i - x i) := (Finset.sum_sub_distrib y x).symm
      _ = y i₀ - x i₀ := by
          refine Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
          rw [hoff j hj, sub_self]
  rw [abs_sub_comm, abs_of_nonneg hsub_nonneg, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hsub_le

private lemma abs_trimmedSum_sub_le_of_eq_off {n f : ℕ} {x y : Fin n → ℝ} {i₀ : Fin n}
    (hoff : ∀ j, j ≠ i₀ → x j = y j) :
    |trimmedSum f x - trimmedSum f y| ≤ |x i₀ - y i₀| := by
  rcases le_total (x i₀) (y i₀) with hle | hle
  · exact trimmedSum_sub_le_of_eq_off_of_le hoff hle
  · rw [abs_sub_comm, abs_sub_comm (x i₀)]
    exact trimmedSum_sub_le_of_eq_off_of_le (fun j hj ↦ (hoff j hj).symm) hle

private lemma abs_trimmedSum_sub_le_sum_abs {n f : ℕ} (x y : Fin n → ℝ) :
    |trimmedSum f x - trimmedSum f y| ≤ ∑ i : Fin n, |x i - y i| := by
  let z : ℕ → Fin n → ℝ := fun m j ↦ if (j : ℕ) < m then y j else x j
  have hrec : ∀ m : ℕ, m ≤ n →
      |trimmedSum f (z 0) - trimmedSum f (z m)| ≤
        ∑ k : Fin n with k.val < m, |x k - y k| := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm1
      have hm : m < n := Nat.lt_of_succ_le hm1
      let im : Fin n := ⟨m, hm⟩
      have hoff : ∀ j : Fin n, j ≠ im → z m j = z (m + 1) j := by
        intro j hj
        have hval : (j : ℕ) ≠ m := fun h ↦ hj (Fin.ext h)
        have hiff : ((j : ℕ) < m) ↔ ((j : ℕ) < m + 1) := by omega
        simp only [z, hiff]
      have hstep : |trimmedSum f (z m) - trimmedSum f (z (m + 1))| ≤ |x im - y im| := by
        have h := abs_trimmedSum_sub_le_of_eq_off (f := f) hoff
        have hzm : z m im = x im := by simp [z, im]
        have hzm1 : z (m + 1) im = y im := by simp [z, im]
        rwa [hzm, hzm1] at h
      have hins :
          (Finset.univ.filter fun k : Fin n ↦ k.val < m + 1) =
            insert im (Finset.univ.filter fun k : Fin n ↦ k.val < m) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, im]
        omega
      have hnotmem : im ∉ Finset.univ.filter fun k : Fin n ↦ k.val < m := by
        simp [im]
      rw [hins, Finset.sum_insert hnotmem, add_comm |x im - y im|]
      exact (abs_sub_le (trimmedSum f (z 0)) (trimmedSum f (z m))
        (trimmedSum f (z (m + 1)))).trans (add_le_add (ih hm.le) hstep)
  have hz0 : z 0 = x := by
    ext j
    simp [z]
  have hzn : z n = y := by
    ext j
    simp [z, j.isLt]
  have hfilter : (Finset.univ.filter fun k : Fin n ↦ k.val < n) = Finset.univ := by
    ext k
    simp
  have hmain := hrec n le_rfl
  rwa [hz0, hzn, hfilter] at hmain

/-- Sharp `ℓ¹` Lipschitz bound for `ProbabilityTheory.trimmedMean`: whenever `2 * f < n`,
`|trimmedMean f x - trimmedMean f y| ≤ (n - 2 * f)⁻¹ * ∑ i, |x i - y i|`. -/
theorem abs_trimmedMean_sub_le_sum_abs {n f : ℕ} (hf : 2 * f < n) (x y : Fin n → ℝ) :
    |trimmedMean f x - trimmedMean f y| ≤ (n - 2 * f : ℝ)⁻¹ * ∑ i : Fin n, |x i - y i| := by
  have hinv : 0 ≤ ((n : ℝ) - 2 * (f : ℝ))⁻¹ := inv_nonneg.mpr (sub_two_mul_pos hf).le
  have hdiff :
      trimmedMean f x - trimmedMean f y =
        (n - 2 * f : ℝ)⁻¹ * (trimmedSum f x - trimmedSum f y) := by
    rw [trimmedMean_apply_of_lt hf, trimmedMean_apply_of_lt hf, trimmedSum, trimmedSum, mul_sub]
  rw [hdiff, abs_mul, abs_of_nonneg hinv]
  exact mul_le_mul_of_nonneg_left (abs_trimmedSum_sub_le_sum_abs x y) hinv

/-- Euclidean `ℓ²` Lipschitz bound for `ProbabilityTheory.trimmedMean`: for vectors
`x, y : EuclideanSpace ℝ (Fin n)` and `2 * f < n`,
`|trimmedMean f x - trimmedMean f y| ≤ (√n / (n - 2 * f)) * ‖x - y‖`. -/
theorem abs_trimmedMean_sub_le_l2 {n f : ℕ} (hf : 2 * f < n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |trimmedMean f x - trimmedMean f y| ≤
      (Real.sqrt n / (n - 2 * f : ℝ)) * ‖x - y‖ := by
  have hcs_sq :
      (∑ i : Fin n, |x i - y i|) ^ 2 ≤ (Real.sqrt n * ‖x - y‖) ^ 2 := by
    calc
      (∑ i : Fin n, |x i - y i|) ^ 2
        = (∑ i : Fin n, (1 : ℝ) * |x i - y i|) ^ 2 := by simp
      _ ≤ (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, |x i - y i| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i - y i|)
      _ = (n : ℝ) * ∑ i : Fin n, ((x - y) i) ^ 2 := by
          simp [sq_abs]
      _ = (n : ℝ) * ‖x - y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
      _ = (Real.sqrt n * ‖x - y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hcs : ∑ i : Fin n, |x i - y i| ≤ Real.sqrt n * ‖x - y‖ :=
    (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hcs_sq
  have hinv : 0 ≤ ((n : ℝ) - 2 * (f : ℝ))⁻¹ := inv_nonneg.mpr (sub_two_mul_pos hf).le
  calc
    |trimmedMean f x - trimmedMean f y|
      ≤ (n - 2 * f : ℝ)⁻¹ * ∑ i : Fin n, |x i - y i| := abs_trimmedMean_sub_le_sum_abs hf x y
    _ ≤ (n - 2 * f : ℝ)⁻¹ * (Real.sqrt n * ‖x - y‖) := mul_le_mul_of_nonneg_left hcs hinv
    _ = (Real.sqrt n / (n - 2 * f : ℝ)) * ‖x - y‖ := by ring

/-- On `EuclideanSpace ℝ (Fin n)`, `ProbabilityTheory.trimmedMean f` is Lipschitz continuous with
constant `√n / (n - 2 * f)` whenever `2 * f < n`. -/
theorem lipschitzWith_trimmedMean_euclidean {n f : ℕ} (hf : 2 * f < n) :
    LipschitzWith (Real.toNNReal (Real.sqrt n / (n - 2 * f : ℝ)))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ trimmedMean f x) := by
  have hnn : 0 ≤ Real.sqrt n / (n - 2 * f : ℝ) :=
    div_nonneg (Real.sqrt_nonneg _) (sub_two_mul_pos hf).le
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.coe_toNNReal _ hnn, Real.dist_eq, dist_eq_norm]
  exact abs_trimmedMean_sub_le_l2 hf x y

/-- `ProbabilityTheory.trimmedMean f` is continuous on `EuclideanSpace ℝ (Fin n)` for every `n`
and `f`. -/
theorem continuous_trimmedMean_euclidean {n : ℕ} (f : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ trimmedMean f x) := by
  by_cases hf : 2 * f < n
  · exact (lipschitzWith_trimmedMean_euclidean hf).continuous
  · have hconst : (fun x : EuclideanSpace ℝ (Fin n) ↦ trimmedMean f x) = fun _ ↦ 0 := by
      ext x
      exact trimmedMean_of_le (not_lt.mp hf) x
    rw [hconst]
    exact continuous_const

end LipschitzBounds

/-! ### Multivariate coordinate-wise trimmed mean -/

section CoordinateTrimmedMean

/-- Multivariate coordinate-wise `f`-trimmed mean of `n` vectors in `EuclideanSpace ℝ (Fin d)`,
applying `ProbabilityTheory.trimmedMean f` independently to each coordinate `k : Fin d`. -/
noncomputable def coordTrimmedMean {n d : ℕ} (f : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ trimmedMean f (fun i ↦ g i k)

/-- Unapplied unfolding equation for `ProbabilityTheory.coordTrimmedMean`. -/
theorem coordTrimmedMean_def {n d : ℕ} (f : ℕ) :
    (coordTrimmedMean f :
      (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) =
      fun g ↦ WithLp.toLp 2 fun k ↦ trimmedMean f (fun i ↦ g i k) :=
  (rfl)

/-- Coordinate evaluation of `ProbabilityTheory.coordTrimmedMean`. -/
@[simp, grind =]
theorem coordTrimmedMean_apply {n d : ℕ} (f : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coordTrimmedMean f g k = trimmedMean f (fun i ↦ g i k) :=
  (rfl)

/-- In the degenerate regime `n ≤ 2 * f`, `ProbabilityTheory.coordTrimmedMean f g` vanishes. -/
@[simp]
theorem coordTrimmedMean_of_le {n d f : ℕ} (h : n ≤ 2 * f)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    coordTrimmedMean f g = 0 := by
  ext k
  simp [trimmedMean_of_le h]

/-- When `2 * f < n`, `ProbabilityTheory.coordTrimmedMean f` preserves constant vector tuples. -/
theorem coordTrimmedMean_const {n d f : ℕ} (hf : 2 * f < n)
    (c : EuclideanSpace ℝ (Fin d)) :
    coordTrimmedMean f (fun _ : Fin n ↦ c) = c := by
  ext k
  exact trimmedMean_const hf (c k)

/-- `ProbabilityTheory.coordTrimmedMean` is invariant under arbitrary permutations of the `n`
sample vectors. -/
@[simp, grind =]
theorem coordTrimmedMean_comp_perm {n d : ℕ} (f : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin n)) :
    coordTrimmedMean f (g ∘ σ) = coordTrimmedMean f g := by
  ext k
  exact trimmedMean_comp_perm f (fun i ↦ g i k) σ

/-- Translation equivariance of `ProbabilityTheory.coordTrimmedMean` under adding a constant vector
`c` to every sample point when `2 * f < n`. -/
theorem coordTrimmedMean_add_const {n d f : ℕ} (hf : 2 * f < n)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    coordTrimmedMean f (fun i ↦ g i + c) = coordTrimmedMean f g + c := by
  ext k
  exact trimmedMean_add_const hf (fun i ↦ g i k) (c k)

/-- Translation equivariance of `ProbabilityTheory.coordTrimmedMean` under subtracting a constant
vector `c` from every sample point when `2 * f < n`. -/
theorem coordTrimmedMean_sub_const {n d f : ℕ} (hf : 2 * f < n)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)) :
    coordTrimmedMean f (fun i ↦ g i - c) = coordTrimmedMean f g - c := by
  ext k
  exact trimmedMean_sub_const hf (fun i ↦ g i k) (c k)

/-- Scalar homogeneity of `ProbabilityTheory.coordTrimmedMean` for arbitrary real scalars `a : ℝ`.
-/
theorem coordTrimmedMean_smul {n d : ℕ} (a : ℝ) (f : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    coordTrimmedMean f (fun i ↦ a • g i) = a • coordTrimmedMean f g := by
  ext k
  exact trimmedMean_const_mul a f (fun i ↦ g i k)

/-- Sign antisymmetry of `ProbabilityTheory.coordTrimmedMean`. -/
theorem coordTrimmedMean_neg {n d : ℕ} (f : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    coordTrimmedMean f (-g) = -coordTrimmedMean f g := by
  ext k
  exact trimmedMean_neg f (fun i ↦ g i k)

/-- With zero trimming (`f = 0`) on a nonempty sample (`[NeZero n]`),
`ProbabilityTheory.coordTrimmedMean 0` equals the Euclidean empirical mean
`(n : ℝ)⁻¹ • ∑ i, g i`. -/
theorem coordTrimmedMean_zero_trim {n d : ℕ} [NeZero n]
    (g : Fin n → EuclideanSpace ℝ (Fin d)) :
    coordTrimmedMean 0 g = (n : ℝ)⁻¹ • ∑ i : Fin n, g i := by
  ext k
  have hsum : (∑ i : Fin n, g i) k = ∑ i : Fin n, g i k :=
    map_sum (EuclideanSpace.projₗ k) g Finset.univ
  simp only [coordTrimmedMean_apply, trimmedMean_zero_trim, sampleMean_apply, Fintype.card_fin,
    PiLp.smul_apply, smul_eq_mul, hsum]
  ring

/-- Dimension-free Euclidean `L²` perturbation bound for `ProbabilityTheory.coordTrimmedMean`:
when `2 * f < n`,
`‖coordTrimmedMean f g₁ - coordTrimmedMean f g₂‖ ≤ (√n / (n - 2 * f)) * √(∑ i, ‖g₁ i - g₂ i‖ ^ 2)`.
-/
theorem norm_coordTrimmedMean_sub_le {n d f : ℕ} (hf : 2 * f < n)
    (g₁ g₂ : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖coordTrimmedMean f g₁ - coordTrimmedMean f g₂‖ ≤
      (Real.sqrt n / (n - 2 * f : ℝ)) * Real.sqrt (∑ i : Fin n, ‖g₁ i - g₂ i‖ ^ 2) := by
  have hc : 0 ≤ Real.sqrt n / (n - 2 * f : ℝ) :=
    div_nonneg (Real.sqrt_nonneg _) (sub_two_mul_pos hf).le
  have hsq :
      ‖coordTrimmedMean f g₁ - coordTrimmedMean f g₂‖ ^ 2 ≤
        ((Real.sqrt n / (n - 2 * f : ℝ)) *
          Real.sqrt (∑ i : Fin n, ‖g₁ i - g₂ i‖ ^ 2)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ k : Fin d,
        ((coordTrimmedMean f g₁ - coordTrimmedMean f g₂) k) ^ 2 ≤
          (Real.sqrt n / (n - 2 * f : ℝ)) ^ 2 * ∑ i : Fin n, (g₁ i k - g₂ i k) ^ 2 := by
      intro k
      let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ g₁ i k
      let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ g₂ i k
      have hk : |(coordTrimmedMean f g₁ - coordTrimmedMean f g₂) k| ≤
          (Real.sqrt n / (n - 2 * f : ℝ)) * ‖u - v‖ :=
        abs_trimmedMean_sub_le_l2 hf u v
      calc
        ((coordTrimmedMean f g₁ - coordTrimmedMean f g₂) k) ^ 2
          = |(coordTrimmedMean f g₁ - coordTrimmedMean f g₂) k| ^ 2 := (sq_abs _).symm
        _ ≤ ((Real.sqrt n / (n - 2 * f : ℝ)) * ‖u - v‖) ^ 2 :=
            sq_le_sq₀ (abs_nonneg _) (mul_nonneg hc (norm_nonneg _)) |>.mpr hk
        _ = (Real.sqrt n / (n - 2 * f : ℝ)) ^ 2 * ∑ i : Fin n, (g₁ i k - g₂ i k) ^ 2 := by
            rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
            rfl
    calc
      ∑ k : Fin d, ((coordTrimmedMean f g₁ - coordTrimmedMean f g₂) k) ^ 2
        ≤ ∑ k : Fin d,
            (Real.sqrt n / (n - 2 * f : ℝ)) ^ 2 * ∑ i : Fin n, (g₁ i k - g₂ i k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = (Real.sqrt n / (n - 2 * f : ℝ)) ^ 2 *
            ∑ k : Fin d, ∑ i : Fin n, (g₁ i k - g₂ i k) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (Real.sqrt n / (n - 2 * f : ℝ)) ^ 2 *
            ∑ i : Fin n, ∑ k : Fin d, ((g₁ i - g₂ i) k) ^ 2 := by
          rw [Finset.sum_comm]
          rfl
      _ = (Real.sqrt n / (n - 2 * f : ℝ)) ^ 2 * ∑ i : Fin n, ‖g₁ i - g₂ i‖ ^ 2 := by
          simp_rw [EuclideanSpace.real_norm_sq_eq]
      _ = ((Real.sqrt n / (n - 2 * f : ℝ)) *
            Real.sqrt (∑ i : Fin n, ‖g₁ i - g₂ i‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))).mp hsq

private lemma trimmedMean_one_fin_three_eq {x : Fin 3 → ℝ} {v : ℝ}
    {i j : Fin 3} (hij : i ≠ j) (hi : x i ≤ v) (hj : x j ≤ v)
    {k : Fin 3} (hk : ∀ l : Fin 3, x l < v → l = k) :
    trimmedMean 1 x = v := by
  rw [trimmedMean_middle_odd 1 x, centralSampleMedian_two_mul_add_one 1 x]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]
    have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun l : Fin 3 ↦ x l ≤ v := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> simp [hi, hj]
    have hcard : 2 ≤ Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l ≤ v) := by
      simpa [Finset.card_pair hij] using Finset.card_le_card hsub
    exact lt_of_lt_of_le (by decide : (1 : ℕ) < 2) hcard
  · refine not_lt.mp fun h ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at h
    have hsub : (Finset.univ.filter fun l : Fin 3 ↦ x l < v) ⊆ {k} := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [hk l hl]
    have hcard : Finset.card (Finset.univ.filter fun l : Fin 3 ↦ x l < v) ≤ 1 := by
      simpa using Finset.card_le_card hsub
    exact not_lt_of_ge hcard h

/-- Non-affinity witness for `ProbabilityTheory.trimmedMean` at `n = 3, f = 1`: on `x = ![0, 0, 2]`
and `y = ![0, 2, 0]`, both `trimmedMean 1 x` and `trimmedMean 1 y` vanish, whereas the midpoint
`(1 / 2) • x + (1 / 2) • y = ![0, 1, 1]` has `1`-trimmed mean `1 ≠ 0`. -/
theorem exists_trimmedMean_midpoint_ne :
    ∃ x y : Fin 3 → ℝ,
      trimmedMean 1 (fun i ↦ (1 / 2 : ℝ) * x i + (1 / 2 : ℝ) * y i) ≠
        (1 / 2 : ℝ) * trimmedMean 1 x + (1 / 2 : ℝ) * trimmedMean 1 y := by
  let x : Fin 3 → ℝ := ![0, 0, 2]
  let y : Fin 3 → ℝ := ![0, 2, 0]
  have hx : trimmedMean 1 x = 0 :=
    trimmedMean_one_fin_three_eq (i := 0) (j := 1) (k := 0) (by decide)
      (by norm_num [x]) (by norm_num [x]) fun l hl ↦ by
        fin_cases l <;> norm_num [x] at hl
  have hy : trimmedMean 1 y = 0 :=
    trimmedMean_one_fin_three_eq (i := 0) (j := 2) (k := 0) (by decide)
      (by norm_num [y]) (by norm_num [y]) fun l hl ↦ by
        fin_cases l <;> norm_num [y] at hl
  have hmid : trimmedMean 1 (fun i ↦ (1 / 2 : ℝ) * x i + (1 / 2 : ℝ) * y i) = 1 :=
    trimmedMean_one_fin_three_eq (i := 1) (j := 2) (k := 0) (by decide)
      (by norm_num [x, y]) (by norm_num [x, y]) fun l hl ↦ by
        fin_cases l
        · rfl
        · norm_num [x, y] at hl
        · norm_num [x, y] at hl
  refine ⟨x, y, ?_⟩
  rw [hx, hy, hmid]
  norm_num

/-- Non-affinity witness for `ProbabilityTheory.coordTrimmedMean` at `n = 3, f = 1`:
`coordTrimmedMean 1` does not commute with convex combinations of sample tuples. -/
theorem exists_coordTrimmedMean_midpoint_ne :
    ∃ g₁ g₂ : Fin 3 → EuclideanSpace ℝ (Fin 1),
      coordTrimmedMean 1 (fun i ↦ (1 / 2 : ℝ) • g₁ i + (1 / 2 : ℝ) • g₂ i) ≠
        (1 / 2 : ℝ) • coordTrimmedMean 1 g₁ + (1 / 2 : ℝ) • coordTrimmedMean 1 g₂ := by
  obtain ⟨x, y, hxy⟩ := exists_trimmedMean_midpoint_ne
  refine ⟨fun i ↦ WithLp.toLp 2 fun _ ↦ x i, fun i ↦ WithLp.toLp 2 fun _ ↦ y i, ?_⟩
  intro heq
  apply hxy
  simpa [coordTrimmedMean_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq

/-- Failure of general linear equivariance for `ProbabilityTheory.coordTrimmedMean` in dimension
`d = 2` at `n = 3, f = 1`: there exist `g : Fin 3 → EuclideanSpace ℝ (Fin 2)` and a linear map
`A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)` such that
`coordTrimmedMean 1 (fun i ↦ A (g i)) ≠ A (coordTrimmedMean 1 g)`. -/
theorem exists_linearMap_coordTrimmedMean_ne :
    ∃ (g : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      coordTrimmedMean 1 (fun i ↦ A (g i)) ≠ A (coordTrimmedMean 1 g) := by
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 0]]
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0 + v 1, 0]
      map_add' := fun u v ↦ by
        ext k
        fin_cases k <;> simp [add_add_add_comm]
      map_smul' := fun c v ↦ by
        ext k
        fin_cases k <;> simp [mul_add] }
  have hg0 : trimmedMean 1 (fun i ↦ g i 0) = 0 :=
    trimmedMean_one_fin_three_eq (i := 1) (j := 2) (k := 1) (by decide)
      (by norm_num [g]) (by norm_num [g]) fun l hl ↦ by
        fin_cases l <;> norm_num [g] at hl
  have hg1 : trimmedMean 1 (fun i ↦ g i 1) = 0 :=
    trimmedMean_one_fin_three_eq (i := 0) (j := 2) (k := 0) (by decide)
      (by norm_num [g]) (by norm_num [g]) fun l hl ↦ by
        fin_cases l <;> norm_num [g] at hl
  have hAg0 : trimmedMean 1 (fun i ↦ A (g i) 0) = 1 :=
    trimmedMean_one_fin_three_eq (i := 0) (j := 1) (k := 2) (by decide)
      (by norm_num [g, A]) (by norm_num [g, A]) fun l hl ↦ by
        fin_cases l
        · norm_num [g, A] at hl
        · norm_num [g, A] at hl
        · rfl
  refine ⟨g, A, fun heq ↦ ?_⟩
  have hcoord0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp only [coordTrimmedMean_apply, A, LinearMap.coe_mk, AddHom.coe_mk] at hcoord0
  change trimmedMean 1 (fun i ↦ (g i 0 + g i 1)) =
    trimmedMean 1 (fun i ↦ g i 0) + trimmedMean 1 (fun i ↦ g i 1) at hcoord0
  change trimmedMean 1 (fun i ↦ g i 0 + g i 1) = 1 at hAg0
  rw [hAg0, hg0, hg1] at hcoord0
  norm_num at hcoord0

end CoordinateTrimmedMean

end ProbabilityTheory
