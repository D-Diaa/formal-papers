module

public import PaperLib.Combinatorics.Discrepancy.SubgaussianBalancing
public import Mathlib.Analysis.Matrix.MeasurableSpace

import PaperLib.Probability.Concentration.MartingaleBernstein
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation

/-!
# Sparse Binary Indicator Vectors, Uniform Subset Measures, and Martingale Concentration

Probability distributions and exact combinatorial moment identities for $d$-sparse $\{0, 1\}^n$
indicator vectors and random $n \times T$ sparse binary matrices, together with the offline
row-sum parity lower bound and the Rademacher row-martingale maximal Bernstein inequality.

1. **Sparse binary indicator vectors and uniform measures**: `PaperLib.Discrepancy.sparseBinaryVec`,
   `PaperLib.Discrepancy.uniformSparseBinaryMeasure`, and
   `PaperLib.Discrepancy.sparseBinaryMatrixMeasure`, with `Measure.real` counting, Bochner
   integration, almost-sure support/norm bounds, column measure preservation, and column
   independence (`PaperLib.Discrepancy.iIndepFun_col_sparseBinaryMatrixMeasure`).
2. **Exact hypergeometric inclusion, disjointness, and spread-hit identities**: subset-inclusion
   and upper-power bounds (`PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_inter_subset`,
   `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_inter_subset_le`), coordinate and pair
   moments (`PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_coord_eq_one`,
   `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_pair_eq_one`), disjointness identities
   (`PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_disjoint`,
   `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_coord_eq_zero`,
   `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_pair_eq_zero`), co-occurrence union
   bounds (`PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_hit_mem_sdiff`), and unique
   disjoint-pair hit probabilities
   (`PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_unique_pair_hit`).
3. **Offline row-sum parity bound and Rademacher row-martingale maximal Bernstein inequality**:
   `PaperLib.Discrepancy.sparseBinaryMatrixMeasure_real_forall_sign_norm_ge_one`,
   `PaperLib.Discrepancy.sparseBinaryMatrix_rademacher_maximal_bernstein`, and the `[Nontrivial]`
   benchmark `PaperLib.Discrepancy.sparseBinary_benchmark_four_four_two` on $(n, T, d) = (4, 4, 2)$.

## Main definitions

- `PaperLib.Discrepancy.sparseBinaryVec`: indicator vector $\mathbf{1}_S \in \{0, 1\}^n$ of a
  subset $S \subseteq \mathrm{Fin}\,n$.
- `PaperLib.Discrepancy.uniformSparseBinaryMeasure`: uniform probability measure on the
  $\binom{n}{d}$ $d$-sparse binary indicator vectors in $\mathbb{R}^n$ when $d \le n$.
- `PaperLib.Discrepancy.sparseBinaryMatrixMeasure`: probability distribution on $n \times T$ real
  matrices with i.i.d. columns distributed as `PaperLib.Discrepancy.uniformSparseBinaryMeasure n d`.

## Main results

- `PaperLib.Discrepancy.measurePreserving_transpose_sparseBinaryMatrixMeasure`,
  `PaperLib.Discrepancy.measurePreserving_cols_sparseBinaryMatrixMeasure`,
  `PaperLib.Discrepancy.iIndepFun_col_sparseBinaryMatrixMeasure`: column-law preservation and
  mutual independence of columns.
- `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_coord_eq_one`,
  `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_pair_eq_one`,
  `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_disjoint`,
  `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_inter_subset`,
  `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_hit_mem_sdiff`,
  `PaperLib.Discrepancy.uniformSparseBinaryMeasure_real_unique_pair_hit`: exact hypergeometric
  inclusion, disjointness, union, and unique-pair-hit formulas.
- `PaperLib.Discrepancy.sparseBinaryMatrixMeasure_real_forall_sign_norm_ge_one`,
  `PaperLib.Discrepancy.sparseBinaryMatrix_rademacher_maximal_bernstein`,
  `PaperLib.Discrepancy.sparseBinary_benchmark_four_four_two`: offline row-sum parity lower bound,
  Rademacher row-martingale maximal Bernstein inequality, and concrete $(4, 4, 2)$ benchmark.

## References

* Bansal, N., Jiang, H., Singla, S., and Sinha, M. (2020), *Online vector balancing and geometric
  discrepancy*, Proceedings of the 52nd Annual ACM SIGACT Symposium on Theory of Computing (STOC),
  pp. 1139--1152, DOI: `10.1145/3357713.3384280`.
* Bansal, N., Jiang, H., Meka, R., Singla, S., and Sinha, M. (2021), *Online discrepancy
  minimization for stochastic arrivals*, Proceedings of the 2021 ACM--SIAM Symposium on Discrete
  Algorithms (SODA), pp. 2842--2861, DOI: `10.1137/1.9781611976465.169`.
* Spencer, J. (1985), *Six standard deviations suffice*, Transactions of the American Mathematical
  Society, Vol. 289, No. 2, pp. 679--706, DOI: `10.1090/s0002-9947-1985-0784009-0`.
* Matoušek, J. (1999), *Geometric Discrepancy*, Springer, Algorithms and Combinatorics,
  DOI: `10.1007/978-3-642-03942-3`.
* Chazelle, B. (2000), *The Discrepancy Method*, Cambridge University Press,
  DOI: `10.1017/cbo9780511626371`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

open Discrepancy

namespace PaperLib.Discrepancy

/-! ### Section 1: Sparse Binary Indicator Vectors and Uniform Measures -/

section SparseBinaryMeasures

/-- Indicator vector $\mathbf{1}_S \in \{0, 1\}^n$ of $S \subseteq \mathrm{Fin}\,n$. -/
@[expose] def sparseBinaryVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Function-level definitional formula for `PaperLib.Discrepancy.sparseBinaryVec`. -/
lemma sparseBinaryVec_def {n : ℕ} (S : Finset (Fin n)) :
    sparseBinaryVec S = fun i ↦ if i ∈ S then 1 else 0 := rfl

/-- Pointwise evaluation formula for `PaperLib.Discrepancy.sparseBinaryVec`. -/
@[grind =] lemma sparseBinaryVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    sparseBinaryVec S i = if i ∈ S then 1 else 0 := rfl

/-- Each coordinate of `PaperLib.Discrepancy.sparseBinaryVec` equals $0$ or $1$. -/
lemma sparseBinaryVec_eq_zero_or_one {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    sparseBinaryVec S i = 0 ∨ sparseBinaryVec S i = 1 := by
  by_cases hi : i ∈ S <;> simp [sparseBinaryVec_apply, hi]

/-- Coordinate $i$ of `PaperLib.Discrepancy.sparseBinaryVec S` equals $1$ if and only if
$i \in S$. -/
@[grind =] lemma sparseBinaryVec_eq_one_iff {n : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    sparseBinaryVec S i = 1 ↔ i ∈ S := by
  by_cases hi : i ∈ S <;> simp [sparseBinaryVec_apply, hi]

/-- Coordinate $i$ of `PaperLib.Discrepancy.sparseBinaryVec S` equals $0$ if and only if
$i \notin S$. -/
@[grind =] lemma sparseBinaryVec_eq_zero_iff {n : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    sparseBinaryVec S i = 0 ↔ i ∉ S := by
  by_cases hi : i ∈ S <;> simp [sparseBinaryVec_apply, hi]

/-- Coordinate $i$ of `PaperLib.Discrepancy.sparseBinaryVec S` is nonzero if and only if
$i \in S$. -/
@[grind =] lemma sparseBinaryVec_ne_zero_iff {n : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    sparseBinaryVec S i ≠ 0 ↔ i ∈ S := by
  by_cases hi : i ∈ S <;> simp [sparseBinaryVec_apply, hi]

/-- The indicator vector of the empty subset is zero. -/
@[simp] lemma sparseBinaryVec_empty {n : ℕ} : sparseBinaryVec (∅ : Finset (Fin n)) = 0 := by
  ext i; simp [sparseBinaryVec_apply]

/-- Every coordinate of `PaperLib.Discrepancy.sparseBinaryVec` is nonnegative. -/
lemma sparseBinaryVec_nonneg {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    0 ≤ sparseBinaryVec S i := by by_cases hi : i ∈ S <;> simp [sparseBinaryVec_apply, hi]

/-- Every coordinate of `PaperLib.Discrepancy.sparseBinaryVec` is bounded above by $1$. -/
lemma sparseBinaryVec_le_one {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    sparseBinaryVec S i ≤ 1 := by by_cases hi : i ∈ S <;> simp [sparseBinaryVec_apply, hi]

/-- Idempotence of coordinates of `PaperLib.Discrepancy.sparseBinaryVec`. -/
lemma sq_sparseBinaryVec {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (sparseBinaryVec S i) ^ 2 = sparseBinaryVec S i := by
  by_cases hi : i ∈ S <;> simp [sparseBinaryVec_apply, hi]

/-- The support of `PaperLib.Discrepancy.sparseBinaryVec S` is `(S : Set (Fin n))`. -/
@[simp] lemma support_sparseBinaryVec {n : ℕ} (S : Finset (Fin n)) :
    Function.support (sparseBinaryVec S) = (S : Set (Fin n)) := by
  ext i; simp [Function.mem_support, sparseBinaryVec_ne_zero_iff]

/-- The coordinate sum of `PaperLib.Discrepancy.sparseBinaryVec S` equals `#S`. -/
lemma sum_sparseBinaryVec {n : ℕ} (S : Finset (Fin n)) :
    ∑ i : Fin n, sparseBinaryVec S i = (#S : ℝ) := by simp [sparseBinaryVec_apply]

/-- `PaperLib.Discrepancy.sparseBinaryVec` is injective on coordinate subsets of `Fin n`. -/
lemma sparseBinaryVec_injective (n : ℕ) : Function.Injective (sparseBinaryVec (n := n)) :=
  fun _ _ h ↦ by
    ext i; simpa [sparseBinaryVec_eq_one_iff] using congrArg (· = (1 : ℝ)) (congr_fun h i)

/-- Every sparse binary indicator vector has $\ell_\infty$ norm at most $1$. -/
lemma norm_sparseBinaryVec_le_one {n : ℕ} (S : Finset (Fin n)) : ‖sparseBinaryVec S‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sparseBinaryVec_nonneg S i)]
    exact sparseBinaryVec_le_one S i

/-- Uniform probability measure on the $\binom{n}{d}$ $d$-sparse binary indicator vectors in
$\mathbb{R}^n$ when $d \le n$, defaulting to $\delta_0$ when $n < d$. -/
@[expose] noncomputable def uniformSparseBinaryMeasure (n d : ℕ) : Measure (Fin n → ℝ) :=
  if d ≤ n then ((n.choose d : ℝ≥0∞)⁻¹ •
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, Measure.dirac (sparseBinaryVec S))
  else Measure.dirac 0

/-- Explicit definitional formula for `PaperLib.Discrepancy.uniformSparseBinaryMeasure`. -/
theorem uniformSparseBinaryMeasure_def (n d : ℕ) :
    uniformSparseBinaryMeasure n d =
      if d ≤ n then ((n.choose d : ℝ≥0∞)⁻¹ •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, Measure.dirac (sparseBinaryVec S))
      else Measure.dirac 0 := rfl

/-- Formula for `PaperLib.Discrepancy.uniformSparseBinaryMeasure` in the valid sparsity regime
$d \le n$. -/
theorem uniformSparseBinaryMeasure_of_le {n d : ℕ} (hd : d ≤ n) :
    uniformSparseBinaryMeasure n d = ((n.choose d : ℝ≥0∞)⁻¹ •
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        Measure.dirac (sparseBinaryVec S)) := by simp [uniformSparseBinaryMeasure_def, hd]

/-- Formula for `PaperLib.Discrepancy.uniformSparseBinaryMeasure` outside the regime $d \le n$. -/
theorem uniformSparseBinaryMeasure_of_lt {n d : ℕ} (hd : n < d) :
    uniformSparseBinaryMeasure n d = Measure.dirac 0 := by
  simp [uniformSparseBinaryMeasure_def, not_le_of_gt hd]

/-- `PaperLib.Discrepancy.uniformSparseBinaryMeasure n d` is a probability measure for all
$n, d \in \mathbb{N}$. -/
instance instIsProbabilityMeasureUniformSparseBinaryMeasure (n d : ℕ) :
    IsProbabilityMeasure (uniformSparseBinaryMeasure n d) := by
  by_cases hd : d ≤ n
  · rw [uniformSparseBinaryMeasure_of_le hd]; refine ⟨?_⟩
    have hpos : (n.choose d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
    simp only [_root_.smul_apply, _root_.sum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)
  · rw [uniformSparseBinaryMeasure_of_lt (Nat.lt_of_not_ge hd)]; infer_instance

/-- Exact `Measure.real` counting formula for `PaperLib.Discrepancy.uniformSparseBinaryMeasure`
($d \le n$). -/
theorem uniformSparseBinaryMeasure_real_eq {n d : ℕ} (hd : d ≤ n) (E : Set (Fin n → ℝ))
    [DecidablePred (· ∈ E)] :
    (uniformSparseBinaryMeasure n d).real E =
      (#(((Finset.univ : Finset (Fin n)).powersetCard d).filter
        (fun S ↦ sparseBinaryVec S ∈ E)) : ℝ) / (n.choose d : ℝ) := by
  rw [measureReal_def, uniformSparseBinaryMeasure_of_le hd]
  simp only [_root_.smul_apply, _root_.sum_apply, Measure.dirac_apply, smul_eq_mul]
  have hsum : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      E.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (sparseBinaryVec S)) =
      (#(((Finset.univ : Finset (Fin n)).powersetCard d).filter
        (fun S ↦ sparseBinaryVec S ∈ E)) : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl fun S _ ↦ (by by_cases hS : sparseBinaryVec S ∈ E <;> simp [hS] :
      E.indicator (1 : (Fin n → ℝ) → ℝ≥0∞) (sparseBinaryVec S) =
        if sparseBinaryVec S ∈ E then 1 else 0),
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

private lemma integrable_sum_dirac_sparseBinaryVec {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (s : Finset (Finset (Fin n))) (f : (Fin n → ℝ) → E) :
    Integrable f (∑ S ∈ s, Measure.dirac (sparseBinaryVec S)) :=
  integrable_finsetSum_measure.mpr fun _ _ ↦ integrable_dirac (by simp)

/-- Every function into a normed group is integrable under
`PaperLib.Discrepancy.uniformSparseBinaryMeasure`. -/
theorem integrable_uniformSparseBinaryMeasure {n d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin n → ℝ) → E) : Integrable f (uniformSparseBinaryMeasure n d) := by
  by_cases hd : d ≤ n
  · rw [uniformSparseBinaryMeasure_of_le hd]
    exact (integrable_sum_dirac_sparseBinaryVec _ f).smul_measure
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.choose_pos hd).ne'))
  · rw [uniformSparseBinaryMeasure_of_lt (Nat.lt_of_not_ge hd)]; exact integrable_dirac (by simp)

/-- Bochner integral formula under `PaperLib.Discrepancy.uniformSparseBinaryMeasure` when
$d \le n$. -/
theorem integral_uniformSparseBinaryMeasure {n d : ℕ} (hd : d ≤ n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : (Fin n → ℝ) → E) :
    ∫ v, f v ∂uniformSparseBinaryMeasure n d = (n.choose d : ℝ)⁻¹ •
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, f (sparseBinaryVec S) := by
  rw [uniformSparseBinaryMeasure_of_le hd, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]; congr 1
  induction ((Finset.univ : Finset (Fin n)).powersetCard d) using Finset.cons_induction with
  | empty => simp
  | cons S s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      integral_add_measure (integrable_dirac (by simp)) (integrable_sum_dirac_sparseBinaryVec s f),
      integral_dirac, ih]

/-- Almost surely under `PaperLib.Discrepancy.uniformSparseBinaryMeasure n d` ($d \le n$), a
sample vector has the form `sparseBinaryVec S` for some $d$-element subset
$S \subseteq \mathrm{Fin}\,n$. -/
theorem ae_uniformSparseBinaryMeasure_mem_powersetCard {n d : ℕ} (hd : d ≤ n) :
    ∀ᵐ v ∂uniformSparseBinaryMeasure n d,
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, v = sparseBinaryVec S := by
  rw [ae_iff, uniformSparseBinaryMeasure_of_le hd]
  simp only [_root_.smul_apply, _root_.sum_apply, Measure.dirac_apply, smul_eq_mul, mul_eq_zero]
  exact Or.inr <| Finset.sum_eq_zero fun S hS ↦
    Set.indicator_of_notMem (not_not.mpr ⟨S, hS, rfl⟩) 1

/-- Almost surely under `PaperLib.Discrepancy.uniformSparseBinaryMeasure n d`, every sample vector
has $\ell_\infty$ norm at most $1$. -/
theorem ae_uniformSparseBinaryMeasure_norm_le_one (n d : ℕ) :
    ∀ᵐ v ∂uniformSparseBinaryMeasure n d, ‖v‖ ≤ 1 := by
  by_cases hd : d ≤ n
  · filter_upwards [ae_uniformSparseBinaryMeasure_mem_powersetCard hd] with v hv
    rcases hv with ⟨S, _, rfl⟩; exact norm_sparseBinaryVec_le_one S
  · rw [uniformSparseBinaryMeasure_of_lt (Nat.lt_of_not_ge hd), ae_iff, Measure.dirac_apply]; simp

private def colsToMatrixMeasurableEquiv (n T : ℕ) :
    (Fin T → Fin n → ℝ) ≃ᵐ Matrix (Fin n) (Fin T) ℝ where
  toFun cols i t := cols t i
  invFun := Matrix.col
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.of_eval_matrix _ fun i t ↦
    (measurable_pi_apply i).comp (measurable_pi_apply t)
  measurable_invFun := Measurable.of_eval fun t ↦
    Measurable.of_eval fun i ↦ Matrix.measurable_apply (i := i) (j := t)

/-- Probability distribution on $n \times T$ real matrices whose $T$ columns are drawn
independently from `PaperLib.Discrepancy.uniformSparseBinaryMeasure n d`. -/
@[expose] noncomputable def sparseBinaryMatrixMeasure (n T d : ℕ) :
    Measure (Matrix (Fin n) (Fin T) ℝ) :=
  (Measure.pi (fun _ : Fin T ↦ uniformSparseBinaryMeasure n d)).map (fun cols i t ↦ cols t i)

/-- Explicit definitional formula for `PaperLib.Discrepancy.sparseBinaryMatrixMeasure`. -/
theorem sparseBinaryMatrixMeasure_def (n T d : ℕ) :
    sparseBinaryMatrixMeasure n T d =
      (Measure.pi (fun _ : Fin T ↦ uniformSparseBinaryMeasure n d)).map
        (fun cols i t ↦ cols t i) := rfl

/-- The transposition map `cols ↦ (fun i t ↦ cols t i)` is measure-preserving onto
`PaperLib.Discrepancy.sparseBinaryMatrixMeasure n T d`. -/
theorem measurePreserving_transpose_sparseBinaryMatrixMeasure (n T d : ℕ) :
    MeasurePreserving
      (fun (cols : Fin T → Fin n → ℝ) ↦ (fun i t ↦ cols t i : Matrix (Fin n) (Fin T) ℝ))
      (Measure.pi (fun _ : Fin T ↦ uniformSparseBinaryMeasure n d))
      (sparseBinaryMatrixMeasure n T d) :=
  ⟨(colsToMatrixMeasurableEquiv n T).measurable, rfl⟩

/-- `PaperLib.Discrepancy.sparseBinaryMatrixMeasure n T d` is a probability measure. -/
instance instIsProbabilityMeasureSparseBinaryMatrixMeasure (n T d : ℕ) :
    IsProbabilityMeasure (sparseBinaryMatrixMeasure n T d) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurePreserving_transpose_sparseBinaryMatrixMeasure n T d).measurable.aemeasurable).mpr
    inferInstance

/-- `Matrix.col` is measure-preserving from `PaperLib.Discrepancy.sparseBinaryMatrixMeasure n T d`
onto the $T$-fold product of `PaperLib.Discrepancy.uniformSparseBinaryMeasure n d`. -/
theorem measurePreserving_cols_sparseBinaryMatrixMeasure (n T d : ℕ) :
    MeasurePreserving (Matrix.col : Matrix (Fin n) (Fin T) ℝ → Fin T → Fin n → ℝ)
      (sparseBinaryMatrixMeasure n T d)
      (Measure.pi (fun _ : Fin T ↦ uniformSparseBinaryMeasure n d)) := by
  change MeasurePreserving (colsToMatrixMeasurableEquiv n T).symm
    ((Measure.pi (fun _ : Fin T ↦ uniformSparseBinaryMeasure n d)).map
      (colsToMatrixMeasurableEquiv n T)) _
  refine ⟨(colsToMatrixMeasurableEquiv n T).symm.measurable, ?_⟩
  rw [Measure.map_map (colsToMatrixMeasurableEquiv n T).symm.measurable
    (colsToMatrixMeasurableEquiv n T).measurable]; simp

/-- Each individual column projection `A ↦ A.col t` is measure-preserving onto
`PaperLib.Discrepancy.uniformSparseBinaryMeasure n d`. -/
theorem measurePreserving_col_sparseBinaryMatrixMeasure {n T d : ℕ} (t : Fin T) :
    MeasurePreserving (fun A : Matrix (Fin n) (Fin T) ℝ ↦ A.col t)
      (sparseBinaryMatrixMeasure n T d) (uniformSparseBinaryMeasure n d) :=
  (measurePreserving_eval (fun _ : Fin T ↦ uniformSparseBinaryMeasure n d) t).comp
    (measurePreserving_cols_sparseBinaryMatrixMeasure n T d)

/-- Under `PaperLib.Discrepancy.sparseBinaryMatrixMeasure n T d`, the $T$ columns `A ↦ A.col t`
are mutually independent random vectors. -/
theorem iIndepFun_col_sparseBinaryMatrixMeasure (n T d : ℕ) :
    iIndepFun (fun (t : Fin T) (A : Matrix (Fin n) (Fin T) ℝ) ↦ A.col t)
      (sparseBinaryMatrixMeasure n T d) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun t ↦
    (measurePreserving_col_sparseBinaryMatrixMeasure (n := n) (d := d) t).measurable.aemeasurable]
  rw [show (fun (A : Matrix (Fin n) (Fin T) ℝ) (t : Fin T) ↦ A.col t) = Matrix.col from rfl,
    (measurePreserving_cols_sparseBinaryMatrixMeasure n T d).map_eq]
  congr 1; funext t
  exact (measurePreserving_col_sparseBinaryMatrixMeasure (n := n) (d := d) t).map_eq.symm

end SparseBinaryMeasures

/-! ### Section 2: Exact Hypergeometric Inclusion, Disjointness, and Spread-Hit Identities -/

section SparseBinaryMoments

private lemma mul_choose_eq_mul_choose_pred {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    d * n.choose d = n * (n - 1).choose (d - 1) := by
  cases n with
  | zero => omega
  | succ m => cases d with
    | zero => omega
    | succ k => simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m k).symm

private lemma sub_mul_choose_eq_mul_choose {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) :
    (n - d) * n.choose d = n * (n - 1).choose d := by
  by_cases hnd : d = n
  · subst hnd; simp [Nat.choose_eq_zero_of_lt (show d - 1 < d by omega)]
  · rw [← Nat.choose_symm hdn, ← Nat.choose_symm (show d ≤ n - 1 by omega)]
    have h := mul_choose_eq_mul_choose_pred (n := n) (d := n - d) (by omega) (by omega)
    rwa [show n - d - 1 = n - 1 - d by omega] at h

private lemma card_powersetCard_filter_subset {n d : ℕ} (K : Finset (Fin n)) :
    #(((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun S ↦ K ⊆ S)) =
      if #K ≤ d then (n - #K).choose (d - #K) else 0 := by
  classical
  split_ifs with hKd
  · rw [Finset.card_bij (t := (Finset.univ \ K).powersetCard (d - #K)) (fun S _ ↦ S \ K)
      (fun S hS ↦ by
        rcases Finset.mem_filter.mp hS with ⟨hSp, hKS⟩
        rcases Finset.mem_powersetCard.mp hSp with ⟨hSu, hSc⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hSu Finset.Subset.rfl,
          by rw [Finset.card_sdiff_of_subset hKS, hSc]⟩)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2, heq])
      (fun T hT ↦ by
        rcases Finset.mem_powersetCard.mp hT with ⟨hTu, hTc⟩
        have hdisj : Disjoint T K := Disjoint.mono_left hTu Finset.sdiff_disjoint
        exact ⟨T ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hTc]; omega⟩,
          Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩),
      Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ K),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro S hS hKS
    have := (Finset.card_le_card hKS).trans_eq (Finset.mem_powersetCard.mp hS).2; omega

/-- **Exact subset-inclusion identity**: for $d \le n$ and $K \subseteq \mathrm{Fin}\,n$, the
probability under `PaperLib.Discrepancy.uniformSparseBinaryMeasure n d` that $v_i = 1$ for all
$i \in K$ equals $\binom{n - |K|}{d - |K|} / \binom{n}{d}$ if $|K| \le d$, and $0$ otherwise. -/
theorem uniformSparseBinaryMeasure_real_inter_subset {n d : ℕ} (hd : d ≤ n) (K : Finset (Fin n)) :
    (uniformSparseBinaryMeasure n d).real {v | ∀ i ∈ K, v i = 1} =
      if #K ≤ d then ((n - #K).choose (d - #K) : ℝ) / (n.choose d : ℝ) else 0 := by
  classical
  rw [uniformSparseBinaryMeasure_real_eq hd,
    show ((Finset.univ : Finset (Fin n)).powersetCard d).filter
      (fun S ↦ sparseBinaryVec S ∈ {v : Fin n → ℝ | ∀ i ∈ K, v i = 1}) =
      ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun S ↦ K ⊆ S) by
        ext S; simp [Finset.subset_iff, sparseBinaryVec_eq_one_iff],
    card_powersetCard_filter_subset]
  split_ifs <;> simp

private lemma choose_sub_div_choose_le_pow :
    ∀ k {n d : ℕ}, 1 ≤ n → k ≤ d → d ≤ n →
      ((n - k).choose (d - k) : ℝ) / (n.choose d : ℝ) ≤ ((d : ℝ) / (n : ℝ)) ^ k
  | 0, n, d, _, _, hdn => by
    simp [div_self (Nat.cast_pos.mpr (Nat.choose_pos hdn) : (0 : ℝ) < n.choose d).ne']
  | k + 1, n, d, hn, hkd, hdn => by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ d = 1 := by omega
      norm_num
    · have hd1 : 1 ≤ d := by omega
      have hch : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hdn)
      have hch1 : (0 : ℝ) < ((n - 1).choose (d - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : ((n - 1).choose (d - 1) : ℝ) / (n.choose d : ℝ) = (d : ℝ) / (n : ℝ) := by
        have hbin : (d : ℝ) * (n.choose d : ℝ) = (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) := by
          exact_mod_cast mul_choose_eq_mul_choose_pred hd1 hdn
        rw [div_eq_div_iff hch.ne' hn_pos.ne']; linarith
      have hih := choose_sub_div_choose_le_pow k (n := n - 1) (d := d - 1)
        (by omega) (by omega) (by omega)
      have hsub_eq : ((n - (k + 1)).choose (d - (k + 1)) : ℝ) / (n.choose d : ℝ) =
          (((n - 1).choose (d - 1) : ℝ) / (n.choose d : ℝ)) *
            (((n - 1 - k).choose (d - 1 - k) : ℝ) / ((n - 1).choose (d - 1) : ℝ)) := by
        rw [show n - (k + 1) = n - 1 - k by omega, show d - (k + 1) = d - 1 - k by omega]
        field_simp [hch.ne', hch1.ne']
      have hfrac_le : ((d - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hn1_pos hn_pos, Nat.cast_sub hd1, Nat.cast_sub hn]
        have hdnR : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdn
        nlinarith
      rw [hsub_eq, hstep, pow_succ']
      exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfrac_le k) (by positivity))

/-- **Negative-association subset-inclusion upper bound**: for $1 \le n$, $d \le n$, and
$K \subseteq \mathrm{Fin}\,n$, `(uniformSparseBinaryMeasure n d).real {v | ∀ i ∈ K, v i = 1} ≤
(d / n) ^ #K`. -/
theorem uniformSparseBinaryMeasure_real_inter_subset_le {n d : ℕ} (hd : d ≤ n) (hn : 1 ≤ n)
    (K : Finset (Fin n)) :
    (uniformSparseBinaryMeasure n d).real {v | ∀ i ∈ K, v i = 1} ≤ ((d : ℝ) / (n : ℝ)) ^ #K := by
  rw [uniformSparseBinaryMeasure_real_inter_subset hd K]
  split_ifs with hKd
  · exact choose_sub_div_choose_le_pow (#K) hn hKd hd
  · positivity

/-- **Single-coordinate inclusion probability**: for $1 \le n$, $d \le n$, and
$i \in \mathrm{Fin}\,n$, `(uniformSparseBinaryMeasure n d).real {v | v i = 1} = d / n`. -/
theorem uniformSparseBinaryMeasure_real_coord_eq_one {n d : ℕ} (hd : d ≤ n) (hn : 1 ≤ n)
    (i : Fin n) :
    (uniformSparseBinaryMeasure n d).real {v | v i = 1} = (d : ℝ) / (n : ℝ) := by
  rw [show ({v : Fin n → ℝ | v i = 1}) = {v | ∀ j ∈ ({i} : Finset (Fin n)), v j = 1} by
      ext v; simp, uniformSparseBinaryMeasure_real_inter_subset hd {i}, Finset.card_singleton]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hch_pos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  split_ifs with hd1
  · rw [div_eq_div_iff hch_pos.ne' hn_pos.ne']
    have hbin : (d : ℝ) * (n.choose d : ℝ) = (n : ℝ) * ((n - 1).choose (d - 1) : ℝ) := by
      exact_mod_cast mul_choose_eq_mul_choose_pred hd1 hd
    linarith
  · obtain rfl : d = 0 := by omega
    simp

/-- **Single-coordinate nonzero probability**: for $1 \le n$, $d \le n$, and
$i \in \mathrm{Fin}\,n$, `(uniformSparseBinaryMeasure n d).real {v | v i ≠ 0} = d / n`. -/
theorem uniformSparseBinaryMeasure_real_coord_ne_zero {n d : ℕ} (hd : d ≤ n) (hn : 1 ≤ n)
    (i : Fin n) :
    (uniformSparseBinaryMeasure n d).real {v | v i ≠ 0} = (d : ℝ) / (n : ℝ) := by
  classical
  rw [uniformSparseBinaryMeasure_real_eq hd, ← uniformSparseBinaryMeasure_real_coord_eq_one hd hn i,
    uniformSparseBinaryMeasure_real_eq hd]
  congr 3; ext S; simp [sparseBinaryVec_ne_zero_iff, sparseBinaryVec_eq_one_iff]

/-- **Distinct-pair inclusion probability**: for $2 \le n$, $d \le n$, and $i \neq i'$,
`(uniformSparseBinaryMeasure n d).real {v | v i = 1 ∧ v i' = 1} = d * (d - 1) / (n * (n - 1))`. -/
theorem uniformSparseBinaryMeasure_real_pair_eq_one {n d : ℕ} (hd : d ≤ n) (hn : 2 ≤ n)
    {i i' : Fin n} (hii' : i ≠ i') :
    (uniformSparseBinaryMeasure n d).real {v | v i = 1 ∧ v i' = 1} =
      ((d : ℝ) * (d - 1)) / ((n : ℝ) * (n - 1)) := by
  classical
  rw [show ({v : Fin n → ℝ | v i = 1 ∧ v i' = 1}) =
      {v | ∀ j ∈ ({i, i'} : Finset (Fin n)), v j = 1} by ext v; simp,
    uniformSparseBinaryMeasure_real_inter_subset hd {i, i'}, Finset.card_pair hii']
  have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hch_pos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  split_ifs with hd2
  · rw [div_eq_div_iff hch_pos.ne' hn_pos.ne']
    have h1 := mul_choose_eq_mul_choose_pred (show 1 ≤ d by omega) hd
    have h2 : (d - 1) * (n - 1).choose (d - 1) = (n - 1) * (n - 2).choose (d - 2) := by
      simpa [Nat.sub_sub] using
        mul_choose_eq_mul_choose_pred (n := n - 1) (d := d - 1) (by omega) (by omega)
    have hR : ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * (n.choose d : ℝ) =
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ((n - 2).choose (d - 2) : ℝ) := by
      exact_mod_cast (show d * (d - 1) * n.choose d = n * (n - 1) * (n - 2).choose (d - 2) by
        nlinarith)
    rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_sub (show 1 ≤ n by omega)] at hR
    push_cast at hR; linarith
  · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp

/-- **Distinct-pair nonzero probability**: for $2 \le n$, $d \le n$, and $i \neq i'$,
`(uniformSparseBinaryMeasure n d).real {v | v i ≠ 0 ∧ v i' ≠ 0} = d * (d - 1) / (n * (n - 1))`. -/
theorem uniformSparseBinaryMeasure_real_pair_ne_zero {n d : ℕ} (hd : d ≤ n) (hn : 2 ≤ n)
    {i i' : Fin n} (hii' : i ≠ i') :
    (uniformSparseBinaryMeasure n d).real {v | v i ≠ 0 ∧ v i' ≠ 0} =
      ((d : ℝ) * (d - 1)) / ((n : ℝ) * (n - 1)) := by
  classical
  rw [uniformSparseBinaryMeasure_real_eq hd,
    ← uniformSparseBinaryMeasure_real_pair_eq_one hd hn hii',
    uniformSparseBinaryMeasure_real_eq hd]
  congr 3; ext S; simp [sparseBinaryVec_ne_zero_iff, sparseBinaryVec_eq_one_iff]

/-- **Exact subset-disjointness identity**: for $d \le n$ and $U \subseteq \mathrm{Fin}\,n$,
`(uniformSparseBinaryMeasure n d).real {v | ∀ i ∈ U, v i = 0} =
(n - #U).choose d / n.choose d`. -/
theorem uniformSparseBinaryMeasure_real_disjoint {n d : ℕ} (hd : d ≤ n) (U : Finset (Fin n)) :
    (uniformSparseBinaryMeasure n d).real {v | ∀ i ∈ U, v i = 0} =
      ((n - #U).choose d : ℝ) / (n.choose d : ℝ) := by
  classical
  rw [uniformSparseBinaryMeasure_real_eq hd]
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard d).filter
      (fun S ↦ sparseBinaryVec S ∈ {v : Fin n → ℝ | ∀ i ∈ U, v i = 0}) =
      (Finset.univ \ U).powersetCard d := by
    ext S; constructor
    · intro hS; rcases Finset.mem_filter.mp hS with ⟨hSp, h0⟩
      exact Finset.mem_powersetCard.mpr ⟨fun x hxS ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, fun hxU ↦ (sparseBinaryVec_eq_zero_iff.mp (h0 x hxU)) hxS⟩,
        (Finset.mem_powersetCard.mp hSp).2⟩
    · intro hS; rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩,
        fun x hxU ↦ sparseBinaryVec_eq_zero_iff.mpr fun hxS ↦
          (Finset.mem_sdiff.mp (hsub hxS)).2 hxU⟩
  rw [hfilt, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
    Finset.card_univ, Fintype.card_fin]

/-- **Single-coordinate zero probability**: for $1 \le n$, $d \le n$, and $i \in \mathrm{Fin}\,n$,
`(uniformSparseBinaryMeasure n d).real {v | v i = 0} = 1 - d / n`. -/
theorem uniformSparseBinaryMeasure_real_coord_eq_zero {n d : ℕ} (hd : d ≤ n) (hn : 1 ≤ n)
    (i : Fin n) :
    (uniformSparseBinaryMeasure n d).real {v | v i = 0} = 1 - (d : ℝ) / (n : ℝ) := by
  rw [show ({v : Fin n → ℝ | v i = 0}) = {v | ∀ j ∈ ({i} : Finset (Fin n)), v j = 0} by
      ext v; simp, uniformSparseBinaryMeasure_real_disjoint hd {i}, Finset.card_singleton]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hch_pos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hbin : (((n - d : ℕ) : ℝ)) * (n.choose d : ℝ) = (n : ℝ) * ((n - 1).choose d : ℝ) := by
    exact_mod_cast sub_mul_choose_eq_mul_choose hn hd
  rw [Nat.cast_sub hd] at hbin
  rw [show 1 - (d : ℝ) / (n : ℝ) = ((n : ℝ) - (d : ℝ)) / (n : ℝ) by field_simp,
    div_eq_div_iff hch_pos.ne' hn_pos.ne']; linarith

/-- **Distinct-pair zero probability**: for $2 \le n$, $d \le n$, and $i \neq i'$,
`(uniformSparseBinaryMeasure n d).real {v | v i = 0 ∧ v i' = 0} =
(1 - d / n) * (1 - d / (n - 1))`. -/
theorem uniformSparseBinaryMeasure_real_pair_eq_zero {n d : ℕ} (hd : d ≤ n) (hn : 2 ≤ n)
    {i i' : Fin n} (hii' : i ≠ i') :
    (uniformSparseBinaryMeasure n d).real {v | v i = 0 ∧ v i' = 0} =
      (1 - (d : ℝ) / (n : ℝ)) * (1 - (d : ℝ) / ((n : ℝ) - 1)) := by
  classical
  rw [show ({v : Fin n → ℝ | v i = 0 ∧ v i' = 0}) =
      {v | ∀ j ∈ ({i, i'} : Finset (Fin n)), v j = 0} by ext v; simp,
    uniformSparseBinaryMeasure_real_disjoint hd {i, i'}, Finset.card_pair hii']
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hch_pos : (0 : ℝ) < (n.choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have hrhs : (1 - (d : ℝ) / (n : ℝ)) * (1 - (d : ℝ) / ((n : ℝ) - 1)) =
      (((n : ℝ) - d) * ((n : ℝ) - 1 - d)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    have : (n : ℝ) ≠ 0 := by linarith
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hrhs, div_eq_div_iff hch_pos.ne' hden_pos.ne']
  by_cases hd2 : d ≤ n - 2
  · have h1 := sub_mul_choose_eq_mul_choose (by omega : 1 ≤ n) hd
    have h2 : (n - 1 - d) * (n - 1).choose d = (n - 1) * (n - 2).choose d := by
      have := sub_mul_choose_eq_mul_choose (n := n - 1) (d := d) (by omega) (by omega)
      rwa [show n - 1 - 1 = n - 2 by omega] at this
    have hR : (((n - d : ℕ) : ℝ) * ((n - 1 - d : ℕ) : ℝ)) * (n.choose d : ℝ) =
        ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * ((n - 2).choose d : ℝ) := by
      exact_mod_cast (show (n - d) * (n - 1 - d) * n.choose d = n * (n - 1) * (n - 2).choose d by
        nlinarith)
    rw [Nat.cast_sub hd, Nat.cast_sub (show d ≤ n - 1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega)] at hR
    push_cast at hR; linarith
  · rcases (show d = n - 1 ∨ d = n by omega) with hd_eq | hd_eq
    · subst hd_eq
      rw [Nat.choose_eq_zero_of_lt (show n - 2 < n - 1 by omega),
        Nat.cast_sub (show 1 ≤ n by omega)]; push_cast; ring
    · rw [hd_eq, Nat.choose_eq_zero_of_lt (show n - 2 < n by omega)]; simp

/-- **Co-occurrence union bound over $C \setminus \{i\}$**: for $2 \le n$, $d \le n$,
$i \in \mathrm{Fin}\,n$, and $C \subseteq \mathrm{Fin}\,n$, the probability under
`PaperLib.Discrepancy.uniformSparseBinaryMeasure n d` that $v_i \neq 0$ and $v_{i'} \neq 0$ for
some $i' \in C \setminus \{i\}$ is at most $|C \setminus \{i\}| \cdot d(d - 1) / (n(n - 1))$. -/
theorem uniformSparseBinaryMeasure_real_hit_mem_sdiff {n d : ℕ} (hd : d ≤ n) (hn : 2 ≤ n)
    (i : Fin n) (C : Finset (Fin n)) :
    (uniformSparseBinaryMeasure n d).real {v | v i ≠ 0 ∧ ∃ i' ∈ C.erase i, v i' ≠ 0} ≤
      (#(C.erase i) : ℝ) * (((d : ℝ) * (d - 1)) / ((n : ℝ) * (n - 1))) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  rw [← mul_div_assoc, le_div_iff₀ hden]
  have hle : (uniformSparseBinaryMeasure n d).real
      {v | v i ≠ 0 ∧ ∃ i' ∈ C.erase i, v i' ≠ 0} ≤
      ∑ i' ∈ C.erase i, (uniformSparseBinaryMeasure n d).real {v | v i ≠ 0 ∧ v i' ≠ 0} := by
    rw [show ({v : Fin n → ℝ | v i ≠ 0 ∧ ∃ i' ∈ C.erase i, v i' ≠ 0}) =
        ⋃ i' ∈ C.erase i, {v : Fin n → ℝ | v i ≠ 0 ∧ v i' ≠ 0} by ext v; simp]
    exact measureReal_biUnion_finset_le (C.erase i) _
  refine (mul_le_mul_of_nonneg_right hle hden.le).trans_eq ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun _ ↦ (d : ℝ) * (d - 1)) fun i' hi' ↦ by
    rw [uniformSparseBinaryMeasure_real_pair_ne_zero hd hn (Finset.mem_erase.mp hi').1.symm,
      div_mul_cancel₀ _ hden.ne'], Finset.sum_const, nsmul_eq_mul]

/-- **Exact unique disjoint-pair hit probability**: for $2 \le d \le n$ and disjoint subsets
$I_L, I_R \subseteq \mathrm{Fin}\,n$, the probability under
`PaperLib.Discrepancy.uniformSparseBinaryMeasure n d` that $v$ has exactly one nonzero coordinate
in $I_L$ and one in $I_R$ equals
$|I_L| \cdot |I_R| \cdot \binom{n - (|I_L| + |I_R|)}{d - 2} / \binom{n}{d}$. -/
theorem uniformSparseBinaryMeasure_real_unique_pair_hit {n d : ℕ} (hd2 : 2 ≤ d) (hd : d ≤ n)
    {I_L I_R : Finset (Fin n)} (hdisj : Disjoint I_L I_R) :
    (uniformSparseBinaryMeasure n d).real
        {v | #(I_L.filter (fun i ↦ v i ≠ 0)) = 1 ∧ #(I_R.filter (fun i ↦ v i ≠ 0)) = 1} =
      ((#I_L : ℝ) * (#I_R : ℝ) * ((n - (#I_L + #I_R)).choose (d - 2) : ℝ)) /
        (n.choose d : ℝ) := by
  classical
  rw [uniformSparseBinaryMeasure_real_eq hd]
  let R : Finset (Fin n) := Finset.univ \ (I_L ∪ I_R)
  let G : Finset (Fin n × Fin n × Finset (Fin n)) := I_L ×ˢ (I_R ×ˢ R.powersetCard (d - 2))
  let F : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun S ↦ #(I_L ∩ S) = 1 ∧ #(I_R ∩ S) = 1)
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun S ↦ sparseBinaryVec S ∈
      {v : Fin n → ℝ | #(I_L.filter (fun i ↦ v i ≠ 0)) = 1 ∧
        #(I_R.filter (fun i ↦ v i ≠ 0)) = 1}) = F := by
    ext S; simp only [F, Finset.mem_filter, Set.mem_ofPred_eq, sparseBinaryVec_ne_zero_iff]
    exact and_congr_right fun _ ↦ by
      rw [show I_L.filter (fun i ↦ i ∈ S) = I_L ∩ S by ext; simp,
        show I_R.filter (fun i ↦ i ∈ S) = I_R ∩ S by ext; simp]
  have hint_aux {A B : Finset (Fin n)} (hAB : Disjoint A B) {a b : Fin n} {T : Finset (Fin n)}
      (ha : a ∈ A) (hb : b ∈ B) (hTR : T ⊆ Finset.univ \ (A ∪ B)) :
      A ∩ insert a (insert b T) = {a} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxA, h⟩ ↦ ?_, by rintro rfl; exact ⟨ha, Or.inl rfl⟩⟩
    rcases h with rfl | rfl | hxT
    · rfl
    · exact (Finset.disjoint_right.mp hAB hb hxA).elim
    · exact ((Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union_left _ hxA)).elim
  have hintR (a b : Fin n) (T : Finset (Fin n)) (ha : a ∈ I_L) (hb : b ∈ I_R) (hTR : T ⊆ R) :
      I_R ∩ insert a (insert b T) = {b} := by
    rw [Finset.insert_comm]
    exact hint_aux hdisj.symm hb ha (by simpa [R, Finset.union_comm] using hTR)
  have hbij : #G = #F := by
    refine Finset.card_bij (fun p _ ↦ insert p.1 (insert p.2.1 p.2.2)) ?_ ?_ ?_
    · rintro ⟨a, b, T⟩ hp
      rcases Finset.mem_product.mp hp with ⟨haL, hp2⟩
      rcases Finset.mem_product.mp hp2 with ⟨hbR, hTp⟩
      rcases Finset.mem_powersetCard.mp hTp with ⟨hTR, hTc⟩
      have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj haL (h ▸ hbR)
      have haT : a ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTR h)).2 (Finset.mem_union_left _ haL)
      have hbT : b ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTR h)).2 (Finset.mem_union_right _ hbR)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        by rw [hint_aux hdisj haL hbR hTR, Finset.card_singleton],
        by rw [hintR a b T haL hbR hTR, Finset.card_singleton]⟩
      rw [Finset.card_insert_of_notMem (by simp [hab, haT]),
        Finset.card_insert_of_notMem hbT, hTc]; omega
    · rintro ⟨a₁, b₁, T₁⟩ hp₁ ⟨a₂, b₂, T₂⟩ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hp₁'⟩
      rcases Finset.mem_product.mp hp₁' with ⟨hb₁, hT₁p⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hp₂'⟩
      rcases Finset.mem_product.mp hp₂' with ⟨hb₂, hT₂p⟩
      have hT₁R := (Finset.mem_powersetCard.mp hT₁p).1
      have hT₂R := (Finset.mem_powersetCard.mp hT₂p).1
      have hsdiff (a b : Fin n) (T : Finset (Fin n)) (ha : a ∈ I_L) (hb : b ∈ I_R) (hTR : T ⊆ R) :
          (insert a (insert b T)) \ (I_L ∪ I_R) = T := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
        refine ⟨fun ⟨h, hnot⟩ ↦ ?_, fun hxT ↦ ⟨Or.inr (Or.inr hxT),
          fun hu ↦ (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union.mpr hu)⟩⟩
        rcases h with rfl | rfl | hxT
        · exact (hnot (Or.inl ha)).elim
        · exact (hnot (Or.inr hb)).elim
        · exact hxT
      have ha_eq : a₁ = a₂ := Finset.singleton_inj.mp <| by
        rw [← hint_aux hdisj ha₁ hb₁ hT₁R, heq, hint_aux hdisj ha₂ hb₂ hT₂R]
      have hb_eq : b₁ = b₂ := Finset.singleton_inj.mp <| by
        rw [← hintR a₁ b₁ T₁ ha₁ hb₁ hT₁R, heq, hintR a₂ b₂ T₂ ha₂ hb₂ hT₂R]
      have hT_eq : T₁ = T₂ := by
        rw [← hsdiff a₁ b₁ T₁ ha₁ hb₁ hT₁R, heq, hsdiff a₂ b₂ T₂ ha₂ hb₂ hT₂R]
      ext <;> simp [ha_eq, hb_eq, hT_eq]
    · intro S hSF
      rcases Finset.mem_filter.mp hSF with ⟨hSp, hLS1, hRS1⟩
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hLS1
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hRS1
      rcases Finset.mem_inter.mp (ha_eq ▸ Finset.mem_singleton_self a) with ⟨haL, haS⟩
      rcases Finset.mem_inter.mp (hb_eq ▸ Finset.mem_singleton_self b) with ⟨hbR, hbS⟩
      let T : Finset (Fin n) := S \ (I_L ∪ I_R)
      have hins : insert a (insert b T) = S := by
        ext x; simp only [T, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union]
        refine ⟨by rintro (rfl | rfl | ⟨hxS, _⟩) <;> assumption, fun hxS ↦ ?_⟩
        by_cases hxL : x ∈ I_L
        · exact Or.inl (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hxL, hxS⟩))
        · by_cases hxR : x ∈ I_R
          · exact Or.inr <| Or.inl <|
              Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_inter.mpr ⟨hxR, hxS⟩)
          · exact Or.inr (Or.inr ⟨hxS, not_or.mpr ⟨hxL, hxR⟩⟩)
      have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj haL (h ▸ hbR)
      have haT : a ∉ T := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ haL)
      have hbT : b ∉ T := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hbR)
      have hTc : #T = d - 2 := by
        have h1 : #(insert a (insert b T)) = #T + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, haT]), Finset.card_insert_of_notMem hbT]
        rw [hins, (Finset.mem_powersetCard.mp hSp).2] at h1; omega
      exact ⟨⟨a, b, T⟩, Finset.mem_product.mpr ⟨haL, Finset.mem_product.mpr ⟨hbR,
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S)
          Finset.Subset.rfl, hTc⟩⟩⟩, hins⟩
  rw [hfilt, ← hbij, show #G = #I_L * #I_R * (n - (#I_L + #I_R)).choose (d - 2) by
    simp only [G, R, Finset.card_product, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ (I_L ∪ I_R)), Finset.card_univ,
      Fintype.card_fin, Finset.card_union_of_disjoint hdisj, Nat.mul_assoc]]
  push_cast; rfl

end SparseBinaryMoments

/-! ### Section 3: Row-Sum Parity Offline Bound and Rademacher Row-Martingale Bernstein -/

section ParityAndBernstein

private lemma one_le_norm_mulVec_of_odd_row {n T : ℕ} {cols : Fin T → Fin n → ℝ}
    (hbin : ∀ t i, cols t i = 0 ∨ cols t i = 1)
    {i : Fin n} (hodd : Odd #(Finset.univ.filter (fun t : Fin T ↦ cols t i = 1)))
    {σ : Fin T → ℝ} (hσ : IsSignVector σ) :
    1 ≤ ‖(fun r c ↦ cols c r : Matrix (Fin n) (Fin T) ℝ) *ᵥ σ‖ := by
  classical
  let A : Matrix (Fin n) (Fin T) ℝ := fun r c ↦ cols c r
  let H : Finset (Fin T) := Finset.univ.filter (fun t : Fin T ↦ cols t i = 1)
  let Hpos : Finset (Fin T) := H.filter (fun t ↦ σ t = 1)
  let Hneg : Finset (Fin T) := H.filter (fun t ↦ ¬ σ t = 1)
  have hpart : #Hpos + #Hneg = #H := Finset.card_filter_add_card_filter_not _
  have hval : (A *ᵥ σ) i = (#Hpos : ℝ) - (#Hneg : ℝ) := by
    have hsum_eq : (A *ᵥ σ) i = ∑ t : Fin T, (if cols t i = 1 then σ t else 0) := by
      simp only [Matrix.mulVec, dotProduct, A]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rcases hbin t i with h0 | h1'
      · simp [h0]
      · simp [h1']
    rw [hsum_eq, ← Finset.sum_filter]
    change ∑ t ∈ H, σ t = (#Hpos : ℝ) - (#Hneg : ℝ)
    rw [← Finset.sum_filter_add_sum_filter_not H (fun t ↦ σ t = 1)]
    have hp : ∑ t ∈ Hpos, σ t = (#Hpos : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ (Finset.mem_filter.mp ht).2]
      simp [Hpos]
    have hn : ∑ t ∈ Hneg, σ t = -(#Hneg : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℝ)) fun t ht ↦ ?_]; · simp [Hneg]
      rcases isSignVector_iff.mp hσ t with hpos | hneg
      · exact ((Finset.mem_filter.mp ht).2 hpos).elim
      · exact hneg
    rw [hp, hn, sub_eq_add_neg]
  have hne : (#Hpos : ℤ) - (#Hneg : ℤ) ≠ 0 := by
    intro heq; have : (#Hpos : ℕ) = #Hneg := Int.ofNat.inj (sub_eq_zero.mp heq)
    rcases hodd with ⟨k, hk⟩; change #H = 2 * k + 1 at hk; omega
  have habs_real : (1 : ℝ) ≤ |(A *ᵥ σ) i| := by rw [hval]; exact_mod_cast Int.one_le_abs hne
  exact habs_real.trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ σ) i)

private lemma even_row_sum_prob_le {n m d : ℕ} (hdn : d ≤ n) :
    (Measure.pi (fun _ : Fin (m + 1) ↦ uniformSparseBinaryMeasure n d)).real
      {cols | ∀ i : Fin n, Even #(Finset.univ.filter (fun t : Fin (m + 1) ↦ cols t i = 1))} ≤
      1 / (n.choose d : ℝ) ∧
    MeasurableSet
      {cols : Fin (m + 1) → Fin n → ℝ |
        ∀ i : Fin n, Even #(Finset.univ.filter (fun t : Fin (m + 1) ↦ cols t i = 1))} := by
  classical
  let μv := uniformSparseBinaryMeasure n d
  let P := Measure.pi (fun _ : Fin (m + 1) ↦ μv)
  let Bad : Set (Fin (m + 1) → Fin n → ℝ) :=
    {cols | ∀ i : Fin n, Even #(Finset.univ.filter (fun t : Fin (m + 1) ↦ cols t i = 1))}
  have hBad_meas : MeasurableSet Bad := by
    rw [show Bad = ⋂ i : Fin n, (fun cols : Fin (m + 1) → Fin n → ℝ ↦
        ∑ t : Fin (m + 1), if cols t i = 1 then (1 : ℕ) else 0) ⁻¹' {k : ℕ | Even k} by
      ext cols; simp only [Bad, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      exact forall_congr' fun i ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]]
    exact MeasurableSet.iInter fun i ↦ (Finset.measurable_sum Finset.univ fun t _ ↦
      Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage
        ((measurable_pi_apply i).comp (measurable_pi_apply t)))
        measurable_const measurable_const) trivial
  refine ⟨?_, hBad_meas⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Fin n → ℝ) 0
  let P_rest := Measure.pi (fun _ : Fin m ↦ μv)
  have hmp : MeasurePreserving e P (μv.prod P_rest) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μv) 0
  rw [measureReal_def, show P Bad = (μv.prod P_rest) (e.symm ⁻¹' Bad) by
    rw [← hmp.map_eq, MeasurableEquiv.map_apply]; congr 1; ext x; simp [e],
    Measure.prod_apply_symm (e.symm.measurable hBad_meas)]
  have hfib : ∀ rest : Fin m → Fin n → ℝ,
      μv ((fun v ↦ (v, rest)) ⁻¹' (e.symm ⁻¹' Bad)) ≤ (n.choose d : ℝ≥0∞)⁻¹ := fun rest ↦ by
    let U : Finset (Fin n) := Finset.univ.filter
      (fun i : Fin n ↦ Odd #(Finset.univ.filter (fun j : Fin m ↦ rest j i = 1)))
    rw [show μv = uniformSparseBinaryMeasure n d from rfl, uniformSparseBinaryMeasure_of_le hdn]
    simp only [_root_.smul_apply, _root_.sum_apply, Measure.dirac_apply, smul_eq_mul]
    have hsub_single : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ((fun v ↦ (v, rest)) ⁻¹' (e.symm ⁻¹' Bad)).indicator (1 : (Fin n → ℝ) → ℝ≥0∞)
          (sparseBinaryVec S)) ≤ 1 := by
      refine (Finset.sum_le_sum (g := fun S ↦ if S = U then (1 : ℝ≥0∞) else 0) fun S _ ↦ ?_).trans
        (by rw [Finset.sum_ite_eq']; split_ifs <;> simp)
      by_cases hmem : sparseBinaryVec S ∈ (fun v ↦ (v, rest)) ⁻¹' (e.symm ⁻¹' Bad)
      · have hSU : S = U := by
          ext i; have hi_even : Even #(Finset.univ.filter (fun t : Fin (m + 1) ↦
              (e.symm (sparseBinaryVec S, rest)) t i = 1)) := hmem i
          have hcons : e.symm (sparseBinaryVec S, rest) =
              Fin.cons (α := fun _ ↦ Fin n → ℝ) (sparseBinaryVec S) rest := by
            ext t j; cases t using Fin.cases <;> simp [e]
          rw [hcons, show #(Finset.univ.filter (fun t : Fin (m + 1) ↦
              (Fin.cons (α := fun _ ↦ Fin n → ℝ) (sparseBinaryVec S) rest) t i = 1)) =
              (if i ∈ S then 1 else 0) + #(Finset.univ.filter (fun j : Fin m ↦ rest j i = 1)) by
            simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
              sparseBinaryVec_eq_one_iff]] at hi_even
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hiS : i ∈ S
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hiS).elim, Nat.add_comm,
              Nat.even_add_one, Nat.not_even_iff_odd] at hi_even
            exact iff_of_true hiS hi_even
          · rw [ite_eq_right_iff.mpr fun h ↦ (hiS h).elim, zero_add,
              ← Nat.not_odd_iff_even] at hi_even
            exact iff_of_false hiS hi_even
        rw [Set.indicator_of_mem hmem, Pi.one_apply, hSU]; simp
      · rw [Set.indicator_of_notMem hmem]; exact bot_le
    exact (mul_le_mul_of_nonneg_left hsub_single bot_le).trans_eq (mul_one _)
  have hlint : ∫⁻ rest, μv ((fun v ↦ (v, rest)) ⁻¹' (e.symm ⁻¹' Bad)) ∂P_rest ≤
      (n.choose d : ℝ≥0∞)⁻¹ := (lintegral_mono hfib).trans_eq (by simp [measure_univ])
  have htop : (n.choose d : ℝ≥0∞)⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.choose_pos hdn).ne')
  exact (ENNReal.toReal_mono htop hlint).trans_eq
    (by rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div])

/-- **Offline row-sum parity lower bound**: for $1 \le T$ and $1 \le d \le n$, a random matrix
$A$ drawn from `PaperLib.Discrepancy.sparseBinaryMatrixMeasure n T d` satisfies
$\min_{\sigma \in \{-1, 1\}^T} \|A \sigma\|_\infty \ge 1$ with probability at least
$1 - 1 / \binom{n}{d}$. -/
theorem sparseBinaryMatrixMeasure_real_forall_sign_norm_ge_one {n T d : ℕ}
    (hT : 1 ≤ T) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    1 - 1 / (n.choose d : ℝ) ≤
      (sparseBinaryMatrixMeasure n T d).real
        {A | ∀ σ : Fin T → ℝ, IsSignVector σ → 1 ≤ ‖A *ᵥ σ‖} := by
  classical
  let μv : Measure (Fin n → ℝ) := uniformSparseBinaryMeasure n d
  let P : Measure (Fin T → Fin n → ℝ) := Measure.pi (fun _ : Fin T ↦ μv)
  have hmap_eq : (sparseBinaryMatrixMeasure n T d).real
      {A | ∀ σ : Fin T → ℝ, IsSignVector σ → 1 ≤ ‖A *ᵥ σ‖} =
      P.real ((colsToMatrixMeasurableEquiv n T) ⁻¹'
        {A | ∀ σ : Fin T → ℝ, IsSignVector σ → 1 ≤ ‖A *ᵥ σ‖}) := by
    rw [measureReal_def, measureReal_def, sparseBinaryMatrixMeasure_def]
    change ((P.map (colsToMatrixMeasurableEquiv n T)) _).toReal = _
    rw [MeasurableEquiv.map_apply]
  rw [hmap_eq]
  have hsupp_ae : ∀ᵐ cols ∂P, ∀ t : Fin T,
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, cols t = sparseBinaryVec S :=
    ae_all_iff.mpr fun t ↦ (measurePreserving_eval (fun _ : Fin T ↦ μv) t).quasiMeasurePreserving.ae
      (ae_uniformSparseBinaryMeasure_mem_powersetCard hdn)
  rcases eq_or_lt_of_le hT with rfl | hT2
  · let E1 := (colsToMatrixMeasurableEquiv n 1) ⁻¹'
      {A | ∀ σ : Fin 1 → ℝ, IsSignVector σ → 1 ≤ ‖A *ᵥ σ‖}
    have hae_good : ∀ᵐ cols ∂P, cols ∈ E1 := by
      filter_upwards [hsupp_ae] with cols hcols σ hσ
      obtain ⟨S, hSp, hS0⟩ := hcols 0
      obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hSp).2]; exact hd1)
      have hbin : ∀ t j, cols t j = 0 ∨ cols t j = 1 := fun t j ↦ by
        obtain ⟨S', _, hSt⟩ := hcols t; rw [hSt]; exact sparseBinaryVec_eq_zero_or_one S' j
      have hfilt1 : (Finset.univ.filter (fun t : Fin 1 ↦ cols t i = 1)) = {0} := by
        ext t; fin_cases t; simp [hS0, sparseBinaryVec_eq_one_iff, hiS]
      exact one_le_norm_mulVec_of_odd_row hbin (i := i) (by rw [hfilt1]; exact odd_one) hσ
    have h0 : P E1ᶜ = 0 := ae_iff.mp hae_good
    have h1_le : (1 : ℝ) ≤ P.real E1 := by
      have hu : (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      rw [hu, ← Set.union_compl_self E1]
      exact (measureReal_union_le E1 E1ᶜ).trans
        (by rw [measureReal_def (s := E1ᶜ), h0, ENNReal.toReal_zero, add_zero])
    linarith [show (0 : ℝ) ≤ 1 / (n.choose d : ℝ) by positivity]
  · obtain ⟨m, rfl⟩ : ∃ m, T = m + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
    rcases even_row_sum_prob_le (m := m) hdn with ⟨hBad_le, hBad_meas⟩
    let Bad : Set (Fin (m + 1) → Fin n → ℝ) :=
      {cols | ∀ i : Fin n, Even #(Finset.univ.filter (fun t : Fin (m + 1) ↦ cols t i = 1))}
    let Supp : Set (Fin (m + 1) → Fin n → ℝ) := {cols | ∀ t : Fin (m + 1),
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d, cols t = sparseBinaryVec S}
    have hsub : Supp \ Bad ⊆ (colsToMatrixMeasurableEquiv n (m + 1)) ⁻¹'
        {A | ∀ σ : Fin (m + 1) → ℝ, IsSignVector σ → 1 ≤ ‖A *ᵥ σ‖} := by
      rintro cols ⟨hcols, hnotBad⟩ σ hσ
      simp only [Bad, Set.mem_ofPred_eq, not_forall, Nat.not_even_iff_odd] at hnotBad
      obtain ⟨i, hodd⟩ := hnotBad
      exact one_le_norm_mulVec_of_odd_row (fun t j ↦ by
        obtain ⟨S', _, hSt⟩ := hcols t; rw [hSt]; exact sparseBinaryVec_eq_zero_or_one S' j) hodd hσ
    have h0 : P Suppᶜ = 0 := ae_iff.mp hsupp_ae
    have hBad_compl_le : P.real Badᶜ ≤ P.real (Supp \ Bad) := by
      have h1 : Badᶜ ⊆ (Supp \ Bad) ∪ Suppᶜ := fun x hx ↦
        if hxS : x ∈ Supp then Or.inl ⟨hxS, hx⟩ else Or.inr hxS
      exact (measureReal_mono h1).trans ((measureReal_union_le _ _).trans
        (by rw [measureReal_def (s := Suppᶜ), h0, ENNReal.toReal_zero, add_zero]))
    have hmono : P.real (Supp \ Bad) ≤ P.real ((colsToMatrixMeasurableEquiv n (m + 1)) ⁻¹'
        {A | ∀ σ : Fin (m + 1) → ℝ, IsSignVector σ → 1 ≤ ‖A *ᵥ σ‖}) := measureReal_mono hsub
    linarith [probReal_compl_eq_one_sub (μ := P) hBad_meas]

private lemma row_rademacher_step_props {n T d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) (i : Fin n) :
    let Q := (sparseBinaryMatrixMeasure n T d).prod (rademacherPiFin T)
    let X : Fin T → Matrix (Fin n) (Fin T) ℝ × (Fin T → ℝ) → ℝ := fun j ω ↦ ω.1 i j * ω.2 j
    (∀ j, Measurable (X j)) ∧ iIndepFun X Q ∧ (∀ j, ∀ᵐ ω ∂Q, |X j ω| ≤ 1) ∧
    (∀ j, ∫ ω, X j ω ∂Q = 0) ∧ (∀ j, ∫ ω, (X j ω) ^ 2 ∂Q = (d : ℝ) / (n : ℝ)) := by
  classical
  let Ω := Matrix (Fin n) (Fin T) ℝ × (Fin T → ℝ)
  let Q : Measure Ω := (sparseBinaryMatrixMeasure n T d).prod (rademacherPiFin T)
  let μv := uniformSparseBinaryMeasure n d
  let ν := μv.prod TauCeti.Probability.rademacherMeasure
  let X : Fin T → Ω → ℝ := fun j ω ↦ ω.1 i j * ω.2 j
  have hX_meas : ∀ j : Fin T, Measurable (X j) := fun j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)
  have hmp_pair : MeasurePreserving
      (fun ω : Ω ↦ fun j : Fin T ↦ (ω.1.col j, ω.2 j)) Q (Measure.pi fun _ : Fin T ↦ ν) := by
    have h1 := (measurePreserving_cols_sparseBinaryMatrixMeasure n T d).prod
      (MeasurePreserving.id (rademacherPiFin T))
    have h2 : MeasurePreserving
        (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → ℝ) ℝ (Fin T)).symm
        ((Measure.pi fun _ : Fin T ↦ μv).prod (rademacherPiFin T))
        (Measure.pi fun _ : Fin T ↦ ν) := by
      change MeasurePreserving _ ((Measure.pi fun _ : Fin T ↦ μv).prod (rademacherPi (Fin T))) _
      rw [rademacherPi_def]
      exact (measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) ℝ (Fin T)
        (fun _ ↦ μv) (fun _ ↦ TauCeti.Probability.rademacherMeasure)).symm _
    exact h2.comp h1
  have hmp_step : ∀ j : Fin T, MeasurePreserving (fun ω : Ω ↦ (ω.1.col j, ω.2 j)) Q ν := fun j ↦
    (measurePreserving_eval (fun _ : Fin T ↦ ν) j).comp hmp_pair
  have hindep_X : iIndepFun X Q := by
    have hindep_pair : iIndepFun (fun (j : Fin T) (ω : Ω) ↦ (ω.1.col j, ω.2 j)) Q := by
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmp_step j).measurable.aemeasurable),
        hmp_pair.map_eq]
      congr 1; funext j; exact (hmp_step j).map_eq.symm
    exact hindep_pair.comp (fun _ ↦ fun p : (Fin n → ℝ) × ℝ ↦ p.1 i * p.2)
      (fun _ ↦ (((measurable_pi_apply i).comp measurable_fst).mul measurable_snd))
  have hX_ae_abs : ∀ j : Fin T, ∀ᵐ ω ∂Q, |X j ω| ≤ 1 := fun j ↦ by
    have hq_fst : QuasiMeasurePreserving Prod.fst Q (sparseBinaryMatrixMeasure n T d) :=
      Measure.quasiMeasurePreserving_fst
    have hq_snd : QuasiMeasurePreserving Prod.snd Q (rademacherPiFin T) :=
      Measure.quasiMeasurePreserving_snd
    have hv : ∀ᵐ ω : Ω ∂Q, ‖ω.1.col j‖ ≤ 1 :=
      ((measurePreserving_col_sparseBinaryMatrixMeasure (n := n) (d := d)
        j).quasiMeasurePreserving.comp hq_fst).ae (ae_uniformSparseBinaryMeasure_norm_le_one n d)
    have hr_one : ∀ᵐ x : ℝ ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 := by
      rw [ae_iff, show {r : ℝ | ¬ (r = 1 ∨ r = -1)} = ({1, -1}ᶜ : Set ℝ) by ext r; simp,
        TauCeti.Probability.rademacherMeasure_eq]; simp
    have hr : ∀ᵐ ω : Ω ∂Q, ω.2 j = 1 ∨ ω.2 j = -1 :=
      ((measurePreserving_eval_rademacherPi j).quasiMeasurePreserving.comp hq_snd).ae hr_one
    filter_upwards [hv, hr] with ω hωv hωr
    have h1 := norm_le_pi_norm (ω.1.col j) i; rw [Real.norm_eq_abs] at h1
    have hpi : |ω.1 i j| ≤ 1 := h1.trans hωv
    rcases hωr with hpos | hneg
    · simp [X, hpos, hpi]
    · simp [X, hneg, hpi]
  have hint_step (f : (Fin n → ℝ) × ℝ → ℝ) (hf : StronglyMeasurable f) (j : Fin T)
      (hfQ : Integrable (fun ω : Ω ↦ f (ω.1.col j, ω.2 j)) Q) :
      ∫ ω, f (ω.1.col j, ω.2 j) ∂Q =
        ∫ v, ∫ r, f (v, r) ∂TauCeti.Probability.rademacherMeasure ∂μv := by
    have hpull : ∫ y, f y ∂Measure.map (fun ω : Ω ↦ (ω.1.col j, ω.2 j)) Q =
        ∫ ω, f (ω.1.col j, ω.2 j) ∂Q :=
      integral_map (hmp_step j).measurable.aemeasurable
        (by rw [(hmp_step j).map_eq]; exact hf.aestronglyMeasurable)
    have hint_ν : Integrable f ν := by
      rw [← (hmp_step j).map_eq]
      exact (integrable_map_measure (by rw [(hmp_step j).map_eq]; exact hf.aestronglyMeasurable)
        (hmp_step j).measurable.aemeasurable).mpr hfQ
    rw [← hpull, (hmp_step j).map_eq,
      show ν = μv.prod TauCeti.Probability.rademacherMeasure from rfl, integral_prod _ hint_ν]
  have hX_mean : ∀ j : Fin T, ∫ ω, X j ω ∂Q = 0 := fun j ↦ by
    change ∫ ω, (fun p : (Fin n → ℝ) × ℝ ↦ p.1 i * p.2) (ω.1.col j, ω.2 j) ∂Q = 0
    rw [hint_step (fun p ↦ p.1 i * p.2)
      (((measurable_pi_apply i).comp measurable_fst).mul measurable_snd).stronglyMeasurable j
      (Integrable.of_bound (hX_meas j).aestronglyMeasurable 1
        ((hX_ae_abs j).mono fun ω hω ↦ by dsimp only; rwa [Real.norm_eq_abs]))]
    have hinner : ∀ v : Fin n → ℝ,
        ∫ r : ℝ, v i * r ∂TauCeti.Probability.rademacherMeasure = 0 := fun v ↦ by
      rw [integral_const_mul, TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]
    simp_rw [hinner, integral_zero]
  have hX_sq_mean : ∀ j : Fin T, ∫ ω, (X j ω) ^ 2 ∂Q = (d : ℝ) / (n : ℝ) := fun j ↦ by
    change ∫ ω, (fun p : (Fin n → ℝ) × ℝ ↦ (p.1 i * p.2) ^ 2) (ω.1.col j, ω.2 j) ∂Q =
      (d : ℝ) / (n : ℝ)
    rw [hint_step (fun p ↦ (p.1 i * p.2) ^ 2)
      ((((measurable_pi_apply i).comp measurable_fst).mul
        measurable_snd).pow_const 2).stronglyMeasurable j
      (Integrable.of_bound ((hX_meas j).pow_const 2).aestronglyMeasurable 1
        ((hX_ae_abs j).mono fun ω hω ↦ by
          dsimp only [X] at hω ⊢
          rw [Matrix.col_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          nlinarith [abs_nonneg (ω.1 i j * ω.2 j)]))]
    dsimp only
    simp_rw [mul_pow, integral_const_mul, TauCeti.Probability.integral_pow_rademacherMeasure 2]
    simp only [Nat.even_iff, ↓reduceIte, mul_one]
    rw [show μv = uniformSparseBinaryMeasure n d from rfl, integral_uniformSparseBinaryMeasure hdn,
      smul_eq_mul, inv_mul_eq_div, ← uniformSparseBinaryMeasure_real_coord_eq_one hdn hn i,
      uniformSparseBinaryMeasure_real_eq hdn]
    congr 1
    rw [Finset.sum_congr rfl fun S _ ↦ (by rw [sq_sparseBinaryVec, sparseBinaryVec_apply] :
      (sparseBinaryVec S i) ^ 2 = if i ∈ S then (1 : ℝ) else 0)]
    simp [sparseBinaryVec_eq_one_iff]
  exact ⟨hX_meas, hindep_X, hX_ae_abs, hX_mean, hX_sq_mean⟩

/-- **Rademacher row-martingale maximal Bernstein inequality**: for $1 \le n$, $1 \le T$,
$1 \le d \le n$, row $i \in \mathrm{Fin}\,n$, and threshold $y \ge 0$, under the joint product law
$Q = \mathrm{sparseBinaryMatrixMeasure}(n, T, d) \otimes \mathrm{rademacherPiFin}(T)$,
$$Q\left(\exists k \le T,\ \left|\sum_{j < k} A_{i, j} \varepsilon_j\right| > y\right)
  \le 2 \exp\!\left(-\frac{y^2}{2(T d / n + y / 3)}\right).$$ -/
theorem sparseBinaryMatrix_rademacher_maximal_bernstein {n T d : ℕ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hd1 : 1 ≤ d) (hdn : d ≤ n) (i : Fin n) {y : ℝ} (hy : 0 ≤ y) :
    ((sparseBinaryMatrixMeasure n T d).prod (rademacherPiFin T)).real
        {ω | ∃ k ≤ T,
          y < |∑ j ∈ (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k),
            ω.1 i j * ω.2 j|} ≤
      2 * Real.exp (-y ^ 2 / (2 * ((T : ℝ) * (d : ℝ) / (n : ℝ) + y / 3))) := by
  let Ω := Matrix (Fin n) (Fin T) ℝ × (Fin T → ℝ)
  let Q : Measure Ω := (sparseBinaryMatrixMeasure n T d).prod (rademacherPiFin T)
  let X : Fin T → Ω → ℝ := fun j ω ↦ ω.1 i j * ω.2 j
  rcases row_rademacher_step_props (T := T) hn hdn i with
    ⟨hX_meas, hindep_X, hX_ae_abs, hX_mean, hX_sq_mean⟩
  have hX_int : ∀ j : Fin T, Integrable (X j) Q := fun j ↦
    Integrable.of_bound (hX_meas j).aestronglyMeasurable 1
      ((hX_ae_abs j).mono fun ω hω ↦ by rwa [Real.norm_eq_abs])
  let mX : Fin T → MeasurableSpace Ω := fun j ↦ MeasurableSpace.comap (X j) inferInstance
  have hmX_le : ∀ j : Fin T, mX j ≤ (inferInstance : MeasurableSpace Ω) :=
    fun j ↦ (hX_meas j).comap_le
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k ↦ ⨆ j ∈ {j : Fin T | j.1 < k}, mX j,
      fun k₁ k₂ hk ↦ biSup_mono fun j hj ↦ lt_of_lt_of_le hj hk,
      fun k ↦ iSup₂_le fun j _ ↦ hmX_le j⟩
  let M : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j ∈ (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k), X j ω
  have hM_sm : StronglyAdapted ℱ M := fun k ↦ by
    have hsum_sm : ∀ (s : Finset (Fin T)), (∀ j ∈ s, StronglyMeasurable[ℱ k] (X j)) →
        StronglyMeasurable[ℱ k] (fun ω : Ω ↦ ∑ j ∈ s, X j ω) := fun s hs ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using stronglyMeasurable_const
      | cons a t ha ih =>
        rw [show (fun ω : Ω ↦ ∑ j ∈ Finset.cons a t ha, X j ω) =
          (X a + fun ω ↦ ∑ j ∈ t, X j ω) by ext ω; simp [Finset.sum_insert ha]]
        exact (hs a (Finset.mem_cons_self a t)).add
          (ih fun j hj ↦ hs j (Finset.mem_cons.mpr (Or.inr hj)))
    exact hsum_sm _ fun j hj ↦
      ((comap_measurable (X j)).mono (le_biSup mX (Finset.mem_filter.mp hj).2)
        le_rfl).stronglyMeasurable
  have hM_int : ∀ k : ℕ, Integrable (M k) Q := fun k ↦
    integrable_finsetSum _ fun j _ ↦ hX_int j
  have hM_step : ∀ k (hk : k < T) (ω : Ω), M (k + 1) ω - M k ω = X ⟨k, hk⟩ ω := fun k hk ω ↦ by
    have hfilt_succ : (Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k + 1) =
        insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin T)).filter (fun j ↦ j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    dsimp only [M]; rw [hfilt_succ, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hindep_step : ∀ k (hk : k < T), Indep (mX ⟨k, hk⟩) (ℱ k) Q := fun k hk ↦ by
    have h := indep_iSup_of_disjoint hmX_le hindep_X
      (S := ({⟨k, hk⟩} : Set (Fin T))) (T := {j : Fin T | j.1 < k})
      (Set.disjoint_singleton_left.mpr (by simp))
    rwa [_root_.iSup_singleton] at h
  have hM : Martingale M ℱ Q := by
    refine martingale_nat hM_sm hM_int fun k ↦ ?_
    by_cases hk : k < T
    · have hdecomp : M (k + 1) = M k + X ⟨k, hk⟩ := by
        ext ω; simp only [Pi.add_apply]; linarith [hM_step k hk ω]
      have hMk_ce := condExp_of_stronglyMeasurable (ℱ.le k) (hM_sm k) (hM_int k)
      have hX_ce : Q[X ⟨k, hk⟩ | ℱ k] =ᵐ[Q] fun _ ↦ 0 :=
        (condExp_indep_eq (hmX_le ⟨k, hk⟩) (ℱ.le k)
          (comap_measurable (X ⟨k, hk⟩)).stronglyMeasurable (hindep_step k hk)).trans
          (by rw [hX_mean ⟨k, hk⟩])
      filter_upwards [condExp_add (hM_int k) (hX_int ⟨k, hk⟩) (ℱ k), hX_ce] with ω hadd h0
      rw [hdecomp]
      have h1 : Q[M k + X ⟨k, hk⟩ | ℱ k] ω = (Q[M k | ℱ k] + Q[X ⟨k, hk⟩ | ℱ k]) ω := hadd
      rw [h1, Pi.add_apply, hMk_ce, h0, add_zero]
    · rw [show M (k + 1) = M k by
        ext ω; dsimp only [M]; congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega]
      exact (condExp_of_stronglyMeasurable (ℱ.le k) (hM_sm k) (hM_int k)).eventuallyEq.symm
  have hV_pos : 0 < (T : ℝ) * (d : ℝ) / (n : ℝ) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hd1)) (Nat.cast_pos.mpr hn)
  have hbern := hM.measureReal_exists_le_abs_sub_zero_gt_le_bernstein
    (v := fun _ _ ↦ (d : ℝ) / (n : ℝ))
    (J := 1) (V := (T : ℝ) * (d : ℝ) / (n : ℝ)) (e := y) (R := T)
    zero_le_one hV_pos hy
    (fun k hk ↦ (hX_ae_abs ⟨k, hk⟩).mono fun ω hω ↦ by rwa [hM_step k hk ω])
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ by positivity)
    (fun k hk ↦ by
      rw [show (fun ω' : Ω ↦ (M (k + 1) ω' - M k ω') ^ 2) = fun ω' ↦ (X ⟨k, hk⟩ ω') ^ 2 by
        ext ω'; rw [hM_step k hk ω']]
      filter_upwards [condExp_indep_eq (hmX_le ⟨k, hk⟩) (ℱ.le k)
        (((comap_measurable (X ⟨k, hk⟩)).pow_const 2).stronglyMeasurable)
        (hindep_step k hk)] with ω hω
      rw [hω, hX_sq_mean ⟨k, hk⟩])
    (.of_forall fun _ ↦ by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc])
  have hM0 : ∀ ω : Ω, M 0 ω = 0 := fun _ ↦ by simp [M]
  simpa only [Q, M, X, hM0, sub_zero, one_mul] using hbern

/-- Concrete `[Nontrivial]` benchmark instantiation of the sparse binary moment identities,
offline row-sum parity lower bound, and Rademacher row-martingale maximal Bernstein inequality on
$(n, T, d) = (4, 4, 2)$ ($\binom{4}{2} = 6$). -/
theorem sparseBinary_benchmark_four_four_two :
    Nontrivial (Matrix (Fin 4) (Fin 4) ℝ) ∧
    (uniformSparseBinaryMeasure 4 2).real {v | v 0 = 1} = 1 / 2 ∧
    (uniformSparseBinaryMeasure 4 2).real {v | v 0 = 1 ∧ v 1 = 1} = 1 / 6 ∧
    (uniformSparseBinaryMeasure 4 2).real {v | v 0 = 0 ∧ v 1 = 0} = 1 / 6 ∧
    (uniformSparseBinaryMeasure 4 2).real
        {v | #(Finset.filter (fun i ↦ v i ≠ 0) ({0, 1} : Finset (Fin 4))) = 1 ∧
          #(Finset.filter (fun i ↦ v i ≠ 0) ({2, 3} : Finset (Fin 4))) = 1} = 2 / 3 ∧
    5 / 6 ≤ (sparseBinaryMatrixMeasure 4 4 2).real
        {A | ∀ σ : Fin 4 → ℝ, IsSignVector σ → 1 ≤ ‖A *ᵥ σ‖} ∧
    ((sparseBinaryMatrixMeasure 4 4 2).prod (rademacherPiFin 4)).real
        {ω | ∃ k ≤ 4,
          3 < |∑ j ∈ (Finset.univ : Finset (Fin 4)).filter (fun j ↦ j.1 < k),
            ω.1 0 j * ω.2 j|} ≤
      2 * Real.exp (-3 / 2) := by
  have hc : Nat.choose 4 2 = 6 := by decide
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [uniformSparseBinaryMeasure_real_coord_eq_one (by decide) (by decide) 0]; norm_num
  · rw [uniformSparseBinaryMeasure_real_pair_eq_one (by decide) (by decide) (by decide)]; norm_num
  · rw [uniformSparseBinaryMeasure_real_pair_eq_zero (by decide) (by decide) (by decide)]; norm_num
  · rw [uniformSparseBinaryMeasure_real_unique_pair_hit (by decide) (by decide) (by decide)]
    have hc0 : Nat.choose (4 - (2 + 2)) (2 - 2) = 1 := by decide
    have hcL : #({0, 1} : Finset (Fin 4)) = 2 := by decide
    have hcR : #({2, 3} : Finset (Fin 4)) = 2 := by decide
    rw [hcL, hcR, hc0, hc]; norm_num
  · have h := sparseBinaryMatrixMeasure_real_forall_sign_norm_ge_one
      (n := 4) (T := 4) (d := 2) (by decide) (by decide) (by decide)
    rw [hc] at h; norm_num at h ⊢; exact h
  · have h := sparseBinaryMatrix_rademacher_maximal_bernstein
      (n := 4) (T := 4) (d := 2) (by decide) (by decide) (by decide) (by decide) 0
      (y := 3) (by norm_num)
    have hexp : (-(3 : ℝ) ^ 2 / (2 * (((4 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) + 3 / 3))) =
        -3 / 2 := by push_cast; norm_num
    rwa [hexp] at h

end ParityAndBernstein

end PaperLib.Discrepancy
