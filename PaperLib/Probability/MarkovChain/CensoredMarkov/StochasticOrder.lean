module

public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Strong Stochastic Order, Monotone Markov Comparison, and Column Augmentations

This module develops the strong stochastic order $\le_{\mathrm{st}}$ on finite real vectors and
matrices, proves monotone propagation and stationary stochastic comparison for Markov chains and
finite unichains, records concrete $2 \times 2$ counterexamples to the converse implications, and
defines first-column and last-column stochastic augmentations of substochastic truncation blocks:

1. **Strong stochastic order (`PaperLib.ProbabilityTheory.VecStochLe`,
   `PaperLib.ProbabilityTheory.IsStochMonotone`, `PaperLib.ProbabilityTheory.MatrixStochLe`)**:
   upper-tail partial order on $\mathbb{R}^{N + 1}$ with reflexivity, transitivity, antisymmetry
   via tail-sum inversion, Abel summation identity
   (`PaperLib.ProbabilityTheory.sum_mul_eq_tail_sum`), and expectation monotonicity for
   nondecreasing functions (`PaperLib.ProbabilityTheory.sum_mul_le_of_vecStochLe`).
2. **Monotone propagation and stationary comparison**: preservation of $\le_{\mathrm{st}}$ under
   one-step transition (`PaperLib.ProbabilityTheory.vecMul_vecStochLe_vecMul`), $n$-step powers
   (`PaperLib.ProbabilityTheory.vecMul_pow_vecStochLe_vecMul_pow`), Cesàro averages
   (`PaperLib.ProbabilityTheory.cesaro_vecMul_pow_vecStochLe`), limit passage
   (`PaperLib.ProbabilityTheory.vecStochLe_of_tendsto_cesaro`), and unconditional stationary
   distribution ordering for finite unichains
   (`PaperLib.ProbabilityTheory.stationary_vecStochLe_of_isUnichain`).
3. **Converse counterexamples on `Fin 2`**: explicit $2 \times 2$ witnesses showing necessity of
   stochastic monotonicity, matrix comparability, and the unichain property.
4. **Column augmentations**: row deficit (`PaperLib.ProbabilityTheory.rowDeficit`), last-column
   augmentation (`PaperLib.ProbabilityTheory.lastColAugment`), first-column augmentation
   (`PaperLib.ProbabilityTheory.firstColAugment`), row-stochasticity proofs for substochastic
   inputs, and stochastic ordering $\underline{Q}^{\mathcal{A}} \le_{\mathrm{st}}
   \overline{Q}^{\mathcal{A}}$.

## Main declarations

* `PaperLib.ProbabilityTheory.VecStochLe`, `PaperLib.ProbabilityTheory.vecStochLe_def`,
  `PaperLib.ProbabilityTheory.vecStochLe_iff`, `PaperLib.ProbabilityTheory.vecStochLe_refl`,
  `PaperLib.ProbabilityTheory.vecStochLe_trans`,
  `PaperLib.ProbabilityTheory.vecStochLe_antisymm`,
  `PaperLib.ProbabilityTheory.sum_mul_eq_tail_sum`,
  `PaperLib.ProbabilityTheory.sum_mul_eq_tail_sum_of_isProbDist`,
  `PaperLib.ProbabilityTheory.sum_mul_le_of_vecStochLe`.
* `PaperLib.ProbabilityTheory.IsStochMonotone`,
  `PaperLib.ProbabilityTheory.isStochMonotone_def`,
  `PaperLib.ProbabilityTheory.isStochMonotone_iff`,
  `PaperLib.ProbabilityTheory.MatrixStochLe`, `PaperLib.ProbabilityTheory.matrixStochLe_def`,
  `PaperLib.ProbabilityTheory.matrixStochLe_iff`.
* `PaperLib.ProbabilityTheory.vecMul_vecStochLe_vecMul`,
  `PaperLib.ProbabilityTheory.vecMul_pow_vecStochLe_vecMul_pow`,
  `PaperLib.ProbabilityTheory.cesaro_vecMul_pow_vecStochLe`,
  `PaperLib.ProbabilityTheory.vecStochLe_of_tendsto_cesaro`,
  `PaperLib.ProbabilityTheory.stationary_vecStochLe_of_isUnichain`.
* `PaperLib.ProbabilityTheory.exists_isUnichain_matrixStochLe_stationary_not_isStochMonotone`,
  `PaperLib.ProbabilityTheory.exists_isUnichain_isStochMonotone_stationary_not_matrixStochLe`,
  `PaperLib.ProbabilityTheory.exists_one_stationary_not_vecStochLe`.
* `PaperLib.ProbabilityTheory.rowDeficit`, `PaperLib.ProbabilityTheory.lastColAugment`,
  `PaperLib.ProbabilityTheory.firstColAugment`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_lastColAugment`,
  `PaperLib.ProbabilityTheory.isStochasticMatrix_firstColAugment`,
  `PaperLib.ProbabilityTheory.matrixStochLe_firstColAugment_lastColAugment`.

## References

* [Y. Q. Zhao and D. Liu, *The censored Markov chain and the best augmentation*,
  J. Appl. Probab. 33 (1996), 623--629, `doi:10.1017/s0021900200100063`]
* [O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`]
* [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993,
  `doi:10.1007/978-1-4471-3267-7`]
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Strong Stochastic Order on Finite Vectors and Matrices -/

section StochasticOrderDefs

/-- A vector $u \in \mathbb{R}^{N + 1}$ is dominated by $v \in \mathbb{R}^{N + 1}$ in the strong
stochastic order ($u \le_{\mathrm{st}} v$) if every upper tail sum $\sum_{i = k}^{N} u_i$ is at
most $\sum_{i = k}^{N} v_i$. -/
def VecStochLe {N : ℕ} (u v : Fin (N + 1) → ℝ) : Prop :=
  ∀ k : Fin (N + 1),
    (∑ i : Fin (N + 1), if k ≤ i then u i else 0) ≤
      ∑ i : Fin (N + 1), if k ≤ i then v i else 0

/-- Definitional equality for `PaperLib.ProbabilityTheory.VecStochLe`. -/
lemma vecStochLe_def {N : ℕ} (u v : Fin (N + 1) → ℝ) :
    VecStochLe u v =
      (∀ k : Fin (N + 1),
        (∑ i : Fin (N + 1), if k ≤ i then u i else 0) ≤
          ∑ i : Fin (N + 1), if k ≤ i then v i else 0) := by
  rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.VecStochLe`. -/
@[grind =]
lemma vecStochLe_iff {N : ℕ} (u v : Fin (N + 1) → ℝ) :
    VecStochLe u v ↔
      ∀ k : Fin (N + 1),
        (∑ i : Fin (N + 1), if k ≤ i then u i else 0) ≤
          ∑ i : Fin (N + 1), if k ≤ i then v i else 0 := by
  exact Iff.rfl

/-- Coordinatewise upper-tail inequality extracted from
`PaperLib.ProbabilityTheory.VecStochLe`. -/
lemma VecStochLe.le {N : ℕ} {u v : Fin (N + 1) → ℝ} (h : VecStochLe u v) (k : Fin (N + 1)) :
    (∑ i : Fin (N + 1), if k ≤ i then u i else 0) ≤
      ∑ i : Fin (N + 1), if k ≤ i then v i else 0 :=
  h k

/-- Reflexivity of `PaperLib.ProbabilityTheory.VecStochLe`. -/
@[refl]
lemma vecStochLe_refl {N : ℕ} (u : Fin (N + 1) → ℝ) : VecStochLe u u :=
  fun _ ↦ le_rfl

/-- Dot-notation reflexivity of `PaperLib.ProbabilityTheory.VecStochLe`. -/
lemma VecStochLe.refl {N : ℕ} (u : Fin (N + 1) → ℝ) : VecStochLe u u :=
  vecStochLe_refl u

/-- Transitivity of `PaperLib.ProbabilityTheory.VecStochLe`. -/
@[trans]
lemma vecStochLe_trans {N : ℕ} {u v w : Fin (N + 1) → ℝ}
    (huv : VecStochLe u v) (hvw : VecStochLe v w) : VecStochLe u w :=
  fun k ↦ (huv k).trans (hvw k)

/-- Dot-notation transitivity of `PaperLib.ProbabilityTheory.VecStochLe`. -/
lemma VecStochLe.trans {N : ℕ} {u v w : Fin (N + 1) → ℝ}
    (huv : VecStochLe u v) (hvw : VecStochLe v w) : VecStochLe u w :=
  vecStochLe_trans huv hvw

private lemma tailSum_last {N : ℕ} (w : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), if Fin.last N ≤ i then w i else 0) = w (Fin.last N) := by
  have hsing :
      (∑ i : Fin (N + 1), if i = Fin.last N then w i else 0) = w (Fin.last N) := by
    simp
  rw [← hsing]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : Fin.last N ≤ i ↔ i = Fin.last N :=
    ⟨fun h ↦ le_antisymm (Fin.le_last i) h, fun h ↦ h ▸ le_rfl⟩
  simp [hiff]

private lemma tailSum_castSucc {N : ℕ} (w : Fin (N + 1) → ℝ) (m : Fin N) :
    (∑ i : Fin (N + 1), if m.castSucc ≤ i then w i else 0) =
      w m.castSucc + ∑ i : Fin (N + 1), if m.succ ≤ i then w i else 0 := by
  have hsing :
      (∑ i : Fin (N + 1), if i = m.castSucc then w i else 0) = w m.castSucc := by
    simp
  rw [← hsing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases him : i = m.castSucc
  · subst him
    simp [Fin.castSucc_lt_succ.not_ge]
  · have hiff : m.castSucc ≤ i ↔ m.succ ≤ i := by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      have hne : i.val ≠ m.val := fun h ↦ him (Fin.ext h)
      omega
    simp [him, hiff]

/-- Two vectors in $\mathbb{R}^{N + 1}$ with equal upper-tail sums are equal entrywise. -/
theorem eq_of_tailSum_eq {N : ℕ} {u v : Fin (N + 1) → ℝ}
    (htail : ∀ k : Fin (N + 1),
      (∑ i : Fin (N + 1), if k ≤ i then u i else 0) =
        ∑ i : Fin (N + 1), if k ≤ i then v i else 0) :
    u = v := by
  ext k
  induction k using Fin.lastCases with
  | last =>
    rw [← tailSum_last u, ← tailSum_last v]
    exact htail (Fin.last N)
  | cast m =>
    have h1 := htail m.castSucc
    have h2 := htail m.succ
    rw [tailSum_castSucc u m, tailSum_castSucc v m, h2] at h1
    exact add_right_cancel h1

/-- Antisymmetry of `PaperLib.ProbabilityTheory.VecStochLe`. -/
theorem vecStochLe_antisymm {N : ℕ} {u v : Fin (N + 1) → ℝ}
    (huv : VecStochLe u v) (hvu : VecStochLe v u) : u = v :=
  eq_of_tailSum_eq fun k ↦ le_antisymm (huv k) (hvu k)

/-- Dot-notation antisymmetry of `PaperLib.ProbabilityTheory.VecStochLe`. -/
theorem VecStochLe.antisymm {N : ℕ} {u v : Fin (N + 1) → ℝ}
    (huv : VecStochLe u v) (hvu : VecStochLe v u) : u = v :=
  vecStochLe_antisymm huv hvu

/-- **Abel summation identity** expressing $\sum_{i = 0}^{N} w_i f(i)$ in terms of the total sum
and upper-tail sums of $w$. -/
theorem sum_mul_eq_tail_sum {N : ℕ} (w f : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), w i * f i =
      f 0 * (∑ i : Fin (N + 1), w i) +
        ∑ m : Fin N, (f m.succ - f m.castSucc) *
          ∑ i : Fin (N + 1), if m.succ ≤ i then w i else 0 := by
  have htel (i : Fin (N + 1)) :
      f 0 + ∑ m : Fin N, (if m.succ ≤ i then f m.succ - f m.castSucc else 0) = f i := by
    induction i using Fin.induction with
    | zero =>
      simp [Fin.succ_ne_zero]
    | succ j ih =>
      have hsplit :
          (∑ m : Fin N, if m.succ ≤ j.succ then f m.succ - f m.castSucc else 0) =
            (∑ m : Fin N, if m.succ ≤ j.castSucc then f m.succ - f m.castSucc else 0) +
              (f j.succ - f j.castSucc) := by
        have hsing :
            (∑ m : Fin N, if m = j then f m.succ - f m.castSucc else 0) =
              f j.succ - f j.castSucc := by
          simp
        rw [← hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hmj : m = j
        · subst hmj
          simp [Fin.castSucc_lt_succ.not_ge]
        · have hiff : m.succ ≤ j.succ ↔ m.succ ≤ j.castSucc := by
            simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
            have hne : m.val ≠ j.val := fun h ↦ hmj (Fin.ext h)
            omega
          simp [hmj, hiff]
      rw [hsplit, ← add_assoc, ih]
      ring
  calc
    ∑ i : Fin (N + 1), w i * f i
        = ∑ i : Fin (N + 1), w i * (f 0 + ∑ m : Fin N,
            if m.succ ≤ i then f m.succ - f m.castSucc else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [htel i]
    _ = ∑ i : Fin (N + 1), (f 0 * w i + ∑ m : Fin N,
          (f m.succ - f m.castSucc) * (if m.succ ≤ i then w i else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_add, mul_comm (w i) (f 0), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> ring
    _ = f 0 * (∑ i : Fin (N + 1), w i) +
          ∑ m : Fin N, (f m.succ - f m.castSucc) *
            ∑ i : Fin (N + 1), if m.succ ≤ i then w i else 0 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.mul_sum]

/-- Abel summation identity specialized to a finite probability distribution $w$. -/
theorem sum_mul_eq_tail_sum_of_isProbDist {N : ℕ} {w : Fin (N + 1) → ℝ} (hw : IsProbDist w)
    (f : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N + 1), w i * f i =
      f 0 + ∑ m : Fin N, (f m.succ - f m.castSucc) *
        ∑ i : Fin (N + 1), if m.succ ≤ i then w i else 0 := by
  rw [sum_mul_eq_tail_sum w f, hw.sum_eq_one, mul_one]

/-- **Expectation monotonicity under strong stochastic dominance**: if $u$ and $v$ are
probability distributions on $\mathrm{Fin}\,(N + 1)$ with $u \le_{\mathrm{st}} v$ and $f$ is
nondecreasing, then $\sum_{i = 0}^{N} u_i f(i) \le \sum_{i = 0}^{N} v_i f(i)$. -/
theorem sum_mul_le_of_vecStochLe {N : ℕ} {u v : Fin (N + 1) → ℝ}
    (hu : IsProbDist u) (hv : IsProbDist v) (huv : VecStochLe u v)
    {f : Fin (N + 1) → ℝ} (hf : Monotone f) :
    ∑ i : Fin (N + 1), u i * f i ≤ ∑ i : Fin (N + 1), v i * f i := by
  rw [sum_mul_eq_tail_sum_of_isProbDist hu f, sum_mul_eq_tail_sum_of_isProbDist hv f]
  refine add_le_add_right (Finset.sum_le_sum fun m _ ↦ ?_) (f 0)
  have hdiff : 0 ≤ f m.succ - f m.castSucc :=
    sub_nonneg.mpr (hf (Fin.castSucc_le_succ m))
  exact mul_le_mul_of_nonneg_left (huv m.succ) hdiff

/-- Dot-notation expectation monotonicity under `PaperLib.ProbabilityTheory.VecStochLe`. -/
theorem VecStochLe.sum_mul_le {N : ℕ} {u v : Fin (N + 1) → ℝ} (huv : VecStochLe u v)
    (hu : IsProbDist u) (hv : IsProbDist v) {f : Fin (N + 1) → ℝ} (hf : Monotone f) :
    ∑ i : Fin (N + 1), u i * f i ≤ ∑ i : Fin (N + 1), v i * f i :=
  sum_mul_le_of_vecStochLe hu hv huv hf

/-- `PaperLib.ProbabilityTheory.VecStochLe` is preserved under finite sums. -/
lemma vecStochLe_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    {f g : ι → Fin (N + 1) → ℝ} (hfg : ∀ t ∈ s, VecStochLe (f t) (g t)) :
    VecStochLe (∑ t ∈ s, f t) (∑ t ∈ s, g t) := by
  intro k
  have hrewrite (h : ι → Fin (N + 1) → ℝ) :
      (∑ i : Fin (N + 1), if k ≤ i then (∑ t ∈ s, h t) i else 0) =
        ∑ t ∈ s, ∑ i : Fin (N + 1), if k ≤ i then h t i else 0 := by
    have hterm (i : Fin (N + 1)) :
        (if k ≤ i then (∑ t ∈ s, h t) i else 0) =
          ∑ t ∈ s, if k ≤ i then h t i else 0 := by
      rw [Finset.sum_apply i s h]
      split_ifs <;> simp
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [hrewrite f, hrewrite g]
  exact Finset.sum_le_sum fun t ht ↦ hfg t ht k

/-- `PaperLib.ProbabilityTheory.VecStochLe` is preserved under scaling by a nonnegative scalar. -/
lemma vecStochLe_smul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) {u v : Fin (N + 1) → ℝ}
    (huv : VecStochLe u v) : VecStochLe (c • u) (c • v) := by
  intro k
  have hrewrite (w : Fin (N + 1) → ℝ) :
      (∑ i : Fin (N + 1), if k ≤ i then (c • w) i else 0) =
        c * ∑ i : Fin (N + 1), if k ≤ i then w i else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hrewrite u, hrewrite v]
  exact mul_le_mul_of_nonneg_left (huv k) hc

/-- A square matrix $U \in \mathbb{R}^{(N + 1) \times (N + 1)}$ is **stochastically monotone** if
its rows are nondecreasing in the strong stochastic order: $U_{i, *} \le_{\mathrm{st}} U_{j, *}$
whenever $i \le j$. -/
def IsStochMonotone {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  ∀ ⦃i j : Fin (N + 1)⦄, i ≤ j → VecStochLe (U i) (U j)

/-- Definitional equality for `PaperLib.ProbabilityTheory.IsStochMonotone`. -/
lemma isStochMonotone_def {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsStochMonotone U = (∀ ⦃i j : Fin (N + 1)⦄, i ≤ j → VecStochLe (U i) (U j)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.IsStochMonotone`. -/
@[grind =]
lemma isStochMonotone_iff {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsStochMonotone U ↔ ∀ ⦃i j : Fin (N + 1)⦄, i ≤ j → VecStochLe (U i) (U j) := by
  exact Iff.rfl

/-- Row monotonicity extracted from `PaperLib.ProbabilityTheory.IsStochMonotone`. -/
lemma IsStochMonotone.vecStochLe {N : ℕ} {U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsStochMonotone U) {i j : Fin (N + 1)} (hij : i ≤ j) :
    VecStochLe (U i) (U j) :=
  hU hij

/-- Two matrices $U, V \in \mathbb{R}^{(N + 1) \times (N + 1)}$ satisfy $U \le_{\mathrm{st}} V$ if
every row of $U$ is dominated by the corresponding row of $V$ in the strong stochastic order. -/
def MatrixStochLe {N : ℕ} (U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  ∀ i : Fin (N + 1), VecStochLe (U i) (V i)

/-- Definitional equality for `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
lemma matrixStochLe_def {N : ℕ} (U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    MatrixStochLe U V = (∀ i : Fin (N + 1), VecStochLe (U i) (V i)) := by
  rfl

/-- Unfolding equivalence for `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
@[grind =]
lemma matrixStochLe_iff {N : ℕ} (U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    MatrixStochLe U V ↔ ∀ i : Fin (N + 1), VecStochLe (U i) (V i) := by
  exact Iff.rfl

/-- Rowwise extraction from `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
lemma MatrixStochLe.row {N : ℕ} {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (h : MatrixStochLe U V) (i : Fin (N + 1)) : VecStochLe (U i) (V i) :=
  h i

/-- Reflexivity of `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
@[refl]
lemma matrixStochLe_refl {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    MatrixStochLe U U :=
  fun i ↦ vecStochLe_refl (U i)

/-- Dot-notation reflexivity of `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
lemma MatrixStochLe.refl {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    MatrixStochLe U U :=
  matrixStochLe_refl U

/-- Transitivity of `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
@[trans]
lemma matrixStochLe_trans {N : ℕ} {U V W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hUV : MatrixStochLe U V) (hVW : MatrixStochLe V W) : MatrixStochLe U W :=
  fun i ↦ (hUV i).trans (hVW i)

/-- Dot-notation transitivity of `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
lemma MatrixStochLe.trans {N : ℕ} {U V W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hUV : MatrixStochLe U V) (hVW : MatrixStochLe V W) : MatrixStochLe U W :=
  matrixStochLe_trans hUV hVW

/-- Antisymmetry of `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
theorem matrixStochLe_antisymm {N : ℕ} {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hUV : MatrixStochLe U V) (hVU : MatrixStochLe V U) : U = V := by
  ext i j
  exact congr_fun ((hUV i).antisymm (hVU i)) j

/-- Dot-notation antisymmetry of `PaperLib.ProbabilityTheory.MatrixStochLe`. -/
theorem MatrixStochLe.antisymm {N : ℕ} {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hUV : MatrixStochLe U V) (hVU : MatrixStochLe V U) : U = V :=
  matrixStochLe_antisymm hUV hVU

end StochasticOrderDefs

/-! ### 2. Monotone Propagation and Stationary Stochastic Comparison -/

section MonotoneComparison

private lemma isProbDist_vecMul {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    {u : S₁ → ℝ} {M : Matrix S₁ S₂ ℝ} (hu : IsProbDist u) (hM : IsStochasticMatrix M) :
    IsProbDist (u ᵥ* M) := by
  refine isProbDist_iff.mpr ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hu.nonneg x) (hM.nonneg x y), ?_⟩
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hM.row_sum, mul_one, hu.sum_eq_one]

private lemma isStochasticMatrix_pow {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (n : ℕ) :
    IsStochasticMatrix (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isStochasticMatrix_one
  | succ n ih => rw [pow_succ]; exact ih.mul hM

private lemma vecMul_tailSum_eq {N : ℕ} (w : Fin (N + 1) → ℝ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (k : Fin (N + 1)) :
    (∑ j : Fin (N + 1), if k ≤ j then (w ᵥ* M) j else 0) =
      ∑ i : Fin (N + 1), w i * ∑ j : Fin (N + 1), if k ≤ j then M i j else 0 := by
  simp only [Matrix.vecMul, dotProduct]
  have h1 :
      (∑ j : Fin (N + 1), if k ≤ j then ∑ i : Fin (N + 1), w i * M i j else 0) =
        ∑ j : Fin (N + 1), ∑ i : Fin (N + 1), if k ≤ j then w i * M i j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Action of a stochastically monotone matrix preserves
`PaperLib.ProbabilityTheory.VecStochLe` between probability distributions. -/
theorem vecMul_vecStochLe_vecMul_of_isStochMonotone {N : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hM : IsStochMonotone M)
    {u v : Fin (N + 1) → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) (huv : VecStochLe u v) :
    VecStochLe (u ᵥ* M) (v ᵥ* M) := by
  intro k
  rw [vecMul_tailSum_eq u M k, vecMul_tailSum_eq v M k]
  refine sum_mul_le_of_vecStochLe hu hv huv fun i j hij ↦ hM hij k

/-- Multiplying a nonnegative row vector on the right by matrix-ordered matrices preserves
`PaperLib.ProbabilityTheory.VecStochLe`. -/
theorem vecMul_vecStochLe_of_matrixStochLe {N : ℕ} {w : Fin (N + 1) → ℝ}
    (hw : ∀ i, 0 ≤ w i) {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hUV : MatrixStochLe U V) :
    VecStochLe (w ᵥ* U) (w ᵥ* V) := by
  intro k
  rw [vecMul_tailSum_eq w U k, vecMul_tailSum_eq w V k]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hUV i k) (hw i)

/-- **One-step monotone stochastic comparison**: if $U$ and $V$ are row-stochastic matrices with
$U \le_{\mathrm{st}} V$ and at least one of $U$ or $V$ is stochastically monotone, then
$u \le_{\mathrm{st}} v$ implies $u^{\mathsf{T}} U \le_{\mathrm{st}} v^{\mathsf{T}} V$ for any
probability distributions $u, v$. -/
theorem vecMul_vecStochLe_vecMul {N : ℕ}
    {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsStochasticMatrix U) (hV : IsStochasticMatrix V)
    (hUV : MatrixStochLe U V) (hMono : IsStochMonotone U ∨ IsStochMonotone V)
    {u v : Fin (N + 1) → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (huv : VecStochLe u v) :
    VecStochLe (u ᵥ* U) (v ᵥ* V) := by
  intro k
  by_cases hk : k = 0
  · subst hk
    have h0 : ∀ j : Fin (N + 1), (0 : Fin (N + 1)) ≤ j := Fin.zero_le
    simp only [h0, ↓reduceIte, (isProbDist_vecMul hu hU).sum_eq_one,
      (isProbDist_vecMul hv hV).sum_eq_one, le_rfl]
  · rcases hMono with hUm | hVm
    · exact ((vecMul_vecStochLe_vecMul_of_isStochMonotone hUm hu hv huv).trans
        (vecMul_vecStochLe_of_matrixStochLe hv.nonneg hUV)) k
    · exact ((vecMul_vecStochLe_of_matrixStochLe hu.nonneg hUV).trans
        (vecMul_vecStochLe_vecMul_of_isStochMonotone hVm hu hv huv)) k

/-- **$n$-step monotone stochastic comparison**: under the hypotheses of
`PaperLib.ProbabilityTheory.vecMul_vecStochLe_vecMul`,
$u^{\mathsf{T}} U^n \le_{\mathrm{st}} v^{\mathsf{T}} V^n$ for every $n \in \mathbb{N}$. -/
theorem vecMul_pow_vecStochLe_vecMul_pow {N : ℕ}
    {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsStochasticMatrix U) (hV : IsStochasticMatrix V)
    (hUV : MatrixStochLe U V) (hMono : IsStochMonotone U ∨ IsStochMonotone V)
    {u v : Fin (N + 1) → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (huv : VecStochLe u v) (n : ℕ) :
    VecStochLe (u ᵥ* (U ^ n)) (v ᵥ* (V ^ n)) := by
  induction n with
  | zero =>
    simpa only [pow_zero, Matrix.vecMul_one] using huv
  | succ n ih =>
    rw [pow_succ, pow_succ, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    exact vecMul_vecStochLe_vecMul hU hV hUV hMono
      (isProbDist_vecMul hu (isStochasticMatrix_pow hU n))
      (isProbDist_vecMul hv (isStochasticMatrix_pow hV n)) ih

/-- **Cesàro-average stochastic comparison**: under the hypotheses of
`PaperLib.ProbabilityTheory.vecMul_vecStochLe_vecMul`, the $n$-step Cesàro averages satisfy
$\frac{1}{n} \sum_{t = 0}^{n - 1} u^{\mathsf{T}} U^t \le_{\mathrm{st}}
\frac{1}{n} \sum_{t = 0}^{n - 1} v^{\mathsf{T}} V^t$ for every $n \ge 1$. -/
theorem cesaro_vecMul_pow_vecStochLe {N : ℕ}
    {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsStochasticMatrix U) (hV : IsStochasticMatrix V)
    (hUV : MatrixStochLe U V) (hMono : IsStochMonotone U ∨ IsStochMonotone V)
    {u v : Fin (N + 1) → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (huv : VecStochLe u v) {n : ℕ} (hn : 1 ≤ n) :
    VecStochLe ((1 / (n : ℝ)) • ∑ t ∈ Finset.range n, u ᵥ* (U ^ t))
      ((1 / (n : ℝ)) • ∑ t ∈ Finset.range n, v ᵥ* (V ^ t)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine vecStochLe_smul (div_nonneg zero_le_one hn_pos.le) ?_
  exact vecStochLe_sum (Finset.range n) fun t _ ↦
    vecMul_pow_vecStochLe_vecMul_pow hU hV hUV hMono hu hv huv t

/-- `PaperLib.ProbabilityTheory.VecStochLe` is closed under pointwise limits of sequences. -/
theorem vecStochLe_of_tendsto {N : ℕ} {uSeq vSeq : ℕ → Fin (N + 1) → ℝ}
    {π_u π_v : Fin (N + 1) → ℝ}
    (huLim : Tendsto uSeq atTop (𝓝 π_u)) (hvLim : Tendsto vSeq atTop (𝓝 π_v))
    (hle : ∀ᶠ n in atTop, VecStochLe (uSeq n) (vSeq n)) :
    VecStochLe π_u π_v := by
  intro k
  have hTailLim (seq : ℕ → Fin (N + 1) → ℝ) (lim : Fin (N + 1) → ℝ)
      (hLim : Tendsto seq atTop (𝓝 lim)) :
      Tendsto (fun n : ℕ ↦ ∑ i : Fin (N + 1), if k ≤ i then seq n i else 0)
        atTop (𝓝 (∑ i : Fin (N + 1), if k ≤ i then lim i else 0)) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    by_cases hki : k ≤ i
    · simp only [hki, ↓reduceIte]
      exact (tendsto_pi_nhds.mp hLim) i
    · simp only [hki, ↓reduceIte]
      exact tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (hTailLim uSeq π_u huLim) (hTailLim vSeq π_v hvLim)
    (hle.mono fun n hn ↦ hn k)

/-- **Stationary limit stochastic comparison**: if the Cesàro averages of $(u^{\mathsf{T}} U^n)$
and $(v^{\mathsf{T}} V^n)$ converge to $\pi_u$ and $\pi_v$, respectively, under the hypotheses of
`PaperLib.ProbabilityTheory.vecMul_vecStochLe_vecMul`, then $\pi_u \le_{\mathrm{st}} \pi_v$. -/
theorem vecStochLe_of_tendsto_cesaro {N : ℕ}
    {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : IsStochasticMatrix U) (hV : IsStochasticMatrix V)
    (hUV : MatrixStochLe U V) (hMono : IsStochMonotone U ∨ IsStochMonotone V)
    {u v π_u π_v : Fin (N + 1) → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (huv : VecStochLe u v)
    (huLim : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, u ᵥ* (U ^ t))
      atTop (𝓝 π_u))
    (hvLim : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) • ∑ t ∈ Finset.range n, v ᵥ* (V ^ t))
      atTop (𝓝 π_v)) :
    VecStochLe π_u π_v := by
  refine vecStochLe_of_tendsto huLim hvLim ?_
  rw [eventually_atTop]
  exact ⟨1, fun n hn ↦ cesaro_vecMul_pow_vecStochLe hU hV hUV hMono hu hv huv hn⟩

/-- **Unconditional stationary stochastic comparison for finite unichains**: if $U$ and $V$ are
unichain stochastic matrices with $U \le_{\mathrm{st}} V$ and at least one of $U$ or $V$ is
stochastically monotone, then their unique stationary distributions satisfy
$\pi_u \le_{\mathrm{st}} \pi_v$. -/
theorem stationary_vecStochLe_of_isUnichain {N : ℕ}
    {U V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hU : U.IsUnichain) (hV : V.IsUnichain)
    (hUV : MatrixStochLe U V) (hMono : IsStochMonotone U ∨ IsStochMonotone V) :
    VecStochLe hU.stationary hV.stationary := by
  let δ₀ : Fin (N + 1) → ℝ := Pi.single 0 1
  have hδ₀ : IsProbDist δ₀ := isProbDist_pi_single 0
  exact vecStochLe_of_tendsto_cesaro hU.isStochasticMatrix hV.isStochasticMatrix hUV hMono
    hδ₀ hδ₀ (vecStochLe_refl δ₀)
    (hU.tendsto_cesaro_vecMul_pow_of_isProbDist hδ₀)
    (hV.tendsto_cesaro_vecMul_pow_of_isProbDist hδ₀)

end MonotoneComparison

/-! ### 3. Counterexamples to Converse Stationary Comparison Implications -/

section ConverseCounterexamples

/-- **Counterexample (non-monotonicity with ordered stationary laws)**: there exist irreducible
$2 \times 2$ unichains $U, V$ with $U \le_{\mathrm{st}} V$ and $\pi_u \le_{\mathrm{st}} \pi_v$
such that neither $U$ nor $V$ is stochastically monotone. -/
theorem exists_isUnichain_matrixStochLe_stationary_not_isStochMonotone :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (hU : U.IsUnichain) (hV : V.IsUnichain),
      MatrixStochLe U V ∧ VecStochLe hU.stationary hV.stationary ∧
        ¬ IsStochMonotone U ∧ ¬ IsStochMonotone V := by
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 / 2 else if j = 0 then 1 else 0
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 then 1 / 2 else if j = 0 then 3 / 4 else 1 / 4
  have hU_stoch : IsStochasticMatrix U := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [U]
    · fin_cases i <;> norm_num [U, Fin.sum_univ_two]
  have hU : U.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hU_stoch]
    refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
    fin_cases x <;> norm_num [U]
  have hV_stoch : IsStochasticMatrix V := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [V]
    · fin_cases i <;> norm_num [V, Fin.sum_univ_two]
  have hV : V.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hV_stoch]
    refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
    fin_cases x <;> norm_num [V]
  have hUV : MatrixStochLe U V := by
    intro i
    fin_cases i
    · exact vecStochLe_refl _
    · intro k
      fin_cases k
      · simp [U, V, Fin.sum_univ_two]
        norm_num
      · simp [U, V, Fin.sum_univ_two]
  have hU_stat : hU.stationary = fun j : Fin 2 ↦ if j = 0 then (2 / 3 : ℝ) else 1 / 3 := by
    symm
    refine hU.eq_stationary ?_ ?_
    · rw [isProbDist_iff]
      exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    · ext j
      fin_cases j <;> norm_num [U, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hV_stat : hV.stationary = fun j : Fin 2 ↦ if j = 0 then (3 / 5 : ℝ) else 2 / 5 := by
    symm
    refine hV.eq_stationary ?_ ?_
    · rw [isProbDist_iff]
      exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    · ext j
      fin_cases j <;> norm_num [V, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hStat : VecStochLe hU.stationary hV.stationary := by
    rw [hU_stat, hV_stat]
    intro k
    fin_cases k <;> simp [Fin.sum_univ_two] <;> norm_num
  have hNotU : ¬ IsStochMonotone U := by
    intro h
    have h1 := h (by decide : (0 : Fin 2) ≤ 1) 1
    simp [U, Fin.sum_univ_two] at h1
    norm_num at h1
  have hNotV : ¬ IsStochMonotone V := by
    intro h
    have h1 := h (by decide : (0 : Fin 2) ≤ 1) 1
    simp [V, Fin.sum_univ_two] at h1
    norm_num at h1
  exact ⟨U, V, hU, hV, hUV, hStat, hNotU, hNotV⟩

/-- **Counterexample (non-comparability with ordered stationary laws)**: there exist irreducible
$2 \times 2$ unichains $U, V$ with $U$ stochastically monotone and $\pi_u \le_{\mathrm{st}} \pi_v$
such that neither $U \le_{\mathrm{st}} V$ nor $V \le_{\mathrm{st}} U$. -/
theorem exists_isUnichain_isStochMonotone_stationary_not_matrixStochLe :
    ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (hU : U.IsUnichain) (hV : V.IsUnichain),
      IsStochMonotone U ∧ VecStochLe hU.stationary hV.stationary ∧
        ¬ MatrixStochLe U V ∧ ¬ MatrixStochLe V U := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ 1 / 2
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 2 / 3 else 1 / 3
  have hU_stoch : IsStochasticMatrix U := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [U]
    · fin_cases i <;> norm_num [U, Fin.sum_univ_two]
  have hU : U.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hU_stoch]
    refine ⟨0, fun x ↦ ⟨1, ?_⟩⟩
    fin_cases x <;> norm_num [U]
  have hV_stoch : IsStochasticMatrix V := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [V]
    · fin_cases i <;> norm_num [V, Fin.sum_univ_two]
  have hV : V.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hV_stoch]
    refine ⟨1, fun x ↦ ⟨1, ?_⟩⟩
    fin_cases x <;> norm_num [V]
  have hMonoU : IsStochMonotone U := by
    intro i j _ k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [U, Fin.sum_univ_two]
  have hU_stat : hU.stationary = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by
    symm
    refine hU.eq_stationary ?_ ?_
    · rw [isProbDist_iff]
      exact ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
    · ext j
      fin_cases j <;> norm_num [U, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hV_stat : hV.stationary = fun j : Fin 2 ↦ if j = 0 then (2 / 5 : ℝ) else 3 / 5 := by
    symm
    refine hV.eq_stationary ?_ ?_
    · rw [isProbDist_iff]
      exact ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
    · ext j
      fin_cases j <;> norm_num [V, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hStat : VecStochLe hU.stationary hV.stationary := by
    rw [hU_stat, hV_stat]
    intro k
    fin_cases k <;> simp [Fin.sum_univ_two] <;> norm_num
  have hNotUV : ¬ MatrixStochLe U V := by
    intro h
    have h1 := h 1 1
    simp [U, V, Fin.sum_univ_two] at h1
    norm_num at h1
  have hNotVU : ¬ MatrixStochLe V U := by
    intro h
    have h0 := h 0 1
    simp [U, V, Fin.sum_univ_two] at h0
    norm_num at h0
  exact ⟨U, V, hU, hV, hMonoU, hStat, hNotUV, hNotVU⟩

/-- **Counterexample (non-uniqueness for non-unichain chains)**: for $U = V = I_2$ on `Fin 2`,
the stationary probability vectors $\pi_u = (0, 1)$ and $\pi_v = (1, 0)$ satisfy
$\pi_u \not\le_{\mathrm{st}} \pi_v$ despite $U \le_{\mathrm{st}} V$ and stochastic monotonicity. -/
theorem exists_one_stationary_not_vecStochLe :
    ∃ π_u π_v : Fin 2 → ℝ,
      IsStochasticMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        IsStochMonotone (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        IsProbDist π_u ∧ IsStationaryMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) π_u ∧
        IsProbDist π_v ∧ IsStationaryMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) π_v ∧
        ¬ VecStochLe π_u π_v := by
  let π_u : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let π_v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hMono : IsStochMonotone (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro i j hij k
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · fin_cases k <;> simp [Matrix.one_apply, Fin.sum_univ_two]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hProbU : IsProbDist π_u := by
    rw [isProbDist_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [π_u], by norm_num [π_u, Fin.sum_univ_two]⟩
  have hProbV : IsProbDist π_v := by
    rw [isProbDist_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [π_v], by norm_num [π_v, Fin.sum_univ_two]⟩
  have hStatU : IsStationaryMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) π_u := by
    rw [isStationaryMeasure_iff, Matrix.vecMul_one]
  have hStatV : IsStationaryMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) π_v := by
    rw [isStationaryMeasure_iff, Matrix.vecMul_one]
  have hNotLe : ¬ VecStochLe π_u π_v := by
    intro h
    have h1 := h 1
    simp [π_u, π_v, Fin.sum_univ_two] at h1
    norm_num at h1
  exact ⟨π_u, π_v, isStochasticMatrix_one, hMono, hProbU, hStatU, hProbV, hStatV, hNotLe⟩

end ConverseCounterexamples

/-! ### 4. Last-Column and First-Column Augmentations -/

section ColumnAugmentations

/-- The $i$-th row deficit
$\Delta_i := 1 - \sum_{l = 0}^{\alpha} Q_{\mathcal{A}, \mathcal{A}}(i, l)$ of a finite matrix
$Q_{\mathcal{A}, \mathcal{A}} \in \mathbb{R}^{(\alpha + 1) \times (\alpha + 1)}$. -/
def rowDeficit {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ) (i : Fin (α + 1)) : ℝ :=
  1 - ∑ l, Q_AA i l

/-- Definitional equality for `PaperLib.ProbabilityTheory.rowDeficit`. -/
lemma rowDeficit_def {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ) (i : Fin (α + 1)) :
    rowDeficit Q_AA i = 1 - ∑ l, Q_AA i l := by
  rfl

/-- Evaluation formula for `PaperLib.ProbabilityTheory.rowDeficit`. -/
@[simp, grind =]
lemma rowDeficit_apply {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ) (i : Fin (α + 1)) :
    rowDeficit Q_AA i = 1 - ∑ l, Q_AA i l := by
  rfl

/-- If every row sum of $Q_{\mathcal{A}, \mathcal{A}}$ is at most $1$, then every row deficit is
nonnegative. -/
lemma rowDeficit_nonneg {α : ℕ} {Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ}
    (hRowSum : ∀ i, ∑ j, Q_AA i j ≤ 1) (i : Fin (α + 1)) :
    0 ≤ rowDeficit Q_AA i :=
  sub_nonneg.mpr (hRowSum i)

/-- Adding the row deficit $\Delta_i$ to the $i$-th row sum yields $1$. -/
lemma sum_row_add_rowDeficit {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ)
    (i : Fin (α + 1)) :
    (∑ j, Q_AA i j) + rowDeficit Q_AA i = 1 := by
  rw [rowDeficit_apply]
  ring

/-- The **last-column augmentation** $\overline{Q}^{\mathcal{A}}$ adds each row deficit $\Delta_i$
to the last column $\alpha$. -/
def lastColAugment {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ) :
    Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ :=
  Matrix.of fun i j ↦ Q_AA i j + if j = Fin.last α then rowDeficit Q_AA i else 0

/-- Definitional equality for `PaperLib.ProbabilityTheory.lastColAugment`. -/
lemma lastColAugment_def {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ) :
    lastColAugment Q_AA =
      Matrix.of fun i j ↦ Q_AA i j + if j = Fin.last α then rowDeficit Q_AA i else 0 := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.lastColAugment`. -/
@[simp, grind =]
lemma lastColAugment_apply {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ)
    (i j : Fin (α + 1)) :
    lastColAugment Q_AA i j = Q_AA i j + if j = Fin.last α then rowDeficit Q_AA i else 0 := by
  rfl

/-- Last-column entry of `PaperLib.ProbabilityTheory.lastColAugment`. -/
lemma lastColAugment_apply_last {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ)
    (i : Fin (α + 1)) :
    lastColAugment Q_AA i (Fin.last α) = Q_AA i (Fin.last α) + rowDeficit Q_AA i := by
  simp

/-- Off-last-column entries of `PaperLib.ProbabilityTheory.lastColAugment` agree with
$Q_{\mathcal{A}, \mathcal{A}}$. -/
lemma lastColAugment_apply_of_ne {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ)
    (i : Fin (α + 1)) {j : Fin (α + 1)} (hj : j ≠ Fin.last α) :
    lastColAugment Q_AA i j = Q_AA i j := by
  simp [hj]

/-- The **first-column augmentation** $\underline{Q}^{\mathcal{A}}$ adds each row deficit
$\Delta_i$ to the first column $0$. -/
def firstColAugment {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ) :
    Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ :=
  Matrix.of fun i j ↦ Q_AA i j + if j = 0 then rowDeficit Q_AA i else 0

/-- Definitional equality for `PaperLib.ProbabilityTheory.firstColAugment`. -/
lemma firstColAugment_def {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ) :
    firstColAugment Q_AA =
      Matrix.of fun i j ↦ Q_AA i j + if j = 0 then rowDeficit Q_AA i else 0 := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.firstColAugment`. -/
@[simp, grind =]
lemma firstColAugment_apply {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ)
    (i j : Fin (α + 1)) :
    firstColAugment Q_AA i j = Q_AA i j + if j = 0 then rowDeficit Q_AA i else 0 := by
  rfl

/-- First-column entry of `PaperLib.ProbabilityTheory.firstColAugment`. -/
lemma firstColAugment_apply_zero {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ)
    (i : Fin (α + 1)) :
    firstColAugment Q_AA i 0 = Q_AA i 0 + rowDeficit Q_AA i := by
  simp

/-- Off-first-column entries of `PaperLib.ProbabilityTheory.firstColAugment` agree with
$Q_{\mathcal{A}, \mathcal{A}}$. -/
lemma firstColAugment_apply_of_ne {α : ℕ} (Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ)
    (i : Fin (α + 1)) {j : Fin (α + 1)} (hj : j ≠ 0) :
    firstColAugment Q_AA i j = Q_AA i j := by
  simp [hj]

/-- For any substochastic matrix $Q_{\mathcal{A}, \mathcal{A}}$, its last-column augmentation
$\overline{Q}^{\mathcal{A}}$ is row-stochastic. -/
theorem isStochasticMatrix_lastColAugment {α : ℕ}
    {Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ}
    (hNonneg : ∀ i j, 0 ≤ Q_AA i j) (hRowSum : ∀ i, ∑ j, Q_AA i j ≤ 1) :
    IsStochasticMatrix (lastColAugment Q_AA) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [lastColAugment_apply]
    split_ifs
    · exact add_nonneg (hNonneg i j) (rowDeficit_nonneg hRowSum i)
    · simpa using hNonneg i j
  · simp only [lastColAugment_apply]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (Fin.last α)]
    simp

/-- For any substochastic matrix $Q_{\mathcal{A}, \mathcal{A}}$, its first-column augmentation
$\underline{Q}^{\mathcal{A}}$ is row-stochastic. -/
theorem isStochasticMatrix_firstColAugment {α : ℕ}
    {Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ}
    (hNonneg : ∀ i j, 0 ≤ Q_AA i j) (hRowSum : ∀ i, ∑ j, Q_AA i j ≤ 1) :
    IsStochasticMatrix (firstColAugment Q_AA) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [firstColAugment_apply]
    split_ifs
    · exact add_nonneg (hNonneg i j) (rowDeficit_nonneg hRowSum i)
    · simpa using hNonneg i j
  · simp only [firstColAugment_apply]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (α + 1))]
    simp

/-- Whenever every row sum of $Q_{\mathcal{A}, \mathcal{A}}$ is at most $1$, the first-column
augmentation is dominated by the last-column augmentation in the strong stochastic order:
$\underline{Q}^{\mathcal{A}} \le_{\mathrm{st}} \overline{Q}^{\mathcal{A}}$. -/
theorem matrixStochLe_firstColAugment_lastColAugment {α : ℕ}
    {Q_AA : Matrix (Fin (α + 1)) (Fin (α + 1)) ℝ}
    (hRowSum : ∀ i, ∑ j, Q_AA i j ≤ 1) :
    MatrixStochLe (firstColAugment Q_AA) (lastColAugment Q_AA) := by
  intro i k
  have hdef : 0 ≤ rowDeficit Q_AA i := rowDeficit_nonneg hRowSum i
  have hlast :
      (∑ j : Fin (α + 1), if k ≤ j then lastColAugment Q_AA i j else 0) =
        (∑ j : Fin (α + 1), if k ≤ j then Q_AA i j else 0) + rowDeficit Q_AA i := by
    have h1 :
        (∑ j : Fin (α + 1), if k ≤ j then lastColAugment Q_AA i j else 0) =
          (∑ j : Fin (α + 1), if k ≤ j then Q_AA i j else 0) +
            ∑ j : Fin (α + 1), if j = Fin.last α then rowDeficit Q_AA i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [lastColAugment_apply]
      by_cases hjk : k ≤ j <;> by_cases hjl : j = Fin.last α
      · subst hjl; simp [hjk]
      · simp [hjk, hjl]
      · subst hjl; exact absurd (Fin.le_last k) hjk
      · simp [hjk, hjl]
    simpa using h1
  rw [hlast]
  have hfirst :
      (∑ j : Fin (α + 1), if k ≤ j then firstColAugment Q_AA i j else 0) ≤
        (∑ j : Fin (α + 1), if k ≤ j then Q_AA i j else 0) + rowDeficit Q_AA i := by
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : ∀ j : Fin (α + 1), (0 : Fin (α + 1)) ≤ j := Fin.zero_le
      simp only [h0, ↓reduceIte, firstColAugment_apply]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (α + 1))]
      simp
    · have hle :
          (∑ j : Fin (α + 1), if k ≤ j then firstColAugment Q_AA i j else 0) =
            ∑ j : Fin (α + 1), if k ≤ j then Q_AA i j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : k ≤ j
        · have hj0 : j ≠ 0 := fun hj ↦ hk0 (le_antisymm (hj ▸ hjk) (Fin.zero_le k))
          simp only [hjk, ↓reduceIte, firstColAugment_apply, hj0, add_zero]
        · simp [hjk]
      rw [hle]
      exact le_add_of_nonneg_right hdef
  exact hfirst

end ColumnAugmentations

end PaperLib.ProbabilityTheory
