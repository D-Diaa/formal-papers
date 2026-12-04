module

public import PaperLib.Probability.MarkovChain.BlockMarkovChain
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Finite-State Dot-Product Markov Chains

This module develops the general theory of finite-state dot-product Markov chains in
`namespace ProbabilityTheory` under standard Lean axioms.

Given a finite state space `C`, a finite latent feature index set `D`, and a collection of
nonnegative latent feature vectors `v : C → D → ℝ`, the unnormalized symmetric pairwise weights are
$$W(i, j) = \sum_{a \in D} v_i(a) \, v_j(a) = (V V^{\top})_{i, j},$$
with row sums $d_i = \sum_{j \in C} W(i, j)$. Normalizing each row yields the Markov transition
matrix $P(i, j) = W(i, j) / d_i$ and the reversible stationary probability distribution
$\pi_i = d_i / \sum_{k \in C} d_k$. Since $P = \mathrm{diag}(d)^{-1} V V^{\top}$, whenever every
row sum is nonzero the matrix rank of $P$ equals the dimension of the linear span of the feature
vectors $\{v_i : i \in C\}$ and is bounded above by $|D|$.

## Main definitions

* `ProbabilityTheory.dotProductWeight`: symmetric pairwise dot-product weight $W(i, j)$.
* `ProbabilityTheory.dotProductRowSum`: row sum $d_i = \sum_{j \in C} W(i, j)$.
* `ProbabilityTheory.dotProductTransitionMatrix`: row-normalized transition matrix
  $P(i, j) = W(i, j) / d_i$.
* `ProbabilityTheory.dotProductStationary`: normalized degree distribution
  $\pi_i = d_i / \sum_{k \in C} d_k$.
* `ProbabilityTheory.threeClusterDotVectors`, `ProbabilityTheory.threeClusterDotMatrix`, and
  `ProbabilityTheory.threeClusterDotStationary`: the canonical two-parameter three-cluster rank-two
  dot-product Markov chain family.

## Main results

* `ProbabilityTheory.isStochasticMatrix_dotProductTransitionMatrix`,
  `ProbabilityTheory.isProbDist_dotProductStationary`,
  `ProbabilityTheory.isReversibleMeasure_dotProductTransitionMatrix`, and
  `ProbabilityTheory.isStationaryMeasure_dotProductStationary`.
* `ProbabilityTheory.dotProductTransitionMatrix_eq_diagonal_mul_gram`,
  `ProbabilityTheory.rank_dotProductTransitionMatrix_eq_finrank_span`,
  `ProbabilityTheory.rank_dotProductTransitionMatrix_le`, and
  `ProbabilityTheory.rank_dotProductTransitionMatrix_lt_of_card_lt`.
* Closed-form transition matrix, stationary distribution, stochasticity, irreducibility,
  reversibility, exact rank $2$, and positive cluster information quantity for the canonical
  three-cluster rank-two parametric family.
* Non-vacuity and boundary witnesses (`exists_nontrivial_rankDeficient_dotProductChain` and
  `exists_dotProductChain_rank_one`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### 1. General Finite-State Dot-Product Markov Chains -/

section GeneralDotProduct

variable {C D : Type*}

/-- The symmetric pairwise dot-product weight $W(i, j) = \sum_{a \in D} v_i(a) v_j(a)$
associated with a family of latent feature vectors `v : C → D → ℝ`. -/
def dotProductWeight [Fintype D] (v : C → D → ℝ) (i j : C) : ℝ :=
  ∑ a : D, v i a * v j a

/-- Unfolding formula for `ProbabilityTheory.dotProductWeight`. -/
theorem dotProductWeight_def [Fintype D] (v : C → D → ℝ) :
    dotProductWeight v = fun i j ↦ ∑ a : D, v i a * v j a := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.dotProductWeight`. -/
@[simp]
theorem dotProductWeight_apply [Fintype D] (v : C → D → ℝ) (i j : C) :
    dotProductWeight v i j = ∑ a : D, v i a * v j a := by
  rfl

/-- Symmetry of the dot-product weight: $W(i, j) = W(j, i)$. -/
theorem dotProductWeight_comm [Fintype D] (v : C → D → ℝ) (i j : C) :
    dotProductWeight v i j = dotProductWeight v j i := by
  simp only [dotProductWeight_apply]
  refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Nonnegativity of dot-product weights for entrywise nonnegative feature vectors. -/
theorem dotProductWeight_nonneg [Fintype D] {v : C → D → ℝ} (hv : ∀ i a, 0 ≤ v i a) (i j : C) :
    0 ≤ dotProductWeight v i j := by
  rw [dotProductWeight_apply]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hv i a) (hv j a)

/-- Identification of `dotProductWeight v i j` with the $(i, j)$ entry of the Gram matrix
$V V^{\top}$ where $V = \mathrm{Matrix.of}\, v$. -/
theorem dotProductWeight_eq_gram [Fintype D] (v : C → D → ℝ) (i j : C) :
    dotProductWeight v i j = (Matrix.of v * (Matrix.of v)ᵀ) i j := by
  simp [dotProductWeight_apply, Matrix.mul_apply]

/-- The row sum $d_i = \sum_{j \in C} W(i, j)$ of the dot-product weight matrix. -/
def dotProductRowSum [Fintype C] [Fintype D] (v : C → D → ℝ) (i : C) : ℝ :=
  ∑ j : C, dotProductWeight v i j

/-- Unfolding formula for `ProbabilityTheory.dotProductRowSum`. -/
theorem dotProductRowSum_def [Fintype C] [Fintype D] (v : C → D → ℝ) :
    dotProductRowSum v = fun i ↦ ∑ j : C, dotProductWeight v i j := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.dotProductRowSum`. -/
@[simp]
theorem dotProductRowSum_apply [Fintype C] [Fintype D] (v : C → D → ℝ) (i : C) :
    dotProductRowSum v i = ∑ j : C, dotProductWeight v i j := by
  rfl

/-- Nonnegativity of row sums for entrywise nonnegative feature vectors. -/
theorem dotProductRowSum_nonneg [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hv : ∀ i a, 0 ≤ v i a) (i : C) : 0 ≤ dotProductRowSum v i := by
  rw [dotProductRowSum_apply]
  exact Finset.sum_nonneg fun j _ ↦ dotProductWeight_nonneg hv i j

/-- The transition matrix $P(i, j) = W(i, j) / d_i$ of a finite-state dot-product Markov chain
generated by latent feature vectors `v : C → D → ℝ`. -/
def dotProductTransitionMatrix [Fintype C] [Fintype D] (v : C → D → ℝ) : Matrix C C ℝ :=
  Matrix.of fun i j ↦ dotProductWeight v i j / dotProductRowSum v i

/-- Unfolding formula for `ProbabilityTheory.dotProductTransitionMatrix`. -/
theorem dotProductTransitionMatrix_def [Fintype C] [Fintype D] (v : C → D → ℝ) :
    dotProductTransitionMatrix v =
      Matrix.of fun i j ↦ dotProductWeight v i j / dotProductRowSum v i := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.dotProductTransitionMatrix`. -/
@[simp]
theorem dotProductTransitionMatrix_apply [Fintype C] [Fintype D] (v : C → D → ℝ) (i j : C) :
    dotProductTransitionMatrix v i j = dotProductWeight v i j / dotProductRowSum v i := by
  rfl

/-- Entrywise nonnegativity of `dotProductTransitionMatrix v` for nonnegative feature vectors. -/
theorem dotProductTransitionMatrix_nonneg [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hv : ∀ i a, 0 ≤ v i a) (i j : C) : 0 ≤ dotProductTransitionMatrix v i j := by
  rw [dotProductTransitionMatrix_apply]
  exact div_nonneg (dotProductWeight_nonneg hv i j) (dotProductRowSum_nonneg hv i)

/-- Every row of `dotProductTransitionMatrix v` with nonzero row sum sums to `1`. -/
theorem dotProductTransitionMatrix_row_sum [Fintype C] [Fintype D] {v : C → D → ℝ} {i : C}
    (hi : dotProductRowSum v i ≠ 0) : ∑ j : C, dotProductTransitionMatrix v i j = 1 := by
  simp only [dotProductTransitionMatrix_apply]
  rw [← Finset.sum_div, ← dotProductRowSum_apply, div_self hi]

/-- `dotProductTransitionMatrix v` is row-stochastic whenever `v` is entrywise nonnegative and
every row sum is nonzero. -/
theorem isStochasticMatrix_dotProductTransitionMatrix [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hv : ∀ i a, 0 ≤ v i a) (hrow : ∀ i, dotProductRowSum v i ≠ 0) :
    IsStochasticMatrix (dotProductTransitionMatrix v) :=
  (isStochasticMatrix_iff _).mpr
    ⟨dotProductTransitionMatrix_nonneg hv, fun i ↦ dotProductTransitionMatrix_row_sum (hrow i)⟩

/-- The normalized row-sum distribution $\pi_i = d_i / \sum_{k \in C} d_k$ associated with a
dot-product Markov chain. -/
def dotProductStationary [Fintype C] [Fintype D] (v : C → D → ℝ) : C → ℝ :=
  fun i ↦ dotProductRowSum v i / ∑ k : C, dotProductRowSum v k

/-- Unfolding formula for `ProbabilityTheory.dotProductStationary`. -/
theorem dotProductStationary_def [Fintype C] [Fintype D] (v : C → D → ℝ) :
    dotProductStationary v = fun i ↦ dotProductRowSum v i / ∑ k : C, dotProductRowSum v k := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.dotProductStationary`. -/
@[simp]
theorem dotProductStationary_apply [Fintype C] [Fintype D] (v : C → D → ℝ) (i : C) :
    dotProductStationary v i = dotProductRowSum v i / ∑ k : C, dotProductRowSum v k := by
  rfl

/-- Nonnegativity of `dotProductStationary v` for nonnegative feature vectors. -/
theorem dotProductStationary_nonneg [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hv : ∀ i a, 0 ≤ v i a) (i : C) : 0 ≤ dotProductStationary v i := by
  rw [dotProductStationary_apply]
  exact div_nonneg (dotProductRowSum_nonneg hv i)
    (Finset.sum_nonneg fun k _ ↦ dotProductRowSum_nonneg hv k)

/-- Strict positivity of `dotProductStationary v` when every row sum is strictly positive. -/
theorem dotProductStationary_pos [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hpos : ∀ k, 0 < dotProductRowSum v k) (i : C) : 0 < dotProductStationary v i := by
  rw [dotProductStationary_apply]
  exact div_pos (hpos i) (Finset.sum_pos (fun k _ ↦ hpos k) ⟨i, Finset.mem_univ i⟩)

/-- `dotProductStationary v` is a probability distribution whenever `v` is entrywise nonnegative
and the total weight $\sum_{k \in C} d_k$ is nonzero. -/
theorem isProbDist_dotProductStationary [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hv : ∀ i a, 0 ≤ v i a) (hsum : ∑ k : C, dotProductRowSum v k ≠ 0) :
    IsProbDist (dotProductStationary v) := by
  refine isProbDist_iff.mpr ⟨dotProductStationary_nonneg hv, ?_⟩
  simp only [dotProductStationary_apply]
  rw [← Finset.sum_div, div_self hsum]

/-- Detailed balance: `dotProductStationary v` is a reversible measure for
`dotProductTransitionMatrix v` whenever every row sum is nonzero. -/
theorem isReversibleMeasure_dotProductTransitionMatrix [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hrow : ∀ i, dotProductRowSum v i ≠ 0) :
    IsReversibleMeasure (dotProductTransitionMatrix v) (dotProductStationary v) := by
  rw [isReversibleMeasure_iff]
  intro i j
  simp only [dotProductStationary_apply, dotProductTransitionMatrix_apply]
  rw [div_mul_div_comm, mul_comm (∑ k : C, dotProductRowSum v k),
    mul_div_mul_left _ _ (hrow i), div_mul_div_comm,
    mul_comm (∑ k : C, dotProductRowSum v k), mul_div_mul_left _ _ (hrow j),
    dotProductWeight_comm]

/-- `dotProductStationary v` is a stationary measure for `dotProductTransitionMatrix v` whenever
`v` is entrywise nonnegative and every row sum is nonzero. -/
theorem isStationaryMeasure_dotProductStationary [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hv : ∀ i a, 0 ≤ v i a) (hrow : ∀ i, dotProductRowSum v i ≠ 0) :
    IsStationaryMeasure (dotProductTransitionMatrix v) (dotProductStationary v) :=
  IsReversibleMeasure.isStationaryMeasure
    (isStochasticMatrix_dotProductTransitionMatrix hv hrow)
    (isReversibleMeasure_dotProductTransitionMatrix hrow)

/-- Matrix factorization of `dotProductTransitionMatrix v` as a diagonal row-normalization matrix
times the Gram matrix $V V^{\top}$. -/
theorem dotProductTransitionMatrix_eq_diagonal_mul_gram [Fintype C] [DecidableEq C] [Fintype D]
    (v : C → D → ℝ) :
    dotProductTransitionMatrix v =
      Matrix.diagonal (fun i ↦ (dotProductRowSum v i)⁻¹) * (Matrix.of v * (Matrix.of v)ᵀ) := by
  ext i j
  rw [dotProductTransitionMatrix_apply, Matrix.diagonal_mul, ← dotProductWeight_eq_gram,
    div_eq_inv_mul]

/-- Exact rank identity: when every row sum of a dot-product Markov chain is nonzero, the matrix
rank of `dotProductTransitionMatrix v` equals the dimension of the linear span of the latent
feature vectors $\{v_i : i \in C\}$. -/
theorem rank_dotProductTransitionMatrix_eq_finrank_span [Fintype C] [Fintype D] {v : C → D → ℝ}
    (hrow : ∀ i, dotProductRowSum v i ≠ 0) :
    (dotProductTransitionMatrix v).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  classical
  rw [dotProductTransitionMatrix_eq_diagonal_mul_gram]
  have hdet : (Matrix.diagonal (fun i ↦ (dotProductRowSum v i)⁻¹)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (hrow i)
  rw [Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hdet,
    Matrix.rank_self_mul_transpose, Matrix.rank_eq_finrank_span_row]
  rfl

/-- Rank upper bound: the rank of `dotProductTransitionMatrix v` is at most the latent feature
dimension $|D|$. -/
theorem rank_dotProductTransitionMatrix_le [Fintype C] [Fintype D] (v : C → D → ℝ) :
    (dotProductTransitionMatrix v).rank ≤ Fintype.card D := by
  classical
  rw [dotProductTransitionMatrix_eq_diagonal_mul_gram]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))

/-- Rank deficiency criterion: whenever the latent feature dimension $|D|$ is strictly smaller than
the state-space cardinality $|C|$, the dot-product transition matrix is rank-deficient. -/
theorem rank_dotProductTransitionMatrix_lt_of_card_lt [Fintype C] [Fintype D] (v : C → D → ℝ)
    (hcard : Fintype.card D < Fintype.card C) :
    (dotProductTransitionMatrix v).rank < Fintype.card C :=
  (rank_dotProductTransitionMatrix_le v).trans_lt hcard

end GeneralDotProduct

/-! ### 2. Canonical Three-Cluster Rank-Two Parametric Family -/

section ThreeClusterFamily

/-- The canonical two-parameter family of three latent feature vectors in $\mathbb{R}^2$:
$v_0 = (a, 0)$, $v_1 = (b, b)$, and $v_2 = (0, a)$. -/
def threeClusterDotVectors (a b : ℝ) : Fin 3 → Fin 2 → ℝ :=
  ![![a, 0], ![b, b], ![0, a]]

/-- Unfolding formula for `ProbabilityTheory.threeClusterDotVectors`. -/
theorem threeClusterDotVectors_def (a b : ℝ) :
    threeClusterDotVectors a b = ![![a, 0], ![b, b], ![0, a]] := by
  rfl

/-- Evaluation of `ProbabilityTheory.threeClusterDotVectors` at cluster `0`. -/
@[simp]
theorem threeClusterDotVectors_zero (a b : ℝ) :
    threeClusterDotVectors a b 0 = ![a, 0] := by
  rfl

/-- Evaluation of `ProbabilityTheory.threeClusterDotVectors` at cluster `1`. -/
@[simp]
theorem threeClusterDotVectors_one (a b : ℝ) :
    threeClusterDotVectors a b 1 = ![b, b] := by
  rfl

/-- Evaluation of `ProbabilityTheory.threeClusterDotVectors` at cluster `2`. -/
@[simp]
theorem threeClusterDotVectors_two (a b : ℝ) :
    threeClusterDotVectors a b 2 = ![0, a] := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.threeClusterDotVectors`. -/
theorem threeClusterDotVectors_apply (a b : ℝ) (i : Fin 3) (j : Fin 2) :
    threeClusterDotVectors a b i j = ![![a, 0], ![b, b], ![0, a]] i j := by
  rfl

/-- The canonical three-cluster rank-two dot-product Markov transition matrix with parameters
`a b : ℝ`. -/
def threeClusterDotMatrix (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dotProductTransitionMatrix (threeClusterDotVectors a b)

/-- Unfolding formula for `ProbabilityTheory.threeClusterDotMatrix`. -/
theorem threeClusterDotMatrix_def (a b : ℝ) :
    threeClusterDotMatrix a b = dotProductTransitionMatrix (threeClusterDotVectors a b) := by
  rfl

/-- The closed-form stationary distribution $\pi = \frac{1}{2(a + b)}(a, 2b, a)$ of the canonical
three-cluster rank-two dot-product Markov chain. -/
def threeClusterDotStationary (a b : ℝ) : Fin 3 → ℝ :=
  fun i ↦ (1 / (2 * (a + b))) * ![a, 2 * b, a] i

/-- Unfolding formula for `ProbabilityTheory.threeClusterDotStationary`. -/
theorem threeClusterDotStationary_def (a b : ℝ) :
    threeClusterDotStationary a b = fun i ↦ (1 / (2 * (a + b))) * ![a, 2 * b, a] i := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.threeClusterDotStationary`. -/
@[simp]
theorem threeClusterDotStationary_apply (a b : ℝ) (i : Fin 3) :
    threeClusterDotStationary a b i = (2 * (a + b))⁻¹ * ![a, 2 * b, a] i := by
  rw [threeClusterDotStationary_def, one_div]

private lemma threeClusterDotVectors_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : Fin 3) (j : Fin 2) : 0 ≤ threeClusterDotVectors a b i j := by
  fin_cases i <;> fin_cases j <;> simp [ha, hb]

private lemma dotProductRowSum_threeClusterDotVectors_zero (a b : ℝ) :
    dotProductRowSum (threeClusterDotVectors a b) 0 = a * (a + b) := by
  simp only [dotProductRowSum_apply, dotProductWeight_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.isValue, threeClusterDotVectors_zero, threeClusterDotVectors_one,
    threeClusterDotVectors_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma dotProductRowSum_threeClusterDotVectors_one (a b : ℝ) :
    dotProductRowSum (threeClusterDotVectors a b) 1 = 2 * b * (a + b) := by
  simp only [dotProductRowSum_apply, dotProductWeight_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.isValue, threeClusterDotVectors_zero, threeClusterDotVectors_one,
    threeClusterDotVectors_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma dotProductRowSum_threeClusterDotVectors_two (a b : ℝ) :
    dotProductRowSum (threeClusterDotVectors a b) 2 = a * (a + b) := by
  simp only [dotProductRowSum_apply, dotProductWeight_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.isValue, threeClusterDotVectors_zero, threeClusterDotVectors_one,
    threeClusterDotVectors_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma dotProductRowSum_threeClusterDotVectors_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (i : Fin 3) : 0 < dotProductRowSum (threeClusterDotVectors a b) i := by
  fin_cases i
  · rw [Fin.zero_eta, dotProductRowSum_threeClusterDotVectors_zero]; positivity
  · rw [Fin.mk_one, dotProductRowSum_threeClusterDotVectors_one]; positivity
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
      dotProductRowSum_threeClusterDotVectors_two]; positivity

private lemma dotProductRowSum_threeClusterDotVectors_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (i : Fin 3) : dotProductRowSum (threeClusterDotVectors a b) i ≠ 0 :=
  ne_of_gt (dotProductRowSum_threeClusterDotVectors_pos ha hb i)

/-- Explicit closed form of `threeClusterDotMatrix a b` for strictly positive parameters $a, b > 0$.
-/
theorem threeClusterDotMatrix_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    threeClusterDotMatrix a b =
      (1 / (2 * (a + b))) • !![2 * a, 2 * b, 0; a, 2 * b, a; 0, 2 * b, 2 * a] := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  ext i j
  rw [threeClusterDotMatrix_def, dotProductTransitionMatrix_apply, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
      dotProductRowSum_threeClusterDotVectors_zero, dotProductRowSum_threeClusterDotVectors_one,
      dotProductRowSum_threeClusterDotVectors_two, dotProductWeight_apply, Fin.sum_univ_two,
      Fin.isValue, threeClusterDotVectors_zero, threeClusterDotVectors_one,
      threeClusterDotVectors_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
     field_simp [ha0, hb0, hab]; ring)

/-- Identification of the dot-product stationary distribution of `threeClusterDotVectors a b` with
the closed-form vector `threeClusterDotStationary a b` for $a, b > 0$. -/
theorem dotProductStationary_threeClusterDotVectors {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dotProductStationary (threeClusterDotVectors a b) = threeClusterDotStationary a b := by
  have hab : a + b ≠ 0 := ne_of_gt (add_pos ha hb)
  have hsum : ∑ k : Fin 3, dotProductRowSum (threeClusterDotVectors a b) k =
      2 * (a + b) ^ 2 := by
    rw [Fin.sum_univ_three, dotProductRowSum_threeClusterDotVectors_zero,
      dotProductRowSum_threeClusterDotVectors_one, dotProductRowSum_threeClusterDotVectors_two]
    ring
  ext i
  rw [dotProductStationary_apply, hsum, threeClusterDotStationary_apply]
  fin_cases i
  · rw [Fin.zero_eta, dotProductRowSum_threeClusterDotVectors_zero]
    simp only [Matrix.cons_val_zero]
    field_simp [hab]
  · rw [Fin.mk_one, dotProductRowSum_threeClusterDotVectors_one]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hab]
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
      dotProductRowSum_threeClusterDotVectors_two]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hab]

/-- `threeClusterDotStationary a b` is strictly positive for $a, b > 0$. -/
theorem threeClusterDotStationary_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 3) :
    0 < threeClusterDotStationary a b i := by
  rw [← dotProductStationary_threeClusterDotVectors ha hb]
  exact dotProductStationary_pos (dotProductRowSum_threeClusterDotVectors_pos ha hb) i

/-- `threeClusterDotStationary a b` is a probability distribution for $a, b > 0$. -/
theorem isProbDist_threeClusterDotStationary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbDist (threeClusterDotStationary a b) := by
  rw [← dotProductStationary_threeClusterDotVectors ha hb]
  have hsum : ∑ k : Fin 3, dotProductRowSum (threeClusterDotVectors a b) k ≠ 0 :=
    ne_of_gt (Finset.sum_pos (fun k _ ↦ dotProductRowSum_threeClusterDotVectors_pos ha hb k)
      ⟨0, Finset.mem_univ 0⟩)
  exact isProbDist_dotProductStationary (threeClusterDotVectors_nonneg (le_of_lt ha) (le_of_lt hb))
    hsum

/-- `threeClusterDotMatrix a b` is row-stochastic for $a, b > 0$. -/
theorem isStochasticMatrix_threeClusterDotMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsStochasticMatrix (threeClusterDotMatrix a b) := by
  rw [threeClusterDotMatrix_def]
  exact isStochasticMatrix_dotProductTransitionMatrix
    (threeClusterDotVectors_nonneg (le_of_lt ha) (le_of_lt hb))
    (dotProductRowSum_threeClusterDotVectors_ne_zero ha hb)

/-- `threeClusterDotMatrix a b` is irreducible for $a, b > 0$ (in fact, its square is entrywise
strictly positive since every state transitions through state `1` with positive probability). -/
theorem isIrreducible_threeClusterDotMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (threeClusterDotMatrix a b).IsIrreducible := by
  have hStoch := isStochasticMatrix_threeClusterDotMatrix ha hb
  rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]
  intro i j
  refine ⟨2, by decide, ?_⟩
  rw [sq, Matrix.mul_apply]
  have h1 : 0 < threeClusterDotMatrix a b i 1 := by
    rw [threeClusterDotMatrix_eq ha hb, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
       positivity)
  have h2 : 0 < threeClusterDotMatrix a b 1 j := by
    rw [threeClusterDotMatrix_eq ha hb, Matrix.smul_apply, smul_eq_mul]
    fin_cases j <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
       positivity)
  exact lt_of_lt_of_le (mul_pos h1 h2)
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hStoch.nonneg i k) (hStoch.nonneg k j))
      (Finset.mem_univ 1))

/-- `threeClusterDotStationary a b` is a reversible measure for `threeClusterDotMatrix a b` for
$a, b > 0$. -/
theorem isReversibleMeasure_threeClusterDotMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsReversibleMeasure (threeClusterDotMatrix a b) (threeClusterDotStationary a b) := by
  rw [threeClusterDotMatrix_def, ← dotProductStationary_threeClusterDotVectors ha hb]
  exact isReversibleMeasure_dotProductTransitionMatrix
    (dotProductRowSum_threeClusterDotVectors_ne_zero ha hb)

/-- `threeClusterDotStationary a b` is a stationary measure for `threeClusterDotMatrix a b` for
$a, b > 0$. -/
theorem isStationaryMeasure_threeClusterDotStationary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsStationaryMeasure (threeClusterDotMatrix a b) (threeClusterDotStationary a b) :=
  IsReversibleMeasure.isStationaryMeasure
    (isStochasticMatrix_threeClusterDotMatrix ha hb)
    (isReversibleMeasure_threeClusterDotMatrix ha hb)

/-- Exact rank of `threeClusterDotMatrix a b`: for all $a, b > 0$, the $3 \times 3$ transition
matrix has rank exactly $2$. -/
theorem rank_threeClusterDotMatrix {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (threeClusterDotMatrix a b).rank = 2 := by
  rw [threeClusterDotMatrix_def,
    rank_dotProductTransitionMatrix_eq_finrank_span
      (dotProductRowSum_threeClusterDotVectors_ne_zero ha hb)]
  have hspan : Submodule.span ℝ (Set.range (threeClusterDotVectors a b)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h0 : threeClusterDotVectors a b 0 ∈
        Submodule.span ℝ (Set.range (threeClusterDotVectors a b)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h2 : threeClusterDotVectors a b 2 ∈
        Submodule.span ℝ (Set.range (threeClusterDotVectors a b)) :=
      Submodule.subset_span ⟨2, rfl⟩
    have hx : x = (x 0 / a) • threeClusterDotVectors a b 0 +
        (x 1 / a) • threeClusterDotVectors a b 2 := by
      have ha0 : a ≠ 0 := ne_of_gt ha
      ext k
      fin_cases k <;>
        simp [threeClusterDotVectors_zero, threeClusterDotVectors_two, div_mul_cancel₀ _ ha0]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h2)
  rw [hspan, finrank_top, Module.finrank_fin_fun]

/-- Positivity of the Block Markov Chain information quantity for the canonical three-cluster
rank-two dot-product Markov chain: for any strictly positive cluster proportions $\alpha$ and any
$a, b > 0$, all three rows of `threeClusterDotMatrix a b` are pairwise distinct, so
$I(\alpha, p) > 0$. -/
theorem bmcInfoQuantity_threeClusterDotMatrix_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {α : Fin 3 → ℝ} (hα : ∀ k, 0 < α k) :
    0 < bmcInfoQuantity α (threeClusterDotMatrix a b) (threeClusterDotStationary a b) := by
  rw [bmcInfoQuantity_pos_iff hα (threeClusterDotStationary_pos ha hb)
    (isStochasticMatrix_threeClusterDotMatrix ha hb)]
  have hp02 : threeClusterDotMatrix a b 0 2 = 0 := by
    rw [threeClusterDotMatrix_eq ha hb]; simp
  have hp20 : threeClusterDotMatrix a b 2 0 = 0 := by
    rw [threeClusterDotMatrix_eq ha hb]; simp
  have hp12 : 0 < threeClusterDotMatrix a b 1 2 := by
    rw [threeClusterDotMatrix_eq ha hb, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
    positivity
  have hp22 : 0 < threeClusterDotMatrix a b 2 2 := by
    rw [threeClusterDotMatrix_eq ha hb, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.isValue]
    positivity
  have hp10 : 0 < threeClusterDotMatrix a b 1 0 := by
    rw [threeClusterDotMatrix_eq ha hb, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    positivity
  intro i j hij
  left
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl] at hij ⊢
  · exact (hij rfl).elim
  · exact ⟨2, by rw [hp02]; exact ne_of_lt hp12⟩
  · exact ⟨2, by rw [hp02]; exact ne_of_lt hp22⟩
  · exact ⟨2, by rw [hp02]; exact ne_of_gt hp12⟩
  · exact (hij rfl).elim
  · exact ⟨0, by rw [hp20]; exact ne_of_gt hp10⟩
  · exact ⟨2, by rw [hp02]; exact ne_of_gt hp22⟩
  · exact ⟨0, by rw [hp20]; exact ne_of_lt hp10⟩
  · exact (hij rfl).elim

end ThreeClusterFamily

/-! ### 3. Non-Vacuity and Boundary Witnesses -/

section Witnesses

/-- Joint non-vacuity witness: the symmetric instantiation `threeClusterDotMatrix 1 1` is an
irreducible, reversible, row-stochastic $3 \times 3$ dot-product Markov chain of exact rank $2 < 3$
with strictly positive stationary distribution and strictly positive Block Markov Chain information
quantity. -/
theorem exists_nontrivial_rankDeficient_dotProductChain :
    let p := threeClusterDotMatrix 1 1
    let π := threeClusterDotStationary 1 1
    let α : Fin 3 → ℝ := fun _ ↦ 1 / 3
    IsStochasticMatrix p ∧
      p.IsIrreducible ∧
      IsReversibleMeasure p π ∧
      IsStationaryMeasure p π ∧
      IsProbDist π ∧
      p.rank = 2 ∧
      p.rank < Fintype.card (Fin 3) ∧
      0 < bmcInfoQuantity α p π := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hα : ∀ k : Fin 3, (0 : ℝ) < 1 / 3 := fun _ ↦ by norm_num
  exact ⟨isStochasticMatrix_threeClusterDotMatrix h1 h1,
    isIrreducible_threeClusterDotMatrix h1 h1,
    isReversibleMeasure_threeClusterDotMatrix h1 h1,
    isStationaryMeasure_threeClusterDotStationary h1 h1,
    isProbDist_threeClusterDotStationary h1 h1,
    rank_threeClusterDotMatrix h1 h1,
    by rw [rank_threeClusterDotMatrix h1 h1]; decide,
    bmcInfoQuantity_threeClusterDotMatrix_pos h1 h1 hα⟩

/-- Boundary witness: the constant one-dimensional feature map `v : Fin 2 → Fin 1 → ℝ := 1` yields
the uniform two-state Markov chain of rank $1$, which is row-stochastic, irreducible, and
reversible with uniform stationary distribution, and has vanishing Block Markov Chain information
quantity $I((1/2, 1/2), p) = 0$. -/
theorem exists_dotProductChain_rank_one :
    let v : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let p := dotProductTransitionMatrix v
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    p = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) ∧
      IsStochasticMatrix p ∧
      p.IsIrreducible ∧
      IsReversibleMeasure p π ∧
      IsStationaryMeasure p π ∧
      p.rank = 1 ∧
      bmcInfoQuantity π p π = 0 := by
  let v : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hv : ∀ i a, 0 ≤ v i a := fun _ _ ↦ by norm_num [v]
  have hrow : ∀ i, dotProductRowSum v i = 2 := fun i ↦ by
    simp [v, dotProductRowSum_apply, dotProductWeight_apply]
  have hrow_ne : ∀ i, dotProductRowSum v i ≠ 0 := fun i ↦ by rw [hrow i]; norm_num
  have hp_eq : dotProductTransitionMatrix v = Matrix.of (fun _ _ ↦ (1 / 2 : ℝ)) := by
    ext i j
    simp [v, dotProductTransitionMatrix_apply, dotProductWeight_apply]
  have hπ_eq : dotProductStationary v = π := by
    ext i
    simp [π, dotProductStationary_apply, Fin.sum_univ_two]
    norm_num
  have hStoch : IsStochasticMatrix (dotProductTransitionMatrix v) :=
    isStochasticMatrix_dotProductTransitionMatrix hv hrow_ne
  have hIrr : (dotProductTransitionMatrix v).IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hStoch.nonneg]
    intro i j
    refine ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one, hp_eq]
    norm_num
  have hRev : IsReversibleMeasure (dotProductTransitionMatrix v) π := by
    rw [← hπ_eq]
    exact isReversibleMeasure_dotProductTransitionMatrix hrow_ne
  have hStat : IsStationaryMeasure (dotProductTransitionMatrix v) π :=
    IsReversibleMeasure.isStationaryMeasure hStoch hRev
  have hRank : (dotProductTransitionMatrix v).rank = 1 := by
    rw [rank_dotProductTransitionMatrix_eq_finrank_span hrow_ne]
    have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hv0 : v 0 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
      have hx : x = x 0 • v 0 := by
        ext k
        fin_cases k
        simp [v]
      rw [hx]
      exact Submodule.smul_mem _ _ hv0
    rw [hspan, finrank_top, Module.finrank_fin_fun]
  have hInfo : bmcInfoQuantity π (dotProductTransitionMatrix v) π = 0 := by
    by_contra hne
    have hpos : 0 < bmcInfoQuantity π (dotProductTransitionMatrix v) π := pos_iff_ne_zero.mpr hne
    have hπ_pos : ∀ k : Fin 2, 0 < π k := fun _ ↦ by norm_num [π]
    have hdist := (bmcInfoQuantity_pos_iff hπ_pos hπ_pos hStoch).mp hpos 0 1 (by decide)
    rcases hdist with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hp_eq] at hk; exact hk rfl
    · rw [hp_eq] at hk; exact hk rfl
  exact ⟨hp_eq, hStoch, hIrr, hRev, hStat, hRank, hInfo⟩

end Witnesses

end ProbabilityTheory

end
