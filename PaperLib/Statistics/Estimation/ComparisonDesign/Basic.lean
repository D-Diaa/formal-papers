module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Pairwise Comparison Designs and the Bradley–Terry–Luce Model

This module develops the foundational combinatorial, matrix-analytic, likelihood, and probabilistic
structures for fixed pairwise comparison designs under the Bradley–Terry–Luce (BTL) model:

- **Pairwise comparison designs and graph Laplacians**: `Statistics.ComparisonDesign`,
  `Statistics.ComparisonDesign.edgeCount`, `Statistics.ComparisonDesign.degree`,
  `Statistics.ComparisonDesign.maxDegree`, `Statistics.ComparisonDesign.graph`,
  `Statistics.ComparisonDesign.laplacian`, `Statistics.ComparisonDesign.incidenceMatrix`,
  `Statistics.ComparisonDesign.comparisonVec`, and
  `Statistics.ComparisonDesign.comparisonMatrix`, including positive semidefiniteness and
  connected-kernel characterization of the normalized graph Laplacian.
- **BTL choice probabilities and dynamic range**: `Statistics.btlProb` (including its logistic and
  sigmoid representations and edge-weight bounds) and `Statistics.dynamicRange`.
- **Fisher information, log-likelihood, score, and MLE**: `Statistics.ComparisonDesign.fisherInfo`,
  `Statistics.ComparisonDesign.winCount`, `Statistics.ComparisonDesign.logLik`,
  `Statistics.ComparisonDesign.expLogLik`, `Statistics.ComparisonDesign.scoreVec`,
  `Statistics.ComparisonDesign.IsMLE`, `Statistics.ComparisonDesign.ExistsMLE`,
  `Statistics.ComparisonDesign.Wins`, and `Statistics.ComparisonDesign.SatisfiesFordCondition`
  (including equivalence with strong connectivity of the directed win relation).
- **Probabilistic BTL specification and moments**: `Statistics.ComparisonDesign.IsBTLModel`,
  mean and variance of centered outcomes, expected log-likelihood identity, product-measure
  construction `Statistics.ComparisonDesign.exists_isBTLModel`, and an explicit unconditional
  non-vacuity witness `Statistics.ComparisonDesign.exists_connected_isBTLModel_witness`.

All declarations are verified strictly under standard Lean axioms.
-/

public section

open scoped Matrix BigOperators
open MeasureTheory ProbabilityTheory

namespace Statistics

/-! ### 1. Pairwise Comparison Design and Comparison Graph -/

/-- A fixed pairwise comparison design on `d` items with `n` scheduled comparisons, where the
`k`-th comparison pairs distinct items `left k` and `right k`. -/
@[ext]
structure ComparisonDesign (d n : ℕ) where
  /-- The first item in each comparison. -/
  left : Fin n → Fin d
  /-- The second item in each comparison. -/
  right : Fin n → Fin d
  /-- Every comparison pairs two distinct items. -/
  ne_pair : ∀ k, left k ≠ right k

namespace ComparisonDesign

section DesignDefs

variable {d n : ℕ} (D : ComparisonDesign d n)

/-- Any comparison design with at least one comparison (`0 < n`) has at least `2` items (`2 ≤ d`),
since the first comparison pairs two distinct elements of `Fin d`. -/
theorem two_le_of_pos (D : ComparisonDesign d n) (hn : 0 < n) : 2 ≤ d := by
  let k₀ : Fin n := ⟨0, hn⟩
  have hne : (D.left k₀).val ≠ (D.right k₀).val := fun h ↦ D.ne_pair k₀ (Fin.ext h)
  have hl := (D.left k₀).isLt
  have hr := (D.right k₀).isLt
  omega

/-- The number of comparisons in `D` between items `i` and `j` (ignoring order). -/
def edgeCount (i j : Fin d) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦
    (D.left k = i ∧ D.right k = j) ∨ (D.left k = j ∧ D.right k = i)).card

/-- Definitional unfolding of `ComparisonDesign.edgeCount`. -/
theorem edgeCount_def (i j : Fin d) :
    D.edgeCount i j =
      (Finset.univ.filter fun k : Fin n ↦
        (D.left k = i ∧ D.right k = j) ∨ (D.left k = j ∧ D.right k = i)).card := by rfl

/-- `ComparisonDesign.edgeCount` is symmetric in its two item arguments. -/
theorem edgeCount_symm (i j : Fin d) : D.edgeCount i j = D.edgeCount j i := by
  simp only [edgeCount_def, or_comm]

/-- No item is compared with itself, so `D.edgeCount i i = 0`. -/
theorem edgeCount_self (i : Fin d) : D.edgeCount i i = 0 := by
  rw [edgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ h
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> exact D.ne_pair k (hl.trans hr.symm)

private lemma cast_edgeCount_eq_sum (i j : Fin d) :
    (D.edgeCount i j : ℝ) = ∑ k : Fin n,
      ((if D.left k = i ∧ D.right k = j then 1 else 0) +
       (if D.left k = j ∧ D.right k = i then 1 else 0)) := by
  rw [edgeCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := D.ne_pair k
  split_ifs <;> norm_num
  all_goals grind

private lemma sum_pair_ite {a b : Fin d} (g : Fin d → Fin d → ℝ) :
    (∑ i : Fin d, ∑ j : Fin d, if a = i ∧ b = j then g i j else 0) = g a b := by
  have h : ∀ i j, (if a = i ∧ b = j then g i j else 0) =
      if a = i then (if b = j then g i j else 0) else 0 :=
    fun _ _ ↦ by split_ifs <;> simp_all
  simp_rw [h]
  simp

private lemma sum_comm3 (F : Fin d → Fin d → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ k, ∑ i, ∑ j, F i j k := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_indicator_ordered (f : Fin d → Fin d → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, (D.edgeCount i j : ℝ) * f i j = 2 * ∑ k, f (D.left k) (D.right k) := by
  simp_rw [D.cast_edgeCount_eq_sum, Finset.sum_mul]
  rw [sum_comm3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp' : (∑ i : Fin d, ∑ j : Fin d, if D.left k = j ∧ D.right k = i then f i j else 0) =
      f (D.right k) (D.left k) := by
    rw [Finset.sum_comm]
    simpa only [and_comm] using
      sum_pair_ite (a := D.left k) (b := D.right k) fun j i ↦ f i j
  simp_rw [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, sum_pair_ite, hp',
    hf (D.right k) (D.left k)]
  ring

/-- The sum of all ordered edge counts equals twice the number of comparisons. -/
theorem sum_edgeCount_eq_two_mul : ∑ i : Fin d, ∑ j : Fin d, D.edgeCount i j = 2 * n := by
  have h := D.sum_indicator_ordered (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact_mod_cast h

/-- Total number of comparisons involving item `i` (weighted degree in the comparison graph). -/
def degree (i : Fin d) : ℕ :=
  ∑ j : Fin d, D.edgeCount i j

/-- Definitional unfolding of `ComparisonDesign.degree`. -/
theorem degree_def (i : Fin d) : D.degree i = ∑ j : Fin d, D.edgeCount i j := by rfl

/-- The degree of item `i` equals the number of comparisons in which `i` participates. -/
theorem degree_eq_card_incident (i : Fin d) :
    D.degree i = (Finset.univ.filter fun k : Fin n ↦ D.left k = i ∨ D.right k = i).card := by
  rw [degree_def]
  simp_rw [edgeCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hl : D.left k = i <;>
    [simp [hl, show D.right k ≠ i from fun h ↦ D.ne_pair k (hl.trans h.symm)];
     (by_cases hr : D.right k = i <;> simp [hl, hr])]

/-- Maximum weighted degree across all items in the comparison design. -/
def maxDegree : ℕ :=
  Finset.univ.sup D.degree

/-- Definitional unfolding of `ComparisonDesign.maxDegree`. -/
theorem maxDegree_def : D.maxDegree = Finset.univ.sup D.degree := by rfl

/-- Every item's degree is bounded above by `D.maxDegree`. -/
theorem degree_le_maxDegree (i : Fin d) : D.degree i ≤ D.maxDegree := by
  rw [maxDegree_def]
  exact Finset.le_sup (f := D.degree) (Finset.mem_univ i)

/-- The undirected simple comparison graph on `Fin d` where `i` and `j` are adjacent iff they are
compared at least once (`0 < D.edgeCount i j`). -/
def graph : SimpleGraph (Fin d) where
  Adj i j := 0 < D.edgeCount i j
  symm := ⟨fun i j h ↦ by
    rw [edgeCount_def] at h ⊢
    simpa only [or_comm] using h⟩
  loopless := ⟨fun i h ↦ by
    rw [edgeCount_def, Finset.card_pos] at h
    rcases h with ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> exact D.ne_pair k (hl.trans hr.symm)⟩

/-- Adjacency characterization for `ComparisonDesign.graph`. -/
@[simp, grind =]
theorem graph_adj (i j : Fin d) : D.graph.Adj i j ↔ 0 < D.edgeCount i j := by rfl

/-- Decidable adjacency instance for `ComparisonDesign.graph`. -/
instance instDecidableRelGraphAdj : DecidableRel D.graph.Adj :=
  fun i j ↦ decidable_of_iff (0 < D.edgeCount i j) (D.graph_adj i j).symm

/-- On a connected comparison graph with `2 ≤ d`, the maximum degree is strictly positive. -/
theorem maxDegree_pos_of_connected (hd : 2 ≤ d) (hconn : D.graph.Connected) :
    0 < D.maxDegree := by
  have h : ∀ u v : Fin d, u ≠ v → 0 < D.maxDegree := fun u v huv ↦ by
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ j _ hadj _ =>
      rw [D.graph_adj] at hadj
      refine lt_of_lt_of_le ?_ (D.degree_le_maxDegree u)
      rw [D.degree_def]
      exact lt_of_lt_of_le hadj
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
  exact h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])

/-- The normalized Laplacian $L$ of the comparison design, with diagonal entries
$L_{ii} = \mathrm{degree}(i) / n$ and off-diagonal entries $L_{ij} = -n_{ij} / n$. -/
noncomputable def laplacian : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (D.degree i : ℝ) / (n : ℝ) else -(D.edgeCount i j : ℝ) / (n : ℝ)

/-- Definitional unfolding of `ComparisonDesign.laplacian`. -/
theorem laplacian_def :
    D.laplacian =
      Matrix.of fun i j ↦
        if i = j then (D.degree i : ℝ) / (n : ℝ) else -(D.edgeCount i j : ℝ) / (n : ℝ) := by rfl

/-- Entrywise evaluation of `ComparisonDesign.laplacian`. -/
@[simp, grind =]
theorem laplacian_apply (i j : Fin d) :
    D.laplacian i j =
      if i = j then (D.degree i : ℝ) / (n : ℝ) else -(D.edgeCount i j : ℝ) / (n : ℝ) := by rfl

/-- Diagonal entry of `ComparisonDesign.laplacian`. -/
theorem laplacian_apply_diag (i : Fin d) : D.laplacian i i = (D.degree i : ℝ) / (n : ℝ) := by
  simp [laplacian_apply]

/-- Off-diagonal entry of `ComparisonDesign.laplacian`. -/
theorem laplacian_apply_of_ne {i j : Fin d} (hij : i ≠ j) :
    D.laplacian i j = -(D.edgeCount i j : ℝ) / (n : ℝ) := by
  simp [laplacian_apply, hij]

/-- The normalized Laplacian `D.laplacian` is symmetric. -/
theorem isSymm_laplacian : D.laplacian.IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, laplacian_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm, D.edgeCount_symm]

/-- The normalized Laplacian `D.laplacian` is Hermitian. -/
theorem isHermitian_laplacian : D.laplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr D.isSymm_laplacian

/-- Outer-product sum representation of the normalized Laplacian. -/
theorem laplacian_eq_outer_sum :
    D.laplacian = (n : ℝ)⁻¹ • ∑ k : Fin n, Matrix.vecMulVec
      (Pi.single (D.left k) (1 : ℝ) - Pi.single (D.right k) (1 : ℝ))
      (Pi.single (D.left k) (1 : ℝ) - Pi.single (D.right k) (1 : ℝ)) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
    Pi.single_apply, smul_eq_mul, laplacian_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, D.degree_eq_card_incident, Finset.card_filter, Nat.cast_sum,
      div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := D.ne_pair k
    split_ifs <;> norm_num
    all_goals grind
  · simp only [hij, ↓reduceIte, D.cast_edgeCount_eq_sum, div_eq_inv_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := D.ne_pair k
    split_ifs <;> norm_num
    all_goals grind

private lemma dotProduct_weightedLaplacian_bilinear (wt : Fin d → Fin d → ℝ)
    (hwt_symm : ∀ i j, wt i j = wt j i) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ i j, M i j = (if i = j then ∑ r, wt i r else 0) - wt i j) (u v : Fin d → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (1 / 2 : ℝ) * ∑ i, ∑ j, wt i j * (u i - u j) * (v i - v j) := by
  have h1 : u ⬝ᵥ (M *ᵥ v) = ∑ i, ∑ j, wt i j * (u i * v i - u i * v j) := by
    simp only [dotProduct, Matrix.mulVec, hM, sub_mul, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, mul_sub]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i, ∑ j, wt i j * (u j * v j - u j * v i) =
      ∑ i, ∑ j, wt i j * (u i * v i - u i * v j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hwt_symm j i]
  rw [show ∑ i, ∑ j, wt i j * (u i - u j) * (v i - v j) =
      (∑ i, ∑ j, wt i j * (u i * v i - u i * v j)) + ∑ i, ∑ j, wt i j * (u j * v j - u j * v i) by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, h2, h1]
  ring

/-- Quadratic form of `D.laplacian` expressed as a sum over all item pairs. -/
theorem dotProduct_laplacian_mulVec_eq_sum_pairs (x : Fin d → ℝ) :
    x ⬝ᵥ (D.laplacian *ᵥ x) =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin d, ∑ j : Fin d,
        (D.edgeCount i j : ℝ) * (x i - x j) ^ 2 := by
  rw [dotProduct_weightedLaplacian_bilinear (fun i j ↦ (D.edgeCount i j : ℝ) / (n : ℝ))
    (fun i j ↦ by simp [D.edgeCount_symm]) D.laplacian (fun i j ↦ by
      by_cases h : i = j <;>
        simp [laplacian_apply, h, degree_def, Finset.sum_div, D.edgeCount_self]; ring) x x]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic form of `D.laplacian` expressed as a sum over the `n` comparisons. -/
theorem dotProduct_laplacian_mulVec_eq_sum_matches (x : Fin d → ℝ) :
    x ⬝ᵥ (D.laplacian *ᵥ x) =
      (1 / (n : ℝ)) * ∑ k : Fin n, (x (D.left k) - x (D.right k)) ^ 2 := by
  rw [D.dotProduct_laplacian_mulVec_eq_sum_pairs,
    D.sum_indicator_ordered (fun i j ↦ (x i - x j) ^ 2) (fun i j ↦ by ring)]
  ring

/-- The normalized Laplacian `D.laplacian` is positive semidefinite. -/
theorem posSemidef_laplacian : D.laplacian.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg D.isHermitian_laplacian fun x ↦ ?_
  simp only [star_trivial, D.dotProduct_laplacian_mulVec_eq_sum_matches]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma const_of_weighted_sq_sum_eq_zero (hconn : D.graph.Connected)
    (wt : Fin d → Fin d → ℝ) (hwt_nn : ∀ a b, 0 ≤ wt a b)
    (hwt_pos : ∀ a b, D.graph.Adj a b → 0 < wt a b) {x : Fin d → ℝ}
    (hsum : ∑ a : Fin d, ∑ b : Fin d, wt a b * (x a - x b) ^ 2 = 0) (i j : Fin d) :
    x i = x j := by
  have hadj : ∀ a b : Fin d, D.graph.Adj a b → x a = x b := fun a b hab ↦ by
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hwt_nn r s) (sq_nonneg _)).mp hsum a (Finset.mem_univ a)
    have hab0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_nonneg (hwt_nn a s) (sq_nonneg _)).mp ha0 b (Finset.mem_univ b)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hab0).resolve_left
      (hwt_pos a b hab).ne'))
  obtain ⟨p⟩ := hconn i j
  induction p with
  | nil => rfl
  | cons hstep _ ih => exact (hadj _ _ hstep).trans ih

/-- For a connected comparison graph with `0 < n`, `xᵀ L x = 0` iff `x` is constant. -/
theorem dotProduct_laplacian_mulVec_eq_zero_iff (hconn : D.graph.Connected) (hn : 0 < n)
    (x : Fin d → ℝ) : x ⬝ᵥ (D.laplacian *ᵥ x) = 0 ↔ ∀ i j : Fin d, x i = x j := by
  rw [D.dotProduct_laplacian_mulVec_eq_sum_pairs, mul_eq_zero,
    or_iff_right (show (1 : ℝ) / (2 * (n : ℝ)) ≠ 0 by positivity)]
  exact ⟨D.const_of_weighted_sq_sum_eq_zero hconn _ (fun _ _ ↦ Nat.cast_nonneg _)
    fun a b hab ↦ Nat.cast_pos.mpr ((D.graph_adj a b).mp hab),
    fun hconst ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hconst i j]⟩

/-- The `d × n` vertex-comparison incidence matrix $B$ with entries
`B i k = (if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0)`. -/
def incidenceMatrix : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun i k ↦ (if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0)

/-- Definitional unfolding of `ComparisonDesign.incidenceMatrix`. -/
theorem incidenceMatrix_def :
    D.incidenceMatrix = Matrix.of fun i k ↦
      (if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0) := by rfl

/-- Entrywise evaluation of `ComparisonDesign.incidenceMatrix`. -/
@[simp, grind =]
theorem incidenceMatrix_apply (i : Fin d) (k : Fin n) :
    D.incidenceMatrix i k =
      (if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0) := by rfl

/-- Normalized Laplacian factored via the vertex-comparison incidence matrix. -/
theorem inv_smul_incidenceMatrix_mul_transpose :
    (n : ℝ)⁻¹ • (D.incidenceMatrix * D.incidenceMatrixᵀ) = D.laplacian := by
  rw [D.laplacian_eq_outer_sum]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceMatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply, eq_comm]

/-- The all-ones vector lies in the kernel of `D.laplacian`. -/
theorem laplacian_mulVec_one : D.laplacian *ᵥ (1 : Fin d → ℝ) = 0 := by
  rw [← D.inv_smul_incidenceMatrix_mul_transpose, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have h0 : D.incidenceMatrixᵀ *ᵥ (1 : Fin d → ℝ) = 0 := by
    ext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
  simp [h0]

/-- The `k`-th comparison vector $X_k = y_k (e_{i_k} - e_{j_k}) \in \mathbb{R}^d$. -/
def comparisonVec (y : Fin n → ℝ) (k : Fin n) (i : Fin d) : ℝ :=
  y k * ((if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0))

/-- Definitional unfolding of `ComparisonDesign.comparisonVec`. -/
theorem comparisonVec_def (y : Fin n → ℝ) (k : Fin n) (i : Fin d) :
    D.comparisonVec y k i =
      y k * ((if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0)) := by rfl

/-- Coordinate evaluation of `ComparisonDesign.comparisonVec`. -/
@[simp]
theorem comparisonVec_apply (y : Fin n → ℝ) (k : Fin n) (i : Fin d) :
    D.comparisonVec y k i =
      y k * ((if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0)) := by rfl

/-- Dot product of a score vector `w` with the `k`-th comparison vector. -/
theorem dotProduct_comparisonVec (y : Fin n → ℝ) (w : Fin d → ℝ) (k : Fin n) :
    w ⬝ᵥ D.comparisonVec y k = y k * (w (D.left k) - w (D.right k)) := by
  simp only [dotProduct, comparisonVec_def, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The `n × d` comparison matrix $X$ whose `k`-th row is $X_k^\top$. -/
def comparisonMatrix (y : Fin n → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun k i ↦ D.comparisonVec y k i

/-- Definitional unfolding of `ComparisonDesign.comparisonMatrix`. -/
theorem comparisonMatrix_def (y : Fin n → ℝ) :
    D.comparisonMatrix y = Matrix.of fun k i ↦ D.comparisonVec y k i := by rfl

/-- Entrywise evaluation of `ComparisonDesign.comparisonMatrix`. -/
@[simp]
theorem comparisonMatrix_apply (y : Fin n → ℝ) (k : Fin n) (i : Fin d) :
    D.comparisonMatrix y k i = D.comparisonVec y k i := by rfl

/-- For `±1`-valued comparison outcomes `y`, $L = \frac{1}{n} X^\top X$. -/
theorem laplacian_eq_inv_smul_comparisonMatrix_transpose_mul {y : Fin n → ℝ}
    (hy : ∀ k : Fin n, y k = 1 ∨ y k = -1) :
    D.laplacian = (n : ℝ)⁻¹ • ((D.comparisonMatrix y)ᵀ * D.comparisonMatrix y) := by
  rw [← D.inv_smul_incidenceMatrix_mul_transpose]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, comparisonMatrix_apply, comparisonVec_apply,
    incidenceMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hy k with hk | hk <;> rw [hk] <;> ring

end DesignDefs

end ComparisonDesign

/-! ### 2. BTL Probabilities and Dynamic Range -/

section BTLProbAndDynamicRange

variable {d : ℕ}

/-- The Bradley–Terry–Luce winning probability $\frac{e^{w_i}}{e^{w_i} + e^{w_j}}$ of item `i`
against item `j` under score vector `w`. -/
noncomputable def btlProb (w : Fin d → ℝ) (i j : Fin d) : ℝ :=
  Real.exp (w i) / (Real.exp (w i) + Real.exp (w j))

/-- Definitional unfolding of `btlProb`. -/
theorem btlProb_def (w : Fin d → ℝ) (i j : Fin d) :
    btlProb w i j = Real.exp (w i) / (Real.exp (w i) + Real.exp (w j)) := by rfl

/-- Every BTL winning probability is strictly positive. -/
theorem btlProb_pos (w : Fin d → ℝ) (i j : Fin d) : 0 < btlProb w i j := by
  rw [btlProb_def]
  exact div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

/-- Every BTL winning probability is strictly less than `1`. -/
theorem btlProb_lt_one (w : Fin d → ℝ) (i j : Fin d) : btlProb w i j < 1 := by
  rw [btlProb_def, div_lt_one (add_pos (Real.exp_pos _) (Real.exp_pos _))]
  linarith [Real.exp_pos (w j)]

/-- Opposite BTL winning probabilities sum to `1`. -/
theorem btlProb_add_swap (w : Fin d → ℝ) (i j : Fin d) :
    btlProb w i j + btlProb w j i = 1 := by
  rw [btlProb_def, btlProb_def, add_comm (Real.exp (w j)) (Real.exp (w i)), ← add_div]
  exact div_self (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

/-- Logistic form of the BTL winning probability: `btlProb w i j = (1 + exp (w j - w i))⁻¹`. -/
theorem btlProb_eq_inv_one_add_exp (w : Fin d → ℝ) (i j : Fin d) :
    btlProb w i j = (1 + Real.exp (w j - w i))⁻¹ := by
  rw [btlProb_def, Real.exp_sub]
  field_simp [(Real.exp_pos (w i)).ne',
    (add_pos (Real.exp_pos (w i)) (Real.exp_pos (w j))).ne']

/-- Sigmoid form of the BTL winning probability: `btlProb w i j = Real.sigmoid (w i - w j)`. -/
theorem btlProb_eq_sigmoid (w : Fin d → ℝ) (i j : Fin d) :
    btlProb w i j = Real.sigmoid (w i - w j) := by
  rw [btlProb_eq_inv_one_add_exp, Real.sigmoid_def, neg_sub]

/-- The Fisher edge weight `btlProb w i j * btlProb w j i` is strictly positive. -/
theorem btlProb_mul_swap_pos (w : Fin d → ℝ) (i j : Fin d) :
    0 < btlProb w i j * btlProb w j i :=
  mul_pos (btlProb_pos w i j) (btlProb_pos w j i)

/-- The Fisher edge weight `btlProb w i j * btlProb w j i` is at most `1 / 4`. -/
theorem btlProb_mul_swap_le_quarter (w : Fin d → ℝ) (i j : Fin d) :
    btlProb w i j * btlProb w j i ≤ 1 / 4 := by
  nlinarith [btlProb_add_swap w i j, sq_nonneg (btlProb w i j - btlProb w j i)]

/-- Maximal performance gap (dynamic range) $\max_{i, j} |w_i - w_j|$ of a score vector `w`,
equal to `0` when `d = 0`. -/
noncomputable def dynamicRange (w : Fin d → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin d × Fin d)).Nonempty then
    (Finset.univ : Finset (Fin d × Fin d)).sup' h (fun p ↦ |w p.1 - w p.2|)
  else 0

/-- Definitional unfolding of `dynamicRange`. -/
theorem dynamicRange_def (w : Fin d → ℝ) :
    dynamicRange w =
      if h : (Finset.univ : Finset (Fin d × Fin d)).Nonempty then
        (Finset.univ : Finset (Fin d × Fin d)).sup' h (fun p ↦ |w p.1 - w p.2|)
      else 0 := by rfl

/-- Every pairwise score gap `|w i - w j|` is bounded above by `dynamicRange w`. -/
theorem abs_sub_le_dynamicRange (w : Fin d → ℝ) (i j : Fin d) :
    |w i - w j| ≤ dynamicRange w := by
  rw [dynamicRange_def]
  split_ifs with h
  · exact Finset.le_sup' (fun p : Fin d × Fin d ↦ |w p.1 - w p.2|) (Finset.mem_univ (i, j))
  · exact absurd ⟨(i, j), Finset.mem_univ _⟩ h

/-- The dynamic range `dynamicRange w` is nonnegative. -/
theorem dynamicRange_nonneg (w : Fin d → ℝ) : 0 ≤ dynamicRange w := by
  rw [dynamicRange_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun q : Fin d × Fin d ↦ |w q.1 - w q.2|) hp)
  · exact le_rfl

end BTLProbAndDynamicRange

/-! ### 3. Fisher Information, Log-Likelihood, Score, MLE, and BTL Model -/

namespace ComparisonDesign

section LikelihoodAndFisher

variable {d n : ℕ} (D : ComparisonDesign d n)

/-- The Fisher information matrix $\mathcal{I}(w)$ of the BTL model at score vector `w`, with
off-diagonal entries $-n_{ij} p_{ij} p_{ji} / n$ and diagonal entries making row sums zero. -/
noncomputable def fisherInfo (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      (∑ r ∈ Finset.univ.erase i,
        (D.edgeCount i r : ℝ) * btlProb w i r * btlProb w r i) / (n : ℝ)
    else -(D.edgeCount i j : ℝ) * btlProb w i j * btlProb w j i / (n : ℝ)

/-- Definitional unfolding of `ComparisonDesign.fisherInfo`. -/
theorem fisherInfo_def (w : Fin d → ℝ) :
    D.fisherInfo w = Matrix.of fun i j ↦
      if i = j then
        (∑ r ∈ Finset.univ.erase i,
          (D.edgeCount i r : ℝ) * btlProb w i r * btlProb w r i) / (n : ℝ)
      else -(D.edgeCount i j : ℝ) * btlProb w i j * btlProb w j i / (n : ℝ) := by rfl

/-- Entrywise evaluation of `ComparisonDesign.fisherInfo`. -/
@[simp, grind =]
theorem fisherInfo_apply (w : Fin d → ℝ) (i j : Fin d) :
    D.fisherInfo w i j =
      if i = j then
        (∑ r ∈ Finset.univ.erase i,
          (D.edgeCount i r : ℝ) * btlProb w i r * btlProb w r i) / (n : ℝ)
      else -(D.edgeCount i j : ℝ) * btlProb w i j * btlProb w j i / (n : ℝ) := by rfl

/-- Off-diagonal entry of `ComparisonDesign.fisherInfo`. -/
theorem fisherInfo_apply_of_ne (w : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) :
    D.fisherInfo w i j = -(D.edgeCount i j : ℝ) * btlProb w i j * btlProb w j i / (n : ℝ) := by
  simp [fisherInfo_apply, hij]

/-- Diagonal entry of `ComparisonDesign.fisherInfo` as minus the sum of off-diagonal row entries. -/
theorem fisherInfo_apply_diag (w : Fin d → ℝ) (i : Fin d) :
    D.fisherInfo w i i = -∑ r ∈ Finset.univ.erase i, D.fisherInfo w i r := by
  rw [fisherInfo_apply]
  simp only [↓reduceIte]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [D.fisherInfo_apply_of_ne w (Ne.symm (Finset.ne_of_mem_erase hr))]
    ring

/-- The Fisher information matrix `D.fisherInfo w` is symmetric. -/
theorem isSymm_fisherInfo (w : Fin d → ℝ) : (D.fisherInfo w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fisherInfo_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, Ne.symm hij, ↓reduceIte, D.edgeCount_symm]
    ring

/-- The Fisher information matrix `D.fisherInfo w` is Hermitian. -/
theorem isHermitian_fisherInfo (w : Fin d → ℝ) : (D.fisherInfo w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (D.isSymm_fisherInfo w)

/-- The all-ones vector lies in the kernel of `D.fisherInfo w`. -/
theorem fisherInfo_mulVec_one (w : Fin d → ℝ) : D.fisherInfo w *ᵥ (1 : Fin d → ℝ) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), D.fisherInfo_apply_diag w i]
  ring

private lemma dotProduct_fisherInfo_bilinear_pairs (w u v : Fin d → ℝ) :
    u ⬝ᵥ (D.fisherInfo w *ᵥ v) = (1 / (2 * (n : ℝ))) * ∑ i : Fin d, ∑ j : Fin d,
      (D.edgeCount i j : ℝ) * btlProb w i j * btlProb w j i * (u i - u j) * (v i - v j) := by
  rw [dotProduct_weightedLaplacian_bilinear
    (fun i j ↦ (D.edgeCount i j : ℝ) * btlProb w i j * btlProb w j i / (n : ℝ))
    (fun i j ↦ by simp only [D.edgeCount_symm]; ring) (D.fisherInfo w) (fun i j ↦ by
      by_cases h : i = j
      · subst h
        simp only [fisherInfo_apply, ↓reduceIte, D.edgeCount_self, Nat.cast_zero, zero_mul,
          zero_div, sub_zero, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        ring
      · simp [fisherInfo_apply, h]; ring) u v]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_fisherInfo_mulVec_bilinear (w u v : Fin d → ℝ) :
    u ⬝ᵥ (D.fisherInfo w *ᵥ v) = (1 / (n : ℝ)) * ∑ k : Fin n, btlProb w (D.left k) (D.right k) *
      btlProb w (D.right k) (D.left k) * (u (D.left k) - u (D.right k)) *
        (v (D.left k) - v (D.right k)) := by
  rw [D.dotProduct_fisherInfo_bilinear_pairs w u v]
  have h := D.sum_indicator_ordered
    (fun i j ↦ btlProb w i j * btlProb w j i * (u i - u j) * (v i - v j)) (fun i j ↦ by ring)
  simp_rw [mul_assoc] at h ⊢
  rw [h]
  ring

/-- Quadratic form of `D.fisherInfo w` expressed as a sum over all item pairs. -/
theorem dotProduct_fisherInfo_mulVec_eq_sum_pairs (w x : Fin d → ℝ) :
    x ⬝ᵥ (D.fisherInfo w *ᵥ x) =
      (1 / (2 * (n : ℝ))) * ∑ i, ∑ j,
        (D.edgeCount i j : ℝ) * btlProb w i j * btlProb w j i * (x i - x j) ^ 2 := by
  rw [D.dotProduct_fisherInfo_bilinear_pairs w x x]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic form of `D.fisherInfo w` expressed as a sum over the `n` comparisons. -/
theorem dotProduct_fisherInfo_mulVec_eq_sum_matches (w x : Fin d → ℝ) :
    x ⬝ᵥ (D.fisherInfo w *ᵥ x) =
      (1 / (n : ℝ)) * ∑ k : Fin n, btlProb w (D.left k) (D.right k) *
        btlProb w (D.right k) (D.left k) * (x (D.left k) - x (D.right k)) ^ 2 := by
  rw [D.dotProduct_fisherInfo_mulVec_bilinear w x x]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The Fisher information matrix `D.fisherInfo w` is positive semidefinite. -/
theorem posSemidef_fisherInfo (w : Fin d → ℝ) : (D.fisherInfo w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (D.isHermitian_fisherInfo w) fun x ↦ ?_
  simp only [star_trivial, D.dotProduct_fisherInfo_mulVec_eq_sum_matches]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (btlProb_mul_swap_pos w _ _).le (sq_nonneg _))

/-- For a connected comparison graph with `0 < n`, `xᵀ I(w) x = 0` iff `x` is constant. -/
theorem dotProduct_fisherInfo_mulVec_eq_zero_iff (w : Fin d → ℝ) (hconn : D.graph.Connected)
    (hn : 0 < n) (x : Fin d → ℝ) : x ⬝ᵥ (D.fisherInfo w *ᵥ x) = 0 ↔ ∀ i j : Fin d, x i = x j := by
  rw [D.dotProduct_fisherInfo_mulVec_eq_sum_pairs, mul_eq_zero,
    or_iff_right (show (1 : ℝ) / (2 * (n : ℝ)) ≠ 0 by positivity)]
  refine ⟨fun h ↦ D.const_of_weighted_sq_sum_eq_zero hconn _ (fun a b ↦ mul_nonneg (mul_nonneg
      (Nat.cast_nonneg _) (btlProb_pos w a b).le) (btlProb_pos w b a).le)
    (fun a b hab ↦ mul_pos (mul_pos (Nat.cast_pos.mpr ((D.graph_adj a b).mp hab))
      (btlProb_pos w a b)) (btlProb_pos w b a)) (by simpa only [mul_assoc] using h),
    fun hconst ↦ Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hconst i j]⟩

/-- Directed win count: the number of comparisons under `y` in which item `i` defeated item `j`. -/
noncomputable def winCount (y : Fin n → ℝ) (i j : Fin d) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦
    (D.left k = i ∧ D.right k = j ∧ y k = 1) ∨
      (D.left k = j ∧ D.right k = i ∧ y k = -1)).card

/-- Definitional unfolding of `ComparisonDesign.winCount`. -/
theorem winCount_def (y : Fin n → ℝ) (i j : Fin d) :
    D.winCount y i j =
      (Finset.univ.filter fun k : Fin n ↦
        (D.left k = i ∧ D.right k = j ∧ y k = 1) ∨
          (D.left k = j ∧ D.right k = i ∧ y k = -1)).card := by rfl

private lemma winCount_self (y : Fin n → ℝ) (i : Fin d) : D.winCount y i i = 0 := by
  rw [winCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  rcases hk with ⟨hl, hr, _⟩ | ⟨hl, hr, _⟩ <;> exact D.ne_pair k (hl.trans hr.symm)

private lemma cast_winCount_eq_sum (y : Fin n → ℝ) (i j : Fin d) :
    (D.winCount y i j : ℝ) =
      ∑ k : Fin n, ((if D.left k = i ∧ D.right k = j ∧ y k = 1 then 1 else 0) +
        (if D.left k = j ∧ D.right k = i ∧ y k = -1 then 1 else 0)) := by
  rw [winCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := D.ne_pair k
  have := (by norm_num : (1 : ℝ) ≠ -1)
  split_ifs <;> norm_num
  all_goals grind

/-- For `±1`-valued outcomes `y`, opposite directed win counts sum to `D.edgeCount i j`. -/
theorem winCount_add_swap {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k = 1 ∨ y k = -1)
    (i j : Fin d) : D.winCount y i j + D.winCount y j i = D.edgeCount i j := by
  suffices h : (D.winCount y i j : ℝ) + (D.winCount y j i : ℝ) = (D.edgeCount i j : ℝ) from
    by exact_mod_cast h
  rw [D.cast_winCount_eq_sum, D.cast_winCount_eq_sum, D.cast_edgeCount_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have := D.ne_pair k
  have := (by norm_num : (1 : ℝ) ≠ -1)
  have := hy k
  split_ifs <;> norm_num
  all_goals grind

/-- Normalized BTL log-likelihood
$l(w) = -\frac{1}{n} \sum_{k=1}^n \log(1 + e^{-\langle w, X_k\rangle})$. -/
noncomputable def logLik (y : Fin n → ℝ) (w : Fin d → ℝ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ k : Fin n, Real.log (1 + Real.exp (-(w ⬝ᵥ D.comparisonVec y k)))

/-- Definitional unfolding of `ComparisonDesign.logLik`. -/
theorem logLik_def (y : Fin n → ℝ) (w : Fin d → ℝ) :
    D.logLik y w =
      -(1 / (n : ℝ)) * ∑ k : Fin n,
        Real.log (1 + Real.exp (-(w ⬝ᵥ D.comparisonVec y k))) := by rfl

/-- The normalized log-likelihood `D.logLik y` is continuous on `Fin d → ℝ`. -/
theorem continuous_logLik (y : Fin n → ℝ) : Continuous (D.logLik y) := by
  rw [show D.logLik y = fun w ↦ -(1 / (n : ℝ)) * ∑ k : Fin n,
      Real.log (1 + Real.exp (-(y k * (w (D.left k) - w (D.right k))))) by
    funext w
    simp [logLik_def, D.dotProduct_comparisonVec]]
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ Continuous.log ?_ fun _ ↦
    by positivity)
  exact continuous_const.add (Real.continuous_exp.comp
    (Continuous.neg (continuous_const.mul ((continuous_apply _).sub (continuous_apply _)))))

/-- Pairwise win-count representation of the normalized log-likelihood. -/
theorem logLik_eq_sum_winCount {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k = 1 ∨ y k = -1)
    (w : Fin d → ℝ) :
    D.logLik y w = -(1 / (n : ℝ)) * ∑ i : Fin d, ∑ j : Fin d,
      if j < i then (D.winCount y i j : ℝ) * Real.log (1 + Real.exp (w j - w i)) +
        (D.winCount y j i : ℝ) * Real.log (1 + Real.exp (w i - w j)) else 0 := by
  let g := fun i j : Fin d ↦ (D.winCount y i j : ℝ) * Real.log (1 + Real.exp (w j - w i))
  have htri : ∑ i, ∑ j, (if j < i then g i j + g j i else 0) = ∑ i, ∑ j, g i j := by
    simp_rw [show ∀ i j, (if j < i then g i j + g j i else 0) = (if j < i then g i j else 0) +
      (if j < i then g j i else 0) from fun _ _ ↦ by split_ifs <;> ring, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ if j < i then g j i else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with h | rfl | h <;>
      [simp [h, asymm h]; simp [g, D.winCount_self]; simp [h, asymm h]]
  change D.logLik y w = -(1 / (n : ℝ)) * ∑ i, ∑ j, if j < i then g i j + g j i else 0
  rw [htri, logLik_def]
  congr 1
  simp_rw [g, D.cast_winCount_eq_sum, Finset.sum_mul]
  rw [sum_comm3]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases hy k with hk | hk
  · norm_num [hk, D.dotProduct_comparisonVec]
    simp [sum_pair_ite]
  · norm_num [hk, D.dotProduct_comparisonVec]
    rw [Finset.sum_comm]
    simpa only [and_comm, neg_sub] using
      (sum_pair_ite (a := D.left k) (b := D.right k)
        fun j i ↦ Real.log (1 + Real.exp (w j - w i))).symm

/-- Expected normalized log-likelihood $l^*(w)$ under ground-truth score `w_star`. -/
noncomputable def expLogLik (w_star w : Fin d → ℝ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ k : Fin n,
    (btlProb w_star (D.left k) (D.right k) *
        Real.log (1 + Real.exp (w (D.right k) - w (D.left k))) +
     btlProb w_star (D.right k) (D.left k) *
        Real.log (1 + Real.exp (w (D.left k) - w (D.right k))))

/-- Definitional unfolding of `ComparisonDesign.expLogLik`. -/
theorem expLogLik_def (w_star w : Fin d → ℝ) :
    D.expLogLik w_star w =
      -(1 / (n : ℝ)) * ∑ k : Fin n,
        (btlProb w_star (D.left k) (D.right k) *
            Real.log (1 + Real.exp (w (D.right k) - w (D.left k))) +
         btlProb w_star (D.right k) (D.left k) *
            Real.log (1 + Real.exp (w (D.left k) - w (D.right k)))) := by rfl

/-- Score vector $\nabla l(w) \in \mathbb{R}^d$ of the normalized BTL log-likelihood. -/
noncomputable def scoreVec (y : Fin n → ℝ) (w : Fin d → ℝ) (i : Fin d) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n,
    ((1 + y k) / 2 - btlProb w (D.left k) (D.right k)) *
      ((if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0))

/-- Definitional unfolding of `ComparisonDesign.scoreVec`. -/
theorem scoreVec_def (y : Fin n → ℝ) (w : Fin d → ℝ) (i : Fin d) :
    D.scoreVec y w i =
      (1 / (n : ℝ)) * ∑ k : Fin n,
        ((1 + y k) / 2 - btlProb w (D.left k) (D.right k)) *
          ((if D.left k = i then 1 else 0) - (if D.right k = i then 1 else 0)) := by rfl

/-- The coordinates of the score vector `D.scoreVec y w` sum to `0`. -/
theorem sum_scoreVec_eq_zero (y : Fin n → ℝ) (w : Fin d → ℝ) : ∑ i, D.scoreVec y w i = 0 := by
  simp_rw [scoreVec_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [show ∀ k : Fin n, ∑ i : Fin d, ((1 + y k) / 2 - btlProb w (D.left k) (D.right k)) *
    ((if D.left k = i then (1 : ℝ) else 0) - (if D.right k = i then 1 else 0)) = 0 from fun k ↦ by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp]

/-- Pairwise win-count representation of the score vector. -/
theorem scoreVec_eq_sum_winCount {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k = 1 ∨ y k = -1)
    (w : Fin d → ℝ) (i : Fin d) :
    D.scoreVec y w i = (1 / (n : ℝ)) * ∑ j ∈ Finset.univ.erase i,
      ((D.winCount y i j : ℝ) - (D.edgeCount i j : ℝ) * btlProb w i j) := by
  rw [show ∑ j ∈ Finset.univ.erase i, ((D.winCount y i j : ℝ) -
      (D.edgeCount i j : ℝ) * btlProb w i j) =
      ∑ j, ((D.winCount y i j : ℝ) - (D.edgeCount i j : ℝ) * btlProb w i j) by
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
                simp only [D.winCount_self, D.edgeCount_self, Nat.cast_zero, zero_mul, sub_zero,
                  zero_add], scoreVec_def]
  congr 1
  simp_rw [D.cast_winCount_eq_sum, D.cast_edgeCount_eq_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rcases hy k with hk | hk <;>
    [simp_rw [hk, show ((1 : ℝ) = -1) = False by norm_num];
     simp_rw [hk, show ((-1 : ℝ) = 1) = False by norm_num]]
  all_goals by_cases hl : D.left k = i <;> by_cases hr : D.right k = i <;>
    [exact absurd (hl.trans hr.symm) (D.ne_pair k); simp [hl, hr];
      (simp [hl, hr]; linarith [btlProb_add_swap w i (D.left k)]); simp [hl, hr]]

private lemma dotProduct_scoreVec_eq_sum (y : Fin n → ℝ) (w u : Fin d → ℝ) :
    u ⬝ᵥ D.scoreVec y w = (1 / (n : ℝ)) * ∑ k : Fin n,
      ((1 + y k) / 2 - btlProb w (D.left k) (D.right k)) * (u (D.left k) - u (D.right k)) := by
  simp only [dotProduct, scoreVec_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma hasDerivAt_btlProb (w v : Fin d → ℝ) (i j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ btlProb (w + s • v) i j)
      (btlProb w i j * btlProb w j i * (v i - v j)) 0 := by
  let a : ℝ := w j - w i
  let b : ℝ := v i - v j
  simp_rw [show ∀ s : ℝ, btlProb (w + s • v) i j = (1 + Real.exp (a + -b * s))⁻¹ from fun s ↦ by
    rw [btlProb_eq_inv_one_add_exp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    congr 3
    ring]
  have hlin : HasDerivAt (fun s : ℝ ↦ a + -b * s) (-b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-b)).const_add a
  convert (show HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (a + -b * s)) (Real.exp a * -b) 0 by
      simpa using hlin.exp.const_add 1).inv (by simp only [mul_zero, add_zero]; positivity) using 1
  simp only [mul_zero, add_zero]
  rw [btlProb_eq_inv_one_add_exp, btlProb_eq_inv_one_add_exp,
    show w i - w j = -a by dsimp [a]; ring, Real.exp_neg]
  field_simp [(Real.exp_pos a).ne', (show (0 : ℝ) < 1 + Real.exp a by positivity).ne',
    (show (0 : ℝ) < 1 + (Real.exp a)⁻¹ by positivity).ne']
  ring

private lemma hasDerivAt_log_one_add_exp (w v : Fin d → ℝ) (a b : Fin d) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp ((w + s • v) b - (w + s • v) a)))
      (-(btlProb w b a * (v a - v b))) 0 := by
  simp_rw [show ∀ s : ℝ, Real.log (1 + Real.exp ((w + s • v) b - (w + s • v) a)) =
    -Real.log (btlProb (w + s • v) a b) from fun _ ↦ by
      rw [btlProb_eq_inv_one_add_exp, Real.log_inv, neg_neg]]
  convert ((hasDerivAt_btlProb w v a b).log (btlProb_pos _ a b).ne').neg using 1
  simp only [zero_smul, add_zero]
  field_simp [(btlProb_pos w a b).ne']

/-- Directional first derivative of the normalized log-likelihood at `s = 0`. -/
theorem hasDerivAt_logLik {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k = 1 ∨ y k = -1)
    (w v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ D.logLik y (w + s • v)) (v ⬝ᵥ D.scoreVec y w) 0 := by
  have hterm : ∀ k : Fin n, HasDerivAt
      (fun s : ℝ ↦ Real.log (1 + Real.exp (-((w + s • v) ⬝ᵥ D.comparisonVec y k))))
      (-(((1 + y k) / 2 - btlProb w (D.left k) (D.right k)) *
        (v (D.left k) - v (D.right k)))) 0 := fun k ↦ by
    simp_rw [D.dotProduct_comparisonVec]
    rcases hy k with hk | hk <;> simp_rw [hk]
    · simp_rw [one_mul, neg_sub]
      convert hasDerivAt_log_one_add_exp w v (D.left k) (D.right k) using 1
      rw [show (1 + 1) / 2 - btlProb w (D.left k) (D.right k) =
        btlProb w (D.right k) (D.left k) by linarith [btlProb_add_swap w (D.left k) (D.right k)]]
    · simp_rw [neg_one_mul, neg_neg]
      convert hasDerivAt_log_one_add_exp w v (D.right k) (D.left k) using 1
      ring
  have hsum := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).const_mul (-(1 / (n : ℝ)))
  simp_rw [← D.logLik_def] at hsum
  convert hsum using 1
  rw [D.dotProduct_scoreVec_eq_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Directional derivative of the negative score equals the Fisher information bilinear form. -/
theorem hasDerivAt_neg_scoreVec (y : Fin n → ℝ) (w u v : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(u ⬝ᵥ D.scoreVec y (w + s • v))) (u ⬝ᵥ (D.fisherInfo w *ᵥ v)) 0 := by
  simp_rw [show ∀ s : ℝ, -(u ⬝ᵥ D.scoreVec y (w + s • v)) = (1 / (n : ℝ)) * ∑ k : Fin n,
      (btlProb (w + s • v) (D.left k) (D.right k) - (1 + y k) / 2) *
        (u (D.left k) - u (D.right k)) from fun s ↦ by
    rw [D.dotProduct_scoreVec_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hterm : ∀ k : Fin n, HasDerivAt (fun s : ℝ ↦
      (btlProb (w + s • v) (D.left k) (D.right k) - (1 + y k) / 2) * (u (D.left k) - u (D.right k)))
      (btlProb w (D.left k) (D.right k) * btlProb w (D.right k) (D.left k) *
        (u (D.left k) - u (D.right k)) * (v (D.left k) - v (D.right k))) 0 := fun k ↦ by
    convert ((hasDerivAt_btlProb w v (D.left k) (D.right k)).sub_const
      ((1 + y k) / 2)).mul_const (u (D.left k) - u (D.right k)) using 1
    ring
  have hsum := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).const_mul (1 / (n : ℝ))
  rwa [← D.dotProduct_fisherInfo_mulVec_bilinear w u v] at hsum

/-- `w` is a maximum likelihood estimator (MLE) for observed outcomes `y` if `∑ i, w i = 0` and
`w` maximizes `D.logLik y` over all mean-zero score vectors. -/
def IsMLE (y : Fin n → ℝ) (w : Fin d → ℝ) : Prop :=
  (∑ i : Fin d, w i = 0) ∧ ∀ w' : Fin d → ℝ, ∑ i : Fin d, w' i = 0 → D.logLik y w' ≤ D.logLik y w

/-- Characterization of `ComparisonDesign.IsMLE`. -/
@[simp]
theorem isMLE_iff (y : Fin n → ℝ) (w : Fin d → ℝ) :
    D.IsMLE y w ↔
      (∑ i : Fin d, w i = 0) ∧
        ∀ w' : Fin d → ℝ, ∑ i : Fin d, w' i = 0 → D.logLik y w' ≤ D.logLik y w := by rfl

/-- Definitional alias for `ComparisonDesign.isMLE_iff`. -/
theorem isMLE_def (y : Fin n → ℝ) (w : Fin d → ℝ) :
    D.IsMLE y w ↔
      (∑ i : Fin d, w i = 0) ∧
        ∀ w' : Fin d → ℝ, ∑ i : Fin d, w' i = 0 → D.logLik y w' ≤ D.logLik y w := by rfl

/-- First-order optimality: for `±1`-valued `y`, any mean-zero MLE satisfies `scoreVec = 0`. -/
theorem scoreVec_eq_zero_of_isMLE {y : Fin n → ℝ} (hy : ∀ k : Fin n, y k = 1 ∨ y k = -1)
    {w_hat : Fin d → ℝ} (hw : D.IsMLE y w_hat) : D.scoreVec y w_hat = 0 := by
  rw [D.isMLE_iff] at hw
  have hloc : IsLocalMax (fun s : ℝ ↦ D.logLik y (w_hat + s • D.scoreVec y w_hat)) 0 :=
    Filter.Eventually.of_forall fun s ↦ by
      simpa only [zero_smul, add_zero] using
        hw.2 _ (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw.1, D.sum_scoreVec_eq_zero])
  have h0 := hloc.hasDerivAt_eq_zero (D.hasDerivAt_logLik hy w_hat _)
  ext i
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_self_nonneg (D.scoreVec y w_hat j)).mp h0 i (Finset.mem_univ i))

/-- Existence of a mean-zero maximum likelihood estimator for observed outcomes `y`. -/
def ExistsMLE (y : Fin n → ℝ) : Prop := ∃ w : Fin d → ℝ, D.IsMLE y w

/-- Characterization of `ComparisonDesign.ExistsMLE`. -/
@[simp]
theorem existsMLE_iff (y : Fin n → ℝ) : D.ExistsMLE y ↔ ∃ w : Fin d → ℝ, D.IsMLE y w := by rfl

/-- Definitional alias for `ComparisonDesign.existsMLE_iff`. -/
theorem existsMLE_def (y : Fin n → ℝ) : D.ExistsMLE y ↔ ∃ w : Fin d → ℝ, D.IsMLE y w := by rfl

/-- Directed win relation: item `i` defeated item `j` in at least one comparison under `y`. -/
def Wins (y : Fin n → ℝ) (i j : Fin d) : Prop :=
  ∃ k : Fin n,
    (D.left k = i ∧ D.right k = j ∧ y k = 1) ∨ (D.left k = j ∧ D.right k = i ∧ y k = -1)

/-- Characterization of `ComparisonDesign.Wins`. -/
@[simp]
theorem wins_iff (y : Fin n → ℝ) (i j : Fin d) :
    D.Wins y i j ↔ ∃ k : Fin n,
      (D.left k = i ∧ D.right k = j ∧ y k = 1) ∨
        (D.left k = j ∧ D.right k = i ∧ y k = -1) := by rfl

/-- Definitional alias for `ComparisonDesign.wins_iff`. -/
theorem wins_def (y : Fin n → ℝ) (i j : Fin d) :
    D.Wins y i j ↔ ∃ k : Fin n,
      (D.left k = i ∧ D.right k = j ∧ y k = 1) ∨
        (D.left k = j ∧ D.right k = i ∧ y k = -1) := by rfl

/-- Ford's existence condition: in every partition of `Fin d` into two nonempty subsets `I` and
`Iᶜ`, some item in `I` has beaten an item in `Iᶜ`. -/
def SatisfiesFordCondition (y : Fin n → ℝ) : Prop :=
  ∀ I : Finset (Fin d), I.Nonempty → Iᶜ.Nonempty → ∃ i ∈ I, ∃ j ∈ Iᶜ, D.Wins y i j

/-- Characterization of `ComparisonDesign.SatisfiesFordCondition`. -/
@[simp]
theorem satisfiesFordCondition_iff (y : Fin n → ℝ) :
    D.SatisfiesFordCondition y ↔
      ∀ I : Finset (Fin d), I.Nonempty → Iᶜ.Nonempty → ∃ i ∈ I, ∃ j ∈ Iᶜ, D.Wins y i j := by rfl

/-- Definitional alias for `ComparisonDesign.satisfiesFordCondition_iff`. -/
theorem satisfiesFordCondition_def (y : Fin n → ℝ) :
    D.SatisfiesFordCondition y ↔
      ∀ I : Finset (Fin d), I.Nonempty → Iᶜ.Nonempty → ∃ i ∈ I, ∃ j ∈ Iᶜ, D.Wins y i j := by rfl

/-- Equivalence between Ford's partition condition and strong connectivity of `D.Wins y`. -/
theorem satisfiesFordCondition_iff_stronglyConnected (y : Fin n → ℝ) :
    D.SatisfiesFordCondition y ↔ ∀ i j : Fin d, Relation.ReflTransGen (D.Wins y) i j := by
  classical
  rw [D.satisfiesFordCondition_iff]
  refine ⟨fun hford i j ↦ ?_, fun hsc I ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
  · let R : Finset (Fin d) := Finset.univ.filter fun u ↦ Relation.ReflTransGen (D.Wins y) i u
    by_contra hnot
    obtain ⟨u, hu, v, hv, huv⟩ := hford R
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Relation.ReflTransGen.refl⟩⟩
      ⟨j, by simp [R, hnot]⟩
    exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 huv⟩)
  · have hstep : ∀ b, Relation.ReflTransGen (D.Wins y) i b → b ∈ Iᶜ → ∃ u ∈ I, ∃ v ∈ Iᶜ,
        D.Wins y u v := fun b hab ↦ by
      induction hab with
      | refl => exact fun hic ↦ absurd hi (Finset.mem_compl.mp hic)
      | @tail b c _ hbc ih =>
        exact fun hc ↦ if hb : b ∈ I then ⟨b, hb, c, hc, hbc⟩ else ih (Finset.mem_compl.mpr hb)
    exact hstep j (hsc i j) hj

/-- Probabilistic specification of the BTL model: `Y : Fin n → Ω → ℝ` are independent `±1`-valued
random variables under `P`, with `P(Y_k = 1) = btlProb w_star (left k) (right k)`. -/
def IsBTLModel {Ω : Type*} [MeasurableSpace Ω] (D : ComparisonDesign d n)
    (w_star : Fin d → ℝ) (Y : Fin n → Ω → ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    iIndepFun Y P ∧
    (∀ k : Fin n, Measurable (Y k)) ∧
    (∀ k : Fin n, ∀ ω : Ω, Y k ω = 1 ∨ Y k ω = -1) ∧
    ∀ k : Fin n, P {ω | Y k ω = 1} = ENNReal.ofReal (btlProb w_star (D.left k) (D.right k))

/-- Characterization of `ComparisonDesign.IsBTLModel`. -/
@[simp]
theorem isBTLModel_iff {Ω : Type*} [MeasurableSpace Ω]
    (w_star : Fin d → ℝ) (Y : Fin n → Ω → ℝ) (P : Measure Ω) :
    D.IsBTLModel w_star Y P ↔
      IsProbabilityMeasure P ∧
        iIndepFun Y P ∧
        (∀ k : Fin n, Measurable (Y k)) ∧
        (∀ k : Fin n, ∀ ω : Ω, Y k ω = 1 ∨ Y k ω = -1) ∧
        ∀ k : Fin n,
          P {ω | Y k ω = 1} = ENNReal.ofReal (btlProb w_star (D.left k) (D.right k)) := by
  rfl

/-- Definitional alias for `ComparisonDesign.isBTLModel_iff`. -/
theorem isBTLModel_def {Ω : Type*} [MeasurableSpace Ω]
    (w_star : Fin d → ℝ) (Y : Fin n → Ω → ℝ) (P : Measure Ω) :
    D.IsBTLModel w_star Y P ↔
      IsProbabilityMeasure P ∧
        iIndepFun Y P ∧
        (∀ k : Fin n, Measurable (Y k)) ∧
        (∀ k : Fin n, ∀ ω : Ω, Y k ω = 1 ∨ Y k ω = -1) ∧
        ∀ k : Fin n,
          P {ω | Y k ω = 1} = ENNReal.ofReal (btlProb w_star (D.left k) (D.right k)) := by
  rfl

end LikelihoodAndFisher

section BTLModelMoments

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {D : ComparisonDesign d n}
  {w_star : Fin d → ℝ} {Y : Fin n → Ω → ℝ} {P : Measure Ω}

/-- Under `IsBTLModel`, `P` is a probability measure. -/
theorem IsBTLModel.isProb (h : D.IsBTLModel w_star Y P) : IsProbabilityMeasure P := h.1

/-- Under `IsBTLModel`, the comparison outcomes `Y` are mutually independent under `P`. -/
theorem IsBTLModel.indep (h : D.IsBTLModel w_star Y P) : iIndepFun Y P := h.2.1

/-- Under `IsBTLModel`, each comparison outcome `Y k` is measurable. -/
theorem IsBTLModel.measurable (h : D.IsBTLModel w_star Y P) : ∀ k : Fin n, Measurable (Y k) :=
  h.2.2.1

/-- Under `IsBTLModel`, each comparison outcome `Y k ω` takes values in `{-1, 1}`. -/
theorem IsBTLModel.mem_pm_one (h : D.IsBTLModel w_star Y P) :
    ∀ k : Fin n, ∀ ω : Ω, Y k ω = 1 ∨ Y k ω = -1 := h.2.2.2.1

/-- Under `IsBTLModel`, each comparison outcome equals `1` with the BTL winning probability. -/
theorem IsBTLModel.prob_one (h : D.IsBTLModel w_star Y P) :
    ∀ k : Fin n, P {ω | Y k ω = 1} = ENNReal.ofReal (btlProb w_star (D.left k) (D.right k)) :=
  h.2.2.2.2

/-- Under `IsBTLModel`, each comparison outcome equals `-1` with probability `p_{j_k, i_k}`. -/
theorem IsBTLModel.prob_neg_one (h : D.IsBTLModel w_star Y P) (k : Fin n) :
    P {ω | Y k ω = -1} = ENNReal.ofReal (btlProb w_star (D.right k) (D.left k)) := by
  have : IsProbabilityMeasure P := h.isProb
  have hm : MeasurableSet {ω | Y k ω = 1} := (h.measurable k) (measurableSet_singleton 1)
  rw [show {ω | Y k ω = -1} = ({ω | Y k ω = 1})ᶜ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rcases h.mem_pm_one k ω with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num,
    prob_compl_eq_one_sub hm, h.prob_one k, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (btlProb_pos w_star _ _).le]
  congr 1
  linarith [btlProb_add_swap w_star (D.left k) (D.right k)]

private lemma IsBTLModel.integral_two_point (h : D.IsBTLModel w_star Y P) (k : Fin n)
    (f : ℝ → ℝ) : Integrable (fun ω ↦ f (Y k ω)) P ∧ ∫ ω, f (Y k ω) ∂P =
      btlProb w_star (D.left k) (D.right k) * f 1 +
        btlProb w_star (D.right k) (D.left k) * f (-1) := by
  have : IsProbabilityMeasure P := h.isProb
  let s : Set Ω := {ω | Y k ω = 1}
  have hs : MeasurableSet s := (h.measurable k) (measurableSet_singleton 1)
  have hsc : sᶜ = {ω | Y k ω = -1} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, s]
    rcases h.mem_pm_one k ω with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hfun : (fun ω ↦ f (Y k ω)) = fun ω ↦ s.indicator (fun _ ↦ f 1) ω +
      sᶜ.indicator (fun _ ↦ f (-1)) ω := by
    funext ω
    rcases h.mem_pm_one k ω with h1 | hm1 <;>
      [simp [s, h1]; simp [s, hm1, show (-1 : ℝ) ≠ 1 by norm_num]]
  have hi1 : Integrable _ P := (integrable_const (f 1)).indicator hs
  have hi2 : Integrable _ P := (integrable_const (f (-1))).indicator hs.compl
  refine ⟨hfun ▸ hi1.add hi2, ?_⟩
  rw [hfun, integral_add hi1 hi2, integral_indicator_const _ hs,
    integral_indicator_const _ hs.compl, smul_eq_mul, smul_eq_mul, Measure.real, h.prob_one k,
    Measure.real, hsc, h.prob_neg_one k, ENNReal.toReal_ofReal (btlProb_pos w_star _ _).le,
    ENNReal.toReal_ofReal (btlProb_pos w_star _ _).le]

/-- Under `IsBTLModel`, `(1 + Y k) / 2 - p_{i_k, j_k}` has mean `0`. -/
theorem IsBTLModel.integral_centered (h : D.IsBTLModel w_star Y P) (k : Fin n) :
    ∫ ω, ((1 + Y k ω) / 2 - btlProb w_star (D.left k) (D.right k)) ∂P = 0 := by
  rw [(h.integral_two_point k fun y ↦ (1 + y) / 2 - btlProb w_star (D.left k) (D.right k)).2,
    show btlProb w_star (D.right k) (D.left k) = 1 - btlProb w_star (D.left k) (D.right k) by
      linarith [btlProb_add_swap w_star (D.left k) (D.right k)]]
  ring

/-- Under `IsBTLModel`, `(1 + Y k) / 2 - p_{i_k, j_k}` has variance `p_{i_k, j_k} p_{j_k, i_k}`. -/
theorem IsBTLModel.integral_sq_centered (h : D.IsBTLModel w_star Y P) (k : Fin n) :
    ∫ ω, ((1 + Y k ω) / 2 - btlProb w_star (D.left k) (D.right k)) ^ 2 ∂P =
      btlProb w_star (D.left k) (D.right k) * btlProb w_star (D.right k) (D.left k) := by
  rw [(h.integral_two_point k fun y ↦ ((1 + y) / 2 - btlProb w_star (D.left k) (D.right k)) ^ 2).2,
    show btlProb w_star (D.right k) (D.left k) = 1 - btlProb w_star (D.left k) (D.right k) by
      linarith [btlProb_add_swap w_star (D.left k) (D.right k)]]
  ring

/-- Under `IsBTLModel`, the expected normalized log-likelihood equals `D.expLogLik w_star w`. -/
theorem IsBTLModel.integral_logLik_eq_expLogLik (h : D.IsBTLModel w_star Y P) (w : Fin d → ℝ) :
    ∫ ω, D.logLik (fun k ↦ Y k ω) w ∂P = D.expLogLik w_star w := by
  let fk := fun (k : Fin n) (y : ℝ) ↦
    Real.log (1 + Real.exp (-(y * (w (D.left k) - w (D.right k)))))
  rw [show (fun ω ↦ D.logLik (fun k ↦ Y k ω) w) =
      fun ω ↦ -(1 / (n : ℝ)) * ∑ k : Fin n, fk k (Y k ω) by
    funext ω
    simp [logLik_def, D.dotProduct_comparisonVec, fk],
    integral_const_mul, integral_finsetSum _ fun k _ ↦ (h.integral_two_point k (fk k)).1,
    expLogLik_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(h.integral_two_point k (fk k)).2]
  simp only [fk, one_mul, neg_one_mul, neg_sub]

end BTLModelMoments

section ProductWitness

variable {d n : ℕ} (D : ComparisonDesign d n)

/-- Canonical product-space BTL probability model witness on `Ω = Fin n → Bool`. -/
theorem exists_isBTLModel (w_star : Fin d → ℝ) :
    ∃ (P : Measure (Fin n → Bool)) (Y : Fin n → (Fin n → Bool) → ℝ), D.IsBTLModel w_star Y P := by
  let μ : Fin n → Measure Bool := fun k ↦
    ENNReal.ofReal (btlProb w_star (D.left k) (D.right k)) • Measure.dirac true +
    ENNReal.ofReal (btlProb w_star (D.right k) (D.left k)) • Measure.dirac false
  have _ : ∀ k : Fin n, IsProbabilityMeasure (μ k) := fun k ↦ ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ← ENNReal.ofReal_add
        (btlProb_pos w_star _ _).le (btlProb_pos w_star _ _).le, btlProb_add_swap,
      ENNReal.ofReal_one]⟩
  let X : Bool → ℝ := fun b ↦ if b then 1 else -1
  refine ⟨Measure.pi μ, fun k ω ↦ X (ω k), inferInstance,
    iIndepFun_pi fun _ ↦ (measurable_of_finite X).aemeasurable,
    fun k ↦ (measurable_of_finite X).comp (measurable_pi_apply k),
    fun k ω ↦ by cases h : ω k <;> simp [X, h], fun k ↦ ?_⟩
  rw [show {ω : Fin n → Bool | X (ω k) = 1} = (fun ω : Fin n → Bool ↦ ω k) ⁻¹' {true} by
    ext ω
    cases h : ω k <;> norm_num [X, h],
    (measurePreserving_eval μ k).measure_preimage (measurableSet_singleton true).nullMeasurableSet]
  simp [μ, Measure.dirac_apply' _ (measurableSet_singleton true)]

end ProductWitness

section NonVacuityWitness

/-- Concrete unconditional non-vacuity witness on `2` items and `2` comparisons: a connected
comparison design `D`, outcome vector `y` satisfying Ford's condition and admitting a mean-zero MLE,
and a BTL probability model `(P, Y)` at zero score vector `0`. -/
theorem exists_connected_isBTLModel_witness :
    ∃ (D : ComparisonDesign 2 2) (y : Fin 2 → ℝ) (P : Measure (Fin 2 → Bool))
      (Y : Fin 2 → (Fin 2 → Bool) → ℝ),
      D.graph.Connected ∧ D.SatisfiesFordCondition y ∧ D.ExistsMLE y ∧ D.IsBTLModel 0 Y P := by
  let D : ComparisonDesign 2 2 :=
    { left := fun _ ↦ 0
      right := fun _ ↦ 1
      ne_pair := fun _ ↦ Fin.zero_ne_one }
  let y : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else -1
  have hconn : D.graph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ((D.graph_adj 0 1).mpr (Finset.card_pos.mpr ⟨0, by simp [D]⟩))
  have hford : D.SatisfiesFordCondition y := by
    rw [D.satisfiesFordCondition_iff]
    intro I hI hIc
    have h01 : D.Wins y 0 1 := ⟨0, Or.inl ⟨rfl, rfl, by simp [y]⟩⟩
    have h10 : D.Wins y 1 0 := ⟨1, Or.inr ⟨rfl, rfl, by simp [y]⟩⟩
    by_cases h0 : (0 : Fin 2) ∈ I
    · obtain ⟨j, hj⟩ := hIc
      fin_cases j
      · exact absurd h0 (Finset.mem_compl.mp hj)
      · exact ⟨0, h0, 1, hj, h01⟩
    · obtain ⟨i, hi⟩ := hI
      fin_cases i
      · exact absurd hi h0
      · exact ⟨1, hi, 0, Finset.mem_compl.mpr h0, h10⟩
  have hmle : D.ExistsMLE y := by
    refine ⟨0, (D.isMLE_iff y 0).mpr ⟨by simp, fun w' _ ↦ ?_⟩⟩
    rw [logLik_def, logLik_def]
    refine mul_le_mul_of_nonpos_left ?_ (by norm_num)
    simp only [Fin.sum_univ_two, D.dotProduct_comparisonVec]
    simp only [D, y, ↓reduceIte, one_mul, Fin.isValue, Fin.reduceEq, neg_one_mul, neg_neg,
      Pi.zero_apply, sub_self, mul_zero, neg_zero, Real.exp_zero, one_add_one_eq_two]
    set t : ℝ := w' 0 - w' 1
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have hexp : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hsq : (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 =
        Real.exp t + Real.exp (-t) - 2 := by
      have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith [show (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 =
        Real.exp (t / 2) * Real.exp (t / 2) - 2 * (Real.exp (t / 2) * Real.exp (-(t / 2))) +
          Real.exp (-(t / 2)) * Real.exp (-(t / 2)) by ring]
    nlinarith [sq_nonneg (Real.exp (t / 2) - Real.exp (-(t / 2)))]
  obtain ⟨P, Y, hBTL⟩ := D.exists_isBTLModel 0
  exact ⟨D, y, P, Y, hconn, hford, hmle, hBTL⟩

end NonVacuityWitness

end ComparisonDesign

end Statistics
