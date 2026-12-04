/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Optimization.QuadraticAssignment

/-!
# Discrete Dirichlet Seminorm Energy and Quadratic Assignment Reduction

This module develops the discrete Dirichlet seminorm energy of scalar profiles rearranged along
permutations over weighted graphs and establishes its exact reduction on symmetric regular weighted
graphs to Lawler's four-index and Koopmans–Beckmann's two-matrix Quadratic Assignment Problems, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete Dirichlet seminorm energy and optimality**: the discrete Dirichlet energy
   `PaperLib.Optimization.Combinatorial.discreteDirichletEnergy` and optimality predicate
   `PaperLib.Optimization.Combinatorial.IsDiscreteDirichletMin` along permutations
   $\sigma \in \mathfrak{S}_n$, together with linearity and monotonicity in edge weights,
   constant-shift invariance, quadratic homogeneity in the scalar profile, direct Koopmans–Beckmann
   representation against squared profile differences, finite-infimum attainment, and reindexing
   invariance.
2. **Exact reduction on symmetric regular weighted graphs**: the symmetric edge-weight expansion
   `PaperLib.Optimization.Combinatorial.discreteDirichletEnergy_eq_sub_of_symm`, permutation
   invariance of the degree-weighted squared-norm sum
   `PaperLib.Optimization.Combinatorial.sum_rowSum_mul_sq_comp_perm` on regular weighted graphs, and
   exact objective, optimal-value, and minimizer reductions to Lawler and Koopmans–Beckmann QAP
   (`PaperLib.Optimization.Combinatorial.sInf_range_discreteDirichletEnergy_eq` and
   `PaperLib.Optimization.Combinatorial.isDiscreteDirichletMin_iff_isQuadAssignmentMin`).
3. **Four-cycle ($C_4$) extremizers and non-regular counterexample**: the symmetric $2$-regular
   $4$-cycle weight kernel `PaperLib.Optimization.Combinatorial.c4Weight` and balanced signal
   `PaperLib.Optimization.Combinatorial.c4Signal` on `Fin 4`, furnishing explicit nontrivial
   positive and negative optimality results, together with the two-point diagonal kernel
   `PaperLib.Optimization.Combinatorial.fin2DiagWeight` and signal
   `PaperLib.Optimization.Combinatorial.fin2DiagSignal` showing that constant row sum is
   indispensable for the QAP reduction.

## Main definitions

* `PaperLib.Optimization.Combinatorial.discreteDirichletEnergy`: discrete Dirichlet seminorm
  energy $\frac{1}{2} \sum_{i, k} w(i, k) (a(\sigma(i)) - a(\sigma(k)))^2$.
* `PaperLib.Optimization.Combinatorial.IsDiscreteDirichletMin`: permutation optimality predicate
  for `discreteDirichletEnergy`.
* `PaperLib.Optimization.Combinatorial.c4Weight`,
  `PaperLib.Optimization.Combinatorial.c4Signal`: symmetric $2$-regular $4$-cycle adjacency kernel
  and balanced $\{0, 1\}$-valued signal on `Fin 4`.
* `PaperLib.Optimization.Combinatorial.fin2DiagWeight`,
  `PaperLib.Optimization.Combinatorial.fin2DiagSignal`: symmetric non-regular diagonal weight
  kernel and coordinate signal on `Fin 2`.

## Main results

* `PaperLib.Optimization.Combinatorial.discreteDirichletEnergy_eq_half_koopmansBeckmannCost`,
  `PaperLib.Optimization.Combinatorial.exists_discreteDirichletEnergy_eq_sInf`,
  `PaperLib.Optimization.Combinatorial.isDiscreteDirichletMin_iff_energy_eq_sInf`,
  `PaperLib.Optimization.Combinatorial.exists_isDiscreteDirichletMin`,
  `PaperLib.Optimization.Combinatorial.discreteDirichletEnergy_reindex`,
  `PaperLib.Optimization.Combinatorial.isDiscreteDirichletMin_reindex_iff`: general
  Koopmans–Beckmann representation, attainment, infimum characterization, and reindexing invariance.
* `PaperLib.Optimization.Combinatorial.discreteDirichletEnergy_eq_sub_of_symm`,
  `PaperLib.Optimization.Combinatorial.sum_rowSum_mul_sq_comp_perm`,
  `discreteDirichletEnergy_eq_deg_mul_sum_sq_add_quadAssignmentCost`,
  `discreteDirichletEnergy_eq_deg_mul_sum_sq_sub_koopmansBeckmannCost`,
  `PaperLib.Optimization.Combinatorial.sInf_range_discreteDirichletEnergy_eq`,
  `discreteDirichletEnergy_eq_sInf_iff_quadAssignmentCost_eq_min`,
  `PaperLib.Optimization.Combinatorial.isDiscreteDirichletMin_iff_isQuadAssignmentMin`: symmetric
  expansion, regular-graph degree-sum invariance, and exact QAP reduction.
* `PaperLib.Optimization.Combinatorial.sInf_range_discreteDirichletEnergy_c4Weight_c4Signal`,
  `PaperLib.Optimization.Combinatorial.isQuadAssignmentMin_c4_swap01`,
  `PaperLib.Optimization.Combinatorial.not_isQuadAssignmentMin_c4_swap12`,
  `PaperLib.Optimization.Combinatorial.exists_nontrivial_isDiscreteDirichletMin`,
  `PaperLib.Optimization.Combinatorial.exists_nontrivial_not_isDiscreteDirichletMin`: $4$-cycle
  minimum energy, optimal and suboptimal transpositions, and `[Nontrivial]` optimality and
  non-optimality theorems.
* `PaperLib.Optimization.Combinatorial.quadAssignmentCost_diag_ne_fin_two_one`,
  `PaperLib.Optimization.Combinatorial.quadAssignmentCost_diag_ne_fin_two_swap`,
  `PaperLib.Optimization.Combinatorial.discreteDirichletEnergy_fin2DiagWeight_eq_zero`,
  `PaperLib.Optimization.Combinatorial.isDiscreteDirichletMin_fin2DiagWeight`,
  `PaperLib.Optimization.Combinatorial.not_isQuadAssignmentMin_fin2DiagWeight_swap`: two-element
  diagonal linear-assignment evaluation and non-regular sharpness counterexample.

## References

* T. C. Koopmans and M. Beckmann, "Assignment problems and the location of economic activities,"
  *Econometrica* **25** (1957), no. 1, 53–76.
* E. L. Lawler, "The quadratic assignment problem," *Management Science* **9** (1963), no. 4,
  586–599.
* [F. R. K. Chung, *Spectral Graph Theory*][chung_1997_spectral_graph_theory] (1997), CBMS
  Regional Conference Series in Mathematics 92, American Mathematical Society, Providence, RI,
  ISBN 978-0-8218-0315-8, `doi:10.1090/cbms/092`.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, `doi:10.1007/978-3-662-70107-2`.

## Tags

discrete Dirichlet energy, quadratic assignment problem, Koopmans-Beckmann, regular graph
-/

public section

namespace PaperLib.Optimization.Combinatorial

open Finset
open _root_.QuadraticAssignment

/-! ### Discrete Dirichlet seminorm energy and reduction to QAP -/

section DiscreteDirichletReduction

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The discrete Dirichlet seminorm energy
$\frac{1}{2} \sum_{i \in n} \sum_{k \in n} w(i, k) (a(\sigma(i)) - a(\sigma(k)))^2$ of a scalar
profile $a : n \to \mathbb{R}$ rearranged along $\sigma \in \mathfrak{S}_n$ over edge weights
$w : n \to n \to \mathbb{R}$. -/
noncomputable def discreteDirichletEnergy (w : n → n → ℝ) (a : n → ℝ)
    (σ : Equiv.Perm n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : n, ∑ k : n, w i k * (a (σ i) - a (σ k)) ^ 2

/-- Function-level definition of `discreteDirichletEnergy`. -/
lemma discreteDirichletEnergy_def (w : n → n → ℝ) (a : n → ℝ) :
    discreteDirichletEnergy w a =
      fun σ ↦ (1 / 2 : ℝ) * ∑ i : n, ∑ k : n, w i k * (a (σ i) - a (σ k)) ^ 2 := by
  rfl

/-- Explicit sum formula for `discreteDirichletEnergy`. -/
@[grind =]
lemma discreteDirichletEnergy_eq_sum (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w a σ =
      (1 / 2 : ℝ) * ∑ i : n, ∑ k : n, w i k * (a (σ i) - a (σ k)) ^ 2 := by
  rfl

/-- Evaluating `discreteDirichletEnergy` on zero edge weights gives $0$. -/
@[simp, grind =]
lemma discreteDirichletEnergy_zero_left (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy (0 : n → n → ℝ) a σ = 0 := by
  simp [discreteDirichletEnergy_eq_sum]

/-- Evaluating `discreteDirichletEnergy` on the zero profile gives $0$. -/
@[simp, grind =]
lemma discreteDirichletEnergy_zero_right (w : n → n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w (0 : n → ℝ) σ = 0 := by
  simp [discreteDirichletEnergy_eq_sum]

/-- Evaluating `discreteDirichletEnergy` on a constant scalar profile gives $0$. -/
@[simp]
lemma discreteDirichletEnergy_const (w : n → n → ℝ) (r : ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w (fun _ ↦ r) σ = 0 := by
  simp [discreteDirichletEnergy_eq_sum]

/-- `discreteDirichletEnergy` is additive in the edge-weight kernel. -/
lemma discreteDirichletEnergy_add_left (w₁ w₂ : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy (w₁ + w₂) a σ =
      discreteDirichletEnergy w₁ a σ + discreteDirichletEnergy w₂ a σ := by
  simp only [discreteDirichletEnergy_eq_sum, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

/-- Negating the edge-weight kernel negates `discreteDirichletEnergy`. -/
@[simp]
lemma discreteDirichletEnergy_neg_left (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy (-w) a σ = -discreteDirichletEnergy w a σ := by
  simp [discreteDirichletEnergy_eq_sum, sum_neg_distrib]

/-- `discreteDirichletEnergy` is subtractive in the edge-weight kernel. -/
lemma discreteDirichletEnergy_sub_left (w₁ w₂ : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy (w₁ - w₂) a σ =
      discreteDirichletEnergy w₁ a σ - discreteDirichletEnergy w₂ a σ := by
  simp only [discreteDirichletEnergy_eq_sum, Pi.sub_apply, sub_mul, sum_sub_distrib, mul_sub]

/-- Negating the scalar profile leaves `discreteDirichletEnergy` invariant. -/
@[simp]
lemma discreteDirichletEnergy_neg_right (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w (-a) σ = discreteDirichletEnergy w a σ := by
  rw [discreteDirichletEnergy_eq_sum, discreteDirichletEnergy_eq_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.neg_apply]
  ring

/-- Shifting the scalar profile by a constant leaves `discreteDirichletEnergy` invariant. -/
lemma discreteDirichletEnergy_add_const (w : n → n → ℝ) (a : n → ℝ) (c : ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w (fun j ↦ a j + c) σ = discreteDirichletEnergy w a σ := by
  rw [discreteDirichletEnergy_eq_sum, discreteDirichletEnergy_eq_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- Scaling the edge weights by $c$ scales `discreteDirichletEnergy` by $c$. -/
@[simp, grind =]
lemma discreteDirichletEnergy_smul_left (c : ℝ) (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy (c • w) a σ = c * discreteDirichletEnergy w a σ := by
  simp only [discreteDirichletEnergy_eq_sum, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  ring

/-- Scaling the scalar profile by $c$ scales `discreteDirichletEnergy` by $c^2$. -/
@[simp, grind =]
lemma discreteDirichletEnergy_smul_right (c : ℝ) (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w (c • a) σ = c ^ 2 * discreteDirichletEnergy w a σ := by
  rw [discreteDirichletEnergy_eq_sum, discreteDirichletEnergy_eq_sum, mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Pointwise dominance of edge-weight kernels implies monotonicity of
`discreteDirichletEnergy`. -/
@[gcongr]
lemma discreteDirichletEnergy_mono {w₁ w₂ : n → n → ℝ} (hw : ∀ i k, w₁ i k ≤ w₂ i k)
    (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w₁ a σ ≤ discreteDirichletEnergy w₂ a σ := by
  rw [discreteDirichletEnergy_eq_sum, discreteDirichletEnergy_eq_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hw i k) (sq_nonneg _))
    (by norm_num)

/-- For nonnegative edge weights, `discreteDirichletEnergy` is nonnegative. -/
lemma discreteDirichletEnergy_nonneg {w : n → n → ℝ} (hw : ∀ i k, 0 ≤ w i k)
    (a : n → ℝ) (σ : Equiv.Perm n) :
    0 ≤ discreteDirichletEnergy w a σ := by
  simpa using discreteDirichletEnergy_mono (w₁ := 0) hw a σ

/-- Direct Koopmans–Beckmann representation of `discreteDirichletEnergy` against the squared
difference matrix $D_{j, l} = (a_j - a_l)^2$, valid without symmetry or regularity assumptions on
$w$. -/
theorem discreteDirichletEnergy_eq_half_koopmansBeckmannCost (w : n → n → ℝ) (a : n → ℝ)
    (σ : Equiv.Perm n) :
    discreteDirichletEnergy w a σ =
      (1 / 2 : ℝ) * koopmansBeckmannCost (Matrix.of w)
        (Matrix.of fun j l ↦ (a j - a l) ^ 2) σ := by
  simp [discreteDirichletEnergy_eq_sum, koopmansBeckmannCost_eq_sum]

/-- Reindexing an edge-weight kernel and scalar profile along an equivalence $e : m \simeq n$
conjugates the permutation in `discreteDirichletEnergy`. -/
lemma discreteDirichletEnergy_reindex (e : m ≃ n) (w : n → n → ℝ) (a : n → ℝ)
    (σ : Equiv.Perm m) :
    discreteDirichletEnergy (fun i k ↦ w (e i) (e k)) (fun j ↦ a (e j)) σ =
      discreteDirichletEnergy w a (e.symm.trans (σ.trans e)) := by
  rw [discreteDirichletEnergy_eq_half_koopmansBeckmannCost,
    discreteDirichletEnergy_eq_half_koopmansBeckmannCost,
    koopmansBeckmannCost_eq_quadAssignmentCost, koopmansBeckmannCost_eq_quadAssignmentCost,
    ← quadAssignmentCost_reindex e]
  simp

/-- The range of `discreteDirichletEnergy` over $\mathfrak{S}_n$ is nonempty. -/
lemma range_discreteDirichletEnergy_nonempty (w : n → n → ℝ) (a : n → ℝ) :
    (Set.range (discreteDirichletEnergy w a)).Nonempty :=
  ⟨discreteDirichletEnergy w a (Equiv.refl n), Equiv.refl n, rfl⟩

/-- The range of `discreteDirichletEnergy` over $\mathfrak{S}_n$ is bounded below. -/
lemma bddBelow_range_discreteDirichletEnergy (w : n → n → ℝ) (a : n → ℝ) :
    BddBelow (Set.range (discreteDirichletEnergy w a)) :=
  (Set.finite_range (discreteDirichletEnergy w a)).bddBelow

/-- Attainment of the minimum discrete Dirichlet energy over $\mathfrak{S}_n$. -/
theorem exists_discreteDirichletEnergy_eq_sInf (w : n → n → ℝ) (a : n → ℝ) :
    ∃ σ : Equiv.Perm n,
      discreteDirichletEnergy w a σ = sInf (Set.range (discreteDirichletEnergy w a)) := by
  simpa [eq_comm] using
    (Set.finite_range (discreteDirichletEnergy w a)).isCompact.sInf_mem
      (range_discreteDirichletEnergy_nonempty w a)

/-- Optimality predicate for discrete Dirichlet energy minimization over permutations
$\sigma \in \mathfrak{S}_n$. -/
def IsDiscreteDirichletMin (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) : Prop :=
  ∀ τ : Equiv.Perm n, discreteDirichletEnergy w a σ ≤ discreteDirichletEnergy w a τ

/-- Definitional equality for `IsDiscreteDirichletMin`. -/
lemma isDiscreteDirichletMin_def (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    IsDiscreteDirichletMin w a σ =
      ∀ τ : Equiv.Perm n, discreteDirichletEnergy w a σ ≤ discreteDirichletEnergy w a τ := by
  rfl

/-- Definitional unfolding equivalence for `IsDiscreteDirichletMin`. -/
lemma isDiscreteDirichletMin_iff (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    IsDiscreteDirichletMin w a σ ↔
      ∀ τ : Equiv.Perm n, discreteDirichletEnergy w a σ ≤ discreteDirichletEnergy w a τ := by
  exact Iff.rfl

/-- Energy comparison projection from `IsDiscreteDirichletMin`. -/
lemma IsDiscreteDirichletMin.le {w : n → n → ℝ} {a : n → ℝ} {σ : Equiv.Perm n}
    (h : IsDiscreteDirichletMin w a σ) (τ : Equiv.Perm n) :
    discreteDirichletEnergy w a σ ≤ discreteDirichletEnergy w a τ :=
  h τ

/-- Negating the scalar profile preserves `IsDiscreteDirichletMin`. -/
@[simp]
lemma IsDiscreteDirichletMin.neg_right_iff (w : n → n → ℝ) (a : n → ℝ) (σ : Equiv.Perm n) :
    IsDiscreteDirichletMin w (-a) σ ↔ IsDiscreteDirichletMin w a σ := by
  simp only [isDiscreteDirichletMin_iff, discreteDirichletEnergy_neg_right]

/-- Shifting the scalar profile by a constant preserves `IsDiscreteDirichletMin`. -/
lemma IsDiscreteDirichletMin.add_const_iff (w : n → n → ℝ) (a : n → ℝ) (c : ℝ)
    (σ : Equiv.Perm n) :
    IsDiscreteDirichletMin w (fun j ↦ a j + c) σ ↔ IsDiscreteDirichletMin w a σ := by
  simp only [isDiscreteDirichletMin_iff, discreteDirichletEnergy_add_const]

/-- Scaling the edge weights by a nonnegative constant preserves `IsDiscreteDirichletMin`. -/
lemma IsDiscreteDirichletMin.smul_left {c : ℝ} (hc : 0 ≤ c) {w : n → n → ℝ} {a : n → ℝ}
    {σ : Equiv.Perm n} (h : IsDiscreteDirichletMin w a σ) :
    IsDiscreteDirichletMin (c • w) a σ := by
  intro τ
  simp only [discreteDirichletEnergy_smul_left]
  exact mul_le_mul_of_nonneg_left (h.le τ) hc

/-- Scaling the scalar profile by any real constant preserves `IsDiscreteDirichletMin`. -/
lemma IsDiscreteDirichletMin.smul_right (c : ℝ) {w : n → n → ℝ} {a : n → ℝ} {σ : Equiv.Perm n}
    (h : IsDiscreteDirichletMin w a σ) :
    IsDiscreteDirichletMin w (c • a) σ := by
  intro τ
  simp only [discreteDirichletEnergy_smul_right]
  exact mul_le_mul_of_nonneg_left (h.le τ) (sq_nonneg c)

/-- A permutation satisfies `IsDiscreteDirichletMin` if and only if its discrete Dirichlet energy
equals $\inf_{\tau} \mathcal{E}_{w, a}(\tau)$. -/
theorem isDiscreteDirichletMin_iff_energy_eq_sInf (w : n → n → ℝ) (a : n → ℝ)
    (σ : Equiv.Perm n) :
    IsDiscreteDirichletMin w a σ ↔
      discreteDirichletEnergy w a σ = sInf (Set.range (discreteDirichletEnergy w a)) := by
  refine ⟨fun h ↦ le_antisymm ?_
    (csInf_le (bddBelow_range_discreteDirichletEnergy w a) ⟨σ, rfl⟩),
    fun h τ ↦ h.le.trans (csInf_le (bddBelow_range_discreteDirichletEnergy w a) ⟨τ, rfl⟩)⟩
  refine le_csInf (range_discreteDirichletEnergy_nonempty w a) ?_
  rintro _ ⟨τ, rfl⟩
  exact h.le τ

/-- Every discrete Dirichlet minimization problem on a finite index type admits an optimal
permutation satisfying `IsDiscreteDirichletMin`. -/
theorem exists_isDiscreteDirichletMin (w : n → n → ℝ) (a : n → ℝ) :
    ∃ σ : Equiv.Perm n, IsDiscreteDirichletMin w a σ := by
  obtain ⟨σ, hσ⟩ := exists_discreteDirichletEnergy_eq_sInf w a
  exact ⟨σ, (isDiscreteDirichletMin_iff_energy_eq_sInf w a σ).mpr hσ⟩

/-- Reindexing invariance of `IsDiscreteDirichletMin` along an equivalence $e : m \simeq n$. -/
lemma isDiscreteDirichletMin_reindex_iff (e : m ≃ n) (w : n → n → ℝ) (a : n → ℝ)
    (σ : Equiv.Perm m) :
    IsDiscreteDirichletMin (fun i k ↦ w (e i) (e k)) (fun j ↦ a (e j)) σ ↔
      IsDiscreteDirichletMin w a (e.symm.trans (σ.trans e)) := by
  simp only [isDiscreteDirichletMin_iff, discreteDirichletEnergy_reindex e]
  refine ⟨fun h τ ↦ ?_, fun h τ ↦ h _⟩
  have hτ := h (e.trans (τ.trans e.symm))
  have heq : e.symm.trans ((e.trans (τ.trans e.symm)).trans e) = τ := by
    ext x
    simp
  rwa [heq] at hτ

/-- Symmetric edge-weight expansion of `discreteDirichletEnergy`: when $w(i, k) = w(k, i)$ for all
$i, k \in n$, the discrete Dirichlet energy splits into the degree-weighted squared-norm sum minus
the quadratic interaction sum $\sum_{i, k} w(i, k) a(\sigma(i)) a(\sigma(k))$. -/
theorem discreteDirichletEnergy_eq_sub_of_symm {w : n → n → ℝ}
    (hw_symm : ∀ i k, w i k = w k i) (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w a σ =
      (∑ i : n, (∑ k : n, w i k) * a (σ i) ^ 2) -
        ∑ i : n, ∑ k : n, w i k * a (σ i) * a (σ k) := by
  have hexp : ∀ i k, w i k * (a (σ i) - a (σ k)) ^ 2 =
      w i k * a (σ i) ^ 2 - 2 * (w i k * a (σ i) * a (σ k)) + w i k * a (σ k) ^ 2 := by
    intro i k
    ring
  have hrow : ∑ i : n, ∑ k : n, w i k * a (σ i) ^ 2 = ∑ i : n, (∑ k : n, w i k) * a (σ i) ^ 2 :=
    sum_congr rfl fun i _ ↦ (sum_mul univ (w i) (a (σ i) ^ 2)).symm
  have hcol : ∑ i : n, ∑ k : n, w i k * a (σ k) ^ 2 = ∑ k : n, (∑ i : n, w k i) * a (σ k) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_mul]
    exact congrArg (· * a (σ k) ^ 2) (sum_congr rfl fun i _ ↦ hw_symm i k)
  rw [discreteDirichletEnergy_eq_sum]
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hrow, hcol]
  ring

/-- Permutation invariance of the degree-weighted squared-norm sum on regular weighted graphs: when
every row of $w$ sums to $\mathrm{deg}$, $\sum_i (\sum_k w(i, k)) a(\sigma(i))^2 =
\mathrm{deg} \sum_j a(j)^2$ independently of $\sigma \in \mathfrak{S}_n$. -/
theorem sum_rowSum_mul_sq_comp_perm {w : n → n → ℝ} {deg : ℝ}
    (hw_reg : ∀ i : n, ∑ k : n, w i k = deg) (a : n → ℝ) (σ : Equiv.Perm n) :
    ∑ i : n, (∑ k : n, w i k) * a (σ i) ^ 2 = deg * ∑ j : n, a j ^ 2 := by
  simp_rw [hw_reg, ← mul_sum]
  rw [Equiv.sum_comp σ (fun j ↦ a j ^ 2)]

/-- Exact reduction of `discreteDirichletEnergy` to Lawler's QAP on symmetric regular weighted
graphs: for symmetric weights $w$ of constant row sum $\mathrm{deg}$, `discreteDirichletEnergy`
equals the $\sigma$-independent constant $\mathrm{deg} \sum_j a(j)^2$ plus `quadAssignmentCost` for
$q(i, k, j, l) = -w(i, k) a(j) a(l)$. -/
theorem discreteDirichletEnergy_eq_deg_mul_sum_sq_add_quadAssignmentCost {w : n → n → ℝ}
    {deg : ℝ} (hw_symm : ∀ i k, w i k = w k i) (hw_reg : ∀ i : n, ∑ k : n, w i k = deg)
    (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w a σ =
      deg * (∑ j : n, a j ^ 2) +
        quadAssignmentCost (fun i k j l ↦ -w i k * a j * a l) σ := by
  rw [discreteDirichletEnergy_eq_sub_of_symm hw_symm, sum_rowSum_mul_sq_comp_perm hw_reg,
    quadAssignmentCost_eq_sum]
  simp only [neg_mul, sum_neg_distrib]
  ring

/-- Companion Koopmans–Beckmann form of the regular symmetric discrete Dirichlet identity:
`discreteDirichletEnergy` equals $\mathrm{deg} \sum_j a(j)^2$ minus `koopmansBeckmannCost` of $w$
against the rank-one outer product $B_{j, l} = a(j) a(l)$. -/
theorem discreteDirichletEnergy_eq_deg_mul_sum_sq_sub_koopmansBeckmannCost {w : n → n → ℝ}
    {deg : ℝ} (hw_symm : ∀ i k, w i k = w k i) (hw_reg : ∀ i : n, ∑ k : n, w i k = deg)
    (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w a σ =
      deg * (∑ j : n, a j ^ 2) -
        koopmansBeckmannCost (Matrix.of w) (Matrix.of fun j l ↦ a j * a l) σ := by
  rw [discreteDirichletEnergy_eq_sub_of_symm hw_symm, sum_rowSum_mul_sq_comp_perm hw_reg,
    koopmansBeckmannCost_eq_sum]
  simp [mul_assoc]

/-- Optimal value reduction of discrete Dirichlet minimization to QAP on symmetric regular weighted
graphs: the infimum of `discreteDirichletEnergy` over $\mathfrak{S}_n$ equals
$\mathrm{deg} \sum_j a(j)^2$ plus `minQuadAssignmentCost` of
$q(i, k, j, l) = -w(i, k) a(j) a(l)$. -/
theorem sInf_range_discreteDirichletEnergy_eq {w : n → n → ℝ} {deg : ℝ}
    (hw_symm : ∀ i k, w i k = w k i) (hw_reg : ∀ i : n, ∑ k : n, w i k = deg) (a : n → ℝ) :
    sInf (Set.range (discreteDirichletEnergy w a)) =
      deg * (∑ j : n, a j ^ 2) +
        minQuadAssignmentCost (fun i k j l ↦ -w i k * a j * a l) :=
  sInf_range_eq_add_minQuadAssignmentCost_of_eq_add
    (discreteDirichletEnergy_eq_deg_mul_sum_sq_add_quadAssignmentCost hw_symm hw_reg a)

/-- Minimizer equivalence in optimal-value form: on symmetric regular weighted graphs, $\sigma$
attains the infimum of `discreteDirichletEnergy` if and only if $\sigma$ attains
`minQuadAssignmentCost` for $q(i, k, j, l) = -w(i, k) a(j) a(l)$. -/
theorem discreteDirichletEnergy_eq_sInf_iff_quadAssignmentCost_eq_min {w : n → n → ℝ} {deg : ℝ}
    (hw_symm : ∀ i k, w i k = w k i) (hw_reg : ∀ i : n, ∑ k : n, w i k = deg)
    (a : n → ℝ) (σ : Equiv.Perm n) :
    discreteDirichletEnergy w a σ = sInf (Set.range (discreteDirichletEnergy w a)) ↔
      quadAssignmentCost (fun i k j l ↦ -w i k * a j * a l) σ =
        minQuadAssignmentCost (fun i k j l ↦ -w i k * a j * a l) := by
  rw [discreteDirichletEnergy_eq_deg_mul_sum_sq_add_quadAssignmentCost hw_symm hw_reg a σ,
    sInf_range_discreteDirichletEnergy_eq hw_symm hw_reg a, add_right_inj]

/-- Minimizer equivalence in predicate form: on symmetric regular weighted graphs,
`IsDiscreteDirichletMin` for $(w, a)$ coincides with `IsQuadAssignmentMin` for
$q(i, k, j, l) = -w(i, k) a(j) a(l)$. -/
theorem isDiscreteDirichletMin_iff_isQuadAssignmentMin {w : n → n → ℝ} {deg : ℝ}
    (hw_symm : ∀ i k, w i k = w k i) (hw_reg : ∀ i : n, ∑ k : n, w i k = deg)
    (a : n → ℝ) (σ : Equiv.Perm n) :
    IsDiscreteDirichletMin w a σ ↔
      IsQuadAssignmentMin (fun i k j l ↦ -w i k * a j * a l) σ := by
  rw [isDiscreteDirichletMin_iff_energy_eq_sInf, isQuadAssignmentMin_iff_cost_eq_min,
    discreteDirichletEnergy_eq_sInf_iff_quadAssignmentCost_eq_min hw_symm hw_reg a σ]

end DiscreteDirichletReduction

/-! ### Four-cycle ($C_4$) optimality and non-optimality witnesses -/

section FourCycleWitnesses

/-- Symmetric $2$-regular adjacency weight kernel of the $4$-cycle $C_4$ on `Fin 4`. -/
def c4Weight (i k : Fin 4) : ℝ :=
  if k = i + 1 ∨ i = k + 1 then 1 else 0

/-- Function-level definition of `c4Weight`. -/
lemma c4Weight_def :
    c4Weight = fun i k : Fin 4 ↦ if k = i + 1 ∨ i = k + 1 then (1 : ℝ) else 0 := by
  rfl

/-- Evaluation formula for `c4Weight`. -/
@[grind =]
lemma c4Weight_apply (i k : Fin 4) :
    c4Weight i k = if k = i + 1 ∨ i = k + 1 then 1 else 0 := by
  rfl

/-- Balanced $\{0, 1\}$-valued node signal $(1, 1, 0, 0)$ on `Fin 4`. -/
def c4Signal (j : Fin 4) : ℝ :=
  if j = 0 ∨ j = 1 then 1 else 0

/-- Function-level definition of `c4Signal`. -/
lemma c4Signal_def :
    c4Signal = fun j : Fin 4 ↦ if j = 0 ∨ j = 1 then (1 : ℝ) else 0 := by
  rfl

/-- Evaluation formula for `c4Signal`. -/
@[grind =]
lemma c4Signal_apply (j : Fin 4) :
    c4Signal j = if j = 0 ∨ j = 1 then 1 else 0 := by
  rfl

/-- The $4$-cycle weight kernel `c4Weight` is symmetric. -/
lemma c4Weight_symm (i k : Fin 4) : c4Weight i k = c4Weight k i := by
  simp only [c4Weight_apply, or_comm]

/-- Every vertex in `c4Weight` has weighted degree $2$. -/
lemma sum_c4Weight_eq_two (i : Fin 4) : ∑ k : Fin 4, c4Weight i k = 2 := by
  fin_cases i <;> simp only [Fin.sum_univ_four, c4Weight_apply] <;> norm_num

/-- `c4Weight` vanishes on the diagonal. -/
@[simp]
lemma c4Weight_self (i : Fin 4) : c4Weight i i = 0 := by
  fin_cases i <;> simp [c4Weight_apply]

/-- Every entry of `c4Weight` is nonnegative. -/
lemma c4Weight_nonneg (i k : Fin 4) : 0 ≤ c4Weight i k := by
  simp only [c4Weight_apply]
  split_ifs <;> norm_num

/-- Every entry of `c4Weight` is bounded above by $1$. -/
lemma c4Weight_le_one (i k : Fin 4) : c4Weight i k ≤ 1 := by
  simp only [c4Weight_apply]
  split_ifs <;> norm_num

/-- Closed-form formula for the discrete Dirichlet energy of `c4Signal` on the $4$-cycle: for
every $\sigma \in \mathfrak{S}_4$, the energy equals $4 - 2 w(\sigma^{-1}(0), \sigma^{-1}(1))$. -/
lemma discreteDirichletEnergy_c4Weight_c4Signal_eq (σ : Equiv.Perm (Fin 4)) :
    discreteDirichletEnergy c4Weight c4Signal σ = 4 - 2 * c4Weight (σ⁻¹ 0) (σ⁻¹ 1) := by
  rw [discreteDirichletEnergy_eq_deg_mul_sum_sq_add_quadAssignmentCost
    c4Weight_symm sum_c4Weight_eq_two]
  have hsq : ∑ j : Fin 4, c4Signal j ^ 2 = 2 := by
    simp only [Fin.sum_univ_four, c4Signal_apply]
    norm_num
  have hquad : quadAssignmentCost (fun i k j l ↦ -c4Weight i k * c4Signal j * c4Signal l) σ =
      -2 * c4Weight (σ⁻¹ 0) (σ⁻¹ 1) := by
    rw [quadAssignmentCost_eq_sum,
      ← Equiv.sum_comp σ⁻¹
        (fun i ↦ ∑ k : Fin 4, -c4Weight i k * c4Signal (σ i) * c4Signal (σ k))]
    have hinner : ∀ j : Fin 4,
        (∑ k : Fin 4, -c4Weight (σ⁻¹ j) k * c4Signal (σ (σ⁻¹ j)) * c4Signal (σ k)) =
          ∑ l : Fin 4, -c4Weight (σ⁻¹ j) (σ⁻¹ l) * c4Signal j * c4Signal l := by
      intro j
      rw [← Equiv.sum_comp σ⁻¹
        (fun k ↦ -c4Weight (σ⁻¹ j) k * c4Signal (σ (σ⁻¹ j)) * c4Signal (σ k))]
      simp
    simp_rw [hinner]
    simp only [Fin.sum_univ_four, c4Signal_apply]
    simp only [Fin.isValue, true_or, or_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      Fin.reduceEq, or_self, c4Weight_self, neg_zero]
    rw [c4Weight_symm (σ⁻¹ 1) (σ⁻¹ 0)]
    ring
  rw [hsq, hquad]
  ring

/-- Lower bound on the $4$-cycle discrete Dirichlet energy of `c4Signal`: every permutation has
energy at least $2$. -/
lemma two_le_discreteDirichletEnergy_c4Weight_c4Signal (σ : Equiv.Perm (Fin 4)) :
    2 ≤ discreteDirichletEnergy c4Weight c4Signal σ := by
  linarith [discreteDirichletEnergy_c4Weight_c4Signal_eq σ, c4Weight_le_one (σ⁻¹ 0) (σ⁻¹ 1)]

/-- At the transposition `Equiv.swap 0 1`, `discreteDirichletEnergy` of `c4Signal` on `c4Weight`
equals $2$. -/
lemma discreteDirichletEnergy_c4Weight_c4Signal_swap01 :
    discreteDirichletEnergy c4Weight c4Signal (Equiv.swap 0 1) = 2 := by
  rw [discreteDirichletEnergy_c4Weight_c4Signal_eq]
  have h0 : (Equiv.swap (0 : Fin 4) 1)⁻¹ 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 4) 1)⁻¹ 1 = 0 := by decide
  rw [h0, h1]
  simp only [c4Weight_apply, Fin.isValue, zero_add, or_true, ↓reduceIte]
  norm_num

/-- At the transposition `Equiv.swap 1 2` (placing the two $1$-values on opposite vertices of
$C_4$), `discreteDirichletEnergy` of `c4Signal` on `c4Weight` equals $4$. -/
lemma discreteDirichletEnergy_c4Weight_c4Signal_swap12 :
    discreteDirichletEnergy c4Weight c4Signal (Equiv.swap 1 2) = 4 := by
  rw [discreteDirichletEnergy_c4Weight_c4Signal_eq]
  have h0 : (Equiv.swap (1 : Fin 4) 2)⁻¹ 0 = 0 := by decide
  have h1 : (Equiv.swap (1 : Fin 4) 2)⁻¹ 1 = 2 := by decide
  rw [h0, h1]
  simp [c4Weight_apply]

/-- The minimum discrete Dirichlet energy of `c4Signal` on `c4Weight` over $\mathfrak{S}_4$ is
$2$. -/
theorem sInf_range_discreteDirichletEnergy_c4Weight_c4Signal :
    sInf (Set.range (discreteDirichletEnergy c4Weight c4Signal)) = 2 := by
  apply le_antisymm
  · rw [← discreteDirichletEnergy_c4Weight_c4Signal_swap01]
    exact csInf_le (bddBelow_range_discreteDirichletEnergy c4Weight c4Signal)
      ⟨Equiv.swap 0 1, rfl⟩
  · refine le_csInf (range_discreteDirichletEnergy_nonempty c4Weight c4Signal) ?_
    rintro _ ⟨σ, rfl⟩
    exact two_le_discreteDirichletEnergy_c4Weight_c4Signal σ

/-- The transposition `Equiv.swap 0 1` minimizes `discreteDirichletEnergy` of `c4Signal` on
`c4Weight`. -/
lemma isDiscreteDirichletMin_c4Weight_c4Signal_swap01 :
    IsDiscreteDirichletMin c4Weight c4Signal (Equiv.swap 0 1) := by
  rw [isDiscreteDirichletMin_iff_energy_eq_sInf,
    discreteDirichletEnergy_c4Weight_c4Signal_swap01,
    sInf_range_discreteDirichletEnergy_c4Weight_c4Signal]

/-- The transposition `Equiv.swap 1 2` does not minimize `discreteDirichletEnergy` of `c4Signal` on
`c4Weight`. -/
lemma not_isDiscreteDirichletMin_c4Weight_c4Signal_swap12 :
    ¬ IsDiscreteDirichletMin c4Weight c4Signal (Equiv.swap 1 2) := by
  rw [isDiscreteDirichletMin_iff_energy_eq_sInf,
    discreteDirichletEnergy_c4Weight_c4Signal_swap12,
    sInf_range_discreteDirichletEnergy_c4Weight_c4Signal]
  norm_num

/-- The transposition `Equiv.swap 0 1` satisfies `IsQuadAssignmentMin` for the tensor
$q(i, k, j, l) = -w_{C_4}(i, k) a(j) a(l)$ associated to `c4Weight` and `c4Signal`. -/
lemma isQuadAssignmentMin_c4_swap01 :
    IsQuadAssignmentMin (fun i k j l ↦ -c4Weight i k * c4Signal j * c4Signal l)
      (Equiv.swap 0 1) :=
  (isDiscreteDirichletMin_iff_isQuadAssignmentMin c4Weight_symm sum_c4Weight_eq_two
    c4Signal (Equiv.swap 0 1)).mp isDiscreteDirichletMin_c4Weight_c4Signal_swap01

/-- The transposition `Equiv.swap 1 2` does not satisfy `IsQuadAssignmentMin` for the tensor
$q(i, k, j, l) = -w_{C_4}(i, k) a(j) a(l)$ associated to `c4Weight` and `c4Signal`. -/
lemma not_isQuadAssignmentMin_c4_swap12 :
    ¬ IsQuadAssignmentMin (fun i k j l ↦ -c4Weight i k * c4Signal j * c4Signal l)
        (Equiv.swap 1 2) :=
  mt (isDiscreteDirichletMin_iff_isQuadAssignmentMin c4Weight_symm sum_c4Weight_eq_two
    c4Signal (Equiv.swap 1 2)).mpr not_isDiscreteDirichletMin_c4Weight_c4Signal_swap12

/-- Joint positive non-vacuity witness on a nontrivial finite type for `IsDiscreteDirichletMin` on
a symmetric positive-degree regular weighted graph with a non-identity optimal permutation. -/
theorem exists_nontrivial_isDiscreteDirichletMin :
    ∃ (k : Type) (_ : Nontrivial k) (_ : Fintype k) (w : k → k → ℝ) (deg : ℝ)
      (_ : 0 < deg) (_ : ∀ i m, w i m = w m i) (_ : ∀ i, ∑ m, w i m = deg)
      (a : k → ℝ) (σ : Equiv.Perm k) (_ : σ ≠ 1), IsDiscreteDirichletMin w a σ := by
  refine ⟨Fin 4, inferInstance, inferInstance, c4Weight, 2, by norm_num, c4Weight_symm,
    sum_c4Weight_eq_two, c4Signal, Equiv.swap 0 1, ?_,
    isDiscreteDirichletMin_c4Weight_c4Signal_swap01⟩
  decide

/-- Negative non-tautology witness on a nontrivial finite type for `IsDiscreteDirichletMin` on a
symmetric regular weighted graph. -/
theorem exists_nontrivial_not_isDiscreteDirichletMin :
    ∃ (k : Type) (_ : Nontrivial k) (_ : Fintype k) (w : k → k → ℝ) (deg : ℝ)
      (_ : ∀ i m, w i m = w m i) (_ : ∀ i, ∑ m, w i m = deg)
      (a : k → ℝ) (σ : Equiv.Perm k), ¬ IsDiscreteDirichletMin w a σ :=
  ⟨Fin 4, inferInstance, inferInstance, c4Weight, 2, c4Weight_symm, sum_c4Weight_eq_two,
    c4Signal, Equiv.swap 1 2, not_isDiscreteDirichletMin_c4Weight_c4Signal_swap12⟩

end FourCycleWitnesses

/-! ### Two-element diagonal cost and non-regular necessity counterexample -/

section TwoPointNonRegularCounterexample

/-- On `Fin 2`, the diagonal quadratic assignment tensor induced by the off-diagonal linear cost
$c(i, j) = \mathbf{1}_{i \ne j}$ evaluates to $0$ at the identity permutation $1$. -/
theorem quadAssignmentCost_diag_ne_fin_two_one :
    quadAssignmentCost
      (fun i k j (_ : Fin 2) ↦ if i = k then (if i ≠ j then (1 : ℝ) else 0) else 0) 1 = 0 := by
  rw [quadAssignmentCost_ite_eq_matchingCost, ProbabilityTheory.matchingCost_apply,
    Fin.sum_univ_two]
  simp

/-- On `Fin 2`, the diagonal quadratic assignment tensor induced by the off-diagonal linear cost
$c(i, j) = \mathbf{1}_{i \ne j}$ evaluates to $2$ at `Equiv.swap 0 1`. -/
theorem quadAssignmentCost_diag_ne_fin_two_swap :
    quadAssignmentCost
      (fun i k j (_ : Fin 2) ↦ if i = k then (if i ≠ j then (1 : ℝ) else 0) else 0)
      (Equiv.swap 0 1) = 2 := by
  rw [quadAssignmentCost_ite_eq_matchingCost, ProbabilityTheory.matchingCost_apply,
    Fin.sum_univ_two]
  have h0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
  rw [h0, h1]
  norm_num

/-- Symmetric non-regular diagonal edge-weight kernel on `Fin 2` placing weight $1$ at $(0, 0)$
and $0$ elsewhere. -/
def fin2DiagWeight (i k : Fin 2) : ℝ :=
  if i = 0 ∧ k = 0 then 1 else 0

/-- Function-level definition of `fin2DiagWeight`. -/
lemma fin2DiagWeight_def :
    fin2DiagWeight = fun i k : Fin 2 ↦ if i = 0 ∧ k = 0 then (1 : ℝ) else 0 := by
  rfl

/-- Evaluation formula for `fin2DiagWeight`. -/
@[grind =]
lemma fin2DiagWeight_apply (i k : Fin 2) :
    fin2DiagWeight i k = if i = 0 ∧ k = 0 then 1 else 0 := by
  rfl

/-- Coordinate signal $(1, 0)$ on `Fin 2`. -/
def fin2DiagSignal (j : Fin 2) : ℝ :=
  if j = 0 then 1 else 0

/-- Function-level definition of `fin2DiagSignal`. -/
lemma fin2DiagSignal_def :
    fin2DiagSignal = fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0 := by
  rfl

/-- Evaluation formula for `fin2DiagSignal`. -/
@[grind =]
lemma fin2DiagSignal_apply (j : Fin 2) :
    fin2DiagSignal j = if j = 0 then 1 else 0 := by
  rfl

/-- The diagonal kernel `fin2DiagWeight` is symmetric. -/
theorem fin2DiagWeight_symm (i k : Fin 2) : fin2DiagWeight i k = fin2DiagWeight k i := by
  simp only [fin2DiagWeight_apply, and_comm]

/-- Because `fin2DiagWeight` is supported strictly on the diagonal $(0, 0)$, its discrete Dirichlet
energy vanishes identically for every permutation $\sigma \in \mathfrak{S}_2$. -/
theorem discreteDirichletEnergy_fin2DiagWeight_eq_zero (σ : Equiv.Perm (Fin 2)) :
    discreteDirichletEnergy fin2DiagWeight fin2DiagSignal σ = 0 := by
  rw [discreteDirichletEnergy_eq_sum]
  simp [Fin.sum_univ_two, fin2DiagWeight_apply]

/-- Every permutation $\sigma \in \mathfrak{S}_2$ minimizes `discreteDirichletEnergy` for
`(fin2DiagWeight, fin2DiagSignal)`. -/
theorem isDiscreteDirichletMin_fin2DiagWeight (σ : Equiv.Perm (Fin 2)) :
    IsDiscreteDirichletMin fin2DiagWeight fin2DiagSignal σ := by
  intro τ
  simp [discreteDirichletEnergy_fin2DiagWeight_eq_zero]

/-- On the symmetric non-regular kernel `fin2DiagWeight`, the interaction QAP tensor
$q(i, k, j, l) = -w(i, k) a(j) a(l)$ has cost $-1$ at the identity permutation $1$. -/
theorem quadAssignmentCost_fin2DiagWeight_one :
    quadAssignmentCost
      (fun i k j l ↦ -fin2DiagWeight i k * fin2DiagSignal j * fin2DiagSignal l) 1 = -1 := by
  rw [quadAssignmentCost_eq_sum]
  simp [fin2DiagWeight_apply, fin2DiagSignal_apply]

/-- On the symmetric non-regular kernel `fin2DiagWeight`, the interaction QAP tensor
$q(i, k, j, l) = -w(i, k) a(j) a(l)$ has cost $0$ at `Equiv.swap 0 1`. -/
theorem quadAssignmentCost_fin2DiagWeight_swap :
    quadAssignmentCost
      (fun i k j l ↦ -fin2DiagWeight i k * fin2DiagSignal j * fin2DiagSignal l)
      (Equiv.swap 0 1) = 0 := by
  rw [quadAssignmentCost_eq_sum]
  have h0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 := by decide
  simp [h0, Fin.sum_univ_two, fin2DiagWeight_apply, fin2DiagSignal_apply]

/-- Without the constant row-sum hypothesis, `Equiv.swap 0 1` minimizes `discreteDirichletEnergy`
for `(fin2DiagWeight, fin2DiagSignal)` while failing `IsQuadAssignmentMin` for
$q(i, k, j, l) = -w(i, k) a(j) a(l)$. -/
theorem not_isQuadAssignmentMin_fin2DiagWeight_swap :
    ¬ IsQuadAssignmentMin
      (fun i k j l ↦ -fin2DiagWeight i k * fin2DiagSignal j * fin2DiagSignal l)
      (Equiv.swap 0 1) := by
  intro hmin
  have hle := hmin 1
  rw [quadAssignmentCost_fin2DiagWeight_swap, quadAssignmentCost_fin2DiagWeight_one] at hle
  linarith

end TwoPointNonRegularCounterexample

end PaperLib.Optimization.Combinatorial
