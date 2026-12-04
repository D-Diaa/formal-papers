/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Data.Matrix.EntropicTransport

/-!
# Discrete Relational and Semi-Relaxed Gromov–Wasserstein Discrepancies

This module develops the row-marginal (semi-relaxed) coupling polytope, relational
Gromov–Wasserstein and off-diagonal Gromov–Wasserstein discrepancies, decomposable inner-loss
contractions, target-permutation invariance, marginal-minimization identities, and zero-padding
embeddings over arbitrary finite index types, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Given finite index types `ι` and `κ`, a source kernel `A : Matrix ι ι α`, a source marginal
`h : ι → ℝ`, a target kernel `Θ : Matrix κ κ β`, and an inner loss `ℓ : α → β → ℝ`:

1. **Row-marginal coupling polytope and column marginals**: `Matrix.rowMarginalPolytope κ h`
   consists of nonnegative matrices `T : Matrix ι κ ℝ` with prescribed row sums `h`, equipped with
   entrywise and column `ℓ²` bounds, convexity, closedness, compactness, nonemptiness, column
   marginal `Matrix.colMarginal` into the standard probability simplex, decomposition into a union
   of `Matrix.transportPolytope h α` fibers, and right-permutation invariance.
2. **Relational and off-diagonal Gromov–Wasserstein costs**: `Matrix.gwCost` and
   `Matrix.offDiagGWCost`, continuity, diagonal comparison bounds, decomposable inner-loss
   contraction (Peyré, Cuturi, and Solomon, ICML 2016, Proposition 1), and target-permutation
   equivariance.
3. **Discrepancies, attainment, marginal minimization, and zero-padding**:
   `Matrix.gwDiscrepancy`, `Matrix.semiRelaxedGW`, and `Matrix.offDiagSemiRelaxedGW`, attainment
   of optimal couplings on compact polytopes, the marginal-minimization identity expressing
   `Matrix.semiRelaxedGW` as an infimum of `Matrix.gwDiscrepancy` over `Convexity.StdSimplex ℝ κ`
   (Vincent-Cuaz et al., ICLR 2022, Equation (2)), target-permutation invariance, and isometric
   zero-padding along injections `e : κ ↪ κ'` via `Matrix.padColsEmb` and `Matrix.padTarget`.

## Main definitions

* `Matrix.rowMarginalPolytope`: set of nonnegative `ι × κ` matrices with prescribed row sums `h`.
* `Matrix.colMarginal`: column-sum vector `k ↦ ∑ i, T i k` of a coupling matrix `T`.
* `Matrix.gwCost`, `Matrix.offDiagGWCost`: full and source-off-diagonal relational
  Gromov–Wasserstein cost functionals.
* `Matrix.gwDiscrepancy`, `Matrix.semiRelaxedGW`, `Matrix.offDiagSemiRelaxedGW`: balanced,
  semi-relaxed, and off-diagonal semi-relaxed Gromov–Wasserstein discrepancies.
* `Matrix.padColsEmb`, `Matrix.padTarget`: column zero-padding and target-kernel padding along an
  embedding `e : κ ↪ κ'`.

## Main results

* `Matrix.convex_rowMarginalPolytope`, `Matrix.isClosed_rowMarginalPolytope`,
  `Matrix.isCompact_rowMarginalPolytope`, `Matrix.nonempty_rowMarginalPolytope`: geometric and
  topological properties of `Matrix.rowMarginalPolytope κ h`.
* `Matrix.rowMarginalPolytope_eq_iUnion_transportPolytope`,
  `Matrix.mul_permMatrix_mem_rowMarginalPolytope_iff`: simplex fiber decomposition and
  right-permutation invariance of `Matrix.rowMarginalPolytope κ h`.
* `Matrix.gwCost_sub_offDiagGWCost_eq_diag`, `Matrix.abs_gwCost_sub_offDiagGWCost_le`,
  `Matrix.gwCost_of_decomp`: diagonal comparison bounds and Peyré–Cuturi–Solomon decomposable
  inner-loss contraction.
* `Matrix.exists_isMinOn_gwCost_transportPolytope`,
  `Matrix.exists_isMinOn_gwCost_rowMarginalPolytope`,
  `Matrix.exists_isMinOn_offDiagGWCost_rowMarginalPolytope`,
  `Matrix.semiRelaxedGW_eq_iInf_gwDiscrepancy`: existence of optimal couplings and the
  marginal-minimization identity.
* `Matrix.semiRelaxedGW_permMatrix_conj`, `Matrix.offDiagSemiRelaxedGW_permMatrix_conj`,
  `Matrix.gwCost_padTarget_padColsEmb`, `Matrix.offDiagGWCost_padTarget_padColsEmb`,
  `Matrix.semiRelaxedGW_padTarget_le`, `Matrix.offDiagSemiRelaxedGW_padTarget_le`:
  target-permutation invariance and isometric zero-padding monotonicity.

## References

* F. Mémoli, *Gromov–Wasserstein distances and the metric approach to object matching*,
  Found. Comput. Math. **11** (2011), 417–487, doi:10.1007/s10208-011-9093-5.
* G. Peyré, M. Cuturi, and J. Solomon, *Gromov–Wasserstein averaging of kernel and distance
  matrices*, Proc. 33rd International Conference on Machine Learning (ICML), PMLR **48** (2016),
  2664–2672 (Proposition 1).
* G. Peyré and M. Cuturi, *Computational optimal transport: with applications to data science*,
  Found. Trends Mach. Learn. **11** (2019), 355–607, doi:10.1561/2200000073.
* C. Vincent-Cuaz, R. Flamary, M. Corneli, T. Vayer, and N. Courty, *Semi-relaxed
  Gromov–Wasserstein divergence and applications on graphs*, International Conference on Learning
  Representations (ICLR) (2022), Equation (2).

## Tags

optimal transport, Gromov–Wasserstein, semi-relaxed Gromov–Wasserstein, coupling polytope,
relational kernel
-/

public section

open Convexity ProbabilityTheory Set
open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Row-marginal coupling polytope and column marginals -/

section RowMarginalPolytope

/-- The **row-marginal (semi-relaxed) coupling polytope** `rowMarginalPolytope κ h`: the set of
entrywise nonnegative matrices `T : Matrix ι κ ℝ` whose row sums equal `h`. -/
def rowMarginalPolytope (κ : Type*) [Fintype κ] {ι : Type*} (h : ι → ℝ) : Set (Matrix ι κ ℝ) :=
  {T | (∀ i k, 0 ≤ T i k) ∧ ∀ i, ∑ k, T i k = h i}

/-- Definitional formula for `Matrix.rowMarginalPolytope`. -/
theorem rowMarginalPolytope_def (κ : Type*) [Fintype κ] {ι : Type*} (h : ι → ℝ) :
    rowMarginalPolytope κ h = {T | (∀ i k, 0 ≤ T i k) ∧ ∀ i, ∑ k, T i k = h i} := by
  rfl

/-- Membership characterization for `Matrix.rowMarginalPolytope`. -/
@[simp, grind =]
theorem mem_rowMarginalPolytope {ι κ : Type*} [Fintype κ] {h : ι → ℝ} {T : Matrix ι κ ℝ} :
    T ∈ rowMarginalPolytope κ h ↔ (∀ i k, 0 ≤ T i k) ∧ ∀ i, ∑ k, T i k = h i :=
  Iff.rfl

/-- Every entry of a coupling in `Matrix.rowMarginalPolytope κ h` is nonnegative. -/
theorem nonneg_of_mem_rowMarginalPolytope {ι κ : Type*} [Fintype κ] {h : ι → ℝ}
    {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) (i : ι) (k : κ) :
    0 ≤ T i k :=
  hT.1 i k

/-- Every row `i` of a coupling in `Matrix.rowMarginalPolytope κ h` sums to `h i`. -/
theorem row_sum_of_mem_rowMarginalPolytope {ι κ : Type*} [Fintype κ] {h : ι → ℝ}
    {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) (i : ι) :
    ∑ k, T i k = h i :=
  hT.2 i

/-- Every entry `T i k` of a coupling in `Matrix.rowMarginalPolytope κ h` is bounded above by the
corresponding row marginal `h i`. -/
theorem apply_le_of_mem_rowMarginalPolytope {ι κ : Type*} [Fintype κ] {h : ι → ℝ}
    {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) (i : ι) (k : κ) :
    T i k ≤ h i := by
  rw [← hT.2 i]
  exact Finset.single_le_sum (fun l _ ↦ hT.1 i l) (Finset.mem_univ k)

/-- For any coupling `T ∈ rowMarginalPolytope κ h` on a finite source index type `ι` and any
column `k : κ`, the squared Euclidean norm of column `k` is bounded by `∑ i, (h i) ^ 2`. -/
theorem sum_sq_col_le_of_mem_rowMarginalPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h : ι → ℝ} {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) (k : κ) :
    ∑ i, (T i k) ^ 2 ≤ ∑ i, (h i) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact pow_le_pow_left₀ (hT.1 i k) (apply_le_of_mem_rowMarginalPolytope hT i k) 2

/-- The sum of all entries of `T ∈ rowMarginalPolytope κ h` equals the total source mass
`∑ i, h i`. -/
theorem sum_sum_eq_of_mem_rowMarginalPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h : ι → ℝ} {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) :
    ∑ i, ∑ k, T i k = ∑ i, h i :=
  Finset.sum_congr rfl fun i _ ↦ hT.2 i

/-- The row-marginal coupling polytope `Matrix.rowMarginalPolytope κ h` is convex over `ℝ`. -/
theorem convex_rowMarginalPolytope (κ : Type*) [Fintype κ] {ι : Type*} (h : ι → ℝ) :
    Convex ℝ (rowMarginalPolytope κ h) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨fun i k ↦ add_nonneg (mul_nonneg ha (hP.1 i k)) (mul_nonneg hb (hQ.1 i k)), fun i ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hP.2 i, hQ.2 i, ← add_mul, hab, one_mul]

/-- The row-marginal coupling polytope `Matrix.rowMarginalPolytope κ h` is closed in the product
topology on `Matrix ι κ ℝ`. -/
theorem isClosed_rowMarginalPolytope (κ : Type*) [Fintype κ] {ι : Type*} (h : ι → ℝ) :
    IsClosed (rowMarginalPolytope κ h) := by
  have h_eq : rowMarginalPolytope κ h =
      (⋂ (i : ι) (k : κ), {T : Matrix ι κ ℝ | 0 ≤ T i k}) ∩
        ⋂ i : ι, {T : Matrix ι κ ℝ | ∑ k, T i k = h i} := by
    ext T
    simp
  rw [h_eq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
      isClosed_le continuous_const (by fun_prop)
  · exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const

/-- For any `h : ι → ℝ` and finite `κ`, `Matrix.rowMarginalPolytope κ h` is compact in the product
topology on `Matrix ι κ ℝ`. -/
theorem isCompact_rowMarginalPolytope (κ : Type*) [Fintype κ] {ι : Type*}
    (h : ι → ℝ) : IsCompact (rowMarginalPolytope κ h) := by
  have hbox_pi : IsCompact {f : ι → κ → ℝ | ∀ i, f i ∈ {g : κ → ℝ | ∀ k, g k ∈ Icc 0 (h i)}} :=
    isCompact_pi_infinite fun i ↦ isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hbox : IsCompact (Matrix.of ''
      {f : ι → κ → ℝ | ∀ i, f i ∈ {g : κ → ℝ | ∀ k, g k ∈ Icc 0 (h i)}}) :=
    hbox_pi.image (continuous_matrixOf.mpr continuous_id)
  refine IsCompact.of_isClosed_subset hbox (isClosed_rowMarginalPolytope κ h) fun T hT ↦ ?_
  refine ⟨fun i k ↦ T i k, ?_, rfl⟩
  intro i k
  exact ⟨hT.1 i k, apply_le_of_mem_rowMarginalPolytope hT i k⟩

/-- Whenever `κ` is nonempty and `h` is entrywise nonnegative, `Matrix.rowMarginalPolytope κ h` is
nonempty. -/
theorem nonempty_rowMarginalPolytope (κ : Type*) [Fintype κ] [Nonempty κ] {ι : Type*}
    {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) : (rowMarginalPolytope κ h).Nonempty := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  refine ⟨of fun i k ↦ if k = k₀ then h i else 0, ?_⟩
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_⟩
  · dsimp
    split_ifs
    · exact hh i
    · exact le_rfl
  · simp

/-- The **column marginal** `colMarginal T : κ → ℝ` of a matrix `T : Matrix ι κ ℝ`, sending each
target index `k` to the column sum `∑ i, T i k`. -/
def colMarginal {ι κ : Type*} [Fintype ι] (T : Matrix ι κ ℝ) : κ → ℝ :=
  fun k ↦ ∑ i, T i k

/-- Definitional formula for `Matrix.colMarginal`. -/
theorem colMarginal_def {ι κ : Type*} [Fintype ι] (T : Matrix ι κ ℝ) :
    colMarginal T = fun k ↦ ∑ i, T i k := by
  rfl

/-- Evaluation of `Matrix.colMarginal` at a target index `k`. -/
@[simp, grind =]
theorem colMarginal_apply {ι κ : Type*} [Fintype ι] (T : Matrix ι κ ℝ) (k : κ) :
    colMarginal T k = ∑ i, T i k := by
  rfl

/-- If `h` is a probability distribution on `ι` and `T ∈ rowMarginalPolytope κ h`, then the column
marginal `colMarginal T` is a probability distribution on `κ`. -/
theorem isProbDist_colMarginal {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ι → ℝ}
    (hh : IsProbDist h) {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) :
    IsProbDist (colMarginal T) := by
  rw [isProbDist_iff]
  refine ⟨fun k ↦ Finset.sum_nonneg fun i _ ↦ hT.1 i k, ?_⟩
  simp only [colMarginal_apply]
  rw [Finset.sum_comm, sum_sum_eq_of_mem_rowMarginalPolytope hT, hh.sum_eq_one]

/-- If `h` belongs to the weight range of `Convexity.StdSimplex ℝ ι` and
`T ∈ rowMarginalPolytope κ h`, then `colMarginal T` belongs to the weight range of
`Convexity.StdSimplex ℝ κ`. -/
theorem colMarginal_mem_stdSimplex {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ι → ℝ}
    (hh : h ∈ range fun s : StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) {T : Matrix ι κ ℝ}
    (hT : T ∈ rowMarginalPolytope κ h) :
    colMarginal T ∈ range fun s : StdSimplex ℝ κ ↦ (s.weights : κ → ℝ) :=
  isProbDist_iff_mem_stdSimplex.mp
    (isProbDist_colMarginal (isProbDist_iff_mem_stdSimplex.mpr hh) hT)

/-- Every matrix `T ∈ rowMarginalPolytope κ h` belongs to `Matrix.transportPolytope h` at its own
column marginal `colMarginal T`. -/
theorem mem_transportPolytope_colMarginal {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ι → ℝ}
    {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) :
    T ∈ transportPolytope h (colMarginal T) := by
  rw [mem_transportPolytope, hasMarginals_def]
  exact ⟨hT.1, hT.2, fun _ ↦ rfl⟩

/-- Every transportation polytope `Matrix.transportPolytope h b` is contained in
`Matrix.rowMarginalPolytope κ h`. -/
theorem transportPolytope_subset_rowMarginalPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : ι → ℝ) (b : κ → ℝ) :
    transportPolytope h b ⊆ rowMarginalPolytope κ h := by
  intro T hT
  rw [mem_transportPolytope, hasMarginals_def] at hT
  exact ⟨hT.1, hT.2.1⟩

/-- For any source weight vector `h` in the standard simplex, `Matrix.rowMarginalPolytope κ h`
decomposes as the union of `Matrix.transportPolytope h (α.weights)` over all target simplex points
`α : Convexity.StdSimplex ℝ κ`. -/
theorem rowMarginalPolytope_eq_iUnion_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h : ι → ℝ} (hh : h ∈ range fun s : StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) :
    rowMarginalPolytope κ h =
      ⋃ α : StdSimplex ℝ κ, transportPolytope h (α.weights : κ → ℝ) := by
  refine Subset.antisymm ?_ ?_
  · intro T hT
    obtain ⟨α, hα⟩ := colMarginal_mem_stdSimplex hh hT
    have hα' : (α.weights : κ → ℝ) = colMarginal T := hα
    refine mem_iUnion.mpr ⟨α, ?_⟩
    rw [hα']
    exact mem_transportPolytope_colMarginal hT
  · exact iUnion_subset fun α ↦ transportPolytope_subset_rowMarginalPolytope h _

private lemma mul_permMatrix_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Matrix ι κ ℝ) (σ : Equiv.Perm κ) (i : ι) (k : κ) :
    (T * σ.permMatrix ℝ) i k = T i (σ.symm k) := by
  rw [PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id]

/-- Right-multiplying a matrix `T : Matrix ι κ ℝ` by a permutation matrix `σ.permMatrix ℝ`
preserves membership in `Matrix.rowMarginalPolytope κ h`. -/
theorem mul_permMatrix_mem_rowMarginalPolytope_iff {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {h : ι → ℝ} {T : Matrix ι κ ℝ} (σ : Equiv.Perm κ) :
    T * σ.permMatrix ℝ ∈ rowMarginalPolytope κ h ↔ T ∈ rowMarginalPolytope κ h := by
  simp only [mem_rowMarginalPolytope, mul_permMatrix_apply]
  refine ⟨fun ⟨h0, hsum⟩ ↦ ⟨fun i k ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨h0, hsum⟩ ↦ ⟨fun i k ↦ h0 i (σ.symm k), fun i ↦ ?_⟩⟩
  · simpa using h0 i (σ k)
  · rw [← hsum i]
    exact (Equiv.sum_comp σ.symm fun k ↦ T i k).symm
  · rw [Equiv.sum_comp σ.symm fun k ↦ T i k, hsum i]

end RowMarginalPolytope

/-! ### 2. Relational and off-diagonal Gromov–Wasserstein costs -/

section GWCost

/-- The **relational Gromov–Wasserstein cost** of a coupling matrix `T : Matrix ι κ ℝ` between
source kernel `A : Matrix ι ι α` and target kernel `Θ : Matrix κ κ β` under inner loss
`ℓ : α → β → ℝ`. -/
def gwCost {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α)
    (Θ : Matrix κ κ β) (T : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l

/-- Definitional formula for `Matrix.gwCost`. -/
theorem gwCost_def {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α)
    (Θ : Matrix κ κ β) :
    gwCost ℓ A Θ = fun T : Matrix ι κ ℝ ↦
      ∑ i, ∑ j, ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l := by
  rfl

/-- Evaluation formula for `Matrix.gwCost`. -/
@[simp]
theorem gwCost_apply {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α)
    (Θ : Matrix κ κ β) (T : Matrix ι κ ℝ) :
    gwCost ℓ A Θ T = ∑ i, ∑ j, ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l := by
  rfl

/-- `Matrix.gwCost ℓ A Θ` is a continuous polynomial functional of `T : Matrix ι κ ℝ`. -/
theorem continuous_gwCost {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) (Θ : Matrix κ κ β) :
    Continuous (gwCost ℓ A Θ) := by
  rw [gwCost_def]
  fun_prop

/-- The **off-diagonal relational Gromov–Wasserstein cost**, summing over distinct source pairs
`j ≠ i` while retaining all target pairs `(k, l)`. -/
def offDiagGWCost {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) (Θ : Matrix κ κ β) (T : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l

/-- Definitional formula for `Matrix.offDiagGWCost`. -/
theorem offDiagGWCost_def {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℓ : α → β → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ β) :
    offDiagGWCost ℓ A Θ = fun T : Matrix ι κ ℝ ↦
      ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l := by
  rfl

/-- Evaluation formula for `Matrix.offDiagGWCost`. -/
@[simp]
theorem offDiagGWCost_apply {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℓ : α → β → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ β) (T : Matrix ι κ ℝ) :
    offDiagGWCost ℓ A Θ T =
      ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l := by
  rfl

/-- `Matrix.offDiagGWCost ℓ A Θ` is continuous on `Matrix ι κ ℝ`. -/
theorem continuous_offDiagGWCost {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℓ : α → β → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ β) :
    Continuous (offDiagGWCost ℓ A Θ) := by
  rw [offDiagGWCost_def]
  fun_prop

/-- The difference `gwCost ℓ A Θ T - offDiagGWCost ℓ A Θ T` equals the source-diagonal sum
`∑ i, ∑ k, ∑ l, ℓ (A i i) (Θ k l) * T i k * T i l`. -/
theorem gwCost_sub_offDiagGWCost_eq_diag {ι κ α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ β) (T : Matrix ι κ ℝ) :
    gwCost ℓ A Θ T - offDiagGWCost ℓ A Θ T =
      ∑ i, ∑ k, ∑ l, ℓ (A i i) (Θ k l) * T i k * T i l := by
  simp only [gwCost_apply, offDiagGWCost_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ≠ i))
    (f := fun j ↦ ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l)
  have hdiag : (Finset.univ.filter fun j : ι ↦ ¬ j ≠ i) = {i} := by
    ext j
    simp
  rw [hdiag, Finset.sum_singleton] at hsplit
  linarith

private lemma sum_sum_mul_mul {α β : Type*} [Fintype α] [Fintype β]
    (c : ℝ) (u : α → ℝ) (v : β → ℝ) :
    (∑ a, ∑ b, c * u a * v b) = c * (∑ a, u a) * ∑ b, v b := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

/-- If `|ℓ (A i i) (Θ k l)| ≤ M` on the source diagonal and `T ∈ rowMarginalPolytope κ h`, then
`|gwCost ℓ A Θ T - offDiagGWCost ℓ A Θ T| ≤ M * ∑ i, (h i) ^ 2`. -/
theorem abs_gwCost_sub_offDiagGWCost_le {ι κ α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {ℓ : α → β → ℝ} {A : Matrix ι ι α} {Θ : Matrix κ κ β} {h : ι → ℝ}
    {T : Matrix ι κ ℝ} {M : ℝ} (hT : T ∈ rowMarginalPolytope κ h)
    (hM : ∀ i k l, |ℓ (A i i) (Θ k l)| ≤ M) :
    |gwCost ℓ A Θ T - offDiagGWCost ℓ A Θ T| ≤ M * ∑ i, (h i) ^ 2 := by
  rw [gwCost_sub_offDiagGWCost_eq_diag]
  calc
    |∑ i, ∑ k, ∑ l, ℓ (A i i) (Θ k l) * T i k * T i l|
      ≤ ∑ i, ∑ k, ∑ l, |ℓ (A i i) (Θ k l) * T i k * T i l| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ k, ∑ l, M * T i k * T i l := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hT.1 i k), abs_of_nonneg (hT.1 i l)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM i k l) (hT.1 i k)) (hT.1 i l)
    _ = M * ∑ i, (h i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_sum_mul_mul, hT.2 i, sq, mul_assoc]

private lemma sum_four_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
  calc
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l
      = ∑ p : ι × ι, ∑ q : κ × κ, F p.1 p.2 q.1 q.2 := by
          rw [← Fintype.sum_prod_type' (fun i j ↦ ∑ k, ∑ l, F i j k l)]
          exact Fintype.sum_congr _ _ fun p ↦
            (Fintype.sum_prod_type' (fun k l ↦ F p.1 p.2 k l)).symm
    _ = ∑ q : κ × κ, ∑ p : ι × ι, F p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ i, ∑ j, F i j k l := by
          rw [← Fintype.sum_prod_type' (fun k l ↦ ∑ i, ∑ j, F i j k l)]
          exact Fintype.sum_congr _ _ fun q ↦
            Fintype.sum_prod_type' (fun i j ↦ F i j q.1 q.2)

/-- **Decomposable inner-loss contraction** (Peyré–Cuturi–Solomon 2016, Proposition 1): if
`ℓ a b = f₁ a + f₂ b - h₁ a * h₂ b` and `T ∈ rowMarginalPolytope κ h`, the fourth-order sum
`gwCost ℓ A Θ T` reduces to marginal terms and a quadratic contraction. -/
theorem gwCost_of_decomp {ι κ α β : Type*} [Fintype ι] [Fintype κ] {ℓ : α → β → ℝ}
    {f₁ h₁ : α → ℝ} {f₂ h₂ : β → ℝ} (hℓ : ∀ a b, ℓ a b = f₁ a + f₂ b - h₁ a * h₂ b)
    (A : Matrix ι ι α) (Θ : Matrix κ κ β) {h : ι → ℝ} {T : Matrix ι κ ℝ}
    (hT : T ∈ rowMarginalPolytope κ h) :
    gwCost ℓ A Θ T =
      (∑ i, ∑ j, f₁ (A i j) * h i * h j) +
        (∑ k, ∑ l, f₂ (Θ k l) * colMarginal T k * colMarginal T l) -
        ∑ k, ∑ l, h₂ (Θ k l) * (∑ i, ∑ j, T i k * h₁ (A i j) * T j l) := by
  have h_f1 : ∑ i, ∑ j, ∑ k, ∑ l, f₁ (A i j) * T i k * T j l =
      ∑ i, ∑ j, f₁ (A i j) * h i * h j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [sum_sum_mul_mul, hT.2 i, hT.2 j]
  have h_f2 : ∑ i, ∑ j, ∑ k, ∑ l, f₂ (Θ k l) * T i k * T j l =
      ∑ k, ∑ l, f₂ (Θ k l) * colMarginal T k * colMarginal T l := by
    rw [sum_four_comm fun i j k l ↦ f₂ (Θ k l) * T i k * T j l]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [colMarginal_apply, sum_sum_mul_mul]
  have h_cross : ∑ i, ∑ j, ∑ k, ∑ l, h₁ (A i j) * h₂ (Θ k l) * T i k * T j l =
      ∑ k, ∑ l, h₂ (Θ k l) * (∑ i, ∑ j, T i k * h₁ (A i j) * T j l) := by
    rw [sum_four_comm fun i j k l ↦ h₁ (A i j) * h₂ (Θ k l) * T i k * T j l]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [gwCost_apply, hℓ, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    h_f1, h_f2, h_cross]

private lemma permMatrix_conj_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Θ : Matrix κ κ ℝ) (σ : Equiv.Perm κ) (a b : κ) :
    (σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) a b = Θ (σ a) (σ b) := by
  have h1 : σ.permMatrix ℝ * Θ = Θ.submatrix σ id := PEquiv.toMatrix_toPEquiv_mul σ Θ
  have h2 : (σ.permMatrix ℝ * Θ) * (σ.permMatrix ℝ)ᵀ =
      (Θ.submatrix σ id) * σ.symm.toPEquiv.toMatrix := by
    rw [h1, transpose_permMatrix, Equiv.Perm.inv_def]
  rw [h2, PEquiv.mul_toMatrix_toPEquiv]
  simp

private lemma sum_permMatrix_conj {ι κ α : Type*} [Fintype κ] [DecidableEq κ]
    (ℓ : α → ℝ → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ ℝ) (T : Matrix ι κ ℝ)
    (σ : Equiv.Perm κ) (i j : ι) :
    (∑ k, ∑ l, ℓ (A i j) ((σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) k l) * T i k * T j l) =
      ∑ k, ∑ l, ℓ (A i j) (Θ k l) * (T * σ.permMatrix ℝ) i k * (T * σ.permMatrix ℝ) j l := by
  simp only [permMatrix_conj_apply, mul_permMatrix_apply]
  symm
  rw [← Equiv.sum_comp σ fun k ↦ ∑ l, ℓ (A i j) (Θ k l) * T i (σ.symm k) * T j (σ.symm l)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Equiv.sum_comp σ fun l ↦ ℓ (A i j) (Θ (σ a) l) * T i (σ.symm (σ a)) * T j (σ.symm l)]
  simp

/-- **Target-permutation equivariance** of `Matrix.gwCost` for real-valued target kernels. -/
theorem gwCost_permMatrix_conj {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ℓ : α → ℝ → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ ℝ) (T : Matrix ι κ ℝ)
    (σ : Equiv.Perm κ) :
    gwCost ℓ A (σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) T =
      gwCost ℓ A Θ (T * σ.permMatrix ℝ) := by
  simp only [gwCost_apply, sum_permMatrix_conj]

/-- **Target-permutation equivariance** of `Matrix.offDiagGWCost` for real-valued target
kernels. -/
theorem offDiagGWCost_permMatrix_conj {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (ℓ : α → ℝ → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ ℝ) (T : Matrix ι κ ℝ)
    (σ : Equiv.Perm κ) :
    offDiagGWCost ℓ A (σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) T =
      offDiagGWCost ℓ A Θ (T * σ.permMatrix ℝ) := by
  simp only [offDiagGWCost_apply, sum_permMatrix_conj]

end GWCost

/-! ### 3. Discrepancies, attainment, and marginal minimization -/

section Discrepancies

/-- The **relational Gromov–Wasserstein discrepancy** between `(A, h)` and `(Θ, b)`: the infimum
of `Matrix.gwCost ℓ A Θ` over `Matrix.transportPolytope h b`. -/
noncomputable def gwDiscrepancy {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) (h : ι → ℝ) (Θ : Matrix κ κ β) (b : κ → ℝ) : ℝ :=
  sInf (gwCost ℓ A Θ '' transportPolytope h b)

/-- Definitional formula for `Matrix.gwDiscrepancy`. -/
theorem gwDiscrepancy_def {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) (h : ι → ℝ) (Θ : Matrix κ κ β) (b : κ → ℝ) :
    gwDiscrepancy ℓ A h Θ b = sInf (gwCost ℓ A Θ '' transportPolytope h b) := by
  rfl

private lemma isCompact_transportPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : ι → ℝ) (b : κ → ℝ) : IsCompact (transportPolytope h b) := by
  have heq : transportPolytope h b =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P h b} :=
    Set.ext fun _ ↦ mem_transportPolytope
  rw [heq]
  exact isCompact_setOf_nonneg_hasMarginals h b

private lemma csInf_image_le_of_isCompact {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → ℝ} (hs : IsCompact s) (hf : Continuous f) {x : X} (hx : x ∈ s) :
    sInf (f '' s) ≤ f x := by
  obtain ⟨p, _, hmin⟩ := hs.exists_isMinOn ⟨x, hx⟩ hf.continuousOn
  exact csInf_le ⟨f p, by rintro _ ⟨q, hq, rfl⟩; exact isMinOn_iff.mp hmin q hq⟩ ⟨x, hx, rfl⟩

private lemma csInf_image_eq_of_isMinOn {X : Type*} {s : Set X} {f : X → ℝ} {x : X}
    (hx : x ∈ s) (hmin : IsMinOn f s x) :
    sInf (f '' s) = f x :=
  IsLeast.csInf_eq ⟨⟨x, hx, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact isMinOn_iff.mp hmin q hq⟩

/-- Whenever `Matrix.transportPolytope h b` is nonempty, `Matrix.gwCost ℓ A Θ` attains its minimum
on `Matrix.transportPolytope h b`. -/
theorem exists_isMinOn_gwCost_transportPolytope {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    (ℓ : α → β → ℝ) (A : Matrix ι ι α) {h : ι → ℝ} (Θ : Matrix κ κ β) {b : κ → ℝ}
    (hne : (transportPolytope h b).Nonempty) :
    ∃ T ∈ transportPolytope h b, IsMinOn (gwCost ℓ A Θ) (transportPolytope h b) T :=
  (isCompact_transportPolytope h b).exists_isMinOn hne (continuous_gwCost ℓ A Θ).continuousOn

/-- Every feasible coupling `T ∈ transportPolytope h b` bounds `gwDiscrepancy ℓ A h Θ b` above. -/
theorem gwDiscrepancy_le_gwCost {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) {h : ι → ℝ} (Θ : Matrix κ κ β) {b : κ → ℝ} {T : Matrix ι κ ℝ}
    (hT : T ∈ transportPolytope h b) :
    gwDiscrepancy ℓ A h Θ b ≤ gwCost ℓ A Θ T :=
  csInf_image_le_of_isCompact (isCompact_transportPolytope h b) (continuous_gwCost ℓ A Θ) hT

/-- At any minimizer `T` on `Matrix.transportPolytope h b`, `Matrix.gwDiscrepancy` equals
`Matrix.gwCost ℓ A Θ T`. -/
theorem gwDiscrepancy_eq_of_isMinOn {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) {h : ι → ℝ} (Θ : Matrix κ κ β) {b : κ → ℝ} {T : Matrix ι κ ℝ}
    (hT : T ∈ transportPolytope h b)
    (hmin : IsMinOn (gwCost ℓ A Θ) (transportPolytope h b) T) :
    gwDiscrepancy ℓ A h Θ b = gwCost ℓ A Θ T :=
  csInf_image_eq_of_isMinOn hT hmin

/-- The **semi-relaxed Gromov–Wasserstein discrepancy** between `(A, h)` and `Θ`: the infimum of
`Matrix.gwCost ℓ A Θ` over `Matrix.rowMarginalPolytope κ h`. -/
noncomputable def semiRelaxedGW {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) (h : ι → ℝ) (Θ : Matrix κ κ β) : ℝ :=
  sInf (gwCost ℓ A Θ '' rowMarginalPolytope κ h)

/-- Definitional formula for `Matrix.semiRelaxedGW`. -/
theorem semiRelaxedGW_def {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) (h : ι → ℝ) (Θ : Matrix κ κ β) :
    semiRelaxedGW ℓ A h Θ = sInf (gwCost ℓ A Θ '' rowMarginalPolytope κ h) := by
  rfl

/-- The **off-diagonal semi-relaxed Gromov–Wasserstein discrepancy** between `(A, h)` and `Θ`: the
infimum of `Matrix.offDiagGWCost ℓ A Θ` over `Matrix.rowMarginalPolytope κ h`. -/
noncomputable def offDiagSemiRelaxedGW {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℓ : α → β → ℝ) (A : Matrix ι ι α) (h : ι → ℝ) (Θ : Matrix κ κ β) : ℝ :=
  sInf (offDiagGWCost ℓ A Θ '' rowMarginalPolytope κ h)

/-- Definitional formula for `Matrix.offDiagSemiRelaxedGW`. -/
theorem offDiagSemiRelaxedGW_def {ι κ α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (ℓ : α → β → ℝ) (A : Matrix ι ι α) (h : ι → ℝ) (Θ : Matrix κ κ β) :
    offDiagSemiRelaxedGW ℓ A h Θ = sInf (offDiagGWCost ℓ A Θ '' rowMarginalPolytope κ h) := by
  rfl

/-- Whenever `κ` is nonempty and `h` is nonnegative, `Matrix.gwCost ℓ A Θ` attains its minimum on
`Matrix.rowMarginalPolytope κ h`. -/
theorem exists_isMinOn_gwCost_rowMarginalPolytope {ι κ α β : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α) {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i)
    (Θ : Matrix κ κ β) :
    ∃ T ∈ rowMarginalPolytope κ h, IsMinOn (gwCost ℓ A Θ) (rowMarginalPolytope κ h) T :=
  (isCompact_rowMarginalPolytope κ h).exists_isMinOn (nonempty_rowMarginalPolytope κ hh)
    (continuous_gwCost ℓ A Θ).continuousOn

/-- Whenever `κ` is nonempty and `h` is nonnegative, `Matrix.offDiagGWCost ℓ A Θ` attains its
minimum on `Matrix.rowMarginalPolytope κ h`. -/
theorem exists_isMinOn_offDiagGWCost_rowMarginalPolytope {ι κ α β : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [Nonempty κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α) {h : ι → ℝ}
    (hh : ∀ i, 0 ≤ h i) (Θ : Matrix κ κ β) :
    ∃ T ∈ rowMarginalPolytope κ h, IsMinOn (offDiagGWCost ℓ A Θ) (rowMarginalPolytope κ h) T :=
  (isCompact_rowMarginalPolytope κ h).exists_isMinOn (nonempty_rowMarginalPolytope κ hh)
    (continuous_offDiagGWCost ℓ A Θ).continuousOn

/-- Every `T ∈ rowMarginalPolytope κ h` bounds `semiRelaxedGW ℓ A h Θ` above. -/
theorem semiRelaxedGW_le_gwCost {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) {h : ι → ℝ} (Θ : Matrix κ κ β) {T : Matrix ι κ ℝ}
    (hT : T ∈ rowMarginalPolytope κ h) :
    semiRelaxedGW ℓ A h Θ ≤ gwCost ℓ A Θ T :=
  csInf_image_le_of_isCompact (isCompact_rowMarginalPolytope κ h) (continuous_gwCost ℓ A Θ) hT

/-- Every `T ∈ rowMarginalPolytope κ h` bounds `offDiagSemiRelaxedGW ℓ A h Θ` above. -/
theorem offDiagSemiRelaxedGW_le_offDiagGWCost {ι κ α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α) {h : ι → ℝ} (Θ : Matrix κ κ β)
    {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) :
    offDiagSemiRelaxedGW ℓ A h Θ ≤ offDiagGWCost ℓ A Θ T :=
  csInf_image_le_of_isCompact (isCompact_rowMarginalPolytope κ h) (continuous_offDiagGWCost ℓ A Θ)
    hT

/-- At any minimizer `T` on `Matrix.rowMarginalPolytope κ h`, `Matrix.semiRelaxedGW` equals
`Matrix.gwCost ℓ A Θ T`. -/
theorem semiRelaxedGW_eq_of_isMinOn {ι κ α β : Type*} [Fintype ι] [Fintype κ] (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) {h : ι → ℝ} (Θ : Matrix κ κ β) {T : Matrix ι κ ℝ}
    (hT : T ∈ rowMarginalPolytope κ h)
    (hmin : IsMinOn (gwCost ℓ A Θ) (rowMarginalPolytope κ h) T) :
    semiRelaxedGW ℓ A h Θ = gwCost ℓ A Θ T :=
  csInf_image_eq_of_isMinOn hT hmin

/-- At any minimizer `T` on `Matrix.rowMarginalPolytope κ h`, `Matrix.offDiagSemiRelaxedGW` equals
`Matrix.offDiagGWCost ℓ A Θ T`. -/
theorem offDiagSemiRelaxedGW_eq_of_isMinOn {ι κ α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (ℓ : α → β → ℝ) (A : Matrix ι ι α) {h : ι → ℝ} (Θ : Matrix κ κ β)
    {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h)
    (hmin : IsMinOn (offDiagGWCost ℓ A Θ) (rowMarginalPolytope κ h) T) :
    offDiagSemiRelaxedGW ℓ A h Θ = offDiagGWCost ℓ A Θ T :=
  csInf_image_eq_of_isMinOn hT hmin

private lemma transportPolytope_nonempty_of_stdSimplex {ι κ : Type*} [Fintype ι] [Fintype κ]
    {h : ι → ℝ} (hh : h ∈ range fun s : StdSimplex ℝ ι ↦ (s.weights : ι → ℝ))
    (μ : StdSimplex ℝ κ) :
    (transportPolytope h (μ.weights : κ → ℝ)).Nonempty := by
  have hh' : IsProbDist h := isProbDist_iff_mem_stdSimplex.mpr hh
  refine ⟨of fun i k ↦ h i * μ.weights k, ?_⟩
  rw [mem_transportPolytope, hasMarginals_def]
  refine ⟨fun i k ↦ mul_nonneg (hh'.nonneg i) (μ.weights_nonneg k), fun i ↦ ?_, fun k ↦ ?_⟩
  · simp [← Finset.mul_sum, μ.total_of_fintype]
  · simp [← Finset.sum_mul, hh'.sum_eq_one]

/-- **Marginal-minimization identity** (Vincent-Cuaz et al. 2022, Equation (2)): for any source
weight vector `h` in the standard simplex and nonempty target index type `κ`, the semi-relaxed
Gromov–Wasserstein discrepancy equals the infimum of `Matrix.gwDiscrepancy` over target simplex
weights `μ : Convexity.StdSimplex ℝ κ`. -/
theorem semiRelaxedGW_eq_iInf_gwDiscrepancy {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (ℓ : α → β → ℝ) (A : Matrix ι ι α) {h : ι → ℝ}
    (hh : h ∈ range fun s : StdSimplex ℝ ι ↦ (s.weights : ι → ℝ)) (Θ : Matrix κ κ β) :
    semiRelaxedGW ℓ A h Θ = ⨅ μ : StdSimplex ℝ κ, gwDiscrepancy ℓ A h Θ (μ.weights : κ → ℝ) := by
  have hh' : IsProbDist h := isProbDist_iff_mem_stdSimplex.mpr hh
  obtain ⟨T₀, hT₀, hmin₀⟩ := exists_isMinOn_gwCost_rowMarginalPolytope ℓ A hh'.nonneg Θ
  rw [semiRelaxedGW_eq_of_isMinOn ℓ A Θ hT₀ hmin₀]
  have hle_all : ∀ μ : StdSimplex ℝ κ,
      gwCost ℓ A Θ T₀ ≤ gwDiscrepancy ℓ A h Θ (μ.weights : κ → ℝ) := by
    intro μ
    obtain ⟨P, hP, hPmin⟩ := exists_isMinOn_gwCost_transportPolytope ℓ A Θ
      (transportPolytope_nonempty_of_stdSimplex hh μ)
    rw [gwDiscrepancy_eq_of_isMinOn ℓ A Θ hP hPmin]
    exact isMinOn_iff.mp hmin₀ P (transportPolytope_subset_rowMarginalPolytope h _ hP)
  apply le_antisymm
  · exact le_ciInf hle_all
  · obtain ⟨μ₀, hμ₀⟩ := colMarginal_mem_stdSimplex hh hT₀
    have hμ₀' : (μ₀.weights : κ → ℝ) = colMarginal T₀ := hμ₀
    have hdd : BddBelow (range fun μ : StdSimplex ℝ κ ↦
        gwDiscrepancy ℓ A h Θ (μ.weights : κ → ℝ)) := by
      refine ⟨gwCost ℓ A Θ T₀, ?_⟩
      rintro _ ⟨μ, rfl⟩
      exact hle_all μ
    refine (ciInf_le hdd μ₀).trans ?_
    rw [hμ₀']
    exact gwDiscrepancy_le_gwCost ℓ A Θ (mem_transportPolytope_colMarginal hT₀)

/-! ### 4. Target-permutation invariance and zero-padding embeddings -/

private lemma sInf_image_rowMarginalPolytope_permMatrix_conj {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (F : Matrix κ κ ℝ → Matrix ι κ ℝ → ℝ) (h : ι → ℝ) (Θ : Matrix κ κ ℝ)
    (σ : Equiv.Perm κ)
    (hconj : ∀ T, F (σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) T = F Θ (T * σ.permMatrix ℝ)) :
    sInf (F (σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) '' rowMarginalPolytope κ h) =
      sInf (F Θ '' rowMarginalPolytope κ h) := by
  congr 1
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T * σ.permMatrix ℝ, (mul_permMatrix_mem_rowMarginalPolytope_iff σ).mpr hT,
      (hconj T).symm⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T * (σ⁻¹).permMatrix ℝ, (mul_permMatrix_mem_rowMarginalPolytope_iff σ⁻¹).mpr hT, ?_⟩
    rw [hconj, Matrix.mul_assoc, ← permMatrix_mul, mul_inv_cancel, permMatrix_one, Matrix.mul_one]

/-- **Target-permutation invariance** of `Matrix.semiRelaxedGW`. -/
theorem semiRelaxedGW_permMatrix_conj {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (ℓ : α → ℝ → ℝ) (A : Matrix ι ι α) (h : ι → ℝ) (Θ : Matrix κ κ ℝ) (σ : Equiv.Perm κ) :
    semiRelaxedGW ℓ A h (σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) =
      semiRelaxedGW ℓ A h Θ :=
  sInf_image_rowMarginalPolytope_permMatrix_conj (gwCost ℓ A) h Θ σ fun T ↦
    gwCost_permMatrix_conj ℓ A Θ T σ

/-- **Target-permutation invariance** of `Matrix.offDiagSemiRelaxedGW`. -/
theorem offDiagSemiRelaxedGW_permMatrix_conj {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ℓ : α → ℝ → ℝ) (A : Matrix ι ι α) (h : ι → ℝ)
    (Θ : Matrix κ κ ℝ) (σ : Equiv.Perm κ) :
    offDiagSemiRelaxedGW ℓ A h (σ.permMatrix ℝ * Θ * (σ.permMatrix ℝ)ᵀ) =
      offDiagSemiRelaxedGW ℓ A h Θ :=
  sInf_image_rowMarginalPolytope_permMatrix_conj (offDiagGWCost ℓ A) h Θ σ fun T ↦
    offDiagGWCost_permMatrix_conj ℓ A Θ T σ

/-- **Column zero-padding** of a coupling matrix `T : Matrix ι κ ℝ` along an embedding
`e : κ ↪ κ'`, setting columns outside `Set.range e` to `0`. -/
noncomputable def padColsEmb {ι κ κ' : Type*} (e : κ ↪ κ') (T : Matrix ι κ ℝ) : Matrix ι κ' ℝ :=
  of fun i ↦ Function.extend e (T i) (0 : κ' → ℝ)

/-- Definitional formula for `Matrix.padColsEmb`. -/
theorem padColsEmb_def {ι κ κ' : Type*} (e : κ ↪ κ') (T : Matrix ι κ ℝ) :
    padColsEmb e T = of fun i ↦ Function.extend e (T i) (0 : κ' → ℝ) := by
  rfl

/-- Evaluating `Matrix.padColsEmb e T` at an embedded column `e k` recovers `T i k`. -/
@[simp]
theorem padColsEmb_apply_embed {ι κ κ' : Type*} (e : κ ↪ κ') (T : Matrix ι κ ℝ) (i : ι)
    (k : κ) :
    padColsEmb e T i (e k) = T i k := by
  rw [padColsEmb_def, of_apply]
  exact e.injective.extend_apply (T i) (0 : κ' → ℝ) k

/-- Evaluating `Matrix.padColsEmb e T` outside `Set.range e` yields `0`. -/
@[simp]
theorem padColsEmb_apply_of_notMem_range {ι κ κ' : Type*} (e : κ ↪ κ') (T : Matrix ι κ ℝ)
    (i : ι) {k' : κ'} (hk' : k' ∉ range e) :
    padColsEmb e T i k' = 0 := by
  rw [padColsEmb_def, of_apply]
  exact Function.extend_apply' (T i) (0 : κ' → ℝ) k' hk'

private lemma sum_comp_embedding_eq {κ κ' : Type*} [Fintype κ] [Fintype κ'] (e : κ ↪ κ')
    (g : κ' → ℝ) (hg : ∀ k', k' ∉ range e → g k' = 0) :
    ∑ k', g k' = ∑ k, g (e k) := by
  classical
  have hsub : Finset.univ.map e ⊆ (Finset.univ : Finset κ') := Finset.subset_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  intro k' _ hk'
  apply hg k'
  rintro ⟨k, rfl⟩
  exact hk' (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩)

/-- Zero-padding columns along `e : κ ↪ κ'` maps `Matrix.rowMarginalPolytope κ h` into
`Matrix.rowMarginalPolytope κ' h`. -/
theorem padColsEmb_mem_rowMarginalPolytope {ι κ κ' : Type*} [Fintype κ] [Fintype κ']
    (e : κ ↪ κ') {h : ι → ℝ} {T : Matrix ι κ ℝ} (hT : T ∈ rowMarginalPolytope κ h) :
    padColsEmb e T ∈ rowMarginalPolytope κ' h := by
  refine ⟨fun i k' ↦ ?_, fun i ↦ ?_⟩
  · by_cases hk' : k' ∈ range e
    · obtain ⟨k, rfl⟩ := hk'
      simpa using hT.1 i k
    · simp [padColsEmb_apply_of_notMem_range e T i hk']
  · rw [sum_comp_embedding_eq e (padColsEmb e T i)
      (fun k' hk' ↦ padColsEmb_apply_of_notMem_range e T i hk')]
    simp [hT.2 i]

/-- **Target-kernel padding** of `Θ : Matrix κ κ β` along an embedding `e : κ ↪ κ'` by a default
entry `θ₀ : β` outside `Set.range e ×ˢ Set.range e`. -/
noncomputable def padTarget {κ κ' β : Type*} (e : κ ↪ κ') (θ₀ : β) (Θ : Matrix κ κ β) :
    Matrix κ' κ' β :=
  of fun k' l' ↦
    Function.extend (fun p : κ × κ ↦ (e p.1, e p.2)) (fun p ↦ Θ p.1 p.2) (fun _ ↦ θ₀) (k', l')

/-- Definitional formula for `Matrix.padTarget`. -/
theorem padTarget_def {κ κ' β : Type*} (e : κ ↪ κ') (θ₀ : β) (Θ : Matrix κ κ β) :
    padTarget e θ₀ Θ =
      of fun k' l' ↦ Function.extend (fun p : κ × κ ↦ (e p.1, e p.2)) (fun p ↦ Θ p.1 p.2)
        (fun _ ↦ θ₀) (k', l') := by
  rfl

/-- Evaluating `Matrix.padTarget e θ₀ Θ` on embedded indices `(e k, e l)` recovers `Θ k l`. -/
@[simp]
theorem padTarget_apply_embed {κ κ' β : Type*} (e : κ ↪ κ') (θ₀ : β) (Θ : Matrix κ κ β)
    (k l : κ) :
    padTarget e θ₀ Θ (e k) (e l) = Θ k l := by
  rw [padTarget_def, of_apply]
  have hinj : Function.Injective (fun p : κ × κ ↦ (e p.1, e p.2)) := by
    rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
    exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
  exact hinj.extend_apply (fun p : κ × κ ↦ Θ p.1 p.2) (fun _ ↦ θ₀) (k, l)

/-- Evaluating `Matrix.padTarget e θ₀ Θ` when the row index lies outside `Set.range e` gives
`θ₀`. -/
@[simp]
theorem padTarget_apply_of_notMem_range_left {κ κ' β : Type*} (e : κ ↪ κ') (θ₀ : β)
    (Θ : Matrix κ κ β) {k' : κ'} (hk' : k' ∉ range e) (l' : κ') :
    padTarget e θ₀ Θ k' l' = θ₀ := by
  rw [padTarget_def, of_apply]
  refine Function.extend_apply' (fun p : κ × κ ↦ Θ p.1 p.2) (fun _ ↦ θ₀) (k', l') ?_
  rintro ⟨⟨k, _⟩, h⟩
  exact hk' ⟨k, (Prod.mk.inj h).1⟩

/-- Evaluating `Matrix.padTarget e θ₀ Θ` when the column index lies outside `Set.range e` gives
`θ₀`. -/
@[simp]
theorem padTarget_apply_of_notMem_range_right {κ κ' β : Type*} (e : κ ↪ κ') (θ₀ : β)
    (Θ : Matrix κ κ β) (k' : κ') {l' : κ'} (hl' : l' ∉ range e) :
    padTarget e θ₀ Θ k' l' = θ₀ := by
  rw [padTarget_def, of_apply]
  refine Function.extend_apply' (fun p : κ × κ ↦ Θ p.1 p.2) (fun _ ↦ θ₀) (k', l') ?_
  rintro ⟨⟨_, l⟩, h⟩
  exact hl' ⟨l, (Prod.mk.inj h).2⟩

private lemma sum_padTarget_padColsEmb {ι κ κ' α β : Type*} [Fintype κ] [Fintype κ']
    (e : κ ↪ κ') (θ₀ : β) (ℓ : α → β → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ β)
    (T : Matrix ι κ ℝ) (i j : ι) :
    (∑ k', ∑ l', ℓ (A i j) (padTarget e θ₀ Θ k' l') * padColsEmb e T i k' *
        padColsEmb e T j l') =
      ∑ k, ∑ l, ℓ (A i j) (Θ k l) * T i k * T j l := by
  rw [sum_comp_embedding_eq e]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_comp_embedding_eq e]
    · simp
    · intro l' hl'
      simp [padColsEmb_apply_of_notMem_range e T j hl']
  · intro k' hk'
    simp [padColsEmb_apply_of_notMem_range e T i hk']

/-- Padding `T` by zero columns and `Θ` by `θ₀` along `e : κ ↪ κ'` preserves `Matrix.gwCost`
identically. -/
theorem gwCost_padTarget_padColsEmb {ι κ κ' α β : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    (e : κ ↪ κ') (θ₀ : β) (ℓ : α → β → ℝ) (A : Matrix ι ι α) (Θ : Matrix κ κ β)
    (T : Matrix ι κ ℝ) :
    gwCost ℓ A (padTarget e θ₀ Θ) (padColsEmb e T) = gwCost ℓ A Θ T := by
  simp only [gwCost_apply, sum_padTarget_padColsEmb]

/-- Padding `T` by zero columns and `Θ` by `θ₀` along `e : κ ↪ κ'` preserves
`Matrix.offDiagGWCost` identically. -/
theorem offDiagGWCost_padTarget_padColsEmb {ι κ κ' α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype κ'] (e : κ ↪ κ') (θ₀ : β) (ℓ : α → β → ℝ) (A : Matrix ι ι α)
    (Θ : Matrix κ κ β) (T : Matrix ι κ ℝ) :
    offDiagGWCost ℓ A (padTarget e θ₀ Θ) (padColsEmb e T) = offDiagGWCost ℓ A Θ T := by
  simp only [offDiagGWCost_apply, sum_padTarget_padColsEmb]

/-- Padding a target kernel `Θ` along `e : κ ↪ κ'` does not increase `Matrix.semiRelaxedGW`
whenever `κ` is nonempty and `h` is nonnegative. -/
theorem semiRelaxedGW_padTarget_le {ι κ κ' α β : Type*} [Fintype ι] [Fintype κ] [Fintype κ']
    [Nonempty κ] (e : κ ↪ κ') (θ₀ : β) (ℓ : α → β → ℝ) (A : Matrix ι ι α) {h : ι → ℝ}
    (hh : ∀ i, 0 ≤ h i) (Θ : Matrix κ κ β) :
    semiRelaxedGW ℓ A h (padTarget e θ₀ Θ) ≤ semiRelaxedGW ℓ A h Θ := by
  obtain ⟨T, hT, hmin⟩ := exists_isMinOn_gwCost_rowMarginalPolytope ℓ A hh Θ
  rw [semiRelaxedGW_eq_of_isMinOn ℓ A Θ hT hmin,
    ← gwCost_padTarget_padColsEmb e θ₀ ℓ A Θ T]
  exact semiRelaxedGW_le_gwCost ℓ A (padTarget e θ₀ Θ) (padColsEmb_mem_rowMarginalPolytope e hT)

/-- Padding a target kernel `Θ` along `e : κ ↪ κ'` does not increase
`Matrix.offDiagSemiRelaxedGW` whenever `κ` is nonempty and `h` is nonnegative. -/
theorem offDiagSemiRelaxedGW_padTarget_le {ι κ κ' α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype κ'] [Nonempty κ] (e : κ ↪ κ') (θ₀ : β) (ℓ : α → β → ℝ)
    (A : Matrix ι ι α) {h : ι → ℝ} (hh : ∀ i, 0 ≤ h i) (Θ : Matrix κ κ β) :
    offDiagSemiRelaxedGW ℓ A h (padTarget e θ₀ Θ) ≤ offDiagSemiRelaxedGW ℓ A h Θ := by
  obtain ⟨T, hT, hmin⟩ := exists_isMinOn_offDiagGWCost_rowMarginalPolytope ℓ A hh Θ
  rw [offDiagSemiRelaxedGW_eq_of_isMinOn ℓ A Θ hT hmin,
    ← offDiagGWCost_padTarget_padColsEmb e θ₀ ℓ A Θ T]
  exact offDiagSemiRelaxedGW_le_offDiagGWCost ℓ A (padTarget e θ₀ Θ)
    (padColsEmb_mem_rowMarginalPolytope e hT)

end Discrepancies

end Matrix
