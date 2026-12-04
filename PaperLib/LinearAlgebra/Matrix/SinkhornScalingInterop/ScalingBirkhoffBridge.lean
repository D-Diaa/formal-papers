module

public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticExistence
public import PaperLib.LinearAlgebra.Matrix.SymmetricSinkhorn
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Data.Matrix.Sinkhorn.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Diagonal Scaling, Transport Polytope, and Birkhoff Contraction Bridges

This module establishes cross-stack interoperability bridges connecting:

1. **Symmetric and general diagonal scaling** (`Matrix.IsSymmetricDiagonalScaling`,
   `Matrix.IsDiagonalScaling`, `Matrix.diagonal`, `Matrix.HasMarginals`): equivalences between
   symmetric diagonal scaling, two-sided diagonal scaling, matrix products
   `diagonal u * K * diagonal v`, transpose and equivalence reindexing covariance, projective
   uniqueness of positive scaling factors up to a scalar `r > 0` (`u = r • u'`, `v = r⁻¹ • v'`),
   unit ratio-product preservation, and zero Hilbert projective distance between two positive
   factorizations of the same matrix.
2. **Transport polytopes and doubly stochastic sets** (`Matrix.transportPolytope`,
   `Matrix.doublyStochastic`, `Matrix.doublyStochasticArray`): membership and sum equivalences,
   set equalities `doublyStochastic ℝ ι = transportPolytope 1 1` and
   `doublyStochasticArray ℝ α β = transportPolytope (fun _ ↦ |β|) (fun _ ↦ |α|)`, invariance under
   transpose, positive scalar multiplication, and index reindexing, convexity, compactness, and the
   nonemptiness criterion.
3. **Constructive northwest-corner and minimal-support realizations** (`Matrix.nwTransport`,
   `Matrix.minSupportDSA`): membership of `(Matrix.nwTransport r c).map (Nat.cast : ℕ → ℝ)` in
   `Matrix.transportPolytope` under mass balance, nonemptiness from natural-number marginals,
   support-cardinality bound `m + n - 1` and bipartite support acyclicity after casting to `ℝ`,
   and polytope membership of `Matrix.minSupportDSA ℝ α β`.
4. **Birkhoff projective contraction and Sinkhorn convergence** (`TauCeti.hilbertProjectiveDist`,
   `Matrix.projectiveDiameter`, `Matrix.sinkhornStep`, `Matrix.sinkhornPlan`): single-step and
   iterated contraction bounds with `0 ≤ tanh (Δ(K) / 4) ^ 2 < 1`, explicit entry-bound contraction
   estimate `((M - m) / (M + m)) ^ 2`, homogeneity of `sinkhornStep` and projective invariance of
   `sinkhornPlan`, exact polytope membership at fixed points and in the next-step limit,
   convergence into `Matrix.doublyStochastic ℝ ι`, and symmetric Sinkhorn half-step contraction.
5. **Non-vacuity and sharpness witnesses**: concrete `2 × 2` symmetric scaling and Birkhoff
   contraction witness with contraction factor `1 / 9`, unbalanced-marginal sharpness counterexample
   for `Matrix.nwTransport`, and zero-entry kernel sharpness counterexample for factor-ratio
   uniqueness.

## Main declarations

* `LinearAlgebra.SinkhornScalingInterop.isSymmetricScaling_to_isDiagonalScaling`
* `LinearAlgebra.SinkhornScalingInterop.isSymmetricScaling_iff_isDiagonalScaling`
* `LinearAlgebra.SinkhornScalingInterop.isDiagonalScaling_iff_diagonal_mul_mul_diagonal`
* `LinearAlgebra.SinkhornScalingInterop.isDiagonalScaling_diagonal_mul_mul_diagonal`
* `LinearAlgebra.SinkhornScalingInterop.isDiagonalScaling_transpose_iff`
* `LinearAlgebra.SinkhornScalingInterop.isDiagonalScaling_submatrix_equiv_iff`
* `LinearAlgebra.SinkhornScalingInterop.isSymmetricScaling_of_isDiagonalScaling_symm`
* `LinearAlgebra.SinkhornScalingInterop.diagonalScaling_unique_positive_ratios`
* `LinearAlgebra.SinkhornScalingInterop.diagonalScaling_ratio_product_eq_one`
* `LinearAlgebra.SinkhornScalingInterop.diagonalScaling_hilbertProjectiveDist_eq_zero`
* `LinearAlgebra.SinkhornScalingInterop.existsUnique_isDiagonalScaling_mem_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.exists_symmetric_isDiagonalScaling_mem_doublyStochastic`
* `LinearAlgebra.SinkhornScalingInterop.hasMarginals_iff_mem_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.mem_transportPolytope_iff_sum`
* `LinearAlgebra.SinkhornScalingInterop.mem_doublyStochastic_iff_mem_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.doublyStochastic_eq_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.mem_doublyStochasticArray_iff_mem_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.doublyStochasticArray_eq_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.transpose_mem_transportPolytope_iff`
* `LinearAlgebra.SinkhornScalingInterop.smul_mem_transportPolytope_iff`
* `LinearAlgebra.SinkhornScalingInterop.reindex_mem_transportPolytope_iff`
* `LinearAlgebra.SinkhornScalingInterop.convex_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.isCompact_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.transportPolytope_nonempty_iff`
* `LinearAlgebra.SinkhornScalingInterop.nwTransport_mem_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.transportPolytope_nonempty_of_nat_marginals`
* `LinearAlgebra.SinkhornScalingInterop.ncard_entrySupport_nwTransport_cast_le`
* `LinearAlgebra.SinkhornScalingInterop.isAcyclic_supportGraph_nwTransport_cast`
* `LinearAlgebra.SinkhornScalingInterop.minSupportDSA_mem_transportPolytope`
* `LinearAlgebra.SinkhornScalingInterop.hilbertProjective_sinkhornStep_contraction`
* `LinearAlgebra.SinkhornScalingInterop.hilbertProjective_sinkhornStep_iterate_contraction`
* `LinearAlgebra.SinkhornScalingInterop.tanh_projectiveDiameter_sq_le_of_bounds`
* `LinearAlgebra.SinkhornScalingInterop.sinkhornStep_smul_pos`
* `LinearAlgebra.SinkhornScalingInterop.sinkhornPlan_smul_pos`
* `LinearAlgebra.SinkhornScalingInterop.sinkhornPlan_mem_transportPolytope_of_fixed`
* `LinearAlgebra.SinkhornScalingInterop.sinkhornPlan_mem_transportPolytope_fixed_next`
* `LinearAlgebra.SinkhornScalingInterop.tendsto_sinkhornPlan_mem_doublyStochastic`
* `LinearAlgebra.SinkhornScalingInterop.symm_sinkhornUpdate_contraction`
* `LinearAlgebra.SinkhornScalingInterop.finTwo_sinkhorn_birkhoff_bridge_witness`
* `LinearAlgebra.SinkhornScalingInterop.not_nwTransport_mem_transportPolytope_of_unbalanced`
* `LinearAlgebra.SinkhornScalingInterop.not_diagonalScaling_unique_ratios_zeroKernel`
-/

public section

namespace LinearAlgebra.SinkhornScalingInterop

open Matrix Real Filter Topology TauCeti
open scoped BigOperators

section DiagonalScalingBridges

variable {ι κ : Type*}

/-- Every symmetric diagonal scaling `IsSymmetricDiagonalScaling P K v` is a two-sided diagonal
scaling `IsDiagonalScaling P K v v`. -/
theorem isSymmetricScaling_to_isDiagonalScaling {P K : Matrix ι ι ℝ} {v : ι → ℝ}
    (h : IsSymmetricDiagonalScaling P K v) : IsDiagonalScaling P K v v :=
  (isSymmetricDiagonalScaling_def P K v).1 h

/-- Symmetric diagonal scaling `IsSymmetricDiagonalScaling P K v` is equivalent to two-sided
diagonal scaling `IsDiagonalScaling P K v v` with identical row and column factors. -/
theorem isSymmetricScaling_iff_isDiagonalScaling (P K : Matrix ι ι ℝ) (v : ι → ℝ) :
    IsSymmetricDiagonalScaling P K v ↔ IsDiagonalScaling P K v v :=
  isSymmetricDiagonalScaling_def P K v

/-- Over finite decidable index types, `IsDiagonalScaling P K u v` holds if and only if `P`
equals the matrix product `diagonal u * K * diagonal v`. -/
theorem isDiagonalScaling_iff_diagonal_mul_mul_diagonal [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (P K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsDiagonalScaling P K u v ↔ P = diagonal u * K * diagonal v := by
  rw [isDiagonalScaling_def, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [mul_diagonal, diagonal_mul]

/-- For any real matrix `K` and vectors `u`, `v`, the product `diagonal u * K * diagonal v` is a
diagonal scaling of `K` by `u` and `v`. -/
theorem isDiagonalScaling_diagonal_mul_mul_diagonal [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsDiagonalScaling (diagonal u * K * diagonal v) K u v :=
  (isDiagonalScaling_iff_diagonal_mul_mul_diagonal _ K u v).2 rfl

/-- Transposition intertwines two-sided diagonal scaling by swapping the row and column factors. -/
theorem isDiagonalScaling_transpose_iff (P K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsDiagonalScaling Pᵀ Kᵀ v u ↔ IsDiagonalScaling P K u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.transpose⟩
  rw [isDiagonalScaling_def] at h ⊢
  intro i j
  calc P i j = Pᵀ j i := rfl
    _ = v j * Kᵀ j i * u i := h j i
    _ = u i * K i j * v j := by rw [transpose_apply]; ring

/-- Reindexing rows and columns by equivalences preserves two-sided diagonal scaling while
transporting the row and column factor vectors. -/
theorem isDiagonalScaling_submatrix_equiv_iff {ι' κ' : Type*} (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ)
    (P K : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    IsDiagonalScaling (P.submatrix e₁ e₂) (K.submatrix e₁ e₂) (u ∘ e₁) (v ∘ e₂) ↔
      IsDiagonalScaling P K u v := by
  simp only [isDiagonalScaling_def, submatrix_apply, Function.comp_apply]
  refine ⟨fun h i j ↦ ?_, fun h i' j' ↦ h (e₁ i') (e₂ j')⟩
  simpa only [Equiv.apply_symm_apply] using h (e₁.symm i) (e₂.symm j)

/-- A two-sided positive diagonal scaling `P` of a symmetric strictly positive kernel `K` that is
symmetric (`Pᵀ = P`) coincides with a symmetric diagonal scaling `IsSymmetricDiagonalScaling P K w`
for a strictly positive factor vector `w`. -/
theorem isSymmetricScaling_of_isDiagonalScaling_symm [Nonempty ι] {P K : Matrix ι ι ℝ}
    {u v : ι → ℝ} (hP : IsDiagonalScaling P K u v) (hPsymm : Pᵀ = P) (hKsymm : Kᵀ = K)
    (hK : ∀ i j, 0 < K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ IsSymmetricDiagonalScaling P K w := by
  have hPt : IsDiagonalScaling P K v u := by
    have ht := hP.transpose
    rwa [hPsymm, hKsymm] at ht
  obtain ⟨r, -, hur, _⟩ :=
    hP.exists_eq_rescale_factors hPt (fun i j ↦ (hK i j).ne')
      (fun i ↦ (hv i).ne') (fun j ↦ (hu j).ne')
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr_pos : 0 < r := pos_of_mul_pos_left (hur i₀ ▸ hu i₀) (hv i₀).le
  let w : ι → ℝ := fun i ↦ Real.sqrt r * v i
  refine ⟨w, fun i ↦ mul_pos (Real.sqrt_pos.2 hr_pos) (hv i), ?_⟩
  rw [isSymmetricScaling_iff_isDiagonalScaling, isDiagonalScaling_def]
  intro i j
  have hPij : P i j = u i * K i j * v j := (isDiagonalScaling_def P K u v).1 hP i j
  calc P i j = u i * K i j * v j := hPij
    _ = (r * v i) * K i j * v j := by rw [hur i]
    _ = ((Real.sqrt r * Real.sqrt r) * v i) * K i j * v j := by
        rw [Real.mul_self_sqrt hr_pos.le]
    _ = w i * K i j * w j := by dsimp [w]; ring

/-- Projective uniqueness of positive Sinkhorn-Knopp diagonal scalings: two positive diagonal
scalings `P` and `P'` of a strictly positive kernel `K` having the same marginals `(a, b)` satisfy
`P = P'`, and their scaling vectors agree up to a single positive scalar `r > 0`. -/
theorem diagonalScaling_unique_positive_ratios [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {P P' K : Matrix ι κ ℝ} {u u' : ι → ℝ} {v v' : κ → ℝ}
    (hP : IsDiagonalScaling P K u v) (hP' : IsDiagonalScaling P' K u' v')
    (hK : ∀ i j, 0 < K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hu' : ∀ i, 0 < u' i) (hv' : ∀ j, 0 < v' j) {a : ι → ℝ} {b : κ → ℝ}
    (hPm : HasMarginals P a b) (hP'm : HasMarginals P' a b) :
    P = P' ∧ ∃ r : ℝ, 0 < r ∧ (∀ i, u i = r * u' i) ∧ ∀ j, v j = r⁻¹ * v' j := by
  have hPP' : P = P' := hP.eq_of_hasMarginals hP' hK hu hv hu' hv' hPm hP'm
  have hP'' : IsDiagonalScaling P K u' v' := hPP' ▸ hP'
  obtain ⟨r, -, hur, hvr⟩ :=
    hP.exists_eq_rescale_factors hP'' (fun i j ↦ (hK i j).ne')
      (fun i ↦ (hu' i).ne') (fun j ↦ (hv' j).ne')
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hr_pos : 0 < r := pos_of_mul_pos_left (hur i₀ ▸ hu i₀) (hu' i₀).le
  exact ⟨hPP', r, hr_pos, hur, hvr⟩

/-- For any two positive diagonal scalings of a strictly positive kernel with identical marginals,
every cross-ratio product `(u i / u' i) * (v j / v' j)` equals `1`. -/
theorem diagonalScaling_ratio_product_eq_one [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {P P' K : Matrix ι κ ℝ} {u u' : ι → ℝ} {v v' : κ → ℝ}
    (hP : IsDiagonalScaling P K u v) (hP' : IsDiagonalScaling P' K u' v')
    (hK : ∀ i j, 0 < K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hu' : ∀ i, 0 < u' i) (hv' : ∀ j, 0 < v' j) {a : ι → ℝ} {b : κ → ℝ}
    (hPm : HasMarginals P a b) (hP'm : HasMarginals P' a b) (i : ι) (j : κ) :
    (u i / u' i) * (v j / v' j) = 1 := by
  obtain ⟨-, r, hr, hur, hvr⟩ :=
    diagonalScaling_unique_positive_ratios hP hP' hK hu hv hu' hv' hPm hP'm
  rw [hur i, hvr j]
  have hu'i : u' i ≠ 0 := (hu' i).ne'
  have hv'j : v' j ≠ 0 := (hv' j).ne'
  have hr0 : r ≠ 0 := hr.ne'
  field_simp

/-- Two positive diagonal scalings of a strictly positive kernel with identical marginals have zero
Hilbert projective distance between their row factor vectors and between their column factor
vectors. -/
theorem diagonalScaling_hilbertProjectiveDist_eq_zero [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {P P' K : Matrix ι κ ℝ} {u u' : ι → ℝ} {v v' : κ → ℝ}
    (hP : IsDiagonalScaling P K u v) (hP' : IsDiagonalScaling P' K u' v')
    (hK : ∀ i j, 0 < K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hu' : ∀ i, 0 < u' i) (hv' : ∀ j, 0 < v' j) {a : ι → ℝ} {b : κ → ℝ}
    (hPm : HasMarginals P a b) (hP'm : HasMarginals P' a b) :
    hilbertProjectiveDist u u' = 0 ∧ hilbertProjectiveDist v v' = 0 := by
  obtain ⟨-, r, hr, hur, hvr⟩ :=
    diagonalScaling_unique_positive_ratios hP hP' hK hu hv hu' hv' hPm hP'm
  refine ⟨?_, ?_⟩
  · exact (hilbertProjectiveDist_eq_zero_iff hu hu').2 ⟨r, hr, funext hur⟩
  · exact (hilbertProjectiveDist_eq_zero_iff hv hv').2 ⟨r⁻¹, inv_pos.2 hr, funext hvr⟩

/-- **Existence and uniqueness of the Sinkhorn-Knopp scaling in `transportPolytope`**: for a
strictly positive kernel `K` and strictly positive marginals `a`, `b` of equal total mass, there
exists a unique matrix `P ∈ transportPolytope a b` admitting positive diagonal scaling factors
`(u, v)` of `K`. -/
theorem existsUnique_isDiagonalScaling_mem_transportPolytope [Fintype ι] [Fintype κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) :
    ∃! P : Matrix ι κ ℝ, P ∈ transportPolytope a b ∧
      ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧ IsDiagonalScaling P K u v := by
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ := exists_sinkhorn_scaling hK ha hb hmass
  let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ u i * K i j * v j
  have hP_scale : IsDiagonalScaling P K u v :=
    (isDiagonalScaling_def P K u v).2 fun i j ↦ of_apply _ i j
  have hP_marg : HasMarginals P a b := hP_scale.hasMarginals a b hrow hcol
  have hP_mem : P ∈ transportPolytope a b :=
    mem_transportPolytope.2 ⟨fun i j ↦ (hP_scale.pos hK hu hv i j).le, hP_marg⟩
  refine ⟨P, ⟨hP_mem, u, v, hu, hv, hP_scale⟩, ?_⟩
  rintro P' ⟨hP'mem, u', v', hu', hv', hP'_scale⟩
  exact hP'_scale.eq_of_hasMarginals hP_scale hK hu' hv' hu hv
    (mem_transportPolytope.1 hP'mem).2 hP_marg

/-- **Symmetric Sinkhorn-Knopp scaling into `Matrix.doublyStochastic`**: every strictly positive
symmetric kernel `K : Matrix ι ι ℝ` admits a strictly positive vector `v` whose symmetric diagonal
scaling `diagonal v * K * diagonal v` belongs to `Matrix.doublyStochastic ℝ ι`. -/
theorem exists_symmetric_isDiagonalScaling_mem_doublyStochastic [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K) (hK : ∀ i j, 0 < K i j) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
      IsSymmetricDiagonalScaling (diagonal v * K * diagonal v) K v ∧
      diagonal v * K * diagonal v ∈ doublyStochastic ℝ ι := by
  obtain ⟨v, hv, hscale, hrow, hcol⟩ := exists_symmetric_bistochastic_scaling hKsymm hK
  refine ⟨v, hv, hscale, ?_⟩
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ (hscale.pos hK hv i j).le, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [mulVec, dotProduct] using congrFun hrow i
  · simpa [mulVec, dotProduct, transpose_apply] using congrFun hcol j

end DiagonalScalingBridges

section TransportPolytopeBridges

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

/-- For an entrywise nonnegative matrix `P`, having marginals `(a, b)` is equivalent to membership
in `Matrix.transportPolytope a b`. -/
theorem hasMarginals_iff_mem_transportPolytope {P : Matrix ι κ ℝ} (hP : ∀ i j, 0 ≤ P i j)
    (a : ι → ℝ) (b : κ → ℝ) :
    HasMarginals P a b ↔ P ∈ transportPolytope a b := by
  rw [mem_transportPolytope]
  exact ⟨fun h ↦ ⟨hP, h⟩, fun h ↦ h.2⟩

/-- Explicit entrywise sum characterization of membership in `Matrix.transportPolytope a b`. -/
theorem mem_transportPolytope_iff_sum (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    P ∈ transportPolytope a b ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = a i) ∧ (∀ j, ∑ i, P i j = b j) := by
  rw [mem_transportPolytope, hasMarginals_def]

/-- A square real matrix belongs to Mathlib's `Matrix.doublyStochastic ℝ ι` if and only if it
belongs to `Matrix.transportPolytope (fun _ ↦ 1) (fun _ ↦ 1)`. -/
theorem mem_doublyStochastic_iff_mem_transportPolytope [DecidableEq ι] (P : Matrix ι ι ℝ) :
    P ∈ doublyStochastic ℝ ι ↔ P ∈ transportPolytope (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ 1) := by
  rw [mem_doublyStochastic_iff_sum, mem_transportPolytope_iff_sum]

/-- Set-level identification of Mathlib's Birkhoff polytope `Matrix.doublyStochastic ℝ ι` with
`Matrix.transportPolytope (fun _ ↦ 1) (fun _ ↦ 1)`. -/
theorem doublyStochastic_eq_transportPolytope [DecidableEq ι] :
    (doublyStochastic ℝ ι : Set (Matrix ι ι ℝ)) =
      transportPolytope (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ 1) := by
  ext P
  exact mem_doublyStochastic_iff_mem_transportPolytope P

/-- A rectangular real matrix belongs to `Matrix.doublyStochasticArray ℝ α β` if and only if it
belongs to `Matrix.transportPolytope` with uniform marginals `(fun _ ↦ |β|)` and
`(fun _ ↦ |α|)`. -/
theorem mem_doublyStochasticArray_iff_mem_transportPolytope (P : Matrix α β ℝ) :
    P ∈ doublyStochasticArray ℝ α β ↔
      P ∈ transportPolytope (fun _ : α ↦ (Fintype.card β : ℝ))
        (fun _ : β ↦ (Fintype.card α : ℝ)) := by
  rw [mem_doublyStochasticArray_iff, mem_transportPolytope_iff_sum]
  exact ⟨fun ⟨h0, hc, hr⟩ ↦ ⟨h0, hr, hc⟩, fun ⟨h0, hr, hc⟩ ↦ ⟨h0, hc, hr⟩⟩

/-- Set-level identification of `Matrix.doublyStochasticArray ℝ α β` with
`Matrix.transportPolytope` for uniform cardinality marginals. -/
theorem doublyStochasticArray_eq_transportPolytope :
    doublyStochasticArray ℝ α β =
      transportPolytope (fun _ : α ↦ (Fintype.card β : ℝ))
        (fun _ : β ↦ (Fintype.card α : ℝ)) := by
  ext P
  exact mem_doublyStochasticArray_iff_mem_transportPolytope P

/-- Transposition maps `Matrix.transportPolytope a b` onto `Matrix.transportPolytope b a`. -/
theorem transpose_mem_transportPolytope_iff (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    Pᵀ ∈ transportPolytope b a ↔ P ∈ transportPolytope a b := by
  simp only [mem_transportPolytope_iff_sum, transpose_apply]
  exact ⟨fun ⟨h0, hr, hc⟩ ↦ ⟨fun i j ↦ h0 j i, hc, hr⟩,
    fun ⟨h0, hr, hc⟩ ↦ ⟨fun j i ↦ h0 i j, hc, hr⟩⟩

/-- Positive scalar multiplication `c • P` belongs to `transportPolytope (c • a) (c • b)` if and
only if `P ∈ transportPolytope a b`. -/
theorem smul_mem_transportPolytope_iff {c : ℝ} (hc : 0 < c) (P : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) :
    c • P ∈ transportPolytope (c • a) (c • b) ↔ P ∈ transportPolytope a b := by
  simp only [mem_transportPolytope_iff_sum, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  refine ⟨fun ⟨h0, hr, hcol⟩ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨h0, hr, hcol⟩ ↦ ⟨fun i j ↦ mul_nonneg hc.le (h0 i j), fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · exact nonneg_of_mul_nonneg_right (h0 i j) hc
  · exact mul_left_cancel₀ hc.ne' (hr i)
  · exact mul_left_cancel₀ hc.ne' (hcol j)
  · rw [hr i]
  · rw [hcol j]

/-- Reindexing rows and columns by equivalences `e₁ : ι ≃ ι'` and `e₂ : κ ≃ κ'` transports
membership in `Matrix.transportPolytope`. -/
theorem reindex_mem_transportPolytope_iff {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (P : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    P.reindex e₁ e₂ ∈ transportPolytope (a ∘ e₁.symm) (b ∘ e₂.symm) ↔
      P ∈ transportPolytope a b := by
  simp only [mem_transportPolytope_iff_sum, reindex_apply, submatrix_apply, Function.comp_apply]
  refine ⟨fun ⟨h0, hr, hc⟩ ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨h0, hr, hc⟩ ↦ ⟨fun i' j' ↦ h0 _ _, fun i' ↦ ?_, fun j' ↦ ?_⟩⟩
  · simpa only [Equiv.symm_apply_apply] using h0 (e₁ i) (e₂ j)
  · have h := hr (e₁ i)
    simp only [Equiv.symm_apply_apply] at h
    rwa [Equiv.sum_comp e₂.symm (fun j ↦ P i j)] at h
  · have h := hc (e₂ j)
    simp only [Equiv.symm_apply_apply] at h
    rwa [Equiv.sum_comp e₁.symm (fun i ↦ P i j)] at h
  · rw [Equiv.sum_comp e₂.symm (fun j ↦ P (e₁.symm i') j)]
    exact hr (e₁.symm i')
  · rw [Equiv.sum_comp e₁.symm (fun i ↦ P i (e₂.symm j'))]
    exact hc (e₂.symm j')

/-- The transport polytope `Matrix.transportPolytope a b` is convex in `Matrix ι κ ℝ`. -/
theorem convex_transportPolytope (a : ι → ℝ) (b : κ → ℝ) : Convex ℝ (transportPolytope a b) := by
  have h : transportPolytope a b = {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b} :=
    by ext P; exact mem_transportPolytope
  rw [h]
  exact convex_setOf_nonneg_hasMarginals a b

/-- The transport polytope `Matrix.transportPolytope a b` is compact in `Matrix ι κ ℝ`. -/
theorem isCompact_transportPolytope (a : ι → ℝ) (b : κ → ℝ) :
    IsCompact (transportPolytope a b) := by
  have h : transportPolytope a b = {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b} :=
    by ext P; exact mem_transportPolytope
  rw [h]
  exact isCompact_setOf_nonneg_hasMarginals a b

/-- Exact nonemptiness criterion for `Matrix.transportPolytope a b`: it is nonempty if and only if
both marginals are nonnegative and have equal total mass. -/
theorem transportPolytope_nonempty_iff (a : ι → ℝ) (b : κ → ℝ) :
    (transportPolytope a b).Nonempty ↔
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ ∑ i, a i = ∑ j, b j := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨ha, hb, hmass⟩ ↦ ?_⟩
  · obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
    obtain ⟨hPr, hPc⟩ := (hasMarginals_def P a b).1 hPm
    exact ⟨fun i ↦ hPr i ▸ Finset.sum_nonneg fun j _ ↦ hP0 i j,
      fun j ↦ hPc j ▸ Finset.sum_nonneg fun i _ ↦ hP0 i j, hPm.sum_eq⟩
  · by_cases hpos : 0 < ∑ i, a i
    · refine ⟨fun i j ↦ a i * (b j * (∑ k, a k)⁻¹), mem_transportPolytope.2 ⟨fun i j ↦ ?_, ?_⟩⟩
      · exact mul_nonneg (ha i) (mul_nonneg (hb j) (inv_nonneg.2 hpos.le))
      · exact hasMarginals_mul_mul_inv hmass hpos.ne'
    · have ha_sum : ∑ i, a i = 0 := le_antisymm (not_lt.1 hpos) (Finset.sum_nonneg fun i _ ↦ ha i)
      have hb_sum : ∑ j, b j = 0 := hmass.symm.trans ha_sum
      have ha0 (i : ι) : a i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ha k).1 ha_sum i (Finset.mem_univ i)
      have hb0 (j : κ) : b j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hb k).1 hb_sum j (Finset.mem_univ j)
      refine ⟨0, mem_transportPolytope_iff_sum _ _ _ |>.2 ⟨fun _ _ ↦ le_rfl, ?_, ?_⟩⟩
      · intro i; simp [ha0 i]
      · intro j; simp [hb0 j]

end TransportPolytopeBridges

section NWTransportBridges

/-- **Northwest-corner transport in `Matrix.transportPolytope`**: for balanced integer marginals
`r : Fin m → ℕ` and `c : Fin n → ℕ`, casting `Matrix.nwTransport r c` to `ℝ` yields an element of
`Matrix.transportPolytope (fun i ↦ (r i : ℝ)) (fun j ↦ (c j : ℝ))`. -/
theorem nwTransport_mem_transportPolytope {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hsum : ∑ i, r i = ∑ j, c j) :
    (nwTransport r c).map (Nat.cast : ℕ → ℝ) ∈
      transportPolytope (fun i ↦ (r i : ℝ)) (fun j ↦ (c j : ℝ)) := by
  rw [mem_transportPolytope_iff_sum]
  refine ⟨fun i j ↦ Nat.cast_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [map_apply, ← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℝ) (sum_row_nwTransport r c hsum.le i)
  · simp only [map_apply, ← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℝ) (sum_col_nwTransport r c hsum.ge j)

/-- Balanced natural-number marginals induce a nonempty real transport polytope, witnessed
constructively by `Matrix.nwTransport r c`. -/
theorem transportPolytope_nonempty_of_nat_marginals {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ)
    (hsum : ∑ i, r i = ∑ j, c j) :
    (transportPolytope (fun i ↦ (r i : ℝ)) (fun j ↦ (c j : ℝ))).Nonempty :=
  ⟨(nwTransport r c).map (Nat.cast : ℕ → ℝ), nwTransport_mem_transportPolytope r c hsum⟩

private lemma entrySupport_nwTransport_map_natCast {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    ((nwTransport r c).map (Nat.cast : ℕ → ℝ)).entrySupport = (nwTransport r c).entrySupport := by
  ext ⟨i, j⟩
  simp [mem_entrySupport, map_apply]

/-- Casting `Matrix.nwTransport r c` to `ℝ` preserves the `m + n - 1` support upper bound. -/
theorem ncard_entrySupport_nwTransport_cast_le {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    ((nwTransport r c).map (Nat.cast : ℕ → ℝ)).entrySupport.ncard ≤ m + n - 1 := by
  rw [entrySupport_nwTransport_map_natCast]
  exact ncard_entrySupport_nwTransport_le r c

/-- The bipartite support graph of `(Matrix.nwTransport r c).map (Nat.cast : ℕ → ℝ)` is acyclic. -/
theorem isAcyclic_supportGraph_nwTransport_cast {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) :
    ((nwTransport r c).map (Nat.cast : ℕ → ℝ)).supportGraph.IsAcyclic := by
  have heq :
      ((nwTransport r c).map (Nat.cast : ℕ → ℝ)).supportGraph = (nwTransport r c).supportGraph := by
    rw [supportGraph_eq_bipartiteOfRel, supportGraph_eq_bipartiteOfRel]
    ext (i | j) (i' | j') <;> simp [map_apply]
  rw [heq]
  exact isAcyclic_supportGraph_nwTransport r c

/-- The minimal-support doubly stochastic array `Matrix.minSupportDSA ℝ α β` belongs to the
uniform transport polytope `Matrix.transportPolytope (fun _ ↦ |β|) (fun _ ↦ |α|)`. -/
theorem minSupportDSA_mem_transportPolytope (α β : Type*) [Fintype α] [Fintype β] :
    minSupportDSA ℝ α β ∈
      transportPolytope (fun _ : α ↦ (Fintype.card β : ℝ))
        (fun _ : β ↦ (Fintype.card α : ℝ)) :=
  (mem_doublyStochasticArray_iff_mem_transportPolytope _).1
    (minSupportDSA_mem_doublyStochasticArray ℝ α β)

end NWTransportBridges

section BirkhoffContractionBridges

variable {ι κ : Type*}

/-- **Birkhoff projective contraction for full Sinkhorn steps**: for any strictly positive kernel
`K` and strictly positive marginals `a`, `b`, the contraction coefficient `tanh (Δ(K) / 4) ^ 2`
lies in `[0, 1)` and contracts `hilbertProjectiveDist` on strictly positive vectors. -/
theorem hilbertProjective_sinkhornStep_contraction [Fintype ι] [Fintype κ] {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 ≤ tanh (K.projectiveDiameter / 4) ^ 2 ∧
      tanh (K.projectiveDiameter / 4) ^ 2 < 1 ∧
      hilbertProjectiveDist (K.sinkhornStep a b x) (K.sinkhornStep a b y) ≤
        tanh (K.projectiveDiameter / 4) ^ 2 * hilbertProjectiveDist x y := by
  let _ := ha
  have ht0 := tanh_projectiveDiameter_div_four_nonneg K
  have ht1 : tanh (K.projectiveDiameter / 4) < 1 := Real.tanh_lt_one _
  refine ⟨sq_nonneg _, ?_, hilbertProjectiveDist_sinkhornStep_le hK a hb hx hy⟩
  nlinarith

/-- Iterated Birkhoff projective contraction for `n` Sinkhorn steps: the contraction factor
`tanh (Δ(K) / 4) ^ (2 * n)` lies in `[0, 1]` and bounds the iterated Hilbert projective
distance. -/
theorem hilbertProjective_sinkhornStep_iterate_contraction [Fintype ι] [Fintype κ]
    {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (n : ℕ) :
    0 ≤ tanh (K.projectiveDiameter / 4) ^ (2 * n) ∧
      tanh (K.projectiveDiameter / 4) ^ (2 * n) ≤ 1 ∧
      hilbertProjectiveDist ((K.sinkhornStep a b)^[n] x) ((K.sinkhornStep a b)^[n] y) ≤
        tanh (K.projectiveDiameter / 4) ^ (2 * n) * hilbertProjectiveDist x y := by
  have ht0 := tanh_projectiveDiameter_div_four_nonneg K
  have ht1 : tanh (K.projectiveDiameter / 4) ≤ 1 := (Real.tanh_lt_one _).le
  refine ⟨pow_nonneg ht0 _, pow_le_one₀ ht0 ht1,
    hilbertProjectiveDist_sinkhornStep_iterate_le hK ha hb hx hy n⟩

/-- Quantitative entry-bound estimate for the Sinkhorn Birkhoff contraction factor: when
`0 < m ≤ K i j ≤ M`, we have `tanh (Δ(K) / 4) ^ 2 ≤ ((M - m) / (M + m)) ^ 2`. -/
theorem tanh_projectiveDiameter_sq_le_of_bounds [Finite ι] {K : Matrix ι κ ℝ} {m M : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hmK : ∀ i j, m ≤ K i j) (hKM : ∀ i j, K i j ≤ M) :
    tanh (K.projectiveDiameter / 4) ^ 2 ≤ ((M - m) / (M + m)) ^ 2 := by
  have ht0 := tanh_projectiveDiameter_div_four_nonneg K
  have hle := tanh_projectiveDiameter_div_four_le hm hmM hmK hKM
  have hbd : 0 ≤ (M - m) / (M + m) := ht0.trans hle
  nlinarith

private lemma sinkhornUpdate_smul_pos [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ) {c : ℝ}
    (hc : c ≠ 0) (v : κ → ℝ) :
    K.sinkhornUpdate a (c • v) = c⁻¹ • K.sinkhornUpdate a v := by
  ext i
  rw [sinkhornUpdate_apply, Pi.smul_apply, smul_eq_mul, sinkhornUpdate_apply, mulVec_smul,
    Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The full Sinkhorn step `K.sinkhornStep a b` is positively homogeneous of degree `1` under
rescaling its input vector by any nonzero scalar `c ≠ 0`. -/
theorem sinkhornStep_smul_pos [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {c : ℝ} (hc : c ≠ 0) (u : ι → ℝ) :
    K.sinkhornStep a b (c • u) = c • K.sinkhornStep a b u := by
  rw [sinkhornStep_def, sinkhornStep_def, sinkhornUpdate_smul_pos Kᵀ b hc u,
    sinkhornUpdate_smul_pos K a (inv_ne_zero hc), inv_inv]

/-- The Sinkhorn plan `K.sinkhornPlan a b u` is invariant under rescaling the row factor `u` by
any nonzero scalar `c ≠ 0`. -/
theorem sinkhornPlan_smul_pos [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    {c : ℝ} (hc : c ≠ 0) (u : ι → ℝ) :
    K.sinkhornPlan a b (c • u) = K.sinkhornPlan a b u := by
  ext i j
  rw [sinkhornPlan_apply, sinkhornPlan_apply, sinkhornStep_smul_pos K a b hc u,
    sinkhornUpdate_smul_pos Kᵀ b hc u, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc (c * K.sinkhornStep a b u i) * K i j * (c⁻¹ * Kᵀ.sinkhornUpdate b u j)
      = (c * c⁻¹) * (K.sinkhornStep a b u i * K i j * Kᵀ.sinkhornUpdate b u j) := by ring
    _ = K.sinkhornStep a b u i * K i j * Kᵀ.sinkhornUpdate b u j := by
        rw [mul_inv_cancel₀ hc, one_mul]

/-- At a strictly positive fixed point `u` of `K.sinkhornStep a b`, the Sinkhorn plan
`K.sinkhornPlan a b u` belongs to `Matrix.transportPolytope a b`. -/
theorem sinkhornPlan_mem_transportPolytope_of_fixed [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hfix : K.sinkhornStep a b u = u) :
    K.sinkhornPlan a b u ∈ transportPolytope a b := by
  rw [mem_transportPolytope_iff_sum]
  have hstep : ∀ i, 0 < K.sinkhornStep a b u i := sinkhornStep_pos hK ha hb hu
  have hcolv : ∀ j, 0 < Kᵀ.sinkhornUpdate b u j :=
    sinkhornUpdate_pos (fun j' i' ↦ by simpa using hK i' j') hb hu
  have hnn : ∀ i j, 0 ≤ K.sinkhornPlan a b u i j := fun i j ↦ by
    rw [sinkhornPlan_apply]
    exact mul_nonneg (mul_nonneg (hstep i).le (hK i j).le) (hcolv j).le
  refine ⟨hnn, fun i ↦ sum_sinkhornPlan_apply hK a hb hu i, fun j ↦ ?_⟩
  have hKt_ne : (Kᵀ *ᵥ u) j ≠ 0 := by
    rw [mulVec_apply_eq_sum]
    exact (Finset.sum_pos (fun i _ ↦ mul_pos (by simpa using hK i j) (hu i))
      Finset.univ_nonempty).ne'
  have hsum := sum_sinkhornUpdate_mul_mul Kᵀ b u hKt_ne
  simp only [sinkhornPlan_apply, hfix]
  calc ∑ i, u i * K i j * Kᵀ.sinkhornUpdate b u j
      = ∑ i, Kᵀ.sinkhornUpdate b u j * Kᵀ j i * u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [transpose_apply]; ring
    _ = b j := hsum

/-- If `K.sinkhornStep a b u = c • u` for some scalar `c ≠ 0` under balanced marginals
`∑ i, a i = ∑ j, b j`, then `c = 1`, the next Sinkhorn plan
`K.sinkhornPlan a b (K.sinkhornStep a b u)` equals `K.sinkhornPlan a b u`, and it belongs to
`Matrix.transportPolytope a b`. -/
theorem sinkhornPlan_mem_transportPolytope_fixed_next [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) {c : ℝ} (hc : c ≠ 0) (hfix : K.sinkhornStep a b u = c • u) :
    c = 1 ∧
      K.sinkhornPlan a b (K.sinkhornStep a b u) = K.sinkhornPlan a b u ∧
      K.sinkhornPlan a b (K.sinkhornStep a b u) ∈ transportPolytope a b := by
  have hplan_eq : K.sinkhornPlan a b (K.sinkhornStep a b u) = K.sinkhornPlan a b u := by
    rw [hfix, sinkhornPlan_smul_pos K a b hc u]
  have hKt_ne (j : κ) : (Kᵀ *ᵥ u) j ≠ 0 := by
    rw [mulVec_apply_eq_sum]
    exact (Finset.sum_pos (fun i _ ↦ mul_pos (by simpa using hK i j) (hu i))
      Finset.univ_nonempty).ne'
  have hcol_sum (j : κ) : ∑ i, K.sinkhornPlan a b u i j = c * b j := by
    have hsum := sum_sinkhornUpdate_mul_mul Kᵀ b u (hKt_ne j)
    simp only [sinkhornPlan_apply, hfix, Pi.smul_apply, smul_eq_mul]
    calc ∑ i, (c * u i) * K i j * Kᵀ.sinkhornUpdate b u j
        = c * ∑ i, Kᵀ.sinkhornUpdate b u j * Kᵀ j i * u i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [transpose_apply]; ring
      _ = c * b j := by rw [hsum]
  have hc_one : c = 1 := by
    have htot1 : ∑ i, ∑ j, K.sinkhornPlan a b u i j = ∑ i, a i :=
      Finset.sum_congr rfl fun i _ ↦ sum_sinkhornPlan_apply hK a hb hu i
    have htot2 : ∑ j, ∑ i, K.sinkhornPlan a b u i j = c * ∑ j, b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hcol_sum j
    have htot : ∑ i, a i = (∑ j, b j) * c := by
      rw [mul_comm]
      exact htot1.symm.trans (Finset.sum_comm.trans htot2)
    have hb_sum_pos : 0 < ∑ j, b j := Finset.sum_pos (fun j _ ↦ hb j) Finset.univ_nonempty
    rw [hmass] at htot
    exact (mul_eq_left₀ hb_sum_pos.ne').1 htot.symm
  have hfix1 : K.sinkhornStep a b u = u := by simpa [hc_one] using hfix
  refine ⟨hc_one, hplan_eq, ?_⟩
  rw [hplan_eq]
  exact sinkhornPlan_mem_transportPolytope_of_fixed hK ha hb hu hfix1

/-- **Convergence of Sinkhorn plans to `Matrix.doublyStochastic`**: for any strictly positive
square kernel `K : Matrix ι ι ℝ`, if `P` is a doubly stochastic diagonal scaling of `K` by
strictly positive factors `u, v`, then the Sinkhorn iterates `K.sinkhornPlan 1 1 ...` converge to
`P ∈ Matrix.doublyStochastic ℝ ι`. -/
theorem tendsto_sinkhornPlan_mem_doublyStochastic [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : ∀ i j, 0 < K i j) {P : Matrix ι ι ℝ} {u v : ι → ℝ} (hP : IsDiagonalScaling P K u v)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hPmem : P ∈ doublyStochastic ℝ ι)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto (fun n ↦ K.sinkhornPlan (fun _ ↦ 1) (fun _ ↦ 1)
      ((K.sinkhornStep (fun _ ↦ 1) (fun _ ↦ 1))^[n] u₀)) atTop (𝓝 P) ∧
      P ∈ doublyStochastic ℝ ι := by
  let _ := hu
  have hPtp : P ∈ transportPolytope (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ 1) :=
    (mem_doublyStochastic_iff_mem_transportPolytope P).1 hPmem
  have hPm : HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1) := (mem_transportPolytope.1 hPtp).2
  exact ⟨tendsto_sinkhornPlan_iterate hK (fun _ ↦ zero_lt_one) hP hPm hv hu₀, hPmem⟩

/-- **Symmetric Sinkhorn half-step contraction**: for a symmetric strictly positive kernel
`K : Matrix ι ι ℝ` (`Kᵀ = K`) and strictly positive target marginals `a`, a single Sinkhorn
update `K.sinkhornUpdate a` contracts `hilbertProjectiveDist` by `tanh (K.projectiveDiameter / 4)`
in `[0, 1)`, and admits a strictly positive symmetric scaling fixed point `v` satisfying
`K.sinkhornUpdate a v = v` towards which every iterate contracts. -/
theorem symm_sinkhornUpdate_contraction [Fintype ι] {K : Matrix ι ι ℝ} (hKsymm : Kᵀ = K)
    (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 ≤ tanh (K.projectiveDiameter / 4) ∧
      tanh (K.projectiveDiameter / 4) < 1 ∧
      hilbertProjectiveDist (K.sinkhornUpdate a x) (K.sinkhornUpdate a y) ≤
        tanh (K.projectiveDiameter / 4) * hilbertProjectiveDist x y ∧
      ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧
        IsSymmetricDiagonalScaling (Matrix.of fun i j ↦ v i * K i j * v j) K v ∧
        HasMarginals (Matrix.of fun i j ↦ v i * K i j * v j) a a ∧
        K.sinkhornUpdate a v = v ∧
        hilbertProjectiveDist (K.sinkhornUpdate a x) v ≤
          tanh (K.projectiveDiameter / 4) * hilbertProjectiveDist x v := by
  classical
  obtain ⟨v, hv, hscale, hmarg⟩ := exists_symmetric_sinkhorn_scaling hKsymm hK ha
  have hP_eq : Matrix.of (fun i j ↦ v i * K i j * v j) = diagonal v * K * diagonal v := by
    ext i j
    rw [of_apply, mul_diagonal, diagonal_mul]
  have hscale' : IsSymmetricDiagonalScaling (Matrix.of fun i j ↦ v i * K i j * v j) K v := by
    rwa [hP_eq]
  have hmarg' : HasMarginals (Matrix.of fun i j ↦ v i * K i j * v j) a a := by
    rwa [hP_eq]
  have hfix : K.sinkhornUpdate a v = v := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact Subsingleton.elim _ _
    · have hKv : ∀ i, (K *ᵥ v) i ≠ 0 := fun i ↦ by
        rw [mulVec_apply_eq_sum]
        exact (Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (hv j)) Finset.univ_nonempty).ne'
      exact ((isSymmetricScaling_to_isDiagonalScaling hscale').sinkhornUpdate_eq
        ((hasMarginals_def _ _ _).1 hmarg').1 hKv)
  have hcontr_v :
      hilbertProjectiveDist (K.sinkhornUpdate a x) v ≤
        tanh (K.projectiveDiameter / 4) * hilbertProjectiveDist x v := by
    calc hilbertProjectiveDist (K.sinkhornUpdate a x) v
        = hilbertProjectiveDist (K.sinkhornUpdate a x) (K.sinkhornUpdate a v) := by
          rw [hfix]
      _ ≤ tanh (K.projectiveDiameter / 4) * hilbertProjectiveDist x v :=
          hilbertProjectiveDist_sinkhornUpdate_le hK a hx hv
  exact ⟨tanh_projectiveDiameter_div_four_nonneg K, Real.tanh_lt_one _,
    hilbertProjectiveDist_sinkhornUpdate_le hK a hx hy,
    v, hv, hscale', hmarg', hfix, hcontr_v⟩

end BirkhoffContractionBridges

section WitnessesAndSharpness

private def finTwoBridgeKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

private def finTwoZeroKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

/-- **Concrete `2 × 2` cross-stack witness**: unites `nwTransport`, `transportPolytope`,
`IsSymmetricDiagonalScaling`, `diagonalScaling_unique_positive_ratios`, and the exact Birkhoff
contraction factor `tanh (Δ(K) / 4) ^ 2 = 1 / 9` for the kernel `[[2, 1], [1, 2]]`. -/
theorem finTwo_sinkhorn_birkhoff_bridge_witness :
    ∃ K : Matrix (Fin 2) (Fin 2) ℝ,
      let N := (nwTransport (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)).map (Nat.cast : ℕ → ℝ)
      let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (1 / 3 : ℝ) * K i j * (1 : ℝ)
      Kᵀ = K ∧
        (∀ i j, 0 < K i j) ∧
        N ∈ transportPolytope (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) ∧
        N ∈ doublyStochastic ℝ (Fin 2) ∧
        IsSymmetricDiagonalScaling P K (fun _ ↦ 1 / Real.sqrt 3) ∧
        P ∈ doublyStochastic ℝ (Fin 2) ∧
        (∀ (u v : Fin 2 → ℝ), (∀ i, 0 < u i) → (∀ j, 0 < v j) →
          IsDiagonalScaling P K u v → HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1) →
          ∃ r : ℝ, 0 < r ∧ (∀ i, u i = r * (1 / 3 : ℝ)) ∧ ∀ j, v j = r⁻¹ * (1 : ℝ)) ∧
        tanh (K.projectiveDiameter / 4) ^ 2 = (1 / 9 : ℝ) := by
  have hKsymm : finTwoBridgeKernelᵀ = finTwoBridgeKernel := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [finTwoBridgeKernel]
  have hKpos : ∀ i j, 0 < finTwoBridgeKernel i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [finTwoBridgeKernel]
  have hNmem :
      (nwTransport (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)).map (Nat.cast : ℕ → ℝ) ∈
        transportPolytope (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) := by
    simpa only [Nat.cast_one] using
      nwTransport_mem_transportPolytope (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) rfl
  have hNds :
      (nwTransport (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)).map (Nat.cast : ℕ → ℝ) ∈
        doublyStochastic ℝ (Fin 2) :=
    (mem_doublyStochastic_iff_mem_transportPolytope _).2 hNmem
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (1 / 3 : ℝ) * finTwoBridgeKernel i j * 1
  have hPsymm : IsSymmetricDiagonalScaling P finTwoBridgeKernel (fun _ ↦ 1 / Real.sqrt 3) := by
    rw [isSymmetricScaling_iff_isDiagonalScaling, isDiagonalScaling_def]
    intro i j
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp only [P, of_apply]
    calc (1 / 3 : ℝ) * finTwoBridgeKernel i j * 1
        = (1 / (Real.sqrt 3 * Real.sqrt 3)) * finTwoBridgeKernel i j := by rw [hsq]; ring
      _ = (1 / Real.sqrt 3) * finTwoBridgeKernel i j * (1 / Real.sqrt 3) := by ring
  have hPmarg : HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [hasMarginals_def]
    constructor <;> intro idx <;> fin_cases idx <;>
      simp [P, finTwoBridgeKernel, Fin.sum_univ_two] <;> norm_num
  have hPtp : P ∈ transportPolytope (fun _ ↦ 1) (fun _ ↦ 1) :=
    (hasMarginals_iff_mem_transportPolytope (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [P, finTwoBridgeKernel]) _ _).1 hPmarg
  have hPds : P ∈ doublyStochastic ℝ (Fin 2) :=
    (mem_doublyStochastic_iff_mem_transportPolytope P).2 hPtp
  have hPscale0 : IsDiagonalScaling P finTwoBridgeKernel (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ 1) :=
    (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ rfl
  have hdiam : finTwoBridgeKernel.projectiveDiameter = Real.log 4 := by
    rw [projectiveDiameter_fin_two finTwoBridgeKernel]
    have hcr : finTwoBridgeKernel 0 0 * finTwoBridgeKernel 1 1 /
        (finTwoBridgeKernel 0 1 * finTwoBridgeKernel 1 0) = 4 := by
      norm_num [finTwoBridgeKernel]
    rw [hcr, abs_of_nonneg (Real.log_nonneg (by norm_num))]
  have htanh : tanh (finTwoBridgeKernel.projectiveDiameter / 4) ^ 2 = (1 / 9 : ℝ) := by
    rw [hdiam, tanh_eq]
    have hexp1 : exp (Real.log 4 / 4) = Real.sqrt 2 := by
      have h4 : (4 : ℝ) = (Real.sqrt 2) ^ 4 := by
        have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ = (Real.sqrt 2 ^ 2) ^ 2 := by rw [hs]
          _ = Real.sqrt 2 ^ 4 := by ring
      have hlog4 : Real.log 4 / 4 = Real.log (Real.sqrt 2) := by
        conv_lhs => arg 1; rw [h4, Real.log_pow, Nat.cast_ofNat]
        ring
      rw [hlog4, Real.exp_log (Real.sqrt_pos.2 (by norm_num))]
    have hexp2 : exp (-(Real.log 4 / 4)) = (Real.sqrt 2)⁻¹ := by
      rw [exp_neg, hexp1]
    rw [hexp1, hexp2]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hnum : Real.sqrt 2 - (Real.sqrt 2)⁻¹ = 1 / Real.sqrt 2 := by
      field_simp
      linarith [hs2]
    have hden : Real.sqrt 2 + (Real.sqrt 2)⁻¹ = 3 / Real.sqrt 2 := by
      field_simp
      linarith [hs2]
    rw [hnum, hden]
    field_simp
    norm_num
  refine ⟨finTwoBridgeKernel, hKsymm, hKpos, hNmem, hNds, hPsymm, hPds,
    fun u v hu hv hPuv hPuv_m ↦ ?_, htanh⟩
  exact (diagonalScaling_unique_positive_ratios hPuv hPscale0 hKpos hu hv
    (fun _ ↦ by norm_num) (fun _ ↦ zero_lt_one) hPuv_m hPmarg).2

/-- **Sharpness counterexample for northwest-corner mass balance**: if the total row and column
masses differ, `(nwTransport r c).map (Nat.cast : ℕ → ℝ)` does not lie in
`transportPolytope (fun i ↦ (r i : ℝ)) (fun j ↦ (c j : ℝ))`. -/
theorem not_nwTransport_mem_transportPolytope_of_unbalanced :
    ∃ (r : Fin 2 → ℕ) (c : Fin 2 → ℕ),
      ∑ i, r i ≠ ∑ j, c j ∧
      (nwTransport r c).map (Nat.cast : ℕ → ℝ) ∉
        transportPolytope (fun i ↦ (r i : ℝ)) (fun j ↦ (c j : ℝ)) := by
  refine ⟨![1, 1], ![1, 2], by decide, fun hmem ↦ ?_⟩
  have hne : ∑ i : Fin 2, ((![1, 1] : Fin 2 → ℕ) i : ℝ) ≠
      ∑ j : Fin 2, ((![1, 2] : Fin 2 → ℕ) j : ℝ) := by
    simp [Fin.sum_univ_two]
  have heq := (transportPolytope_nonempty_iff _ _).1 ⟨_, hmem⟩ |>.2.2
  exact hne heq

/-- **Sharpness counterexample for non-positive kernels**: when the kernel `K` has zero entries
(such as the `2 × 2` identity matrix), two strictly positive diagonal scalings of `K` achieving the
same doubly stochastic matrix `P` need not have scaling vectors differing by a single common
scalar. -/
theorem not_diagonalScaling_unique_ratios_zeroKernel :
    ∃ (K P : Matrix (Fin 2) (Fin 2) ℝ) (u u' v v' : Fin 2 → ℝ),
      (∀ i j, 0 ≤ K i j) ∧ (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∀ i, 0 < u' i) ∧ (∀ j, 0 < v' j) ∧
      IsDiagonalScaling P K u v ∧ IsDiagonalScaling P K u' v' ∧
      HasMarginals P (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ¬ ∃ r : ℝ, 0 < r ∧ (∀ i, u i = r * u' i) ∧ ∀ j, v j = r⁻¹ * v' j := by
  let K := finTwoZeroKernel
  let P := finTwoZeroKernel
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let u' : Fin 2 → ℝ := ![2, 1]
  let v' : Fin 2 → ℝ := ![1 / 2, 1]
  refine ⟨K, P, u, u', v, v', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [K, finTwoZeroKernel]
  · intro i; exact zero_lt_one
  · intro j; exact zero_lt_one
  · intro i; fin_cases i <;> norm_num [u']
  · intro j; fin_cases j <;> norm_num [v']
  · rw [isDiagonalScaling_def]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P, K, finTwoZeroKernel, u, v]
  · rw [isDiagonalScaling_def]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P, K, finTwoZeroKernel, u', v']
  · rw [hasMarginals_def]
    constructor <;> intro idx <;> fin_cases idx <;>
      simp [P, finTwoZeroKernel]
  · rintro ⟨r, _, hu_eq, _⟩
    have h0 := hu_eq 0
    have h1 := hu_eq 1
    simp only [u, u', Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    linarith

end WitnessesAndSharpness

end LinearAlgebra.SinkhornScalingInterop
