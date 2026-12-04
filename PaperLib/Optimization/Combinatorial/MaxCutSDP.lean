module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacian.AlgebraicConnectivity
public import PaperLib.LinearAlgebra.Matrix.Elliptope.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Maximum Cut Semidefinite Relaxation, Strong Duality, and Exactness

This module develops the Goemans–Williamson / Delorme–Poljak / Poljak–Rendl semidefinite
programming (SDP) relaxation for the Maximum Cut problem on finite weighted graphs
`PaperLib.SimpleGraph.WeightedGraph V` and unweighted simple graphs `SimpleGraph V`:

1. **Weighted cuts and sign-vector quadratic forms**:
   `PaperLib.SimpleGraph.WeightedGraph.cutSignVec`,
   `PaperLib.SimpleGraph.WeightedGraph.cutWeight`, and
   `PaperLib.SimpleGraph.WeightedGraph.maxCutWeight`, together with the Laplacian Dirichlet identity
   `G.cutWeight S = (1 / 4 : ℝ) * (cutSignVec S ⬝ᵥ (G.laplacian *ᵥ cutSignVec S))` and exact
   compatibility with `SimpleGraph.cutEdgeCount` and `SimpleGraph.maxCutSize`.
2. **Primal and dual Max-Cut SDPs, weak and strong duality, and complementary slackness**:
   primal feasibility `PaperLib.Matrix.IsMaxCutFeasible` (bridged to `Matrix.elliptope` on
   `Fin d`), primal objective `PaperLib.SimpleGraph.WeightedGraph.maxCutPrimalObj`, optimal SDP
   value `PaperLib.SimpleGraph.WeightedGraph.maxCutSDPVal`, dual slack `maxCutDualSlack`, dual
   feasibility `IsMaxCutDualFeasible`, dual objective `maxCutDualObj`, algebraic duality gap
   identity, weak duality, Slater strong duality via `ProperCone.psdCone`, and KKT complementary
   slackness `X * G.maxCutDualSlack y = 0`.
3. **Delorme–Poljak properties, rank-one exactness, primal–dual rank identity, and witnesses**:
   `G.maxCutWeight ≤ G.maxCutSDPVal`, positive weight scaling
   (`PaperLib.SimpleGraph.WeightedGraph.scale`), entrywise weight monotonicity, graph isomorphism
   invariance, rank-one cut characterization, exactness `IsMaxCutExact` characterization, the
   symmetric-orthogonality rank identity
   `X.rank + S.rank + finrank (ker X.mulVecLin ⊓ ker S.mulVecLin) = Fintype.card V` and its
   primal–dual specialization, and concrete witnesses showing exactness of `K₂` (`1 = 1`) and
   inexactness of `K₃` (`2 < 9 / 4`).

## Main declarations

* `PaperLib.SimpleGraph.WeightedGraph.cutSignVec`, `PaperLib.SimpleGraph.WeightedGraph.cutWeight`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutWeight`,
  `PaperLib.SimpleGraph.WeightedGraph.ofSimpleGraph_cutWeight`,
  `PaperLib.SimpleGraph.WeightedGraph.ofSimpleGraph_maxCutWeight`.
* `PaperLib.Matrix.IsMaxCutFeasible`, `PaperLib.Matrix.mem_elliptope_iff_isMaxCutFeasible`,
  `PaperLib.Matrix.isCompact_isMaxCutFeasible`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutPrimalObj`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutSDPVal`,
  `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutPrimalOptimal`.
* `PaperLib.SimpleGraph.WeightedGraph.maxCutDualSlack`,
  `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutDualFeasible`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutDualObj`,
  `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutDualOptimal`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutSDP_duality_gap`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutSDP_weak_duality`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutSDP_strong_duality`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutSDP_complementary_slackness`.
* `PaperLib.SimpleGraph.WeightedGraph.maxCutWeight_le_maxCutSDPVal`,
  `PaperLib.SimpleGraph.WeightedGraph.scale`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutSDPVal_mono`,
  `PaperLib.SimpleGraph.WeightedGraph.maxCutSDPVal_eq_of_equiv`,
  `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutExact`, `PaperLib.SimpleGraph.IsMaxCutExact`,
  `PaperLib.Matrix.isMaxCutFeasible_and_rank_eq_one_iff`,
  `PaperLib.SimpleGraph.WeightedGraph.isMaxCutExact_iff_exists_rank_one_optimal`,
  `PaperLib.Matrix.IsSymm.rank_add_rank_add_finrank_inf_ker_eq_card`,
  `PaperLib.SimpleGraph.isMaxCutExact_top_fin_two`,
  `PaperLib.SimpleGraph.not_isMaxCutExact_top_fin_three`.
-/

public section

open scoped Matrix

/-! ### 1. Weighted Cuts and Sign-Vector Quadratic Forms -/

namespace PaperLib.SimpleGraph.WeightedGraph

open _root_.SimpleGraph

section CutSignVec

variable {V : Type*}

/-- Cut sign indicator vector on `V`: takes value `1` on `S` and `-1` on the complement. -/
noncomputable def cutSignVec (S : Finset V) : V → ℝ :=
  fun i ↦ by classical exact if i ∈ S then 1 else -1

/-- Definitional formula for `PaperLib.SimpleGraph.WeightedGraph.cutSignVec`. -/
theorem cutSignVec_def [DecidableEq V] (S : Finset V) :
    cutSignVec S = fun i ↦ if i ∈ S then (1 : ℝ) else -1 := by
  unfold cutSignVec
  congr!

@[simp, grind =]
theorem cutSignVec_apply [DecidableEq V] (S : Finset V) (i : V) :
    cutSignVec S i = if i ∈ S then 1 else -1 := by
  rw [cutSignVec_def]

/-- Evaluation of `cutSignVec S` at a vertex belonging to `S`. -/
theorem cutSignVec_apply_of_mem {S : Finset V} {i : V} (hi : i ∈ S) :
    cutSignVec S i = 1 := by
  classical
  simp [cutSignVec_apply, hi]

/-- Evaluation of `cutSignVec S` at a vertex outside `S`. -/
theorem cutSignVec_apply_of_notMem {S : Finset V} {i : V} (hi : i ∉ S) :
    cutSignVec S i = -1 := by
  classical
  simp [cutSignVec_apply, hi]

@[simp, grind =]
theorem cutSignVec_sq (S : Finset V) (i : V) : cutSignVec S i ^ 2 = 1 := by
  classical
  by_cases hi : i ∈ S <;> simp [cutSignVec_apply, hi]

/-- Every entry of `cutSignVec S` multiplies with itself to `1`. -/
theorem cutSignVec_mul_self (S : Finset V) (i : V) :
    cutSignVec S i * cutSignVec S i = 1 := by
  rw [← sq, cutSignVec_sq]

@[simp]
theorem cutSignVec_compl [Fintype V] [DecidableEq V] (S : Finset V) :
    cutSignVec Sᶜ = -cutSignVec S := by
  ext i
  by_cases hi : i ∈ S <;> simp [cutSignVec_apply, hi]

@[simp]
theorem cutSignVec_empty : cutSignVec (∅ : Finset V) = fun _ ↦ -1 := by
  classical
  ext i
  simp [cutSignVec_apply]

@[simp]
theorem cutSignVec_univ [Fintype V] : cutSignVec (Finset.univ : Finset V) = fun _ ↦ 1 := by
  classical
  ext i
  simp [cutSignVec_apply]

end CutSignVec

section CutWeight

variable {V : Type*} [Fintype V]

/-- Total weight of edges crossing the cut `(S, Sᶜ)` in a finite weighted graph `G`. -/
noncomputable def cutWeight (G : WeightedGraph V) (S : Finset V) : ℝ :=
  let _ := Classical.decEq V
  ∑ i ∈ S, ∑ j ∈ Sᶜ, G.weight i j

/-- Definitional formula for `PaperLib.SimpleGraph.WeightedGraph.cutWeight`. -/
theorem cutWeight_def [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S = ∑ i ∈ S, ∑ j ∈ Sᶜ, G.weight i j := by
  unfold cutWeight
  congr!

/-- The cut weight `G.cutWeight S` is always nonnegative. -/
theorem cutWeight_nonneg (G : WeightedGraph V) (S : Finset V) : 0 ≤ G.cutWeight S := by
  classical
  rw [G.cutWeight_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ G.weight_nonneg _ _

@[simp]
theorem cutWeight_empty (G : WeightedGraph V) : G.cutWeight ∅ = 0 := by
  classical
  rw [G.cutWeight_def, Finset.sum_empty]

@[simp]
theorem cutWeight_univ (G : WeightedGraph V) : G.cutWeight Finset.univ = 0 := by
  classical
  rw [G.cutWeight_def, Finset.compl_univ]
  simp

@[simp]
theorem cutWeight_compl [DecidableEq V] (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight Sᶜ = G.cutWeight S := by
  rw [G.cutWeight_def, G.cutWeight_def, compl_compl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ G.weight_symm j i

/-- Dirichlet quadratic form identity for cuts:
`G.cutWeight S = (1 / 4 : ℝ) * (cutSignVec S ⬝ᵥ (G.laplacian *ᵥ cutSignVec S))`. -/
theorem cutWeight_eq_dirichlet (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S = (1 / 4 : ℝ) * (cutSignVec S ⬝ᵥ (G.laplacian *ᵥ cutSignVec S)) := by
  classical
  rw [G.dotProduct_laplacian_mulVec_eq_dirichlet, G.cutWeight_def]
  let f : V → V → ℝ := fun i j ↦ G.weight i j * (cutSignVec S i - cutSignVec S j) ^ 2
  have hrow (i : V) : (∑ j : V, f i j) = (∑ j ∈ S, f i j) + ∑ j ∈ Sᶜ, f i j :=
    (Finset.sum_add_sum_compl S (f i)).symm
  have hsplit : (∑ i : V, ∑ j : V, f i j) =
      ((∑ i ∈ S, ∑ j ∈ S, f i j) + (∑ i ∈ S, ∑ j ∈ Sᶜ, f i j)) +
        ((∑ i ∈ Sᶜ, ∑ j ∈ S, f i j) + (∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, f i j)) := by
    rw [← Finset.sum_add_sum_compl S (fun i ↦ ∑ j : V, f i j)]
    simp_rw [hrow, Finset.sum_add_distrib]
  change _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, f i j)
  rw [hsplit]
  have hSS : ∑ i ∈ S, ∑ j ∈ S, f i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp only [f, cutSignVec_apply_of_mem hi, cutSignVec_apply_of_mem hj]
      norm_num
  have hCC : ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, f i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp only [f, cutSignVec_apply_of_notMem (Finset.mem_compl.mp hi),
        cutSignVec_apply_of_notMem (Finset.mem_compl.mp hj)]
      norm_num
  have hSC : ∑ i ∈ S, ∑ j ∈ Sᶜ, f i j = 4 * ∑ i ∈ S, ∑ j ∈ Sᶜ, G.weight i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [f, cutSignVec_apply_of_mem hi, cutSignVec_apply_of_notMem (Finset.mem_compl.mp hj)]
    ring
  have hCS : ∑ i ∈ Sᶜ, ∑ j ∈ S, f i j = 4 * ∑ i ∈ S, ∑ j ∈ Sᶜ, G.weight i j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [f, cutSignVec_apply_of_notMem (Finset.mem_compl.mp hi), cutSignVec_apply_of_mem hj]
    rw [G.weight_symm i j]; ring
  rw [hSS, hCC, hSC, hCS]
  ring

/-- For an unweighted simple graph `H`, `(ofSimpleGraph H).cutWeight S` equals the real
cardinality `(H.cutEdgeCount S Sᶜ : ℝ)`. -/
theorem ofSimpleGraph_cutWeight [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) :
    (ofSimpleGraph H).cutWeight S = (H.cutEdgeCount S Sᶜ : ℝ) := by
  rw [cutWeight_def, H.cutEdgeCount_eq_sum_degreeIn_left]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.degreeIn_def, SimpleGraph.neighborFinsetIn_def, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ofSimpleGraph_weight_def]

/-- Maximum cut weight of a finite weighted graph `G` over all vertex subsets `S : Finset V`. -/
noncomputable def maxCutWeight (G : WeightedGraph V) : ℝ :=
  (Finset.univ : Finset (Finset V)).sup' Finset.univ_nonempty G.cutWeight

/-- Definitional formula for `PaperLib.SimpleGraph.WeightedGraph.maxCutWeight`. -/
theorem maxCutWeight_def (G : WeightedGraph V) :
    G.maxCutWeight = (Finset.univ : Finset (Finset V)).sup' Finset.univ_nonempty G.cutWeight := by
  rfl

/-- Every cut `S` has weight at most `G.maxCutWeight`. -/
theorem cutWeight_le_maxCutWeight (G : WeightedGraph V) (S : Finset V) :
    G.cutWeight S ≤ G.maxCutWeight := by
  rw [G.maxCutWeight_def]
  exact Finset.le_sup' G.cutWeight (Finset.mem_univ S)

/-- There exists a vertex subset `S : Finset V` attaining `G.maxCutWeight`. -/
theorem exists_cutWeight_eq_maxCutWeight (G : WeightedGraph V) :
    ∃ S : Finset V, G.cutWeight S = G.maxCutWeight := by
  obtain ⟨S, _, hS⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Finset V)))
      Finset.univ_nonempty G.cutWeight
  exact ⟨S, hS.symm⟩

/-- `G.maxCutWeight` is nonnegative. -/
theorem maxCutWeight_nonneg (G : WeightedGraph V) : 0 ≤ G.maxCutWeight :=
  (G.cutWeight_nonneg ∅).trans (G.cutWeight_le_maxCutWeight ∅)

/-- Universal upper-bound characterization of `G.maxCutWeight`. -/
theorem maxCutWeight_le_iff (G : WeightedGraph V) {r : ℝ} :
    G.maxCutWeight ≤ r ↔ ∀ S : Finset V, G.cutWeight S ≤ r := by
  rw [G.maxCutWeight_def, Finset.sup'_le_iff]
  exact ⟨fun h S ↦ h S (Finset.mem_univ S), fun h S _ ↦ h S⟩

/-- For an unweighted simple graph `H`, `(ofSimpleGraph H).maxCutWeight` equals
`(H.maxCutSize : ℝ)`. -/
theorem ofSimpleGraph_maxCutWeight [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).maxCutWeight = (H.maxCutSize : ℝ) := by
  apply le_antisymm
  · rw [maxCutWeight_le_iff]
    intro S
    rw [ofSimpleGraph_cutWeight]
    exact Nat.cast_le.mpr (H.cutEdgeCount_compl_le_maxCutSize S)
  · obtain ⟨X, Y, hXY⟩ := H.exists_isMaxCut
    obtain ⟨hpart, hmax⟩ := H.isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hXY
    rw [← hmax, ← hpart.compl_eq, ← ofSimpleGraph_cutWeight]
    exact cutWeight_le_maxCutWeight _ X

end CutWeight

end PaperLib.SimpleGraph.WeightedGraph

/-! ### 2. Primal and Dual Max-Cut SDPs, Weak and Strong Duality, Complementary Slackness -/

namespace PaperLib.Matrix

open _root_.Matrix

section MaxCutFeasible

variable {V : Type*}

/-- Feasibility predicate for the Max-Cut semidefinite relaxation: `X` is positive semidefinite
and standardized (all diagonal entries equal `1`). -/
def IsMaxCutFeasible (X : Matrix V V ℝ) : Prop :=
  X.PosSemidef ∧ X.IsStandardized

/-- Definitional equality for `PaperLib.Matrix.IsMaxCutFeasible`. -/
theorem isMaxCutFeasible_def (X : Matrix V V ℝ) :
    IsMaxCutFeasible X = (X.PosSemidef ∧ X.IsStandardized) := by rfl

@[simp, grind =]
theorem isMaxCutFeasible_iff {X : Matrix V V ℝ} :
    IsMaxCutFeasible X ↔ X.PosSemidef ∧ X.IsStandardized := by exact Iff.rfl

/-- A Max-Cut feasible matrix is positive semidefinite. -/
theorem IsMaxCutFeasible.posSemidef {X : Matrix V V ℝ} (hX : IsMaxCutFeasible X) :
    X.PosSemidef := (isMaxCutFeasible_iff.mp hX).1

/-- A Max-Cut feasible matrix is standardized. -/
theorem IsMaxCutFeasible.isStandardized {X : Matrix V V ℝ} (hX : IsMaxCutFeasible X) :
    X.IsStandardized := (isMaxCutFeasible_iff.mp hX).2

/-- A Max-Cut feasible matrix is symmetric. -/
theorem IsMaxCutFeasible.isSymm {X : Matrix V V ℝ} (hX : IsMaxCutFeasible X) : X.IsSymm :=
  isHermitian_iff_isSymm.mp hX.posSemidef.isHermitian

/-- Every diagonal entry of a Max-Cut feasible matrix equals `1`. -/
theorem IsMaxCutFeasible.diag_apply {X : Matrix V V ℝ} (hX : IsMaxCutFeasible X) (i : V) :
    X i i = 1 :=
  hX.isStandardized i

/-- Bridge between the `d`-dimensional elliptope `Matrix.elliptope d` and
`PaperLib.Matrix.IsMaxCutFeasible` on `Fin d`. -/
theorem mem_elliptope_iff_isMaxCutFeasible {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ} :
    X ∈ elliptope d ↔ IsMaxCutFeasible X := by
  rw [mem_elliptope_iff, isMaxCutFeasible_iff]

/-- The identity matrix is Max-Cut feasible. -/
theorem isMaxCutFeasible_one [DecidableEq V] : IsMaxCutFeasible (1 : Matrix V V ℝ) :=
  isMaxCutFeasible_iff.mpr ⟨PosSemidef.one, isStandardized_one⟩

/-- Principal submatrices preserve `PaperLib.Matrix.IsMaxCutFeasible`. -/
theorem IsMaxCutFeasible.submatrix {W : Type*} {X : Matrix V V ℝ}
    (hX : IsMaxCutFeasible X) (e : W → V) :
    IsMaxCutFeasible (X.submatrix e e) :=
  isMaxCutFeasible_iff.mpr ⟨hX.posSemidef.submatrix e, hX.isStandardized.submatrix e⟩

/-- Reindexing along an equivalence preserves `PaperLib.Matrix.IsMaxCutFeasible`. -/
theorem isMaxCutFeasible_reindex_iff {W : Type*} {X : Matrix V V ℝ} (e : V ≃ W) :
    IsMaxCutFeasible (X.reindex e e) ↔ IsMaxCutFeasible X :=
  ⟨fun h ↦ by
    simpa [reindex_apply, Equiv.symm_apply_apply] using h.submatrix e,
   fun h ↦ h.submatrix e.symm⟩

/-- The set of Max-Cut feasible matrices is convex. -/
theorem convex_isMaxCutFeasible : Convex ℝ {X : Matrix V V ℝ | IsMaxCutFeasible X} := by
  intro A hA B hB a b ha hb hab
  exact isMaxCutFeasible_iff.mpr ⟨(hA.posSemidef.smul ha).add (hB.posSemidef.smul hb),
    hA.isStandardized.affine_comb hB.isStandardized hab⟩

/-- Every entry of a Max-Cut feasible matrix has absolute value at most `1`. -/
theorem IsMaxCutFeasible.abs_apply_le_one {X : Matrix V V ℝ} (hX : IsMaxCutFeasible X)
    (i j : V) : |X i j| ≤ 1 := by
  let e : Fin 2 → V := ![i, j]
  have hmem : X.submatrix e e ∈ elliptope 2 :=
    mem_elliptope_iff_isMaxCutFeasible.mpr (hX.submatrix e)
  simpa [e] using abs_apply_le_one_of_mem_elliptope hmem 0 1

/-- Every entry of a Max-Cut feasible matrix lies in `[-1, 1]`. -/
theorem IsMaxCutFeasible.apply_mem_Icc {X : Matrix V V ℝ} (hX : IsMaxCutFeasible X)
    (i j : V) : X i j ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (hX.abs_apply_le_one i j)

/-- The set of Max-Cut feasible matrices on a finite index type is compact. -/
theorem isCompact_isMaxCutFeasible [Fintype V] :
    let _ := _root_.Matrix.normedAddCommGroup (m := V) (n := V) (α := ℝ)
    IsCompact {X : Matrix V V ℝ | IsMaxCutFeasible X} := by
  let _ := _root_.Matrix.normedAddCommGroup (m := V) (n := V) (α := ℝ)
  let d := Fintype.card V
  let e : V ≃ Fin d := Fintype.equivFin V
  let f : Matrix (Fin d) (Fin d) ℝ → Matrix V V ℝ := fun Y ↦ Y.reindex e.symm e.symm
  have hf_cont : Continuous f := by
    refine continuous_matrix fun i j ↦ ?_
    exact (continuous_apply (e j)).comp ((continuous_apply (e i)).comp continuous_id)
  have himg : f '' elliptope d = {X : Matrix V V ℝ | IsMaxCutFeasible X} := by
    ext X
    simp only [Set.mem_image, mem_elliptope_iff_isMaxCutFeasible, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact (isMaxCutFeasible_reindex_iff e.symm).mpr hY
    · intro hX
      refine ⟨X.reindex e e, (isMaxCutFeasible_reindex_iff e).mpr hX, ?_⟩
      ext i j
      simp [f, reindex_apply]
  rw [← himg]
  exact (isCompact_elliptope d).image hf_cont

/-- Every rank-one cut outer product `vecMulVec (cutSignVec S) (cutSignVec S)` is Max-Cut
feasible. -/
theorem isMaxCutFeasible_vecMulVec_cutSignVec (S : Finset V) :
    IsMaxCutFeasible (vecMulVec (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S)
      (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S)) := by
  rw [isMaxCutFeasible_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hpsd := TauCeti.posSemidef_rankOne (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S)
    have hEq : vecMulVec (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S)
        (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S) =
        fun a b ↦ star (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S a) *
          PaperLib.SimpleGraph.WeightedGraph.cutSignVec S b := by
      ext a b
      simp [vecMulVec_apply, star_trivial]
    rwa [hEq]
  · simp [vecMulVec_apply, PaperLib.SimpleGraph.WeightedGraph.cutSignVec_mul_self]

end MaxCutFeasible

end PaperLib.Matrix

namespace PaperLib.SimpleGraph.WeightedGraph

open _root_.SimpleGraph
open PaperLib.Matrix

section PrimalDualDefs

variable {V : Type*} [Fintype V]

/-- Primal SDP objective `(1 / 4 : ℝ) * (G.laplacian * X).trace` for Max-Cut. -/
noncomputable def maxCutPrimalObj (G : WeightedGraph V) (X : Matrix V V ℝ) : ℝ :=
  (1 / 4 : ℝ) * (G.laplacian * X).trace

/-- Definitional formula for `PaperLib.SimpleGraph.WeightedGraph.maxCutPrimalObj`. -/
theorem maxCutPrimalObj_def (G : WeightedGraph V) (X : Matrix V V ℝ) :
    G.maxCutPrimalObj X = (1 / 4 : ℝ) * (G.laplacian * X).trace := by rfl

/-- Symmetry of trace in `maxCutPrimalObj`. -/
theorem maxCutPrimalObj_eq_trace_mul_laplacian (G : WeightedGraph V) (X : Matrix V V ℝ) :
    G.maxCutPrimalObj X = (1 / 4 : ℝ) * (X * G.laplacian).trace := by
  rw [maxCutPrimalObj_def, Matrix.trace_mul_comm]

/-- On standardized matrices `X`, `G.maxCutPrimalObj X` equals
`(1 / 4 : ℝ) * ∑ i, ∑ j, G.weight i j * (1 - X i j)`. -/
theorem maxCutPrimalObj_eq_sum_one_sub (G : WeightedGraph V) {X : Matrix V V ℝ}
    (hX : X.IsStandardized) :
    G.maxCutPrimalObj X = (1 / 4 : ℝ) * ∑ i : V, ∑ j : V, G.weight i j * (1 - X i j) := by
  rw [maxCutPrimalObj_def]
  congr 1
  have hdiag (i : V) :
      (G.laplacian * X) i i = ∑ j : V, G.weight i j * (1 - X j i) := by
    have hmul : (G.laplacian * X) i i = (G.laplacian *ᵥ fun j ↦ X j i) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, G.laplacian_mulVec_apply_univ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX i]
  calc (G.laplacian * X).trace
    _ = ∑ i : V, (G.laplacian * X) i i := by simp [Matrix.trace]
    _ = ∑ i : V, ∑ j : V, G.weight i j * (1 - X j i) :=
        Finset.sum_congr rfl fun i _ ↦ hdiag i
    _ = ∑ j : V, ∑ i : V, G.weight i j * (1 - X j i) := Finset.sum_comm
    _ = ∑ j : V, ∑ i : V, G.weight j i * (1 - X j i) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [G.weight_symm i j]

/-- Continuity of `G.maxCutPrimalObj`. -/
theorem continuous_maxCutPrimalObj (G : WeightedGraph V) :
    let _ := Matrix.normedAddCommGroup (m := V) (n := V) (α := ℝ)
    Continuous G.maxCutPrimalObj := by
  let _ := Matrix.normedAddCommGroup (m := V) (n := V) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := V) (n := V) (α := ℝ)
  let L : Matrix V V ℝ →ₗ[ℝ] ℝ :=
    { toFun := G.maxCutPrimalObj
      map_add' X Y := by
        simp only [maxCutPrimalObj_def, Matrix.mul_add, Matrix.trace_add]
        ring
      map_smul' r X := by
        simp only [maxCutPrimalObj_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          RingHom.id_apply]
        ring }
  exact LinearMap.continuous_of_finiteDimensional L

/-- On a rank-one outer product `Matrix.vecMulVec x x`, `G.maxCutPrimalObj` equals
`(1 / 4 : ℝ) * (x ⬝ᵥ (G.laplacian *ᵥ x))`. -/
theorem maxCutPrimalObj_vecMulVec (G : WeightedGraph V) (x : V → ℝ) :
    G.maxCutPrimalObj (Matrix.vecMulVec x x) =
      (1 / 4 : ℝ) * (x ⬝ᵥ (G.laplacian *ᵥ x)) := by
  rw [maxCutPrimalObj_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.isSymm_laplacian.apply i j]
  ring

/-- The primal SDP objective of a rank-one cut matrix equals `G.cutWeight S`. -/
@[simp]
theorem maxCutPrimalObj_vecMulVec_cutSignVec (G : WeightedGraph V) (S : Finset V) :
    G.maxCutPrimalObj (Matrix.vecMulVec (cutSignVec S) (cutSignVec S)) = G.cutWeight S := by
  rw [maxCutPrimalObj_vecMulVec, cutWeight_eq_dirichlet]

/-- Optimal value of the Max-Cut primal SDP relaxation. -/
noncomputable def maxCutSDPVal (G : WeightedGraph V) : ℝ :=
  sSup (G.maxCutPrimalObj '' {X : Matrix V V ℝ | IsMaxCutFeasible X})

/-- Definitional formula for `PaperLib.SimpleGraph.WeightedGraph.maxCutSDPVal`. -/
theorem maxCutSDPVal_def (G : WeightedGraph V) :
    G.maxCutSDPVal = sSup (G.maxCutPrimalObj '' {X : Matrix V V ℝ | IsMaxCutFeasible X}) := by rfl

private lemma bddAbove_maxCutPrimalObj_image (G : WeightedGraph V) :
    BddAbove (G.maxCutPrimalObj '' {X : Matrix V V ℝ | IsMaxCutFeasible X}) := by
  let _ := Matrix.normedAddCommGroup (m := V) (n := V) (α := ℝ)
  exact (isCompact_isMaxCutFeasible.image G.continuous_maxCutPrimalObj).bddAbove

/-- Every Max-Cut feasible matrix has primal objective at most `G.maxCutSDPVal`. -/
theorem maxCutPrimalObj_le_maxCutSDPVal (G : WeightedGraph V) {X : Matrix V V ℝ}
    (hX : IsMaxCutFeasible X) : G.maxCutPrimalObj X ≤ G.maxCutSDPVal := by
  rw [maxCutSDPVal_def]
  exact le_csSup (G.bddAbove_maxCutPrimalObj_image) ⟨X, hX, rfl⟩

/-- Universal upper-bound characterization of `G.maxCutSDPVal`. -/
theorem maxCutSDPVal_le_iff (G : WeightedGraph V) {r : ℝ} :
    G.maxCutSDPVal ≤ r ↔ ∀ X : Matrix V V ℝ, IsMaxCutFeasible X → G.maxCutPrimalObj X ≤ r := by
  classical
  have hne : (G.maxCutPrimalObj '' {X : Matrix V V ℝ | IsMaxCutFeasible X}).Nonempty :=
    ⟨G.maxCutPrimalObj 1, 1, isMaxCutFeasible_one, rfl⟩
  rw [maxCutSDPVal_def, csSup_le_iff G.bddAbove_maxCutPrimalObj_image hne]
  exact ⟨fun h X hX ↦ h (G.maxCutPrimalObj X) ⟨X, hX, rfl⟩,
    by rintro h _ ⟨X, hX, rfl⟩; exact h X hX⟩

/-- Primal optimality predicate for the Max-Cut SDP. -/
def IsMaxCutPrimalOptimal (G : WeightedGraph V) (X : Matrix V V ℝ) : Prop :=
  IsMaxCutFeasible X ∧
    ∀ X' : Matrix V V ℝ, IsMaxCutFeasible X' → G.maxCutPrimalObj X' ≤ G.maxCutPrimalObj X

/-- Definitional equality for `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutPrimalOptimal`. -/
theorem isMaxCutPrimalOptimal_def (G : WeightedGraph V) (X : Matrix V V ℝ) :
    G.IsMaxCutPrimalOptimal X =
      (IsMaxCutFeasible X ∧
        ∀ X' : Matrix V V ℝ, IsMaxCutFeasible X' → G.maxCutPrimalObj X' ≤ G.maxCutPrimalObj X) := by
  rfl

@[grind =]
theorem isMaxCutPrimalOptimal_iff {G : WeightedGraph V} {X : Matrix V V ℝ} :
    G.IsMaxCutPrimalOptimal X ↔
      IsMaxCutFeasible X ∧
        ∀ X' : Matrix V V ℝ, IsMaxCutFeasible X' → G.maxCutPrimalObj X' ≤ G.maxCutPrimalObj X := by
  exact Iff.rfl

/-- Primal optimality is equivalent to feasibility together with attainment of `G.maxCutSDPVal`. -/
theorem isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq (G : WeightedGraph V)
    {X : Matrix V V ℝ} :
    G.IsMaxCutPrimalOptimal X ↔ IsMaxCutFeasible X ∧ G.maxCutPrimalObj X = G.maxCutSDPVal := by
  rw [isMaxCutPrimalOptimal_iff]
  refine ⟨fun ⟨hX, hmax⟩ ↦ ⟨hX, le_antisymm (G.maxCutPrimalObj_le_maxCutSDPVal hX)
      (G.maxCutSDPVal_le_iff.mpr hmax)⟩,
    fun ⟨hX, heq⟩ ↦ ⟨hX, fun X' hX' ↦ heq ▸ G.maxCutPrimalObj_le_maxCutSDPVal hX'⟩⟩

/-- Dual slack matrix `Matrix.diagonal y - (1 / 4 : ℝ) • G.laplacian` for Max-Cut. -/
noncomputable def maxCutDualSlack (G : WeightedGraph V) (y : V → ℝ) : Matrix V V ℝ :=
  let _ := Classical.decEq V
  Matrix.diagonal y - (1 / 4 : ℝ) • G.laplacian

/-- Definitional formula for `PaperLib.SimpleGraph.WeightedGraph.maxCutDualSlack`. -/
theorem maxCutDualSlack_def [DecidableEq V] (G : WeightedGraph V) (y : V → ℝ) :
    G.maxCutDualSlack y = Matrix.diagonal y - (1 / 4 : ℝ) • G.laplacian := by
  unfold maxCutDualSlack
  congr!

@[simp, grind =]
theorem maxCutDualSlack_apply [DecidableEq V] (G : WeightedGraph V) (y : V → ℝ) (i j : V) :
    G.maxCutDualSlack y i j =
      (if i = j then y i else 0) - (1 / 4 : ℝ) * G.laplacian i j := by
  simp [maxCutDualSlack_def, Matrix.diagonal_apply]

/-- The dual slack matrix `G.maxCutDualSlack y` is always symmetric. -/
theorem isSymm_maxCutDualSlack (G : WeightedGraph V) (y : V → ℝ) :
    (G.maxCutDualSlack y).IsSymm := by
  classical
  rw [G.maxCutDualSlack_def]
  exact (Matrix.isSymm_diagonal y).sub (G.isSymm_laplacian.smul (1 / 4 : ℝ))

/-- Dual feasibility predicate for Max-Cut: `G.maxCutDualSlack y` is positive semidefinite. -/
def IsMaxCutDualFeasible (G : WeightedGraph V) (y : V → ℝ) : Prop :=
  (G.maxCutDualSlack y).PosSemidef

/-- Definitional equality for `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutDualFeasible`. -/
theorem isMaxCutDualFeasible_def (G : WeightedGraph V) (y : V → ℝ) :
    G.IsMaxCutDualFeasible y = (G.maxCutDualSlack y).PosSemidef := by rfl

@[simp, grind =]
theorem isMaxCutDualFeasible_iff {G : WeightedGraph V} {y : V → ℝ} :
    G.IsMaxCutDualFeasible y ↔ (G.maxCutDualSlack y).PosSemidef := by exact Iff.rfl

/-- Dual SDP objective `∑ i : V, y i` for Max-Cut. -/
def maxCutDualObj (y : V → ℝ) : ℝ := ∑ i : V, y i

/-- Definitional formula for `PaperLib.SimpleGraph.WeightedGraph.maxCutDualObj`. -/
theorem maxCutDualObj_def (y : V → ℝ) : maxCutDualObj y = ∑ i : V, y i := by rfl

/-- Trace representation `maxCutDualObj y = (Matrix.diagonal y).trace`. -/
theorem maxCutDualObj_eq_trace_diagonal [DecidableEq V] (y : V → ℝ) :
    maxCutDualObj y = (Matrix.diagonal y).trace := by
  simp [maxCutDualObj_def, Matrix.trace]

/-- Dual optimality predicate for the Max-Cut SDP. -/
def IsMaxCutDualOptimal (G : WeightedGraph V) (y : V → ℝ) : Prop :=
  G.IsMaxCutDualFeasible y ∧
    ∀ y' : V → ℝ, G.IsMaxCutDualFeasible y' → maxCutDualObj y ≤ maxCutDualObj y'

/-- Definitional equality for `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutDualOptimal`. -/
theorem isMaxCutDualOptimal_def (G : WeightedGraph V) (y : V → ℝ) :
    G.IsMaxCutDualOptimal y =
      (G.IsMaxCutDualFeasible y ∧
        ∀ y' : V → ℝ, G.IsMaxCutDualFeasible y' → maxCutDualObj y ≤ maxCutDualObj y') := by rfl

@[grind =]
theorem isMaxCutDualOptimal_iff {G : WeightedGraph V} {y : V → ℝ} :
    G.IsMaxCutDualOptimal y ↔
      G.IsMaxCutDualFeasible y ∧
        ∀ y' : V → ℝ, G.IsMaxCutDualFeasible y' → maxCutDualObj y ≤ maxCutDualObj y' := by
  exact Iff.rfl

end PrimalDualDefs

section Duality

variable {V : Type*} [Fintype V]

/-- Algebraic duality gap identity: for any standardized matrix `X` and dual vector `y`,
`maxCutDualObj y - G.maxCutPrimalObj X = (G.maxCutDualSlack y * X).trace`. -/
theorem maxCutSDP_duality_gap (G : WeightedGraph V) {X : Matrix V V ℝ} (hX : X.IsStandardized)
    (y : V → ℝ) :
    maxCutDualObj y - G.maxCutPrimalObj X = (G.maxCutDualSlack y * X).trace := by
  classical
  rw [G.maxCutDualSlack_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, ← G.maxCutPrimalObj_def]
  congr 1
  simp only [maxCutDualObj_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hX i]
  · intro j _ hji
    simp [hji.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Reversed-product form of the algebraic duality gap identity. -/
theorem maxCutSDP_duality_gap_comm (G : WeightedGraph V) {X : Matrix V V ℝ}
    (hX : X.IsStandardized) (y : V → ℝ) :
    maxCutDualObj y - G.maxCutPrimalObj X = (X * G.maxCutDualSlack y).trace := by
  rw [G.maxCutSDP_duality_gap hX y, Matrix.trace_mul_comm]

/-- **Weak duality for Max-Cut SDP**: every primal feasible `X` and dual feasible `y` satisfy
`G.maxCutPrimalObj X ≤ maxCutDualObj y`. -/
theorem maxCutSDP_weak_duality (G : WeightedGraph V) {X : Matrix V V ℝ}
    (hX : IsMaxCutFeasible X) {y : V → ℝ} (hy : G.IsMaxCutDualFeasible y) :
    G.maxCutPrimalObj X ≤ maxCutDualObj y := by
  have hgap : 0 ≤ maxCutDualObj y - G.maxCutPrimalObj X := by
    rw [G.maxCutSDP_duality_gap hX.isStandardized y]
    exact (isMaxCutDualFeasible_iff.mp hy).trace_mul_nonneg hX.posSemidef
  linarith

/-- Any dual feasible vector `y` upper-bounds `G.maxCutSDPVal`. -/
theorem maxCutSDPVal_le_maxCutDualObj (G : WeightedGraph V) {y : V → ℝ}
    (hy : G.IsMaxCutDualFeasible y) : G.maxCutSDPVal ≤ maxCutDualObj y :=
  G.maxCutSDPVal_le_iff.mpr fun _ hX ↦ G.maxCutSDP_weak_duality hX hy

/-- Complementary slackness characterization of zero duality gap for a feasible primal–dual pair
`(X, y)`. -/
theorem maxCutPrimalObj_eq_maxCutDualObj_iff (G : WeightedGraph V) {X : Matrix V V ℝ}
    (hX : IsMaxCutFeasible X) {y : V → ℝ} (hy : G.IsMaxCutDualFeasible y) :
    G.maxCutPrimalObj X = maxCutDualObj y ↔ X * G.maxCutDualSlack y = 0 := by
  have hsub : maxCutDualObj y - G.maxCutPrimalObj X = 0 ↔ G.maxCutPrimalObj X = maxCutDualObj y :=
    by rw [sub_eq_zero, eq_comm]
  rw [← hsub, G.maxCutSDP_duality_gap_comm hX.isStandardized y,
    hX.posSemidef.trace_mul_eq_zero_iff (isMaxCutDualFeasible_iff.mp hy)]

/-- KKT optimality certificate: any feasible pair `(X, y)` with equal primal and dual objectives
is simultaneously primal optimal, dual optimal, and attains `G.maxCutSDPVal`. -/
theorem isMaxCutPrimalOptimal_and_isMaxCutDualOptimal_of_eq (G : WeightedGraph V)
    {X : Matrix V V ℝ} (hX : IsMaxCutFeasible X) {y : V → ℝ} (hy : G.IsMaxCutDualFeasible y)
    (heq : G.maxCutPrimalObj X = maxCutDualObj y) :
    G.IsMaxCutPrimalOptimal X ∧ G.IsMaxCutDualOptimal y ∧
      G.maxCutSDPVal = G.maxCutPrimalObj X := by
  refine ⟨isMaxCutPrimalOptimal_iff.mpr ⟨hX, fun X' hX' ↦ heq ▸ G.maxCutSDP_weak_duality hX' hy⟩,
    isMaxCutDualOptimal_iff.mpr ⟨hy, fun y' hy' ↦ heq ▸ G.maxCutSDP_weak_duality hX hy'⟩,
    le_antisymm (heq ▸ G.maxCutSDPVal_le_maxCutDualObj hy) (G.maxCutPrimalObj_le_maxCutSDPVal hX)⟩

private noncomputable def diagLinearMap :
    Matrix.SymmFrobenius V →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun X := WithLp.toLp 2 fun i ↦ X.toMatrix i i
  map_add' X Y := by ext i; simp
  map_smul' r X := by ext i; simp

private noncomputable def diagLinearCLM :
    Matrix.SymmFrobenius V →L[ℝ] EuclideanSpace ℝ V where
  toLinearMap := diagLinearMap
  cont := (diagLinearMap (V := V)).continuous_of_finiteDimensional

private lemma diagLinearCLM_apply (X : Matrix.SymmFrobenius V) (i : V) :
    (diagLinearCLM X).ofLp i = X.toMatrix i i :=
  rfl

private lemma adjoint_diagLinearCLM (y : EuclideanSpace ℝ V) :
    let _ := Classical.decEq V
    (diagLinearCLM (V := V)).adjoint y =
      Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal y.ofLp) (Matrix.isSymm_diagonal y.ofLp) := by
  classical
  apply ext_inner_left ℝ
  intro X
  rw [ContinuousLinearMap.adjoint_inner_right, Matrix.SymmFrobenius.inner_eq_trace_mul,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  have hlhs : inner ℝ (diagLinearCLM X) y = ∑ i : V, X.toMatrix i i * y.ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [diagLinearCLM_apply, RCLike.inner_apply, mul_comm]
  have hrhs : (X.toMatrix * Matrix.diagonal y.ofLp).trace =
      ∑ i : V, X.toMatrix i i * y.ofLp i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
  exact hlhs.trans hrhs.symm

private lemma posDef_maxCutDualSlack_slater (G : WeightedGraph V) :
    (G.maxCutDualSlack fun i ↦ 1 + ∑ j : V, G.weight i j).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_maxCutDualSlack _)) fun x hx ↦ ?_
  have hsum_pos : 0 < ∑ i : V, x i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hquad : x ⬝ᵥ (G.maxCutDualSlack (fun i ↦ 1 + ∑ j : V, G.weight i j) *ᵥ x) =
      ∑ i : V, (1 + ∑ j : V, G.weight i j) * x i ^ 2 -
        (1 / 4 : ℝ) * (x ⬝ᵥ (G.laplacian *ᵥ x)) := by
    rw [G.maxCutDualSlack_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdir : (1 / 4 : ℝ) * (x ⬝ᵥ (G.laplacian *ᵥ x)) ≤
      (1 / 2 : ℝ) * ∑ i : V, (∑ j : V, G.weight i j) * x i ^ 2 := by
    rw [G.dotProduct_laplacian_mulVec_eq_dirichlet]
    have hpt :
        ∑ i : V, ∑ j : V, G.weight i j * (x i - x j) ^ 2 ≤
          ∑ i : V, ∑ j : V, G.weight i j * (2 * x i ^ 2 + 2 * x j ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (G.weight_nonneg i j)
      nlinarith [sq_nonneg (x i + x j)]
    have hsplit :
        ∑ i : V, ∑ j : V, G.weight i j * (2 * x i ^ 2 + 2 * x j ^ 2) =
          4 * ∑ i : V, (∑ j : V, G.weight i j) * x i ^ 2 := by
      have hexp :
          (∑ i : V, ∑ j : V, G.weight i j * (2 * x i ^ 2 + 2 * x j ^ 2)) =
            (∑ i : V, ∑ j : V, 2 * G.weight i j * x i ^ 2) +
              ∑ i : V, ∑ j : V, 2 * G.weight i j * x j ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h1 : ∑ i : V, ∑ j : V, 2 * G.weight i j * x i ^ 2 =
          2 * ∑ i : V, (∑ j : V, G.weight i j) * x i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ i : V, ∑ j : V, 2 * G.weight i j * x j ^ 2 =
          2 * ∑ i : V, (∑ j : V, G.weight i j) * x i ^ 2 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [G.weight_symm i j]; ring
      rw [hexp, h1, h2]
      ring
    linarith
  have hw_nonneg : 0 ≤ ∑ i : V, (∑ j : V, G.weight i j) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (Finset.sum_nonneg fun j _ ↦ G.weight_nonneg i j) (sq_nonneg _)
  have hdiag_split : ∑ i : V, (1 + ∑ j : V, G.weight i j) * x i ^ 2 =
      (∑ i : V, x i ^ 2) + ∑ i : V, (∑ j : V, G.weight i j) * x i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [star_trivial, hquad, hdiag_split]
  linarith

/-- **Strong duality and primal–dual attainment for Max-Cut SDP** (via Slater's condition on
`ProperCone.psdCone`): there exist optimal primal `X*` and optimal dual `y*` attaining
`G.maxCutSDPVal` with zero duality gap and complementary slackness. -/
theorem maxCutSDP_strong_duality (G : WeightedGraph V) :
    ∃ (X : Matrix V V ℝ) (y : V → ℝ),
      G.IsMaxCutPrimalOptimal X ∧
      G.IsMaxCutDualOptimal y ∧
      G.maxCutPrimalObj X = G.maxCutSDPVal ∧
      maxCutDualObj y = G.maxCutSDPVal ∧
      X * G.maxCutDualSlack y = 0 ∧
      G.maxCutDualSlack y * X = 0 := by
  classical
  let K := ProperCone.psdCone V
  let A : Matrix.SymmFrobenius V →L[ℝ] EuclideanSpace ℝ V := diagLinearCLM
  let b : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let Lsym : Matrix.SymmFrobenius V :=
    Matrix.SymmFrobenius.ofIsSymm G.laplacian G.isSymm_laplacian
  let c : Matrix.SymmFrobenius V := -((1 / 4 : ℝ) • Lsym)
  have hP : K.HasPrimalSlater A b := by
    refine ⟨Matrix.SymmFrobenius.ofIsSymm (1 : Matrix V V ℝ) Matrix.isSymm_one, ?_, ?_⟩
    · rw [ProperCone.mem_interior_psdCone_iff, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact Matrix.PosDef.one
    · ext i
      simp [A, diagLinearCLM_apply, b]
  have hD : K.HasDualSlater A c := by
    let y₀ : EuclideanSpace ℝ V := WithLp.toLp 2 fun i ↦ -(1 + ∑ j : V, G.weight i j)
    refine ⟨y₀, ?_⟩
    rw [ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff]
    have hm : (c - A.adjoint y₀).toMatrix =
        G.maxCutDualSlack fun i ↦ 1 + ∑ j : V, G.weight i j := by
      rw [map_sub, map_neg, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        adjoint_diagLinearCLM, Matrix.SymmFrobenius.toMatrix_ofIsSymm, G.maxCutDualSlack_def]
      ext i j
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply, y₀]
      split_ifs <;> ring
    rw [hm]
    exact G.posDef_maxCutDualSlack_slater
  obtain ⟨_, _, _, x, y, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have hx_mem : x ∈ K.primalFeasible A b := (ProperCone.isPrimalOptimal_iff.mp hxOpt).1
  have hy_mem : y ∈ K.dualFeasible A c := (ProperCone.isDualOptimal_iff.mp hyOpt).1
  let X : Matrix V V ℝ := x.toMatrix
  let z : V → ℝ := -y.ofLp
  have hX_feas : IsMaxCutFeasible X := by
    rw [isMaxCutFeasible_iff]
    refine ⟨ProperCone.mem_psdCone_iff.mp hx_mem.1, fun i ↦ ?_⟩
    have hi := congrArg (fun u : EuclideanSpace ℝ V ↦ u.ofLp i) hx_mem.2
    simpa [A, diagLinearCLM_apply, b, X] using hi
  have hslack : (c - A.adjoint y).toMatrix = G.maxCutDualSlack z := by
    rw [map_sub, map_neg, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      adjoint_diagLinearCLM, Matrix.SymmFrobenius.toMatrix_ofIsSymm, G.maxCutDualSlack_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, z, Pi.neg_apply]
    split_ifs <;> ring
  have hz_feas : G.IsMaxCutDualFeasible z := by
    rw [isMaxCutDualFeasible_iff, ← hslack]
    have hyK : c - A.adjoint y ∈ K := by
      simpa only [K, ProperCone.innerDual_psdCone] using ProperCone.mem_dualFeasible_iff.mp hy_mem
    exact ProperCone.mem_psdCone_iff.mp hyK
  have htr : (X * G.maxCutDualSlack z).trace = 0 := by
    rw [← hslack, ← Matrix.SymmFrobenius.inner_eq_trace_mul]
    exact hcompl
  have heq : G.maxCutPrimalObj X = maxCutDualObj z := by
    have hgap := G.maxCutSDP_duality_gap_comm hX_feas.isStandardized z
    rw [htr] at hgap
    linarith
  obtain ⟨hXOpt, hzOpt, hval⟩ :=
    G.isMaxCutPrimalOptimal_and_isMaxCutDualOptimal_of_eq hX_feas hz_feas heq
  have hcs1 : X * G.maxCutDualSlack z = 0 :=
    (G.maxCutPrimalObj_eq_maxCutDualObj_iff hX_feas hz_feas).mp heq
  have hcs2 : G.maxCutDualSlack z * X = 0 :=
    (hX_feas.posSemidef.mul_eq_zero_comm (isMaxCutDualFeasible_iff.mp hz_feas)).mp hcs1
  exact ⟨X, z, hXOpt, hzOpt, hval.symm, heq.symm.trans hval.symm, hcs1, hcs2⟩

/-- Existence of a primal optimal Max-Cut SDP matrix. -/
theorem exists_isMaxCutPrimalOptimal (G : WeightedGraph V) :
    ∃ X : Matrix V V ℝ, G.IsMaxCutPrimalOptimal X :=
  let ⟨X, _, hX, _⟩ := G.maxCutSDP_strong_duality
  ⟨X, hX⟩

/-- Existence of a dual optimal Max-Cut SDP vector. -/
theorem exists_isMaxCutDualOptimal (G : WeightedGraph V) :
    ∃ y : V → ℝ, G.IsMaxCutDualOptimal y :=
  let ⟨_, y, _, hy, _⟩ := G.maxCutSDP_strong_duality
  ⟨y, hy⟩

/-- Every dual optimal vector attains `G.maxCutSDPVal`. -/
theorem IsMaxCutDualOptimal.maxCutDualObj_eq (G : WeightedGraph V) {y : V → ℝ}
    (hy : G.IsMaxCutDualOptimal y) : maxCutDualObj y = G.maxCutSDPVal := by
  obtain ⟨_, y₀, _, hy₀, _, hy₀_val, _⟩ := G.maxCutSDP_strong_duality
  have hy_feas : G.IsMaxCutDualFeasible y := (isMaxCutDualOptimal_iff.mp hy).1
  have hy₀_feas : G.IsMaxCutDualFeasible y₀ := (isMaxCutDualOptimal_iff.mp hy₀).1
  exact le_antisymm (hy₀_val ▸ (isMaxCutDualOptimal_iff.mp hy).2 y₀ hy₀_feas)
    (G.maxCutSDPVal_le_maxCutDualObj hy_feas)

/-- **Complementary slackness for arbitrary optimal Max-Cut primal–dual pairs**: for any primal
optimal `X` and any dual optimal `y`, `X * G.maxCutDualSlack y = 0` and
`G.maxCutDualSlack y * X = 0`. -/
theorem maxCutSDP_complementary_slackness (G : WeightedGraph V) {X : Matrix V V ℝ}
    (hX : G.IsMaxCutPrimalOptimal X) {y : V → ℝ} (hy : G.IsMaxCutDualOptimal y) :
    X * G.maxCutDualSlack y = 0 ∧ G.maxCutDualSlack y * X = 0 := by
  have hX_eq := (G.isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq.mp hX).1
  have hX_val := (G.isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq.mp hX).2
  have hy_feas := (isMaxCutDualOptimal_iff.mp hy).1
  have hgap : G.maxCutPrimalObj X = maxCutDualObj y := hX_val.trans hy.maxCutDualObj_eq.symm
  have hcs1 : X * G.maxCutDualSlack y = 0 :=
    (G.maxCutPrimalObj_eq_maxCutDualObj_iff hX_eq hy_feas).mp hgap
  have hcs2 : G.maxCutDualSlack y * X = 0 :=
    (hX_eq.posSemidef.mul_eq_zero_comm (isMaxCutDualFeasible_iff.mp hy_feas)).mp hcs1
  exact ⟨hcs1, hcs2⟩

end Duality

end PaperLib.SimpleGraph.WeightedGraph

/-! ### 3. Delorme–Poljak Properties, Rank-One Exactness, Rank Identity, and Witnesses -/

namespace PaperLib.SimpleGraph.WeightedGraph

open _root_.SimpleGraph
open PaperLib.Matrix

section Scale

variable {V : Type*}

/-- Positive scalar scaling of a weighted undirected graph. -/
def scale (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) : WeightedGraph V where
  graph := G.graph
  weight u v := k * G.weight u v
  weight_symm u v := by rw [G.weight_symm]
  weight_pos_of_adj h := mul_pos hk (G.weight_pos_of_adj h)
  weight_eq_zero_of_not_adj h := by rw [G.weight_eq_zero_of_not_adj h, mul_zero]

@[simp, grind =]
theorem scale_graph (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) :
    (G.scale k hk).graph = G.graph := by rfl

@[simp, grind =]
theorem scale_weight (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) (u v : V) :
    (G.scale k hk).weight u v = k * G.weight u v := by rfl

end Scale

section DelormePoljak

variable {V : Type*} [Fintype V]

/-- The Max-Cut SDP relaxation upper-bounds the combinatorial maximum cut weight:
`G.maxCutWeight ≤ G.maxCutSDPVal`. -/
theorem maxCutWeight_le_maxCutSDPVal (G : WeightedGraph V) :
    G.maxCutWeight ≤ G.maxCutSDPVal := by
  rw [G.maxCutWeight_le_iff]
  intro S
  rw [← G.maxCutPrimalObj_vecMulVec_cutSignVec S]
  exact G.maxCutPrimalObj_le_maxCutSDPVal (isMaxCutFeasible_vecMulVec_cutSignVec S)

/-- `G.maxCutSDPVal` is nonnegative. -/
theorem maxCutSDPVal_nonneg (G : WeightedGraph V) : 0 ≤ G.maxCutSDPVal :=
  G.maxCutWeight_nonneg.trans G.maxCutWeight_le_maxCutSDPVal

/-- Scaling edge weights by `k > 0` scales the weighted Laplacian by `k`. -/
theorem scale_laplacian (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) :
    (G.scale k hk).laplacian = k • G.laplacian := by
  classical
  ext i j
  simp only [laplacian_def, Matrix.outLaplacian_apply, Matrix.outWeight_def, weightMatrix_apply,
    scale_weight, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij, Finset.mul_sum]
  · simp [hij]

/-- Scaling edge weights by `k > 0` scales every cut weight by `k`. -/
@[simp]
theorem scale_cutWeight (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) (S : Finset V) :
    (G.scale k hk).cutWeight S = k * G.cutWeight S := by
  classical
  simp only [cutWeight_def, scale_weight, Finset.mul_sum]

/-- Scaling edge weights by `k > 0` scales `G.maxCutWeight` by `k`. -/
@[simp]
theorem scale_maxCutWeight (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) :
    (G.scale k hk).maxCutWeight = k * G.maxCutWeight := by
  obtain ⟨S, hS⟩ := G.exists_cutWeight_eq_maxCutWeight
  apply le_antisymm
  · rw [maxCutWeight_le_iff]
    intro T
    rw [scale_cutWeight]
    exact mul_le_mul_of_nonneg_left (G.cutWeight_le_maxCutWeight T) hk.le
  · rw [← hS, ← scale_cutWeight G k hk S]
    exact cutWeight_le_maxCutWeight _ S

/-- Scaling edge weights by `k > 0` scales `G.maxCutPrimalObj X` by `k`. -/
@[simp]
theorem scale_maxCutPrimalObj (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) (X : Matrix V V ℝ) :
    (G.scale k hk).maxCutPrimalObj X = k * G.maxCutPrimalObj X := by
  simp only [maxCutPrimalObj_def, scale_laplacian, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  ring

/-- Scaling edge weights by `k > 0` scales `G.maxCutSDPVal` by `k`. -/
@[simp]
theorem scale_maxCutSDPVal (G : WeightedGraph V) (k : ℝ) (hk : 0 < k) :
    (G.scale k hk).maxCutSDPVal = k * G.maxCutSDPVal := by
  obtain ⟨X, _, hXopt, _, hXval, _⟩ := G.maxCutSDP_strong_duality
  have hX_feas : IsMaxCutFeasible X := (G.isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq.mp hXopt).1
  apply le_antisymm
  · rw [maxCutSDPVal_le_iff]
    intro X' hX'
    rw [scale_maxCutPrimalObj]
    exact mul_le_mul_of_nonneg_left (G.maxCutPrimalObj_le_maxCutSDPVal hX') hk.le
  · rw [← hXval, ← scale_maxCutPrimalObj G k hk X]
    exact maxCutPrimalObj_le_maxCutSDPVal _ hX_feas

/-- Entrywise monotonicity of `G.maxCutSDPVal` under weight increase. -/
theorem maxCutSDPVal_mono {G₁ G₂ : WeightedGraph V} (h : ∀ i j, G₁.weight i j ≤ G₂.weight i j) :
    G₁.maxCutSDPVal ≤ G₂.maxCutSDPVal := by
  rw [G₁.maxCutSDPVal_le_iff]
  intro X hX
  have hobj : G₁.maxCutPrimalObj X ≤ G₂.maxCutPrimalObj X := by
    rw [G₁.maxCutPrimalObj_eq_sum_one_sub hX.isStandardized,
      G₂.maxCutPrimalObj_eq_sum_one_sub hX.isStandardized]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1x : 0 ≤ 1 - X i j := sub_nonneg.mpr (hX.apply_mem_Icc i j).2
    exact mul_le_mul_of_nonneg_right (h i j) h1x
  exact hobj.trans (G₂.maxCutPrimalObj_le_maxCutSDPVal hX)

/-- Graph isomorphism invariance of `cutWeight` along any weight-preserving bijection. -/
theorem cutWeight_eq_of_equiv {W : Type*} [Fintype W]
    {G₁ : WeightedGraph V} {G₂ : WeightedGraph W} (e : V ≃ W)
    (hw : ∀ u v, G₂.weight (e u) (e v) = G₁.weight u v) (S : Finset V) :
    let _ := Classical.decEq W
    G₂.cutWeight (S.map e.toEmbedding) = G₁.cutWeight S := by
  classical
  rw [G₂.cutWeight_def, G₁.cutWeight_def]
  have hcompl : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
    ext w
    simp
  rw [hcompl, Finset.sum_map, Finset.sum_congr rfl fun i _ ↦ Finset.sum_map _ _ _]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hw i j

/-- Graph isomorphism invariance of `maxCutWeight` along any weight-preserving bijection. -/
theorem maxCutWeight_eq_of_equiv {W : Type*} [Fintype W]
    {G₁ : WeightedGraph V} {G₂ : WeightedGraph W} (e : V ≃ W)
    (hw : ∀ u v, G₂.weight (e u) (e v) = G₁.weight u v) :
    G₁.maxCutWeight = G₂.maxCutWeight := by
  classical
  apply le_antisymm
  · rw [G₁.maxCutWeight_le_iff]
    intro S
    rw [← cutWeight_eq_of_equiv e hw S]
    exact G₂.cutWeight_le_maxCutWeight _
  · rw [G₂.maxCutWeight_le_iff]
    intro T
    have hT : G₂.cutWeight T = G₁.cutWeight (T.map e.symm.toEmbedding) := by
      convert (cutWeight_eq_of_equiv (G₁ := G₂) (G₂ := G₁) e.symm (fun u v ↦ ?_) T).symm
      simpa using (hw (e.symm u) (e.symm v)).symm
    rw [hT]
    exact G₁.cutWeight_le_maxCutWeight _

/-- Graph isomorphism invariance of `maxCutPrimalObj` under reindexing along a weight-preserving
bijection. -/
theorem maxCutPrimalObj_reindex_of_equiv {W : Type*} [Fintype W]
    {G₁ : WeightedGraph V} {G₂ : WeightedGraph W} (e : V ≃ W)
    (hw : ∀ u v, G₂.weight (e u) (e v) = G₁.weight u v) {X : Matrix V V ℝ}
    (hX : X.IsStandardized) :
    G₂.maxCutPrimalObj (X.reindex e e) = G₁.maxCutPrimalObj X := by
  have hX' : (X.reindex e e).IsStandardized := by
    intro w
    simpa [Matrix.reindex_apply] using hX (e.symm w)
  rw [G₂.maxCutPrimalObj_eq_sum_one_sub hX', G₁.maxCutPrimalObj_eq_sum_one_sub hX]
  congr 1
  refine (Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
  simp [Matrix.reindex_apply, hw i j]

/-- Graph isomorphism invariance of `maxCutSDPVal` along any weight-preserving bijection. -/
theorem maxCutSDPVal_eq_of_equiv {W : Type*} [Fintype W]
    {G₁ : WeightedGraph V} {G₂ : WeightedGraph W} (e : V ≃ W)
    (hw : ∀ u v, G₂.weight (e u) (e v) = G₁.weight u v) :
    G₁.maxCutSDPVal = G₂.maxCutSDPVal := by
  apply le_antisymm
  · rw [G₁.maxCutSDPVal_le_iff]
    intro X hX
    rw [← maxCutPrimalObj_reindex_of_equiv e hw hX.isStandardized]
    exact G₂.maxCutPrimalObj_le_maxCutSDPVal ((isMaxCutFeasible_reindex_iff e).mpr hX)
  · rw [G₂.maxCutSDPVal_le_iff]
    intro Y hY
    have heq : G₂.maxCutPrimalObj Y = G₁.maxCutPrimalObj (Y.reindex e.symm e.symm) := by
      refine (maxCutPrimalObj_reindex_of_equiv (G₁ := G₂) (G₂ := G₁) e.symm
        (fun u v ↦ ?_) hY.isStandardized).symm
      simpa using (hw (e.symm u) (e.symm v)).symm
    rw [heq]
    exact G₁.maxCutPrimalObj_le_maxCutSDPVal ((isMaxCutFeasible_reindex_iff e.symm).mpr hY)

/-- A weighted graph is *Max-Cut SDP exact* if its SDP value equals its combinatorial maximum cut
weight. -/
def IsMaxCutExact (G : WeightedGraph V) : Prop :=
  G.maxCutSDPVal = G.maxCutWeight

/-- Definitional equality for `PaperLib.SimpleGraph.WeightedGraph.IsMaxCutExact`. -/
theorem isMaxCutExact_def (G : WeightedGraph V) :
    G.IsMaxCutExact = (G.maxCutSDPVal = G.maxCutWeight) := by rfl

@[simp, grind =]
theorem isMaxCutExact_iff {G : WeightedGraph V} :
    G.IsMaxCutExact ↔ G.maxCutSDPVal = G.maxCutWeight := by exact Iff.rfl

end DelormePoljak

end PaperLib.SimpleGraph.WeightedGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- An unweighted simple graph `H` is *Max-Cut SDP exact* if `(WeightedGraph.ofSimpleGraph H)`
is Max-Cut SDP exact. -/
def IsMaxCutExact {V : Type*} [Fintype V] (H : SimpleGraph V) : Prop :=
  (WeightedGraph.ofSimpleGraph H).IsMaxCutExact

/-- Definitional equality for `PaperLib.SimpleGraph.IsMaxCutExact`. -/
theorem isMaxCutExact_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    IsMaxCutExact H = (WeightedGraph.ofSimpleGraph H).IsMaxCutExact := by rfl

@[simp, grind =]
theorem isMaxCutExact_iff {V : Type*} [Fintype V] {H : SimpleGraph V} :
    IsMaxCutExact H ↔ (WeightedGraph.ofSimpleGraph H).IsMaxCutExact := by exact Iff.rfl

/-- Isomorphism invariance of `PaperLib.SimpleGraph.WeightedGraph.maxCutSDPVal` for unweighted
graphs. -/
theorem Iso.maxCutSDPVal_eq {V W : Type*} [Fintype V] [Fintype W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    (WeightedGraph.ofSimpleGraph H₁).maxCutSDPVal =
      (WeightedGraph.ofSimpleGraph H₂).maxCutSDPVal := by
  classical
  refine WeightedGraph.maxCutSDPVal_eq_of_equiv e.toEquiv fun u v ↦ ?_
  simp [WeightedGraph.ofSimpleGraph_weight_def, e.map_rel_iff]

/-- Isomorphism invariance of `PaperLib.SimpleGraph.IsMaxCutExact`. -/
theorem Iso.isMaxCutExact_iff {V W : Type*} [Fintype V] [Fintype W]
    {H₁ : SimpleGraph V} {H₂ : SimpleGraph W} (e : H₁ ≃g H₂) :
    IsMaxCutExact H₁ ↔ IsMaxCutExact H₂ := by
  classical
  have hw : ∀ u v, (WeightedGraph.ofSimpleGraph H₂).weight (e u) (e v) =
      (WeightedGraph.ofSimpleGraph H₁).weight u v := by
    intro u v
    simp [WeightedGraph.ofSimpleGraph_weight_def, e.map_rel_iff]
  rw [PaperLib.SimpleGraph.isMaxCutExact_iff (H := H₁),
    PaperLib.SimpleGraph.isMaxCutExact_iff (H := H₂),
    WeightedGraph.isMaxCutExact_iff, WeightedGraph.isMaxCutExact_iff,
    WeightedGraph.maxCutSDPVal_eq_of_equiv e.toEquiv hw,
    WeightedGraph.maxCutWeight_eq_of_equiv e.toEquiv hw]

end PaperLib.SimpleGraph

namespace PaperLib.Matrix

open _root_.Matrix

section RankOneCut

variable {V : Type*} [Fintype V] [Nonempty V]

/-- **Rank-one cut matrix characterization**: on a nonempty finite vertex set, a matrix `X` is
Max-Cut feasible and of rank `1` if and only if `X = vecMulVec (cutSignVec S) (cutSignVec S)` for
some cut `S : Finset V`. -/
theorem isMaxCutFeasible_and_rank_eq_one_iff {X : Matrix V V ℝ} :
    IsMaxCutFeasible X ∧ X.rank = 1 ↔
      ∃ S : Finset V,
        X = vecMulVec (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S)
          (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S) := by
  classical
  constructor
  · rintro ⟨hX, hrk⟩
    have hdim : Module.finrank ℝ (LinearMap.range X.mulVecLin) = 1 := by
      simpa [rank] using hrk
    obtain ⟨w, hw0, hwspan⟩ := finrank_eq_one_iff'.mp hdim
    let wv : V → ℝ := w.1
    have hwv0 : wv ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    have hcol (j : V) : ∃ c : ℝ, c • wv = X.col j := by
      have hj : X.col j ∈ LinearMap.range X.mulVecLin :=
        ⟨Pi.single j (1 : ℝ), by simp⟩
      obtain ⟨c, hc⟩ := hwspan ⟨X.col j, hj⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose a ha using hcol
    have hXij (i j : V) : X i j = a j * wv i := by
      simpa [col, smul_eq_mul] using (congrFun (ha j) i).symm
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : V, wv j₀ ≠ 0 := Function.ne_iff.mp hwv0
    let c₀ : ℝ := a j₀
    have hinv : c₀ * wv j₀ = 1 := by
      have hdiag := hX.diag_apply j₀
      rwa [hXij j₀ j₀] at hdiag
    have hscale (j : V) : a j * wv j₀ = c₀ * wv j := by
      have hsym : X j j₀ = X j₀ j := hX.isSymm.apply j₀ j
      rw [hXij j j₀, hXij j₀ j] at hsym
      change a j * wv j₀ = a j₀ * wv j
      linarith
    have heq (i j : V) : X i j = (wv i / wv j₀) * (wv j / wv j₀) * (c₀ * wv j₀) := by
      have haj : a j = c₀ * wv j / wv j₀ := (eq_div_iff hj₀).mpr (hscale j)
      rw [hXij i j, haj]
      field_simp [hj₀]
    let x : V → ℝ := fun i ↦ wv i / wv j₀
    have hx_sq (i : V) : x i ^ 2 = 1 := by
      have hdiag := hX.diag_apply i
      rw [heq i i, hinv, mul_one] at hdiag
      simpa [x, sq] using hdiag
    have hX_eq : X = vecMulVec x x := by
      ext i j
      rw [vecMulVec_apply, heq i j, hinv, mul_one]
    let S : Finset V := Finset.univ.filter fun i ↦ x i = 1
    refine ⟨S, ?_⟩
    rw [hX_eq]
    have hxs : x = PaperLib.SimpleGraph.WeightedGraph.cutSignVec S := by
      ext i
      rcases sq_eq_one_iff.mp (hx_sq i) with hi | hi
      · simp [S, PaperLib.SimpleGraph.WeightedGraph.cutSignVec_apply, hi]
      · simp [S, PaperLib.SimpleGraph.WeightedGraph.cutSignVec_apply, hi]
    rw [hxs]
  · rintro ⟨S, rfl⟩
    refine ⟨isMaxCutFeasible_vecMulVec_cutSignVec S, ?_⟩
    have hrange : LinearMap.range
        (vecMulVec (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S)
          (PaperLib.SimpleGraph.WeightedGraph.cutSignVec S)).mulVecLin =
        Submodule.span ℝ {PaperLib.SimpleGraph.WeightedGraph.cutSignVec S} := by
      ext y
      simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨(PaperLib.SimpleGraph.WeightedGraph.cutSignVec S) ⬝ᵥ v, ?_⟩
        ext i
        simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · rintro ⟨c, rfl⟩
        obtain ⟨i₀⟩ := ‹Nonempty V›
        refine ⟨Pi.single i₀ (c * PaperLib.SimpleGraph.WeightedGraph.cutSignVec S i₀), ?_⟩
        ext i
        simp only [mulVec, dotProduct, vecMulVec_apply, Pi.single_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
        have hsq := PaperLib.SimpleGraph.WeightedGraph.cutSignVec_mul_self S i₀
        linear_combination (c * PaperLib.SimpleGraph.WeightedGraph.cutSignVec S i) * hsq
    have hne : PaperLib.SimpleGraph.WeightedGraph.cutSignVec S ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      intro h0
      have hsq := PaperLib.SimpleGraph.WeightedGraph.cutSignVec_sq S i₀
      rw [h0] at hsq
      norm_num at hsq
    rw [rank, hrange, finrank_span_singleton hne]

end RankOneCut

end PaperLib.Matrix

namespace PaperLib.SimpleGraph.WeightedGraph

open _root_.SimpleGraph
open PaperLib.Matrix

section ExactnessAndRankIdentity

variable {V : Type*} [Fintype V]

/-- **Rank-one exactness characterization**: on a nonempty finite vertex set, a weighted graph `G`
is Max-Cut SDP exact if and only if there exists a rank-`1` primal optimal matrix for `G`. -/
theorem isMaxCutExact_iff_exists_rank_one_optimal [Nonempty V] (G : WeightedGraph V) :
    G.IsMaxCutExact ↔ ∃ X : Matrix V V ℝ, G.IsMaxCutPrimalOptimal X ∧ X.rank = 1 := by
  rw [isMaxCutExact_iff]
  constructor
  · intro heq
    obtain ⟨S, hS⟩ := G.exists_cutWeight_eq_maxCutWeight
    refine ⟨Matrix.vecMulVec (cutSignVec S) (cutSignVec S), ?_, ?_⟩
    · rw [G.isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq]
      refine ⟨isMaxCutFeasible_vecMulVec_cutSignVec S, ?_⟩
      rw [G.maxCutPrimalObj_vecMulVec_cutSignVec, hS, heq]
    · exact (isMaxCutFeasible_and_rank_eq_one_iff.mpr ⟨S, rfl⟩).2
  · rintro ⟨X, hX, hrk⟩
    have hX_feas := (G.isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq.mp hX).1
    have hX_val := (G.isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq.mp hX).2
    obtain ⟨S, hXS⟩ := isMaxCutFeasible_and_rank_eq_one_iff.mp ⟨hX_feas, hrk⟩
    have hle : G.maxCutSDPVal ≤ G.maxCutWeight := by
      rw [← hX_val, hXS, G.maxCutPrimalObj_vecMulVec_cutSignVec]
      exact G.cutWeight_le_maxCutWeight S
    exact le_antisymm hle G.maxCutWeight_le_maxCutSDPVal

end ExactnessAndRankIdentity

end PaperLib.SimpleGraph.WeightedGraph

namespace PaperLib.Matrix

open _root_.Matrix

section RankIdentity

variable {V : Type*} [Fintype V]

/-- **Symmetric-orthogonality rank identity**: for any symmetric real matrices `X, S : Matrix V V ℝ`
satisfying `S * X = 0` (equivalently `X * S = 0`),
`X.rank + S.rank + finrank ℝ ↥(ker X.mulVecLin ⊓ ker S.mulVecLin) = Fintype.card V`. -/
theorem IsSymm.rank_add_rank_add_finrank_inf_ker_eq_card {X S : Matrix V V ℝ}
    (hX : X.IsSymm) (_hS : S.IsSymm) (hSX : S * X = 0) :
    X.rank + S.rank +
        Module.finrank ℝ ↥(LinearMap.ker X.mulVecLin ⊓ LinearMap.ker S.mulVecLin) =
      Fintype.card V := by
  classical
  let TX : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := X.toEuclideanLin
  let TS : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := S.toEuclideanLin
  have hTX_adj : LinearMap.adjoint TX = TX := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, (isHermitian_iff_isSymm.mpr hX).eq]
  have hrange_X : LinearMap.range TX ≤ LinearMap.ker TS := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← toLpLin_mul_same, hSX,
      map_zero, LinearMap.zero_apply]
  have hperp_le : (LinearMap.ker TX)ᗮ ≤ LinearMap.ker TS := by
    rwa [LinearMap.orthogonal_ker, hTX_adj]
  have hsup_perp : (LinearMap.ker TX ⊔ LinearMap.ker TS)ᗮ = ⊥ := by
    rw [← Submodule.inf_orthogonal, eq_bot_iff]
    intro v ⟨hvX, hvS⟩
    exact (LinearMap.ker TS).orthogonal_disjoint.le_bot ⟨hperp_le hvX, hvS⟩
  have hsup : LinearMap.ker TX ⊔ LinearMap.ker TS = ⊤ := by
    have := congrArg Submodule.orthogonal hsup_perp
    simpa [Submodule.orthogonal_orthogonal] using this
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker TX) (LinearMap.ker TS)
  rw [hsup, finrank_top, finrank_euclideanSpace] at hgrass
  have hnull_X := LinearMap.finrank_range_add_finrank_ker TX
  have hnull_S := LinearMap.finrank_range_add_finrank_ker TS
  rw [finrank_euclideanSpace] at hnull_X hnull_S
  have hrkX : X.rank = Module.finrank ℝ (LinearMap.range TX) :=
    rank_eq_finrank_range_toEuclideanLin X
  have hrkS : S.rank = Module.finrank ℝ (LinearMap.range TS) :=
    rank_eq_finrank_range_toEuclideanLin S
  let e : (V → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ V := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm
  have hkerX : LinearMap.ker TX = (LinearMap.ker X.mulVecLin).map e.toLinearMap := by
    ext v; simp only [LinearMap.mem_ker, Submodule.mem_map, e, LinearEquiv.coe_coe, TX]
    exact ⟨fun hv ↦ ⟨v.ofLp, congrArg WithLp.ofLp hv, rfl⟩,
      fun ⟨u, hu, hvu⟩ ↦ hvu ▸ congrArg (WithLp.toLp 2) hu⟩
  have hkerS : LinearMap.ker TS = (LinearMap.ker S.mulVecLin).map e.toLinearMap := by
    ext v; simp only [LinearMap.mem_ker, Submodule.mem_map, e, LinearEquiv.coe_coe, TS]
    exact ⟨fun hv ↦ ⟨v.ofLp, congrArg WithLp.ofLp hv, rfl⟩,
      fun ⟨u, hu, hvu⟩ ↦ hvu ▸ congrArg (WithLp.toLp 2) hu⟩
  have hker_inf :
      Module.finrank ℝ ↥(LinearMap.ker TX ⊓ LinearMap.ker TS) =
        Module.finrank ℝ ↥(LinearMap.ker X.mulVecLin ⊓ LinearMap.ker S.mulVecLin) := by
    rw [hkerX, hkerS, ← Submodule.map_inf _ e.injective, LinearEquiv.finrank_map_eq]
  rw [hker_inf] at hgrass
  omega

end RankIdentity

end PaperLib.Matrix

namespace PaperLib.SimpleGraph.WeightedGraph

open _root_.SimpleGraph
open PaperLib.Matrix

section PrimalDualRankIdentity

variable {V : Type*} [Fintype V]

/-- **Primal–dual Max-Cut SDP rank identity**: for any optimal primal `X` and dual `y`,
`X.rank + (G.maxCutDualSlack y).rank + finrank ↥(ker X.mulVecLin ⊓ ker S.mulVecLin) = card V`. -/
theorem IsMaxCutPrimalOptimal.rank_add_rank_dualSlack_add_finrank_inf_ker_eq_card
    (G : WeightedGraph V) {X : Matrix V V ℝ} (hX : G.IsMaxCutPrimalOptimal X)
    {y : V → ℝ} (hy : G.IsMaxCutDualOptimal y) :
    X.rank + (G.maxCutDualSlack y).rank +
        Module.finrank ℝ
          ↥(LinearMap.ker X.mulVecLin ⊓ LinearMap.ker (G.maxCutDualSlack y).mulVecLin) =
      Fintype.card V :=
  IsSymm.rank_add_rank_add_finrank_inf_ker_eq_card
    (G.isMaxCutPrimalOptimal_iff_maxCutPrimalObj_eq.mp hX).1.isSymm
    (G.isSymm_maxCutDualSlack y)
    (G.maxCutSDP_complementary_slackness hX hy).2

/-- Upper bound `X.rank + (G.maxCutDualSlack y).rank ≤ Fintype.card V` for any optimal
primal–dual pair `(X, y)`. -/
theorem IsMaxCutPrimalOptimal.rank_add_rank_dualSlack_le_card
    (G : WeightedGraph V) {X : Matrix V V ℝ} (hX : G.IsMaxCutPrimalOptimal X)
    {y : V → ℝ} (hy : G.IsMaxCutDualOptimal y) :
    X.rank + (G.maxCutDualSlack y).rank ≤ Fintype.card V := by
  have h := hX.rank_add_rank_dualSlack_add_finrank_inf_ker_eq_card G hy
  omega

end PrimalDualRankIdentity

end PaperLib.SimpleGraph.WeightedGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.Matrix

section Witnesses

/-- Exactness witness on `K₂`: `(⊤ : SimpleGraph (Fin 2))` has `maxCutSDPVal = 1 = maxCutWeight`
and is Max-Cut SDP exact. -/
theorem isMaxCutExact_top_fin_two : IsMaxCutExact (⊤ : SimpleGraph (Fin 2)) := by
  rw [isMaxCutExact_iff, WeightedGraph.isMaxCutExact_iff]
  let G := WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  let y : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hS : G.cutWeight ({0} : Finset (Fin 2)) = 1 := by
    rw [WeightedGraph.ofSimpleGraph_cutWeight]
    have hc : (⊤ : SimpleGraph (Fin 2)).cutEdgeCount ({0} : Finset (Fin 2)) {0}ᶜ = 1 := by decide
    rw [hc]; norm_num
  have hcut_ge : 1 ≤ G.maxCutWeight := hS ▸ G.cutWeight_le_maxCutWeight {0}
  have hy_feas : G.IsMaxCutDualFeasible y := by
    rw [WeightedGraph.isMaxCutDualFeasible_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_maxCutDualSlack y), fun x ↦ ?_⟩
    have hlap : x ⬝ᵥ (G.laplacian *ᵥ x) = (x 0 - x 1) ^ 2 := by
      rw [G.dotProduct_laplacian_mulVec_eq_dirichlet, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [G, WeightedGraph.ofSimpleGraph_weight_def]; ring
    rw [G.maxCutDualSlack_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, hlap]
    simp only [dotProduct, Matrix.mulVec_diagonal, y, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hy_obj : WeightedGraph.maxCutDualObj y = 1 := by
    simp [WeightedGraph.maxCutDualObj_def, y]
  linarith [G.maxCutWeight_le_maxCutSDPVal, hy_obj ▸ G.maxCutSDPVal_le_maxCutDualObj hy_feas]

/-- Non-exactness witness on `K₃`: `(⊤ : SimpleGraph (Fin 3))` has combinatorial max-cut `2`
while its Max-Cut SDP relaxation equals `9 / 4`. -/
theorem not_isMaxCutExact_top_fin_three : ¬ IsMaxCutExact (⊤ : SimpleGraph (Fin 3)) := by
  let G := WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  have hmaxcut : G.maxCutWeight = 2 := by
    apply le_antisymm
    · rw [G.maxCutWeight_le_iff]
      intro S
      rw [WeightedGraph.ofSimpleGraph_cutWeight]
      have hcard : S.card + Sᶜ.card = 3 := by simp [Fintype.card_fin]
      have hle : (⊤ : SimpleGraph (Fin 3)).cutEdgeCount S Sᶜ ≤ S.card * Sᶜ.card := by
        rw [SimpleGraph.cutEdgeCount_eq_sum_degreeIn_left]
        calc ∑ i ∈ S, (⊤ : SimpleGraph (Fin 3)).degreeIn Sᶜ i
          _ ≤ ∑ _ ∈ S, Sᶜ.card := Finset.sum_le_sum fun i _ ↦ by
              rw [SimpleGraph.degreeIn_def]
              exact Finset.card_le_card ((⊤ : SimpleGraph (Fin 3)).neighborFinsetIn_subset Sᶜ i)
          _ = S.card * Sᶜ.card := by simp
      have hprod : S.card * Sᶜ.card ≤ 2 := by
        rcases Nat.lt_or_ge S.card 2 with h1 | h2
        · have : Sᶜ.card ≤ 3 := le_trans (Nat.le_add_left _ _) hcard.le
          have : S.card ≤ 1 := Nat.lt_succ_iff.mp h1
          nlinarith
        · have hle2 : 2 + Sᶜ.card ≤ 3 := (Nat.add_le_add_right h2 _).trans hcard.le
          have : Sᶜ.card ≤ 1 := Nat.le_sub_of_add_le' hle2
          have : S.card ≤ 3 := le_trans (Nat.le_add_right _ _) hcard.le
          nlinarith
      exact_mod_cast hle.trans hprod
    · have hS : G.cutWeight ({0} : Finset (Fin 3)) = 2 := by
        rw [WeightedGraph.ofSimpleGraph_cutWeight]
        have hc : (⊤ : SimpleGraph (Fin 3)).cutEdgeCount ({0} : Finset (Fin 3)) {0}ᶜ = 2 := by
          decide
        rw [hc]; norm_num
      exact hS ▸ G.cutWeight_le_maxCutWeight {0}
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -(1 / 2)
  have hX_feas : IsMaxCutFeasible X := by
    rw [isMaxCutFeasible_iff]
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_, fun i ↦ by simp [X]⟩
    · ext i j; by_cases hij : i = j <;> simp [X, hij, eq_comm]
    · have hquad : star x ⬝ᵥ (X *ᵥ x) =
          (1 / 2 : ℝ) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, X, Matrix.of_apply]
        norm_num [eq_comm]; ring
      rw [hquad]; positivity
  have hX_obj : G.maxCutPrimalObj X = 9 / 4 := by
    rw [G.maxCutPrimalObj_eq_sum_one_sub hX_feas.isStandardized, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, G, WeightedGraph.ofSimpleGraph_weight_def, top_adj, ne_eq,
      not_true_eq_false, ↓reduceIte, X, Matrix.of_apply]
    norm_num
  let y : Fin 3 → ℝ := fun _ ↦ 3 / 4
  have hy_feas : G.IsMaxCutDualFeasible y := by
    rw [WeightedGraph.isMaxCutDualFeasible_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_maxCutDualSlack y), fun x ↦ ?_⟩
    have hlap : x ⬝ᵥ (G.laplacian *ᵥ x) =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
      rw [G.dotProduct_laplacian_mulVec_eq_dirichlet, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, G, WeightedGraph.ofSimpleGraph_weight_def, top_adj, ne_eq,
        not_true_eq_false, ↓reduceIte]
      norm_num; ring
    rw [G.maxCutDualSlack_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, hlap]
    simp only [dotProduct, Matrix.mulVec_diagonal, y, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + x 1 + x 2)]
  have hy_obj : WeightedGraph.maxCutDualObj y = 9 / 4 := by
    simp [WeightedGraph.maxCutDualObj_def, y]; norm_num
  have hsdp : G.maxCutSDPVal = 9 / 4 :=
    le_antisymm (hy_obj ▸ G.maxCutSDPVal_le_maxCutDualObj hy_feas)
      (hX_obj ▸ G.maxCutPrimalObj_le_maxCutSDPVal hX_feas)
  rw [isMaxCutExact_iff, WeightedGraph.isMaxCutExact_iff]
  change G.maxCutSDPVal ≠ G.maxCutWeight
  rw [hsdp, hmaxcut]; norm_num

end Witnesses

end PaperLib.SimpleGraph

