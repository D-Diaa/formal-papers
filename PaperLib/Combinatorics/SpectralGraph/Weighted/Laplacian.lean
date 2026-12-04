/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.Weighted.Basic
public import PaperLib.Combinatorics.SpectralGraph.WeightedLaplacianSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weighted Combinatorial and Normalized Laplacians, Spectrum, and Bipartiteness

This module develops the combinatorial and symmetric normalized Laplacians and spectral theory
for finite weighted graphs `Combinatorics.WeightedGraph V`:

1. **Combinatorial weighted Laplacian `combLaplacian`**: `L_G = D_G - W_G`, symmetry, positive
   semidefiniteness, exact Dirichlet quadratic-form identity
   `x ⬝ᵥ (L_G *ᵥ x) = (1 / 2) ∑ u, ∑ v, w(u, v) (x u - x v)^2`, equality with resistor-network
   Dirichlet energy, and exact kernel characterization as functions locally constant on connected
   components of `G.supportGraph` (`dim ker L_G = #components`).
2. **Symmetric normalized weighted Laplacian `normLaplacian`**: `ℒ_G = D_G^{-1/2} L_G D_G^{-1/2}`
   (agreeing with `I - D_G^{-1/2} W_G D_G^{-1/2}` whenever all weighted degrees are positive, and
   with `SimpleGraph.normLapMatrix` on unit-weight graphs), symmetry, congruence identities,
   Dirichlet quadratic form, `PosSemidef`, and dual signless identity establishing `ℒ_G ≤ 2 I`.
3. **Normalized spectrum & bipartiteness**: ascending eigenvalue enumeration
   `normLapEigenvalue : Fin (Fintype.card V) → ℝ` inside `[0, 2]`, kernel dimension equal to the
   number of connected components, `0 < λ₁ ↔ G.Connected`, and the exact bipartite characterization:
   `2 ∈ Set.range G.normLapEigenvalue` if and only if `G.supportGraph` has a nontrivial bipartite
   connected component.

## Main declarations

- `Combinatorics.WeightedGraph.combLaplacian`,
  `Combinatorics.WeightedGraph.combLaplacian_eq_outLaplacian`,
  `Combinatorics.WeightedGraph.posSemidef_combLaplacian`,
  `Combinatorics.WeightedGraph.dotProduct_combLaplacian_mulVec`,
  `Combinatorics.WeightedGraph.dotProduct_combLaplacian_mulVec_eq_dirichletEnergy`,
  `Combinatorics.WeightedGraph.combLaplacian_mulVec_eq_zero_iff_adj`,
  `Combinatorics.WeightedGraph.combLaplacian_mulVec_eq_zero_iff_reachable`,
  `Combinatorics.WeightedGraph.combLaplacian_mulVec_eq_zero_iff_exists_connectedComponent`,
  `Combinatorics.WeightedGraph.finrank_ker_toLin'_combLaplacian`.
- `Combinatorics.WeightedGraph.sqrtDegMatrix`, `Combinatorics.WeightedGraph.invSqrtDegMatrix`,
  `Combinatorics.WeightedGraph.normLaplacian`,
  `Combinatorics.WeightedGraph.normLaplacian_eq_one_sub`,
  `Combinatorics.WeightedGraph.sqrtDegMatrix_mul_normLaplacian_mul_sqrtDegMatrix`,
  `Combinatorics.WeightedGraph.posSemidef_normLaplacian`,
  `Combinatorics.WeightedGraph.dotProduct_normLaplacian_mulVec`,
  `Combinatorics.WeightedGraph.two_mul_dotProduct_sub_normLaplacian_mulVec`,
  `Combinatorics.WeightedGraph.posSemidef_two_smul_one_sub_normLaplacian`.
- `Combinatorics.WeightedGraph.normLapEigenvalue`,
  `Combinatorics.WeightedGraph.normLapEigenvalue_mem_Icc`,
  `Combinatorics.WeightedGraph.normLapEigenvalue_eq_of_orthonormalBasis`,
  `Combinatorics.WeightedGraph.mem_range_normLapEigenvalue_iff`,
  `Combinatorics.WeightedGraph.normLapEigenvalue_zero`,
  `Combinatorics.WeightedGraph.finrank_ker_toLin'_normLaplacian`,
  `Combinatorics.WeightedGraph.card_normLapEigenvalue_eq_zero`,
  `Combinatorics.WeightedGraph.normLapEigenvalue_one_pos_iff_connected`,
  `Combinatorics.WeightedGraph.two_mem_range_normLapEigenvalue_iff`,
  `Combinatorics.WeightedGraph.Connected.normLapEigenvalue_last_eq_two_iff_isBipartite`.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace Combinatorics

namespace WeightedGraph

private lemma supportDigraph_toSimpleGraphInclusive_eq {V : Type*} (G : WeightedGraph V) :
    G.weightMatrix.supportDigraph.toSimpleGraphInclusive = G.supportGraph := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Matrix.supportDigraph_adj,
    weightMatrix_apply, supportGraph_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [G.weight_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq; subst heq; linarith [G.weight_self u]

private lemma abs_eq_of_reachable_of_adj_neg {V : Type*} {G : SimpleGraph V} {f : V → ℝ}
    (hadj_neg : ∀ u v : V, G.Adj u v → f v = -f u) {u v : V} (hr : G.Reachable u v) :
    |f v| = |f u| := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih => rw [ih, hadj_neg a b hadj, abs_neg]

variable {V : Type*} [Fintype V]

/-! ### 1. Combinatorial Weighted Laplacian `L_G = D_G - W_G` -/

section CombLaplacian

/-- The combinatorial weighted Laplacian `L_G = D_G - W_G`, where `D_G = diag(d_G)` is the
weighted degree matrix and `W_G` is the symmetric weight matrix. -/
noncomputable def combLaplacian (G : WeightedGraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V
  Matrix.diagonal G.weightedDegree - G.weightMatrix

/-- Definitional formula for `WeightedGraph.combLaplacian`. -/
theorem combLaplacian_def [DecidableEq V] (G : WeightedGraph V) :
    G.combLaplacian = Matrix.diagonal G.weightedDegree - G.weightMatrix := by
  unfold combLaplacian; congr!

/-- `G.combLaplacian` coincides with `Matrix.outLaplacian` of `G.weightMatrix`. -/
theorem combLaplacian_eq_outLaplacian [DecidableEq V] (G : WeightedGraph V) :
    G.combLaplacian = G.weightMatrix.outLaplacian := by
  rw [combLaplacian_def, Matrix.outLaplacian_def]
  have hdeg : G.weightedDegree = G.weightMatrix.outWeight := by
    ext v
    rw [weightedDegree_def, Matrix.outWeight_def]
    simp [weightMatrix_apply]
  rw [hdeg]

/-- Entrywise formula for `G.combLaplacian`. -/
theorem combLaplacian_apply [DecidableEq V] (G : WeightedGraph V) (u v : V) :
    G.combLaplacian u v = (if u = v then G.weightedDegree u else 0) - G.weight u v := by
  rw [combLaplacian_def, Matrix.sub_apply, Matrix.diagonal_apply, weightMatrix_apply]

@[simp, grind =]
theorem combLaplacian_apply_self (G : WeightedGraph V) (v : V) :
    G.combLaplacian v v = G.weightedDegree v := by
  classical
  simp [combLaplacian_apply, G.weight_self]

/-- Off-diagonal entries of `G.combLaplacian` are `-w(u, v)`. -/
theorem combLaplacian_apply_of_ne (G : WeightedGraph V) {u v : V} (h : u ≠ v) :
    G.combLaplacian u v = -G.weight u v := by
  classical
  simp [combLaplacian_apply, h]

/-- `G.combLaplacian` is symmetric. -/
theorem isSymm_combLaplacian (G : WeightedGraph V) : G.combLaplacian.IsSymm := by
  classical
  rw [combLaplacian_eq_outLaplacian, Matrix.isSymm_outLaplacian_iff]
  exact G.isSymm_weightMatrix

/-- `G.combLaplacian` is Hermitian. -/
theorem isHermitian_combLaplacian (G : WeightedGraph V) : G.combLaplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_combLaplacian

/-- Matrix-vector action `(L_G x)_u = ∑ v, w(u, v) * (x u - x v)`. -/
theorem combLaplacian_mulVec_apply (G : WeightedGraph V) (x : V → ℝ) (u : V) :
    (G.combLaplacian *ᵥ x) u = ∑ v : V, G.weight u v * (x u - x v) := by
  classical
  rw [combLaplacian_eq_outLaplacian]
  simpa [weightMatrix_apply] using G.weightMatrix.outLaplacian_mulVec_apply x u

/-- Constant vectors lie in the kernel of `G.combLaplacian`. -/
theorem combLaplacian_mulVec_const (G : WeightedGraph V) (c : ℝ) :
    G.combLaplacian *ᵥ (fun _ ↦ c) = 0 := by
  ext u
  simp [combLaplacian_mulVec_apply]

/-- The all-ones vector lies in the kernel of `G.combLaplacian`. -/
theorem combLaplacian_mulVec_one (G : WeightedGraph V) :
    G.combLaplacian *ᵥ (1 : V → ℝ) = 0 :=
  G.combLaplacian_mulVec_const 1

/-- **Exact Dirichlet quadratic-form identity**:
`xᵀ L_G x = (1 / 2) ∑ u, ∑ v, w(u, v) (x u - x v)^2`. -/
theorem dotProduct_combLaplacian_mulVec (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.combLaplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
  classical
  have h2 := G.weightMatrix.two_mul_dotProduct_outLaplacian_mulVec_eq x
  have hbal : G.weightMatrix.IsWeightBalanced := G.isSymm_weightMatrix.isWeightBalanced
  have hzero : ∑ i : V, (G.weightMatrix.outWeight i - G.weightMatrix.inWeight i) * x i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hbal.outWeight_eq_inWeight i, sub_self, zero_mul]
  rw [← combLaplacian_eq_outLaplacian, hzero, _root_.add_zero] at h2
  simp_rw [weightMatrix_apply] at h2
  linarith

/-- The combinatorial Laplacian quadratic form coincides with the resistor-network Dirichlet
energy. -/
theorem dotProduct_combLaplacian_mulVec_eq_dirichletEnergy (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.combLaplacian *ᵥ x) = G.toResistorNetwork.dirichletEnergy x := by
  rw [dotProduct_combLaplacian_mulVec, G.toResistorNetwork.dirichletEnergy_eq_half_sum_sq]
  simp [toResistorNetwork_conductance]

/-- `G.combLaplacian` is positive semidefinite. -/
theorem posSemidef_combLaplacian (G : WeightedGraph V) : G.combLaplacian.PosSemidef := by
  classical
  rw [combLaplacian_eq_outLaplacian, ← Matrix.symOutLaplacian_eq_of_isSymm G.isSymm_weightMatrix]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced
    (fun i j ↦ by rw [weightMatrix_apply]; exact G.weight_nonneg i j)
    G.isSymm_weightMatrix.isWeightBalanced

/-- Scaling edge weights by `c ≥ 0` scales `combLaplacian` by `c`. -/
theorem combLaplacian_scale (c : ℝ) (hc : 0 ≤ c) (G : WeightedGraph V) :
    (G.scale c hc).combLaplacian = c • G.combLaplacian := by
  classical
  ext u v
  rw [combLaplacian_apply, Matrix.smul_apply, smul_eq_mul, combLaplacian_apply,
    G.weightedDegree_scale c hc, scale_weight]
  split_ifs <;> ring

/-- `combLaplacian` is additive in the weighted graph. -/
theorem combLaplacian_add (G₁ G₂ : WeightedGraph V) :
    (G₁.add G₂).combLaplacian = G₁.combLaplacian + G₂.combLaplacian := by
  classical
  ext u v
  rw [combLaplacian_apply, Matrix.add_apply, combLaplacian_apply, combLaplacian_apply,
    weightedDegree_add, add_weight]
  split_ifs <;> ring

/-- On a unit-weight simple graph, `combLaplacian` equals Mathlib's `SimpleGraph.lapMatrix ℝ`. -/
theorem combLaplacian_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).combLaplacian = H.lapMatrix ℝ := by
  ext u v
  rw [combLaplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, weightedDegree_ofSimpleGraph,
    ofSimpleGraph_weight_def]

/-- Kernel characterization (edges): `L_G x = 0` iff `x u = x v` across every support edge. -/
theorem combLaplacian_mulVec_eq_zero_iff_adj (G : WeightedGraph V) (x : V → ℝ) :
    G.combLaplacian *ᵥ x = 0 ↔ ∀ u v : V, G.supportGraph.Adj u v → x u = x v := by
  classical
  have hnn : G.weightMatrix.IsNonnegWeightMatrix :=
    Matrix.isNonnegWeightMatrix_iff.mpr fun i j ↦ by
      rw [weightMatrix_apply]; exact G.weight_nonneg i j
  rw [combLaplacian_eq_outLaplacian,
    Matrix.outLaplacian_mulVec_eq_zero_iff_adj hnn G.isSymm_weightMatrix,
    supportDigraph_toSimpleGraphInclusive_eq]

/-- Kernel characterization (reachability): `L_G x = 0` iff `x` is constant on connected pairs. -/
theorem combLaplacian_mulVec_eq_zero_iff_reachable (G : WeightedGraph V) (x : V → ℝ) :
    G.combLaplacian *ᵥ x = 0 ↔ ∀ u v : V, G.supportGraph.Reachable u v → x u = x v := by
  classical
  have hnn : G.weightMatrix.IsNonnegWeightMatrix :=
    Matrix.isNonnegWeightMatrix_iff.mpr fun i j ↦ by
      rw [weightMatrix_apply]; exact G.weight_nonneg i j
  rw [combLaplacian_eq_outLaplacian,
    Matrix.outLaplacian_mulVec_eq_zero_iff_reachable hnn G.isSymm_weightMatrix,
    supportDigraph_toSimpleGraphInclusive_eq]

/-- Kernel characterization (connected components): `L_G x = 0` iff `x` factors through
`G.supportGraph.ConnectedComponent`. -/
theorem combLaplacian_mulVec_eq_zero_iff_exists_connectedComponent (G : WeightedGraph V)
    (x : V → ℝ) :
    G.combLaplacian *ᵥ x = 0 ↔
      ∃ c : G.supportGraph.ConnectedComponent → ℝ,
        ∀ v : V, x v = c (G.supportGraph.connectedComponentMk v) := by
  rw [combLaplacian_mulVec_eq_zero_iff_reachable]
  constructor
  · intro h
    refine ⟨Quot.lift x fun u v huv ↦ h u v huv, fun v ↦ rfl⟩
  · rintro ⟨c, hc⟩ u v hr
    rw [hc u, hc v, SimpleGraph.ConnectedComponent.eq.mpr hr]

/-- The dimension of `ker L_G` equals the number of connected components of `G.supportGraph`. -/
theorem finrank_ker_toLin'_combLaplacian [DecidableEq V] (G : WeightedGraph V)
    [Fintype G.supportGraph.ConnectedComponent] :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' G.combLaplacian)) =
      Fintype.card G.supportGraph.ConnectedComponent := by
  classical
  have hnn : G.weightMatrix.IsNonnegWeightMatrix :=
    Matrix.isNonnegWeightMatrix_iff.mpr fun i j ↦ by
      rw [weightMatrix_apply]; exact G.weight_nonneg i j
  rw [combLaplacian_eq_outLaplacian,
    Matrix.finrank_ker_toLin'_outLaplacian_eq_card_connectedComponent hnn G.isSymm_weightMatrix]
  have heq := supportDigraph_toSimpleGraphInclusive_eq G
  have hcard : Nat.card G.weightMatrix.supportDigraph.toSimpleGraphInclusive.ConnectedComponent =
      Nat.card G.supportGraph.ConnectedComponent := by rw [heq]
  convert (@Nat.card_eq_fintype_card _ _).symm.trans (hcard.trans Nat.card_eq_fintype_card)

end CombLaplacian

/-! ### 2. Symmetric Normalized Weighted Laplacian `ℒ_G` -/

section NormLaplacian

/-- Diagonal square-root weighted degree matrix `D_G^{1/2} = diag(√d_G(v))`. -/
noncomputable def sqrtDegMatrix (G : WeightedGraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V
  Matrix.diagonal fun v ↦ Real.sqrt (G.weightedDegree v)

/-- Definitional formula for `WeightedGraph.sqrtDegMatrix`. -/
theorem sqrtDegMatrix_def [DecidableEq V] (G : WeightedGraph V) :
    G.sqrtDegMatrix = Matrix.diagonal fun v ↦ Real.sqrt (G.weightedDegree v) := by
  unfold sqrtDegMatrix; congr!

@[simp, grind =]
theorem sqrtDegMatrix_apply_self (G : WeightedGraph V) (v : V) :
    G.sqrtDegMatrix v v = Real.sqrt (G.weightedDegree v) := by
  classical rw [sqrtDegMatrix_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `G.sqrtDegMatrix` vanish. -/
theorem sqrtDegMatrix_apply_of_ne (G : WeightedGraph V) {u v : V} (h : u ≠ v) :
    G.sqrtDegMatrix u v = 0 := by
  classical rw [sqrtDegMatrix_def, Matrix.diagonal_apply_ne _ h]

/-- Matrix-vector action of `G.sqrtDegMatrix`. -/
theorem sqrtDegMatrix_mulVec_apply (G : WeightedGraph V) (x : V → ℝ) (v : V) :
    (G.sqrtDegMatrix *ᵥ x) v = Real.sqrt (G.weightedDegree v) * x v := by
  classical rw [sqrtDegMatrix_def, Matrix.mulVec_diagonal]

/-- `G.sqrtDegMatrix` is symmetric. -/
theorem isSymm_sqrtDegMatrix (G : WeightedGraph V) : G.sqrtDegMatrix.IsSymm := by
  classical rw [sqrtDegMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Diagonal Moore–Penrose inverse square-root degree matrix `D_G^{-1/2} = diag((√d_G(v))⁻¹)`. -/
noncomputable def invSqrtDegMatrix (G : WeightedGraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V
  Matrix.diagonal fun v ↦ (Real.sqrt (G.weightedDegree v))⁻¹

/-- Definitional formula for `WeightedGraph.invSqrtDegMatrix`. -/
theorem invSqrtDegMatrix_def [DecidableEq V] (G : WeightedGraph V) :
    G.invSqrtDegMatrix = Matrix.diagonal fun v ↦ (Real.sqrt (G.weightedDegree v))⁻¹ := by
  unfold invSqrtDegMatrix; congr!

@[simp, grind =]
theorem invSqrtDegMatrix_apply_self (G : WeightedGraph V) (v : V) :
    G.invSqrtDegMatrix v v = (Real.sqrt (G.weightedDegree v))⁻¹ := by
  classical rw [invSqrtDegMatrix_def, Matrix.diagonal_apply_eq]

/-- Off-diagonal entries of `G.invSqrtDegMatrix` vanish. -/
theorem invSqrtDegMatrix_apply_of_ne (G : WeightedGraph V) {u v : V} (h : u ≠ v) :
    G.invSqrtDegMatrix u v = 0 := by
  classical rw [invSqrtDegMatrix_def, Matrix.diagonal_apply_ne _ h]

/-- Matrix-vector action of `G.invSqrtDegMatrix`. -/
theorem invSqrtDegMatrix_mulVec_apply (G : WeightedGraph V) (x : V → ℝ) (v : V) :
    (G.invSqrtDegMatrix *ᵥ x) v = (Real.sqrt (G.weightedDegree v))⁻¹ * x v := by
  classical rw [invSqrtDegMatrix_def, Matrix.mulVec_diagonal]

/-- `G.invSqrtDegMatrix` is symmetric. -/
theorem isSymm_invSqrtDegMatrix (G : WeightedGraph V) : G.invSqrtDegMatrix.IsSymm := by
  classical rw [invSqrtDegMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Product `D_G^{1/2} D_G^{-1/2}` is the orthogonal projection onto non-isolated vertices. -/
theorem sqrtDegMatrix_mul_invSqrtDegMatrix [DecidableEq V] (G : WeightedGraph V) :
    G.sqrtDegMatrix * G.invSqrtDegMatrix =
      Matrix.diagonal fun v ↦ if G.weightedDegree v = 0 then (0 : ℝ) else 1 := by
  rw [sqrtDegMatrix_def, invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext v
  by_cases hv : G.weightedDegree v = 0
  · simp [hv]
  · have hpos : 0 < Real.sqrt (G.weightedDegree v) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weightedDegree_nonneg v) (Ne.symm hv))
    simp [hv, mul_inv_cancel₀ hpos.ne']

/-- The symmetric normalized weighted Laplacian `ℒ_G = D_G^{-1/2} L_G D_G^{-1/2}` (using Chung's
Moore–Penrose convention `0` at isolated vertices, and equalling `I - D_G^{-1/2} W_G D_G^{-1/2}`
whenever every vertex has positive weighted degree). -/
noncomputable def normLaplacian (G : WeightedGraph V) : Matrix V V ℝ :=
  G.invSqrtDegMatrix * G.combLaplacian * G.invSqrtDegMatrix

/-- Definitional expansion of `WeightedGraph.normLaplacian`. -/
theorem normLaplacian_def (G : WeightedGraph V) :
    G.normLaplacian = G.invSqrtDegMatrix * G.combLaplacian * G.invSqrtDegMatrix := by
  rfl

/-- Diagonal entries of `G.normLaplacian`: `1` at non-isolated vertices, `0` at isolated ones. -/
theorem normLaplacian_apply_self (G : WeightedGraph V) (v : V) :
    G.normLaplacian v v = if G.weightedDegree v = 0 then 0 else 1 := by
  classical
  rw [normLaplacian_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    combLaplacian_apply_self]
  by_cases hv : G.weightedDegree v = 0
  · simp [hv]
  · have hpos : 0 < G.weightedDegree v := lt_of_le_of_ne (G.weightedDegree_nonneg v) (Ne.symm hv)
    have hs : Real.sqrt (G.weightedDegree v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [hv, ↓reduceIte]
    have hsq : Real.sqrt (G.weightedDegree v) ^ 2 = G.weightedDegree v := Real.sq_sqrt hpos.le
    field_simp [hs]
    linarith

/-- Off-diagonal entries of `G.normLaplacian`: `-w(u, v) / √(d_G(u) d_G(v))`. -/
theorem normLaplacian_apply_of_ne (G : WeightedGraph V) {u v : V} (h : u ≠ v) :
    G.normLaplacian u v =
      -(G.weight u v / Real.sqrt (G.weightedDegree u * G.weightedDegree v)) := by
  classical
  rw [normLaplacian_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    combLaplacian_apply_of_ne G h, Real.sqrt_mul (G.weightedDegree_nonneg u)]
  ring

/-- Whenever every vertex has positive weighted degree,
`ℒ_G = I - D_G^{-1/2} W_G D_G^{-1/2}`. -/
theorem normLaplacian_eq_one_sub [DecidableEq V] (G : WeightedGraph V)
    (hdeg : ∀ v : V, 0 < G.weightedDegree v) :
    G.normLaplacian = 1 - G.invSqrtDegMatrix * G.weightMatrix * G.invSqrtDegMatrix := by
  ext u v
  rw [Matrix.sub_apply, Matrix.one_apply, invSqrtDegMatrix_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, weightMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp [normLaplacian_apply_self, (hdeg u).ne', G.weight_self]
  · rw [normLaplacian_apply_of_ne G huv, Real.sqrt_mul (G.weightedDegree_nonneg u)]
    simp only [huv, ↓reduceIte]
    ring

/-- Unconditional inverse congruence: `D_G^{1/2} ℒ_G D_G^{1/2} = L_G`. -/
theorem sqrtDegMatrix_mul_normLaplacian_mul_sqrtDegMatrix (G : WeightedGraph V) :
    G.sqrtDegMatrix * G.normLaplacian * G.sqrtDegMatrix = G.combLaplacian := by
  classical
  ext u v
  rw [sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    rw [normLaplacian_apply_self, combLaplacian_apply_self]
    by_cases hv : G.weightedDegree u = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, mul_one]
      exact Real.mul_self_sqrt (G.weightedDegree_nonneg u)
  · rw [normLaplacian_apply_of_ne G huv, combLaplacian_apply_of_ne G huv,
      Real.sqrt_mul (G.weightedDegree_nonneg u)]
    by_cases hu : G.weightedDegree u = 0
    · have hw := G.weight_eq_zero_of_weightedDegree_eq_zero hu v
      simp [hu, hw]
    · by_cases hv : G.weightedDegree v = 0
      · have hw : G.weight u v = 0 := by
          rw [G.weight_symm]; exact G.weight_eq_zero_of_weightedDegree_eq_zero hv u
        simp [hv, hw]
      · have hsu : Real.sqrt (G.weightedDegree u) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weightedDegree_nonneg u) (Ne.symm hu))).ne'
        have hsv : Real.sqrt (G.weightedDegree v) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weightedDegree_nonneg v) (Ne.symm hv))).ne'
        field_simp [hsu, hsv]

/-- `G.normLaplacian` is symmetric. -/
theorem isSymm_normLaplacian (G : WeightedGraph V) : G.normLaplacian.IsSymm := by
  ext u v
  by_cases huv : u = v
  · subst huv; rfl
  · rw [Matrix.transpose_apply, normLaplacian_apply_of_ne G huv,
      normLaplacian_apply_of_ne G (Ne.symm huv), G.weight_symm v u, mul_comm]

/-- `G.normLaplacian` is Hermitian. -/
theorem isHermitian_normLaplacian (G : WeightedGraph V) : G.normLaplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_normLaplacian

/-- Strictly positive weight scaling leaves `G.normLaplacian` invariant. -/
theorem normLaplacian_scale (G : WeightedGraph V) {c : ℝ} (hc : 0 < c) :
    (G.scale c hc.le).normLaplacian = G.normLaplacian := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [normLaplacian_apply_self, normLaplacian_apply_self, G.weightedDegree_scale c hc.le]
    simp [hc.ne']
  · rw [normLaplacian_apply_of_ne _ huv, normLaplacian_apply_of_ne _ huv, scale_weight,
      G.weightedDegree_scale c hc.le, G.weightedDegree_scale c hc.le]
    have hmul : c * G.weightedDegree u * (c * G.weightedDegree v) =
        c ^ 2 * (G.weightedDegree u * G.weightedDegree v) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_div_mul_left _ _ hc.ne']

/-- On a unit-weight simple graph, `normLaplacian` equals `SimpleGraph.normLapMatrix`. -/
theorem normLaplacian_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).normLaplacian = H.normLapMatrix := by
  rw [normLaplacian_def, H.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul,
    combLaplacian_ofSimpleGraph]
  have hinv : (ofSimpleGraph H).invSqrtDegMatrix = H.invSqrtDegMatrix := by
    rw [invSqrtDegMatrix_def, H.invSqrtDegMatrix_def]
    congr 1; ext v; rw [weightedDegree_ofSimpleGraph]
  rw [hinv]

/-- The degree square-root vector `v ↦ √d_G(v)` lies in the kernel of `G.normLaplacian`. -/
theorem normLaplacian_mulVec_sqrtDeg (G : WeightedGraph V) :
    G.normLaplacian *ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) = 0 := by
  classical
  let c : V → ℝ := fun v ↦ if G.weightedDegree v = 0 then 0 else 1
  have hinv : G.invSqrtDegMatrix *ᵥ (fun v ↦ Real.sqrt (G.weightedDegree v)) = c := by
    ext v
    rw [invSqrtDegMatrix_mulVec_apply]
    by_cases hv : G.weightedDegree v = 0
    · simp [c, hv]
    · have hpos : 0 < Real.sqrt (G.weightedDegree v) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weightedDegree_nonneg v) (Ne.symm hv))
      simp [c, hv, inv_mul_cancel₀ hpos.ne']
  have hLc : G.combLaplacian *ᵥ c = 0 := by
    ext u
    rw [combLaplacian_mulVec_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hw : G.weight u v = 0
    · simp [hw]
    · have hpos : 0 < G.weight u v := G.weight_pos_iff_ne_zero.mpr hw
      have hdu : 0 < G.weightedDegree u :=
        (G.weightedDegree_pos_iff u).mpr ⟨v, (G.supportGraph_adj u v).mpr hpos⟩
      have hdv : 0 < G.weightedDegree v :=
        (G.weightedDegree_pos_iff v).mpr ⟨u, (G.supportGraph_adj v u).mpr (by rwa [G.weight_symm])⟩
      simp [c, hdu.ne', hdv.ne']
  rw [normLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv,
    hLc, Matrix.mulVec_zero]

/-- Change-of-variables quadratic-form identity:
`(D_G^{1/2} x)ᵀ ℒ_G (D_G^{1/2} x) = xᵀ L_G x`. -/
theorem dotProduct_normLaplacian_mulVec_sqrtDeg (G : WeightedGraph V) (x : V → ℝ) :
    (G.sqrtDegMatrix *ᵥ x) ⬝ᵥ (G.normLaplacian *ᵥ (G.sqrtDegMatrix *ᵥ x)) =
      x ⬝ᵥ (G.combLaplacian *ᵥ x) := by
  calc (G.sqrtDegMatrix *ᵥ x) ⬝ᵥ (G.normLaplacian *ᵥ (G.sqrtDegMatrix *ᵥ x))
      = (x ᵥ* G.sqrtDegMatrixᵀ) ⬝ᵥ (G.normLaplacian *ᵥ (G.sqrtDegMatrix *ᵥ x)) := by
          rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (G.sqrtDegMatrix *ᵥ (G.normLaplacian *ᵥ (G.sqrtDegMatrix *ᵥ x))) := by
          rw [G.isSymm_sqrtDegMatrix.eq, ← Matrix.dotProduct_mulVec]
    _ = x ⬝ᵥ ((G.sqrtDegMatrix * G.normLaplacian * G.sqrtDegMatrix) *ᵥ x) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ (G.combLaplacian *ᵥ x) := by
          rw [sqrtDegMatrix_mul_normLaplacian_mul_sqrtDegMatrix]

/-- **Exact normalized Dirichlet quadratic-form identity**:
`yᵀ ℒ_G y = (1 / 2) ∑ u, ∑ v, w(u, v) (y u / √d_G(u) - y v / √d_G(v))^2`. -/
theorem dotProduct_normLaplacian_mulVec (G : WeightedGraph V) (y : V → ℝ) :
    y ⬝ᵥ (G.normLaplacian *ᵥ y) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        G.weight u v *
          (y u / Real.sqrt (G.weightedDegree u) - y v / Real.sqrt (G.weightedDegree v)) ^ 2 := by
  have hT : y ᵥ* G.invSqrtDegMatrix = G.invSqrtDegMatrix *ᵥ y := by
    calc y ᵥ* G.invSqrtDegMatrix
        = y ᵥ* G.invSqrtDegMatrixᵀ := by rw [G.isSymm_invSqrtDegMatrix.eq]
      _ = G.invSqrtDegMatrix *ᵥ y := Matrix.vecMul_transpose _ _
  have h1 : y ⬝ᵥ (G.normLaplacian *ᵥ y) =
      (G.invSqrtDegMatrix *ᵥ y) ⬝ᵥ (G.combLaplacian *ᵥ (G.invSqrtDegMatrix *ᵥ y)) := by
    calc y ⬝ᵥ (G.normLaplacian *ᵥ y)
        = y ⬝ᵥ (G.invSqrtDegMatrix *ᵥ (G.combLaplacian *ᵥ (G.invSqrtDegMatrix *ᵥ y))) := by
            rw [normLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (y ᵥ* G.invSqrtDegMatrix) ⬝ᵥ (G.combLaplacian *ᵥ (G.invSqrtDegMatrix *ᵥ y)) := by
            rw [Matrix.dotProduct_mulVec]
      _ = (G.invSqrtDegMatrix *ᵥ y) ⬝ᵥ (G.combLaplacian *ᵥ (G.invSqrtDegMatrix *ᵥ y)) := by
            rw [hT]
  rw [h1, dotProduct_combLaplacian_mulVec]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [invSqrtDegMatrix_mulVec_apply, invSqrtDegMatrix_mulVec_apply]
  ring

/-- `G.normLaplacian` is positive semidefinite. -/
theorem posSemidef_normLaplacian (G : WeightedGraph V) : G.normLaplacian.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨G.isHermitian_normLaplacian, fun y ↦ ?_⟩
  rw [star_trivial, dotProduct_normLaplacian_mulVec]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (G.weight_nonneg u v) (sq_nonneg _))

/-- Kernel characterization for `G.normLaplacian` via quadratic form. -/
theorem dotProduct_normLaplacian_mulVec_eq_zero_iff (G : WeightedGraph V) (y : V → ℝ) :
    y ⬝ᵥ (G.normLaplacian *ᵥ y) = 0 ↔
      ∀ u v : V, G.supportGraph.Adj u v →
        y u / Real.sqrt (G.weightedDegree u) = y v / Real.sqrt (G.weightedDegree v) := by
  rw [dotProduct_normLaplacian_mulVec, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (G.weight_nonneg u v) (sq_nonneg _)]
  constructor
  · intro h u v huv
    have hrow := h u (Finset.mem_univ u)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      mul_nonneg (G.weight_nonneg u w) (sq_nonneg _)).mp hrow v (Finset.mem_univ v)
    have hw_ne : G.weight u v ≠ 0 := ((G.supportGraph_adj u v).mp huv).ne'
    have hsq : (y u / Real.sqrt (G.weightedDegree u) -
        y v / Real.sqrt (G.weightedDegree v)) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hw_ne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h u _
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : G.supportGraph.Adj u v
    · rw [h u v huv, sub_self, zero_pow two_ne_zero, mul_zero]
    · rw [G.weight_eq_zero_of_not_adj huv, zero_mul]

/-- Kernel characterization for `G.normLaplacian` via matrix-vector product. -/
theorem normLaplacian_mulVec_eq_zero_iff (G : WeightedGraph V) (y : V → ℝ) :
    G.normLaplacian *ᵥ y = 0 ↔
      ∀ u v : V, G.supportGraph.Adj u v →
        y u / Real.sqrt (G.weightedDegree u) = y v / Real.sqrt (G.weightedDegree v) := by
  classical
  rw [← G.dotProduct_normLaplacian_mulVec_eq_zero_iff y]
  have hpsd := G.posSemidef_normLaplacian
  simpa only [star_trivial, Matrix.toLinearMap₂'_apply'] using
    (hpsd.toLinearMap₂'_zero_iff (x := y)).symm

/-- **Dual (signless) normalized quadratic-form identity**:
`2 yᵀ y - yᵀ ℒ_G y = 2 ∑_{d_v = 0} y_v^2 + (1/2) ∑_{u, v} w(u, v) (y_u/√d_u + y_v/√d_v)^2`. -/
theorem two_mul_dotProduct_sub_normLaplacian_mulVec (G : WeightedGraph V) (y : V → ℝ) :
    2 * (y ⬝ᵥ y) - y ⬝ᵥ (G.normLaplacian *ᵥ y) =
      2 * (∑ v : V, if G.weightedDegree v = 0 then (y v) ^ 2 else 0) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          G.weight u v *
            (y u / Real.sqrt (G.weightedDegree u) + y v / Real.sqrt (G.weightedDegree v)) ^ 2 := by
  have hsum_sq :
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          G.weight u v *
            (y u / Real.sqrt (G.weightedDegree u) - y v / Real.sqrt (G.weightedDegree v)) ^ 2 +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          G.weight u v *
            (y u / Real.sqrt (G.weightedDegree u) + y v / Real.sqrt (G.weightedDegree v)) ^ 2 =
        2 * ∑ v : V, if G.weightedDegree v = 0 then (0 : ℝ) else (y v) ^ 2 := by
    have hcombine :
        (∑ u : V, ∑ v : V, G.weight u v *
            (y u / Real.sqrt (G.weightedDegree u) - y v / Real.sqrt (G.weightedDegree v)) ^ 2) +
          (∑ u : V, ∑ v : V, G.weight u v *
            (y u / Real.sqrt (G.weightedDegree u) + y v / Real.sqrt (G.weightedDegree v)) ^ 2) =
          2 * (∑ u : V, ∑ v : V, G.weight u v * (y u / Real.sqrt (G.weightedDegree u)) ^ 2) +
            2 * (∑ u : V, ∑ v : V, G.weight u v * (y v / Real.sqrt (G.weightedDegree v)) ^ 2) := by
      have hL :
          (∑ u : V, ∑ v : V, G.weight u v *
              (y u / Real.sqrt (G.weightedDegree u) - y v / Real.sqrt (G.weightedDegree v)) ^ 2) +
            (∑ u : V, ∑ v : V, G.weight u v *
              (y u / Real.sqrt (G.weightedDegree u) + y v / Real.sqrt (G.weightedDegree v)) ^ 2) =
            ∑ u : V, ∑ v : V,
              (G.weight u v *
                (y u / Real.sqrt (G.weightedDegree u) - y v / Real.sqrt (G.weightedDegree v)) ^ 2 +
              G.weight u v *
                (y u / Real.sqrt (G.weightedDegree u) +
                  y v / Real.sqrt (G.weightedDegree v)) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_distrib).symm
      have hR :
          2 * (∑ u : V, ∑ v : V, G.weight u v * (y u / Real.sqrt (G.weightedDegree u)) ^ 2) +
            2 * (∑ u : V, ∑ v : V, G.weight u v * (y v / Real.sqrt (G.weightedDegree v)) ^ 2) =
            ∑ u : V, ∑ v : V,
              (2 * (G.weight u v * (y u / Real.sqrt (G.weightedDegree u)) ^ 2) +
                2 * (G.weight u v * (y v / Real.sqrt (G.weightedDegree v)) ^ 2)) := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_distrib).symm
      rw [hL, hR]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hsym : (∑ u : V, ∑ v : V, G.weight u v * (y v / Real.sqrt (G.weightedDegree v)) ^ 2) =
        ∑ u : V, ∑ v : V, G.weight u v * (y u / Real.sqrt (G.weightedDegree u)) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [G.weight_symm]
    have hdiag : (∑ u : V, ∑ v : V, G.weight u v * (y u / Real.sqrt (G.weightedDegree u)) ^ 2) =
        ∑ u : V, if G.weightedDegree u = 0 then (0 : ℝ) else (y u) ^ 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_mul, ← G.weightedDegree_def]
      by_cases hu : G.weightedDegree u = 0
      · simp [hu]
      · have hpos : 0 < G.weightedDegree u :=
          lt_of_le_of_ne (G.weightedDegree_nonneg u) (Ne.symm hu)
        simp only [hu, ↓reduceIte]
        rw [div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']
    linarith [hcombine, hsym, hdiag]
  have hpart : y ⬝ᵥ y = (∑ v : V, if G.weightedDegree v = 0 then (y v) ^ 2 else 0) +
      ∑ v : V, if G.weightedDegree v = 0 then (0 : ℝ) else (y v) ^ 2 := by
    rw [dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : G.weightedDegree v = 0 <;> simp [hv, sq]
  rw [dotProduct_normLaplacian_mulVec]
  linarith [hsum_sq, hpart]

/-- Universal Rayleigh upper bound: `yᵀ ℒ_G y ≤ 2 yᵀ y`. -/
theorem dotProduct_normLaplacian_mulVec_le_two_mul (G : WeightedGraph V) (y : V → ℝ) :
    y ⬝ᵥ (G.normLaplacian *ᵥ y) ≤ 2 * (y ⬝ᵥ y) := by
  have hnonneg : 0 ≤ 2 * (∑ v : V, if G.weightedDegree v = 0 then (y v) ^ 2 else 0) +
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        G.weight u v *
          (y u / Real.sqrt (G.weightedDegree u) + y v / Real.sqrt (G.weightedDegree v)) ^ 2 :=
    add_nonneg
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (G.weight_nonneg u v) (sq_nonneg _)))
  linarith [G.two_mul_dotProduct_sub_normLaplacian_mulVec y, hnonneg]

/-- `2 I - ℒ_G` is positive semidefinite. -/
theorem posSemidef_two_smul_one_sub_normLaplacian [DecidableEq V] (G : WeightedGraph V) :
    ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLaplacian).PosSemidef := by
  have hH : ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLaplacian).IsHermitian :=
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all (2 : ℝ))).sub G.isHermitian_normLaplacian
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun y ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  linarith [G.dotProduct_normLaplacian_mulVec_le_two_mul y]

end NormLaplacian

/-! ### 3. Normalized Spectrum in `[0, 2]`, Kernel Multiplicity, and Bipartiteness -/

section SpectrumAndBipartite

/-- Ascending eigenvalues `0 ≤ λ_0 ≤ λ_1 ≤ … ≤ λ_{|V|-1} ≤ 2` of `G.normLaplacian`. -/
noncomputable def normLapEigenvalue (G : WeightedGraph V) : Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  fun i ↦ G.isHermitian_normLaplacian.eigenvalues₀ i.rev

/-- Definitional formula for `WeightedGraph.normLapEigenvalue`. -/
theorem normLapEigenvalue_def [DecidableEq V] (G : WeightedGraph V) :
    G.normLapEigenvalue = fun i ↦ G.isHermitian_normLaplacian.eigenvalues₀ i.rev := by
  unfold normLapEigenvalue; congr!

@[simp, grind =]
theorem normLapEigenvalue_apply [DecidableEq V] (G : WeightedGraph V) (i : Fin (Fintype.card V)) :
    G.normLapEigenvalue i = G.isHermitian_normLaplacian.eigenvalues₀ i.rev :=
  congr_fun (normLapEigenvalue_def G) i

/-- `G.normLapEigenvalue` is monotone nondecreasing. -/
theorem normLapEigenvalue_mono (G : WeightedGraph V) : Monotone G.normLapEigenvalue := by
  classical
  intro i j hij
  rw [normLapEigenvalue_apply, normLapEigenvalue_apply]
  exact G.isHermitian_normLaplacian.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every normalized Laplacian eigenvalue is nonnegative. -/
theorem normLapEigenvalue_nonneg (G : WeightedGraph V) (i : Fin (Fintype.card V)) :
    0 ≤ G.normLapEigenvalue i := by
  classical
  rw [normLapEigenvalue_apply]
  exact G.posSemidef_normLaplacian.eigenvalues₀_nonneg i.rev

/-- Every normalized Laplacian eigenvalue is at most `2`. -/
theorem normLapEigenvalue_le_two (G : WeightedGraph V) (i : Fin (Fintype.card V)) :
    G.normLapEigenvalue i ≤ 2 := by
  classical
  rw [normLapEigenvalue_apply]
  let hA := G.isHermitian_normLaplacian
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let v := e i.rev
  let y : V → ℝ := ⇑(hA.eigenvectorBasis v)
  have hnorm : y ⬝ᵥ y = 1 := by
    have hn := hA.eigenvectorBasis.orthonormal.1 v
    rw [EuclideanSpace.norm_eq] at hn
    have hsq : ∑ x : V, ‖(hA.eigenvectorBasis v) x‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hn
      rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)] at this
      simpa using this
    simpa [y, dotProduct, sq] using hsq
  have heig : G.normLaplacian *ᵥ y = hA.eigenvalues₀ i.rev • y := by
    have := hA.mulVec_eigenvectorBasis v
    rwa [hA.eigenvalues_apply_equivOfCardEq i.rev] at this
  have hquad : y ⬝ᵥ (G.normLaplacian *ᵥ y) = hA.eigenvalues₀ i.rev := by
    rw [heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one]
  linarith [G.dotProduct_normLaplacian_mulVec_le_two_mul y, hquad, hnorm]

/-- Every normalized Laplacian eigenvalue lies in the closed interval `[0, 2]`. -/
theorem normLapEigenvalue_mem_Icc (G : WeightedGraph V) (i : Fin (Fintype.card V)) :
    G.normLapEigenvalue i ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨G.normLapEigenvalue_nonneg i, G.normLapEigenvalue_le_two i⟩

/-- Orthonormal-basis uniqueness for the ascending normalized Laplacian spectrum. -/
theorem normLapEigenvalue_eq_of_orthonormalBasis (G : WeightedGraph V)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Monotone lam)
    (hBeig : ∀ k, G.normLaplacian *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    G.normLapEigenvalue = lam := by
  classical
  let B' := B.reindex Fin.revPerm
  let μ : Fin (Fintype.card V) → ℝ := fun k ↦ lam k.rev
  have hμ : Antitone μ := fun i j hij ↦ hlam (Fin.rev_le_rev.mpr hij)
  have hS : (Matrix.toEuclideanLin G.normLaplacian).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLaplacian
  have hw : ∀ k, Matrix.toEuclideanLin G.normLaplacian (B' k) = μ k • B' k := fun k ↦ by
    ext v
    have hk := congr_fun (hBeig k.rev) v
    simpa [B', μ, Matrix.toLpLin_apply] using hk
  have heig0 : G.isHermitian_normLaplacian.eigenvalues₀ = μ := by
    simpa only [Matrix.IsHermitian.eigenvalues₀] using
      hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace B' hμ hw
  funext i
  rw [normLapEigenvalue_apply, heig0]
  simp [μ]

/-- Spectral characterization: `μ` lies in `Set.range G.normLapEigenvalue` iff `μ` is an
eigenvalue of `G.normLaplacian` with a nonzero real eigenvector. -/
theorem mem_range_normLapEigenvalue_iff (G : WeightedGraph V) (μ : ℝ) :
    μ ∈ Set.range G.normLapEigenvalue ↔
      ∃ y : V → ℝ, y ≠ 0 ∧ G.normLaplacian *ᵥ y = μ • y := by
  classical
  let hA := G.isHermitian_normLaplacian
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hA.eigenvectorBasis
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⇑(b (e i.rev)), fun h0 ↦ ?_, ?_⟩
    · have hnorm := b.orthonormal.1 (e i.rev)
      have hz : b (e i.rev) = 0 := by ext w; exact congr_fun h0 w
      simp [hz] at hnorm
    · rw [normLapEigenvalue_apply, ← hA.eigenvalues_apply_equivOfCardEq i.rev]
      exact hA.mulVec_eigenvectorBasis (e i.rev)
  · rintro ⟨y, hy0, hy⟩
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by ext w; exact congr_fun (congrArg WithLp.ofLp h) w)
    have hrepr0 : b.repr x ≠ 0 := by simpa using hx0
    obtain ⟨v, hv⟩ : ∃ v : V, b.repr x v ≠ 0 := by
      by_contra h
      push Not at h
      exact hrepr0 (by ext w; exact h w)
    refine ⟨(e.symm v).rev, ?_⟩
    rw [normLapEigenvalue_apply, Fin.rev_rev, ← hA.eigenvalues_apply_equivOfCardEq (e.symm v),
      e.apply_symm_apply]
    have h1 : inner ℝ (b v) (WithLp.toLp 2 (G.normLaplacian *ᵥ y)) =
        hA.eigenvalues v * b.repr x v := by
      rw [b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm, ← G.isSymm_normLaplacian.dotProduct_mulVec_comm,
        hA.mulVec_eigenvectorBasis v, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have h2 : inner ℝ (b v) (WithLp.toLp 2 (G.normLaplacian *ᵥ y)) = μ * b.repr x v := by
      have hsmul : WithLp.toLp 2 (G.normLaplacian *ᵥ y) = μ • x := by ext w; simp [x, hy]
      rw [hsmul, inner_smul_right, b.repr_apply_apply]
    exact mul_right_cancel₀ hv (h1.symm.trans h2)

/-- The smallest normalized Laplacian eigenvalue on a nonempty vertex set is `0`. -/
theorem normLapEigenvalue_zero [Nonempty V] (G : WeightedGraph V) :
    G.normLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 := by
  have hmem : (0 : ℝ) ∈ Set.range G.normLapEigenvalue := by
    rw [mem_range_normLapEigenvalue_iff]
    by_cases hzero : ∀ v : V, G.weightedDegree v = 0
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      classical
      refine ⟨Pi.single v₀ 1, by intro h; simpa using congr_fun h v₀, ?_⟩
      rw [zero_smul, normLaplacian_mulVec_eq_zero_iff]
      intro u v huv
      exfalso
      linarith [(G.weightedDegree_pos_iff u).mpr ⟨v, huv⟩, hzero u]
    · push Not at hzero
      obtain ⟨v₀, hv₀⟩ := hzero
      refine ⟨fun v ↦ Real.sqrt (G.weightedDegree v), fun h0 ↦ ?_, by
        rw [zero_smul]; exact G.normLaplacian_mulVec_sqrtDeg⟩
      have hpos : 0 < Real.sqrt (G.weightedDegree v₀) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weightedDegree_nonneg v₀) (Ne.symm hv₀))
      exact hpos.ne' (congr_fun h0 v₀)
  obtain ⟨j, hj⟩ := hmem
  exact le_antisymm (hj ▸ G.normLapEigenvalue_mono (Fin.zero_le j))
    (G.normLapEigenvalue_nonneg ⟨0, Fintype.card_pos⟩)

private noncomputable def normLapComponentVec (G : WeightedGraph V)
    (c : G.supportGraph.ConnectedComponent) (v : V) : ℝ :=
  let _ := Classical.decPred (· ∈ c.supp)
  if v ∈ c.supp then
    if G.weightedDegree v = 0 then 1 else Real.sqrt (G.weightedDegree v)
  else 0

private lemma normLapComponentVec_pos_of_mem (G : WeightedGraph V)
    {c : G.supportGraph.ConnectedComponent} {v : V} (hv : v ∈ c.supp) :
    0 < normLapComponentVec G c v := by
  classical
  unfold normLapComponentVec
  simp only [hv, ↓reduceIte]
  split_ifs with hd
  · norm_num
  · exact Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weightedDegree_nonneg v) (Ne.symm hd))

private lemma normLapComponentVec_eq_zero_of_not_mem (G : WeightedGraph V)
    {c : G.supportGraph.ConnectedComponent} {v : V} (hv : v ∉ c.supp) :
    normLapComponentVec G c v = 0 := by
  classical
  unfold normLapComponentVec
  simp [hv]

private lemma normLaplacian_mulVec_normLapComponentVec (G : WeightedGraph V)
    (c : G.supportGraph.ConnectedComponent) :
    G.normLaplacian *ᵥ normLapComponentVec G c = 0 := by
  classical
  rw [normLaplacian_mulVec_eq_zero_iff]
  intro u v huv
  have hdu : 0 < G.weightedDegree u := (G.weightedDegree_pos_iff u).mpr ⟨v, huv⟩
  have hdv : 0 < G.weightedDegree v := (G.weightedDegree_pos_iff v).mpr ⟨u, huv.symm⟩
  have hsu : Real.sqrt (G.weightedDegree u) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
  have hsv : Real.sqrt (G.weightedDegree v) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
  by_cases hu : u ∈ c.supp
  · have hv : v ∈ c.supp := by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c u).mp hu).symm.trans
          (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable) |>.symm
    have h1 : normLapComponentVec G c u = Real.sqrt (G.weightedDegree u) := by
      unfold normLapComponentVec; simp [hu, hdu.ne']
    have h2 : normLapComponentVec G c v = Real.sqrt (G.weightedDegree v) := by
      unfold normLapComponentVec; simp [hv, hdv.ne']
    rw [h1, h2, div_self hsu, div_self hsv]
  · have hv : v ∉ c.supp := fun hv ↦ hu (by
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c v).mp hv).symm.trans
          (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable) |>.symm)
    rw [normLapComponentVec_eq_zero_of_not_mem G hu, normLapComponentVec_eq_zero_of_not_mem G hv,
      zero_div, zero_div]

private lemma eq_of_reachable_of_weightedDegree_eq_zero (G : WeightedGraph V) {u v : V}
    (hr : G.supportGraph.Reachable u v) (hu : G.weightedDegree u = 0) : u = v := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd hu ((G.weightedDegree_pos_iff _).mpr ⟨_, hadj⟩).ne'

/-- The dimension of `ker ℒ_G` equals the number of connected components of `G.supportGraph`. -/
theorem finrank_ker_toLin'_normLaplacian [DecidableEq V] (G : WeightedGraph V)
    [Fintype G.supportGraph.ConnectedComponent] :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' G.normLaplacian)) =
      Fintype.card G.supportGraph.ConnectedComponent := by
  classical
  let bvec : G.supportGraph.ConnectedComponent → LinearMap.ker (Matrix.toLin' G.normLaplacian) :=
    fun c ↦ ⟨normLapComponentVec G c,
      LinearMap.mem_ker.mpr (normLaplacian_mulVec_normLapComponentVec G c)⟩
  have hli : LinearIndependent ℝ bvec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
    have hval := congr_fun (congrArg Subtype.val hg) v₀
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single c] at hval
    · exact (mul_eq_zero.mp hval).resolve_right (normLapComponentVec_pos_of_mem G hv₀).ne'
    · intro c' _ hc'
      have hnot : v₀ ∉ c'.supp := fun hv₀' ↦
        hc' (SimpleGraph.ConnectedComponent.eq_of_common_vertex hv₀' hv₀)
      simp [bvec, normLapComponentVec_eq_zero_of_not_mem G hnot]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range bvec) := by
    intro y _
    rw [Submodule.mem_span_range_iff_exists_fun]
    have hy : G.normLaplacian *ᵥ y.1 = 0 := LinearMap.mem_ker.mp y.2
    have hdiv_reach : ∀ {u v : V}, G.supportGraph.Reachable u v →
        y.1 u / Real.sqrt (G.weightedDegree u) = y.1 v / Real.sqrt (G.weightedDegree v) := by
      have hadj := (G.normLaplacian_mulVec_eq_zero_iff y.1).mp hy
      intro u v hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    let rep : G.supportGraph.ConnectedComponent → V := fun c ↦ Classical.choose c.nonempty_supp
    have hrep : ∀ c, rep c ∈ c.supp := fun c ↦ Classical.choose_spec c.nonempty_supp
    refine ⟨fun c ↦ y.1 (rep c) / normLapComponentVec G c (rep c), ?_⟩
    ext v
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    let c : G.supportGraph.ConnectedComponent := G.supportGraph.connectedComponentMk v
    have hv_mem : v ∈ c.supp := by simp [c]
    rw [Finset.sum_eq_single c]
    · change (y.1 (rep c) / normLapComponentVec G c (rep c)) * normLapComponentVec G c v = y.1 v
      have hreach : G.supportGraph.Reachable (rep c) v := c.reachable_of_mem_supp (hrep c) hv_mem
      by_cases hd0 : G.weightedDegree (rep c) = 0
      · rw [eq_of_reachable_of_weightedDegree_eq_zero G hreach hd0]
        exact div_mul_cancel₀ _ (normLapComponentVec_pos_of_mem G hv_mem).ne'
      · have hdv0 : G.weightedDegree v ≠ 0 := fun hv0 ↦
          hd0 (eq_of_reachable_of_weightedDegree_eq_zero G hreach.symm hv0 ▸ hv0)
        have hdiv := hdiv_reach hreach
        have h1 : normLapComponentVec G c (rep c) = Real.sqrt (G.weightedDegree (rep c)) := by
          unfold normLapComponentVec; simp [hrep c, hd0]
        have h2 : normLapComponentVec G c v = Real.sqrt (G.weightedDegree v) := by
          unfold normLapComponentVec; simp [hv_mem, hdv0]
        have hsv : Real.sqrt (G.weightedDegree v) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne (G.weightedDegree_nonneg v) (Ne.symm hdv0))).ne'
        rw [h1, h2, hdiv, div_mul_cancel₀ _ hsv]
    · intro c' _ hc'
      have hnot : v ∉ c'.supp := fun hv' ↦
        hc' (SimpleGraph.ConnectedComponent.eq_of_common_vertex hv' hv_mem)
      simp [bvec, normLapComponentVec_eq_zero_of_not_mem G hnot]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  let B := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis B]

/-- The multiplicity of `0` in `G.normLapEigenvalue` equals the number of connected components of
`G.supportGraph`. -/
theorem card_normLapEigenvalue_eq_zero (G : WeightedGraph V)
    [Fintype G.supportGraph.ConnectedComponent] :
    #(Finset.univ.filter fun i ↦ G.normLapEigenvalue i = 0) =
      Fintype.card G.supportGraph.ConnectedComponent := by
  classical
  have hcc : Fintype.card G.supportGraph.ConnectedComponent =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' G.normLaplacian)) :=
    (G.finrank_ker_toLin'_normLaplacian).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' G.normLaplacian)
  rw [Module.finrank_pi] at hrn
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin' G.normLaplacian)) =
      #(Finset.univ.filter fun i ↦ ¬ G.normLapEigenvalue i = 0) := by
    change G.normLaplacian.rank = _
    rw [G.isHermitian_normLaplacian.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
    refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
    · simpa [normLapEigenvalue_apply] using hi
    · simpa [normLapEigenvalue_apply] using hj
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    (p := fun i ↦ G.normLapEigenvalue i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- On a nontrivial finite vertex set, `0 < λ₁(ℒ_G) ↔ G.Connected`. -/
theorem normLapEigenvalue_one_pos_iff_connected [Nontrivial V] (G : WeightedGraph V) :
    0 < G.normLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ↔ G.Connected := by
  classical
  rw [connected_iff, ← SimpleGraph.card_connectedComponent_eq_one_iff, Nat.card_eq_fintype_card,
    ← G.card_normLapEigenvalue_eq_zero]
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  have h0 : G.normLapEigenvalue i₀ = 0 := G.normLapEigenvalue_zero
  constructor
  · intro hpos
    have hfilt : (Finset.univ.filter fun i ↦ G.normLapEigenvalue i = 0) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        have hle : i₁ ≤ i := by
          change 1 ≤ i.val
          have : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          omega
        linarith [G.normLapEigenvalue_mono hle]
      · rintro rfl; exact h0
    rw [hfilt, Finset.card_singleton]
  · intro hcard1
    refine (G.normLapEigenvalue_nonneg i₁).lt_of_ne' fun h1 ↦ ?_
    have hsub : ({i₀, i₁} : Finset (Fin (Fintype.card V))) ⊆
        Finset.univ.filter fun i ↦ G.normLapEigenvalue i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl <;> assumption
    have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    have h2 : 2 ≤ #(Finset.univ.filter fun i ↦ G.normLapEigenvalue i = 0) := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    omega

/-- **Weighted bipartite spectral characterization**: `2 ∈ Set.range G.normLapEigenvalue` if and
only if `G.supportGraph` has a nontrivial connected component whose induced graph is bipartite. -/
theorem two_mem_range_normLapEigenvalue_iff (G : WeightedGraph V) :
    (2 : ℝ) ∈ Set.range G.normLapEigenvalue ↔
      ∃ C : G.supportGraph.ConnectedComponent,
        Nontrivial C.supp ∧ (G.supportGraph.induce C.supp).IsBipartite := by
  classical
  rw [mem_range_normLapEigenvalue_iff]
  constructor
  · rintro ⟨y, hy0, hy2⟩
    have hdual0 : 2 * (∑ v : V, if G.weightedDegree v = 0 then (y v) ^ 2 else 0) +
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v *
          (y u / Real.sqrt (G.weightedDegree u) +
            y v / Real.sqrt (G.weightedDegree v)) ^ 2 = 0 := by
      rw [← G.two_mul_dotProduct_sub_normLaplacian_mulVec y, hy2, dotProduct_smul, smul_eq_mul,
        sub_self]
    have h1_nn : 0 ≤ 2 * (∑ v : V, if G.weightedDegree v = 0 then (y v) ^ 2 else 0) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ ↦ by split_ifs <;> positivity)
    have h2_nn : 0 ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v *
        (y u / Real.sqrt (G.weightedDegree u) + y v / Real.sqrt (G.weightedDegree v)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (G.weight_nonneg u v) (sq_nonneg _))
    have hiso : ∀ v : V, G.weightedDegree v = 0 → y v = 0 := by
      intro v hv
      have hs0 : ∑ u : V, (if G.weightedDegree u = 0 then (y u) ^ 2 else 0) = 0 := by linarith
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ by split_ifs <;> positivity).mp
        hs0 v (Finset.mem_univ v)
      simpa [hv] using ht0
    let f : V → ℝ := fun v ↦ y v / Real.sqrt (G.weightedDegree v)
    have hadj_neg : ∀ u v : V, G.supportGraph.Adj u v → f v = -f u := by
      intro u v huv
      have hs0 : ∑ a : V, ∑ b : V, G.weight a b * (f a + f b) ^ 2 = 0 := by linarith
      have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (G.weight_nonneg a b) (sq_nonneg _)).mp
        hs0 u (Finset.mem_univ u)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (G.weight_nonneg u b) (sq_nonneg _)).mp hrow0 v (Finset.mem_univ v)
      have hw_ne : G.weight u v ≠ 0 := ((G.supportGraph_adj u v).mp huv).ne'
      have hsq : (f u + f v) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left hw_ne
      exact eq_neg_of_add_eq_zero_right (sq_eq_zero_iff.mp hsq)
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy0
    have hdv₀ : 0 < G.weightedDegree v₀ :=
      lt_of_le_of_ne (G.weightedDegree_nonneg v₀) fun h ↦ hv₀ (hiso v₀ h.symm)
    obtain ⟨w₀, hw₀⟩ := (G.weightedDegree_pos_iff v₀).mp hdv₀
    let C := G.supportGraph.connectedComponentMk v₀
    have hv₀_mem : v₀ ∈ C.supp := by simp [C]
    have hw₀_mem : w₀ ∈ C.supp := by
      simpa [C, SimpleGraph.ConnectedComponent.mem_supp_iff] using
        SimpleGraph.ConnectedComponent.eq.mpr hw₀.symm.reachable
    have hnt : Nontrivial C.supp :=
      ⟨⟨⟨v₀, hv₀_mem⟩, ⟨w₀, hw₀_mem⟩, fun h ↦ hw₀.ne (congrArg Subtype.val h)⟩⟩
    have hfv₀ : f v₀ ≠ 0 := div_ne_zero hv₀ (Real.sqrt_pos.mpr hdv₀).ne'
    have hf_ne : ∀ u : C.supp, f u.1 ≠ 0 := fun u ↦ by
      have hr : G.supportGraph.Reachable v₀ u.1 := C.reachable_of_mem_supp hv₀_mem u.2
      have habs := abs_eq_of_reachable_of_adj_neg hadj_neg hr
      exact abs_ne_zero.mp (habs ▸ abs_ne_zero.mpr hfv₀)
    refine ⟨C, hnt, ⟨SimpleGraph.Coloring.mk (fun u : C.supp ↦ if 0 < f u.1 then (0 : Fin 2) else 1)
      ?_⟩⟩
    intro u v huv
    have hneg := hadj_neg u.1 v.1 huv
    have hfu := hf_ne u
    by_cases hpos : 0 < f u.1
    · have hfv : ¬ 0 < f v.1 := by linarith
      simp [hpos, hfv]
    · have hfu_neg : f u.1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hfu
      have hfv : 0 < f v.1 := by linarith
      simp [hpos, hfv]
  · rintro ⟨C, hnt, ⟨col⟩⟩
    have hdeg_C : ∀ v ∈ C.supp, 0 < G.weightedDegree v := by
      intro v hv
      obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (⟨v, hv⟩ : C.supp)
      have hvw : v ≠ w := fun h ↦ hne (Subtype.ext h.symm)
      obtain ⟨p⟩ := C.reachable_of_mem_supp hv hw
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ u _ huv _ => exact (G.weightedDegree_pos_iff v).mpr ⟨u, huv⟩
    let σ : V → ℝ := fun v ↦ if hv : v ∈ C.supp then (if col ⟨v, hv⟩ = 0 then 1 else -1) else 0
    let y : V → ℝ := fun v ↦ σ v * Real.sqrt (G.weightedDegree v)
    have hy0 : y ≠ 0 := by
      obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
      intro h0
      have hval := congr_fun h0 v₀
      have hpos : 0 < Real.sqrt (G.weightedDegree v₀) := Real.sqrt_pos.mpr (hdeg_C v₀ hv₀)
      have hσ : σ v₀ ≠ 0 := by
        dsimp [σ]; simp only [hv₀, ↓reduceDIte]; split_ifs <;> norm_num
      exact mul_ne_zero hσ hpos.ne' hval
    have hquad0 : y ⬝ᵥ (((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLaplacian) *ᵥ y) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, G.two_mul_dotProduct_sub_normLaplacian_mulVec y]
      have h1 : ∑ v : V, (if G.weightedDegree v = 0 then (y v) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hv
        · simp [y, hv]
        · rfl
      have h2 : ∑ u : V, ∑ v : V, G.weight u v *
          (y u / Real.sqrt (G.weightedDegree u) +
            y v / Real.sqrt (G.weightedDegree v)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases huv : G.supportGraph.Adj u v
        · have hdu : 0 < G.weightedDegree u := (G.weightedDegree_pos_iff u).mpr ⟨v, huv⟩
          have hdv : 0 < G.weightedDegree v := (G.weightedDegree_pos_iff v).mpr ⟨u, huv.symm⟩
          have hfu : y u / Real.sqrt (G.weightedDegree u) = σ u :=
            mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hdu).ne'
          have hfv : y v / Real.sqrt (G.weightedDegree v) = σ v :=
            mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hdv).ne'
          rw [hfu, hfv]
          by_cases hu : u ∈ C.supp
          · have hv : v ∈ C.supp := by
              simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using
                ((SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp hu).symm.trans
                  (SimpleGraph.ConnectedComponent.eq.mpr huv.reachable) |>.symm
            have hne : col ⟨u, hu⟩ ≠ col ⟨v, hv⟩ := col.valid huv
            have hsum : σ u + σ v = 0 := by
              have hσu : σ u = if col ⟨u, hu⟩ = 0 then 1 else -1 := by
                dsimp [σ]; simp only [hu, ↓reduceDIte]
              have hσv : σ v = if col ⟨v, hv⟩ = 0 then 1 else -1 := by
                dsimp [σ]; simp only [hv, ↓reduceDIte]
              rw [hσu, hσv]
              rcases eq_or_ne (col ⟨u, hu⟩) 0 with h1 | h1 <;>
                rcases eq_or_ne (col ⟨v, hv⟩) 0 with h2 | h2
              · exact absurd (h1.trans h2.symm) hne
              · simp [h1, h2]
              · simp [h1, h2]
              · exact absurd (by omega : col ⟨u, hu⟩ = col ⟨v, hv⟩) hne
            rw [hsum, zero_pow two_ne_zero, mul_zero]
          · have hv : v ∉ C.supp := fun hv ↦ hu (by
              simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using
                ((SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hv).symm.trans
                  (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable) |>.symm)
            have hσu : σ u = 0 := by dsimp [σ]; simp only [hu, ↓reduceDIte]
            have hσv : σ v = 0 := by dsimp [σ]; simp only [hv, ↓reduceDIte]
            rw [hσu, hσv]
            norm_num
        · rw [G.weight_eq_zero_of_not_adj huv, zero_mul]
      rw [h1, h2]; ring
    have hmul0 : ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLaplacian) *ᵥ y = 0 := by
      have hpsd := G.posSemidef_two_smul_one_sub_normLaplacian
      rwa [← hpsd.toLinearMap₂'_zero_iff (x := y), star_trivial, Matrix.toLinearMap₂'_apply']
    have heig2 : G.normLaplacian *ᵥ y = (2 : ℝ) • y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul0
      exact hmul0.symm
    exact ⟨y, hy0, heig2⟩

/-- For a connected weighted graph on a nontrivial finite vertex set, the largest normalized
Laplacian eigenvalue equals `2` if and only if `G.supportGraph` is bipartite. -/
theorem Connected.normLapEigenvalue_last_eq_two_iff_isBipartite [Nontrivial V]
    {G : WeightedGraph V} (hconn : G.Connected) :
    G.normLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 ↔
      G.supportGraph.IsBipartite := by
  have hpre := (G.connected_iff.mp hconn).preconnected
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmem_iff : G.normLapEigenvalue lastIdx = 2 ↔ (2 : ℝ) ∈ Set.range G.normLapEigenvalue := by
    constructor
    · intro h; exact ⟨lastIdx, h⟩
    · rintro ⟨j, hj⟩
      have hle : j ≤ lastIdx := by change j.val ≤ Fintype.card V - 1; omega
      exact le_antisymm (G.normLapEigenvalue_le_two lastIdx) (hj ▸ G.normLapEigenvalue_mono hle)
  rw [hmem_iff, G.two_mem_range_normLapEigenvalue_iff]
  constructor
  · rintro ⟨C, _, ⟨col⟩⟩
    have hmem_all : ∀ v : V, v ∈ C.supp := fun v ↦ by
      obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
      simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C u₀).mp hu₀).symm.trans
          (SimpleGraph.ConnectedComponent.eq.mpr (hpre u₀ v)) |>.symm
    exact ⟨SimpleGraph.Coloring.mk (fun v ↦ col ⟨v, hmem_all v⟩) fun huv ↦ col.valid huv⟩
  · rintro ⟨col⟩
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    let C := G.supportGraph.connectedComponentMk v₀
    have hmem_all : ∀ v : V, v ∈ C.supp := fun v ↦ by
      simpa [C, SimpleGraph.ConnectedComponent.mem_supp_iff] using
        SimpleGraph.ConnectedComponent.eq.mpr (hpre v v₀)
    obtain ⟨a, b, hab⟩ := exists_pair_ne V
    refine ⟨C, ⟨⟨⟨a, hmem_all a⟩, ⟨b, hmem_all b⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩,
      ⟨SimpleGraph.Coloring.mk (fun x : C.supp ↦ col x.1) fun huv ↦ col.valid huv⟩⟩

end SpectrumAndBipartite

end WeightedGraph

end Combinatorics
