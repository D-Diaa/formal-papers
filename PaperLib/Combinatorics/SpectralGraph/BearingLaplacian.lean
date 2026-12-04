/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.MatrixWeightedLaplacian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bearing Laplacian, Bearing Rigidity, and Grounded Bearing Laplacians

This module develops the spectral graph theory of orthogonal bearing projection matrices and
bearing Laplacians for finite-dimensional frameworks `(G, p)` with vertex positions
`p : V → ι → ℝ`:

1. **Unit bearings and orthogonal projection matrices (`Matrix`)**: `Matrix.bearingVec` and
   `Matrix.bearingProjMatrix` (`P(g) = I - g gᵀ`), with symmetry, idempotence, positive
   semidefiniteness, exact kernel characterization, trace formula `tr(P(g)) = |ι| - 1`,
   cross-quadratic symmetry, and positive definiteness of `P(g₁) + P(g₂)` for non-collinear unit
   bearings.
2. **Bearing Laplacian, rigidity, and grounding (`SimpleGraph`)**: `SimpleGraph.bearingWeight` and
   `SimpleGraph.bearingLaplacian` via `Matrix.matrixWeightedLaplacian`, symmetry, positive
   semidefiniteness, Dirichlet quadratic form, trivial scaling/translation kernel motions,
   `SimpleGraph.IsBearingEquivalent`, `SimpleGraph.IsBearingCongruent`,
   `SimpleGraph.IsInfinitesimallyBearingRigid`, and positive definiteness of
   `SimpleGraph.groundedBearingLaplacian` under two distinct anchor positions.
3. **Concrete witnesses on `Fin 3` in `ℝ²`**: `SimpleGraph.bearingTrianglePos` on `⊤` (rigid,
   positive-definite grounded Laplacian on `{0, 1}`) versus `SimpleGraph.bearingPath3Graph`
   (non-rigid).

All results are proved under standard Lean axioms.
-/

namespace Matrix

public section

variable {ι : Type*}

/-! ### Unit Bearing Vectors and Orthogonal Bearing Projection Matrices -/

private theorem dotProduct_self_nonneg [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (v a)

private theorem dotProduct_self_pos_of_ne_zero [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm fun h0 ↦ hv ?_)
  funext a
  exact mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg (v b)).mp h0 a (Finset.mem_univ a))

/-- Normalized bearing vector `v / ‖v‖₂` in `ι → ℝ`, taking the value `0` at `v = 0`. -/
@[expose] noncomputable def bearingVec [Fintype ι] (v : ι → ℝ) : ι → ℝ :=
  (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

/-- Definitional unfolding lemma for `Matrix.bearingVec`. -/
theorem bearingVec_def [Fintype ι] (v : ι → ℝ) :
    bearingVec v = (Real.sqrt (v ⬝ᵥ v))⁻¹ • v := rfl

/-- The bearing vector of the zero vector is zero. -/
@[simp] theorem bearingVec_zero [Fintype ι] : bearingVec (0 : ι → ℝ) = 0 := by
  simp [bearingVec_def]

/-- Negating a vector negates its bearing vector. -/
theorem bearingVec_neg [Fintype ι] (v : ι → ℝ) : bearingVec (-v) = -bearingVec v := by
  simp [bearingVec_def]

/-- Every nonzero vector has a unit-norm bearing vector (`bearingVec v ⬝ᵥ bearingVec v = 1`). -/
theorem dotProduct_bearingVec_self_of_ne_zero [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    bearingVec v ⬝ᵥ bearingVec v = 1 := by
  have hpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
  have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt hpos.le
  rw [bearingVec_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc
    (Real.sqrt (v ⬝ᵥ v))⁻¹ * ((Real.sqrt (v ⬝ᵥ v))⁻¹ * (v ⬝ᵥ v))
        = (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v))⁻¹ * (v ⬝ᵥ v) := by rw [mul_inv, mul_assoc]
    _ = (v ⬝ᵥ v)⁻¹ * (v ⬝ᵥ v) := by rw [hsq]
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Unconditionally, the squared Euclidean norm of `bearingVec v` is at most `1`. -/
theorem dotProduct_bearingVec_self_le_one [Fintype ι] (v : ι → ℝ) :
    bearingVec v ⬝ᵥ bearingVec v ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (dotProduct_bearingVec_self_of_ne_zero hv).le

/-- The orthogonal bearing projection matrix `P(g) = I - g gᵀ` associated to `g : ι → ℝ`. -/
@[expose] def bearingProjMatrix [DecidableEq ι] (g : ι → ℝ) : Matrix ι ι ℝ :=
  1 - Matrix.vecMulVec g g

/-- Definitional unfolding lemma for `Matrix.bearingProjMatrix`. -/
theorem bearingProjMatrix_def [DecidableEq ι] (g : ι → ℝ) :
    bearingProjMatrix g = 1 - Matrix.vecMulVec g g := rfl

/-- Entrywise evaluation of `Matrix.bearingProjMatrix`. -/
@[simp] theorem bearingProjMatrix_apply [DecidableEq ι] (g : ι → ℝ) (a b : ι) :
    bearingProjMatrix g a b = (if a = b then 1 else 0) - g a * g b := by
  simp [bearingProjMatrix_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- The bearing projection matrix of the zero vector is the identity matrix. -/
@[simp] theorem bearingProjMatrix_zero [DecidableEq ι] : bearingProjMatrix (0 : ι → ℝ) = 1 := by
  ext a b; simp [Matrix.one_apply]

/-- The bearing projection matrix is invariant under sign reversal of the bearing vector. -/
@[simp] theorem bearingProjMatrix_neg [DecidableEq ι] (g : ι → ℝ) :
    bearingProjMatrix (-g) = bearingProjMatrix g := by
  ext a b; simp

/-- Every bearing projection matrix is symmetric. -/
theorem isSymm_bearingProjMatrix [DecidableEq ι] (g : ι → ℝ) : (bearingProjMatrix g).IsSymm := by
  ext a b
  simp only [transpose_apply, bearingProjMatrix_apply, eq_comm, mul_comm]

/-- Hermitian formulation of symmetry for the real bearing projection matrix. -/
theorem isHermitian_bearingProjMatrix [DecidableEq ι] (g : ι → ℝ) :
    (bearingProjMatrix g).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_bearingProjMatrix g)

/-- Action of `bearingProjMatrix g` on a vector: `P(g) x = x - (g ⬝ᵥ x) • g`. -/
theorem bearingProjMatrix_mulVec [Fintype ι] [DecidableEq ι] (g x : ι → ℝ) :
    bearingProjMatrix g *ᵥ x = x - (g ⬝ᵥ x) • g := by
  funext a
  simp only [mulVec, dotProduct, bearingProjMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  calc
    ∑ b : ι, g a * g b * x b = ∑ b : ι, g a * (g b * x b) :=
      Finset.sum_congr rfl fun b _ ↦ by ring
    _ = g a * ∑ b : ι, g b * x b := (Finset.mul_sum _ _ _).symm
    _ = (∑ b : ι, g b * x b) * g a := mul_comm _ _

/-- Quadratic form of `bearingProjMatrix g`: `x ⬝ᵥ (P(g) *ᵥ x) = x ⬝ᵥ x - (g ⬝ᵥ x) ^ 2`. -/
theorem dotProduct_bearingProjMatrix_mulVec [Fintype ι] [DecidableEq ι] (g x : ι → ℝ) :
    x ⬝ᵥ (bearingProjMatrix g *ᵥ x) = x ⬝ᵥ x - (g ⬝ᵥ x) ^ 2 := by
  rw [bearingProjMatrix_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x g,
    sq]

/-- A unit vector `g` lies in the kernel of `bearingProjMatrix g`. -/
theorem bearingProjMatrix_mulVec_self [Fintype ι] [DecidableEq ι] {g : ι → ℝ} (hg : g ⬝ᵥ g = 1) :
    bearingProjMatrix g *ᵥ g = 0 := by
  rw [bearingProjMatrix_mulVec, hg, one_smul, sub_self]

/-- Idempotence of `bearingProjMatrix g` for a unit vector `g` (`g ⬝ᵥ g = 1`). -/
theorem bearingProjMatrix_mul_self [Fintype ι] [DecidableEq ι] {g : ι → ℝ} (hg : g ⬝ᵥ g = 1) :
    bearingProjMatrix g * bearingProjMatrix g = bearingProjMatrix g := by
  ext a b
  change (bearingProjMatrix g *ᵥ fun c ↦ bearingProjMatrix g c b) a = bearingProjMatrix g a b
  rw [bearingProjMatrix_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hdot : g ⬝ᵥ (fun c ↦ bearingProjMatrix g c b) = 0 := by
    have hsymm : (fun c ↦ bearingProjMatrix g c b) = fun c ↦ bearingProjMatrix g b c :=
      funext fun c ↦ congr_fun (congr_fun (isSymm_bearingProjMatrix g).eq b) c
    rw [hsymm, dotProduct_comm]
    exact congr_fun (bearingProjMatrix_mulVec_self hg) b
  rw [hdot, zero_mul, sub_zero]

/-- Unconditionally, `bearingProjMatrix (bearingVec v)` annihilates `v`. -/
theorem bearingProjMatrix_bearingVec_mulVec_self [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    bearingProjMatrix (bearingVec v) *ᵥ v = 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
    have hsq : Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v) = v ⬝ᵥ v := Real.mul_self_sqrt hpos.le
    have hne : Real.sqrt (v ⬝ᵥ v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hdot : bearingVec v ⬝ᵥ v = Real.sqrt (v ⬝ᵥ v) := by
      calc
        bearingVec v ⬝ᵥ v = (Real.sqrt (v ⬝ᵥ v))⁻¹ * (v ⬝ᵥ v) := by
          rw [bearingVec_def, smul_dotProduct, smul_eq_mul]
        _ = (Real.sqrt (v ⬝ᵥ v))⁻¹ * (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v)) := by rw [hsq]
        _ = Real.sqrt (v ⬝ᵥ v) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [bearingProjMatrix_mulVec, hdot, bearingVec_def, smul_smul, mul_inv_cancel₀ hne, one_smul,
      sub_self]

/-- If `g ⬝ᵥ g ≤ 1`, then `bearingProjMatrix g` is positive semidefinite. -/
theorem posSemidef_bearingProjMatrix [Fintype ι] [DecidableEq ι] {g : ι → ℝ} (hg : g ⬝ᵥ g ≤ 1) :
    (bearingProjMatrix g).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_bearingProjMatrix g) fun x ↦ ?_
  rw [star_trivial, dotProduct_bearingProjMatrix_mulVec]
  have hcs : (g ⬝ᵥ x) ^ 2 ≤ (g ⬝ᵥ g) * (x ⬝ᵥ x) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g x
  have hx : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
  nlinarith

/-- Unconditionally, `bearingProjMatrix (bearingVec v)` is positive semidefinite. -/
theorem posSemidef_bearingProjMatrix_bearingVec [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    (bearingProjMatrix (bearingVec v)).PosSemidef :=
  posSemidef_bearingProjMatrix (dotProduct_bearingVec_self_le_one v)

/-- For a unit vector `g` (`g ⬝ᵥ g = 1`), the kernel of `bearingProjMatrix g` is precisely the
line spanned by `g`. -/
theorem bearingProjMatrix_mulVec_eq_zero_iff [Fintype ι] [DecidableEq ι] {g : ι → ℝ}
    (hg : g ⬝ᵥ g = 1) (x : ι → ℝ) :
    bearingProjMatrix g *ᵥ x = 0 ↔ ∃ c : ℝ, x = c • g := by
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [bearingProjMatrix_mulVec, sub_eq_zero] at hx; exact ⟨g ⬝ᵥ x, hx⟩
  · rw [hc, mulVec_smul, bearingProjMatrix_mulVec_self hg, smul_zero]

/-- For a unit vector `g` (`g ⬝ᵥ g = 1`), `trace (bearingProjMatrix g) = |ι| - 1`. -/
theorem trace_bearingProjMatrix [Fintype ι] [DecidableEq ι] {g : ι → ℝ} (hg : g ⬝ᵥ g = 1) :
    (bearingProjMatrix g).trace = (Fintype.card ι : ℝ) - 1 := by
  simp only [trace, diag_apply, bearingProjMatrix_apply, ↓reduceIte, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact congrArg ((Fintype.card ι : ℝ) - ·) hg

/-- Symmetry of the cross-quadratic form for two unit vectors `g₁, g₂`. -/
theorem dotProduct_bearingProjMatrix_symm [Fintype ι] [DecidableEq ι] {g₁ g₂ : ι → ℝ}
    (hg₁ : g₁ ⬝ᵥ g₁ = 1) (hg₂ : g₂ ⬝ᵥ g₂ = 1) :
    g₂ ⬝ᵥ (bearingProjMatrix g₁ *ᵥ g₂) = g₁ ⬝ᵥ (bearingProjMatrix g₂ *ᵥ g₁) := by
  rw [dotProduct_bearingProjMatrix_mulVec, dotProduct_bearingProjMatrix_mulVec, hg₁, hg₂,
    dotProduct_comm g₁ g₂]

/-- The sum of the orthogonal bearing projection matrices of two non-collinear unit vectors is
positive definite. -/
theorem posDef_add_bearingProjMatrix_of_not_collinear [Fintype ι] [DecidableEq ι] {g₁ g₂ : ι → ℝ}
    (hg₁ : g₁ ⬝ᵥ g₁ = 1) (hg₂ : g₂ ⬝ᵥ g₂ = 1) (hne : g₁ ≠ g₂) (hne_neg : g₁ ≠ -g₂) :
    (bearingProjMatrix g₁ + bearingProjMatrix g₂).PosDef := by
  have hpsd₁ : (bearingProjMatrix g₁).PosSemidef := posSemidef_bearingProjMatrix hg₁.le
  have hpsd₂ : (bearingProjMatrix g₂).PosSemidef := posSemidef_bearingProjMatrix hg₂.le
  refine PosDef.of_dotProduct_mulVec_pos
    (hpsd₁.isHermitian.add hpsd₂.isHermitian) fun x hx ↦ ?_
  rw [star_trivial, add_mulVec, dotProduct_add]
  have h1 : 0 ≤ x ⬝ᵥ (bearingProjMatrix g₁ *ᵥ x) := by
    simpa [star_trivial] using hpsd₁.dotProduct_mulVec_nonneg x
  have h2 : 0 ≤ x ⬝ᵥ (bearingProjMatrix g₂ *ᵥ x) := by
    simpa [star_trivial] using hpsd₂.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne (add_nonneg h1 h2) (Ne.symm fun hsum ↦ ?_)
  have hker₁ : bearingProjMatrix g₁ *ᵥ x = 0 :=
    (hpsd₁.dotProduct_mulVec_zero_iff (x := x)).mp (by simpa [star_trivial] using (by linarith :
      x ⬝ᵥ (bearingProjMatrix g₁ *ᵥ x) = 0))
  have hker₂ : bearingProjMatrix g₂ *ᵥ x = 0 :=
    (hpsd₂.dotProduct_mulVec_zero_iff (x := x)).mp (by simpa [star_trivial] using (by linarith :
      x ⬝ᵥ (bearingProjMatrix g₂ *ᵥ x) = 0))
  obtain ⟨c₁, rfl⟩ := (bearingProjMatrix_mulVec_eq_zero_iff hg₁ x).mp hker₁
  obtain ⟨c₂, hc₂⟩ := (bearingProjMatrix_mulVec_eq_zero_iff hg₂ (c₁ • g₁)).mp hker₂
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hsq : c₁ ^ 2 = c₂ ^ 2 := by
    have hdot := congrArg (fun v ↦ v ⬝ᵥ v) hc₂
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hg₁, hg₂, mul_one] at hdot
    linarith [sq c₁, sq c₂]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [← h] at hc₂; exact hne (smul_right_injective (ι → ℝ) hc₁ hc₂)
  · have hneg : c₁ • g₁ = c₁ • (-g₂) := by rw [hc₂, h, neg_smul, smul_neg, neg_neg]
    exact hne_neg (smul_right_injective (ι → ℝ) hc₁ hneg)

end

end Matrix

namespace SimpleGraph

open scoped Matrix

public section

variable {V ι : Type*}

/-! ### Bearing Edge Weights and Bearing Laplacian -/

section Weights

variable [Fintype ι] [DecidableEq ι]

/-- Orthogonal bearing matrix edge weight for an undirected simple graph `G` and vertex
configuration `p : V → ι → ℝ`: equals `P(bearingVec (p j - p i))` on edges and `0` otherwise. -/
@[expose] noncomputable def bearingWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (i j : V) : Matrix ι ι ℝ :=
  if G.Adj i j then Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) else 0

/-- Definitional unfolding lemma for `SimpleGraph.bearingWeight`. -/
theorem bearingWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) (i j : V) :
    G.bearingWeight p i j =
      if G.Adj i j then Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) else 0 := rfl

/-- Evaluation of `SimpleGraph.bearingWeight` on an adjacent pair of vertices. -/
theorem bearingWeight_apply_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) {i j : V} (hadj : G.Adj i j) :
    G.bearingWeight p i j = Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) := by
  simp [bearingWeight_def, hadj]

/-- Evaluation of `SimpleGraph.bearingWeight` on a non-adjacent pair of vertices. -/
theorem bearingWeight_apply_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) {i j : V} (hnadj : ¬G.Adj i j) :
    G.bearingWeight p i j = 0 := by
  simp [bearingWeight_def, hnadj]

/-- Bearing edge weights are undirected: `G.bearingWeight p i j = G.bearingWeight p j i`. -/
theorem bearingWeight_comm (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) (i j : V) :
    G.bearingWeight p i j = G.bearingWeight p j i := by
  by_cases hadj : G.Adj i j
  · have hadj' : G.Adj j i := (G.adj_comm i j).mp hadj
    rw [G.bearingWeight_apply_of_adj p hadj, G.bearingWeight_apply_of_adj p hadj',
      show p i - p j = -(p j - p i) by abel, Matrix.bearingVec_neg, Matrix.bearingProjMatrix_neg]
  · have hadj' : ¬G.Adj j i := fun h ↦ hadj ((G.adj_comm j i).mp h)
    rw [G.bearingWeight_apply_of_not_adj p hadj, G.bearingWeight_apply_of_not_adj p hadj']

/-- Every bearing edge weight matrix is symmetric. -/
theorem isSymm_bearingWeight (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) (i j : V) :
    (G.bearingWeight p i j).IsSymm := by
  by_cases hadj : G.Adj i j
  · rw [G.bearingWeight_apply_of_adj p hadj]; exact Matrix.isSymm_bearingProjMatrix _
  · rw [G.bearingWeight_apply_of_not_adj p hadj]; exact Matrix.isSymm_zero

/-- Every bearing edge weight matrix is positive semidefinite. -/
theorem posSemidef_bearingWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (i j : V) : (G.bearingWeight p i j).PosSemidef := by
  by_cases hadj : G.Adj i j
  · rw [G.bearingWeight_apply_of_adj p hadj]
    exact Matrix.posSemidef_bearingProjMatrix_bearingVec _
  · rw [G.bearingWeight_apply_of_not_adj p hadj]; exact Matrix.PosSemidef.zero

end Weights

section Laplacian

variable [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The bearing Laplacian of a framework `(G, p)` on `V × ι`, defined as the matrix-weighted
Laplacian associated to `SimpleGraph.bearingWeight`. -/
@[expose] noncomputable def bearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) : Matrix (V × ι) (V × ι) ℝ :=
  Matrix.matrixWeightedLaplacian (G.bearingWeight p)

/-- Definitional unfolding lemma for `SimpleGraph.bearingLaplacian`. -/
theorem bearingLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) :
    G.bearingLaplacian p = Matrix.matrixWeightedLaplacian (G.bearingWeight p) := rfl

/-- Diagonal block entry of `SimpleGraph.bearingLaplacian`. -/
theorem bearingLaplacian_apply_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (i : V) (a b : ι) :
    G.bearingLaplacian p (i, a) (i, b) =
      ∑ k : V, if G.Adj i k then
        Matrix.bearingProjMatrix (Matrix.bearingVec (p k - p i)) a b
      else 0 := by
  rw [bearingLaplacian_def, Matrix.matrixWeightedLaplacian_apply_diag]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hik : i = k
  · subst hik; simp
  · simp only [hik, ↓reduceIte]
    split_ifs with hadj
    · rw [G.bearingWeight_apply_of_adj p hadj]
    · rw [G.bearingWeight_apply_of_not_adj p hadj, Matrix.zero_apply]

/-- Off-diagonal block entry of `SimpleGraph.bearingLaplacian` on an edge of `G`. -/
theorem bearingLaplacian_apply_offDiag_of_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) {i j : V} (hadj : G.Adj i j) (a b : ι) :
    G.bearingLaplacian p (i, a) (j, b) =
      -Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) a b := by
  rw [bearingLaplacian_def, Matrix.matrixWeightedLaplacian_apply_offDiag _ (G.ne_of_adj hadj),
    G.bearingWeight_apply_of_adj p hadj]

/-- Off-diagonal block entry of `SimpleGraph.bearingLaplacian` on a non-edge of `G`. -/
theorem bearingLaplacian_apply_offDiag_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) {i j : V} (hne : i ≠ j) (hnadj : ¬G.Adj i j) (a b : ι) :
    G.bearingLaplacian p (i, a) (j, b) = 0 := by
  rw [bearingLaplacian_def, Matrix.matrixWeightedLaplacian_apply_offDiag _ hne,
    G.bearingWeight_apply_of_not_adj p hnadj]
  simp

/-- The bearing Laplacian is symmetric. -/
theorem isSymm_bearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) :
    (G.bearingLaplacian p).IsSymm :=
  Matrix.isSymm_matrixWeightedLaplacian (G.bearingWeight_comm p) (G.isSymm_bearingWeight p)

/-- Hermitian formulation of symmetry for the real bearing Laplacian. -/
theorem isHermitian_bearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) :
    (G.bearingLaplacian p).IsHermitian :=
  Matrix.isHermitian_matrixWeightedLaplacian (G.bearingWeight_comm p) (G.isSymm_bearingWeight p)

/-- The bearing Laplacian is positive semidefinite. -/
theorem posSemidef_bearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) :
    (G.bearingLaplacian p).PosSemidef :=
  Matrix.posSemidef_matrixWeightedLaplacian (G.bearingWeight_comm p) (G.posSemidef_bearingWeight p)

/-- Dirichlet quadratic form of the bearing Laplacian. -/
theorem dotProduct_bearingLaplacian_mulVec (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (x : V × ι → ℝ) :
    x ⬝ᵥ (G.bearingLaplacian p *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then
          (fun a ↦ x (i, a) - x (j, a)) ⬝ᵥ
            (Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) *ᵥ
              (fun a ↦ x (i, a) - x (j, a)))
        else 0 := by
  rw [bearingLaplacian_def,
    Matrix.dotProduct_matrixWeightedLaplacian_mulVec (G.bearingWeight_comm p)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j
  · simp [G.bearingWeight_apply_of_adj p hadj, hadj]
  · simp [G.bearingWeight_apply_of_not_adj p hadj, hadj]

/-- Every uniform translation `fun (i, a) ↦ c a` lies in the kernel of `G.bearingLaplacian p`. -/
theorem bearingLaplacian_mulVec_constBlock (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (c : ι → ℝ) :
    G.bearingLaplacian p *ᵥ (fun r : V × ι ↦ c r.2) = 0 :=
  Matrix.matrixWeightedLaplacian_mulVec_constBlock (G.bearingWeight p) c

/-- The stacked position vector `fun (i, a) ↦ p i a` lies in the kernel of
`G.bearingLaplacian p`. -/
theorem bearingLaplacian_mulVec_self (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ι → ℝ) :
    G.bearingLaplacian p *ᵥ (fun r : V × ι ↦ p r.1 r.2) = 0 := by
  rw [bearingLaplacian_def,
    Matrix.matrixWeightedLaplacian_mulVec_eq_zero_iff
      (G.bearingWeight_comm p) (G.posSemidef_bearingWeight p)]
  intro i j
  by_cases hadj : G.Adj i j
  · rw [G.bearingWeight_apply_of_adj p hadj]
    have hsub : (fun a ↦ p i a - p j a) = -(p j - p i) := funext fun a ↦ by simp
    rw [hsub, Matrix.mulVec_neg, Matrix.bearingProjMatrix_bearingVec_mulVec_self, neg_zero]
  · rw [G.bearingWeight_apply_of_not_adj p hadj, Matrix.zero_mulVec]

/-- Every trivial infinitesimal bearing motion `fun (i, a) ↦ s * p i a + c a` lies in the kernel
of `G.bearingLaplacian p`. -/
theorem bearingLaplacian_mulVec_trivialMotion (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (s : ℝ) (c : ι → ℝ) :
    G.bearingLaplacian p *ᵥ (fun r : V × ι ↦ s * p r.1 r.2 + c r.2) = 0 := by
  have hdecomp : (fun r : V × ι ↦ s * p r.1 r.2 + c r.2) =
      s • (fun r : V × ι ↦ p r.1 r.2) + (fun r : V × ι ↦ c r.2) := funext fun ⟨_, _⟩ ↦ by simp
  rw [hdecomp, Matrix.mulVec_add, Matrix.mulVec_smul, G.bearingLaplacian_mulVec_self p,
    G.bearingLaplacian_mulVec_constBlock p c, smul_zero, add_zero]

end Laplacian

/-! ### Bearing Equivalence, Congruency, Infinitesimal Rigidity, and Grounding -/

section Rigidity

variable [Fintype ι] [DecidableEq ι]

/-- Two configurations `p, q : V → ι → ℝ` are *bearing equivalent* on `G` if on every edge `{i, j}`
of `G`, `P(bearingVec (p j - p i))` annihilates `q i - q j`. -/
@[expose] def IsBearingEquivalent (G : SimpleGraph V) (p q : V → ι → ℝ) : Prop :=
  ∀ i j, G.Adj i j → Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) *ᵥ (q i - q j) = 0

/-- Definitional unfolding lemma for `SimpleGraph.IsBearingEquivalent`. -/
theorem isBearingEquivalent_def (G : SimpleGraph V) (p q : V → ι → ℝ) :
    G.IsBearingEquivalent p q =
      ∀ i j, G.Adj i j →
        Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) *ᵥ (q i - q j) = 0 := rfl

/-- Characterization of `SimpleGraph.IsBearingEquivalent`. -/
theorem isBearingEquivalent_iff (G : SimpleGraph V) (p q : V → ι → ℝ) :
    G.IsBearingEquivalent p q ↔
      ∀ i j, G.Adj i j →
        Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) *ᵥ (q i - q j) = 0 := Iff.rfl

/-- Two configurations `p, q : V → ι → ℝ` are *bearing congruent* if for every distinct `i ≠ j`,
`P(bearingVec (p j - p i))` annihilates `q i - q j`. -/
@[expose] def IsBearingCongruent (p q : V → ι → ℝ) : Prop :=
  ∀ i j, i ≠ j → Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) *ᵥ (q i - q j) = 0

/-- Definitional unfolding lemma for `SimpleGraph.IsBearingCongruent`. -/
theorem isBearingCongruent_def (p q : V → ι → ℝ) :
    IsBearingCongruent p q =
      ∀ i j, i ≠ j →
        Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) *ᵥ (q i - q j) = 0 := rfl

/-- Characterization of `SimpleGraph.IsBearingCongruent`. -/
theorem isBearingCongruent_iff (p q : V → ι → ℝ) :
    IsBearingCongruent p q ↔
      ∀ i j, i ≠ j →
        Matrix.bearingProjMatrix (Matrix.bearingVec (p j - p i)) *ᵥ (q i - q j) = 0 := Iff.rfl

variable [Fintype V] [DecidableEq V]

/-- Kernel characterization of the bearing Laplacian in terms of bearing equivalence. -/
theorem bearingLaplacian_mulVec_eq_zero_iff_isBearingEquivalent (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : V → ι → ℝ) (x : V × ι → ℝ) :
    G.bearingLaplacian p *ᵥ x = 0 ↔ G.IsBearingEquivalent p (fun i a ↦ x (i, a)) := by
  rw [bearingLaplacian_def,
    Matrix.matrixWeightedLaplacian_mulVec_eq_zero_iff
      (G.bearingWeight_comm p) (G.posSemidef_bearingWeight p),
    isBearingEquivalent_iff]
  refine ⟨fun h i j hadj ↦ ?_, fun h i j ↦ ?_⟩
  · have hsub : (fun a ↦ x (i, a)) - (fun a ↦ x (j, a)) = fun a ↦ x (i, a) - x (j, a) := rfl
    rw [hsub]
    simpa [G.bearingWeight_apply_of_adj p hadj] using h i j
  · by_cases hadj : G.Adj i j
    · rw [G.bearingWeight_apply_of_adj p hadj]; exact h i j hadj
    · rw [G.bearingWeight_apply_of_not_adj p hadj, Matrix.zero_mulVec]

/-- A framework `(G, p)` is *infinitesimally bearing rigid* if adjacent vertices occupy distinct
positions (so every edge has a well-defined unit bearing vector) and the kernel of
`G.bearingLaplacian p` consists solely of trivial scaling-and-translation motions
`fun (i, a) ↦ s * p i a + c a`. -/
@[expose] def IsInfinitesimallyBearingRigid (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) : Prop :=
  (∀ i j, G.Adj i j → p i ≠ p j) ∧
    ∀ x : V × ι → ℝ,
      G.bearingLaplacian p *ᵥ x = 0 ↔ ∃ (s : ℝ) (c : ι → ℝ), ∀ i a, x (i, a) = s * p i a + c a

/-- Definitional unfolding lemma for `SimpleGraph.IsInfinitesimallyBearingRigid`. -/
theorem isInfinitesimallyBearingRigid_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) :
    G.IsInfinitesimallyBearingRigid p =
      ((∀ i j, G.Adj i j → p i ≠ p j) ∧
        ∀ x : V × ι → ℝ,
          G.bearingLaplacian p *ᵥ x = 0 ↔
            ∃ (s : ℝ) (c : ι → ℝ), ∀ i a, x (i, a) = s * p i a + c a) := rfl

/-- Characterization of `SimpleGraph.IsInfinitesimallyBearingRigid`. -/
theorem isInfinitesimallyBearingRigid_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) :
    G.IsInfinitesimallyBearingRigid p ↔
      (∀ i j, G.Adj i j → p i ≠ p j) ∧
        ∀ x : V × ι → ℝ,
          G.bearingLaplacian p *ᵥ x = 0 ↔
            ∃ (s : ℝ) (c : ι → ℝ), ∀ i a, x (i, a) = s * p i a + c a := Iff.rfl

/-- If `(G, p)` is infinitesimally bearing rigid, then any configuration `q` bearing equivalent to
`p` on `G` is bearing congruent to `p` on all distinct vertex pairs. -/
theorem IsInfinitesimallyBearingRigid.isBearingCongruent_of_isBearingEquivalent
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q : V → ι → ℝ}
    (hrigid : G.IsInfinitesimallyBearingRigid p) (heq : G.IsBearingEquivalent p q) :
    IsBearingCongruent p q := by
  let x : V × ι → ℝ := fun r ↦ q r.1 r.2
  obtain ⟨s, c, hsc⟩ := (hrigid.2 x).mp
    ((G.bearingLaplacian_mulVec_eq_zero_iff_isBearingEquivalent p x).mpr heq)
  intro i j _
  have hdiff : q i - q j = (-s) • (p j - p i) := funext fun a ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hsc i a, hsc j a]
  rw [hdiff, Matrix.mulVec_smul, Matrix.bearingProjMatrix_bearingVec_mulVec_self, smul_zero]

/-- The grounded bearing Laplacian obtained by deleting the block rows and columns indexed by an
anchor set `S : Set V`. -/
@[expose] noncomputable def groundedBearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (S : Set V) :
    Matrix ({i : V // i ∉ S} × ι) ({i : V // i ∉ S} × ι) ℝ :=
  (G.bearingLaplacian p).submatrix (fun r ↦ (r.1.1, r.2)) (fun r ↦ (r.1.1, r.2))

/-- Definitional unfolding lemma for `SimpleGraph.groundedBearingLaplacian`. -/
theorem groundedBearingLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (S : Set V) :
    G.groundedBearingLaplacian p S =
      (G.bearingLaplacian p).submatrix (fun r ↦ (r.1.1, r.2)) (fun r ↦ (r.1.1, r.2)) := rfl

/-- Entrywise evaluation of `SimpleGraph.groundedBearingLaplacian`. -/
@[simp] theorem groundedBearingLaplacian_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (S : Set V) (r₁ r₂ : {i : V // i ∉ S} × ι) :
    G.groundedBearingLaplacian p S r₁ r₂ =
      G.bearingLaplacian p (r₁.1.1, r₁.2) (r₂.1.1, r₂.2) := rfl

/-- The grounded bearing Laplacian is symmetric. -/
theorem isSymm_groundedBearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (S : Set V) : (G.groundedBearingLaplacian p S).IsSymm := by
  ext r₁ r₂
  simpa [groundedBearingLaplacian_apply, Matrix.transpose_apply] using
    congr_fun (congr_fun (G.isSymm_bearingLaplacian p).eq (r₁.1.1, r₁.2)) (r₂.1.1, r₂.2)

/-- Hermitian formulation of symmetry for the real grounded bearing Laplacian. -/
theorem isHermitian_groundedBearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (S : Set V) : (G.groundedBearingLaplacian p S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_groundedBearingLaplacian p S)

/-- The grounded bearing Laplacian is positive semidefinite. -/
theorem posSemidef_groundedBearingLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ι → ℝ) (S : Set V) : (G.groundedBearingLaplacian p S).PosSemidef :=
  (G.posSemidef_bearingLaplacian p).submatrix (fun r : {i : V // i ∉ S} × ι ↦ (r.1.1, r.2))

/-- Grounding an infinitesimally bearing rigid framework at an anchor set `S` containing two
vertices with distinct positions yields a positive-definite grounded bearing Laplacian. -/
theorem posDef_groundedBearingLaplacian_of_two_anchors (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ι → ℝ} {S : Set V} {u v : V} (hrigid : G.IsInfinitesimallyBearingRigid p)
    (hu : u ∈ S) (hv : v ∈ S) (huv : p u ≠ p v) :
    (G.groundedBearingLaplacian p S).PosDef := by
  classical
  let _ : Fintype {i : V // i ∉ S} := Subtype.fintype (fun i : V ↦ i ∉ S)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (G.isHermitian_groundedBearingLaplacian p S) fun y hy ↦ ?_
  let x : V × ι → ℝ := fun r ↦ if h : r.1 ∈ S then 0 else y (⟨r.1, h⟩, r.2)
  have hsum : ∀ f : V × ι → ℝ, (∀ i ∈ S, ∀ a, f (i, a) = 0) →
      ∑ r : V × ι, f r = ∑ r : {i : V // i ∉ S} × ι, f (r.1.1, r.2) := by
    intro f hf
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc
      ∑ i : V, ∑ a : ι, f (i, a)
          = ∑ i ∈ Finset.univ.filter (fun i : V ↦ i ∉ S), ∑ a : ι, f (i, a) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i ∈ S <;> simp [hi, hf]
      _ = ∑ i : {i : V // i ∉ S}, ∑ a : ι, f (i.1, a) :=
            Finset.sum_subtype (Finset.univ.filter fun i : V ↦ i ∉ S)
              (fun i ↦ by simp) (fun i ↦ ∑ a : ι, f (i, a))
  have hquad : y ⬝ᵥ (G.groundedBearingLaplacian p S *ᵥ y) = x ⬝ᵥ (G.bearingLaplacian p *ᵥ x) := by
    rw [dotProduct, dotProduct]
    symm
    refine (hsum _ fun i hi a ↦ by simp [x, hi]).trans (Finset.sum_congr rfl fun r₁ _ ↦ ?_)
    have hx₁ : x (r₁.1.1, r₁.2) = y r₁ := by simp [x, r₁.1.2]
    rw [hx₁, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    congr 1
    refine (hsum _ fun j hj b ↦ by simp [x, hj]).trans (Finset.sum_congr rfl fun r₂ _ ↦ ?_)
    have hx₂ : x (r₂.1.1, r₂.2) = y r₂ := by simp [x, r₂.1.2]
    rw [hx₂, groundedBearingLaplacian_apply]
  rw [star_trivial, hquad]
  have hpsd := G.posSemidef_bearingLaplacian p
  have hnn : 0 ≤ x ⬝ᵥ (G.bearingLaplacian p *ᵥ x) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hy ?_)
  have hker : G.bearingLaplacian p *ᵥ x = 0 :=
    (hpsd.dotProduct_mulVec_zero_iff (x := x)).mp (by simpa [star_trivial] using h0)
  obtain ⟨s, c, hsc⟩ := (hrigid.2 x).mp hker
  have hsu : ∀ a, s * p u a + c a = 0 := fun a ↦ by
    have h := hsc u a; simp [x, hu] at h; exact h.symm
  have hsv : ∀ a, s * p v a + c a = 0 := fun a ↦ by
    have h := hsc v a; simp [x, hv] at h; exact h.symm
  have hs0 : s = 0 := by
    by_contra hs
    apply huv
    funext a
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith [hsu a, hsv a] :
      s * (p u a - p v a) = 0)).resolve_left hs)
  have hc0 : ∀ a, c a = 0 := fun a ↦ by simpa [hs0] using hsu a
  funext ⟨⟨i, hi⟩, a⟩
  simpa [x, hi, hs0, hc0 a] using hsc i a

end Rigidity

/-! ### Concrete Non-Degenerate Witnesses on `Fin 3` in `ℝ²` -/

/-- A non-collinear triangle configuration on `Fin 3` in `ℝ²`: `p 0 = (0, 0)`, `p 1 = (1, 0)`,
and `p 2 = (0, 1)`. -/
@[expose] def bearingTrianglePos : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]

/-- Definitional unfolding lemma for `SimpleGraph.bearingTrianglePos`. -/
theorem bearingTrianglePos_def : bearingTrianglePos = ![![0, 0], ![1, 0], ![0, 1]] := rfl

private theorem bearingProjMatrix_bearingVec_ker_eq {v w : Fin 2 → ℝ}
    (h : Matrix.bearingProjMatrix (Matrix.bearingVec v) *ᵥ w = 0) (hv : v ≠ 0) :
    ∃ r : ℝ, w = r • v := by
  obtain ⟨t, ht⟩ := (Matrix.bearingProjMatrix_mulVec_eq_zero_iff
    (Matrix.dotProduct_bearingVec_self_of_ne_zero hv) w).mp h
  exact ⟨t * (Real.sqrt (v ⬝ᵥ v))⁻¹, by simpa [Matrix.bearingVec_def, smul_smul] using ht⟩

/-- The complete graph `⊤` on `Fin 3` at `bearingTrianglePos` is infinitesimally bearing rigid. -/
theorem isInfinitesimallyBearingRigid_top_bearingTrianglePos :
    (⊤ : SimpleGraph (Fin 3)).IsInfinitesimallyBearingRigid bearingTrianglePos := by
  refine ⟨fun i j hij hEq ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 := congr_fun hEq 0; simp [bearingTrianglePos_def] at h0
    · have h1 := congr_fun hEq 1; simp [bearingTrianglePos_def] at h1
    · have h0 := congr_fun hEq 0; simp [bearingTrianglePos_def] at h0
    · exact hij rfl
    · have h0 := congr_fun hEq 0; simp [bearingTrianglePos_def] at h0
    · have h1 := congr_fun hEq 1; simp [bearingTrianglePos_def] at h1
    · have h0 := congr_fun hEq 0; simp [bearingTrianglePos_def] at h0
    · exact hij rfl
  · refine ⟨fun hker ↦ ?_, fun ⟨s, c, hsc⟩ ↦ ?_⟩
    · have heq :=
        ((⊤ : SimpleGraph (Fin 3)).bearingLaplacian_mulVec_eq_zero_iff_isBearingEquivalent
          bearingTrianglePos x).mp hker
      have h01 : bearingTrianglePos 1 - bearingTrianglePos 0 = ![(1 : ℝ), 0] :=
        funext fun a ↦ by fin_cases a <;> simp [bearingTrianglePos_def]
      have h02 : bearingTrianglePos 2 - bearingTrianglePos 0 = ![(0 : ℝ), 1] :=
        funext fun a ↦ by fin_cases a <;> simp [bearingTrianglePos_def]
      have h12 : bearingTrianglePos 2 - bearingTrianglePos 1 = ![(-1 : ℝ), 1] :=
        funext fun a ↦ by fin_cases a <;> simp [bearingTrianglePos_def]
      obtain ⟨r01, hr01⟩ := bearingProjMatrix_bearingVec_ker_eq
        (by simpa [h01] using heq 0 1 (by decide))
        (fun h ↦ by have := congr_fun h 0; norm_num at this)
      obtain ⟨r02, hr02⟩ := bearingProjMatrix_bearingVec_ker_eq
        (by simpa [h02] using heq 0 2 (by decide))
        (fun h ↦ by have := congr_fun h 1; norm_num at this)
      obtain ⟨r12, hr12⟩ := bearingProjMatrix_bearingVec_ker_eq
        (by simpa [h12] using heq 1 2 (by decide))
        (fun h ↦ by have := congr_fun h 1; norm_num at this)
      have eq01 : x (0, 1) - x (1, 1) = 0 := by simpa using congr_fun hr01 1
      have eq02 : x (0, 0) - x (2, 0) = 0 := by simpa using congr_fun hr02 0
      have eq12 : (x (1, 0) - x (2, 0)) + (x (1, 1) - x (2, 1)) = 0 := by
        have h0 := congr_fun hr12 0; have h1 := congr_fun hr12 1; simp at h0 h1; linarith
      refine ⟨x (1, 0) - x (0, 0), fun a ↦ x (0, a), fun i a ↦ ?_⟩
      fin_cases i <;> fin_cases a <;> simp [bearingTrianglePos_def] <;> linarith
    · have hx : x = fun r : Fin 3 × Fin 2 ↦ s * bearingTrianglePos r.1 r.2 + c r.2 :=
        funext fun ⟨i, a⟩ ↦ hsc i a
      rw [hx]
      exact (⊤ : SimpleGraph (Fin 3)).bearingLaplacian_mulVec_trivialMotion bearingTrianglePos s c

/-- Grounding the rigid triangle framework `(⊤, bearingTrianglePos)` at the anchor set `{0, 1}`
produces a positive-definite grounded bearing Laplacian. -/
theorem posDef_groundedBearingLaplacian_top_bearingTrianglePos :
    ((⊤ : SimpleGraph (Fin 3)).groundedBearingLaplacian
      bearingTrianglePos ({0, 1} : Set (Fin 3))).PosDef := by
  refine posDef_groundedBearingLaplacian_of_two_anchors
    (⊤ : SimpleGraph (Fin 3)) (u := 0) (v := 1)
    isInfinitesimallyBearingRigid_top_bearingTrianglePos (by simp) (by simp) ?_
  intro h
  have h0 := congr_fun h 0
  simp [bearingTrianglePos_def] at h0

/-- The `3`-vertex path graph on `Fin 3` with edges `0 ~ 1` and `1 ~ 2`. -/
@[expose] def bearingPath3Graph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Definitional unfolding lemma for `SimpleGraph.bearingPath3Graph`. -/
theorem bearingPath3Graph_def :
    bearingPath3Graph =
      { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
        loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩ } := rfl

/-- Adjacency characterization for `SimpleGraph.bearingPath3Graph`. -/
@[simp] theorem bearingPath3Graph_adj (i j : Fin 3) :
    bearingPath3Graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

/-- Decidability of adjacency for `SimpleGraph.bearingPath3Graph`. -/
instance instDecidableRelBearingPath3GraphAdj : DecidableRel bearingPath3Graph.Adj :=
  fun i j ↦ decidable_of_iff
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))
    (bearingPath3Graph_adj i j).symm

/-- Non-rigidity witness: removing edge `{0, 2}` from the triangle yields `bearingPath3Graph`,
which is not infinitesimally bearing rigid at `bearingTrianglePos`. -/
theorem not_isInfinitesimallyBearingRigid_bearingPath3Graph :
    ¬bearingPath3Graph.IsInfinitesimallyBearingRigid bearingTrianglePos := by
  intro hrigid
  let x : Fin 3 × Fin 2 → ℝ := fun r ↦ if r.1 = 0 ∧ r.2 = 0 then 1 else 0
  have hker : bearingPath3Graph.bearingLaplacian bearingTrianglePos *ᵥ x = 0 := by
    rw [bearingPath3Graph.bearingLaplacian_mulVec_eq_zero_iff_isBearingEquivalent]
    intro i j hadj
    rcases (bearingPath3Graph_adj i j).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · have hsub : (fun a ↦ x (0, a)) - (fun a ↦ x (1, a)) =
          bearingTrianglePos 1 - bearingTrianglePos 0 :=
        funext fun a ↦ by fin_cases a <;> simp [x, bearingTrianglePos_def]
      rw [hsub]; exact Matrix.bearingProjMatrix_bearingVec_mulVec_self _
    · have hsub : (fun a ↦ x (1, a)) - (fun a ↦ x (0, a)) =
          bearingTrianglePos 0 - bearingTrianglePos 1 :=
        funext fun a ↦ by fin_cases a <;> simp [x, bearingTrianglePos_def]
      rw [hsub]; exact Matrix.bearingProjMatrix_bearingVec_mulVec_self _
    · have hsub : (fun a ↦ x (1, a)) - (fun a ↦ x (2, a)) = 0 :=
        funext fun a ↦ by fin_cases a <;> simp [x]
      rw [hsub, Matrix.mulVec_zero]
    · have hsub : (fun a ↦ x (2, a)) - (fun a ↦ x (1, a)) = 0 :=
        funext fun a ↦ by fin_cases a <;> simp [x]
      rw [hsub, Matrix.mulVec_zero]
  obtain ⟨s, c, hsc⟩ := (hrigid.2 x).mp hker
  have h00 := hsc 0 0; have h20 := hsc 2 0
  simp [x, bearingTrianglePos_def] at h00 h20
  linarith

end

end SimpleGraph
