module

public import PaperLib.NumericalAnalysis.FiniteElement.Piola
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import PaperLib.NumericalAnalysis.HybridHighOrder.Mesh
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# 3D Polynomial Differential Operators, Shifted Koszul Complex, and Piola Equivariance

This module develops the three-dimensional polynomial de Rham complex, shifted Koszul operators
centered at $x_0 \in \mathbb{R}^3$, the Koszul direct-sum decomposition of local $\mathrm{BDM}_k$
polynomial vector fields, an abstract recovery norm-equivalence inequality for direct-sum
decompositions in finite-dimensional inner product spaces, and covariant Piola equivariance of
shifted Koszul fields under affine transformations, all proved under standard Lean axioms.

## Main declarations

* Differential operators and exact sequence: `HybridHighOrder.cross3`,
  `HybridHighOrder.polyGrad3`, `HybridHighOrder.polyCurl3`, `HybridHighOrder.polyDiv3`,
  `HybridHighOrder.polyDiv3_eq_polyDiv`, `HybridHighOrder.polyCurl3_polyGrad3`,
  `HybridHighOrder.polyDiv3_polyCurl3`, `HybridHighOrder.polyGrad3_mem_localBDMSpace`,
  `HybridHighOrder.polyCurl3_mem_localBDMSpace_pred`, `HybridHighOrder.polyDiv3_mem_polySpace_pred`.
* Shifted Koszul operators and subspaces: `HybridHighOrder.shiftedCoord`,
  `HybridHighOrder.shiftedDot`, `HybridHighOrder.koszulCross`,
  `HybridHighOrder.koszulSubmodule`, `HybridHighOrder.gradPolySubmodule`,
  `HybridHighOrder.koszulSubmodule_le_localBDMSpace`,
  `HybridHighOrder.gradPolySubmodule_le_localBDMSpace`.
* Shifted homotopy identity, Koszul decomposition, and recovery inequality:
  `HybridHighOrder.polyCurl3_koszulCross_eq`,
  `HybridHighOrder.disjoint_ker_polyCurl3_koszulSubmodule`,
  `HybridHighOrder.injOn_polyCurl3_koszulSubmodule`,
  `HybridHighOrder.ker_polyCurl3_inf_localBDMSpace`,
  `HybridHighOrder.isCompl_gradPolySubmodule_koszulSubmodule`,
  `HybridHighOrder.gradPolySubmodule_sup_koszulSubmodule`,
  `HybridHighOrder.disjoint_gradPolySubmodule_koszulSubmodule`,
  `HybridHighOrder.map_polyCurl3_koszulSubmodule`,
  `HybridHighOrder.map_polyCurl3_koszulSubmodule_one`,
  `HybridHighOrder.polyCurl3_surjOn_localBDMSpace`,
  `HybridHighOrder.polyCurl3_surjOn_localBDMSpace_zero`,
  `HybridHighOrder.norm_le_of_isCompl_orthogProj`, `HybridHighOrder.norm_add_le_of_isCompl`.
* Matrix cross-product identity and covariant Piola equivariance:
  `HybridHighOrder.transpose_mulVec_cross_eq`, `HybridHighOrder.invTranspose_mulVec_cross_eq`,
  `HybridHighOrder.covariantPiolaPushforward_koszulField`,
  `HybridHighOrder.covariantPiolaPushforward_koszulField_contravariant`,
  `HybridHighOrder.covariantPiolaPushforward_refKoszulField`.
-/

public section

noncomputable section

open Module
open scoped Matrix

namespace HybridHighOrder

/-! ### 1. Three-Dimensional Cross Product and Polynomial Differential Operators -/

section DifferentialOperators

/-- Three-dimensional bilinear cross product on `Fin 3 → R` over any commutative ring `R`. -/
abbrev cross3 {R : Type*} [CommRing R] : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] Fin 3 → R :=
  crossProduct

/-- Definitional unfolding of `HybridHighOrder.cross3`. -/
theorem cross3_def {R : Type*} [CommRing R] (y z : Fin 3 → R) :
    cross3 y z = ![y 1 * z 2 - y 2 * z 1, y 2 * z 0 - y 0 * z 2, y 0 * z 1 - y 1 * z 0] := rfl

/-- Three-dimensional polynomial gradient `p ↦ (∂₀ p, ∂₁ p, ∂₂ p)` on `MvPolynomial (Fin 3) ℝ`. -/
def polyGrad3 : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun p i := MvPolynomial.pderiv i p
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

/-- Definitional unfolding of `HybridHighOrder.polyGrad3`. -/
theorem polyGrad3_def (p : MvPolynomial (Fin 3) ℝ) :
    polyGrad3 p = fun i ↦ MvPolynomial.pderiv i p := by dsimp [polyGrad3]

@[simp, grind =]
theorem polyGrad3_apply (p : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    polyGrad3 p i = MvPolynomial.pderiv i p := by dsimp [polyGrad3]

/-- Three-dimensional polynomial curl
`v ↦ (∂₁ v₂ - ∂₂ v₁, ∂₂ v₀ - ∂₀ v₂, ∂₀ v₁ - ∂₁ v₀)` on `Fin 3 → MvPolynomial (Fin 3) ℝ`. -/
def polyCurl3 : (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun v := ![MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1),
    MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2),
    MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0)]
  map_add' _ _ := by ext i; fin_cases i <;> simp [sub_add_sub_comm]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [smul_sub]

/-- Definitional unfolding of `HybridHighOrder.polyCurl3`. -/
theorem polyCurl3_def (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl3 v = ![MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1),
      MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2),
      MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0)] := by dsimp [polyCurl3]

@[simp, grind =]
theorem polyCurl3_apply (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl3 v = ![MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1),
      MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2),
      MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0)] := by dsimp [polyCurl3]

/-- Zeroth coordinate of `polyCurl3 v`. -/
theorem polyCurl3_apply_zero (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl3 v 0 = MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1) := by
  dsimp [polyCurl3]

/-- First coordinate of `polyCurl3 v`. -/
theorem polyCurl3_apply_one (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl3 v 1 = MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2) := by
  dsimp [polyCurl3]

/-- Second coordinate of `polyCurl3 v`. -/
theorem polyCurl3_apply_two (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl3 v 2 = MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0) := by
  dsimp [polyCurl3]

/-- Three-dimensional polynomial divergence `v ↦ ∑ i : Fin 3, ∂_i (v i)`. -/
def polyDiv3 : (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun v := ∑ i : Fin 3, MvPolynomial.pderiv i (v i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (MvPolynomial.pderiv i).map_smul c (v i)

/-- Definitional unfolding of `HybridHighOrder.polyDiv3`. -/
theorem polyDiv3_def (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyDiv3 v = ∑ i : Fin 3, MvPolynomial.pderiv i (v i) := by dsimp [polyDiv3]

@[simp, grind =]
theorem polyDiv3_apply (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyDiv3 v = ∑ i : Fin 3, MvPolynomial.pderiv i (v i) := by dsimp [polyDiv3]

/-- `HybridHighOrder.polyDiv3` coincides with `FiniteElement.polyDiv` in dimension `3`. -/
theorem polyDiv3_eq_polyDiv : polyDiv3 = FiniteElement.polyDiv (d := 3) := by
  ext v; simp [polyDiv3_apply]

/-- Expanded three-term sum formula for `polyDiv3 v`. -/
theorem polyDiv3_apply_eq_add (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyDiv3 v =
      MvPolynomial.pderiv 0 (v 0) + MvPolynomial.pderiv 1 (v 1) + MvPolynomial.pderiv 2 (v 2) := by
  simp [polyDiv3_apply, Fin.sum_univ_three, add_assoc]

/-- Exactness of the polynomial de Rham complex at 1-forms: `curl (grad p) = 0`. -/
theorem polyCurl3_polyGrad3 (p : MvPolynomial (Fin 3) ℝ) : polyCurl3 (polyGrad3 p) = 0 := by
  ext i; fin_cases i <;> simp [polyCurl3_apply, polyGrad3_apply, MvPolynomial.pderiv_comm]

/-- Exactness of the polynomial de Rham complex at 2-forms: `div (curl v) = 0`. -/
theorem polyDiv3_polyCurl3 (v : Fin 3 → MvPolynomial (Fin 3) ℝ) : polyDiv3 (polyCurl3 v) = 0 := by
  rw [polyDiv3_apply_eq_add, polyCurl3_apply_zero, polyCurl3_apply_one, polyCurl3_apply_two]
  simp only [map_sub]
  rw [MvPolynomial.pderiv_comm 0 1, MvPolynomial.pderiv_comm 0 2, MvPolynomial.pderiv_comm 1 2]
  ring

/-- The gradient of `p ∈ polySpace 3 k` lies in `FiniteElement.localBDMSpace 3 (k - 1)`. -/
theorem polyGrad3_mem_localBDMSpace_pred {k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ polySpace 3 k) : polyGrad3 p ∈ FiniteElement.localBDMSpace 3 (k - 1) := by
  have hv : (fun _ : Fin 3 ↦ p) ∈ FiniteElement.localBDMSpace 3 k :=
    FiniteElement.mem_localBDMSpace_iff.mpr fun _ ↦ mem_polySpace_iff.mp hp
  exact FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
      (FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hv i i)

/-- The gradient of `p ∈ polySpace 3 (k + 1)` lies in `FiniteElement.localBDMSpace 3 k`. -/
theorem polyGrad3_mem_localBDMSpace {k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ polySpace 3 (k + 1)) : polyGrad3 p ∈ FiniteElement.localBDMSpace 3 k :=
  polyGrad3_mem_localBDMSpace_pred hp

/-- The curl of `v ∈ FiniteElement.localBDMSpace 3 k` lies in
`FiniteElement.localBDMSpace 3 (k - 1)`. -/
theorem polyCurl3_mem_localBDMSpace_pred {k : ℕ} {v : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hv : v ∈ FiniteElement.localBDMSpace 3 k) :
    polyCurl3 v ∈ FiniteElement.localBDMSpace 3 (k - 1) := by
  refine FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦ ?_
  fin_cases i <;> exact (MvPolynomial.mem_restrictTotalDegree _ _ _).mp (Submodule.sub_mem _
    (FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hv _ _)
    (FiniteElement.pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hv _ _))

/-- The divergence of `v ∈ FiniteElement.localBDMSpace 3 k` lies in `polySpace 3 (k - 1)`. -/
theorem polyDiv3_mem_polySpace_pred {k : ℕ} {v : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hv : v ∈ FiniteElement.localBDMSpace 3 k) : polyDiv3 v ∈ polySpace 3 (k - 1) :=
  FiniteElement.polyDiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace hv

end DifferentialOperators

/-! ### 2. Shifted 3D Koszul Operator and Polynomial Submodules -/

section KoszulOperators

/-- Shifted coordinate polynomial `X i - C (x₀ i)` centered at `x₀ : Fin 3 → ℝ`. -/
def shiftedCoord (x₀ : Fin 3 → ℝ) (i : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X i - MvPolynomial.C (x₀ i)

/-- Definitional unfolding of `HybridHighOrder.shiftedCoord`. -/
theorem shiftedCoord_def (x₀ : Fin 3 → ℝ) (i : Fin 3) :
    shiftedCoord x₀ i = MvPolynomial.X i - MvPolynomial.C (x₀ i) := by dsimp [shiftedCoord]

@[simp, grind =]
theorem shiftedCoord_apply (x₀ : Fin 3 → ℝ) (i : Fin 3) :
    shiftedCoord x₀ i = MvPolynomial.X i - MvPolynomial.C (x₀ i) := by dsimp [shiftedCoord]

/-- Shifted radial dot-product contraction `q ↦ ∑ i : Fin 3, (X i - C (x₀ i)) * q i`. -/
def shiftedDot (x₀ : Fin 3 → ℝ) :
    (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun q := ∑ i : Fin 3, shiftedCoord x₀ i * q i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c q := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← MvPolynomial.C_mul', ← MvPolynomial.C_mul']; ring

/-- Definitional unfolding of `HybridHighOrder.shiftedDot`. -/
theorem shiftedDot_def (x₀ : Fin 3 → ℝ) (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    shiftedDot x₀ q = ∑ i : Fin 3, shiftedCoord x₀ i * q i := by dsimp [shiftedDot]

@[simp, grind =]
theorem shiftedDot_apply (x₀ : Fin 3 → ℝ) (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    shiftedDot x₀ q = ∑ i : Fin 3, shiftedCoord x₀ i * q i := by dsimp [shiftedDot]

/-- Shifted three-dimensional Koszul cross-product operator `q ↦ (x - x₀) × q` at `x₀`. -/
def koszulCross (x₀ : Fin 3 → ℝ) :
    (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  (cross3 (shiftedCoord x₀)).restrictScalars ℝ

/-- Definitional unfolding of `HybridHighOrder.koszulCross`. -/
theorem koszulCross_def (x₀ : Fin 3 → ℝ) (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    koszulCross x₀ q = cross3 (shiftedCoord x₀) q := by dsimp [koszulCross]

@[simp, grind =]
theorem koszulCross_apply (x₀ : Fin 3 → ℝ) (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    koszulCross x₀ q = cross3 (shiftedCoord x₀) q := by dsimp [koszulCross]

/-- Polynomial scalar homogeneity of `koszulCross x₀` with respect to scalar polynomials `f`. -/
theorem koszulCross_smul_poly (x₀ : Fin 3 → ℝ) (f : MvPolynomial (Fin 3) ℝ)
    (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    koszulCross x₀ (f • q) = f • koszulCross x₀ q :=
  map_smul (cross3 (shiftedCoord x₀)) f q

/-- Annihilation of shifted radial multiples `(x - x₀) * f` by `koszulCross x₀`. -/
theorem koszulCross_shiftedCoord_mul (x₀ : Fin 3 → ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    koszulCross x₀ (fun i ↦ shiftedCoord x₀ i * f) = 0 := by
  have hmul : (fun i ↦ shiftedCoord x₀ i * f) = f • shiftedCoord x₀ := by
    ext i; simp [smul_eq_mul, mul_comm]
  rw [hmul, koszulCross_smul_poly, koszulCross_apply, cross_self, smul_zero]

/-- Shifted Koszul polynomial submodule `κ_{x₀, k} ⊆ [ℙ_3^k]^3` (`⊥` for `k = 0`,
`(x - x₀) × [ℙ_3^{k-1}]^3` for `k ≥ 1`). -/
def koszulSubmodule (x₀ : Fin 3 → ℝ) : ℕ → Submodule ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ)
  | 0 => ⊥
  | k + 1 => (FiniteElement.localBDMSpace 3 k).map (koszulCross x₀)

@[simp, grind =]
theorem koszulSubmodule_zero (x₀ : Fin 3 → ℝ) : koszulSubmodule x₀ 0 = ⊥ := by
  dsimp [koszulSubmodule]

@[simp, grind =]
theorem koszulSubmodule_succ (x₀ : Fin 3 → ℝ) (k : ℕ) :
    koszulSubmodule x₀ (k + 1) = (FiniteElement.localBDMSpace 3 k).map (koszulCross x₀) := by
  dsimp [koszulSubmodule]

/-- Characterization of `koszulSubmodule x₀ k` for `1 ≤ k`. -/
theorem koszulSubmodule_eq_map_of_pos (x₀ : Fin 3 → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    koszulSubmodule x₀ k = (FiniteElement.localBDMSpace 3 (k - 1)).map (koszulCross x₀) := by
  cases k with | zero => omega | succ k => simp

/-- Membership characterization for `koszulSubmodule x₀ (k + 1)`. -/
theorem mem_koszulSubmodule_succ_iff {x₀ : Fin 3 → ℝ} {k : ℕ}
    {v : Fin 3 → MvPolynomial (Fin 3) ℝ} :
    v ∈ koszulSubmodule x₀ (k + 1) ↔
      ∃ q ∈ FiniteElement.localBDMSpace 3 k, koszulCross x₀ q = v := by
  rw [koszulSubmodule_succ]; exact Submodule.mem_map

/-- Polynomial gradient submodule `∇(ℙ_3^{k+1}) ⊆ [ℙ_3^k]^3`. -/
def gradPolySubmodule (k : ℕ) : Submodule ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  (polySpace 3 (k + 1)).map polyGrad3

/-- Definitional unfolding of `HybridHighOrder.gradPolySubmodule`. -/
theorem gradPolySubmodule_def (k : ℕ) :
    gradPolySubmodule k = (polySpace 3 (k + 1)).map polyGrad3 := by dsimp [gradPolySubmodule]

/-- Membership characterization for `gradPolySubmodule k`. -/
theorem mem_gradPolySubmodule_iff {k : ℕ} {v : Fin 3 → MvPolynomial (Fin 3) ℝ} :
    v ∈ gradPolySubmodule k ↔ ∃ p ∈ polySpace 3 (k + 1), polyGrad3 p = v := by
  rw [gradPolySubmodule_def]; exact Submodule.mem_map

private lemma totalDegree_shiftedCoord_le (x₀ : Fin 3 → ℝ) (i : Fin 3) :
    (shiftedCoord x₀ i).totalDegree ≤ 1 := by
  rw [shiftedCoord_def, ← MvPolynomial.mem_restrictTotalDegree]
  refine Submodule.sub_mem _ ?_ ?_
  · rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
  · rw [MvPolynomial.mem_restrictTotalDegree]; simp

private lemma totalDegree_shiftedCoord_mul_le (x₀ : Fin 3 → ℝ) (i : Fin 3)
    {g : MvPolynomial (Fin 3) ℝ} {k : ℕ} (hg : g.totalDegree ≤ k) :
    (shiftedCoord x₀ i * g).totalDegree ≤ k + 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by linarith [totalDegree_shiftedCoord_le x₀ i])

/-- Every shifted Koszul field of degree `k` lies in `FiniteElement.localBDMSpace 3 k`. -/
theorem koszulSubmodule_le_localBDMSpace (x₀ : Fin 3 → ℝ) (k : ℕ) :
    koszulSubmodule x₀ k ≤ FiniteElement.localBDMSpace 3 k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [koszulSubmodule_succ]
    refine Submodule.map_le_iff_le_comap.mpr fun q hq ↦ ?_
    have hq_deg := FiniteElement.mem_localBDMSpace_iff.mp hq
    refine FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦ ?_
    rw [← MvPolynomial.mem_restrictTotalDegree]
    fin_cases i <;> exact Submodule.sub_mem _
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (totalDegree_shiftedCoord_mul_le x₀ _ (hq_deg _)))
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (totalDegree_shiftedCoord_mul_le x₀ _ (hq_deg _)))

/-- Every polynomial gradient field in `gradPolySubmodule k` lies in
`FiniteElement.localBDMSpace 3 k`. -/
theorem gradPolySubmodule_le_localBDMSpace (k : ℕ) :
    gradPolySubmodule k ≤ FiniteElement.localBDMSpace 3 k := by
  rw [gradPolySubmodule_def]
  exact Submodule.map_le_iff_le_comap.mpr fun _ hp ↦ polyGrad3_mem_localBDMSpace hp

end KoszulOperators

/-! ### 3. Shifted Homotopy Identity, Koszul Decomposition, and Norm Equivalence -/

section KoszulDecomposition

/-- **Shifted 3D polynomial homotopy identity**: for any center `x₀ : Fin 3 → ℝ` and any vector
polynomial `q : Fin 3 → MvPolynomial (Fin 3) ℝ`,
`curl ((x - x₀) × q) = (x - x₀) × curl q + (x - x₀) (div q) - grad ((x - x₀) · q) - q`. -/
theorem polyCurl3_koszulCross_eq (x₀ : Fin 3 → ℝ) (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl3 (koszulCross x₀ q) =
      koszulCross x₀ (polyCurl3 q) +
        (fun i : Fin 3 ↦ shiftedCoord x₀ i * polyDiv3 q) -
        polyGrad3 (shiftedDot x₀ q) - q := by
  funext i; dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [polyCurl3_apply, koszulCross_apply, koszulCross_apply, polyDiv3_apply_eq_add,
    polyGrad3_apply, shiftedDot_apply]
  fin_cases i <;> · simp [cross_apply, shiftedCoord_apply, Fin.sum_univ_three]; ring

private def polyShiftAlgEquiv (x₀ : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (shiftedCoord x₀)) (MvPolynomial.aeval (shiftedCoord (-x₀)))
    (MvPolynomial.algHom_ext fun i ↦ by simp [shiftedCoord_apply, sub_eq_add_neg])
    (MvPolynomial.algHom_ext fun i ↦ by simp [shiftedCoord_apply, sub_eq_add_neg])

private lemma polyShiftAlgEquiv_X (x₀ : Fin 3 → ℝ) (i : Fin 3) :
    polyShiftAlgEquiv x₀ (MvPolynomial.X i) = shiftedCoord x₀ i := by
  simp [polyShiftAlgEquiv, shiftedCoord_apply]

private lemma pderiv_polyShiftAlgEquiv (x₀ : Fin 3 → ℝ) (i : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.pderiv i (polyShiftAlgEquiv x₀ p) =
      polyShiftAlgEquiv x₀ (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyShiftAlgEquiv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, polyShiftAlgEquiv_X, shiftedCoord_apply, MvPolynomial.pderiv_mul, map_sub,
      MvPolynomial.pderiv_C, sub_zero, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul,
      polyShiftAlgEquiv_X, shiftedCoord_apply, hp]
    by_cases hji : j = i
    · subst hji; simp
    · simp [MvPolynomial.pderiv_X_of_ne hji]

private lemma polyShiftAlgEquiv_mem_polySpace_iff (x₀ : Fin 3 → ℝ) (k : ℕ)
    (p : MvPolynomial (Fin 3) ℝ) :
    polyShiftAlgEquiv x₀ p ∈ polySpace 3 k ↔ p ∈ polySpace 3 k := by
  constructor
  · intro hp
    have hback := MvPolynomial.aeval_mem_restrictTotalDegree
      (totalDegree_shiftedCoord_le (-x₀)) hp
    have hinv : MvPolynomial.aeval (shiftedCoord (-x₀)) (polyShiftAlgEquiv x₀ p) = p :=
      (polyShiftAlgEquiv x₀).symm_apply_apply p
    rwa [hinv] at hback
  · exact MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_shiftedCoord_le x₀)

private def vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) :
    (Fin 3 → MvPolynomial (Fin 3) ℝ) ≃ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) :=
  LinearEquiv.piCongrRight fun _ ↦ (polyShiftAlgEquiv x₀).toLinearEquiv

private lemma polyGrad3_polyShiftAlgEquiv (x₀ : Fin 3 → ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    polyGrad3 (polyShiftAlgEquiv x₀ p) = vecPolyShiftEquiv x₀ (polyGrad3 p) :=
  funext fun i ↦ pderiv_polyShiftAlgEquiv x₀ i p

private lemma polyCurl3_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyCurl3 (vecPolyShiftEquiv x₀ v) = vecPolyShiftEquiv x₀ (polyCurl3 v) := by
  ext i; fin_cases i <;>
    simp [polyCurl3_apply, vecPolyShiftEquiv, pderiv_polyShiftAlgEquiv]

private lemma polyDiv3_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) (v : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    polyDiv3 (vecPolyShiftEquiv x₀ v) = polyShiftAlgEquiv x₀ (polyDiv3 v) := by
  simp [polyDiv3_apply, vecPolyShiftEquiv, pderiv_polyShiftAlgEquiv, map_sum]

private lemma koszulCross_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) (q : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    koszulCross x₀ (vecPolyShiftEquiv x₀ q) = vecPolyShiftEquiv x₀ (koszulCross 0 q) := by
  ext i; fin_cases i <;>
    simp [koszulCross_apply, cross_apply, vecPolyShiftEquiv, polyShiftAlgEquiv_X,
      shiftedCoord_apply]

private lemma map_localBDMSpace_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) (k : ℕ) :
    (FiniteElement.localBDMSpace 3 k).map (vecPolyShiftEquiv x₀).toLinearMap =
      FiniteElement.localBDMSpace 3 k := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, FiniteElement.mem_localBDMSpace_iff,
    ← mem_polySpace_iff]
  refine ⟨fun ⟨w, hw, h⟩ i ↦ h ▸ (polyShiftAlgEquiv_mem_polySpace_iff x₀ k (w i)).mpr (hw i),
    fun hv ↦ ⟨(vecPolyShiftEquiv x₀).symm v, fun i ↦ ?_, (vecPolyShiftEquiv x₀).apply_symm_apply v⟩⟩
  rw [← polyShiftAlgEquiv_mem_polySpace_iff x₀ k]
  exact (AlgEquiv.apply_symm_apply (polyShiftAlgEquiv x₀) (v i)).symm ▸ hv i

private lemma map_gradPolySubmodule_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) (k : ℕ) :
    (gradPolySubmodule k).map (vecPolyShiftEquiv x₀).toLinearMap = gradPolySubmodule k := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_gradPolySubmodule_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨polyShiftAlgEquiv x₀ p, (polyShiftAlgEquiv_mem_polySpace_iff x₀ (k + 1) p).mpr hp,
      polyGrad3_polyShiftAlgEquiv x₀ p⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨polyGrad3 ((polyShiftAlgEquiv x₀).symm p),
      ⟨(polyShiftAlgEquiv x₀).symm p, ?_, rfl⟩, ?_⟩
    · rwa [← polyShiftAlgEquiv_mem_polySpace_iff x₀ (k + 1), AlgEquiv.apply_symm_apply]
    · rw [← polyGrad3_polyShiftAlgEquiv, AlgEquiv.apply_symm_apply]

private lemma map_koszulSubmodule_zero_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) (k : ℕ) :
    (koszulSubmodule 0 k).map (vecPolyShiftEquiv x₀).toLinearMap = koszulSubmodule x₀ k := by
  cases k with
  | zero => simp
  | succ k =>
    ext v; simp only [koszulSubmodule_succ, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨vecPolyShiftEquiv x₀ q, ?_, koszulCross_vecPolyShiftEquiv x₀ q⟩
      rw [← map_localBDMSpace_vecPolyShiftEquiv x₀ k]; exact Submodule.mem_map_of_mem hq
    · rintro ⟨q, hq, rfl⟩
      rw [← map_localBDMSpace_vecPolyShiftEquiv x₀ k] at hq
      rcases Submodule.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      exact ⟨koszulCross 0 q₀, ⟨q₀, hq₀, rfl⟩, (koszulCross_vecPolyShiftEquiv x₀ q₀).symm⟩

private lemma map_ker_polyCurl3_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) :
    (LinearMap.ker polyCurl3).map (vecPolyShiftEquiv x₀).toLinearMap = LinearMap.ker polyCurl3 := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker]
  refine ⟨fun ⟨w, hw, h⟩ ↦ h ▸ by rw [polyCurl3_vecPolyShiftEquiv, hw, map_zero],
    fun hv ↦ ⟨(vecPolyShiftEquiv x₀).symm v, (vecPolyShiftEquiv x₀).injective ?_,
      (vecPolyShiftEquiv x₀).apply_symm_apply v⟩⟩
  rw [← polyCurl3_vecPolyShiftEquiv, (vecPolyShiftEquiv x₀).apply_symm_apply, hv, map_zero]

private lemma map_ker_polyDiv3_vecPolyShiftEquiv (x₀ : Fin 3 → ℝ) :
    (LinearMap.ker polyDiv3).map (vecPolyShiftEquiv x₀).toLinearMap = LinearMap.ker polyDiv3 := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_ker]
  refine ⟨fun ⟨w, hw, h⟩ ↦ h ▸ by rw [polyDiv3_vecPolyShiftEquiv, hw, map_zero],
    fun hv ↦ ⟨(vecPolyShiftEquiv x₀).symm v, (polyShiftAlgEquiv x₀).injective ?_,
      (vecPolyShiftEquiv x₀).apply_symm_apply v⟩⟩
  rw [← polyDiv3_vecPolyShiftEquiv, (vecPolyShiftEquiv x₀).apply_symm_apply, hv, map_zero]

private def vecHomogComp (m : ℕ) :
    (Fin 3 → MvPolynomial (Fin 3) ℝ) →ₗ[ℝ] (Fin 3 → MvPolynomial (Fin 3) ℝ) where
  toFun v i := MvPolynomial.homogeneousComponent m (v i)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

private def supTotalDegree (w : Fin 3 → MvPolynomial (Fin 3) ℝ) : ℕ :=
  Finset.univ.sup fun i : Fin 3 ↦ (w i).totalDegree

private lemma mem_localBDMSpace_supTotalDegree (w : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    w ∈ FiniteElement.localBDMSpace 3 (supTotalDegree w) :=
  FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦
    Finset.le_sup (f := fun j : Fin 3 ↦ (w j).totalDegree) (Finset.mem_univ i)

private lemma vecHomogComp_eq_zero_of_supTotalDegree_lt {w : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {m : ℕ} (hm : supTotalDegree w < m) : vecHomogComp m w = 0 :=
  funext fun i ↦ MvPolynomial.homogeneousComponent_eq_zero m (w i)
    ((FiniteElement.mem_localBDMSpace_iff.mp (mem_localBDMSpace_supTotalDegree w) i).trans_lt hm)

private lemma vecHomogComp_isHomogeneous (m : ℕ) (v : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (i : Fin 3) : (vecHomogComp m v i).IsHomogeneous m :=
  MvPolynomial.homogeneousComponent_isHomogeneous m (v i)

private lemma vecHomogComp_eq_of_isHomogeneous {m n : ℕ} {v : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hv : ∀ i : Fin 3, (v i).IsHomogeneous n) : vecHomogComp m v = if m = n then v else 0 := by
  ext i
  by_cases hmn : m = n
  · subst hmn; simp [vecHomogComp, MvPolynomial.homogeneousComponent_eq_self (hv i)]
  · simp [vecHomogComp, hmn, MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule n (v i)).mpr (hv i))]

private lemma sum_vecHomogComp_of_mem_localBDMSpace {k : ℕ}
    {v : Fin 3 → MvPolynomial (Fin 3) ℝ} (hv : v ∈ FiniteElement.localBDMSpace 3 k) :
    ∑ m ∈ Finset.range (k + 1), vecHomogComp m v = v := by
  ext i; simp only [Finset.sum_apply, vecHomogComp, LinearMap.coe_mk, AddHom.coe_mk]
  have hsub : Finset.range ((v i).totalDegree + 1) ⊆ Finset.range (k + 1) :=
    Finset.range_mono (Nat.succ_le_succ (FiniteElement.mem_localBDMSpace_iff.mp hv i))
  rw [← Finset.sum_subset hsub, MvPolynomial.sum_homogeneousComponent]
  intro m _ hm
  exact MvPolynomial.homogeneousComponent_eq_zero m (v i) (not_lt.mp (Finset.mem_range.not.mp hm))

private lemma vecHomogComp_mem_localBDMSpace {k : ℕ}
    {v : Fin 3 → MvPolynomial (Fin 3) ℝ} (hv : v ∈ FiniteElement.localBDMSpace 3 k) (m : ℕ) :
    vecHomogComp m v ∈ FiniteElement.localBDMSpace 3 k := by
  refine FiniteElement.mem_localBDMSpace_iff.mpr fun i ↦ ?_
  by_cases hmk : m ≤ k
  · exact (vecHomogComp_isHomogeneous m v i).totalDegree_le.trans hmk
  · push Not at hmk
    have hdeg : (v i).totalDegree < m := (FiniteElement.mem_localBDMSpace_iff.mp hv i).trans_lt hmk
    simp [vecHomogComp, MvPolynomial.homogeneousComponent_eq_zero m (v i) hdeg]

private lemma polyCurl3_koszulCross_zero_of_isHomogeneous {m : ℕ}
    {w : Fin 3 → MvPolynomial (Fin 3) ℝ} (hw : ∀ i : Fin 3, (w i).IsHomogeneous m) :
    polyCurl3 (koszulCross 0 w) =
      -((m + 2 : ℕ) : ℝ) • w + fun j : Fin 3 ↦ MvPolynomial.X j * polyDiv3 w := by
  funext j
  have hcoord : polyCurl3 (koszulCross 0 w) j = -(2 * w j) + MvPolynomial.X j * polyDiv3 w -
      ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i (w j) := by
    fin_cases j <;>
      · simp [polyCurl3_apply, koszulCross_apply, cross_apply, shiftedCoord_apply,
          Fin.sum_univ_three]; ring
  rw [hcoord, (hw j).sum_X_mul_pderiv, Pi.add_apply, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
  simp only [Nat.cast_add, Nat.cast_ofNat, map_neg, map_add, map_natCast, map_ofNat, nsmul_eq_mul]
  ring

private lemma isHomogeneous_polyCurl3_koszulCross_zero {m : ℕ}
    {w : Fin 3 → MvPolynomial (Fin 3) ℝ} (hw : ∀ i : Fin 3, (w i).IsHomogeneous m) (j : Fin 3) :
    (polyCurl3 (koszulCross 0 w) j).IsHomogeneous m := by
  have hk : ∀ i : Fin 3, (koszulCross 0 w i).IsHomogeneous (m + 1) := fun i ↦ by
    fin_cases i <;>
      · simp only [koszulCross_apply, cross_apply, shiftedCoord_apply, Pi.zero_apply, map_zero,
          sub_zero]
        refine MvPolynomial.IsHomogeneous.sub ?_ ?_ <;>
          simpa [add_comm] using (MvPolynomial.isHomogeneous_X (R := ℝ) _).mul (hw _)
  fin_cases j <;> exact MvPolynomial.IsHomogeneous.sub (hk _).pderiv (hk _).pderiv

private lemma isHomogeneous_polyCurl3 {m : ℕ} {w : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hw : ∀ i : Fin 3, (w i).IsHomogeneous m) (j : Fin 3) :
    (polyCurl3 w j).IsHomogeneous (m - 1) := by
  fin_cases j <;> exact MvPolynomial.IsHomogeneous.sub (hw _).pderiv (hw _).pderiv

private lemma vecHomogComp_polyCurl3_koszulCross_zero (m : ℕ)
    (w : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    vecHomogComp m (polyCurl3 (koszulCross 0 w)) =
      polyCurl3 (koszulCross 0 (vecHomogComp m w)) := by
  have hL : vecHomogComp m (polyCurl3 (koszulCross 0 w)) =
      ∑ n ∈ Finset.range (supTotalDegree w + 1),
        vecHomogComp m (polyCurl3 (koszulCross 0 (vecHomogComp n w))) := by
    conv_lhs => rw [← sum_vecHomogComp_of_mem_localBDMSpace (mem_localBDMSpace_supTotalDegree w)]
    simp only [map_sum]
  rw [hL]
  by_cases hm : m ∈ Finset.range (supTotalDegree w + 1)
  · refine (Finset.sum_eq_single m (fun n _ hnm ↦ ?_) (fun h ↦ absurd hm h)).trans ?_
    · rw [vecHomogComp_eq_of_isHomogeneous
        (isHomogeneous_polyCurl3_koszulCross_zero (vecHomogComp_isHomogeneous n w)),
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnm]
    · rw [vecHomogComp_eq_of_isHomogeneous
        (isHomogeneous_polyCurl3_koszulCross_zero (vecHomogComp_isHomogeneous m w)),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hm_gt : supTotalDegree w < m := by rw [Finset.mem_range, not_lt] at hm; omega
    rw [Finset.sum_eq_zero, vecHomogComp_eq_zero_of_supTotalDegree_lt hm_gt]
    · funext j; fin_cases j <;> simp [polyCurl3_apply]
    · intro n hn
      have hnm : m ≠ n := fun h ↦ hm (h ▸ hn)
      rw [vecHomogComp_eq_of_isHomogeneous
        (isHomogeneous_polyCurl3_koszulCross_zero (vecHomogComp_isHomogeneous n w)),
        ite_eq_right_iff.mpr fun h ↦ absurd h hnm]

private lemma polyDiv3_vecHomogComp_eq_zero_of_polyDiv3_eq_zero
    {w : Fin 3 → MvPolynomial (Fin 3) ℝ} (hdiv : polyDiv3 w = 0) (m : ℕ) :
    polyDiv3 (vecHomogComp m w) = 0 := by
  cases m with
  | zero => rw [polyDiv3_apply_eq_add]; simp [vecHomogComp]
  | succ m =>
    have h0 : MvPolynomial.homogeneousComponent m (polyDiv3 w) = 0 := by simp [hdiv]
    conv_lhs at h0 =>
      rw [← sum_vecHomogComp_of_mem_localBDMSpace (mem_localBDMSpace_supTotalDegree w)]
    simp only [map_sum] at h0
    by_cases hm : m + 1 ∈ Finset.range (supTotalDegree w + 1)
    · rw [Finset.sum_eq_single (m + 1)] at h0
      · have hhom : (polyDiv3 (vecHomogComp (m + 1) w)).IsHomogeneous m := by
          simpa [polyDiv3_apply] using MvPolynomial.IsHomogeneous.sum _ _ _
            fun i _ ↦ (vecHomogComp_isHomogeneous (m + 1) w i).pderiv
        rwa [MvPolynomial.homogeneousComponent_eq_self hhom] at h0
      · intro n _ hnm
        cases n with
        | zero => simp [show polyDiv3 (vecHomogComp 0 w) = 0 by
            rw [polyDiv3_apply_eq_add]; simp [vecHomogComp]]
        | succ n =>
          have hhom : (polyDiv3 (vecHomogComp (n + 1) w)).IsHomogeneous n := by
            simpa [polyDiv3_apply] using MvPolynomial.IsHomogeneous.sum _ _ _
              fun i _ ↦ (vecHomogComp_isHomogeneous (n + 1) w i).pderiv
          rw [MvPolynomial.homogeneousComponent_of_mem
            ((MvPolynomial.mem_homogeneousSubmodule n _).mpr hhom),
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      · intro h; exact absurd hm h
    · have hm_gt : supTotalDegree w < m + 1 := by rw [Finset.mem_range, not_lt] at hm; omega
      simp [vecHomogComp_eq_zero_of_supTotalDegree_lt hm_gt]

private lemma polyCurl3_vecHomogComp_eq_zero_of_polyCurl3_eq_zero
    {u : Fin 3 → MvPolynomial (Fin 3) ℝ} (hcurl : polyCurl3 u = 0) (m : ℕ) :
    polyCurl3 (vecHomogComp m u) = 0 := by
  cases m with
  | zero => funext j; fin_cases j <;> simp [polyCurl3_apply, vecHomogComp]
  | succ m =>
    have h0 : vecHomogComp m (polyCurl3 u) = 0 := by simp [hcurl]
    conv_lhs at h0 =>
      rw [← sum_vecHomogComp_of_mem_localBDMSpace (mem_localBDMSpace_supTotalDegree u)]
    simp only [map_sum] at h0
    by_cases hm : m + 1 ∈ Finset.range (supTotalDegree u + 1)
    · rw [Finset.sum_eq_single (m + 1)] at h0
      · have hhom : ∀ j : Fin 3, (polyCurl3 (vecHomogComp (m + 1) u) j).IsHomogeneous m := by
          simpa using isHomogeneous_polyCurl3 (vecHomogComp_isHomogeneous (m + 1) u)
        rwa [vecHomogComp_eq_of_isHomogeneous hhom, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
      · intro n _ hnm
        cases n with
        | zero => simp [show polyCurl3 (vecHomogComp 0 u) = 0 by
            funext j; fin_cases j <;> simp [polyCurl3_apply, vecHomogComp]]
        | succ n =>
          rw [vecHomogComp_eq_of_isHomogeneous
            (isHomogeneous_polyCurl3 (vecHomogComp_isHomogeneous (n + 1) u)),
            Nat.add_sub_cancel, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      · intro h; exact absurd hm h
    · have hm_gt : supTotalDegree u < m + 1 := by rw [Finset.mem_range, not_lt] at hm; omega
      have hz := vecHomogComp_eq_zero_of_supTotalDegree_lt hm_gt
      funext j; fin_cases j <;> simp [polyCurl3_apply, hz]

private lemma disjoint_ker_polyCurl3_koszulSubmodule_zero (k : ℕ) :
    Disjoint (LinearMap.ker polyCurl3) (koszulSubmodule 0 k) := by
  rw [Submodule.disjoint_def]; intro v hv_ker hv_kos
  cases k with
  | zero => simpa using hv_kos
  | succ k =>
    rcases mem_koszulSubmodule_succ_iff.mp hv_kos with ⟨r, hr, rfl⟩
    rw [LinearMap.mem_ker] at hv_ker
    rw [← sum_vecHomogComp_of_mem_localBDMSpace hr, map_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm0 : polyCurl3 (koszulCross 0 (vecHomogComp m r)) = 0 := by
      rw [← vecHomogComp_polyCurl3_koszulCross_zero, hv_ker, map_zero]
    rw [polyCurl3_koszulCross_zero_of_isHomogeneous (vecHomogComp_isHomogeneous m r)] at hm0
    have hcoeff : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((m + 2 : ℕ) : ℝ) • vecHomogComp m r =
        fun j : Fin 3 ↦ MvPolynomial.X j * polyDiv3 (vecHomogComp m r) := by
      calc ((m + 2 : ℕ) : ℝ) • vecHomogComp m r
          = (-((m + 2 : ℕ) : ℝ) • vecHomogComp m r +
              fun j : Fin 3 ↦ MvPolynomial.X j * polyDiv3 (vecHomogComp m r)) +
            ((m + 2 : ℕ) : ℝ) • vecHomogComp m r := by rw [hm0, zero_add]
        _ = fun j : Fin 3 ↦ MvPolynomial.X j * polyDiv3 (vecHomogComp m r) := by
              rw [neg_smul, neg_add_cancel_comm]
    rw [show vecHomogComp m r = ((m + 2 : ℕ) : ℝ)⁻¹ •
        (fun j : Fin 3 ↦ MvPolynomial.X j * polyDiv3 (vecHomogComp m r)) by
      rw [← h1, inv_smul_smul₀ hcoeff], map_smul]
    have hrad : koszulCross 0
        (fun j : Fin 3 ↦ MvPolynomial.X j * polyDiv3 (vecHomogComp m r)) = 0 := by
      simpa [shiftedCoord_apply] using koszulCross_shiftedCoord_mul 0 (polyDiv3 (vecHomogComp m r))
    rw [hrad, smul_zero]

private lemma map_polyCurl3_koszulSubmodule_zero {k : ℕ} (hk : 1 ≤ k) :
    (koszulSubmodule 0 k).map polyCurl3 =
      FiniteElement.localBDMSpace 3 (k - 1) ⊓ LinearMap.ker polyDiv3 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, koszulSubmodule_succ]
  ext w; simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨polyCurl3_mem_localBDMSpace_pred
      (koszulSubmodule_le_localBDMSpace 0 (k' + 1) (Submodule.mem_map_of_mem hr)),
      polyDiv3_polyCurl3 _⟩
  · rintro ⟨hw_bdm, hw_div⟩
    let r : Fin 3 → MvPolynomial (Fin 3) ℝ :=
      ∑ m ∈ Finset.range (k' + 1), (-(((m + 2 : ℕ) : ℝ)⁻¹)) • vecHomogComp m w
    refine ⟨koszulCross 0 r, ⟨r, Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (vecHomogComp_mem_localBDMSpace hw_bdm m), rfl⟩, ?_⟩
    simp only [r, map_sum, map_smul]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_) |>.trans
      (sum_vecHomogComp_of_mem_localBDMSpace hw_bdm)
    rw [polyCurl3_koszulCross_zero_of_isHomogeneous (vecHomogComp_isHomogeneous m w),
      polyDiv3_vecHomogComp_eq_zero_of_polyDiv3_eq_zero hw_div m]
    have hcoeff : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [mul_zero, ← Pi.zero_def, add_zero, neg_smul, smul_neg, smul_smul, neg_mul,
      inv_mul_cancel₀ hcoeff, neg_neg, one_smul]

private lemma eq_polyGrad3_of_isHomogeneous_of_polyCurl3_eq_zero {m : ℕ}
    {u : Fin 3 → MvPolynomial (Fin 3) ℝ} (hu : ∀ i : Fin 3, (u i).IsHomogeneous m)
    (hcurl : polyCurl3 u = 0) :
    polyGrad3 (((m + 1 : ℕ) : ℝ)⁻¹ • shiftedDot 0 u) = u := by
  have hc0 : MvPolynomial.pderiv 1 (u 2) = MvPolynomial.pderiv 2 (u 1) :=
    sub_eq_zero.mp (congrFun hcurl 0)
  have hc1 : MvPolynomial.pderiv 2 (u 0) = MvPolynomial.pderiv 0 (u 2) :=
    sub_eq_zero.mp (congrFun hcurl 1)
  have hc2 : MvPolynomial.pderiv 0 (u 1) = MvPolynomial.pderiv 1 (u 0) :=
    sub_eq_zero.mp (congrFun hcurl 2)
  have hcoeff : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext j; rw [map_smul, Pi.smul_apply, polyGrad3_apply, shiftedDot_apply]
  have hderiv : MvPolynomial.pderiv j (∑ i : Fin 3, shiftedCoord 0 i * u i) =
      ((m + 1 : ℕ) : ℝ) • u j := by
    have heul := (hu j).sum_X_mul_pderiv
    rw [MvPolynomial.smul_eq_C_mul]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
    fin_cases j
    · simp [Fin.sum_univ_three, shiftedCoord_apply, Derivation.leibniz] at heul ⊢
      linear_combination heul + MvPolynomial.X 1 * hc2 - MvPolynomial.X 2 * hc1
    · simp [Fin.sum_univ_three, shiftedCoord_apply, Derivation.leibniz] at heul ⊢
      linear_combination heul - MvPolynomial.X 0 * hc2 + MvPolynomial.X 2 * hc0
    · simp [Fin.sum_univ_three, shiftedCoord_apply, Derivation.leibniz] at heul ⊢
      linear_combination heul + MvPolynomial.X 0 * hc1 - MvPolynomial.X 1 * hc0
  rw [hderiv, inv_smul_smul₀ hcoeff]

private lemma gradPolySubmodule_sup_koszulSubmodule_zero (k : ℕ) :
    gradPolySubmodule k ⊔ koszulSubmodule 0 k = FiniteElement.localBDMSpace 3 k := by
  apply le_antisymm
  · exact sup_le (gradPolySubmodule_le_localBDMSpace k) (koszulSubmodule_le_localBDMSpace 0 k)
  · intro v hv
    have hcurl_mem : polyCurl3 v ∈
        FiniteElement.localBDMSpace 3 (k - 1) ⊓ LinearMap.ker polyDiv3 :=
      ⟨polyCurl3_mem_localBDMSpace_pred hv, LinearMap.mem_ker.mpr (polyDiv3_polyCurl3 v)⟩
    have hex_z : ∃ z ∈ koszulSubmodule 0 k, polyCurl3 z = polyCurl3 v := by
      cases k with
      | zero =>
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          (Nat.eq_zero_of_le_zero (FiniteElement.mem_localBDMSpace_iff.mp hv 0))
        have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          (Nat.eq_zero_of_le_zero (FiniteElement.mem_localBDMSpace_iff.mp hv 1))
        have h2 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          (Nat.eq_zero_of_le_zero (FiniteElement.mem_localBDMSpace_iff.mp hv 2))
        ext j
        fin_cases j <;>
          · simp only [polyCurl3_apply, map_zero, Pi.zero_apply]
            rw [h0, h1, h2]
            simp
      | succ k =>
        rw [← map_polyCurl3_koszulSubmodule_zero (Nat.succ_pos k)] at hcurl_mem
        exact Submodule.mem_map.mp hcurl_mem
    rcases hex_z with ⟨z, hz_kos, hz_curl⟩
    set u : Fin 3 → MvPolynomial (Fin 3) ℝ := v - z
    have hu_bdm := Submodule.sub_mem _ hv (koszulSubmodule_le_localBDMSpace 0 k hz_kos)
    have hu_curl : polyCurl3 u = 0 := by simp [u, map_sub, hz_curl]
    let p : MvPolynomial (Fin 3) ℝ :=
      ∑ m ∈ Finset.range (k + 1), ((m + 1 : ℕ) : ℝ)⁻¹ • shiftedDot 0 (vecHomogComp m u)
    have hp_mem : p ∈ polySpace 3 (k + 1) := by
      refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
      rw [mem_polySpace_iff, shiftedDot_apply, Fin.sum_univ_three]
      have ht : ∀ i : Fin 3, (shiftedCoord 0 i * vecHomogComp m u i).totalDegree ≤ k + 1 :=
        fun i ↦ (totalDegree_shiftedCoord_mul_le 0 i
          ((vecHomogComp_isHomogeneous m u i).totalDegree_le)).trans
          (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (ht 0) (ht 1))) (ht 2))
    have hp_grad : polyGrad3 p = u := by
      simp only [p, map_sum]
      refine Finset.sum_congr rfl (fun m _ ↦
        eq_polyGrad3_of_isHomogeneous_of_polyCurl3_eq_zero (vecHomogComp_isHomogeneous m u)
          (polyCurl3_vecHomogComp_eq_zero_of_polyCurl3_eq_zero hu_curl m)) |>.trans
        (sum_vecHomogComp_of_mem_localBDMSpace hu_bdm)
    rw [show v = polyGrad3 p + z by simp [hp_grad, u], gradPolySubmodule_def]
    exact Submodule.add_mem_sup (Submodule.mem_map.mpr ⟨p, hp_mem, rfl⟩) hz_kos

/-- Disjointness of `LinearMap.ker polyCurl3` and `koszulSubmodule x₀ k` for any center
`x₀ : Fin 3 → ℝ` and degree `k : ℕ`. -/
theorem disjoint_ker_polyCurl3_koszulSubmodule (x₀ : Fin 3 → ℝ) (k : ℕ) :
    Disjoint (LinearMap.ker polyCurl3) (koszulSubmodule x₀ k) := by
  rw [← map_ker_polyCurl3_vecPolyShiftEquiv x₀, ← map_koszulSubmodule_zero_vecPolyShiftEquiv x₀ k]
  exact Submodule.disjoint_map (vecPolyShiftEquiv x₀).injective
    (disjoint_ker_polyCurl3_koszulSubmodule_zero k)

/-- Injectivity of `polyCurl3` restricted to `koszulSubmodule x₀ k`. -/
theorem injOn_polyCurl3_koszulSubmodule (x₀ : Fin 3 → ℝ) (k : ℕ) :
    Set.InjOn polyCurl3 (koszulSubmodule x₀ k) := by
  intro v₁ hv₁ v₂ hv₂ hEq
  have hsub : v₁ - v₂ ∈ LinearMap.ker polyCurl3 ⊓ koszulSubmodule x₀ k :=
    ⟨LinearMap.mem_ker.mpr (by rw [map_sub, hEq, sub_self]), Submodule.sub_mem _ hv₁ hv₂⟩
  rw [(disjoint_ker_polyCurl3_koszulSubmodule x₀ k).eq_bot, Submodule.mem_bot] at hsub
  exact sub_eq_zero.mp hsub

/-- Disjointness `Disjoint (gradPolySubmodule k) (koszulSubmodule x₀ k)`. -/
theorem disjoint_gradPolySubmodule_koszulSubmodule (x₀ : Fin 3 → ℝ) (k : ℕ) :
    Disjoint (gradPolySubmodule k) (koszulSubmodule x₀ k) := by
  refine (disjoint_ker_polyCurl3_koszulSubmodule x₀ k).mono_left fun v hv ↦ ?_
  rcases mem_gradPolySubmodule_iff.mp hv with ⟨p, _, rfl⟩
  exact LinearMap.mem_ker.mpr (polyCurl3_polyGrad3 p)

/-- Sum decomposition
`gradPolySubmodule k ⊔ koszulSubmodule x₀ k = FiniteElement.localBDMSpace 3 k`. -/
theorem gradPolySubmodule_sup_koszulSubmodule (x₀ : Fin 3 → ℝ) (k : ℕ) :
    gradPolySubmodule k ⊔ koszulSubmodule x₀ k = FiniteElement.localBDMSpace 3 k := by
  rw [← map_localBDMSpace_vecPolyShiftEquiv x₀ k, ← map_gradPolySubmodule_vecPolyShiftEquiv x₀ k,
    ← map_koszulSubmodule_zero_vecPolyShiftEquiv x₀ k, ← Submodule.map_sup,
    gradPolySubmodule_sup_koszulSubmodule_zero k]

/-- **Shifted Koszul direct-sum decomposition (Arnold 2018, Corollary 7.4)**: inside
`FiniteElement.localBDMSpace 3 k`, the polynomial gradient submodule `gradPolySubmodule k` and
the shifted Koszul submodule `koszulSubmodule x₀ k` are complementary (`IsCompl`). -/
theorem isCompl_gradPolySubmodule_koszulSubmodule (x₀ : Fin 3 → ℝ) (k : ℕ) :
    IsCompl
      ((gradPolySubmodule k).comap (FiniteElement.localBDMSpace 3 k).subtype)
      ((koszulSubmodule x₀ k).comap (FiniteElement.localBDMSpace 3 k).subtype) := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff_le_sup]
  refine ⟨fun v hv1 hv2 ↦ ?_, fun v _ ↦ ?_⟩
  · have hv_bot : v.1 ∈ gradPolySubmodule k ⊓ koszulSubmodule x₀ k := ⟨hv1, hv2⟩
    rw [(disjoint_gradPolySubmodule_koszulSubmodule x₀ k).eq_bot, Submodule.mem_bot] at hv_bot
    exact Subtype.ext hv_bot
  · have hv_mem : v.1 ∈ gradPolySubmodule k ⊔ koszulSubmodule x₀ k :=
      (gradPolySubmodule_sup_koszulSubmodule x₀ k).symm ▸ v.2
    rcases Submodule.mem_sup.mp hv_mem with ⟨g, hg, z, hz, hgz⟩
    rw [show v = ⟨g, gradPolySubmodule_le_localBDMSpace k hg⟩ +
        ⟨z, koszulSubmodule_le_localBDMSpace x₀ k hz⟩ from Subtype.ext hgz.symm]
    exact Submodule.add_mem_sup hg hz

/-- Exactness of `polyCurl3` on `FiniteElement.localBDMSpace 3 k`: a vector polynomial in
`FiniteElement.localBDMSpace 3 k` is curl-free iff it belongs to `gradPolySubmodule k`. -/
theorem ker_polyCurl3_inf_localBDMSpace (k : ℕ) :
    LinearMap.ker polyCurl3 ⊓ FiniteElement.localBDMSpace 3 k = gradPolySubmodule k := by
  apply le_antisymm
  · intro v ⟨hv_ker, hv_bdm⟩
    have hv_sup : v ∈ gradPolySubmodule k ⊔ koszulSubmodule 0 k :=
      (gradPolySubmodule_sup_koszulSubmodule 0 k).symm ▸ hv_bdm
    rcases Submodule.mem_sup.mp hv_sup with ⟨g, hg, z, hz, rfl⟩
    have hg_ker : g ∈ LinearMap.ker polyCurl3 := by
      rcases mem_gradPolySubmodule_iff.mp hg with ⟨p, _, rfl⟩
      exact LinearMap.mem_ker.mpr (polyCurl3_polyGrad3 p)
    have hz_both : z ∈ LinearMap.ker polyCurl3 ⊓ koszulSubmodule 0 k :=
      ⟨by simpa using Submodule.sub_mem _ hv_ker hg_ker, hz⟩
    rw [(disjoint_ker_polyCurl3_koszulSubmodule 0 k).eq_bot, Submodule.mem_bot] at hz_both
    simpa [hz_both] using hg
  · intro v hv
    refine ⟨?_, gradPolySubmodule_le_localBDMSpace k hv⟩
    rcases mem_gradPolySubmodule_iff.mp hv with ⟨p, _, rfl⟩
    exact LinearMap.mem_ker.mpr (polyCurl3_polyGrad3 p)

/-- Image of `koszulSubmodule x₀ k` under `polyCurl3` for `1 ≤ k`: `polyCurl3` maps
`koszulSubmodule x₀ k` bijectively onto the divergence-free subspace
`FiniteElement.localBDMSpace 3 (k - 1) ⊓ LinearMap.ker polyDiv3`. -/
theorem map_polyCurl3_koszulSubmodule (x₀ : Fin 3 → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (koszulSubmodule x₀ k).map polyCurl3 =
      FiniteElement.localBDMSpace 3 (k - 1) ⊓ LinearMap.ker polyDiv3 := by
  rw [← map_koszulSubmodule_zero_vecPolyShiftEquiv x₀ k, ← Submodule.map_comp]
  have hcomp : polyCurl3.comp (vecPolyShiftEquiv x₀).toLinearMap =
      (vecPolyShiftEquiv x₀).toLinearMap.comp polyCurl3 :=
    LinearMap.ext fun v ↦ polyCurl3_vecPolyShiftEquiv x₀ v
  rw [hcomp, Submodule.map_comp, map_polyCurl3_koszulSubmodule_zero hk,
    Submodule.map_inf (f := (vecPolyShiftEquiv x₀).toLinearMap) (vecPolyShiftEquiv x₀).injective,
    map_localBDMSpace_vecPolyShiftEquiv x₀ (k - 1), map_ker_polyDiv3_vecPolyShiftEquiv x₀]

/-- For `k = 1`, every element of `FiniteElement.localBDMSpace 3 0` is constant and hence
divergence-free, so `polyCurl3` maps `koszulSubmodule x₀ 1` onto all of
`FiniteElement.localBDMSpace 3 0`. -/
theorem map_polyCurl3_koszulSubmodule_one (x₀ : Fin 3 → ℝ) :
    (koszulSubmodule x₀ 1).map polyCurl3 = FiniteElement.localBDMSpace 3 0 := by
  rw [map_polyCurl3_koszulSubmodule x₀ le_rfl, inf_eq_left]
  intro v hv
  rw [LinearMap.mem_ker, polyDiv3_apply_eq_add]
  have h0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero (FiniteElement.mem_localBDMSpace_iff.mp hv 0))
  have h1 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero (FiniteElement.mem_localBDMSpace_iff.mp hv 1))
  have h2 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero (FiniteElement.mem_localBDMSpace_iff.mp hv 2))
  rw [h0, h1, h2]; simp

/-- Surjectivity of `polyCurl3` from `koszulSubmodule x₀ k` onto
`FiniteElement.localBDMSpace 3 (k - 1) ⊓ LinearMap.ker polyDiv3` for `1 ≤ k`. -/
theorem polyCurl3_surjOn_localBDMSpace (x₀ : Fin 3 → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Set.SurjOn polyCurl3 (koszulSubmodule x₀ k)
      ((FiniteElement.localBDMSpace 3 (k - 1) ⊓ LinearMap.ker polyDiv3 :
        Submodule ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ)) :
        Set (Fin 3 → MvPolynomial (Fin 3) ℝ)) := by
  intro w hw
  rcases Submodule.mem_map.mp ((map_polyCurl3_koszulSubmodule x₀ hk).symm ▸ hw) with ⟨v, hv, rfl⟩
  exact ⟨v, hv, rfl⟩

/-- Surjectivity of `polyCurl3` from `koszulSubmodule x₀ 1` onto
`FiniteElement.localBDMSpace 3 0`. -/
theorem polyCurl3_surjOn_localBDMSpace_zero (x₀ : Fin 3 → ℝ) :
    Set.SurjOn polyCurl3 (koszulSubmodule x₀ 1)
      ((FiniteElement.localBDMSpace 3 0 :
        Submodule ℝ (Fin 3 → MvPolynomial (Fin 3) ℝ)) :
        Set (Fin 3 → MvPolynomial (Fin 3) ℝ)) := by
  intro w hw
  rcases Submodule.mem_map.mp ((map_polyCurl3_koszulSubmodule_one x₀).symm ▸ hw) with ⟨v, hv, rfl⟩
  exact ⟨v, hv, rfl⟩

private lemma exists_norm_le_starProjection_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U W : Submodule ℝ E}
    (hDisj : Disjoint U W) :
    ∃ C > 0, ∀ u ∈ U, ∀ w ∈ W, ‖u‖ ≤ C * ‖Wᗮ.starProjection (u + w)‖ := by
  let projU : U →ₗ[ℝ] Wᗮ :=
    { toFun := fun u ↦ ⟨Wᗮ.starProjection u.1, Submodule.starProjection_apply_mem Wᗮ u.1⟩
      map_add' := fun u₁ u₂ ↦ by ext; exact map_add Wᗮ.starProjection u₁.1 u₂.1
      map_smul' := fun c u ↦ by ext; exact map_smul Wᗮ.starProjection c u.1 }
  have hInj : Function.Injective projU := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu; rw [LinearMap.mem_ker, Subtype.ext_iff] at hu
    have huW : u.1 ∈ W := by
      have horth : u.1 ∈ Wᗮᗮ := (Submodule.starProjection_apply_eq_zero_iff Wᗮ).mp hu
      rwa [Submodule.orthogonal_orthogonal] at horth
    have hbot : u.1 ∈ U ⊓ W := ⟨u.2, huW⟩
    rw [hDisj.eq_bot, Submodule.mem_bot] at hbot; exact Subtype.ext hbot
  let invU : LinearMap.range projU →L[ℝ] U :=
    (LinearEquiv.ofInjective projU hInj).symm.toContinuousLinearMap
  refine ⟨‖invU‖ + 1, by positivity, fun u hu w hw ↦ ?_⟩
  have hproj_w : Wᗮ.starProjection w = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]; exact hw
  have hproj_eq : Wᗮ.starProjection (u + w) = Wᗮ.starProjection u := by
    rw [map_add, hproj_w, add_zero]
  let y : LinearMap.range projU := ⟨projU ⟨u, hu⟩, LinearMap.mem_range_self projU ⟨u, hu⟩⟩
  have hinv_y : invU y = ⟨u, hu⟩ :=
    (LinearEquiv.ofInjective projU hInj).symm_apply_apply ⟨u, hu⟩
  have hnorm_u : ‖u‖ ≤ ‖invU‖ * ‖Wᗮ.starProjection u‖ := by
    calc ‖u‖ = ‖(⟨u, hu⟩ : U)‖ := rfl
      _ = ‖invU y‖ := by rw [hinv_y]
      _ ≤ ‖invU‖ * ‖y‖ := invU.le_opNorm y
      _ = ‖invU‖ * ‖Wᗮ.starProjection u‖ := rfl
  rw [hproj_eq]
  exact hnorm_u.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **Recovery norm-equivalence inequality for direct-sum decompositions**: if `U` and `W` are
complementary submodules (`IsCompl U W`) of a finite-dimensional real inner product space `E`,
there exists a constant `C > 0` such that every `u ∈ U` and `w ∈ W` satisfy
`‖u‖ + ‖w‖ ≤ C * (‖Wᗮ.starProjection (u + w)‖ + ‖Uᗮ.starProjection (u + w)‖)`. -/
theorem norm_le_of_isCompl_orthogProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U W : Submodule ℝ E}
    (hCompl : IsCompl U W) :
    ∃ C > 0, ∀ u ∈ U, ∀ w ∈ W,
      ‖u‖ + ‖w‖ ≤ C * (‖Wᗮ.starProjection (u + w)‖ + ‖Uᗮ.starProjection (u + w)‖) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_le_starProjection_of_disjoint hCompl.disjoint
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_le_starProjection_of_disjoint hCompl.disjoint.symm
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun u hu w hw ↦ ?_⟩
  have hU : ‖u‖ ≤ max C₁ C₂ * ‖Wᗮ.starProjection (u + w)‖ :=
    (h1 u hu w hw).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg _))
  have hW : ‖w‖ ≤ max C₁ C₂ * ‖Uᗮ.starProjection (u + w)‖ := by
    rw [add_comm u w]
    exact (h2 w hw u hu).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (norm_nonneg _))
  linarith

/-- Direct-sum norm stability corollary: for complementary submodules `IsCompl U W` of a
finite-dimensional real inner product space `E`, there exists `C > 0` such that
`‖u‖ + ‖w‖ ≤ C * ‖u + w‖` for all `u ∈ U` and `w ∈ W`. -/
theorem norm_add_le_of_isCompl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U W : Submodule ℝ E}
    (hCompl : IsCompl U W) :
    ∃ C > 0, ∀ u ∈ U, ∀ w ∈ W, ‖u‖ + ‖w‖ ≤ C * ‖u + w‖ := by
  obtain ⟨C, hC, hproj⟩ := norm_le_of_isCompl_orthogProj hCompl
  refine ⟨2 * C, by positivity, fun u hu w hw ↦ ?_⟩
  have hp1 := Submodule.norm_starProjection_apply_le (K := Wᗮ) (u + w)
  have hp2 := Submodule.norm_starProjection_apply_le (K := Uᗮ) (u + w)
  nlinarith [hproj u hu w hw]

end KoszulDecomposition

/-! ### 4. 3x3 Matrix Cross-Product Identity and Covariant Piola Equivariance -/

section PiolaEquivariance

/-- **Transpose-matrix cross-product identity**: for every `3 × 3` matrix `A` over a commutative
ring `R` and all vectors `y, z : Fin 3 → R`, `Aᵀ *ᵥ (A *ᵥ y × A *ᵥ z) = det(A) • (y × z)`. -/
theorem transpose_mulVec_cross_eq {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (y z : Fin 3 → R) :
    Aᵀ.mulVec (cross3 (A.mulVec y) (A.mulVec z)) = A.det • cross3 y z := by
  funext i
  have htriple := triple_product_eq_det (A.mulVec (Pi.single i 1)) (A.mulVec y) (A.mulVec z)
  have hmat : Matrix.of ![A.mulVec (Pi.single i 1), A.mulVec y, A.mulVec z] =
      Matrix.of ![Pi.single i 1, y, z] * Aᵀ := by
    ext r c; fin_cases r <;> fin_cases c <;> fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have htr : (Matrix.of ![Pi.single i 1, y, z]).det = Pi.single i (1 : R) ⬝ᵥ cross3 y z :=
    (triple_product_eq_det (Pi.single i 1) y z).symm
  have hdet : Matrix.det ![A.mulVec (Pi.single i 1), A.mulVec y, A.mulVec z] =
      A.det * (Pi.single i (1 : R) ⬝ᵥ cross3 y z) := by
    change Matrix.det (Matrix.of ![A.mulVec (Pi.single i 1), A.mulVec y, A.mulVec z]) = _
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, htr, mul_comm]
  have hdotL : Pi.single i (1 : R) ⬝ᵥ Aᵀ.mulVec (cross3 (A.mulVec y) (A.mulVec z)) =
      Aᵀ.mulVec (cross3 (A.mulVec y) (A.mulVec z)) i := by
    simp only [dotProduct, Fin.sum_univ_three]; fin_cases i <;> simp
  have hdotR : Pi.single i (1 : R) ⬝ᵥ cross3 y z = cross3 y z i := by
    simp only [dotProduct, Fin.sum_univ_three]; fin_cases i <;> simp
  calc Aᵀ.mulVec (cross3 (A.mulVec y) (A.mulVec z)) i
      = Pi.single i (1 : R) ⬝ᵥ Aᵀ.mulVec (cross3 (A.mulVec y) (A.mulVec z)) := hdotL.symm
    _ = A.mulVec (Pi.single i 1) ⬝ᵥ cross3 (A.mulVec y) (A.mulVec z) := by
          rw [Matrix.mulVec_transpose, dotProduct_comm (Pi.single i (1 : R)),
            ← Matrix.dotProduct_mulVec, dotProduct_comm]
    _ = Matrix.det ![A.mulVec (Pi.single i 1), A.mulVec y, A.mulVec z] := htriple
    _ = A.det * (Pi.single i (1 : R) ⬝ᵥ cross3 y z) := hdet
    _ = (A.det • cross3 y z) i := by rw [hdotR, Pi.smul_apply, smul_eq_mul]

/-- **Inverse-transpose matrix cross-product identity (Ern–Guermond Ex. 9.5)**: for any
nonsingular `3 × 3` real matrix `A` (`A.det ≠ 0`) and `y, z : Fin 3 → ℝ`,
`A⁻¹ᵀ *ᵥ (y × z) = (det A)⁻¹ • ((A *ᵥ y) × (A *ᵥ z))`. -/
theorem invTranspose_mulVec_cross_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0)
    (y z : Fin 3 → ℝ) :
    A⁻¹ᵀ.mulVec (cross3 y z) = A.det⁻¹ • cross3 (A.mulVec y) (A.mulVec z) := by
  have hmul : A⁻¹ᵀ * Aᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit hA), Matrix.transpose_one]
  calc A⁻¹ᵀ.mulVec (cross3 y z)
      = A⁻¹ᵀ.mulVec ((A.det⁻¹ * A.det) • cross3 y z) := by rw [inv_mul_cancel₀ hA, one_smul]
    _ = A.det⁻¹ • A⁻¹ᵀ.mulVec (A.det • cross3 y z) := by rw [mul_smul, Matrix.mulVec_smul]
    _ = A.det⁻¹ • A⁻¹ᵀ.mulVec (Aᵀ.mulVec (cross3 (A.mulVec y) (A.mulVec z))) := by
          rw [transpose_mulVec_cross_eq]
    _ = A.det⁻¹ • cross3 (A.mulVec y) (A.mulVec z) := by
          rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- **Covariant Piola pullback of shifted Koszul fields**: for an affine automorphism
`Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)` with Jacobian `J = LinearMap.toMatrix' Φ.linear.toLinearMap`
and origin image `x₀ = Φ 0` (so `Φ y = J y + x₀`), the covariant Piola pullback
`FiniteElement.covariantPiolaPushforward Φ.symm` maps `x ↦ (x - Φ 0) × q(x)` to
`y ↦ y × (det J • J⁻¹ (q(Φ y)))`. -/
theorem covariantPiolaPushforward_koszulField (Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ))
    (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (y : Fin 3 → ℝ) :
    FiniteElement.covariantPiolaPushforward Φ.symm (fun x ↦ cross3 (x - Φ 0) (q x)) y =
      cross3 y ((LinearMap.toMatrix' Φ.linear.toLinearMap).det • Φ.linear.symm (q (Φ y))) := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' Φ.linear.toLinearMap
  have hsub : Φ y - Φ 0 = J.mulVec y := by
    rw [sub_eq_of_eq_add (by simpa using Φ.map_vadd (0 : Fin 3 → ℝ) y),
      LinearMap.toMatrix'_mulVec]; rfl
  have hq : q (Φ y) = J.mulVec (Φ.linear.symm (q (Φ y))) := by
    rw [LinearMap.toMatrix'_mulVec]; exact (Φ.linear.apply_symm_apply (q (Φ y))).symm
  have hlin : (LinearMap.toMatrix' Φ.symm.linear.symm.toLinearMap)ᵀ = Jᵀ := by simp [J]
  have hcross : (LinearMap.toMatrix' Φ.symm.linear.symm.toLinearMap)ᵀ.mulVec
      (cross3 (Φ y - Φ 0) (q (Φ y))) =
      cross3 y ((LinearMap.toMatrix' Φ.linear.toLinearMap).det • Φ.linear.symm (q (Φ y))) := by
    rw [hlin, hsub]; nth_rw 1 [hq]; rw [transpose_mulVec_cross_eq, LinearMap.map_smul_of_tower]
  rw [FiniteElement.covariantPiolaPushforward_apply]; exact hcross

/-- Contravariant-Piola form of covariant Piola pullback equivariance for shifted Koszul fields:
`covariantPiolaPushforward Φ.symm (fun x ↦ (x - Φ 0) × q x) y =
y × contravariantPiolaPushforward Φ.symm q y`. -/
theorem covariantPiolaPushforward_koszulField_contravariant
    (Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ)) (q : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (y : Fin 3 → ℝ) :
    FiniteElement.covariantPiolaPushforward Φ.symm (fun x ↦ cross3 (x - Φ 0) (q x)) y =
      cross3 y (FiniteElement.contravariantPiolaPushforward Φ.symm q y) := by
  rw [covariantPiolaPushforward_koszulField, FiniteElement.contravariantPiolaPushforward_apply]
  change cross3 y ((LinearMap.toMatrix' Φ.linear.toLinearMap).det • Φ.linear.symm (q (Φ y))) =
    cross3 y ((LinearMap.toMatrix' Φ.symm.linear.toLinearMap).det⁻¹ • Φ.symm.linear (q (Φ y)))
  have hdet : (LinearMap.toMatrix' Φ.symm.linear.toLinearMap).det⁻¹ =
      (LinearMap.toMatrix' Φ.linear.toLinearMap).det := by
    have hd := congrArg Matrix.det (show LinearMap.toMatrix' Φ.symm.linear.toLinearMap *
        LinearMap.toMatrix' Φ.linear.toLinearMap = 1 by
      rw [← LinearMap.toMatrix'_comp,
        show Φ.symm.linear.toLinearMap.comp Φ.linear.toLinearMap = LinearMap.id from
          LinearMap.ext Φ.linear.symm_apply_apply, LinearMap.toMatrix'_id])
    rw [Matrix.det_mul, Matrix.det_one] at hd; exact inv_eq_of_mul_eq_one_right hd
  rw [hdet]; rfl

/-- Pushforward form of covariant Piola equivariance: pushing forward `y ↦ y × p(y)` along `Φ`
yields `x ↦ (x - Φ 0) × contravariantPiolaPushforward Φ p x`. -/
theorem covariantPiolaPushforward_refKoszulField (Φ : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ))
    (p : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    FiniteElement.covariantPiolaPushforward Φ (fun y ↦ cross3 y (p y)) x =
      cross3 (x - Φ 0) (FiniteElement.contravariantPiolaPushforward Φ p x) := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' Φ.linear.toLinearMap
  have h0 : Φ (Φ.symm x) = Φ.linear (Φ.symm x) + Φ 0 := by
    simpa using Φ.map_vadd (0 : Fin 3 → ℝ) (Φ.symm x)
  rw [AffineEquiv.apply_symm_apply] at h0
  have hsub : x - Φ 0 = J.mulVec (Φ.symm x) := by
    rw [sub_eq_of_eq_add h0, LinearMap.toMatrix'_mulVec]; rfl
  have hp : Φ.linear (p (Φ.symm x)) = J.mulVec (p (Φ.symm x)) := by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  have hinv : LinearMap.toMatrix' Φ.linear.symm.toLinearMap = J⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← LinearMap.toMatrix'_comp,
      show Φ.linear.toLinearMap.comp Φ.linear.symm.toLinearMap = LinearMap.id from
        LinearMap.ext Φ.linear.apply_symm_apply, LinearMap.toMatrix'_id]
  rw [FiniteElement.covariantPiolaPushforward_apply,
    FiniteElement.contravariantPiolaPushforward_apply, hinv,
    invTranspose_mulVec_cross_eq (FiniteElement.det_toMatrix'_linear_ne_zero Φ), ← hsub, ← hp]
  funext i; fin_cases i <;> simp [cross_apply]

end PiolaEquivariance

end HybridHighOrder
