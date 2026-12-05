module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Real.Sqrt

/-!
# Lowest-Order Crouzeix–Raviart Finite Elements and Local RT–CR Equivalence

Reusable Layer 3 finite element infrastructure for lowest-order simplicial Crouzeix–Raviart
($\mathrm{CR}_1$) elements and their exact local algebraic/variational equivalence with centered
lowest-order matrix Raviart–Thomas ($\mathrm{RT}_0$) elements:

1. **Simplicial $\mathrm{CR}_1$ basis, unisolvency, and interpolation**: face barycenters
   `crFaceBarycenter`, simplex barycenter `simplexBarycenter`, barycentric coordinates
   `barycentricCoord`, $\mathrm{CR}_1$ basis functions `crBasis` ($\phi_i(x) = 1 - d\,\lambda_i(x)$)
   with Kronecker delta, partition of unity, affine reproduction, linear independence, exact
   unisolvency (`crEvalEquiv`), and vector-valued local interpolant `localCRInterpolant`.
2. **Commuting diagrams**: affine gradients (`affineGrad`) and Jacobians (`affineGradMatrix`),
   the geometric simplex divergence identity (`HasAffineDivergenceIdentity`), face-average
   divergence predicates (`HasSimplexDivergenceIdentity`, `HasVectorSimplexDivergenceIdentity`),
   and exact commuting diagrams for gradient, Jacobian, symmetric strain
   (`Matrix.infinitesimalStrain`), and divergence (`Matrix.trace`).
3. **Centered local matrix $\mathrm{RT}_0$ space and Marini / Huang–Tang lifting**:
   `LocalMatrixRT0 d` ($\tau(x) = C + a \otimes (x - x_T)$) with `AddCommGroup`/`Module ℝ`,
   row-wise divergence `rowDiv`, constant-per-face `normalTrace`, exact $L^2(T)$ inner product
   `localRT0Inner`, weight `rtcrWeight`, local lifting `localRTCRLifting`, exact energy and
   integration-by-parts identities (including boundary traction pairing), and mutual-inverse
   reconstruction (`localCRFromRT0`, `localRTCREquiv`).
4. **Concrete 2D reference triangle witness**: `refTriangle2D` on vertices $(0,0), (1,0), (0,1)$
   with verified barycenter, face barycenters, `HasAffineDivergenceIdentity`, `rtcrWeight = 36`,
   and positive/negative predicate witnesses.

## Main declarations

* `FiniteElement.simplexAffineBasis`, `FiniteElement.barycentricCoord`,
  `FiniteElement.simplexBarycenter`, `FiniteElement.crFaceBarycenter`, `FiniteElement.crBasis`,
  `FiniteElement.crBasis_apply_crFaceBarycenter`, `FiniteElement.sum_crBasis_apply`,
  `FiniteElement.affine_eq_sum_crBasis`, `FiniteElement.linearIndependent_crBasis`,
  `FiniteElement.crEvalEquiv`, `FiniteElement.localCRInterpolant`,
  `FiniteElement.localCRInterpolant_apply_crFaceBarycenter`,
  `FiniteElement.localCRInterpolant_of_affine`,
  `FiniteElement.localCRInterpolant_apply_simplexBarycenter`.
* `FiniteElement.affineGrad`, `FiniteElement.affineGradMatrix`,
  `FiniteElement.HasAffineDivergenceIdentity`, `FiniteElement.hasAffineDivergenceIdentity_iff`,
  `FiniteElement.HasSimplexDivergenceIdentity`, `FiniteElement.HasVectorSimplexDivergenceIdentity`,
  `FiniteElement.affineGrad_localCRInterpolant`,
  `FiniteElement.affineGradMatrix_localCRInterpolant`,
  `FiniteElement.infinitesimalStrain_affineGradMatrix_localCRInterpolant`,
  `FiniteElement.trace_affineGradMatrix_localCRInterpolant`.
* `FiniteElement.LocalMatrixRT0`, `FiniteElement.LocalMatrixRT0.eval`,
  `FiniteElement.LocalMatrixRT0.rowDiv`, `FiniteElement.LocalMatrixRT0.normalTrace`,
  `FiniteElement.sum_outerProduct_mul_outerProduct`, `FiniteElement.localRT0Inner`,
  `FiniteElement.rtcrWeight`, `FiniteElement.localRTCRLifting`, `FiniteElement.localCRFromRT0`,
  `FiniteElement.localRT0Inner_localRTCRLifting`,
  `FiniteElement.localRT0Inner_localRTCRLifting_right`,
  `FiniteElement.localRT0Inner_localRTCRLifting_eq_boundary_sum`,
  `FiniteElement.localCRFromRT0_localRTCRLifting`,
  `FiniteElement.localRTCRLifting_localCRFromRT0`, `FiniteElement.localRTCREquiv`.
* `FiniteElement.refTriangle2D`, `FiniteElement.refTriangle2DFaceArea`,
  `FiniteElement.refTriangle2DNormal`, `FiniteElement.hasAffineDivergenceIdentity_refTriangle2D`,
  `FiniteElement.rtcrWeight_refTriangle2D`,
  `FiniteElement.exists_hasAffineDivergenceIdentity_and_not`,
  `FiniteElement.exists_hasSimplexDivergenceIdentity_and_not`.
-/

@[expose] public section

namespace FiniteElement

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Simplicial Lowest-Order Crouzeix–Raviart Basis, Unisolvency, and Interpolant -/

section SimplicialCR

variable {d : ℕ}

/-- The `AffineBasis` of `EuclideanSpace ℝ (Fin d)` formed by the vertices of a `d`-simplex `T`. -/
noncomputable def simplexAffineBasis (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) where
  toFun := T.points
  ind' := T.independent
  tot' := T.affineSpan_eq_top finrank_euclideanSpace_fin

theorem simplexAffineBasis_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (simplexAffineBasis T : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) = T.points := rfl

@[simp, grind =] theorem simplexAffineBasis_apply
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    simplexAffineBasis T i = T.points i := rfl

private lemma affineMap_ext_on_simplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {f g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E}
    (h : ∀ i : Fin (d + 1), f (T.points i) = g (T.points i)) : f = g := by
  ext x
  have hx := (simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw f
  have hg := Finset.univ.map_affineCombination (simplexAffineBasis T)
    (fun i ↦ (simplexAffineBasis T).coord i x) hw g
  rw [hx] at hf hg
  rw [hf, hg, Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Function.comp_apply, simplexAffineBasis_apply]
  congr 1; ext i; rw [h i]

private lemma affineMap_sum_apply {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (f : ι → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E))
    (x : EuclideanSpace ℝ (Fin d)) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The `i`-th barycentric coordinate `λ_i` of a nondegenerate `d`-simplex `T`. -/
noncomputable def barycentricCoord (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ := (simplexAffineBasis T).coord i

theorem barycentricCoord_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : barycentricCoord T i = (simplexAffineBasis T).coord i := rfl

@[simp, grind =] theorem barycentricCoord_apply_vertex
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    barycentricCoord T i (T.points j) = if i = j then 1 else 0 := by
  simpa only [barycentricCoord_def, simplexAffineBasis_apply] using
    (simplexAffineBasis T).coord_apply i j

@[simp] theorem sum_barycentricCoord (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ i : Fin (d + 1), barycentricCoord T i x = 1 :=
  (simplexAffineBasis T).sum_coord_apply_eq_one x

/-- The barycenter `x_T` of a `d`-simplex `T` (uniform average of its `d + 1` vertices). -/
noncomputable def simplexBarycenter (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    EuclideanSpace ℝ (Fin d) := T.centroid

theorem simplexBarycenter_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexBarycenter T = T.centroid := rfl

private lemma sum_inv_succ (d : ℕ) : ∑ _i : Fin (d + 1), ((d : ℝ) + 1)⁻¹ = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact mul_inv_cancel₀ (by positivity)

/-- `simplexBarycenter T` expressed as an affine combination of `T.points`. -/
theorem simplexBarycenter_eq_affineCombination
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexBarycenter T = Finset.univ.affineCombination ℝ T.points (fun _ ↦ ((d : ℝ) + 1)⁻¹) := by
  rw [simplexBarycenter_def, Affine.Simplex.centroid_eq_affineCombination]
  congr 1; ext i; simp [Finset.centroidWeights_apply, Nat.cast_add]

/-- `simplexBarycenter T` as the explicit linear average `((d : ℝ) + 1)⁻¹ • ∑ i, T.points i`. -/
theorem simplexBarycenter_eq_sum (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexBarycenter T = ((d : ℝ) + 1)⁻¹ • ∑ i : Fin (d + 1), T.points i := by
  rw [simplexBarycenter_eq_affineCombination,
    Finset.affineCombination_eq_linear_combination _ _ _ (sum_inv_succ d)]
  simp [Finset.smul_sum]

@[simp, grind =] theorem barycentricCoord_apply_simplexBarycenter
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    barycentricCoord T i (simplexBarycenter T) = ((d : ℝ) + 1)⁻¹ := by
  rw [barycentricCoord_def, simplexBarycenter_eq_affineCombination]
  exact (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i) (sum_inv_succ d)

/-- The barycenter `m_i` of the `(d - 1)`-face opposite vertex `i` of a `d`-simplex `T` (`d ≥ 1`).
-/
noncomputable def crFaceBarycenter [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin d) := T.faceOppositeCentroid i

theorem crFaceBarycenter_def [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : crFaceBarycenter T i = T.faceOppositeCentroid i := rfl

private lemma sum_crFaceWeights [NeZero d] (i : Fin (d + 1)) :
    ∑ j : Fin (d + 1), (if j = i then (0 : ℝ) else (d : ℝ)⁻¹) = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add]
  have hsum : ∑ j ∈ Finset.univ.erase i, (if j = i then (0 : ℝ) else (d : ℝ)⁻¹) =
      ∑ _j ∈ Finset.univ.erase i, (d : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

/-- `crFaceBarycenter T i` expressed as an affine combination over all `d + 1` vertices of `T`
with weight `0` at vertex `i` and `d⁻¹` at all other vertices. -/
theorem crFaceBarycenter_eq_affineCombination [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    crFaceBarycenter T i =
      Finset.univ.affineCombination ℝ T.points (fun j ↦ if j = i then 0 else (d : ℝ)⁻¹) := by
  have hc : ∑ _j ∈ ({i}ᶜ : Finset (Fin (d + 1))), (d : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_compl, Fintype.card_fin, Finset.card_singleton,
      add_tsub_cancel_right, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))
  rw [crFaceBarycenter_def, Affine.Simplex.faceOppositeCentroid_eq_affineCombination,
    Finset.affineCombination_eq_linear_combination _ _ _ hc,
    Finset.affineCombination_eq_linear_combination _ _ _ (sum_crFaceWeights i),
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, ite_true, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := by simpa using hj
  simp [hji]

/-- `crFaceBarycenter T i` as the explicit linear average of all vertices except `i`. -/
theorem crFaceBarycenter_eq_sum [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    crFaceBarycenter T i = (d : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, T.points j := by
  rw [crFaceBarycenter_eq_affineCombination,
    Finset.affineCombination_eq_linear_combination _ _ _ (sum_crFaceWeights i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_smul, zero_add,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

@[simp, grind =] theorem barycentricCoord_apply_crFaceBarycenter [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    barycentricCoord T i (crFaceBarycenter T j) = if i = j then 0 else (d : ℝ)⁻¹ := by
  rw [barycentricCoord_def, crFaceBarycenter_eq_affineCombination]
  exact (simplexAffineBasis T).coord_apply_combination_of_mem (Finset.mem_univ i)
    (sum_crFaceWeights j)

/-- The simplex barycenter equals the uniform average of its `d + 1` face barycenters. -/
theorem simplexBarycenter_eq_avg_crFaceBarycenter [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    simplexBarycenter T = ((d : ℝ) + 1)⁻¹ • ∑ i : Fin (d + 1), crFaceBarycenter T i := by
  apply (simplexAffineBasis T).ext_elem; intro k
  have hcomb : ((d : ℝ) + 1)⁻¹ • ∑ i : Fin (d + 1), crFaceBarycenter T i =
      Finset.univ.affineCombination ℝ (crFaceBarycenter T) (fun _ ↦ ((d : ℝ) + 1)⁻¹) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_inv_succ d)]
    simp [Finset.smul_sum]
  rw [hcomb, ← barycentricCoord_def, barycentricCoord_apply_simplexBarycenter,
    Finset.univ.map_affineCombination (crFaceBarycenter T) _ (sum_inv_succ d)
      (barycentricCoord T k),
    Finset.affineCombination_eq_linear_combination _ _ _ (sum_inv_succ d)]
  simp_rw [Function.comp_apply, barycentricCoord_apply_crFaceBarycenter, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ite_eq_left rfl, zero_add]
  have hsum : ∑ j ∈ Finset.univ.erase k, (if k = j then (0 : ℝ) else (d : ℝ)⁻¹) = 1 := by
    have heq : ∑ j ∈ Finset.univ.erase k, (if k = j then (0 : ℝ) else (d : ℝ)⁻¹) =
        ∑ _j ∈ Finset.univ.erase k, (d : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm
    rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d))]
  rw [hsum, mul_one]

/-- The `i`-th lowest-order Crouzeix–Raviart local basis function `φ_i(x) = 1 - d · λ_i(x)`. -/
noncomputable def crBasis (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ) - (d : ℝ) • barycentricCoord T i

theorem crBasis_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    crBasis T i =
      AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ) - (d : ℝ) • barycentricCoord T i := rfl

@[grind =] theorem crBasis_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    crBasis T i x = 1 - (d : ℝ) * barycentricCoord T i x := rfl

/-- Kronecker delta property of `crBasis` on face barycenters:
`crBasis T i (crFaceBarycenter T j) = if i = j then 1 else 0`. -/
@[simp, grind =] theorem crBasis_apply_crFaceBarycenter [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i j : Fin (d + 1)) :
    crBasis T i (crFaceBarycenter T j) = if i = j then 1 else 0 := by
  rw [crBasis_apply, barycentricCoord_apply_crFaceBarycenter]
  split_ifs with h
  · simp
  · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne d)), sub_self]

/-- Vertex values of the $\mathrm{CR}_1$ basis: `φ_i(v_j) = 1 - d` if `i = j`, and `1` otherwise. -/
theorem crBasis_apply_vertex (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (i j : Fin (d + 1)) : crBasis T i (T.points j) = if i = j then 1 - (d : ℝ) else 1 := by
  rw [crBasis_apply, barycentricCoord_apply_vertex]; split_ifs <;> simp

/-- Every $\mathrm{CR}_1$ basis function evaluates to `(d + 1)⁻¹` at the simplex barycenter. -/
@[simp, grind =] theorem crBasis_apply_simplexBarycenter
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    crBasis T i (simplexBarycenter T) = ((d : ℝ) + 1)⁻¹ := by
  rw [crBasis_apply, barycentricCoord_apply_simplexBarycenter]
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hd1]; ring

/-- Partition of unity for the lowest-order $\mathrm{CR}_1$ basis: `∑ i, crBasis T i x = 1`. -/
@[simp] theorem sum_crBasis_apply (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) : ∑ i : Fin (d + 1), crBasis T i x = 1 := by
  simp only [crBasis_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, sum_barycentricCoord, mul_one,
    Nat.cast_add, Nat.cast_one]
  ring

/-- `crBasis T i` coincides with the `i`-th barycentric coordinate of the medial simplex `T.medial`.
-/
theorem crBasis_eq_medial_barycentricCoord [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1)) :
    crBasis T i = barycentricCoord T.medial i := by
  refine affineMap_ext_on_simplex T.medial fun j ↦ ?_
  change crBasis T i (crFaceBarycenter T j) = barycentricCoord T.medial i (T.medial.points j)
  rw [crBasis_apply_crFaceBarycenter, barycentricCoord_apply_vertex]

/-- Exact affine reproduction in the $\mathrm{CR}_1$ basis:
`p = ∑ i, p (crFaceBarycenter T i) • crBasis T i`. -/
theorem affine_eq_sum_crBasis [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    p = ∑ i : Fin (d + 1), p (crFaceBarycenter T i) • crBasis T i := by
  refine affineMap_ext_on_simplex T.medial fun j ↦ ?_
  change p (crFaceBarycenter T j) =
    (∑ i : Fin (d + 1), p (crFaceBarycenter T i) • crBasis T i) (crFaceBarycenter T j)
  rw [affineMap_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, crBasis_apply_crFaceBarycenter,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Linear independence of the `d + 1` lowest-order $\mathrm{CR}_1$ basis functions. -/
theorem linearIndependent_crBasis [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : LinearIndependent ℝ (crBasis T) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hval := congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ ↦ f (crFaceBarycenter T j)) hc
  rw [affineMap_sum_apply, FunLike.coe_zero, Pi.zero_apply] at hval
  simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, crBasis_apply_crFaceBarycenter,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hval

/-- **Exact $\mathrm{CR}_1$ unisolvency**: evaluation at the `d + 1` face barycenters induces a
linear equivalence `(EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)`. -/
noncomputable def crEvalEquiv [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun p i := p (crFaceBarycenter T i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ∑ i : Fin (d + 1), c i • crBasis T i
  left_inv p := (affine_eq_sum_crBasis T p).symm
  right_inv c := by
    ext j
    change (∑ i : Fin (d + 1), c i • crBasis T i) (crFaceBarycenter T j) = c j
    rw [affineMap_sum_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, crBasis_apply_crFaceBarycenter,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem crEvalEquiv_def [NeZero d] (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    crEvalEquiv T p = fun i ↦ p (crFaceBarycenter T i) := rfl

@[simp, grind =] theorem crEvalEquiv_apply [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (i : Fin (d + 1)) : crEvalEquiv T p i = p (crFaceBarycenter T i) := rfl

@[simp, grind =] theorem crEvalEquiv_symm_apply [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (c : Fin (d + 1) → ℝ) :
    (crEvalEquiv T).symm c = ∑ i : Fin (d + 1), c i • crBasis T i := rfl

section VectorInterpolant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Exact local lowest-order Crouzeix–Raviart interpolant
`Π_CR(faceAvgs)(x) = ∑ i, φ_i(x) • faceAvgs i` valued in any real vector space `E`. -/
noncomputable def localCRInterpolant (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (faceAvgs : Fin (d + 1) → E) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E where
  toFun x := ∑ i : Fin (d + 1), crBasis T i x • faceAvgs i
  linear := ∑ i : Fin (d + 1), (crBasis T i).linear.smulRight (faceAvgs i)
  map_vadd' x v := by
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, vadd_eq_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hv := (crBasis T i).map_vadd x v; simp only [vadd_eq_add] at hv; rw [hv, add_smul]

theorem localCRInterpolant_def (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (faceAvgs : Fin (d + 1) → E) :
    (localCRInterpolant T faceAvgs : EuclideanSpace ℝ (Fin d) → E) =
      fun x ↦ ∑ i : Fin (d + 1), crBasis T i x • faceAvgs i := rfl

@[grind =] theorem localCRInterpolant_apply
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (faceAvgs : Fin (d + 1) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    localCRInterpolant T faceAvgs x = ∑ i : Fin (d + 1), crBasis T i x • faceAvgs i := rfl

@[simp] theorem localCRInterpolant_linear_apply
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (faceAvgs : Fin (d + 1) → E)
    (v : EuclideanSpace ℝ (Fin d)) :
    (localCRInterpolant T faceAvgs).linear v =
      ∑ i : Fin (d + 1), (crBasis T i).linear v • faceAvgs i := by
  change (∑ i : Fin (d + 1), (crBasis T i).linear.smulRight (faceAvgs i)) v = _
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]

@[simp] theorem localCRInterpolant_zero (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    localCRInterpolant T (0 : Fin (d + 1) → E) = 0 := by ext x; simp [localCRInterpolant_apply]

@[simp] theorem localCRInterpolant_add (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (u v : Fin (d + 1) → E) :
    localCRInterpolant T (u + v) = localCRInterpolant T u + localCRInterpolant T v := by
  ext x; simp only [localCRInterpolant_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib,
    FunLike.coe_add]

@[simp] theorem localCRInterpolant_smul (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (c : ℝ) (u : Fin (d + 1) → E) :
    localCRInterpolant T (c • u) = c • localCRInterpolant T u := by
  ext x; simp only [localCRInterpolant_apply, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum,
    FunLike.coe_smul]

@[simp] theorem localCRInterpolant_const (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (a : E) :
    localCRInterpolant T (fun _ ↦ a) = AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) a := by
  ext x; simp only [localCRInterpolant_apply, ← Finset.sum_smul, sum_crBasis_apply, one_smul,
    AffineMap.const_apply]

/-- The local $\mathrm{CR}_1$ interpolant matches the prescribed value on every face barycenter. -/
@[simp, grind =] theorem localCRInterpolant_apply_crFaceBarycenter [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (faceAvgs : Fin (d + 1) → E) (j : Fin (d + 1)) :
    localCRInterpolant T faceAvgs (crFaceBarycenter T j) = faceAvgs j := by
  simp only [localCRInterpolant_apply, crBasis_apply_crFaceBarycenter, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact affine reproduction for vector-valued affine maps `p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E`.
-/
theorem localCRInterpolant_of_affine [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] E) :
    localCRInterpolant T (fun i ↦ p (crFaceBarycenter T i)) = p :=
  affineMap_ext_on_simplex T.medial fun j ↦
    localCRInterpolant_apply_crFaceBarycenter T (fun i ↦ p (crFaceBarycenter T i)) j

/-- `localCRInterpolant T faceAvgs` at `simplexBarycenter T` equals the average of `faceAvgs`. -/
@[simp, grind =] theorem localCRInterpolant_apply_simplexBarycenter
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (faceAvgs : Fin (d + 1) → E) :
    localCRInterpolant T faceAvgs (simplexBarycenter T) =
      ((d : ℝ) + 1)⁻¹ • ∑ i : Fin (d + 1), faceAvgs i := by
  simp only [localCRInterpolant_apply, crBasis_apply_simplexBarycenter, Finset.smul_sum]

end VectorInterpolant

end SimplicialCR

/-! ### 2. Affine Gradients, Simplex Divergence Identity, and CR Commuting Diagrams -/

section CommutingDiagrams

variable {d : ℕ}

/-- Constant gradient vector `∇p ∈ EuclideanSpace ℝ (Fin d)` of a scalar affine function `p`. -/
noncomputable def affineGrad (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ p.linear (EuclideanSpace.single j (1 : ℝ)))

theorem affineGrad_def (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    affineGrad p = WithLp.toLp 2 (fun j : Fin d ↦ p.linear (EuclideanSpace.single j (1 : ℝ))) := rfl

@[simp, grind =] theorem affineGrad_ofLp (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (j : Fin d) :
    (affineGrad p).ofLp j = p.linear (EuclideanSpace.single j (1 : ℝ)) := rfl

/-- Directional derivative identity: `⟪affineGrad p, v⟫_ℝ = p.linear v`. -/
@[simp] theorem inner_affineGrad (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪affineGrad p, v⟫_ℝ = p.linear v := by
  have hv : v = ∑ j : Fin d, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    have hs := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hs.symm
  conv_rhs => rw [hv, map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_smul, smul_eq_mul, affineGrad_ofLp, RCLike.inner_apply, conj_trivial]

/-- Difference identity for affine maps: `⟪affineGrad p, y - x⟫_ℝ = p y - p x`. -/
theorem inner_affineGrad_sub (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ⟪affineGrad p, y - x⟫_ℝ = p y - p x := by
  rw [inner_affineGrad]
  have h := p.map_vadd x (y - x); simp only [vadd_eq_add, sub_add_cancel] at h; linarith

@[simp] theorem affineGrad_zero :
    affineGrad (0 : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) = 0 := by ext j; simp

@[simp] theorem affineGrad_add (p q : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    affineGrad (p + q) = affineGrad p + affineGrad q := by ext j; simp

@[simp] theorem affineGrad_smul (c : ℝ) (p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    affineGrad (c • p) = c • affineGrad p := by ext j; simp

@[simp] theorem affineGrad_const (c : ℝ) :
    affineGrad (AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) c) = 0 := by ext j; simp

theorem affineGrad_sum {ι : Type*} (s : Finset ι)
    (f : ι → (EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)) :
    affineGrad (∑ i ∈ s, f i) = ∑ i ∈ s, affineGrad (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Constant Jacobian matrix `(∇ψ)_{r, c} = ∂_c ψ_r` of a vector-valued affine map `ψ`. -/
noncomputable def affineGradMatrix
    (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ (ψ.linear (EuclideanSpace.single c (1 : ℝ))).ofLp r

theorem affineGradMatrix_def (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    affineGradMatrix ψ =
      Matrix.of fun r c ↦ (ψ.linear (EuclideanSpace.single c (1 : ℝ))).ofLp r := rfl

@[simp, grind =] theorem affineGradMatrix_apply
    (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (r c : Fin d) :
    affineGradMatrix ψ r c = (ψ.linear (EuclideanSpace.single c (1 : ℝ))).ofLp r := rfl

@[simp] theorem affineGradMatrix_zero :
    affineGradMatrix (0 : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by
  ext r c; simp

@[simp] theorem affineGradMatrix_add
    (ψ φ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    affineGradMatrix (ψ + φ) = affineGradMatrix ψ + affineGradMatrix φ := by ext r c; simp

@[simp] theorem affineGradMatrix_smul (c : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    affineGradMatrix (c • ψ) = c • affineGradMatrix ψ := by ext r c; simp

/-- The `r`-th scalar component of a vector-valued affine map `ψ`. -/
noncomputable def affineComp (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin d) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ where
  toFun x := (ψ x).ofLp r
  linear := (EuclideanSpace.projₗ r).comp ψ.linear
  map_vadd' x v := by
    have hv := ψ.map_vadd x v; simp only [vadd_eq_add] at hv ⊢
    rw [hv, WithLp.ofLp_add, Pi.add_apply]; rfl

@[simp, grind =] theorem affineComp_apply
    (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (r : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : affineComp ψ r x = (ψ x).ofLp r := rfl

theorem affineGradMatrix_row_eq_affineGrad
    (ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (r c : Fin d) :
    affineGradMatrix ψ r c = (affineGrad (affineComp ψ r)).ofLp c := rfl

theorem affineComp_localCRInterpolant (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (faceAvgs : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    affineComp (localCRInterpolant T faceAvgs) r =
      localCRInterpolant T (fun i ↦ (faceAvgs i).ofLp r) := by
  ext x; simp [localCRInterpolant_apply, WithLp.ofLp_sum]

/-- Geometric exact affine divergence identity on a `d`-simplex `T` with volume `vol`, facet
areas `faceArea`, and outward normals `outwardNormal`:
`∀ p, vol • ∇p = ∑ i, (|F_i| · p(m_i)) • n_i`. -/
def HasAffineDivergenceIdentity [NeZero d]
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (vol : ℝ) (faceArea : Fin (d + 1) → ℝ)
    (outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ p : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
    vol • affineGrad p =
      ∑ i : Fin (d + 1), (faceArea i * p (crFaceBarycenter T i)) • outwardNormal i

/-- `HasAffineDivergenceIdentity` holds iff `vol • ∇φ_i = |F_i| • n_i` for all `i`. -/
theorem hasAffineDivergenceIdentity_iff [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol : ℝ}
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    HasAffineDivergenceIdentity T vol faceArea outwardNormal ↔
      ∀ i : Fin (d + 1), vol • affineGrad (crBasis T i) = faceArea i • outwardNormal i := by
  constructor
  · intro h i
    have hi := h (crBasis T i)
    simp only [crBasis_apply_crFaceBarycenter, mul_ite, mul_one, mul_zero, ite_smul,
      zero_smul] at hi
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hi
  · intro h p
    conv_lhs => rw [affine_eq_sum_crBasis T p, affineGrad_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [affineGrad_smul, smul_comm, h i, smul_smul, mul_comm]

/-- Minkowski boundary closure identity: `∑ i, |F_i| • n_i = 0`. -/
theorem sum_faceArea_smul_outwardNormal_eq_zero [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol : ℝ}
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hgeom : HasAffineDivergenceIdentity T vol faceArea outwardNormal) :
    ∑ i : Fin (d + 1), faceArea i • outwardNormal i = 0 := by
  have h1 := hgeom (AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) (1 : ℝ))
  simpa only [affineGrad_const, smul_zero, AffineMap.const_apply, mul_one] using h1.symm

/-- Exact moment identity: `|F_i| · ⟪m_i - x_T, n_i⟫ = (d / (d + 1)) · vol`. -/
theorem faceArea_mul_inner_crFaceBarycenter_sub_simplexBarycenter [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol : ℝ}
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hgeom : HasAffineDivergenceIdentity T vol faceArea outwardNormal) (i : Fin (d + 1)) :
    faceArea i * ⟪crFaceBarycenter T i - simplexBarycenter T, outwardNormal i⟫_ℝ =
      (d : ℝ) / ((d : ℝ) + 1) * vol := by
  have hi := hasAffineDivergenceIdentity_iff.mp hgeom i
  have hinner := congrArg (fun v ↦ ⟪v, crFaceBarycenter T i - simplexBarycenter T⟫_ℝ) hi
  rw [inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, inner_affineGrad_sub,
    crBasis_apply_crFaceBarycenter, ite_eq_left rfl, crBasis_apply_simplexBarycenter,
    real_inner_comm (crFaceBarycenter T i - simplexBarycenter T)] at hinner
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hsub : (1 : ℝ) - ((d : ℝ) + 1)⁻¹ = (d : ℝ) / ((d : ℝ) + 1) := by field_simp [hd1]; ring
  rw [hsub, mul_comm vol] at hinner; exact hinner.symm

/-- Elementwise integration-by-parts relation for a scalar field with face averages `faceAvgs` and
elementwise mean gradient `meanGrad`:
`vol • meanGrad = ∑ i, (faceArea i * faceAvgs i) • outwardNormal i`. -/
def HasSimplexDivergenceIdentity (vol : ℝ) (faceArea : Fin (d + 1) → ℝ)
    (outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (faceAvgs : Fin (d + 1) → ℝ) (meanGrad : EuclideanSpace ℝ (Fin d)) : Prop :=
  vol • meanGrad = ∑ i : Fin (d + 1), (faceArea i * faceAvgs i) • outwardNormal i

@[simp, grind =] theorem hasSimplexDivergenceIdentity_iff {vol : ℝ} {faceArea : Fin (d + 1) → ℝ}
    {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {faceAvgs : Fin (d + 1) → ℝ} {meanGrad : EuclideanSpace ℝ (Fin d)} :
    HasSimplexDivergenceIdentity vol faceArea outwardNormal faceAvgs meanGrad ↔
      vol • meanGrad = ∑ i : Fin (d + 1), (faceArea i * faceAvgs i) • outwardNormal i := Iff.rfl

/-- Row-wise elementwise integration-by-parts relation for a vector field with face averages
`faceAvgs` and elementwise mean Jacobian `meanGradMatrix`. -/
def HasVectorSimplexDivergenceIdentity (vol : ℝ) (faceArea : Fin (d + 1) → ℝ)
    (outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (faceAvgs : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (meanGradMatrix : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ r : Fin d, HasSimplexDivergenceIdentity vol faceArea outwardNormal
    (fun i ↦ (faceAvgs i).ofLp r) (WithLp.toLp 2 (meanGradMatrix r))

@[simp, grind =] theorem hasVectorSimplexDivergenceIdentity_iff {vol : ℝ}
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {faceAvgs : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {meanGradMatrix : Matrix (Fin d) (Fin d) ℝ} :
    HasVectorSimplexDivergenceIdentity vol faceArea outwardNormal faceAvgs meanGradMatrix ↔
      ∀ r : Fin d, HasSimplexDivergenceIdentity vol faceArea outwardNormal
        (fun i ↦ (faceAvgs i).ofLp r) (WithLp.toLp 2 (meanGradMatrix r)) := Iff.rfl

/-- **Scalar CR commuting diagram** (`∇(Π_CR v) = Q_0(∇v)`). -/
theorem affineGrad_localCRInterpolant [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol : ℝ} (hvol : vol ≠ 0)
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {faceAvgs : Fin (d + 1) → ℝ} {meanGrad : EuclideanSpace ℝ (Fin d)}
    (hgeom : HasAffineDivergenceIdentity T vol faceArea outwardNormal)
    (hdiv : HasSimplexDivergenceIdentity vol faceArea outwardNormal faceAvgs meanGrad) :
    affineGrad (localCRInterpolant T faceAvgs) = meanGrad := by
  have heq : vol • affineGrad (localCRInterpolant T faceAvgs) = vol • meanGrad := by
    have h1 := hgeom (localCRInterpolant T faceAvgs)
    simp_rw [localCRInterpolant_apply_crFaceBarycenter] at h1
    exact h1.trans hdiv.symm
  exact smul_right_injective (EuclideanSpace ℝ (Fin d)) hvol heq

/-- **Vector CR commuting diagram** (`∇(Π_CR ψ) = Q_0(∇ψ)`). -/
theorem affineGradMatrix_localCRInterpolant [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol : ℝ} (hvol : vol ≠ 0)
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {faceAvgs : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {meanGradMatrix : Matrix (Fin d) (Fin d) ℝ}
    (hgeom : HasAffineDivergenceIdentity T vol faceArea outwardNormal)
    (hdiv : HasVectorSimplexDivergenceIdentity vol faceArea outwardNormal faceAvgs meanGradMatrix) :
    affineGradMatrix (localCRInterpolant T faceAvgs) = meanGradMatrix := by
  ext r c
  rw [affineGradMatrix_row_eq_affineGrad, affineComp_localCRInterpolant,
    affineGrad_localCRInterpolant hvol hgeom (hdiv r)]

/-- **Symmetric strain CR commuting diagram** (`ε(Π_CR ψ) = Q_0(ε(ψ))`). -/
theorem infinitesimalStrain_affineGradMatrix_localCRInterpolant [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol : ℝ} (hvol : vol ≠ 0)
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {faceAvgs : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {meanGradMatrix : Matrix (Fin d) (Fin d) ℝ}
    (hgeom : HasAffineDivergenceIdentity T vol faceArea outwardNormal)
    (hdiv : HasVectorSimplexDivergenceIdentity vol faceArea outwardNormal faceAvgs meanGradMatrix) :
    Matrix.infinitesimalStrain (affineGradMatrix (localCRInterpolant T faceAvgs)) =
      Matrix.infinitesimalStrain meanGradMatrix :=
  congrArg Matrix.infinitesimalStrain (affineGradMatrix_localCRInterpolant hvol hgeom hdiv)

/-- **Divergence CR commuting diagram** (`div(Π_CR ψ) = Q_0(div ψ)`). -/
theorem trace_affineGradMatrix_localCRInterpolant [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol : ℝ} (hvol : vol ≠ 0)
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {faceAvgs : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {meanGradMatrix : Matrix (Fin d) (Fin d) ℝ}
    (hgeom : HasAffineDivergenceIdentity T vol faceArea outwardNormal)
    (hdiv : HasVectorSimplexDivergenceIdentity vol faceArea outwardNormal faceAvgs meanGradMatrix) :
    Matrix.trace (affineGradMatrix (localCRInterpolant T faceAvgs)) =
      Matrix.trace meanGradMatrix :=
  congrArg Matrix.trace (affineGradMatrix_localCRInterpolant hvol hgeom hdiv)

end CommutingDiagrams

/-! ### 3. Centered Local Matrix $\mathrm{RT}_0$ Space and Local Marini / Huang–Tang Lifting -/

section LocalMatrixRT0Section

/-- Centered local lowest-order matrix Raviart–Thomas element on a $d$-simplex $T$ with barycenter
$x_T$, representing $\tau(x) = C + a \otimes (x - x_T)$. -/
@[ext]
structure LocalMatrixRT0 (d : ℕ) where
  /-- Constant (element-mean) matrix part $C \in \mathbb{R}^{d \times d}$. -/
  constPart : Matrix (Fin d) (Fin d) ℝ
  /-- Radial linear coefficient $a \in \mathbb{R}^d$ in $a \otimes (x - x_T)$. -/
  linearCoeff : Fin d → ℝ

namespace LocalMatrixRT0

variable {d : ℕ}

instance : Zero (LocalMatrixRT0 d) := ⟨⟨0, 0⟩⟩

instance : Add (LocalMatrixRT0 d) :=
  ⟨fun τ₁ τ₂ ↦ ⟨τ₁.constPart + τ₂.constPart, τ₁.linearCoeff + τ₂.linearCoeff⟩⟩

instance : Neg (LocalMatrixRT0 d) := ⟨fun τ ↦ ⟨-τ.constPart, -τ.linearCoeff⟩⟩

instance : Sub (LocalMatrixRT0 d) :=
  ⟨fun τ₁ τ₂ ↦ ⟨τ₁.constPart - τ₂.constPart, τ₁.linearCoeff - τ₂.linearCoeff⟩⟩

instance : SMul ℝ (LocalMatrixRT0 d) :=
  ⟨fun c τ ↦ ⟨c • τ.constPart, c • τ.linearCoeff⟩⟩

@[simp, grind =] theorem zero_constPart : (0 : LocalMatrixRT0 d).constPart = 0 := rfl

@[simp, grind =] theorem zero_linearCoeff : (0 : LocalMatrixRT0 d).linearCoeff = 0 := rfl

@[simp, grind =] theorem add_constPart (τ₁ τ₂ : LocalMatrixRT0 d) :
    (τ₁ + τ₂).constPart = τ₁.constPart + τ₂.constPart := rfl

@[simp, grind =] theorem add_linearCoeff (τ₁ τ₂ : LocalMatrixRT0 d) :
    (τ₁ + τ₂).linearCoeff = τ₁.linearCoeff + τ₂.linearCoeff := rfl

@[simp, grind =] theorem neg_constPart (τ : LocalMatrixRT0 d) : (-τ).constPart = -τ.constPart := rfl

@[simp, grind =] theorem neg_linearCoeff (τ : LocalMatrixRT0 d) :
    (-τ).linearCoeff = -τ.linearCoeff := rfl

@[simp, grind =] theorem sub_constPart (τ₁ τ₂ : LocalMatrixRT0 d) :
    (τ₁ - τ₂).constPart = τ₁.constPart - τ₂.constPart := rfl

@[simp, grind =] theorem sub_linearCoeff (τ₁ τ₂ : LocalMatrixRT0 d) :
    (τ₁ - τ₂).linearCoeff = τ₁.linearCoeff - τ₂.linearCoeff := rfl

@[simp, grind =] theorem smul_constPart (c : ℝ) (τ : LocalMatrixRT0 d) :
    (c • τ).constPart = c • τ.constPart := rfl

@[simp, grind =] theorem smul_linearCoeff (c : ℝ) (τ : LocalMatrixRT0 d) :
    (c • τ).linearCoeff = c • τ.linearCoeff := rfl

instance : AddCommGroup (LocalMatrixRT0 d) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (LocalMatrixRT0 d) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

/-- Pointwise matrix evaluation `τ(x) = constPart + linearCoeff ⊗ (x - center)`. -/
def eval (τ : LocalMatrixRT0 d) (center x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ τ.constPart r c + τ.linearCoeff r * (x.ofLp c - center.ofLp c)

theorem eval_def (τ : LocalMatrixRT0 d) (center x : EuclideanSpace ℝ (Fin d)) :
    τ.eval center x =
      Matrix.of fun r c ↦ τ.constPart r c + τ.linearCoeff r * (x.ofLp c - center.ofLp c) := rfl

@[simp, grind =] theorem eval_apply (τ : LocalMatrixRT0 d) (center x : EuclideanSpace ℝ (Fin d))
    (r c : Fin d) :
    τ.eval center x r c = τ.constPart r c + τ.linearCoeff r * (x.ofLp c - center.ofLp c) := rfl

@[simp] theorem eval_self (τ : LocalMatrixRT0 d) (center : EuclideanSpace ℝ (Fin d)) :
    τ.eval center center = τ.constPart := by ext r c; simp

/-- Constant row-wise divergence `div_row τ = d • τ.linearCoeff`. -/
def rowDiv (τ : LocalMatrixRT0 d) : Fin d → ℝ := (d : ℝ) • τ.linearCoeff

theorem rowDiv_def (τ : LocalMatrixRT0 d) : τ.rowDiv = (d : ℝ) • τ.linearCoeff := rfl

@[simp, grind =] theorem rowDiv_apply (τ : LocalMatrixRT0 d) (r : Fin d) :
    τ.rowDiv r = (d : ℝ) * τ.linearCoeff r := rfl

@[simp] theorem rowDiv_zero : (0 : LocalMatrixRT0 d).rowDiv = 0 := by ext r; simp

@[simp] theorem rowDiv_add (τ₁ τ₂ : LocalMatrixRT0 d) :
    (τ₁ + τ₂).rowDiv = τ₁.rowDiv + τ₂.rowDiv := by ext r; simp [mul_add]

@[simp] theorem rowDiv_sub (τ₁ τ₂ : LocalMatrixRT0 d) :
    (τ₁ - τ₂).rowDiv = τ₁.rowDiv - τ₂.rowDiv := by ext r; simp [mul_sub]

@[simp] theorem rowDiv_neg (τ : LocalMatrixRT0 d) : (-τ).rowDiv = -τ.rowDiv := by ext r; simp

@[simp] theorem rowDiv_smul (c : ℝ) (τ : LocalMatrixRT0 d) :
    (c • τ).rowDiv = c • τ.rowDiv := by ext r; simp [mul_left_comm]

/-- Normal traction `τ(x_F) n = C n + ((x_F - center) · n) • a` on a face through `xFace` with
outward normal `normal`. -/
def normalTrace (τ : LocalMatrixRT0 d) (center xFace normal : EuclideanSpace ℝ (Fin d)) :
    Fin d → ℝ :=
  τ.constPart.mulVec normal.ofLp +
    (∑ j : Fin d, (xFace.ofLp j - center.ofLp j) * normal.ofLp j) • τ.linearCoeff

theorem normalTrace_def (τ : LocalMatrixRT0 d) (center xFace normal : EuclideanSpace ℝ (Fin d)) :
    τ.normalTrace center xFace normal =
      τ.constPart.mulVec normal.ofLp +
        (∑ j : Fin d, (xFace.ofLp j - center.ofLp j) * normal.ofLp j) • τ.linearCoeff := rfl

@[simp, grind =] theorem normalTrace_apply (τ : LocalMatrixRT0 d)
    (center xFace normal : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    τ.normalTrace center xFace normal r =
      τ.constPart.mulVec normal.ofLp r +
        (∑ j : Fin d, (xFace.ofLp j - center.ofLp j) * normal.ofLp j) * τ.linearCoeff r := rfl

/-- `(τ.eval center x).mulVec normal.ofLp = τ.normalTrace center x normal`. -/
theorem eval_mulVec_eq_normalTrace (τ : LocalMatrixRT0 d)
    (center x normal : EuclideanSpace ℝ (Fin d)) :
    (τ.eval center x).mulVec normal.ofLp = τ.normalTrace center x normal := by
  ext r
  simp only [Matrix.mulVec, dotProduct, eval_apply, normalTrace_apply, add_mul,
    Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Constancy of `normalTrace` on any hyperplane orthogonal to `normal`. -/
theorem normalTrace_eq_of_inner_sub_eq_zero (τ : LocalMatrixRT0 d)
    (center x xFace normal : EuclideanSpace ℝ (Fin d))
    (horth : ⟪x - xFace, normal⟫_ℝ = 0) :
    τ.normalTrace center x normal = τ.normalTrace center xFace normal := by
  have hsum : ∑ j : Fin d, (x.ofLp j - center.ofLp j) * normal.ofLp j =
      ∑ j : Fin d, (xFace.ofLp j - center.ofLp j) * normal.ofLp j := by
    rw [PiLp.inner_apply] at horth
    have h0 : ∑ j : Fin d, (x.ofLp j - xFace.ofLp j) * normal.ofLp j = 0 := by
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
        horth
    have hsplit : ∑ j : Fin d, (x.ofLp j - center.ofLp j) * normal.ofLp j -
        ∑ j : Fin d, (xFace.ofLp j - center.ofLp j) * normal.ofLp j =
        ∑ j : Fin d, (x.ofLp j - xFace.ofLp j) * normal.ofLp j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  simp only [normalTrace_def, hsum]

end LocalMatrixRT0

variable {d : ℕ}

/-- Pointwise Frobenius factorization of rank-one outer products:
`∑ i, ∑ j, (a₁ i * y j) * (a₂ i * y j) = (∑ i, a₁ i * a₂ i) * (∑ j, y j ^ 2)`. -/
theorem sum_outerProduct_mul_outerProduct (a₁ a₂ y : Fin d → ℝ) :
    ∑ i : Fin d, ∑ j : Fin d, (a₁ i * y j) * (a₂ i * y j) =
      (∑ i : Fin d, a₁ i * a₂ i) * (∑ j : Fin d, y j ^ 2) := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise Frobenius inner product expansion of two centered `LocalMatrixRT0 d` elements. -/
theorem frobenius_inner_localMatrixRT0_eval (τ₁ τ₂ : LocalMatrixRT0 d)
    (center x : EuclideanSpace ℝ (Fin d)) :
    ⟪τ₁.eval center x, τ₂.eval center x⟫_ℝ =
      ⟪τ₁.constPart, τ₂.constPart⟫_ℝ +
        (∑ i : Fin d, ∑ j : Fin d,
          τ₁.constPart i j * (τ₂.linearCoeff i * (x.ofLp j - center.ofLp j))) +
        (∑ i : Fin d, ∑ j : Fin d,
          (τ₁.linearCoeff i * (x.ofLp j - center.ofLp j)) * τ₂.constPart i j) +
        (∑ i : Fin d, τ₁.linearCoeff i * τ₂.linearCoeff i) *
          (∑ j : Fin d, (x.ofLp j - center.ofLp j) ^ 2) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    ← sum_outerProduct_mul_outerProduct τ₁.linearCoeff τ₂.linearCoeff
      (fun j ↦ x.ofLp j - center.ofLp j)]
  simp only [LocalMatrixRT0.eval_apply, add_mul, mul_add, Finset.sum_add_distrib]; ring

/-- Exact $L^2(T)$ inner product on centered `LocalMatrixRT0 d` elements:
`vol · (C₁ : C₂) + J · (a₁ · a₂)`, where `J = ∫_T ‖x - x_T‖² dx`. -/
def localRT0Inner (vol J : ℝ) (τ₁ τ₂ : LocalMatrixRT0 d) : ℝ :=
  vol * (∑ i : Fin d, ∑ j : Fin d, τ₁.constPart i j * τ₂.constPart i j) +
    J * (∑ i : Fin d, τ₁.linearCoeff i * τ₂.linearCoeff i)

theorem localRT0Inner_def (vol J : ℝ) (τ₁ τ₂ : LocalMatrixRT0 d) :
    localRT0Inner vol J τ₁ τ₂ =
      vol * (∑ i : Fin d, ∑ j : Fin d, τ₁.constPart i j * τ₂.constPart i j) +
        J * (∑ i : Fin d, τ₁.linearCoeff i * τ₂.linearCoeff i) := rfl

/-- `localRT0Inner` expressed via the `TauCeti` Frobenius inner product and `dotProduct`. -/
theorem localRT0Inner_eq_frobenius (vol J : ℝ) (τ₁ τ₂ : LocalMatrixRT0 d) :
    localRT0Inner vol J τ₁ τ₂ =
      vol * ⟪τ₁.constPart, τ₂.constPart⟫_ℝ + J * dotProduct τ₁.linearCoeff τ₂.linearCoeff := by
  rw [localRT0Inner_def, Matrix.frobenius_real_inner_eq_sum_mul, dotProduct]

theorem localRT0Inner_symm (vol J : ℝ) (τ₁ τ₂ : LocalMatrixRT0 d) :
    localRT0Inner vol J τ₁ τ₂ = localRT0Inner vol J τ₂ τ₁ := by
  simp only [localRT0Inner_def]
  congr 1
  · exact congrArg (vol * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  · exact congrArg (J * ·) (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

@[simp] theorem localRT0Inner_zero_left (vol J : ℝ) (τ : LocalMatrixRT0 d) :
    localRT0Inner vol J 0 τ = 0 := by simp [localRT0Inner_def]

@[simp] theorem localRT0Inner_zero_right (vol J : ℝ) (τ : LocalMatrixRT0 d) :
    localRT0Inner vol J τ 0 = 0 := by simp [localRT0Inner_def]

theorem localRT0Inner_add_left (vol J : ℝ) (τ₁ τ₂ σ : LocalMatrixRT0 d) :
    localRT0Inner vol J (τ₁ + τ₂) σ = localRT0Inner vol J τ₁ σ + localRT0Inner vol J τ₂ σ := by
  simp only [localRT0Inner_def, LocalMatrixRT0.add_constPart, LocalMatrixRT0.add_linearCoeff,
    Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  ring

theorem localRT0Inner_smul_left (vol J c : ℝ) (τ₁ τ₂ : LocalMatrixRT0 d) :
    localRT0Inner vol J (c • τ₁) τ₂ = c * localRT0Inner vol J τ₁ τ₂ := by
  simp only [localRT0Inner_def, LocalMatrixRT0.smul_constPart, LocalMatrixRT0.smul_linearCoeff,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Nonnegativity of `localRT0Inner vol J τ τ` for `0 ≤ vol` and `0 ≤ J`. -/
theorem localRT0Inner_self_nonneg {vol J : ℝ} (hvol : 0 ≤ vol) (hJ : 0 ≤ J)
    (τ : LocalMatrixRT0 d) : 0 ≤ localRT0Inner vol J τ τ :=
  add_nonneg (mul_nonneg hvol (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_self_nonneg _)) (mul_nonneg hJ (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- Positive definiteness of `localRT0Inner` for `0 < vol` and `0 < J`. -/
theorem localRT0Inner_self_eq_zero_iff {vol J : ℝ} (hvol : 0 < vol) (hJ : 0 < J)
    {τ : LocalMatrixRT0 d} : localRT0Inner vol J τ τ = 0 ↔ τ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact localRT0Inner_zero_left vol J 0⟩
  rw [localRT0Inner_def] at h
  have h1_nn : 0 ≤ vol * ∑ i : Fin d, ∑ j : Fin d, τ.constPart i j * τ.constPart i j :=
    mul_nonneg hvol.le (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have h2_nn : 0 ≤ J * ∑ i : Fin d, τ.linearCoeff i * τ.linearCoeff i :=
    mul_nonneg hJ.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have h1 := (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg h1_nn h2_nn).mp h).1).resolve_left hvol.ne'
  have h2 := (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg h1_nn h2_nn).mp h).2).resolve_left hJ.ne'
  ext i j
  · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp h1 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_self_nonneg _).mp hi j (Finset.mem_univ j))
  · exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      mul_self_nonneg _).mp h2 i (Finset.mem_univ i))

/-- RT–CR stabilization weight `α_T = d² · vol / J` (`J = ∫_T ‖x - x_T‖² dx`). -/
noncomputable def rtcrWeight (d : ℕ) (vol J : ℝ) : ℝ := (d : ℝ) ^ 2 * vol / J

theorem rtcrWeight_def (d : ℕ) (vol J : ℝ) : rtcrWeight d vol J = (d : ℝ) ^ 2 * vol / J := rfl

theorem rtcrWeight_pos [NeZero d] {vol J : ℝ} (hvol : 0 < vol) (hJ : 0 < J) :
    0 < rtcrWeight d vol J := by
  rw [rtcrWeight_def]
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  positivity

/-- Local Marini / Huang–Tang lifting operator `H_T(v, ψ) ∈ LocalMatrixRT0 d`. -/
noncomputable def localRTCRLifting (d : ℕ) (vol J : ℝ) (gradV meanPsi : Fin d → ℝ)
    (gradPsi : Matrix (Fin d) (Fin d) ℝ) : LocalMatrixRT0 d where
  constPart := gradPsi
  linearCoeff := ((d : ℝ) * vol / J) • (meanPsi - gradV)

theorem localRTCRLifting_def (d : ℕ) (vol J : ℝ) (gradV meanPsi : Fin d → ℝ)
    (gradPsi : Matrix (Fin d) (Fin d) ℝ) :
    localRTCRLifting d vol J gradV meanPsi gradPsi =
      ⟨gradPsi, ((d : ℝ) * vol / J) • (meanPsi - gradV)⟩ := rfl

@[simp, grind =] theorem localRTCRLifting_constPart (d : ℕ) (vol J : ℝ)
    (gradV meanPsi : Fin d → ℝ) (gradPsi : Matrix (Fin d) (Fin d) ℝ) :
    (localRTCRLifting d vol J gradV meanPsi gradPsi).constPart = gradPsi := rfl

@[simp, grind =] theorem localRTCRLifting_linearCoeff (d : ℕ) (vol J : ℝ)
    (gradV meanPsi : Fin d → ℝ) (gradPsi : Matrix (Fin d) (Fin d) ℝ) :
    (localRTCRLifting d vol J gradV meanPsi gradPsi).linearCoeff =
      ((d : ℝ) * vol / J) • (meanPsi - gradV) := rfl

/-- Row-wise divergence of `localRTCRLifting` equals `rtcrWeight d vol J • (meanPsi - gradV)`. -/
theorem rowDiv_localRTCRLifting (d : ℕ) (vol J : ℝ) (gradV meanPsi : Fin d → ℝ)
    (gradPsi : Matrix (Fin d) (Fin d) ℝ) :
    (localRTCRLifting d vol J gradV meanPsi gradPsi).rowDiv =
      rtcrWeight d vol J • (meanPsi - gradV) := by
  ext r; simp only [LocalMatrixRT0.rowDiv_apply, localRTCRLifting_linearCoeff, Pi.smul_apply,
    smul_eq_mul, rtcrWeight_def]; ring

/-- **Exact local RT–CR energy identity**: for `J ≠ 0`,
`localRT0Inner vol J (H_T(u, φ)) (H_T(v, ψ))`
`= vol · (gradPhi : gradPsi) + rtcrWeight d vol J · vol · ((meanPhi - gradU) · (meanPsi - gradV))`.
-/
theorem localRT0Inner_localRTCRLifting {vol J : ℝ} (hJ : J ≠ 0)
    (gradU meanPhi gradV meanPsi : Fin d → ℝ) (gradPhi gradPsi : Matrix (Fin d) (Fin d) ℝ) :
    localRT0Inner vol J
        (localRTCRLifting d vol J gradU meanPhi gradPhi)
        (localRTCRLifting d vol J gradV meanPsi gradPsi) =
      vol * (∑ i : Fin d, ∑ j : Fin d, gradPhi i j * gradPsi i j) +
        rtcrWeight d vol J * vol *
          (∑ i : Fin d, (meanPhi i - gradU i) * (meanPsi i - gradV i)) := by
  simp only [localRT0Inner_def, localRTCRLifting_constPart, localRTCRLifting_linearCoeff,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, rtcrWeight_def]
  congr 1
  have hfac : ∀ i : Fin d,
      ((d : ℝ) * vol / J * (meanPhi i - gradU i)) *
        ((d : ℝ) * vol / J * (meanPsi i - gradV i)) =
      ((d : ℝ) * vol / J) ^ 2 * ((meanPhi i - gradU i) * (meanPsi i - gradV i)) := fun i ↦ by ring
  simp_rw [hfac, ← Finset.mul_sum, ← mul_assoc]
  congr 1; field_simp [hJ]

/-- **Exact local RT–CR integration-by-parts identity**: for `J ≠ 0` and `τ : LocalMatrixRT0 d`,
`localRT0Inner vol J (H_T(v, ψ)) τ`
`= vol · (gradPsi : τ.constPart) + vol · ((meanPsi - gradV) · τ.rowDiv)`. -/
theorem localRT0Inner_localRTCRLifting_right {vol J : ℝ} (hJ : J ≠ 0)
    (gradV meanPsi : Fin d → ℝ) (gradPsi : Matrix (Fin d) (Fin d) ℝ) (τ : LocalMatrixRT0 d) :
    localRT0Inner vol J (localRTCRLifting d vol J gradV meanPsi gradPsi) τ =
      vol * (∑ i : Fin d, ∑ j : Fin d, gradPsi i j * τ.constPart i j) +
        vol * (∑ i : Fin d, (meanPsi i - gradV i) * τ.rowDiv i) := by
  simp only [localRT0Inner_def, localRTCRLifting_constPart, localRTCRLifting_linearCoeff,
    LocalMatrixRT0.rowDiv_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hJ]

/-- **Exact local RT–CR boundary-flux IBP identity**: pairing the lifting of
`(gradV, Π_CR(faceAvgsPsi))` against any `τ : LocalMatrixRT0 d` yields
`-vol · (gradV · div_row τ) + ∑ i, |F_i| · ⟨faceAvgsPsi i, τ.normalTrace x_T m_i n_i⟩`. -/
theorem localRT0Inner_localRTCRLifting_eq_boundary_sum [NeZero d]
    {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {vol J : ℝ} (hJ : J ≠ 0)
    {faceArea : Fin (d + 1) → ℝ} {outwardNormal : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hgeom : HasAffineDivergenceIdentity T vol faceArea outwardNormal)
    (gradV : Fin d → ℝ) (faceAvgsPsi : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (τ : LocalMatrixRT0 d) :
    localRT0Inner vol J
        (localRTCRLifting d vol J gradV
          ((localCRInterpolant T faceAvgsPsi (simplexBarycenter T)).ofLp)
          (affineGradMatrix (localCRInterpolant T faceAvgsPsi))) τ =
      -vol * (∑ r : Fin d, gradV r * τ.rowDiv r) +
        ∑ i : Fin (d + 1), faceArea i *
          ∑ r : Fin d, (faceAvgsPsi i).ofLp r *
            τ.normalTrace (simplexBarycenter T) (crFaceBarycenter T i) (outwardNormal i) r := by
  rw [localRT0Inner_localRTCRLifting_right hJ]
  have hterm1 :
      vol * (∑ r : Fin d, ∑ c : Fin d,
        affineGradMatrix (localCRInterpolant T faceAvgsPsi) r c * τ.constPart r c) =
      ∑ i : Fin (d + 1), faceArea i *
        ∑ r : Fin d, (faceAvgsPsi i).ofLp r * τ.constPart.mulVec (outwardNormal i).ofLp r := by
    have hrow : ∀ r c : Fin d,
        vol * affineGradMatrix (localCRInterpolant T faceAvgsPsi) r c =
          ∑ i : Fin (d + 1), faceArea i * (faceAvgsPsi i).ofLp r * (outwardNormal i).ofLp c := by
      intro r c
      have hg := hgeom (localCRInterpolant T (fun i ↦ (faceAvgsPsi i).ofLp r))
      have hgc := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp c) hg
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        localCRInterpolant_apply_crFaceBarycenter] at hgc
      rw [affineGradMatrix_row_eq_affineGrad, affineComp_localCRInterpolant]; exact hgc
    calc
      vol * ∑ r : Fin d, ∑ c : Fin d,
            affineGradMatrix (localCRInterpolant T faceAvgsPsi) r c * τ.constPart r c
          = ∑ r : Fin d, ∑ c : Fin d,
              (vol * affineGradMatrix (localCRInterpolant T faceAvgsPsi) r c) *
                τ.constPart r c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ r : Fin d, ∑ c : Fin d,
            (∑ i : Fin (d + 1), faceArea i * (faceAvgsPsi i).ofLp r * (outwardNormal i).ofLp c) *
              τ.constPart r c :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hrow r c]
      _ = ∑ i : Fin (d + 1), faceArea i *
            ∑ r : Fin d, (faceAvgsPsi i).ofLp r * τ.constPart.mulVec (outwardNormal i).ofLp r := by
            simp_rw [Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]; conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hterm2 :
      vol * (∑ r : Fin d,
        (localCRInterpolant T faceAvgsPsi (simplexBarycenter T)).ofLp r * τ.rowDiv r) =
      ∑ i : Fin (d + 1), faceArea i *
        ∑ r : Fin d, (faceAvgsPsi i).ofLp r *
          ((∑ c : Fin d, ((crFaceBarycenter T i).ofLp c - (simplexBarycenter T).ofLp c) *
            (outwardNormal i).ofLp c) * τ.linearCoeff r) := by
    have hmom : ∀ i : Fin (d + 1),
        faceArea i * (∑ c : Fin d,
          ((crFaceBarycenter T i).ofLp c - (simplexBarycenter T).ofLp c) *
            (outwardNormal i).ofLp c) = (d : ℝ) / ((d : ℝ) + 1) * vol := fun i ↦ by
      have hm := faceArea_mul_inner_crFaceBarycenter_sub_simplexBarycenter hgeom i
      rw [PiLp.inner_apply] at hm
      simpa only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
        using hm
    simp_rw [localCRInterpolant_apply_simplexBarycenter, LocalMatrixRT0.rowDiv_apply,
      WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    calc
      vol * ∑ r : Fin d, (((d : ℝ) + 1)⁻¹ * ∑ i : Fin (d + 1), (faceAvgsPsi i).ofLp r) *
            ((d : ℝ) * τ.linearCoeff r)
          = ∑ r : Fin d, ∑ i : Fin (d + 1),
              ((d : ℝ) / ((d : ℝ) + 1) * vol) * ((faceAvgsPsi i).ofLp r * τ.linearCoeff r) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin (d + 1), ∑ r : Fin d,
            (faceArea i * ∑ c : Fin d,
              ((crFaceBarycenter T i).ofLp c - (simplexBarycenter T).ofLp c) *
                (outwardNormal i).ofLp c) * ((faceAvgsPsi i).ofLp r * τ.linearCoeff r) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hmom i]
      _ = ∑ i : Fin (d + 1), faceArea i *
            ∑ r : Fin d, (faceAvgsPsi i).ofLp r *
              ((∑ c : Fin d, ((crFaceBarycenter T i).ofLp c - (simplexBarycenter T).ofLp c) *
                (outwardNormal i).ofLp c) * τ.linearCoeff r) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum Finset.univ (fun r : Fin d ↦
              (faceAvgsPsi i).ofLp r *
                ((∑ c : Fin d, ((crFaceBarycenter T i).ofLp c - (simplexBarycenter T).ofLp c) *
                  (outwardNormal i).ofLp c) * τ.linearCoeff r)) (faceArea i)]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            ring
  have hsplit :
      vol * (∑ r : Fin d,
        ((localCRInterpolant T faceAvgsPsi (simplexBarycenter T)).ofLp r - gradV r) *
          τ.rowDiv r) =
      vol * (∑ r : Fin d,
        (localCRInterpolant T faceAvgsPsi (simplexBarycenter T)).ofLp r * τ.rowDiv r) -
      vol * (∑ r : Fin d, gradV r * τ.rowDiv r) := by
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [hsplit, hterm1, hterm2]
  have hcomb :
      (∑ i : Fin (d + 1), faceArea i *
        ∑ r : Fin d, (faceAvgsPsi i).ofLp r * τ.constPart.mulVec (outwardNormal i).ofLp r) +
      (∑ i : Fin (d + 1), faceArea i *
        ∑ r : Fin d, (faceAvgsPsi i).ofLp r *
          ((∑ c : Fin d, ((crFaceBarycenter T i).ofLp c - (simplexBarycenter T).ofLp c) *
            (outwardNormal i).ofLp c) * τ.linearCoeff r)) =
      ∑ i : Fin (d + 1), faceArea i *
        ∑ r : Fin d, (faceAvgsPsi i).ofLp r *
          τ.normalTrace (simplexBarycenter T) (crFaceBarycenter T i) (outwardNormal i) r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [LocalMatrixRT0.normalTrace_apply, mul_add]
  linarith

/-- Local inverse reconstruction from `τ : LocalMatrixRT0 d` recovering
`(gradPsi, meanPsi - gradV) = (τ.constPart, (J / (d · vol)) • τ.linearCoeff)`. -/
noncomputable def localCRFromRT0 (d : ℕ) (vol J : ℝ) (τ : LocalMatrixRT0 d) :
    Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) :=
  (τ.constPart, (J / ((d : ℝ) * vol)) • τ.linearCoeff)

theorem localCRFromRT0_def (d : ℕ) (vol J : ℝ) (τ : LocalMatrixRT0 d) :
    localCRFromRT0 d vol J τ = (τ.constPart, (J / ((d : ℝ) * vol)) • τ.linearCoeff) := rfl

@[simp, grind =] theorem localCRFromRT0_fst (d : ℕ) (vol J : ℝ) (τ : LocalMatrixRT0 d) :
    (localCRFromRT0 d vol J τ).1 = τ.constPart := rfl

@[simp, grind =] theorem localCRFromRT0_snd (d : ℕ) (vol J : ℝ) (τ : LocalMatrixRT0 d) :
    (localCRFromRT0 d vol J τ).2 = (J / ((d : ℝ) * vol)) • τ.linearCoeff := rfl

/-- Left-inverse identity: `localCRFromRT0` inverts `localRTCRLifting`. -/
theorem localCRFromRT0_localRTCRLifting [NeZero d] {vol J : ℝ} (hvol : vol ≠ 0) (hJ : J ≠ 0)
    (gradV meanPsi : Fin d → ℝ) (gradPsi : Matrix (Fin d) (Fin d) ℝ) :
    localCRFromRT0 d vol J (localRTCRLifting d vol J gradV meanPsi gradPsi) =
      (gradPsi, meanPsi - gradV) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext r c
  · rfl
  · simp only [localCRFromRT0_snd, localRTCRLifting_linearCoeff, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply]
    field_simp [hd, hvol, hJ]

/-- Right-inverse identity: `localRTCRLifting` inverts `localCRFromRT0`. -/
theorem localRTCRLifting_localCRFromRT0 [NeZero d] {vol J : ℝ} (hvol : vol ≠ 0) (hJ : J ≠ 0)
    (gradV : Fin d → ℝ) (τ : LocalMatrixRT0 d) :
    localRTCRLifting d vol J gradV (gradV + (localCRFromRT0 d vol J τ).2)
      (localCRFromRT0 d vol J τ).1 = τ := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  ext r c
  · rfl
  · simp only [localRTCRLifting_linearCoeff, localCRFromRT0_snd, add_sub_cancel_left,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hd, hvol, hJ]

/-- Exact linear equivalence `(Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] LocalMatrixRT0 d`. -/
noncomputable def localRTCREquiv [NeZero d] {vol J : ℝ} (hvol : vol ≠ 0) (hJ : J ≠ 0) :
    (Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] LocalMatrixRT0 d where
  toFun p := localRTCRLifting d vol J 0 p.2 p.1
  map_add' p q := by
    ext r c
    · rfl
    · simp [localRTCRLifting_linearCoeff, mul_add]
  map_smul' c p := by
    ext r j
    · rfl
    · simp [localRTCRLifting_linearCoeff, mul_left_comm]
  invFun := localCRFromRT0 d vol J
  left_inv p := by simpa only [sub_zero] using localCRFromRT0_localRTCRLifting hvol hJ 0 p.2 p.1
  right_inv τ := by simpa only [zero_add] using localRTCRLifting_localCRFromRT0 hvol hJ 0 τ

@[simp, grind =] theorem localRTCREquiv_apply [NeZero d] {vol J : ℝ} (hvol : vol ≠ 0) (hJ : J ≠ 0)
    (p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) :
    localRTCREquiv hvol hJ p = localRTCRLifting d vol J 0 p.2 p.1 := rfl

@[simp, grind =] theorem localRTCREquiv_symm_apply [NeZero d] {vol J : ℝ} (hvol : vol ≠ 0)
    (hJ : J ≠ 0) (τ : LocalMatrixRT0 d) :
    (localRTCREquiv hvol hJ).symm τ = localCRFromRT0 d vol J τ := rfl

end LocalMatrixRT0Section

/-! ### 4. Concrete 2D Reference Right Triangle Witness -/

section ReferenceTriangle2D

/-- Vertices `(0, 0)`, `(1, 0)`, `(0, 1)` of the 2D reference right triangle. -/
def refTriangle2DPoints : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

/-- The 2D reference right triangle `conv{(0, 0), (1, 0), (0, 1)}` as an `Affine.Simplex`. -/
noncomputable def refTriangle2D : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 where
  points := refTriangle2DPoints
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ refTriangle2DPoints 0,
      Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hc
    let i1 : {x : Fin 3 // x ≠ 0} := ⟨1, by decide⟩
    let i2 : {x : Fin 3 // x ≠ 0} := ⟨2, by decide⟩
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) = {i1, i2} := by
      ext ⟨x, hx⟩; fin_cases x <;> simp [i1, i2] at hx ⊢
    rw [huniv, Finset.sum_pair (by decide : i1 ≠ i2)] at h0 h1
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, WithLp.ofLp_sub,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.sub_apply, smul_eq_mul, vsub_eq_sub,
      refTriangle2DPoints, i1, i2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    rcases i with ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · exact h0
    · exact h1

@[simp] theorem refTriangle2D_points_zero :
    refTriangle2D.points 0 = WithLp.toLp 2 ![(0 : ℝ), 0] := rfl

@[simp] theorem refTriangle2D_points_one :
    refTriangle2D.points 1 = WithLp.toLp 2 ![(1 : ℝ), 0] := rfl

@[simp] theorem refTriangle2D_points_two :
    refTriangle2D.points 2 = WithLp.toLp 2 ![(0 : ℝ), 1] := rfl

/-- Exact barycenter `(1/3, 1/3)` of `refTriangle2D`. -/
theorem simplexBarycenter_refTriangle2D :
    simplexBarycenter refTriangle2D = WithLp.toLp 2 ![(1 / 3 : ℝ), 1 / 3] := by
  rw [simplexBarycenter_eq_sum, Fin.sum_univ_three]
  ext j; fin_cases j <;> simp <;> norm_num

/-- Explicit face barycenters `(1/2, 1/2)`, `(0, 1/2)`, `(1/2, 0)` of `refTriangle2D`. -/
theorem crFaceBarycenter_refTriangle2D :
    crFaceBarycenter refTriangle2D 0 = WithLp.toLp 2 ![(1 / 2 : ℝ), 1 / 2] ∧
    crFaceBarycenter refTriangle2D 1 = WithLp.toLp 2 ![(0 : ℝ), 1 / 2] ∧
    crFaceBarycenter refTriangle2D 2 = WithLp.toLp 2 ![(1 / 2 : ℝ), 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [crFaceBarycenter_eq_affineCombination, Finset.affineCombination_eq_linear_combination _ _ _
      (sum_crFaceWeights 0), Fin.sum_univ_three]
    ext j; fin_cases j <;> simp
  · rw [crFaceBarycenter_eq_affineCombination, Finset.affineCombination_eq_linear_combination _ _ _
      (sum_crFaceWeights 1), Fin.sum_univ_three]
    ext j; fin_cases j <;> simp
  · rw [crFaceBarycenter_eq_affineCombination, Finset.affineCombination_eq_linear_combination _ _ _
      (sum_crFaceWeights 2), Fin.sum_univ_three]
    ext j; fin_cases j <;> simp

/-- Explicit barycentric coordinates on `refTriangle2D`. -/
theorem barycentricCoord_refTriangle2D (x : EuclideanSpace ℝ (Fin 2)) :
    barycentricCoord refTriangle2D 0 x = 1 - x.ofLp 0 - x.ofLp 1 ∧
    barycentricCoord refTriangle2D 1 x = x.ofLp 0 ∧
    barycentricCoord refTriangle2D 2 x = x.ofLp 1 := by
  have h1 : barycentricCoord refTriangle2D 1 = (EuclideanSpace.projₗ (0 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_simplex refTriangle2D fun j ↦ ?_
    rw [barycentricCoord_apply_vertex]; fin_cases j <;> simp [refTriangle2D, refTriangle2DPoints]
  have h2 : barycentricCoord refTriangle2D 2 = (EuclideanSpace.projₗ (1 : Fin 2)).toAffineMap := by
    refine affineMap_ext_on_simplex refTriangle2D fun j ↦ ?_
    rw [barycentricCoord_apply_vertex]; fin_cases j <;> simp [refTriangle2D, refTriangle2DPoints]
  have hx1 : barycentricCoord refTriangle2D 1 x = x.ofLp 0 := by rw [h1]; rfl
  have hx2 : barycentricCoord refTriangle2D 2 x = x.ofLp 1 := by rw [h2]; rfl
  have hsum := sum_barycentricCoord refTriangle2D x
  rw [Fin.sum_univ_three, hx1, hx2] at hsum; exact ⟨by linarith, hx1, hx2⟩

/-- Explicit $\mathrm{CR}_1$ basis gradients on `refTriangle2D`: `(2, 2)`, `(-2, 0)`, `(0, -2)`. -/
theorem affineGrad_crBasis_refTriangle2D :
    affineGrad (crBasis refTriangle2D 0) = WithLp.toLp 2 ![(2 : ℝ), 2] ∧
    affineGrad (crBasis refTriangle2D 1) = WithLp.toLp 2 ![(-2 : ℝ), 0] ∧
    affineGrad (crBasis refTriangle2D 2) = WithLp.toLp 2 ![(0 : ℝ), -2] := by
  have hdiff : ∀ (i : Fin 3) (c : Fin 2),
      (affineGrad (crBasis refTriangle2D i)).ofLp c =
        crBasis refTriangle2D i (EuclideanSpace.single c (1 : ℝ)) - crBasis refTriangle2D i 0 := by
    intro i c
    have h := inner_affineGrad_sub (crBasis refTriangle2D i) 0 (EuclideanSpace.single c (1 : ℝ))
    rw [sub_zero, EuclideanSpace.inner_single_right] at h
    simpa only [one_mul, RCLike.conj_to_real] using h
  refine ⟨?_, ?_, ?_⟩
  · ext c; rw [hdiff 0 c, crBasis_apply, crBasis_apply,
      (barycentricCoord_refTriangle2D _).1, (barycentricCoord_refTriangle2D _).1]
    fin_cases c <;> simp
  · ext c; rw [hdiff 1 c, crBasis_apply, crBasis_apply,
      (barycentricCoord_refTriangle2D _).2.1, (barycentricCoord_refTriangle2D _).2.1]
    fin_cases c <;> simp
  · ext c; rw [hdiff 2 c, crBasis_apply, crBasis_apply,
      (barycentricCoord_refTriangle2D _).2.2, (barycentricCoord_refTriangle2D _).2.2]
    fin_cases c <;> simp

/-- Facet lengths `(√2, 1, 1)` of `refTriangle2D`. -/
noncomputable def refTriangle2DFaceArea : Fin 3 → ℝ := ![Real.sqrt 2, 1, 1]

/-- Outward unit normals `((1/√2, 1/√2), (-1, 0), (0, -1))` of `refTriangle2D`. -/
noncomputable def refTriangle2DNormal : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2],
    WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, -1]]

/-- Every outward normal of `refTriangle2D` has unit Euclidean norm. -/
theorem norm_refTriangle2DNormal (i : Fin 3) : ‖refTriangle2DNormal i‖ = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 2 ≠ 0 := by positivity
  rw [EuclideanSpace.norm_eq]; fin_cases i
  · change Real.sqrt (∑ j : Fin 2, ‖(WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]).ofLp j‖ ^ 2)
      = 1
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by field_simp [hpos]; linarith
    rw [this, Real.sqrt_one]
  · simp [refTriangle2DNormal, Fin.sum_univ_two]
  · simp [refTriangle2DNormal, Fin.sum_univ_two]

/-- **Exact affine divergence identity witness** on `refTriangle2D` with `vol = 1/2`. -/
theorem hasAffineDivergenceIdentity_refTriangle2D :
    HasAffineDivergenceIdentity refTriangle2D (1 / 2 : ℝ)
      refTriangle2DFaceArea refTriangle2DNormal := by
  rw [hasAffineDivergenceIdentity_iff]; intro i; fin_cases i
  · change (1 / 2 : ℝ) • affineGrad (crBasis refTriangle2D 0) =
      refTriangle2DFaceArea 0 • refTriangle2DNormal 0
    rw [affineGrad_crBasis_refTriangle2D.1]
    ext c; fin_cases c <;> simp [refTriangle2DFaceArea, refTriangle2DNormal]
  · change (1 / 2 : ℝ) • affineGrad (crBasis refTriangle2D 1) =
      refTriangle2DFaceArea 1 • refTriangle2DNormal 1
    rw [affineGrad_crBasis_refTriangle2D.2.1]
    ext c; fin_cases c <;> simp [refTriangle2DFaceArea, refTriangle2DNormal]
  · change (1 / 2 : ℝ) • affineGrad (crBasis refTriangle2D 2) =
      refTriangle2DFaceArea 2 • refTriangle2DNormal 2
    rw [affineGrad_crBasis_refTriangle2D.2.2]
    ext c; fin_cases c <;> simp [refTriangle2DFaceArea, refTriangle2DNormal]

/-- Exact RT–CR weight on `refTriangle2D` (`vol = 1/2`, `J = 1/18`): `rtcrWeight = 36`. -/
theorem rtcrWeight_refTriangle2D : rtcrWeight 2 (1 / 2 : ℝ) (1 / 18 : ℝ) = 36 := by
  rw [rtcrWeight_def]; norm_num

/-- Non-vacuity and non-tautology witness for `HasAffineDivergenceIdentity` on `refTriangle2D`. -/
theorem exists_hasAffineDivergenceIdentity_and_not :
    (∃ vol, HasAffineDivergenceIdentity refTriangle2D vol
      refTriangle2DFaceArea refTriangle2DNormal) ∧
    (∃ vol, ¬ HasAffineDivergenceIdentity refTriangle2D vol
      refTriangle2DFaceArea refTriangle2DNormal) := by
  refine ⟨⟨1 / 2, hasAffineDivergenceIdentity_refTriangle2D⟩, ⟨1, fun h ↦ ?_⟩⟩
  have h1 := hasAffineDivergenceIdentity_iff.mp h 1
  rw [affineGrad_crBasis_refTriangle2D.2.1] at h1
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h1
  simp [refTriangle2DFaceArea, refTriangle2DNormal] at h0

/-- Non-vacuity and non-tautology witness for `HasSimplexDivergenceIdentity` on `refTriangle2D`. -/
theorem exists_hasSimplexDivergenceIdentity_and_not :
    (∃ faceAvgs meanGrad,
      HasSimplexDivergenceIdentity (1 / 2 : ℝ) refTriangle2DFaceArea refTriangle2DNormal
        faceAvgs meanGrad) ∧
    (∃ faceAvgs meanGrad,
      ¬ HasSimplexDivergenceIdentity (1 / 2 : ℝ) refTriangle2DFaceArea refTriangle2DNormal
        faceAvgs meanGrad) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  let faceAvgs : Fin 3 → ℝ := ![1, 1 / 2, 1 / 2]
  have hpos : HasSimplexDivergenceIdentity (1 / 2 : ℝ) refTriangle2DFaceArea refTriangle2DNormal
      faceAvgs (WithLp.toLp 2 ![(1 : ℝ), 1]) := by
    rw [hasSimplexDivergenceIdentity_iff, Fin.sum_univ_three]
    ext c; fin_cases c <;> simp [faceAvgs, refTriangle2DFaceArea, refTriangle2DNormal] <;>
      field_simp [hsqrt] <;> ring
  refine ⟨⟨faceAvgs, WithLp.toLp 2 ![1, 1], hpos⟩, ⟨faceAvgs, 0, fun hneg ↦ ?_⟩⟩
  rw [hasSimplexDivergenceIdentity_iff] at hpos hneg
  have heq : (1 / 2 : ℝ) • (WithLp.toLp 2 ![(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) = 0 := by
    rw [hpos, ← hneg, smul_zero]
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  simp at h0

/-- Concrete nontrivial 2D lifting witness on `refTriangle2D` (`vol = 1/2`, `J = 1/18`):
lifting `gradV = 0`, `meanPsi = ![1, 0]`, `gradPsi = 1` yields `localRT0Inner = 19`. -/
theorem exists_nontrivial_localRTCRLifting_refTriangle2D :
    let τ := localRTCRLifting 2 (1 / 2 : ℝ) (1 / 18 : ℝ) 0 ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ)
    localRT0Inner (1 / 2 : ℝ) (1 / 18 : ℝ) τ τ = 19 ∧
      localCRFromRT0 2 (1 / 2 : ℝ) (1 / 18 : ℝ) τ = (1, ![1, 0]) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [localRT0Inner_localRTCRLifting (by norm_num : (1 / 18 : ℝ) ≠ 0), rtcrWeight_refTriangle2D]
    simp [Fin.sum_univ_two]; norm_num
  · simpa only [sub_zero] using
      localCRFromRT0_localRTCRLifting (d := 2) (by norm_num : (1 / 2 : ℝ) ≠ 0)
        (by norm_num : (1 / 18 : ℝ) ≠ 0) 0 ![1, 0] (1 : Matrix (Fin 2) (Fin 2) ℝ)

end ReferenceTriangle2D

end FiniteElement
