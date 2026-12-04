module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Hilbert-Space Algebraic Dual Bases, Orthogonal Projections, and Coordinate Gram Operators

This module develops finite-dimensional algebraic biorthogonal dual bases in real inner product
spaces, together with exact dual-basis and primal-basis expansion formulas for orthogonal
projections, discrete coordinate Gram equivalences, and concrete Euclidean witnesses:

1. **Hilbert-space algebraic dual basis**: for a linearly independent finite family `ψ : I → H`,
   `NumericalAnalysis.algebraicDualBasis ψ i` is defined via
   `(Matrix.gramMass LinearMap.id ψ)⁻¹`, yielding biorthogonality
   `⟪algebraicDualBasis ψ i, ψ j⟫_ℝ = δ_{ij}`, linear independence, span equality, inverse Gram
   mass matrix, duality involution `algebraicDualBasis (algebraicDualBasis ψ) = ψ`, and uniqueness
   in `Submodule.span ℝ (Set.range ψ)`.
2. **Orthogonal projection & discrete coordinate Gram operator**: explicit representations of
   `Submodule.starProjection` onto `Submodule.span ℝ (Set.range ψ)`, uniqueness of projection
   coefficients, and the coordinate Gram equivalence `NumericalAnalysis.coordGramOp` whose inverse
   maps `Module.Basis.span hψ` to `algebraicDualBasis`.
3. **Non-vacuity and sharpness witnesses**: concrete non-orthogonal witness on
   `EuclideanSpace ℝ (Fin 3)` (`exists_algebraicDualBasis_euclideanFinThree_witness`) and a
   linearly dependent singular-Gram sharpness witness
   (`exists_linearDependent_gramMass_singular_witness`).

## Main declarations

* Hilbert duals: `NumericalAnalysis.posDef_gramMass_id`,
  `NumericalAnalysis.completeSpace_span_range`,
  `NumericalAnalysis.hasOrthogonalProjection_span_range`,
  `NumericalAnalysis.algebraicDualBasis` (`_def`, `_mem_span`),
  `NumericalAnalysis.isUnit_gramMass_id`, `NumericalAnalysis.inner_algebraicDualBasis_primal`,
  `NumericalAnalysis.inner_primal_algebraicDualBasis`,
  `NumericalAnalysis.linearIndependent_algebraicDualBasis`,
  `NumericalAnalysis.primal_eq_sum_gramMass_smul_algebraicDualBasis`,
  `NumericalAnalysis.mem_span_eq_sum_inner_algebraicDualBasis`,
  `NumericalAnalysis.mem_span_eq_sum_inner_primal`,
  `NumericalAnalysis.span_algebraicDualBasis_eq`, `NumericalAnalysis.gramMass_algebraicDualBasis`,
  `NumericalAnalysis.posDef_gramMass_algebraicDualBasis`,
  `NumericalAnalysis.algebraicDualBasis_algebraicDualBasis`,
  `NumericalAnalysis.eq_algebraicDualBasis_of_mem_span_of_inner_eq`.
* Orthogonal projections & coordinate Gram operator:
  `NumericalAnalysis.starProjection_span_eq_sum_algebraicDualBasis`,
  `NumericalAnalysis.starProjection_span_eq_sum_primal_inner`,
  `NumericalAnalysis.forall_inner_sum_smul_eq_iff`,
  `NumericalAnalysis.coordGramOp` (`_def`, `_basis`, `_symm_basis`, `_algebraicDualBasis`),
  `NumericalAnalysis.coe_coordGramOp_apply`.
* Witnesses: `NumericalAnalysis.exists_algebraicDualBasis_euclideanFinThree_witness`,
  `NumericalAnalysis.exists_linearDependent_gramMass_singular_witness`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NumericalAnalysis

private lemma sum_smul_sum_smul {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (a : I → ℝ) (C : I → I → ℝ) (ψ : I → E) :
    ∑ i : I, a i • ∑ k : I, C i k • ψ k = ∑ k : I, (∑ i : I, C i k * a i) • ψ k := by
  have h1 : ∑ i : I, a i • ∑ k : I, C i k • ψ k = ∑ i : I, ∑ k : I, (C i k * a i) • ψ k :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, mul_comm]
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_smul.symm

private lemma clm_eq_on_span_range {I M : Type*} [AddCommGroup M] [Module ℝ M]
    [TopologicalSpace M] {φ : I → M} (f g : M →L[ℝ] ℝ) (h : ∀ j, f (φ j) = g (φ j))
    {w : M} (hw : w ∈ Submodule.span ℝ (Set.range φ)) : f w = g w := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hw
  rintro _ ⟨j, rfl⟩; exact h j

private lemma sum_smul_mem_span {I M : Type*} [Fintype I] [AddCommGroup M] [Module ℝ M]
    (ψ : I → M) (c : I → ℝ) : ∑ i : I, c i • ψ i ∈ Submodule.span ℝ (Set.range ψ) :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ### 1. Algebraic Dual Bases in Real Inner Product Spaces -/

section GramPosDef

variable {I H : Type*} [Finite I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a linearly independent finite family `ψ : I → H`, `Matrix.gramMass LinearMap.id ψ` is
symmetric positive definite. -/
theorem posDef_gramMass_id {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ).PosDef :=
  Matrix.posDef_gramMass hψ fun _ _ hxy ↦ Subtype.ext (by simpa using hxy)

/-- Every finite span `Submodule.span ℝ (Set.range ψ)` is complete. -/
theorem completeSpace_span_range (ψ : I → H) :
    CompleteSpace (Submodule.span ℝ (Set.range ψ)) := by
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range ψ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  exact FiniteDimensional.completeSpace ℝ _

/-- Every finite span `Submodule.span ℝ (Set.range ψ)` admits an orthogonal projection. -/
theorem hasOrthogonalProjection_span_range (ψ : I → H) :
    (Submodule.span ℝ (Set.range ψ)).HasOrthogonalProjection := by
  have hcomp : CompleteSpace (Submodule.span ℝ (Set.range ψ)) := completeSpace_span_range ψ
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

end GramPosDef

section HilbertDualBasis

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **algebraic dual basis** associated with `ψ : I → H`, defined via `(M_{id, ψ})⁻¹` as
`μ_i = ∑ j, (M_{id, ψ})⁻¹_{j i} • ψ_j`. -/
def algebraicDualBasis (ψ : I → H) (i : I) : H :=
  ∑ j : I, (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ)⁻¹ j i • ψ j

/-- Definitional unfolding of `NumericalAnalysis.algebraicDualBasis`. -/
theorem algebraicDualBasis_def (ψ : I → H) (i : I) :
    algebraicDualBasis ψ i =
      ∑ j : I, (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ)⁻¹ j i • ψ j := by rfl

/-- Every vector `algebraicDualBasis ψ i` lies in `Submodule.span ℝ (Set.range ψ)`. -/
@[simp]
theorem algebraicDualBasis_mem_span (ψ : I → H) (i : I) :
    algebraicDualBasis ψ i ∈ Submodule.span ℝ (Set.range ψ) := by
  rw [algebraicDualBasis_def]
  exact sum_smul_mem_span ψ _

/-- For a linearly independent family `ψ : I → H`, `Matrix.gramMass LinearMap.id ψ` is a unit. -/
theorem isUnit_gramMass_id {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    IsUnit (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ) :=
  (posDef_gramMass_id hψ).isUnit

/-- **Biorthogonality** of `algebraicDualBasis ψ` against `ψ` in the left slot:
`⟪algebraicDualBasis ψ i, ψ j⟫_ℝ = if i = j then 1 else 0`. -/
theorem inner_algebraicDualBasis_primal {ψ : I → H} (hψ : LinearIndependent ℝ ψ) (i j : I) :
    ⟪algebraicDualBasis ψ i, ψ j⟫_ℝ = if i = j then 1 else 0 := by
  let M := Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMass_id hψ)
  rw [algebraicDualBasis_def, sum_inner]
  have hsum : ∑ k : I, ⟪M⁻¹ k i • ψ k, ψ j⟫_ℝ = ∑ k : I, M j k * M⁻¹ k i :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [M]; simp only [real_inner_smul_left, Matrix.gramMass_apply, LinearMap.id_apply,
        mul_comm]
  rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet]; simp [Matrix.one_apply, eq_comm]

/-- **Biorthogonality** of `ψ` against `algebraicDualBasis ψ` in the right slot:
`⟪ψ i, algebraicDualBasis ψ j⟫_ℝ = if i = j then 1 else 0`. -/
theorem inner_primal_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) (i j : I) :
    ⟪ψ i, algebraicDualBasis ψ j⟫_ℝ = if i = j then 1 else 0 := by
  rw [real_inner_comm, inner_algebraicDualBasis_primal hψ j i]; simp only [eq_comm]

/-- The algebraic dual family `algebraicDualBasis ψ` of a linearly independent family `ψ` is
linearly independent. -/
theorem linearIndependent_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    LinearIndependent ℝ (algebraicDualBasis ψ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h0 : ⟪∑ i : I, c i • algebraicDualBasis ψ i, ψ j⟫_ℝ = 0 := by rw [hc, inner_zero_left]
  simpa [sum_inner, real_inner_smul_left, inner_algebraicDualBasis_primal hψ] using h0

/-- Reconstruction of each primal basis vector `ψ j` in terms of `algebraicDualBasis ψ`. -/
theorem primal_eq_sum_gramMass_smul_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ)
    (j : I) : ψ j = ∑ i : I, ⟪ψ i, ψ j⟫_ℝ • algebraicDualBasis ψ i := by
  let M := Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMass_id hψ)
  symm
  have hrew : ∑ i : I, ⟪ψ i, ψ j⟫_ℝ • algebraicDualBasis ψ i =
      ∑ i : I, M i j • ∑ k : I, M⁻¹ k i • ψ k := Finset.sum_congr rfl fun i _ ↦ by
    simp only [M, Matrix.gramMass_apply, LinearMap.id_apply, real_inner_comm,
      algebraicDualBasis_def]
  rw [hrew, sum_smul_sum_smul]
  simp_rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet]; simp [Matrix.one_apply]

/-- Every vector `w ∈ Submodule.span ℝ (Set.range ψ)` expands in `ψ` with dual coefficients
`⟪algebraicDualBasis ψ i, w⟫_ℝ`. -/
theorem mem_span_eq_sum_inner_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ)
    {w : H} (hw : w ∈ Submodule.span ℝ (Set.range ψ)) :
    w = ∑ i : I, ⟪algebraicDualBasis ψ i, w⟫_ℝ • ψ i := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  have hsum : w = ∑ j : I, c j • ψ j := by rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hcoeff : ∀ i : I, ⟪algebraicDualBasis ψ i, w⟫_ℝ = c i := fun i ↦ by
    conv_lhs => rw [hsum]
    simp [inner_sum, real_inner_smul_right, inner_algebraicDualBasis_primal hψ]
  conv_lhs => rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]

/-- Every vector `w ∈ Submodule.span ℝ (Set.range ψ)` expands in `algebraicDualBasis ψ` with
primal coefficients `⟪ψ i, w⟫_ℝ`. -/
theorem mem_span_eq_sum_inner_primal {ψ : I → H} (hψ : LinearIndependent ℝ ψ)
    {w : H} (hw : w ∈ Submodule.span ℝ (Set.range ψ)) :
    w = ∑ i : I, ⟪ψ i, w⟫_ℝ • algebraicDualBasis ψ i := by
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hw
  · rintro _ ⟨j, rfl⟩; exact primal_eq_sum_gramMass_smul_algebraicDualBasis hψ j
  · intro x y _ _ hx hy; conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_add_right, add_smul]
  · intro a x _ hx; conv_lhs => rw [hx]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right, smul_smul]

/-- The algebraic dual basis spans the exact same subspace as the primal family `ψ`. -/
theorem span_algebraicDualBasis_eq {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    Submodule.span ℝ (Set.range (algebraicDualBasis ψ)) = Submodule.span ℝ (Set.range ψ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact algebraicDualBasis_mem_span ψ i
  · rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, primal_eq_sum_gramMass_smul_algebraicDualBasis hψ j]
    exact sum_smul_mem_span _ _

/-- The Gram mass matrix of `algebraicDualBasis ψ` equals the inverse Gram mass matrix of `ψ`. -/
theorem gramMass_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) (algebraicDualBasis ψ) =
      (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ)⁻¹ := by
  ext i j
  simp only [Matrix.gramMass_apply, LinearMap.id_apply]
  rw [algebraicDualBasis_def, sum_inner]
  simp only [real_inner_smul_left, inner_primal_algebraicDualBasis hψ, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The Gram mass matrix of `algebraicDualBasis ψ` is symmetric positive definite. -/
theorem posDef_gramMass_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) (algebraicDualBasis ψ)).PosDef :=
  posDef_gramMass_id (linearIndependent_algebraicDualBasis hψ)

/-- **Duality involution**: taking the algebraic dual of `algebraicDualBasis ψ` recovers `ψ`. -/
theorem algebraicDualBasis_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    algebraicDualBasis (algebraicDualBasis ψ) = ψ := by
  funext i; rw [algebraicDualBasis_def, gramMass_algebraicDualBasis hψ]
  let M := Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ
  have hunit : IsUnit M := isUnit_gramMass_id hψ
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  cases hunit.nonempty_invertible
  change ∑ j : I, M⁻¹⁻¹ j i • algebraicDualBasis ψ j = ψ i
  rw [Matrix.inv_inv_of_invertible]
  have hrew : ∑ j : I, M j i • algebraicDualBasis ψ j = ∑ j : I, M j i • ∑ k : I, M⁻¹ k j • ψ k :=
    Finset.sum_congr rfl fun j _ ↦ by rw [algebraicDualBasis_def]
  rw [hrew, sum_smul_sum_smul]; simp_rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet]
  simp [Matrix.one_apply]

/-- Uniqueness of the algebraic dual basis inside `Submodule.span ℝ (Set.range ψ)`: any family
`μ : I → H` lying in `span(ψ)` and biorthogonal to `ψ` equals `algebraicDualBasis ψ`. -/
theorem eq_algebraicDualBasis_of_mem_span_of_inner_eq {ψ μ : I → H} (hψ : LinearIndependent ℝ ψ)
    (hmem : ∀ i : I, μ i ∈ Submodule.span ℝ (Set.range ψ))
    (hbio : ∀ i j : I, ⟪μ i, ψ j⟫_ℝ = if i = j then 1 else 0) : μ = algebraicDualBasis ψ := by
  funext i; rw [mem_span_eq_sum_inner_primal hψ (hmem i)]
  have hcoeff : ∀ j : I, ⟪ψ j, μ i⟫_ℝ = if i = j then 1 else 0 := fun j ↦ by
    rw [real_inner_comm, hbio i j]
  simp_rw [hcoeff]; simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

end HilbertDualBasis

/-! ### 2. Orthogonal Projection Representation and Coordinate Gram Operator -/

section OrthogonalProjectionAndCoordGram

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Orthogonal projection dual basis expansion**:
`P_{span(ψ)} u = ∑ i, ⟪algebraicDualBasis ψ i, u⟫_ℝ • ψ i`. -/
theorem starProjection_span_eq_sum_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ)
    [(Submodule.span ℝ (Set.range ψ)).HasOrthogonalProjection] (u : H) :
    (Submodule.span ℝ (Set.range ψ)).starProjection u =
      ∑ i : I, ⟪algebraicDualBasis ψ i, u⟫_ℝ • ψ i := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Submodule.span ℝ (Set.range ψ))
    (sum_smul_mem_span ψ _) fun w hw ↦ ?_
  rw [inner_sub_left, sub_eq_zero]
  refine clm_eq_on_span_range (innerSL ℝ u)
    (innerSL ℝ (∑ i : I, ⟪algebraicDualBasis ψ i, u⟫_ℝ • ψ i)) (fun j ↦ ?_)
    (by rwa [span_algebraicDualBasis_eq hψ])
  simp only [innerSL_apply_apply, inner_sum, real_inner_smul_right,
    inner_algebraicDualBasis_primal hψ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, real_inner_comm]

/-- **Transposed orthogonal projection expansion** in the algebraic dual basis:
`P_{span(ψ)} u = ∑ i, ⟪ψ i, u⟫_ℝ • algebraicDualBasis ψ i`. -/
theorem starProjection_span_eq_sum_primal_inner {ψ : I → H} (hψ : LinearIndependent ℝ ψ)
    [(Submodule.span ℝ (Set.range ψ)).HasOrthogonalProjection] (u : H) :
    (Submodule.span ℝ (Set.range ψ)).starProjection u =
      ∑ i : I, ⟪ψ i, u⟫_ℝ • algebraicDualBasis ψ i := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Submodule.span ℝ (Set.range ψ))
    ?_ fun w hw ↦ ?_
  · rw [← span_algebraicDualBasis_eq hψ]; exact sum_smul_mem_span _ _
  · rw [inner_sub_left, sub_eq_zero]
    refine clm_eq_on_span_range (innerSL ℝ u)
      (innerSL ℝ (∑ i : I, ⟪ψ i, u⟫_ℝ • algebraicDualBasis ψ i)) (fun j ↦ ?_) hw
    simp only [innerSL_apply_apply, inner_sum, real_inner_smul_right,
      inner_primal_algebraicDualBasis hψ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, real_inner_comm]

/-- **Uniqueness characterization of orthogonal projection coefficients**:
`(∀ v ∈ span(ψ), ⟪v, ∑ i, c i • ψ i⟫_ℝ = ⟪v, u⟫_ℝ)` iff
`∀ i, c i = ⟪algebraicDualBasis ψ i, u⟫_ℝ`. -/
theorem forall_inner_sum_smul_eq_iff {ψ : I → H} (hψ : LinearIndependent ℝ ψ) (u : H)
    (c : I → ℝ) :
    (∀ v ∈ Submodule.span ℝ (Set.range ψ), ⟪v, ∑ i : I, c i • ψ i⟫_ℝ = ⟪v, u⟫_ℝ) ↔
      ∀ i : I, c i = ⟪algebraicDualBasis ψ i, u⟫_ℝ := by
  constructor
  · intro h i; have hi := h (algebraicDualBasis ψ i) (algebraicDualBasis_mem_span ψ i)
    rw [inner_sum] at hi
    simpa [real_inner_smul_right, inner_algebraicDualBasis_primal hψ] using hi
  · intro hc v hv
    have hsum : ∑ i : I, c i • ψ i = ∑ i : I, ⟪algebraicDualBasis ψ i, u⟫_ℝ • ψ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
    have hproj := hasOrthogonalProjection_span_range ψ
    rw [hsum, ← starProjection_span_eq_sum_algebraicDualBasis hψ u]
    have horth := (Submodule.span ℝ (Set.range ψ)).starProjection_inner_eq_zero u v hv
    rw [inner_sub_left, sub_eq_zero] at horth; simpa only [real_inner_comm v] using horth.symm

/-- The **coordinate Gram linear equivalence** `-Δ_h : span(ψ) ≃ₗ[ℝ] span(ψ)` sending a vector
with coordinates `d` in `Module.Basis.span hψ` to `M_{id, ψ} *ᵥ d`, whose inverse maps `ψ_i` to
`algebraicDualBasis ψ i`. -/
def coordGramOp {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    (Submodule.span ℝ (Set.range ψ)) ≃ₗ[ℝ] (Submodule.span ℝ (Set.range ψ)) :=
  have hdet : IsUnit (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMass_id hψ)
  Matrix.toLinOfInv (Module.Basis.span hψ) (Module.Basis.span hψ)
    (Matrix.mul_nonsing_inv _ hdet) (Matrix.nonsing_inv_mul _ hdet)

/-- Definitional unfolding of `NumericalAnalysis.coordGramOp`. -/
theorem coordGramOp_def {ψ : I → H} (hψ : LinearIndependent ℝ ψ) :
    coordGramOp hψ = Matrix.toLinOfInv (Module.Basis.span hψ) (Module.Basis.span hψ)
      (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMass_id hψ)))
      (Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramMass_id hψ))) := by rfl

/-- Action of `coordGramOp hψ` on a primal basis vector `Module.Basis.span hψ j`. -/
theorem coordGramOp_basis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) (j : I) :
    coordGramOp hψ (Module.Basis.span hψ j) =
      ∑ i : I, Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ i j • Module.Basis.span hψ i := by
  rw [coordGramOp_def]
  change Matrix.toLin (Module.Basis.span hψ) (Module.Basis.span hψ)
    (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ) (Module.Basis.span hψ j) = _
  rw [Matrix.toLin_self]

/-- Ambient-space evaluation formula `(coordGramOp hψ v : H) = ∑ i, ⟪(v : H), ψ i⟫_ℝ • ψ i`. -/
theorem coe_coordGramOp_apply {ψ : I → H} (hψ : LinearIndependent ℝ ψ)
    (v : Submodule.span ℝ (Set.range ψ)) :
    (coordGramOp hψ v : H) = ∑ i : I, ⟪(v : H), ψ i⟫_ℝ • ψ i := by
  have hv : v = ∑ j : I, (Module.Basis.span hψ).repr v j • Module.Basis.span hψ j := by
    simpa [Finsupp.sum_fintype] using ((Module.Basis.span hψ).sum_repr v).symm
  have hmap : coordGramOp hψ v = ∑ j : I, (Module.Basis.span hψ).repr v j •
      ∑ i : I, Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ i j • Module.Basis.span hψ i := by
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, coordGramOp_basis]
  rw [hmap]; simp only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.coe_span_apply]
  rw [sum_smul_sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • ψ i) ?_
  have hv_coe : (v : H) = ∑ j : I, (Module.Basis.span hψ).repr v j • ψ j := by
    simpa [Submodule.coe_sum, Module.Basis.coe_span_apply] using congrArg Subtype.val hv
  conv_rhs => rw [hv_coe, sum_inner]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [real_inner_smul_left, Matrix.gramMass_apply, LinearMap.id_apply, mul_comm]

/-- Applying `(coordGramOp hψ).symm` to `Module.Basis.span hψ i` yields `algebraicDualBasis ψ i`. -/
theorem coordGramOp_symm_basis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) (i : I) :
    ((coordGramOp hψ).symm (Module.Basis.span hψ i) : H) = algebraicDualBasis ψ i := by
  rw [coordGramOp_def]
  change (Matrix.toLin (Module.Basis.span hψ) (Module.Basis.span hψ)
    (Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ)⁻¹ (Module.Basis.span hψ i) : H) = _
  rw [Matrix.toLin_self, algebraicDualBasis_def]
  simp only [Submodule.coe_sum, SetLike.val_smul, Module.Basis.coe_span_apply]

/-- Applying `coordGramOp hψ` to `algebraicDualBasis ψ i` recovers `ψ i`. -/
@[simp]
theorem coordGramOp_algebraicDualBasis {ψ : I → H} (hψ : LinearIndependent ℝ ψ) (i : I) :
    (coordGramOp hψ ⟨algebraicDualBasis ψ i, algebraicDualBasis_mem_span ψ i⟩ : H) = ψ i := by
  have hsub : (⟨algebraicDualBasis ψ i, algebraicDualBasis_mem_span ψ i⟩ :
      Submodule.span ℝ (Set.range ψ)) = (coordGramOp hψ).symm (Module.Basis.span hψ i) :=
    Subtype.ext (coordGramOp_symm_basis hψ i).symm
  rw [hsub, LinearEquiv.apply_symm_apply, Module.Basis.coe_span_apply]

end OrthogonalProjectionAndCoordGram

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-orthogonal witness on `EuclideanSpace ℝ (Fin 3)` for `algebraicDualBasis`:
with `ψ₀ = (1, 1, 0)` and `ψ₁ = (0, 1, 1)`, computes the Gram mass matrix `[[2, 1], [1, 2]]`,
its inverse, the dual basis `(2/3, 1/3, -1/3)` and `(-1/3, 1/3, 2/3)`, biorthogonality,
`gramMass (algebraicDualBasis ψ) = (gramMass ψ)⁻¹`, and
`starProjection (span ψ) (1, 0, 0) = (2/3, 1/3, -1/3)`. -/
theorem exists_algebraicDualBasis_euclideanFinThree_witness :
    ∃ (ψ : Fin 2 → EuclideanSpace ℝ (Fin 3)), LinearIndependent ℝ ψ ∧
      Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) ψ =
          (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1) ∧
      algebraicDualBasis ψ 0 = WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3, -1 / 3] ∧
      algebraicDualBasis ψ 1 = WithLp.toLp 2 ![(-1 / 3 : ℝ), 1 / 3, 2 / 3] ∧
      (∀ i j : Fin 2, ⟪algebraicDualBasis ψ i, ψ j⟫_ℝ = if i = j then 1 else 0) ∧
      Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) (algebraicDualBasis ψ) = (Matrix.gramMass (LinearMap.id :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ψ)⁻¹ ∧
      (Submodule.span ℝ (Set.range ψ)).starProjection (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) =
        WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3, -1 / 3] := by
  let ψ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 1, 0] else WithLp.toLp 2 ![(0 : ℝ), 1, 1]
  have hψ : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun (congrArg WithLp.ofLp hc) (0 : Fin 3)
    have h2 := congrFun (congrArg WithLp.ofLp hc) (2 : Fin 3)
    simp only [Fin.sum_univ_two, WithLp.ofLp_zero, Pi.zero_apply, Fin.isValue, ψ] at h0 h2
    fin_cases i
    · simpa using h0
    · simpa using h2
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let Minv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 / 3 else -1 / 3
  have hM : Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) ψ = M := by
    ext i j; rw [Matrix.gramMass_apply, LinearMap.id_apply, LinearMap.id_apply, PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> simp [M, ψ, Fin.sum_univ_three] <;> norm_num
  have hM_inv : M⁻¹ = Minv := Matrix.inv_eq_right_inv (by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hμ0 : algebraicDualBasis ψ 0 = WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3, -1 / 3] := by
    rw [algebraicDualBasis_def, hM, hM_inv]; ext k; fin_cases k <;>
      simp [Minv, ψ, Fin.sum_univ_two]; norm_num
  have hμ1 : algebraicDualBasis ψ 1 = WithLp.toLp 2 ![(-1 / 3 : ℝ), 1 / 3, 2 / 3] := by
    rw [algebraicDualBasis_def, hM, hM_inv]; ext k; fin_cases k <;>
      simp [Minv, ψ, Fin.sum_univ_two]; norm_num
  have hproj : (Submodule.span ℝ (Set.range ψ)).starProjection
      (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) = WithLp.toLp 2 ![(2 / 3 : ℝ), 1 / 3, -1 / 3] := by
    rw [starProjection_span_eq_sum_algebraicDualBasis hψ, Fin.sum_univ_two, hμ0, hμ1,
      PiLp.inner_apply, PiLp.inner_apply]
    ext k; fin_cases k <;> simp [ψ, Fin.sum_univ_three]; norm_num
  exact ⟨ψ, hψ, hM, hμ0, hμ1, inner_algebraicDualBasis_primal hψ,
    gramMass_algebraicDualBasis hψ, hproj⟩

/-- **Sharpness / negative witness**: for `φ₀ = (1, 1, 0)` and `φ₁ = (2, 2, 0)` in
`EuclideanSpace ℝ (Fin 3)`, `φ` is not linearly independent, its Gram mass matrix has determinant
`0` and is not a unit, and no biorthogonal family `μ` exists. -/
theorem exists_linearDependent_gramMass_singular_witness :
    ∃ (φ : Fin 2 → EuclideanSpace ℝ (Fin 3)), ¬ LinearIndependent ℝ φ ∧
      (Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) φ).det = 0 ∧
      ¬ IsUnit (Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) φ) ∧
      ¬ ∃ μ : Fin 2 → EuclideanSpace ℝ (Fin 3),
        ∀ i j : Fin 2, ⟪μ i, φ j⟫_ℝ = if i = j then 1 else 0 := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    if i = 0 then WithLp.toLp 2 ![(1 : ℝ), 1, 0] else WithLp.toLp 2 ![(2 : ℝ), 2, 0]
  have hrel : φ 1 = (2 : ℝ) • φ 0 := by ext k; fin_cases k <;> simp [φ]
  have hnot_li : ¬ LinearIndependent ℝ φ := fun hli ↦ by
    have hc := Fintype.linearIndependent_iff.mp hli ![(2 : ℝ), -1]
      (by rw [Fin.sum_univ_two, hrel]; ext k; simp [smul_smul]) 0
    norm_num at hc
  have hdet : (Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) φ).det = 0 := by
    have hrow : Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) φ = Matrix.of fun i j : Fin 2 ↦
          if i = 0 then if j = 0 then (2 : ℝ) else 4 else if j = 0 then (4 : ℝ) else 8 := by
      ext i j; rw [Matrix.gramMass_apply, LinearMap.id_apply, LinearMap.id_apply, PiLp.inner_apply]
      fin_cases i <;> fin_cases j <;> simp [φ, Fin.sum_univ_three] <;> norm_num
    rw [hrow, Matrix.det_fin_two]; simp; norm_num
  have hnot_unit : ¬ IsUnit (Matrix.gramMass (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) φ) := fun hu ↦
    not_isUnit_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hno_bio : ¬ ∃ μ : Fin 2 → EuclideanSpace ℝ (Fin 3),
      ∀ i j : Fin 2, ⟪μ i, φ j⟫_ℝ = if i = j then 1 else 0 := by
    rintro ⟨μ, hμ⟩; have h00 := hμ 0 0; have h01 := hμ 0 1
    rw [hrel, real_inner_smul_right, h00] at h01; norm_num at h01
  exact ⟨φ, hnot_li, hdet, hnot_unit, hno_bio⟩

end Witnesses

end NumericalAnalysis
