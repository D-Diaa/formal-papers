module

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.VariationalMultiscale.AlgebraicDual

/-!
# Nonsymmetric Bilinear Dual Bases, Galerkin Projectors, and Embedded Riesz–Gram Bridges

This module develops finite-dimensional left and right biorthogonal dual bases for general (not
necessarily symmetric) continuous bilinear forms, dual nodal expansions of coercive Galerkin
projectors and discrete Galerkin solutions, and embedded pivot-space Riesz–Gram orthogonal
projectors:

1. **Nonsymmetric bilinear dual bases**: for `B : V →L[ℝ] V →L[ℝ] ℝ` and `ψ : I → V` with
   invertible stiffness matrix `Matrix.galerkinStiffness B.toLinearMap₁₂ ψ`,
   `NumericalAnalysis.leftBilinearDualBasis` and `NumericalAnalysis.rightBilinearDualBasis` satisfy
   `B (μ^L_i) (ψ_j) = δ_{ij}` and `B (ψ_j) (μ^R_i) = δ_{ij}`, are linearly independent, span
   `Submodule.span ℝ (Set.range ψ)`, coincide when `B` is symmetric, and reduce to
   `NumericalAnalysis.algebraicDualBasis` when `B = innerSL ℝ`.
2. **Coercive Galerkin projector expansions**: for coercive `B` and linearly independent `ψ`,
   expands `IsCoercive.galerkinProjector`, `IsCoercive.galerkinSolution`, and
   `hB.flip.galerkinProjector` in terms of `rightBilinearDualBasis` and
   `leftBilinearDualFunctional`.
3. **Embedded pivot-space Riesz–Gram bridge**: for `ι : V →L[ℝ] H` injective on `span(ψ)`,
   constructs `NumericalAnalysis.embeddedDualBasis` and
   `NumericalAnalysis.embeddedOrthogonalProjector : V →L[ℝ] V`, proving idempotence, compatibility
   with `Submodule.starProjection` in `H`, and pivot-space variational orthogonality.

## Main declarations

* Bilinear dual bases: `NumericalAnalysis.leftBilinearDualBasis`,
  `NumericalAnalysis.rightBilinearDualBasis`, `NumericalAnalysis.leftBilinearDualFunctional`,
  `NumericalAnalysis.rightBilinearDualFunctional`,
  `NumericalAnalysis.apply_leftBilinearDualBasis_primal`,
  `NumericalAnalysis.apply_primal_rightBilinearDualBasis`,
  `NumericalAnalysis.leftBilinearDualFunctional_primal`,
  `NumericalAnalysis.rightBilinearDualFunctional_primal`,
  `NumericalAnalysis.linearIndependent_leftBilinearDualBasis`,
  `NumericalAnalysis.linearIndependent_rightBilinearDualBasis`,
  `NumericalAnalysis.span_leftBilinearDualBasis_eq`,
  `NumericalAnalysis.span_rightBilinearDualBasis_eq`,
  `NumericalAnalysis.rightBilinearDualBasis_eq_leftBilinearDualBasis_of_symm`,
  `NumericalAnalysis.leftBilinearDualBasis_innerSL`,
  `NumericalAnalysis.rightBilinearDualBasis_innerSL`.
* Coercive Galerkin projectors: `NumericalAnalysis.isUnit_galerkinStiffness_of_isCoercive`,
  `NumericalAnalysis.galerkinProjector_span_eq_sum`,
  `NumericalAnalysis.galerkinProjector_span_eq_sum_functional`,
  `NumericalAnalysis.galerkinSolution_span_eq_sum`,
  `NumericalAnalysis.galerkinProjector_span_eq_zero_iff`,
  `NumericalAnalysis.forall_apply_sum_smul_eq_iff`,
  `NumericalAnalysis.flip_galerkinProjector_span_eq_sum`.
* Embedded Riesz–Gram bridge: `NumericalAnalysis.linearIndependent_comp_of_injOnSpan`,
  `NumericalAnalysis.embeddedDualBasis`,
  `NumericalAnalysis.map_embeddedDualBasis_eq_algebraicDualBasis`,
  `NumericalAnalysis.inner_map_embeddedDualBasis_primal`,
  `NumericalAnalysis.embeddedOrthogonalProjector`,
  `NumericalAnalysis.map_embeddedOrthogonalProjector_eq_starProjection`,
  `NumericalAnalysis.embeddedOrthogonalProjector_of_mem_span`,
  `NumericalAnalysis.embeddedOrthogonalProjector_idem`,
  `NumericalAnalysis.inner_map_embeddedOrthogonalProjector_eq`.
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

/-! ### 1. Nonsymmetric Bilinear Dual Bases -/

section BilinearDualBasis

variable {I V : Type*} [Fintype I] [DecidableEq I]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **left bilinear dual basis** associated with `B : V →L[ℝ] V →L[ℝ] ℝ` and `ψ : I → V`,
defined by `μ^L_i = ∑ s, (K_{B, ψ})⁻¹_{s i} • ψ_s` so that `B (μ^L_i) (ψ_j) = δ_{ij}`. -/
def leftBilinearDualBasis (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) : V :=
  ∑ s : I, (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)⁻¹ s i • ψ s

/-- Definitional unfolding of `NumericalAnalysis.leftBilinearDualBasis`. -/
theorem leftBilinearDualBasis_def (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) :
    leftBilinearDualBasis B ψ i =
      ∑ s : I, (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)⁻¹ s i • ψ s := by rfl

/-- Every vector `leftBilinearDualBasis B ψ i` lies in `Submodule.span ℝ (Set.range ψ)`. -/
@[simp]
theorem leftBilinearDualBasis_mem_span (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) :
    leftBilinearDualBasis B ψ i ∈ Submodule.span ℝ (Set.range ψ) := by
  rw [leftBilinearDualBasis_def]
  exact sum_smul_mem_span ψ _

/-- The **right bilinear dual basis** associated with `B : V →L[ℝ] V →L[ℝ] ℝ` and `ψ : I → V`,
defined by `μ^R_i = ∑ s, (K_{B, ψ})⁻¹_{i s} • ψ_s` so that `B (ψ_j) (μ^R_i) = δ_{ij}`. -/
def rightBilinearDualBasis (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) : V :=
  ∑ s : I, (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)⁻¹ i s • ψ s

/-- Definitional unfolding of `NumericalAnalysis.rightBilinearDualBasis`. -/
theorem rightBilinearDualBasis_def (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) :
    rightBilinearDualBasis B ψ i =
      ∑ s : I, (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)⁻¹ i s • ψ s := by rfl

/-- Every vector `rightBilinearDualBasis B ψ i` lies in `Submodule.span ℝ (Set.range ψ)`. -/
@[simp]
theorem rightBilinearDualBasis_mem_span (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) :
    rightBilinearDualBasis B ψ i ∈ Submodule.span ℝ (Set.range ψ) := by
  rw [rightBilinearDualBasis_def]
  exact sum_smul_mem_span ψ _

/-- The **left bilinear dual functional** `v ↦ B (leftBilinearDualBasis B ψ i) v` in
`StrongDual ℝ V`. -/
def leftBilinearDualFunctional (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) : StrongDual ℝ V :=
  B (leftBilinearDualBasis B ψ i)

/-- Definitional unfolding of `NumericalAnalysis.leftBilinearDualFunctional`. -/
theorem leftBilinearDualFunctional_def (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) :
    leftBilinearDualFunctional B ψ i = B (leftBilinearDualBasis B ψ i) := by rfl

/-- Evaluation formula for `NumericalAnalysis.leftBilinearDualFunctional`. -/
@[simp, grind =]
theorem leftBilinearDualFunctional_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) (v : V) :
    leftBilinearDualFunctional B ψ i v = B (leftBilinearDualBasis B ψ i) v := by rfl

/-- The **right bilinear dual functional** `v ↦ B v (rightBilinearDualBasis B ψ i)` in
`StrongDual ℝ V`. -/
def rightBilinearDualFunctional (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) : StrongDual ℝ V :=
  B.flip (rightBilinearDualBasis B ψ i)

/-- Definitional unfolding of `NumericalAnalysis.rightBilinearDualFunctional`. -/
theorem rightBilinearDualFunctional_def (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) :
    rightBilinearDualFunctional B ψ i = B.flip (rightBilinearDualBasis B ψ i) := by rfl

/-- Evaluation formula for `NumericalAnalysis.rightBilinearDualFunctional`. -/
@[simp, grind =]
theorem rightBilinearDualFunctional_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (ψ : I → V) (i : I) (v : V) :
    rightBilinearDualFunctional B ψ i v = B v (rightBilinearDualBasis B ψ i) := by
  rw [rightBilinearDualFunctional_def]
  exact B.flip_apply v (rightBilinearDualBasis B ψ i)

/-- **Left biorthogonality** when `Matrix.galerkinStiffness B.toLinearMap₁₂ ψ` is invertible:
`B (leftBilinearDualBasis B ψ i) (ψ j) = if i = j then 1 else 0`. -/
theorem apply_leftBilinearDualBasis_primal {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) (i j : I) :
    B (leftBilinearDualBasis B ψ i) (ψ j) = if i = j then 1 else 0 := by
  let K := Matrix.galerkinStiffness B.toLinearMap₁₂ ψ
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [leftBilinearDualBasis_def, map_sum, sum_apply]
  have hsum : ∑ s : I, B (K⁻¹ s i • ψ s) (ψ j) = ∑ s : I, K j s * K⁻¹ s i :=
    Finset.sum_congr rfl fun s _ ↦ by
      dsimp only [K]; simp only [map_smul, smul_apply, smul_eq_mul, Matrix.galerkinStiffness_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, mul_comm]
  rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet]; simp [Matrix.one_apply, eq_comm]

/-- **Right biorthogonality** when `Matrix.galerkinStiffness B.toLinearMap₁₂ ψ` is invertible:
`B (ψ j) (rightBilinearDualBasis B ψ i) = if i = j then 1 else 0`. -/
theorem apply_primal_rightBilinearDualBasis {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) (i j : I) :
    B (ψ j) (rightBilinearDualBasis B ψ i) = if i = j then 1 else 0 := by
  let K := Matrix.galerkinStiffness B.toLinearMap₁₂ ψ
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [rightBilinearDualBasis_def, map_sum]
  have hsum : ∑ s : I, B (ψ j) (K⁻¹ i s • ψ s) = ∑ s : I, K⁻¹ i s * K s j :=
    Finset.sum_congr rfl fun s _ ↦ by
      dsimp only [K]; simp only [map_smul, smul_eq_mul, Matrix.galerkinStiffness_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  rw [hsum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet]; simp [Matrix.one_apply]

/-- Biorthogonality of `leftBilinearDualFunctional B ψ` against `ψ`. -/
theorem leftBilinearDualFunctional_primal {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) (i j : I) :
    leftBilinearDualFunctional B ψ i (ψ j) = if i = j then 1 else 0 := by
  rw [leftBilinearDualFunctional_apply]
  exact apply_leftBilinearDualBasis_primal hunit i j

/-- Biorthogonality of `rightBilinearDualFunctional B ψ` against `ψ`. -/
theorem rightBilinearDualFunctional_primal {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) (i j : I) :
    rightBilinearDualFunctional B ψ i (ψ j) = if i = j then 1 else 0 := by
  rw [rightBilinearDualFunctional_apply]; exact apply_primal_rightBilinearDualBasis hunit i j

/-- Linear independence of `leftBilinearDualBasis B ψ` when the stiffness matrix is invertible. -/
theorem linearIndependent_leftBilinearDualBasis {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) :
    LinearIndependent ℝ (leftBilinearDualBasis B ψ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h0 : B (∑ i : I, c i • leftBilinearDualBasis B ψ i) (ψ j) = 0 := by
    rw [hc, map_zero, zero_apply]
  simpa [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
    apply_leftBilinearDualBasis_primal hunit] using h0

/-- Linear independence of `rightBilinearDualBasis B ψ` when the stiffness matrix is invertible. -/
theorem linearIndependent_rightBilinearDualBasis {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) :
    LinearIndependent ℝ (rightBilinearDualBasis B ψ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have h0 : B (ψ j) (∑ i : I, c i • rightBilinearDualBasis B ψ i) = 0 := by rw [hc, map_zero]
  simpa [map_sum, map_smul, smul_eq_mul, apply_primal_rightBilinearDualBasis hunit] using h0

/-- Expansion of primal basis vectors `ψ k` in `leftBilinearDualBasis B ψ`. -/
theorem primal_eq_sum_leftBilinearDualBasis {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) (k : I) :
    ψ k = ∑ j : I, B (ψ k) (ψ j) • leftBilinearDualBasis B ψ j := by
  let K := Matrix.galerkinStiffness B.toLinearMap₁₂ ψ
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit; symm
  have hrew : ∑ j : I, B (ψ k) (ψ j) • leftBilinearDualBasis B ψ j =
      ∑ j : I, K j k • ∑ s : I, K⁻¹ s j • ψ s := Finset.sum_congr rfl fun j _ ↦ by
    simp only [K, Matrix.galerkinStiffness_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, leftBilinearDualBasis_def]
  rw [hrew, sum_smul_sum_smul]
  simp_rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hdet]; simp [Matrix.one_apply]

/-- Expansion of primal basis vectors `ψ k` in `rightBilinearDualBasis B ψ`. -/
theorem primal_eq_sum_rightBilinearDualBasis {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) (k : I) :
    ψ k = ∑ j : I, B (ψ j) (ψ k) • rightBilinearDualBasis B ψ j := by
  let K := Matrix.galerkinStiffness B.toLinearMap₁₂ ψ
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit; symm
  have hrew : ∑ j : I, B (ψ j) (ψ k) • rightBilinearDualBasis B ψ j =
      ∑ j : I, K k j • ∑ s : I, K⁻¹ j s • ψ s := Finset.sum_congr rfl fun j _ ↦ by
    simp only [K, Matrix.galerkinStiffness_apply,
      ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, rightBilinearDualBasis_def]
  have hcomm : ∑ j : I, K k j • ∑ s : I, K⁻¹ j s • ψ s =
      ∑ s : I, (∑ j : I, K k j * K⁻¹ j s) • ψ s := by
    simpa only [mul_comm (K k _) (K⁻¹ _ _)] using
      sum_smul_sum_smul (fun j ↦ K k j) (fun j s ↦ K⁻¹ j s) ψ
  rw [hrew, hcomm]; simp_rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet]
  simp [Matrix.one_apply]

/-- `leftBilinearDualBasis B ψ` spans `Submodule.span ℝ (Set.range ψ)`. -/
theorem span_leftBilinearDualBasis_eq {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) :
    Submodule.span ℝ (Set.range (leftBilinearDualBasis B ψ)) = Submodule.span ℝ (Set.range ψ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact leftBilinearDualBasis_mem_span B ψ i
  · rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, primal_eq_sum_leftBilinearDualBasis hunit k]
    exact sum_smul_mem_span _ _

/-- `rightBilinearDualBasis B ψ` spans `Submodule.span ℝ (Set.range ψ)`. -/
theorem span_rightBilinearDualBasis_eq {B : V →L[ℝ] V →L[ℝ] ℝ} {ψ : I → V}
    (hunit : IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)) :
    Submodule.span ℝ (Set.range (rightBilinearDualBasis B ψ)) =
      Submodule.span ℝ (Set.range ψ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩; exact rightBilinearDualBasis_mem_span B ψ i
  · rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, primal_eq_sum_rightBilinearDualBasis hunit k]
    exact sum_smul_mem_span _ _

/-- For a symmetric continuous bilinear form `B`, `rightBilinearDualBasis B ψ` coincides with
`leftBilinearDualBasis B ψ`. -/
theorem rightBilinearDualBasis_eq_leftBilinearDualBasis_of_symm {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hSymm : ∀ x y : V, B x y = B y x) (ψ : I → V) :
    rightBilinearDualBasis B ψ = leftBilinearDualBasis B ψ := by
  have hK : (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ).IsSymm :=
    Matrix.isSymm_galerkinStiffness ψ fun u v ↦ by
      simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]; exact hSymm u v
  have hKinv : (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ)⁻¹.IsSymm := hK.inv
  funext i; rw [rightBilinearDualBasis_def, leftBilinearDualBasis_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hKinv.apply i s]

end BilinearDualBasis

section BilinearInnerBridge

variable {I H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For `innerSL ℝ`, `leftBilinearDualBasis` reduces to `algebraicDualBasis`. -/
@[simp]
theorem leftBilinearDualBasis_innerSL (ψ : I → H) :
    leftBilinearDualBasis (innerSL ℝ) ψ = algebraicDualBasis ψ := by
  have hmat : Matrix.galerkinStiffness (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).toLinearMap₁₂ ψ =
      Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) ψ := by
    ext i j; simp [Matrix.galerkinStiffness_apply, Matrix.gramMass_apply]
  funext i; rw [leftBilinearDualBasis_def, algebraicDualBasis_def, hmat]

/-- For `innerSL ℝ`, `rightBilinearDualBasis` reduces to `algebraicDualBasis`. -/
@[simp]
theorem rightBilinearDualBasis_innerSL (ψ : I → H) :
    rightBilinearDualBasis (innerSL ℝ) ψ = algebraicDualBasis ψ := by
  rw [rightBilinearDualBasis_eq_leftBilinearDualBasis_of_symm
    (fun x y ↦ real_inner_comm y x), leftBilinearDualBasis_innerSL]

end BilinearInnerBridge

/-! ### 2. Coercive Galerkin Projector Expansions -/

section CoerciveGalerkinProjector

variable {I V : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For a coercive continuous bilinear form `B` and a linearly independent family `ψ : I → V`,
the Galerkin stiffness matrix `Matrix.galerkinStiffness B.toLinearMap₁₂ ψ` is invertible. -/
theorem isUnit_galerkinStiffness_of_isCoercive {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {ψ : I → V} (hψ : LinearIndependent ℝ ψ) :
    IsUnit (Matrix.galerkinStiffness B.toLinearMap₁₂ ψ) := by
  obtain ⟨α, hα, hcoer⟩ := hB
  refine Matrix.isUnit_galerkinStiffness hψ hα fun w _ ↦ ?_
  simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, sq, mul_assoc] using hcoer w

/-- **Galerkin projector dual nodal expansion**:
`hB.galerkinProjector (span ψ) u = ∑ i, B u (rightBilinearDualBasis B ψ i) • ψ i`. -/
theorem galerkinProjector_span_eq_sum {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {ψ : I → V} (hψ : LinearIndependent ℝ ψ)
    [CompleteSpace (Submodule.span ℝ (Set.range ψ))] (u : V) :
    hB.galerkinProjector (Submodule.span ℝ (Set.range ψ)) u =
      ∑ i : I, B u (rightBilinearDualBasis B ψ i) • ψ i := by
  symm; have hunit := isUnit_galerkinStiffness_of_isCoercive hB hψ
  refine hB.eq_galerkinProjector (Submodule.span ℝ (Set.range ψ)) (sum_smul_mem_span ψ _)
    fun w hw ↦ clm_eq_on_span_range (B (∑ i : I, B u (rightBilinearDualBasis B ψ i) • ψ i))
      (B u) (fun j ↦ ?_) (by rwa [span_rightBilinearDualBasis_eq hunit])
  rw [map_sum, sum_apply]; simp [map_smul, smul_eq_mul, apply_primal_rightBilinearDualBasis hunit]

/-- Functional form of `galerkinProjector_span_eq_sum`:
`hB.galerkinProjector (span ψ) u = ∑ i, rightBilinearDualFunctional B ψ i u • ψ i`. -/
theorem galerkinProjector_span_eq_sum_functional {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {ψ : I → V} (hψ : LinearIndependent ℝ ψ)
    [CompleteSpace (Submodule.span ℝ (Set.range ψ))] (u : V) :
    hB.galerkinProjector (Submodule.span ℝ (Set.range ψ)) u =
      ∑ i : I, rightBilinearDualFunctional B ψ i u • ψ i := by
  simp_rw [rightBilinearDualFunctional_apply]; exact galerkinProjector_span_eq_sum hB hψ u

/-- **Discrete Galerkin solution dual nodal expansion**:
`(hB.galerkinSolution (span ψ) ℓ : V) = ∑ i, ℓ (rightBilinearDualBasis B ψ i) • ψ i`. -/
theorem galerkinSolution_span_eq_sum {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {ψ : I → V} (hψ : LinearIndependent ℝ ψ)
    [CompleteSpace (Submodule.span ℝ (Set.range ψ))] (ℓ : StrongDual ℝ V) :
    (hB.galerkinSolution (Submodule.span ℝ (Set.range ψ)) ℓ : V) =
      ∑ i : I, ℓ (rightBilinearDualBasis B ψ i) • ψ i := by
  have hunit := isUnit_galerkinStiffness_of_isCoercive hB hψ
  let p : V := ∑ i : I, ℓ (rightBilinearDualBasis B ψ i) • ψ i
  have hp_eq : (⟨p, sum_smul_mem_span ψ _⟩ : Submodule.span ℝ (Set.range ψ)) =
      hB.galerkinSolution (Submodule.span ℝ (Set.range ψ)) ℓ := by
    refine hB.eq_galerkinSolution (Submodule.span ℝ (Set.range ψ)) fun w hw ↦
      clm_eq_on_span_range (B p) ℓ (fun j ↦ ?_) (by rwa [span_rightBilinearDualBasis_eq hunit])
    simp only [p, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
      apply_primal_rightBilinearDualBasis hunit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  exact congrArg Subtype.val hp_eq.symm

/-- Kernel characterization of `IsCoercive.galerkinProjector` via
`rightBilinearDualFunctional B ψ`. -/
theorem galerkinProjector_span_eq_zero_iff {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {ψ : I → V} (hψ : LinearIndependent ℝ ψ)
    [CompleteSpace (Submodule.span ℝ (Set.range ψ))] (u : V) :
    hB.galerkinProjector (Submodule.span ℝ (Set.range ψ)) u = 0 ↔
      ∀ i : I, rightBilinearDualFunctional B ψ i u = 0 := by
  constructor
  · intro h0 i
    have hi := hB.apply_galerkinProjector_eq (Submodule.span ℝ (Set.range ψ)) u
      (rightBilinearDualBasis_mem_span B ψ i)
    rw [h0, map_zero, zero_apply] at hi
    rw [rightBilinearDualFunctional_apply]; exact hi.symm
  · intro h0; rw [galerkinProjector_span_eq_sum_functional hB hψ u]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h0 i, zero_smul]

/-- **Uniqueness characterization of Galerkin projection coefficients**:
`∀ v ∈ span(ψ), B (∑ i, c i • ψ i) v = B u v` iff
`∀ i, c i = B u (rightBilinearDualBasis B ψ i)`. -/
theorem forall_apply_sum_smul_eq_iff {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {ψ : I → V} (hψ : LinearIndependent ℝ ψ) (u : V) (c : I → ℝ) :
    (∀ v ∈ Submodule.span ℝ (Set.range ψ), B (∑ i : I, c i • ψ i) v = B u v) ↔
      ∀ i : I, c i = B u (rightBilinearDualBasis B ψ i) := by
  have hunit := isUnit_galerkinStiffness_of_isCoercive hB hψ
  constructor
  · intro h i
    have hi := h (rightBilinearDualBasis B ψ i) (rightBilinearDualBasis_mem_span B ψ i)
    rw [map_sum, sum_apply] at hi
    simpa [map_smul, smul_eq_mul, apply_primal_rightBilinearDualBasis hunit] using hi
  · intro hc v hv
    have hcomp : CompleteSpace (Submodule.span ℝ (Set.range ψ)) := completeSpace_span_range ψ
    have hsum : ∑ i : I, c i • ψ i = ∑ i : I, B u (rightBilinearDualBasis B ψ i) • ψ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hc i]
    rw [hsum, ← galerkinProjector_span_eq_sum hB hψ u]
    exact hB.apply_galerkinProjector_eq (Submodule.span ℝ (Set.range ψ)) u hv

/-- **Adjoint Galerkin projector dual nodal expansion**: `hB.flip.galerkinProjector (span ψ) u`
expands in terms of `leftBilinearDualFunctional B ψ`. -/
theorem flip_galerkinProjector_span_eq_sum {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B)
    {ψ : I → V} (hψ : LinearIndependent ℝ ψ)
    [CompleteSpace (Submodule.span ℝ (Set.range ψ))] (u : V) :
    hB.flip.galerkinProjector (Submodule.span ℝ (Set.range ψ)) u =
      ∑ i : I, leftBilinearDualFunctional B ψ i u • ψ i := by
  have hunit := isUnit_galerkinStiffness_of_isCoercive hB hψ; symm
  refine hB.flip.eq_galerkinProjector (Submodule.span ℝ (Set.range ψ)) (sum_smul_mem_span ψ _)
    fun w hw ↦ clm_eq_on_span_range
      (B.flip (∑ i : I, leftBilinearDualFunctional B ψ i u • ψ i)) (B.flip u)
      (fun j ↦ ?_) (by rwa [span_leftBilinearDualBasis_eq hunit])
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply, map_sum]
  simp [map_smul, smul_eq_mul, leftBilinearDualFunctional_apply,
    apply_leftBilinearDualBasis_primal hunit]

end CoerciveGalerkinProjector

/-! ### 3. Embedded Pivot-Space Riesz–Gram Bridge -/

section EmbeddedComp

variable {I V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mem_span_comp_of_mem_span (ι : V →L[ℝ] H) (ψ : I → V) {w : V}
    (hw : w ∈ Submodule.span ℝ (Set.range ψ)) :
    ι w ∈ Submodule.span ℝ (Set.range (ι ∘ ψ)) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hw
  rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩

/-- Linear independence of `ι ∘ ψ` in `H` from linear independence of `ψ` and injectivity of `ι`
on `Submodule.span ℝ (Set.range ψ)`. -/
theorem linearIndependent_comp_of_injOnSpan {ι : V →L[ℝ] H} {ψ : I → V}
    (hψ : LinearIndependent ℝ ψ)
    (hinj : Function.Injective ((ι : V →ₗ[ℝ] H).domRestrict (Submodule.span ℝ (Set.range ψ)))) :
    LinearIndependent ℝ (ι ∘ ψ) := by
  classical
  rw [linearIndependent_iff]; intro c hc
  have hmem : Finsupp.linearCombination ℝ ψ c ∈ Submodule.span ℝ (Set.range ψ) := by
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmap : ι (Finsupp.linearCombination ℝ ψ c) = 0 := by
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    simpa [Finsupp.linearCombination_apply, map_smul, Function.comp_apply] using hc
  exact linearIndependent_iff.mp hψ c <| congrArg Subtype.val <|
    hinj (a₁ := ⟨Finsupp.linearCombination ℝ ψ c, hmem⟩) (a₂ := 0) (by simpa using hmap)

end EmbeddedComp

section EmbeddedRieszGram

variable {I V H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **embedded dual basis** in `V` induced by `ι : V →L[ℝ] H` (`(Matrix.gramMass ι ψ)⁻¹`). -/
def embeddedDualBasis (ι : V →L[ℝ] H) (ψ : I → V) (i : I) : V :=
  ∑ j : I, (Matrix.gramMass (ι : V →ₗ[ℝ] H) ψ)⁻¹ j i • ψ j

/-- Definitional unfolding of `NumericalAnalysis.embeddedDualBasis`. -/
theorem embeddedDualBasis_def (ι : V →L[ℝ] H) (ψ : I → V) (i : I) :
    embeddedDualBasis ι ψ i = ∑ j : I, (Matrix.gramMass (ι : V →ₗ[ℝ] H) ψ)⁻¹ j i • ψ j := by rfl

/-- Every vector `embeddedDualBasis ι ψ i` lies in `Submodule.span ℝ (Set.range ψ)`. -/
@[simp]
theorem embeddedDualBasis_mem_span (ι : V →L[ℝ] H) (ψ : I → V) (i : I) :
    embeddedDualBasis ι ψ i ∈ Submodule.span ℝ (Set.range ψ) := by
  rw [embeddedDualBasis_def]
  exact sum_smul_mem_span ψ _

/-- Pushing `embeddedDualBasis ι ψ` forward along `ι` yields `algebraicDualBasis (ι ∘ ψ)`. -/
@[simp]
theorem map_embeddedDualBasis_eq_algebraicDualBasis (ι : V →L[ℝ] H) (ψ : I → V) (i : I) :
    ι (embeddedDualBasis ι ψ i) = algebraicDualBasis (ι ∘ ψ) i := by
  have hmat : Matrix.gramMass (ι : V →ₗ[ℝ] H) ψ =
      Matrix.gramMass (LinearMap.id : H →ₗ[ℝ] H) (ι ∘ ψ) := by ext r s; simp [Matrix.gramMass_apply]
  rw [embeddedDualBasis_def, algebraicDualBasis_def, map_sum, hmat]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Function.comp_apply]

/-- Pivot-space biorthogonality `⟪ι (embeddedDualBasis ι ψ i), ι (ψ j)⟫_ℝ = if i = j then 1 else 0`
when `ψ` is linearly independent and `ι` is injective on `span(ψ)`. -/
theorem inner_map_embeddedDualBasis_primal {ι : V →L[ℝ] H} {ψ : I → V}
    (hψ : LinearIndependent ℝ ψ)
    (hinj : Function.Injective ((ι : V →ₗ[ℝ] H).domRestrict (Submodule.span ℝ (Set.range ψ))))
    (i j : I) : ⟪ι (embeddedDualBasis ι ψ i), ι (ψ j)⟫_ℝ = if i = j then 1 else 0 := by
  rw [map_embeddedDualBasis_eq_algebraicDualBasis]
  exact inner_algebraicDualBasis_primal (linearIndependent_comp_of_injOnSpan hψ hinj) i j

/-- The bounded **embedded orthogonal projector** `V →L[ℝ] V` onto `Submodule.span ℝ (Set.range ψ)`
for `⟪ι ·, ι ·⟫_ℝ`, given by `u ↦ ∑ i, ⟪algebraicDualBasis (ι ∘ ψ) i, ι u⟫_ℝ • ψ i`. -/
def embeddedOrthogonalProjector (ι : V →L[ℝ] H) (ψ : I → V) : V →L[ℝ] V :=
  ∑ i : I, (ι.gelfandDual (algebraicDualBasis (ι ∘ ψ) i)).smulRight (ψ i)

/-- Definitional unfolding of `NumericalAnalysis.embeddedOrthogonalProjector`. -/
theorem embeddedOrthogonalProjector_def (ι : V →L[ℝ] H) (ψ : I → V) :
    embeddedOrthogonalProjector ι ψ =
      ∑ i : I, (ι.gelfandDual (algebraicDualBasis (ι ∘ ψ) i)).smulRight (ψ i) := by rfl

/-- Pointwise evaluation formula for `NumericalAnalysis.embeddedOrthogonalProjector`. -/
@[simp, grind =]
theorem embeddedOrthogonalProjector_apply (ι : V →L[ℝ] H) (ψ : I → V) (u : V) :
    embeddedOrthogonalProjector ι ψ u = ∑ i : I, ⟪algebraicDualBasis (ι ∘ ψ) i, ι u⟫_ℝ • ψ i := by
  rw [embeddedOrthogonalProjector_def, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.gelfandDual_apply]

/-- Every output of `embeddedOrthogonalProjector ι ψ` lies in `Submodule.span ℝ (Set.range ψ)`. -/
theorem embeddedOrthogonalProjector_mem_span (ι : V →L[ℝ] H) (ψ : I → V) (u : V) :
    embeddedOrthogonalProjector ι ψ u ∈ Submodule.span ℝ (Set.range ψ) := by
  rw [embeddedOrthogonalProjector_apply]; exact sum_smul_mem_span ψ _

/-- Pushing `embeddedOrthogonalProjector ι ψ u` forward along `ι` yields the `H`-orthogonal
projection of `ι u` onto `Submodule.span ℝ (Set.range (ι ∘ ψ))`. -/
theorem map_embeddedOrthogonalProjector_eq_starProjection {ι : V →L[ℝ] H} {ψ : I → V}
    (hψ : LinearIndependent ℝ ψ)
    (hinj : Function.Injective ((ι : V →ₗ[ℝ] H).domRestrict (Submodule.span ℝ (Set.range ψ))))
    [(Submodule.span ℝ (Set.range (ι ∘ ψ))).HasOrthogonalProjection] (u : V) :
    ι (embeddedOrthogonalProjector ι ψ u) =
      (Submodule.span ℝ (Set.range (ι ∘ ψ))).starProjection (ι u) := by
  rw [embeddedOrthogonalProjector_apply, map_sum]; symm
  refine (starProjection_span_eq_sum_algebraicDualBasis
    (linearIndependent_comp_of_injOnSpan hψ hinj) (ι u)).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Function.comp_apply]

/-- `embeddedOrthogonalProjector ι ψ` fixes every element of `Submodule.span ℝ (Set.range ψ)`. -/
theorem embeddedOrthogonalProjector_of_mem_span {ι : V →L[ℝ] H} {ψ : I → V}
    (hψ : LinearIndependent ℝ ψ)
    (hinj : Function.Injective ((ι : V →ₗ[ℝ] H).domRestrict (Submodule.span ℝ (Set.range ψ))))
    {w : V} (hw : w ∈ Submodule.span ℝ (Set.range ψ)) :
    embeddedOrthogonalProjector ι ψ w = w := by
  have hproj := hasOrthogonalProjection_span_range (ι ∘ ψ)
  have heq_map : ι (embeddedOrthogonalProjector ι ψ w) = ι w := by
    rw [map_embeddedOrthogonalProjector_eq_starProjection hψ hinj w,
      Submodule.starProjection_eq_self_iff.mpr (mem_span_comp_of_mem_span ι ψ hw)]
  exact congrArg Subtype.val (hinj
    (a₁ := ⟨embeddedOrthogonalProjector ι ψ w, embeddedOrthogonalProjector_mem_span ι ψ w⟩)
    (a₂ := ⟨w, hw⟩) (by simpa using heq_map))

/-- Idempotence of `embeddedOrthogonalProjector ι ψ`. -/
theorem embeddedOrthogonalProjector_idem {ι : V →L[ℝ] H} {ψ : I → V}
    (hψ : LinearIndependent ℝ ψ)
    (hinj : Function.Injective ((ι : V →ₗ[ℝ] H).domRestrict (Submodule.span ℝ (Set.range ψ))))
    (u : V) :
    embeddedOrthogonalProjector ι ψ (embeddedOrthogonalProjector ι ψ u) =
      embeddedOrthogonalProjector ι ψ u :=
  embeddedOrthogonalProjector_of_mem_span hψ hinj (embeddedOrthogonalProjector_mem_span ι ψ u)

/-- Pivot-space variational orthogonality of `embeddedOrthogonalProjector ι ψ`:
`⟪ι (embeddedOrthogonalProjector ι ψ u), ι w⟫_ℝ = ⟪ι u, ι w⟫_ℝ` for all `w ∈ span(ψ)`. -/
theorem inner_map_embeddedOrthogonalProjector_eq {ι : V →L[ℝ] H} {ψ : I → V}
    (hψ : LinearIndependent ℝ ψ)
    (hinj : Function.Injective ((ι : V →ₗ[ℝ] H).domRestrict (Submodule.span ℝ (Set.range ψ))))
    (u : V) {w : V} (hw : w ∈ Submodule.span ℝ (Set.range ψ)) :
    ⟪ι (embeddedOrthogonalProjector ι ψ u), ι w⟫_ℝ = ⟪ι u, ι w⟫_ℝ := by
  have hproj := hasOrthogonalProjection_span_range (ι ∘ ψ)
  rw [map_embeddedOrthogonalProjector_eq_starProjection hψ hinj u]
  have horth := (Submodule.span ℝ (Set.range (ι ∘ ψ))).starProjection_inner_eq_zero (ι u) (ι w)
    (mem_span_comp_of_mem_span ι ψ hw)
  rw [inner_sub_left, sub_eq_zero] at horth; exact horth.symm

end EmbeddedRieszGram

end NumericalAnalysis
