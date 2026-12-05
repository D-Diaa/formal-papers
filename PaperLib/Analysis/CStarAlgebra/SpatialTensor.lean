module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Completion

import PaperLib.Analysis.OperatorSpace.CStarAlgebra

/-!
# Minimal (Spatial) $C^*$-Tensor Product of Complex $C^*$-Algebras

This module constructs the spatial tensor product of bounded Hilbert-space operators, proves
Takesaki's representation-independence theorem for the spatial $C^*$-norm on $A \otimes_{\mathbb{C}}
B$ (Takesaki IV.4.9), characterizes `PaperLib.CStarAlgebra.minimalNorm` on the algebraic tensor
product, and constructs the completed minimal $C^*$-tensor product
`PaperLib.CStarAlgebra.MinimalCStarTensor A B` as a genuine complex $C^*$-algebra (both non-unital
and unital) with isometric spatial $\star$-embeddings into
$\mathcal{B}(\mathcal{H}_1 \widehat{\otimes} \mathcal{H}_2)$.

## Main declarations

* `PaperLib.ContinuousLinearMap.tensorCompletion`: spatial tensor product $T \widehat{\otimes} S$ of
  bounded linear operators on completed Hilbert tensor products, with exact cross norm
  `‖tensorCompletion T S‖ = ‖T‖ * ‖S‖` and adjoint compatibility.
* `PaperLib.CStarAlgebra.spatialTensorRep`, `PaperLib.CStarAlgebra.unitalSpatialTensorRep`:
  non-unital and unital spatial $\star$-representations of $A \otimes_{\mathbb{C}} B$ on
  `HilbertTensor ℂ H₁ H₂`.
* `PaperLib.CStarAlgebra.norm_spatialTensorRep_le_left`,
  `PaperLib.CStarAlgebra.norm_spatialTensorRep_le_right`,
  `PaperLib.CStarAlgebra.norm_spatialTensorRep_le`,
  `PaperLib.CStarAlgebra.norm_spatialTensorRep_eq_of_injective`,
  `PaperLib.CStarAlgebra.norm_spatialTensorRep_eq_gelfandNaimark`,
  `PaperLib.CStarAlgebra.injective_spatialTensorRep`: Takesaki's representation-independence
  theorem and faithfulness of spatial tensor representations.
* `PaperLib.CStarAlgebra.minimalNorm`, `PaperLib.CStarAlgebra.minimalNorm_eq_sSup`,
  `PaperLib.CStarAlgebra.minimalNorm_tmul`, `PaperLib.CStarAlgebra.minimalNorm_eq_zero_iff`:
  minimal $C^*$-norm on $A \otimes_{\mathbb{C}} B$, cross-norm identity, definiteness, and supremum
  characterization.
* `PaperLib.CStarAlgebra.MinimalPreCStarTensor`, `PaperLib.CStarAlgebra.MinimalCStarTensor`,
  `PaperLib.CStarAlgebra.MinimalCStarTensor.tmul`,
  `PaperLib.CStarAlgebra.MinimalCStarTensor.spatialEmbed`,
  `PaperLib.CStarAlgebra.MinimalCStarTensor.unitalSpatialEmbed`,
  `PaperLib.CStarAlgebra.MinimalCStarTensor.spatialEmbedOp`: minimal pre-tensor normed
  $\star$-algebra, $C^*$-completion, elementary tensors, isometric spatial embeddings, and
  `[Nontrivial]` noncommutative witnesses.

## References

* M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Chapter IV, §4 (Theorem IV.4.9).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct
open UniformSpace

/-! ### Spatial Tensor Product of Hilbert-Space Operators -/

namespace PaperLib.ContinuousLinearMap

section TensorCompletion
variable {H₁ H₂ K₁ K₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]

/-- Spatial tensor product $T \widehat{\otimes} S$ of bounded linear operators acting on completed
Hilbert tensor products. -/
def tensorCompletion (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ K₁ K₂ := HilbertTensor.mapL T S

/-- Definitional formula `tensorCompletion T S = (TensorProduct.mapL T S).completion`. -/
theorem tensorCompletion_def (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    tensorCompletion T S = (TensorProduct.mapL T S).completion := HilbertTensor.mapL_def T S

@[simp, grind =] theorem tensorCompletion_coe (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂)
    (u : H₁ ⊗[ℂ] H₂) : tensorCompletion T S (u : HilbertTensor ℂ H₁ H₂) =
      (TensorProduct.mapL T S u : HilbertTensor ℂ K₁ K₂) := by
  rw [tensorCompletion_def, _root_.ContinuousLinearMap.completion_apply_coe]

theorem tensorCompletion_coe_tmul (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) (x : H₁) (y : H₂) :
    tensorCompletion T S ((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂) =
      ((T x ⊗ₜ[ℂ] S y : K₁ ⊗[ℂ] K₂) : HilbertTensor ℂ K₁ K₂) := by simp

@[simp, grind =] theorem tensorCompletion_tmul (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂)
    (x : H₁) (y : H₂) :
    tensorCompletion T S (HilbertTensor.tmul ℂ x y) = HilbertTensor.tmul ℂ (T x) (S y) :=
  HilbertTensor.mapL_tmul T S x y

@[simp, grind =] theorem tensorCompletion_zero_left (S : H₂ →L[ℂ] K₂) :
    tensorCompletion (0 : H₁ →L[ℂ] K₁) S = 0 := HilbertTensor.mapL_zero_left S

@[simp, grind =] theorem tensorCompletion_zero_right (T : H₁ →L[ℂ] K₁) :
    tensorCompletion T (0 : H₂ →L[ℂ] K₂) = 0 := HilbertTensor.mapL_zero_right T

theorem tensorCompletion_add_left (T₁ T₂ : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    tensorCompletion (T₁ + T₂) S = tensorCompletion T₁ S + tensorCompletion T₂ S :=
  HilbertTensor.mapL_add_left T₁ T₂ S

theorem tensorCompletion_add_right (T : H₁ →L[ℂ] K₁) (S₁ S₂ : H₂ →L[ℂ] K₂) :
    tensorCompletion T (S₁ + S₂) = tensorCompletion T S₁ + tensorCompletion T S₂ :=
  HilbertTensor.mapL_add_right T S₁ S₂

theorem tensorCompletion_smul_left (c : ℂ) (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    tensorCompletion (c • T) S = c • tensorCompletion T S := HilbertTensor.mapL_smul_left c T S

theorem tensorCompletion_smul_right (c : ℂ) (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    tensorCompletion T (c • S) = c • tensorCompletion T S := HilbertTensor.mapL_smul_right c T S

/-- Submultiplicative operator-norm bound `‖tensorCompletion T S‖ ≤ ‖T‖ * ‖S‖`. -/
theorem norm_tensorCompletion_le (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    ‖tensorCompletion T S‖ ≤ ‖T‖ * ‖S‖ := HilbertTensor.norm_mapL_le T S

/-- Exact cross-norm equality `‖tensorCompletion T S‖ = ‖T‖ * ‖S‖` for bounded linear operators
on complex inner product spaces. -/
@[simp] theorem norm_tensorCompletion (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    ‖tensorCompletion T S‖ = ‖T‖ * ‖S‖ := by
  refine le_antisymm (norm_tensorCompletion_le T S) ?_
  have hpoint (x : H₁) (y : H₂) : ‖T x‖ * ‖S y‖ ≤ ‖tensorCompletion T S‖ * (‖x‖ * ‖y‖) :=
    calc ‖T x‖ * ‖S y‖
        = ‖tensorCompletion T S ((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂)‖ := by
          rw [tensorCompletion_coe_tmul, Completion.norm_coe, TensorProduct.norm_tmul]
      _ ≤ ‖tensorCompletion T S‖ * ‖((x ⊗ₜ[ℂ] y : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂)‖ :=
          (tensorCompletion T S).le_opNorm _
      _ = ‖tensorCompletion T S‖ * (‖x‖ * ‖y‖) := by
          rw [Completion.norm_coe, TensorProduct.norm_tmul]
  have hmid (y : H₂) : ‖T‖ * ‖S y‖ ≤ ‖tensorCompletion T S‖ * ‖y‖ := by
    rcases (norm_nonneg (S y)).eq_or_lt with hy0 | hypos
    · rw [← hy0, mul_zero]; positivity
    · exact (le_div_iff₀ hypos).mp <| T.opNorm_le_bound (by positivity) fun x ↦ by
        rw [div_mul_eq_mul_div, le_div_iff₀ hypos]
        simpa [mul_assoc, mul_comm ‖y‖ ‖x‖] using hpoint x y
  rcases (norm_nonneg T).eq_or_lt with hT0 | hTpos
  · rw [← hT0, zero_mul]; exact norm_nonneg (tensorCompletion T S)
  · rw [mul_comm ‖T‖ ‖S‖]
    exact (le_div_iff₀ hTpos).mp <| S.opNorm_le_bound (by positivity) fun y ↦ by
      rw [div_mul_eq_mul_div, le_div_iff₀ hTpos, mul_comm ‖S y‖ ‖T‖]; exact hmid y

end TensorCompletion

section TensorCompletionAlg
variable {H₁ H₂ K₁ K₂ L₁ L₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁] [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]

/-- Functoriality of `tensorCompletion` under composition of bounded linear operators. -/
theorem tensorCompletion_comp (T₁ : K₁ →L[ℂ] L₁) (T₂ : H₁ →L[ℂ] K₁)
    (S₁ : K₂ →L[ℂ] L₂) (S₂ : H₂ →L[ℂ] K₂) :
    tensorCompletion (T₁ ∘L T₂) (S₁ ∘L S₂) = tensorCompletion T₁ S₁ ∘L tensorCompletion T₂ S₂ :=
  HilbertTensor.mapL_comp T₁ T₂ S₁ S₂

@[simp, grind =] theorem tensorCompletion_id_id :
    tensorCompletion (_root_.ContinuousLinearMap.id ℂ H₁) (_root_.ContinuousLinearMap.id ℂ H₂) =
      _root_.ContinuousLinearMap.id ℂ (HilbertTensor ℂ H₁ H₂) := HilbertTensor.mapL_id_id

@[simp] theorem tensorCompletion_one_one :
    tensorCompletion (1 : H₁ →L[ℂ] H₁) (1 : H₂ →L[ℂ] H₂) = 1 := HilbertTensor.mapL_one_one

/-- Multiplicativity of `tensorCompletion` on operator endomorphisms. -/
theorem tensorCompletion_mul (T₁ T₂ : H₁ →L[ℂ] H₁) (S₁ S₂ : H₂ →L[ℂ] H₂) :
    tensorCompletion (T₁ * T₂) (S₁ * S₂) = tensorCompletion T₁ S₁ * tensorCompletion T₂ S₂ :=
  HilbertTensor.mapL_mul T₁ T₂ S₁ S₂

section Adjoint
variable [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace K₁] [CompleteSpace K₂]
@[simp, grind =] theorem adjoint_tensorCompletion (T : H₁ →L[ℂ] K₁) (S : H₂ →L[ℂ] K₂) :
    (tensorCompletion T S).adjoint = tensorCompletion T.adjoint S.adjoint :=
  HilbertTensor.adjoint_mapL T S

@[simp, grind =] theorem star_tensorCompletion (T : H₁ →L[ℂ] H₁) (S : H₂ →L[ℂ] H₂) :
    star (tensorCompletion T S) = tensorCompletion (star T) (star S) := HilbertTensor.star_mapL T S
end Adjoint
end TensorCompletionAlg

end PaperLib.ContinuousLinearMap

/-! ### Spatial $\star$-Representations of $A \otimes_{\mathbb{C}} B$ -/

namespace PaperLib.CStarAlgebra

open _root_.CStarAlgebra (UniversalGNSSpace exists_isometric_starAlgHom gelfandNaimarkRep
  injective_gelfandNaimarkRep)

section SpatialTensorRep
variable {A B H₁ H₂ : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Spatial $\star$-representation $A \otimes_{\mathbb{C}} B \to
\mathcal{B}(\mathcal{H}_1 \widehat{\otimes} \mathcal{H}_2)$ induced by non-unital
$\star$-representations `π₁` and `π₂`. -/
def spatialTensorRep (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    A ⊗[ℂ] B →⋆ₙₐ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
  let L : A ⊗[ℂ] B →ₗ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
    TensorProduct.lift
      { toFun a :=
          { toFun b := ContinuousLinearMap.tensorCompletion (π₁ a) (π₂ b)
            map_add' b₁ b₂ := by rw [map_add, ContinuousLinearMap.tensorCompletion_add_right]
            map_smul' c b := by
              rw [map_smul, ContinuousLinearMap.tensorCompletion_smul_right, RingHom.id_apply] }
        map_add' a₁ a₂ := by ext b; simp [ContinuousLinearMap.tensorCompletion_add_left]
        map_smul' c a := by ext b; simp [ContinuousLinearMap.tensorCompletion_smul_left] }
  { toFun := L
    map_smul' c u := L.map_smul c u
    map_zero' := L.map_zero
    map_add' u v := L.map_add u v
    map_mul' u v := by
      refine TensorProduct.inductionOn u (fun a₁ b₁ ↦ ?_) fun u₁ u₂ hu₁ hu₂ ↦ ?_
      · refine TensorProduct.inductionOn v (fun a₂ b₂ ↦ ?_) fun v₁ v₂ hv₁ hv₂ ↦ ?_
        · rw [Algebra.TensorProduct.tmul_mul_tmul]
          change ContinuousLinearMap.tensorCompletion (π₁ (a₁ * a₂)) (π₂ (b₁ * b₂)) =
            ContinuousLinearMap.tensorCompletion (π₁ a₁) (π₂ b₁) *
              ContinuousLinearMap.tensorCompletion (π₁ a₂) (π₂ b₂)
          rw [map_mul, map_mul, ContinuousLinearMap.tensorCompletion_mul]
        · simpa only [mul_add, map_add] using congrArg₂ (· + ·) hv₁ hv₂
      · simpa only [add_mul, map_add] using congrArg₂ (· + ·) hu₁ hu₂
    map_star' u := by
      refine TensorProduct.inductionOn u (fun a b ↦ ?_) fun u₁ u₂ hu₁ hu₂ ↦ ?_
      · change ContinuousLinearMap.tensorCompletion (π₁ (star a)) (π₂ (star b)) =
          star (ContinuousLinearMap.tensorCompletion (π₁ a) (π₂ b))
        rw [map_star, map_star, ContinuousLinearMap.star_tensorCompletion]
      · simpa only [star_add, map_add] using congrArg₂ (· + ·) hu₁ hu₂ }

@[simp, grind =] theorem spatialTensorRep_tmul (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (a : A) (b : B) :
    spatialTensorRep π₁ π₂ (a ⊗ₜ[ℂ] b) =
      ContinuousLinearMap.tensorCompletion (π₁ a) (π₂ b) := by
  unfold spatialTensorRep; rfl

end SpatialTensorRep

section UnitalSpatialTensorRep
variable {A B H₁ H₂ : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Unital spatial $\star$-representation $A \otimes_{\mathbb{C}} B \to
\mathcal{B}(\mathcal{H}_1 \widehat{\otimes} \mathcal{H}_2)$ induced by unital
$\star$-representations `π₁` and `π₂`. -/
def unitalSpatialTensorRep (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    A ⊗[ℂ] B →⋆ₐ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) where
  toFun := spatialTensorRep π₁.toNonUnitalStarAlgHom π₂.toNonUnitalStarAlgHom
  map_one' := by
    rw [Algebra.TensorProduct.one_def, spatialTensorRep_tmul]
    simp [ContinuousLinearMap.tensorCompletion_one_one]
  map_mul' := (spatialTensorRep π₁.toNonUnitalStarAlgHom π₂.toNonUnitalStarAlgHom).map_mul'
  map_zero' := (spatialTensorRep π₁.toNonUnitalStarAlgHom π₂.toNonUnitalStarAlgHom).map_zero'
  map_add' := (spatialTensorRep π₁.toNonUnitalStarAlgHom π₂.toNonUnitalStarAlgHom).map_add'
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.TensorProduct.one_def, spatialTensorRep_tmul]
    simp [ContinuousLinearMap.tensorCompletion_one_one]
  map_star' := (spatialTensorRep π₁.toNonUnitalStarAlgHom π₂.toNonUnitalStarAlgHom).map_star'

/-- Underlying non-unital $\star$-homomorphism of
`PaperLib.CStarAlgebra.unitalSpatialTensorRep`. -/
theorem toNonUnitalStarAlgHom_unitalSpatialTensorRep (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    (unitalSpatialTensorRep π₁ π₂).toNonUnitalStarAlgHom =
      spatialTensorRep π₁.toNonUnitalStarAlgHom π₂.toNonUnitalStarAlgHom := by
  unfold unitalSpatialTensorRep; rfl

@[simp, grind =] theorem unitalSpatialTensorRep_tmul (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁))
    (π₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (a : A) (b : B) :
    unitalSpatialTensorRep π₁ π₂ (a ⊗ₜ[ℂ] b) =
      ContinuousLinearMap.tensorCompletion (π₁ a) (π₂ b) := by
  unfold unitalSpatialTensorRep spatialTensorRep; rfl

end UnitalSpatialTensorRep

/-! ### Representation Independence (Takesaki IV.4.9) and Injectivity -/

section RepresentationIndependence

private lemma coe_sum_tmul {X H₂ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {ι : Type*} (t : Finset ι)
    (f : ι → X ⊗[ℂ] H₂) :
    ((∑ i ∈ t, f i : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂) =
      ∑ i ∈ t, ((f i : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂) :=
  map_sum (Completion.toComplL (S := ℂ)) f t

private lemma sum_comm_four {M : Type*} [AddCommMonoid M] {r s n : ℕ}
    (f : Fin r → Fin s → Fin n → Fin n → M) :
    (∑ k : Fin r, ∑ j : Fin s, ∑ p : Fin n, ∑ q : Fin n, f k j p q) =
      ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin r, ∑ j : Fin s, f k j p q :=
  calc (∑ k, ∑ j, ∑ p, ∑ q, f k j p q)
      = ∑ k, ∑ p, ∑ j, ∑ q, f k j p q := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p, ∑ k, ∑ j, ∑ q, f k j p q := Finset.sum_comm
    _ = ∑ p, ∑ k, ∑ q, ∑ j, f k j p q :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ k, ∑ j, f k j p q := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private def tensorBasisEmbed {X H₂ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {n : ℕ}
    (e : Fin n → H₂) (he : Orthonormal ℂ e) :
    PiLp 2 (fun _ : Fin n ↦ X) →ₗᵢ[ℂ] HilbertTensor ℂ X H₂ where
  toLinearMap :=
    { toFun ξ := ∑ p : Fin n, ((ξ p ⊗ₜ[ℂ] e p : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂)
      map_add' ξ₁ ξ₂ := by
        simp [PiLp.add_apply, TensorProduct.add_tmul, Completion.coe_add, Finset.sum_add_distrib]
      map_smul' c ξ := by
        simp [PiLp.smul_apply, Finset.smul_sum, ← TensorProduct.smul_tmul', Completion.coe_smul] }
  norm_map' ξ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change RCLike.re ⟪∑ p : Fin n, ((ξ p ⊗ₜ[ℂ] e p : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂),
      ∑ q : Fin n, ((ξ q ⊗ₜ[ℂ] e q : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂)⟫_ℂ = ‖ξ‖ ^ 2
    rw [sum_inner, PiLp.norm_sq_eq_of_L2]
    have hinner (p q : Fin n) :
        inner ℂ ((ξ p ⊗ₜ[ℂ] e p : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂)
          ((ξ q ⊗ₜ[ℂ] e q : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂) =
          if p = q then ⟪ξ p, ξ q⟫_ℂ else 0 := by
      rw [Completion.inner_coe, TensorProduct.inner_tmul, orthonormal_iff_ite.mp he p q]
      split_ifs <;> simp
    simp only [inner_sum, hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      map_sum, inner_self_eq_norm_sq]

private lemma tensorBasisEmbed_apply {X H₂ : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {n : ℕ}
    (e : Fin n → H₂) (he : Orthonormal ℂ e) (ξ : PiLp 2 (fun _ : Fin n ↦ X)) :
    tensorBasisEmbed e he ξ =
      ∑ p : Fin n, ((ξ p ⊗ₜ[ℂ] e p : X ⊗[ℂ] H₂) : HilbertTensor ℂ X H₂) := rfl

private def blockCLMStarAlgHom {A H : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) A →⋆ₙₐ[ℂ]
      (PiLp 2 (fun _ : Fin n ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H)) where
  toFun X := ContinuousLinearMap.blockCLM ((CStarMatrix.ofMatrix.symm X).map ρ)
  map_smul' c X := by ext ξ i; simp [Finset.smul_sum]
  map_zero' := by ext ξ i; simp
  map_add' X Y := by ext ξ i; simp [Finset.sum_add_distrib]
  map_mul' X Y := by
    ext ξ i
    simp only [ContinuousLinearMap.blockCLM_apply, Matrix.map_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, map_sum, map_mul, sum_apply,
      mul_apply_eq_comp]
    exact Finset.sum_comm
  map_star' X := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, ContinuousLinearMap.blockCLM_apply,
      CStarMatrix.ofMatrix_symm_apply, Matrix.map_apply, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [CStarMatrix.star_apply, map_star, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_right (ρ (X i j)) (η.ofLp j) (ξ.ofLp i)

private lemma norm_blockCLM_map_le_of_injective {A H₁ H₁' : Type*} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁']
    (ρ₁ : A →⋆ₙₐ[ℂ] (H₁' →L[ℂ] H₁')) (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (hπ₁ : Function.Injective π₁) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) :
    ‖ContinuousLinearMap.blockCLM (M.map ρ₁)‖ ≤ ‖ContinuousLinearMap.blockCLM (M.map π₁)‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have h1 : ‖ContinuousLinearMap.blockCLM (M.map ρ₁)‖ ≤
      ‖(CStarMatrix.ofMatrix M : CStarMatrix (Fin n) (Fin n) A)‖ :=
    NonUnitalStarAlgHom.norm_apply_le (blockCLMStarAlgHom ρ₁ n) (CStarMatrix.ofMatrix M)
  have h2 := _root_.CStarAlgebra.matrixNorm_map_representation π₁ hπ₁ n n M
  rw [ContinuousLinearMap.matrixNorm_apply, _root_.CStarAlgebra.matrixNorm_apply] at h2
  exact h1.trans_eq h2.symm

private lemma norm_spatialTensorRep_apply_tmul_sum_le {A B H₁ H₁' H₂ : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁']
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ρ₁ : A →⋆ₙₐ[ℂ] (H₁' →L[ℂ] H₁')) (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (hπ₁ : Function.Injective π₁) (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂))
    {r s : ℕ} (a : Fin r → A) (b : Fin r → B) (ξ' : Fin s → H₁') (η : Fin s → H₂) :
    ‖spatialTensorRep ρ₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)
        ((∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂)‖ ≤
      ‖spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)‖ *
        ‖((∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂)‖ := by
  classical
  let K : Submodule ℂ H₂ := Submodule.span ℂ
    (Set.range η ∪ Set.range (fun p : Fin r × Fin s ↦ π₂ (b p.1) (η p.2)))
  have : FiniteDimensional ℂ K :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range _).union (Set.finite_range _))
  let n : ℕ := Module.finrank ℂ K
  let bK : OrthonormalBasis (Fin n) ℂ K := stdOrthonormalBasis ℂ K
  let e : Fin n → H₂ := fun p ↦ (bK p : H₂)
  have he : Orthonormal ℂ e :=
    orthonormal_iff_ite.mpr fun p q ↦ orthonormal_iff_ite.mp bK.orthonormal p q
  have hexpand (v : H₂) (hv : v ∈ K) : v = ∑ p : Fin n, ⟪e p, v⟫_ℂ • e p := by
    simpa [e, bK.repr_apply_apply] using (congrArg Subtype.val (bK.sum_repr ⟨v, hv⟩)).symm
  let Φ' := tensorBasisEmbed (X := H₁') e he
  let Φ := tensorBasisEmbed (X := H₁) e he
  let ζ' : PiLp 2 (fun _ : Fin n ↦ H₁') :=
    WithLp.toLp 2 (fun q ↦ ∑ j : Fin s, ⟪e q, η j⟫_ℂ • ξ' j)
  have hw_eq :
      ((∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂) = Φ' ζ' := by
    have halg : (∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) = ∑ q : Fin n, ζ' q ⊗ₜ[ℂ] e q :=
      calc (∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j)
          = ∑ j : Fin s, ξ' j ⊗ₜ[ℂ] (∑ q : Fin n, ⟪e q, η j⟫_ℂ • e q) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← hexpand (η j) (Submodule.subset_span (Or.inl ⟨j, rfl⟩))]
        _ = ∑ j : Fin s, ∑ q : Fin n, (⟪e q, η j⟫_ℂ • ξ' j) ⊗ₜ[ℂ] e q :=
            Finset.sum_congr rfl fun j _ ↦ by
              simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = ∑ q : Fin n, (∑ j : Fin s, ⟪e q, η j⟫_ℂ • ξ' j) ⊗ₜ[ℂ] e q := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [TensorProduct.sum_tmul]
    rw [halg, tensorBasisEmbed_apply, coe_sum_tmul]
  let M : Matrix (Fin n) (Fin n) A :=
    Matrix.of fun p q ↦ ∑ k : Fin r, ⟪e p, π₂ (b k) (e q)⟫_ℂ • a k
  have hinner_prod (p : Fin n) (k : Fin r) (j : Fin s) :
      ⟪e p, π₂ (b k) (η j)⟫_ℂ = ∑ q : Fin n, ⟪e q, η j⟫_ℂ * ⟪e p, π₂ (b k) (e q)⟫_ℂ := by
    conv_lhs =>
      rw [hexpand (η j) (Submodule.subset_span (Or.inl ⟨j, rfl⟩)), map_sum, inner_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, inner_smul_right]
  have hout_eq :
      spatialTensorRep ρ₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)
          ((∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂) =
        Φ' (ContinuousLinearMap.blockCLM (M.map ρ₁) ζ') := by
    have halg_out :
        (∑ k : Fin r, ∑ j : Fin s, ρ₁ (a k) (ξ' j) ⊗ₜ[ℂ] π₂ (b k) (η j)) =
          ∑ p : Fin n, (ContinuousLinearMap.blockCLM (M.map ρ₁) ζ' p) ⊗ₜ[ℂ] e p := by
      have hterm (k : Fin r) (j : Fin s) :
          ρ₁ (a k) (ξ' j) ⊗ₜ[ℂ] π₂ (b k) (η j) =
            ∑ p : Fin n, ∑ q : Fin n,
              (⟪e q, η j⟫_ℂ * ⟪e p, π₂ (b k) (e q)⟫_ℂ) • ρ₁ (a k) (ξ' j) ⊗ₜ[ℂ] e p := by
        conv_lhs =>
          rw [hexpand (π₂ (b k) (η j)) (Submodule.subset_span (Or.inr ⟨(k, j), rfl⟩)),
            TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hinner_prod p k j, Finset.sum_smul, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp_rw [hterm]; rw [sum_comm_four]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hvec : ContinuousLinearMap.blockCLM (M.map ρ₁) ζ' p =
          ∑ q : Fin n, ∑ k : Fin r, ∑ j : Fin s,
            (⟪e q, η j⟫_ℂ * ⟪e p, π₂ (b k) (e q)⟫_ℂ) • ρ₁ (a k) (ξ' j) := by
        simp only [ContinuousLinearMap.blockCLM_apply, Matrix.map_apply, M, Matrix.of_apply,
          map_sum, map_smul, sum_apply, smul_apply]
        exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          simp only [ζ', map_sum, map_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
      rw [hvec, TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun j _ ↦ (TensorProduct.smul_tmul' _ _ _).symm
    have hsum1 :
        spatialTensorRep ρ₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)
            ((∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂) =
          ∑ k : Fin r, ∑ j : Fin s,
            ((ρ₁ (a k) (ξ' j) ⊗ₜ[ℂ] π₂ (b k) (η j) : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂) := by
      rw [map_sum, sum_apply, coe_sum_tmul Finset.univ (fun j ↦ ξ' j ⊗ₜ[ℂ] η j)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [spatialTensorRep_tmul, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ ContinuousLinearMap.tensorCompletion_coe_tmul _ _ _ _
    have hsum2 :
        (∑ k : Fin r, ∑ j : Fin s,
            ((ρ₁ (a k) (ξ' j) ⊗ₜ[ℂ] π₂ (b k) (η j) : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂)) =
          ((∑ k : Fin r, ∑ j : Fin s, ρ₁ (a k) (ξ' j) ⊗ₜ[ℂ] π₂ (b k) (η j) :
            H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂) := by
      rw [coe_sum_tmul Finset.univ]
      exact Finset.sum_congr rfl fun k _ ↦ (coe_sum_tmul Finset.univ _).symm
    rw [hsum1, hsum2, halg_out, tensorBasisEmbed_apply, coe_sum_tmul Finset.univ]
  have hblock_le : ‖ContinuousLinearMap.blockCLM (M.map π₁)‖ ≤
      ‖spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ζ ↦ ?_
    have hcomp : ContinuousLinearMap.blockCLM (M.map π₁) ζ =
        Φ.toContinuousLinearMap.adjoint
          (spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k) (Φ ζ)) := by
      refine ext_inner_left ℂ fun ξ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      change _ = ⟪Φ ξ, spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k) (Φ ζ)⟫_ℂ
      rw [tensorBasisEmbed_apply, tensorBasisEmbed_apply]
      simp only [map_sum, sum_apply, spatialTensorRep_tmul, sum_inner, inner_sum]
      have hterm (ξv ζv : H₁) (p q : Fin n) :
          ⟪((ξv ⊗ₜ[ℂ] e p : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂),
            ∑ k : Fin r, ContinuousLinearMap.tensorCompletion (π₁ (a k)) (π₂ (b k))
              ((ζv ⊗ₜ[ℂ] e q : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂)⟫_ℂ =
            ⟪ξv, ((M.map π₁) p q) ζv⟫_ℂ := by
        rw [inner_sum]
        simp_rw [ContinuousLinearMap.tensorCompletion_coe_tmul, Completion.inner_coe,
          TensorProduct.inner_tmul, Matrix.map_apply, M, Matrix.of_apply, map_sum, map_smul,
          sum_apply, smul_apply, inner_sum, inner_smul_right]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      calc ∑ p : Fin n, ⟪ξ p, ContinuousLinearMap.blockCLM (M.map π₁) ζ p⟫_ℂ
          = ∑ p : Fin n, ∑ q : Fin n, ⟪ξ p, ((M.map π₁) p q) (ζ q)⟫_ℂ :=
            Finset.sum_congr rfl fun p _ ↦ by rw [ContinuousLinearMap.blockCLM_apply, inner_sum]
        _ = ∑ q : Fin n, ∑ p : Fin n, ⟪ξ p, ((M.map π₁) p q) (ζ q)⟫_ℂ := Finset.sum_comm
        _ = ∑ q : Fin n, ∑ k : Fin r, ∑ p : Fin n,
              ⟪((ξ p ⊗ₜ[ℂ] e p : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂),
                ContinuousLinearMap.tensorCompletion (π₁ (a k)) (π₂ (b k))
                  ((ζ q ⊗ₜ[ℂ] e q : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂)⟫_ℂ := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ ↦ by rw [← hterm (ξ p) (ζ q) p q, inner_sum]
    rw [hcomp]
    calc ‖Φ.toContinuousLinearMap.adjoint
          (spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k) (Φ ζ))‖
        ≤ ‖Φ.toContinuousLinearMap.adjoint‖ *
            ‖spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k) (Φ ζ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)‖ * ‖Φ ζ‖) := by
          gcongr
          · rw [LinearIsometryEquiv.norm_map]; exact Φ.norm_toContinuousLinearMap_le
          · exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)‖ * ‖ζ‖ := by
          rw [one_mul, Φ.norm_map]
  calc ‖spatialTensorRep ρ₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)
          ((∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂)‖
      = ‖ContinuousLinearMap.blockCLM (M.map ρ₁) ζ'‖ := by rw [hout_eq, Φ'.norm_map]
    _ ≤ ‖ContinuousLinearMap.blockCLM (M.map ρ₁)‖ * ‖ζ'‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖ContinuousLinearMap.blockCLM (M.map π₁)‖ * ‖ζ'‖ :=
        mul_le_mul_of_nonneg_right (norm_blockCLM_map_le_of_injective ρ₁ π₁ hπ₁ M) (norm_nonneg _)
    _ ≤ ‖spatialTensorRep π₁ π₂ (∑ k : Fin r, a k ⊗ₜ[ℂ] b k)‖ *
          ‖((∑ j : Fin s, ξ' j ⊗ₜ[ℂ] η j : H₁' ⊗[ℂ] H₂) : HilbertTensor ℂ H₁' H₂)‖ := by
        rw [hw_eq, Φ'.norm_map]; exact mul_le_mul_of_nonneg_right hblock_le (norm_nonneg _)

/-- **Left representation dominance (Takesaki IV.4.9).** For any non-unital $\star$-representation
`ρ₁`, any injective $\star$-representation `π₁` of `A`, and any $\star$-representation `π₂` of
`B` (in arbitrary universes), `‖spatialTensorRep ρ₁ π₂ u‖ ≤ ‖spatialTensorRep π₁ π₂ u‖`. -/
theorem norm_spatialTensorRep_le_left {A B H₁ H₁' H₂ : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁']
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ρ₁ : A →⋆ₙₐ[ℂ] (H₁' →L[ℂ] H₁')) (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁))
    (hπ₁ : Function.Injective π₁) (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (u : A ⊗[ℂ] B) :
    ‖spatialTensorRep ρ₁ π₂ u‖ ≤ ‖spatialTensorRep π₁ π₂ u‖ := by
  obtain ⟨r, a, b, hu⟩ := TensorProduct.exists_sum_tmul_eq u; rw [hu]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦
    Completion.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) fun w ↦ ?_
  obtain ⟨s, ξ', η, hw⟩ := TensorProduct.exists_sum_tmul_eq w; rw [hw]
  exact norm_spatialTensorRep_apply_tmul_sum_le ρ₁ π₁ hπ₁ π₂ a b ξ' η

private def tensorComm (A B : Type*) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :
    A ⊗[ℂ] B →⋆ₙₐ[ℂ] B ⊗[ℂ] A where
  toFun := TensorProduct.comm ℂ A B
  map_smul' c u := (TensorProduct.comm ℂ A B).map_smul c u
  map_zero' := (TensorProduct.comm ℂ A B).map_zero
  map_add' u v := (TensorProduct.comm ℂ A B).map_add u v
  map_mul' u v := by
    refine TensorProduct.inductionOn u (fun a₁ b₁ ↦ ?_) fun u₁ u₂ hu₁ hu₂ ↦ ?_
    · refine TensorProduct.inductionOn v (fun a₂ b₂ ↦ ?_) fun v₁ v₂ hv₁ hv₂ ↦ ?_
      · simp [Algebra.TensorProduct.tmul_mul_tmul]
      · simpa only [mul_add, map_add] using congrArg₂ (· + ·) hv₁ hv₂
    · simpa only [add_mul, map_add] using congrArg₂ (· + ·) hu₁ hu₂
  map_star' u := by
    refine TensorProduct.inductionOn u (fun a b ↦ by simp) fun u₁ u₂ hu₁ hu₂ ↦ ?_
    simpa only [star_add, map_add] using congrArg₂ (· + ·) hu₁ hu₂

@[simp] private lemma tensorComm_tmul {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (a : A) (b : B) :
    tensorComm A B (a ⊗ₜ[ℂ] b) = b ⊗ₜ[ℂ] a := rfl

private lemma norm_spatialTensorRep_comm {A B H₁ H₂ : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (u : A ⊗[ℂ] B) :
    ‖spatialTensorRep π₁ π₂ u‖ = ‖spatialTensorRep π₂ π₁ (tensorComm A B u)‖ := by
  let U := HilbertTensor.commIsometry ℂ H₁ H₂
  have hcomm : U.toLinearIsometry.toContinuousLinearMap ∘L spatialTensorRep π₁ π₂ u =
      spatialTensorRep π₂ π₁ (tensorComm A B u) ∘L U.toLinearIsometry.toContinuousLinearMap := by
    refine HilbertTensor.hom_ext fun x y ↦ TensorProduct.inductionOn u
      (fun a b ↦ by simp [U]) fun u₁ u₂ hu₁ hu₂ ↦ by
        simpa only [map_add, add_apply, ContinuousLinearMap.add_comp,
          ContinuousLinearMap.comp_add] using congrArg₂ (· + ·) hu₁ hu₂
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_)
  · calc ‖spatialTensorRep π₁ π₂ u z‖ = ‖U (spatialTensorRep π₁ π₂ u z)‖ := (U.norm_map _).symm
      _ = ‖spatialTensorRep π₂ π₁ (tensorComm A B u) (U z)‖ := by
          simpa using congrArg norm (DFunLike.congr_fun hcomm z)
      _ ≤ ‖spatialTensorRep π₂ π₁ (tensorComm A B u)‖ * ‖z‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [U.norm_map])
  · have hcomm' := DFunLike.congr_fun hcomm (U.symm z)
    simp only [ContinuousLinearMap.comp_apply] at hcomm'
    have hz : U.toLinearIsometry.toContinuousLinearMap (U.symm z) = z := U.apply_symm_apply z
    rw [hz] at hcomm'
    calc ‖spatialTensorRep π₂ π₁ (tensorComm A B u) z‖
        = ‖U (spatialTensorRep π₁ π₂ u (U.symm z))‖ := by
            change _ = ‖U.toLinearIsometry.toContinuousLinearMap _‖; rw [hcomm']
      _ ≤ ‖spatialTensorRep π₁ π₂ u‖ * ‖z‖ := by
          rw [U.norm_map]
          exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [U.symm.norm_map])

/-- **Right representation dominance (Takesaki IV.4.9).** For any $\star$-representation `π₁` of
`A`, any $\star$-representation `ρ₂`, and any injective $\star$-representation `π₂` of `B`,
`‖spatialTensorRep π₁ ρ₂ u‖ ≤ ‖spatialTensorRep π₁ π₂ u‖`. -/
theorem norm_spatialTensorRep_le_right {A B H₁ H₂ H₂' : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂']
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ₂ : B →⋆ₙₐ[ℂ] (H₂' →L[ℂ] H₂'))
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂) (u : A ⊗[ℂ] B) :
    ‖spatialTensorRep π₁ ρ₂ u‖ ≤ ‖spatialTensorRep π₁ π₂ u‖ := by
  rw [norm_spatialTensorRep_comm π₁ ρ₂ u, norm_spatialTensorRep_comm π₁ π₂ u]
  exact norm_spatialTensorRep_le_left ρ₂ π₂ hπ₂ π₁ (tensorComm A B u)

section FourSpaces
variable {A B H₁ H₁' H₂ H₂' : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁']
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂']

/-- **Joint representation dominance (Takesaki IV.4.9).** Every spatial $\star$-representation
`spatialTensorRep ρ₁ ρ₂` is dominated in operator norm by `spatialTensorRep π₁ π₂` whenever `π₁`
and `π₂` are injective. -/
theorem norm_spatialTensorRep_le
    (ρ₁ : A →⋆ₙₐ[ℂ] (H₁' →L[ℂ] H₁')) (ρ₂ : B →⋆ₙₐ[ℂ] (H₂' →L[ℂ] H₂'))
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂) (u : A ⊗[ℂ] B) :
    ‖spatialTensorRep ρ₁ ρ₂ u‖ ≤ ‖spatialTensorRep π₁ π₂ u‖ :=
  (norm_spatialTensorRep_le_left ρ₁ π₁ hπ₁ ρ₂ u).trans
    (norm_spatialTensorRep_le_right π₁ ρ₂ π₂ hπ₂ u)

/-- **Independence of faithful representations (Takesaki IV.4.9).** For any two pairs of injective
$\star$-representations `(π₁, π₂)` and `(π₁', π₂')` in arbitrary universes,
`‖spatialTensorRep π₁ π₂ u‖ = ‖spatialTensorRep π₁' π₂' u‖`. -/
theorem norm_spatialTensorRep_eq_of_injective
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂)
    (π₁' : A →⋆ₙₐ[ℂ] (H₁' →L[ℂ] H₁')) (hπ₁' : Function.Injective π₁')
    (π₂' : B →⋆ₙₐ[ℂ] (H₂' →L[ℂ] H₂')) (hπ₂' : Function.Injective π₂') (u : A ⊗[ℂ] B) :
    ‖spatialTensorRep π₁ π₂ u‖ = ‖spatialTensorRep π₁' π₂' u‖ :=
  le_antisymm (norm_spatialTensorRep_le π₁ π₂ π₁' hπ₁' π₂' hπ₂' u)
    (norm_spatialTensorRep_le π₁' π₂' π₁ hπ₁ π₂ hπ₂ u)

end FourSpaces

/-- Any pair of injective $\star$-representations `(π₁, π₂)` induces the same spatial norm on
`A ⊗[ℂ] B` as the universal Gelfand–Naimark representations `gelfandNaimarkRep A` and
`gelfandNaimarkRep B`. -/
theorem norm_spatialTensorRep_eq_gelfandNaimark {A B H₁ H₂ : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂) (u : A ⊗[ℂ] B) :
    ‖spatialTensorRep π₁ π₂ u‖ =
      ‖spatialTensorRep (gelfandNaimarkRep A) (gelfandNaimarkRep B) u‖ :=
  norm_spatialTensorRep_eq_of_injective π₁ hπ₁ π₂ hπ₂
    (gelfandNaimarkRep A) (injective_gelfandNaimarkRep A)
    (gelfandNaimarkRep B) (injective_gelfandNaimarkRep B) u

/-- **Faithfulness of spatial tensor representations.** If `π₁` and `π₂` are injective
$\star$-representations, then `spatialTensorRep π₁ π₂` is injective on `A ⊗[ℂ] B`. -/
theorem injective_spatialTensorRep {A B H₁ H₂ : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂) :
    Function.Injective (spatialTensorRep π₁ π₂) := by
  classical
  rw [injective_iff_map_eq_zero]; intro u hu
  let bB := Module.Free.chooseBasis ℂ B
  obtain ⟨r, x, y, hu_eq⟩ := TensorProduct.exists_sum_tmul_eq u
  let S : Finset _ := Finset.univ.biUnion fun k : Fin r ↦ (bB.repr (y k)).support
  let a : _ → A := fun j ↦ ∑ k : Fin r, bB.repr (y k) j • x k
  have hu_basis : u = ∑ j ∈ S, a j ⊗ₜ[ℂ] bB j := by
    have hy (k : Fin r) : y k = ∑ j ∈ S, bB.repr (y k) j • bB j := by
      have hsub : (bB.repr (y k)).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun k ↦ (bB.repr (y k)).support) (Finset.mem_univ k)
      rw [← Finset.sum_subset hsub fun j _ hj ↦ by simp [Finsupp.notMem_support_iff.mp hj]]
      have hrep := bB.linearCombination_repr (y k)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep; exact hrep.symm
    calc u = ∑ k : Fin r, x k ⊗ₜ[ℂ] y k := hu_eq
      _ = ∑ k : Fin r, x k ⊗ₜ[ℂ] (∑ j ∈ S, bB.repr (y k) j • bB j) :=
          Finset.sum_congr rfl fun k _ ↦ congrArg (x k ⊗ₜ[ℂ] ·) (hy k)
      _ = ∑ k : Fin r, ∑ j ∈ S, (bB.repr (y k) j • x k) ⊗ₜ[ℂ] bB j :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      _ = ∑ j ∈ S, a j ⊗ₜ[ℂ] bB j := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [TensorProduct.sum_tmul]
  rw [hu_basis] at hu ⊢
  have hsum_zero (x₁ y₁ : H₁) : (∑ j ∈ S, ⟪x₁, π₁ (a j) y₁⟫_ℂ • bB j) = 0 := by
    apply hπ₂; rw [map_zero]; ext y₂; refine ext_inner_left ℂ fun x₂ ↦ ?_
    have happ := congrArg
      (fun T : HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂ ↦
        ⟪((x₁ ⊗ₜ[ℂ] x₂ : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂),
          T ((y₁ ⊗ₜ[ℂ] y₂ : H₁ ⊗[ℂ] H₂) : HilbertTensor ℂ H₁ H₂)⟫_ℂ) hu
    simp only [map_sum, sum_apply, spatialTensorRep_tmul,
      ContinuousLinearMap.tensorCompletion_coe_tmul, inner_sum, Completion.inner_coe,
      TensorProduct.inner_tmul, zero_apply, inner_zero_right] at happ
    simpa [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm] using happ
  have ha_zero (j₀ : _) (hj₀ : j₀ ∈ S) : a j₀ = 0 := by
    apply hπ₁; rw [map_zero]; ext y₁; refine ext_inner_left ℂ fun x₁ ↦ ?_
    have hcoord := congrArg (fun v ↦ bB.repr v j₀) (hsum_zero x₁ y₁)
    rw [map_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoord
    simp only [map_smul, bB.repr_self] at hcoord
    simpa [Finsupp.single_apply, Finset.sum_ite_eq', hj₀] using hcoord
  exact Finset.sum_eq_zero fun j hj ↦ by rw [ha_zero j hj, TensorProduct.zero_tmul]

end RepresentationIndependence

/-! ### Minimal $C^*$-Norm on $A \otimes_{\mathbb{C}} B$ -/

section MinimalNorm

private def spatialGelfandNaimarkNorm {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (u : A ⊗[ℂ] B) : ℝ :=
  ‖spatialTensorRep (gelfandNaimarkRep A) (gelfandNaimarkRep B) u‖

private lemma spatialGelfandNaimarkNorm_eq {A B H₁ H₂ : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂) (u : A ⊗[ℂ] B) :
    spatialGelfandNaimarkNorm u = ‖spatialTensorRep π₁ π₂ u‖ :=
  (norm_spatialTensorRep_eq_gelfandNaimark π₁ hπ₁ π₂ hπ₂ u).symm

/-- The **minimal (spatial) $C^*$-norm** on the algebraic tensor product `A ⊗[ℂ] B`. -/
def minimalNorm {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (u : A ⊗[ℂ] B) : ℝ :=
  @spatialGelfandNaimarkNorm A B _ _ (CStarAlgebra.spectralOrder A)
    (CStarAlgebra.spectralOrderedRing A) (CStarAlgebra.spectralOrder B)
    (CStarAlgebra.spectralOrderedRing B) u

section MinimalNormProps
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- On any pair of injective $\star$-representations `(π₁, π₂)`, `‖spatialTensorRep π₁ π₂ u‖`
equals `CStarAlgebra.minimalNorm u`. -/
theorem minimalNorm_eq_norm_spatialTensorRep {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
    (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂) (u : A ⊗[ℂ] B) :
    minimalNorm u = ‖spatialTensorRep π₁ π₂ u‖ :=
  @spatialGelfandNaimarkNorm_eq A B H₁ H₂ _
    (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A) _
    (CStarAlgebra.spectralOrder B) (CStarAlgebra.spectralOrderedRing B)
    _ _ _ _ _ _ π₁ hπ₁ π₂ hπ₂ u

/-- For arbitrary `[PartialOrder]` / `[StarOrderedRing]` instances on `A` and `B`,
`minimalNorm u = ‖spatialTensorRep (gelfandNaimarkRep A) (gelfandNaimarkRep B) u‖`. -/
theorem minimalNorm_eq_norm_spatialTensorRep_gelfandNaimark
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] (u : A ⊗[ℂ] B) :
    minimalNorm u = ‖spatialTensorRep (gelfandNaimarkRep A) (gelfandNaimarkRep B) u‖ :=
  minimalNorm_eq_norm_spatialTensorRep (gelfandNaimarkRep A) (injective_gelfandNaimarkRep A)
    (gelfandNaimarkRep B) (injective_gelfandNaimarkRep B) u

/-- Every spatial $\star$-representation `spatialTensorRep ρ₁ ρ₂` is bounded by `minimalNorm`. -/
theorem norm_spatialTensorRep_le_minimalNorm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ρ₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (ρ₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (u : A ⊗[ℂ] B) :
    ‖spatialTensorRep ρ₁ ρ₂ u‖ ≤ minimalNorm u := by
  obtain ⟨H₁', _, _, _, π₁, hπ₁⟩ := exists_isometric_starAlgHom A
  obtain ⟨H₂', _, _, _, π₂, hπ₂⟩ := exists_isometric_starAlgHom B
  rw [minimalNorm_eq_norm_spatialTensorRep π₁ hπ₁.injective π₂ hπ₂.injective]
  exact norm_spatialTensorRep_le ρ₁ ρ₂ π₁ hπ₁.injective π₂ hπ₂.injective u

private lemma minimalNorm_laws :
    (∀ u : A ⊗[ℂ] B, 0 ≤ minimalNorm u) ∧ minimalNorm (0 : A ⊗[ℂ] B) = 0 ∧
      (∀ u : A ⊗[ℂ] B, minimalNorm u = 0 ↔ u = 0) ∧
      (∀ u : A ⊗[ℂ] B, minimalNorm (-u) = minimalNorm u) ∧
      (∀ u v : A ⊗[ℂ] B, minimalNorm (u + v) ≤ minimalNorm u + minimalNorm v) ∧
      (∀ (c : ℂ) (u : A ⊗[ℂ] B), minimalNorm (c • u) = ‖c‖ * minimalNorm u) ∧
      (∀ u v : A ⊗[ℂ] B, minimalNorm (u * v) ≤ minimalNorm u * minimalNorm v) ∧
      (∀ u : A ⊗[ℂ] B, minimalNorm (star u) = minimalNorm u) ∧
      (∀ u : A ⊗[ℂ] B, minimalNorm (star u * u) = minimalNorm u ^ 2) ∧
      (∀ (a : A) (b : B), minimalNorm (a ⊗ₜ[ℂ] b) = ‖a‖ * ‖b‖) := by
  obtain ⟨H₁, hN₁, hI₁, hC₁, π₁, hπ₁⟩ := exists_isometric_starAlgHom A
  obtain ⟨H₂, hN₂, hI₂, hC₂, π₂, hπ₂⟩ := exists_isometric_starAlgHom B
  let _ := hN₁; let _ := hI₁; have _ := hC₁
  let _ := hN₂; let _ := hI₂; have _ := hC₂
  have heq (u : A ⊗[ℂ] B) :=
    minimalNorm_eq_norm_spatialTensorRep π₁ hπ₁.injective π₂ hπ₂.injective u
  refine ⟨fun u ↦ by rw [heq]; exact norm_nonneg _,
    by rw [heq, map_zero, norm_zero],
    fun u ↦ by
      rw [heq, norm_eq_zero]
      exact (injective_spatialTensorRep π₁ hπ₁.injective π₂ hπ₂.injective).eq_iff' (map_zero _),
    fun u ↦ by simp [heq],
    fun u v ↦ by simp only [heq, map_add]; exact norm_add_le _ _,
    fun c u ↦ by rw [heq, heq, map_smul, norm_smul],
    fun u v ↦ by simp only [heq, map_mul]; exact norm_mul_le _ _,
    fun u ↦ by
      rw [heq, heq, map_star, ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map],
    fun u ↦ by
      rw [heq, heq, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.norm_adjoint_comp_self, sq],
    fun a b ↦ by
      rw [heq, spatialTensorRep_tmul, ContinuousLinearMap.norm_tensorCompletion,
        hπ₁.norm_map_of_map_zero (map_zero _), hπ₂.norm_map_of_map_zero (map_zero _)]⟩

@[simp] theorem minimalNorm_nonneg (u : A ⊗[ℂ] B) : 0 ≤ minimalNorm u := minimalNorm_laws.1 u

@[simp] theorem minimalNorm_zero : minimalNorm (0 : A ⊗[ℂ] B) = 0 := minimalNorm_laws.2.1

/-- Definiteness: `CStarAlgebra.minimalNorm u = 0` iff `u = 0`. -/
@[simp] theorem minimalNorm_eq_zero_iff (u : A ⊗[ℂ] B) : minimalNorm u = 0 ↔ u = 0 :=
  minimalNorm_laws.2.2.1 u

@[simp] theorem minimalNorm_neg (u : A ⊗[ℂ] B) : minimalNorm (-u) = minimalNorm u :=
  minimalNorm_laws.2.2.2.1 u

theorem minimalNorm_add_le (u v : A ⊗[ℂ] B) :
    minimalNorm (u + v) ≤ minimalNorm u + minimalNorm v := minimalNorm_laws.2.2.2.2.1 u v

@[simp] theorem minimalNorm_smul (c : ℂ) (u : A ⊗[ℂ] B) :
    minimalNorm (c • u) = ‖c‖ * minimalNorm u := minimalNorm_laws.2.2.2.2.2.1 c u

theorem minimalNorm_mul_le (u v : A ⊗[ℂ] B) :
    minimalNorm (u * v) ≤ minimalNorm u * minimalNorm v := minimalNorm_laws.2.2.2.2.2.2.1 u v

@[simp] theorem minimalNorm_star (u : A ⊗[ℂ] B) : minimalNorm (star u) = minimalNorm u :=
  minimalNorm_laws.2.2.2.2.2.2.2.1 u

@[simp] theorem minimalNorm_star_mul_self (u : A ⊗[ℂ] B) :
    minimalNorm (star u * u) = minimalNorm u ^ 2 := minimalNorm_laws.2.2.2.2.2.2.2.2.1 u

/-- **Cross-norm property**: `minimalNorm (a ⊗ₜ[ℂ] b) = ‖a‖ * ‖b‖`. -/
@[simp] theorem minimalNorm_tmul (a : A) (b : B) : minimalNorm (a ⊗ₜ[ℂ] b) = ‖a‖ * ‖b‖ :=
  minimalNorm_laws.2.2.2.2.2.2.2.2.2 a b

end MinimalNormProps
end MinimalNorm

section Supremum
universe uA uB uMax

private def liftUniversalGNS (A' : Type uA) [NonUnitalCStarAlgebra A']
    [PartialOrder A'] [StarOrderedRing A'] :
    A' →⋆ₙₐ[ℂ] (lp (fun _ : ULift.{uMax} Unit ↦ UniversalGNSSpace A') 2 →L[ℂ]
      lp (fun _ : ULift.{uMax} Unit ↦ UniversalGNSSpace A') 2) where
  toFun a := lp.mapCLM 2 (fun _ ↦ gelfandNaimarkRep A' a) (norm_nonneg a)
    (fun _ ↦ NonUnitalStarAlgHom.norm_apply_le _ a)
  map_zero' := by ext ξ i; simp
  map_add' x y := by ext ξ i; simp
  map_smul' c x := by ext ξ i; simp
  map_mul' x y := by ext ξ i; simp [mul_apply_eq_comp]
  map_star' x := by
    have hstar : ∀ _ : ULift.{uMax} Unit, ‖(gelfandNaimarkRep A' x).adjoint‖ ≤ ‖x‖ := fun _ ↦ by
      rw [LinearIsometryEquiv.norm_map]; exact NonUnitalStarAlgHom.norm_apply_le _ x
    rw [ContinuousLinearMap.star_eq_adjoint,
      lp.adjoint_mapCLM _ (norm_nonneg x) _ (norm_nonneg x) hstar]
    ext ξ i; simp [← ContinuousLinearMap.star_eq_adjoint, map_star]

private lemma injective_liftUniversalGNS (A' : Type uA) [NonUnitalCStarAlgebra A']
    [PartialOrder A'] [StarOrderedRing A'] :
    Function.Injective (liftUniversalGNS.{uA, uMax} A') := by
  rw [injective_iff_map_eq_zero]; intro a ha
  apply injective_gelfandNaimarkRep A'; rw [map_zero]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simpa [liftUniversalGNS] using
    congrArg (fun T ↦ T (lp.single 2 (ULift.up ()) v) (ULift.up ())) ha

/-- **Supremum characterization of `minimalNorm`.** For `A' : Type uA`, `B' : Type uB`, and
`u : A' ⊗[ℂ] B'`, `minimalNorm u` equals `sSup { ‖spatialTensorRep π₁ π₂ u‖ }` over all
Hilbert-space $\star$-representations `π₁, π₂` on Hilbert spaces in `Type (max uA uB)`. -/
theorem minimalNorm_eq_sSup {A' : Type uA} {B' : Type uB}
    [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B'] (u : A' ⊗[ℂ] B') :
    minimalNorm u = sSup { r : ℝ |
      ∃ (H₁ : Type (max uA uB)) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁)
        (_ : CompleteSpace H₁)
        (H₂ : Type (max uA uB)) (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℂ H₂)
        (_ : CompleteSpace H₂)
        (π₁ : A' →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : B' →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
        r = ‖spatialTensorRep π₁ π₂ u‖ } := by
  let _ : PartialOrder A' := CStarAlgebra.spectralOrder A'
  have _ : StarOrderedRing A' := CStarAlgebra.spectralOrderedRing A'
  let _ : PartialOrder B' := CStarAlgebra.spectralOrder B'
  have _ : StarOrderedRing B' := CStarAlgebra.spectralOrderedRing B'
  let S : Set ℝ := { r : ℝ |
    ∃ (H₁ : Type (max uA uB)) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁)
      (_ : CompleteSpace H₁)
      (H₂ : Type (max uA uB)) (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℂ H₂)
      (_ : CompleteSpace H₂)
      (π₁ : A' →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (π₂ : B' →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)),
      r = ‖spatialTensorRep π₁ π₂ u‖ }
  have hmem : minimalNorm u ∈ S :=
    ⟨_, inferInstance, inferInstance, inferInstance,
      _, inferInstance, inferInstance, inferInstance,
      liftUniversalGNS.{uA, max uA uB} A', liftUniversalGNS.{uB, max uA uB} B',
      minimalNorm_eq_norm_spatialTensorRep _ (injective_liftUniversalGNS.{uA, max uA uB} A')
        _ (injective_liftUniversalGNS.{uB, max uA uB} B') u⟩
  have hbdd : BddAbove S := ⟨minimalNorm u, by
    rintro _ ⟨K₁, _, _, _, K₂, _, _, _, ρ₁, ρ₂, rfl⟩
    exact norm_spatialTensorRep_le_minimalNorm ρ₁ ρ₂ u⟩
  exact le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ (by
    rintro _ ⟨K₁, _, _, _, K₂, _, _, _, ρ₁, ρ₂, rfl⟩
    exact norm_spatialTensorRep_le_minimalNorm ρ₁ ρ₂ u))

end Supremum

section MinimalNormUnital
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

@[simp] theorem minimalNorm_one [Nontrivial A] [Nontrivial B] :
    minimalNorm (1 : A ⊗[ℂ] B) = 1 := by
  rw [Algebra.TensorProduct.one_def, minimalNorm_tmul, norm_one, norm_one, mul_one]

end MinimalNormUnital

/-! ### Minimal Pre-Tensor Normed $\star$-Algebra and Completed Minimal $C^*$-Tensor Product -/

/-- Wrapper around `A ⊗[ℂ] B` equipped with `CStarAlgebra.minimalNorm`. -/
structure MinimalPreCStarTensor (A : Type*) (B : Type*)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] where
  /-- Underlying element of the algebraic tensor product `A ⊗[ℂ] B`. -/
  toTensor : A ⊗[ℂ] B

namespace MinimalPreCStarTensor

section NonUnital
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Two pre-tensor elements are equal iff their underlying algebraic tensors agree. -/
@[ext] theorem ext {x y : MinimalPreCStarTensor A B} (h : x.toTensor = y.toTensor) : x = y := by
  cases x; cases y; congr

/-- Zero element of `MinimalPreCStarTensor A B`. -/
instance : Zero (MinimalPreCStarTensor A B) := ⟨⟨0⟩⟩

/-- Addition on `MinimalPreCStarTensor A B`. -/
instance : Add (MinimalPreCStarTensor A B) := ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩

/-- Negation on `MinimalPreCStarTensor A B`. -/
instance : Neg (MinimalPreCStarTensor A B) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩

/-- Subtraction on `MinimalPreCStarTensor A B`. -/
instance : Sub (MinimalPreCStarTensor A B) := ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩

/-- Complex scalar action on `MinimalPreCStarTensor A B`. -/
instance : SMul ℂ (MinimalPreCStarTensor A B) := ⟨fun c x ↦ ⟨c • x.toTensor⟩⟩

/-- Multiplication on `MinimalPreCStarTensor A B`. -/
instance : Mul (MinimalPreCStarTensor A B) := ⟨fun x y ↦ ⟨x.toTensor * y.toTensor⟩⟩

/-- Involution (`star`) on `MinimalPreCStarTensor A B`. -/
instance : Star (MinimalPreCStarTensor A B) := ⟨fun x ↦ ⟨star x.toTensor⟩⟩

/-- Additive commutative group structure on `MinimalPreCStarTensor A B`. -/
instance : AddCommGroup (MinimalPreCStarTensor A B) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _)

/-- Non-unital ring structure on `MinimalPreCStarTensor A B`. -/
instance : NonUnitalRing (MinimalPreCStarTensor A B) where
  left_distrib _ _ _ := ext (left_distrib _ _ _)
  right_distrib _ _ _ := ext (right_distrib _ _ _)
  zero_mul _ := ext (zero_mul _)
  mul_zero _ := ext (mul_zero _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)

/-- Complex module structure on `MinimalPreCStarTensor A B`. -/
instance : Module ℂ (MinimalPreCStarTensor A B) where
  one_smul _ := ext (one_smul ℂ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul ℂ _)

/-- Star ring structure on `MinimalPreCStarTensor A B`. -/
instance : StarRing (MinimalPreCStarTensor A B) where
  star_involutive _ := ext (star_star _)
  star_mul _ _ := ext (star_mul _ _)
  star_add _ _ := ext (star_add _ _)

/-- Star module structure over `ℂ` on `MinimalPreCStarTensor A B`. -/
instance : StarModule ℂ (MinimalPreCStarTensor A B) where star_smul _ _ := ext (star_smul _ _)

/-- Left scalar associativity on `MinimalPreCStarTensor A B`. -/
instance : IsScalarTower ℂ (MinimalPreCStarTensor A B) (MinimalPreCStarTensor A B) where
  smul_assoc _ _ _ := ext (smul_mul_assoc _ _ _)

/-- Right scalar commutativity on `MinimalPreCStarTensor A B`. -/
instance : SMulCommClass ℂ (MinimalPreCStarTensor A B) (MinimalPreCStarTensor A B) where
  smul_comm _ _ _ := ext (mul_smul_comm _ _ _).symm

/-- Normed additive group structure on `MinimalPreCStarTensor A B` induced by `minimalNorm`. -/
instance : NormedAddCommGroup (MinimalPreCStarTensor A B) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := CStarAlgebra.minimalNorm x.toTensor
      map_zero' := CStarAlgebra.minimalNorm_zero
      add_le' x y := CStarAlgebra.minimalNorm_add_le x.toTensor y.toTensor
      neg' _ := CStarAlgebra.minimalNorm_neg _
      eq_zero_of_map_eq_zero' _ hx := ext ((CStarAlgebra.minimalNorm_eq_zero_iff _).mp hx) }

/-- Definitional norm formula `‖x‖ = CStarAlgebra.minimalNorm x.toTensor`. -/
theorem norm_def (x : MinimalPreCStarTensor A B) :
    ‖x‖ = CStarAlgebra.minimalNorm x.toTensor := rfl

/-- Non-unital normed ring structure on `MinimalPreCStarTensor A B`. -/
instance : NonUnitalNormedRing (MinimalPreCStarTensor A B) where
  __ : NormedAddCommGroup (MinimalPreCStarTensor A B) := inferInstance
  __ : NonUnitalRing (MinimalPreCStarTensor A B) := inferInstance
  norm_mul_le x y := CStarAlgebra.minimalNorm_mul_le x.toTensor y.toTensor

/-- Normed complex vector space structure on `MinimalPreCStarTensor A B`. -/
instance : NormedSpace ℂ (MinimalPreCStarTensor A B) where
  norm_smul_le c x := (CStarAlgebra.minimalNorm_smul c x.toTensor).le

/-- Isometric star group structure on `MinimalPreCStarTensor A B`. -/
instance : NormedStarGroup (MinimalPreCStarTensor A B) where
  norm_star_le x := (CStarAlgebra.minimalNorm_star x.toTensor).le

@[simp] theorem toTensor_zero : (0 : MinimalPreCStarTensor A B).toTensor = 0 := rfl

@[simp] theorem toTensor_add (x y : MinimalPreCStarTensor A B) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp] theorem toTensor_neg (x : MinimalPreCStarTensor A B) : (-x).toTensor = -x.toTensor := rfl

@[simp] theorem toTensor_sub (x y : MinimalPreCStarTensor A B) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

@[simp] theorem toTensor_smul (c : ℂ) (x : MinimalPreCStarTensor A B) :
    (c • x).toTensor = c • x.toTensor := rfl

@[simp] theorem toTensor_mul (x y : MinimalPreCStarTensor A B) :
    (x * y).toTensor = x.toTensor * y.toTensor := rfl

@[simp] theorem toTensor_star (x : MinimalPreCStarTensor A B) :
    (star x).toTensor = star x.toTensor := rfl

/-- $C^*$-ring identity on `MinimalPreCStarTensor A B`. -/
instance : CStarRing (MinimalPreCStarTensor A B) where
  norm_mul_self_le x := by
    rw [norm_def, norm_def, toTensor_mul, toTensor_star, CStarAlgebra.minimalNorm_star_mul_self, sq]

end NonUnital

section Unital
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Unit element `1 ⊗ₜ 1` of `MinimalPreCStarTensor A B`. -/
instance : One (MinimalPreCStarTensor A B) := ⟨⟨1⟩⟩

/-- Natural number cast on `MinimalPreCStarTensor A B`. -/
instance : NatCast (MinimalPreCStarTensor A B) := ⟨fun n ↦ ⟨(n : A ⊗[ℂ] B)⟩⟩

/-- Integer cast on `MinimalPreCStarTensor A B`. -/
instance : IntCast (MinimalPreCStarTensor A B) := ⟨fun n ↦ ⟨(n : A ⊗[ℂ] B)⟩⟩

/-- Unital ring structure on `MinimalPreCStarTensor A B`. -/
instance : Ring (MinimalPreCStarTensor A B) where
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  natCast_zero := ext Nat.cast_zero
  natCast_succ n := ext (Nat.cast_succ n)
  intCast_ofNat n := ext (Int.cast_natCast n)
  intCast_negSucc n := ext (Int.cast_negSucc n)

/-- Complex algebra structure on `MinimalPreCStarTensor A B`. -/
instance : Algebra ℂ (MinimalPreCStarTensor A B) where
  algebraMap :=
    { toFun c := ⟨algebraMap ℂ (A ⊗[ℂ] B) c⟩
      map_one' := ext (map_one _)
      map_mul' _ _ := ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' _ _ := ext (map_add _ _ _) }
  commutes' c x := ext (Algebra.commutes c x.toTensor)
  smul_def' c x := ext (Algebra.smul_def c x.toTensor)

/-- Unital normed ring structure on `MinimalPreCStarTensor A B`. -/
instance : NormedRing (MinimalPreCStarTensor A B) where
  __ : NormedAddCommGroup (MinimalPreCStarTensor A B) := inferInstance
  __ : Ring (MinimalPreCStarTensor A B) := inferInstance
  norm_mul_le x y := CStarAlgebra.minimalNorm_mul_le x.toTensor y.toTensor

/-- Unital normed complex algebra structure on `MinimalPreCStarTensor A B`. -/
instance : NormedAlgebra ℂ (MinimalPreCStarTensor A B) where
  norm_smul_le c x := (CStarAlgebra.minimalNorm_smul c x.toTensor).le

@[simp] theorem toTensor_one : (1 : MinimalPreCStarTensor A B).toTensor = 1 := rfl

end Unital

end MinimalPreCStarTensor

/-- The **minimal (spatial) $C^*$-tensor product** $A \otimes_{\min} B$ of two (possibly non-unital)
complex $C^*$-algebras, defined as the uniform completion of `MinimalPreCStarTensor A B`. -/
abbrev MinimalCStarTensor (A : Type*) (B : Type*)
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] :=
  Completion (MinimalPreCStarTensor A B)

namespace MinimalCStarTensor

section CStarInstances
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- $C^*$-ring structure on `MinimalCStarTensor A B` extended by continuity from
`MinimalPreCStarTensor A B`. -/
instance instCStarRing : CStarRing (MinimalCStarTensor A B) :=
  Completion.cstarRing fun x ↦ CStarRing.norm_mul_self_le x

/-- Non-unital complex $C^*$-algebra structure on `MinimalCStarTensor A B`. -/
instance instNonUnitalCStarAlgebra : NonUnitalCStarAlgebra (MinimalCStarTensor A B) where

end CStarInstances

section UnitalCStarInstances
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Unital normed complex algebra structure on `MinimalCStarTensor A B`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (MinimalCStarTensor A B) where
  norm_smul_le := norm_smul_le

/-- Unital complex $C^*$-algebra structure on `MinimalCStarTensor A B`. -/
instance instCStarAlgebra : CStarAlgebra (MinimalCStarTensor A B) where

end UnitalCStarInstances

section Tmul
variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Elementary tensor `a ⊗ₜ b` in `MinimalCStarTensor A B`. -/
def tmul (a : A) (b : B) : MinimalCStarTensor A B :=
  ((⟨a ⊗ₜ[ℂ] b⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B)

/-- Definitional unfolding of `MinimalCStarTensor.tmul`. -/
theorem tmul_def (a : A) (b : B) :
    tmul a b = ((⟨a ⊗ₜ[ℂ] b⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) := by
  unfold tmul; rfl

@[simp, grind =] theorem norm_tmul (a : A) (b : B) : ‖tmul a b‖ = ‖a‖ * ‖b‖ := by
  rw [tmul_def, Completion.norm_coe, MinimalPreCStarTensor.norm_def, CStarAlgebra.minimalNorm_tmul]

@[simp, grind =] theorem tmul_zero (a : A) : tmul a (0 : B) = 0 := by
  rw [tmul_def, TensorProduct.tmul_zero]; rfl

@[simp, grind =] theorem zero_tmul (b : B) : tmul (0 : A) b = 0 := by
  rw [tmul_def, TensorProduct.zero_tmul]; rfl

private lemma coe_mk_add (v₁ v₂ : A ⊗[ℂ] B) :
    ((⟨v₁ + v₂⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) =
      ((⟨v₁⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) +
        ((⟨v₂⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) := by
  rw [← Completion.coe_add]; rfl

private lemma coe_mk_smul (c : ℂ) (v : A ⊗[ℂ] B) :
    ((⟨c • v⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) =
      c • ((⟨v⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) := by
  rw [← Completion.coe_smul]; rfl

theorem tmul_add (a : A) (b₁ b₂ : B) : tmul a (b₁ + b₂) = tmul a b₁ + tmul a b₂ := by
  rw [tmul_def, TensorProduct.tmul_add, coe_mk_add, ← tmul_def, ← tmul_def]

theorem add_tmul (a₁ a₂ : A) (b : B) : tmul (a₁ + a₂) b = tmul a₁ b + tmul a₂ b := by
  rw [tmul_def, TensorProduct.add_tmul, coe_mk_add, ← tmul_def, ← tmul_def]

@[simp, grind =] theorem tmul_smul (c : ℂ) (a : A) (b : B) : tmul a (c • b) = c • tmul a b := by
  rw [tmul_def, TensorProduct.tmul_smul, coe_mk_smul, ← tmul_def]

@[simp, grind =] theorem smul_tmul (c : ℂ) (a : A) (b : B) : tmul (c • a) b = c • tmul a b := by
  rw [tmul_def, ← TensorProduct.smul_tmul', coe_mk_smul, ← tmul_def]

@[simp, grind =] theorem tmul_mul_tmul (a₁ a₂ : A) (b₁ b₂ : B) :
    tmul a₁ b₁ * tmul a₂ b₂ = tmul (a₁ * a₂) (b₁ * b₂) := by
  rw [tmul_def, tmul_def, tmul_def, ← Completion.coe_mul']; congr 1; ext
  simp [Algebra.TensorProduct.tmul_mul_tmul]

@[simp, grind =] theorem star_tmul (a : A) (b : B) : star (tmul a b) = tmul (star a) (star b) := by
  rw [tmul_def, tmul_def, ← Completion.coe_star]; congr 1

/-- Nontriviality of `MinimalCStarTensor A B` when both factors are nontrivial. -/
instance instNontrivial [Nontrivial A] [Nontrivial B] : Nontrivial (MinimalCStarTensor A B) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A); obtain ⟨b, hb⟩ := exists_ne (0 : B)
  refine ⟨⟨tmul a b, 0, fun h ↦ ?_⟩⟩
  have hnorm : ‖tmul a b‖ = 0 := by simp [h]
  rw [norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hnorm; exact hnorm.elim ha hb

/-- Density of the $\mathbb{C}$-linear span of elementary tensors `tmul a b` in
`MinimalCStarTensor A B`. -/
theorem dense_span_tmul :
    Dense (Submodule.span ℂ {z : MinimalCStarTensor A B | ∃ (a : A) (b : B), tmul a b = z} :
      Set (MinimalCStarTensor A B)) := by
  let S_t : Set (MinimalCStarTensor A B) := {z | ∃ (a : A) (b : B), tmul a b = z}
  let K : Submodule ℂ (MinimalCStarTensor A B) := (Submodule.span ℂ S_t).topologicalClosure
  have htop : K = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine Completion.induction_on x (Submodule.isClosed_topologicalClosure _) fun ⟨v⟩ ↦ ?_
    refine TensorProduct.inductionOn v
      (fun a b ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, b, rfl⟩))
      fun v₁ v₂ hv₁ hv₂ ↦ ?_
    change ((⟨v₁ + v₂⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) ∈ K
    rw [coe_mk_add]; exact K.add_mem hv₁ hv₂
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  change (K : Set (MinimalCStarTensor A B)) = Set.univ; rw [htop, Submodule.top_coe]

/-- Two continuous $\mathbb{C}$-linear maps out of `MinimalCStarTensor A B` into a Hausdorff space
coincide when they agree on all elementary tensors `tmul a b`. -/
theorem continuousLinearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    [TopologicalSpace M] [T2Space M] {f g : MinimalCStarTensor A B →L[ℂ] M}
    (h : ∀ (a : A) (b : B), f (tmul a b) = g (tmul a b)) : f = g := by
  ext x
  refine Completion.induction_on x (isClosed_eq f.continuous g.continuous) fun ⟨v⟩ ↦ ?_
  refine TensorProduct.inductionOn v h fun v₁ v₂ hv₁ hv₂ ↦ ?_
  change f ((⟨v₁ + v₂⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B) =
    g ((⟨v₁ + v₂⟩ : MinimalPreCStarTensor A B) : MinimalCStarTensor A B)
  rw [coe_mk_add, map_add, map_add, hv₁, hv₂]

end Tmul

section UnitalTmul
variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

@[simp] theorem tmul_one_one : tmul (1 : A) (1 : B) = 1 := by
  rw [tmul_def, ← Completion.coe_one]; congr 1

end UnitalTmul

section SpatialEmbed
variable {A B H₁ H₂ : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  (π₁ : A →⋆ₙₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
  (π₂ : B →⋆ₙₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂)

private def preSpatialIsometry :
    MinimalPreCStarTensor A B →ₗᵢ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) where
  toFun u := CStarAlgebra.spatialTensorRep π₁ π₂ u.toTensor
  map_add' x y := by simp
  map_smul' c x := by simp
  norm_map' u := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [MinimalPreCStarTensor.norm_def,
      CStarAlgebra.minimalNorm_eq_norm_spatialTensorRep π₁ hπ₁ π₂ hπ₂]

/-- Canonical isometric non-unital $\star$-embedding of `MinimalCStarTensor A B` into
`HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂` induced by faithful $\star$-representations
`π₁` and `π₂`. -/
def spatialEmbed :
    MinimalCStarTensor A B →⋆ₙₐ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) :=
  let L := (preSpatialIsometry π₁ hπ₁ π₂ hπ₂).fromCompletion
  { toFun := L
    map_smul' c x := L.map_smul c x
    map_zero' := L.map_zero
    map_add' x y := L.map_add x y
    map_mul' x y := by
      refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) fun u v ↦ ?_
      rw [← Completion.coe_mul']; simp only [L, LinearIsometry.fromCompletion_apply_coe]
      change CStarAlgebra.spatialTensorRep π₁ π₂ (u * v).toTensor =
        CStarAlgebra.spatialTensorRep π₁ π₂ u.toTensor *
          CStarAlgebra.spatialTensorRep π₁ π₂ v.toTensor
      rw [MinimalPreCStarTensor.toTensor_mul, map_mul]
    map_star' x := by
      refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
      rw [← Completion.coe_star]; simp only [L, LinearIsometry.fromCompletion_apply_coe]
      change CStarAlgebra.spatialTensorRep π₁ π₂ (star u).toTensor =
        star (CStarAlgebra.spatialTensorRep π₁ π₂ u.toTensor)
      rw [MinimalPreCStarTensor.toTensor_star, map_star] }

@[simp, grind =] theorem spatialEmbed_coe (u : MinimalPreCStarTensor A B) :
    spatialEmbed π₁ hπ₁ π₂ hπ₂ (u : MinimalCStarTensor A B) =
      CStarAlgebra.spatialTensorRep π₁ π₂ u.toTensor :=
  (preSpatialIsometry π₁ hπ₁ π₂ hπ₂).fromCompletion_apply_coe u

@[simp, grind =] theorem spatialEmbed_tmul (a : A) (b : B) :
    spatialEmbed π₁ hπ₁ π₂ hπ₂ (tmul a b) =
      ContinuousLinearMap.tensorCompletion (π₁ a) (π₂ b) := by
  rw [tmul_def, spatialEmbed_coe, CStarAlgebra.spatialTensorRep_tmul]

@[simp] theorem norm_spatialEmbed (x : MinimalCStarTensor A B) :
    ‖spatialEmbed π₁ hπ₁ π₂ hπ₂ x‖ = ‖x‖ :=
  (preSpatialIsometry π₁ hπ₁ π₂ hπ₂).fromCompletion.norm_map x

/-- `MinimalCStarTensor.spatialEmbed` is an isometry. -/
theorem isometry_spatialEmbed : Isometry (spatialEmbed π₁ hπ₁ π₂ hπ₂) :=
  (preSpatialIsometry π₁ hπ₁ π₂ hπ₂).fromCompletion.isometry

/-- `MinimalCStarTensor.spatialEmbed` is injective. -/
theorem injective_spatialEmbed : Function.Injective (spatialEmbed π₁ hπ₁ π₂ hπ₂) :=
  (isometry_spatialEmbed π₁ hπ₁ π₂ hπ₂).injective

end SpatialEmbed

section UnitalSpatialEmbed
variable {A B H₁ H₂ : Type*} [CStarAlgebra A] [CStarAlgebra B]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  (π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (hπ₁ : Function.Injective π₁)
  (π₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (hπ₂ : Function.Injective π₂)

/-- Canonical isometric unital $\star$-embedding of `MinimalCStarTensor A B` into
`HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂` induced by faithful unital
$\star$-representations `π₁` and `π₂`. -/
def unitalSpatialEmbed :
    MinimalCStarTensor A B →⋆ₐ[ℂ] (HilbertTensor ℂ H₁ H₂ →L[ℂ] HilbertTensor ℂ H₁ H₂) where
  toFun := spatialEmbed π₁.toNonUnitalStarAlgHom hπ₁ π₂.toNonUnitalStarAlgHom hπ₂
  map_one' := by
    have h1 : Function.Injective π₁.toNonUnitalStarAlgHom := hπ₁
    have h2 : Function.Injective π₂.toNonUnitalStarAlgHom := hπ₂
    rw [← tmul_one_one, spatialEmbed_tmul π₁.toNonUnitalStarAlgHom h1 π₂.toNonUnitalStarAlgHom h2]
    simp [ContinuousLinearMap.tensorCompletion_one_one]
  map_mul' := (spatialEmbed π₁.toNonUnitalStarAlgHom hπ₁ π₂.toNonUnitalStarAlgHom hπ₂).map_mul'
  map_zero' := (spatialEmbed π₁.toNonUnitalStarAlgHom hπ₁ π₂.toNonUnitalStarAlgHom hπ₂).map_zero'
  map_add' := (spatialEmbed π₁.toNonUnitalStarAlgHom hπ₁ π₂.toNonUnitalStarAlgHom hπ₂).map_add'
  commutes' c := by
    have h1 : Function.Injective π₁.toNonUnitalStarAlgHom := hπ₁
    have h2 : Function.Injective π₂.toNonUnitalStarAlgHom := hπ₂
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      ← tmul_one_one, spatialEmbed_tmul π₁.toNonUnitalStarAlgHom h1 π₂.toNonUnitalStarAlgHom h2]
    simp [ContinuousLinearMap.tensorCompletion_one_one]
  map_star' := (spatialEmbed π₁.toNonUnitalStarAlgHom hπ₁ π₂.toNonUnitalStarAlgHom hπ₂).map_star'

@[simp, grind =] theorem unitalSpatialEmbed_coe (u : MinimalPreCStarTensor A B) :
    unitalSpatialEmbed π₁ hπ₁ π₂ hπ₂ (u : MinimalCStarTensor A B) =
      CStarAlgebra.unitalSpatialTensorRep π₁ π₂ u.toTensor :=
  spatialEmbed_coe π₁.toNonUnitalStarAlgHom (hπ₁ : Function.Injective π₁.toNonUnitalStarAlgHom)
    π₂.toNonUnitalStarAlgHom (hπ₂ : Function.Injective π₂.toNonUnitalStarAlgHom) u

@[simp, grind =] theorem unitalSpatialEmbed_tmul (a : A) (b : B) :
    unitalSpatialEmbed π₁ hπ₁ π₂ hπ₂ (tmul a b) =
      ContinuousLinearMap.tensorCompletion (π₁ a) (π₂ b) :=
  spatialEmbed_tmul π₁.toNonUnitalStarAlgHom (hπ₁ : Function.Injective π₁.toNonUnitalStarAlgHom)
    π₂.toNonUnitalStarAlgHom (hπ₂ : Function.Injective π₂.toNonUnitalStarAlgHom) a b

@[simp] theorem norm_unitalSpatialEmbed (x : MinimalCStarTensor A B) :
    ‖unitalSpatialEmbed π₁ hπ₁ π₂ hπ₂ x‖ = ‖x‖ :=
  norm_spatialEmbed π₁.toNonUnitalStarAlgHom (hπ₁ : Function.Injective π₁.toNonUnitalStarAlgHom)
    π₂.toNonUnitalStarAlgHom (hπ₂ : Function.Injective π₂.toNonUnitalStarAlgHom) x

/-- `MinimalCStarTensor.unitalSpatialEmbed` is an isometry. -/
theorem isometry_unitalSpatialEmbed : Isometry (unitalSpatialEmbed π₁ hπ₁ π₂ hπ₂) :=
  isometry_spatialEmbed π₁.toNonUnitalStarAlgHom (hπ₁ : Function.Injective π₁.toNonUnitalStarAlgHom)
    π₂.toNonUnitalStarAlgHom (hπ₂ : Function.Injective π₂.toNonUnitalStarAlgHom)

/-- `MinimalCStarTensor.unitalSpatialEmbed` is injective. -/
theorem injective_unitalSpatialEmbed : Function.Injective (unitalSpatialEmbed π₁ hπ₁ π₂ hπ₂) :=
  (isometry_unitalSpatialEmbed π₁ hπ₁ π₂ hπ₂).injective

end UnitalSpatialEmbed

section SpatialEmbedOp

/-- Canonical isometric unital $\star$-embedding
`MinimalCStarTensor (H →L[ℂ] H) (H →L[ℂ] H) →⋆ₐ[ℂ] (HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H)`
induced by `StarAlgHom.id ℂ (H →L[ℂ] H)`. -/
def spatialEmbedOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    MinimalCStarTensor (H →L[ℂ] H) (H →L[ℂ] H) →⋆ₐ[ℂ]
      (HilbertTensor ℂ H H →L[ℂ] HilbertTensor ℂ H H) :=
  unitalSpatialEmbed (StarAlgHom.id ℂ (H →L[ℂ] H)) (fun _ _ h ↦ h)
    (StarAlgHom.id ℂ (H →L[ℂ] H)) (fun _ _ h ↦ h)

@[simp, grind =] theorem spatialEmbedOp_tmul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T S : H →L[ℂ] H) :
    spatialEmbedOp H (tmul T S) = ContinuousLinearMap.tensorCompletion T S := by
  rw [spatialEmbedOp]; exact unitalSpatialEmbed_tmul _ _ _ _ T S

/-- `MinimalCStarTensor.spatialEmbedOp` is an isometry. -/
theorem isometry_spatialEmbedOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Isometry (spatialEmbedOp H) :=
  isometry_unitalSpatialEmbed (StarAlgHom.id ℂ (H →L[ℂ] H)) (fun _ _ h ↦ h)
    (StarAlgHom.id ℂ (H →L[ℂ] H)) (fun _ _ h ↦ h)

end SpatialEmbedOp

/-! ### Non-Vacuity Witness on `CStarMatrix (Fin 2) (Fin 2) ℂ` -/

section Witness

/-- Concrete `[Nontrivial]` noncommutative $C^*$-algebra witness on
`MinimalCStarTensor (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)`:
the minimal $C^*$-tensor product of two copies of $M_2(\mathbb{C})$ is nontrivial and carries
norm-one matrix-unit tensors $e_{01} \otimes 1$ and $e_{10} \otimes 1$ that fail to commute. -/
theorem exists_noncommuting_tmul_cstarMatrix_fin_two :
    Nontrivial (MinimalCStarTensor (CStarMatrix (Fin 2) (Fin 2) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      ∃ u v : MinimalCStarTensor (CStarMatrix (Fin 2) (Fin 2) ℂ)
        (CStarMatrix (Fin 2) (Fin 2) ℂ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u * v ≠ v * u := by
  refine ⟨inferInstance, ?_⟩
  let e01 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 1 1)
  let e10 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 0 1)
  let p0 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 0 0 1)
  let p1 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single 1 1 1)
  have hp0_mul : p0 * p0 = p0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p0, CStarMatrix.mul_apply]
  have hp0_star : star p0 = p0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p0, CStarMatrix.star_apply]
  have hp0_ne : p0 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun X : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ X 0 0) h; simp [p0] at h00
  have hp0_norm : ‖p0‖ = 1 := mul_right_cancel₀ (norm_pos_iff.mpr hp0_ne).ne' <| by
    calc ‖p0‖ * ‖p0‖ = ‖star p0 * p0‖ := (CStarRing.norm_star_mul_self (x := p0)).symm
      _ = ‖p0‖ := by rw [hp0_star, hp0_mul]
      _ = 1 * ‖p0‖ := (one_mul _).symm
  have he01_star : star e01 = e10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, CStarMatrix.star_apply]
  have he10_star : star e10 = e01 := by rw [← he01_star, star_star]
  have he01_mul : e01 * e10 = p0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, p0, CStarMatrix.mul_apply]
  have he10_mul : e10 * e01 = p1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, p1, CStarMatrix.mul_apply]
  have hp1_mul_p0 : p1 * p0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p1, p0, CStarMatrix.mul_apply]
  have he01_norm : ‖e01‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    calc ‖e01‖ ^ 2 = ‖e01‖ * ‖e01‖ := sq _
      _ = ‖e01 * star e01‖ := CStarRing.norm_self_mul_star.symm
      _ = ‖p0‖ := by rw [he01_star, he01_mul]
      _ = 1 ^ 2 := by rw [hp0_norm, one_pow]
  have he10_norm : ‖e10‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    calc ‖e10‖ ^ 2 = ‖e10‖ * ‖e10‖ := sq _
      _ = ‖star e10 * e10‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖p0‖ := by rw [he10_star, he01_mul]
      _ = 1 ^ 2 := by rw [hp0_norm, one_pow]
  refine ⟨tmul e01 1, tmul e10 1, by simp [he01_norm], by simp [he10_norm], ?_⟩
  intro heq
  have hmul := congrArg (· * tmul p0 (1 : CStarMatrix (Fin 2) (Fin 2) ℂ)) heq
  rw [tmul_mul_tmul, he01_mul, one_mul, tmul_mul_tmul, hp0_mul, one_mul,
    tmul_mul_tmul, he10_mul, one_mul, tmul_mul_tmul, hp1_mul_p0, zero_tmul] at hmul
  have hnorm := congrArg norm hmul
  rw [norm_tmul, hp0_norm, norm_one, mul_one, norm_zero] at hnorm
  exact one_ne_zero hnorm

end Witness

end MinimalCStarTensor

end PaperLib.CStarAlgebra
