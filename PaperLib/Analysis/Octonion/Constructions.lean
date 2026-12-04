module

public import PaperLib.Analysis.InnerProductSpace.TensorCompletion
public import PaperLib.Analysis.Octonion.HilbertSpace

/-!
# Canonical Constructions and Equivalences of Octonionic Hilbert Spaces

Canonical models, conjugate duality, tensor products, `L²` orthogonal direct sums, and bundled
isometric equivalences of octonionic pre-Hilbert and Hilbert spaces over
`TauCeti.DivisionOctonionReal` (`TauCeti.CayleyDickson ℍ[ℝ]`), formalized under standard Lean
axioms:

1. **Metric and inner-product inheritance**: `NormedAddCommGroup`, `valLinearIsometryEquiv`,
   `NormedSpace`, `InnerProductSpace`, and `CompleteSpace` on `NonAssocModule.ConjModule ℝ A H`,
   together with `IsNonAssocModule` and `IsLeftAltModule` inheritance on `WithLp p V`.
2. **Regular and conjugate octonionic Hilbert spaces**: `DivisionOctonionReal` (`⟪x, y⟫ₒ =
   x * star y`) and `NonAssocModule.ConjModule ℝ DivisionOctonionReal H` (`⟪x, y⟫ₒ =
   ⟪y.val, x.val⟫ₒ`), with second-associator duality formulas `octAssoc_conjModule` and
   `octAssoc_conjModule_eq_add`.
3. **Tensor products, completeness, and sharpness**: `H₁ ⊗[ℝ] H₂` as an octonionic pre-Hilbert
   space, completeness when one factor is finite-dimensional
   (`completeSpace_tensorProduct_of_finiteDimensional_left`,
   `completeSpace_tensorProduct_of_finiteDimensional_right`,
   `completeSpace_divisionOctonionReal_tensor_l2`), and infinite-dimensional incompleteness
   sharpness `not_completeSpace_octHilbert_tensorProduct`.
4. **Orthogonal direct sums and bundled equivalences**: `WithLp 2 (H₁ × H₂)` with split complete
   non-vacuity witness `exists_split_octHilbert_witness`, and `OctHilbertEquiv` with
   `OctHilbertEquiv.conjModuleConjModuleEquiv`.

## Main declarations

* `NonAssocModule.ConjModule.instNormedAddCommGroup`,
  `NonAssocModule.ConjModule.valLinearIsometryEquiv`,
  `NonAssocModule.ConjModule.instNormedSpace`,
  `NonAssocModule.ConjModule.instInnerProductSpace`,
  `NonAssocModule.ConjModule.instCompleteSpace`, `WithLp.instIsNonAssocModule`,
  `WithLp.instIsLeftAltModule`.
* `OctonionHilbert.instOctInnerDivisionOctonionReal`,
  `OctonionHilbert.instIsOctPreHilbertDivisionOctonionReal`,
  `OctonionHilbert.instIsOctHilbertDivisionOctonionReal`,
  `OctonionHilbert.instOctInnerConjModule`, `OctonionHilbert.instIsOctPreHilbertConjModule`,
  `OctonionHilbert.instIsOctHilbertConjModule`, `OctonionHilbert.octAssoc_conjModule`,
  `OctonionHilbert.octAssoc_conjModule_eq_add`.
* `OctonionHilbert.octInnerTensorMap`, `OctonionHilbert.instOctInnerTensorProduct`,
  `OctonionHilbert.instIsOctPreHilbertTensorProduct`,
  `OctonionHilbert.completeSpace_tensorProduct_of_finiteDimensional_left`,
  `OctonionHilbert.completeSpace_tensorProduct_of_finiteDimensional_right`,
  `OctonionHilbert.completeSpace_divisionOctonionReal_tensor_l2`,
  `OctonionHilbert.not_completeSpace_octHilbert_tensorProduct`.
* `OctonionHilbert.instOctInnerWithLpProd`, `OctonionHilbert.instIsOctPreHilbertWithLpProd`,
  `OctonionHilbert.instIsOctHilbertWithLpProd`, `OctonionHilbert.exists_split_octHilbert_witness`,
  `OctonionHilbert.OctHilbertEquiv`, `OctonionHilbert.OctHilbertEquiv.conjModuleConjModuleEquiv`.

## Source correspondence

* H. H. Goldstine and L. P. Horwitz, *Hilbert space with non-associative scalars. I*, Math. Ann.
  **154** (1964), 1--27; J. Rembieliński, *Tensor product of the octonionic Hilbert spaces and
  colour confinement*, J. Phys. A **11** (1978), 2323--2331.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace TensorProduct

/-! ### 1. Metric and inner-product structures on `ConjModule` and `WithLp` -/

namespace NonAssocModule.ConjModule

section InnerProduct

variable {A H : Type*} [NormedAddCommGroup H]

/-- Normed abelian group structure on `ConjModule ℝ A H` induced along `valEquiv`. -/
noncomputable instance instNormedAddCommGroup [Module ℝ H] :
    NormedAddCommGroup (ConjModule ℝ A H) :=
  NormedAddCommGroup.induced (ConjModule ℝ A H) H
    (valEquiv ℝ A H).toAddMonoidHom (valEquiv ℝ A H).injective

@[simp, grind =] theorem norm_eq [Module ℝ H] (x : ConjModule ℝ A H) : ‖x‖ = ‖x.val‖ := by rfl

/-- Canonical linear isometry equivalence `ConjModule ℝ A H ≃ₗᵢ[ℝ] H`. -/
@[expose] noncomputable def valLinearIsometryEquiv [NormedSpace ℝ H] :
    ConjModule ℝ A H ≃ₗᵢ[ℝ] H where
  __ := valEquiv ℝ A H
  norm_map' _ := rfl

@[simp, grind =] theorem valLinearIsometryEquiv_apply [NormedSpace ℝ H] (x : ConjModule ℝ A H) :
    valLinearIsometryEquiv x = x.val := by rfl

@[simp, grind =] theorem valLinearIsometryEquiv_symm_apply [NormedSpace ℝ H] (x : H) :
    (valLinearIsometryEquiv (A := A)).symm x = ⟨x⟩ := by rfl

/-- Normed `ℝ`-space structure on `ConjModule ℝ A H` induced along `valLinearIsometryEquiv`. -/
noncomputable instance instNormedSpace [NormedSpace ℝ H] :
    NormedSpace ℝ (ConjModule ℝ A H) :=
  NormedSpace.induced ℝ (ConjModule ℝ A H) H valLinearIsometryEquiv

/-- Real inner product space on `ConjModule ℝ A H` induced along `valLinearIsometryEquiv`. -/
noncomputable instance instInnerProductSpace [InnerProductSpace ℝ H] :
    InnerProductSpace ℝ (ConjModule ℝ A H) :=
  InnerProductSpace.induced valLinearIsometryEquiv

@[simp, grind =] theorem inner_eq [InnerProductSpace ℝ H] (x y : ConjModule ℝ A H) :
    ⟪x, y⟫_ℝ = ⟪x.val, y.val⟫_ℝ := by rfl

/-- Completeness of `ConjModule ℝ A H` inherited from `H`. -/
instance instCompleteSpace [Module ℝ H] [CompleteSpace H] : CompleteSpace (ConjModule ℝ A H) :=
  (completeSpace_congr (e := (valEquiv ℝ A H).toEquiv)
    (AddMonoidHomClass.isometry_of_norm (valEquiv ℝ A H).toAddMonoidHom
      fun _ ↦ rfl).isUniformEmbedding).mpr inferInstance

end InnerProduct

end NonAssocModule.ConjModule

namespace WithLp

open NonAssocModule

section NonAssocModule

variable {p : ENNReal} {A V : Type*} [NonAssocRing A] [AddCommGroup V] [SMul A V]

/-- `WithLp p V` inherits `IsNonAssocModule A` from `V`. -/
instance instIsNonAssocModule [IsNonAssocModule A V] : IsNonAssocModule A (WithLp p V) where
  add_smul a b x := Iff.mpr (ext_iff (p := p)) (IsNonAssocModule.add_smul a b x.ofLp)
  smul_add a x y := Iff.mpr (ext_iff (p := p)) (IsNonAssocModule.smul_add a x.ofLp y.ofLp)
  one_smul x := Iff.mpr (ext_iff (p := p)) (IsNonAssocModule.one_smul x.ofLp)

/-- `WithLp p V` inherits `IsLeftAltModule A` from `V`. -/
instance instIsLeftAltModule [IsLeftAltModule A V] : IsLeftAltModule A (WithLp p V) where
  smul_self_smul a x := Iff.mpr (ext_iff (p := p)) (IsLeftAltModule.smul_self_smul a x.ofLp)

end NonAssocModule

end WithLp

/-! ### 2. Canonical octonionic Hilbert constructions and equivalences -/

namespace OctonionHilbert

open NonAssocModule OctonionModule TauCeti TauCeti.CayleyDickson
open scoped OctonionHilbert

private theorem re_smul_real (t : ℝ) (x : DivisionOctonionReal) :
    (t • x).fst.re = t * x.fst.re := by simp

section RegularOctonion

/-- Canonical octonionic inner product on `DivisionOctonionReal`: `⟪x, y⟫ₒ = x * star y`. -/
instance instOctInnerDivisionOctonionReal : OctInner DivisionOctonionReal where
  octInner x y := x * star y

@[simp, grind =] theorem octInner_divisionOctonionReal (x y : DivisionOctonionReal) :
    ⟪x, y⟫ₒ = x * star y := by rfl

/-- `DivisionOctonionReal` is an octonionic pre-Hilbert space under `⟪x, y⟫ₒ = x * star y`. -/
instance instIsOctPreHilbertDivisionOctonionReal : IsOctPreHilbert DivisionOctonionReal where
  re_octInner x y := (real_inner_eq_re_mul_star x y).symm
  octInner_add_left x y z := add_mul x y (star z)
  octInner_smul_real_left t x y := smul_mul_assoc t x (star y)
  octInner_conj_symm x y := by simp
  re_octInner_smul_left p x y := re_mul_mul p x (star y)

/-- `DivisionOctonionReal` is a complete octonionic Hilbert space. -/
instance instIsOctHilbertDivisionOctonionReal : IsOctHilbert DivisionOctonionReal where

end RegularOctonion

section ConjModuleInstance

/-- Conjugate octonionic inner product on
`H⁻ = NonAssocModule.ConjModule ℝ DivisionOctonionReal H`. -/
instance instOctInnerConjModule {H : Type*} [OctInner H] :
    OctInner (NonAssocModule.ConjModule ℝ DivisionOctonionReal H) where
  octInner x y := ⟪y.val, x.val⟫ₒ

@[simp, grind =] theorem octInner_conjModule {H : Type*} [OctInner H]
    (x y : NonAssocModule.ConjModule ℝ DivisionOctonionReal H) :
    ⟪x, y⟫ₒ = ⟪y.val, x.val⟫ₒ := by rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SMul DivisionOctonionReal H] [IsLeftAltModule DivisionOctonionReal H]
  [IsScalarTower ℝ DivisionOctonionReal H] [SMulCommClass ℝ DivisionOctonionReal H]
  [OctInner H] [IsOctPreHilbert H]

/-- `H⁻` is an octonionic pre-Hilbert space. -/
instance instIsOctPreHilbertConjModule :
    IsOctPreHilbert (NonAssocModule.ConjModule ℝ DivisionOctonionReal H) where
  re_octInner x y := by rw [octInner_conjModule, IsOctPreHilbert.re_octInner, real_inner_comm]; rfl
  octInner_add_left x y z := octInner_add_right z.val x.val y.val
  octInner_smul_real_left t x y := octInner_smul_real_right t y.val x.val
  octInner_conj_symm x y := by
    rw [octInner_conjModule, octInner_conjModule]
    exact IsOctPreHilbert.octInner_conj_symm y.val x.val
  re_octInner_smul_left p x y := by
    rw [octInner_conjModule, NonAssocModule.ConjModule.val_smul, re_octInner_smul_right_star,
      star_star, re_mul_comm, octInner_conjModule]

/-- `H⁻` is an octonionic Hilbert space when `H` is complete. -/
instance instIsOctHilbertConjModule [CompleteSpace H] :
    IsOctHilbert (NonAssocModule.ConjModule ℝ DivisionOctonionReal H) where

private theorem octInner_commutator_swap (u v : H) (p : DivisionOctonionReal) :
    ⟪u, v⟫ₒ * p - p * ⟪u, v⟫ₒ = -(⟪v, u⟫ₒ * p - p * ⟪v, u⟫ₒ) := by
  have hxy : ⟪u, v⟫ₒ = trace ⟪v, u⟫ₒ • (1 : DivisionOctonionReal) - ⟪v, u⟫ₒ :=
    eq_sub_of_add_eq (by rw [IsOctPreHilbert.octInner_conj_symm u v, star_add_self])
  rw [hxy, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel

/-- **Duality formula for the second associator of `H⁻`**:
`octAssoc p x y = octAssoc p x.val y.val - (⟪x.val, y.val⟫ₒ * p - p * ⟪x.val, y.val⟫ₒ)`. -/
theorem octAssoc_conjModule (p : DivisionOctonionReal)
    (x y : NonAssocModule.ConjModule ℝ DivisionOctonionReal H) :
    octAssoc p x y = octAssoc p x.val y.val - (⟪x.val, y.val⟫ₒ * p - p * ⟪x.val, y.val⟫ₒ) := by
  have h1 : octAssoc p x y = octAssoc p x.val y.val +
      (⟪y.val, x.val⟫ₒ * p - p * ⟪y.val, x.val⟫ₒ) := by
    rw [octAssoc_def, octInner_conjModule, NonAssocModule.ConjModule.val_smul,
      octInner_smul_right, star_star, octAssoc_conj_left, octAssoc_swap (H := H) p y.val x.val,
      neg_neg, octInner_conjModule]; abel
  rw [h1, octInner_commutator_swap x.val y.val p, sub_neg_eq_add]

/-- Equivalent form of `octAssoc_conjModule` in terms of `⟪y.val, x.val⟫ₒ`. -/
theorem octAssoc_conjModule_eq_add (p : DivisionOctonionReal)
    (x y : NonAssocModule.ConjModule ℝ DivisionOctonionReal H) :
    octAssoc p x y = octAssoc p x.val y.val + (⟪y.val, x.val⟫ₒ * p - p * ⟪y.val, x.val⟫ₒ) := by
  rw [octAssoc_conjModule, octInner_commutator_swap x.val y.val p, sub_neg_eq_add]

end ConjModuleInstance

section TensorProductInstance

/-- Underlying `ℝ`-bilinear octonionic inner product map on `H₁ ⊗[ℝ] H₂`. -/
def octInnerTensorMap (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SMul DivisionOctonionReal H₁] [IsLeftAltModule DivisionOctonionReal H₁]
    [IsScalarTower ℝ DivisionOctonionReal H₁] [SMulCommClass ℝ DivisionOctonionReal H₁]
    [OctInner H₁] [IsOctPreHilbert H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] :
    H₁ ⊗[ℝ] H₂ →ₗ[ℝ] H₁ ⊗[ℝ] H₂ →ₗ[ℝ] DivisionOctonionReal :=
  TensorProduct.lift
    { toFun := fun u₁ ↦
        { toFun := fun x₁ ↦ TensorProduct.lift
            { toFun := fun u₂ ↦
                { toFun := fun x₂ ↦ ⟪x₁, x₂⟫_ℝ • ⟪u₁, u₂⟫ₒ
                  map_add' := fun x₂ y₂ ↦ by rw [inner_add_right, add_smul]
                  map_smul' := fun c x₂ ↦ by simp [inner_smul_right, mul_smul] }
              map_add' := fun u₂ v₂ ↦
                LinearMap.ext fun x₂ ↦ by simp [octInner_add_right, smul_add]
              map_smul' := fun c u₂ ↦ LinearMap.ext fun x₂ ↦ by
                simp [octInner_smul_real_right, smul_comm ⟪x₁, x₂⟫_ℝ c] }
          map_add' := fun x₁ y₁ ↦
            TensorProduct.ext' fun u₂ x₂ ↦ by simp [inner_add_left, add_smul]
          map_smul' := fun c x₁ ↦
            TensorProduct.ext' fun u₂ x₂ ↦ by simp [inner_smul_left, mul_smul] }
      map_add' := fun u₁ v₁ ↦ LinearMap.ext fun x₁ ↦ TensorProduct.ext' fun u₂ x₂ ↦ by
        simp [IsOctPreHilbert.octInner_add_left, smul_add]
      map_smul' := fun c u₁ ↦ LinearMap.ext fun x₁ ↦ TensorProduct.ext' fun u₂ x₂ ↦ by
        simp [IsOctPreHilbert.octInner_smul_real_left, smul_comm ⟪x₁, x₂⟫_ℝ c] }

section TensorInstances

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [SMul DivisionOctonionReal H₁] [IsLeftAltModule DivisionOctonionReal H₁]
  [IsScalarTower ℝ DivisionOctonionReal H₁] [SMulCommClass ℝ DivisionOctonionReal H₁]
  [OctInner H₁] [IsOctPreHilbert H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

@[simp, grind =] theorem octInnerTensorMap_tmul (u₁ u₂ : H₁) (x₁ x₂ : H₂) :
    octInnerTensorMap H₁ H₂ (u₁ ⊗ₜ[ℝ] x₁) (u₂ ⊗ₜ[ℝ] x₂) = ⟪x₁, x₂⟫_ℝ • ⟪u₁, u₂⟫ₒ := by rfl

/-- Canonical octonionic inner product on `H₁ ⊗[ℝ] H₂`. -/
scoped instance instOctInnerTensorProduct : OctInner (H₁ ⊗[ℝ] H₂) where
  octInner z₁ z₂ := octInnerTensorMap H₁ H₂ z₁ z₂

/-- Evaluation of the octonionic inner product on elementary tensors in `H₁ ⊗[ℝ] H₂`. -/
@[scoped simp] theorem octInner_tmul (u₁ u₂ : H₁) (x₁ x₂ : H₂) :
    ⟪u₁ ⊗ₜ[ℝ] x₁, u₂ ⊗ₜ[ℝ] x₂⟫ₒ = ⟪x₁, x₂⟫_ℝ • ⟪u₁, u₂⟫ₒ := by rfl

/-- `H₁ ⊗[ℝ] H₂` is an octonionic pre-Hilbert space. -/
scoped instance instIsOctPreHilbertTensorProduct : IsOctPreHilbert (H₁ ⊗[ℝ] H₂) where
  re_octInner z₁ z₂ := by
    induction z₁ using TensorProduct.inductionOn with
    | tmul u₁ x₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul u₂ x₂ =>
        rw [octInner_tmul, re_smul_real, IsOctPreHilbert.re_octInner, TensorProduct.inner_tmul]
        ring
      | add a b ha hb =>
        change (octInnerTensorMap H₁ H₂ (u₁ ⊗ₜ[ℝ] x₁) (a + b)).fst.re = ⟪u₁ ⊗ₜ[ℝ] x₁, a + b⟫_ℝ
        rw [map_add, add_fst, QuaternionAlgebra.re_add, inner_add_right]
        exact congrArg₂ (· + ·) ha hb
    | add a b ha hb =>
      change (octInnerTensorMap H₁ H₂ (a + b) z₂).fst.re = ⟪a + b, z₂⟫_ℝ
      rw [map_add, LinearMap.add_apply, add_fst, QuaternionAlgebra.re_add, inner_add_left]
      exact congrArg₂ (· + ·) ha hb
  octInner_add_left z₁ z₂ z₃ := by
    change octInnerTensorMap H₁ H₂ (z₁ + z₂) z₃ =
      octInnerTensorMap H₁ H₂ z₁ z₃ + octInnerTensorMap H₁ H₂ z₂ z₃
    rw [map_add, LinearMap.add_apply]
  octInner_smul_real_left t z₁ z₂ := by
    change octInnerTensorMap H₁ H₂ (t • z₁) z₂ = t • octInnerTensorMap H₁ H₂ z₁ z₂
    rw [map_smul, LinearMap.smul_apply]
  octInner_conj_symm z₁ z₂ := by
    induction z₁ using TensorProduct.inductionOn with
    | tmul u₁ x₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul u₂ x₂ =>
        rw [octInner_tmul, octInner_tmul, real_inner_comm x₁ x₂,
          IsOctPreHilbert.octInner_conj_symm u₁ u₂, CayleyDickson.star_smul]
      | add a b ha hb =>
        change octInnerTensorMap H₁ H₂ (u₁ ⊗ₜ[ℝ] x₁) (a + b) =
          star (octInnerTensorMap H₁ H₂ (a + b) (u₁ ⊗ₜ[ℝ] x₁))
        rw [map_add, map_add, LinearMap.add_apply, star_add]; exact congrArg₂ (· + ·) ha hb
    | add a b ha hb =>
      change octInnerTensorMap H₁ H₂ (a + b) z₂ = star (octInnerTensorMap H₁ H₂ z₂ (a + b))
      rw [map_add, LinearMap.add_apply, map_add, star_add]; exact congrArg₂ (· + ·) ha hb
  re_octInner_smul_left p z₁ z₂ := by
    induction z₁ using TensorProduct.inductionOn with
    | tmul u₁ x₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul u₂ x₂ =>
        rw [tensor_smul_tmul, octInner_tmul, octInner_tmul, re_smul_real,
          IsOctPreHilbert.re_octInner_smul_left, mul_smul_comm, re_smul_real]
      | add a b ha hb =>
        change (octInnerTensorMap H₁ H₂ (p • (u₁ ⊗ₜ[ℝ] x₁)) (a + b)).fst.re =
          (p * octInnerTensorMap H₁ H₂ (u₁ ⊗ₜ[ℝ] x₁) (a + b)).fst.re
        rw [map_add, map_add, mul_add, add_fst, add_fst, QuaternionAlgebra.re_add,
          QuaternionAlgebra.re_add]; exact congrArg₂ (· + ·) ha hb
    | add a b ha hb =>
      change (octInnerTensorMap H₁ H₂ (p • (a + b)) z₂).fst.re =
        (p * octInnerTensorMap H₁ H₂ (a + b) z₂).fst.re
      rw [IsNonAssocModule.smul_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        mul_add, add_fst, add_fst, QuaternionAlgebra.re_add, QuaternionAlgebra.re_add]
      exact congrArg₂ (· + ·) ha hb

end TensorInstances

section TensorCompleteness

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Completeness of `H₁ ⊗[ℝ] H₂` when `H₁` is finite-dimensional and `H₂` is complete. -/
theorem completeSpace_tensorProduct_of_finiteDimensional_left [FiniteDimensional ℝ H₁]
    [CompleteSpace H₂] : CompleteSpace (H₁ ⊗[ℝ] H₂) :=
  TensorProduct.completeSpace_of_finiteDimensional_left

/-- Completeness of `H₁ ⊗[ℝ] H₂` when `H₁` is complete and `H₂` is finite-dimensional. -/
theorem completeSpace_tensorProduct_of_finiteDimensional_right [CompleteSpace H₁]
    [FiniteDimensional ℝ H₂] : CompleteSpace (H₁ ⊗[ℝ] H₂) :=
  TensorProduct.completeSpace_of_finiteDimensional_right

/-- `DivisionOctonionReal ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2` is a complete octonionic Hilbert space. -/
theorem completeSpace_divisionOctonionReal_tensor_l2 :
    CompleteSpace (DivisionOctonionReal ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) :=
  TensorProduct.completeSpace_of_finiteDimensional_left

/-- **Hypothesis-sharpness witness for tensor-product completeness**: for the complete octonionic
Hilbert space `H₁ = DivisionOctonionReal ⊗[ℝ] ℓ²(ℕ, ℝ)` and the complete real Hilbert space
`H₂ = ℓ²(ℕ, ℝ)`, the algebraic tensor product `H₁ ⊗[ℝ] H₂` is an octonionic pre-Hilbert space yet
is not metrically complete when neither factor is finite-dimensional. -/
theorem not_completeSpace_octHilbert_tensorProduct :
    let H₁ := DivisionOctonionReal ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 2
    let H₂ := lp (fun _ : ℕ ↦ ℝ) 2
    CompleteSpace H₁ ∧ CompleteSpace H₂ ∧ IsOctPreHilbert (H₁ ⊗[ℝ] H₂) ∧
      ¬ CompleteSpace (H₁ ⊗[ℝ] H₂) := by
  refine ⟨completeSpace_divisionOctonionReal_tensor_l2, inferInstance, inferInstance,
    fun hcomp ↦ ?_⟩
  let L := lp (fun _ : ℕ ↦ ℝ) 2
  let e : (DivisionOctonionReal ⊗[ℝ] L) ⊗[ℝ] L ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 8 ↦ L ⊗[ℝ] L) :=
    (TensorProduct.assocIsometry ℝ DivisionOctonionReal L L).trans
      (TensorProduct.linearIsometryEquivPiLpOfBasis fanoOrthonormalBasis)
  have hpi : CompleteSpace (PiLp 2 (fun _ : Fin 8 ↦ L ⊗[ℝ] L)) :=
    e.toIsometryEquiv.completeSpace_iff.mp hcomp
  have hLL : CompleteSpace (L ⊗[ℝ] L) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    let f : ℕ → PiLp 2 (fun _ : Fin 8 ↦ L ⊗[ℝ] L) := fun n ↦ PiLp.single 2 (0 : Fin 8) (u n)
    have hf : CauchySeq f := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        simpa [f, dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single] using hN m hm n hn⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hf
    refine ⟨z 0, ?_⟩
    have hcont : Continuous (fun v : PiLp 2 (fun _ : Fin 8 ↦ L ⊗[ℝ] L) ↦ v 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 8 ↦ L ⊗[ℝ] L) 0
    have hf0 : (fun n ↦ f n 0) = u := by
      funext n
      change (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 8 ↦ L ⊗[ℝ] L) (0 : Fin 8) (u n))).ofLp 0 =
        u n
      rw [WithLp.ofLp_toLp, Pi.single_eq_same]
    rw [← hf0]; exact hcont.continuousAt.tendsto.comp hz
  exact TensorProduct.not_completeSpace_lp_tensorProduct hLL

end TensorCompleteness

end TensorProductInstance

section OrthogonalDirectSum

/-- Canonical octonionic inner product on the `L²` orthogonal direct sum `WithLp 2 (H₁ × H₂)`. -/
instance instOctInnerWithLpProd {H₁ H₂ : Type*} [OctInner H₁] [OctInner H₂] :
    OctInner (WithLp 2 (H₁ × H₂)) where
  octInner x y := ⟪x.ofLp.1, y.ofLp.1⟫ₒ + ⟪x.ofLp.2, y.ofLp.2⟫ₒ

@[simp, grind =] theorem octInner_withLp_prod {H₁ H₂ : Type*}
    [OctInner H₁] [OctInner H₂] (x y : WithLp 2 (H₁ × H₂)) :
    ⟪x, y⟫ₒ = ⟪x.fst, y.fst⟫ₒ + ⟪x.snd, y.snd⟫ₒ := by rfl

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [SMul DivisionOctonionReal H₁] [IsLeftAltModule DivisionOctonionReal H₁]
  [IsScalarTower ℝ DivisionOctonionReal H₁] [SMulCommClass ℝ DivisionOctonionReal H₁]
  [OctInner H₁] [IsOctPreHilbert H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [SMul DivisionOctonionReal H₂] [IsLeftAltModule DivisionOctonionReal H₂]
  [IsScalarTower ℝ DivisionOctonionReal H₂] [SMulCommClass ℝ DivisionOctonionReal H₂]
  [OctInner H₂] [IsOctPreHilbert H₂]

/-- The `L²` orthogonal direct sum `WithLp 2 (H₁ × H₂)` is an octonionic pre-Hilbert space. -/
instance instIsOctPreHilbertWithLpProd : IsOctPreHilbert (WithLp 2 (H₁ × H₂)) where
  re_octInner x y := by
    rw [octInner_withLp_prod, add_fst, QuaternionAlgebra.re_add, IsOctPreHilbert.re_octInner,
      IsOctPreHilbert.re_octInner, WithLp.prod_inner_apply]; rfl
  octInner_add_left x y z := by
    simp only [octInner_withLp_prod, WithLp.add_fst, WithLp.add_snd,
      IsOctPreHilbert.octInner_add_left]; abel
  octInner_smul_real_left t x y := by
    simp only [octInner_withLp_prod, WithLp.smul_fst, WithLp.smul_snd,
      IsOctPreHilbert.octInner_smul_real_left, smul_add]
  octInner_conj_symm x y := by
    simp only [octInner_withLp_prod, star_add]
    rw [IsOctPreHilbert.octInner_conj_symm x.fst y.fst,
      IsOctPreHilbert.octInner_conj_symm x.snd y.snd]
  re_octInner_smul_left p x y := by
    rw [octInner_withLp_prod, octInner_withLp_prod, mul_add, add_fst, add_fst,
      QuaternionAlgebra.re_add, QuaternionAlgebra.re_add]
    exact congrArg₂ (· + ·) (IsOctPreHilbert.re_octInner_smul_left p x.fst y.fst)
      (IsOctPreHilbert.re_octInner_smul_left p x.snd y.snd)

/-- The `L²` orthogonal direct sum `WithLp 2 (H₁ × H₂)` is an octonionic Hilbert space when both
summands are complete. -/
instance instIsOctHilbertWithLpProd [CompleteSpace H₁] [CompleteSpace H₂] :
    IsOctHilbert (WithLp 2 (H₁ × H₂)) where

/-- The two canonical summands of `WithLp 2 (H₁ × H₂)` are mutually orthogonal under `⟪·, ·⟫ₒ`. -/
theorem octInner_toLp_prod_inl_inr (x₁ : H₁) (x₂ : H₂) :
    ⟪WithLp.toLp 2 (x₁, (0 : H₂)), WithLp.toLp 2 ((0 : H₁), x₂)⟫ₒ = 0 := by
  simp [octInner_withLp_prod]

/-- The two canonical summands of `WithLp 2 (H₁ × H₂)` are mutually orthogonal under `⟪·, ·⟫ₒ`. -/
theorem octInner_toLp_prod_inr_inl (x₁ : H₁) (x₂ : H₂) :
    ⟪WithLp.toLp 2 ((0 : H₁), x₂), WithLp.toLp 2 (x₁, (0 : H₂))⟫ₒ = 0 := by
  simp [octInner_withLp_prod]

private theorem commutator_fano_e2_e1 :
    ⟪fanoBasis ℝ 2, fanoBasis ℝ 1⟫ₒ * fanoBasis ℝ 1 -
      fanoBasis ℝ 1 * ⟪fanoBasis ℝ 2, fanoBasis ℝ 1⟫ₒ = (2 : ℝ) • fanoBasis ℝ 2 := by
  have hs1 : star (fanoBasis ℝ 1) = -fanoBasis ℝ 1 := star_fanoBasis_of_ne_zero ℝ (by decide)
  have h21 : fanoBasis ℝ 2 * fanoBasis ℝ 1 = -fanoBasis ℝ 3 := by
    rw [fanoBasis_mul_anticomm ℝ (by decide) (by decide) (by decide), (fanoBasis_triple_123 ℝ).1]
  have h31 : fanoBasis ℝ 3 * fanoBasis ℝ 1 = fanoBasis ℝ 2 := (fanoBasis_triple_123 ℝ).2.2
  have h13 : fanoBasis ℝ 1 * fanoBasis ℝ 3 = -fanoBasis ℝ 2 := by
    rw [fanoBasis_mul_anticomm ℝ (by decide) (by decide) (by decide), h31]
  have hip : ⟪fanoBasis ℝ 2, fanoBasis ℝ 1⟫ₒ = fanoBasis ℝ 3 := by
    rw [octInner_divisionOctonionReal, hs1, mul_neg, h21, neg_neg]
  rw [hip, h31, h13, sub_neg_eq_add, ← two_smul ℝ]

/-- Non-vacuity witness: `WithLp 2 (DivisionOctonionReal × ConjModule ℝ DivisionOctonionReal
DivisionOctonionReal)` is a complete octonionic Hilbert space with nonzero associative and
conjugate-associative nuclei and non-vanishing second associator. -/
theorem exists_split_octHilbert_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : SMul DivisionOctonionReal H) (_ : IsLeftAltModule DivisionOctonionReal H)
      (_ : IsScalarTower ℝ DivisionOctonionReal H) (_ : SMulCommClass ℝ DivisionOctonionReal H)
      (_ : OctInner H),
      IsOctHilbert H ∧
      NonAssocModule.assocSubmodule ℝ DivisionOctonionReal H ≠ ⊥ ∧
      NonAssocModule.conjAssocSubmodule ℝ DivisionOctonionReal H ≠ ⊥ ∧
      ∃ (p : DivisionOctonionReal) (u v : H), octAssoc p u v ≠ 0 := by
  let C := NonAssocModule.ConjModule ℝ DivisionOctonionReal DivisionOctonionReal
  let H₀ := WithLp 2 (DivisionOctonionReal × C)
  have h10 : WithLp.toLp 2 ((1 : DivisionOctonionReal), (0 : C)) ∈
      NonAssocModule.assocSubmodule ℝ DivisionOctonionReal H₀ := fun p q ↦ by
    rw [WithLp.ext_iff, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_toLp]
    exact Prod.ext (by simp [smul_eq_mul]) (by simp [IsNonAssocModule.smul_zero])
  have h01 : WithLp.toLp 2 ((0 : DivisionOctonionReal), (⟨1⟩ : C)) ∈
      NonAssocModule.conjAssocSubmodule ℝ DivisionOctonionReal H₀ := fun p q ↦ by
    rw [WithLp.ext_iff, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_toLp]
    refine Prod.ext (by simp) ?_; apply NonAssocModule.ConjModule.ext; simp [smul_eq_mul, star_mul]
  refine ⟨H₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro hbot; rw [hbot] at h10
    have hfst := congrArg (fun z : H₀ ↦ z.fst.fst.re) h10; simp at hfst
  · intro hbot; rw [hbot] at h01
    have hsnd := congrArg (fun z : H₀ ↦ z.snd.val.fst.re) h01; simp at hsnd
  · refine ⟨fanoBasis ℝ 1, WithLp.toLp 2 ((0 : DivisionOctonionReal), (⟨fanoBasis ℝ 2⟩ : C)),
      WithLp.toLp 2 ((0 : DivisionOctonionReal), (⟨fanoBasis ℝ 1⟩ : C)), fun h ↦ ?_⟩
    have hzero : octAssoc (fanoBasis ℝ 1) (⟨fanoBasis ℝ 2⟩ : C) (⟨fanoBasis ℝ 1⟩ : C) = 0 := by
      have hf0 : (fanoBasis ℝ 1 • WithLp.toLp 2 ((0 : DivisionOctonionReal),
          (⟨fanoBasis ℝ 2⟩ : C))).fst = 0 := IsNonAssocModule.smul_zero _
      have hs0 : (fanoBasis ℝ 1 • WithLp.toLp 2 ((0 : DivisionOctonionReal),
          (⟨fanoBasis ℝ 2⟩ : C))).snd = fanoBasis ℝ 1 • (⟨fanoBasis ℝ 2⟩ : C) := rfl
      rw [octAssoc_def, octInner_withLp_prod, octInner_withLp_prod] at h
      simp only [hf0, hs0, WithLp.toLp_fst, WithLp.toLp_snd, octInner_zero_left, zero_add] at h
      rwa [octAssoc_def]
    have hval0 : octAssoc (fanoBasis ℝ 1) (fanoBasis ℝ 2) (fanoBasis ℝ 1) = 0 := by
      have hs1 : star (fanoBasis ℝ 1) = -fanoBasis ℝ 1 := star_fanoBasis_of_ne_zero ℝ (by decide)
      have h12 : fanoBasis ℝ 1 * fanoBasis ℝ 2 = fanoBasis ℝ 3 := (fanoBasis_triple_123 ℝ).1
      have h21 : fanoBasis ℝ 2 * fanoBasis ℝ 1 = -fanoBasis ℝ 3 := by
        rw [fanoBasis_mul_anticomm ℝ (by decide) (by decide) (by decide), h12]
      have h31 : fanoBasis ℝ 3 * fanoBasis ℝ 1 = fanoBasis ℝ 2 := (fanoBasis_triple_123 ℝ).2.2
      have h13 : fanoBasis ℝ 1 * fanoBasis ℝ 3 = -fanoBasis ℝ 2 := by
        rw [fanoBasis_mul_anticomm ℝ (by decide) (by decide) (by decide), h31]
      rw [octAssoc_def, octInner_divisionOctonionReal, octInner_divisionOctonionReal, smul_eq_mul,
        hs1, h12, mul_neg, mul_neg, h31, h21, neg_neg, h13, sub_self]
    have htrue := octAssoc_conjModule (fanoBasis ℝ 1) (⟨fanoBasis ℝ 2⟩ : C) (⟨fanoBasis ℝ 1⟩ : C)
    change _ = _ - (⟪fanoBasis ℝ 2, fanoBasis ℝ 1⟫ₒ * fanoBasis ℝ 1 -
      fanoBasis ℝ 1 * ⟪fanoBasis ℝ 2, fanoBasis ℝ 1⟫ₒ) at htrue
    rw [hzero, hval0, commutator_fano_e2_e1, zero_sub] at htrue
    have hre := congrArg (fun z : DivisionOctonionReal ↦ z.fst.imJ) htrue
    norm_num [fanoBasis_apply] at hre

end OrthogonalDirectSum

section BundledEquiv

/-- Bundled isomorphism of octonionic pre-Hilbert and Hilbert spaces: a real-linear isometric
equivalence `H₁ ≃ₗᵢ[ℝ] H₂` preserving left `DivisionOctonionReal`-scalar multiplication and the
octonionic inner product `⟪·, ·⟫ₒ`. -/
structure OctHilbertEquiv (H₁ H₂ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [SMul DivisionOctonionReal H₁] [OctInner H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [SMul DivisionOctonionReal H₂] [OctInner H₂] extends H₁ ≃ₗᵢ[ℝ] H₂ where
  /-- Preserves left octonionic scalar multiplication. -/
  map_oct_smul' : ∀ (p : DivisionOctonionReal) (x : H₁),
    toLinearIsometryEquiv (p • x) = p • toLinearIsometryEquiv x
  /-- Preserves the octonionic inner product. -/
  map_octInner' : ∀ x y : H₁, ⟪toLinearIsometryEquiv x, toLinearIsometryEquiv y⟫ₒ = ⟪x, y⟫ₒ

namespace OctHilbertEquiv

section API

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [SMul DivisionOctonionReal H₁] [OctInner H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [SMul DivisionOctonionReal H₂] [OctInner H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [SMul DivisionOctonionReal H₃] [OctInner H₃]

/-- `EquivLike` instance for `OctHilbertEquiv`. -/
instance instEquivLike : EquivLike (OctHilbertEquiv H₁ H₂) H₁ H₂ where
  coe e := e.toLinearIsometryEquiv
  inv e := e.toLinearIsometryEquiv.symm
  left_inv e := e.toLinearIsometryEquiv.left_inv
  right_inv e := e.toLinearIsometryEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk f₁ _ _ => cases e₂ with | mk f₂ _ _ =>
      congr 1; exact DFunLike.coe_injective h₁

/-- `LinearIsometryEquivClass` instance for `OctHilbertEquiv`. -/
instance instLinearIsometryEquivClass : LinearIsometryEquivClass (OctHilbertEquiv H₁ H₂) ℝ H₁ H₂
    where
  map_add e := e.toLinearIsometryEquiv.map_add
  map_smulₛₗ e := e.toLinearIsometryEquiv.map_smul
  norm_map e := e.toLinearIsometryEquiv.norm_map

/-- Extensionality for `OctHilbertEquiv` via pointwise equality. -/
@[ext] theorem ext {e₁ e₂ : OctHilbertEquiv H₁ H₂} (h : ∀ x : H₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toLinearIsometryEquiv_apply (e : OctHilbertEquiv H₁ H₂) (x : H₁) :
    e.toLinearIsometryEquiv x = e x := by rfl

@[simp, grind =] theorem map_oct_smul (e : OctHilbertEquiv H₁ H₂) (p : DivisionOctonionReal)
    (x : H₁) : e (p • x) = p • e x := e.map_oct_smul' p x

@[simp, grind =] theorem map_octInner (e : OctHilbertEquiv H₁ H₂) (x y : H₁) :
    ⟪e x, e y⟫ₒ = ⟪x, y⟫ₒ := e.map_octInner' x y

/-- Identity equivalence of an octonionic inner product space with itself. -/
def refl (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SMul DivisionOctonionReal H] [OctInner H] : OctHilbertEquiv H H where
  __ := LinearIsometryEquiv.refl ℝ H
  map_oct_smul' _ _ := rfl
  map_octInner' _ _ := rfl

@[simp, grind =] theorem refl_apply (x : H₁) : refl H₁ x = x := by rfl

/-- Inverse of an `OctHilbertEquiv`. -/
def symm (e : OctHilbertEquiv H₁ H₂) : OctHilbertEquiv H₂ H₁ where
  __ := e.toLinearIsometryEquiv.symm
  map_oct_smul' p y := e.toLinearIsometryEquiv.injective <| by
    rw [e.toLinearIsometryEquiv.apply_symm_apply, e.map_oct_smul',
      e.toLinearIsometryEquiv.apply_symm_apply]
  map_octInner' x y := by
    have h := e.map_octInner' (e.toLinearIsometryEquiv.symm x) (e.toLinearIsometryEquiv.symm y)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm

/-- Action of `OctHilbertEquiv.symm` via the underlying `LinearIsometryEquiv`. -/
theorem symm_apply (e : OctHilbertEquiv H₁ H₂) (y : H₂) :
    e.symm y = e.toLinearIsometryEquiv.symm y := by rfl

@[simp, grind =] theorem apply_symm_apply (e : OctHilbertEquiv H₁ H₂) (y : H₂) :
    e (e.symm y) = y := e.toLinearIsometryEquiv.apply_symm_apply y

@[simp, grind =] theorem symm_apply_apply (e : OctHilbertEquiv H₁ H₂) (x : H₁) :
    e.symm (e x) = x := e.toLinearIsometryEquiv.symm_apply_apply x

@[simp] theorem symm_symm (e : OctHilbertEquiv H₁ H₂) : e.symm.symm = e := by ext; rfl

@[simp] theorem refl_symm : (refl H₁).symm = refl H₁ := by ext; rfl

/-- Composition of two `OctHilbertEquiv`s. -/
def trans (e₁ : OctHilbertEquiv H₁ H₂) (e₂ : OctHilbertEquiv H₂ H₃) : OctHilbertEquiv H₁ H₃ where
  __ := e₁.toLinearIsometryEquiv.trans e₂.toLinearIsometryEquiv
  map_oct_smul' p x := by
    change e₂.toLinearIsometryEquiv (e₁.toLinearIsometryEquiv (p • x)) =
      p • e₂.toLinearIsometryEquiv (e₁.toLinearIsometryEquiv x)
    rw [e₁.map_oct_smul', e₂.map_oct_smul']
  map_octInner' x y := by
    change ⟪e₂.toLinearIsometryEquiv (e₁.toLinearIsometryEquiv x),
      e₂.toLinearIsometryEquiv (e₁.toLinearIsometryEquiv y)⟫ₒ = ⟪x, y⟫ₒ
    rw [e₂.map_octInner', e₁.map_octInner']

@[simp, grind =] theorem trans_apply (e₁ : OctHilbertEquiv H₁ H₂) (e₂ : OctHilbertEquiv H₂ H₃)
    (x : H₁) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

@[simp] theorem trans_symm (e₁ : OctHilbertEquiv H₁ H₂) (e₂ : OctHilbertEquiv H₂ H₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext; rfl

/-- Double conjugation `(H⁻)⁻` is canonically equivalent to `H` as an octonionic pre-Hilbert
space. -/
def conjModuleConjModuleEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [SMul DivisionOctonionReal H] [OctInner H] :
    OctHilbertEquiv
      (NonAssocModule.ConjModule ℝ DivisionOctonionReal
        (NonAssocModule.ConjModule ℝ DivisionOctonionReal H)) H where
  __ := (NonAssocModule.ConjModule.valLinearIsometryEquiv (A := DivisionOctonionReal)
    (H := NonAssocModule.ConjModule ℝ DivisionOctonionReal H)).trans
    (NonAssocModule.ConjModule.valLinearIsometryEquiv (A := DivisionOctonionReal) (H := H))
  map_oct_smul' p x := by simp [NonAssocModule.ConjModule.val_smul, star_star]
  map_octInner' x y := by simp [octInner_conjModule]

@[simp, grind =] theorem conjModuleConjModuleEquiv_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SMul DivisionOctonionReal H] [OctInner H]
    (x : NonAssocModule.ConjModule ℝ DivisionOctonionReal
      (NonAssocModule.ConjModule ℝ DivisionOctonionReal H)) :
    conjModuleConjModuleEquiv H x = x.val.val := by rfl

@[simp, grind =] theorem conjModuleConjModuleEquiv_symm_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [SMul DivisionOctonionReal H] [OctInner H] (x : H) :
    (conjModuleConjModuleEquiv H).symm x = ⟨⟨x⟩⟩ := by rfl

end API

end OctHilbertEquiv

end BundledEquiv

end OctonionHilbert
