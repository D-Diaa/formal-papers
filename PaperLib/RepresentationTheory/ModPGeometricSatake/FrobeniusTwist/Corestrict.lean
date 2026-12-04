module

public import Mathlib.RingTheory.Bialgebra.Hom
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Symmetric

import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Strong Monoidality, Exactness, and Functoriality of Comodule Corestriction

This module equips the ambient comodule category `TauCeti.ComoduleCat R C` with its diagonal
monoidal and symmetric monoidal structures and develops the categorical properties of comodule
corestriction along coalgebra and bialgebra homomorphisms on both `TauCeti.ComoduleCat` and
`TauCeti.FGComoduleCat`:

1. **Monoidal and symmetric monoidal structure on `ComoduleCat R C`**:
   for any `R`-bialgebra `C`, `ComoduleCat.{u, v, u} R C` carries the diagonal tensor product
   monoidal structure (`TauCeti.ComoduleCat.instMonoidalCategory`), and when `C` is commutative
   it inherits the tensor-product swap symmetric monoidal structure
   (`TauCeti.ComoduleCat.instBraidedCategory`, `TauCeti.ComoduleCat.instSymmetricCategory`)
   compatible with `forget₂` to `SemimoduleCat R`.
2. **Functoriality and module-theoretic preservation of corestriction**:
   for any coalgebra homomorphism `f : C →ₗc[R] D`, corestriction on `ComoduleCat` and
   `FGComoduleCat` commutes strictly with `forget₂` to `SemimoduleCat R` and `ModuleCat R`,
   preserves `Module.Free`, `Module.Finite`, `Module.Projective`, and `Module.finrank`, and
   satisfies natural identity and composition isomorphisms (`corestrictIdIso`, `corestrictCompIso`)
   whose components act as the identity on underlying carriers.
3. **Exactness and strong monoidality of corestriction**:
   over a commutative ring `R`, corestriction is additive and preserves finite colimits
   unconditionally, and preserves finite limits (hence is exact) over `R`-flat coalgebras (with
   `IsNoetherianRing R` on `FGComoduleCat`). Along any `R`-bialgebra homomorphism
   `F : H₁ →ₐc[R] H₂`, `corestrict F.toCoalgHom` carries a canonical strong monoidal functor
   structure on both `ComoduleCat` and `FGComoduleCat` (`instMonoidalCorestrict`,
   `corestrictMonoidalFunctor`) whose unit and tensorator comparisons (`corestrictEpsilonIso`,
   `corestrictMuIso`) act as identities on underlying carriers.

## Main declarations

* `TauCeti.ComoduleCat.instMonoidalCategory`, `TauCeti.ComoduleCat.instBraidedCategory`,
  `TauCeti.ComoduleCat.instSymmetricCategory`: diagonal monoidal and symmetric monoidal structures
  on `ComoduleCat R C`.
* `TauCeti.ComoduleCat.corestrictIdIso`, `TauCeti.ComoduleCat.corestrictCompIso`,
  `TauCeti.ComoduleCat.instPreservesFiniteColimitsCorestrict`,
  `TauCeti.ComoduleCat.instPreservesFiniteLimitsCorestrict`,
  `TauCeti.ComoduleCat.instMonoidalCorestrict`: functoriality, exactness, and strong monoidality
  of `ComoduleCat.corestrict`.
* `TauCeti.FGComoduleCat.corestrictIdIso`, `TauCeti.FGComoduleCat.corestrictCompIso`,
  `TauCeti.FGComoduleCat.instPreservesFiniteColimitsCorestrict`,
  `TauCeti.FGComoduleCat.instPreservesFiniteLimitsCorestrict`,
  `TauCeti.FGComoduleCat.corestrictEpsilonIso`, `TauCeti.FGComoduleCat.corestrictMuIso`,
  `TauCeti.FGComoduleCat.instMonoidalCorestrict`,
  `TauCeti.FGComoduleCat.corestrictMonoidalFunctor`: functoriality, exactness, and strong
  monoidality of `FGComoduleCat.corestrict` along `BialgHom`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.ComoduleCat

universe u v w z x

section AmbientMonoidal

variable (R : Type u) [CommSemiring R] (C : Type v) [Semiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

/-- Diagonal tensor product of two right `C`-comodules in `ComoduleCat R C`. -/
noncomputable abbrev tensor (M N : ComoduleCat.{u, v, u} R C) : ComoduleCat.{u, v, u} R C :=
  of R C (M ⊗[R] N)

/-- Tensor product of two comodule morphisms in `ComoduleCat R C`. -/
noncomputable abbrev tensorMap {M M' N N' : ComoduleCat.{u, v, u} R C}
    (f : M ⟶ M') (g : N ⟶ N') : tensor R C M N ⟶ tensor R C M' N' :=
  ofHom (R := R) (C := C) (Comodule.Hom.tensorMap f g)

/-- Trivial comodule unit `R` in `ComoduleCat R C`. -/
noncomputable abbrev tensorUnit : ComoduleCat.{u, v, u} R C :=
  let _ : Comodule R C R := Comodule.trivial (R := R) (C := C) (M := R)
  of R C R

/-- Associator isomorphism `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)` in `ComoduleCat R C`. -/
noncomputable def tensorAssociator (M N P : ComoduleCat.{u, v, u} R C) :
    tensor R C (tensor R C M N) P ≅ tensor R C M (tensor R C N P) :=
  isoOfLinearEquiv (R := R) (C := C) (TensorProduct.assoc R M N P) <| by
    have h : TensorProduct.map (TensorProduct.assoc R M N P).toLinearMap
          (LinearMap.id : C →ₗ[R] C) ∘ₗ
          Comodule.coact (R := R) (C := C) (M := (M ⊗[R] N) ⊗[R] P) =
        Comodule.coact (R := R) (C := C) (M := M ⊗[R] (N ⊗[R] P)) ∘ₗ
          (TensorProduct.assoc R M N P).toLinearMap := by
      apply TensorProduct.ext_threefold
      intro m n p
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.assoc_tmul, Comodule.tensor_coact, Comodule.tensorCoact_tmul]
      exact Comodule.tensorCombine_assoc (R := R) (C := C)
        (Comodule.coact (R := R) (C := C) (M := M) m)
        (Comodule.coact (R := R) (C := C) (M := N) n)
        (Comodule.coact (R := R) (C := C) (M := P) p)
    exact h

/-- Left unitor isomorphism `R ⊗ M ≅ M` in `ComoduleCat R C`. -/
noncomputable def tensorLeftUnitor (M : ComoduleCat.{u, v, u} R C) :
    tensor R C (tensorUnit R C) M ≅ M :=
  let _ : Comodule R C R := Comodule.trivial (R := R) (C := C) (M := R)
  isoOfLinearEquiv (R := R) (C := C) (TensorProduct.lid R M) <| by
    have h : TensorProduct.map (TensorProduct.lid R M).toLinearMap
          (LinearMap.id : C →ₗ[R] C) ∘ₗ Comodule.coact (R := R) (C := C) (M := R ⊗[R] M) =
        Comodule.coact (R := R) (C := C) (M := M) ∘ₗ (TensorProduct.lid R M).toLinearMap := by
      apply TensorProduct.ext'
      intro r m
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, Comodule.tensor_coact, Comodule.tensorCoact_tmul,
        Comodule.trivial_coact_apply]
      rw [map_smul]
      exact Comodule.tensorCombine_lid (R := R) (C := C) r
        (Comodule.coact (R := R) (C := C) (M := M) m)
    exact h

/-- Right unitor isomorphism `M ⊗ R ≅ M` in `ComoduleCat R C`. -/
noncomputable def tensorRightUnitor (M : ComoduleCat.{u, v, u} R C) :
    tensor R C M (tensorUnit R C) ≅ M :=
  let _ : Comodule R C R := Comodule.trivial (R := R) (C := C) (M := R)
  isoOfLinearEquiv (R := R) (C := C) (TensorProduct.rid R M) <| by
    have h : TensorProduct.map (TensorProduct.rid R M).toLinearMap
          (LinearMap.id : C →ₗ[R] C) ∘ₗ Comodule.coact (R := R) (C := C) (M := M ⊗[R] R) =
        Comodule.coact (R := R) (C := C) (M := M) ∘ₗ (TensorProduct.rid R M).toLinearMap := by
      apply TensorProduct.ext'
      intro m r
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, Comodule.tensor_coact, Comodule.tensorCoact_tmul,
        Comodule.trivial_coact_apply]
      rw [map_smul]
      exact Comodule.tensorCombine_rid (R := R) (C := C)
        (Comodule.coact (R := R) (C := C) (M := M) m) r
    exact h

/-- Monoidal category structure data on `ComoduleCat R C` under the diagonal tensor product. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (ComoduleCat.{u, v, u} R C) where
  tensorObj := tensor R C
  whiskerLeft M _ _ f := tensorMap R C (𝟙 M) f
  whiskerRight f M := tensorMap R C f (𝟙 M)
  tensorHom := tensorMap R C
  tensorUnit := tensorUnit R C
  associator := tensorAssociator R C
  leftUnitor := tensorLeftUnitor R C
  rightUnitor := tensorRightUnitor R C

/-- Right comodules `ComoduleCat R C` over an `R`-bialgebra form a monoidal category under the
diagonal tensor product. -/
noncomputable instance instMonoidalCategory :
    MonoidalCategory (ComoduleCat.{u, v, u} R C) :=
  Monoidal.induced
    (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R))
    { μIso := fun _ _ ↦ Iso.refl _
      εIso := Iso.refl _
      associator_eq := fun _ _ _ ↦ by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
      leftUnitor_eq := fun _ ↦ by ext1; exact TensorProduct.ext rfl
      rightUnitor_eq := fun _ ↦ by ext1; exact TensorProduct.ext rfl }

variable {R C}

@[simp]
theorem whiskerLeft_toLinearMap (X : ComoduleCat.{u, v, u} R C)
    {Y Z : ComoduleCat.{u, v, u} R C} (f : Y ⟶ Z) :
    (X ◁ f).toLinearMap = TensorProduct.map LinearMap.id f.toLinearMap := rfl

@[simp]
theorem whiskerRight_toLinearMap {X Y : ComoduleCat.{u, v, u} R C}
    (f : X ⟶ Y) (Z : ComoduleCat.{u, v, u} R C) :
    (f ▷ Z).toLinearMap = TensorProduct.map f.toLinearMap LinearMap.id := rfl

@[simp]
theorem associator_hom_toLinearMap (M N P : ComoduleCat.{u, v, u} R C) :
    ((α_ M N P).hom).toLinearMap = (TensorProduct.assoc R M N P).toLinearMap := rfl

@[simp]
theorem leftUnitor_hom_toLinearMap (M : ComoduleCat.{u, v, u} R C) :
    ((λ_ M).hom).toLinearMap = (TensorProduct.lid R M).toLinearMap := rfl

@[simp]
theorem leftUnitor_inv_toLinearMap (M : ComoduleCat.{u, v, u} R C) :
    ((λ_ M).inv).toLinearMap = (TensorProduct.lid R M).symm.toLinearMap := rfl

@[simp]
theorem rightUnitor_hom_toLinearMap (M : ComoduleCat.{u, v, u} R C) :
    ((ρ_ M).hom).toLinearMap = (TensorProduct.rid R M).toLinearMap := rfl

@[simp]
theorem rightUnitor_inv_toLinearMap (M : ComoduleCat.{u, v, u} R C) :
    ((ρ_ M).inv).toLinearMap = (TensorProduct.rid R M).symm.toLinearMap := rfl

end AmbientMonoidal

section AmbientSymmetric

variable (R : Type u) [CommSemiring R] (C : Type v) [CommSemiring C] [Bialgebra R C]

attribute [local instance] Comodule.tensor

/-- Tensor-product swap braiding `M ⊗ N ≅ N ⊗ M` in `ComoduleCat R C` for a commutative
bialgebra `C`. -/
noncomputable def tensorBraiding (M N : ComoduleCat.{u, v, u} R C) :
    tensor R C M N ≅ tensor R C N M :=
  isoOfLinearEquiv (R := R) (C := C) (TensorProduct.comm R M N) <| by
    have h : TensorProduct.map (TensorProduct.comm R M N).toLinearMap
          (LinearMap.id : C →ₗ[R] C) ∘ₗ
          Comodule.coact (R := R) (C := C) (M := M ⊗[R] N) =
        Comodule.coact (R := R) (C := C) (M := N ⊗[R] M) ∘ₗ
          (TensorProduct.comm R M N).toLinearMap := by
      apply TensorProduct.ext'
      intro m n
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, Comodule.tensor_coact, Comodule.tensorCoact_tmul]
      exact Comodule.tensorCombine_comm (R := R) (C := C)
        (Comodule.coact (R := R) (C := C) (M := M) m)
        (Comodule.coact (R := R) (C := C) (M := N) n)
    exact h

/-- Braided monoidal category structure on `ComoduleCat R C` for a commutative bialgebra `C`. -/
noncomputable instance instBraidedCategory :
    BraidedCategory (ComoduleCat.{u, v, u} R C) :=
  BraidedCategory.ofFaithful
    (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R))
    (tensorBraiding R C) fun _ _ ↦ by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl

/-- The forgetful functor from `ComoduleCat R C` to `SemimoduleCat R` is braided. -/
noncomputable instance instForgetBraided :
    (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R)).Braided where
  braided _ _ := by ext1; exact TensorProduct.ext' fun _ _ ↦ rfl

/-- Symmetric monoidal category structure on `ComoduleCat R C` for a commutative bialgebra `C`. -/
noncomputable instance instSymmetricCategory :
    SymmetricCategory (ComoduleCat.{u, v, u} R C) :=
  SymmetricCategory.ofFaithful
    (forget₂ (ComoduleCat.{u, v, u} R C) (SemimoduleCat.{u} R))

variable {R C} in
@[simp]
theorem braiding_hom_toLinearMap (M N : ComoduleCat.{u, v, u} R C) :
    ((β_ M N).hom).toLinearMap = (TensorProduct.comm R M N).toLinearMap := rfl

end AmbientSymmetric

section AmbientCorestrictFunctoriality

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w} {E : Type z}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- Corestriction on `ComoduleCat` commutes strictly with `forget₂` to `SemimoduleCat R`. -/
theorem corestrict_comp_forget₂_semimoduleCat (f : C →ₗc[R] D) :
    corestrict.{u, v, w, x} f ⋙ forget₂ (ComoduleCat.{u, w, x} R D) (SemimoduleCat.{x} R) =
      forget₂ (ComoduleCat.{u, v, x} R C) (SemimoduleCat.{x} R) := rfl

/-- Corestricting `M : ComoduleCat R C` preserves `Module.Free R`. -/
theorem free_corestrict_obj (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C) [Module.Free R M] :
    Module.Free R ((corestrict f).obj M) :=
  ‹Module.Free R M›

/-- Corestricting `M : ComoduleCat R C` preserves `Module.Finite R`. -/
theorem finite_corestrict_obj (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C)
    [Module.Finite R M] :
    Module.Finite R ((corestrict f).obj M) :=
  ‹Module.Finite R M›

/-- Corestricting `M : ComoduleCat R C` preserves `Module.Projective R`. -/
theorem projective_corestrict_obj (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C)
    [Module.Projective R M] :
    Module.Projective R ((corestrict f).obj M) :=
  ‹Module.Projective R M›

/-- Corestriction on `ComoduleCat` preserves `Module.finrank R`. -/
theorem finrank_corestrict_obj (f : C →ₗc[R] D) (M : ComoduleCat.{u, v, x} R C) :
    Module.finrank R ((corestrict f).obj M) = Module.finrank R M := rfl

/-- Natural isomorphism `ComoduleCat.corestrict (CoalgHom.id R C) ≅ 𝟭 (ComoduleCat R C)`. -/
noncomputable def corestrictIdIso :
    corestrict (CoalgHom.id R C) ≅ 𝟭 (ComoduleCat.{u, v, x} R C) :=
  NatIso.ofComponents
    (fun M ↦ isoOfLinearEquiv (R := R) (C := C) (LinearEquiv.refl R M) <| by
      have h : TensorProduct.map (LinearEquiv.refl R M).toLinearMap
            (LinearMap.id : C →ₗ[R] C) ∘ₗ
          Comodule.corestrictCoact (M := M) (CoalgHom.id R C) =
        Comodule.coact (R := R) (C := C) (M := M) ∘ₗ (LinearEquiv.refl R M).toLinearMap := by
        rw [Comodule.corestrictCoact_id]; ext m; simp
      exact h)
    (fun _ ↦ Comodule.Hom.ext fun _ ↦ rfl)

/-- Natural isomorphism `ComoduleCat.corestrict (g.comp f) ≅ corestrict f ⋙ corestrict g`. -/
noncomputable def corestrictCompIso (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    corestrict (g.comp f) ≅ corestrict.{u, v, w, x} f ⋙ corestrict.{u, w, z, x} g :=
  NatIso.ofComponents
    (fun M ↦ isoOfLinearEquiv (R := R) (C := E) (LinearEquiv.refl R M) <| by
      let cD : Comodule R D M := Comodule.Corestrict f
      have h : TensorProduct.map (LinearEquiv.refl R M).toLinearMap
            (LinearMap.id : E →ₗ[R] E) ∘ₗ
          Comodule.corestrictCoact (M := M) (g.comp f) =
        (@Comodule.corestrictCoact R _ D E _ _ _ _ _ _ (M : Type x) _ _ cD g) ∘ₗ
          (LinearEquiv.refl R M).toLinearMap := by
        rw [Comodule.corestrictCoact_comp]; ext m; simp
      exact h)
    (fun _ ↦ Comodule.Hom.ext fun _ ↦ rfl)

end AmbientCorestrictFunctoriality

section AmbientCorestrictExactness

open CategoryTheory.Limits

variable {R : Type u} [CommRing R]
variable {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestriction on `ComoduleCat` commutes strictly with `forget₂` to `ModuleCat R`. -/
theorem corestrict_comp_forget₂_moduleCat (f : C →ₗc[R] D) :
    corestrict.{u, v, w, x} f ⋙ forget₂ (ComoduleCat.{u, w, x} R D) (ModuleCat.{x} R) =
      forget₂ (ComoduleCat.{u, v, x} R C) (ModuleCat.{x} R) := rfl

/-- `ComoduleCat.corestrict f` is additive over any commutative ring `R`. -/
instance instAdditiveCorestrict (f : C →ₗc[R] D) :
    (corestrict.{u, v, w, x} f).Additive where
  map_add := rfl

/-- Corestriction on `ComoduleCat` preserves all finite colimits (including cokernels) without any
flatness assumption. -/
noncomputable instance instPreservesFiniteColimitsCorestrict (f : C →ₗc[R] D) :
    PreservesFiniteColimits (corestrict.{u, v, w, x} f) := by
  let G := forget₂ (ComoduleCat.{u, w, x} R D) (ModuleCat.{x} R)
  have : HasFiniteBiproducts (ComoduleCat.{u, w, x} R D) := .of_hasFiniteProducts
  have : HasBinaryBiproducts (ComoduleCat.{u, w, x} R D) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have : HasCoequalizers (ComoduleCat.{u, w, x} R D) := Preadditive.hasCoequalizers_of_hasCokernels
  have : HasFiniteColimits (ComoduleCat.{u, w, x} R D) :=
    hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  have : PreservesFiniteColimits G := Functor.preservesFiniteColimits_of_preservesCokernels G
  have : ReflectsFiniteColimits G :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have : HasFiniteBiproducts (ComoduleCat.{u, v, x} R C) := .of_hasFiniteProducts
  have : HasBinaryBiproducts (ComoduleCat.{u, v, x} R C) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have : HasCoequalizers (ComoduleCat.{u, v, x} R C) := Preadditive.hasCoequalizers_of_hasCokernels
  have : PreservesFiniteColimits (corestrict.{u, v, w, x} f ⋙ G) :=
    Functor.preservesFiniteColimits_of_preservesCokernels
      (forget₂ (ComoduleCat.{u, v, x} R C) (ModuleCat.{x} R))
  exact preservesFiniteColimits_of_reflects_of_preserves (corestrict.{u, v, w, x} f) G

/-- Over flat `R`-coalgebras `C` and `D`, corestriction on `ComoduleCat` preserves all finite
limits (including kernels), making `corestrict f` an exact functor of abelian categories. -/
noncomputable instance instPreservesFiniteLimitsCorestrict [Module.Flat R C] [Module.Flat R D]
    (f : C →ₗc[R] D) :
    PreservesFiniteLimits (corestrict.{u, v, w, x} f) := by
  let G := forget₂ (ComoduleCat.{u, w, x} R D) (ModuleCat.{x} R)
  have : PreservesFiniteLimits (corestrict.{u, v, w, x} f ⋙ G) :=
    inferInstanceAs
      (PreservesFiniteLimits (forget₂ (ComoduleCat.{u, v, x} R C) (ModuleCat.{x} R)))
  exact preservesFiniteLimits_of_reflects_of_preserves (corestrict.{u, v, w, x} f) G

end AmbientCorestrictExactness

section AmbientMonoidalCorestrict

variable {R : Type u} [CommSemiring R]
variable {H₁ : Type v} [Semiring H₁] [Bialgebra R H₁]
variable {H₂ : Type w} [Semiring H₂] [Bialgebra R H₂]

attribute [local instance] Comodule.tensor

/-- Unit comparison isomorphism
`𝟙_ (ComoduleCat R H₂) ≅ (corestrict F.toCoalgHom).obj (𝟙_ _)`. -/
noncomputable def corestrictEpsilonIso (F : H₁ →ₐc[R] H₂) :
    𝟙_ (ComoduleCat.{u, w, u} R H₂) ≅
      (corestrict F.toCoalgHom).obj (𝟙_ (ComoduleCat.{u, v, u} R H₁)) :=
  isoOfLinearEquiv (R := R) (C := H₂) (LinearEquiv.refl R R) <| by
    let : Comodule R H₁ R := Comodule.trivial (R := R) (C := H₁) (M := R)
    let : Comodule R H₂ R := Comodule.trivial (R := R) (C := H₂) (M := R)
    have h1 : F.toCoalgHom.toLinearMap (1 : H₁) = 1 := map_one F
    have h : TensorProduct.map (LinearEquiv.refl R R).toLinearMap
          (LinearMap.id : H₂ →ₗ[R] H₂) ∘ₗ
        Comodule.coact (R := R) (C := H₂) (M := R) =
      Comodule.corestrictCoact (M := R) F.toCoalgHom ∘ₗ (LinearEquiv.refl R R).toLinearMap := by
      ext
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply,
        Comodule.trivial_coact_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Comodule.corestrictCoact_apply, h1]
    exact h

/-- Tensorator isomorphism
`(corestrict F.toCoalgHom).obj M ⊗ (corestrict F.toCoalgHom).obj N ≅
(corestrict F.toCoalgHom).obj (M ⊗ N)` in `ComoduleCat`. -/
noncomputable def corestrictMuIso (F : H₁ →ₐc[R] H₂)
    (M N : ComoduleCat.{u, v, u} R H₁) :
    ((corestrict F.toCoalgHom).obj M ⊗ (corestrict F.toCoalgHom).obj N) ≅
      (corestrict F.toCoalgHom).obj (M ⊗ N) :=
  isoOfLinearEquiv (R := R) (C := H₂) (LinearEquiv.refl R (M ⊗[R] N)) <| by
    let cM : Comodule R H₂ M := Comodule.Corestrict F.toCoalgHom
    let cN : Comodule R H₂ N := Comodule.Corestrict F.toCoalgHom
    have h : TensorProduct.map (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap
          (LinearMap.id : H₂ →ₗ[R] H₂) ∘ₗ
        (@Comodule.tensorCoact R H₂ M N _ _ _ _ _ cM _ _ cN) =
      Comodule.corestrictCoact (M := M ⊗[R] N) F.toCoalgHom ∘ₗ
        (LinearEquiv.refl R (M ⊗[R] N)).toLinearMap := by
      apply TensorProduct.ext'
      intro m n
      have hlin : F.toCoalgHom.toLinearMap = F.toAlgHom.toLinearMap := rfl
      have hslot := LinearMap.congr_fun
        (Comodule.lTensor_comp_tensorCombine (R := R) (C := H₁) (D := H₂) (M := M) (N := N)
          F.toAlgHom)
        (Comodule.coact (R := R) (C := H₁) (M := M) m ⊗ₜ[R]
          Comodule.coact (R := R) (C := H₁) (M := N) n)
      simp only [LinearMap.comp_apply, LinearEquiv.refl_toLinearMap, TensorProduct.map_id,
        LinearMap.id_apply, Comodule.tensorCoact_tmul, Comodule.corestrict_coact_apply,
        Comodule.corestrictCoact_apply, Comodule.tensor_coact, hlin]
      simpa only [LinearMap.comp_apply, LinearMap.lTensor_def, TensorProduct.map_tmul] using
        hslot.symm
    exact h

@[simp]
theorem corestrictEpsilonIso_hom_toLinearMap (F : H₁ →ₐc[R] H₂) :
    ((corestrictEpsilonIso F).hom).toLinearMap = LinearMap.id := rfl

@[simp]
theorem corestrictMuIso_hom_toLinearMap (F : H₁ →ₐc[R] H₂)
    (M N : ComoduleCat.{u, v, u} R H₁) :
    ((corestrictMuIso F M N).hom).toLinearMap = LinearMap.id := rfl

/-- Strong monoidal functor structure on `ComoduleCat.corestrict F.toCoalgHom`. -/
noncomputable instance instMonoidalCorestrict (F : H₁ →ₐc[R] H₂) :
    (corestrict.{u, v, w, u} F.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictEpsilonIso F
      μIso := corestrictMuIso F
      μIso_hom_natural_left := fun f X' ↦ by
        refine Comodule.Hom.ext (fun x ↦ LinearMap.congr_fun ?_ x)
        exact TensorProduct.ext' fun _ _ ↦ rfl
      μIso_hom_natural_right := fun X' f ↦ by
        refine Comodule.Hom.ext (fun x ↦ LinearMap.congr_fun ?_ x)
        exact TensorProduct.ext' fun _ _ ↦ rfl
      associativity := fun X Y Z ↦ by
        refine Comodule.Hom.ext (fun w ↦ LinearMap.congr_fun ?_ w)
        simp only [toLinearMap_comp, whiskerRight_toLinearMap, whiskerLeft_toLinearMap,
          corestrictMuIso_hom_toLinearMap, corestrict_map_toLinearMap, associator_hom_toLinearMap]
        exact TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      left_unitality := fun X ↦ by
        refine Comodule.Hom.ext (fun w ↦ LinearMap.congr_fun ?_ w)
        simp only [toLinearMap_comp, whiskerRight_toLinearMap,
          corestrictEpsilonIso_hom_toLinearMap, corestrictMuIso_hom_toLinearMap,
          corestrict_map_toLinearMap, leftUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl
      right_unitality := fun X ↦ by
        refine Comodule.Hom.ext (fun w ↦ LinearMap.congr_fun ?_ w)
        simp only [toLinearMap_comp, whiskerLeft_toLinearMap,
          corestrictEpsilonIso_hom_toLinearMap, corestrictMuIso_hom_toLinearMap,
          corestrict_map_toLinearMap, rightUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl }

end AmbientMonoidalCorestrict

end TauCeti.ComoduleCat

namespace TauCeti.FGComoduleCat

universe u v w z x

section CorestrictFunctoriality

variable {R : Type u} [CommSemiring R]
variable {C : Type v} {D : Type w} {E : Type z}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- Corestriction along `f : C →ₗc[R] D` commutes strictly with the forgetful functor to
`SemimoduleCat R`. -/
theorem corestrict_comp_forget₂_semimoduleCat (f : C →ₗc[R] D) :
    corestrict.{u, v, w, x} f ⋙ forget₂ (FGComoduleCat.{u, w, x} R D) (SemimoduleCat.{x} R) =
      forget₂ (FGComoduleCat.{u, v, x} R C) (SemimoduleCat.{x} R) := rfl

/-- Corestricting an object `M : FGComoduleCat R C` preserves `Module.Free R`. -/
theorem free_corestrict_obj (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C)
    [Module.Free R M] :
    Module.Free R ((corestrict f).obj M) :=
  ‹Module.Free R M›

/-- Corestricting an object `M : FGComoduleCat R C` preserves `Module.Finite R`. -/
theorem finite_corestrict_obj (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    Module.Finite R ((corestrict f).obj M) :=
  inferInstance

/-- Corestricting an object `M : FGComoduleCat R C` preserves `Module.Projective R`. -/
theorem projective_corestrict_obj (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C)
    [Module.Projective R M] :
    Module.Projective R ((corestrict f).obj M) :=
  ‹Module.Projective R M›

/-- Corestriction preserves `Module.finrank R`. -/
theorem finrank_corestrict_obj (f : C →ₗc[R] D) (M : FGComoduleCat.{u, v, x} R C) :
    Module.finrank R ((corestrict f).obj M) = Module.finrank R M := rfl

/-- Natural isomorphism `corestrict (CoalgHom.id R C) ≅ 𝟭 (FGComoduleCat R C)` whose components
act as the identity on underlying vectors. -/
noncomputable def corestrictIdIso :
    corestrict (CoalgHom.id R C) ≅ 𝟭 (FGComoduleCat.{u, v, x} R C) :=
  NatIso.ofComponents
    (fun M ↦ (ComoduleCat.isFG R C).isoMk (ComoduleCat.corestrictIdIso.app M.obj))
    (fun _ ↦ ObjectProperty.hom_ext _ (Comodule.Hom.ext fun _ ↦ rfl))

/-- The forward component of `corestrictIdIso` acts as the identity on underlying vectors. -/
@[grind =]
theorem corestrictIdIso_hom_app_apply (M : FGComoduleCat.{u, v, x} R C) (m : M) :
    (corestrictIdIso.hom.app M) m = m := rfl

/-- The inverse component of `corestrictIdIso` acts as the identity on underlying vectors. -/
@[grind =]
theorem corestrictIdIso_inv_app_apply (M : FGComoduleCat.{u, v, x} R C) (m : M) :
    (corestrictIdIso.inv.app M) m = m := rfl

/-- Natural isomorphism `corestrict (g.comp f) ≅ corestrict f ⋙ corestrict g` whose components
act as the identity on underlying vectors. -/
noncomputable def corestrictCompIso (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    corestrict (g.comp f) ≅ corestrict.{u, v, w, x} f ⋙ corestrict.{u, w, z, x} g :=
  NatIso.ofComponents
    (fun M ↦ (ComoduleCat.isFG R E).isoMk ((ComoduleCat.corestrictCompIso f g).app M.obj))
    (fun _ ↦ ObjectProperty.hom_ext _ (Comodule.Hom.ext fun _ ↦ rfl))

/-- The forward component of `corestrictCompIso` acts as the identity on underlying vectors. -/
@[grind =]
theorem corestrictCompIso_hom_app_apply (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (M : FGComoduleCat.{u, v, x} R C) (m : M) :
    ((corestrictCompIso f g).hom.app M) m = m := rfl

/-- The inverse component of `corestrictCompIso` acts as the identity on underlying vectors. -/
@[grind =]
theorem corestrictCompIso_inv_app_apply (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (M : FGComoduleCat.{u, v, x} R C) (m : M) :
    ((corestrictCompIso f g).inv.app M) m = m := rfl

end CorestrictFunctoriality

section CorestrictExactness

open CategoryTheory.Limits

variable {R : Type u} [CommRing R]
variable {C : Type v} {D : Type w}
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]

/-- Corestriction on `FGComoduleCat` commutes strictly with `forget₂` to `ModuleCat R`. -/
theorem corestrict_comp_forget₂_moduleCat (f : C →ₗc[R] D) :
    corestrict.{u, v, w, x} f ⋙ forget₂ (FGComoduleCat.{u, w, x} R D) (ModuleCat.{x} R) =
      forget₂ (FGComoduleCat.{u, v, x} R C) (ModuleCat.{x} R) := rfl

/-- `FGComoduleCat.corestrict f` is additive over any commutative ring `R`. -/
instance instAdditiveCorestrict (f : C →ₗc[R] D) :
    (corestrict.{u, v, w, x} f).Additive where
  map_add := rfl

/-- Corestriction on `FGComoduleCat` preserves all finite colimits (including cokernels) without
any flatness or Noetherianity assumption. -/
noncomputable instance instPreservesFiniteColimitsCorestrict (f : C →ₗc[R] D) :
    PreservesFiniteColimits (corestrict.{u, v, w, x} f) := by
  let G := incl (R := R) (C := D)
  have : HasCoequalizers (FGComoduleCat.{u, w, x} R D) :=
    Preadditive.hasCoequalizers_of_hasCokernels
  have : HasFiniteColimits (FGComoduleCat.{u, w, x} R D) :=
    hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts
  have : ReflectsFiniteColimits G :=
    { reflects _ _ _ := reflectsColimitsOfShape_of_reflectsIsomorphisms }
  have : PreservesFiniteColimits (corestrict.{u, v, w, x} f ⋙ G) := inferInstanceAs
    (PreservesFiniteColimits (incl (R := R) (C := C) ⋙ ComoduleCat.corestrict.{u, v, w, x} f))
  exact preservesFiniteColimits_of_reflects_of_preserves (corestrict.{u, v, w, x} f) G

/-- Over flat `R`-coalgebras `C` and `D` with `IsNoetherianRing R`, corestriction on
`FGComoduleCat` preserves all finite limits (including kernels), making `corestrict f` an exact
functor of abelian categories. -/
noncomputable instance instPreservesFiniteLimitsCorestrict [IsNoetherianRing R]
    [Module.Flat R C] [Module.Flat R D] (f : C →ₗc[R] D) :
    PreservesFiniteLimits (corestrict.{u, v, w, x} f) := by
  let G := incl (R := R) (C := D)
  have : PreservesFiniteLimits (corestrict.{u, v, w, x} f ⋙ G) := inferInstanceAs
    (PreservesFiniteLimits (incl (R := R) (C := C) ⋙ ComoduleCat.corestrict.{u, v, w, x} f))
  exact preservesFiniteLimits_of_reflects_of_preserves (corestrict.{u, v, w, x} f) G

end CorestrictExactness

section MonoidalCorestrict

variable {R : Type u} [CommSemiring R]
variable {H₁ : Type v} [Semiring H₁] [Bialgebra R H₁]
variable {H₂ : Type w} [Semiring H₂] [Bialgebra R H₂]

attribute [local instance] Comodule.tensor

/-- Unit comparison isomorphism
`𝟙_ (FGComoduleCat R H₂) ≅ (corestrict F.toCoalgHom).obj (𝟙_ _)` for an `R`-bialgebra
homomorphism `F : H₁ →ₐc[R] H₂`, acting as `LinearEquiv.refl R R`. -/
noncomputable def corestrictEpsilonIso (F : H₁ →ₐc[R] H₂) :
    𝟙_ (FGComoduleCat.{u, w, u} R H₂) ≅
      (corestrict F.toCoalgHom).obj (𝟙_ (FGComoduleCat.{u, v, u} R H₁)) :=
  (ComoduleCat.isFG R H₂).isoMk (ComoduleCat.corestrictEpsilonIso F)

/-- The forward unit comparison of `corestrict` acts as the identity on `R`. -/
@[grind =]
theorem corestrictEpsilonIso_hom_apply (F : H₁ →ₐc[R] H₂) (r : R) :
    (corestrictEpsilonIso F).hom r = r := rfl

/-- The inverse unit comparison of `corestrict` acts as the identity on `R`. -/
@[grind =]
theorem corestrictEpsilonIso_inv_apply (F : H₁ →ₐc[R] H₂) (r : R) :
    (corestrictEpsilonIso F).inv r = r := rfl

/-- Tensorator isomorphism
`(corestrict F.toCoalgHom).obj M ⊗ (corestrict F.toCoalgHom).obj N ≅
(corestrict F.toCoalgHom).obj (M ⊗ N)` for an `R`-bialgebra homomorphism `F : H₁ →ₐc[R] H₂`,
acting as the identity on `M ⊗[R] N`. -/
noncomputable def corestrictMuIso (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) :
    ((corestrict F.toCoalgHom).obj M ⊗ (corestrict F.toCoalgHom).obj N) ≅
      (corestrict F.toCoalgHom).obj (M ⊗ N) :=
  (ComoduleCat.isFG R H₂).isoMk (ComoduleCat.corestrictMuIso F M.obj N.obj)

/-- The forward tensorator isomorphism of `corestrict` preserves pure tensors. -/
@[grind =]
theorem corestrictMuIso_hom_tmul (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) (m : M) (n : N) :
    (corestrictMuIso F M N).hom (m ⊗ₜ[R] n) = m ⊗ₜ[R] n := rfl

/-- The inverse tensorator isomorphism of `corestrict` preserves pure tensors. -/
@[grind =]
theorem corestrictMuIso_inv_tmul (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) (m : M) (n : N) :
    (corestrictMuIso F M N).inv (m ⊗ₜ[R] n) = m ⊗ₜ[R] n := rfl

@[simp]
theorem corestrictMuIso_hom_toLinearMap (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) :
    ((corestrictMuIso F M N).hom).hom.toLinearMap = LinearMap.id := rfl

@[simp]
theorem corestrictEpsilonIso_hom_toLinearMap (F : H₁ →ₐc[R] H₂) :
    ((corestrictEpsilonIso F).hom).hom.toLinearMap = LinearMap.id := rfl

@[simp]
theorem comp_hom_toLinearMap {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    {X Y Z : FGComoduleCat.{u, v, u} R C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom.toLinearMap = g.hom.toLinearMap.comp f.hom.toLinearMap := rfl

@[simp]
theorem id_hom_toLinearMap {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]
    (X : FGComoduleCat.{u, v, u} R C) :
    (𝟙 X : X ⟶ X).hom.toLinearMap = LinearMap.id := rfl

@[simp]
theorem whiskerLeft_hom_toLinearMap {C : Type v} [Semiring C] [Bialgebra R C]
    (X : FGComoduleCat.{u, v, u} R C) {Y Z : FGComoduleCat.{u, v, u} R C} (f : Y ⟶ Z) :
    (X ◁ f).hom.toLinearMap = TensorProduct.map LinearMap.id f.hom.toLinearMap := rfl

@[simp]
theorem whiskerRight_hom_toLinearMap {C : Type v} [Semiring C] [Bialgebra R C]
    {X Y : FGComoduleCat.{u, v, u} R C} (f : X ⟶ Y) (Z : FGComoduleCat.{u, v, u} R C) :
    (f ▷ Z).hom.toLinearMap = TensorProduct.map f.hom.toLinearMap LinearMap.id := rfl

/-- Strong monoidal functor structure on `FGComoduleCat.corestrict F.toCoalgHom` for any
`R`-bialgebra homomorphism `F : H₁ →ₐc[R] H₂`. -/
noncomputable instance instMonoidalCorestrict (F : H₁ →ₐc[R] H₂) :
    (corestrict.{u, v, w, u} F.toCoalgHom).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := corestrictEpsilonIso F
      μIso := corestrictMuIso F
      μIso_hom_natural_left := fun f X' ↦ ObjectProperty.hom_ext _ <|
        Functor.LaxMonoidal.μ_natural_left (ComoduleCat.corestrict F.toCoalgHom) f.hom X'.obj
      μIso_hom_natural_right := fun X' f ↦ ObjectProperty.hom_ext _ <|
        Functor.LaxMonoidal.μ_natural_right (ComoduleCat.corestrict F.toCoalgHom) X'.obj f.hom
      associativity := fun X Y Z ↦ by
        apply ObjectProperty.hom_ext
        apply Comodule.Hom.toLinearMap_injective
        simp only [comp_hom_toLinearMap, whiskerRight_hom_toLinearMap,
          whiskerLeft_hom_toLinearMap, corestrictMuIso_hom_toLinearMap,
          corestrict_map_toLinearMap, associator_hom_toLinearMap]
        exact TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      left_unitality := fun X ↦ by
        apply ObjectProperty.hom_ext
        apply Comodule.Hom.toLinearMap_injective
        simp only [comp_hom_toLinearMap, whiskerRight_hom_toLinearMap,
          corestrictEpsilonIso_hom_toLinearMap, corestrictMuIso_hom_toLinearMap,
          corestrict_map_toLinearMap, leftUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl
      right_unitality := fun X ↦ by
        apply ObjectProperty.hom_ext
        apply Comodule.Hom.toLinearMap_injective
        simp only [comp_hom_toLinearMap, whiskerLeft_hom_toLinearMap,
          corestrictEpsilonIso_hom_toLinearMap, corestrictMuIso_hom_toLinearMap,
          corestrict_map_toLinearMap, rightUnitor_hom_toLinearMap]
        exact TensorProduct.ext' fun _ _ ↦ rfl }

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- `FGComoduleCat.corestrict F.toCoalgHom` bundled as a `LaxMonoidalFunctor`. -/
noncomputable def corestrictMonoidalFunctor (F : H₁ →ₐc[R] H₂) :
    LaxMonoidalFunctor (FGComoduleCat.{u, v, u} R H₁) (FGComoduleCat.{u, w, u} R H₂) :=
  LaxMonoidalFunctor.of (corestrict F.toCoalgHom)

@[simp, grind =]
theorem corestrictMonoidalFunctor_toFunctor (F : H₁ →ₐc[R] H₂) :
    (corestrictMonoidalFunctor F).toFunctor = corestrict F.toCoalgHom := rfl

/-- The unit morphism `ε` of `corestrict F.toCoalgHom` acts as the identity on `R`. -/
@[grind =]
theorem corestrict_ε_apply (F : H₁ →ₐc[R] H₂) (r : R) :
    ε (corestrict.{u, v, w, u} F.toCoalgHom) r = r := rfl

/-- The counit morphism `η` of `corestrict F.toCoalgHom` acts as the identity on `R`. -/
@[grind =]
theorem corestrict_η_apply (F : H₁ →ₐc[R] H₂) (r : R) :
    η (corestrict.{u, v, w, u} F.toCoalgHom) r = r := rfl

/-- The tensorator `μ` of `corestrict F.toCoalgHom` sends `m ⊗ₜ n` to `m ⊗ₜ n`. -/
@[grind =]
theorem corestrict_μ_tmul (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) (m : M) (n : N) :
    μ (corestrict.{u, v, w, u} F.toCoalgHom) M N (m ⊗ₜ[R] n) = m ⊗ₜ[R] n := rfl

/-- The cotensorator `δ` of `corestrict F.toCoalgHom` sends `m ⊗ₜ n` to `m ⊗ₜ n`. -/
@[grind =]
theorem corestrict_δ_tmul (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) (m : M) (n : N) :
    δ (corestrict.{u, v, w, u} F.toCoalgHom) M N (m ⊗ₜ[R] n) = m ⊗ₜ[R] n := rfl

@[simp]
theorem corestrict_ε_toLinearMap (F : H₁ →ₐc[R] H₂) :
    (ε (corestrict.{u, v, w, u} F.toCoalgHom)).hom.toLinearMap = LinearMap.id := rfl

@[simp]
theorem corestrict_η_toLinearMap (F : H₁ →ₐc[R] H₂) :
    (η (corestrict.{u, v, w, u} F.toCoalgHom)).hom.toLinearMap = LinearMap.id := rfl

@[simp]
theorem corestrict_μ_toLinearMap (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) :
    (μ (corestrict.{u, v, w, u} F.toCoalgHom) M N).hom.toLinearMap = LinearMap.id := rfl

@[simp]
theorem corestrict_δ_toLinearMap (F : H₁ →ₐc[R] H₂)
    (M N : FGComoduleCat.{u, v, u} R H₁) :
    (δ (corestrict.{u, v, w, u} F.toCoalgHom) M N).hom.toLinearMap = LinearMap.id := rfl

end MonoidalCorestrict

end TauCeti.FGComoduleCat
