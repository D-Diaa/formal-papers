/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ThickIdeal
public import PaperLib.AlgebraicTopology.Spectra.EilenbergMacLane.SimplicialModule
public import Mathlib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.AlgebraicTopology.Spectra.EilenbergMacLane
public import TauCeti.AlgebraicTopology.Spectra.Free

/-!
# Geometric Morphisms and the Reduced-Free / Dold–Kan Singular-Chain Adjunction

This module formalizes two complementary bridges connecting tensor-triangulated spectra with
simplicial and homological algebra:

1. **Geometric morphisms of tensor-pretriangulated categories (`CategoryTheory.Adjunction`)**:
   following Hovey–Palmieri–Strickland (§3.4), an adjunction `adj : F ⊣ G` between
   tensor-pretriangulated categories with strong monoidal and `ℤ`-shift-commuting left adjoint `F`
   is a *geometric morphism* (`CategoryTheory.Adjunction.IsGeometricMorphism`) when `F` is
   triangulated (`F.IsTriangulated`). It is closed under identities and composition, induces
   exactness of the right adjoint `G` and lax monoidality, induces the continuous Balmer-spectrum
   map `IsGeometricMorphism.balmerComap : C(BalmerSpectrum D, BalmerSpectrum C)` via
   `BalmerSpectrum.comap F`, and admits explicit `[Nontrivial]` positive and negative witnesses on
   `PeriodicVectorCat ℚ` and `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`.
2. **Genuine Salch reduced-free and Dold–Kan singular-chain adjunction (`TauCeti.PointedSSet`,
   `TauCeti.SymmetricSpectrum`)**: packaging `PointedSSet.reducedFreeSimplicialModule` and
   `PointedSSet.simplicialModuleToPointed` into functors `reducedFreeSimplicialObj R` and
   `simplicialModuleToPointedFunctor R`, we construct the genuine adjunction
   `reducedFreeAdjunction R : reducedFreeSimplicialObj R ⊣ simplicialModuleToPointedFunctor R`,
   compose with `CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{0} R)` to obtain the
   singular-chain adjunction
   `reducedFreeChainAdjunction R : reducedFreeChainFunctor R ⊣ doldKanToPointedFunctor R`,
   identify level `0` of `SymmetricSpectrum.eilenbergMacLane R` with
   `(simplicialModuleToPointedFunctor R).obj ((reducedFreeSimplicialObj R).obj (𝟙_ PointedSSet))`,
   and witness that over `R = ℤ` neither adjunction is an equivalence (`2 • [e]` lies outside the
   unit image on `S⁰`).

## Main declarations

* `CategoryTheory.Adjunction.IsGeometricMorphism`, `isGeometricMorphism_iff`,
  `IsGeometricMorphism.id`, `IsGeometricMorphism.comp`,
  `IsGeometricMorphism.rightAdjoint_isTriangulated`,
  `IsGeometricMorphism.rightAdjoint_isTriangulated_of_rightAdjointCommShift`,
  `IsGeometricMorphism.toIsTriangulatedAdjunction`,
  `IsGeometricMorphism.balmerComap`, `IsGeometricMorphism.preimage_balmerSupport`: geometric
  morphisms of tensor-pretriangulated categories and their induced Balmer spectrum maps.
* `CategoryTheory.Adjunction.isGeometricMorphism_id_periodicVectorCat`,
  `CategoryTheory.Adjunction.diagBiprodAdjunction`,
  `CategoryTheory.Adjunction.isGeometricMorphism_diagBiprodAdjunction_rat`,
  `CategoryTheory.Adjunction.balmerComap_diagBiprodAdjunction_fst_eq_snd`,
  `CategoryTheory.Adjunction.constUnitFunctor`,
  `CategoryTheory.Adjunction.not_isTriangulated_constUnitFunctor`,
  `CategoryTheory.Adjunction.sectLFstAdjunction`,
  `CategoryTheory.Adjunction.isTriangulated_sectLFstAdjunction`,
  `CategoryTheory.Adjunction.not_nonempty_monoidal_sectL`: `[Nontrivial]` positive and separation
  witnesses on `PeriodicVectorCat ℚ`.
* `TauCeti.PointedSSet.reducedFreeSimplicialObj`,
  `TauCeti.PointedSSet.simplicialModuleToPointedFunctor`,
  `TauCeti.PointedSSet.reducedFreeIsoSimplicialModuleToPointed`,
  `TauCeti.PointedSSet.reducedFreeAdjunction`: reduced-free / underlying-pointed simplicial module
  adjunction.
* `TauCeti.PointedSSet.reducedFreeChainFunctor`, `TauCeti.PointedSSet.doldKanToPointedFunctor`,
  `TauCeti.PointedSSet.reducedFreeChainAdjunction`: Dold–Kan singular-chain adjunction between
  pointed simplicial sets and nonnegatively graded chain complexes of `R`-modules.
* `TauCeti.SymmetricSpectrum.eilenbergMacLaneLevelZeroIsoSimplicialModuleToPointed`,
  `TauCeti.PointedSSet.not_surjective_reducedFreeAdjunction_unit_tensorUnit`,
  `TauCeti.PointedSSet.not_isIso_reducedFreeAdjunction_unit_tensorUnit`,
  `TauCeti.PointedSSet.not_surjective_reducedFreeChainAdjunction_unit_tensorUnit`,
  `TauCeti.PointedSSet.not_isIso_reducedFreeChainAdjunction_unit_tensorUnit`: Eilenberg–MacLane
  level-`0` comparison and `[Nontrivial]` non-equivalence witnesses over `ℤ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ConcreteCategory MonoidalCategory Limits Opposite Simplicial
  ZeroObject

/-! ### 1. Geometric Morphisms of Tensor-Pretriangulated Categories -/

namespace CategoryTheory.Adjunction

section GeometricMorphism

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- An adjunction `adj : F ⊣ G` between tensor-pretriangulated categories whose left adjoint `F`
is strong monoidal and commutes with `ℤ`-shifts is a *geometric morphism* (Hovey–Palmieri–Strickland
§3.4) if `F` preserves distinguished triangles. -/
class IsGeometricMorphism
    {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
    [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
    [IsTensorPretriangulated C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
    [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorRight X).CommShift ℤ]
    [IsTensorPretriangulated D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [Functor.Monoidal F] [Functor.CommShift F ℤ] : Prop
    extends F.IsTriangulated

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated D]
  {E : Type u₃} [Category.{v₃} E] [HasZeroObject E] [Preadditive E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [MonoidalCategory E]
  [∀ X : E, (tensorLeft X).CommShift ℤ] [∀ X : E, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated E]

/-- Characterization of `adj.IsGeometricMorphism` as `F.IsTriangulated` when `[Functor.Monoidal F]`
and `[Functor.CommShift F ℤ]` are already given. -/
@[simp, grind =]
lemma isGeometricMorphism_iff {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] :
    adj.IsGeometricMorphism ↔ F.IsTriangulated :=
  ⟨fun h ↦ h.toIsTriangulated, fun h ↦ { toIsTriangulated := h }⟩

namespace IsGeometricMorphism

/-- The identity adjunction on any tensor-pretriangulated category is a geometric morphism. -/
instance id : (Adjunction.id (C := C)).IsGeometricMorphism where

/-- Geometric morphisms are closed under composition of adjunctions. -/
instance comp {F₁ : C ⥤ D} {G₁ : D ⥤ C} (adj₁ : F₁ ⊣ G₁)
    [Functor.Monoidal F₁] [Functor.CommShift F₁ ℤ] [adj₁.IsGeometricMorphism]
    {F₂ : D ⥤ E} {G₂ : E ⥤ D} (adj₂ : F₂ ⊣ G₂)
    [Functor.Monoidal F₂] [Functor.CommShift F₂ ℤ] [adj₂.IsGeometricMorphism] :
    (adj₁.comp adj₂).IsGeometricMorphism where

/-- The right adjoint of a geometric morphism preserves distinguished triangles with respect to any
compatible `ℤ`-shift structure. -/
theorem rightAdjoint_isTriangulated {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism]
    [Functor.CommShift G ℤ] [Adjunction.CommShift adj ℤ] :
    G.IsTriangulated :=
  adj.isTriangulated_rightAdjoint

/-- Equipped with its canonical induced `ℤ`-shift compatibility `adj.rightAdjointCommShift ℤ`, the
right adjoint of a geometric morphism is triangulated. -/
theorem rightAdjoint_isTriangulated_of_rightAdjointCommShift {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism] :
    let := adj.rightAdjointCommShift ℤ
    G.IsTriangulated := by
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  exact adj.isTriangulated_rightAdjoint

/-- With a compatible `ℤ`-shift structure on the right adjoint, a geometric morphism yields a
triangulated adjunction `adj.IsTriangulated`. -/
theorem toIsTriangulatedAdjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism]
    [Functor.CommShift G ℤ] [Adjunction.CommShift adj ℤ] :
    adj.IsTriangulated :=
  Adjunction.IsTriangulated.mk' adj

/-- The continuous map `Spc(D) → Spc(C)` on Balmer spectra induced contravariantly by a geometric
morphism `adj : F ⊣ G`. -/
def balmerComap {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism] :
    C(BalmerSpectrum D, BalmerSpectrum C) :=
  BalmerSpectrum.comap F

/-- Definitional unfolding of `IsGeometricMorphism.balmerComap`. -/
lemma balmerComap_def {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism] :
    balmerComap adj = BalmerSpectrum.comap F :=
  rfl

/-- Evaluating `balmerComap adj` on a prime ideal `Q` takes its inverse image along `F`. -/
@[simp, grind =]
lemma balmerComap_apply {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism] (Q : BalmerSpectrum D) :
    (balmerComap adj Q).carrier = Q.carrier.inverseImage F :=
  rfl

/-- Pointwise membership in `(balmerComap adj Q).carrier` is membership of `F.obj X` in `Q`. -/
@[simp, grind =]
lemma balmerComap_carrier_apply {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism]
    (Q : BalmerSpectrum D) (X : C) :
    (balmerComap adj Q).carrier X ↔ Q.carrier (F.obj X) :=
  Iff.rfl

/-- Preimages of Balmer supports under `balmerComap adj` satisfy
`balmerComap adj ⁻¹' balmerSupport X = balmerSupport (F.obj X)`. -/
@[simp, grind =]
theorem preimage_balmerSupport {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism] (X : C) :
    balmerComap adj ⁻¹' balmerSupport X = balmerSupport (F.obj X) :=
  rfl

/-- Preimages of basic Balmer opens under `balmerComap adj` satisfy
`balmerComap adj ⁻¹' balmerOpen X = balmerOpen (F.obj X)`. -/
@[simp, grind =]
theorem preimage_balmerOpen {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [Functor.Monoidal F] [Functor.CommShift F ℤ] [adj.IsGeometricMorphism] (X : C) :
    balmerComap adj ⁻¹' balmerOpen X = balmerOpen (F.obj X) :=
  rfl

/-- `balmerComap` sends the identity geometric morphism to `ContinuousMap.id`. -/
@[simp, grind =]
theorem balmerComap_id :
    balmerComap (Adjunction.id (C := C)) = ContinuousMap.id (BalmerSpectrum C) := by
  ext P X
  rfl

/-- `balmerComap` reverses composition of geometric morphisms. -/
@[simp, grind =]
theorem balmerComap_comp {F₁ : C ⥤ D} {G₁ : D ⥤ C} (adj₁ : F₁ ⊣ G₁)
    [Functor.Monoidal F₁] [Functor.CommShift F₁ ℤ] [adj₁.IsGeometricMorphism]
    {F₂ : D ⥤ E} {G₂ : E ⥤ D} (adj₂ : F₂ ⊣ G₂)
    [Functor.Monoidal F₂] [Functor.CommShift F₂ ℤ] [adj₂.IsGeometricMorphism] :
    balmerComap (adj₁.comp adj₂) = (balmerComap adj₁).comp (balmerComap adj₂) := by
  ext R X
  rfl

end IsGeometricMorphism

end GeometricMorphism

section PeriodicWitnesses

open TauCeti

/-- The binary biproduct functor `A × A ⥤ A` on a category with zero morphisms and binary
biproducts. -/
noncomputable def biprodFunctor (A : Type*) [Category* A] [HasZeroMorphisms A]
    [HasBinaryBiproducts A] : A × A ⥤ A where
  obj X := X.1 ⊞ X.2
  map f := biprod.map f.1 f.2
  map_id _ := by apply biprod.hom_ext <;> simp
  map_comp _ _ := by apply biprod.hom_ext <;> simp

/-- Positive witness: the identity adjunction on the nontrivial tensor-triangulated category
`PeriodicVectorCat ℚ` is a geometric morphism. -/
theorem isGeometricMorphism_id_periodicVectorCat :
    (Adjunction.id (C := PeriodicVectorCat ℚ)).IsGeometricMorphism :=
  inferInstance

/-- Diagonal-biproduct adjunction `((𝟭 C).prod' (𝟭 C)) ⊣ biprodFunctor C` on
`PeriodicVectorCat K`. -/
noncomputable def diagBiprodAdjunction (K : Type) [Field K] :
    (𝟭 (PeriodicVectorCat K)).prod' (𝟭 (PeriodicVectorCat K)) ⊣
      biprodFunctor (PeriodicVectorCat K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := biprod.lift f.1 f.2
          invFun g := (g ≫ biprod.fst, g ≫ biprod.snd)
          left_inv _ := Prod.hom_ext (biprod.lift_fst _ _) (biprod.lift_snd _ _)
          right_inv g := by
            apply biprod.hom_ext
            · exact biprod.lift_fst (g ≫ biprod.fst) (g ≫ biprod.snd)
            · exact biprod.lift_snd (g ≫ biprod.fst) (g ≫ biprod.snd) }
      homEquiv_naturality_left_symm _ _ :=
        Prod.hom_ext (Category.assoc _ _ _) (Category.assoc _ _ _)
      homEquiv_naturality_right f g := by
        apply biprod.hom_ext
        · change biprod.lift (f.1 ≫ g.1) (f.2 ≫ g.2) ≫ biprod.fst =
            biprod.lift f.1 f.2 ≫ biprod.map g.1 g.2 ≫ biprod.fst
          simp
        · change biprod.lift (f.1 ≫ g.1) (f.2 ≫ g.2) ≫ biprod.snd =
            biprod.lift f.1 f.2 ≫ biprod.map g.1 g.2 ≫ biprod.snd
          simp }

/-- Non-identity positive witness: `diagBiprodAdjunction ℚ` is a geometric morphism from
`PeriodicVectorCat ℚ` to `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`. -/
theorem isGeometricMorphism_diagBiprodAdjunction_rat :
    (diagBiprodAdjunction ℚ).IsGeometricMorphism :=
  (isGeometricMorphism_iff (diagBiprodAdjunction ℚ)).2 inferInstance

/-- The induced map `balmerComap (diagBiprodAdjunction ℚ)` collapses the two distinct primes
`fstZeroPrime ℚ` and `sndZeroPrime ℚ` of `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ` onto the
unique prime of `PeriodicVectorCat ℚ`. -/
theorem balmerComap_diagBiprodAdjunction_fst_eq_snd :
    let := isGeometricMorphism_diagBiprodAdjunction_rat
    IsGeometricMorphism.balmerComap (diagBiprodAdjunction ℚ) (PeriodicVectorCat.fstZeroPrime ℚ) =
      IsGeometricMorphism.balmerComap (diagBiprodAdjunction ℚ)
        (PeriodicVectorCat.sndZeroPrime ℚ) := by
  let := isGeometricMorphism_diagBiprodAdjunction_rat
  exact (PeriodicVectorCat.uniqueBalmerSpectrum ℚ).uniq _ |>.trans
    ((PeriodicVectorCat.uniqueBalmerSpectrum ℚ).uniq _).symm

/-- Constant functor on `PeriodicVectorCat K` with value `𝟙_ (PeriodicVectorCat K)`. -/
noncomputable def constUnitFunctor (K : Type) [Field K] :
    PeriodicVectorCat K ⥤ PeriodicVectorCat K :=
  (Functor.const (PeriodicVectorCat K)).obj (𝟙_ (PeriodicVectorCat K))

/-- `constUnitFunctor K` is strong monoidal. -/
noncomputable instance instMonoidalConstUnitFunctor (K : Type) [Field K] :
    (constUnitFunctor K).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := λ_ (𝟙_ (PeriodicVectorCat K))
      μIso_hom_natural_left _ _ := by simp [constUnitFunctor]
      μIso_hom_natural_right _ _ := by simp [constUnitFunctor]
      associativity _ _ _ := by
        dsimp [constUnitFunctor]
        rw [Category.comp_id, MonoidalCategory.unitors_equal, ← MonoidalCategory.triangle_assoc]
        congr 3
        exact MonoidalCategory.unitors_equal
      left_unitality _ := by simp [constUnitFunctor]
      right_unitality _ := by
        dsimp [constUnitFunctor]
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
          MonoidalCategory.unitors_equal] }

/-- `constUnitFunctor K` commutes with the trivial `ℤ`-shift on `PeriodicVectorCat K`. -/
noncomputable instance instCommShiftConstUnitFunctor (K : Type) [Field K] :
    (constUnitFunctor K).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by ext X; rw [Functor.CommShift.isoZero_hom_app]; simp [constUnitFunctor]
  commShiftIso_add _ _ := by ext X; rw [Functor.CommShift.isoAdd_hom_app]; simp [constUnitFunctor]

/-- Separation witness (`[F.Monoidal]` and `[F.CommShift ℤ]` do not imply `F.IsTriangulated`):
`constUnitFunctor ℚ` on `PeriodicVectorCat ℚ` is strong monoidal and commutes with `ℤ`-shifts,
yet fails `Functor.IsTriangulated` because it sends `0` to the nonzero unit `𝟙_`. -/
theorem not_isTriangulated_constUnitFunctor : ¬ (constUnitFunctor ℚ).IsTriangulated := by
  intro htri
  have hz : IsZero ((constUnitFunctor ℚ).obj 0) :=
    (constUnitFunctor ℚ).map_isZero (Limits.isZero_zero _)
  exact PeriodicVectorCat.not_isZero_unit ℚ hz

/-- Left zero-section / first-projection adjunction on `PeriodicVectorCat K`. -/
noncomputable def sectLFstAdjunction (K : Type) [Field K] :
    CategoryTheory.Prod.sectL (PeriodicVectorCat K) (0 : PeriodicVectorCat K) ⊣
      CategoryTheory.Prod.fst (PeriodicVectorCat K) (PeriodicVectorCat K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := f.1
          invFun g := (g, (Limits.isZero_zero _).to_ _)
          left_inv _ := Prod.hom_ext rfl ((Limits.isZero_zero _).eq_of_src _ _)
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ :=
        Prod.hom_ext rfl ((Limits.isZero_zero _).eq_of_src _ _)
      homEquiv_naturality_right _ _ := rfl }

/-- `sectLFstAdjunction ℚ` is a triangulated adjunction between tensor-triangulated categories. -/
theorem isTriangulated_sectLFstAdjunction :
    (sectLFstAdjunction ℚ).IsTriangulated := by
  have : (sectLFstAdjunction ℚ).CommShift ℤ := by
    refine Adjunction.CommShift.mk' _ _ ⟨fun a ↦ ?_⟩
    ext X
    change (𝟙 _ : X⟦a⟧ ⟶ X⟦a⟧) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  exact Adjunction.IsTriangulated.mk' (sectLFstAdjunction ℚ)

/-- Separation witness (`Adjunction.IsTriangulated` does not imply `IsGeometricMorphism`):
the left adjoint `Prod.sectL (PeriodicVectorCat ℚ) 0` of `sectLFstAdjunction ℚ` admits no
strong monoidal structure because `(𝟙_, 0)` cannot be isomorphic to `(𝟙_, 𝟙_)`. -/
theorem not_nonempty_monoidal_sectL :
    ¬ Nonempty (Functor.Monoidal
      (CategoryTheory.Prod.sectL (PeriodicVectorCat ℚ) (0 : PeriodicVectorCat ℚ))) := by
  rintro ⟨hm⟩
  let e : 𝟙_ (PeriodicVectorCat ℚ × PeriodicVectorCat ℚ) ≅ (𝟙_ (PeriodicVectorCat ℚ), 0) :=
    Functor.Monoidal.εIso (CategoryTheory.Prod.sectL (PeriodicVectorCat ℚ) 0)
  have h2 : IsZero (𝟙_ (PeriodicVectorCat ℚ)) :=
    (Limits.isZero_zero (PeriodicVectorCat ℚ)).of_iso ((CategoryTheory.Prod.snd _ _).mapIso e)
  exact PeriodicVectorCat.not_isZero_unit ℚ h2

end PeriodicWitnesses

end CategoryTheory.Adjunction

/-! ### 2. Reduced-Free / Dold–Kan Singular-Chain Adjunction and Eilenberg–MacLane Comparison -/

namespace TauCeti.PointedSSet

section SimplicialAdjunction

variable (R : Type) [Ring R]

/-- The reduced-free simplicial `R`-module functor `X ↦ R~[X]` from pointed simplicial sets to
simplicial `R`-modules, acting on objects via `reducedFreeSimplicialModule R X` and on morphisms
degreewise via `ReducedFreeModule.map`. -/
@[implicit_reducible]
noncomputable def reducedFreeSimplicialObj :
    PointedSSet.{0} ⥤ SimplicialObject (ModuleCat.{0} R) where
  obj X := reducedFreeSimplicialModule R X
  map {X Y} f :=
    { app n := ModuleCat.ofHom
        (ReducedFreeModule.map R (f.right.app n ·) (PointedSSet.app_point f n))
      naturality n m g := ModuleCat.hom_ext <| ReducedFreeModule.linearMap_ext fun x ↦ by
        have hL : (((reducedFreeSimplicialModule R X).map g ≫ ModuleCat.ofHom
            (ReducedFreeModule.map R (f.right.app m ·) (PointedSSet.app_point f m))).hom)
              (ReducedFreeModule.mk R x) =
            ReducedFreeModule.mk R (f.right.app m (X.right.map g x)) := by
          rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            reducedFreeSimplicialModule_map_apply, ReducedFreeModule.map_mk,
            ReducedFreeModule.map_mk]
        have hR : ((ModuleCat.ofHom
            (ReducedFreeModule.map R (f.right.app n ·) (PointedSSet.app_point f n)) ≫
            (reducedFreeSimplicialModule R Y).map g).hom) (ReducedFreeModule.mk R x) =
            ReducedFreeModule.mk R (Y.right.map g (f.right.app n x)) := by
          rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            ReducedFreeModule.map_mk, reducedFreeSimplicialModule_map_apply,
            ReducedFreeModule.map_mk]
        exact hL.trans ((congrArg (ReducedFreeModule.mk R)
          (NatTrans.naturality_apply f.right g x)).trans hR.symm) }
  map_id _ := NatTrans.ext <| funext fun _ ↦
    ModuleCat.hom_ext <| ReducedFreeModule.linearMap_ext fun x ↦ by
      change (ReducedFreeModule.map R _ _ (ReducedFreeModule.mk R x)) =
        ReducedFreeModule.mk R x
      rw [ReducedFreeModule.map_mk]
      rfl
  map_comp {X Y Z} f g := NatTrans.ext <| funext fun n ↦
    ModuleCat.hom_ext <| ReducedFreeModule.linearMap_ext fun x ↦ by
      have hL : ((ModuleCat.ofHom (ReducedFreeModule.map R ((f ≫ g).right.app n ·)
          (PointedSSet.app_point (f ≫ g) n))).hom) (ReducedFreeModule.mk R x) =
          ReducedFreeModule.mk R (g.right.app n (f.right.app n x)) := by
        rw [ModuleCat.hom_ofHom, ReducedFreeModule.map_mk]
        rfl
      have hR : ((ModuleCat.ofHom (ReducedFreeModule.map R (f.right.app n ·)
            (PointedSSet.app_point f n)) ≫
          ModuleCat.ofHom (ReducedFreeModule.map R (g.right.app n ·)
            (PointedSSet.app_point g n))).hom) (ReducedFreeModule.mk R x) =
          ReducedFreeModule.mk R (g.right.app n (f.right.app n x)) := by
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
          ReducedFreeModule.map_mk, ReducedFreeModule.map_mk]
      exact hL.trans hR.symm

/-- Object-level formula for `reducedFreeSimplicialObj R`. -/
@[simp]
lemma reducedFreeSimplicialObj_obj (X : PointedSSet.{0}) :
    (reducedFreeSimplicialObj R).obj X = reducedFreeSimplicialModule R X :=
  rfl

/-- Evaluation of `(reducedFreeSimplicialObj R).map f` in simplicial degree `n`. -/
lemma reducedFreeSimplicialObj_map_app_apply {X Y : PointedSSet.{0}} (f : X ⟶ Y)
    (n : SimplexCategoryᵒᵖ) (v : ReducedFreeModule R (X.point n)) :
    (((reducedFreeSimplicialObj R).map f).app n).hom v =
      ReducedFreeModule.map R (f.right.app n ·) (PointedSSet.app_point f n) v :=
  rfl

/-- The underlying pointed simplicial set functor `SimplicialObject (ModuleCat.{0} R) ⥤
PointedSSet`, sending a simplicial `R`-module `G` to `simplicialModuleToPointed G` (pointed at
`0`). -/
@[implicit_reducible]
def simplicialModuleToPointedFunctor :
    SimplicialObject (ModuleCat.{0} R) ⥤ PointedSSet.{0} where
  obj G := simplicialModuleToPointed G
  map {G H} f := Under.homMk (Functor.whiskerRight f (forget (ModuleCat.{0} R))) (by
    ext n _
    change (f.app n).hom (0 : G.obj n) = (0 : H.obj n)
    exact map_zero (f.app n).hom)
  map_id _ := by ext n v; rfl
  map_comp _ _ := by ext n v; rfl

/-- Object-level formula for `simplicialModuleToPointedFunctor R`. -/
@[simp]
lemma simplicialModuleToPointedFunctor_obj (G : SimplicialObject (ModuleCat.{0} R)) :
    (simplicialModuleToPointedFunctor R).obj G = simplicialModuleToPointed G :=
  rfl

/-- Morphism evaluation of `(simplicialModuleToPointedFunctor R).map f` in degree `n`. -/
lemma simplicialModuleToPointedFunctor_map_right_app
    {G H : SimplicialObject (ModuleCat.{0} R)} (f : G ⟶ H)
    (n : SimplexCategoryᵒᵖ) (v : G.obj n) :
    ((simplicialModuleToPointedFunctor R).map f).right.app n v = (f.app n).hom v :=
  rfl

/-- Natural isomorphism identifying `(PointedSSet.reducedFree R).obj X` with the underlying pointed
simplicial set of `reducedFreeSimplicialObj R`. -/
noncomputable def reducedFreeIsoSimplicialModuleToPointed :
    reducedFree.{0} R ≅ reducedFreeSimplicialObj R ⋙ simplicialModuleToPointedFunctor R :=
  NatIso.ofComponents
    (fun X ↦ Under.isoMk
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext v; rfl))
      (by ext n _; rfl))
    (fun _ ↦ by ext n v; rfl)

/-- Forward component formula for `reducedFreeIsoSimplicialModuleToPointed R`. -/
lemma reducedFreeIsoSimplicialModuleToPointed_hom_app_right_app
    (X : PointedSSet.{0}) (n : SimplexCategoryᵒᵖ) (v : ((reducedFree R).obj X).right.obj n) :
    ((reducedFreeIsoSimplicialModuleToPointed R).hom.app X).right.app n v = v :=
  rfl

/-- Inverse component formula for `reducedFreeIsoSimplicialModuleToPointed R`. -/
lemma reducedFreeIsoSimplicialModuleToPointed_inv_app_right_app
    (X : PointedSSet.{0}) (n : SimplexCategoryᵒᵖ)
    (v : ((simplicialModuleToPointedFunctor R).obj
      ((reducedFreeSimplicialObj R).obj X)).right.obj n) :
    ((reducedFreeIsoSimplicialModuleToPointed R).inv.app X).right.app n v = v :=
  rfl

/-- **Reduced-free / underlying-pointed simplicial module adjunction**: for every ring `R`,
`reducedFreeSimplicialObj R` is left adjoint to `simplicialModuleToPointedFunctor R`. -/
noncomputable def reducedFreeAdjunction :
    reducedFreeSimplicialObj R ⊣ simplicialModuleToPointedFunctor R :=
  Adjunction.mkOfHomEquiv
    { homEquiv X G :=
        { toFun φ := Under.homMk
            { app n := ↾fun x : X.right.obj n ↦ (φ.app n).hom (ReducedFreeModule.mk R x)
              naturality n m g := ConcreteCategory.hom_ext _ _ fun x ↦ by
                have hnat := congrArg (fun k ↦ k.hom (ReducedFreeModule.mk R x))
                  (φ.naturality g)
                change (φ.app m).hom (ReducedFreeModule.mk R (X.right.map g x)) =
                  (G.map g).hom ((φ.app n).hom (ReducedFreeModule.mk R x))
                have hL : (φ.app m).hom (((reducedFreeSimplicialModule R X).map g).hom
                    (ReducedFreeModule.mk R x)) =
                    (φ.app m).hom (ReducedFreeModule.mk R (X.right.map g x)) := by
                  rw [reducedFreeSimplicialModule_map_apply, ReducedFreeModule.map_mk]
                exact hL.symm.trans hnat }
            (by
              ext n a
              have hpt : X.hom.app n a = X.point n := X.hom_app n a
              change (φ.app n).hom (ReducedFreeModule.mk R (X.hom.app n a)) = (0 : G.obj n)
              rw [hpt, ReducedFreeModule.mk_self, map_zero])
          invFun ψ :=
            { app n := ModuleCat.ofHom
                (ReducedFreeModule.lift (M := G.obj n) R
                  (fun x : X.right.obj n ↦ (ψ.right.app n x : G.obj n))
                  ((PointedSSet.app_point ψ n).trans (simplicialModuleToPointed_point G n)))
              naturality n m g := ModuleCat.hom_ext <| ReducedFreeModule.linearMap_ext fun x ↦ by
                let fm : X.right.obj m → G.obj m := fun y ↦ ψ.right.app m y
                let fn : X.right.obj n → G.obj n := fun y ↦ ψ.right.app n y
                have hfm : fm (X.point m) = 0 :=
                  (PointedSSet.app_point ψ m).trans (simplicialModuleToPointed_point G m)
                have hfn : fn (X.point n) = 0 :=
                  (PointedSSet.app_point ψ n).trans (simplicialModuleToPointed_point G n)
                have hL : (((reducedFreeSimplicialModule R X).map g ≫
                    ModuleCat.ofHom (ReducedFreeModule.lift (M := G.obj m) R fm hfm)).hom)
                      (ReducedFreeModule.mk R x) = fm (X.right.map g x) := by
                  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
                    reducedFreeSimplicialModule_map_apply, ReducedFreeModule.map_mk,
                    ReducedFreeModule.lift_mk]
                have hR : ((ModuleCat.ofHom (ReducedFreeModule.lift (M := G.obj n) R fn hfn) ≫
                    G.map g).hom) (ReducedFreeModule.mk R x) = (G.map g).hom (fn x) := by
                  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
                    ReducedFreeModule.lift_mk]
                exact hL.trans ((NatTrans.naturality_apply ψ.right g x).trans hR.symm) }
          left_inv _ := NatTrans.ext <| funext fun _ ↦
            ModuleCat.hom_ext <| ReducedFreeModule.linearMap_ext fun _ ↦ by simp
          right_inv ψ := by
            ext n x
            exact ReducedFreeModule.lift_mk (M := G.obj n) R
              (fun y : X.right.obj n ↦ (ψ.right.app n y : G.obj n))
              ((PointedSSet.app_point ψ n).trans (simplicialModuleToPointed_point G n)) x }
      homEquiv_naturality_left_symm {X' X Y} f ψ := NatTrans.ext <| funext fun n ↦
        ModuleCat.hom_ext <| ReducedFreeModule.linearMap_ext fun x ↦ by
          let fcomp : X'.right.obj n → Y.obj n := fun y ↦ (f ≫ ψ).right.app n y
          let fψ : X.right.obj n → Y.obj n := fun y ↦ ψ.right.app n y
          have hfc : fcomp (X'.point n) = 0 :=
            (PointedSSet.app_point (f ≫ ψ) n).trans (simplicialModuleToPointed_point Y n)
          have hfψ : fψ (X.point n) = 0 :=
            (PointedSSet.app_point ψ n).trans (simplicialModuleToPointed_point Y n)
          have hL : (ModuleCat.ofHom (ReducedFreeModule.lift (M := Y.obj n) R fcomp hfc)).hom
              (ReducedFreeModule.mk R x) = fψ (f.right.app n x) := by
            rw [ModuleCat.hom_ofHom, ReducedFreeModule.lift_mk]
            rfl
          have hR : (((reducedFreeSimplicialObj R).map f).app n ≫
              ModuleCat.ofHom (ReducedFreeModule.lift (M := Y.obj n) R fψ hfψ)).hom
                (ReducedFreeModule.mk R x) = fψ (f.right.app n x) := by
            rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
              reducedFreeSimplicialObj_map_app_apply, ReducedFreeModule.map_mk,
              ReducedFreeModule.lift_mk]
          exact hL.trans hR.symm
      homEquiv_naturality_right _ _ :=
        CommaMorphism.ext (Subsingleton.elim _ _) <|
          NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

/-- The unit of `reducedFreeAdjunction R` at `X` sends every `n`-simplex `x` to its reduced-free
generator `ReducedFreeModule.mk R x`. -/
lemma reducedFreeAdjunction_unit_app_right_app (X : PointedSSet.{0})
    (n : SimplexCategoryᵒᵖ) (x : X.right.obj n) :
    ((reducedFreeAdjunction R).unit.app X).right.app n x = ReducedFreeModule.mk R x :=
  rfl

/-- The counit of `reducedFreeAdjunction R` at `G` evaluates in degree `n` by lifting `id`. -/
lemma reducedFreeAdjunction_counit_app_app_mk (G : SimplicialObject (ModuleCat.{0} R))
    (n : SimplexCategoryᵒᵖ) (x : G.obj n) :
    (((reducedFreeAdjunction R).counit.app G).app n).hom (ReducedFreeModule.mk R x) = x := by
  exact congrArg
    (fun k : _ ⟶ (simplicialModuleToPointedFunctor R).obj G ↦ k.right.app n x)
    ((reducedFreeAdjunction R).right_triangle_components G)

/-- Forward `homEquiv` formula for `reducedFreeAdjunction R`. -/
lemma reducedFreeAdjunction_homEquiv_apply {X : PointedSSet.{0}}
    {G : SimplicialObject (ModuleCat.{0} R)}
    (φ : (reducedFreeSimplicialObj R).obj X ⟶ G) (n : SimplexCategoryᵒᵖ) (x : X.right.obj n) :
    ((reducedFreeAdjunction R).homEquiv X G φ).right.app n x =
      (φ.app n).hom (ReducedFreeModule.mk R x) := by
  rw [Adjunction.homEquiv_unit]
  change ((simplicialModuleToPointedFunctor R).map φ).right.app n
      (((reducedFreeAdjunction R).unit.app X).right.app n x) =
    (φ.app n).hom (ReducedFreeModule.mk R x)
  rw [reducedFreeAdjunction_unit_app_right_app, simplicialModuleToPointedFunctor_map_right_app]

/-- Inverse `homEquiv` formula for `reducedFreeAdjunction R` in degree `n`. -/
lemma reducedFreeAdjunction_homEquiv_symm_apply_app_apply {X : PointedSSet.{0}}
    {G : SimplicialObject (ModuleCat.{0} R)}
    (ψ : X ⟶ (simplicialModuleToPointedFunctor R).obj G)
    (n : SimplexCategoryᵒᵖ) (x : X.right.obj n) :
    ((((reducedFreeAdjunction R).homEquiv X G).symm ψ).app n).hom (ReducedFreeModule.mk R x) =
      ψ.right.app n x := by
  rw [Adjunction.homEquiv_counit]
  change (((reducedFreeAdjunction R).counit.app G).app n).hom
      ((((reducedFreeSimplicialObj R).map ψ).app n).hom (ReducedFreeModule.mk R x)) =
    ψ.right.app n x
  rw [reducedFreeSimplicialObj_map_app_apply, ReducedFreeModule.map_mk,
    reducedFreeAdjunction_counit_app_app_mk]

/-- The canonical isomorphism `reducedFreeIsoSimplicialModuleToPointed R` identifies
`toReducedFree R` with the unit of `reducedFreeAdjunction R`. -/
theorem toReducedFree_comp_reducedFreeIsoSimplicialModuleToPointed (X : PointedSSet.{0}) :
    (toReducedFree R).app X ≫ (reducedFreeIsoSimplicialModuleToPointed R).hom.app X =
      (reducedFreeAdjunction R).unit.app X := by
  ext n x
  change ((reducedFreeIsoSimplicialModuleToPointed R).hom.app X).right.app n
      (((toReducedFree R).app X).right.app n x) =
    ((reducedFreeAdjunction R).unit.app X).right.app n x
  rw [toReducedFree_app, reducedFreeι_right_app,
    reducedFreeIsoSimplicialModuleToPointed_hom_app_right_app,
    reducedFreeAdjunction_unit_app_right_app]

end SimplicialAdjunction

section DoldKanAdjunction

variable (R : Type) [Ring R]

/-- The reduced singular chain complex functor `PointedSSet ⥤ ChainComplex (ModuleCat.{0} R) ℕ`,
obtained by composing `reducedFreeSimplicialObj R` with the normalized Moore complex functor
`CategoryTheory.Abelian.DoldKan.N`. -/
noncomputable def reducedFreeChainFunctor :
    PointedSSet.{0} ⥤ ChainComplex (ModuleCat.{0} R) ℕ :=
  reducedFreeSimplicialObj R ⋙ Abelian.DoldKan.N

/-- Definitional unfolding of `reducedFreeChainFunctor R`. -/
lemma reducedFreeChainFunctor_def :
    reducedFreeChainFunctor R = reducedFreeSimplicialObj R ⋙ Abelian.DoldKan.N :=
  rfl

/-- The Eilenberg–MacLane realization functor `ChainComplex (ModuleCat.{0} R) ℕ ⥤ PointedSSet`,
obtained by composing the Dold–Kan inverse `CategoryTheory.Abelian.DoldKan.Γ` with
`simplicialModuleToPointedFunctor R`. -/
noncomputable def doldKanToPointedFunctor :
    ChainComplex (ModuleCat.{0} R) ℕ ⥤ PointedSSet.{0} :=
  Abelian.DoldKan.Γ ⋙ simplicialModuleToPointedFunctor R

/-- Definitional unfolding of `doldKanToPointedFunctor R`. -/
lemma doldKanToPointedFunctor_def :
    doldKanToPointedFunctor R = Abelian.DoldKan.Γ ⋙ simplicialModuleToPointedFunctor R :=
  rfl

/-- **Salch's reduced-free / Dold–Kan singular-chain adjunction**: for any ring `R`,
`reducedFreeChainFunctor R ⊣ doldKanToPointedFunctor R` formed by composing
`reducedFreeAdjunction R` with Mathlib's Dold–Kan equivalence on `ModuleCat.{0} R`. -/
noncomputable def reducedFreeChainAdjunction :
    reducedFreeChainFunctor R ⊣ doldKanToPointedFunctor R :=
  (reducedFreeAdjunction R).comp (Abelian.DoldKan.equivalence (A := ModuleCat.{0} R)).toAdjunction

/-- Definitional unfolding of `reducedFreeChainAdjunction R`. -/
lemma reducedFreeChainAdjunction_def :
    reducedFreeChainAdjunction R =
      (reducedFreeAdjunction R).comp
        (Abelian.DoldKan.equivalence (A := ModuleCat.{0} R)).toAdjunction :=
  rfl

/-- Component formula for the unit of `reducedFreeChainAdjunction R` at `X`. -/
@[simp]
lemma reducedFreeChainAdjunction_unit_app (X : PointedSSet.{0}) :
    (reducedFreeChainAdjunction R).unit.app X =
      (reducedFreeAdjunction R).unit.app X ≫
        (simplicialModuleToPointedFunctor R).map
          ((Abelian.DoldKan.equivalence (A := ModuleCat.{0} R)).unit.app
            ((reducedFreeSimplicialObj R).obj X)) :=
  Adjunction.comp_unit_app _ _ X

/-- Component formula for the counit of `reducedFreeChainAdjunction R` at `K`. -/
@[simp]
lemma reducedFreeChainAdjunction_counit_app (K : ChainComplex (ModuleCat.{0} R) ℕ) :
    (reducedFreeChainAdjunction R).counit.app K =
      Abelian.DoldKan.N.map ((reducedFreeAdjunction R).counit.app (Abelian.DoldKan.Γ.obj K)) ≫
        (Abelian.DoldKan.equivalence (A := ModuleCat.{0} R)).counit.app K :=
  Adjunction.comp_counit_app _ _ K

/-- `[Nontrivial]` non-equivalence witness for `reducedFreeAdjunction ℤ`: in simplicial degree `0`
on the sphere `S⁰ = 𝟙_ PointedSSet.{0}`, `2 • [tensorUnitSimplex]` does not lie in the image of
the unit map. -/
theorem not_surjective_reducedFreeAdjunction_unit_tensorUnit :
    ¬ Function.Surjective
      (((reducedFreeAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right.app (op ⦋0⦌)) := by
  classical
  let e0 : (𝟙_ PointedSSet.{0}).right.obj (op ⦋0⦌) := tensorUnitSimplex (op ⦋0⦌)
  let w : ((simplicialModuleToPointedFunctor ℤ).obj
      ((reducedFreeSimplicialObj ℤ).obj (𝟙_ PointedSSet.{0}))).right.obj (op ⦋0⦌) :=
    (2 : ℤ) • ReducedFreeModule.mk ℤ e0
  intro hsurj
  obtain ⟨s, hs⟩ := hsurj w
  let toZ : ReducedFreeModule ℤ ((𝟙_ PointedSSet.{0}).point (op ⦋0⦌)) →ₗ[ℤ] ℤ :=
    ReducedFreeModule.lift ℤ (fun t ↦ if t = e0 then (1 : ℤ) else 0)
      (by simp [e0, (tensorUnitSimplex_ne_point (op ⦋0⦌)).symm])
  have hval := congrArg toZ hs
  have hwval : toZ w = 2 := by simp [w, toZ]
  rw [reducedFreeAdjunction_unit_app_right_app, hwval] at hval
  rcases eq_point_or_eq_tensorUnitSimplex s with hpt | he
  · rw [hpt, ReducedFreeModule.mk_self, map_zero] at hval
    exact absurd hval (by decide)
  · rw [he] at hval
    change toZ (ReducedFreeModule.mk ℤ e0) = 2 at hval
    simp [toZ] at hval

/-- `[Nontrivial]` non-equivalence witness: the unit of `reducedFreeAdjunction ℤ` at `S⁰` is not an
isomorphism. -/
theorem not_isIso_reducedFreeAdjunction_unit_tensorUnit :
    ¬ IsIso ((reducedFreeAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})) := by
  intro hiso
  have h1 : IsIso (((reducedFreeAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right) :=
    (Under.forget (Δ[0] : SSet.{0})).map_isIso
      ((reducedFreeAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0}))
  have h2 : IsIso
      (((reducedFreeAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right.app (op ⦋0⦌)) :=
    ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌)).map_isIso
      ((reducedFreeAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right
  exact not_surjective_reducedFreeAdjunction_unit_tensorUnit
    ((CategoryTheory.isIso_iff_bijective _).1 h2).2

/-- `[Nontrivial]` non-equivalence witness for `reducedFreeChainAdjunction ℤ`: in simplicial degree
`0` on `S⁰`, the unit map is not surjective because the Dold–Kan unit is an isomorphism while
`(reducedFreeAdjunction ℤ).unit` fails surjectivity. -/
theorem not_surjective_reducedFreeChainAdjunction_unit_tensorUnit :
    ¬ Function.Surjective
      (((reducedFreeChainAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right.app (op ⦋0⦌)) := by
  intro hsurj
  let d := (simplicialModuleToPointedFunctor ℤ).map
    ((Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℤ)).unit.app
      ((reducedFreeSimplicialObj ℤ).obj (𝟙_ PointedSSet.{0})))
  have : IsIso ((Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℤ)).unit.app
      ((reducedFreeSimplicialObj ℤ).obj (𝟙_ PointedSSet.{0}))) :=
    inferInstanceAs (IsIso
      ((Abelian.DoldKan.equivalence (A := ModuleCat.{0} ℤ)).unitIso.hom.app _))
  have : IsIso d := (simplicialModuleToPointedFunctor ℤ).map_isIso _
  have : IsIso d.right := (Under.forget (Δ[0] : SSet.{0})).map_isIso d
  have hd_iso : IsIso (d.right.app (op ⦋0⦌)) :=
    ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌)).map_isIso d.right
  have hd_bij : Function.Bijective (d.right.app (op ⦋0⦌)) :=
    (CategoryTheory.isIso_iff_bijective _).1 hd_iso
  refine not_surjective_reducedFreeAdjunction_unit_tensorUnit fun y ↦ ?_
  obtain ⟨x, hx⟩ := hsurj (d.right.app (op ⦋0⦌) y)
  have hx' : d.right.app (op ⦋0⦌)
      (((reducedFreeAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right.app (op ⦋0⦌) x) =
      d.right.app (op ⦋0⦌) y :=
    hx
  exact ⟨x, hd_bij.1 hx'⟩

/-- `[Nontrivial]` non-equivalence witness: the unit of `reducedFreeChainAdjunction ℤ` at `S⁰` is
not an isomorphism. -/
theorem not_isIso_reducedFreeChainAdjunction_unit_tensorUnit :
    ¬ IsIso ((reducedFreeChainAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})) := by
  intro hiso
  have h1 : IsIso (((reducedFreeChainAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right) :=
    (Under.forget (Δ[0] : SSet.{0})).map_isIso
      ((reducedFreeChainAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0}))
  have h2 : IsIso
      (((reducedFreeChainAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right.app (op ⦋0⦌)) :=
    ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌)).map_isIso
      ((reducedFreeChainAdjunction ℤ).unit.app (𝟙_ PointedSSet.{0})).right
  exact not_surjective_reducedFreeChainAdjunction_unit_tensorUnit
    ((CategoryTheory.isIso_iff_bijective _).1 h2).2

end DoldKanAdjunction

end TauCeti.PointedSSet

namespace TauCeti.SymmetricSpectrum

/-- Level `0` of the Eilenberg–MacLane symmetric spectrum `HR` is canonically isomorphic in
`PointedSSet` to the underlying pointed simplicial set of `(reducedFreeSimplicialObj R).obj S⁰`. -/
noncomputable def eilenbergMacLaneLevelZeroIsoSimplicialModuleToPointed (R : Type) [CommRing R] :
    (SymmetricSpectrum.evaluation 0).obj (eilenbergMacLane R) ≅
      (PointedSSet.simplicialModuleToPointedFunctor R).obj
        ((PointedSSet.reducedFreeSimplicialObj R).obj (𝟙_ PointedSSet.{0})) :=
  ((PointedSSet.reducedFree R).mapIso
    (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0))).symm ≪≫
    (PointedSSet.reducedFreeIsoSimplicialModuleToPointed R).app (𝟙_ PointedSSet.{0})

/-- Definitional unfolding of `eilenbergMacLaneLevelZeroIsoSimplicialModuleToPointed R`. -/
lemma eilenbergMacLaneLevelZeroIsoSimplicialModuleToPointed_def (R : Type) [CommRing R] :
    eilenbergMacLaneLevelZeroIsoSimplicialModuleToPointed R =
      ((PointedSSet.reducedFree R).mapIso
        (PointedSSet.smashPowUnitIso PointedSSet.circle (Fin 0))).symm ≪≫
        (PointedSSet.reducedFreeIsoSimplicialModuleToPointed R).app (𝟙_ PointedSSet.{0}) :=
  rfl

end TauCeti.SymmetricSpectrum
