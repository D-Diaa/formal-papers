module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.BousfieldClass
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Localization

/-!
# Triangulated Bousfield Localizations and Smashing Localizations

Objectwise and functorial triangulated Bousfield localizations, universal Hom-bijections,
idempotence, Verdier quotient equivalences, and smashing tensor decompositions on pretriangulated
and triangulated categories:
1. `BousfieldLocalizationSeq`, `BousfieldLocalization`, and `BousfieldLocalization.IsSmashing`.
2. Universal Hom-bijections into `P.rightOrthogonal` and out of `P`, unique functoriality and
   canonical triangle isomorphism of localization sequences, acyclicity and locality criteria,
   idempotence of `(coloc, loc)`, adjoint lifts `locLift ⊣ P.rightOrthogonal.ι` and
   `P.ι ⊣ colocLift` inducing `Additive`, `CommShift ℤ`, and `Functor.IsTriangulated`, Verdier
   quotient equivalence `P.rightOrthogonal.FullSubcategory ≌ D`, and smashing tensor decompositions
   with Boolean `BousfieldClass` complements.

## Main declarations

- `CategoryTheory.BousfieldLocalizationSeq`, `CategoryTheory.BousfieldLocalization`,
  `CategoryTheory.BousfieldLocalization.IsSmashing`.
- `CategoryTheory.BousfieldLocalizationSeq.homEquivOfRightOrthogonal`,
  `CategoryTheory.BousfieldLocalizationSeq.homEquivOfMem`,
  `CategoryTheory.BousfieldLocalizationSeq.uniqueTriangleIso`.
- `CategoryTheory.BousfieldLocalization.locAdj`, `CategoryTheory.BousfieldLocalization.colocAdj`,
  `CategoryTheory.BousfieldLocalization.verdierEquivalence`,
  `CategoryTheory.BousfieldLocalization.smashingLocIso`,
  `CategoryTheory.BousfieldLocalization.smashingColocIso`.
-/

@[expose] public section

namespace CategoryTheory
open Category Limits MonoidalCategory Pretriangulated Triangulated ZeroObject
universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### 1. Triangulated Bousfield Localization Sequences and Smashing Localizations -/

section Definitions
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
/-- A *Bousfield localization sequence* for `P : ObjectProperty C` on `X : C` is a distinguished
triangle `coloc ⟶ X ⟶ loc ⟶ coloc⟦1⟧` with `P coloc` and `P.rightOrthogonal loc`. -/
structure BousfieldLocalizationSeq (P : ObjectProperty C) (X : C) where
  /-- The `P`-colocalization (`P`-acyclization) object $C X$. -/
  coloc : C
  /-- The `P`-localization object $L X$. -/
  loc : C
  /-- The colocalization counit morphism $\varepsilon_X : C X \to X$. -/
  ε : coloc ⟶ X
  /-- The localization unit morphism $\eta_X : X \to L X$. -/
  η : X ⟶ loc
  /-- The connecting morphism $\delta_X : L X \to (C X)[1]$. -/
  δ : loc ⟶ coloc⟦(1 : ℤ)⟧
  /-- The localization sequence forms a distinguished triangle in `C`. -/
  distinguished : Triangle.mk ε η δ ∈ distTriang C
  /-- Membership of `coloc` in the acyclicity class `P`. -/
  coloc_mem : P coloc
  /-- Membership of `loc` in the right orthogonal class `P.rightOrthogonal` of `P`-local objects. -/
  loc_mem : P.rightOrthogonal loc

namespace BousfieldLocalizationSeq
variable {P : ObjectProperty C} {X : C}
/-- The underlying triangle `coloc ⟶ X ⟶ loc ⟶ coloc⟦1⟧` of a Bousfield localization sequence. -/
@[simps! obj₁ obj₂ obj₃ mor₁ mor₂ mor₃]
def triangle (S : BousfieldLocalizationSeq P X) : Triangle C := Triangle.mk S.ε S.η S.δ

/-- Definitional unfolding of `BousfieldLocalizationSeq.triangle`. -/
lemma triangle_def (S : BousfieldLocalizationSeq P X) : S.triangle = Triangle.mk S.ε S.η S.δ := rfl

/-- The triangle `S.triangle` associated to a Bousfield localization sequence is distinguished. -/
lemma triangle_distinguished (S : BousfieldLocalizationSeq P X) :
    S.triangle ∈ distTriang C := S.distinguished
end BousfieldLocalizationSeq
/-- A *functorial Bousfield localization* for `P : ObjectProperty C` on `C` consists of endofunctors
`coloc, loc : C ⥤ C`, natural transformations `ε : coloc ⟶ 𝟭 C`, `η : 𝟭 C ⟶ loc`, and
`δ : loc ⟶ coloc ⋙ shiftFunctor C 1` forming pointwise Bousfield localization sequences. -/
structure BousfieldLocalization (P : ObjectProperty C) where
  /-- The `P`-colocalization (`P`-acyclization) endofunctor $C_{\mathcal{P}} : C \to C$. -/
  coloc : C ⥤ C
  /-- The `P`-localization endofunctor $L_{\mathcal{P}} : C \to C$. -/
  loc : C ⥤ C
  /-- The natural colocalization counit $\varepsilon : C_{\mathcal{P}} \to \mathrm{Id}_C$. -/
  ε : coloc ⟶ 𝟭 C
  /-- The natural localization unit $\eta : \mathrm{Id}_C \to L_{\mathcal{P}}$. -/
  η : 𝟭 C ⟶ loc
  /-- The natural connecting transformation $\delta : L_{\mathcal{P}} \to C_{\mathcal{P}}[1]$. -/
  δ : loc ⟶ coloc ⋙ shiftFunctor C (1 : ℤ)
  /-- Pointwise distinguished localization triangle for each object `X : C`. -/
  distinguished : ∀ X : C, Triangle.mk (ε.app X) (η.app X) (δ.app X) ∈ distTriang C
  /-- Pointwise `P`-membership of `coloc.obj X`. -/
  coloc_mem : ∀ X : C, P (coloc.obj X)
  /-- Pointwise `P`-locality (`P.rightOrthogonal`) of `loc.obj X`. -/
  loc_mem : ∀ X : C, P.rightOrthogonal (loc.obj X)

namespace BousfieldLocalization
variable {P : ObjectProperty C} (L : BousfieldLocalization P)
/-- Pointwise `BousfieldLocalizationSeq` attached to `X : C` by `L : BousfieldLocalization P`. -/
@[simps coloc loc ε η δ]
def seq (X : C) : BousfieldLocalizationSeq P X :=
  ⟨L.coloc.obj X, L.loc.obj X, L.ε.app X, L.η.app X, L.δ.app X,
    L.distinguished X, L.coloc_mem X, L.loc_mem X⟩

/-- Definitional unfolding of `BousfieldLocalization.seq`. -/
lemma seq_def (X : C) : L.seq X =
    ⟨L.coloc.obj X, L.loc.obj X, L.ε.app X, L.η.app X, L.δ.app X,
      L.distinguished X, L.coloc_mem X, L.loc_mem X⟩ := rfl

/-- The functor `C ⥤ Triangle C` sending `X` to its Bousfield localization triangle. -/
def triangleFunctor : C ⥤ Triangle C := Triangle.functorMk L.ε L.η L.δ

/-- Definitional unfolding of `BousfieldLocalization.triangleFunctor`. -/
lemma triangleFunctor_def : L.triangleFunctor = Triangle.functorMk L.ε L.η L.δ := rfl

/-- Object action of `L.triangleFunctor`: it sends `X` to `(L.seq X).triangle`. -/
@[simp, grind =] lemma triangleFunctor_obj (X : C) :
    L.triangleFunctor.obj X = (L.seq X).triangle := rfl

/-- First component of `L.triangleFunctor.map f` is `L.coloc.map f`. -/
@[simp, grind =] lemma triangleFunctor_map_hom₁ {X Y : C} (f : X ⟶ Y) :
    (L.triangleFunctor.map f).hom₁ = L.coloc.map f := rfl

/-- Second component of `L.triangleFunctor.map f` is `f`. -/
@[simp, grind =] lemma triangleFunctor_map_hom₂ {X Y : C} (f : X ⟶ Y) :
    (L.triangleFunctor.map f).hom₂ = f := rfl

/-- Third component of `L.triangleFunctor.map f` is `L.loc.map f`. -/
@[simp, grind =] lemma triangleFunctor_map_hom₃ {X Y : C} (f : X ⟶ Y) :
    (L.triangleFunctor.map f).hom₃ = L.loc.map f := rfl

/-- A functorial Bousfield localization `L : BousfieldLocalization P` in a monoidal pretriangulated
category `C` is *smashing* if `P.rightOrthogonal (L.loc.obj (𝟙_ C) ⊗ X)` holds for all `X : C`. -/
class IsSmashing [MonoidalCategory C] (L : BousfieldLocalization P) : Prop where
  /-- Every tensor product `L.loc.obj (𝟙_ C) ⊗ X` belongs to `P.rightOrthogonal`. -/
  rightOrthogonal_tensor_loc_unit : ∀ X : C, P.rightOrthogonal (L.loc.obj (𝟙_ C) ⊗ X)

/-- Characterization of `L.IsSmashing` as `P`-locality of `L.loc.obj (𝟙_ C) ⊗ X` for all `X`. -/
@[simp, grind =] lemma isSmashing_iff [MonoidalCategory C] (L : BousfieldLocalization P) :
    L.IsSmashing ↔ ∀ X : C, P.rightOrthogonal (L.loc.obj (𝟙_ C) ⊗ X) :=
  ⟨fun h ↦ h.rightOrthogonal_tensor_loc_unit, fun h ↦ ⟨h⟩⟩

/-- For a smashing localization `L`, `L.loc.obj (𝟙_ C) ⊗ X` is `P`-local for every `X : C`. -/
lemma prop_rightOrthogonal_tensor_loc_unit [MonoidalCategory C] (L : BousfieldLocalization P)
    [L.IsSmashing] (X : C) : P.rightOrthogonal (L.loc.obj (𝟙_ C) ⊗ X) :=
  IsSmashing.rightOrthogonal_tensor_loc_unit X
end BousfieldLocalization
end Definitions

/-! ### 2. Universal Property, Uniqueness, Idempotence, Verdier Equivalence, and Smashing Laws -/

section SequenceUniversalProperty
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace BousfieldLocalizationSeq
section ShiftStable
variable {P : ObjectProperty C} [P.IsStableUnderShift ℤ] {X Y : C}
/-- In a Bousfield localization sequence `S` for a shift-stable class `P`, `S.η` lies in `P.trW`. -/
theorem η_mem_trW (S : BousfieldLocalizationSeq P X) : P.trW S.η :=
  ObjectProperty.trW.mk' P S.distinguished S.coloc_mem

/-- For `P A`, postcomposition with `S.ε : S.coloc ⟶ X` is bijective on `A ⟶ S.coloc`. -/
theorem bijective_postcomp_ε (S : BousfieldLocalizationSeq P X) {A : C} (hA : P A) :
    Function.Bijective (fun g : A ⟶ S.coloc ↦ g ≫ S.ε) := by
  refine ⟨fun g₁ g₂ (hg : g₁ ≫ S.ε = g₂ ≫ S.ε) ↦ ?_, fun f ↦ ?_⟩
  · suffices ∀ g : A ⟶ S.coloc, g ≫ S.ε = 0 → g = 0 from
      sub_eq_zero.mp (this (g₁ - g₂) (by rw [Preadditive.sub_comp, hg, sub_self]))
    intro g hg₀
    obtain ⟨h, rfl⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ S.distinguished) g hg₀
    have hzero : h = 0 := P.rightOrthogonal.le_shift (-1 : ℤ) _ S.loc_mem h hA
    exact (zero_comp (f := (Triangle.mk S.ε S.η S.δ).invRotate.mor₁)).symm ▸ (hzero ▸ rfl)
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ S.distinguished f (S.loc_mem (f ≫ S.η) hA)
    exact ⟨g, hg.symm⟩

/-- Bundled equivalence `(A ⟶ S.coloc) ≃ (A ⟶ X)` given by postcomposition with `S.ε` for `P A`. -/
noncomputable def homEquivOfMem (S : BousfieldLocalizationSeq P X) {A : C} (hA : P A) :
    (A ⟶ S.coloc) ≃ (A ⟶ X) :=
  Equiv.ofBijective (fun g ↦ g ≫ S.ε) (S.bijective_postcomp_ε hA)

/-- Definitional unfolding of `BousfieldLocalizationSeq.homEquivOfMem`. -/
lemma homEquivOfMem_def (S : BousfieldLocalizationSeq P X) {A : C} (hA : P A) :
    S.homEquivOfMem hA = Equiv.ofBijective (fun g ↦ g ≫ S.ε) (S.bijective_postcomp_ε hA) := rfl

/-- Forward application of `S.homEquivOfMem hA` postcomposes with `S.ε`. -/
@[simp, grind =] lemma homEquivOfMem_apply (S : BousfieldLocalizationSeq P X) {A : C} (hA : P A)
    (g : A ⟶ S.coloc) : S.homEquivOfMem hA g = g ≫ S.ε := rfl

/-- Postcomposing the inverse lift `(S.homEquivOfMem hA).symm f` with `S.ε` recovers `f`. -/
@[simp, grind =] lemma homEquivOfMem_symm_comp_ε (S : BousfieldLocalizationSeq P X) {A : C}
    (hA : P A) (f : A ⟶ X) : (S.homEquivOfMem hA).symm f ≫ S.ε = f :=
  (S.homEquivOfMem hA).apply_symm_apply f

/-- Applying `(S.homEquivOfMem hA).symm` to `g ≫ S.ε` recovers `g`. -/
@[simp, grind =] lemma homEquivOfMem_symm_apply_comp_ε (S : BousfieldLocalizationSeq P X) {A : C}
    (hA : P A) (g : A ⟶ S.coloc) : (S.homEquivOfMem hA).symm (g ≫ S.ε) = g :=
  (S.homEquivOfMem hA).symm_apply_apply g

/-- The unique induced colocalization morphism `SX.coloc ⟶ SY.coloc` lifting `f : X ⟶ Y`. -/
noncomputable def colocMap (SX : BousfieldLocalizationSeq P X) (SY : BousfieldLocalizationSeq P Y)
    (f : X ⟶ Y) : SX.coloc ⟶ SY.coloc :=
  (SY.homEquivOfMem SX.coloc_mem).symm (SX.ε ≫ f)

/-- Definitional unfolding of `BousfieldLocalizationSeq.colocMap`. -/
lemma colocMap_def (SX : BousfieldLocalizationSeq P X) (SY : BousfieldLocalizationSeq P Y)
    (f : X ⟶ Y) : SX.colocMap SY f = (SY.homEquivOfMem SX.coloc_mem).symm (SX.ε ≫ f) := rfl

/-- Compatibility of `SX.colocMap SY f` with the colocalization counits `ε`. -/
@[simp, reassoc, grind =] lemma colocMap_comp_ε (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (f : X ⟶ Y) :
    SX.colocMap SY f ≫ SY.ε = SX.ε ≫ f :=
  SY.homEquivOfMem_symm_comp_ε SX.coloc_mem (SX.ε ≫ f)

/-- Uniqueness criterion for `SX.colocMap SY f` from compatibility with the counits `ε`. -/
lemma eq_colocMap_of_comp_ε {SX : BousfieldLocalizationSeq P X} {SY : BousfieldLocalizationSeq P Y}
    {f : X ⟶ Y} {g : SX.coloc ⟶ SY.coloc} (hg : g ≫ SY.ε = SX.ε ≫ f) :
    g = SX.colocMap SY f :=
  (SY.bijective_postcomp_ε SX.coloc_mem).1 (hg.trans (SX.colocMap_comp_ε SY f).symm)

/-- Existence and uniqueness of `g : SX.coloc ⟶ SY.coloc` satisfying `g ≫ SY.ε = SX.ε ≫ f`. -/
theorem existsUnique_colocMap (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (f : X ⟶ Y) :
    ∃! g : SX.coloc ⟶ SY.coloc, g ≫ SY.ε = SX.ε ≫ f :=
  ⟨SX.colocMap SY f, SX.colocMap_comp_ε SY f, fun _ hg ↦ eq_colocMap_of_comp_ε hg⟩

/-- Functoriality on identities: `S.colocMap S (𝟙 X) = 𝟙 S.coloc`. -/
@[simp, grind =] lemma colocMap_id (S : BousfieldLocalizationSeq P X) :
    S.colocMap S (𝟙 X) = 𝟙 S.coloc :=
  (eq_colocMap_of_comp_ε ((Category.id_comp S.ε).trans (Category.comp_id S.ε).symm)).symm

/-- Functoriality on compositions for `BousfieldLocalizationSeq.colocMap`. -/
lemma colocMap_comp {Z : C} (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (SZ : BousfieldLocalizationSeq P Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    SX.colocMap SZ (f ≫ g) = SX.colocMap SY f ≫ SY.colocMap SZ g :=
  (eq_colocMap_of_comp_ε (by rw [Category.assoc, colocMap_comp_ε, colocMap_comp_ε_assoc])).symm
end ShiftStable

section Triangulated
variable {P : ObjectProperty C} [P.IsTriangulated] {X Y : C}
/-- For `P.rightOrthogonal Z`, precomposition with `S.η : X ⟶ S.loc` is bijective on `S.loc ⟶ Z`. -/
theorem bijective_precomp_η (S : BousfieldLocalizationSeq P X) {Z : C} (hZ : P.rightOrthogonal Z) :
    Function.Bijective (fun g : S.loc ⟶ Z ↦ S.η ≫ g) := by
  have hloc : P.trW.isLocal Z := by rwa [P.isLocal_trW]
  exact hloc S.η S.η_mem_trW

/-- Bundled equivalence `(S.loc ⟶ Z) ≃ (X ⟶ Z)` given by precomposition with `S.η`. -/
noncomputable def homEquivOfRightOrthogonal (S : BousfieldLocalizationSeq P X) {Z : C}
    (hZ : P.rightOrthogonal Z) : (S.loc ⟶ Z) ≃ (X ⟶ Z) :=
  Equiv.ofBijective (fun g ↦ S.η ≫ g) (S.bijective_precomp_η hZ)

/-- Definitional unfolding of `BousfieldLocalizationSeq.homEquivOfRightOrthogonal`. -/
lemma homEquivOfRightOrthogonal_def (S : BousfieldLocalizationSeq P X) {Z : C}
    (hZ : P.rightOrthogonal Z) :
    S.homEquivOfRightOrthogonal hZ =
      Equiv.ofBijective (fun g ↦ S.η ≫ g) (S.bijective_precomp_η hZ) := rfl

/-- Forward application of `S.homEquivOfRightOrthogonal hZ` precomposes with `S.η`. -/
@[simp, grind =] lemma homEquivOfRightOrthogonal_apply (S : BousfieldLocalizationSeq P X) {Z : C}
    (hZ : P.rightOrthogonal Z) (g : S.loc ⟶ Z) :
    S.homEquivOfRightOrthogonal hZ g = S.η ≫ g := rfl

/-- Precomposing `(S.homEquivOfRightOrthogonal hZ).symm f` with `S.η` recovers `f`. -/
@[simp, grind =] lemma η_comp_homEquivOfRightOrthogonal_symm (S : BousfieldLocalizationSeq P X)
    {Z : C} (hZ : P.rightOrthogonal Z) (f : X ⟶ Z) :
    S.η ≫ (S.homEquivOfRightOrthogonal hZ).symm f = f :=
  (S.homEquivOfRightOrthogonal hZ).apply_symm_apply f

/-- Applying `(S.homEquivOfRightOrthogonal hZ).symm` to `S.η ≫ g` recovers `g`. -/
@[simp, grind =] lemma homEquivOfRightOrthogonal_symm_η_comp (S : BousfieldLocalizationSeq P X)
    {Z : C} (hZ : P.rightOrthogonal Z) (g : S.loc ⟶ Z) :
    (S.homEquivOfRightOrthogonal hZ).symm (S.η ≫ g) = g :=
  (S.homEquivOfRightOrthogonal hZ).symm_apply_apply g

/-- The unique induced localization morphism `SX.loc ⟶ SY.loc` extending `f : X ⟶ Y`. -/
noncomputable def locMap (SX : BousfieldLocalizationSeq P X) (SY : BousfieldLocalizationSeq P Y)
    (f : X ⟶ Y) : SX.loc ⟶ SY.loc :=
  (SX.homEquivOfRightOrthogonal SY.loc_mem).symm (f ≫ SY.η)

/-- Definitional unfolding of `BousfieldLocalizationSeq.locMap`. -/
lemma locMap_def (SX : BousfieldLocalizationSeq P X) (SY : BousfieldLocalizationSeq P Y)
    (f : X ⟶ Y) : SX.locMap SY f = (SX.homEquivOfRightOrthogonal SY.loc_mem).symm (f ≫ SY.η) := rfl

/-- Compatibility of `SX.locMap SY f` with the localization units `η`. -/
@[simp, reassoc, grind =] lemma η_comp_locMap (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (f : X ⟶ Y) :
    SX.η ≫ SX.locMap SY f = f ≫ SY.η :=
  SX.η_comp_homEquivOfRightOrthogonal_symm SY.loc_mem (f ≫ SY.η)

/-- Uniqueness criterion for `SX.locMap SY f` from compatibility with the units `η`. -/
lemma eq_locMap_of_η_comp {SX : BousfieldLocalizationSeq P X} {SY : BousfieldLocalizationSeq P Y}
    {f : X ⟶ Y} {g : SX.loc ⟶ SY.loc} (hg : SX.η ≫ g = f ≫ SY.η) :
    g = SX.locMap SY f :=
  (SX.bijective_precomp_η SY.loc_mem).1 (hg.trans (SX.η_comp_locMap SY f).symm)

/-- Existence and uniqueness of `g : SX.loc ⟶ SY.loc` satisfying `SX.η ≫ g = f ≫ SY.η`. -/
theorem existsUnique_locMap (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (f : X ⟶ Y) :
    ∃! g : SX.loc ⟶ SY.loc, SX.η ≫ g = f ≫ SY.η :=
  ⟨SX.locMap SY f, SX.η_comp_locMap SY f, fun _ hg ↦ eq_locMap_of_η_comp hg⟩

/-- Functoriality on identities: `S.locMap S (𝟙 X) = 𝟙 S.loc`. -/
@[simp, grind =] lemma locMap_id (S : BousfieldLocalizationSeq P X) :
    S.locMap S (𝟙 X) = 𝟙 S.loc :=
  (eq_locMap_of_η_comp ((Category.comp_id S.η).trans (Category.id_comp S.η).symm)).symm

/-- Functoriality on compositions for `BousfieldLocalizationSeq.locMap`. -/
lemma locMap_comp {Z : C} (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (SZ : BousfieldLocalizationSeq P Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    SX.locMap SZ (f ≫ g) = SX.locMap SY f ≫ SY.locMap SZ g :=
  (eq_locMap_of_η_comp (by rw [← Category.assoc, η_comp_locMap, Category.assoc,
    η_comp_locMap, Category.assoc])).symm

/-- Any morphism `f : X ⟶ Y` extends uniquely to `SX.triangle ⟶ SY.triangle` with components
`(SX.colocMap SY f, f, SX.locMap SY f)`. -/
@[simps hom₁ hom₂ hom₃]
noncomputable def triangleMap (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (f : X ⟶ Y) : SX.triangle ⟶ SY.triangle := by
  have hcomplete := complete_distinguished_triangle_morphism _ _
    SX.distinguished SY.distinguished (SX.colocMap SY f) f (SX.colocMap_comp_ε SY f).symm
  refine ⟨SX.colocMap SY f, f, SX.locMap SY f, (SX.colocMap_comp_ε SY f).symm,
    SX.η_comp_locMap SY f, ?_⟩
  have hc : hcomplete.choose = SX.locMap SY f := eq_locMap_of_η_comp hcomplete.choose_spec.1
  exact hc ▸ hcomplete.choose_spec.2

/-- Uniqueness of triangle morphisms between Bousfield localization sequences lifting `f`. -/
lemma eq_triangleMap {SX : BousfieldLocalizationSeq P X} {SY : BousfieldLocalizationSeq P Y}
    {f : X ⟶ Y} {φ : SX.triangle ⟶ SY.triangle} (hφ : φ.hom₂ = f) :
    φ = SX.triangleMap SY f := by
  ext
  · exact eq_colocMap_of_comp_ε (hφ ▸ φ.comm₁.symm)
  · exact hφ
  · exact eq_locMap_of_η_comp (hφ ▸ φ.comm₂)

/-- Existence and uniqueness of `φ : SX.triangle ⟶ SY.triangle` with `φ.hom₂ = f`. -/
theorem existsUnique_triangleMap (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (f : X ⟶ Y) :
    ∃! φ : SX.triangle ⟶ SY.triangle, φ.hom₂ = f :=
  ⟨SX.triangleMap SY f, rfl, fun _ hφ ↦ eq_triangleMap hφ⟩

/-- Functoriality on identities: `S.triangleMap S (𝟙 X) = 𝟙 S.triangle`. -/
@[simp, grind =] lemma triangleMap_id (S : BousfieldLocalizationSeq P X) :
    S.triangleMap S (𝟙 X) = 𝟙 S.triangle :=
  (eq_triangleMap (SX := S) (SY := S) (f := 𝟙 X) (φ := 𝟙 S.triangle) rfl).symm

/-- Functoriality on compositions for `BousfieldLocalizationSeq.triangleMap`. -/
lemma triangleMap_comp {Z : C} (SX : BousfieldLocalizationSeq P X)
    (SY : BousfieldLocalizationSeq P Y) (SZ : BousfieldLocalizationSeq P Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    SX.triangleMap SZ (f ≫ g) = SX.triangleMap SY f ≫ SY.triangleMap SZ g :=
  (eq_triangleMap (SX := SX) (SY := SZ) (f := f ≫ g)
    (φ := SX.triangleMap SY f ≫ SY.triangleMap SZ g) rfl).symm

/-- Canonical isomorphism `S₁.triangle ≅ S₂.triangle` between localization sequences on `X`. -/
@[simps hom inv]
noncomputable def uniqueTriangleIso (S₁ S₂ : BousfieldLocalizationSeq P X) :
    S₁.triangle ≅ S₂.triangle where
  hom := S₁.triangleMap S₂ (𝟙 X)
  inv := S₂.triangleMap S₁ (𝟙 X)
  hom_inv_id := by rw [← triangleMap_comp, Category.id_comp, triangleMap_id]
  inv_hom_id := by rw [← triangleMap_comp, Category.id_comp, triangleMap_id]

/-- Canonical isomorphism `S₁.coloc ≅ S₂.coloc` between any two colocalizations on `X`. -/
@[simps! hom inv]
noncomputable def uniqueColocIso (S₁ S₂ : BousfieldLocalizationSeq P X) : S₁.coloc ≅ S₂.coloc :=
  Triangle.π₁.mapIso (S₁.uniqueTriangleIso S₂)

/-- Canonical isomorphism `S₁.loc ≅ S₂.loc` between any two localizations on `X`. -/
@[simps! hom inv]
noncomputable def uniqueLocIso (S₁ S₂ : BousfieldLocalizationSeq P X) : S₁.loc ≅ S₂.loc :=
  Triangle.π₃.mapIso (S₁.uniqueTriangleIso S₂)

/-- Existence and uniqueness of `e : S₁.triangle ≅ S₂.triangle` with `e.hom.hom₂ = 𝟙 X`. -/
theorem existsUnique_triangleIso (S₁ S₂ : BousfieldLocalizationSeq P X) :
    ∃! e : S₁.triangle ≅ S₂.triangle, e.hom.hom₂ = 𝟙 X :=
  ⟨S₁.uniqueTriangleIso S₂, rfl, fun _ he ↦ Iso.ext (eq_triangleMap he)⟩
end Triangulated
end BousfieldLocalizationSeq
end SequenceUniversalProperty

section FunctorialProperties
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace BousfieldLocalization
section BasicZeroIso
variable {P : ObjectProperty C} (L : BousfieldLocalization P)
/-- `IsZero (L.loc.obj X)` holds if and only if `L.ε.app X` is an isomorphism. -/
theorem isZero_loc_iff_isIso_ε (X : C) : IsZero (L.loc.obj X) ↔ IsIso (L.ε.app X) :=
  Triangle.isZero₃_iff_isIso₁ _ (L.distinguished X)

/-- `IsZero (L.coloc.obj X)` holds if and only if `L.η.app X` is an isomorphism. -/
theorem isZero_coloc_iff_isIso_η (X : C) : IsZero (L.coloc.obj X) ↔ IsIso (L.η.app X) :=
  Triangle.isZero₁_iff_isIso₂ _ (L.distinguished X)
end BasicZeroIso

section TriangulatedSubcategory
variable {P : ObjectProperty C} [P.IsTriangulated] (L : BousfieldLocalization P)
/-- Pointwise `P.trW`-membership of `L.η.app X`. -/
theorem η_app_mem_trW (X : C) : P.trW (L.η.app X) := (L.seq X).η_mem_trW

/-- Precomposition with `L.η.app X` is bijective into every `P`-local object `Z`. -/
theorem bijective_precomp_η (X : C) {Z : C} (hZ : P.rightOrthogonal Z) :
    Function.Bijective (fun g : L.loc.obj X ⟶ Z ↦ L.η.app X ≫ g) :=
  (L.seq X).bijective_precomp_η hZ

/-- Bundled equivalence `(L.loc.obj X ⟶ Z) ≃ (X ⟶ Z)` for `P.rightOrthogonal Z`. -/
noncomputable def homEquivOfRightOrthogonal (X : C) {Z : C} (hZ : P.rightOrthogonal Z) :
    (L.loc.obj X ⟶ Z) ≃ (X ⟶ Z) :=
  Equiv.ofBijective (fun g ↦ L.η.app X ≫ g) (L.bijective_precomp_η X hZ)

/-- Forward application of `L.homEquivOfRightOrthogonal X hZ` precomposes with `L.η.app X`. -/
@[simp, grind =] lemma homEquivOfRightOrthogonal_apply (X : C) {Z : C} (hZ : P.rightOrthogonal Z)
    (g : L.loc.obj X ⟶ Z) : L.homEquivOfRightOrthogonal X hZ g = L.η.app X ≫ g := rfl

/-- Precomposing `(L.homEquivOfRightOrthogonal X hZ).symm f` with `L.η.app X` recovers `f`. -/
@[simp, grind =] lemma η_comp_homEquivOfRightOrthogonal_symm (X : C) {Z : C}
    (hZ : P.rightOrthogonal Z) (f : X ⟶ Z) :
    L.η.app X ≫ (L.homEquivOfRightOrthogonal X hZ).symm f = f :=
  (L.homEquivOfRightOrthogonal X hZ).apply_symm_apply f

/-- Postcomposition with `L.ε.app X` is bijective out of every `A` in `P`. -/
theorem bijective_postcomp_ε (X : C) {A : C} (hA : P A) :
    Function.Bijective (fun g : A ⟶ L.coloc.obj X ↦ g ≫ L.ε.app X) :=
  (L.seq X).bijective_postcomp_ε hA

/-- Bundled equivalence `(A ⟶ L.coloc.obj X) ≃ (A ⟶ X)` for `P A`. -/
noncomputable def homEquivOfMem (X : C) {A : C} (hA : P A) :
    (A ⟶ L.coloc.obj X) ≃ (A ⟶ X) :=
  Equiv.ofBijective (fun g ↦ g ≫ L.ε.app X) (L.bijective_postcomp_ε X hA)

/-- Forward application of `L.homEquivOfMem X hA` postcomposes with `L.ε.app X`. -/
@[simp, grind =] lemma homEquivOfMem_apply (X : C) {A : C} (hA : P A) (g : A ⟶ L.coloc.obj X) :
    L.homEquivOfMem X hA g = g ≫ L.ε.app X := rfl

/-- Postcomposing `(L.homEquivOfMem X hA).symm f` with `L.ε.app X` recovers `f`. -/
@[simp, grind =] lemma homEquivOfMem_symm_comp_ε (X : C) {A : C} (hA : P A) (f : A ⟶ X) :
    (L.homEquivOfMem X hA).symm f ≫ L.ε.app X = f :=
  (L.homEquivOfMem X hA).apply_symm_apply f

/-- `L.loc.map f` coincides with `(L.seq X).locMap (L.seq Y) f`. -/
theorem loc_map_eq_locMap {X Y : C} (f : X ⟶ Y) :
    L.loc.map f = (L.seq X).locMap (L.seq Y) f :=
  BousfieldLocalizationSeq.eq_locMap_of_η_comp (SX := L.seq X) (SY := L.seq Y)
    (L.η.naturality f).symm

/-- `L.coloc.map f` coincides with `(L.seq X).colocMap (L.seq Y) f`. -/
theorem coloc_map_eq_colocMap {X Y : C} (f : X ⟶ Y) :
    L.coloc.map f = (L.seq X).colocMap (L.seq Y) f :=
  BousfieldLocalizationSeq.eq_colocMap_of_comp_ε (SX := L.seq X) (SY := L.seq Y)
    (L.ε.naturality f)

/-- An object `X : C` is `P`-local (`P.rightOrthogonal X`) iff `IsZero (L.coloc.obj X)`. -/
theorem rightOrthogonal_iff_isZero_coloc (X : C) :
    P.rightOrthogonal X ↔ IsZero (L.coloc.obj X) := by
  refine ⟨fun hX ↦ ?_, fun h0 ↦ ?_⟩
  · have hε0 : L.ε.app X = 0 := hX (L.ε.app X) (L.coloc_mem X)
    rw [IsZero.iff_id_eq_zero]
    exact (L.bijective_postcomp_ε X (L.coloc_mem X)).1
      (by dsimp; rw [Category.id_comp, zero_comp, hε0])
  · have hIso : IsIso (L.η.app X) := (L.isZero_coloc_iff_isIso_η X).mp h0
    exact P.rightOrthogonal.prop_of_iso (asIso (L.η.app X)).symm (L.loc_mem X)

/-- An object `X : C` is `P`-local (`P.rightOrthogonal X`) iff `L.η.app X` is an isomorphism. -/
theorem rightOrthogonal_iff_isIso_η (X : C) : P.rightOrthogonal X ↔ IsIso (L.η.app X) :=
  (L.rightOrthogonal_iff_isZero_coloc X).trans (L.isZero_coloc_iff_isIso_η X)

/-- If `P X` holds, then `L.loc.obj X` is a zero object. -/
theorem isZero_loc_of_mem {X : C} (hX : P X) : IsZero (L.loc.obj X) := by
  have hη0 : L.η.app X = 0 := L.loc_mem X (L.η.app X) hX
  rw [IsZero.iff_id_eq_zero]
  exact (L.bijective_precomp_η X (L.loc_mem X)).1 (by dsimp; rw [Category.comp_id, comp_zero, hη0])

/-- When `P` is closed under isomorphisms, `P X` holds iff `IsZero (L.loc.obj X)`. -/
theorem prop_iff_isZero_loc [P.IsClosedUnderIsomorphisms] (X : C) :
    P X ↔ IsZero (L.loc.obj X) :=
  ⟨L.isZero_loc_of_mem, fun h0 ↦
    P.prop_of_iso (@asIso _ _ _ _ _ ((L.isZero_loc_iff_isIso_ε X).mp h0)) (L.coloc_mem X)⟩

/-- When `P` is closed under isomorphisms, `P X` holds iff `L.ε.app X` is an isomorphism. -/
theorem prop_iff_isIso_ε [P.IsClosedUnderIsomorphisms] (X : C) :
    P X ↔ IsIso (L.ε.app X) :=
  (L.prop_iff_isZero_loc X).trans (L.isZero_loc_iff_isIso_ε X)

/-- Idempotence of the localization unit: `L.η.app (L.loc.obj X)` is an isomorphism. -/
instance isIso_η_loc (X : C) : IsIso (L.η.app (L.loc.obj X)) :=
  (L.rightOrthogonal_iff_isIso_η (L.loc.obj X)).mp (L.loc_mem X)

/-- Coherence of localization idempotence: `L.loc.map (L.η.app X) = L.η.app (L.loc.obj X)`. -/
@[simp, grind =] theorem map_η_eq_η_loc (X : C) :
    L.loc.map (L.η.app X) = L.η.app (L.loc.obj X) :=
  (L.bijective_precomp_η X (L.loc_mem (L.loc.obj X))).1 (by simpa using (L.η.naturality _).symm)

/-- `L.loc.map (L.η.app X)` is an isomorphism for every `X : C`. -/
instance isIso_loc_map_η (X : C) : IsIso (L.loc.map (L.η.app X)) := by
  rw [L.map_η_eq_η_loc X]; infer_instance

/-- Idempotence of the colocalization counit: `L.ε.app (L.coloc.obj X)` is an isomorphism. -/
instance isIso_ε_coloc (X : C) : IsIso (L.ε.app (L.coloc.obj X)) :=
  (L.isZero_loc_iff_isIso_ε (L.coloc.obj X)).mp (L.isZero_loc_of_mem (L.coloc_mem X))

/-- Coherence of colocalization idempotence: `L.coloc.map (L.ε.app X) = L.ε.app (L.coloc.obj X)`. -/
@[simp, grind =] theorem map_ε_eq_ε_coloc (X : C) :
    L.coloc.map (L.ε.app X) = L.ε.app (L.coloc.obj X) :=
  (L.bijective_postcomp_ε X (L.coloc_mem (L.coloc.obj X))).1 (by simp)

/-- `L.coloc.map (L.ε.app X)` is an isomorphism for every `X : C`. -/
instance isIso_coloc_map_ε (X : C) : IsIso (L.coloc.map (L.ε.app X)) := by
  rw [L.map_ε_eq_ε_coloc X]; infer_instance

/-- Orthogonality of localization after colocalization: `IsZero (L.loc.obj (L.coloc.obj X))`. -/
theorem isZero_loc_coloc (X : C) : IsZero (L.loc.obj (L.coloc.obj X)) :=
  L.isZero_loc_of_mem (L.coloc_mem X)

/-- Orthogonality of colocalization after localization: `IsZero (L.coloc.obj (L.loc.obj X))`. -/
theorem isZero_coloc_loc (X : C) : IsZero (L.coloc.obj (L.loc.obj X)) :=
  (L.rightOrthogonal_iff_isZero_coloc (L.loc.obj X)).mp (L.loc_mem X)

/-- The localization functor lifted into `P.rightOrthogonal.FullSubcategory`. -/
abbrev locLift : C ⥤ P.rightOrthogonal.FullSubcategory := P.rightOrthogonal.lift L.loc L.loc_mem

/-- Hom-set equivalence `(L.locLift.obj X ⟶ Y) ≃ (X ⟶ P.rightOrthogonal.ι.obj Y)`. -/
noncomputable def locHomEquiv (X : C) (Y : P.rightOrthogonal.FullSubcategory) :
    (L.locLift.obj X ⟶ Y) ≃ (X ⟶ P.rightOrthogonal.ι.obj Y) where
  toFun f := L.homEquivOfRightOrthogonal X Y.property f.hom
  invFun g := ObjectProperty.homMk ((L.homEquivOfRightOrthogonal X Y.property).symm g)
  left_inv f := by ext; exact (L.homEquivOfRightOrthogonal X Y.property).symm_apply_apply f.hom
  right_inv g := (L.homEquivOfRightOrthogonal X Y.property).apply_symm_apply g

/-- Forward evaluation of `L.locHomEquiv X Y` precomposes `f.hom` with `L.η.app X`. -/
lemma locHomEquiv_apply (X : C) (Y : P.rightOrthogonal.FullSubcategory)
    (f : L.locLift.obj X ⟶ Y) : L.locHomEquiv X Y f = L.η.app X ≫ f.hom := rfl

/-- Underlying morphism of `(L.locHomEquiv X Y).symm g`. -/
lemma locHomEquiv_symm_hom (X : C) (Y : P.rightOrthogonal.FullSubcategory)
    (g : X ⟶ P.rightOrthogonal.ι.obj Y) :
    ((L.locHomEquiv X Y).symm g).hom = (L.homEquivOfRightOrthogonal X Y.property).symm g := rfl

/-- Left adjunction `L.locLift ⊣ P.rightOrthogonal.ι`. -/
noncomputable def locAdj : L.locLift ⊣ P.rightOrthogonal.ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := L.locHomEquiv
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ by
        ext
        apply (L.bijective_precomp_η X' Y.property).1
        simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.lift_map,
          locHomEquiv_symm_hom]
        change L.η.app X' ≫ (L.homEquivOfRightOrthogonal X' Y.property).symm (f ≫ g) =
          L.η.app X' ≫ L.loc.map f ≫ (L.homEquivOfRightOrthogonal X Y.property).symm g
        rw [L.η_comp_homEquivOfRightOrthogonal_symm, ← Category.assoc, ← L.η.naturality f,
          Functor.id_map, Category.assoc, L.η_comp_homEquivOfRightOrthogonal_symm]
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        rw [L.locHomEquiv_apply, L.locHomEquiv_apply, ObjectProperty.FullSubcategory.comp_hom,
          ObjectProperty.ι_map, Category.assoc] }

/-- Additivity of the localization endofunctor `L.loc : C ⥤ C`. -/
noncomputable instance instAdditiveLoc : L.loc.Additive :=
  have := L.locAdj.left_adjoint_additive
  Functor.additive_of_iso (P.rightOrthogonal.liftCompιIso L.loc L.loc_mem)

/-- Canonical `ℤ`-shift commutation structure on `L.loc : C ⥤ C`. -/
@[instance_reducible]
noncomputable instance instCommShiftLoc : L.loc.CommShift ℤ :=
  let := L.locAdj.leftAdjointCommShift ℤ
  Functor.CommShift.ofIso (P.rightOrthogonal.liftCompιIso L.loc L.loc_mem) ℤ

/-- Exactness (`Functor.IsTriangulated`) of the localization endofunctor `L.loc : C ⥤ C`. -/
noncomputable instance instIsTriangulatedLoc : L.loc.IsTriangulated := by
  let := L.locAdj.leftAdjointCommShift ℤ
  have : L.locAdj.CommShift ℤ := L.locAdj.commShift_of_rightAdjoint ℤ
  have : L.locLift.IsTriangulated := L.locAdj.isTriangulated_leftAdjoint
  have : NatTrans.CommShift (P.rightOrthogonal.liftCompιIso L.loc L.loc_mem).hom ℤ :=
    Functor.CommShift.ofIso_compatibility (P.rightOrthogonal.liftCompιIso L.loc L.loc_mem) ℤ
  exact Functor.isTriangulated_of_iso (P.rightOrthogonal.liftCompιIso L.loc L.loc_mem)

/-- The colocalization functor lifted into `P.FullSubcategory`. -/
abbrev colocLift : C ⥤ P.FullSubcategory := P.lift L.coloc L.coloc_mem

/-- Hom-set equivalence `(P.ι.obj A ⟶ X) ≃ (A ⟶ L.colocLift.obj X)`. -/
noncomputable def colocHomEquiv (A : P.FullSubcategory) (X : C) :
    (P.ι.obj A ⟶ X) ≃ (A ⟶ L.colocLift.obj X) where
  toFun f := ObjectProperty.homMk ((L.homEquivOfMem X A.property).symm f)
  invFun g := L.homEquivOfMem X A.property g.hom
  left_inv f := (L.homEquivOfMem X A.property).apply_symm_apply f
  right_inv g := by ext; exact (L.homEquivOfMem X A.property).symm_apply_apply g.hom

/-- Inverse evaluation of `L.colocHomEquiv A X` postcomposes `g.hom` with `L.ε.app X`. -/
lemma colocHomEquiv_symm_apply (A : P.FullSubcategory) (X : C)
    (g : A ⟶ L.colocLift.obj X) : (L.colocHomEquiv A X).symm g = g.hom ≫ L.ε.app X := rfl

/-- Underlying morphism of `L.colocHomEquiv A X f`. -/
lemma colocHomEquiv_hom (A : P.FullSubcategory) (X : C) (f : P.ι.obj A ⟶ X) :
    (L.colocHomEquiv A X f).hom = (L.homEquivOfMem X A.property).symm f := rfl

/-- Right adjunction `P.ι ⊣ L.colocLift`. -/
noncomputable def colocAdj : P.ι ⊣ L.colocLift :=
  Adjunction.mkOfHomEquiv
    { homEquiv := L.colocHomEquiv
      homEquiv_naturality_left_symm := fun {A' A X} f g ↦ by
        rw [L.colocHomEquiv_symm_apply, L.colocHomEquiv_symm_apply,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ι_map, Category.assoc]
      homEquiv_naturality_right := fun {A X X'} f g ↦ by
        ext
        apply (L.bijective_postcomp_ε X' A.property).1
        simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.lift_map,
          colocHomEquiv_hom]
        change (L.homEquivOfMem X' A.property).symm (f ≫ g) ≫ L.ε.app X' =
          ((L.homEquivOfMem X A.property).symm f ≫ L.coloc.map g) ≫ L.ε.app X'
        rw [L.homEquivOfMem_symm_comp_ε, Category.assoc, L.ε.naturality g, Functor.id_map,
          ← Category.assoc, L.homEquivOfMem_symm_comp_ε] }

/-- Additivity of the colocalization endofunctor `L.coloc : C ⥤ C`. -/
noncomputable instance instAdditiveColoc : L.coloc.Additive :=
  have := L.colocAdj.right_adjoint_additive
  Functor.additive_of_iso (P.liftCompιIso L.coloc L.coloc_mem)

/-- Canonical `ℤ`-shift commutation structure on `L.coloc : C ⥤ C`. -/
@[instance_reducible]
noncomputable instance instCommShiftColoc : L.coloc.CommShift ℤ :=
  let := L.colocAdj.rightAdjointCommShift ℤ
  Functor.CommShift.ofIso (P.liftCompιIso L.coloc L.coloc_mem) ℤ

/-- Exactness (`Functor.IsTriangulated`) of the colocalization endofunctor `L.coloc : C ⥤ C`. -/
noncomputable instance instIsTriangulatedColoc : L.coloc.IsTriangulated := by
  let := L.colocAdj.rightAdjointCommShift ℤ
  have : L.colocAdj.CommShift ℤ := L.colocAdj.commShift_of_leftAdjoint ℤ
  have : L.colocLift.IsTriangulated := L.colocAdj.isTriangulated_rightAdjoint
  have : NatTrans.CommShift (P.liftCompιIso L.coloc L.coloc_mem).hom ℤ :=
    Functor.CommShift.ofIso_compatibility (P.liftCompιIso L.coloc L.coloc_mem) ℤ
  exact Functor.isTriangulated_of_iso (P.liftCompιIso L.coloc L.coloc_mem)

include L in
/-- **Verdier quotient equivalence**: in a triangulated category `C`, if `P` admits `L`, then for
any `Q : C ⥤ D` with `[Q.IsLocalization P.trW]`, `P.rightOrthogonal.ι ⋙ Q` is an equivalence. -/
theorem isEquivalence_rightOrthogonal_comp [IsTriangulated C] {D : Type u₂} [Category.{v₂} D]
    (Q : C ⥤ D) [Q.IsLocalization P.trW] :
    (P.rightOrthogonal.ι ⋙ Q).IsEquivalence :=
  ObjectProperty.isEquivalence_ι_comp_of_le_rightOrthogonal Q le_rfl
    fun X ↦ ⟨L.loc.obj X, L.η.app X, L.loc_mem X, L.η_app_mem_trW X⟩

/-- Bundled equivalence `P.rightOrthogonal.FullSubcategory ≌ D` with any Verdier quotient `D`. -/
noncomputable def verdierEquivalence [IsTriangulated C] {D : Type u₂} [Category.{v₂} D]
    (Q : C ⥤ D) [Q.IsLocalization P.trW] :
    P.rightOrthogonal.FullSubcategory ≌ D :=
  have := L.isEquivalence_rightOrthogonal_comp Q
  (P.rightOrthogonal.ι ⋙ Q).asEquivalence

/-- The forward functor of `L.verdierEquivalence Q` is `P.rightOrthogonal.ι ⋙ Q`. -/
@[simp, grind =] lemma verdierEquivalence_functor [IsTriangulated C] {D : Type u₂} [Category.{v₂} D]
    (Q : C ⥤ D) [Q.IsLocalization P.trW] :
    (L.verdierEquivalence Q).functor = P.rightOrthogonal.ι ⋙ Q := rfl
end TriangulatedSubcategory

section Smashing
variable [MonoidalCategory C]
  [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorRight X).CommShift ℤ]
  [IsTensorPretriangulated C]
/-- In a tensor-pretriangulated category, the colocalization and localization of `𝟙_ C` satisfy
`⟨L.coloc.obj (𝟙_ C)⟩ ⊔ ⟨L.loc.obj (𝟙_ C)⟩ = ⊤` in `BousfieldClass C`. -/
theorem bousfieldClass_sup_eq_top {P : ObjectProperty C} (L : BousfieldLocalization P) :
    BousfieldClass.mk (L.coloc.obj (𝟙_ C)) ⊔ BousfieldClass.mk (L.loc.obj (𝟙_ C)) = ⊤ :=
  BousfieldClass.sup_eq_top_of_unit_distTriang (L.distinguished (𝟙_ C))

section IdealSmashing
variable {P : ObjectProperty C} [P.IsThickTensorIdeal] (L : BousfieldLocalization P) [L.IsSmashing]
/-- Tensoring `L.seq (𝟙_ C)` on the right with `X : C` yields a localization sequence on `X`. -/
@[simps coloc loc ε η]
noncomputable def unitTensorSeq (X : C) : BousfieldLocalizationSeq P X where
  coloc := L.coloc.obj (𝟙_ C) ⊗ X
  loc := L.loc.obj (𝟙_ C) ⊗ X
  ε := L.ε.app (𝟙_ C) ▷ X ≫ (λ_ X).hom
  η := (λ_ X).inv ≫ L.η.app (𝟙_ C) ▷ X
  δ := L.δ.app (𝟙_ C) ▷ X ≫ ((tensorRight X).commShiftIso (1 : ℤ)).hom.app (L.coloc.obj (𝟙_ C))
  distinguished := by
    have hT := (tensorRight X).map_distinguished _ (L.distinguished (𝟙_ C))
    exact isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) (λ_ X).symm (Iso.refl _)
        (by dsimp; rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
        (by dsimp; rw [Category.comp_id])
        (by dsimp; rw [Functor.map_id, Category.comp_id, Category.id_comp]))
  coloc_mem := P.prop_tensor_right (L.coloc_mem (𝟙_ C)) X
  loc_mem := L.prop_rightOrthogonal_tensor_loc_unit X

/-- Canonical natural isomorphism `L.loc ≅ tensorLeft (L.loc.obj (𝟙_ C))` for smashing `L`. -/
noncomputable def smashingLocIso : L.loc ≅ tensorLeft (L.loc.obj (𝟙_ C)) :=
  NatIso.ofComponents (fun X ↦ (L.seq X).uniqueLocIso (L.unitTensorSeq X)) fun {X Y} f ↦ by
    apply (L.bijective_precomp_η X (L.prop_rightOrthogonal_tensor_loc_unit Y)).1
    let uX : L.loc.obj X ⟶ L.loc.obj (𝟙_ C) ⊗ X := (L.seq X).locMap (L.unitTensorSeq X) (𝟙 X)
    let uY : L.loc.obj Y ⟶ L.loc.obj (𝟙_ C) ⊗ Y := (L.seq Y).locMap (L.unitTensorSeq Y) (𝟙 Y)
    have h₁ : L.η.app X ≫ uX = (λ_ X).inv ≫ L.η.app (𝟙_ C) ▷ X :=
      ((L.seq X).η_comp_locMap (L.unitTensorSeq X) (𝟙 X)).trans (Category.id_comp _)
    have h₂ : L.η.app Y ≫ uY = (λ_ Y).inv ≫ L.η.app (𝟙_ C) ▷ Y :=
      ((L.seq Y).η_comp_locMap (L.unitTensorSeq Y) (𝟙 Y)).trans (Category.id_comp _)
    have hnat : f ≫ L.η.app Y = L.η.app X ≫ L.loc.map f := L.η.naturality f
    have hunitor : f ≫ (λ_ Y).inv = (λ_ X).inv ≫ 𝟙_ C ◁ f := by
      rw [← cancel_mono (λ_ Y).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    change L.η.app X ≫ L.loc.map f ≫ uY = L.η.app X ≫ uX ≫ L.loc.obj (𝟙_ C) ◁ f
    rw [← Category.assoc, ← hnat, Category.assoc, h₂, ← Category.assoc, hunitor,
      ← Category.assoc (L.η.app X), h₁, Category.assoc, Category.assoc, whisker_exchange]

/-- Component of `L.smashingLocIso` at `X : C`. -/
@[simp, grind =] lemma smashingLocIso_app (X : C) :
    L.smashingLocIso.app X = (L.seq X).uniqueLocIso (L.unitTensorSeq X) := rfl

/-- Canonical natural isomorphism `L.coloc ≅ tensorLeft (L.coloc.obj (𝟙_ C))` for smashing `L`. -/
noncomputable def smashingColocIso : L.coloc ≅ tensorLeft (L.coloc.obj (𝟙_ C)) :=
  NatIso.ofComponents (fun X ↦ (L.seq X).uniqueColocIso (L.unitTensorSeq X)) fun {X Y} f ↦ by
    apply ((L.unitTensorSeq Y).bijective_postcomp_ε (L.coloc_mem X)).1
    let cX : L.coloc.obj X ⟶ L.coloc.obj (𝟙_ C) ⊗ X :=
      (L.seq X).colocMap (L.unitTensorSeq X) (𝟙 X)
    let cY : L.coloc.obj Y ⟶ L.coloc.obj (𝟙_ C) ⊗ Y :=
      (L.seq Y).colocMap (L.unitTensorSeq Y) (𝟙 Y)
    have h₁ : cX ≫ (L.ε.app (𝟙_ C) ▷ X ≫ (λ_ X).hom) = L.ε.app X :=
      ((L.seq X).colocMap_comp_ε (L.unitTensorSeq X) (𝟙 X)).trans (Category.comp_id _)
    have h₂ : cY ≫ (L.ε.app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom) = L.ε.app Y :=
      ((L.seq Y).colocMap_comp_ε (L.unitTensorSeq Y) (𝟙 Y)).trans (Category.comp_id _)
    have hnat : L.coloc.map f ≫ L.ε.app Y = L.ε.app X ≫ f := L.ε.naturality f
    have hexch : (L.ε.app (𝟙_ C) ▷ X ≫ (λ_ X).hom) ≫ f =
        L.coloc.obj (𝟙_ C) ◁ f ≫ (L.ε.app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom) := by
      have hw : (L.ε.app (𝟙_ C) : L.coloc.obj (𝟙_ C) ⟶ 𝟙_ C) ▷ X ≫ 𝟙_ C ◁ f =
          L.coloc.obj (𝟙_ C) ◁ f ≫ L.ε.app (𝟙_ C) ▷ Y :=
        (whisker_exchange (L.ε.app (𝟙_ C)) f).symm
      rw [Category.assoc, ← leftUnitor_naturality f, ← Category.assoc, hw, Category.assoc]
    change (L.coloc.map f ≫ cY) ≫ (L.ε.app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom) =
      (cX ≫ L.coloc.obj (𝟙_ C) ◁ f) ≫ (L.ε.app (𝟙_ C) ▷ Y ≫ (λ_ Y).hom)
    rw [Category.assoc, h₂, hnat, ← h₁, Category.assoc, hexch, ← Category.assoc]

/-- Component of `L.smashingColocIso` at `X : C`. -/
@[simp, grind =] lemma smashingColocIso_app (X : C) :
    L.smashingColocIso.app X = (L.seq X).uniqueColocIso (L.unitTensorSeq X) := rfl

/-- In a braided tensor-pretriangulated category,
`L.coloc.obj (𝟙_ C) ⊗ L.loc.obj (𝟙_ C)` is a zero object. -/
theorem isZero_coloc_unit_tensor_loc_unit [BraidedCategory C] :
    IsZero (L.coloc.obj (𝟙_ C) ⊗ L.loc.obj (𝟙_ C)) :=
  ((L.isZero_loc_coloc (𝟙_ C)).of_iso (L.smashingLocIso.app (L.coloc.obj (𝟙_ C))).symm).of_iso
    (β_ (L.loc.obj (𝟙_ C)) (L.coloc.obj (𝟙_ C))).symm

/-- For smashing `L`, the acyclicity class `P` equals `tensorAcyclic (L.loc.obj (𝟙_ C))`. -/
theorem eq_tensorAcyclic_loc_unit : P = tensorAcyclic (L.loc.obj (𝟙_ C)) := by
  ext X
  rw [L.prop_iff_isZero_loc X, tensorAcyclic_iff]
  exact (L.smashingLocIso.app X).isZero_iff

/-- Orthogonal idempotent splitting of `𝟙_ C` in `BousfieldClass C` for smashing `L`. -/
theorem bousfieldClass_orthogonal_idempotents [BraidedCategory C] :
    (BousfieldClass.mk (L.coloc.obj (𝟙_ C))).tensor (BousfieldClass.mk (L.loc.obj (𝟙_ C))) = ⊥ ∧
      (BousfieldClass.mk (L.coloc.obj (𝟙_ C))).tensor (BousfieldClass.mk (L.coloc.obj (𝟙_ C))) =
        BousfieldClass.mk (L.coloc.obj (𝟙_ C)) ∧
      (BousfieldClass.mk (L.loc.obj (𝟙_ C))).tensor (BousfieldClass.mk (L.loc.obj (𝟙_ C))) =
        BousfieldClass.mk (L.loc.obj (𝟙_ C)) :=
  BousfieldClass.orthogonal_idempotents_of_unit_distTriang (L.distinguished (𝟙_ C))
    L.isZero_coloc_unit_tensor_loc_unit
end IdealSmashing
end Smashing
end BousfieldLocalization
end FunctorialProperties

end CategoryTheory
