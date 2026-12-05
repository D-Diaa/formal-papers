module

public import PaperLib.CategoryTheory.Monad.Finitary
public import PaperLib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape

/-!
# Infinitary and Finitary Lawvere Theories, Models, and Linton's Semantics

Formalization of infinitary (`Type w`-indexed) and finitary Lawvere theories, categories of
models in arbitrary categories, power-object extensionality, limit creation and conservativity of
underlying-object evaluation, the Kleisli Lawvere theory of a monad on `Type u`, Linton's
equivalence with Eilenberg–Moore algebras, and finitariness vs. finite support.

## Main declarations

- `PaperLib.CategoryTheory.LawvereTheory`, `power`, `powerMap`, `powerProj`, `powerRestrict`:
  infinitary Lawvere theories and power morphisms.
- `PaperLib.CategoryTheory.LawvereTheory.IsModel`, `Model`, `evalObj`, `Model.postcompose`,
  `Model.postcomposeCompEvalObj`: models, full subcategory, evaluation, and postcomposition.
- `PaperLib.CategoryTheory.LawvereTheory.natTrans_ext_of_power`, `model_hom_ext`,
  `instFaithfulEvalObj`, `isIso_model_hom_iff`, `instReflectsIsomorphismsEvalObj`,
  `instIsClosedUnderLimitsOfShapeIsModel`, `instReflectsLimitsOfShapeEvalObj`,
  `instCreatesLimitsOfShapeEvalObj`, `createsLimitsOfSizeEvalObjOfHasProducts`,
  `isModel_of_preserves_power`: determination on powers, conservativity, limit creation, and
  power-preservation criterion.
- `PaperLib.CategoryTheory.LawvereTheory.finSubsetsHomDiagram`, `finitaryComparison`, `IsFinitary`,
  `isFinitary_iff_forall_exists_finset`: filtered-colimit finitariness.
- `PaperLib.CategoryTheory.Monad.kleisliLawvereObj`, `toLawvereTheory`, `lawvereModelEquivAlgebra`,
  `isFinitary_toLawvereTheory_iff`, `isFinitary_toLawvereTheory_iff_preservesFilteredColimits`,
  `isFinitary_toLawvereTheory_id`, `isFinitary_toLawvereTheory_writerTypeMonad`,
  `not_isFinitary_toLawvereTheory_setTypeMonad`, `exists_isModel_writerTypeMonad`,
  `exists_not_isModel_writerTypeMonad`: Kleisli theory, Linton's equivalence, finitariness, and
  witnesses.

## References

- F. W. Lawvere, *Functorial Semantics of Algebraic Theories*, PNAS 50 (1963), 869–872.
- F. E. J. Linton, *Some Aspects of Equational Categories*, Conf. Categorical Algebra (1966), 84–94.
- F. E. J. Linton, *An outline of functorial semantics*, LNM 80 (1969), 7–52.
- M. Hyland and J. Power, *The Category Theoretic Understanding of Universal Algebra: Lawvere
  Theories and Monads*, ENTCS 172 (2007), 437–458.
- J. Adámek, J. Rosický, and E. M. Vitale, *Algebraic Theories*, Cambridge Univ. Press, 2010.
- F. Borceux, *Handbook of Categorical Algebra*, Vol. 2, Cambridge Univ. Press, 1994.
-/

public section

open CategoryTheory Limits Opposite

namespace PaperLib.CategoryTheory
universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section TheoryAndModels
/-- An infinitary (`Type w`-indexed) Lawvere theory consists of a category `L` with all
`Type w`-indexed categorical products and a distinguished generating object `distinguished` such
that every object of `L` is isomorphic to a `Type w`-indexed power `∏ᶜ fun _ : I ↦ distinguished`.
-/
structure LawvereTheory where
  /-- The underlying category of the Lawvere theory. -/
  L : Type u
  /-- The category structure on `L`. -/
  [cat : Category.{v} L]
  /-- `L` admits all `Type w`-indexed categorical products. -/
  [hasProducts : Limits.HasProducts.{w} L]
  /-- The distinguished generating object of the Lawvere theory. -/
  distinguished : L
  /-- Every object of `L` is isomorphic to a `Type w`-indexed power of `distinguished`. -/
  exists_iso_pi : ∀ Y : L, ∃ I : Type w, Nonempty (Y ≅ ∏ᶜ fun _ : I ↦ distinguished)

namespace LawvereTheory
attribute [instance] LawvereTheory.cat LawvereTheory.hasProducts
/-- Every Lawvere theory has finite products inherited from `Type w`-indexed products. -/
instance instHasFiniteProducts (T : LawvereTheory.{w, v, u}) : Limits.HasFiniteProducts T.L :=
  Limits.hasFiniteProducts_of_hasProducts.{w} T.L
variable (T : LawvereTheory.{w, v, u})

/-- The `I`-fold cartesian power `∏ᶜ fun _ : I ↦ T.distinguished` in `T.L`. -/
noncomputable abbrev power (I : Type w) : T.L := ∏ᶜ fun _ : I ↦ T.distinguished

/-- Definitional unfolding of `LawvereTheory.power`. -/
lemma power_def (I : Type w) : T.power I = ∏ᶜ fun _ : I ↦ T.distinguished := rfl

/-- Canonical isomorphism between `T.power I` and `T.distinguished` when `I` is unique. -/
@[expose] noncomputable def powerIsoSelf (I : Type w) [Unique I] : T.power I ≅ T.distinguished :=
  Limits.productUniqueIso (fun _ : I ↦ T.distinguished)

/-- Forward morphism of `powerIsoSelf` is the projection at `default`. -/
@[simp, grind =] lemma powerIsoSelf_hom (I : Type w) [Unique I] :
    (T.powerIsoSelf I).hom = Limits.Pi.π (fun _ : I ↦ T.distinguished) default := rfl

/-- Inverse morphism of `powerIsoSelf` composed with projection at `i` is the identity. -/
@[reassoc (attr := simp), grind =] lemma powerIsoSelf_inv_comp_π (I : Type w) [Unique I] (i : I) :
    (T.powerIsoSelf I).inv ≫ Limits.Pi.π (fun _ : I ↦ T.distinguished) i = 𝟙 T.distinguished := by
  rw [powerIsoSelf, Limits.productUniqueIso_inv_π]; simp

/-- Structural morphism `T.power I ⟶ T.power J` induced by reindexing along `f : J → I`. -/
@[expose] noncomputable def powerMap {I J : Type w} (f : J → I) : T.power I ⟶ T.power J :=
  Limits.Pi.map' f (fun _ ↦ 𝟙 T.distinguished)

/-- Definitional unfolding of `LawvereTheory.powerMap`. -/
lemma powerMap_def {I J : Type w} (f : J → I) :
    T.powerMap f = Limits.Pi.map' f (fun _ ↦ 𝟙 T.distinguished) := rfl

/-- Projecting from `T.powerMap f` at `j` agrees with projecting from `T.power I` at `f j`. -/
@[reassoc (attr := simp), grind =] lemma powerMap_comp_π {I J : Type w} (f : J → I) (j : J) :
    T.powerMap f ≫ Limits.Pi.π (fun _ : J ↦ T.distinguished) j =
      Limits.Pi.π (fun _ : I ↦ T.distinguished) (f j) := by simp [powerMap]

/-- `powerMap id` is the identity on `T.power I`. -/
@[simp, grind =] lemma powerMap_id (I : Type w) :
    T.powerMap (id : I → I) = 𝟙 (T.power I) := by ext i; simp

/-- Composition of reindexing maps `powerMap` is contravariantly functorial. -/
@[simp, grind =] lemma powerMap_comp {I J K : Type w} (f : J → I) (g : K → J) :
    T.powerMap f ≫ T.powerMap g = T.powerMap (f ∘ g) := by ext k; simp

/-- Canonical projection `T.power I ⟶ T.power E` onto a finite subset `E : Finset I`. -/
@[expose] noncomputable def powerProj {I : Type w} (E : Finset I) : T.power I ⟶ T.power E :=
  T.powerMap (Subtype.val : E → I)

/-- Definitional unfolding of `LawvereTheory.powerProj`. -/
lemma powerProj_def {I : Type w} (E : Finset I) :
    T.powerProj E = T.powerMap (Subtype.val : E → I) := rfl

/-- Projecting from `T.powerProj E` at `e : E` recovers the projection at `e.1`. -/
@[reassoc (attr := simp), grind =] lemma powerProj_comp_π {I : Type w} (E : Finset I) (e : E) :
    T.powerProj E ≫ Limits.Pi.π (fun _ : E ↦ T.distinguished) e =
      Limits.Pi.π (fun _ : I ↦ T.distinguished) e.1 := by simp [powerProj]

/-- Canonical restriction `T.power E₂ ⟶ T.power E₁` induced by `E₁ ⊆ E₂`. -/
@[expose] noncomputable def powerRestrict {I : Type w} {E₁ E₂ : Finset I} (h : E₁ ⊆ E₂) :
    T.power E₂ ⟶ T.power E₁ := T.powerMap (Set.inclusion h)

/-- Definitional unfolding of `LawvereTheory.powerRestrict`. -/
lemma powerRestrict_def {I : Type w} {E₁ E₂ : Finset I} (h : E₁ ⊆ E₂) :
    T.powerRestrict h = T.powerMap (Set.inclusion h) := rfl

/-- Projecting from `T.powerRestrict h` at `e : E₁` recovers `Set.inclusion h e`. -/
@[reassoc (attr := simp), grind =] lemma powerRestrict_comp_π {I : Type w} {E₁ E₂ : Finset I}
    (h : E₁ ⊆ E₂) (e : E₁) :
    T.powerRestrict h ≫ Limits.Pi.π (fun _ : E₁ ↦ T.distinguished) e =
      Limits.Pi.π (fun _ : E₂ ↦ T.distinguished) (Set.inclusion h e) := by simp [powerRestrict]

/-- `powerProj` is compatible with `powerRestrict` under inclusions `E₁ ⊆ E₂`. -/
@[reassoc (attr := simp), grind =] lemma powerProj_comp_powerRestrict {I : Type w}
    {E₁ E₂ : Finset I} (h : E₁ ⊆ E₂) :
    T.powerProj E₂ ≫ T.powerRestrict h = T.powerProj E₁ := by ext e; simp

/-- `powerRestrict` of a reflexive inclusion is the identity. -/
@[simp, grind =] lemma powerRestrict_refl {I : Type w} (E : Finset I) (h : E ⊆ E) :
    T.powerRestrict h = 𝟙 (T.power E) := by ext e; simp

/-- Composition of `powerRestrict` maps along nested inclusions `E₁ ⊆ E₂ ⊆ E₃`. -/
@[reassoc (attr := simp), grind =] lemma powerRestrict_comp_powerRestrict {I : Type w}
    {E₁ E₂ E₃ : Finset I} (h₂₃ : E₂ ⊆ E₃) (h₁₂ : E₁ ⊆ E₂) :
    T.powerRestrict h₂₃ ≫ T.powerRestrict h₁₂ = T.powerRestrict (h₁₂.trans h₂₃) := by ext e; simp

/-- Every `T.powerProj E : T.power I ⟶ T.power E` is right-cancellable into `T.distinguished`. -/
theorem powerProj_right_cancel {I : Type w} {E : Finset I}
    {ψ₁ ψ₂ : T.power E ⟶ T.distinguished}
    (h : T.powerProj E ≫ ψ₁ = T.powerProj E ≫ ψ₂) : ψ₁ = ψ₂ := by
  classical
  let s : T.power E ⟶ T.power I :=
    Limits.Pi.lift fun i : I ↦
      if hi : i ∈ E then Limits.Pi.π (fun _ : E ↦ T.distinguished) ⟨i, hi⟩ else ψ₁
  have hs : s ≫ T.powerProj E = 𝟙 (T.power E) := by
    ext e; simp only [Category.assoc, powerProj_comp_π, Limits.Pi.lift_comp_π, s]
    split_ifs with hmem
    · simp
    · exact absurd e.2 hmem
  calc
    ψ₁ = (s ≫ T.powerProj E) ≫ ψ₁ := by rw [hs, Category.id_comp]
    _ = s ≫ (T.powerProj E ≫ ψ₂) := by rw [Category.assoc, h]
    _ = ψ₂ := by rw [← Category.assoc, hs, Category.id_comp]

section Models

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]
variable (B : Type u₃) [Category.{v₃} B]

/-- The object property on `T.L ⥤ C` of functors preserving all `Type w`-indexed products. -/
@[expose] def IsModel : ObjectProperty (T.L ⥤ C) :=
  fun M ↦ ∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) M

/-- Definitional unfolding of `LawvereTheory.IsModel`. -/
lemma isModel_def (M : T.L ⥤ C) :
    T.IsModel C M = ∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) M := rfl

/-- Characterization of `LawvereTheory.IsModel`. -/
@[grind =] lemma isModel_iff (M : T.L ⥤ C) :
    T.IsModel C M ↔ ∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) M := Iff.rfl

variable {T C D} in
/-- Naturally isomorphic functors `F ≅ G` satisfy `T.IsModel C` simultaneously. -/
lemma isModel_congr {F G : T.L ⥤ C} (α : F ≅ G) : T.IsModel C F ↔ T.IsModel C G :=
  forall_congr' fun _ ↦
    ⟨fun h ↦ let _ := h; Limits.preservesLimitsOfShape_of_natIso α,
     fun h ↦ let _ := h; Limits.preservesLimitsOfShape_of_natIso α.symm⟩

/-- `T.IsModel C` is closed under natural isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsModel : (T.IsModel C).IsClosedUnderIsomorphisms where
  of_iso α hF := (isModel_congr α).mp hF

variable {T C D} in
/-- Postcomposing a model `F : T.L ⥤ C` with a product-preserving functor `G : C ⥤ D` gives a
model in `D`. -/
lemma IsModel.comp_of_preservesProducts {F : T.L ⥤ C} (hF : T.IsModel C F) (G : C ⥤ D)
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) G] : T.IsModel D (F ⋙ G) := fun I ↦
  let _ : Limits.PreservesLimitsOfShape (Discrete I) F := hF I
  inferInstance

variable {T C D} in
/-- If `G : C ⥤ D` reflects `Type w`-indexed products and `F ⋙ G` is a model, then `F` is a model.
-/
lemma IsModel.of_comp_of_reflectsProducts {F : T.L ⥤ C} (G : C ⥤ D)
    [∀ I : Type w, Limits.ReflectsLimitsOfShape (Discrete I) G]
    (hFG : T.IsModel D (F ⋙ G)) : T.IsModel C F := fun I ↦
  let _ : Limits.PreservesLimitsOfShape (Discrete I) (F ⋙ G) := hFG I
  Limits.preservesLimitsOfShape_of_reflects_of_preserves F G

variable {T C} in
/-- Every model `F : T.L ⥤ C` preserves finite products. -/
lemma IsModel.preservesFiniteProducts {F : T.L ⥤ C} (hF : T.IsModel C F) :
    Limits.PreservesFiniteProducts F where
  preserves n :=
    let _ : Limits.PreservesLimitsOfShape (Discrete (ULift.{w} (Fin n))) F := hF _
    Limits.preservesLimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.ulift.{w, 0} : ULift.{w} (Fin n) ≃ Fin n)) F

/-- The category of `C`-models of `T`, realized as `(T.IsModel C).FullSubcategory`. -/
abbrev Model : Type (max u u₁ v v₁) := (T.IsModel C).FullSubcategory

namespace Model

variable {T C D B}

/-- Every bundled model `M : T.Model C` preserves `I`-indexed products for all `I : Type w`. -/
instance instPreservesLimitsOfShape (M : T.Model C) {I : Type w} :
    Limits.PreservesLimitsOfShape (Discrete I) M.obj := M.property I

/-- Every bundled model `M : T.Model C` preserves finite products. -/
instance instPreservesFiniteProducts (M : T.Model C) :
    Limits.PreservesFiniteProducts M.obj := M.property.preservesFiniteProducts

/-- Postcomposition `T.Model C ⥤ T.Model D` along a product-preserving functor `G : C ⥤ D`. -/
@[expose, simps!] def postcompose (G : C ⥤ D)
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) G] : T.Model C ⥤ T.Model D :=
  (T.IsModel D).lift ((T.IsModel C).ι ⋙ (Functor.whiskeringRight T.L C D).obj G)
    (fun M ↦ M.property.comp_of_preservesProducts G)

/-- Definitional unfolding of `LawvereTheory.Model.postcompose`. -/
lemma postcompose_def (G : C ⥤ D)
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) G] :
    postcompose G = (T.IsModel D).lift
      ((T.IsModel C).ι ⋙ (Functor.whiskeringRight T.L C D).obj G)
      (fun M ↦ M.property.comp_of_preservesProducts G) := rfl

variable (T C) in
/-- Postcomposing models with `𝟭 C` is naturally isomorphic to `𝟭 (T.Model C)`. -/
@[expose, simps!] def postcomposeIdIso : postcompose (T := T) (𝟭 C) ≅ 𝟭 (T.Model C) :=
  NatIso.ofComponents (fun M ↦ (T.IsModel C).isoMk (Functor.rightUnitor M.obj))
    (fun _ ↦ (T.IsModel C).hom_ext (NatTrans.ext (funext fun _ ↦ by simp [postcompose])))

/-- Postcomposing models with `G₁ ⋙ G₂` is isomorphic to `postcompose G₁ ⋙ postcompose G₂`. -/
@[expose, simps!] def postcomposeCompIso (G₁ : C ⥤ D) (G₂ : D ⥤ B)
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) G₁]
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) G₂]
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) (G₁ ⋙ G₂)] :
    postcompose (T := T) (G₁ ⋙ G₂) ≅ postcompose G₁ ⋙ postcompose G₂ :=
  NatIso.ofComponents (fun M ↦ (T.IsModel B).isoMk (Functor.associator M.obj G₁ G₂).symm)
    (fun _ ↦ (T.IsModel B).hom_ext (NatTrans.ext (funext fun _ ↦ by simp [postcompose])))

end Model

/-- Underlying-object evaluation functor `T.Model C ⥤ C`, sending `M` to
`M.obj.obj T.distinguished`. -/
abbrev evalObj : T.Model C ⥤ C := (T.IsModel C).ι ⋙ (evaluation T.L C).obj T.distinguished

/-- Definitional unfolding of `LawvereTheory.evalObj`. -/
lemma evalObj_def :
    T.evalObj C = (T.IsModel C).ι ⋙ (evaluation T.L C).obj T.distinguished := rfl

/-- Object action of `T.evalObj C`. -/
@[grind =] lemma evalObj_obj (M : T.Model C) :
    (T.evalObj C).obj M = M.obj.obj T.distinguished := rfl

/-- Morphism action of `T.evalObj C`. -/
@[grind =] lemma evalObj_map {M₁ M₂ : T.Model C} (f : M₁ ⟶ M₂) :
    (T.evalObj C).map f = f.hom.app T.distinguished := rfl

variable {T C D} in
/-- Postcomposition of models commutes strictly with underlying-object evaluation. -/
@[expose] def Model.postcomposeCompEvalObj (G : C ⥤ D)
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) G] :
    Model.postcompose (T := T) G ⋙ T.evalObj D ≅ T.evalObj C ⋙ G := Iso.refl _

variable {T C}

/-- Two natural transformations between `F G : T.L ⥤ C` coincide iff they agree on all powers
`T.power I` (`I : Type w`). -/
theorem natTrans_ext_of_power {F G : T.L ⥤ C} {α β : F ⟶ G}
    (h : ∀ I : Type w, α.app (T.power I) = β.app (T.power I)) : α = β := by
  ext Y; obtain ⟨I, ⟨e⟩⟩ := T.exists_iso_pi Y; rw [← cancel_mono (G.map e.hom)]
  calc
    α.app Y ≫ G.map e.hom = F.map e.hom ≫ α.app (T.power I) := (α.naturality e.hom).symm
    _ = F.map e.hom ≫ β.app (T.power I) := by rw [h I]
    _ = β.app Y ≫ G.map e.hom := β.naturality e.hom

/-- If `G : T.L ⥤ C` preserves `Type w`-indexed products and `α, β : F ⟶ G` agree at
`T.distinguished`, then they agree at every power `T.power I`. -/
lemma natTrans_app_eq_of_app_distinguished {F G : T.L ⥤ C}
    [∀ I : Type w, Limits.PreservesLimitsOfShape (Discrete I) G]
    {α β : F ⟶ G} (hD : α.app T.distinguished = β.app T.distinguished) (I : Type w) :
    α.app (T.power I) = β.app (T.power I) := by
  let hl := Limits.isLimitFanMkObjOfIsLimit G (fun _ : I ↦ T.distinguished) _
    (Limits.productIsProduct _)
  refine hl.hom_ext fun ⟨i⟩ ↦ ?_; dsimp
  have hα : α.app (T.power I) ≫ G.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
      F.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫ α.app T.distinguished :=
    (α.naturality _).symm
  have hβ : β.app (T.power I) ≫ G.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
      F.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫ β.app T.distinguished :=
    (β.naturality _).symm
  rw [hα, hβ, hD]

/-- Model morphism extensionality: `f = g` whenever
`f.hom.app T.distinguished = g.hom.app T.distinguished`. -/
theorem model_hom_ext {M₁ M₂ : T.Model C} {f g : M₁ ⟶ M₂}
    (h : f.hom.app T.distinguished = g.hom.app T.distinguished) : f = g :=
  (T.IsModel C).hom_ext (natTrans_ext_of_power fun I ↦ natTrans_app_eq_of_app_distinguished h I)

/-- The underlying-object evaluation functor `T.evalObj C : T.Model C ⥤ C` is faithful. -/
instance instFaithfulEvalObj : (T.evalObj C).Faithful where map_injective h := model_hom_ext h

private lemma isIso_powerApp {M₁ M₂ : T.Model C} (f : M₁ ⟶ M₂)
    (hf : IsIso (f.hom.app T.distinguished)) (I : Type w) :
    IsIso (f.hom.app (T.power I)) := by
  let h₁ := Limits.isLimitFanMkObjOfIsLimit M₁.obj (fun _ : I ↦ T.distinguished) _
    (Limits.productIsProduct _)
  let h₂ := Limits.isLimitFanMkObjOfIsLimit M₂.obj (fun _ : I ↦ T.distinguished) _
    (Limits.productIsProduct _)
  let invApp : M₂.obj.obj (T.power I) ⟶ M₁.obj.obj (T.power I) :=
    h₁.lift (Limits.Fan.mk (M₂.obj.obj (T.power I)) fun i ↦
      M₂.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫
        inv (f.hom.app T.distinguished))
  refine ⟨⟨invApp, ?_, ?_⟩⟩
  · refine h₁.hom_ext fun ⟨i⟩ ↦ ?_; dsimp
    have hfac : invApp ≫ M₁.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
        M₂.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫
          inv (f.hom.app T.distinguished) := h₁.fac _ ⟨i⟩
    have hnat : f.hom.app (T.power I) ≫
          M₂.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
        M₁.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫
          f.hom.app T.distinguished := (f.hom.naturality _).symm
    rw [Category.id_comp, Category.assoc, hfac, reassoc_of% hnat, IsIso.hom_inv_id,
      Category.comp_id]
  · refine h₂.hom_ext fun ⟨i⟩ ↦ ?_; dsimp
    have hfac : invApp ≫ M₁.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
        M₂.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫
          inv (f.hom.app T.distinguished) := h₁.fac _ ⟨i⟩
    have hnat : M₁.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫
          f.hom.app T.distinguished =
        f.hom.app (T.power I) ≫ M₂.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) :=
      f.hom.naturality _
    rw [Category.id_comp, Category.assoc, ← hnat, reassoc_of% hfac, IsIso.inv_hom_id,
      Category.comp_id]

/-- A model morphism `f : M₁ ⟶ M₂` is an isomorphism iff `(T.evalObj C).map f` is. -/
theorem isIso_model_hom_iff {M₁ M₂ : T.Model C} (f : M₁ ⟶ M₂) :
    IsIso f ↔ IsIso ((T.evalObj C).map f) := by
  refine ⟨fun _ ↦ inferInstance, fun hf ↦ ?_⟩
  rw [← (T.IsModel C).isIso_hom_iff]
  have (Y : T.L) : IsIso (f.hom.app Y) := by
    obtain ⟨I, ⟨e⟩⟩ := T.exists_iso_pi Y
    have hPow : IsIso (f.hom.app (T.power I)) := isIso_powerApp f hf I
    have hnat : f.hom.app Y ≫ M₂.obj.map e.hom = M₁.obj.map e.hom ≫ f.hom.app (T.power I) :=
      (f.hom.naturality e.hom).symm
    have heq : f.hom.app Y = M₁.obj.map e.hom ≫ f.hom.app (T.power I) ≫ M₂.obj.map e.inv := by
      rw [← reassoc_of% hnat, ← M₂.obj.map_comp, e.hom_inv_id, M₂.obj.map_id, Category.comp_id]
    rw [heq]; infer_instance
  exact NatIso.isIso_of_isIso_app f.hom

/-- The underlying-object evaluation functor `T.evalObj C : T.Model C ⥤ C` is conservative. -/
instance instReflectsIsomorphismsEvalObj : (T.evalObj C).ReflectsIsomorphisms where
  reflects f hf := (isIso_model_hom_iff f).mpr hf

section LimitsAndCriterion

private noncomputable def isLimitPointwiseProductCone {K : Type u₂} [Category.{v₂} K]
    {I : Type w} {f : I → T.L}
    {c : Limits.Cone (Discrete.functor f)} (hc : Limits.IsLimit c)
    {G : T.L ⥤ C} {p : LimitPresentation K G}
    [∀ Y : T.L, Limits.PreservesLimit p.diag ((evaluation T.L C).obj Y)]
    (hp : ∀ k : K, Limits.PreservesLimit (Discrete.functor f) (p.diag.obj k)) :
    Limits.IsLimit (G.mapCone c) := by
  have hp_eval (Y : T.L) := Limits.isLimitOfPreserves ((evaluation T.L C).obj Y) p.isLimit
  let coneOfK (s : Limits.Cone (Discrete.functor f ⋙ G)) (k : K) :
      Limits.Cone (Discrete.functor f ⋙ p.diag.obj k) :=
    { pt := s.pt
      π :=
        { app := fun ⟨i⟩ ↦ s.π.app ⟨i⟩ ≫ (p.π.app k).app (f i)
          naturality := fun ⟨i⟩ ⟨j⟩ u ↦ by
            obtain rfl : i = j := Discrete.eq_of_hom u
            obtain rfl : u = 𝟙 _ := Subsingleton.elim _ _; simp } }
  let liftK (s : Limits.Cone (Discrete.functor f ⋙ G)) (k : K) :=
    (Limits.isLimitOfPreserves (p.diag.obj k) hc).lift (coneOfK s k)
  have hfacK (s : Limits.Cone (Discrete.functor f ⋙ G)) (k : K) (i : I) :
      liftK s k ≫ (p.diag.obj k).map (c.π.app ⟨i⟩) = s.π.app ⟨i⟩ ≫ (p.π.app k).app (f i) :=
    (Limits.isLimitOfPreserves (p.diag.obj k) hc).fac (coneOfK s k) ⟨i⟩
  let coneDiag (s : Limits.Cone (Discrete.functor f ⋙ G)) :
      Limits.Cone (p.diag ⋙ (evaluation T.L C).obj c.pt) :=
    { pt := s.pt
      π :=
        { app := fun k ↦ liftK s k
          naturality := fun k₁ k₂ u ↦ by
            dsimp
            refine (Limits.isLimitOfPreserves (p.diag.obj k₂) hc).hom_ext fun ⟨i⟩ ↦ ?_; dsimp
            have hnat : (p.diag.map u).app c.pt ≫ (p.diag.obj k₂).map (c.π.app ⟨i⟩) =
                (p.diag.obj k₁).map (c.π.app ⟨i⟩) ≫ (p.diag.map u).app (f i) :=
              ((p.diag.map u).naturality (c.π.app ⟨i⟩)).symm
            have hpnat : (p.π.app k₁).app (f i) ≫ (p.diag.map u).app (f i) =
                (p.π.app k₂).app (f i) := by simpa using congr_app (p.cone.w u) (f i)
            rw [Category.id_comp, Category.assoc, hnat, ← Category.assoc, hfacK s k₁ i,
              Category.assoc, hpnat, hfacK s k₂ i] } }
  refine { lift := fun s ↦ (hp_eval c.pt).lift (coneDiag s), fac := fun s ⟨i⟩ ↦ ?_, uniq := ?_ }
  · refine (hp_eval (f i)).hom_ext fun k ↦ ?_; dsimp
    have hnat : G.map (c.π.app ⟨i⟩) ≫ (p.π.app k).app (f i) =
        (p.π.app k).app c.pt ≫ (p.diag.obj k).map (c.π.app ⟨i⟩) :=
      (p.π.app k).naturality (c.π.app ⟨i⟩)
    have hfe : (hp_eval c.pt).lift (coneDiag s) ≫ (p.π.app k).app c.pt = liftK s k :=
      (hp_eval c.pt).fac (coneDiag s) k
    rw [Category.assoc, hnat, ← Category.assoc, hfe, hfacK s k i]
  · intro s m hm
    refine (hp_eval c.pt).hom_ext fun k ↦ ?_; dsimp
    have hfe : (hp_eval c.pt).lift (coneDiag s) ≫ (p.π.app k).app c.pt = liftK s k :=
      (hp_eval c.pt).fac (coneDiag s) k
    rw [hfe]
    refine (Limits.isLimitOfPreserves (p.diag.obj k) hc).hom_ext fun ⟨i⟩ ↦ ?_; dsimp
    have hnat : (p.π.app k).app c.pt ≫ (p.diag.obj k).map (c.π.app ⟨i⟩) =
        G.map (c.π.app ⟨i⟩) ≫ (p.π.app k).app (f i) :=
      ((p.π.app k).naturality (c.π.app ⟨i⟩)).symm
    have hmi : m ≫ G.map (c.π.app ⟨i⟩) = s.π.app ⟨i⟩ := hm ⟨i⟩
    rw [hfacK s k i, Category.assoc, hnat, ← Category.assoc, hmi]

/-- For every limit shape `K` admitted by `C`, `T.IsModel C` is closed under limits of shape `K`.
-/
instance instIsClosedUnderLimitsOfShapeIsModel {K : Type u₂} [Category.{v₂} K]
    [Limits.HasLimitsOfShape K C] : (T.IsModel C).IsClosedUnderLimitsOfShape K where
  limitsOfShape_le := by
    rintro G ⟨p⟩ I
    have (f : I → T.L) : Limits.PreservesLimit (Discrete.functor f) G :=
      ⟨fun {c} hc ↦ by
        have hdiag (k : K) : Limits.PreservesLimit (Discrete.functor f) (p.diag.obj k) :=
          let _ : Limits.PreservesLimitsOfShape (Discrete I) (p.diag.obj k) := p.prop_diag_obj k I
          inferInstance
        exact ⟨isLimitPointwiseProductCone hc hdiag⟩⟩
    exact Limits.preservesLimitsOfShape_of_discrete G

/-- The full subcategory `T.Model C` inherits limits of any shape `K` admitted by `C`. -/
instance instHasLimitsOfShapeModel {K : Type u₂} [Category.{v₂} K]
    [Limits.HasLimitsOfShape K C] : Limits.HasLimitsOfShape K (T.Model C) := inferInstance

/-- Unconditionally, `T.evalObj C : T.Model C ⥤ C` reflects limits of every shape `K`. -/
instance instReflectsLimitsOfShapeEvalObj {K : Type u₂} [Category.{v₂} K] :
    Limits.ReflectsLimitsOfShape K (T.evalObj C) where
  reflectsLimit {D} :=
    { reflects := fun {c} hc ↦ ⟨by
        refine Limits.isLimitOfReflects (T.IsModel C).ι ?_
        refine Limits.evaluationJointlyReflectsLimits _ fun Y ↦ ?_
        let I := (T.exists_iso_pi Y).choose
        let e : Y ≅ T.power I := (T.exists_iso_pi Y).choose_spec.some
        let hN := Limits.isLimitFanMkObjOfIsLimit c.pt.obj (fun _ : I ↦ T.distinguished) _
          (Limits.productIsProduct _)
        let hM (k : K) := Limits.isLimitFanMkObjOfIsLimit (D.obj k).obj
          (fun _ : I ↦ T.distinguished) _ (Limits.productIsProduct _)
        let cY := ((evaluation T.L C).obj Y).mapCone ((T.IsModel C).ι.mapCone c)
        let hcCone (s : Limits.Cone ((D ⋙ (T.IsModel C).ι) ⋙ (evaluation T.L C).obj Y))
            (i : I) : Limits.Cone (D ⋙ T.evalObj C) :=
          { pt := s.pt
            π :=
              { app := fun k ↦ s.π.app k ≫
                  (D.obj k).obj.map (e.hom ≫ Limits.Pi.π (fun _ : I ↦ T.distinguished) i)
                naturality := fun k₁ k₂ u ↦ by
                  dsimp
                  have hwk : s.π.app k₁ ≫ (D.map u).hom.app Y = s.π.app k₂ := by
                    simpa using s.w u
                  rw [Category.id_comp, Category.assoc, (D.map u).hom.naturality,
                    reassoc_of% hwk] } }
        refine
          { lift := fun s ↦ hN.lift (Limits.Fan.mk s.pt fun i ↦ hc.lift (hcCone s i)) ≫
              c.pt.obj.map e.inv
            fac := fun s k ↦ by
              dsimp [cY]
              have hnatc : c.pt.obj.map e.inv ≫ (c.π.app k).hom.app Y =
                  (c.π.app k).hom.app (T.power I) ≫ (D.obj k).obj.map e.inv :=
                (c.π.app k).hom.naturality e.inv
              rw [Category.assoc, hnatc, ← Category.assoc]
              change (_ ≫ ((D.obj k).obj.mapIso e).symm.hom) = s.π.app k
              rw [← Iso.eq_comp_inv]
              change _ = s.π.app k ≫ (D.obj k).obj.map e.hom
              refine (hM k).hom_ext fun ⟨i⟩ ↦ ?_; dsimp
              have hnat1 : (c.π.app k).hom.app (T.power I) ≫
                    (D.obj k).obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
                  c.pt.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫
                    (c.π.app k).hom.app T.distinguished :=
                ((c.π.app k).hom.naturality (Limits.Pi.π (fun _ : I ↦ T.distinguished) i)).symm
              have hfacN : hN.lift (Limits.Fan.mk s.pt fun j ↦ hc.lift (hcCone s j)) ≫
                    c.pt.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
                  hc.lift (hcCone s i) :=
                hN.fac (Limits.Fan.mk s.pt fun j ↦ hc.lift (hcCone s j)) ⟨i⟩
              have hfacC : hc.lift (hcCone s i) ≫ (c.π.app k).hom.app T.distinguished =
                  s.π.app k ≫ (D.obj k).obj.map (e.hom ≫ Limits.Pi.π _ i) := hc.fac (hcCone s i) k
              rw [Category.assoc, hnat1, ← Category.assoc, hfacN, hfacC,
                (D.obj k).obj.map_comp, Category.assoc]
            uniq := fun s m hm ↦ by
              rw [← cancel_mono (c.pt.obj.map e.hom), Category.assoc, ← c.pt.obj.map_comp,
                e.inv_hom_id, c.pt.obj.map_id]
              dsimp; rw [Category.comp_id]
              refine hN.hom_ext fun ⟨i⟩ ↦ ?_; rw [hN.fac]; dsimp
              refine hc.hom_ext fun k ↦ ?_; dsimp
              have hfacC : hc.lift (hcCone s i) ≫ (c.π.app k).hom.app T.distinguished =
                  s.π.app k ≫ (D.obj k).obj.map (e.hom ≫ Limits.Pi.π _ i) := hc.fac (hcCone s i) k
              have hnat : c.pt.obj.map (e.hom ≫ Limits.Pi.π (fun _ : I ↦ T.distinguished) i) ≫
                    (c.π.app k).hom.app T.distinguished =
                  (c.π.app k).hom.app Y ≫
                    (D.obj k).obj.map (e.hom ≫ Limits.Pi.π (fun _ : I ↦ T.distinguished) i) :=
                (c.π.app k).hom.naturality _
              have hmk : m ≫ (c.π.app k).hom.app Y = s.π.app k := by simpa [cY] using hm k
              calc
                ((m ≫ c.pt.obj.map e.hom) ≫
                    c.pt.obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i)) ≫
                    (c.π.app k).hom.app T.distinguished
                    = (m ≫ c.pt.obj.map (e.hom ≫ Limits.Pi.π (fun _ : I ↦ T.distinguished) i)) ≫
                        (c.π.app k).hom.app T.distinguished := by
                      rw [Category.assoc m, ← c.pt.obj.map_comp]
                _ = (m ≫ (c.π.app k).hom.app Y) ≫
                      (D.obj k).obj.map (e.hom ≫ Limits.Pi.π (fun _ : I ↦ T.distinguished) i) := by
                    rw [Category.assoc, hnat, ← Category.assoc]
                _ = hc.lift (hcCone s i) ≫ (c.π.app k).hom.app T.distinguished := by
                    rw [hmk, hfacC] }⟩ }

/-- When `C` has limits of shape `K`, `T.evalObj C` preserves limits of shape `K`. -/
instance instPreservesLimitsOfShapeEvalObj {K : Type u₂} [Category.{v₂} K]
    [Limits.HasLimitsOfShape K C] : Limits.PreservesLimitsOfShape K (T.evalObj C) := by
  rw [evalObj_def]; infer_instance

/-- When `C` has limits of shape `K`, `T.evalObj C : T.Model C ⥤ C` creates limits of shape `K`.
-/
noncomputable instance instCreatesLimitsOfShapeEvalObj {K : Type u₂} [Category.{v₂} K]
    [Limits.HasLimitsOfShape K C] : CreatesLimitsOfShape K (T.evalObj C) where
  CreatesLimit {_} := createsLimitOfReflectsIsomorphismsOfPreserves

private lemma hasLimitEvalOfHasProducts {K : Type u₂} [Category.{v₂} K]
    [Limits.HasProducts.{w} C] (D : K ⥤ T.Model C)
    {c : Limits.Cone (D ⋙ T.evalObj C)} (hc : Limits.IsLimit c) (Y : T.L) :
    Limits.HasLimit ((D ⋙ (T.IsModel C).ι).flip.obj Y) := by
  obtain ⟨I, ⟨e⟩⟩ := T.exists_iso_pi Y
  let hl (k : K) := Limits.isLimitFanMkObjOfIsLimit (D.obj k).obj
    (fun _ : I ↦ T.distinguished) _ (Limits.productIsProduct _)
  let P : C := ∏ᶜ fun _ : I ↦ c.pt
  let leg (k : K) : P ⟶ (D.obj k).obj.obj Y :=
    (hl k).lift (Limits.Fan.mk P fun i ↦
      Limits.Pi.π (fun _ : I ↦ c.pt) i ≫ c.π.app k) ≫ (D.obj k).obj.map e.inv
  let coneY : Limits.Cone ((D ⋙ (T.IsModel C).ι).flip.obj Y) :=
    { pt := P
      π :=
        { app := leg
          naturality := fun k₁ k₂ u ↦ by
            dsimp [leg]
            rw [Category.id_comp, Category.assoc, (D.map u).hom.naturality, ← Category.assoc]
            congr 1; refine (hl k₂).hom_ext fun ⟨i⟩ ↦ ?_; dsimp
            have hfac1 : (hl k₁).lift (Limits.Fan.mk P fun j ↦
                  Limits.Pi.π (fun _ : I ↦ c.pt) j ≫ c.π.app k₁) ≫
                (D.obj k₁).obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
                Limits.Pi.π (fun _ : I ↦ c.pt) i ≫ c.π.app k₁ := (hl k₁).fac _ ⟨i⟩
            have hfac2 : (hl k₂).lift (Limits.Fan.mk P fun j ↦
                  Limits.Pi.π (fun _ : I ↦ c.pt) j ≫ c.π.app k₂) ≫
                (D.obj k₂).obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
                Limits.Pi.π (fun _ : I ↦ c.pt) i ≫ c.π.app k₂ := (hl k₂).fac _ ⟨i⟩
            have hcw : c.π.app k₁ ≫ (D.map u).hom.app T.distinguished = c.π.app k₂ := c.w u
            rw [Category.assoc, ← (D.map u).hom.naturality, ← Category.assoc, hfac1,
              Category.assoc, hcw, hfac2] } }
  let hcCone (s : Limits.Cone ((D ⋙ (T.IsModel C).ι).flip.obj Y)) (i : I) :
      Limits.Cone (D ⋙ T.evalObj C) :=
    { pt := s.pt
      π :=
        { app := fun k ↦ s.π.app k ≫
            (D.obj k).obj.map (e.hom ≫ Limits.Pi.π (fun _ : I ↦ T.distinguished) i)
          naturality := fun k₁ k₂ u ↦ by
            dsimp
            have hsw : s.π.app k₁ ≫ (D.map u).hom.app Y = s.π.app k₂ := by simpa using s.w u
            rw [Category.id_comp, Category.assoc, (D.map u).hom.naturality, reassoc_of% hsw] } }
  refine Limits.HasLimit.mk { cone := coneY, isLimit := ?_ }
  refine
    { lift := fun s ↦ Limits.Pi.lift fun i ↦ hc.lift (hcCone s i)
      fac := fun s k ↦ by
        dsimp [coneY, leg]; rw [← Category.assoc]
        change (_ ≫ ((D.obj k).obj.mapIso e).symm.hom) = s.π.app k
        rw [← Iso.eq_comp_inv]
        change _ = s.π.app k ≫ (D.obj k).obj.map e.hom
        refine (hl k).hom_ext fun ⟨i⟩ ↦ ?_; dsimp
        have hfac : (hl k).lift (Limits.Fan.mk P fun j ↦
              Limits.Pi.π (fun _ : I ↦ c.pt) j ≫ c.π.app k) ≫
            (D.obj k).obj.map (Limits.Pi.π (fun _ : I ↦ T.distinguished) i) =
            Limits.Pi.π (fun _ : I ↦ c.pt) i ≫ c.π.app k := (hl k).fac _ ⟨i⟩
        have hfacC : hc.lift (hcCone s i) ≫ c.π.app k =
            s.π.app k ≫ (D.obj k).obj.map (e.hom ≫ Limits.Pi.π _ i) := hc.fac (hcCone s i) k
        rw [Category.assoc, hfac, Limits.Pi.lift_comp_π_assoc, hfacC,
          (D.obj k).obj.map_comp, Category.assoc]
      uniq := fun s m hm ↦ by
        refine Limits.Pi.hom_ext _ _ fun i ↦ hc.hom_ext fun k ↦ ?_; dsimp
        have hfacC : hc.lift (hcCone s i) ≫ c.π.app k =
            s.π.app k ≫ (D.obj k).obj.map (e.hom ≫ Limits.Pi.π _ i) := hc.fac (hcCone s i) k
        rw [Limits.Pi.lift_comp_π, hfacC, ← hm k]; dsimp [coneY, leg]
        rw [Category.assoc, Category.assoc, Category.assoc, ← (D.obj k).obj.map_comp,
          e.inv_hom_id_assoc]
        congr 1
        exact ((hl k).fac (Limits.Fan.mk P fun j ↦
          Limits.Pi.π (fun _ : I ↦ c.pt) j ≫ c.π.app k) ⟨i⟩).symm }

/-- When `C` admits all `Type w`-indexed products, `T.evalObj C` creates limits of any shape `K`
without assuming `C` has all `K`-limits. -/
@[instance_reducible] noncomputable def createsLimitsOfSizeEvalObjOfHasProducts
    [Limits.HasProducts.{w} C] : CreatesLimitsOfSize.{v₂, u₂} (T.evalObj C) where
  CreatesLimitsOfShape {K} _ :=
    { CreatesLimit := fun {D} ↦
        createsLimitOfReflectsIso fun c hc ↦ by
          have (Y : T.L) : Limits.HasLimit ((D ⋙ (T.IsModel C).ι).flip.obj Y) :=
            hasLimitEvalOfHasProducts D hc Y
          let F : K ⥤ T.L ⥤ C := D ⋙ (T.IsModel C).ι
          let G : T.L ⥤ C := Limits.limit F
          let pres : LimitPresentation K G := LimitPresentation.limit F
          have hG : T.IsModel C G := fun I ↦ by
            have (f : I → T.L) : Limits.PreservesLimit (Discrete.functor f) G :=
              ⟨fun {cI} hcI ↦ by
                have hdiag (k : K) :
                    Limits.PreservesLimit (Discrete.functor f) (pres.diag.obj k) := by
                  change Limits.PreservesLimit (Discrete.functor f) (D.obj k).obj
                  let _ : Limits.PreservesLimitsOfShape (Discrete I) (D.obj k).obj :=
                    (D.obj k).property I
                  infer_instance
                have (Y : T.L) : Limits.PreservesLimit pres.diag ((evaluation T.L C).obj Y) :=
                  Limits.evaluation_preservesLimit F Y
                exact ⟨isLimitPointwiseProductCone (p := pres) hcI hdiag⟩⟩
            exact Limits.preservesLimitsOfShape_of_discrete G
          let limM : T.Model C := ⟨G, hG⟩
          let coneM : Limits.Cone D :=
            { pt := limM
              π := { app := fun k ↦ ObjectProperty.homMk (Limits.limit.π F k)
                     naturality := fun k₁ k₂ u ↦ (T.IsModel C).hom_ext (by
                       change 𝟙 G ≫ Limits.limit.π F k₂ = Limits.limit.π F k₁ ≫ F.map u
                       rw [Category.id_comp]; exact (Limits.limit.w F u).symm) } }
          have hEvalLim : Limits.IsLimit ((T.evalObj C).mapCone coneM) := by
            have := Limits.evaluation_preservesLimit F T.distinguished
            have hpres := Limits.isLimitOfPreserves ((evaluation T.L C).obj T.distinguished)
              (Limits.limit.isLimit F)
            exact Limits.IsLimit.ofIsoLimit hpres (Limits.Cone.ext (Iso.refl _) fun _ ↦ by
              dsimp [coneM]; rw [Category.id_comp])
          exact { liftedCone := coneM
                  validLift := Limits.IsLimit.uniqueUpToIso hEvalLim hc
                  makesLimit := Limits.isLimitOfReflects (T.evalObj C) hEvalLim } }

/-- A functor `F : T.L ⥤ C` is a model of `T` as soon as it preserves the product fan of every
power `T.power I` (`I : Type w`). -/
theorem isModel_of_preserves_power (F : T.L ⥤ C)
    (hpow : ∀ I : Type w, Nonempty (Limits.IsLimit (F.mapCone
      (Limits.Fan.mk (T.power I) (Limits.Pi.π fun _ : I ↦ T.distinguished))))) :
    T.IsModel C F := by
  intro I
  have (Y : I → T.L) : Limits.PreservesLimit (Discrete.functor Y) F := by
    refine Limits.preservesLimit_of_preserves_limit_cone (Limits.productIsProduct Y) ?_
    refine (Limits.isLimitMapConeFanMkEquiv F Y _).symm ?_
    choose J hJ using fun i ↦ T.exists_iso_pi (Y i)
    let e : (i : I) → Y i ≅ T.power (J i) := fun i ↦ (hJ i).some
    let hl (K : Type w) : Limits.IsLimit (Limits.Fan.mk (F.obj (T.power K))
        (fun k : K ↦ F.map (Limits.Pi.π (fun _ : K ↦ T.distinguished) k))) :=
      (Limits.isLimitMapConeFanMkEquiv F (fun _ : K ↦ T.distinguished) _) (hpow K).some
    let eProd : (∏ᶜ Y) ≅ T.power (Σ i : I, J i) :=
      { hom := Limits.Pi.lift fun ⟨i, j⟩ ↦
          Limits.Pi.π Y i ≫ (e i).hom ≫ Limits.Pi.π (fun _ : J i ↦ T.distinguished) j
        inv := Limits.Pi.lift fun i ↦
          (Limits.Pi.lift fun j : J i ↦
            Limits.Pi.π (fun _ : (Σ i, J i) ↦ T.distinguished) ⟨i, j⟩) ≫ (e i).inv
        hom_inv_id := by
          ext i; rw [Category.id_comp, Category.assoc, Limits.Pi.lift_comp_π, ← Category.assoc]
          apply (cancel_mono (e i).hom).mp
          rw [Category.assoc, (e i).inv_hom_id, Category.comp_id]; ext j; simp
        inv_hom_id := by ext ⟨i, j⟩; simp }
    let liftFan (s : Limits.Fan fun i ↦ F.obj (Y i)) := (hl (Σ i : I, J i)).lift
      (Limits.Fan.mk s.pt fun p : Σ i : I, J i ↦ s.proj p.1 ≫
        F.map ((e p.1).hom ≫ Limits.Pi.π (fun _ : J p.1 ↦ T.distinguished) p.2))
    refine Limits.Fan.IsLimit.mk _ (fun s ↦ liftFan s ≫ F.map eProd.inv)
      (fun s i ↦ ?_) (fun s m hm ↦ ?_)
    · dsimp
      have : Mono (F.map (e i).hom) :=
        let _ : IsIso (F.map (e i).hom) := (F.mapIso (e i)).isIso_hom; inferInstance
      rw [← cancel_mono (F.map (e i).hom), Category.assoc, Category.assoc, ← F.map_comp,
        ← F.map_comp]
      have hpi : eProd.inv ≫ Limits.Pi.π Y i ≫ (e i).hom =
          Limits.Pi.lift fun j : J i ↦
            Limits.Pi.π (fun _ : (Σ i, J i) ↦ T.distinguished) ⟨i, j⟩ := by
        simp [eProd, Category.assoc]
      rw [hpi]
      refine (hl (J i)).hom_ext fun ⟨j⟩ ↦ ?_; dsimp
      rw [Category.assoc, ← F.map_comp, Limits.Pi.lift_comp_π]
      have hfac := (hl (Σ i : I, J i)).fac
        (Limits.Fan.mk s.pt fun p : Σ i : I, J i ↦ s.proj p.1 ≫
          F.map ((e p.1).hom ≫ Limits.Pi.π (fun _ : J p.1 ↦ T.distinguished) p.2)) ⟨⟨i, j⟩⟩
      dsimp at hfac; rw [F.map_comp, ← Category.assoc] at hfac; exact hfac
    · have : Mono (F.map eProd.hom) :=
        let _ : IsIso (F.map eProd.hom) := (F.mapIso eProd).isIso_hom; inferInstance
      rw [← cancel_mono (F.map eProd.hom), Category.assoc, ← F.map_comp, eProd.inv_hom_id,
        F.map_id]
      dsimp; rw [Category.comp_id]
      refine (hl (Σ i : I, J i)).hom_ext fun ⟨⟨i, j⟩⟩ ↦ ?_
      rw [(hl (Σ i : I, J i)).fac]; dsimp; rw [Category.assoc, ← F.map_comp]
      have hcomp : eProd.hom ≫ Limits.Pi.π (fun _ : (Σ i, J i) ↦ T.distinguished) ⟨i, j⟩ =
          Limits.Pi.π Y i ≫ (e i).hom ≫ Limits.Pi.π (fun _ : J i ↦ T.distinguished) j := by
        simp [eProd]
      have hmi : m ≫ F.map (Limits.Pi.π Y i) = s.proj i := hm i
      rw [hcomp, F.map_comp, ← Category.assoc, hmi]
  exact Limits.preservesLimitsOfShape_of_discrete F

end LimitsAndCriterion

end Models

section Finitary

/-- The filtered diagram indexed by `Finset I` sending `E` to `T.power E ⟶ T.distinguished`. -/
@[expose] noncomputable def finSubsetsHomDiagram (I : Type w) : Finset I ⥤ Type v where
  obj E := T.power E ⟶ T.distinguished
  map {E₁ E₂} h := ↾fun ψ ↦ T.powerRestrict (leOfHom h) ≫ ψ
  map_id E := by ext ψ; simp
  map_comp {E₁ E₂ E₃} h₁₂ h₂₃ := by ext ψ; simp

/-- Evaluation of `T.finSubsetsHomDiagram I` on `E`. -/
lemma finSubsetsHomDiagram_obj (I : Type w) (E : Finset I) :
    (T.finSubsetsHomDiagram I).obj E = (T.power E ⟶ T.distinguished) := rfl

/-- Transition map action of `T.finSubsetsHomDiagram I` on `ψ`. -/
@[simp, grind =] lemma finSubsetsHomDiagram_map_apply {I : Type w} {E₁ E₂ : Finset I}
    (h : E₁ ⟶ E₂) (ψ : T.power E₁ ⟶ T.distinguished) :
    (dsimp% (T.finSubsetsHomDiagram I).map h ψ) = T.powerRestrict (leOfHom h) ≫ ψ := rfl

/-- Canonical cocone on `T.finSubsetsHomDiagram I` with apex `T.power I ⟶ T.distinguished`. -/
@[expose] noncomputable def finSubsetsHomCocone (I : Type w) :
    Limits.Cocone (T.finSubsetsHomDiagram I) where
  pt := T.power I ⟶ T.distinguished
  ι := { app := fun E ↦ ↾fun ψ ↦ T.powerProj E ≫ ψ
         naturality := fun {E₁ E₂} h ↦ by
           ext ψ; dsimp; exact T.powerProj_comp_powerRestrict_assoc (leOfHom h) ψ }

/-- Evaluation of the cocone leg `(T.finSubsetsHomCocone I).ι.app E`. -/
@[simp, grind =] lemma finSubsetsHomCocone_ι_app_apply (I : Type w) (E : Finset I)
    (ψ : T.power E ⟶ T.distinguished) :
    (dsimp% (T.finSubsetsHomCocone I).ι.app E ψ) = T.powerProj E ≫ ψ := rfl

private lemma finSubsetsHomDiagram_desc_injective (I : Type w) :
    Function.Injective ((T.finSubsetsHomDiagram I).descColimitType
      ((T.finSubsetsHomDiagram I).coconeTypesEquiv.symm (T.finSubsetsHomCocone I))) := by
  classical
  intro p₁ p₂ hp
  obtain ⟨E₁, ψ₁, rfl⟩ := (T.finSubsetsHomDiagram I).ιColimitType_jointly_surjective p₁
  obtain ⟨E₂, ψ₂, rfl⟩ := (T.finSubsetsHomDiagram I).ιColimitType_jointly_surjective p₂
  let ψ₁' : T.power E₁ ⟶ T.distinguished := ψ₁
  let ψ₂' : T.power E₂ ⟶ T.distinguished := ψ₂
  have heq : T.powerProj E₁ ≫ ψ₁' = T.powerProj E₂ ≫ ψ₂' := hp
  let E : Finset I := E₁ ∪ E₂
  let h₁ : E₁ ⟶ E := homOfLE Finset.subset_union_left
  let h₂ : E₂ ⟶ E := homOfLE Finset.subset_union_right
  have heq' : T.powerProj E ≫ (T.finSubsetsHomDiagram I).map h₁ ψ₁' =
      T.powerProj E ≫ (T.finSubsetsHomDiagram I).map h₂ ψ₂' := by
    change T.powerProj E ≫ T.powerRestrict Finset.subset_union_left ≫ ψ₁' =
      T.powerProj E ≫ T.powerRestrict Finset.subset_union_right ≫ ψ₂'
    rw [T.powerProj_comp_powerRestrict_assoc, T.powerProj_comp_powerRestrict_assoc]; exact heq
  exact (T.finSubsetsHomDiagram I).ιColimitType_eq_of_map_eq_map ψ₁ ψ₂ h₁ h₂
    (T.powerProj_right_cancel heq')

/-- `T.finSubsetsHomDiagram I` always admits a colimit in `Type v`. -/
instance instHasColimitFinSubsetsHomDiagram (I : Type w) :
    Limits.HasColimit (T.finSubsetsHomDiagram I) :=
  (Limits.Types.hasColimit_iff_small_colimitType (T.finSubsetsHomDiagram I)).mpr
    (small_of_injective (T.finSubsetsHomDiagram_desc_injective I))

/-- Comparison map `colim_{E ⊆ I finite} Hom(D^E, D) ⟶ Hom(D^I, D)`. -/
@[expose] noncomputable def finitaryUnaryMap (I : Type w) :
    Limits.colimit (T.finSubsetsHomDiagram I) ⟶ (T.power I ⟶ T.distinguished) :=
  Limits.colimit.desc (T.finSubsetsHomDiagram I) (T.finSubsetsHomCocone I)

/-- Definitional unfolding of `LawvereTheory.finitaryUnaryMap`. -/
lemma finitaryUnaryMap_def (I : Type w) :
    T.finitaryUnaryMap I =
      Limits.colimit.desc (T.finSubsetsHomDiagram I) (T.finSubsetsHomCocone I) := rfl

/-- Applying `T.finitaryUnaryMap I` to `(E, ψ)` yields `T.powerProj E ≫ ψ`. -/
@[simp, grind =] lemma finitaryUnaryMap_ι (I : Type w) (E : Finset I)
    (ψ : T.power E ⟶ T.distinguished) :
    T.finitaryUnaryMap I (Limits.colimit.ι (T.finSubsetsHomDiagram I) E ψ) =
      T.powerProj E ≫ ψ := by
  change (Limits.colimit.ι (T.finSubsetsHomDiagram I) E ≫
    Limits.colimit.desc (T.finSubsetsHomDiagram I) (T.finSubsetsHomCocone I)) ψ = _
  rw [Limits.colimit.ι_desc]; rfl

/-- `T.finitaryUnaryMap I` is unconditionally injective for every Lawvere theory `T`. -/
theorem finitaryUnaryMap_injective (I : Type w) : Function.Injective (T.finitaryUnaryMap I) := by
  classical
  intro x₁ x₂ hx
  obtain ⟨E₁, ψ₁, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit
    (Limits.colimit.isColimit (T.finSubsetsHomDiagram I)) x₁
  obtain ⟨E₂, ψ₂, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit
    (Limits.colimit.isColimit (T.finSubsetsHomDiagram I)) x₂
  let ψ₁' : T.power E₁ ⟶ T.distinguished := ψ₁
  let ψ₂' : T.power E₂ ⟶ T.distinguished := ψ₂
  have hx' : T.powerProj E₁ ≫ ψ₁' = T.powerProj E₂ ≫ ψ₂' := by
    rw [← T.finitaryUnaryMap_ι I E₁ ψ₁', ← T.finitaryUnaryMap_ι I E₂ ψ₂']; exact hx
  let E : Finset I := E₁ ∪ E₂
  let h₁ : E₁ ⟶ E := homOfLE Finset.subset_union_left
  let h₂ : E₂ ⟶ E := homOfLE Finset.subset_union_right
  have heq' : T.powerProj E ≫ (T.finSubsetsHomDiagram I).map h₁ ψ₁' =
      T.powerProj E ≫ (T.finSubsetsHomDiagram I).map h₂ ψ₂' := by
    change T.powerProj E ≫ T.powerRestrict Finset.subset_union_left ≫ ψ₁' =
      T.powerProj E ≫ T.powerRestrict Finset.subset_union_right ≫ ψ₂'
    rw [T.powerProj_comp_powerRestrict_assoc, T.powerProj_comp_powerRestrict_assoc]; exact hx'
  exact (Limits.Types.FilteredColimit.colimit_eq_iff (T.finSubsetsHomDiagram I)).mpr
    ⟨E, h₁, h₂, T.powerProj_right_cancel heq'⟩

/-- Canonical `J`-indexed comparison `(J → colim_{E ⊆ I finite} Hom(D^E, D)) → (D^I ⟶ D^J)`. -/
@[expose] noncomputable def finitaryComparison (I J : Type w) :
    (J → Limits.colimit (T.finSubsetsHomDiagram I)) → (T.power I ⟶ T.power J) :=
  fun f ↦ Limits.Pi.lift fun j ↦ T.finitaryUnaryMap I (f j)

/-- Definitional unfolding of `LawvereTheory.finitaryComparison`. -/
lemma finitaryComparison_def (I J : Type w) (f : J → Limits.colimit (T.finSubsetsHomDiagram I)) :
    T.finitaryComparison I J f = Limits.Pi.lift fun j ↦ T.finitaryUnaryMap I (f j) := rfl

/-- Postcomposing `T.finitaryComparison I J f` with `Pi.π _ j` recovers `finitaryUnaryMap I (f j)`.
-/
@[reassoc (attr := simp), grind =] lemma finitaryComparison_comp_π (I J : Type w)
    (f : J → Limits.colimit (T.finSubsetsHomDiagram I)) (j : J) :
    T.finitaryComparison I J f ≫ Limits.Pi.π (fun _ : J ↦ T.distinguished) j =
      T.finitaryUnaryMap I (f j) := Limits.Pi.lift_comp_π _ j

/-- `T.finitaryComparison I J` is unconditionally injective for every Lawvere theory `T`. -/
theorem finitaryComparison_injective (I J : Type w) :
    Function.Injective (T.finitaryComparison I J) := by
  intro f₁ f₂ h; funext j; apply T.finitaryUnaryMap_injective I
  have hj := congrArg (fun φ ↦ φ ≫ Limits.Pi.π (fun _ : J ↦ T.distinguished) j) h
  rwa [finitaryComparison_comp_π, finitaryComparison_comp_π] at hj

/-- A Lawvere theory `T` is *finitary* if `T.finitaryComparison I J` is bijective for all
`I, J : Type w`. -/
@[expose] def IsFinitary : Prop := ∀ I J : Type w, Function.Bijective (T.finitaryComparison I J)

/-- Definitional unfolding of `LawvereTheory.IsFinitary`. -/
lemma isFinitary_def :
    T.IsFinitary ↔ ∀ I J : Type w, Function.Bijective (T.finitaryComparison I J) := Iff.rfl

/-- `T.IsFinitary` is equivalent to surjectivity of `T.finitaryComparison I J` for all `I, J`. -/
theorem isFinitary_iff_surjective :
    T.IsFinitary ↔ ∀ I J : Type w, Function.Surjective (T.finitaryComparison I J) :=
  ⟨fun h I J ↦ (h I J).2, fun h I J ↦ ⟨T.finitaryComparison_injective I J, h I J⟩⟩

/-- **Finite-support characterization of finitary Lawvere theories**: `T` is finitary iff every
`φ : T.power I ⟶ T.distinguished` factors through `T.powerProj E` for some `E : Finset I`. -/
theorem isFinitary_iff_forall_exists_finset :
    T.IsFinitary ↔
      ∀ (I : Type w) (φ : T.power I ⟶ T.distinguished),
        ∃ (E : Finset I) (ψ : T.power E ⟶ T.distinguished), φ = T.powerProj E ≫ ψ := by
  rw [T.isFinitary_iff_surjective]
  constructor
  · intro h I φ
    let φ1 : T.power I ⟶ T.power PUnit.{w + 1} := Limits.Pi.lift fun _ : PUnit.{w + 1} ↦ φ
    obtain ⟨f, hf⟩ := h I PUnit.{w + 1} φ1
    obtain ⟨E, ψ, hψ⟩ := Limits.Types.jointly_surjective_of_isColimit
      (Limits.colimit.isColimit (T.finSubsetsHomDiagram I)) (f PUnit.unit)
    let ψ' : T.power E ⟶ T.distinguished := ψ
    refine ⟨E, ψ', ?_⟩
    have hcomp := congrArg
      (fun g ↦ g ≫ Limits.Pi.π (fun _ : PUnit.{w + 1} ↦ T.distinguished) PUnit.unit) hf
    rw [T.finitaryComparison_comp_π, Limits.Pi.lift_comp_π] at hcomp
    have hψ' : Limits.colimit.ι (T.finSubsetsHomDiagram I) E ψ' = f PUnit.unit := hψ
    rw [← hψ', T.finitaryUnaryMap_ι I E ψ'] at hcomp; exact hcomp.symm
  · intro h I J Φ
    choose E ψ hE using fun j : J ↦ h I (Φ ≫ Limits.Pi.π (fun _ : J ↦ T.distinguished) j)
    refine ⟨fun j ↦ Limits.colimit.ι (T.finSubsetsHomDiagram I) (E j) (ψ j), ?_⟩
    ext j; rw [finitaryComparison_comp_π, finitaryUnaryMap_ι, ← hE j]

/-- For a finitary theory `T`, `(T.power I ⟶ T.power J) ≃ (J → colim Hom(D^E, D))`. -/
@[expose] noncomputable def finitaryEquiv (hT : T.IsFinitary) (I J : Type w) :
    (T.power I ⟶ T.power J) ≃ (J → Limits.colimit (T.finSubsetsHomDiagram I)) :=
  (Equiv.ofBijective (T.finitaryComparison I J) (hT I J)).symm

/-- Applying `(T.finitaryEquiv hT I J).symm` evaluates to `T.finitaryComparison I J`. -/
@[simp, grind =] lemma finitaryEquiv_symm_apply (hT : T.IsFinitary) (I J : Type w)
    (f : J → Limits.colimit (T.finSubsetsHomDiagram I)) :
    (T.finitaryEquiv hT I J).symm f = T.finitaryComparison I J f := rfl

end Finitary
end LawvereTheory
end TheoryAndModels

section KleisliAndLinton
namespace Monad
variable (M : _root_.CategoryTheory.Monad (Type u))

private lemma η_naturality_apply {X Y : Type u} (f : X ⟶ Y) (x : X) :
    M.map f (M.η.app X x) = M.η.app Y (f x) :=
  (ConcreteCategory.congr_hom (M.η.naturality f) x).symm

private lemma left_unit_apply {X : Type u} (x : M.obj X) :
    M.μ.app X (M.η.app (M.obj X) x) = x := ConcreteCategory.congr_hom (M.left_unit X) x

private lemma right_unit_apply {X : Type u} (t : M.obj X) :
    M.μ.app X (M.map (M.η.app X) t) = t := ConcreteCategory.congr_hom (M.right_unit X) t

private lemma μ_naturality_apply {X Y : Type u} (f : X ⟶ Y) (t : M.obj (M.obj X)) :
    M.map f (M.μ.app X t) = M.μ.app Y (M.map (M.map f) t) :=
  (ConcreteCategory.congr_hom (M.μ.naturality f) t).symm

private lemma algebra_unit_apply (B : M.Algebra) (x : B.A) :
    B.a (M.η.app B.A x) = x := ConcreteCategory.congr_hom B.unit x

private lemma algebra_assoc_apply (B : M.Algebra) (t : M.obj (M.obj B.A)) :
    B.a (M.μ.app B.A t) = B.a (M.map B.a t) := ConcreteCategory.congr_hom B.assoc t

private lemma algebra_hom_apply {B₁ B₂ : M.Algebra} (h : B₁ ⟶ B₂) (t : M.obj B₁.A) :
    B₂.a (M.map h.f t) = h.f (B₁.a t) := ConcreteCategory.congr_hom h.h t

/-- Distinguished object `op (Kleisli.mk M PUnit)` of the Kleisli Lawvere theory of `M`. -/
abbrev kleisliLawvereObj : (Kleisli M)ᵒᵖ := op (Kleisli.mk M PUnit)

/-- Definitional unfolding of `Monad.kleisliLawvereObj`. -/
lemma kleisliLawvereObj_def : kleisliLawvereObj M = op (Kleisli.mk M PUnit) := rfl

/-- The `i`-th projection `op (Kleisli.mk M I) ⟶ M.kleisliLawvereObj` in `(Kleisli M)ᵒᵖ`. -/
@[expose] def kleisliPowerProj (I : Type u) (i : I) :
    op (Kleisli.mk M I) ⟶ kleisliLawvereObj M :=
  ((Kleisli.Adjunction.toKleisli M).map (↾fun _ : PUnit ↦ i)).op

/-- Underlying Kleisli morphism function of `(M.kleisliPowerProj I i).unop`. -/
@[simp, grind =] lemma kleisliPowerProj_unop_of_apply (I : Type u) (i : I) (u : PUnit) :
    (kleisliPowerProj M I i).unop.of u = M.η.app I i := rfl

/-- The explicit limit fan on `op (Kleisli.mk M I)` over `fun _ : I ↦ M.kleisliLawvereObj`. -/
@[expose] def kleisliPowerFan (I : Type u) : Limits.Fan (fun _ : I ↦ kleisliLawvereObj M) :=
  Limits.Fan.mk (op (Kleisli.mk M I)) (kleisliPowerProj M I)

/-- Apex of `M.kleisliPowerFan I` is `op (Kleisli.mk M I)`. -/
@[simp, grind =] lemma kleisliPowerFan_pt (I : Type u) :
    (kleisliPowerFan M I).pt = op (Kleisli.mk M I) := rfl

/-- Projection `i` of `M.kleisliPowerFan I` is `M.kleisliPowerProj I i.as`. -/
@[simp, grind =] lemma kleisliPowerFan_π_app (I : Type u) (i : Discrete I) :
    (kleisliPowerFan M I).π.app i = kleisliPowerProj M I i.as := rfl

/-- `M.kleisliPowerFan I` is a limit fan in `(Kleisli M)ᵒᵖ`. -/
@[expose] def kleisliPowerIsLimit (I : Type u) : Limits.IsLimit (kleisliPowerFan M I) :=
  Limits.Fan.IsLimit.mk (kleisliPowerFan M I)
    (fun s ↦ Quiver.Hom.op (⟨↾fun i ↦ (s.proj i).unop.of PUnit.unit⟩ :
      Kleisli.mk M I ⟶ Kleisli.mk M s.pt.unop.of))
    (fun s i ↦ by
      apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext u; cases u
      change M.μ.app s.pt.unop.of
          (M.map (↾fun j : I ↦ (s.proj j).unop.of PUnit.unit) (M.η.app I i)) =
        (s.proj i).unop.of PUnit.unit
      rw [η_naturality_apply, left_unit_apply]; rfl)
    (fun s m hm ↦ by
      apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext i
      let m' : I ⟶ M.obj s.pt.unop.of := m.unop.of
      let i₀ : I := i
      have hmi : (m ≫ (kleisliPowerFan M I).proj i₀).unop.of PUnit.unit =
          (s.proj i₀).unop.of PUnit.unit := congrArg (fun φ ↦ φ.unop.of PUnit.unit) (hm i₀)
      change M.μ.app s.pt.unop.of (M.map m' (M.η.app I i₀)) =
        (s.proj i₀).unop.of PUnit.unit at hmi
      rw [η_naturality_apply, left_unit_apply] at hmi; exact hmi)

/-- **Kleisli Lawvere theory of a monad**: `(Kleisli M)ᵒᵖ` equipped with `M.kleisliLawvereObj`
is an infinitary (`Type u`-indexed) Lawvere theory. -/
noncomputable abbrev toLawvereTheory : LawvereTheory.{u, u, u + 1} where
  L := (Kleisli M)ᵒᵖ
  distinguished := kleisliLawvereObj M
  exists_iso_pi Y :=
    ⟨Y.unop.of,
      ⟨Limits.IsLimit.conePointUniqueUpToIso (kleisliPowerIsLimit M Y.unop.of)
        (Limits.limit.isLimit _)⟩⟩

/-- Canonical isomorphism between `op (Kleisli.mk M I)` and `(toLawvereTheory M).power I`. -/
@[expose] noncomputable def kleisliPowerIso (I : Type u) :
    op (Kleisli.mk M I) ≅ (toLawvereTheory M).power I :=
  Limits.IsLimit.conePointUniqueUpToIso (kleisliPowerIsLimit M I) (Limits.limit.isLimit _)

/-- Compatibility of `kleisliPowerIso` with canonical projections. -/
@[reassoc (attr := simp), grind =] lemma kleisliPowerIso_hom_comp_π (I : Type u) (i : I) :
    (kleisliPowerIso M I).hom ≫ Limits.Pi.π (fun _ : I ↦ (toLawvereTheory M).distinguished) i =
      kleisliPowerProj M I i :=
  Limits.IsLimit.conePointUniqueUpToIso_hom_comp (kleisliPowerIsLimit M I)
    (Limits.limit.isLimit _) ⟨i⟩

/-- Compatibility of `(kleisliPowerIso M I).inv` with `kleisliPowerProj M I`. -/
@[reassoc (attr := simp), grind =] lemma kleisliPowerIso_inv_comp_proj (I : Type u) (i : I) :
    (kleisliPowerIso M I).inv ≫ kleisliPowerProj M I i =
      Limits.Pi.π (fun _ : I ↦ (toLawvereTheory M).distinguished) i :=
  Limits.IsLimit.conePointUniqueUpToIso_inv_comp (kleisliPowerIsLimit M I)
    (Limits.limit.isLimit _) ⟨i⟩

/-- Transporting `powerMap f` across `kleisliPowerIso` gives the opposite of
`(Kleisli.Adjunction.toKleisli M).map (↾f)`. -/
lemma kleisliPowerIso_hom_comp_powerMap_comp_inv {I J : Type u} (f : J → I) :
    (kleisliPowerIso M I).hom ≫ (toLawvereTheory M).powerMap f ≫ (kleisliPowerIso M J).inv =
      ((Kleisli.Adjunction.toKleisli M).map (↾f)).op := by
  refine (kleisliPowerIsLimit M J).hom_ext fun ⟨j⟩ ↦ ?_; dsimp [kleisliPowerFan]
  rw [Category.assoc, Category.assoc, kleisliPowerIso_inv_comp_proj,
    LawvereTheory.powerMap_comp_π, kleisliPowerIso_hom_comp_π]
  apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext u; cases u
  change M.η.app I (f j) = M.μ.app I (M.map (↾f ≫ M.η.app I) (M.η.app J j))
  rw [η_naturality_apply, left_unit_apply]; rfl

/-- A functor `F : (Kleisli M)ᵒᵖ ⥤ C` is a model of `toLawvereTheory M` iff it maps every
`M.kleisliPowerFan I` to a limit cone in `C`. -/
theorem isModel_toLawvereTheory_iff_isLimit_kleisliPowerFan {C : Type u₁} [Category.{v₁} C]
    (F : (Kleisli M)ᵒᵖ ⥤ C) :
    (toLawvereTheory M).IsModel C F ↔
      ∀ I : Type u, Nonempty (Limits.IsLimit (F.mapCone (kleisliPowerFan M I))) := by
  constructor
  · intro hF I; have : Limits.PreservesLimitsOfShape (Discrete I) F := hF I
    exact ⟨Limits.isLimitOfPreserves F (kleisliPowerIsLimit M I)⟩
  · intro h; refine (toLawvereTheory M).isModel_of_preserves_power F fun I ↦ ?_
    obtain ⟨hl⟩ := h I
    have hiso : F.mapCone (kleisliPowerFan M I) ≅
        F.mapCone (Limits.Fan.mk ((toLawvereTheory M).power I)
          (Limits.Pi.π fun _ : I ↦ (toLawvereTheory M).distinguished)) :=
      Limits.Cone.ext (F.mapIso (kleisliPowerIso M I)) fun ⟨i⟩ ↦ by
        dsimp [kleisliPowerFan]; rw [← F.map_comp, kleisliPowerIso_hom_comp_π]
    exact ⟨hl.ofIsoLimit hiso⟩

section LintonEquivalence

/-- Evaluation equivalence `F(op (Kl I)) ≃ (I → F(op (Kl PUnit)))` for a `Type u`-model `F`. -/
@[expose] protected noncomputable def modelEvalEquiv (F : (toLawvereTheory M).Model (Type u))
    (I : Type u) : F.obj.obj (op (Kleisli.mk M I)) ≃ (I → F.obj.obj (kleisliLawvereObj M)) :=
  let _ : Limits.PreservesLimitsOfShape (Discrete I) F.obj := F.property I
  let hl := Limits.isLimitFanMkObjOfIsLimit F.obj (fun _ : I ↦ kleisliLawvereObj M)
    (kleisliPowerProj M I) (kleisliPowerIsLimit M I)
  (hl.conePointUniqueUpToIso
    (Limits.Types.productLimitCone.{u, u} (fun _ : I ↦ F.obj.obj (kleisliLawvereObj M))).isLimit
    ).toEquiv

private lemma modelEvalEquiv_apply (F : (toLawvereTheory M).Model (Type u)) (I : Type u)
    (x : F.obj.obj (op (Kleisli.mk M I))) (i : I) :
    Monad.modelEvalEquiv M F I x i = F.obj.map (kleisliPowerProj M I i) x := by
  have : Limits.PreservesLimitsOfShape (Discrete I) F.obj := F.property I
  let hl := Limits.isLimitFanMkObjOfIsLimit F.obj (fun _ : I ↦ kleisliLawvereObj M)
    (kleisliPowerProj M I) (kleisliPowerIsLimit M I)
  exact ConcreteCategory.congr_hom (Limits.IsLimit.conePointUniqueUpToIso_hom_comp hl
    (Limits.Types.productLimitCone.{u, u} (fun _ : I ↦ F.obj.obj (kleisliLawvereObj M))).isLimit
    ⟨i⟩) x

private lemma modelEvalEquiv_ext (F : (toLawvereTheory M).Model (Type u)) (I : Type u)
    {x y : F.obj.obj (op (Kleisli.mk M I))}
    (h : ∀ i : I, F.obj.map (kleisliPowerProj M I i) x = F.obj.map (kleisliPowerProj M I i) y) :
    x = y := by
  apply (Monad.modelEvalEquiv M F I).injective; funext i
  rw [modelEvalEquiv_apply, modelEvalEquiv_apply]; exact h i

private lemma modelEvalEquiv_symm_proj (F : (toLawvereTheory M).Model (Type u)) (I : Type u)
    (g : I → F.obj.obj (kleisliLawvereObj M)) (i : I) :
    F.obj.map (kleisliPowerProj M I i) ((Monad.modelEvalEquiv M F I).symm g) = g i := by
  rw [← modelEvalEquiv_apply]; exact congrFun ((Monad.modelEvalEquiv M F I).apply_symm_apply g) i

/-- Kleisli morphism `PUnit ⟶ I` picking out an element `t : M.obj I`. -/
@[expose] protected def kleisliConst {I : Type u} (t : M.obj I) :
    Kleisli.mk M PUnit ⟶ Kleisli.mk M I := ⟨↾fun _ ↦ t⟩

private lemma kleisliConst_η_eq_proj {I : Type u} (i : I) :
    (Monad.kleisliConst M (M.η.app I i)).op = kleisliPowerProj M I i := by
  apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext u; cases u; rfl

private lemma kleisliPowerProj_comp_toKleisli {I J : Type u} (f : I ⟶ J) (i : I) :
    (kleisliPowerProj M I i).unop ≫ (Kleisli.Adjunction.toKleisli M).map f =
      (kleisliPowerProj M J (f i)).unop := by
  apply Kleisli.hom_ext; ext u; cases u
  change M.μ.app J (M.map (f ≫ M.η.app J) (M.η.app I i)) = M.η.app J (f i)
  rw [η_naturality_apply, left_unit_apply]; rfl

private lemma kleisliConst_comp_toKleisli {I J : Type u} (t : M.obj I) (f : I ⟶ J) :
    Monad.kleisliConst M t ≫ (Kleisli.Adjunction.toKleisli M).map f =
      Monad.kleisliConst M (M.map f t) := by
  apply Kleisli.hom_ext; ext u; cases u
  change M.μ.app J (M.map (f ≫ M.η.app J) t) = M.map f t
  rw [M.map_comp, ConcreteCategory.comp_apply, right_unit_apply]

private lemma model_map_toKleisli_symm (F : (toLawvereTheory M).Model (Type u)) {I J : Type u}
    (g : I ⟶ J) (h : J → F.obj.obj (kleisliLawvereObj M)) :
    F.obj.map ((Kleisli.Adjunction.toKleisli M).map g).op ((Monad.modelEvalEquiv M F J).symm h) =
      (Monad.modelEvalEquiv M F I).symm (fun i ↦ h (g i)) := by
  apply modelEvalEquiv_ext M F I; intro i
  change (F.obj.map ((Kleisli.Adjunction.toKleisli M).map g).op ≫
      F.obj.map (kleisliPowerProj M I i)) ((Monad.modelEvalEquiv M F J).symm h) = _
  rw [← F.obj.map_comp]
  have hcomp : ((Kleisli.Adjunction.toKleisli M).map g).op ≫ kleisliPowerProj M I i =
      kleisliPowerProj M J (g i) :=
    Quiver.Hom.unop_inj (kleisliPowerProj_comp_toKleisli M g i)
  rw [hcomp, modelEvalEquiv_symm_proj, modelEvalEquiv_symm_proj]

private lemma model_map_kleisliConst_id (F : (toLawvereTheory M).Model (Type u))
    (A : Type u) (h : A → F.obj.obj (kleisliLawvereObj M)) (Tval : M.obj (M.obj A)) :
    F.obj.map (Monad.kleisliConst M Tval).op
        (F.obj.map (Quiver.Hom.op (⟨𝟙 (M.obj A)⟩ : Kleisli.mk M (M.obj A) ⟶ Kleisli.mk M A))
          ((Monad.modelEvalEquiv M F A).symm h)) =
      F.obj.map (Monad.kleisliConst M (M.μ.app A Tval)).op
        ((Monad.modelEvalEquiv M F A).symm h) := by
  change (F.obj.map (Quiver.Hom.op (⟨𝟙 (M.obj A)⟩ : _)) ≫
      F.obj.map (Monad.kleisliConst M Tval).op) ((Monad.modelEvalEquiv M F A).symm h) = _
  rw [← F.obj.map_comp]
  have hcomp : Quiver.Hom.op (⟨𝟙 (M.obj A)⟩ : Kleisli.mk M (M.obj A) ⟶ Kleisli.mk M A) ≫
        (Monad.kleisliConst M Tval).op = (Monad.kleisliConst M (M.μ.app A Tval)).op := by
    apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext u; cases u
    change M.μ.app A (M.map (𝟙 (M.obj A)) Tval) = M.μ.app A Tval; rw [M.map_id]; rfl
  rw [hcomp]

/-- Forward functor of Linton's equivalence, sending a `Type u`-model `F` of `toLawvereTheory M`
to an Eilenberg–Moore `M`-algebra on `F.obj.obj (op (Kleisli.mk M PUnit))`. -/
noncomputable abbrev lawvereModelToAlgebraFunctor :
    (toLawvereTheory M).Model (Type u) ⥤ M.Algebra where
  obj F :=
    let A := F.obj.obj (kleisliLawvereObj M)
    let idEl : F.obj.obj (op (Kleisli.mk M A)) := (Monad.modelEvalEquiv M F A).symm _root_.id
    { A := A, a := ↾fun t : M.obj A ↦ F.obj.map (Monad.kleisliConst M t).op idEl
      unit := by
        ext x; change F.obj.map (Monad.kleisliConst M (M.η.app A x)).op idEl = x
        rw [kleisliConst_η_eq_proj, modelEvalEquiv_symm_proj]; rfl
      assoc := by
        ext Tval
        let a : M.obj A ⟶ A := ↾fun t : M.obj A ↦ F.obj.map (Monad.kleisliConst M t).op idEl
        change F.obj.map (Monad.kleisliConst M (M.μ.app A Tval)).op idEl =
          F.obj.map (Monad.kleisliConst M (M.map a Tval)).op idEl
        have hLHS := (model_map_kleisliConst_id M F A _root_.id Tval).symm
        have hEq : F.obj.map (Quiver.Hom.op (⟨𝟙 (M.obj A)⟩ :
                Kleisli.mk M (M.obj A) ⟶ Kleisli.mk M A)) idEl =
              (Monad.modelEvalEquiv M F (M.obj A)).symm a := by
          apply modelEvalEquiv_ext M F (M.obj A); intro t
          change (F.obj.map (Quiver.Hom.op (⟨𝟙 (M.obj A)⟩ : _)) ≫
              F.obj.map (kleisliPowerProj M (M.obj A) t)) idEl = _
          rw [← F.obj.map_comp, modelEvalEquiv_symm_proj]
          have hk : Quiver.Hom.op (⟨𝟙 (M.obj A)⟩ : Kleisli.mk M (M.obj A) ⟶ Kleisli.mk M A) ≫
                kleisliPowerProj M (M.obj A) t = (Monad.kleisliConst M t).op := by
            apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext u; cases u
            change M.μ.app A (M.map (𝟙 (M.obj A)) (M.η.app (M.obj A) t)) = t
            rw [M.map_id]; exact left_unit_apply M t
          rw [hk]; rfl
        have hRHS_pre : F.obj.map ((Kleisli.Adjunction.toKleisli M).map a).op idEl =
            (Monad.modelEvalEquiv M F (M.obj A)).symm a := model_map_toKleisli_symm M F a _root_.id
        have hRHS : F.obj.map (Monad.kleisliConst M (M.map a Tval)).op idEl =
            F.obj.map (Monad.kleisliConst M Tval).op
              (F.obj.map ((Kleisli.Adjunction.toKleisli M).map a).op idEl) := by
          change _ = (F.obj.map ((Kleisli.Adjunction.toKleisli M).map a).op ≫
              F.obj.map (Monad.kleisliConst M Tval).op) idEl
          rw [← F.obj.map_comp, ← op_comp, kleisliConst_comp_toKleisli]
        rw [hLHS, hEq, ← hRHS_pre, ← hRHS] }
  map {F₁ F₂} φ :=
    { f := φ.hom.app (kleisliLawvereObj M)
      h := by
        ext t
        let A₁ := F₁.obj.obj (kleisliLawvereObj M)
        let A₂ := F₂.obj.obj (kleisliLawvereObj M)
        let h₀ : A₁ ⟶ A₂ := φ.hom.app (kleisliLawvereObj M)
        let idEl₁ := (Monad.modelEvalEquiv M F₁ A₁).symm _root_.id
        let idEl₂ := (Monad.modelEvalEquiv M F₂ A₂).symm _root_.id
        change F₂.obj.map (Monad.kleisliConst M (M.map h₀ t)).op idEl₂ =
          h₀ (F₁.obj.map (Monad.kleisliConst M t).op idEl₁)
        have hApp : φ.hom.app (op (Kleisli.mk M A₁)) idEl₁ =
            F₂.obj.map ((Kleisli.Adjunction.toKleisli M).map h₀).op idEl₂ := by
          apply modelEvalEquiv_ext M F₂ A₁; intro x
          rw [model_map_toKleisli_symm M F₂ h₀ _root_.id, modelEvalEquiv_symm_proj]
          have hnat : F₂.obj.map (kleisliPowerProj M A₁ x)
                (φ.hom.app (op (Kleisli.mk M A₁)) idEl₁) =
              h₀ (F₁.obj.map (kleisliPowerProj M A₁ x) idEl₁) :=
            (ConcreteCategory.congr_hom (φ.hom.naturality (kleisliPowerProj M A₁ x)) idEl₁).symm
          rw [hnat, modelEvalEquiv_symm_proj]; rfl
        have hnat_t : h₀ (F₁.obj.map (Monad.kleisliConst M t).op idEl₁) =
            F₂.obj.map (Monad.kleisliConst M t).op (φ.hom.app (op (Kleisli.mk M A₁)) idEl₁) :=
          ConcreteCategory.congr_hom (φ.hom.naturality (Monad.kleisliConst M t).op) idEl₁
        have hcomp : F₂.obj.map (Monad.kleisliConst M (M.map h₀ t)).op idEl₂ =
            F₂.obj.map (Monad.kleisliConst M t).op
              (F₂.obj.map ((Kleisli.Adjunction.toKleisli M).map h₀).op idEl₂) := by
          change _ = (F₂.obj.map ((Kleisli.Adjunction.toKleisli M).map h₀).op ≫
              F₂.obj.map (Monad.kleisliConst M t).op) idEl₂
          rw [← F₂.obj.map_comp, ← op_comp, kleisliConst_comp_toKleisli]
        rw [hnat_t, hApp, hcomp] }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Functor `(Kleisli M)ᵒᵖ ⥤ Type u` associated with an Eilenberg–Moore `M`-algebra `B`. -/
protected abbrev algebraModelFunctor (B : M.Algebra) : (Kleisli M)ᵒᵖ ⥤ Type u where
  obj X := X.unop.of → B.A
  map {_ Y} f := ↾fun (g : _ → B.A) (y : Y.unop.of) ↦ B.a (M.map (↾g) (f.unop.of y))
  map_id X := by
    ext g x; change B.a (M.map (↾g) (M.η.app X.unop.of x)) = g x
    rw [η_naturality_apply, algebra_unit_apply]; rfl
  map_comp {X _ _} f₁ f₂ := by
    ext g z
    change B.a (M.map (↾g) (M.μ.app X.unop.of (M.map f₁.unop.of (f₂.unop.of z)))) =
      B.a (M.map (↾fun y ↦ B.a (M.map (↾g) (f₁.unop.of y))) (f₂.unop.of z))
    rw [μ_naturality_apply, algebra_assoc_apply]
    have hcomp : f₁.unop.of ≫ M.map (↾g) ≫ B.a = ↾fun y ↦ B.a (M.map (↾g) (f₁.unop.of y)) := rfl
    rw [← hcomp, M.map_comp, M.map_comp]; rfl

/-- `Monad.algebraModelFunctor M B` is a `Type u`-model of `toLawvereTheory M`. -/
protected lemma algebraModelFunctor_isModel (B : M.Algebra) :
    (toLawvereTheory M).IsModel (Type u) (Monad.algebraModelFunctor M B) := by
  refine (isModel_toLawvereTheory_iff_isLimit_kleisliPowerFan M
    (Monad.algebraModelFunctor M B)).mpr fun I ↦ ?_
  refine ⟨(Limits.isLimitMapConeFanMkEquiv (Monad.algebraModelFunctor M B)
    (fun _ : I ↦ kleisliLawvereObj M) (kleisliPowerProj M I)).symm ?_⟩
  refine Limits.Fan.IsLimit.mk _ (fun s ↦ ↾fun a i ↦ s.proj i a PUnit.unit)
    (fun s i ↦ by
      dsimp; ext a u; cases u
      let g : I ⟶ B.A := ↾fun j ↦ s.proj j a PUnit.unit
      change B.a (M.map g (M.η.app I i)) = g i; rw [η_naturality_apply, algebra_unit_apply])
    (fun s m hm ↦ by
      dsimp; ext a; dsimp; funext i
      have hmi := congrArg (fun f : s.pt ⟶ (PUnit.{u + 1} → B.A) ↦ f a PUnit.unit) (hm i)
      dsimp at hmi
      change B.a (M.map (↾m a) (M.η.app I i)) = s.proj i a PUnit.unit at hmi
      rw [η_naturality_apply, algebra_unit_apply] at hmi; exact hmi)

/-- Inverse functor of Linton's equivalence, sending an Eilenberg–Moore `M`-algebra `B` to
`X ↦ (X.unop.of → B.A)`. -/
noncomputable abbrev lawvereAlgebraToModelFunctor :
    M.Algebra ⥤ (toLawvereTheory M).Model (Type u) where
  obj B := ⟨Monad.algebraModelFunctor M B, Monad.algebraModelFunctor_isModel M B⟩
  map {B₁ B₂} h := ObjectProperty.homMk
    { app := fun _ ↦ ↾fun g x ↦ h.f (g x)
      naturality := fun {_ _} f ↦ by
        ext g y
        change h.f (B₁.a (M.map (↾g) (f.unop.of y))) =
          B₂.a (M.map (↾fun x ↦ h.f (g x)) (f.unop.of y))
        have hcomp : (↾g) ≫ h.f = ↾fun x ↦ h.f (g x) := rfl
        rw [← hcomp, M.map_comp, ConcreteCategory.comp_apply, algebra_hom_apply] }
  map_id _ := ((toLawvereTheory M).IsModel (Type u)).hom_ext (NatTrans.ext (funext fun _ ↦ rfl))
  map_comp _ _ := ((toLawvereTheory M).IsModel (Type u)).hom_ext (NatTrans.ext (funext fun _ ↦ rfl))

/-- Unit natural isomorphism of Linton's equivalence `lawvereModelEquivAlgebra`. -/
@[expose] protected noncomputable def lawvereEquivUnitIso :
    𝟭 ((toLawvereTheory M).Model (Type u)) ≅
      lawvereModelToAlgebraFunctor M ⋙ lawvereAlgebraToModelFunctor M :=
  NatIso.ofComponents
    (fun F ↦ ((toLawvereTheory M).IsModel (Type u)).isoMk
      (NatIso.ofComponents (fun X ↦ (Monad.modelEvalEquiv M F X.unop.of).toIso)
        (fun {X Y} f ↦ by
          ext x; dsimp; funext y
          let A := F.obj.obj (kleisliLawvereObj M)
          let idEl : F.obj.obj (op (Kleisli.mk M A)) := (Monad.modelEvalEquiv M F A).symm _root_.id
          let g : X.unop.of ⟶ A := ↾(Monad.modelEvalEquiv M F X.unop.of x)
          have hx : x = F.obj.map ((Kleisli.Adjunction.toKleisli M).map g).op idEl := by
            apply modelEvalEquiv_ext M F X.unop.of; intro x'
            rw [model_map_toKleisli_symm M F g _root_.id, modelEvalEquiv_symm_proj]
            exact (modelEvalEquiv_apply M F X.unop.of x x').symm
          change Monad.modelEvalEquiv M F Y.unop.of (F.obj.map f x) y =
            ((lawvereAlgebraToModelFunctor M).obj
              ((lawvereModelToAlgebraFunctor M).obj F)).obj.map f
              (Monad.modelEvalEquiv M F X.unop.of x) y
          rw [modelEvalEquiv_apply]; nth_rw 1 [hx]
          change (F.obj.map ((Kleisli.Adjunction.toKleisli M).map g).op ≫
              F.obj.map f ≫ F.obj.map (kleisliPowerProj M Y.unop.of y)) idEl = _
          rw [← F.obj.map_comp, ← F.obj.map_comp]
          have hkleisli : ((Kleisli.Adjunction.toKleisli M).map g).op ≫ f ≫
                kleisliPowerProj M Y.unop.of y =
              (Monad.kleisliConst M (M.map g (f.unop.of y))).op := by
            apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext u; cases u
            change M.μ.app A (M.map (g ≫ M.η.app A)
                (M.μ.app X.unop.of (M.map f.unop.of (M.η.app Y.unop.of y)))) = M.map g (f.unop.of y)
            rw [η_naturality_apply, left_unit_apply, M.map_comp, ConcreteCategory.comp_apply,
              right_unit_apply]
          rw [hkleisli]; rfl)))
    (fun {F₁ F₂} φ ↦ ((toLawvereTheory M).IsModel (Type u)).hom_ext (NatTrans.ext (funext fun X ↦ by
      ext x; dsimp; funext i
      change Monad.modelEvalEquiv M F₂ X.unop.of (φ.hom.app X x) i =
        φ.hom.app (kleisliLawvereObj M) (Monad.modelEvalEquiv M F₁ X.unop.of x i)
      rw [modelEvalEquiv_apply, modelEvalEquiv_apply]
      have hnat := ConcreteCategory.congr_hom (φ.hom.naturality (kleisliPowerProj M X.unop.of i)) x
      exact hnat.symm)))

/-- Counit natural isomorphism of Linton's equivalence `lawvereModelEquivAlgebra`. -/
@[expose] protected noncomputable def lawvereEquivCounitIso :
    lawvereAlgebraToModelFunctor M ⋙ lawvereModelToAlgebraFunctor M ≅ 𝟭 M.Algebra :=
  NatIso.ofComponents
    (fun B ↦ _root_.CategoryTheory.Monad.Algebra.isoMk
      { hom := ↾fun g : PUnit.{u + 1} → B.A ↦ g PUnit.unit
        inv := ↾fun b : B.A ↦ fun _ ↦ b
        hom_inv_id := by ext g; funext u; cases u; rfl
        inv_hom_id := rfl }
      (by
        ext t
        let F := (lawvereAlgebraToModelFunctor M).obj B
        let A := F.obj.obj (kleisliLawvereObj M)
        let idEl : F.obj.obj (op (Kleisli.mk M A)) := (Monad.modelEvalEquiv M F A).symm _root_.id
        have hid : idEl = (fun (f : PUnit.{u + 1} → B.A) ↦ f PUnit.unit) := by
          apply modelEvalEquiv_ext M F A; intro f
          rw [modelEvalEquiv_symm_proj]; dsimp; funext u; cases u
          change f PUnit.unit = B.a (M.map (↾fun h : PUnit.{u + 1} → B.A ↦ h PUnit.unit)
            (M.η.app (PUnit.{u + 1} → B.A) f))
          rw [η_naturality_apply, algebra_unit_apply]; rfl
        change B.a (M.map (↾fun f : PUnit.{u + 1} → B.A ↦ f PUnit.unit) t) =
          (F.obj.map (Monad.kleisliConst M t).op idEl) PUnit.unit
        rw [hid]; rfl))
    (fun {_ _} _ ↦ by apply _root_.CategoryTheory.Monad.Algebra.Hom.ext; ext x; rfl)

/-- **Linton's equivalence** (`\label{thm:ct-lawvere-linton-algebra-equiv}`): for any monad `M` on
`Type u`, `(toLawvereTheory M).Model (Type u)` is equivalent to `M.Algebra`. -/
noncomputable abbrev lawvereModelEquivAlgebra : (toLawvereTheory M).Model (Type u) ≌ M.Algebra where
  functor := lawvereModelToAlgebraFunctor M
  inverse := lawvereAlgebraToModelFunctor M
  unitIso := Monad.lawvereEquivUnitIso M
  counitIso := Monad.lawvereEquivCounitIso M
  functor_unitIso_comp F := by
    apply _root_.CategoryTheory.Monad.Algebra.Hom.ext; ext x
    change (Monad.modelEvalEquiv M F PUnit.{u + 1} x) PUnit.unit = x
    rw [modelEvalEquiv_apply]
    have hproj : kleisliPowerProj M PUnit.{u + 1} PUnit.unit = 𝟙 (kleisliLawvereObj M) := by
      apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext u; cases u; rfl
    rw [hproj, F.obj.map_id]; rfl

/-- `(lawvereModelEquivAlgebra M).functor` strictly commutes with the forgetful functors. -/
theorem lawvereModelEquivAlgebra_functor_comp_forget :
    (lawvereModelEquivAlgebra M).functor ⋙ M.forget = (toLawvereTheory M).evalObj (Type u) := rfl

/-- `(lawvereModelEquivAlgebra M).inverse` commutes with `evalObj` and `M.forget` up to
canonical natural isomorphism. -/
@[expose] noncomputable def lawvereModelEquivAlgebraInverseCompEvalObj :
    (lawvereModelEquivAlgebra M).inverse ⋙ (toLawvereTheory M).evalObj (Type u) ≅ M.forget :=
  NatIso.ofComponents (fun B ↦
    { hom := ↾fun g : PUnit.{u + 1} → B.A ↦ g PUnit.unit, inv := ↾fun b : B.A ↦ fun _ ↦ b
      hom_inv_id := by ext g; funext u; cases u; rfl
      inv_hom_id := rfl }) (fun {_ _} _ ↦ rfl)
end LintonEquivalence

section KleisliFinitary

private noncomputable def kleisliHomUnaryEquiv (I : Type u) :
    ((toLawvereTheory M).power I ⟶ (toLawvereTheory M).distinguished) ≃ M.obj I where
  toFun φ := ((kleisliPowerIso M I).hom ≫ φ).unop.of PUnit.unit
  invFun θ := (kleisliPowerIso M I).inv ≫ (Monad.kleisliConst M θ).op
  left_inv φ := by
    have hmk : Monad.kleisliConst M (((kleisliPowerIso M I).hom ≫ φ).unop.of PUnit.unit) =
        ((kleisliPowerIso M I).hom ≫ φ).unop := by apply Kleisli.hom_ext; ext u; cases u; rfl
    change (kleisliPowerIso M I).inv ≫ (Monad.kleisliConst M _).op = φ
    rw [hmk, Quiver.Hom.op_unop, Iso.inv_hom_id_assoc]
  right_inv θ := by
    change ((kleisliPowerIso M I).hom ≫ (kleisliPowerIso M I).inv ≫
      (Monad.kleisliConst M θ).op).unop.of PUnit.unit = θ
    rw [Iso.hom_inv_id_assoc]; rfl

/-- **Finitarity of the Kleisli Lawvere theory**: `toLawvereTheory M` is finitary iff
`M.toFunctor` has finite support. -/
theorem isFinitary_toLawvereTheory_iff :
    (toLawvereTheory M).IsFinitary ↔ Functor.HasFiniteSupport M.toFunctor := by
  rw [LawvereTheory.isFinitary_iff_forall_exists_finset, Functor.hasFiniteSupport_def]
  constructor
  · intro h I θ
    obtain ⟨E, ψ, hψ⟩ := h I ((kleisliHomUnaryEquiv M I).symm θ)
    let θ₀ : M.obj E := kleisliHomUnaryEquiv M E ψ
    refine ⟨E, θ₀, ?_⟩
    have hcomm := kleisliPowerIso_hom_comp_powerMap_comp_inv M (Subtype.val : E → I)
    rw [← LawvereTheory.powerProj_def] at hcomm
    have hψ_eq : ψ = (kleisliHomUnaryEquiv M E).symm θ₀ :=
      ((kleisliHomUnaryEquiv M E).symm_apply_apply ψ).symm
    have hmap : (toLawvereTheory M).powerProj E ≫ ψ =
        (kleisliHomUnaryEquiv M I).symm (M.map (↾(Subtype.val : ↥(E : Set I) → I)) θ₀) := by
      rw [hψ_eq]; dsimp [kleisliHomUnaryEquiv]
      rw [← Iso.cancel_iso_hom_left (kleisliPowerIso M I), Iso.hom_inv_id_assoc]
      calc (kleisliPowerIso M I).hom ≫ (toLawvereTheory M).powerProj E ≫
            (kleisliPowerIso M E).inv ≫ (Monad.kleisliConst M θ₀).op
            = ((kleisliPowerIso M I).hom ≫ (toLawvereTheory M).powerProj E ≫
                (kleisliPowerIso M E).inv) ≫ (Monad.kleisliConst M θ₀).op := by
              simp [Category.assoc]
        _ = ((Kleisli.Adjunction.toKleisli M).map (↾(Subtype.val : E → I))).op ≫
              (Monad.kleisliConst M θ₀).op := by rw [hcomm]
        _ = (Monad.kleisliConst M (M.map (↾(Subtype.val : E → I)) θ₀)).op :=
              congrArg Quiver.Hom.op (kleisliConst_comp_toKleisli M θ₀ _)
    exact ((kleisliHomUnaryEquiv M I).symm.injective (hψ.trans hmap)).symm
  · intro h I φ
    let θ : M.obj I := kleisliHomUnaryEquiv M I φ
    obtain ⟨E, θ₀, hθ⟩ := h I θ
    refine ⟨E, (kleisliHomUnaryEquiv M E).symm θ₀, ?_⟩
    have hcomm := kleisliPowerIso_hom_comp_powerMap_comp_inv M (Subtype.val : E → I)
    rw [← LawvereTheory.powerProj_def] at hcomm
    have hφ_eq : φ = (kleisliHomUnaryEquiv M I).symm θ :=
      ((kleisliHomUnaryEquiv M I).symm_apply_apply φ).symm
    rw [hφ_eq, ← hθ]; dsimp [kleisliHomUnaryEquiv]
    rw [← Iso.cancel_iso_hom_left (kleisliPowerIso M I), Iso.hom_inv_id_assoc]
    calc (Monad.kleisliConst M (M.map (↾(Subtype.val : E → I)) θ₀)).op
          = ((Kleisli.Adjunction.toKleisli M).map (↾(Subtype.val : E → I))).op ≫
              (Monad.kleisliConst M θ₀).op :=
            congrArg Quiver.Hom.op (kleisliConst_comp_toKleisli M θ₀ _).symm
      _ = ((kleisliPowerIso M I).hom ≫ (toLawvereTheory M).powerProj E ≫
            (kleisliPowerIso M E).inv) ≫ (Monad.kleisliConst M θ₀).op := by rw [← hcomm]
      _ = (kleisliPowerIso M I).hom ≫ (toLawvereTheory M).powerProj E ≫
            (kleisliPowerIso M E).inv ≫ (Monad.kleisliConst M θ₀).op := by simp [Category.assoc]

/-- `toLawvereTheory M` is finitary iff `M : Type u ⥤ Type u` preserves small filtered colimits.
-/
theorem isFinitary_toLawvereTheory_iff_preservesFilteredColimits :
    (toLawvereTheory M).IsFinitary ↔ Limits.PreservesFilteredColimits (M : Type u ⥤ Type u) :=
  (isFinitary_toLawvereTheory_iff M).trans
    (Functor.preservesFilteredColimits_iff_hasFiniteSupport M.toFunctor).symm
end KleisliFinitary

section Witnesses
open _root_.CategoryTheory.Monad (writerTypeMonad setTypeMonad hasFiniteSupport_writerTypeMonad
  not_hasFiniteSupport_setTypeMonad)
/-- Positive finitariness witness: the Kleisli Lawvere theory of `Monad.id (Type u)` is finitary.
-/
theorem isFinitary_toLawvereTheory_id :
    (toLawvereTheory (_root_.CategoryTheory.Monad.id (Type u))).IsFinitary :=
  (isFinitary_toLawvereTheory_iff (_root_.CategoryTheory.Monad.id (Type u))).mpr
    Functor.hasFiniteSupport_id

/-- Positive finitariness witness: `toLawvereTheory (writerTypeMonad W)` is finitary. -/
theorem isFinitary_toLawvereTheory_writerTypeMonad (W : Type u) [Monoid W] :
    (toLawvereTheory (writerTypeMonad W)).IsFinitary :=
  (isFinitary_toLawvereTheory_iff (writerTypeMonad W)).mpr (hasFiniteSupport_writerTypeMonad W)

/-- Negative finitariness witness: `toLawvereTheory setTypeMonad.{u}` is not finitary. -/
theorem not_isFinitary_toLawvereTheory_setTypeMonad :
    ¬ (toLawvereTheory setTypeMonad.{u}).IsFinitary := by
  rw [isFinitary_toLawvereTheory_iff]; exact not_hasFiniteSupport_setTypeMonad

/-- Positive `[Nontrivial]` model witness for `LawvereTheory.IsModel`. -/
theorem exists_isModel_writerTypeMonad :
    ∃ F : (toLawvereTheory (writerTypeMonad ℕ)).L ⥤ Type 0,
      Nontrivial (F.obj (kleisliLawvereObj (writerTypeMonad ℕ))) ∧
      (toLawvereTheory (writerTypeMonad ℕ)).IsModel (Type 0) F := by
  let B : (writerTypeMonad ℕ).Algebra :=
    { A := ℕ, a := ↾fun p : ℕ × ℕ ↦ p.1 * p.2, unit := by ext x; exact Nat.one_mul x
      assoc := by ext p; exact mul_assoc p.1 p.2.1 p.2.2 }
  let M := (lawvereAlgebraToModelFunctor (writerTypeMonad ℕ)).obj B
  exact ⟨M.obj, ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ Nat.zero_ne_one (congrFun h PUnit.unit)⟩⟩,
    M.property⟩

/-- Negative `[Nontrivial]` model witness for `LawvereTheory.IsModel`. -/
theorem exists_not_isModel_writerTypeMonad :
    ∃ F : (toLawvereTheory (writerTypeMonad ℕ)).L ⥤ Type 0, (∀ X, Nontrivial (F.obj X)) ∧
      ¬ (toLawvereTheory (writerTypeMonad ℕ)).IsModel (Type 0) F := by
  let T := toLawvereTheory (writerTypeMonad ℕ); let F : T.L ⥤ Type 0 := (Functor.const T.L).obj ℕ
  refine ⟨F, fun _ ↦ inferInstanceAs (Nontrivial ℕ), fun hF ↦ ?_⟩
  have : Limits.PreservesLimitsOfShape (Discrete PEmpty.{1}) F := hF PEmpty.{1}
  let hl := Limits.isLimitOfPreserves F
    (Limits.productIsProduct (fun _ : PEmpty.{1} ↦ T.distinguished))
  let s : Limits.Cone (Discrete.functor (fun _ : PEmpty.{1} ↦ T.distinguished) ⋙ F) :=
    { pt := PUnit.{1}, π := Discrete.natTrans fun x ↦ x.as.elim }
  have huniq : (↾fun _ : PUnit.{1} ↦ (0 : ℕ)) = (↾fun _ : PUnit.{1} ↦ (1 : ℕ)) :=
    (hl.uniq s _ fun x ↦ x.as.elim).trans (hl.uniq s _ fun x ↦ x.as.elim).symm
  exact Nat.zero_ne_one (ConcreteCategory.congr_hom huniq PUnit.unit)
end Witnesses
end Monad
end KleisliAndLinton
end PaperLib.CategoryTheory
