module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Topology.Category.Profinite.Basic

/-!
# Discrete Profinite Realizations and Representable Profinite Presheaves

This module constructs discrete profinite spaces associated to finite types and develops the
discrete profinite realization functor and representable profinite presheaves on the category
`FGModuleCat 𝔽` of finite-dimensional vector spaces over a finite field $\mathbb{F}$.

## Main declarations

- `CategoryTheory.discreteFiniteProfinite`, `CategoryTheory.discreteFiniteProfiniteHom`:
  discrete realization of finite types and maps between them in `Profinite`.
- `CategoryTheory.fgModuleToProfinite`: discrete profinite realization functor
  `FGModuleCat 𝔽 ⥤ Profinite` over a finite field $\mathbb{F}$.
- `CategoryTheory.fgModuleRepresentableProfinitePresheaf`,
  `CategoryTheory.fgModuleRepresentableProfinitePresheafMap`,
  `CategoryTheory.fgModuleProfiniteYoneda`,
  `CategoryTheory.fgModuleProfiniteYonedaFullyFaithful`:
  representable profinite presheaves $V \mapsto \mathrm{Hom}(V, W)$ over a finite field and the
  fully faithful profinite Yoneda embedding.
- `CategoryTheory.instNontrivialDiscreteFiniteProfinite`,
  `CategoryTheory.discreteFiniteProfiniteHom_bool_not_ne_id`,
  `CategoryTheory.instNontrivialRepresentableProfinitePresheafObj`,
  `CategoryTheory.exists_nontrivial_fgModuleRepresentableProfinitePresheaf_obj`:
  `[Nontrivial]` instances and concrete separation witnesses on `discreteFiniteProfinite Bool` and
  representable profinite presheaves.
-/

@[expose] public section

namespace CategoryTheory

section DiscreteFiniteProfinite

open CompHausLike

/- Universe `w` parameterizes arbitrary finite types realized as discrete profinite spaces. -/
universe w

/-- Any finite type $\alpha$, equipped with the discrete topology `TopCat.discrete.obj α`, as an
object of `Profinite`. -/
def discreteFiniteProfinite (α : Type w) [Finite α] : Profinite.{w} where
  toTop := TopCat.discrete.obj α
  is_compact := by
    have : Finite (TopCat.discrete.obj α) := ‹Finite α›
    exact Finite.compactSpace
  is_hausdorff := inferInstanceAs (T2Space (TopCat.discrete.obj α))
  prop := inferInstanceAs (TotallyDisconnectedSpace (TopCat.discrete.obj α))

/-- Definitional unfolding of `discreteFiniteProfinite`. -/
lemma discreteFiniteProfinite_def (α : Type w) [Finite α] :
    discreteFiniteProfinite α =
      { toTop := TopCat.discrete.obj α
        is_compact := by
          have : Finite (TopCat.discrete.obj α) := ‹Finite α›
          exact Finite.compactSpace
        is_hausdorff := inferInstanceAs (T2Space (TopCat.discrete.obj α))
        prop := inferInstanceAs (TotallyDisconnectedSpace (TopCat.discrete.obj α)) } := rfl

/-- The underlying topological space of `discreteFiniteProfinite α` is `TopCat.discrete.obj α`. -/
@[grind =]
lemma discreteFiniteProfinite_toTop (α : Type w) [Finite α] :
    (discreteFiniteProfinite α).toTop = TopCat.discrete.obj α := rfl

/-- The underlying carrier type of `discreteFiniteProfinite α` is `α`. -/
lemma coe_discreteFiniteProfinite (α : Type w) [Finite α] :
    (discreteFiniteProfinite α : Type w) = α := rfl

/-- The underlying topological space of `discreteFiniteProfinite α` is discrete. -/
instance instDiscreteTopologyDiscreteFiniteProfinite (α : Type w) [Finite α] :
    DiscreteTopology (discreteFiniteProfinite α) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj α))

/-- Explicit `DiscreteTopology` lemma for `discreteFiniteProfinite α`. -/
lemma discreteTopology_discreteFiniteProfinite (α : Type w) [Finite α] :
    DiscreteTopology (discreteFiniteProfinite α) := inferInstance

/-- Finiteness of the underlying carrier of `discreteFiniteProfinite α`. -/
instance instFiniteDiscreteFiniteProfinite (α : Type w) [Finite α] :
    Finite (discreteFiniteProfinite α) :=
  ‹Finite α›

/-- `[Subsingleton]` transfers to `discreteFiniteProfinite α`. -/
instance instSubsingletonDiscreteFiniteProfinite (α : Type w) [Finite α] [Subsingleton α] :
    Subsingleton (discreteFiniteProfinite α) :=
  ‹Subsingleton α›

/-- `[Nontrivial]` transfers to `discreteFiniteProfinite α`. -/
instance instNontrivialDiscreteFiniteProfinite (α : Type w) [Finite α] [Nontrivial α] :
    Nontrivial (discreteFiniteProfinite α) :=
  ‹Nontrivial α›

/-- `[IsEmpty]` transfers to `discreteFiniteProfinite α`. -/
instance instIsEmptyDiscreteFiniteProfinite (α : Type w) [Finite α] [IsEmpty α] :
    IsEmpty (discreteFiniteProfinite α) :=
  ‹IsEmpty α›

/-- Any function $f : \alpha \to \beta$ between finite types as a morphism in `Profinite` between
their discrete realizations. -/
def discreteFiniteProfiniteHom {α β : Type w} [Finite α] [Finite β] (f : α → β) :
    discreteFiniteProfinite α ⟶ discreteFiniteProfinite β :=
  ConcreteCategory.ofHom (C := Profinite.{w})
    ⟨(f : discreteFiniteProfinite α → discreteFiniteProfinite β), continuous_bot⟩

/-- Definitional unfolding of `discreteFiniteProfiniteHom`. -/
lemma discreteFiniteProfiniteHom_def {α β : Type w} [Finite α] [Finite β] (f : α → β) :
    discreteFiniteProfiniteHom f =
      ConcreteCategory.ofHom (C := Profinite.{w})
        ⟨(f : discreteFiniteProfinite α → discreteFiniteProfinite β), continuous_bot⟩ := rfl

/-- Pointwise evaluation of `discreteFiniteProfiniteHom f`. -/
@[simp, grind =]
lemma discreteFiniteProfiniteHom_apply {α β : Type w} [Finite α] [Finite β] (f : α → β)
    (x : discreteFiniteProfinite α) :
    discreteFiniteProfiniteHom f x = f x := rfl

/-- `discreteFiniteProfiniteHom` sends the identity function to the identity morphism. -/
@[simp, grind =]
lemma discreteFiniteProfiniteHom_id (α : Type w) [Finite α] :
    discreteFiniteProfiniteHom (id : α → α) = 𝟙 (discreteFiniteProfinite α) := by
  ext x; rfl

/-- `discreteFiniteProfiniteHom` preserves function composition. -/
@[simp, grind =]
lemma discreteFiniteProfiniteHom_comp {α β γ : Type w} [Finite α] [Finite β] [Finite γ]
    (f : α → β) (g : β → γ) :
    discreteFiniteProfiniteHom (g ∘ f) =
      discreteFiniteProfiniteHom f ≫ discreteFiniteProfiniteHom g := by
  ext x; rfl

/-- `discreteFiniteProfiniteHom` is injective on functions between finite types. -/
theorem discreteFiniteProfiniteHom_injective {α β : Type w} [Finite α] [Finite β] :
    Function.Injective (discreteFiniteProfiniteHom (α := α) (β := β)) :=
  fun _ _ h ↦ funext fun x ↦ ConcreteCategory.congr_hom h x

/-- Equality of `discreteFiniteProfiniteHom` morphisms is equality of underlying functions. -/
@[simp, grind =]
lemma discreteFiniteProfiniteHom_inj {α β : Type w} [Finite α] [Finite β] {f g : α → β} :
    discreteFiniteProfiniteHom f = discreteFiniteProfiniteHom g ↔ f = g :=
  discreteFiniteProfiniteHom_injective.eq_iff

/-- Concrete `[Nontrivial]` separation witness on `discreteFiniteProfinite Bool`: boolean negation
induces a non-identity automorphism in `Profinite`. -/
theorem discreteFiniteProfiniteHom_bool_not_ne_id :
    discreteFiniteProfiniteHom (!· : Bool → Bool) ≠ 𝟙 (discreteFiniteProfinite Bool) := by
  intro h
  have hfalse : discreteFiniteProfiniteHom (!· : Bool → Bool) (false : discreteFiniteProfinite Bool)
      = (𝟙 (discreteFiniteProfinite Bool)) (false : discreteFiniteProfinite Bool) :=
    ConcreteCategory.congr_hom h false
  exact Bool.noConfusion hfalse

end DiscreteFiniteProfinite

section FGModuleProfiniteRepresentables

open Opposite

/- Universe `u` parameterizes the finite ground field `𝔽` and `FGModuleCat.{u} 𝔽`. -/
universe u

variable (𝔽 : Type u) [Field 𝔽] [Finite 𝔽]

/-- Discrete profinite realization functor `FGModuleCat 𝔽 ⥤ Profinite` sending each
finite-dimensional vector space over a finite field $\mathbb{F}$ to its underlying finite set with
the discrete topology. -/
def fgModuleToProfinite : FGModuleCat.{u} 𝔽 ⥤ Profinite.{u} where
  obj V :=
    have : Finite V := Module.finite_of_finite 𝔽
    discreteFiniteProfinite V
  map {U V} f :=
    have : Finite U := Module.finite_of_finite 𝔽
    have : Finite V := Module.finite_of_finite 𝔽
    discreteFiniteProfiniteHom f.hom.hom
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- Definitional unfolding of `fgModuleToProfinite`. -/
lemma fgModuleToProfinite_def :
    fgModuleToProfinite 𝔽 =
      { obj := fun V ↦
          have : Finite V := Module.finite_of_finite 𝔽
          discreteFiniteProfinite V
        map := fun {U V} f ↦
          have : Finite U := Module.finite_of_finite 𝔽
          have : Finite V := Module.finite_of_finite 𝔽
          discreteFiniteProfiniteHom f.hom.hom
        map_id := fun _ ↦ by ext x; rfl
        map_comp := fun _ _ ↦ by ext x; rfl } := rfl

/-- The underlying carrier type of `(fgModuleToProfinite 𝔽).obj V` is `V`. -/
lemma fgModuleToProfinite_obj_coe (V : FGModuleCat.{u} 𝔽) :
    ((fgModuleToProfinite 𝔽).obj V : Type u) = V := rfl

/-- Each `(fgModuleToProfinite 𝔽).obj V` carries the discrete topology. -/
instance instDiscreteTopologyFgModuleToProfiniteObj (V : FGModuleCat.{u} 𝔽) :
    DiscreteTopology ((fgModuleToProfinite 𝔽).obj V) :=
  let _ : Finite V := Module.finite_of_finite 𝔽
  inferInstanceAs (DiscreteTopology (discreteFiniteProfinite V))

/-- Each `(fgModuleToProfinite 𝔽).obj V` is finite. -/
instance instFiniteFgModuleToProfiniteObj (V : FGModuleCat.{u} 𝔽) :
    Finite ((fgModuleToProfinite 𝔽).obj V) :=
  (Module.finite_of_finite 𝔽 : Finite V)

/-- `[Nontrivial]` transfers from `V` to `(fgModuleToProfinite 𝔽).obj V`. -/
instance instNontrivialFgModuleToProfiniteObj (V : FGModuleCat.{u} 𝔽) [Nontrivial V] :
    Nontrivial ((fgModuleToProfinite 𝔽).obj V) :=
  ‹Nontrivial V›

/-- Pointwise evaluation of `(fgModuleToProfinite 𝔽).map f` agrees with the linear map `f`. -/
@[simp, grind =]
lemma fgModuleToProfinite_map_apply {U V : FGModuleCat.{u} 𝔽} (f : U ⟶ V)
    (x : (fgModuleToProfinite 𝔽).obj U) :
    (fgModuleToProfinite 𝔽).map f x = f.hom.hom x := rfl

/-- The representable profinite presheaf
$V \mapsto \mathrm{Hom}_{\mathrm{FGModuleCat}\,\mathbb{F}}(V, W)$ associated to
$W \in \mathrm{FGModuleCat}\,\mathbb{F}$ over a finite field $\mathbb{F}$. -/
def fgModuleRepresentableProfinitePresheaf (W : FGModuleCat.{u} 𝔽) :
    (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{u} where
  obj V :=
    have : Finite (unop V ⟶ W) := Module.finite_of_finite 𝔽
    discreteFiniteProfinite (unop V ⟶ W)
  map {V₁ V₂} f :=
    have : Finite (unop V₁ ⟶ W) := Module.finite_of_finite 𝔽
    have : Finite (unop V₂ ⟶ W) := Module.finite_of_finite 𝔽
    discreteFiniteProfiniteHom fun g ↦ f.unop ≫ g
  map_id V := by ext g; exact Category.id_comp (g : unop V ⟶ W)
  map_comp {V₁ _ _} f₁ f₂ := by
    ext g; exact (Category.assoc f₂.unop f₁.unop (g : unop V₁ ⟶ W)).symm

/-- Definitional unfolding of `fgModuleRepresentableProfinitePresheaf`. -/
lemma fgModuleRepresentableProfinitePresheaf_def (W : FGModuleCat.{u} 𝔽) :
    fgModuleRepresentableProfinitePresheaf 𝔽 W =
      { obj := fun V ↦
          have : Finite (unop V ⟶ W) := Module.finite_of_finite 𝔽
          discreteFiniteProfinite (unop V ⟶ W)
        map := fun {V₁ V₂} f ↦
          have : Finite (unop V₁ ⟶ W) := Module.finite_of_finite 𝔽
          have : Finite (unop V₂ ⟶ W) := Module.finite_of_finite 𝔽
          discreteFiniteProfiniteHom fun g ↦ f.unop ≫ g
        map_id := fun V ↦ by ext g; exact Category.id_comp (g : unop V ⟶ W)
        map_comp := fun {V₁ _ _} f₁ f₂ ↦ by
          ext g; exact (Category.assoc f₂.unop f₁.unop (g : unop V₁ ⟶ W)).symm } := rfl

/-- The underlying carrier type of `(fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)` is
`V ⟶ W`. -/
lemma fgModuleRepresentableProfinitePresheaf_obj_coe (W V : FGModuleCat.{u} 𝔽) :
    ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V) : Type u) = (V ⟶ W) := rfl

/-- Each section space of `fgModuleRepresentableProfinitePresheaf 𝔽 W` carries the discrete
topology. -/
instance instDiscreteTopologyRepresentableProfinitePresheafObj (W : FGModuleCat.{u} 𝔽)
    (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    DiscreteTopology ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj V) :=
  let _ : Finite (unop V ⟶ W) := Module.finite_of_finite 𝔽
  inferInstanceAs (DiscreteTopology (discreteFiniteProfinite (unop V ⟶ W)))

/-- Each section space of `fgModuleRepresentableProfinitePresheaf 𝔽 W` is finite. -/
instance instFiniteRepresentableProfinitePresheafObj (W : FGModuleCat.{u} 𝔽)
    (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Finite ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj V) :=
  (Module.finite_of_finite 𝔽 : Finite (unop V ⟶ W))

/-- `[Nontrivial]` instance on `(fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)` whenever
$V$ and $W$ are nontrivial. -/
instance instNontrivialRepresentableProfinitePresheafObj (W V : FGModuleCat.{u} 𝔽)
    [Nontrivial W] [Nontrivial V] :
    Nontrivial ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)) := by
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (V →ₗ[𝔽] W)
  exact ⟨⟨(FGModuleCat.ofHom f : V ⟶ W), (FGModuleCat.ofHom g : V ⟶ W), fun h ↦
    hfg (LinearMap.ext fun v ↦ ConcreteCategory.congr_hom h v)⟩⟩

/-- When $W$ is a subsingleton, every section space of `fgModuleRepresentableProfinitePresheaf 𝔽 W`
is a subsingleton. -/
instance instSubsingletonRepresentableProfinitePresheafObj (W : FGModuleCat.{u} 𝔽)
    [Subsingleton W] (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Subsingleton ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj V) :=
  ⟨fun _ _ ↦ FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩

/-- Morphism action of `fgModuleRepresentableProfinitePresheaf 𝔽 W` along `f.op` is precomposition
with `f`. -/
@[simp, grind =]
lemma fgModuleRepresentableProfinitePresheaf_map_apply (W : FGModuleCat.{u} 𝔽)
    {U V : FGModuleCat.{u} 𝔽} (f : U ⟶ V)
    (g : (fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)) :
    ((fgModuleRepresentableProfinitePresheaf 𝔽 W).map f.op g : U ⟶ W) = f ≫ (g : V ⟶ W) := rfl

/-- Natural transformation between representable profinite presheaves induced by postcomposition
with $h : W_1 \to W_2$ in `FGModuleCat 𝔽`. -/
def fgModuleRepresentableProfinitePresheafMap {W₁ W₂ : FGModuleCat.{u} 𝔽} (h : W₁ ⟶ W₂) :
    fgModuleRepresentableProfinitePresheaf 𝔽 W₁ ⟶
      fgModuleRepresentableProfinitePresheaf 𝔽 W₂ where
  app V :=
    have : Finite (unop V ⟶ W₁) := Module.finite_of_finite 𝔽
    have : Finite (unop V ⟶ W₂) := Module.finite_of_finite 𝔽
    discreteFiniteProfiniteHom fun g ↦ g ≫ h
  naturality {_ _} f := by ext g; exact Category.assoc f.unop (g : _ ⟶ W₁) h

/-- Definitional unfolding of `fgModuleRepresentableProfinitePresheafMap`. -/
lemma fgModuleRepresentableProfinitePresheafMap_def {W₁ W₂ : FGModuleCat.{u} 𝔽} (h : W₁ ⟶ W₂) :
    fgModuleRepresentableProfinitePresheafMap 𝔽 h =
      { app := fun V ↦
          have : Finite (unop V ⟶ W₁) := Module.finite_of_finite 𝔽
          have : Finite (unop V ⟶ W₂) := Module.finite_of_finite 𝔽
          discreteFiniteProfiniteHom fun g ↦ g ≫ h
        naturality := (fgModuleRepresentableProfinitePresheafMap 𝔽 h).naturality } := rfl

/-- Pointwise evaluation of `fgModuleRepresentableProfinitePresheafMap 𝔽 h` is postcomposition
with `h`. -/
@[simp, grind =]
lemma fgModuleRepresentableProfinitePresheafMap_app_apply {W₁ W₂ : FGModuleCat.{u} 𝔽}
    (h : W₁ ⟶ W₂) (V : FGModuleCat.{u} 𝔽)
    (g : (fgModuleRepresentableProfinitePresheaf 𝔽 W₁).obj (op V)) :
    ((fgModuleRepresentableProfinitePresheafMap 𝔽 h).app (op V) g : V ⟶ W₂) =
      (g : V ⟶ W₁) ≫ h := rfl

/-- `fgModuleRepresentableProfinitePresheafMap` preserves identity morphisms. -/
@[simp, grind =]
lemma fgModuleRepresentableProfinitePresheafMap_id (W : FGModuleCat.{u} 𝔽) :
    fgModuleRepresentableProfinitePresheafMap 𝔽 (𝟙 W) =
      𝟙 (fgModuleRepresentableProfinitePresheaf 𝔽 W) := by
  ext V g; exact Category.comp_id (g : unop V ⟶ W)

/-- `fgModuleRepresentableProfinitePresheafMap` preserves morphism composition. -/
@[simp, grind =]
lemma fgModuleRepresentableProfinitePresheafMap_comp {W₁ W₂ W₃ : FGModuleCat.{u} 𝔽}
    (h₁ : W₁ ⟶ W₂) (h₂ : W₂ ⟶ W₃) :
    fgModuleRepresentableProfinitePresheafMap 𝔽 (h₁ ≫ h₂) =
      fgModuleRepresentableProfinitePresheafMap 𝔽 h₁ ≫
        fgModuleRepresentableProfinitePresheafMap 𝔽 h₂ := by
  ext V g; exact (Category.assoc (g : unop V ⟶ W₁) h₁ h₂).symm

/-- Profinite Yoneda embedding sending $W \in \mathrm{FGModuleCat}\,\mathbb{F}$ to the
representable profinite presheaf $V \mapsto \mathrm{Hom}(V, W)$. -/
def fgModuleProfiniteYoneda :
    FGModuleCat.{u} 𝔽 ⥤ ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{u}) where
  obj W := fgModuleRepresentableProfinitePresheaf 𝔽 W
  map h := fgModuleRepresentableProfinitePresheafMap 𝔽 h
  map_id := fgModuleRepresentableProfinitePresheafMap_id 𝔽
  map_comp := fgModuleRepresentableProfinitePresheafMap_comp 𝔽

/-- Definitional unfolding of `fgModuleProfiniteYoneda`. -/
lemma fgModuleProfiniteYoneda_def :
    fgModuleProfiniteYoneda 𝔽 =
      { obj := fun W ↦ fgModuleRepresentableProfinitePresheaf 𝔽 W
        map := fun h ↦ fgModuleRepresentableProfinitePresheafMap 𝔽 h
        map_id := fgModuleRepresentableProfinitePresheafMap_id 𝔽
        map_comp := fgModuleRepresentableProfinitePresheafMap_comp 𝔽 } := rfl

/-- Object evaluation of `fgModuleProfiniteYoneda 𝔽` at `W`. -/
@[simp, grind =]
lemma fgModuleProfiniteYoneda_obj (W : FGModuleCat.{u} 𝔽) :
    (fgModuleProfiniteYoneda 𝔽).obj W = fgModuleRepresentableProfinitePresheaf 𝔽 W := rfl

/-- Morphism evaluation of `fgModuleProfiniteYoneda 𝔽` along `h : W₁ ⟶ W₂`. -/
@[simp, grind =]
lemma fgModuleProfiniteYoneda_map {W₁ W₂ : FGModuleCat.{u} 𝔽} (h : W₁ ⟶ W₂) :
    (fgModuleProfiniteYoneda 𝔽).map h = fgModuleRepresentableProfinitePresheafMap 𝔽 h := rfl

/-- Pointwise evaluation of `(fgModuleProfiniteYoneda 𝔽).map h` at `op V`. -/
lemma fgModuleProfiniteYoneda_map_app_apply {W₁ W₂ : FGModuleCat.{u} 𝔽} (h : W₁ ⟶ W₂)
    (V : FGModuleCat.{u} 𝔽)
    (g : (fgModuleRepresentableProfinitePresheaf 𝔽 W₁).obj (op V)) :
    (((fgModuleProfiniteYoneda 𝔽).map h).app (op V) g : V ⟶ W₂) = (g : V ⟶ W₁) ≫ h := rfl

/-- Full faithfulness of `fgModuleProfiniteYoneda 𝔽` via Yoneda evaluation at the identity. -/
def fgModuleProfiniteYonedaFullyFaithful : (fgModuleProfiniteYoneda 𝔽).FullyFaithful where
  preimage {W₁ W₂} η := (η.app (op W₁) (𝟙 W₁ : W₁ ⟶ W₁) : W₁ ⟶ W₂)
  map_preimage {W₁ W₂} η := by
    ext V g
    have hnat := ConcreteCategory.congr_hom (η.naturality (g : unop V ⟶ W₁).op) (𝟙 W₁ : W₁ ⟶ W₁)
    change ((g : unop V ⟶ W₁) ≫ (η.app (op W₁) (𝟙 W₁ : W₁ ⟶ W₁) : W₁ ⟶ W₂)) =
      (η.app V g : unop V ⟶ W₂)
    exact hnat.symm.trans (congrArg (η.app V) (Category.comp_id (g : unop V ⟶ W₁)))
  preimage_map h := Category.id_comp h

/-- Definitional unfolding of `fgModuleProfiniteYonedaFullyFaithful`. -/
lemma fgModuleProfiniteYonedaFullyFaithful_def :
    fgModuleProfiniteYonedaFullyFaithful 𝔽 =
      { preimage := fun {W₁ W₂} η ↦ (η.app (op W₁) (𝟙 W₁ : W₁ ⟶ W₁) : W₁ ⟶ W₂)
        map_preimage := (fgModuleProfiniteYonedaFullyFaithful 𝔽).map_preimage
        preimage_map := fun h ↦ Category.id_comp h } := rfl

/-- The Yoneda preimage of a natural transformation `η` evaluates `η.app (op W₁)` at `𝟙 W₁`. -/
@[simp, grind =]
lemma fgModuleProfiniteYonedaFullyFaithful_preimage {W₁ W₂ : FGModuleCat.{u} 𝔽}
    (η : fgModuleRepresentableProfinitePresheaf 𝔽 W₁ ⟶
      fgModuleRepresentableProfinitePresheaf 𝔽 W₂) :
    (fgModuleProfiniteYonedaFullyFaithful 𝔽).preimage η =
      (η.app (op W₁) (𝟙 W₁ : W₁ ⟶ W₁) : W₁ ⟶ W₂) := rfl

/-- `fgModuleProfiniteYoneda 𝔽` is faithful. -/
instance instFaithfulFgModuleProfiniteYoneda : (fgModuleProfiniteYoneda 𝔽).Faithful :=
  (fgModuleProfiniteYonedaFullyFaithful 𝔽).faithful

/-- `fgModuleProfiniteYoneda 𝔽` is full. -/
instance instFullFgModuleProfiniteYoneda : (fgModuleProfiniteYoneda 𝔽).Full :=
  (fgModuleProfiniteYonedaFullyFaithful 𝔽).full

/-- Non-vacuity witness over any finite field $\mathbb{F}$: at the nontrivial vector space
$V = W = \mathbb{F}$, `(fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)` is nontrivial and
discrete. -/
theorem exists_nontrivial_fgModuleRepresentableProfinitePresheaf_obj :
    ∃ (V W : FGModuleCat.{u} 𝔽), Nontrivial V ∧ Nontrivial W ∧
      Nontrivial ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)) ∧
      DiscreteTopology ((fgModuleRepresentableProfinitePresheaf 𝔽 W).obj (op V)) := by
  let L : FGModuleCat.{u} 𝔽 := FGModuleCat.of 𝔽 𝔽
  have hnt : Nontrivial L := inferInstanceAs (Nontrivial 𝔽)
  exact ⟨L, L, hnt, hnt, inferInstance, inferInstance⟩

end FGModuleProfiniteRepresentables

end CategoryTheory
