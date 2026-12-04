module

public import PaperLib.CategoryTheory.FiberedCategory.IndexedBundle
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# Cleavages, Split Cleavages, Based Equivalences, and Indexed Bundle Reconstruction

This module develops cleavages and split cleavages on Grothendieck fibrations
(`CategoryTheory.Functor.Cleavage`, `CategoryTheory.Functor.Cleavage.IsSplitCleavage`), constructs
the
associated strict contravariant indexed category `CategoryTheory.Functor.Cleavage.toIndexedCat`,
introduces equivalences of categories over a fixed base (`CategoryTheory.BasedEquivalence`) and
establishes their invariance of fiber categories, hom-lifts, (strongly) cartesian morphisms, and
fiberedness, proves the equivalence over the base between any split fibration and the indexed
bundle of its reindexing presheaf
(`CategoryTheory.Functor.Cleavage.IsSplitCleavage.indexedBundleEquiv`),
and constructs the canonical split cleavage on `CategoryTheory.IndexedBundle`
(`CategoryTheory.IndexedBundle.canonicalCleavage`) together with nontrivial witnesses.

## Main declarations

- `CategoryTheory.Functor.Cleavage`, `CategoryTheory.Functor.IsFibered.cleavage`,
  `CategoryTheory.Functor.Cleavage.reindexObj`, `CategoryTheory.Functor.Cleavage.reindexLift`,
  `CategoryTheory.Functor.Cleavage.reindexFunctor`: chosen strongly cartesian lifts and fiberwise
  reindexing functors.
- `CategoryTheory.Functor.Cleavage.IsSplitCleavage`,
  `CategoryTheory.Functor.Cleavage.IsSplitCleavage.reindexFunctor_id`,
  `CategoryTheory.Functor.Cleavage.IsSplitCleavage.reindexFunctor_comp`,
  `CategoryTheory.Functor.Cleavage.toIndexedCat`: split cleavages and induced strict indexed
  categories `𝒮ᵒᵖ ⥤ Cat`.
- `CategoryTheory.BasedEquivalence`, `CategoryTheory.BasedEquivalence.basedRefl`,
  `CategoryTheory.BasedEquivalence.basedSymm`, `CategoryTheory.BasedEquivalence.basedTrans`,
  `CategoryTheory.BasedEquivalence.basedFiberEquiv`, `CategoryTheory.BasedEquivalence.homLiftEquiv`,
  `CategoryTheory.BasedEquivalence.preserves_isStronglyCartesian`,
  `CategoryTheory.BasedEquivalence.preserves_isCartesian`,
  `CategoryTheory.BasedEquivalence.isStronglyCartesian_map_iff`,
  `CategoryTheory.BasedEquivalence.isCartesian_map_iff`,
  `CategoryTheory.BasedEquivalence.isFibered_iff`: equivalences of categories over a fixed base
  and invariance of cartesianness and fiberedness.
- `CategoryTheory.Functor.Cleavage.IsSplitCleavage.toTotal`,
  `CategoryTheory.Functor.Cleavage.IsSplitCleavage.fromTotal`,
  `CategoryTheory.Functor.Cleavage.IsSplitCleavage.indexedBundleEquiv`,
  `CategoryTheory.IndexedBundle.canonicalCleavage`,
  `CategoryTheory.IndexedBundle.instIsSplitCleavageCanonicalCleavage`: split reconstruction via
  `IndexedBundle` and canonical split cleavage on `IndexedBundle.forget`.
-/

@[expose] public section

namespace CategoryTheory

open Opposite

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section CleavageAndSplit

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- Compatibility of `Subtype.val` with `eqToHom` inside a fiber `p.Fiber I`. -/
lemma Functor.Fiber.eqToHom_val {p : 𝒳 ⥤ 𝒮} {I : 𝒮} {a b : p.Fiber I} (h : a = b) :
    (eqToHom h).1 = eqToHom (congrArg Subtype.val h) := by subst h; rfl

/-- Underlying morphism of `𝟙 a` inside a fiber `p.Fiber I`. -/
lemma Functor.Fiber.id_val {p : 𝒳 ⥤ 𝒮} {I : 𝒮} (a : p.Fiber I) :
    (𝟙 a : a ⟶ a).1 = 𝟙 a.1 := rfl

/-- Underlying morphism of a composite `φ ≫ ψ` inside a fiber `p.Fiber I`. -/
lemma Functor.Fiber.comp_val {p : 𝒳 ⥤ 𝒮} {I : 𝒮} {a b c : p.Fiber I}
    (φ : a ⟶ b) (ψ : b ⟶ c) : (φ ≫ ψ).1 = φ.1 ≫ ψ.1 := rfl

/-- A *cleavage* on a functor `p : 𝒳 ⥤ 𝒮` is a choice, for every `X : 𝒳`, `I : 𝒮`, and
`u : I ⟶ p.obj X`, of a domain object `obj u` over `I` (`proj : p.obj (obj u) = I`) and a
strongly `p`-cartesian morphism `lift u : obj u ⟶ X` lifting `u`. -/
structure Functor.Cleavage (p : 𝒳 ⥤ 𝒮) where
  /-- Chosen domain object $u^* X$ over $I$ for $u : I \to p(X)$. -/
  obj : ∀ {X : 𝒳} {I : 𝒮}, (I ⟶ p.obj X) → 𝒳
  /-- Strict projection equality $p(u^* X) = I$. -/
  proj : ∀ {X : 𝒳} {I : 𝒮} (u : I ⟶ p.obj X), p.obj (obj u) = I
  /-- Chosen strongly cartesian lift $u^* X \to X$ over $u$. -/
  lift : ∀ {X : 𝒳} {I : 𝒮} (u : I ⟶ p.obj X), obj u ⟶ X
  /-- Hom-lift witness for the chosen lift. -/
  isHomLift : ∀ {X : 𝒳} {I : 𝒮} (u : I ⟶ p.obj X), p.IsHomLift u (lift u)
  /-- Strong cartesianness witness for the chosen lift. -/
  isStronglyCartesian : ∀ {X : 𝒳} {I : 𝒮} (u : I ⟶ p.obj X),
    p.IsStronglyCartesian u (lift u)

attribute [simp, grind =] Functor.Cleavage.proj

namespace Functor.Cleavage

section BasicAPI

variable {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage)

/-- Typeclass instance witnessing that `c.lift u` lifts `u`. -/
instance instIsHomLift (c : p.Cleavage) {X : 𝒳} {I : 𝒮} (u : I ⟶ p.obj X) :
    p.IsHomLift u (c.lift u) := c.isHomLift u

/-- Typeclass instance witnessing that `c.lift u` is strongly `p`-cartesian over `u`. -/
instance instIsStronglyCartesian (c : p.Cleavage) {X : 𝒳} {I : 𝒮} (u : I ⟶ p.obj X) :
    p.IsStronglyCartesian u (c.lift u) := c.isStronglyCartesian u

/-- Chosen fiberwise reindexing of `X : p.Fiber J` along `u : I ⟶ J` induced by `c`. -/
def reindexObj {I J : 𝒮} (u : I ⟶ J) (X : p.Fiber J) : p.Fiber I :=
  ⟨c.obj (u ≫ eqToHom X.2.symm), c.proj _⟩

/-- Underlying object in `𝒳` of `c.reindexObj u X`. -/
lemma reindexObj_coe {I J : 𝒮} (u : I ⟶ J) (X : p.Fiber J) :
    (c.reindexObj u X).1 = c.obj (u ≫ eqToHom X.2.symm) := rfl

/-- Explicit unfolding of `Functor.Cleavage.reindexObj`. -/
lemma reindexObj_def {I J : 𝒮} (u : I ⟶ J) (X : p.Fiber J) :
    c.reindexObj u X = ⟨c.obj (u ≫ eqToHom X.2.symm), c.proj _⟩ := rfl

/-- Chosen cartesian lift `(c.reindexObj u X).1 ⟶ X.1` associated to `c.reindexObj u X`. -/
def reindexLift {I J : 𝒮} (u : I ⟶ J) (X : p.Fiber J) : (c.reindexObj u X).1 ⟶ X.1 :=
  c.lift (u ≫ eqToHom X.2.symm)

/-- Explicit unfolding of `Functor.Cleavage.reindexLift`. -/
lemma reindexLift_def {I J : 𝒮} (u : I ⟶ J) (X : p.Fiber J) :
    c.reindexLift u X = c.lift (u ≫ eqToHom X.2.symm) := rfl

/-- `c.reindexLift u X` lifts `u` along `p`. -/
instance reindexLift_isHomLift {I J : 𝒮} (u : I ⟶ J) (X : p.Fiber J) :
    p.IsHomLift u (c.reindexLift u X) :=
  (IsHomLift.lift_comp_eqToHom_iff p u (c.reindexLift u X) X.2.symm).mp (c.isHomLift _)

/-- `c.reindexLift u X` is strongly `p`-cartesian over `u`. -/
instance reindexLift_isStronglyCartesian {I J : 𝒮} (u : I ⟶ J) (X : p.Fiber J) :
    p.IsStronglyCartesian u (c.reindexLift u X) where
  universal_property' {a'} g φ' hφ' := by
    have hφ'' : p.IsHomLift (g ≫ u ≫ eqToHom X.2.symm) φ' := by
      simpa [Category.assoc] using IsHomLift.lift_comp_eqToHom p (g ≫ u) φ' X.2.symm
    have hSC : p.IsStronglyCartesian (u ≫ eqToHom X.2.symm) (c.reindexLift u X) :=
      c.isStronglyCartesian _
    exact Functor.IsStronglyCartesian.universal_property' (p := p) (u ≫ eqToHom X.2.symm) g φ'

/-- Functorial action on fiber morphisms induced by strong cartesianness of `c.reindexLift`. -/
noncomputable def cleavageReindexMap {I J : 𝒮} (u : I ⟶ J) {X Y : p.Fiber J} (f : X ⟶ Y) :
    c.reindexObj u X ⟶ c.reindexObj u Y :=
  ⟨by
    have hf : p.IsHomLift (𝟙 J) f.1 := f.2
    have hLift : p.IsHomLift u (c.reindexLift u X ≫ f.1) :=
      IsHomLift.comp_lift_id_right p u (c.reindexLift u X) f.1
    exact Functor.IsStronglyCartesian.map p u (c.reindexLift u Y) (g := 𝟙 I)
      (Category.id_comp u).symm (c.reindexLift u X ≫ f.1),
   by
    have hf : p.IsHomLift (𝟙 J) f.1 := f.2
    have hLift : p.IsHomLift u (c.reindexLift u X ≫ f.1) :=
      IsHomLift.comp_lift_id_right p u (c.reindexLift u X) f.1
    exact Functor.IsStronglyCartesian.map_isHomLift p u (c.reindexLift u Y)
      (Category.id_comp u).symm (c.reindexLift u X ≫ f.1)⟩

/-- Compatibility of `c.cleavageReindexMap u f` with `c.reindexLift`. -/
@[reassoc (attr := simp)]
lemma cleavageReindexMap_comp_lift {I J : 𝒮} (u : I ⟶ J) {X Y : p.Fiber J} (f : X ⟶ Y) :
    (c.cleavageReindexMap u f).1 ≫ c.reindexLift u Y = c.reindexLift u X ≫ f.1 := by
  have hf : p.IsHomLift (𝟙 J) f.1 := f.2
  have hLift : p.IsHomLift u (c.reindexLift u X ≫ f.1) :=
    IsHomLift.comp_lift_id_right p u (c.reindexLift u X) f.1
  dsimp [cleavageReindexMap]
  exact Functor.IsStronglyCartesian.fac p u (c.reindexLift u Y) (Category.id_comp u).symm
    (c.reindexLift u X ≫ f.1)

/-- Fiberwise reindexing functor `p.Fiber J ⥤ p.Fiber I` along `u : I ⟶ J`. -/
@[simps]
noncomputable def reindexFunctor {I J : 𝒮} (u : I ⟶ J) : p.Fiber J ⥤ p.Fiber I where
  obj X := c.reindexObj u X
  map f := c.cleavageReindexMap u f
  map_id X := by
    apply Subtype.ext
    have h1 : p.IsHomLift (𝟙 I) (c.cleavageReindexMap u (𝟙 X)).1 := (c.cleavageReindexMap u (𝟙 X)).2
    have h2 : p.IsHomLift (𝟙 I) (𝟙 (c.reindexObj u X).1) := IsHomLift.id (c.reindexObj u X).2
    exact Functor.IsStronglyCartesian.ext p u (c.reindexLift u X) (𝟙 I)
      (by simp only [cleavageReindexMap_comp_lift, Functor.Fiber.id_val, Category.comp_id,
        Category.id_comp])
  map_comp f g := by
    apply Subtype.ext
    have h1 : p.IsHomLift (𝟙 I) (c.cleavageReindexMap u (f ≫ g)).1 :=
      (c.cleavageReindexMap u (f ≫ g)).2
    have h2 : p.IsHomLift (𝟙 I) (c.cleavageReindexMap u f ≫ c.cleavageReindexMap u g).1 :=
      (c.cleavageReindexMap u f ≫ c.cleavageReindexMap u g).2
    exact Functor.IsStronglyCartesian.ext p u (c.reindexLift u _) (𝟙 I)
      (by simp only [Functor.Fiber.comp_val, Category.assoc, cleavageReindexMap_comp_lift,
        cleavageReindexMap_comp_lift_assoc])

/-- Explicit unfolding of `Functor.Cleavage.reindexFunctor`. -/
lemma reindexFunctor_def {I J : 𝒮} (u : I ⟶ J) :
    c.reindexFunctor u =
      { obj := fun X ↦ c.reindexObj u X, map := fun f ↦ c.cleavageReindexMap u f
        map_id := (c.reindexFunctor u).map_id, map_comp := (c.reindexFunctor u).map_comp } := rfl

end BasicAPI

/-- A cleavage `c : p.Cleavage` is *split* if fiberwise reindexing along identities and
composites satisfies strict object equality and strict lift coherence. -/
class IsSplitCleavage {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage) : Prop where
  /-- Strict identity law on reindexed objects and lifts. -/
  id : ∀ {I : 𝒮} (X : p.Fiber I),
    ∃ h : c.reindexObj (𝟙 I) X = X,
      c.reindexLift (𝟙 I) X = eqToHom (congrArg Subtype.val h) ≫ 𝟙 X.1
  /-- Strict composition law on reindexed objects and lifts. -/
  comp : ∀ {K I J : 𝒮} (v : K ⟶ I) (u : I ⟶ J) (X : p.Fiber J),
    ∃ h : c.reindexObj (v ≫ u) X = c.reindexObj v (c.reindexObj u X),
      c.reindexLift (v ≫ u) X =
        eqToHom (congrArg Subtype.val h) ≫ c.reindexLift v (c.reindexObj u X) ≫
          c.reindexLift u X

/-- Unfolded characterization of `Functor.Cleavage.IsSplitCleavage`. -/
@[grind =]
lemma isSplitCleavage_iff {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage) :
    c.IsSplitCleavage ↔
      (∀ {I : 𝒮} (X : p.Fiber I),
        ∃ h : c.reindexObj (𝟙 I) X = X,
          c.reindexLift (𝟙 I) X = eqToHom (congrArg Subtype.val h) ≫ 𝟙 X.1) ∧
      (∀ {K I J : 𝒮} (v : K ⟶ I) (u : I ⟶ J) (X : p.Fiber J),
        ∃ h : c.reindexObj (v ≫ u) X = c.reindexObj v (c.reindexObj u X),
          c.reindexLift (v ≫ u) X =
            eqToHom (congrArg Subtype.val h) ≫ c.reindexLift v (c.reindexObj u X) ≫
              c.reindexLift u X) :=
  ⟨fun h ↦ ⟨h.id, h.comp⟩, fun ⟨hi, hc⟩ ↦ ⟨hi, hc⟩⟩

namespace IsSplitCleavage

variable {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage) [hc : c.IsSplitCleavage]

private lemma reindexObj_id_eq (I : 𝒮) (X : p.Fiber I) : c.reindexObj (𝟙 I) X = X :=
  (hc.id X).choose

private lemma reindexLift_id_eq (I : 𝒮) (X : p.Fiber I) :
    c.reindexLift (𝟙 I) X =
      eqToHom (congrArg Subtype.val (reindexObj_id_eq c I X)) ≫ 𝟙 X.1 :=
  (hc.id X).choose_spec

private lemma reindexObj_comp_eq {K I J : 𝒮} (v : K ⟶ I) (u : I ⟶ J) (X : p.Fiber J) :
    c.reindexObj (v ≫ u) X = c.reindexObj v (c.reindexObj u X) :=
  (hc.comp v u X).choose

private lemma reindexLift_comp_eq {K I J : 𝒮} (v : K ⟶ I) (u : I ⟶ J) (X : p.Fiber J) :
    c.reindexLift (v ≫ u) X =
      eqToHom (congrArg Subtype.val (reindexObj_comp_eq c v u X)) ≫
        c.reindexLift v (c.reindexObj u X) ≫ c.reindexLift u X :=
  (hc.comp v u X).choose_spec

/-- Strict functorial identity `c.reindexFunctor (𝟙 I) = 𝟭 (p.Fiber I)` for a split cleavage. -/
theorem reindexFunctor_id (I : 𝒮) : c.reindexFunctor (𝟙 I) = 𝟭 (p.Fiber I) := by
  refine Functor.ext (fun X ↦ reindexObj_id_eq c I X) (fun {X Y} f ↦ ?_)
  apply Subtype.ext
  change (c.cleavageReindexMap (𝟙 I) f).1 =
    (eqToHom (reindexObj_id_eq c I X) ≫ f ≫ eqToHom (reindexObj_id_eq c I Y).symm).1
  have h1 : p.IsHomLift (𝟙 I) (c.cleavageReindexMap (𝟙 I) f).1 := (c.cleavageReindexMap (𝟙 I) f).2
  have h2 : p.IsHomLift (𝟙 I)
      (eqToHom (reindexObj_id_eq c I X) ≫ f ≫ eqToHom (reindexObj_id_eq c I Y).symm).1 :=
    (eqToHom (reindexObj_id_eq c I X) ≫ f ≫ eqToHom (reindexObj_id_eq c I Y).symm).2
  apply Functor.IsStronglyCartesian.ext p (𝟙 I) (c.reindexLift (𝟙 I) Y) (𝟙 I)
  rw [cleavageReindexMap_comp_lift, reindexLift_id_eq c I X]
  simp only [Functor.Fiber.comp_val, Functor.Fiber.eqToHom_val, Category.assoc]
  rw [reindexLift_id_eq c I Y]; simp

/-- Strict contravariant functoriality `c.reindexFunctor (v ≫ u) =
c.reindexFunctor u ⋙ c.reindexFunctor v` for a split cleavage. -/
theorem reindexFunctor_comp {K I J : 𝒮} (v : K ⟶ I) (u : I ⟶ J) :
    c.reindexFunctor (v ≫ u) = c.reindexFunctor u ⋙ c.reindexFunctor v := by
  refine Functor.ext (fun X ↦ reindexObj_comp_eq c v u X) (fun {X Y} f ↦ ?_)
  apply Subtype.ext
  change (c.cleavageReindexMap (v ≫ u) f).1 =
    (eqToHom (reindexObj_comp_eq c v u X) ≫ c.cleavageReindexMap v (c.cleavageReindexMap u f) ≫
      eqToHom (reindexObj_comp_eq c v u Y).symm).1
  have h1 : p.IsHomLift (𝟙 K) (c.cleavageReindexMap (v ≫ u) f).1 :=
    (c.cleavageReindexMap (v ≫ u) f).2
  have h2 : p.IsHomLift (𝟙 K)
      (eqToHom (reindexObj_comp_eq c v u X) ≫ c.cleavageReindexMap v (c.cleavageReindexMap u f) ≫
        eqToHom (reindexObj_comp_eq c v u Y).symm).1 :=
    (eqToHom (reindexObj_comp_eq c v u X) ≫ c.cleavageReindexMap v (c.cleavageReindexMap u f) ≫
      eqToHom (reindexObj_comp_eq c v u Y).symm).2
  apply Functor.IsStronglyCartesian.ext p (v ≫ u) (c.reindexLift (v ≫ u) Y) (𝟙 K)
  rw [cleavageReindexMap_comp_lift, reindexLift_comp_eq c v u X]
  simp only [Functor.Fiber.comp_val, Functor.Fiber.eqToHom_val, Category.assoc]
  rw [reindexLift_comp_eq c v u Y]; simp

end IsSplitCleavage

/-- Strict indexed category `𝒮ᵒᵖ ⥤ Cat` associated to a split cleavage `c : p.Cleavage`. -/
@[simps]
noncomputable def toIndexedCat {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage) [c.IsSplitCleavage] :
    𝒮ᵒᵖ ⥤ Cat.{v₂, u₂} where
  obj I := Cat.of (p.Fiber I.unop)
  map u := (c.reindexFunctor u.unop).toCatHom
  map_id I := Cat.ext (by
    simpa [Cat.Hom.id_toFunctor] using IsSplitCleavage.reindexFunctor_id c I.unop)
  map_comp u v := Cat.ext (by
    simpa [Cat.Hom.comp_toFunctor] using IsSplitCleavage.reindexFunctor_comp c v.unop u.unop)

/-- Explicit unfolding of `Functor.Cleavage.toIndexedCat`. -/
lemma toIndexedCat_def {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage) [c.IsSplitCleavage] :
    c.toIndexedCat =
      { obj := fun I ↦ Cat.of (p.Fiber I.unop), map := fun u ↦ (c.reindexFunctor u.unop).toCatHom
        map_id := c.toIndexedCat.map_id, map_comp := c.toIndexedCat.map_comp } := rfl

/-- Indexed category `𝒮ᵒᵖ ⥤ Cat` projected directly from an `IsSplitCleavage` witness. -/
noncomputable abbrev IsSplitCleavage.toIndexedCat {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage}
    (hc : c.IsSplitCleavage) :
    𝒮ᵒᵖ ⥤ Cat.{v₂, u₂} :=
  @Functor.Cleavage.toIndexedCat _ _ _ _ _ c hc

end Functor.Cleavage

/-- Every Grothendieck fibration `p : 𝒳 ⥤ 𝒮` admits a cleavage via chosen pullback lifts. -/
noncomputable def Functor.IsFibered.cleavage (p : 𝒳 ⥤ 𝒮) [p.IsFibered] : p.Cleavage where
  obj u := Functor.IsPreFibered.pullbackObj rfl u
  proj u := Functor.IsPreFibered.pullbackObj_proj rfl u
  lift u := Functor.IsPreFibered.pullbackMap rfl u
  isHomLift _ := inferInstance
  isStronglyCartesian _ := inferInstance

end CleavageAndSplit

section BasedEquivalences

open BasedFunctor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮]

private lemma isStronglyCartesian_comp_eqToHom {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
    {R S S' : 𝒮} {a b : 𝒳} {f : R ⟶ S} {φ : a ⟶ b} (hS : S = S')
    (hsc : p.IsStronglyCartesian f φ) :
    p.IsStronglyCartesian (f ≫ eqToHom hS) φ := by subst hS; simpa using hsc

private lemma isHomLift_id_of_eq {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
    {I J : 𝒮} {a b : 𝒳} {φ : a ⟶ b} (h : J = I) (hφ : p.IsHomLift (𝟙 J) φ) :
    p.IsHomLift (𝟙 I) φ := by
  subst h; exact hφ

private lemma isHomLift_comp_lift_id_right {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
    {R S : 𝒮} {a b c : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) (ψ : b ⟶ c)
    (hφ : p.IsHomLift f φ) (hψ : p.IsHomLift (𝟙 S) ψ) :
    p.IsHomLift f (φ ≫ ψ) :=
  @IsHomLift.comp_lift_id_right _ _ _ _ p _ _ _ _ _ f φ hφ ψ hψ

private lemma isHomLift_comp_lift_id_left {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
    {R S : 𝒮} {a b c : 𝒳} (f : R ⟶ S) (ψ : b ⟶ c) (φ : a ⟶ b)
    (hψ : p.IsHomLift f ψ) (hφ : p.IsHomLift (𝟙 R) φ) :
    p.IsHomLift f (φ ≫ ψ) :=
  @IsHomLift.comp_lift_id_left _ _ _ _ p _ _ _ _ _ f ψ hψ φ hφ

private lemma isHomLift_comp_of_lift_id {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
    (R : 𝒮) {a b c : 𝒳} (φ : a ⟶ b) (ψ : b ⟶ c)
    (hφ : p.IsHomLift (𝟙 R) φ) (hψ : p.IsHomLift (𝟙 R) ψ) :
    p.IsHomLift (𝟙 R) (φ ≫ ψ) :=
  @IsHomLift.comp_of_lift_id _ _ _ _ p R _ _ _ φ ψ hφ hψ

private lemma basedFunctor_isHomLift_map {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    {𝒴 : Type u₃} [Category.{v₃} 𝒴] {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (F : BasedCategory.ofFunctor p ⥤ᵇ BasedCategory.ofFunctor q)
    {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) (h : p.IsHomLift f φ) :
    q.IsHomLift f (F.map φ) :=
  @BasedFunctor.preserves_isHomLift _ _ _ _ F _ _ _ _ f φ h

private lemma basedFunctor_isHomLift_of_map {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    {𝒴 : Type u₃} [Category.{v₃} 𝒴] {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (F : BasedCategory.ofFunctor p ⥤ᵇ BasedCategory.ofFunctor q)
    {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) (h : q.IsHomLift f (F.map φ)) :
    p.IsHomLift f φ :=
  @BasedFunctor.isHomLift_map _ _ _ _ F _ _ _ _ f φ h

private lemma basedFunctor_isHomLift_iff {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    {𝒴 : Type u₃} [Category.{v₃} 𝒴] {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮}
    (F : BasedCategory.ofFunctor p ⥤ᵇ BasedCategory.ofFunctor q)
    {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b) :
    q.IsHomLift f (F.map φ) ↔ p.IsHomLift f φ :=
  ⟨basedFunctor_isHomLift_of_map F f φ, basedFunctor_isHomLift_map F f φ⟩

/-- An equivalence of categories over a fixed base `𝒮` between `p : 𝒳 ⥤ 𝒮` and `q : 𝒴 ⥤ 𝒮`
consists of based functors in both directions together with based natural isomorphisms for the
unit and counit. -/
structure BasedEquivalence {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒴 : Type u₃} [Category.{v₃} 𝒴]
    (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒮) where
  /-- Forward based functor over `𝒮`. -/
  functor : BasedCategory.ofFunctor p ⥤ᵇ BasedCategory.ofFunctor q
  /-- Inverse based functor over `𝒮`. -/
  inverse : BasedCategory.ofFunctor q ⥤ᵇ BasedCategory.ofFunctor p
  /-- Unit based natural isomorphism. -/
  unitIso : BasedFunctor.id (BasedCategory.ofFunctor p) ≅ functor ⋙ inverse
  /-- Counit based natural isomorphism. -/
  counitIso : inverse ⋙ functor ≅ BasedFunctor.id (BasedCategory.ofFunctor q)

namespace BasedEquivalence

section Operations

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {𝒴 : Type u₃} [Category.{v₃} 𝒴]
  {𝒵 : Type u₄} [Category.{v₄} 𝒵] {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒮} {r : 𝒵 ⥤ 𝒮}

/-- Reflexive based equivalence on `p : 𝒳 ⥤ 𝒮`. -/
@[refl, simps]
def basedRefl (p : 𝒳 ⥤ 𝒮) : BasedEquivalence p p where
  functor := BasedFunctor.id (BasedCategory.ofFunctor p)
  inverse := BasedFunctor.id (BasedCategory.ofFunctor p)
  unitIso := BasedNatIso.id _
  counitIso := BasedNatIso.id _

/-- Symmetry of `BasedEquivalence`. -/
@[symm, simps]
def basedSymm (e : BasedEquivalence p q) : BasedEquivalence q p where
  functor := e.inverse
  inverse := e.functor
  unitIso := e.counitIso.symm
  counitIso := e.unitIso.symm

private lemma based_trans_hom_inv_id {C D E : Type*} [Category C] [Category D] [Category E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    {a : C} {uH : a ⟶ G₁.obj (F₁.obj a)} {uI : G₁.obj (F₁.obj a) ⟶ a}
    {vH : F₁.obj a ⟶ G₂.obj (F₂.obj (F₁.obj a))}
    {vI : G₂.obj (F₂.obj (F₁.obj a)) ⟶ F₁.obj a}
    (hu : uH ≫ uI = 𝟙 a) (hv : vH ≫ vI = 𝟙 (F₁.obj a)) :
    (uH ≫ G₁.map vH) ≫ (G₁.map vI ≫ uI) = 𝟙 a := by
  rw [Category.assoc, ← Category.assoc (G₁.map vH), ← G₁.map_comp, hv, G₁.map_id,
    Category.id_comp, hu]

private lemma based_trans_inv_hom_id {C D E : Type*} [Category C] [Category D] [Category E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    {a : C} {uH : a ⟶ G₁.obj (F₁.obj a)} {uI : G₁.obj (F₁.obj a) ⟶ a}
    {vH : F₁.obj a ⟶ G₂.obj (F₂.obj (F₁.obj a))}
    {vI : G₂.obj (F₂.obj (F₁.obj a)) ⟶ F₁.obj a}
    (hu : uI ≫ uH = 𝟙 (G₁.obj (F₁.obj a)))
    (hv : vI ≫ vH = 𝟙 (G₂.obj (F₂.obj (F₁.obj a)))) :
    (G₁.map vI ≫ uI) ≫ (uH ≫ G₁.map vH) = 𝟙 (G₁.obj (G₂.obj (F₂.obj (F₁.obj a)))) := by
  rw [Category.assoc, ← Category.assoc uI, hu, Category.id_comp, ← G₁.map_comp, hv, G₁.map_id]

private lemma based_trans_unit_nat {C D E : Type*} [Category C] [Category D] [Category E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    (η₁ : 𝟭 C ⟶ F₁ ⋙ G₁) (η₂ : 𝟭 D ⟶ F₂ ⋙ G₂) {a b : C} (φ : a ⟶ b) :
    (𝟭 C).map φ ≫ (η₁.app b ≫ G₁.map (η₂.app (F₁.obj b))) =
      (η₁.app a ≫ G₁.map (η₂.app (F₁.obj a))) ≫ ((F₁ ⋙ F₂) ⋙ G₂ ⋙ G₁).map φ := by
  simp only [Functor.id_map, Functor.comp_map, ← Category.assoc]
  have hnat1 : φ ≫ η₁.app b = η₁.app a ≫ G₁.map (F₁.map φ) := η₁.naturality φ
  rw [hnat1, Category.assoc, Category.assoc]
  congr 1
  rw [← G₁.map_comp, ← G₁.map_comp]
  exact congrArg G₁.map (η₂.naturality (F₁.map φ))

private lemma based_trans_counit_nat {C D E : Type*} [Category C] [Category D] [Category E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    (ε₁ : G₁ ⋙ F₁ ⟶ 𝟭 D) (ε₂ : G₂ ⋙ F₂ ⟶ 𝟭 E) {a b : E} (φ : a ⟶ b) :
    ((G₂ ⋙ G₁) ⋙ F₁ ⋙ F₂).map φ ≫ (F₂.map (ε₁.app (G₂.obj b)) ≫ ε₂.app b) =
      (F₂.map (ε₁.app (G₂.obj a)) ≫ ε₂.app a) ≫ (𝟭 E).map φ := by
  simp only [Functor.id_map, Functor.comp_map]
  have hnat1 : F₁.map (G₁.map (G₂.map φ)) ≫ ε₁.app (G₂.obj b) =
      ε₁.app (G₂.obj a) ≫ G₂.map φ := ε₁.naturality (G₂.map φ)
  have hnat2 : F₂.map (G₂.map φ) ≫ ε₂.app b = ε₂.app a ≫ φ := ε₂.naturality φ
  rw [← Category.assoc, ← F₂.map_comp, hnat1, F₂.map_comp, Category.assoc, hnat2,
    ← Category.assoc]

/-- Transitivity of `BasedEquivalence`. -/
@[trans]
def basedTrans (e : BasedEquivalence p q) (f : BasedEquivalence q r) : BasedEquivalence p r where
  functor := e.functor ⋙ f.functor
  inverse := f.inverse ⋙ e.inverse
  unitIso :=
    let e1 := e.functor.toFunctor; let e2 := e.inverse.toFunctor
    let f1 := f.functor.toFunctor; let f2 := f.inverse.toFunctor
    let euH := e.unitIso.hom.toNatTrans; let euI := e.unitIso.inv.toNatTrans
    let fuH := f.unitIso.hom.toNatTrans; let fuI := f.unitIso.inv.toNatTrans
    BasedNatIso.mkNatIso
      (NatIso.ofComponents
        (fun a ↦
          { hom := euH.app a ≫ e2.map (fuH.app (e1.obj a))
            inv := e2.map (fuI.app (e1.obj a)) ≫ euI.app a
            hom_inv_id := by
              have hf : fuH.app (e1.obj a) ≫ fuI.app (e1.obj a) = 𝟙 (e1.obj a) :=
                congrArg (fun α ↦ α.toNatTrans.app (e.functor.obj a)) f.unitIso.hom_inv_id
              have he : euH.app a ≫ euI.app a = 𝟙 a :=
                congrArg (fun α ↦ α.toNatTrans.app a) e.unitIso.hom_inv_id
              exact based_trans_hom_inv_id (F₁ := e1) (G₁ := e2) (F₂ := f1) (G₂ := f2) he hf
            inv_hom_id := by
              have hf : fuI.app (e1.obj a) ≫ fuH.app (e1.obj a) =
                  𝟙 (f2.obj (f1.obj (e1.obj a))) :=
                congrArg (fun α ↦ α.toNatTrans.app (e.functor.obj a)) f.unitIso.inv_hom_id
              have he : euI.app a ≫ euH.app a = 𝟙 (e2.obj (e1.obj a)) :=
                congrArg (fun α ↦ α.toNatTrans.app a) e.unitIso.inv_hom_id
              exact based_trans_inv_hom_id (F₁ := e1) (G₁ := e2) (F₂ := f1) (G₂ := f2) he hf })
        (fun {_ _} φ ↦ by
          exact based_trans_unit_nat (F₁ := e1) (G₁ := e2) (F₂ := f1) (G₂ := f2) euH fuH φ))
      (fun a ↦ by
        have h1 : q.IsHomLift (𝟙 (p.obj a)) (f.unitIso.hom.toNatTrans.app (e.functor.obj a)) :=
          f.unitIso.hom.isHomLift (e.functor.w_obj a)
        have h2 : p.IsHomLift (𝟙 (p.obj a))
            (e.inverse.toFunctor.map (f.unitIso.hom.toNatTrans.app (e.functor.obj a))) :=
          basedFunctor_isHomLift_map e.inverse (𝟙 (p.obj a)) _ h1
        have h3 : p.IsHomLift (𝟙 (p.obj a)) (e.unitIso.hom.toNatTrans.app a) :=
          e.unitIso.hom.app_isHomLift a
        exact isHomLift_comp_of_lift_id (p.obj a) _ _ h3 h2)
  counitIso :=
    let e1 := e.functor.toFunctor; let e2 := e.inverse.toFunctor
    let f1 := f.functor.toFunctor; let f2 := f.inverse.toFunctor
    let ecH := e.counitIso.hom.toNatTrans; let ecI := e.counitIso.inv.toNatTrans
    let fcH := f.counitIso.hom.toNatTrans; let fcI := f.counitIso.inv.toNatTrans
    BasedNatIso.mkNatIso
      (NatIso.ofComponents
        (fun a ↦
          { hom := f1.map (ecH.app (f2.obj a)) ≫ fcH.app a
            inv := fcI.app a ≫ f1.map (ecI.app (f2.obj a))
            hom_inv_id := by
              have hf : fcH.app a ≫ fcI.app a = 𝟙 (f1.obj (f2.obj a)) :=
                congrArg (fun α ↦ α.toNatTrans.app a) f.counitIso.hom_inv_id
              have he : ecH.app (f2.obj a) ≫ ecI.app (f2.obj a) =
                  𝟙 (e1.obj (e2.obj (f2.obj a))) :=
                congrArg (fun α ↦ α.toNatTrans.app (f.inverse.obj a)) e.counitIso.hom_inv_id
              exact based_trans_inv_hom_id (F₁ := f2) (G₁ := f1) (F₂ := e2) (G₂ := e1) hf he
            inv_hom_id := by
              have hf : fcI.app a ≫ fcH.app a = 𝟙 a :=
                congrArg (fun α ↦ α.toNatTrans.app a) f.counitIso.inv_hom_id
              have he : ecI.app (f2.obj a) ≫ ecH.app (f2.obj a) = 𝟙 (f2.obj a) :=
                congrArg (fun α ↦ α.toNatTrans.app (f.inverse.obj a)) e.counitIso.inv_hom_id
              exact based_trans_hom_inv_id (F₁ := f2) (G₁ := f1) (F₂ := e2) (G₂ := e1) hf he })
        (fun {a b} φ ↦ by
          exact based_trans_counit_nat (F₁ := e1) (G₁ := e2) (F₂ := f1) (G₂ := f2) ecH fcH φ))
      (fun a ↦ by
        have h1 : q.IsHomLift (𝟙 (r.obj a)) (e.counitIso.hom.toNatTrans.app (f.inverse.obj a)) :=
          e.counitIso.hom.isHomLift (f.inverse.w_obj a)
        have h2 : r.IsHomLift (𝟙 (r.obj a))
            (f.functor.toFunctor.map (e.counitIso.hom.toNatTrans.app (f.inverse.obj a))) :=
          basedFunctor_isHomLift_map f.functor (𝟙 (r.obj a)) _ h1
        have h3 : r.IsHomLift (𝟙 (r.obj a)) (f.counitIso.hom.toNatTrans.app a) :=
          f.counitIso.hom.app_isHomLift a
        exact isHomLift_comp_of_lift_id (r.obj a) _ _ h2 h3)

/-- Underlying half-adjoint equivalence `𝒳 ≌ 𝒴` extracted from `e : BasedEquivalence p q`. -/
def basedToEquivalence (e : BasedEquivalence p q) : 𝒳 ≌ 𝒴 :=
  Equivalence.mk e.functor.toFunctor e.inverse.toFunctor
    ((BasedNatTrans.forgetful _ _).mapIso e.unitIso)
    ((BasedNatTrans.forgetful _ _).mapIso e.counitIso)

/-- `e.basedToEquivalence.functor` is definitionally `e.functor.toFunctor`. -/
@[simp] lemma basedToEquivalence_functor (e : BasedEquivalence p q) :
    e.basedToEquivalence.functor = e.functor.toFunctor := rfl

/-- `e.basedToEquivalence.inverse` is definitionally `e.inverse.toFunctor`. -/
@[simp] lemma basedToEquivalence_inverse (e : BasedEquivalence p q) :
    e.basedToEquivalence.inverse = e.inverse.toFunctor := rfl

/-- The refined inverse unit of `e.basedToEquivalence` lifts `𝟙 (p.obj a)`. -/
instance basedToEquivalence_unitInv_isHomLift (e : BasedEquivalence p q) (a : 𝒳) :
    p.IsHomLift (𝟙 (p.obj a)) (e.basedToEquivalence.unitInv.app a) := by
  have hc : q.IsHomLift (𝟙 (p.obj a)) (e.basedToEquivalence.counit.app (e.functor.obj a)) := by
    change q.IsHomLift (𝟙 (p.obj a)) (e.counitIso.hom.toNatTrans.app (e.functor.obj a))
    exact e.counitIso.hom.isHomLift (e.functor.w_obj a)
  have hfc : q.IsHomLift (𝟙 (p.obj a))
      (e.functor.map (e.basedToEquivalence.unitInv.app a)) := by
    change q.IsHomLift (𝟙 (p.obj a))
      (e.basedToEquivalence.functor.map (e.basedToEquivalence.unitInv.app a))
    rwa [← Equivalence.counit_app_functor]
  exact basedFunctor_isHomLift_of_map e.functor (𝟙 (p.obj a))
    (e.basedToEquivalence.unitInv.app a) hfc

/-- The refined unit isomorphism of `e.basedToEquivalence` lifts `𝟙 (p.obj a)`. -/
instance basedToEquivalence_unit_isHomLift (e : BasedEquivalence p q) (a : 𝒳) :
    p.IsHomLift (𝟙 (p.obj a)) (e.basedToEquivalence.unit.app a) :=
  have _ : p.IsHomLift (𝟙 (p.obj a)) (e.basedToEquivalence.unitIso.symm.app a).hom :=
    basedToEquivalence_unitInv_isHomLift e a
  IsHomLift.lift_id_inv (p := p) (p.obj a) (e.basedToEquivalence.unitIso.symm.app a)

/-- The counit of `e.basedToEquivalence` lifts `𝟙 (q.obj b)`. -/
instance basedToEquivalence_counit_isHomLift (e : BasedEquivalence p q) (b : 𝒴) :
    q.IsHomLift (𝟙 (q.obj b)) (e.basedToEquivalence.counit.app b) := by
  change q.IsHomLift (𝟙 (q.obj b)) (e.counitIso.hom.toNatTrans.app b)
  exact e.counitIso.hom.app_isHomLift b

/-- The inverse counit of `e.basedToEquivalence` lifts `𝟙 (q.obj b)`. -/
instance basedToEquivalence_counitInv_isHomLift (e : BasedEquivalence p q) (b : 𝒴) :
    q.IsHomLift (𝟙 (q.obj b)) (e.basedToEquivalence.counitInv.app b) :=
  have _ : q.IsHomLift (𝟙 (q.obj b)) (e.basedToEquivalence.counitIso.app b).hom :=
    basedToEquivalence_counit_isHomLift e b
  IsHomLift.lift_id_inv (p := q) (q.obj b) (e.basedToEquivalence.counitIso.app b)

/-- Fiber equivalence `p.Fiber I ≌ q.Fiber I` induced over each base object `I : 𝒮`. -/
def basedFiberEquiv (e : BasedEquivalence p q) (I : 𝒮) : p.Fiber I ≌ q.Fiber I where
  functor :=
    { obj := fun X ↦ ⟨e.functor.obj X.1, (e.functor.w_obj X.1).trans X.2⟩
      map := fun φ ↦
        ⟨e.functor.map φ.1, by exact basedFunctor_isHomLift_map e.functor (𝟙 I) φ.1 φ.2⟩
      map_id := fun X ↦ Subtype.ext (e.functor.toFunctor.map_id X.1)
      map_comp := fun f g ↦ Subtype.ext (e.functor.toFunctor.map_comp f.1 g.1) }
  inverse :=
    { obj := fun Y ↦ ⟨e.inverse.obj Y.1, (e.inverse.w_obj Y.1).trans Y.2⟩
      map := fun ψ ↦
        ⟨e.inverse.map ψ.1, by exact basedFunctor_isHomLift_map e.inverse (𝟙 I) ψ.1 ψ.2⟩
      map_id := fun Y ↦ Subtype.ext (e.inverse.toFunctor.map_id Y.1)
      map_comp := fun f g ↦ Subtype.ext (e.inverse.toFunctor.map_comp f.1 g.1) }
  unitIso := NatIso.ofComponents
    (fun X ↦
      { hom := ⟨e.basedToEquivalence.unit.app X.1, by
          exact isHomLift_id_of_eq X.2 (basedToEquivalence_unit_isHomLift e X.1)⟩
        inv := ⟨e.basedToEquivalence.unitInv.app X.1, by
          exact isHomLift_id_of_eq X.2 (basedToEquivalence_unitInv_isHomLift e X.1)⟩
        hom_inv_id := Subtype.ext (e.basedToEquivalence.unitIso_hom_inv_id_app X.1)
        inv_hom_id := Subtype.ext (e.basedToEquivalence.unitIso_inv_hom_id_app X.1) })
    (fun φ ↦ Subtype.ext (e.basedToEquivalence.unit.naturality φ.1))
  counitIso := NatIso.ofComponents
    (fun Y ↦
      { hom := ⟨e.basedToEquivalence.counit.app Y.1, by
          exact isHomLift_id_of_eq Y.2 (basedToEquivalence_counit_isHomLift e Y.1)⟩
        inv := ⟨e.basedToEquivalence.counitInv.app Y.1, by
          exact isHomLift_id_of_eq Y.2 (basedToEquivalence_counitInv_isHomLift e Y.1)⟩
        hom_inv_id := Subtype.ext (e.basedToEquivalence.counitIso_hom_inv_id_app Y.1)
        inv_hom_id := Subtype.ext (e.basedToEquivalence.counitIso_inv_hom_id_app Y.1) })
    (fun ψ ↦ Subtype.ext (e.basedToEquivalence.counit.naturality ψ.1))
  functor_unitIso_comp X := Subtype.ext (e.basedToEquivalence.functor_unitIso_comp X.1)

private lemma equiv_counit_conj {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    {𝒴 : Type u₃} [Category.{v₃} 𝒴] (e' : 𝒳 ≌ 𝒴) {x y : 𝒴} (f : x ⟶ y) :
    e'.counitInv.app x ≫ e'.functor.map (e'.inverse.map f) ≫ e'.counit.app y = f := by
  have hnat : e'.counitInv.app x ≫ e'.functor.map (e'.inverse.map f) =
      f ≫ e'.counitInv.app y := (e'.counitInv.naturality f).symm
  have hinv : e'.counitInv.app y ≫ e'.counit.app y = 𝟙 y := e'.counitIso_inv_hom_id_app y
  rw [← Category.assoc, hnat, Category.assoc, hinv, Category.comp_id]

private lemma equiv_functor_map_conj {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    {𝒴 : Type u₃} [Category.{v₃} 𝒴] (e' : 𝒳 ≌ 𝒴) {a b : 𝒳}
    (ψ : e'.functor.obj a ⟶ e'.functor.obj b) :
    e'.functor.map (e'.unit.app a ≫ e'.inverse.map ψ ≫ e'.unitInv.app b) = ψ := by
  have h1 : e'.functor.map (e'.unit.app a) = e'.counitInv.app (e'.functor.obj a) := by
    have htri : e'.functor.map (e'.unit.app a) ≫ e'.counit.app (e'.functor.obj a) =
        𝟙 (e'.functor.obj a) := e'.functor_unitIso_comp a
    have hci : e'.counit.app (e'.functor.obj a) ≫ e'.counitInv.app (e'.functor.obj a) =
        𝟙 (e'.functor.obj (e'.inverse.obj (e'.functor.obj a))) :=
      e'.counitIso_hom_inv_id_app (e'.functor.obj a)
    calc e'.functor.map (e'.unit.app a)
        = e'.functor.map (e'.unit.app a) ≫
            𝟙 (e'.functor.obj (e'.inverse.obj (e'.functor.obj a))) := (Category.comp_id _).symm
      _ = e'.functor.map (e'.unit.app a) ≫
            (e'.counit.app (e'.functor.obj a) ≫ e'.counitInv.app (e'.functor.obj a)) := by
            rw [← hci]
      _ = (e'.functor.map (e'.unit.app a) ≫ e'.counit.app (e'.functor.obj a)) ≫
            e'.counitInv.app (e'.functor.obj a) := (Category.assoc _ _ _).symm
      _ = 𝟙 (e'.functor.obj a) ≫ e'.counitInv.app (e'.functor.obj a) := by rw [htri]
      _ = e'.counitInv.app (e'.functor.obj a) := Category.id_comp _
  rw [e'.functor.map_comp, e'.functor.map_comp, h1, ← e'.counit_app_functor]
  exact equiv_counit_conj e' ψ

private lemma equiv_inverse_map_conj {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    {𝒴 : Type u₃} [Category.{v₃} 𝒴] (e' : 𝒳 ≌ 𝒴) {a b : 𝒳} (φ : a ⟶ b) :
    e'.unit.app a ≫ e'.inverse.map (e'.functor.map φ) ≫ e'.unitInv.app b = φ := by
  have hnat : φ ≫ e'.unit.app b = e'.unit.app a ≫ e'.inverse.map (e'.functor.map φ) :=
    e'.unit.naturality φ
  rw [← Category.assoc, ← hnat, Category.assoc, e'.unitIso_hom_inv_id_app, Category.comp_id]

/-- Equivalence on hom-sets `{ φ : a ⟶ b // p.IsHomLift u φ }` induced by `e.functor`. -/
def homLiftEquiv (e : BasedEquivalence p q) {R S : 𝒮} {a b : 𝒳} (u : R ⟶ S) :
    { φ : a ⟶ b // p.IsHomLift u φ } ≃
      { ψ : e.functor.obj a ⟶ e.functor.obj b // q.IsHomLift u ψ } where
  toFun φ := ⟨e.functor.map φ.1, by exact basedFunctor_isHomLift_map e.functor u φ.1 φ.2⟩
  invFun ψ :=
    ⟨e.basedToEquivalence.unit.app a ≫
        e.basedToEquivalence.inverse.map ψ.1 ≫ e.basedToEquivalence.unitInv.app b,
      by
        let ψ' : e.basedToEquivalence.functor.obj a ⟶ e.basedToEquivalence.functor.obj b := ψ.1
        have hconj := equiv_functor_map_conj e.basedToEquivalence ψ'
        have hq : q.IsHomLift u (e.basedToEquivalence.functor.map
            (e.basedToEquivalence.unit.app a ≫ e.basedToEquivalence.inverse.map ψ' ≫
              e.basedToEquivalence.unitInv.app b)) := by
          rw [hconj]; exact ψ.2
        exact (basedFunctor_isHomLift_iff e.functor u _).mp hq⟩
  left_inv φ := by exact Subtype.ext (equiv_inverse_map_conj e.basedToEquivalence φ.1)
  right_inv ψ := by
    exact Subtype.ext (equiv_functor_map_conj e.basedToEquivalence
      (ψ.1 : e.basedToEquivalence.functor.obj a ⟶ e.basedToEquivalence.functor.obj b))

/-- `BasedEquivalence` preserves strongly cartesian morphisms. -/
theorem preserves_isStronglyCartesian (e : BasedEquivalence p q) {R S : 𝒮} {a b : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) [hφ_sc : p.IsStronglyCartesian f φ] :
    q.IsStronglyCartesian f (e.functor.map φ) where
  toIsHomLift := basedFunctor_isHomLift_map e.functor f φ hφ_sc.toIsHomLift
  universal_property' {a'} g φ' hφ' := by
    let e' := e.basedToEquivalence
    let φ'₀ : a' ⟶ e'.functor.obj b := φ'
    have hR : p.obj a = R := @IsHomLift.domain_eq _ _ _ _ p _ _ _ _ f φ hφ_sc.toIsHomLift
    have hS : p.obj b = S := @IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ f φ hφ_sc.toIsHomLift
    have hq_obj : q.obj a' = p.obj (e'.inverse.obj a') := (e.inverse.w_obj a').symm
    let g₀ : p.obj (e'.inverse.obj a') ⟶ R := eqToHom hq_obj.symm ≫ g
    let ψ' : e'.inverse.obj a' ⟶ b := e'.inverse.map φ'₀ ≫ e'.unitInv.app b
    have hinv_lift : p.IsHomLift (g₀ ≫ f) (e'.inverse.map φ'₀) := by
      have h1 : p.IsHomLift (g ≫ f) (e'.inverse.map φ'₀) :=
        basedFunctor_isHomLift_map e.inverse (g ≫ f) φ'₀ hφ'
      simpa [g₀, Category.assoc] using
        IsHomLift.lift_eqToHom_comp p (g ≫ f) (e'.inverse.map φ'₀) hq_obj.symm
    have hunitInv_b : p.IsHomLift (𝟙 S) (e'.unitInv.app b) :=
      isHomLift_id_of_eq hS (basedToEquivalence_unitInv_isHomLift e b)
    have hψ'_lift : p.IsHomLift (g₀ ≫ f) ψ' :=
      isHomLift_comp_lift_id_right (g₀ ≫ f) (e'.inverse.map φ'₀) (e'.unitInv.app b)
        hinv_lift hunitInv_b
    let χ₀ : e'.inverse.obj a' ⟶ a :=
      @Functor.IsStronglyCartesian.map _ _ _ _ p _ _ _ _ f φ hφ_sc _ _ g₀ (g₀ ≫ f) rfl ψ' hψ'_lift
    have hχ₀_lift_raw : p.IsHomLift g₀ χ₀ :=
      @Functor.IsStronglyCartesian.map_isHomLift _ _ _ _ p _ _ _ _ f φ hφ_sc _ _ g₀ (g₀ ≫ f)
        rfl ψ' hψ'_lift
    have hχ₀_lift : p.IsHomLift g χ₀ :=
      (IsHomLift.lift_eqToHom_comp_iff p g χ₀ hq_obj.symm).mp hχ₀_lift_raw
    have hχ₀_fac : χ₀ ≫ φ = ψ' :=
      @Functor.IsStronglyCartesian.fac _ _ _ _ p _ _ _ _ f φ hφ_sc _ _ g₀ (g₀ ≫ f) rfl ψ' hψ'_lift
    let χ : a' ⟶ e'.functor.obj a := e'.counitInv.app a' ≫ e'.functor.map χ₀
    have hχ_lift : q.IsHomLift g χ := by
      have h1 : q.IsHomLift (𝟙 (q.obj a')) (e'.counitInv.app a') :=
        basedToEquivalence_counitInv_isHomLift e a'
      have h2 : q.IsHomLift g (e'.functor.map χ₀) :=
        basedFunctor_isHomLift_map e.functor g χ₀ hχ₀_lift
      simpa using isHomLift_comp_lift_id_left g (e'.functor.map χ₀) (e'.counitInv.app a') h2 h1
    have hχ_fac : χ ≫ e.functor.map φ = φ' := by
      change (e'.counitInv.app a' ≫ e'.functor.map χ₀) ≫ e'.functor.map φ = φ'₀
      rw [Category.assoc, ← e'.functor.map_comp, hχ₀_fac, e'.functor.map_comp,
        ← e'.counit_app_functor]
      exact equiv_counit_conj e' φ'₀
    refine ⟨χ, ⟨hχ_lift, hχ_fac⟩, ?_⟩
    rintro χ' ⟨hχ'_lift, hχ'_fac⟩
    let χ'₀' : a' ⟶ e'.functor.obj a := χ'
    let χ'₀ : e'.inverse.obj a' ⟶ a := e'.inverse.map χ'₀' ≫ e'.unitInv.app a
    have hunitInv_a : p.IsHomLift (𝟙 R) (e'.unitInv.app a) :=
      isHomLift_id_of_eq hR (basedToEquivalence_unitInv_isHomLift e a)
    have hχ'₀_lift : p.IsHomLift g₀ χ'₀ := by
      have h1 : p.IsHomLift g (e'.inverse.map χ'₀') :=
        basedFunctor_isHomLift_map e.inverse g χ'₀' hχ'_lift
      have h2 : p.IsHomLift g χ'₀ :=
        isHomLift_comp_lift_id_right g (e'.inverse.map χ'₀') (e'.unitInv.app a) h1 hunitInv_a
      simpa [g₀] using IsHomLift.lift_eqToHom_comp p g χ'₀ hq_obj.symm
    have hχ'₀_fac : χ'₀ ≫ φ = ψ' := by
      change (e'.inverse.map χ'₀' ≫ e'.unitInv.app a) ≫ φ = e'.inverse.map φ'₀ ≫ e'.unitInv.app b
      rw [Category.assoc, ← e'.unitInv_naturality φ, ← Category.assoc, ← e'.inverse.map_comp]
      have hf : χ'₀' ≫ e'.functor.map φ = φ'₀ := hχ'_fac
      rw [hf]
    have hχ'₀_eq : χ'₀ = χ₀ :=
      @Functor.IsStronglyCartesian.map_uniq _ _ _ _ p _ _ _ _ f φ hφ_sc _ _ g₀ (g₀ ≫ f) rfl ψ'
        hψ'_lift χ'₀ hχ'₀_lift hχ'₀_fac
    have hχ'_eq : χ' = e'.counitInv.app a' ≫ e'.functor.map χ'₀ := by
      change χ'₀' = e'.counitInv.app a' ≫ e'.functor.map
        (e'.inverse.map χ'₀' ≫ e'.unitInv.app a)
      rw [e'.functor.map_comp, ← e'.counit_app_functor]
      exact (equiv_counit_conj e' χ'₀').symm
    exact hχ'_eq.trans (congrArg (fun k ↦ e'.counitInv.app a' ≫ e'.functor.map k) hχ'₀_eq)

/-- `BasedEquivalence` preserves cartesian morphisms. -/
theorem preserves_isCartesian (e : BasedEquivalence p q) {R S : 𝒮} {a b : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) [hφ_c : p.IsCartesian f φ] :
    q.IsCartesian f (e.functor.map φ) where
  toIsHomLift := basedFunctor_isHomLift_map e.functor f φ hφ_c.toIsHomLift
  universal_property {a'} φ' hφ' := by
    let e' := e.basedToEquivalence
    let φ'₀ : a' ⟶ e'.functor.obj b := φ'
    have hR : p.obj a = R := @IsHomLift.domain_eq _ _ _ _ p _ _ _ _ f φ hφ_c.toIsHomLift
    have hS : p.obj b = S := @IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ f φ hφ_c.toIsHomLift
    let ψ' : e'.inverse.obj a' ⟶ b := e'.inverse.map φ'₀ ≫ e'.unitInv.app b
    have hunitInv_b : p.IsHomLift (𝟙 S) (e'.unitInv.app b) :=
      isHomLift_id_of_eq hS (basedToEquivalence_unitInv_isHomLift e b)
    have hinv_φ' : p.IsHomLift f (e'.inverse.map φ'₀) :=
      basedFunctor_isHomLift_map e.inverse f φ'₀ hφ'
    have hψ'_lift : p.IsHomLift f ψ' :=
      isHomLift_comp_lift_id_right f (e'.inverse.map φ'₀) (e'.unitInv.app b) hinv_φ' hunitInv_b
    let χ₀ : e'.inverse.obj a' ⟶ a :=
      @Functor.IsCartesian.map _ _ _ _ p _ _ _ _ f φ hφ_c _ ψ' hψ'_lift
    have hχ₀_lift : p.IsHomLift (𝟙 R) χ₀ :=
      @Functor.IsCartesian.map_isHomLift _ _ _ _ p _ _ _ _ f φ hφ_c _ ψ' hψ'_lift
    have hχ₀_fac : χ₀ ≫ φ = ψ' :=
      @Functor.IsCartesian.fac _ _ _ _ p _ _ _ _ f φ hφ_c _ ψ' hψ'_lift
    let χ : a' ⟶ e'.functor.obj a := e'.counitInv.app a' ≫ e'.functor.map χ₀
    have hqa' : q.obj a' = R := @IsHomLift.domain_eq _ _ _ _ q _ _ _ _ f φ' hφ'
    have hχ_lift : q.IsHomLift (𝟙 R) χ := by
      have h1 : q.IsHomLift (𝟙 R) (e'.counitInv.app a') :=
        isHomLift_id_of_eq hqa' (basedToEquivalence_counitInv_isHomLift e a')
      have h2 : q.IsHomLift (𝟙 R) (e'.functor.map χ₀) :=
        basedFunctor_isHomLift_map e.functor (𝟙 R) χ₀ hχ₀_lift
      exact isHomLift_comp_of_lift_id R (e'.counitInv.app a') (e'.functor.map χ₀) h1 h2
    have hχ_fac : χ ≫ e.functor.map φ = φ' := by
      change (e'.counitInv.app a' ≫ e'.functor.map χ₀) ≫ e'.functor.map φ = φ'₀
      rw [Category.assoc, ← e'.functor.map_comp, hχ₀_fac, e'.functor.map_comp,
        ← e'.counit_app_functor]
      exact equiv_counit_conj e' φ'₀
    refine ⟨χ, ⟨hχ_lift, hχ_fac⟩, ?_⟩
    rintro χ' ⟨hχ'_lift, hχ'_fac⟩
    let χ'₀' : a' ⟶ e'.functor.obj a := χ'
    let χ'₀ : e'.inverse.obj a' ⟶ a := e'.inverse.map χ'₀' ≫ e'.unitInv.app a
    have hunitInv_a : p.IsHomLift (𝟙 R) (e'.unitInv.app a) :=
      isHomLift_id_of_eq hR (basedToEquivalence_unitInv_isHomLift e a)
    have hinv_χ' : p.IsHomLift (𝟙 R) (e'.inverse.map χ'₀') :=
      basedFunctor_isHomLift_map e.inverse (𝟙 R) χ'₀' hχ'_lift
    have hχ'₀_lift : p.IsHomLift (𝟙 R) χ'₀ :=
      isHomLift_comp_lift_id_right (𝟙 R) (e'.inverse.map χ'₀') (e'.unitInv.app a)
        hinv_χ' hunitInv_a
    have hχ'₀_fac : χ'₀ ≫ φ = ψ' := by
      change (e'.inverse.map χ'₀' ≫ e'.unitInv.app a) ≫ φ = e'.inverse.map φ'₀ ≫ e'.unitInv.app b
      rw [Category.assoc, ← e'.unitInv_naturality φ, ← Category.assoc, ← e'.inverse.map_comp]
      have hf : χ'₀' ≫ e'.functor.map φ = φ'₀ := hχ'_fac
      rw [hf]
    have hχ'₀_eq : χ'₀ = χ₀ :=
      @Functor.IsCartesian.map_uniq _ _ _ _ p _ _ _ _ f φ hφ_c _ ψ' hψ'_lift χ'₀ hχ'₀_lift
        hχ'₀_fac
    have hχ'_eq : χ' = e'.counitInv.app a' ≫ e'.functor.map χ'₀ := by
      change χ'₀' = e'.counitInv.app a' ≫ e'.functor.map
        (e'.inverse.map χ'₀' ≫ e'.unitInv.app a)
      rw [e'.functor.map_comp, ← e'.counit_app_functor]
      exact (equiv_counit_conj e' χ'₀').symm
    exact hχ'_eq.trans (congrArg (fun k ↦ e'.counitInv.app a' ≫ e'.functor.map k) hχ'₀_eq)

/-- A morphism `φ` in `𝒳` is strongly `p`-cartesian over `f` if and only if `e.functor.map φ` is
strongly `q`-cartesian over `f`. -/
theorem isStronglyCartesian_map_iff (e : BasedEquivalence p q) {R S : 𝒮} {a b : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) :
    q.IsStronglyCartesian f (e.functor.map φ) ↔ p.IsStronglyCartesian f φ := by
  refine ⟨fun hq ↦ ?_, fun hp ↦ preserves_isStronglyCartesian e f φ⟩
  let e' := e.basedToEquivalence
  have hinv : p.IsStronglyCartesian f (e'.inverse.map (e'.functor.map φ)) :=
    preserves_isStronglyCartesian e.basedSymm f (e.functor.map φ)
  have hR : p.obj a = R :=
    (@IsHomLift.domain_eq _ _ _ _ q _ _ _ _ f (e.functor.map φ)
      hq.toIsHomLift).symm.trans (e.functor.w_obj a) |>.symm
  have hS : p.obj b = S :=
    (@IsHomLift.codomain_eq _ _ _ _ q _ _ _ _ f (e.functor.map φ)
      hq.toIsHomLift).symm.trans (e.functor.w_obj b) |>.symm
  have h2 : p.IsHomLift (𝟙 R) (e'.unit.app a) :=
    isHomLift_id_of_eq hR (basedToEquivalence_unit_isHomLift e a)
  have h3 : p.IsHomLift (𝟙 S) (e'.unit.app b) :=
    isHomLift_id_of_eq hS (basedToEquivalence_unit_isHomLift e b)
  have hi2 : p.IsStronglyCartesian (𝟙 R) (e'.unit.app a) :=
    @Functor.IsStronglyCartesian.of_isIso _ _ _ _ p _ _ _ _ (𝟙 R) (e'.unit.app a) h2 _
  have h_comp : p.IsStronglyCartesian (f ≫ 𝟙 S) (φ ≫ e'.unit.app b) := by
    have h0 : p.IsStronglyCartesian (𝟙 R ≫ f)
        (e'.unit.app a ≫ e'.inverse.map (e'.functor.map φ)) :=
      @Functor.IsStronglyCartesian.comp _ _ _ _ p _ _ _ _ _ _ (𝟙 R) f _ _ hi2 hinv
    have heq : e'.unit.app a ≫ e'.inverse.map (e'.functor.map φ) = φ ≫ e'.unit.app b := by simp
    simpa [heq] using h0
  have hi3 : p.IsStronglyCartesian (𝟙 S) (e'.unit.app b) :=
    @Functor.IsStronglyCartesian.of_isIso _ _ _ _ p _ _ _ _ (𝟙 S) (e'.unit.app b) h3 _
  have h_phi_lift : p.IsHomLift f φ :=
    basedFunctor_isHomLift_of_map e.functor f φ hq.toIsHomLift
  exact @Functor.IsStronglyCartesian.of_comp _ _ _ _ p _ _ _ _ _ _ f (𝟙 S) φ (e'.unit.app b)
    hi3 h_comp h_phi_lift

/-- A morphism `φ` in `𝒳` is `p`-cartesian over `f` if and only if `e.functor.map φ` is
`q`-cartesian over `f`. -/
theorem isCartesian_map_iff (e : BasedEquivalence p q) {R S : 𝒮} {a b : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) :
    q.IsCartesian f (e.functor.map φ) ↔ p.IsCartesian f φ := by
  refine ⟨fun hq ↦ ?_, fun hp ↦ preserves_isCartesian e f φ⟩
  let e' := e.basedToEquivalence
  have hinv : p.IsCartesian f (e'.inverse.map (e'.functor.map φ)) :=
    preserves_isCartesian e.basedSymm f (e.functor.map φ)
  have hR : p.obj a = R :=
    (@IsHomLift.domain_eq _ _ _ _ q _ _ _ _ f (e.functor.map φ)
      hq.toIsHomLift).symm.trans (e.functor.w_obj a) |>.symm
  have hS : p.obj b = S :=
    (@IsHomLift.codomain_eq _ _ _ _ q _ _ _ _ f (e.functor.map φ)
      hq.toIsHomLift).symm.trans (e.functor.w_obj b) |>.symm
  have h2 : p.IsHomLift (𝟙 R) (e'.unit.app a) :=
    isHomLift_id_of_eq hR (basedToEquivalence_unit_isHomLift e a)
  have hc1 : p.IsCartesian f ((e'.unitIso.app a).hom ≫ e'.inverse.map (e'.functor.map φ)) :=
    @Functor.IsCartesian.of_iso_comp _ _ _ _ p _ _ _ _ f (e'.inverse.map (e'.functor.map φ))
      hinv _ (e'.unitIso.app a) h2
  have hc2 : p.IsCartesian f (φ ≫ e'.unit.app b) := by
    have heq : (e'.unitIso.app a).hom ≫ e'.inverse.map (e'.functor.map φ) =
        φ ≫ e'.unit.app b := by simp
    rwa [← heq]
  have h_phi_lift : p.IsHomLift f φ :=
    basedFunctor_isHomLift_of_map e.functor f φ hq.toIsHomLift
  have h3sym : p.IsHomLift (𝟙 S) (e'.unitIso.app b).symm.hom :=
    isHomLift_id_of_eq hS (basedToEquivalence_unitInv_isHomLift e b)
  have hc3 := @Functor.IsCartesian.of_comp_iso _ _ _ _ p _ _ _ _ f (φ ≫ e'.unit.app b)
    hc2 _ (e'.unitIso.app b).symm h3sym
  simpa using hc3

private lemma eq_comp_eqToHom_cancel {C : Type*} [Category C] {a b c : C}
    (f : a ⟶ c) (h : b = c) : (f ≫ eqToHom h.symm) ≫ eqToHom h = f := by subst h; simp

private lemma isFibered_of_basedEquiv {𝒳₁ : Type u₂} [Category.{v₂} 𝒳₁]
    {𝒳₂ : Type u₃} [Category.{v₃} 𝒳₂] {p₁ : 𝒳₁ ⥤ 𝒮} {p₂ : 𝒳₂ ⥤ 𝒮}
    (e : BasedEquivalence p₁ p₂) [p₁.IsFibered] : p₂.IsFibered := by
  refine Functor.IsFibered.of_exists_isStronglyCartesian fun y R f ↦ ?_
  let f' : R ⟶ p₁.obj (e.inverse.obj y) := f ≫ eqToHom (e.inverse.w_obj y).symm
  obtain ⟨x, φ, hφ⟩ := IsPreFibered.exists_isCartesian p₁ rfl f'
  have hφ_sc : p₁.IsStronglyCartesian f' φ := by
    have := hφ; exact Functor.IsFibered.isStronglyCartesian_of_isCartesian p₁ f' φ
  have hφ_sc' : p₁.IsStronglyCartesian f φ :=
    (eq_comp_eqToHom_cancel f (e.inverse.w_obj y)) ▸
      isStronglyCartesian_comp_eqToHom (e.inverse.w_obj y) hφ_sc
  refine ⟨e.functor.obj x, e.functor.map φ ≫ e.basedToEquivalence.counit.app y, ?_⟩
  have hc1 : p₂.IsStronglyCartesian f (e.functor.map φ) := preserves_isStronglyCartesian e f φ
  have hcu : p₂.IsHomLift (𝟙 (p₂.obj y)) (e.basedToEquivalence.counit.app y) :=
    basedToEquivalence_counit_isHomLift e y
  have hc2 : p₂.IsStronglyCartesian (𝟙 (p₂.obj y)) (e.basedToEquivalence.counit.app y) :=
    @Functor.IsStronglyCartesian.of_isIso _ _ _ _ p₂ _ _ _ _ (𝟙 (p₂.obj y))
      (e.basedToEquivalence.counit.app y) hcu _
  simpa using @Functor.IsStronglyCartesian.comp _ _ _ _ p₂ _ _ _ _ _ _ f (𝟙 (p₂.obj y)) _ _
    hc1 hc2

/-- Fiberedness is invariant under `BasedEquivalence`. -/
theorem isFibered_iff (e : BasedEquivalence p q) : p.IsFibered ↔ q.IsFibered :=
  ⟨fun _ ↦ isFibered_of_basedEquiv e, fun _ ↦ isFibered_of_basedEquiv e.basedSymm⟩

end Operations

end BasedEquivalence

end BasedEquivalences

section SplitBundleEquiv

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

private lemma reindexLift_eq_of_eq {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage) {I J : 𝒮} {w₁ w₂ : I ⟶ J}
    (hu : w₁ = w₂) (X : p.Fiber J) :
    eqToHom (by rw [hu]) ≫ c.reindexLift w₂ X = c.reindexLift w₁ X := by subst hu; simp

private def toFiberHom {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage) {I : 𝒮}
    {a b : hc.toIndexedCat.obj (op I)} (f : a ⟶ b) : (a : p.Fiber I) ⟶ (b : p.Fiber I) := f

private lemma toFiberHom_eqToHom {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage) {I : 𝒮}
    {a b : hc.toIndexedCat.obj (op I)} (h : a = b) :
    (toFiberHom hc (eqToHom h : a ⟶ b)).1 =
      eqToHom (congrArg (fun x : p.Fiber I ↦ x.1) h) := by
  subst h; rfl

private lemma toFiberHom_comp {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage) {I : 𝒮}
    {a b d : hc.toIndexedCat.obj (op I)} (f : a ⟶ b) (g : b ⟶ d) :
    (toFiberHom hc (f ≫ g)).1 = (toFiberHom hc f).1 ≫ (toFiberHom hc g).1 := rfl

private lemma toFiberHom_comp_eqToHom_lift {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage)
    {I J : 𝒮} {w₁ w₂ : I ⟶ J} (hu : w₁ = w₂)
    {A : hc.toIndexedCat.obj (op I)} {B : p.Fiber J}
    (f : A ⟶ (hc.toIndexedCat.map w₁.op).toFunctor.obj B)
    (h : (hc.toIndexedCat.map w₁.op).toFunctor.obj B =
      (c.reindexObj w₂ B : hc.toIndexedCat.obj (op I))) :
    (toFiberHom hc (f ≫ eqToHom h)).1 ≫ c.reindexLift w₂ B =
      (toFiberHom hc f).1 ≫ c.reindexLift w₁ B := by
  have h1 : ∀ {D : hc.toIndexedCat.obj (op I)}
      (h' : (hc.toIndexedCat.map w₁.op).toFunctor.obj B = D),
      (toFiberHom hc (f ≫ eqToHom h')).1 =
        (toFiberHom hc f).1 ≫ eqToHom (by subst h'; rfl :
          ((hc.toIndexedCat.map w₁.op).toFunctor.obj B : p.Fiber I).1 = (D : p.Fiber I).1) := by
    intro D h'; subst h'; simp
  exact (congrArg (· ≫ c.reindexLift w₂ B) (h1 h)).trans
    ((Category.assoc _ _ _).trans (congrArg ((toFiberHom hc f).1 ≫ ·)
      (reindexLift_eq_of_eq c hu B)))

private lemma toIndexedCat_map_obj_of_eq {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage)
    {I J : 𝒮} {u₁ u₂ : I ⟶ J} (hu : u₁ = u₂) (Z : p.Fiber J) :
    ((hc.toIndexedCat.map u₁.op).toFunctor.obj Z : hc.toIndexedCat.obj (op I)) =
      (c.reindexObj u₂ Z : hc.toIndexedCat.obj (op I)) := by
  subst hu; rfl

private lemma eqToHom_comp_eqToHom_id {C : Type*} [Category C] {a b : C}
    (h₁ : a = b) (h₂ : b = a) : eqToHom h₁ ≫ eqToHom h₂ ≫ 𝟙 a = 𝟙 a := by
  subst h₁; simp

private lemma eqToHom_comp_eqToHom_mid {C : Type*} [Category C] {a b c d : C}
    (k : a ⟶ b) (h₁ : b = c) (h₂ : c = b) (g : b ⟶ d) :
    (k ≫ eqToHom h₁) ≫ eqToHom h₂ ≫ g = k ≫ g := by
  subst h₁; simp

private lemma eqToHom_comp_eqToHom_right {C : Type*} [Category C] {a b c d : C}
    (k : a ⟶ b) (h₁ : b = c) (h₂ : c = d) (h₃ : d = b) (g : b ⟶ d) :
    ((k ≫ eqToHom h₁) ≫ eqToHom h₂) ≫ eqToHom h₃ ≫ g = k ≫ g := by
  subst h₁ h₂; simp

private lemma scExt {p : 𝒳 ⥤ 𝒮} {R S : 𝒮} {a b : 𝒳} (f : R ⟶ S) (φ : a ⟶ b)
    (hφ : p.IsStronglyCartesian f φ) {R' : 𝒮} {a' : 𝒳} (g : R' ⟶ R) {ψ ψ' : a' ⟶ a}
    (hψ : p.IsHomLift g ψ) (hψ' : p.IsHomLift g ψ') (h : ψ ≫ φ = ψ' ≫ φ) : ψ = ψ' :=
  have := hφ
  have := hψ
  have := hψ'
  Functor.IsStronglyCartesian.ext p f φ g h

private lemma split_indexedBundle_toTotal_comp_id {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage}
    [hc : c.IsSplitCleavage]
    (X : IndexedBundle hc.toIndexedCat) :
    ((𝟙 X : X ⟶ X).fiber : (X.fiber : p.Fiber X.base) ⟶
        c.reindexObj (𝟙 X.base) X.fiber).1 ≫ c.reindexLift (𝟙 X.base) X.fiber = 𝟙 X.fiber.1 := by
  change (toFiberHom hc (𝟙 X : X ⟶ X).fiber).1 ≫ c.reindexLift (𝟙 X.base) X.fiber = 𝟙 X.fiber.1
  obtain ⟨h, hlift⟩ := hc.id X.fiber
  rw [hlift, IndexedBundle.id_fiber, toFiberHom_eqToHom hc]
  exact eqToHom_comp_eqToHom_id _ _

private lemma split_indexedBundle_toTotal_comp {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} [hc : c.IsSplitCleavage]
    {X Y Z : IndexedBundle hc.toIndexedCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((f ≫ g).fiber : (X.fiber : p.Fiber X.base) ⟶
        c.reindexObj (f.base ≫ g.base) Z.fiber).1 ≫
        c.reindexLift (f.base ≫ g.base) Z.fiber =
      (((f.fiber : (X.fiber : p.Fiber X.base) ⟶ c.reindexObj f.base Y.fiber).1 ≫
          c.reindexLift f.base Y.fiber) ≫
        ((g.fiber : (Y.fiber : p.Fiber Y.base) ⟶ c.reindexObj g.base Z.fiber).1 ≫
          c.reindexLift g.base Z.fiber)) := by
  change (toFiberHom hc (f ≫ g).fiber).1 ≫ c.reindexLift (f.base ≫ g.base) Z.fiber =
    ((toFiberHom hc f.fiber).1 ≫ c.reindexLift f.base Y.fiber) ≫
      ((toFiberHom hc g.fiber).1 ≫ c.reindexLift g.base Z.fiber)
  obtain ⟨h, hlift⟩ := hc.comp f.base g.base Z.fiber
  rw [IndexedBundle.comp_fiber, hlift, toFiberHom_comp, toFiberHom_comp, toFiberHom_eqToHom hc]
  have hmap : (toFiberHom hc ((hc.toIndexedCat.map f.base.op).toFunctor.map g.fiber)).1 =
      (c.cleavageReindexMap f.base (toFiberHom hc g.fiber)).1 := rfl
  rw [hmap]
  have h3 : (c.cleavageReindexMap f.base (toFiberHom hc g.fiber)).1 ≫
      c.reindexLift f.base (c.reindexObj g.base Z.fiber) ≫ c.reindexLift g.base Z.fiber =
      c.reindexLift f.base Y.fiber ≫
        ((toFiberHom hc g.fiber).1 ≫ c.reindexLift g.base Z.fiber) :=
    Functor.Cleavage.cleavageReindexMap_comp_lift_assoc c f.base (toFiberHom hc g.fiber)
      (c.reindexLift g.base Z.fiber)
  calc ((toFiberHom hc f.fiber).1 ≫ (c.cleavageReindexMap f.base (toFiberHom hc g.fiber)).1 ≫
        eqToHom (congrArg (fun x : p.Fiber X.base ↦ x.1) h.symm)) ≫
        eqToHom (congrArg Subtype.val h) ≫
          c.reindexLift f.base (c.reindexObj g.base Z.fiber) ≫ c.reindexLift g.base Z.fiber
      = (toFiberHom hc f.fiber).1 ≫ (((c.cleavageReindexMap f.base (toFiberHom hc g.fiber)).1 ≫
          eqToHom (congrArg (fun x : p.Fiber X.base ↦ x.1) h.symm)) ≫
          eqToHom (congrArg Subtype.val h) ≫
            c.reindexLift f.base (c.reindexObj g.base Z.fiber) ≫
              c.reindexLift g.base Z.fiber) := by simp only [Category.assoc]
    _ = (toFiberHom hc f.fiber).1 ≫ ((c.cleavageReindexMap f.base (toFiberHom hc g.fiber)).1 ≫
          (c.reindexLift f.base (c.reindexObj g.base Z.fiber) ≫
            c.reindexLift g.base Z.fiber)) := by
          congr 1; exact eqToHom_comp_eqToHom_mid _ _ _ _
    _ = ((toFiberHom hc f.fiber).1 ≫ c.reindexLift f.base Y.fiber) ≫
          ((toFiberHom hc g.fiber).1 ≫ c.reindexLift g.base Z.fiber) :=
          (congrArg ((toFiberHom hc f.fiber).1 ≫ ·) h3).trans (Category.assoc _ _ _).symm

/-- Comparison functor `IndexedBundle hc.toIndexedCat ⥤ 𝒳` for a split cleavage `c`. -/
@[simps]
noncomputable def Functor.Cleavage.IsSplitCleavage.toTotal {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage}
    (hc : c.IsSplitCleavage) : IndexedBundle hc.toIndexedCat ⥤ 𝒳 where
  obj X := X.fiber.1
  map {X Y} f := ((f.fiber : (X.fiber : p.Fiber X.base) ⟶
    c.reindexObj f.base Y.fiber)).1 ≫ c.reindexLift f.base _
  map_id X := by exact split_indexedBundle_toTotal_comp_id X
  map_comp f g := by exact split_indexedBundle_toTotal_comp f g

/-- Canonical object `⟨x, rfl⟩` in `p.Fiber (p.obj x)`. -/
def Functor.Fiber.ofFiberObj {p : 𝒳 ⥤ 𝒮} (x : 𝒳) : p.Fiber (p.obj x) := ⟨x, rfl⟩

@[simp] lemma Functor.Fiber.ofFiberObj_coe {p : 𝒳 ⥤ 𝒮} (x : 𝒳) :
    (Functor.Fiber.ofFiberObj (p := p) x).1 = x := rfl

/-- Fiber morphism part of `Functor.Cleavage.IsSplitCleavage.fromTotal`. -/
noncomputable def Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap {p : 𝒳 ⥤ 𝒮}
    (c : p.Cleavage)
    {x y : 𝒳} (φ : x ⟶ y) :
    Functor.Fiber.ofFiberObj (p := p) x ⟶ c.reindexObj (p.map φ) (Functor.Fiber.ofFiberObj y) :=
  ⟨@Functor.IsStronglyCartesian.map _ _ _ _ p _ _ _ _ (p.map φ)
      (c.reindexLift (p.map φ) (Functor.Fiber.ofFiberObj y))
      (c.reindexLift_isStronglyCartesian (p.map φ) (Functor.Fiber.ofFiberObj y))
      (p.obj x) x (𝟙 (p.obj x)) (p.map φ) (Category.id_comp _).symm φ (IsHomLift.map (p := p) φ),
   @Functor.IsStronglyCartesian.map_isHomLift _ _ _ _ p _ _ _ _ (p.map φ)
      (c.reindexLift (p.map φ) (Functor.Fiber.ofFiberObj y))
      (c.reindexLift_isStronglyCartesian (p.map φ) (Functor.Fiber.ofFiberObj y))
      (p.obj x) x (𝟙 (p.obj x)) (p.map φ) (Category.id_comp _).symm φ (IsHomLift.map (p := p) φ)⟩

/-- Factorization of `φ` through `fromTotalFiberMap` and `c.reindexLift`. -/
@[reassoc (attr := simp)]
lemma Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap_fac {p : 𝒳 ⥤ 𝒮} (c : p.Cleavage)
    {x y : 𝒳} (φ : x ⟶ y) :
    (Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap c φ).1 ≫
      c.reindexLift (p.map φ) (Functor.Fiber.ofFiberObj y) = φ :=
  @Functor.IsStronglyCartesian.fac _ _ _ _ p _ _ _ _ (p.map φ)
    (c.reindexLift (p.map φ) (Functor.Fiber.ofFiberObj y))
    (c.reindexLift_isStronglyCartesian (p.map φ) (Functor.Fiber.ofFiberObj y))
    (p.obj x) x (𝟙 (p.obj x)) (p.map φ) (Category.id_comp _).symm φ (IsHomLift.map (p := p) φ)

private noncomputable def fromTotalObj {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage)
    (x : 𝒳) : IndexedBundle hc.toIndexedCat :=
  ⟨p.obj x, Functor.Fiber.ofFiberObj x⟩

private noncomputable def fromTotalMap {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage)
    {x y : 𝒳} (φ : x ⟶ y) : fromTotalObj hc x ⟶ fromTotalObj hc y :=
  ⟨p.map φ, Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap c φ⟩

private lemma fromTotal_map_id {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage) (x : 𝒳) :
    fromTotalMap hc (𝟙 x) = 𝟙 (fromTotalObj hc x) := by
  refine IndexedBundle.hom_ext (p.map_id x) ?_
  let lhs : Functor.Fiber.ofFiberObj (p := p) x ⟶
      c.reindexObj (p.map (𝟙 x)) (Functor.Fiber.ofFiberObj x) :=
    (fromTotalMap hc (𝟙 x)).fiber
  let rhs : Functor.Fiber.ofFiberObj (p := p) x ⟶
      c.reindexObj (p.map (𝟙 x)) (Functor.Fiber.ofFiberObj x) :=
    toFiberHom hc (IndexedBundle.Hom.fiber (𝟙 (fromTotalObj hc x)) ≫
      eqToHom (by
        dsimp only [fromTotalObj]
        change (hc.toIndexedCat.map (𝟙 (p.obj x)).op).toFunctor.obj _ =
          (hc.toIndexedCat.map (p.map (𝟙 x)).op).toFunctor.obj _
        rw [p.map_id]))
  change lhs = rhs
  apply Subtype.ext
  apply scExt (p.map (𝟙 x)) (c.reindexLift (p.map (𝟙 x)) (Functor.Fiber.ofFiberObj x))
    (c.reindexLift_isStronglyCartesian (p.map (𝟙 x)) (Functor.Fiber.ofFiberObj x))
    (𝟙 (p.obj x)) lhs.2 rhs.2
  have hl : lhs.1 ≫ c.reindexLift (p.map (𝟙 x)) (Functor.Fiber.ofFiberObj x) = 𝟙 x :=
    Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap_fac c (𝟙 x)
  have hr : rhs.1 ≫ c.reindexLift (p.map (𝟙 x)) (Functor.Fiber.ofFiberObj x) = 𝟙 x :=
    (toFiberHom_comp_eqToHom_lift hc (p.map_id x).symm
      (IndexedBundle.Hom.fiber (𝟙 (fromTotalObj hc x))) _).trans
      (split_indexedBundle_toTotal_comp_id (fromTotalObj hc x))
  exact hl.trans hr.symm

private lemma fromTotal_map_comp {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage)
    {x y z : 𝒳} (φ : x ⟶ y) (ψ : y ⟶ z) :
    fromTotalMap hc (φ ≫ ψ) = fromTotalMap hc φ ≫ fromTotalMap hc ψ := by
  refine IndexedBundle.hom_ext (p.map_comp φ ψ) ?_
  let lhs : Functor.Fiber.ofFiberObj (p := p) x ⟶
      c.reindexObj (p.map (φ ≫ ψ)) (Functor.Fiber.ofFiberObj z) :=
    (fromTotalMap hc (φ ≫ ψ)).fiber
  let rhs : Functor.Fiber.ofFiberObj (p := p) x ⟶
      c.reindexObj (p.map (φ ≫ ψ)) (Functor.Fiber.ofFiberObj z) :=
    toFiberHom hc (IndexedBundle.Hom.fiber (fromTotalMap hc φ ≫ fromTotalMap hc ψ) ≫
      eqToHom (by
        dsimp only [fromTotalObj, fromTotalMap]
        change (hc.toIndexedCat.map (p.map φ ≫ p.map ψ).op).toFunctor.obj _ =
          (hc.toIndexedCat.map (p.map (φ ≫ ψ)).op).toFunctor.obj _
        rw [p.map_comp]))
  change lhs = rhs
  apply Subtype.ext
  apply scExt (p.map (φ ≫ ψ)) (c.reindexLift (p.map (φ ≫ ψ)) (Functor.Fiber.ofFiberObj z))
    (c.reindexLift_isStronglyCartesian (p.map (φ ≫ ψ)) (Functor.Fiber.ofFiberObj z))
    (𝟙 (p.obj x)) lhs.2 rhs.2
  have hl : lhs.1 ≫ c.reindexLift (p.map (φ ≫ ψ)) (Functor.Fiber.ofFiberObj z) = φ ≫ ψ :=
    Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap_fac c (φ ≫ ψ)
  have hr : rhs.1 ≫ c.reindexLift (p.map (φ ≫ ψ)) (Functor.Fiber.ofFiberObj z) = φ ≫ ψ := by
    refine (toFiberHom_comp_eqToHom_lift hc (p.map_comp φ ψ).symm
      (IndexedBundle.Hom.fiber (fromTotalMap hc φ ≫ fromTotalMap hc ψ)) _).trans ?_
    refine (split_indexedBundle_toTotal_comp (fromTotalMap hc φ) (fromTotalMap hc ψ)).trans ?_
    change ((Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap c φ).1 ≫
        c.reindexLift (p.map φ) (Functor.Fiber.ofFiberObj y)) ≫
      ((Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap c ψ).1 ≫
        c.reindexLift (p.map ψ) (Functor.Fiber.ofFiberObj z)) = φ ≫ ψ
    rw [Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap_fac,
      Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap_fac]
    rfl
  exact hl.trans hr.symm

/-- Inverse comparison functor `𝒳 ⥤ IndexedBundle hc.toIndexedCat` for a split cleavage `c`. -/
@[simps]
noncomputable def Functor.Cleavage.IsSplitCleavage.fromTotal {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage}
    (hc : c.IsSplitCleavage) : 𝒳 ⥤ IndexedBundle hc.toIndexedCat where
  obj x := ⟨p.obj x, Functor.Fiber.ofFiberObj x⟩
  map φ := ⟨p.map φ, Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap c φ⟩
  map_id x := by exact fromTotal_map_id hc x
  map_comp φ ψ := by exact fromTotal_map_comp hc φ ψ

private lemma splitUnitObjEq {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage} (hc : c.IsSplitCleavage)
    (X : IndexedBundle hc.toIndexedCat) :
    X = hc.fromTotal.obj (hc.toTotal.obj X) := by
  rcases X with ⟨I, ⟨x, hx⟩⟩; change p.obj x = I at hx; cases hx; rfl

/-- Unit natural isomorphism `𝟭 (IndexedBundle hc.toIndexedCat) ≅ hc.toTotal ⋙ hc.fromTotal`. -/
noncomputable def Functor.Cleavage.IsSplitCleavage.unitNatIso {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage}
    (hc : c.IsSplitCleavage) : 𝟭 (IndexedBundle hc.toIndexedCat) ≅ hc.toTotal ⋙ hc.fromTotal :=
  NatIso.ofComponents
    (fun X ↦ eqToIso (by exact splitUnitObjEq hc X))
    (fun {X Y} f ↦ by
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
      rcases X with ⟨I, ⟨x, hx⟩⟩; change p.obj x = I at hx; subst hx
      rcases Y with ⟨J, ⟨y, hy⟩⟩; change p.obj y = J at hy; subst hy
      have hXeq : (⟨p.obj x, ⟨x, rfl⟩⟩ : IndexedBundle hc.toIndexedCat) = hc.fromTotal.obj x :=
        IndexedBundle.ext rfl (heq_of_eq (Subtype.ext rfl))
      have hYeq : (⟨p.obj y, ⟨y, rfl⟩⟩ : IndexedBundle hc.toIndexedCat) = hc.fromTotal.obj y :=
        IndexedBundle.ext rfl (heq_of_eq (Subtype.ext rfl))
      revert f; rw [hXeq, hYeq]; intro f
      dsimp only [eqToIso.hom]
      change f ≫ eqToHom (rfl : hc.fromTotal.obj y = hc.fromTotal.obj y) =
        eqToHom (rfl : hc.fromTotal.obj x = hc.fromTotal.obj x) ≫
          (hc.fromTotal.map (hc.toTotal.map f) : hc.fromTotal.obj x ⟶ hc.fromTotal.obj y)
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
      have hf : p.IsHomLift (𝟙 (p.obj x)) (toFiberHom hc f.fiber).1 := (toFiberHom hc f.fiber).2
      have h1 : p.IsHomLift f.base (hc.toTotal.map f) :=
        isHomLift_comp_lift_id_left f.base (c.reindexLift f.base (Functor.Fiber.ofFiberObj y))
          (toFiberHom hc f.fiber).1
          (c.reindexLift_isHomLift f.base (Functor.Fiber.ofFiberObj y)) hf
      have hbase_eq : f.base = (hc.fromTotal.map (hc.toTotal.map f)).base :=
        @IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ f.base (hc.toTotal.map f) h1
      refine IndexedBundle.hom_ext hbase_eq ?_
      let lhs : Functor.Fiber.ofFiberObj (p := p) x ⟶
          c.reindexObj f.base (Functor.Fiber.ofFiberObj y) := toFiberHom hc f.fiber
      let rhs : Functor.Fiber.ofFiberObj (p := p) x ⟶
          c.reindexObj f.base (Functor.Fiber.ofFiberObj y) :=
        toFiberHom hc (IndexedBundle.Hom.fiber (hc.fromTotal.map (hc.toTotal.map f)) ≫
          eqToHom (congrArg
            (fun u : p.obj x ⟶ p.obj y ↦
              (hc.toIndexedCat.map u.op).toFunctor.obj (Functor.Fiber.ofFiberObj y))
            hbase_eq.symm))
      change lhs = rhs
      apply Subtype.ext
      apply scExt f.base (c.reindexLift f.base (Functor.Fiber.ofFiberObj y))
        (c.reindexLift_isStronglyCartesian f.base (Functor.Fiber.ofFiberObj y))
        (𝟙 (p.obj x)) hf rhs.2
      have hr : rhs.1 ≫ c.reindexLift f.base (Functor.Fiber.ofFiberObj y) = hc.toTotal.map f := by
        refine (toFiberHom_comp_eqToHom_lift hc hbase_eq.symm
          (IndexedBundle.Hom.fiber (hc.fromTotal.map (hc.toTotal.map f))) _).trans ?_
        exact Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap_fac c (hc.toTotal.map f)
      exact hr.symm)

/-- Counit natural isomorphism `hc.fromTotal ⋙ hc.toTotal ≅ 𝟭 𝒳`. -/
noncomputable def Functor.Cleavage.IsSplitCleavage.counitNatIso {p : 𝒳 ⥤ 𝒮} {c : p.Cleavage}
    (hc : c.IsSplitCleavage) : hc.fromTotal ⋙ hc.toTotal ≅ 𝟭 𝒳 :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {_ _} φ ↦ by
    dsimp [Functor.Cleavage.IsSplitCleavage.fromTotal,
      Functor.Cleavage.IsSplitCleavage.toTotal]
    rw [Category.comp_id, Category.id_comp]
    exact Functor.Cleavage.IsSplitCleavage.fromTotalFiberMap_fac c φ)

/-- Based equivalence `BasedEquivalence (IndexedBundle.forget hc.toIndexedCat) p` for a split
cleavage `c : p.Cleavage`. -/
noncomputable def Functor.Cleavage.IsSplitCleavage.indexedBundleEquiv {p : 𝒳 ⥤ 𝒮}
    {c : p.Cleavage}
    (hc : c.IsSplitCleavage) : BasedEquivalence (IndexedBundle.forget hc.toIndexedCat) p where
  functor :=
    { toFunctor := hc.toTotal
      w := Functor.ext (fun X ↦ X.fiber.2) (fun {X Y} f ↦ by
        have hf : p.IsHomLift (𝟙 X.base) (toFiberHom hc f.fiber).1 := (toFiberHom hc f.fiber).2
        have h1 : p.IsHomLift f.base (hc.toTotal.map f) :=
          isHomLift_comp_lift_id_left f.base (c.reindexLift f.base Y.fiber)
            (toFiberHom hc f.fiber).1 (c.reindexLift_isHomLift f.base Y.fiber) hf
        change p.map (hc.toTotal.map f) = eqToHom X.fiber.2 ≫ f.base ≫ eqToHom Y.fiber.2.symm
        exact @IsHomLift.fac' _ _ _ _ p _ _ _ _ f.base (hc.toTotal.map f) h1) }
  inverse :=
    { toFunctor := hc.fromTotal
      w := Functor.ext (fun _ ↦ rfl) (fun {_ _} φ ↦ by
        change p.map φ = eqToHom rfl ≫ p.map φ ≫ eqToHom rfl; simp) }
  unitIso :=
    BasedNatIso.mkNatIso hc.unitNatIso (fun X ↦ by
      dsimp only [BasedCategory.ofFunctor]
      change (IndexedBundle.forget hc.toIndexedCat).IsHomLift
        (𝟙 ((IndexedBundle.forget hc.toIndexedCat).obj X)) (hc.unitNatIso.hom.app X)
      let X' : IndexedBundle hc.toIndexedCat := X
      have hX2 : (IndexedBundle.forget hc.toIndexedCat).obj
          ((hc.toTotal ⋙ hc.fromTotal).obj X') =
          (IndexedBundle.forget hc.toIndexedCat).obj X' := X'.fiber.2
      exact IsHomLift.of_fac (IndexedBundle.forget hc.toIndexedCat)
        (𝟙 ((IndexedBundle.forget hc.toIndexedCat).obj X')) (hc.unitNatIso.hom.app X')
        rfl hX2 (by
          dsimp [Functor.Cleavage.IsSplitCleavage.unitNatIso]
          rw [IndexedBundle.forget_map, IndexedBundle.eqToHom_base]
          change 𝟙 X'.base = eqToHom (rfl : X'.base = X'.base) ≫
            eqToHom (X'.fiber.2.symm : X'.base = p.obj X'.fiber.1) ≫
            eqToHom (X'.fiber.2 : p.obj X'.fiber.1 = X'.base)
          simp))
  counitIso :=
    BasedNatIso.mkNatIso hc.counitNatIso (fun x ↦ by
      dsimp only [BasedCategory.ofFunctor]
      change p.IsHomLift (𝟙 (p.obj x)) (hc.counitNatIso.hom.app x)
      exact IsHomLift.id rfl)

/-- Canonical cleavage on `IndexedBundle.forget Bun` via `IndexedBundle.cartesianLift`. -/
@[simps]
def IndexedBundle.canonicalCleavage (Bun : 𝒮ᵒᵖ ⥤ Cat.{v₂, u₂}) :
    (IndexedBundle.forget Bun).Cleavage where
  obj {X I} u := ⟨I, (Bun.map u.op).toFunctor.obj X.fiber⟩
  proj _ := rfl
  lift {X _} u := IndexedBundle.cartesianLift u X.fiber
  isHomLift {X _} u := IsHomLift.map (p := IndexedBundle.forget Bun)
    (IndexedBundle.cartesianLift u X.fiber)
  isStronglyCartesian {X _} u :=
    (IndexedBundle.isCartesianHom_iff_isStronglyCartesian
      (IndexedBundle.cartesianLift u X.fiber)).mp
      (IndexedBundle.isCartesianHom_cartesianLift u X.fiber)

private lemma indexedBundle_map_comp_eqToHom {Bun : 𝒮ᵒᵖ ⥤ Cat.{v₂, u₂}} {c b : 𝒮}
    {A : Bun.obj (op b)} (u : c ⟶ b) (h : b = (IndexedBundle.forget Bun).obj ⟨b, A⟩) :
    Bun.map (u ≫ eqToHom h).op = Bun.map u.op := by
  have h' : b = b := h; cases h'
  change Bun.map (u ≫ 𝟙 b).op = Bun.map u.op; rw [Category.comp_id]

private lemma indexedBundle_reindex_id_eq {Bun : 𝒮ᵒᵖ ⥤ Cat.{v₂, u₂}} (I : 𝒮)
    (X : (IndexedBundle.forget Bun).Fiber I) :
    (IndexedBundle.canonicalCleavage Bun).reindexObj (𝟙 I) X = X := by
  apply Subtype.ext; rcases X with ⟨⟨b, A⟩, hb⟩; change b = I at hb; subst hb
  refine IndexedBundle.ext rfl (heq_of_eq ?_)
  dsimp only [Functor.Cleavage.reindexObj, IndexedBundle.canonicalCleavage]
  rw [indexedBundle_map_comp_eqToHom (𝟙 b)]; simp

private lemma indexedBundle_reindex_comp_eq {Bun : 𝒮ᵒᵖ ⥤ Cat.{v₂, u₂}} {K I J : 𝒮}
    (v : K ⟶ I) (u : I ⟶ J) (X : (IndexedBundle.forget Bun).Fiber J) :
    (IndexedBundle.canonicalCleavage Bun).reindexObj (v ≫ u) X =
      (IndexedBundle.canonicalCleavage Bun).reindexObj v
        ((IndexedBundle.canonicalCleavage Bun).reindexObj u X) := by
  apply Subtype.ext; rcases X with ⟨⟨b, A⟩, hb⟩; change b = J at hb; subst hb
  refine IndexedBundle.ext rfl (heq_of_eq ?_)
  dsimp only [Functor.Cleavage.reindexObj, IndexedBundle.canonicalCleavage]
  rw [indexedBundle_map_comp_eqToHom (v ≫ u), indexedBundle_map_comp_eqToHom v,
    indexedBundle_map_comp_eqToHom u, op_comp, Bun.map_comp]; rfl

private lemma canonical_four_fiber_id {D : Type*} [Category D] {a b c d : D}
    (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) (h₄ : d = a) :
    𝟙 a = (eqToHom h₁ ≫ eqToHom h₂ ≫ eqToHom h₃) ≫ eqToHom h₄ := by
  subst h₁ h₂ h₃; simp

/-- The canonical cleavage on `IndexedBundle.forget Bun` is split. -/
instance IndexedBundle.instIsSplitCleavageCanonicalCleavage (Bun : 𝒮ᵒᵖ ⥤ Cat.{v₂, u₂}) :
    (IndexedBundle.canonicalCleavage Bun).IsSplitCleavage where
  id {I} X := by
    rcases X with ⟨⟨b, A⟩, hb⟩; change b = I at hb; subst hb
    refine ⟨indexedBundle_reindex_id_eq b ⟨⟨b, A⟩, rfl⟩, IndexedBundle.hom_ext ?_ ?_⟩
    · rw [IndexedBundle.comp_base, IndexedBundle.eqToHom_base, IndexedBundle.id_base]
      dsimp [Functor.Cleavage.reindexLift, IndexedBundle.canonicalCleavage,
        Functor.Cleavage.reindexObj]
      simp only [IndexedBundle.cartesianLift_def, IndexedBundle.forget_def]
      change 𝟙 b ≫ eqToHom (rfl : b = b) = eqToHom (rfl : b = b) ≫ 𝟙 b
      simp only [eqToHom_refl, Category.id_comp]
    · rw [IndexedBundle.comp_fiber, IndexedBundle.eqToHom_fiber, IndexedBundle.id_fiber]
      dsimp [Functor.Cleavage.reindexLift, IndexedBundle.canonicalCleavage,
        Functor.Cleavage.reindexObj]
      simp only [IndexedBundle.cartesianLift_def, IndexedBundle.forget_def, eqToHom_map]
      exact canonical_four_fiber_id _ _ _ _
  comp {K I J} v u X := by
    rcases X with ⟨⟨b, A⟩, hb⟩; change b = J at hb; subst hb
    refine ⟨indexedBundle_reindex_comp_eq v u ⟨⟨b, A⟩, rfl⟩, IndexedBundle.hom_ext ?_ ?_⟩
    · rw [IndexedBundle.comp_base, IndexedBundle.eqToHom_base, IndexedBundle.comp_base]
      dsimp [Functor.Cleavage.reindexLift, IndexedBundle.canonicalCleavage,
        Functor.Cleavage.reindexObj]
      simp only [IndexedBundle.cartesianLift_def, IndexedBundle.forget_def]
      change (v ≫ u) ≫ eqToHom (rfl : b = b) =
        eqToHom (rfl : K = K) ≫ (v ≫ eqToHom (rfl : I = I)) ≫ u ≫ eqToHom (rfl : b = b)
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    · have hl12 : ((IndexedBundle.canonicalCleavage Bun).reindexLift v
            ((IndexedBundle.canonicalCleavage Bun).reindexObj u ⟨⟨b, A⟩, rfl⟩) ≫
            (IndexedBundle.canonicalCleavage Bun).reindexLift u ⟨⟨b, A⟩, rfl⟩).fiber =
          eqToHom (by
            rw [IndexedBundle.comp_base]
            dsimp [Functor.Cleavage.reindexLift, IndexedBundle.canonicalCleavage,
              Functor.Cleavage.reindexObj]
            simp only [IndexedBundle.cartesianLift_def, IndexedBundle.forget_def,
              op_comp, Bun.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) := by
        rw [IndexedBundle.comp_fiber]
        dsimp [Functor.Cleavage.reindexLift, IndexedBundle.canonicalCleavage,
          Functor.Cleavage.reindexObj]
        simp only [IndexedBundle.cartesianLift_def, IndexedBundle.forget_def]
        exact (Category.id_comp _).trans
          ((congrArg (· ≫ _) (Functor.map_id _ _)).trans (Category.id_comp _))
      rw [IndexedBundle.comp_fiber, IndexedBundle.eqToHom_fiber, hl12, eqToHom_map]
      dsimp [Functor.Cleavage.reindexLift, IndexedBundle.canonicalCleavage,
        Functor.Cleavage.reindexObj]
      simp only [IndexedBundle.cartesianLift_def, IndexedBundle.forget_def]
      exact canonical_four_fiber_id _ _ _ _

/-- Nontrivial witness for split cleavages and indexed-bundle reconstruction: over the nontrivial
base category `Limits.WalkingParallelPair`, the constant `Cat.of (Type 0)` bundle is nontrivial,
admits a canonical split cleavage on `IndexedBundle.forget`, and satisfies the split-fibration
reconstruction `BasedEquivalence`. -/
theorem IndexedBundle.exists_nontrivial_isSplitCleavage :
    ∃ (𝒮 : Type) (_ : SmallCategory 𝒮) (_ : Nontrivial 𝒮)
      (𝒳 : Type 1) (_ : LargeCategory 𝒳) (_ : Nontrivial 𝒳)
      (p : 𝒳 ⥤ 𝒮) (_ : p.IsFibered) (c : p.Cleavage) (hc : c.IsSplitCleavage),
      Nonempty (BasedEquivalence (IndexedBundle.forget hc.toIndexedCat) p) := by
  let Bun : Limits.WalkingParallelPairᵒᵖ ⥤ Cat.{0, 1} :=
    (Functor.const _).obj (Cat.of (Type 0))
  have hS : Nontrivial Limits.WalkingParallelPair := ⟨.zero, .one, fun h ↦ by cases h⟩
  have hX : Nontrivial (IndexedBundle Bun) := ⟨⟨.zero, Bool⟩, ⟨.one, Bool⟩, fun h ↦ by cases h⟩
  exact ⟨Limits.WalkingParallelPair, inferInstance, hS, IndexedBundle Bun, inferInstance, hX,
    IndexedBundle.forget Bun, inferInstance, IndexedBundle.canonicalCleavage Bun,
    IndexedBundle.instIsSplitCleavageCanonicalCleavage Bun,
    ⟨(IndexedBundle.instIsSplitCleavageCanonicalCleavage Bun).indexedBundleEquiv⟩⟩

end SplitBundleEquiv

end CategoryTheory
