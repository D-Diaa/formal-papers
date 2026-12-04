module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic
public import TauCeti.AlgebraicGeometry.Compactification.Uniqueness
public import TauCeti.AlgebraicGeometry.Gluing.Pushout
public import TauCeti.AlgebraicGeometry.Restrict

import TauCeti.AlgebraicGeometry.Compactification.BaseIso
import TauCeti.AlgebraicGeometry.Compactification.Immersion
import TauCeti.AlgebraicGeometry.Compactification.Product
import TauCeti.AlgebraicGeometry.Compactification.ProjectiveClosure
import TauCeti.AlgebraicGeometry.Compactification.Restrict
import TauCeti.AlgebraicGeometry.Gluing.Separated

/-!
# Compactifiable Morphisms, Permanence Laws, and Proper Postcomposition Adjunctions

For a morphism of schemes `f : X ⟶ S`, we define `AlgebraicGeometry.IsCompactifiable` asserting
that `TauCeti.Compactification f` is nonempty (equivalently, `TauCeti.DenseCompactification f` is
nonempty) and establish its permanence laws, proper postcomposition coreflective adjunctions, and
non-compactifiable counterexamples:

- **Necessary conditions and permanence**: every compactifiable morphism is separated,
  quasi-compact, and locally of finite type; compactifiability holds for proper morphisms,
  finite-type morphisms between affine schemes, and quasi-compact immersions into proper
  `S`-schemes, respects source and target isomorphisms, and is stable under arbitrary base change,
  open restriction on the base, precomposition with quasi-compact immersions, fiber products over
  `S`, binary disjoint unions, proper postcomposition, and right cancellation along separated
  morphisms.
- **Proper postcomposition and coreflective adjunction**: postcomposing with a proper morphism
  `g : Y ⟶ S` yields a faithful functor `Compactification.postcompFunctor g` full on
  schematically dense sources, embedding `DenseCompactification f` as a coreflective full
  subcategory of `DenseCompactification (f ≫ g)` left adjoint to separated graph-closure
  cancellation `Compactification.ofCompFunctor f g`.
- **Non-compactifiable counterexamples**: over any field `K`, neither
  `Spec K[X₀, X₁, …] ⟶ Spec K` (affine, hence separated and quasi-compact, but not locally of
  finite type) nor the affine line with doubled origin over `Spec K` (quasi-compact and locally of
  finite type, but not separated) is compactifiable.

## Main declarations

- `AlgebraicGeometry.IsCompactifiable`, `isCompactifiable_iff_nonempty_compactification`,
  `isCompactifiable_iff_nonempty_denseCompactification`
- `AlgebraicGeometry.IsCompactifiable.isSeparated`, `IsCompactifiable.quasiCompact`,
  `IsCompactifiable.locallyOfFiniteType`, `IsCompactifiable.of_isImmersion_proper`,
  `IsCompactifiable.of_isImmersion_comp`, `IsCompactifiable.of_comp`
- `TauCeti.Compactification.postcomp`, `TauCeti.Compactification.postcompFunctor`,
  `TauCeti.DenseCompactification.postcompFunctor`,
  `TauCeti.DenseCompactification.fullyFaithfulPostcompFunctor`
- `TauCeti.Compactification.ofCompGraph`, `TauCeti.Compactification.ofComp`,
  `TauCeti.Compactification.ofCompFunctor`, `TauCeti.DenseCompactification.postcompAdjunction`,
  `TauCeti.DenseCompactification.postcompDenseAdjunction`
- `TauCeti.Compactification.coprod`, `TauCeti.DenseCompactification.coprod`
- `AlgebraicGeometry.not_isCompactifiable_mvPolynomial_nat`,
  `AlgebraicGeometry.not_isCompactifiable_doubledOriginLine`,
  `AlgebraicGeometry.isCompactifiable_and_not_isProper_affineLine_rat`,
  `AlgebraicGeometry.nontrivial_and_not_isCompactifiable_doubledOriginLine_rat`
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace

universe u

/-! ### Compactifiable morphisms and basic permanence laws -/

namespace AlgebraicGeometry

/-- A morphism of schemes `f : X ⟶ S` is *compactifiable* if the category
`TauCeti.Compactification f` of factorizations of `f` into a quasi-compact open immersion followed
by a proper morphism is nonempty. -/
class IsCompactifiable {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- Existence of a compactification of `f`. -/
  nonempty_compactification : Nonempty (TauCeti.Compactification f)

/-- A morphism of schemes is compactifiable if and only if `TauCeti.Compactification f` is
nonempty. -/
@[simp, grind =]
theorem isCompactifiable_iff_nonempty_compactification {X S : Scheme.{u}} (f : X ⟶ S) :
    IsCompactifiable f ↔ Nonempty (TauCeti.Compactification f) :=
  ⟨fun h ↦ h.nonempty_compactification, fun h ↦ ⟨h⟩⟩

/-- A morphism of schemes `f : X ⟶ S` is compactifiable if and only if it admits a compactification
with scheme-theoretically dense interior. -/
theorem isCompactifiable_iff_nonempty_denseCompactification {X S : Scheme.{u}} (f : X ⟶ S) :
    IsCompactifiable f ↔ Nonempty (TauCeti.DenseCompactification f) :=
  ⟨fun h ↦ h.nonempty_compactification.map TauCeti.Compactification.denseReplacement,
    fun h ↦ ⟨h.map (·.obj)⟩⟩

/-- Every compactifiable morphism of schemes is separated. -/
theorem IsCompactifiable.isSeparated {X S : Scheme.{u}} (f : X ⟶ S) [h : IsCompactifiable f] :
    IsSeparated f := by obtain ⟨C⟩ := h.nonempty_compactification; exact C.isSeparated

/-- Every compactifiable morphism of schemes is quasi-compact. -/
theorem IsCompactifiable.quasiCompact {X S : Scheme.{u}} (f : X ⟶ S) [h : IsCompactifiable f] :
    QuasiCompact f := by obtain ⟨C⟩ := h.nonempty_compactification; exact C.quasiCompact

/-- Every compactifiable morphism of schemes is locally of finite type. -/
theorem IsCompactifiable.locallyOfFiniteType {X S : Scheme.{u}} (f : X ⟶ S)
    [h : IsCompactifiable f] : LocallyOfFiniteType f := by
  obtain ⟨C⟩ := h.nonempty_compactification; exact C.locallyOfFiniteType

/-- Every proper morphism of schemes is compactifiable via its identity compactification. -/
instance instIsCompactifiableOfIsProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] :
    IsCompactifiable f := ⟨⟨TauCeti.Compactification.identity f⟩⟩

/-- Every morphism locally of finite type between affine schemes is compactifiable. -/
instance instIsCompactifiableOfIsAffine {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine X] [IsAffine S]
    [LocallyOfFiniteType f] : IsCompactifiable f := ⟨inferInstance⟩

/-- Any composite of a quasi-compact immersion with a proper morphism is compactifiable. -/
theorem IsCompactifiable.of_isImmersion_proper {X Y S : Scheme.{u}} (i : X ⟶ Y) (q : Y ⟶ S)
    [IsImmersion i] [QuasiCompact i] [IsProper q] : IsCompactifiable (i ≫ q) :=
  ⟨⟨(TauCeti.DenseCompactification.ofImmersion i q rfl).obj⟩⟩

/-- Compactifiability respects source and target isomorphisms of schemes. -/
instance instRespectsIsoIsCompactifiable : MorphismProperty.RespectsIso @IsCompactifiable where
  precomp e he f h :=
    have : IsIso e := he
    ⟨h.nonempty_compactification.map fun C ↦ C.precomp (f := f) e rfl⟩
  postcomp e he f h :=
    have : IsIso e := he
    ⟨h.nonempty_compactification.map fun C ↦ C.baseIso (f := f) (asIso e)⟩

/-- Compactifiability is stable under arbitrary base change of schemes. -/
instance instIsStableUnderBaseChangeIsCompactifiable :
    MorphismProperty.IsStableUnderBaseChange @IsCompactifiable := by
  apply MorphismProperty.IsStableUnderBaseChange.mk'
  intro _ _ _ f g _ h
  exact ⟨h.nonempty_compactification.map fun C ↦
    (C.baseChange f).precomp (pullbackSymmetry f g).hom (pullbackSymmetry_hom_comp_snd f g)⟩

/-- Base change along the second projection preserves compactifiability. -/
instance instIsCompactifiablePullbackSnd {X T S : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [h : IsCompactifiable f] : IsCompactifiable (pullback.snd f g) :=
  ⟨h.nonempty_compactification.map (·.baseChange g)⟩

/-- Base change along the first projection preserves compactifiability. -/
instance instIsCompactifiablePullbackFst {X T S : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [h : IsCompactifiable g] : IsCompactifiable (pullback.fst f g) :=
  ⟨h.nonempty_compactification.map fun C ↦
    (C.baseChange f).precomp (pullbackSymmetry f g).hom (pullbackSymmetry_hom_comp_snd f g)⟩

/-- Restricting a compactifiable morphism over any open subscheme of the base preserves
compactifiability. -/
instance instIsCompactifiableMorphismRestrict {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens)
    [h : IsCompactifiable f] : IsCompactifiable (f ∣_ U) :=
  ⟨h.nonempty_compactification.map (·.restrict U)⟩

/-- Precomposing a compactifiable morphism with any quasi-compact immersion yields a compactifiable
morphism. -/
theorem IsCompactifiable.of_isImmersion_comp {W X S : Scheme.{u}} (i : W ⟶ X) (f : X ⟶ S)
    [IsImmersion i] [QuasiCompact i] [h : IsCompactifiable f] : IsCompactifiable (i ≫ f) :=
  ⟨(TauCeti.nonempty_denseCompactification_of_isImmersion i rfl
    h.nonempty_compactification).map (·.obj)⟩

/-- The fiber product over `S` of two compactifiable morphisms is compactifiable over `S`. -/
instance instIsCompactifiablePullbackProd {X₁ X₂ S : Scheme.{u}} (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
    [h₁ : IsCompactifiable f₁] [h₂ : IsCompactifiable f₂] :
    IsCompactifiable (pullback.fst f₁ f₂ ≫ f₁) := by
  obtain ⟨C₁⟩ := h₁.nonempty_compactification; obtain ⟨C₂⟩ := h₂.nonempty_compactification
  exact ⟨⟨C₁.prod C₂⟩⟩

end AlgebraicGeometry

/-! ### Proper postcomposition, separated cancellation, and coreflective adjunction -/

namespace TauCeti

namespace Compactification

section Postcomp

variable {X S T : Scheme.{u}} {f : X ⟶ S}

/-- Postcompose the proper structure morphism of a compactification `C` of `f : X ⟶ S` with a proper
morphism `g : S ⟶ T`, retaining the ambient scheme `C.Xbar` and open interior `C.j`. -/
@[expose, implicit_reducible]
def postcomp (C : Compactification f) (g : S ⟶ T) [IsProper g] : Compactification (f ≫ g) :=
  ofHom C.j (C.p ≫ g) (by simp)

/-- Definitional unfolding of `Compactification.postcomp`. -/
theorem postcomp_def (C : Compactification f) (g : S ⟶ T) [IsProper g] :
    C.postcomp g = ofHom C.j (C.p ≫ g) (by simp) := (rfl)

/-- Proper postcomposition leaves the ambient compactifying scheme unchanged. -/
@[simp, grind =]
theorem postcomp_Xbar (C : Compactification f) (g : S ⟶ T) [IsProper g] :
    (C.postcomp g).Xbar = C.Xbar := (rfl)

/-- Proper postcomposition leaves the open immersion into the ambient scheme unchanged. -/
@[simp, grind =]
theorem postcomp_j (C : Compactification f) (g : S ⟶ T) [IsProper g] :
    (C.postcomp g).j = C.j := (rfl)

/-- The proper structure morphism of `C.postcomp g` is `C.p ≫ g`. -/
@[simp, grind =]
theorem postcomp_p (C : Compactification f) (g : S ⟶ T) [IsProper g] :
    (C.postcomp g).p = C.p ≫ g := (rfl)

/-- Proper postcomposition acts as the identity on underlying ambient refinement morphisms. -/
@[expose]
def postcompMap {C D : Compactification f} (h : C ⟶ D) (g : S ⟶ T) [IsProper g] :
    C.postcomp g ⟶ D.postcomp g :=
  ObjectProperty.homMk { h := h.hom.h, ι_h := h.hom.ι_h, h_π := by simp [← Category.assoc] }

/-- `Compactification.postcompMap` leaves the underlying ambient scheme morphism unchanged. -/
@[simp, grind =]
theorem postcompMap_hom_h {C D : Compactification f} (h : C ⟶ D) (g : S ⟶ T) [IsProper g] :
    (postcompMap h g).hom.h = h.hom.h := by rfl

/-- `Compactification.postcompMap` preserves identity morphisms. -/
@[simp]
theorem postcompMap_id (C : Compactification f) (g : S ⟶ T) [IsProper g] :
    postcompMap (𝟙 C) g = 𝟙 (C.postcomp g) :=
  ObjectProperty.hom_ext _ <| Factorisation.Hom.ext rfl

/-- `Compactification.postcompMap` preserves composition of refinement morphisms. -/
@[simp]
theorem postcompMap_comp {C D E : Compactification f} (h₁ : C ⟶ D) (h₂ : D ⟶ E) (g : S ⟶ T)
    [IsProper g] : postcompMap (h₁ ≫ h₂) g = postcompMap h₁ g ≫ postcompMap h₂ g :=
  ObjectProperty.hom_ext _ <| Factorisation.Hom.ext rfl

/-- Proper postcomposition as a functor `Compactification f ⥤ Compactification (f ≫ g)`. -/
@[expose, implicit_reducible, simps obj map]
def postcompFunctor (g : S ⟶ T) [IsProper g] :
    Compactification f ⥤ Compactification (f ≫ g) where
  obj C := C.postcomp g
  map h := postcompMap h g

/-- The proper postcomposition functor `Compactification.postcompFunctor g` is faithful. -/
instance instFaithfulPostcompFunctor (g : S ⟶ T) [IsProper g] :
    (postcompFunctor (f := f) g).Faithful where
  map_injective h := ObjectProperty.hom_ext _ <| Factorisation.Hom.ext <|
    congrArg (fun k ↦ k.hom.h) h

/-- When `C` has scheme-theoretically dense interior and `g : S ⟶ T` is proper (hence separated),
every morphism `C.postcomp g ⟶ D.postcomp g` in `Compactification (f ≫ g)` descends to `C ⟶ D`. -/
@[expose]
def preimagePostcomp {C D : Compactification f} [IsSchemeTheoreticallyDominant C.j]
    (g : S ⟶ T) [IsProper g] (ψ : C.postcomp g ⟶ D.postcomp g) : C ⟶ D :=
  ObjectProperty.homMk
    { h := ψ.hom.h
      ι_h := ψ.hom.ι_h
      h_π := ext_of_isSchemeTheoreticallyDominant C.j g
        (by simpa [Category.assoc] using ψ.hom.h_π)
        (by
          have hι : C.j ≫ ψ.hom.h = D.j := ψ.hom.ι_h
          rw [← Category.assoc, hι, D.obj.ι_π, C.obj.ι_π]) }

/-- `Compactification.preimagePostcomp` leaves the underlying ambient scheme morphism unchanged. -/
@[simp, grind =]
theorem preimagePostcomp_hom_h {C D : Compactification f} [IsSchemeTheoreticallyDominant C.j]
    (g : S ⟶ T) [IsProper g] (ψ : C.postcomp g ⟶ D.postcomp g) :
    (preimagePostcomp g ψ).hom.h = ψ.hom.h := by rfl

/-- `Compactification.postcompMap` is a left inverse to `Compactification.preimagePostcomp`. -/
@[simp, grind =]
theorem postcompMap_preimagePostcomp {C D : Compactification f}
    [IsSchemeTheoreticallyDominant C.j] (g : S ⟶ T) [IsProper g]
    (ψ : C.postcomp g ⟶ D.postcomp g) : postcompMap (preimagePostcomp g ψ) g = ψ :=
  ObjectProperty.hom_ext _ <| Factorisation.Hom.ext rfl

/-- `Compactification.preimagePostcomp` is a left inverse to `Compactification.postcompMap`. -/
@[simp, grind =]
theorem preimagePostcomp_postcompMap {C D : Compactification f}
    [IsSchemeTheoreticallyDominant C.j] (g : S ⟶ T) [IsProper g] (φ : C ⟶ D) :
    preimagePostcomp g (postcompMap φ g) = φ :=
  ObjectProperty.hom_ext _ <| Factorisation.Hom.ext rfl

/-- For any compactifications `C, D` of `f` with `C.j` scheme-theoretically dominant and any proper
morphism `g : S ⟶ T`, every morphism `C.postcomp g ⟶ D.postcomp g` lies in the image of
`Compactification.postcompFunctor g`. -/
theorem exists_postcompMap_eq {C D : Compactification f} [IsSchemeTheoreticallyDominant C.j]
    (g : S ⟶ T) [IsProper g] (ψ : C.postcomp g ⟶ D.postcomp g) :
    ∃ φ : C ⟶ D, (postcompFunctor g).map φ = ψ :=
  ⟨preimagePostcomp g ψ, postcompMap_preimagePostcomp g ψ⟩

end Postcomp

end Compactification

namespace DenseCompactification

section Postcomp

variable {X S T : Scheme.{u}} {f : X ⟶ S}

/-- Postcompose a schematically dense compactification with a proper morphism `g : S ⟶ T`. -/
@[expose, implicit_reducible]
def postcomp (C : DenseCompactification f) (g : S ⟶ T) [IsProper g] :
    DenseCompactification (f ≫ g) :=
  ⟨C.obj.postcomp g, (denseCompactificationProperty_iff _ _).mpr
    (inferInstanceAs (IsSchemeTheoreticallyDominant C.obj.j))⟩

/-- Definitional unfolding of `DenseCompactification.postcomp`. -/
theorem postcomp_def (C : DenseCompactification f) (g : S ⟶ T) [IsProper g] :
    C.postcomp g =
      ⟨C.obj.postcomp g, (denseCompactificationProperty_iff _ _).mpr
        (inferInstanceAs (IsSchemeTheoreticallyDominant C.obj.j))⟩ := (rfl)

/-- The underlying compactification of `C.postcomp g` is `C.obj.postcomp g`. -/
@[simp, grind =]
theorem postcomp_obj (C : DenseCompactification f) (g : S ⟶ T) [IsProper g] :
    (C.postcomp g).obj = C.obj.postcomp g := (rfl)

/-- Proper postcomposition on full subcategories of schematically dense compactifications. -/
@[expose, implicit_reducible, simps obj]
def postcompFunctor (g : S ⟶ T) [IsProper g] :
    DenseCompactification f ⥤ DenseCompactification (f ≫ g) where
  obj C := C.postcomp g
  map h := ObjectProperty.homMk (Compactification.postcompMap h.hom g)

/-- On underlying compactification morphisms, `DenseCompactification.postcompFunctor` acts via
`Compactification.postcompMap`. -/
@[simp, grind =]
theorem postcompFunctor_map_hom {C D : DenseCompactification f} (h : C ⟶ D) (g : S ⟶ T)
    [IsProper g] : ((postcompFunctor g).map h).hom = Compactification.postcompMap h.hom g := by rfl

/-- Along a proper morphism `g : S ⟶ T`, `DenseCompactification.postcompFunctor g` is fully
faithful. -/
def fullyFaithfulPostcompFunctor (g : S ⟶ T) [IsProper g] :
    (postcompFunctor (f := f) g).FullyFaithful where
  preimage ψ := ObjectProperty.homMk (Compactification.preimagePostcomp g ψ.hom)
  map_preimage ψ := ObjectProperty.hom_ext _ (Compactification.postcompMap_preimagePostcomp g ψ.hom)
  preimage_map φ := ObjectProperty.hom_ext _ (Compactification.preimagePostcomp_postcompMap g φ.hom)

/-- `DenseCompactification.postcompFunctor g` is full for every proper morphism `g`. -/
instance instFullPostcompFunctor (g : S ⟶ T) [IsProper g] : (postcompFunctor (f := f) g).Full :=
  (fullyFaithfulPostcompFunctor g).full

/-- `DenseCompactification.postcompFunctor g` is faithful for every proper morphism `g`. -/
instance instFaithfulPostcompFunctor (g : S ⟶ T) [IsProper g] :
    (postcompFunctor (f := f) g).Faithful := (fullyFaithfulPostcompFunctor g).faithful

end Postcomp

end DenseCompactification

end TauCeti

namespace AlgebraicGeometry

/-- Postcomposing a compactifiable morphism with a proper morphism yields a compactifiable
morphism. -/
instance instIsCompactifiableCompProper {X S T : Scheme.{u}} (f : X ⟶ S) (g : S ⟶ T)
    [h : IsCompactifiable f] [IsProper g] : IsCompactifiable (f ≫ g) :=
  ⟨h.nonempty_compactification.map (·.postcomp g)⟩

end AlgebraicGeometry

namespace TauCeti.Compactification

noncomputable section OfComp

variable {X Y S : Scheme.{u}} {f : X ⟶ Y} (g : Y ⟶ S)

/-- Given a compactification `C` of `f ≫ g` (`f : X ⟶ Y`, `g : Y ⟶ S`), the graph-like morphism
`(C.j, f) : X ⟶ C.Xbar ×_S Y` into the fiber product over `S`. -/
@[expose]
def ofCompGraph (C : Compactification (f ≫ g)) : X ⟶ pullback C.p g :=
  pullback.lift C.j f C.obj.ι_π

/-- Definitional unfolding of `Compactification.ofCompGraph`. -/
theorem ofCompGraph_def (C : Compactification (f ≫ g)) :
    C.ofCompGraph g = pullback.lift C.j f C.obj.ι_π := (rfl)

/-- The first projection of `C.ofCompGraph g` recovers the open immersion `C.j`. -/
@[reassoc (attr := simp)]
theorem ofCompGraph_fst (C : Compactification (f ≫ g)) :
    C.ofCompGraph g ≫ pullback.fst C.p g = C.j := pullback.lift_fst _ _ _

/-- The second projection of `C.ofCompGraph g` recovers the morphism `f`. -/
@[reassoc (attr := simp)]
theorem ofCompGraph_snd (C : Compactification (f ≫ g)) :
    C.ofCompGraph g ≫ pullback.snd C.p g = f := pullback.lift_snd _ _ _

/-- `C.ofCompGraph g : X ⟶ C.Xbar ×_S Y` is an immersion since `C.ofCompGraph g ≫ fst = C.j`. -/
instance isImmersion_ofCompGraph (C : Compactification (f ≫ g)) : IsImmersion (C.ofCompGraph g) :=
  have : IsImmersion (C.ofCompGraph g ≫ pullback.fst C.p g) := by
    rw [ofCompGraph_fst]; infer_instance
  IsImmersion.of_comp _ (pullback.fst C.p g)

/-- When `g : Y ⟶ S` is separated, `C.ofCompGraph g : X ⟶ C.Xbar ×_S Y` is quasi-compact. -/
instance quasiCompact_ofCompGraph [IsSeparated g] (C : Compactification (f ≫ g)) :
    QuasiCompact (C.ofCompGraph g) :=
  have : QuasiCompact (C.ofCompGraph g ≫ pullback.fst C.p g) := by
    rw [ofCompGraph_fst]; infer_instance
  QuasiCompact.of_comp _ (pullback.fst C.p g)

/-- Separated right cancellation of compactifications: for `g : Y ⟶ S` separated and
`C : Compactification (f ≫ g)`, the scheme-theoretic image of `C.ofCompGraph g` in `C.Xbar ×_S Y`
equipped with the second projection is a schematically dense compactification of `f : X ⟶ Y`. -/
@[expose, implicit_reducible]
def ofComp [IsSeparated g] (C : Compactification (f ≫ g)) : DenseCompactification f :=
  DenseCompactification.ofImmersion (C.ofCompGraph g) (pullback.snd C.p g) (C.ofCompGraph_snd g)

/-- Definitional unfolding of `Compactification.ofComp`. -/
theorem ofComp_def [IsSeparated g] (C : Compactification (f ≫ g)) :
    C.ofComp g = DenseCompactification.ofImmersion (C.ofCompGraph g)
      (pullback.snd C.p g) (C.ofCompGraph_snd g) := (rfl)

/-- The ambient scheme of `C.ofComp g` is the scheme-theoretic image of `C.ofCompGraph g`. -/
@[simp, grind =]
theorem ofComp_Xbar [IsSeparated g] (C : Compactification (f ≫ g)) :
    (C.ofComp g).obj.Xbar = (C.ofCompGraph g).image := (rfl)

/-- The open immersion of `C.ofComp g` is `(C.ofCompGraph g).toImage`. -/
@[simp, grind =]
theorem ofComp_j [IsSeparated g] (C : Compactification (f ≫ g)) :
    (C.ofComp g).obj.j = (C.ofCompGraph g).toImage := (rfl)

/-- The proper structure morphism of `C.ofComp g` is `(C.ofCompGraph g).imageι` followed by the
second projection `pullback.snd C.p g`. -/
@[simp, grind =]
theorem ofComp_p [IsSeparated g] (C : Compactification (f ≫ g)) :
    (C.ofComp g).obj.p = (C.ofCompGraph g).imageι ≫ pullback.snd C.p g := (rfl)

/-- A morphism `φ : C₁ ⟶ C₂` in `Compactification (f ≫ g)` induces a morphism
`C₁.ofComp g ⟶ C₂.ofComp g` in `DenseCompactification f` via `φ.hom.h ×_S 𝟙 Y`. -/
def ofCompMap [IsSeparated g] {C₁ C₂ : Compactification (f ≫ g)} (φ : C₁ ⟶ C₂) :
    C₁.ofComp g ⟶ C₂.ofComp g :=
  DenseCompactification.ofImmersionLift (C₁.ofComp g)
    ((C₁.ofCompGraph g).imageι ≫ pullback.map C₁.p g C₂.p g φ.hom.h (𝟙 Y) (𝟙 S)
      (by simp) (by simp))
    (by rw [ofComp_j, Scheme.Hom.toImage_imageι_assoc]; apply pullback.hom_ext <;> simp [φ.hom.ι_h])
    (by simp)

/-- `Compactification.ofCompMap g φ` commutes with the closed immersions into the ambient fiber
products via `pullback.map C₁.p g C₂.p g φ.hom.h (𝟙 Y) (𝟙 S)`. -/
@[reassoc (attr := simp)]
theorem ofCompMap_hom_hom_h_imageι [IsSeparated g] {C₁ C₂ : Compactification (f ≫ g)}
    (φ : C₁ ⟶ C₂) :
    (ofCompMap g φ).hom.hom.h ≫ (C₂.ofCompGraph g).imageι =
      (C₁.ofCompGraph g).imageι ≫ pullback.map C₁.p g C₂.p g φ.hom.h (𝟙 Y) (𝟙 S)
        (by simp) (by simp) :=
  DenseCompactification.ofImmersionLift_hom_hom_h_imageι _ _ _ _

/-- `Compactification.ofCompMap` preserves identity morphisms. -/
@[simp]
theorem ofCompMap_id [IsSeparated g] (C : Compactification (f ≫ g)) :
    ofCompMap g (𝟙 C) = 𝟙 (C.ofComp g) := Subsingleton.elim _ _

/-- `Compactification.ofCompMap` preserves composition of refinement morphisms. -/
@[simp]
theorem ofCompMap_comp [IsSeparated g] {C₁ C₂ C₃ : Compactification (f ≫ g)} (φ₁ : C₁ ⟶ C₂)
    (φ₂ : C₂ ⟶ C₃) : ofCompMap g (φ₁ ≫ φ₂) = ofCompMap g φ₁ ≫ ofCompMap g φ₂ :=
  Subsingleton.elim _ _

variable (f) in
/-- Separated right cancellation as a functor `Compactification (f ≫ g) ⥤ DenseCompactification f`.
-/
@[expose, implicit_reducible, simps obj map]
def ofCompFunctor [IsSeparated g] : Compactification (f ≫ g) ⥤ DenseCompactification f where
  obj C := C.ofComp g
  map φ := ofCompMap g φ
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end OfComp

end TauCeti.Compactification

namespace AlgebraicGeometry

/-- Right cancellation of compactifiability along separated morphisms: if `f ≫ g` is compactifiable
and `g : Y ⟶ S` is separated, then `f : X ⟶ Y` is compactifiable. -/
theorem IsCompactifiable.of_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [h : IsCompactifiable (f ≫ g)] [IsSeparated g] : IsCompactifiable f :=
  ⟨(h.nonempty_compactification.map (·.ofComp g)).map (·.obj)⟩

end AlgebraicGeometry

namespace TauCeti.DenseCompactification

noncomputable section PostcompAdjunction

variable {X Y S : Scheme.{u}}

private def postcompToOfComp {f : X ⟶ Y} {g : Y ⟶ S} [IsProper g] (E : DenseCompactification f)
    (C : Compactification (f ≫ g)) (φ : (E.postcomp g).obj ⟶ C) : E ⟶ C.ofComp g :=
  ofImmersionLift E (pullback.lift φ.hom.h E.obj.p φ.hom.h_π)
    (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Compactification.ofCompGraph_fst]; exact φ.hom.ι_h
      · simp)
    (by simp)

private def ofCompToPostcomp {f : X ⟶ Y} {g : Y ⟶ S} [IsProper g] (E : DenseCompactification f)
    (C : Compactification (f ≫ g)) (α : E ⟶ C.ofComp g) : (E.postcomp g).obj ⟶ C :=
  ObjectProperty.homMk
    { h := α.hom.hom.h ≫ (C.ofCompGraph g).imageι ≫ pullback.fst C.p g
      ι_h := by
        have hj : E.obj.j ≫ α.hom.hom.h = (C.ofComp g).obj.j := α.hom.hom.ι_h
        change E.obj.j ≫ α.hom.hom.h ≫ (C.ofCompGraph g).imageι ≫ pullback.fst C.p g = C.j
        rw [← Category.assoc, hj, Compactification.ofComp_j, Scheme.Hom.toImage_imageι_assoc,
          Compactification.ofCompGraph_fst]
      h_π := by
        have hp : α.hom.hom.h ≫ (C.ofComp g).obj.p = E.obj.p := α.hom.hom.h_π
        change (α.hom.hom.h ≫ (C.ofCompGraph g).imageι ≫ pullback.fst C.p g) ≫ C.p = E.obj.p ≫ g
        rw [Category.assoc, Category.assoc, pullback.condition,
          ← Category.assoc (f := (C.ofCompGraph g).imageι), ← Compactification.ofComp_p,
          ← Category.assoc, hp] }

/-- For a proper morphism `g : Y ⟶ S`, postcomposing schematically dense compactifications of `f`
with `g` and including into `Compactification (f ≫ g)` is left adjoint to
`Compactification.ofCompFunctor f g`. -/
def postcompAdjunction (f : X ⟶ Y) (g : Y ⟶ S) [IsProper g] :
    postcompFunctor (f := f) g ⋙ (denseCompactificationProperty (f ≫ g)).ι ⊣
      Compactification.ofCompFunctor f g :=
  Adjunction.mkOfHomEquiv
    { homEquiv E C :=
        { toFun := postcompToOfComp E C
          invFun := ofCompToPostcomp E C
          left_inv _ := Compactification.hom_unique (C := (E.postcomp g).obj) _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := by
        intro E₁ _ _ _ _; exact Compactification.hom_unique (C := (E₁.postcomp g).obj) _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- For a proper morphism `g : Y ⟶ S`, `DenseCompactification.postcompFunctor g` is left adjoint to
the restriction of `Compactification.ofCompFunctor f g` to `DenseCompactification (f ≫ g)`. -/
def postcompDenseAdjunction (f : X ⟶ Y) (g : Y ⟶ S) [IsProper g] :
    postcompFunctor (f := f) g ⊣
      (denseCompactificationProperty (f ≫ g)).ι ⋙ Compactification.ofCompFunctor f g :=
  Adjunction.mkOfHomEquiv
    { homEquiv E D :=
        { toFun φ := postcompToOfComp E D.obj φ.hom
          invFun α := ObjectProperty.homMk (ofCompToPostcomp E D.obj α)
          left_inv _ := Subsingleton.elim _ _
          right_inv _ := Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

/-- Along a proper morphism `g : Y ⟶ S`, `DenseCompactification.postcompFunctor g` exhibits
`DenseCompactification f` as a coreflective full subcategory of `DenseCompactification (f ≫ g)`. -/
instance instCoreflectivePostcompFunctor {f : X ⟶ Y} (g : Y ⟶ S) [IsProper g] :
    Coreflective (postcompFunctor (f := f) g) where
  R := (denseCompactificationProperty (f ≫ g)).ι ⋙ Compactification.ofCompFunctor f g
  adj := postcompDenseAdjunction f g

end PostcompAdjunction

end TauCeti.DenseCompactification

/-! ### Disjoint-union (binary coproduct) compactifications -/

namespace TauCeti

section CoprodHelpers

private noncomputable def twoSummandCover (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂).OpenCover where
  I₀ := Bool
  X b := Bool.rec X₂ X₁ b
  f b := Bool.rec (motive := fun b ↦ Bool.rec X₂ X₁ b ⟶ X₁ ⨿ X₂) coprod.inr coprod.inl b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun b ↦ by cases b <;> dsimp <;> infer_instance⟩
    obtain ⟨y | y, rfl⟩ := (coprodMk X₁ X₂).surjective x
    · exact ⟨true, y, (coprodMk_inl X₁ X₂ y).symm⟩
    · exact ⟨false, y, (coprodMk_inr X₁ X₂ y).symm⟩

private instance instIsClosedImmersionCoprodInl (X₁ X₂ : Scheme.{u}) :
    IsClosedImmersion (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) :=
  IsClosedImmersion.of_isPreimmersion _ <| (isCompl_range_inl_inr X₁ X₂).symm.compl_eq ▸
    (coprod.inr : X₂ ⟶ X₁ ⨿ X₂).isOpenEmbedding.isOpen_range.isClosed_compl

private instance instIsClosedImmersionCoprodInr (X₁ X₂ : Scheme.{u}) :
    IsClosedImmersion (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) :=
  IsClosedImmersion.of_isPreimmersion _ <| (isCompl_range_inl_inr X₁ X₂).compl_eq ▸
    (coprod.inl : X₁ ⟶ X₁ ⨿ X₂).isOpenEmbedding.isOpen_range.isClosed_compl

private instance instQuasiCompactCoprodMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (j₁ : X₁ ⟶ Y₁) (j₂ : X₂ ⟶ Y₂) [QuasiCompact j₁] [QuasiCompact j₂] :
    QuasiCompact (coprod.map j₁ j₂) := by
  let 𝒰 := twoSummandCover X₁ X₂
  have : Finite 𝒰.I₀ := inferInstanceAs (Finite Bool)
  refine QuasiCompact.of_openCover (coprod.map j₁ j₂) 𝒰 fun b ↦ ?_
  rcases b with _ | _
  · change QuasiCompact (coprod.inr ≫ coprod.map j₁ j₂); rw [coprod.inr_map]; infer_instance
  · change QuasiCompact (coprod.inl ≫ coprod.map j₁ j₂); rw [coprod.inl_map]; infer_instance

private instance instIsProperCoprodDesc {Y₁ Y₂ S : Scheme.{u}}
    (p₁ : Y₁ ⟶ S) (p₂ : Y₂ ⟶ S) [IsProper p₁] [IsProper p₂] : IsProper (coprod.desc p₁ p₂) := by
  have hfac : coprod.map p₁ p₂ ≫ coprod.desc (𝟙 S) (𝟙 S) = coprod.desc p₁ p₂ := by
    apply coprod.hom_ext <;> simp
  have : IsProper (coprod.map p₁ p₂) :=
    IsZariskiLocalAtTarget.coprodMap p₁ p₂ inferInstance inferInstance
  rw [← hfac]; infer_instance

private theorem isSchemeTheoreticallyDominant_coprodMap {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (j₁ : X₁ ⟶ Y₁) (j₂ : X₂ ⟶ Y₂)
    [IsSchemeTheoreticallyDominant j₁] [IsSchemeTheoreticallyDominant j₂] :
    IsSchemeTheoreticallyDominant (coprod.map j₁ j₂) := by
  refine IsSchemeTheoreticallyDominant.of_openCover (twoSummandCover Y₁ Y₂) fun b ↦ ?_
  rcases b with _ | _
  · let p : pullback (coprod.map j₁ j₂) coprod.inr ⟶ Y₂ := pullback.snd (coprod.map j₁ j₂) _
    have h := (isPullback_inr_inr_coprodMap j₁ j₂).flip.isoPullback_hom_snd
    have : IsSchemeTheoreticallyDominant
        ((isPullback_inr_inr_coprodMap j₁ j₂).flip.isoPullback.hom ≫ p) := by
      rw [h]; infer_instance
    exact IsSchemeTheoreticallyDominant.of_comp
      (isPullback_inr_inr_coprodMap j₁ j₂).flip.isoPullback.hom p
  · let p : pullback (coprod.map j₁ j₂) coprod.inl ⟶ Y₁ := pullback.snd (coprod.map j₁ j₂) _
    have h := (isPullback_inl_inl_coprodMap j₁ j₂).flip.isoPullback_hom_snd
    have : IsSchemeTheoreticallyDominant
        ((isPullback_inl_inl_coprodMap j₁ j₂).flip.isoPullback.hom ≫ p) := by
      rw [h]; infer_instance
    exact IsSchemeTheoreticallyDominant.of_comp
      (isPullback_inl_inl_coprodMap j₁ j₂).flip.isoPullback.hom p

end CoprodHelpers

namespace Compactification

noncomputable section Coprod

variable {X₁ X₂ S : Scheme.{u}} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S}

/-- The disjoint-union compactification of `coprod.desc f₁ f₂ : X₁ ⨿ X₂ ⟶ S` with ambient scheme
`C₁.Xbar ⨿ C₂.Xbar`, open immersion `coprod.map C₁.j C₂.j`, and proper map `coprod.desc C₁.p C₂.p`.
-/
@[expose, implicit_reducible]
def coprod (C₁ : Compactification f₁) (C₂ : Compactification f₂) :
    Compactification (Limits.coprod.desc f₁ f₂) :=
  @ofHom _ _ _ _ (Limits.coprod.map C₁.j C₂.j) (Limits.coprod.desc C₁.p C₂.p)
    inferInstance (by exact instQuasiCompactCoprodMap C₁.j C₂.j)
    (by exact instIsProperCoprodDesc C₁.p C₂.p) (by apply Limits.coprod.hom_ext <;> simp)

/-- The ambient scheme of `C₁.coprod C₂` is `C₁.Xbar ⨿ C₂.Xbar`. -/
@[simp, grind =]
theorem coprod_Xbar (C₁ : Compactification f₁) (C₂ : Compactification f₂) :
    (C₁.coprod C₂).Xbar = (C₁.Xbar ⨿ C₂.Xbar) := (rfl)

/-- The open immersion of `C₁.coprod C₂` is `Limits.coprod.map C₁.j C₂.j`. -/
@[simp, grind =]
theorem coprod_j (C₁ : Compactification f₁) (C₂ : Compactification f₂) :
    (C₁.coprod C₂).j = Limits.coprod.map C₁.j C₂.j := (rfl)

/-- The proper structure morphism of `C₁.coprod C₂` is `Limits.coprod.desc C₁.p C₂.p`. -/
@[simp, grind =]
theorem coprod_p (C₁ : Compactification f₁) (C₂ : Compactification f₂) :
    (C₁.coprod C₂).p = Limits.coprod.desc C₁.p C₂.p := (rfl)

/-- Refinement morphisms on both summands induce a refinement on disjoint-union compactifications.
-/
@[expose]
def coprodMap {C₁ D₁ : Compactification f₁} {C₂ D₂ : Compactification f₂}
    (h₁ : C₁ ⟶ D₁) (h₂ : C₂ ⟶ D₂) : C₁.coprod C₂ ⟶ D₁.coprod D₂ :=
  ObjectProperty.homMk
    { h := Limits.coprod.map h₁.hom.h h₂.hom.h
      ι_h := by
        change (C₁.coprod C₂).j ≫ Limits.coprod.map h₁.hom.h h₂.hom.h = (D₁.coprod D₂).j
        rw [coprod_j, coprod_j]; apply Limits.coprod.hom_ext <;> simp
      h_π := by
        change Limits.coprod.map h₁.hom.h h₂.hom.h ≫ (D₁.coprod D₂).p = (C₁.coprod C₂).p
        rw [coprod_p, coprod_p]; apply Limits.coprod.hom_ext <;> simp }

/-- The underlying ambient morphism of `Compactification.coprodMap h₁ h₂` is
`Limits.coprod.map h₁.hom.h h₂.hom.h`. -/
@[simp, grind =]
theorem coprodMap_hom_h {C₁ D₁ : Compactification f₁} {C₂ D₂ : Compactification f₂}
    (h₁ : C₁ ⟶ D₁) (h₂ : C₂ ⟶ D₂) :
    (coprodMap h₁ h₂).hom.h = Limits.coprod.map h₁.hom.h h₂.hom.h := by rfl

/-- `Compactification.coprodMap` preserves identity morphisms. -/
@[simp]
theorem coprodMap_id (C₁ : Compactification f₁) (C₂ : Compactification f₂) :
    coprodMap (𝟙 C₁) (𝟙 C₂) = 𝟙 (C₁.coprod C₂) := by
  apply ObjectProperty.hom_ext; apply Factorisation.Hom.ext
  change Limits.coprod.map (𝟙 C₁.Xbar) (𝟙 C₂.Xbar) = 𝟙 (C₁.Xbar ⨿ C₂.Xbar)
  apply Limits.coprod.hom_ext <;> simp

/-- `Compactification.coprodMap` preserves composition of refinement morphisms in each summand. -/
@[simp]
theorem coprodMap_comp {C₁ D₁ E₁ : Compactification f₁} {C₂ D₂ E₂ : Compactification f₂}
    (h₁ : C₁ ⟶ D₁) (k₁ : D₁ ⟶ E₁) (h₂ : C₂ ⟶ D₂) (k₂ : D₂ ⟶ E₂) :
    coprodMap (h₁ ≫ k₁) (h₂ ≫ k₂) = coprodMap h₁ h₂ ≫ coprodMap k₁ k₂ := by
  apply ObjectProperty.hom_ext; apply Factorisation.Hom.ext
  change Limits.coprod.map (h₁ ≫ k₁).hom.h (h₂ ≫ k₂).hom.h =
    Limits.coprod.map h₁.hom.h h₂.hom.h ≫ Limits.coprod.map k₁.hom.h k₂.hom.h
  apply Limits.coprod.hom_ext <;> simp

/-- Disjoint unions of compactifications preserve scheme-theoretic density of the interior. -/
instance coprod_isSchemeTheoreticallyDominant (C₁ : Compactification f₁) (C₂ : Compactification f₂)
    [IsSchemeTheoreticallyDominant C₁.j] [IsSchemeTheoreticallyDominant C₂.j] :
    IsSchemeTheoreticallyDominant (C₁.coprod C₂).j := by
  rw [coprod_j]; exact isSchemeTheoreticallyDominant_coprodMap C₁.j C₂.j

end Coprod

end Compactification

namespace DenseCompactification

/-- The disjoint union of two schematically dense compactifications over `S`. -/
@[expose, implicit_reducible]
noncomputable def coprod {X₁ X₂ S : Scheme.{u}} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S}
    (C₁ : DenseCompactification f₁) (C₂ : DenseCompactification f₂) :
    DenseCompactification (Limits.coprod.desc f₁ f₂) :=
  ⟨C₁.obj.coprod C₂.obj, (denseCompactificationProperty_iff _ _).mpr inferInstance⟩

/-- Definitional unfolding of `DenseCompactification.coprod`. -/
theorem coprod_def {X₁ X₂ S : Scheme.{u}} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S}
    (C₁ : DenseCompactification f₁) (C₂ : DenseCompactification f₂) :
    C₁.coprod C₂ = ⟨C₁.obj.coprod C₂.obj, (denseCompactificationProperty_iff _ _).mpr
      inferInstance⟩ := (rfl)

/-- The underlying compactification of `C₁.coprod C₂` is `C₁.obj.coprod C₂.obj`. -/
@[simp, grind =]
theorem coprod_obj {X₁ X₂ S : Scheme.{u}} {f₁ : X₁ ⟶ S} {f₂ : X₂ ⟶ S}
    (C₁ : DenseCompactification f₁) (C₂ : DenseCompactification f₂) :
    (C₁.coprod C₂).obj = C₁.obj.coprod C₂.obj := (rfl)

end DenseCompactification

end TauCeti

namespace AlgebraicGeometry

/-- Binary coproducts (disjoint unions) of compactifiable morphisms over `S` are compactifiable. -/
instance instIsCompactifiableCoprodDesc {X₁ X₂ S : Scheme.{u}} (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)
    [h₁ : IsCompactifiable f₁] [h₂ : IsCompactifiable f₂] :
    IsCompactifiable (Limits.coprod.desc f₁ f₂) := by
  obtain ⟨C₁⟩ := h₁.nonempty_compactification; obtain ⟨C₂⟩ := h₂.nonempty_compactification
  exact ⟨⟨C₁.coprod C₂⟩⟩

end AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### Non-compactifiable counterexamples over any field -/

/-- Over any nontrivial commutative ring `R`, `Spec R[X₀, X₁, …] ⟶ Spec R` is not locally of finite
type. -/
theorem not_locallyOfFiniteType_mvPolynomial_nat {R : Type u} [CommRing R] [Nontrivial R] :
    ¬ LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ℕ R)))) := by
  classical
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]; intro hft
  have : Algebra.FiniteType R (MvPolynomial ℕ R) := RingHom.finiteType_algebraMap.mp hft
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := MvPolynomial ℕ R)
  let V : Finset ℕ := s.biUnion MvPolynomial.vars
  have hsub (p : MvPolynomial ℕ R) (hp : p ∈ Algebra.adjoin R (s : Set (MvPolynomial ℕ R))) :
      p.vars ⊆ V := by
    induction hp using Algebra.adjoin_induction with
    | mem q hq => exact Finset.subset_biUnion_of_mem MvPolynomial.vars hq
    | algebraMap r =>
      change (MvPolynomial.C r).vars ⊆ V; rw [MvPolynomial.vars_C]; exact Finset.empty_subset V
    | add p q _ _ hp hq =>
      exact (MvPolynomial.vars_add_subset p q).trans (Finset.union_subset hp hq)
    | mul p q _ _ hp hq =>
      exact (MvPolynomial.vars_mul p q).trans (Finset.union_subset hp hq)
  let m : ℕ := V.sup id + 1
  have hmV : m ∈ V := by
    have hX : (MvPolynomial.X m : MvPolynomial ℕ R) ∈
        Algebra.adjoin R (s : Set (MvPolynomial ℕ R)) := by rw [hs]; exact Algebra.mem_top
    have hvars := hsub (MvPolynomial.X m) hX
    rw [MvPolynomial.vars_X] at hvars; exact hvars (Finset.mem_singleton_self m)
  exact Nat.lt_irrefl _ (Nat.lt_succ_iff.mpr (Finset.le_sup (f := id) hmV))

/-- Over any field `K`, `Spec K[X₀, X₁, …] ⟶ Spec K` is not compactifiable. -/
theorem not_isCompactifiable_mvPolynomial_nat {K : Type u} [Field K] :
    ¬ IsCompactifiable (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial ℕ K)))) :=
  fun h ↦ not_locallyOfFiniteType_mvPolynomial_nat (IsCompactifiable.locallyOfFiniteType _ (h := h))

/-- Over any field `K`, the affine line with doubled origin glued from two copies of `Spec K[X]`
along `D(X)` is quasi-compact and locally of finite type over `Spec K`, but is not separated. -/
theorem quasiCompact_and_locallyOfFiniteType_and_not_isSeparated_doubledOriginLine
    {K : Type u} [Field K] :
    let U : (Spec (.of (Polynomial K))).Opens :=
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)
    let f := pushout.desc (Spec (.of (Polynomial K)) ↘ Spec (.of K))
      (Spec (.of (Polynomial K)) ↘ Spec (.of K))
      (rfl : U.ι ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K)) =
        U.ι ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K)))
    QuasiCompact f ∧ LocallyOfFiniteType f ∧ ¬ IsSeparated f := by
  intro U f
  refine ⟨QuasiCompact.pushout_desc U.ι U.ι _ _ rfl,
    LocallyOfFiniteType.pushout_desc U.ι U.ι _ _ rfl, fun hsep ↦ ?_⟩
  have hClosedLift := (IsSeparated.pushout_desc_iff U.ι U.ι _ _ rfl).mp hsep
  have hfac : pullback.lift U.ι U.ι
      (rfl : U.ι ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K)) =
        U.ι ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K))) =
      U.ι ≫ pullback.diagonal (Spec (.of (Polynomial K)) ↘ Spec (.of K)) := by
    apply pullback.hom_ext <;> simp
  rw [hfac, IsClosedImmersion.comp_iff] at hClosedLift
  have hClosedRange : IsClosed (Set.range U.ι) := hClosedLift.isClosedEmbedding.isClosed_range
  rw [Scheme.Opens.range_ι] at hClosedRange
  let F : Set (PrimeSpectrum (Polynomial K)) :=
    (PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) : Set (PrimeSpectrum (Polynomial K)))
  change IsClosed F at hClosedRange
  let pGen : PrimeSpectrum (Polynomial K) := ⟨⊥, inferInstance⟩
  let pZero : PrimeSpectrum (Polynomial K) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K)) ⟨⊥, inferInstance⟩
  have hpGen : pGen ∈ F := (PrimeSpectrum.mem_basicOpen _ _).mpr Polynomial.X_ne_zero
  refine (PrimeSpectrum.mem_basicOpen _ _).mp (?_ : pZero ∈ F) Polynomial.eval_X
  rw [← hClosedRange.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  intro P hP
  rw [Ideal.mem_bot.mp ((PrimeSpectrum.mem_vanishingIdeal F P).mp hP pGen hpGen)]
  exact Ideal.zero_mem _

/-- Over any field `K`, the affine line with doubled origin glued from two copies of `Spec K[X]`
along `D(X)` is not compactifiable over `Spec K`. -/
theorem not_isCompactifiable_doubledOriginLine {K : Type u} [Field K] :
    let U : (Spec (.of (Polynomial K))).Opens :=
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K)
    ¬ IsCompactifiable (pushout.desc (Spec (.of (Polynomial K)) ↘ Spec (.of K))
      (Spec (.of (Polynomial K)) ↘ Spec (.of K))
      (rfl : U.ι ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K)) =
        U.ι ≫ (Spec (.of (Polynomial K)) ↘ Spec (.of K)))) :=
  fun h ↦ (quasiCompact_and_locallyOfFiniteType_and_not_isSeparated_doubledOriginLine
    (K := K)).2.2 (IsCompactifiable.isSeparated _ (h := h))

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity and strictness witness: the affine line `Spec ℚ[X] ⟶ Spec ℚ` has nontrivial
underlying space and is compactifiable, yet is not proper. -/
theorem isCompactifiable_and_not_isProper_affineLine_rat :
    let f := Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
    Nontrivial (Spec (.of (Polynomial ℚ))) ∧ IsCompactifiable f ∧ ¬ IsProper f := by
  intro f
  let p₀ : Spec (.of (Polynomial ℚ)) := ⟨⊥, inferInstance⟩
  let p₁ : Spec (.of (Polynomial ℚ)) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) ⟨⊥, inferInstance⟩
  have hpne : p₀ ≠ p₁ := fun h ↦ by
    have hmem : Polynomial.X ∈ p₁.asIdeal := by
      change Polynomial.eval (0 : ℚ) Polynomial.X ∈ (⊥ : Ideal ℚ); simp
    rw [← h] at hmem; exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)
  have : LocallyOfFiniteType f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  refine ⟨⟨p₀, p₁, hpne⟩, inferInstance, fun hp ↦ ?_⟩
  exact Polynomial.not_isField ℚ
    ((Scheme.ΓSpecIso (.of (Polynomial ℚ))).commRingCatIsoToRingEquiv.symm.toMulEquiv.isField
      (isField_of_universallyClosed ℚ f))

/-- Non-vacuity and sharpness witness: the affine line with doubled origin over `Spec ℚ` has
nontrivial underlying space and is quasi-compact and locally of finite type, yet is not
compactifiable. -/
theorem nontrivial_and_not_isCompactifiable_doubledOriginLine_rat :
    let U : (Spec (.of (Polynomial ℚ))).Opens :=
      PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ)
    let f := pushout.desc (Spec (.of (Polynomial ℚ)) ↘ Spec (.of ℚ))
      (Spec (.of (Polynomial ℚ)) ↘ Spec (.of ℚ))
      (rfl : U.ι ≫ (Spec (.of (Polynomial ℚ)) ↘ Spec (.of ℚ)) =
        U.ι ≫ (Spec (.of (Polynomial ℚ)) ↘ Spec (.of ℚ)))
    Nontrivial ↑(pushout U.ι U.ι) ∧ QuasiCompact f ∧
      LocallyOfFiniteType f ∧ ¬ IsCompactifiable f := by
  intro U f
  let p₀ : Spec (.of (Polynomial ℚ)) := ⟨⊥, inferInstance⟩
  let p₁ : Spec (.of (Polynomial ℚ)) :=
    PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℚ)) ⟨⊥, inferInstance⟩
  have hpne : p₀ ≠ p₁ := fun h ↦ by
    have hmem : Polynomial.X ∈ p₁.asIdeal := by
      change Polynomial.eval (0 : ℚ) Polynomial.X ∈ (⊥ : Ideal ℚ); simp
    rw [← h] at hmem; exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)
  have hprops :=
    quasiCompact_and_locallyOfFiniteType_and_not_isSeparated_doubledOriginLine (K := ℚ)
  exact ⟨⟨pushout.inl U.ι U.ι p₀, pushout.inl U.ι U.ι p₁,
    fun h ↦ hpne ((pushout.inl U.ι U.ι).isOpenEmbedding.injective h)⟩,
    hprops.1, hprops.2.1, not_isCompactifiable_doubledOriginLine⟩

end Witnesses

end AlgebraicGeometry

end
