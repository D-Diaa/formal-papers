module

public import PaperLib.AlgebraicGeometry.AnalyticSpace.LocalModels
import PaperLib.AlgebraicGeometry.FormalScheme.Basic
import Mathlib.RingTheory.Filtration
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.MaximalIdeal
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Rechart
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison

/-!
# Complex Analytic Spaces, Subspaces, and the Universal Property of `ℂⁿ`

This module defines general complex analytic spaces (`ComplexAnalyticSpace`) as locally ringed
spaces over `Spec ℂ` locally isomorphic to local analytic model spaces in `ℂⁿ`, constructs their
category, canonical `ℂ`-algebra structure, chart-independent residue-field identification
`κ(x) ≃+* ℂ`, open and closed analytic subspaces, the full faithful embedding of boundaryless
finite-dimensional complex manifolds, stalk Noetherianity, and the universal property of `ℂⁿ` under
standard Lean axioms.

## Main declarations
* `AlgebraicGeometry.LocallyRingedSpace.IsComplexAnalytic`,
  `AlgebraicGeometry.ComplexAnalyticSpace`: complex analytic spaces and their category.
* `AlgebraicGeometry.ComplexAnalyticSpace.residueFieldEquivComplex`, `stalkEval`, `evalAt`:
  intrinsic `ℂ`-residue field isomorphism and point evaluation.
* `AlgebraicGeometry.ComplexAnalyticSpace.restrictOpen`,
  `AlgebraicGeometry.LocallyRingedSpace.IdealSheaf.IsLocallyFinitelyGenerated`,
  `AlgebraicGeometry.ComplexAnalyticSpace.closedSubspace`: open and closed analytic subspaces.
* `AlgebraicGeometry.ComplexAnalyticSpace.ofManifold`, `ofManifoldHomEquiv`,
  `affineSpaceHomEquivSections`, `affineSpaceUniversalEquiv`: manifold embedding and universal
  property of `ℂⁿ`.
-/

public noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite Filter
open scoped Topology ContDiff Manifold
open TauCeti.holomorphicStructureSheaf

namespace AlgebraicGeometry
section InternalHelpers
private def specHomEquiv (X : LocallyRingedSpace.{0}) (R : CommRingCat.{0}) :
    (R ⟶ X.presheaf.obj (op ⊤)) ≃ (X ⟶ (Spec R).toLocallyRingedSpace) where
  toFun φ := ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R) (op φ)
  invFun ψ := ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).symm ψ).unop
  left_inv φ := congrArg Quiver.Hom.unop
    ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).left_inv (op φ))
  right_inv := (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).right_inv

private lemma specHomEquiv_naturality_left_symm {X' X : LocallyRingedSpace.{0}}
    {R : CommRingCat.{0}} (α : X' ⟶ X) (ψ : X ⟶ (Spec R).toLocallyRingedSpace) :
    (specHomEquiv X' R).symm (α ≫ ψ) =
      (specHomEquiv X R).symm ψ ≫ LocallyRingedSpace.Γ.map α.op :=
  congrArg Quiver.Hom.unop (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left_symm α
    (ψ : X ⟶ Spec.toLocallyRingedSpace.obj (op R)))

private lemma specHomEquiv_naturality_right_symm {X : LocallyRingedSpace.{0}}
    {R' R : CommRingCat.{0}} (ψ : X ⟶ (Spec R).toLocallyRingedSpace) (f : R' ⟶ R) :
    (specHomEquiv X R').symm (ψ ≫ (Spec.map f).toLRSHom) = f ≫ (specHomEquiv X R).symm ψ :=
  congrArg Quiver.Hom.unop (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm
    (ψ : X ⟶ Spec.toLocallyRingedSpace.obj (op R)) f.op)

private lemma lrs_stalkMap_comp_apply {A B C : LocallyRingedSpace.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (a : A) (s : C.presheaf.stalk (g.base (f.base a))) :
    (f ≫ g).stalkMap a s = f.stalkMap a (g.stalkMap (f.base a) s) :=
  congrArg (fun φ : C.presheaf.stalk ((f ≫ g).base a) ⟶ A.presheaf.stalk a ↦ φ s)
    (LocallyRingedSpace.stalkMap_comp f g a)

private def lrsIsoOfRangeEq {X Y Z : LocallyRingedSpace.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion f] [LocallyRingedSpace.IsOpenImmersion g]
    (h : Set.range f.base = Set.range g.base) : X ≅ Y where
  hom := LocallyRingedSpace.IsOpenImmersion.lift g f h.le
  inv := LocallyRingedSpace.IsOpenImmersion.lift f g h.symm.le
  hom_inv_id := by rw [← cancel_mono f]; simp
  inv_hom_id := by rw [← cancel_mono g]; simp

private lemma lrsIsoOfRangeEq_hom {X Y Z : LocallyRingedSpace.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [LocallyRingedSpace.IsOpenImmersion f] [LocallyRingedSpace.IsOpenImmersion g]
    (h : Set.range f.base = Set.range g.base) : (lrsIsoOfRangeEq f g h).hom ≫ g = f :=
  LocallyRingedSpace.IsOpenImmersion.lift_fac g f h.le

private def lrsRestrictIso {X Y : LocallyRingedSpace.{0}} (e : X ≅ Y)
    {U : Opens X.carrier} {V : Opens Y.carrier}
    (hUV : (U : Set X.carrier) = e.hom.base ⁻¹' (V : Set Y.carrier)) :
    X.restrict U.isOpenEmbedding ≅ Y.restrict V.isOpenEmbedding :=
  lrsIsoOfRangeEq (X.ofRestrict U.isOpenEmbedding ≫ e.hom) (Y.ofRestrict V.isOpenEmbedding) <| by
    ext y; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · refine hx ▸ ⟨⟨e.hom.base x.1, ?_⟩, rfl⟩
      have hxU : x.1 ∈ (U : Set X.carrier) := x.2; rwa [hUV] at hxU
    · refine hv ▸ ⟨⟨e.inv.base v.1, ?_⟩, LocallyRingedSpace.iso_inv_base_hom_base_apply e v.1⟩
      change e.inv.base v.1 ∈ (U : Set X.carrier)
      rw [hUV, Set.mem_preimage, LocallyRingedSpace.iso_inv_base_hom_base_apply]; exact v.2

private lemma lrsRestrictIso_hom_ofRestrict {X Y : LocallyRingedSpace.{0}} (e : X ≅ Y)
    {U : Opens X.carrier} {V : Opens Y.carrier}
    (hUV : (U : Set X.carrier) = e.hom.base ⁻¹' (V : Set Y.carrier)) :
    (lrsRestrictIso e hUV).hom ≫ Y.ofRestrict V.isOpenEmbedding =
      X.ofRestrict U.isOpenEmbedding ≫ e.hom := lrsIsoOfRangeEq_hom _ _ _

private def lrsRestrictNestedIso {X : LocallyRingedSpace.{0}} {W U : Opens X.carrier}
    (hWU : W ≤ U) : (X.restrict U.isOpenEmbedding).restrict
      ((Opens.map (X.ofRestrict U.isOpenEmbedding).base).obj W).isOpenEmbedding ≅
      X.restrict W.isOpenEmbedding :=
  lrsIsoOfRangeEq ((X.restrict U.isOpenEmbedding).ofRestrict
    ((Opens.map (X.ofRestrict U.isOpenEmbedding).base).obj W).isOpenEmbedding ≫
      X.ofRestrict U.isOpenEmbedding) (X.ofRestrict W.isOpenEmbedding) <| by
    ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ ⟨⟨y.1.1, y.2⟩, rfl⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ ⟨⟨⟨y.1, hWU y.2⟩, y.2⟩, rfl⟩⟩

private lemma lrsRestrictNestedIso_hom_ofRestrict {X : LocallyRingedSpace.{0}}
    {W U : Opens X.carrier} (hWU : W ≤ U) :
    (lrsRestrictNestedIso hWU).hom ≫ X.ofRestrict W.isOpenEmbedding =
      (X.restrict U.isOpenEmbedding).ofRestrict
        ((Opens.map (X.ofRestrict U.isOpenEmbedding).base).obj W).isOpenEmbedding ≫
        X.ofRestrict U.isOpenEmbedding := lrsIsoOfRangeEq_hom _ _ _

private lemma lrsRestrictNestedIso_inv_ofRestrict {X : LocallyRingedSpace.{0}}
    {W U : Opens X.carrier} (hWU : W ≤ U) : (lrsRestrictNestedIso hWU).inv ≫
      (X.restrict U.isOpenEmbedding).ofRestrict
        ((Opens.map (X.ofRestrict U.isOpenEmbedding).base).obj W).isOpenEmbedding ≫
      X.ofRestrict U.isOpenEmbedding = X.ofRestrict W.isOpenEmbedding := by
  rw [← lrsRestrictNestedIso_hom_ofRestrict hWU, Iso.inv_hom_id_assoc]

private lemma lrs_iso_hom_inv_base_apply {X Y : LocallyRingedSpace.{0}} (e : X ≅ Y) (x : X) :
    e.inv.base (e.hom.base x) = x := congrArg (fun φ : X ⟶ X ↦ φ.base x) e.hom_inv_id

private lemma lrs_stalkMap_comp_congr_germ {A B C : LocallyRingedSpace.{0}}
    {f₁ : A ⟶ B} {g₁ : B ⟶ C} {f₂ : A ⟶ C} (h : f₁ ≫ g₁ = f₂)
    (a : A) {V : Opens C.carrier} (ha : f₂.base a ∈ V) (s : C.presheaf.obj (op V)) :
    f₁.stalkMap a (g₁.stalkMap (f₁.base a) (C.presheaf.germ V (g₁.base (f₁.base a))
      ((congrArg (fun φ : A ⟶ C ↦ φ.base a) h).symm ▸ ha) s)) =
      f₂.stalkMap a (C.presheaf.germ V (f₂.base a) ha s) := by
  have hb : g₁.base (f₁.base a) ∈ V := (congrArg (fun φ : A ⟶ C ↦ φ.base a) h).symm ▸ ha
  refine (lrs_stalkMap_comp_apply f₁ g₁ a _).symm.trans <|
    (congrArg (· (C.presheaf.germ V (g₁.base (f₁.base a)) hb s))
      (LocallyRingedSpace.stalkMap_congr_hom (f₁ ≫ g₁) f₂ h a)).trans
      (congrArg (f₂.stalkMap a) (TopCat.Presheaf.germ_stalkSpecializes_apply C.presheaf _ _ _))
end InternalHelpers

namespace LocallyRingedSpace
/-- A locally ringed space `(X, 𝒪_X)` with `π : X ⟶ Spec ℂ` is **complex analytic** if every
point has an open neighborhood isomorphic over `Spec ℂ` to a local analytic model in `ℂⁿ`. -/
def IsComplexAnalytic (X : LocallyRingedSpace.{0})
    (π : X ⟶ (Spec (.of ℂ)).toLocallyRingedSpace) : Prop :=
  ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (n : ℕ) (M : LocalModelSpace n)
    (e : X.restrict U.isOpenEmbedding ≅ M.toLocallyRingedSpace),
    e.hom ≫ M.toSpecComplex = X.ofRestrict U.isOpenEmbedding ≫ π

theorem isComplexAnalytic_def (X : LocallyRingedSpace.{0})
    (π : X ⟶ (Spec (.of ℂ)).toLocallyRingedSpace) : X.IsComplexAnalytic π ↔
      ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (n : ℕ) (M : LocalModelSpace n)
        (e : X.restrict U.isOpenEmbedding ≅ M.toLocallyRingedSpace),
        e.hom ≫ M.toSpecComplex = X.ofRestrict U.isOpenEmbedding ≫ π := Iff.rfl

@[simp, grind =] theorem isComplexAnalytic_iff (X : LocallyRingedSpace.{0})
    (π : X ⟶ (Spec (.of ℂ)).toLocallyRingedSpace) : X.IsComplexAnalytic π ↔
      ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (n : ℕ) (M : LocalModelSpace n)
        (e : X.restrict U.isOpenEmbedding ≅ M.toLocallyRingedSpace),
        e.hom ≫ M.toSpecComplex = X.ofRestrict U.isOpenEmbedding ≫ π := Iff.rfl

theorem IsComplexAnalytic.of_iso {X Y : LocallyRingedSpace.{0}}
    {πX : X ⟶ (Spec (.of ℂ)).toLocallyRingedSpace} {πY : Y ⟶ (Spec (.of ℂ)).toLocallyRingedSpace}
    (hY : Y.IsComplexAnalytic πY) (e : X ≅ Y) (he : e.hom ≫ πY = πX) : X.IsComplexAnalytic πX := by
  intro x; obtain ⟨V, hyV, n, M, eV, heV⟩ := hY (e.hom.base x)
  let U : Opens X.carrier := (Opens.map e.hom.base).obj V
  refine ⟨U, hyV, n, M, lrsRestrictIso e (rfl : (U : Set X.carrier) = _) ≪≫ eV, ?_⟩
  rw [Iso.trans_hom, Category.assoc, heV, ← Category.assoc,
    lrsRestrictIso_hom_ofRestrict e (rfl : (U : Set X.carrier) = _), Category.assoc, he]

namespace IdealSheaf
universe u
/-- An ideal sheaf `I` on `X` is locally finitely generated if every point admits an open
neighborhood `U` and a finite tuple of sections whose germs span `I.stalkIdeal` on `U`. -/
def IsLocallyFinitelyGenerated {X : LocallyRingedSpace.{u}} (I : IdealSheaf X) : Prop :=
  ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (k : ℕ) (g : Fin k → X.presheaf.obj (op U)),
    ∀ (y : X) (hy : y ∈ U),
      I.stalkIdeal y = Ideal.span (Set.range fun j ↦ X.presheaf.germ U y hy (g j))

/-- Definitional unfolding of `IdealSheaf.IsLocallyFinitelyGenerated`. -/
theorem isLocallyFinitelyGenerated_def {X : LocallyRingedSpace.{u}} (I : IdealSheaf X) :
    I.IsLocallyFinitelyGenerated =
      (∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (k : ℕ) (g : Fin k → X.presheaf.obj (op U)),
        ∀ (y : X) (hy : y ∈ U),
          I.stalkIdeal y = Ideal.span (Set.range fun j ↦ X.presheaf.germ U y hy (g j))) := by rfl

/-- Characterization of `IdealSheaf.IsLocallyFinitelyGenerated`. -/
@[simp, grind =] theorem isLocallyFinitelyGenerated_iff {X : LocallyRingedSpace.{u}}
    (I : IdealSheaf X) :
    I.IsLocallyFinitelyGenerated ↔
      ∀ x : X, ∃ (U : Opens X.carrier) (_ : x ∈ U) (k : ℕ) (g : Fin k → X.presheaf.obj (op U)),
        ∀ (y : X) (hy : y ∈ U),
          I.stalkIdeal y = Ideal.span (Set.range fun j ↦ X.presheaf.germ U y hy (g j)) :=
  Iff.rfl

theorem isLocallyFinitelyGenerated_ofSections {X : LocallyRingedSpace.{u}} {k : ℕ}
    (g : Fin k → X.presheaf.obj (op ⊤)) : (ofSections g).IsLocallyFinitelyGenerated :=
  fun x ↦ ⟨⊤, Opens.mem_top x, k, g, fun y _ ↦ stalkIdeal_ofSections g y⟩
end IdealSheaf
end LocallyRingedSpace

namespace LocalModelSpace
theorem isComplexAnalytic {n : ℕ} (M : LocalModelSpace n) :
    M.toLocallyRingedSpace.IsComplexAnalytic M.toSpecComplex :=
  fun x ↦ ⟨⊤, Opens.mem_top x, n, M, M.toLocallyRingedSpace.restrictTopIso, rfl⟩
end LocalModelSpace

/-- A **complex analytic space** is a locally ringed space over `Spec ℂ` locally isomorphic over
`Spec ℂ` to local analytic model spaces in `ℂⁿ`. -/
structure ComplexAnalyticSpace : Type 1 where
  /-- The underlying locally ringed space `(X, 𝒪_X)`. -/
  toLocallyRingedSpace : LocallyRingedSpace.{0}
  /-- The canonical structure morphism `X ⟶ Spec ℂ`. -/
  toSpecComplex : toLocallyRingedSpace ⟶ (Spec (.of ℂ)).toLocallyRingedSpace
  /-- Local isomorphism to local analytic model spaces over `Spec ℂ`. -/
  isComplexAnalytic : toLocallyRingedSpace.IsComplexAnalytic toSpecComplex

namespace LocalModelSpace
/-- View a local analytic model space `M` as a `ComplexAnalyticSpace`. -/
@[expose, implicit_reducible]
def toComplexAnalyticSpace {n : ℕ} (M : LocalModelSpace n) : ComplexAnalyticSpace :=
  ⟨M.toLocallyRingedSpace, M.toSpecComplex, M.isComplexAnalytic⟩
end LocalModelSpace

namespace ComplexAnalyticSpace
/-- The underlying topological space of a complex analytic space. -/
abbrev carrier (X : ComplexAnalyticSpace) : TopCat.{0} := X.toLocallyRingedSpace.carrier

instance : CoeSort ComplexAnalyticSpace Type := ⟨fun X ↦ X.toLocallyRingedSpace.carrier⟩

/-- The structure sheaf presheaf of a complex analytic space. -/
abbrev presheaf (X : ComplexAnalyticSpace) : (X.carrier).Presheaf CommRingCat.{0} :=
  X.toLocallyRingedSpace.presheaf

/-- The empty complex analytic space. -/
def empty : ComplexAnalyticSpace := ⟨∅, LocallyRingedSpace.emptyTo _, fun x ↦ PEmpty.elim x⟩

/-- Underlying locally ringed space of `ComplexAnalyticSpace.empty`. -/
theorem empty_toLocallyRingedSpace : empty.toLocallyRingedSpace = (∅ : LocallyRingedSpace.{0}) := by
  rfl

/-- The empty complex analytic space has empty underlying carrier. -/
instance instIsEmptyEmpty : IsEmpty empty := inferInstanceAs (IsEmpty PEmpty)

instance : EmptyCollection ComplexAnalyticSpace := ⟨empty⟩

/-- A **holomorphic morphism** between complex analytic spaces is a morphism of locally ringed
spaces over `Spec ℂ`. -/
@[ext] structure Hom (X Y : ComplexAnalyticSpace) : Type where
  /-- The underlying morphism of locally ringed spaces. -/
  toLRSHom : X.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace
  /-- Compatibility with the structure morphisms to `Spec ℂ`. -/
  over_spec : toLRSHom ≫ Y.toSpecComplex = X.toSpecComplex

instance instCategory : Category ComplexAnalyticSpace where
  Hom := Hom
  id X := ⟨𝟙 X.toLocallyRingedSpace, Category.id_comp _⟩
  comp f g := ⟨f.toLRSHom ≫ g.toLRSHom, by rw [Category.assoc, g.over_spec, f.over_spec]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[simp] theorem id_toLRSHom (X : ComplexAnalyticSpace) :
    (𝟙 X : X ⟶ X).toLRSHom = 𝟙 X.toLocallyRingedSpace := rfl

@[simp] theorem comp_toLRSHom {X Y Z : ComplexAnalyticSpace} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toLRSHom = f.toLRSHom ≫ g.toLRSHom := rfl

@[simp] theorem id_base (X : ComplexAnalyticSpace) (x : X) :
    (𝟙 X : X ⟶ X).toLRSHom.base x = x := rfl

@[simp] theorem comp_base {X Y Z : ComplexAnalyticSpace} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toLRSHom.base x = g.toLRSHom.base (f.toLRSHom.base x) := rfl

/-- The canonical morphism from the empty complex analytic space to any `X`. -/
def emptyTo (X : ComplexAnalyticSpace) : empty ⟶ X :=
  ⟨LocallyRingedSpace.emptyTo X.toLocallyRingedSpace, by
    have : Unique (empty.toLocallyRingedSpace ⟶ (Spec (.of ℂ)).toLocallyRingedSpace) :=
      inferInstanceAs (Unique ((∅ : LocallyRingedSpace.{0}) ⟶ _))
    exact Subsingleton.elim _ _⟩

instance {X : ComplexAnalyticSpace} : Unique (empty ⟶ X) where
  default := emptyTo X
  uniq _ := Hom.ext <| by
    have : Unique (empty.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace) :=
      inferInstanceAs (Unique ((∅ : LocallyRingedSpace.{0}) ⟶ _))
    exact Subsingleton.elim _ _

/-- The empty complex analytic space is initial in `ComplexAnalyticSpace`. -/
def emptyIsInitial : Limits.IsInitial empty := Limits.IsInitial.ofUnique _

/-- Lift an isomorphism of underlying locally ringed spaces over `Spec ℂ` to an isomorphism in
`ComplexAnalyticSpace`. -/
def isoOfLRSIso {X Y : ComplexAnalyticSpace} (e : X.toLocallyRingedSpace ≅ Y.toLocallyRingedSpace)
    (he : e.hom ≫ Y.toSpecComplex = X.toSpecComplex) : X ≅ Y where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, by rw [← he, Iso.inv_hom_id_assoc]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Forward underlying LRS morphism of `isoOfLRSIso`. -/
@[simp] theorem isoOfLRSIso_hom_toLRSHom {X Y : ComplexAnalyticSpace}
    (e : X.toLocallyRingedSpace ≅ Y.toLocallyRingedSpace)
    (he : e.hom ≫ Y.toSpecComplex = X.toSpecComplex) :
    (isoOfLRSIso e he).hom.toLRSHom = e.hom := by rfl

/-- Inverse underlying LRS morphism of `isoOfLRSIso`. -/
@[simp] theorem isoOfLRSIso_inv_toLRSHom {X Y : ComplexAnalyticSpace}
    (e : X.toLocallyRingedSpace ≅ Y.toLocallyRingedSpace)
    (he : e.hom ≫ Y.toSpecComplex = X.toSpecComplex) :
    (isoOfLRSIso e he).inv.toLRSHom = e.inv := by rfl

/-- The forgetful functor from `ComplexAnalyticSpace` to `LocallyRingedSpace`. -/
@[expose] def forgetToLocallyRingedSpace : ComplexAnalyticSpace ⥤ LocallyRingedSpace.{0} where
  obj X := X.toLocallyRingedSpace
  map f := f.toLRSHom

/-- Object action of `forgetToLocallyRingedSpace`. -/
@[simp] theorem forgetToLocallyRingedSpace_obj (X : ComplexAnalyticSpace) :
    forgetToLocallyRingedSpace.obj X = X.toLocallyRingedSpace := rfl

/-- Morphism action of `forgetToLocallyRingedSpace`. -/
@[simp] theorem forgetToLocallyRingedSpace_map {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) :
    forgetToLocallyRingedSpace.map f = f.toLRSHom := rfl

instance : forgetToLocallyRingedSpace.Faithful := ⟨fun h ↦ Hom.ext h⟩

instance : forgetToLocallyRingedSpace.ReflectsIsomorphisms where
  reflects f hf :=
    have : IsIso f.toLRSHom := hf
    (isoOfLRSIso (asIso f.toLRSHom) f.over_spec).isIso_hom

section ComplexAlgebraAndEvaluation
/-- The canonical `ℂ →+* Γ(X, ⊤)` induced by `X.toSpecComplex` and `Scheme.ΓSpecIso (.of ℂ)`. -/
def constSectionHom (X : ComplexAnalyticSpace) :
    CommRingCat.of ℂ ⟶ X.toLocallyRingedSpace.presheaf.obj (op ⊤) :=
  (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.toSpecComplex.c.app (op ⊤)

/-- Definitional unfolding of `constSectionHom`. -/
theorem constSectionHom_def (X : ComplexAnalyticSpace) :
    X.constSectionHom = (Scheme.ΓSpecIso (.of ℂ)).inv ≫ X.toSpecComplex.c.app (op ⊤) := by rfl

/-- The canonical `ℂ`-algebra map into sections `𝒪_X(U)` for every open `U ⊆ X`. -/
def sectionComplexHom (X : ComplexAnalyticSpace) (U : Opens X.carrier) :
    CommRingCat.of ℂ ⟶ X.presheaf.obj (op U) :=
  X.constSectionHom ≫ X.presheaf.map (homOfLE le_top).op

/-- Definitional unfolding of `sectionComplexHom`. -/
theorem sectionComplexHom_def (X : ComplexAnalyticSpace) (U : Opens X.carrier) :
    X.sectionComplexHom U = X.constSectionHom ≫ X.presheaf.map (homOfLE le_top).op := by rfl

/-- The canonical `ℂ`-algebra map into the stalk `𝒪_{X, x}` for every point `x : X`. -/
def stalkComplexHom (X : ComplexAnalyticSpace) (x : X) :
    CommRingCat.of ℂ ⟶ X.presheaf.stalk x :=
  X.constSectionHom ≫ X.presheaf.germ ⊤ x (Opens.mem_top x)

/-- Definitional unfolding of `stalkComplexHom`. -/
theorem stalkComplexHom_def (X : ComplexAnalyticSpace) (x : X) :
    X.stalkComplexHom x = X.constSectionHom ≫ X.presheaf.germ ⊤ x (Opens.mem_top x) := by rfl

@[simp] theorem sectionComplexHom_germ (X : ComplexAnalyticSpace) (U : Opens X.carrier) (x : X)
    (hx : x ∈ U) (c : ℂ) :
    X.presheaf.germ U x hx (X.sectionComplexHom U c) = X.stalkComplexHom x c :=
  X.presheaf.germ_res_apply (homOfLE le_top) x hx (X.constSectionHom c)

theorem constSectionHom_naturality {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) :
    Y.constSectionHom ≫ f.toLRSHom.c.app (op ⊤) = X.constSectionHom := by
  apply CommRingCat.hom_ext; ext c : 1
  have hf := f.over_spec ▸ LocallyRingedSpace.comp_c_app f.toLRSHom Y.toSpecComplex (op ⊤)
  exact (congrArg (fun φ : (Spec (.of ℂ)).toLocallyRingedSpace.presheaf.obj (op ⊤) ⟶
    X.presheaf.obj (op ⊤) ↦ φ ((Scheme.ΓSpecIso (.of ℂ)).inv c)) hf).symm

theorem sectionComplexHom_naturality {X Y : ComplexAnalyticSpace} (f : X ⟶ Y)
    (V : Opens Y.carrier) : Y.sectionComplexHom V ≫ f.toLRSHom.c.app (op V) =
      X.sectionComplexHom ((Opens.map f.toLRSHom.base).obj V) := by
  dsimp only [sectionComplexHom]
  rw [Category.assoc, f.toLRSHom.c.naturality (homOfLE le_top).op, ← Category.assoc,
    constSectionHom_naturality]; rfl

theorem stalkComplexHom_naturality {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) (x : X) :
    Y.stalkComplexHom (f.toLRSHom.base x) ≫ f.toLRSHom.stalkMap x = X.stalkComplexHom x := by
  dsimp only [stalkComplexHom]
  rw [Category.assoc, LocallyRingedSpace.stalkMap_germ, ← Category.assoc,
    constSectionHom_naturality]; rfl

/-- Canonical ring homomorphism `ℂ →+* κ(x)` into the residue field of `X` at `x`. -/
def complexToResidueField (X : ComplexAnalyticSpace) (x : X) :
    ℂ →+* X.toLocallyRingedSpace.residueField x :=
  (X.stalkComplexHom x ≫ X.toLocallyRingedSpace.residue x).hom

/-- Definitional unfolding of `complexToResidueField`. -/
theorem complexToResidueField_def (X : ComplexAnalyticSpace) (x : X) :
    X.complexToResidueField x = (X.stalkComplexHom x ≫ X.toLocallyRingedSpace.residue x).hom := by
  rfl

private lemma residueFieldMap_residue_apply {X Y : LocallyRingedSpace.{0}} (φ : X ⟶ Y) (x : X)
    (s : Y.presheaf.stalk (φ.base x)) :
    LocallyRingedSpace.residueFieldMap φ x (Y.residue (φ.base x) s) =
      X.residue x (φ.stalkMap x s) :=
  congrArg (fun ψ : Y.presheaf.stalk (φ.base x) ⟶ X.residueField x ↦ ψ s)
    (LocallyRingedSpace.residue_comp_residueFieldMap_eq_stalkMap_comp_residue φ x)

private lemma surjective_residueFieldMap_of_stalkMap {X Y : LocallyRingedSpace.{0}} (φ : X ⟶ Y)
    (x : X) (h : Function.Surjective (φ.stalkMap x).hom) :
    Function.Surjective (LocallyRingedSpace.residueFieldMap φ x).hom := fun r ↦ by
  obtain ⟨s, rfl⟩ := X.residue_surjective x r; obtain ⟨t, rfl⟩ := h s
  exact ⟨Y.residue (φ.base x) t, residueFieldMap_residue_apply φ x t⟩

theorem complexToResidueField_naturality {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) (x : X) :
    (LocallyRingedSpace.residueFieldMap f.toLRSHom x).hom.comp
        (Y.complexToResidueField (f.toLRSHom.base x)) = X.complexToResidueField x := by
  ext c; exact (residueFieldMap_residue_apply f.toLRSHom x _).trans
    (congrArg (X.toLocallyRingedSpace.residue x) (congrArg (· c) (stalkComplexHom_naturality f x)))

private lemma constSectionHom_holomorphic (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] :
    (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (holomorphicToSpecComplex E M).c.app (op ⊤) =
      holomorphicConstSectionHom E M := by
  apply CommRingCat.hom_ext; ext c : 1
  refine (congrArg (fun φ : (Spec (.of ℂ)).toLocallyRingedSpace.presheaf.obj (op ⊤) ⟶
      (holomorphicLocallyRingedSpace E M).presheaf.obj (op ⊤) ↦
      φ ((Scheme.ΓSpecIso (.of ℂ)).inv c)) (holomorphicToSpecComplex_c_app_top (E := E) (M := M))
    ).trans ?_
  change holomorphicConstSectionHom E M (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
    (Scheme.ΓSpecIso (.of ℂ)).hom) c) = _; rw [Iso.inv_hom_id]; rfl

private lemma eval_holomorphic_const_germ (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (p : (holomorphicLocallyRingedSpace E M).carrier)
    (c : ℂ) : smoothSheafCommRing.eval 𝓘(ℂ, E) 𝓘(ℂ) M ℂ p
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (holomorphicToSpecComplex E M).c.app (op ⊤) ≫
        (holomorphicLocallyRingedSpace E M).presheaf.germ ⊤ p (Opens.mem_top p)) c) = c := by
  change smoothSheafCommRing.eval 𝓘(ℂ, E) 𝓘(ℂ) M ℂ p
    ((holomorphicLocallyRingedSpace E M).presheaf.germ ⊤ p (Opens.mem_top p)
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (holomorphicToSpecComplex E M).c.app (op ⊤)) c)) = c
  rw [constSectionHom_holomorphic]
  exact (smoothSheafCommRing.eval_germ (⊤ : Opens M) p (Opens.mem_top p) _).trans
    (holomorphicConstSectionHom_apply c ⟨p, Opens.mem_top p⟩)

private lemma complexToResidueField_surjective_holomorphic (n : ℕ) (D : Opens (Fin n → ℂ))
    (p : (holomorphicLocallyRingedSpace (Fin n → ℂ) D).carrier) :
    Function.Surjective (((holomorphicLocallyRingedSpace (Fin n → ℂ) D).residue p).hom.comp
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (holomorphicToSpecComplex (Fin n → ℂ) D).c.app (op ⊤) ≫
        (holomorphicLocallyRingedSpace (Fin n → ℂ) D).presheaf.germ ⊤ p
          (Opens.mem_top p)).hom)) := fun r ↦ by
  obtain ⟨s, rfl⟩ := (holomorphicLocallyRingedSpace (Fin n → ℂ) D).residue_surjective p r
  refine ⟨smoothSheafCommRing.eval 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) D ℂ p s, symm ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub]; change IsLocalRing.residue _ _ = 0
  rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_holomorphicLocallyRingedSpace_eq_ker_eval,
    RingHom.mem_ker, map_sub, eval_holomorphic_const_germ, sub_self]

private lemma lrs_specComplex_const_comm {X Y : LocallyRingedSpace.{0}} (φ : X ⟶ Y)
    {πX : X ⟶ (Spec (.of ℂ)).toLocallyRingedSpace}
    {πY : Y ⟶ (Spec (.of ℂ)).toLocallyRingedSpace} (hφ : φ ≫ πY = πX) (x : X) (c : ℂ) :
    (φ.stalkMap x) (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ πY.c.app (op ⊤) ≫
        Y.presheaf.germ ⊤ (φ.base x) (Opens.mem_top _)) c) =
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ πX.c.app (op ⊤) ≫
        X.presheaf.germ ⊤ x (Opens.mem_top x)) c := by
  let c₀ := (Scheme.ΓSpecIso (.of ℂ)).inv c
  exact (congrArg (· (πY.c.app (op ⊤) c₀))
    (LocallyRingedSpace.stalkMap_germ φ ⊤ x (Opens.mem_top (φ.base x)))).trans
    (congrArg (fun ψ : (Spec (.of ℂ)).toLocallyRingedSpace.presheaf.obj (op ⊤) ⟶
      X.presheaf.obj (op ⊤) ↦ X.presheaf.germ ⊤ x (Opens.mem_top x) (ψ c₀))
      (hφ ▸ LocallyRingedSpace.comp_c_app φ πY (op ⊤))).symm

theorem bijective_complexToResidueField (X : ComplexAnalyticSpace) (x : X) :
    Function.Bijective (X.complexToResidueField x) := by
  refine ⟨RingHom.injective _, fun r ↦ ?_⟩
  obtain ⟨U, hxU, n, M, e, he⟩ := X.isComplexAnalytic x
  let j := X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding
  let φ : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ⟶ M.ambientSpace := e.hom ≫ M.ambientι
  have hφ : φ ≫ holomorphicToSpecComplex (Fin n → ℂ) M.domain = j ≫ X.toSpecComplex := by
    rw [Category.assoc, ← M.toSpecComplex_def, he]
  let xU : (X.toLocallyRingedSpace.restrict U.isOpenEmbedding).carrier := ⟨x, hxU⟩
  have hsurj_φ : Function.Surjective (φ.stalkMap xU).hom := by
    change Function.Surjective ((e.hom ≫ M.ambientι).stalkMap xU).hom
    rw [LocallyRingedSpace.stalkMap_comp]
    exact (asIso (e.hom.stalkMap xU)).commRingCatIsoToRingEquiv.surjective.comp
      (M.idealSheaf.surjective_subspaceι_stalkMap (e.hom.base xU))
  obtain ⟨c, hc⟩ := ((surjective_residueFieldMap_of_stalkMap φ xU hsurj_φ).comp
    (complexToResidueField_surjective_holomorphic n M.domain (φ.base xU)))
    (LocallyRingedSpace.residueFieldMap j xU r)
  refine ⟨c, (RingHom.injective (LocallyRingedSpace.residueFieldMap j xU).hom) ?_⟩
  exact ((residueFieldMap_residue_apply j xU _).trans <|
    (congrArg ((X.toLocallyRingedSpace.restrict U.isOpenEmbedding).residue xU)
      ((lrs_specComplex_const_comm j rfl xU c).trans
        (lrs_specComplex_const_comm φ hφ xU c).symm)).trans
      (residueFieldMap_residue_apply φ xU _).symm).trans hc

/-- Canonical, chart-independent ring isomorphism `κ(x) ≃+* ℂ` on any complex analytic space. -/
def residueFieldEquivComplex (X : ComplexAnalyticSpace) (x : X) :
    X.toLocallyRingedSpace.residueField x ≃+* ℂ :=
  (RingEquiv.ofBijective (X.complexToResidueField x) (X.bijective_complexToResidueField x)).symm

/-- The inverse of `residueFieldEquivComplex X x` is `complexToResidueField X x`. -/
@[simp] theorem residueFieldEquivComplex_symm_apply (X : ComplexAnalyticSpace) (x : X) (c : ℂ) :
    (X.residueFieldEquivComplex x).symm c = X.complexToResidueField x c := by rfl

@[simp] theorem residueFieldEquivComplex_complexToResidueField (X : ComplexAnalyticSpace) (x : X)
    (c : ℂ) : X.residueFieldEquivComplex x (X.complexToResidueField x c) = c :=
  (RingEquiv.ofBijective (X.complexToResidueField x)
    (X.bijective_complexToResidueField x)).left_inv c

/-- The intrinsic stalk evaluation homomorphism `𝒪_{X, x} →+* ℂ`. -/
def stalkEval (X : ComplexAnalyticSpace) (x : X) : X.presheaf.stalk x →+* ℂ :=
  (X.residueFieldEquivComplex x).toRingHom.comp (X.toLocallyRingedSpace.residue x).hom

/-- Definitional unfolding of `stalkEval`. -/
theorem stalkEval_def (X : ComplexAnalyticSpace) (x : X) :
    X.stalkEval x =
      (X.residueFieldEquivComplex x).toRingHom.comp (X.toLocallyRingedSpace.residue x).hom := by
  rfl

@[simp] theorem stalkEval_stalkComplexHom (X : ComplexAnalyticSpace) (x : X) (c : ℂ) :
    X.stalkEval x (X.stalkComplexHom x c) = c :=
  X.residueFieldEquivComplex_complexToResidueField x c

@[simp] theorem ker_stalkEval (X : ComplexAnalyticSpace) (x : X) :
    RingHom.ker (X.stalkEval x) = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  ext s; rw [RingHom.mem_ker, stalkEval, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, map_eq_zero_iff _ (X.residueFieldEquivComplex x).injective]
  exact IsLocalRing.residue_eq_zero_iff (R := X.presheaf.stalk x) s

@[simp] theorem stalkEval_stalkMap {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) (x : X)
    (s : Y.presheaf.stalk (f.toLRSHom.base x)) :
    X.stalkEval x (f.toLRSHom.stalkMap x s) = Y.stalkEval (f.toLRSHom.base x) s := by
  obtain ⟨c, hc⟩ := (Y.bijective_complexToResidueField (f.toLRSHom.base x)).2
    (Y.toLocallyRingedSpace.residue (f.toLRSHom.base x) s)
  have h1 : X.toLocallyRingedSpace.residue x (f.toLRSHom.stalkMap x s) =
      X.complexToResidueField x c := by
    rw [← residueFieldMap_residue_apply, ← hc]
    exact congrArg (· c) (complexToResidueField_naturality f x)
  simp only [stalkEval, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    h1, ← hc, residueFieldEquivComplex_complexToResidueField]

/-- Intrinsic evaluation `𝒪_X(U) →+* ℂ` of a section `s` over `U` at a point `x ∈ U`. -/
def evalAt (X : ComplexAnalyticSpace) (U : Opens X.carrier) (x : X) (hx : x ∈ U) :
    X.presheaf.obj (op U) →+* ℂ := (X.stalkEval x).comp (X.presheaf.germ U x hx).hom

theorem evalAt_apply (X : ComplexAnalyticSpace) (U : Opens X.carrier) (x : X)
    (hx : x ∈ U) (s : X.presheaf.obj (op U)) :
    X.evalAt U x hx s = X.stalkEval x (X.presheaf.germ U x hx s) := by rfl

@[simp] theorem evalAt_const (X : ComplexAnalyticSpace) (U : Opens X.carrier) (x : X) (hx : x ∈ U)
    (c : ℂ) : X.evalAt U x hx (X.sectionComplexHom U c) = c := by
  change X.stalkEval x (X.presheaf.germ U x hx (X.sectionComplexHom U c)) = c
  rw [sectionComplexHom_germ, stalkEval_stalkComplexHom]

theorem evalAt_c_app {X Y : ComplexAnalyticSpace} (f : X ⟶ Y) (V : Opens Y.carrier) (x : X)
    (hx : f.toLRSHom.base x ∈ V) (s : Y.presheaf.obj (op V)) :
    X.evalAt ((Opens.map f.toLRSHom.base).obj V) x hx (f.toLRSHom.c.app (op V) s) =
      Y.evalAt V (f.toLRSHom.base x) hx s := by
  change X.stalkEval x (X.presheaf.germ ((Opens.map f.toLRSHom.base).obj V) x hx
    (f.toLRSHom.c.app (op V) s)) = _
  rw [← LocallyRingedSpace.stalkMap_germ_apply, stalkEval_stalkMap]; rfl

@[simp] theorem evalAt_res (X : ComplexAnalyticSpace) {U V : Opens X.carrier} (i : V ⟶ U) (x : X)
    (hx : x ∈ V) (s : X.presheaf.obj (op U)) :
    X.evalAt V x hx (X.presheaf.map i.op s) = X.evalAt U x (i.le hx) s := by
  change X.stalkEval x (X.presheaf.germ V x hx (X.presheaf.map i.op s)) = _
  rw [X.presheaf.germ_res_apply]; rfl
end ComplexAlgebraAndEvaluation

section Subspaces
private lemma locallyRingedSpaceMap_eq_id {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {f : M → M} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (h : f = id) :
    ChartedSpace.locallyRingedSpaceMap f hf = 𝟙 (holomorphicLocallyRingedSpace E M) := by
  subst h; exact ChartedSpace.locallyRingedSpace_id 𝓘(ℂ, E) M

private def holomorphicLRSIsoOfInv {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) (g : N → M)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ g)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) :
    holomorphicLocallyRingedSpace E M ≅ holomorphicLocallyRingedSpace F N where
  hom := ChartedSpace.locallyRingedSpaceMap f hf
  inv := ChartedSpace.locallyRingedSpaceMap g hg
  hom_inv_id := (ChartedSpace.locallyRingedSpace_comp 𝓘(ℂ, E) hf hg).symm.trans
    (locallyRingedSpaceMap_eq_id _ (funext hfg))
  inv_hom_id := (ChartedSpace.locallyRingedSpace_comp 𝓘(ℂ, F) hg hf).symm.trans
    (locallyRingedSpaceMap_eq_id _ (funext hgf))

private def holomorphicOpenInclusion {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {U V : Opens M} (hUV : U ≤ V) :
    holomorphicLocallyRingedSpace E U ⟶ holomorphicLocallyRingedSpace E V :=
  ChartedSpace.locallyRingedSpaceMap (fun x : U ↦ (⟨x.1, hUV x.2⟩ : V)) (contMDiff_inclusion hUV)

private lemma holomorphicOpenInclusion_comp_toSpecComplex {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] {U V : Opens M} (hUV : U ≤ V) :
    holomorphicOpenInclusion (E := E) hUV ≫ holomorphicToSpecComplex E V =
      holomorphicToSpecComplex E U := locallyRingedSpaceMap_comp_holomorphicToSpecComplex _ _

private def holomorphicRestrictOpenIso {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {V U : Opens M} (hUV : U ≤ V) :
    (holomorphicLocallyRingedSpace E V).restrict
        ((⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩ :
          Opens V)).isOpenEmbedding ≅ holomorphicLocallyRingedSpace E U :=
  let W : Opens V := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩
  ChartedSpace.restrictLocallyRingedSpaceIso (IM := 𝓘(ℂ, E)) W ≪≫
    holomorphicLRSIsoOfInv (fun x : W ↦ (⟨x.1.1, x.2⟩ : U))
      (fun y : U ↦ (⟨⟨y.1, hUV y.2⟩, y.2⟩ : W))
      ((ContMDiff.subtypeVal_comp_iff U _).mp ((contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞)
        (U := V)).comp (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞) (U := W))))
      ((ContMDiff.subtypeVal_comp_iff W _).mp ((ContMDiff.subtypeVal_comp_iff V _).mp
        (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞) (U := U)))) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma holomorphicRestrictOpenIso_hom_comp {E M : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] {V U : Opens M} (hUV : U ≤ V) :
    (holomorphicRestrictOpenIso (E := E) hUV).hom ≫ holomorphicOpenInclusion (E := E) hUV =
      (holomorphicLocallyRingedSpace E V).ofRestrict
        ((⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩ :
          Opens V)).isOpenEmbedding := by
  let W : Opens V := ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩
  have hfac : (ChartedSpace.restrictLocallyRingedSpaceIso (IM := 𝓘(ℂ, E)) W).inv ≫
      (holomorphicLocallyRingedSpace E V).ofRestrict W.isOpenEmbedding =
      ChartedSpace.locallyRingedSpaceMap Subtype.val
        (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞) (U := W)) := by
    rw [ChartedSpace.restrictLocallyRingedSpaceIso_inv]
    exact LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hinv : (holomorphicRestrictOpenIso (E := E) hUV).inv ≫
      (holomorphicLocallyRingedSpace E V).ofRestrict W.isOpenEmbedding =
      holomorphicOpenInclusion (E := E) hUV := by
    rw [holomorphicRestrictOpenIso, Iso.trans_inv, Category.assoc, hfac, holomorphicLRSIsoOfInv]
    exact (ChartedSpace.locallyRingedSpace_comp 𝓘(ℂ, E) _ _).symm
  rw [← hinv, Iso.hom_inv_id_assoc]

private abbrev localModelRestrictDomain {n : ℕ} (M : LocalModelSpace n) (D' : Opens (Fin n → ℂ))
    (hD' : D' ≤ M.domain) : LocalModelSpace n :=
  ⟨D', M.numEqs, fun i ↦ (holomorphicOpenInclusion hD').c.app (op ⊤) (M.equations i)⟩

private abbrev localModelRestrictW {n : ℕ} (M : LocalModelSpace n) (D' : Opens (Fin n → ℂ)) :
    Opens M.toLocallyRingedSpace.carrier :=
  (Opens.map M.ambientι.base).obj
    ⟨Subtype.val ⁻¹' (D' : Set (Fin n → ℂ)), D'.isOpen.preimage continuous_subtype_val⟩

private instance instMonoLocalModelAmbientι {n : ℕ} (M : LocalModelSpace n) :
    Mono M.ambientι := by rw [M.ambientι_def]; infer_instance

private lemma lrs_of_idealSheaf_annihilates_stalk {X Y : LocallyRingedSpace.{0}}
    (I : LocallyRingedSpace.IdealSheaf X) (φ : Y ⟶ X)
    (h : ∀ y : Y, I.stalkIdeal (φ.base y) ≤ RingHom.ker (φ.stalkMap y).hom) :
    ∀ U : Opens X.carrier, I.ideal U ≤ RingHom.ker (φ.c.app (op U)).hom := fun U g hg ↦
  RingHom.mem_ker.mpr <| TopCat.Presheaf.section_ext Y.toSheafedSpace.sheaf _ _ 0 fun y hy ↦
    (LocallyRingedSpace.stalkMap_germ_apply φ U y hy g).symm.trans <|
      (RingHom.mem_ker.mp (h y (I.germ_mem_stalkIdeal hy hg))).trans (map_zero _).symm

private lemma localModel_stalkMap_equations_zero {n : ℕ} (M : LocalModelSpace n)
    (z : M.toLocallyRingedSpace) (i : Fin M.numEqs) :
    M.ambientι.stalkMap z (M.ambientSpace.presheaf.germ ⊤ (M.ambientι.base z)
      (Opens.mem_top _) (M.equations i)) = 0 := by
  refine RingHom.mem_ker.mp ((M.idealSheaf.ker_subspaceι_stalkMap z).symm ▸ ?_)
  change _ ∈ (LocallyRingedSpace.IdealSheaf.ofSections M.equations).stalkIdeal z.1
  rw [LocallyRingedSpace.IdealSheaf.stalkIdeal_ofSections]
  exact Ideal.subset_span ⟨i, rfl⟩

private lemma localModel_existsUnique_of_equations {n : ℕ} (M : LocalModelSpace n)
    {T : LocallyRingedSpace.{0}} (ψ : T ⟶ M.ambientSpace)
    (hψ : ∀ (t : T) (i : Fin M.numEqs),
      ψ.stalkMap t (M.ambientSpace.presheaf.germ ⊤ (ψ.base t) (Opens.mem_top _)
        (M.equations i)) = 0) :
    ∃! φ : T ⟶ M.toLocallyRingedSpace, φ ≫ M.ambientι = ψ :=
  M.idealSheaf.existsUnique_comp_subspaceι ψ <| lrs_of_idealSheaf_annihilates_stalk _ ψ fun t ↦ by
    change (LocallyRingedSpace.IdealSheaf.ofSections M.equations).stalkIdeal _ ≤ _
    rw [LocallyRingedSpace.IdealSheaf.stalkIdeal_ofSections, Ideal.span_le, Set.range_subset_iff]
    intro i; exact RingHom.mem_ker.mpr (hψ t i)

private def localModelRestrictIso {n : ℕ} (M : LocalModelSpace n) (D' : Opens (Fin n → ℂ))
    (hD' : D' ≤ M.domain) :
    { e : M.toLocallyRingedSpace.restrict (localModelRestrictW M D').isOpenEmbedding ≅
        (localModelRestrictDomain M D' hD').toLocallyRingedSpace //
      e.hom ≫ (localModelRestrictDomain M D' hD').ambientι ≫ holomorphicOpenInclusion hD' =
        M.toLocallyRingedSpace.ofRestrict (localModelRestrictW M D').isOpenEmbedding ≫
          M.ambientι } := by
  let W_dom : Opens M.domain :=
    ⟨Subtype.val ⁻¹' (D' : Set (Fin n → ℂ)), D'.isOpen.preimage continuous_subtype_val⟩
  let W := localModelRestrictW M D'
  let M' := localModelRestrictDomain M D' hD'
  let jD' : M'.ambientSpace ⟶ M.ambientSpace := holomorphicOpenInclusion hD'
  have hEx1 := localModel_existsUnique_of_equations M (M'.ambientι ≫ jD') fun z i ↦
    (lrs_stalkMap_comp_apply M'.ambientι jD' z _).trans <|
      (congrArg (M'.ambientι.stalkMap z) (LocallyRingedSpace.stalkMap_germ_apply jD' ⊤
        (M'.ambientι.base z) (Opens.mem_top _) (M.equations i))).trans
        (localModel_stalkMap_equations_zero M' z i)
  let homL := hEx1.choose
  have hhomL : homL ≫ M.ambientι = M'.ambientι ≫ jD' := hEx1.choose_spec.1
  have hhomL_rng : Set.range homL.base ⊆
      Set.range (M.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding).base := by
    rintro _ ⟨z, rfl⟩
    have hz : (M.ambientι.base (homL.base z)).1 = (M'.ambientι.base z).1 := congrArg Subtype.val
      (congrArg (fun φ : M'.toLocallyRingedSpace ⟶ M.ambientSpace ↦ φ.base z) hhomL)
    exact ⟨⟨homL.base z, by
      change (M.ambientι.base (homL.base z)).1 ∈ D'; rw [hz]; exact (M'.ambientι.base z).2⟩, rfl⟩
  let hom := LocallyRingedSpace.IsOpenImmersion.lift
    (M.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding) homL hhomL_rng
  have hhom_fac : hom ≫ M.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding = homL :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hhomL_rng
  let rIso := holomorphicRestrictOpenIso (E := (Fin n → ℂ)) hD'
  have hψ_rng : Set.range (M.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding ≫ M.ambientι).base ⊆
      Set.range (M.ambientSpace.ofRestrict W_dom.isOpenEmbedding).base :=
    fun _ ⟨z, hz⟩ ↦ hz ▸ ⟨⟨M.ambientι.base z.1, z.2⟩, rfl⟩
  let ψ_amb : M.toLocallyRingedSpace.restrict W.isOpenEmbedding ⟶ M'.ambientSpace :=
    LocallyRingedSpace.IsOpenImmersion.lift (M.ambientSpace.ofRestrict W_dom.isOpenEmbedding)
      (M.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding ≫ M.ambientι) hψ_rng ≫ rIso.hom
  have hj : rIso.hom ≫ jD' = M.ambientSpace.ofRestrict W_dom.isOpenEmbedding :=
    holomorphicRestrictOpenIso_hom_comp (E := (Fin n → ℂ)) hD'
  have hψ_amb : ψ_amb ≫ jD' = M.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding ≫ M.ambientι := by
    rw [Category.assoc, hj, LocallyRingedSpace.IsOpenImmersion.lift_fac]
  have hEx2 := localModel_existsUnique_of_equations M' ψ_amb fun z i ↦
    (congrArg (ψ_amb.stalkMap z) (LocallyRingedSpace.stalkMap_germ_apply jD' ⊤ (ψ_amb.base z)
      (Opens.mem_top _) (M.equations i)).symm).trans <|
      (lrs_stalkMap_comp_congr_germ hψ_amb z (Opens.mem_top _) (M.equations i)).trans <|
        (lrs_stalkMap_comp_apply _ _ z _).trans <|
          (congrArg _ (localModel_stalkMap_equations_zero M _ i)).trans (map_zero _)
  let inv := hEx2.choose
  have hinv : inv ≫ M'.ambientι = ψ_amb := hEx2.choose_spec.1
  have hmonoj : Mono jD' := by
    have hj' : jD' = rIso.inv ≫ M.ambientSpace.ofRestrict W_dom.isOpenEmbedding := by
      rw [← hj, Iso.inv_hom_id_assoc]
    rw [hj']; infer_instance
  refine ⟨⟨inv, hom, ?_, ?_⟩, by rw [← Category.assoc, hinv, hψ_amb]⟩
  · rw [← cancel_mono (M.toLocallyRingedSpace.ofRestrict W.isOpenEmbedding), Category.assoc,
      hhom_fac, Category.id_comp, ← cancel_mono M.ambientι, Category.assoc, hhomL,
      ← Category.assoc, hinv, hψ_amb]
  · rw [← cancel_mono M'.ambientι, Category.assoc, hinv, ← cancel_mono jD', Category.assoc,
      hψ_amb, ← Category.assoc, hhom_fac, Category.assoc, hhomL, Category.id_comp]

private lemma exists_ambient_lifts (X : ComplexAnalyticSpace) (U : Opens X.carrier)
    (x : X) (hxU : x ∈ U) {k : ℕ} (g : Fin k → X.presheaf.obj (op U)) :
    ∃ (U' : Opens X.carrier) (_ : x ∈ U') (hU'U : U' ≤ U) (n : ℕ) (M' : LocalModelSpace n)
      (e' : X.toLocallyRingedSpace.restrict U'.isOpenEmbedding ≅ M'.toLocallyRingedSpace)
      (G : Fin k → M'.ambientSpace.presheaf.obj (op ⊤)),
      e'.hom ≫ M'.toSpecComplex =
        X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding ≫ X.toSpecComplex ∧
      ∀ (y : (X.toLocallyRingedSpace.restrict U'.isOpenEmbedding).carrier) (j : Fin k),
        ((e'.hom ≫ M'.ambientι).stalkMap y)
          (M'.ambientSpace.presheaf.germ ⊤ _ (Opens.mem_top _) (G j)) =
          (X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding).stalkMap y
            (X.presheaf.germ U y.1 (hU'U y.2) (g j)) := by
  obtain ⟨V, hxV, n, M, e, he⟩ := X.isComplexAnalytic x
  let jV := X.toLocallyRingedSpace.ofRestrict V.isOpenEmbedding
  let xV : (X.toLocallyRingedSpace.restrict V.isOpenEmbedding).carrier := ⟨x, hxV⟩
  let W₀ : Opens X.carrier := U ⊓ V
  let W₀V : Opens (X.toLocallyRingedSpace.restrict V.isOpenEmbedding).carrier :=
    (Opens.map jV.base).obj W₀
  let W₀M : Opens M.toLocallyRingedSpace.carrier := (Opens.map e.inv.base).obj W₀V
  let m₀ : M.toLocallyRingedSpace.carrier := e.hom.base xV
  have hm₀W : m₀ ∈ W₀M := by
    change e.inv.base (e.hom.base xV) ∈ W₀V
    rw [lrs_iso_hom_inv_base_apply e xV]; exact ⟨hxU, hxV⟩
  obtain ⟨D₀_set, hD₀_open, hD₀_eq⟩ := isOpen_induced_iff.mp W₀M.isOpen
  let s (j : Fin k) : M.toLocallyRingedSpace.presheaf.obj (op W₀M) :=
    e.inv.c.app (op W₀V) (jV.c.app (op W₀)
      (X.presheaf.map (homOfLE (inf_le_left : W₀ ≤ U)).op (g j)))
  choose A hm₀A F hF using fun j : Fin k ↦ (s j).2 ⟨m₀, hm₀W⟩
  let A_set : Set M.domain := D₀_set ∩ ⋂ j : Fin k, (A j : Set M.ambientSpace.carrier)
  have hA_open : IsOpen A_set := hD₀_open.inter (isOpen_iInter_of_finite fun j ↦ (A j).isOpen)
  have hm₀_all : m₀.1 ∈ A_set :=
    ⟨by rw [← Set.mem_preimage, hD₀_eq]; exact hm₀W, Set.mem_iInter.mpr hm₀A⟩
  let D' : Opens (Fin n → ℂ) :=
    ⟨Subtype.val '' A_set, M.domain.isOpen.isOpenMap_subtype_val A_set hA_open⟩
  have hD' : D' ≤ M.domain := Subtype.coe_image_subset _ _
  let M₁ := localModelRestrictDomain M D' hD'
  let jD' : M₁.ambientSpace ⟶ M.ambientSpace := holomorphicOpenInclusion hD'
  have hjD'_all (u : D') : (⟨u.1, hD' u.2⟩ : M.domain) ∈ A_set := by
    obtain ⟨a, ha, hau⟩ := u.2; rwa [show (⟨u.1, hD' u.2⟩ : M.domain) = a from Subtype.ext hau.symm]
  have hjD'_mem (u : D') (j : Fin k) : jD'.base u ∈ A j := Set.mem_iInter.mp (hjD'_all u).2 j
  let G (j : Fin k) : M₁.ambientSpace.presheaf.obj (op ⊤) :=
    M₁.ambientSpace.presheaf.map (homOfLE (fun u _ ↦ hjD'_mem u j :
      (⊤ : Opens M₁.ambientSpace.carrier) ≤ (Opens.map jD'.base).obj (A j))).op
      (jD'.c.app (op (A j)) (F j))
  let W_on_M := localModelRestrictW M D'
  let W_on_V : Opens (X.toLocallyRingedSpace.restrict V.isOpenEmbedding).carrier :=
    (Opens.map e.hom.base).obj W_on_M
  let U' : Opens X.carrier :=
    ⟨Subtype.val '' (W_on_V : Set (X.toLocallyRingedSpace.restrict V.isOpenEmbedding).carrier),
      V.isOpen.isOpenMap_subtype_val _ W_on_V.isOpen⟩
  have hU'V : U' ≤ V := Subtype.coe_image_subset _ _
  have hw_in_W₀M {w : M.toLocallyRingedSpace.carrier} (hw : w ∈ W_on_M) : w ∈ W₀M := by
    have hmem : w ∈ Subtype.val ⁻¹' D₀_set :=
      ((Set.preimage_image_eq A_set Subtype.val_injective) ▸ hw : w.1 ∈ A_set).1
    rwa [hD₀_eq] at hmem
  have hU'U : U' ≤ U := by
    rintro _ ⟨z, hz, rfl⟩
    let zV : (X.toLocallyRingedSpace.restrict V.isOpenEmbedding).carrier := z
    have hzW₀ : e.inv.base (e.hom.base zV) ∈ W₀V := hw_in_W₀M hz
    rw [lrs_iso_hom_inv_base_apply e zV] at hzW₀; exact hzW₀.1
  have h_pre_eq : (((Opens.map jV.base).obj U' :
      Opens (X.toLocallyRingedSpace.restrict V.isOpenEmbedding).carrier) : Set _) =
      e.hom.base ⁻¹' (W_on_M : Set M.toLocallyRingedSpace.carrier) :=
    Set.preimage_image_eq _ Subtype.val_injective
  let iso2 := (lrsRestrictNestedIso (X := X.toLocallyRingedSpace) hU'V).symm
  let iso3 := lrsRestrictIso e h_pre_eq
  let iso4 := localModelRestrictIso M D' hD'
  let e' := iso2 ≪≫ iso3 ≪≫ iso4.1
  let αV := iso2.hom ≫ (X.toLocallyRingedSpace.restrict V.isOpenEmbedding).ofRestrict _
  have hαV_jV : αV ≫ jV = X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding := by
    dsimp only [αV, iso2]; rw [Iso.symm_hom, Category.assoc, lrsRestrictNestedIso_inv_ofRestrict]
  have hcomm : (e'.hom ≫ M₁.ambientι) ≫ jD' = αV ≫ (e.hom ≫ M.ambientι) := by
    simp only [e', αV, Iso.trans_hom, Category.assoc]
    rw [iso4.2, ← Category.assoc iso3.hom, lrsRestrictIso_hom_ofRestrict, Category.assoc]
  have he' : e'.hom ≫ M₁.toSpecComplex =
      X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding ≫ X.toSpecComplex := by
    change (e'.hom ≫ M₁.ambientι) ≫ holomorphicToSpecComplex (Fin n → ℂ) D' = _
    rw [← holomorphicOpenInclusion_comp_toSpecComplex hD', ← Category.assoc, hcomm,
      Category.assoc αV, Category.assoc e.hom, ← M.toSpecComplex_def, he, ← Category.assoc, hαV_jV]
  refine ⟨U', ⟨xV, ⟨m₀.1, hm₀_all, rfl⟩, rfl⟩, hU'U, n, M₁, e', G, he', fun y j ↦ ?_⟩
  let yV := αV.base y
  let w := e.hom.base yV
  have hyV_eq : jV.base yV = y.1 :=
    congrArg (fun φ : _ ⟶ X.toLocallyRingedSpace ↦ φ.base y) hαV_jV
  have hyV_U : jV.base yV ∈ U := hyV_eq.symm ▸ hU'U y.2
  have hyV_W₀ : jV.base yV ∈ W₀ := ⟨hyV_U, hyV_eq.symm ▸ hU'V y.2⟩
  have hw_inv : e.inv.base w ∈ W₀V := by
    dsimp only [w]; rw [lrs_iso_hom_inv_base_apply e yV]; exact hyV_W₀
  have hwA : M.ambientι.base w ∈ A j :=
    (congrArg (fun φ : _ ⟶ M.ambientSpace ↦ φ.base y) hcomm) ▸
      hjD'_mem ((e'.hom ≫ M₁.ambientι).base y) j
  have hG_germ : M₁.ambientSpace.presheaf.germ ⊤ ((e'.hom ≫ M₁.ambientι).base y) (Opens.mem_top _)
      (G j) = jD'.stalkMap ((e'.hom ≫ M₁.ambientι).base y)
        (M.ambientSpace.presheaf.germ (A j) (jD'.base ((e'.hom ≫ M₁.ambientι).base y))
          (hjD'_mem _ j) (F j)) := by
    dsimp only [G]
    rw [M₁.ambientSpace.presheaf.germ_res_apply, LocallyRingedSpace.stalkMap_germ_apply]
  rw [hG_germ, lrs_stalkMap_comp_congr_germ hcomm y hwA (F j)]
  have hs_eq : M.ambientι.stalkMap w (M.ambientSpace.presheaf.germ (A j) (M.ambientι.base w) hwA
      (F j)) = M.toLocallyRingedSpace.presheaf.germ W₀M w hw_inv (s j) :=
    (M.idealSheaf.subspaceStalkEquiv w).injective <|
      (M.idealSheaf.subspaceStalkEquiv_subspaceι_stalkMap w _).trans <|
        (hF j ⟨w, hw_inv⟩ hwA).symm.trans
          (M.idealSheaf.subspaceStalkEquiv_germ w W₀M hw_inv (s j)).symm
  have he_s : e.hom.stalkMap yV (M.toLocallyRingedSpace.presheaf.germ W₀M w hw_inv (s j)) =
      jV.stalkMap yV (X.presheaf.germ U (jV.base yV) hyV_U (g j)) := by
    dsimp only [s]
    refine (congrArg (e.hom.stalkMap yV)
      (LocallyRingedSpace.stalkMap_germ_apply e.inv W₀V w hw_inv _).symm).trans ?_
    rw [LocallyRingedSpace.stalkMap_inv_hom_apply]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).trans <|
      (LocallyRingedSpace.stalkMap_germ_apply jV W₀ yV hyV_W₀ _).symm.trans <|
        congrArg (jV.stalkMap yV)
          (X.presheaf.germ_res_apply (homOfLE (inf_le_left : W₀ ≤ U)) _ hyV_W₀ (g j))
  exact (lrs_stalkMap_comp_apply αV (e.hom ≫ M.ambientι) y _).trans <|
    (congrArg (αV.stalkMap y) <| (lrs_stalkMap_comp_apply e.hom M.ambientι yV _).trans
      ((congrArg _ hs_eq).trans he_s)).trans
      (lrs_stalkMap_comp_congr_germ hαV_jV y (hU'U y.2) (g j))

/-- Open analytic subspace `X|_U` for any open subset `U ⊆ X`. -/
def restrictOpen (X : ComplexAnalyticSpace) (U : Opens X.carrier) : ComplexAnalyticSpace where
  toLocallyRingedSpace := X.toLocallyRingedSpace.restrict U.isOpenEmbedding
  toSpecComplex := X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding ≫ X.toSpecComplex
  isComplexAnalytic x := by
    obtain ⟨W, hxW, hWU, n, M, e, -, he, -⟩ := exists_ambient_lifts X U x.1 x.2 Fin.elim0
    refine ⟨(Opens.map (X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding).base).obj W, hxW,
      n, M, lrsRestrictNestedIso hWU ≪≫ e, ?_⟩
    rw [Iso.trans_hom, Category.assoc, he, ← Category.assoc,
      lrsRestrictNestedIso_hom_ofRestrict, Category.assoc]

/-- The canonical open immersion `X|_U ⟶ X` in `ComplexAnalyticSpace`. -/
def ofRestrictOpen (X : ComplexAnalyticSpace) (U : Opens X.carrier) : X.restrictOpen U ⟶ X :=
  ⟨X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding, rfl⟩

/-- Underlying locally ringed space of `X.restrictOpen U`. -/
theorem restrictOpen_toLocallyRingedSpace (X : ComplexAnalyticSpace) (U : Opens X.carrier) :
    (X.restrictOpen U).toLocallyRingedSpace =
      X.toLocallyRingedSpace.restrict U.isOpenEmbedding := by rfl

/-- Structure morphism to `Spec ℂ` of `X.restrictOpen U`. -/
theorem restrictOpen_toSpecComplex (X : ComplexAnalyticSpace) (U : Opens X.carrier) :
    (X.restrictOpen U).toSpecComplex = (X.ofRestrictOpen U).toLRSHom ≫ X.toSpecComplex := by rfl

/-- Canonical isomorphism identifying `(X.restrictOpen U).toLocallyRingedSpace` with
`X.toLocallyRingedSpace.restrict U.isOpenEmbedding`. -/
def restrictOpenLrsIso (X : ComplexAnalyticSpace) (U : Opens X.carrier) :
    (X.restrictOpen U).toLocallyRingedSpace ≅
      X.toLocallyRingedSpace.restrict U.isOpenEmbedding :=
  Iso.refl _

/-- Compatibility of `restrictOpenLrsIso` with `X.ofRestrictOpen U`. -/
@[simp] theorem restrictOpenLrsIso_hom_ofRestrict (X : ComplexAnalyticSpace)
    (U : Opens X.carrier) :
    (X.restrictOpenLrsIso U).hom ≫ X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding =
      (X.ofRestrictOpen U).toLRSHom :=
  Category.id_comp _

/-- The underlying locally ringed space morphism of `X.ofRestrictOpen U` is an open immersion. -/
instance instIsOpenImmersionOfRestrictOpen (X : ComplexAnalyticSpace) (U : Opens X.carrier) :
    LocallyRingedSpace.IsOpenImmersion (X.ofRestrictOpen U).toLRSHom :=
  inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
    (X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding))

theorem existsUnique_lift_ofRestrictOpen (X : ComplexAnalyticSpace) (U : Opens X.carrier)
    {T : ComplexAnalyticSpace} (g : T ⟶ X)
    (hg : Set.range g.toLRSHom.base ⊆ (U : Set X)) :
    ∃! g' : T ⟶ X.restrictOpen U, g' ≫ X.ofRestrictOpen U = g := by
  have hg' : Set.range g.toLRSHom.base ⊆
      Set.range (X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding).base :=
    fun _ ⟨t, ht⟩ ↦ ht ▸ ⟨⟨g.toLRSHom.base t, hg ⟨t, rfl⟩⟩, rfl⟩
  let l := LocallyRingedSpace.IsOpenImmersion.lift
    (X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding) g.toLRSHom hg'
  have hl : l ≫ X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding = g.toLRSHom :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  have hspec : l ≫ (X.restrictOpen U).toSpecComplex = T.toSpecComplex := by
    change l ≫ X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding ≫ X.toSpecComplex = _
    rw [← Category.assoc, hl, g.over_spec]
  exact ⟨⟨l, hspec⟩, Hom.ext hl, fun g'' hg'' ↦ Hom.ext <|
    (cancel_mono (X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding)).mp
      ((congrArg Hom.toLRSHom hg'').trans hl.symm)⟩

/-- Closed analytic subspace `(Supp(𝒪_X / I), 𝒪_X / I)` of `X` cut out by any locally finitely
generated ideal sheaf `I`. -/
def closedSubspace (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) : ComplexAnalyticSpace where
  toLocallyRingedSpace := I.subspace
  toSpecComplex := I.subspaceι ≫ X.toSpecComplex
  isComplexAnalytic z := by
    obtain ⟨U₁, hz₁, k, g₀, hg₀⟩ := hI z.1
    obtain ⟨U', hzU', hU'U₁, n, M₁, e', G, he', hG⟩ := exists_ambient_lifts X U₁ z.1 hz₁ g₀
    let M'' : LocalModelSpace n :=
      { domain := M₁.domain, numEqs := M₁.numEqs + k, equations := Fin.addCases M₁.equations G }
    let W_sub : Opens I.subspace.carrier := (Opens.map I.subspaceι.base).obj U'
    let ofR := I.subspace.ofRestrict W_sub.isOpenEmbedding
    have hrng₁ : Set.range (ofR ≫ I.subspaceι).base ⊆
        Set.range (X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding).base :=
      fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨⟨w.1.1, w.2⟩, rfl⟩
    let ιZW := LocallyRingedSpace.IsOpenImmersion.lift
      (X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding) (ofR ≫ I.subspaceι) hrng₁
    have hιZW : ιZW ≫ X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding = ofR ≫ I.subspaceι :=
      LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hrng₁
    let α : I.subspace.restrict W_sub.isOpenEmbedding ⟶ M''.ambientSpace :=
      ιZW ≫ e'.hom ≫ M₁.ambientι
    obtain ⟨hom, hhom, -⟩ := localModel_existsUnique_of_equations M'' α fun w r ↦ by
      let p := (e'.hom ≫ M₁.ambientι).base (ιZW.base w)
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · change α.stalkMap w (M₁.ambientSpace.presheaf.germ ⊤ p (Opens.mem_top p)
          (Fin.addCases (motive := fun _ ↦ M₁.ambientSpace.presheaf.obj (op ⊤))
            M₁.equations G (Fin.castAdd k i))) = 0
        rw [Fin.addCases_left]
        refine (lrs_stalkMap_comp_apply ιZW (e'.hom ≫ M₁.ambientι) w _).trans ?_
        have h0 : (e'.hom ≫ M₁.ambientι).stalkMap (ιZW.base w)
            (M₁.ambientSpace.presheaf.germ ⊤ p (Opens.mem_top p) (M₁.equations i)) = 0 :=
          (lrs_stalkMap_comp_apply e'.hom M₁.ambientι (ιZW.base w) _).trans
            ((congrArg _ (localModel_stalkMap_equations_zero M₁ _ i)).trans (map_zero _))
        rw [h0, map_zero]
      · change α.stalkMap w (M₁.ambientSpace.presheaf.germ ⊤ p (Opens.mem_top p)
          (Fin.addCases (motive := fun _ ↦ M₁.ambientSpace.presheaf.obj (op ⊤))
            M₁.equations G (Fin.natAdd M₁.numEqs j))) = 0
        rw [Fin.addCases_right]
        refine (lrs_stalkMap_comp_apply ιZW (e'.hom ≫ M₁.ambientι) w _).trans ?_
        rw [hG (ιZW.base w) j]
        have hwU₁ : I.subspaceι.base (ofR.base w) ∈ U₁ := hU'U₁ (show _ ∈ U' from w.2)
        have hzero : I.subspaceι.stalkMap (ofR.base w)
            (X.presheaf.germ U₁ _ hwU₁ (g₀ j)) = 0 :=
          RingHom.mem_ker.mp ((I.ker_subspaceι_stalkMap (ofR.base w)).symm ▸
            (hg₀ _ hwU₁ ▸ Ideal.subset_span ⟨j, rfl⟩))
        exact (lrs_stalkMap_comp_congr_germ hιZW w hwU₁ (g₀ j)).trans
          ((lrs_stalkMap_comp_apply ofR I.subspaceι w _).trans
            ((congrArg (ofR.stalkMap w) hzero).trans (map_zero _)))
    obtain ⟨ιM, hιM, -⟩ := localModel_existsUnique_of_equations M₁ M''.ambientι fun q i ↦ by
      rw [show M₁.equations i = M''.equations (Fin.castAdd k i) from
        (Fin.addCases_left (motive := fun _ ↦ M₁.ambientSpace.presheaf.obj (op ⊤))
          (left := M₁.equations) (right := G) i).symm]
      exact localModel_stalkMap_equations_zero M'' q (Fin.castAdd k i)
    let β : M''.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace :=
      ιM ≫ e'.inv ≫ X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding
    obtain ⟨invI, hinvI, -⟩ := I.existsUnique_comp_subspaceι β <|
      lrs_of_idealSheaf_annihilates_stalk I β fun q ↦ by
        let y := e'.inv.base (ιM.base q)
        rw [hg₀ (β.base q) (hU'U₁ y.2), Ideal.span_le, Set.range_subset_iff]
        intro j; rw [SetLike.mem_coe, RingHom.mem_ker]
        have hβ_st : β.stalkMap q (X.presheaf.germ U₁ (β.base q) (hU'U₁ y.2) (g₀ j)) =
            ιM.stalkMap q (e'.inv.stalkMap (ιM.base q)
              ((X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding).stalkMap y
                (X.presheaf.germ U₁ y.1 (hU'U₁ y.2) (g₀ j)))) :=
          (lrs_stalkMap_comp_apply ιM _ q _).trans
            (congrArg (ιM.stalkMap q) (lrs_stalkMap_comp_apply e'.inv _ (ιM.base q) _))
        rw [hβ_st, ← hG y j,
          lrs_stalkMap_comp_congr_germ (Iso.inv_hom_id_assoc e' M₁.ambientι) (ιM.base q)
            (Opens.mem_top _) (G j),
          lrs_stalkMap_comp_congr_germ hιM q (Opens.mem_top _) (G j),
          show G j = M''.equations (Fin.natAdd M₁.numEqs j) from
            (Fin.addCases_right (motive := fun _ ↦ M₁.ambientSpace.presheaf.obj (op ⊤))
              (left := M₁.equations) (right := G) j).symm]
        exact localModel_stalkMap_equations_zero M'' q (Fin.natAdd M₁.numEqs j)
    have hrng₂ : Set.range invI.base ⊆ Set.range ofR.base := by
      rintro _ ⟨q, rfl⟩
      have hq : I.subspaceι.base (invI.base q) = β.base q :=
        congrArg (fun φ : _ ⟶ X.toLocallyRingedSpace ↦ φ.base q) hinvI
      refine ⟨⟨invI.base q, ?_⟩, rfl⟩
      change I.subspaceι.base (invI.base q) ∈ U'; rw [hq]; exact (e'.inv.base (ιM.base q)).2
    let inv := LocallyRingedSpace.IsOpenImmersion.lift ofR invI hrng₂
    have hinv : inv ≫ ofR = invI := LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ hrng₂
    have hhom_ιM : hom ≫ ιM = ιZW ≫ e'.hom := by
      rw [← cancel_mono M₁.ambientι, Category.assoc, hιM, hhom, Category.assoc]
    have hinv_ιZW : inv ≫ ιZW = ιM ≫ e'.inv := by
      rw [← cancel_mono (X.toLocallyRingedSpace.ofRestrict U'.isOpenEmbedding), Category.assoc,
        hιZW, ← Category.assoc, hinv, hinvI]; rfl
    refine ⟨W_sub, hzU', n, M'', ⟨hom, inv, ?_, ?_⟩, ?_⟩
    · rw [← cancel_mono ofR, ← cancel_mono I.subspaceι, Category.assoc, Category.assoc,
        ← Category.assoc inv ofR, hinv, hinvI, Category.id_comp]
      dsimp only [β]
      rw [← Category.assoc hom ιM, hhom_ιM, Category.assoc, Iso.hom_inv_id_assoc, hιZW]
    · rw [← cancel_mono M''.ambientι, Category.assoc, hhom, Category.id_comp]
      dsimp only [α]
      rw [← Category.assoc inv ιZW, hinv_ιZW, Category.assoc, Iso.inv_hom_id_assoc, hιM]
    · change hom ≫ M''.ambientι ≫ holomorphicToSpecComplex (Fin n → ℂ) M₁.domain =
        ofR ≫ I.subspaceι ≫ X.toSpecComplex
      rw [← Category.assoc, hhom]
      dsimp only [α]
      rw [Category.assoc, Category.assoc, ← M₁.toSpecComplex_def, he', ← Category.assoc, hιZW,
        Category.assoc]

/-- Canonical closed immersion `Z_I ⟶ X` in `ComplexAnalyticSpace`. -/
def closedSubspaceι (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) : X.closedSubspace I hI ⟶ X :=
  ⟨I.subspaceι, rfl⟩

/-- Underlying locally ringed space of `X.closedSubspace I hI`. -/
theorem closedSubspace_toLocallyRingedSpace (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) :
    (X.closedSubspace I hI).toLocallyRingedSpace = I.subspace := by rfl

/-- Structure morphism to `Spec ℂ` of `X.closedSubspace I hI`. -/
theorem closedSubspace_toSpecComplex (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) :
    (X.closedSubspace I hI).toSpecComplex =
      (X.closedSubspaceι I hI).toLRSHom ≫ X.toSpecComplex := by
  rfl

/-- Canonical isomorphism identifying `(X.closedSubspace I hI).toLocallyRingedSpace` with
`I.subspace`. -/
def closedSubspaceLrsIso (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) :
    (X.closedSubspace I hI).toLocallyRingedSpace ≅ I.subspace :=
  Iso.refl _

/-- Compatibility of `closedSubspaceLrsIso` with `X.closedSubspaceι I hI`. -/
@[simp] theorem closedSubspaceLrsIso_hom_subspaceι (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) :
    (X.closedSubspaceLrsIso I hI).hom ≫ I.subspaceι = (X.closedSubspaceι I hI).toLRSHom :=
  Category.id_comp _

theorem isClosedEmbedding_closedSubspaceι_base (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) :
    Topology.IsClosedEmbedding (X.closedSubspaceι I hI).toLRSHom.base :=
  I.isClosedEmbedding_subspaceι_base

instance instMonoClosedSubspaceι (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) :
    Mono (X.closedSubspaceι I hI) where
  right_cancellation _ _ h := Hom.ext <| (cancel_mono I.subspaceι).mp (congrArg Hom.toLRSHom h)

theorem existsUnique_comp_closedSubspaceι (X : ComplexAnalyticSpace)
    (I : LocallyRingedSpace.IdealSheaf X.toLocallyRingedSpace)
    (hI : I.IsLocallyFinitelyGenerated) {T : ComplexAnalyticSpace} (ψ : T ⟶ X)
    (hψ : ∀ U : Opens X.carrier, I.ideal U ≤ RingHom.ker (ψ.toLRSHom.c.app (op U)).hom) :
    ∃! φ : T ⟶ X.closedSubspace I hI, φ ≫ X.closedSubspaceι I hI = ψ := by
  obtain ⟨φ₀, hφ₀, huniq⟩ := I.existsUnique_comp_subspaceι ψ.toLRSHom hψ
  have hspec : φ₀ ≫ (X.closedSubspace I hI).toSpecComplex = T.toSpecComplex := by
    change φ₀ ≫ I.subspaceι ≫ X.toSpecComplex = _
    rw [← Category.assoc, hφ₀, ψ.over_spec]
  exact ⟨⟨φ₀, hspec⟩, Hom.ext hφ₀, fun φ' hφ' ↦ Hom.ext (huniq φ'.toLRSHom
    (congrArg Hom.toLRSHom hφ'))⟩

end Subspaces

section ManifoldsAndAffineUniversal
theorem holomorphicLocallyRingedSpace_isComplexAnalytic (E M : Type) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] :
    (holomorphicLocallyRingedSpace E M).IsComplexAnalytic (holomorphicToSpecComplex E M) := by
  have : IsManifold 𝓘(ℂ, E) ∞ M := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›
  intro (x : M)
  let d := Module.finrank ℂ E
  let L : E ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let c := chartAt E x
  let U : Opens M := ⟨c.source, c.open_source⟩
  let D : Opens (Fin d → ℂ) := ⟨L.symm ⁻¹' c.target, c.open_target.preimage L.symm.continuous⟩
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin d → ℂ) ∞
      (fun y : U ↦ (⟨L (c y.1), show L.symm (L (c y.1)) ∈ c.target by
        rw [L.symm_apply_apply]; exact c.map_source y.2⟩ : D)) :=
    (ContMDiff.subtypeVal_comp_iff D _).mp <| L.contDiff.contMDiff.comp fun y ↦
      ((contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
        (c.open_source.mem_nhds y.2)).comp y contMDiff_subtype_val.contMDiffAt
  have hL_symm : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ∞ (fun z : D ↦ L.symm z.1) :=
    (L.symm.contDiff (n := ∞)).contMDiff.comp contMDiff_subtype_val
  have hg0 : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ∞ (fun z : D ↦ c.symm (L.symm z.1)) := fun z ↦
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
      (c.open_target.mem_nhds z.2)).comp z (hL_symm z)
  have hg : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, E) ∞
      (fun z : D ↦ (⟨c.symm (L.symm z.1), c.map_target z.2⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp hg0
  let iso1 := ChartedSpace.restrictLocallyRingedSpaceIso (IM := 𝓘(ℂ, E)) U
  let iso2 := holomorphicLRSIsoOfInv _ _ hf hg
    (fun y ↦ Subtype.ext (by simp [L.symm_apply_apply, c.left_inv y.2]))
    (fun z ↦ Subtype.ext (by simp [c.right_inv z.2, L.apply_symm_apply]))
  let iso3 := (LocalModelSpace.openDomainIso D).symm
  refine ⟨U, mem_chart_source E x, d, LocalModelSpace.openDomain D, iso1 ≪≫ iso2 ≪≫ iso3, ?_⟩
  have h3 : iso3.hom ≫ (LocalModelSpace.openDomain D).toSpecComplex =
      holomorphicToSpecComplex (Fin d → ℂ) D := by
    rw [← LocalModelSpace.openDomainIso_hom_comp_toSpecComplex, Iso.symm_hom,
      Iso.inv_hom_id_assoc]
  have h2 : iso2.hom ≫ holomorphicToSpecComplex (Fin d → ℂ) D = holomorphicToSpecComplex E U :=
    locallyRingedSpaceMap_comp_holomorphicToSpecComplex (E := E) (F := Fin d → ℂ) _ _
  have h1 : iso1.inv ≫ (holomorphicLocallyRingedSpace E M).ofRestrict U.isOpenEmbedding =
      ChartedSpace.locallyRingedSpaceMap Subtype.val
        (contMDiff_subtype_val (I := 𝓘(ℂ, E)) (n := ∞) (U := U)) := by
    rw [ChartedSpace.restrictLocallyRingedSpaceIso_inv]
    exact LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, h3, h2, ← Iso.eq_inv_comp,
    ← Category.assoc, h1, locallyRingedSpaceMap_comp_holomorphicToSpecComplex (E := E) (F := E)]

/-- Any boundaryless finite-dimensional complex manifold `M` equipped with its sheaf of
holomorphic functions is a `ComplexAnalyticSpace`. -/
@[expose, implicit_reducible]
def ofManifold (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] : ComplexAnalyticSpace :=
  ⟨holomorphicLocallyRingedSpace E M, holomorphicToSpecComplex E M,
    holomorphicLocallyRingedSpace_isComplexAnalytic E M⟩

instance instCoeFunOfManifoldSection (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    (U : (Opens M)ᵒᵖ) :
    CoeFun ((ofManifold E M).presheaf.obj U) (fun _ ↦ ↑(unop U) → ℂ) :=
  instCoeFunHolomorphicSection U

@[simp] theorem evalAt_ofManifold (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    (U : Opens M) (x : M) (hx : x ∈ U) (s : (ofManifold E M).presheaf.obj (op U)) :
    (ofManifold E M).evalAt U x hx s = s ⟨x, hx⟩ := by
  let s₀ : (smoothSheafCommRing 𝓘(ℂ, E) 𝓘(ℂ) M ℂ).obj.obj (op U) := s
  let c : ℂ := s₀ ⟨x, hx⟩
  have hmem : (ofManifold E M).presheaf.germ U x hx
      (s - (ofManifold E M).sectionComplexHom U c) ∈
        RingHom.ker ((ofManifold E M).stalkEval x) := by
    rw [ker_stalkEval]
    change _ ∈ IsLocalRing.maximalIdeal ((holomorphicLocallyRingedSpace E M).presheaf.stalk x)
    rw [maximalIdeal_holomorphicLocallyRingedSpace_eq_ker_eval, RingHom.mem_ker, map_sub, map_sub]
    refine sub_eq_zero.mpr ((smoothSheafCommRing.eval_germ U x hx s₀).trans ?_)
    rw [sectionComplexHom_germ]; exact (eval_holomorphic_const_germ E M x c).symm
  have hsub := (map_sub ((ofManifold E M).evalAt U x hx) s _).symm.trans (RingHom.mem_ker.mp hmem)
  rw [(ofManifold E M).evalAt_const U x hx c] at hsub
  exact sub_eq_zero.mp hsub

/-- Full faithfulness of `ofManifold`: holomorphic morphisms `M^an ⟶ N^an` correspond bijectively
to holomorphic maps `M → N`. -/
def ofManifoldHomEquiv {E M F N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [TopologicalSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N] :
    (ofManifold E M ⟶ ofManifold F N) ≃ { h : M → N // MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) h } :=
  (Equiv.mk (fun φ ↦ ⟨φ.toLRSHom, φ.over_spec⟩) (fun α ↦ ⟨α.1, α.2⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).trans holomorphicLocallyRingedSpaceHomEquiv

/-- The forward direction of `ofManifoldHomEquiv` extracts the underlying continuous map. -/
@[simp] theorem ofManifoldHomEquiv_apply_coe {E M F N : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N]
    (φ : ofManifold E M ⟶ ofManifold F N) :
    (ofManifoldHomEquiv φ : M → N) = φ.toLRSHom.base :=
  holomorphicLocallyRingedSpaceHomEquiv_apply_coe ⟨φ.toLRSHom, φ.over_spec⟩

/-- The inverse of `ofManifoldHomEquiv` has underlying continuous map equal to the given
function. -/
@[simp] theorem ofManifoldHomEquiv_symm_apply_base {E M F N : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) 1 M] [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N]
    (h : { h : M → N // MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) h }) (x : M) :
    (ofManifoldHomEquiv.symm h).toLRSHom.base x = h.1 x :=
  congrFun (holomorphicLocallyRingedSpaceHomEquiv_symm_apply_base h) x

instance instIsNoetherianRingStalk (X : ComplexAnalyticSpace) (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  obtain ⟨U, hxU, n, M, e, -⟩ := X.isComplexAnalytic x
  let j := X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding
  let xU : (X.toLocallyRingedSpace.restrict U.isOpenEmbedding).carrier := ⟨x, hxU⟩
  have : IsNoetherianRing (M.ambientSpace.presheaf.stalk (M.ambientι.base (e.hom.base xU))) :=
    smoothStalkIsNoetherianRing (I := 𝓘(ℂ, Fin n → ℂ)) (M.ambientι.base (e.hom.base xU))
  let eJ : X.presheaf.stalk x ≃+*
      (X.toLocallyRingedSpace.restrict U.isOpenEmbedding).presheaf.stalk xU :=
    (asIso (j.stalkMap xU)).commRingCatIsoToRingEquiv
  exact isNoetherianRing_of_surjective _ _
    (eJ.symm.toRingHom.comp
      (((e.hom.stalkMap xU).hom).comp (M.ambientι.stalkMap (e.hom.base xU)).hom))
    (eJ.symm.surjective.comp <|
      (asIso (e.hom.stalkMap xU)).commRingCatIsoToRingEquiv.surjective.comp
        (M.idealSheaf.surjective_subspaceι_stalkMap (e.hom.base xU)))

private abbrev affineCoordSection (n : ℕ) (i : Fin n) :
    (ofManifold (Fin n → ℂ) (Fin n → ℂ)).presheaf.obj (op ⊤) :=
  mvPolynomialEvalSectionHom n (MvPolynomial.X i)

private lemma affineSpace_hom_ext {X : ComplexAnalyticSpace} {n : ℕ}
    {φ₁ φ₂ : X ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ)}
    (hcoord : ∀ i : Fin n, φ₁.toLRSHom.c.app (op ⊤) (affineCoordSection n i) =
      φ₂.toLRSHom.c.app (op ⊤) (affineCoordSection n i)) : φ₁ = φ₂ := by
  let A := ofManifold (Fin n → ℂ) (Fin n → ℂ)
  have hbase_pt (x : X) : φ₁.toLRSHom.base x = φ₂.toLRSHom.base x := funext fun i ↦ by
    have h1 : A.evalAt ⊤ (φ₁.toLRSHom.base x) (Opens.mem_top _) (affineCoordSection n i) =
        A.evalAt ⊤ (φ₂.toLRSHom.base x) (Opens.mem_top _) (affineCoordSection n i) :=
      (X.evalAt_c_app φ₁ ⊤ x (Opens.mem_top _) _).symm.trans <|
        (congrArg (X.evalAt ⊤ x (Opens.mem_top x)) (hcoord i)).trans
          (X.evalAt_c_app φ₂ ⊤ x (Opens.mem_top _) _)
    rwa [evalAt_ofManifold, evalAt_ofManifold, mvPolynomialEvalSectionHom_apply,
      mvPolynomialEvalSectionHom_apply, MvPolynomial.eval_X, MvPolynomial.eval_X] at h1
  refine Hom.ext <| LocallyRingedSpace.Hom.ext' <| PresheafedSpace.ext _ _ (TopCat.ext hbase_pt) <|
    NatTrans.ext <| funext fun V ↦ CommRingCat.hom_ext <| RingHom.ext fun s ↦ ?_
  refine TopCat.Presheaf.section_ext X.toLocallyRingedSpace.toSheafedSpace.sheaf _ _ _ fun x hx ↦ ?_
  let p : Fin n → ℂ := φ₁.toLRSHom.base x
  have hp : φ₂.toLRSHom.base x = p := (hbase_pt x).symm
  let isoS := smoothStalkIso 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) p
  let sp := A.presheaf.stalkSpecializes (specializes_of_eq hp)
  let θ₁ := (isoS.hom ≫ φ₁.toLRSHom.stalkMap x).hom
  let θ₂ := (isoS.hom ≫ sp ≫ φ₂.toLRSHom.stalkMap x).hom
  have hθ_sec (W : Opens (Fin n → ℂ)) (hxW₁ : x ∈ (Opens.map φ₁.toLRSHom.base).obj W)
      (hxW₂ : x ∈ (Opens.map φ₂.toLRSHom.base).obj W) (f : A.presheaf.obj (op W)) :
      θ₁ (isoS.inv (A.presheaf.germ W p hxW₁ f)) =
        X.presheaf.germ ((Opens.map φ₁.toLRSHom.base).obj W) x hxW₁ (φ₁.toLRSHom.c.app (op W) f) ∧
      θ₂ (isoS.inv (A.presheaf.germ W p hxW₁ f)) =
        X.presheaf.germ ((Opens.map φ₂.toLRSHom.base).obj W) x hxW₂
          (φ₂.toLRSHom.c.app (op W) f) := by
    have hid : isoS.hom (isoS.inv (A.presheaf.germ W p hxW₁ f)) = A.presheaf.germ W p hxW₁ f :=
      Iso.inv_hom_id_apply isoS _
    exact ⟨(congrArg (φ₁.toLRSHom.stalkMap x) hid).trans
      (LocallyRingedSpace.stalkMap_germ_apply φ₁.toLRSHom W x hxW₁ f),
      (congrArg (φ₂.toLRSHom.stalkMap x) ((congrArg sp hid).trans
        (TopCat.Presheaf.germ_stalkSpecializes_apply A.presheaf hxW₁ (specializes_of_eq hp) f)
          )).trans (LocallyRingedSpace.stalkMap_germ_apply φ₂.toLRSHom W x hxW₂ f)⟩
  have hθ_const (c : ℂ) :
      θ₁ (isoS.inv (A.stalkComplexHom p c)) = θ₂ (isoS.inv (A.stalkComplexHom p c)) := by
    obtain ⟨h1, h2⟩ := hθ_sec ⊤ (Opens.mem_top _) (Opens.mem_top _) (A.constSectionHom c)
    exact h1.trans <| (congrArg (X.presheaf.germ ⊤ x (Opens.mem_top x)) <|
      (congrArg (· c) (constSectionHom_naturality φ₁)).trans
        (congrArg (· c) (constSectionHom_naturality φ₂)).symm).trans h2.symm
  let ch : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ) := OpenPartialHomeomorph.refl (Fin n → ℂ)
  have hch : ch ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω (Fin n → ℂ) :=
    IsManifold.chart_mem_maximalAtlas p
  have hp_src : p ∈ ch.source := Set.mem_univ p
  let Uch : Opens (Fin n → ℂ) := ⟨ch.source, ch.open_source⟩
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := Pi.basisFun ℂ (Fin n)
  let ζ (i : Fin n) := ch.holomorphicLinearCoordinateGerm hch p
    (LinearMap.toContinuousLinearMap (b.coord i)) hp_src
  have hζ_iso (i : Fin n) : isoS.hom (ζ i) =
      A.presheaf.germ ⊤ p (Opens.mem_top p) (affineCoordSection n i - A.constSectionHom (p i)) := by
    dsimp only [ζ]; rw [OpenPartialHomeomorph.holomorphicLinearCoordinateGerm_def]
    refine (smoothStalkIso_hom_germ p Uch hp_src _).trans ?_
    congr 1; refine Subtype.ext (funext fun y ↦ ?_)
    rw [smoothSectionsEquiv_apply, OpenPartialHomeomorph.holomorphicLinearCoordinateSection_apply]
    have hconst := congrArg (fun f : _ ⟶ (holomorphicLocallyRingedSpace (Fin n → ℂ)
      (Fin n → ℂ)).presheaf.obj (op ⊤) ↦ (f (p i)).1 y)
      (constSectionHom_holomorphic (Fin n → ℂ) (Fin n → ℂ))
    refine Eq.trans ?_ (congrArg (mvPolynomialEvalSectionHom n (MvPolynomial.X i) y - ·)
      ((holomorphicConstSectionHom_apply (p i) y).symm.trans hconst.symm))
    change _ = mvPolynomialEvalSectionHom n (MvPolynomial.X i) ⟨y.1, Opens.mem_top y.1⟩ - p i
    rw [mvPolynomialEvalSectionHom_apply, MvPolynomial.eval_X]; simp [b, ch]
  have hθ_ζ (i : Fin n) : θ₁ (ζ i) = θ₂ (ζ i) := by
    rw [show ζ i = isoS.inv (A.presheaf.germ ⊤ p (Opens.mem_top p)
      (affineCoordSection n i - A.constSectionHom (p i))) by
        rw [← hζ_iso]; exact (Iso.hom_inv_id_apply isoS (ζ i)).symm]
    obtain ⟨h1, h2⟩ := hθ_sec ⊤ (Opens.mem_top _) (Opens.mem_top _)
      (affineCoordSection n i - A.constSectionHom (p i))
    refine h1.trans (Eq.trans ?_ h2.symm)
    refine congrArg (X.presheaf.germ ⊤ x (Opens.mem_top x)) ?_
    rw [map_sub, map_sub, hcoord i]; congr 1
    exact (congrArg (· (p i)) (constSectionHom_naturality φ₁)).trans
      (congrArg (· (p i)) (constSectionHom_naturality φ₂)).symm
  let mX := IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  have hζ_mem (i : Fin n) : θ₁ (ζ i) ∈ mX := by
    dsimp only [mX]; rw [← ker_stalkEval, RingHom.mem_ker]
    change X.stalkEval x (φ₁.toLRSHom.stalkMap x (isoS.hom (ζ i))) = 0
    rw [stalkEval_stalkMap, hζ_iso]
    change A.evalAt ⊤ p (Opens.mem_top p) (affineCoordSection n i - A.constSectionHom (p i)) = 0
    rw [map_sub, evalAt_ofManifold, mvPolynomialEvalSectionHom_apply, MvPolynomial.eval_X]
    exact sub_eq_zero.mpr (A.evalAt_const ⊤ p (Opens.mem_top p) (p i)).symm
  have hpow (k : ℕ) : ∀ g, θ₁ g - θ₂ g ∈ mX ^ k := by
    induction k with
    | zero => intro g; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      intro g
      let c := eval 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) p g
      let g₀ := g - isoS.inv (A.stalkComplexHom p c)
      have hev₀ : eval 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) p g₀ = 0 := by
        dsimp only [g₀]
        rw [map_sub, ← eval_smoothStalkIso_hom p (isoS.inv (A.stalkComplexHom p c)),
          Iso.inv_hom_id_apply isoS]
        exact sub_eq_zero.mpr (eval_holomorphic_const_germ _ _ p c).symm
      obtain ⟨φ_fn, hφ_fn⟩ : ∃ φ_fn : (Fin n → ℂ) → ℂ,
          toFilterGerm 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) p (𝓝 p) le_rfl g₀ = ↑φ_fn :=
        Germ.inductionOn (toFilterGerm 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ) p (𝓝 p) le_rfl g₀)
          fun f ↦ ⟨f, rfl⟩
      obtain ⟨q, hq, -⟩ := ch.exists_eq_sum_holomorphicLinearCoordinateGerm_mul hch b
        hp_src hev₀ hφ_fn
      have hdiff : θ₁ g - θ₂ g = ∑ i, θ₁ (ζ i) * (θ₁ (q i) - θ₂ (q i)) := by
        rw [eq_add_of_sub_eq' hq, map_add, map_add, hθ_const c, add_sub_add_left_eq_sub, map_sum,
          map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, map_mul, hθ_ζ i, mul_sub]
      rw [hdiff, pow_succ']
      exact Submodule.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul (hζ_mem i) (ih (q i))
  have hθ_eq (g) : θ₁ g = θ₂ g := sub_eq_zero.mp <| by
    have hmem : θ₁ g - θ₂ g ∈ ⨅ k : ℕ, mX ^ k := Ideal.mem_iInf.mpr fun k ↦ hpow k g
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing mX (IsLocalRing.maximalIdeal.isMaximal _).ne_top,
      Submodule.mem_bot] at hmem
  have hxW₁ : x ∈ (Opens.map φ₁.toLRSHom.base).obj (unop V) := by
    change p ∈ unop V; rwa [← hp]
  obtain ⟨h1, h2⟩ := hθ_sec (unop V) hxW₁ hx s
  exact (X.presheaf.germ_res_apply _ x hx _).trans ((h1.symm.trans (hθ_eq _)).trans h2)

private theorem exists_affineSpaceHom_of_sections (X : ComplexAnalyticSpace) (n : ℕ)
    (s : Fin n → X.presheaf.obj (op ⊤)) :
    ∃ φ : X ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ),
      ∀ i : Fin n, φ.toLRSHom.c.app (op ⊤) (affineCoordSection n i) = s i := by
  let A := ofManifold (Fin n → ℂ) (Fin n → ℂ)
  choose U hxU _ m M₁ e' G he' hG using fun x : X ↦
    exists_ambient_lifts X ⊤ x (Opens.mem_top x) s
  let U' : X → Opens X.toLocallyRingedSpace := U
  have hU : ⨆ x : X, U' x = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩
  let gMap (x : X) (u : (M₁ x).domain) (j : Fin n) : ℂ := G x j ⟨u, Opens.mem_top u⟩
  have hgMap (x : X) : ContMDiff 𝓘(ℂ, Fin (m x) → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (gMap x) := by
    rw [contMDiff_pi_module_iff]; intro j u
    exact (contMDiffAt_subtype_iff (I := 𝓘(ℂ, Fin (m x) → ℂ)) (I' := 𝓘(ℂ)) (n := ∞)
      (U := (⊤ : Opens (M₁ x).domain)) (f := fun z ↦ gMap x z j)
      (x := ⟨u, Opens.mem_top u⟩)).mp ((G x j).2 ⟨u, Opens.mem_top u⟩)
  let locHom (x : X) :
      X.toLocallyRingedSpace.restrict (U' x).isOpenEmbedding ⟶ A.toLocallyRingedSpace :=
    (e' x).hom ≫ (M₁ x).ambientι ≫ ChartedSpace.locallyRingedSpaceMap (gMap x) (hgMap x)
  have hloc_spec (x : X) : locHom x ≫ A.toSpecComplex =
      X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding ≫ X.toSpecComplex := by
    change (e' x).hom ≫ (M₁ x).ambientι ≫ ChartedSpace.locallyRingedSpaceMap (gMap x) (hgMap x) ≫
      holomorphicToSpecComplex (Fin n → ℂ) (Fin n → ℂ) = _
    rw [locallyRingedSpaceMap_comp_holomorphicToSpecComplex, ← (M₁ x).toSpecComplex_def, he' x]
  have hloc_coord (x : X) (i : Fin n) :
      (locHom x).c.app (op ⊤) (affineCoordSection n i) =
        (X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding).c.app (op ⊤) (s i) := by
    have hG_pull : (ChartedSpace.locallyRingedSpaceMap (gMap x) (hgMap x)).c.app (op ⊤)
        (affineCoordSection n i) = G x i := Subtype.ext <| funext fun u ↦ by
      rw [holomorphicLocallyRingedSpace_c_app_apply _
        (locallyRingedSpaceMap_comp_holomorphicToSpecComplex _ _) ⊤ _ u]
      exact (mvPolynomialEvalSectionHom_apply n (MvPolynomial.X i)
        ⟨gMap x u.1, Opens.mem_top _⟩).trans (MvPolynomial.eval_X i)
    refine TopCat.Presheaf.section_ext
      (X.toLocallyRingedSpace.restrict (U' x).isOpenEmbedding).toSheafedSpace.sheaf _ _ _
      fun y _ ↦ ?_
    refine Eq.trans ?_ ((hG x y i).trans <| LocallyRingedSpace.stalkMap_germ_apply
      (X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding) ⊤ y (Opens.mem_top _) (s i))
    change (X.toLocallyRingedSpace.restrict (U' x).isOpenEmbedding).presheaf.germ ⊤ y
      (Opens.mem_top y) (((e' x).hom ≫ (M₁ x).ambientι).c.app (op ⊤)
        ((ChartedSpace.locallyRingedSpaceMap (gMap x) (hgMap x)).c.app (op ⊤)
          (affineCoordSection n i))) = _
    rw [hG_pull]
    exact (LocallyRingedSpace.stalkMap_germ_apply ((e' x).hom ≫ (M₁ x).ambientι) ⊤ y
      (Opens.mem_top _) (G x i)).symm
  have hglue (x y : X) :
      let _ : Limits.HasPullback (X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding)
        (X.toLocallyRingedSpace.ofRestrict (U' y).isOpenEmbedding) :=
        LocallyRingedSpace.IsOpenImmersion.hasPullback_of_right _ _
      pullback.fst (X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding)
        (X.toLocallyRingedSpace.ofRestrict (U' y).isOpenEmbedding) ≫ locHom x =
      pullback.snd (X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding)
        (X.toLocallyRingedSpace.ofRestrict (U' y).isOpenEmbedding) ≫ locHom y := by
    have : Limits.HasPullback (X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding)
        (X.toLocallyRingedSpace.ofRestrict (U' y).isOpenEmbedding) :=
      LocallyRingedSpace.IsOpenImmersion.hasPullback_of_right _ _
    let jx := X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding
    let jy := X.toLocallyRingedSpace.ofRestrict (U' y).isOpenEmbedding
    let p := pullback.fst jx jy ≫ jx
    let WP : Opens X.carrier := ⟨Set.range p.base,
      (PresheafedSpace.IsOpenImmersion.base_open (f := p.toHom)).isOpen_range⟩
    let jW := X.toLocallyRingedSpace.ofRestrict WP.isOpenEmbedding
    let eP := lrsIsoOfRangeEq p jW Subtype.range_coe.symm
    have heP : eP.inv ≫ p = jW := by
      rw [← lrsIsoOfRangeEq_hom p jW Subtype.range_coe.symm, Iso.inv_hom_id_assoc]
    have hp_snd : pullback.snd jx jy ≫ jy = p := pullback.condition.symm
    let ψ₁ : X.restrictOpen WP ⟶ A := ⟨eP.inv ≫ pullback.fst jx jy ≫ locHom x, by
      change (eP.inv ≫ pullback.fst jx jy ≫ locHom x) ≫ A.toSpecComplex = jW ≫ X.toSpecComplex
      rw [Category.assoc, Category.assoc, hloc_spec x]
      change eP.inv ≫ p ≫ X.toSpecComplex = _; rw [← Category.assoc, heP]⟩
    let ψ₂ : X.restrictOpen WP ⟶ A := ⟨eP.inv ≫ pullback.snd jx jy ≫ locHom y, by
      change (eP.inv ≫ pullback.snd jx jy ≫ locHom y) ≫ A.toSpecComplex = jW ≫ X.toSpecComplex
      rw [Category.assoc, Category.assoc, hloc_spec y]
      change eP.inv ≫ (pullback.snd jx jy ≫ jy) ≫ X.toSpecComplex = _
      rw [hp_snd, ← Category.assoc, heP]⟩
    have hψ : ψ₁ = ψ₂ := affineSpace_hom_ext fun i ↦ by
      have hc1 : ψ₁.toLRSHom.c.app (op ⊤) (affineCoordSection n i) = jW.c.app (op ⊤) (s i) := by
        change (eP.inv ≫ pullback.fst jx jy).c.app (op ⊤)
          ((locHom x).c.app (op ⊤) (affineCoordSection n i)) = _
        rw [hloc_coord x i]; change (eP.inv ≫ p).c.app (op ⊤) (s i) = _; rw [heP]
      have hc2 : ψ₂.toLRSHom.c.app (op ⊤) (affineCoordSection n i) = jW.c.app (op ⊤) (s i) := by
        change (eP.inv ≫ pullback.snd jx jy).c.app (op ⊤)
          ((locHom y).c.app (op ⊤) (affineCoordSection n i)) = _
        rw [hloc_coord y i]; change (eP.inv ≫ pullback.snd jx jy ≫ jy).c.app (op ⊤) (s i) = _
        rw [hp_snd, heP]
      exact hc1.trans hc2.symm
    exact (Iso.cancel_iso_inv_left eP _ _).mp (congrArg Hom.toLRSHom hψ)
  let gl := LocallyRingedSpace.glueMorphisms U' hU locHom hglue
  have hgl_spec : gl ≫ A.toSpecComplex = X.toSpecComplex :=
    LocallyRingedSpace.hom_ext_of_ofRestrict U' hU fun x ↦ by
      rw [LocallyRingedSpace.ofRestrict_glueMorphisms_assoc, hloc_spec x]
  refine ⟨⟨gl, hgl_spec⟩, fun i ↦ ?_⟩
  refine TopCat.Presheaf.section_ext X.toLocallyRingedSpace.toSheafedSpace.sheaf _ _ _ fun x _ ↦ ?_
  let xU : (X.toLocallyRingedSpace.restrict (U' x).isOpenEmbedding).carrier := ⟨x, hxU x⟩
  let jx := X.toLocallyRingedSpace.ofRestrict (U' x).isOpenEmbedding
  refine (asIso (jx.stalkMap xU)).commRingCatIsoToRingEquiv.injective ?_
  refine (LocallyRingedSpace.stalkMap_germ_apply jx ⊤ xU (Opens.mem_top _) _).trans <|
    Eq.trans ?_ (LocallyRingedSpace.stalkMap_germ_apply jx ⊤ xU (Opens.mem_top _) (s i)).symm
  congr 1
  change ((jx ≫ gl).c.app (op ⊤)) (affineCoordSection n i) = _
  rw [LocallyRingedSpace.ofRestrict_glueMorphisms, hloc_coord x i]

/-- Universal property of `ℂⁿ`: holomorphic morphisms `X ⟶ (ℂⁿ)^an` from any complex analytic
space `X` correspond bijectively to `n`-tuples of global sections in `Γ(X, ⊤)ⁿ`. -/
def affineSpaceHomEquivSections (X : ComplexAnalyticSpace) (n : ℕ) :
    (X ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ)) ≃ (Fin n → X.presheaf.obj (op ⊤)) where
  toFun φ i := φ.toLRSHom.c.app (op ⊤) (affineCoordSection n i)
  invFun s := (exists_affineSpaceHom_of_sections X n s).choose
  left_inv _ := affineSpace_hom_ext (exists_affineSpaceHom_of_sections X n _).choose_spec
  right_inv s := funext (exists_affineSpaceHom_of_sections X n s).choose_spec

/-- Evaluation of `affineSpaceHomEquivSections` on a morphism and coordinate index. -/
@[simp] theorem affineSpaceHomEquivSections_apply (X : ComplexAnalyticSpace) (n : ℕ)
    (φ : X ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ)) (i : Fin n) :
    affineSpaceHomEquivSections X n φ i =
      φ.toLRSHom.c.app (op ⊤) (mvPolynomialEvalSectionHom n (MvPolynomial.X i)) := by rfl

private lemma specHomEquiv_symm_comparison (n : ℕ) :
    (specHomEquiv (ofManifold (Fin n → ℂ) (Fin n → ℂ)).toLocallyRingedSpace
      (.of (MvPolynomial (Fin n) ℂ))).symm (complexAffineSpaceComparison n) =
      mvPolynomialEvalSectionHom n := by
  rw [complexAffineSpaceComparison_def]; exact (specHomEquiv _ _).symm_apply_apply _

/-- Algebraic universal property of `ℂⁿ`: holomorphic morphisms `X ⟶ (ℂⁿ)^an` correspond
bijectively to morphisms `X ⟶ Spec ℂ[T₁, …, Tₙ]` of locally ringed spaces over `Spec ℂ`. -/
def affineSpaceUniversalEquiv (X : ComplexAnalyticSpace) (n : ℕ) :
    (X ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ)) ≃
      { ψ : X.toLocallyRingedSpace ⟶ (Spec (.of (MvPolynomial (Fin n) ℂ))).toLocallyRingedSpace //
        ψ ≫ (Spec.map (CommRingCat.ofHom MvPolynomial.C)).toLRSHom = X.toSpecComplex } where
  toFun φ := ⟨φ.toLRSHom ≫ complexAffineSpaceComparison n, by
    rw [Category.assoc, complexAffineSpaceComparison_comp_spec_C]; exact φ.over_spec⟩
  invFun ψ := (affineSpaceHomEquivSections X n).symm fun i ↦
    ((specHomEquiv X.toLocallyRingedSpace (.of (MvPolynomial (Fin n) ℂ))).symm ψ.1)
      (MvPolynomial.X i)
  left_inv φ := by
    rw [Equiv.symm_apply_eq]; ext i
    change ((specHomEquiv X.toLocallyRingedSpace (.of (MvPolynomial (Fin n) ℂ))).symm
      (φ.toLRSHom ≫ complexAffineSpaceComparison n)) (MvPolynomial.X i) =
      φ.toLRSHom.c.app (op ⊤) (affineCoordSection n i)
    rw [specHomEquiv_naturality_left_symm, specHomEquiv_symm_comparison]; rfl
  right_inv := fun ⟨ψ, hψ⟩ ↦ Subtype.ext <| by
    let φ := (affineSpaceHomEquivSections X n).symm fun i ↦
      ((specHomEquiv X.toLocallyRingedSpace (.of (MvPolynomial (Fin n) ℂ))).symm ψ)
        (MvPolynomial.X i)
    apply (specHomEquiv X.toLocallyRingedSpace (.of (MvPolynomial (Fin n) ℂ))).symm.injective
    rw [specHomEquiv_naturality_left_symm, specHomEquiv_symm_comparison]; apply CommRingCat.hom_ext
    refine MvPolynomial.ringHom_ext' ?_ fun i ↦
      congrFun ((affineSpaceHomEquivSections X n).apply_symm_apply _) i
    have hC1 := congrArg (specHomEquiv X.toLocallyRingedSpace (.of ℂ)).symm
      (by rw [Category.assoc, complexAffineSpaceComparison_comp_spec_C]; exact φ.over_spec :
        (φ.toLRSHom ≫ complexAffineSpaceComparison n) ≫
          (Spec.map (CommRingCat.ofHom MvPolynomial.C)).toLRSHom = X.toSpecComplex)
    have hC2 := congrArg (specHomEquiv X.toLocallyRingedSpace (.of ℂ)).symm hψ
    rw [specHomEquiv_naturality_right_symm, specHomEquiv_naturality_left_symm,
      specHomEquiv_symm_comparison] at hC1
    rw [specHomEquiv_naturality_right_symm] at hC2
    exact congrArg CommRingCat.Hom.hom (hC1.trans hC2.symm)

/-- Unfolding of the forward direction of `affineSpaceUniversalEquiv`. -/
@[simp] theorem affineSpaceUniversalEquiv_apply_coe (X : ComplexAnalyticSpace) (n : ℕ)
    (φ : X ⟶ ofManifold (Fin n → ℂ) (Fin n → ℂ)) :
    (affineSpaceUniversalEquiv X n φ).1 = φ.toLRSHom ≫ complexAffineSpaceComparison n := by
  dsimp [affineSpaceUniversalEquiv]
end ManifoldsAndAffineUniversal

end ComplexAnalyticSpace
end AlgebraicGeometry
