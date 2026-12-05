/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ExactSequence
public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.Kernel
public import PaperLib.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.LocallyConstant
public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

import PaperLib.RepresentationTheory.ModPGeometricSatake.EtaleInvariance
import PaperLib.RepresentationTheory.ModPGeometricSatake.NormalEtaleProof
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Gabber's Mod-`p` Perverse `t`-Structure and Étale Mod-`p` Sheaf Foundations

Canonical étale mod-`p` sheaf, local-system, retrocompact constructibility, Artinian–Noetherian
heart, and Gabber middle-perverse `t`-structure foundations over `Mathlib`/`TauCeti`/`PaperLib`,
including unconditional proofs (under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound`) of Grothendieck's topological invariance of the small étale site, open-dense
local-system constancy on integral normal schemes, uniqueness of Gabber's middle-perverse
`t`-structure, base-case witnesses, and sharpness counterexamples.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, LNM 269, 270, 305, Springer, 1972–1973.
* A. A. Beilinson, J. Bernstein, and P. Deligne, *Faisceaux pervers*, Astérisque 100, 1982.
* O. Gabber, *Notes on some t-structures*, Geometric Aspects of Dwork Theory, De Gruyter, 2004,
  711–734.
* A. Grothendieck, *Revêtements Étales et Groupe Fondamental (SGA 1)*, LNM 224, Springer, 1971.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980.
-/

public noncomputable section
universe w v u u'

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
  _root_.AlgebraicGeometry.Scheme Opposite

namespace PaperLib

/-! ### 1. Artinian–Noetherian & Subquotient API and `ModuleCat` Instances -/
namespace CategoryTheory
section ArtinianNoetherianSubquotient
variable {C : Type u} [Category.{v} C]
/-- `A` is Artinian and Noetherian if `Subobject A` has `WellFoundedLT` and `WellFoundedGT`. -/
@[expose] def IsArtinianNoetherianObject (A : C) : Prop :=
  WellFoundedLT (Subobject A) ∧ WellFoundedGT (Subobject A)

@[grind =] lemma isArtinianNoetherianObject_iff (A : C) :
    IsArtinianNoetherianObject A ↔ WellFoundedLT (Subobject A) ∧ WellFoundedGT (Subobject A) :=
  Iff.rfl

/-- `IsArtinianNoetherianObject` agrees with `IsArtinianObject A ∧ IsNoetherianObject A`. -/
lemma isArtinianNoetherianObject_iff_isArtinianObject_and_isNoetherianObject (A : C) :
    IsArtinianNoetherianObject A ↔ IsArtinianObject A ∧ IsNoetherianObject A :=
  ⟨fun ⟨hA, hN⟩ ↦ ⟨⟨hA⟩, ⟨hN⟩⟩, fun ⟨hA, hN⟩ ↦ ⟨hA.prop, hN.prop⟩⟩

/-- `IsArtinianNoetherianObject` is invariant under isomorphism. -/
theorem IsArtinianNoetherianObject.of_iso {A B : C} (e : A ≅ B)
    (hA : IsArtinianNoetherianObject A) : IsArtinianNoetherianObject B :=
  let _ : IsArtinianObject A := ⟨hA.1⟩; let _ : IsNoetherianObject A := ⟨hA.2⟩
  ⟨(isArtinianObject_of_mono e.inv).prop, (isNoetherianObject_of_mono e.inv).prop⟩

/-- Isomorphic objects are simultaneously Artinian and Noetherian. -/
theorem isArtinianNoetherianObject_iff_of_iso {A B : C} (e : A ≅ B) :
    IsArtinianNoetherianObject A ↔ IsArtinianNoetherianObject B :=
  ⟨IsArtinianNoetherianObject.of_iso e, IsArtinianNoetherianObject.of_iso e.symm⟩

/-- `A` is a subquotient of `B` if there exist `S`, a mono `S ⟶ B`, and an epi `S ⟶ A`. -/
@[expose] def IsSubquotient (A B : C) : Prop :=
  ∃ (S : C) (i : S ⟶ B) (q : S ⟶ A), Mono i ∧ Epi q

@[grind =] lemma isSubquotient_iff (A B : C) :
    IsSubquotient A B ↔ ∃ (S : C) (i : S ⟶ B) (q : S ⟶ A), Mono i ∧ Epi q := Iff.rfl

/-- Every object is a subquotient of itself. -/
theorem IsSubquotient.refl (A : C) : IsSubquotient A A :=
  ⟨A, 𝟙 A, 𝟙 A, inferInstance, inferInstance⟩

/-- Any subobject of `B` is a subquotient of `B`. -/
theorem IsSubquotient.of_mono {A B : C} (i : A ⟶ B) [Mono i] : IsSubquotient A B :=
  ⟨A, i, 𝟙 A, inferInstance, inferInstance⟩

/-- Any quotient of `B` is a subquotient of `B`. -/
theorem IsSubquotient.of_epi {A B : C} (q : B ⟶ A) [Epi q] : IsSubquotient A B :=
  ⟨B, 𝟙 B, q, inferInstance, inferInstance⟩

/-- `IsSubquotient` is invariant under isomorphism on the left. -/
theorem IsSubquotient.of_iso_left {A A' B : C} (e : A ≅ A') (h : IsSubquotient A B) :
    IsSubquotient A' B :=
  let ⟨S, i, q, hi, _⟩ := h; ⟨S, i, q ≫ e.hom, hi, epi_comp q e.hom⟩

/-- `IsSubquotient` is invariant under isomorphism on the right. -/
theorem IsSubquotient.of_iso_right {A B B' : C} (e : B ≅ B') (h : IsSubquotient A B) :
    IsSubquotient A B' :=
  let ⟨S, i, q, _, hq⟩ := h; ⟨S, i ≫ e.hom, q, mono_comp i e.hom, hq⟩
end ArtinianNoetherianSubquotient
/-- `forget (ModuleCat.{max u v} R)` preserves `(max u v)`-small filtered colimits. -/
theorem instPreservesFilteredColimitsOfSizeForgetModuleCat
    (R : Type v) [Ring R] :
    PreservesFilteredColimitsOfSize.{max u v, max u v}
      (_root_.CategoryTheory.forget (ModuleCat.{max u v} R)) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := fun {F} ↦ comp_preservesColimit
        (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v})
        (_root_.CategoryTheory.forget AddCommGrpCat.{max u v}) (K := F) }
scoped[PaperLib] attribute [instance]
  PaperLib.CategoryTheory.instPreservesFilteredColimitsOfSizeForgetModuleCat
/-- `ModuleCat.{max u v} R` satisfies Grothendieck's axiom `AB5OfSize.{max u v, max u v}`. -/
theorem instAB5OfSizeModuleCat (R : Type v) [Ring R] :
    AB5OfSize.{max u v, max u v} (ModuleCat.{max u v} R) where
  ofShape J _ _ := HasExactColimitsOfShape.domain_of_functor J
    (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v})
scoped[PaperLib] attribute [instance] PaperLib.CategoryTheory.instAB5OfSizeModuleCat
end CategoryTheory

open scoped PaperLib

/-! ### 2. Artin–Schreier Étale Cohomology Vanishing -/
namespace AlgebraicGeometry.Scheme
/-- **Artin–Schreier `H^1` vanishing**: `(p : Γ(S, ⊤)) = 0`, `H^1(S_ét, 𝔾_a) = 0`, and
surjectivity of `x ↦ x^p - x` on `Γ(S, ⊤)` imply `H^1(S_ét, ℤ/pℤ) = 0`. -/
theorem subsingleton_H1_smallEtaleZMod_of_artinSchreier (S : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    (hS : (p : Γ(S, ⊤)) = 0) [Subsingleton (S.smallEtaleGa.H 1)]
    (hsurj : Function.Surjective (S.artinSchreierGlobalEndo p hS)) :
    Subsingleton ((S.smallEtaleZMod p).H 1) := by
  have : Subsingleton (Γ(S, ⊤) ⧸ (S.artinSchreierGlobalEndo p hS).range) := ⟨fun x y ↦ by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact QuotientAddGroup.eq.mpr (by rw [AddMonoidHom.range_eq_top.mpr hsurj]; trivial)⟩
  exact (S.artinSchreierQuotientAddEquivH1 p hS).symm.injective.subsingleton

/-- **Artin–Schreier higher vanishing**: `(p : Γ(S, ⊤)) = 0`,
`∀ n, H^{n+1}(S_ét, 𝔾_a) = 0`, and surjective `F - id` imply `∀ n, H^{n+1}(S_ét, ℤ/pℤ) = 0`. -/
theorem subsingleton_H_succ_smallEtaleZMod_of_artinSchreier (S : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)
    (hGa : ∀ n : ℕ, Subsingleton (S.smallEtaleGa.H (n + 1)))
    (hsurj : Function.Surjective (S.artinSchreierGlobalEndo p hS)) :
    ∀ n : ℕ, Subsingleton ((S.smallEtaleZMod p).H (n + 1)) := by
  rintro (_ | n)
  · have := hGa 0; exact subsingleton_H1_smallEtaleZMod_of_artinSchreier S p hS hsurj
  · exact Sheaf.H.subsingleton_X₁ (S.shortExact_smallEtaleArtinSchreierShortComplex p hS)
      (n + 1) (n + 2) rfl (hGa n) (hGa (n + 1))

/-! ### 3. Étale Mod-`p` Sheaves, Local Systems, Constructibility, and Gabber Predicate -/
/-- The abelian category of small étale sheaves of `ZMod p`-modules on a scheme `X`. -/
abbrev EtaleModPSheaf (X : Scheme.{u}) (p : ℕ) :=
  Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))

namespace Hom
open _root_.AlgebraicGeometry.Scheme.Hom (smallEtaleBaseChangeId smallEtaleBaseChangeComp)
section EtaleModPFunctoriality
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
/-- Direct image of small étale sheaves in any preadditive category `A` is additive. -/
theorem instAdditiveSmallEtalePushforward (A : Type u') [Category.{v} A]
    [Preadditive A] : (f.smallEtalePushforward A).Additive where
  map_add := by intros; ext; rfl
scoped[PaperLib] attribute [instance]
  PaperLib.AlgebraicGeometry.Scheme.Hom.instAdditiveSmallEtalePushforward
/-- Inverse image of small étale sheaves in any preadditive category `A` is additive. -/
theorem instAdditiveSmallEtalePullback (A : Type u') [Category.{v} A]
    [Preadditive A] [(f.smallEtalePushforward A).IsRightAdjoint] :
    (f.smallEtalePullback A).Additive :=
  (f.smallEtaleAdjunction A).left_adjoint_additive
scoped[PaperLib] attribute [instance]
  PaperLib.AlgebraicGeometry.Scheme.Hom.instAdditiveSmallEtalePullback
/-- Inverse image of small étale sheaves in any category `A` preserves finite colimits. -/
theorem instPreservesFiniteColimitsSmallEtalePullback (A : Type u')
    [Category.{v} A] [(f.smallEtalePushforward A).IsRightAdjoint] :
    PreservesFiniteColimits (f.smallEtalePullback A) :=
  let _ := (f.smallEtaleAdjunction A).leftAdjoint_preservesColimits.{0, 0}
  inferInstance
scoped[PaperLib] attribute [instance]
  PaperLib.AlgebraicGeometry.Scheme.Hom.instPreservesFiniteColimitsSmallEtalePullback
/-- Direct image along `𝟙 X` is canonically naturally isomorphic to the identity functor. -/
def smallEtalePushforwardIdIso (X : Scheme.{u}) (A : Type u') [Category.{v} A] :
    _root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward (𝟙 X) A ≅
      𝟭 (Sheaf X.smallEtaleTopology A) :=
  NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U ↦ G.obj.mapIso ((smallEtaleBaseChangeId X).app U.unop).symm.op) fun {U V} φ ↦ by
      change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
      rw [← G.obj.map_comp, ← G.obj.map_comp]
      exact congrArg G.obj.map
        (Quiver.Hom.unop_inj ((smallEtaleBaseChangeId X).inv.naturality φ.unop).symm))
    fun η ↦ by ext U; exact (η.hom.naturality ((smallEtaleBaseChangeId X).inv.app _).op).symm

/-- Direct image along `f ≫ g` is naturally isomorphic to `f_* ⋙ g_*`. -/
def smallEtalePushforwardCompIso (A : Type u') [Category.{v} A] :
    _root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward (f ≫ g) A ≅
      f.smallEtalePushforward A ⋙ g.smallEtalePushforward A :=
  NatIso.ofComponents (fun G ↦ ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U ↦ G.obj.mapIso ((smallEtaleBaseChangeComp f g).app U.unop).symm.op) fun {U V} φ ↦ by
      change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
      rw [← G.obj.map_comp, ← G.obj.map_comp]
      exact congrArg G.obj.map
        (Quiver.Hom.unop_inj ((smallEtaleBaseChangeComp f g).inv.naturality φ.unop).symm))
    fun η ↦ by ext U; exact (η.hom.naturality ((smallEtaleBaseChangeComp f g).inv.app _).op).symm

/-- Inverse image along `𝟙 X` is canonically naturally isomorphic to the identity functor. -/
def smallEtalePullbackIdIso (X : Scheme.{u}) (A : Type u') [Category.{v} A]
    [(_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward (𝟙 X) A).IsRightAdjoint] :
    _root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullback (𝟙 X) A ≅
      𝟭 (Sheaf X.smallEtaleTopology A) :=
  Adjunction.leftAdjointUniq (_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleAdjunction (𝟙 X) A)
    (Adjunction.id.ofNatIsoRight (smallEtalePushforwardIdIso X A).symm)

/-- Inverse image along `f ≫ g` is naturally isomorphic to `g^* ⋙ f^*`. -/
def smallEtalePullbackCompIso (A : Type u') [Category.{v} A]
    [(_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward (f ≫ g) A).IsRightAdjoint]
    [(f.smallEtalePushforward A).IsRightAdjoint] [(g.smallEtalePushforward A).IsRightAdjoint] :
    _root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullback (f ≫ g) A ≅
      g.smallEtalePullback A ⋙ f.smallEtalePullback A :=
  Adjunction.leftAdjointUniq (_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleAdjunction (f ≫ g) A)
    (((g.smallEtaleAdjunction A).comp (f.smallEtaleAdjunction A)).ofNatIsoRight
      (smallEtalePushforwardCompIso f g A).symm)
end EtaleModPFunctoriality
end Hom

section EtaleModPPredicates
variable {X Y : Scheme.{u}} {p : ℕ}
private def smallEtalePullbackConstantIso (f : X ⟶ Y) (M : ModuleCat.{u} (ZMod p)) :
    (f.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M) ≅
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M :=
  let _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous (ModuleCat.{u} (ZMod p))
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward (ModuleCat.{u} (ZMod p))
  f.smallEtaleBaseChange.sheafPullbackConstantSheafIso (ModuleCat.{u} (ZMod p))
    Y.smallEtaleTopology X.smallEtaleTopology M

/-- A small étale `ZMod p`-sheaf `F` on `X` is constant if isomorphic to a constant sheaf. -/
@[expose] def IsConstantEtaleModPSheaf (F : EtaleModPSheaf X p) : Prop :=
  ∃ M : ModuleCat.{u} (ZMod p),
    Nonempty (F ≅ (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M)

@[grind =] lemma isConstantEtaleModPSheaf_iff (F : EtaleModPSheaf X p) :
    IsConstantEtaleModPSheaf F ↔ ∃ M : ModuleCat.{u} (ZMod p),
      Nonempty (F ≅ (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M) :=
  Iff.rfl

/-- Constancy of small étale `ZMod p`-sheaves is invariant under isomorphism. -/
theorem IsConstantEtaleModPSheaf.of_iso {F G : EtaleModPSheaf X p} (e : F ≅ G)
    (hF : IsConstantEtaleModPSheaf F) : IsConstantEtaleModPSheaf G :=
  let ⟨M, ⟨i⟩⟩ := hF; ⟨M, ⟨e.symm ≪≫ i⟩⟩

/-- Pulling back a constant small étale `ZMod p`-sheaf along any morphism stays constant. -/
theorem IsConstantEtaleModPSheaf.pullback (f : X ⟶ Y) {F : EtaleModPSheaf Y p}
    (hF : IsConstantEtaleModPSheaf F) :
    IsConstantEtaleModPSheaf ((f.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F) :=
  let ⟨M, ⟨i⟩⟩ := hF
  ⟨M, ⟨(f.smallEtalePullback _).mapIso i ≪≫ smallEtalePullbackConstantIso f M⟩⟩

/-- `F` is finite constant if isomorphic to the constant sheaf of a finite `ZMod p`-module. -/
@[expose] def IsFiniteConstantEtaleModPSheaf (F : EtaleModPSheaf X p) : Prop :=
  ∃ M : ModuleCat.{u} (ZMod p), Finite M ∧
    Nonempty (F ≅ (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M)

@[grind =] lemma isFiniteConstantEtaleModPSheaf_iff (F : EtaleModPSheaf X p) :
    IsFiniteConstantEtaleModPSheaf F ↔ ∃ M : ModuleCat.{u} (ZMod p), Finite M ∧
      Nonempty (F ≅ (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod p))).obj M) :=
  Iff.rfl

/-- Every finite constant étale `ZMod p`-sheaf is constant. -/
theorem IsFiniteConstantEtaleModPSheaf.isConstant {F : EtaleModPSheaf X p}
    (hF : IsFiniteConstantEtaleModPSheaf F) : IsConstantEtaleModPSheaf F :=
  let ⟨M, _, hM⟩ := hF; ⟨M, hM⟩

/-- Finite constancy of small étale `ZMod p`-sheaves is invariant under isomorphism. -/
theorem IsFiniteConstantEtaleModPSheaf.of_iso {F G : EtaleModPSheaf X p} (e : F ≅ G)
    (hF : IsFiniteConstantEtaleModPSheaf F) : IsFiniteConstantEtaleModPSheaf G :=
  let ⟨M, hfin, ⟨i⟩⟩ := hF; ⟨M, hfin, ⟨e.symm ≪≫ i⟩⟩

/-- Pulling back a finite constant small étale `ZMod p`-sheaf stays finite constant. -/
theorem IsFiniteConstantEtaleModPSheaf.pullback (f : X ⟶ Y) {F : EtaleModPSheaf Y p}
    (hF : IsFiniteConstantEtaleModPSheaf F) :
    IsFiniteConstantEtaleModPSheaf ((f.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F) :=
  let ⟨M, hfin, ⟨i⟩⟩ := hF
  ⟨M, hfin, ⟨(f.smallEtalePullback _).mapIso i ≪≫ smallEtalePullbackConstantIso f M⟩⟩

/-- `F` is a mod-`p` local system if finite constant on an étale neighborhood of each `x : X`. -/
@[expose] def IsLocalSystemEtaleModP (F : EtaleModPSheaf X p) : Prop :=
  ∀ x : X, ∃ (U : Scheme.{u}) (u : U ⟶ X), Etale u ∧ x ∈ Set.range u ∧
    IsFiniteConstantEtaleModPSheaf ((u.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F)

@[grind =] lemma isLocalSystemEtaleModP_iff (F : EtaleModPSheaf X p) :
    IsLocalSystemEtaleModP F ↔ ∀ x : X, ∃ (U : Scheme.{u}) (u : U ⟶ X),
      Etale u ∧ x ∈ Set.range u ∧
        IsFiniteConstantEtaleModPSheaf ((u.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F) :=
  Iff.rfl

/-- `IsLocalSystemEtaleModP` is invariant under isomorphism. -/
theorem IsLocalSystemEtaleModP.of_iso {F G : EtaleModPSheaf X p} (e : F ≅ G)
    (hF : IsLocalSystemEtaleModP F) : IsLocalSystemEtaleModP G := fun x ↦
  let ⟨U, u, hu, hx, hc⟩ := hF x
  ⟨U, u, hu, hx, hc.of_iso ((u.smallEtalePullback (ModuleCat.{u} (ZMod p))).mapIso e)⟩

/-- Every finite constant étale `ZMod p`-sheaf is an étale `ZMod p`-local system. -/
theorem IsFiniteConstantEtaleModPSheaf.isLocalSystem {F : EtaleModPSheaf X p}
    (hF : IsFiniteConstantEtaleModPSheaf F) : IsLocalSystemEtaleModP F := fun x ↦
  ⟨X, 𝟙 X, inferInstance, ⟨x, rfl⟩,
    hF.of_iso ((Hom.smallEtalePullbackIdIso X (ModuleCat.{u} (ZMod p))).app F).symm⟩

/-- Pulling back an étale `ZMod p`-local system along any morphism yields a local system. -/
theorem IsLocalSystemEtaleModP.pullback (f : X ⟶ Y) {F : EtaleModPSheaf Y p}
    (hF : IsLocalSystemEtaleModP F) :
    IsLocalSystemEtaleModP ((f.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F) := fun x ↦ by
  obtain ⟨U, u, hu, ⟨y, hy⟩, hconst⟩ := hF (f x); have : Etale u := hu
  obtain ⟨z, -, hzx⟩ := exists_preimage_of_isPullback (IsPullback.of_hasPullback u f) y x hy
  exact ⟨Limits.pullback u f, Limits.pullback.snd u f, inferInstance, ⟨z, hzx⟩,
    (hconst.pullback (Limits.pullback.fst u f)).of_iso
      (((Hom.smallEtalePullbackCompIso (Limits.pullback.fst u f) u _).app F).symm ≪≫
        eqToIso (by rw [Limits.pullback.condition]) ≪≫
        (Hom.smallEtalePullbackCompIso (Limits.pullback.snd u f) f _).app F)⟩

/-- `F` is constructible if `X` admits a finite cover by retrocompact (quasi-compact) locally
closed immersions `ι j : Z j ⟶ X` (automatically quasi-compact when `X` is Noetherian) on each
of which `ι j^* F` is a local system. -/
@[expose] def IsConstructibleEtaleModP (F : EtaleModPSheaf X p) : Prop :=
  ∃ (n : ℕ) (Z : Fin n → Scheme.{u}) (ι : ∀ j, Z j ⟶ X),
    (∀ j, IsImmersion (ι j)) ∧ (∀ j, QuasiCompact (ι j)) ∧
    (∀ x : X, ∃ j, x ∈ Set.range (ι j)) ∧
    ∀ j, IsLocalSystemEtaleModP (((ι j).smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F)

@[grind =] lemma isConstructibleEtaleModP_iff (F : EtaleModPSheaf X p) :
    IsConstructibleEtaleModP F ↔ ∃ (n : ℕ) (Z : Fin n → Scheme.{u}) (ι : ∀ j, Z j ⟶ X),
      (∀ j, IsImmersion (ι j)) ∧ (∀ j, QuasiCompact (ι j)) ∧
      (∀ x : X, ∃ j, x ∈ Set.range (ι j)) ∧
      ∀ j, IsLocalSystemEtaleModP (((ι j).smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F) :=
  Iff.rfl

/-- Constructibility of small étale `ZMod p`-sheaves is invariant under isomorphism. -/
theorem IsConstructibleEtaleModP.of_iso {F G : EtaleModPSheaf X p} (e : F ≅ G)
    (hF : IsConstructibleEtaleModP F) : IsConstructibleEtaleModP G :=
  let ⟨n, Z, ι, himm, hqc, hcov, hloc⟩ := hF
  ⟨n, Z, ι, himm, hqc, hcov, fun j ↦
    (hloc j).of_iso (((ι j).smallEtalePullback (ModuleCat.{u} (ZMod p))).mapIso e)⟩

/-- Every étale `ZMod p`-local system is constructible. -/
theorem IsLocalSystemEtaleModP.isConstructible {F : EtaleModPSheaf X p}
    (hF : IsLocalSystemEtaleModP F) : IsConstructibleEtaleModP F :=
  ⟨1, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun x ↦ ⟨0, ⟨x, rfl⟩⟩,
    fun _ ↦ hF.of_iso ((Hom.smallEtalePullbackIdIso X (ModuleCat.{u} (ZMod p))).app F).symm⟩

/-- `C ∈ DerivedCategory (EtaleModPSheaf X p)` is bounded constructible (`D^b_c`). -/
@[expose] def IsBoundedConstructibleEtaleModP (X : Scheme.{u}) (p : ℕ)
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)] (C : DerivedCategory (EtaleModPSheaf X p)) :
    Prop :=
  ∃ a b : ℤ, C.IsGE a ∧ C.IsLE b ∧
    ∀ i : ℤ, IsConstructibleEtaleModP
      ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).obj C)

@[grind =] lemma isBoundedConstructibleEtaleModP_iff (X : Scheme.{u}) (p : ℕ)
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)] (C : DerivedCategory (EtaleModPSheaf X p)) :
    IsBoundedConstructibleEtaleModP X p C ↔ ∃ a b : ℤ, C.IsGE a ∧ C.IsLE b ∧
      ∀ i : ℤ, IsConstructibleEtaleModP
        ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).obj C) := Iff.rfl

/-- Bounded constructibility is invariant under isomorphism in `DerivedCategory`. -/
theorem IsBoundedConstructibleEtaleModP.of_iso [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    {C D : DerivedCategory (EtaleModPSheaf X p)} (e : C ≅ D)
    (hC : IsBoundedConstructibleEtaleModP X p C) : IsBoundedConstructibleEtaleModP X p D :=
  let ⟨a, b, _, _, hH⟩ := hC
  ⟨a, b, DerivedCategory.TStructure.t.isGE_of_iso e a, DerivedCategory.TStructure.t.isLE_of_iso e b,
    fun i ↦ (hH i).of_iso ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).mapIso e)⟩

/-- Intrinsic BBDG characterization of intermediate extension `I = j_{!*}(F)` along `j : U ⟶ X`
for a perverse sheaf `F` in the heart `tU.heart` on `U`: `j^* I ≅ F` in `D(U_ét, ℤ/pℤ)`, and `I`
has neither nonzero subobjects nor nonzero quotients in `t.heart` supported outside `U` (killed by
`j^*`). -/
@[expose] def IsIntermediateExtPerverse {U X : Scheme.{u}} (j : U ⟶ X) (p : ℕ)
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)] [HasDerivedCategory.{w} (EtaleModPSheaf U p)]
    {t : _root_.CategoryTheory.Triangulated.TStructure (DerivedCategory (EtaleModPSheaf X p))}
    {tU : _root_.CategoryTheory.Triangulated.TStructure (DerivedCategory (EtaleModPSheaf U p))}
    (F : tU.heart.FullSubcategory) (I : t.heart.FullSubcategory) : Prop :=
  Nonempty (((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).mapDerivedCategory).obj I.obj ≅
      F.obj) ∧
    (∀ (S : t.heart.FullSubcategory) (m : S ⟶ I), Mono m →
      IsZero (((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).mapDerivedCategory).obj S.obj) →
        IsZero S) ∧
    (∀ (Q : t.heart.FullSubcategory) (e : I ⟶ Q), Epi e →
      IsZero (((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).mapDerivedCategory).obj Q.obj) →
        IsZero Q)

@[grind =] lemma isIntermediateExtPerverse_iff {U X : Scheme.{u}} (j : U ⟶ X) (p : ℕ)
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)] [HasDerivedCategory.{w} (EtaleModPSheaf U p)]
    {t : _root_.CategoryTheory.Triangulated.TStructure (DerivedCategory (EtaleModPSheaf X p))}
    {tU : _root_.CategoryTheory.Triangulated.TStructure (DerivedCategory (EtaleModPSheaf U p))}
    (F : tU.heart.FullSubcategory) (I : t.heart.FullSubcategory) :
    IsIntermediateExtPerverse j p F I ↔
      Nonempty (((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).mapDerivedCategory).obj I.obj ≅
        F.obj) ∧
      (∀ (S : t.heart.FullSubcategory) (m : S ⟶ I), Mono m →
        IsZero (((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).mapDerivedCategory).obj S.obj) →
          IsZero S) ∧
      (∀ (Q : t.heart.FullSubcategory) (e : I ⟶ Q), Epi e →
        IsZero (((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).mapDerivedCategory).obj Q.obj) →
          IsZero Q) := Iff.rfl

/-- Gabber's middle-perversity aisle `^p D^{\le 0}(X, ℤ/pℤ)`: `H^i(C) = 0` for `i > 0`, and
at nonzero geometric stalks `g^* H^i(C)`, `topologicalKrullDim (closure {x}) ≤ (-i).toNat`. -/
@[expose] def IsMiddlePerverseLE (X : Scheme.{u}) (p : ℕ)
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)] (C : DerivedCategory (EtaleModPSheaf X p)) :
    Prop :=
  (∀ i : ℤ, 0 < i →
      IsZero ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).obj C)) ∧
    ∀ (i : ℤ) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (g : Spec (.of Ω) ⟶ X),
      ¬ IsZero ((g.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj
          ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).obj C)) →
        ∀ x : X, x ∈ Set.range g →
          topologicalKrullDim (closure ({x} : Set X)) ≤ ((-i).toNat : WithBot ℕ∞)

@[grind =] lemma isMiddlePerverseLE_iff (X : Scheme.{u}) (p : ℕ)
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)] (C : DerivedCategory (EtaleModPSheaf X p)) :
    IsMiddlePerverseLE X p C ↔
      (∀ i : ℤ, 0 < i →
          IsZero ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).obj C)) ∧
        ∀ (i : ℤ) (Ω : Type u) [Field Ω] [IsSepClosed Ω] (g : Spec (.of Ω) ⟶ X),
          ¬ IsZero ((g.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj
              ((DerivedCategory.homologyFunctor (EtaleModPSheaf X p) i).obj C)) →
            ∀ x : X, x ∈ Set.range g →
              topologicalKrullDim (closure ({x} : Set X)) ≤ ((-i).toNat : WithBot ℕ∞) :=
  Iff.rfl

/-- Over `Spec k` for any field `k`, `^p D^{\le 0}` agrees with the standard aisle `D^{\le 0}`. -/
theorem isMiddlePerverseLE_spec_field_iff (k : Type u) [Field k] (p : ℕ)
    [HasDerivedCategory.{w} (EtaleModPSheaf (Spec (.of k)) p)]
    (C : DerivedCategory (EtaleModPSheaf (Spec (.of k)) p)) :
    IsMiddlePerverseLE (Spec (.of k)) p C ↔ DerivedCategory.TStructure.t.IsLE C 0 := by
  change _ ↔ C.IsLE 0; rw [isMiddlePerverseLE_iff, DerivedCategory.isLE_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i _ _ _ _ _ x _ ↦ ?_⟩⟩
  have : Subsingleton (closure ({x} : Set (Spec (.of k)))) := inferInstance
  exact (topologicalKrullDim_zero_of_discreteTopology _).trans (WithBot.coe_le_coe.mpr bot_le)

/-- Characterization of Gabber's middle-perverse `t`-structure on `D(X_ét, ℤ/pℤ)`. -/
structure IsGabberPerverseTStructure (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]
    [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
    (t : _root_.CategoryTheory.Triangulated.TStructure
      (DerivedCategory (EtaleModPSheaf X p))) : Prop where
  /-- The `≤ 0` aisle `t.IsLE C 0` is characterized by the middle-perverse support bound
  `IsMiddlePerverseLE`. -/
  isLE_zero_iff : ∀ C : DerivedCategory (EtaleModPSheaf X p),
    t.IsLE C 0 ↔ IsMiddlePerverseLE X p C
  /-- `t` is non-degenerate. -/
  isNonDegenerate : t.IsNonDegenerate
  /-- The perverse cohomology functors `t.heartCohomology i` preserve bounded constructible
  complexes. -/
  isBoundedConstructible_heartCohomology :
    ∀ (i : ℤ) {C : DerivedCategory (EtaleModPSheaf X p)},
      IsBoundedConstructibleEtaleModP X p C →
        IsBoundedConstructibleEtaleModP X p ((t.heartCohomology i).obj C).obj
  /-- Every bounded constructible object in `t.heart` is Artinian and Noetherian. -/
  isArtinianNoetherian_of_isBoundedConstructible :
    ∀ {A : t.heart.FullSubcategory}, IsBoundedConstructibleEtaleModP X p A.obj →
      PaperLib.CategoryTheory.IsArtinianNoetherianObject A
  /-- Bounded constructible objects in `t.heart` are closed under subquotients in `t.heart`. -/
  isBoundedConstructible_subquotient :
    ∀ {A B : t.heart.FullSubcategory}, IsBoundedConstructibleEtaleModP X p B.obj →
      PaperLib.CategoryTheory.IsSubquotient A B → IsBoundedConstructibleEtaleModP X p A.obj
  /-- Intermediate extensions of bounded constructible perverse sheaves along open immersions
  exist and preserve bounded constructibility. -/
  exists_intermediateExt :
    ∀ {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
      [HasDerivedCategory.{w} (EtaleModPSheaf U p)]
      (tU : _root_.CategoryTheory.Triangulated.TStructure (DerivedCategory (EtaleModPSheaf U p))),
      (∀ C : DerivedCategory (EtaleModPSheaf U p), tU.IsLE C 0 ↔ IsMiddlePerverseLE U p C) →
      ∀ F : tU.heart.FullSubcategory,
        IsBoundedConstructibleEtaleModP U p F.obj →
          ∃ I : t.heart.FullSubcategory,
            IsBoundedConstructibleEtaleModP X p I.obj ∧ IsIntermediateExtPerverse j p F I
namespace IsGabberPerverseTStructure
variable [Fact p.Prime] [HasDerivedCategory.{w} (EtaleModPSheaf X p)]
  {t₁ t₂ : _root_.CategoryTheory.Triangulated.TStructure (DerivedCategory (EtaleModPSheaf X p))}
/-- **Uniqueness of `≤ n` aisles** for Gabber's perverse `t`-structure. -/
theorem isLE_iff_of_isGabberPerverseTStructure (h₁ : IsGabberPerverseTStructure X p t₁)
    (h₂ : IsGabberPerverseTStructure X p t₂)
    (C : DerivedCategory (EtaleModPSheaf X p)) (n : ℤ) : t₁.IsLE C n ↔ t₂.IsLE C n := by
  rw [← t₁.isLE_shift_iff C n n 0 (add_zero n), ← t₂.isLE_shift_iff C n n 0 (add_zero n),
    h₁.isLE_zero_iff, h₂.isLE_zero_iff]

/-- **Uniqueness of `≥ n` co-aisles** for Gabber's perverse `t`-structure. -/
theorem isGE_iff_of_isGabberPerverseTStructure (h₁ : IsGabberPerverseTStructure X p t₁)
    (h₂ : IsGabberPerverseTStructure X p t₂)
    (C : DerivedCategory (EtaleModPSheaf X p)) (n : ℤ) : t₁.IsGE C n ↔ t₂.IsGE C n := by
  rw [t₁.isGE_iff_orthogonal (n - 1) n (sub_add_cancel n 1),
    t₂.isGE_iff_orthogonal (n - 1) n (sub_add_cancel n 1)]
  exact forall_congr' fun B ↦ forall_congr' fun _ ↦
    imp_congr_left (isLE_iff_of_isGabberPerverseTStructure h₁ h₂ B (n - 1))

/-- **Uniqueness of the perverse heart** for Gabber's perverse `t`-structure. -/
theorem mem_heart_iff_of_isGabberPerverseTStructure (h₁ : IsGabberPerverseTStructure X p t₁)
    (h₂ : IsGabberPerverseTStructure X p t₂) (C : DerivedCategory (EtaleModPSheaf X p)) :
    t₁.heart C ↔ t₂.heart C := by
  rw [t₁.mem_heart_iff, t₂.mem_heart_iff, isLE_iff_of_isGabberPerverseTStructure h₁ h₂ C 0,
    isGE_iff_of_isGabberPerverseTStructure h₁ h₂ C 0]
end IsGabberPerverseTStructure
end EtaleModPPredicates

/-! ### 4. Topological Invariance and Open-Dense Local-System Constancy -/
namespace Hom
/-- **Grothendieck topological invariance of the small étale site**: for any universal
homeomorphism `f : X ⟶ Y`, the base-change functor `f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale`
is essentially surjective. -/
theorem essSurj_smallEtaleBaseChange_of_isUniversalHomeomorphism
    {X Y : Scheme.{u}} (f : X ⟶ Y) [TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism f] :
    f.smallEtaleBaseChange.EssSurj :=
  f.essSurj_smallEtaleBaseChange_of_isUniversalHomeomorphism_proof
end Hom
/-- **Open-dense étale local-system constancy on integral normal schemes**: on an integral normal
scheme `X`, an étale `ZMod p`-local system `F` whose pullback along a nonempty open immersion
`j : U ⟶ X` is constant is itself constant on `X`. -/
theorem isConstantEtaleModPSheaf_of_isOpenImmersion_normal
    {U X : Scheme.{u}} (j : U ⟶ X) [IsIntegral X] [TauCeti.AlgebraicGeometry.IsNormalScheme X]
    [IsOpenImmersion j] [Nonempty U] {p : ℕ} (F : EtaleModPSheaf X p)
    (hloc : IsLocalSystemEtaleModP F)
    (hconst : IsConstantEtaleModPSheaf ((j.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F)) :
    IsConstantEtaleModPSheaf F :=
  exists_iso_constantSheaf_of_isOpenImmersion_normal j F
    (fun x ↦
      let ⟨W, u, hu, hx, M, _, hM⟩ := hloc x
      ⟨W, u, hu, hx, M, hM⟩)
    hconst

/-! ### 5. Equivalences, Cohomology Bijections, and Iterated Constancy -/
namespace Hom
section UniversalHomeomorphismCorollaries
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism f]
/-- Along any universal homeomorphism `f : X ⟶ Y`, `f.smallEtaleBaseChange` is an equivalence. -/
theorem isEquivalence_smallEtaleBaseChange_of_isUniversalHomeomorphism :
    f.smallEtaleBaseChange.IsEquivalence :=
  let _ := essSurj_smallEtaleBaseChange_of_isUniversalHomeomorphism f; {}

/-- Along any universal homeomorphism `f`, `f.smallEtalePushforward A` is an equivalence. -/
theorem isEquivalence_smallEtalePushforward_of_isUniversalHomeomorphism
    (A : Type u') [Category.{v} A] : (f.smallEtalePushforward A).IsEquivalence := by
  have := isEquivalence_smallEtaleBaseChange_of_isUniversalHomeomorphism f
  let e : Y.Etale ≌ X.Etale := f.smallEtaleBaseChange.asEquivalence
  have : e.symm.inverse.IsDenseSubsite Y.smallEtaleTopology X.smallEtaleTopology :=
    { functorPushforward_mem_iff := f.functorPushforward_smallEtaleBaseChange_mem_iff }
  exact Functor.isEquivalence_of_iso (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    ext; exact (Category.comp_id _).trans (Category.id_comp _).symm :
    (e.symm.sheafCongr X.smallEtaleTopology Y.smallEtaleTopology A).functor ≅
      f.smallEtalePushforward A)

/-- Along any universal homeomorphism `f`, `f.smallEtalePullback A` is an equivalence. -/
theorem isEquivalence_smallEtalePullback_of_isUniversalHomeomorphism
    (A : Type u') [Category.{v} A] [(f.smallEtalePushforward A).IsRightAdjoint] :
    (f.smallEtalePullback A).IsEquivalence :=
  let _ := isEquivalence_smallEtalePushforward_of_isUniversalHomeomorphism f A
  (f.smallEtaleAdjunction A).toEquivalence.isEquivalence_functor

/-- Along any universal homeomorphism `f`, `f.smallEtaleLerayEdge F n` is bijective. -/
theorem bijective_smallEtaleLerayEdge_of_isUniversalHomeomorphism
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (f.smallEtaleLerayEdge F n) :=
  let _ := isEquivalence_smallEtalePushforward_of_isUniversalHomeomorphism f AddCommGrpCat.{u}
  let _ : (f.smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction
      (f.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence.symm.toAdjunction
  Sheaf.H.lerayEdge_bijective (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison F n

/-- Along any universal homeomorphism `f`, `f.smallEtaleCohomologyPullback G n` is bijective. -/
theorem bijective_smallEtaleCohomologyPullback_of_isUniversalHomeomorphism
    (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (f.smallEtaleCohomologyPullback G n) := by
  have := isEquivalence_smallEtalePushforward_of_isUniversalHomeomorphism f AddCommGrpCat.{u}
  let η := (f.smallEtaleAdjunction AddCommGrpCat.{u}).toEquivalence.unitIso.app G
  have hη : Function.Bijective
      (Sheaf.H.map ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) n) :=
    (Equiv.mk (Sheaf.H.map η.hom n) (Sheaf.H.map η.inv n)
      (fun x ↦ by rw [← Sheaf.H.map_comp_apply, η.hom_inv_id, Sheaf.H.map_id_apply])
      (fun y ↦ by rw [← Sheaf.H.map_comp_apply, η.inv_hom_id, Sheaf.H.map_id_apply])).bijective
  have hcomp : ⇑(f.smallEtaleCohomologyPullback G n) =
      ⇑(f.smallEtaleLerayEdge ((f.smallEtalePullback AddCommGrpCat.{u}).obj G) n) ∘
        ⇑(Sheaf.H.map ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app G) n) :=
    funext fun x ↦ (f.smallEtaleLerayEdge_unit_apply G n x).symm
  rw [hcomp]; exact (bijective_smallEtaleLerayEdge_of_isUniversalHomeomorphism f _ n).comp hη
end UniversalHomeomorphismCorollaries
end Hom
/-- Iterated open-dense local-system constancy along `V ⟶ U ⟶ X` on integral normal schemes. -/
theorem isConstantEtaleModPSheaf_of_comp_isOpenImmersion_normal
    {V U X : Scheme.{u}} (j₁ : V ⟶ U) (j₂ : U ⟶ X) [IsIntegral X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    [Nonempty V] {p : ℕ} (F : EtaleModPSheaf X p) (hloc : IsLocalSystemEtaleModP F)
    (hconst : IsConstantEtaleModPSheaf
      ((_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullback (j₁ ≫ j₂)
        (ModuleCat.{u} (ZMod p))).obj F)) :
    IsConstantEtaleModPSheaf F :=
  let _ : Nonempty U := Nonempty.map j₁ inferInstance
  let _ : IsIntegral U := isIntegral_of_isOpenImmersion j₂
  let _ := TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion j₂
  isConstantEtaleModPSheaf_of_isOpenImmersion_normal j₂ F hloc
    (isConstantEtaleModPSheaf_of_isOpenImmersion_normal j₁ _ (hloc.pullback j₂)
      (hconst.of_iso ((Hom.smallEtalePullbackCompIso j₁ j₂ (ModuleCat.{u} (ZMod p))).app F)))

/-! ### 6. Base-Case Witnesses and Hypothesis-Sharpness Counterexamples -/
namespace Hom
/-- **Topological invariance base case 1**: along any iso `f`, `f.smallEtaleBaseChange` is
`EssSurj`. -/
theorem essSurj_smallEtaleBaseChange_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    f.smallEtaleBaseChange.EssSurj where
  mem_essImage U := ⟨(inv f).smallEtaleBaseChange.obj U,
    ⟨(_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp f (inv f)).symm.app U ≪≫
      eqToIso (by rw [IsIso.hom_inv_id]) ≪≫
      (_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeId X).app U⟩⟩

/-- **Topological invariance base case 2**: thickenings induce bijections on étale cohomology. -/
theorem bijective_smallEtaleCohomology_of_isThickening {X₀ X : Scheme.{u}} (i : X₀ ⟶ X)
    [TauCeti.AlgebraicGeometry.IsThickening i] (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (F : Sheaf X₀.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Function.Bijective (i.smallEtaleCohomologyPullback G n) ∧
      Function.Bijective (i.smallEtaleLerayEdge F n) :=
  ⟨i.bijective_smallEtaleCohomologyPullback G n, i.bijective_smallEtaleLerayEdge F n⟩

/-- **Proper base change base case 1**: proper base change for `f = 𝟙 X`, `f' = 𝟙 Y'`. -/
theorem etale_properBaseChange_id {Y' X : Scheme.{u}} (g : Y' ⟶ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Nonempty ((g.smallEtalePullback AddCommGrpCat.{u}).obj
        ((_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleHigherDirectImage (𝟙 X) q).obj F) ≅
      (_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleHigherDirectImage (𝟙 Y') q).obj
        ((g.smallEtalePullback AddCommGrpCat.{u}).obj F)) := by
  have : (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward
      (𝟙 X) AddCommGrpCat.{u}).IsEquivalence :=
    Functor.isEquivalence_of_iso (smallEtalePushforwardIdIso X AddCommGrpCat.{u}).symm
  have : (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward
      (𝟙 Y') AddCommGrpCat.{u}).IsEquivalence :=
    Functor.isEquivalence_of_iso (smallEtalePushforwardIdIso Y' AddCommGrpCat.{u}).symm
  cases q with
  | zero => exact ⟨(g.smallEtalePullback _).mapIso
      (((_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange
            (𝟙 X)).sheafHigherDirectImageZeroIso
          AddCommGrpCat.{u} X.smallEtaleTopology X.smallEtaleTopology).app F ≪≫
        (smallEtalePushforwardIdIso X _).app F) ≪≫
      (((_root_.AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChange
            (𝟙 Y')).sheafHigherDirectImageZeroIso
          AddCommGrpCat.{u} Y'.smallEtaleTopology Y'.smallEtaleTopology).app _ ≪≫
        (smallEtalePushforwardIdIso Y' _).app _).symm⟩
  | succ k =>
    have : (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward
        (𝟙 X) AddCommGrpCat.{u}).PreservesHomology :=
      Functor.preservesHomology_of_preservesEpis_and_kernels _
    have : (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward
        (𝟙 Y') AddCommGrpCat.{u}).PreservesHomology :=
      Functor.preservesHomology_of_preservesEpis_and_kernels _
    exact ⟨((g.smallEtalePullback AddCommGrpCat.{u}).map_isZero
        (Functor.isZero_rightDerived_succ
          (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward
            (𝟙 X) AddCommGrpCat.{u}) F k)).iso
      (Functor.isZero_rightDerived_succ
        (_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePushforward
          (𝟙 Y') AddCommGrpCat.{u}) _ k)⟩

/-- **Proper base change base case 2**: proper base change for identity base change `g = 𝟙 Y`. -/
theorem etale_properBaseChange_id_base {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Nonempty ((_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullback (𝟙 Y) AddCommGrpCat.{u}).obj
        ((f.smallEtaleHigherDirectImage q).obj F) ≅
      (f.smallEtaleHigherDirectImage q).obj
        ((_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullback (𝟙 X) AddCommGrpCat.{u}).obj
          F)) :=
  ⟨(smallEtalePullbackIdIso Y AddCommGrpCat.{u}).app _ ≪≫
    (f.smallEtaleHigherDirectImage q).mapIso
      ((smallEtalePullbackIdIso X AddCommGrpCat.{u}).app F).symm⟩
end Hom
/-- **Open-dense constancy base case 1**: pullback along `𝟙 X` reflects constancy. -/
theorem isConstantEtaleModPSheaf_of_id_pullback {X : Scheme.{u}} {p : ℕ} (F : EtaleModPSheaf X p)
    (h : IsConstantEtaleModPSheaf
      ((_root_.AlgebraicGeometry.Scheme.Hom.smallEtalePullback (𝟙 X)
        (ModuleCat.{u} (ZMod p))).obj F)) :
    IsConstantEtaleModPSheaf F :=
  h.of_iso ((Hom.smallEtalePullbackIdIso X (ModuleCat.{u} (ZMod p))).app F)

/-- **Open-dense constancy base case 2**: pullback along any scheme isomorphism reflects
constancy. -/
theorem isConstantEtaleModPSheaf_of_isIso_pullback {U X : Scheme.{u}} (f : U ⟶ X) [IsIso f]
    {p : ℕ} (F : EtaleModPSheaf X p)
    (h : IsConstantEtaleModPSheaf ((f.smallEtalePullback (ModuleCat.{u} (ZMod p))).obj F)) :
    IsConstantEtaleModPSheaf F :=
  (h.pullback (inv f)).of_iso
    ((Hom.smallEtalePullbackCompIso (inv f) f (ModuleCat.{u} (ZMod p))).symm.app F ≪≫
      eqToIso (by rw [IsIso.inv_hom_id]) ≪≫
      (Hom.smallEtalePullbackIdIso X (ModuleCat.{u} (ZMod p))).app F)

/-- **Artin–Schreier base case**: `H^{n+1}(Spec Ω, ℤ/pℤ) = 0` for `Ω` separably closed. -/
theorem subsingleton_H_succ_smallEtaleZMod_spec_sepClosed (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (p : ℕ) (n : ℕ) : Subsingleton (((Spec (.of Ω)).smallEtaleZMod p).H (n + 1)) :=
  subsingleton_H_succ_smallEtaleZMod_of_isSepClosed Ω p n

/-- **Artin–Schreier sharpness**: on `Spec (ZMod p)`, `F - id` is not surjective and
`H^1(Spec (ZMod p), ℤ/pℤ)` is nontrivial. -/
theorem not_surjective_artinSchreierGlobalEndo_spec_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Function.Surjective
        ((Spec (.of (ZMod p))).artinSchreierGlobalEndo p (natCast_p_spec_zmod_eq_zero p)) ∧
      Nontrivial (((Spec (.of (ZMod p))).smallEtaleZMod p).H 1) := by
  refine ⟨fun hsurj ↦ ?_, nontrivial_H1_smallEtaleZMod_spec_zmod p⟩
  obtain ⟨b, hb⟩ := hsurj 1
  rw [_root_.AlgebraicGeometry.Scheme.artinSchreierGlobalEndo_apply] at hb
  exact artinSchreierDelta_one_spec_zmod_ne_zero p
    ((artinSchreierDelta_eq_zero_iff (Spec (.of (ZMod p))) p
      (natCast_p_spec_zmod_eq_zero p) 1).mpr ⟨b, hb⟩)

/-- The finite étale twofold cover `Spec (ZMod p × ZMod p) ⟶ Spec (ZMod p)`. -/
@[expose] def specZModProdToSpecZMod (p : ℕ) :
    Spec (.of (ZMod p × ZMod p)) ⟶ Spec (.of (ZMod p)) :=
  Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id (ZMod p)) (RingHom.id (ZMod p))))

theorem specZModProdToSpecZMod_def (p : ℕ) : specZModProdToSpecZMod p =
    Spec.map (CommRingCat.ofHom (RingHom.prod (RingHom.id (ZMod p)) (RingHom.id (ZMod p)))) := rfl

private abbrev specZModProdFst (p : ℕ) : Spec (.of (ZMod p)) ⟶ Spec (.of (ZMod p × ZMod p)) :=
  Spec.map (CommRingCat.ofHom (RingHom.fst (ZMod p) (ZMod p)))

private abbrev specZModProdSnd (p : ℕ) : Spec (.of (ZMod p)) ⟶ Spec (.of (ZMod p × ZMod p)) :=
  Spec.map (CommRingCat.ofHom (RingHom.snd (ZMod p) (ZMod p)))

private lemma isOpenImmersion_specZModProdFst (p : ℕ) : IsOpenImmersion (specZModProdFst p) :=
  let _ := (RingHom.fst (ZMod p) (ZMod p)).toAlgebra
  IsOpenImmersion.of_isLocalization ((1, 0) : ZMod p × ZMod p)

private lemma isOpenImmersion_specZModProdSnd (p : ℕ) : IsOpenImmersion (specZModProdSnd p) :=
  let _ := (RingHom.snd (ZMod p) (ZMod p)).toAlgebra
  IsOpenImmersion.of_isLocalization ((0, 1) : ZMod p × ZMod p)

private def specZModProdPt₁ (p : ℕ) [Fact p.Prime] : Spec (.of (ZMod p × ZMod p)) :=
  specZModProdFst p (Classical.arbitrary _)

private def specZModProdPt₂ (p : ℕ) [Fact p.Prime] : Spec (.of (ZMod p × ZMod p)) :=
  specZModProdSnd p (Classical.arbitrary _)

private lemma specZModProdPt₁_ne_pt₂ (p : ℕ) [Fact p.Prime] :
    specZModProdPt₁ p ≠ specZModProdPt₂ p := fun h ↦ by
  let x₀ : Spec (.of (ZMod p)) := Classical.arbitrary _
  have hmem₁ : ((0, 1) : ZMod p × ZMod p) ∈ (specZModProdPt₁ p).asIdeal := x₀.asIdeal.zero_mem
  have hmem : ((0, 1) : ZMod p × ZMod p) ∈ (specZModProdPt₂ p).asIdeal := h ▸ hmem₁
  exact x₀.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)

private lemma specZModProd_basicOpen_compl (p : ℕ) :
    ((PrimeSpectrum.basicOpen ((1, 0) : ZMod p × ZMod p)).1 :
        Set (PrimeSpectrum (ZMod p × ZMod p)))ᶜ =
      (PrimeSpectrum.basicOpen ((0, 1) : ZMod p × ZMod p)).1 := by
  ext q; change ¬ ((1, 0) ∉ q.asIdeal) ↔ (0, 1) ∉ q.asIdeal; rw [not_not]
  exact ⟨fun h10 h01 ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      (by simpa using q.asIdeal.add_mem h10 h01 : ((1, 1) : ZMod p × ZMod p) ∈ q.asIdeal)
      isUnit_one),
    fun h01 ↦ (q.isPrime.mem_or_mem (by
      rw [Prod.mk_mul_mk, mul_zero, zero_mul]; exact q.asIdeal.zero_mem)).resolve_right h01⟩

/-- **Topological invariance sharpness**: `specZModProdToSpecZMod p` is not a universal
homeomorphism. -/
theorem not_isUniversalHomeomorphism_specZModProdToSpecZMod (p : ℕ) [Fact p.Prime] :
    ¬ TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism (specZModProdToSpecZMod p) := fun h ↦
  let _ : Subsingleton (Spec (.of (ZMod p))) := inferInstance
  specZModProdPt₁_ne_pt₂ p (h.isHomeomorph.injective (Subsingleton.elim _ _))

/-- **Topological invariance sharpness**: `smallEtaleBaseChange` along
`specZModProdToSpecZMod p` is not essentially surjective. -/
theorem not_essSurj_smallEtaleBaseChange_specZModProdToSpecZMod (p : ℕ) [Fact p.Prime] :
    ¬ (specZModProdToSpecZMod p).smallEtaleBaseChange.EssSurj := fun hess ↦ by
  have := isOpenImmersion_specZModProdFst p
  obtain ⟨V, ⟨e⟩⟩ := hess.mem_essImage (Etale.mk (specZModProdFst p))
  let eV := Comma.leftIso ((specZModProdToSpecZMod p).smallEtaleBaseChangeCompForgetIso.app V)
  let v : V.left := Limits.pullback.fst ((Etale.forget _).obj V).hom (specZModProdToSpecZMod p)
    (eV.hom (e.inv.left (Classical.arbitrary (Spec (.of (ZMod p))))))
  have : Subsingleton (Spec (.of (ZMod p))) := inferInstance
  obtain ⟨z, -, hz₂⟩ := exists_preimage_of_isPullback
    (IsPullback.of_hasPullback ((Etale.forget _).obj V).hom (specZModProdToSpecZMod p))
    v (specZModProdPt₂ p) (Subsingleton.elim _ _)
  have hsnd : ((Etale.forget _).obj ((specZModProdToSpecZMod p).smallEtaleBaseChange.obj V)).hom =
      eV.hom ≫ Limits.pullback.snd ((Etale.forget _).obj V).hom (specZModProdToSpecZMod p) :=
    (_root_.CategoryTheory.Over.w
      ((specZModProdToSpecZMod p).smallEtaleBaseChangeCompForgetIso.hom.app V)).symm
  let x : Spec (.of (ZMod p)) := ((Etale.forget _).map e.hom).left (eV.inv z)
  have heq : specZModProdFst p x = specZModProdPt₂ p := by
    change (((Etale.forget _).map e.hom).left ≫
        ((Etale.forget _).obj (Etale.mk (specZModProdFst p))).hom) (eV.inv z) = _
    have hcancel : eV.hom (eV.inv z) = z := by
      rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, eV.inv_hom_id]; rfl
    rw [_root_.CategoryTheory.Over.w ((Etale.forget _).map e.hom), hsnd,
      _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, hcancel, hz₂]
  exact specZModProdPt₁_ne_pt₂ p
    (by rwa [Subsingleton.elim x (Classical.arbitrary (Spec (.of (ZMod p))))] at heq)

/-- **Topological invariance sharpness**: `H^0(Spec 𝔽_p, ℤ/pℤ) →+ H^0(Spec(𝔽_p × 𝔽_p), ℤ/pℤ)`
is not surjective. -/
theorem not_surjective_locallyConstant_comap_specZModProdToSpecZMod (p : ℕ) [Fact p.Prime] :
    ¬ Function.Surjective
        (LocallyConstant.comapAddMonoidHom (specZModProdToSpecZMod p).base.hom :
          LocallyConstant (Spec (.of (ZMod p))) (ZMod p) →+
            LocallyConstant (Spec (.of (ZMod p × ZMod p))) (ZMod p)) := by
  classical
  intro hsurj
  let U : Set (Spec (.of (ZMod p × ZMod p))) :=
    (PrimeSpectrum.basicOpen ((1, 0) : ZMod p × ZMod p)).1
  have hcl : IsClopen U :=
    ⟨by rw [← isOpen_compl_iff]
        exact (specZModProd_basicOpen_compl p).symm ▸ PrimeSpectrum.isOpen_basicOpen,
     PrimeSpectrum.isOpen_basicOpen⟩
  let c : LocallyConstant (Spec (.of (ZMod p × ZMod p))) (ZMod p) :=
    (LocallyConstant.ofIsClopen hcl).map (fun i : Fin 2 ↦ (i.val : ZMod p))
  obtain ⟨d, hd⟩ := hsurj c
  have hmem : specZModProdPt₁ p ∈ U := fun h ↦
    (Classical.arbitrary (Spec (.of (ZMod p)))).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  have hnot : specZModProdPt₂ p ∉ U := not_not.mpr (Ideal.zero_mem _)
  have : Subsingleton (Spec (.of (ZMod p))) := inferInstance
  have hcd : c (specZModProdPt₁ p) = c (specZModProdPt₂ p) := by
    rw [← hd]; exact congrArg d (Subsingleton.elim _ _)
  exact zero_ne_one ((by simp [c, LocallyConstant.ofIsClopen, hmem] : c (specZModProdPt₁ p) = 0)
    |>.symm.trans (hcd.trans (by simp [c, LocallyConstant.ofIsClopen, hnot])))

private lemma bot_mem_smallEtaleTopology_of_isEmpty {S : Scheme.{u}} (U : S.Etale)
    [IsEmpty U.left] : ⊥ ∈ S.smallEtaleTopology U := by
  have hbot : (⊥ : Sieve U) = Sieve.ofArrows (fun i : PEmpty.{u + 1} ↦ i.elim)
      (fun i : PEmpty.{u + 1} ↦ i.elim) :=
    le_antisymm bot_le fun _ _ ⟨_, _, _, ⟨i⟩, _⟩ ↦ i.elim
  rw [hbot, ofArrows_mem_smallEtaleTopology_iff]; ext x; exact IsEmpty.elim ‹_› x

private lemma isZero_of_id_eq_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X : C} (h : 𝟙 X = 0) : IsZero X :=
  ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by rw [← Category.id_comp f, h, zero_comp]; rfl⟩⟩,
   fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by rw [← Category.comp_id f, h, comp_zero]; rfl⟩⟩⟩

private lemma isZero_sheaf_of_forall_isTerminal {S : Scheme.{u}} {A : Type u'} [Category.{v} A]
    [HasZeroObject A] [HasZeroObject (Sheaf S.smallEtaleTopology A)]
    (F : Sheaf S.smallEtaleTopology A) (h : ∀ U : S.Etale, IsTerminal (F.obj.obj (op U))) :
    IsZero F :=
  (Limits.isZero_zero _).of_iso <| (IsTerminal.isTerminalOfObj (sheafToPresheaf _ _) _
    (Functor.isTerminal fun U ↦ h U.unop)).uniqueUpToIso (Limits.isZero_zero _).isTerminal

private def smallEtaleZModPushforwardMap {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) :
    Y.smallEtaleZMod p ⟶ (f.smallEtalePushforward AddCommGrpCat.{u}).obj (X.smallEtaleZMod p) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom <| LocallyConstant.comapAddMonoidHom
       ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
         Limits.pullback.fst ((Etale.forget Y).obj U.unop).hom f).base.hom
     naturality := fun {U V} h ↦ by
       have hnat : ((Etale.forget X).map (f.smallEtaleBaseChange.map h.unop)).left ≫
           (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom =
           (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V.unop)).hom ≫
             ((_root_.CategoryTheory.Over.pullback f).map ((Etale.forget Y).map h.unop)).left :=
         congrArg CommaMorphism.left (f.smallEtaleBaseChangeCompForgetIso.hom.naturality h.unop)
       have hl :
           ((_root_.CategoryTheory.Over.pullback f).map ((Etale.forget Y).map h.unop)).left ≫
             Limits.pullback.fst ((Etale.forget Y).obj U.unop).hom f =
           Limits.pullback.fst ((Etale.forget Y).obj V.unop).hom f ≫
             ((Etale.forget Y).map h.unop).left := Limits.pullback.lift_fst _ _ _
       have hcomm : ((Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app V.unop)).hom ≫
           Limits.pullback.fst ((Etale.forget Y).obj V.unop).hom f) ≫
             ((Etale.forget Y).map h.unop).left =
           ((Etale.forget X).map (f.smallEtaleBaseChange.map h.unop)).left ≫
             (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)).hom ≫
             Limits.pullback.fst ((Etale.forget Y).obj U.unop).hom f := by
         rw [Category.assoc, ← hl, ← Category.assoc, ← hnat, Category.assoc]
       ext (c : LocallyConstant U.unop.left (ZMod p))
       exact LocallyConstant.ext fun x ↦ congrArg c (congrArg (fun k ↦ k x) hcomm) }⟩

/-- **Proper base change sharpness**: removing `[IsProper f]` breaks degree-`0` étale proper base
change for `f : Spec(𝔽_p[X, X⁻¹]) ⟶ Spec(𝔽_p[X])` pulled back along `X = 0`. -/
theorem not_etale_properBaseChange_localizationAway_X (p : ℕ) [Fact p.Prime] :
    let R := Polynomial (ZMod p)
    let S := Localization.Away (Polynomial.X : R)
    let Y : Scheme.{0} := Spec (.of R)
    let X : Scheme.{0} := Spec (.of S)
    let f : X ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap R S))
    let g : Spec (.of (ZMod p)) ⟶ Y :=
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ZMod p)))
    ¬ IsProper f ∧ IsEmpty ↥(Limits.pullback f g) ∧
      ¬ Nonempty ((g.smallEtalePullback AddCommGrpCat.{0}).obj
          ((f.smallEtaleHigherDirectImage 0).obj (X.smallEtaleZMod p)) ≅
        ((Limits.pullback.snd f g).smallEtaleHigherDirectImage 0).obj
          (((Limits.pullback.fst f g).smallEtalePullback AddCommGrpCat.{0}).obj
            (X.smallEtaleZMod p))) := by
  let R := Polynomial (ZMod p); let S := Localization.Away (Polynomial.X : R)
  let Y : Scheme.{0} := Spec (.of R); let X : Scheme.{0} := Spec (.of S)
  let f : X ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let g : Spec (.of (ZMod p)) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ZMod p)))
  have hle : Submonoid.powers (Polynomial.X : R) ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hle
  have hnot_mem : ∀ x : X, (Polynomial.X : R) ∉ (f x).asIdeal := fun x hx ↦
    x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (IsLocalization.Away.algebraMap_isUnit _))
  have hmem_g : ∀ z : Spec (.of (ZMod p)), (Polynomial.X : R) ∈ (g z).asIdeal := fun z ↦ by
    change Polynomial.evalRingHom (0 : ZMod p) Polynomial.X ∈ z.asIdeal; simp
  have hnotProp : ¬ IsProper f := fun hprop ↦ by
    let ηX : X := ⟨⊥, Ideal.isPrime_bot⟩
    have hηY : (f ηX).asIdeal = ⊥ := eq_bot_iff.mpr fun r hr ↦
      IsLocalization.injective S hle <| (Ideal.mem_bot.mp hr).trans (map_zero _).symm
    obtain ⟨x, hx⟩ := f.isClosedMap.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨ηX, rfl⟩)
      ((PrimeSpectrum.le_iff_specializes (f ηX) (g (Classical.arbitrary _))).mp
        (show (f ηX).asIdeal ≤ _ by rw [hηY]; exact bot_le)).mem_closure
    exact hnot_mem x (hx.symm ▸ hmem_g _)
  have hempty : IsEmpty ↥(Limits.pullback f g) :=
    ⟨fun z ↦ hnot_mem (Limits.pullback.fst f g z) <| by
      have h := congrArg (fun k ↦ k z) (Limits.pullback.condition (f := f) (g := g))
      rw [_root_.AlgebraicGeometry.Scheme.Hom.comp_apply,
        _root_.AlgebraicGeometry.Scheme.Hom.comp_apply] at h
      rw [h]; exact hmem_g _⟩
  refine ⟨hnotProp, hempty, fun ⟨iso⟩ ↦ ?_⟩
  let f' := Limits.pullback.snd f g; let g' := Limits.pullback.fst f g
  have hZ_rhs : IsZero ((f'.smallEtaleHigherDirectImage 0).obj
      ((g'.smallEtalePullback AddCommGrpCat.{0}).obj (X.smallEtaleZMod p))) :=
    IsZero.of_iso (isZero_sheaf_of_forall_isTerminal _ fun V ↦
      let V' := f'.smallEtaleBaseChange.obj V
      have : IsEmpty V'.left := Function.isEmpty ((Etale.forget _).obj V').hom
      Sheaf.isTerminalOfBotCover _ V' (bot_mem_smallEtaleTopology_of_isEmpty V'))
      ((f'.smallEtaleBaseChange.sheafHigherDirectImageZeroIso AddCommGrpCat.{0}
        (Spec (.of (ZMod p))).smallEtaleTopology (Limits.pullback f g).smallEtaleTopology).app _)
  have hZ_lhs : IsZero ((g.smallEtalePullback AddCommGrpCat.{0}).obj
      ((f.smallEtalePushforward AddCommGrpCat.{0}).obj (X.smallEtaleZMod p))) :=
    hZ_rhs.of_iso <| (g.smallEtalePullback AddCommGrpCat.{0}).mapIso
      ((f.smallEtaleBaseChange.sheafHigherDirectImageZeroIso AddCommGrpCat.{0}
        Y.smallEtaleTopology X.smallEtaleTopology).symm.app _) ≪≫ iso
  let α := smallEtaleZModPushforwardMap f p
  have : Mono α := by
    have : ∀ U, Mono (α.hom.app U) := fun U ↦
      (AddCommGrpCat.mono_iff_injective _).mpr fun
        (c₁ c₂ : LocallyConstant U.unop.left (ZMod p)) hEq ↦ by
          by_contra hne
          obtain ⟨w, hw⟩ : ∃ w, c₁ w ≠ c₂ w := by
            by_contra hall
            exact hne (LocallyConstant.ext fun x ↦ not_not.mp (not_exists.mp hall x))
          have : Etale ((Etale.forget Y).obj U.unop).hom := U.unop.prop
          have : IsOpenImmersion f := IsOpenImmersion.of_isLocalization (Polynomial.X : R)
          obtain ⟨_, -, ⟨w', ⟨hw'₁, hw'₂⟩, hUw'⟩, x, hfx⟩ :=
            PreirreducibleSpace.isPreirreducible_univ _ _
              (((Etale.forget Y).obj U.unop).hom.isOpenMap _
                ((c₁.isLocallyConstant {c₁ w}).inter (c₂.isLocallyConstant {c₂ w})))
              f.isOpenEmbedding.isOpen_range ⟨_, trivial, w, ⟨rfl, rfl⟩, rfl⟩
              ⟨_, trivial, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
          obtain ⟨z, hz₁, -⟩ := exists_preimage_of_isPullback
            (IsPullback.of_hasPullback ((Etale.forget Y).obj U.unop).hom f)
            w' x (hUw'.trans hfx.symm)
          let eU := Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app U.unop)
          have hval := congrArg (fun k : LocallyConstant _ _ ↦ k (eU.inv z)) hEq
          have hc : eU.hom (eU.inv z) = z := by
            rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, eU.inv_hom_id]; rfl
          change c₁ (Limits.pullback.fst ((Etale.forget Y).obj U.unop).hom f (eU.hom (eU.inv z))) =
            c₂ (Limits.pullback.fst ((Etale.forget Y).obj U.unop).hom f (eU.hom (eU.inv z))) at hval
          rw [hc, hz₁] at hval
          exact hw ((Set.mem_singleton_iff.mp hw'₁).symm.trans
            (hval.trans (Set.mem_singleton_iff.mp hw'₂)))
    exact (sheafToPresheaf _ _).mono_of_mono_map (NatTrans.mono_of_mono_app α.hom)
  have hZ_pull : IsZero ((g.smallEtalePullback AddCommGrpCat.{0}).obj (Y.smallEtaleZMod p)) :=
    isZero_of_id_eq_zero ((cancel_mono ((g.smallEtalePullback _).map α)).mp (hZ_lhs.eq_of_tgt _ _))
  have hβ0 : smallEtaleZModPushforwardMap g p = 0 :=
    ((g.smallEtaleAdjunction AddCommGrpCat.{0}).homEquiv _ _).symm.injective
      (hZ_pull.eq_of_src _ _)
  let T : Y.Etale := Etale.mk (𝟙 Y)
  obtain ⟨z, -, -⟩ := exists_preimage_of_isPullback
    (IsPullback.of_hasPullback ((Etale.forget Y).obj T).hom g)
    (g (Classical.arbitrary _)) (Classical.arbitrary _) rfl
  let z' := (Comma.leftIso (g.smallEtaleBaseChangeCompForgetIso.app T)).inv z
  have hev := congrArg (fun η ↦ η.hom.app (op T) (LocallyConstant.const _ (1 : ZMod p))) hβ0
  exact one_ne_zero (congrArg (fun k : LocallyConstant _ (ZMod p) ↦ k z') hev)

private def openImmersionEtalePush {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    U.Etale ⥤ X.Etale where
  obj V := have : Etale V.hom := V.prop; Etale.mk (V.hom ≫ j)
  map {V W} h := MorphismProperty.Over.Hom.mk (Over.homMk ((Etale.forget U).map h).left (by
    change ((Etale.forget U).map h).left ≫ ((Etale.forget U).obj W).hom ≫ j =
      ((Etale.forget U).obj V).hom ≫ j
    rw [← Category.assoc, _root_.CategoryTheory.Over.w ((Etale.forget U).map h)])) trivial

private lemma openImmersionEtalePush_faithful {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (openImmersionEtalePush j).Faithful := ⟨fun h ↦ (Etale.forget U).map_injective
  (by ext; exact congrArg (fun k ↦ ((Etale.forget X).map k).left) h)⟩

private lemma openImmersionEtalePush_full {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (openImmersionEtalePush j).Full := ⟨fun {V W} φ ↦
  ⟨MorphismProperty.Over.Hom.mk (Over.homMk ((Etale.forget X).map φ).left ((cancel_mono j).mp <|
      (Category.assoc _ _ _).trans (_root_.CategoryTheory.Over.w ((Etale.forget X).map φ) :
        ((Etale.forget X).map φ).left ≫ ((Etale.forget U).obj W).hom ≫ j = _))) trivial,
    (Etale.forget X).map_injective (by ext; rfl)⟩⟩

private def openImmersionEtaleAdj {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    openImmersionEtalePush j ⊣ j.smallEtaleBaseChange :=
  let A := _root_.CategoryTheory.Over.mapPullbackAdj j; let e := j.smallEtaleBaseChangeCompForgetIso
  Adjunction.mkOfHomEquiv
    { homEquiv := fun V W ↦ (Etale.forgetFullyFaithful X).homEquiv.trans <|
        (A.homEquiv ((Etale.forget U).obj V) ((Etale.forget X).obj W)).trans <|
        (Iso.homCongr (Iso.refl _) ((e.app W).symm : _ ≅ _)).trans <|
        (Etale.forgetFullyFaithful U).homEquiv.symm
      homEquiv_naturality_left_symm := fun {V' V W} f g ↦ (Etale.forget X).map_injective <| by
        change (A.homEquiv _ _).symm
            (((Etale.forget U).map f ≫ (Etale.forget U).map g) ≫ e.hom.app W) =
          (_root_.CategoryTheory.Over.map j).map ((Etale.forget U).map f) ≫
            (A.homEquiv _ _).symm ((Etale.forget U).map g ≫ e.hom.app W)
        rw [Category.assoc, A.homEquiv_naturality_left_symm]
      homEquiv_naturality_right := fun {V W W'} f g ↦ (Etale.forget U).map_injective <| by
        let f' : (_root_.CategoryTheory.Over.map j).obj ((Etale.forget U).obj V) ⟶
            (Etale.forget X).obj W := (Etale.forget X).map f
        change (A.homEquiv _ _) (f' ≫ (Etale.forget X).map g) ≫ e.inv.app W' =
          ((A.homEquiv _ _) f' ≫ e.inv.app W) ≫ (Etale.forget U).map (j.smallEtaleBaseChange.map g)
        rw [A.homEquiv_naturality_right f' ((Etale.forget X).map g), Category.assoc]
        exact congrArg (_ ≫ ·) (e.inv.naturality g) }

private lemma isContinuous_openImmersionEtalePush {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] :
    (openImmersionEtalePush j).IsContinuous U.smallEtaleTopology X.smallEtaleTopology := by
  have := openImmersionEtalePush_faithful j; have := openImmersionEtalePush_full j
  refine Functor.isContinuous_of_coverPreserving (compatiblePreservingOfDownwardsClosed
    (K := X.smallEtaleTopology) (F := openImmersionEtalePush j) fun {c d} φ ↦ ?_)
    ⟨fun {V S} hS ↦ by
      obtain ⟨α, W, h, rfl⟩ := S.exists_eq_ofArrows
      rw [Sieve.functorPushforward_ofArrows]; rw [ofArrows_mem_smallEtaleTopology_iff] at hS ⊢
      exact hS⟩
  have : Etale d.hom := d.prop; let pφ := ((Etale.forget X).map φ).left
  have hw : pφ ≫ c.hom ≫ j = d.hom := _root_.CategoryTheory.Over.w ((Etale.forget X).map φ)
  have h1 : 𝟙 d.left ≫ d.hom = (pφ ≫ c.hom) ≫ j :=
    (Category.id_comp d.hom).trans ((Category.assoc pφ c.hom j).trans hw).symm
  let s := Limits.pullback.lift (𝟙 d.left) (pφ ≫ c.hom) h1
  have : IsSplitEpi (Limits.pullback.fst d.hom j) := ⟨⟨s, Limits.pullback.lift_fst _ _ _⟩⟩
  have : IsIso (Limits.pullback.fst d.hom j) := isIso_of_mono_of_isSplitEpi _
  have hs : s = inv (Limits.pullback.fst d.hom j) :=
    (cancel_mono (Limits.pullback.fst _ j)).mp (by simp [s])
  have : Etale (Limits.pullback.snd d.hom j) :=
    MorphismProperty.pullback_snd d.hom j ‹Etale d.hom›
  have het : Etale (pφ ≫ c.hom) := by
    have : pφ ≫ c.hom = inv (Limits.pullback.fst d.hom j) ≫ Limits.pullback.snd d.hom j :=
      (Limits.pullback.lift_snd (𝟙 d.left) (pφ ≫ c.hom) h1).symm.trans (congrArg (· ≫ _) hs)
    rw [this]; exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  exact ⟨Etale.mk (pφ ≫ c.hom),
    (Etale.forget X).preimageIso (Over.isoMk (Iso.refl d.left) h1)⟩

private def smallEtalePullbackOpenImmersionIso {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (A : Type u') [Category.{v} A] [(j.smallEtalePushforward A).IsRightAdjoint] :
    j.smallEtalePullback A ≅ have := isContinuous_openImmersionEtalePush j
      (openImmersionEtalePush j).sheafPushforwardContinuous A
        U.smallEtaleTopology X.smallEtaleTopology := by
  have := isContinuous_openImmersionEtalePush j; let adj := openImmersionEtaleAdj j
  refine Adjunction.leftAdjointUniq (j.smallEtaleAdjunction A) (Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun F ↦
            ⟨{ app := fun W ↦ F.obj.map (adj.counit.app W.unop).op
               naturality := fun {W₁ W₂} h ↦ by
                 change F.obj.map h ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
                 rw [← F.obj.map_comp, ← F.obj.map_comp]
                 exact congrArg F.obj.map
                   (Quiver.Hom.unop_inj (adj.counit.naturality h.unop).symm) }⟩
          naturality := fun {_ _} η ↦ by ext W; exact (η.hom.naturality _).symm }
      counit :=
        { app := fun G ↦
            ⟨{ app := fun V ↦ G.obj.map (adj.unit.app V.unop).op
               naturality := fun {V₁ V₂} h ↦ by
                 change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map h
                 rw [← G.obj.map_comp, ← G.obj.map_comp]
                 exact congrArg G.obj.map
                   (Quiver.Hom.unop_inj (adj.unit.naturality h.unop).symm) }⟩
          naturality := fun {_ _} η ↦ by ext V; exact (η.hom.naturality _).symm }
      left_triangle := by
        ext F V; simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_hom_app, Category.id_comp]
        change F.obj.map _ ≫ F.obj.map _ = 𝟙 _
        rw [← F.obj.map_comp, Functor.op_map, ← op_comp]; simp
      right_triangle := by
        ext G W; simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, Category.id_comp]
        change G.obj.map _ ≫ G.obj.map _ = 𝟙 _
        rw [← G.obj.map_comp, Functor.op_map, ← op_comp]; simp })

/-- **Open-dense constancy sharpness**: removing `[IsIntegral X]` breaks open-dense local-system
constancy on the normal non-integral scheme `Spec(𝔽_p × 𝔽_p)`. -/
theorem not_isConstantEtaleModPSheaf_specZModProd (p : ℕ) [Fact p.Prime] :
    let X : Scheme.{0} := Spec (.of (ZMod p × ZMod p))
    let j : Spec (.of (ZMod p)) ⟶ X :=
      Spec.map (CommRingCat.ofHom (RingHom.fst (ZMod p) (ZMod p)))
    TauCeti.AlgebraicGeometry.IsNormalScheme X ∧ IsOpenImmersion j ∧ ¬ IsIntegral X ∧
      ∃ F : EtaleModPSheaf X p, IsLocalSystemEtaleModP F ∧
        IsConstantEtaleModPSheaf ((j.smallEtalePullback (ModuleCat.{0} (ZMod p))).obj F) ∧
        ¬ IsConstantEtaleModPSheaf F := by
  let X : Scheme.{0} := Spec (.of (ZMod p × ZMod p)); let U : Scheme.{0} := Spec (.of (ZMod p))
  let j₁ : U ⟶ X := specZModProdFst p; let j₂ : U ⟶ X := specZModProdSnd p
  have hj₁ := isOpenImmersion_specZModProdFst p; have hj₂ := isOpenImmersion_specZModProdSnd p
  have hcov : ∀ x : X, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂ := fun x ↦ by
    have h1 : Set.range j₁ = (PrimeSpectrum.basicOpen ((1, 0) : ZMod p × ZMod p)).1 :=
      let _ := (RingHom.fst (ZMod p) (ZMod p)).toAlgebra
      PrimeSpectrum.localization_away_comap_range (ZMod p) ((1, 0) : ZMod p × ZMod p)
    have h2 : Set.range j₂ = (PrimeSpectrum.basicOpen ((0, 1) : ZMod p × ZMod p)).1 :=
      let _ := (RingHom.snd (ZMod p) (ZMod p)).toAlgebra
      PrimeSpectrum.localization_away_comap_range (ZMod p) ((0, 1) : ZMod p × ZMod p)
    rw [h1, h2, ← specZModProd_basicOpen_compl p]; exact Classical.em _
  have hnorm : TauCeti.AlgebraicGeometry.IsNormalScheme X :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_forall_exists_isOpenImmersion fun x ↦
      (hcov x).elim (fun hx ↦ ⟨U, j₁, hj₁, inferInstance, hx⟩)
        (fun hx ↦ ⟨U, j₂, hj₂, inferInstance, hx⟩)
  have hnotInt : ¬ IsIntegral X := fun _ ↦ by
    have : IsDomain (ZMod p × ZMod p) :=
      (ΓSpecIso (.of (ZMod p × ZMod p))).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
    rcases mul_eq_zero.mp (by ext <;> simp : ((1, 0) : ZMod p × ZMod p) * (0, 1) = 0) with h | h
    · exact one_ne_zero (congrArg Prod.fst h)
    · exact one_ne_zero (congrArg Prod.snd h)
  let A := ModuleCat.{0} (ZMod p); let M₁ : A := ModuleCat.of (ZMod p) (ZMod p)
  let G : EtaleModPSheaf U p := (constantSheaf U.smallEtaleTopology A).obj M₁
  let F : EtaleModPSheaf X p := (j₁.smallEtalePushforward A).obj G
  have := isContinuous_openImmersionEtalePush j₁; have := isContinuous_openImmersionEtalePush j₂
  have hj₁F : Nonempty ((j₁.smallEtalePullback A).obj F ≅ G) := by
    have := openImmersionEtalePush_full j₁; have := openImmersionEtalePush_faithful j₁
    have : IsIso (openImmersionEtaleAdj j₁).unit :=
      Adjunction.unit_isIso_of_L_fully_faithful (openImmersionEtaleAdj j₁)
    exact ⟨(smallEtalePullbackOpenImmersionIso j₁ A).app F ≪≫ ObjectProperty.isoMk _
      (NatIso.ofComponents
        (fun V ↦ G.obj.mapIso (asIso ((openImmersionEtaleAdj j₁).unit.app V.unop)).op)
        fun {V₁ V₂} h ↦ by
          change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
          rw [← G.obj.map_comp, ← G.obj.map_comp]
          exact congrArg G.obj.map
            (Quiver.Hom.unop_inj ((openImmersionEtaleAdj j₁).unit.naturality h.unop).symm))⟩
  have hZ_j₂F : IsZero ((j₂.smallEtalePullback A).obj F) := IsZero.of_iso
    (isZero_sheaf_of_forall_isTerminal _ fun V ↦
      let V' := j₁.smallEtaleBaseChange.obj ((openImmersionEtalePush j₂).obj V)
      have : IsEmpty V'.left := ⟨fun z ↦ by
        let e := Comma.leftIso
          (j₁.smallEtaleBaseChangeCompForgetIso.app ((openImmersionEtalePush j₂).obj V))
        have hcond := congrArg (fun k ↦ k (e.hom z))
          (Limits.pullback.condition (f := V.hom ≫ j₂) (g := j₁))
        have : Subsingleton U := inferInstance
        let u₁ : U := V.hom (Limits.pullback.fst (V.hom ≫ j₂) j₁ (e.hom z))
        let u₂ : U := Limits.pullback.snd (V.hom ≫ j₂) j₁ (e.hom z)
        change j₂ u₁ = j₁ u₂ at hcond
        rw [Subsingleton.elim u₁ (Classical.arbitrary U),
          Subsingleton.elim u₂ (Classical.arbitrary U)] at hcond
        exact specZModProdPt₁_ne_pt₂ p hcond.symm⟩
      Sheaf.isTerminalOfBotCover G V' (bot_mem_smallEtaleTopology_of_isEmpty V'))
    ((smallEtalePullbackOpenImmersionIso j₂ A).app F)
  have hj₂F : IsFiniteConstantEtaleModPSheaf ((j₂.smallEtalePullback A).obj F) :=
    ⟨ModuleCat.of (ZMod p) PUnit, inferInstance,
      ⟨hZ_j₂F.iso ((constantSheaf U.smallEtaleTopology A).map_isZero
        (isZero_of_id_eq_zero (by ext)))⟩⟩
  refine ⟨hnorm, hj₁, hnotInt, F, fun x ↦ (hcov x).elim
      (fun hx ↦ ⟨U, j₁, inferInstance, hx, ⟨M₁, inferInstance, hj₁F⟩⟩)
      (fun hx ↦ ⟨U, j₂, inferInstance, hx, hj₂F⟩),
    ⟨M₁, hj₁F⟩, fun ⟨M, ⟨hFM⟩⟩ ↦ ?_⟩
  have hZ_G : IsZero G := hZ_j₂F.of_iso <| hj₁F.some.symm ≪≫
    (j₁.smallEtalePullback A).mapIso hFM ≪≫ smallEtalePullbackConstantIso j₁ M ≪≫
    (smallEtalePullbackConstantIso j₂ M).symm ≪≫ (j₂.smallEtalePullback A).mapIso hFM.symm
  let Pmod : U.Etaleᵒᵖ ⥤ A :=
    { obj := fun V ↦ ModuleCat.of (ZMod p) (LocallyConstant V.unop.left (ZMod p))
      map := fun h ↦ ModuleCat.ofHom
        { toFun := LocallyConstant.comap h.unop.left.base.hom,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } }
  have hPmod : Presheaf.IsSheaf U.smallEtaleTopology Pmod := fun N ↦ by
    let eN : (U.smallEtaleZMod p).obj ⋙
        coyoneda.obj (op ((forget₂ A AddCommGrpCat.{0}).obj N)) ≅ Pmod ⋙ coyoneda.obj (op N) :=
      NatIso.ofComponents (fun V ↦ Equiv.toIso
        { toFun := fun f ↦
            let g : N →+ LocallyConstant V.unop.left (ZMod p) := f.hom
            ModuleCat.ofHom
              { toFun := g
                map_add' := g.map_add
                map_smul' := fun c x ↦ LocallyConstant.ext fun y ↦ by
                  change g (c • x) y = c * g x y
                  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul]
                  change c.val • g x y = _
                  rw [nsmul_eq_mul, ZMod.natCast_zmod_val] }
          invFun := fun f ↦ AddCommGrpCat.ofHom f.hom.toAddMonoidHom
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }) fun _ ↦ rfl
    exact (isSheaf_iff_isSheaf_of_type _ _).mp <| (Presheaf.isSheaf_of_iso_iff eN).mp
      ((isSheaf_iff_isSheaf_of_type _ _).mpr ((U.smallEtaleZMod p).property _))
  let Hmod : EtaleModPSheaf U p := ⟨Pmod, hPmod⟩
  let φ : M₁ ⟶ Hmod.obj.obj (op (Etale.mk (𝟙 U))) := ModuleCat.ofHom
    { toFun := LocallyConstant.const U, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let adjU := constantSheafAdj U.smallEtaleTopology A (Etale.mkIdTerminal U)
  have hφ0 : φ = 0 := (adjU.homEquiv M₁ Hmod).symm.injective <|
    hZ_G.eq_of_src ((adjU.homEquiv M₁ Hmod).symm φ) ((adjU.homEquiv M₁ Hmod).symm 0)
  exact one_ne_zero (congrArg (fun f ↦ (f (1 : ZMod p)) (Classical.arbitrary U)) hφ0)
end AlgebraicGeometry.Scheme

namespace CategoryTheory
/-- **Finite-length base case**: every finite `ZMod p`-module is Artinian and Noetherian. -/
theorem isArtinianNoetherianObject_of_finite_moduleCat {p : ℕ}
    (M : ModuleCat.{u} (ZMod p)) [Finite M] : IsArtinianNoetherianObject M := by
  have : IsArtinian (ZMod p) M := isArtinian_of_finite
  have : IsNoetherian (ZMod p) M := isNoetherian_of_finite (ZMod p) M
  let e : Subobject M ≃o Submodule (ZMod p) M := ModuleCat.subobjectModule M
  have hlt : InvImage (· < ·) e = (· < ·) := funext₂ fun _ _ ↦ propext e.lt_iff_lt
  have hgt : InvImage (· > ·) e = (· > ·) := funext₂ fun _ _ ↦ propext e.lt_iff_lt
  exact ⟨show WellFounded (· < ·) from hlt ▸ InvImage.wf e wellFounded_lt,
    show WellFounded (· > ·) from hgt ▸ InvImage.wf e wellFounded_gt⟩

/-- **Finite-length sharpness**: `ℕ →₀ ZMod p` fails `IsArtinianNoetherianObject`. -/
theorem not_isArtinianNoetherianObject_finsupp_nat_zmod (p : ℕ) [Fact p.Prime] :
    ¬ IsArtinianNoetherianObject (ModuleCat.of (ZMod p) (ℕ →₀ ZMod p)) := fun hAN ↦ by
  let M : ModuleCat.{0} (ZMod p) := ModuleCat.of (ZMod p) (ℕ →₀ ZMod p)
  let S : ℕ → Submodule (ZMod p) M := fun n ↦
    { carrier := { f : ℕ →₀ ZMod p | ∀ k < n, f k = 0 }, zero_mem' := fun _ _ ↦ rfl,
      add_mem' := fun {f g} hf hg k hk ↦ by
        change (f + g) k = 0; rw [Finsupp.add_apply, hf k hk, hg k hk, add_zero],
      smul_mem' := fun c {f} hf k hk ↦ by
        change (c • f) k = 0; rw [Finsupp.smul_apply, hf k hk, smul_zero] }
  have hanti : StrictAnti S := strictAnti_nat_of_succ_lt fun n ↦
    lt_of_le_of_ne (fun f hf k hk ↦ hf k (Nat.lt_succ_of_lt hk)) fun heq ↦ by
      have hmem : Finsupp.single n (1 : ZMod p) ∈ S n := fun k hk ↦
        Finsupp.single_eq_of_ne (Nat.ne_of_lt hk)
      rw [← heq] at hmem
      exact one_ne_zero (by simpa using hmem n (Nat.lt_succ_self n) : (1 : ZMod p) = 0)
  have : WellFoundedLT (Subobject M) := hAN.1
  exact not_strictAnti_of_wellFoundedLT (fun n ↦ (ModuleCat.subobjectModule M).symm (S n))
    fun i j hij ↦ (ModuleCat.subobjectModule M).symm.lt_iff_lt.mpr (hanti hij)

/-- **Derived-category finite-length witness**: `DerivedCategory (ModuleCat.{0} (ZMod p))` has
non-degenerate `t`-structure and nonzero Artinian–Noetherian heart object `ZMod p[0]`. -/
example (p : ℕ) [Fact p.Prime] :
    let _ : HasDerivedCategory.{1} (ModuleCat.{0} (ZMod p)) :=
      HasDerivedCategory.standard (ModuleCat.{0} (ZMod p))
    let t : Triangulated.TStructure (DerivedCategory (ModuleCat.{0} (ZMod p))) :=
      DerivedCategory.TStructure.t
    let F₀ : DerivedCategory (ModuleCat.{0} (ZMod p)) :=
      (DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod p)) 0).obj
        (ModuleCat.of (ZMod p) (ZMod p))
    t.IsNonDegenerate ∧ t.heart F₀ ∧ ¬ IsZero F₀ ∧
      IsArtinianNoetherianObject (ModuleCat.of (ZMod p) (ZMod p)) := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} (ZMod p)) :=
    HasDerivedCategory.standard (ModuleCat.{0} (ZMod p))
  exact ⟨Triangulated.TStructure.derivedCategory_isNonDegenerate,
    Triangulated.TStructure.derivedCategory_singleFunctor_zero_self_mem_heart (ZMod p),
    Triangulated.TStructure.derivedCategory_singleFunctor_zero_self_not_isZero (ZMod p),
    isArtinianNoetherianObject_of_finite_moduleCat (ModuleCat.of (ZMod p) (ZMod p))⟩
end CategoryTheory
end PaperLib
