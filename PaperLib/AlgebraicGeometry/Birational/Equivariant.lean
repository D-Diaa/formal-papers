/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Birational.RationalMap
public import PaperLib.AlgebraicGeometry.Scheme.GroupAction.InvariantOpen

/-!
# Equivariant Rational Maps and Equivariant Birational Equivalence

This module develops $G$-equivariant rational maps (`RationalMap.IsEquivariant`), partial
isomorphisms (`PartialIso.IsEquivariant`), and $G$-birational equivalence
(`EquivariantBirational`, `EquivariantBirationalOver`) for a group action `σ : G →* Aut X` on top
of `Scheme.Opens.IsInvariant` and
`PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant.restrictAction`
(`PaperLib.AlgebraicGeometry.Scheme.GroupAction.InvariantOpen`) and
`PaperLib.AlgebraicGeometry.Birational.RationalMap`, including restricted open automorphisms,
maximal-domain invariance, composition/inversion/inflation closure, `BirationalAut.ofAction`, and
explicit $\mathbb{Z}/2\mathbb{Z}$ sign-involution witnesses on $\mathrm{Spec}\,\mathbb{Q}[X]$.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Birational.Opens.IsInvariant.restrictAut`: restricted scheme
  automorphism on a $G$-invariant open subscheme constructed via `isoOfEq` and `preimageIso`.
* `PaperLib.AlgebraicGeometry.Birational.PartialMap.IsEquivariant`,
  `PaperLib.AlgebraicGeometry.Birational.RationalMap.IsEquivariant`,
  `PaperLib.AlgebraicGeometry.Birational.PartialIso.IsEquivariant`: $G$-equivariance predicates on
  partial maps, rational maps, and partial isomorphisms.
* `PaperLib.AlgebraicGeometry.Birational.EquivariantBirational`,
  `PaperLib.AlgebraicGeometry.Birational.EquivariantBirationalOver`: $G$-birational equivalence of
  schemes (absolute and over a base scheme $S$).
* `PaperLib.AlgebraicGeometry.Birational.BirationalAut.ofAction`: canonical homomorphism
  `G →* X.BirationalAut` induced by a regular action `σX : G →* Aut X`.
* `PaperLib.AlgebraicGeometry.Birational.signAut`,
  `PaperLib.AlgebraicGeometry.Birational.signAction`,
  `PaperLib.AlgebraicGeometry.Birational.translationOneAut`: sign-involution action and
  translation witness on $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$.

## Main results

* `PaperLib.AlgebraicGeometry.Birational.RationalMap.isInvariant_domain`,
  `PaperLib.AlgebraicGeometry.Birational.RationalMap.isEquivariant_iff_toPartialMap`:
  $G$-invariance of the maximal domain of definition and glued-representative criterion on reduced
  to separated schemes.
* `PaperLib.AlgebraicGeometry.Birational.PartialMap.IsEquivariant.comp`,
  `PaperLib.AlgebraicGeometry.Birational.RationalMap.IsEquivariant.comp`,
  `PaperLib.AlgebraicGeometry.Birational.RationalMap.IsEquivariant.inv`,
  `PaperLib.AlgebraicGeometry.Birational.PartialIso.IsEquivariant.symm`,
  `PaperLib.AlgebraicGeometry.Birational.PartialIso.IsEquivariant.trans`: composition, inversion,
  and inflation closure for $G$-equivariant maps and equivalence-relation laws for
  `EquivariantBirational` and `EquivariantBirationalOver`.
* `PaperLib.AlgebraicGeometry.Birational.BirationalAut.ofAction_injective`: injectivity of
  `G →* X.BirationalAut` for faithful actions on irreducible, reduced, separated schemes.
* `PaperLib.AlgebraicGeometry.Birational.PartialIso.isEquivariant_cremonaInvolution_signAction`,
  `PaperLib.AlgebraicGeometry.Birational.not_isEquivariant_translationOneAut_signAction`,
  `PaperLib.AlgebraicGeometry.Birational.BirationalAut.exists_isEquivariant_notMem_range_ofAut`,
  `PaperLib.AlgebraicGeometry.Birational.RationalMap.exists_isBirational_not_isEquivariant`:
  separation witnesses on $\mathrm{Spec}\,\mathbb{Q}[X]$ showing the Cremona involution is
  $G$-equivariant outside `BirationalAut.ofAut.range` while `X ↦ X + 1` is non-equivariant.

## References

* J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge University Press,
  1998, ISBN 9780521632775, doi:10.1017/cbo9780511662560.
* J. Kollár, K. E. Smith, and A. Corti, *Rational and Nearly Rational Varieties*, Cambridge
  University Press, 2004, ISBN 9780521532068, doi:10.1017/cbo9780511734991.
* D. Abramovich and J. Wang, *Equivariant resolution of singularities in characteristic 0*,
  Math. Res. Lett. 4 (1997), no. 3, 427–433, doi:10.4310/mrl.1997.v4.n3.a11.
* I. Dolgachev and V. A. Iskovskikh, *Finite Subgroups of the Plane Cremona Group*, in *Algebra,
  Arithmetic, and Geometry*, Birkhäuser, 2009, 443–548, doi:10.1007/978-0-8176-4745-2_11.
* Y. Prokhorov and C. Shramov, *Jordan property for Cremona groups*, Amer. J. Math. 138 (2016),
  no. 2, 403–418, doi:10.1353/ajm.2016.0017.
-/

public section

universe u v w

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped Polynomial

namespace PaperLib.AlgebraicGeometry.Birational

open PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant
  (restrictAction restrictAction_asIso_hom_ι restrictAction_asIso_hom_ι_assoc
    restrictAction_asIso_inv_ι eq_restrictAction_iff)

/-! ### Invariant open subschemes and restricted automorphism actions -/

section InvariantOpens

variable {X : Scheme.{u}} {G : Type v} [Group G] {H : Type w} [Group H] {σ : G →* Aut X}

private lemma image_congr_hom {Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} [IsOpenImmersion f₁]
    [IsOpenImmersion f₂] (h : f₁ = f₂) (U : X.Opens) : f₁ ''ᵁ U = f₂ ''ᵁ U := by
  subst h; rfl

namespace Opens.IsInvariant

/-- Precomposing the group action with a group homomorphism `ρ : H →* G` preserves invariance. -/
theorem comp {U : X.Opens} (hU : U.IsInvariant σ) (ρ : H →* G) : U.IsInvariant (σ.comp ρ) :=
  Opens.isInvariant_iff.mpr fun h ↦ hU.preimage_eq (ρ h)

/-- Over a trivial group, every open subscheme is invariant. -/
theorem of_subsingleton [Subsingleton G] (σ : G →* Aut X) (U : X.Opens) : U.IsInvariant σ :=
  Opens.isInvariant_iff.mpr fun g ↦ by
    rw [Subsingleton.elim g 1, map_one]; exact Scheme.Hom.id_preimage U

/-- If `(σ g).asIso.hom ⁻¹ᵁ U ≤ U` for all `g : G`, then `U` is `σ`-invariant. -/
theorem of_preimage_le {U : X.Opens} (hle : ∀ g : G, (σ g).asIso.hom ⁻¹ᵁ U ≤ U) :
    U.IsInvariant σ :=
  PaperLib.AlgebraicGeometry.Scheme.Opens.isInvariant_iff_preimage_le.mpr hle

/-- The scheme automorphism of `U.toScheme` induced by `σ g` on a `σ`-invariant open `U`. -/
noncomputable def restrictAut {U : X.Opens} (hU : U.IsInvariant σ) (g : G) : Aut U.toScheme :=
  Aut.of (X.isoOfEq (hU.preimage_eq g).symm ≪≫ (σ g).asIso.hom.preimageIso U)

/-- Definitional formula for `restrictAut` via `isoOfEq` and `preimageIso`. -/
theorem restrictAut_def {U : X.Opens} (hU : U.IsInvariant σ) (g : G) : restrictAut hU g =
      Aut.of (X.isoOfEq (hU.preimage_eq g).symm ≪≫ (σ g).asIso.hom.preimageIso U) := (rfl)

/-- The restricted automorphism `restrictAut g` intertwines `U.ι` with `σ g`. -/
@[reassoc (attr := simp)]
theorem restrictAut_hom_ι {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    (restrictAut hU g).asIso.hom ≫ U.ι = U.ι ≫ (σ g).asIso.hom := by
  change (X.isoOfEq (hU.preimage_eq g).symm ≪≫ (σ g).asIso.hom.preimageIso U).hom ≫ U.ι = _
  rw [Iso.trans_hom, Category.assoc, Scheme.Hom.preimageIso_hom_ι, Scheme.isoOfEq_hom_ι_assoc]

/-- The inverse of `restrictAut g` intertwines the open inclusion `U.ι` with `(σ g)⁻¹`. -/
@[reassoc (attr := simp)]
theorem restrictAut_inv_ι {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    (restrictAut hU g).asIso.inv ≫ U.ι = U.ι ≫ (σ g).asIso.inv := by
  rw [Iso.inv_comp_eq, reassoc_of% (restrictAut_hom_ι hU g), Iso.hom_inv_id, Category.comp_id]

/-- Restricting the identity element `1 : G` to an invariant open yields the identity. -/
@[simp, grind =]
theorem restrictAut_one {U : X.Opens} (hU : U.IsInvariant σ) : restrictAut hU 1 = 1 := by
  ext1; ext1; rw [← cancel_mono U.ι, restrictAut_hom_ι]; simp

/-- Restricting a product `g₁ * g₂` to an invariant open equals the product of restrictions. -/
@[simp, grind =]
theorem restrictAut_mul {U : X.Opens} (hU : U.IsInvariant σ) (g₁ g₂ : G) :
    restrictAut hU (g₁ * g₂) = restrictAut hU g₁ * restrictAut hU g₂ := by
  ext1; ext1; rw [← cancel_mono U.ι, restrictAut_hom_ι]
  simp [Aut.mul_asIso, Category.assoc, restrictAut_hom_ι]

/-- Evaluating the restricted group action `restrictAction hU` at `g` agrees with `restrictAut`. -/
theorem restrictAction_apply {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    restrictAction hU g = restrictAut hU g :=
  ((eq_restrictAction_iff hU g (restrictAut hU g)).mpr (restrictAut_hom_ι hU g)).symm

/-- Restricting an inflated action `σ.comp ρ` to `U` evaluates as `restrictAction hU (ρ h)`. -/
theorem restrictAction_comp_apply {U : X.Opens} (hU : U.IsInvariant σ) (ρ : H →* G)
    (h : H) : restrictAction (comp hU ρ) h = restrictAction hU (ρ h) :=
  ((eq_restrictAction_iff (comp hU ρ) h (restrictAction hU (ρ h))).mpr
    (restrictAction_asIso_hom_ι hU (ρ h))).symm

/-- Restricting `g⁻¹` to an invariant open yields the inverse of `restrictAut g`. -/
@[simp, grind =]
theorem restrictAut_inv {U : X.Opens} (hU : U.IsInvariant σ) (g : G) :
    restrictAut hU g⁻¹ = (restrictAut hU g)⁻¹ := by
  rw [← restrictAction_apply hU, ← restrictAction_apply hU, map_inv]

/-- The inclusion `X.homOfLE hUV` between invariant opens intertwines their restricted actions. -/
@[reassoc]
theorem restrictAction_hom_homOfLE {U V : X.Opens} (hU : U.IsInvariant σ) (hV : V.IsInvariant σ)
    (hUV : U ≤ V) (g : G) :
    (restrictAction hU g).asIso.hom ≫ X.homOfLE hUV =
      X.homOfLE hUV ≫ (restrictAction hV g).asIso.hom := by rw [← cancel_mono V.ι]; simp

/-- Pushing an open invariant under `restrictAction hU` along `U.ι` yields a `σ`-invariant
open. -/
theorem image_ι {U : X.Opens} (hU : U.IsInvariant σ) {V : U.toScheme.Opens}
    (hV : V.IsInvariant (restrictAction hU)) : (U.ι ''ᵁ V).IsInvariant σ :=
  Opens.isInvariant_iff.mpr fun g ↦ by
    rw [← Scheme.Hom.inv_image (e := (σ g).asIso), ← Scheme.Hom.comp_image,
      image_congr_hom (restrictAction_asIso_inv_ι hU g).symm V, Scheme.Hom.comp_image,
      Scheme.Hom.inv_image (e := (restrictAction hU g).asIso), hV.preimage_eq g]

end Opens.IsInvariant

end InvariantOpens

/-! ### Equivariant partial maps, rational maps, partial isomorphisms, and $G$-birationality -/

section Defs

variable {X Y S : Scheme.{u}} {G : Type v} [Group G] {σX : G →* Aut X} {σY : G →* Aut Y}

namespace PartialMap

/-- A partial map `f` is `G`-equivariant if `f.domain` is invariant and `f.hom` is equivariant. -/
protected class IsEquivariant (σX : G →* Aut X) (σY : G →* Aut Y)
    (f : X.PartialMap Y) : Prop where
  /-- The domain of an equivariant partial map is `G`-invariant. -/
  isInvariant_domain : f.domain.IsInvariant σX
  /-- The morphism intertwines the restricted action on `f.domain` with `σY`. -/
  restrictAction_comp_hom (g : G) :
    (restrictAction isInvariant_domain g).asIso.hom ≫ f.hom = f.hom ≫ (σY g).asIso.hom

/-- `f` is `G`-equivariant iff `f.domain` is `σX`-invariant and `f.hom` intertwines actions. -/
@[grind =]
theorem isEquivariant_iff {f : X.PartialMap Y} :
    PartialMap.IsEquivariant σX σY f ↔ ∃ hU : f.domain.IsInvariant σX,
      ∀ g : G, (restrictAction hU g).asIso.hom ≫ f.hom = f.hom ≫ (σY g).asIso.hom :=
  ⟨fun ⟨hU, h⟩ ↦ ⟨hU, h⟩, fun ⟨hU, h⟩ ↦ ⟨hU, h⟩⟩

end PartialMap

namespace RationalMap

/-- A rational map `f : X ⤏ Y` is `G`-equivariant if it has an equivariant representative. -/
protected class IsEquivariant (σX : G →* Aut X) (σY : G →* Aut Y) (f : X ⤏ Y) :
    Prop where
  /-- Existence of a `G`-equivariant partial map representing `f`. -/
  exists_partialMap_isEquivariant :
    ∃ p : X.PartialMap Y, PartialMap.IsEquivariant σX σY p ∧ p.toRationalMap = f

/-- A rational map `f : X ⤏ Y` is `G`-equivariant iff it has a `G`-equivariant partial map
representative. -/
theorem isEquivariant_iff (σX : G →* Aut X) (σY : G →* Aut Y) (f : X ⤏ Y) :
    RationalMap.IsEquivariant σX σY f ↔
      ∃ p : X.PartialMap Y, PartialMap.IsEquivariant σX σY p ∧ p.toRationalMap = f :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

end RationalMap

namespace PartialMap

/-- Any `G`-equivariant partial map induces a `G`-equivariant rational map. -/
instance isEquivariant_toRationalMap (f : X.PartialMap Y)
    [hf : PartialMap.IsEquivariant σX σY f] :
    RationalMap.IsEquivariant σX σY f.toRationalMap := ⟨⟨f, hf, rfl⟩⟩

end PartialMap

namespace PartialIso

/-- A partial isomorphism `e` is `G`-equivariant if its opens are invariant and `e.iso` commutes. -/
protected class IsEquivariant (σX : G →* Aut X) (σY : G →* Aut Y)
    (e : X.PartialIso Y) : Prop where
  /-- The source open subscheme of an equivariant partial isomorphism is `G`-invariant. -/
  isInvariant_source : e.source.IsInvariant σX
  /-- The target open subscheme of an equivariant partial isomorphism is `G`-invariant. -/
  isInvariant_target : e.target.IsInvariant σY
  /-- The underlying scheme isomorphism intertwines the restricted actions. -/
  restrictAction_comp_iso_hom (g : G) :
    (restrictAction isInvariant_source g).asIso.hom ≫ e.iso.hom =
      e.iso.hom ≫ (restrictAction isInvariant_target g).asIso.hom

/-- `e` is `G`-equivariant iff its opens are invariant and `e.iso` intertwines the actions. -/
theorem isEquivariant_iff {e : X.PartialIso Y} :
    PartialIso.IsEquivariant σX σY e ↔
      ∃ (hs : e.source.IsInvariant σX) (ht : e.target.IsInvariant σY),
        ∀ g : G, (restrictAction hs g).asIso.hom ≫ e.iso.hom =
          e.iso.hom ≫ (restrictAction ht g).asIso.hom :=
  ⟨fun ⟨hs, ht, h⟩ ↦ ⟨hs, ht, h⟩, fun ⟨hs, ht, h⟩ ↦ ⟨hs, ht, h⟩⟩

/-- The underlying partial map of a `G`-equivariant partial isomorphism is `G`-equivariant. -/
instance isEquivariant_toPartialMap (e : X.PartialIso Y)
    [he : PartialIso.IsEquivariant σX σY e] :
    PartialMap.IsEquivariant σX σY e.toPartialMap := by
  have hs : e.toPartialMap.domain.IsInvariant σX := he.isInvariant_source
  refine ⟨hs, fun g ↦ ?_⟩
  change (restrictAction he.isInvariant_source g).asIso.hom ≫ e.iso.hom ≫ e.target.ι =
    (e.iso.hom ≫ e.target.ι) ≫ (σY g).asIso.hom
  rw [← Category.assoc, he.restrictAction_comp_iso_hom g, Category.assoc,
    restrictAction_asIso_hom_ι he.isInvariant_target g, Category.assoc]

/-- Every `G`-equivariant partial isomorphism induces a `G`-equivariant rational map. -/
instance isEquivariant_toRationalMap (e : X.PartialIso Y) [PartialIso.IsEquivariant σX σY e] :
    RationalMap.IsEquivariant σX σY e.toRationalMap :=
  PartialMap.isEquivariant_toRationalMap e.toPartialMap

/-- `e` is `G`-equivariant iff `e.source` and `e.target` are invariant and `e.toPartialMap` is. -/
@[grind =]
theorem isEquivariant_iff_toPartialMap (e : X.PartialIso Y) :
    PartialIso.IsEquivariant σX σY e ↔
      e.source.IsInvariant σX ∧ e.target.IsInvariant σY ∧
        PartialMap.IsEquivariant σX σY e.toPartialMap := by
  refine ⟨fun he ↦ ⟨he.isInvariant_source, he.isInvariant_target, inferInstance⟩, ?_⟩
  rintro ⟨hs, ht, hp⟩; refine ⟨hs, ht, fun g ↦ ?_⟩
  rw [← cancel_mono e.target.ι, Category.assoc, Category.assoc, restrictAction_asIso_hom_ι ht g]
  have hcomm := hp.restrictAction_comp_hom g
  change (restrictAction hs g).asIso.hom ≫ e.iso.hom ≫ e.target.ι =
    (e.iso.hom ≫ e.target.ι) ≫ (σY g).asIso.hom at hcomm
  simpa only [Category.assoc] using hcomm

end PartialIso

/-- Schemes `X` and `Y` are `G`-birational if a `G`-equivariant `X.PartialIso Y` exists. -/
def EquivariantBirational (σX : G →* Aut X) (σY : G →* Aut Y) : Prop :=
  ∃ e : X.PartialIso Y, PartialIso.IsEquivariant σX σY e

/-- Definitional unfolding of `EquivariantBirational`. -/
theorem equivariantBirational_def (σX : G →* Aut X) (σY : G →* Aut Y) :
    EquivariantBirational σX σY = ∃ e : X.PartialIso Y, PartialIso.IsEquivariant σX σY e := (rfl)

/-- Schemes `X` and `Y` are `G`-birational iff a `G`-equivariant partial isomorphism exists. -/
@[grind =]
theorem equivariantBirational_iff {σX : G →* Aut X} {σY : G →* Aut Y} :
    EquivariantBirational σX σY ↔ ∃ e : X.PartialIso Y, PartialIso.IsEquivariant σX σY e :=
  Iff.rfl

/-- `S`-schemes `X` and `Y` are `G`-birational over `S` via an equivariant `S`-partial iso. -/
def EquivariantBirationalOver (σX : G →* Aut X) (σY : G →* Aut Y) (sX : X ⟶ S)
    (sY : Y ⟶ S) : Prop :=
  ∃ e : X.PartialIso Y, PartialIso.IsEquivariant σX σY e ∧ e.IsOver sX sY

/-- Definitional unfolding of `EquivariantBirationalOver`. -/
theorem equivariantBirationalOver_def (σX : G →* Aut X) (σY : G →* Aut Y) (sX : X ⟶ S)
    (sY : Y ⟶ S) : EquivariantBirationalOver σX σY sX sY =
      ∃ e : X.PartialIso Y, PartialIso.IsEquivariant σX σY e ∧ e.IsOver sX sY := (rfl)

/-- `X` and `Y` are `G`-birational over `S` iff a `G`-equivariant `S`-partial iso exists. -/
@[grind =]
theorem equivariantBirationalOver_iff {sX : X ⟶ S} {sY : Y ⟶ S} :
    EquivariantBirationalOver σX σY sX sY ↔
      ∃ e : X.PartialIso Y, PartialIso.IsEquivariant σX σY e ∧ e.IsOver sX sY := Iff.rfl

end Defs

/-! ### Maximal domain invariance, closure laws, and the induced birational action -/

section Properties

variable {X Y Z S : Scheme.{u}} {G : Type v} [Group G] {H : Type w} [Group H]
  {σX : G →* Aut X} {σY : G →* Aut Y} {σZ : G →* Aut Z}

private lemma homOfLE_preimageIso {f : X ⟶ Y} [IsIso f] {U V : Y.Opens} (hUV : U ≤ V) :
    X.homOfLE (f.preimage_mono hUV) ≫ (f.preimageIso V).hom =
      (f.preimageIso U).hom ≫ Y.homOfLE hUV := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.preimageIso_hom_ι, homOfLE_ι_assoc,
    Category.assoc, homOfLE_ι, Scheme.Hom.preimageIso_hom_ι]

private lemma toPartialMap_hom_restrict_of_eq [IsReduced X] [Scheme.IsSeparated Y]
    {f : X ⤏ Y} {p : X.PartialMap Y} (hp : p.toRationalMap = f)
    (hle : p.domain ≤ f.toPartialMap.domain) : X.homOfLE hle ≫ f.toPartialMap.hom = p.hom := by
  subst hp; exact p.toPartialMap_toRationalMap_restrict

private noncomputable def PartialMap.conjAut (σX : G →* Aut X) (σY : G →* Aut Y) (g : G)
    (p : X.PartialMap Y) : X.PartialMap Y where
  domain := (σX g).asIso.hom ⁻¹ᵁ p.domain
  dense_domain := p.dense_domain.preimage (σX g).asIso.hom.isOpenEmbedding.isOpenMap
  hom := ((σX g).asIso.hom.preimageIso p.domain).hom ≫ p.hom ≫ (σY g).asIso.inv

private lemma PartialMap.conjAut_equiv {p₁ p₂ : X.PartialMap Y} (heq : p₁.equiv p₂)
    (g : G) : (PartialMap.conjAut σX σY g p₁).equiv (PartialMap.conjAut σX σY g p₂) := by
  obtain ⟨W, hW, hWl, hWr, hhom⟩ := heq
  have hhom' : X.homOfLE hWl ≫ p₁.hom = X.homOfLE hWr ≫ p₂.hom := hhom
  refine ⟨(σX g).asIso.hom ⁻¹ᵁ W, hW.preimage (σX g).asIso.hom.isOpenEmbedding.isOpenMap,
    (σX g).asIso.hom.preimage_mono hWl, (σX g).asIso.hom.preimage_mono hWr, ?_⟩
  change X.homOfLE ((σX g).asIso.hom.preimage_mono hWl) ≫
      ((σX g).asIso.hom.preimageIso p₁.domain).hom ≫ p₁.hom ≫ (σY g).asIso.inv =
    X.homOfLE ((σX g).asIso.hom.preimage_mono hWr) ≫
      ((σX g).asIso.hom.preimageIso p₂.domain).hom ≫ p₂.hom ≫ (σY g).asIso.inv
  rw [reassoc_of% (homOfLE_preimageIso hWl), reassoc_of% hhom',
    ← reassoc_of% (homOfLE_preimageIso hWr)]

private lemma PartialMap.conjAut_self_equiv {p₀ : X.PartialMap Y}
    [hp₀ : PartialMap.IsEquivariant σX σY p₀] (g : G) :
    (PartialMap.conjAut σX σY g p₀).equiv p₀ := by
  have hle : (σX g).asIso.hom ⁻¹ᵁ p₀.domain ≤ p₀.domain :=
    (hp₀.isInvariant_domain.preimage_eq g).le
  refine ⟨(σX g).asIso.hom ⁻¹ᵁ p₀.domain,
    p₀.dense_domain.preimage (σX g).asIso.hom.isOpenEmbedding.isOpenMap, le_rfl, hle, ?_⟩
  have hstep : ((σX g).asIso.hom.preimageIso p₀.domain).hom =
      X.homOfLE hle ≫ (restrictAction hp₀.isInvariant_domain g).asIso.hom := by
    rw [← cancel_mono p₀.domain.ι, Scheme.Hom.preimageIso_hom_ι, Category.assoc,
      restrictAction_asIso_hom_ι hp₀.isInvariant_domain g, homOfLE_ι_assoc]
  have hid : X.homOfLE (le_rfl : (σX g).asIso.hom ⁻¹ᵁ p₀.domain ≤ _) = 𝟙 _ := by
    rw [← cancel_mono ((σX g).asIso.hom ⁻¹ᵁ p₀.domain).ι]; simp
  change X.homOfLE (le_rfl : (σX g).asIso.hom ⁻¹ᵁ p₀.domain ≤ _) ≫
      ((σX g).asIso.hom.preimageIso p₀.domain).hom ≫ p₀.hom ≫ (σY g).asIso.inv =
    X.homOfLE hle ≫ p₀.hom
  rw [hid, Category.id_comp, reassoc_of% hstep, reassoc_of% (hp₀.restrictAction_comp_hom g),
    Iso.hom_inv_id, Category.comp_id]

private lemma PartialMap.conjAut_toRationalMap {f : X ⤏ Y} [hf : RationalMap.IsEquivariant σX σY f]
    {p : X.PartialMap Y} (hp : p.toRationalMap = f) (g : G) :
    (PartialMap.conjAut σX σY g p).toRationalMap = f := by
  obtain ⟨p₀, hp₀, rfl⟩ := hf.exists_partialMap_isEquivariant
  exact Scheme.PartialMap.toRationalMap_eq_iff.mpr
    ((PartialMap.conjAut_equiv (Scheme.PartialMap.toRationalMap_eq_iff.mp hp) g).trans
      (PartialMap.conjAut_self_equiv g))

/-- For any `G`-equivariant rational map `f : X ⤏ Y`, its domain `f.domain` is `G`-invariant. -/
theorem RationalMap.isInvariant_domain (f : X ⤏ Y) [RationalMap.IsEquivariant σX σY f] :
    f.domain.IsInvariant σX :=
  Opens.IsInvariant.of_preimage_le fun g _ hx ↦
    let ⟨p, hp_mem, hp_eq⟩ := RationalMap.mem_domain.mp hx
    RationalMap.mem_domain.mpr
      ⟨PartialMap.conjAut σX σY g p, hp_mem, PartialMap.conjAut_toRationalMap hp_eq g⟩

namespace RationalMap

/-- For `X` reduced and `Y` separated, `f.toPartialMap` of an equivariant `f` is equivariant. -/
instance isEquivariant_toPartialMap [IsReduced X] [Scheme.IsSeparated Y]
    (f : X ⤏ Y) [hf : RationalMap.IsEquivariant σX σY f] :
    PartialMap.IsEquivariant σX σY f.toPartialMap := by
  have hdom : f.toPartialMap.domain.IsInvariant σX :=
    RationalMap.isInvariant_domain (σX := σX) (σY := σY) f
  obtain ⟨p₀, hp₀, hp₀f⟩ := hf.exists_partialMap_isEquivariant
  have hle : p₀.domain ≤ f.toPartialMap.domain := hp₀f ▸ p₀.le_domain_toRationalMap
  have hres := toPartialMap_hom_restrict_of_eq hp₀f hle; refine ⟨hdom, fun g ↦ ?_⟩
  have : IsDominant (X.homOfLE hle) := Opens.isDominant_homOfLE p₀.dense_domain hle
  refine ext_of_isDominant (ι := X.homOfLE hle) ?_
  rw [← Category.assoc,
    ← Opens.IsInvariant.restrictAction_hom_homOfLE hp₀.isInvariant_domain hdom hle g,
    Category.assoc, hres, hp₀.restrictAction_comp_hom g, ← Category.assoc, hres]

end RationalMap

/-- For `X` reduced and `Y` separated, `f` is `G`-equivariant iff `f.toPartialMap` is. -/
@[grind =]
theorem RationalMap.isEquivariant_iff_toPartialMap [IsReduced X] [Scheme.IsSeparated Y]
    (f : X ⤏ Y) :
    RationalMap.IsEquivariant σX σY f ↔ PartialMap.IsEquivariant σX σY f.toPartialMap :=
  ⟨fun _ ↦ inferInstance,
    fun _ ↦ ⟨⟨f.toPartialMap, inferInstance, f.toRationalMap_toPartialMap⟩⟩⟩

/-- Expanded `f.toPartialMap` equivariance criterion making `f.domain` invariance explicit. -/
theorem RationalMap.isEquivariant_iff_isInvariant_domain_and_toPartialMap [IsReduced X]
    [Scheme.IsSeparated Y] (f : X ⤏ Y) :
    RationalMap.IsEquivariant σX σY f ↔
      f.domain.IsInvariant σX ∧ PartialMap.IsEquivariant σX σY f.toPartialMap :=
  ⟨fun _ ↦ ⟨RationalMap.isInvariant_domain (σX := σX) (σY := σY) f, inferInstance⟩,
    fun ⟨_, h⟩ ↦ (RationalMap.isEquivariant_iff_toPartialMap (σX := σX) (σY := σY) f).mpr h⟩

namespace Hom

/-- A scheme morphism intertwining `σX` and `σY` defines a `G`-equivariant partial map. -/
theorem isEquivariant_toPartialMap_of_comm (f : X ⟶ Y)
    (hf : ∀ g : G, (σX g).asIso.hom ≫ f = f ≫ (σY g).asIso.hom) :
    PartialMap.IsEquivariant σX σY f.toPartialMap := by
  have htop : f.toPartialMap.domain.IsInvariant σX := Opens.IsInvariant.top σX
  refine ⟨htop, fun g ↦ ?_⟩
  change (restrictAction (Opens.IsInvariant.top σX) g).asIso.hom ≫ (⊤ : X.Opens).ι ≫ f =
    ((⊤ : X.Opens).ι ≫ f) ≫ (σY g).asIso.hom
  rw [← Category.assoc, restrictAction_asIso_hom_ι, Category.assoc, hf g, Category.assoc]

/-- For `X` reduced and `Y` separated, `f.toRationalMap` is equivariant iff `f` is equivariant. -/
theorem isEquivariant_toRationalMap_iff [IsReduced X] [Scheme.IsSeparated Y] (f : X ⟶ Y) :
    RationalMap.IsEquivariant σX σY f.toRationalMap ↔
      ∀ g : G, (σX g).asIso.hom ≫ f = f ≫ (σY g).asIso.hom := by
  refine ⟨fun hf g ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨p₀, hp₀, hp₀f⟩ := hf.exists_partialMap_isEquivariant
    have hp₀_eq : p₀.hom = p₀.domain.ι ≫ f :=
      (PartialMap.equiv_toPartialMap_iff_of_isSeparated (X ↘ ⊤_ Scheme) (Y ↘ ⊤_ Scheme)
        (Limits.terminal.hom_ext _ _)).mp (PartialMap.toRationalMap_eq_iff.mp hp₀f)
    have : IsDominant p₀.domain.ι := Opens.isDominant_ι p₀.dense_domain
    refine ext_of_isDominant (ι := p₀.domain.ι) ?_
    rw [← Category.assoc, ← restrictAction_asIso_hom_ι hp₀.isInvariant_domain g,
      Category.assoc, ← hp₀_eq, hp₀.restrictAction_comp_hom g, hp₀_eq, Category.assoc]
  · have : PartialMap.IsEquivariant σX σY f.toPartialMap := isEquivariant_toPartialMap_of_comm f hf
    infer_instance

end Hom

namespace PartialMap.IsEquivariant

/-- The identity partial map on `X` is `G`-equivariant. -/
instance id : PartialMap.IsEquivariant σX σX (PartialMap.id X) :=
  Hom.isEquivariant_toPartialMap_of_comm (𝟙 X) fun _ ↦ by simp

end PartialMap.IsEquivariant

namespace RationalMap.IsEquivariant

/-- The identity rational map on `X` is `G`-equivariant. -/
instance id : RationalMap.IsEquivariant σX σX (RationalMap.id X) :=
  PartialMap.isEquivariant_toRationalMap (PartialMap.id X)

end RationalMap.IsEquivariant

/-- Restricting an equivariant partial map to an invariant dense open preserves equivariance. -/
theorem PartialMap.IsEquivariant.restrict {f : X.PartialMap Y}
    [hf : PartialMap.IsEquivariant σX σY f]
    (U : X.Opens) (hU : Dense (U : Set X)) (hU' : U ≤ f.domain) (hUinv : U.IsInvariant σX) :
    PartialMap.IsEquivariant σX σY (f.restrict U hU hU') := by
  have hdom : (f.restrict U hU hU').domain.IsInvariant σX := hUinv; refine ⟨hdom, fun g ↦ ?_⟩
  change (restrictAction hUinv g).asIso.hom ≫ X.homOfLE hU' ≫ f.hom =
    (X.homOfLE hU' ≫ f.hom) ≫ (σY g).asIso.hom
  rw [Opens.IsInvariant.restrictAction_hom_homOfLE_assoc hUinv hf.isInvariant_domain hU' g,
    hf.restrictAction_comp_hom g, Category.assoc]

/-- Pullback composition of `G`-equivariant partial maps is `G`-equivariant. -/
theorem PartialMap.IsEquivariant.comp [PreirreducibleSpace X] [Nonempty Y]
    {f : X.PartialMap Y} [IsDominant f.hom] (hf : PartialMap.IsEquivariant σX σY f)
    {k : Y.PartialMap Z} (hk : PartialMap.IsEquivariant σY σZ k) :
    PartialMap.IsEquivariant σX σZ (f.comp k) := by
  let V₀ : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ k.domain
  have hV₀ : V₀.IsInvariant (restrictAction hf.isInvariant_domain) :=
    Opens.isInvariant_iff.mpr fun g ↦ by
      dsimp [V₀]
      rw [← Scheme.Hom.comp_preimage, hf.restrictAction_comp_hom g, Scheme.Hom.comp_preimage,
        hk.isInvariant_domain.preimage_eq g]
  let W : X.Opens := f.domain.ι ''ᵁ V₀
  have hW : W.IsInvariant σX := Opens.IsInvariant.image_ι hf.isInvariant_domain hV₀
  have hWdom : (f.comp k).domain.IsInvariant σX := hW; refine ⟨hWdom, fun g ↦ ?_⟩
  have h1 : (restrictAction hW g).asIso.hom ≫ (f.domain.ι.isoImage V₀).inv =
      (f.domain.ι.isoImage V₀).inv ≫ (restrictAction hV₀ g).asIso.hom := by
    rw [← cancel_mono V₀.ι, ← cancel_mono f.domain.ι]
    simp only [Category.assoc, restrictAction_asIso_hom_ι_assoc hV₀ g,
      restrictAction_asIso_hom_ι hf.isInvariant_domain g, f.domain.isoImage_ι_inv_ι_assoc]
    rw [homOfLE_ι_assoc, homOfLE_ι, restrictAction_asIso_hom_ι hW g]
  have h2 : (restrictAction hV₀ g).asIso.hom ≫ (f.hom ∣_ k.domain) =
      (f.hom ∣_ k.domain) ≫ (restrictAction hk.isInvariant_domain g).asIso.hom := by
    rw [← cancel_mono k.domain.ι, Category.assoc, morphismRestrict_ι,
      restrictAction_asIso_hom_ι_assoc hV₀, hf.restrictAction_comp_hom g, Category.assoc,
      restrictAction_asIso_hom_ι hk.isInvariant_domain g, morphismRestrict_ι_assoc]
  change (restrictAction hW g).asIso.hom ≫
      (f.domain.ι.isoImage V₀).inv ≫ (f.hom ∣_ k.domain) ≫ k.hom =
    ((f.domain.ι.isoImage V₀).inv ≫ (f.hom ∣_ k.domain) ≫ k.hom) ≫ (σZ g).asIso.hom
  rw [reassoc_of% h1, reassoc_of% h2, hk.restrictAction_comp_hom g, Category.assoc, Category.assoc]

/-- Pullback composition of a dominant equivariant rational map with an equivariant one. -/
theorem RationalMap.IsEquivariant.comp [PreirreducibleSpace X] [Nonempty Y]
    {f : X ⤏ Y} [f.IsDominant] (hf : RationalMap.IsEquivariant σX σY f)
    {k : Y ⤏ Z} (hk : RationalMap.IsEquivariant σY σZ k) :
    RationalMap.IsEquivariant σX σZ (f.comp k) := by
  obtain ⟨pf, hpf, rfl⟩ := hf.exists_partialMap_isEquivariant
  obtain ⟨pk, hpk, rfl⟩ := hk.exists_partialMap_isEquivariant
  have : IsDominant pf.hom := pf.isDominant_toRationalMap_iff.mp ‹_›
  exact ⟨⟨pf.comp pk, hpf.comp hpk, (RationalMap.toRationalMap_comp pf pk).symm⟩⟩

/-- Group inflation of a `G`-equivariant partial map along `ρ : H →* G`. -/
theorem PartialMap.IsEquivariant.comp_monoidHom {f : X.PartialMap Y}
    (hf : PartialMap.IsEquivariant σX σY f) (ρ : H →* G) :
    PartialMap.IsEquivariant (σX.comp ρ) (σY.comp ρ) f :=
  ⟨Opens.IsInvariant.comp hf.isInvariant_domain ρ, fun h ↦ by
    rw [Opens.IsInvariant.restrictAction_comp_apply]; exact hf.restrictAction_comp_hom (ρ h)⟩

/-- Group inflation of a `G`-equivariant rational map along `ρ : H →* G`. -/
theorem RationalMap.IsEquivariant.comp_monoidHom {f : X ⤏ Y}
    (hf : RationalMap.IsEquivariant σX σY f) (ρ : H →* G) :
    RationalMap.IsEquivariant (σX.comp ρ) (σY.comp ρ) f :=
  let ⟨p, hp, hpf⟩ := hf.exists_partialMap_isEquivariant
  ⟨⟨p, hp.comp_monoidHom ρ, hpf⟩⟩

/-- Over a trivial group, every partial map is equivariant. -/
theorem PartialMap.IsEquivariant.of_subsingleton [Subsingleton G] (f : X.PartialMap Y) :
    PartialMap.IsEquivariant σX σY f :=
  ⟨Opens.IsInvariant.of_subsingleton σX f.domain, fun g ↦ by
    rw [Subsingleton.elim g 1]; simp⟩

/-- Over a trivial group, every rational map is equivariant. -/
theorem RationalMap.IsEquivariant.of_subsingleton [Subsingleton G] (f : X ⤏ Y) :
    RationalMap.IsEquivariant σX σY f :=
  ⟨⟨f.representative, PartialMap.IsEquivariant.of_subsingleton f.representative,
    f.toRationalMap_representative⟩⟩

namespace PartialIso.IsEquivariant

/-- The identity partial isomorphism on `X` is `G`-equivariant. -/
instance refl : PartialIso.IsEquivariant σX σX (PartialIso.refl X) := by
  rw [PartialIso.isEquivariant_iff_toPartialMap, PartialIso.toPartialMap_refl]
  exact ⟨Opens.IsInvariant.top σX, Opens.IsInvariant.top σX, inferInstance⟩

/-- The inverse of a `G`-equivariant partial isomorphism is `G`-equivariant. -/
instance symm (e : X.PartialIso Y) [he : PartialIso.IsEquivariant σX σY e] :
    PartialIso.IsEquivariant σY σX e.symm := by
  refine ⟨he.isInvariant_target, he.isInvariant_source, fun g ↦ ?_⟩
  change (restrictAction he.isInvariant_target g).asIso.hom ≫ e.iso.inv =
    e.iso.inv ≫ (restrictAction he.isInvariant_source g).asIso.hom
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (he.restrictAction_comp_iso_hom g).symm

end PartialIso.IsEquivariant

/-- A partial isomorphism `e` is `G`-equivariant iff its inverse `e.symm` is `G`-equivariant. -/
theorem PartialIso.isEquivariant_symm_iff (e : X.PartialIso Y) :
    PartialIso.IsEquivariant σY σX e.symm ↔ PartialIso.IsEquivariant σX σY e :=
  ⟨fun _ ↦ PartialIso.IsEquivariant.symm e.symm, fun _ ↦ inferInstance⟩

/-- Restricting the source of an equivariant partial iso to an invariant dense open. -/
theorem PartialIso.IsEquivariant.restrictSource {e : X.PartialIso Y}
    [he : PartialIso.IsEquivariant σX σY e]
    (U : X.Opens) (hU : Dense (U : Set X)) (hU' : U ≤ e.source) (hUinv : U.IsInvariant σX) :
    PartialIso.IsEquivariant σX σY (e.restrictSource U hU hU') := by
  rw [PartialIso.isEquivariant_iff_toPartialMap, PartialIso.toPartialMap_restrictSource]
  refine ⟨hUinv, ?_, PartialMap.IsEquivariant.restrict U hU _ hUinv⟩
  have hpre : (e.source.ι ⁻¹ᵁ U).IsInvariant (restrictAction he.isInvariant_source) :=
    Opens.isInvariant_iff.mpr fun g ↦ by
      rw [← Scheme.Hom.comp_preimage, restrictAction_asIso_hom_ι he.isInvariant_source g,
        Scheme.Hom.comp_preimage, hUinv.preimage_eq g]
  have himg : (e.iso.hom ''ᵁ (e.source.ι ⁻¹ᵁ U)).IsInvariant
      (restrictAction he.isInvariant_target) :=
    Opens.isInvariant_iff.mpr fun g ↦ by
      have hsymm :=
        (PartialIso.IsEquivariant.symm (σX := σX) (σY := σY) e).restrictAction_comp_iso_hom g
      change (restrictAction he.isInvariant_target g).asIso.hom ≫ e.iso.inv =
        e.iso.inv ≫ (restrictAction he.isInvariant_source g).asIso.hom at hsymm
      change (restrictAction he.isInvariant_target g).asIso.hom ⁻¹ᵁ
          (e.iso.symm.inv ''ᵁ (e.source.ι ⁻¹ᵁ U)) =
        e.iso.symm.inv ''ᵁ (e.source.ι ⁻¹ᵁ U)
      rw [Scheme.Hom.inv_image (e := e.iso.symm), Iso.symm_hom, ← Scheme.Hom.comp_preimage,
        hsymm, Scheme.Hom.comp_preimage]
      exact congrArg (e.iso.inv ⁻¹ᵁ ·) (hpre.preimage_eq g)
  exact Opens.IsInvariant.image_ι he.isInvariant_target himg

/-- Restricting the target of an equivariant partial iso to an invariant dense open. -/
theorem PartialIso.IsEquivariant.restrictTarget {e : X.PartialIso Y}
    [PartialIso.IsEquivariant σX σY e]
    (V : Y.Opens) (hV : Dense (V : Set Y)) (hV' : V ≤ e.target) (hVinv : V.IsInvariant σY) :
    PartialIso.IsEquivariant σX σY (e.restrictTarget V hV hV') :=
  have : PartialIso.IsEquivariant σY σX (e.symm.restrictSource V hV hV') :=
    PartialIso.IsEquivariant.restrictSource (σX := σY) (σY := σX) V hV hV' hVinv
  PartialIso.IsEquivariant.symm (σX := σY) (σY := σX) (e.symm.restrictSource V hV hV')

private lemma PartialIso.IsEquivariant.trans' {e₁ : X.PartialIso Y} {e₂ : Y.PartialIso Z}
    (he₁ : PartialIso.IsEquivariant σX σY e₁) (he₂ : PartialIso.IsEquivariant σY σZ e₂)
    (he : e₁.target = e₂.source) : PartialIso.IsEquivariant σX σZ (e₁.trans' e₂ he) := by
  refine ⟨he₁.isInvariant_source, he₂.isInvariant_target, fun g ↦ ?_⟩
  have hmid : (restrictAction he₁.isInvariant_target g).asIso.hom ≫ (Y.isoOfEq he).hom =
      (Y.isoOfEq he).hom ≫ (restrictAction he₂.isInvariant_source g).asIso.hom := by
    rw [← cancel_mono e₂.source.ι, Category.assoc, isoOfEq_hom_ι,
      restrictAction_asIso_hom_ι he₁.isInvariant_target g, Category.assoc,
      restrictAction_asIso_hom_ι he₂.isInvariant_source g, isoOfEq_hom_ι_assoc]
  change (restrictAction he₁.isInvariant_source g).asIso.hom ≫
      e₁.iso.hom ≫ (Y.isoOfEq he).hom ≫ e₂.iso.hom =
    (e₁.iso.hom ≫ (Y.isoOfEq he).hom ≫ e₂.iso.hom) ≫
      (restrictAction he₂.isInvariant_target g).asIso.hom
  rw [reassoc_of% (he₁.restrictAction_comp_iso_hom g), reassoc_of% hmid,
    he₂.restrictAction_comp_iso_hom g, Category.assoc, Category.assoc]

/-- `PartialIso.trans` preserves `G`-equivariance on arbitrary schemes. -/
theorem PartialIso.IsEquivariant.trans {e₁ : X.PartialIso Y}
    (he₁ : PartialIso.IsEquivariant σX σY e₁)
    {e₂ : Y.PartialIso Z} (he₂ : PartialIso.IsEquivariant σY σZ e₂) :
    PartialIso.IsEquivariant σX σZ (e₁.trans e₂) := by
  have hd := e₁.dense_target.inter_of_isOpen_right e₂.dense_source e₂.source.2
  have hinv := he₁.isInvariant_target.inf he₂.isInvariant_source
  let e₁' := e₁.restrictTarget (e₁.target ⊓ e₂.source) hd inf_le_left
  let e₂' := e₂.restrictSource (e₁.target ⊓ e₂.source) hd inf_le_right
  have he₁' : PartialIso.IsEquivariant σX σY e₁' :=
    PartialIso.IsEquivariant.restrictTarget (σX := σX) (σY := σY) _ hd inf_le_left hinv
  have he₂' : PartialIso.IsEquivariant σY σZ e₂' :=
    PartialIso.IsEquivariant.restrictSource (σX := σY) (σY := σZ) _ hd inf_le_right hinv
  have he : e₁'.target = e₂'.source :=
    (PartialIso.restrictTarget_target e₁ _ hd inf_le_left).trans
      (PartialIso.restrictSource_source e₂ _ hd inf_le_right).symm
  have htrans : e₁.trans e₂ = e₁'.trans' e₂' he := rfl
  rw [htrans]; exact PartialIso.IsEquivariant.trans' he₁' he₂' he

/-- Group inflation of a `G`-equivariant partial isomorphism along `ρ : H →* G`. -/
theorem PartialIso.IsEquivariant.comp_monoidHom {e : X.PartialIso Y}
    (he : PartialIso.IsEquivariant σX σY e) (ρ : H →* G) :
    PartialIso.IsEquivariant (σX.comp ρ) (σY.comp ρ) e :=
  ⟨Opens.IsInvariant.comp he.isInvariant_source ρ,
    Opens.IsInvariant.comp he.isInvariant_target ρ, fun h ↦ by
      rw [Opens.IsInvariant.restrictAction_comp_apply, Opens.IsInvariant.restrictAction_comp_apply]
      exact he.restrictAction_comp_iso_hom (ρ h)⟩

/-- Over a trivial group, every partial isomorphism is equivariant. -/
theorem PartialIso.IsEquivariant.of_subsingleton [Subsingleton G] (e : X.PartialIso Y) :
    PartialIso.IsEquivariant σX σY e := by
  rw [PartialIso.isEquivariant_iff_toPartialMap]
  exact ⟨Opens.IsInvariant.of_subsingleton σX e.source,
    Opens.IsInvariant.of_subsingleton σY e.target, PartialMap.IsEquivariant.of_subsingleton _⟩

private noncomputable def PartialIso.conjAut (σX : G →* Aut X) (σY : G →* Aut Y) (g : G)
    (e : X.PartialIso Y) : X.PartialIso Y where
  source := (σX g).asIso.hom ⁻¹ᵁ e.source
  dense_source := e.dense_source.preimage (σX g).asIso.hom.isOpenEmbedding.isOpenMap
  target := (σY g).asIso.hom ⁻¹ᵁ e.target
  dense_target := e.dense_target.preimage (σY g).asIso.hom.isOpenEmbedding.isOpenMap
  iso := (σX g).asIso.hom.preimageIso e.source ≪≫ e.iso ≪≫
    ((σY g).asIso.hom.preimageIso e.target).symm

private lemma PartialIso.toPartialMap_conjAut (e : X.PartialIso Y) (g : G) :
    (PartialIso.conjAut σX σY g e).toPartialMap =
      PartialMap.conjAut σX σY g e.toPartialMap := by
  refine PartialMap.ext _ _ rfl ?_
  have hinv : ((σY g).asIso.hom.preimageIso e.target).inv ≫
      ((σY g).asIso.hom ⁻¹ᵁ e.target).ι = e.target.ι ≫ (σY g).asIso.inv := by
    rw [← cancel_mono (σY g).asIso.hom, Category.assoc, Scheme.Hom.preimageIso_inv_ι,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (((σX g).asIso.hom.preimageIso e.source).hom ≫ e.iso.hom ≫
      ((σY g).asIso.hom.preimageIso e.target).inv) ≫ ((σY g).asIso.hom ⁻¹ᵁ e.target).ι =
    (X.isoOfEq rfl).hom ≫ ((σX g).asIso.hom.preimageIso e.source).hom ≫
      (e.iso.hom ≫ e.target.ι) ≫ (σY g).asIso.inv
  simp only [Category.assoc, hinv, isoOfEq_rfl, Iso.refl_hom, Category.id_comp]

private lemma PartialIso.symm_conjAut (e : X.PartialIso Y) (g : G) :
    (PartialIso.conjAut σX σY g e).symm = PartialIso.conjAut σY σX g e.symm :=
  PartialIso.ext _ _ rfl rfl <| by
    ext1
    change (((σX g).asIso.hom.preimageIso e.source) ≪≫ e.iso ≪≫
        ((σY g).asIso.hom.preimageIso e.target).symm).symm.hom =
      (Y.isoOfEq rfl).hom ≫ (((σY g).asIso.hom.preimageIso e.target) ≪≫ e.iso.symm ≪≫
        ((σX g).asIso.hom.preimageIso e.source).symm).hom ≫ (X.isoOfEq rfl).hom
    simp

namespace RationalMap.IsEquivariant

/-- For `Y` reduced and `X` separated, the birational inverse of an equivariant `f` is too. -/
instance inv [IsReduced Y] [Scheme.IsSeparated X] (f : X ⤏ Y) [f.IsBirational]
    [hf : RationalMap.IsEquivariant σX σY f] : RationalMap.IsEquivariant σY σX f.inv := by
  -- Step 1: Conjugate `f.partialIso.symm` by `g` to verify it still represents `f.inv`.
  let e := f.partialIso
  have he_inv : ∀ g : G, (PartialMap.conjAut σY σX g e.symm.toPartialMap).toRationalMap = f.inv :=
    fun g ↦ by
      rw [← PartialIso.toPartialMap_conjAut e.symm g, ← PartialIso.symm_conjAut e g]
      have hfg : (PartialIso.conjAut σX σY g e).toRationalMap = e.toRationalMap := by
        rw [PartialIso.toRationalMap, PartialIso.toPartialMap_conjAut e g,
          PartialMap.conjAut_toRationalMap f.toRationalMap_partialIso g, f.toRationalMap_partialIso]
      change (PartialIso.conjAut σX σY g e).symm.toRationalMap = f.inv
      rw [PartialIso.toRationalMap_symm_congr hfg, ← f.inv_def]
  -- Step 2: Deduce `σY`-invariance of `f.inv.toPartialMap.domain`.
  have hdom : f.inv.toPartialMap.domain.IsInvariant σY :=
    Opens.IsInvariant.of_preimage_le fun g _ hy ↦ by
      obtain ⟨q, hq_mem, hq_eq⟩ := RationalMap.mem_domain.mp hy
      have hqe := PartialMap.toRationalMap_eq_iff.mp (hq_eq.trans f.inv_def)
      have hq_conj : (PartialMap.conjAut σY σX g q).toRationalMap = f.inv :=
        (PartialMap.toRationalMap_eq_iff.mpr (PartialMap.conjAut_equiv hqe g)).trans (he_inv g)
      exact RationalMap.mem_domain.mpr ⟨PartialMap.conjAut σY σX g q, hq_mem, hq_conj⟩
  -- Step 3: Check equivariance of `f.inv.toPartialMap` on the dense conjugate domain `Vg`.
  rw [RationalMap.isEquivariant_iff_toPartialMap]; refine ⟨hdom, fun g ↦ ?_⟩
  let pg := PartialMap.conjAut σY σX g e.symm.toPartialMap
  let Vg : Y.Opens := (σY g).asIso.hom ⁻¹ᵁ e.symm.toPartialMap.domain
  have hVg_le : Vg ≤ f.inv.toPartialMap.domain := he_inv g ▸ pg.le_domain_toRationalMap
  have he_le : e.symm.toPartialMap.domain ≤ f.inv.toPartialMap.domain :=
    f.inv_def.symm ▸ e.symm.toPartialMap.le_domain_toRationalMap
  have hres_pg : Y.homOfLE hVg_le ≫ f.inv.toPartialMap.hom = pg.hom :=
    toPartialMap_hom_restrict_of_eq (he_inv g) hVg_le
  have hres_e : Y.homOfLE he_le ≫ f.inv.toPartialMap.hom = e.symm.toPartialMap.hom :=
    toPartialMap_hom_restrict_of_eq f.inv_def.symm he_le
  have hcomm_le : Y.homOfLE hVg_le ≫ (restrictAction hdom g).asIso.hom =
      ((σY g).asIso.hom.preimageIso e.symm.toPartialMap.domain).hom ≫ Y.homOfLE he_le := by
    rw [← cancel_mono f.inv.toPartialMap.domain.ι, Category.assoc,
      restrictAction_asIso_hom_ι hdom g, homOfLE_ι_assoc, Category.assoc, homOfLE_ι,
      Scheme.Hom.preimageIso_hom_ι]
  have : IsDominant (Y.homOfLE hVg_le) := Opens.isDominant_homOfLE pg.dense_domain hVg_le
  refine ext_of_isDominant (ι := Y.homOfLE hVg_le) ?_
  rw [reassoc_of% hcomm_le, hres_e, ← Category.assoc, hres_pg]
  change _ = (((σY g).asIso.hom.preimageIso e.symm.toPartialMap.domain).hom ≫
      e.symm.toPartialMap.hom ≫ (σX g).asIso.inv) ≫ (σX g).asIso.hom
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end RationalMap.IsEquivariant

/-- `G`-birational equivalence of schemes is reflexive. -/
@[refl] theorem EquivariantBirational.refl (σX : G →* Aut X) : EquivariantBirational σX σX :=
  ⟨.refl X, inferInstance⟩

/-- `G`-birational equivalence of schemes is symmetric. -/
@[symm] theorem EquivariantBirational.symm (h : EquivariantBirational σX σY) :
    EquivariantBirational σY σX := let ⟨e, _⟩ := h; ⟨e.symm, inferInstance⟩

/-- `G`-birational equivalence of schemes is transitive. -/
@[trans] theorem EquivariantBirational.trans (h₁ : EquivariantBirational σX σY)
    (h₂ : EquivariantBirational σY σZ) : EquivariantBirational σX σZ :=
  let ⟨e₁, he₁⟩ := h₁
  let ⟨e₂, he₂⟩ := h₂
  ⟨e₁.trans e₂, he₁.trans he₂⟩

/-- Group inflation of `G`-birational equivalence along `ρ : H →* G`. -/
theorem EquivariantBirational.comp (h : EquivariantBirational σX σY) (ρ : H →* G) :
    EquivariantBirational (σX.comp ρ) (σY.comp ρ) :=
  let ⟨e, he⟩ := h; ⟨e, he.comp_monoidHom ρ⟩

/-- `G`-birational equivalence implies ordinary birational equivalence. -/
theorem EquivariantBirational.birational (h : EquivariantBirational σX σY) : X.Birational Y :=
  let ⟨e, _⟩ := h; ⟨e⟩

/-- Over a trivial group, `G`-birational equivalence coincides with ordinary birationality. -/
theorem equivariantBirational_iff_birational_of_subsingleton [Subsingleton G] :
    EquivariantBirational σX σY ↔ X.Birational Y :=
  ⟨EquivariantBirational.birational,
    fun ⟨e⟩ ↦ ⟨e, PartialIso.IsEquivariant.of_subsingleton e⟩⟩

/-- `G`-birational equivalence over `S` is reflexive. -/
theorem EquivariantBirationalOver.refl (σX : G →* Aut X) (sX : X ⟶ S) :
    EquivariantBirationalOver σX σX sX sX := by
  refine ⟨.refl X, inferInstance, ?_⟩
  change 𝟙 _ ≫ (⊤ : X.Opens).ι ≫ sX = (⊤ : X.Opens).ι ≫ sX; simp

/-- `G`-birational equivalence over `S` is symmetric. -/
theorem EquivariantBirationalOver.symm {sX : X ⟶ S} {sY : Y ⟶ S}
    (h : EquivariantBirationalOver σX σY sX sY) : EquivariantBirationalOver σY σX sY sX :=
  let ⟨e, _, heS⟩ := h; ⟨e.symm, inferInstance, heS.symm⟩

/-- `G`-birational equivalence over `S` is transitive. -/
theorem EquivariantBirationalOver.trans {sX : X ⟶ S} {sY : Y ⟶ S} {sZ : Z ⟶ S}
    (h₁ : EquivariantBirationalOver σX σY sX sY)
    (h₂ : EquivariantBirationalOver σY σZ sY sZ) : EquivariantBirationalOver σX σZ sX sZ :=
  let ⟨e₁, he₁, hS₁⟩ := h₁
  let ⟨e₂, he₂, hS₂⟩ := h₂
  ⟨e₁.trans e₂, he₁.trans he₂, hS₁.trans hS₂⟩

/-- Group inflation of `G`-birational equivalence over `S` along `ρ : H →* G`. -/
theorem EquivariantBirationalOver.comp {sX : X ⟶ S} {sY : Y ⟶ S}
    (h : EquivariantBirationalOver σX σY sX sY) (ρ : H →* G) :
    EquivariantBirationalOver (σX.comp ρ) (σY.comp ρ) sX sY :=
  let ⟨e, he, heS⟩ := h; ⟨e, he.comp_monoidHom ρ, heS⟩

/-- `G`-birational equivalence over `S` implies absolute `G`-birational equivalence. -/
theorem EquivariantBirationalOver.equivariantBirational {sX : X ⟶ S} {sY : Y ⟶ S}
    (h : EquivariantBirationalOver σX σY sX sY) : EquivariantBirational σX σY :=
  let ⟨e, he, _⟩ := h; ⟨e, he⟩

/-- `G`-birational equivalence over `S` implies ordinary `S`-birational equivalence. -/
theorem EquivariantBirationalOver.birationalOver {sX : X ⟶ S} {sY : Y ⟶ S}
    (h : EquivariantBirationalOver σX σY sX sY) : BirationalOver sX sY :=
  let ⟨e, _, heS⟩ := h; ⟨e, heS⟩

/-- Over a trivial group, `G`-birational equivalence over `S` coincides with `BirationalOver`. -/
theorem equivariantBirationalOver_iff_birationalOver_of_subsingleton [Subsingleton G]
    {sX : X ⟶ S} {sY : Y ⟶ S} :
    EquivariantBirationalOver σX σY sX sY ↔ BirationalOver sX sY :=
  ⟨EquivariantBirationalOver.birationalOver,
    fun ⟨e, heS⟩ ↦ ⟨e, PartialIso.IsEquivariant.of_subsingleton e, heS⟩⟩

namespace BirationalAut

/-- Canonical group homomorphism `G →* X.BirationalAut` induced by `σX : G →* Aut X`. -/
noncomputable def ofAction [IrreducibleSpace X] (σX : G →* Aut X) :
    G →* X.BirationalAut := Scheme.BirationalAut.ofAut.comp σX

/-- Definitional unfolding of `BirationalAut.ofAction` as `BirationalAut.ofAut.comp σX`. -/
theorem ofAction_def [IrreducibleSpace X] (σX : G →* Aut X) :
    ofAction σX = Scheme.BirationalAut.ofAut.comp σX := (rfl)

/-- Evaluating `BirationalAut.ofAction σX` at `g` yields `BirationalAut.ofAut (σX g)`. -/
@[simp, grind =]
theorem ofAction_apply [IrreducibleSpace X] (σX : G →* Aut X) (g : G) :
    ofAction σX g = Scheme.BirationalAut.ofAut (σX g) := (rfl)

/-- The underlying rational map of `BirationalAut.ofAction σX g` is `(σX g).asIso.hom`. -/
theorem coe_ofAction_apply [IrreducibleSpace X] (σX : G →* Aut X) (g : G) :
    (ofAction σX g : X ⤏ X) = (σX g).asIso.hom.toRationalMap := by simp

/-- `BirationalAut.ofAction σX` is injective when `X` is irreducible, reduced, separated. -/
theorem ofAction_injective [IrreducibleSpace X] [IsReduced X] [Scheme.IsSeparated X]
    {σX : G →* Aut X} (hσ : Function.Injective σX) :
    Function.Injective (ofAction σX) := Scheme.BirationalAut.ofAut_injective.comp hσ

end BirationalAut

end Properties

/-! ### Equivariant Cremona involution and non-equivariant translation witnesses -/

section Witnesses

private noncomputable def signRingHom : ℚ[X] →+* ℚ[X] :=
  Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)

private lemma signRingHom_comp_self : signRingHom.comp signRingHom = RingHom.id ℚ[X] := by
  apply Polynomial.ringHom_ext'
  · ext q; simp [signRingHom]
  · simp [signRingHom]

/-- The sign involution `X ↦ -X` as a regular automorphism of `Spec (.of ℚ[X])`. -/
noncomputable def signAut : Aut (Spec (.of ℚ[X])) :=
  let ν : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ[X] := CommRingCat.ofHom signRingHom
  have hν : ν ≫ ν = 𝟙 _ := CommRingCat.hom_ext signRingHom_comp_self
  have hid : Spec.map ν ≫ Spec.map ν = 𝟙 _ := by rw [← Spec.map_comp, hν, Spec.map_id]
  Aut.of { hom := Spec.map ν, inv := Spec.map ν, hom_inv_id := hid, inv_hom_id := hid }

/-- The sign automorphism `signAut` on `Spec (.of ℚ[X])` is an involution. -/
@[simp, grind =]
theorem signAut_mul_self : signAut * signAut = 1 := by
  ext1; ext1
  have hν : CommRingCat.ofHom signRingHom ≫ CommRingCat.ofHom signRingHom = 𝟙 _ :=
    CommRingCat.hom_ext signRingHom_comp_self
  change Spec.map (CommRingCat.ofHom signRingHom) ≫
    Spec.map (CommRingCat.ofHom signRingHom) = 𝟙 _
  rw [← Spec.map_comp, hν, Spec.map_id]

private lemma signAut_pow_mod_two (n : ℕ) : signAut ^ n = signAut ^ (n % 2) := by
  have h2 : signAut ^ 2 = 1 := by rw [sq, signAut_mul_self]
  conv_lhs => rw [← Nat.mod_add_div n 2]
  rw [pow_add, pow_mul, h2, one_pow, mul_one]

/-- The `Multiplicative (ZMod 2)` action on `Spec (.of ℚ[X])` sending the generator to
`signAut`. -/
noncomputable def signAction : Multiplicative (ZMod 2) →* Aut (Spec (.of ℚ[X])) where
  toFun g := signAut ^ g.toAdd.val
  map_one' := by change signAut ^ (0 : ZMod 2).val = 1; simp
  map_mul' g₁ g₂ := by
    change signAut ^ (g₁.toAdd + g₂.toAdd).val =
      signAut ^ g₁.toAdd.val * signAut ^ g₂.toAdd.val
    rw [ZMod.val_add, ← signAut_pow_mod_two, pow_add]

/-- Evaluating `signAction` at the generator `Multiplicative.ofAdd 1` gives `signAut`. -/
@[simp, grind =]
theorem signAction_ofAdd_one : signAction (Multiplicative.ofAdd 1) = signAut := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  change signAut ^ (1 : ZMod 2).val = signAut; rw [h1, pow_one]

private lemma multiplicative_zmod_two_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  have hval : g.toAdd.val = 0 ∨ g.toAdd.val = 1 := by have := ZMod.val_lt g.toAdd; omega
  rcases hval with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective (ZMod.val_injective 2 (by simpa using h0)))
  · have hv1 : (1 : ZMod 2).val = 1 := rfl
    exact Or.inr (Multiplicative.toAdd.injective (ZMod.val_injective 2 (h1.trans hv1.symm)))

/-- The punctured affine line `D(X) ⊆ Spec (.of ℚ[X])` is invariant under `signAction`. -/
theorem isInvariant_basicOpen_X_signAction : Opens.IsInvariant signAction
      (PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) : (Spec (.of ℚ[X])).Opens) := by
  have hsign : signAut.asIso.hom ⁻¹ᵁ
      (PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) : (Spec (.of ℚ[X])).Opens) =
      PrimeSpectrum.basicOpen (Polynomial.X : ℚ[X]) := by
    ext p; change signRingHom Polynomial.X ∉ p.asIdeal ↔ Polynomial.X ∉ p.asIdeal
    simp [signRingHom]
  refine Opens.isInvariant_iff.mpr fun g ↦ ?_
  rcases multiplicative_zmod_two_cases g with rfl | rfl
  · rw [map_one]; exact Scheme.Hom.id_preimage _
  · rw [signAction_ofAdd_one]; exact hsign

private abbrev LocX := Localization.Away (Polynomial.X : ℚ[X])

private noncomputable def ratToLoc : ℚ →+* LocX := (algebraMap ℚ[X] LocX).comp Polynomial.C

private lemma map_ratToLoc (θ : LocX →+* LocX) (r : ℚ) : θ (ratToLoc r) = ratToLoc r := by
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hunit : IsUnit (ratToLoc (r.den : ℚ)) := (IsUnit.mk0 _ hden0).map ratToLoc
  apply hunit.mul_right_cancel
  have hrel : r * (r.den : ℚ) = (r.num : ℚ) := ((div_eq_iff hden0).mp (Rat.num_div_den r)).symm
  have hden_eq : θ (ratToLoc (r.den : ℚ)) = ratToLoc (r.den : ℚ) := by simp [map_natCast]
  calc θ (ratToLoc r) * ratToLoc (r.den : ℚ)
      = θ (ratToLoc (r * (r.den : ℚ))) := by rw [map_mul, map_mul, hden_eq]
    _ = ratToLoc (r * (r.den : ℚ)) := by rw [hrel]; simp [map_intCast]
    _ = ratToLoc r * ratToLoc (r.den : ℚ) := map_mul ratToLoc _ _

private lemma locX_injective : Function.Injective (algebraMap ℚ[X] LocX) :=
  IsLocalization.injective _
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))

private noncomputable def uX : LocXˣ :=
  Units.mkOfMulEqOne (algebraMap ℚ[X] LocX Polynomial.X)
    (IsLocalization.Away.invSelf Polynomial.X) (IsLocalization.Away.mul_invSelf Polynomial.X)

private lemma locX_unit_eq (v : LocXˣ) :
    ∃ (c : ℚˣ) (n : ℤ), v = Units.map ratToLoc.toMonoidHom c * uX ^ n := by
  obtain ⟨⟨p, _, k, rfl⟩, hp⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : ℚ[X])) v.val
  obtain ⟨⟨q, _, m, rfl⟩, hq⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : ℚ[X])) v.inv
  have hpq : p * q = Polynomial.X ^ (k + m) := locX_injective <| by
    rw [map_mul, ← hp, ← hq, pow_add, map_mul]
    calc v.val * algebraMap ℚ[X] LocX (Polynomial.X ^ k) *
          (v.inv * algebraMap ℚ[X] LocX (Polynomial.X ^ m))
        = (v.val * v.inv) * (algebraMap ℚ[X] LocX (Polynomial.X ^ k) *
            algebraMap ℚ[X] LocX (Polynomial.X ^ m)) := by ring
      _ = _ := by rw [v.val_inv, one_mul]
  obtain ⟨j, _, u, hu⟩ :=
    (dvd_prime_pow (Polynomial.prime_X (R := ℚ)) (k + m)).mp ⟨q, hpq.symm⟩
  obtain ⟨_, ⟨cU, rfl⟩, hcu⟩ := Polynomial.isUnit_iff.mp (u⁻¹ : ℚ[X]ˣ).isUnit
  have hp_eq : p = Polynomial.C (cU : ℚ) * Polynomial.X ^ j := by
    calc p = p * (u : ℚ[X]) * ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) := by simp
      _ = Polynomial.C (cU : ℚ) * Polynomial.X ^ j := by rw [hu, ← hcu, mul_comm]
  subst hp_eq
  have hv_pow : v * uX ^ k = Units.map ratToLoc.toMonoidHom cU * uX ^ j := Units.ext <| by
    simpa [ratToLoc, uX, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] using hp
  refine ⟨cU, (j : ℤ) - (k : ℤ), ?_⟩
  rw [zpow_sub, ← mul_assoc, ← eq_mul_inv_iff_mul_eq.mpr (by simpa [zpow_natCast] using hv_pow)]

private lemma uX_pow_eq_ratUnit {c : ℚˣ} {l : ℕ}
    (h : uX ^ l = Units.map ratToLoc.toMonoidHom c) : l = 0 := by
  have hpoly : Polynomial.X ^ l = Polynomial.C (c : ℚ) := locX_injective <| by
    simpa [ratToLoc, uX, Units.val_pow_eq_pow_val, map_pow] using congrArg Units.val h
  simpa using congrArg Polynomial.natDegree hpoly

private lemma uX_zpow_eq_ratUnit {c : ℚˣ} {k : ℤ}
    (h : uX ^ k = Units.map ratToLoc.toMonoidHom c) : k = 0 := by
  rcases le_or_gt 0 k with hk | hk
  · have h0 := uX_pow_eq_ratUnit (c := c) (l := k.toNat)
      (by rwa [← zpow_natCast, Int.toNat_of_nonneg hk])
    omega
  · have hinv : uX ^ (-k).toNat = Units.map ratToLoc.toMonoidHom c⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, map_inv]
    have h0 := uX_pow_eq_ratUnit hinv; omega

private noncomputable def signLocHom : LocX →+* LocX :=
  let g : ℚ[X] →+* LocX := (algebraMap ℚ[X] LocX).comp signRingHom
  have hg : IsUnit (g Polynomial.X) := by
    have hneg : g Polynomial.X = -(uX : LocX) := by simp [g, signRingHom, uX]
    rw [hneg]; exact (-uX).isUnit
  IsLocalization.Away.lift (Polynomial.X : ℚ[X]) hg

private lemma signLocHom_algebraMap (p : ℚ[X]) :
    signLocHom (algebraMap ℚ[X] LocX p) = algebraMap ℚ[X] LocX (signRingHom p) := by
  dsimp [signLocHom]; exact IsLocalization.Away.lift_eq (x := (Polynomial.X : ℚ[X])) _ p

private lemma signLocHom_comm_aut {φ ψ : LocX →+* LocX} (hφψ : ψ.comp φ = RingHom.id LocX) :
    signLocHom.comp φ = φ.comp signLocHom := by
  -- Step 1: Express `φ(uX)` and `ψ(uX)` as scalar multiples of powers of `uX` and deduce `n = ±1`.
  obtain ⟨c, n, hc⟩ := locX_unit_eq (Units.map φ.toMonoidHom uX)
  obtain ⟨d, m, hd⟩ := locX_unit_eq (Units.map ψ.toMonoidHom uX)
  have hmap_rat (θ : LocX →+* LocX) (r : ℚˣ) :
      Units.map θ.toMonoidHom (Units.map ratToLoc.toMonoidHom r) =
        Units.map ratToLoc.toMonoidHom r := Units.ext (map_ratToLoc θ r)
  have hnm : n * m = 1 := by
    have hcalc : uX = Units.map ratToLoc.toMonoidHom (c * d ^ n) * uX ^ (m * n) := by
      calc uX = Units.map (ψ.comp φ).toMonoidHom uX := by rw [hφψ]; rfl
        _ = Units.map ψ.toMonoidHom (Units.map φ.toMonoidHom uX) := rfl
        _ = Units.map ratToLoc.toMonoidHom (c * d ^ n) * uX ^ (m * n) := by
          rw [hc, map_mul, hmap_rat, map_zpow, hd, mul_zpow, ← zpow_mul, ← mul_assoc,
            ← map_zpow, ← map_mul]
    have hz : uX ^ ((1 : ℤ) - m * n) = Units.map ratToLoc.toMonoidHom (c * d ^ n) := by
      rw [zpow_sub, zpow_one, mul_inv_eq_iff_eq_mul]; exact hcalc
    have h0 := uX_zpow_eq_ratUnit hz; rw [mul_comm m n] at h0; omega
  have hn : n = 1 ∨ n = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hnm
  -- Step 2: Check `signLocHom ∘ φ = φ ∘ signLocHom` on `ℚ` scalars and `X`.
  have hsign_uX : Units.map signLocHom.toMonoidHom uX = -uX :=
    Units.ext (by simp [signLocHom, signRingHom, uX])
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : ℚ[X]))
  apply Polynomial.ringHom_ext'
  · ext q; change signLocHom (φ (ratToLoc q)) = φ (signLocHom (ratToLoc q))
    have hνC : signLocHom (ratToLoc q) = ratToLoc q := by simp [ratToLoc, signLocHom, signRingHom]
    rw [map_ratToLoc φ q, hνC, map_ratToLoc φ q]
  · simp only [RingHom.coe_comp, Function.comp_apply]
    have hX : algebraMap ℚ[X] LocX Polynomial.X = (uX : LocX) := rfl
    have hφX : φ (uX : LocX) = ratToLoc c * ((uX ^ n : LocXˣ) : LocX) := congrArg Units.val hc
    have hνX : signLocHom (uX : LocX) = -(uX : LocX) := congrArg Units.val hsign_uX
    rw [hX, hνX, map_neg, hφX, map_mul, map_ratToLoc]
    rcases hn with rfl | rfl
    · simp [hνX]
    · have hinv : signLocHom ((uX⁻¹ : LocXˣ) : LocX) = -((uX⁻¹ : LocXˣ) : LocX) := by
        simpa [← map_inv] using congrArg (fun u : LocXˣ ↦ (u⁻¹ : LocXˣ).val) hsign_uX
      rw [zpow_neg_one]; simp [hinv]

private lemma comm_of_iso_specLoc {U : (Spec (.of ℚ[X])).Opens}
    (hU : U.IsInvariant signAction) (b : U.toScheme ≅ Spec (.of LocX))
    (hb : b.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] LocX)) = U.ι)
    (τ : U.toScheme ≅ U.toScheme) :
    (restrictAction hU (Multiplicative.ofAdd 1)).asIso.hom ≫ τ.hom =
      τ.hom ≫ (restrictAction hU (Multiplicative.ofAdd 1)).asIso.hom := by
  -- Step 1: Identify the restricted sign involution on `U` with `Spec.map signLocHom` via `b`.
  let ιLoc : CommRingCat.of ℚ[X] ⟶ CommRingCat.of LocX :=
    CommRingCat.ofHom (algebraMap ℚ[X] LocX)
  have hαb : (restrictAction hU (Multiplicative.ofAdd 1)).asIso.hom ≫ b.hom =
      b.hom ≫ Spec.map (CommRingCat.ofHom signLocHom) := by
    have hring : CommRingCat.ofHom signRingHom ≫ ιLoc = ιLoc ≫ CommRingCat.ofHom signLocHom :=
      CommRingCat.hom_ext (RingHom.ext fun p ↦ (signLocHom_algebraMap p).symm)
    have hb' : Spec.map ιLoc = b.inv ≫ U.ι := (Iso.eq_inv_comp b).mpr hb
    have : Mono (Spec.map ιLoc) := by rw [hb']; infer_instance
    rw [← cancel_mono (Spec.map ιLoc), Category.assoc, hb, restrictAction_asIso_hom_ι,
      signAction_ofAdd_one]
    change U.ι ≫ Spec.map (CommRingCat.ofHom signRingHom) =
      b.hom ≫ Spec.map (CommRingCat.ofHom signLocHom) ≫ Spec.map ιLoc
    rw [← hb, Category.assoc, ← Spec.map_comp, ← Spec.map_comp, hring]
  -- Step 2: Transfer `τ` to an automorphism of `LocX` and apply `signLocHom_comm_aut`.
  let τSpec : Spec (.of LocX) ≅ Spec (.of LocX) := b.symm ≪≫ τ ≪≫ b
  let φ : CommRingCat.of LocX ⟶ CommRingCat.of LocX := Spec.preimage τSpec.hom
  let ψ : CommRingCat.of LocX ⟶ CommRingCat.of LocX := Spec.preimage τSpec.inv
  have hφψ : ψ.hom.comp φ.hom = RingHom.id LocX := by
    have hsp : Spec.map (φ ≫ ψ) = Spec.map (𝟙 _) := by
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Iso.inv_hom_id, Spec.map_id]
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp hsp)
  have hτb : τ.hom ≫ b.hom = b.hom ≫ Spec.map φ := by
    rw [show Spec.map φ = τSpec.hom from Spec.map_preimage τSpec.hom]; simp [τSpec]
  have hcomm_map : Spec.map (CommRingCat.ofHom signLocHom) ≫ Spec.map φ =
      Spec.map φ ≫ Spec.map (CommRingCat.ofHom signLocHom) := by
    rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
    exact CommRingCat.hom_ext (signLocHom_comm_aut hφψ)
  rw [← cancel_mono b.hom, Category.assoc, hτb, reassoc_of% hαb, hcomm_map,
    Category.assoc, hαb, reassoc_of% hτb]

private lemma comm_of_iso_cremona {V₁ V₂ U : (Spec (.of ℚ[X])).Opens}
    (hs : V₁.IsInvariant signAction) (ht : V₂.IsInvariant signAction)
    (hU : U.IsInvariant signAction) (h₁ : V₁ = U) (h₂ : V₂ = U)
    (b : U.toScheme ≅ Spec (.of LocX))
    (hb : b.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] LocX)) = U.ι)
    (φiso : V₁.toScheme ≅ V₂.toScheme) (g : Multiplicative (ZMod 2)) :
    (restrictAction hs g).asIso.hom ≫ φiso.hom =
      φiso.hom ≫ (restrictAction ht g).asIso.hom := by
  subst h₁ h₂
  have hhs : hs = hU := Subsingleton.elim _ _
  have hht : ht = hU := Subsingleton.elim _ _; rw [hhs, hht]
  rcases multiplicative_zmod_two_cases g with rfl | rfl
  · simp
  · exact comm_of_iso_specLoc hU b hb φiso

namespace PartialIso

/-- The Cremona reciprocal involution on `Spec (.of ℚ[X])` is equivariant under `signAction`. -/
scoped instance isEquivariant_cremonaInvolution_signAction :
    PartialIso.IsEquivariant signAction signAction Scheme.PartialIso.cremonaInvolution := by
  have hU := isInvariant_basicOpen_X_signAction
  have hs : Scheme.PartialIso.cremonaInvolution.source.IsInvariant signAction :=
    Scheme.PartialIso.cremonaInvolution_source ▸ hU
  have ht : Scheme.PartialIso.cremonaInvolution.target.IsInvariant signAction :=
    Scheme.PartialIso.cremonaInvolution_target ▸ hU
  exact ⟨hs, ht, comm_of_iso_cremona hs ht hU Scheme.PartialIso.cremonaInvolution_source
    Scheme.PartialIso.cremonaInvolution_target (basicOpenIsoSpecAway (R := .of ℚ[X]) Polynomial.X)
    (basicOpenIsoSpecAway_hom_SpecMap (R := .of ℚ[X]) Polynomial.X)
    Scheme.PartialIso.cremonaInvolution.iso⟩

end PartialIso

namespace RationalMap

/-- The Cremona reciprocal rational map on `Spec (.of ℚ[X])` is equivariant under `signAction`. -/
scoped instance isEquivariant_cremonaInvolution_signAction :
    RationalMap.IsEquivariant signAction signAction
      Scheme.PartialIso.cremonaInvolution.toRationalMap :=
  have := PartialIso.isEquivariant_cremonaInvolution_signAction
  inferInstance

end RationalMap

/-- The regular translation automorphism `X ↦ X + 1` on `Spec (.of ℚ[X])`. -/
noncomputable def translationOneAut : Aut (Spec (.of ℚ[X])) :=
  let tPos : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ[X] :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1))
  let tNeg : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ[X] :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - 1))
  have h1 : tNeg ≫ tPos = 𝟙 _ := by
    ext1; apply Polynomial.ringHom_ext' <;> [ext q; skip] <;> simp [tPos, tNeg]
  have h2 : tPos ≫ tNeg = 𝟙 _ := by
    ext1; apply Polynomial.ringHom_ext' <;> [ext q; skip] <;> simp [tPos, tNeg]
  have hid1 : Spec.map tPos ≫ Spec.map tNeg = 𝟙 _ := by rw [← Spec.map_comp, h1, Spec.map_id]
  have hid2 : Spec.map tNeg ≫ Spec.map tPos = 𝟙 _ := by rw [← Spec.map_comp, h2, Spec.map_id]
  Aut.of { hom := Spec.map tPos, inv := Spec.map tNeg, hom_inv_id := hid1, inv_hom_id := hid2 }

/-- The translation map `X ↦ X + 1` on `Spec (.of ℚ[X])` is not `signAction`-equivariant. -/
theorem not_isEquivariant_translationOneAut_signAction :
    ¬ RationalMap.IsEquivariant signAction signAction
      translationOneAut.asIso.hom.toRationalMap := by
  rw [Hom.isEquivariant_toRationalMap_iff]; intro hcomm
  have h1 := hcomm (Multiplicative.ofAdd 1); rw [signAction_ofAdd_one] at h1
  let ν : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ[X] := CommRingCat.ofHom signRingHom
  let tPos : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ[X] :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1))
  have hsp : Spec.map (tPos ≫ ν) = Spec.map (ν ≫ tPos) := by
    rw [Spec.map_comp, Spec.map_comp]; exact h1
  have heval := congrArg (fun φ : CommRingCat.of ℚ[X] ⟶ CommRingCat.of ℚ[X] ↦
    Polynomial.eval 0 (φ.hom Polynomial.X)) (Spec.map_inj.mp hsp)
  simp [ν, tPos, signRingHom] at heval; norm_num at heval

/-- Active witness: a `signAction`-equivariant element of `Bir` outside `ofAut.range`. -/
theorem BirationalAut.exists_isEquivariant_notMem_range_ofAut :
    ∃ f : (Spec (.of ℚ[X])).BirationalAut,
      RationalMap.IsEquivariant signAction signAction (f : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X])) ∧
        f ∉ (Scheme.BirationalAut.ofAut (X := Spec (.of ℚ[X]))).range :=
  ⟨Scheme.BirationalAut.cremonaInvolution,
    by
      rw [Scheme.BirationalAut.coe_cremonaInvolution]
      exact RationalMap.isEquivariant_cremonaInvolution_signAction,
    Scheme.BirationalAut.cremonaInvolution_notMem_range_ofAut⟩

/-- Separation witness: a birational rational self-map that is not `signAction`-equivariant. -/
theorem RationalMap.exists_isBirational_not_isEquivariant :
    ∃ f : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X]),
      f.IsBirational ∧ ¬ RationalMap.IsEquivariant signAction signAction f :=
  ⟨translationOneAut.asIso.hom.toRationalMap, inferInstance,
    not_isEquivariant_translationOneAut_signAction⟩

/-- Negative witness: a rational self-map of `Spec (.of ℚ[X])` that is not equivariant. -/
theorem RationalMap.exists_not_isEquivariant :
    ∃ f : Spec (.of ℚ[X]) ⤏ Spec (.of ℚ[X]),
      ¬ RationalMap.IsEquivariant signAction signAction f :=
  let ⟨f, _, hnot⟩ := exists_isBirational_not_isEquivariant; ⟨f, hnot⟩

end Witnesses

end PaperLib.AlgebraicGeometry.Birational
