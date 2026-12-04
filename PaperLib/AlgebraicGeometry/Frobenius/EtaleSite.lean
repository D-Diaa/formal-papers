/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Twist
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic

import TauCeti.AlgebraicGeometry.Frobenius.Perfect
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified

/-!
# Infinitesimal Lifting, Étale Rigidity, and Small-Site Invariance along Frobenii

Because universal homeomorphisms have the left lifting property with respect to étale morphisms
(`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.hasLiftingProperty_of_etale`) and étale
morphisms are formally unramified and locally of finite type, every commutative square from a
universal homeomorphism into an étale morphism admits a *unique* diagonal filler. Under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module (in namespace
`PaperLib.AlgebraicGeometry.Frobenius`) packages that unique lifting principle, establishes
finite-limit preservation, cover-preservation, and continuity of small-étale base change
`f.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` for both the small étale and small Nisnevich
Grothendieck topologies, and proves the Frobenius twist trivialization
`𝟭 S.Etale ≅ (F_S^n).smallEtaleBaseChange` together with the resulting site and sheaf equivalences
for `S.smallEtaleTopology` and `S.smallNisnevichTopology`.

## Main definitions

* `PaperLib.AlgebraicGeometry.Frobenius.overPullbackHomEquiv`: hom-set bijection
  `(A ⟶ B) ≃ ((Over.pullback f).obj A ⟶ (Over.pullback f).obj B)` for a universal homeomorphism
  `f : X ⟶ Y` and an étale `Y`-scheme `B`.
* `PaperLib.AlgebraicGeometry.Frobenius.smallEtaleObjLeftIso`: canonical underlying-scheme
  identification `(g.smallEtaleBaseChange.obj U).left ≅ U ×_Y X`.
* `PaperLib.AlgebraicGeometry.Frobenius.smallEtaleSliceFullyFaithful`: full faithfulness of the
  slice functor `Over U ⥤ Over (f.smallEtaleBaseChange.obj U)` for a universal homeomorphism `f`.
* `PaperLib.AlgebraicGeometry.Frobenius.iterateRelativeFrobeniusForgetIso`,
  `PaperLib.AlgebraicGeometry.Frobenius.iterateRelativeFrobeniusSmallEtaleIso`,
  `PaperLib.AlgebraicGeometry.Frobenius.relativeFrobeniusForgetIso`, and
  `PaperLib.AlgebraicGeometry.Frobenius.relativeFrobeniusSmallEtaleIso`: natural isomorphisms
  `Scheme.Etale.forget S ≅ Scheme.Etale.forget S ⋙ Over.pullback (F_S^n)` and
  `𝟭 S.Etale ≅ (F_S^n).smallEtaleBaseChange` (and for `n = 1`) assembled from relative Frobenii.
* `PaperLib.AlgebraicGeometry.Frobenius.iterateFrobeniusSmallEtaleEquiv`,
  `PaperLib.AlgebraicGeometry.Frobenius.iterateFrobeniusSmallEtaleSheafEquiv`, and
  `PaperLib.AlgebraicGeometry.Frobenius.iterateFrobeniusSmallNisnevichSheafEquiv`: induced
  self-equivalence of `S.Etale` and sheaf-category equivalences for `S.smallEtaleTopology` and
  `S.smallNisnevichTopology`.

## Main results

* `PaperLib.AlgebraicGeometry.Frobenius.existsUnique_lift_of_isUniversalHomeomorphism_of_etale`:
  unique diagonal filler `∃! l : Y ⟶ W, f ≫ l = σ ∧ l ≫ p = t` from a universal homeomorphism `f`
  to an étale morphism `p`.
* `PaperLib.AlgebraicGeometry.Frobenius.preservesFiniteLimits_smallEtaleBaseChange`,
  `PaperLib.AlgebraicGeometry.Frobenius.coverPreserving_smallEtaleBaseChange`,
  `PaperLib.AlgebraicGeometry.Frobenius.isContinuous_smallEtaleBaseChange`,
  `PaperLib.AlgebraicGeometry.Frobenius.coverPreserving_smallNisnevich_smallEtaleBaseChange`, and
  `PaperLib.AlgebraicGeometry.Frobenius.isContinuous_smallNisnevich_smallEtaleBaseChange`:
  finite-limit preservation, cover-preservation, and site continuity of `g.smallEtaleBaseChange`
  for both the small étale and small Nisnevich topologies.
* `PaperLib.AlgebraicGeometry.Frobenius.isEquivalence_iterateFrobenius_smallEtaleBaseChange` and
  `PaperLib.AlgebraicGeometry.Frobenius.isEquivalence_frobenius_smallEtaleBaseChange`: equivalence
  of small étale categories along `(F_S^n)^*` and `F_S^*`.
* `PaperLib.AlgebraicGeometry.Frobenius.isDenseSubsite_iterateFrobeniusSmallEtaleEquiv_inverse` and
  `isDenseSubsite_smallNisnevich_iterateFrobeniusSmallEtaleEquiv_inverse`: dense-subsite property
  for the quasi-inverse of `iterateFrobeniusSmallEtaleEquiv` on both sites.
* `PaperLib.AlgebraicGeometry.Frobenius.exists_nonIso_frobenius_isEquivalence_smallEtaleBaseChange`:
  sharpness witness on `𝔸¹_{𝔽_p} = Spec 𝔽_p[X]`, whose Frobenius is not an isomorphism yet
  induces an equivalence on `(Spec 𝔽_p[X]).Etale`.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. IV: Étude locale des schémas
  et des morphismes de schémas (Quatrième partie)* (1967), Publications Mathématiques de l'IHÉS 32,
  5-361, §18.1 (Topological invariance of the étale site), doi:10.1007/bf02732123, MR238860, Zbl
  0153.22301.
* [M. Artin, A. Grothendieck, and J.-L. Verdier, *Séminaire de géométrie algébrique du Bois-Marie
  1963–1964: Théorie des topos et cohomologie étale des schémas (SGA 4), Tome 1*][sga-4-tome-1]
  (1972), Lecture Notes in Mathematics 269, Exposés II–IV, doi:10.1007/bfb0081551, Zbl 0234.00007.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Grundlehren der
  mathematischen Wissenschaften 332, Ch. 17–18, doi:10.1007/3-540-27950-4.
* F. Morel and V. Voevodsky, *𝔸¹-homotopy theory of schemes*, Publ. Math. IHÉS 90 (1999), §3.1.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 04DZ (topological
  invariance of the small étale site) and 0EBS (relative Frobenius of an étale morphism).

## Tags

universal homeomorphism, étale morphism, small étale site, small Nisnevich site, Frobenius
-/

public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry.Frobenius

noncomputable section

/-! ### Unique diagonal lifting and hom-set bijections along universal homeomorphisms -/

section LiftingAndSite

variable {X Y V W : Scheme.{u}}

/-- **Unique diagonal lifting of universal homeomorphisms against étale morphisms.** For every
universal homeomorphism `f : X ⟶ Y`, every étale morphism `p : W ⟶ V`, and every commutative
square `σ ≫ p = f ≫ t`, there exists a unique morphism `l : Y ⟶ W` with `f ≫ l = σ` and
`l ≫ p = t`. -/
theorem existsUnique_lift_of_isUniversalHomeomorphism_of_etale (f : X ⟶ Y)
    [IsUniversalHomeomorphism f] (p : W ⟶ V) [Etale p] (σ : X ⟶ W) (t : Y ⟶ V)
    (hsq : σ ≫ p = f ≫ t) :
    ∃! l : Y ⟶ W, f ≫ l = σ ∧ l ≫ p = t := by
  have sq : CommSq σ f p t := ⟨hsq⟩
  refine ⟨sq.lift, ⟨sq.fac_left, sq.fac_right⟩, fun l ⟨hl₁, hl₂⟩ ↦ ?_⟩
  exact AlgebraicGeometry.ext_of_surjective_of_formallyUnramified p
    (hl₂.trans sq.fac_right.symm) f (hl₁.trans sq.fac_left.symm)

/-- For a universal homeomorphism `f : X ⟶ Y`, a scheme `A` over `Y`, and an étale scheme `B` over
`Y`, base change along `f` induces a bijection on morphisms over `Y` vs. over `X`. -/
def overPullbackHomEquiv (f : X ⟶ Y) [IsUniversalHomeomorphism f]
    (A B : CategoryTheory.Over Y) [Etale B.hom] :
    (A ⟶ B) ≃
      ((CategoryTheory.Over.pullback f).obj A ⟶ (CategoryTheory.Over.pullback f).obj B) :=
  Equiv.ofBijective _ (IsUniversalHomeomorphism.overPullback_map_bijective f)

/-- Definitional unfolding of `overPullbackHomEquiv` via `Equiv.ofBijective` and
`IsUniversalHomeomorphism.overPullback_map_bijective`. -/
theorem overPullbackHomEquiv_def (f : X ⟶ Y) [IsUniversalHomeomorphism f]
    (A B : CategoryTheory.Over Y) [Etale B.hom] :
    overPullbackHomEquiv f A B =
      Equiv.ofBijective _ (IsUniversalHomeomorphism.overPullback_map_bijective f) :=
  (rfl)

/-- Applying `overPullbackHomEquiv f A B` to a morphism `g : A ⟶ B` over `Y` yields
`(CategoryTheory.Over.pullback f).map g`. -/
@[simp, grind =]
theorem overPullbackHomEquiv_apply (f : X ⟶ Y) [IsUniversalHomeomorphism f]
    {A B : CategoryTheory.Over Y} [Etale B.hom] (g : A ⟶ B) :
    overPullbackHomEquiv f A B g = (CategoryTheory.Over.pullback f).map g :=
  (rfl)

/-- Applying `CategoryTheory.Over.pullback f` to `(overPullbackHomEquiv f A B).symm h` recovers
the morphism `h` over `X`. -/
@[simp, grind =]
theorem map_overPullbackHomEquiv_symm (f : X ⟶ Y) [IsUniversalHomeomorphism f]
    {A B : CategoryTheory.Over Y} [Etale B.hom]
    (h : (CategoryTheory.Over.pullback f).obj A ⟶ (CategoryTheory.Over.pullback f).obj B) :
    (CategoryTheory.Over.pullback f).map ((overPullbackHomEquiv f A B).symm h) = h :=
  (overPullbackHomEquiv f A B).apply_symm_apply h

/-! ### Finite-limit preservation, cover-preservation, and continuity on small sites -/

/-- Canonical underlying-scheme identification `(g.smallEtaleBaseChange.obj U).left ≅ U ×_Y X`
induced by `g.smallEtaleBaseChangeCompForgetIso`. -/
def smallEtaleObjLeftIso (g : X ⟶ Y) (U : Y.Etale) :
    (g.smallEtaleBaseChange.obj U).left ≅ pullback U.hom g :=
  (CategoryTheory.Over.forget X).mapIso (g.smallEtaleBaseChangeCompForgetIso.app U)

/-- The forward morphism of `smallEtaleObjLeftIso g U` intertwines `pullback.snd U.hom g` with
the structure morphism `(g.smallEtaleBaseChange.obj U).hom`. -/
@[reassoc (attr := simp), grind =]
theorem smallEtaleObjLeftIso_hom_snd (g : X ⟶ Y) (U : Y.Etale) :
    (smallEtaleObjLeftIso g U).hom ≫ pullback.snd U.hom g = (g.smallEtaleBaseChange.obj U).hom :=
  CategoryTheory.Over.w (g.smallEtaleBaseChangeCompForgetIso.hom.app U)

/-- The inverse morphism of `smallEtaleObjLeftIso g U` intertwines
`(g.smallEtaleBaseChange.obj U).hom` with `pullback.snd U.hom g`. -/
@[reassoc (attr := simp), grind =]
theorem smallEtaleObjLeftIso_inv_hom (g : X ⟶ Y) (U : Y.Etale) :
    (smallEtaleObjLeftIso g U).inv ≫ (g.smallEtaleBaseChange.obj U).hom = pullback.snd U.hom g :=
  CategoryTheory.Over.w (g.smallEtaleBaseChangeCompForgetIso.inv.app U)

private theorem overPullback_isPullback {S₁ S₂ : Scheme.{u}} (g : S₁ ⟶ S₂)
    {A B : CategoryTheory.Over S₂} (v : A ⟶ B) :
    IsPullback (((CategoryTheory.Over.pullback g).map v).left)
      (pullback.fst A.hom g) (pullback.fst B.hom g) v.left := by
  have hfst : ((CategoryTheory.Over.pullback g).map v).left ≫ pullback.fst B.hom g =
      pullback.fst A.hom g ≫ v.left := pullback.lift_fst _ _ _
  have hsnd : ((CategoryTheory.Over.pullback g).map v).left ≫ pullback.snd B.hom g =
      pullback.snd A.hom g := pullback.lift_snd _ _ _
  have hv : v.left ≫ B.hom = A.hom := CategoryTheory.Over.w v
  refine IsPullback.of_right ?_ hfst (IsPullback.of_hasPullback B.hom g).flip
  have hA := (IsPullback.of_hasPullback A.hom g).flip
  rwa [hsnd, hv]

private theorem isPullback_smallEtaleBaseChange_map_aux (g : X ⟶ Y) {Z U : Y.Etale} (u : Z ⟶ U) :
    IsPullback (((Scheme.Etale.forget X).map (g.smallEtaleBaseChange.map u)).left)
      ((smallEtaleObjLeftIso g Z).hom ≫ pullback.fst ((Scheme.Etale.forget Y).obj Z).hom g)
      ((smallEtaleObjLeftIso g U).hom ≫ pullback.fst ((Scheme.Etale.forget Y).obj U).hom g)
      (((Scheme.Etale.forget Y).map u).left) := by
  have hraw := overPullback_isPullback g ((Scheme.Etale.forget Y).map u)
  let eZ : pullback ((Scheme.Etale.forget Y).obj Z).hom g ≅
      ((Scheme.Etale.forget X).obj (g.smallEtaleBaseChange.obj Z)).left :=
    (smallEtaleObjLeftIso g Z).symm
  let eU : pullback ((Scheme.Etale.forget Y).obj U).hom g ≅
      ((Scheme.Etale.forget X).obj (g.smallEtaleBaseChange.obj U)).left :=
    (smallEtaleObjLeftIso g U).symm
  have hnat : ((Scheme.Etale.forget X).map (g.smallEtaleBaseChange.map u)).left ≫ eU.inv =
      eZ.inv ≫ ((CategoryTheory.Over.pullback g).map ((Scheme.Etale.forget Y).map u)).left :=
    congrArg CommaMorphism.left (g.smallEtaleBaseChangeCompForgetIso.hom.naturality u)
  refine hraw.of_iso eZ eU (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono eU.inv, Category.assoc, Category.assoc, hnat, eZ.hom_inv_id_assoc,
      eU.hom_inv_id]
    exact Category.comp_id _
  · exact (Category.comp_id _).trans (eZ.hom_inv_id_assoc _).symm
  · exact (Category.comp_id _).trans (eU.hom_inv_id_assoc _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Base change `g.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` along any morphism of schemes
preserves finite limits (scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance preservesFiniteLimits_smallEtaleBaseChange (g : X ⟶ Y) :
    PreservesFiniteLimits g.smallEtaleBaseChange := by
  have hcomp : PreservesFiniteLimits (g.smallEtaleBaseChange ⋙ Scheme.Etale.forget X) :=
    preservesFiniteLimits_of_natIso g.smallEtaleBaseChangeCompForgetIso.symm
  have : ∀ (J : Type) [SmallCategory J] [FinCategory J],
      ReflectsLimitsOfShape J (Scheme.Etale.forget X) := fun J _ _ ↦ by
    have : (Scheme.Etale.forget X).Full := inferInstance
    have : (Scheme.Etale.forget X).Faithful := inferInstance
    infer_instance
  exact ⟨fun J _ _ ↦
    preservesLimitsOfShape_of_reflects_of_preserves g.smallEtaleBaseChange (Scheme.Etale.forget X)⟩

/-- Base change `g.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` preserves covering sieves for the
small étale topology. -/
theorem coverPreserving_smallEtaleBaseChange (g : X ⟶ Y) :
    CoverPreserving Y.smallEtaleTopology X.smallEtaleTopology g.smallEtaleBaseChange where
  cover_preserve {U} R hR := by
    obtain ⟨ι, Z, u, huniv, hle⟩ : ∃ (ι : Type (u + 1)) (Z : ι → Y.Etale) (u : ∀ i, Z i ⟶ U),
        (⋃ i, Set.range (u i).left) = Set.univ ∧ Sieve.ofArrows Z u ≤ R := by
      obtain ⟨ι, Z, u, hu⟩ := R.arrows.exists_eq_ofArrows
      refine ⟨ι, Z, u, ?_, by rw [Sieve.ofArrows, ← hu, Sieve.generate_sieve]⟩
      exact (Scheme.ofArrows_mem_smallEtaleTopology_iff u).1
        (by rwa [Sieve.ofArrows, ← hu, Sieve.generate_sieve])
    refine X.smallEtaleTopology.superset_covering
      (S := Sieve.ofArrows (fun i ↦ g.smallEtaleBaseChange.obj (Z i))
        (fun i ↦ g.smallEtaleBaseChange.map (u i))) ?_ ?_
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro W v ⟨i⟩
      exact Sieve.image_mem_functorPushforward g.smallEtaleBaseChange R
        (hle _ (Sieve.ofArrows_mk Z u i))
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext w
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      let pU : ((Scheme.Etale.forget X).obj (g.smallEtaleBaseChange.obj U)).left ⟶
          ((Scheme.Etale.forget Y).obj U).left :=
        (smallEtaleObjLeftIso g U).hom ≫ pullback.fst ((Scheme.Etale.forget Y).obj U).hom g
      have hw : pU w ∈ (⋃ i, Set.range (u i).left) := by rw [huniv]; trivial
      obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hw
      have hpb := isPullback_smallEtaleBaseChange_map_aux g (u i)
      obtain ⟨q, hq₁, -⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := pU) (g := ((Scheme.Etale.forget Y).map (u i)).left) w z hz.symm
      refine ⟨i, hpb.isoPullback.inv q, ?_⟩
      have hcomp := congrArg (fun k ↦ k q) hpb.isoPullback_inv_fst
      exact hcomp.trans hq₁

section
open scoped PaperLib.AlgebraicGeometry.Frobenius

/-- Base change `g.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` is a continuous functor of sites for
the small étale topology (scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance isContinuous_smallEtaleBaseChange (g : X ⟶ Y) :
    g.smallEtaleBaseChange.IsContinuous Y.smallEtaleTopology X.smallEtaleTopology := by
  have : RepresentablyFlat g.smallEtaleBaseChange := flat_of_preservesFiniteLimits _
  exact (Functor.isContinuous_iff_coverPreserving).2 (coverPreserving_smallEtaleBaseChange g)

end

/-- Base change `g.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` preserves covering sieves for the
small Nisnevich topology. -/
theorem coverPreserving_smallNisnevich_smallEtaleBaseChange (g : X ⟶ Y) :
    CoverPreserving Y.smallNisnevichTopology X.smallNisnevichTopology g.smallEtaleBaseChange where
  cover_preserve {U} R hR := by
    rw [Scheme.mem_smallNisnevichTopology_iff] at hR
    obtain ⟨ι, Z, u, hnis, hle⟩ := hR
    refine X.smallNisnevichTopology.superset_covering
      (S := Sieve.ofArrows (fun i ↦ g.smallEtaleBaseChange.obj (Z i))
        (fun i ↦ g.smallEtaleBaseChange.map (u i))) ?_ ?_
    · rw [Sieve.ofArrows, Sieve.generate_le_iff]
      rintro W v ⟨i⟩
      exact Sieve.image_mem_functorPushforward g.smallEtaleBaseChange R
        (hle _ (Sieve.ofArrows_mk Z u i))
    · rw [Scheme.ofArrows_mem_smallNisnevichTopology_iff]
      exact hnis.of_isPullback
        ((smallEtaleObjLeftIso g U).hom ≫ pullback.fst ((Scheme.Etale.forget Y).obj U).hom g)
        (fun i ↦ ((Scheme.Etale.forget X).map (g.smallEtaleBaseChange.map (u i))).left)
        (fun i ↦ (smallEtaleObjLeftIso g (Z i)).hom ≫
          pullback.fst ((Scheme.Etale.forget Y).obj (Z i)).hom g)
        fun i ↦ isPullback_smallEtaleBaseChange_map_aux g (u i)

section
open scoped PaperLib.AlgebraicGeometry.Frobenius

/-- Base change `g.smallEtaleBaseChange : Y.Etale ⥤ X.Etale` is a continuous functor of sites for
the small Nisnevich topology (scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance isContinuous_smallNisnevich_smallEtaleBaseChange (g : X ⟶ Y) :
    g.smallEtaleBaseChange.IsContinuous Y.smallNisnevichTopology X.smallNisnevichTopology := by
  have : RepresentablyFlat g.smallEtaleBaseChange := flat_of_preservesFiniteLimits _
  exact (Functor.isContinuous_iff_coverPreserving).2
    (coverPreserving_smallNisnevich_smallEtaleBaseChange g)

end

/-- For a universal homeomorphism `f : X ⟶ Y` and an étale `Y`-scheme `U : Y.Etale`, the induced
slice functor `Over U ⥤ Over (f.smallEtaleBaseChange.obj U)` is fully faithful. -/
def smallEtaleSliceFullyFaithful (f : X ⟶ Y) [IsUniversalHomeomorphism f] (U : Y.Etale) :
    (CategoryTheory.Over.post f.smallEtaleBaseChange (X := U)).FullyFaithful where
  preimage {A B} h := CategoryTheory.Over.homMk
    ((Functor.FullyFaithful.ofFullyFaithful f.smallEtaleBaseChange).preimage h.left)
    (f.smallEtaleBaseChange.map_injective <| by
      simpa using CategoryTheory.Over.w h)
  map_preimage {A B} h := by
    ext1
    exact (Functor.FullyFaithful.ofFullyFaithful f.smallEtaleBaseChange).map_preimage h.left
  preimage_map {A B} g := by
    ext1
    exact (Functor.FullyFaithful.ofFullyFaithful f.smallEtaleBaseChange).preimage_map g.left

/-- For a universal homeomorphism `f : X ⟶ Y` and `U : Y.Etale`, the induced slice functor
`CategoryTheory.Over.post f.smallEtaleBaseChange` is full (scoped in
`PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance full_smallEtaleSlice (f : X ⟶ Y) [IsUniversalHomeomorphism f] (U : Y.Etale) :
    (CategoryTheory.Over.post f.smallEtaleBaseChange (X := U)).Full :=
  (smallEtaleSliceFullyFaithful f U).full

/-- For a universal homeomorphism `f : X ⟶ Y` and `U : Y.Etale`, the induced slice functor
`CategoryTheory.Over.post f.smallEtaleBaseChange` is faithful (scoped in
`PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance faithful_smallEtaleSlice (f : X ⟶ Y) [IsUniversalHomeomorphism f] (U : Y.Etale) :
    (CategoryTheory.Over.post f.smallEtaleBaseChange (X := U)).Faithful :=
  (smallEtaleSliceFullyFaithful f U).faithful

end LiftingAndSite

/-! ### Trivialization of Frobenius twists on the small étale and small Nisnevich sites -/

section FrobeniusTwistTrivialization

open scoped PaperLib.AlgebraicGeometry.Frobenius

variable (S : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private theorem cancelRight_smallEtale_hom_app_left_comp {g : S ⟶ S}
    (β : Scheme.Etale.forget S ≅ Scheme.Etale.forget S ⋙ CategoryTheory.Over.pullback g)
    (U : S.Etale) :
    ((Functor.fullyFaithfulCancelRight (Scheme.Etale.forget S)
        (Functor.leftUnitor (Scheme.Etale.forget S) ≪≫ β ≪≫
          (g.smallEtaleBaseChangeCompForgetIso).symm)).hom.app U).left ≫
        (smallEtaleObjLeftIso g U).hom =
      (β.hom.app U).left := by
  let α := Functor.leftUnitor (Scheme.Etale.forget S) ≪≫ β ≪≫
    (g.smallEtaleBaseChangeCompForgetIso).symm
  have h1 : (Scheme.Etale.forget S).map
      ((Functor.fullyFaithfulCancelRight (Scheme.Etale.forget S) α).hom.app U) = α.hom.app U := by
    rw [Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
  have h2 : (α.hom.app U ≫ (g.smallEtaleBaseChangeCompForgetIso).hom.app U).left =
      (β.hom.app U).left := by
    have hα : α.hom.app U ≫ (g.smallEtaleBaseChangeCompForgetIso).hom.app U =
        (Functor.leftUnitor (Scheme.Etale.forget S)).hom.app U ≫ β.hom.app U := by
      simp [α]
    rw [hα]
    exact Category.id_comp _
  exact (congrArg (fun m ↦ m.left ≫ (smallEtaleObjLeftIso g U).hom) h1).trans h2

/-- Natural isomorphism on `Over S` from `Scheme.Etale.forget S` to its `n`-th Frobenius
twist, assembled from `Scheme.Hom.iterateRelativeFrobenius`. -/
def iterateRelativeFrobeniusForgetIso (n : ℕ) :
    Scheme.Etale.forget S ≅
      Scheme.Etale.forget S ⋙ CategoryTheory.Over.pullback (S.iterateFrobenius p hS n) :=
  NatIso.ofComponents
    (fun U ↦
      have : Etale ((Scheme.Etale.forget S).obj U).hom := U.prop
      CategoryTheory.Over.isoMk
        (asIso (((Scheme.Etale.forget S).obj U).hom.iterateRelativeFrobenius p hS n))
        (Scheme.Hom.iterateRelativeFrobenius_snd _ p hS n))
    (fun {U V} g ↦ by
      ext1
      exact (Scheme.Hom.iterateRelativeFrobenius_naturality hS ((Scheme.Etale.forget S).obj V).hom
        g.left (CategoryTheory.Over.w ((Scheme.Etale.forget S).map g)) n).symm)

/-- **Frobenius twist trivialization on the small étale site.** For every étale `S`-scheme `U`,
the `n`-fold relative Frobenius `F_{U/S}^n : U ⟶ U^{(p^n)}` is an isomorphism over `S`, assembling
into a natural isomorphism `𝟭 S.Etale ≅ (S.iterateFrobenius p hS n).smallEtaleBaseChange`. -/
def iterateRelativeFrobeniusSmallEtaleIso (n : ℕ) :
    𝟭 S.Etale ≅ (S.iterateFrobenius p hS n).smallEtaleBaseChange :=
  Functor.fullyFaithfulCancelRight (Scheme.Etale.forget S) <|
    Functor.leftUnitor (Scheme.Etale.forget S) ≪≫
      iterateRelativeFrobeniusForgetIso S p hS n ≪≫
        ((S.iterateFrobenius p hS n).smallEtaleBaseChangeCompForgetIso).symm

/-- On underlying schemes, composing the `U`-component of
`iterateRelativeFrobeniusSmallEtaleIso S p hS n` with `smallEtaleObjLeftIso` recovers the `n`-fold
relative Frobenius `U.hom.iterateRelativeFrobenius p hS n`. -/
@[reassoc (attr := simp), grind =]
theorem iterateRelativeFrobeniusSmallEtaleIso_hom_app_left_comp (n : ℕ) (U : S.Etale) :
    ((iterateRelativeFrobeniusSmallEtaleIso S p hS n).hom.app U).left ≫
        (smallEtaleObjLeftIso (S.iterateFrobenius p hS n) U).hom =
      U.hom.iterateRelativeFrobenius p hS n :=
  cancelRight_smallEtale_hom_app_left_comp S (iterateRelativeFrobeniusForgetIso S p hS n) U

/-- Natural isomorphism on `Over S` from `Scheme.Etale.forget S` to its Frobenius twist,
assembled from `Scheme.Hom.relativeFrobenius`. -/
def relativeFrobeniusForgetIso :
    Scheme.Etale.forget S ≅
      Scheme.Etale.forget S ⋙ CategoryTheory.Over.pullback (S.frobenius p hS) :=
  NatIso.ofComponents
    (fun U ↦
      have : Etale ((Scheme.Etale.forget S).obj U).hom := U.prop
      CategoryTheory.Over.isoMk
        (asIso (((Scheme.Etale.forget S).obj U).hom.relativeFrobenius p hS))
        (Scheme.Hom.relativeFrobenius_snd _ p hS))
    (fun {U V} g ↦ by
      ext1
      exact (Scheme.Hom.relativeFrobenius_naturality hS ((Scheme.Etale.forget S).obj V).hom
        g.left (CategoryTheory.Over.w ((Scheme.Etale.forget S).map g))).symm)

/-- Natural isomorphism `𝟭 S.Etale ≅ (S.frobenius p hS).smallEtaleBaseChange` given by the
relative Frobenius on `S.Etale`. -/
def relativeFrobeniusSmallEtaleIso :
    𝟭 S.Etale ≅ (S.frobenius p hS).smallEtaleBaseChange :=
  Functor.fullyFaithfulCancelRight (Scheme.Etale.forget S) <|
    Functor.leftUnitor (Scheme.Etale.forget S) ≪≫
      relativeFrobeniusForgetIso S p hS ≪≫
        ((S.frobenius p hS).smallEtaleBaseChangeCompForgetIso).symm

/-- On underlying schemes, composing the `U`-component of `relativeFrobeniusSmallEtaleIso S p hS`
with `smallEtaleObjLeftIso` recovers the relative Frobenius `U.hom.relativeFrobenius p hS`. -/
@[reassoc (attr := simp), grind =]
theorem relativeFrobeniusSmallEtaleIso_hom_app_left_comp (U : S.Etale) :
    ((relativeFrobeniusSmallEtaleIso S p hS).hom.app U).left ≫
        (smallEtaleObjLeftIso (S.frobenius p hS) U).hom =
      U.hom.relativeFrobenius p hS :=
  cancelRight_smallEtale_hom_app_left_comp S (relativeFrobeniusForgetIso S p hS) U

/-- Base change along the `n`-fold absolute Frobenius `F_S^n` on `S.Etale` is an equivalence of
categories (scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance isEquivalence_iterateFrobenius_smallEtaleBaseChange (n : ℕ) :
    ((S.iterateFrobenius p hS n).smallEtaleBaseChange).IsEquivalence :=
  Functor.isEquivalence_of_iso (iterateRelativeFrobeniusSmallEtaleIso S p hS n)

/-- Base change along the absolute Frobenius `F_S` on `S.Etale` is an equivalence of
categories (scoped in `PaperLib.AlgebraicGeometry.Frobenius`). -/
scoped instance isEquivalence_frobenius_smallEtaleBaseChange :
    ((S.frobenius p hS).smallEtaleBaseChange).IsEquivalence :=
  Functor.isEquivalence_of_iso (relativeFrobeniusSmallEtaleIso S p hS)

/-- Explicit self-equivalence of `S.Etale` with forward functor
`(S.iterateFrobenius p hS n).smallEtaleBaseChange`. -/
def iterateFrobeniusSmallEtaleEquiv (n : ℕ) : S.Etale ≌ S.Etale :=
  ((S.iterateFrobenius p hS n).smallEtaleBaseChange).asEquivalence

/-- The forward functor of `iterateFrobeniusSmallEtaleEquiv S p hS n` is
`(S.iterateFrobenius p hS n).smallEtaleBaseChange`. -/
@[simp, grind =]
theorem iterateFrobeniusSmallEtaleEquiv_functor (n : ℕ) :
    (iterateFrobeniusSmallEtaleEquiv S p hS n).functor =
      (S.iterateFrobenius p hS n).smallEtaleBaseChange :=
  (rfl)

private theorem isDenseSubsite_iterateFrobeniusSmallEtaleEquiv_inverse_of_isContinuous (n : ℕ)
    (J : GrothendieckTopology S.Etale)
    [((S.iterateFrobenius p hS n).smallEtaleBaseChange).IsContinuous J J] :
    (iterateFrobeniusSmallEtaleEquiv S p hS n).inverse.IsDenseSubsite J J := by
  let e := iterateFrobeniusSmallEtaleEquiv S p hS n
  have : e.functor.IsContinuous J J := by
    rw [iterateFrobeniusSmallEtaleEquiv_functor]
    infer_instance
  have : e.functor.IsCocontinuous J J :=
    Functor.IsCocontinuous.of_iso (iterateRelativeFrobeniusSmallEtaleIso S p hS n)
  let eInvIso : 𝟭 S.Etale ≅ e.inverse :=
    e.unitIso ≪≫
      Functor.isoWhiskerRight (iterateRelativeFrobeniusSmallEtaleIso S p hS n).symm e.inverse ≪≫
        Functor.leftUnitor e.inverse
  have : e.inverse.IsCocontinuous J J := Functor.IsCocontinuous.of_iso eInvIso
  exact Equivalence.isDenseSubsite_inverse_of_isCocontinuous J J e

/-- Inverse functor of `iterateFrobeniusSmallEtaleEquiv` is a dense subsite for the small étale
topology. -/
instance isDenseSubsite_iterateFrobeniusSmallEtaleEquiv_inverse (n : ℕ) :
    (iterateFrobeniusSmallEtaleEquiv S p hS n).inverse.IsDenseSubsite
      S.smallEtaleTopology S.smallEtaleTopology :=
  isDenseSubsite_iterateFrobeniusSmallEtaleEquiv_inverse_of_isContinuous S p hS n
    S.smallEtaleTopology

/-- **Invariance of small étale sheaves under iterated Frobenius.** Base change along `F_S^n`
induces an equivalence of categories of `A`-valued sheaves on the small étale site of `S`. -/
def iterateFrobeniusSmallEtaleSheafEquiv (n : ℕ) (A : Type*) [Category* A] :
    Sheaf S.smallEtaleTopology A ≌ Sheaf S.smallEtaleTopology A :=
  (iterateFrobeniusSmallEtaleEquiv S p hS n).sheafCongr
    S.smallEtaleTopology S.smallEtaleTopology A

/-- Definitional unfolding of `iterateFrobeniusSmallEtaleSheafEquiv` as `Equivalence.sheafCongr`
on `S.smallEtaleTopology`. -/
theorem iterateFrobeniusSmallEtaleSheafEquiv_def (n : ℕ) (A : Type*) [Category* A] :
    iterateFrobeniusSmallEtaleSheafEquiv S p hS n A =
      (iterateFrobeniusSmallEtaleEquiv S p hS n).sheafCongr
        S.smallEtaleTopology S.smallEtaleTopology A :=
  (rfl)

/-- Inverse functor of `iterateFrobeniusSmallEtaleEquiv` is a dense subsite for the small
Nisnevich topology. -/
instance isDenseSubsite_smallNisnevich_iterateFrobeniusSmallEtaleEquiv_inverse (n : ℕ) :
    (iterateFrobeniusSmallEtaleEquiv S p hS n).inverse.IsDenseSubsite
      S.smallNisnevichTopology S.smallNisnevichTopology :=
  isDenseSubsite_iterateFrobeniusSmallEtaleEquiv_inverse_of_isContinuous S p hS n
    S.smallNisnevichTopology

/-- **Invariance of small Nisnevich sheaves under iterated Frobenius.** Base change along `F_S^n`
induces an equivalence of categories of `A`-valued sheaves on the small Nisnevich site of `S`. -/
def iterateFrobeniusSmallNisnevichSheafEquiv (n : ℕ) (A : Type*) [Category* A] :
    Sheaf S.smallNisnevichTopology A ≌ Sheaf S.smallNisnevichTopology A :=
  (iterateFrobeniusSmallEtaleEquiv S p hS n).sheafCongr
    S.smallNisnevichTopology S.smallNisnevichTopology A

/-- Definitional unfolding of `iterateFrobeniusSmallNisnevichSheafEquiv` as
`Equivalence.sheafCongr` on `S.smallNisnevichTopology`. -/
theorem iterateFrobeniusSmallNisnevichSheafEquiv_def (n : ℕ) (A : Type*) [Category* A] :
    iterateFrobeniusSmallNisnevichSheafEquiv S p hS n A =
      (iterateFrobeniusSmallEtaleEquiv S p hS n).sheafCongr
        S.smallNisnevichTopology S.smallNisnevichTopology A :=
  (rfl)

end FrobeniusTwistTrivialization

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

open Polynomial
open scoped PaperLib.AlgebraicGeometry.Frobenius

/-- Active witness on the nontrivial non-perfect scheme `𝔸¹_{𝔽_p} = Spec 𝔽_p[X]` in universe `u`:
its absolute Frobenius `F` is *not* an isomorphism of schemes, yet `F.smallEtaleBaseChange` is an
equivalence of categories on `(Spec 𝔽_p[X]).Etale`. -/
theorem exists_nonIso_frobenius_isEquivalence_smallEtaleBaseChange (p : ℕ) [Fact p.Prime] :
    ∃ (S : Scheme.{u}) (hS : (p : Γ(S, ⊤)) = 0),
      Nonempty S ∧ ¬ IsIso (S.frobenius p hS) ∧
        (S.frobenius p hS).smallEtaleBaseChange.IsEquivalence := by
  let S := Spec (.of (ULift.{u} (ZMod p))[X])
  have hS : (p : Γ(S, ⊤)) = 0 :=
    Scheme.natCast_spec_eq_zero (p := p) (.of (ULift.{u} (ZMod p))[X])
  refine ⟨S, hS, inferInstanceAs (Nonempty (PrimeSpectrum (ULift.{u} (ZMod p))[X])), ?_,
    inferInstance⟩
  intro hIso
  exact Scheme.not_isPerfect_Spec_polynomial (p := p) (ULift.{u} (ZMod p))
    ((Scheme.isPerfect_iff_isIso hS).2 hIso)

end Witnesses

end

end PaperLib.AlgebraicGeometry.Frobenius
