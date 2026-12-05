module

public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map

/-!
# Rim–Schlessinger Groupoid Homogeneity and the Principal-Unit Action Groupoid Hull

For groupoid-valued deformation functors `ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}`, Rim and
Schlessinger relate 2-fiber product homogeneity of `ℱ` along pullbacks to Schlessinger's conditions
`(H0)`–`(H4)` on the coarse isomorphism-class functor `coarseGroupoidFunctor ℱ` (`π₀(ℱ(-))`). This
module formalizes `coarseGroupoidFunctor`, `groupoidPullbackComparison`,
`HasRimSchlessingerHomogeneity`, the double-coset automorphism criterion for pullback bijectivity,
and the principal-unit action groupoid `principalUnitActionGrpd k` (`(1 + 𝔪_A) ⋉ 𝔪_A`), proving
that its coarse functor admits a miniversal hull from `maximalIdealArtinFunctor k` while failing
`(H4)` along `cubeAlgToDualNumbers k k`.

## Main declarations

- `Deformation.coarseGroupoidFunctor`, `Deformation.groupoidPullbackComparison`,
  `Deformation.HasRimSchlessingerHomogeneity`.
- `Deformation.hasSchlessingerH0_coarseGroupoidFunctor`,
  `Deformation.surjective_schlessingerPullbackMap_coarseGroupoidFunctor`,
  `Deformation.bijective_schlessingerPullbackMap_coarseGroupoidFunctor`,
  `Deformation.bijective_schlessingerPullbackMap_coarseGroupoidFunctor_of_mapAut_right_surjective`,
  `Deformation.bijective_schlessingerPullbackMap_coarseGroupoidFunctor_of_mapAut_left_surjective`,
  `Deformation.hasSchlessingerH1_coarseGroupoidFunctor`,
  `Deformation.hasSchlessingerH2_coarseGroupoidFunctor`,
  `Deformation.hasSchlessingerH2_coarseGroupoidFunctor_of_subsingleton_aut_residue`.
- `Deformation.principalUnitSubgroup`, `Deformation.principalUnitActionGrpd`,
  `Deformation.maximalIdealArtinFunctor`, `Deformation.maximalIdealArtinTangentEquiv`,
  `Deformation.toPrincipalUnitCoarseNatTrans`,
  `Deformation.instIsMiniversalHullToPrincipalUnitCoarse`,
  `Deformation.not_hasSchlessingerH4_coarsePrincipalUnit`,
  `Deformation.not_isIso_toPrincipalUnitCoarseNatTrans`,
  `Deformation.not_isFormallyEtaleNatTrans_toPrincipalUnitCoarseNatTrans`.
-/

@[expose] public section

open CategoryTheory Limits IsLocalRing Polynomial DualNumber TrivSqZeroExt

universe u v v₁ u₁

namespace Deformation

open TauCeti.Deformation
open ArtinLocalAlg

section RimSchlessingerGroupoid
variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]

private theorem comma_hom_of_aut_factor {C' C'' C : Type u₁} [Groupoid.{v₁} C']
    [Groupoid.{v₁} C''] [Groupoid.{v₁} C] (Ff : C' ⥤ C) (Fg : C'' ⥤ C)
    {x₁ x₂ : C'} {y₁ y₂ : C''} (h₁ : Ff.obj x₁ ⟶ Fg.obj y₁) (h₂ : Ff.obj x₂ ⟶ Fg.obj y₂)
    (e₁ : x₁ ≅ x₂) (e₂ : y₁ ≅ y₂) {γ' : Aut x₁} {γ'' : Aut y₁}
    (hγ : Aut.of (((Groupoid.isoEquivHom _ _).symm h₁).symm ≪≫ Ff.mapIso e₁ ≪≫
        (Groupoid.isoEquivHom _ _).symm h₂ ≪≫ (Fg.mapIso e₂).symm) =
      Fg.mapAut y₁ γ'' * Aut.autMulEquivOfIso ((Groupoid.isoEquivHom _ _).symm h₁)
        (Ff.mapAut x₁ γ')) :
    Ff.map (γ'.asIso.inv ≫ e₁.hom) ≫ h₂ = h₁ ≫ Fg.map (γ''.asIso.hom ≫ e₂.hom) := by
  have hβ1 : Ff.map e₁.hom ≫ h₂ ≫ Fg.map e₂.inv =
      Ff.map γ'.asIso.hom ≫ h₁ ≫ Fg.map γ''.asIso.hom := by
    simpa [Category.assoc] using congrArg (fun u : Aut _ ↦ u.asIso.hom) hγ
  have hβ2 : Ff.map e₁.hom ≫ h₂ =
      Ff.map γ'.asIso.hom ≫ h₁ ≫ Fg.map γ''.asIso.hom ≫ Fg.map e₂.hom := by
    have h0 := congrArg (· ≫ Fg.map e₂.hom) hβ1
    have he₂ : Fg.map e₂.inv ≫ Fg.map e₂.hom = 𝟙 _ := by
      rw [← Fg.map_comp, e₂.inv_hom_id, Fg.map_id]
    simpa only [Category.assoc, he₂, Category.comp_id] using h0
  have hγ' : Ff.map γ'.asIso.inv ≫ Ff.map γ'.asIso.hom = 𝟙 _ := by
    rw [← Ff.map_comp, γ'.asIso.inv_hom_id, Ff.map_id]
  rw [Ff.map_comp, Fg.map_comp, Category.assoc, hβ2,
    ← Category.assoc (Ff.map γ'.asIso.inv), hγ', Category.id_comp]

/-- The *coarse deformation functor* `π₀(ℱ(-)) : ArtinLocalAlg Λ k ⥤ Type u₁` sending `A` to the
set of isomorphism classes of objects of `ℱ.obj A`. -/
def coarseGroupoidFunctor (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) :
    ArtinLocalAlg Λ k ⥤ Type u₁ := ℱ ⋙ Grpd.forgetToCat ⋙ isomorphismClasses

/-- Explicit functor composition defining `coarseGroupoidFunctor ℱ`. -/
theorem coarseGroupoidFunctor_def (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) :
    coarseGroupoidFunctor ℱ = ℱ ⋙ Grpd.forgetToCat ⋙ isomorphismClasses := rfl

/-- Object evaluation of `coarseGroupoidFunctor ℱ` at `A` as the quotient by `IsIsomorphic`. -/
theorem coarseGroupoidFunctor_obj (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    (A : ArtinLocalAlg Λ k) :
    (coarseGroupoidFunctor ℱ).obj A = Quotient (isIsomorphicSetoid (ℱ.obj A)) := rfl

/-- Morphism action of `coarseGroupoidFunctor ℱ` on a quotient class `Quotient.mk _ x`. -/
@[simp, grind =] theorem coarseGroupoidFunctor_map_mk (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    {A' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (x : ℱ.obj A') :
    (coarseGroupoidFunctor ℱ).map f (Quotient.mk (isIsomorphicSetoid (ℱ.obj A')) x) =
      Quotient.mk (isIsomorphicSetoid (ℱ.obj A)) ((ℱ.map f).obj x) := rfl

/-- Canonical comparison functor from `ℱ(A' ×_A A'')` to the 2-fiber product groupoid
`Comma (ℱ.map f) (ℱ.map g)`. -/
def groupoidPullbackComparison (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    ℱ.obj (ArtinLocalAlg.pullback f g hg) ⥤ Comma (ℱ.map f) (ℱ.map g) :=
  have hfun : (ℱ.map (pullbackFst f g hg)) ⋙ ℱ.map f =
      (ℱ.map (pullbackSnd f g hg)) ⋙ ℱ.map g := by
    rw [← Grpd.comp_eq_comp, ← ℱ.map_comp, pullback_condition f g hg, ℱ.map_comp,
      Grpd.comp_eq_comp]
  { obj z := { left := (ℱ.map (pullbackFst f g hg)).obj z
               right := (ℱ.map (pullbackSnd f g hg)).obj z
               hom := eqToHom (Functor.congr_obj hfun z) }
    map {z₁ z₂} φ :=
      { left := (ℱ.map (pullbackFst f g hg)).map φ
        right := (ℱ.map (pullbackSnd f g hg)).map φ
        w := by
          have h := Functor.congr_hom hfun φ
          change (ℱ.map f).map ((ℱ.map (pullbackFst f g hg)).map φ) ≫
              eqToHom (Functor.congr_obj hfun z₂) =
            eqToHom (Functor.congr_obj hfun z₁) ≫
              (ℱ.map g).map ((ℱ.map (pullbackSnd f g hg)).map φ)
          change (ℱ.map f).map ((ℱ.map (pullbackFst f g hg)).map φ) =
            eqToHom (Functor.congr_obj hfun z₁) ≫
              (ℱ.map g).map ((ℱ.map (pullbackSnd f g hg)).map φ) ≫
                eqToHom (Functor.congr_obj hfun z₂).symm at h
          rw [h, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] } }

/-- Left projection of `groupoidPullbackComparison ℱ f g hg` on an object `z`. -/
@[simp, grind =] theorem groupoidPullbackComparison_obj_left
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (z : ℱ.obj (ArtinLocalAlg.pullback f g hg)) :
    ((groupoidPullbackComparison ℱ f g hg).obj z).left =
      (ℱ.map (pullbackFst f g hg)).obj z := rfl

/-- Right projection of `groupoidPullbackComparison ℱ f g hg` on an object `z`. -/
@[simp, grind =] theorem groupoidPullbackComparison_obj_right
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (z : ℱ.obj (ArtinLocalAlg.pullback f g hg)) :
    ((groupoidPullbackComparison ℱ f g hg).obj z).right =
      (ℱ.map (pullbackSnd f g hg)).obj z := rfl

/-- Left projection of `groupoidPullbackComparison ℱ f g hg` on a morphism `φ`. -/
@[simp, grind =] theorem groupoidPullbackComparison_map_left
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    {z₁ z₂ : ℱ.obj (ArtinLocalAlg.pullback f g hg)} (φ : z₁ ⟶ z₂) :
    ((groupoidPullbackComparison ℱ f g hg).map φ).left =
      (ℱ.map (pullbackFst f g hg)).map φ := rfl

/-- Right projection of `groupoidPullbackComparison ℱ f g hg` on a morphism `φ`. -/
@[simp, grind =] theorem groupoidPullbackComparison_map_right
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    {z₁ z₂ : ℱ.obj (ArtinLocalAlg.pullback f g hg)} (φ : z₁ ⟶ z₂) :
    ((groupoidPullbackComparison ℱ f g hg).map φ).right =
      (ℱ.map (pullbackSnd f g hg)).map φ := rfl

/-- *Rim–Schlessinger homogeneity* of `ℱ` along `(f, g)` (`g` surjective): essential surjectivity
and fullness of `groupoidPullbackComparison ℱ f g hg`. -/
class HasRimSchlessingerHomogeneity (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) : Prop where
  /-- Essential surjectivity of `groupoidPullbackComparison ℱ f g hg`. -/
  essSurj : (groupoidPullbackComparison ℱ f g hg).EssSurj
  /-- Fullness of `groupoidPullbackComparison ℱ f g hg`. -/
  full : (groupoidPullbackComparison ℱ f g hg).Full

/-- Characterization of `HasRimSchlessingerHomogeneity ℱ f g hg` as essential surjectivity and
fullness of `groupoidPullbackComparison ℱ f g hg`. -/
@[grind =] theorem hasRimSchlessingerHomogeneity_iff
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) :
    HasRimSchlessingerHomogeneity ℱ f g hg ↔
      (groupoidPullbackComparison ℱ f g hg).EssSurj ∧
        (groupoidPullbackComparison ℱ f g hg).Full :=
  ⟨fun h ↦ ⟨h.essSurj, h.full⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Connected nonempty residue groupoid `ℱ(residue Λ k)` implies `(H0)` for
`coarseGroupoidFunctor ℱ`. -/
theorem hasSchlessingerH0_coarseGroupoidFunctor (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    [IsConnected (ℱ.obj (residue Λ k))] : HasSchlessingerH0 (coarseGroupoidFunctor ℱ) where
  nonempty_unique_residue := by
    obtain ⟨x₀⟩ := IsConnected.is_nonempty (J := ℱ.obj (residue Λ k))
    refine ⟨{ default := Quotient.mk (isIsomorphicSetoid (ℱ.obj (residue Λ k))) x₀, uniq := ?_ }⟩
    refine Quotient.ind fun x ↦ constant_of_preserves_morphisms
      (Quotient.mk (isIsomorphicSetoid (ℱ.obj (residue Λ k))))
      (fun _ _ φ ↦ Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm φ⟩) x x₀

/-- Rim–Schlessinger homogeneity along `(f, g)` yields surjectivity of
`schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg`. -/
theorem surjective_schlessingerPullbackMap_coarseGroupoidFunctor
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    [hRS : HasRimSchlessingerHomogeneity ℱ f g hg] :
    Function.Surjective (schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg) := by
  rintro ⟨⟨q', q''⟩, hq⟩
  induction q' using Quotient.inductionOn with
  | h x' =>
    induction q'' using Quotient.inductionOn with
    | h x'' =>
      obtain ⟨α⟩ := Quotient.exact hq; have := hRS.essSurj
      let t : Comma (ℱ.map f) (ℱ.map g) := ⟨x', x'', α.hom⟩
      let e := (groupoidPullbackComparison ℱ f g hg).objObjPreimageIso t
      exact ⟨Quotient.mk (isIsomorphicSetoid _)
          ((groupoidPullbackComparison ℱ f g hg).objPreimage t),
        Subtype.ext (Prod.ext (Quotient.sound ⟨(Comma.fst _ _).mapIso e⟩)
          (Quotient.sound ⟨(Comma.snd _ _).mapIso e⟩))⟩

/-- Under `HasRimSchlessingerHomogeneity ℱ f g hg`, if every vertex automorphism
`γ : Aut ((ℱ.map g).obj x'')` factors as `(ℱ.map g)(γ'') * (α ∘ (ℱ.map f)(γ') ∘ α⁻¹)`, then
`schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg` is bijective. -/
theorem bijective_schlessingerPullbackMap_coarseGroupoidFunctor
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    [hRS : HasRimSchlessingerHomogeneity ℱ f g hg]
    (haut : ∀ (x' : ℱ.obj A') (x'' : ℱ.obj A'') (α : (ℱ.map f).obj x' ≅ (ℱ.map g).obj x'')
      (γ : Aut ((ℱ.map g).obj x'')),
      ∃ (γ' : Aut x') (γ'' : Aut x''),
        γ = Functor.mapAut x'' (ℱ.map g) γ'' *
          Aut.autMulEquivOfIso α (Functor.mapAut x' (ℱ.map f) γ')) :
    Function.Bijective (schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg) := by
  refine ⟨?_, surjective_schlessingerPullbackMap_coarseGroupoidFunctor ℱ f g hg⟩
  have := hRS.full; intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h z₁ =>
    induction q₂ using Quotient.inductionOn with
    | h z₂ =>
      obtain ⟨e₁⟩ := Quotient.exact (congrArg (fun p ↦ p.1.1) hq)
      obtain ⟨e₂⟩ := Quotient.exact (congrArg (fun p ↦ p.1.2) hq)
      let K := groupoidPullbackComparison ℱ f g hg
      obtain ⟨γ', γ'', hγ⟩ := haut (K.obj z₁).left (K.obj z₁).right
        ((Groupoid.isoEquivHom _ _).symm (K.obj z₁).hom) _
      let φ : K.obj z₁ ⟶ K.obj z₂ :=
        { left := γ'.asIso.inv ≫ e₁.hom
          right := γ''.asIso.hom ≫ e₂.hom
          w := comma_hom_of_aut_factor (ℱ.map f) (ℱ.map g) (K.obj z₁).hom (K.obj z₂).hom
            e₁ e₂ hγ }
      exact Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm (K.preimage φ)⟩

/-- Under `HasRimSchlessingerHomogeneity ℱ f g hg`, surjectivity of
`Functor.mapAut x'' (ℱ.map g)` for every `x'' ∈ ℱ.obj A''` implies bijectivity of
`schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg`. -/
theorem bijective_schlessingerPullbackMap_coarseGroupoidFunctor_of_mapAut_right_surjective
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    [HasRimSchlessingerHomogeneity ℱ f g hg]
    (hsurj : ∀ x'' : ℱ.obj A'', Function.Surjective (Functor.mapAut x'' (ℱ.map g))) :
    Function.Bijective (schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg) :=
  bijective_schlessingerPullbackMap_coarseGroupoidFunctor ℱ f g hg fun _ x'' _ γ ↦ by
    obtain ⟨γ'', rfl⟩ := hsurj x'' γ; exact ⟨1, γ'', by simp⟩

/-- Under `HasRimSchlessingerHomogeneity ℱ f g hg`, surjectivity of
`Functor.mapAut x' (ℱ.map f)` for every `x' ∈ ℱ.obj A'` implies bijectivity of
`schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg`. -/
theorem bijective_schlessingerPullbackMap_coarseGroupoidFunctor_of_mapAut_left_surjective
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁}) {A' A'' A : ArtinLocalAlg Λ k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    [HasRimSchlessingerHomogeneity ℱ f g hg]
    (hsurj : ∀ x' : ℱ.obj A', Function.Surjective (Functor.mapAut x' (ℱ.map f))) :
    Function.Bijective (schlessingerPullbackMap (coarseGroupoidFunctor ℱ) f g hg) :=
  bijective_schlessingerPullbackMap_coarseGroupoidFunctor ℱ f g hg fun x' _ α γ ↦ by
    obtain ⟨γ', hγ'⟩ := hsurj x' ((Aut.autMulEquivOfIso α).symm γ)
    exact ⟨γ', 1, by rw [map_one, one_mul, hγ', MulEquiv.apply_symm_apply]⟩

/-- Rim–Schlessinger homogeneity along all small extensions implies `(H1)` for
`coarseGroupoidFunctor ℱ`. -/
theorem hasSchlessingerH1_coarseGroupoidFunctor (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    (hRS : ∀ {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A) (hg : IsSmallExtension g),
      HasRimSchlessingerHomogeneity ℱ f g hg.surjective) :
    HasSchlessingerH1 (coarseGroupoidFunctor ℱ) where
  surjective_pullback_of_isSmallExtension f g hg :=
    have := hRS f g hg; surjective_schlessingerPullbackMap_coarseGroupoidFunctor ℱ f g hg.surjective

/-- Rim–Schlessinger homogeneity along `(toResidue A', toResidue (dualNumbers Λ k))` plus
surjectivity of `Aut x' → Aut (π_* x')` yields `(H2)`. -/
theorem hasSchlessingerH2_coarseGroupoidFunctor (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    (hRS : ∀ A' : ArtinLocalAlg Λ k,
      HasRimSchlessingerHomogeneity ℱ (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k)))
    (hsurj : ∀ (A' : ArtinLocalAlg Λ k) (x' : ℱ.obj A'),
      Function.Surjective (Functor.mapAut x' (ℱ.map (toResidue A')))) :
    HasSchlessingerH2 (coarseGroupoidFunctor ℱ) where
  bijective_pullback_dualNumbers A' :=
    have := hRS A'
    bijective_schlessingerPullbackMap_coarseGroupoidFunctor_of_mapAut_left_surjective ℱ
      (toResidue A') (toResidue (dualNumbers Λ k)) (toResidue_surjective _) (hsurj A')

/-- When every object of `ℱ(residue Λ k)` has trivial automorphism group, homogeneity along
`(toResidue A', toResidue (dualNumbers Λ k))` yields `(H2)`. -/
theorem hasSchlessingerH2_coarseGroupoidFunctor_of_subsingleton_aut_residue
    (ℱ : ArtinLocalAlg Λ k ⥤ Grpd.{v₁, u₁})
    (hRS : ∀ A' : ArtinLocalAlg Λ k,
      HasRimSchlessingerHomogeneity ℱ (toResidue A') (toResidue (dualNumbers Λ k))
        (toResidue_surjective (dualNumbers Λ k)))
    [∀ x₀ : ℱ.obj (residue Λ k), Subsingleton (Aut x₀)] :
    HasSchlessingerH2 (coarseGroupoidFunctor ℱ) :=
  hasSchlessingerH2_coarseGroupoidFunctor ℱ hRS fun _ _ γ ↦ ⟨1, Subsingleton.elim _ γ⟩

end RimSchlessingerGroupoid

section PrincipalUnitActionWitness
variable (k : Type v) [Field k]

private theorem action_essSurj_and_full {M' M'' M MP : Type*} [Group M'] [Group M''] [Group M]
    [Group MP] {X' X'' X XP : Type*} [MulAction M' X'] [MulAction M'' X''] [MulAction M X]
    [MulAction MP XP] {φf : M' →* M} {φg : M'' →* M} {φ₁ : MP →* M'} {φ₂ : MP →* M''}
    {mf : X' →ₑ[φf] X} {mg : X'' →ₑ[φg] X} {m₁ : XP →ₑ[φ₁] X'} {m₂ : XP →ₑ[φ₂] X''}
    (K : ActionCategory MP XP ⥤ Comma (ActionCategory.map φf mf) (ActionCategory.map φg mg))
    (hKl : ∀ z, ((K.obj z).left).back = m₁ z.back)
    (hKr : ∀ z, ((K.obj z).right).back = m₂ z.back)
    (hKh : ∀ z, ((K.obj z).hom.hom : M) = 1)
    (hKml : ∀ {z₁ z₂ : ActionCategory MP XP} (ψ : z₁ ⟶ z₂), ((K.map ψ).left).hom = φ₁ ψ.hom)
    (hKmr : ∀ {z₁ z₂ : ActionCategory MP XP} (ψ : z₁ ⟶ z₂), ((K.map ψ).right).hom = φ₂ ψ.hom)
    (hφg_surj : Function.Surjective φg)
    (hliftX : ∀ (x' : X') (x'' : X''), mf x' = mg x'' → ∃ xP : XP, m₁ xP = x' ∧ m₂ xP = x'')
    (hliftM : ∀ (u' : M') (u'' : M''), φf u' = φg u'' → ∃ uP : MP, φ₁ uP = u' ∧ φ₂ uP = u'')
    (hinjX : ∀ {xP yP : XP}, m₁ xP = m₁ yP → m₂ xP = m₂ yP → xP = yP) :
    K.EssSurj ∧ K.Full := by
  refine ⟨⟨fun t ↦ ?_⟩, ⟨fun {z₁ z₂} φ ↦ ?_⟩⟩
  · obtain ⟨u'', hu''⟩ := hφg_surj t.hom.hom
    have hmx : mf t.left.back = mg (u''⁻¹ • t.right.back) := by
      have hl : (ActionCategory.map φf mf).obj t.left =
          ActionCategory.objEquiv _ _ (mf t.left.back) :=
        ActionCategory.back_injective (ActionCategory.back_map_obj φf mf t.left)
      have hr : (ActionCategory.map φg mg).obj t.right =
          ActionCategory.objEquiv _ _ (mg t.right.back) :=
        ActionCategory.back_injective (ActionCategory.back_map_obj φg mg t.right)
      let hhom_arr : ActionCategory.objEquiv _ _ (mf t.left.back) ⟶
          ActionCategory.objEquiv _ _ (mg t.right.back) :=
        eqToHom hl.symm ≫ t.hom ≫ eqToHom hr
      have hhom : t.hom.hom • mf t.left.back = mg t.right.back := by
        have hs := ActionCategory.hom_smul hhom_arr
        dsimp only [hhom_arr] at hs
        rwa [ActionCategory.comp_hom, ActionCategory.comp_hom, ActionCategory.eqToHom_hom,
          ActionCategory.eqToHom_hom, one_mul, mul_one] at hs
      rw [map_smulₛₗ, map_inv, hu'', ← hhom, inv_smul_smul]
    obtain ⟨xP, hx1, hx2⟩ := hliftX t.left.back (u''⁻¹ • t.right.back) hmx
    let z : ActionCategory MP XP := ActionCategory.objEquiv _ _ xP
    have hzl : (K.obj z).left = t.left := ActionCategory.back_injective ((hKl z).trans hx1)
    let e_left : (K.obj z).left ≅ t.left := eqToIso hzl
    let q_obj := ActionCategory.objEquiv M'' X'' (u''⁻¹ • t.right.back)
    have hzq : (K.obj z).right = q_obj := ActionCategory.back_injective ((hKr z).trans hx2)
    have htr : ActionCategory.objEquiv M'' X'' t.right.back = t.right :=
      ActionCategory.back_injective rfl
    let φ_mid : q_obj ⟶ ActionCategory.objEquiv M'' X'' t.right.back :=
      Functor.Elements.homMk u'' (smul_inv_smul u'' t.right.back)
    let e_right : (K.obj z).right ≅ t.right :=
      eqToIso hzq ≪≫ (Groupoid.isoEquivHom _ _).symm φ_mid ≪≫ eqToIso htr
    refine ⟨z, ⟨Comma.isoMk e_left e_right ?_⟩⟩
    apply Functor.Elements.hom_ext
    rw [ActionCategory.comp_hom, ActionCategory.comp_hom, hKh z, mul_one,
      ActionCategory.map_map_hom, ActionCategory.map_map_hom]
    have he1 : e_left.hom.hom = 1 := ActionCategory.eqToHom_hom hzl
    have he2 : e_right.hom.hom = u'' := by
      change (eqToHom hzq ≫ φ_mid ≫ eqToHom htr).hom = u''
      rw [ActionCategory.comp_hom, ActionCategory.comp_hom,
        ActionCategory.eqToHom_hom, ActionCategory.eqToHom_hom, one_mul, mul_one]
    rw [he1, map_one, mul_one, he2, hu'']
  · have hw := congrArg Functor.Elements.Hom.hom φ.w
    rw [ActionCategory.comp_hom, ActionCategory.comp_hom, hKh z₁, hKh z₂, one_mul, mul_one,
      ActionCategory.map_map_hom, ActionCategory.map_map_hom] at hw
    obtain ⟨uP, hu1, hu2⟩ := hliftM φ.left.hom φ.right.hom hw
    have hsmul : uP • z₁.back = z₂.back := hinjX
      (by
        have h1 : φ.left.hom • ((K.obj z₁).left).back = ((K.obj z₂).left).back := φ.left.map_val
        rwa [hKl z₁, hKl z₂, ← hu1, ← map_smulₛₗ] at h1)
      (by
        have h2 : φ.right.hom • ((K.obj z₁).right).back = ((K.obj z₂).right).back := φ.right.map_val
        rwa [hKr z₁, hKr z₂, ← hu2, ← map_smulₛₗ] at h2)
    refine ⟨Functor.Elements.homMk uP hsmul, Comma.hom_ext _ _ ?_ ?_⟩
    · apply Functor.Elements.hom_ext; rw [hKml]; exact hu1
    · apply Functor.Elements.hom_ext; rw [hKmr]; exact hu2

/-- Subgroup `1 + 𝔪_A ≤ Aˣ` of principal units of `A : ArtinLocalAlg k k`. -/
def principalUnitSubgroup (A : ArtinLocalAlg k k) : Subgroup A.obj.leftˣ where
  carrier := {u | A.augmentation u.1 = 1}
  one_mem' := map_one A.augmentation
  mul_mem' {u₁ u₂} h₁ h₂ := by
    change A.augmentation (u₁.1 * u₂.1) = 1; rw [map_mul, h₁, h₂, mul_one]
  inv_mem' {u} hu := by
    have hmul : A.augmentation u.1 * A.augmentation (↑u⁻¹ : A.obj.left) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [hu, one_mul] at hmul

/-- Membership characterization for `principalUnitSubgroup k A`: augmentation equals `1`. -/
@[simp, grind =] theorem mem_principalUnitSubgroup_iff {A : ArtinLocalAlg k k}
    (u : A.obj.leftˣ) : u ∈ principalUnitSubgroup k A ↔ A.augmentation u.1 = 1 := Iff.rfl

/-- Multiplicative action of `principalUnitSubgroup k A` (`1 + 𝔪_A`) on `maximalIdeal A`. -/
instance instMulActionPrincipalUnitMaximalIdeal (A : ArtinLocalAlg k k) :
    MulAction (principalUnitSubgroup k A) (maximalIdeal A.obj.left) where
  smul u m := ⟨u.1.1 * m.1, Ideal.mul_mem_left _ u.1.1 m.2⟩
  one_smul m := Subtype.ext (one_mul m.1)
  mul_smul u₁ u₂ m := Subtype.ext (mul_assoc u₁.1.1 u₂.1.1 m.1)

/-- Underlying ring multiplication formula for the action of `principalUnitSubgroup k A` on
`maximalIdeal A.obj.left`. -/
@[grind =] theorem principalUnitSubgroup_smul_coe {A : ArtinLocalAlg k k}
    (u : principalUnitSubgroup k A) (m : maximalIdeal A.obj.left) :
    ((u • m : maximalIdeal A.obj.left) : A.obj.left) = u.1.1 * m.1 := rfl

/-- Group homomorphism `1 + 𝔪_{A'} →* 1 + 𝔪_A` induced by `f : A' ⟶ A`. -/
def principalUnitMap {A' A : ArtinLocalAlg k k} (f : A' ⟶ A) :
    principalUnitSubgroup k A' →* principalUnitSubgroup k A where
  toFun u := ⟨Units.map f.hom.left.hom.toRingHom.toMonoidHom u.1,
    (augmentation_hom_apply f u.1.1).trans u.2⟩
  map_one' := Subtype.ext (Units.ext (map_one f.hom.left.hom))
  map_mul' u₁ u₂ := Subtype.ext (Units.ext (map_mul f.hom.left.hom u₁.1.1 u₂.1.1))

/-- Equivariant map `𝔪_{A'} → 𝔪_A` along `principalUnitMap k f`. -/
def maximalIdealEquivariantMap {A' A : ArtinLocalAlg k k} (f : A' ⟶ A) :
    maximalIdeal A'.obj.left →ₑ[principalUnitMap k f] maximalIdeal A.obj.left where
  toFun m := ⟨f.hom.left.hom m.1,
    augmentation_eq_zero_iff.mp ((augmentation_hom_apply f m.1).trans
      (augmentation_eq_zero_iff.mpr m.2))⟩
  map_smul' u m := Subtype.ext (map_mul f.hom.left.hom u.1.1 m.1)

/-- Underlying ring-homomorphism evaluation of `maximalIdealEquivariantMap k f`. -/
@[simp, grind =] theorem maximalIdealEquivariantMap_coe {A' A : ArtinLocalAlg k k}
    (f : A' ⟶ A) (m : maximalIdeal A'.obj.left) :
    (maximalIdealEquivariantMap k f m : A.obj.left) = f.hom.left.hom m.1 := rfl

/-- Action-groupoid functor `A ↦ (1 + 𝔪_A) ⋉ 𝔪_A` on `ArtinLocalAlg k k`. -/
def principalUnitActionGrpd : ArtinLocalAlg k k ⥤ Grpd.{v, v} where
  obj A := Grpd.of (ActionCategory (principalUnitSubgroup k A) (maximalIdeal A.obj.left))
  map f := ActionCategory.map (principalUnitMap k f) (maximalIdealEquivariantMap k f)
  map_id _ := ActionCategory.map_id _ _
  map_comp f g := by
    have : MonoidHom.CompTriple (principalUnitMap k f) (principalUnitMap k g)
        (principalUnitMap k (f ≫ g)) := ⟨rfl⟩
    exact (ActionCategory.map_comp (principalUnitMap k f) (maximalIdealEquivariantMap k f)
      (maximalIdealEquivariantMap k g) (χ := principalUnitMap k (f ≫ g))).symm

/-- Object formula for `principalUnitActionGrpd k` at `A`. -/
theorem principalUnitActionGrpd_def (A : ArtinLocalAlg k k) :
    (principalUnitActionGrpd k).obj A =
      Grpd.of (ActionCategory (principalUnitSubgroup k A) (maximalIdeal A.obj.left)) := rfl

private noncomputable def mkPrincipalUnit {A : ArtinLocalAlg k k} (m : maximalIdeal A.obj.left) :
    principalUnitSubgroup k A :=
  have hu : IsUnit (1 + m.1) := isUnit_iff_augmentation_ne_zero.mpr <| by
    rw [map_add, map_one, augmentation_eq_zero_iff.mpr m.2, add_zero]; exact one_ne_zero
  ⟨hu.unit, by
    change A.augmentation (1 + m.1) = 1
    rw [map_add, map_one, augmentation_eq_zero_iff.mpr m.2, add_zero]⟩

private theorem mkPrincipalUnit_coe {A : ArtinLocalAlg k k} (m : maximalIdeal A.obj.left) :
    ((mkPrincipalUnit k m).1 : A.obj.left) = 1 + m.1 := IsUnit.unit_spec _

/-- Surjectivity of `maximalIdealEquivariantMap k f` along any surjective `f : A' ⟶ A`. -/
theorem maximalIdealEquivariantMap_surjective {A' A : ArtinLocalAlg k k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    Function.Surjective (maximalIdealEquivariantMap k f) := fun m ↦ by
  obtain ⟨x, hx⟩ := hf m.1
  let c : k := A'.augmentation x
  let m' : maximalIdeal A'.obj.left :=
    ⟨x - algebraMap k A'.obj.left c, augmentation_eq_zero_iff.mp <| by
      rw [map_sub, AlgHom.commutes]; exact sub_self c⟩
  refine ⟨m', Subtype.ext ?_⟩
  change f.hom.left.hom (x - algebraMap k A'.obj.left c) = m.1
  have hc : c = 0 := ((augmentation_hom_apply f x).symm.trans (congrArg A.augmentation hx)).trans
    (augmentation_eq_zero_iff.mpr m.2)
  rw [hc, map_zero, sub_zero, hx]

/-- Surjectivity of `principalUnitMap k f` along any surjective `f : A' ⟶ A`. -/
theorem principalUnitMap_surjective {A' A : ArtinLocalAlg k k} {f : A' ⟶ A}
    (hf : Function.Surjective f.hom.left.hom) :
    Function.Surjective (principalUnitMap k f) := fun u ↦ by
  obtain ⟨m', hm'⟩ := maximalIdealEquivariantMap_surjective k hf
    ⟨u.1.1 - 1, augmentation_eq_zero_iff.mp <| by rw [map_sub, u.2, map_one, sub_self]⟩
  refine ⟨mkPrincipalUnit k m', Subtype.ext <| Units.ext ?_⟩
  change f.hom.left.hom ((mkPrincipalUnit k m').1 : A'.obj.left) = u.1.1
  have hm'_val : f.hom.left.hom m'.1 = u.1.1 - 1 := congrArg Subtype.val hm'
  rw [mkPrincipalUnit_coe, map_add, map_one, hm'_val, add_sub_cancel]

/-- Over `residue k k`, the fiber groupoid of `principalUnitActionGrpd k` is connected. -/
instance instIsConnectedPrincipalUnitResidue :
    IsConnected ((principalUnitActionGrpd k).obj (residue k k)) := by
  have hsub : Subsingleton (maximalIdeal (residue k k).obj.left) :=
    ⟨fun m₁ m₂ ↦ Subtype.ext <|
      ((DFunLike.congr_fun augmentation_residue m₁.1).symm.trans
        (augmentation_eq_zero_iff.mpr m₁.2)).trans
      ((DFunLike.congr_fun augmentation_residue m₂.1).symm.trans
        (augmentation_eq_zero_iff.mpr m₂.2)).symm⟩
  have : Nonempty ((principalUnitActionGrpd k).obj (residue k k)) :=
    ⟨ActionCategory.objEquiv _ _ (0 : maximalIdeal (residue k k).obj.left)⟩
  exact IsConnected.of_constant_of_preserves_morphisms fun F _ x y ↦
    congrArg F (ActionCategory.back_injective (Subsingleton.elim x.back y.back))

/-- The coarse functor of `principalUnitActionGrpd k` satisfies Schlessinger's `(H0)`. -/
instance instHasSchlessingerH0CoarsePrincipalUnit :
    HasSchlessingerH0 (coarseGroupoidFunctor (principalUnitActionGrpd k)) :=
  hasSchlessingerH0_coarseGroupoidFunctor (principalUnitActionGrpd k)

/-- `principalUnitActionGrpd k` satisfies Rim–Schlessinger homogeneity along every pullback with
surjective right leg `g : A'' ⟶ A`. -/
instance instHasRimSchlessingerHomogeneityPrincipalUnit {A' A'' A : ArtinLocalAlg k k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) :
    HasRimSchlessingerHomogeneity (principalUnitActionGrpd k) f g hg := by
  rw [hasRimSchlessingerHomogeneity_iff]
  let P := ArtinLocalAlg.pullback f g hg
  have hfun : ((principalUnitActionGrpd k).map (pullbackFst f g hg)) ⋙
        (principalUnitActionGrpd k).map f =
      ((principalUnitActionGrpd k).map (pullbackSnd f g hg)) ⋙
        (principalUnitActionGrpd k).map g := by
    rw [← Grpd.comp_eq_comp, ← (principalUnitActionGrpd k).map_comp,
      pullback_condition f g hg, (principalUnitActionGrpd k).map_comp, Grpd.comp_eq_comp]
  refine action_essSurj_and_full (φ₁ := principalUnitMap k (pullbackFst f g hg))
    (φ₂ := principalUnitMap k (pullbackSnd f g hg))
    (m₁ := maximalIdealEquivariantMap k (pullbackFst f g hg))
    (m₂ := maximalIdealEquivariantMap k (pullbackSnd f g hg))
    (groupoidPullbackComparison (principalUnitActionGrpd k) f g hg)
    (fun z ↦ ActionCategory.back_map_obj _ _ z)
    (fun z ↦ ActionCategory.back_map_obj _ _ z)
    (fun z ↦ ActionCategory.eqToHom_hom (Functor.congr_obj hfun z))
    (fun ψ ↦ ActionCategory.map_map_hom _ _ ψ)
    (fun ψ ↦ ActionCategory.map_map_hom _ _ ψ)
    (principalUnitMap_surjective k hg)
    (fun m' m'' hm ↦ ?_) (fun u' u'' hu ↦ ?_) (fun h1 h2 ↦ ?_)
  · let z : P.obj.left := ⟨(m'.1, m''.1), congrArg Subtype.val hm⟩
    have hz : z ∈ maximalIdeal P.obj.left := augmentation_eq_zero_iff.mp <| by
      rw [← augmentation_hom_apply (pullbackFst f g hg) z, pullbackFst_hom_left_hom_apply]
      exact augmentation_eq_zero_iff.mpr m'.2
    refine ⟨⟨z, hz⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · exact pullbackFst_hom_left_hom_apply f g hg z
    · exact pullbackSnd_hom_left_hom_apply f g hg z
  · let z : P.obj.left := ⟨(u'.1.1, u''.1.1),
      congrArg (fun v : principalUnitSubgroup k A ↦ v.1.1) hu⟩
    have haug : P.augmentation z = 1 := by
      rw [← augmentation_hom_apply (pullbackFst f g hg) z, pullbackFst_hom_left_hom_apply]
      exact u'.2
    let uP : principalUnitSubgroup k P :=
      ⟨(isUnit_iff_augmentation_ne_zero.mpr (haug.symm ▸ one_ne_zero)).unit,
        (congrArg P.augmentation (IsUnit.unit_spec _)).trans haug⟩
    have huP : (uP.1 : P.obj.left) = z := IsUnit.unit_spec _
    refine ⟨uP, Subtype.ext (Units.ext ?_), Subtype.ext (Units.ext ?_)⟩
    · change (pullbackFst f g hg).hom.left.hom uP.1 = u'.1.1
      rw [huP, pullbackFst_hom_left_hom_apply]
    · change (pullbackSnd f g hg).hom.left.hom uP.1 = u''.1.1
      rw [huP, pullbackSnd_hom_left_hom_apply]
  · refine Subtype.ext <| Subtype.ext <| Prod.ext ?_ ?_
    · simpa [maximalIdealEquivariantMap_coe, pullbackFst_hom_left_hom_apply] using
        congrArg Subtype.val h1
    · simpa [maximalIdealEquivariantMap_coe, pullbackSnd_hom_left_hom_apply] using
        congrArg Subtype.val h2

/-- The coarse functor of `principalUnitActionGrpd k` satisfies Schlessinger's `(H1)`. -/
instance instHasSchlessingerH1CoarsePrincipalUnit :
    HasSchlessingerH1 (coarseGroupoidFunctor (principalUnitActionGrpd k)) :=
  hasSchlessingerH1_coarseGroupoidFunctor (principalUnitActionGrpd k) fun _ _ _ ↦ inferInstance

/-- The coarse functor of `principalUnitActionGrpd k` satisfies Schlessinger's `(H2)`. -/
instance instHasSchlessingerH2CoarsePrincipalUnit :
    HasSchlessingerH2 (coarseGroupoidFunctor (principalUnitActionGrpd k)) := by
  refine hasSchlessingerH2_coarseGroupoidFunctor (principalUnitActionGrpd k)
    (fun _ ↦ inferInstance) fun _ _ γ ↦ ?_
  have hsub : Subsingleton (principalUnitSubgroup k (residue k k)) :=
    ⟨fun u₁ u₂ ↦ Subtype.ext <| Units.ext <|
      (DFunLike.congr_fun augmentation_residue u₁.1.1).symm.trans
        (u₁.2.trans (u₂.2.symm.trans (DFunLike.congr_fun augmentation_residue u₂.1.1)))⟩
  exact ⟨1, Aut.ext (Iso.ext (Functor.Elements.hom_ext (Subsingleton.elim _ γ.asIso.hom.hom)))⟩

/-- One-parameter maximal-ideal functor `A ↦ 𝔪_A` on `ArtinLocalAlg k k`. -/
def maximalIdealArtinFunctor : ArtinLocalAlg k k ⥤ Type v where
  obj A := maximalIdeal A.obj.left
  map f := TypeCat.ofHom (maximalIdealEquivariantMap k f)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl

/-- Object formula for `maximalIdealArtinFunctor k` at `A`. -/
theorem maximalIdealArtinFunctor_def (A : ArtinLocalAlg k k) :
    (maximalIdealArtinFunctor k).obj A = maximalIdeal A.obj.left := rfl

/-- Underlying element formula for `(maximalIdealArtinFunctor k).map f m`. -/
@[simp, grind =] theorem maximalIdealArtinFunctor_map_apply_val {A' A : ArtinLocalAlg k k}
    (f : A' ⟶ A) (m : (maximalIdealArtinFunctor k).obj A') :
    Subtype.val (p := (· ∈ maximalIdeal A.obj.left)) ((maximalIdealArtinFunctor k).map f m) =
      f.hom.left.hom (Subtype.val (p := (· ∈ maximalIdeal A'.obj.left)) m) := rfl

/-- `maximalIdealArtinFunctor k` satisfies Schlessinger's `(H0)`. -/
instance instHasSchlessingerH0MaximalIdealArtinFunctor :
    HasSchlessingerH0 (maximalIdealArtinFunctor k) where
  nonempty_unique_residue := ⟨{
    toInhabited := ⟨(0 : maximalIdeal (residue k k).obj.left)⟩
    uniq := fun m ↦ Subtype.ext <| (DFunLike.congr_fun augmentation_residue m.1).symm.trans
      (augmentation_eq_zero_iff.mpr m.2) }⟩

/-- `maximalIdealArtinFunctor k` preserves all pullbacks along surjective morphisms. -/
instance instPreservesSchlessingerPullbacksMaximalIdealArtinFunctor :
    PreservesSchlessingerPullbacks (maximalIdealArtinFunctor k) where
  bijective_pullback {A' A'' A} f g hg := by
    let P := ArtinLocalAlg.pullback f g hg
    refine ⟨fun m₁ m₂ hm ↦ ?_, fun ⟨⟨m', m''⟩, hfg⟩ ↦ ?_⟩
    · have h1 := congrArg (fun q ↦
        Subtype.val (p := (· ∈ maximalIdeal A'.obj.left)) q.1.1) hm
      have h2 := congrArg (fun q ↦
        Subtype.val (p := (· ∈ maximalIdeal A''.obj.left)) q.1.2) hm
      dsimp only [schlessingerPullbackMap_apply_fst, schlessingerPullbackMap_apply_snd] at h1 h2
      rw [maximalIdealArtinFunctor_map_apply_val, maximalIdealArtinFunctor_map_apply_val,
        pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at h1
      rw [maximalIdealArtinFunctor_map_apply_val, maximalIdealArtinFunctor_map_apply_val,
        pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at h2
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    · let z : P.obj.left := ⟨(m'.1, m''.1), congrArg Subtype.val hfg⟩
      have hz : z ∈ maximalIdeal P.obj.left := augmentation_eq_zero_iff.mp <| by
        rw [← augmentation_hom_apply (pullbackFst f g hg) z, pullbackFst_hom_left_hom_apply]
        exact augmentation_eq_zero_iff.mpr m'.2
      refine ⟨(⟨z, hz⟩ : maximalIdeal P.obj.left), Subtype.ext <| Prod.ext ?_ ?_⟩
      · exact Subtype.ext (pullbackFst_hom_left_hom_apply f g hg z)
      · exact Subtype.ext (pullbackSnd_hom_left_hom_apply f g hg z)

/-- `k`-linear equivalence `TangentSpace (maximalIdealArtinFunctor k) ≃ₗ[k] k`. -/
noncomputable def maximalIdealArtinTangentEquiv :
    TangentSpace (maximalIdealArtinFunctor k) ≃ₗ[k] k where
  toFun v := (maximalIdealDualNumbersEquiv k k) v.val
  invFun c := ⟨(maximalIdealDualNumbersEquiv k k).symm c⟩
  left_inv _ := TangentSpace.ext ((maximalIdealDualNumbersEquiv k k).symm_apply_apply _)
  right_inv _ := (maximalIdealDualNumbersEquiv k k).apply_symm_apply _
  map_add' x y := by
    let z := (TangentSpace.pullbackEquiv (maximalIdealArtinFunctor k)).symm (x, y)
    have hz := (TangentSpace.pullbackEquiv (maximalIdealArtinFunctor k)).apply_symm_apply (x, y)
    have h₁ : (maximalIdealArtinFunctor k).map (pullbackFst _ _ _) z = x.val :=
      congrArg (fun p ↦ p.1.val) hz
    have h₂ : (maximalIdealArtinFunctor k).map (pullbackSnd _ _ _) z = y.val :=
      congrArg (fun p ↦ p.2.val) hz
    have hadd := TangentSpace.add_val_of_map (maximalIdealArtinFunctor k) h₁ h₂
    let u₁ : k[ε] := z.1.1.1; let u₂ : k[ε] := z.1.1.2
    let u₀ : k[ε] := (toResidue (dualNumbers k k) ≫ fromResidueDualNumbers k k).hom.left.hom u₁
    have hdef : (Subtype.val (p := (· ∈ maximalIdeal (dualNumbers k k).obj.left)) (x + y).val :
        k[ε]) = u₁ + u₂ - u₀ := by
      have hv := congrArg (Subtype.val (p := (· ∈ maximalIdeal (dualNumbers k k).obj.left))) hadd
      rw [maximalIdealArtinFunctor_map_apply_val] at hv
      exact hv.trans (addDualNumbers_def _ _ _)
    have he0 : TrivSqZeroExt.snd u₀ = 0 := by
      dsimp only [u₀]
      rw [comp_hom_left_hom_apply, fromResidueDualNumbers_hom_left_hom_apply]; rfl
    have hz1 : u₁ = x.val.1 := by
      have hv := congrArg (fun m ↦ (Subtype.val (p := (· ∈ maximalIdeal
        (dualNumbers k k).obj.left)) m : k[ε])) h₁
      rwa [maximalIdealArtinFunctor_map_apply_val, pullbackFst_hom_left_hom_apply] at hv
    have hz2 : u₂ = y.val.1 := by
      have hv := congrArg (fun m ↦ (Subtype.val (p := (· ∈ maximalIdeal
        (dualNumbers k k).obj.left)) m : k[ε])) h₂
      rwa [maximalIdealArtinFunctor_map_apply_val, pullbackSnd_hom_left_hom_apply] at hv
    change TrivSqZeroExt.snd (x + y).val.1 = TrivSqZeroExt.snd x.val.1 + TrivSqZeroExt.snd y.val.1
    rw [hdef, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_add, he0, sub_zero, hz1, hz2]
  map_smul' c x := by
    let u : k[ε] := x.val.1
    have hdef : ((c • x).val.1 : k[ε]) = TrivSqZeroExt.map (LinearMap.lsmul k k c) u :=
      DFunLike.congr_fun (scaleDualNumbers_def k c) u
    change TrivSqZeroExt.snd (c • x).val.1 = c * TrivSqZeroExt.snd u
    rw [hdef]; simp

/-- Forward evaluation of `maximalIdealArtinTangentEquiv k` via `maximalIdealDualNumbersEquiv`. -/
@[simp, grind =] theorem maximalIdealArtinTangentEquiv_apply
    (v : TangentSpace (maximalIdealArtinFunctor k)) :
    maximalIdealArtinTangentEquiv k v = maximalIdealDualNumbersEquiv k k v.val := rfl

/-- Underlying element formula for `(maximalIdealArtinTangentEquiv k).symm c`. -/
@[simp, grind =] theorem maximalIdealArtinTangentEquiv_symm_apply_val (c : k) :
    ((maximalIdealArtinTangentEquiv k).symm c).val =
      (maximalIdealDualNumbersEquiv k k).symm c := rfl

/-- `maximalIdealArtinFunctor k` satisfies Schlessinger's `(H3)` (one-dimensional tangent space). -/
instance instHasSchlessingerH3MaximalIdealArtinFunctor :
    HasSchlessingerH3 (maximalIdealArtinFunctor k) where
  finite_tangentSpace := Module.Finite.equiv (maximalIdealArtinTangentEquiv k).symm

/-- Canonical quotient natural transformation `𝔪_A ⟶ 𝔪_A / (1 + 𝔪_A)` into
`coarseGroupoidFunctor (principalUnitActionGrpd k)`. -/
def toPrincipalUnitCoarseNatTrans :
    maximalIdealArtinFunctor k ⟶ coarseGroupoidFunctor (principalUnitActionGrpd k) where
  app A := TypeCat.ofHom fun m ↦
    Quotient.mk (isIsomorphicSetoid ((principalUnitActionGrpd k).obj A))
      (ActionCategory.objEquiv (principalUnitSubgroup k A) (maximalIdeal A.obj.left) m)
  naturality A' A f := ConcreteCategory.hom_ext _ _ fun m ↦ by
    let m' : maximalIdeal A'.obj.left := m
    let x' : (principalUnitActionGrpd k).obj A' :=
      ActionCategory.objEquiv (principalUnitSubgroup k A') (maximalIdeal A'.obj.left) m'
    have hobj : ((principalUnitActionGrpd k).map f).obj x' =
        ActionCategory.objEquiv (principalUnitSubgroup k A) (maximalIdeal A.obj.left)
          (maximalIdealEquivariantMap k f m') :=
      ActionCategory.map_obj _ _ m'
    exact (congrArg (Quotient.mk (isIsomorphicSetoid ((principalUnitActionGrpd k).obj A)))
      hobj.symm).trans (coarseGroupoidFunctor_map_mk (principalUnitActionGrpd k) f x').symm

/-- Component evaluation of `toPrincipalUnitCoarseNatTrans k` at `A` and `m`. -/
@[simp, grind =] theorem toPrincipalUnitCoarseNatTrans_app_apply (A : ArtinLocalAlg k k)
    (m : (maximalIdealArtinFunctor k).obj A) :
    (toPrincipalUnitCoarseNatTrans k).app A m =
      Quotient.mk (isIsomorphicSetoid ((principalUnitActionGrpd k).obj A))
        (ActionCategory.objEquiv (principalUnitSubgroup k A) (maximalIdeal A.obj.left) m) := rfl

/-- The quotient map `toPrincipalUnitCoarseNatTrans k : 𝔪_A ⟶ 𝔪_A / (1 + 𝔪_A)` is formally
smooth. -/
instance instIsFormallySmoothToPrincipalUnitCoarse :
    IsFormallySmoothNatTrans (toPrincipalUnitCoarseNatTrans k) where
  surjective_relativeLiftingMap {A' A} p hp := by
    rintro ⟨⟨m, q'⟩, hmq⟩
    induction q' using Quotient.inductionOn with
    | h y' =>
      let m₀ : maximalIdeal A.obj.left := m
      let y'₀ : ActionCategory (principalUnitSubgroup k A') (maximalIdeal A'.obj.left) := y'
      let y'_grpd : (principalUnitActionGrpd k).obj A' := y'
      have hmq' : Quotient.mk (isIsomorphicSetoid ((principalUnitActionGrpd k).obj A))
            (((principalUnitActionGrpd k).map p).obj y'_grpd) =
          Quotient.mk (isIsomorphicSetoid ((principalUnitActionGrpd k).obj A))
            (ActionCategory.objEquiv _ _ m) := by
        have h1 : (coarseGroupoidFunctor (principalUnitActionGrpd k)).map p
            (Quotient.mk (isIsomorphicSetoid ((principalUnitActionGrpd k).obj A')) y'_grpd) =
            (toPrincipalUnitCoarseNatTrans k).app A m := hmq.symm
        rwa [coarseGroupoidFunctor_map_mk, toPrincipalUnitCoarseNatTrans_app_apply] at h1
      have hiso : IsIsomorphic
            (ActionCategory.objEquiv (principalUnitSubgroup k A) (maximalIdeal A.obj.left)
              (maximalIdealEquivariantMap k p y'₀.back))
            (ActionCategory.objEquiv (principalUnitSubgroup k A) (maximalIdeal A.obj.left) m₀) := by
        have hobj : ((principalUnitActionGrpd k).map p).obj y'_grpd =
            ActionCategory.objEquiv _ _ (maximalIdealEquivariantMap k p y'₀.back) :=
          ActionCategory.back_injective (ActionCategory.back_map_obj _ _ y'₀)
        exact hobj ▸ Quotient.exact hmq'
      have horb := ActionCategory.isIsomorphic_iff_orbitRel.mp hiso
      rw [(MulAction.orbitRel _ _).comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at horb
      obtain ⟨u, hu⟩ := horb
      obtain ⟨u', hu'⟩ := principalUnitMap_surjective k hp u
      let m' : maximalIdeal A'.obj.left := u' • y'₀.back
      let m'F : (maximalIdealArtinFunctor k).obj A' := m'
      refine ⟨m'F, Subtype.ext <| Prod.ext ?_ ?_⟩
      · exact (map_smulₛₗ (maximalIdealEquivariantMap k p) u' y'₀.back).trans
          ((congrArg (· • _) hu').trans hu)
      · rw [relativeLiftingMap_apply_snd, toPrincipalUnitCoarseNatTrans_app_apply]
        have hy'₀ : ActionCategory.objEquiv (principalUnitSubgroup k A')
            (maximalIdeal A'.obj.left) y'₀.back = y'₀ :=
          ActionCategory.back_injective rfl
        have horb' : IsIsomorphic
            (ActionCategory.objEquiv (principalUnitSubgroup k A') (maximalIdeal A'.obj.left) m')
            (ActionCategory.objEquiv (principalUnitSubgroup k A')
              (maximalIdeal A'.obj.left) y'₀.back) := by
          rw [ActionCategory.isIsomorphic_iff_orbitRel,
            MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
          exact ⟨u', rfl⟩
        refine Quotient.sound ?_
        change IsIsomorphic (ActionCategory.objEquiv _ _ m') y'₀
        rwa [hy'₀] at horb'

/-- The quotient map `toPrincipalUnitCoarseNatTrans k : 𝔪_A ⟶ 𝔪_A / (1 + 𝔪_A)` is a miniversal
hull of `coarseGroupoidFunctor (principalUnitActionGrpd k)`. -/
instance instIsMiniversalHullToPrincipalUnitCoarse :
    IsMiniversalHull (toPrincipalUnitCoarseNatTrans k) where
  bijective_differential := by
    refine ⟨fun v₁ v₂ hv ↦ ?_,
      surjective_schlessingerDifferential_of_isFormallySmoothNatTrans _⟩
    let m₁ : maximalIdeal (dualNumbers k k).obj.left := v₁.val
    let m₂ : maximalIdeal (dualNumbers k k).obj.left := v₂.val
    have hq : Quotient.mk (isIsomorphicSetoid
          ((principalUnitActionGrpd k).obj (dualNumbers k k)))
          (ActionCategory.objEquiv _ _ m₁) =
        Quotient.mk (isIsomorphicSetoid
          ((principalUnitActionGrpd k).obj (dualNumbers k k)))
          (ActionCategory.objEquiv _ _ m₂) := by
      have h1 : (toPrincipalUnitCoarseNatTrans k).app (dualNumbers k k) v₁.val =
          (toPrincipalUnitCoarseNatTrans k).app (dualNumbers k k) v₂.val :=
        congrArg TangentSpace.val hv
      rwa [toPrincipalUnitCoarseNatTrans_app_apply, toPrincipalUnitCoarseNatTrans_app_apply] at h1
    have horb : MulAction.orbitRel (principalUnitSubgroup k (dualNumbers k k))
        (maximalIdeal (dualNumbers k k).obj.left) m₁ m₂ :=
      ActionCategory.isIsomorphic_iff_orbitRel.mp (Quotient.exact hq)
    rw [(MulAction.orbitRel _ _).comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at horb
    obtain ⟨u, hu⟩ := horb
    refine TangentSpace.ext <| Subtype.ext ?_
    let u₀ : k[ε] := u.1.1; let x₁ : k[ε] := m₁.1; let x₂ : k[ε] := m₂.1
    have hval : u₀ * x₁ = x₂ :=
      congrArg (fun m : maximalIdeal (dualNumbers k k).obj.left ↦ (m.1 : k[ε])) hu
    have hfst_u : TrivSqZeroExt.fst u₀ = 1 :=
      (DFunLike.congr_fun augmentation_dualNumbers u₀).symm.trans u.2
    have hfst_v1 : TrivSqZeroExt.fst x₁ = 0 :=
      (DFunLike.congr_fun augmentation_dualNumbers x₁).symm.trans
        (augmentation_eq_zero_iff.mpr m₁.2)
    have hfst_v2 : TrivSqZeroExt.fst x₂ = 0 :=
      (DFunLike.congr_fun augmentation_dualNumbers x₂).symm.trans
        (augmentation_eq_zero_iff.mpr m₂.2)
    refine TrivSqZeroExt.ext (hfst_v1.trans hfst_v2.symm) ?_
    have hsnd : TrivSqZeroExt.snd (u₀ * x₁) = TrivSqZeroExt.snd x₂ :=
      congrArg TrivSqZeroExt.snd hval
    simpa [TrivSqZeroExt.snd_mul, hfst_u, hfst_v1] using hsnd

/-- The coarse functor of `principalUnitActionGrpd k` satisfies Schlessinger's `(H3)`. -/
instance instHasSchlessingerH3CoarsePrincipalUnit :
    HasSchlessingerH3 (coarseGroupoidFunctor (principalUnitActionGrpd k)) :=
  (hasSchlessingerH3_iff_of_isMiniversalHull (toPrincipalUnitCoarseNatTrans k)).mp inferInstance

private noncomputable def cubeCoeffTwo : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →+ k :=
  QuotientAddGroup.lift (Ideal.span {(Polynomial.X : k[X]) ^ 3}).toAddSubgroup
    (Polynomial.lcoeff k 2).toAddMonoidHom fun q hq ↦ by
      change q ∈ Ideal.span {(Polynomial.X : k[X]) ^ 3} at hq
      rw [Ideal.mem_span_singleton] at hq; obtain ⟨r, rfl⟩ := hq
      change ((Polynomial.X : k[X]) ^ 3 * r).coeff 2 = 0
      rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp

private theorem cubeCoeffTwo_mk (q : k[X]) :
    cubeCoeffTwo k (AdjoinRoot.mk ((Polynomial.X : k[X]) ^ 3) q) = q.coeff 2 := rfl

private theorem cubeCoeffTwo_mul_root (x : AdjoinRoot ((Polynomial.X : k[X]) ^ 3)) :
    cubeCoeffTwo k (x * AdjoinRoot.root ((Polynomial.X : k[X]) ^ 3)) =
      TrivSqZeroExt.snd (R := k) (M := k) ((cubeAlgToDualNumbers k k).hom.left.hom x) := by
  let φk : AdjoinRoot ((Polynomial.X : k[X]) ^ 3) →ₐ[k] k[ε] :=
    AdjoinRoot.liftAlgHom ((Polynomial.X : k[X]) ^ 3) (Algebra.ofId k k[ε]) DualNumber.eps
      (by rw [eval₂_pow, eval₂_X, pow_succ, pow_two, DualNumber.eps_mul_eps, zero_mul])
  rw [show ((cubeAlgToDualNumbers k k).hom.left.hom x : k[ε]) = φk x from
    DFunLike.congr_fun (cubeAlgToDualNumbers_def k k) x]
  induction x using AdjoinRoot.induction_on with
  | ih q =>
    rw [← AdjoinRoot.mk_X, ← map_mul, cubeCoeffTwo_mk, Polynomial.coeff_mul_X]
    dsimp only [φk]; rw [AdjoinRoot.liftAlgHom_mk]
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [Polynomial.coeff_add, Polynomial.eval₂_add, TrivSqZeroExt.snd_add, ih₁, ih₂]
    | monomial n a =>
      rw [Polynomial.coeff_monomial_apply, Polynomial.eval₂_monomial]
      change (if n = 1 then a else 0) =
        TrivSqZeroExt.snd (R := k) (M := k) (algebraMap k k[ε] a * DualNumber.eps ^ n)
      rw [TrivSqZeroExt.algebraMap_eq_inl]
      rcases n with _ | _ | n
      · simp
      · simp [TrivSqZeroExt.inl_mul_eq_smul, ← DualNumber.inr_eq_smul_eps]
      · simp [pow_add]

/-- Negative `[Nontrivial]` witness for `(H4)`:
`coarseGroupoidFunctor (principalUnitActionGrpd k)` fails `(H4)` along `cubeAlgToDualNumbers k k`.
-/
theorem not_hasSchlessingerH4_coarsePrincipalUnit :
    ¬ HasSchlessingerH4 (coarseGroupoidFunctor (principalUnitActionGrpd k)) := by
  intro hH4
  let f := cubeAlgToDualNumbers k k
  have hf := isSmallExtension_cubeAlgToDualNumbers (Λ := k) (k := k)
  let p : k[X] := (Polynomial.X : k[X]) ^ 3
  let r₀ : AdjoinRoot p := AdjoinRoot.root p
  let r : (cubeAlg k k).obj.left := r₀
  have hr_aug : (cubeAlg k k).augmentation r = 0 := augmentation_cubeAlg_root (W := k) (k := k)
  have hr_max : r ∈ maximalIdeal (cubeAlg k k).obj.left := augmentation_eq_zero_iff.mp hr_aug
  have hr2_max : r + r * r ∈ maximalIdeal (cubeAlg k k).obj.left :=
    Submodule.add_mem _ hr_max (Ideal.mul_mem_right r _ hr_max)
  let φk : AdjoinRoot p →ₐ[k] k[ε] :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId k k[ε]) DualNumber.eps
      (by rw [eval₂_pow, eval₂_X, pow_succ, pow_two, DualNumber.eps_mul_eps, zero_mul])
  have hfr2 : (r + r * r, r) ∈ AlgHom.pullback f.hom.left.hom f.hom.left.hom := by
    change (f.hom.left.hom (r + r * r) : k[ε]) = (f.hom.left.hom r : k[ε])
    have h1 : (f.hom.left.hom (r + r * r) : k[ε]) = φk (r₀ + r₀ * r₀) :=
      DFunLike.congr_fun (cubeAlgToDualNumbers_def k k) (r₀ + r₀ * r₀)
    have h2 : (f.hom.left.hom r : k[ε]) = φk r₀ :=
      DFunLike.congr_fun (cubeAlgToDualNumbers_def k k) r₀
    have hfr : φk r₀ = DualNumber.eps := AdjoinRoot.liftAlgHom_root p (Algebra.ofId k k[ε]) _ _
    rw [h1, h2, map_add, map_mul, hfr, DualNumber.eps_mul_eps, add_zero]
  let P := ArtinLocalAlg.pullback f f hf.surjective
  let z₁_alg : P.obj.left := ⟨(r, r), rfl⟩; let z₂_alg : P.obj.left := ⟨(r + r * r, r), hfr2⟩
  have hz₁_max : z₁_alg ∈ maximalIdeal P.obj.left := augmentation_eq_zero_iff.mp <| by
    rw [← augmentation_hom_apply (pullbackFst f f hf.surjective) z₁_alg,
      pullbackFst_hom_left_hom_apply]; exact hr_aug
  have hz₂_max : z₂_alg ∈ maximalIdeal P.obj.left := augmentation_eq_zero_iff.mp <| by
    rw [← augmentation_hom_apply (pullbackFst f f hf.surjective) z₂_alg,
      pullbackFst_hom_left_hom_apply]; exact augmentation_eq_zero_iff.mpr hr2_max
  let m₁ : (maximalIdealArtinFunctor k).obj P := ⟨z₁_alg, hz₁_max⟩
  let m₂ : (maximalIdealArtinFunctor k).obj P := ⟨z₂_alg, hz₂_max⟩
  have hfst_eq : (coarseGroupoidFunctor (principalUnitActionGrpd k)).map
      (pullbackFst f f hf.surjective) ((toPrincipalUnitCoarseNatTrans k).app P m₁) =
      (coarseGroupoidFunctor (principalUnitActionGrpd k)).map
      (pullbackFst f f hf.surjective) ((toPrincipalUnitCoarseNatTrans k).app P m₂) := by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply,
      toPrincipalUnitCoarseNatTrans_app_apply, toPrincipalUnitCoarseNatTrans_app_apply]
    let mf₁ : maximalIdeal (cubeAlg k k).obj.left :=
      (maximalIdealArtinFunctor k).map (pullbackFst f f hf.surjective) m₁
    let mf₂ : maximalIdeal (cubeAlg k k).obj.left :=
      (maximalIdealArtinFunctor k).map (pullbackFst f f hf.surjective) m₂
    refine Quotient.sound (ActionCategory.isIsomorphic_iff_orbitRel (x := mf₁) (y := mf₂) |>.mpr ?_)
    rw [(MulAction.orbitRel _ _).comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨mkPrincipalUnit k ⟨r, hr_max⟩, Subtype.ext ?_⟩
    rw [principalUnitSubgroup_smul_coe, mkPrincipalUnit_coe]
    change (1 + r) * Subtype.val (p := (· ∈ maximalIdeal (cubeAlg k k).obj.left))
        ((maximalIdealArtinFunctor k).map (pullbackFst f f hf.surjective) m₁) =
      Subtype.val (p := (· ∈ maximalIdeal (cubeAlg k k).obj.left))
        ((maximalIdealArtinFunctor k).map (pullbackFst f f hf.surjective) m₂)
    rw [maximalIdealArtinFunctor_map_apply_val, maximalIdealArtinFunctor_map_apply_val,
      pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply]; ring
  have hsnd_eq : (coarseGroupoidFunctor (principalUnitActionGrpd k)).map
      (pullbackSnd f f hf.surjective) ((toPrincipalUnitCoarseNatTrans k).app P m₁) =
      (coarseGroupoidFunctor (principalUnitActionGrpd k)).map
      (pullbackSnd f f hf.surjective) ((toPrincipalUnitCoarseNatTrans k).app P m₂) := by
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine congrArg ((toPrincipalUnitCoarseNatTrans k).app _) (Subtype.ext ?_)
    rw [maximalIdealArtinFunctor_map_apply_val, maximalIdealArtinFunctor_map_apply_val,
      pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply]
  have hq_eq : (toPrincipalUnitCoarseNatTrans k).app P m₁ =
      (toPrincipalUnitCoarseNatTrans k).app P m₂ :=
    (hH4.bijective_pullback_self_of_isSmallExtension f hf).1
      (Subtype.ext (Prod.ext hfst_eq hsnd_eq))
  rw [toPrincipalUnitCoarseNatTrans_app_apply, toPrincipalUnitCoarseNatTrans_app_apply] at hq_eq
  let mp₁ : maximalIdeal P.obj.left := m₁
  let mp₂ : maximalIdeal P.obj.left := m₂
  have horb : MulAction.orbitRel (principalUnitSubgroup k P) (maximalIdeal P.obj.left) mp₁ mp₂ :=
    ActionCategory.isIsomorphic_iff_orbitRel.mp (Quotient.exact hq_eq)
  rw [(MulAction.orbitRel _ _).comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at horb
  obtain ⟨u, hu⟩ := horb
  let u₁ : AdjoinRoot p := (pullbackFst f f hf.surjective).hom.left.hom u.1.1
  let u₂ : AdjoinRoot p := (pullbackSnd f f hf.surjective).hom.left.hom u.1.1
  have hu1 : (u₁ - 1) * r₀ = r₀ * r₀ := by
    have h := congrArg (fun m : maximalIdeal P.obj.left ↦
      ((pullbackFst f f hf.surjective).hom.left.hom m.1 : AdjoinRoot p)) hu
    rw [principalUnitSubgroup_smul_coe, map_mul,
      pullbackFst_hom_left_hom_apply f f hf.surjective z₁_alg,
      pullbackFst_hom_left_hom_apply f f hf.surjective z₂_alg] at h
    change u₁ * r₀ = r₀ + r₀ * r₀ at h; linear_combination h
  have hu2 : (u₂ - 1) * r₀ = 0 := by
    have h := congrArg (fun m : maximalIdeal P.obj.left ↦
      ((pullbackSnd f f hf.surjective).hom.left.hom m.1 : AdjoinRoot p)) hu
    rw [principalUnitSubgroup_smul_coe, map_mul,
      pullbackSnd_hom_left_hom_apply f f hf.surjective z₁_alg,
      pullbackSnd_hom_left_hom_apply f f hf.surjective z₂_alg] at h
    change u₂ * r₀ = r₀ at h; linear_combination h
  have hc1 : TrivSqZeroExt.snd (R := k) (M := k) (f.hom.left.hom (u₁ - 1 : AdjoinRoot p)) = 1 := by
    rw [← cubeCoeffTwo_mul_root k (u₁ - 1), hu1]
    change cubeCoeffTwo k (AdjoinRoot.mk p (Polynomial.X * Polynomial.X)) = 1
    rw [cubeCoeffTwo_mk, ← pow_two]; simp
  have hc2 : TrivSqZeroExt.snd (R := k) (M := k) (f.hom.left.hom (u₂ - 1 : AdjoinRoot p)) = 0 := by
    rw [← cubeCoeffTwo_mul_root k (u₂ - 1), hu2, map_zero]
  have heq_f : f.hom.left.hom (u₁ - 1 : AdjoinRoot p) =
      f.hom.left.hom (u₂ - 1 : AdjoinRoot p) := by
    have hcond := congrArg (fun φ ↦ φ.hom.left.hom u.1.1) (pullback_condition f f hf.surjective)
    rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply] at hcond
    have hsub1 : (f.hom.left.hom (u₁ - 1 : AdjoinRoot p) : (dualNumbers k k).obj.left) =
        f.hom.left.hom ((pullbackFst f f hf.surjective).hom.left.hom u.1.1) - 1 := by
      rw [← map_one f.hom.left.hom, ← map_sub]; rfl
    have hsub2 : (f.hom.left.hom (u₂ - 1 : AdjoinRoot p) : (dualNumbers k k).obj.left) =
        f.hom.left.hom ((pullbackSnd f f hf.surjective).hom.left.hom u.1.1) - 1 := by
      rw [← map_one f.hom.left.hom, ← map_sub]; rfl
    rw [hsub1, hsub2, hcond]
  rw [heq_f, hc2] at hc1; exact zero_ne_one hc1

/-- Active separation witness: the miniversal hull
`toPrincipalUnitCoarseNatTrans k` is NOT a natural isomorphism. -/
theorem not_isIso_toPrincipalUnitCoarseNatTrans :
    ¬ IsIso (toPrincipalUnitCoarseNatTrans k) :=
  mt (isIso_iff_hasSchlessingerH4_of_isMiniversalHull (toPrincipalUnitCoarseNatTrans k)).mp
    (not_hasSchlessingerH4_coarsePrincipalUnit k)

/-- Active separation witness: `toPrincipalUnitCoarseNatTrans k` is formally smooth (and a
miniversal hull) yet NOT formally étale. -/
theorem not_isFormallyEtaleNatTrans_toPrincipalUnitCoarseNatTrans :
    ¬ IsFormallyEtaleNatTrans (toPrincipalUnitCoarseNatTrans k) :=
  mt (isFormallyEtaleNatTrans_iff_isIso (toPrincipalUnitCoarseNatTrans k)).mp
    (not_isIso_toPrincipalUnitCoarseNatTrans k)

end PrincipalUnitActionWitness

end Deformation
