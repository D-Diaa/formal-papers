/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Deformation.SchlessingerFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Infinitesimal Scheme Deformations and Locally Trivial Deformation Functors

Let `k` be a field and `p₀ : X₀ ⟶ Spec (.of k)` a scheme over `k`. Over the Artinian coefficient
category `TauCeti.Deformation.ArtinLocalAlg k k`, this module develops global and Zariski-locally
trivial infinitesimal deformations of `X₀`. All definitions and results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Infinitesimal scheme deformations (`AlgebraicGeometry.Scheme.DeformationOver`)**: packages a
   flat total space `proj : scheme ⟶ Spec A` together with a closed immersion
   `closedImm : X₀ ⟶ scheme` forming a Cartesian square over `A.specAug : Spec k ⟶ Spec A`, proves
   that `closedImm` is automatically a thickening (`instIsThickeningClosedImm`), defines deformation
   isomorphisms `DeformationOver.Iso` and the isomorphism setoid `deformationSetoid`, constructs the
   trivial product deformation `DeformationOver.trivial`, and proves uniqueness up to isomorphism
   over the residue field `ArtinLocalAlg.residue k k`.
2. **Base change and Zariski-open restriction (`DeformationOver.baseChange`,
   `DeformationOver.restrict`)**: defines covariant base change along morphisms `f : A ⟶ B` in
   `ArtinLocalAlg k k`, proves functoriality isomorphisms up to `DeformationOver.Iso`, lifts every
   Zariski open `U : X₀.Opens` uniquely across the thickening `closedImm` to an open subscheme
   `D.liftOpens U` of `D.scheme`, constructs the restricted deformation `D.restrict U`, and proves
   compatibility of open restriction with `Iso`, `trivial`, and `baseChange`.
3. **Locally trivial deformations and Schlessinger functors (`DeformationOver.IsLocallyTrivial`,
   `deformationFunctor`, `locallyTrivialDeformationFunctor`)**: defines trivial and Zariski-locally
   trivial deformations, proves equivalence between pointwise open-neighborhood triviality and
   open-cover triviality (`isLocallyTrivial_iff_exists_iSup_eq_top`), proves stability of
   `IsLocallyTrivial` under `Iso` and `baseChange`, constructs the covariant functors
   $\mathrm{Def}_{X_0}$ and $\mathrm{Def}'_{X_0}$ on `ArtinLocalAlg k k` together with the
   injective forgetful transformation $\mathrm{Def}'_{X_0} \hookrightarrow \mathrm{Def}_{X_0}$, and
   proves Schlessinger's connectedness condition $(\mathrm{H}_0)$ for both functors.

## Main definitions

* `AlgebraicGeometry.Scheme.DeformationOver`: flat infinitesimal deformations of `(X₀, p₀)` over
  `A : ArtinLocalAlg k k`.
* `AlgebraicGeometry.Scheme.DeformationOver.Iso`: isomorphisms of deformations over `A`, with
  `Iso.refl`, `Iso.symm`, and `Iso.trans`.
* `AlgebraicGeometry.Scheme.DeformationOver.trivial`: product deformation
  `X₀ ×_{Spec k} Spec A`.
* `AlgebraicGeometry.Scheme.DeformationOver.baseChange`,
  `AlgebraicGeometry.Scheme.DeformationOver.Iso.baseChange`: base change along `f : A ⟶ B`.
* `AlgebraicGeometry.Scheme.DeformationOver.liftOpens`,
  `AlgebraicGeometry.Scheme.DeformationOver.restrict`: Zariski-open lifting across thickenings and
  restricted deformations `D|_U`.
* `AlgebraicGeometry.Scheme.DeformationOver.IsTrivial`,
  `AlgebraicGeometry.Scheme.DeformationOver.IsLocallyTrivial`: trivial and Zariski-locally trivial
  deformations.
* `AlgebraicGeometry.Scheme.deformationSetoid`, `AlgebraicGeometry.Scheme.deformationFunctor`,
  `AlgebraicGeometry.Scheme.locallyTrivialSetoid`,
  `AlgebraicGeometry.Scheme.locallyTrivialDeformationFunctor`: isomorphism setoids and covariant
  deformation functors on `ArtinLocalAlg k k`.

## Main results

* `AlgebraicGeometry.Scheme.DeformationOver.instIsThickeningClosedImm`: the special-fiber closed
  immersion `D.closedImm` of any deformation is a scheme thickening.
* `AlgebraicGeometry.Scheme.DeformationOver.mem_liftOpens_closedImm_iff`,
  `AlgebraicGeometry.Scheme.DeformationOver.preimage_liftOpens`,
  `AlgebraicGeometry.Scheme.DeformationOver.liftOpens_preimage`: inverse bijection between open
  subsets of `X₀` and open subsets of `D.scheme`.
* `AlgebraicGeometry.Scheme.DeformationOver.baseChangeIdIso`,
  `AlgebraicGeometry.Scheme.DeformationOver.baseChangeCompIso`,
  `AlgebraicGeometry.Scheme.DeformationOver.baseChangeTrivialIso`: functoriality and triviality
  coherence isomorphisms for base change.
* `AlgebraicGeometry.Scheme.DeformationOver.restrictIso`,
  `AlgebraicGeometry.Scheme.DeformationOver.restrictTrivialIso`,
  `AlgebraicGeometry.Scheme.DeformationOver.restrictBaseChangeIso`: compatibility of open
  restriction with isomorphisms, trivial deformations, and base change.
* `AlgebraicGeometry.Scheme.DeformationOver.residueIsoTrivial`: uniqueness up to isomorphism over
  `ArtinLocalAlg.residue k k`.
* `AlgebraicGeometry.Scheme.DeformationOver.isLocallyTrivial_iff_exists_iSup_eq_top`,
  `AlgebraicGeometry.Scheme.DeformationOver.Iso.isLocallyTrivial_iff`,
  `AlgebraicGeometry.Scheme.DeformationOver.IsLocallyTrivial.baseChange`: cover characterization
  and stability of Zariski-local triviality.
* `AlgebraicGeometry.Scheme.locallyTrivialToDeformationNatTrans`,
  `AlgebraicGeometry.Scheme.locallyTrivialToDeformationNatTrans_injective`: componentwise
  injective forgetful natural transformation.
* `AlgebraicGeometry.Scheme.instHasSchlessingerH0DeformationFunctor`,
  `AlgebraicGeometry.Scheme.instHasSchlessingerH0LocallyTrivialDeformationFunctor`: Schlessinger's
  connectedness condition `(H0)` for both deformation functors.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften **166**,
  Springer-Verlag New York, Ch. I, ISBN 978-3-540-05113-8.
* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York-Heidelberg, Ch. II (§§2–4) & Ch. III (§9), ISBN 0-387-90244-9,
  MR463157.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  Ch. 3 (§7) & Ch. 8 (§28), ISBN 978-1-139-17176-2, doi:10.1017/cbo9781139171762.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. **130** (1968), 208–222.
* E. Sernesi, *Deformations of Algebraic Schemes*, Grundlehren der mathematischen
  Wissenschaften **334**, Springer-Verlag, Berlin, 2006, §§1.2, 2.4.

## Tags

algebraic geometry, deformation theory, locally trivial deformation, scheme thickening,
Schlessinger conditions
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.Deformation TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

section DeformationCarrier

variable {k : Type u} [Field k] (X₀ : Scheme.{u}) (p₀ : X₀ ⟶ Spec (.of k))
  (A : ArtinLocalAlg k k)

/-- An infinitesimal deformation of a `k`-scheme `(X₀, p₀ : X₀ ⟶ Spec k)` over an Artinian local
augmented `k`-algebra `A : ArtinLocalAlg k k` consists of a flat morphism `proj : scheme ⟶ Spec A`
and a closed immersion `closedImm : X₀ ⟶ scheme` forming a Cartesian square with `A.specAug`. -/
structure DeformationOver : Type (u + 1) where
  /-- Total space scheme `X` of the deformation. -/
  scheme : Scheme.{u}
  /-- Flat structural projection `X ⟶ Spec A`. -/
  proj : scheme ⟶ Spec (.of A.obj.left)
  /-- Special-fiber closed immersion `X₀ ⟶ X`. -/
  closedImm : X₀ ⟶ scheme
  /-- Flatness of `proj : X ⟶ Spec A`. -/
  flat_proj : Flat proj := by infer_instance
  /-- Closed-immersion property of `closedImm : X₀ ⟶ X`. -/
  isClosedImmersion_closedImm : IsClosedImmersion closedImm := by infer_instance
  /-- Cartesian square identifying `X₀` with `X ×_{Spec A} Spec k`. -/
  isPullback : IsPullback closedImm p₀ proj A.specAug

namespace DeformationOver

variable {X₀ p₀ A}

attribute [instance] flat_proj isClosedImmersion_closedImm

/-- Commutativity `D.closedImm ≫ D.proj = p₀ ≫ A.specAug` of the special-fiber square. -/
theorem w (D : DeformationOver X₀ p₀ A) :
    D.closedImm ≫ D.proj = p₀ ≫ A.specAug :=
  D.isPullback.w

/-- The special-fiber closed immersion `D.closedImm : X₀ ⟶ D.scheme` is a scheme thickening, being
the pullback of the Artinian augmentation thickening `A.specAug`. -/
instance instIsThickeningClosedImm (D : DeformationOver X₀ p₀ A) :
    IsThickening D.closedImm :=
  MorphismProperty.of_isPullback D.isPullback.flip inferInstance

/-- An isomorphism `D₁ ≅ D₂` of deformations of `(X₀, p₀)` over `A` is a scheme isomorphism
`D₁.scheme ≅ D₂.scheme` over `Spec A` commuting with the closed immersions from `X₀`. -/
@[ext]
structure Iso (D₁ D₂ : DeformationOver X₀ p₀ A) where
  /-- Underlying scheme isomorphism `D₁.scheme ≅ D₂.scheme`. -/
  iso : D₁.scheme ≅ D₂.scheme
  /-- Compatibility with projections to `Spec A`. -/
  proj_comp : iso.hom ≫ D₂.proj = D₁.proj
  /-- Compatibility with special-fiber closed immersions from `X₀`. -/
  closedImm_comp : D₁.closedImm ≫ iso.hom = D₂.closedImm

namespace Iso

/-- Identity isomorphism of a deformation `D`. -/
@[expose]
def refl (D : DeformationOver X₀ p₀ A) : Iso D D where
  iso := CategoryTheory.Iso.refl D.scheme
  proj_comp := Category.id_comp D.proj
  closedImm_comp := Category.comp_id D.closedImm

/-- Inverse of a deformation isomorphism. -/
@[expose]
def symm {D₁ D₂ : DeformationOver X₀ p₀ A} (e : Iso D₁ D₂) : Iso D₂ D₁ where
  iso := e.iso.symm
  proj_comp := by
    rw [CategoryTheory.Iso.symm_hom, ← e.proj_comp, ← Category.assoc, e.iso.inv_hom_id,
      Category.id_comp]
  closedImm_comp := by
    rw [CategoryTheory.Iso.symm_hom, ← e.closedImm_comp, Category.assoc, e.iso.hom_inv_id,
      Category.comp_id]

/-- Composition of deformation isomorphisms. -/
@[expose]
def trans {D₁ D₂ D₃ : DeformationOver X₀ p₀ A} (e₁ : Iso D₁ D₂) (e₂ : Iso D₂ D₃) :
    Iso D₁ D₃ where
  iso := e₁.iso ≪≫ e₂.iso
  proj_comp := by
    rw [CategoryTheory.Iso.trans_hom, Category.assoc, e₂.proj_comp, e₁.proj_comp]
  closedImm_comp := by
    rw [CategoryTheory.Iso.trans_hom, ← Category.assoc, e₁.closedImm_comp, e₂.closedImm_comp]

end Iso

private theorem specAug_comp_specStruct_id (A : ArtinLocalAlg k k) :
    A.specAug ≫ A.specStruct = 𝟙 (Spec (.of k)) := by
  rw [ArtinLocalAlg.specAug_comp_specStruct]
  have hid : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := by ext x; simp
  rw [hid, Spec.map_id]

private theorem isPullback_trivial_aux (X₀ : Scheme.{u}) (p₀ : X₀ ⟶ Spec (.of k))
    (A : ArtinLocalAlg k k) :
    IsPullback
      (pullback.lift (𝟙 X₀) (p₀ ≫ A.specAug)
        (by rw [Category.id_comp, Category.assoc, specAug_comp_specStruct_id, Category.comp_id]))
      p₀
      (pullback.snd p₀ A.specStruct)
      A.specAug := by
  have hw : (𝟙 X₀) ≫ p₀ = (p₀ ≫ A.specAug) ≫ A.specStruct := by
    rw [Category.id_comp, Category.assoc, specAug_comp_specStruct_id, Category.comp_id]
  have hright : ∀ s : PullbackCone (pullback.snd p₀ A.specStruct) A.specAug,
      (s.fst ≫ pullback.fst p₀ A.specStruct) ≫ p₀ = s.snd := fun s ↦ by
    rw [Category.assoc, pullback.condition, ← Category.assoc, s.condition, Category.assoc,
      specAug_comp_specStruct_id, Category.comp_id]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (pullback.lift_snd (𝟙 X₀) (p₀ ≫ A.specAug) hw)
    (fun s ↦ s.fst ≫ pullback.fst p₀ A.specStruct)
    (fun s ↦ by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hright s, ← s.condition])
    hright
    (fun s m hm₁ _ ↦ by
      rw [← Category.comp_id m, ← pullback.lift_fst (𝟙 X₀) (p₀ ≫ A.specAug) hw,
        ← Category.assoc, hm₁]))

variable (X₀ p₀ A) in
/-- The trivial product deformation `X₀ ×_{Spec k} Spec A` of `(X₀, p₀)` over `A`. -/
noncomputable def trivial : DeformationOver X₀ p₀ A :=
  let hpb := isPullback_trivial_aux X₀ p₀ A
  { scheme := pullback p₀ A.specStruct
    proj := pullback.snd p₀ A.specStruct
    closedImm := pullback.lift (𝟙 X₀) (p₀ ≫ A.specAug)
      (by rw [Category.id_comp, Category.assoc, specAug_comp_specStruct_id, Category.comp_id])
    flat_proj := by
      have : Flat p₀ := inferInstance
      infer_instance
    isClosedImmersion_closedImm := MorphismProperty.of_isPullback hpb.flip inferInstance
    isPullback := hpb }

private theorem trivial_closedImm_fst :
    (trivial X₀ p₀ A).closedImm ≫ pullback.fst p₀ A.specStruct = 𝟙 X₀ :=
  pullback.lift_fst _ _ _

private theorem trivial_closedImm_snd :
    (trivial X₀ p₀ A).closedImm ≫ pullback.snd p₀ A.specStruct = p₀ ≫ A.specAug :=
  pullback.lift_snd _ _ _

/-- Over `ArtinLocalAlg.residue k k`, every deformation is canonically isomorphic to `trivial`. -/
noncomputable def residueIsoTrivial (D : DeformationOver X₀ p₀ (ArtinLocalAlg.residue k k)) :
    Iso D (trivial X₀ p₀ (ArtinLocalAlg.residue k k)) := by
  have haug : (ArtinLocalAlg.residue k k).specAug = 𝟙 (Spec (.of k)) :=
    ArtinLocalAlg.specAug_residue k k
  have hpb1 : IsPullback D.closedImm p₀ D.proj (𝟙 (Spec (.of k))) :=
    haug ▸ D.isPullback
  let T := trivial X₀ p₀ (ArtinLocalAlg.residue k k)
  have hpb2 : IsPullback T.closedImm p₀ T.proj (𝟙 (Spec (.of k))) :=
    haug ▸ T.isPullback
  have h1 : IsIso D.closedImm := hpb1.isIso_fst_of_isIso (IsIso.id _)
  have h2 : IsIso T.closedImm := hpb2.isIso_fst_of_isIso (IsIso.id _)
  let e1 : X₀ ≅ D.scheme := @asIso _ _ _ _ D.closedImm h1
  let e2 : X₀ ≅ T.scheme := @asIso _ _ _ _ T.closedImm h2
  refine
    { iso := e1.symm ≪≫ e2
      proj_comp := ?_
      closedImm_comp := ?_ }
  · calc (e1.symm ≪≫ e2).hom ≫ T.proj
      _ = e1.inv ≫ (T.closedImm ≫ T.proj) := by simp [e2]
      _ = e1.inv ≫ (D.closedImm ≫ D.proj) := by rw [T.w, D.w]
      _ = D.proj := by simp [e1]
  · change D.closedImm ≫ (e1.inv ≫ e2.hom) = T.closedImm
    simp [e1, e2]

end DeformationOver

end DeformationCarrier

section BaseChangeAndRestriction

variable {k : Type u} [Field k] {X₀ : Scheme.{u}} {p₀ : X₀ ⟶ Spec (.of k)}
  {A B C : ArtinLocalAlg k k}

namespace DeformationOver

private theorem isPullback_baseChange_aux (D : DeformationOver X₀ p₀ A) (f : A ⟶ B) :
    IsPullback
      (pullback.lift D.closedImm (p₀ ≫ B.specAug)
        (by rw [Category.assoc, ArtinLocalAlg.specAug_comp_specMap, D.w]))
      p₀
      (pullback.snd D.proj (ArtinLocalAlg.specMap f))
      B.specAug := by
  refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback D.proj (ArtinLocalAlg.specMap f))
  · simpa [ArtinLocalAlg.specAug_comp_specMap] using D.isPullback
  · simp

/-- Covariant base change `D ×_{Spec A} Spec B` of `D : DeformationOver X₀ p₀ A` along a morphism
`f : A ⟶ B` in `ArtinLocalAlg k k`. -/
noncomputable def baseChange (D : DeformationOver X₀ p₀ A) (f : A ⟶ B) :
    DeformationOver X₀ p₀ B :=
  let hpb := isPullback_baseChange_aux D f
  { scheme := pullback D.proj (ArtinLocalAlg.specMap f)
    proj := pullback.snd D.proj (ArtinLocalAlg.specMap f)
    closedImm := pullback.lift D.closedImm (p₀ ≫ B.specAug)
      (by rw [Category.assoc, ArtinLocalAlg.specAug_comp_specMap, D.w])
    flat_proj := inferInstance
    isClosedImmersion_closedImm := MorphismProperty.of_isPullback hpb.flip inferInstance
    isPullback := hpb }

private theorem baseChange_closedImm_fst (D : DeformationOver X₀ p₀ A) (f : A ⟶ B) :
    (D.baseChange f).closedImm ≫ pullback.fst D.proj (ArtinLocalAlg.specMap f) = D.closedImm :=
  pullback.lift_fst _ _ _

private theorem baseChange_closedImm_snd (D : DeformationOver X₀ p₀ A) (f : A ⟶ B) :
    (D.baseChange f).closedImm ≫ pullback.snd D.proj (ArtinLocalAlg.specMap f) =
      p₀ ≫ B.specAug :=
  pullback.lift_snd _ _ _

/-- `baseChange` transfers deformation isomorphisms `D₁.Iso D₂` to
`(D₁.baseChange f).Iso (D₂.baseChange f)`. -/
noncomputable def Iso.baseChange {D₁ D₂ : DeformationOver X₀ p₀ A} (e : Iso D₁ D₂) (f : A ⟶ B) :
    Iso (D₁.baseChange f) (D₂.baseChange f) where
  iso :=
    { hom := pullback.map D₁.proj (ArtinLocalAlg.specMap f) D₂.proj (ArtinLocalAlg.specMap f)
        e.iso.hom (𝟙 _) (𝟙 _) (by simp [e.proj_comp]) (by simp)
      inv := pullback.map D₂.proj (ArtinLocalAlg.specMap f) D₁.proj (ArtinLocalAlg.specMap f)
        e.iso.inv (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id, ← e.proj_comp, ← Category.assoc, e.iso.inv_hom_id,
            Category.id_comp])
        (by simp)
      hom_inv_id := by
        dsimp only [DeformationOver.baseChange]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, e.iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
          simp
      inv_hom_id := by
        dsimp only [DeformationOver.baseChange]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, e.iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd]
          simp }
  proj_comp := by simp [DeformationOver.baseChange]
  closedImm_comp := by
    apply pullback.hom_ext
    · simp [DeformationOver.baseChange, e.closedImm_comp]
    · simp [DeformationOver.baseChange]

/-- Base change along `𝟙 A` is canonically isomorphic to `D`. -/
noncomputable def baseChangeIdIso (D : DeformationOver X₀ p₀ A) :
    Iso (D.baseChange (𝟙 A)) D := by
  have hid : ArtinLocalAlg.specMap (𝟙 A) = 𝟙 (Spec (.of A.obj.left)) :=
    ArtinLocalAlg.specMap_id A
  have hpb : IsPullback
      (pullback.fst D.proj (ArtinLocalAlg.specMap (𝟙 A)))
      (pullback.snd D.proj (ArtinLocalAlg.specMap (𝟙 A)))
      D.proj
      (𝟙 (Spec (.of A.obj.left))) :=
    hid ▸ IsPullback.of_hasPullback D.proj (ArtinLocalAlg.specMap (𝟙 A))
  have hfst : IsIso (pullback.fst D.proj (ArtinLocalAlg.specMap (𝟙 A))) :=
    hpb.isIso_fst_of_isIso (IsIso.id _)
  refine
    { iso := @asIso _ _ _ _ (pullback.fst D.proj (ArtinLocalAlg.specMap (𝟙 A))) hfst
      proj_comp := ?_
      closedImm_comp := ?_ }
  · change pullback.fst D.proj (ArtinLocalAlg.specMap (𝟙 A)) ≫ D.proj =
      pullback.snd D.proj (ArtinLocalAlg.specMap (𝟙 A))
    have hw := hpb.w
    rwa [Category.comp_id] at hw
  · change (D.baseChange (𝟙 A)).closedImm ≫
      pullback.fst D.proj (ArtinLocalAlg.specMap (𝟙 A)) = D.closedImm
    exact D.baseChange_closedImm_fst (𝟙 A)

/-- Base change along `f ≫ g` is canonically isomorphic to iterated base change. -/
noncomputable def baseChangeCompIso (D : DeformationOver X₀ p₀ A) (f : A ⟶ B) (g : B ⟶ C) :
    Iso (D.baseChange (f ≫ g)) ((D.baseChange f).baseChange g) := by
  -- Step 1: Paste the two base-change pullback squares along `f` and `g`.
  let fstF : (D.baseChange f).scheme ⟶ D.scheme := pullback.fst D.proj (ArtinLocalAlg.specMap f)
  let sq1 : IsPullback fstF (pullback.snd D.proj (ArtinLocalAlg.specMap f)) D.proj
      (ArtinLocalAlg.specMap f) :=
    IsPullback.of_hasPullback D.proj (ArtinLocalAlg.specMap f)
  let sq2 := IsPullback.of_hasPullback (D.baseChange f).proj (ArtinLocalAlg.specMap g)
  have hpaste : IsPullback
      (pullback.fst (D.baseChange f).proj (ArtinLocalAlg.specMap g) ≫ fstF)
      (pullback.snd (D.baseChange f).proj (ArtinLocalAlg.specMap g))
      D.proj
      (ArtinLocalAlg.specMap (f ≫ g)) := by
    rw [ArtinLocalAlg.specMap_comp]
    exact sq2.paste_horiz sq1
  let sqComp := IsPullback.of_hasPullback D.proj (ArtinLocalAlg.specMap (f ≫ g))
  let cComp : X₀ ⟶ pullback D.proj (ArtinLocalAlg.specMap (f ≫ g)) :=
    (D.baseChange (f ≫ g)).closedImm
  let cFG : X₀ ⟶ pullback (D.baseChange f).proj (ArtinLocalAlg.specMap g) :=
    ((D.baseChange f).baseChange g).closedImm
  let u := (sqComp.isoPullback ≪≫ hpaste.isoPullback.symm).hom
  -- Step 2: Check projection and special-fiber compatibility via `hpaste.hom_ext`.
  refine
    { iso := sqComp.isoPullback ≪≫ hpaste.isoPullback.symm
      proj_comp := ?_
      closedImm_comp := ?_ }
  · change u ≫ pullback.snd (D.baseChange f).proj (ArtinLocalAlg.specMap g) =
      pullback.snd D.proj (ArtinLocalAlg.specMap (f ≫ g))
    dsimp [u]
    rw [Category.assoc, hpaste.isoPullback_inv_snd, sqComp.isoPullback_hom_snd]
  · change cComp ≫ u = cFG
    have hhom₁ : u ≫ (pullback.fst (D.baseChange f).proj (ArtinLocalAlg.specMap g) ≫ fstF) =
        pullback.fst D.proj (ArtinLocalAlg.specMap (f ≫ g)) := by
      dsimp [u]
      rw [Category.assoc, hpaste.isoPullback_inv_fst, sqComp.isoPullback_hom_fst]
    have hhom₂ : u ≫ pullback.snd (D.baseChange f).proj (ArtinLocalAlg.specMap g) =
        pullback.snd D.proj (ArtinLocalAlg.specMap (f ≫ g)) := by
      dsimp [u]
      rw [Category.assoc, hpaste.isoPullback_inv_snd, sqComp.isoPullback_hom_snd]
    have hcComp₁ : cComp ≫ pullback.fst D.proj (ArtinLocalAlg.specMap (f ≫ g)) = D.closedImm :=
      D.baseChange_closedImm_fst (f ≫ g)
    have hcComp₂ : cComp ≫ pullback.snd D.proj (ArtinLocalAlg.specMap (f ≫ g)) =
        p₀ ≫ C.specAug :=
      D.baseChange_closedImm_snd (f ≫ g)
    have hcFG₁ : cFG ≫ pullback.fst (D.baseChange f).proj (ArtinLocalAlg.specMap g) =
        (D.baseChange f).closedImm :=
      (D.baseChange f).baseChange_closedImm_fst g
    have hcFG₂ : cFG ≫ pullback.snd (D.baseChange f).proj (ArtinLocalAlg.specMap g) =
        p₀ ≫ C.specAug :=
      (D.baseChange f).baseChange_closedImm_snd g
    refine hpaste.hom_ext ?_ ?_
    · calc (cComp ≫ u) ≫ (pullback.fst (D.baseChange f).proj (ArtinLocalAlg.specMap g) ≫ fstF)
        _ = cComp ≫ pullback.fst D.proj (ArtinLocalAlg.specMap (f ≫ g)) := by
            rw [Category.assoc, hhom₁]
        _ = D.closedImm := hcComp₁
        _ = (D.baseChange f).closedImm ≫ fstF := (D.baseChange_closedImm_fst f).symm
        _ = cFG ≫ (pullback.fst (D.baseChange f).proj (ArtinLocalAlg.specMap g) ≫ fstF) := by
            rw [← Category.assoc, hcFG₁]
    · calc (cComp ≫ u) ≫ pullback.snd (D.baseChange f).proj (ArtinLocalAlg.specMap g)
        _ = cComp ≫ pullback.snd D.proj (ArtinLocalAlg.specMap (f ≫ g)) := by
            rw [Category.assoc, hhom₂]
        _ = p₀ ≫ C.specAug := hcComp₂
        _ = cFG ≫ pullback.snd (D.baseChange f).proj (ArtinLocalAlg.specMap g) := hcFG₂.symm

/-- Base change of `trivial X₀ p₀ A` along `f : A ⟶ B` is canonically isomorphic to
`trivial X₀ p₀ B`. -/
noncomputable def baseChangeTrivialIso (f : A ⟶ B) :
    Iso ((trivial X₀ p₀ A).baseChange f) (trivial X₀ p₀ B) := by
  let T := trivial X₀ p₀ A
  let fstT : T.scheme ⟶ X₀ := pullback.fst p₀ A.specStruct
  let cTriv : X₀ ⟶ pullback T.proj (ArtinLocalAlg.specMap f) := (T.baseChange f).closedImm
  let sq1 : IsPullback fstT (pullback.snd p₀ A.specStruct) p₀ A.specStruct :=
    IsPullback.of_hasPullback p₀ A.specStruct
  let sq2 := IsPullback.of_hasPullback T.proj (ArtinLocalAlg.specMap f)
  have hpaste : IsPullback
      (pullback.fst T.proj (ArtinLocalAlg.specMap f) ≫ fstT)
      (pullback.snd T.proj (ArtinLocalAlg.specMap f))
      p₀
      B.specStruct := by
    rw [← ArtinLocalAlg.specMap_comp_specStruct f]
    exact sq2.paste_horiz sq1
  let sqB := IsPullback.of_hasPullback p₀ B.specStruct
  refine
    { iso := hpaste.isoPullback
      proj_comp := hpaste.isoPullback_hom_snd
      closedImm_comp := ?_ }
  change cTriv ≫ hpaste.isoPullback.hom = (trivial X₀ p₀ B).closedImm
  have hcTriv₁ : cTriv ≫ pullback.fst T.proj (ArtinLocalAlg.specMap f) = T.closedImm :=
    T.baseChange_closedImm_fst f
  have hcTriv₂ : cTriv ≫ pullback.snd T.proj (ArtinLocalAlg.specMap f) = p₀ ≫ B.specAug :=
    T.baseChange_closedImm_snd f
  have hTfst : T.closedImm ≫ fstT = 𝟙 X₀ := trivial_closedImm_fst
  refine sqB.hom_ext
    (Eq.trans ?_ trivial_closedImm_fst.symm)
    (Eq.trans ?_ trivial_closedImm_snd.symm)
  · calc (cTriv ≫ hpaste.isoPullback.hom) ≫ pullback.fst p₀ B.specStruct
      _ = cTriv ≫ (pullback.fst T.proj (ArtinLocalAlg.specMap f) ≫ fstT) := by
          rw [Category.assoc, hpaste.isoPullback_hom_fst]
      _ = T.closedImm ≫ fstT := by rw [← Category.assoc, hcTriv₁]
      _ = 𝟙 X₀ := hTfst
  · calc (cTriv ≫ hpaste.isoPullback.hom) ≫ pullback.snd p₀ B.specStruct
      _ = cTriv ≫ pullback.snd T.proj (ArtinLocalAlg.specMap f) := by
          rw [Category.assoc, hpaste.isoPullback_hom_snd]
      _ = p₀ ≫ B.specAug := hcTriv₂

/-- Open subset of `D.scheme` lifting an open subset `U : X₀.Opens` across the closed embedding
`D.closedImm`. -/
@[expose]
def liftOpens (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) : D.scheme.Opens :=
  ⟨(D.closedImm '' (U : Set X₀)ᶜ)ᶜ,
    isOpen_compl_iff.mpr (D.closedImm.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl)⟩

/-- Membership in `D.liftOpens U` after `D.closedImm` coincides with membership in `U`. -/
@[simp, grind =]
theorem mem_liftOpens_closedImm_iff (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) (x : X₀) :
    D.closedImm x ∈ D.liftOpens U ↔ x ∈ U := by
  change D.closedImm x ∉ D.closedImm '' (U : Set X₀)ᶜ ↔ x ∈ U
  rw [D.closedImm.isClosedEmbedding.injective.mem_set_image, Set.mem_compl_iff, not_not]
  rfl

/-- Preimage of `D.liftOpens U` under `D.closedImm` recovers `U`. -/
@[simp, grind =]
theorem preimage_liftOpens (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) :
    D.closedImm ⁻¹ᵁ D.liftOpens U = U := by
  ext x
  exact D.mem_liftOpens_closedImm_iff U x

/-- `D.liftOpens` and `D.closedImm ⁻¹ᵁ -` are mutually inverse on open subsets. -/
@[simp, grind =]
theorem liftOpens_preimage (D : DeformationOver X₀ p₀ A) (V : D.scheme.Opens) :
    D.liftOpens (D.closedImm ⁻¹ᵁ V) = V := by
  ext y
  obtain ⟨x, rfl⟩ := (Surjective.surj : Function.Surjective D.closedImm) y
  change D.closedImm x ∈ D.liftOpens (D.closedImm ⁻¹ᵁ V) ↔ D.closedImm x ∈ V
  rw [D.mem_liftOpens_closedImm_iff]
  rfl

private noncomputable def restrictClosedImm (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) :
    (U : Scheme.{u}) ⟶ (D.liftOpens U : Scheme.{u}) :=
  IsOpenImmersion.lift (D.liftOpens U).ι (U.ι ≫ D.closedImm) <| by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change D.closedImm (U.ι x) ∈ D.liftOpens U
    rw [D.mem_liftOpens_closedImm_iff]
    exact x.2

private theorem restrictClosedImm_comp_ι (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) :
    D.restrictClosedImm U ≫ (D.liftOpens U).ι = U.ι ≫ D.closedImm :=
  IsOpenImmersion.lift_fac _ _ _

private theorem isPullback_restrict_open (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) :
    IsPullback (D.restrictClosedImm U) U.ι (D.liftOpens U).ι D.closedImm :=
  IsOpenImmersion.isPullback (D.restrictClosedImm U) U.ι (D.liftOpens U).ι D.closedImm
    (D.restrictClosedImm_comp_ι U).symm
    (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, D.preimage_liftOpens])

private theorem isClosedImmersion_restrictClosedImm (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) :
    IsClosedImmersion (D.restrictClosedImm U) :=
  MorphismProperty.of_isPullback (D.isPullback_restrict_open U).flip inferInstance

private theorem isPullback_restrict_aux (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) :
    IsPullback (D.restrictClosedImm U) (U.ι ≫ p₀) ((D.liftOpens U).ι ≫ D.proj) A.specAug := by
  let hpb_open := D.isPullback_restrict_open U
  have : IsClosedImmersion (D.restrictClosedImm U) := D.isClosedImmersion_restrictClosedImm U
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (by rw [← Category.assoc, D.restrictClosedImm_comp_ι, Category.assoc, D.w, Category.assoc])
    (fun s ↦
      let l₁ : s.pt ⟶ X₀ :=
        D.isPullback.lift (s.fst ≫ (D.liftOpens U).ι) s.snd
          (by rw [Category.assoc]; exact s.condition)
      hpb_open.lift s.fst l₁ (D.isPullback.lift_fst _ _ _).symm)
    (fun s ↦ hpb_open.lift_fst _ _ _)
    (fun s ↦ by
      rw [← Category.assoc, hpb_open.lift_snd]
      exact D.isPullback.lift_snd _ _ _)
    (fun s m hm₁ _ ↦ by
      rw [← cancel_mono (D.restrictClosedImm U), hm₁]
      exact (hpb_open.lift_fst _ _ _).symm))

/-- Restriction `D|_U` of `D : DeformationOver X₀ p₀ A` to any Zariski open `U : X₀.Opens`. -/
noncomputable def restrict (D : DeformationOver X₀ p₀ A) (U : X₀.Opens) :
    DeformationOver (U : Scheme.{u}) (U.ι ≫ p₀) A where
  scheme := (D.liftOpens U : Scheme.{u})
  proj := (D.liftOpens U).ι ≫ D.proj
  closedImm := D.restrictClosedImm U
  flat_proj := inferInstance
  isClosedImmersion_closedImm := D.isClosedImmersion_restrictClosedImm U
  isPullback := D.isPullback_restrict_aux U

private theorem range_comp_liftOpens_eq {Y : Scheme.{u}} (D₁ : DeformationOver X₀ p₀ A)
    (U : X₀.Opens) (g : Y ⟶ D₁.scheme) (c : X₀ ⟶ Y) [Surjective c]
    (hc : c ≫ g = D₁.closedImm) (V : Y.Opens) (hV : c ⁻¹ᵁ V = U) :
    Set.range (V.ι ≫ g) = Set.range (D₁.liftOpens U).ι := by
  rw [Scheme.Opens.range_ι]
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := (Surjective.surj : Function.Surjective c) (V.ι v)
    have hgx : g (V.ι v) = D₁.closedImm x := by rw [← hx, ← Scheme.Hom.comp_apply, hc]
    change g (V.ι v) ∈ D₁.liftOpens U
    rw [hgx, D₁.mem_liftOpens_closedImm_iff, ← hV]
    change c x ∈ V
    rw [hx]
    exact v.2
  · intro hy
    obtain ⟨x, rfl⟩ := (Surjective.surj : Function.Surjective D₁.closedImm) y
    have hxU : x ∈ U := (D₁.mem_liftOpens_closedImm_iff U x).mp hy
    have hcxV : c x ∈ V := by rwa [← hV] at hxU
    refine ⟨⟨c x, hcxV⟩, ?_⟩
    change g (c x) = D₁.closedImm x
    rw [← Scheme.Hom.comp_apply, hc]

/-- An isomorphism `e : D₁.Iso D₂` restricts to `(D₁.restrict U).Iso (D₂.restrict U)` on every
Zariski open `U : X₀.Opens`. -/
noncomputable def restrictIso {D₁ D₂ : DeformationOver X₀ p₀ A} (e : Iso D₁ D₂) (U : X₀.Opens) :
    Iso (D₁.restrict U) (D₂.restrict U) := by
  have hrange : Set.range ((D₁.liftOpens U).ι ≫ e.iso.hom) = Set.range (D₂.liftOpens U).ι :=
    range_comp_liftOpens_eq D₂ U e.iso.hom D₁.closedImm e.closedImm_comp
      (D₁.liftOpens U) (D₁.preimage_liftOpens U)
  let isoU : (D₁.liftOpens U : Scheme.{u}) ≅ (D₂.liftOpens U : Scheme.{u}) :=
    IsOpenImmersion.isoOfRangeEq ((D₁.liftOpens U).ι ≫ e.iso.hom) (D₂.liftOpens U).ι hrange
  have hfac : isoU.hom ≫ (D₂.liftOpens U).ι = (D₁.liftOpens U).ι ≫ e.iso.hom :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  exact
    { iso := isoU
      proj_comp := by
        change isoU.hom ≫ (D₂.liftOpens U).ι ≫ D₂.proj = (D₁.liftOpens U).ι ≫ D₁.proj
        rw [← Category.assoc, hfac, Category.assoc, e.proj_comp]
      closedImm_comp := by
        change D₁.restrictClosedImm U ≫ isoU.hom = D₂.restrictClosedImm U
        rw [← cancel_mono (D₂.liftOpens U).ι, Category.assoc, hfac, ← Category.assoc,
          D₁.restrictClosedImm_comp_ι, Category.assoc, e.closedImm_comp,
          D₂.restrictClosedImm_comp_ι] }

private theorem liftOpens_eq_preimage_of_comp {D' : DeformationOver X₀ p₀ B} (U : X₀.Opens)
    {Y : Scheme.{u}} (V : Y.Opens) (fst : D'.scheme ⟶ Y) (c : X₀ ⟶ Y)
    (hc : D'.closedImm ≫ fst = c) (hpre : c ⁻¹ᵁ V = U) :
    D'.liftOpens U = fst ⁻¹ᵁ V := by
  have hpre' : D'.closedImm ⁻¹ᵁ (fst ⁻¹ᵁ V) = U := by
    ext x
    change (D'.closedImm ≫ fst) x ∈ V ↔ x ∈ U
    rw [hc, ← hpre]
    rfl
  exact (congrArg D'.liftOpens hpre'.symm).trans (D'.liftOpens_preimage _)

private noncomputable def liftOpensProj {D' : DeformationOver X₀ p₀ B} (U : X₀.Opens)
    {Y : Scheme.{u}} (V : Y.Opens) (fst : D'.scheme ⟶ Y) (c : X₀ ⟶ Y)
    (hc : D'.closedImm ≫ fst = c) (hpre : c ⁻¹ᵁ V = U) :
    (D'.liftOpens U : Scheme.{u}) ⟶ (V : Scheme.{u}) :=
  IsOpenImmersion.lift V.ι ((D'.liftOpens U).ι ≫ fst) <| by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨v, rfl⟩
    let y : D'.scheme := v.1
    have hy : y ∈ D'.liftOpens U := v.2
    rwa [liftOpens_eq_preimage_of_comp U V fst c hc hpre] at hy

private theorem liftOpensProj_comp_ι {D' : DeformationOver X₀ p₀ B} (U : X₀.Opens)
    {Y : Scheme.{u}} (V : Y.Opens) (fst : D'.scheme ⟶ Y) (c : X₀ ⟶ Y)
    (hc : D'.closedImm ≫ fst = c) (hpre : c ⁻¹ᵁ V = U) :
    liftOpensProj U V fst c hc hpre ≫ V.ι = (D'.liftOpens U).ι ≫ fst :=
  IsOpenImmersion.lift_fac _ _ _

private theorem isPullback_liftOpensProj {D' : DeformationOver X₀ p₀ B} (U : X₀.Opens)
    {Y Z : Scheme.{u}} (V : Y.Opens) {f : Y ⟶ Z} {g : Spec (.of B.obj.left) ⟶ Z}
    {fst : D'.scheme ⟶ Y} (hpb : IsPullback fst D'.proj f g) (c : X₀ ⟶ Y)
    (hc : D'.closedImm ≫ fst = c) (hpre : c ⁻¹ᵁ V = U) :
    IsPullback (liftOpensProj U V fst c hc hpre) ((D'.liftOpens U).ι ≫ D'.proj) (V.ι ≫ f) g :=
  let hpb_top : IsPullback (liftOpensProj U V fst c hc hpre) (D'.liftOpens U).ι V.ι fst :=
    IsOpenImmersion.isPullback _ (D'.liftOpens U).ι V.ι fst
      (liftOpensProj_comp_ι U V fst c hc hpre).symm
      (by
        rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
          liftOpens_eq_preimage_of_comp U V fst c hc hpre])
  hpb_top.paste_vert hpb

private theorem restrictClosedImm_comp_liftOpensProj {D' : DeformationOver X₀ p₀ B} (U : X₀.Opens)
    {Y : Scheme.{u}} (V : Y.Opens) (fst : D'.scheme ⟶ Y) (c : X₀ ⟶ Y)
    (hc : D'.closedImm ≫ fst = c) (hpre : c ⁻¹ᵁ V = U)
    (c₀ : (U : Scheme.{u}) ⟶ (V : Scheme.{u})) (hc₀ : c₀ ≫ V.ι = U.ι ≫ c) :
    D'.restrictClosedImm U ≫ liftOpensProj U V fst c hc hpre = c₀ := by
  refine (cancel_mono V.ι).mp ?_
  calc (D'.restrictClosedImm U ≫ liftOpensProj U V fst c hc hpre) ≫ V.ι
    _ = D'.restrictClosedImm U ≫ (D'.liftOpens U).ι ≫ fst := by
        rw [Category.assoc, liftOpensProj_comp_ι]
    _ = (U.ι ≫ D'.closedImm) ≫ fst := by
        rw [← Category.assoc, D'.restrictClosedImm_comp_ι]
    _ = U.ι ≫ c := by rw [Category.assoc, hc]
    _ = c₀ ≫ V.ι := hc₀.symm

/-- Restriction of `trivial X₀ p₀ A` to `U : X₀.Opens` is canonically isomorphic to
`trivial U (U.ι ≫ p₀) A`. -/
noncomputable def restrictTrivialIso (U : X₀.Opens) :
    Iso ((trivial X₀ p₀ A).restrict U) (trivial (U : Scheme.{u}) (U.ι ≫ p₀) A) := by
  let T := trivial X₀ p₀ A
  let fstT : T.scheme ⟶ X₀ := pullback.fst p₀ A.specStruct
  have hpbT : IsPullback fstT T.proj p₀ A.specStruct := IsPullback.of_hasPullback p₀ A.specStruct
  have hfstT : T.closedImm ≫ fstT = 𝟙 X₀ := trivial_closedImm_fst
  have hpaste := isPullback_liftOpensProj U U hpbT (𝟙 X₀) hfstT rfl
  have hm_id : T.restrictClosedImm U ≫ liftOpensProj U U fstT (𝟙 X₀) hfstT rfl =
      𝟙 (U : Scheme.{u}) :=
    restrictClosedImm_comp_liftOpensProj U U fstT (𝟙 X₀) hfstT rfl
      (𝟙 (U : Scheme.{u})) (by rw [Category.id_comp, Category.comp_id])
  let sqU := IsPullback.of_hasPullback (U.ι ≫ p₀) A.specStruct
  refine
    { iso := hpaste.isoPullback
      proj_comp := hpaste.isoPullback_hom_snd
      closedImm_comp := ?_ }
  change T.restrictClosedImm U ≫ hpaste.isoPullback.hom =
    (trivial (U : Scheme.{u}) (U.ι ≫ p₀) A).closedImm
  refine sqU.hom_ext
    (Eq.trans ?_ trivial_closedImm_fst.symm)
    (Eq.trans ?_ trivial_closedImm_snd.symm)
  · rw [Category.assoc, hpaste.isoPullback_hom_fst, hm_id]
  · calc (T.restrictClosedImm U ≫ hpaste.isoPullback.hom) ≫
          pullback.snd (U.ι ≫ p₀) A.specStruct
      _ = T.restrictClosedImm U ≫ ((T.liftOpens U).ι ≫ T.proj) := by
          rw [Category.assoc, hpaste.isoPullback_hom_snd]
      _ = (U.ι ≫ T.closedImm) ≫ T.proj := by
          rw [← Category.assoc, T.restrictClosedImm_comp_ι]
      _ = (U.ι ≫ p₀) ≫ A.specAug := by rw [Category.assoc, T.w, Category.assoc]

/-- Open restriction commutes up to canonical isomorphism with base change along `f : A ⟶ B`. -/
noncomputable def restrictBaseChangeIso (D : DeformationOver X₀ p₀ A) (f : A ⟶ B)
    (U : X₀.Opens) :
    Iso ((D.baseChange f).restrict U) ((D.restrict U).baseChange f) := by
  let D' := D.baseChange f
  let fstD : D'.scheme ⟶ D.scheme := pullback.fst D.proj (ArtinLocalAlg.specMap f)
  have hpbD : IsPullback fstD D'.proj D.proj (ArtinLocalAlg.specMap f) :=
    IsPullback.of_hasPullback D.proj (ArtinLocalAlg.specMap f)
  have hfstD : D'.closedImm ≫ fstD = D.closedImm := D.baseChange_closedImm_fst f
  have hpaste := isPullback_liftOpensProj U (D.liftOpens U) hpbD
    D.closedImm hfstD (D.preimage_liftOpens U)
  have hm_eq : D'.restrictClosedImm U ≫
      liftOpensProj U (D.liftOpens U) fstD D.closedImm hfstD (D.preimage_liftOpens U) =
      D.restrictClosedImm U :=
    restrictClosedImm_comp_liftOpensProj U (D.liftOpens U) fstD D.closedImm
      hfstD (D.preimage_liftOpens U)
      (D.restrictClosedImm U) (D.restrictClosedImm_comp_ι U)
  let sqBC := IsPullback.of_hasPullback ((D.liftOpens U).ι ≫ D.proj) (ArtinLocalAlg.specMap f)
  refine
    { iso := hpaste.isoPullback
      proj_comp := hpaste.isoPullback_hom_snd
      closedImm_comp := ?_ }
  change D'.restrictClosedImm U ≫ hpaste.isoPullback.hom =
    ((D.restrict U).baseChange f).closedImm
  refine sqBC.hom_ext
    (Eq.trans ?_ ((D.restrict U).baseChange_closedImm_fst f).symm)
    (Eq.trans ?_ ((D.restrict U).baseChange_closedImm_snd f).symm)
  · rw [Category.assoc, hpaste.isoPullback_hom_fst, hm_eq]
    rfl
  · calc (D'.restrictClosedImm U ≫ hpaste.isoPullback.hom) ≫
          pullback.snd ((D.liftOpens U).ι ≫ D.proj) (ArtinLocalAlg.specMap f)
      _ = D'.restrictClosedImm U ≫ ((D'.liftOpens U).ι ≫ D'.proj) := by
          rw [Category.assoc, hpaste.isoPullback_hom_snd]
      _ = (U.ι ≫ D'.closedImm) ≫ D'.proj := by
          rw [← Category.assoc, D'.restrictClosedImm_comp_ι]
      _ = (U.ι ≫ p₀) ≫ B.specAug := by rw [Category.assoc, D'.w, Category.assoc]

end DeformationOver

end BaseChangeAndRestriction

section LocallyTrivialAndFunctors

variable {k : Type u} [Field k] (X₀ : Scheme.{u}) (p₀ : X₀ ⟶ Spec (.of k))

namespace DeformationOver

variable {X₀ p₀} {A B : ArtinLocalAlg k k}

/-- A deformation `D` of `(X₀, p₀)` over `A` is *trivial* if it is isomorphic to
`trivial X₀ p₀ A`. -/
@[expose]
def IsTrivial (D : DeformationOver X₀ p₀ A) : Prop :=
  Nonempty (Iso D (trivial X₀ p₀ A))

/-- `trivial X₀ p₀ A` is trivial. -/
theorem isTrivial_trivial : (trivial X₀ p₀ A).IsTrivial :=
  ⟨Iso.refl _⟩

/-- Deformation isomorphisms preserve `IsTrivial`. -/
theorem Iso.isTrivial_iff {D₁ D₂ : DeformationOver X₀ p₀ A} (e : Iso D₁ D₂) :
    D₁.IsTrivial ↔ D₂.IsTrivial :=
  ⟨fun ⟨e₁⟩ ↦ ⟨e.symm.trans e₁⟩, fun ⟨e₂⟩ ↦ ⟨e.trans e₂⟩⟩

/-- Base change preserves `IsTrivial`. -/
theorem IsTrivial.baseChange {D : DeformationOver X₀ p₀ A} (hD : D.IsTrivial) (f : A ⟶ B) :
    (D.baseChange f).IsTrivial := by
  obtain ⟨e⟩ := hD
  exact ⟨(e.baseChange f).trans (baseChangeTrivialIso f)⟩

/-- A deformation `D` of `(X₀, p₀)` over `A` is *Zariski-locally trivial* if every point `x : X₀`
admits a Zariski open neighborhood `U : X₀.Opens` on which `D.restrict U` is trivial. -/
@[expose]
def IsLocallyTrivial (D : DeformationOver X₀ p₀ A) : Prop :=
  ∀ x : X₀, ∃ U : X₀.Opens, x ∈ U ∧ (D.restrict U).IsTrivial

/-- Equivalence between pointwise open-neighborhood triviality and existence of an open cover
`⨆ i, U i = ⊤` on which `D` restricts to trivial deformations. -/
@[grind =]
theorem isLocallyTrivial_iff_exists_iSup_eq_top (D : DeformationOver X₀ p₀ A) :
    D.IsLocallyTrivial ↔
      ∃ (ι : Type u) (U : ι → X₀.Opens), (⨆ i, U i) = ⊤ ∧ ∀ i, (D.restrict (U i)).IsTrivial := by
  refine ⟨fun h ↦ ?_, fun ⟨ι, U, hcov, htriv⟩ x ↦ ?_⟩
  · choose U hxU htriv using h
    refine ⟨X₀, U, ?_, htriv⟩
    rw [eq_top_iff]
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxU x⟩
  · have hx_top : x ∈ (⊤ : X₀.Opens) := Set.mem_univ x
    rw [← hcov, Opens.mem_iSup] at hx_top
    obtain ⟨i, hxi⟩ := hx_top
    exact ⟨U i, hxi, htriv i⟩

/-- Every globally trivial deformation is Zariski-locally trivial. -/
theorem IsTrivial.isLocallyTrivial {D : DeformationOver X₀ p₀ A} (hD : D.IsTrivial) :
    D.IsLocallyTrivial := by
  obtain ⟨e⟩ := hD
  intro x
  refine ⟨⊤, Set.mem_univ x, ⟨(restrictIso e ⊤).trans (restrictTrivialIso ⊤)⟩⟩

/-- `trivial X₀ p₀ A` is Zariski-locally trivial. -/
theorem isLocallyTrivial_trivial : (trivial X₀ p₀ A).IsLocallyTrivial :=
  isTrivial_trivial.isLocallyTrivial

/-- Deformation isomorphisms preserve `IsLocallyTrivial`. -/
theorem Iso.isLocallyTrivial_iff {D₁ D₂ : DeformationOver X₀ p₀ A} (e : Iso D₁ D₂) :
    D₁.IsLocallyTrivial ↔ D₂.IsLocallyTrivial := by
  refine ⟨fun h₁ x ↦ ?_, fun h₂ x ↦ ?_⟩
  · obtain ⟨U, hxU, htriv⟩ := h₁ x
    exact ⟨U, hxU, ((restrictIso e U).isTrivial_iff).mp htriv⟩
  · obtain ⟨U, hxU, htriv⟩ := h₂ x
    exact ⟨U, hxU, ((restrictIso e U).isTrivial_iff).mpr htriv⟩

/-- Base change along `f : A ⟶ B` preserves `IsLocallyTrivial`. -/
theorem IsLocallyTrivial.baseChange {D : DeformationOver X₀ p₀ A} (hD : D.IsLocallyTrivial)
    (f : A ⟶ B) :
    (D.baseChange f).IsLocallyTrivial := by
  intro x
  obtain ⟨U, hxU, htriv⟩ := hD x
  refine ⟨U, hxU, ?_⟩
  exact ((restrictBaseChangeIso D f U).isTrivial_iff).mpr (htriv.baseChange f)

end DeformationOver

/-- Isomorphism equivalence relation on `DeformationOver X₀ p₀ A`. -/
@[expose]
def deformationSetoid (A : ArtinLocalAlg k k) : Setoid (DeformationOver X₀ p₀ A) where
  r D₁ D₂ := Nonempty (DeformationOver.Iso D₁ D₂)
  iseqv :=
    { refl := fun D ↦ ⟨DeformationOver.Iso.refl D⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Covariant functor `Def_{X₀} : ArtinLocalAlg k k ⥤ Type (u + 1)` of isomorphism classes of
infinitesimal deformations of `(X₀, p₀)`. -/
noncomputable def deformationFunctor : ArtinLocalAlg k k ⥤ Type (u + 1) where
  obj A := Quotient (deformationSetoid X₀ p₀ A)
  map {A B} f := TypeCat.ofHom
    (@Quotient.map _ _ (deformationSetoid X₀ p₀ A) (deformationSetoid X₀ p₀ B)
      (fun D ↦ D.baseChange f) fun _ _ ⟨e⟩ ↦ ⟨e.baseChange f⟩)
  map_id A := by
    ext q
    refine Quotient.inductionOn q fun D ↦ ?_
    exact @Quotient.sound _ (deformationSetoid X₀ p₀ A) _ _ ⟨D.baseChangeIdIso⟩
  map_comp {A B C} f g := by
    ext q
    refine Quotient.inductionOn q fun D ↦ ?_
    exact @Quotient.sound _ (deformationSetoid X₀ p₀ C) _ _ ⟨D.baseChangeCompIso f g⟩

/-- Isomorphism equivalence relation on Zariski-locally trivial deformations of `(X₀, p₀)`. -/
@[expose]
def locallyTrivialSetoid (A : ArtinLocalAlg k k) :
    Setoid { D : DeformationOver X₀ p₀ A // D.IsLocallyTrivial } where
  r D₁ D₂ := Nonempty (DeformationOver.Iso D₁.1 D₂.1)
  iseqv :=
    { refl := fun D ↦ ⟨DeformationOver.Iso.refl D.1⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Covariant functor `Def'_{X₀} : ArtinLocalAlg k k ⥤ Type (u + 1)` of isomorphism classes of
Zariski-locally trivial infinitesimal deformations of `(X₀, p₀)`. -/
noncomputable def locallyTrivialDeformationFunctor : ArtinLocalAlg k k ⥤ Type (u + 1) where
  obj A := Quotient (locallyTrivialSetoid X₀ p₀ A)
  map {A B} f := TypeCat.ofHom
    (@Quotient.map _ _ (locallyTrivialSetoid X₀ p₀ A) (locallyTrivialSetoid X₀ p₀ B)
      (fun D ↦ ⟨D.1.baseChange f, D.2.baseChange f⟩)
      fun _ _ ⟨e⟩ ↦ ⟨e.baseChange f⟩)
  map_id A := by
    ext q
    refine Quotient.inductionOn q fun D ↦ ?_
    exact @Quotient.sound _ (locallyTrivialSetoid X₀ p₀ A) _ _ ⟨D.1.baseChangeIdIso⟩
  map_comp {A B C} f g := by
    ext q
    refine Quotient.inductionOn q fun D ↦ ?_
    exact @Quotient.sound _ (locallyTrivialSetoid X₀ p₀ C) _ _ ⟨D.1.baseChangeCompIso f g⟩

/-- Faithful natural transformation `Def'_{X₀} ⟶ Def_{X₀}` forgetting local triviality. -/
noncomputable def locallyTrivialToDeformationNatTrans :
    locallyTrivialDeformationFunctor X₀ p₀ ⟶ deformationFunctor X₀ p₀ where
  app A := TypeCat.ofHom
    (@Quotient.map _ _ (locallyTrivialSetoid X₀ p₀ A) (deformationSetoid X₀ p₀ A)
      Subtype.val fun _ _ h ↦ h)
  naturality _ _ _ := by
    ext q
    refine Quotient.inductionOn q fun _ ↦ rfl

/-- Componentwise injectivity of `locallyTrivialToDeformationNatTrans`. -/
theorem locallyTrivialToDeformationNatTrans_injective (A : ArtinLocalAlg k k) :
    Function.Injective ((locallyTrivialToDeformationNatTrans X₀ p₀).app A) := by
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun D₁ D₂ hq ↦ ?_) h
  have hex : @Quotient.mk _ (deformationSetoid X₀ p₀ A) D₁.1 =
      @Quotient.mk _ (deformationSetoid X₀ p₀ A) D₂.1 := hq
  exact @Quotient.sound _ (locallyTrivialSetoid X₀ p₀ A) _ _
    (@Quotient.exact _ (deformationSetoid X₀ p₀ A) _ _ hex)

/-- `deformationFunctor X₀ p₀` satisfies Schlessinger's connectedness condition `(H0)`. -/
instance instHasSchlessingerH0DeformationFunctor :
    HasSchlessingerH0 (deformationFunctor X₀ p₀) where
  nonempty_unique_residue :=
    ⟨{ default := Quotient.mk _ (DeformationOver.trivial X₀ p₀ (ArtinLocalAlg.residue k k))
       uniq := fun q ↦
         Quotient.inductionOn q fun D ↦
           @Quotient.sound _ (deformationSetoid X₀ p₀ _) _ _ ⟨D.residueIsoTrivial⟩ }⟩

/-- `locallyTrivialDeformationFunctor X₀ p₀` satisfies Schlessinger's connectedness condition
`(H0)`. -/
instance instHasSchlessingerH0LocallyTrivialDeformationFunctor :
    HasSchlessingerH0 (locallyTrivialDeformationFunctor X₀ p₀) where
  nonempty_unique_residue :=
    ⟨{ default := Quotient.mk _
         ⟨DeformationOver.trivial X₀ p₀ (ArtinLocalAlg.residue k k),
          DeformationOver.isLocallyTrivial_trivial⟩
       uniq := fun q ↦
         Quotient.inductionOn q fun D ↦
           @Quotient.sound _ (locallyTrivialSetoid X₀ p₀ _) _ _ ⟨D.1.residueIsoTrivial⟩ }⟩

section NonVacuity

open scoped Polynomial

example (k : Type u) [Field k] :
    let X₀ : Scheme.{u} := Spec (.of k[X])
    let p₀ : X₀ ⟶ Spec (.of k) := affineLineProj k
    let A := ArtinLocalAlg.dualNumbers k k
    let D := DeformationOver.trivial X₀ p₀ A
    IsThickening D.closedImm ∧ D.IsTrivial ∧ D.IsLocallyTrivial := by
  intro X₀ p₀ A D
  exact ⟨inferInstance, DeformationOver.isTrivial_trivial, DeformationOver.isLocallyTrivial_trivial⟩

end NonVacuity

end LocallyTrivialAndFunctors

end AlgebraicGeometry.Scheme
