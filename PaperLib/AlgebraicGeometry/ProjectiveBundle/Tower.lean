module

public import PaperLib.AlgebraicGeometry.ProjectiveBundle.RuledScheme

import TauCeti.AlgebraicGeometry.Morphisms.Proper

/-!
# Iterated $\mathbb{P}^1$-Bundles and Towers of Projective Lines

This module develops Zariski-locally trivial $\mathbb{P}^1$-bundles and finite-height iterated
$\mathbb{P}^1$-bundles (Bott towers / towers of $\mathbb{P}^1$'s) over an arbitrary base scheme
$S$, built directly on `AlgebraicGeometry.Scheme`, `TauCeti.AlgebraicGeometry.projectiveLine`, and
`AlgebraicGeometry.hirzebruchZero`.

## Main declarations

* `AlgebraicGeometry.Scheme.IsProjectiveLineBundle`: a scheme morphism `f : X ⟶ Y` is a
  Zariski-locally trivial $\mathbb{P}^1$-bundle if every point of `Y` admits an open neighborhood
  `U` over which `f ∣_ U` is isomorphic to the base change of
  $\mathbb{P}^1_{\mathbb{Z}} \to \mathrm{Spec}\,\mathbb{Z}$ along `U ⟶ Spec (ULift ℤ)`.
* `AlgebraicGeometry.Scheme.isProjectiveLineBundle_iff_exists_isPullback`,
  `AlgebraicGeometry.Scheme.isProjectiveLineBundle_of_isPullback`,
  `AlgebraicGeometry.Scheme.isProjectiveLineBundle_pullback`,
  `AlgebraicGeometry.Scheme.isProjectiveLineBundle_of_iso`: pullback characterization, arbitrary
  base-change permanence, and isomorphism invariance of $\mathbb{P}^1$-bundles.
* `AlgebraicGeometry.Scheme.IsProjectiveLineBundle.isProper`,
  `AlgebraicGeometry.Scheme.IsProjectiveLineBundle.isSeparated`: every Zariski-locally trivial
  $\mathbb{P}^1$-bundle is proper and separated.
* `AlgebraicGeometry.Scheme.isProjectiveLineBundle_projectiveLineToSpec`,
  `AlgebraicGeometry.Scheme.isProjectiveLineBundle_hirzebruchZeroFst`,
  `AlgebraicGeometry.Scheme.isProjectiveLineBundle_hirzebruchZeroSnd`: the structure morphism
  $\mathbb{P}^1_R \to \mathrm{Spec}\,R$ and the ruling projections of $\mathbb{F}_{0, R}$ are
  $\mathbb{P}^1$-bundles for every commutative ring `R`.
* `AlgebraicGeometry.Scheme.IsProjectiveLineTowerOver`,
  `AlgebraicGeometry.Scheme.IsTowerOfProjectiveLines`: inductive height-$d$ iterated
  $\mathbb{P}^1$-bundles over a base scheme `S`, with zero/successor characterizations, isomorphism
  invariance, arbitrary base change, tower composition, and properness/separatedness.
* `AlgebraicGeometry.Scheme.isProjectiveLineTowerOver_spec`,
  `AlgebraicGeometry.Scheme.isProjectiveLineTowerOver_projectiveLine`,
  `AlgebraicGeometry.Scheme.isProjectiveLineTowerOver_hirzebruchZero`,
  `AlgebraicGeometry.Scheme.not_isProjectiveLineBundle_affineLine_rat`,
  `AlgebraicGeometry.Scheme.not_isTowerOfProjectiveLines_affineLine_rat`: concrete witnesses for
  heights `0`, `1`, and `2` over any commutative ring `R`, together with nontrivial separation on
  $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$ over $\mathrm{Spec}\,\mathbb{Q}$.
-/

public section

open CategoryTheory Limits MorphismProperty
open TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

namespace AlgebraicGeometry

namespace Scheme

/-! ### Zariski-locally trivial $\mathbb{P}^1$-bundles -/

section ProjectiveLineBundle

/-- A morphism of schemes `f : X ⟶ Y` is a *Zariski-locally trivial $\mathbb{P}^1$-bundle* if
every point `y : Y` admits an open neighborhood `U ⊆ Y` over which `f ∣_ U : f ⁻¹ᵁ U ⟶ U` is
isomorphic over `U` to the base change of $\mathbb{P}^1_{\mathbb{Z}} \to \mathrm{Spec}\,\mathbb{Z}$
along the unique morphism `U ⟶ Spec (ULift ℤ)`. -/
def IsProjectiveLineBundle {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    ∃ e : (f ⁻¹ᵁ U : Scheme.{u}) ≅
      pullback (specULiftZIsTerminal.from (U : Scheme.{u}))
        (projectiveLine (ULift.{u} ℤ) ↘ Spec (.of (ULift.{u} ℤ))),
      e.hom ≫ pullback.fst _ _ = f ∣_ U

/-- Definitional expansion of `Scheme.IsProjectiveLineBundle`. -/
theorem isProjectiveLineBundle_def {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsProjectiveLineBundle f ↔
      ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
        ∃ e : (f ⁻¹ᵁ U : Scheme.{u}) ≅
          pullback (specULiftZIsTerminal.from (U : Scheme.{u}))
            (projectiveLine (ULift.{u} ℤ) ↘ Spec (.of (ULift.{u} ℤ))),
          e.hom ≫ pullback.fst _ _ = f ∣_ U :=
  Iff.rfl

/-- Pullback-square characterization of `Scheme.IsProjectiveLineBundle`: `f : X ⟶ Y` is a
Zariski-locally trivial $\mathbb{P}^1$-bundle if and only if every point of `Y` has an open
neighborhood `U` over which `f ∣_ U` sits in a Cartesian square with
$\mathbb{P}^1_{\mathbb{Z}} \to \mathrm{Spec}\,\mathbb{Z}$. -/
theorem isProjectiveLineBundle_iff_exists_isPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsProjectiveLineBundle f ↔
      ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
        ∃ g : (f ⁻¹ᵁ U : Scheme.{u}) ⟶ projectiveLine (ULift.{u} ℤ),
          IsPullback (f ∣_ U) g (specULiftZIsTerminal.from (U : Scheme.{u}))
            (projectiveLine (ULift.{u} ℤ) ↘ Spec (.of (ULift.{u} ℤ))) := by
  refine forall_congr' fun y ↦ exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.hom ≫ pullback.snd _ _, ?_⟩
    exact (IsPullback.of_hasPullback (specULiftZIsTerminal.from (U : Scheme.{u}))
      (projectiveLine (ULift.{u} ℤ) ↘ Spec (.of (ULift.{u} ℤ)))).of_iso e.symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Iso.eq_inv_comp, he])
        (by simp) (by simp) (by simp)
  · rintro ⟨g, hpb⟩
    exact ⟨hpb.isoPullback, hpb.isoPullback_hom_fst⟩

/-- Auxiliary pullback square for restricting a Cartesian square along an open subscheme of the
bottom-right target. -/
private theorem isPullback_morphismRestrict_of_isPullback {P X Y' Y : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y'} {f : X ⟶ Y} {h : Y' ⟶ Y}
    (H : IsPullback fst snd f h) (U : Y.Opens) :
    IsPullback ((P.isoOfEq (show snd ⁻¹ᵁ (h ⁻¹ᵁ U) = fst ⁻¹ᵁ (f ⁻¹ᵁ U) by
        rw [← Scheme.Hom.comp_preimage, ← H.w, Scheme.Hom.comp_preimage])).hom ≫
        (fst ∣_ (f ⁻¹ᵁ U)))
      (snd ∣_ (h ⁻¹ᵁ U)) (f ∣_ U) (h ∣_ U) := by
  have heq : snd ⁻¹ᵁ (h ⁻¹ᵁ U) = fst ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← H.w, Scheme.Hom.comp_preimage]
  refine IsPullback.of_bot ?_ ?_ (isPullback_morphismRestrict h U)
  · have houter := (isPullback_morphismRestrict fst (f ⁻¹ᵁ U)).paste_vert H
    refine houter.of_iso (P.isoOfEq heq).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp
    · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, morphismRestrict_ι,
        Scheme.isoOfEq_inv_ι_assoc]
    · simp [morphismRestrict_ι]
    · simp
  · rw [← cancel_mono U.ι]
    simp only [Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
      Scheme.isoOfEq_hom_ι_assoc, H.w]

/-- Base change along any Cartesian square preserves `Scheme.IsProjectiveLineBundle`. -/
theorem isProjectiveLineBundle_of_isPullback {P X Y' Y : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y'} {f : X ⟶ Y} {h : Y' ⟶ Y}
    (H : IsPullback fst snd f h) (hf : IsProjectiveLineBundle f) :
    IsProjectiveLineBundle snd := by
  rw [isProjectiveLineBundle_iff_exists_isPullback] at hf ⊢
  intro y'
  obtain ⟨U, hyU, g, hpb⟩ := hf (h y')
  refine ⟨h ⁻¹ᵁ U, hyU, ?_⟩
  let r : (snd ⁻¹ᵁ (h ⁻¹ᵁ U) : Scheme.{u}) ⟶ (f ⁻¹ᵁ U : Scheme.{u}) :=
    (P.isoOfEq (show snd ⁻¹ᵁ (h ⁻¹ᵁ U) = fst ⁻¹ᵁ (f ⁻¹ᵁ U) by
      rw [← Scheme.Hom.comp_preimage, ← H.w, Scheme.Hom.comp_preimage])).hom ≫ (fst ∣_ (f ⁻¹ᵁ U))
  have h1 : IsPullback r (snd ∣_ (h ⁻¹ᵁ U)) (f ∣_ U) (h ∣_ U) :=
    isPullback_morphismRestrict_of_isPullback H U
  have h2 := (h1.paste_horiz hpb.flip).flip
  have hterm : (h ∣_ U) ≫ specULiftZIsTerminal.from (U : Scheme.{u}) =
      specULiftZIsTerminal.from (h ⁻¹ᵁ U : Scheme.{u}) :=
    specULiftZIsTerminal.hom_ext _ _
  exact ⟨r ≫ g, hterm ▸ h2⟩

/-- The base change `pullback.snd f h : pullback f h ⟶ Y'` of a $\mathbb{P}^1$-bundle
`f : X ⟶ Y` along an arbitrary morphism `h : Y' ⟶ Y` is a $\mathbb{P}^1$-bundle. -/
theorem isProjectiveLineBundle_pullback {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y' ⟶ Y)
    (hf : IsProjectiveLineBundle f) :
    IsProjectiveLineBundle (pullback.snd f h) :=
  isProjectiveLineBundle_of_isPullback (IsPullback.of_hasPullback f h) hf

/-- The first projection `pullback.fst h f : pullback h f ⟶ Y'` of a base change of a
$\mathbb{P}^1$-bundle `f : X ⟶ Y` along `h : Y' ⟶ Y` is a $\mathbb{P}^1$-bundle. -/
theorem isProjectiveLineBundle_pullback_fst {X Y Y' : Scheme.{u}} (h : Y' ⟶ Y) (f : X ⟶ Y)
    (hf : IsProjectiveLineBundle f) :
    IsProjectiveLineBundle (pullback.fst h f) :=
  isProjectiveLineBundle_of_isPullback (IsPullback.of_hasPullback h f).flip hf

/-- `Scheme.IsProjectiveLineBundle` is invariant under scheme isomorphisms on source and target. -/
theorem isProjectiveLineBundle_of_iso {X' X Y' Y : Scheme.{u}} {f' : X' ⟶ Y'} {f : X ⟶ Y}
    (eX : X' ≅ X) (eY : Y' ≅ Y) (hcomm : f' ≫ eY.hom = eX.hom ≫ f)
    (hf : IsProjectiveLineBundle f) :
    IsProjectiveLineBundle f' :=
  isProjectiveLineBundle_of_isPullback
    (IsPullback.of_horiz_isIso (fst := eX.hom) (snd := f') (f := f) (g := eY.hom) ⟨hcomm.symm⟩) hf

/-- `Scheme.IsProjectiveLineBundle` transfers across source isomorphisms over the same base. -/
theorem IsProjectiveLineBundle.of_iso {X' X Y : Scheme.{u}} {f' : X' ⟶ Y} {f : X ⟶ Y}
    (e : X' ≅ X) (hcomm : e.hom ≫ f = f') (hf : IsProjectiveLineBundle f) :
    IsProjectiveLineBundle f' :=
  isProjectiveLineBundle_of_iso e (Iso.refl Y) (by simpa using hcomm.symm) hf

/-- Every Zariski-locally trivial $\mathbb{P}^1$-bundle is a proper morphism of schemes. -/
theorem IsProjectiveLineBundle.isProper {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsProjectiveLineBundle f) : IsProper f := by
  classical
  choose U hyU e he using hf
  have hcov : ⨆ y : Y, U y = ⊤ :=
    eq_top_iff.mpr fun y _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hyU y⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsProper) U hcov).mpr fun y ↦ ?_
  have : IsProper (pullback.fst (specULiftZIsTerminal.from (U y : Scheme.{u}))
      (projectiveLine (ULift.{u} ℤ) ↘ Spec (.of (ULift.{u} ℤ)))) := inferInstance
  rw [← he y]
  exact inferInstance

/-- Every Zariski-locally trivial $\mathbb{P}^1$-bundle is a separated morphism of schemes. -/
theorem IsProjectiveLineBundle.isSeparated {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsProjectiveLineBundle f) : IsSeparated f :=
  have := hf.isProper
  inferInstance

/-- For every commutative ring `R`, the projective line structure morphism
$\mathbb{P}^1_R \to \mathrm{Spec}\,R$ is a Zariski-locally trivial $\mathbb{P}^1$-bundle. -/
theorem isProjectiveLineBundle_projectiveLineToSpec (R : Type u) [CommRing R] :
    IsProjectiveLineBundle (projectiveLine R ↘ Spec (.of R)) := by
  let _ : Algebra (ULift.{u} ℤ) R :=
    RingHom.toAlgebra ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
  have hpb := (projectiveLine.isPullback_baseChangeProjection (ULift.{u} ℤ) R).flip
  have hterm : Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)) =
      specULiftZIsTerminal.from (Spec (.of R)) :=
    specULiftZIsTerminal.hom_ext _ _
  rw [hterm] at hpb
  rw [isProjectiveLineBundle_iff_exists_isPullback]
  intro y
  refine ⟨⊤, trivial, ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ ⊤).ι ≫
    projectiveLine.baseChangeProjection (ULift.{u} ℤ) R, ?_⟩
  have htopY : IsIso (⊤ : (Spec (.of R)).Opens).ι :=
    inferInstanceAs (IsIso (Spec (.of R)).topIso.hom)
  have htopX : IsIso ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ ⊤).ι := by
    rw [Scheme.Hom.preimage_top]
    exact inferInstanceAs (IsIso (projectiveLine R).topIso.hom)
  refine hpb.of_iso (asIso ((projectiveLine R ↘ Spec (.of R)) ⁻¹ᵁ ⊤).ι).symm
    (asIso (⊤ : (Spec (.of R)).Opens).ι).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, asIso_hom,
      morphismRestrict_ι, ← Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.id_comp]
  · simp [Iso.symm_hom, IsIso.inv_hom_id_assoc]
  · rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
    exact specULiftZIsTerminal.hom_ext _ _
  · simp

/-- For every commutative ring `R`, the first ruling projection
$\pi_1 \colon \mathbb{F}_{0, R} \to \mathbb{P}^1_R$ is a $\mathbb{P}^1$-bundle. -/
theorem isProjectiveLineBundle_hirzebruchZeroFst (R : Type u) [CommRing R] :
    IsProjectiveLineBundle (hirzebruchZeroFst R) :=
  isProjectiveLineBundle_of_isPullback (isPullback_hirzebruchZero R).flip
    (isProjectiveLineBundle_projectiveLineToSpec R)

/-- For every commutative ring `R`, the second ruling projection
$\pi_2 \colon \mathbb{F}_{0, R} \to \mathbb{P}^1_R$ is a $\mathbb{P}^1$-bundle. -/
theorem isProjectiveLineBundle_hirzebruchZeroSnd (R : Type u) [CommRing R] :
    IsProjectiveLineBundle (hirzebruchZeroSnd R) :=
  isProjectiveLineBundle_of_isPullback (isPullback_hirzebruchZero R)
    (isProjectiveLineBundle_projectiveLineToSpec R)

end ProjectiveLineBundle

/-! ### Finite-height iterated $\mathbb{P}^1$-bundles (towers of $\mathbb{P}^1$'s) -/

section ProjectiveLineTower

/-- An inductive witness that `f : X ⟶ S` exhibits `X` as an *iterated $\mathbb{P}^1$-bundle*
(tower of $\mathbb{P}^1$'s) of height `d : ℕ` over the base scheme `S`: height `0` corresponds to
an isomorphism `X ⟶ S`, and height `d + 1` factors `f = p ≫ g` through a Zariski-locally trivial
$\mathbb{P}^1$-bundle `p : X ⟶ Y` over a height-`d` tower `g : Y ⟶ S`. -/
inductive IsProjectiveLineTowerOver (S : Scheme.{u}) : ℕ → ∀ (X : Scheme.{u}), (X ⟶ S) → Prop
  | base {X : Scheme.{u}} {f : X ⟶ S} (hf : IsIso f) : IsProjectiveLineTowerOver S 0 X f
  | step {d : ℕ} {X Y : Scheme.{u}} {p : X ⟶ Y} {g : Y ⟶ S} {f : X ⟶ S}
      (hg : IsProjectiveLineTowerOver S d Y g) (hp : IsProjectiveLineBundle p)
      (hcomp : p ≫ g = f) : IsProjectiveLineTowerOver S (d + 1) X f

/-- A scheme `X` is a *tower of $\mathbb{P}^1$'s over `S`* if there exist a height `d : ℕ` and a
structure morphism `f : X ⟶ S` realizing `X` as a height-`d` iterated $\mathbb{P}^1$-bundle over
`S`. -/
def IsTowerOfProjectiveLines (S : Scheme.{u}) (X : Scheme.{u}) : Prop :=
  ∃ (d : ℕ) (f : X ⟶ S), IsProjectiveLineTowerOver S d X f

/-- Definitional expansion of `Scheme.IsTowerOfProjectiveLines`. -/
theorem isTowerOfProjectiveLines_def (S X : Scheme.{u}) :
    IsTowerOfProjectiveLines S X ↔ ∃ (d : ℕ) (f : X ⟶ S), IsProjectiveLineTowerOver S d X f :=
  Iff.rfl

/-- Unpacking characterization of `Scheme.IsTowerOfProjectiveLines`. -/
@[grind =]
theorem isTowerOfProjectiveLines_iff (S X : Scheme.{u}) :
    IsTowerOfProjectiveLines S X ↔ ∃ (d : ℕ) (f : X ⟶ S), IsProjectiveLineTowerOver S d X f :=
  Iff.rfl

/-- Height-`0` iterated $\mathbb{P}^1$-bundles over `S` are precisely isomorphisms `X ⟶ S`. -/
@[simp, grind =]
theorem isProjectiveLineTowerOver_zero_iff {S X : Scheme.{u}} {f : X ⟶ S} :
    IsProjectiveLineTowerOver S 0 X f ↔ IsIso f :=
  ⟨fun h ↦ by cases h with | base hf => exact hf, IsProjectiveLineTowerOver.base⟩

/-- Height-`d + 1` iterated $\mathbb{P}^1$-bundles over `S` factor as a $\mathbb{P}^1$-bundle over
a height-`d` iterated $\mathbb{P}^1$-bundle over `S`. -/
@[grind =]
theorem isProjectiveLineTowerOver_succ_iff {S X : Scheme.{u}} {d : ℕ} {f : X ⟶ S} :
    IsProjectiveLineTowerOver S (d + 1) X f ↔
      ∃ (Y : Scheme.{u}) (p : X ⟶ Y) (g : Y ⟶ S),
        IsProjectiveLineTowerOver S d Y g ∧ IsProjectiveLineBundle p ∧ p ≫ g = f := by
  constructor
  · intro h
    cases h with
    | step hg hp hcomp => exact ⟨_, _, _, hg, hp, hcomp⟩
  · rintro ⟨Y, p, g, hg, hp, hcomp⟩
    exact IsProjectiveLineTowerOver.step hg hp hcomp

namespace IsProjectiveLineTowerOver

/-- Transferring an iterated $\mathbb{P}^1$-bundle structure across a source isomorphism over the
same base scheme `S`. -/
theorem of_iso {S X' X : Scheme.{u}} {d : ℕ} {f' : X' ⟶ S} {f : X ⟶ S}
    (e : X' ≅ X) (hcomm : e.hom ≫ f = f') (hf : IsProjectiveLineTowerOver S d X f) :
    IsProjectiveLineTowerOver S d X' f' := by
  cases hf with
  | base hiso =>
    refine .base ?_
    rw [← hcomm]
    exact IsIso.comp_isIso
  | step hg hp hcomp =>
    refine .step hg (hp.of_iso e rfl) ?_
    rw [Category.assoc, hcomp, hcomm]

/-- Transferring an iterated $\mathbb{P}^1$-bundle structure across a base isomorphism `S ≅ S'`. -/
theorem of_iso_base {S S' X : Scheme.{u}} {d : ℕ} {f : X ⟶ S}
    (e : S ≅ S') (hf : IsProjectiveLineTowerOver S d X f) :
    IsProjectiveLineTowerOver S' d X (f ≫ e.hom) := by
  induction hf with
  | base hiso => exact .base IsIso.comp_isIso
  | step hg hp hcomp ih =>
    refine .step ih hp ?_
    rw [← Category.assoc, hcomp]

/-- Base change along any Cartesian square preserves height-`d` iterated $\mathbb{P}^1$-bundles. -/
theorem of_isPullback {S S' X X' : Scheme.{u}} {d : ℕ}
    {fst : X' ⟶ X} {snd : X' ⟶ S'} {f : X ⟶ S} {h : S' ⟶ S}
    (H : IsPullback fst snd f h) (hf : IsProjectiveLineTowerOver S d X f) :
    IsProjectiveLineTowerOver S' d X' snd := by
  induction hf generalizing X' S' with
  | base hiso =>
    exact .base H.isIso_snd_of_isIso
  | @step d X Y p g f hg hp hcomp ih =>
    let Y' := pullback g h
    let g' : Y' ⟶ S' := pullback.snd g h
    let hY : Y' ⟶ Y := pullback.fst g h
    have hpbY : IsPullback hY g' g h := IsPullback.of_hasPullback g h
    have hg' : IsProjectiveLineTowerOver S' d Y' g' := ih hpbY
    have hw : (fst ≫ p) ≫ g = snd ≫ h := by
      rw [Category.assoc, hcomp, H.w]
    let p' : X' ⟶ Y' := pullback.lift (fst ≫ p) snd hw
    have hp'_comp : p' ≫ g' = snd := pullback.lift_snd _ _ _
    have hpb_top : IsPullback fst p' p hY :=
      IsPullback.of_bot (by simpa [hcomp, hp'_comp] using H) (pullback.lift_fst _ _ _).symm hpbY
    have hp' : IsProjectiveLineBundle p' := isProjectiveLineBundle_of_isPullback hpb_top hp
    exact .step hg' hp' hp'_comp

/-- Base change of a height-`d` iterated $\mathbb{P}^1$-bundle `f : X ⟶ S` along any morphism
`h : S' ⟶ S` is a height-`d` iterated $\mathbb{P}^1$-bundle over `S'`. -/
theorem pullback {S S' X : Scheme.{u}} {d : ℕ} {f : X ⟶ S}
    (hf : IsProjectiveLineTowerOver S d X f) (h : S' ⟶ S) :
    IsProjectiveLineTowerOver S' d (Limits.pullback f h) (Limits.pullback.snd f h) :=
  hf.of_isPullback (IsPullback.of_hasPullback f h)

/-- Composing a height-`d₂` iterated $\mathbb{P}^1$-bundle `X ⟶ Y` with a height-`d₁` iterated
$\mathbb{P}^1$-bundle `Y ⟶ S` yields a height-`d₁ + d₂` iterated $\mathbb{P}^1$-bundle
`X ⟶ S`. -/
theorem trans {S Y X : Scheme.{u}} {d₁ d₂ : ℕ} {g : Y ⟶ S} {p : X ⟶ Y}
    (hg : IsProjectiveLineTowerOver S d₁ Y g) (hp : IsProjectiveLineTowerOver Y d₂ X p) :
    IsProjectiveLineTowerOver S (d₁ + d₂) X (p ≫ g) := by
  induction hp with
  | @base X' f' hiso =>
    simpa only [Nat.add_zero] using hg.of_iso (asIso f') (congrArg (· ≫ g) (asIso_hom f'))
  | step hq hr hcomp ih =>
    refine .step ih hr ?_
    rw [← Category.assoc, hcomp]

/-- Every iterated $\mathbb{P}^1$-bundle `f : X ⟶ S` of any finite height is proper. -/
theorem isProper {S X : Scheme.{u}} {d : ℕ} {f : X ⟶ S}
    (hf : IsProjectiveLineTowerOver S d X f) : IsProper f := by
  induction hf with
  | base hiso => exact inferInstance
  | step hg hp hcomp ih =>
    have := hp.isProper
    rw [← hcomp]
    exact inferInstance

/-- Every iterated $\mathbb{P}^1$-bundle `f : X ⟶ S` of any finite height is separated. -/
theorem isSeparated {S X : Scheme.{u}} {d : ℕ} {f : X ⟶ S}
    (hf : IsProjectiveLineTowerOver S d X f) : IsSeparated f :=
  have := hf.isProper
  inferInstance

end IsProjectiveLineTowerOver

namespace IsTowerOfProjectiveLines

/-- Being a tower of $\mathbb{P}^1$'s over `S` is invariant under scheme isomorphism of `X`. -/
theorem of_iso {S X' X : Scheme.{u}} (e : X' ≅ X) (hX : IsTowerOfProjectiveLines S X) :
    IsTowerOfProjectiveLines S X' := by
  obtain ⟨d, f, hf⟩ := hX
  exact ⟨d, e.hom ≫ f, hf.of_iso e rfl⟩

/-- Being a tower of $\mathbb{P}^1$'s over `S` transfers across a base isomorphism `S ≅ S'`. -/
theorem of_iso_base {S S' X : Scheme.{u}} (e : S ≅ S') (hX : IsTowerOfProjectiveLines S X) :
    IsTowerOfProjectiveLines S' X := by
  obtain ⟨d, f, hf⟩ := hX
  exact ⟨d, f ≫ e.hom, hf.of_iso_base e⟩

end IsTowerOfProjectiveLines

end ProjectiveLineTower

/-! ### Concrete witnesses for heights `0`, `1`, `2`, and separation on $\mathbb{A}^1_{\mathbb{Q}}$
-/

section Witnesses

/-- Every affine scheme `Spec R` is a height-`0` iterated $\mathbb{P}^1$-bundle over itself. -/
theorem isProjectiveLineTowerOver_spec (R : Type u) [CommRing R] :
    IsProjectiveLineTowerOver (Spec (.of R)) 0 (Spec (.of R)) (𝟙 (Spec (.of R))) :=
  .base inferInstance

/-- Every affine scheme `Spec R` is a tower of $\mathbb{P}^1$'s over itself. -/
theorem isTowerOfProjectiveLines_spec (R : Type u) [CommRing R] :
    IsTowerOfProjectiveLines (Spec (.of R)) (Spec (.of R)) :=
  ⟨0, 𝟙 _, isProjectiveLineTowerOver_spec R⟩

/-- For every commutative ring `R`, the projective line $\mathbb{P}^1_R$ is a height-`1` iterated
$\mathbb{P}^1$-bundle over `Spec R`. -/
theorem isProjectiveLineTowerOver_projectiveLine (R : Type u) [CommRing R] :
    IsProjectiveLineTowerOver (Spec (.of R)) 1 (projectiveLine R)
      (projectiveLine R ↘ Spec (.of R)) :=
  .step (isProjectiveLineTowerOver_spec R) (isProjectiveLineBundle_projectiveLineToSpec R)
    (Category.comp_id _)

/-- For every commutative ring `R`, the projective line $\mathbb{P}^1_R$ is a tower of
$\mathbb{P}^1$'s over `Spec R`. -/
theorem isTowerOfProjectiveLines_projectiveLine (R : Type u) [CommRing R] :
    IsTowerOfProjectiveLines (Spec (.of R)) (projectiveLine R) :=
  ⟨1, projectiveLine R ↘ Spec (.of R), isProjectiveLineTowerOver_projectiveLine R⟩

/-- For every commutative ring `R`, the untwisted product ruled surface
$\mathbb{F}_{0, R} = \mathbb{P}^1_R \times_{\mathrm{Spec}\,R} \mathbb{P}^1_R$ is a height-`2`
iterated $\mathbb{P}^1$-bundle over `Spec R`. -/
theorem isProjectiveLineTowerOver_hirzebruchZero (R : Type u) [CommRing R] :
    IsProjectiveLineTowerOver (Spec (.of R)) 2 (hirzebruchZero R)
      (hirzebruchZeroFst R ≫ (projectiveLine R ↘ Spec (.of R))) :=
  .step (isProjectiveLineTowerOver_projectiveLine R) (isProjectiveLineBundle_hirzebruchZeroFst R)
    rfl

/-- For every commutative ring `R`, the untwisted product ruled surface $\mathbb{F}_{0, R}$ is a
tower of $\mathbb{P}^1$'s over `Spec R`. -/
theorem isTowerOfProjectiveLines_hirzebruchZero (R : Type u) [CommRing R] :
    IsTowerOfProjectiveLines (Spec (.of R)) (hirzebruchZero R) :=
  ⟨2, hirzebruchZeroFst R ≫ (projectiveLine R ↘ Spec (.of R)),
    isProjectiveLineTowerOver_hirzebruchZero R⟩

private theorem not_isProper_spec_polynomial_rat (f : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ)) :
    ¬ IsProper f := by
  intro hf
  obtain ⟨⟨φ⟩, rfl⟩ := Scheme.Spec.map_surjective f
  have hfin : φ.hom.Finite := (IsProper.SpecMap_iff φ).mp hf
  have hφ : φ.hom = algebraMap ℚ ℚ[X] := Subsingleton.elim _ _
  rw [hφ] at hfin
  have hmod : Module.Finite ℚ ℚ[X] := RingHom.finite_algebraMap.mp hfin
  obtain ⟨s, hs⟩ := hmod.fg_top
  let d : ℕ := s.sup Polynomial.natDegree
  have hle : ∀ p : ℚ[X], p.natDegree ≤ d := by
    intro p
    have hp : p ∈ Submodule.span ℚ (s : Set ℚ[X]) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun q hq ↦ Finset.le_sup (f := Polynomial.natDegree) hq)
      (by simp) (fun q₁ q₂ _ _ h₁ h₂ ↦ (Polynomial.natDegree_add_le q₁ q₂).trans (max_le h₁ h₂))
      (fun a q _ hq ↦ (Polynomial.natDegree_smul_le a q).trans hq) hp
  have hX : (Polynomial.X ^ (d + 1) : ℚ[X]).natDegree ≤ d := hle (Polynomial.X ^ (d + 1))
  rw [Polynomial.natDegree_X_pow] at hX
  omega

/-- The structure morphism $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X] \to
\mathrm{Spec}\,\mathbb{Q}$ is not a Zariski-locally trivial $\mathbb{P}^1$-bundle, since it is
not proper. -/
theorem not_isProjectiveLineBundle_affineLine_rat :
    ¬ IsProjectiveLineBundle (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))) :=
  fun h ↦ not_isProper_spec_polynomial_rat _ h.isProper

/-- Separation witness: the affine line $\mathbb{A}^1_{\mathbb{Q}} = \mathrm{Spec}\,\mathbb{Q}[X]$
is not a tower of $\mathbb{P}^1$'s over $\mathrm{Spec}\,\mathbb{Q}$ (for any structure morphism and
any height), because every tower of $\mathbb{P}^1$'s is proper whereas no morphism
$\mathrm{Spec}\,\mathbb{Q}[X] \to \mathrm{Spec}\,\mathbb{Q}$ is proper. -/
theorem not_isTowerOfProjectiveLines_affineLine_rat :
    ¬ IsTowerOfProjectiveLines (Spec (.of ℚ)) (Spec (.of ℚ[X])) := by
  rintro ⟨d, f, hf⟩
  exact not_isProper_spec_polynomial_rat f hf.isProper

/-- Non-vacuity witness on nontrivial schemes over $\mathbb{Q}$: $\mathbb{P}^1_{\mathbb{Q}}$ and
$\mathbb{A}^1_{\mathbb{Q}}$ are both nontrivial schemes, with $\mathbb{P}^1_{\mathbb{Q}}$ a tower
of $\mathbb{P}^1$'s over $\mathrm{Spec}\,\mathbb{Q}$ and $\mathbb{A}^1_{\mathbb{Q}}$ not a tower
of $\mathbb{P}^1$'s over $\mathrm{Spec}\,\mathbb{Q}$. -/
theorem nontrivial_projectiveLine_and_affineLine_rat :
    Nontrivial (projectiveLine ℚ) ∧ Nontrivial (Spec (.of ℚ[X])) ∧
      IsTowerOfProjectiveLines (Spec (.of ℚ)) (projectiveLine ℚ) ∧
      ¬ IsTowerOfProjectiveLines (Spec (.of ℚ)) (Spec (.of ℚ[X])) := by
  refine ⟨?_, ?_, isTowerOfProjectiveLines_projectiveLine ℚ,
    not_isTowerOfProjectiveLines_affineLine_rat⟩
  · refine ⟨projectiveLineOriginSection ℚ default, projectiveLine.infinitySection ℚ default, ?_⟩
    intro heq
    exact Set.disjoint_left.mp (disjoint_range_projectiveLineOriginSection_infinitySection ℚ)
      ⟨default, rfl⟩ ⟨default, heq.symm⟩
  · refine ⟨(⊥ : PrimeSpectrum ℚ[X]),
      ⟨Ideal.span {Polynomial.X},
        (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := ℚ))).mpr Polynomial.prime_X⟩, ?_⟩
    intro heq
    have hX : (Polynomial.X : ℚ[X]) ∈ (⊥ : Ideal ℚ[X]) := by
      have hideal : (⊥ : Ideal ℚ[X]) = Ideal.span {Polynomial.X} :=
        congrArg PrimeSpectrum.asIdeal heq
      rw [hideal]
      exact Ideal.mem_span_singleton_self Polynomial.X
    exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)

end Witnesses

end Scheme

end AlgebraicGeometry
