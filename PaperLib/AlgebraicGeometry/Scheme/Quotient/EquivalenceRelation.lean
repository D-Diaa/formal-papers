module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation

import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.Etale.Idempotent

/-!
# Scheme Equivalence Relations, Effective Quotients, Base Change, and Inseparable Witnesses

Internal equivalence relations in $\mathrm{Sch}$ and affine finite locally free quotients:
1. Two-way dictionary between internal equivalence relations in $\mathrm{Sch}$ and
   `RingHom.IsSpecEquivRel`, plus symmetry involution and morphism-property transfer.
2. Universal effectiveness of finite locally free equivalence relations $R \rightrightarrows X$ on
   affine $X$, universal Hom equivalences (into schemes and fppf sheaves), topological quotient and
   point-level orbit criterion, and faithfully flat descent of `Etale`/`Smooth`/`Unramified`.
3. Explicit flat base change $C' \otimes_C A \to (C' \otimes_C A) \otimes_A B$ over
   $C = \{a \in A : s(a) = t(a)\}$, invariant-ring equivalence, and cartesian base-change square.
4. Purely inseparable non-group witness $C = \mathbb{F}_2[U] \to A = \mathbb{F}_2[T]$ ($U \mapsto
   T^2$) over $\mathbb{F}_2$ and split étale witness $\mathbb{Q} \times \mathbb{Q}$ over
   $\mathbb{Q}$.

## Main declarations

* `PaperLib.RingHom.IsSpecEquivRel.equivalenceRelationSpecMap`,
  `PaperLib.AlgebraicGeometry.isEquivalenceRelation_specMap_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.isEquivalenceRelation_iff_isSpecEquivRel_appTop`,
  `PaperLib.CategoryTheory.SymmetricRelation.symmIso`,
  `PaperLib.CategoryTheory.SymmetricRelation.morphismProperty_iff`,
  `PaperLib.CategoryTheory.IsEquivalenceRelation.morphismProperty_iff`
* `PaperLib.CategoryTheory.ReflexiveRelation.isPushout_of_isColimit_cofork`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.universallyEffectiveEquivalenceRelation`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.affineCoequalizerHomEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.affineCoequalizerFppfHomEquiv`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.affineCoequalizerπ_apply_eq_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.etale_affineCoequalizerπ_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.Hom.etaleAtlas_yoneda_affineCoequalizerπ`
* `PaperLib.RingHom.IsSpecEquivRel.baseChangeTarget`,
  `PaperLib.RingHom.IsSpecEquivRel.isSpecEquivRel_baseChange`,
  `PaperLib.RingHom.IsSpecEquivRel.eqLocusBaseChangeEquiv`,
  `PaperLib.RingHom.IsSpecEquivRel.specEqLocusBaseChangeIso`,
  `PaperLib.RingHom.IsSpecEquivRel.isPullback_SpecMap_baseChange`
* `PaperLib.AlgebraicGeometry.FrobSquareBase`, `PaperLib.AlgebraicGeometry.frobSquareBasis`,
  `PaperLib.AlgebraicGeometry.isUniversallyEffectiveEquivalenceRelation_frobSquare`,
  `PaperLib.AlgebraicGeometry.not_etale_frobSquare_affineCoequalizerπ`,
  `PaperLib.AlgebraicGeometry.fixedPoints_frobSquare_eq_top`,
  `PaperLib.AlgebraicGeometry.range_algebraMap_frobSquareBase_ne_top`,
  `PaperLib.AlgebraicGeometry.etale_ratProd_affineCoequalizerπ`
-/

public section

universe u
open CategoryTheory Limits AlgebraicGeometry TensorProduct Polynomial

namespace PaperLib.CategoryTheory
variable {C : Type*} [Category* C] {R X : C} {p₁ p₂ : R ⟶ X}

/-- In any symmetric relation `p₁, p₂ : R ⟶ X`, `s : R ⟶ R` is an involution (`s ≫ s = 𝟙 R`). -/
@[reassoc (attr := simp)] theorem SymmetricRelation.s_comp_s (e : SymmetricRelation p₁ p₂) :
    e.s ≫ e.s = 𝟙 R := e.right_cancellation _ _ (by simp) (by simp)

/-- The symmetry involution of an internal symmetric relation packaged as an automorphism. -/
@[expose, simps] def SymmetricRelation.symmIso
    (e : _root_.CategoryTheory.SymmetricRelation p₁ p₂) : R ≅ R :=
  { hom := e.s, inv := e.s, hom_inv_id := SymmetricRelation.s_comp_s e
    inv_hom_id := SymmetricRelation.s_comp_s e }

/-- Any isomorphism-invariant morphism property transfers between `p₁` and `p₂` in a symmetric
relation. -/
theorem SymmetricRelation.morphismProperty_iff (e : _root_.CategoryTheory.SymmetricRelation p₁ p₂)
    (P : MorphismProperty C) [P.RespectsIso] : P p₁ ↔ P p₂ := by
  have hs : (SymmetricRelation.symmIso e).hom ≫ p₁ = p₂ := e.symmetry₁
  rw [← hs, P.cancel_left_of_respectsIso]

/-- Any isomorphism-invariant morphism property transfers between `p₁` and `p₂`. -/
theorem IsEquivalenceRelation.morphismProperty_iff [IsEquivalenceRelation p₁ p₂]
    (P : MorphismProperty C) [P.RespectsIso] : P p₁ ↔ P p₂ := by
  obtain ⟨e⟩ := IsEquivalenceRelation.nonempty_equivalenceRelation (p₁ := p₁) (p₂ := p₂)
  exact SymmetricRelation.morphismProperty_iff e.toSymmetricRelation P

/-- A coequalizer cofork of an internal reflexive relation forms a pushout square. -/
theorem ReflexiveRelation.isPushout_of_isColimit_cofork {Q : C} (e : ReflexiveRelation p₁ p₂)
    {π : X ⟶ Q} {w : p₁ ≫ π = p₂ ≫ π} (hc : IsColimit (Cofork.ofπ π w)) :
    IsPushout p₁ p₂ π π := by
  have h_eq {Z : C} {f₁ f₂ : X ⟶ Z} (hfg : p₁ ≫ f₁ = p₂ ≫ f₂) : f₁ = f₂ := by
    simpa using e.r ≫= hfg
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ hc.desc (Cofork.ofπ s.inl (s.condition.trans (by rw [h_eq s.condition]))))
    (fun s ↦ hc.fac (Cofork.ofπ s.inl _) WalkingParallelPair.one)
    (fun s ↦ (hc.fac (Cofork.ofπ s.inl _) WalkingParallelPair.one).trans (h_eq s.condition))
    (fun s _ hm₁ _ ↦ Cofork.IsColimit.hom_ext hc
      (hm₁.trans (hc.fac (Cofork.ofπ s.inl _) WalkingParallelPair.one).symm))⟩⟩

end PaperLib.CategoryTheory

namespace PaperLib.RingHom.IsSpecEquivRel
variable {A B : Type u} [CommRing A] [CommRing B] {s t : A →+* B}

private lemma preimage_comp_specMap {Y : Scheme.{u}} [IsAffine Y]
    (f : Y ⟶ Spec (.of B)) (φ : A →+* B) :
    (Spec.preimage (Y.isoSpec.inv ≫ f ≫ Spec.map (CommRingCat.ofHom φ))).hom =
      (Spec.preimage (Y.isoSpec.inv ≫ f)).hom.comp φ := by
  rw [← Category.assoc, Spec.preimage_comp, Spec.preimage_map]; rfl

private lemma pullback_preimage_comp_eq (s t : A →+* B) :
    (Spec.preimage ((pullback (Spec.map (CommRingCat.ofHom t))
        (Spec.map (CommRingCat.ofHom s))).isoSpec.inv ≫ pullback.fst _ _)).hom.comp t =
      (Spec.preimage ((pullback (Spec.map (CommRingCat.ofHom t))
        (Spec.map (CommRingCat.ofHom s))).isoSpec.inv ≫ pullback.snd _ _)).hom.comp s := by
  rw [← preimage_comp_specMap, ← preimage_comp_specMap, pullback.condition]

/-- `s.IsSpecEquivRel t` induces an internal equivalence relation `Spec B ⇉ Spec A` in `Scheme`. -/
noncomputable def equivalenceRelationSpecMap (h : s.IsSpecEquivRel t) :
    EquivalenceRelation (Spec.map (CommRingCat.ofHom s)) (Spec.map (CommRingCat.ofHom t)) where
  right_cancellation Y _ _ h₁ h₂ := Y.affineCover.hom_ext _ _ fun i ↦ by
    rw [← cancel_epi (Y.affineCover.X i).isoSpec.inv]; apply Spec.preimage_injective; ext1
    exact h.ext
      (by rw [← preimage_comp_specMap, ← preimage_comp_specMap, Category.assoc, h₁, Category.assoc])
      (by rw [← preimage_comp_specMap, ← preimage_comp_specMap, Category.assoc, h₂, Category.assoc])
  r := Spec.map (CommRingCat.ofHom (h.refl (_root_.RingHom.id A)).choose)
  reflexivity₁ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    (h.refl (_root_.RingHom.id A)).choose_spec.1, CommRingCat.ofHom_id, Spec.map_id]
  reflexivity₂ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    (h.refl (_root_.RingHom.id A)).choose_spec.2, CommRingCat.ofHom_id, Spec.map_id]
  s := Spec.map (CommRingCat.ofHom (h.symm (_root_.RingHom.id B)).choose)
  symmetry₁ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    (h.symm (_root_.RingHom.id B)).choose_spec.1, _root_.RingHom.id_comp]
  symmetry₂ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    (h.symm (_root_.RingHom.id B)).choose_spec.2, _root_.RingHom.id_comp]
  c := PullbackCone.mk (pullback.fst _ _) (pullback.snd _ _) pullback.condition
  isLimit := IsPullback.isLimit (.of_hasPullback _ _)
  t := (pullback (Spec.map (CommRingCat.ofHom t)) (Spec.map (CommRingCat.ofHom s))).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (h.trans _ _ (pullback_preimage_comp_eq s t)).choose)
  transitivity₁ := by
    set P := pullback (Spec.map (CommRingCat.ofHom t)) (Spec.map (CommRingCat.ofHom s))
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst]
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      (h.trans _ _ (pullback_preimage_comp_eq s t)).choose_spec.1,
      show CommRingCat.ofHom ((Spec.preimage (P.isoSpec.inv ≫ pullback.fst _ _)).hom.comp s) =
        CommRingCat.ofHom s ≫ Spec.preimage (P.isoSpec.inv ≫ pullback.fst _ _) from rfl,
      Spec.map_comp, Spec.map_preimage]; simp [P]
  transitivity₂ := by
    set P := pullback (Spec.map (CommRingCat.ofHom t)) (Spec.map (CommRingCat.ofHom s))
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd]
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      (h.trans _ _ (pullback_preimage_comp_eq s t)).choose_spec.2,
      show CommRingCat.ofHom ((Spec.preimage (P.isoSpec.inv ≫ pullback.snd _ _)).hom.comp t) =
        CommRingCat.ofHom t ≫ Spec.preimage (P.isoSpec.inv ≫ pullback.snd _ _) from rfl,
      Spec.map_comp, Spec.map_preimage]; simp [P]

end PaperLib.RingHom.IsSpecEquivRel

namespace PaperLib.AlgebraicGeometry
private noncomputable def equivalenceRelationOfIso {C : Type*} [Category* C]
    {R X R' X' : C} {p₁ p₂ : R ⟶ X} {q₁ q₂ : R' ⟶ X'}
    (e : EquivalenceRelation q₁ q₂) (eR : R ≅ R') (eX : X ≅ X')
    (hp₁ : p₁ = eR.hom ≫ q₁ ≫ eX.inv) (hp₂ : p₂ = eR.hom ≫ q₂ ≫ eX.inv) :
    EquivalenceRelation p₁ p₂ where
  right_cancellation _ _ _ h₁ h₂ := (cancel_mono eR.hom).mp (e.right_cancellation _ _
    (by simpa [hp₁, ← cancel_mono eX.inv] using h₁)
    (by simpa [hp₂, ← cancel_mono eX.inv] using h₂))
  r := eX.hom ≫ e.r ≫ eR.inv
  reflexivity₁ := by simp [hp₁]
  reflexivity₂ := by simp [hp₂]
  s := eR.hom ≫ e.s ≫ eR.inv
  symmetry₁ := by
    rw [hp₁, hp₂, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, e.symmetry₁_assoc]
  symmetry₂ := by
    rw [hp₁, hp₂, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, e.symmetry₂_assoc]
  c := PullbackCone.mk (e.c.fst ≫ eR.inv) (e.c.snd ≫ eR.inv)
    (by simp [hp₁, hp₂, reassoc_of% e.c.condition])
  isLimit := PullbackCone.IsLimit.mk _
    (fun s ↦ PullbackCone.IsLimit.lift e.isLimit (s.fst ≫ eR.hom) (s.snd ≫ eR.hom)
      (by simpa [hp₁, hp₂] using s.condition =≫ eX.hom))
    (fun _ ↦ by simp [PullbackCone.IsLimit.lift_fst_assoc])
    (fun _ ↦ by simp [PullbackCone.IsLimit.lift_snd_assoc])
    (fun _ _ hm₁ hm₂ ↦ PullbackCone.IsLimit.hom_ext e.isLimit
      (by simpa [Category.assoc] using hm₁ =≫ eR.hom)
      (by simpa [Category.assoc] using hm₂ =≫ eR.hom))
  t := e.t ≫ eR.inv
  transitivity₁ := by
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst]
    rw [hp₁, Category.assoc, Iso.inv_hom_id_assoc, e.transitivity₁_assoc,
      Category.assoc, Iso.inv_hom_id_assoc]
  transitivity₂ := by
    dsimp only [PullbackCone.mk_pt, PullbackCone.mk_snd]
    rw [hp₂, Category.assoc, Iso.inv_hom_id_assoc, e.transitivity₂_assoc,
      Category.assoc, Iso.inv_hom_id_assoc]

/-- `Spec.map s` and `Spec.map t` form an internal equivalence relation iff `s.IsSpecEquivRel t`. -/
@[grind =] theorem isEquivalenceRelation_specMap_iff {A B : Type u} [CommRing A] [CommRing B]
    {s t : A →+* B} :
    IsEquivalenceRelation (Spec.map (CommRingCat.ofHom s)) (Spec.map (CommRingCat.ofHom t)) ↔
      s.IsSpecEquivRel t := by
  refine ⟨fun hEq ↦ ?_, fun h ↦
    (PaperLib.RingHom.IsSpecEquivRel.equivalenceRelationSpecMap h).isEquivalenceRelation⟩
  obtain ⟨e⟩ := hEq.nonempty_equivalenceRelation
  have hpre {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
      (f : Spec (.of R₃) ⟶ Spec (.of R₂)) (φ : R₁ →+* R₂) :
      (Spec.preimage (f ≫ Spec.map (CommRingCat.ofHom φ))).hom =
        (Spec.preimage f).hom.comp φ := by rw [Spec.preimage_comp, Spec.preimage_map]; rfl
  refine ⟨fun T _ x y hs ht ↦ ?_, fun T _ u ↦ ?_, fun T _ x ↦ ?_, fun T _ x y hxy ↦ ?_⟩
  · simpa using congrArg (fun k ↦ (Spec.preimage k).hom) (e.right_cancellation
      (Spec.map (CommRingCat.ofHom x)) (Spec.map (CommRingCat.ofHom y))
      (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp, hs])
      (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp, ht]))
  · refine ⟨(Spec.preimage (Spec.map (CommRingCat.ofHom u) ≫ e.r)).hom, ?_, ?_⟩ <;>
      rw [← hpre, Category.assoc]
    · rw [e.reflexivity₁, Category.comp_id, Spec.preimage_map, CommRingCat.hom_ofHom]
    · rw [e.reflexivity₂, Category.comp_id, Spec.preimage_map, CommRingCat.hom_ofHom]
  · refine ⟨(Spec.preimage (Spec.map (CommRingCat.ofHom x) ≫ e.s)).hom, ?_, ?_⟩ <;>
      rw [← hpre, Category.assoc]
    · rw [e.symmetry₁, hpre, Spec.preimage_map, CommRingCat.hom_ofHom]
    · rw [e.symmetry₂, hpre, Spec.preimage_map, CommRingCat.hom_ofHom]
  · let lift := PullbackCone.IsLimit.lift e.isLimit
      (Spec.map (CommRingCat.ofHom x)) (Spec.map (CommRingCat.ofHom y))
      (by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← CommRingCat.ofHom_comp, hxy])
    refine ⟨(Spec.preimage (lift ≫ e.t)).hom, ?_, ?_⟩
    · rw [← hpre, Category.assoc, e.transitivity₁, PullbackCone.IsLimit.lift_fst_assoc, hpre,
        Spec.preimage_map, CommRingCat.hom_ofHom]
    · rw [← hpre, Category.assoc, e.transitivity₂, PullbackCone.IsLimit.lift_snd_assoc, hpre,
        Spec.preimage_map, CommRingCat.hom_ofHom]

namespace Scheme.Hom

/-- Parallel morphisms of affine schemes form an equivalence relation iff global sections do. -/
theorem isEquivalenceRelation_iff_isSpecEquivRel_appTop {R X : Scheme.{u}} (p₁ p₂ : R ⟶ X)
    [IsAffine R] [IsAffine X] :
    IsEquivalenceRelation p₁ p₂ ↔ p₁.appTop.hom.IsSpecEquivRel p₂.appTop.hom := by
  refine ⟨fun _ ↦ p₁.isSpecEquivRel_appTop p₂, fun h ↦ ?_⟩
  have hfac (p : R ⟶ X) :
      p = R.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom p.appTop.hom) ≫ X.isoSpec.inv := by
    simpa [_root_.AlgebraicGeometry.Scheme.isoSpec] using
      _root_.AlgebraicGeometry.Scheme.toSpecΓ_naturality p =≫ X.isoSpec.inv
  exact (equivalenceRelationOfIso
    (PaperLib.RingHom.IsSpecEquivRel.equivalenceRelationSpecMap h) R.isoSpec X.isoSpec
    (hfac p₁) (hfac p₂)).isEquivalenceRelation

section PropertyTransfer
variable {R X : Scheme.{u}} (p₁ p₂ : R ⟶ X) [IsEquivalenceRelation p₁ p₂]

private lemma prop_iff_of_stable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] :
    P p₁ ↔ P p₂ := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact PaperLib.CategoryTheory.IsEquivalenceRelation.morphismProperty_iff (p₁ := p₁) (p₂ := p₂) P

/-- `p₁` is finite iff `p₂` is finite. -/
theorem isFinite_iff_of_isEquivalenceRelation : IsFinite p₁ ↔ IsFinite p₂ :=
  prop_iff_of_stable p₁ p₂ @IsFinite

/-- `p₁` is flat iff `p₂` is flat. -/
theorem flat_iff_of_isEquivalenceRelation : Flat p₁ ↔ Flat p₂ := prop_iff_of_stable p₁ p₂ @Flat

/-- `p₁` is locally of finite presentation iff `p₂` is locally of finite presentation. -/
theorem locallyOfFinitePresentation_iff_of_isEquivalenceRelation :
    LocallyOfFinitePresentation p₁ ↔ LocallyOfFinitePresentation p₂ :=
  prop_iff_of_stable p₁ p₂ @LocallyOfFinitePresentation

/-- `p₁` is étale iff `p₂` is étale. -/
theorem etale_iff_of_isEquivalenceRelation : Etale p₁ ↔ Etale p₂ := prop_iff_of_stable p₁ p₂ @Etale

/-- `p₁` is smooth iff `p₂` is smooth. -/
theorem smooth_iff_of_isEquivalenceRelation : Smooth p₁ ↔ Smooth p₂ :=
  prop_iff_of_stable p₁ p₂ @Smooth

/-- `p₁` is unramified iff `p₂` is unramified. -/
theorem unramified_iff_of_isEquivalenceRelation :
    TauCeti.AlgebraicGeometry.Unramified p₁ ↔ TauCeti.AlgebraicGeometry.Unramified p₂ :=
  prop_iff_of_stable p₁ p₂ @TauCeti.AlgebraicGeometry.Unramified

/-- `p₁` is formally unramified iff `p₂` is formally unramified. -/
theorem formallyUnramified_iff_of_isEquivalenceRelation :
    FormallyUnramified p₁ ↔ FormallyUnramified p₂ :=
  prop_iff_of_stable p₁ p₂ @FormallyUnramified

/-- `p₁` is surjective iff `p₂` is surjective. -/
theorem surjective_iff_of_isEquivalenceRelation : Surjective p₁ ↔ Surjective p₂ :=
  PaperLib.CategoryTheory.IsEquivalenceRelation.morphismProperty_iff
    (p₁ := p₁) (p₂ := p₂) @Surjective

end PropertyTransfer

section EffectiveQuotient
variable {R X : Scheme.{u}} (p₁ p₂ : R ⟶ X) [IsAffine X] [IsEquivalenceRelation p₁ p₂]
  [IsFinite p₁] [Flat p₁] [LocallyOfFinitePresentation p₁]

/-- The quotient projection `p₁.affineCoequalizerπ p₂` is a universal effective epimorphism. -/
theorem universally_effectiveEpi_affineCoequalizerπ :
    MorphismProperty.universally (fun _ _ f ↦ EffectiveEpi f) (p₁.affineCoequalizerπ p₂) := by
  intro _ _ _ _ f' hpb
  have : Flat f' := MorphismProperty.of_isPullback (P := @Flat) hpb.flip inferInstance
  have : Surjective f' := MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  have : LocallyOfFinitePresentation f' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpb.flip inferInstance
  infer_instance

/-- Bundled `EffectiveEquivalenceRelation` with quotient `p₁.affineCoequalizer p₂`. -/
@[expose, simps B π] noncomputable def effectiveEquivalenceRelation :
    EffectiveEquivalenceRelation p₁ p₂ :=
  let e := IsKernelPair.equivalenceRelation (p₁.affineCoequalizerπ p₂) p₁ p₂
    (IsPullback.isLimit (.of_hasPullback p₂ p₁)) (p₁.isKernelPair_affineCoequalizerπ p₂)
  { toEquivalenceRelation := e, B := p₁.affineCoequalizer p₂, π := p₁.affineCoequalizerπ p₂
    isKernelPair := p₁.isKernelPair_affineCoequalizerπ p₂
    isPushout := PaperLib.CategoryTheory.ReflexiveRelation.isPushout_of_isColimit_cofork
      e.toReflexiveRelation (p₁.isColimitAffineCoequalizerCofork p₂) }

/-- Bundled `UniversallyEffectiveEquivalenceRelation` with quotient `p₁.affineCoequalizer p₂`. -/
@[expose] noncomputable def universallyEffectiveEquivalenceRelation :
    UniversallyEffectiveEquivalenceRelation p₁ p₂ :=
  { toEffectiveEquivalenceRelation := effectiveEquivalenceRelation p₁ p₂
    universally_effectiveEpi_π := universally_effectiveEpi_affineCoequalizerπ p₁ p₂ }

/-- Quotient object of `universallyEffectiveEquivalenceRelation` is `affineCoequalizer`. -/
@[simp] theorem universallyEffectiveEquivalenceRelation_B :
    (universallyEffectiveEquivalenceRelation p₁ p₂).B = p₁.affineCoequalizer p₂ := rfl

/-- Quotient projection of `universallyEffectiveEquivalenceRelation` is `affineCoequalizerπ`. -/
@[simp] theorem universallyEffectiveEquivalenceRelation_π :
    (universallyEffectiveEquivalenceRelation p₁ p₂).π = p₁.affineCoequalizerπ p₂ := rfl

/-- Any finite locally free equivalence relation on an affine scheme is effective. -/
theorem isEffectiveEquivalenceRelation_of_isAffine : IsEffectiveEquivalenceRelation p₁ p₂ :=
  ⟨⟨effectiveEquivalenceRelation p₁ p₂⟩⟩

/-- Any finite locally free equivalence relation on an affine scheme is universally effective. -/
theorem isUniversallyEffectiveEquivalenceRelation_of_isAffine :
    IsUniversallyEffectiveEquivalenceRelation p₁ p₂ :=
  ⟨⟨universallyEffectiveEquivalenceRelation p₁ p₂⟩⟩

/-- Descent of an invariant scheme morphism `f : X ⟶ Z` (`p₁ ≫ f = p₂ ≫ f`) to any scheme `Z`. -/
noncomputable def affineCoequalizerDesc {Z : Scheme.{u}} (f : X ⟶ Z) (hf : p₁ ≫ f = p₂ ≫ f) :
    p₁.affineCoequalizer p₂ ⟶ Z :=
  (p₁.isColimitAffineCoequalizerCofork p₂).desc (Cofork.ofπ f hf)

/-- Universal factorization property of `affineCoequalizerDesc` through `affineCoequalizerπ`. -/
@[reassoc (attr := simp)] theorem affineCoequalizerπ_desc {Z : Scheme.{u}} (f : X ⟶ Z)
    (hf : p₁ ≫ f = p₂ ≫ f) :
    p₁.affineCoequalizerπ p₂ ≫ affineCoequalizerDesc p₁ p₂ f hf = f :=
  (p₁.isColimitAffineCoequalizerCofork p₂).fac (Cofork.ofπ f hf) WalkingParallelPair.one

/-- Morphisms out of `p₁.affineCoequalizer p₂` are determined by precomposing with `π`. -/
@[ext] theorem affineCoequalizer_hom_ext {Z : Scheme.{u}} {g₁ g₂ : p₁.affineCoequalizer p₂ ⟶ Z}
    (h : p₁.affineCoequalizerπ p₂ ≫ g₁ = p₁.affineCoequalizerπ p₂ ≫ g₂) : g₁ = g₂ :=
  Cofork.IsColimit.hom_ext (p₁.isColimitAffineCoequalizerCofork p₂) h

/-- Every invariant morphism `f : X ⟶ Z` factors uniquely through `p₁.affineCoequalizerπ p₂`. -/
theorem existsUnique_affineCoequalizerπ_comp_eq {Z : Scheme.{u}} (f : X ⟶ Z)
    (hf : p₁ ≫ f = p₂ ≫ f) :
    ∃! g : p₁.affineCoequalizer p₂ ⟶ Z, p₁.affineCoequalizerπ p₂ ≫ g = f :=
  ⟨affineCoequalizerDesc p₁ p₂ f hf, affineCoequalizerπ_desc p₁ p₂ f hf, fun _ hg ↦
    affineCoequalizer_hom_ext p₁ p₂ (hg.trans (affineCoequalizerπ_desc p₁ p₂ f hf).symm)⟩

/-- Scheme morphisms `p₁.affineCoequalizer p₂ ⟶ Z` correspond to `(p₁, p₂)`-invariant morphisms. -/
noncomputable def affineCoequalizerHomEquiv (Z : Scheme.{u}) :
    (p₁.affineCoequalizer p₂ ⟶ Z) ≃ {f : X ⟶ Z // p₁ ≫ f = p₂ ≫ f} where
  toFun g := ⟨p₁.affineCoequalizerπ p₂ ≫ g, p₁.affineCoequalizer_condition_assoc p₂ g⟩
  invFun f := affineCoequalizerDesc p₁ p₂ f.1 f.2
  left_inv _ := affineCoequalizer_hom_ext p₁ p₂ (affineCoequalizerπ_desc p₁ p₂ _ _)
  right_inv f := Subtype.ext (affineCoequalizerπ_desc p₁ p₂ f.1 f.2)

/-- Underlying morphism of `affineCoequalizerHomEquiv p₁ p₂ Z g` is precomposition with `π`. -/
@[simp, grind =] theorem affineCoequalizerHomEquiv_apply_coe {Z : Scheme.{u}}
    (g : p₁.affineCoequalizer p₂ ⟶ Z) :
    ((affineCoequalizerHomEquiv p₁ p₂ Z g : {f : X ⟶ Z // p₁ ≫ f = p₂ ≫ f}) : X ⟶ Z) =
      p₁.affineCoequalizerπ p₂ ≫ g := by rfl

/-- Inverse of `affineCoequalizerHomEquiv` is given by `affineCoequalizerDesc`. -/
@[simp, grind =] theorem affineCoequalizerHomEquiv_symm_apply {Z : Scheme.{u}}
    (f : {f : X ⟶ Z // p₁ ≫ f = p₂ ≫ f}) :
    (affineCoequalizerHomEquiv p₁ p₂ Z).symm f = affineCoequalizerDesc p₁ p₂ f.1 f.2 := by rfl

/-- Every `(p₁, p₂)`-invariant fppf-sheaf morphism `h_X ⟶ F` descends uniquely to the quotient. -/
theorem existsUnique_fppfYoneda_affineCoequalizerπ_comp_eq
    {F : Sheaf _root_.AlgebraicGeometry.Scheme.fppfTopology (Type u)}
    (f : _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.obj X ⟶ F)
    (hf : _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map p₁ ≫ f =
      _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map p₂ ≫ f) :
    ∃! g :
      _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.obj (p₁.affineCoequalizer p₂) ⟶ F,
      _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map (p₁.affineCoequalizerπ p₂) ≫ g =
        f :=
  let hc := p₁.isColimitFppfYonedaAffineCoequalizerCofork p₂
  ⟨hc.desc (Cofork.ofπ f hf), hc.fac (Cofork.ofπ f hf) WalkingParallelPair.one, fun _ hg ↦
    Cofork.IsColimit.hom_ext hc (hg.trans (hc.fac (Cofork.ofπ f hf) WalkingParallelPair.one).symm)⟩

/-- Fppf-sheaf morphisms out of `h_{X/R}` correspond to invariant morphisms out of `h_X`. -/
noncomputable def affineCoequalizerFppfHomEquiv
    (F : Sheaf _root_.AlgebraicGeometry.Scheme.fppfTopology (Type u)) :
    (_root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.obj (p₁.affineCoequalizer p₂) ⟶ F) ≃
      {f : _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.obj X ⟶ F //
        _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map p₁ ≫ f =
          _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map p₂ ≫ f} where
  toFun g := ⟨_root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map
    (p₁.affineCoequalizerπ p₂) ≫ g, by
      rw [← Functor.map_comp_assoc, p₁.affineCoequalizer_condition p₂, Functor.map_comp_assoc]⟩
  invFun f := (p₁.isColimitFppfYonedaAffineCoequalizerCofork p₂).desc (Cofork.ofπ f.1 f.2)
  left_inv _ := Cofork.IsColimit.hom_ext (p₁.isColimitFppfYonedaAffineCoequalizerCofork p₂)
    ((p₁.isColimitFppfYonedaAffineCoequalizerCofork p₂).fac _ WalkingParallelPair.one)
  right_inv _ := Subtype.ext
    ((p₁.isColimitFppfYonedaAffineCoequalizerCofork p₂).fac _ WalkingParallelPair.one)

/-- Underlying sheaf morphism of `affineCoequalizerFppfHomEquiv p₁ p₂ g`. -/
@[simp, grind =] theorem affineCoequalizerFppfHomEquiv_apply_coe
    {F : Sheaf _root_.AlgebraicGeometry.Scheme.fppfTopology (Type u)}
    (g : _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.obj (p₁.affineCoequalizer p₂) ⟶ F) :
    ((affineCoequalizerFppfHomEquiv p₁ p₂ F g :
        {f : _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.obj X ⟶ F //
          _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map p₁ ≫ f =
            _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map p₂ ≫ f}) :
      _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.obj X ⟶ F) =
      _root_.AlgebraicGeometry.Scheme.fppfTopology.yoneda.map (p₁.affineCoequalizerπ p₂) ≫ g := by
  rfl

/-- The underlying continuous map of `p₁.affineCoequalizerπ p₂` is a topological quotient map. -/
theorem isQuotientMap_affineCoequalizerπ : Topology.IsQuotientMap (p₁.affineCoequalizerπ p₂) :=
  Flat.isQuotientMap_of_surjective (p₁.affineCoequalizerπ p₂)

/-- Point-level orbit characterization: `x, y : X` have equal image under `p₁.affineCoequalizerπ p₂`
iff there exists `r : R` with `p₁ r = x` and `p₂ r = y`. -/
theorem affineCoequalizerπ_apply_eq_iff (x y : X) :
    p₁.affineCoequalizerπ p₂ x = p₁.affineCoequalizerπ p₂ y ↔ ∃ r : R, p₁ r = x ∧ p₂ r = y := by
  have : IsAffine R := isAffine_of_isAffineHom p₁
  let _ : Algebra Γ(X, ⊤) Γ(R, ⊤) := p₁.appTop.hom.toAlgebra
  have h : (algebraMap Γ(X, ⊤) Γ(R, ⊤)).IsSpecEquivRel p₂.appTop.hom :=
    p₁.isSpecEquivRel_appTop p₂
  have : Module.Finite Γ(X, ⊤) Γ(R, ⊤) := p₁.finite_appTop
  have : Module.Flat Γ(X, ⊤) Γ(R, ⊤) := HasRingHomProperty.appTop @Flat p₁ ‹_›
  have : Algebra.FinitePresentation Γ(X, ⊤) Γ(R, ⊤) :=
    HasRingHomProperty.appTop @LocallyOfFinitePresentation p₁ ‹_›
  have := Module.FinitePresentation.of_finite_of_finitePresentation Γ(X, ⊤) Γ(R, ⊤)
  have := Module.Flat.projective_of_finitePresentation (R := Γ(X, ⊤)) (M := Γ(R, ⊤))
  have hmap (p : R ⟶ X) (r : R) :
      PrimeSpectrum.comap p.appTop.hom (R.toSpecΓ r) = X.toSpecΓ (p r) := by
    change (Spec.map p.appTop) (R.toSpecΓ r) = X.toSpecΓ (p r)
    rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply,
      ← _root_.AlgebraicGeometry.Scheme.toSpecΓ_naturality,
      _root_.AlgebraicGeometry.Scheme.Hom.comp_apply]
  rw [_root_.AlgebraicGeometry.Scheme.Hom.affineCoequalizerπ_def,
    _root_.AlgebraicGeometry.Scheme.Hom.comp_apply,
    _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, Spec.map_apply, Spec.map_apply]
  refine h.comap_subtype_eqLocus_eq_iff.trans ⟨fun ⟨q, hq₁, hq₂⟩ ↦ ?_, fun ⟨r, hr₁, hr₂⟩ ↦ ?_⟩
  · let q' : Spec Γ(R, ⊤) := q
    have hr₀ : R.toSpecΓ (R.isoSpec.inv q') = q := by
      change (R.isoSpec.inv ≫ R.isoSpec.hom) q' = q; rw [Iso.inv_hom_id]; rfl
    have heq₁ : X.toSpecΓ (p₁ (R.isoSpec.inv q')) = X.toSpecΓ x := by rw [← hmap p₁, hr₀]; exact hq₁
    have heq₂ : X.toSpecΓ (p₂ (R.isoSpec.inv q')) = X.toSpecΓ y := by rw [← hmap p₂, hr₀]; exact hq₂
    exact ⟨R.isoSpec.inv q',
      (_root_.AlgebraicGeometry.Scheme.isoSpec X).schemeIsoToHomeo.injective heq₁,
      (_root_.AlgebraicGeometry.Scheme.isoSpec X).schemeIsoToHomeo.injective heq₂⟩
  · exact ⟨R.toSpecΓ r, hr₁ ▸ hmap p₁ r, hr₂ ▸ hmap p₂ r⟩

private lemma prop_affineCoequalizerπ_iff (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] :
    P (p₁.affineCoequalizerπ p₂) ↔ P p₁ :=
  ⟨fun hπ ↦ MorphismProperty.of_isPullback (P := P)
      (p₁.isKernelPair_affineCoequalizerπ p₂).flip hπ,
    fun hp₁ ↦ MorphismProperty.of_isPullback_of_descendsAlong (P := P)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (p₁.isKernelPair_affineCoequalizerπ p₂)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hp₁⟩

/-- Faithfully flat descent for étaleness of `p₁.affineCoequalizerπ p₂`. -/
@[grind =] theorem etale_affineCoequalizerπ_iff :
    Etale (p₁.affineCoequalizerπ p₂) ↔ Etale p₁ := prop_affineCoequalizerπ_iff p₁ p₂ @Etale

/-- Faithfully flat descent for smoothness of `p₁.affineCoequalizerπ p₂`. -/
@[grind =] theorem smooth_affineCoequalizerπ_iff :
    Smooth (p₁.affineCoequalizerπ p₂) ↔ Smooth p₁ := prop_affineCoequalizerπ_iff p₁ p₂ @Smooth

/-- Faithfully flat descent for unramifiedness of `p₁.affineCoequalizerπ p₂`. -/
@[grind =] theorem unramified_affineCoequalizerπ_iff :
    TauCeti.AlgebraicGeometry.Unramified (p₁.affineCoequalizerπ p₂) ↔
      TauCeti.AlgebraicGeometry.Unramified p₁ :=
  prop_affineCoequalizerπ_iff p₁ p₂ @TauCeti.AlgebraicGeometry.Unramified

/-- Faithfully flat descent for formal unramifiedness of `p₁.affineCoequalizerπ p₂`. -/
@[grind =] theorem formallyUnramified_affineCoequalizerπ_iff :
    FormallyUnramified (p₁.affineCoequalizerπ p₂) ↔ FormallyUnramified p₁ :=
  prop_affineCoequalizerπ_iff p₁ p₂ @FormallyUnramified

/-- When `p₁` is étale, `yoneda.map (p₁.affineCoequalizerπ p₂)` is an étale atlas of `X / R`. -/
theorem etaleAtlas_yoneda_affineCoequalizerπ [Etale p₁] :
    TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map (p₁.affineCoequalizerπ p₂)) := by
  have : Etale (p₁.affineCoequalizerπ p₂) := (etale_affineCoequalizerπ_iff p₁ p₂).mpr ‹_›
  exact (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff _).mpr
    ⟨inferInstance, inferInstance⟩

end EffectiveQuotient
end Scheme.Hom
end PaperLib.AlgebraicGeometry

namespace PaperLib.RingHom.IsSpecEquivRel
section FlatBaseChange
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {t : A →+* B}
  (C' : Type u) [CommRing C'] [Algebra ((algebraMap A B).eqLocus t) C']

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Finiteness of `B` over `A` is preserved on `B' = A' ⊗[A] B` over `A' = C' ⊗[C] A`. -/
theorem finite_baseChange [Module.Finite A B] :
    Module.Finite (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) := inferInstance

/-- Projectivity of `B` over `A` is preserved on `B' = A' ⊗[A] B` over `A' = C' ⊗[C] A`. -/
theorem projective_baseChange [Module.Projective A B] :
    Module.Projective (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B) := inferInstance

/-- Cartesian square `Spec (C' ⊗[C] A) = Spec C' ×_{Spec C} Spec A` over `C = A^B`. -/
theorem isPullback_SpecMap_baseChange :
    IsPullback
      (Spec.map (CommRingCat.ofHom (algebraMap C' (C' ⊗[(algebraMap A B).eqLocus t] A))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A))))
      (Spec.map (CommRingCat.ofHom (algebraMap ((algebraMap A B).eqLocus t) C')))
      (Spec.map (CommRingCat.ofHom (algebraMap ((algebraMap A B).eqLocus t) A))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct ((algebraMap A B).eqLocus t) C' A)

end FlatBaseChange

section BaseChangeTarget
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (t : A →+* B) (C' : Type u) [CommRing C'] [Algebra ((algebraMap A B).eqLocus t) C']

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Explicit base-changed target ring homomorphism `t' : A' →+* B'` for `A' = C' ⊗[C] A` and
`B' = A' ⊗[A] B` over `C = (algebraMap A B).eqLocus t`, sending `c' ⊗ a` to `(c' ⊗ 1) ⊗ t(a)`. -/
noncomputable def baseChangeTarget :
    C' ⊗[(algebraMap A B).eqLocus t] A →+* (C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B :=
  let A' := C' ⊗[(algebraMap A B).eqLocus t] A
  let B' := A' ⊗[A] B
  Algebra.TensorProduct.liftRingHom
    ((algebraMap A' B').comp (algebraMap C' A')) ((algebraMap B B').comp t)
    (_root_.RingHom.ext fun c ↦ by
      have hc : t (algebraMap _ A c) = algebraMap A B (algebraMap _ A c) :=
        (_root_.RingHom.mem_eqLocus.mp c.2).symm
      simp only [_root_.RingHom.comp_apply, hc]
      rw [← IsScalarTower.algebraMap_apply _ C' A', IsScalarTower.algebraMap_apply _ A A',
        ← IsScalarTower.algebraMap_apply A A' B', IsScalarTower.algebraMap_apply A B B'])

/-- Action of `baseChangeTarget t C'` on a pure tensor `c' ⊗ₜ a`. -/
@[simp, grind =] theorem baseChangeTarget_tmul (c' : C') (a : A) :
    baseChangeTarget t C' (c' ⊗ₜ a) = (c' ⊗ₜ 1) ⊗ₜ t a := by
  simp [baseChangeTarget, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.right_algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Compatibility of `baseChangeTarget t C'` with the right `A`-algebra map. -/
@[simp] theorem baseChangeTarget_comp_algebraMap_right :
    (baseChangeTarget t C').comp (algebraMap A (C' ⊗[(algebraMap A B).eqLocus t] A)) =
      (algebraMap B ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).comp t := by
  ext a; simp [Algebra.TensorProduct.right_algebraMap_apply, ← Algebra.TensorProduct.one_def]

/-- Compatibility of `baseChangeTarget t C'` with the left `C'`-algebra map. -/
@[simp] theorem baseChangeTarget_comp_algebraMap_left :
    (baseChangeTarget t C').comp (algebraMap C' (C' ⊗[(algebraMap A B).eqLocus t] A)) =
      (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
        ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).comp
        (algebraMap C' (C' ⊗[(algebraMap A B).eqLocus t] A)) := by
  ext c'; simp [Algebra.TensorProduct.algebraMap_apply]

/-- For any flat `C`-algebra `C'` over `C = (algebraMap A B).eqLocus t`, `C' → A' = C' ⊗[C] A`
induces a ring equivalence onto the invariant subring of `A'` under `baseChangeTarget t C'`. -/
noncomputable def eqLocusBaseChangeEquiv [Module.Flat ((algebraMap A B).eqLocus t) C'] :
    C' ≃+* (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).eqLocus (baseChangeTarget t C') :=
  let A' := C' ⊗[(algebraMap A B).eqLocus t] A
  have hR' := _root_.RingHom.eqLocus_eq_range_of_isPushout
    (R := (algebraMap A B).eqLocus t) (R' := C')
    (A := A) (B := B) (A' := A') (B' := A' ⊗[A] B)
    ((algebraMap A B).eqLocus t).range_subtype.symm
    (baseChangeTarget_comp_algebraMap_right t C') (baseChangeTarget_comp_algebraMap_left t C')
  have hinj : Function.Injective (algebraMap C' A') :=
    Algebra.TensorProduct.includeLeft_injective (S := C') Subtype.val_injective
  (RingEquiv.ofBijective (algebraMap C' A').rangeRestrict ⟨fun _ _ hxy ↦
    hinj (congrArg Subtype.val hxy), (algebraMap C' A').rangeRestrict_surjective⟩).trans
    (RingEquiv.subringCongr hR'.symm)

/-- Underlying tensor of `eqLocusBaseChangeEquiv t C' c'` is `c' ⊗ₜ 1`. -/
@[simp, grind =] theorem coe_eqLocusBaseChangeEquiv_apply
    [Module.Flat ((algebraMap A B).eqLocus t) C'] (c' : C') :
    ((eqLocusBaseChangeEquiv t C' c' :
        (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
          ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).eqLocus (baseChangeTarget t C')) :
      C' ⊗[(algebraMap A B).eqLocus t] A) =
      algebraMap C' (C' ⊗[(algebraMap A B).eqLocus t] A) c' := by rfl

/-- Applying `algebraMap C' _` to `(eqLocusBaseChangeEquiv t C').symm x` recovers `x`. -/
theorem algebraMap_eqLocusBaseChangeEquiv_symm_apply
    [Module.Flat ((algebraMap A B).eqLocus t) C']
    (x : (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).eqLocus (baseChangeTarget t C')) :
    algebraMap C' (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((eqLocusBaseChangeEquiv t C').symm x) = (x : C' ⊗[(algebraMap A B).eqLocus t] A) := by
  rw [← coe_eqLocusBaseChangeEquiv_apply t C', RingEquiv.apply_symm_apply]

/-- Pure tensor form of `(eqLocusBaseChangeEquiv t C').symm x ⊗ₜ 1 = x`. -/
@[simp, grind =] theorem eqLocusBaseChangeEquiv_symm_tmul_one
    [Module.Flat ((algebraMap A B).eqLocus t) C']
    (x : (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).eqLocus (baseChangeTarget t C')) :
    ((eqLocusBaseChangeEquiv t C').symm x : C') ⊗ₜ[(algebraMap A B).eqLocus t] (1 : A) =
      (x : C' ⊗[(algebraMap A B).eqLocus t] A) := by
  simpa [Algebra.TensorProduct.algebraMap_apply] using
    algebraMap_eqLocusBaseChangeEquiv_symm_apply t C' x

/-- Scheme isomorphism identifying the flat base-changed affine quotient with `Spec C'`. -/
@[expose, simps] noncomputable def specEqLocusBaseChangeIso
    [Module.Flat ((algebraMap A B).eqLocus t) C'] :
    Spec (.of ((algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).eqLocus (baseChangeTarget t C'))) ≅
      Spec (.of C') where
  hom := Spec.map (CommRingCat.ofHom (eqLocusBaseChangeEquiv t C').toRingHom)
  inv := Spec.map (CommRingCat.ofHom (eqLocusBaseChangeEquiv t C').symm.toRingHom)
  hom_inv_id := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    RingEquiv.toRingHom_comp_symm_toRingHom, CommRingCat.ofHom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
    RingEquiv.symm_toRingHom_comp_toRingHom, CommRingCat.ofHom_id, Spec.map_id]

end BaseChangeTarget

section FlatBaseChangeEquivRel
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {t : A →+* B}

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Base change along `C → C'` over `C = (algebraMap A B).eqLocus t` preserves `IsSpecEquivRel`. -/
theorem isSpecEquivRel_baseChange (h : (algebraMap A B).IsSpecEquivRel t) (C' : Type u)
    [CommRing C'] [Algebra ((algebraMap A B).eqLocus t) C'] :
    (algebraMap (C' ⊗[(algebraMap A B).eqLocus t] A)
      ((C' ⊗[(algebraMap A B).eqLocus t] A) ⊗[A] B)).IsSpecEquivRel (baseChangeTarget t C') :=
  h.of_isPushout ((algebraMap A B).eqLocus t)
    (baseChangeTarget_comp_algebraMap_right t C') (baseChangeTarget_comp_algebraMap_left t C')

end FlatBaseChangeEquivRel
end PaperLib.RingHom.IsSpecEquivRel

namespace PaperLib.AlgebraicGeometry
private lemma isPullback_spec_tensor (C A : Type u) [CommRing C] [CommRing A] [Algebra C A] :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[C] A)))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[C] A ⊗[C] A).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap C A)))
      (Spec.map (CommRingCat.ofHom (algebraMap C A))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct C A A)

private lemma specMap_tensor_props (C A : Type u) [CommRing C] [CommRing A] [Algebra C A]
    [Module.Finite C A] [Module.Projective C A] :
    IsFinite (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[C] A))) ∧
    Flat (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[C] A))) ∧
    LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[C] A))) := by
  have : Module.FinitePresentation C A := Module.finitePresentation_of_projective C A
  have : Algebra.FinitePresentation C A := inferInstance
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap C A))) := by
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; infer_instance
  have hfl : Flat (Spec.map (CommRingCat.ofHom (algebraMap C A))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]; infer_instance
  have hlfp : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap C A))) := by
    rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finitePresentation_algebraMap]; infer_instance
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_spec_tensor C A).flip hfin,
    MorphismProperty.of_isPullback (P := @Flat) (isPullback_spec_tensor C A).flip hfl,
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (isPullback_spec_tensor C A).flip hlfp⟩

/-- Base ring `C = F_2[U]` of the purely inseparable degree-`2` cover `U ↦ T^2` over `ZMod 2`. -/
def FrobSquareBase : Type := Polynomial (ZMod 2)

/-- Commutative ring structure on `FrobSquareBase`. -/
noncomputable instance instCommRingFrobSquareBase : CommRing FrobSquareBase :=
  inferInstanceAs (CommRing (Polynomial (ZMod 2)))

/-- Nontriviality of `FrobSquareBase`. -/
instance instNontrivialFrobSquareBase : Nontrivial FrobSquareBase :=
  inferInstanceAs (Nontrivial (Polynomial (ZMod 2)))

/-- Canonical ring equivalence identifying `FrobSquareBase` with `Polynomial (ZMod 2)`. -/
noncomputable def frobSquareBaseEquiv : FrobSquareBase ≃+* Polynomial (ZMod 2) :=
  RingEquiv.refl (Polynomial (ZMod 2))

/-- Purely inseparable degree-`2` `FrobSquareBase`-algebra on `Polynomial (ZMod 2)` (`U ↦ T^2`). -/
noncomputable instance instAlgebraFrobSquareBase :
    Algebra FrobSquareBase (Polynomial (ZMod 2)) :=
  ((Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (ZMod 2))).toRingHom.comp
    frobSquareBaseEquiv.toRingHom).toAlgebra

/-- Evaluation of `algebraMap FrobSquareBase (Polynomial (ZMod 2))` via $X \mapsto X^2$. -/
theorem algebraMap_frobSquareBase_apply (p : FrobSquareBase) :
    algebraMap FrobSquareBase (Polynomial (ZMod 2)) p =
      Polynomial.aeval (Polynomial.X ^ 2 : Polynomial (ZMod 2)) (frobSquareBaseEquiv p) := by rfl

private lemma coeff_frobSquare (p : FrobSquareBase) (k : ℕ) :
    (algebraMap FrobSquareBase (Polynomial (ZMod 2)) p).coeff (2 * k) =
      (frobSquareBaseEquiv p).coeff k ∧
    (algebraMap FrobSquareBase (Polynomial (ZMod 2)) p).coeff (2 * k + 1) = 0 := by
  let q := frobSquareBaseEquiv p
  change (aeval (X ^ 2 : Polynomial (ZMod 2)) q).coeff (2 * k) = q.coeff k ∧
    (aeval (X ^ 2 : Polynomial (ZMod 2)) q).coeff (2 * k + 1) = 0
  induction q using Polynomial.induction_on' with
  | add _ _ hf hg => simp [map_add, hf.1, hf.2, hg.1, hg.2]
  | monomial n a =>
    rw [aeval_monomial, algebraMap_eq, ← pow_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow,
      coeff_X_pow, coeff_monomial]
    refine ⟨?_, by simp [show 2 * k + 1 ≠ 2 * n by omega]⟩
    by_cases hkn : n = k
    · subst hkn; simp
    · simp [hkn, show 2 * k ≠ 2 * n by omega]

/-- Explicit rank-`2` `FrobSquareBase`-basis `![1, X]` of `Polynomial (ZMod 2)` under `U ↦ T^2`. -/
noncomputable def frobSquareBasis :
    Module.Basis (Fin 2) FrobSquareBase (Polynomial (ZMod 2)) :=
  Module.Basis.mk (v := (![1, Polynomial.X] : Fin 2 → Polynomial (ZMod 2)))
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hg' : algebraMap FrobSquareBase (Polynomial (ZMod 2)) (g 0) +
          algebraMap FrobSquareBase (Polynomial (ZMod 2)) (g 1) * Polynomial.X = 0 := by
        simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
      fin_cases i <;> apply frobSquareBaseEquiv.injective <;> ext k
      · have hmul : (algebraMap FrobSquareBase (Polynomial (ZMod 2)) (g 1) * X).coeff (2 * k) =
            0 := by
          rcases k with _ | m
          · simp
          · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_mul_X,
              (coeff_frobSquare (g 1) m).2]
        simpa [coeff_add, hmul, (coeff_frobSquare (g 0) k).1] using
          congrArg (fun f ↦ f.coeff (2 * k)) hg'
      · simpa [coeff_add, coeff_mul_X, (coeff_frobSquare (g 0) k).2,
          (coeff_frobSquare (g 1) k).1] using congrArg (fun f ↦ f.coeff (2 * k + 1)) hg')
    (by
      intro f _; induction f using Polynomial.induction_on' with
      | add _ _ hp hq => exact Submodule.add_mem _ (hp Submodule.mem_top) (hq Submodule.mem_top)
      | monomial n a =>
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · rw [show Polynomial.monomial (2 * k) a =
              (frobSquareBaseEquiv.symm (Polynomial.monomial k a)) • (1 : Polynomial (ZMod 2)) by
            rw [Algebra.smul_def, mul_one, algebraMap_frobSquareBase_apply,
              RingEquiv.apply_symm_apply, aeval_monomial, algebraMap_eq, ← pow_mul,
              C_mul_X_pow_eq_monomial]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · rw [show Polynomial.monomial (2 * k + 1) a =
              (frobSquareBaseEquiv.symm (Polynomial.monomial k a)) • Polynomial.X by
            rw [Algebra.smul_def, algebraMap_frobSquareBase_apply, RingEquiv.apply_symm_apply,
              aeval_monomial, algebraMap_eq, ← pow_mul, mul_assoc, ← pow_succ,
              C_mul_X_pow_eq_monomial]]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The `0`-th basis element of `frobSquareBasis` is `1`. -/
@[simp] theorem frobSquareBasis_zero : frobSquareBasis 0 = 1 := by simp [frobSquareBasis]

/-- The `1`-st basis element of `frobSquareBasis` is `Polynomial.X`. -/
@[simp] theorem frobSquareBasis_one : frobSquareBasis 1 = Polynomial.X := by simp [frobSquareBasis]

/-- `Polynomial (ZMod 2)` is free over `FrobSquareBase`. -/
instance instModuleFreeFrobSquare : Module.Free FrobSquareBase (Polynomial (ZMod 2)) :=
  Module.Free.of_basis frobSquareBasis

/-- `Polynomial (ZMod 2)` is module-finite over `FrobSquareBase`. -/
instance instModuleFiniteFrobSquare : Module.Finite FrobSquareBase (Polynomial (ZMod 2)) :=
  Module.Finite.of_basis frobSquareBasis

/-- `Polynomial (ZMod 2)` is projective over `FrobSquareBase`. -/
instance instModuleProjectiveFrobSquare :
    Module.Projective FrobSquareBase (Polynomial (ZMod 2)) :=
  Module.Projective.of_basis frobSquareBasis

/-- `Polynomial (ZMod 2)` is faithfully flat over `FrobSquareBase`. -/
instance instModuleFaithfullyFlatFrobSquare :
    Module.FaithfullyFlat FrobSquareBase (Polynomial (ZMod 2)) := inferInstance

/-- First projection `Spec (A ⊗[C] A) ⟶ Spec A` of the inseparable witness over `ZMod 2`. -/
noncomputable def frobSquareFst :
    Spec (.of (Polynomial (ZMod 2) ⊗[FrobSquareBase] Polynomial (ZMod 2))) ⟶
      Spec (.of (Polynomial (ZMod 2))) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
    Polynomial (ZMod 2) →+* Polynomial (ZMod 2) ⊗[FrobSquareBase] Polynomial (ZMod 2)))

/-- Second projection `Spec (A ⊗[C] A) ⟶ Spec A` of the inseparable witness over `ZMod 2`. -/
noncomputable def frobSquareSnd :
    Spec (.of (Polynomial (ZMod 2) ⊗[FrobSquareBase] Polynomial (ZMod 2))) ⟶
      Spec (.of (Polynomial (ZMod 2))) :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    Polynomial (ZMod 2) →ₐ[FrobSquareBase]
      Polynomial (ZMod 2) ⊗[FrobSquareBase] Polynomial (ZMod 2)).toRingHom)

/-- Unfolding lemma for `frobSquareFst`. -/
theorem frobSquareFst_def :
    frobSquareFst = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      Polynomial (ZMod 2) →+* Polynomial (ZMod 2) ⊗[FrobSquareBase] Polynomial (ZMod 2))) := by rfl

/-- Unfolding lemma for `frobSquareSnd`. -/
theorem frobSquareSnd_def :
    frobSquareSnd = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      Polynomial (ZMod 2) →ₐ[FrobSquareBase]
        Polynomial (ZMod 2) ⊗[FrobSquareBase] Polynomial (ZMod 2)).toRingHom) := by rfl

/-- `(frobSquareFst, frobSquareSnd)` forms an internal equivalence relation in `Scheme`. -/
instance isEquivalenceRelation_frobSquare :
    IsEquivalenceRelation frobSquareFst frobSquareSnd :=
  isEquivalenceRelation_specMap_iff.mpr
    (RingHom.isSpecEquivRel_tensorProduct FrobSquareBase (Polynomial (ZMod 2)))

/-- `frobSquareFst` is finite. -/
instance isFinite_frobSquare_fst : IsFinite frobSquareFst :=
  (specMap_tensor_props FrobSquareBase (Polynomial (ZMod 2))).1

/-- `frobSquareFst` is flat. -/
instance flat_frobSquare_fst : Flat frobSquareFst :=
  (specMap_tensor_props FrobSquareBase (Polynomial (ZMod 2))).2.1

/-- `frobSquareFst` is locally of finite presentation. -/
instance locallyOfFinitePresentation_frobSquare_fst :
    LocallyOfFinitePresentation frobSquareFst :=
  (specMap_tensor_props FrobSquareBase (Polynomial (ZMod 2))).2.2

/-- `(frobSquareFst, frobSquareSnd)` over `ZMod 2` is universally effective. -/
theorem isUniversallyEffectiveEquivalenceRelation_frobSquare :
    IsUniversallyEffectiveEquivalenceRelation frobSquareFst frobSquareSnd :=
  Scheme.Hom.isUniversallyEffectiveEquivalenceRelation_of_isAffine frobSquareFst frobSquareSnd

private noncomputable def isColimitSpecFrobSquare :
    IsColimit (Cofork.ofπ
      (Spec.map (CommRingCat.ofHom (algebraMap FrobSquareBase (Polynomial (ZMod 2)))))
      (isPullback_spec_tensor FrobSquareBase (Polynomial (ZMod 2))).w) := by
  have : Module.FinitePresentation FrobSquareBase (Polynomial (ZMod 2)) :=
    Module.finitePresentation_of_projective _ _
  have : Algebra.FinitePresentation FrobSquareBase (Polynomial (ZMod 2)) := inferInstance
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap FrobSquareBase (Polynomial (ZMod 2))))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]; infer_instance
  have : Surjective
      (Spec.map (CommRingCat.ofHom (algebraMap FrobSquareBase (Polynomial (ZMod 2))))) :=
    ((flat_and_surjective_SpecMap_iff _).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  have : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap FrobSquareBase (Polynomial (ZMod 2))))) := by
    rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom,
      RingHom.finitePresentation_algebraMap]; infer_instance
  exact (EffectiveEpi.getStruct _).isColimitCoforkOfIsPullback
    (isPullback_spec_tensor FrobSquareBase (Polynomial (ZMod 2)))

/-- `frobSquareFst.affineCoequalizer frobSquareSnd` is isomorphic to `Spec FrobSquareBase`. -/
noncomputable def frobSquareAffineCoequalizerIso :
    frobSquareFst.affineCoequalizer frobSquareSnd ≅ Spec (.of FrobSquareBase) :=
  (frobSquareFst.isColimitAffineCoequalizerCofork frobSquareSnd).coconePointUniqueUpToIso
    isColimitSpecFrobSquare

/-- Compatibility of `frobSquareAffineCoequalizerIso` with the Frobenius-square quotient map. -/
@[reassoc (attr := simp)] theorem frobSquare_affineCoequalizerπ_comp_iso_hom :
    frobSquareFst.affineCoequalizerπ frobSquareSnd ≫ frobSquareAffineCoequalizerIso.hom =
      Spec.map (CommRingCat.ofHom (algebraMap FrobSquareBase (Polynomial (ZMod 2)))) :=
  (frobSquareFst.isColimitAffineCoequalizerCofork frobSquareSnd).comp_coconePointUniqueUpToIso_hom
    isColimitSpecFrobSquare WalkingParallelPair.one

private noncomputable def frobDerivation :
    Derivation FrobSquareBase (Polynomial (ZMod 2)) (Polynomial (ZMod 2)) where
  toLinearMap :=
    { toFun := Polynomial.derivative, map_add' := map_add _
      map_smul' c f := by
        change derivative (algebraMap FrobSquareBase (Polynomial (ZMod 2)) c * f) =
          algebraMap FrobSquareBase (Polynomial (ZMod 2)) c * derivative f
        have hcd : derivative (algebraMap FrobSquareBase (Polynomial (ZMod 2)) c) = 0 := by
          let q := frobSquareBaseEquiv c
          change derivative (aeval (X ^ 2 : Polynomial (ZMod 2)) q) = 0
          induction q using Polynomial.induction_on' with
          | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
          | monomial n a =>
            rw [aeval_monomial, algebraMap_eq, ← pow_mul, derivative_mul, derivative_C,
              zero_mul, zero_add, derivative_X_pow]
            push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
        rw [derivative_mul, hcd, zero_mul, zero_add] }
  map_one_eq_zero' := derivative_one
  leibniz' f g := by
    change derivative (f * g) = f * derivative g + g * derivative f; rw [derivative_mul]; ring

/-- Negative witness: `frobSquareFst.affineCoequalizerπ frobSquareSnd` is not étale. -/
theorem not_etale_frobSquare_affineCoequalizerπ :
    ¬ Etale (frobSquareFst.affineCoequalizerπ frobSquareSnd) := by
  intro het
  have : MorphismProperty.RespectsIso @Etale.{0} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hetSpec : Etale
      (Spec.map (CommRingCat.ofHom (algebraMap FrobSquareBase (Polynomial (ZMod 2))))) := by
    rwa [← frobSquare_affineCoequalizerπ_comp_iso_hom,
      MorphismProperty.cancel_right_of_respectsIso (P := @Etale)]
  have hfuSpec : FormallyUnramified
      (Spec.map (CommRingCat.ofHom (algebraMap FrobSquareBase (Polynomial (ZMod 2))))) :=
    inferInstance
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
    RingHom.formallyUnramified_algebraMap] at hfuSpec
  have hsub : Subsingleton
      (Derivation FrobSquareBase (Polynomial (ZMod 2)) (Polynomial (ZMod 2))) :=
    (KaehlerDifferential.linearMapEquivDerivation FrobSquareBase
      (Polynomial (ZMod 2))).symm.toEquiv.subsingleton
  have hX : frobDerivation Polynomial.X = 0 := congr($(Subsingleton.elim frobDerivation 0) _)
  change derivative (X : Polynomial (ZMod 2)) = 0 at hX; simp at hX

private lemma algHom_frobSquare_eq_id
    (σ : Polynomial (ZMod 2) →ₐ[FrobSquareBase] Polynomial (ZMod 2)) :
    σ = AlgHom.id FrobSquareBase (Polynomial (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero (Polynomial (ZMod 2)) 2
  have hX2 : (σ Polynomial.X - Polynomial.X) ^ 2 = 0 := by
    have hcomm := σ.commutes (frobSquareBaseEquiv.symm Polynomial.X)
    simp only [algebraMap_frobSquareBase_apply, RingEquiv.apply_symm_apply, aeval_X] at hcomm
    calc (σ Polynomial.X - Polynomial.X) ^ 2
      _ = (σ Polynomial.X) ^ 2 - 2 * σ Polynomial.X * Polynomial.X + Polynomial.X ^ 2 := by ring
      _ = Polynomial.X ^ 2 - 0 * σ Polynomial.X * Polynomial.X + Polynomial.X ^ 2 := by
        rw [← map_pow σ Polynomial.X 2, hcomm, h2]
      _ = 2 * Polynomial.X ^ 2 := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hX : σ Polynomial.X = Polynomial.X := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hX2)
  ext f
  have hZMod (c : ZMod 2) : σ (Polynomial.C c) = Polynomial.C c := by
    simpa [algebraMap_frobSquareBase_apply] using
      σ.commutes (frobSquareBaseEquiv.symm (Polynomial.C c))
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hZMod, hX, AlgHom.id_apply]

/-- Every `FrobSquareBase`-algebra automorphism of `Polynomial (ZMod 2)` is the identity. -/
instance subsingleton_frobSquare_algEquiv :
    Subsingleton (Polynomial (ZMod 2) ≃ₐ[FrobSquareBase] Polynomial (ZMod 2)) :=
  ⟨fun e₁ e₂ ↦ AlgEquiv.coe_toAlgHom_injective
    ((algHom_frobSquare_eq_id e₁.toAlgHom).trans (algHom_frobSquare_eq_id e₂.toAlgHom).symm)⟩

/-- For every group `G` acting on `Polynomial (ZMod 2)` by `FrobSquareBase`-algebra automorphisms,
`FixedPoints.subring (Polynomial (ZMod 2)) G = ⊤`. -/
theorem fixedPoints_frobSquare_eq_top (G : Type*) [Group G]
    [MulSemiringAction G (Polynomial (ZMod 2))]
    [SMulCommClass G FrobSquareBase (Polynomial (ZMod 2))] :
    FixedPoints.subring (Polynomial (ZMod 2)) G = ⊤ := by
  rw [eq_top_iff]; intro f _ g
  exact congr($(algHom_frobSquare_eq_id
    (MulSemiringAction.toAlgHom FrobSquareBase (Polynomial (ZMod 2)) g)) f)

/-- `Polynomial.X` does not lie in `Set.range (algebraMap FrobSquareBase (Polynomial (ZMod 2)))`. -/
theorem X_notMem_range_algebraMap_frobSquareBase :
    (Polynomial.X : Polynomial (ZMod 2)) ∉
      Set.range (algebraMap FrobSquareBase (Polynomial (ZMod 2))) := by
  rintro ⟨p, hp⟩; have h1 := (coeff_frobSquare p 0).2; rw [hp] at h1; simp at h1

/-- `(algebraMap FrobSquareBase (Polynomial (ZMod 2))).range` is a proper subring of
`Polynomial (ZMod 2)`, ruling out any group-quotient realization over `FrobSquareBase`. -/
theorem range_algebraMap_frobSquareBase_ne_top :
    (algebraMap FrobSquareBase (Polynomial (ZMod 2))).range ≠ ⊤ := fun htop ↦
  X_notMem_range_algebraMap_frobSquareBase (by
    change Polynomial.X ∈ (algebraMap FrobSquareBase (Polynomial (ZMod 2))).range
    rw [htop]; trivial)

/-- First projection `Spec ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) ⟶ Spec (ℚ × ℚ)` of the split étale witness. -/
noncomputable def ratProdFst :
    Spec (.of ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) ⟶ Spec (.of (ℚ × ℚ)) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : (ℚ × ℚ) →+* (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)))

/-- Second projection `Spec ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) ⟶ Spec (ℚ × ℚ)` of the split étale witness. -/
noncomputable def ratProdSnd :
    Spec (.of ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) ⟶ Spec (.of (ℚ × ℚ)) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)).toRingHom)

/-- Unfolding lemma for `ratProdFst`. -/
theorem ratProdFst_def :
    ratProdFst = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom : (ℚ × ℚ) →+* (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))) := by rfl

/-- Unfolding lemma for `ratProdSnd`. -/
theorem ratProdSnd_def :
    ratProdSnd = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (ℚ × ℚ) →ₐ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)).toRingHom) := by rfl

/-- `(ratProdFst, ratProdSnd)` forms an internal equivalence relation in `Scheme`. -/
instance isEquivalenceRelation_ratProd : IsEquivalenceRelation ratProdFst ratProdSnd :=
  isEquivalenceRelation_specMap_iff.mpr (RingHom.isSpecEquivRel_tensorProduct ℚ (ℚ × ℚ))

/-- `ratProdFst` is finite. -/
instance isFinite_ratProd_fst : IsFinite ratProdFst := (specMap_tensor_props ℚ (ℚ × ℚ)).1

/-- `ratProdFst` is flat. -/
instance flat_ratProd_fst : Flat ratProdFst := (specMap_tensor_props ℚ (ℚ × ℚ)).2.1

/-- `ratProdFst` is locally of finite presentation. -/
instance locallyOfFinitePresentation_ratProd_fst : LocallyOfFinitePresentation ratProdFst :=
  (specMap_tensor_props ℚ (ℚ × ℚ)).2.2

/-- Positive witness: `(ratProdFst, ratProdSnd)` on `Spec (ℚ × ℚ)` is universally effective. -/
theorem isUniversallyEffectiveEquivalenceRelation_ratProd :
    IsUniversallyEffectiveEquivalenceRelation ratProdFst ratProdSnd :=
  Scheme.Hom.isUniversallyEffectiveEquivalenceRelation_of_isAffine ratProdFst ratProdSnd

/-- Positive witness: the quotient projection of `(ratProdFst, ratProdSnd)` is étale. -/
theorem etale_ratProd_affineCoequalizerπ :
    Etale (ratProdFst.affineCoequalizerπ ratProdSnd) := by
  rw [Scheme.Hom.etale_affineCoequalizerπ_iff]
  exact MorphismProperty.of_isPullback (P := @Etale) (isPullback_spec_tensor ℚ (ℚ × ℚ)).flip
    (by rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
          RingHom.etale_algebraMap]; infer_instance)

end PaperLib.AlgebraicGeometry
