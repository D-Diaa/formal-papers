module

public import PaperLib.AlgebraicGeometry.WeilRestriction.Existence
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Permanence Properties and Universally Injective Bases for Weil Restrictions

This module establishes the Bosch–Lütkebohmert–Raynaud permanence properties for
scheme-theoretic Weil restrictions along finite, flat, locally finitely presented morphisms
`g : S' ⟶ S`: separatedness (`isSeparated_weilRestriction`), local finite type under finite-subset
affine containment (`locallyOfFiniteType_weilRestriction`) and for quasi-projective schemes
(`locallyOfFiniteType_weilRestriction_of_isQuasiProjective`), and unconditional representability,
local finite type, quasi-compactness, and Noetherianity over universally injective (and in
particular universal-homeomorphism or dual-number thickening) bases.

## Main declarations

* `AlgebraicGeometry.isSeparated_weilRestriction`,
  `AlgebraicGeometry.isSeparated_weilRestriction_of_isLocallyNoetherian`
* `AlgebraicGeometry.locallyOfFiniteType_weilRestriction`,
  `AlgebraicGeometry.locallyOfFiniteType_weilRestriction_of_isQuasiProjective`,
  `AlgebraicGeometry.locallyOfFiniteType_weilRestriction_of_isLocallyNoetherian`,
  `AlgebraicGeometry.isLocallyNoetherian_weilRestriction`,
  `AlgebraicGeometry.isLocallyNoetherian_weilRestriction_of_isQuasiProjective`
* `AlgebraicGeometry.hasWeilRestriction_of_universallyInjective`,
  `AlgebraicGeometry.locallyOfFiniteType_weilRestriction_of_universallyInjective`,
  `AlgebraicGeometry.quasiCompact_weilRestriction_of_universallyInjective`,
  `AlgebraicGeometry.isNoetherian_weilRestriction_of_universallyInjective`
* `AlgebraicGeometry.hasWeilRestriction_of_isUniversalHomeomorphism`,
  `AlgebraicGeometry.locallyOfFiniteType_weilRestriction_of_isUniversalHomeomorphism`,
  `AlgebraicGeometry.quasiCompact_weilRestriction_of_isUniversalHomeomorphism`,
  `AlgebraicGeometry.isNoetherian_weilRestriction_of_isUniversalHomeomorphism`
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### 1. Permanence of Separatedness -/

section Separatedness

/-- **Permanence of separatedness under Weil restriction (BLR §7.6, Proposition 5(b)).**
If `X'` is separated over `S'` and `g : S' ⟶ S` is finite, flat, and locally of finite
presentation, then `weilRestriction g X'` is separated over `S` whenever it exists. -/
instance isSeparated_weilRestriction {S' S : Scheme.{u}} (g : S' ⟶ S) [IsFinite g] [Flat g]
    [LocallyOfFinitePresentation g] (X' : Scheme.{u}) [X'.Over S'] [IsSeparated (X' ↘ S')]
    [HasWeilRestriction g X'] :
    IsSeparated (weilRestriction g X' ↘ S) := by
  let W := weilRestriction g X'
  let p : X' ⟶ S' := X' ↘ S'
  let XX' := pullback p p
  let _ : XX'.Over S' := ⟨pullback.fst p p ≫ p⟩
  have _ : (pullback.fst p p).IsOver S' := ⟨rfl⟩
  have _ : (pullback.snd p p).IsOver S' := ⟨pullback.condition.symm⟩
  have _ : HasWeilRestriction g XX' := hasWeilRestriction_pullback g p p
  have _ : (pullback.diagonal p).IsOver S' := ⟨by
    change pullback.diagonal p ≫ pullback.fst p p ≫ p = p
    rw [pullback.diagonal_fst_assoc]⟩
  have _ : IsClosedImmersion (weilRestrictionMap g (pullback.diagonal p)) :=
    isClosedImmersion_weilRestrictionMap g (pullback.diagonal p)
  let m : W ⟶ weilRestriction g S' := weilRestrictionMap g p
  let e₁ : weilRestriction g XX' ≅ pullback m m := weilRestrictionPullbackIso g p p
  let e₂ : pullback m m ≅ pullback (W ↘ S) (W ↘ S) :=
    { hom := pullback.lift (pullback.fst m m) (pullback.snd m m) (by
        rw [← comp_over m S, ← Category.assoc, pullback.condition, Category.assoc])
      inv := pullback.lift (pullback.fst (W ↘ S) (W ↘ S)) (pullback.snd (W ↘ S) (W ↘ S)) (by
        rw [← cancel_mono (weilRestriction g S' ↘ S), Category.assoc, Category.assoc,
          comp_over m S, pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let e : weilRestriction g XX' ≅ pullback (W ↘ S) (W ↘ S) := e₁ ≪≫ e₂
  have hmap_eq : ∀ {f₁ f₂ : X' ⟶ X'} [f₁.IsOver S'] [f₂.IsOver S'],
      f₁ = f₂ → weilRestrictionMap g f₁ = weilRestrictionMap g f₂ := by
    intro f₁ f₂ _ _ h; subst h; rfl
  have hdiag :
      weilRestrictionMap g (pullback.diagonal p) ≫ e.hom = pullback.diagonal (W ↘ S) := by
    apply pullback.hom_ext
    · dsimp [e, e₂]
      rw [Category.assoc, Category.assoc e₁.hom, pullback.lift_fst]
      have h1 := weilRestrictionPullbackIso_hom_fst g p p
      dsimp only [e₁, m] at h1 ⊢
      rw [h1, ← weilRestrictionMap_comp, hmap_eq (pullback.diagonal_fst p), weilRestrictionMap_id]
      exact (pullback.diagonal_fst (W ↘ S)).symm
    · dsimp [e, e₂]
      rw [Category.assoc, Category.assoc e₁.hom, pullback.lift_snd]
      have h2 := weilRestrictionPullbackIso_hom_snd g p p
      dsimp only [e₁, m] at h2 ⊢
      rw [h2, ← weilRestrictionMap_comp, hmap_eq (pullback.diagonal_snd p), weilRestrictionMap_id]
      exact (pullback.diagonal_snd (W ↘ S)).symm
  constructor
  rw [← hdiag]
  infer_instance

/-- **Noetherian convenience corollary for separatedness of Weil restrictions.** -/
theorem isSeparated_weilRestriction_of_isLocallyNoetherian {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsLocallyNoetherian S] [IsFinite g] [Flat g] (X' : Scheme.{u}) [X'.Over S']
    [IsSeparated (X' ↘ S')] [HasWeilRestriction g X'] :
    IsSeparated (weilRestriction g X' ↘ S) :=
  inferInstance

end Separatedness

/-! ### 2. Permanence of Local Finite Type -/

section LocallyOfFiniteType

private theorem locallyOfFiniteType_weilRestriction_affineOpen_spec {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    {X' : Scheme.{u}} [X'.Over (Spec (.of B))] [LocallyOfFiniteType (X' ↘ Spec (.of B))]
    (U' : X'.affineOpens)
    [HasWeilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (U'.1 : Scheme.{u})] :
    LocallyOfFiniteType
      (weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) (U'.1 : Scheme.{u}) ↘
        Spec (.of A)) := by
  let gB := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let C : Type u := Γ(X', U'.1)
  let eU : (U'.1 : Scheme.{u}) ≅ Spec (.of C) :=
    U'.2.isoSpec ≪≫ Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X', U'.1))).op
  obtain ⟨θ, hθ⟩ := Spec.map_surjective (eU.inv ≫ ((U'.1 : Scheme.{u}) ↘ Spec (.of B)))
  let _ : Algebra B C := θ.hom.toAlgebra
  have hθeq : CommRingCat.ofHom (algebraMap B C) = θ := CommRingCat.hom_ext rfl
  have hlft_θ : LocallyOfFiniteType (Spec.map θ) := by
    rw [hθ]
    have _ : LocallyOfFiniteType ((U'.1 : Scheme.{u}) ↘ Spec (.of B)) :=
      inferInstanceAs (LocallyOfFiniteType (U'.1.ι ≫ (X' ↘ Spec (.of B))))
    infer_instance
  have hft_B : RingHom.FiniteType θ.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hlft_θ
  have _ : Algebra.FiniteType B C := RingHom.finiteType_algebraMap.1 hft_B
  have _ : Algebra.FiniteType A (GeneralWeilRestriction A B C) := inferInstance
  have hft_A : RingHom.FiniteType (algebraMap A (GeneralWeilRestriction A B C)) :=
    RingHom.finiteType_algebraMap.2 inferInstance
  have hlft_Spec :
      LocallyOfFiniteType (Spec (.of (GeneralWeilRestriction A B C)) ↘ Spec (.of A)) := by
    rw [specOverSpec_over]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hft_A
  have heU_over : (eU.hom ≫ (Spec (.of C) ↘ Spec (.of B))) =
      ((U'.1 : Scheme.{u}) ↘ Spec (.of B)) := by
    rw [specOverSpec_over, hθeq, hθ, Iso.hom_inv_id_assoc]
  let eArr : weilRestriction gB (U'.1 : Scheme.{u}) ≅ weilRestriction gB (Spec (.of C)) :=
    weilRestrictionArrowIso gB gB (Iso.refl _) (Iso.refl _) (by simp)
      (U'.1 : Scheme.{u}) (Spec (.of C)) eU (by rw [heU_over, Iso.refl_hom, Category.comp_id])
  let eSpec := weilRestrictionSpecIso A B C
  have hover :
      (eArr.hom ≫ eSpec.hom) ≫ (Spec (.of (GeneralWeilRestriction A B C)) ↘ Spec (.of A)) =
        (weilRestriction gB (U'.1 : Scheme.{u}) ↘ Spec (.of A)) := by
    rw [Category.assoc, weilRestrictionSpecIso_hom_over,
      weilRestrictionArrowIso_hom_over gB gB (Iso.refl _) (Iso.refl _) (by simp)
        (U'.1 : Scheme.{u}) (Spec (.of C)) eU (by rw [heU_over, Iso.refl_hom, Category.comp_id]),
      Iso.refl_hom, Category.comp_id]
  rw [← hover]
  infer_instance

private theorem locallyOfFiniteType_weilRestriction_spec_of_openLocus_cover {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]
    {X' : Scheme.{u}} [X'.Over (Spec (.of B))] [LocallyOfFiniteType (X' ↘ Spec (.of B))]
    [HasWeilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) X']
    {ι : Type*} (U' : ι → X'.affineOpens)
    (hcov : ∀ w : weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) X', ∃ i : ι,
      w ∈ @weilRestrictionOpenLocus _ _ (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (by
          have _ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
            (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
          infer_instance)
        ((U' i).1 : Scheme.{u}) X' _
        (U' i).1.ι inferInstance
        ((weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) X').asOver (Spec (.of A)))
        (weilRestrictionCounitSection (Spec.map (CommRingCat.ofHom (algebraMap A B))) X')) :
    LocallyOfFiniteType
      (weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) X' ↘ Spec (.of A)) := by
  let gB := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have _ : IsFinite gB := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let _ (i : ι) : ((U' i).1 : Scheme.{u}).Over (Spec (.of B)) :=
    ⟨(U' i).1.ι ≫ (X' ↘ Spec (.of B))⟩
  have _ (i : ι) : (U' i).1.ι.IsOver (Spec (.of B)) := ⟨rfl⟩
  have _ (i : ι) : HasWeilRestriction gB ((U' i).1 : Scheme.{u}) :=
    hasWeilRestriction_affineOpen_spec (U' i)
  have htop : (⨆ i : ι, (weilRestrictionMap gB (U' i).1.ι).opensRange) = ⊤ :=
    weilRestriction_iSup_opensRange_eq_top_of_openLocus_cover gB (fun i ↦ (U' i).1) hcov
  have hV_aff (i : ι) : IsAffineOpen (weilRestrictionMap gB (U' i).1.ι).opensRange := by
    let m := weilRestrictionMap gB (U' i).1.ι
    let C : Type u := Γ(X', (U' i).1)
    let eU : ((U' i).1 : Scheme.{u}) ≅ Spec (.of C) :=
      (U' i).2.isoSpec ≪≫
        Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X', (U' i).1))).op
    obtain ⟨θ, hθ⟩ :=
      Spec.map_surjective (eU.inv ≫ (((U' i).1 : Scheme.{u}) ↘ Spec (.of B)))
    let _ : Algebra B C := θ.hom.toAlgebra
    have hθeq : CommRingCat.ofHom (algebraMap B C) = θ := CommRingCat.hom_ext rfl
    have heU_over : (eU.hom ≫ (Spec (.of C) ↘ Spec (.of B))) =
        (((U' i).1 : Scheme.{u}) ↘ Spec (.of B)) := by
      rw [specOverSpec_over, hθeq, hθ, Iso.hom_inv_id_assoc]
    let eArr : weilRestriction gB ((U' i).1 : Scheme.{u}) ≅ weilRestriction gB (Spec (.of C)) :=
      weilRestrictionArrowIso gB gB (Iso.refl _) (Iso.refl _) (by simp)
        ((U' i).1 : Scheme.{u}) (Spec (.of C)) eU
        (by rw [heU_over, Iso.refl_hom, Category.comp_id])
    let eSpec := weilRestrictionSpecIso A B C
    have _ : IsAffine (weilRestriction gB ((U' i).1 : Scheme.{u})) :=
      .of_isIso (eArr ≪≫ eSpec).hom
    exact isAffineOpen_opensRange m
  let V : ι → (weilRestriction gB X').affineOpens := fun i ↦ ⟨_, hV_aff i⟩
  rw [@IsZariskiLocalAtSource.iff_of_iSup_eq_top (@LocallyOfFiniteType.{u})
    (@HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ inferInstance)
    _ _ _ _ (fun i ↦ (V i).1) htop]
  intro i
  let m := weilRestrictionMap gB (U' i).1.ι
  let eRange : weilRestriction gB ((U' i).1 : Scheme.{u}) ≅ (V i).1 :=
    IsOpenImmersion.isoOfRangeEq m (V i).1.ι (by simp [V, m])
  have hfac : (V i).1.ι ≫ (weilRestriction gB X' ↘ Spec (.of A)) =
      eRange.inv ≫ (weilRestriction gB ((U' i).1 : Scheme.{u}) ↘ Spec (.of A)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact comp_over m (Spec (.of A))
  have _ : LocallyOfFiniteType (weilRestriction gB ((U' i).1 : Scheme.{u}) ↘ Spec (.of A)) :=
    @locallyOfFiniteType_weilRestriction_affineOpen_spec A B _ _ _ _ _ X' _ _ (U' i)
      (‹∀ j : ι, HasWeilRestriction gB ((U' j).1 : Scheme.{u})› i)
  rw [hfac]
  exact locallyOfFiniteType_comp _ _

private lemma exists_affineBaseSpec {S' S : Scheme.{u}} (g : S' ⟶ S) [IsFinite g] [Flat g]
    [LocallyOfFinitePresentation g] (V : S.affineOpens) :
    ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B)
      (_ : Module.Finite A B) (_ : Module.Projective A B)
      (_ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))))
      (_ : Flat (Spec.map (CommRingCat.ofHom (algebraMap A B))))
      (_ : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap A B))))
      (eV : (V.1 : Scheme.{u}) ≅ Spec (.of A))
      (eS' : pullback g V.1.ι ≅ Spec (.of B)),
      Spec.map (CommRingCat.ofHom (algebraMap A B)) =
        eS'.inv ≫ pullback.snd g V.1.ι ≫ eV.hom := by
  let A : Type u := Γ(S, V.1)
  let eV : (V.1 : Scheme.{u}) ≅ Spec (.of A) :=
    V.2.isoSpec ≪≫ Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(S, V.1))).op
  let gV : pullback g V.1.ι ⟶ (V.1 : Scheme.{u}) := pullback.snd g V.1.ι
  let gSpec := gV ≫ eV.hom
  have _ : IsAffine (pullback g V.1.ι) := isAffine_of_isAffineHom gSpec
  let B : Type u := Γ(pullback g V.1.ι, ⊤)
  let eS' : pullback g V.1.ι ≅ Spec (.of B) :=
    (pullback g V.1.ι).isoSpec ≪≫
      Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(pullback g V.1.ι, ⊤))).op
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (eS'.inv ≫ gSpec)
  let _ : Algebra A B := ψ.hom.toAlgebra
  have hψeq : CommRingCat.ofHom (algebraMap A B) = ψ := CommRingCat.hom_ext rfl
  let gB : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hgB_eq : gB = eS'.inv ≫ gV ≫ eV.hom := by dsimp [gB, gSpec]; rw [hψeq, hψ]
  have _ : IsFinite gB := by rw [hgB_eq]; infer_instance
  have _ : Flat gB := by rw [hgB_eq]; infer_instance
  have _ : LocallyOfFinitePresentation gB := by rw [hgB_eq]; infer_instance
  have _ : Module.Finite A B := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp ‹_›)
  have _ : Algebra.FinitePresentation A B := RingHom.finitePresentation_algebraMap.mp
    ((LocallyOfFinitePresentation.SpecMap_iff _).mp ‹_›)
  have _ : Module.Flat A B :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp ‹_›)
  have _ : Module.FinitePresentation A B := .of_finite_of_finitePresentation A B
  have _ : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  exact ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, eV, eS', hgB_eq⟩

private theorem locallyOfFiniteType_weilRestriction_of_affineBase_cov {S' S : Scheme.{u}}
    (g : S' ⟶ S) [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (X' : Scheme.{u}) [X'.Over S'] [LocallyOfFiniteType (X' ↘ S')] [HasWeilRestriction g X']
    (hAffCov : ∀ (V : S.affineOpens) {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
      [Module.Finite A B] [Module.Projective A B]
      (eV : (V.1 : Scheme.{u}) ≅ Spec (.of A))
      (eS' : pullback g V.1.ι ≅ Spec (.of B))
      (_hgB : Spec.map (CommRingCat.ofHom (algebraMap A B)) =
        eS'.inv ≫ pullback.snd g V.1.ι ≫ eV.hom)
      (X'B : Scheme.{u}) [X'B.Over (Spec (.of B))]
      (_ : LocallyOfFiniteType (X'B ↘ Spec (.of B)))
      (eX : X'B ≅ pullback (X' ↘ S') (pullback.fst g V.1.ι))
      (_ : (X'B ↘ Spec (.of B)) =
        eX.hom ≫ pullback.snd (X' ↘ S') (pullback.fst g V.1.ι) ≫ eS'.hom),
      @HasWeilRestriction _ _ (Spec.map (CommRingCat.ofHom (algebraMap A B))) X'B _ ∧
        ∀ [HasWeilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) X'B],
          LocallyOfFiniteType
            (weilRestriction (Spec.map (CommRingCat.ofHom (algebraMap A B))) X'B ↘
              Spec (.of A))) :
    LocallyOfFiniteType (weilRestriction g X' ↘ S) := by
  let 𝒰 : S.OpenCover :=
    S.openCoverOfIsOpenCover (fun V : S.affineOpens ↦ V.1) (iSup_affineOpens_eq_top S)
  rw [@IsZariskiLocalAtTarget.iff_of_openCover (@LocallyOfFiniteType.{u})
    (@HasRingHomProperty.instIsZariskiLocalAtTarget (@LocallyOfFiniteType.{u}) _ inferInstance)
    _ _ _ 𝒰]
  intro V'
  let V : S.affineOpens := V'
  obtain ⟨A, B, _, _, _, _, _, _, _, _, eV, eS', hgB_eq⟩ := exists_affineBaseSpec g V
  let gV : pullback g V.1.ι ⟶ (V.1 : Scheme.{u}) := pullback.snd g V.1.ι
  let gB : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hgB_eq : gB = eS'.inv ≫ gV ≫ eV.hom := hgB_eq
  let X'V := pullback (X' ↘ S') (pullback.fst g V.1.ι)
  let _ : X'V.Over (Spec (.of B)) := ⟨(X'V ↘ pullback g V.1.ι) ≫ eS'.hom⟩
  have _ : LocallyOfFiniteType (X'V ↘ pullback g V.1.ι) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (X' ↘ S') (pullback.fst g V.1.ι)))
  have _ : LocallyOfFiniteType (X'V ↘ Spec (.of B)) := locallyOfFiniteType_comp _ _
  obtain ⟨hWR_B, hLFT_B⟩ := hAffCov V eV eS' hgB_eq X'V inferInstance (Iso.refl X'V)
    (by rw [Iso.refl_hom, Category.id_comp]; rfl)
  have _ : HasWeilRestriction gB X'V := hWR_B
  have _ : LocallyOfFiniteType (weilRestriction gB X'V ↘ Spec (.of A)) := hLFT_B
  have _ : HasWeilRestriction gV X'V := hasWeilRestriction_baseChange g V.1.ι X'
  let eBC : weilRestriction gV X'V ≅ pullback (weilRestriction g X' ↘ S) V.1.ι :=
    weilRestrictionBaseChangeIso g V.1.ι X'
  let eArr : weilRestriction gV X'V ≅ weilRestriction gB X'V :=
    weilRestrictionArrowIso gV gB eS' eV (by rw [hgB_eq, Iso.hom_inv_id_assoc])
      X'V X'V (Iso.refl X'V) (by rw [Iso.refl_hom, Category.id_comp]; rfl)
  have hLFT_V : LocallyOfFiniteType (weilRestriction gV X'V ↘ (V.1 : Scheme.{u})) := by
    have heq : (weilRestriction gV X'V ↘ (V.1 : Scheme.{u})) =
        eArr.hom ≫ (weilRestriction gB X'V ↘ Spec (.of A)) ≫ eV.inv := by
      rw [← Category.assoc, weilRestrictionArrowIso_hom_over gV gB eS' eV
          (by rw [hgB_eq, Iso.hom_inv_id_assoc]) X'V X'V (Iso.refl X'V)
          (by rw [Iso.refl_hom, Category.id_comp]; rfl),
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq]
    have _ : LocallyOfFiniteType ((weilRestriction gB X'V ↘ Spec (.of A)) ≫ eV.inv) :=
      locallyOfFiniteType_comp _ _
    exact locallyOfFiniteType_comp _ _
  change LocallyOfFiniteType (pullback.snd (weilRestriction g X' ↘ S) V.1.ι)
  have hBC : pullback.snd (weilRestriction g X' ↘ S) V.1.ι =
      eBC.inv ≫ (weilRestriction gV X'V ↘ (V.1 : Scheme.{u})) := by
    rw [Iso.eq_inv_comp]
    exact weilRestrictionBaseChangeIso_hom_snd g V.1.ι X'
  rw [hBC]
  exact locallyOfFiniteType_comp eBC.inv _

/-- **Permanence of local finite type under Weil restriction (BLR §7.6, Proposition 5(e)).**
If `g : S' ⟶ S` is finite, flat, and locally of finite presentation, `X' ↘ S'` is locally of
finite type, and every finite subset of a fiber of `(X' ↘ S') ≫ g` over `S` lies in an affine
open of `X'`, then `weilRestriction g X' ↘ S` is locally of finite type. -/
theorem locallyOfFiniteType_weilRestriction {S' S : Scheme.{u}} (g : S' ⟶ S) [IsFinite g] [Flat g]
    [LocallyOfFinitePresentation g] (X' : Scheme.{u}) [X'.Over S'] [LocallyOfFiniteType (X' ↘ S')]
    (hfiber : ∀ (s : S) (P : Set X'), P.Finite → P ⊆ ((X' ↘ S') ≫ g) ⁻¹' {s} →
      ∃ U' : X'.Opens, IsAffineOpen U' ∧ P ⊆ U')
    [HasWeilRestriction g X'] :
    LocallyOfFiniteType (weilRestriction g X' ↘ S) := by
  refine locallyOfFiniteType_weilRestriction_of_affineBase_cov g X'
    fun V {A B} _ _ _ _ _ eV eS' hgB X'B _ _ eX heX ↦ ?_
  let gV := pullback.snd g V.1.ι
  let X'V := pullback (X' ↘ S') (pullback.fst g V.1.ι)
  have _ : HasWeilRestriction gV X'V := hasWeilRestriction_baseChange g V.1.ι X'
  let gB := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hWR_B : HasWeilRestriction gB X'B :=
    hasWeilRestriction_of_arrowIso gV gB eS' eV (by dsimp only [gB]; rw [hgB, Iso.hom_inv_id_assoc])
      X'V X'B eX.symm (by
        rw [Iso.symm_hom, heX, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl)
  refine ⟨hWR_B, fun {hWR_B'} ↦ ?_⟩
  refine locallyOfFiniteType_weilRestriction_spec_of_openLocus_cover
    (fun U' : X'B.affineOpens ↦ U') fun w ↦ ?_
  let t := weilRestriction gB X'B ↘ Spec (.of A)
  have _ : IsFinite gB := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hfin : ((pullback.fst t gB) ⁻¹' {w}).Finite :=
    (pullback.fst t gB).finite_preimage_singleton w
  let fstX := pullback.fst (X' ↘ S') (pullback.fst g V.1.ι)
  let φ := weilRestrictionCounitSection gB X'B
  let φL : pullback t gB ⟶ X'B := φ.left
  let imgP : Set X' := fstX '' (eX.hom '' (φL '' ((pullback.fst t gB) ⁻¹' {w})))
  have himg_fin : imgP.Finite := ((hfin.image φL).image eX.hom).image fstX
  have himg_fib : imgP ⊆ ((X' ↘ S') ≫ g) ⁻¹' {V.1.ι (eV.inv (t w))} := by
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
    have hw : φL ≫ (X'B ↘ Spec (.of B)) = pullback.snd t gB := Over.w φ
    have hcomp : fstX ≫ (X' ↘ S') ≫ g =
        (X'V ↘ pullback g V.1.ι) ≫ gV ≫ V.1.ι := by
      calc fstX ≫ (X' ↘ S') ≫ g
        _ = (pullback.fst (X' ↘ S') (pullback.fst g V.1.ι) ≫ (X' ↘ S')) ≫ g := by
            dsimp [fstX]; rw [Category.assoc]
        _ = (pullback.snd (X' ↘ S') (pullback.fst g V.1.ι) ≫ pullback.fst g V.1.ι) ≫ g := by
            rw [pullback.condition]
        _ = (X'V ↘ pullback g V.1.ι) ≫ pullback.fst g V.1.ι ≫ g := by
            rw [Category.assoc]; rfl
        _ = (X'V ↘ pullback g V.1.ι) ≫ gV ≫ V.1.ι := by
            dsimp [gV]; rw [pullback.condition]
    have h1 : (eX.hom ≫ (X'V ↘ pullback g V.1.ι) ≫ gV ≫ eV.hom) (φL z) = t w := by
      have h2 : eX.hom ≫ (X'V ↘ pullback g V.1.ι) ≫ gV ≫ eV.hom =
          (X'B ↘ Spec (.of B)) ≫ gB := by
        dsimp only [gB]
        rw [hgB, ← Category.assoc (X'B ↘ Spec (.of B)), heX]
        simp [Category.assoc]
        dsimp only [X'V, gV]; rfl
      calc (eX.hom ≫ (X'V ↘ pullback g V.1.ι) ≫ gV ≫ eV.hom) (φL z)
        _ = (φL ≫ (X'B ↘ Spec (.of B)) ≫ gB) z := by rw [h2]; rfl
        _ = (pullback.snd t gB ≫ gB) z := by rw [← Category.assoc, hw]
        _ = (pullback.fst t gB ≫ t) z := by rw [pullback.condition]
        _ = t w := by simp [hz]
    calc ((X' ↘ S') ≫ g) (fstX (eX.hom (φL z)))
      _ = ((X'V ↘ pullback g V.1.ι) ≫ gV ≫ V.1.ι) (eX.hom (φL z)) := by rw [← hcomp]; rfl
      _ = V.1.ι (eV.inv ((eX.hom ≫ (X'V ↘ pullback g V.1.ι) ≫ gV ≫ eV.hom) (φL z))) := by
          simp
      _ = V.1.ι (eV.inv (t w)) := by rw [h1]
  obtain ⟨U₀, hU₀_aff, hU₀_sub⟩ := hfiber _ imgP himg_fin himg_fib
  obtain ⟨f₀, hf₀_le, hf₀_sub⟩ := exists_basicOpen_le_inf_of_finite (W := fstX.opensRange)
    hU₀_aff himg_fin hU₀_sub
    (by rintro _ ⟨_, ⟨_, ⟨z, _, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, rfl⟩)
  have hbasic_le : X'.basicOpen f₀ ≤ fstX.opensRange := fun x hx ↦ (hf₀_le hx).2
  let U'V : X'V.affineOpens :=
    ⟨fstX ⁻¹ᵁ X'.basicOpen f₀,
      (hU₀_aff.basicOpen f₀).preimage_of_isOpenImmersion fstX hbasic_le⟩
  let U'B : X'B.affineOpens :=
    ⟨eX.hom ⁻¹ᵁ U'V.1,
      U'V.2.preimage_of_isOpenImmersion eX.hom (fun x _ ↦ ⟨eX.inv x, by simp⟩)⟩
  refine ⟨U'B, ?_⟩
  let _ : (U'B.1 : Scheme.{u}).Over (Spec (.of B)) := ⟨U'B.1.ι ≫ (X'B ↘ Spec (.of B))⟩
  have _ : U'B.1.ι.IsOver (Spec (.of B)) := ⟨rfl⟩
  refine Iff.mpr (mem_weilRestrictionOpenLocus_iff ..) fun z hz ↦ ?_
  change φL z ∈ Set.range U'B.1.ι
  rw [Scheme.Opens.range_ι]
  exact hf₀_sub ⟨eX.hom (φL z), ⟨φL z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩

/-- **Permanence of local finite type for quasi-projective Weil restrictions.** -/
theorem locallyOfFiniteType_weilRestriction_of_isQuasiProjective {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] (X' : Scheme.{u}) [X'.Over S']
    [IsQuasiProjective (X' ↘ S')] :
    @LocallyOfFiniteType _ _
      (@weilRestriction _ _ g X' _ (hasWeilRestriction_of_isQuasiProjective g X') ↘ S) := by
  let _ : HasWeilRestriction g X' := hasWeilRestriction_of_isQuasiProjective g X'
  exact locallyOfFiniteType_weilRestriction g X' fun s _ hP hPs ↦
    exists_affineOpen_containing_finite_of_isQuasiProjective g X' s hP hPs

/-- **Noetherian convenience corollary for local finite type of Weil restrictions.** -/
theorem locallyOfFiniteType_weilRestriction_of_isLocallyNoetherian {S' S : Scheme.{u}}
    (g : S' ⟶ S) [IsLocallyNoetherian S] [IsFinite g] [Flat g] (X' : Scheme.{u}) [X'.Over S']
    [LocallyOfFiniteType (X' ↘ S')]
    (hfiber : ∀ (s : S) (P : Set X'), P.Finite → P ⊆ ((X' ↘ S') ≫ g) ⁻¹' {s} →
      ∃ U' : X'.Opens, IsAffineOpen U' ∧ P ⊆ U')
    [HasWeilRestriction g X'] :
    LocallyOfFiniteType (weilRestriction g X' ↘ S) :=
  locallyOfFiniteType_weilRestriction g X' hfiber

/-- **Permanence of local Noetherianity under Weil restriction.** -/
theorem isLocallyNoetherian_weilRestriction {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsLocallyNoetherian S] [IsFinite g] [Flat g] (X' : Scheme.{u}) [X'.Over S']
    [LocallyOfFiniteType (X' ↘ S')]
    (hfiber : ∀ (s : S) (P : Set X'), P.Finite → P ⊆ ((X' ↘ S') ≫ g) ⁻¹' {s} →
      ∃ U' : X'.Opens, IsAffineOpen U' ∧ P ⊆ U')
    [HasWeilRestriction g X'] :
    IsLocallyNoetherian (weilRestriction g X') := by
  have _ : LocallyOfFiniteType (weilRestriction g X' ↘ S) :=
    locallyOfFiniteType_weilRestriction g X' hfiber
  exact LocallyOfFiniteType.isLocallyNoetherian (weilRestriction g X' ↘ S)

/-- **Local Noetherianity of quasi-projective Weil restrictions.** -/
theorem isLocallyNoetherian_weilRestriction_of_isQuasiProjective {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsLocallyNoetherian S] [IsFinite g] [Flat g] (X' : Scheme.{u}) [X'.Over S']
    [IsQuasiProjective (X' ↘ S')] :
    @IsLocallyNoetherian
      (@weilRestriction _ _ g X' _ (hasWeilRestriction_of_isQuasiProjective g X')) := by
  let _ : HasWeilRestriction g X' := hasWeilRestriction_of_isQuasiProjective g X'
  have _ : LocallyOfFiniteType (weilRestriction g X' ↘ S) :=
    locallyOfFiniteType_weilRestriction_of_isQuasiProjective g X'
  exact LocallyOfFiniteType.isLocallyNoetherian (weilRestriction g X' ↘ S)

end LocallyOfFiniteType

/-! ### 3. Universally Injective and Thickening Bases -/

section UniversallyInjective

private theorem mem_openLocus_of_universallyInjective {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B]
    (X' : Scheme.{u}) [X'.Over (Spec (.of B))]
    [UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {Y : Scheme.{u}} (t : Y ⟶ Spec (.of A))
    (φ : (weilRestrictionPresheaf (Spec.map (CommRingCat.ofHom (algebraMap A B))) X').obj
      (op (Over.mk t)))
    (y : Y) :
    ∃ U' : X'.affineOpens,
      y ∈ @weilRestrictionOpenLocus _ _ (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (by
          have _ : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
            (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
          infer_instance)
        (U'.1 : Scheme.{u}) X' _ U'.1.ι
        inferInstance (Over.mk t) φ := by
  let gB := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have _ : IsFinite gB := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have hinj : Function.Injective (pullback.fst t gB) :=
    ‹UniversallyInjective gB›.universally_injective _ _ _ (.of_hasPullback t gB)
  let φL : pullback t gB ⟶ X' := φ.left
  rcases Set.eq_empty_or_nonempty ((pullback.fst t gB) ⁻¹' {y}) with hemp | ⟨z₀, hz₀⟩
  · refine ⟨⟨⊥, isAffineOpen_bot X'⟩, ?_⟩
    let _ : ((⊥ : X'.Opens) : Scheme.{u}).Over (Spec (.of B)) :=
      ⟨(⊥ : X'.Opens).ι ≫ (X' ↘ Spec (.of B))⟩
    have _ : (⊥ : X'.Opens).ι.IsOver (Spec (.of B)) := ⟨rfl⟩
    rw [mem_weilRestrictionOpenLocus_iff]
    intro z hz
    exfalso
    exact (Set.eq_empty_iff_forall_notMem.1 hemp z) hz
  · obtain ⟨U₀, hU₀_aff, hU₀_mem, _⟩ :=
      exists_isAffineOpen_mem_and_subset (U := ⊤) (x := φL z₀) trivial
    refine ⟨⟨U₀, hU₀_aff⟩, ?_⟩
    let _ : (U₀ : Scheme.{u}).Over (Spec (.of B)) := ⟨U₀.ι ≫ (X' ↘ Spec (.of B))⟩
    have _ : U₀.ι.IsOver (Spec (.of B)) := ⟨rfl⟩
    rw [mem_weilRestrictionOpenLocus_iff]
    intro z hz
    have hzz : z = z₀ := hinj (hz.trans hz₀.symm)
    subst hzz
    change φL z ∈ Set.range U₀.ι
    rwa [Scheme.Opens.range_ι]

private lemma universallyInjective_specMap_of_baseChange {S' S : Scheme.{u}} (g : S' ⟶ S)
    [UniversallyInjective g] (V : S.affineOpens) {A B : Type u} [CommRing A] [CommRing B]
    (eV : (V.1 : Scheme.{u}) ≅ Spec (.of A)) (eS' : pullback g V.1.ι ≅ Spec (.of B))
    {gB : Spec (.of B) ⟶ Spec (.of A)} (hgB : gB = eS'.inv ≫ pullback.snd g V.1.ι ≫ eV.hom) :
    UniversallyInjective gB := by
  rw [hgB]
  have hgV : UniversallyInjective (pullback.snd g V.1.ι) :=
    UniversallyInjective.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback g V.1.ι) inferInstance
  exact universallyInjective_isStableUnderComposition.comp_mem _ _ inferInstance
    (universallyInjective_isStableUnderComposition.comp_mem _ _ hgV inferInstance)

/-- **Unconditional existence of Weil restrictions along universally injective morphisms.**
If `g : S' ⟶ S` is finite, flat, locally of finite presentation, and universally injective, then
every `S'`-scheme `X'` admits a Weil restriction along `g`, without any affine-containment
assumption. -/
theorem hasWeilRestriction_of_universallyInjective {S' S : Scheme.{u}} (g : S' ⟶ S) [IsFinite g]
    [Flat g] [LocallyOfFinitePresentation g] [UniversallyInjective g]
    (X' : Scheme.{u}) [X'.Over S'] :
    HasWeilRestriction g X' := by
  refine hasWeilRestriction_of_affineOpens_baseChange g X' fun V ↦ ?_
  obtain ⟨A, B, _, _, _, _, _, _, _, _, eV, eS', hgB_eq⟩ := exists_affineBaseSpec g V
  let gV : pullback g V.1.ι ⟶ (V.1 : Scheme.{u}) := pullback.snd g V.1.ι
  let gB : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  change gB = eS'.inv ≫ gV ≫ eV.hom at hgB_eq
  have _ : UniversallyInjective gB := universallyInjective_specMap_of_baseChange g V eV eS' hgB_eq
  let X'V := pullback (X' ↘ S') (pullback.fst g V.1.ι)
  let X'B : Scheme.{u} := X'V
  let _ : X'B.Over (Spec (.of B)) := ⟨(X'V ↘ pullback g V.1.ι) ≫ eS'.hom⟩
  have hWR_B : @HasWeilRestriction _ _ gB X'B ⟨(X'V ↘ pullback g V.1.ι) ≫ eS'.hom⟩ :=
    hasWeilRestriction_of_spec_openLocus_cover X'B fun t φ y ↦
      mem_openLocus_of_universallyInjective X'B t φ y
  exact @hasWeilRestriction_of_arrowIso _ _ _ _ gB gV eS'.symm eV.symm
    (by rw [Iso.symm_hom, Iso.symm_hom, hgB_eq]; simp)
    X'B X'V _ _ (Iso.refl X'V)
    (by
      rw [Iso.refl_hom, Category.id_comp]
      change (X'V ↘ pullback g V.1.ι) = ((X'V ↘ pullback g V.1.ι) ≫ eS'.hom) ≫ eS'.inv
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id])
    hWR_B

/-- **Permanence of local finite type along universally injective morphisms.** -/
theorem locallyOfFiniteType_weilRestriction_of_universallyInjective {S' S : Scheme.{u}}
    (g : S' ⟶ S) [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] [UniversallyInjective g]
    (X' : Scheme.{u}) [X'.Over S'] [LocallyOfFiniteType (X' ↘ S')] [HasWeilRestriction g X'] :
    LocallyOfFiniteType (weilRestriction g X' ↘ S) := by
  refine locallyOfFiniteType_weilRestriction_of_affineBase_cov g X'
    fun V {A B} _ _ _ _ _ eV eS' hgB X'B _ _ eX heX ↦ ?_
  let gV := pullback.snd g V.1.ι
  let X'V := pullback (X' ↘ S') (pullback.fst g V.1.ι)
  have _ : HasWeilRestriction gV X'V := hasWeilRestriction_baseChange g V.1.ι X'
  let gB := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have _ : UniversallyInjective gB := universallyInjective_specMap_of_baseChange g V eV eS' hgB
  have hWR_B : HasWeilRestriction gB X'B :=
    hasWeilRestriction_of_arrowIso gV gB eS' eV (by dsimp only [gB]; rw [hgB, Iso.hom_inv_id_assoc])
      X'V X'B eX.symm (by
        rw [Iso.symm_hom, heX, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl)
  refine ⟨hWR_B, fun {hWR_B'} ↦ ?_⟩
  exact locallyOfFiniteType_weilRestriction_spec_of_openLocus_cover
    (fun U' : X'B.affineOpens ↦ U') fun w ↦ mem_openLocus_of_universallyInjective X'B _ _ w

/-- **Permanence of quasi-compactness along universally injective morphisms.** -/
theorem quasiCompact_weilRestriction_of_universallyInjective {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] [UniversallyInjective g]
    (X' : Scheme.{u}) [X'.Over S'] [QuasiCompact (X' ↘ S')] [HasWeilRestriction g X'] :
    QuasiCompact (weilRestriction g X' ↘ S) := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U hU
  let V : S.affineOpens := ⟨U, hU⟩
  obtain ⟨A, B, _, _, _, _, _, _, _, _, eV, eS', hgB_eq⟩ := exists_affineBaseSpec g V
  let gV : pullback g V.1.ι ⟶ (V.1 : Scheme.{u}) := pullback.snd g V.1.ι
  let gB : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
  change gB = eS'.inv ≫ gV ≫ eV.hom at hgB_eq
  have _ : UniversallyInjective gB := universallyInjective_specMap_of_baseChange g V eV eS' hgB_eq
  let X'V := pullback (X' ↘ S') (pullback.fst g V.1.ι)
  let _ : X'V.Over (Spec (.of B)) := ⟨(X'V ↘ pullback g V.1.ι) ≫ eS'.hom⟩
  have _ : QuasiCompact (X'V ↘ pullback g V.1.ι) :=
    inferInstanceAs (QuasiCompact (pullback.snd (X' ↘ S') (pullback.fst g V.1.ι)))
  have _ : QuasiCompact (X'V ↘ Spec (.of B)) := quasiCompact_comp _ _
  have _ : CompactSpace X'V := QuasiCompact.compactSpace_of_compactSpace (X'V ↘ Spec (.of B))
  obtain ⟨s, hs, hs_top⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : X'V.Opens))).1
      (by simpa using CompactSpace.isCompact_univ (X := X'V))
  let s' : Set X'V.affineOpens := insert ⟨⊥, isAffineOpen_bot X'V⟩ s
  have _ : Finite s' := (hs.insert ⟨⊥, isAffineOpen_bot X'V⟩).to_subtype
  have _ : HasWeilRestriction gV X'V := hasWeilRestriction_baseChange g V.1.ι X'
  have _ : HasWeilRestriction gB X'V :=
    hasWeilRestriction_of_arrowIso gV gB eS' eV (by rw [hgB_eq, Iso.hom_inv_id_assoc])
      X'V X'V (Iso.refl X'V) (by rw [Iso.refl_hom, Category.id_comp]; rfl)
  let _ (U' : s') : (U'.1.1 : Scheme.{u}).Over (Spec (.of B)) :=
    ⟨U'.1.1.ι ≫ (X'V ↘ Spec (.of B))⟩
  have _ (U' : s') : U'.1.1.ι.IsOver (Spec (.of B)) := ⟨rfl⟩
  have _ (U' : s') : HasWeilRestriction gB (U'.1.1 : Scheme.{u}) :=
    hasWeilRestriction_affineOpen_spec U'.1
  have hcov : ∀ w : weilRestriction gB X'V, ∃ U' : s',
      w ∈ weilRestrictionOpenLocus gB U'.1.1.ι
        ((weilRestriction gB X'V).asOver (Spec (.of A))) (weilRestrictionCounitSection gB X'V) := by
    intro w
    let t := weilRestriction gB X'V ↘ Spec (.of A)
    let φ := weilRestrictionCounitSection gB X'V
    let φL : pullback t gB ⟶ X'V := φ.left
    have hinj : Function.Injective (pullback.fst t gB) :=
      ‹UniversallyInjective gB›.universally_injective _ _ _ (.of_hasPullback t gB)
    rcases Set.eq_empty_or_nonempty ((pullback.fst t gB) ⁻¹' {w}) with hemp | ⟨z₀, hz₀⟩
    · refine ⟨⟨⟨⊥, isAffineOpen_bot X'V⟩, Set.mem_insert _ _⟩, ?_⟩
      refine Iff.mpr (mem_weilRestrictionOpenLocus_iff ..) fun z hz ↦ ?_
      exfalso
      exact (Set.eq_empty_iff_forall_notMem.1 hemp z) hz
    · have hmem_top : φL z₀ ∈ (⊤ : X'V.Opens) := trivial
      rw [hs_top] at hmem_top
      obtain ⟨U', hU's, hU'mem⟩ := by
        simpa only [Opens.mem_iSup] using hmem_top
      refine ⟨⟨U', Set.mem_insert_of_mem _ hU's⟩, ?_⟩
      refine Iff.mpr (mem_weilRestrictionOpenLocus_iff ..) fun z hz ↦ ?_
      have hzz : z = z₀ := hinj (hz.trans hz₀.symm)
      subst hzz
      change φL z ∈ Set.range U'.1.ι
      rwa [Scheme.Opens.range_ι]
  have htop :
      (⨆ U' : s', (weilRestrictionMap gB U'.1.1.ι).opensRange) = ⊤ :=
    weilRestriction_iSup_opensRange_eq_top_of_openLocus_cover gB (fun U' : s' ↦ U'.1.1) hcov
  have hcomp_B : CompactSpace (weilRestriction gB X'V) := by
    refine ⟨?_⟩
    rw [← Opens.coe_top, ← htop, Opens.iSup_mk]
    refine isCompact_iUnion fun U' ↦ ?_
    let m := weilRestrictionMap gB U'.1.1.ι
    let C : Type u := Γ(X'V, U'.1.1)
    let eU : (U'.1.1 : Scheme.{u}) ≅ Spec (.of C) :=
      U'.1.2.isoSpec ≪≫ Scheme.Spec.mapIso (eqToIso (CommRingCat.of_carrier Γ(X'V, U'.1.1))).op
    obtain ⟨θ, hθ⟩ :=
      Spec.map_surjective (eU.inv ≫ ((U'.1.1 : Scheme.{u}) ↘ Spec (.of B)))
    let _ : Algebra B C := θ.hom.toAlgebra
    have hθeq : CommRingCat.ofHom (algebraMap B C) = θ := CommRingCat.hom_ext rfl
    have heU_over : (eU.hom ≫ (Spec (.of C) ↘ Spec (.of B))) =
        ((U'.1.1 : Scheme.{u}) ↘ Spec (.of B)) := by
      rw [specOverSpec_over, hθeq, hθ, Iso.hom_inv_id_assoc]
    let eArrU : weilRestriction gB (U'.1.1 : Scheme.{u}) ≅ weilRestriction gB (Spec (.of C)) :=
      weilRestrictionArrowIso gB gB (Iso.refl _) (Iso.refl _) (by simp)
        (U'.1.1 : Scheme.{u}) (Spec (.of C)) eU
        (by rw [heU_over, Iso.refl_hom, Category.comp_id])
    let eSpec := weilRestrictionSpecIso A B C
    let eRange : weilRestriction gB (U'.1.1 : Scheme.{u}) ≅ m.opensRange :=
      IsOpenImmersion.isoOfRangeEq m m.opensRange.ι (by simp)
    have _ : CompactSpace (Spec (.of (GeneralWeilRestriction A B C))) := inferInstance
    have _ : CompactSpace m.opensRange :=
      @Homeomorph.compactSpace _ _ _ _ inferInstance
        (TopCat.homeoOfIso (asIso (eSpec.symm ≪≫ eArrU.symm ≪≫ eRange).hom.base))
    have h_img : m.opensRange.ι '' Set.univ = m.opensRange.carrier := by
      rw [Set.image_univ, Scheme.Opens.range_ι]; rfl
    rw [← h_img]
    exact CompactSpace.isCompact_univ.image m.opensRange.ι.continuous
  let eBC : weilRestriction gV X'V ≅ pullback (weilRestriction g X' ↘ S) V.1.ι :=
    weilRestrictionBaseChangeIso g V.1.ι X'
  let eArr : weilRestriction gV X'V ≅ weilRestriction gB X'V :=
    weilRestrictionArrowIso gV gB eS' eV (by rw [hgB_eq, Iso.hom_inv_id_assoc])
      X'V X'V (Iso.refl X'V) (by rw [Iso.refl_hom, Category.id_comp]; rfl)
  have hcomp_pb : CompactSpace (pullback (weilRestriction g X' ↘ S) V.1.ι : Scheme.{u}) :=
    @Homeomorph.compactSpace _ _ _ _ hcomp_B
      (TopCat.homeoOfIso (asIso (eArr.symm ≪≫ eBC).hom.base))
  have hrange : (pullback.fst (weilRestriction g X' ↘ S) V.1.ι) '' Set.univ =
      ((weilRestriction g X' ↘ S) ⁻¹ᵁ V.1 : Set _) := by
    rw [Set.image_univ, Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    rfl
  rw [← hrange]
  exact (@CompactSpace.isCompact_univ _ _ hcomp_pb).image
    (pullback.fst (weilRestriction g X' ↘ S) V.1.ι).continuous

/-- **Permanence of Noetherianity along universally injective morphisms (BLR §7.6, Prop. 5(e)).**
-/
theorem isNoetherian_weilRestriction_of_universallyInjective {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsNoetherian S] [IsFinite g] [Flat g] [UniversallyInjective g]
    (X' : Scheme.{u}) [X'.Over S'] [LocallyOfFiniteType (X' ↘ S')] [QuasiCompact (X' ↘ S')]
    [HasWeilRestriction g X'] :
    IsNoetherian (weilRestriction g X') := by
  have _ : LocallyOfFiniteType (weilRestriction g X' ↘ S) :=
    locallyOfFiniteType_weilRestriction_of_universallyInjective g X'
  have _ : IsLocallyNoetherian (weilRestriction g X') :=
    LocallyOfFiniteType.isLocallyNoetherian (weilRestriction g X' ↘ S)
  have _ : QuasiCompact (weilRestriction g X' ↘ S) :=
    quasiCompact_weilRestriction_of_universallyInjective g X'
  have _ : CompactSpace (weilRestriction g X') :=
    QuasiCompact.compactSpace_of_compactSpace (weilRestriction g X' ↘ S)
  exact IsNoetherian.mk

/-- **Unconditional existence of Weil restrictions along universal homeomorphisms.** -/
theorem hasWeilRestriction_of_isUniversalHomeomorphism {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    [TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism g] (X' : Scheme.{u}) [X'.Over S'] :
    HasWeilRestriction g X' :=
  hasWeilRestriction_of_universallyInjective g X'

/-- **Permanence of local finite type along universal homeomorphisms.** -/
theorem locallyOfFiniteType_weilRestriction_of_isUniversalHomeomorphism {S' S : Scheme.{u}}
    (g : S' ⟶ S) [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    [TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism g] (X' : Scheme.{u}) [X'.Over S']
    [LocallyOfFiniteType (X' ↘ S')] [HasWeilRestriction g X'] :
    LocallyOfFiniteType (weilRestriction g X' ↘ S) :=
  locallyOfFiniteType_weilRestriction_of_universallyInjective g X'

/-- **Permanence of quasi-compactness along universal homeomorphisms.** -/
theorem quasiCompact_weilRestriction_of_isUniversalHomeomorphism {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    [TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism g] (X' : Scheme.{u}) [X'.Over S']
    [QuasiCompact (X' ↘ S')] [HasWeilRestriction g X'] :
    QuasiCompact (weilRestriction g X' ↘ S) :=
  quasiCompact_weilRestriction_of_universallyInjective g X'

/-- **Permanence of Noetherianity along universal homeomorphisms.** -/
theorem isNoetherian_weilRestriction_of_isUniversalHomeomorphism {S' S : Scheme.{u}} (g : S' ⟶ S)
    [IsNoetherian S] [IsFinite g] [Flat g]
    [TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism g] (X' : Scheme.{u}) [X'.Over S']
    [LocallyOfFiniteType (X' ↘ S')] [QuasiCompact (X' ↘ S')] [HasWeilRestriction g X'] :
    IsNoetherian (weilRestriction g X') :=
  isNoetherian_weilRestriction_of_universallyInjective g X'

end UniversallyInjective

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

open scoped TensorProduct

/-- Non-vacuity witness exercising universal injectivity of `Spec (DualNumber ℤ) ⟶ Spec ℤ`
together with separatedness, local finite type, quasi-compactness, and Noetherianity of the
Weil restriction of `𝔸¹_{DualNumber ℤ}` (which is isomorphic to `𝔸²_ℤ`). -/
example :
    let B := DualNumber ℤ
    let C := Polynomial B
    let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
    ∃ (_ : UniversallyInjective g)
      (_ : IsSeparated (weilRestriction g (Spec (.of C)) ↘ Spec (.of ℤ)))
      (_ : LocallyOfFiniteType (weilRestriction g (Spec (.of C)) ↘ Spec (.of ℤ)))
      (_ : QuasiCompact (weilRestriction g (Spec (.of C)) ↘ Spec (.of ℤ)))
      (_ : IsNoetherian (weilRestriction g (Spec (.of C)))),
      Nontrivial (weilRestriction g (Spec (.of C))) := by
  dsimp only
  let B := DualNumber ℤ
  let C := Polynomial B
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ B))
  have _ : IsFinite g :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have _ : Flat g :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : Algebra.FinitePresentation ℤ B := by
    have _ : Algebra.FiniteType ℤ B := inferInstance
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have _ : LocallyOfFinitePresentation g :=
    (LocallyOfFinitePresentation.SpecMap_iff _).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have hUI : UniversallyInjective g := by
    rw [UniversallyInjective.SpecMap_iff]
    intro K _ f₁ f₂ hf
    apply DualNumber.ringHom_ext
    · ext n
      exact RingHom.congr_fun hf n
    · have hsq1 : (f₁ DualNumber.eps) * (f₁ DualNumber.eps) = 0 := by
        rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
      have hsq2 : (f₂ DualNumber.eps) * (f₂ DualNumber.eps) = 0 := by
        rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
      exact (mul_self_eq_zero.1 hsq1).trans (mul_self_eq_zero.1 hsq2).symm
  have _ : IsSeparated (Spec (.of C) ↘ Spec (.of B)) := by
    rw [specOverSpec_over]; infer_instance
  have _ : LocallyOfFiniteType (Spec (.of C) ↘ Spec (.of B)) := by
    rw [specOverSpec_over]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : QuasiCompact (Spec (.of C) ↘ Spec (.of B)) := by
    rw [specOverSpec_over]; infer_instance
  have hNontriv : Nontrivial (weilRestriction g (Spec (.of C))) := by
    let π : GeneralWeilRestriction ℤ B C →ₐ[ℤ] ℤ :=
      (GeneralWeilRestriction.homEquiv (A := ℤ) (B := B) (C := C) (T := ℤ)).symm
        (Polynomial.aeval (0 : B ⊗[ℤ] ℤ))
    let sec : Spec (.of ℤ) ⟶ Spec (.of (GeneralWeilRestriction ℤ B C)) :=
      Spec.map (CommRingCat.ofHom π.toRingHom)
    have hsec :
        sec ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ (GeneralWeilRestriction ℤ B C))) =
          𝟙 (Spec (.of ℤ)) := by
      rw [← Spec.map_comp, ← Spec.map_id]
      congr 1
      apply CommRingCat.hom_ext
      exact π.comp_algebraMap
    have hinj : Function.Injective sec := by
      intro x y hxy
      have h := congrArg (Spec.map (CommRingCat.ofHom (algebraMap ℤ _))) hxy
      change (sec ≫ Spec.map _) x = (sec ≫ Spec.map _) y at h
      rw [hsec] at h
      exact h
    have hntZ : Nontrivial (Spec (.of ℤ)) :=
      ⟨⟨⟨⊥, inferInstance⟩, ⟨Ideal.span {(2 : ℤ)},
        (Ideal.span_singleton_prime Int.prime_two.ne_zero).mpr Int.prime_two⟩, by
        intro h
        have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
          have hid : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} := congrArg PrimeSpectrum.asIdeal h
          rw [hid]
          exact Ideal.subset_span rfl
        norm_num at h2⟩⟩
    have hntW : Nontrivial (Spec (.of (GeneralWeilRestriction ℤ B C))) :=
      let ⟨x, y, hxy⟩ := hntZ
      ⟨⟨sec x, sec y, fun h ↦ hxy (hinj h)⟩⟩
    exact (weilRestrictionSpecIso ℤ B C).schemeIsoToHomeo.nontrivial
  exact ⟨hUI, inferInstance, locallyOfFiniteType_weilRestriction_of_universallyInjective g _,
    quasiCompact_weilRestriction_of_universallyInjective g _,
    isNoetherian_weilRestriction_of_universallyInjective g _, hNontriv⟩

end NonVacuity

end AlgebraicGeometry
