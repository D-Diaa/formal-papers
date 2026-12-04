module

public import PaperLib.CategoryTheory.SemiAbelian.HuqDistributivity
public import PaperLib.CategoryTheory.SemiAbelian.SmithIsHuq

import Mathlib.GroupTheory.Perm.Sign

/-!
# The Three Subobjects Lemma in Algebraically Coherent Semi-Abelian Categories

This module establishes two cornerstone results of Cigoli--Gray--Van der Linden for algebraically
coherent semi-abelian categories, together with non-abelian and hypothesis-sharpness witnesses in
`GrpCat`:

1. **Pullback preservation of binary coproducts along split epimorphisms**: for every split
   epimorphism `f : X ⟶ Y`, `PtCat.pullback f : PtCat Y ⥤ PtCat X` preserves binary coproducts.
2. **The Three Subobjects Lemma**: for all normal subobjects `X, Y, Z` of an object `A`,
   `[[X, Y], Z] ≤ [[Y, Z], X] ⊔ [[Z, X], Y]`, together with the vanishing form, the derived
   commutator bound `[K, [⊤, ⊤]] ≤ [⊤, [K, ⊤]]`, and the iterated commutator bound
   `[K, γ^n_⊤(⊤)] ≤ γ^{n+1}_⊤(K)`.
3. **Nontrivial and hypothesis-sharpness witnesses**: a non-abelian `[Nontrivial]` positive and
   summand-sharpness witness on `GrpCat.of (Equiv.Perm (Fin 3))` (`X = A₃ = [⊤, ⊤]`, `Y = ⊤`,
   `Z = ⊤` giving `[[X, Y], Z] = X ≠ ⊥`, `[[Y, Z], X] = ⊥`, `[[Z, X], Y] = X ≠ ⊥`), and a
   `[Nontrivial]` normality-sharpness counterexample on `GrpCat.of (Equiv.Perm (Fin 5))` showing
   that normality of `X, Y, Z` cannot be omitted.

## Main declarations
- `CategoryTheory.IsAlgebraicallyCoherent.preservesBinaryCoproducts_pullback_of_splitEpi`,
  `CategoryTheory.IsAlgebraicallyCoherent.preservesBinaryCoproducts_pullback_of_isSplitEpi`:
  change-of-base along any split epimorphism preserves binary coproducts of points.
- `CategoryTheory.huqComm_huqComm_eq_bot_of_isAlgebraicallyCoherent`,
  `CategoryTheory.huqComm_huqComm_le_sup`,
  `CategoryTheory.huqComm_huqComm_toSubobject_le_sup`: vanishing, normal-subobject, and
  subobject forms of the Three Subobjects Lemma in semi-abelian algebraically coherent categories.
- `CategoryTheory.huqComm_derived_le_of_isAlgebraicallyCoherent`,
  `CategoryTheory.huqComm_iterHuqComm_top_le_of_isAlgebraicallyCoherent`: derived and iterated
  Huq commutator bounds for normal subobjects.
- `CategoryTheory.HasThreeSubobjectsProperty`, `CategoryTheory.hasThreeSubobjectsProperty_iff`,
  `CategoryTheory.IsAlgebraicallyCoherent.hasThreeSubobjectsProperty`: the Three Subobjects
  Property predicate, simp characterization, and automatic validity on every object of a
  semi-abelian algebraically coherent category.
- `CategoryTheory.exists_nontrivial_huqComm_huqComm_le_sup`,
  `CategoryTheory.exists_nontrivial_subobject_not_huqComm_huqComm_le_sup`: positive non-abelian
  and summand-sharpness witness on `S₃`, and normality-sharpness counterexample on `S₅`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

namespace CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc
  coprod.inl_desc coprod.inr_desc coprod.inl_desc_assoc coprod.inr_desc_assoc

section SplitEpiCoproducts
variable {C : Type u} [Category.{v} C]

private noncomputable def kerPullbackIsoPt [HasZeroMorphisms C] [HasFiniteLimits C]
    {X Y : C} (f : X ⟶ Y) (P : PtCat Y) :
    (PtCat.kerFunctor Y).obj P ≅ (PtCat.kerFunctor X).obj ((PtCat.pullback f).obj P) :=
  let sndP : Limits.pullback P.p f ⟶ X := pullback.snd P.p f
  let e0 : kernel P.p ≅ kernel sndP :=
    { hom := kernel.lift sndP
        (pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm))
        (pullback.lift_snd _ _ _)
      inv := kernel.lift P.p (kernel.ι sndP ≫ pullback.fst P.p f)
        (by rw [assoc, pullback.condition, ← assoc, kernel.condition sndP, zero_comp])
      hom_inv_id := equalizer.hom_ext
        (by rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, pullback.lift_fst, id_comp])
      inv_hom_id := equalizer.hom_ext (pullback.hom_ext
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_fst, kernel.lift_ι, id_comp])
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_snd, comp_zero, id_comp]
            exact (kernel.condition sndP).symm)) }
  e0

private lemma kerPullbackIsoPt_naturality [HasZeroMorphisms C] [HasFiniteLimits C]
    {X Y : C} (f : X ⟶ Y) {P Z : PtCat Y} (u : P ⟶ Z) :
    (kerPullbackIsoPt f P).hom ≫ (PtCat.kerFunctor X).map ((PtCat.pullback f).map u) =
      (PtCat.kerFunctor Y).map u ≫ (kerPullbackIsoPt f Z).hom := by
  let sndP : Limits.pullback P.p f ⟶ X := pullback.snd P.p f
  let sndZ : Limits.pullback Z.p f ⟶ X := pullback.snd Z.p f
  let homP : kernel P.p ⟶ kernel sndP := kernel.lift sndP
    (pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm))
    (pullback.lift_snd _ _ _)
  let homZ : kernel Z.p ⟶ kernel sndZ := kernel.lift sndZ
    (pullback.lift (kernel.ι Z.p) 0 ((kernel.condition Z.p).trans zero_comp.symm))
    (pullback.lift_snd _ _ _)
  let mapPbU : Limits.pullback P.p f ⟶ Limits.pullback Z.p f := ((PtCat.pullback f).map u).hom
  let kerMapPb : kernel sndP ⟶ kernel sndZ := (PtCat.kerFunctor X).map ((PtCat.pullback f).map u)
  let kerMapU : kernel P.p ⟶ kernel Z.p := (PtCat.kerFunctor Y).map u
  have hKerPb : kerMapPb ≫ kernel.ι sndZ = kernel.ι sndP ≫ mapPbU :=
    (congrArg (· ≫ kernel.ι sndZ) (PtCat.kerFunctor_map _ _)).trans (kernel.lift_ι _ _ _)
  have hKerU : kerMapU ≫ kernel.ι Z.p = kernel.ι P.p ≫ u.hom :=
    (congrArg (· ≫ kernel.ι Z.p) (PtCat.kerFunctor_map _ _)).trans (kernel.lift_ι _ _ _)
  have hPbFst : mapPbU ≫ pullback.fst Z.p f = pullback.fst P.p f ≫ u.hom :=
    (congrArg (· ≫ pullback.fst Z.p f) (PtCat.pullback_map_hom _ _)).trans (pullback.lift_fst _ _ _)
  have hPbSnd : mapPbU ≫ pullback.snd Z.p f = sndP :=
    (congrArg (· ≫ pullback.snd Z.p f) (PtCat.pullback_map_hom _ _)).trans (pullback.lift_snd _ _ _)
  have hHomP : homP ≫ kernel.ι sndP =
      pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm) :=
    kernel.lift_ι _ _ _; have hHomZ : homZ ≫ kernel.ι sndZ =
      pullback.lift (kernel.ι Z.p) 0 ((kernel.condition Z.p).trans zero_comp.symm) :=
    kernel.lift_ι _ _ _
  change homP ≫ kerMapPb = kerMapU ≫ homZ; refine equalizer.hom_ext (pullback.hom_ext
    (by change ((homP ≫ kerMapPb) ≫ kernel.ι sndZ) ≫ pullback.fst Z.p f =
          ((kerMapU ≫ homZ) ≫ kernel.ι sndZ) ≫ pullback.fst Z.p f
        rw [assoc homP kerMapPb, hKerPb, ← assoc homP, hHomP, assoc, hPbFst,
          pullback.lift_fst_assoc, assoc kerMapU homZ, hHomZ, assoc, pullback.lift_fst, hKerU])
    (by change ((homP ≫ kerMapPb) ≫ kernel.ι sndZ) ≫ pullback.snd Z.p f =
          ((kerMapU ≫ homZ) ≫ kernel.ι sndZ) ≫ pullback.snd Z.p f
        rw [assoc homP kerMapPb, hKerPb, ← assoc homP, hHomP, assoc, hPbSnd,
          pullback.lift_snd, assoc kerMapU homZ, hHomZ, assoc, pullback.lift_snd, comp_zero]))

private noncomputable def splitEpiPullbackIso [HasPullbacks C] {X Y : C}
    (f : X ⟶ Y) (s : Y ⟶ X) (hsf : s ≫ f = 𝟙 Y) (P : PtCat Y) :
    P ≅ (PtCat.pullback s).obj ((PtCat.pullback f).obj P) :=
  let pfPt : PtCat X := (PtCat.pullback f).obj P; let psPt : PtCat Y := (PtCat.pullback s).obj pfPt
  let sndP : Limits.pullback P.p f ⟶ X := pfPt.p; let sPf : X ⟶ Limits.pullback P.p f := pfPt.s
  let liftPf : P.obj ⟶ Limits.pullback P.p f :=
    pullback.lift (𝟙 P.obj) (P.p ≫ s) (by rw [id_comp, assoc, hsf, comp_id])
  have hcond_inv : (pullback.fst sndP s ≫ pullback.fst P.p f) ≫ P.p = pullback.snd sndP s := by
    rw [assoc, pullback.condition]; change pullback.fst sndP s ≫ sndP ≫ f = _
    rw [← assoc, pullback.condition (f := sndP) (g := s), assoc, hsf, comp_id]
  let hom0 : P.obj ⟶ Limits.pullback sndP s := pullback.lift liftPf P.p (pullback.lift_snd _ _ _)
  let inv0 : Limits.pullback sndP s ⟶ P.obj := pullback.fst sndP s ≫ pullback.fst P.p f
  have hhom_fst : hom0 ≫ pullback.fst sndP s = liftPf := pullback.lift_fst _ _ _
  have hhom_snd : hom0 ≫ pullback.snd sndP s = P.p := pullback.lift_snd _ _ _
  have hliftPf_fst : liftPf ≫ pullback.fst P.p f = 𝟙 P.obj := pullback.lift_fst _ _ _
  have hliftPf_snd : liftPf ≫ pullback.snd P.p f = P.p ≫ s := pullback.lift_snd _ _ _
  have hps_s_fst : psPt.s ≫ pullback.fst sndP s = s ≫ sPf := pullback.lift_fst _ _ _
  have hps_s_snd : psPt.s ≫ pullback.snd sndP s = 𝟙 Y := pullback.lift_snd _ _ _
  have hpf_s_fst : sPf ≫ pullback.fst P.p f = f ≫ P.s := pullback.lift_fst _ _ _
  have hpf_s_snd : sPf ≫ pullback.snd P.p f = 𝟙 X := pfPt.sec
  let e0 : P.obj ≅ Limits.pullback sndP s :=
    { hom := hom0, inv := inv0
      hom_inv_id := by
        change hom0 ≫ pullback.fst sndP s ≫ pullback.fst P.p f = 𝟙 P.obj
        rw [← assoc hom0, hhom_fst, hliftPf_fst]
      inv_hom_id := pullback.hom_ext (pullback.hom_ext
          (by rw [assoc inv0 hom0, hhom_fst, assoc inv0, hliftPf_fst, comp_id, id_comp])
          (by rw [assoc inv0 hom0, hhom_fst, assoc inv0, hliftPf_snd, ← assoc inv0, hcond_inv,
                id_comp]; exact (pullback.condition (f := sndP) (g := s)).symm))
        (by rw [assoc inv0 hom0, hhom_snd, id_comp, hcond_inv]) }
  PtCat.isoMk e0 hhom_snd (pullback.hom_ext (pullback.hom_ext
      (by change ((P.s ≫ hom0) ≫ pullback.fst sndP s) ≫ pullback.fst P.p f =
            (psPt.s ≫ pullback.fst sndP s) ≫ pullback.fst P.p f
          rw [assoc P.s hom0, hhom_fst, assoc P.s, hliftPf_fst, comp_id, hps_s_fst, assoc s,
            hpf_s_fst, ← assoc s, hsf, id_comp])
      (by change ((P.s ≫ hom0) ≫ pullback.fst sndP s) ≫ pullback.snd P.p f =
            (psPt.s ≫ pullback.fst sndP s) ≫ pullback.snd P.p f
          rw [assoc P.s hom0, hhom_fst, assoc P.s, hliftPf_snd, ← assoc P.s, P.sec, id_comp,
            hps_s_fst, assoc s, hpf_s_snd, comp_id]))
    (by change (P.s ≫ hom0) ≫ pullback.snd sndP s = psPt.s ≫ pullback.snd sndP s
        rw [assoc P.s hom0, hhom_snd, P.sec, hps_s_snd]))

private lemma splitEpiPullbackIso_naturality [HasPullbacks C] {X Y : C}
    (f : X ⟶ Y) (s : Y ⟶ X) (hsf : s ≫ f = 𝟙 Y) {A B : PtCat Y} (u : A ⟶ B) :
    (splitEpiPullbackIso f s hsf A).hom ≫ (PtCat.pullback s).map ((PtCat.pullback f).map u) =
      u ≫ (splitEpiPullbackIso f s hsf B).hom := by
  let sndA : Limits.pullback A.p f ⟶ X := ((PtCat.pullback f).obj A).p
  let sndB : Limits.pullback B.p f ⟶ X := ((PtCat.pullback f).obj B).p
  let homA : A.obj ⟶ Limits.pullback sndA s := (splitEpiPullbackIso f s hsf A).hom.hom
  let homB : B.obj ⟶ Limits.pullback sndB s := (splitEpiPullbackIso f s hsf B).hom.hom
  let mapF : Limits.pullback A.p f ⟶ Limits.pullback B.p f := ((PtCat.pullback f).map u).hom
  let mapS : Limits.pullback sndA s ⟶ Limits.pullback sndB s :=
    ((PtCat.pullback s).map ((PtCat.pullback f).map u)).hom
  have hhomA_fst : homA ≫ pullback.fst sndA s =
      pullback.lift (𝟙 A.obj) (A.p ≫ s) (by rw [id_comp, assoc, hsf, comp_id]) :=
    pullback.lift_fst _ _ _; have hhomA_snd : homA ≫ pullback.snd sndA s = A.p :=
    pullback.lift_snd _ _ _
  have hhomB_fst : homB ≫ pullback.fst sndB s =
      pullback.lift (𝟙 B.obj) (B.p ≫ s) (by rw [id_comp, assoc, hsf, comp_id]) :=
    pullback.lift_fst _ _ _; have hhomB_snd : homB ≫ pullback.snd sndB s = B.p :=
    pullback.lift_snd _ _ _
  have hmapS_fst : mapS ≫ pullback.fst sndB s = pullback.fst sndA s ≫ mapF :=
    (congrArg (· ≫ pullback.fst sndB s)
      (PtCat.pullback_map_hom s ((PtCat.pullback f).map u))).trans (pullback.lift_fst _ _ _)
  have hmapS_snd : mapS ≫ pullback.snd sndB s = pullback.snd sndA s :=
    (congrArg (· ≫ pullback.snd sndB s)
      (PtCat.pullback_map_hom s ((PtCat.pullback f).map u))).trans (pullback.lift_snd _ _ _)
  have hmapF_fst : mapF ≫ pullback.fst B.p f = pullback.fst A.p f ≫ u.hom :=
    (congrArg (· ≫ pullback.fst B.p f) (PtCat.pullback_map_hom f u)).trans (pullback.lift_fst _ _ _)
  have hmapF_snd : mapF ≫ pullback.snd B.p f = pullback.snd A.p f := ((PtCat.pullback f).map u).w_p
  refine PtCat.hom_ext (pullback.hom_ext (pullback.hom_ext
    (by change ((homA ≫ mapS) ≫ pullback.fst sndB s) ≫ pullback.fst B.p f =
          ((u.hom ≫ homB) ≫ pullback.fst sndB s) ≫ pullback.fst B.p f
        rw [assoc homA mapS, hmapS_fst, ← assoc homA, hhomA_fst, assoc _ mapF, hmapF_fst,
          pullback.lift_fst_assoc, id_comp, assoc u.hom homB, hhomB_fst, assoc u.hom,
          pullback.lift_fst, comp_id])
    (by change ((homA ≫ mapS) ≫ pullback.fst sndB s) ≫ pullback.snd B.p f =
          ((u.hom ≫ homB) ≫ pullback.fst sndB s) ≫ pullback.snd B.p f
        rw [assoc homA mapS, hmapS_fst, ← assoc homA, hhomA_fst, assoc _ mapF, hmapF_snd,
          pullback.lift_snd, assoc u.hom homB, hhomB_fst, assoc u.hom, pullback.lift_snd,
          ← assoc, u.w_p]))
    (by change (homA ≫ mapS) ≫ pullback.snd sndB s = (u.hom ≫ homB) ≫ pullback.snd sndB s
        rw [assoc homA mapS, hmapS_snd, hhomA_snd, assoc u.hom homB, hhomB_snd, u.w_p]))

private lemma ker_splitEpiPullbackIso_comp [HasZeroMorphisms C] [HasFiniteLimits C] {X Y : C}
    (f : X ⟶ Y) (s : Y ⟶ X) (hsf : s ≫ f = 𝟙 Y) (P : PtCat Y) :
    (PtCat.kerFunctor Y).map (splitEpiPullbackIso f s hsf P).hom ≫
      (kerPullbackIsoPt s ((PtCat.pullback f).obj P)).inv = (kerPullbackIsoPt f P).hom := by
  let sndP : Limits.pullback P.p f ⟶ X := ((PtCat.pullback f).obj P).p
  let sndS : Limits.pullback sndP s ⟶ Y := pullback.snd sndP s
  let eHom : P.obj ⟶ Limits.pullback sndP s := (splitEpiPullbackIso f s hsf P).hom.hom
  let kerMap : kernel P.p ⟶ kernel sndS :=
    (PtCat.kerFunctor Y).map (splitEpiPullbackIso f s hsf P).hom
  let invS : kernel sndS ⟶ kernel sndP := kernel.lift sndP (kernel.ι sndS ≫ pullback.fst sndP s)
    (by rw [assoc, pullback.condition, ← assoc, kernel.condition sndS, zero_comp])
  let homF : kernel P.p ⟶ kernel sndP := kernel.lift sndP
    (pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm))
    (pullback.lift_snd _ _ _)
  have heHom_fst : eHom ≫ pullback.fst sndP s =
      pullback.lift (𝟙 P.obj) (P.p ≫ s) (by rw [id_comp, assoc, hsf, comp_id]) :=
    pullback.lift_fst _ _ _
  have hKerMap : kerMap ≫ kernel.ι sndS = kernel.ι P.p ≫ eHom :=
    (congrArg (· ≫ kernel.ι sndS) (PtCat.kerFunctor_map _ _)).trans (kernel.lift_ι _ _ _)
  have hInvS : invS ≫ kernel.ι sndP = kernel.ι sndS ≫ pullback.fst sndP s := kernel.lift_ι _ _ _
  have hHomF : homF ≫ kernel.ι sndP =
      pullback.lift (kernel.ι P.p) 0 ((kernel.condition P.p).trans zero_comp.symm) :=
    kernel.lift_ι _ _ _
  change kerMap ≫ invS = homF; refine equalizer.hom_ext (pullback.hom_ext
    (by change ((kerMap ≫ invS) ≫ kernel.ι sndP) ≫ pullback.fst P.p f =
          (homF ≫ kernel.ι sndP) ≫ pullback.fst P.p f
        rw [assoc kerMap invS, hInvS, ← assoc kerMap, hKerMap, assoc (kernel.ι P.p), heHom_fst,
          assoc (kernel.ι P.p), pullback.lift_fst, comp_id, hHomF, pullback.lift_fst])
    (by change ((kerMap ≫ invS) ≫ kernel.ι sndP) ≫ pullback.snd P.p f =
          (homF ≫ kernel.ι sndP) ≫ pullback.snd P.p f
        rw [assoc kerMap invS, hInvS, ← assoc kerMap, hKerMap, assoc (kernel.ι P.p), heHom_fst,
          assoc (kernel.ι P.p), pullback.lift_snd, ← assoc, kernel.condition, zero_comp,
          hHomF, pullback.lift_snd (f := P.p) (g := f)]))

/-- **Cigoli--Gray--Van der Linden**: in any semi-abelian algebraically coherent category `C`,
for every split epimorphism `f : X ⟶ Y` (with section `s : Y ⟶ X` satisfying `s ≫ f = 𝟙 Y`),
the pullback change-of-base functor `PtCat.pullback f : PtCat Y ⥤ PtCat X` preserves binary
coproducts. -/
theorem IsAlgebraicallyCoherent.preservesBinaryCoproducts_pullback_of_splitEpi
    [HasZeroMorphisms C] [HasFiniteLimits C] (hSemi : IsSemiAbelian C)
    (hCoh : IsAlgebraicallyCoherent C) {X Y : C} (f : X ⟶ Y) (s : Y ⟶ X) (hsf : s ≫ f = 𝟙 Y) :
    PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback f) := by
  have := hSemi.hasZeroObject; have := hSemi.hasBinaryCoproducts; have := hSemi.hasPushouts
  let _ : ∀ B : C, HasBinaryCoproducts (PtCat B) := PtCat.hasBinaryCoproducts
  refine ⟨fun {D} ↦ ?_⟩; let P₁ := D.obj ⟨WalkingPair.left⟩; let P₂ := D.obj ⟨WalkingPair.right⟩
  suffices PreservesColimit (pair P₁ P₂) (PtCat.pullback f) from
    preservesColimit_of_iso_diagram (PtCat.pullback f) (diagramIsoPair D).symm
  refine preservesColimit_of_preserves_colimit_cocone (coprodIsCoprod P₁ P₂)
    ((isColimitMapCoconeBinaryCofanEquiv (PtCat.pullback f) coprod.inl coprod.inr).symm ?_)
  let Q₁ := (PtCat.pullback f).obj P₁; let Q₂ := (PtCat.pullback f).obj P₂
  let Q := (PtCat.pullback f).obj (P₁ ⨿ P₂)
  let j₁ : Q₁ ⟶ Q := (PtCat.pullback f).map coprod.inl
  let j₂ : Q₂ ⟶ Q := (PtCat.pullback f).map coprod.inr; let c : Q₁ ⨿ Q₂ ⟶ Q := coprod.desc j₁ j₂
  let e₁ := splitEpiPullbackIso f s hsf P₁; let e₂ := splitEpiPullbackIso f s hsf P₂
  let eP := splitEpiPullbackIso f s hsf (P₁ ⨿ P₂)
  let v : P₁ ⨿ P₂ ⟶ (PtCat.pullback s).obj (Q₁ ⨿ Q₂) :=
    coprod.desc (e₁.hom ≫ (PtCat.pullback s).map (coprod.inl : Q₁ ⟶ Q₁ ⨿ Q₂))
      (e₂.hom ≫ (PtCat.pullback s).map (coprod.inr : Q₂ ⟶ Q₁ ⨿ Q₂))
  have hv_c : v ≫ (PtCat.pullback s).map c = eP.hom := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, assoc, ← (PtCat.pullback s).map_comp, coprod.inl_desc]
        exact splitEpiPullbackIso_naturality f s hsf coprod.inl)
    (by rw [coprod.inr_desc_assoc, assoc, ← (PtCat.pullback s).map_comp, coprod.inr_desc]
        exact splitEpiPullbackIso_naturality f s hsf coprod.inr)
  let kY := PtCat.kerFunctor Y; let kX := PtCat.kerFunctor X
  let rKer : kX.obj Q ⟶ kX.obj (Q₁ ⨿ Q₂) :=
    (kerPullbackIsoPt f (P₁ ⨿ P₂)).inv ≫ kY.map v ≫ (kerPullbackIsoPt s (Q₁ ⨿ Q₂)).inv
  have hnat_inv : ∀ {U V : C} (g : U ⟶ V) {A₁ B₁ : PtCat V} (u : A₁ ⟶ B₁),
      (PtCat.kerFunctor U).map ((PtCat.pullback g).map u) ≫ (kerPullbackIsoPt g B₁).inv =
        (kerPullbackIsoPt g A₁).inv ≫ (PtCat.kerFunctor V).map u := by
    intro U V g A₁ B₁ u; rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
    exact kerPullbackIsoPt_naturality g u
  have hrKer_c : rKer ≫ kX.map c = 𝟙 (kX.obj Q) := by
    dsimp [rKer]
    have hnat_c : (kerPullbackIsoPt s (Q₁ ⨿ Q₂)).inv ≫ kX.map c =
        kY.map ((PtCat.pullback s).map c) ≫ (kerPullbackIsoPt s Q).inv := by
      rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv]; exact (kerPullbackIsoPt_naturality s c).symm
    rw [assoc, assoc, hnat_c, ← assoc (kY.map v), ← kY.map_comp, hv_c,
      ker_splitEpiPullbackIso_comp f s hsf (P₁ ⨿ P₂), Iso.inv_hom_id]
  let dQ : kX.obj Q₁ ⨿ kX.obj Q₂ ⟶ kX.obj (Q₁ ⨿ Q₂) :=
    coprod.desc (kX.map (coprod.inl : Q₁ ⟶ Q₁ ⨿ Q₂)) (kX.map (coprod.inr : Q₂ ⟶ Q₁ ⨿ Q₂))
  have : StrongEpi dQ := (isJointlyStronglyEpi_iff_strongEpi_coprod_desc _ _).mp
    (hCoh.kerFunctor_preserves_jointlyStronglyEpi X _ _ (isJointlyStronglyEpi_coprod_inl_inr Q₁ Q₂))
  have hleg : ∀ {P₀ : PtCat Y} (iP : P₀ ⟶ P₁ ⨿ P₂) (iQ : (PtCat.pullback f).obj P₀ ⟶ Q₁ ⨿ Q₂),
      iQ ≫ c = (PtCat.pullback f).map iP →
      iP ≫ v = (splitEpiPullbackIso f s hsf P₀).hom ≫ (PtCat.pullback s).map iQ →
      kX.map iQ ≫ (kX.map c ≫ rKer) = kX.map iQ := fun iP iQ hiQ hiP ↦ by
    dsimp [rKer]
    rw [← assoc (kX.map iQ), ← kX.map_comp, hiQ, ← assoc (kX.map _), hnat_inv f iP,
      assoc (kerPullbackIsoPt f _).inv, ← assoc (kY.map iP), ← kY.map_comp, hiP, kY.map_comp,
      assoc (kY.map _), hnat_inv s iQ, ← assoc (kY.map _), ker_splitEpiPullbackIso_comp f s hsf _,
      Iso.inv_hom_id_assoc]
  have hdQ_eq : dQ ≫ (kX.map c ≫ rKer) = dQ ≫ 𝟙 (kX.obj (Q₁ ⨿ Q₂)) := by
    rw [comp_id]; exact coprod.hom_ext
      (by dsimp [dQ]; rw [coprod.inl_desc_assoc, coprod.inl_desc]
          exact hleg coprod.inl coprod.inl (coprod.inl_desc j₁ j₂) (coprod.inl_desc _ _))
      (by dsimp [dQ]; rw [coprod.inr_desc_assoc, coprod.inr_desc]
          exact hleg coprod.inr coprod.inr (coprod.inr_desc j₁ j₂) (coprod.inr_desc _ _))
  have : IsIso (kX.map c) := ⟨⟨rKer, (cancel_epi dQ).mp hdQ_eq, hrKer_c⟩⟩
  have : kX.ReflectsIsomorphisms := hSemi.isProtomodular.kerFunctor_reflectsIsomorphisms X
  have : IsIso c := isIso_of_reflects_iso c kX
  exact IsColimit.ofIsoColimit (coprodIsCoprod Q₁ Q₂) (Cocone.ext (asIso c) fun j ↦ by
    rcases j with ⟨_ | _⟩
    · exact coprod.inl_desc j₁ j₂
    · exact coprod.inr_desc j₁ j₂)

/-- Pullback change-of-base along any split epimorphism `[IsSplitEpi f]` preserves binary
coproducts of points in any semi-abelian algebraically coherent category. -/
theorem IsAlgebraicallyCoherent.preservesBinaryCoproducts_pullback_of_isSplitEpi
    [HasZeroMorphisms C] [HasFiniteLimits C] (hSemi : IsSemiAbelian C)
    (hCoh : IsAlgebraicallyCoherent C) {X Y : C} (f : X ⟶ Y) [IsSplitEpi f] :
    PreservesColimitsOfShape (Discrete WalkingPair) (PtCat.pullback f) :=
  IsAlgebraicallyCoherent.preservesBinaryCoproducts_pullback_of_splitEpi hSemi hCoh f
    (section_ f) (IsSplitEpi.id f)

end SplitEpiCoproducts

section ThreeSubobjectsLemma
variable {C : Type u} [Category.{v} C]

private lemma isRegularEpi_of_split [Regular C] {E B : C} (f : E ⟶ B) (s : B ⟶ E)
    (hs : s ≫ f = 𝟙 B) : IsRegularEpi f :=
  have : IsSplitEpi f := IsSplitEpi.mk' ⟨s, hs⟩; isRegularEpi_of_strongEpi f

private lemma exists_hom_effEqRel_r2_r1 [HasZeroMorphisms C] (hH : IsHomological C) [Regular C]
    {R A : C} {r₁ r₂ : R ⟶ A} (hr : IsEffectiveEqRel r₁ r₂) :
    (∃ u : kernel r₂ ⟶
        ((effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk r₁ r₂ hr)).toSubobject : C),
      u ≫ (effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk r₁ r₂ hr)).toSubobject.arrow =
        kernel.ι r₂ ≫ r₁) ∧
    (∃ v : ((effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk r₁ r₂ hr)).toSubobject : C) ⟶
        kernel r₂,
      v ≫ (kernel.ι r₂ ≫ r₁) =
        (effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk r₁ r₂ hr)).toSubobject.arrow) := by
  obtain ⟨σR, hσR₁, hσR₂⟩ := hr.isInternalEqRel.symm; have := hr.isNormalMono_kernel_comp.mono
  let NX := effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk r₁ r₂ hr)
  have hNX : NX.toSubobject = Subobject.mk (kernel.ι r₁ ≫ r₂) := by
    dsimp only [NX]; rw [effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp hH r₁ r₂ hr,
      NormalSubobject.toSubobject_mk_of_mono]
  have hw₁ : (kernel.ι r₂ ≫ σR) ≫ r₁ = 0 := by rw [assoc, hσR₁, kernel.condition]
  have hw₂ : (kernel.ι r₁ ≫ σR) ≫ r₂ = 0 := by rw [assoc, hσR₂, kernel.condition]
  let l₁ := kernel.lift r₁ (kernel.ι r₂ ≫ σR) hw₁; let l₂ := kernel.lift r₂ (kernel.ι r₁ ≫ σR) hw₂
  have hl₁ : l₁ ≫ (kernel.ι r₁ ≫ r₂) = kernel.ι r₂ ≫ r₁ := by
    dsimp only [l₁]; rw [← assoc, kernel.lift_ι, assoc, hσR₂]
  have hl₂ : l₂ ≫ (kernel.ι r₂ ≫ r₁) = kernel.ι r₁ ≫ r₂ := by
    dsimp only [l₂]; rw [← assoc, kernel.lift_ι, assoc, hσR₁]
  exact ⟨⟨l₁ ≫ (Subobject.underlyingIso (kernel.ι r₁ ≫ r₂)).inv ≫ Subobject.ofLE _ _ hNX.ge,
      by rw [assoc, assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow, hl₁]⟩,
    ⟨Subobject.ofLE _ _ hNX.le ≫ (Subobject.underlyingIso (kernel.ι r₁ ≫ r₂)).hom ≫ l₂,
      by rw [assoc, assoc, hl₂, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]⟩⟩

private lemma exists_hom_effEqRel_s1_s2 [HasZeroMorphisms C] (hH : IsHomological C) [Regular C]
    {S A : C} {s₁ s₂ : S ⟶ A} (hs : IsEffectiveEqRel s₁ s₂) :
    (∃ u : kernel s₁ ⟶
        ((effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk s₁ s₂ hs)).toSubobject : C),
      u ≫ (effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk s₁ s₂ hs)).toSubobject.arrow =
        kernel.ι s₁ ≫ s₂) ∧
    (∃ v : ((effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk s₁ s₂ hs)).toSubobject : C) ⟶
        kernel s₁,
      v ≫ (kernel.ι s₁ ≫ s₂) =
        (effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk s₁ s₂ hs)).toSubobject.arrow) := by
  have := hs.isNormalMono_kernel_comp.mono
  let NY := effEqRelOrderIsoNormalSubobject hH A (EffEqRel.mk s₁ s₂ hs)
  have hNY : NY.toSubobject = Subobject.mk (kernel.ι s₁ ≫ s₂) := by
    dsimp only [NY]; rw [effEqRelOrderIsoNormalSubobject_mk_eq_kernel_comp hH s₁ s₂ hs,
      NormalSubobject.toSubobject_mk_of_mono]
  exact ⟨⟨(Subobject.underlyingIso (kernel.ι s₁ ≫ s₂)).inv ≫ Subobject.ofLE _ _ hNY.ge,
      by rw [assoc, Subobject.ofLE_arrow, Subobject.underlyingIso_arrow]⟩,
    ⟨Subobject.ofLE _ _ hNY.le ≫ (Subobject.underlyingIso (kernel.ι s₁ ≫ s₂)).hom,
      by rw [assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]⟩⟩

private lemma huqCooperate_huqComm_of_effEqRel [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] (hSemi : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C)
    {R S A W : C} {r₁ r₂ : R ⟶ A} {s₁ s₂ : S ⟶ A}
    (hr : IsEffectiveEqRel r₁ r₂) (hs : IsEffectiveEqRel s₁ s₂) {w : W ⟶ A}
    (hcoop : HuqCooperate (kernel.ι (coprodToProd (kernel r₂) (kernel s₁)) ≫
      coprod.desc (kernel.ι r₂ ≫ r₁) (kernel.ι s₁ ≫ s₂)) w) :
    HuqCooperate (huqComm hSemi
      (effEqRelOrderIsoNormalSubobject hSemi.isHomological A (EffEqRel.mk r₁ r₂ hr)).toSubobject
      (effEqRelOrderIsoNormalSubobject hSemi.isHomological A
        (EffEqRel.mk s₁ s₂ hs)).toSubobject).toSubobject.arrow w := by
  have : Regular C := hSemi.regular; have : HasZeroObject C := hSemi.hasZeroObject
  have : HasPushouts C := hSemi.hasPushouts; have : HasCokernels C := hSemi.hasCokernels
  let _ : ∀ B : C, HasBinaryCoproducts (PtCat B) := PtCat.hasBinaryCoproducts
  obtain ⟨δR, hδR₁, hδR₂⟩ := hr.isInternalEqRel.refl
  obtain ⟨δS, hδS₁, hδS₂⟩ := hs.isInternalEqRel.refl
  let NX := effEqRelOrderIsoNormalSubobject hSemi.isHomological A (EffEqRel.mk r₁ r₂ hr)
  let NY := effEqRelOrderIsoNormalSubobject hSemi.isHomological A (EffEqRel.mk s₁ s₂ hs)
  obtain ⟨⟨uX, huX⟩, ⟨vX, hvX⟩⟩ := exists_hom_effEqRel_r2_r1 hSemi.isHomological hr
  obtain ⟨⟨uY, huY⟩, ⟨vY, hvY⟩⟩ := exists_hom_effEqRel_s1_s2 hSemi.isHomological hs
  let PR : PtCat A := ⟨R, r₂, δR, hδR₂⟩; let PS : PtCat A := ⟨S, s₁, δS, hδS₁⟩
  let PRS : PtCat A := ⟨pullback r₂ s₁, pullback.fst r₂ s₁ ≫ r₂,
    pullback.lift δR δS (hδR₂.trans hδS₁.symm), by rw [pullback.lift_fst_assoc, hδR₂]⟩
  let i₁ : PR ⟶ PRS := ⟨pullback.lift (𝟙 R) (r₂ ≫ δS) (by rw [id_comp, assoc, hδS₁, comp_id]),
    by dsimp [PR, PRS]; rw [pullback.lift_fst_assoc, id_comp],
    pullback.hom_ext (by dsimp [PR, PRS]; simp only [assoc, pullback.lift_fst, comp_id])
      (by dsimp [PR, PRS]; simp only [assoc, pullback.lift_snd, reassoc_of% hδR₂])⟩
  let i₂ : PS ⟶ PRS := ⟨pullback.lift (s₁ ≫ δR) (𝟙 S) (by rw [assoc, hδR₂, comp_id, id_comp]),
    by dsimp [PS, PRS]; rw [pullback.lift_fst_assoc, assoc, hδR₂, comp_id],
    pullback.hom_ext (by dsimp [PS, PRS]; simp only [assoc, pullback.lift_fst, reassoc_of% hδS₁])
      (by dsimp [PS, PRS]; simp only [assoc, pullback.lift_snd, comp_id])⟩
  let Zpt : PtCat A := ⟨PRS.obj ⨯ A, prod.fst ≫ PRS.p, prod.lift PRS.s (𝟙 A),
    by rw [prod.lift_fst_assoc, PRS.sec]⟩
  let u₁ : PR ⟶ Zpt := ⟨prod.lift i₁.hom r₁, by dsimp [Zpt]; rw [prod.lift_fst_assoc, i₁.w_p],
    prod.hom_ext (by dsimp [PR, Zpt]; rw [assoc, prod.lift_fst, i₁.w_s, prod.lift_fst])
      (by dsimp [PR, Zpt]; rw [assoc, prod.lift_snd, hδR₁, prod.lift_snd])⟩
  let u₂ : PS ⟶ Zpt := ⟨prod.lift i₂.hom s₂, by dsimp [Zpt]; rw [prod.lift_fst_assoc, i₂.w_p],
    prod.hom_ext (by dsimp [PS, Zpt]; rw [assoc, prod.lift_fst, i₂.w_s, prod.lift_fst])
      (by dsimp [PS, Zpt]; rw [assoc, prod.lift_snd, hδS₂, prod.lift_snd])⟩
  let P : PtCat A := PR ⨿ PS; let inlP : PR ⟶ P := coprod.inl; let inrP : PS ⟶ P := coprod.inr
  let c : P ⟶ PRS := coprod.desc i₁ i₂; let uP : P ⟶ Zpt := coprod.desc u₁ u₂
  let ψ : P.obj ⟶ A := uP.hom ≫ prod.snd
  have : IsRegularEpi ψ := isRegularEpi_of_split ψ P.s
    (by dsimp [ψ]; rw [← assoc, uP.w_s]; exact prod.lift_snd _ _)
  have hinl_ψ : inlP.hom ≫ ψ = r₁ := by
    have h1 : inlP.hom ≫ uP.hom = u₁.hom := congrArg PtCat.Hom.hom (coprod.inl_desc u₁ u₂)
    dsimp [ψ]; rw [← assoc, h1]; exact prod.lift_snd _ _
  have hinr_ψ : inrP.hom ≫ ψ = s₂ := by
    have h2 : inrP.hom ≫ uP.hom = u₂.hom := congrArg PtCat.Hom.hom (coprod.inr_desc u₁ u₂)
    dsimp [ψ]; rw [← assoc, h2]; exact prod.lift_snd _ _
  let eKRS : kernel PRS.p ≅ kernel r₂ ⨯ kernel s₁ :=
    { hom := prod.lift
        (kernel.lift r₂ (kernel.ι PRS.p ≫ pullback.fst r₂ s₁)
          (by dsimp [PRS]; rw [assoc]; exact kernel.condition PRS.p))
        (kernel.lift s₁ (kernel.ι PRS.p ≫ pullback.snd r₂ s₁)
          (by dsimp [PRS]; rw [assoc, ← pullback.condition]; exact kernel.condition PRS.p))
      inv := kernel.lift PRS.p
        (pullback.lift (prod.fst ≫ kernel.ι r₂) (prod.snd ≫ kernel.ι s₁)
          (by rw [assoc, kernel.condition, comp_zero, assoc, kernel.condition, comp_zero]))
        (by dsimp [PRS]; rw [pullback.lift_fst_assoc, assoc, kernel.condition, comp_zero])
      hom_inv_id := (cancel_mono (kernel.ι PRS.p)).mp <| pullback.hom_ext
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_fst, prod.lift_fst_assoc,
              kernel.lift_ι, id_comp])
        (by rw [assoc, assoc, kernel.lift_ι_assoc, pullback.lift_snd, prod.lift_snd_assoc,
              kernel.lift_ι, id_comp])
      inv_hom_id := prod.hom_ext
        ((cancel_mono (kernel.ι r₂)).mp <| by rw [assoc, assoc, prod.lift_fst_assoc, kernel.lift_ι,
          kernel.lift_ι_assoc, pullback.lift_fst, id_comp])
        ((cancel_mono (kernel.ι s₁)).mp <| by rw [assoc, assoc, prod.lift_snd_assoc, kernel.lift_ι,
          kernel.lift_ι_assoc, pullback.lift_snd, id_comp]) }
  let j₁ := kernel.lift P.p (kernel.ι r₂ ≫ inlP.hom) (by rw [assoc, inlP.w_p, kernel.condition])
  let j₂ := kernel.lift P.p (kernel.ι s₁ ≫ inrP.hom) (by rw [assoc, inrP.w_p, kernel.condition])
  let dK : kernel r₂ ⨿ kernel s₁ ⟶ kernel P.p := coprod.desc j₁ j₂
  have : StrongEpi dK := (isJointlyStronglyEpi_iff_strongEpi_coprod_desc j₁ j₂).mp
    (hCoh.kerFunctor_preserves_jointlyStronglyEpi A inlP inrP
      (isJointlyStronglyEpi_coprod_inl_inr PR PS))
  have hdK_reg : IsRegularEpi dK := isRegularEpi_of_strongEpi dK
  let cKer := kernel.lift PRS.p (kernel.ι P.p ≫ c.hom) (by rw [assoc, c.w_p, kernel.condition])
  let k₁ : kernel P.p ⟶ kernel r₂ ⨯ kernel s₁ := cKer ≫ eKRS.hom
  have hj₁_k₁ : j₁ ≫ k₁ = prod.lift (𝟙 (kernel r₂)) 0 := by
    have h_inl : inlP.hom ≫ c.hom = i₁.hom := congrArg PtCat.Hom.hom (coprod.inl_desc i₁ i₂)
    have hc1 : j₁ ≫ cKer = kernel.lift PRS.p (kernel.ι r₂ ≫ i₁.hom)
        (by rw [assoc, i₁.w_p, kernel.condition]) := (cancel_mono (kernel.ι PRS.p)).mp (by
      dsimp only [j₁, cKer]; rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, h_inl,
        kernel.lift_ι])
    dsimp only [k₁]; rw [← assoc, hc1]; exact prod.hom_ext
      ((cancel_mono (kernel.ι r₂)).mp <| by dsimp [eKRS, i₁]; rw [assoc, assoc,
        prod.lift_fst_assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, pullback.lift_fst,
        comp_id, prod.lift_fst, id_comp])
      ((cancel_mono (kernel.ι s₁)).mp <| by dsimp [eKRS, i₁]; rw [assoc, assoc,
        prod.lift_snd_assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, pullback.lift_snd,
        ← assoc, kernel.condition, zero_comp, prod.lift_snd, zero_comp])
  have hj₂_k₁ : j₂ ≫ k₁ = prod.lift 0 (𝟙 (kernel s₁)) := by
    have h_inr : inrP.hom ≫ c.hom = i₂.hom := congrArg PtCat.Hom.hom (coprod.inr_desc i₁ i₂)
    have hc2 : j₂ ≫ cKer = kernel.lift PRS.p (kernel.ι s₁ ≫ i₂.hom)
        (by rw [assoc, i₂.w_p, kernel.condition]) := (cancel_mono (kernel.ι PRS.p)).mp (by
      dsimp only [j₂, cKer]; rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, h_inr,
        kernel.lift_ι])
    dsimp only [k₁]; rw [← assoc, hc2]; exact prod.hom_ext
      ((cancel_mono (kernel.ι r₂)).mp <| by dsimp [eKRS, i₂]; rw [assoc, assoc,
        prod.lift_fst_assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, pullback.lift_fst,
        ← assoc, kernel.condition, zero_comp, prod.lift_fst, zero_comp])
      ((cancel_mono (kernel.ι s₁)).mp <| by dsimp [eKRS, i₂]; rw [assoc, assoc,
        prod.lift_snd_assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc, pullback.lift_snd,
        comp_id, prod.lift_snd, id_comp])
  have hdK_k₁ : dK ≫ k₁ = coprodToProd (kernel r₂) (kernel s₁) := coprod.hom_ext
    (by dsimp only [dK]; rw [coprod.inl_desc_assoc, hj₁_k₁, inl_coprodToProd])
    (by dsimp only [dK]; rw [coprod.inr_desc_assoc, hj₂_k₁, inr_coprodToProd])
  let K₀ := kernel (coprodToProd (kernel r₂) (kernel s₁))
  let rK : K₀ ⟶ kernel k₁ := kernel.lift k₁ (kernel.ι (coprodToProd (kernel r₂) (kernel s₁)) ≫ dK)
    (by rw [assoc, hdK_k₁, kernel.condition])
  have hpb_rK : IsPullback (kernel.ι (coprodToProd (kernel r₂) (kernel s₁))) rK
      dK (kernel.ι k₁) := ⟨⟨(kernel.lift_ι _ _ _).symm⟩, ⟨PullbackCone.IsLimit.mk
    (kernel.lift_ι _ _ _).symm (fun s ↦ kernel.lift (coprodToProd (kernel r₂) (kernel s₁)) s.fst
      (by rw [← hdK_k₁, ← assoc, s.condition, assoc, kernel.condition, comp_zero]))
    (fun _ ↦ kernel.lift_ι _ _ _) (fun s ↦ (cancel_mono (kernel.ι k₁)).mp (by
      rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, s.condition]))
    (fun _ _ hm₁ _ ↦ equalizer.hom_ext (hm₁.trans (kernel.lift_ι _ _ _).symm))⟩⟩
  have : IsRegularEpi rK :=
    Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb_rK hdK_reg
  have hmKerC_w : (kernel.ι k₁ ≫ kernel.ι P.p) ≫ c.hom = 0 := by
    have hker : kernel.ι P.p ≫ c.hom = k₁ ≫ eKRS.inv ≫ kernel.ι PRS.p := by
      dsimp only [k₁, cKer]; rw [assoc, eKRS.hom_inv_id_assoc, kernel.lift_ι]
    rw [assoc, hker, ← assoc, ← assoc, kernel.condition, zero_comp, zero_comp]
  let mKerC : kernel k₁ ⟶ kernel c.hom := kernel.lift c.hom (kernel.ι k₁ ≫ kernel.ι P.p) hmKerC_w
  have hmKerC_ι : mKerC ≫ kernel.ι c.hom = kernel.ι k₁ ≫ kernel.ι P.p := kernel.lift_ι _ _ _
  have hnKerC_w0 : kernel.ι c.hom ≫ P.p = 0 := by rw [← c.w_p, kernel.condition_assoc, zero_comp]
  let lKerP : kernel c.hom ⟶ kernel P.p := kernel.lift P.p (kernel.ι c.hom) hnKerC_w0
  have hlKerP_ι : lKerP ≫ kernel.ι P.p = kernel.ι c.hom := kernel.lift_ι _ _ _
  have hnKerC_w : lKerP ≫ k₁ = 0 := by
    have h0 : lKerP ≫ cKer = 0 := (cancel_mono (kernel.ι PRS.p)).mp (by
      dsimp only [cKer]; rw [assoc, kernel.lift_ι, ← assoc, hlKerP_ι, kernel.condition, zero_comp])
    dsimp only [k₁]; rw [← assoc, h0, zero_comp]
  let nKerC : kernel c.hom ⟶ kernel k₁ := kernel.lift k₁ lKerP hnKerC_w
  have hnKerC_ι : nKerC ≫ kernel.ι k₁ = lKerP := kernel.lift_ι _ _ _
  let eKerC : kernel k₁ ≅ kernel c.hom :=
    { hom := mKerC, inv := nKerC
      hom_inv_id := (cancel_mono (kernel.ι k₁)).mp ((cancel_mono (kernel.ι P.p)).mp (by
        rw [assoc, assoc, ← assoc nKerC (kernel.ι k₁), hnKerC_ι, hlKerP_ι, hmKerC_ι, id_comp]))
      inv_hom_id := (cancel_mono (kernel.ι c.hom)).mp (by
        rw [assoc, hmKerC_ι, ← assoc, hnKerC_ι, hlKerP_ι, id_comp]) }
  have hκ_eq : rK ≫ eKerC.hom ≫ (kernel.ι c.hom ≫ ψ) =
      kernel.ι (coprodToProd (kernel r₂) (kernel s₁)) ≫
        coprod.desc (kernel.ι r₂ ≫ r₁) (kernel.ι s₁ ≫ s₂) := by
    have h2 : dK ≫ (kernel.ι P.p ≫ ψ) = coprod.desc (kernel.ι r₂ ≫ r₁) (kernel.ι s₁ ≫ s₂) :=
      coprod.hom_ext
        (by dsimp only [dK, j₁]; rw [coprod.inl_desc_assoc, ← assoc (kernel.lift _ _ _),
              kernel.lift_ι, assoc, hinl_ψ, coprod.inl_desc])
        (by dsimp only [dK, j₂]; rw [coprod.inr_desc_assoc, ← assoc (kernel.lift _ _ _),
              kernel.lift_ι, assoc, hinr_ψ, coprod.inr_desc])
    have hrK_ι : rK ≫ kernel.ι k₁ = kernel.ι (coprodToProd (kernel r₂) (kernel s₁)) ≫ dK :=
      kernel.lift_ι _ _ _
    change rK ≫ mKerC ≫ (kernel.ι c.hom ≫ ψ) = _
    rw [← assoc mKerC, hmKerC_ι, assoc, ← assoc rK, hrK_ι, assoc, h2]
  obtain ⟨M, hM⟩ := Subobject.exists_normal_of_regularEpi hSemi ψ (NormalSubobject.ofKernel c.hom)
  have hM' : M.toSubobject = (Subobject.«exists» ψ).obj (kernelSubobject c.hom) :=
    hM.trans (congrArg (Subobject.«exists» ψ).obj (NormalSubobject.toSubobject_ofKernel c.hom))
  let eIm : (kernelSubobject c.hom : C) ⟶
      ((Subobject.«exists» ψ).obj (kernelSubobject c.hom) : C) :=
    factorThruImage ((kernelSubobject c.hom).arrow ≫ ψ) ≫
      (Subobject.existsIsoImage ψ (kernelSubobject c.hom)).inv
  have heIm_fac : eIm ≫ ((Subobject.«exists» ψ).obj (kernelSubobject c.hom)).arrow =
      (kernelSubobject c.hom).arrow ≫ ψ :=
    (Subobject.imageFactorisation ψ (kernelSubobject c.hom)).F.fac
  let qM_e : kernel c.hom ⟶ (M.toSubobject : C) :=
    (kernelSubobjectIso c.hom).inv ≫ eIm ≫ Subobject.ofLE _ _ hM'.ge
  have : StrongEpi qM_e := by
    have : IsIso (Subobject.ofLE _ _ hM'.ge) := (Subobject.isoOfEq _ _ hM'.symm).isIso_hom
    have : StrongEpi eIm := strongEpi_comp _ _
    have : StrongEpi ((kernelSubobjectIso c.hom).inv ≫ eIm) := strongEpi_comp _ _
    dsimp only [qM_e]; rw [← assoc]; exact strongEpi_comp _ _
  have hqM_e_fac : qM_e ≫ M.toSubobject.arrow = kernel.ι c.hom ≫ ψ := by
    dsimp only [qM_e]
    rw [assoc, assoc, Subobject.ofLE_arrow, heIm_fac, kernelSubobject_arrow'_assoc]
  let p_higgins : K₀ ⟶ (M.toSubobject : C) := rK ≫ eKerC.hom ≫ qM_e
  have : IsIso eKerC.hom := eKerC.isIso_hom
  have : StrongEpi (eKerC.hom ≫ qM_e) := strongEpi_comp _ _
  have : StrongEpi p_higgins := strongEpi_comp _ _
  have : IsRegularEpi p_higgins := isRegularEpi_of_strongEpi p_higgins
  have hp_fac : p_higgins ≫ M.toSubobject.arrow =
      kernel.ι (coprodToProd (kernel r₂) (kernel s₁)) ≫
        coprod.desc (kernel.ι r₂ ≫ r₁) (kernel.ι s₁ ≫ s₂) := by
    dsimp only [p_higgins]; rw [assoc, assoc, hqM_e_fac, hκ_eq]
  have hM_eq : M = huqComm hSemi NX.toSubobject NY.toSubobject := by
    refine le_antisymm ?_ ?_
    · obtain ⟨Q, q, _, hq⟩ := IsHomological.exists_regularEpi_ofKernel hSemi.isHomological
        (huqComm hSemi NX.toSubobject NY.toSubobject)
      have hXYq := (huqComm_le_ofKernel_iff hSemi NX.toSubobject NY.toSubobject q).mp hq.ge
      have hcoop_q : HuqCooperate ((kernel.ι r₂ ≫ r₁) ≫ q) ((kernel.ι s₁ ≫ s₂) ≫ q) := by
        have h' := hXYq.comp_left uX uY; rwa [← assoc uX, huX, ← assoc uY, huY] at h'
      have h0 := (huqCooperate_iff_kernel_coprodToProd_comp_eq_zero hSemi.isProtomodular _ _).mp
        hcoop_q
      have hd : coprod.desc ((kernel.ι r₂ ≫ r₁) ≫ q) ((kernel.ι s₁ ≫ s₂) ≫ q) =
          coprod.desc (kernel.ι r₂ ≫ r₁) (kernel.ι s₁ ≫ s₂) ≫ q :=
        coprod.hom_ext (by simp) (by simp)
      rw [hd, ← assoc] at h0
      have hM_q : M.toSubobject.arrow ≫ q = 0 :=
        (cancel_epi p_higgins).mp (by rw [← assoc, hp_fac, h0, comp_zero])
      rw [← hq, ← NormalSubobject.toSubobject.le_iff_le, NormalSubobject.toSubobject_ofKernel]
      exact le_kernelSubobject q M.toSubobject hM_q
    · obtain ⟨Q, q, _, hq⟩ := IsHomological.exists_regularEpi_ofKernel hSemi.isHomological M
      rw [← hq, huqComm_le_ofKernel_iff]
      have hd : coprod.desc ((kernel.ι r₂ ≫ r₁) ≫ q) ((kernel.ι s₁ ≫ s₂) ≫ q) =
          coprod.desc (kernel.ι r₂ ≫ r₁) (kernel.ι s₁ ≫ s₂) ≫ q :=
        coprod.hom_ext (by simp) (by simp)
      have hMq : M.toSubobject.arrow ≫ q = 0 := by
        rw [← hq, NormalSubobject.toSubobject_ofKernel, kernelSubobject_arrow_comp]
      have hκ_q : kernel.ι (coprodToProd (kernel r₂) (kernel s₁)) ≫
          coprod.desc ((kernel.ι r₂ ≫ r₁) ≫ q) ((kernel.ι s₁ ≫ s₂) ≫ q) = 0 := by
        rw [hd, ← assoc, ← hp_fac, assoc, hMq, comp_zero]
      have h' := ((huqCooperate_iff_kernel_coprodToProd_comp_eq_zero hSemi.isProtomodular _ _).mpr
        hκ_q).comp_left vX vY
      rwa [← assoc vX, hvX, ← assoc vY, hvY] at h'
  rw [← hp_fac] at hcoop
  have hcoopM := hcoop.of_comp_regularEpi_left hSemi.isProtomodular
  rwa [hM_eq] at hcoopM

private noncomputable abbrev freePt [HasZeroMorphisms C] [HasBinaryCoproducts C] (U Z₀ : C) :
    PtCat Z₀ := ⟨U ⨿ Z₀, coprod.desc 0 (𝟙 Z₀), coprod.inr, coprod.inr_desc 0 (𝟙 Z₀)⟩

private noncomputable abbrev freePtMap [HasZeroMorphisms C] [HasBinaryCoproducts C]
    {U V : C} (Z₀ : C) (f : U ⟶ V) : freePt U Z₀ ⟶ freePt V Z₀ :=
  ⟨coprod.map f (𝟙 Z₀), coprod.hom_ext (by simp) (by simp), by simp⟩

private noncomputable abbrev freePtKerLift [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] {U V : C} (Z₀ : C) (f : U ⟶ V) :
    kernel (freePt U Z₀).p ⟶ kernel (freePt V Z₀).p :=
  kernel.lift (freePt V Z₀).p (kernel.ι (freePt U Z₀).p ≫ coprod.map f (𝟙 Z₀))
    (by rw [assoc, (freePtMap Z₀ f).w_p, kernel.condition])

private lemma coprod_map_comp_map [HasBinaryCoproducts C] {U₁ U₂ U₃ V₁ V₂ V₃ : C}
    (f₁ : U₁ ⟶ U₂) (g₁ : V₁ ⟶ V₂) (f₂ : U₂ ⟶ U₃) (g₂ : V₂ ⟶ V₃) :
    coprod.map f₁ g₁ ≫ coprod.map f₂ g₂ = coprod.map (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  coprod.hom_ext (by simp) (by simp)

private lemma coprod_map_comp_desc [HasBinaryCoproducts C] {U₁ U₂ V₁ V₂ W : C}
    (f : U₁ ⟶ U₂) (g : V₁ ⟶ V₂) (a : U₂ ⟶ W) (b : V₂ ⟶ W) :
    coprod.map f g ≫ coprod.desc a b = coprod.desc (f ≫ a) (g ≫ b) :=
  coprod.hom_ext (by simp) (by simp)

private lemma freePtKerLift_comp [HasZeroMorphisms C] [HasFiniteLimits C] [HasBinaryCoproducts C]
    {U V W : C} (Z₀ : C) (f : U ⟶ V) (g : V ⟶ W) :
    freePtKerLift Z₀ f ≫ freePtKerLift Z₀ g = freePtKerLift Z₀ (f ≫ g) :=
  (cancel_mono (kernel.ι (freePt W Z₀).p)).mp <| by
    dsimp [freePtKerLift]; rw [assoc, kernel.lift_ι, kernel.lift_ι_assoc, assoc,
      coprod_map_comp_map, id_comp, kernel.lift_ι]

private lemma freePtKerLift_id [HasZeroMorphisms C] [HasFiniteLimits C] [HasBinaryCoproducts C]
    (U Z₀ : C) : freePtKerLift Z₀ (𝟙 U) = 𝟙 (kernel (freePt U Z₀).p) :=
  (cancel_mono (kernel.ι (freePt U Z₀).p)).mp <| by
    dsimp [freePtKerLift]; rw [kernel.lift_ι, coprod.map_id_id, comp_id, id_comp]

private lemma freePtKerLift_zero [HasZeroMorphisms C] [HasFiniteLimits C] [HasBinaryCoproducts C]
    (U V Z₀ : C) : freePtKerLift Z₀ (0 : U ⟶ V) = 0 :=
  (cancel_mono (kernel.ι (freePt V Z₀).p)).mp <| by
    dsimp [freePtKerLift]; rw [kernel.lift_ι, zero_comp]
    have h0 : coprod.map (0 : U ⟶ V) (𝟙 Z₀) = (freePt U Z₀).p ≫ coprod.inr :=
      coprod.hom_ext (by simp) (by simp)
    rw [h0, kernel.condition_assoc, zero_comp]

private lemma freePtKerLift_comp_desc [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] {U V A : C} (Z₀ : C) (f : U ⟶ V) (v : V ⟶ A) (z : Z₀ ⟶ A) :
    freePtKerLift Z₀ f ≫ (kernel.ι (freePt V Z₀).p ≫ coprod.desc v z) =
      kernel.ι (freePt U Z₀).p ≫ coprod.desc (f ≫ v) z := by
  dsimp [freePtKerLift]; rw [← assoc, kernel.lift_ι, assoc, coprod_map_comp_desc, id_comp]

private lemma isJointlyStronglyEpi_freePtMap [HasZeroMorphisms C] [HasPullbacks C]
    [HasBinaryCoproducts C] (X₀ Y₀ Z₀ : C) :
    IsJointlyStronglyEpi (freePtMap Z₀ (coprod.inl : X₀ ⟶ X₀ ⨿ Y₀))
      (freePtMap Z₀ (coprod.inr : Y₀ ⟶ X₀ ⨿ Y₀)) := by
  rw [isJointlyStronglyEpi_iff]; intro M m _ ⟨u, hu⟩ ⟨v, hv⟩
  have : Mono m.hom := (PtCat.mono_iff_mono_hom m).mp inferInstance
  let r := coprod.desc (coprod.desc (coprod.inl ≫ u.hom) (coprod.inl ≫ v.hom)) M.s
  have hu' : u.hom ≫ m.hom = coprod.map (coprod.inl : X₀ ⟶ X₀ ⨿ Y₀) (𝟙 Z₀) :=
    congrArg PtCat.Hom.hom hu
  have hv' : v.hom ≫ m.hom = coprod.map (coprod.inr : Y₀ ⟶ X₀ ⨿ Y₀) (𝟙 Z₀) :=
    congrArg PtCat.Hom.hom hv
  have hrm : r ≫ m.hom = 𝟙 ((X₀ ⨿ Y₀) ⨿ Z₀) := coprod.hom_ext
    (coprod.hom_ext
      (by dsimp only [r]; rw [coprod.inl_desc_assoc (coprod.desc _ _) M.s, coprod.inl_desc_assoc,
            assoc, hu']; simp)
      (by dsimp only [r]; rw [coprod.inl_desc_assoc (coprod.desc _ _) M.s, coprod.inr_desc_assoc,
            assoc, hv']; simp))
    (by dsimp only [r]; rw [coprod.inr_desc_assoc, m.w_s]; simp)
  have : IsIso m.hom := ⟨⟨r, (cancel_mono m.hom).mp (by rw [assoc, hrm, comp_id, id_comp]), hrm⟩⟩
  exact PtCat.isIso_of_isIso_hom m

private lemma freeKer_comp_eq_of_huqCooperate [HasZeroMorphisms C] [HasFiniteLimits C]
    [HasBinaryCoproducts C] {U Z₀ A Q : C} (u : U ⟶ A) (z : Z₀ ⟶ A) (q : A ⟶ Q)
    (hc : HuqCooperate (u ≫ q) (z ≫ q)) :
    (kernel.ι (freePt U Z₀).p ≫ coprod.desc u z) ≫ q =
      (kernel.ι (freePt U Z₀).p ≫ coprod.desc u 0) ≫ q := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := hc
  have hd1 : coprod.desc u z ≫ q = coprodToProd U Z₀ ≫ φ := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, inl_coprodToProd_assoc, hφ₁])
    (by rw [coprod.inr_desc_assoc, inr_coprodToProd_assoc, hφ₂])
  have hd2 : coprod.desc u (0 : Z₀ ⟶ A) ≫ q =
      coprod.desc (𝟙 U) 0 ≫ prod.lift (𝟙 U) 0 ≫ φ := coprod.hom_ext
    (by rw [coprod.inl_desc_assoc, coprod.inl_desc_assoc, id_comp, hφ₁])
    (by rw [coprod.inr_desc_assoc, zero_comp, coprod.inr_desc_assoc, zero_comp])
  have hctp : kernel.ι (freePt U Z₀).p ≫ coprodToProd U Z₀ =
      kernel.ι (freePt U Z₀).p ≫ coprod.desc (𝟙 U) 0 ≫ prod.lift (𝟙 U) 0 := prod.hom_ext
    (by rw [assoc, assoc, assoc, prod.lift_fst, comp_id]
        congr 1; exact coprod.hom_ext (by simp) (by simp))
    (by rw [assoc, assoc, assoc, prod.lift_snd, comp_zero, comp_zero]
        have hs : coprodToProd U Z₀ ≫ prod.snd = (freePt U Z₀).p :=
          coprod.hom_ext (by simp) (by simp)
        rw [hs, kernel.condition])
  rw [assoc, hd1, ← assoc, hctp, assoc, assoc, ← hd2, ← assoc]

private lemma smithConnector_eval [HasZeroMorphisms C] [HasPullbacks C]
    {D FFX FFY FF A Q₁ Q₂ : C} (τ : D ⟶ FF) (k₁ : FFX ⟶ FF) (k₂ : FFY ⟶ FF)
    (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂) (a b c : FF ⟶ A) (f₁ : FFX ⟶ A) (c₂ : FFY ⟶ A)
    (hab : a ≫ q₁ = b ≫ q₁) (hbc : b ≫ q₂ = c ≫ q₂)
    (hk₁a : k₁ ≫ a = f₁) (hk₁b : k₁ ≫ b = k₁ ≫ c) (hk₂a : k₂ ≫ a = k₂ ≫ b) (hk₂c : k₂ ≫ c = c₂)
    (hτa : τ ≫ a = 0) (hτb : τ ≫ b = 0) (hτc : τ ≫ c = 0)
    (hconn : HasSmithConnector (pullback.fst q₁ q₁) (pullback.snd q₁ q₁)
      (pullback.fst q₂ q₂) (pullback.snd q₂ q₂)) :
    ∃ h : FF ⟶ A, k₁ ≫ h = f₁ ∧ k₂ ≫ h = c₂ ∧ τ ≫ h = 0 := by
  obtain ⟨p, δ₁, δ₂, hδ₁₁, hδ₂₂, hδ₁₂, hδ₂₁, hp₁, hp₂⟩ := hconn
  let α := pullback.lift a b hab; let β := pullback.lift b c hbc
  let l : FF ⟶ pullback (pullback.snd q₁ q₁) (pullback.fst q₂ q₂) :=
    pullback.lift α β (by dsimp only [α, β]; rw [pullback.lift_snd, pullback.lift_fst])
  have h0p : (0 : D ⟶ pullback (pullback.snd q₁ q₁) (pullback.fst q₂ q₂)) ≫ p = 0 := by
    have h0eq : (0 : D ⟶ pullback (pullback.snd q₁ q₁) (pullback.fst q₂ q₂)) =
        (0 : D ⟶ pullback q₁ q₁) ≫ pullback.lift (𝟙 _) (pullback.snd q₁ q₁ ≫ δ₂)
          (by rw [id_comp, assoc, hδ₂₁, comp_id]) := zero_comp.symm
    rw [h0eq, assoc, hp₁, zero_comp]
  have hτl : τ ≫ l = 0 := pullback.hom_ext
    (pullback.hom_ext (by dsimp only [l, α]; simp only [assoc, pullback.lift_fst, hτa, zero_comp])
      (by dsimp only [l, α]
          simp only [assoc, pullback.lift_fst, pullback.lift_snd, hτb, zero_comp]))
    (pullback.hom_ext
      (by dsimp only [l, β]
          simp only [assoc, pullback.lift_fst, pullback.lift_snd, hτb, zero_comp])
      (by dsimp only [l, β]; simp only [assoc, pullback.lift_snd, hτc, zero_comp]))
  refine ⟨l ≫ p, ?_, ?_, by rw [← assoc, hτl, h0p]⟩
  · have hfac : k₁ ≫ l = (k₁ ≫ α) ≫ pullback.lift (𝟙 _) (pullback.snd q₁ q₁ ≫ δ₂)
        (by rw [id_comp, assoc, hδ₂₁, comp_id]) := pullback.hom_ext
      (by dsimp only [l]; simp only [assoc, pullback.lift_fst, comp_id])
      (pullback.hom_ext
        (by dsimp only [l, α, β]; simp only [assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_snd_assoc, hδ₂₁, comp_id])
        (by dsimp only [l, α, β]; simp only [assoc, pullback.lift_snd, pullback.lift_snd_assoc,
              hδ₂₂, comp_id, hk₁b]))
    rw [← assoc, hfac, assoc, hp₁, assoc, pullback.lift_fst, hk₁a]
  · have hfac : k₂ ≫ l = (k₂ ≫ β) ≫ pullback.lift (pullback.fst q₂ q₂ ≫ δ₁) (𝟙 _)
        (by rw [assoc, hδ₁₂, comp_id, id_comp]) := pullback.hom_ext
      (pullback.hom_ext
        (by dsimp only [l, α, β]; simp only [assoc, pullback.lift_fst, pullback.lift_fst_assoc,
              hδ₁₁, comp_id, hk₂a])
        (by dsimp only [l, α, β]; simp only [assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, hδ₁₂, comp_id]))
      (by dsimp only [l]; simp only [assoc, pullback.lift_snd, comp_id])
    rw [← assoc, hfac, assoc, hp₂, assoc, pullback.lift_snd, hk₂c]

private lemma hasSmithConnector_of_huqComm_eq_bot [HasZeroMorphisms C] [HasZeroObject C]
    [Regular C] (hC : IsSemiAbelian C) (hSH : SmithIsHuq hC)
    {A Q₁ Q₂ : C} {M₁ M₂ : NormalSubobject A}
    (q₁ : A ⟶ Q₁) (q₂ : A ⟶ Q₂) [IsRegularEpi q₁] [IsRegularEpi q₂]
    (hq₁ : NormalSubobject.ofKernel q₁ = M₁) (hq₂ : NormalSubobject.ofKernel q₂ = M₂)
    (hbot : huqComm hC M₁.toSubobject M₂.toSubobject = ⊥) :
    HasSmithConnector (pullback.fst q₁ q₁) (pullback.snd q₁ q₁)
      (pullback.fst q₂ q₂) (pullback.snd q₂ q₂) := by
  have hcent : (EffEqRel.ofKernelPair q₁).SmithCentralize (EffEqRel.ofKernelPair q₂) := by
    rw [hSH.smithCentralize_iff_huqCooperate, normalization_ofKernelPair hC.isHomological q₁,
      normalization_ofKernelPair hC.isHomological q₂, hq₁, hq₂, ← huqComm_eq_bot_iff hC]
    exact hbot
  exact ((EffEqRel.smithCentralize_mk_iff _ _).mp hcent).hasSmithConnector
    (IsKernelPair.of_hasPullback q₁).isInternalEqRel
    (IsKernelPair.of_hasPullback q₂).isInternalEqRel

/-- **Cigoli--Gray--Van der Linden Three Subobjects Lemma (vanishing form)**:
in any semi-abelian algebraically coherent category `C`, if `X, Y, Z : NormalSubobject A` satisfy
`[[Y, Z], X] = ⊥` and `[[Z, X], Y] = ⊥`, then `[[X, Y], Z] = ⊥`. -/
theorem huqComm_huqComm_eq_bot_of_isAlgebraicallyCoherent
    [HasZeroMorphisms C] [HasZeroObject C] [HasFiniteLimits C]
    (hC : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C) {A : C} (X Y Z : NormalSubobject A)
    (hYZ : huqComm hC (huqComm hC Y.toSubobject Z.toSubobject).toSubobject X.toSubobject = ⊥)
    (hZX : huqComm hC (huqComm hC Z.toSubobject X.toSubobject).toSubobject Y.toSubobject = ⊥) :
    huqComm hC (huqComm hC X.toSubobject Y.toSubobject).toSubobject Z.toSubobject = ⊥ := by
  have : Regular C := hC.regular; have : HasBinaryCoproducts C := hC.hasBinaryCoproducts
  have hSH : SmithIsHuq hC := hCoh.smithIsHuq hC
  let R := (effEqRelOrderIsoNormalSubobject hC.isHomological A).symm X
  let S := (effEqRelOrderIsoNormalSubobject hC.isHomological A).symm Y
  have hRX : effEqRelOrderIsoNormalSubobject hC.isHomological A R = X :=
    OrderIso.apply_symm_apply _ X
  have hSY : effEqRelOrderIsoNormalSubobject hC.isHomological A S = Y :=
    OrderIso.apply_symm_apply _ Y
  generalize hR' : R = R' at hRX; generalize hS' : S = S' at hSY
  induction R', S' using EffEqRel.ind₂ with | h r₁ r₂ hr s₁ s₂ hs =>
  subst hRX hSY
  let NX := effEqRelOrderIsoNormalSubobject hC.isHomological A (EffEqRel.mk r₁ r₂ hr)
  let NY := effEqRelOrderIsoNormalSubobject hC.isHomological A (EffEqRel.mk s₁ s₂ hs)
  obtain ⟨⟨uX, huX⟩, -⟩ := exists_hom_effEqRel_r2_r1 hC.isHomological hr
  obtain ⟨⟨uY, huY⟩, -⟩ := exists_hom_effEqRel_s1_s2 hC.isHomological hs
  let X₀ : C := kernel r₂; let Y₀ : C := kernel s₁; let Z₀ : C := (Z.toSubobject : C)
  let x : X₀ ⟶ A := kernel.ι r₂ ≫ r₁; let y : Y₀ ⟶ A := kernel.ι s₁ ≫ s₂
  let z : Z₀ ⟶ A := Z.toSubobject.arrow
  let kX := freePtKerLift Z₀ (coprod.inl : X₀ ⟶ X₀ ⨿ Y₀)
  let kY := freePtKerLift Z₀ (coprod.inr : Y₀ ⟶ X₀ ⨿ Y₀)
  have hJSE : IsJointlyStronglyEpi kX kY :=
    hCoh.kerFunctor_preserves_jointlyStronglyEpi Z₀ _ _ (isJointlyStronglyEpi_freePtMap X₀ Y₀ Z₀)
  let πX := freePtKerLift Z₀ (coprod.desc (𝟙 X₀) (0 : Y₀ ⟶ X₀))
  let πY := freePtKerLift Z₀ (coprod.desc (0 : X₀ ⟶ Y₀) (𝟙 Y₀))
  have hkX_πX : kX ≫ πX = 𝟙 _ := by
    dsimp [kX, πX]; rw [freePtKerLift_comp, coprod.inl_desc, freePtKerLift_id]
  have hkY_πY : kY ≫ πY = 𝟙 _ := by
    dsimp [kY, πY]; rw [freePtKerLift_comp, coprod.inr_desc, freePtKerLift_id]
  have hkY_πX : kY ≫ πX = 0 := by
    dsimp [kY, πX]; rw [freePtKerLift_comp, coprod.inr_desc, freePtKerLift_zero]
  have hkX_πY : kX ≫ πY = 0 := by
    dsimp [kX, πY]; rw [freePtKerLift_comp, coprod.inl_desc, freePtKerLift_zero]
  let fX := kernel.ι (freePt X₀ Z₀).p ≫ coprod.desc x z
  let eX := kernel.ι (freePt X₀ Z₀).p ≫ coprod.desc x 0
  let fY := kernel.ι (freePt Y₀ Z₀).p ≫ coprod.desc y z
  let eY := kernel.ι (freePt Y₀ Z₀).p ≫ coprod.desc y 0
  let fXY := kernel.ι (freePt (X₀ ⨿ Y₀) Z₀).p ≫ coprod.desc (coprod.desc x y) z
  let eXY := kernel.ι (freePt (X₀ ⨿ Y₀) Z₀).p ≫ coprod.desc (coprod.desc x y) 0
  have hkX_fXY : kX ≫ fXY = fX := by
    dsimp [kX, fXY, fX]; rw [freePtKerLift_comp_desc, coprod.inl_desc]
  have hkY_fXY : kY ≫ fXY = fY := by
    dsimp [kY, fXY, fY]; rw [freePtKerLift_comp_desc, coprod.inr_desc]
  have hkX_eXY : kX ≫ eXY = eX := by
    dsimp [kX, eXY, eX]; rw [freePtKerLift_comp_desc, coprod.inl_desc]
  have hkY_eXY : kY ≫ eXY = eY := by
    dsimp [kY, eXY, eY]; rw [freePtKerLift_comp_desc, coprod.inr_desc]
  let KXY := kernel (coprodToProd X₀ Y₀); let ιXY : KXY ⟶ X₀ ⨿ Y₀ := kernel.ι (coprodToProd X₀ Y₀)
  let D := kernel (coprodToProd KXY Z₀); let ιD : D ⟶ KXY ⨿ Z₀ := kernel.ι (coprodToProd KXY Z₀)
  have hD_p : ιD ≫ (freePt KXY Z₀).p = 0 := by
    have hs : (freePt KXY Z₀).p = coprodToProd KXY Z₀ ≫ prod.snd :=
      coprod.hom_ext (by simp) (by simp)
    rw [hs, kernel.condition_assoc, zero_comp]
  let τ := kernel.lift (freePt KXY Z₀).p ιD hD_p ≫ freePtKerLift Z₀ ιXY
  have hιXY_fst : ιXY ≫ coprod.desc (𝟙 X₀) 0 = 0 := by
    have hp : coprod.desc (𝟙 X₀) (0 : Y₀ ⟶ X₀) = coprodToProd X₀ Y₀ ≫ prod.fst :=
      coprod.hom_ext (by simp) (by simp)
    rw [hp, kernel.condition_assoc, zero_comp]
  have hιXY_snd : ιXY ≫ coprod.desc 0 (𝟙 Y₀) = 0 := by
    have hp : coprod.desc (0 : X₀ ⟶ Y₀) (𝟙 Y₀) = coprodToProd X₀ Y₀ ≫ prod.snd :=
      coprod.hom_ext (by simp) (by simp)
    rw [hp, kernel.condition_assoc, zero_comp]
  have hτ_πX : τ ≫ πX = 0 := by
    dsimp [τ, πX]; rw [assoc, freePtKerLift_comp, hιXY_fst, freePtKerLift_zero, comp_zero]
  have hτ_πY : τ ≫ πY = 0 := by
    dsimp [τ, πY]; rw [assoc, freePtKerLift_comp, hιXY_snd, freePtKerLift_zero, comp_zero]
  have hτ_eXY : τ ≫ eXY = 0 := by
    dsimp [τ, eXY]; rw [assoc, freePtKerLift_comp_desc, ← assoc, kernel.lift_ι]
    have h1 : coprod.desc (ιXY ≫ coprod.desc x y) (0 : Z₀ ⟶ A) =
        coprodToProd KXY Z₀ ≫ prod.fst ≫ (ιXY ≫ coprod.desc x y) :=
      coprod.hom_ext (by simp) (by simp)
    rw [h1, kernel.condition_assoc, zero_comp]
  let M := huqComm hC Z.toSubobject NX.toSubobject
  let N := huqComm hC NY.toSubobject Z.toSubobject
  obtain ⟨QM, qM, _, hqM⟩ := IsHomological.exists_regularEpi_ofKernel hC.isHomological M
  obtain ⟨QN, qN, _, hqN⟩ := IsHomological.exists_regularEpi_ofKernel hC.isHomological N
  obtain ⟨QX, qX, _, hqX⟩ := IsHomological.exists_regularEpi_ofKernel hC.isHomological NX
  obtain ⟨QY, qY, _, hqY⟩ := IsHomological.exists_regularEpi_ofKernel hC.isHomological NY
  have hx_qX : x ≫ qX = 0 := by
    have h0 : NX.toSubobject.arrow ≫ qX = 0 := by
      rw [← hqX, NormalSubobject.toSubobject_ofKernel, kernelSubobject_arrow_comp]
    dsimp only [x]; rw [← huX, assoc, h0, comp_zero]
  have hy_qY : y ≫ qY = 0 := by
    have h0 : NY.toSubobject.arrow ≫ qY = 0 := by
      rw [← hqY, NormalSubobject.toSubobject_ofKernel, kernelSubobject_arrow_comp]
    dsimp only [y]; rw [← huY, assoc, h0, comp_zero]
  have hfX_qM : fX ≫ qM = eX ≫ qM := by
    have hcoopM0 : HuqCooperate (NX.toSubobject.arrow ≫ qM) (z ≫ qM) := by
      rw [← huqComm_le_ofKernel_iff hC NX.toSubobject Z.toSubobject qM, hqM, huqComm_symm]
    have h' := hcoopM0.comp_left uX (𝟙 Z₀); rw [← assoc uX, huX, id_comp] at h'
    exact freeKer_comp_eq_of_huqCooperate x z qM h'
  have hfY_qN : fY ≫ qN = eY ≫ qN := by
    have hcoopN0 : HuqCooperate (NY.toSubobject.arrow ≫ qN) (z ≫ qN) := by
      rw [← huqComm_le_ofKernel_iff hC NY.toSubobject Z.toSubobject qN, hqN]
    have h' := hcoopN0.comp_left uY (𝟙 Z₀); rw [← assoc uY, huY, id_comp] at h'
    exact freeKer_comp_eq_of_huqCooperate y z qN h'
  have hfX_qX : fX ≫ qX = 0 := by
    have hd : coprod.desc x z ≫ qX = (freePt X₀ Z₀).p ≫ z ≫ qX :=
      coprod.hom_ext (by simp [hx_qX]) (by simp)
    dsimp only [fX]; rw [assoc, hd, kernel.condition_assoc, zero_comp]
  have heY_qY : eY ≫ qY = 0 := by
    have hd : coprod.desc y (0 : Z₀ ⟶ A) ≫ qY = 0 := coprod.hom_ext (by simp [hy_qY]) (by simp)
    dsimp only [eY]; rw [assoc, hd, comp_zero]
  have hb1_qY : (πX ≫ eX) ≫ qY = eXY ≫ qY := hJSE.hom_ext
    (by rw [← assoc, ← assoc, hkX_πX, id_comp, ← assoc, hkX_eXY])
    (by rw [← assoc, ← assoc, hkY_πX, zero_comp, zero_comp, ← assoc, hkY_eXY, heY_qY])
  obtain ⟨h, hkX_h, hkY_h, hτ_h⟩ := smithConnector_eval τ kX kY qM qY
    (πX ≫ fX) (πX ≫ eX) eXY fX eY (by rw [assoc πX fX qM, assoc πX eX qM, hfX_qM]) hb1_qY
    (by rw [← assoc, hkX_πX, id_comp]) (by rw [← assoc, hkX_πX, id_comp, hkX_eXY])
    (by rw [← assoc, hkY_πX, zero_comp, ← assoc, hkY_πX, zero_comp]) hkY_eXY
    (by rw [← assoc, hτ_πX, zero_comp]) (by rw [← assoc, hτ_πX, zero_comp]) hτ_eXY
    (hasSmithConnector_of_huqComm_eq_bot hC hSH qM qY hqM hqY hZX)
  have hb2_qX : (πY ≫ eY) ≫ qX = h ≫ qX := hJSE.hom_ext
    (by rw [← assoc, ← assoc, hkX_πY, zero_comp, zero_comp, ← assoc, hkX_h, hfX_qX])
    (by rw [← assoc, ← assoc, hkY_πY, id_comp, ← assoc, hkY_h])
  obtain ⟨g, hkY_g, hkX_g, hτ_g⟩ := smithConnector_eval τ kY kX qN qX
    (πY ≫ fY) (πY ≫ eY) h fY fX (by rw [assoc πY fY qN, assoc πY eY qN, hfY_qN]) hb2_qX
    (by rw [← assoc, hkY_πY, id_comp]) (by rw [← assoc, hkY_πY, id_comp, hkY_h])
    (by rw [← assoc, hkX_πY, zero_comp, ← assoc, hkX_πY, zero_comp]) hkX_h
    (by rw [← assoc, hτ_πY, zero_comp]) (by rw [← assoc, hτ_πY, zero_comp]) hτ_h
    (hasSmithConnector_of_huqComm_eq_bot hC hSH qN qX hqN hqX hYZ)
  have hg_eq : g = fXY := hJSE.hom_ext (hkX_g.trans hkX_fXY.symm) (hkY_g.trans hkY_fXY.symm)
  have hτ_fXY : τ ≫ fXY = ιD ≫ coprod.desc (ιXY ≫ coprod.desc x y) z := by
    dsimp [τ, fXY]; rw [assoc, freePtKerLift_comp_desc, ← assoc, kernel.lift_ι]
  rw [huqComm_eq_bot_iff hC]
  exact huqCooperate_huqComm_of_effEqRel hC hCoh hr hs
    ((huqCooperate_iff_kernel_coprodToProd_comp_eq_zero hC.isProtomodular _ _).mpr
      (hτ_fXY.symm.trans ((congrArg (τ ≫ ·) hg_eq.symm).trans hτ_g)))

/-- **Cigoli--Gray--Van der Linden Three Subobjects Lemma**: in any
semi-abelian algebraically coherent category `C`, for all normal subobjects
`X, Y, Z : NormalSubobject A`, `[[X, Y], Z] ≤ [[Y, Z], X] ⊔ [[Z, X], Y]`. -/
theorem huqComm_huqComm_le_sup [HasZeroMorphisms C] [HasFiniteLimits C]
    (hC : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C) {A : C} (X Y Z : NormalSubobject A) :
    let _ := NormalSubobject.latticeOfIsBarrExact hC.isHomological hC.isBarrExact A
    huqComm hC (huqComm hC X.toSubobject Y.toSubobject).toSubobject Z.toSubobject ≤
      huqComm hC (huqComm hC Y.toSubobject Z.toSubobject).toSubobject X.toSubobject ⊔
      huqComm hC (huqComm hC Z.toSubobject X.toSubobject).toSubobject Y.toSubobject := by
  have : Regular C := hC.regular; have : HasZeroObject C := hC.hasZeroObject
  have : HasBinaryCoproducts C := hC.hasBinaryCoproducts
  let _ := NormalSubobject.latticeOfIsBarrExact hC.isHomological hC.isBarrExact A
  let N : NormalSubobject A :=
    huqComm hC (huqComm hC Y.toSubobject Z.toSubobject).toSubobject X.toSubobject ⊔
    huqComm hC (huqComm hC Z.toSubobject X.toSubobject).toSubobject Y.toSubobject
  obtain ⟨Q, q, _, hq⟩ := IsHomological.exists_regularEpi_ofKernel hC.isHomological N
  obtain ⟨XQ, hXQ⟩ := Subobject.exists_normal_of_regularEpi hC q X
  obtain ⟨YQ, hYQ⟩ := Subobject.exists_normal_of_regularEpi hC q Y
  obtain ⟨ZQ, hZQ⟩ := Subobject.exists_normal_of_regularEpi hC q Z
  have hvanish : ∀ (U V W : NormalSubobject A) (UQ VQ WQ : NormalSubobject Q),
      UQ.toSubobject = (Subobject.«exists» q).obj U.toSubobject →
      VQ.toSubobject = (Subobject.«exists» q).obj V.toSubobject →
      WQ.toSubobject = (Subobject.«exists» q).obj W.toSubobject →
      huqComm hC (huqComm hC U.toSubobject V.toSubobject).toSubobject W.toSubobject ≤ N →
      huqComm hC (huqComm hC UQ.toSubobject VQ.toSubobject).toSubobject WQ.toSubobject = ⊥ :=
    fun U V W UQ VQ WQ hU hV hW hle ↦ NormalSubobject.toSubobject.injective <| by
      rw [NormalSubobject.toSubobject_bot, hU, hV, hW,
        ← exists_huqComm_of_regularEpi hC q U.toSubobject V.toSubobject,
        ← exists_huqComm_of_regularEpi hC q _ W.toSubobject,
        Subobject.exists_eq_bot_iff_le_kernel q, ← NormalSubobject.toSubobject_ofKernel q, hq]
      exact NormalSubobject.toSubobject.monotone hle
  have hXYZ := huqComm_huqComm_eq_bot_of_isAlgebraicallyCoherent hC hCoh XQ YQ ZQ
    (hvanish Y Z X YQ ZQ XQ hYQ hZQ hXQ le_sup_left)
    (hvanish Z X Y ZQ XQ YQ hZQ hXQ hYQ le_sup_right)
  have hbot : (Subobject.«exists» q).obj
      (huqComm hC (huqComm hC X.toSubobject Y.toSubobject).toSubobject Z.toSubobject).toSubobject =
      ⊥ := by
    rw [exists_huqComm_of_regularEpi hC q _ Z.toSubobject,
      exists_huqComm_of_regularEpi hC q X.toSubobject Y.toSubobject, ← hXQ, ← hYQ, ← hZQ, hXYZ,
      NormalSubobject.toSubobject_bot]
  have hle_ker := (Subobject.exists_eq_bot_iff_le_kernel q _).mp hbot
  rwa [← NormalSubobject.toSubobject_ofKernel q, hq,
    NormalSubobject.toSubobject.le_iff_le] at hle_ker

/-- Subobject-level form of the Cigoli--Gray--Van der Linden Three Subobjects Lemma:
for all normal subobjects `X, Y, Z : NormalSubobject A` in a semi-abelian algebraically coherent
category `C`, `[[X, Y], Z] ≤ [[Y, Z], X] ⊔ [[Z, X], Y]` in `Subobject A`. -/
theorem huqComm_huqComm_toSubobject_le_sup [HasZeroMorphisms C] [Regular C]
    [HasBinaryCoproducts C] (hC : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C)
    {A : C} (X Y Z : NormalSubobject A) :
    (huqComm hC (huqComm hC X.toSubobject Y.toSubobject).toSubobject Z.toSubobject).toSubobject ≤
      (huqComm hC (huqComm hC Y.toSubobject Z.toSubobject).toSubobject X.toSubobject).toSubobject ⊔
      (huqComm hC (huqComm hC Z.toSubobject X.toSubobject).toSubobject
        Y.toSubobject).toSubobject := by
  let _ := NormalSubobject.latticeOfIsBarrExact hC.isHomological hC.isBarrExact A
  rw [← NormalSubobject.toSubobject_sup hC]
  exact NormalSubobject.toSubobject.monotone (huqComm_huqComm_le_sup hC hCoh X Y Z)

/-- Derived commutator bound from the Three Subobjects Lemma: in a semi-abelian algebraically
coherent category `C`, for every normal subobject `K : NormalSubobject A`,
`[K, [⊤, ⊤]] ≤ [⊤, [K, ⊤]]`. -/
theorem huqComm_derived_le_of_isAlgebraicallyCoherent [HasZeroMorphisms C] [HasFiniteLimits C]
    (hC : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C) {A : C} (K : NormalSubobject A) :
    huqComm hC K.toSubobject (huqComm hC (⊤ : Subobject A) ⊤).toSubobject ≤
      huqComm hC (⊤ : Subobject A) (huqComm hC K.toSubobject ⊤).toSubobject := by
  have : Regular C := hC.regular; have : HasBinaryCoproducts C := hC.hasBinaryCoproducts
  rw [← NormalSubobject.toSubobject.le_iff_le]
  have h := huqComm_huqComm_toSubobject_le_sup hC hCoh (⊤ : NormalSubobject A) ⊤ K
  rwa [NormalSubobject.toSubobject_top,
    huqComm_symm hC (huqComm hC (⊤ : Subobject A) ⊤).toSubobject K.toSubobject,
    huqComm_symm hC (⊤ : Subobject A) K.toSubobject,
    huqComm_symm hC (huqComm hC K.toSubobject (⊤ : Subobject A)).toSubobject ⊤, sup_idem] at h

private noncomputable def iterHuqCommTopNormal [HasZeroMorphisms C] (hC : IsSemiAbelian C)
    (A : C) : ℕ → NormalSubobject A
  | 0 => ⊤
  | n + 1 => huqComm hC (⊤ : Subobject A) (iterHuqComm hC (⊤ : Subobject A) n ⊤)

private lemma iterHuqCommTopNormal_toSubobject [HasZeroMorphisms C] (hC : IsSemiAbelian C)
    (A : C) (n : ℕ) :
    (iterHuqCommTopNormal hC A n).toSubobject = iterHuqComm hC (⊤ : Subobject A) n ⊤ := by
  cases n <;> rfl

/-- Iterated Huq commutator bound from the Three Subobjects Lemma: in a semi-abelian algebraically
coherent category `C`, for every `n : ℕ` and every normal subobject `K : NormalSubobject A`,
`[K, γ^n_⊤(⊤)] ≤ γ^{n+1}_⊤(K)`. -/
theorem huqComm_iterHuqComm_top_le_of_isAlgebraicallyCoherent [HasZeroMorphisms C]
    [HasFiniteLimits C] (hC : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C)
    {A : C} (n : ℕ) (K : NormalSubobject A) :
    (huqComm hC K.toSubobject (iterHuqComm hC (⊤ : Subobject A) n ⊤)).toSubobject ≤
      iterHuqComm hC (⊤ : Subobject A) (n + 1) K.toSubobject := by
  have : Regular C := hC.regular; have : HasBinaryCoproducts C := hC.hasBinaryCoproducts
  induction n generalizing K with
  | zero =>
    rw [iterHuqComm_zero, iterHuqComm_succ, iterHuqComm_zero, huqComm_symm hC K.toSubobject ⊤]
  | succ n ih =>
    let N : NormalSubobject A := iterHuqCommTopNormal hC A n
    have h3 := huqComm_huqComm_toSubobject_le_sup hC hCoh (⊤ : NormalSubobject A) N K
    rw [NormalSubobject.toSubobject_top, iterHuqCommTopNormal_toSubobject hC A n] at h3
    rw [huqComm_symm hC K.toSubobject (iterHuqComm hC (⊤ : Subobject A) (n + 1) ⊤),
      iterHuqComm_succ]
    refine h3.trans (sup_le ?_ ?_)
    · rw [huqComm_symm hC
          (huqComm hC (iterHuqComm hC (⊤ : Subobject A) n ⊤) K.toSubobject).toSubobject ⊤,
        huqComm_symm hC (iterHuqComm hC (⊤ : Subobject A) n ⊤) K.toSubobject, iterHuqComm_succ]
      exact NormalSubobject.toSubobject.monotone (huqComm_mono hC le_rfl (ih K))
    · let K' : NormalSubobject A := huqComm hC (⊤ : Subobject A) K.toSubobject
      rw [huqComm_symm hC K.toSubobject (⊤ : Subobject A)]
      exact (ih K').trans (iterHuqComm_add hC (⊤ : Subobject A) K.toSubobject (n + 1) 1).symm.le

/-- An object `A` of a semi-abelian category `C` satisfies the Three Subobjects Property if for all
normal subobjects `X, Y, Z : NormalSubobject A`,
`[[X, Y], Z] ≤ [[Y, Z], X] ⊔ [[Z, X], Y]`. -/
def HasThreeSubobjectsProperty [HasZeroMorphisms C] (hC : IsSemiAbelian C) (A : C) : Prop :=
  let _ := hC.regular; let _ := hC.hasBinaryCoproducts
  ∀ X Y Z : NormalSubobject A,
    (huqComm hC (huqComm hC X.toSubobject Y.toSubobject).toSubobject Z.toSubobject).toSubobject ≤
      (huqComm hC (huqComm hC Y.toSubobject Z.toSubobject).toSubobject X.toSubobject).toSubobject ⊔
      (huqComm hC (huqComm hC Z.toSubobject X.toSubobject).toSubobject Y.toSubobject).toSubobject

/-- Characterization of `CategoryTheory.HasThreeSubobjectsProperty` under ambient `[Regular C]` and
`[HasBinaryCoproducts C]`. -/
@[simp, grind =]
lemma hasThreeSubobjectsProperty_iff [HasZeroMorphisms C] (hC : IsSemiAbelian C)
    [Regular C] [HasBinaryCoproducts C] (A : C) :
    HasThreeSubobjectsProperty hC A ↔
      ∀ X Y Z : NormalSubobject A,
        (huqComm hC (huqComm hC X.toSubobject Y.toSubobject).toSubobject
          Z.toSubobject).toSubobject ≤
        (huqComm hC (huqComm hC Y.toSubobject Z.toSubobject).toSubobject
          X.toSubobject).toSubobject ⊔
        (huqComm hC (huqComm hC Z.toSubobject X.toSubobject).toSubobject
          Y.toSubobject).toSubobject := Iff.rfl

/-- Every object of a semi-abelian algebraically coherent category satisfies
`CategoryTheory.HasThreeSubobjectsProperty`. -/
theorem IsAlgebraicallyCoherent.hasThreeSubobjectsProperty [HasZeroMorphisms C] [HasFiniteLimits C]
    (hC : IsSemiAbelian C) (hCoh : IsAlgebraicallyCoherent C) (A : C) :
    HasThreeSubobjectsProperty hC A := by
  have := hC.regular; have := hC.hasBinaryCoproducts
  exact (hasThreeSubobjectsProperty_iff hC A).mpr (huqComm_huqComm_toSubobject_le_sup hC hCoh)

end ThreeSubobjectsLemma

section Witnesses

private lemma grpCat_huqCooperate_of_comm {X Y G : GrpCat.{0}} (x : X ⟶ G) (y : Y ⟶ G)
    (hcomm : ∀ (a : X) (b : Y), x a * y b = y b * x a) : HuqCooperate x y := by
  let p₁ : X ⨯ Y ⟶ X := Limits.prod.fst; let p₂ : X ⨯ Y ⟶ Y := Limits.prod.snd
  let l₁ : X ⟶ X ⨯ Y := Limits.prod.lift (𝟙 X) 0; let l₂ : Y ⟶ X ⨯ Y := Limits.prod.lift 0 (𝟙 Y)
  let φ : X ⨯ Y ⟶ G := GrpCat.ofHom
    { toFun w := x (p₁ w) * y (p₂ w)
      map_one' := by rw [map_one p₁.hom, map_one p₂.hom, map_one x.hom, map_one y.hom, mul_one]
      map_mul' u v := by
        rw [map_mul p₁.hom, map_mul p₂.hom, map_mul x.hom, map_mul y.hom]
        change x (p₁ u) * x (p₁ v) * (y (p₂ u) * y (p₂ v)) =
          x (p₁ u) * y (p₂ u) * (x (p₁ v) * y (p₂ v))
        rw [mul_assoc (x (p₁ u)), ← mul_assoc (x (p₁ v)), hcomm (p₁ v) (p₂ u),
          mul_assoc, mul_assoc] }
  refine ⟨φ, ConcreteCategory.hom_ext _ _ fun a ↦ ?_, ConcreteCategory.hom_ext _ _ fun b ↦ ?_⟩
  · have h1 : p₁ (l₁ a) = a := ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 X) (0 : X ⟶ Y)) a
    have h2 : p₂ (l₁ a) = 1 :=
      (ConcreteCategory.congr_hom (Limits.prod.lift_snd (𝟙 X) (0 : X ⟶ Y)) a).trans rfl
    change x (p₁ (l₁ a)) * y (p₂ (l₁ a)) = x a; rw [h1, h2, map_one y.hom, mul_one]
  · have h1 : p₁ (l₂ b) = 1 :=
      (ConcreteCategory.congr_hom (Limits.prod.lift_fst (0 : Y ⟶ X) (𝟙 Y)) b).trans rfl
    have h2 : p₂ (l₂ b) = b := ConcreteCategory.congr_hom (Limits.prod.lift_snd (0 : Y ⟶ X) (𝟙 Y)) b
    change x (p₁ (l₂ b)) * y (p₂ (l₂ b)) = y b; rw [h1, h2, map_one x.hom, one_mul]

private lemma grpCat_comm_of_huqCooperate {X Y G : GrpCat.{0}} {x : X ⟶ G} {y : Y ⟶ G}
    (h : HuqCooperate x y) (a : X) (b : Y) : x a * y b = y b * x a := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := h
  let u : (X ⨯ Y : GrpCat.{0}) := (Limits.prod.lift (𝟙 X) 0 : X ⟶ X ⨯ Y) a
  let v : (X ⨯ Y : GrpCat.{0}) := (Limits.prod.lift 0 (𝟙 Y) : Y ⟶ X ⨯ Y) b
  have hu1 : (Limits.prod.fst : X ⨯ Y ⟶ X) u = a :=
    ConcreteCategory.congr_hom (Limits.prod.lift_fst (𝟙 X) (0 : X ⟶ Y)) a
  have hu2 : (Limits.prod.snd : X ⨯ Y ⟶ Y) u = 1 :=
    (ConcreteCategory.congr_hom (Limits.prod.lift_snd (𝟙 X) (0 : X ⟶ Y)) a).trans rfl
  have hv1 : (Limits.prod.fst : X ⨯ Y ⟶ X) v = 1 :=
    (ConcreteCategory.congr_hom (Limits.prod.lift_fst (0 : Y ⟶ X) (𝟙 Y)) b).trans rfl
  have hv2 : (Limits.prod.snd : X ⨯ Y ⟶ Y) v = b :=
    ConcreteCategory.congr_hom (Limits.prod.lift_snd (0 : Y ⟶ X) (𝟙 Y)) b
  have huv : u * v = v * u := GrpCat.elHom_inj (Limits.prod.hom_ext
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, hu1, hv1, mul_one, one_mul])
    (by rw [GrpCat.elHom_comp, GrpCat.elHom_comp, map_mul, map_mul, hu2, hv2, one_mul, mul_one]))
  have hφu : φ u = x a := ConcreteCategory.congr_hom hφ₁ a
  have hφv : φ v = y b := ConcreteCategory.congr_hom hφ₂ b
  rw [← hφu, ← hφv, ← map_mul φ.hom u v, huv, map_mul φ.hom v u]

private noncomputable def subgroupSubobject {G : Type} [Group G] (H : Subgroup G) :
    Subobject (GrpCat.of G) :=
  let _ : Mono (GrpCat.ofHom H.subtype) :=
    (GrpCat.mono_iff_injective (GrpCat.ofHom H.subtype)).mpr Subtype.val_injective
  Subobject.mk (GrpCat.ofHom H.subtype)

private noncomputable def subgroupSubobjectIso {G : Type} [Group G] (H : Subgroup G) :
    ((subgroupSubobject H : Subobject (GrpCat.of G)) : GrpCat.{0}) ≅ GrpCat.of H :=
  let _ : Mono (GrpCat.ofHom H.subtype) :=
    (GrpCat.mono_iff_injective (GrpCat.ofHom H.subtype)).mpr Subtype.val_injective
  Subobject.underlyingIso (GrpCat.ofHom H.subtype)

private lemma subgroupSubobjectIso_hom_comp {G : Type} [Group G] (H : Subgroup G) :
    (subgroupSubobjectIso H).hom ≫ GrpCat.ofHom H.subtype = (subgroupSubobject H).arrow := by
  let _ : Mono (GrpCat.ofHom H.subtype) :=
    (GrpCat.mono_iff_injective (GrpCat.ofHom H.subtype)).mpr Subtype.val_injective
  exact Subobject.underlyingIso_hom_comp_eq_mk (GrpCat.ofHom H.subtype)

private lemma subgroupSubobjectIso_inv_comp {G : Type} [Group G] (H : Subgroup G) :
    (subgroupSubobjectIso H).inv ≫ (subgroupSubobject H).arrow = GrpCat.ofHom H.subtype := by
  let _ : Mono (GrpCat.ofHom H.subtype) :=
    (GrpCat.mono_iff_injective (GrpCat.ofHom H.subtype)).mpr Subtype.val_injective
  exact Subobject.underlyingIso_arrow (GrpCat.ofHom H.subtype)

private lemma zpowers_huqCooperate_of_commute {G : Type} [Group G] {u v : G} (hc : Commute u v) :
    HuqCooperate (subgroupSubobject (Subgroup.zpowers u)).arrow
      (subgroupSubobject (Subgroup.zpowers v)).arrow := by
  have hcoop : HuqCooperate (GrpCat.ofHom (Subgroup.zpowers u).subtype)
      (GrpCat.ofHom (Subgroup.zpowers v).subtype) :=
    grpCat_huqCooperate_of_comm _ _ fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      exact (hc.zpow_left m).zpow_right n
  rw [← subgroupSubobjectIso_hom_comp (Subgroup.zpowers u),
    ← subgroupSubobjectIso_hom_comp (Subgroup.zpowers v)]
  exact hcoop.comp_left _ _

private abbrev Perm3 := Equiv.Perm (Fin 3)

private def perm3Cycle : Perm3 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹

private def perm3SignHom : GrpCat.of Perm3 ⟶ GrpCat.of ℤˣ := GrpCat.ofHom Equiv.Perm.sign

private instance : IsRegularEpi perm3SignHom := by
  rw [GrpCat.isRegularEpi_iff_surjective]; intro u; rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one Equiv.Perm.sign⟩
  · exact ⟨Equiv.swap 0 1, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)⟩

private def signKerSubgroupPerm3 : Subgroup Perm3 where
  carrier := {x | Equiv.Perm.sign x = 1}
  one_mem' := map_one Equiv.Perm.sign
  mul_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq, map_mul, ha, hb, mul_one]
  inv_mem' {a} ha := by rw [Set.mem_ofPred_eq, map_inv, ha, inv_one]

private lemma perm3SignHom_arrow_eq_one
    (x : ((NormalSubobject.ofKernel perm3SignHom).toSubobject : GrpCat.{0})) :
    Equiv.Perm.sign ((NormalSubobject.ofKernel perm3SignHom).toSubobject.arrow x) = 1 := by
  have hcomp : (NormalSubobject.ofKernel perm3SignHom).toSubobject.arrow ≫ perm3SignHom = 0 := by
    rw [NormalSubobject.toSubobject_ofKernel, kernelSubobject_arrow_comp]
  exact (ConcreteCategory.congr_hom hcomp x).trans rfl

private lemma exists_preimage_perm3SignHom (g : Perm3) (hg : Equiv.Perm.sign g = 1) :
    ∃ x : ((NormalSubobject.ofKernel perm3SignHom).toSubobject : GrpCat.{0}),
      (NormalSubobject.ofKernel perm3SignHom).toSubobject.arrow x = g := by
  let sub : GrpCat.of signKerSubgroupPerm3 ⟶ GrpCat.of Perm3 :=
    GrpCat.ofHom signKerSubgroupPerm3.subtype
  have h0 : sub ≫ perm3SignHom = 0 := ConcreteCategory.hom_ext _ _ fun ⟨_, hx⟩ ↦ hx
  let l := kernel.lift perm3SignHom sub h0 ≫ (kernelSubobjectIso perm3SignHom).inv
  have hfac : l ≫ (kernelSubobject perm3SignHom).arrow = sub := by
    dsimp [l]; rw [assoc, kernelSubobject_arrow', kernel.lift_ι]
  exact ⟨l ⟨g, hg⟩, ConcreteCategory.congr_hom hfac ⟨g, hg⟩⟩

private lemma exists_preimage_top_grpCat {A : GrpCat.{0}} (g : A) :
    ∃ x : ((⊤ : Subobject A) : GrpCat.{0}), (⊤ : Subobject A).arrow x = g :=
  let e : ((⊤ : Subobject A) : GrpCat.{0}) ≅ A := asIso (⊤ : Subobject A).arrow
  ⟨e.inv g, ConcreteCategory.congr_hom e.inv_hom_id g⟩

private lemma le_ofKernel_of_cycle_eq_one {Q : GrpCat.{0}} (q : GrpCat.of Perm3 ⟶ Q)
    (hqc : q perm3Cycle = 1) :
    NormalSubobject.ofKernel perm3SignHom ≤ NormalSubobject.ofKernel q := by
  have hcases : ∀ g : Perm3, Equiv.Perm.sign g = 1 →
      g = 1 ∨ g = perm3Cycle ∨ g = perm3Cycle * perm3Cycle := by decide
  rw [← NormalSubobject.toSubobject.le_iff_le]
  refine le_kernelSubobject q _ (ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change q ((NormalSubobject.ofKernel perm3SignHom).toSubobject.arrow x) = 1
  rcases hcases _ (perm3SignHom_arrow_eq_one x) with h | h | h
  · rw [h]; exact map_one q.hom
  · rw [h]; exact hqc
  · rw [h, map_mul, hqc, mul_one]

private lemma perm3_huqComm_top_top_eq_ofKernel :
    huqComm GrpCat.isSemiAbelian (⊤ : Subobject (GrpCat.of Perm3)) ⊤ =
      NormalSubobject.ofKernel perm3SignHom := by
  let A : GrpCat.{0} := GrpCat.of Perm3
  refine le_antisymm ((huqComm_le_ofKernel_iff GrpCat.isSemiAbelian ⊤ ⊤ perm3SignHom).mpr
    (grpCat_huqCooperate_of_comm _ _ fun _ _ ↦ mul_comm _ _)) ?_
  obtain ⟨Q, q, _, hq⟩ :=
    IsHomological.exists_regularEpi_ofKernel GrpCat.isSemiAbelian.isHomological
      (huqComm GrpCat.isSemiAbelian (⊤ : Subobject A) ⊤)
  rw [← hq]
  have hcoop := (huqComm_le_ofKernel_iff GrpCat.isSemiAbelian ⊤ ⊤ q).mp hq.ge
  have hq_comm : ∀ g₁ g₂ : Perm3, q g₁ * q g₂ = q g₂ * q g₁ := fun g₁ g₂ ↦ by
    obtain ⟨x₁, hx₁⟩ := exists_preimage_top_grpCat (A := A) g₁
    obtain ⟨x₂, hx₂⟩ := exists_preimage_top_grpCat (A := A) g₂
    simpa only [ConcreteCategory.comp_apply, hx₁, hx₂] using grpCat_comm_of_huqCooperate hcoop x₁ x₂
  refine le_ofKernel_of_cycle_eq_one q ?_
  change q ((Equiv.swap 0 1 * Equiv.swap 1 2) * (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2)⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hq_comm (Equiv.swap 0 1) (Equiv.swap 1 2),
    mul_inv_cancel_right, mul_inv_cancel]

private lemma perm3_huqComm_ofKernel_top_eq :
    huqComm GrpCat.isSemiAbelian (NormalSubobject.ofKernel perm3SignHom).toSubobject ⊤ =
      NormalSubobject.ofKernel perm3SignHom := by
  let A : GrpCat.{0} := GrpCat.of Perm3; let K := NormalSubobject.ofKernel perm3SignHom
  refine le_antisymm (huqComm_le_of_normal_left GrpCat.isSemiAbelian K ⊤) ?_
  obtain ⟨Q, q, _, hq⟩ :=
    IsHomological.exists_regularEpi_ofKernel GrpCat.isSemiAbelian.isHomological
      (huqComm GrpCat.isSemiAbelian K.toSubobject ⊤)
  rw [← hq]
  have hcoop := (huqComm_le_ofKernel_iff GrpCat.isSemiAbelian K.toSubobject ⊤ q).mp hq.ge
  have hq_comm : ∀ k g : Perm3, Equiv.Perm.sign k = 1 → q k * q g = q g * q k := fun k g hk ↦ by
    obtain ⟨xk, hxk⟩ := exists_preimage_perm3SignHom k hk
    obtain ⟨xg, hxg⟩ := exists_preimage_top_grpCat (A := A) g
    have hc := grpCat_comm_of_huqCooperate hcoop xk xg
    change q (K.toSubobject.arrow xk) * q ((⊤ : Subobject A).arrow xg) =
      q ((⊤ : Subobject A).arrow xg) * q (K.toSubobject.arrow xk) at hc
    rwa [hxk, hxg] at hc
  have hconj : (perm3Cycle * Equiv.swap 0 1) * perm3Cycle⁻¹ * (Equiv.swap 0 1)⁻¹ =
      perm3Cycle * perm3Cycle := by decide
  have hsq_sq : (perm3Cycle * perm3Cycle) * (perm3Cycle * perm3Cycle) = perm3Cycle := by decide
  have hqc2 : q (perm3Cycle * perm3Cycle) = 1 := by
    rw [← hconj, map_mul, map_mul, map_mul, map_inv, map_inv,
      hq_comm perm3Cycle (Equiv.swap 0 1) (by decide), mul_inv_cancel_right, mul_inv_cancel]
  exact le_ofKernel_of_cycle_eq_one q (by rw [← hsq_sq, map_mul, hqc2, mul_one])

/-- Positive non-abelian and summand-sharpness `[Nontrivial]` witness in `GrpCat.{0}`: on
`A = GrpCat.of (Equiv.Perm (Fin 3))` (`S₃`), `A` is non-abelian with nontrivial derived subobject
`[⊤, ⊤] ≠ ⊥`, satisfies the Three Subobjects inequality for all normal subobjects
`X, Y, Z : NormalSubobject A`, and for `X = [⊤, ⊤] = A₃`, `Y = ⊤`, `Z = ⊤` satisfies
`[[X, Y], Z] = X ≠ ⊥`, `[[Y, Z], X] = ⊥`, and `[[Z, X], Y] = X ≠ ⊥` (showing that neither summand
on the right-hand side of the Three Subobjects Lemma can be omitted). -/
theorem exists_nontrivial_huqComm_huqComm_le_sup :
    let _ := GrpCat.isSemiAbelian.hasZeroObject
    ∃ (A : GrpCat.{0}) (_ : Nontrivial A), ¬ IsAbelianObj GrpCat.isSemiAbelian A ∧
      huqComm GrpCat.isSemiAbelian (⊤ : Subobject A) ⊤ ≠ ⊥ ∧
      (∀ X Y Z : NormalSubobject A,
        (huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian X.toSubobject Y.toSubobject).toSubobject
          Z.toSubobject).toSubobject ≤
        (huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian Y.toSubobject Z.toSubobject).toSubobject
          X.toSubobject).toSubobject ⊔
        (huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian Z.toSubobject X.toSubobject).toSubobject
          Y.toSubobject).toSubobject) ∧
      ∃ X Y Z : NormalSubobject A, X = huqComm GrpCat.isSemiAbelian (⊤ : Subobject A) ⊤ ∧
        Y = ⊤ ∧ Z = ⊤ ∧
        huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian X.toSubobject Y.toSubobject).toSubobject Z.toSubobject = X ∧
        X ≠ ⊥ ∧
        huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian Y.toSubobject Z.toSubobject).toSubobject X.toSubobject = ⊥ ∧
        huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian Z.toSubobject X.toSubobject).toSubobject
          Y.toSubobject = X := by
  let _ : HasZeroObject GrpCat.{0} := GrpCat.isSemiAbelian.hasZeroObject
  let A : GrpCat.{0} := GrpCat.of Perm3
  have hder_ne : huqComm GrpCat.isSemiAbelian (⊤ : Subobject A) ⊤ ≠ ⊥ :=
    fun h ↦ not_isAbelianObj_perm_fin_three ((isAbelianObj_iff GrpCat.isSemiAbelian A).mpr h)
  let X : NormalSubobject A := NormalSubobject.ofKernel perm3SignHom
  have hX_eq : X = huqComm GrpCat.isSemiAbelian (⊤ : Subobject A) ⊤ :=
    perm3_huqComm_top_top_eq_ofKernel.symm
  have hX_ne : X ≠ ⊥ := hX_eq.symm ▸ hder_ne
  have hX_top : huqComm GrpCat.isSemiAbelian X.toSubobject ⊤ = X := perm3_huqComm_ofKernel_top_eq
  have htop_X : huqComm GrpCat.isSemiAbelian ⊤ X.toSubobject = X :=
    (huqComm_symm GrpCat.isSemiAbelian ⊤ X.toSubobject).trans hX_top
  have hXX : huqComm GrpCat.isSemiAbelian X.toSubobject X.toSubobject = ⊥ :=
    (huqComm_eq_bot_iff _ _ _).mpr <| grpCat_huqCooperate_of_comm _ _ fun a b ↦
      (by decide : ∀ x y : Perm3,
        Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 → x * y = y * x)
        _ _ (perm3SignHom_arrow_eq_one a) (perm3SignHom_arrow_eq_one b)
  refine ⟨A, ⟨1, Equiv.swap 0 1, by decide⟩, not_isAbelianObj_perm_fin_three, hder_ne,
    fun X₁ Y₁ Z₁ ↦ huqComm_huqComm_toSubobject_le_sup GrpCat.isSemiAbelian
      GrpCat.isAlgebraicallyCoherent X₁ Y₁ Z₁,
    X, ⊤, ⊤, hX_eq, rfl, rfl, ?_, hX_ne, ?_, ?_⟩
  · rw [NormalSubobject.toSubobject_top, hX_top, hX_top]
  · rw [NormalSubobject.toSubobject_top, ← hX_eq, hXX]
  · rw [NormalSubobject.toSubobject_top, htop_X, hX_top]

/-- Hypothesis-sharpness `[Nontrivial]` witness on `GrpCat.of (Equiv.Perm (Fin 5))`: normality of
`X, Y, Z` in the Three Subobjects Lemma cannot be dropped. For the cyclic subgroups generated by
`x = (2 3)`, `y = (3 4)`, and `z = (0 1)` in `S₅`, `[Y, Z] = ⊥` and `[Z, X] = ⊥` so
`[[Y, Z], X] ⊔ [[Z, X], Y] = ⊥`, while `[[X, Y], Z] ≠ ⊥`. -/
theorem exists_nontrivial_subobject_not_huqComm_huqComm_le_sup :
    let _ := GrpCat.isSemiAbelian.hasZeroObject
    ∃ (G : GrpCat.{0}) (_ : Nontrivial G) (X Y Z : Subobject G),
      huqComm GrpCat.isSemiAbelian Y Z = ⊥ ∧ huqComm GrpCat.isSemiAbelian Z X = ⊥ ∧
      (huqComm GrpCat.isSemiAbelian (huqComm GrpCat.isSemiAbelian Y Z).toSubobject X).toSubobject ⊔
      (huqComm GrpCat.isSemiAbelian (huqComm GrpCat.isSemiAbelian Z X).toSubobject Y).toSubobject =
        ⊥ ∧
      (huqComm GrpCat.isSemiAbelian (huqComm GrpCat.isSemiAbelian X Y).toSubobject Z).toSubobject ≠
        ⊥ ∧
      ¬ ((huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian X Y).toSubobject Z).toSubobject ≤
        (huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian Y Z).toSubobject X).toSubobject ⊔
        (huqComm GrpCat.isSemiAbelian
          (huqComm GrpCat.isSemiAbelian Z X).toSubobject Y).toSubobject) := by
  let _ : HasZeroObject GrpCat.{0} := GrpCat.isSemiAbelian.hasZeroObject
  let G : GrpCat.{0} := GrpCat.of (Equiv.Perm (Fin 5))
  let x0 : Equiv.Perm (Fin 5) := Equiv.swap 2 3; let y0 : Equiv.Perm (Fin 5) := Equiv.swap 3 4
  let z0 : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  let X := subgroupSubobject (Subgroup.zpowers x0); let Y := subgroupSubobject (Subgroup.zpowers y0)
  let Z := subgroupSubobject (Subgroup.zpowers z0)
  have hYZ : huqComm GrpCat.isSemiAbelian Y Z = ⊥ :=
    (huqComm_eq_bot_iff GrpCat.isSemiAbelian Y Z).mpr
      (zpowers_huqCooperate_of_commute (by change y0 * z0 = z0 * y0; decide))
  have hZX : huqComm GrpCat.isSemiAbelian Z X = ⊥ :=
    (huqComm_eq_bot_iff GrpCat.isSemiAbelian Z X).mpr
      (zpowers_huqCooperate_of_commute (by change z0 * x0 = x0 * z0; decide))
  have hrhs_bot :
      (huqComm GrpCat.isSemiAbelian (huqComm GrpCat.isSemiAbelian Y Z).toSubobject X).toSubobject ⊔
      (huqComm GrpCat.isSemiAbelian (huqComm GrpCat.isSemiAbelian Z X).toSubobject Y).toSubobject =
        ⊥ := by
    rw [hYZ, hZX, NormalSubobject.toSubobject_bot, huqComm_bot_left, huqComm_bot_left,
      NormalSubobject.toSubobject_bot, bot_sup_eq]
  have hlhs_ne :
      (huqComm GrpCat.isSemiAbelian (huqComm GrpCat.isSemiAbelian X Y).toSubobject Z).toSubobject ≠
        ⊥ := by
    intro hbot
    have hbotN : huqComm GrpCat.isSemiAbelian (huqComm GrpCat.isSemiAbelian X Y).toSubobject Z =
        ⊥ := NormalSubobject.toSubobject.injective (hbot.trans
          (NormalSubobject.toSubobject_bot G).symm)
    have hcoop := (huqComm_eq_bot_iff GrpCat.isSemiAbelian _ Z).mp hbotN
    obtain ⟨Q, q, _, hq⟩ :=
      IsHomological.exists_regularEpi_ofKernel GrpCat.isSemiAbelian.isHomological
        (huqComm GrpCat.isSemiAbelian X Y)
    have hXYq := (huqComm_le_ofKernel_iff GrpCat.isSemiAbelian X Y q).mp hq.ge
    let ux := (subgroupSubobjectIso (Subgroup.zpowers x0)).inv
    let uy := (subgroupSubobjectIso (Subgroup.zpowers y0)).inv
    let uz := (subgroupSubobjectIso (Subgroup.zpowers z0)).inv
    have hqx_qy : q x0 * q y0 = q y0 * q x0 := by
      have hc := grpCat_comm_of_huqCooperate hXYq
        (ux ⟨x0, Subgroup.mem_zpowers x0⟩) (uy ⟨y0, Subgroup.mem_zpowers y0⟩)
      have hx_eq : (X.arrow ≫ q) (ux ⟨x0, Subgroup.mem_zpowers x0⟩) = q x0 := congrArg q
        (ConcreteCategory.congr_hom (subgroupSubobjectIso_inv_comp (Subgroup.zpowers x0)) _)
      have hy_eq : (Y.arrow ≫ q) (uy ⟨y0, Subgroup.mem_zpowers y0⟩) = q y0 := congrArg q
        (ConcreteCategory.congr_hom (subgroupSubobjectIso_inv_comp (Subgroup.zpowers y0)) _)
      rwa [hx_eq, hy_eq] at hc
    let c0 := x0 * y0 * x0⁻¹ * y0⁻¹; let g0 : Equiv.Perm (Fin 5) := Equiv.swap 1 2
    let w0 := g0 * c0 * g0⁻¹
    have hqw : q w0 = 1 := by
      dsimp only [w0, c0]; rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
        map_inv, hqx_qy, mul_inv_cancel_right, mul_inv_cancel, mul_one, mul_inv_cancel]
    let subW : GrpCat.of (Subgroup.zpowers w0) ⟶ G := GrpCat.ofHom (Subgroup.zpowers w0).subtype
    have hsubW_q : subW ≫ q = 0 := ConcreteCategory.hom_ext _ _ fun ⟨_, hu⟩ ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      change q (w0 ^ k) = 1; rw [map_zpow, hqw, one_zpow]
    have hker_eq : kernelSubobject q = (huqComm GrpCat.isSemiAbelian X Y).toSubobject := by
      rw [← hq, NormalSubobject.toSubobject_ofKernel]
    let liftW := kernel.lift q subW hsubW_q ≫ (kernelSubobjectIso q).inv ≫
      Subobject.ofLE _ _ hker_eq.le
    have hliftW_arrow : liftW ≫ (huqComm GrpCat.isSemiAbelian X Y).toSubobject.arrow = subW := by
      dsimp [liftW]; rw [assoc, assoc, Subobject.ofLE_arrow, kernelSubobject_arrow', kernel.lift_ι]
    have hcomm_wz := grpCat_comm_of_huqCooperate hcoop
      (liftW ⟨w0, Subgroup.mem_zpowers w0⟩) (uz ⟨z0, Subgroup.mem_zpowers z0⟩)
    have hw_val : (huqComm GrpCat.isSemiAbelian X Y).toSubobject.arrow
        (liftW ⟨w0, Subgroup.mem_zpowers w0⟩) = w0 :=
      ConcreteCategory.congr_hom hliftW_arrow ⟨w0, Subgroup.mem_zpowers w0⟩
    have hz_val : Z.arrow (uz ⟨z0, Subgroup.mem_zpowers z0⟩) = z0 :=
      ConcreteCategory.congr_hom (subgroupSubobjectIso_inv_comp (Subgroup.zpowers z0)) _
    rw [hw_val, hz_val] at hcomm_wz
    exact (by decide : w0 * z0 ≠ z0 * w0) hcomm_wz
  exact ⟨G, ⟨1, z0, by decide⟩, X, Y, Z, hYZ, hZX, hrhs_bot, hlhs_ne,
    fun hle ↦ hlhs_ne (le_bot_iff.mp (hrhs_bot ▸ hle))⟩

end Witnesses

end CategoryTheory
