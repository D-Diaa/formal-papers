/- Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.NoetherNormalization
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleFiniteLocalization
public import TauCeti.RingTheory.StrictHenselization.Local
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
import TauCeti.CategoryTheory.Abelian.RightDerived
import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Semiperfect
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal
import TauCeti.RingTheory.StrictHenselization.ResidueField
/-! # Finite Pushforward Exactness, Exact Extension by Zero, and Open-Closed Localization
Develops unconditionally on `X.smallEtaleTopology` under standard Lean axioms: Leray vanishing,
strictly Henselian acyclicity, conservative stalks, finite pushforward exactness (SGA 4 VIII §5.5),
Noether normalization reduction, exact `j_!`, closed pushforward `i_*`, open-closed localization
`0 → j_! j^* F → F → i_* i^* F → 0`, closed-support isomorphism, and constructible dévissage.
References: SGA 4 Exposés VII–VIII (LNM 270, 1972); Milne (1980), Ch. II–III. -/
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open Category (assoc id_comp comp_id)
open PaperLib.EtaleCohomology PaperLib.AlgebraicGeometry.Cohomology
open scoped AlgebraicGeometry.Scheme ZeroObject
universe u v
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev crH := @CommRingCat.ofHom.{u}

private abbrev oMk := @MorphismProperty.Over.homMk

private abbrev etMk := @Scheme.Etale.mk.{u}

private abbrev ptEt := @Scheme.pointSmallEtale.{u}

private abbrev sbc {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward Ab.{u}

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction Ab.{u}

private abbrev sbcP {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleBaseChangeProj f

private abbrev pbI {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleBaseChangeIsoPullback f

private local instance instHasExtSmallEtaleBC (X : Scheme.{u}) : HasExt.{u} (EtSh.{u} X) :=
  inferInstance

private lemma pb_sbc {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    IsPullback ((sbc f).obj V).hom (sbcP f V) f V.hom :=
  IsPullback.of_iso (IsPullback.of_hasPullback f V.hom) (pbI f V).symm (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ((comp_id _).trans ((Iso.eq_inv_comp (pbI f V)).mpr
      (smallEtaleBaseChangeIsoPullback_hom_fst f V)))
    ((comp_id _).trans ((Iso.eq_inv_comp (pbI f V)).mpr
      (smallEtaleBaseChangeIsoPullback_hom_snd f V))) (by simp) (by simp)

private def bcCoy {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) : sbc f ⋙ (ptEt x).fiber ≅ (ptEt (x ≫ f)).fiber :=
  NatIso.ofComponents (fun V ↦ Equiv.toIso
    { toFun w := Over.homMk (w.left ≫ sbcP f V)
        ((assoc w.left (sbcP f V) V.hom).trans <|
          (cA (w.left ≫ ·) (smallEtaleBaseChangeProj_comp_hom f V)).trans <|
            (assoc ..).symm.trans (cA (· ≫ f) (Over.w w)))
      invFun v := Over.homMk ((pb_sbc f V).lift x v.left (Over.w v).symm) ((pb_sbc f V).lift_fst x
        v.left (Over.w v).symm)
      left_inv w := Over.OverMorphism.ext ((pb_sbc f V).hom_ext (((pb_sbc f V).lift_fst ..).trans
        (Over.w w).symm) ((pb_sbc f V).lift_snd ..))
      right_inv v := Over.OverMorphism.ext ((pb_sbc f V).lift_snd ..) })
    fun {V₁ V₂} φ ↦ by
      ext w; exact Over.OverMorphism.ext
        ((assoc ..).trans (cA (w.left ≫ ·) (smallEtaleBaseChange_map_proj f φ)))
/-! ### Section 1: Leray Vanishing, Strictly Henselian Acyclicity, and Conservative Stalks -/
section LerayAndStrictlyHenselian
private lemma subsingleton_H_of_iso {X : Scheme.{u}} {F G : EtSh.{u} X} (e : F ≅ G) (q : ℕ)
    (h : Subsingleton (G.H q)) : Subsingleton (F.H q) :=
  have : Subsingleton ((Sheaf.functorH X.smallEtaleTopology q).obj G) := h
  (((Sheaf.functorH X.smallEtaleTopology q).mapIso e).addCommGroupIsoToAddEquiv).injective
    |>.subsingleton

private def cokernelMapG_iso_rightDerivedOne {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] [HasInjectiveResolutions C] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂] :
    cokernel (G.map S.g) ≅ (G.rightDerived 1).obj S.X₁ := by
  let R := injectiveResolution S.X₃
  let T := ShortComplex.mk (G.map R.ι₀) (G.map (R.cocomplex.d 0 1)) (by rw [← G.map_comp]; simp)
  have hT := R.exact_ι₀.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have : Mono T.f := inferInstanceAs (Mono (G.map R.ι₀))
  have : Epi (kernel.lift T.g T.f T.zero) := hT.epi_kernelLift
  have : IsIso (kernel.lift T.g T.f T.zero) := isIso_of_mono_of_epi _
  let eKer := asIso (kernel.lift T.g T.f T.zero)
  let aug := (G.mapHomologicalComplex _).obj (R.ofShortExact hS).cocomplex; let sc := aug.sc' 0 1 2
  have hfac : G.map S.g ≫ eKer.hom = kernel.lift sc.g sc.f sc.zero := equalizer.hom_ext <|
    ((assoc ..).trans (cA (G.map S.g ≫ ·) (kernel.lift_ι T.g T.f T.zero))).trans
      ((G.map_comp S.g R.ι₀).symm.trans (kernel.lift_ι sc.g sc.f sc.zero).symm)
  exact cokernel.mapIso _ _ (Iso.refl _) eKer (hfac.trans (id_comp _).symm) ≪≫
    sc.homologyIsoCokernelLift.symm ≪≫ (HomologicalComplex.homologyIsoSc' aug 0 1 2 (by simp)
    (by simp)).symm ≪≫ ((R.ofShortExact hS).isoRightDerivedObj G 1).symm

/-- **Unconditional Leray vanishing criterion**: if `H^p(Y_ét, R^q f_* F) = 0` for all `p + q = n`,
then `H^n(X_ét, F) = 0`. -/
theorem subsingleton_smallEtaleH_of_forall_higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n : ℕ) : ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}),
      (∀ p q : ℕ, p + q = n → Subsingleton (((f.smallEtaleHigherDirectImage q).obj F).H p)) →
      Subsingleton (F.H n) := by
  induction n with
  | zero =>
    intro F hF
    have : Subsingleton (((eF f).obj F).H 0) := subsingleton_H_of_iso
      (((sbc f).sheafHigherDirectImageZeroIso Ab.{u} Y.smallEtaleTopology
        X.smallEtaleTopology).app F).symm 0 (hF 0 0 rfl)
    exact (AddEquiv.ofBijective _ (f.bijective_smallEtaleLerayEdge_zero
      F)).symm.injective.subsingleton
  | succ m ih =>
    intro F hF; let ι := Injective.ι F; let S := ShortComplex.cokernelSequence ι
    have hS := TauCeti.cokernelSequence_shortExact ι; let G := eF f
    have : G.Additive := Functor.additive_of_preserves_binary_products G
    have : Injective (G.obj S.X₂) := (eA f).map_injective S.X₂ inferInstance
    let S₁ := ShortComplex.cokernelSequence (G.map S.f)
    have hS₁ := TauCeti.cokernelSequence_shortExact (G.map S.f)
    have hgf0 : G.map S.f ≫ G.map S.g = 0 := by rw [← G.map_comp, S.zero, G.map_zero]
    let α := cokernel.desc (G.map S.f) (G.map S.g) hgf0
    have : Mono α := (hS.exact.map_of_mono_of_preservesKernel G hS.mono_f
      inferInstance).mono_cokernelDesc
    have hα_cok : cokernel α ≅ cokernel (G.map S.g) :=
      { hom := cokernel.desc α (cokernel.π (G.map S.g)) (by apply coequalizer.hom_ext; simp [α])
        inv := cokernel.desc (G.map S.g) (cokernel.π α) (by
          rw [show G.map S.g = cokernel.π (G.map S.f) ≫ α from (cokernel.π_desc ..).symm, assoc,
            cokernel.condition, comp_zero])
        hom_inv_id := by apply coequalizer.hom_ext; simp
        inv_hom_id := by apply coequalizer.hom_ext; simp }
    let S₂ := ShortComplex.cokernelSequence α; have hS₂ := TauCeti.cokernelSequence_shortExact α
    have hR1iso : S₂.X₃ ≅ (f.smallEtaleHigherDirectImage 1).obj F := hα_cok ≪≫
      cokernelMapG_iso_rightDerivedOne G hS
    cases m with
    | zero =>
      have : Subsingleton (S₁.X₁.H 1) := subsingleton_H_of_iso
        (((sbc f).sheafHigherDirectImageZeroIso Ab.{u} Y.smallEtaleTopology
          X.smallEtaleTopology).app F).symm 1 (hF 1 0 rfl)
      have : Subsingleton (S₂.X₃.H 0) := subsingleton_H_of_iso hR1iso 0 (hF 0 1 rfl)
      have hsurjG : Function.Surjective (Sheaf.H.map (G.map S.g) 0) := fun y ↦ by
        obtain ⟨k, hk⟩ := (Sheaf.H.exact_map_map hS₂ 0 y).mp (Subsingleton.elim _ _)
        obtain ⟨x, hx⟩ := (Sheaf.H.exact_map_δ hS₁ 0 1 rfl k).mp (Subsingleton.elim _ _)
        exact ⟨x, by
          rw [show G.map S.g = S₁.g ≫ S₂.f from (cokernel.π_desc _ _ hgf0).symm]
          exact (Sheaf.H.map_comp_apply (n := 0) S₁.g S₂.f x).trans ((cA _ hx).trans hk)⟩
      have hsurjX : Function.Surjective (Sheaf.H.map S.g 0) := fun y ↦ by
        let eQ := AddEquiv.ofBijective _ (f.bijective_smallEtaleLerayEdge_zero S.X₃)
        let eI := AddEquiv.ofBijective _ (f.bijective_smallEtaleLerayEdge_zero S.X₂)
        obtain ⟨x, hx⟩ := hsurjG (eQ.symm y)
        exact ⟨eI x, by
          have hnat : eQ (Sheaf.H.map (G.map S.g) 0 x) = Sheaf.H.map S.g 0 (eI x) :=
            f.smallEtaleLerayEdge_naturality S.g 0 x
          rw [← hnat, hx, eQ.apply_symm_apply]⟩
      refine subsingleton_of_forall_eq 0 fun z ↦ ?_
      have : Subsingleton (S.X₂.H 1) := Abelian.Ext.subsingleton_of_injective _ _ _
      obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective hS 0 1 rfl this z
      obtain ⟨x, rfl⟩ := hsurjX y; exact (Sheaf.H.exact_map_δ hS 0 1 rfl _).mpr ⟨x, rfl⟩
    | succ k =>
      have : Subsingleton (S.X₃.H (k + 1)) := ih S.X₃ fun p q hpq ↦ by
        cases q with
        | zero =>
          obtain rfl : p = k + 1 := by omega
          refine subsingleton_H_of_iso (((sbc f).sheafHigherDirectImageZeroIso Ab.{u}
            Y.smallEtaleTopology X.smallEtaleTopology).app S.X₃) (k + 1) ?_
          have : Subsingleton (S₂.X₃.H (k + 1)) :=
            subsingleton_H_of_iso hR1iso (k + 1) (hF (k + 1) 1 (by omega))
          have : Subsingleton (S₂.X₁.H (k + 1)) := by
            have : Subsingleton (S₁.X₁.H (k + 2)) := subsingleton_H_of_iso
              (((sbc f).sheafHigherDirectImageZeroIso Ab.{u} Y.smallEtaleTopology
                X.smallEtaleTopology).app F).symm (k + 2) (hF (k + 2) 0 (by omega))
            have : Subsingleton (S₁.X₂.H (k + 1)) := Abelian.Ext.subsingleton_of_injective _ _ _
            exact subsingleton_of_forall_eq 0 fun x ↦ by
              obtain ⟨y, rfl⟩ := (Sheaf.H.exact_map_δ hS₁ (k + 1) (k + 2) rfl x).mp
                (Subsingleton.elim _ _); rw [Subsingleton.elim y 0, map_zero]; rfl
          exact subsingleton_of_forall_eq 0 fun x ↦ by
            obtain ⟨y, rfl⟩ := (Sheaf.H.exact_map_map hS₂ (k + 1) x).mp (Subsingleton.elim _ _)
            rw [Subsingleton.elim y 0, map_zero]; rfl
        | succ r =>
          exact subsingleton_H_of_iso (G.rightDerivedObjX₁IsoOfShortExact hS r).symm p
            (hF p (r + 2) (by omega))
      exact subsingleton_of_forall_eq 0 fun z ↦ by
        have : Subsingleton (S.X₂.H (k + 2)) := Abelian.Ext.subsingleton_of_injective _ _ _
        obtain ⟨y, rfl⟩ := Sheaf.H.δ_surjective hS (k + 1) (k + 2) rfl this z
        rw [Subsingleton.elim y 0, map_zero]; rfl

/-- Sections of a small-étale sheaf over an empty étale scheme form a subsingleton. -/
theorem subsingleton_obj_of_isEmpty_smallEtale {X : Scheme.{u}}
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (U : X.Etale) [IsEmpty U.left] :
    Subsingleton (G.obj.obj (op U)) :=
  subsingleton_of_forall_eq 0 fun _ ↦ sh_sep_smallEtale G Fin.elim0 (fun a ↦ Fin.elim0 a)
    (Set.eq_univ_of_forall fun z ↦ isEmptyElim z) (fun a ↦ Fin.elim0 a)

/-- On an empty scheme, every small étale cohomology group vanishes in every degree `q : ℕ`. -/
theorem subsingleton_smallEtaleH_of_isEmpty {X : Scheme.{u}} [IsEmpty X]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) : Subsingleton (F.H q) := by
  refine Sheaf.subsingleton_H_of_isZero ?_ q; rw [IsZero.iff_id_eq_zero]; ext U s
  have : IsEmpty U.unop.left := ⟨fun z ↦ isEmptyElim (show X from U.unop.hom z)⟩
  exact @Subsingleton.elim _ (subsingleton_obj_of_isEmpty_smallEtale F U.unop) _ _

/-- Every étale neighbourhood of the closed point of a Henselian local ring admits a global section
extending the closed-point lift. -/
theorem exists_section_of_strictHenselian (A : Type u) [CommRing A] [HenselianLocalRing A]
    (V : (Spec (.of A)).Etale) (v : Spec (.of (IsLocalRing.ResidueField A)) ⟶ V.left)
    (hv : v ≫ V.hom = Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) :
    ∃ sec : Spec (.of A) ⟶ V.left, sec ≫ V.hom = 𝟙 (Spec (.of A)) ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ sec = v := by
  obtain ⟨B, _, _, _, pt, m, hm_w, hm_v⟩ :=
    exists_affineEtale_nbhd (𝟙 (Spec (.of A))) V v (hv.trans (comp_id _).symm)
  obtain ⟨σ, hσ⟩ := (TauCeti.HenselianLocalRing.comp_bijective (R := A) (S := B)).2 pt
  refine ⟨Spec.map (crH σ.toRingHom) ≫ m, ?_, ?_⟩
  · rw [assoc, hm_w, comp_id, ← Spec.map_comp]
    exact (cA Spec.map (by ext a; exact σ.commutes a : crH (algebraMap A B) ≫ crH σ.toRingHom = 𝟙
      _)).trans (Spec.map_id _)
  · rw [← assoc, ← Spec.map_comp, ← hm_v]; congr 1
    exact cA Spec.map (by ext b; exact DFunLike.congr_fun hσ b)

/-- Every covering sieve of the terminal object on `(Spec A)_ét` is maximal for strictly Henselian
local `A`. -/
instance isLocalSite_smallEtaleTopology_of_strictHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] :
    (Spec (.of A)).smallEtaleTopology.IsLocalSite where
  eq_top_of_mem R hR := by
    let S := Spec (.of A); let s := Spec.map (crH (IsLocalRing.residue A))
    let eTop := terminalIsoIsTerminal (Scheme.Etale.mkIdTerminal S)
    rw [← Sieve.id_mem_iff_eq_top, ← eTop.hom_inv_id]
    have hs : (s ≫ eTop.inv.left) ≫ (⊤_ S.Etale).hom = s :=
      (assoc ..).trans ((cA (s ≫ ·) (MorphismProperty.Over.w eTop.inv)).trans (comp_id s))
    obtain ⟨V, g, hg, y, -⟩ := (ptEt s).jointly_surjective R hR (Over.homMk _ hs)
    obtain ⟨sec, hsec, -⟩ := exists_section_of_strictHenselian A V y.left (Over.w y)
    let f : etMk (𝟙 S) ⟶ V := oMk sec (hsec.trans (id_comp _).symm) trivial
    exact R.downward_closed ((terminalIsTerminal.hom_ext eTop.inv (f ≫ g)) ▸
      R.downward_closed hg f) _

/-- On any local site `(C, J)`, global sections `Sheaf.Γ J AddCommGrpCat` preserve epimorphisms. -/
theorem preservesEpimorphisms_Gamma_of_isLocalSite {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [J.IsLocalSite] [HasSheafify J AddCommGrpCat.{v}]
    [J.HasSheafCompose (forget AddCommGrpCat.{v})] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [Balanced (Sheaf J AddCommGrpCat.{v})] :
    (Sheaf.Γ J AddCommGrpCat.{v}).PreservesEpimorphisms where
  preserves {F G} f hf := by
    rw [AddCommGrpCat.epi_iff_surjective]; intro y
    have : Sheaf.IsLocallySurjective f :=
      (Sheaf.isLocallySurjective_iff_epi' (A := AddCommGrpCat.{v}) f).mpr hf
    let e := Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{v} (terminalIsTerminal (C := C))
    have heq : Presheaf.imageSieve f.hom (U := ⊤_ C) (e.hom.app G y) = ⊤ :=
      GrothendieckTopology.IsLocalSite.eq_top_of_mem _
        (Presheaf.imageSieve_mem J f.hom (U := op (⊤_ C)) (e.hom.app G y))
    obtain ⟨x', hx'⟩ := show Presheaf.imageSieve f.hom (U := ⊤_ C) (e.hom.app G y) (𝟙 (⊤_ C)) by
      rw [heq]; trivial
    exact ⟨e.inv.app F x', ConcreteCategory.injective_of_mono_of_preservesPullback (e.hom.app G)
      ((cH (e.hom.naturality f) (e.inv.app F x')).trans ((cA (f.hom.app (op (⊤_ C))) (cH
        (e.inv_hom_id_app F) x')).trans (by simpa using hx')))⟩

/-- Positive-degree étale cohomology vanishes on `Spec A` for strictly Henselian local `A`. -/
instance subsingleton_H_succ_spec_of_strictHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (F.H (n + 1)) := by
  have := preservesEpimorphisms_Gamma_of_isLocalSite (Spec (.of A)).smallEtaleTopology
  have : Projective ((constantSheaf (Spec (.of A)).smallEtaleTopology Ab.{u}).obj
      (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafΓAdj (Spec (.of A)).smallEtaleTopology Ab.{u}).map_projective _ inferInstance
  exact Abelian.Ext.subsingleton_of_projective _ F n

/-- Conservative stalk criterion for isomorphisms of small-étale abelian sheaves. -/
theorem isIso_of_stalks_isIso {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (φ : F ⟶ G)
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
      IsIso ((Scheme.pointSmallEtale x).sheafFiber.map φ)) : IsIso φ := by
  rw [((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    Ab.{u}).isIso_iff]
  intro Φ; obtain ⟨s, hs⟩ := (ObjectProperty.ofObj_iff _ Φ.obj).mp Φ.property
  rw [← hs]; exact h _ _

/-- Conservative stalk criterion for vanishing of a small-étale abelian sheaf. -/
theorem isZero_of_stalks_isZero {X : Scheme.{u}}
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
      IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj F)) : IsZero F := by
  have : IsIso (0 : F ⟶ 0) := isIso_of_stalks_isIso (0 : F ⟶ 0) fun Ω _ _ x ↦
    ⟨0, (h Ω x).eq_of_src _ _, (((ptEt x).sheafFiber (A := Ab.{u})).map_isZero
      (isZero_zero _)).eq_of_src _ _⟩
  exact IsZero.of_iso (isZero_zero _) (asIso (0 : F ⟶ 0))

private lemma exact_of_stalks_exact {X : Scheme.{u}} (S : ShortComplex (EtSh.{u} X))
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
      (S.map ((ptEt x).sheafFiber (A := Ab.{u}))).Exact) : S.Exact :=
  (ShortComplex.exact_iff_isZero_homology S).mpr <| isZero_of_stalks_isZero _ fun Ω _ _ x ↦
    IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h Ω x))
      (S.mapHomologyIso ((ptEt x).sheafFiber (A := Ab.{u}))).symm

/-- Conservative stalk criterion for short exactness of a complex of small-étale abelian sheaves. -/
theorem shortExact_of_stalks_shortExact {X : Scheme.{u}}
    (S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
      (S.map (Scheme.pointSmallEtale x).sheafFiber).ShortExact) : S.ShortExact :=
  ShortComplex.ShortExact.mk' (exact_of_stalks_exact S fun Ω _ _ x ↦ (h Ω x).exact)
    (((ShortComplex.mk (0 : 0 ⟶ S.X₁) S.f zero_comp).exact_iff_mono rfl).mp <|
      exact_of_stalks_exact _ fun Ω _ _ x ↦ ((ShortComplex.mk (0 : 0 ⟶ S.X₁) S.f zero_comp).map
        ((ptEt x).sheafFiber (A := Ab.{u}))).exact_iff_mono (by simp) |>.mpr (h Ω x).mono_f)
    (((ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) comp_zero).exact_iff_epi rfl).mp <|
      exact_of_stalks_exact _ fun Ω _ _ x ↦ ((ShortComplex.mk S.g (0 : S.X₃ ⟶ 0) comp_zero).map
        ((ptEt x).sheafFiber (A := Ab.{u}))).exact_iff_epi (by simp) |>.mpr (h Ω x).epi_g)

open TauCeti.StrictHenselization in
/-- For any commutative ring `R` and any separably closed `R`-field `Ω`, the residue field of
`TauCeti.StrictHenselization.algebra R Ω` is separably closed. -/
instance isSepClosed_residueField_strictHenselization (R Ω : Type u) [CommRing R] [Field Ω] [Algebra
  R Ω] [IsSepClosed Ω] :
    IsSepClosed (IsLocalRing.ResidueField (TauCeti.StrictHenselization.algebra R Ω)) := by
  let A := algebra R Ω
  have : IsLocalHom (toTarget R Ω).toRingHom := IsLocalHom.mk fun a ha ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal, ← ker_toTarget_eq_maximalIdeal, RingHom.mem_ker]
    exact ha.ne_zero
  let ι := IsLocalRing.ResidueField.lift (toTarget R Ω).toRingHom
  have hι_res (a : A) : ι (IsLocalRing.residue A a) = toTarget R Ω a :=
    IsLocalRing.ResidueField.lift_residue_apply _ a
  refine IsSepClosed.of_exists_root _ fun p hp hirr hsep ↦ ?_
  have hdeg : (p.map ι).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective ι.injective]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨α, hα⟩ := IsSepClosed.exists_root (p.map ι) hdeg hsep.map
  have hderiv_ne : (p.map ι).derivative.eval α ≠ 0 := fun h0 ↦ by
    obtain ⟨u, v, huv⟩ := (hsep.map : (p.map ι).Separable)
    have hev := congrArg (Polynomial.eval α) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hα.eq_zero, mul_zero,
      zero_add, h0] at hev; exact zero_ne_one hev
  obtain ⟨Q, hQp, -, hQmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts (R := A) (f := IsLocalRing.residue A) p).mpr fun _ ↦
    Ideal.Quotient.mk_surjective _) hp
  obtain ⟨B, b, hb⟩ := exists_stage_family R Ω fun i : Fin Q.natDegree ↦ Q.coeff i
  let g := TauCeti.Polynomial.monicOfCoeff b
  have hg : g.Monic := TauCeti.Polynomial.monic_monicOfCoeff b
  have hgQ : g.map (stage R Ω B).toRingHom = Q := by
    simpa only [g, TauCeti.Polynomial.map_monicOfCoeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, hb] using TauCeti.Polynomial.monicOfCoeff_coeff hQmonic rfl
  have hmap_g : g.map ((toTarget R Ω).comp (stage R Ω B)).toRingHom = p.map ι := by
    have hcomp : ((toTarget R Ω).comp (stage R Ω B)).toRingHom =
        (ι.comp (IsLocalRing.residue A)).comp (stage R Ω B).toRingHom :=
      RingHom.ext fun x ↦ (hι_res _).symm
    rw [hcomp, ← Polynomial.map_map, ← Polynomial.map_map, hgQ, hQp]
  have hpt_eq : B.obj.hom.hom.toRingHom = (ULift.ringEquiv (R := Ω)).symm.toRingHom.comp
      ((toTarget R Ω).comp (stage R Ω B)).toRingHom := RingHom.ext fun x ↦ ULift.ext (by
    change (B.obj.hom.hom x).down = toTarget R Ω (stage R Ω B x)
    rw [← Neighbourhood.point_apply, ← toTarget_stage_apply])
  have hev_eq (q : Polynomial (IsLocalRing.ResidueField A)) (f : Polynomial B.obj.left)
      (hf : f.map ((toTarget R Ω).comp (stage R Ω B)).toRingHom = q.map ι) :
      (f.eval₂ B.obj.hom.hom.toRingHom (ULift.up α)).down = (q.map ι).eval α := by
    rw [hpt_eq, ← Polynomial.eval_map, ← Polynomial.map_map, hf]
    change (ULift.ringEquiv (R := Ω)).toRingHom (Polynomial.eval (ULift.up α) ((q.map ι).map
      (ULift.ringEquiv (R := Ω)).symm.toRingHom)) = _
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, show (ULift.ringEquiv (R := Ω)).toRingHom.comp
      (ULift.ringEquiv (R := Ω)).symm.toRingHom = RingHom.id Ω from RingHom.ext fun _ ↦ rfl,
      Polynomial.eval₂_id]; rfl
  have hroot : g.eval₂ B.obj.hom.hom.toRingHom (ULift.up α) = 0 :=
    ULift.ext ((hev_eq p g hmap_g).trans hα.eq_zero)
  have hunit : IsUnit (g.derivative.eval₂ B.obj.hom.hom.toRingHom (ULift.up α)) := by
    apply (MulEquiv.isUnit_map (ULift.ringEquiv (R := Ω))).mp
    change IsUnit (g.derivative.eval₂ B.obj.hom.hom.toRingHom (ULift.up α)).down
    rw [hev_eq p.derivative g.derivative (by rw [← Polynomial.derivative_map, hmap_g,
      Polynomial.derivative_map]), ← Polynomial.derivative_map]
    exact hderiv_ne.isUnit
  obtain ⟨D, φ, c, hc, hpoint⟩ := B.exists_refinement_isRoot R Ω g hg (ULift.up α) hroot hunit
  refine ⟨IsLocalRing.residue A (stage R Ω D c), ι.injective ?_⟩
  rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hι_res, toTarget_stage_apply,
    Neighbourhood.point_apply, hpoint]; exact hα.eq_zero
end LerayAndStrictlyHenselian
/-! ### Section 2: Finite Pushforward Exactness (SGA 4 VIII §5.5) and Noether Normalization -/
section FinitePushforwardExactness
/-- Every algebraic extension of a separably closed field is separably closed. -/
theorem isSepClosed_of_isAlgebraic (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsSepClosed K] [Algebra.IsAlgebraic K L] : IsSepClosed L := by
  let _ : Algebra K (SeparableClosure L) :=
    ((algebraMap L (SeparableClosure L)).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic K (SeparableClosure L) := Algebra.IsAlgebraic.trans K L _
  have hpiK : IsPurelyInseparable K (SeparableClosure L) := inferInstance
  have hpiL : IsPurelyInseparable L (SeparableClosure L) := by
    let q := ringExpChar K; have := ringExpChar.expChar K
    have := expChar_of_injective_ringHom (algebraMap K L).injective q
    have := expChar_of_injective_ringHom (algebraMap L (SeparableClosure L)).injective q
    rw [isPurelyInseparable_iff_pow_mem L q]; intro x
    obtain ⟨n, c, hc⟩ := (isPurelyInseparable_iff_pow_mem K q).mp hpiK x
    exact ⟨n, algebraMap K L c, by rw [← IsScalarTower.algebraMap_apply K L _, hc]⟩
  exact IsSepClosed.of_ringEquiv (RingEquiv.ofBijective _
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable L (SeparableClosure L))).symm

private def cornerCompressRingHom {B : Type u} [CommRing B] {e : B} (he : IsIdempotentElem e) :
    B →+* he.Corner where
  toFun := he.compress
  map_one' := Subtype.ext (by simp [he.eq])
  map_mul' x y := Subtype.ext (by
    rw [he.val_compress]; change e * (x * y) * e = (he.compress x).1 * (he.compress y).1
    rw [he.val_compress, he.val_compress]
    calc e * (x * y) * e = (e * e) * (x * y) * (e * e) := by rw [he.eq]
      _ = (e * x * e) * (e * y * e) := by ring)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    rw [he.val_compress]; change e * (x + y) * e = (he.compress x).1 + (he.compress y).1
    rw [he.val_compress, he.val_compress]; ring)

private lemma ker_cornerCompressRingHom {B : Type u} [CommRing B] {e : B}
    (he : IsIdempotentElem e) : RingHom.ker (cornerCompressRingHom he) = Ideal.span {1 - e} := by
  ext x; simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
  rw [show (cornerCompressRingHom he x = 0) ↔ (cornerCompressRingHom he x).1 = (0 : B) from
    Subtype.ext_iff, show (cornerCompressRingHom he x).1 = e * x * e from he.val_compress x]
  exact ⟨fun hx ↦ ⟨x, by linear_combination hx - x * he.eq⟩,
    fun ⟨c, hc⟩ ↦ by subst hc; linear_combination -c * e * he.eq⟩

/-- **Finite algebras over a strictly Henselian local ring have acyclic étale cohomology**
(SGA 4 VIII §5.5): if `A` is strictly Henselian local and `B` is module-finite over `A`, then
`H^{q+1}_ét(Spec B, F) = 0` for every abelian sheaf `F` and every `q : ℕ`. -/
theorem subsingleton_H_succ_spec_finite_of_strictHenselian (A B : Type u) [CommRing A]
  [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] [CommRing B] [Algebra A B]
    [Module.Finite A B] (F : Sheaf (Spec (.of B)).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    Subsingleton (F.H (q + 1)) := by
  have : TauCeti.IsSemiperfectRing B := TauCeti.IsSemiperfectRing.of_henselianRing A B
  obtain ⟨n, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := B)
  let B_i (i : Fin n) := (he.idem i).Corner
  let π_i (i : Fin n) : B →+* B_i i := cornerCompressRingHom (he.idem i)
  let f_i (i : Fin n) : Spec (.of (B_i i)) ⟶ Spec (.of B) := Spec.map (crH (π_i i))
  have hπ_surj (i : Fin n) : Function.Surjective (π_i i) :=
    fun y ↦ ⟨y.1, (he.idem i).compress_val y⟩
  have hf_open (i : Fin n) : IsOpenImmersion (f_i i) := (isOpenImmersion_SpecMap_iff_of_surjective _
    (hπ_surj i)).mpr ⟨1 - e i, (he.idem i).one_sub, ker_cornerCompressRingHom (he.idem i)⟩
  have hcov : ⋃ i, Set.range (f_i i) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hnot : ∃ i, e i ∉ p.asIdeal := by
      by_contra! hall; exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (he.complete ▸
        Ideal.sum_mem p.asIdeal fun i _ ↦ hall i))
    obtain ⟨i, hi⟩ := hnot
    refine ⟨i, (_root_.range_comap_of_surjective _ _ (hπ_surj i)).symm ▸ ?_⟩
    change RingHom.ker (π_i i) ≤ p.asIdeal
    rw [ker_cornerCompressRingHom (he.idem i), Ideal.span_singleton_le_iff_mem]
    exact (p.isPrime.mem_or_mem (by
      rw [show e i * (1 - e i) = 0 by linear_combination -(he.idem i).eq]; exact p.asIdeal.zero_mem
      )).resolve_left hi
  have hdisj {i j : Fin n} (hij : i ≠ j) :
      IsEmpty (Limits.pullback (f_i i) (f_i j) : Scheme.{u}) := ⟨fun z ↦ by
    let p : PrimeSpectrum B := (pullback.fst (f_i i) (f_i j) ≫ f_i i) z
    have hpi : p ∈ Set.range (PrimeSpectrum.comap (π_i i)) := ⟨_, rfl⟩
    have hpj : p ∈ Set.range (PrimeSpectrum.comap (π_i j)) := ⟨pullback.snd (f_i i) (f_i j) z,
      cA (fun φ : pullback (f_i i) (f_i j) ⟶ Spec (.of B) ↦ φ z) pullback.condition.symm⟩
    rw [_root_.range_comap_of_surjective _ _ (hπ_surj i), ker_cornerCompressRingHom] at hpi
    rw [_root_.range_comap_of_surjective _ _ (hπ_surj j), ker_cornerCompressRingHom] at hpj
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      rw [show (1 : B) = (1 - e i) + e i * (1 - e j) + e i * e j by ring, he.ortho hij, add_zero]
      exact p.asIdeal.add_mem (hpi (Ideal.subset_span rfl))
        (p.asIdeal.mul_mem_left (e i) (hpj (Ideal.subset_span rfl)))))⟩
  have hB_strict (i : Fin n) :
      HenselianLocalRing (B_i i) ∧ IsSepClosed (IsLocalRing.ResidueField (B_i i)) := by
    have : Module.Finite B (B_i i) := Module.Finite.of_surjective (Algebra.ofId B (B_i
      i)).toLinearMap fun y ↦ ⟨y.1, Subtype.ext ((he.idem i).corner_val_mul y)⟩
    have : IsScalarTower A B (B_i i) := ⟨fun a b c ↦ Subtype.ext (smul_assoc a b c.1)⟩
    have : Module.Finite A (B_i i) := Module.Finite.trans B (B_i i)
    have : HenselianLocalRing (B_i i) := TauCeti.HenselianLocalRing.of_finite A (B_i i)
    have : IsLocalHom (algebraMap A (B_i i)) := IsLocalHom.mk fun a ha ↦ by
      by_contra hna
      have hcomap := Ideal.comap_eq_maximalIdeal_of_isIntegral (R := A)
        (IsLocalRing.maximalIdeal (B_i i))
      have ha_m : a ∈ Ideal.comap (algebraMap A (B_i i)) (IsLocalRing.maximalIdeal (B_i i)) := by
        rw [hcomap]; exact (IsLocalRing.mem_maximalIdeal a).mpr hna
      exact (IsLocalRing.notMem_maximalIdeal.mpr ha) ha_m
    let _ : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField (B_i i)) :=
      (IsLocalRing.ResidueField.map (algebraMap A (B_i i))).toAlgebra
    have : Algebra.IsAlgebraic (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField (B_i i)) :=
      ⟨fun y ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨p, hpm, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
        refine ⟨p.map (IsLocalRing.residue A), (hpm.map _).ne_zero, ?_⟩
        change Polynomial.eval₂ (algebraMap (IsLocalRing.ResidueField A) _)
          (IsLocalRing.residue (B_i i) b) (p.map (IsLocalRing.residue A)) = 0
        have hcomp : (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField
            (B_i i))).comp (IsLocalRing.residue A) =
            (IsLocalRing.residue (B_i i)).comp (algebraMap A (B_i i)) :=
          RingHom.ext fun a ↦ IsLocalRing.ResidueField.map_residue (algebraMap A (B_i i)) a
        rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpb, map_zero]⟩
    exact ⟨inferInstance, isSepClosed_of_isAlgebraic (IsLocalRing.ResidueField A) _⟩
  let S := Spec (.of B); let T : S.Etale := etMk (𝟙 S); let U (i : Fin n) : S.Etale := etMk (f_i i)
  let g_i (i : Fin n) : U i ⟶ T := oMk (f_i i) (comp_id _) trivial
  have hΓ : (Sheaf.Γ S.smallEtaleTopology Ab.{u}).PreservesEpimorphisms :=
    ⟨fun {G₁ G₂} φ hφ ↦ (AddCommGrpCat.epi_iff_surjective _).mpr fun y ↦ by
      let eT := Sheaf.ΓNatIsoSheafSections S.smallEtaleTopology Ab.{u} (Scheme.Etale.mkIdTerminal S)
      let y0 := eT.hom.app G₂ y
      have hlift (i : Fin n) : ∃ x : G₁.obj.obj (op (U i)),
          φ.hom.app (op (U i)) x = G₂.obj.map (g_i i).op y0 := by
        have := (hB_strict i).1; have := (hB_strict i).2
        have := preservesEpimorphisms_Gamma_of_isLocalSite (Spec (.of (B_i i))).smallEtaleTopology
        have : Epi ((eB (f_i i)).map φ) := Functor.PreservesEpimorphisms.preserves φ
        have hSi := (AddCommGrpCat.epi_iff_surjective ((Sheaf.Γ _ Ab.{u}).map
          ((eB (f_i i)).map φ))).mp inferInstance
        let slIso := (smallEtaleSliceRestrictIsoPullback (U i)).symm
        let eTi := Sheaf.ΓNatIsoSheafSections (Spec (.of (B_i i))).smallEtaleTopology Ab.{u}
          (Scheme.Etale.mkIdTerminal _)
        let T_i := etMk (𝟙 (Spec (.of (B_i i))))
        have hobj (G : EtSh.{u} S) :
            ((smallEtaleSliceRestrict S (U i) Ab.{u}).obj G).obj.obj (op T_i) = G.obj.obj (op (U i))
            := smallEtaleSliceRestrict_obj_obj S (U i) G (op T_i)
        let y_i := eqToHom (hobj G₂).symm (G₂.obj.map (g_i i).op y0)
        obtain ⟨x_i, hx_i⟩ := hSi (eTi.inv.app _ ((slIso.inv.app G₂).hom.app (op T_i) y_i))
        refine ⟨eqToHom (hobj G₁) ((slIso.hom.app G₁).hom.app (op T_i) (eTi.hom.app _ x_i)), ?_⟩
        have h2 := cA ((slIso.hom.app G₂).hom.app (op T_i))
          (((cH (eTi.hom.naturality ((eB (f_i i)).map φ)) x_i).symm.trans
            (cA (eTi.hom.app _) hx_i)).trans (cH (eTi.inv_hom_id_app _) _))
        have h3 := cH (cA (fun η : ((eB (f_i i)).obj G₁) ⟶ _ ↦ η.hom.app (op T_i))
          (slIso.hom.naturality φ)) (eTi.hom.app _ x_i)
        have h4 := cH (cA (fun η : ((smallEtaleSliceRestrict S (U i) Ab.{u}).obj G₂) ⟶ _ ↦
          η.hom.app (op T_i)) (slIso.inv_hom_id_app G₂)) y_i
        have hnat_eq : ((smallEtaleSliceRestrict S (U i) Ab.{u}).map φ).hom.app (op T_i) ≫
            eqToHom (hobj G₂) = eqToHom (hobj G₁) ≫ φ.hom.app (op (U i)) :=
          ((cA (· ≫ eqToHom (hobj G₂)) (smallEtaleSliceRestrict_map_hom_app S (U i) φ
            (op T_i))).trans (assoc ..)).trans (cA (eqToHom (hobj G₁) ≫ ·)
            (((assoc ..).trans (cA (φ.hom.app (op (U i)) ≫ ·) ((eqToHom_trans (hobj G₂).symm
              (hobj G₂)).trans (eqToHom_refl _ _)))).trans (comp_id _)))
        exact (cH hnat_eq _).symm.trans ((cA (eqToHom (hobj G₂)) (h3.symm.trans (h2.trans
          h4))).trans (cH ((eqToHom_trans (hobj G₂).symm (hobj G₂)).trans (eqToHom_refl _ _)) _))
      choose x_i hx_i using hlift
      obtain ⟨x0, hx0⟩ := sh_glue_smallEtale G₁ U g_i hcov x_i fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          have hMon : Mono (g_i i) := ⟨fun _ _ hab ↦ MorphismProperty.Over.Hom.ext <|
            (cancel_mono (f_i i)).mp (cA (·.left) hab)⟩
          rw [(cancel_mono (g_i i)).mp (pullback.condition : pullback.fst (g_i i) (g_i i) ≫ _ = _)]
        · have : IsEmpty (Limits.pullback ((Scheme.Etale.forget S ⋙ Over.forget S).map (g_i i))
              ((Scheme.Etale.forget S ⋙ Over.forget S).map (g_i j)) : Scheme.{u}) := hdisj hij
          let eP := PreservesPullback.iso (Scheme.Etale.forget S ⋙ Over.forget S) (g_i i) (g_i j)
          have : IsEmpty (pullback (g_i i) (g_i j)).left := ⟨fun z ↦ isEmptyElim (eP.hom z)⟩
          exact @Subsingleton.elim _ (subsingleton_obj_of_isEmpty_smallEtale G₁ _) _ _
      exact ⟨eT.inv.app G₁ x0, ConcreteCategory.injective_of_mono_of_preservesPullback (eT.hom.app
        G₂) ((cH (eT.hom.naturality φ) _).trans <| (cA (φ.hom.app (op T)) (cH (eT.inv_hom_id_app
        G₁) x0)).trans <| sub_eq_zero.mp <| sh_sep_smallEtale G₂ U g_i hcov (fun i ↦ by
        rw [map_sub, sub_eq_zero]; exact (cH (φ.hom.naturality (g_i i).op) x0).symm.trans (by
          change φ.hom.app (op (U i)) (G₁.obj.map (g_i i).op x0) = _; rw [hx0 i, hx_i i])))⟩⟩
  have : Projective ((constantSheaf S.smallEtaleTopology Ab.{u}).obj (AddCommGrpCat.of (ULift ℤ)))
    := (constantSheafΓAdj S.smallEtaleTopology Ab.{u}).map_projective _ inferInstance
  exact Abelian.Ext.subsingleton_of_projective _ F q

/-- **SGA 4 VIII §5.5 (Finite pushforward higher direct image vanishing)**: for finite `f : X ⟶ Y`,
`R^{q+1} f_* F = 0` for every abelian sheaf `F` on `X_ét` and every `q : ℕ`. -/
theorem isZero_higherDirectImage_succ_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    IsZero ((f.smallEtaleHigherDirectImage (q + 1)).obj F) := by
  refine isZero_of_stalks_isZero _ fun Ω _ _ ybar ↦ ?_
  let cov := Y.affineOpenCover; let idx := cov.idx (ybar default)
  let R : Type u := cov.X idx; let ι : Spec (.of R) ⟶ Y := cov.f idx
  have hsub : Set.range ybar ⊆ Set.range ι := fun _ ⟨z, hz⟩ ↦ hz ▸ Subsingleton.elim z default ▸
    cov.covers (ybar default)
  let ψ : CommRingCat.of R ⟶ CommRingCat.of Ω :=
    (Scheme.Spec.preimage (IsOpenImmersion.lift ι ybar hsub)).unop
  let _ : Algebra R Ω := ψ.hom.toAlgebra
  have hybar_eq : Spec.map (crH (algebraMap R Ω)) ≫ ι = ybar := by
    change Scheme.Spec.map ψ.op ≫ ι = ybar
    rw [Quiver.Hom.op_unop, Scheme.Spec.map_preimage, IsOpenImmersion.lift_fac]
  let A := TauCeti.StrictHenselization.algebra R Ω
  let ysh : Spec (.of A) ⟶ Y := Spec.map (crH (algebraMap R A)) ≫ ι
  have hsub_fib : Subsingleton (((eB (pullback.fst f ysh)).obj F).H (q + 1)) := by
    let P := pullback f ysh; have : IsFinite (pullback.snd f ysh) := inferInstance
    have : IsAffine P := isAffine_of_isAffineHom (pullback.snd f ysh); let eP := P.isoSpec
    let φ : CommRingCat.of A ⟶ Γ(P, ⊤) :=
      (Scheme.ΓSpecIso (.of A)).inv ≫ (pullback.snd f ysh).appTop
    have hφ_fin : φ.hom.Finite := by
      have : IsFinite (eP.inv ≫ pullback.snd f ysh) := inferInstance
      have hspec : Spec.map φ = eP.inv ≫ pullback.snd f ysh := by
        rw [Iso.eq_inv_comp]; change P.toSpecΓ ≫ Spec.map φ = _
        rw [show Spec.map φ = Spec.map (pullback.snd f ysh).appTop ≫ Spec.map (Scheme.ΓSpecIso (.of
          A)).inv from Spec.map_comp _ _, ← assoc, ← Scheme.toSpecΓ_naturality _, assoc,
          ← SpecMap_ΓSpecIso_hom (.of A), ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, comp_id]
      exact (IsFinite.SpecMap_iff φ).mp (hspec.symm ▸ inferInstance)
    let _ : Algebra A Γ(P, ⊤) := φ.hom.toAlgebra
    have : Module.Finite A Γ(P, ⊤) := RingHom.finite_algebraMap.mp hφ_fin
    have := subsingleton_H_succ_spec_finite_of_strictHenselian A Γ(P, ⊤)
      ((eB eP.inv).obj ((eB (pullback.fst f ysh)).obj F)) q
    exact (AddEquiv.ofBijective _
      (eP.inv.bijective_smallEtaleCohomologyPullback _ (q + 1))).injective.subsingleton
  have hzero : IsZero ((ptEt (Spec.map (crH (algebraMap R Ω)) ≫ ι)).sheafFiber.obj
    ((f.smallEtaleHigherDirectImage (q + 1)).obj F)) := IsZero.of_iso
    (AddCommGrpCat.isZero_of_subsingleton _) (higherDirectImageStalkIsoStrictLocal (Ω := Ω) f ι F _)
  rwa [hybar_eq] at hzero

/-- **SGA 4 VIII §5.5 (Finite pushforward right exact)**: for finite `f`, `f_*` preserves epis. -/
instance preservesEpimorphisms_smallEtalePushforward_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] : (f.smallEtalePushforward AddCommGrpCat.{u}).PreservesEpimorphisms where
  preserves {F G} φ hφ := by
    let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (S.exact_of_f_is_kernel (kernelIsKernel φ)) inferInstance hφ
    let j := Injective.ι F; let g₁ := cokernel.π (kernel.ι φ ≫ j)
    let S₁ := ShortComplex.cokernelSequence (kernel.ι φ ≫ j)
    have hS₁ := TauCeti.cokernelSequence_shortExact (kernel.ι φ ≫ j)
    let push := eF f; have : push.Additive := Functor.additive_of_preserves_binary_products push
    have h0 : IsZero ((push.rightDerived 1).obj S₁.X₁) := by
      have h := isZero_higherDirectImage_succ_of_isFinite f S₁.X₁ 0
      rwa [f.smallEtaleHigherDirectImage_def 1] at h
    have : Epi (push.map g₁) := (push.epi_map_g_iff_isZero_rightDerived_one hS₁).mpr h0
    let w : G ⟶ cokernel (kernel.ι φ ≫ j) := hS.gIsCokernel.desc (CokernelCofork.ofπ (j ≫ g₁) (by
      change kernel.ι φ ≫ j ≫ g₁ = 0; rw [← assoc]; exact cokernel.condition _))
    have hw : φ ≫ w = j ≫ g₁ :=
      hS.gIsCokernel.fac (CokernelCofork.ofπ (j ≫ g₁) _) WalkingParallelPair.one
    let u : F ⟶ pullback w g₁ := pullback.lift φ j hw
    let kP : kernel φ ⟶ pullback w g₁ := pullback.lift 0 (kernel.ι φ ≫ j) (by simp [g₁])
    let SP := ShortComplex.mk kP (pullback.fst w g₁) (pullback.lift_fst _ _ _)
    have hSP : SP.ShortExact := ShortComplex.ShortExact.mk'
      (SP.exact_of_f_is_kernel (KernelFork.IsLimit.ofι kP (pullback.lift_fst _ _ _)
        (fun t ht ↦ hS₁.fIsKernel.lift (KernelFork.ofι (t ≫ pullback.snd w g₁) (by
          change (t ≫ pullback.snd w g₁) ≫ g₁ = 0
          rw [assoc, ← pullback.condition, ← assoc, ht, zero_comp])))
        (fun t ht ↦ pullback.hom_ext
          ((assoc _ kP _).trans ((cA (_ ≫ ·) (pullback.lift_fst 0 (kernel.ι φ ≫ j) _)).trans
            (comp_zero.trans ht.symm)))
          ((assoc _ kP _).trans ((cA (_ ≫ ·) (pullback.lift_snd 0 (kernel.ι φ ≫ j) _)).trans
            (hS₁.fIsKernel.fac (KernelFork.ofι _ _) WalkingParallelPair.zero))))
        (fun t ht m hm ↦ (cancel_mono (kernel.ι φ ≫ j)).mp <|
          (cA (m ≫ ·) (pullback.lift_snd 0 (kernel.ι φ ≫ j) _).symm).trans <|
            (assoc m kP _).symm.trans <| (cA (· ≫ pullback.snd w g₁) hm).trans
              (hS₁.fIsKernel.fac (KernelFork.ofι _ _) WalkingParallelPair.zero).symm)))
      (mono_of_mono_fac (pullback.lift_snd 0 (kernel.ι φ ≫ j) _))
      (epi_of_epi_fac (pullback.lift_fst φ j hw))
    have : IsIso u := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃
      ({ τ₁ := 𝟙 _, τ₂ := u, τ₃ := 𝟙 _,
         comm₁₂ := by
           dsimp [S, SP]; rw [id_comp]; apply pullback.hom_ext
           · rw [pullback.lift_fst, assoc, pullback.lift_fst, kernel.condition]
           · rw [pullback.lift_snd, assoc, pullback.lift_snd]
         comm₂₃ := by dsimp [S, SP]; rw [comp_id, pullback.lift_fst] } : S ⟶ SP) hS hSP
    let hpb : IsPullback φ j w g₁ := ⟨⟨hw⟩, ⟨IsLimit.ofIsoLimit (limit.isLimit _) (PullbackCone.ext
      (asIso u).symm ((Iso.inv_comp_eq (asIso u)).mpr (pullback.lift_fst φ j hw).symm).symm
      ((Iso.inv_comp_eq (asIso u)).mpr (pullback.lift_snd φ j hw).symm).symm)⟩⟩
    exact Abelian.epi_fst_of_isLimit (push.map w) (push.map g₁) (hpb.map push).isLimit

/-- **SGA 4 VIII §5.5 (Exactness)**: finite pushforward `f_*` preserves short exact sequences. -/
theorem shortExact_map_smallEtalePushforward_of_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})}
    (hS : S.ShortExact) : (S.map (f.smallEtalePushforward AddCommGrpCat.{u})).ShortExact :=
  have := hS.mono_f; have := hS.epi_g
  ShortComplex.ShortExact.mk' (hS.exact.map_of_mono_of_preservesKernel (eF f) hS.mono_f
    inferInstance) (inferInstanceAs (Mono ((eF f).map S.f)))
    (inferInstanceAs (Epi ((eF f).map S.g)))

/-- **SGA 4 VIII §5.5 (Finite pushforward cohomology iso)**: `H^n(Y_ét, f_* F) ≃+ H^n(X_ét, F)`. -/
def finitePushforwardCohomologyAddEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) :
    ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F).H n ≃+ F.H n :=
  AddEquiv.ofBijective (f.smallEtaleLerayEdge F n)
    (f.bijective_smallEtaleLerayEdge_of_isZero_higherDirectImage (F := F)
      (isZero_higherDirectImage_succ_of_isFinite f F) n)

/-- Evaluation of `finitePushforwardCohomologyAddEquiv` is the Leray edge map. -/
@[simp] theorem finitePushforwardCohomologyAddEquiv_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ) (x) :
    finitePushforwardCohomologyAddEquiv f F n x = f.smallEtaleLerayEdge F n x :=
  AddEquiv.ofBijective_apply _ _ x

/-- **Noether normalization reduction**: for nontrivial finite-type `k`-algebra `A` of dim `d`,
there is a finite `π : Spec A ⟶ 𝔸^d_k` with `H^n(Spec A, F) ≃+ H^n(𝔸^d_k, π_* F)`. -/
theorem noetherNormalization_smallEtaleH_equiv {k A : Type u} [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] {d : ℕ} (hdim : ringKrullDim A = d) :
    ∃ (π : Spec (.of A) ⟶ Spec (.of (MvPolynomial (Fin d) k))),
      IsFinite π ∧ ∀ (F : Sheaf (Spec (.of A)).smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ),
        Nonempty (F.H n ≃+ ((π.smallEtalePushforward AddCommGrpCat.{u}).obj F).H n) := by
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  have hs : ringKrullDim A = (s : WithBot ℕ∞) := by
    simpa [Nat.card_fin] using TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
      g.toRingHom hinj hfin.to_isIntegral
  obtain rfl : s = d := Nat.cast_injective (WithBot.coe_injective (hs.symm.trans hdim))
  let π : Spec (.of A) ⟶ Spec (.of (MvPolynomial (Fin s) k)) := Spec.map (crH g.toRingHom)
  have hπ : IsFinite π := (IsFinite.SpecMap_iff _).mpr hfin
  exact ⟨π, hπ, fun F n ↦ ⟨(finitePushforwardCohomologyAddEquiv π F n).symm⟩⟩
end FinitePushforwardExactness
/-! ### Section 3: Open-Closed Localization `0 → j_! j^* F → F → i_* i^* F → 0` -/
section OpenClosedLocalization
/-- A small étale sheaf `F` on `X` is `n`-torsion if `n • s = 0` on every `U : X.Etale`. -/
@[expose] def IsNTorsionSheaf {X : Scheme.{u}} (n : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  ∀ (U : X.Etale) (s : F.obj.obj (op U)), n • s = 0

private lemma isNTorsionSheaf_of_additive {X Y : Scheme.{u}} (G : EtSh.{u} X ⥤ EtSh.{u} Y)
    [G.Additive] {n : ℕ} {F : EtSh.{u} X} (hF : IsNTorsionSheaf n F) :
    IsNTorsionSheaf n (G.obj F) := by
  have h0 : n • 𝟙 F = 0 := by ext U s; exact hF U.unop s
  have h1 : n • 𝟙 (G.obj F) = 0 := by rw [← G.map_id, ← G.map_nsmul, h0, G.map_zero]
  exact fun U s ↦ cH (cA (fun φ : G.obj F ⟶ _ ↦ φ.hom.app (op U)) h1) s

/-- Pullback of an `n`-torsion sheaf along any morphism of schemes is `n`-torsion. -/
theorem isNTorsionSheaf_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (hF : IsNTorsionSheaf n F) :
    IsNTorsionSheaf n ((f.smallEtalePullback AddCommGrpCat.{u}).obj F) :=
  have : (eB f).Additive := Functor.additive_of_preserves_binary_products _
  isNTorsionSheaf_of_additive (eB f) hF

/-- Pushforward of an `n`-torsion sheaf along any morphism of schemes is `n`-torsion. -/
theorem isNTorsionSheaf_pushforward {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ}
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (hF : IsNTorsionSheaf n F) :
    IsNTorsionSheaf n ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F) :=
  fun U s ↦ hF ((sbc f).obj U) s

/-- Higher direct images preserve `n`-torsion sheaves. -/
theorem isNTorsionSheaf_higherDirectImage {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) {n : ℕ}
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (hF : IsNTorsionSheaf n F) :
    IsNTorsionSheaf n ((f.smallEtaleHigherDirectImage q).obj F) := by
  have : (eF f).Additive := Functor.additive_of_preserves_binary_products _
  have : (f.smallEtaleHigherDirectImage q).Additive := by
    rw [f.smallEtaleHigherDirectImage_def q]; infer_instance
  exact isNTorsionSheaf_of_additive (f.smallEtaleHigherDirectImage q) hF

/-- **Extension by zero `j_! : Sh(U_ét) ⥤ Sh(X_ét)`** for an open immersion `j : U ⟶ X`. -/
@[expose] def smallEtaleExtendByZero {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Sheaf U.smallEtaleTopology AddCommGrpCat.{u} ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (X.etaleSliceSheafEquiv (Scheme.Etale.mk j) AddCommGrpCat.{u}).functor ⋙
    (CategoryTheory.Over.forget (Scheme.Etale.mk j)).sheafPullback AddCommGrpCat.{u}
      (X.smallEtaleTopology.over (Scheme.Etale.mk j)) X.smallEtaleTopology

/-- Adjunction `j_! ⊣ j^*` for an open immersion `j : U ⟶ X`. -/
def smallEtaleExtendByZeroAdjunction {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    smallEtaleExtendByZero j ⊣ j.smallEtalePullback AddCommGrpCat.{u} :=
  ((X.etaleSliceSheafEquiv (etMk j) Ab.{u}).toAdjunction.comp
    ((CategoryTheory.Over.forget (etMk j)).sheafAdjunctionContinuous Ab.{u}
      (X.smallEtaleTopology.over (etMk j)) X.smallEtaleTopology)).ofNatIsoRight
    (smallEtaleSliceRestrictIsoPullback (etMk j))

/-- `smallEtaleExtendByZero j` preserves finite limits (left exact). -/
instance preservesFiniteLimits_smallEtaleExtendByZero {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : PreservesFiniteLimits (smallEtaleExtendByZero j) := by
  let h1 : PreservesFiniteLimits (X.etaleSliceSheafEquiv (etMk j) Ab.{u}).functor :=
    have := (X.etaleSliceSheafEquiv (etMk j) Ab.{u}).isEquivalence_functor
    preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} _ fun _ _ _ ↦ inferInstance
  let h2 := instPreservesFiniteLimitsOverForgetSheafPullbackSmallEtaleTopology X (etMk j)
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h1 h2

/-- `smallEtaleExtendByZero j` preserves finite colimits (right exact). -/
instance preservesFiniteColimits_smallEtaleExtendByZero {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] : PreservesFiniteColimits (smallEtaleExtendByZero j) :=
  (smallEtaleExtendByZeroAdjunction j).leftAdjoint_preservesColimits.{0, 0}.preservesFiniteColimits

/-- `smallEtaleExtendByZero j` is additive. -/
instance additive_smallEtaleExtendByZero {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (smallEtaleExtendByZero j).Additive :=
  (smallEtaleExtendByZeroAdjunction j).left_adjoint_additive

/-- Extension by zero `j_!` preserves short exact sequences (exact functor). -/
theorem shortExact_map_smallEtaleExtendByZero {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {S : ShortComplex (Sheaf U.smallEtaleTopology AddCommGrpCat.{u})} (hS : S.ShortExact) :
    (S.map (smallEtaleExtendByZero j)).ShortExact :=
  have := hS.mono_f; have := hS.epi_g; hS.map (smallEtaleExtendByZero j)

/-- Extension by zero `j_!` preserves `n`-torsion sheaves. -/
theorem isNTorsionSheaf_extendByZero {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {n : ℕ}
    {F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}} (hF : IsNTorsionSheaf n F) :
    IsNTorsionSheaf n ((smallEtaleExtendByZero j).obj F) :=
  isNTorsionSheaf_of_additive (smallEtaleExtendByZero j) hF

/-- Outside `Set.range j`, the geometric stalk `(j_! F)_{x̄}` vanishes. -/
theorem isZero_stalk_smallEtaleExtendByZero_of_notMem {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ X) (hx : xbar default ∉ Set.range j) :
    IsZero ((Scheme.pointSmallEtale xbar).sheafFiber.obj ((smallEtaleExtendByZero j).obj F)) := by
  let Φ := ptEt xbar; let M := Φ.sheafFiber.obj ((smallEtaleExtendByZero j).obj F)
  have hZeroSky : IsZero ((eB j).obj (Φ.skyscraperSheaf M)) := by
    refine IsZero.of_iso ?_ ((smallEtaleSliceRestrictIsoPullback (etMk j)).app (Φ.skyscraperSheaf
      M)).symm
    refine (IsZero.iff_id_eq_zero _).mpr ?_; ext V s
    have hEq := smallEtaleSliceRestrict_obj_obj X (etMk j) (Φ.skyscraperSheaf M) V
    let pt : Spec (.of Ω) := default; let W := etMk (V.unop.hom ≫ (etMk j).hom)
    have hEmp : IsEmpty (Φ.fiber.obj W) := ⟨fun φ ↦ hx ⟨V.unop.hom ((φ.left : Spec (.of Ω) ⟶ _) pt),
      cA (fun ψ : Spec (.of Ω) ⟶ X ↦ ψ pt) (Over.w φ)⟩⟩
    have : Subsingleton ((Φ.skyscraperSheaf M).obj.obj (op W)) := ⟨fun _ _ ↦
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective (Pi.hom_ext _ _ fun z ↦ hEmp.elim z)⟩
    exact (eqToIso hEq).addCommGroupIsoToAddEquiv.injective.subsingleton.elim _ _
  let adj := (smallEtaleExtendByZeroAdjunction j).comp (Φ.skyscraperSheafAdjunction (A := Ab.{u}))
  rw [IsZero.iff_id_eq_zero]; exact (adj.homEquiv F M).injective (hZeroSky.eq_of_tgt _ _)

private def overForgetDisc {C : Type*} [Category.{u} C] (U₀ : C) (Z : Cᵒᵖ) :
    Discrete (Z.unop ⟶ U₀) ⥤ CostructuredArrow (CategoryTheory.Over.forget U₀).op Z :=
  Discrete.functor fun h ↦ CostructuredArrow.mk (Y := op (CategoryTheory.Over.mk h)) (𝟙 Z)

private lemma overForgetDisc_final {C : Type*} [Category.{u} C] (U₀ : C) (Z : Cᵒᵖ) :
    (overForgetDisc U₀ Z).Final where
  out X₀ := by
    let ini : StructuredArrow X₀ (overForgetDisc U₀ Z) := StructuredArrow.mk (Y := Discrete.mk
      (X₀.hom.unop ≫ X₀.left.unop.hom)) (CostructuredArrow.homMk (CategoryTheory.Over.homMk
      X₀.hom.unop rfl : CategoryTheory.Over.mk (X₀.hom.unop ≫ X₀.left.unop.hom) ⟶ X₀.left.unop).op
      (comp_id _))
    have hI : IsInitial ini := IsInitial.ofUniqueHom (fun Y ↦ StructuredArrow.homMk
      (Discrete.eqToHom ((cA (· ≫ X₀.left.unop.hom)
        (Quiver.Hom.op_inj (Y.hom.w.symm.trans (comp_id _)))).trans
        (CategoryTheory.Over.w Y.hom.left.unop))) (by
        rcases Y with ⟨⟨⟩, ⟨h⟩, φ⟩
        have hw : X₀.hom.unop = φ.left.unop.left := Quiver.Hom.op_inj (φ.w.symm.trans (comp_id _))
        have hh := (cA (· ≫ X₀.left.unop.hom) hw).trans (CategoryTheory.Over.w φ.left.unop)
        subst hh; apply CostructuredArrow.hom_ext
        have hl : ((overForgetDisc U₀ Z).map (Discrete.eqToHom rfl : Discrete.mk (X₀.hom.unop ≫
          X₀.left.unop.hom) ⟶ _)).left = 𝟙 _ := cA CommaMorphism.left ((cA (overForgetDisc U₀ Z).map
          (Subsingleton.elim _ (𝟙 _))).trans ((overForgetDisc U₀ Z).map_id _))
        exact (cA (_ ≫ ·) hl).trans ((comp_id _).trans (Quiver.Hom.unop_inj (by ext1; exact hw)))))
      (fun _ _ ↦ by ext1; exact Subsingleton.elim _ _)
    have := hI.hasInitial; exact isConnected_of_hasInitial _

/-- For an open immersion `j : U ⟶ X`, the unit `F ⟶ j^* j_! F` is an isomorphism. -/
instance isIso_smallEtaleExtendByZeroAdjunction_unit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((smallEtaleExtendByZeroAdjunction j).unit.app F) := by
  let Uj := etMk j; let G := CategoryTheory.Over.forget Uj
  let J := X.smallEtaleTopology; let eEq := X.etaleSliceSheafEquiv Uj Ab.{u}
  have hFull : G.Full := ⟨fun {A B} f ↦ ⟨CategoryTheory.Over.homMk f
    (MorphismProperty.Over.Hom.ext ((cancel_mono j).mp (by
      change (f.left ≫ B.hom.left) ≫ j = A.hom.left ≫ j
      exact (assoc ..).trans ((cA (f.left ≫ ·) (MorphismProperty.Over.w B.hom)).trans
        ((MorphismProperty.Over.w f).trans (MorphismProperty.Over.w A.hom).symm))))), rfl⟩⟩
  have : G.op.Full := inferInstance; have : G.op.Faithful := inferInstance
  have hPw (P : (CategoryTheory.Over Uj)ᵒᵖ ⥤ Ab.{u}) : G.op.HasPointwiseLeftKanExtension P :=
    fun Z ↦ by
      have := overForgetDisc_final Uj Z
      exact Functor.Final.hasColimit_of_comp (overForgetDisc Uj Z)
  have hLKE (P : (CategoryTheory.Over Uj)ᵒᵖ ⥤ Ab.{u}) : G.op.HasLeftKanExtension P := inferInstance
  let adjC := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G Ab.{u} (J.over Uj) J
  let H := eEq.functor.obj F
  have hUnitC : IsIso (adjC.unit.app H) := by
    have : (X.etaleLocalizationEquiv Uj).symm.inverse.IsDenseSubsite U.smallEtaleTopology
      (J.over Uj) := X.instIsDenseSubsiteEtaleLocalizationFunctorEtale Uj
    have hHSC : (J.over Uj).HasSheafCompose (forget AddCommGrpCat.{u}) :=
      (X.etaleLocalizationEquiv Uj).symm.hasSheafCompose (J.over Uj) U.smallEtaleTopology _
    let uLan : H.obj ⟶ (G.op ⋙ G.op.lan.obj H.obj) := (G.op.lanAdjunction Ab.{u}).unit.app H.obj
    have : IsIso uLan := inferInstance; let tSh := CategoryTheory.toSheafify J (G.op.lan.obj H.obj)
    have hEq : (adjC.unit.app H).hom = uLan ≫ Functor.whiskerLeft G.op tSh := rfl
    have hLI : Presheaf.IsLocallyInjective (J.over Uj) (adjC.unit.app H).hom :=
      ⟨fun {A} x y hxy ↦ by
        rw [hEq] at hxy
        refine (J.over Uj).superset_covering ?_ (J.overEquiv_symm_mem_over A.unop _
          (Presheaf.equalizerSieve_mem J tSh (uLan.app A x) (uLan.app A y) hxy))
        intro B g hg
        have hgb : (G.op.lan.obj H.obj).map g.left.op (uLan.app A x) =
            (G.op.lan.obj H.obj).map g.left.op (uLan.app A y) :=
          (Sieve.overEquiv_symm_iff _ _).mp hg
        have hnat (z : H.obj.obj A) : uLan.app (op B) (H.obj.map g.op z) =
            (G.op.lan.obj H.obj).map g.left.op (uLan.app A z) := by
          have := cH (uLan.naturality g.op) z
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at this; exact this
        exact (ConcreteCategory.bijective_of_isIso (uLan.app (op B))).1
          ((hnat x).trans (hgb.trans (hnat y).symm))⟩
    have hLS : Presheaf.IsLocallySurjective (J.over Uj) (adjC.unit.app H).hom :=
      ⟨fun {A} y ↦ by
        refine (J.over Uj).superset_covering ?_ (J.overEquiv_symm_mem_over A _
          (Presheaf.imageSieve_mem J tSh y))
        intro B g hg; obtain ⟨z, hz⟩ := (Sieve.overEquiv_symm_iff _ _).mp hg
        obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (uLan.app (op B))).2 z
        refine ⟨x, ?_⟩
        rw [hEq]; change tSh.app (op B.left) (uLan.app (op B) x) = _; rw [hx]; exact hz⟩
    exact (@Sheaf.isLocallyBijective_iff_isIso _ _ (J.over Uj) AddCommGrpCat.{u} _ _ _ _ _ _ _
      (adjC.unit.app H) inferInstance hHSC).mp ⟨hLI, hLS⟩
  let adjF := G.sheafAdjunctionContinuous Ab.{u} (J.over Uj) J
  have : IsIso (adjF.unit.app H) := by
    rw [← Adjunction.unit_leftAdjointUniq_hom_app adjC adjF H]; infer_instance
  have : IsIso (eEq.toAdjunction.unit.app F) := NatIso.isIso_app_of_isIso eEq.unitIso.hom F
  have h1 : IsIso ((eEq.toAdjunction.comp adjF).unit.app F) :=
    show IsIso (eEq.toAdjunction.unit.app F ≫ eEq.inverse.map (adjF.unit.app H)) from inferInstance
  have h2 := NatIso.isIso_app_of_isIso (smallEtaleSliceRestrictIsoPullback Uj).hom
    ((eEq.functor ⋙ G.sheafPullback Ab.{u} (J.over Uj) J).obj F)
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- Over `ū : Spec Ω ⟶ U`, the counit `j_! j^* F ⟶ F` is an isomorphism on stalks at `ū ≫ j`. -/
instance isIso_stalk_smallEtaleExtendByZero_counit {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (ubar : Spec (.of Ω) ⟶ U) :
    IsIso ((Scheme.pointSmallEtale (ubar ≫ j)).sheafFiber.map
      ((smallEtaleExtendByZeroAdjunction j).counit.app F)) := by
  have : IsIso ((smallEtaleExtendByZeroAdjunction j).unit.app ((eB j).obj F) ≫
      (eB j).map ((smallEtaleExtendByZeroAdjunction j).counit.app F)) := by
    rw [(smallEtaleExtendByZeroAdjunction j).right_triangle_components F]; exact IsIso.id _
  have : IsIso ((eB j).map ((smallEtaleExtendByZeroAdjunction j).counit.app F)) :=
    IsIso.of_isIso_comp_left ((smallEtaleExtendByZeroAdjunction j).unit.app _) _
  let e := j.smallEtalePullbackStalkIso ubar Ab.{u}
  have : IsIso (e.hom.app ((eB j ⋙ smallEtaleExtendByZero j).obj F) ≫
      (ptEt (ubar ≫ j)).sheafFiber.map ((smallEtaleExtendByZeroAdjunction j).counit.app F)) := by
    rw [← e.hom.naturality ((smallEtaleExtendByZeroAdjunction j).counit.app F)]
    have : IsIso ((eB j ⋙ (ptEt ubar).sheafFiber).map ((smallEtaleExtendByZeroAdjunction
      j).counit.app F)) := Functor.map_isIso (ptEt ubar).sheafFiber _
    have := NatIso.isIso_app_of_isIso e.hom F; exact IsIso.comp_isIso
  have := NatIso.isIso_app_of_isIso e.hom ((eB j ⋙ smallEtaleExtendByZero j).obj F)
  exact IsIso.of_isIso_comp_left (e.hom.app _) _

/-- Over `ū : Spec Ω ⟶ U`, `(j_! F)_{ū ≫ j} ≅ F_{ū}` for open `j : U ⟶ X`. -/
def smallEtaleExtendByZeroStalkIsoOfMem {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (ubar : Spec (.of Ω) ⟶ U)
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) :
    (Scheme.pointSmallEtale (ubar ≫ j)).sheafFiber.obj ((smallEtaleExtendByZero j).obj F) ≅
      (Scheme.pointSmallEtale ubar).sheafFiber.obj F :=
  (j.smallEtalePullbackStalkObjIso ubar (A := Ab.{u}) ((smallEtaleExtendByZero j).obj F)).symm ≪≫
    ((ptEt ubar).sheafFiber.mapIso (asIso ((smallEtaleExtendByZeroAdjunction j).unit.app F))).symm

private lemma exists_etale_lift_at_point_closed {Z X W₀X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (q₀ : W₀X ⟶ Z) [Etale q₀] (w : W₀X) :
    ∃ (Y : X.Etale) (g_hom : ((sbc i).obj Y).left ⟶ W₀X),
      g_hom ≫ q₀ = ((sbc i).obj Y).hom ∧ w ∈ Set.range g_hom := by
  let cov := X.affineOpenCover; let idx := cov.idx (i (q₀ w))
  let U : X.Opens := (cov.f idx).opensRange; have hU := isAffineOpen_opensRange (cov.f idx)
  obtain ⟨_, ⟨V, hV_aff, rfl⟩, hV_mem, hV⟩ := (Scheme.isBasis_affineOpens
    W₀X).exists_subset_of_mem_open (show i (q₀ w) ∈ U from cov.covers _) (q₀ ⁻¹ᵁ (i ⁻¹ᵁ U)).2
  let V : W₀X.Opens := V; have hV_aff : IsAffineOpen V := hV_aff
  have hV : V ≤ q₀ ⁻¹ᵁ (i ⁻¹ᵁ U) := hV; have hU₀ := hU.preimage i
  let p₀ : Spec Γ(W₀X, V) ⟶ Spec Γ(Z, i ⁻¹ᵁ U) :=
    hV_aff.isoSpec.inv ≫ q₀.resLE (i ⁻¹ᵁ U) V hV ≫ hU₀.isoSpec.hom
  have : Etale p₀ := MorphismProperty.comp_mem @Etale _ _ inferInstance
    (MorphismProperty.comp_mem @Etale _ _ inferInstance inferInstance)
  obtain ⟨A, p, het_p, e_lift, he_snd⟩ :=
    Scheme.exists_etale_Spec_lift_of_surjective (i.app U) (i.app_surjective U hU) p₀
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  let Y : X.Etale := @Scheme.Etale.mk X _ (p ≫ hU.fromSpec)
    (MorphismProperty.comp_mem @Etale p hU.fromSpec het_p inferInstance)
  have hpb_fromSpec : IsPullback (Spec.map (i.app U)) hU₀.fromSpec hU.fromSpec i :=
    IsPullback.of_iso (isPullback_morphismRestrict i U) hU₀.isoSpec hU.isoSpec (Iso.refl Z)
      (Iso.refl X) (Scheme.Opens.toSpecΓ_naturality i U).symm
      ((comp_id _).trans hU₀.isoSpec_hom_fromSpec.symm)
      ((comp_id _).trans hU.isoSpec_hom_fromSpec.symm) ((comp_id _).trans (id_comp _).symm)
  have hpb_tot := (IsPullback.of_hasPullback p (Spec.map (i.app U))).paste_vert hpb_fromSpec
  let eY : ((sbc i).obj Y).left ≅ pullback (p ≫ hU.fromSpec) i :=
    Comma.leftIso (i.smallEtaleBaseChangeCompForgetIso.app Y)
  let iso_V := eY ≪≫ hpb_tot.isoPullback.symm ≪≫ e_lift.symm ≪≫ hV_aff.isoSpec.symm
  refine ⟨Y, iso_V.hom ≫ V.ι, ?_, ?_⟩
  · have h1 : hV_aff.isoSpec.inv ≫ V.ι ≫ q₀ = p₀ ≫ hU₀.fromSpec := by
      dsimp [p₀]; rw [assoc, assoc, hU₀.isoSpec_hom_fromSpec, Scheme.Hom.resLE_comp_ι]
    calc (iso_V.hom ≫ V.ι) ≫ q₀
      _ = eY.hom ≫ hpb_tot.isoPullback.inv ≫ e_lift.inv ≫ (hV_aff.isoSpec.inv ≫ V.ι ≫ q₀) := by
          dsimp only [iso_V]; simp only [Iso.trans_hom, Iso.symm_hom, assoc]
      _ = eY.hom ≫ hpb_tot.isoPullback.inv ≫ (e_lift.inv ≫ p₀) ≫ hU₀.fromSpec := by
          rw [h1, ← assoc e_lift.inv]
      _ = eY.hom ≫ pullback.snd (p ≫ hU.fromSpec) i := by
          rw [show e_lift.inv ≫ p₀ = pullback.snd p (Spec.map (i.app U)) by
            rw [Iso.inv_comp_eq, he_snd], hpb_tot.isoPullback_inv_snd]
      _ = ((sbc i).obj Y).hom :=
          CategoryTheory.Over.w (i.smallEtaleBaseChangeCompForgetIso.hom.app Y)
  · rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Set.range_eq_univ.mpr fun v ↦
      ⟨iso_V.inv v, (Scheme.Hom.comp_apply iso_V.inv iso_V.hom v).symm.trans
        (by rw [iso_V.inv_hom_id]; rfl)⟩, Set.image_univ, V.range_ι]
    exact hV_mem

/-- Outside `Set.range i`, the geometric stalk `(i_* G)_{x̄}` vanishes for a closed immersion. -/
theorem isZero_closedPushforwardStalk_of_notMem {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] (xbar : Spec (.of Ω) ⟶ X) (hx : xbar default ∉ Set.range i) :
    IsZero ((Scheme.pointSmallEtale xbar).sheafFiber.obj
      ((i.smallEtalePushforward AddCommGrpCat.{u}).obj G)) := by
  let Φ := ptEt xbar
  let Uo : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have : Subsingleton ((Φ.sheafFiber (A := Ab.{u})).obj ((eF i).obj G)) :=
    subsingleton_of_forall_eq 0 fun y ↦ by
      obtain ⟨V, v, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective y
      let UV : V.left.Opens := V.hom ⁻¹ᵁ Uo; have : IsOpenImmersion UV.ι := inferInstance
      let V' : X.Etale := etMk (UV.ι ≫ V.hom); let φ : V' ⟶ V := oMk UV.ι rfl trivial
      let pt : Spec (.of Ω) := default; let vl : Spec (.of Ω) ⟶ V.left := v.left
      have hsub : Set.range vl ⊆ Set.range UV.ι := fun _ ⟨z, hz⟩ ↦ by
        rw [← hz, Subsingleton.elim z pt, UV.range_ι]
        have h1 : V.hom (vl pt) = xbar pt := cA (fun ψ : Spec (.of Ω) ⟶ X ↦ ψ pt) (Over.w v)
        change V.hom (vl pt) ∈ Uo; exact h1.symm ▸ hx
      let liftUV := @IsOpenImmersion.lift _ _ _ UV.ι vl UV.instIsOpenImmersionι hsub
      have hliftUV : liftUV ≫ UV.ι = vl :=
        @IsOpenImmersion.lift_fac _ _ _ UV.ι vl UV.instIsOpenImmersionι hsub
      let v' : Φ.fiber.obj V' := Over.homMk liftUV (by
        change liftUV ≫ UV.ι ≫ V.hom = xbar; rw [← assoc, hliftUV]; exact Over.w v)
      have : IsEmpty ((sbc i).obj V').left := ⟨fun z ↦ by
        have h1 : UV.ι (sbcP i V' z) ∈ (UV : Set V.left) := UV.range_ι ▸ ⟨sbcP i V' z, rfl⟩
        exact h1 ⟨((sbc i).obj V').hom z, (cA (fun ψ : _ ⟶ X ↦ ψ z)
          (smallEtaleBaseChangeProj_comp_hom i V')).symm⟩⟩
      have hs0 : ((eF i).obj G).obj.map φ.op s = 0 :=
        @Subsingleton.elim _ (subsingleton_obj_of_isEmpty_smallEtale G _) _ _
      have hw := cH (Φ.toPresheafFiber_w φ v' ((eF i).obj G).obj) s
      rw [show Φ.fiber.map φ v' = v from Over.OverMorphism.ext hliftUV] at hw
      exact hw.symm.trans (by rw [ConcreteCategory.comp_apply, hs0, map_zero]; rfl)
  exact AddCommGrpCat.isZero_of_subsingleton _

private lemma bcCoy_hom_left {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (f : X ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (V : Y.Etale) (w : (ptEt x).fiber.obj ((sbc f).obj V)) :
    ((bcCoy f x).hom.app V w).left = w.left ≫ sbcP f V := rfl

/-- Over `z̄ : Spec Ω ⟶ Z`, the geometric stalk of `i_* G` at `z̄ ≫ i` is canonically isomorphic
to `G_{z̄}` for any closed immersion `i : Z ⟶ X`. -/
def closedPushforwardStalkIsoOfMem {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (zbar : Spec (.of Ω) ⟶ Z)
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    (Scheme.pointSmallEtale (zbar ≫ i)).sheafFiber.obj
        ((i.smallEtalePushforward AddCommGrpCat.{u}).obj G) ≅
      (Scheme.pointSmallEtale zbar).sheafFiber.obj G := by
  let ΦX := ptEt (zbar ≫ i); let ΦZ := ptEt zbar; let eC := bcCoy i zbar
  let pt : Spec (.of Ω) := default
  let hom : (ΦX.sheafFiber (A := Ab.{u})).obj ((eF i).obj G) ⟶ (ΦZ.sheafFiber (A := Ab.{u})).obj G
    := ΦX.presheafFiberDesc (fun V v ↦ ΦZ.toPresheafFiber ((sbc i).obj V) (eC.inv.app V v) G.obj)
      fun {V₁ V₂} φ v ↦ by
        have hnat : ΦZ.fiber.map ((sbc i).map φ) (eC.inv.app V₁ v) =
            eC.inv.app V₂ (ΦX.fiber.map φ v) := by
          have h := cH (eC.inv.naturality φ) v
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h; exact h.symm
        exact (ΦZ.toPresheafFiber_w ((sbc i).map φ) (eC.inv.app V₁ v) G.obj).trans (congrArg (fun w
          ↦ ΦZ.toPresheafFiber ((sbc i).obj V₂) w G.obj) hnat)
  have : IsIso hom := (ConcreteCategory.isIso_iff_bijective hom).mpr
    ⟨(injective_iff_map_eq_zero _).mpr fun y hy ↦ by
      obtain ⟨V, v, s, rfl⟩ := ΦX.toPresheafFiber_jointly_surjective y
      let vZ := eC.inv.app V v; let vl : Spec (.of Ω) ⟶ V.left := v.left
      let s' : G.obj.obj (op ((sbc i).obj V)) := s
      have hy' : ΦZ.toPresheafFiber ((sbc i).obj V) vZ G.obj s' =
          ΦZ.toPresheafFiber ((sbc i).obj V) vZ G.obj 0 := by
        rw [map_zero]; exact (cH (ΦX.toPresheafFiber_presheafFiberDesc _ _ V v) s).symm.trans hy
      obtain ⟨W, g, w, hw, hg0⟩ := (ΦZ.toPresheafFiber_eq_iff' ((sbc i).obj V) vZ s' 0).mp hy'
      rw [map_zero] at hg0; let wl : Spec (.of Ω) ⟶ W.left := w.left
      let iV : ((sbc i).obj V).left ⟶ V.left := sbcP i V
      have hiV_pb : IsPullback iV ((sbc i).obj V).hom V.hom i := (pb_sbc i V).flip
      have : IsClosedImmersion iV := MorphismProperty.of_isPullback hiV_pb.flip inferInstance
      have hv_eq : wl ≫ g.left ≫ iV = vl := by
        have h3 : eC.hom.app V vZ = v := by
          have h := cH (eC.inv_hom_id_app V) v; rw [ConcreteCategory.comp_apply] at h; exact h
        exact (assoc ..).symm.trans <| (cA (· ≫ iV) (cA Over.Hom.left hw)).trans <|
          (bcCoy_hom_left i zbar V vZ).symm.trans (cA Over.Hom.left h3)
      obtain ⟨Y_V, gY, hgY_w, hgY_mem⟩ := exists_etale_lift_at_point_closed iV g.left (wl pt)
      let V' : X.Etale := etMk (Y_V.hom ≫ V.hom); let ψ : V' ⟶ V := oMk Y_V.hom rfl trivial
      let hePb : ((sbc i).obj V').left ≅ ((sbc iV).obj Y_V).left := (pb_sbc i V').isoIsPullback _ _
        ((pb_sbc iV Y_V).paste_horiz (pb_sbc i V))
      let fW : (sbc i).obj V' ⟶ W := oMk (hePb.hom ≫ gY)
        ((cA ((hePb.hom ≫ gY) ≫ ·) (MorphismProperty.Over.w g).symm).trans <|
          (assoc hePb.hom gY (g.left ≫ ((sbc i).obj V).hom)).trans <|
          (cA (hePb.hom ≫ ·) ((assoc gY g.left ((sbc i).obj V).hom).symm.trans
            (cA (· ≫ ((sbc i).obj V).hom) hgY_w))).trans
          (IsPullback.isoIsPullback_hom_fst _ _ _ _)) trivial
      have hfW_comp : fW ≫ g = (sbc i).map ψ := smallEtaleBaseChange_hom_ext i <|
        ((assoc hePb.hom (gY ≫ g.left) iV).trans <|
          (cA (hePb.hom ≫ ·) ((cA (· ≫ iV) hgY_w).trans
            (smallEtaleBaseChangeProj_comp_hom iV Y_V).symm)).trans <|
          (assoc hePb.hom (sbcP iV Y_V) Y_V.hom).symm.trans <|
          (cA (· ≫ Y_V.hom) (IsPullback.isoIsPullback_hom_snd _ _ _ _)).trans
          (smallEtaleBaseChange_map_proj i ψ).symm)
      obtain ⟨w0, hw0⟩ : wl pt ∈ Set.range (hePb.hom ≫ gY) := by
        obtain ⟨y0, hy0⟩ := hgY_mem; let gY' : ((sbc iV).obj Y_V).left ⟶ W.left := gY
        exact ⟨hePb.inv y0, (Scheme.Hom.comp_apply hePb.hom gY' (hePb.inv y0)).trans <|
          (cA gY' ((Scheme.Hom.comp_apply hePb.inv hePb.hom y0).symm.trans (cA (fun φ : ((sbc
            iV).obj Y_V).left ⟶ ((sbc iV).obj Y_V).left ↦ φ y0) hePb.inv_hom_id))).trans hy0⟩
      have : Etale (hePb.hom ≫ gY) :=
        have : Etale ((hePb.hom ≫ gY) ≫ W.hom) := by
          rw [show (hePb.hom ≫ gY) ≫ W.hom = ((sbc i).obj V').hom from MorphismProperty.Over.w fW]
          exact ((sbc i).obj V').prop
        Etale.of_comp _ W.hom
      obtain ⟨l, hl_fac, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (hePb.hom ≫ gY) wl w0 hw0
      have hl_w : l ≫ ((sbc i).obj V').hom = zbar :=
        (cA (l ≫ ·) (MorphismProperty.Over.w fW).symm).trans <|
          (assoc l (hePb.hom ≫ gY) W.hom).symm.trans <| (cA (· ≫ W.hom) hl_fac).trans (Over.w w)
      let v' : ΦX.fiber.obj V' := Over.homMk (l ≫ sbcP i V')
        ((assoc l (sbcP i V') V'.hom).trans <|
          (cA (l ≫ ·) (smallEtaleBaseChangeProj_comp_hom i V')).trans <|
          (assoc l ((sbc i).obj V').hom i).symm.trans (cA (· ≫ i) hl_w))
      have hv'_map : ΦX.fiber.map ψ v' = v := Over.OverMorphism.ext <| by
        change (l ≫ sbcP i V') ≫ ψ.left = vl
        rw [assoc, ← smallEtaleBaseChange_map_proj i ψ, ← hfW_comp, ← assoc]
        change (l ≫ (hePb.hom ≫ gY) ≫ g.left) ≫ iV = vl; rw [← assoc, hl_fac, assoc]; exact hv_eq
      have hs0 : ((eF i).obj G).obj.map ψ.op s = 0 := by
        change G.obj.map ((sbc i).map ψ).op s' = 0
        rw [← hfW_comp, op_comp, G.obj.map_comp, ConcreteCategory.comp_apply, hg0, map_zero]
      have htw := cH (ΦX.toPresheafFiber_w ψ v' ((eF i).obj G).obj) s; rw [hv'_map] at htw
      exact htw.symm.trans (by rw [ConcreteCategory.comp_apply, hs0, map_zero]; rfl),
    fun y ↦ by
      obtain ⟨W, w, s, rfl⟩ := ΦZ.toPresheafFiber_jointly_surjective y
      let wl : Spec (.of Ω) ⟶ W.left := w.left
      obtain ⟨Y_X, gY, hgY_w, y0, hy0⟩ := exists_etale_lift_at_point_closed i W.hom (wl pt)
      have : Etale gY :=
        have : Etale (gY ≫ W.hom) := by rw [hgY_w]; exact ((sbc i).obj Y_X).prop
        Etale.of_comp gY W.hom
      obtain ⟨l, hl_fac, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed gY wl y0 hy0
      have hl_w : l ≫ ((sbc i).obj Y_X).hom = zbar :=
        (cA (l ≫ ·) hgY_w.symm).trans <| (assoc l gY W.hom).symm.trans <|
          (cA (· ≫ W.hom) hl_fac).trans (Over.w w)
      let gM : (sbc i).obj Y_X ⟶ W := oMk gY hgY_w trivial
      let vX : ΦX.fiber.obj Y_X := Over.homMk (l ≫ sbcP i Y_X)
        ((assoc l (sbcP i Y_X) Y_X.hom).trans <|
          (cA (l ≫ ·) (smallEtaleBaseChangeProj_comp_hom i Y_X)).trans <|
            (assoc l ((sbc i).obj Y_X).hom i).symm.trans (cA (· ≫ i) hl_w))
      refine ⟨ΦX.toPresheafFiber Y_X vX ((eF i).obj G).obj (G.obj.map gM.op s), ?_⟩
      have hvZ : eC.inv.app Y_X vX = Over.homMk l hl_w := by
        apply ((isIso_iff_bijective (eC.hom.app Y_X)).mp (NatIso.isIso_app_of_isIso _ _)).1
        have h := cH (eC.inv_hom_id_app Y_X) vX; rw [ConcreteCategory.comp_apply] at h
        rw [h, ConcreteCategory.id_apply]
        exact Over.OverMorphism.ext (bcCoy_hom_left i zbar Y_X (Over.homMk l hl_w)).symm
      change (ΦX.toPresheafFiber Y_X vX ((eF i).obj G).obj ≫ hom) (G.obj.map gM.op s) = _
      refine (cH (ΦX.toPresheafFiber_presheafFiberDesc _ _ Y_X vX) _).trans ?_
      rw [hvZ]; exact (cH (ΦZ.toPresheafFiber_w gM (Over.homMk l hl_w) G.obj) s).trans (cA (fun u ↦
        (ΦZ.toPresheafFiber W u G.obj).hom s) (Over.OverMorphism.ext hl_fac))⟩
  exact asIso hom

/-- For a closed immersion `i : Z ⟶ X`, the counit `i^* i_* G ⟶ G` is an isomorphism. -/
instance isIso_closedPushforward_counit {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    IsIso ((i.smallEtaleAdjunction AddCommGrpCat.{u}).counit.app G) := by
  refine isIso_of_stalks_isIso _ fun Ω _ _ zbar ↦ ?_
  let ΦZ := ptEt zbar; let ΦX := ptEt (zbar ≫ i); let eC := bcCoy i zbar
  let skyIso (M : Ab.{u}) : (eF i).obj (ΦZ.skyscraperSheaf M) ≅ ΦX.skyscraperSheaf M :=
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology Ab.{u}).preimageIso
      (Functor.isoWhiskerRight (NatIso.op eC.symm) (Limits.piConst.obj M))
  let A := (ΦZ.sheafFiber (A := Ab.{u})).obj ((eB i).obj ((eF i).obj G))
  let B := (ΦZ.sheafFiber (A := Ab.{u})).obj G
  let α : A ⟶ B := (ΦZ.sheafFiber (A := Ab.{u})).map ((eA i).counit.app G)
  let eqv (M : Ab.{u}) : (B ⟶ M) ≃ (A ⟶ M) :=
    ((Iso.homCongr (closedPushforwardStalkIsoOfMem i zbar G) (Iso.refl M)).symm.trans
      ((ΦX.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv _ M)).trans
      ((Iso.homCongr (Iso.refl _) (skyIso M).symm).trans (((eA i).homEquiv _ _).symm.trans
          (((ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv _ M).symm)))
  have hEqv (M : Ab.{u}) (f : B ⟶ M) : eqv M f = α ≫ f := by
    apply ((ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv _ M).injective
    apply ((eA i).homEquiv _ _).injective; apply (Iso.homCongr (Iso.refl _) (skyIso M)).injective
    have hL : (Iso.homCongr (Iso.refl _) (skyIso M)) (((eA i).homEquiv _ _)
        (((ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv _ M) (eqv M f))) =
        ΦX.skyscraperSheafAdjunction.homEquiv _ M
          ((closedPushforwardStalkIsoOfMem i zbar G).hom ≫ f) := by simp [eqv]
    refine hL.trans ?_; apply Sheaf.hom_ext; refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    refine Pi.hom_ext (f := fun _ : ΦX.fiber.obj V ↦ M) _ _ fun v ↦ ?_
    let F' := (closedPushforwardStalkIsoOfMem i zbar G)
    let fX : ΦX.presheafFiber.obj ((eF i).obj G).obj ⟶ M := F'.hom ≫ f
    let fZ : ΦZ.sheafFiber.obj G ⟶ M := f
    have hL3 : ((ΦX.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv ((eF i).obj G) M fX).hom.app
        (op V) ≫ Pi.π (fun _ : ΦX.fiber.obj V ↦ M) v =
        ΦX.toPresheafFiber V v ((eF i).obj G).obj ≫ fX :=
      (cA (fun η : ((eF i).obj G).obj ⟶ _ ↦ η.app (op V) ≫ Pi.π (fun _ : ΦX.fiber.obj V ↦ M) v)
        (ΦX.skyscraperSheafAdjunction_homEquiv_apply_hom fX)).trans
        (ΦX.skyscraperPresheafHomEquiv_app_π fX V v)
    have hR3 : ((ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv G M fZ).hom.app
        (op ((sbc i).obj V)) ≫ Pi.π (fun _ : ΦZ.fiber.obj ((sbc i).obj V) ↦ M) (eC.inv.app V v) =
        ΦZ.toPresheafFiber ((sbc i).obj V) (eC.inv.app V v) G.obj ≫ fZ :=
      (cA (fun η : G.obj ⟶ _ ↦ η.app (op ((sbc i).obj V)) ≫ Pi.π (fun _ : ΦZ.fiber.obj _ ↦ M)
        (eC.inv.app V v)) (ΦZ.skyscraperSheafAdjunction_homEquiv_apply_hom fZ)).trans
        (ΦZ.skyscraperPresheafHomEquiv_app_π fZ ((sbc i).obj V) (eC.inv.app V v))
    have hcou : (eA i).homEquiv ((eF i).obj G) G ((eA i).counit.app G) = 𝟙 ((eF i).obj G) := by
      rw [Adjunction.homEquiv_unit, (eA i).right_triangle_components]
    refine hL3.trans ?_
    rw [(ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv_naturality_left,
      (eA i).homEquiv_naturality_right]
    change _ = (((Iso.refl ((eF i).obj G)).homCongr (skyIso M)) ((eA i).homEquiv ((eF i).obj G) G
      ((eA i).counit.app G) ≫ (eF i).map ((ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv G M
        f))).hom.app (op V) ≫ Pi.π (fun _ : ΦX.fiber.obj V ↦ M) v
    rw [hcou, id_comp]
    have hpi : ((Limits.piConst.obj M).map (eC.inv.app V).op) ≫ Pi.π (fun _ : ΦX.fiber.obj V ↦ M) v
        = Pi.π (fun _ : ΦZ.fiber.obj ((sbc i).obj V) ↦ M) (eC.inv.app V v) := by
      rw [Limits.piConst_obj_map, Pi.map'_comp_π, comp_id]; rfl
    have hrhs : ((ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv G M fZ).hom.app
        (op ((sbc i).obj V)) ≫ (((Limits.piConst.obj M).map (eC.inv.app V).op) ≫
        Pi.π (fun _ : ΦX.fiber.obj V ↦ M) v) =
        ΦZ.toPresheafFiber ((sbc i).obj V) (eC.inv.app V v) G.obj ≫ fZ :=
      (cA ((((ΦZ.skyscraperSheafAdjunction (A := Ab.{u})).homEquiv G M fZ).hom.app
        (op ((sbc i).obj V))) ≫ ·) hpi).trans hR3
    exact (ΦX.toPresheafFiber_presheafFiberDesc_assoc _ _ V v f).trans hrhs.symm
  let r : B ⟶ A := (eqv A).symm (𝟙 A)
  have hαr : α ≫ r = 𝟙 A := (hEqv A r).symm.trans ((eqv A).apply_symm_apply (𝟙 A))
  exact ⟨r, hαr, (eqv B).injective <| (hEqv B (r ≫ α)).trans <| (assoc α r α).symm.trans <|
    (cA (· ≫ α) hαr).trans <| (id_comp α).trans <| (comp_id α).symm.trans (hEqv B (𝟙 B)).symm⟩

/-- Over `z̄ : Spec Ω ⟶ Z`, the unit `F ⟶ i_* i^* F` is an isomorphism on stalks at `z̄ ≫ i`. -/
instance isIso_stalk_closedPushforward_unit {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (zbar : Spec (.of Ω) ⟶ Z) :
    IsIso ((Scheme.pointSmallEtale (zbar ≫ i)).sheafFiber.map
      ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F)) := by
  have : IsIso ((eB i).map ((eA i).unit.app F) ≫ (eA i).counit.app ((eB i).obj F)) := by
    rw [(eA i).left_triangle_components F]; exact IsIso.id _
  have : IsIso ((eB i).map ((eA i).unit.app F)) := IsIso.of_isIso_comp_right _ ((eA i).counit.app _)
  let e := i.smallEtalePullbackStalkIso zbar Ab.{u}
  have : IsIso (e.hom.app F ≫ (ptEt (zbar ≫ i)).sheafFiber.map ((eA i).unit.app F)) := by
    change IsIso (e.hom.app ((𝟭 _).obj F) ≫ _); rw [← e.hom.naturality ((eA i).unit.app F)]
    have : IsIso ((eB i ⋙ (ptEt zbar).sheafFiber).map ((eA i).unit.app F)) :=
      Functor.map_isIso (ptEt zbar).sheafFiber _
    have := NatIso.isIso_app_of_isIso e.hom ((eF i).obj ((eB i).obj F)); exact IsIso.comp_isIso
  have := NatIso.isIso_app_of_isIso e.hom F; exact IsIso.of_isIso_comp_left (e.hom.app F) _

private lemma exists_lift_closedImmersion_of_field {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {Ω : Type u} [Field Ω] (xbar : Spec (.of Ω) ⟶ X)
    (hx : xbar default ∈ Set.range i) : ∃ zbar : Spec (.of Ω) ⟶ Z, zbar ≫ i = xbar := by
  obtain ⟨z, hz⟩ := hx
  have hker : i.ker ≤ xbar.ker := Scheme.IdealSheafData.le_def.mpr fun U s hs ↦ by
    by_cases hmem : xbar default ∈ U.1
    · have hi0 : i.stalkMap z (X.presheaf.germ U.1 (i z) (hz ▸ hmem) s) = 0 := by
        rw [Scheme.Hom.germ_stalkMap_apply, show i.app U.1 s = 0 by simpa [Scheme.Hom.ker_apply]
          using hs, map_zero]
      have hmem' : X.presheaf.germ U.1 (xbar default) hmem s ∈ IsLocalRing.maximalIdeal _ := by
        have hm : X.presheaf.germ U.1 (i z) (hz ▸ hmem) s ∈ IsLocalRing.maximalIdeal _ := by
          by_contra hu; exact not_isUnit_zero (hi0 ▸
            (IsLocalRing.notMem_maximalIdeal.mp hu).map (i.stalkMap z).hom)
        exact (fun (y : X) (hy : y ∈ U.1) (heq : y = xbar default)
          (h : X.presheaf.germ U.1 y hy s ∈ IsLocalRing.maximalIdeal _) ↦ by subst heq; exact h)
          (i z) (hz ▸ hmem) hz hm
      have hU_top : xbar ⁻¹ᵁ U.1 = ⊤ := eq_top_iff.mpr fun a _ ↦ Subsingleton.elim a default ▸ hmem
      have hF : IsField Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := MulEquiv.isField (Field.toIsField Ω)
        (((Spec (.of Ω)).presheaf.mapIso (eqToIso hU_top.symm).op ≪≫
          Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv.toMulEquiv)
      rw [Scheme.Hom.ker_apply]; by_contra hne
      have hu_st : IsUnit (xbar.stalkMap default (X.presheaf.germ U.1 (xbar default) hmem s)) := by
        rw [Scheme.Hom.germ_stalkMap_apply]
        exact (isUnit_iff_exists_inv.mpr (hF.mul_inv_cancel hne)).map
          ((Spec (.of Ω)).presheaf.germ (xbar ⁻¹ᵁ U.1) default hmem).hom
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem'
        (isUnit_of_map_unit (xbar.stalkMap default).hom _ hu_st)
    · have hU_bot : xbar ⁻¹ᵁ U.1 = ⊥ :=
        eq_bot_iff.mpr fun a ha ↦ hmem (Subsingleton.elim a default ▸ ha)
      have hsub : Subsingleton Γ(Spec (.of Ω), xbar ⁻¹ᵁ U.1) := by rw [hU_bot]; infer_instance
      rw [Scheme.Hom.ker_apply]; exact hsub.elim _ _
  exact ⟨IsClosedImmersion.lift i xbar hker, IsClosedImmersion.lift_fac i xbar hker⟩

/-- **Open-closed localization complex** `j_! j^* F ⟶ F ⟶ i_* i^* F` for complementary `j, i`. -/
@[expose] def openClosedLocalizationShortComplex {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk ((smallEtaleExtendByZeroAdjunction j).counit.app F)
    ((i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F) <| by
    have hzero : IsZero ((eB j).obj ((eF i).obj ((eB i).obj F))) := isZero_of_stalks_isZero _
      fun Ω _ _ ubar ↦ IsZero.of_iso (isZero_closedPushforwardStalk_of_notMem i _ (ubar ≫ j)
        (by have h : (ubar ≫ j) default ∈ Set.range j := ⟨ubar default, rfl⟩; rwa [hcompl] at h))
        (j.smallEtalePullbackStalkObjIso ubar (A := Ab.{u}) _)
    exact ((smallEtaleExtendByZeroAdjunction j).homEquiv _ _).injective (hzero.eq_of_tgt _ _)

/-- The first map of `openClosedLocalizationShortComplex` is the `j_! ⊣ j^*` counit. -/
@[simp] theorem openClosedLocalizationShortComplex_f {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (openClosedLocalizationShortComplex j i hcompl F).f =
      (smallEtaleExtendByZeroAdjunction j).counit.app F := rfl

/-- The second map of `openClosedLocalizationShortComplex` is the `i^* ⊣ i_*` unit. -/
@[simp] theorem openClosedLocalizationShortComplex_g {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (openClosedLocalizationShortComplex j i hcompl F).g =
      (i.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F := rfl

/-- **Open-closed localization short exact sequence** (SGA 4 IV §14 / Milne II §3.13):
`0 → j_! j^* F → F → i_* i^* F → 0` is short exact in `Sh(X_ét, Ab)`. -/
theorem shortExact_openClosedLocalizationShortComplex {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (openClosedLocalizationShortComplex j i hcompl F).ShortExact := by
  refine shortExact_of_stalks_shortExact _ fun Ω _ _ xbar ↦ ?_
  let S := openClosedLocalizationShortComplex j i hcompl F
  let Φ := (ptEt xbar).sheafFiber (A := Ab.{u})
  by_cases hmem : xbar default ∈ Set.range j
  · have hsub : Set.range xbar ⊆ Set.range j := fun _ ⟨z, hz⟩ ↦
      hz ▸ Subsingleton.elim z default ▸ hmem
    have hzero : IsZero (Φ.obj S.X₃) :=
      isZero_closedPushforwardStalk_of_notMem i _ xbar (by rwa [hcompl] at hmem)
    have : IsIso (Φ.map S.f) := by
      change IsIso ((ptEt xbar).sheafFiber.map ((smallEtaleExtendByZeroAdjunction j).counit.app F))
      rw [← IsOpenImmersion.lift_fac j xbar hsub]; infer_instance
    exact ShortComplex.ShortExact.mk' (((S.map Φ).exact_iff_epi (hzero.eq_of_tgt _ _)).mpr
      (inferInstanceAs (Epi (Φ.map S.f)))) (inferInstanceAs (Mono (Φ.map S.f))) (hzero.epi _)
  · obtain ⟨zbar, hzbar⟩ := exists_lift_closedImmersion_of_field i xbar
      (by by_contra hni; exact hmem (hcompl.symm ▸ hni))
    have hzero : IsZero (Φ.obj S.X₁) := isZero_stalk_smallEtaleExtendByZero_of_notMem j _ xbar hmem
    have : IsIso (Φ.map S.g) := by
      change IsIso ((ptEt xbar).sheafFiber.map ((eA i).unit.app F)); rw [← hzbar]; infer_instance
    exact ShortComplex.ShortExact.mk' (((S.map Φ).exact_iff_mono (hzero.eq_of_src _ _)).mpr
      (inferInstanceAs (Mono (Φ.map S.g)))) (hzero.mono _) (inferInstanceAs (Epi (Φ.map S.g)))

/-- **Closed-support cohomology isomorphism**: if `j^* F = 0` for complementary open `j : U ↪ X`
and closed `i : Z ↪ X`, then `H^n(X_ét, F) ≃+ H^n(Z_ét, i^* F)` for every `n : ℕ`. -/
def smallEtaleHIsoClosedSubschemeOfIsZeroPullback {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (hF : IsZero ((j.smallEtalePullback AddCommGrpCat.{u}).obj F)) (n : ℕ) :
    F.H n ≃+ ((i.smallEtalePullback AddCommGrpCat.{u}).obj F).H n := by
  let S := openClosedLocalizationShortComplex j i hcompl F
  have hSE := shortExact_openClosedLocalizationShortComplex j i hcompl F
  have h0 : IsZero S.X₁ := (smallEtaleExtendByZero j).map_isZero hF
  have : Mono S.g := (S.exact_iff_mono (h0.eq_of_src _ _)).mp hSE.exact
  have := hSE.epi_g; have : IsIso S.g := isIso_of_mono_of_epi _
  exact (((Sheaf.functorH X.smallEtaleTopology n).mapIso (asIso S.g)).addCommGroupIsoToAddEquiv
    ).trans (finitePushforwardCohomologyAddEquiv i ((eB i).obj F) n)

/-- **Noetherian constructible dévissage**: localization preserves `l`-torsion and reduces
vanishing of `H^n(X_ét, F)` to `H^n(X_ét, j_! j^* F)` and `H^n(Z_ét, i^* F)`. -/
theorem noetherian_constructible_devissage {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
    [IsOpenImmersion j] [IsClosedImmersion i] (hcompl : Set.range j = (Set.range i)ᶜ) {l : ℕ}
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (hF : IsNTorsionSheaf l F) (n : ℕ) :
    IsNTorsionSheaf l ((smallEtaleExtendByZero j).obj ((j.smallEtalePullback AddCommGrpCat.{u}).obj
      F)) ∧ IsNTorsionSheaf l ((i.smallEtalePullback AddCommGrpCat.{u}).obj F) ∧
    (Subsingleton (((smallEtaleExtendByZero j).obj ((j.smallEtalePullback AddCommGrpCat.{u}).obj
        F)).H n) → Subsingleton (((i.smallEtalePullback AddCommGrpCat.{u}).obj F).H n) →
      Subsingleton (F.H n)) := by
  refine ⟨isNTorsionSheaf_extendByZero j (isNTorsionSheaf_pullback j hF),
    isNTorsionSheaf_pullback i hF, fun hU hZ ↦ ?_⟩
  have hSE := shortExact_openClosedLocalizationShortComplex j i hcompl F
  have : Subsingleton ((openClosedLocalizationShortComplex j i hcompl F).X₃.H n) :=
    (finitePushforwardCohomologyAddEquiv i ((eB i).obj F) n).injective.subsingleton
  have : Subsingleton ((openClosedLocalizationShortComplex j i hcompl F).X₁.H n) := hU
  exact subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨y, hy⟩ := (Sheaf.H.exact_map_map hSE n x).mp (Subsingleton.elim _ _)
    rw [← hy, Subsingleton.elim y 0, map_zero]; rfl
end OpenClosedLocalization
end PaperLib.AlgebraicGeometry.Cohomology.Etale
