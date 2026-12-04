/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ArtinPencilProjection

import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import PaperLib.AlgebraicGeometry.Cohomology.BaseChangeSemicontinuity
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange

/-!
# Section-Free Grauert Openness and Shifted Pencil Fibers for Artin Neighborhoods

This module supplies two geometric engines for Artin's elementary fibration theorem (SGA 4,
Exposé XI, Proposition 3.3) in arbitrary characteristic:

1. **Section-free Grauert geometrically-integral locus**
   (`exists_finite_to_projectiveLine_prod_of_pencil`,
   `exists_geometricallyIntegral_open_of_finite_to_prod`): upper semicontinuity of `h⁰` gives an
   open locus `B_conn ⊆ B` on which `p : 𝒞 ⟶ B` is geometrically integral, containing
   `genericPoint B` when `𝒞` is integral with a section and every `K`-rational point with an
   integral fiber having a `K`-rational point.
2. **Shifted fiber curve extraction** (`shiftedQuadricTuple`, `ShiftedFiberCurve`,
   `exists_shiftedFiberCurve`): identifies every `K`-rational fiber `C_b` over `B_good` with the
   smooth projective curve cut out by `Qᵢ - bᵢ Q_last`, with finite smooth boundary `Z_b`.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace MvPolynomial HomogeneousLocalization
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### 1. Section-Free Grauert Geometrically-Integral Locus -/

section GrauertGeometricallyIntegral

private lemma connectedSpace_of_ringEquiv_field {L : Type u} [Field L] {Z : Scheme.{u}}
    [Nonempty Z] (e : L ≃+* Γ(Z, ⊤)) : ConnectedSpace Z := by
  refine { toPreconnectedSpace := ⟨fun U V hU hV hUV hUne hVne ↦ ?_⟩, toNonempty := inferInstance }
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  rw [Set.univ_inter] at hUne hVne hdisj
  let U' : Z.Opens := ⟨U, hU⟩; let V' : Z.Opens := ⟨V, hV⟩
  let cov : Bool → Z.Opens := fun b ↦ if b then U' else V'
  let sf : ∀ b : Bool, Γ(Z, cov b) := fun b ↦ match b with | true => 1 | false => 0
  have hUV_bot : U' ⊓ V' = ⊥ := by
    ext z; exact ⟨fun hz ↦ by change z ∈ U ∩ V at hz; rwa [hdisj] at hz, False.elim⟩
  have hcompat : TopCat.Presheaf.IsCompatible Z.sheaf.1 cov sf := fun i j ↦ by
    cases i <;> cases j
    · rfl
    · have : Subsingleton (Z.sheaf.obj.obj (op (cov false ⊓ cov true))) := by
        change Subsingleton Γ(Z, V' ⊓ U'); rw [inf_comm, hUV_bot]; infer_instance
      exact Subsingleton.elim _ _
    · have : Subsingleton (Z.sheaf.obj.obj (op (cov true ⊓ cov false))) := by
        change Subsingleton Γ(Z, U' ⊓ V'); rw [hUV_bot]; infer_instance
      exact Subsingleton.elim _ _
    · rfl
  obtain ⟨s, hs_spec, hs_uniq⟩ := Z.sheaf.existsUnique_gluing' cov ⊤ (fun _ ↦ homOfLE le_top)
    (fun z _ ↦ (hUV (Set.mem_univ z)).elim (fun h ↦ Opens.mem_iSup.mpr ⟨true, h⟩)
      (fun h ↦ Opens.mem_iSup.mpr ⟨false, h⟩)) sf hcompat
  have hs_true : (Z.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op).hom s = 1 := hs_spec true
  have hs_false : (Z.presheaf.map (homOfLE le_top : V' ⟶ ⊤).op).hom s = 0 := hs_spec false
  have hs_idem : s * s = s := hs_uniq (s * s) fun b ↦ by
    cases b
    · change (Z.presheaf.map (homOfLE le_top : V' ⟶ ⊤).op).hom (s * s) = 0; simp [hs_false]
    · change (Z.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op).hom (s * s) = 1; simp [hs_true]
  rcases mul_eq_zero.mp (show e.symm s * (e.symm s - 1) = 0 by
      rw [mul_sub, mul_one, ← map_mul, hs_idem, sub_self]) with h0 | h1
  · obtain ⟨u, hu⟩ := hUne
    have hg := congrArg (fun a ↦ (Z.presheaf.germ U' u hu).hom a) (show (1 : Γ(Z, U')) = 0 by
      rw [← hs_true, e.symm.injective (h0.trans (map_zero e.symm).symm), map_zero])
    rw [map_one, map_zero] at hg; exact one_ne_zero hg
  · obtain ⟨v, hv⟩ := hVne
    have hg := congrArg (fun a ↦ (Z.presheaf.germ V' v hv).hom a) (show (0 : Γ(Z, V')) = 1 by
      rw [← hs_false, e.symm.injective ((sub_eq_zero.mp h1).trans (map_one e.symm).symm), map_one])
    rw [map_zero, map_one] at hg; exact zero_ne_one hg

private lemma geometricallyConnected_of_appTop_bijective {k : Type u} [Field k] {Y : Scheme.{u}}
    [Nonempty Y] (f : Y ⟶ Spec (.of k)) [IsProper f] (hbij : Function.Bijective f.appTop) :
    GeometricallyConnected f := by
  constructor; intro L _ y Z fst snd H
  have : Nonempty Z := by
    obtain ⟨y0⟩ := ‹Nonempty Y›
    obtain ⟨z0, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := y) y0
      (IsLocalRing.closedPoint L) (Subsingleton.elim _ _)
    exact ⟨H.isoPullback.inv z0⟩
  have hflat_y : Flat y := by
    have hy_eq : y = Spec.map (Scheme.Spec.preimage y).unop := (Scheme.Spec.map_preimage y).symm
    rw [hy_eq, Flat.SpecMap_iff]
    let _ : Algebra k L := (Scheme.Spec.preimage y).unop.hom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have : CompactSpace Y := compactSpace_of_universallyClosed f
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated f
  have hpush : IsPushout f.appTop y.appTop fst.appTop snd.appTop := by
    have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
      (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤)
      (by simp) (by simp) (by simp) (isAffineOpen_top _) (isAffineOpen_top _)
      isCompact_univ isQuasiSeparated_univ
    have happ {A B : Scheme.{u}} (i : A ⟶ B) : i.appLE ⊤ ⊤ (by simp) = i.appTop := i.appLE_eq_app
    simpa only [happ] using (isIso_pushoutSection_iff _ _ _ _).mp h
  have : IsIso f.appTop := (ConcreteCategory.isIso_iff_bijective f.appTop).mpr hbij
  have : IsIso snd.appTop := hpush.isIso_inr_of_isIso
  exact connectedSpace_of_ringEquiv_field
    ((Scheme.ΓSpecIso (.of L)).symm.commRingCatIsoToRingEquiv.trans
      (asIso snd.appTop).commRingCatIsoToRingEquiv)

private noncomputable def pullbackTrivialIso {Y X : Scheme.{u}} (f : Y ⟶ X) :
    (Scheme.Modules.pullback f).obj (InvertibleSheaf.trivial X).obj ≅
      (InvertibleSheaf.trivial Y).obj :=
  (Scheme.Modules.pullback f).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
    Scheme.Modules.pullbackObjUnitIso f ≪≫ (InvertibleSheaf.trivialObjIsoUnit Y).symm

private noncomputable def cohomologyZeroTrivialEquivTop (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] :
    let _ : Algebra k Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
    Cohomology (InvertibleSheaf.trivial Y).obj 0 ≃ₗ[k] Γ(Y, ⊤) :=
  (trivialCohomologyBaseLinearEquiv k Y 0).trans
    ((cohomologyZeroBaseLinearEquiv k Y (SheafOfModules.unit Y.ringCatSheaf)).trans
      (structureSheafSectionsBaseLinearEquiv k Y))

private lemma appTop_bijective_of_finrank_cohomology_zero_lt_two {k : Type u} [Field k]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [Nonempty Y]
    (hfin : Module.Finite k (Cohomology (InvertibleSheaf.trivial Y).obj 0))
    (hlt : Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 0) < 2) :
    Function.Bijective (Y ↘ Spec (.of k)).appTop := by
  let _ : Algebra k Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let e0 := cohomologyZeroTrivialEquivTop k Y
  have hfinTop : Module.Finite k Γ(Y, ⊤) := Module.Finite.equiv e0
  have hdim_lt : Module.finrank k Γ(Y, ⊤) < 2 := by rw [← e0.finrank_eq]; exact hlt
  have _ : Nontrivial Γ(Y, ⊤) := ⟨⟨0, 1, fun h01 ↦ by
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hg := congrArg (fun a ↦ (Y.presheaf.germ ⊤ y trivial).hom a) h01
    rw [map_zero, map_one] at hg; exact zero_ne_one hg⟩⟩
  have halg_inj := (algebraMap k Γ(Y, ⊤)).injective
  have hle : 1 ≤ Module.finrank k Γ(Y, ⊤) := by
    simpa only [Module.finrank_self] using
      LinearMap.finrank_le_finrank_of_injective (f := Algebra.linearMap k Γ(Y, ⊤)) halg_inj
  have halg_bij : Function.Bijective (Algebra.linearMap k Γ(Y, ⊤)) :=
    ⟨halg_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self]; omega)).mp halg_inj⟩
  have halg_eq (c : k) :
      algebraMap k Γ(Y, ⊤) c = (Y ↘ Spec (.of k)).appTop ((Scheme.ΓSpecIso (.of k)).inv c) := by
    change ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom c = _
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    exact Scheme.Modules.baseRingToGlobalSections_apply k Y c
  have hinv_bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨ca, rfl⟩ := hinv_bij.2 a; obtain ⟨cb, rfl⟩ := hinv_bij.2 b
    exact congrArg (Scheme.ΓSpecIso (.of k)).inv (halg_inj (by rw [halg_eq, halg_eq]; exact hab))
  · obtain ⟨c, hc⟩ := halg_bij.2 y
    exact ⟨(Scheme.ΓSpecIso (.of k)).inv c, by rw [← halg_eq]; exact hc⟩

private lemma finrank_cohomology_zero_eq_one_of_appTop_bijective {k : Type u} [Field k]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    (hbij : Function.Bijective (Y ↘ Spec (.of k)).appTop) :
    Module.finrank k (Cohomology (InvertibleSheaf.trivial Y).obj 0) = 1 := by
  let eTop := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.trans
    (RingEquiv.ofBijective (Y ↘ Spec (.of k)).appTop.hom hbij)
  let _ : Algebra k Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let eLin : k ≃ₗ[k] Γ(Y, ⊤) :=
    { toFun := eTop, invFun := eTop.symm, left_inv := eTop.left_inv,
      right_inv := eTop.right_inv, map_add' := eTop.map_add, map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, eTop, RingEquiv.trans_apply,
          RingEquiv.ofBijective_apply]
        change (Y ↘ Spec (.of k)).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c) * _ =
          ((Y.baseRingToStructurePresheaf k).app (op ⊤)).hom c * _
        rw [Scheme.baseRingToStructurePresheaf_app_top]
        exact congrArg (· * _) (Scheme.Modules.baseRingToGlobalSections_apply k Y c).symm }
  exact ((cohomologyZeroTrivialEquivTop k Y).trans eLin.symm).finrank_eq.trans
    (Module.finrank_self k)

private lemma grauert_and_moduleFinite_of_finite_to_prod {K : Type u} [Field K] {𝒞 B : Scheme.{u}}
    [B.Over (Spec (.of K))] [IsLocallyNoetherian B] (p : 𝒞 ⟶ B) [Flat p]
    (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
    (hπp : π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p)
    [IsFinite π] :
    HasLocalTwoAffineGrauertData p (InvertibleSheaf.trivial 𝒞).obj ∧
      ∀ b : B, Module.Finite (B.residueField b)
        (Cohomology (InvertibleSheaf.trivial (p.fiber b)).obj 0) := by
  refine ⟨fun V ↦ ?_, fun b ↦ ?_⟩
  · have : IsNoetherianRing Γ(B, V.1) := IsLocallyNoetherian.component_noetherian V
    obtain ⟨πV, hπV_over, _⟩ := exists_affine_finite_to_projectiveLine_of_finite_to_prod p π hπp V
    have : πV.IsOver (Spec (.of Γ(B, V.1))) := (Scheme.Hom.isOver_iff _).mpr hπV_over
    have : Flat ((p ⁻¹ᵁ V.1 : Scheme.{u}) ↘ Spec (.of Γ(B, V.1))) := by
      change Flat ((p ∣_ V.1) ≫ V.2.isoSpec.hom); infer_instance
    exact exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πV
      ((Scheme.Modules.pullback (p ⁻¹ᵁ V.1).ι).obj (InvertibleSheaf.trivial 𝒞).obj)
  · let fκ := B.fromSpecResidueField b ≫ (B ↘ Spec (.of K))
    let _ : Algebra K (B.residueField b) := (Scheme.Spec.preimage fκ).unop.hom.toAlgebra
    have hκ_spec : fκ = Spec.map (CommRingCat.ofHom (algebraMap K (B.residueField b))) :=
      (Scheme.Spec.map_preimage fκ).symm
    have hP := projectiveLine.isPullback_baseChangeProjection K (B.residueField b)
    let q₁ := p.fiberι b ≫ π ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K))
    have hfib_cond : p.fiberι b ≫ p = p.fiberToSpecResidueField b ≫ B.fromSpecResidueField b :=
      pullback.condition
    have hw : q₁ ≫ (projectiveLine K ↘ Spec (.of K)) = p.fiberToSpecResidueField b ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (B.residueField b))) := by
      dsimp only [q₁]; rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc π,
        hπp, ← Category.assoc, hfib_cond, Category.assoc]
      exact congrArg (p.fiberToSpecResidueField b ≫ ·) hκ_spec
    let πb := hP.lift q₁ (p.fiberToSpecResidueField b) hw
    have hπb_snd : πb ≫ (projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b))) =
        p.fiberToSpecResidueField b := hP.lift_snd ..
    have : πb.IsOver (Spec (.of (B.residueField b))) := (Scheme.Hom.isOver_iff _).mpr hπb_snd
    have : IsFinite πb := by
      let jP := pullback.lift (projectiveLine.baseChangeProjection K (B.residueField b))
        ((projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b))) ≫
          B.fromSpecResidueField b)
        (by rw [hP.w, Category.assoc]; exact congrArg (_ ≫ ·) hκ_spec.symm)
      have hw' : B.fromSpecResidueField b ≫ (B ↘ Spec (.of K)) =
          Spec.map (CommRingCat.ofHom (algebraMap K (B.residueField b))) := hκ_spec
      have hpb_jP : IsPullback jP
          (projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b)))
          (pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
          (B.fromSpecResidueField b) :=
        IsPullback.of_right (h₁₂ := pullback.fst (projectiveLine K ↘ Spec (.of K))
          (B ↘ Spec (.of K))) (by simpa only [jP, pullback.lift_fst, hw'] using hP)
          (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
      have hπb_jP : πb ≫ jP = p.fiberι b ≫ π := pullback.hom_ext
        (by simpa only [Category.assoc, jP, pullback.lift_fst] using hP.lift_fst ..)
        (by rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hπb_snd, ← hfib_cond,
          Category.assoc, hπp])
      have houter : IsPullback (p.fiberι b)
          (πb ≫ (projectiveLine (B.residueField b) ↘ Spec (.of (B.residueField b))))
          (π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
          (B.fromSpecResidueField b) := by
        rw [hπb_snd, hπp]; exact IsPullback.of_hasPullback p (B.fromSpecResidueField b)
      exact MorphismProperty.of_isPullback (houter.of_bot hπb_jP.symm hpb_jP) inferInstance
    have : Flat (p.fiberToSpecResidueField b) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField b)) ‹_›
    obtain ⟨_, _, _, _, _, _, _, _, _, hfin0, _⟩ :=
      exists_two_affine_grauert_data_of_isFinite_to_projectiveLine πb
        (InvertibleSheaf.trivial (p.fiber b)).obj
    exact hfin0

private lemma isIntegral_genericFiber_of_section {𝒞 B : Scheme.{u}} [IsIntegral 𝒞] [IsIntegral B]
    (p : 𝒞 ⟶ B) [Smooth p] {σ : B ⟶ 𝒞} (hσ : σ ≫ p = 𝟙 B) :
    IsIntegral (p.fiber (genericPoint B)) := by
  let η : B := genericPoint B
  have hp_gen : p (genericPoint 𝒞) = η := by
    have hgp : IsGenericPoint (p (genericPoint 𝒞)) (Set.univ : Set B) := by
      rw [IsGenericPoint, Set.eq_univ_iff_forall]; intro b
      have hb : p (σ b) = b := by change (σ ≫ p) b = b; rw [hσ]; rfl
      have hc : σ b ∈ closure ({genericPoint 𝒞} : Set 𝒞) := by rw [genericPoint_spec 𝒞]; trivial
      simpa only [Set.image_singleton, hb] using image_closure_subset_closure_image p.continuous
        ⟨σ b, hc, rfl⟩
    exact hgp.eq (genericPoint_spec B)
  obtain ⟨ξ, hξ⟩ : genericPoint 𝒞 ∈ Set.range (p.fiberι η) := by rw [p.range_fiberι η]; exact hp_gen
  have hξ_gen : ∀ U : Set (p.fiber η), IsOpen U → U.Nonempty → ξ ∈ U := fun U hU ⟨u, hu⟩ ↦ by
    obtain ⟨O, hO, rfl⟩ := (p.fiberι η).isEmbedding.isOpen_iff.mp hU
    obtain ⟨y, hyO, hy_eq⟩ := mem_closure_iff.mp
      (show p.fiberι η u ∈ closure ({genericPoint 𝒞} : Set 𝒞) by rw [genericPoint_spec 𝒞]; trivial)
      O hO hu
    change p.fiberι η ξ ∈ O; rwa [hξ, ← Set.mem_singleton_iff.mp hy_eq]
  have : IrreducibleSpace (p.fiber η) :=
    { toPreirreducibleSpace := ⟨fun U V hU hV hUne hVne ↦ by
        rw [Set.univ_inter] at hUne hVne
        exact ⟨ξ, trivial, hξ_gen U hU hUne, hξ_gen V hV hVne⟩⟩, toNonempty := ⟨ξ⟩ }
  have : Smooth (p.fiberToSpecResidueField η) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField η)) ‹_›
  have : IsLocallyNoetherian (p.fiber η) :=
    LocallyOfFiniteType.isLocallyNoetherian (p.fiberToSpecResidueField η)
  have := isRegularLocalRing_stalk_of_smooth (p.fiberToSpecResidueField η)
  exact isIntegral_of_connected_of_isRegularLocalRing_stalk (p.fiber η)

/-- For any finite morphism `ψ : X ⟶ ℙᵈ_K` (`1 ≤ d`) and any open subscheme `B ⊆ Spec R_a`,
the pencil family `𝒞_B ⟶ B` admits a finite `B`-morphism to `ℙ¹_K ×_K B`. -/
theorem exists_finite_to_projectiveLine_prod_of_pencil {K : Type u} [Field K] {d : ℕ} (hd1 : 1 ≤ d)
    {X : Scheme.{u}} (ψ : X ⟶ projSpace K d) [IsFinite ψ]
    (B : (Spec (.of (pencilBaseRing K d))).Opens) :
    let R_a := pencilBaseRing K d
    let baseToK : Spec (.of R_a) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R_a))
    let _ : (B : Scheme.{u}).Over (Spec (.of K)) := ⟨B.ι ≫ baseToK⟩
    let p₀ := pullback.snd ψ (pencilMap K d hd1) ≫ (projectiveLine R_a ↘ Spec (.of R_a))
    ∃ (π_B : (p₀ ⁻¹ᵁ B : Scheme.{u}) ⟶
        pullback (projectiveLine K ↘ Spec (.of K)) ((B : Scheme.{u}) ↘ Spec (.of K))),
      IsFinite π_B ∧
      π_B ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) ((B : Scheme.{u}) ↘ Spec (.of K)) =
        p₀ ∣_ B := by
  dsimp only
  let R_a := pencilBaseRing K d
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  let _ : (B : Scheme.{u}).Over (Spec (.of K)) := ⟨B.ι ≫ baseToK⟩
  let pP1 := projectiveLine R_a ↘ Spec (.of R_a)
  let π₀ := pullback.snd ψ (pencilMap K d hd1); let p₀ := π₀ ≫ pP1
  have : IsFinite π₀ := MorphismProperty.of_isPullback (IsPullback.of_hasPullback ψ _) ‹_›
  let eP1 := (projectiveLine.isPullback_baseChangeProjection K R_a).isoPullback
  let jP : pullback (projectiveLine K ↘ Spec (.of K)) ((B : Scheme.{u}) ↘ Spec (.of K)) ⟶
      pullback (projectiveLine K ↘ Spec (.of K)) baseToK :=
    pullback.map _ _ _ _ (𝟙 _) B.ι (𝟙 _) (by simp) (by simp; rfl)
  have hpb_jP : IsPullback jP
      (pullback.snd (projectiveLine K ↘ Spec (.of K)) ((B : Scheme.{u}) ↘ Spec (.of K)))
      (pullback.snd (projectiveLine K ↘ Spec (.of K)) baseToK) B.ι := by
    refine IsPullback.of_right (h₁₂ := pullback.fst (projectiveLine K ↘ Spec (.of K)) baseToK)
      ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback ..)
    rw [show jP ≫ pullback.fst (projectiveLine K ↘ Spec (.of K)) baseToK =
      pullback.fst (projectiveLine K ↘ Spec (.of K)) ((B : Scheme.{u}) ↘ Spec (.of K)) by
        dsimp only [jP]; rw [pullback.lift_fst, Category.comp_id]]
    exact IsPullback.of_hasPullback ..
  let π_B := hpb_jP.lift ((p₀ ⁻¹ᵁ B).ι ≫ π₀ ≫ eP1.hom) (p₀ ∣_ B) (by
    rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, morphismRestrict_ι])
  have houter : IsPullback (p₀ ⁻¹ᵁ B).ι
      (π_B ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) ((B : Scheme.{u}) ↘ Spec (.of K)))
      ((π₀ ≫ eP1.hom) ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) baseToK) B.ι := by
    rw [hpb_jP.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd]
    exact (isPullback_morphismRestrict p₀ B).flip
  have : IsFinite (π₀ ≫ eP1.hom) := inferInstance
  exact ⟨π_B, MorphismProperty.of_isPullback (houter.of_bot (hpb_jP.lift_fst ..).symm hpb_jP)
    inferInstance, hpb_jP.lift_snd ..⟩

/-- **Section-free Grauert geometrically-integral open base**: for a smooth proper surjective
morphism `p : 𝒞 ⟶ B` over a locally Noetherian `K`-scheme `B` admitting a finite `B`-morphism to
`ℙ¹_K ×_K B`, there is an open subscheme `B_conn ⊆ B` on which `p` is geometrically integral,
containing `genericPoint B` whenever `𝒞` and `B` are integral and `p` has a section, and containing
every `K`-rational point `b₀` of `B` whose fiber is integral with a `K`-rational point. -/
theorem exists_geometricallyIntegral_open_of_finite_to_prod {K : Type u} [Field K]
    {𝒞 B : Scheme.{u}} [B.Over (Spec (.of K))] [IsLocallyNoetherian B]
    (p : 𝒞 ⟶ B) [IsProper p] [Smooth p] [Surjective p]
    (π : 𝒞 ⟶ pullback (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)))
    (hπp : π ≫ pullback.snd (projectiveLine K ↘ Spec (.of K)) (B ↘ Spec (.of K)) = p)
    [IsFinite π] :
    ∃ B_conn : B.Opens, GeometricallyIntegral (p ∣_ B_conn) ∧
      (∀ [IsIntegral 𝒞] [IsIntegral B] (σ : B ⟶ 𝒞), σ ≫ p = 𝟙 B → genericPoint B ∈ B_conn) ∧
      (∀ (b₀ : Spec (.of K) ⟶ B), b₀ ≫ (B ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
        ∀ (F₀ : Scheme.{u}) [F₀.Over (Spec (.of K))] [IsIntegral F₀] (j₀ : F₀ ⟶ 𝒞),
          IsPullback j₀ (F₀ ↘ Spec (.of K)) p b₀ →
          (∃ xF : Spec (.of K) ⟶ F₀, xF ≫ (F₀ ↘ Spec (.of K)) = 𝟙 (Spec (.of K))) →
          b₀ (IsLocalRing.closedPoint K) ∈ B_conn) := by
  obtain ⟨hG, hfin_fib⟩ := grauert_and_moduleFinite_of_finite_to_prod p π hπp
  let B_conn : B.Opens := ⟨{b : B | fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 b < 2},
    isOpen_h0_lt_of_twoAffineGrauert p (InvertibleSheaf.trivial 𝒞).obj hG 2⟩
  have hfib_dim_eq (b : B) :
      fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 b =
        Module.finrank (B.residueField b)
          (Cohomology (InvertibleSheaf.trivial (p.fiber b)).obj 0) :=
    (fiberHDim_eq ..).trans (Scheme.Modules.finrank_cohomology_congr (B.residueField b)
      (pullbackTrivialIso (p.fiberι b)) 0)
  have hp_gc : GeometricallyConnected (p ∣_ B_conn) := by
    rw [GeometricallyConnected.iff_geometricallyConnected_fiber]; intro b'
    let b : B := B_conn.ι b'
    have : IsIso (B_conn.ι.stalkMap b') :=
      ((IsOpenImmersion.iff_isIso_stalkMap (f := B_conn.ι)).mp inferInstance).2 b'
    have hpb_b' : IsPullback ((p ∣_ B_conn).fiberι b' ≫ (p ⁻¹ᵁ B_conn).ι)
        ((p ∣_ B_conn).fiberToSpecResidueField b' ≫ Spec.map (B_conn.ι.residueFieldMap b'))
        p (B.fromSpecResidueField b) := by
      have h1 : IsPullback ((p ∣_ B_conn).fiberι b' ≫ (p ⁻¹ᵁ B_conn).ι)
          ((p ∣_ B_conn).fiberToSpecResidueField b') p
          ((B_conn : Scheme.{u}).fromSpecResidueField b' ≫ B_conn.ι) :=
        (IsPullback.of_hasPullback (p ∣_ B_conn)
          ((B_conn : Scheme.{u}).fromSpecResidueField b')).paste_horiz
          (isPullback_morphismRestrict p B_conn).flip
      have hspec : Spec.map (B_conn.ι.residueFieldMap b') ≫ B.fromSpecResidueField b =
          (B_conn : Scheme.{u}).fromSpecResidueField b' ≫ B_conn.ι :=
        Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField B_conn.ι b'
      exact h1.of_iso (Iso.refl _) (Iso.refl _)
        (asIso (Spec.map (B_conn.ι.residueFieldMap b'))) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [hspec])
    have : Nonempty (p.fiber b) := by
      obtain ⟨c, hc⟩ := Surjective.surj (f := p) b
      obtain ⟨z, _⟩ : c ∈ Set.range (p.fiberι b) := by rw [p.range_fiberι b]; exact hc
      exact ⟨z⟩
    have hprop_b : IsProper (p.fiberToSpecResidueField b) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback p (B.fromSpecResidueField b))
        inferInstance
    have hbij_b := appTop_bijective_of_finrank_cohomology_zero_lt_two (p.fiber b) (hfin_fib b)
      (by rw [← hfib_dim_eq]; exact b'.2)
    have hgc_b : GeometricallyConnected (p.fiberToSpecResidueField b) :=
      @geometricallyConnected_of_appTop_bijective (B.residueField b) _ _ _
        (p.fiberToSpecResidueField b) hprop_b hbij_b
    let e_fib : (p ∣_ B_conn).fiber b' ≅ p.fiber b := hpb_b'.isoPullback
    have hpb_iso : IsPullback e_fib.hom ((p ∣_ B_conn).fiberToSpecResidueField b')
        (p.fiberToSpecResidueField b) (Spec.map (B_conn.ι.residueFieldMap b')) :=
      IsPullback.of_horiz_isIso ⟨hpb_b'.isoPullback_hom_snd⟩
    exact MorphismProperty.of_isPullback hpb_iso hgc_b
  refine ⟨B_conn, Smooth.geometricallyIntegral (p ∣_ B_conn), fun σ hσ ↦ ?_, fun b₀ hb₀ F₀ ↦ ?_⟩
  · change fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 (genericPoint B) < 2
    rw [hfib_dim_eq]
    have hσ_η : pullback.lift (B.fromSpecResidueField (genericPoint B) ≫ σ)
        (𝟙 (Spec (B.residueField (genericPoint B))))
        (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]) ≫
        p.fiberToSpecResidueField (genericPoint B) = 𝟙 _ := pullback.lift_snd ..
    have hprop_η : IsProper (p.fiberToSpecResidueField (genericPoint B)) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback p (B.fromSpecResidueField (genericPoint B))) inferInstance
    rw [finrank_cohomology_zero_eq_one_of_appTop_bijective (p.fiber (genericPoint B))
      (@TauCeti.AlgebraicGeometry.appTop_bijective_of_section
        (B.residueField (genericPoint B)) _ _ _ _
        (isIntegral_genericFiber_of_section p hσ) hprop_η.toUniversallyClosed hσ_η)]
    exact Nat.one_lt_two
  · intro _ _ j₀ hpb₀ ⟨xF, hxF⟩
    change fiberHDim p (InvertibleSheaf.trivial 𝒞).obj 0 (b₀ (IsLocalRing.closedPoint K)) < 2
    rw [hfib_dim_eq]
    let b := b₀ (IsLocalRing.closedPoint K)
    have : IsIso (B.descResidueField (Scheme.stalkClosedPointTo b₀)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (TauCeti.AlgebraicGeometry.descResidueField_bijective_of_section hb₀)
    let e_κ : Spec (.of K) ≅ Spec (B.residueField b) :=
      asIso (Spec.map (B.descResidueField (Scheme.stalkClosedPointTo b₀)))
    have he_κ : e_κ.hom ≫ B.fromSpecResidueField b = b₀ :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K B b₀
    have hpb_eq : IsPullback j₀ ((F₀ ↘ Spec (.of K)) ≫ e_κ.hom) p (B.fromSpecResidueField b) :=
      hpb₀.of_iso (Iso.refl _) (Iso.refl _) e_κ (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [he_κ])
    let eF : F₀ ≅ p.fiber b := hpb_eq.isoPullback
    have heF_snd : eF.hom ≫ p.fiberToSpecResidueField b = (F₀ ↘ Spec (.of K)) ≫ e_κ.hom :=
      hpb_eq.isoPullback_hom_snd
    have : IsProper (F₀ ↘ Spec (.of K)) := MorphismProperty.of_isPullback hpb₀ inferInstance
    have : IsIso (F₀ ↘ Spec (.of K)).appTop :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (TauCeti.AlgebraicGeometry.appTop_bijective_of_section hxF)
    have hIsoApp {A B : Scheme.{u}} (e : A ≅ B) : IsIso e.hom.appTop :=
      ⟨e.inv.appTop, by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
    have : IsIso eF.hom.appTop := hIsoApp eF
    have : IsIso e_κ.hom.appTop := hIsoApp e_κ
    have happ_eq : (p.fiberToSpecResidueField b).appTop ≫ eF.hom.appTop =
        e_κ.hom.appTop ≫ (F₀ ↘ Spec (.of K)).appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, heF_snd]
    have : IsIso (p.fiberToSpecResidueField b).appTop := by
      have : IsIso ((p.fiberToSpecResidueField b).appTop ≫ eF.hom.appTop) := by
        rw [happ_eq]; infer_instance
      exact IsIso.of_isIso_comp_right (p.fiberToSpecResidueField b).appTop eF.hom.appTop
    rw [finrank_cohomology_zero_eq_one_of_appTop_bijective (k := B.residueField b) (p.fiber b)
      (ConcreteCategory.bijective_of_isIso (p.fiberToSpecResidueField b).appTop)]
    exact Nat.one_lt_two

end GrauertGeometricallyIntegral

/-! ### 2. Shifted Coordinate Automorphisms and Shifted Fiber Curves -/

section ShiftedFiberExtraction

private noncomputable def shiftRingHom (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    MvPolynomial (Fin (d + 1)) K →+* MvPolynomial (Fin (d + 1)) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun j : Fin (d + 1) ↦
    if h0 : j = 0 then MvPolynomial.X 0
    else if hlast : j = Fin.last d then MvPolynomial.X (Fin.last d)
    else MvPolynomial.X j + C (b ⟨j.1 - 1, by
      have h1 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have h2 : j.1 < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) fun h ↦ hlast (Fin.ext h)
      omega⟩) * MvPolynomial.X (Fin.last d)

private lemma shiftRingHom_mem_graded (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K)
    {n : ℕ} {p : MvPolynomial (Fin (d + 1)) K} (hp : p ∈ projSpaceGraded K d n) :
    shiftRingHom K d b p ∈ projSpaceGraded K d n := by
  have h1 (j : Fin (d + 1)) : shiftRingHom K d b (MvPolynomial.X j) ∈ projSpaceGraded K d 1 := by
    dsimp only [shiftRingHom]; rw [MvPolynomial.eval₂Hom_X']; split_ifs
    · exact X_mem_projSpaceGraded K d 0
    · exact X_mem_projSpaceGraded K d (Fin.last d)
    · exact Submodule.add_mem _ (X_mem_projSpaceGraded K d j) (by
        simpa only [zero_add] using SetLike.mul_mem_graded
          ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _))
          (X_mem_projSpaceGraded K d (Fin.last d)))
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp; rw [MvPolynomial.as_sum p, map_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hdeg : ∑ j : Fin (d + 1), s j = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.monomial_eq, map_mul, show shiftRingHom K d b (C (p.coeff s)) = C (p.coeff s)
    from MvPolynomial.eval₂Hom_C _ _ _, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  simpa only [zero_add] using SetLike.mul_mem_graded
    ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _)) (by
      rw [← hdeg]
      have hprod : ∀ S : Finset (Fin (d + 1)),
          (∏ j ∈ S, shiftRingHom K d b (MvPolynomial.X j ^ s j)) ∈
            projSpaceGraded K d (∑ j ∈ S, s j) := fun S ↦ by
        classical induction S using Finset.induction with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          exact (MvPolynomial.mem_homogeneousSubmodule 0 1).mpr (isHomogeneous_one _ _)
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow]
          exact SetLike.mul_mem_graded (by simpa using SetLike.pow_mem_graded (s a) (h1 a)) ih
      exact hprod Finset.univ)

private noncomputable def shiftGradedHom (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    projSpaceGraded K d →+*ᵍ projSpaceGraded K d :=
  ⟨shiftRingHom K d b, fun hp ↦ shiftRingHom_mem_graded K d b hp⟩

private lemma shiftRingHom_comp_neg (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    (shiftRingHom K d b).comp (shiftRingHom K d (-b)) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [shiftRingHom]
  · intro j; dsimp only [shiftRingHom]
    simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    split_ifs with h0 hlast
    · simp [h0]
    · simp [hlast]
    · have hne0 : (Fin.last d : Fin (d + 1)) ≠ 0 := fun h ↦ by
        have h1 : 0 < j.1 := Nat.pos_of_ne_zero fun hz ↦ h0 (Fin.ext hz)
        have h2 : j.1 < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) fun hz ↦ hlast (Fin.ext hz)
        have hv := congrArg Fin.val h; simp at hv; omega
      simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', h0, hlast,
        hne0, ↓reduceDIte, Pi.neg_apply, map_neg]; ring

private noncomputable def projSpaceShiftIso (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    projSpace K d ≅ projSpace K d :=
  Proj.mapIso (shiftGradedHom K d b) (shiftGradedHom K d (-b))
    (fun p ↦ by
      change shiftRingHom K d b (shiftRingHom K d (-b) p) = p
      simpa only [RingHom.comp_apply, RingHom.id_apply] using
        DFunLike.congr_fun (shiftRingHom_comp_neg K d b) p)
    (fun p ↦ by
      change shiftRingHom K d (-b) (shiftRingHom K d b p) = p
      simpa only [neg_neg, RingHom.comp_apply, RingHom.id_apply] using
        DFunLike.congr_fun (shiftRingHom_comp_neg K d (-b)) p)

private lemma shiftGradedHom_X_fix (K : Type u) [Field K] {d : ℕ} (b : Fin (d - 1) → K)
    {m : Fin (d + 1)} (hm : m = 0 ∨ m = Fin.last d) :
    shiftGradedHom K d b (MvPolynomial.X m) = MvPolynomial.X m := by
  change shiftRingHom K d b (MvPolynomial.X m) = MvPolynomial.X m
  dsimp only [shiftRingHom]; rw [MvPolynomial.eval₂Hom_X']; rcases hm with rfl | rfl <;> simp

private lemma away_map_cast_mk {R₁ R₂ A B : Type u} [CommRing R₁] [CommRing R₂] [CommRing A]
    [CommRing B] [Algebra R₁ A] [Algebra R₂ B] {𝒜 : ℕ → Submodule R₁ A} {ℬ : ℕ → Submodule R₂ B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (φ : 𝒜 →+*ᵍ ℬ) {x : A} {y : B} (hx : x ∈ 𝒜 1)
    (hy : y ∈ ℬ 1) (hxy : φ x = y) {n : ℕ} (p : A) (hp : p ∈ 𝒜 (n • 1)) :
    (cast (by rw [hxy]) (Away.map φ x) : Away 𝒜 x →+* Away ℬ y) (Away.mk 𝒜 hx n p hp) =
      Away.mk ℬ hy n (φ p) (φ.map_mem hp) := by
  apply HomogeneousLocalization.val_injective
  have hc1 : ∀ {t₁ t₂ : B} (ht : t₁ = t₂) (f : Away 𝒜 x →+* Away ℬ t₁) (z : Away 𝒜 x),
      ((cast (by rw [ht]) f : Away 𝒜 x →+* Away ℬ t₂) z).val = cast (by rw [ht]) (f z).val := by
    rintro _ _ rfl _ _; rfl
  rw [hc1 hxy, Away.map_mk, Away.val_mk, Away.val_mk]; generalize φ x = t at hxy; subst hxy; rfl

private lemma awayι_comp_projMap_cast {R₁ R₂ A B : Type u} [CommRing R₁] [CommRing R₂] [CommRing A]
    [CommRing B] [Algebra R₁ A] [Algebra R₂ B] {𝒜 : ℕ → Submodule R₁ A} {ℬ : ℕ → Submodule R₂ B}
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (φ : 𝒜 →+*ᵍ ℬ)
    (hirr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {x : A} {y : B} (hx : x ∈ 𝒜 1) (hy : y ∈ ℬ 1) (hxy : φ x = y) :
    Proj.awayι ℬ y hy one_pos ≫ Proj.map φ hirr =
      Spec.map (CommRingCat.ofHom (cast (by rw [hxy]) (Away.map φ x) : Away 𝒜 x →+* Away ℬ y)) ≫
        Proj.awayι 𝒜 x hx one_pos := by
  have haux : ∀ (t : B) (ht : t = y) (hmem : t ∈ ℬ 1) (f : Away 𝒜 x →+* Away ℬ t)
      (_ : Proj.awayι ℬ t hmem one_pos ≫ Proj.map φ hirr =
        Spec.map (CommRingCat.ofHom f) ≫ Proj.awayι 𝒜 x hx one_pos),
      Proj.awayι ℬ y hy one_pos ≫ Proj.map φ hirr =
        Spec.map (CommRingCat.ofHom (cast (by rw [ht]) f : Away 𝒜 x →+* Away ℬ y)) ≫
          Proj.awayι 𝒜 x hx one_pos := by rintro _ rfl _ _ h; exact h
  exact haux _ hxy _ _ (Proj.awayι_comp_map φ hirr one_pos x hx)

private noncomputable def pencilEvalIncl (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    projectiveLine K ⟶ projectiveLine (pencilBaseRing K d) :=
  let R := pencilBaseRing K d; let _ : Algebra R K := (MvPolynomial.eval b).toAlgebra
  (Proj.symmetricAlgebraMapIso K (TensorProduct.piScalarRight R K K (Fin 2))).hom ≫
    (Proj.symmetricAlgebraScalarTensorIso R K (Fin 2 → R)).hom ≫
      Proj.baseChangeProjection (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) K

private lemma isPullback_pencilEvalIncl (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    IsPullback (pencilEvalIncl K d b) (projectiveLine K ↘ Spec (.of K))
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.eval b))) := by
  let R := pencilBaseRing K d; let _ : Algebra R K := (MvPolynomial.eval b).toAlgebra
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  refine (Proj.isPullback_symmetricAlgebra_baseChange R K (Fin 2 → R)).of_iso
    (Proj.symmetricAlgebraMapIso K (TensorProduct.piScalarRight R K K (Fin 2))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, pencilEvalIncl, Iso.inv_hom_id_assoc])
    (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
      Proj.symmetricAlgebraMapIso_hom_projToSpec])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl) (by simp)

private noncomputable def pencilEvalGradedHom (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule (pencilBaseRing K d)
        (Fin 2 → pencilBaseRing K d) →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) :=
  let R := pencilBaseRing K d; let _ : Algebra R K := (MvPolynomial.eval b).toAlgebra
  (_root_.SymmetricAlgebra.gradedMap K (TensorProduct.piScalarRight R K K (Fin 2)).toLinearMap).comp
    (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom.comp
      (TauCeti.GradedAlgebra.baseChangeMap K
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))))

private lemma pencilEvalGradedHom_coord_and_algebraMap (K : Type u) [Field K] (d : ℕ)
    (b : Fin (d - 1) → K) :
    (∀ i : Fin 2, pencilEvalGradedHom K d b (projectiveLine.coord (pencilBaseRing K d) i) =
      projectiveLine.coord K i) ∧
    (∀ r : pencilBaseRing K d,
      pencilEvalGradedHom K d b (algebraMap (pencilBaseRing K d)
        (_root_.SymmetricAlgebra (pencilBaseRing K d) (Fin 2 → pencilBaseRing K d)) r) =
      algebraMap K (_root_.SymmetricAlgebra K (Fin 2 → K)) (MvPolynomial.eval b r)) := by
  let R := pencilBaseRing K d; let _ : Algebra R K := (MvPolynomial.eval b).toAlgebra
  let mapLin :=
    _root_.SymmetricAlgebra.map K (TensorProduct.piScalarRight R K K (Fin 2)).toLinearMap
  let scalEq := _root_.SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := K) (M := Fin 2 → R)
  refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
  · have hce (S : Type u) [CommRing S] : projectiveLine.coord S i =
        _root_.SymmetricAlgebra.ι S (Fin 2 → S) (Pi.single i (1 : S)) := by
      rw [projectiveLine.ι_eq_smul_coord_add_smul_coord S i (Pi.single i (1 : S)),
        Pi.single_eq_same, Pi.single_eq_of_ne (by fin_cases i <;> decide), one_smul, zero_smul,
        add_zero]
    simp only [pencilEvalGradedHom, GradedRingHom.comp_apply,
      _root_.SymmetricAlgebra.gradedMap_apply, TauCeti.GradedAlgebra.baseChangeMap_apply]
    change mapLin (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom
      (1 ⊗ₜ[R] projectiveLine.coord R i)) = projectiveLine.coord K i
    rw [show TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom _ =
      scalEq (1 ⊗ₜ[R] projectiveLine.coord R i) from TensorProduct.scalarTensorGradedAlgHom_apply _,
      hce R, hce K, show scalEq (1 ⊗ₜ[R] _root_.SymmetricAlgebra.ι R (Fin 2 → R)
        (Pi.single i (1 : R))) = _root_.SymmetricAlgebra.ι K (K ⊗[R] (Fin 2 → R))
        (1 ⊗ₜ[R] Pi.single i (1 : R)) from _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι ..,
      show mapLin (_root_.SymmetricAlgebra.ι K _ _) = _root_.SymmetricAlgebra.ι K (Fin 2 → K)
        ((TensorProduct.piScalarRight R K K (Fin 2)) (1 ⊗ₜ[R] Pi.single i (1 : R))) from
        _root_.SymmetricAlgebra.map_apply_ι K _ _]
    congr 1; ext k; rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
    change MvPolynomial.eval b (Pi.single (M := fun _ ↦ R) i (1 : R) k) * (1 : K) = _
    rw [mul_one]; by_cases hk : k = i <;> simp [hk]
  · simp only [pencilEvalGradedHom, GradedRingHom.comp_apply,
      _root_.SymmetricAlgebra.gradedMap_apply, TauCeti.GradedAlgebra.baseChangeMap_apply]
    change mapLin (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom
      (1 ⊗ₜ[R] algebraMap R _ r)) = _
    rw [show TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom.toGradedRingHom _ =
      scalEq (1 ⊗ₜ[R] algebraMap R _ r) from TensorProduct.scalarTensorGradedAlgHom_apply _,
      show (1 : K) ⊗ₜ[R] algebraMap R (_root_.SymmetricAlgebra R (Fin 2 → R)) r =
        algebraMap K (K ⊗[R] _root_.SymmetricAlgebra R (Fin 2 → R)) (algebraMap R K r) by
          rw [Algebra.TensorProduct.algebraMap_apply,
            show algebraMap K K (algebraMap R K r) = algebraMap R K r from rfl,
            ← mul_one (algebraMap R K r), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]]
    change mapLin (scalEq.toAlgEquiv (algebraMap K _ (algebraMap R K r))) = _
    rw [scalEq.toAlgEquiv.commutes, AlgHom.commutes]; rfl

private lemma pencilEvalGradedHom_irrelevant_le (K : Type u) [Field K] (d : ℕ)
    (b : Fin (d - 1) → K) :
    HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) ≤
      (HomogeneousIdeal.irrelevant
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule (pencilBaseRing K d)
          (Fin 2 → pencilBaseRing K d))).map (pencilEvalGradedHom K d b) := by
  obtain ⟨hcoord, halg_R⟩ := pencilEvalGradedHom_coord_and_algebraMap K d b
  let R := pencilBaseRing K d
  refine HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun z ↦ ?_
  induction z using _root_.SymmetricAlgebra.induction with
  | algebraMap c => exact ⟨algebraMap R _ (C c), by rw [halg_R, MvPolynomial.eval_C]⟩
  | ι v =>
    rw [projectiveLine.ι_eq_smul_coord_add_smul_coord K 0 v,
      show (0 : Fin 2).rev = 1 from rfl, Algebra.smul_def, Algebra.smul_def]
    exact ⟨algebraMap R _ (C (v 0)) * projectiveLine.coord R 0 +
      algebraMap R _ (C (v 1)) * projectiveLine.coord R 1, by
      rw [map_add, map_mul, map_mul, halg_R, halg_R, MvPolynomial.eval_C, MvPolynomial.eval_C,
        hcoord, hcoord]⟩
  | add _ _ ha hb => obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x + y, map_add ..⟩
  | mul _ _ ha hb => obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb; exact ⟨x * y, map_mul ..⟩

private lemma pencilEvalIncl_eq_map (K : Type u) [Field K] (d : ℕ) (b : Fin (d - 1) → K) :
    pencilEvalIncl K d b =
      Proj.map (pencilEvalGradedHom K d b) (pencilEvalGradedHom_irrelevant_le K d b) := by
  let R := pencilBaseRing K d; let _ : Algebra R K := (MvPolynomial.eval b).toAlgebra
  rw [pencilEvalIncl, Proj.symmetricAlgebraMapIso_hom, Proj.symmetricAlgebraScalarTensorIso_hom,
    Proj.baseChangeProjection_def, ← Proj.map_comp, ← Proj.map_comp]
  exact Proj.map_congr rfl _ _

private lemma pencilEvalIncl_comp_pencilMap (K : Type u) [Field K] (d : ℕ) (hd1 : 1 ≤ d)
    (b : Fin (d - 1) → K) :
    pencilEvalIncl K d b ≫ pencilMap K d hd1 =
      coordLineIncl K d hd1 ≫ (projSpaceShiftIso K d b).hom := by
  let R := pencilBaseRing K d
  let SymR := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
  let SymK := TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)
  obtain ⟨hcoord, halg_R⟩ := pencilEvalGradedHom_coord_and_algebraMap K d b
  have hcomp_gh : (pencilEvalGradedHom K d b).comp (pencilGradedHom K d) =
      (coordLineGradedHom K d).comp (shiftGradedHom K d b) := by
    apply GradedRingHom.ext; intro p
    suffices h : (pencilEvalGradedHom K d b).toRingHom.comp (pencilRingHom K d) =
        (coordLineAlgHom K d).toRingHom.comp (shiftRingHom K d b) by
      change pencilEvalGradedHom K d b (pencilGradedHom K d p) =
        coordLineGradedHom K d (shiftGradedHom K d b p)
      rw [pencilGradedHom_apply, coordLineGradedHom_apply]; exact DFunLike.congr_fun h p
    apply MvPolynomial.ringHom_ext
    · intro c
      change pencilEvalGradedHom K d b (pencilRingHom K d (C c)) =
        coordLineAlgHom K d (shiftRingHom K d b (C c))
      rw [pencilRingHom_C, halg_R, MvPolynomial.eval_C, show shiftRingHom K d b (C c) = C c from
        MvPolynomial.eval₂Hom_C _ _ _, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
    · intro j
      change pencilEvalGradedHom K d b (pencilRingHom K d (MvPolynomial.X j)) =
        coordLineAlgHom K d (shiftRingHom K d b (MvPolynomial.X j))
      by_cases h0 : j = 0
      · subst h0; rw [pencilRingHom_X_zero, hcoord 1]; simp [shiftRingHom, coordLineAlgHom_X]
      · by_cases hlast : j = Fin.last d
        · subst hlast; rw [pencilRingHom_X_last K d hd1, hcoord 0]
          simp [shiftRingHom, coordLineAlgHom_X, h0]
        · have hne0 : (Fin.last d : Fin (d + 1)) ≠ 0 := fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega
          rw [pencilRingHom_X_mid K d j h0 hlast, map_mul, halg_R, MvPolynomial.eval_X, hcoord 0]
          simp only [shiftRingHom, MvPolynomial.eval₂Hom_X', h0, hlast, ↓reduceDIte, map_add,
            map_mul, coordLineAlgHom_X, hne0, ↓reduceIte, zero_add]
          rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  let 𝒰 : (projectiveLine K).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) _ (projectiveLine.awayι K) (projectiveLine.exists_eq_awayι K)
  refine 𝒰.hom_ext _ _ fun (i : Fin 2) ↦ ?_
  have hchart (m : Fin (d + 1)) (hm_fix : m = 0 ∨ m = Fin.last d)
      (hpm : pencilGradedHom K d (MvPolynomial.X m) = projectiveLine.coord R i)
      (hcm : coordLineGradedHom K d (MvPolynomial.X m) = projectiveLine.coord K i) :
      projectiveLine.awayι K i ≫ pencilEvalIncl K d b ≫ pencilMap K d hd1 =
        projectiveLine.awayι K i ≫ coordLineIncl K d hd1 ≫ (projSpaceShiftIso K d b).hom := by
    let φ1L : Away SymR (projectiveLine.coord R i) →+* Away SymK (projectiveLine.coord K i) :=
      cast (by rw [hcoord i]) (Away.map (pencilEvalGradedHom K d b) (projectiveLine.coord R i))
    let φ2L : Away (projSpaceGraded K d) (MvPolynomial.X m) →+*
        Away SymR (projectiveLine.coord R i) :=
      cast (by rw [hpm]) (Away.map (pencilGradedHom K d) (MvPolynomial.X m))
    let φ1R : Away (projSpaceGraded K d) (MvPolynomial.X m) →+*
        Away SymK (projectiveLine.coord K i) :=
      cast (by rw [hcm]) (Away.map (coordLineGradedHom K d) (MvPolynomial.X m))
    let φ2R : Away (projSpaceGraded K d) (MvPolynomial.X m) →+*
        Away (projSpaceGraded K d) (MvPolynomial.X m) :=
      cast (by rw [shiftGradedHom_X_fix K b hm_fix])
        (Away.map (shiftGradedHom K d b) (MvPolynomial.X m))
    have h1 : projectiveLine.awayι K i ≫ pencilEvalIncl K d b =
        Spec.map (CommRingCat.ofHom φ1L) ≫ projectiveLine.awayι R i := by
      rw [pencilEvalIncl_eq_map]; exact awayι_comp_projMap_cast (pencilEvalGradedHom K d b)
        (pencilEvalGradedHom_irrelevant_le K d b) (projectiveLine.coord_mem R i)
        (projectiveLine.coord_mem K i) (hcoord i)
    have h4 : Proj.awayι (projSpaceGraded K d) (MvPolynomial.X m)
          (X_mem_projSpaceGraded K d m) one_pos ≫ (projSpaceShiftIso K d b).hom =
        Spec.map (CommRingCat.ofHom φ2R) ≫ Proj.awayι (projSpaceGraded K d) (MvPolynomial.X m)
          (X_mem_projSpaceGraded K d m) one_pos := by
      rw [projSpaceShiftIso, Proj.mapIso_hom]; exact awayι_comp_projMap_cast (shiftGradedHom K d b)
        _ (X_mem_projSpaceGraded K d m) (X_mem_projSpaceGraded K d m)
        (shiftGradedHom_X_fix K b hm_fix)
    have hLHS : projectiveLine.awayι K i ≫ pencilEvalIncl K d b ≫ pencilMap K d hd1 =
        Spec.map (CommRingCat.ofHom (φ1L.comp φ2L)) ≫ Proj.awayι (projSpaceGraded K d)
          (MvPolynomial.X m) (X_mem_projSpaceGraded K d m) one_pos := by
      rw [← Category.assoc, h1, Category.assoc, awayι_comp_pencilMap K d hd1 i m hpm,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hRHS : projectiveLine.awayι K i ≫ coordLineIncl K d hd1 ≫ (projSpaceShiftIso K d b).hom =
        Spec.map (CommRingCat.ofHom (φ1R.comp φ2R)) ≫ Proj.awayι (projSpaceGraded K d)
          (MvPolynomial.X m) (X_mem_projSpaceGraded K d m) one_pos := by
      rw [← Category.assoc, awayι_comp_coordLineIncl K d hd1 i m hcm, Category.assoc, h4,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [hLHS, hRHS]; congr 3; apply RingHom.ext; intro z
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (projSpaceGraded K d)
      (X_mem_projSpaceGraded K d m) z
    simp only [RingHom.comp_apply, φ1L, φ2L, φ1R, φ2R]
    rw [away_map_cast_mk (pencilGradedHom K d) (X_mem_projSpaceGraded K d m)
        (projectiveLine.coord_mem R i) hpm p hp,
      away_map_cast_mk (pencilEvalGradedHom K d b) (projectiveLine.coord_mem R i)
        (projectiveLine.coord_mem K i) (hcoord i) _ _,
      away_map_cast_mk (shiftGradedHom K d b) (X_mem_projSpaceGraded K d m)
        (X_mem_projSpaceGraded K d m) (shiftGradedHom_X_fix K b hm_fix) p hp,
      away_map_cast_mk (coordLineGradedHom K d) (X_mem_projSpaceGraded K d m)
        (projectiveLine.coord_mem K i) hcm _ _]
    apply HomogeneousLocalization.val_injective; rw [Away.val_mk, Away.val_mk]
    exact congrArg (fun q ↦ Localization.mk q _) (congrArg (· p) hcomp_gh)
  have h0_ne : (0 : Fin (d + 1)) ≠ Fin.last d := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  fin_cases i
  · exact hchart (Fin.last d) (Or.inr rfl) ((pencilGradedHom_apply K d _).trans
      (pencilRingHom_X_last K d hd1)) (by simp [h0_ne.symm])
  · exact hchart 0 (Or.inl rfl) ((pencilGradedHom_apply K d _).trans
      (pencilRingHom_X_zero K d)) (by simp)

private lemma ker_coordLineIncl_comp_shiftIso_ideal (K : Type u) [Field K] {d : ℕ} (hd : 2 ≤ d)
    (b : Fin (d - 1) → K) {m : Fin (d + 1)} (hm : m = 0 ∨ m = Fin.last d) :
    let W_m := Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)
    let _ : Algebra K Γ(projSpace K d, W_m) :=
      (((projSpace K d).baseRingToStructurePresheaf K).app (op W_m)).hom.toAlgebra
    (coordLineIncl K d (by omega) ≫ (projSpaceShiftIso K d b).hom).ker.ideal
        ⟨W_m, Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K d m) one_pos⟩ =
      Ideal.span (Set.range fun i : Fin (d - 1) ↦
        projSpaceChartSec K d m ⟨i.1 + 1, by omega⟩ -
          algebraMap K Γ(projSpace K d, W_m) (b i) * projSpaceChartSec K d m (Fin.last d)) := by
  dsimp only; let hd1 : 1 ≤ d := by omega
  let W_m := Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)
  have hWm_aff : IsAffineOpen W_m :=
    Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K d m) one_pos
  let _ : Algebra K Γ(projSpace K d, W_m) :=
    (((projSpace K d).baseRingToStructurePresheaf K).app (op W_m)).hom.toAlgebra
  let τ := projSpaceShiftIso K d b
  have hpre_inv : τ.inv ⁻¹ᵁ W_m = W_m := by
    dsimp only [τ, W_m]
    rw [projSpaceShiftIso, Proj.mapIso_inv, Proj.map_preimage_basicOpen,
      shiftGradedHom_X_fix K (-b) hm]
  have hpb_shift : IsPullback (coordLineIncl K d hd1 ≫ τ.hom) (𝟙 _) τ.inv (coordLineIncl K d hd1) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback (coordLineIncl K d hd1) hpb_shift,
    Scheme.IdealSheafData.ideal_comap_of_le _ τ.inv ⟨W_m, hWm_aff⟩ ⟨W_m, hWm_aff⟩ hpre_inv.ge,
    ker_coordLineIncl_ideal K d hd m, Ideal.map_span]
  congr 1; ext a; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine exists_congr fun i ↦ ?_
  suffices hsec : (τ.inv.appLE W_m W_m hpre_inv.ge).hom
      (projSpaceChartSec K d m ⟨i.1 + 1, by omega⟩) =
      projSpaceChartSec K d m ⟨i.1 + 1, by omega⟩ -
        algebraMap K Γ(projSpace K d, W_m) (b i) * projSpaceChartSec K d m (Fin.last d) by rw [hsec]
  have happ : Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m) ≫
      τ.inv.appLE W_m W_m hpre_inv.ge =
      CommRingCat.ofHom (cast (by rw [shiftGradedHom_X_fix K (-b) hm])
        (Away.map (shiftGradedHom K d (-b)) (MvPolynomial.X m))) ≫
        Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m) := by
    have hirr : HomogeneousIdeal.irrelevant (projSpaceGraded K d) ≤
        (HomogeneousIdeal.irrelevant (projSpaceGraded K d)).map (shiftGradedHom K d (-b)) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun y ↦
        ⟨shiftGradedHom K d b y, by
          change shiftRingHom K d (-b) (shiftRingHom K d b y) = y
          simpa only [RingHom.comp_apply, RingHom.id_apply, neg_neg] using
            DFunLike.congr_fun (shiftRingHom_comp_neg K d (-b)) y⟩
    have hinv_eq : τ.inv = Proj.map (shiftGradedHom K d (-b)) hirr := Proj.mapIso_inv ..
    have heq_app : ∀ {f g : projSpace K d ⟶ projSpace K d} (_ : f = g)
        (ef : W_m ≤ f ⁻¹ᵁ W_m) (eg : W_m ≤ g ⁻¹ᵁ W_m), f.appLE W_m W_m ef = g.appLE W_m W_m eg := by
      rintro _ _ rfl _ _; rfl
    rw [heq_app hinv_eq hpre_inv.ge (by rw [← hinv_eq]; exact hpre_inv.ge)]
    have haux : ∀ (t : MvPolynomial (Fin (d + 1)) K) (ht : t = MvPolynomial.X m)
        (φ : Away (projSpaceGraded K d) (MvPolynomial.X m) →+* Away (projSpaceGraded K d) t)
        (hpre : Proj.basicOpen (projSpaceGraded K d) t ≤
          Proj.map (shiftGradedHom K d (-b)) hirr ⁻¹ᵁ W_m)
        (_ : Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m) ≫
          (Proj.map (shiftGradedHom K d (-b)) hirr).appLE W_m (Proj.basicOpen _ t) hpre =
          CommRingCat.ofHom φ ≫ Proj.awayToSection (projSpaceGraded K d) t),
        Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m) ≫
          (Proj.map (shiftGradedHom K d (-b)) hirr).appLE W_m W_m
            (by rw [← hinv_eq]; exact hpre_inv.ge) =
          CommRingCat.ofHom (cast (by rw [ht]) φ) ≫
            Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m) := by
      rintro _ rfl _ _ h; exact h
    exact haux _ (shiftGradedHom_X_fix K (-b) hm) _ _
      (Proj.awayToSection_comp_appLE (shiftGradedHom K d (-b)) hirr (X_mem_projSpaceGraded K d m))
  have hval := congrArg (fun φ : CommRingCat.of (Away (projSpaceGraded K d) (MvPolynomial.X m)) ⟶
      Γ(projSpace K d, W_m) ↦ φ.hom (projSpaceAwayCoord K d m ⟨i.1 + 1, by omega⟩)) happ
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hval
  rw [projSpaceChartSec_def]; change (τ.inv.appLE W_m W_m hpre_inv.ge).hom
    ((Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m)).hom
      (projSpaceAwayCoord K d m ⟨i.1 + 1, by omega⟩)) = _
  rw [hval]
  have haway_eq : (cast (by rw [shiftGradedHom_X_fix K (-b) hm])
        (Away.map (shiftGradedHom K d (-b)) (MvPolynomial.X m)) :
        Away _ (MvPolynomial.X m) →+* Away _ (MvPolynomial.X m))
        (projSpaceAwayCoord K d m ⟨i.1 + 1, by omega⟩) =
      projSpaceAwayCoord K d m ⟨i.1 + 1, by omega⟩ -
        algebraMap K (Away (projSpaceGraded K d) (MvPolynomial.X m)) (b i) *
          projSpaceAwayCoord K d m (Fin.last d) := by
    rw [projSpaceAwayCoord_def, away_map_cast_mk (shiftGradedHom K d (-b))
      (X_mem_projSpaceGraded K d m) (X_mem_projSpaceGraded K d m)
      (shiftGradedHom_X_fix K (-b) hm) _ _]
    have hshift_i : shiftGradedHom K d (-b) (MvPolynomial.X ⟨i.1 + 1, by omega⟩) =
        MvPolynomial.X ⟨i.1 + 1, by omega⟩ - C (b i) * MvPolynomial.X (Fin.last d) := by
      change shiftRingHom K d (-b) (MvPolynomial.X ⟨i.1 + 1, by omega⟩) = _
      have h0 : (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) ≠ 0 := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv
      have hl : (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) ≠ Fin.last d := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      dsimp only [shiftRingHom]; rw [MvPolynomial.eval₂Hom_X']; simp [h0, hl, sub_eq_add_neg]
    apply HomogeneousLocalization.val_injective
    rw [Away.val_mk, hshift_i, HomogeneousLocalization.val_sub, HomogeneousLocalization.val_mul,
      projSpaceAwayCoord_def, Away.val_mk, Away.val_mk, HomogeneousLocalization.algebraMap_eq_comp,
      RingHom.comp_apply, HomogeneousLocalization.val_fromZeroRingHom,
      ← Localization.mk_one_eq_algebraMap, eq_sub_iff_add_eq, Localization.mk_mul,
      Localization.add_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [MvPolynomial.algebraMap_eq]; ring⟩
  rw [haway_eq, map_sub, map_mul, projSpaceChartSec_def]; congr 2
  have hring : CommRingCat.ofHom (algebraMap K (Away (projSpaceGraded K d) (MvPolynomial.X m))) ≫
      Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m) =
      ((projSpace K d).baseRingToStructurePresheaf K).app (op W_m) := by
    let eW := Proj.basicOpenIsoSpec (projSpaceGraded K d) (MvPolynomial.X m)
      (X_mem_projSpaceGraded K d m) one_pos
    apply Spec.map_injective
    rw [Spec.map_comp, ← cancel_epi hWm_aff.isoSpec.hom, ← cancel_epi eW.inv]
    have hcomp_iso : eW.inv ≫ hWm_aff.isoSpec.hom ≫
        Spec.map (Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m)) = 𝟙 _ := by
      rw [show hWm_aff.isoSpec.hom ≫ Spec.map (Proj.awayToSection (projSpaceGraded K d)
          (MvPolynomial.X m)) = eW.hom by
        rw [hWm_aff.isoSpec_hom, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec], Iso.inv_hom_id]
    have hbase_spec : hWm_aff.isoSpec.hom ≫
        Spec.map (((projSpace K d).baseRingToStructurePresheaf K).app (op W_m)) =
        W_m.ι ≫ (projSpace K d ↘ Spec (.of K)) := by
      have happ_eq : ((projSpace K d).baseRingToStructurePresheaf K).app (op W_m) =
          (Scheme.ΓSpecIso (.of K)).inv ≫ (projSpace K d ↘ Spec (.of K)).appLE ⊤ W_m
            (by rw [Scheme.Hom.preimage_top]; exact le_top) := by
        ext (c : K)
        simp only [Scheme.baseRingToStructurePresheaf_app, CommRingCat.hom_comp, RingHom.comp_apply,
          CommRingCat.hom_ofHom]
        rw [Scheme.Modules.baseRingToGlobalSections_apply K (projSpace K d) c]; rfl
      rw [happ_eq, ← hWm_aff.fromSpec_comp_eq_SpecMap (projSpace K d ↘ Spec (.of K)),
        ← Category.assoc, hWm_aff.isoSpec_hom_fromSpec]
    rw [show eW.inv ≫ hWm_aff.isoSpec.hom ≫
        Spec.map (Proj.awayToSection (projSpaceGraded K d) (MvPolynomial.X m)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (Away (projSpaceGraded K d) (MvPolynomial.X m))))
        = Spec.map (CommRingCat.ofHom (algebraMap K (Away (projSpaceGraded K d)
          (MvPolynomial.X m)))) by
        rw [← Category.assoc hWm_aff.isoSpec.hom, ← Category.assoc eW.inv, hcomp_iso,
          Category.id_comp],
      hbase_spec, ← Category.assoc, Proj.basicOpenIsoSpec_inv_ι, over_projSpace,
      Proj.awayι_toSpecCoeff]
  exact ConcreteCategory.congr_hom hring (b i)

/-- The shifted quadric tuple `Qᵢ - bᵢ Q_last` cutting out the `b`-fiber of a quadric pencil. -/
@[expose] noncomputable def shiftedQuadricTuple {K : Type u} [Field K] {N d : ℕ}
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K)
    (b : Fin (d - 1) → K) (i : Fin (d - 1)) : MvPolynomial (Fin (N + 1)) K :=
  Q i - MvPolynomial.C (b i) * Q_last

/-- The `K`-rational fiber curve `C_b` of a quadric pencil family over `b ∈ P.goodBase`, together
with its shifted quadric ideal sheaf `(Qᵢ - bᵢ Q_last)` and finite smooth boundary `C_b ∩ Z`. -/
structure ShiftedFiberCurve {K : Type u} [Field K] {N d : ℕ} (hd : 2 ≤ d)
    {X Z Y_curve : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over Y_curve (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [Scheme.Hom.IsOver i_X (Spec (.of K))]
    (i_Z : Z ⟶ X) [IsClosedImmersion i_Z] [Scheme.Hom.IsOver i_Z (Spec (.of K))]
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (Q_last : MvPolynomial (Fin (N + 1)) K)
    (j_curve : Y_curve ⟶ X) [IsClosedImmersion j_curve] [Scheme.Hom.IsOver j_curve (Spec (.of K))]
    (P : QuadricPencilFamily hd i_X i_Z Q Q_last j_curve) (b : Fin (d - 1) → K) where
  /-- The fiber curve `C_b` over the `K`-rational parameter `b`. -/
  curve : Scheme.{u}
  /-- Structure morphism of `curve` over `Spec K`. -/
  overCb : curve.Over (Spec (.of K))
  /-- Immersion of `curve` into the total pencil family `𝒞₀`. -/
  curveToTotal : curve ⟶ pullback P.ψ (pencilMap K d (by omega))
  hpb_Cb : IsPullback curveToTotal (curve ↘ Spec (.of K))
    (pullback.snd P.ψ (pencilMap K d (by omega)) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d))))
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval b)))
  /-- Closed immersion of `curve` into `X`. -/
  curveImm : curve ⟶ X
  hjCb_cl : IsClosedImmersion curveImm
  hjCb_over : curveImm.IsOver (Spec (.of K))
  hjCb_fac : curveToTotal ≫ pullback.fst P.ψ (pencilMap K d (by omega)) = curveImm
  hCb_sm1 : SmoothOfRelativeDimension 1 (curve ↘ Spec (.of K))
  hCb_prop : IsProper (curve ↘ Spec (.of K))
  hker_Cb : ∀ (l : Fin (N + 1)) (U : X.affineOpens)
    (hU : U.1 ≤ i_X ⁻¹ᵁ Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l)),
    curveImm.ker.ideal U = Ideal.span (Set.range fun i : Fin (d - 1) ↦
      let _ : Algebra K Γ(X, U.1) := ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
      chartCoordAlgHom i_X l U.1 hU (TauCeti.dehomogenize l (shiftedQuadricTuple Q Q_last b i)))
  hrange_Cb : ∀ z : X, z ∈ Set.range curveImm ↔
    ∀ i : Fin (d - 1), shiftedQuadricTuple Q Q_last b i ∈ (i_X z).asHomogeneousIdeal
  /-- The finite smooth boundary intersection `boundarySlice = curve ∩ Z`. -/
  boundarySlice : Scheme.{u}
  /-- Structure morphism of `boundarySlice` over `Spec K`. -/
  overZb : boundarySlice.Over (Spec (.of K))
  /-- Closed immersion of `boundarySlice` into `Z`. -/
  boundarySliceImm : boundarySlice ⟶ Z
  /-- Closed immersion of `boundarySlice` into `curve`. -/
  boundarySliceToCurve : boundarySlice ⟶ curve
  hjZb_cl : IsClosedImmersion boundarySliceImm
  hjZb_over : boundarySliceImm.IsOver (Spec (.of K))
  hpb_Zb : IsPullback boundarySliceImm boundarySliceToCurve i_Z curveImm
  /-- Immersion of `boundarySlice` into the total boundary family `𝒵₀`. -/
  boundarySliceToTotal :
    boundarySlice ⟶ pullback i_Z (pullback.fst P.ψ (pencilMap K d (by omega)))
  hjZb_𝒵_fst :
    boundarySliceToTotal ≫ pullback.fst i_Z (pullback.fst P.ψ (pencilMap K d (by omega))) =
      boundarySliceImm
  hpb_Zb_𝒵 : IsPullback boundarySliceToTotal (boundarySlice ↘ Spec (.of K))
    (pullback.snd i_Z (pullback.fst P.ψ (pencilMap K d (by omega))) ≫
      pullback.snd P.ψ (pencilMap K d (by omega)) ≫
      (projectiveLine (pencilBaseRing K d) ↘ Spec (.of (pencilBaseRing K d))))
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval b)))
  hZb_sm0 : SmoothOfRelativeDimension 0 (boundarySlice ↘ Spec (.of K))
  hZb_fin : Finite boundarySlice

/-- **Shifted fiber curve extraction**: over any `K`-rational parameter `b` in `P.goodBase`, the
fiber `C_b` of the quadric pencil family is a smooth proper curve cut out scheme-theoretically in
`X` by the shifted quadrics `Qᵢ - bᵢ Q_last`, and its boundary intersection `Z_b = C_b ∩ Z` is
finite and smooth of dimension `0`. -/
theorem exists_shiftedFiberCurve {K : Type u} [Field K] {N d : ℕ} (hd : 2 ≤ d)
    {X Z Y_curve : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Z (Spec (.of K))]
    [Scheme.Over Y_curve (Spec (.of K))]
    (i_X : X ⟶ projSpace K N) [IsClosedImmersion i_X] [Scheme.Hom.IsOver i_X (Spec (.of K))]
    (i_Z : Z ⟶ X) [IsClosedImmersion i_Z] [Scheme.Hom.IsOver i_Z (Spec (.of K))]
    (Q : Fin (d - 1) → MvPolynomial (Fin (N + 1)) K) (hQ : ∀ i, Q i ∈ projSpaceGraded K N 2)
    (Q_last : MvPolynomial (Fin (N + 1)) K) (hQ_last : Q_last ∈ projSpaceGraded K N 2)
    (j_curve : Y_curve ⟶ X) [IsClosedImmersion j_curve] [Scheme.Hom.IsOver j_curve (Spec (.of K))]
    (P : QuadricPencilFamily hd i_X i_Z Q Q_last j_curve) (b : Fin (d - 1) → K)
    (hb_good : Spec.map (CommRingCat.ofHom (MvPolynomial.eval b)) (IsLocalRing.closedPoint K) ∈
      P.goodBase) :
    Nonempty (ShiftedFiberCurve hd i_X i_Z Q Q_last j_curve P b) := by
  let hd1 : 1 ≤ d := by omega
  let R_a := pencilBaseRing K d; let pt := IsLocalRing.closedPoint K
  let ev_b : Spec (.of K) ⟶ Spec (.of R_a) := Spec.map (CommRingCat.ofHom (MvPolynomial.eval b))
  let baseToK : Spec (.of R_a) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K R_a))
  let pMap := pencilMap K d hd1; let pP1 := projectiveLine R_a ↘ Spec (.of R_a)
  let f₀ := pullback.fst P.ψ pMap; let π₀ := pullback.snd P.ψ pMap; let p₀ := π₀ ≫ pP1
  have hev_base : ev_b ≫ baseToK = 𝟙 (Spec (.of K)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (MvPolynomial.eval b).comp (algebraMap K R_a) = RingHom.id K from
        RingHom.ext fun c ↦ MvPolynomial.eval_C c,
      CommRingCat.ofHom_id, Spec.map_id]
  have hp₀_over : p₀ ≫ baseToK = f₀ ≫ (X ↘ Spec (.of K)) := by
    rw [Category.assoc, ← pencilMap_over K d hd1, ← Category.assoc, ← pullback.condition,
      Category.assoc, P.hψ_over.comp_over]
  let C_b : Scheme.{u} := pullback p₀ ev_b
  let _ : C_b.Over (Spec (.of K)) := ⟨pullback.snd p₀ ev_b⟩
  let j_Cb_𝒞 : C_b ⟶ pullback P.ψ pMap := pullback.fst p₀ ev_b
  let j_Cb : C_b ⟶ X := j_Cb_𝒞 ≫ f₀
  have hjCb_over : j_Cb.IsOver (Spec (.of K)) := ⟨by
    change (j_Cb_𝒞 ≫ f₀) ≫ (X ↘ Spec (.of K)) = pullback.snd p₀ ev_b
    rw [Category.assoc, ← hp₀_over, ← Category.assoc, pullback.condition, Category.assoc,
      hev_base, Category.comp_id]⟩
  let ℓ_b : projectiveLine K ⟶ projSpace K d :=
    coordLineIncl K d hd1 ≫ (projSpaceShiftIso K d b).hom
  let π_Cb : C_b ⟶ projectiveLine K :=
    (isPullback_pencilEvalIncl K d b).lift (j_Cb_𝒞 ≫ π₀) (C_b ↘ Spec (.of K))
      (by rw [Category.assoc]; exact pullback.condition)
  have hpb_ℓb : IsPullback j_Cb π_Cb P.ψ ℓ_b := by
    have houter : IsPullback j_Cb_𝒞 (π_Cb ≫ (projectiveLine K ↘ Spec (.of K))) (π₀ ≫ pP1) ev_b := by
      rw [(isPullback_pencilEvalIncl K d b).lift_snd]; exact IsPullback.of_hasPullback p₀ ev_b
    have hpb_top : IsPullback j_Cb_𝒞 π_Cb π₀ (pencilEvalIncl K d b) :=
      houter.of_bot ((isPullback_pencilEvalIncl K d b).lift_fst ..).symm
        (isPullback_pencilEvalIncl K d b)
    have hline := hpb_top.paste_horiz (IsPullback.of_hasPullback P.ψ pMap)
    rwa [pencilEvalIncl_comp_pencilMap K d hd1 b] at hline
  have hjCb_cl : IsClosedImmersion j_Cb := MorphismProperty.of_isPullback hpb_ℓb.flip inferInstance
  have hCb_prop : IsProper (C_b ↘ Spec (.of K)) := by
    rw [← hjCb_over.comp_over, ← comp_over i_X (Spec (.of K)), ← Category.assoc]; infer_instance
  let ev_b_B : Spec (.of K) ⟶ (P.goodBase : Scheme.{u}) :=
    IsOpenImmersion.lift P.goodBase.ι ev_b (by
      rintro _ ⟨t, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim t pt]; exact hb_good)
  have hev_b_B : ev_b_B ≫ P.goodBase.ι = ev_b := IsOpenImmersion.lift_fac ..
  let j_Cb_B : C_b ⟶ (p₀ ⁻¹ᵁ P.goodBase : Scheme.{u}) :=
    IsOpenImmersion.lift (p₀ ⁻¹ᵁ P.goodBase).ι j_Cb_𝒞 (by
      rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; change p₀ (j_Cb_𝒞 w) ∈ P.goodBase
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
        Subsingleton.elim (pullback.snd p₀ ev_b w) pt]; exact hb_good)
  have hj_Cb_B : j_Cb_B ≫ (p₀ ⁻¹ᵁ P.goodBase).ι = j_Cb_𝒞 := IsOpenImmersion.lift_fac ..
  have hpb_Cb_B : IsPullback j_Cb_B (C_b ↘ Spec (.of K)) (p₀ ∣_ P.goodBase) ev_b_B := by
    have houter : IsPullback (C_b ↘ Spec (.of K)) (j_Cb_B ≫ (p₀ ⁻¹ᵁ P.goodBase).ι)
        (ev_b_B ≫ P.goodBase.ι) p₀ := by
      rw [hj_Cb_B, hev_b_B]; exact (IsPullback.of_hasPullback p₀ ev_b).flip
    exact (houter.of_bot (by
      rw [← cancel_mono P.goodBase.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        ← Category.assoc j_Cb_B, hj_Cb_B, hev_b_B]; exact pullback.condition.symm)
      (isPullback_morphismRestrict p₀ P.goodBase)).flip
  have hCb_sm1 : SmoothOfRelativeDimension 1 (C_b ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback hpb_Cb_B P.h𝒞_sm1
  -- Construct `Z_b` and verify `IsPullback`, `SmoothOfRelativeDimension 0`, and `Finite`.
  let f_Z0 := pullback.fst i_Z f₀; let j_Z0 := pullback.snd i_Z f₀
  let Z_b : Scheme.{u} := pullback (j_Z0 ≫ p₀) ev_b
  let _ : Z_b.Over (Spec (.of K)) := ⟨pullback.snd (j_Z0 ≫ p₀) ev_b⟩
  let j_Zb_𝒵 := pullback.fst (j_Z0 ≫ p₀) ev_b; let j_Zb := j_Zb_𝒵 ≫ f_Z0
  let j_ZbC : Z_b ⟶ C_b :=
    pullback.lift (j_Zb_𝒵 ≫ j_Z0) (Z_b ↘ Spec (.of K))
      (by rw [Category.assoc]; exact pullback.condition)
  have hpb_Zb : IsPullback j_Zb j_ZbC i_Z j_Cb := by
    have houter : IsPullback j_Zb_𝒵 (j_ZbC ≫ pullback.snd p₀ ev_b) (j_Z0 ≫ p₀) ev_b := by
      rw [pullback.lift_snd]; exact IsPullback.of_hasPullback (j_Z0 ≫ p₀) ev_b
    exact (houter.of_bot (pullback.lift_fst ..).symm
      (IsPullback.of_hasPullback p₀ ev_b)).paste_horiz (IsPullback.of_hasPullback i_Z f₀)
  have hjZb_cl : IsClosedImmersion j_Zb := MorphismProperty.of_isPullback hpb_Zb.flip hjCb_cl
  have hjZb_over : j_Zb.IsOver (Spec (.of K)) := ⟨by
    change j_Zb ≫ (Z ↘ Spec (.of K)) = pullback.snd (j_Z0 ≫ p₀) ev_b
    rw [← comp_over i_Z (Spec (.of K)), ← Category.assoc j_Zb, hpb_Zb.w, Category.assoc,
      hjCb_over.comp_over]; exact pullback.lift_snd ..⟩
  have hZb_etale : Etale (Z_b ↘ Spec (.of K)) := by
    let j_Zb_B : Z_b ⟶ ((j_Z0 ≫ p₀) ⁻¹ᵁ P.goodBase : Scheme.{u}) :=
      IsOpenImmersion.lift ((j_Z0 ≫ p₀) ⁻¹ᵁ P.goodBase).ι j_Zb_𝒵 (by
        rintro _ ⟨w, rfl⟩; rw [Scheme.Opens.range_ι]; change (j_Z0 ≫ p₀) (j_Zb_𝒵 w) ∈ P.goodBase
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
          Subsingleton.elim (pullback.snd (j_Z0 ≫ p₀) ev_b w) pt]; exact hb_good)
    have hj_Zb_B : j_Zb_B ≫ ((j_Z0 ≫ p₀) ⁻¹ᵁ P.goodBase).ι = j_Zb_𝒵 := IsOpenImmersion.lift_fac ..
    have houter : IsPullback (Z_b ↘ Spec (.of K)) (j_Zb_B ≫ ((j_Z0 ≫ p₀) ⁻¹ᵁ P.goodBase).ι)
        (ev_b_B ≫ P.goodBase.ι) (j_Z0 ≫ p₀) := by
      rw [hj_Zb_B, hev_b_B]; exact (IsPullback.of_hasPullback (j_Z0 ≫ p₀) ev_b).flip
    exact MorphismProperty.of_isPullback
      ((houter.of_bot (by
        rw [← cancel_mono P.goodBase.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
          ← Category.assoc j_Zb_B, hj_Zb_B, hev_b_B]; exact pullback.condition.symm)
        (isPullback_morphismRestrict (j_Z0 ≫ p₀) P.goodBase)).flip) P.hZ0_etale
  have hZb_sm0 : SmoothOfRelativeDimension 0 (Z_b ↘ Spec (.of K)) := inferInstance
  have hZb_fin : Finite Z_b := by
    have : IsFinite (Z_b ↘ Spec (.of K)) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback (j_Z0 ≫ p₀) ev_b) P.hZ0_fin
    have hpre : (Z_b ↘ Spec (.of K)) ⁻¹' {pt} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun _ ↦ Subsingleton.elim _ _
    exact Set.finite_univ_iff.mp
      (hpre ▸ Scheme.Hom.finite_preimage_singleton (Z_b ↘ Spec (.of K)) pt)
  -- Compare `j_Cb.ker` with the iterated hypersurface slice `j_C'` of `shiftedQuadricTuple`.
  let Q' := shiftedQuadricTuple Q Q_last b
  have hQ' (i : Fin (d - 1)) : Q' i ∈ projSpaceGraded K N 2 :=
    Submodule.sub_mem _ (hQ i) (by
      simpa only [zero_add] using SetLike.mul_mem_graded
        ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (isHomogeneous_C _ _)) hQ_last)
  obtain ⟨C', _, j_C', _, _, hker_C', hrange_C'⟩ := exists_iterHypersurfaceSlice i_X Q' hQ'
  have hker_eq : j_Cb.ker = j_C'.ker := by
    let U_out : X.Opens := ⟨(Set.range j_Cb ∪ Set.range j_C')ᶜ,
      (hjCb_cl.isClosedEmbedding.isClosed_range.union
        ‹IsClosedImmersion j_C'›.isClosedEmbedding.isClosed_range).isOpen_compl⟩
    let ι := { U : X.affineOpens //
      (∃ m : Fin (d + 1), (m = 0 ∨ m = Fin.last d) ∧ ∃ l : Fin (N + 1),
        U.1 ≤ i_X ⁻¹ᵁ (Proj.basicOpen (projSpaceGraded K N) (pencilQuadricTuple P.L Q Q_last m) ⊓
          Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l))) ∨ U.1 ≤ U_out }
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun u : ι ↦ u.1) (eq_top_iff.mpr fun z _ ↦ ?_)
      fun u ↦ ?_
    · have hmem_m (m : Fin (d + 1)) (hm : m = 0 ∨ m = Fin.last d)
          (hnm : pencilQuadricTuple P.L Q Q_last m ∉ (i_X z).asHomogeneousIdeal) :
          z ∈ ⨆ u : ι, u.1.1 := by
        obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (show i_X z ∈ ⨆ l : Fin (N + 1),
          Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l) by
            rw [iSup_basicOpen_projSpace_eq_top]; trivial)
        obtain ⟨U, hU, hzU, hle⟩ := exists_isAffineOpen_mem_and_subset
          (U := i_X ⁻¹ᵁ (Proj.basicOpen (projSpaceGraded K N) (pencilQuadricTuple P.L Q Q_last m) ⊓
            Proj.basicOpen (projSpaceGraded K N) (MvPolynomial.X l))) ⟨hnm, hl⟩
        exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, Or.inl ⟨m, hm, l, hle⟩⟩, hzU⟩
      by_cases hm0 : pencilQuadricTuple P.L Q Q_last 0 ∉ (i_X z).asHomogeneousIdeal
      · exact hmem_m 0 (Or.inl rfl) hm0
      · by_cases hmd : pencilQuadricTuple P.L Q Q_last (Fin.last d) ∉ (i_X z).asHomogeneousIdeal
        · exact hmem_m (Fin.last d) (Or.inr rfl) hmd
        · push Not at hm0 hmd
          have hz_out : z ∈ U_out := fun hmem ↦ by
            rcases hmem with ⟨y, rfl⟩ | hC'
            · have hψ_in : P.ψ (j_Cb y) ∈ Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X 0) ⊔
                  Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d)) := by
                have hcov : ℓ_b ⁻¹ᵁ (Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X 0) ⊔
                    Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d))) = ⊤ := by
                  rw [Scheme.Hom.preimage_sup, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
                  have hfix (m : Fin (d + 1)) (hm : m = 0 ∨ m = Fin.last d) :
                      (projSpaceShiftIso K d b).hom ⁻¹ᵁ
                        Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m) =
                        Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m) := by
                    rw [projSpaceShiftIso, Proj.mapIso_hom, Proj.map_preimage_basicOpen,
                      shiftGradedHom_X_fix K b hm]
                  rw [hfix 0 (Or.inl rfl), hfix (Fin.last d) (Or.inr rfl)]
                  have h0_ne : (0 : Fin (d + 1)) ≠ Fin.last d := fun h ↦ by
                    have hv := congrArg Fin.val h; simp at hv; omega
                  rw [coordLineIncl_preimage_basicOpen K d hd1 (MvPolynomial.X 0),
                    coordLineIncl_preimage_basicOpen K d hd1 (MvPolynomial.X (Fin.last d))]
                  simp only [coordLineGradedHom_apply, coordLineAlgHom_X, ↓reduceIte, h0_ne.symm]
                  exact eq_top_iff.mpr fun w _ ↦ by
                    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show w ∈ ⨆ i : Fin 2,
                      Proj.basicOpen _ (projectiveLine.coord K i) by
                        rw [projectiveLine.iSup_basicOpen_coord_eq_top]; trivial)
                    fin_cases i
                    · exact Or.inr hi
                    · exact Or.inl hi
                have hw : ℓ_b (π_Cb y) ∈
                    Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X 0) ⊔
                      Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X (Fin.last d)) :=
                  (SetLike.ext_iff.mp hcov (π_Cb y)).mpr trivial
                rwa [← Scheme.Hom.comp_apply, ← hpb_ℓb.w, Scheme.Hom.comp_apply] at hw
              rcases hψ_in with h0 | hd'
              · exact ((SetLike.ext_iff.mp (P.hψ_pre 0) (j_Cb y)).mp h0) hm0
              · exact ((SetLike.ext_iff.mp (P.hψ_pre (Fin.last d)) (j_Cb y)).mp hd') hmd
            · have hql : Q_last ∈ (i_X z).asHomogeneousIdeal := by
                have hlast_eq : pencilQuadricTuple P.L Q Q_last (Fin.last d) = Q_last := by
                  rw [show (Fin.last d : Fin (d + 1)) = (⟨d - 1, by omega⟩ : Fin d).succ by
                    ext; simp; omega, pencilQuadricTuple_succ,
                    snocQuadricTuple_last _ _ _ (by simp)]
                rwa [← hlast_eq]
              obtain ⟨m, hm⟩ := P.hbp z
              refine hm (Fin.cases hm0 (fun i ↦ ?_) m)
              rw [pencilQuadricTuple_succ]
              by_cases hlt : i.1 < d - 1
              · rw [snocQuadricTuple_lt _ _ _ hlt]
                have hqi := (hrange_C' z).mp hC' ⟨i.1, hlt⟩
                have hadd := (i_X z).asHomogeneousIdeal.toIdeal.add_mem hqi
                  ((i_X z).asHomogeneousIdeal.toIdeal.mul_mem_left (C (b ⟨i.1, hlt⟩)) hql)
                simpa [Q', shiftedQuadricTuple] using hadd
              · rw [snocQuadricTuple_last _ _ _ hlt]; exact hql
          obtain ⟨U, hU, hzU, hle⟩ := exists_isAffineOpen_mem_and_subset hz_out
          exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, Or.inr hle⟩, hzU⟩
    · rcases u.2 with ⟨m, hm, l, hU⟩ | hU_out
      · let U := u.1; let W_m := Proj.basicOpen (projSpaceGraded K d) (MvPolynomial.X m)
        have hWm_aff : IsAffineOpen W_m :=
          Proj.isAffineOpen_basicOpen _ _ (X_mem_projSpaceGraded K d m) one_pos
        have hle_ψ : U.1 ≤ P.ψ ⁻¹ᵁ W_m := by
          rw [P.hψ_pre m]; exact hU.trans (i_X.preimage_mono inf_le_left)
        rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback ℓ_b hpb_ℓb,
          Scheme.IdealSheafData.ideal_comap_of_le _ P.ψ ⟨W_m, hWm_aff⟩ U hle_ψ,
          ker_coordLineIncl_comp_shiftIso_ideal K hd b hm, Ideal.map_span,
          hker_C' l U (hU.trans (i_X.preimage_mono inf_le_right))]
        let _ : Algebra K Γ(X, U.1) :=
          ((X.baseRingToStructurePresheaf K).app (op U.1)).hom.toAlgebra
        let _ : Algebra K Γ(projSpace K d, W_m) :=
          (((projSpace K d).baseRingToStructurePresheaf K).app (op W_m)).hom.toAlgebra
        obtain ⟨unit, hunit⟩ := P.hψ_sec m l U hU
        have hψ_alg (c : K) : (P.ψ.appLE W_m U.1 hle_ψ).hom
            (algebraMap K Γ(projSpace K d, W_m) c) = algebraMap K Γ(X, U.1) c := by
          have h1 : ((projSpace K d).baseRingToStructurePresheaf K).app (op W_m) ≫
              P.ψ.appLE W_m U.1 hle_ψ = (X.baseRingToStructurePresheaf K).app (op U.1) := by
            ext (k : K)
            simp only [Scheme.baseRingToStructurePresheaf_app, CommRingCat.hom_comp,
              RingHom.comp_apply, CommRingCat.hom_ofHom]
            rw [Scheme.Modules.baseRingToGlobalSections_apply K (projSpace K d) k,
              Scheme.Modules.baseRingToGlobalSections_apply K X k]
            have hfac : (projSpace K d ↘ Spec (.of K)).appTop ≫
                (projSpace K d).presheaf.map (Opens.leTop W_m).op ≫ P.ψ.appLE W_m U.1 hle_ψ =
                (X ↘ Spec (.of K)).appTop ≫ X.presheaf.map (Opens.leTop U.1).op := by
              rw [← Category.assoc]
              change (projSpace K d ↘ Spec (.of K)).appLE ⊤ W_m
                  (by rw [Scheme.Hom.preimage_top]; exact le_top) ≫ P.ψ.appLE W_m U.1 hle_ψ =
                (X ↘ Spec (.of K)).appLE ⊤ U.1 (by rw [Scheme.Hom.preimage_top]; exact le_top)
              rw [Scheme.Hom.appLE_comp_appLE]
              exact congrArg (fun f : X ⟶ Spec (.of K) ↦ f.appLE ⊤ U.1
                (by rw [Scheme.Hom.preimage_top]; exact le_top)) P.hψ_over.comp_over
            exact ConcreteCategory.congr_hom hfac ((Scheme.ΓSpecIso (.of K)).inv k)
          exact ConcreteCategory.congr_hom h1 c
        have hgen_mul (i : Fin (d - 1)) :
            (P.ψ.appLE W_m U.1 hle_ψ).hom (projSpaceChartSec K d m ⟨i.1 + 1, by omega⟩ -
              algebraMap K Γ(projSpace K d, W_m) (b i) * projSpaceChartSec K d m (Fin.last d)) *
              (unit : Γ(X, U.1)) =
            chartCoordAlgHom i_X l U.1 (hU.trans (i_X.preimage_mono inf_le_right))
              (TauCeti.dehomogenize l (Q' i)) := by
          rw [map_sub, map_mul, hψ_alg, sub_mul, mul_assoc, hunit ⟨i.1 + 1, by omega⟩,
            hunit (Fin.last d), show pencilQuadricTuple P.L Q Q_last ⟨i.1 + 1, by omega⟩ = Q i by
              rw [show (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) = (⟨i.1, by omega⟩ : Fin d).succ from
                rfl, pencilQuadricTuple_succ, snocQuadricTuple_lt _ _ _ i.2],
            show pencilQuadricTuple P.L Q Q_last (Fin.last d) = Q_last by
              rw [show (Fin.last d : Fin (d + 1)) = (⟨d - 1, by omega⟩ : Fin d).succ by
                ext; simp; omega, pencilQuadricTuple_succ, snocQuadricTuple_last _ _ _ (by simp)],
            show TauCeti.dehomogenize l (Q' i) = TauCeti.dehomogenize l (Q i) -
              MvPolynomial.C (b i) * TauCeti.dehomogenize l Q_last by
              dsimp only [Q', shiftedQuadricTuple]
              rw [map_sub, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
                MvPolynomial.C_eq_algebraMap],
            map_sub, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
        · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rw [← mul_one ((P.ψ.appLE W_m U.1 hle_ψ).hom _), ← unit.mul_inv, ← mul_assoc, hgen_mul i]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
        · rintro _ ⟨i, rfl⟩; dsimp only; rw [← hgen_mul i]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
      · have htop {Y : Scheme.{u}} (j : Y ⟶ X) [IsClosedImmersion j]
            (hdisj : ∀ z ∈ u.1.1, z ∉ Set.range j) : j.ker.ideal u.1 = ⊤ := by
          by_contra hne; obtain ⟨m, hm_max, hle_m⟩ := Ideal.exists_le_maximal _ hne
          have hU_aff : IsAffineOpen u.1.1 := u.1.2
          let z_pt : (u.1.1 : Scheme.{u}) := hU_aff.isoSpec.inv ⟨m, hm_max.isPrime⟩
          have hz_supp : z_pt.1 ∈ (j.ker.support : Set X) := by
            change z_pt.1 ∈ j.ker.support
            rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := u.1) z_pt.2,
              Scheme.mem_zeroLocus_iff]
            exact fun s hs hbas ↦ (hU_aff.mem_basicOpen_iff_notMem_primeIdealOf z_pt s).mp hbas (by
              simpa [IsAffineOpen.primeIdealOf, z_pt, show hU_aff.isoSpec.hom
                (hU_aff.isoSpec.inv ⟨m, hm_max.isPrime⟩) = ⟨m, hm_max.isPrime⟩ by
                  change (hU_aff.isoSpec.inv ≫ hU_aff.isoSpec.hom) _ = _; rw [Iso.inv_hom_id]; rfl]
                using hle_m hs)
          rw [Scheme.Hom.support_ker,
            ‹IsClosedImmersion j›.isClosedEmbedding.isClosed_range.closure_eq] at hz_supp
          exact hdisj z_pt.1 z_pt.2 hz_supp
        rw [htop j_Cb (fun z hz hmem ↦ hU_out hz (Or.inl hmem)),
          htop j_C' (fun z hz hmem ↦ hU_out hz (Or.inr hmem))]
  refine ⟨⟨C_b, inferInstance, j_Cb_𝒞, IsPullback.of_hasPullback p₀ ev_b, j_Cb, hjCb_cl, hjCb_over,
    rfl, hCb_sm1, hCb_prop, fun l U hU ↦ hker_eq ▸ hker_C' l U hU, fun z ↦ ?_,
    Z_b, inferInstance, j_Zb, j_ZbC, hjZb_cl, hjZb_over, hpb_Zb, j_Zb_𝒵, rfl,
    IsPullback.of_hasPullback (j_Z0 ≫ p₀) ev_b, hZb_sm0, hZb_fin⟩⟩
  rw [← hjCb_cl.isClosedEmbedding.isClosed_range.closure_eq, ← Scheme.Hom.support_ker, hker_eq,
    Scheme.Hom.support_ker, ‹IsClosedImmersion j_C'›.isClosedEmbedding.isClosed_range.closure_eq]
  exact hrange_C' z

end ShiftedFiberExtraction

end PaperLib.AlgebraicGeometry.Cohomology.Etale
