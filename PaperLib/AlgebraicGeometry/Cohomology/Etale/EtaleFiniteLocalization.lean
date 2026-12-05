/- Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.LerayComparison.SliceLocalization
public import PaperLib.AlgebraicGeometry.EtaleCohomology.TopologicalInvariance
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Types.Filtered
import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.Lift
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal
import TauCeti.RingTheory.StrictHenselization.SmallModel
/-! # Strict-Local Stalks for Higher Direct Images and Small-Étale Localization Helpers
Proves SGA 4 VII §5.8 / VIII §5.2 (`higherDirectImageStalkIsoStrictLocal`) for qcqs morphisms, plus
small-étale gluing, étale neighbourhoods, rigidity, and injective pullback (standard Lean axioms).
References: SGA 4 Tome 2 Exposés VII–VIII (LNM 270, 1972); Milne, *Étale Cohomology* (1980). -/
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Set TauCeti.StrictHenselization
open PaperLib.EtaleCohomology PaperLib.AlgebraicGeometry.Cohomology
open Category (assoc id_comp comp_id)
open Iso (hom_inv_id inv_hom_id inv_hom_id_assoc hom_inv_id_assoc hom_inv_id_app
  inv_hom_id_app hom_inv_id_app_assoc inv_hom_id_app_assoc)
open TauCeti.CategoryTheory (cechComplexFunctor_map_f_π
  exactAt_cechComplexFunctor_obj_of_injective)
open scoped AlgebraicGeometry.Scheme PaperLib.AlgebraicGeometry.Cohomology
universe u v
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private local instance (X : Scheme.{u}) : HasExt.{u} (EtSh.{u} X) := inferInstance

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtalePullback AddCommGrpCat.{u} f

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtalePushforward f AddCommGrpCat.{u}

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleAdjunction AddCommGrpCat.{u} f

private abbrev sbc {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange

private abbrev sbcP {X Y : Scheme.{u}} (f : X ⟶ Y) := smallEtaleBaseChangeProj f

private abbrev bC := @smallEtalePullbackComp.{u}

private abbrev bE := @smallEtalePullbackEq.{u}

private abbrev pC := @smallEtalePushforwardComp.{u}

private abbrev pE := @smallEtalePushforwardEq.{u}

private abbrev bcC := @smallEtaleBaseChangeComp.{u}

private abbrev bcE := @smallEtaleBaseChangeEq.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev cbc := @coneBaseChangeIso.{u}

private abbrev uZ (G : AddCommGrpCat.{u}) := AddCommGrpCat.uliftZMultiplesAddEquiv G

private abbrev etFgt (X : Scheme.{u}) := Scheme.Etale.forget X ⋙ Over.forget X

private abbrev UL (m : ℕ) := ULift.{u} (Fin m)

private abbrev qcs (X : Scheme.{u}) := CompactSpace X ∧ QuasiSeparatedSpace X

private lemma shMap {X : Scheme.{u}} (F : EtSh X) {U V W : X.Etale} (f : U ⟶ V) (g : V ⟶ W) (s) :
  F.obj.map f.op (F.obj.map g.op s) = F.obj.map (f ≫ g).op s := by
  rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply]

private abbrev ccA := @ConcreteCategory.comp_apply

private abbrev ccB := @ConcreteCategory.bijective_of_isIso

private abbrev oMk := @MorphismProperty.Over.homMk

private abbrev pbI := @smallEtaleBaseChangeIsoPullback.{u}

private abbrev tBC := @isTerminalBaseChangeTop.{u}

private abbrev tET := @isTerminalEtaleTop.{u}

private abbrev eT := @etaleTop.{u}

private abbrev crH := @CommRingCat.ofHom.{u}

private abbrev etMk := @Scheme.Etale.mk.{u}

private abbrev eSM := @equivSmallModel.{u}

private abbrev isQQ := @isQCQSEtale_iff.{u}

private abbrev pU {A B} (f : A ⟶ B) (G : EtSh B) (U) := ((eA f).unit.app G).hom.app (op U)

private abbrev pψ {A B C} (f : A ⟶ B) (g : B ⟶ C) {k : A ⟶ C} (h : f ≫ g = k) (G : EtSh C) :=
  (bC f g).inv.app G ≫ (bE h).hom.app G

private lemma shNat {X : Scheme.{u}} {F G : EtSh X} (η : F ⟶ G) {A B : X.Etale} (φ : A ⟶ B) (x) :
  η.hom.app (op A) (F.obj.map φ.op x) = G.obj.map φ.op (η.hom.app (op B) x) :=
  (ccA _ _ x).symm.trans <| (cH (η.hom.naturality φ.op) x).trans (ccA _ _ x)

private lemma pUNat {A B : Scheme.{u}} (f : A ⟶ B) {F G : EtSh B} (η : F ⟶ G) (U : B.Etale) (x) :
  pU f G U (η.hom.app (op U) x) = ((eB f).map η).hom.app (op ((sbc f).obj U)) (pU f F U x) :=
  (ccA _ _ x).symm.trans <| (cH (cA (fun τ : F ⟶ _ ↦ τ.hom.app (op U))
    ((eA f).unit.naturality η)) x).trans (ccA _ _ x)

private lemma shComp {X : Scheme.{u}} {F G H : EtSh X} {α : F ⟶ G} {β : G ⟶ H} {γ : F ⟶ H}
  (h : α ≫ β = γ) (U : X.Etale) (x) : β.hom.app (op U) (α.hom.app (op U) x) = γ.hom.app (op U) x :=
  (ccA _ _ x).symm.trans (cH (cA (fun τ : F ⟶ H ↦ τ.hom.app (op U)) h) x)

private lemma pbI_inv_fst {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}} (u : T ⟶
  pullback f V.hom) : (u ≫ (pbI f V).inv) ≫ ((sbc f).obj V).hom = u ≫ pullback.fst f V.hom := by
  rw [assoc, ← smallEtaleBaseChangeIsoPullback_hom_fst f V, inv_hom_id_assoc]

private lemma pbI_inv_snd {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}} (u : T ⟶
  pullback f V.hom) : (u ≫ (pbI f V).inv) ≫ sbcP f V = u ≫ pullback.snd f V.hom := by
  dsimp only [sbcP]; rw [assoc, ← smallEtaleBaseChangeIsoPullback_hom_snd f V, inv_hom_id_assoc]

private lemma etIsoHI {X : Scheme.{u}} {A B : X.Etale} (e : A ≅ B) : e.hom.left ≫ e.inv.left = 𝟙
  A.left := cA CommaMorphism.left ((Scheme.Etale.forget X).congr_map e.hom_inv_id)

private lemma etIsoHI_app {X : Scheme.{u}} {A B : X.Etale} (e : A ≅ B) (x) : e.inv.left (e.hom.left
  x) = x := (Scheme.Hom.comp_apply e.hom.left e.inv.left x).symm.trans (cA (fun φ : A.left ⟶ A.left
  ↦ φ x) (etIsoHI e))

private lemma unit_nat {X Y : Scheme.{u}} (f : X ⟶ Y) (G : EtSh Y) {A B : Y.Etale} (φ : A ⟶ B) (s :
  G.obj.obj (op B)) : ((eB f).obj G).obj.map ((sbc f).map φ).op (((eA f).unit.app G).hom.app (op B)
  s) = ((eA f).unit.app G).hom.app (op A) (G.obj.map φ.op s) := (ccA _ _ _).symm.trans <| (cH (((eA
  f).unit.app G).hom.naturality φ.op) s).symm.trans (ccA _ _ _)

private lemma sbc_double_ext {W X Y : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) {U : Y.Etale} {A :
  W.Etale} {a b : A ⟶ (sbc f).obj ((sbc g).obj U)} (h : a.left ≫ sbcP f _ ≫ sbcP g U = b.left ≫ sbcP
  f _ ≫ sbcP g U) : a = b := smallEtaleBaseChange_hom_ext f <| smallEtaleBaseChange_scheme_hom_ext g
  U (by simpa only [assoc] using h) <| by
    have hw (γ : A ⟶ (sbc f).obj ((sbc g).obj U)) : (γ.left ≫ sbcP f _) ≫ ((sbc g).obj U).hom =
      A.hom ≫ f := by
      rw [assoc, smallEtaleBaseChangeProj_comp_hom, ← assoc, MorphismProperty.Over.w γ]
    exact (hw a).trans (hw b).symm

@[reassoc] private lemma bcC_inv_proj {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Etale) :
  ((bcC f g).inv.app U).left ≫ sbcP (f ≫ g) U = sbcP f ((sbc g).obj U) ≫ sbcP g U := by
  dsimp only [sbcP]; have hih : ((bcC f g).inv.app U).left ≫ ((bcC f g).hom.app U).left = 𝟙 _ := cA
    CommaMorphism.left ((Scheme.Etale.forget X).congr_map ((bcC f g).inv_hom_id_app U)); rw [←
    smallEtaleBaseChangeComp_hom_proj f g U, ← assoc, ← assoc, hih, id_comp]

@[reassoc] private lemma bcE_hom_proj {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (U : Y.Etale)
  : ((bcE h).hom.app U).left ≫ sbcP f₂ U = sbcP f₁ U := smallEtaleBaseChangeEq_hom_proj h U

private lemma piAb_ext {ι : Type u} (F : ι → Ab) {x y : ToType (∏ᶜ F)} (h : ∀ i, Pi.π F i x = Pi.π F
  i y) : x = y := (uZ _).symm.injective <| Pi.hom_ext _ _ fun i ↦ (uZ _).injective <| (ccA ((uZ (∏ᶜ
  F)).symm x) (Pi.π F i) (ULift.up (1 : ℤ))).trans <| (cA (Pi.π F i) ((uZ _).apply_symm_apply
  x)).trans <| (h i).trans <| (cA (Pi.π F i) ((uZ _).apply_symm_apply y)).symm.trans (ccA ((uZ (∏ᶜ
  F)).symm y) (Pi.π F i) (ULift.up (1 : ℤ))).symm

private lemma shFor_fin {X : Scheme.{u}} (G : EtSh X) {U : X.Etale} {m : ℕ} (V : Fin m → X.Etale) (f
  : ∀ a, V a ⟶ U) (hcov : ⋃ a, Set.range (f a).left = Set.univ) : Presieve.IsSheafFor (G.obj ⋙
  forget Ab) (Presieve.ofArrows V f) := (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff
  (Presieve.ofArrows V f) G.obj).mpr fun E ↦ (Presieve.isSheafFor_iff_generate _).2 (G.property
  E.unop _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr hcov))

/-- Separation for small-étale sheaves along a finite jointly surjective étale cover. -/
theorem sh_sep_smallEtale {X : Scheme.{u}} (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U :
  X.Etale} {m : ℕ} (V : Fin m → X.Etale) (f : ∀ a, V a ⟶ U) (hcov : ⋃ a, Set.range (f a).left =
  Set.univ) {x : G.obj.obj (op U)} (hx : ∀ a, G.obj.map (f a).op x = 0) : x = 0 := by
  obtain ⟨_, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff (G.obj ⋙ forget Ab) f).mp (shFor_fin G V f
    hcov) (fun _ ↦ (0 : G.obj.obj (op (V _)))) (fun _ _ _ _ _ _ ↦ (map_zero (G.obj.map _).hom).trans
    (map_zero (G.obj.map _).hom).symm); exact (huniq x hx).trans (huniq 0 fun a ↦ map_zero
    (G.obj.map (f a).op).hom).symm

/-- Gluing for small-étale sheaves along a finite jointly surjective étale cover. -/
theorem sh_glue_smallEtale {X : Scheme.{u}} (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
  {U : X.Etale} {m : ℕ} (V : Fin m → X.Etale) (f : ∀ a, V a ⟶ U)
  (hcov : ⋃ a, Set.range (f a).left = Set.univ) (x : ∀ a, G.obj.obj (op (V a)))
  (hx : ∀ a b, G.obj.map (pullback.fst (f a) (f b)).op (x a) = G.obj.map (pullback.snd (f a)
  (f b)).op (x b)) : ∃ s : G.obj.obj (op U), ∀ a, G.obj.map (f a).op s = x a :=
  let ⟨s, hs, _⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks (G.obj ⋙ forget Ab) f).mp (shFor_fin G
    V f hcov) x hx; ⟨s, hs⟩

/-! ### Section 1: Small-Étale Neighbourhood and Slice Pullback Helpers -/

/-- A geometric point of `V : Y.Etale` over `Spec R ⟶ Y` factors through an affine étale chart. -/
theorem exists_affineEtale_nbhd {Y : Scheme.{u}} {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
  (ι : Spec (.of R) ⟶ Y) (V : Y.Etale) (v : Spec (.of Ω) ⟶ V.left) (hv : v ≫
  V.hom = Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι) : ∃ (B : Type u) (_ : CommRing B) (_ :
  Algebra R B) (_ : Algebra.Etale R B) (pt : B →ₐ[R] Ω) (m : Spec (.of B) ⟶ V.left), m ≫ V.hom =
  Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ ι ∧ Spec.map (CommRingCat.ofHom pt.toRingHom) ≫ m
  = v := by
  let P := pullback V.hom ι; let vP : Spec (.of Ω) ⟶ P := pullback.lift v (Spec.map (crH (algebraMap
    R Ω))) hv; let cov := P.affineOpenCover; let idx := cov.idx (vP default); let B : Type u :=
    cov.X idx; let ιW : Spec (.of B) ⟶ P := cov.f idx; let gB : CommRingCat.of R ⟶ CommRingCat.of B
    := (Scheme.Spec.preimage (ιW ≫ pullback.snd V.hom ι)).unop; have hgB : Spec.map gB = ιW ≫
    pullback.snd V.hom ι := Scheme.Spec.map_preimage _; let : Algebra R B := gB.hom.toAlgebra; have
    hEt_gB : Etale (Spec.map gB) := (by rw [hgB]; infer_instance); have : Algebra.Etale R B :=
    (RingHom.etale_algebraMap (R := R) (S := B)).mp ((HasRingHomProperty.Spec_iff).mp hEt_gB)
  have hsub : Set.range vP ⊆ Set.range ιW := fun _ ⟨x, hx⟩ ↦
    hx ▸ Subsingleton.elim x default ▸ cov.covers (vP default)
  let vB := IsOpenImmersion.lift ιW vP hsub; let ψ := (Scheme.Spec.preimage vB).unop; have hψ :
    Spec.map ψ = vB := Scheme.Spec.map_preimage _; have hvB := IsOpenImmersion.lift_fac ιW vP hsub
  have hcomm : gB ≫ ψ = crH (algebraMap R Ω) := Quiver.Hom.op_inj <| Scheme.Spec.map_injective <| by
      rw [op_comp, Scheme.Spec.map_comp]; change Spec.map ψ ≫ Spec.map gB = _; rw [hψ, hgB, ← assoc,
        hvB, pullback.lift_snd]; rfl
  refine ⟨B, inferInstance, inferInstance, inferInstance, { ψ.hom with commutes' r := cH hcomm r },
    ιW ≫ pullback.fst V.hom ι, by rw [assoc, pullback.condition, ← assoc ιW, ← hgB]; rfl, ?_⟩
  rw [← assoc]; change Spec.map ψ ≫ ιW ≫ pullback.fst V.hom ι = v; rw [hψ, ← assoc, hvB,
    pullback.lift_fst]

/-- Maps from `Spec A` (`A` local) to an étale `Y`-scheme agreeing over `Y` and at `m_A` agree. -/
theorem eq_of_etale_localRing_closedPoint {A : Type u} [CommRing A] [IsLocalRing A] {Y V :
  Scheme.{u}} (v : V ⟶ Y) [Etale v] {Ω : Type u} [Field Ω] (t : Spec (.of Ω) ⟶ Spec (.of A)) (ht : t
  default = IsLocalRing.closedPoint A) {σ₁ σ₂ : Spec (.of A) ⟶ V} (h₁ : σ₁ ≫ v = σ₂ ≫ v) (hteq : t ≫
  σ₁ = t ≫ σ₂) : σ₁ = σ₂ := by
  let diag := pullback.diagonal v; have : IsOpenImmersion diag :=
    AlgebraicGeometry.FormallyUnramified.isOpenImmersion_diagonal v; let p12 := pullback.lift σ₁ σ₂
    h₁; let e := pullback.fst p12 diag; have he_open : IsOpenImmersion e := inferInstance; have hmem
    : IsLocalRing.closedPoint A ∈ Set.range e := ⟨(pullback.lift t (t ≫ σ₁)
    (by apply pullback.hom_ext <;> simp [p12, diag, hteq])) default, ht ▸ cA (fun φ : Spec (.of Ω) ⟶
    Spec (.of A) ↦ φ default) (pullback.lift_fst _ _ _)⟩
  have hrange : Set.range e = Set.univ := Set.eq_univ_iff_forall.mpr fun q ↦ by
    obtain ⟨U, ⟨_, ⟨f, rfl⟩, rfl⟩, hqf, hsub⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hmem he_open.isOpen_range; refine
      hsub fun hmemq ↦ q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
    obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hqf
    simpa using q.asIdeal.mul_mem_right (↑u⁻¹ : A) hmemq
  let sec := IsOpenImmersion.lift e (𝟙 (Spec (.of A))) (by rw [hrange]; exact Set.subset_univ _);
    have hsec : sec ≫ e = 𝟙 (Spec (.of A)) := IsOpenImmersion.lift_fac ..
  have hfst : sec ≫ e ≫ σ₁ = sec ≫ pullback.snd p12 diag := by
    simpa only [assoc, p12, diag, pullback.lift_fst, pullback.diagonal_fst, comp_id] using cA (sec ≫
      · ≫ pullback.fst v v) (pullback.condition (f := p12) (g := diag))
  have hsnd : sec ≫ e ≫ σ₂ = sec ≫ pullback.snd p12 diag := by
    simpa only [assoc, p12, diag, pullback.lift_snd, pullback.diagonal_snd, comp_id] using cA (sec ≫
      · ≫ pullback.snd v v) (pullback.condition (f := p12) (g := diag))
  have h := hfst.trans hsnd.symm; rwa [← assoc, hsec, id_comp, ← assoc, hsec, id_comp] at h

/-! ### Section 2: Small-Étale Slice Localization and Injective Pullback -/

private def sbcForgetIsoFromPb {X Y : Scheme.{u}} (f : X ⟶ Y) : sbc f ⋙ Scheme.Etale.forget X ≅
  Scheme.Etale.forget Y ⋙ CategoryTheory.Over.pullback f := by
  have hP (W : Y.Etale) : ((pbI f W).hom ≫ (pullbackSymmetry f W.hom).hom) ≫ pullback.fst W.hom f =
    sbcP f W := (assoc ..).trans <| (cA (_ ≫ ·) (pullbackSymmetry_hom_comp_fst ..)).trans
    (smallEtaleBaseChangeIsoPullback_hom_snd f W)
  have hW (W : Y.Etale) : ((pbI f W).hom ≫ (pullbackSymmetry f W.hom).hom) ≫ pullback.snd W.hom f =
    ((sbc f).obj W).hom := (assoc ..).trans <| (cA (_ ≫ ·) (pullbackSymmetry_hom_comp_snd ..)).trans
    (smallEtaleBaseChangeIsoPullback_hom_fst f W)
  refine NatIso.ofComponents (fun U ↦ Over.isoMk (pbI f U ≪≫ pullbackSymmetry f U.hom) (hW U)) fun
    {U V} φ ↦ Over.OverMorphism.ext <| pullback.hom_ext ?_ ?_
  · exact (assoc ..).trans <| (cA (_ ≫ ·) (hP V)).trans <| (smallEtaleBaseChange_map_proj f φ).trans
    <| (cA (· ≫ φ.left) (hP U).symm).trans <| (assoc ..).trans <| (cA (_ ≫ ·) (pullback.lift_fst
    ..).symm).trans (assoc ..).symm
  · exact (assoc ..).trans <| (cA (_ ≫ ·) (hW V)).trans <| (MorphismProperty.Over.w ((sbc f).map
    φ)).trans <| (hW U).symm.trans <| (cA (_ ≫ ·) ((pullback.lift_snd ..).trans (comp_id
    _)).symm).trans (assoc ..).symm

private def slLA {X : Scheme.{u}} (U : X.Etale) : X.etaleLocalizationFunctor U ⋙
  CategoryTheory.Over.forget U ⊣ sbc U.hom := (CategoryTheory.Over.mapPullbackAdj
  U.hom).restrictFullyFaithful (Scheme.Etale.forgetFullyFaithful U.left)
  (Scheme.Etale.forgetFullyFaithful X) (Iso.refl _) (sbcForgetIsoFromPb U.hom).symm

private lemma slLAc {X : Scheme.{u}} (U V : X.Etale) :
    ((slLA U).counit.app V).left = sbcP U.hom V := by
  change (((sbcForgetIsoFromPb U.hom).hom.app V).left ≫ pullback.fst V.hom U.hom) ≫ 𝟙 _ = _
  rw [comp_id]; exact (assoc ..).trans <| (cA (_ ≫ ·) (pullbackSymmetry_hom_comp_fst ..)).trans
    (smallEtaleBaseChangeIsoPullback_hom_snd U.hom V)

private lemma sliceRestrict_sheafToPresheaf_eq {X : Scheme.{u}} (U : X.Etale) :
  smallEtaleSliceRestrict X U Ab ⋙ sheafToPresheaf U.left.smallEtaleTopology Ab = sheafToPresheaf
  X.smallEtaleTopology Ab ⋙ (Functor.whiskeringLeft U.left.Etaleᵒᵖ X.Etaleᵒᵖ Ab).obj
  (X.etaleLocalizationFunctor U ⋙ CategoryTheory.Over.forget U).op := by
  rw [smallEtaleSliceRestrict_def, X.etaleSliceSheafEquiv_def, Functor.assoc]; change
    X.smallEtaleTopology.overPullback Ab U ⋙ (sheafToPresheaf _ Ab ⋙ (Functor.whiskeringLeft _ _
    Ab).obj (X.etaleLocalizationEquiv U).functor.op) = _; rw [X.etaleLocalizationEquiv_functor]; rfl

private def slRA {X : Scheme.{u}} (U : X.Etale) : smallEtaleSliceRestrict X U Ab ⊣ eF U.hom :=
  have : (sbc U.hom).IsContinuous X.smallEtaleTopology U.left.smallEtaleTopology :=
    Scheme.Hom.instIsContinuousSmallEtaleBaseChangeEtale U.hom; ((slLA U).op.whiskerLeft
    Ab).restrictFullyFaithful (fullyFaithfulSheafToPresheaf X.smallEtaleTopology Ab)
    (fullyFaithfulSheafToPresheaf U.left.smallEtaleTopology Ab) (eqToIso
    (sliceRestrict_sheafToPresheaf_eq U).symm) ((sbc
    U.hom).sheafPushforwardContinuousCompSheafToPresheafIso Ab X.smallEtaleTopology
    U.left.smallEtaleTopology).symm

private lemma slRAu {X : Scheme.{u}} (U : X.Etale) (G : EtSh X) (V : X.Etale) : ((slRA U).unit.app
  G).hom.app (op V) = G.obj.map ((slLA U).counit.app V).op ≫ eqToHom
  (smallEtaleSliceRestrict_obj_obj X U G (op ((sbc U.hom).obj V))).symm := by
  let hE := eqToIso (sliceRestrict_sheafToPresheaf_eq U).symm
  have h1 : (((slRA U).unit.app G).hom : G.obj ⟶ _) = ((slLA U).op.whiskerLeft Ab).unit.app G.obj ≫
    ((Functor.whiskeringLeft _ _ Ab).obj (sbc U.hom).op).map (hE.hom.app G) := by
    change ((Adjunction.whiskerLeft Ab (slLA U).op).homEquiv G.obj _) (hE.hom.app G ≫ 𝟙 _) ≫ 𝟙 _ =
      _; rw [comp_id, comp_id, Adjunction.homEquiv_apply]; rfl
  exact (cA (fun η : G.obj ⟶ _ ↦ η.app (op V)) h1).trans (by
    change G.obj.map ((slLA U).counit.app V).op ≫ (hE.hom.app G).app (op ((sbc U.hom).obj V)) = _
    congr 1; simp only [hE, eqToIso.hom, eqToHom_app])

/-- Canonical iso between `smallEtaleSliceRestrict X U` and `U.hom.smallEtalePullback`. -/
def smallEtaleSliceRestrictIsoPullback {X : Scheme.{u}} (U : X.Etale) : smallEtaleSliceRestrict X U
  AddCommGrpCat.{u} ≅ U.hom.smallEtalePullback AddCommGrpCat.{u} := (slRA U).leftAdjointUniq
  (U.hom.smallEtaleAdjunction Ab)

private lemma preservesMonos_of_equiv {C D : Type*} [Category* C] [Category* D] (e : C ≌ D) :
  e.functor.PreservesMonomorphisms := ⟨fun {A B} g _ ↦ ⟨fun {Z} u v h ↦ by
    apply e.inverse.map_injective; have hn : e.inverse.map (e.functor.map g) ≫ e.unitIso.inv.app B =
      e.unitIso.inv.app A ≫ g := e.unitIso.inv.naturality g; have h2 := congrArg (· ≫
      e.unitIso.inv.app B) (congrArg e.inverse.map h); simp only [Functor.map_comp, assoc, hn] at h2
    exact (cancel_mono (e.unitIso.inv.app A)).mp ((cancel_mono g).mp (by simpa [assoc] using h2))⟩⟩

/-- For any étale morphism `f : X ⟶ Y`, small-étale pullback `f^*` preserves injectives. -/
theorem injective_smallEtalePullback_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (I : Sheaf
  Y.smallEtaleTopology AddCommGrpCat.{u}) [Injective I] : Injective ((f.smallEtalePullback
  AddCommGrpCat.{u}).obj I) := by
  let U : Y.Etale := etMk f; have hAdj := (CategoryTheory.Over.forget U).sheafAdjunctionContinuous
    Ab (Y.smallEtaleTopology.over U) Y.smallEtaleTopology; have : Injective
    ((Y.smallEtaleTopology.overPullback Ab U).obj I) := hAdj.map_injective I inferInstance; have :
    (Y.etaleSliceSheafEquiv U Ab).functor.PreservesMonomorphisms := preservesMonos_of_equiv
    (Y.etaleSliceSheafEquiv U Ab); have hSl : Injective ((smallEtaleSliceRestrict Y U Ab).obj I) :=
    (Y.etaleSliceSheafEquiv U Ab).toAdjunction.map_injective _ inferInstance; change Injective
    ((U.hom.smallEtalePullback Ab).obj I); exact Injective.of_iso
    ((smallEtaleSliceRestrictIsoPullback U).app I) hSl

/-! ### Section 3: Strict-Local Stalk Formula for Higher Direct Images -/

private lemma exUniqSL {Y : Scheme.{u}} {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω] (ι :
  Spec (.of R) ⟶ Y) (V : Y.Etale) (v : Spec (.of Ω) ⟶ V.left) (hv : v ≫ V.hom =
  Spec.map (crH (algebraMap R Ω)) ≫ ι) : ∃! σ : Spec (.of (algebra R Ω)) ⟶ V.left, σ ≫ V.hom =
  Spec.map (crH (algebraMap R (algebra R Ω))) ≫ ι ∧ Spec.map (crH (toTarget R Ω).toRingHom) ≫ σ = v
  := by
  let Rsh := algebra R Ω; let t := Spec.map (crH (toTarget R Ω).toRingHom)
  have ht_pt : t default = IsLocalRing.closedPoint Rsh := PrimeSpectrum.ext <| by
    change Ideal.comap (toTarget R Ω).toRingHom ⊥ = IsLocalRing.maximalIdeal Rsh; rw [←
      RingHom.ker_eq_comap_bot]; exact ker_toTarget_eq_maximalIdeal R Ω
  obtain ⟨B, _, _, _, pt, m, hm_w, hm_v⟩ := exists_affineEtale_nbhd ι V v hv; obtain ⟨hAlg, hhAlg⟩
    := (toTarget_comp_bijective R Ω B).2 pt; let σ : Spec (.of Rsh) ⟶ V.left := Spec.map (crH
    hAlg.toRingHom) ≫ m
  have hσ_w : σ ≫ V.hom = Spec.map (crH (algebraMap R Rsh)) ≫ ι := by
    rw [assoc, hm_w, ← assoc, ← Spec.map_comp]; congr 1; apply cA Spec.map; ext r; exact
      hAlg.commutes r
  have hσ_t : t ≫ σ = v := by
    rw [← assoc, ← Spec.map_comp, ← hm_v]; congr 1; apply cA Spec.map; ext b; exact
      DFunLike.congr_fun hhAlg b
  exact ⟨σ, ⟨hσ_w, hσ_t⟩, fun σ' ⟨h1, h2⟩ ↦ eq_of_etale_localRing_closedPoint V.hom t ht_pt
    (h1.trans hσ_w.symm) (h2.trans hσ_t.symm)⟩

private def slBaseD (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω] : (SmallModel
  (Neighbourhood R Ω))ᵒᵖ ⥤ Scheme.{u} := (diagram R Ω ⋙ forget₂ (CommAlgCat.{u} R)
  CommRingCat.{u}).op ⋙ Scheme.Spec

private def slBaseC (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω] : Cone (slBaseD R Ω) :=
  ⟨Spec (.of (algebra R Ω)), ⟨fun i ↦ Spec.map (crH (stage R Ω ((eSM (Neighbourhood
    R Ω)).inverse.obj i.unop)).toRingHom), fun {i j} f ↦ by
      dsimp [slBaseD]; rw [id_comp, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext b
      exact (stage_hom_apply R Ω ((eSM _).inverse.map f.unop) b).symm⟩⟩

private def slBaseL (R Ω : Type u) [CommRing R] [CommRing Ω] [Algebra R Ω] : IsLimit (slBaseC R Ω)
    := by
  let J := SmallModel (Neighbourhood R Ω); have : IsFiltered J := IsFiltered.of_equivalence (eSM
    (Neighbourhood R Ω)); have : PreservesColimitsOfShape J (forget₂ (CommAlgCat.{u} R)
    CommRingCat.{u} ⋙ forget CommRingCat.{u}) := preservesColimitsOfShape_of_natIso (eqToIso
    HasForget₂.forget_comp).symm; have : PreservesColimitsOfShape J (forget₂ (CommAlgCat.{u} R)
    CommRingCat.{u}) := preservesColimitsOfShape_of_reflects_of_preserves _ (forget
    CommRingCat.{u}); let hcSpec := isLimitOfPreserves Scheme.Spec (isColimitOfPreserves (forget₂
    (CommAlgCat.{u} R) CommRingCat.{u}) (colimit.isColimit (diagram R Ω))).op; let eApex :=
    Scheme.Spec.mapIso ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).mapIso
    (algebraIsoColimitDiagram R Ω)).op; refine IsLimit.ofIsoLimit hcSpec (Cone.ext eApex fun i ↦
    ?_); dsimp [slBaseC, eApex]; symm; rw [← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext; ext
    b; exact (cA (algebraIsoColimitDiagram R Ω).hom.hom (DFunLike.congr_fun
    (algebraIsoColimitDiagram_inv_comp_ι R Ω i.unop) b).symm).trans (cH (algebraIsoColimitDiagram R
    Ω).inv_hom_id _)

private abbrev sB := @slBaseD.{u}

private abbrev sC := @slBaseC.{u}
section PullbackFilteredLimit
private lemma cHE_app {C D E : Type*} [Category* C] [Category* D] [Category* E] {F₁ : C ⥤ D} {G₁ : D
  ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D} (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) {X : C} {Y : E} (f : F₂.obj
  (F₁.obj X) ⟶ Y) : (adj₁.comp adj₂).homEquiv X Y f = adj₁.homEquiv X (G₂.obj Y) (adj₂.homEquiv
  (F₁.obj X) Y f) := by
  simp [Adjunction.homEquiv_apply, Adjunction.comp]

private lemma pEr {X Y : Scheme.{u}} (f : X ⟶ Y) (F : EtSh X) : (pE (rfl : f = f)).hom.app F = 𝟙 _
  := by
  rw [← cancel_mono ((pE (rfl : f = f)).hom.app F), id_comp]; exact
    (smallEtalePushforwardEq_hom_trans rfl rfl F).symm

private lemma bEr {X Y : Scheme.{u}} (f : X ⟶ Y) (F : EtSh Y) : (bE (rfl : f = f)).hom.app F = 𝟙 _
  := ((eA f).homEquiv _ _).injective <| by
  rw [← comp_id ((bE (rfl : f = f)).hom.app F), smallEtaleAdj_homEquiv_pullbackEq rfl,
    smallEtalePushforwardEq_inv_eq_symm, pEr, comp_id]

private lemma pfi_coh_comp {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : W ⟶ Y) (c : W ⟶ Z) (f : X ⟶ Y) (g
  : Y ⟶ Z) (fg : X ⟶ Z) (hfg : fg = f ≫ g) (hf : a ≫ f = b) (hg : b ≫ g = c) (hp : a ≫ fg = c) (F :
  EtSh W) : (pE hp.symm).hom.app F ≫ (pC a fg).hom.app F = (pE hg.symm).hom.app F ≫ (pC b g).hom.app
  F ≫ (eF g).map ((pE hf.symm).hom.app F ≫ (pC a f).hom.app F) ≫ (pC f g).inv.app _ ≫ (pE
  hfg.symm).hom.app _ := by
  have h := cA (fun α ↦ (pE hg.symm).hom.app F ≫ (pC b g).hom.app F ≫ (eF g).map ((pE
    hf.symm).hom.app F ≫ (pC a f).hom.app F) ≫ α ≫ (pE hp.symm).hom.app F ≫ (pC a fg).hom.app F)
    (smallEtalePushforward_coherence_comp a b c f g fg hfg hf hg hp F); simp only [assoc,
    inv_hom_id_app_assoc, inv_hom_id_app] at h; have hL : ((pE hf.symm).hom.app F ≫ (pC a f).hom.app
    F) ≫ (pC a f).inv.app F ≫ (pE hf.symm).inv.app F = 𝟙 _ :=
    (by rw [assoc, hom_inv_id_app_assoc, hom_inv_id_app]); rw [← (eF g).map_comp_assoc, hL, (eF
    g).map_id, id_comp, hom_inv_id_app_assoc, hom_inv_id_app_assoc] at h; exact h.symm

private lemma pb_coh_inv {W X Y Z : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (p : Y ⟶ Z) {fg : W ⟶ Y}
  (hfg : f ≫ g = fg) {gp : X ⟶ Z} (hgp : g ≫ p = gp) {fgp : W ⟶ Z} (h1 : fg ≫ p = fgp) (h2 : f ≫ gp
  = fgp) (F : EtSh Z) : (eB f).map ((bC g p).inv.app F ≫ (bE hgp).hom.app F) ≫ (bC f gp).inv.app F ≫
  (bE h2).hom.app F = (bC f g).inv.app ((eB p).obj F) ≫ (bE hfg).hom.app ((eB p).obj F) ≫ (bC fg
  p).inv.app F ≫ (bE h1).hom.app F := by
  subst hfg hgp h1; let Fp := (eB p).obj F; let G := (eB ((f ≫ g) ≫ p)).obj F; simp only [bEr,
    id_comp, comp_id]; rw [← cancel_epi ((eB f).map ((bC g p).hom.app F)), ← (eB f).map_comp_assoc,
    hom_inv_id_app, (eB f).map_id, id_comp, ← cancel_epi ((bC f (g ≫ p)).hom.app F),
    hom_inv_id_app_assoc]; apply ((eA (f ≫ g ≫ p)).homEquiv F G).injective
  have hFG : ((eA g).comp (eA f)).homEquiv Fp G ((bC f g).inv.app Fp ≫ (bC (f ≫ g) p).inv.app F) =
    (eA (f ≫ g)).homEquiv Fp G ((bC (f ≫ g) p).inv.app F) ≫ (pC f g).hom.app G := by
    rw [show (pC f g).hom.app G = ((pC f g).app G).hom from rfl, ← Iso.comp_inv_eq]; exact
      (smallEtaleAdj_homEquiv_pullbackComp f g _).symm.trans
      (by rw [← assoc, hom_inv_id_app, id_comp])
  have hFGP : ((eA p).comp (eA (f ≫ g))).homEquiv F G ((bC (f ≫ g) p).inv.app F) = (eA ((f ≫ g) ≫
    p)).homEquiv F G (𝟙 G) ≫ (pC (f ≫ g) p).hom.app G := by
    rw [show (pC (f ≫ g) p).hom.app G = ((pC (f ≫ g) p).app G).hom from rfl, ← Iso.comp_inv_eq];
      exact (smallEtaleAdj_homEquiv_pullbackComp (f ≫ g) p _).symm.trans (by rw [hom_inv_id_app])
  rw [← comp_id ((bE h2).hom.app F), smallEtaleAdj_homEquiv_pullbackEq h2 (𝟙 _),
    smallEtaleAdj_homEquiv_pullbackComp f _, cHE_app, Adjunction.homEquiv_naturality_left,
    smallEtaleAdj_homEquiv_pullbackComp g p, cHE_app]; dsimp only [Functor.comp_obj]; rw [← cHE_app
    (eA g) (eA f), hFG, Adjunction.homEquiv_naturality_right, ← cHE_app (eA p) (eA (f ≫ g)), hFGP,
    smallEtalePushforwardEq_inv_eq_symm h2 G]; simp only [assoc]; have hstep := cA (· ≫ (pC f
    _).inv.app G) (pfi_coh_comp f (f ≫ g) _ g p (g ≫ p) rfl rfl rfl h2 G); simp only [pEr, id_comp,
    comp_id, assoc, hom_inv_id_app] at hstep; exact cA (_ ≫ ·) hstep

private lemma pfC_hom_app_app {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C) (L : EtSh A) (U :
  C.Etale) : ((pC g h).hom.app L).hom.app (op U) = L.obj.map ((bcC g h).inv.app U).op := by
  have : IsIso (((pC g h).inv.app L).hom.app (op U)) := (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj
    (op U)).map_isIso ((pC g h).inv.app L); apply (cancel_mono (((pC g h).inv.app L).hom.app (op
    U))).mp; have hL : ((pC g h).hom.app L).hom.app (op U) ≫ ((pC g h).inv.app L).hom.app (op U) = 𝟙
    (L.obj.obj (op ((sbc (g ≫ h)).obj U))) := cA (fun η : (eF (g ≫ h)).obj L ⟶ _ ↦ η.hom.app (op U))
    (hom_inv_id_app (pC g h) L); refine hL.trans (Eq.symm ?_); rw
    [smallEtalePushforwardComp_inv_app_app]; change L.obj.map ((bcC g h).inv.app U).op ≫ L.obj.map
    ((bcC g h).hom.app U).op = _; rw [← L.obj.map_comp, ← op_comp, Iso.hom_inv_id_app, op_id,
    L.obj.map_id]

private lemma pbUC {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C) (k : A ⟶ C) (hk : g ≫ h = k) (G :
  EtSh C) (U : C.Etale) (s : G.obj.obj (op U)) : (pψ g h hk G).hom.app (op ((sbc g).obj ((sbc h).obj
  U))) (pU g ((eB h).obj G) _ (pU h G U s)) = ((eB k).obj G).obj.map ((bcC g h).inv.app U ≫ (bcE
  hk).hom.app U).op (pU k G U s) := by
  let ψ := pψ g h hk G; let L := (eB k).obj G
  have hcomp : ((eA h).comp (eA g)).homEquiv G L ψ = (eA k).unit.app G ≫ (pE hk).inv.app L ≫ (pC g
    h).hom.app L := by
    have h6 := smallEtaleAdj_homEquiv_pullbackComp g h (ψ := ψ); rw [show (bC g h).hom.app G ≫ ψ =
      (bE hk).hom.app G by dsimp [ψ]; rw [hom_inv_id_app_assoc], ← comp_id ((bE hk).hom.app G),
      smallEtaleAdj_homEquiv_pullbackEq hk (ψ := 𝟙 L), Adjunction.homEquiv_id] at h6; apply
      (cancel_mono ((pC g h).inv.app L)).mp; simp only [assoc, hom_inv_id_app, comp_id]; exact
      h6.symm
  have hs := cH (cA (fun η : G ⟶ _ ↦ η.hom.app (op U)) hcomp) s; rw [cHE_app,
    Adjunction.homEquiv_apply, Adjunction.homEquiv_apply] at hs; change ψ.hom.app _ (((eA
    g).unit.app ((eB h).obj G)).hom.app _ (((eA h).unit.app G).hom.app (op U) s)) = ((pC g
    h).hom.app L).hom.app (op U) (((pE hk).inv.app L).hom.app (op U) (((eA k).unit.app G).hom.app
    (op U) s)) at hs; rw [smallEtalePushforwardEq_inv_app_app, pfC_hom_app_app] at hs; exact
    hs.trans (shMap L ((bcC g h).inv.app U) ((bcE hk).hom.app U) _)
variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}}
private lemma cbc_inv_eq {c : Cone D} {a b : I} (f : b ⟶ a) (A : (D.obj a).Etale) : (bcC (c.π.app b)
  (D.map f)).inv.app A ≫ (bcE (c.w f)).hom.app A = (cbc c f A).inv := by
  apply (cancel_epi (cbc c f A).hom).mp; rw [Iso.hom_inv_id]; apply smallEtaleBaseChange_hom_ext
    (c.π.app a); change ((cbc c f A).hom.left ≫ ((bcC (c.π.app b) (D.map f)).inv.app A).left ≫ ((bcE
    (c.w f)).hom.app A).left) ≫ sbcP (c.π.app a) A = 𝟙 _ ≫ sbcP (c.π.app a) A; rw [id_comp, assoc,
    assoc, bcE_hom_proj, bcC_inv_proj]; dsimp only [sbcP]; exact coneBaseChangeIso_hom_proj_left c f
    A

private lemma cbc_nat {c : Cone D} {a b : I} (f : b ⟶ a) {A B : (D.obj a).Etale} (φ : A ⟶ B) : (sbc
  (c.π.app b)).map ((sbc (D.map f)).map φ) ≫ (cbc c f B).inv = (cbc c f A).inv ≫ (sbc (c.π.app
  a)).map φ := by
  rw [← cbc_inv_eq, ← cbc_inv_eq, ← assoc]
  exact (cA (· ≫ _) ((bcC (c.π.app b) (D.map f)).inv.naturality φ)).trans <| (assoc ..).trans (cA (_
    ≫ ·) ((bcE (c.w f)).hom.naturality φ))

private lemma cbc_inv_comp {c : Cone D} {a b d : I} (g : d ⟶ b) (f : b ⟶ a) (A : (D.obj a).Etale) :
  (sbc (c.π.app d)).map ((bcE (D.map_comp g f) ≪≫ bcC (D.map g) (D.map f)).inv.app A) ≫ (cbc c (g ≫
  f) A).inv = (cbc c g ((sbc (D.map f)).obj A)).inv ≫ (cbc c f A).inv := by
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp, Iso.eq_inv_comp]; have h := cA (· ≫ (sbc (c.π.app
    d)).map ((bcE (D.map_comp g f) ≪≫ bcC (D.map g) (D.map f)).inv.app A)) (coneBaseChangeIso_comp c
    g f A); rw [assoc, ← (sbc (c.π.app d)).map_comp, Iso.hom_inv_id_app, (sbc (c.π.app d)).map_id,
    comp_id] at h; rw [← assoc, h.symm]
variable [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
private lemma qIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e] [CompactSpace Y] [QuasiSeparatedSpace Y]
  : qcs X := ⟨QuasiCompact.compactSpace_of_compactSpace e, quasiSeparatedSpace_of_quasiSeparated e⟩

private abbrev qMk {X : Scheme.{u}} (Z : X.Etale) (h : qcs Z.left) : EtaleQCQS X := ⟨Z, (isQQ Z).mpr
  h⟩

private abbrev qTop (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] : EtaleQCQS X := qMk
  (eT X) <|
    let e : eT X ≅ etMk (𝟙 X) := (tET X).uniqueUpToIso (Scheme.Etale.mkIdTerminal X); @qIso _ X
      e.hom.left ((etFgt X).mapIso e).isIso_hom ‹_› ‹_›

private abbrev qbc {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] (Z : EtaleQCQS Y) : EtaleQCQS X :=
  qMk ((sbc f).obj Z.obj) <| by
    have : CompactSpace ((𝟭 Scheme).obj Z.obj.left) := ((isQQ _).mp Z.property).1; have :
      QuasiSeparatedSpace ((𝟭 Scheme).obj Z.obj.left) := ((isQQ _).mp Z.property).2; have :=
      (compact_qs_pullback_of_isAffineHom f Z.obj.hom).1; have :=
      (compact_qs_pullback_of_isAffineHom f Z.obj.hom).2; exact qIso (pbI f Z.obj).hom

private lemma cofiltBnd {α : Type*} (s : Finset α) (i₀ : I) (k : α → I) (f : ∀ a, k a ⟶ i₀) : ∃ (l :
  I) (g : l ⟶ i₀), ∀ a ∈ s, ∃ h : l ⟶ k a, h ≫ f a = g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i₀, 𝟙 i₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨l₁, g₁, h₁⟩ := ih; let p₁ := IsCofiltered.minToLeft l₁ (k a); let p₂ :=
      IsCofiltered.minToRight l₁ (k a); let l := IsCofiltered.eqHom (p₁ ≫ g₁) (p₂ ≫ f a); refine
      ⟨IsCofiltered.eq (p₁ ≫ g₁) (p₂ ≫ f a), l ≫ p₁ ≫ g₁, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact ⟨l ≫ p₂, (assoc ..).trans (IsCofiltered.eq_condition (p₁ ≫ g₁) (p₂ ≫ f b)).symm⟩
    · obtain ⟨h, hh⟩ := h₁ b hbs; exact ⟨l ≫ p₁ ≫ h, by rw [assoc, assoc, hh]⟩

private lemma pbUInj {c : Cone D} (hc : IsLimit c) {i₀ : I} (G₀ : EtSh (D.obj i₀)) (Z₀ : EtaleQCQS
  (D.obj i₀)) (s : G₀.obj.obj (op Z₀.obj)) (hs : pU (c.π.app i₀) G₀ Z₀.obj s = 0) : ∃ (k : I) (f : k
  ⟶ i₀), pU (D.map f) G₀ Z₀.obj s = 0 := by
  classical
  let π₀ := c.π.app i₀; have : IsAffineHom π₀ := isAffineHom_π_app D c hc i₀; have : CompactSpace
    ((sbc π₀).obj Z₀.obj).left := ((isQQ _).mp (qbc π₀ Z₀).property).1; choose V v hv_zero hv_mem
    using fun x : ((sbc π₀).obj Z₀.obj).left ↦ exists_etale_vanish_of_unit_eq_zero π₀ G₀ Z₀.obj s hs
    x; obtain ⟨fin, hfin⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ Set.range ((sbc π₀).map (v
    x)).left) (fun x ↦ ((sbc π₀).map (v x)).left.isOpenMap.isOpen_range.mem_nhds (hv_mem x)); let Ω
    : Z₀.obj.left.Opens := ⨆ x ∈ fin, ⟨Set.range (v x).left, (v x).left.isOpenMap.isOpen_range⟩; let
    D' := pullbackDiagram D i₀ Z₀.obj.hom; let c' := pullbackCone D c i₀ Z₀.obj.hom; have :
    CompactSpace ((𝟭 Scheme).obj Z₀.obj.left) := ((isQQ _).mp Z₀.property).1; have :
    QuasiSeparatedSpace ((𝟭 Scheme).obj Z₀.obj.left) := ((isQQ _).mp Z₀.property).2; have (m : Over
    i₀) := compactSpace_pullbackDiagram_obj D i₀ Z₀.obj.hom m; have (m : Over i₀) :=
    quasiSeparatedSpace_pullbackDiagram_obj D i₀ Z₀.obj.hom m; have (k₁ k₂ : Over i₀) (α : k₁ ⟶ k₂)
    := isAffineHom_pullbackDiagram_map D i₀ Z₀.obj.hom α; let eZ₀ := pbI π₀ Z₀.obj; let s2 : D'.obj
    (Over.mk (𝟙 i₀)) ⟶ Z₀.obj.left := pullback.snd (D.map (𝟙 i₀)) Z₀.obj.hom
  have hΩtop : c'.π.app (Over.mk (𝟙 i₀)) ⁻¹ᵁ (s2 ⁻¹ᵁ Ω) = ⊤ := TopologicalSpace.Opens.ext <| by
    rw [TopologicalSpace.Opens.coe_top, Scheme.Hom.coe_preimage]; ext y; simp only
      [Set.mem_preimage, Set.mem_univ, iff_true]; obtain ⟨x, hxfin, z, hz⟩ := Set.mem_iUnion₂.mp
      (show eZ₀.inv y ∈ _ by rw [hfin]; trivial); change (pbBaseMap π₀ (c.w (𝟙 i₀)) Z₀.obj.hom ≫ s2)
      y ∈ (Ω : Set Z₀.obj.left); rw [pbBaseMap_snd]; simp only [Ω, TopologicalSpace.Opens.coe_iSup,
      TopologicalSpace.Opens.coe_mk, Set.mem_iUnion]; exact ⟨x, hxfin, sbcP π₀ (V x) z, (cA (fun φ :
      _ ⟶ Z₀.obj.left ↦ φ z) (smallEtaleBaseChange_map_proj π₀ (v x)).symm).trans <| (cA (sbcP π₀
      Z₀.obj) hz).trans <| (cA (fun φ : _ ⟶ Z₀.obj.left ↦ φ (eZ₀.inv y))
      (smallEtaleBaseChangeIsoPullback_hom_snd π₀ Z₀.obj).symm).trans <| (Scheme.Hom.comp_apply
      eZ₀.inv _ y).symm.trans (by rw [inv_hom_id_assoc])⟩
  obtain ⟨k, fkj, hk⟩ := exists_map_eq_top D' c' (isLimitPullbackCone D c hc i₀ Z₀.obj.hom) (s2 ⁻¹ᵁ
    Ω) hΩtop; refine ⟨k.left, k.hom, ?_⟩; let dg := D.map k.hom; let eFin : Fin fin.card ≃ fin :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm
  refine sh_sep_smallEtale ((eB dg).obj G₀) (fun a ↦ (sbc dg).obj (V (eFin a).1)) (fun a ↦ (sbc
    dg).map (v (eFin a).1)) ?_ fun a ↦ by
      rw [unit_nat dg G₀ (v (eFin a).1) s, hv_zero (eFin a).1, map_zero]; rfl
  ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; let eZk := pbI dg Z₀.obj
  have hmemΩ : sbcP dg Z₀.obj y ∈ (Ω : Set Z₀.obj.left) := by
    have h1 : eZk.hom y ∈ (D'.map fkj ⁻¹ᵁ (s2 ⁻¹ᵁ Ω) : Set (D'.obj k)) := (by rw [hk]; trivial);
      change (D'.map fkj ≫ s2) (eZk.hom y) ∈ (Ω : Set Z₀.obj.left) at h1; rw [show D'.map fkj ≫ s2 =
      pullback.snd dg Z₀.obj.hom from pbBaseMap_snd (D.map fkj.left)
      (by rw [← D.map_comp, Over.w fkj]) Z₀.obj.hom] at h1; change (eZk.hom ≫ pullback.snd dg
      Z₀.obj.hom) y ∈ (Ω : Set Z₀.obj.left) at h1; rwa [smallEtaleBaseChangeIsoPullback_hom_snd dg
      Z₀.obj] at h1
  simp only [Ω, TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_mk,
    mem_iUnion] at hmemΩ; obtain ⟨x, hx, hz⟩ := hmemΩ; let q := eFin.symm ⟨x, hx⟩; exact ⟨q,
    (range_smallEtaleBaseChange_map dg (v (eFin q).1)).symm ▸ (cA Subtype.val (eFin.apply_symm_apply
    ⟨x, hx⟩)).symm ▸ hz⟩

private lemma pbUSurj {c : Cone D} (hc : IsLimit c) {i₀ : I} (G₀ : EtSh (D.obj i₀)) (Z₀ : EtaleQCQS
  (D.obj i₀)) (t : ((eB (c.π.app i₀)).obj G₀).obj.obj (op ((sbc (c.π.app i₀)).obj Z₀.obj))) : ∃ (l :
  I) (f : l ⟶ i₀) (s : ((eB (D.map f)).obj G₀).obj.obj (op ((sbc (D.map f)).obj Z₀.obj))), (pψ
  (c.π.app l) (D.map f) (c.w f) G₀).hom.app _ (pU (c.π.app l) ((eB (D.map f)).obj G₀) _ s) = ((eB
  (c.π.app i₀)).obj G₀).obj.map (cbc c f Z₀.obj).inv.op t := by
  classical
  let π₀ := c.π.app i₀; let L := (eB π₀).obj G₀; have : IsAffineHom π₀ := isAffineHom_π_app D c hc
    i₀; have : CompactSpace ((sbc π₀).obj Z₀.obj).left := ((isQQ _).mp (qbc π₀ Z₀).property).1;
    choose Vx rx Wx hWx ax bx hbm hbO hgm using exists_etale_germ_eq_of_pullback π₀ G₀ Z₀.obj t;
    obtain ⟨fin, hfin⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ range (bx x).left) (fun x ↦ (bx
    x).left.isOpenMap.isOpen_range.mem_nhds (hbm x)); let eFin : Fin fin.card ≃ fin :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm; let V (a) := Vx (eFin a).1; let r (a) :=
    rx (eFin a).1; let W (a) := Wx (eFin a).1; have : ∀ a, IsAffine (W a).left := fun a ↦ hWx (eFin
    a).1; let aM (a) := ax (eFin a).1; let bM (a) := bx (eFin a).1
  have hcW : ⋃ a, range (bM a).left = Set.univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]; obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp (show y
      ∈ _ by rw [hfin]; trivial); exact ⟨eFin.symm ⟨x, hx⟩, show y ∈ range (bx (eFin (eFin.symm ⟨x,
      hx⟩)).1).left from (cA Subtype.val (eFin.apply_symm_apply ⟨x, hx⟩)).symm ▸ hz⟩
  obtain ⟨k₁, u₁, U₁, g₁c, hc₁, heW⟩ := exists_etale_cover_descend c hc Z₀ W bM (fun a ↦ hbO _) hcW;
    choose eWa heWa using heW; choose k₂ u₂ α₂ hα₂ using fun a ↦ exists_etale_hom_descend_smallEtale
    c hc (U₁ a) _ ((eWa a).hom ≫ aM a ≫ (cbc c u₁ (V a)).hom); obtain ⟨k₃, u₃, hu₃⟩ := cofiltBnd
    Finset.univ k₁ k₂ u₂; let d₁ := D.map u₁; let d₃ := D.map u₃; let F₃ := sbc (c.π.app k₃); let G₃
    := (eB (D.map (u₃ ≫ u₁))).obj G₀; let ψ₃ := pψ (c.π.app k₃) (D.map (u₃ ≫ u₁)) (c.w _) G₀; let
    bc3 := bcE (D.map_comp u₃ u₁) ≪≫ bcC d₃ d₁; let toL3 (A : (D.obj k₃).Etale) (s : G₃.obj.obj (op
    A)) : L.obj.obj (op (F₃.obj A)) := ψ₃.hom.app (op (F₃.obj A)) (pU (c.π.app k₃) G₃ A s)
  have htoL3_nat {A B : (D.obj k₃).Etale} (φ : A ⟶ B) (s) : toL3 A (G₃.obj.map φ.op s) = L.obj.map
    (F₃.map φ).op (toL3 B s) := by
    dsimp only [toL3]; rw [← unit_nat (c.π.app k₃) G₃ φ s]; exact shNat ψ₃ (F₃.map φ) _
  have htoL3_unit (A : (D.obj i₀).Etale) (s) : toL3 ((sbc (D.map (u₃ ≫ u₁))).obj A) (pU (D.map (u₃ ≫
    u₁)) G₀ A s) = L.obj.map (cbc c (u₃ ≫ u₁) A).inv.op (pU π₀ G₀ A s) := by
    rw [← cbc_inv_eq (u₃ ≫ u₁) A]; exact pbUC (c.π.app k₃) (D.map (u₃ ≫ u₁)) π₀ (c.w _) G₀ A s
  let U₃ (a) := qbc d₃ (U₁ a); let g₃ (a) : (U₃ a).obj ⟶ (sbc (D.map (u₃ ≫ u₁))).obj Z₀.obj := (sbc
    d₃).map (g₁c a) ≫ bc3.inv.app Z₀.obj
  have hcov₃ : ⋃ a, range (g₃ a).left = Set.univ := by
    have h1 := range_baseChange_cover d₃ hc₁; ext y; simp only [mem_iUnion, mem_univ, iff_true];
      obtain ⟨a, z, hz⟩ := mem_iUnion.mp (h1.symm ▸ mem_univ ((bc3.hom.app Z₀.obj).left y)); exact
      ⟨a, z, (cA (bc3.inv.app Z₀.obj).left hz).trans (etIsoHI_app (bc3.app Z₀.obj) y)⟩
  let t₃ := L.obj.map (cbc c (u₃ ≫ u₁) Z₀.obj).inv.op t
  have hsec₃ (a) : ∃ s₃ : G₃.obj.obj (op (U₃ a).obj), toL3 (U₃ a).obj s₃ = L.obj.map (F₃.map (g₃
    a)).op t₃ := by
    obtain ⟨h, hh⟩ := hu₃ a (Finset.mem_univ a); let eB := bcE (by rw [← D.map_comp, hh]) ≪≫ bcC
      (D.map h) (D.map (u₂ a)); let α₃ : (U₃ a).obj ⟶ (sbc (D.map (u₃ ≫ u₁))).obj (V a) :=
      eB.hom.app (U₁ a).obj ≫ (sbc (D.map h)).map (α₂ a) ≫ eB.inv.app _ ≫ bc3.inv.app (V a)
    let r₃ := pU (D.map (u₃ ≫ u₁)) G₀ (V a) (r a); refine ⟨G₃.obj.map α₃.op r₃, ?_⟩
    dsimp only [t₃]; rw [htoL3_nat α₃ r₃, htoL3_unit (V a) (r a)]
    refine (shMap L (F₃.map α₃) (cbc c (u₃ ≫ u₁) (V a)).inv _).trans <| Eq.trans ?_
      (shMap L (F₃.map (g₃ a)) (cbc c (u₃ ≫ u₁) Z₀.obj).inv t).symm
    have hUV (A : (D.obj k₁).Etale) : F₃.map (eB.inv.app A) ≫ (cbc c u₃ A).inv = (cbc c
      h _).inv ≫ (cbc c (u₂ a) A).inv := (by subst hh; exact cbc_inv_comp h (u₂ a) A)
    have hα : F₃.map α₃ ≫ (cbc c (u₃ ≫ u₁) (V a)).inv = (cbc c u₃ (U₁ a).obj).inv ≫ (eWa a).hom ≫ aM
      a := by
      rw [← cancel_epi (F₃.map (eB.inv.app (U₁ a).obj))]; simp only [α₃, Functor.map_comp, assoc]
      rw [← F₃.map_comp_assoc, inv_hom_id_app, F₃.map_id, id_comp, cbc_inv_comp u₃ u₁ (V a), ← assoc
        (F₃.map (eB.inv.app _)), hUV ((sbc d₁).obj (V a)), ← assoc (F₃.map _), ← assoc (F₃.map _),
        show F₃.map ((sbc (D.map h)).map (α₂ a)) ≫ (cbc c h _).inv = (cbc c h _).inv ≫ (sbc (c.π.app
          (k₂ a))).map (α₂ a) from cbc_nat h (α₂ a), assoc, assoc, ← assoc (F₃.map (eB.inv.app _)),
          hUV (U₁ a).obj, assoc]
      congr 1; rw [← cancel_epi (cbc c (u₂ a) (U₁ a).obj).hom, hom_inv_id_assoc, ← assoc, ← assoc,
        hα₂ a]; dsimp only [cbc, sbc, d₁]; simp only [assoc, hom_inv_id, comp_id]
    have hg : F₃.map (g₃ a) ≫ (cbc c (u₃ ≫ u₁) Z₀.obj).inv = (cbc c u₃ (U₁ a).obj).inv ≫ (eWa a).hom
      ≫ bM a := by
      dsimp only [g₃, bc3, d₃, d₁]; rw [F₃.map_comp, assoc, cbc_inv_comp u₃ u₁ Z₀.obj,
        ← assoc (F₃.map _), cbc_nat u₃ (g₁c a), assoc, heWa a, assoc, assoc, hom_inv_id, comp_id]
    rw [hα, hg]
    exact (shMap L ((cbc c u₃ (U₁ a).obj).inv ≫ (eWa a).hom) (aM a) _).symm.trans <| (cA (L.obj.map
      _) (hgm (eFin a).1)).trans (shMap L _ (bM a) t)
  choose s₃ hs₃ using hsec₃
  have hov (p : Fin fin.card × Fin fin.card) : ∃ (lp : I) (wp : lp ⟶ k₃), pU (D.map wp) G₃ (pullback
    (g₃ p.1) (g₃ p.2)) (G₃.obj.map (pullback.fst (g₃ p.1) (g₃ p.2)).op (s₃ p.1) - G₃.obj.map
    (pullback.snd (g₃ p.1) (g₃ p.2)).op (s₃ p.2)) = 0 := by
    let P_et : EtaleQCQS (D.obj k₃) := qMk (pullback (g₃ p.1) (g₃ p.2)) <| by
      obtain ⟨_, _⟩ := (isQQ _).mp (U₃ p.1).property; obtain ⟨_, _⟩ := (isQQ _).mp (U₃
        p.2).property; have := ((isQQ _).mp (qbc (D.map (u₃ ≫ u₁)) Z₀).property).2; let e :=
        PreservesPullback.iso (etFgt _) (g₃ p.1) (g₃ p.2); have := compactSpace_pullback_of_qcqs (g₃
        p.1).left (g₃ p.2).left; have := quasiSeparatedSpace_pullback_of_qcqs (g₃ p.1).left (g₃
        p.2).left; exact @qIso _ _ e.hom e.isIso_hom ‹_› ‹_›
    refine pbUInj hc G₃ P_et _ ?_; apply (ccB (ψ₃.hom.app (op (F₃.obj P_et.obj)))).1; refine
      Eq.trans ?_ (map_zero (ψ₃.hom.app (op (F₃.obj P_et.obj))).hom).symm; change toL3 P_et.obj _ =
      0; have hsub := map_sub ((pU (c.π.app k₃) G₃ P_et.obj ≫ ψ₃.hom.app (op (F₃.obj
      P_et.obj))).hom) (G₃.obj.map (pullback.fst (g₃ p.1) (g₃ p.2)).op (s₃ p.1)) (G₃.obj.map
      (pullback.snd (g₃ p.1) (g₃ p.2)).op (s₃ p.2)); change toL3 P_et.obj _ = toL3 P_et.obj _ - toL3
      P_et.obj _ at hsub; rw [hsub, sub_eq_zero, htoL3_nat, htoL3_nat, hs₃ p.1, hs₃ p.2, shMap L
      (F₃.map (pullback.fst _ _)) (F₃.map (g₃ p.1)), shMap L (F₃.map (pullback.snd _ _)) (F₃.map (g₃
      p.2)), ← F₃.map_comp, ← F₃.map_comp, pullback.condition]
  choose lp wp hwp using hov; obtain ⟨l, w, hw⟩ := cofiltBnd Finset.univ k₃ lp wp; let dw := D.map
    w; let Gl := (eB dw).obj G₃; let Ul (a) := (sbc dw).obj (U₃ a).obj; let gl (a) : Ul a ⟶ (sbc
    dw).obj ((sbc (D.map (u₃ ≫ u₁))).obj Z₀.obj) := (sbc dw).map (g₃ a)
  obtain ⟨s_l, hs_l⟩ := sh_glue_smallEtale Gl Ul gl (range_baseChange_cover dw hcov₃) (fun a ↦ pU dw
    G₃ (U₃ a).obj (s₃ a)) fun a b ↦ by
      have := preservesFiniteLimits_smallEtaleBaseChange dw; let eP := PreservesPullback.iso (sbc
        dw) (g₃ a) (g₃ b); apply (AddCommGrpCat.mono_iff_injective (Gl.obj.map eP.hom.op)).mp
        inferInstance; dsimp only [Ul, gl, Gl]
      refine (shMap ((eB dw).obj G₃) eP.hom _ _).trans <| Eq.trans ?_
        (shMap ((eB dw).obj G₃) eP.hom _ _).symm
      rw [PreservesPullback.iso_hom_fst, PreservesPullback.iso_hom_snd, unit_nat dw G₃, unit_nat dw
        G₃]; let δ := G₃.obj.map (pullback.fst (g₃ a) (g₃ b)).op (s₃ a) - G₃.obj.map (pullback.snd
        (g₃ a) (g₃ b)).op (s₃ b);
        refine sub_eq_zero.mp <| (map_sub (ConcreteCategory.hom (pU dw G₃ (pullback (g₃ a) (g₃ b))))
        _ _).symm.trans ?_; obtain ⟨h, hh⟩ := hw (a, b) (Finset.mem_univ _); have hp := pbUC (D.map
        h) (D.map (wp (a, b))) dw (by rw [← D.map_comp, hh]) G₃ _ δ; have h0l : (pU (D.map h) _ _ ≫
        (pψ (D.map h) (D.map (wp (a, b))) (by rw [← D.map_comp, hh]) G₃).hom.app _) (pU (D.map (wp
        (a, b))) G₃ _ δ) = 0 := (by rw [hwp (a, b)]; exact map_zero _)
      exact (ccB (Gl.obj.map _)).1 ((hp.symm.trans h0l).trans (Gl.obj.map _).hom.map_zero.symm)
  let f_tot : l ⟶ i₀ := w ≫ u₃ ≫ u₁; let Gt := (eB (D.map f_tot)).obj G₀; let eG : Gl ≅ Gt := (bC dw
    (D.map (u₃ ≫ u₁))).symm.app G₀ ≪≫ (bE (D.map_comp w (u₃ ≫ u₁)).symm).app G₀; let eBC := bcE
    (D.map_comp w (u₃ ≫ u₁)) ≪≫ bcC dw (D.map (u₃ ≫ u₁)); let st := eG.hom.hom.app _ (Gl.obj.map
    (eBC.hom.app Z₀.obj).op s_l); refine ⟨l, f_tot, st, ?_⟩; let ψ_tot := pψ (c.π.app l) (D.map
    f_tot) (c.w f_tot) G₀; let F_l := sbc (c.π.app l)
  refine sub_eq_zero.mp <| sh_sep_smallEtale L (fun a ↦ F_l.obj (Ul a)) (fun a ↦ F_l.map (gl a) ≫
    F_l.map (eBC.inv.app Z₀.obj)) (by
      have h1 := range_baseChange_cover (c.π.app l) (range_baseChange_cover dw hcov₃); ext y; simp
        only [mem_iUnion, mem_univ, iff_true]; obtain ⟨a, z, hz⟩ := mem_iUnion.mp (h1.symm ▸
        mem_univ ((F_l.map (eBC.hom.app Z₀.obj)).left y))
      exact ⟨a, z, (cA (F_l.map (eBC.inv.app Z₀.obj)).left hz).trans (etIsoHI_app (F_l.mapIso
        (eBC.app Z₀.obj)) y)⟩)
    fun a ↦ (map_sub _ _ _).trans (sub_eq_zero.mpr ?_)
  have hL1 : L.obj.map (F_l.map (gl a) ≫ F_l.map (eBC.inv.app Z₀.obj)).op (ψ_tot.hom.app _ (pU
    (c.π.app l) Gt _ st)) = L.obj.map (cbc c w (U₃ a).obj).inv.op (toL3 (U₃ a).obj (s₃ a)) := by
    have h2 : ((eB (c.π.app l)).obj Gt).obj.map (F_l.map (gl a) ≫ F_l.map (eBC.inv.app Z₀.obj)).op
      (pU (c.π.app l) Gt _ st) = pU (c.π.app l) Gt (Ul a) (eG.hom.hom.app (op (Ul a)) (pU dw G₃ (U₃
      a).obj (s₃ a))) := by
      rw [← F_l.map_comp, unit_nat (c.π.app l) _ (gl a ≫ eBC.inv.app Z₀.obj)]; congr 1; refine
        (shNat eG.hom (gl a ≫ eBC.inv.app Z₀.obj) _).symm.trans (cA (eG.hom.hom.app _) ?_)
      refine (shMap Gl _ _ s_l).trans <| (cH (cA (fun φ : _ ⟶ _ ↦ Gl.obj.map φ.op) ?_) s_l).trans
        (hs_l a)
      exact (assoc ..).trans <| (cA (_ ≫ ·) (eBC.inv_hom_id_app Z₀.obj)).trans (comp_id (gl a))
    let x₁ := pU (c.π.app l) Gl (Ul a) (pU dw G₃ (U₃ a).obj (s₃ a)); let ψw := pψ (c.π.app l) dw
      (c.w w) G₃; have hco' : (eB (c.π.app l)).map eG.hom ≫ ψ_tot = ψw ≫ ψ₃ := (pb_coh_inv (c.π.app
      l) dw (D.map (u₃ ≫ u₁)) (c.w w) (D.map_comp w (u₃ ≫ u₁)).symm (c.w (u₃ ≫ u₁)) (c.w f_tot)
      G₀).trans (assoc ..).symm; have hcomp := pbUC (c.π.app l) dw (c.π.app k₃) (c.w w) G₃ (U₃
      a).obj (s₃ a); rw [cbc_inv_eq w (U₃ a).obj] at hcomp; exact (shNat ψ_tot (F_l.map (gl a) ≫
      F_l.map (eBC.inv.app Z₀.obj)) _).symm.trans <| (cA (ψ_tot.hom.app _) (h2.trans (pUNat (c.π.app
      l) eG.hom (Ul a) _))).trans <| (shComp hco' _ x₁).trans <| (ccA (ψw.hom.app _) (ψ₃.hom.app _)
      x₁).trans <| (cA (ψ₃.hom.app _) hcomp).trans (shNat ψ₃ (cbc c w (U₃ a).obj).inv _)
  refine hL1.trans <| (cA (L.obj.map (cbc c w (U₃ a).obj).inv.op) (hs₃ a)).trans <| (shMap L _ _
    t₃).trans <| (shMap L _ _ t).trans <| Eq.symm <| (shMap L _ _ t).trans ?_; apply cH (cA (fun φ :
    _ ⟶ _ ↦ L.obj.map φ.op) _) t; rw [← F_l.map_comp]; exact ((cA (· ≫ _) (F_l.map_comp (gl a)
    (eBC.inv.app Z₀.obj))).trans <| (assoc ..).trans <| (cA (_ ≫ ·) (cbc_inv_comp w (u₃ ≫ u₁)
    Z₀.obj)).trans <| (assoc ..).symm.trans <| (cA (· ≫ _) (cbc_nat w (g₃ a))).trans (assoc ..))

private lemma presProdOver {C E : Type*} [Category* C] [Category* E] (F : C ⥤ E)
  [PreservesFiniteLimits F] (B : C) (n : ℕ) : PreservesLimitsOfShape (Discrete (Fin n)) (Over.post
  (X := B) F) := by
  open Over.ConstructProducts in
  refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let eD : widePullbackDiagramOfDiagramOver B K ⋙ F ≅ widePullbackDiagramOfDiagramOver (F.obj B) (K
    ⋙ Over.post F) := NatIso.ofComponents (fun | none => Iso.refl _ | some _ => Iso.refl _) (fun {x
    y} f ↦ by
      cases f with
      | id => cases x <;> (change F.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; rw [F.map_id, id_comp])
      | term j => change F.map (K.obj ⟨j⟩).hom ≫ 𝟙 _ = 𝟙 _ ≫ F.map (K.obj ⟨j⟩).hom; simp)
  let cT := (Cone.postcompose eD.hom).obj (F.mapCone (conesEquivInverseObj B K c)); have hcT :
    IsLimit cT := (IsLimit.postcomposeHomEquiv eD _).symm (isLimitOfPreserves F
    (IsLimit.ofRightAdjoint (conesEquiv B K).toAdjunction hc)); exact ⟨IsLimit.ofIsoLimit
    (IsLimit.ofRightAdjoint (conesEquiv _ _).symm.toAdjunction hcT) (Cone.ext (c' := (Over.post
    F).mapCone c) (Over.isoMk (Iso.refl _) ((id_comp _).trans (comp_id _).symm)) fun ⟨j⟩ ↦
    Over.OverMorphism.ext ((comp_id _).trans (id_comp _).symm))⟩

private lemma piCompIso {X Y : Scheme.{u}} (f : X ⟶ Y) {Z : Y.Etale} {U : X.Etale} (eZ : (sbc f).obj
  Z ≅ U) {m r : ℕ} (W : UL m → Over Z) (a : Fin (r + 1) → UL m) : IsIso (piComparison (Over.post
  (sbc f) ⋙ Over.map eZ.hom) fun j ↦ W (a j)) := by
  have := preservesFiniteLimits_smallEtaleBaseChange f; have := presProdOver (sbc f) Z (r + 1); have
    : (Over.map eZ.hom).IsEquivalence := (CategoryTheory.Equivalence.mk (Over.map eZ.hom) (Over.map
    eZ.inv) (NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _) (by simp)) (by intros; ext; simp))
    (NatIso.ofComponents (fun _ ↦ Over.isoMk (Iso.refl _) (by simp))
    (by intros; ext; simp))).isEquivalence_functor; exact inferInstance

private lemma qcqs_of_over_iso {X : Scheme.{u}} {U : X.Etale} {A B : Over U} (e : A ≅ B)
  [CompactSpace B.left.left] [QuasiSeparatedSpace B.left.left] : qcs A.left.left :=
  have : IsIso e.hom.left.left := (etFgt X).map_isIso ((Over.forget U).map e.hom); qIso
    e.hom.left.left

private lemma qcqs_pi_over {X : Scheme.{u}} {U : X.Etale} [QuasiSeparatedSpace
  U.left] {ι : Type*} (V : ι → Over U) (hV : ∀ a, qcs (V a).left.left) (n : ℕ) (a : Fin (n + 1) → ι)
  : qcs (∏ᶜ fun j : Fin (n + 1) ↦ V (a j)).left.left := by
  induction n with
  | zero =>
    let : Unique (Fin 1) := Fin.instUnique; exact @qcqs_of_over_iso _ _ _ _ (productUniqueIso fun j
      : Fin 1 ↦ V (a j)) (hV (a (@default (Fin 1) Unique.instInhabited))).1 (hV (a (@default (Fin 1)
      Unique.instInhabited))).2
  | succ n ih =>
    let P := ∏ᶜ fun j : Fin (n + 1) ↦ V (a j.castSucc); have := (ih (fun j ↦ a j.castSucc)).1; have
      := (ih (fun j ↦ a j.castSucc)).2; let Q := V (a (Fin.last (n + 1))); have := (hV (a (Fin.last
      (n + 1)))).1; have := (hV (a (Fin.last (n + 1)))).2; let pb : Over U := Over.mk (pullback.fst
      P.hom Q.hom ≫ P.hom); let qP : pb ⟶ P := Over.homMk (pullback.fst P.hom Q.hom) rfl; let qQ :
      pb ⟶ Q := Over.homMk (pullback.snd P.hom Q.hom) pullback.condition.symm; let cPb : Fan fun j :
      Fin (n + 2) ↦ V (a j) := Fan.mk pb fun j ↦ Fin.lastCases qQ (fun i ↦ qP ≫ Pi.π (fun k : Fin (n
      + 1) ↦ V (a k.castSucc)) i) j
    have hcL : cPb.proj (Fin.last (n + 1)) = qQ := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_last ..
    have hcC (i : Fin (n + 1)) : cPb.proj i.castSucc = qP ≫ Pi.π _ i := by
      dsimp only [cPb, Fan.proj, Fan.mk_π_app]; exact Fin.lastCases_castSucc ..
    let fk (s : Fan fun j : Fin (n + 2) ↦ V (a j)) := Fan.mk s.pt fun k : Fin (n + 1) ↦ s.proj
      k.castSucc; let hLim : IsLimit cPb := Fan.IsLimit.mk cPb (fun s ↦ Over.homMk (pullback.lift
      (Pi.lift fun i ↦ s.proj i.castSucc : s.pt ⟶ P).left (s.proj (Fin.last _)).left ((Over.w
      _).trans (Over.w _).symm)) ((pullback.lift_fst_assoc ..).trans (Over.w _))) (fun s j ↦
      Fin.lastCases (by rw [hcL]; exact Over.OverMorphism.ext (pullback.lift_snd ..)) (fun i ↦
      Eq.subst (motive := fun φ ↦ _ ≫ φ = _) (hcC i).symm (Over.OverMorphism.ext <|
      (pullback.lift_fst_assoc ..).trans (cA CommaMorphism.left (limit.lift_π (fk s) ⟨i⟩)))) j) (fun
      s m hm ↦ Over.OverMorphism.ext <| pullback.hom_ext ((cA CommaMorphism.left (Pi.hom_ext _ _ fun
      i : Fin (n + 1) ↦ (assoc m qP _).trans <| ((hcC i ▸ hm i.castSucc) : m ≫ qP ≫ _ = _).trans
      (limit.lift_π (fk s) ⟨i⟩).symm)).trans (pullback.lift_fst ..).symm) ((cA CommaMorphism.left
      ((hcL ▸ hm (Fin.last _)) : m ≫ qQ = _)).trans (pullback.lift_snd ..).symm)); let e2 :=
      PreservesPullback.iso (etFgt X) P.hom Q.hom; have hC := compactSpace_pullback_of_qcqs
      P.hom.left Q.hom.left; have hQ := quasiSeparatedSpace_pullback_of_qcqs P.hom.left Q.hom.left;
      have hpb := @qIso _ _ e2.hom e2.isIso_hom hC hQ; exact @qcqs_of_over_iso _ _ _ _
      ((limit.isLimit _).conePointUniqueUpToIso hLim) hpb.1 hpb.2

private lemma subHLim [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone
  D} (hc : IsLimit c) {X : Scheme.{u}} (p : ∀ i, D.obj i ⟶ X) (hp : ∀ {i j} (f : i ⟶ j), D.map f ≫ p
  j = p i) (hpEt : ∀ i, Etale (p i)) (p_lim : c.pt ⟶ X) (hp_lim : ∀ i, c.π.app i ≫ p i = p_lim)
  (I_sh : EtSh X) [Injective I_sh] (q : ℕ) : Subsingleton (((eB p_lim).obj I_sh).H (q + 1)) := by
  classical
  let L := (eB p_lim).obj I_sh; let P (U : c.pt.Etale) : Prop := ∃ (i : I) (Z : EtaleQCQS (D.obj
    i)), Nonempty ((sbc (c.π.app i)).obj Z.obj ≅ U); let Cov {U : c.pt.Etale} {m : ℕ} (V : UL m →
    Over U) : Prop := ∃ (k : I) (Zk : EtaleQCQS (D.obj k)) (eZk : (sbc (c.π.app k)).obj Zk.obj ≅ U)
    (Wk : UL m → Over Zk.obj), (∀ a, qcs (Wk a).left.left) ∧ V = (Over.post (sbc (c.π.app k)) ⋙
    Over.map eZk.hom).obj ∘ Wk
  have hRef : ∀ (U : c.pt.Etale), P U → ∀ {R : Sieve U}, R ∈ c.pt.smallEtaleTopology U → ∃ (m : ℕ)
    (V : UL m → Over U), Cov V ∧ (⋃ a, range (V a).hom.left = Set.univ) ∧ ∀ a, R (V a).hom := by
    rintro U ⟨i₀, Z₀, ⟨eU₀⟩⟩ R hR; let π₀ := c.π.app i₀; have : IsAffineHom π₀ := isAffineHom_π_app
      D c hc i₀; have : CompactSpace ((sbc π₀).obj Z₀.obj).left := ((isQQ _).mp (qbc π₀
      Z₀).property).1; have : IsIso eU₀.inv.left := ((etFgt c.pt).mapIso eU₀.symm).isIso_hom; have :
      IsIso eU₀.hom.left := ((etFgt c.pt).mapIso eU₀).isIso_hom; have : CompactSpace U.left :=
      QuasiCompact.compactSpace_of_compactSpace eU₀.inv.left; obtain ⟨m, W, f, hWf, hcov⟩ :=
      exists_fin_affine_etale_cover_of_mem_smallEtaleTopology hR; have (a : Fin m) : IsAffine (W
      a).left := (hWf a).1; let b (a : Fin m) := f a ≫ eU₀.inv
    have hO (a : Fin m) : ∃ O : ((sbc π₀).obj Z₀.obj).left.Opens, IsAffineOpen O ∧ range (b a).left
      ⊆ (O : Set _) := by
      obtain ⟨O, hOa, hOs⟩ := (hWf a).2.2; refine ⟨eU₀.hom.left ⁻¹ᵁ O, hOa.preimage_of_isIso
        eU₀.hom.left, fun _ ⟨z, hz⟩ ↦ ?_⟩
      subst hz; change eU₀.symm.inv.left (eU₀.symm.hom.left ((f a).left z)) ∈ (O : Set _)
      rw [etIsoHI_app eU₀.symm]; exact hOs ⟨z, rfl⟩
    have hcb : ⋃ a, range (b a).left = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]; obtain ⟨a, z, hz⟩ := mem_iUnion.mp
        (hcov.symm ▸ mem_univ (eU₀.hom.left x)); exact ⟨a, z, (cA eU₀.inv.left hz).trans
        (etIsoHI_app eU₀ x)⟩
    obtain ⟨k, u, Uk, gk, hcovk, heW⟩ := exists_etale_cover_descend c hc Z₀ W b hO hcb; let Zk :=
      qbc (D.map u) Z₀; let eZk := (cbc c u Z₀.obj).symm ≪≫ eU₀; let Wk (a : UL m) : Over Zk.obj :=
      Over.mk (gk a.down); let V (a : UL m) : Over U := (Over.post (sbc (c.π.app k)) ⋙ Over.map
      eZk.hom).obj (Wk a); refine ⟨m, V, ⟨k, Zk, eZk, Wk, fun a ↦ (isQQ _).mp (Uk a.down).property,
      rfl⟩, ?_, fun a ↦ ?_⟩
    · have hrc := range_baseChange_cover (c.π.app k) hcovk; ext x; simp only [mem_iUnion, mem_univ,
      iff_true]; obtain ⟨a, z, hz⟩ := mem_iUnion.mp (hrc.symm ▸ mem_univ (eZk.inv.left x)); exact
      ⟨⟨a⟩, z, (cA eZk.hom.left hz).trans (etIsoHI_app eZk.symm x)⟩
    · obtain ⟨eW, heW⟩ := heW a.down
      have hVa : (V a).hom = eW.hom ≫ f a.down := by
        change (sbc (c.π.app k)).map (gk a.down) ≫ (cbc c u Z₀.obj).inv ≫ eU₀.hom = _; rw [heW,
          assoc, assoc, hom_inv_id_assoc, assoc, inv_hom_id, comp_id]
      rw [hVa]; exact R.downward_closed (hWf a.down).2.1 eW.hom
  have hProd : ∀ (U : c.pt.Etale), P U → ∀ {m : ℕ} (V : UL m → Over U), Cov V → ∀ (r : ℕ) (a : Fin
    (r + 1) → UL m), P (∏ᶜ fun j ↦ V (a j)).left := by
    rintro U _ m V ⟨k, Zk, eZk, Wk, hWk, rfl⟩ r a; have := piCompIso (c.π.app k) eZk Wk a; obtain
      ⟨_, _⟩ := (isQQ _).mp Zk.property; exact ⟨k, qMk (∏ᶜ fun j ↦ Wk (a j)).left (qcqs_pi_over Wk
      hWk r a), ⟨(Over.forget U).mapIso (asIso (piComparison (Over.post (sbc (c.π.app k)) ⋙ Over.map
      eZk.hom) fun j ↦ Wk (a j)))⟩⟩
  have hCech : ∀ (U : c.pt.Etale), P U → ∀ (m : ℕ) (V : UL m → Over U), Cov V → ∀ n : ℕ,
    ((cechComplexFunctor V).obj (L.over U).obj).ExactAt (n + 1) := by
    rintro U _ m V ⟨k₀, Zk₀, eZk₀, Wk₀, hWk₀, rfl⟩ n; obtain ⟨_, _⟩ := (isQQ _).mp Zk₀.property; let
      P₀ : Over Zk₀.obj ⥤ Over U := Over.post (sbc (c.π.app k₀)) ⋙ Over.map eZk₀.hom; let C :=
      cechComplexFunctor (A := AddCommGrpCat.{u}) Wk₀; let G₀ := (eB (p k₀)).obj I_sh; let eL0 : (eB
      (c.π.app k₀)).obj G₀ ≅ L := (bC (c.π.app k₀) (p k₀)).symm.app I_sh ≪≫ (bE (hp_lim k₀)).app
      I_sh; change ((cechComplexFunctor fun i ↦ P₀.obj (Wk₀ i)).obj (L.over U).obj).ExactAt (n + 1);
      rw [← Functor.exactAt_cechComplexFunctor_obj_comp_iff P₀ Wk₀ (L.over U).obj (fun _ a ↦
      piCompIso (c.π.app k₀) eZk₀ Wk₀ a) (n + 1), HomologicalComplex.exactAt_iff' _ n (n + 1) (n +
      2) (by simp) (by simp), ShortComplex.ab_exact_iff]; let Ix (r : ℕ) := Fin (r + 1) → UL m; let
      PW {r : ℕ} (a : Ix r) := ∏ᶜ fun j ↦ Wk₀ (a j); let Qlim := P₀.op ⋙ (L.over U).obj; intro z hz;
      let mkQ (l : I) (f : l ⟶ k₀) : (Over Zk₀.obj)ᵒᵖ ⥤ Ab := (Over.post (sbc (D.map f))).op ⋙ (((eB
      (D.map f)).obj G₀).over ((sbc (D.map f)).obj Zk₀.obj)).obj; let ψL (l : I) (f : l ⟶ k₀) := pψ
      (c.π.app l) (D.map f) (c.w f) G₀ ≫ eL0.hom
    let toQlim (l : I) (f : l ⟶ k₀) : mkQ l f ⟶ Qlim := ⟨fun A ↦ pU (c.π.app l) ((eB (D.map f)).obj
      G₀) _ ≫ (ψL l f).hom.app _ ≫ L.obj.map (cbc c f A.unop.left).hom.op, fun {A B} φ ↦ by
         ext s; simp only [ccA]; have h1 := (cA (L.obj.map (cbc c f B.unop.left).hom.op) <| (cA ((ψL
           l f).hom.app _) (unit_nat (c.π.app l) ((eB (D.map f)).obj G₀) ((sbc (D.map f)).map
           φ.unop.left) s).symm).trans (shNat (ψL l f) ((sbc (c.π.app l)).map ((sbc (D.map f)).map
           φ.unop.left)) _)).trans (shMap L _ _ _)
         exact h1.trans <| (cH (cA (fun ψ : _ ⟶ _ ↦ L.obj.map ψ.op) ((Iso.eq_inv_comp (cbc c f
           B.unop.left)).mp <| by
           rw [← assoc]; exact (Iso.comp_inv_eq (cbc c f A.unop.left)).mp (cbc_nat f φ.unop.left)))
             _).trans (shMap L _ _ _).symm⟩
    let Tlim (a' : Ix (n + 1)) := Qlim.obj (op (PW a'))
    have hlift (a : Ix (n + 1)) : ∃ (la : I) (fa : la ⟶ k₀) (sa : (mkQ la fa).obj (op (PW a))),
      (toQlim la fa).app (op (PW a)) sa = Pi.π Tlim a z := by
      let Wa := qMk (PW a).left (qcqs_pi_over Wk₀ hWk₀ (n + 1) a); obtain ⟨la, fa, sa, hsa⟩ :=
        pbUSurj hc G₀ Wa (eL0.inv.hom.app _ (Pi.π Tlim a z)); refine ⟨la, fa, sa, ?_⟩; change
        L.obj.map (cbc c fa Wa.obj).hom.op (eL0.hom.hom.app _ ((pψ (c.π.app la) (D.map fa) (c.w fa)
        G₀).hom.app _ (pU (c.π.app la) _ _ sa))) = _
      dsimp only [Wa, Functor.op_obj, Opposite.unop_op] at hsa ⊢; rw [hsa, shNat eL0.hom
        (cbc c fa (PW a).left).inv _, shMap L, hom_inv_id, op_id, L.obj.map_id,
        ConcreteCategory.id_apply]; exact cH (cA (fun η : L ⟶ L ↦ η.hom.app _) eL0.inv_hom_id) _
    choose la fa sa hsa using hlift; obtain ⟨l₁, f₁, hf₁⟩ := cofiltBnd Finset.univ k₀ la fa
    let step {l₁ l₂ : I} (f₁ : l₁ ⟶ k₀) (g : l₂ ⟶ l₁) : mkQ l₁ f₁ ⟶ mkQ l₂ (g ≫ f₁) := ⟨fun A ↦ pU
      (D.map g) ((eB (D.map f₁)).obj G₀) _ ≫ (pψ (D.map g) (D.map f₁) (D.map_comp g f₁).symm
      G₀).hom.app _ ≫ ((eB (D.map (g ≫ f₁))).obj G₀).obj.map ((bcE (D.map_comp g f₁) ≪≫ bcC (D.map
      g) (D.map f₁)).hom.app A.unop.left).op, fun {A B} φ ↦ by
         ext s; simp only [ccA]; let M := (eB (D.map (g ≫ f₁))).obj G₀; let eD := bcE (D.map_comp g
           f₁) ≪≫ bcC (D.map g) (D.map f₁); let eS := pψ (D.map g) (D.map f₁) (D.map_comp g f₁).symm
           G₀; have h1 := (cA (M.obj.map (eD.hom.app B.unop.left).op) <| (cA (eS.hom.app _)
           (unit_nat (D.map g) ((eB (D.map f₁)).obj G₀) ((sbc (D.map f₁)).map φ.unop.left)
           s).symm).trans (shNat eS ((sbc (D.map g)).map ((sbc (D.map f₁)).map φ.unop.left))
           _)).trans (shMap M _ _ _)
         exact h1.trans <| (cH (cA (fun ψ : _ ⟶ _ ↦ M.obj.map ψ.op) (eD.hom.naturality
           φ.unop.left).symm) _).trans (shMap M _ _ _).symm⟩
    have hstep_lim {l₁ l₂ : I} (f₁ : l₁ ⟶ k₀) (g : l₂ ⟶ l₁) : step f₁ g ≫ toQlim l₂ (g ≫ f₁) =
      toQlim l₁ f₁ := by
      ext A s; let eD := (bcE (D.map_comp g f₁) ≪≫ bcC (D.map g) (D.map f₁)).app A.unop.left; let ψ₂
        := ψL l₂ (g ≫ f₁); let ψ₁ := ψL l₁ f₁; let eStep := pψ (D.map g) (D.map f₁) (D.map_comp g
        f₁).symm G₀; let x₁ := pU (c.π.app l₂) _ _ (pU (D.map g) ((eB (D.map f₁)).obj G₀) _ s); let
        ψg := pψ (c.π.app l₂) (D.map g) (c.w g) ((eB (D.map f₁)).obj G₀)
      have hco' : (eB (c.π.app l₂)).map eStep ≫ ψ₂ = ψg ≫ ψ₁ := by
        simpa only [assoc, eStep, ψ₂, ψg, ψ₁, ψL] using cA (· ≫ eL0.hom) (pb_coh_inv (c.π.app l₂)
          (D.map g) (D.map f₁) (c.w g) (D.map_comp g f₁).symm (c.w f₁) (c.w (g ≫ f₁)) G₀)
      have h1 := pbUC (c.π.app l₂) (D.map g) (c.π.app l₁) (c.w g) ((eB (D.map f₁)).obj G₀) ((sbc
        (D.map f₁)).obj A.unop.left) s; rw [cbc_inv_eq g _] at h1; have h3 := (shComp hco' _
        x₁).trans <| (ccA (ψg.hom.app _) (ψ₁.hom.app _) x₁).trans <| (cA (ψ₁.hom.app _) h1).trans
        (shNat ψ₁ (cbc c g _).inv _)
      refine (cA (L.obj.map _) <| (cA (ψ₂.hom.app _) (unit_nat (c.π.app l₂) _ eD.hom _).symm).trans
        (shNat ψ₂ ((sbc (c.π.app l₂)).map eD.hom) _)).trans <| (shMap L _ _ _).trans <| (cA
        (L.obj.map _) <| (cA (ψ₂.hom.app _) (pUNat (c.π.app l₂) eStep _ _)).trans h3).trans <|
        (shMap L _ _ _).trans <| cH (cA (fun φ : _ ⟶ _ ↦ L.obj.map φ.op) ((cA (· ≫ _)
        (coneBaseChangeIso_comp c g f₁ A.unop.left)).trans <| (assoc ..).trans <| (cA (_ ≫ ·)
        (hom_inv_id _)).trans (comp_id _))) _
    have hs₁_ex (a : Ix (n + 1)) : ∃ s₁ : (mkQ l₁ f₁).obj (op (PW a)), (toQlim l₁ f₁).app (op (PW
      a)) s₁ = Pi.π Tlim a z := by
      obtain ⟨h, hh⟩ := hf₁ a (Finset.mem_univ a); subst hh; exact ⟨(step (fa a) h).app (op (PW a))
        (sa a), (cH (cA (fun τ : mkQ (la a) (fa a) ⟶ Qlim ↦ τ.app (op (PW a))) (hstep_lim (fa a) h))
        (sa a)).trans (hsa a)⟩
    choose s₁ hs₁ using hs₁_ex; let T1 (a' : Ix (n + 1)) := (mkQ l₁ f₁).obj (op (PW a')); let cπ :=
      cechComplexFunctor_map_f_π (A := Ab) Wk₀; let z₁ : (C.obj (mkQ l₁ f₁)).X (n + 1) := Pi.lift
      (fun a ↦ (uZ _).symm (s₁ a)) ⟨1⟩
    have hz₁_lim : (C.map (toQlim l₁ f₁)).f (n + 1) z₁ = z := piAb_ext Tlim fun a ↦ (cH (cπ _
      (toQlim l₁ f₁) (n + 1) a) z₁).trans <| (cA ((toQlim l₁ f₁).app (op (PW a))) <| by
        change (Pi.lift (fun a ↦ (uZ _).symm (s₁ a)) ≫ Pi.π T1 a) ⟨1⟩ = s₁ a
        rw [limit.lift_π]; exact (uZ _).apply_symm_apply _).trans (hs₁ a)
    let w₁ := (C.obj (mkQ l₁ f₁)).d (n + 1) (n + 2) z₁; let W1 (b' : Ix (n + 2)) := (mkQ l₁ f₁).obj
      (op (PW b')); let Wlim (b' : Ix (n + 2)) := Qlim.obj (op (PW b')); have hw₁_lim : (C.map
      (toQlim l₁ f₁)).f (n + 2) w₁ = 0 := (cH ((C.map (toQlim l₁ f₁)).comm (n + 1) (n + 2))
      z₁).symm.trans <| (cA _ hz₁_lim).trans hz
    let G₁ := (eB (D.map f₁)).obj G₀
    have hwk (b : Ix (n + 2)) : ∃ (lb : I) (gb : lb ⟶ l₁), pU (D.map gb) G₁ ((sbc (D.map f₁)).obj
      (PW b).left) (Pi.π W1 b w₁) = 0 := by
      let Wb := qbc (D.map f₁) (qMk (PW b).left (qcqs_pi_over Wk₀ hWk₀ (n + 2) b)); refine pbUInj hc
        G₁ Wb _ ?_
      have h0 := (cH (cπ _ (toQlim l₁ f₁) (n + 2) b) w₁).symm.trans <| (cA (Pi.π Wlim b)
        hw₁_lim).trans (map_zero _)
      apply (ccB ((ψL l₁ f₁).hom.app _)).1; refine Eq.trans ?_ (map_zero _).symm
      exact ((shMap L _ _ _).trans (by rw [inv_hom_id, op_id, L.obj.map_id]; rfl)).symm.trans <| (cA
        (L.obj.map (cbc c f₁ (PW b).left).inv.op) h0).trans (map_zero _)
    choose lb gb hgb using hwk; obtain ⟨l₂, g₂, hg₂⟩ := cofiltBnd (Finset.univ : Finset (Ix (n +
      2))) l₁ lb gb; let z₂ := (C.map (step f₁ g₂)).f (n + 1) z₁
    have hz₂ : (C.obj (mkQ l₂ (g₂ ≫ f₁))).d (n + 1) (n + 2) z₂ = 0 := by
      rw [show (C.obj (mkQ l₂ (g₂ ≫ f₁))).d _ _ z₂ = (C.map (step f₁ g₂)).f (n + 2) w₁ from cH
        ((C.map (step f₁ g₂)).comm (n + 1) (n + 2)) z₁]; refine piAb_ext (fun b' : Ix (n + 2) ↦ (mkQ
        l₂ (g₂ ≫ f₁)).obj (op (PW b'))) fun b ↦ ?_; obtain ⟨hb, hhb⟩ := hg₂ b (Finset.mem_univ b)
      have hu0 : pU (D.map g₂) G₁ ((sbc (D.map f₁)).obj (PW b).left) (Pi.π W1 b w₁) = 0 := by
        have hp := pbUC (D.map hb) (D.map (gb b)) (D.map g₂) (by rw [← D.map_comp, hhb]) G₁ ((sbc
          (D.map f₁)).obj (PW b).left) (Pi.π W1 b w₁); have h0 : ((eB (D.map g₂)).obj G₁).obj.map
          ((bcC (D.map hb) (D.map (gb b))).inv.app _ ≫ (bcE (by rw [← D.map_comp, hhb])).hom.app
          _).op (pU (D.map g₂) G₁ _ (Pi.π W1 b w₁)) = 0 := hp.symm.trans <| (cA _ ((cA _ (hgb
          b)).trans (AddMonoidHom.map_zero _))).trans (AddMonoidHom.map_zero _)
        exact (ccB (((eB (D.map g₂)).obj _).obj.map _)).1 (h0.trans (AddMonoidHom.map_zero _).symm)
      let f_s := (pψ (D.map g₂) (D.map f₁) (D.map_comp g₂ f₁).symm G₀).hom.app _ ≫ ((eB (D.map (g₂ ≫
        f₁))).obj G₀).obj.map ((bcE (D.map_comp g₂ f₁) ≪≫ bcC (D.map g₂) (D.map f₁)).hom.app (PW
        b).left).op; exact ((cH (cπ _ (step f₁ g₂) (n + 2) b) w₁).trans ((cA f_s hu0).trans
        f_s.hom.map_zero)).trans (map_zero _).symm
    have hEx₂ : (C.obj (mkQ l₂ (g₂ ≫ f₁))).ExactAt (n + 1) := by
      let d := D.map (g₂ ≫ f₁)
      have hP₂ (r) (a : Ix r) : IsIso (piComparison (Over.post (sbc d)) fun j ↦ Wk₀ (a j)) := by
        have := preservesFiniteLimits_smallEtaleBaseChange d; have := presProdOver (sbc d) Zk₀.obj
          (r + 1); exact inferInstance
      dsimp only [C, mkQ]; rw [Functor.exactAt_cechComplexFunctor_obj_comp_iff (Over.post (sbc d))
        Wk₀ _ hP₂ (n + 1)]; have : Etale (p l₂) := hpEt l₂; have hI1 : Injective ((eB (p l₂)).obj
        I_sh) := Injective.of_iso ((Adjunction.leftAdjointUniq (eA (p l₂)) ((p
        l₂).smallEtaleAdjunction Ab)).symm.app I_sh) (injective_smallEtalePullback_of_etale (p l₂)
        I_sh); have hI2 : Injective ((eB d).obj G₀) := Injective.of_iso ((bC d (p k₀)).symm.app I_sh
        ≪≫ (bE (hp (g₂ ≫ f₁))).app I_sh).symm hI1; have hI3 : Injective (((eB d).obj G₀).over ((sbc
        d).obj Zk₀.obj)) := ((CategoryTheory.Over.forget _).sheafAdjunctionContinuous Ab _
        _).map_injective _ hI2; have : Injective (((eB d).obj G₀).over ((sbc d).obj Zk₀.obj)).obj :=
        (sheafificationAdjunction _ _).map_injective _ hI3; exact
        exactAt_cechComplexFunctor_obj_of_injective _ _ n
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).mp ((HomologicalComplex.exactAt_iff' _ n _ _
      (by simp) (by simp)).mp hEx₂) z₂ hz₂; refine ⟨(C.map (toQlim l₂ (g₂ ≫ f₁))).f n y, ?_⟩
    have hcomp : (C.map (step f₁ g₂)).f (n + 1) ≫ (C.map (toQlim l₂ (g₂ ≫ f₁))).f (n + 1) = (C.map
      (toQlim l₁ f₁)).f (n + 1) :=
      (by rw [← HomologicalComplex.comp_f, ← C.map_comp, hstep_lim f₁ g₂])
    exact (ccA _ _ y).symm.trans <| (cH ((C.map (toQlim l₂ (g₂ ≫ f₁))).comm n (n + 1)) y).trans <|
      (ccA _ _ y).trans <| (cA ((C.map (toQlim l₂ (g₂ ≫ f₁))).f (n + 1)) hy).trans <|
        (ccA _ _ z₁).symm.trans <| (cH hcomp z₁).trans hz₁_lim
  let i₀ : I := IsCofiltered.nonempty.some; have hTop : P (eT c.pt) := ⟨i₀, qTop (D.obj i₀), ⟨(tBC
    (c.π.app i₀)).uniqueUpToIso (tET c.pt)⟩⟩; have := subsingleton_H'_of_cech_exact P Cov hRef hProd
    L hCech q (eT c.pt) hTop; exact (Sheaf.cohomologyPresheafObjIsoH L (q + 1) (tET
    c.pt)).addCommGroupIsoToAddEquiv.symm.subsingleton
end PullbackFilteredLimit
section StrictLocalAlpha
section Base
variable (R Ω : Type u) [CommRing R] [Field Ω] [Algebra R Ω]
private abbrev sB₀ : Neighbourhood R Ω := Neighbourhood.mk' R (Algebra.ofId R Ω)

private abbrev sI : (SmallModel (Neighbourhood R Ω))ᵒᵖ := op ((eSM _).functor.obj (sB₀ R Ω))

private def sE : (sB R Ω).obj (sI R Ω) ≅ Spec (.of R) := Scheme.Spec.mapIso ((forget₂ _
  CommRingCat.{u}).mapIso ((algebraFunctor R Ω).mapIso ((eSM _).unitIso.symm.app (sB₀ R
  Ω)))).op.symm

private lemma sHc : (sC R Ω).π.app (sI R Ω) ≫ (sE R Ω).hom = Spec.map (crH (algebraMap R (algebra R
  Ω))) := by
  dsimp [slBaseC, sE]; change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1; ext r;
    exact (stage_hom_apply R Ω ((eSM _).unitIso.symm.app (sB₀ R Ω)).inv r).trans ((stage R Ω (sB₀ R
    Ω)).commutes r)

private lemma sDm (k : Over (sI R Ω)) : (sB R Ω).map k.hom ≫ (sE R Ω).hom = Spec.map (crH
  (algebraMap R ((eSM (Neighbourhood R Ω)).inverse.obj k.left.unop).obj.left)) := by
  dsimp [slBaseD, sE]; change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp]; congr 1; ext r;
    exact (((eSM _).unitIso.symm.app (sB₀ R Ω)).inv ≫ (eSM _).inverse.map
    k.hom.unop).hom.left.hom.commutes r
end Base
variable {X Y : Scheme.{u}} (f : X ⟶ Y) {R : Type u} (Ω : Type u) [CommRing R] [Field Ω] [Algebra R
  Ω] (ι : Spec (.of R) ⟶ Y)
private local instance instSL_filt : IsFiltered (SmallModel (Neighbourhood R Ω)) :=
  IsFiltered.of_equivalence (eSM _)

private local instance instSL_aff (i) : IsAffine ((sB R Ω).obj i) := by
  dsimp [sB, slBaseD]; exact inferInstance

private local instance instSL_affH {i j} (α : i ⟶ j) : IsAffineHom ((sB R Ω).map α) := inferInstance

private abbrev sYsh := Spec.map (crH (algebraMap R (algebra R Ω))) ≫ ι

private abbrev sU := pullback.snd f ((sE R Ω).hom ≫ ι)

private abbrev sD := pullbackDiagram (sB R Ω) (sI R Ω) (sU f Ω ι)

private abbrev sX := pullbackCone (sB R Ω) (sC R Ω) (sI R Ω) (sU f Ω ι)

private abbrev sP (k : Over (sI R Ω)) : (sD f Ω ι).obj k ⟶ X := pullback.snd ((sB R Ω).map k.hom)
  (sU f Ω ι) ≫ pullback.fst f ((sE R Ω).hom ≫ ι)

private abbrev sL : (sX f Ω ι).pt ⟶ X := pullback.snd ((sC R Ω).π.app (sI R Ω)) (sU f Ω ι) ≫
  pullback.fst f ((sE R Ω).hom ≫ ι)

private lemma sHp {k₁ k₂} (α : k₁ ⟶ k₂) : (sD f Ω ι).map α ≫ sP f Ω ι k₂ = sP f Ω ι k₁ :=
  pbBaseMap_snd_assoc ((sB R Ω).map α.left) (by rw [← (sB R Ω).map_comp, Over.w α]) (sU f Ω ι) _

private lemma sHL (k : Over (sI R Ω)) : (sX f Ω ι).π.app k ≫ sP f Ω ι k = sL f Ω ι :=
  pbBaseMap_snd_assoc ((sC R Ω).π.app k.left) ((sC R Ω).w k.hom) (sU f Ω ι) _

private lemma sPb : IsPullback (sL f Ω ι) (pullback.fst ((sC R Ω).π.app (sI R Ω)) (sU f Ω ι)) f
  (sYsh Ω ι) := by
  have h1 := ((IsPullback.of_hasPullback ((sC R Ω).π.app (sI R Ω)) (sU f Ω ι)).flip).paste_horiz
    (IsPullback.of_hasPullback f ((sE R Ω).hom ≫ ι)); rwa [(assoc ..).symm.trans (cA (· ≫ ι) (sHc R
    Ω))] at h1

private def sEP (G : EtSh X) (k : Over (sI R Ω)) : (eB ((sX f Ω ι).π.app k)).obj ((eB (sP f Ω ι
  k)).obj G) ≅ (eB (sL f Ω ι)).obj G := (bC ((sX f Ω ι).π.app k) (sP f Ω ι k)).symm.app G ≪≫ (bE
  (sHL f Ω ι k)).app G
variable [IsOpenImmersion ι]
private lemma sEG (k : Over (sI R Ω)) : Etale ((sB R Ω).map k.hom ≫ (sE R Ω).hom ≫ ι) := by
  rw [← assoc, sDm R Ω k]; exact MorphismProperty.comp_mem (@Etale) _ _
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr ((RingHom.etale_algebraMap (R := R) (S :=
    _)).mpr ((eSM _).inverse.obj k.left.unop).etale)) inferInstance

private abbrev sG (k : Over (sI R Ω)) : Y.Etale :=
  have := sEG Ω ι k; etMk ((sB R Ω).map k.hom ≫ (sE R Ω).hom ≫ ι)

private lemma sPK (k : Over (sI R Ω)) : IsPullback (sP f Ω ι k) (pullback.fst ((sB R Ω).map k.hom)
  (sU f Ω ι)) f (sG Ω ι k).hom := ((IsPullback.of_hasPullback ((sB R Ω).map k.hom) (sU f Ω
  ι)).flip).paste_horiz (IsPullback.of_hasPullback f ((sE R Ω).hom ≫ ι))

private lemma sEPt (k : Over (sI R Ω)) : Etale (sP f Ω ι k) := MorphismProperty.of_isPullback (sPK f
  Ω ι k).flip (sEG Ω ι k)

private abbrev sUk (k : Over (sI R Ω)) : X.Etale := have := sEPt f Ω ι k; etMk (sP f Ω ι k)

private def sEX (k : Over (sI R Ω)) : sUk f Ω ι k ≅ (sbc f).obj (sG Ω ι k) :=
  let := sEPt f Ω ι k; MorphismProperty.Over.isoMk ((sPK f Ω ι k).isoPullback ≪≫ (pbI f (sG Ω ι
    k)).symm) ((pbI_inv_fst f (sG Ω ι k) _).trans (IsPullback.isoPullback_hom_fst _))

private lemma sEXp (k : Over (sI R Ω)) : (sEX f Ω ι k).hom.left ≫ sbcP f (sG Ω ι k) = pullback.fst
  ((sB R Ω).map k.hom) (sU f Ω ι) := (pbI_inv_snd f (sG Ω ι k) _).trans
  (IsPullback.isoPullback_hom_snd _)

private def sDU (k : Over (sI R Ω)) : eT ((sD f Ω ι).obj k) ⟶ (sbc (sP f Ω ι k)).obj (sUk f Ω ι k)
  :=
  let := sEPt f Ω ι k; let Uk : X.Etale := etMk (sP f Ω ι k); oMk (pullback.lift (eT ((sD f Ω ι).obj
    k)).hom (eT ((sD f Ω ι).obj k)).hom rfl ≫ (pbI (sP f Ω ι k) Uk).inv) ((pbI_inv_fst _ Uk _).trans
    (pullback.lift_fst ..)) trivial

private lemma sDUp (k : Over (sI R Ω)) : (sDU f Ω ι k).left ≫ sbcP (sP f Ω ι k) (sUk f Ω ι k) = (eT
  ((sD f Ω ι).obj k)).hom :=
  let := sEPt f Ω ι k; (pbI_inv_snd _ _ _).trans (pullback.lift_snd ..)

private def sTS (G : EtSh X) (k : Over (sI R Ω)) : ((eF f).obj G).obj.obj (op (sG Ω ι k)) ≅ ((eB (sP
  f Ω ι k)).obj G).obj.obj (op (eT ((sD f Ω ι).obj k))) := by
  let := sEPt f Ω ι k; let Uk : X.Etale := etMk (sP f Ω ι k); let eSl := ((slRA Uk).leftAdjointUniq
    (eA (sP f Ω ι k))).app G; let eTop := (tET ((sD f Ω ι).obj k)).uniqueUpToIso
    (Scheme.Etale.mkIdTerminal _); let eIdUk : etMk (𝟙 ((sD f Ω ι).obj k) ≫ sP f Ω ι k) ≅ Uk :=
    MorphismProperty.Over.isoMk (Iso.refl _) (id_comp _).symm; exact G.obj.mapIso (sEX f Ω ι k).op
    ≪≫ G.obj.mapIso eIdUk.op ≪≫ (eqToIso (smallEtaleSliceRestrict_obj_obj X Uk G (op (etMk (𝟙
    _))))).symm ≪≫ ((smallEtaleSliceRestrict X Uk Ab).obj G).obj.mapIso eTop.op ≪≫ (sheafToPresheaf
    _ Ab ⋙ (evaluation _ _).obj (op (eT ((sD f Ω ι).obj k)))).mapIso eSl

private lemma sHd (G : EtSh X) (k : Over (sI R Ω)) (s : ((eF f).obj G).obj.obj (op (sG Ω ι k))) :
  (sTS f Ω ι G k).hom s = ((eB (sP f Ω ι k)).obj G).obj.map (sDU f Ω ι k).op (pU (sP f Ω ι k) G (sUk
  f Ω ι k) (G.obj.map (sEX f Ω ι k).hom.op s)) := by
  have := sEPt f Ω ι k; let Pk := sP f Ω ι k; let Uk : X.Etale := etMk Pk; let DU := sDU f Ω ι k;
    let eSl := ((slRA Uk).leftAdjointUniq (eA Pk)).app G; let s1 : G.obj.obj (op Uk) := G.obj.map
    (sEX f Ω ι k).hom.op s; let eTop := (tET ((sD f Ω ι).obj k)).uniqueUpToIso
    (Scheme.Etale.mkIdTerminal _); let eIdUk : etMk (𝟙 ((sD f Ω ι).obj k) ≫ Pk) ≅ Uk :=
    MorphismProperty.Over.isoMk (Iso.refl _) (id_comp _).symm; have h1 : (((slRA Uk).unit.app
    G).hom.app (op Uk) ≫ ((eF Pk).map eSl.hom).hom.app (op Uk)) s1 = pU Pk G Uk s1 := cH (cA (fun η
    : G ⟶ _ ↦ η.hom.app (op Uk)) (Adjunction.unit_leftAdjointUniq_hom_app (slRA Uk) (eA Pk) G)) s1;
    have hsec : (sTS f Ω ι G k).hom s = eSl.hom.hom.app (op (eT ((sD f Ω ι).obj k)))
    (((smallEtaleSliceRestrict X Uk Ab).obj G).obj.map eTop.hom.op ((eqToIso
    (smallEtaleSliceRestrict_obj_obj X Uk G (op (etMk (𝟙 _))))).inv (G.obj.map eIdUk.hom.op s1))) :=
    rfl; refine Eq.symm <| (cA (((eB Pk).obj G).obj.map DU.op) (h1.symm.trans (ccA _ _ s1))).trans
    <| (shNat eSl.hom DU _).symm.trans <| (cA (eSl.hom.hom.app _) ?_).trans hsec.symm
  let hT := smallEtaleSliceRestrict_obj_obj X Uk G (op (eT ((sD f Ω ι).obj k))); let hU :=
    smallEtaleSliceRestrict_obj_obj X Uk G (op ((sbc Pk).obj Uk)); let hI :=
    smallEtaleSliceRestrict_obj_obj X Uk G (op (etMk (𝟙 _))); let eT0 := ConcreteCategory.hom
    (eqToHom hT.symm); have hL := (cH (smallEtaleSliceRestrict_obj_map X Uk G DU.op) (((slRA
    Uk).unit.app G).hom.app (op Uk) s1)).trans <| (ccA ..).trans <| (ccA ..).trans <| cA eT0 <| (cA
    (G.obj.map _) ((cA (ConcreteCategory.hom (eqToHom hU)) (cH (slRAu Uk G Uk) s1)).trans <| (ccA _
    _ s1).symm.trans <| cH ((assoc ..).trans <| (cA (_ ≫ ·) (eqToHom_trans _ _)).trans (comp_id _))
    s1)).trans (shMap G _ _ s1)
  have hR := (cH (smallEtaleSliceRestrict_obj_map X Uk G eTop.hom.op) ((eqToIso hI).inv (G.obj.map
    eIdUk.hom.op s1))).trans <| (ccA ..).trans <| (ccA ..).trans <| cA eT0 <| (cA (G.obj.map _)
    ((ccA (eqToIso hI).inv (eqToHom hI) _).symm.trans (cH (eqToHom_trans hI.symm hI) _))).trans
    (shMap G _ _ s1)
  have hmEq : ((X.etaleLocalizationFunctor Uk).map DU).left ≫ (slLA Uk).counit.app Uk =
    ((X.etaleLocalizationFunctor Uk).map eTop.hom).left ≫ eIdUk.hom := MorphismProperty.Over.Hom.ext
    <| ((cA (DU.left ≫ ·) (slLAc Uk Uk)).trans (sDUp f Ω ι k)).trans ((comp_id _).trans
    (MorphismProperty.Over.w eTop.hom)).symm
  exact hL.trans <| (cA eT0 (cH (cA (fun φ : _ ⟶ Uk ↦ G.obj.map φ.op) hmEq) s1)).trans hR.symm

private lemma sHT (G : EtSh X) {T : Scheme.{u}} (k : Over (sI R Ω)) (m : T ⟶ (sD f Ω ι).obj k) (q :
  T ⟶ X) (hm : m ≫ sP f Ω ι k = q) (γ : eT T ⟶ (sbc q).obj ((sbc f).obj (sG Ω ι k))) (hγ : γ.left ≫
  sbcP q _ ≫ sbcP f (sG Ω ι k) = (eT T).hom ≫ m ≫ pullback.fst ((sB R Ω).map k.hom) (sU f Ω ι)) (s :
  ((eF f).obj G).obj.obj (op (sG Ω ι k))) : ((eB q).obj G).obj.map γ.op (pU q G ((sbc f).obj (sG Ω ι
  k)) s) = ((eB q).obj G).obj.map ((tBC m).from (eT T)).op ((pψ m (sP f Ω ι k) hm G).hom.app _ (pU m
  ((eB (sP f Ω ι k)).obj G) _ ((sTS f Ω ι G k).hom s))) := by
  have := sEPt f Ω ι k; let Pk := sP f Ω ι k; let Uk : X.Etale := etMk Pk; let DU := sDU f Ω ι k;
    let EX := sEX f Ω ι k; let s' : G.obj.obj (op ((sbc f).obj (sG Ω ι k))) := s; let ψm := pψ m Pk
    hm G; have hR1 := cA (((eB q).obj G).obj.map ((tBC m).from (eT T)).op) <| cA (ψm.hom.app _) <|
    (cA (pU m ((eB Pk).obj G) _) (sHd f Ω ι G k s)).trans (unit_nat m ((eB Pk).obj G) DU (pU Pk G Uk
    (G.obj.map EX.hom.op s'))).symm
  have hR4 := (cA (((eB q).obj G).obj.map ((bcC m Pk).inv.app Uk ≫ (bcE hm).hom.app Uk).op)
    (unit_nat q G EX.hom s').symm).trans (shMap ((eB q).obj G) _ _ _); refine Eq.symm <| hR1.trans
    <| (cA _ ((shNat ψm ((sbc m).map DU) _).trans <| (cA _ ((pbUC m Pk q hm G Uk (G.obj.map
    EX.hom.op s')).trans hR4)).trans (shMap ((eB q).obj G) _ _ _))).trans <| (shMap ((eB q).obj G) _
    _ _).trans <| cH (cA (fun φ : _ ⟶ _ ↦ ((eB q).obj G).obj.map φ.op) (sbc_double_ext q f ?_)) _
  refine (?_ : _ = (eT T).hom ≫ m ≫ pullback.fst ((sB R Ω).map k.hom) (sU f Ω ι)).trans hγ.symm
  change (((tBC m).from (eT T)).left ≫ ((sbc m).map DU).left ≫ (((bcC m Pk).inv.app Uk).left ≫ ((bcE
    hm).hom.app Uk).left) ≫ ((sbc q).map EX.hom).left) ≫ sbcP q _ ≫ sbcP f (sG Ω ι k) = _; let pf :=
    pullback.fst ((sB R Ω).map k.hom) (sU f Ω ι); have h1 := sEXp f Ω ι k; have h2 := sDUp f Ω ι k
  have hA := (smallEtaleBaseChange_map_proj_assoc q EX.hom (sbcP f (sG Ω ι k))).trans (cA (_ ≫ ·)
    h1); have hB := bcE_hom_proj_assoc hm Uk pf; have hC := bcC_inv_proj_assoc m Pk Uk pf
  have hD := ((smallEtaleBaseChange_map_proj_assoc m DU (sbcP Pk Uk ≫ pf)).trans <| (cA (_ ≫ ·)
    ((assoc ..).symm.trans (cA (· ≫ pf) h2))).trans <| (assoc ..).symm.trans (cA (· ≫ pf)
    (smallEtaleBaseChangeProj_comp_hom m _))).trans (assoc ..)
  exact (assoc ..).trans <| (cA (_ ≫ ·) <| (assoc ..).trans <| (cA (_ ≫ ·) <| (assoc ..).trans <|
    (cA (_ ≫ ·) <| (assoc ..).trans <| (cA (_ ≫ ·) hA).trans hB).trans hC).trans hD).trans <|
    (assoc ..).symm.trans (cA (· ≫ m ≫ pf) (MorphismProperty.Over.w ((tBC m).from (eT T))))
variable [IsSepClosed Ω]
private abbrev sΦ := Scheme.pointSmallEtale (Spec.map (crH (algebraMap R Ω)) ≫ ι)

private def sLV (V : Y.Etale) (v : (sΦ Ω ι).fiber.obj V) : Spec (.of (algebra R Ω)) ⟶ V.left :=
  (exUniqSL ι V v.left (Over.w v)).choose

omit [IsOpenImmersion ι] in private lemma sLVn {V W : Y.Etale} (φ : V ⟶ W) (v) : sLV Ω ι V v ≫
  φ.left = sLV Ω ι W ((sΦ Ω ι).fiber.map φ v) := (exUniqSL ι W _ (Over.w _)).choose_spec.2 (sLV Ω ι
  V v ≫ φ.left) ⟨(assoc ..).trans <| (cA (_ ≫ ·) (MorphismProperty.Over.w φ)).trans (exUniqSL ι V
  v.left (Over.w v)).choose_spec.1.1, (assoc ..).symm.trans (cA (· ≫ φ.left) (exUniqSL ι V v.left
  (Over.w v)).choose_spec.1.2)⟩

private def sCF (V : Y.Etale) (v : (sΦ Ω ι).fiber.obj V) : (eT (sX f Ω ι).pt).left ⟶ ((sbc f).obj
  V).left := pullback.lift ((eT (sX f Ω ι).pt).hom ≫ sL f Ω ι) ((eT (sX f Ω ι).pt).hom ≫
  pullback.fst ((sC R Ω).π.app (sI R Ω)) (sU f Ω ι) ≫ sLV Ω ι V v) ((assoc ..).trans <| (cA (_ ≫ ·)
  ((sPb f Ω ι).w.trans <| (cA (_ ≫ ·) (exUniqSL ι V v.left (Over.w v)).choose_spec.1.1.symm).trans
  (assoc ..).symm)).trans (assoc ..).symm) ≫ (pbI f V).inv

private def sBC (V : Y.Etale) (v : (sΦ Ω ι).fiber.obj V) : eT (sX f Ω ι).pt ⟶ (sbc (sL f Ω ι)).obj
  ((sbc f).obj V) := by
  let T := eT (sX f Ω ι).pt; have hc : sCF f Ω ι V v ≫ ((sbc f).obj V).hom = T.hom ≫ sL f Ω ι :=
    (pbI_inv_fst f V _).trans (pullback.lift_fst ..); exact oMk (pullback.lift T.hom (sCF f Ω ι V v)
    hc.symm ≫ (pbI (sL f Ω ι) ((sbc f).obj V)).inv) ((pbI_inv_fst _ _ _).trans (pullback.lift_fst
    ..)) trivial

omit [IsOpenImmersion ι] in private lemma sBCp2 (V : Y.Etale) (v) : (sBC f Ω ι V v).left ≫
  sbcP (sL f Ω ι) ((sbc f).obj V) ≫ sbcP f V = (eT (sX f Ω ι).pt).hom ≫ pullback.fst ((sC R
  Ω).π.app (sI R Ω)) (sU f Ω ι) ≫ sLV Ω ι V v := (assoc ..).symm.trans <| (cA (· ≫ sbcP f V)
  ((pbI_inv_snd _ _ _).trans (pullback.lift_snd ..))).trans <| (pbI_inv_snd f V _).trans
  (pullback.lift_snd ..)

omit [IsOpenImmersion ι] in private lemma sBCn {V W : Y.Etale} (φ : V ⟶ W) (v) : sBC f Ω ι V v ≫
  (sbc (sL f Ω ι)).map ((sbc f).map φ) = sBC f Ω ι W ((sΦ Ω ι).fiber.map φ v) :=
  let b := (sBC f Ω ι V v).left; sbc_double_ext (sL f Ω ι) f <| (assoc ..).trans <| (cA (b ≫ ·)
  (smallEtaleBaseChange_map_proj_assoc (sL f Ω ι) ((sbc f).map φ) (sbcP f W))).trans <| (cA (b ≫
  sbcP (sL f Ω ι) _ ≫ ·) (smallEtaleBaseChange_map_proj f φ)).trans <| (cA (b ≫ ·) (assoc ..).symm
  ).trans <| (assoc ..).symm.trans <| (cA (· ≫ φ.left) (sBCp2 f Ω ι V v)).trans <| (assoc ..
  ).trans <| (cA ((eT (sX f Ω ι).pt).hom ≫ ·) ((assoc ..).trans (cA (pullback.fst _ _ ≫ ·) (sLVn Ω ι
  φ v)))).trans (sBCp2 f Ω ι W _).symm

private def sAl : eF f ⋙ (sΦ Ω ι).sheafFiber ⟶ eB (sL f Ω ι) ⋙ sheafToPresheaf (sX f Ω
  ι).pt.smallEtaleTopology Ab ⋙ (evaluation (sX f Ω ι).pt.Etaleᵒᵖ Ab).obj (op (eT (sX f Ω ι).pt))
  where
  app G := (sΦ Ω ι).presheafFiberDesc (P := ((eF f).obj G).obj) (fun V v ↦ pU (sL f Ω ι) G ((sbc
    f).obj V) ≫ ((eB (sL f Ω ι)).obj G).obj.map (sBC f Ω ι V v).op) fun {V W} φ v ↦ (assoc
    ..).symm.trans <| (cA (· ≫ _) (((eA (sL f Ω ι)).unit.app G).hom.naturality ((sbc f).map
    φ).op)).trans <| (assoc ..).trans <| cA (_ ≫ ·) <| (((eB (sL f Ω ι)).obj G).obj.map_comp ((sbc
    (sL f Ω ι)).map ((sbc f).map φ)).op (sBC f Ω ι V v).op).symm.trans <| (cA (fun ψ : _ ⟶ _ ↦ ((eB
    (sL f Ω ι)).obj G).obj.map ψ) (op_comp (f := sBC f Ω ι V v) (g := (sbc (sL f Ω ι)).map ((sbc
    f).map φ))).symm).trans <| cA (fun ψ : _ ⟶ _ ↦ ((eB (sL f Ω ι)).obj G).obj.map ψ.op) (sBCn f Ω ι
    φ v)
  naturality {G₁ G₂} ψ := by
    let Φ := sΦ Ω ι; change Φ.presheafFiber.map ((eF f).map ψ).hom ≫ _ = _ ≫ ((eB (sL f Ω ι)).map
      ψ).hom.app _; refine Φ.presheafFiber_hom_ext fun V v ↦ ?_; rw [reassoc_of%
      (Φ.toPresheafFiber_naturality ((eF f).map ψ).hom V v), Φ.toPresheafFiber_presheafFiberDesc _ _
      V v, Φ.toPresheafFiber_presheafFiberDesc_assoc _ _ V v]; have hnat : ψ.hom.app (op ((sbc
      f).obj V)) ≫ pU (sL f Ω ι) G₂ ((sbc f).obj V) = pU (sL f Ω ι) G₁ ((sbc f).obj V) ≫ ((eB (sL f
      Ω ι)).map ψ).hom.app _ := cA (fun η : G₁ ⟶ _ ↦ η.hom.app (op ((sbc f).obj V))) ((eA (sL f Ω
      ι)).unit.naturality ψ)
    exact (assoc ..).symm.trans <| (cA (· ≫ _) hnat).trans <| (assoc ..).trans <| cA (_ ≫ ·) (((eB
      (sL f Ω ι)).map ψ).hom.naturality (sBC f Ω ι V v).op).symm

private def sGP (k : Over (sI R Ω)) : (sΦ Ω ι).fiber.obj (sG Ω ι k) :=
  let B := (eSM (Neighbourhood R Ω)).inverse.obj k.left.unop; Over.homMk (Spec.map (crH
    B.point.toRingHom)) <| (cA (Spec.map (crH B.point.toRingHom) ≫ ·) ((assoc ..).symm.trans (cA (·
    ≫ ι) (sDm R Ω k)))).trans <| (assoc ..).symm.trans <| cA (· ≫ ι) <| (Spec.map_comp _
    _).symm.trans <| cA Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ B.point.commutes r))

private lemma sCG (V : Y.Etale) (v : (sΦ Ω ι).fiber.obj V) : ∃ (k : Over (sI R Ω)) (φ : sG Ω ι k ⟶
  V), (sΦ Ω ι).fiber.map φ (sGP Ω ι k) = v := by
  let eM := eSM (Neighbourhood R Ω); obtain ⟨B, _, _, _, pt, m, hm_w, hm_v⟩ :=
    exists_affineEtale_nbhd ι V v.left (Over.w v); let NB : Neighbourhood R Ω := Neighbourhood.mk' B
    pt; let k : Over (sI R Ω) := Over.mk (f := (eM.functor.map (Neighbourhood.homMk' (Algebra.ofId R
    B) (by ext) : (sB₀ R Ω) ⟶ NB)).op); let eNB : (sB R Ω).obj k.left ≅ Spec (.of B) :=
    Scheme.Spec.mapIso ((forget₂ _ CommRingCat.{u}).mapIso ((algebraFunctor R Ω).mapIso
    (eM.unitIso.app NB))).op
  have hm_w' : (eNB.hom ≫ m) ≫ V.hom = (sG Ω ι k).hom := by
    change (eNB.hom ≫ m) ≫ V.hom = (sB R Ω).map k.hom ≫ (sE R Ω).hom ≫ ι; rw [assoc, hm_w, ← assoc,
      ← assoc _ (sE R Ω).hom ι, sDm R Ω k]; congr 1; dsimp [eNB]; change Spec.map _ ≫ Spec.map _ =
      _; rw [← Spec.map_comp]; congr 1; ext r; exact (eM.unitIso.hom.app NB).hom.left.hom.commutes r
  refine ⟨k, oMk (eNB.hom ≫ m) hm_w' trivial, Over.OverMorphism.ext ?_⟩
  exact (assoc ..).symm.trans <| (cA (· ≫ m) <| (Spec.map_comp _ _).symm.trans <| cA Spec.map
    (CommRingCat.hom_ext (RingHom.ext fun b ↦ (Neighbourhood.point_hom_apply (eM.unitIso.hom.app NB)
    b).trans (congrFun (congrArg DFunLike.coe (Neighbourhood.point_mk' B pt)) b)))).trans hm_v

private lemma sHGP {k' k : Over (sI R Ω)} (β : k' ⟶ k) : (sΦ Ω ι).fiber.map (oMk ((sB R Ω).map
  β.left) (by
      change (sB R Ω).map β.left ≫ (sB R Ω).map k.hom ≫ (sE R Ω).hom ≫ ι = (sB R Ω).map k'.hom ≫ (sE
        R Ω).hom ≫ ι
      rw [← assoc, ← (sB R Ω).map_comp, Over.w β]) trivial) (sGP Ω ι k') = sGP Ω ι k :=
  Over.OverMorphism.ext <| (Spec.map_comp _ _).symm.trans <| cA Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun b ↦ Neighbourhood.point_hom_apply ((eSM _).inverse.map β.left.unop) b))

private lemma sHα (G : EtSh X) (k : Over (sI R Ω)) (s : ((eF f).obj G).obj.obj (op (sG Ω ι k))) :
  (sAl f Ω ι).app G ((sΦ Ω ι).toPresheafFiber (sG Ω ι k) (sGP Ω ι k) ((eF f).obj G).obj s) = ((eB
  (sL f Ω ι)).obj G).obj.map ((tBC ((sX f Ω ι).π.app k)).from (eT (sX f Ω ι).pt)).op ((sEP f Ω ι G
  k).hom.hom.app _ (pU ((sX f Ω ι).π.app k) ((eB (sP f Ω ι k)).obj G) _ ((sTS f Ω ι G k).hom s))) :=
  by
  have hcb : (sC R Ω).π.app k.left = sLV Ω ι (sG Ω ι k) (sGP Ω ι k) := (exUniqSL ι (sG Ω ι k) (sGP Ω
    ι k).left (Over.w _)).choose_spec.2 _ ⟨(assoc ..).symm.trans <| (cA (· ≫ (sE R Ω).hom ≫ ι) ((sC
    R Ω).w k.hom)).trans <| (assoc ..).symm.trans (cA (· ≫ ι) (sHc R Ω)), (Spec.map_comp _
    _).symm.trans <| cA Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun b ↦ toTarget_stage_apply
    R Ω ((eSM (Neighbourhood R Ω)).inverse.obj k.left.unop) b⟩; refine (cH ((sΦ Ω
    ι).toPresheafFiber_presheafFiberDesc _ _ (sG Ω ι k) (sGP Ω ι k)) s).trans ?_; exact sHT f Ω ι G
    k ((sX f Ω ι).π.app k) (sL f Ω ι) (sHL f Ω ι k) (sBC f Ω ι (sG Ω ι k) (sGP Ω ι k)) ((sBCp2 f Ω ι
    (sG Ω ι k) (sGP Ω ι k)).trans <| cA ((eT (sX f Ω ι).pt).hom ≫ ·) <| (cA (_ ≫ ·) hcb.symm).trans
    (pbBaseMap_fst ((sC R Ω).π.app k.left) ((sC R Ω).w k.hom) (sU f Ω ι)).symm) s

private local instance instSL_da {k₁ k₂} (α : k₁ ⟶ k₂) : IsAffineHom ((sD f Ω ι).map α) :=
  isAffineHom_pullbackDiagram_map (sB R Ω) (sI R Ω) (sU f Ω ι) α
variable [QuasiCompact f] [QuasiSeparated f]
private local instance instSL_pbC : CompactSpace ↥(pullback f ((sE R Ω).hom ≫ ι)) :=
  QuasiCompact.compactSpace_of_compactSpace (sU f Ω ι)

private local instance instSL_pbQ : QuasiSeparatedSpace ↥(pullback f ((sE R Ω).hom ≫ ι)) :=
  quasiSeparatedSpace_of_quasiSeparated (sU f Ω ι)

private local instance instSL_dc (k) : CompactSpace ((sD f Ω ι).obj k) :=
  compactSpace_pullbackDiagram_obj (sB R Ω) (sI R Ω) (sU f Ω ι) k

private local instance instSL_dq (k) : QuasiSeparatedSpace ((sD f Ω ι).obj k) :=
  quasiSeparatedSpace_pullbackDiagram_obj (sB R Ω) (sI R Ω) (sU f Ω ι) k

private def sHX : IsLimit (sX f Ω ι) := isLimitPullbackCone (sB R Ω) (sC R Ω) (slBaseL R Ω) (sI R Ω)
  (sU f Ω ι)

private lemma sAi (G : EtSh X) : Function.Injective ((sAl f Ω ι).app G) := by
  let Φ := sΦ Ω ι; let DX := sD f Ω ι; let CX := sX f Ω ι; let P := sP f Ω ι; let PL := sL f Ω ι;
    refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_; obtain ⟨V, v, s, rfl⟩ :=
    Φ.toPresheafFiber_jointly_surjective x; obtain ⟨k, φ, hφ⟩ := sCG Ω ι V v; let t := ((eF f).obj
    G).obj.map φ.op s
  have hxt : Φ.toPresheafFiber V v ((eF f).obj G).obj s = Φ.toPresheafFiber (sG Ω ι k) (sGP Ω ι k)
    ((eF f).obj G).obj t := by
    rw [← hφ]; exact (cH (Φ.toPresheafFiber_w φ (sGP Ω ι k) _) s).symm
  change (sAl f Ω ι).app G (Φ.toPresheafFiber V v ((eF f).obj G).obj s) = 0 at hx; change
    Φ.toPresheafFiber V v ((eF f).obj G).obj s = 0; rw [hxt] at hx ⊢
  obtain ⟨k', β, hβ⟩ := pbUInj (sHX f Ω ι) ((eB (P k)).obj G) (qTop (DX.obj k)) ((sTS f Ω ι G k).hom
    t) <| by
    let eT0 := (tBC (CX.π.app k)).uniqueUpToIso (tET CX.pt); have h1 := (cA (((eB PL).obj G).obj.map
      eT0.hom.op) ((sHα f Ω ι G k t).symm.trans hx)).trans (map_zero _)
    rw [shMap ((eB PL).obj G) eT0.hom ((tBC (CX.π.app k)).from (eT CX.pt)),
      show eT0.hom ≫ (tBC _).from (eT CX.pt) = 𝟙 _ from (tBC _).hom_ext _ _, op_id, ((eB PL).obj
        G).obj.map_id] at h1
    exact (ccB ((sEP f Ω ι G k).hom.hom.app _)).1 (h1.trans (map_zero _).symm)
  let φβ : sG Ω ι k' ⟶ sG Ω ι k := oMk ((sB R Ω).map β.left) (by
    change (sB R Ω).map β.left ≫ (sB R Ω).map k.hom ≫ (sE R Ω).hom ≫ ι = (sB R Ω).map k'.hom ≫ (sE R
      Ω).hom ≫ ι
    rw [← assoc, ← (sB R Ω).map_comp, Over.w β]) trivial
  have hzero : ((eF f).obj G).obj.map φβ.op t = 0 := by
    apply (ccB (sTS f Ω ι G k').hom).1; rw [map_zero]; let t' : G.obj.obj (op ((sbc f).obj (sG Ω ι
      k))) := t; let γβ := sDU f Ω ι k' ≫ (sbc (P k')).map ((sEX f Ω ι k').hom ≫ (sbc f).map φβ)
    have hL := (sHd f Ω ι G k' (((eF f).obj G).obj.map φβ.op t)).trans <| (cA (((eB (P k')).obj
      G).obj.map (sDU f Ω ι k').op) <| (cA (pU (P k') G _) (shMap G (sEX f Ω ι k').hom ((sbc f).map
      φβ) t')).trans (unit_nat (P k') G ((sEX f Ω ι k').hom ≫ (sbc f).map φβ) t').symm).trans (shMap
      ((eB (P k')).obj G) _ _ _)
    have hγβ : γβ.left ≫ sbcP (P k') _ ≫ sbcP f (sG Ω ι k) = (eT (DX.obj k')).hom ≫ DX.map β ≫
      pullback.fst ((sB R Ω).map k.hom) (sU f Ω ι) := by
      have h1 := (assoc ..).trans (cA ((sDU f Ω ι k').left ≫ ·) (smallEtaleBaseChange_map_proj_assoc
        (P k') ((sEX f Ω ι k').hom ≫ (sbc f).map φβ) (sbcP f (sG Ω ι k))))
      have h2 : ((sEX f Ω ι k').hom.left ≫ ((sbc f).map φβ).left) ≫ sbcP f (sG Ω ι k) = DX.map β ≫
          pullback.fst ((sB R Ω).map k.hom) (sU f Ω ι) := (assoc ..).trans <| (cA ((sEX f Ω
        ι k').hom.left ≫ ·) (smallEtaleBaseChange_map_proj f φβ)).trans <| (assoc ..).symm.trans <|
        (cA (· ≫ φβ.left) (sEXp f Ω ι k')).trans (pbBaseMap_fst ((sB R Ω).map β.left) (by rw [← (sB
        R Ω).map_comp, Over.w β]) (sU f Ω ι)).symm
      exact h1.trans <| (cA ((sDU f Ω ι k').left ≫ sbcP (P k') (sUk f Ω ι k') ≫ ·) h2).trans <|
        (assoc ..).symm.trans (cA (· ≫ _) (sDUp f Ω ι k'))
    let f0 := (pψ (DX.map β) (P k) (sHp f Ω ι β) G).hom.app _ ≫ ((eB (P k')).obj G).obj.map ((tBC
      (DX.map β)).from (eT _)).op; exact hL.trans <| (sHT f Ω ι G k (DX.map β) (P k') (sHp f Ω ι β)
      γβ hγβ t).trans <| (cA f0 hβ).trans f0.hom.map_zero
  have hw := cH (Φ.toPresheafFiber_w φβ (sGP Ω ι k') _) t; dsimp only [Φ] at hw
  rw [ccA, sHGP Ω ι β, hzero, map_zero] at hw; exact hw.symm

private lemma sAs (G : EtSh X) : Function.Surjective ((sAl f Ω ι).app G) := by
  let Φ := sΦ Ω ι; let DX := sD f Ω ι; let CX := sX f Ω ι; let P := sP f Ω ι; let PL := sL f Ω ι;
    intro y; let k₀ : Over (sI R Ω) := Over.mk (𝟙 (sI R Ω)); let T_lim := eT CX.pt; let eT0 := (tBC
    (CX.π.app k₀)).uniqueUpToIso (tET CX.pt); let t0 := (sEP f Ω ι G k₀).inv.hom.app _ (((eB PL).obj
    G).obj.map eT0.hom.op y); obtain ⟨k, β, sk, hsk⟩ := pbUSurj (sHX f Ω ι) ((eB (P k₀)).obj G)
    (qTop (DX.obj k₀)) t0; let eK := (bC (DX.map β) (P k₀)).symm.app G ≪≫ (bE (sHp f Ω ι β)).app G;
    let eTk := (tBC (DX.map β)).uniqueUpToIso (tET _); let x1 := ((eB (DX.map β)).obj ((eB (P
    k₀)).obj G)).obj.map eTk.inv.op sk; let sK : ((eF f).obj G).obj.obj (op (sG Ω ι k)) := (sTS f Ω
    ι G k).inv (eK.hom.hom.app _ x1); refine ⟨Φ.toPresheafFiber (sG Ω ι k) (sGP Ω ι k) ((eF f).obj
    G).obj sK, ?_⟩; let x2 := pU (CX.π.app k) ((eB (DX.map β)).obj ((eB (P k₀)).obj G)) (eT (DX.obj
    k)) x1; have hinv := (ccA (sTS f Ω ι G k).inv (sTS f Ω ι G k).hom (eK.hom.hom.app _
    x1)).symm.trans (cH (sTS f Ω ι G k).inv_hom_id (eK.hom.hom.app _ x1)); let ψβ := pψ (CX.π.app k)
    (DX.map β) (CX.w β) ((eB (P k₀)).obj G); have hco' : (eB (CX.π.app k)).map eK.hom ≫ (sEP f Ω ι G
    k).hom = ψβ ≫ (sEP f Ω ι G k₀).hom := (pb_coh_inv (CX.π.app k) (DX.map β) (P k₀) (CX.w β) (sHp f
    Ω ι β) (sHL f Ω ι k₀) (sHL f Ω ι k) G).trans (assoc ..).symm; have hnat_ψβ := (cA (ψβ.hom.app _)
    (unit_nat (CX.π.app k) _ eTk.inv sk).symm).trans <| (shNat ψβ ((sbc (CX.π.app k)).map eTk.inv)
    _).trans <| (cA _ hsk).trans (shMap ((eB (CX.π.app k₀)).obj ((eB (P k₀)).obj G)) _ _ t0)
  let y0 := ((eB PL).obj G).obj.map eT0.hom.op y; have hIH := (ccA ((sEP f Ω ι G k₀).inv.hom.app _)
    ((sEP f Ω ι G k₀).hom.hom.app _) y0).symm.trans (cH (cA (fun η : (eB PL).obj G ⟶ _ ↦ η.hom.app
    _) (sEP f Ω ι G k₀).inv_hom_id) y0); have hnat_eP0 := (cA ((sEP f Ω ι G k₀).hom.hom.app _)
    hnat_ψβ).trans <| (shNat (sEP f Ω ι G k₀).hom _ t0).trans <| (cA _ hIH).trans (shMap ((eB
    PL).obj G) _ _ y)
  have hT_id : ((tBC (CX.π.app k)).from T_lim) ≫ (((sbc (CX.π.app k)).map eTk.inv ≫ (cbc CX β (eT
    (DX.obj k₀))).inv) ≫ eT0.hom) = 𝟙 T_lim := (tET CX.pt).hom_ext _ _; exact (sHα f Ω ι G k
    sK).trans <| (cA (((eB PL).obj G).obj.map _) <| (cA ((sEP f Ω ι G k).hom.hom.app _) <| (cA _
    hinv).trans (pUNat (CX.π.app k) eK.hom _ x1)).trans <| (shComp hco' _ x2).trans <| (ccA
    (ψβ.hom.app _) ((sEP f Ω ι G k₀).hom.hom.app _) x2).trans hnat_eP0).trans <| (shMap ((eB PL).obj
    G) _ _ y).trans <| (cH (cA (fun φ : T_lim ⟶ T_lim ↦ ((eB PL).obj G).obj.map φ.op) hT_id)
    y).trans (cH (((eB PL).obj G).obj.map_id (op T_lim)) y)

private def sTrI {X Z cPt : Scheme.{u}} (psh : Z ⟶ X) (eXsh : cPt ≅ Z) (F : EtSh X) (q : ℕ) :
  AddCommGrpCat.of (((eB (eXsh.hom ≫ psh)).obj F).H q) ≅ AddCommGrpCat.of (((psh.smallEtalePullback
  Ab).obj F).H q) := ((((Sheaf.functorH cPt.smallEtaleTopology q).mapIso ((bC eXsh.hom psh).app F ≪≫
  (eB eXsh.hom).mapIso ((Adjunction.leftAdjointUniq (eA psh) (psh.smallEtaleAdjunction Ab)).app F)
  ≪≫ (Adjunction.leftAdjointUniq (eA eXsh.hom) (eXsh.hom.smallEtaleAdjunction Ab)).app
  _)).addCommGroupIsoToAddEquiv).trans (AddEquiv.ofBijective _
  (eXsh.hom.bijective_smallEtaleCohomologyPullback _ q)).symm).toAddCommGrpIso
variable {Ω}
/-- **SGA 4 VII §5.8 / VIII §5.2 (Strict-local stalk formula)**: for qcqs `f : X ⟶ Y`, affine
open `ι : Spec R ↪ Y`, and `ȳ : Spec Ω ⟶ Y`, `(R^q f_* F)_{ȳ} ≅ H^q_ét(X_{ȳ}^{sh}, F)`. -/
def higherDirectImageStalkIsoStrictLocal (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ)
  : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι)).sheafFiber.obj
  ((f.smallEtaleHigherDirectImage q).obj F) ≅ AddCommGrpCat.of ((((pullback.fst f (Spec.map
  (CommRingCat.ofHom (algebraMap R (TauCeti.StrictHenselization.algebra R Ω))) ≫
  ι)).smallEtalePullback AddCommGrpCat.{u}).obj F).H q) := by
  let psh := pullback.fst f (sYsh Ω ι); let eXsh := (sPb f Ω ι).isoPullback; let Φ := sΦ Ω ι; let
    p_lim := eXsh.hom ≫ psh; let cPt := (sX f Ω ι).pt; have : (eF f).Additive := (eA
    f).right_adjoint_additive; have : (Φ.sheafFiber (A := AddCommGrpCat.{u})).Additive :=
    Functor.additive_of_preserves_binary_products (Φ.sheafFiber (A := AddCommGrpCat.{u})); have (G :
    EtSh X) : IsIso ((sAl f Ω ι).app G) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨sAi f Ω ι
    G, sAs f Ω ι G⟩; have : IsIso (sAl f Ω ι) := NatIso.isIso_of_isIso_app (sAl f Ω ι); let eNat :=
    asIso (sAl f Ω ι) ≪≫ Functor.isoWhiskerRight (bE (IsPullback.isoPullback_hom_fst (sPb f Ω
    ι)).symm) _; let Rres := injectiveResolution F; let Hq := HomologicalComplex.homologyFunctor Ab
    (ComplexShape.up ℕ) q; let hL := Φ.sheafFiber.mapIso (Rres.isoRightDerivedObj (eF f) q) ≪≫
    ((Φ.sheafFiber.mapHomologicalComplexCompHomologyFunctorIso _ q).symm.app _) ≪≫ Hq.mapIso
    ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).app Rres.cocomplex); let hM := Hq.mapIso
    ((NatIso.mapHomologicalComplex eNat _).app Rres.cocomplex ≪≫
    ((Functor.mapHomologicalComplexCompIso (Iso.refl _) _).symm.app Rres.cocomplex)); let K := ((eB
    p_lim).mapHomologicalComplex _).obj Rres.cocomplex; let ιK : (eB p_lim).obj F ⟶ K.X 0 := (eB
    p_lim).map Rres.ι₀; have : Mono ιK := (Functor.preservesMonomorphisms_of_map_exact (eB p_lim)
    fun _ hS ↦ hS.map (eB p_lim)).preserves Rres.ι₀; have hιK0 : ιK ≫ K.d 0 1 = 0 :=
    (by simp [ιK, K, ← Functor.map_comp]); have hKV (j k : ℕ) : Subsingleton ((K.X j).H' (k + 1)
    (eT cPt)) := by
      let FH := Sheaf.functorH cPt.smallEtaleTopology (k + 1); have : Subsingleton (FH.obj ((eB (sL
        f Ω ι)).obj (Rres.cocomplex.X j))) := subHLim (sHX f Ω ι) (sP f Ω ι) (sHp f Ω ι) (sEPt f Ω
        ι) (sL f Ω ι) (sHL f Ω ι) (Rres.cocomplex.X j) k; have : Subsingleton (FH.obj (K.X j)) :=
        (FH.mapIso ((bE (IsPullback.isoPullback_hom_fst (sPb f Ω ι))).app (Rres.cocomplex.X
        j))).addCommGroupIsoToAddEquiv.injective.subsingleton; exact
        (((Sheaf.cohomologyPresheafEvaluationIsoFunctorH cPt.smallEtaleTopology (k + 1) (tET
        cPt)).app (K.X j)).addCommGroupIsoToAddEquiv).injective.subsingleton
  exact hL ≪≫ hM ≪≫ (Sheaf.H'.addEquivHomologyOfResolution ιK hιK0 (Rres.exact_ι₀.map (eB p_lim))
    (fun j ↦ ShortComplex.exact_of_iso (Iso.refl _) ((Rres.cocomplex_exactAt_succ j).map (eB
    p_lim))) (eT cPt) hKV q).symm.toAddCommGrpIso ≪≫ Sheaf.cohomologyPresheafObjIsoH ((eB p_lim).obj
    F) q (tET cPt) ≪≫ sTrI psh eXsh F q
end StrictLocalAlpha
end PaperLib.AlgebraicGeometry.Cohomology.Etale
