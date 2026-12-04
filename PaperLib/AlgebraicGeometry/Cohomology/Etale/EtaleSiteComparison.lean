/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingComparison
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.RelativeEtaleComparison
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleTwistLine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
public import PaperLib.AlgebraicGeometry.Sites.Kummer
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge.TestRingKummerCore

import TauCeti.CategoryTheory.Abelian.RightDerived

/-!
# Comparison of Small Étale and Test-Ring Cohomology, Leray Filtration, and Ground Witnesses

This primary module re-exports the test-ring acyclicity, comparison, and relative comparison APIs
from `TestRingAcyclicity`, `TestRingComparison`, and `RelativeEtaleComparison`, and proves:

1. **`ℓ`-adic vanishing from small étale mod-`ℓ` vanishing**
   (`ellAdicCohom_subsingleton_of_smallEtale_mod_subsingleton`).
2. **Small étale Leray vanishing and three-step filtration**
   (`smallEtaleH_subsingleton_of_higherDirectImage_vanish`,
   `smallEtale_threeStep_leray_filtration`).
3. **Closed ground witnesses and drop-one-hypothesis sharpness**: `Spec Ω`, `Spec (Ω × Ω)`,
   `ℙ¹_Ω` (`Ω = AlgebraicClosure ℚ`), and `H^1_ét(Spec ℚ, μ_2) ≠ 0`
   (`sharpness_drop_isTest_spec_rat_mu_two`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 1–3*, LNM 269, 270, 305, Springer (1972–1973),
  doi:10.1007/BFb0081551, doi:10.1007/BFb0061319, doi:10.1007/BFb0070714.
* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), no. 9, 1899–1988,
  doi:10.1215/00127094-2020-0088.
* U. Görtz and T. Wedhorn, *Algebraic Geometry II: Cohomology of Schemes*, Springer Spektrum
  (2023), doi:10.1007/978-3-658-43031-3, ISBN 978-3-658-43031-3.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. 33, Princeton Univ. Press (1980),
  ISBN 978-0-691-08238-7.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Abelian AlgebraicGeometry
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open scoped _root_.AlgebraicGeometry.Scheme

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private local instance (priority := high) instHasSheafifySmallEtaleAb (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance
private local instance (priority := high) instHasExtSmallEtaleAb (X : Scheme.{u}) :
    @HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))
private local instance (priority := high) instEnoughInjectivesSmallEtaleAb (X : Scheme.{u}) :
    EnoughInjectives (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) := inferInstance


/-! ### 3. Small Étale Leray Vanishing and Three-Step Filtration -/

section SmallEtaleLerayFiltration

private def rightDerivedOneIsoCokernel {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ]
    [Abelian 𝒜] [Abelian ℬ] [HasInjectiveResolutions 𝒜]
    (G : 𝒜 ⥤ ℬ) [G.Additive] [PreservesFiniteLimits G]
    {S : ShortComplex 𝒜} (hS : S.ShortExact) [Injective S.X₂] :
    (G.rightDerived 1).obj S.X₁ ≅ cokernel (G.map S.g) := by
  let R := injectiveResolution S.X₃
  let K := (G.mapHomologicalComplex _).obj (R.ofShortExact hS).cocomplex
  let T₀ := ShortComplex.mk (G.map R.ι₀) (K.sc' 0 1 2).g (by
    change G.map R.ι₀ ≫ G.map (R.cocomplex.d 0 1) = 0; rw [← G.map_comp]; simp)
  have hT₀ : T₀.Exact := R.exact_ι₀.map_of_mono_of_preservesKernel G inferInstance inferInstance
  have hmf : Mono T₀.f := inferInstanceAs (Mono (G.map R.ι₀))
  have hml : Mono (kernel.lift T₀.g T₀.f T₀.zero) :=
    mono_of_mono_fac (kernel.lift_ι T₀.g T₀.f T₀.zero)
  let k : G.obj S.X₃ ≅ kernel (K.sc' 0 1 2).g := @asIso _ _ _ _ (kernel.lift T₀.g T₀.f T₀.zero)
    (@isIso_of_mono_of_epi _ _ _ _ _ _ hml hT₀.epi_kernelLift)
  exact (R.ofShortExact hS).isoRightDerivedObj G 1 ≪≫
    HomologicalComplex.homologyIsoSc' K 0 1 2 (by simp) (by simp) ≪≫
    ShortComplex.homologyIsoCokernelLift (K.sc' 0 1 2) ≪≫
    cokernel.mapIso (kernel.lift (K.sc' 0 1 2).g (K.sc' 0 1 2).f (K.sc' 0 1 2).zero) (G.map S.g)
      (Iso.refl (G.obj S.X₂)) k.symm (by
        apply (cancel_mono k.hom).mp; refine (Category.assoc _ k.inv k.hom).trans ?_
        rw [k.inv_hom_id, Category.comp_id]; apply (cancel_mono (kernel.ι _)).mp
        exact (kernel.lift_ι (K.sc' 0 1 2).g (K.sc' 0 1 2).f (K.sc' 0 1 2).zero).trans <|
          (G.map_comp S.g R.ι₀).trans <|
            (congrArg (G.map S.g ≫ ·) (kernel.lift_ι T₀.g T₀.f T₀.zero).symm).trans <|
              (Category.assoc (G.map S.g) k.hom (kernel.ι _)).symm.trans <|
              congrArg (· ≫ kernel.ι _) (congrArg (· ≫ k.hom) (Category.id_comp (G.map S.g)).symm))

private lemma subsingleton_middle_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (hex : Function.Exact f g)
    [Subsingleton A] [Subsingleton C] : Subsingleton B :=
  subsingleton_of_forall_eq 0 fun b ↦ by
    obtain ⟨a, rfl⟩ := (hex b).mp (Subsingleton.elim (g b) 0); rw [Subsingleton.elim a 0, map_zero]

private def addEquivRangeOfInjective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) (S : AddSubgroup B) (hS : f.range = S) : A ≃+ S :=
  (AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).trans
    (AddEquiv.addSubgroupCongr hS)

private lemma threeStep_base_step {H2 Q1 R2H0 P1 R1H1 K1 R0H2 : Type*}
    [AddCommGroup H2] [AddCommGroup Q1] [AddCommGroup R2H0] [AddCommGroup P1]
    [AddCommGroup R1H1] [AddCommGroup K1] [AddCommGroup R0H2]
    (eδ : Q1 ≃+ H2) (edge : P1 →+ Q1) (five : Q1 →+ R2H0)
    (hEdgeInj : Function.Injective edge) (hExact5 : Function.Exact edge five)
    (fU : K1 →+ P1) (qU : P1 →+ R1H1) (hExactU : Function.Exact fU qU)
    (hqU_surj : Function.Surjective qU) (eK : R0H2 ≃+ K1) :
    ∃ (F1 F2 : AddSubgroup H2) (_ : F2 ≤ F1)
      (φ0 : H2 →+ R2H0) (φ1 : F1 →+ R1H1) (φ2 : R0H2 →+ F2),
      φ0.ker = F1 ∧ φ1.ker = F2.addSubgroupOf F1 ∧
        Function.Surjective φ1 ∧ Function.Surjective φ2 := by
  let φ0 := five.comp eδ.symm.toAddMonoidHom; let F1 := φ0.ker
  let ι1 := eδ.toAddMonoidHom.comp edge
  have hι1_range : ι1.range = F1 := by
    ext x; simp only [AddMonoidHom.mem_range, F1, AddMonoidHom.mem_ker, φ0, ι1,
      AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]; rw [hExact5]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, eδ.injective (ha.trans (eδ.apply_symm_apply x).symm)⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, (congrArg eδ ha).trans (eδ.apply_symm_apply x)⟩⟩
  let eF1 := addEquivRangeOfInjective ι1 (eδ.injective.comp hEdgeInj) F1 hι1_range
  let φ1 := qU.comp eF1.symm.toAddMonoidHom; let F2 := φ1.ker.map F1.subtype
  have hφ1_ker : φ1.ker = F2.addSubgroupOf F1 := by
    ext ⟨x, hx⟩; simp only [F2, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map,
      AddSubgroup.coe_subtype]
    exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy⟩
  let ψ2 := eF1.toAddMonoidHom.comp (fU.comp eK.toAddMonoidHom)
  have hψ2_mem (z : R0H2) : (ψ2 z : H2) ∈ F2 := ⟨ψ2 z, by
    change qU (eF1.symm (eF1 (fU (eK z)))) = 0
    rw [eF1.symm_apply_apply]; exact (hExactU _).mpr ⟨eK z, rfl⟩, rfl⟩
  refine ⟨F1, F2, by rintro x ⟨y, -, rfl⟩; exact y.2, φ0, φ1,
    (F1.subtype.comp ψ2).codRestrict F2 hψ2_mem, rfl, hφ1_ker,
    hqU_surj.comp eF1.symm.surjective, ?_⟩
  rintro ⟨x, ⟨y, hy, rfl⟩⟩; obtain ⟨w, hw⟩ := (hExactU (eF1.symm y)).mp hy
  refine ⟨eK.symm w, Subtype.ext ?_⟩
  change ((eF1 (fU (eK (eK.symm w))) : F1) : H2) = (y : H2)
  rw [eK.apply_symm_apply, hw, eF1.apply_symm_apply]

private lemma threeStep_transport {A B C0 C1 C2 D0 D1 D2 : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2]
    [AddCommGroup D0] [AddCommGroup D1] [AddCommGroup D2]
    (eδ : A ≃+ B) (e0 : C0 ≃+ D0) (e1 : C1 ≃+ D1) (e2 : D2 ≃+ C2)
    (h : ∃ (G1 G2 : AddSubgroup A) (_ : G2 ≤ G1) (ψ0 : A →+ C0) (ψ1 : G1 →+ C1) (ψ2 : C2 →+ G2),
      ψ0.ker = G1 ∧ ψ1.ker = G2.addSubgroupOf G1 ∧
        Function.Surjective ψ1 ∧ Function.Surjective ψ2) :
    ∃ (F1 F2 : AddSubgroup B) (_ : F2 ≤ F1) (φ0 : B →+ D0) (φ1 : F1 →+ D1) (φ2 : D2 →+ F2),
      φ0.ker = F1 ∧ φ1.ker = F2.addSubgroupOf F1 ∧
        Function.Surjective φ1 ∧ Function.Surjective φ2 := by
  obtain ⟨G1, G2, hG21, ψ0, ψ1, ψ2, hψ0, hψ1, hψ1s, hψ2s⟩ := h
  let mapEq (G : AddSubgroup A) : G ≃+ G.map eδ.toAddMonoidHom :=
    addEquivRangeOfInjective (eδ.toAddMonoidHom.comp G.subtype)
      (eδ.injective.comp Subtype.val_injective) _
      (by ext x; exact ⟨fun ⟨⟨a, ha⟩, hx⟩ ↦ ⟨a, ha, hx⟩, fun ⟨a, ha, hx⟩ ↦ ⟨⟨a, ha⟩, hx⟩⟩)
  let eG1 := mapEq G1; let eG2 := mapEq G2
  refine ⟨_, _, AddSubgroup.map_mono hG21,
    e0.toAddMonoidHom.comp (ψ0.comp eδ.symm.toAddMonoidHom),
    e1.toAddMonoidHom.comp (ψ1.comp eG1.symm.toAddMonoidHom),
    eG2.toAddMonoidHom.comp (ψ2.comp e2.toAddMonoidHom), ?_, ?_,
    e1.surjective.comp (hψ1s.comp eG1.symm.surjective),
    eG2.surjective.comp (hψ2s.comp e2.surjective)⟩
  · ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      map_eq_zero_iff _ e0.injective, AddSubgroup.mem_map]; rw [← AddMonoidHom.mem_ker, hψ0]
    exact ⟨fun h ↦ ⟨eδ.symm x, h, eδ.apply_symm_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, eδ.symm_apply_apply]; exact hy⟩
  · ext ⟨x, hx⟩; simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, map_eq_zero_iff _ e1.injective, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.mem_map]; rw [← AddMonoidHom.mem_ker, hψ1, AddSubgroup.mem_addSubgroupOf]
    have hval : eδ ((eG1.symm ⟨x, hx⟩ : G1) : A) = x :=
      congrArg Subtype.val (eG1.apply_symm_apply ⟨x, hx⟩)
    exact ⟨fun h ↦ ⟨_, h, hval⟩, fun ⟨y, hy, hyx⟩ ↦ by
      have : (eG1.symm ⟨x, hx⟩ : G1).1 = y := eδ.injective (hval.trans hyx.symm); rwa [this]⟩

section GenericSiteLeray

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{u}] [HasSheafify K AddCommGrpCat.{u}]
  {pf : Sheaf K AddCommGrpCat.{u} ⥤ Sheaf J AddCommGrpCat.{u}}
  [EnoughInjectives (Sheaf K AddCommGrpCat.{u})] [pf.Additive] [PreservesFiniteLimits pf]

private def genericCokernelF (F : Sheaf K AddCommGrpCat.{u}) :
    cokernel (pf.map (TauCeti.injectiveCokernelSequence F).f) ⟶
      pf.obj (TauCeti.injectiveCokernelSequence F).X₃ :=
  cokernel.desc _ (pf.map (TauCeti.injectiveCokernelSequence F).g) (by
    rw [← pf.map_comp, (TauCeti.injectiveCokernelSequence F).zero, pf.map_zero])

private def genericCokernelG (F : Sheaf K AddCommGrpCat.{u}) :
    pf.obj (TauCeti.injectiveCokernelSequence F).X₃ ⟶ (pf.rightDerived 1).obj F :=
  cokernel.π (pf.map (TauCeti.injectiveCokernelSequence F).g) ≫
    (rightDerivedOneIsoCokernel pf (TauCeti.injectiveCokernelSequence_shortExact F)).inv

private lemma genericCokernel_zero (F : Sheaf K AddCommGrpCat.{u}) :
    genericCokernelF (pf := pf) F ≫ genericCokernelG (pf := pf) F = 0 := by
  let S := TauCeti.injectiveCokernelSequence F
  rw [← cancel_epi (cokernel.π (pf.map S.f))]
  change cokernel.π (pf.map S.f) ≫
    (genericCokernelF (pf := pf) F ≫ genericCokernelG (pf := pf) F) = cokernel.π (pf.map S.f) ≫ 0
  rw [← Category.assoc, show cokernel.π (pf.map S.f) ≫ genericCokernelF (pf := pf) F = pf.map S.g
    from cokernel.π_desc _ _ _]
  change pf.map S.g ≫ (cokernel.π (pf.map S.g) ≫ _) = _
  rw [← Category.assoc, cokernel.condition]
  exact (Limits.zero_comp ..).trans (Limits.comp_zero ..).symm

private lemma genericCokernelSeq_shortExact (F : Sheaf K AddCommGrpCat.{u}) :
    (ShortComplex.mk (genericCokernelF (pf := pf) F) (genericCokernelG (pf := pf) F)
      (genericCokernel_zero (pf := pf) F)).ShortExact := by
  let S := TauCeti.injectiveCokernelSequence F
  have hS := TauCeti.injectiveCokernelSequence_shortExact F
  let g₃ := genericCokernelF (pf := pf) F
  have _ : Mono g₃ :=
    (hS.exact.map_of_mono_of_preservesKernel pf hS.mono_f inferInstance).mono_cokernelDesc
  let e := rightDerivedOneIsoCokernel pf hS
  have hfac : cokernel.π (pf.map S.f) ≫ g₃ = pf.map S.g := cokernel.π_desc _ _ _
  have h0 : g₃ ≫ cokernel.π (pf.map S.g) = 0 := by
    rw [← cancel_epi (cokernel.π (pf.map S.f)), ← Category.assoc, hfac, cokernel.condition]
    exact (Limits.comp_zero ..).symm
  have hcok : IsColimit (CokernelCofork.ofπ (cokernel.π (pf.map S.g)) h0) :=
    CokernelCofork.IsColimit.ofπ _ h0
      (fun s hs ↦ cokernel.desc (pf.map S.g) s (by
        rw [← hfac, Category.assoc, hs]; exact Limits.comp_zero ..))
      (fun _ _ ↦ cokernel.π_desc _ _ _)
      (fun _ _ _ hm ↦ by rw [← cancel_epi (cokernel.π (pf.map S.g)), hm, cokernel.π_desc])
  exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := ShortComplex.cokernelSequence g₃)
    (S₂ := ShortComplex.mk g₃ (genericCokernelG (pf := pf) F) (genericCokernel_zero (pf := pf) F))
    (Iso.refl _) (Iso.refl _)
    (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hcok ≪≫ e.symm)
    (by change 𝟙 _ ≫ g₃ = g₃ ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])
    (by
      change 𝟙 _ ≫ cokernel.π (pf.map S.g) ≫ e.inv =
        cokernel.π g₃ ≫ (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hcok).hom ≫ e.inv
      rw [Category.id_comp, ← Category.assoc]
      exact congrArg (· ≫ e.inv) (IsColimit.comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit _) hcok WalkingParallelPair.one).symm))
    { exact := ShortComplex.cokernelSequence_exact g₃, mono_f := inferInstance }

variable [HasExt.{u} (Sheaf J AddCommGrpCat.{u})] [HasExt.{u} (Sheaf K AddCommGrpCat.{u})]
  {pb : Sheaf J AddCommGrpCat.{u} ⥤ Sheaf K AddCommGrpCat.{u}}
  (adj : pb ⊣ pf) [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  (c : (constantSheaf K AddCommGrpCat.{u}).obj (.of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{u}).obj (.of (ULift ℤ)))) [IsIso c]

include adj c in
private lemma generic_H_subsingleton_of_rightDerived_vanish
    (F : Sheaf K AddCommGrpCat.{u}) (n : ℕ)
    (hvan : ∀ p q, p + q = n → Subsingleton (((pf.rightDerived q).obj F).H p)) :
    Subsingleton (F.H n) := by
  induction n generalizing F with
  | zero =>
    have _ := hvan 0 0 rfl
    have _ := (sheafHAddEquivOfIso (pf.rightDerivedZeroIsoSelf.app F) 0).symm.injective.subsingleton
    exact (AddEquiv.ofBijective _
      (Sheaf.H.lerayEdge_zero_bijective adj c F)).symm.injective.subsingleton
  | succ k ih =>
    cases k with
    | zero =>
      have _ := hvan 1 0 rfl; have _ := hvan 0 1 rfl
      have _ :=
        (sheafHAddEquivOfIso (pf.rightDerivedZeroIsoSelf.app F) 1).symm.injective.subsingleton
      exact subsingleton_middle_of_exact (exact_lerayFiveTerm adj c F).2.1
    | succ m =>
      let S := TauCeti.injectiveCokernelSequence F
      have hS := TauCeti.injectiveCokernelSequence_shortExact F
      let T := ShortComplex.cokernelSequence (pf.map S.f)
      have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
      have hU := genericCokernelSeq_shortExact (pf := pf) F
      have _ : Subsingleton (S.X₃.H (m + 1)) := ih S.X₃ fun p q hpq ↦ by
        cases q with
        | zero =>
          obtain rfl : p = m + 1 := by omega
          have _ := hvan (m + 2) 0 (by omega); have _ := hvan (m + 1) 1 (by omega)
          have _ : Subsingleton (T.X₁.H (m + 2)) :=
            (sheafHAddEquivOfIso
              (pf.rightDerivedZeroIsoSelf.app F) (m + 2)).symm.injective.subsingleton
          have _ : Subsingleton ((cokernel (pf.map S.f)).H (m + 1)) :=
            (Sheaf.H.δ_bijective hT (m + 1) (m + 2) rfl
              (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ m)
              (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ (m + 1))).1.subsingleton
          have _ := subsingleton_middle_of_exact (Sheaf.H.exact_map_map hU (m + 1))
          exact (sheafHAddEquivOfIso
            (pf.rightDerivedZeroIsoSelf.app S.X₃) (m + 1)).injective.subsingleton
        | succ q' =>
          have _ := hvan p (q' + 2) (by omega)
          exact (sheafHAddEquivOfIso
            (pf.rightDerivedObjX₁IsoOfShortExact hS q') p).symm.injective.subsingleton
      exact (AddEquiv.ofBijective _ (Sheaf.H.δ_bijective hS (m + 1) (m + 2) rfl
        inferInstance inferInstance)).symm.injective.subsingleton

include adj c in
private lemma generic_threeStep_filtration (F : Sheaf K AddCommGrpCat.{u}) (k : ℕ)
    (hcd : ∀ (G : Sheaf J AddCommGrpCat.{u}) (p : ℕ), 3 ≤ p → Subsingleton (G.H p)) :
    ∃ (F1 F2 : AddSubgroup (F.H (k + 2))) (_ : F2 ≤ F1)
      (φ0 : F.H (k + 2) →+ ((pf.rightDerived (k + 2)).obj F).H 0)
      (φ1 : F1 →+ ((pf.rightDerived (k + 1)).obj F).H 1)
      (φ2 : ((pf.rightDerived k).obj F).H 2 →+ F2),
      φ0.ker = F1 ∧ φ1.ker = F2.addSubgroupOf F1 ∧
        Function.Surjective φ1 ∧ Function.Surjective φ2 := by
  induction k generalizing F with
  | zero =>
    let S := TauCeti.injectiveCokernelSequence F
    have hS := TauCeti.injectiveCokernelSequence_shortExact F
    let T := ShortComplex.cokernelSequence (pf.map S.f)
    have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
    have hU := genericCokernelSeq_shortExact (pf := pf) F
    have _ : Subsingleton (T.X₁.H 3) := hcd (pf.obj F) 3 le_rfl
    have hK2 : Subsingleton ((cokernel (pf.map S.f)).H 2) :=
      (Sheaf.H.δ_bijective hT 2 3 rfl (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 1)
        (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 2)).1.subsingleton
    have h5 := exact_lerayFiveTerm adj c S.X₃
    let eR2 := (sheafHAddEquivOfIso (pf.rightDerivedObjX₁IsoOfShortExact hS 0) 0).symm
    let eδT := AddEquiv.ofBijective _ (Sheaf.H.δ_bijective hT 1 2 rfl
      (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 0)
      (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 1))
    exact threeStep_base_step
      (AddEquiv.ofBijective _ (Sheaf.H.δ_bijective hS 1 2 rfl inferInstance inferInstance))
      (Sheaf.H.lerayEdge adj c S.X₃ 1) (eR2.toAddMonoidHom.comp (lerayFiveTermMap adj c S.X₃))
      h5.1 (fun x ↦ (map_eq_zero_iff eR2 eR2.injective).trans (h5.2.1 x))
      (Sheaf.H.map (genericCokernelF (pf := pf) F) 1)
      (Sheaf.H.map (genericCokernelG (pf := pf) F) 1)
      (Sheaf.H.exact_map_map hU 1) (fun z ↦ (Sheaf.H.exact_map_δ hU 1 2 rfl z).mp (hK2.elim _ 0))
      ((sheafHAddEquivOfIso (pf.rightDerivedZeroIsoSelf.app F) 2).trans eδT.symm)
  | succ m ih =>
    let S := TauCeti.injectiveCokernelSequence F
    have hS := TauCeti.injectiveCokernelSequence_shortExact F
    let e2 : ((pf.rightDerived (m + 1)).obj F).H 2 ≃+ ((pf.rightDerived m).obj S.X₃).H 2 := by
      cases m with
      | zero =>
        let T := ShortComplex.cokernelSequence (pf.map S.f)
        have hT : T.ShortExact := { exact := ShortComplex.cokernelSequence_exact (pf.map S.f) }
        have hU := genericCokernelSeq_shortExact (pf := pf) F
        have _ : Subsingleton (T.X₁.H 3) := hcd (pf.obj F) 3 le_rfl
        have _ : Subsingleton (T.X₁.H 4) := hcd (pf.obj F) 4 (by omega)
        have hK2 : Subsingleton ((cokernel (pf.map S.f)).H 2) :=
          (Sheaf.H.δ_bijective hT 2 3 rfl (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 1)
            (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 2)).1.subsingleton
        have hK3 : Subsingleton ((cokernel (pf.map S.f)).H 3) :=
          (Sheaf.H.δ_bijective hT 3 4 rfl (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 2)
            (Sheaf.H.subsingleton_H_succ_obj_of_injective adj S.X₂ 3)).1.subsingleton
        have hbij : Function.Bijective (Sheaf.H.map (genericCokernelG (pf := pf) F) 2) :=
          ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ by
              obtain ⟨y, rfl⟩ := (Sheaf.H.exact_map_map hU 2 x).mp hx; rw [hK2.elim y 0, map_zero],
            fun z ↦ (Sheaf.H.exact_map_δ hU 2 3 rfl z).mp (hK3.elim _ 0)⟩
        exact (AddEquiv.ofBijective _ hbij).symm.trans
          (sheafHAddEquivOfIso (pf.rightDerivedZeroIsoSelf.app S.X₃) 2).symm
      | succ m' => exact sheafHAddEquivOfIso (pf.rightDerivedObjX₁IsoOfShortExact hS m') 2
    exact threeStep_transport
      (AddEquiv.ofBijective _
        (Sheaf.H.δ_bijective hS (m + 2) (m + 3) rfl inferInstance inferInstance))
      (sheafHAddEquivOfIso (pf.rightDerivedObjX₁IsoOfShortExact hS (m + 1)) 0).symm
      (sheafHAddEquivOfIso (pf.rightDerivedObjX₁IsoOfShortExact hS m) 1).symm e2 (ih S.X₃)

end GenericSiteLeray

/-- **Leray higher-direct-image vanishing on the small étale site**: if `f : X ⟶ Y` and
`H^p_ét(Y, R^q f_* F) = 0` for all `p + q = n`, then `H^n_ét(X, F) = 0`. -/
theorem smallEtaleH_subsingleton_of_higherDirectImage_vanish {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (hvan : ∀ p q, p + q = n → Subsingleton (((f.smallEtaleHigherDirectImage q).obj F).H p)) :
    Subsingleton (F.H n) := by
  have _ : (f.smallEtalePushforward AddCommGrpCat.{u}).Additive :=
    (f.smallEtaleAdjunction AddCommGrpCat.{u}).right_adjoint_additive
  exact generic_H_subsingleton_of_rightDerived_vanish (f.smallEtaleAdjunction AddCommGrpCat.{u})
    f.smallEtaleConstantSheafComparison F n fun p q hpq ↦ by
      have _ := hvan p q hpq
      exact (sheafHAddEquivOfIso (eqToIso (congrArg (fun H ↦ H.obj F)
        (f.smallEtaleHigherDirectImage_def q))) p).symm.injective.subsingleton

/-- **Small étale three-step Leray filtration**: if `f : X ⟶ Y`, `2 ≤ d`, and `Y` has small étale
cohomological dimension `≤ 2` (`H^p_ét(Y, G) = 0` for all `p ≥ 3`), then `H^d_ét(X, F)` admits a
filtration `F^2 ≤ F^1 ≤ H^d_ét(X, F)` with graded pieces `H^0(Y, R^d f_* F)`,
`H^1(Y, R^{d-1} f_* F)`, and `H^2(Y, R^{d-2} f_* F)`. -/
theorem smallEtale_threeStep_leray_filtration {X Y : Scheme.{u}} (f : X ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {d : ℕ} (hd : 2 ≤ d)
    (hcd : ∀ (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (p : ℕ),
      3 ≤ p → Subsingleton (G.H p)) :
    ∃ (F1 F2 : AddSubgroup (F.H d)) (_ : F2 ≤ F1)
      (φ0 : F.H d →+ ((f.smallEtaleHigherDirectImage d).obj F).H 0)
      (φ1 : F1 →+ ((f.smallEtaleHigherDirectImage (d - 1)).obj F).H 1)
      (φ2 : ((f.smallEtaleHigherDirectImage (d - 2)).obj F).H 2 →+ F2),
      φ0.ker = F1 ∧ φ1.ker = F2.addSubgroupOf F1 ∧
        Function.Surjective φ1 ∧ Function.Surjective φ2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have _ : (f.smallEtalePushforward AddCommGrpCat.{u}).Additive :=
    (f.smallEtaleAdjunction AddCommGrpCat.{u}).right_adjoint_additive
  exact threeStep_transport (AddEquiv.refl _)
    (sheafHAddEquivOfIso (eqToIso (congrArg (fun H ↦ H.obj F)
      (f.smallEtaleHigherDirectImage_def (k + 2)).symm)) 0)
    (sheafHAddEquivOfIso (eqToIso (congrArg (fun H ↦ H.obj F)
      (f.smallEtaleHigherDirectImage_def (k + 1)).symm)) 1)
    (sheafHAddEquivOfIso (eqToIso (congrArg (fun H ↦ H.obj F)
      (f.smallEtaleHigherDirectImage_def k))) 2)
    (generic_threeStep_filtration (f.smallEtaleAdjunction AddCommGrpCat.{u})
      f.smallEtaleConstantSheafComparison F k hcd)

end SmallEtaleLerayFiltration

/-! ### 4. Closed Ground Witnesses and Drop-One-Hypothesis Sharpness -/

section GroundWitnessesAndSharpness

open TauCeti.AlgebraicGeometry


/-- **Ground witness (`Spec Ω`)**: explicit `H^0_ét(Spec Ω, Λ) ≃+ Λ`. -/
@[expose] def smallEtaleConstSheafH0SpecAlgClosureRatEquiv (Λ : AddCommGrpCat.{0}) :
    (smallEtaleConstSheaf (Spec (.of (AlgebraicClosure ℚ))) Λ).H 0 ≃+ Λ :=
  (smallEtaleConstSheafH0Equiv (Spec (.of (AlgebraicClosure ℚ))) Λ).trans
    { toFun f := f (IsLocalRing.closedPoint (AlgebraicClosure ℚ))
      invFun a := LocallyConstant.const _ a
      left_inv f := LocallyConstant.ext fun _ ↦ congrArg f (Subsingleton.elim _ _)
      right_inv _ := rfl, map_add' _ _ := rfl }


/-- **Ground witness (`Spec (Ω × Ω)`)**: explicit `H^0_ét(Spec (Ω × Ω), Λ) ≃+ Λ × Λ`. -/
@[expose] def smallEtaleConstSheafH0SpecAlgClosureRatProdEquiv (Λ : AddCommGrpCat.{0}) :
    (smallEtaleConstSheaf (Spec (.of (AlgebraicClosure ℚ × AlgebraicClosure ℚ))) Λ).H 0 ≃+
      Λ × Λ := by
  let Ω := AlgebraicClosure ℚ
  let p₁ : PrimeSpectrum (Ω × Ω) := PrimeSpectrum.comap (RingHom.fst Ω Ω) ⟨⊥, inferInstance⟩
  let p₂ : PrimeSpectrum (Ω × Ω) := PrimeSpectrum.comap (RingHom.snd Ω Ω) ⟨⊥, inferInstance⟩
  have hcover (x : PrimeSpectrum (Ω × Ω)) : x = p₁ ∨ x = p₂ := by
    have hmul : ((1 : Ω), (0 : Ω)) * ((0 : Ω), (1 : Ω)) ∈ x.asIdeal := by
      rw [Prod.mk_mul_mk, mul_zero, zero_mul]; exact x.asIdeal.zero_mem
    rcases x.isPrime.mem_or_mem hmul with h1 | h2
    · right; refine PrimeSpectrum.ext (Ideal.ext fun ⟨a, b⟩ ↦ ⟨fun hab ↦ ?_, fun hb ↦ ?_⟩)
      · change b = 0; by_contra hb0
        have hmem : ((0 : Ω), (1 : Ω)) ∈ x.asIdeal := by
          have := x.asIdeal.mul_mem_left ((0 : Ω), b⁻¹) hab
          simpa [inv_mul_cancel₀ hb0] using this
        have h1mem : ((1 : Ω), (1 : Ω)) ∈ x.asIdeal := by
          simpa using x.asIdeal.add_mem h1 hmem
        exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
      · have : b = 0 := hb; subst this
        simpa using x.asIdeal.mul_mem_left (a, (0 : Ω)) h1
    · left; refine PrimeSpectrum.ext (Ideal.ext fun ⟨a, b⟩ ↦ ⟨fun hab ↦ ?_, fun ha ↦ ?_⟩)
      · change a = 0; by_contra ha0
        have hmem : ((1 : Ω), (0 : Ω)) ∈ x.asIdeal := by
          have := x.asIdeal.mul_mem_left (a⁻¹, (0 : Ω)) hab
          simpa [inv_mul_cancel₀ ha0] using this
        have h1mem : ((1 : Ω), (1 : Ω)) ∈ x.asIdeal := by
          simpa using x.asIdeal.add_mem hmem h2
        exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
      · have : a = 0 := ha; subst this
        simpa using x.asIdeal.mul_mem_left ((0 : Ω), b) h2
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have hmem : ((0 : Ω), (1 : Ω)) ∈ p₁.asIdeal := rfl
    rw [h] at hmem; exact one_ne_zero hmem
  have hcl₁ : IsOpen ({p₁} : Set (PrimeSpectrum (Ω × Ω))) := by
    have heq : ({p₁} : Set (PrimeSpectrum (Ω × Ω))) =
        (PrimeSpectrum.basicOpen ((1 : Ω), (0 : Ω)) : Set (PrimeSpectrum (Ω × Ω))) := by
      ext x; rcases hcover x with rfl | rfl
      · exact ⟨fun _ h ↦ one_ne_zero (Ideal.mem_bot.mp h), fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ (hp12 h.symm).elim, fun h ↦ (h (Ideal.mem_bot.mpr rfl)).elim⟩
    rw [heq]; exact (PrimeSpectrum.basicOpen _).isOpen
  have hcl₂ : IsOpen ({p₂} : Set (PrimeSpectrum (Ω × Ω))) := by
    have heq : ({p₂} : Set (PrimeSpectrum (Ω × Ω))) =
        (PrimeSpectrum.basicOpen ((0 : Ω), (1 : Ω)) : Set (PrimeSpectrum (Ω × Ω))) := by
      ext x; rcases hcover x with rfl | rfl
      · exact ⟨fun h ↦ (hp12 h).elim, fun h ↦ (h (Ideal.mem_bot.mpr rfl)).elim⟩
      · exact ⟨fun _ h ↦ one_ne_zero (Ideal.mem_bot.mp h), fun _ ↦ rfl⟩
    rw [heq]; exact (PrimeSpectrum.basicOpen _).isOpen
  classical
  refine (smallEtaleConstSheafH0Equiv (Spec (.of (Ω × Ω))) Λ).trans
    { toFun f := (f p₁, f p₂)
      invFun ab := ⟨fun x ↦ if x = p₁ then ab.1 else ab.2, by
        intro s; rw [isOpen_iff_forall_mem_open]
        intro x hx; rcases hcover x with rfl | rfl
        · exact ⟨{p₁}, by rintro _ rfl; exact hx, hcl₁, rfl⟩
        · exact ⟨{p₂}, by rintro _ rfl; exact hx, hcl₂, rfl⟩⟩
      left_inv f := LocallyConstant.ext fun x ↦ by
        change (if x = p₁ then f p₁ else f p₂) = f x
        rcases hcover x with rfl | rfl
        · split_ifs with h
          · rfl
          · exact (h rfl).elim
        · split_ifs with h
          · exact (hp12 h.symm).elim
          · rfl
      right_inv ab := Prod.ext
        (by change (if p₁ = p₁ then ab.1 else ab.2) = ab.1
            split_ifs with h
            · rfl
            · exact (h rfl).elim)
        (by change (if p₂ = p₁ then ab.1 else ab.2) = ab.2
            split_ifs with h
            · exact (hp12 h.symm).elim
            · rfl)
      map_add' _ _ := rfl }

/-- **Ground witness (`ℙ¹_Ω`)**: `H^0_ét(ℙ¹_Ω, Λ) ≃+ Λ` for `Ω = AlgebraicClosure ℚ`. -/
@[expose] def smallEtaleConstSheafH0ProjectiveLineEquiv (Λ : AddCommGrpCat.{0}) :
    (smallEtaleConstSheaf (projectiveLine (AlgebraicClosure ℚ)) Λ).H 0 ≃+ Λ := by
  have _ : IsIntegral (projectiveLine (AlgebraicClosure ℚ)) :=
    projectiveLine.isIntegral (AlgebraicClosure ℚ)
  have _ : ConnectedSpace (projectiveLine (AlgebraicClosure ℚ)) := inferInstance
  let x₀ : projectiveLine (AlgebraicClosure ℚ) := projectiveLine.infinity (AlgebraicClosure ℚ)
  exact (smallEtaleConstSheafH0Equiv (projectiveLine (AlgebraicClosure ℚ)) Λ).trans
    { toFun f := f x₀
      invFun a := LocallyConstant.const _ a
      left_inv f := LocallyConstant.ext fun x ↦ f.isLocallyConstant.apply_eq_of_isPreconnected
        isPreconnected_univ (Set.mem_univ x) (Set.mem_univ x₀)
      right_inv _ := rfl, map_add' _ _ := rfl }


private lemma smallEtalePowHom_eq_nsmul (S : Scheme.{0}) (n : ℕ) :
    S.smallEtalePowHom n = n • 𝟙 S.smallEtaleGm := by
  apply Sheaf.hom_ext; apply NatTrans.ext; funext U
  cases U with | op U =>
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro u
  let u' : Additive Γ(U.left, ⊤)ˣ := u
  have hns : ∀ k : ℕ,
      ((k • 𝟙 S.smallEtaleGm : S.smallEtaleGm ⟶ S.smallEtaleGm).hom.app (op U)) u' =
        k • u' := by
    intro k; induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul]
      change ((k • 𝟙 S.smallEtaleGm : S.smallEtaleGm ⟶ S.smallEtaleGm).hom.app (op U)) u' +
        ((𝟙 S.smallEtaleGm : S.smallEtaleGm ⟶ S.smallEtaleGm).hom.app (op U)) u' = _
      rw [ih]; rfl
  change (S.smallEtalePowHom n).hom.app (op U) u' =
    ((n • 𝟙 S.smallEtaleGm : S.smallEtaleGm ⟶ S.smallEtaleGm).hom.app (op U)) u'
  exact (S.smallEtalePowHom_app_apply n U u').trans
    ((Additive.toMul.injective (by rw [toMul_nsmul, toMul_ofMul])).trans (hns n).symm)

private lemma sheafH_map_nsmul_id {S : Scheme.{0}}
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{0}) (n k : ℕ) (x : F.H k) :
    Sheaf.H.map (n • 𝟙 F) k x = n • x := by
  induction n with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    have hadd : Sheaf.H.map (0 : F ⟶ F) k x =
        Sheaf.H.map (0 : F ⟶ F) k x + Sheaf.H.map (0 : F ⟶ F) k x := by
      conv_lhs => rw [← zero_add (0 : F ⟶ F)]
      exact Sheaf.H.map_add_apply 0 0 x
    exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, Sheaf.H.map_add_apply, ih, Sheaf.H.map_id_apply]


/-- **Drop-one-hypothesis sharpness (`Spec ℚ`)**: dropping `IsTest` (non-separably closed base `ℚ`)
allows nontrivial degree-`1` small étale cohomology `H^1_ét(Spec ℚ, μ_2) ≠ 0`, showing that
test-ring acyclicity `smallEtaleH_spec_testRing_subsingleton` is sharp. -/
theorem sharpness_drop_isTest_spec_rat_mu_two :
    Nontrivial (((Spec (.of ℚ)).smallEtaleMu 2).H 1) :=
  Scheme.nontrivial_H1_smallEtaleMu_two_spec_rat

end GroundWitnessesAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale
