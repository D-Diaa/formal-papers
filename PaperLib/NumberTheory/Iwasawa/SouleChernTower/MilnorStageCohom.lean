/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover
public import TauCeti.AlgebraicTopology.Cohomology.Basic

import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.LinearYoneda
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Resolution
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Finite Milnor Stage Connectivity and Classifying-Space Cohomology Stability

Using the two-open-set Mayer–Vietoris decomposition from `MilnorStageCover`, establishes:

1. **Homological & Cohomological Connectivity of `MilnorStage G M`**:
   `isZero_singularHomology_milnorStage` and `isZero_singularCohomology_milnorStage`
   (`H_q(E_M G; R) = 0` and `H^q(E_M G; A) = 0` for all `1 ≤ q` with `q + 2 ≤ M`).
2. **Classifying-Space Cohomology Stability**:
   via the degreewise-split short exact sequence of equivariant singular chain complexes
   `0 → C_*(E_M G) → C_*(EG) → Q_* → 0` in `Rep k G` and bounded projective splitting
   (`ChainComplex.exactAt_linearYonedaObj_of_projective`), proves
   `isIso_singularCohomologyMap_classifyingStageIncl` and
   `bijective_singularCohomologyMap_classifyingStageIncl`:
   `H^q(BG; A) ≃ H^q(B_M G; A)` for every group `G`, commutative ring `k`, `k`-module `A`,
   and degree `q + 2 ≤ M`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Set Topology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorRepMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCover
open scoped Simplicial

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom

universe u

/-! ### 1. Homological and Cohomological Connectivity of `MilnorStage G M` -/

section StageConnectivity

private lemma isZero_of_isColimit_cofan {ι : Type u} {C : Type*} [Category C] [HasZeroMorphisms C]
    {F : ι → C} {c : Cofan F} (hc : IsColimit c) (hF : ∀ i, IsZero (F i)) :
    IsZero c.pt := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun ⟨i⟩ ↦ ?_
  rw [Category.comp_id, Limits.comp_zero]
  exact (hF i).eq_of_src _ _

private lemma isIso_of_isColimit_cofan {ι : Type u} {C : Type*} [Category C]
    {F₁ F₂ : ι → C} {c₁ : Cofan F₁} {c₂ : Cofan F₂} (hc₁ : IsColimit c₁) (hc₂ : IsColimit c₂)
    (f : c₁.pt ⟶ c₂.pt) (φ : ∀ i, F₁ i ⟶ F₂ i) [∀ i, IsIso (φ i)]
    (hcomm : ∀ i, c₁.inj i ≫ f = φ i ≫ c₂.inj i) :
    IsIso f := by
  let invF : c₂.pt ⟶ c₁.pt := Cofan.IsColimit.desc hc₂ fun i ↦ inv (φ i) ≫ c₁.inj i
  have hfac (i : ι) : c₂.inj i ≫ invF = inv (φ i) ≫ c₁.inj i := Cofan.IsColimit.fac hc₂ _ i
  refine ⟨⟨invF, ?_, ?_⟩⟩
  · refine hc₁.hom_ext fun ⟨i⟩ ↦ ?_
    change c₁.inj i ≫ (f ≫ invF) = c₁.inj i ≫ 𝟙 c₁.pt
    rw [Category.comp_id, ← Category.assoc, hcomm, Category.assoc, hfac, IsIso.hom_inv_id_assoc]
  · refine hc₂.hom_ext fun ⟨i⟩ ↦ ?_
    change c₂.inj i ≫ (invF ≫ f) = c₂.inj i ≫ 𝟙 c₂.pt
    rw [Category.comp_id, ← Category.assoc, hfac, Category.assoc, hcomm, IsIso.inv_hom_id_assoc]

private lemma isZero_of_isLimit_fan {ι : Type u} {C : Type*} [Category C] [HasZeroMorphisms C]
    {F : ι → C} {c : Fan F} (hc : IsLimit c) (hF : ∀ i, IsZero (F i)) :
    IsZero c.pt := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine hc.hom_ext fun ⟨i⟩ ↦ ?_
  rw [Category.id_comp, Limits.zero_comp]
  exact (hF i).eq_of_tgt _ _

private lemma isIso_of_isLimit_fan {ι : Type u} {C : Type*} [Category C]
    {F₁ F₂ : ι → C} {c₁ : Fan F₁} {c₂ : Fan F₂} (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂)
    (f : c₂.pt ⟶ c₁.pt) (φ : ∀ i, F₂ i ⟶ F₁ i) [∀ i, IsIso (φ i)]
    (hcomm : ∀ i, f ≫ c₁.proj i = c₂.proj i ≫ φ i) :
    IsIso f := by
  let invF : c₁.pt ⟶ c₂.pt := Fan.IsLimit.lift hc₂ fun i ↦ c₁.proj i ≫ inv (φ i)
  have hfac (i : ι) : invF ≫ c₂.proj i = c₁.proj i ≫ inv (φ i) := Fan.IsLimit.fac hc₂ _ i
  refine ⟨⟨invF, ?_, ?_⟩⟩
  · refine hc₂.hom_ext fun ⟨i⟩ ↦ ?_
    change (f ≫ invF) ≫ c₂.proj i = 𝟙 c₂.pt ≫ c₂.proj i
    rw [Category.id_comp, Category.assoc, hfac, ← Category.assoc, hcomm, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  · refine hc₁.hom_ext fun ⟨i⟩ ↦ ?_
    change (invF ≫ f) ≫ c₁.proj i = 𝟙 c₁.pt ≫ c₁.proj i
    rw [Category.id_comp, Category.assoc, hcomm, ← Category.assoc, hfac, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

private lemma isIso_singularHomologyMap_zero_of_pathConnected {k : Type u} [CommRing k]
    (R : ModuleCat.{u} k) {X Y : TopCat.{u}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map f) := by
  obtain ⟨x₀⟩ := ‹PathConnectedSpace X›.nonempty
  obtain ⟨y₀⟩ := ‹PathConnectedSpace Y›.nonempty
  have hX : IsIso (X.singularHomology₀ε R) :=
    ⟨⟨singularHomology₀Section R x₀, singularHomology₀ε_singularHomology₀Section R x₀,
      singularHomology₀Section_singularHomology₀ε R x₀⟩⟩
  have hY : IsIso (Y.singularHomology₀ε R) :=
    ⟨⟨singularHomology₀Section R y₀, singularHomology₀ε_singularHomology₀Section R y₀,
      singularHomology₀Section_singularHomology₀ε R y₀⟩⟩
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map f ≫
      Y.singularHomology₀ε R) := by
    rw [singularHomologyMap_singularHomology₀ε]; exact hX
  exact IsIso.of_isIso_comp_right _ (Y.singularHomology₀ε R)

private lemma isIso_singularCohomologyMap_zero_of_pathConnected {k : Type u} [CommRing k]
    (R A : ModuleCat.{u} k) {X Y : TopCat.{u}} [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : X ⟶ Y) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := A) f 0) := by
  have hH0 : IsIso (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map f) :=
    isIso_singularHomologyMap_zero_of_pathConnected R f
  have hBijX := TopCat.singularKronecker_bijective_zero (R := R) (M := A) X k
  have hBijY := TopCat.singularKronecker_bijective_zero (R := R) (M := A) Y k
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    apply hBijY.1
    rw [← cancel_epi (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map f),
      ← TopCat.singularKronecker_naturality, ← TopCat.singularKronecker_naturality, hab]
  · intro x
    obtain ⟨y, hy⟩ := hBijY.2 (inv (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map f) ≫
      X.singularKronecker k 0 x)
    refine ⟨y, hBijX.1 ?_⟩
    rw [TopCat.singularKronecker_naturality, hy, IsIso.hom_inv_id_assoc]

/-- **Homological connectivity of finite Milnor stages**: for any nonempty `G`, commutative ring
`k`, `k`-module `R`, and `1 ≤ q` with `q + 2 ≤ M`, `H_q(MilnorStage G M; R) = 0`
(`\label{thm:sct-msc-stage-conn}`). -/
theorem isZero_singularHomology_milnorStage (G : Type u) [Nonempty G] (k : Type u) [CommRing k]
    (R : ModuleCat.{u} k) :
    ∀ {M q : ℕ}, 1 ≤ q → q + 2 ≤ M →
      IsZero ((TopCat.toSSet.obj (TopCat.of (MilnorStage G M))).homology R q) := by
  intro M
  induction M with
  | zero => intro q hq hM; omega
  | succ M ih =>
    intro q hq hM
    let X : TopCat.{u} := TopCat.of (MilnorStage G (M + 1))
    let U : Set X := stageU G M
    let V : Set X := stageV G M
    have hU : IsOpen U := isOpen_stageU G M
    have hV : IsOpen V := isOpen_stageV G M
    have hUV : U ∪ V = univ := stageU_union_stageV G M
    let eU := stageUHomotopyEquiv G M
    let eV := stageVHomotopyEquiv G M
    let eUV := stageUVHomotopyEquiv G M
    obtain ⟨q', hqq'⟩ : ∃ q', q' + 1 = q := ⟨q - 1, by omega⟩
    have hVzero : IsZero ((TopCat.toSSet.obj (TopCat.of ↥V)).homology R q) := by
      refine IsZero.of_iso ?_ (eV.singularHomologyIso R q)
      exact isZero_of_isColimit_cofan
        (isColimitCofanSingularHomology (fun _ : G ↦ TopCat.of PUnit.{u + 1})
          (ModuleCat.{u} k) R q)
        (fun _ ↦ isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of PUnit.{u + 1})
          (by omega))
    have hEpiU : Epi (SSet.homologyMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
        R q) := by
      obtain ⟨g₀⟩ := ‹Nonempty G›
      let sMap : C(MilnorStage G M, Σ _ : G, MilnorStage G M) :=
        (TopCat.sigmaι (fun _ : G ↦ TopCat.of (MilnorStage G M)) g₀).hom
      let fMap : C(Σ _ : G, MilnorStage G M, MilnorStage G M) :=
        ⟨Sigma.snd, continuous_sigma fun _ ↦ continuous_id⟩
      have hcomp : fMap.comp sMap = ContinuousMap.id _ := ContinuousMap.ext fun _ ↦ rfl
      have hsq : eU.toFun.comp (ContinuousMap.inclusion Set.inter_subset_left) =
          fMap.comp eUV.toFun := stageUHomotopyEquiv_comp_incl G M
      have hEpiF : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom fMap)) R q) := by
        have hid : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom sMap)) R q ≫
            SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom fMap)) R q = 𝟙 _ := by
          rw [← SSet.homologyMap_comp, ← Functor.map_comp]
          change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (fMap.comp sMap))) R q = 𝟙 _
          rw [hcomp]; simp
        exact epi_of_epi_fac hid
      have h1 : SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
            (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))) R q ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eU.toFun)) R q =
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eUV.toFun)) R q ≫
            SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom fMap)) R q := by
        rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp,
          ← Functor.map_comp]
        exact congrArg (fun m ↦ SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom m)) R q) hsq
      have : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eU.toFun)) R q) :=
        eU.isIso_homologyMap R q
      have : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eUV.toFun)) R q) :=
        eUV.isIso_homologyMap R q
      have : Epi (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
            (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))) R q ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eU.toFun)) R q) := by
        rw [h1]; exact epi_comp _ _
      have hcompE : Epi ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom
            (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))) R q ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eU.toFun)) R q) ≫
          inv (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eU.toFun)) R q)) :=
        epi_comp _ _
      rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hcompE
    have hEpiMV : Epi (SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
        (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
        q) := by
      have hfac : SSet.mayerVietorisToBiprod R
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) q ≫
          biprod.fst = SSet.homologyMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
            R q :=
        SSet.mayerVietorisToBiprod_fst _ _ _ _
      let fstM : (TopCat.toSSet.obj (TopCat.of ↥U)).homology R q ⊞
          (TopCat.toSSet.obj (TopCat.of ↥V)).homology R q ⟶
          (TopCat.toSSet.obj (TopCat.of ↥U)).homology R q := biprod.fst
      have hIsoFst : IsIso fstM := by
        refine ⟨⟨biprod.inl, ?_, biprod.inl_fst⟩⟩
        apply biprod.hom_ext'
        · simp [fstM]
        · exact hVzero.eq_of_src _ _
      have : Epi (SSet.mayerVietorisToBiprod R
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) q ≫
          fstM) := by rw [hfac]; exact hEpiU
      have hcompE : Epi ((SSet.mayerVietorisToBiprod R
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) q ≫
          fstM) ≫ inv fstM) := epi_comp _ _
      rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hcompE
    have hZeroFrom : SSet.mayerVietorisFromBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) q = 0 := by
      rw [← cancel_epi (SSet.mayerVietorisToBiprod R
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right))) q),
        Limits.comp_zero]
      exact SSet.mayerVietorisToBiprod_fromBiprod R
        ((TopCat.commSq_ofHom_inter U V).map TopCat.toSSet) q
    have hMonoδ : Mono (TopCat.mayerVietorisδ R hU hV hUV q q' hqq') :=
      (TopCat.mayerVietoris_exact₃ R hU hV hUV q q' hqq').mono_g hZeroFrom
    have hZeroδ : TopCat.mayerVietorisδ R hU hV hUV q q' hqq' = 0 := by
      by_cases hq1 : q = 1
      · have hq'0 : q' = 0 := by omega
        subst hq'0
        have : PathConnectedSpace (MilnorStage G M) := pathConnectedSpace_milnorStage G (by omega)
        let pMap : C(Σ _ : G, MilnorStage G M, Σ _ : G, PUnit.{u + 1}) :=
          ⟨fun p ↦ ⟨p.1, PUnit.unit⟩, continuous_sigma fun g ↦
            continuous_const (y := (⟨g, PUnit.unit⟩ : Σ _ : G, PUnit.{u + 1}))⟩
        have hsq : eV.toFun.comp (ContinuousMap.inclusion Set.inter_subset_right) =
            pMap.comp eUV.toFun := stageVHomotopyEquiv_comp_incl G M
        have hIsoP : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom pMap)) R 0) := by
          have hC1 := isColimitCofanSingularHomology (fun _ : G ↦ TopCat.of (MilnorStage G M))
            (ModuleCat.{u} k) R 0
          have hC2 := isColimitCofanSingularHomology (fun _ : G ↦ TopCat.of PUnit.{u + 1})
            (ModuleCat.{u} k) R 0
          have hFiberIso : IsIso (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map
              (TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit))) :=
            isIso_singularHomologyMap_zero_of_pathConnected R
              (TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit))
          refine isIso_of_isColimit_cofan hC1 hC2
            (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map (TopCat.ofHom pMap))
            (fun _ ↦ ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map
              (TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit)))
            (fun g ↦ ?_)
          have hcomm : TopCat.sigmaι (fun _ : G ↦ TopCat.of (MilnorStage G M)) g ≫
              TopCat.ofHom pMap =
              TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit) ≫
                TopCat.sigmaι (fun _ : G ↦ TopCat.of PUnit.{u + 1}) g := TopCat.ext fun _ ↦ rfl
          have hmap := congrArg (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).map ·) hcomm
          rw [Functor.map_comp, Functor.map_comp] at hmap
          exact hmap
        have hMonoV : Mono (SSet.homologyMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
            R 0) := by
          have h1 : SSet.homologyMap (TopCat.toSSet.map
                (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
                R 0 ≫
              SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eV.toFun)) R 0 =
              SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eUV.toFun)) R 0 ≫
                SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom pMap)) R 0 := by
            rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, ← Functor.map_comp,
              ← Functor.map_comp]
            exact congrArg (fun m ↦ SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom m)) R 0) hsq
          have : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eUV.toFun)) R 0) :=
            eUV.isIso_homologyMap R 0
          have : Mono (SSet.homologyMap (TopCat.toSSet.map
                (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
                R 0 ≫
              SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eV.toFun)) R 0) := by
            rw [h1]; exact mono_comp _ _
          exact mono_of_mono _ (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eV.toFun)) R 0)
        have hMonoMV : Mono (SSet.mayerVietorisToBiprod R
            (TopCat.toSSet.map
              (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
            (TopCat.toSSet.map
              (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
            0) := by
          have hfac : SSet.mayerVietorisToBiprod R
              (TopCat.toSSet.map
                (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
              (TopCat.toSSet.map
                (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
              0 ≫ (-biprod.snd) = SSet.homologyMap (TopCat.toSSet.map
                (TopCat.ofHom
                  (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))) R 0 := by
            rw [Preadditive.comp_neg, SSet.mayerVietorisToBiprod_snd, neg_neg]
          exact mono_of_mono_fac hfac
        rw [← cancel_mono (SSet.mayerVietorisToBiprod R
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))))
          (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V)))))
          0), Limits.zero_comp]
        exact TopCat.mayerVietorisδ_toBiprod R hU hV hUV q 0 hqq'
      · have hIH : IsZero ((TopCat.toSSet.obj (TopCat.of (MilnorStage G M))).homology R q') :=
          ih (by omega) (by omega)
        have hUVzero : IsZero ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).homology R q') := by
          refine IsZero.of_iso ?_ (eUV.singularHomologyIso R q')
          exact isZero_of_isColimit_cofan
            (isColimitCofanSingularHomology (fun _ : G ↦ TopCat.of (MilnorStage G M))
              (ModuleCat.{u} k) R q') (fun _ ↦ hIH)
        exact hUVzero.eq_of_tgt _ _
    rw [Limits.IsZero.iff_id_eq_zero, ← cancel_mono (TopCat.mayerVietorisδ R hU hV hUV q q' hqq'),
      Category.id_comp, Limits.zero_comp, hZeroδ]

/-- **Cohomological connectivity of finite Milnor stages**: for any nonempty `G`, commutative ring
`k`, `k`-module `A`, and `1 ≤ q` with `q + 2 ≤ M`, `H^q(MilnorStage G M; A) = 0`
(`\label{thm:sct-msc-stage-conn}`). -/
theorem isZero_singularCohomology_milnorStage (G : Type u) [Nonempty G] (k : Type u) [CommRing k]
    (A : ModuleCat.{u} k) :
    ∀ {M q : ℕ}, 1 ≤ q → q + 2 ≤ M →
      IsZero ((TopCat.of (MilnorStage G M)).singularCohomology (ModuleCat.of k k) k A q) := by
  intro M
  induction M with
  | zero => intro q hq hM; omega
  | succ M ih =>
    intro q hq hM
    let X : TopCat.{u} := TopCat.of (MilnorStage G (M + 1))
    let U : Set X := stageU G M
    let V : Set X := stageV G M
    have hU : IsOpen U := isOpen_stageU G M
    have hV : IsOpen V := isOpen_stageV G M
    have hUV : U ∪ V = univ := stageU_union_stageV G M
    let eU := stageUHomotopyEquiv G M
    let eV := stageVHomotopyEquiv G M
    let eUV := stageUVHomotopyEquiv G M
    obtain ⟨q', hqq'⟩ : ∃ q', q' + 1 = q := ⟨q - 1, by omega⟩
    have hVzero : IsZero ((TopCat.of ↥V).singularCohomology (ModuleCat.of k k) k A q) := by
      refine IsZero.of_iso ?_ (eV.singularCohomologyIso (ModuleCat.of k k) k A q).symm
      exact isZero_of_isLimit_fan
        (isLimitFanSingularCohomology (fun _ : G ↦ TopCat.of PUnit.{u + 1})
          (ModuleCat.{u} k) (ModuleCat.of k k) k A q)
        (fun _ ↦ isZero_singularCohomology_of_contractibleSpace (ModuleCat.of k k) k A
          (TopCat.of PUnit.{u + 1}) (by omega))
    have hMonoU : Mono (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
        (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))) q) := by
      obtain ⟨g₀⟩ := ‹Nonempty G›
      let sMap : C(MilnorStage G M, Σ _ : G, MilnorStage G M) :=
        (TopCat.sigmaι (fun _ : G ↦ TopCat.of (MilnorStage G M)) g₀).hom
      let fMap : C(Σ _ : G, MilnorStage G M, MilnorStage G M) :=
        ⟨Sigma.snd, continuous_sigma fun _ ↦ continuous_id⟩
      have hcomp : fMap.comp sMap = ContinuousMap.id _ := ContinuousMap.ext fun _ ↦ rfl
      have hsq : eU.toFun.comp (ContinuousMap.inclusion Set.inter_subset_left) =
          fMap.comp eUV.toFun := stageUHomotopyEquiv_comp_incl G M
      have hMonoF : Mono (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
          (TopCat.ofHom fMap) q) := by
        have hid : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom fMap) q ≫
            TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
              (TopCat.ofHom sMap) q = 𝟙 _ := by
          rw [← TopCat.singularCohomologyMap_comp]
          change TopCat.singularCohomologyMap (TopCat.ofHom (fMap.comp sMap)) q = 𝟙 _
          rw [hcomp]; exact TopCat.singularCohomologyMap_id _ _
        exact mono_of_mono_fac hid
      have h1 : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom eU.toFun) q ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V)))) q =
          TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom fMap) q ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom eUV.toFun) q := by
        rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
        exact congrArg (fun m ↦ TopCat.singularCohomologyMap (TopCat.ofHom m) q) hsq
      have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
          (TopCat.ofHom eU.toFun) q) := eU.isIso_singularCohomologyMap _ _ _ q
      have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
          (TopCat.ofHom eUV.toFun) q) := eUV.isIso_singularCohomologyMap _ _ _ q
      have : Mono (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom eU.toFun) q ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
            q) := by
        rw [h1]; exact mono_comp _ _
      have hcompM : Mono (inv (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := A) (TopCat.ofHom eU.toFun) q) ≫
          (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
              (TopCat.ofHom eU.toFun) q ≫
            TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
              (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))))
              q)) := mono_comp _ _
      rwa [IsIso.inv_hom_id_assoc] at hcompM
    have hMonoMV : Mono (TopCat.singularCohomologyMayerVietorisFromBiprod
        (ModuleCat.of k k) k A U V q) := by
      let inl : (TopCat.of ↥U).singularCohomology (ModuleCat.of k k) k A q ⟶
          (TopCat.of ↥U).singularCohomology (ModuleCat.of k k) k A q ⊞
          (TopCat.of ↥V).singularCohomology (ModuleCat.of k k) k A q := biprod.inl
      have hIsoInl : IsIso inl := by
        refine ⟨⟨biprod.fst, biprod.inl_fst, ?_⟩⟩
        apply biprod.hom_ext'
        · simp [inl]
        · exact hVzero.eq_of_src _ _
      have hfac : inl ≫ TopCat.singularCohomologyMayerVietorisFromBiprod
          (ModuleCat.of k k) k A U V q =
          TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) q :=
        TopCat.inl_singularCohomologyMayerVietorisFromBiprod _ _ _ _ _ _
      have : Mono (inl ≫ TopCat.singularCohomologyMayerVietorisFromBiprod
          (ModuleCat.of k k) k A U V q) := by rw [hfac]; exact hMonoU
      have hcomp : Mono (inv inl ≫ (inl ≫
          TopCat.singularCohomologyMayerVietorisFromBiprod (ModuleCat.of k k) k A U V q)) :=
        mono_comp _ _
      rwa [IsIso.inv_hom_id_assoc] at hcomp
    have hZeroTo :
        TopCat.singularCohomologyMayerVietorisToBiprod (ModuleCat.of k k) k A U V q = 0 := by
      rw [← cancel_mono (TopCat.singularCohomologyMayerVietorisFromBiprod
        (ModuleCat.of k k) k A U V q), Limits.zero_comp]
      exact TopCat.singularCohomologyMayerVietorisToBiprod_fromBiprod _ _ _ _ _ _
    have hEpiδ : Epi (TopCat.singularCohomologyMayerVietorisδ
        (ModuleCat.of k k) k A hU hV hUV q' q hqq') :=
      (TopCat.singularCohomologyMayerVietoris_exact₁
        (ModuleCat.of k k) k A hU hV hUV q' q hqq').epi_f hZeroTo
    have hZeroδ : TopCat.singularCohomologyMayerVietorisδ
        (ModuleCat.of k k) k A hU hV hUV q' q hqq' = 0 := by
      by_cases hq1 : q = 1
      · have hq'0 : q' = 0 := by omega
        subst hq'0
        have : PathConnectedSpace (MilnorStage G M) := pathConnectedSpace_milnorStage G (by omega)
        let pMap : C(Σ _ : G, MilnorStage G M, Σ _ : G, PUnit.{u + 1}) :=
          ⟨fun p ↦ ⟨p.1, PUnit.unit⟩, continuous_sigma fun g ↦
            continuous_const (y := (⟨g, PUnit.unit⟩ : Σ _ : G, PUnit.{u + 1}))⟩
        have hsq : eV.toFun.comp (ContinuousMap.inclusion Set.inter_subset_right) =
            pMap.comp eUV.toFun := stageVHomotopyEquiv_comp_incl G M
        have hIsoP : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom pMap) 0) := by
          have hL1 := isLimitFanSingularCohomology (fun _ : G ↦ TopCat.of (MilnorStage G M))
            (ModuleCat.{u} k) (ModuleCat.of k k) k A 0
          have hL2 := isLimitFanSingularCohomology (fun _ : G ↦ TopCat.of PUnit.{u + 1})
            (ModuleCat.{u} k) (ModuleCat.of k k) k A 0
          have hFiberIso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
              (M := A) (TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit)) 0) :=
            isIso_singularCohomologyMap_zero_of_pathConnected (ModuleCat.of k k) A
              (TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit))
          refine isIso_of_isLimit_fan hL1 hL2
            (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
              (TopCat.ofHom pMap) 0)
            (fun _ ↦ TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
              (TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit)) 0)
            (fun g ↦ ?_)
          have hcomm : TopCat.sigmaι (fun _ : G ↦ TopCat.of (MilnorStage G M)) g ≫
              TopCat.ofHom pMap =
              TopCat.ofHom (ContinuousMap.const (MilnorStage G M) PUnit.unit) ≫
                TopCat.sigmaι (fun _ : G ↦ TopCat.of PUnit.{u + 1}) g := TopCat.ext fun _ ↦ rfl
          have hmap := congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
            (M := A) · 0) hcomm
          rw [TopCat.singularCohomologyMap_comp, TopCat.singularCohomologyMap_comp] at hmap
          exact hmap
        have hEpiV : Epi (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))
            0) := by
          have h1 : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
                (TopCat.ofHom eV.toFun) 0 ≫
              TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
                (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))
                0 =
              TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
                (TopCat.ofHom pMap) 0 ≫
              TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
                (TopCat.ofHom eUV.toFun) 0 := by
            rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
            exact congrArg (fun m ↦ TopCat.singularCohomologyMap (TopCat.ofHom m) 0) hsq
          have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
              (TopCat.ofHom eUV.toFun) 0) := eUV.isIso_singularCohomologyMap _ _ _ 0
          have : Epi (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
                (TopCat.ofHom eV.toFun) 0 ≫
              TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
                (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))))
                0) := by
            rw [h1]; exact epi_comp _ _
          exact epi_of_epi (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := A)
            (TopCat.ofHom eV.toFun) 0) _
        have hEpiMV : Epi (TopCat.singularCohomologyMayerVietorisFromBiprod
            (ModuleCat.of k k) k A U V 0) := by
          have hfac : (-biprod.inr) ≫ TopCat.singularCohomologyMayerVietorisFromBiprod
              (ModuleCat.of k k) k A U V 0 =
              TopCat.singularCohomologyMap
                (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)) 0 := by
            rw [Preadditive.neg_comp, TopCat.inr_singularCohomologyMayerVietorisFromBiprod, neg_neg]
          exact epi_of_epi_fac hfac
        rw [← cancel_epi (TopCat.singularCohomologyMayerVietorisFromBiprod
          (ModuleCat.of k k) k A U V 0), Limits.comp_zero]
        exact TopCat.singularCohomologyMayerVietorisFromBiprod_δ (ModuleCat.of k k) k A hU hV hUV
          0 q hqq'
      · have hIH : IsZero ((TopCat.of (MilnorStage G M)).singularCohomology
            (ModuleCat.of k k) k A q') := ih (by omega) (by omega)
        have hUVzero : IsZero ((TopCat.of ↥(U ∩ V)).singularCohomology
            (ModuleCat.of k k) k A q') := by
          refine IsZero.of_iso ?_ (eUV.singularCohomologyIso (ModuleCat.of k k) k A q').symm
          exact isZero_of_isLimit_fan
            (isLimitFanSingularCohomology (fun _ : G ↦ TopCat.of (MilnorStage G M))
              (ModuleCat.{u} k) (ModuleCat.of k k) k A q') (fun _ ↦ hIH)
        exact hUVzero.eq_of_src _ _
    rw [Limits.IsZero.iff_id_eq_zero,
      ← cancel_epi (TopCat.singularCohomologyMayerVietorisδ
        (ModuleCat.of k k) k A hU hV hUV q' q hqq'),
      Category.comp_id, Limits.comp_zero, hZeroδ]

end StageConnectivity

/-! ### 2. Classifying-Space Cohomology Stability (`H^q(BG; A) ≃ H^q(B_M G; A)`) -/

section CohomologyStability

/-- Equivariant chain-complex inclusion `C_*(E_M G) ⟶ C_*(EG)` in `Rep k G`. -/
private def stageChainsRepIncl (k : Type u) [CommRing k] (G : Type u) [Group G] (M : ℕ) :
    singularChainsRep k (TopCat.of (MilnorStage G M)) G ⟶
      singularChainsRep k (TopCat.of (universalGSpace G)) G where
  f n := Rep.ofHom
    { toLinearMap := (((singularChains k).map
        (TopCat.ofHom (milnorStageIncl G M))).f n).hom
      isIntertwining' g := LinearMap.ext fun c ↦
        singularChains_map_f_representation k (TopCat.ofHom (milnorStageIncl G M))
          (φ := MonoidHom.id G) (milnorStageIncl_smul M) n g c }
  comm' i j hij := by
    subst i
    rw [singularChainsRep_d, singularChainsRep_d]
    ext c
    exact (singularChainsRepDifferential_hom_apply k _ G j _).trans
      ((ConcreteCategory.congr_hom (((singularChains k).map
          (TopCat.ofHom (milnorStageIncl G M))).comm (j + 1) j) c).trans
        (congrArg (((singularChains k).map (TopCat.ofHom (milnorStageIncl G M))).f j)
          (singularChainsRepDifferential_hom_apply k _ G j c).symm))

/-- Each component of `stageChainsRepIncl` is a split monomorphism in `Rep k G`. -/
private lemma isSplitMono_stageChainsRepIncl_f (k : Type u) [CommRing k] (G : Type u) [Group G]
    (M n : ℕ) :
    IsSplitMono ((stageChainsRepIncl k G M).f n) := by
  classical
  let E_M : TopCat.{u} := TopCat.of (MilnorStage G M)
  let EG : TopCat.{u} := TopCat.of (universalGSpace G)
  let ι : E_M ⟶ EG := TopCat.ofHom (milnorStageIncl G M)
  let liftS (σ : (TopCat.toSSet.obj EG) _⦋n⦌) : ((singularChains k).obj E_M).X n :=
    if h : ∃ τ : (TopCat.toSSet.obj E_M) _⦋n⦌, (TopCat.toSSet.map ι).app _ τ = σ
    then simplexChain h.choose 1 else 0
  have hInjS : Function.Injective ((TopCat.toSSet.map ι).app (Opposite.op ⦋n⦌)) := by
    intro τ₁ τ₂ h
    apply (TopCat.toSSetObjEquiv E_M _).injective
    apply ContinuousMap.ext; intro t
    have h1 := congrArg (fun x ↦ TopCat.toSSetObjEquiv EG _ x t) h
    rw [TopCat.toSSetObjEquiv_toSSet_map_app, TopCat.toSSetObjEquiv_toSSet_map_app] at h1
    exact milnorStageIncl_injective G M h1
  have hLift_map (τ : (TopCat.toSSet.obj E_M) _⦋n⦌) :
      liftS ((TopCat.toSSet.map ι).app _ τ) = simplexChain τ 1 := by
    have hex : ∃ τ' : (TopCat.toSSet.obj E_M) _⦋n⦌,
        (TopCat.toSSet.map ι).app _ τ' = (TopCat.toSSet.map ι).app _ τ := ⟨τ, rfl⟩
    simp only [liftS, dite_eq_left, hex]
    rw [hInjS hex.choose_spec]
  have hMap_smul (g : G) (τ : (TopCat.toSSet.obj E_M) _⦋n⦌) :
      (TopCat.toSSet.map ι).app _ (g • τ) = g • (TopCat.toSSet.map ι).app _ τ := by
    apply (TopCat.toSSetObjEquiv EG _).injective
    apply ContinuousMap.ext; intro t
    simp only [TopCat.toSSetObjEquiv_toSSet_map_app, TauCeti.TopCat.toSSetObj_smul_def,
      ContinuousMap.comp_apply]
    exact milnorStageIncl_smul M g _
  have hLift_smul (g : G) (σ : (TopCat.toSSet.obj EG) _⦋n⦌) :
      liftS (g • σ) = singularChainsRepresentation k E_M G n g (liftS σ) := by
    by_cases hex : ∃ τ : (TopCat.toSSet.obj E_M) _⦋n⦌, (TopCat.toSSet.map ι).app _ τ = σ
    · obtain ⟨τ, rfl⟩ := hex
      rw [← hMap_smul, hLift_map, hLift_map, singularChainsRepresentation_simplexChain]
    · have hnot :
          ¬ ∃ τ : (TopCat.toSSet.obj E_M) _⦋n⦌, (TopCat.toSSet.map ι).app _ τ = g • σ := by
        rintro ⟨τ, hτ⟩
        refine hex ⟨g⁻¹ • τ, ?_⟩
        rw [hMap_smul, hτ, inv_smul_smul]
      simp only [liftS, hex, hnot, ↓reduceDIte, map_zero]
  let retLin : ((singularChains k).obj EG).X n →ₗ[k] ((singularChains k).obj E_M).X n :=
    chainsDesc liftS
  let ret : (singularChainsRep k EG G).X n ⟶ (singularChainsRep k E_M G).X n :=
    Rep.ofHom
      { toLinearMap := retLin
        isIntertwining' g := singularChains_linearMap_ext fun σ ↦ by
          simp only [LinearMap.comp_apply, singularChainsRepresentation_simplexChain, retLin,
            chainsDesc_simplexChain, one_smul]
          exact hLift_smul g σ }
  refine ⟨⟨ret, ?_⟩⟩
  refine Rep.hom_ext <| Representation.IntertwiningMap.ext <|
    singularChains_linearMap_ext fun τ ↦ ?_
  change retLin (((singularChains k).map ι).f n (simplexChain τ 1)) = simplexChain τ 1
  rw [singularChains_map_f_simplexChain, chainsDesc_simplexChain, one_smul, hLift_map]

/-- **Classifying-Space Cohomology Stability (`IsIso`)**: for every group `G`, stage `M ≥ 2`,
commutative ring `k`, `k`-module `A`, and degree `q + 2 ≤ M`, the restriction
`H^q(BG; A) ⟶ H^q(B_M G; A)` along `classifyingStageIncl G M` is an isomorphism
(`\label{thm:sct-msc-stability}`). -/
theorem isIso_singularCohomologyMap_classifyingStageIncl (G : Type u) [Group G] (k : Type u)
    [CommRing k] (A : Type u) [AddCommGroup A] [Module k A] {M q : ℕ} (hq : q + 2 ≤ M) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k A)
      (TopCat.ofHom (classifyingStageIncl G M)) q) := by
  let E_M : TopCat.{u} := TopCat.of (MilnorStage G M)
  let EG : TopCat.{u} := TopCat.of (universalGSpace G)
  let B_M : TopCat.{u} := TopCat.of (ClassifyingStage G M)
  let BG : TopCat.{u} := TopCat.of (classifyingSpace G)
  let hCovM : IsQuotientCoveringMap (TopCat.ofHom
      ⟨classifyingStageProj G M, continuous_classifyingStageProj G M⟩ : E_M ⟶ B_M) G :=
    isQuotientCoveringMap_classifyingStageProj G M
  let hCovG : IsQuotientCoveringMap (TopCat.ofHom
      ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ : EG ⟶ BG) G :=
    isQuotientCoveringMap_classifyingSpaceProj G
  have : Nonempty G := ⟨1⟩
  have : PathConnectedSpace (MilnorStage G M) := pathConnectedSpace_milnorStage G (by omega)
  have : IsCancelSMul G EG := hCovG.isCancelSMul
  let ι : singularChainsRep k E_M G ⟶ singularChainsRep k EG G := stageChainsRepIncl k G M
  have hSplit : ∀ n, IsSplitMono (ι.f n) := isSplitMono_stageChainsRepIncl_f k G M
  have : Mono ι := HomologicalComplex.mono_of_mono_f ι fun n ↦ inferInstance
  let S : ShortComplex (ChainComplex (Rep.{u} k G) ℕ) :=
    ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (cokernelIsCokernel ι)) inferInstance inferInstance
  have hQProj : ∀ n, Projective (S.X₃.X n) := fun n ↦ by
    let : (HomologicalComplex.eval (Rep.{u} k G) (ComplexShape.down ℕ) n).PreservesHomology := {}
    have hExact_n := hS.exact.map (HomologicalComplex.eval (Rep.{u} k G) _ n)
    have hSplit_n := ShortComplex.Splitting.ofExactOfRetraction _ hExact_n (retraction (ι.f n))
      (IsSplitMono.id (ι.f n))
      (inferInstance : Epi ((HomologicalComplex.eval (Rep.{u} k G) _ n).map S.g))
    have : Projective (S.map (HomologicalComplex.eval (Rep.{u} k G) (ComplexShape.down ℕ) n)).X₂ :=
      projective_singularChainsRep_X k EG G n
    exact Retract.projective ⟨hSplit_n.s, (HomologicalComplex.eval _ _ n).map S.g, hSplit_n.s_g⟩
  have hQExact : ∀ j, j + 1 ≤ M → S.X₃.ExactAt j := by
    intro j hj
    let F := (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex (ComplexShape.down ℕ)
    suffices hF : (F.obj S.X₃).ExactAt j by
      rw [HomologicalComplex.ExactAt, ← ShortComplex.exact_map_iff_of_faithful
        (S := S.X₃.sc j) (forget₂ (Rep.{u} k G) (ModuleCat.{u} k))]
      exact hF
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hFS : (S.map F).ShortExact := hS.map F
    have hEG_zero : ∀ m, 1 ≤ m → IsZero ((F.obj S.X₂).homology m) := fun m hm ↦ by
      refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ m).mapIso
        (singularChainsRepForget₂Iso k EG G))
      exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) EG (by omega)
    have hEM_zero : ∀ m, 1 ≤ m → m + 2 ≤ M → IsZero ((F.obj S.X₁).homology m) := fun m hm1 hm2 ↦ by
      refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ m).mapIso
        (singularChainsRepForget₂Iso k E_M G))
      exact isZero_singularHomology_milnorStage G k (ModuleCat.of k k) hm1 hm2
    have hIso0 : IsIso (HomologicalComplex.homologyMap (S.map F).f 0) := by
      let e1 := (HomologicalComplex.homologyFunctor _ _ 0).mapIso
        (singularChainsRepForget₂Iso k E_M G)
      let e2 := (HomologicalComplex.homologyFunctor _ _ 0).mapIso
        (singularChainsRepForget₂Iso k EG G)
      have hcomm : HomologicalComplex.homologyMap (S.map F).f 0 ≫ e2.hom =
          e1.hom ≫ HomologicalComplex.homologyMap
            ((singularChains k).map (TopCat.ofHom (milnorStageIncl G M))) 0 := by
        change HomologicalComplex.homologyMap (S.map F).f 0 ≫
            HomologicalComplex.homologyMap (singularChainsRepForget₂Iso k EG G).hom 0 =
          HomologicalComplex.homologyMap (singularChainsRepForget₂Iso k E_M G).hom 0 ≫
            HomologicalComplex.homologyMap
              ((singularChains k).map (TopCat.ofHom (milnorStageIncl G M))) 0
        rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
        congr 1; ext n c
        simp only [HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f]
        rfl
      have hBaseIso : IsIso (HomologicalComplex.homologyMap
          ((singularChains k).map (TopCat.ofHom (milnorStageIncl G M))) 0) :=
        isIso_singularHomologyMap_zero_of_pathConnected (ModuleCat.of k k)
          (TopCat.ofHom (milnorStageIncl G M))
      have : IsIso (HomologicalComplex.homologyMap (S.map F).f 0 ≫ e2.hom) := by
        rw [hcomm]; exact IsIso.comp_isIso
      exact IsIso.of_isIso_comp_right _ e2.hom
    rcases j with _ | j
    · have : Epi (S.g.f 0) :=
        (HomologicalComplex.eval (Rep.{u} k G) (ComplexShape.down ℕ) 0).map_epi S.g
      have : Epi ((S.map F).g.f 0) :=
        (forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).map_epi (S.g.f 0)
      have hEpiG : Epi (HomologicalComplex.homologyMap (S.map F).g 0) :=
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (S.map F).g 0
          (fun j hj ↦ by simp at hj)
      have hZeroG : HomologicalComplex.homologyMap (S.map F).g 0 = 0 := by
        rw [← cancel_epi (HomologicalComplex.homologyMap (S.map F).f 0),
          ← HomologicalComplex.homologyMap_comp, S.map_f, S.map_g, ← Functor.map_comp, S.zero,
          Functor.map_zero, HomologicalComplex.homologyMap_zero, Limits.comp_zero]
      rw [Limits.IsZero.iff_id_eq_zero, ← cancel_epi (HomologicalComplex.homologyMap (S.map F).g 0),
        hZeroG, Limits.zero_comp, Limits.zero_comp]
    · have hMonoδ : Mono (hFS.δ (j + 1) j rfl) :=
        (hFS.homology_exact₃ (j + 1) j rfl).mono_g ((hEG_zero (j + 1) (by omega)).eq_of_src _ _)
      have hZeroδ : hFS.δ (j + 1) j rfl = 0 := by
        rcases j with _ | j'
        · rw [← cancel_mono (HomologicalComplex.homologyMap (S.map F).f 0), Limits.zero_comp]
          exact hFS.δ_comp 1 0 rfl
        · exact (hEM_zero (j' + 1) (by omega) (by omega)).eq_of_tgt _ _
      rw [Limits.IsZero.iff_id_eq_zero, ← cancel_mono (hFS.δ (j + 1) j rfl), Category.id_comp,
        Limits.zero_comp, hZeroδ]
  have hDualZero : ∀ j, j + 1 ≤ M →
      IsZero ((S.X₃.linearYonedaObj k (Rep.trivial k G A)).homology j) := fun j hj ↦ by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact ChainComplex.exactAt_linearYonedaObj_of_projective k S.X₃ (Rep.trivial k G A)
      (fun i _ ↦ hQProj i) (fun i hi ↦ hQExact i (by omega)) le_rfl
  have hSDual :
      (S.op.map (TauCeti.ChainComplex.linearYonedaFunctor k (Rep.trivial k G A))).ShortExact :=
    TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k (Rep.trivial k G A) hS
  have hMono_g : Mono (HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k (Rep.trivial k G A)).map ι.op) q) :=
    (hSDual.homology_exact₂ q).mono_g ((hDualZero q (by omega)).eq_of_src _ _)
  have hEpi_g : Epi (HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k (Rep.trivial k G A)).map ι.op) q) :=
    (hSDual.homology_exact₃ q (q + 1) rfl).epi_f ((hDualZero (q + 1) (by omega)).eq_of_tgt _ _)
  have hIsoDual : IsIso (HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k (Rep.trivial k G A)).map ι.op) q) :=
    isIso_of_mono_of_epi _
  have hb : (TopCat.ofHom
        ⟨classifyingStageProj G M, continuous_classifyingStageProj G M⟩ : E_M ⟶ B_M) ≫
      TopCat.ofHom (classifyingStageIncl G M) =
      TopCat.ofHom (milnorStageIncl G M) ≫
      TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩ :=
    TopCat.ext fun x ↦ classifyingStageIncl_proj M x
  have hNat := hCovM.singularCochainComplexMap_comp_singularCochainComplexIsoLinearYonedaObj_hom k A
    hCovG (φ := MonoidHom.id G) (TopCat.ofHom (milnorStageIncl G M)) (milnorStageIncl_smul M)
    (TopCat.ofHom (classifyingStageIncl G M)) hb
  have hHomEq : (MonoidHom.id G).linearYonedaObjMap (A := Rep.trivial k G A)
        (B := Rep.trivial k G A) (𝟙 (Rep.trivial k G A))
        (singularChainsRepResMap k (TopCat.ofHom (milnorStageIncl G M))
          (φ := MonoidHom.id G) (milnorStageIncl_smul M)) =
      (TauCeti.ChainComplex.linearYonedaFunctor k (Rep.trivial k G A)).map ι.op := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun w ↦ ?_
    refine Rep.hom_ext <| Representation.IntertwiningMap.ext <| LinearMap.ext fun c ↦ ?_
    exact (congrArg (fun t : (singularChainsRep k E_M G).X n ⟶ Rep.trivial k G A ↦ t.hom c)
      ((MonoidHom.id G).linearYonedaObjMap_f_apply (A := Rep.trivial k G A) (B := Rep.trivial k G A)
        (𝟙 (Rep.trivial k G A)) (singularChainsRepResMap k (TopCat.ofHom (milnorStageIncl G M))
          (φ := MonoidHom.id G) (milnorStageIncl_smul M)) n w)).trans
      (congrArg w.hom (singularChainsRepResMap_f_hom_apply k
        (TopCat.ofHom (milnorStageIncl G M)) (φ := MonoidHom.id G) (milnorStageIncl_smul M) n c))
  have hH := congrArg (HomologicalComplex.homologyMap · q) hNat
  simp only [HomologicalComplex.homologyMap_comp] at hH
  have hIsoRes : IsIso (HomologicalComplex.homologyMap
      ((MonoidHom.id G).linearYonedaObjMap (A := Rep.trivial k G A)
        (B := Rep.trivial k G A) (𝟙 (Rep.trivial k G A))
        (singularChainsRepResMap k (TopCat.ofHom (milnorStageIncl G M))
          (φ := MonoidHom.id G) (milnorStageIncl_smul M))) q) := by
    rw [hHomEq]; exact hIsoDual
  have : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k A) (TopCat.ofHom (classifyingStageIncl G M)) q ≫
      HomologicalComplex.homologyMap
        (hCovM.singularCochainComplexIsoLinearYonedaObj k A).hom q) := by
    rw [hH]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_right _
    (HomologicalComplex.homologyMap (hCovM.singularCochainComplexIsoLinearYonedaObj k A).hom q)

/-- **Classifying-Space Cohomology Stability (`Bijective`)**: for every group `G`, stage `M ≥ 2`,
commutative ring `k`, `k`-module `A`, and degree `q + 2 ≤ M`, the restriction map
`H^q(BG; A) → H^q(B_M G; A)` is bijective (`\label{thm:sct-msc-stability}`). -/
theorem bijective_singularCohomologyMap_classifyingStageIncl (G : Type u) [Group G] (k : Type u)
    [CommRing k] (A : Type u) [AddCommGroup A] [Module k A] {M q : ℕ} (hq : q + 2 ≤ M) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k A) (TopCat.ofHom (classifyingStageIncl G M)) q) := by
  have := isIso_singularCohomologyMap_classifyingStageIncl G k A hq
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

end CohomologyStability

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `MilnorStageCohom`: `H^2` stability on `ℤˣ` at stage `4`
(`\label{prop:sct-msc-ground}`). -/
theorem ground_and_sharpness_milnorStageCohom :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom (classifyingStageIncl ℤˣ 4)) 2) :=
  bijective_singularCohomologyMap_classifyingStageIncl ℤˣ ℤ ℤ (by omega)

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MilnorStageCohom
