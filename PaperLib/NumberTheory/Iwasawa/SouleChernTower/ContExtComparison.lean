/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.SmoothCoindAcyclic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.RestrictScalars
public import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Continuous Cohomology vs. Equivariant Profinite Galois Sheaf Cohomology

Following A. Grothendieck (*Tôhoku*, Prop. 2.2.1; SGA 4, Exposé V), J. Neukirch, A. Schmidt, and
K. Wingberg (*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Ch. I, §4), and C. Soulé
(*Invent. Math.* **55** (1979), §I.3), this module proves unconditionally (ZERO uninstantiated
hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO `import all`):

1. **Locally-Compact Connecting Maps and All-Degree Scalar-Restriction Cup Compatibility**:
   extends `TauCeti`'s connecting homomorphism `lcDelta` and cup-product connecting rule
   `lcDelta_cup_right` (`(-1)^p`) from compact groups to arbitrary locally compact groups `Γ`
   (including `H × G` for arbitrary infinite discrete `H` and profinite `G`), and proves
   all-degree `cup_restrictScalarsInt` for arbitrary bidegrees `(m, n)`.
2. **All-Degree Universal `δ`-Functor Isomorphism `contToEquivGaloisH`**:
   constructs the canonical additive isomorphism
   `H^n_cont(H × G, M) ≃+ Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj M) n`
   for every discrete `(H × G)`-module `M` and every `n ≥ 0` via Grothendieck's effaceable
   `δ`-functor theorem using `SmoothCoind`, proves its naturality in `M`, and establishes exact
   `+1` compatibility with connecting maps `lcDelta` / `Sheaf.H.δ`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite Topology
open TauCeti TauCeti.ContCohomology _root_.ContinuousCohomology FintypeCatDiscrete
open TauCeti.ContinuousCohomology hiding map_zero map_add map_smul
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProfiniteGaloisTopos
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisSheaf
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivGaloisMonoidal
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SmoothCoindAcyclic
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContExtComparison

universe u

/-! ### 1. Locally-Compact Connecting Maps and All-Degree `cup_restrictScalarsInt` -/

section LocallyCompactDelta

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction Γ A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction Γ B]
  [ContinuousSMul Γ B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction Γ C]
  (S : DiscreteShortExact Γ A B C)

/-- Connecting homomorphism `H^n_cont(Γ, C) →+ H^{n+1}_cont(Γ, A)` for any short exact sequence
of discrete `Γ`-modules over a locally compact group `Γ` (`\label{def:sct-cec-lcdelta}`). -/
@[expose] def lcDelta (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ Γ C) →+
      continuousCohomology (n + 1) (ofDiscreteModule ℤ Γ A) :=
  ((((S.continuousCochainsShortExact.X₃.sc n).mapHomologyIso
        (forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ))).inv ≫
      S.continuousCochainsShortExact_shortExact_moduleCat.δ n (n + 1) rfl ≫
        ((S.continuousCochainsShortExact.X₁.sc (n + 1)).mapHomologyIso
          (forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ))).hom).hom).toAddMonoidHom

/-- Over a compact group `Γ`, `lcDelta` agrees with `DiscreteShortExact.delta`
(`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_eq_delta [CompactSpace Γ] (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ Γ C)) :
    lcDelta S n x = (S.delta n).hom x :=
  (ConcreteCategory.congr_hom (S.forget₂_map_delta n) x).symm

/-- Evaluation of `lcDelta` on cocycle representatives (`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_apply (n : ℕ) (z₃ : cocycles (ofDiscreteModule ℤ Γ C) n)
    (x₂ : S.continuousCochainsShortExact.X₂.X n)
    (hx₂ : (S.continuousCochainsShortExact.g.f n).hom x₂ =
      (TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C)).iCycles n z₃)
    (z₁ : cocycles (ofDiscreteModule ℤ Γ A) (n + 1))
    (hx₁ : (S.continuousCochainsShortExact.f.f (n + 1)).hom
        ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ A)).iCycles (n + 1) z₁) =
      (S.continuousCochainsShortExact.X₂.d n (n + 1)).hom x₂) :
    lcDelta S n (π (ofDiscreteModule ℤ Γ C) n z₃) =
      π (ofDiscreteModule ℤ Γ A) (n + 1) z₁ := by
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let hS := S.continuousCochainsShortExact_shortExact_moduleCat
  have hcycles (K : CochainComplex (TopModuleCat.{u} ℤ) ℕ) (i j : ℕ) (z : K.cycles i) hj hz :
      ((F.mapHomologicalComplex _).obj K).cyclesMk (K.iCycles i z) j hj hz =
        ((K.sc i).mapCyclesIso F).inv z :=
    (ModuleCat.mono_iff_injective (((F.mapHomologicalComplex _).obj K).iCycles i)).1
      inferInstance <| (((F.mapHomologicalComplex _).obj K).i_cyclesMk _ j hj hz).trans
        (ConcreteCategory.congr_hom ((K.sc i).mapCyclesIso_inv_comp_iCycles F) z).symm
  have hclass (K : CochainComplex (TopModuleCat.{u} ℤ) ℕ) (i : ℕ) (z : K.cycles i) :
      ((K.sc i).mapHomologyIso F).hom (((K.sc i).map F).homologyπ
        (((K.sc i).mapCyclesIso F).inv z)) = K.homologyπ i z :=
    (ConcreteCategory.congr_hom ((K.sc i).homologyπ_comp_mapHomologyIso_hom F)
      (((K.sc i).mapCyclesIso F).inv z)).trans
      (congrArg (F.map (K.sc i).homologyπ).hom (Iso.inv_hom_id_apply ((K.sc i).mapCyclesIso F) z))
  let S' := S.continuousCochainsShortExact.map (F.mapHomologicalComplex (ComplexShape.up ℕ))
  have hx₃ : (forget₂ (ModuleCat ℤ) Ab).map (S'.X₃.d n (n + 1))
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C)).iCycles n z₃) = 0 :=
    ConcreteCategory.congr_hom (S.continuousCochainsShortExact.X₃.iCycles_d n (n + 1)) z₃
  have hδ := hS.δ_apply n (n + 1) rfl _ hx₃ x₂ hx₂ _ hx₁ (n + 2) (by simp)
  have hc₃ : S'.X₃.cyclesMk ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C)).iCycles n z₃)
      (n + 1) (by simp) hx₃ =
      ((S.continuousCochainsShortExact.X₃.sc n).mapCyclesIso F).inv z₃ := hcycles _ _ _ _ _ _
  have hc₁ : S'.X₁.cyclesMk
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ A)).iCycles (n + 1) z₁) (n + 2)
      (by simp) (hS.d_eq_zero_of_f_eq_d_apply n (n + 1) _ _ hx₁ _) =
      ((S.continuousCochainsShortExact.X₁.sc (n + 1)).mapCyclesIso F).inv z₁ := hcycles _ _ _ _ _ _
  rw [hc₃, hc₁] at hδ
  change ((S.continuousCochainsShortExact.X₁.sc (n + 1)).mapHomologyIso F).hom
    (hS.δ n (n + 1) rfl
      (((S.continuousCochainsShortExact.X₃.sc n).mapHomologyIso F).inv
        (π (ofDiscreteModule ℤ Γ C) n z₃))) = _
  refine (congrArg (fun y ↦ ((S.continuousCochainsShortExact.X₁.sc (n + 1)).mapHomologyIso F).hom
    (hS.δ n (n + 1) rfl y)) ?_).trans ((congrArg _ hδ).trans (hclass _ (n + 1) z₁))
  exact (congrArg _ (hclass _ n z₃).symm).trans
    (Iso.hom_inv_id_apply ((S.continuousCochainsShortExact.X₃.sc n).mapHomologyIso F) _)

/-- Exactness at `H^{n+1}_cont(Γ, A)` for `lcDelta` (`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_exact₁ (n : ℕ) :
    Function.Exact (lcDelta S n)
      (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant) (n + 1)) := by
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let hS := S.continuousCochainsShortExact_shortExact_moduleCat
  let e₃ := (S.continuousCochainsShortExact.X₃.sc n).mapHomologyIso F
  let e₁ := (S.continuousCochainsShortExact.X₁.sc (n + 1)).mapHomologyIso F
  let e₂ := (S.continuousCochainsShortExact.X₂.sc (n + 1)).mapHomologyIso F
  have hf := forget₂_map_coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant)
    (n + 1)
  exact Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := e₃.toLinearEquiv) (e₂ := e₁.toLinearEquiv) (e₃ := e₂.toLinearEquiv)
    (g₁₂ := (e₃.inv ≫ hS.δ n (n + 1) rfl ≫ e₁.hom).hom)
    (g₂₃ := (coeffMap (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant)
      (n + 1)).hom.toLinearMap)
    (congrArg ModuleCat.Hom.hom ((Iso.inv_comp_eq e₃).1 rfl).symm)
    (congrArg ModuleCat.Hom.hom ((Iso.inv_comp_eq e₁).1 hf.symm).symm)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.homology_exact₁ n (n + 1) rfl))

/-- Exactness at `H^n_cont(Γ, C)` for `lcDelta` (`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_exact₃ (n : ℕ) :
    Function.Exact
      (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n)
      (lcDelta S n) := by
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let hS := S.continuousCochainsShortExact_shortExact_moduleCat
  let e₂ := (S.continuousCochainsShortExact.X₂.sc n).mapHomologyIso F
  let e₃ := (S.continuousCochainsShortExact.X₃.sc n).mapHomologyIso F
  let e₁ := (S.continuousCochainsShortExact.X₁.sc (n + 1)).mapHomologyIso F
  have hg := forget₂_map_coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n
  exact Function.Exact.of_ladder_linearEquiv_of_exact
    (e₁ := e₂.toLinearEquiv) (e₂ := e₃.toLinearEquiv) (e₃ := e₁.toLinearEquiv)
    (g₁₂ := (coeffMap (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)
      n).hom.toLinearMap)
    (g₂₃ := (e₃.inv ≫ hS.δ n (n + 1) rfl ≫ e₁.hom).hom)
    (congrArg ModuleCat.Hom.hom ((Iso.inv_comp_eq e₂).1 hg.symm).symm)
    (congrArg ModuleCat.Hom.hom ((Iso.inv_comp_eq e₃).1 rfl).symm)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hS.homology_exact₃ n (n + 1) rfl))

/-- Surjectivity of `lcDelta` when `H^{n+1}_cont(Γ, B) = 0` (`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_surjective (n : ℕ)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ Γ B))] :
    Function.Surjective (lcDelta S n) := fun x ↦
  (lcDelta_exact₁ S n x).1 (Subsingleton.elim _ 0)

/-- Bijectivity of `lcDelta` when `H^n_cont(Γ, B) = H^{n+1}_cont(Γ, B) = 0`
(`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_bijective (n : ℕ)
    [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ Γ B))]
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ Γ B))] :
    Function.Bijective (lcDelta S n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, lcDelta_surjective S n⟩
  obtain ⟨y, rfl⟩ := (lcDelta_exact₃ S n x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

/-- Naturality of `lcDelta` in compatible pairs `(φ, fA, fB, fC)` between locally compact groups
(`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_map {Γ' : Type u} [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    [LocallyCompactSpace Γ']
    {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
      [DistribMulAction Γ' A']
    {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
      [DistribMulAction Γ' B'] [ContinuousSMul Γ' B']
    {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
      [DistribMulAction Γ' C']
    (T : DiscreteShortExact Γ' A' B' C') (φ : Γ' →ₜ* Γ)
    (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')
    (hA : ∀ (h : Γ') (a : A), fA (φ h • a) = h • fA a)
    (hB : ∀ (h : Γ') (b : B), fB (φ h • b) = h • fB b)
    (hC : ∀ (h : Γ') (c : C), fC (φ h • c) = h • fC c)
    (hincl : ∀ a : A, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = T.proj (fB b)) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ Γ C)) :
    _root_.ContinuousCohomology.map φ (ofDiscreteModulePair (φ : Γ' →* Γ) fA.toIntLinearMap hA)
        (n + 1) (lcDelta S n x) =
      lcDelta T n (_root_.ContinuousCohomology.map φ
        (ofDiscreteModulePair (φ : Γ' →* Γ) fC.toIntLinearMap hC) n x) := by
  have hsq : ∀ {M M' N N' : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction Γ M] [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
      [DistribMulAction Γ M'] [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
      [DistribMulAction Γ' N] [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
      [DistribMulAction Γ' N'] (f : M →+ N) (hf : ∀ h m, f (φ h • m) = h • f m)
      (f' : M' →+ N') (hf' : ∀ h m, f' (φ h • m) = h • f' m)
      (i : M →+ M') (hi : ∀ g m, i (g • m) = g • i m)
      (j : N →+ N') (hj : ∀ h n, j (h • n) = h • j n)
      (hcomm : ∀ m, f' (i m) = j (f m)),
      cochainsMap φ (ofDiscreteModulePair (φ : Γ' →* Γ) f.toIntLinearMap hf) ≫
        (continuousCochainsFunctor ℤ Γ').map (ofDiscreteModuleMap j.toIntLinearMap hj) =
      (continuousCochainsFunctor ℤ Γ).map (ofDiscreteModuleMap i.toIntLinearMap hi) ≫
        cochainsMap φ (ofDiscreteModulePair (φ : Γ' →* Γ) f'.toIntLinearMap hf') := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf f' hf' i hi j hj hcomm
    refine (cochainsMap_comp φ (ContinuousMonoidHom.id Γ') _ _).symm.trans ?_
    refine (congrArg (cochainsMap φ) ?_).trans (cochainsMap_comp (ContinuousMonoidHom.id Γ) φ _ _)
    ext m
    exact (congrArg j (ofDiscreteModulePair_hom_apply (φ : Γ' →* Γ) f.toIntLinearMap hf m)).trans <|
      (hcomm m).symm.trans
        (ofDiscreteModulePair_hom_apply (φ : Γ' →* Γ) f'.toIntLinearMap hf' (i m)).symm
  let ψ : S.toShortComplex.map (continuousCochainsFunctor ℤ Γ) ⟶
      T.toShortComplex.map (continuousCochainsFunctor ℤ Γ') :=
    ShortComplex.homMk
      (cochainsMap φ (ofDiscreteModulePair (φ : Γ' →* Γ) fA.toIntLinearMap hA))
      (cochainsMap φ (ofDiscreteModulePair (φ : Γ' →* Γ) fB.toIntLinearMap hB))
      (cochainsMap φ (ofDiscreteModulePair (φ : Γ' →* Γ) fC.toIntLinearMap hC))
      (hsq fA hA fB hB S.incl S.incl_equivariant T.incl T.incl_equivariant hincl)
      (hsq fB hB fC hC S.proj S.proj_equivariant T.proj T.proj_equivariant hproj)
  let Φ := ((forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex
    _).mapShortComplex.map ψ
  have h := HomologicalComplex.HomologySequence.δ_naturality Φ
    S.continuousCochainsShortExact_shortExact_moduleCat
    T.continuousCochainsShortExact_shortExact_moduleCat n (n + 1) rfl
  have h₁ := (Iso.eq_inv_comp _).1 (forget₂_map_map φ
    (ofDiscreteModulePair (φ : Γ' →* Γ) fA.toIntLinearMap hA) (n + 1))
  have h₃ := (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    (forget₂_map_map φ (ofDiscreteModulePair (φ : Γ' →* Γ) fC.toIntLinearMap hC) n).symm)
  have hw := ConcreteCategory.congr_hom
    ((CommSq.mk h₃).horiz_comp ((CommSq.mk h).horiz_comp (CommSq.mk h₁))).w x
  simp only [ConcreteCategory.comp_apply] at hw
  exact hw

/-- Naturality of `lcDelta` for morphisms of short exact sequences over `Γ`
(`\label{lem:sct-cec-lcdelta}`). -/
theorem lcDelta_naturality
    {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
      [DistribMulAction Γ A']
    {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
      [DistribMulAction Γ B'] [ContinuousSMul Γ B']
    {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
      [DistribMulAction Γ C']
    (T : DiscreteShortExact Γ A' B' C') (fA : A →+[Γ] A') (fB : B →+[Γ] B') (fC : C →+[Γ] C')
    (hincl : ∀ a : A, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = T.proj (fB b)) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ Γ C)) :
    coeffMap (ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap
        fun g a ↦ _root_.map_smul fA g a) (n + 1) (lcDelta S n x) =
      lcDelta T n (coeffMap (ofDiscreteModuleMap fC.toAddMonoidHom.toIntLinearMap
        fun g c ↦ _root_.map_smul fC g c) n x) := by
  have hA : ofDiscreteModulePair (ContinuousMonoidHom.id Γ : Γ →* Γ)
      fA.toAddMonoidHom.toIntLinearMap (fun g a ↦ _root_.map_smul fA g a) =
      ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap fun g a ↦ _root_.map_smul fA g a :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  have hC : ofDiscreteModulePair (ContinuousMonoidHom.id Γ : Γ →* Γ)
      fC.toAddMonoidHom.toIntLinearMap (fun g c ↦ _root_.map_smul fC g c) =
      ofDiscreteModuleMap fC.toAddMonoidHom.toIntLinearMap fun g c ↦ _root_.map_smul fC g c :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [coeffMap_def, coeffMap_def, ← hA, ← hC]
  exact lcDelta_map S T (ContinuousMonoidHom.id Γ) fA.toAddMonoidHom fB.toAddMonoidHom
    fC.toAddMonoidHom (fun g a ↦ _root_.map_smul fA g a) (fun g b ↦ _root_.map_smul fB g b)
    (fun g c ↦ _root_.map_smul fC g c) hincl hproj n x

/-- **Connecting map passes through a cup product in the second variable with sign `(-1)^m`**
over any locally compact group `Γ` (`\label{thm:sct-cec-lcdelta-cup}`). -/
theorem lcDelta_cup_right
    {C₁ : Type u} [AddCommGroup C₁] [TopologicalSpace C₁] [DiscreteTopology C₁]
      [DistribMulAction Γ C₁]
    {C₂ : Type u} [AddCommGroup C₂] [TopologicalSpace C₂] [DiscreteTopology C₂]
      [DistribMulAction Γ C₂] [ContinuousSMul Γ C₂]
    {C₃ : Type u} [AddCommGroup C₃] [TopologicalSpace C₃] [DiscreteTopology C₃]
      [DistribMulAction Γ C₃]
    (SC : DiscreteShortExact Γ C₁ C₂ C₃)
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction Γ M]
    (P : TopPairing (ofDiscreteModule ℤ Γ M) (ofDiscreteModule ℤ Γ B) (ofDiscreteModule ℤ Γ C₂))
    (P₁ : TopPairing (ofDiscreteModule ℤ Γ M) (ofDiscreteModule ℤ Γ A) (ofDiscreteModule ℤ Γ C₁))
    (P₂ : TopPairing (ofDiscreteModule ℤ Γ M) (ofDiscreteModule ℤ Γ C) (ofDiscreteModule ℤ Γ C₃))
    (hincl : ∀ (a : M) (b : A), SC.incl (P₁.bil a b) = P.bil a (S.incl b))
    (hproj : ∀ (a : M) (b : B), SC.proj (P.bil a b) = P₂.bil a (S.proj b))
    (m n : ℕ) (x : continuousCohomology m (ofDiscreteModule ℤ Γ M))
    (y : continuousCohomology n (ofDiscreteModule ℤ Γ C)) :
    lcDelta SC (m + n) (P₂.cup m n x y) =
      (-1 : ℤ) ^ m • P₁.cup m (n + 1) x (lcDelta S n y) := by
  obtain ⟨a, rfl⟩ := (TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).homologyπ_surjective m x
  obtain ⟨b, rfl⟩ := (TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C)).homologyπ_surjective n y
  obtain ⟨b₂, b₁, hb₂, hb₁⟩ := S.exists_delta_witness n b
  have hproj_cc : (SC.continuousCochainsShortExact.g.f (m + n)).hom
      (P.cupCochain m n ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a) b₂) =
      (TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C₃)).iCycles (m + n)
        (P₂.cupCocycles m n a b) := by
    have hstep : (SC.continuousCochainsShortExact.g.f (m + n)).hom
        (P.cupCochain m n ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a) b₂) =
        P₂.cupCochain m n ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a)
          ((S.continuousCochainsShortExact.g.f n).hom b₂) := by
      rw [SC.continuousCochainsShortExact_g_f_apply, S.continuousCochainsShortExact_g_f_apply]
      exact P.cupCochain_cochainsMap_left_id P₂
        (ofDiscreteModulePair (ContinuousMonoidHom.id Γ : Γ →* Γ) S.proj.toIntLinearMap
          S.proj_equivariant)
        (ofDiscreteModulePair (ContinuousMonoidHom.id Γ : Γ →* Γ) SC.proj.toIntLinearMap
          SC.proj_equivariant)
        (fun u v ↦ (ofDiscreteModulePair_hom_apply _ _ _ _).trans ((hproj u v).trans
          (congrArg (P₂.bil u) (ofDiscreteModulePair_hom_apply
            (ContinuousMonoidHom.id Γ : Γ →* Γ) S.proj.toIntLinearMap S.proj_equivariant v).symm)))
        m n ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a) b₂
    rw [hb₂] at hstep
    exact hstep.trans (TopPairing.iCycles_cupCocycles P₂ m n a b).symm
  have hincl_cc : (SC.continuousCochainsShortExact.f.f (m + n + 1)).hom
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C₁)).iCycles (m + n + 1)
        ((-1 : ℤ) ^ m • P₁.cupCocycles m (n + 1) a b₁)) =
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C₂)).d (m + n) (m + n + 1)).hom
        (P.cupCochain m n
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a) b₂) := by
    have key : (SC.continuousCochainsShortExact.f.f (m + (n + 1))).hom
        (P₁.cupCochain m (n + 1)
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a)
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ A)).iCycles (n + 1) b₁)) =
        P.cupCochain m (n + 1)
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a)
          ((S.continuousCochainsShortExact.X₂.d n (n + 1)).hom b₂) := by
      have hstep : (SC.continuousCochainsShortExact.f.f (m + (n + 1))).hom
          (P₁.cupCochain m (n + 1)
            ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a)
            ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ A)).iCycles (n + 1) b₁)) =
          P.cupCochain m (n + 1)
            ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a)
            ((S.continuousCochainsShortExact.f.f (n + 1)).hom
              ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ A)).iCycles (n + 1) b₁)) := by
        rw [SC.continuousCochainsShortExact_f_f_apply, S.continuousCochainsShortExact_f_f_apply]
        exact P₁.cupCochain_cochainsMap_left_id P
          (ofDiscreteModulePair (ContinuousMonoidHom.id Γ : Γ →* Γ) S.incl.toIntLinearMap
            S.incl_equivariant)
          (ofDiscreteModulePair (ContinuousMonoidHom.id Γ : Γ →* Γ) SC.incl.toIntLinearMap
            SC.incl_equivariant)
          (fun u v ↦ (ofDiscreteModulePair_hom_apply _ _ _ _).trans ((hincl u v).trans
            (congrArg (P.bil u) (ofDiscreteModulePair_hom_apply
              (ContinuousMonoidHom.id Γ : Γ →* Γ) S.incl.toIntLinearMap
              S.incl_equivariant v).symm)))
          m (n + 1) ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a)
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ A)).iCycles (n + 1) b₁)
      rw [hb₁] at hstep
      exact hstep
    have hz := congrArg (SC.continuousCochainsShortExact.f.f (m + n + 1)).hom
      (TopPairing.iCycles_cupCocycles P₁ m (n + 1) a b₁)
    have hd := P.cupCochain_leibniz m n
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).iCycles m a) b₂
    rw [(TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ M)).d_iCycles_apply (m + 1) a,
      _root_.map_zero, LinearMap.zero_apply, _root_.map_zero, zero_add] at hd
    exact (congrArg (SC.continuousCochainsShortExact.f.f (m + n + 1)).hom
      (map_zsmul ((TopRep.homogeneousCochains (ofDiscreteModule ℤ Γ C₁)).iCycles
        (m + n + 1)).hom ((-1 : ℤ) ^ m) (P₁.cupCocycles m (n + 1) a b₁))).trans
      ((map_zsmul (SC.continuousCochainsShortExact.f.f (m + n + 1)).hom _ _).trans
        ((congrArg (HSMul.hSMul ((-1 : ℤ) ^ m)) (hz.trans key)).trans
          ((int_smul_eq_zsmul _ _ _).symm.trans hd.symm)))
  rw [TopPairing.cup_π, lcDelta_apply S n b b₂ hb₂ b₁ hb₁, TopPairing.cup_π,
    lcDelta_apply SC (m + n) _ _ hproj_cc _ hincl_cc, map_zsmul]
  rfl

end LocallyCompactDelta

section AllDegreeRestrictScalars

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {X Y Z : TopRep.{u} R Γ} (P : TopPairing X Y Z)

private theorem pointwise_restrictScalarsInt : ∀ (n k : ℕ) (hk : k = n)
    (x : (TopRep.restrictScalarsInt.obj X).V)
    (F : (TopRep.resolutionX (TopRep.restrictScalarsInt.obj Y) n).V),
    ((TopRep.resolutionXRestrictScalarsIntIso Z k).hom.hom
        (P.restrictScalarsInt.pointwise n k hk (x, F)) : (TopRep.resolutionX Z k).V) =
      P.pointwise n k hk
        (x, (TopRep.resolutionXRestrictScalarsIntIso Y n).hom.hom F)
  | 0, 0, hk, x, F =>
      (TopRep.resolutionXRestrictScalarsIntIso_zero_hom_apply Z _).trans <|
        (P.restrictScalarsInt.pointwise_zero_apply hk x F).trans <|
          (P.restrictScalarsInt_bil x F).trans <|
            (P.pointwise_zero_apply hk x _).symm.trans <|
              congrArg (fun y ↦ P.pointwise 0 0 hk (x, y))
                (TopRep.resolutionXRestrictScalarsIntIso_zero_hom_apply Y F).symm
  | n + 1, k + 1, hk, x, F => ContinuousMap.ext fun g ↦
      (TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply Z k _ g).trans <|
        (congrArg (TopRep.resolutionXRestrictScalarsIntIso Z k).hom.hom
          (P.restrictScalarsInt.pointwise_succ_apply hk x F g)).trans <|
          (pointwise_restrictScalarsInt n k (Nat.succ.inj hk) x (F g)).trans <|
            (congrArg (fun y ↦ P.pointwise n k (Nat.succ.inj hk) (x, y))
              (TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply Y n F g).symm).trans
              (P.pointwise_succ_apply hk x _ g).symm

private theorem resolutionCup_restrictScalarsInt : ∀ (m n k : ℕ) (hk : k = n + m)
    (a : (TopRep.resolutionX (TopRep.restrictScalarsInt.obj X) (m + 1)).V)
    (b : (TopRep.resolutionX (TopRep.restrictScalarsInt.obj Y) (n + 1)).V),
    ((TopRep.resolutionXRestrictScalarsIntIso Z (k + 1)).hom.hom
        (P.restrictScalarsInt.resolutionCup m n k hk (a, b)) :
        (TopRep.resolutionX Z (k + 1)).V) =
      P.resolutionCup m n k hk
        ((TopRep.resolutionXRestrictScalarsIntIso X (m + 1)).hom.hom a,
          (TopRep.resolutionXRestrictScalarsIntIso Y (n + 1)).hom.hom b)
  | 0, n, k, hk, a, b => ContinuousMap.ext fun g ↦
      (TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply Z k _ g).trans <|
        (congrArg (TopRep.resolutionXRestrictScalarsIntIso Z k).hom.hom
          (P.restrictScalarsInt.resolutionCup_zero_apply hk a b g)).trans <|
          (pointwise_restrictScalarsInt P n k hk (a g) (b g)).trans <|
            (congrArg₂ (fun x y ↦ P.pointwise n k hk (x, y))
              ((TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply X 0 a g).trans
                (TopRep.resolutionXRestrictScalarsIntIso_zero_hom_apply X (a g))).symm
              (TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply Y n b g).symm).trans
              (P.resolutionCup_zero_apply hk _ _ g).symm
  | m + 1, n, k + 1, hk, a, b => ContinuousMap.ext fun g ↦
      (TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply Z (k + 1) _ g).trans <|
        (congrArg (TopRep.resolutionXRestrictScalarsIntIso Z (k + 1)).hom.hom
          (P.restrictScalarsInt.resolutionCup_succ_apply hk a b g)).trans <|
          (resolutionCup_restrictScalarsInt m n k (Nat.succ.inj hk) (a g) b).trans <|
            (congrArg (fun x ↦ P.resolutionCup m n k (Nat.succ.inj hk)
                (x, (TopRep.resolutionXRestrictScalarsIntIso Y (n + 1)).hom.hom b))
              (TopRep.resolutionXRestrictScalarsIntIso_succ_hom_apply X (m + 1) a g).symm).trans
              (P.resolutionCup_succ_apply hk _ _ g).symm

/-- **All-Degree Scalar Independence of Cup Product**: for EVERY bidegree `(m, n)`, the cup
product of `P.restrictScalarsInt` agrees with that of `P` under `restrictScalarsIntEquiv`
(`\label{thm:sct-cec-restrict-cup}`). -/
theorem cup_restrictScalarsInt (m n : ℕ)
    (a : continuousCohomology m (TopRep.restrictScalarsInt.obj X))
    (b : continuousCohomology n (TopRep.restrictScalarsInt.obj Y)) :
    restrictScalarsIntEquiv Z (m + n) (P.restrictScalarsInt.cup m n a b) =
      P.cup m n (restrictScalarsIntEquiv X m a) (restrictScalarsIntEquiv Y n b) := by
  obtain ⟨a, rfl⟩ :=
    (TopRep.homogeneousCochains (TopRep.restrictScalarsInt.obj X)).homologyπ_surjective m a
  obtain ⟨b, rfl⟩ :=
    (TopRep.homogeneousCochains (TopRep.restrictScalarsInt.obj Y)).homologyπ_surjective n b
  rw [TopPairing.cup_π, restrictScalarsIntEquiv_π, restrictScalarsIntEquiv_π,
    restrictScalarsIntEquiv_π, TopPairing.cup_π]
  congr 1
  refine (TopRep.homogeneousCochains Z).iCycles_injective (m + n) (Subtype.ext ?_)
  rw [coe_iCycles_cocyclesRestrictScalarsIntEquiv,
    TopPairing.iCycles_cupCocycles P.restrictScalarsInt m n,
    TopPairing.iCycles_cupCocycles, TopPairing.coe_cupCochain, TopPairing.coe_cupCochain,
    TopPairing.resolutionCupPairing_apply, TopPairing.resolutionCupPairing_apply,
    coe_iCycles_cocyclesRestrictScalarsIntEquiv, coe_iCycles_cocyclesRestrictScalarsIntEquiv]
  exact resolutionCup_restrictScalarsInt P m n (m + n) (add_comm m n) _ _

attribute [local instance] TopRep.distribMulAction

/-- **All-Degree Discrete Scalar-Independence of Cup Product**: for discrete representations
`X, Y, Z : TopRep R Γ` and any biadditive `μ` agreeing with `P.bil`, `ofDiscreteModulePairing μ`
computes `P.cup m n` under `ofDiscreteModuleRestrictScalarsIntEquiv` in EVERY bidegree `(m, n)`
(`\label{thm:sct-cec-restrict-cup}`). -/
theorem cup_ofDiscreteModuleRestrictScalarsInt
    [DiscreteTopology X.V] [DiscreteTopology Y.V] [DiscreteTopology Z.V]
    (μ : X.V →+ Y.V →+ Z.V) (hμ : ∀ x y, μ x y = P.bil x y) (m n : ℕ)
    (a : continuousCohomology m (ofDiscreteModule ℤ Γ X.V))
    (b : continuousCohomology n (ofDiscreteModule ℤ Γ Y.V)) :
    ofDiscreteModuleRestrictScalarsIntEquiv Z (m + n)
        ((ofDiscreteModulePairing μ (P.equivariant_of_eq μ hμ)).cup m n a b) =
      P.cup m n (ofDiscreteModuleRestrictScalarsIntEquiv X m a)
        (ofDiscreteModuleRestrictScalarsIntEquiv Y n b) := by
  have key := (ofDiscreteModulePairing μ (P.equivariant_of_eq μ hμ)).cup_coeffMap
    P.restrictScalarsInt (eqToHom (ofDiscreteModule_eq_restrictScalarsInt_obj X))
    (eqToHom (ofDiscreteModule_eq_restrictScalarsInt_obj Y))
    (eqToHom (ofDiscreteModule_eq_restrictScalarsInt_obj Z))
    (P.eqToHom_ofDiscreteModulePairing_bil μ hμ) m n a b
  rw [coeffMap_eqToHom, coeffMap_eqToHom, coeffMap_eqToHom] at key
  rw [ofDiscreteModuleRestrictScalarsIntEquiv_apply X m a,
    ofDiscreteModuleRestrictScalarsIntEquiv_apply Y n b,
    ofDiscreteModuleRestrictScalarsIntEquiv_apply Z (m + n), key,
    cup_restrictScalarsInt P m n]

end AllDegreeRestrictScalars

/-! ### 2. All-Degree Universal `δ`-Functor Isomorphism -/

section UniversalDeltaComparison

variable (H G : Type u) [Group H] [TopologicalSpace H] [DiscreteTopology H]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

omit [Group H] [T2Space G] [TotallyDisconnectedSpace G] in
/-- Locally compact product topology on `H × G` for discrete `H` and compact `G`
(`\label{lem:sct-cec-lc}`). -/
lemma locallyCompactSpace_discrete_prod : LocallyCompactSpace (H × G) := by
  have : LocallyCompactSpace H :=
    ⟨fun x U hU ↦ ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU), isCompact_singleton⟩⟩
  have : LocallyCompactSpace G := WeaklyLocallyCompactSpace.locallyCompactSpace
  exact Prod.locallyCompactSpace H G

private def unitSiteObj : EquivGaloisSite H G :=
  ⟨⟨Action.FintypeCat.ofMulAction G (FintypeCat.of PUnit.{u + 1}),
    Action.trivialOnSet_le_isContinuous ⊤ _ fun _ _ ↦ by ext ⟨⟩; rfl⟩⟩

/-- Canonical sheaf morphism `ℤ_sh ⟶ F_ab M` determined by an `(H × G)`-invariant element
`m ∈ M^{H × G}` (`\label{def:sct-cec-zero}`). -/
@[expose] def invToAbSheafHom {M : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    (m : M) (hm : ∀ p : H × G, p • m = m) :
    (constantSheaf (equivGaloisTopology H G) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M) :=
  ((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv _ _).symm
    { app := fun T ↦ AddCommGrpCat.ofHom
        { toFun := fun k ↦ ⟨fun _ ↦ k.down • m, fun g _ ↦ by
            change k.down • m = ((1 : H), g) • (k.down • m)
            rw [smul_comm, hm ((1 : H), g)]⟩
          map_zero' := Subtype.ext (funext fun _ ↦ zero_zsmul m)
          map_add' := fun k₁ k₂ ↦ Subtype.ext (funext fun _ ↦ add_zsmul m k₁.down k₂.down) }
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦
        Subtype.ext (funext fun _ ↦ by
          change k.down • m = (f.unop.groupElem⁻¹, (1 : G)) • (k.down • m)
          rw [smul_comm, hm (f.unop.groupElem⁻¹, (1 : G))])) }

omit [DiscreteTopology H] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem invToAbSheafHom_homEquiv_apply {M : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    (m : M) (hm : ∀ p : H × G, p • m = m) (T : (EquivGaloisSite H G)ᵒᵖ)
    (k : ULift.{u} ℤ) (t : T.unop.toAction.obj.V) :
    (((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv _ _
      (invToAbSheafHom H G m hm)).app T k).1 t = k.down • m := by
  rw [invToAbSheafHom, Equiv.apply_symm_apply]
  rfl

private def abSheafHomToInv {M : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    (α : (constantSheaf (equivGaloisTopology H G) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      (discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) :
    (ofDiscreteModule ℤ (H × G) M).ρ.invariants :=
  let τ := (sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv _ _ α
  let s : EquivGaloisAbSections H G (mkDiscreteAbRep H G M) (unitSiteObj H G) :=
    τ.app (op (unitSiteObj H G)) (ULift.up (1 : ℤ))
  ⟨s.1 PUnit.unit, fun p ↦ by
    have hG : ((1 : H), p.2) • s.1 PUnit.unit = s.1 PUnit.unit := (s.2 p.2 PUnit.unit).symm
    let fH : unitSiteObj H G ⟶ unitSiteObj H G := ⟨p.1⁻¹, 𝟙 _⟩
    have hnat := ConcreteCategory.congr_hom (τ.naturality fH.op) (ULift.up (1 : ℤ))
    have hH : (p.1, (1 : G)) • s.1 PUnit.unit = s.1 PUnit.unit := by
      have h1 := congrArg (fun u : EquivGaloisAbSections H G (mkDiscreteAbRep H G M)
          (unitSiteObj H G) ↦ u.1 PUnit.unit) hnat
      change s.1 PUnit.unit = ((p.1⁻¹)⁻¹, (1 : G)) • s.1 PUnit.unit at h1
      rw [inv_inv] at h1
      exact h1.symm
    change p • s.1 PUnit.unit = s.1 PUnit.unit
    have hp : p = (p.1, (1 : G)) * ((1 : H), p.2) := Prod.ext (mul_one _).symm (one_mul _).symm
    rw [hp, mul_smul, hG, hH]⟩

/-- Helper packaging an equivariant map `M →+[H × G] N` into a morphism of
`DiscreteRep ℤ (H × G)`. -/
@[expose] def mkAbRepHom {M N : Type u}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
      [DistribMulAction (H × G) N] [ContinuousSMul (H × G) N]
    (f : M →+[H × G] N) : mkDiscreteAbRep H G M ⟶ mkDiscreteAbRep H G N :=
  @Representation.IntertwiningMap.mk ℤ (H × G) M N _ _ _ _
    (AddCommGroup.toIntModule M) (AddCommGroup.toIntModule N) _ _
    f.toAddMonoidHom.toIntLinearMap fun p ↦ LinearMap.ext fun m ↦ _root_.map_smul f p m

private def invVal {Γ M : Type u} [Group Γ] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction Γ M]
    (m : (ofDiscreteModule ℤ Γ M).ρ.invariants) : M := m.1

private lemma invVal_smul {Γ M : Type u} [Group Γ] [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction Γ M]
    (m : (ofDiscreteModule ℤ Γ M).ρ.invariants) (p : Γ) :
    p • invVal m = invVal m :=
  (ofDiscreteModule_ρ_apply_apply (R := ℤ) (G := Γ) p (invVal m)).symm.trans (m.2 p)

/-- Degree-`0` isomorphism `H^0_cont(H × G, M) ≃+ Sheaf.H (F_ab M) 0`
(`\label{def:sct-cec-zero}`). -/
def contToEquivGaloisHZero (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M] :
    continuousCohomology 0 (ofDiscreteModule ℤ (H × G) M) ≃+
      Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) 0 :=
  let e0 : continuousCohomology 0 (ofDiscreteModule ℤ (H × G) M) ≃+
      (ofDiscreteModule ℤ (H × G) M).ρ.invariants :=
    (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H × G) M)).toContinuousLinearEquiv.toAddEquiv
  let eInv : (ofDiscreteModule ℤ (H × G) M).ρ.invariants ≃+
      ((constantSheaf (equivGaloisTopology H G) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
        (discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) :=
    { toFun := fun m ↦ invToAbSheafHom H G (invVal m) (invVal_smul m)
      invFun := abSheafHomToInv H G
      left_inv := fun m ↦ Subtype.ext (by
        change (((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
          _ _ (invToAbSheafHom H G (invVal m) (invVal_smul m))).app (op (unitSiteObj H G))
            (ULift.up (1 : ℤ))).1 PUnit.unit = invVal m
        rw [invToAbSheafHom, Equiv.apply_symm_apply]
        exact one_zsmul (invVal m))
      right_inv := fun α ↦ by
        apply ((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
          _ _).injective
        dsimp only [invToAbSheafHom]
        rw [Equiv.apply_symm_apply]
        let τ := (sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
          _ _ α
        ext T k
        refine Subtype.ext (funext fun t ↦ ?_)
        let fT : T.unop ⟶ unitSiteObj H G :=
          ⟨1, ObjectProperty.homMk ⟨FintypeCat.homMk (fun _ ↦ PUnit.unit), fun _ ↦ rfl⟩⟩
        have hnat := ConcreteCategory.congr_hom (τ.naturality fT.op) k
        have ht := congrArg (fun u : EquivGaloisAbSections H G (mkDiscreteAbRep H G M) T.unop ↦
          u.1 t) hnat
        change (τ.app T k).1 t = ((1 : H)⁻¹, (1 : G)) • (τ.app (op (unitSiteObj H G)) k).1
          PUnit.unit at ht
        rw [inv_one, show ((1 : H), (1 : G)) = (1 : H × G) from rfl, one_smul] at ht
        have hk : k = k.down • ULift.up (1 : ℤ) := ULift.ext (mul_one k.down).symm
        change k.down • (τ.app (op (unitSiteObj H G)) (ULift.up (1 : ℤ))).1 PUnit.unit =
          (τ.app T k).1 t
        rw [ht]
        conv_rhs => rw [hk, map_zsmul]
        rfl
      map_add' := fun m₁ m₂ ↦ by
        apply ((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
          _ _).injective
        have hadd : ∀ α β : (constantSheaf (equivGaloisTopology H G) AddCommGrpCat.{u}).obj
            (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
            (discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M),
            (sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv _ _
              (α + β) =
            (sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv _ _ α +
            (sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv _ _ β :=
          fun α β ↦ by
            simp only [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_add,
              Preadditive.comp_add]
        rw [hadd]
        dsimp only [invToAbSheafHom]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        ext T k
        exact Subtype.ext (funext fun _ ↦ smul_add k.down (invVal m₁) (invVal m₂)) }
  e0.trans (eInv.trans Ext.addEquiv₀.symm)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem contToEquivGaloisHZero_degreeZeroClass {M : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    (m : M) (hm : ∀ p : H × G, p • m = m) :
    contToEquivGaloisHZero H G M (degreeZeroClass (ofDiscreteModule ℤ (H × G) M) m hm) =
      Ext.mk₀ (invToAbSheafHom H G m hm) := by
  let m0 := (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H × G) M)).hom
    (degreeZeroClass (ofDiscreteModule ℤ (H × G) M) m hm)
  change Ext.addEquiv₀.symm (invToAbSheafHom H G (invVal m0) (invVal_smul m0)) =
    Ext.mk₀ (invToAbSheafHom H G m hm)
  rw [Ext.addEquiv₀_symm_apply]
  congr 1
  apply ((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
    _ _).injective
  dsimp only [invToAbSheafHom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext T k
  refine Subtype.ext (funext fun _ ↦ ?_)
  have hval : invVal m0 = m :=
    coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ (H × G) M) m hm
  exact congrArg (k.down • ·) hval

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem contToEquivGaloisHZero_naturality {M N : Type u}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
      [DistribMulAction (H × G) N] [ContinuousSMul (H × G) N]
    (f : M →+[H × G] N) (x : continuousCohomology 0 (ofDiscreteModule ℤ (H × G) M)) :
    contToEquivGaloisHZero H G N
        (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
          fun p m ↦ _root_.map_smul f p m) 0 x) =
      Sheaf.H.map ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G f))
        0 (contToEquivGaloisHZero H G M x) := by
  let m0 := (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H × G) M)).hom x
  let n0 := (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H × G) N)).hom
    (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
      fun p m ↦ _root_.map_smul f p m) 0 x)
  have hnat0 := ConcreteCategory.congr_hom
    (coeffMap_comp_zeroIso_hom (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
      fun p m ↦ _root_.map_smul f p m)) x
  simp only [ConcreteCategory.comp_apply] at hnat0
  change Ext.addEquiv₀.symm (invToAbSheafHom H G (invVal n0) (invVal_smul n0)) =
    Sheaf.H.map ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G f)) 0
      (Ext.addEquiv₀.symm (invToAbSheafHom H G (invVal m0) (invVal_smul m0)))
  apply Ext.addEquiv₀.injective
  rw [AddEquiv.apply_symm_apply, Sheaf.H.addEquiv₀_map, AddEquiv.apply_symm_apply]
  apply ((sheafificationAdjunction (equivGaloisTopology H G) AddCommGrpCat.{u}).homEquiv
    _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  dsimp only [invToAbSheafHom]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext T k
  refine Subtype.ext (funext fun _ ↦ ?_)
  have hfm : invVal n0 = f (invVal m0) := congrArg Subtype.val hnat0
  change k.down • invVal n0 = f (k.down • invVal m0)
  rw [hfm, map_zsmul]

private def canonInjHom (M : Type u) [AddCommGroup M] :
    M →+ (Injective.under (AddCommGrpCat.of M) : AddCommGrpCat.{u}) :=
  (Injective.ι (AddCommGrpCat.of M)).hom

private lemma canonInjHom_injective (M : Type u) [AddCommGroup M] :
    Function.Injective (canonInjHom M) :=
  (AddCommGrpCat.mono_iff_injective (Injective.ι (AddCommGrpCat.of M))).1 inferInstance

private def canonCoindSeq (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M] :=
  smoothCoindShortExact (H := H) (G := G) (canonInjHom M) (canonInjHom_injective M)

private def quotMapOfShortExact {A B C A' B' C' : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction (H × G) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction (H × G) B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction (H × G) C]
    [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A'] [DistribMulAction (H × G) A']
    [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B'] [DistribMulAction (H × G) B']
    [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C'] [DistribMulAction (H × G) C']
    (S : DiscreteShortExact (H × G) A B C) (T : DiscreteShortExact (H × G) A' B' C')
    (fA : A →+[H × G] A') (fB : B →+[H × G] B')
    (hincl : ∀ a, fB (S.incl a) = T.incl (fA a)) :
    C →+[H × G] C' :=
  let s := Function.surjInv S.proj_surjective
  have hwd : ∀ b₁ b₂, S.proj b₁ = S.proj b₂ → T.proj (fB b₁) = T.proj (fB b₂) := fun b₁ b₂ h ↦ by
    have h0 : S.proj (b₁ - b₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨a, ha⟩ := (S.exact (b₁ - b₂)).1 h0
    have h1 : T.proj (fB (b₁ - b₂)) = 0 := by
      rw [← ha, hincl a]; exact (T.exact _).2 ⟨fA a, rfl⟩
    rw [map_sub, map_sub, sub_eq_zero] at h1
    exact h1
  { toFun := fun c ↦ T.proj (fB (s c))
    map_zero' := by
      have h0 : S.proj (s 0) = S.proj 0 :=
        (Function.surjInv_eq S.proj_surjective 0).trans (map_zero S.proj).symm
      exact (hwd _ 0 h0).trans (by rw [map_zero, map_zero])
    map_add' := fun c₁ c₂ ↦ by
      have h0 : S.proj (s (c₁ + c₂)) = S.proj (s c₁ + s c₂) := by
        rw [Function.surjInv_eq S.proj_surjective, map_add,
          Function.surjInv_eq S.proj_surjective, Function.surjInv_eq S.proj_surjective]
      exact (hwd _ _ h0).trans (by rw [map_add, map_add])
    map_smul' := fun p c ↦ by
      have h0 : S.proj (s (p • c)) = S.proj (p • s c) := by
        rw [Function.surjInv_eq S.proj_surjective, S.proj_equivariant,
          Function.surjInv_eq S.proj_surjective]
      exact (hwd _ _ h0).trans (by rw [_root_.map_smul, T.proj_equivariant]; rfl) }

omit [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
private lemma quotMapOfShortExact_proj {A B C A' B' C' : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction (H × G) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction (H × G) B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction (H × G) C]
    [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A'] [DistribMulAction (H × G) A']
    [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B'] [DistribMulAction (H × G) B']
    [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C'] [DistribMulAction (H × G) C']
    (S : DiscreteShortExact (H × G) A B C) (T : DiscreteShortExact (H × G) A' B' C')
    (fA : A →+[H × G] A') (fB : B →+[H × G] B')
    (hincl : ∀ a, fB (S.incl a) = T.incl (fA a)) (b : B) :
    quotMapOfShortExact H G S T fA fB hincl (S.proj b) = T.proj (fB b) := by
  let s := Function.surjInv S.proj_surjective
  have h0 : S.proj (s (S.proj b) - b) = 0 := by
    rw [map_sub, Function.surjInv_eq S.proj_surjective, sub_self]
  obtain ⟨a, ha⟩ := (S.exact _).1 h0
  have h1 : T.proj (fB (s (S.proj b) - b)) = 0 := by
    rw [← ha, hincl a]; exact (T.exact _).2 ⟨fA a, rfl⟩
  rw [map_sub, map_sub, sub_eq_zero] at h1
  exact h1

private structure CompStep (n : ℕ) where
  equiv : ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M],
    continuousCohomology n (ofDiscreteModule ℤ (H × G) M) ≃+
      Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) n
  naturality : ∀ {M N : Type u}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
      [DistribMulAction (H × G) N] [ContinuousSMul (H × G) N]
    (f : M →+[H × G] N) (x : continuousCohomology n (ofDiscreteModule ℤ (H × G) M)),
    equiv N (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
        fun p m ↦ _root_.map_smul f p m) n x) =
      Sheaf.H.map ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G f)) n (equiv M x)

private def nextCompEquiv {n : ℕ} (step : CompStep H G n)
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M] :
    have : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
    { e : continuousCohomology (n + 1) (ofDiscreteModule ℤ (H × G) M) ≃+
        Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) (n + 1) //
      ∀ y, e (lcDelta (canonCoindSeq H G M) n y) =
        Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H G (canonCoindSeq H G M))
          n (n + 1) rfl (step.equiv _ y) } := by
  have : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
  let S := canonCoindSeq H G M
  let E := Injective.under (AddCommGrpCat.of M)
  let Q := SmoothCoindQuot (H := H) (G := G) (canonInjHom M)
  let hSC := shortExact_discreteToEquivGaloisAbSheaf H G S
  have : Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (H × G) (SmoothCoind H G E))) :=
    subsingleton_continuousCohomology_smoothCoind H G E n
  have : Injective ((discreteToEquivGaloisAbSheaf H G).obj (smoothCoindAbRep H G E)) :=
    injective_smoothCoindAbSheaf H G E
  have hAcyS : Subsingleton (Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj
      (smoothCoindAbRep H G E)) (n + 1)) :=
    Ext.subsingleton_of_injective _ _ n
  have hSurjC : Function.Surjective (lcDelta S n) := lcDelta_surjective S n
  have hSurjS : Function.Surjective (Sheaf.H.δ hSC n (n + 1) rfl) :=
    Sheaf.H.δ_surjective hSC n (n + 1) rfl hAcyS
  let projEquiv : SmoothCoind H G E →+[H × G] Q :=
    { toFun := S.proj
      map_zero' := map_zero S.proj
      map_add' := map_add S.proj
      map_smul' := S.proj_equivariant }
  have hwd : ∀ y₁ y₂, lcDelta S n y₁ = lcDelta S n y₂ →
      Sheaf.H.δ hSC n (n + 1) rfl (step.equiv Q y₁) =
        Sheaf.H.δ hSC n (n + 1) rfl (step.equiv Q y₂) := fun y₁ y₂ h ↦ by
    have h0 : lcDelta S n (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨b, hb⟩ := (lcDelta_exact₃ S n (y₁ - y₂)).1 h0
    have h1 : step.equiv Q (y₁ - y₂) =
        Sheaf.H.map ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G projEquiv)) n
          (step.equiv (SmoothCoind H G E) b) :=
      (congrArg (step.equiv Q) hb.symm).trans (step.naturality projEquiv b)
    have h2 := (Sheaf.H.exact_map_δ hSC n (n + 1) rfl (step.equiv Q (y₁ - y₂))).2
      ⟨step.equiv (SmoothCoind H G E) b, h1.symm⟩
    exact sub_eq_zero.mp <| (map_sub (Sheaf.H.δ hSC n (n + 1) rfl) _ _).symm.trans <|
      (congrArg (Sheaf.H.δ hSC n (n + 1) rfl) (map_sub (step.equiv Q) y₁ y₂).symm).trans h2
  let toFun : continuousCohomology (n + 1) (ofDiscreteModule ℤ (H × G) M) →+
      Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) (n + 1) :=
    { toFun := fun x ↦ Sheaf.H.δ hSC n (n + 1) rfl (step.equiv Q (hSurjC x).choose)
      map_zero' := by
        have h0 := hwd (hSurjC 0).choose 0 ((hSurjC 0).choose_spec.trans (map_zero _).symm)
        exact h0.trans ((congrArg (Sheaf.H.δ hSC n (n + 1) rfl) (map_zero (step.equiv Q))).trans
          (map_zero (Sheaf.H.δ hSC n (n + 1) rfl)))
      map_add' := fun x₁ x₂ ↦ by
        have h0 := hwd (hSurjC (x₁ + x₂)).choose ((hSurjC x₁).choose + (hSurjC x₂).choose)
          ((hSurjC (x₁ + x₂)).choose_spec.trans (by
            rw [map_add, (hSurjC x₁).choose_spec, (hSurjC x₂).choose_spec]))
        exact h0.trans
          ((congrArg (Sheaf.H.δ hSC n (n + 1) rfl) (map_add (step.equiv Q) _ _)).trans
            (map_add (Sheaf.H.δ hSC n (n + 1) rfl) _ _)) }
  have hchar : ∀ y, toFun (lcDelta S n y) = Sheaf.H.δ hSC n (n + 1) rfl (step.equiv Q y) :=
    fun y ↦ hwd _ y (hSurjC (lcDelta S n y)).choose_spec
  have hBij : Function.Bijective toFun := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := hSurjC x
      rw [hchar] at hx
      obtain ⟨b', hb'⟩ := (Sheaf.H.exact_map_δ hSC n (n + 1) rfl _).1 hx
      obtain ⟨b, rfl⟩ := (step.equiv (SmoothCoind H G E)).surjective b'
      have h1 := step.naturality projEquiv b
      have hy : coeffMap (ofDiscreteModuleMap projEquiv.toAddMonoidHom.toIntLinearMap
          fun p m ↦ _root_.map_smul projEquiv p m) n b = y :=
        (step.equiv Q).injective (h1.trans hb')
      exact (lcDelta_exact₃ S n y).2 ⟨b, hy⟩
    · obtain ⟨w, rfl⟩ := hSurjS z
      obtain ⟨y, rfl⟩ := (step.equiv Q).surjective w
      exact ⟨lcDelta S n y, hchar y⟩
  exact ⟨AddEquiv.ofBijective toFun hBij, hchar⟩

private lemma nextCompDelta {n : ℕ} (step : CompStep H G n) {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction (H × G) A] [ContinuousSMul (H × G) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction (H × G) B] [ContinuousSMul (H × G) B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
      [DistribMulAction (H × G) C] [ContinuousSMul (H × G) C]
    (S : DiscreteShortExact (H × G) A B C)
    (c : continuousCohomology n (ofDiscreteModule ℤ (H × G) C)) :
    have : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
    (nextCompEquiv H G step A).1 (lcDelta S n c) =
      Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H G S) n (n + 1) rfl
        (step.equiv C c) := by
  have : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
  have : Mono (AddCommGrpCat.ofHom S.incl) :=
    (AddCommGrpCat.mono_iff_injective _).2 S.incl_injective
  let EA := Injective.under (AddCommGrpCat.of A)
  let β : B →+ EA :=
    (Injective.factorThru (Injective.ι (AddCommGrpCat.of A)) (AddCommGrpCat.ofHom S.incl)).hom
  have hβ : ∀ a, β (S.incl a) = canonInjHom A a := fun a ↦
    ConcreteCategory.congr_hom
      (Injective.comp_factorThru (Injective.ι (AddCommGrpCat.of A)) (AddCommGrpCat.ofHom S.incl))
      a
  let fA : A →+[H × G] A := DistribMulActionHom.id (H × G)
  let fB : B →+[H × G] SmoothCoind H G EA := toSmoothCoind (H := H) (G := G) β
  have hincl : ∀ a, fB (S.incl a) = (canonCoindSeq H G A).incl (fA a) := fun a ↦
    SmoothCoind.ext_eval fun g' h' ↦ by
      change β ((h', g') • S.incl a) = canonInjHom A ((h', g') • a)
      rw [← S.incl_equivariant, hβ]
  let fC := quotMapOfShortExact H G S (canonCoindSeq H G A) fA fB hincl
  have hproj : ∀ b, fC (S.proj b) = (canonCoindSeq H G A).proj (fB b) :=
    quotMapOfShortExact_proj H G S (canonCoindSeq H G A) fA fB hincl
  have hnatC := lcDelta_naturality S (canonCoindSeq H G A) fA fB fC hincl hproj n c
  have hidC : coeffMap (ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap
      fun g a ↦ _root_.map_smul fA g a) (n + 1) (lcDelta S n c) = lcDelta S n c := by
    have hidM : ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap
        (fun g a ↦ _root_.map_smul fA g a) = 𝟙 (ofDiscreteModule ℤ (H × G) A) :=
      TopRep.hom_ext (DFunLike.ext _ _ fun _ ↦ rfl)
    rw [hidM, coeffMap_id]; rfl
  rw [hidC] at hnatC
  let morSC : discreteShortExactToAbSheafShortComplex H G S ⟶
      discreteShortExactToAbSheafShortComplex H G (canonCoindSeq H G A) :=
    ShortComplex.homMk
      ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G fA))
      ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G fB))
      ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G fC))
      (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
        Subtype.ext (funext fun t ↦ (hincl (s.1 t)).symm)))))
      (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
        Subtype.ext (funext fun t ↦ (hproj (s.1 t)).symm)))))
  have hδS := Sheaf.H.δ_naturality n (n + 1) rfl
    (shortExact_discreteToEquivGaloisAbSheaf H G S)
    (shortExact_discreteToEquivGaloisAbSheaf H G (canonCoindSeq H G A)) morSC (step.equiv C c)
  have hidS : Sheaf.H.map morSC.τ₁ (n + 1)
      (Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H G S) n (n + 1) rfl
        (step.equiv C c)) =
      Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H G S) n (n + 1) rfl
        (step.equiv C c) := by
    have hid1 : (discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G fA) =
        𝟙 ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G A)) :=
      Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦
        Subtype.ext (funext fun _ ↦ rfl))))
    exact (congrArg (fun α ↦ Sheaf.H.map α (n + 1) _) hid1).trans (Sheaf.H.map_id_apply _)
  exact (congrArg (nextCompEquiv H G step A).1 hnatC).trans <|
    ((nextCompEquiv H G step A).2 _).trans <|
      (congrArg (Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H G (canonCoindSeq H G A))
        n (n + 1) rfl) (step.naturality fC c)).trans (hδS.trans hidS)

private lemma nextCompNaturality {n : ℕ} (step : CompStep H G n) {M N : Type u}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
      [DistribMulAction (H × G) N] [ContinuousSMul (H × G) N]
    (f : M →+[H × G] N) (x : continuousCohomology (n + 1) (ofDiscreteModule ℤ (H × G) M)) :
    (nextCompEquiv H G step N).1 (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
        fun p m ↦ _root_.map_smul f p m) (n + 1) x) =
      Sheaf.H.map ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G f)) (n + 1)
        ((nextCompEquiv H G step M).1 x) := by
  have : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
  let SM := canonCoindSeq H G M
  let SN := canonCoindSeq H G N
  let EM := Injective.under (AddCommGrpCat.of M)
  let EN := Injective.under (AddCommGrpCat.of N)
  have : Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (H × G) (SmoothCoind H G EM))) :=
    subsingleton_continuousCohomology_smoothCoind H G EM n
  obtain ⟨y, rfl⟩ := lcDelta_surjective SM n x
  let gE : Injective.under (AddCommGrpCat.of M) ⟶ Injective.under (AddCommGrpCat.of N) :=
    Injective.factorThru (AddCommGrpCat.ofHom f.toAddMonoidHom ≫
        Injective.ι (AddCommGrpCat.of N))
      (Injective.ι (AddCommGrpCat.of M))
  have hgE : ∀ m, gE.hom (canonInjHom M m) = canonInjHom N (f m) := fun m ↦
    ConcreteCategory.congr_hom
      (Injective.comp_factorThru
        (AddCommGrpCat.ofHom f.toAddMonoidHom ≫ Injective.ι (AddCommGrpCat.of N))
        (Injective.ι (AddCommGrpCat.of M))) m
  let fB : SmoothCoind H G EM →+[H × G] SmoothCoind H G EN :=
    { toFun := fun φ ↦ ⟨⟨fun g' ↦ ⟨fun h' ↦ gE.hom (φ.eval g' h')⟩,
        (continuous_of_discreteTopology (f := fun α : DiscreteFun H EM ↦
          (⟨fun h' ↦ gE.hom (α.toFun h')⟩ : DiscreteFun H EN))).comp
          φ.toContinuousMap.continuous⟩⟩
      map_zero' := SmoothCoind.ext_eval fun _ _ ↦ map_zero gE.hom
      map_add' := fun _ _ ↦ SmoothCoind.ext_eval fun _ _ ↦ map_add gE.hom _ _
      map_smul' := fun _ _ ↦ SmoothCoind.ext_eval fun _ _ ↦ rfl }
  have hincl : ∀ m, fB (SM.incl m) = SN.incl (f m) := fun m ↦
    SmoothCoind.ext_eval fun g' h' ↦ by
      change gE.hom (canonInjHom M ((h', g') • m)) = canonInjHom N ((h', g') • f m)
      rw [hgE, _root_.map_smul]
  let fC := quotMapOfShortExact H G SM SN f fB hincl
  have hproj : ∀ b, fC (SM.proj b) = SN.proj (fB b) :=
    quotMapOfShortExact_proj H G SM SN f fB hincl
  have hnatC := lcDelta_naturality SM SN f fB fC hincl hproj n y
  let morSC : discreteShortExactToAbSheafShortComplex H G SM ⟶
      discreteShortExactToAbSheafShortComplex H G SN :=
    ShortComplex.homMk
      ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G f))
      ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G fB))
      ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G fC))
      (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
        Subtype.ext (funext fun t ↦ (hincl (s.1 t)).symm)))))
      (Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦
        Subtype.ext (funext fun t ↦ (hproj (s.1 t)).symm)))))
  exact (congrArg (nextCompEquiv H G step N).1 hnatC).trans <|
    ((nextCompEquiv H G step N).2 _).trans <|
      (congrArg (Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H G SN) n (n + 1) rfl)
        (step.naturality fC y)).trans <|
        (Sheaf.H.δ_naturality n (n + 1) rfl
          (shortExact_discreteToEquivGaloisAbSheaf H G SM)
          (shortExact_discreteToEquivGaloisAbSheaf H G SN) morSC (step.equiv _ y)).trans <|
          congrArg (Sheaf.H.map ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G f))
            (n + 1)) ((nextCompEquiv H G step M).2 y).symm

private def compStepRec : (n : ℕ) → CompStep H G n
  | 0 => ⟨contToEquivGaloisHZero H G, fun f x ↦ contToEquivGaloisHZero_naturality H G f x⟩
  | n + 1 =>
    ⟨fun M _ _ _ _ _ ↦ (nextCompEquiv H G (compStepRec n) M).1,
     fun f x ↦ nextCompNaturality H G (compStepRec n) f x⟩

/-- **Universal All-Degree Continuous-to-Equivariant-Galois Cohomology Isomorphism**:
`H^n_cont(H × G, M) ≃+ Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) n`
for every discrete `(H × G)`-module `M` and every `n ≥ 0` (`\label{thm:sct-cec-iso}`). -/
def contToEquivGaloisH (n : ℕ) (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M] :
    continuousCohomology n (ofDiscreteModule ℤ (H × G) M) ≃+
      Sheaf.H ((discreteToEquivGaloisAbSheaf H G).obj (mkDiscreteAbRep H G M)) n :=
  (compStepRec H G n).equiv M

theorem contToEquivGaloisH_zero (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M] :
    contToEquivGaloisH H G 0 M = contToEquivGaloisHZero H G M := by
  rfl

/-- Naturality of `contToEquivGaloisH` in equivariant maps `f : M →+[H × G] N`
(`\label{thm:sct-cec-iso}`). -/
theorem contToEquivGaloisH_naturality (n : ℕ) {M N : Type u}
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H × G) M] [ContinuousSMul (H × G) M]
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
      [DistribMulAction (H × G) N] [ContinuousSMul (H × G) N]
    (f : M →+[H × G] N) (x : continuousCohomology n (ofDiscreteModule ℤ (H × G) M)) :
    contToEquivGaloisH H G n N
        (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
          fun p m ↦ _root_.map_smul f p m) n x) =
      Sheaf.H.map ((discreteToEquivGaloisAbSheaf H G).map (mkAbRepHom H G f)) n
        (contToEquivGaloisH H G n M x) :=
  (compStepRec H G n).naturality f x

/-- Exact `+1` compatibility of `contToEquivGaloisH` with connecting homomorphisms `lcDelta` and
`Sheaf.H.δ` for EVERY short exact sequence `S` of discrete `(H × G)`-modules
(`\label{thm:sct-cec-delta}`). -/
theorem contToEquivGaloisH_lcDelta (n : ℕ) {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction (H × G) A] [ContinuousSMul (H × G) A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction (H × G) B] [ContinuousSMul (H × G) B]
    [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
      [DistribMulAction (H × G) C] [ContinuousSMul (H × G) C]
    (S : DiscreteShortExact (H × G) A B C)
    (c : continuousCohomology n (ofDiscreteModule ℤ (H × G) C)) :
    have : LocallyCompactSpace (H × G) := locallyCompactSpace_discrete_prod H G
    contToEquivGaloisH H G (n + 1) A (lcDelta S n c) =
      Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H G S) n (n + 1) rfl
        (contToEquivGaloisH H G n C c) :=
  nextCompDelta H G (compStepRec H G n) S c

end UniversalDeltaComparison

/-! ### 3. General Pullback Naturality Along Exact Sheaf Functors -/

section PullbackNaturality

/-- Wrapper equipping an additive group `M` with the restricted `Γ₂`-action along a group
homomorphism `ψ : Γ₂ →* Γ₁` without introducing typeclass diamonds (`\label{def:sct-cec-pull}`). -/
@[ext]
structure PullbackAct {Γ₁ Γ₂ : Type u} [Group Γ₁] [Group Γ₂] (ψ : Γ₂ →* Γ₁) (M : Type u) where
  /-- Underlying element of `M`. -/
  val : M

namespace PullbackAct

variable {Γ₁ Γ₂ : Type u} [Group Γ₁] [Group Γ₂] (ψ : Γ₂ →* Γ₁) (M : Type u)

instance [AddCommGroup M] : AddCommGroup (PullbackAct ψ M) :=
  Equiv.addCommGroup ⟨PullbackAct.val, PullbackAct.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance [TopologicalSpace M] : TopologicalSpace (PullbackAct ψ M) :=
  TopologicalSpace.induced PullbackAct.val inferInstance

instance [TopologicalSpace M] [DiscreteTopology M] : DiscreteTopology (PullbackAct ψ M) :=
  Topology.IsEmbedding.discreteTopology ⟨⟨rfl⟩, fun _ _ h ↦ PullbackAct.ext h⟩

instance [SMul Γ₁ M] : SMul Γ₂ (PullbackAct ψ M) where
  smul g a := ⟨ψ g • a.val⟩

instance [AddCommGroup M] [DistribMulAction Γ₁ M] : DistribMulAction Γ₂ (PullbackAct ψ M) where
  one_smul a := PullbackAct.ext (show ψ 1 • a.val = a.val by rw [map_one, one_smul])
  mul_smul g₁ g₂ a :=
    PullbackAct.ext (show ψ (g₁ * g₂) • a.val = ψ g₁ • (ψ g₂ • a.val) by rw [map_mul, mul_smul])
  smul_zero g := PullbackAct.ext (smul_zero (ψ g))
  smul_add g a b := PullbackAct.ext (smul_add (ψ g) a.val b.val)

instance [TopologicalSpace Γ₁] [TopologicalSpace Γ₂] {ψc : Γ₂ →ₜ* Γ₁}
    [AddCommGroup M] [TopologicalSpace M] [DistribMulAction Γ₁ M] [ContinuousSMul Γ₁ M] :
    ContinuousSMul Γ₂ (PullbackAct (ψc : Γ₂ →* Γ₁) M) where
  continuous_smul :=
    continuous_induced_rng.mpr
      ((ψc.continuous.comp continuous_fst).smul (continuous_induced_dom.comp continuous_snd))

/-- Additive equivalence `M →+ PullbackAct ψ M` intertwining `ψ` (`\label{def:sct-cec-pull}`). -/
@[expose] def ofHom [AddCommGroup M] : M →+ PullbackAct ψ M where
  toFun m := ⟨m⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Push a `Γ₁`-equivariant map `f : M →+[Γ₁] N` to `PullbackAct ψ M →+[Γ₂] PullbackAct ψ N`. -/
@[expose] def mapHom {M N : Type u} [AddCommGroup M] [DistribMulAction Γ₁ M]
    [AddCommGroup N] [DistribMulAction Γ₁ N] (f : M →+[Γ₁] N) :
    PullbackAct ψ M →+[Γ₂] PullbackAct ψ N where
  toFun a := ⟨f a.val⟩
  map_zero' := PullbackAct.ext (map_zero f)
  map_add' a b := PullbackAct.ext (map_add f a.val b.val)
  map_smul' g a := PullbackAct.ext (_root_.map_smul f (ψ g) a.val)

end PullbackAct

/-- **General Pullback Naturality of `contToEquivGaloisH`**: along any continuous group
homomorphism `ψ : H₂ × G₂ →ₜ* H₁ × G₁` and any exact additive functor `pb` with constant-sheaf
comparison `c` and natural comparison `η` matching degree-zero invariants, `contToEquivGaloisH`
intertwines `ContinuousCohomology.map ψ` with `Sheaf.H.pullback pb c` in EVERY degree `n`
(`\label{thm:sct-cec-pull}`). -/
theorem contToEquivGaloisH_pullback
    {H₁ G₁ H₂ G₂ : Type u}
    [Group H₁] [TopologicalSpace H₁] [DiscreteTopology H₁]
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [CompactSpace G₁] [T2Space G₁] [TotallyDisconnectedSpace G₁]
    [Group H₂] [TopologicalSpace H₂] [DiscreteTopology H₂]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [CompactSpace G₂] [T2Space G₂] [TotallyDisconnectedSpace G₂]
    (ψ : (H₂ × G₂) →ₜ* (H₁ × G₁))
    (pb : Sheaf (equivGaloisTopology H₁ G₁) AddCommGrpCat.{u} ⥤
      Sheaf (equivGaloisTopology H₂ G₂) AddCommGrpCat.{u})
    [pb.Additive] [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    (c : (constantSheaf (equivGaloisTopology H₂ G₂) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      pb.obj ((constantSheaf (equivGaloisTopology H₁ G₁) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))))
    (η : ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H₁ × G₁) M] [ContinuousSMul (H₁ × G₁) M],
      pb.obj ((discreteToEquivGaloisAbSheaf H₁ G₁).obj (mkDiscreteAbRep H₁ G₁ M)) ⟶
        (discreteToEquivGaloisAbSheaf H₂ G₂).obj
          (mkDiscreteAbRep H₂ G₂ (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M)))
    (hη_nat : ∀ {M N : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H₁ × G₁) M] [ContinuousSMul (H₁ × G₁) M]
      [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
      [DistribMulAction (H₁ × G₁) N] [ContinuousSMul (H₁ × G₁) N]
      (f : M →+[H₁ × G₁] N),
      pb.map ((discreteToEquivGaloisAbSheaf H₁ G₁).map (mkAbRepHom H₁ G₁ f)) ≫ η N =
        η M ≫ (discreteToEquivGaloisAbSheaf H₂ G₂).map
          (mkAbRepHom H₂ G₂ (PullbackAct.mapHom (ψ : H₂ × G₂ →* H₁ × G₁) f)))
    (hη_inv : ∀ {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H₁ × G₁) M] [ContinuousSMul (H₁ × G₁) M]
      (m : M) (hm : ∀ p : H₁ × G₁, p • m = m),
      c ≫ pb.map (invToAbSheafHom H₁ G₁ m hm) ≫ η M =
        invToAbSheafHom H₂ G₂ (⟨m⟩ : PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M)
          fun p ↦ PullbackAct.ext (hm (ψ p)))
    (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction (H₁ × G₁) M] [ContinuousSMul (H₁ × G₁) M]
      (x : continuousCohomology n (ofDiscreteModule ℤ (H₁ × G₁) M)),
      contToEquivGaloisH H₂ G₂ n (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M)
          (_root_.ContinuousCohomology.map ψ
            (ofDiscreteModulePair (ψ : H₂ × G₂ →* H₁ × G₁)
              (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) M).toIntLinearMap fun _ _ ↦ rfl) n x) =
        Sheaf.H.map (η M) n (Sheaf.H.pullback pb c
          ((discreteToEquivGaloisAbSheaf H₁ G₁).obj (mkDiscreteAbRep H₁ G₁ M)) n
          (contToEquivGaloisH H₁ G₁ n M x)) := by
  have : LocallyCompactSpace (H₁ × G₁) := locallyCompactSpace_discrete_prod H₁ G₁
  have : LocallyCompactSpace (H₂ × G₂) := locallyCompactSpace_discrete_prod H₂ G₂
  induction n with
  | zero =>
    intro M _ _ _ _ _ x
    let m0 := (ContinuousCohomology.zeroIso (ofDiscreteModule ℤ (H₁ × G₁) M)).hom x
    let n0 := (ContinuousCohomology.zeroIso
      (ofDiscreteModule ℤ (H₂ × G₂) (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M))).hom
      (_root_.ContinuousCohomology.map ψ
        (ofDiscreteModulePair (ψ : H₂ × G₂ →* H₁ × G₁)
          (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) M).toIntLinearMap fun _ _ ↦ rfl) 0 x)
    have hnat0 := ConcreteCategory.congr_hom
      (map_comp_zeroIso_hom ψ (ofDiscreteModulePair (ψ : H₂ × G₂ →* H₁ × G₁)
        (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) M).toIntLinearMap fun _ _ ↦ rfl)) x
    simp only [ConcreteCategory.comp_apply] at hnat0
    apply Ext.addEquiv₀.injective
    rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_pullback]
    have hL : Ext.addEquiv₀ (contToEquivGaloisH H₂ G₂ 0 (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M)
        (_root_.ContinuousCohomology.map ψ
          (ofDiscreteModulePair (ψ : H₂ × G₂ →* H₁ × G₁)
            (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) M).toIntLinearMap fun _ _ ↦ rfl) 0 x)) =
        invToAbSheafHom H₂ G₂ (invVal n0) (invVal_smul n0) :=
      Ext.addEquiv₀.apply_symm_apply _
    have hR : Ext.addEquiv₀ (contToEquivGaloisH H₁ G₁ 0 M x) =
        invToAbSheafHom H₁ G₁ (invVal m0) (invVal_smul m0) :=
      Ext.addEquiv₀.apply_symm_apply _
    rw [hL, hR, Category.assoc, hη_inv (invVal m0) (invVal_smul m0)]
    have hval : invVal n0 = (⟨invVal m0⟩ : PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M) :=
      (congrArg Subtype.val hnat0).trans <|
        ofDiscreteModulePair_hom_apply (ψ : H₂ × G₂ →* H₁ × G₁)
          (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) M).toIntLinearMap
          (fun _ _ ↦ rfl) (invVal m0)
    apply ((sheafificationAdjunction (equivGaloisTopology H₂ G₂) AddCommGrpCat.{u}).homEquiv
      _ _).injective
    dsimp only [invToAbSheafHom]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext T k
    exact Subtype.ext (funext fun _ ↦ congrArg (k.down • ·) hval)
  | succ n ih =>
    intro M _ _ _ _ _ x
    let S := canonCoindSeq H₁ G₁ M
    let E := Injective.under (AddCommGrpCat.of M)
    let Q := SmoothCoindQuot (H := H₁) (G := G₁) (canonInjHom M)
    have : Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ (H₁ × G₁) (SmoothCoind H₁ G₁ E))) :=
      subsingleton_continuousCohomology_smoothCoind H₁ G₁ E n
    obtain ⟨y, rfl⟩ := lcDelta_surjective S n x
    let inclEquiv : M →+[H₁ × G₁] SmoothCoind H₁ G₁ E :=
      { toFun := S.incl, map_zero' := map_zero S.incl, map_add' := map_add S.incl,
        map_smul' := S.incl_equivariant }
    let projEquiv : SmoothCoind H₁ G₁ E →+[H₁ × G₁] Q :=
      { toFun := S.proj, map_zero' := map_zero S.proj, map_add' := map_add S.proj,
        map_smul' := S.proj_equivariant }
    let S' : DiscreteShortExact (H₂ × G₂)
        (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M)
        (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) (SmoothCoind H₁ G₁ E))
        (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) Q) :=
      { incl := (PullbackAct.mapHom (ψ : H₂ × G₂ →* H₁ × G₁) inclEquiv).toAddMonoidHom
        proj := (PullbackAct.mapHom (ψ : H₂ × G₂ →* H₁ × G₁) projEquiv).toAddMonoidHom
        incl_equivariant := fun p a ↦ PullbackAct.ext (S.incl_equivariant (ψ p) a.val)
        proj_equivariant := fun p b ↦ PullbackAct.ext (S.proj_equivariant (ψ p) b.val)
        incl_injective := fun a₁ a₂ h ↦
          PullbackAct.ext (S.incl_injective (congrArg PullbackAct.val h))
        proj_surjective := fun c ↦ by
          obtain ⟨b, hb⟩ := S.proj_surjective c.val
          exact ⟨⟨b⟩, PullbackAct.ext hb⟩
        exact := fun b ↦ by
          constructor
          · intro h
            obtain ⟨a, ha⟩ := (S.exact b.val).1 (congrArg PullbackAct.val h)
            exact ⟨⟨a⟩, PullbackAct.ext ha⟩
          · rintro ⟨a, rfl⟩
            exact PullbackAct.ext ((S.exact _).2 ⟨a.val, rfl⟩) }
    let morSC : (discreteShortExactToAbSheafShortComplex H₁ G₁ S).map pb ⟶
        discreteShortExactToAbSheafShortComplex H₂ G₂ S' :=
      ShortComplex.homMk (η M) (η (SmoothCoind H₁ G₁ E)) (η Q)
        (hη_nat inclEquiv).symm (hη_nat projEquiv).symm
    exact (congrArg (contToEquivGaloisH H₂ G₂ (n + 1) (PullbackAct (ψ : H₂ × G₂ →* H₁ × G₁) M))
        (lcDelta_map S S' ψ
          (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) M)
          (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) (SmoothCoind H₁ G₁ E))
          (PullbackAct.ofHom (ψ : H₂ × G₂ →* H₁ × G₁) Q)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) n y)).trans <|
      (contToEquivGaloisH_lcDelta H₂ G₂ n S' _).trans <|
        (congrArg (Sheaf.H.δ (shortExact_discreteToEquivGaloisAbSheaf H₂ G₂ S') n (n + 1) rfl)
          (ih Q y)).trans <|
          (Sheaf.H.δ_naturality n (n + 1) rfl
            ((shortExact_discreteToEquivGaloisAbSheaf H₁ G₁ S).map_of_exact pb)
            (shortExact_discreteToEquivGaloisAbSheaf H₂ G₂ S') morSC _).trans <|
            (congrArg (Sheaf.H.map (η M) (n + 1))
              (Sheaf.H.pullback_δ pb c (shortExact_discreteToEquivGaloisAbSheaf H₁ G₁ S)
                n (n + 1) rfl (contToEquivGaloisH H₁ G₁ n Q y)).symm).trans <|
              congrArg (fun z ↦ Sheaf.H.map (η M) (n + 1)
                (Sheaf.H.pullback pb c
                  ((discreteToEquivGaloisAbSheaf H₁ G₁).obj (mkDiscreteAbRep H₁ G₁ M)) (n + 1) z))
                (contToEquivGaloisH_lcDelta H₁ G₁ n S y).symm

end PullbackNaturality

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ContExtComparison
