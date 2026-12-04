/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdSplit

/-!
# Singular-to-Group Mod-`2` Bridge and Integral-to-Mod-`2` Image on `T₂ = Fin 2 → C`

Provides two foundational algebraic-topological tools for mod-`2` cohomology on rank-`2` tori:

1. **Natural Singular-to-Group Mod-`2` Bridge (`singularToGroupMod2Equiv`)**:
   * Constructs a natural additive equivalence `Hⁿ(BG; ZMod 2) ≃+ Hⁿ(G, ZMod 2)` intertwining both
     group homomorphisms (`singularToGroupMod2Equiv_map`) and integral-to-mod-`2` reduction
     (`singularToGroupMod2Equiv_intToRing`).
2. **Three-Generator Theorem for `H⁴(C × C; ℤ)` and Mod-`2` Reduction Image**:
   * Using the explicit tensor resolution `cyclicProdResolution ℤ g hg C`, proves that
     `H⁴(C × C; ℤ)` is generated as a `ℤ`-module by three classes
     (`exists_surj_int_cyclicProd_four`).
   * Deduces by dimension comparison (`3 ≤ 3`) that the image of
     `cohomologyCoeffMap (Int.castRingHom (ZMod 2)) (Fin 2 → C) 4` equals `span {t₀², t₀ t₁, t₁²}`,
     so its odd-factor Künneth coordinates `(3, 1)` and `(1, 3)` vanish identically
     (`torusKunnethEquiv_symm_cohomologyCoeffMap_odd_eq_zero`).
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory Rep groupCohomology
open Rep.FiniteCyclicGroup
open TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ChernCoeffReduce
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicCohomologyRing
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdResolution
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CyclicProdSplit
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusWeylKunneth
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusModTwo

local notation "mZ" => intUnitMod

/-! ### 1. Singular-to-Group Integral-to-Mod-`2` Naturality Bridge -/

section SingularGroupBridge

attribute [local instance high] ModuleCat.instLinear

private lemma neg_one_pow_smul_zmod2 (k : ℕ) (x : ZMod 2) :
    ((-1 : ZMod 2) ^ k) • x = ((-1 : ℤ) ^ k) • x := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, hk.neg_one_pow, one_smul, one_smul]
  · rw [hk.neg_one_pow, hk.neg_one_pow, neg_one_smul, neg_one_smul]

private lemma d_zmod2_eq_int (G : Type) [Group G] (n : ℕ) (f : (Fin n → G) → ZMod 2) :
    inhomogeneousCochains.d (Rep.trivial (ZMod 2) G (ZMod 2)) n f =
      inhomogeneousCochains.d (Rep.trivial ℤ G (ZMod 2)) n f := by
  funext g
  simp only [inhomogeneousCochains.d_hom_apply, Representation.trivial_apply,
    neg_one_pow_smul_zmod2]

private def cocyclesZMod2ToInt (G : Type) [Group G] (n : ℕ) :
    cocycles (Rep.trivial (ZMod 2) G (ZMod 2)) n →+
      cocycles (Rep.trivial ℤ G (ZMod 2)) n where
  toFun c := cocyclesMk (iCocycles (Rep.trivial (ZMod 2) G (ZMod 2)) n c) (by
    rw [← d_zmod2_eq_int, ← inhomogeneousCochains.d_def]
    exact (inhomogeneousCochains (Rep.trivial (ZMod 2) G (ZMod 2))).moduleCat_d_iCycles_apply
      n (n + 1) c)
  map_zero' := (inhomogeneousCochains (Rep.trivial ℤ G (ZMod 2))).moduleCat_iCycles_injective n <|
    by change iCocycles _ n _ = iCocycles _ n 0; rw [iCocycles_mk, map_zero, map_zero]
  map_add' c₁ c₂ :=
    (inhomogeneousCochains (Rep.trivial ℤ G (ZMod 2))).moduleCat_iCycles_injective n <| by
      change iCocycles _ n _ = iCocycles _ n (_ + _)
      rw [iCocycles_mk, map_add, map_add, iCocycles_mk, iCocycles_mk]

private def cocyclesIntToZMod2 (G : Type) [Group G] (n : ℕ) :
    cocycles (Rep.trivial ℤ G (ZMod 2)) n →+
      cocycles (Rep.trivial (ZMod 2) G (ZMod 2)) n where
  toFun c := cocyclesMk (iCocycles (Rep.trivial ℤ G (ZMod 2)) n c) (by
    rw [d_zmod2_eq_int, ← inhomogeneousCochains.d_def]
    exact (inhomogeneousCochains (Rep.trivial ℤ G (ZMod 2))).moduleCat_d_iCycles_apply
      n (n + 1) c)
  map_zero' :=
    (inhomogeneousCochains (Rep.trivial (ZMod 2) G (ZMod 2))).moduleCat_iCycles_injective n <| by
      change iCocycles _ n _ = iCocycles _ n 0; rw [iCocycles_mk, map_zero, map_zero]
  map_add' c₁ c₂ :=
    (inhomogeneousCochains (Rep.trivial (ZMod 2) G (ZMod 2))).moduleCat_iCycles_injective n <| by
      change iCocycles _ n _ = iCocycles _ n (_ + _)
      rw [iCocycles_mk, map_add, map_add, iCocycles_mk, iCocycles_mk]

private lemma ker_zmod2ToInt (G : Type) [Group G] (n : ℕ) :
    (π (Rep.trivial (ZMod 2) G (ZMod 2)) n).hom.toAddMonoidHom.ker ≤
      ((π (Rep.trivial ℤ G (ZMod 2)) n).hom.toAddMonoidHom.comp (cocyclesZMod2ToInt G n)).ker := by
  let AZ := Rep.trivial (ZMod 2) G (ZMod 2)
  let AI := Rep.trivial ℤ G (ZMod 2)
  intro c hc; rw [AddMonoidHom.mem_ker] at hc ⊢
  change π AI n (cocyclesZMod2ToInt G n c) = 0
  cases n with
  | zero =>
    have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
    obtain ⟨u, hu⟩ := ((inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hp c).mp hc
    rw [(inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hp]
    have h0 : (inhomogeneousCochains AZ).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      (inhomogeneousCochains AZ).shape _ _ (by simp)
    have hc0 : iCocycles AZ 0 c = 0 := by
      have hi := congrArg (iCocycles AZ 0) hu.symm
      rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, h0] at hi
    refine ⟨0, (inhomogeneousCochains AI).moduleCat_iCycles_injective 0 ?_⟩
    change iCocycles AI 0 _ = iCocycles AI 0 (cocyclesZMod2ToInt G 0 c)
    rw [map_zero, map_zero]; dsimp [cocyclesZMod2ToInt]; rw [iCocycles_mk, hc0]
  | succ m =>
    have hm : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
    obtain ⟨u, hu⟩ := ((inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hm c).mp hc
    rw [(inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hm]
    refine ⟨(u : (Fin m → G) → ZMod 2),
      (inhomogeneousCochains AI).moduleCat_iCycles_injective (m + 1) ?_⟩
    have hi := congrArg (iCocycles AZ (m + 1)) hu
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
    have hd1 : (inhomogeneousCochains AI).d m (m + 1) (u : (Fin m → G) → ZMod 2) =
        inhomogeneousCochains.d AI m u := by rw [inhomogeneousCochains.d_def]
    have hd2 : (inhomogeneousCochains AZ).d m (m + 1) (u : (Fin m → G) → ZMod 2) =
        inhomogeneousCochains.d AZ m u := by rw [inhomogeneousCochains.d_def]
    change (inhomogeneousCochains AI).d m (m + 1) (u : (Fin m → G) → ZMod 2) =
      iCocycles AI (m + 1) (cocyclesZMod2ToInt G (m + 1) c)
    dsimp [cocyclesZMod2ToInt]; rw [iCocycles_mk, hd1, ← d_zmod2_eq_int, ← hd2, hi]

private lemma ker_intToZMod2 (G : Type) [Group G] (n : ℕ) :
    (π (Rep.trivial ℤ G (ZMod 2)) n).hom.toAddMonoidHom.ker ≤
      ((π (Rep.trivial (ZMod 2) G (ZMod 2)) n).hom.toAddMonoidHom.comp
        (cocyclesIntToZMod2 G n)).ker := by
  let AZ := Rep.trivial (ZMod 2) G (ZMod 2)
  let AI := Rep.trivial ℤ G (ZMod 2)
  intro c hc; rw [AddMonoidHom.mem_ker] at hc ⊢
  change π AZ n (cocyclesIntToZMod2 G n c) = 0
  cases n with
  | zero =>
    have hp : (ComplexShape.up ℕ).prev 0 = (ComplexShape.up ℕ).prev 0 := rfl
    obtain ⟨u, hu⟩ := ((inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hp c).mp hc
    rw [(inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hp]
    have h0 : (inhomogeneousCochains AI).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      (inhomogeneousCochains AI).shape _ _ (by simp)
    have hc0 : iCocycles AI 0 c = 0 := by
      have hi := congrArg (iCocycles AI 0) hu.symm
      rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, h0] at hi
    refine ⟨0, (inhomogeneousCochains AZ).moduleCat_iCycles_injective 0 ?_⟩
    change iCocycles AZ 0 _ = iCocycles AZ 0 (cocyclesIntToZMod2 G 0 c)
    rw [map_zero, map_zero]; dsimp [cocyclesIntToZMod2]; rw [iCocycles_mk, hc0]
  | succ m =>
    have hm : (ComplexShape.up ℕ).prev (m + 1) = m := CochainComplex.prev_nat_succ m
    obtain ⟨u, hu⟩ := ((inhomogeneousCochains AI).moduleCat_homologyπ_eq_zero_iff hm c).mp hc
    rw [(inhomogeneousCochains AZ).moduleCat_homologyπ_eq_zero_iff hm]
    refine ⟨(u : (Fin m → G) → ZMod 2),
      (inhomogeneousCochains AZ).moduleCat_iCycles_injective (m + 1) ?_⟩
    have hi := congrArg (iCocycles AI (m + 1)) hu
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at hi
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
    have hd1 : (inhomogeneousCochains AZ).d m (m + 1) (u : (Fin m → G) → ZMod 2) =
        inhomogeneousCochains.d AZ m u := by rw [inhomogeneousCochains.d_def]
    have hd2 : (inhomogeneousCochains AI).d m (m + 1) (u : (Fin m → G) → ZMod 2) =
        inhomogeneousCochains.d AI m u := by rw [inhomogeneousCochains.d_def]
    change (inhomogeneousCochains AZ).d m (m + 1) (u : (Fin m → G) → ZMod 2) =
      iCocycles AZ (m + 1) (cocyclesIntToZMod2 G (m + 1) c)
    dsimp [cocyclesIntToZMod2]; rw [iCocycles_mk, hd1, d_zmod2_eq_int, ← hd2, hi]

private def zmod2ToIntHom (G : Type) [Group G] (n : ℕ) :
    groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n →+
      groupCohomology (Rep.trivial ℤ G (ZMod 2)) n :=
  AddMonoidHom.liftOfSurjective
    (π (Rep.trivial (ZMod 2) G (ZMod 2)) n).hom.toAddMonoidHom
    ((inhomogeneousCochains (Rep.trivial (ZMod 2) G (ZMod 2))).moduleCat_homologyπ_surjective n)
    ⟨(π (Rep.trivial ℤ G (ZMod 2)) n).hom.toAddMonoidHom.comp (cocyclesZMod2ToInt G n),
      ker_zmod2ToInt G n⟩

private def intToZMod2Hom (G : Type) [Group G] (n : ℕ) :
    groupCohomology (Rep.trivial ℤ G (ZMod 2)) n →+
      groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n :=
  AddMonoidHom.liftOfSurjective
    (π (Rep.trivial ℤ G (ZMod 2)) n).hom.toAddMonoidHom
    ((inhomogeneousCochains (Rep.trivial ℤ G (ZMod 2))).moduleCat_homologyπ_surjective n)
    ⟨(π (Rep.trivial (ZMod 2) G (ZMod 2)) n).hom.toAddMonoidHom.comp (cocyclesIntToZMod2 G n),
      ker_intToZMod2 G n⟩

private lemma zmod2ToIntHom_π (G : Type) [Group G] (n : ℕ)
    (c : cocycles (Rep.trivial (ZMod 2) G (ZMod 2)) n) :
    zmod2ToIntHom G n (π (Rep.trivial (ZMod 2) G (ZMod 2)) n c) =
      π (Rep.trivial ℤ G (ZMod 2)) n (cocyclesZMod2ToInt G n c) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c

private lemma intToZMod2Hom_π (G : Type) [Group G] (n : ℕ)
    (c : cocycles (Rep.trivial ℤ G (ZMod 2)) n) :
    intToZMod2Hom G n (π (Rep.trivial ℤ G (ZMod 2)) n c) =
      π (Rep.trivial (ZMod 2) G (ZMod 2)) n (cocyclesIntToZMod2 G n c) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ c

private def groupCohomologyZMod2EquivInt (G : Type) [Group G] (n : ℕ) :
    groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n ≃+
      groupCohomology (Rep.trivial ℤ G (ZMod 2)) n where
  toFun := zmod2ToIntHom G n
  invFun := intToZMod2Hom G n
  map_add' := (zmod2ToIntHom G n).map_add'
  left_inv x := by
    let AZ := Rep.trivial (ZMod 2) G (ZMod 2)
    obtain ⟨c, rfl⟩ := (inhomogeneousCochains AZ).moduleCat_homologyπ_surjective n x
    change intToZMod2Hom G n (zmod2ToIntHom G n (π AZ n c)) = π AZ n c
    rw [zmod2ToIntHom_π, intToZMod2Hom_π]; congr 1
    apply (inhomogeneousCochains AZ).moduleCat_iCycles_injective n
    change iCocycles AZ n _ = iCocycles AZ n c
    dsimp [cocyclesZMod2ToInt, cocyclesIntToZMod2]; rw [iCocycles_mk, iCocycles_mk]
  right_inv x := by
    let AI := Rep.trivial ℤ G (ZMod 2)
    obtain ⟨c, rfl⟩ := (inhomogeneousCochains AI).moduleCat_homologyπ_surjective n x
    change zmod2ToIntHom G n (intToZMod2Hom G n (π AI n c)) = π AI n c
    rw [intToZMod2Hom_π, zmod2ToIntHom_π]; congr 1
    apply (inhomogeneousCochains AI).moduleCat_iCycles_injective n
    change iCocycles AI n _ = iCocycles AI n c
    dsimp [cocyclesZMod2ToInt, cocyclesIntToZMod2]; rw [iCocycles_mk, iCocycles_mk]

private lemma groupCohomologyZMod2EquivInt_map {G H : Type} [Group G] [Group H]
    (φ : G →* H) (n : ℕ) (x : groupCohomology (Rep.trivial (ZMod 2) H (ZMod 2)) n) :
    groupCohomologyZMod2EquivInt G n
        (groupCohomology.map φ (𝟙 (Rep.trivial (ZMod 2) G (ZMod 2))) n x) =
      groupCohomology.map φ (𝟙 (Rep.trivial ℤ G (ZMod 2))) n
        (groupCohomologyZMod2EquivInt H n x) := by
  let AZH := Rep.trivial (ZMod 2) H (ZMod 2)
  let AZG := Rep.trivial (ZMod 2) G (ZMod 2)
  let AIH := Rep.trivial ℤ H (ZMod 2)
  let AIG := Rep.trivial ℤ G (ZMod 2)
  obtain ⟨c, rfl⟩ := (inhomogeneousCochains AZH).moduleCat_homologyπ_surjective n x
  have h1 := π_map_apply φ (𝟙 AZG : Rep.res φ AZH ⟶ AZG) n c
  have h2 := π_map_apply φ (𝟙 AIG : Rep.res φ AIH ⟶ AIG) n (cocyclesZMod2ToInt H n c)
  change zmod2ToIntHom G n (groupCohomology.map φ (𝟙 AZG) n (π AZH n c)) =
    groupCohomology.map φ (𝟙 AIG) n (zmod2ToIntHom H n (π AZH n c))
  rw [h1, zmod2ToIntHom_π, zmod2ToIntHom_π, h2]; congr 1
  apply (inhomogeneousCochains AIG).moduleCat_iCycles_injective n
  change iCocycles AIG n _ = iCocycles AIG n _
  dsimp [cocyclesZMod2ToInt]
  rw [iCocycles_mk, (inhomogeneousCochains AZH).moduleCat_iCycles_cyclesMap_apply n,
    (inhomogeneousCochains AIH).moduleCat_iCycles_cyclesMap_apply n, iCocycles_mk]; rfl

private lemma groupCohomologyZMod2EquivInt_cohomologyCoeffMap (G : Type) [Group G] (n : ℕ)
    (α : groupCohomology (Rep.trivial ℤ G ℤ) n) :
    groupCohomologyZMod2EquivInt G n (cohomologyCoeffMap (Int.castRingHom (ZMod 2)) G n α) =
      groupCohomology.map (MonoidHom.id G)
        ((Rep.trivialFunctor ℤ G).map
          (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)) n α := by
  let AZZ := Rep.trivial ℤ G ℤ
  let AIZ := Rep.trivial ℤ G (ZMod 2)
  obtain ⟨c, rfl⟩ := (inhomogeneousCochains AZZ).moduleCat_homologyπ_surjective n α
  let fM : AZZ ⟶ AIZ :=
    (Rep.trivialFunctor ℤ G).map (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
  have hmap := π_map_apply (MonoidHom.id G) (fM : Rep.res (MonoidHom.id G) AZZ ⟶ AIZ) n c
  change zmod2ToIntHom G n (cohomologyCoeffMap (Int.castRingHom (ZMod 2)) G n (π AZZ n c)) =
    groupCohomology.map (MonoidHom.id G) fM n (π AZZ n c)
  rw [cohomologyCoeffMap_π, zmod2ToIntHom_π, hmap]; congr 1
  apply (inhomogeneousCochains AIZ).moduleCat_iCycles_injective n
  change iCocycles AIZ n _ = iCocycles AIZ n _
  dsimp [cocyclesZMod2ToInt]
  rw [iCocycles_mk, iCocycles_cocyclesCoeffMap,
    (inhomogeneousCochains AZZ).moduleCat_iCycles_cyclesMap_apply n]; rfl

/-- Natural additive equivalence `Hⁿ(BG; ZMod 2) ≃+ Hⁿ(G, ZMod 2)` intertwining both group
homomorphisms and integral-to-mod-`2` coefficient reduction (`\label{def:sct-tim-bridge}`). -/
def singularToGroupMod2Equiv (G : Type) [Group G] (n : ℕ) :
    (TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n ≃+
      groupCohomology (Rep.trivial (ZMod 2) G (ZMod 2)) n :=
  let e1 :=
    (singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace G)) (ZMod 2) n).toAddEquiv
  let e2 := (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G (ZMod 2) n)
    |>.toLinearEquiv.toAddEquiv
  (e1.trans e2).trans (groupCohomologyZMod2EquivInt G n).symm

/-- Naturality of `singularToGroupMod2Equiv` with respect to group homomorphisms
(`\label{lem:sct-tim-bridge-nat}`). -/
theorem singularToGroupMod2Equiv_map {G H : Type} [Group G] [Group H] (φ : G →* H) (n : ℕ)
    (x : (TopCat.of (classifyingSpace H)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n) :
    singularToGroupMod2Equiv G n
        (TopCat.singularCohomologyMap (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2)
          (M := ModuleCat.of (ZMod 2) (ZMod 2)) (TopCat.ofHom φ.classifyingSpaceMap) n x) =
      groupCohomology.map φ (𝟙 (Rep.trivial (ZMod 2) G (ZMod 2))) n
        (singularToGroupMod2Equiv H n x) := by
  apply (groupCohomologyZMod2EquivInt G n).injective
  rw [groupCohomologyZMod2EquivInt_map]
  simp only [singularToGroupMod2Equiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    LinearEquiv.coe_toAddEquiv]
  change (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G (ZMod 2) n).hom
      (singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace G)) (ZMod 2) n
        (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) n x)) =
    groupCohomology.map φ (𝟙 (Rep.trivial ℤ G (ZMod 2))) n
      ((classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ H (ZMod 2) n).hom
        (singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace H)) (ZMod 2) n x))
  rw [singularCohomologyRingVsIntEquiv_naturality]
  exact ConcreteCategory.congr_hom
    (MonoidHom.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality φ ℤ (ZMod 2) n)
    (singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace H)) (ZMod 2) n x)

/-- Compatibility of `singularToGroupMod2Equiv` with integral-to-mod-`2` reduction
(`\label{lem:sct-tim-bridge-red}`). -/
theorem singularToGroupMod2Equiv_intToRing (G : Type) [Group G] (n : ℕ)
    (x : (TopCat.of (classifyingSpace G)).singularCohomology mZ ℤ mZ n) :
    singularToGroupMod2Equiv G n
        (singularCohomologyIntToRing (TopCat.of (classifyingSpace G)) (ZMod 2) n x) =
      cohomologyCoeffMap (Int.castRingHom (ZMod 2)) G n
        ((classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ n).hom x) := by
  apply (groupCohomologyZMod2EquivInt G n).injective
  rw [groupCohomologyZMod2EquivInt_cohomologyCoeffMap]
  simp only [singularToGroupMod2Equiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    LinearEquiv.coe_toAddEquiv]
  change (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G (ZMod 2) n).hom
      (singularCohomologyRingVsIntEquiv (TopCat.of (classifyingSpace G)) (ZMod 2) n
        (singularCohomologyIntToRing (TopCat.of (classifyingSpace G)) (ZMod 2) n x)) = _
  rw [singularCohomologyRingVsIntEquiv_intToRing]
  exact ConcreteCategory.congr_hom
    (TauCeti.classifyingSpaceSingularCohomologyIsoGroupCohomology_hom_naturality ℤ G
      (Int.castAddHom (ZMod 2)).toIntLinearMap n) x

end SingularGroupBridge

/-! ### 2. Three-Generator Theorem for `H⁴(C × C; ℤ)` and Mod-`2` Image on `T₂` -/

section ThreeGenTheorem

attribute [local instance high] Rep.instLinear

private lemma maAugGen_inlMA_perDiffElem_int {C H : Type} [CommGroup C] [Fintype C] [Group H]
    (g : C) (r : ℕ) :
    maAugGen ℤ (C × H) (inlMA ℤ C H (perDiffElem ℤ g r)) =
      if Odd r then 0 else (Nat.card C : ℤ) := by
  by_cases hr : Odd r
  · simp only [hr, ↓reduceIte, perDiffElem_of_odd ℤ g hr, map_sub, inlMA_single, maAugGen_single,
      sub_self]
  · simp only [hr, ↓reduceIte, perDiffElem_of_even ℤ g hr, map_sum, inlMA_single, maAugGen_single]
    simp [← Nat.card_eq_fintype_card]

private lemma cyclicProdCochainEquiv_d_int {C H : Type} [CommGroup C] [Fintype C] [Group H]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (d : ℕ)
    (f : ((cyclicProdResolution ℤ g hg H).complex.linearYonedaObj ℤ
      (Rep.trivial ℤ (C × H) ℤ)).X d) :
    (∀ h : Fin (d + 1 - (Fin.last (d + 1)).val) → H,
      cyclicProdCochainEquiv ℤ g hg H (d + 1)
          (((cyclicProdResolution ℤ g hg H).complex.linearYonedaObj ℤ
            (Rep.trivial ℤ (C × H) ℤ)).d d (d + 1) f) (Fin.last (d + 1)) h =
        (if Odd (d + 1) then (0 : ℤ) else (Nat.card C : ℤ)) *
          cyclicProdCochainEquiv ℤ g hg H d f (Fin.last d)
            (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d d).symm)) ∧
    (∀ h : Fin (d + 1 - (0 : Fin (d + 2)).val) → H,
      cyclicProdCochainEquiv ℤ g hg H (d + 1)
          (((cyclicProdResolution ℤ g hg H).complex.linearYonedaObj ℤ
            (Rep.trivial ℤ (C × H) ℤ)).d d (d + 1) f) 0 h =
        inhomogeneousCochains.d (Rep.trivial ℤ H ℤ) d
          (cyclicProdCochainEquiv ℤ g hg H d f 0) h) ∧
    (∀ (r : Fin d) (h : Fin (d + 1 - r.castSucc.succ.val) → H),
      cyclicProdCochainEquiv ℤ g hg H (d + 1)
          (((cyclicProdResolution ℤ g hg H).complex.linearYonedaObj ℤ
            (Rep.trivial ℤ (C × H) ℤ)).d d (d + 1) f) r.castSucc.succ h =
        (if Odd (r.val + 1) then (0 : ℤ) else (Nat.card C : ℤ)) *
          cyclicProdCochainEquiv ℤ g hg H d f r.castSucc
            (h ∘ Fin.cast (Nat.succ_sub_succ_eq_sub d r.val).symm) +
        (-1 : ℤ) ^ (r.val + 1) • inhomogeneousCochains.d (Rep.trivial ℤ H ℤ) (d - (r.val + 1))
          (cyclicProdCochainEquiv ℤ g hg H d f r.succ)
          (h ∘ Fin.cast (Nat.succ_sub (Nat.le_of_lt_succ r.succ.2)).symm)) := by
  let f' : free ℤ (C × H) (ProdIdx H d) ⟶ Rep.trivial ℤ (C × H) ℤ := f
  have hd_apply : ∀ (n : Fin (d + 2)) (h : Fin (d + 1 - n.val) → H),
      cyclicProdCochainEquiv ℤ g hg H (d + 1)
        (((cyclicProdResolution ℤ g hg H).complex.linearYonedaObj ℤ
          (Rep.trivial ℤ (C × H) ℤ)).d d (d + 1) f) n h =
      f'.hom ((prodDiffH ℤ g H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) +
      f'.hom ((prodDiffV ℤ C H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) :=
    fun n h ↦ by
      have hd_eq := cyclicProdResolution_complex_d ℤ g hg H d
      have h0 : cyclicProdCochainEquiv ℤ g hg H (d + 1)
          (((cyclicProdResolution ℤ g hg H).complex.linearYonedaObj ℤ
            (Rep.trivial ℤ (C × H) ℤ)).d d (d + 1) f) n h =
          f'.hom ((prodDiff ℤ g H d).hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1))) :=
        congrArg (fun (φ : free ℤ (C × H) (ProdIdx H (d + 1)) ⟶ free ℤ (C × H) (ProdIdx H d)) ↦
          f'.hom (φ.hom (Finsupp.single ⟨n, h⟩ (MonoidAlgebra.single 1 1)))) hd_eq
      rw [h0, prodDiff_eq_add]; exact map_add f'.hom _ _
  have hV_eval : ∀ (p : Fin (d + 2)) (q : Fin (d + 1)) (hp : p.val = q.val)
      (h : Fin (d + 1 - p.val) → H),
      f'.hom ((prodDiffV ℤ C H d).hom
          (Finsupp.single ⟨p, h⟩ (MonoidAlgebra.single 1 1))) =
        (-1 : ℤ) ^ q.val • inhomogeneousCochains.d (Rep.trivial ℤ H ℤ) (d - q.val)
          (cyclicProdCochainEquiv ℤ g hg H d f q)
          (h ∘ Fin.cast (by omega)) := fun p q hp h ↦ by
    rw [prodDiffV_single_of_val_eq ℤ C H d p q hp h, map_smul, map_add, map_sum]
    congr 1
    rw [trivial_hom_single_mul_gen, maAugGen_single, one_mul, inhomogeneousCochains.d_hom_apply]
    simp only [Representation.trivial_apply]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trivial_hom_single_mul_gen, maAugGen_single, smul_eq_mul]; rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun r h ↦ ?_⟩
  · rw [hd_apply, prodDiffV_single_last, map_zero, add_zero,
      prodDiffH_single_of_val_eq_succ ℤ g H d (Fin.last (d + 1)) (Fin.last d) rfl,
      trivial_hom_single_mul_gen, maAugGen_inlMA_perDiffElem_int]; rfl
  · rw [hd_apply, prodDiffH_single_zero, map_zero, zero_add,
      hV_eval 0 0 rfl h]
    simp; rfl
  · rw [hd_apply, prodDiffH_single_succ, trivial_hom_single_mul_gen, maAugGen_inlMA_perDiffElem_int,
      hV_eval r.castSucc.succ r.succ rfl h]; rfl

private lemma subsingleton_groupCohomology_cyclic_odd_int {C : Type} [CommGroup C] [Finite C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ) :
    Subsingleton (groupCohomology (Rep.trivial ℤ C ℤ) (2 * m + 1)) := by
  have _ := Fintype.ofFinite C
  have hpos : (Nat.card C : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have hsub : Subsingleton (Submodule.torsionBy ℤ ℤ (Nat.card C)) :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
      rw [Submodule.mem_torsionBy_iff, zsmul_eq_mul] at ha hb
      exact ((mul_eq_zero.mp ha).resolve_left hpos).trans
        ((mul_eq_zero.mp hb).resolve_left hpos).symm⟩
  exact (groupCohomologyTrivialLinearEquivOdd ℤ ℤ g hg (2 * m + 1) ⟨m, rfl⟩).injective.subsingleton

private lemma exists_surj_int_cyclic_even {C : Type} [CommGroup C] [Finite C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (m : ℕ) :
    ∃ φ : ℤ →ₗ[ℤ] groupCohomology (Rep.trivial ℤ C ℤ) (2 * m), Function.Surjective φ := by
  have _ := Fintype.ofFinite C
  cases m with
  | zero =>
    exact ⟨(H0IsoOfIsTrivial (Rep.trivial ℤ C ℤ)).inv.hom,
      (H0IsoOfIsTrivial (Rep.trivial ℤ C ℤ)).symm.toLinearEquiv.surjective⟩
  | succ m =>
    let e := groupCohomologyTrivialLinearEquivEven ℤ ℤ g hg (2 * (m + 1)) (even_two_mul (m + 1))
    exact ⟨e.symm.toLinearMap.comp (Submodule.mkQ _),
      e.symm.surjective.comp (Submodule.mkQ_surjective _)⟩

private lemma cyclicProd_d4_int {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (f : ((cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ
      (Rep.trivial ℤ (C × C) ℤ)).X 4) :
    let P := (cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ (Rep.trivial ℤ (C × C) ℤ)
    let e4 := cyclicProdCochainEquiv ℤ g hg C 4
    let e5 := cyclicProdCochainEquiv ℤ g hg C 5
    (e5 (P.d 4 5 f) 0 = inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 4 (e4 f 0)) ∧
    (e5 (P.d 4 5 f) 1 = -(inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 3 (e4 f 1))) ∧
    (∀ h : Fin 3 → C, e5 (P.d 4 5 f) 2 h =
      (Nat.card C : ℤ) * (e4 f 1 h) +
        inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 (e4 f 2) h) ∧
    (e5 (P.d 4 5 f) 3 = -(inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 1 (e4 f 3))) ∧
    (∀ h : Fin 1 → C, e5 (P.d 4 5 f) 4 h =
      (Nat.card C : ℤ) * (e4 f 3 h) +
        inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 (e4 f 4) h) ∧
    (e5 (P.d 4 5 f) 5 = 0) := by
  obtain ⟨hlast, h0, hmid⟩ := cyclicProdCochainEquiv_d_int g hg 4 f
  refine ⟨funext h0, ?_, ?_, ?_, ?_, ?_⟩
  · funext h; have h1 := hmid ⟨0, by omega⟩ h
    simp only [zero_add, odd_one, ↓reduceIte, zero_mul, pow_one, neg_smul, one_smul] at h1
    exact h1
  · intro h; have h2 := hmid ⟨1, by omega⟩ h
    have hne2 : ¬ Odd (1 + 1) := by decide
    simp only [hne2, ↓reduceIte, show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_smul] at h2
    exact h2
  · funext h; have h3 := hmid ⟨2, by omega⟩ h
    have hodd3 : Odd (2 + 1) := ⟨1, rfl⟩
    simp only [hodd3, ↓reduceIte, zero_mul, show (-1 : ℤ) ^ (2 + 1) = -1 by decide, neg_smul,
      one_smul, zero_add] at h3
    exact h3
  · intro h; have h4 := hmid ⟨3, by omega⟩ h
    have hne4 : ¬ Odd (3 + 1) := by decide
    simp only [hne4, ↓reduceIte, show (-1 : ℤ) ^ (3 + 1) = 1 by decide, one_smul] at h4
    exact h4
  · funext h; have h5 := hlast h
    have hodd5 : Odd (4 + 1) := ⟨2, rfl⟩
    simp only [hodd5, ↓reduceIte, zero_mul] at h5
    exact h5

private lemma cyclicProd_d3_int {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (v : ((cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ
      (Rep.trivial ℤ (C × C) ℤ)).X 3) :
    let P := (cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ (Rep.trivial ℤ (C × C) ℤ)
    let e3 := cyclicProdCochainEquiv ℤ g hg C 3
    let e4 := cyclicProdCochainEquiv ℤ g hg C 4
    (e4 (P.d 3 4 v) 0 = inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 3 (e3 v 0)) ∧
    (e4 (P.d 3 4 v) 1 = -(inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 (e3 v 1))) ∧
    (∀ h : Fin 2 → C, e4 (P.d 3 4 v) 2 h =
      (Nat.card C : ℤ) * (e3 v 1 h) +
        inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 1 (e3 v 2) h) ∧
    (e4 (P.d 3 4 v) 3 = -(inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 (e3 v 3))) ∧
    (∀ h : Fin 0 → C, e4 (P.d 3 4 v) 4 h = (Nat.card C : ℤ) * (e3 v 3 h)) := by
  obtain ⟨hlast, h0, hmid⟩ := cyclicProdCochainEquiv_d_int g hg 3 v
  refine ⟨funext h0, ?_, ?_, ?_, ?_⟩
  · funext h; have h1 := hmid ⟨0, by omega⟩ h
    simp only [zero_add, odd_one, ↓reduceIte, zero_mul, pow_one, neg_smul, one_smul] at h1
    exact h1
  · intro h; have h2 := hmid ⟨1, by omega⟩ h
    have hne2 : ¬ Odd (1 + 1) := by decide
    simp only [hne2, ↓reduceIte, show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_smul] at h2
    exact h2
  · funext h; have h3 := hmid ⟨2, by omega⟩ h
    have hodd3 : Odd (2 + 1) := ⟨1, rfl⟩
    simp only [hodd3, ↓reduceIte, zero_mul, show (-1 : ℤ) ^ (2 + 1) = -1 by decide, neg_smul,
      one_smul, zero_add] at h3
    exact h3
  · intro h; have h4 := hlast h
    have hne4 : ¬ Odd (3 + 1) := by decide
    simp only [hne4, ↓reduceIte] at h4
    exact h4

private def cyclicProdMkVec {C : Type} [CommGroup C]
    (a0 : (inhomogeneousCochains (Rep.trivial ℤ C ℤ)).X 4)
    (a2 : (inhomogeneousCochains (Rep.trivial ℤ C ℤ)).X 2)
    (a4 : (inhomogeneousCochains (Rep.trivial ℤ C ℤ)).X 0) :
    ∀ n : Fin 5, (inhomogeneousCochains (Rep.trivial ℤ C ℤ)).X (4 - n.val)
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => a4

private def cyclicProdMkCyc {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (c0 : cocycles (Rep.trivial ℤ C ℤ) 4) (c2 : cocycles (Rep.trivial ℤ C ℤ) 2)
    (c4 : cocycles (Rep.trivial ℤ C ℤ) 0) :
    ((cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ
      (Rep.trivial ℤ (C × C) ℤ)).cycles 4 :=
  let P := (cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ (Rep.trivial ℤ (C × C) ℤ)
  let B := inhomogeneousCochains (Rep.trivial ℤ C ℤ)
  let e4 := cyclicProdCochainEquiv ℤ g hg C 4
  let e5 := cyclicProdCochainEquiv ℤ g hg C 5
  P.moduleCatCyclesMk
    (e4.symm (cyclicProdMkVec (iCocycles _ 4 c0) (iCocycles _ 2 c2) (iCocycles _ 0 c4)))
    5 (by simp) (by
      apply e5.injective; rw [map_zero]; funext n
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := cyclicProd_d4_int g hg
        (e4.symm (cyclicProdMkVec (iCocycles _ 4 c0) (iCocycles _ 2 c2) (iCocycles _ 0 c4)))
      have hc0 : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 4 (iCocycles _ 4 c0) = 0 := by
        rw [← inhomogeneousCochains.d_def]; exact B.moduleCat_d_iCycles_apply 4 5 c0
      have hc2 : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 (iCocycles _ 2 c2) = 0 := by
        rw [← inhomogeneousCochains.d_def]; exact B.moduleCat_d_iCycles_apply 2 3 c2
      have hc4 : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 (iCocycles _ 0 c4) = 0 := by
        rw [← inhomogeneousCochains.d_def]; exact B.moduleCat_d_iCycles_apply 0 1 c4
      fin_cases n
      · change e5 (P.d 4 5 _) 0 = 0
        rw [h0, LinearEquiv.apply_symm_apply]; exact hc0
      · change e5 (P.d 4 5 _) 1 = 0
        rw [h1, LinearEquiv.apply_symm_apply]; simp [cyclicProdMkVec]
      · funext h; change e5 (P.d 4 5 _) 2 h = 0
        rw [h2, LinearEquiv.apply_symm_apply]
        change (Nat.card C : ℤ) * (0 : ℤ) +
          inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 (iCocycles _ 2 c2) h = 0
        rw [hc2, mul_zero, zero_add]; rfl
      · change e5 (P.d 4 5 _) 3 = 0
        rw [h3, LinearEquiv.apply_symm_apply]; simp [cyclicProdMkVec]
      · funext h; change e5 (P.d 4 5 _) 4 h = 0
        rw [h4, LinearEquiv.apply_symm_apply]
        change (Nat.card C : ℤ) * (0 : ℤ) +
          inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 (iCocycles _ 0 c4) h = 0
        rw [hc4, mul_zero, zero_add]; rfl
      · exact h5)

private lemma cyclicProdMkCyc_add {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (c0 c0' : cocycles (Rep.trivial ℤ C ℤ) 4)
    (c2 c2' : cocycles (Rep.trivial ℤ C ℤ) 2)
    (c4 c4' : cocycles (Rep.trivial ℤ C ℤ) 0) :
    cyclicProdMkCyc g hg (c0 + c0') (c2 + c2') (c4 + c4') =
      cyclicProdMkCyc g hg c0 c2 c4 + cyclicProdMkCyc g hg c0' c2' c4' := by
  let P := (cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ (Rep.trivial ℤ (C × C) ℤ)
  let e4 := cyclicProdCochainEquiv ℤ g hg C 4
  apply P.moduleCat_iCycles_injective 4
  apply e4.injective
  change e4 ((P.iCycles 4).hom (cyclicProdMkCyc g hg _ _ _)) =
    e4 ((P.iCycles 4).hom (_ + _))
  rw [map_add (P.iCycles 4).hom, map_add e4]
  dsimp only [cyclicProdMkCyc]
  rw [P.iCycles_moduleCatCyclesMk, P.iCycles_moduleCatCyclesMk, P.iCycles_moduleCatCyclesMk,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  funext n; fin_cases n
  · exact map_add (iCocycles _ 4).hom c0 c0'
  · exact (add_zero _).symm
  · exact map_add (iCocycles _ 2).hom c2 c2'
  · exact (add_zero _).symm
  · exact map_add (iCocycles _ 0).hom c4 c4'

private lemma cyclicProdMkCyc_homology_eq_zero {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (c0 : cocycles (Rep.trivial ℤ C ℤ) 4) (c2 : cocycles (Rep.trivial ℤ C ℤ) 2)
    (c4 : cocycles (Rep.trivial ℤ C ℤ) 0)
    (h0 : π (Rep.trivial ℤ C ℤ) 4 c0 = 0)
    (h2 : π (Rep.trivial ℤ C ℤ) 2 c2 = 0)
    (h4 : π (Rep.trivial ℤ C ℤ) 0 c4 = 0) :
    ((cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ
      (Rep.trivial ℤ (C × C) ℤ)).homologyπ 4 (cyclicProdMkCyc g hg c0 c2 c4) = 0 := by
  let P := (cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ (Rep.trivial ℤ (C × C) ℤ)
  let B := inhomogeneousCochains (Rep.trivial ℤ C ℤ)
  let e3 := cyclicProdCochainEquiv ℤ g hg C 3
  let e4 := cyclicProdCochainEquiv ℤ g hg C 4
  obtain ⟨w0, hw0⟩ :=
    (B.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ 3) c0).mp h0
  obtain ⟨w2, hw2⟩ :=
    (B.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ 1) c2).mp h2
  obtain ⟨w4, hw4⟩ :=
    (B.moduleCat_homologyπ_eq_zero_iff (m := (ComplexShape.up ℕ).prev 0) rfl c4).mp h4
  have hw0' : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 3 w0 = iCocycles _ 4 c0 := by
    have hi := congrArg (iCocycles _ 4) hw0
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i,
      inhomogeneousCochains.d_def] at hi
    exact hi
  have hw2' : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 1 w2 = iCocycles _ 2 c2 := by
    have hi := congrArg (iCocycles _ 2) hw2
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i,
      inhomogeneousCochains.d_def] at hi
    exact hi
  have hc4z : iCocycles _ 0 c4 = 0 := by
    have hd0 : B.d ((ComplexShape.up ℕ).prev 0) 0 = 0 := B.shape _ _ (by simp)
    have hi := congrArg (iCocycles _ 0) hw4.symm
    rwa [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i, hd0] at hi
  change P.homologyπ 4 (cyclicProdMkCyc g hg c0 c2 c4) = 0
  rw [P.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ 3)]
  let wVec : ∀ n : Fin 4, B.X (3 - n.val)
    | ⟨0, _⟩ => w0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => w2
    | ⟨3, _⟩ => 0
  refine ⟨e3.symm wVec, P.moduleCat_iCycles_injective 4 ?_⟩
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
  apply e4.injective
  dsimp [cyclicProdMkCyc]
  rw [P.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]
  obtain ⟨d0, d1, d2, d3, d4⟩ := cyclicProd_d3_int g hg (e3.symm wVec)
  funext n; fin_cases n
  · change e4 (P.d 3 4 _) 0 = _
    rw [d0, LinearEquiv.apply_symm_apply]; exact hw0'
  · change e4 (P.d 3 4 _) 1 = _
    rw [d1, LinearEquiv.apply_symm_apply]; simp [wVec, cyclicProdMkVec]
  · funext h; change e4 (P.d 3 4 _) 2 h = _
    rw [d2, LinearEquiv.apply_symm_apply]
    change (Nat.card C : ℤ) * (0 : ℤ) +
      inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 1 w2 h = iCocycles _ 2 c2 h
    rw [hw2']; simp
  · change e4 (P.d 3 4 _) 3 = _
    rw [d3, LinearEquiv.apply_symm_apply]; simp [wVec, cyclicProdMkVec]
  · funext h; change e4 (P.d 3 4 _) 4 h = _
    rw [d4, LinearEquiv.apply_symm_apply]
    change (Nat.card C : ℤ) * (0 : ℤ) = iCocycles _ 0 c4 h
    rw [hc4z, mul_zero]; rfl

private lemma cyclicProdMkCyc_homology_surj {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (y : ((cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ
      (Rep.trivial ℤ (C × C) ℤ)).homology 4) :
    ∃ (c0 : cocycles (Rep.trivial ℤ C ℤ) 4) (c2 : cocycles (Rep.trivial ℤ C ℤ) 2)
      (c4 : cocycles (Rep.trivial ℤ C ℤ) 0),
      ((cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ
        (Rep.trivial ℤ (C × C) ℤ)).homologyπ 4 (cyclicProdMkCyc g hg c0 c2 c4) = y := by
  let P := (cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ (Rep.trivial ℤ (C × C) ℤ)
  let B := inhomogeneousCochains (Rep.trivial ℤ C ℤ)
  let e3 := cyclicProdCochainEquiv ℤ g hg C 3
  let e4 := cyclicProdCochainEquiv ℤ g hg C 4
  let e5 := cyclicProdCochainEquiv ℤ g hg C 5
  obtain ⟨z, rfl⟩ := P.moduleCat_homologyπ_surjective 4 y
  let f := P.iCycles 4 z
  have hfz : P.d 4 5 f = 0 := P.moduleCat_d_iCycles_apply 4 5 z
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := cyclicProd_d4_int g hg f
  have hd1 : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 3 (e4 f 1) = 0 := by
    have : -(inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 3 (e4 f 1)) = 0 := by
      rw [← h1, hfz]; exact congrFun (map_zero e5) 1
    exact neg_eq_zero.mp this
  have hd3 : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 1 (e4 f 3) = 0 := by
    have : -(inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 1 (e4 f 3)) = 0 := by
      rw [← h3, hfz]; exact congrFun (map_zero e5) 3
    exact neg_eq_zero.mp this
  have _ := subsingleton_groupCohomology_cyclic_odd_int g hg 1
  have _ := subsingleton_groupCohomology_cyclic_odd_int g hg 0
  let z1 : cocycles (Rep.trivial ℤ C ℤ) 3 := cocyclesMk (e4 f 1) hd1
  let z3 : cocycles (Rep.trivial ℤ C ℤ) 1 := cocyclesMk (e4 f 3) hd3
  have hz1 : π (Rep.trivial ℤ C ℤ) 3 z1 = 0 := Subsingleton.elim _ _
  have hz3 : π (Rep.trivial ℤ C ℤ) 1 z3 = 0 := Subsingleton.elim _ _
  obtain ⟨u1, hu1⟩ :=
    (B.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ 2) z1).mp hz1
  obtain ⟨u3, hu3⟩ :=
    (B.moduleCat_homologyπ_eq_zero_iff (CochainComplex.prev_nat_succ 0) z3).mp hz3
  have hu1' : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 u1 = e4 f 1 := by
    have hi := congrArg (iCocycles _ 3) hu1
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i,
      inhomogeneousCochains.d_def, iCocycles_mk] at hi
    exact hi
  have hu3' : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 u3 = e4 f 3 := by
    have hi := congrArg (iCocycles _ 1) hu3
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i,
      inhomogeneousCochains.d_def, iCocycles_mk] at hi
    exact hi
  let vVec : ∀ n : Fin 4, B.X (3 - n.val)
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => -u1
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => -u3
  let f' : P.X 4 := f - P.d 3 4 (e3.symm vVec)
  have hf'_d : P.d 4 5 f' = 0 := by
    have hdd : P.d 4 5 (P.d 3 4 (e3.symm vVec)) = 0 := by
      have h := ConcreteCategory.congr_hom (P.d_comp_d 3 4 5) (e3.symm vVec)
      rw [ConcreteCategory.comp_apply] at h
      exact h.trans (by simp)
    change (P.d 4 5).hom (f - P.d 3 4 (e3.symm vVec)) = 0
    rw [map_sub, hfz, hdd, sub_zero]
  obtain ⟨_, d1, _, d3, _⟩ := cyclicProd_d3_int g hg (e3.symm vVec)
  obtain ⟨h0', _, h2', _, h4', _⟩ := cyclicProd_d4_int g hg f'
  have hf'1 : e4 f' 1 = 0 := by
    change e4 (f - P.d 3 4 (e3.symm vVec)) 1 = 0
    rw [map_sub, Pi.sub_apply, d1, LinearEquiv.apply_symm_apply]
    simp [vVec, hu1']
  have hf'3 : e4 f' 3 = 0 := by
    change e4 (f - P.d 3 4 (e3.symm vVec)) 3 = 0
    rw [map_sub, Pi.sub_apply, d3, LinearEquiv.apply_symm_apply]
    simp [vVec, hu3']
  have he5z : e5 (P.d 4 5 f') = 0 := (congrArg e5 hf'_d).trans (map_zero e5)
  have hc0_d : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 4 (e4 f' 0) = 0 := by
    rw [← h0']; exact congrFun he5z 0
  have hc2_d : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 (e4 f' 2) = 0 := by
    funext h
    have h2z : (0 : ℤ) = (Nat.card C : ℤ) * e4 f' 1 h +
        inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 (e4 f' 2) h :=
      (congrFun (congrFun he5z 2) h).symm.trans (h2' h)
    rw [hf'1] at h2z
    change (0 : ℤ) = (Nat.card C : ℤ) * (0 : ℤ) +
      inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 2 (e4 f' 2) h at h2z
    rw [mul_zero, zero_add] at h2z
    exact h2z.symm
  have hc4_d : inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 (e4 f' 4) = 0 := by
    funext h
    have h4z : (0 : ℤ) = (Nat.card C : ℤ) * e4 f' 3 h +
        inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 (e4 f' 4) h :=
      (congrFun (congrFun he5z 4) h).symm.trans (h4' h)
    rw [hf'3] at h4z
    change (0 : ℤ) = (Nat.card C : ℤ) * (0 : ℤ) +
      inhomogeneousCochains.d (Rep.trivial ℤ C ℤ) 0 (e4 f' 4) h at h4z
    rw [mul_zero, zero_add] at h4z
    exact h4z.symm
  let c0 : cocycles (Rep.trivial ℤ C ℤ) 4 := cocyclesMk (e4 f' 0) hc0_d
  let c2 : cocycles (Rep.trivial ℤ C ℤ) 2 := cocyclesMk (e4 f' 2) hc2_d
  let c4 : cocycles (Rep.trivial ℤ C ℤ) 0 := cocyclesMk (e4 f' 4) hc4_d
  refine ⟨c0, c2, c4, ?_⟩
  change P.homologyπ 4 (cyclicProdMkCyc g hg c0 c2 c4) = P.homologyπ 4 z
  symm
  rw [P.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ 3)]
  refine ⟨e3.symm vVec, ?_⟩
  have hf'_eq : P.iCycles 4 (cyclicProdMkCyc g hg c0 c2 c4) = f' := by
    apply e4.injective
    dsimp [cyclicProdMkCyc]; rw [P.iCycles_moduleCatCyclesMk, LinearEquiv.apply_symm_apply]
    funext n; fin_cases n
    · exact iCocycles_mk _ _
    · exact hf'1.symm
    · exact iCocycles_mk _ _
    · exact hf'3.symm
    · exact iCocycles_mk _ _
  rw [hf'_eq]; simp [f', f]

private def toIntLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [mM : Module ℤ M] [mN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := by
    have h1 := Subsingleton.elim mM (AddCommGroup.toIntModule M)
    have h2 := Subsingleton.elim mN (AddCommGroup.toIntModule N)
    subst h1; subst h2
    exact map_zsmul f r x

/-- **Three-Generator Theorem for `H⁴(C × C; ℤ)`**: for any finite cyclic group `C`, there is a
surjective `ℤ`-linear map `(Fin 3 → ℤ) →ₗ[ℤ] H⁴(C × C; ℤ)` (`\label{thm:sct-tim-three-gen}`). -/
theorem exists_surj_int_cyclicProd_four {C : Type} [CommGroup C] [Finite C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∃ φ : (Fin 3 → ℤ) →ₗ[ℤ] groupCohomology (Rep.trivial ℤ (C × C) ℤ) 4,
      Function.Surjective φ := by
  have _ := Fintype.ofFinite C
  let P := (cyclicProdResolution ℤ g hg C).complex.linearYonedaObj ℤ (Rep.trivial ℤ (C × C) ℤ)
  let B := inhomogeneousCochains (Rep.trivial ℤ C ℤ)
  let liftCycAdd :
      (cocycles (Rep.trivial ℤ C ℤ) 4 × cocycles (Rep.trivial ℤ C ℤ) 2 ×
        cocycles (Rep.trivial ℤ C ℤ) 0) →+ P.homology 4 :=
    { toFun := fun p ↦ P.homologyπ 4 (cyclicProdMkCyc g hg p.1 p.2.1 p.2.2)
      map_zero' := by
        have hz : cyclicProdMkCyc g hg 0 0 0 = 0 := by
          have h := cyclicProdMkCyc_add g hg 0 0 0 0 0 0
          rw [add_zero, add_zero, add_zero] at h
          exact add_left_cancel (h.symm.trans (add_zero _).symm)
        change (P.homologyπ 4).hom (cyclicProdMkCyc g hg 0 0 0) = 0
        rw [hz, map_zero]
      map_add' := fun p q ↦ by
        rw [← map_add]; exact congrArg (P.homologyπ 4) (cyclicProdMkCyc_add g hg ..) }
  let liftCyc :
      (cocycles (Rep.trivial ℤ C ℤ) 4 × cocycles (Rep.trivial ℤ C ℤ) 2 ×
        cocycles (Rep.trivial ℤ C ℤ) 0) →ₗ[ℤ] P.homology 4 :=
    toIntLinear liftCycAdd
  let qMapAdd :
      (cocycles (Rep.trivial ℤ C ℤ) 4 × cocycles (Rep.trivial ℤ C ℤ) 2 ×
        cocycles (Rep.trivial ℤ C ℤ) 0) →+
      (groupCohomology (Rep.trivial ℤ C ℤ) 4 × groupCohomology (Rep.trivial ℤ C ℤ) 2 ×
        groupCohomology (Rep.trivial ℤ C ℤ) 0) :=
    { toFun := fun p ↦ (π _ 4 p.1, π _ 2 p.2.1, π _ 0 p.2.2)
      map_zero' := by simp [map_zero]
      map_add' := fun _ _ ↦ by simp [map_add] }
  let qMap :
      (cocycles (Rep.trivial ℤ C ℤ) 4 × cocycles (Rep.trivial ℤ C ℤ) 2 ×
        cocycles (Rep.trivial ℤ C ℤ) 0) →ₗ[ℤ]
      (groupCohomology (Rep.trivial ℤ C ℤ) 4 × groupCohomology (Rep.trivial ℤ C ℤ) 2 ×
        groupCohomology (Rep.trivial ℤ C ℤ) 0) :=
    toIntLinear qMapAdd
  have hqSurj : Function.Surjective qMap := fun ⟨a0, a2, a4⟩ ↦ by
    obtain ⟨c0, rfl⟩ := B.moduleCat_homologyπ_surjective 4 a0
    obtain ⟨c2, rfl⟩ := B.moduleCat_homologyπ_surjective 2 a2
    obtain ⟨c4, rfl⟩ := B.moduleCat_homologyπ_surjective 0 a4
    exact ⟨(c0, c2, c4), rfl⟩
  have hker : LinearMap.ker qMap ≤ LinearMap.ker liftCyc := by
    rintro ⟨c0, c2, c4⟩ hmem
    rw [LinearMap.mem_ker] at hmem ⊢
    exact cyclicProdMkCyc_homology_eq_zero g hg c0 c2 c4
      (congrArg Prod.fst hmem) (congrArg (Prod.fst ∘ Prod.snd) hmem)
      (congrArg (Prod.snd ∘ Prod.snd) hmem)
  have hliftSurj : Function.Surjective liftCyc := fun y ↦ by
    obtain ⟨c0, c2, c4, hc⟩ := cyclicProdMkCyc_homology_surj g hg y
    exact ⟨(c0, c2, c4), hc⟩
  let eQ := LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker qMap) qMap le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
      fun y ↦ let ⟨x, hx⟩ := hqSurj y; ⟨Submodule.Quotient.mk x, hx⟩⟩
  let descH := (Submodule.liftQ (LinearMap.ker qMap) liftCyc hker).comp eQ.symm.toLinearMap
  have hdescSurj : Function.Surjective descH := fun y ↦ by
    obtain ⟨p, hp⟩ := hliftSurj y
    refine ⟨qMap p, ?_⟩
    have hinv : eQ.symm (qMap p) = Submodule.Quotient.mk p :=
      eQ.symm_apply_apply (Submodule.Quotient.mk p)
    change Submodule.liftQ (LinearMap.ker qMap) liftCyc hker (eQ.symm (qMap p)) = y
    rw [hinv]; exact hp
  obtain ⟨φ4, hφ4⟩ := exists_surj_int_cyclic_even g hg 2
  obtain ⟨φ2, hφ2⟩ := exists_surj_int_cyclic_even g hg 1
  obtain ⟨φ0, hφ0⟩ := exists_surj_int_cyclic_even g hg 0
  let prodMapAdd : (Fin 3 → ℤ) →+
      (groupCohomology (Rep.trivial ℤ C ℤ) 4 × groupCohomology (Rep.trivial ℤ C ℤ) 2 ×
        groupCohomology (Rep.trivial ℤ C ℤ) 0) :=
    { toFun := fun v ↦ (φ4 (v 0), φ2 (v 1), φ0 (v 2))
      map_zero' := by simp [map_zero]
      map_add' := fun _ _ ↦ by simp [map_add] }
  let prodMap : (Fin 3 → ℤ) →ₗ[ℤ]
      (groupCohomology (Rep.trivial ℤ C ℤ) 4 × groupCohomology (Rep.trivial ℤ C ℤ) 2 ×
        groupCohomology (Rep.trivial ℤ C ℤ) 0) :=
    toIntLinear prodMapAdd
  have hprodSurj : Function.Surjective prodMap := fun ⟨a4, a2, a0⟩ ↦ by
    obtain ⟨x4, rfl⟩ := hφ4 a4
    obtain ⟨x2, rfl⟩ := hφ2 a2
    obtain ⟨x0, rfl⟩ := hφ0 a0
    refine ⟨![x4, x2, x0], rfl⟩
  let isoP := (groupCohomologyIso (Rep.trivial ℤ (C × C) ℤ) 4
    (cyclicProdResolution ℤ g hg C)).symm.toLinearEquiv
  exact ⟨isoP.toLinearMap ∘ₗ descH ∘ₗ prodMap,
    isoP.surjective.comp (hdescSurj.comp hprodSurj)⟩

/-- **Mod-`2` Reduction Image Theorem in Degree `4` on `T₂ = Fin 2 → C`**:
for every integral class `x ∈ H⁴(Fin 2 → C; ℤ)`, the odd-factor coordinates `(3, 1)` and `(1, 3)`
of `cohomologyCoeffMap (Int.castRingHom (ZMod 2)) (Fin 2 → C) 4 x` under `torusKunnethEquiv` vanish
(`\label{thm:sct-tim-red-image}`). -/
theorem torusKunnethEquiv_symm_cohomologyCoeffMap_odd_eq_zero {C : Type} [CommGroup C] [Fintype C]
    (g : C) (hg : ∀ x, x ∈ Subgroup.zpowers g) (hcard2 : (Nat.card C : ZMod 2) = 0)
    (x : groupCohomology (Rep.trivial ℤ (Fin 2 → C) ℤ) 4) :
    (torusKunnethEquiv (ZMod 2) g hg hcard2 2 4).symm
        (cohomologyCoeffMap (Int.castRingHom (ZMod 2)) (Fin 2 → C) 4 x)
        ⟨![3, 1], by simp [Fin.sum_univ_two]⟩ = 0 ∧
    (torusKunnethEquiv (ZMod 2) g hg hcard2 2 4).symm
        (cohomologyCoeffMap (Int.castRingHom (ZMod 2)) (Fin 2 → C) 4 x)
        ⟨![1, 3], by simp [Fin.sum_univ_two]⟩ = 0 := by
  let σ := Int.castRingHom (ZMod 2)
  let eT := torusKunnethEquiv (ZMod 2) g hg hcard2 2 4
  let eProd : (Fin 2 → C) ≃* C × C :=
    { toFun := fun u ↦ (u 0, u 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun u ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  obtain ⟨φC, hφC⟩ := exists_surj_int_cyclicProd_four g hg
  let isoT := (groupCohomology.mapIso (A := Rep.trivial ℤ (C × C) ℤ)
    (B := Rep.trivial ℤ (Fin 2 → C) ℤ) eProd (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 4).symm
  let φ : (Fin 3 → ℤ) →ₗ[ℤ] groupCohomology (Rep.trivial ℤ (Fin 2 → C) ℤ) 4 :=
    isoT.toLinearEquiv.toLinearMap.comp φC
  have hφSurj : Function.Surjective φ := isoT.toLinearEquiv.surjective.comp hφC
  let gen3 : Fin 3 → groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) 4 :=
    fun i ↦ cohomologyCoeffMap σ (Fin 2 → C) 4 (φ (Pi.single i 1))
  let ψ : (Fin 3 → ZMod 2) →ₗ[ZMod 2]
      groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) 4 :=
    { toFun := fun v ↦ ∑ i : Fin 3, v i • gen3 i
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [Finset.smul_sum, smul_smul] }
  have hmem_range : ∀ y : groupCohomology (Rep.trivial ℤ (Fin 2 → C) ℤ) 4,
      cohomologyCoeffMap σ (Fin 2 → C) 4 y ∈ LinearMap.range ψ := by
    intro y
    obtain ⟨w, rfl⟩ := hφSurj y
    refine ⟨fun i ↦ σ (w i), ?_⟩
    have hw : w = ∑ i : Fin 3, w i • Pi.single (M := fun _ : Fin 3 ↦ ℤ) i (1 : ℤ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    change ∑ i : Fin 3, σ (w i) • gen3 i = cohomologyCoeffMap σ (Fin 2 → C) 4 (φ w)
    conv_rhs => rw [hw]
    rw [map_sum φ, map_sum (cohomologyCoeffMap σ (Fin 2 → C) 4)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [φ.map_smul, cohomologyCoeffMap_smul]
  let α40 : DegTuple 2 4 := ⟨![4, 0], by simp [Fin.sum_univ_two]⟩
  let α22 : DegTuple 2 4 := ⟨![2, 2], by simp [Fin.sum_univ_two]⟩
  let α04 : DegTuple 2 4 := ⟨![0, 4], by simp [Fin.sum_univ_two]⟩
  let fam := fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) m : Type)
  let evenSub : Submodule (ZMod 2)
      (groupCohomology (Rep.trivial (ZMod 2) (Fin 2 → C) (ZMod 2)) 4) :=
    Submodule.span (ZMod 2) ({eT (Pi.single α40 1), eT (Pi.single α22 1), eT (Pi.single α04 1)})
  have hof_mem : ∀ (p q : Fin 2),
      ∃ y : groupCohomology (Rep.trivial ℤ (Fin 2 → C) ℤ) 4,
        DirectSum.of fam 4 (cohomologyCoeffMap σ (Fin 2 → C) 4 y) =
          cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) p)
            (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
              2 (cyclicGenTwo (ZMod 2) g hg)) *
          cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) q)
            (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
              2 (cyclicGenTwo (ZMod 2) g hg)) := fun p q ↦ by
    refine ⟨trivialCup ℤ (Fin 2 → C) 2 2 4 rfl
      (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) p)
        (𝟙 (Rep.trivial ℤ (Fin 2 → C) ℤ)) 2 (cyclicGenTwo ℤ g hg))
      (groupCohomology.map (Pi.evalMonoidHom (fun _ ↦ C) q)
        (𝟙 (Rep.trivial ℤ (Fin 2 → C) ℤ)) 2 (cyclicGenTwo ℤ g hg)), ?_⟩
    rw [cohomologyCoeffMap_trivialCup, cohomologyCoeffMap_map, cohomologyCoeffMap_map,
      cohomologyCoeffMap_cyclicGenTwo, cohomologyRingMap_of, cohomologyRingMap_of,
      DirectSum.of_mul_of]
    rfl
  have hc0 : cyclicGen (ZMod 2) g hg hcard2 0 =
      (H0IsoOfIsTrivial (Rep.trivial (ZMod 2) C (ZMod 2))).inv 1 :=
    cyclicGen_two_mul (ZMod 2) g hg hcard2 0
  have h1 : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
      0 (cyclicGen (ZMod 2) g hg hcard2 0) = 1 := by rw [hc0]; rfl
  have hc4 : DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
      4 (cyclicGen (ZMod 2) g hg hcard2 4) =
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
      2 (cyclicGenTwo (ZMod 2) g hg) *
    DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
      2 (cyclicGenTwo (ZMod 2) g hg) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, cyclicGen_two_mul, of_cyclicGenEven_eq_pow, pow_two]
  have h40_mem : eT (Pi.single α40 1) ∈ LinearMap.range ψ := by
    obtain ⟨y, hy⟩ := hof_mem 0 0
    have heq : cohomologyCoeffMap σ (Fin 2 → C) 4 y = eT (Pi.single α40 1) := by
      apply DirectSum.of_injective (β := fam) 4
      rw [hy, of_torusKunnethEquiv_single]
      simp only [torusOrderedClass_two]
      change _ = cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin 2))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
            4 (cyclicGen (ZMod 2) g hg hcard2 4)) *
        cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (1 : Fin 2))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
            0 (cyclicGen (ZMod 2) g hg hcard2 0))
      rw [h1, map_one, mul_one, hc4, map_mul]
    rw [← heq]; exact hmem_range y
  have h22_mem : eT (Pi.single α22 1) ∈ LinearMap.range ψ := by
    obtain ⟨y, hy⟩ := hof_mem 0 1
    have heq : cohomologyCoeffMap σ (Fin 2 → C) 4 y = eT (Pi.single α22 1) := by
      apply DirectSum.of_injective (β := fam) 4
      rw [hy, of_torusKunnethEquiv_single]
      simp only [torusOrderedClass_two]
      change _ = cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin 2))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
            2 (cyclicGen (ZMod 2) g hg hcard2 2)) *
        cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (1 : Fin 2))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
            2 (cyclicGen (ZMod 2) g hg hcard2 2))
      have hc2 : cyclicGen (ZMod 2) g hg hcard2 2 = cyclicGenTwo (ZMod 2) g hg :=
        cyclicGen_two_mul (ZMod 2) g hg hcard2 1
      rw [hc2]
    rw [← heq]; exact hmem_range y
  have h04_mem : eT (Pi.single α04 1) ∈ LinearMap.range ψ := by
    obtain ⟨y, hy⟩ := hof_mem 1 1
    have heq : cohomologyCoeffMap σ (Fin 2 → C) 4 y = eT (Pi.single α04 1) := by
      apply DirectSum.of_injective (β := fam) 4
      rw [hy, of_torusKunnethEquiv_single]
      simp only [torusOrderedClass_two]
      change _ = cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (0 : Fin 2))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
            0 (cyclicGen (ZMod 2) g hg hcard2 0)) *
        cohomologyRingMap (k := ZMod 2) (Pi.evalMonoidHom (fun _ ↦ C) (1 : Fin 2))
          (DirectSum.of (fun m ↦ (groupCohomology (Rep.trivial (ZMod 2) C (ZMod 2)) m : Type))
            4 (cyclicGen (ZMod 2) g hg hcard2 4))
      rw [h1, map_one, one_mul, hc4, map_mul]
    rw [← heq]; exact hmem_range y
  have hle : evenSub ≤ LinearMap.range ψ := by
    rw [Submodule.span_le]
    rintro w (rfl | rfl | rfl)
    · exact h40_mem
    · exact h22_mem
    · exact h04_mem
  have hfin_range : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 3 := by
    calc Module.finrank (ZMod 2) (LinearMap.range ψ)
        ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.finrank_range_le ψ
      _ = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
  have hne40_22 : α40 ≠ α22 := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; simp [α40, α22] at this
  have hne40_04 : α40 ≠ α04 := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; simp [α40, α04] at this
  have hne22_04 : α22 ≠ α04 := fun h ↦ by
    have := congrFun (congrArg Subtype.val h) 0; simp [α22, α04] at this
  have hind : LinearIndependent (ZMod 2) (![eT (Pi.single α40 1), eT (Pi.single α22 1),
      eT (Pi.single α04 1)] : Fin 3 → _) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' := congrArg eT.symm hc
    rw [map_zero, Fin.sum_univ_three] at hc'
    simp only [map_add, map_smul, LinearEquiv.symm_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc'
    intro i; fin_cases i
    · have h := congrFun hc' α40
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul,
        ↓reduceIte, mul_one, hne40_22, hne40_04] at h
      simpa using h
    · have h := congrFun hc' α22
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul,
        ↓reduceIte, mul_one, hne40_22.symm, hne22_04] at h
      simpa using h
    · have h := congrFun hc' α04
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul,
        ↓reduceIte, mul_one, hne40_04.symm, hne22_04.symm] at h
      simpa using h
  have hfin_even : Module.finrank (ZMod 2) evenSub = 3 := by
    have hsp : evenSub = Submodule.span (ZMod 2) (Set.range (![eT (Pi.single α40 1),
        eT (Pi.single α22 1), eT (Pi.single α04 1)] : Fin 3 → _)) := by
      dsimp only [evenSub]; congr 1; ext w
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    rw [hsp, finrank_span_eq_card hind, Fintype.card_fin]
  have heq_sub : evenSub = LinearMap.range ψ :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [hfin_even]; exact hfin_range)
  have hx_mem : cohomologyCoeffMap σ (Fin 2 → C) 4 x ∈ evenSub := by
    rw [heq_sub]; exact hmem_range x
  have hmem_iff : ∀ y ∈ evenSub,
      eT.symm y ⟨![3, 1], by simp [Fin.sum_univ_two]⟩ = 0 ∧
      eT.symm y ⟨![1, 3], by simp [Fin.sum_univ_two]⟩ = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
      (fun a b _ _ ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩)
      (fun r a _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩) hy
    rintro w (rfl | rfl | rfl)
    · rw [LinearEquiv.symm_apply_apply]
      exact ⟨Pi.single_eq_of_ne (fun h ↦ by
          have := congrFun (congrArg Subtype.val h) 0; simp [α40] at this) _,
        Pi.single_eq_of_ne (fun h ↦ by
          have := congrFun (congrArg Subtype.val h) 0; simp [α40] at this) _⟩
    · rw [LinearEquiv.symm_apply_apply]
      exact ⟨Pi.single_eq_of_ne (fun h ↦ by
          have := congrFun (congrArg Subtype.val h) 0; simp [α22] at this) _,
        Pi.single_eq_of_ne (fun h ↦ by
          have := congrFun (congrArg Subtype.val h) 0; simp [α22] at this) _⟩
    · rw [LinearEquiv.symm_apply_apply]
      exact ⟨Pi.single_eq_of_ne (fun h ↦ by
          have := congrFun (congrArg Subtype.val h) 0; simp [α04] at this) _,
        Pi.single_eq_of_ne (fun h ↦ by
          have := congrFun (congrArg Subtype.val h) 0; simp [α04] at this) _⟩
  exact hmem_iff _ hx_mem

end ThreeGenTheorem

/-! ### 3. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `TorusModTwo`:
`H⁴((ZMod 3)ˣ × (ZMod 3)ˣ; ℤ)` is generated by three classes (`\label{prop:sct-tim-ground}`). -/
theorem ground_and_sharpness_torusIntModTwo :
    ∃ φ : (Fin 3 → ℤ) →ₗ[ℤ] groupCohomology (Rep.trivial ℤ ((ZMod 3)ˣ × (ZMod 3)ˣ) ℤ) 4,
      Function.Surjective φ := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod 3)ˣ)
  exact exists_surj_int_cyclicProd_four g hg

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusModTwo
