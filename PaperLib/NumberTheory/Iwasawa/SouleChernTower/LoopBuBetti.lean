/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitaryBott
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# `n`-Connected Cover Functoriality and Homology Bounds for `Ω BU` and `Ω BSU`

Establishes strict functoriality of `TauCeti.nConnectedCover`, constructs the true `2`-connected
cover `complexBSU := nConnectedCover 2 complexBU complexBUBase`, and proves sharp field-coefficient
homology rank bounds for `Ω complexBU` and `Ω complexBSU` via the 3-pullback Stiefel–Grassmann
zig-zag:

1. **`n`-Connected Cover Functoriality**:
   * `exists_nConnectedCoverMap`: any pointed morphism `f : X ⟶ Y` between Hausdorff path-connected
     spaces lifts strictly to `g : X⟨n⟩ ⟶ Y⟨n⟩`, preserving `d`-connectedness and weak homotopy
     equivalences (and producing a weak homotopy equivalence whenever `f` is bijective on `π_k` for
     all `k > n`).
   * `isWeakHomotopyEquivalence_nConnectedCoverProj_of_subsingleton`: if `X` is already
     `n`-connected, `X⟨n⟩ ⟶ X` is a weak homotopy equivalence.
2. **True `BSU` and Loop-Space Betti Bounds**:
   * `complexBSU`, `complexBSUBase`, `complexBSUProj` with `T2Space` and `SimplyConnectedSpace`.
   * `finite_and_finrank_singularHomology_loopComplexBU`: `dim_K H_m(Ω complexBU; K) ≤ qOdd m`.
   * `finite_and_finrank_singularHomology_loopComplexBSU`: `dim_K H_m(Ω complexBSU; K) ≤ qOddGe3 m`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 4.2–4.3.
* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Matrix Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitaryBott
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
open scoped Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.LoopBuBetti

/-! ### Section 1: Strict Functoriality of `n`-Connected Covers -/

section NConnectedCoverFunctoriality

/-- **Strict Functorial Lift on `n`-Connected Covers**: any morphism `f : X ⟶ Y` between Hausdorff
path-connected spaces sending `x ↦ y` lifts strictly to `g : X⟨n⟩ ⟶ Y⟨n⟩` commuting with the
cover projections and basepoints; `g` preserves `d`-connectedness and weak homotopy equivalences
(and is a weak homotopy equivalence whenever `f` is bijective on `π_k` for all `k > n`)
(`\label{thm:sct-lbb-ncover-map}`). -/
theorem exists_nConnectedCoverMap (n : ℕ) {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y)
    (f : X ⟶ Y) (hf : f x = y) :
    ∃ g : nConnectedCover n X x ⟶ nConnectedCover n Y y,
      g ≫ nConnectedCoverProj n Y y = nConnectedCoverProj n X x ≫ f ∧
      g (nConnectedCoverBasepoint n X x) = nConnectedCoverBasepoint n Y y ∧
      (∀ d : ℕ, f.hom.IsNConnected d → g.hom.IsNConnected d) ∧
      ((∀ k : ℕ, n < k → Function.Bijective (HomotopyGroup.map (N := Fin k) f.hom hf)) →
        g.hom.IsWeakHomotopyEquivalence) := by
  let jX := killHomotopyGroupsIncl (n + 1) X x
  let jY := killHomotopyGroupsIncl (n + 1) Y y
  have hKill : ∀ k, n + 1 ≤ k →
      Subsingleton (π_ k (killHomotopyGroups (n + 1) Y y) ((f ≫ jY) x)) := fun k hk ↦ by
    change Subsingleton (π_ k (killHomotopyGroups (n + 1) Y y) (jY (f x)))
    rw [hf]
    exact subsingleton_homotopyGroup_killHomotopyGroups (n + 1) Y y hk
  obtain ⟨hP, hhP⟩ := (f ≫ jY).exists_killHomotopyGroupsIncl_comp_eq hKill
  have hP_apply (a : X) : hP (jX a) = jY (f a) := ConcreteCategory.congr_hom hhP a
  let g : nConnectedCover n X x ⟶ nConnectedCover n Y y :=
    TopCat.ofHom
      { toFun := fun p ↦ ⟨(f p.val.1, hP.hom.comp p.val.2),
          by rw [ContinuousMap.comp_apply, p.property.1, hP_apply],
          by rw [ContinuousMap.comp_apply, p.property.2, hP_apply, hf]⟩
        continuous_toFun :=
          ((f.hom.continuous.comp continuous_subtype_val.fst).prodMk
            ((ContinuousMap.continuous_postcomp hP.hom).comp
              continuous_subtype_val.snd)).subtype_mk _ }
  have hcomm : g ≫ nConnectedCoverProj n Y y = nConnectedCoverProj n X x ≫ f :=
    TopCat.hom_ext <| ContinuousMap.ext fun p ↦ by
      change nConnectedCoverProj n Y y (g p) = f (nConnectedCoverProj n X x p)
      rw [TopCat.Hom.homotopyFiberProj_apply, TopCat.Hom.homotopyFiberProj_apply]
      rfl
  have hgbase : g (nConnectedCoverBasepoint n X x) = nConnectedCoverBasepoint n Y y := by
    refine Subtype.ext ?_
    have hX0 := TopCat.Hom.homotopyFiberBasepoint_val (killHomotopyGroupsIncl (n + 1) X x) x
    have hY0 := TopCat.Hom.homotopyFiberBasepoint_val (killHomotopyGroupsIncl (n + 1) Y y) y
    change (f (nConnectedCoverBasepoint n X x).val.1,
        hP.hom.comp (nConnectedCoverBasepoint n X x).val.2) = (nConnectedCoverBasepoint n Y y).val
    rw [hX0, hY0]
    refine Prod.ext hf <| ContinuousMap.ext fun t ↦ ?_
    change hP (jX x) = jY y
    rw [hP_apply, hf]
  have : PathConnectedSpace (nConnectedCover n X x) := pathConnectedSpace_nConnectedCover n X x
  have : PathConnectedSpace (nConnectedCover n Y y) := pathConnectedSpace_nConnectedCover n Y y
  have hga (a : nConnectedCover n X x) :
      nConnectedCoverProj n Y y (g a) = f (nConnectedCoverProj n X x a) :=
    ConcreteCategory.congr_hom hcomm a
  have hCompMap (k : ℕ) (a : nConnectedCover n X x) :
      HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n Y y).hom (hga a) ∘
        HomotopyGroup.map (N := Fin k) g.hom rfl =
      HomotopyGroup.map (N := Fin k) f.hom rfl ∘
        HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n X x).hom rfl := by
    rw [HomotopyGroup.map_comp_map, HomotopyGroup.map_comp_map]
    exact funext fun c ↦ HomotopyGroup.map_congr (congrArg TopCat.Hom.hom hcomm) _ _ c
  refine ⟨g, hcomm, hgbase, fun d hd ↦ ?_, fun hBij ↦ ?_⟩
  · refine ⟨fun z ↦ ⟨nConnectedCoverBasepoint n X x, PathConnectedSpace.joined _ z⟩,
      fun k hk a ↦ ?_, fun k hk a ↦ ?_⟩
    · by_cases hkn : k ≤ n
      · have := subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace n X x a hkn
        exact Function.injective_of_subsingleton _
      · have hbiX :=
          bijective_homotopyGroupMap_nConnectedCoverProj n X x a rfl (k := k) (by omega)
        have hinjF := hd.injective k hk (nConnectedCoverProj n X x a)
        have hcomp : Function.Injective
            (HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n Y y).hom (hga a) ∘
              HomotopyGroup.map (N := Fin k) g.hom rfl) := by
          rw [hCompMap]; exact hinjF.comp hbiX.1
        exact Function.Injective.of_comp hcomp
    · by_cases hkn : k ≤ n
      · have := subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace n Y y (g a) hkn
        intro z; exact ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
      · have hbiX :=
          bijective_homotopyGroupMap_nConnectedCoverProj n X x a rfl (k := k) (by omega)
        have hbiY :=
          bijective_homotopyGroupMap_nConnectedCoverProj n Y y (g a) (hga a) (k := k) (by omega)
        have hsurjF := hd.surjective k hk (nConnectedCoverProj n X x a)
        have hcomp : Function.Surjective
            (HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n Y y).hom (hga a) ∘
              HomotopyGroup.map (N := Fin k) g.hom rfl) := by
          rw [hCompMap]; exact hsurjF.comp hbiX.2
        intro z
        obtain ⟨u, hu⟩ :=
          hcomp (HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n Y y).hom (hga a) z)
        exact ⟨u, hbiY.1 hu⟩
  · refine ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun d ↦
      ⟨fun z ↦ ⟨nConnectedCoverBasepoint n X x, PathConnectedSpace.joined _ z⟩,
       fun k _ a ↦ ?_, fun k _ a ↦ ?_⟩
    · by_cases hkn : k ≤ n
      · have := subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace n X x a hkn
        exact Function.injective_of_subsingleton _
      · have hbiX :=
          bijective_homotopyGroupMap_nConnectedCoverProj n X x a rfl (k := k) (by omega)
        have hbiY :=
          bijective_homotopyGroupMap_nConnectedCoverProj n Y y (g a) (hga a) (k := k) (by omega)
        have hBijA : Function.Bijective
            (HomotopyGroup.map (N := Fin k) f.hom (rfl : f (nConnectedCoverProj n X x a) = _)) := by
          have hP := PathConnectedSpace.somePath x (nConnectedCoverProj n X x a)
          have hB0 : Function.Bijective (HomotopyGroup.map (N := Fin k) (x := x) f.hom rfl) := by
            subst hf; exact hBij k (by omega)
          exact ⟨(ContinuousMap.injective_map_iff_of_path f.hom hP).1 hB0.1,
            (ContinuousMap.surjective_map_iff_of_path f.hom hP).1 hB0.2⟩
        have hcomp : Function.Injective
            (HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n Y y).hom (hga a) ∘
              HomotopyGroup.map (N := Fin k) g.hom rfl) := by
          rw [hCompMap]; exact hBijA.1.comp hbiX.1
        exact Function.Injective.of_comp hcomp
    · by_cases hkn : k ≤ n
      · have := subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace n Y y (g a) hkn
        intro z; exact ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
      · have hbiX :=
          bijective_homotopyGroupMap_nConnectedCoverProj n X x a rfl (k := k) (by omega)
        have hbiY :=
          bijective_homotopyGroupMap_nConnectedCoverProj n Y y (g a) (hga a) (k := k) (by omega)
        have hBijA : Function.Bijective
            (HomotopyGroup.map (N := Fin k) f.hom (rfl : f (nConnectedCoverProj n X x a) = _)) := by
          have hP := PathConnectedSpace.somePath x (nConnectedCoverProj n X x a)
          have hB0 : Function.Bijective (HomotopyGroup.map (N := Fin k) (x := x) f.hom rfl) := by
            subst hf; exact hBij k (by omega)
          exact ⟨(ContinuousMap.injective_map_iff_of_path f.hom hP).1 hB0.1,
            (ContinuousMap.surjective_map_iff_of_path f.hom hP).1 hB0.2⟩
        have hcomp : Function.Surjective
            (HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n Y y).hom (hga a) ∘
              HomotopyGroup.map (N := Fin k) g.hom rfl) := by
          rw [hCompMap]; exact hBijA.2.comp hbiX.2
        intro z
        obtain ⟨u, hu⟩ :=
          hcomp (HomotopyGroup.map (N := Fin k) (nConnectedCoverProj n Y y).hom (hga a) z)
        exact ⟨u, hbiY.1 hu⟩

/-- If `X` is already `n`-connected (`π_k(X) = 0` for `k ≤ n`), then `nConnectedCoverProj n X x`
is a weak homotopy equivalence (`\label{thm:sct-lbb-ncover-whe}`). -/
theorem isWeakHomotopyEquivalence_nConnectedCoverProj_of_subsingleton (n : ℕ) {X : TopCat.{0}}
    [T2Space X] [PathConnectedSpace X] (x : X) (hX : ∀ k ≤ n, Subsingleton (π_ k X x)) :
    (nConnectedCoverProj n X x).hom.IsWeakHomotopyEquivalence := by
  have : PathConnectedSpace (nConnectedCover n X x) := pathConnectedSpace_nConnectedCover n X x
  refine ContinuousMap.isWeakHomotopyEquivalence_iff_forall_isNConnected.2 fun d ↦
    ⟨fun z ↦ ⟨nConnectedCoverBasepoint n X x, PathConnectedSpace.joined _ z⟩,
     fun k _ a ↦ ?_, fun k _ a ↦ ?_⟩
  · by_cases hkn : k ≤ n
    · have := subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace n X x a hkn
      exact Function.injective_of_subsingleton _
    · exact (bijective_homotopyGroupMap_nConnectedCoverProj n X x a rfl (by omega)).1
  · by_cases hkn : k ≤ n
    · have : Subsingleton (π_ k X (nConnectedCoverProj n X x a)) :=
        subsingleton_homotopyGroup_of_pathConnectedSpace (hX k hkn)
      intro z; exact ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
    · exact (bijective_homotopyGroupMap_nConnectedCoverProj n X x a rfl (by omega)).2

end NConnectedCoverFunctoriality

/-! ### Section 2: True `BSU` and Loop-Space Homology Bounds -/

section LoopBuAndBsu

/-- True `BSU` defined as the `2`-connected cover of `complexBU` (`\label{def:sct-lbb-bsu}`). -/
@[expose] def complexBSU : TopCat.{0} :=
  TauCeti.nConnectedCover 2 complexBU complexBUBase

/-- Canonical basepoint of `complexBSU` (`\label{def:sct-lbb-bsu}`). -/
@[expose] def complexBSUBase : complexBSU :=
  TauCeti.nConnectedCoverBasepoint 2 complexBU complexBUBase

/-- Hurewicz/Serre fibration projection `complexBSU ⟶ complexBU` (`\label{def:sct-lbb-bsu}`). -/
@[expose] def complexBSUProj : complexBSU ⟶ complexBU :=
  TauCeti.nConnectedCoverProj 2 complexBU complexBUBase

@[simp] theorem complexBSUProj_base : complexBSUProj complexBSUBase = complexBUBase :=
  TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint 2 complexBU complexBUBase

instance instT2SpaceComplexBSU : T2Space complexBSU := by
  have : T2Space (killHomotopyGroups (2 + 1) complexBU complexBUBase) := inferInstance
  have : T2Space C(I, killHomotopyGroups (2 + 1) complexBU complexBUBase) := ⟨fun f g hfg ↦ by
    obtain ⟨t, ht⟩ : ∃ t : I, f t ≠ g t := by
      by_contra hall; push Not at hall; exact hfg (ContinuousMap.ext hall)
    obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation ht
    exact ⟨(fun h : C(I, _) ↦ h t) ⁻¹' U, (fun h : C(I, _) ↦ h t) ⁻¹' V,
      hUo.preimage (continuous_eval_const t),
      hVo.preimage (continuous_eval_const t), hfU, hgV, hUV.preimage _⟩⟩
  change T2Space (MappingPathFiber (killHomotopyGroupsIncl (2 + 1) complexBU complexBUBase).hom _)
  infer_instance

instance instSimplyConnectedSpaceComplexBSU : SimplyConnectedSpace complexBSU := by
  have : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  have : PathConnectedSpace complexBSU :=
    TauCeti.pathConnectedSpace_nConnectedCover 2 complexBU complexBUBase
  have : Subsingleton (π_ 1 complexBSU complexBSUBase) :=
    TauCeti.subsingleton_homotopyGroup_nConnectedCover 2 complexBU complexBUBase one_ne_zero
      (by omega)
  have : Subsingleton (FundamentalGroup complexBSU complexBSUBase) :=
    HomotopyGroup.pi1EquivFundamentalGroup.symm.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup complexBSUBase

private lemma t2Space_path {X : Type} [TopologicalSpace X] [T2Space X] (x y : X) :
    T2Space (Path x y) := by
  have : T2Space C(I, X) := ⟨fun f g hfg ↦ by
    obtain ⟨t, ht⟩ : ∃ t : I, f t ≠ g t := by
      by_contra hall; push Not at hall; exact hfg (ContinuousMap.ext hall)
    obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation ht
    exact ⟨(fun h : C(I, X) ↦ h t) ⁻¹' U, (fun h : C(I, X) ↦ h t) ⁻¹' V,
      hUo.preimage (continuous_eval_const t),
      hVo.preimage (continuous_eval_const t), hfU, hgV, hUV.preimage _⟩⟩
  refine ⟨fun γ₁ γ₂ hne ↦ ?_⟩
  have hne' : γ₁.toContinuousMap ≠ γ₂.toContinuousMap := fun h ↦
    hne (Path.ext (funext fun t ↦ DFunLike.congr_fun h t))
  obtain ⟨U, V, hUo, hVo, h1, h2, hUV⟩ := t2_separation hne'
  exact ⟨Path.toContinuousMap ⁻¹' U, Path.toContinuousMap ⁻¹' V,
    hUo.preimage continuous_induced_dom, hVo.preimage continuous_induced_dom, h1, h2,
    hUV.preimage _⟩

private lemma pathConnectedSpace_loopSpace_of_subsingleton_pi1 {X : Type} [TopologicalSpace X]
    (x : X) (hSub : Subsingleton (π_ 1 X x)) : PathConnectedSpace (Ω X x) := by
  refine ⟨⟨Path.refl x⟩, fun γ₁ γ₂ ↦ ?_⟩
  have hJoin (γ : Ω X x) : Joined (Path.refl x) γ := by
    let e := GenLoop.homeomorphOfUnique (Fin 1) (X := X) (x := x)
    have hEq : (⟦e.symm (Path.refl x)⟧ : π_ 1 X x) = ⟦e.symm γ⟧ := hSub.elim _ _
    have hJ := (GenLoop.homotopic_iff_joined.1 (Quotient.exact hEq)).map e.continuous
    simpa using hJ
  exact (hJoin γ₁).symm.trans (hJoin γ₂)

private def changeOfFrameMat {n N : ℕ} (f g : finiteOrthonormalFrame ℂ n N) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ inner ℂ (WithLp.toLp 2 (g.1 j) : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 (f.1 i))

private lemma continuous_changeOfFrameMat {n N : ℕ} :
    Continuous (fun p : finiteOrthonormalFrame ℂ n N × finiteOrthonormalFrame ℂ n N ↦
      changeOfFrameMat p.1 p.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Continuous.inner
      ((PiLp.continuous_toLp 2 _).comp ((continuous_apply j).comp
        (continuous_subtype_val.comp continuous_snd)))
      ((PiLp.continuous_toLp 2 _).comp ((continuous_apply i).comp
        (continuous_subtype_val.comp continuous_fst)))

private lemma changeOfFrameMat_smul {n N : ℕ} (A : unitaryGroup (Fin n) ℂ)
    (f g : finiteOrthonormalFrame ℂ n N) :
    changeOfFrameMat (A • f) g = A.1 * changeOfFrameMat f g := by
  ext i j
  simp only [changeOfFrameMat, Matrix.mul_apply, finiteOrthonormalFrame.coe_smul,
    WithLp.toLp_sum, WithLp.toLp_smul, inner_sum, inner_smul_right]

private lemma continuous_sum_fin {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {g : ι → X → ℂ} (hg : ∀ i, Continuous (g i)) : Continuous fun x ↦ ∑ i : ι, g i x := by
  classical
  have hS : ∀ s : Finset ι, Continuous fun x ↦ ∑ i ∈ s, g i x := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact continuous_add.comp ((hg a).prodMk ih)
  exact hS Finset.univ

private lemma continuous_unitary_smul_frame' {n N : ℕ} :
    Continuous fun p : unitaryGroup (Fin n) ℂ × finiteOrthonormalFrame ℂ n N ↦ p.1 • p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun j ↦ continuous_pi fun k ↦ ?_) _
  have hF : Continuous fun p : unitaryGroup (Fin n) ℂ × finiteOrthonormalFrame ℂ n N ↦ p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hS : Continuous fun p : unitaryGroup (Fin n) ℂ × finiteOrthonormalFrame ℂ n N ↦ p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact continuous_sum_fin fun i ↦
    continuous_smul.comp
      (((continuous_apply i).comp ((continuous_apply j).comp hF)).prodMk
        ((continuous_apply k).comp ((continuous_apply i).comp hS)))

private lemma changeOfFrameMat_mem_unitary_of_same_span {n N : ℕ}
    {f g : finiteOrthonormalFrame ℂ n N}
    (h : frameSpan f.toFullRankFrame = frameSpan g.toFullRankFrame) :
    changeOfFrameMat f g ∈ unitaryGroup (Fin n) ℂ := by
  obtain ⟨A, hA⟩ := frameSpan_toFullRankFrame_eq_iff.mp h.symm
  have hId : changeOfFrameMat g g = 1 := Matrix.ext fun i j ↦ by
    change inner ℂ (WithLp.toLp 2 (g.1 j) : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 (g.1 i)) = _
    simp only [orthonormal_iff_ite.mp g.2 j i, Matrix.one_apply, eq_comm]
  rw [← hA, changeOfFrameMat_smul, hId, Matrix.mul_one]
  exact A.2

private def grassmannFiberEquivUnitary (N : ℕ) :
    unitaryGroup (Fin N) ℂ ≃ₜ
      (TopCat.ofHom ⟨grassmannProj N N, continuous_grassmannProj N N⟩ :
        TopCat.of (finiteOrthonormalFrame ℂ N (N + N)) ⟶
          TopCat.of (finiteGrassmannian ℂ N (N + N))).fiber (grassmannBase N N) :=
  let s₀ := standard ℂ (Nat.le_add_right N N)
  have hId : changeOfFrameMat s₀ s₀ = 1 := Matrix.ext fun i j ↦ by
    change inner ℂ (WithLp.toLp 2 (s₀.1 j) : EuclideanSpace ℂ (Fin (N + N)))
      (WithLp.toLp 2 (s₀.1 i)) = _
    simp only [orthonormal_iff_ite.mp s₀.2 j i, Matrix.one_apply, eq_comm]
  { toFun := fun A ↦ ⟨A • s₀, Set.mem_singleton_iff.mpr (frameSpan_toFullRankFrame_smul A s₀)⟩
    invFun := fun f ↦ ⟨changeOfFrameMat f.1 s₀,
      changeOfFrameMat_mem_unitary_of_same_span (Set.mem_singleton_iff.mp f.2)⟩
    left_inv := fun A ↦ Subtype.ext <| by
      change changeOfFrameMat (A • s₀) s₀ = A.1
      rw [changeOfFrameMat_smul, hId, Matrix.mul_one]
    right_inv := fun f ↦ Subtype.ext <| by
      obtain ⟨A, hA⟩ := frameSpan_toFullRankFrame_eq_iff.mp (Set.mem_singleton_iff.mp f.2).symm
      have hEq : (⟨changeOfFrameMat f.1 s₀,
          changeOfFrameMat_mem_unitary_of_same_span (Set.mem_singleton_iff.mp f.2)⟩ :
          unitaryGroup (Fin N) ℂ) = A := Subtype.ext <| by
        change changeOfFrameMat f.1 s₀ = A.1
        rw [← hA, changeOfFrameMat_smul, hId, Matrix.mul_one]
      change (⟨changeOfFrameMat f.1 s₀,
        changeOfFrameMat_mem_unitary_of_same_span (Set.mem_singleton_iff.mp f.2)⟩ :
        unitaryGroup (Fin N) ℂ) • s₀ = f.1
      dsimp only at hA; rw [hEq, hA]
    continuous_toFun := Continuous.subtype_mk
      (continuous_unitary_smul_frame'.comp (continuous_id.prodMk continuous_const)) _
    continuous_invFun := Continuous.subtype_mk
      (continuous_changeOfFrameMat.comp (continuous_subtype_val.prodMk continuous_const)) _ }

private def buStageTwoMulHomeo (N : ℕ) : finiteGrassmannian ℂ N (N + N) ≃ₜ buStage N where
  toFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul N))).toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul N))).injective
  invFun := finiteGrassmannian.map
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul N))).symm.toLinearMap
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr (two_mul N))).symm.injective
  left_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  right_inv V := Subtype.ext <| by
    rw [finiteGrassmannian.coe_map, finiteGrassmannian.coe_map, ← Submodule.map_comp]
    convert Submodule.map_id V.1
    ext v i; simp [LinearEquiv.funCongrLeft]
  continuous_toFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)
  continuous_invFun := finiteGrassmannian.continuous_map _ _
    (LinearMap.continuous_of_finiteDimensional _)

private lemma buStageToComplexBU_base (N : ℕ) :
    buStageToComplexBU N (buStageBase N) = complexBUBase := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hEq : buStageToComplexBU (N + 1) (buStep N (buStageBase N)) =
        buStageToComplexBU N (buStageBase N) :=
      Quotient.sound ⟨N + 1, le_rfl, Nat.le_succ N, by
        simp only [seqTrans_refl, seqTrans_succ buStep le_rfl]⟩
    rw [← buStep_base N, hEq, ih]

private lemma unitaryGroupCongrHomeomorph_su {a b : ℕ} (h : a = b)
    (A : specialUnitaryGroup (Fin a) ℂ) :
    unitaryGroupCongrHomeomorph h ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩ =
      ⟨(suCongrHomeomorph h A).1,
        (Matrix.mem_specialUnitaryGroup_iff.1 (suCongrHomeomorph h A).2).1⟩ := by
  subst h; rfl

private lemma suCongrHomeomorph_one {a b : ℕ} (h : a = b) :
    suCongrHomeomorph h 1 = 1 := by
  subst h; rfl

/-- **Homology Rank Bound for `Ω complexBU`**: for every field `K` and degree `m`,
`H_m(Ω complexBU; K)` is finite-dimensional with `dim_K H_m(Ω complexBU; K) ≤ qOdd m`
(`\label{thm:sct-lbb-omega-bu}`). -/
theorem finite_and_finrank_singularHomology_loopComplexBU (K : Type) [Field K] (m : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) m).obj
        (ModuleCat.of K K)).obj (TopCat.of (Ω complexBU complexBUBase))) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) m).obj
          (ModuleCat.of K K)).obj (TopCat.of (Ω complexBU complexBUBase))) ≤ qOdd m := by
  let N : ℕ := m + 1
  let B : TopCat.{0} := TopCat.of (finiteGrassmannian ℂ N (N + N))
  let b₀ : B := grassmannBase N N
  let V : TopCat.{0} := TopCat.of (finiteOrthonormalFrame ℂ N (N + N))
  let s₀ : V := standard ℂ (Nat.le_add_right N N)
  let pG : V ⟶ B := TopCat.ofHom ⟨grassmannProj N N, continuous_grassmannProj N N⟩
  have hpG : TauCeti.TopCat.serreFibrations pG := grassmannProj_mem_serreFibrations N N
  let P : TopCat.{0} := TopCat.of (MappingPathFiber (ContinuousMap.id B) b₀)
  let pL : P ⟶ B := TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id B) b₀)
  have hpL : TauCeti.TopCat.serreFibrations pL :=
    (MappingPathFiber.isHurewiczFibration_proj.{0} (ContinuousMap.id B) b₀).mem_serreFibrations
  let pb₀ : P := ⟨(b₀, ContinuousMap.const I b₀), rfl, rfl⟩
  let Q₁ : TopCat.{0} := TopCat.of { q : P × V // pL q.1 = pG q.2 }
  let Q₂ : TopCat.{0} := TopCat.of { q : V × P // pG q.1 = pL q.2 }
  have hpLb : pL pb₀ = b₀ := MappingPathFiber.proj_apply _ _ pb₀
  have hWhe1 : (pG.pullbackFiberι pL hpLb).hom.IsWeakHomotopyEquivalence :=
    TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackFiberι hpG pL hpLb
  let eSwap : Q₁ ≃ₜ Q₂ :=
    { toFun := fun q ↦ ⟨(q.1.2, q.1.1), q.2.symm⟩
      invFun := fun q ↦ ⟨(q.1.2, q.1.1), q.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.snd).prodMk continuous_subtype_val.fst).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.snd).prodMk continuous_subtype_val.fst).subtype_mk _ }
  have hConn2 : ((TopCat.pullbackFst pG pL).fiberι s₀).hom.IsNConnected (2 * N) :=
    TauCeti.TopCat.isNConnected_fiberι_of_mem_serreFibrations
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hpL pG) fun k hk ↦
        subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right N N) s₀
  let fBU : C(B, complexBU) :=
    (buStageToComplexBU N).hom.comp (buStageTwoMulHomeo N : C(B, buStage N))
  have hfBU_base : fBU b₀ = complexBUBase := buStageToComplexBU_base N
  have hfBU_conn : fBU.IsNConnected (2 * N + 1) :=
    ((buStageTwoMulHomeo N).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_comp_iff').2
      (isNConnected_buStageToComplexBU (n := N) (by omega))
  have hLoopConn : (fBU.loopMap hfBU_base).IsNConnected (2 * N) := hfBU_conn.loopMap hfBU_base
  let eUN := ((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).mapIso
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := pG.fiber b₀) (grassmannFiberEquivUnitary N))
  have _ := hWhe1.isIso_singularHomologyMap (ModuleCat.of K K) m
  let eQ1 := asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
    (pG.pullbackFiberι pL hpLb))
  let eQ12 := ((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).mapIso
    (TopCat.isoOfHomeo (X := Q₁) (Y := Q₂) eSwap)
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
      ((TopCat.pullbackFst pG pL).fiberι s₀)) := hConn2.isIso_singularHomologyMap K (by omega)
  let eF2 := asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
    ((TopCat.pullbackFst pG pL).fiberι s₀))
  let eFPb := ((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).mapIso
    (pL.fiberPullbackFstIso pG s₀)
  let eLoopB := ((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).mapIso
    (TopCat.isoOfHomeo (X := pL.fiber b₀) (Y := TopCat.of _)
      (MappingPathFiber.projFiberHomeomorphPath (ContinuousMap.id B) b₀ b₀))
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
      (TopCat.ofHom (fBU.loopMap hfBU_base))) := hLoopConn.isIso_singularHomologyMap K (by omega)
  let eLoopBU := asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
    (TopCat.ofHom (fBU.loopMap hfBU_base)))
  let eAll := eUN ≪≫ eQ1 ≪≫ eQ12 ≪≫ eF2.symm ≪≫ eFPb ≪≫ eLoopB ≪≫ eLoopBU
  obtain ⟨hfinU, hleU⟩ := finite_and_finrank_singularHomology_unitaryGroup N K m
  refine ⟨Module.Finite.equiv eAll.toLinearEquiv, ?_⟩
  rw [← eAll.toLinearEquiv.finrank_eq]
  exact hleU.trans (qOddStage_eq_qOdd (by omega)).le

/-- **Homology Rank Bound for `Ω complexBSU`**: for every field `K` and degree `m`,
`H_m(Ω complexBSU; K)` is finite-dimensional with `dim_K H_m(Ω complexBSU; K) ≤ qOddGe3 m`
(`\label{thm:sct-lbb-omega-bsu}`). -/
theorem finite_and_finrank_singularHomology_loopComplexBSU (K : Type) [Field K] (m : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) m).obj
        (ModuleCat.of K K)).obj (TopCat.of (Ω complexBSU complexBSUBase))) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) m).obj
          (ModuleCat.of K K)).obj (TopCat.of (Ω complexBSU complexBSUBase))) ≤ qOddGe3 m := by
  let N : ℕ := m + 1
  have hN1 : 1 ≤ N := by omega
  let B : TopCat.{0} := TopCat.of (finiteGrassmannian ℂ N (N + N))
  let b₀ : B := grassmannBase N N
  let V : TopCat.{0} := TopCat.of (finiteOrthonormalFrame ℂ N (N + N))
  let s₀ : V := standard ℂ (Nat.le_add_right N N)
  let pG : V ⟶ B := TopCat.ofHom ⟨grassmannProj N N, continuous_grassmannProj N N⟩
  have hpG : TauCeti.TopCat.serreFibrations pG := grassmannProj_mem_serreFibrations N N
  let P : TopCat.{0} := TopCat.of (MappingPathFiber (ContinuousMap.id B) b₀)
  let pL : P ⟶ B := TopCat.ofHom (MappingPathFiber.proj (ContinuousMap.id B) b₀)
  have hpL : TauCeti.TopCat.serreFibrations pL :=
    (MappingPathFiber.isHurewiczFibration_proj.{0} (ContinuousMap.id B) b₀).mem_serreFibrations
  let pb₀ : P := ⟨(b₀, ContinuousMap.const I b₀), rfl, rfl⟩
  let Q₁ : TopCat.{0} := TopCat.of { q : P × V // pL q.1 = pG q.2 }
  let Q₂ : TopCat.{0} := TopCat.of { q : V × P // pG q.1 = pL q.2 }
  have : T2Space C(I, B) := ⟨fun f g hfg ↦ by
    obtain ⟨t, ht⟩ : ∃ t : I, f t ≠ g t := by
      by_contra hall; push Not at hall; exact hfg (ContinuousMap.ext hall)
    obtain ⟨U, V', hUo, hVo, hfU, hgV, hUV⟩ := t2_separation ht
    exact ⟨(fun h : C(I, B) ↦ h t) ⁻¹' U, (fun h : C(I, B) ↦ h t) ⁻¹' V',
      hUo.preimage (continuous_eval_const t),
      hVo.preimage (continuous_eval_const t), hfU, hgV, hUV.preimage _⟩⟩
  have : T2Space P := inferInstance
  have : T2Space Q₁ := inferInstance
  have : T2Space Q₂ := inferInstance
  have : T2Space (Ω B b₀) := t2Space_path b₀ b₀
  have : T2Space (Ω complexBU complexBUBase) := t2Space_path complexBUBase complexBUBase
  have : T2Space (Ω complexBSU complexBSUBase) := t2Space_path complexBSUBase complexBSUBase
  have : PathConnectedSpace (unitaryGroup (Fin N) ℂ) := pathConnectedSpace_unitaryGroup_complex N
  have : SimplyConnectedSpace (specialUnitaryGroup (Fin N) ℂ) :=
    simplyConnectedSpace_specialUnitaryGroup N
  have : PathConnectedSpace (specialUnitaryGroup (Fin N) ℂ) := inferInstance
  have hpLb : pL pb₀ = b₀ := MappingPathFiber.proj_apply _ _ pb₀
  have hWhe1 : (pG.pullbackFiberι pL hpLb).hom.IsWeakHomotopyEquivalence :=
    TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackFiberι hpG pL hpLb
  let eFibU := grassmannFiberEquivUnitary N
  let fUQ1 : TopCat.of (unitaryGroup (Fin N) ℂ) ⟶ Q₁ :=
    TopCat.ofHom (eFibU : C(unitaryGroup (Fin N) ℂ, pG.fiber b₀)) ≫
      pG.pullbackFiberι pL hpLb
  have hfUQ1 : fUQ1.hom.IsWeakHomotopyEquivalence :=
    hWhe1.comp eFibU.toHomotopyEquiv.isWeakHomotopyEquivalence
  have : PathConnectedSpace Q₁ := by
    refine ⟨⟨fUQ1 1⟩, fun a b ↦ ?_⟩
    obtain ⟨a', ha'⟩ := hfUQ1.exists_joined a
    obtain ⟨b', hb'⟩ := hfUQ1.exists_joined b
    exact ha'.symm.trans (((PathConnectedSpace.joined a' b').map fUQ1.hom.continuous).trans hb')
  let eSwap : Q₁ ≃ₜ Q₂ :=
    { toFun := fun q ↦ ⟨(q.1.2, q.1.1), q.2.symm⟩
      invFun := fun q ↦ ⟨(q.1.2, q.1.1), q.2.symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.snd).prodMk continuous_subtype_val.fst).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.snd).prodMk continuous_subtype_val.fst).subtype_mk _ }
  have : PathConnectedSpace Q₂ := eSwap.surjective.pathConnectedSpace eSwap.continuous
  have hSubB1 : Subsingleton (π_ 1 B b₀) :=
    (subsingleton_pi0_and_pi1_grassmann (n := N) (q := N) hN1).2
  have hSubBU1 : Subsingleton (π_ 1 complexBU complexBUBase) := subsingleton_pi1_complexBU
  have hSubBSU1 : Subsingleton (π_ 1 complexBSU complexBSUBase) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
  have : PathConnectedSpace (Ω B b₀) := pathConnectedSpace_loopSpace_of_subsingleton_pi1 b₀ hSubB1
  have : PathConnectedSpace (Ω complexBU complexBUBase) :=
    pathConnectedSpace_loopSpace_of_subsingleton_pi1 complexBUBase hSubBU1
  have : PathConnectedSpace (Ω complexBSU complexBSUBase) :=
    pathConnectedSpace_loopSpace_of_subsingleton_pi1 complexBSUBase hSubBSU1
  -- Step A: `SU(N) ↪ U(N)` is bijective on `π_k` for `k ≥ 2`, giving `SU(N) ≃_w U(N)⟨1⟩`.
  let inclSU : TopCat.of (specialUnitaryGroup (Fin N) ℂ) ⟶ TopCat.of (unitaryGroup (Fin N) ℂ) :=
    TopCat.ofHom ⟨fun A ↦ ⟨A.1, (Matrix.mem_specialUnitaryGroup_iff.1 A.2).1⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hInclSUBij : ∀ k : ℕ, 1 < k →
      Function.Bijective (HomotopyGroup.map (N := Fin k) inclSU.hom
        (rfl : inclSU (1 : specialUnitaryGroup (Fin N) ℂ) = 1)) := by
    intro k hk
    let eU1 : unitaryGroup (Fin N) ℂ ≃ₜ unitaryGroup (Fin (1 + m)) ℂ :=
      unitaryGroupCongrHomeomorph (show N = 1 + m by omega)
    let eSU1 : specialUnitaryGroup (Fin N) ℂ ≃ₜ specialUnitaryGroup (Fin (1 + m)) ℂ :=
      suCongrHomeomorph (show N = 1 + m by omega)
    let eSplit := eU1.trans (unitaryHomeomorphSpecialUnitaryProdCircle m)
    have hcomm : ∀ A : specialUnitaryGroup (Fin N) ℂ,
        eSplit (inclSU A) = (eSU1 A, 1) := fun A ↦ by
      have hUeq : eU1 (inclSU A) =
          ⟨(eSU1 A).1, (Matrix.mem_specialUnitaryGroup_iff.1 (eSU1 A).2).1⟩ :=
        unitaryGroupCongrHomeomorph_su (show N = 1 + m by omega) A
      change unitaryHomeomorphSpecialUnitaryProdCircle m (eU1 (inclSU A)) = (eSU1 A, 1)
      rw [hUeq]
      exact unitaryHomeomorphSpecialUnitaryProdCircle_su m (eSU1 A)
    let iProd : C(specialUnitaryGroup (Fin (1 + m)) ℂ,
        specialUnitaryGroup (Fin (1 + m)) ℂ × Circle) :=
      ⟨fun A ↦ (A, 1), continuous_id.prodMk continuous_const⟩
    let eSplitC : C(unitaryGroup (Fin N) ℂ,
        specialUnitaryGroup (Fin (1 + m)) ℂ × Circle) := ⟨eSplit, eSplit.continuous⟩
    let eSU1C : C(specialUnitaryGroup (Fin N) ℂ,
        specialUnitaryGroup (Fin (1 + m)) ℂ) := ⟨eSU1, eSU1.continuous⟩
    have hFact : eSplitC.comp inclSU.hom = iProd.comp eSU1C :=
      ContinuousMap.ext hcomm
    have hSU1Base : eSU1C 1 = 1 := suCongrHomeomorph_one (show N = 1 + m by omega)
    have hSplit1 : eSplitC (1 : unitaryGroup (Fin N) ℂ) =
        ((1 : specialUnitaryGroup (Fin (1 + m)) ℂ), (1 : Circle)) := by
      change eSplit (inclSU 1) = (1, 1)
      exact (hcomm 1).trans (Prod.ext hSU1Base rfl)
    have hE1 : Function.Bijective (HomotopyGroup.map (N := Fin k) eSplitC hSplit1) :=
      (HomotopyGroup.bijective_map_congr (ContinuousMap.ext fun _ ↦ rfl) rfl hSplit1).1
        (eSplit.toHomotopyEquiv.isWeakHomotopyEquivalence.bijective k 1)
    have hE2 : Function.Bijective (HomotopyGroup.map (N := Fin k) eSU1C hSU1Base) :=
      (HomotopyGroup.bijective_map_congr (ContinuousMap.ext fun _ ↦ rfl) rfl hSU1Base).1
        (eSU1.toHomotopyEquiv.isWeakHomotopyEquivalence.bijective k 1)
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have : Subsingleton (HomotopyGroup (Fin k) Circle (1 : Circle)) :=
      Circle.subsingleton_homotopyGroup (N := Fin k) (1 : Circle)
    have hProd : Function.Bijective
        (HomotopyGroup.map (N := Fin k) (x := (1 : specialUnitaryGroup (Fin (1 + m)) ℂ)) iProd
          rfl) := by
      let eP := HomotopyGroup.prodMulEquiv (N := Fin k) (1 : specialUnitaryGroup (Fin (1 + m)) ℂ)
        (1 : Circle)
      have hcompP : eP ∘
            HomotopyGroup.map (N := Fin k) (x := (1 : specialUnitaryGroup (Fin (1 + m)) ℂ)) iProd
              rfl =
          fun a ↦ (a, 1) := funext fun a ↦ by
        simp only [Function.comp_apply, eP, HomotopyGroup.prodMulEquiv_apply,
          HomotopyGroup.prodEquiv_apply]
        refine Prod.ext ?_ (Subsingleton.elim _ _)
        rw [HomotopyGroup.map_comp_apply]
        exact (HomotopyGroup.map_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ a).trans
          (HomotopyGroup.map_id_apply a)
      have hbi : Function.Bijective (fun a : π_ k (specialUnitaryGroup (Fin (1 + m)) ℂ) 1 ↦
          (a, (1 : π_ k Circle 1))) :=
        ⟨fun a b h ↦ congrArg Prod.fst h, fun p ↦ ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
      exact (Function.Bijective.of_comp_iff' eP.bijective _).1 (hcompP.symm ▸ hbi)
    have hcomp : Function.Bijective (HomotopyGroup.map (N := Fin k) eSplitC hSplit1 ∘
        HomotopyGroup.map (N := Fin k) (x := (1 : specialUnitaryGroup (Fin N) ℂ)) inclSU.hom
          rfl) := by
      have hEqMap : HomotopyGroup.map (N := Fin k) eSplitC hSplit1 ∘
            HomotopyGroup.map (N := Fin k) (x := (1 : specialUnitaryGroup (Fin N) ℂ)) inclSU.hom
              rfl =
          HomotopyGroup.map (N := Fin k)
              (x := (1 : specialUnitaryGroup (Fin (1 + m)) ℂ)) iProd rfl ∘
            HomotopyGroup.map (N := Fin k) eSU1C hSU1Base := by
        rw [HomotopyGroup.map_comp_map, HomotopyGroup.map_comp_map]
        exact funext fun a ↦ HomotopyGroup.map_congr hFact _ _ a
      rw [hEqMap]; exact hProd.comp hE2
    exact (Function.Bijective.of_comp_iff' hE1 _).1 hcomp
  obtain ⟨gSU, -, -, -, hgSU_whe⟩ :=
    exists_nConnectedCoverMap 1 (1 : specialUnitaryGroup (Fin N) ℂ) (1 : unitaryGroup (Fin N) ℂ)
      inclSU rfl
  have hSU_cov_whe : (nConnectedCoverProj 1 (TopCat.of (specialUnitaryGroup (Fin N) ℂ))
      (1 : specialUnitaryGroup (Fin N) ℂ)).hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_nConnectedCoverProj_of_subsingleton 1 _ fun k hk ↦ by
      rcases k with _ | _ | k
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1 inferInstance
      · exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
      · omega
  -- Step B: lift the zig-zag `U(N) → Q₁ ≃ Q₂ ← Ω B → Ω BU` to `1`-connected covers.
  obtain ⟨g1, -, -, -, hg1_whe⟩ := exists_nConnectedCoverMap 1 (1 : unitaryGroup (Fin N) ℂ)
    (fUQ1 1) fUQ1 rfl
  have hg1 : g1.hom.IsWeakHomotopyEquivalence := hg1_whe fun k _ ↦ hfUQ1.bijective k 1
  let eLoopHomeo : pL.fiber b₀ ≃ₜ Ω B b₀ :=
    (Homeomorph.setCongr rfl).trans
      (MappingPathFiber.projFiberHomeomorphPath (ContinuousMap.id B) b₀ b₀)
  let fLoopQ2 : TopCat.of (Ω B b₀) ⟶ Q₂ :=
    TopCat.ofHom (eLoopHomeo.symm : C(Ω B b₀, pL.fiber b₀)) ≫
      (pL.fiberPullbackFstIso pG s₀).inv ≫ (TopCat.pullbackFst pG pL).fiberι s₀
  have hConn2 : ((TopCat.pullbackFst pG pL).fiberι s₀).hom.IsNConnected (2 * N) :=
    TauCeti.TopCat.isNConnected_fiberι_of_mem_serreFibrations
      (TauCeti.TopCat.mem_serreFibrations_pullbackFst hpL pG) fun k hk ↦
        subsingleton_homotopyGroup_complexStiefel (by simp; omega) (Nat.le_add_right N N) s₀
  have hWhePb : ((pL.fiberPullbackFstIso pG s₀).inv).hom.IsWeakHomotopyEquivalence :=
    (TopCat.homeoOfIso
      (pL.fiberPullbackFstIso pG s₀).symm).toHomotopyEquiv.isWeakHomotopyEquivalence
  have hWheLoop : (eLoopHomeo.symm : C(Ω B b₀, pL.fiber b₀)).IsWeakHomotopyEquivalence :=
    eLoopHomeo.symm.toHomotopyEquiv.isWeakHomotopyEquivalence
  have hfLoopQ2_conn : fLoopQ2.hom.IsNConnected (2 * N) := by
    have h1 : (((TopCat.pullbackFst pG pL).fiberι s₀).hom.comp
        ((pL.fiberPullbackFstIso pG s₀).inv).hom).IsNConnected (2 * N) :=
      (hWhePb.isNConnected_comp_iff').2 hConn2
    exact (hWheLoop.isNConnected_comp_iff').2 h1
  let fLoopQ1 : TopCat.of (Ω B b₀) ⟶ Q₁ := fLoopQ2 ≫ TopCat.ofHom (eSwap.symm : C(Q₂, Q₁))
  have hfLoopQ1_conn : fLoopQ1.hom.IsNConnected (2 * N) :=
    (eSwap.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_comp_iff).2 hfLoopQ2_conn
  obtain ⟨g2, -, -, hg2_conn, -⟩ := exists_nConnectedCoverMap 1 (Path.refl b₀)
    (fLoopQ1 (Path.refl b₀)) fLoopQ1 rfl
  let fBU : C(B, complexBU) :=
    (buStageToComplexBU N).hom.comp (buStageTwoMulHomeo N : C(B, buStage N))
  have hfBU_base : fBU b₀ = complexBUBase := buStageToComplexBU_base N
  have hLoopConn : (fBU.loopMap hfBU_base).IsNConnected (2 * N) :=
    (((buStageTwoMulHomeo N).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_comp_iff').2
      (isNConnected_buStageToComplexBU (n := N) hN1)).loopMap hfBU_base
  obtain ⟨g3, -, -, hg3_conn, -⟩ := exists_nConnectedCoverMap 1 (Path.refl b₀)
    (Path.refl complexBUBase) (TopCat.ofHom (fBU.loopMap hfBU_base)) (fBU.loopMap_refl hfBU_base)
  -- Step C: `Ω(BSU) → Ω(BU)` is bijective on `π_k` for `k ≥ 2` and `Ω(BSU)` is `1`-connected.
  have hProjBase : complexBSUProj complexBSUBase = complexBUBase :=
    nConnectedCoverProj_nConnectedCoverBasepoint 2 complexBU complexBUBase
  let fLoopBSU : TopCat.of (Ω complexBSU complexBSUBase) ⟶ TopCat.of (Ω complexBU complexBUBase) :=
    TopCat.ofHom (complexBSUProj.hom.loopMap hProjBase)
  have hfLoopBSU_bij : ∀ k : ℕ, 1 < k →
      Function.Bijective (HomotopyGroup.map (N := Fin k) fLoopBSU.hom
        (complexBSUProj.hom.loopMap_refl hProjBase)) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hbij := bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase
      complexBSUBase hProjBase (k := j + 2) (by omega)
    let eS := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBSU) (x := complexBSUBase) j
    let eT := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBU) (x := complexBUBase) j
    have hcomm : eT ∘ HomotopyGroup.map (N := Fin (j + 1)) fLoopBSU.hom
          (complexBSUProj.hom.loopMap_refl hProjBase) =
        HomotopyGroup.map (N := Fin (j + 2)) complexBSUProj.hom hProjBase ∘ eS :=
      funext fun a ↦ complexBSUProj.hom.pathLoopSpaceMulEquiv_map hProjBase
        (complexBSUProj.hom.loopMap hProjBase) (complexBSUProj.hom.loopMap_apply hProjBase) j a
    exact (Function.Bijective.of_comp_iff' eT.bijective _).1 (hcomm.symm ▸ hbij.comp eS.bijective)
  obtain ⟨gBSU, -, -, -, hgBSU_whe⟩ := exists_nConnectedCoverMap 1 (Path.refl complexBSUBase)
    (Path.refl complexBUBase) fLoopBSU (complexBSUProj.hom.loopMap_refl hProjBase)
  have hBSU_cov_whe : (nConnectedCoverProj 1 (TopCat.of (Ω complexBSU complexBSUBase))
      (Path.refl complexBSUBase)).hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_nConnectedCoverProj_of_subsingleton 1 _ fun k hk ↦ by
      rcases k with _ | _ | k
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1 inferInstance
      · let e1 := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBSU) (x := complexBSUBase) 0
        have : Subsingleton (π_ 2 complexBSU complexBSUBase) :=
          subsingleton_homotopyGroup_nConnectedCover 2 complexBU complexBUBase (by omega) le_rfl
        exact e1.toEquiv.subsingleton
      · omega
  have hBP : (𝟙 Q₁) (fLoopQ1 (Path.refl b₀)) = fUQ1 1 := by
    apply Subtype.ext
    have hR : (fUQ1 1 : P × V) = (pb₀, s₀) := by
      change (pG.pullbackFiberι pL hpLb (eFibU 1) : P × V) = (pb₀, s₀)
      rw [TopCat.Hom.coe_pullbackFiberι_apply]
      exact Prod.ext rfl (one_smul _ _)
    have hL : (fLoopQ1 (Path.refl b₀) : P × V) = (pb₀, s₀) := by
      let y0 : pL.fiber (pG s₀) := eLoopHomeo.symm (Path.refl b₀)
      have h1 : (fLoopQ2 (Path.refl b₀) : V × P) = (s₀, pb₀) := by
        have hstep1 : (fLoopQ2 (Path.refl b₀) : V × P) =
            (((pL.fiberPullbackFstIso pG s₀).inv y0).1 : V × P) :=
          congrArg Subtype.val (TopCat.Hom.fiberι_apply (TopCat.pullbackFst pG pL) s₀
            ((pL.fiberPullbackFstIso pG s₀).inv y0))
        have hstep2 : (((pL.fiberPullbackFstIso pG s₀).inv y0).1 : V × P) = (s₀, y0.1) :=
          congrArg Subtype.val (TopCat.Hom.fiberPullbackFstIso_inv_apply_coe pL pG s₀ y0)
        have hstep3 : y0.1 = pb₀ :=
          Subtype.ext (MappingPathFiber.projFiberHomeomorphPath_symm_val_val _ _ _ _)
        rw [hstep1, hstep2, hstep3]
      exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
    exact hL.trans hR.symm
  obtain ⟨gBP, -, -, -, hgBP_whe⟩ := exists_nConnectedCoverMap 1 (fLoopQ1 (Path.refl b₀)) (fUQ1 1)
    (𝟙 Q₁) hBP
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
      (nConnectedCoverProj 1 (TopCat.of (specialUnitaryGroup (Fin N) ℂ))
        (1 : specialUnitaryGroup (Fin N) ℂ))) := hSU_cov_whe.isIso_singularHomologyMap _ m
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map gSU) :=
    (hgSU_whe hInclSUBij).isIso_singularHomologyMap _ m
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map g1) :=
    hg1.isIso_singularHomologyMap _ m
  have hgBP : gBP.hom.IsWeakHomotopyEquivalence :=
    hgBP_whe fun k _ ↦ (HomotopyGroup.bijective_map_congr rfl rfl _).1
      ((ContinuousMap.HomotopyEquiv.refl Q₁).isWeakHomotopyEquivalence.bijective k _)
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map gBP) :=
    hgBP.isIso_singularHomologyMap _ m
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map g2) :=
    (hg2_conn (2 * N) hfLoopQ1_conn).isIso_singularHomologyMap K (by omega)
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map g3) :=
    (hg3_conn (2 * N) hLoopConn).isIso_singularHomologyMap K (by omega)
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj
      (ModuleCat.of K K)).map gBSU) :=
    (hgBSU_whe hfLoopBSU_bij).isIso_singularHomologyMap _ m
  have _ : IsIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
      (nConnectedCoverProj 1 (TopCat.of (Ω complexBSU complexBSUBase))
        (Path.refl complexBSUBase))) := hBSU_cov_whe.isIso_singularHomologyMap _ m
  let eAll :=
    (asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
      (nConnectedCoverProj 1 (TopCat.of (specialUnitaryGroup (Fin N) ℂ))
        (1 : specialUnitaryGroup (Fin N) ℂ)))).symm ≪≫
    asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map gSU) ≪≫
    asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map g1) ≪≫
    (asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map gBP)).symm
      ≪≫
    (asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map g2)).symm ≪≫
    asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map g3) ≪≫
    (asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map gBSU)).symm
      ≪≫
    asIso (((singularHomologyFunctor (ModuleCat.{0} K) m).obj (ModuleCat.of K K)).map
      (nConnectedCoverProj 1 (TopCat.of (Ω complexBSU complexBSUBase))
        (Path.refl complexBSUBase)))
  obtain ⟨hfinSU, hleSU⟩ := finite_and_finrank_singularHomology_specialUnitaryGroup hN1 K m
  refine ⟨Module.Finite.equiv eAll.toLinearEquiv, ?_⟩
  rw [← eAll.toLinearEquiv.finrank_eq]
  exact hleSU.trans (qOddGe3Stage_eq_qOddGe3 (by omega)).le

end LoopBuAndBsu

/-! ### Section 3: Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `LoopBuBetti`:
1. `dim_ℚ H_1(Ω complexBSU; ℚ) = 0`, `dim_ℚ H_2(Ω complexBSU; ℚ) = 0`,
   `dim_ℚ H_3(Ω complexBSU; ℚ) ≤ 1`, and `dim_ℚ H_1(Ω complexBU; ℚ) ≤ 1`.
2. Sharpness: `qOddGe3 1 = 0 < 1 = qOdd 1` (`2`-connected cover kills the `π_1(Ω BU) ≅ ℤ`
   generator). (`\label{prop:sct-lbb-ground}`) -/
theorem ground_and_sharpness_loopBuBetti :
    Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (Ω complexBSU complexBSUBase))) = 0 ∧
      Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (Ω complexBSU complexBSUBase))) = 0 ∧
      Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 3).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (Ω complexBSU complexBSUBase))) ≤ 1 ∧
      Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (Ω complexBU complexBUBase))) ≤ 1 ∧
      qOddGe3 1 < qOdd 1 := by
  have hq1 : qOdd 1 = 1 := qOdd_one
  have hqg1 : qOddGe3 1 = 0 := qOddGe3_one
  have hqg2 : qOddGe3 2 = 0 := qOddGe3_two
  have hqg3 : qOddGe3 3 = 1 := qOddGe3_three
  have hb1 := (finite_and_finrank_singularHomology_loopComplexBSU ℚ 1).2
  have hb2 := (finite_and_finrank_singularHomology_loopComplexBSU ℚ 2).2
  have hb3 := (finite_and_finrank_singularHomology_loopComplexBSU ℚ 3).2
  have hbu1 := (finite_and_finrank_singularHomology_loopComplexBU ℚ 1).2
  rw [hqg1] at hb1
  rw [hqg2] at hb2
  rw [hqg3] at hb3
  rw [hq1] at hbu1
  exact ⟨Nat.le_zero.1 hb1, Nat.le_zero.1 hb2, hb3, hbu1, by omega⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.LoopBuBetti
