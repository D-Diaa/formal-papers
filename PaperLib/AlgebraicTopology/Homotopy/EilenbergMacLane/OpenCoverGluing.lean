/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent

/-!
# Open-Cover Asphericity Gluing and Covering-Map Helpers

This module establishes basic point-set properties of covering maps, singular homology vanishing
for weakly contractible and locally path-connected spaces with trivial higher homotopy groups,
and Whitehead's open-cover asphericity gluing theorem.

## Main results

* `PaperLib.AlgebraicTopology.t2Space_of_isCoveringMap`: the total space of a covering map over a
  Hausdorff base space is Hausdorff.
* `PaperLib.AlgebraicTopology.isCoveringMap_restrictPreimage`: the restriction of a covering map to
  the preimage of any subset is a covering map.
* `PaperLib.AlgebraicTopology.isCoveringMap_piMap`: a finite dependent product of covering maps is a
  covering map.
* `PaperLib.AlgebraicTopology.isZero_singularHomology_of_subsingleton_homotopyGroup`:
  positive-degree integral singular homology vanishes for a path-connected space with trivial
  positive homotopy groups.
* `PaperLib.AlgebraicTopology.isZero_singularHomology_of_locallyPathConnectedSpace`:
  positive-degree integral singular homology vanishes for a locally path-connected space whose
  positive homotopy groups vanish at every basepoint.
* `PaperLib.AlgebraicTopology.isAspherical_of_isOpen_union`: Whitehead's open-cover asphericity
  gluing theorem — if a path-connected, locally path-connected, semilocally simply connected space
  `X` is covered by two open sets `U` and `V` such that `U`, `V`, and `U ∩ V` have trivial homotopy
  groups in degrees `≥ 2` at every point and `π₁`-injective inclusions into `X`, then `X` is
  aspherical.

All proofs use only standard Lean axioms.

## References

* J. H. C. Whitehead, *On adding relations to homotopy groups*, Ann. of Math. (2) 42 (1941),
  409--428.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 1.3 and 4.2.
-/

public section

universe u v w

open CategoryTheory Limits
open scoped Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology

/-! ### Covering-map helpers -/

/-- The total space of a covering map over a Hausdorff space is Hausdorff. -/
theorem t2Space_of_isCoveringMap {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
    {p : E → X} (hp : IsCoveringMap p) : T2Space E := by
  refine ⟨fun e₁ e₂ hne ↦ ?_⟩
  by_cases hpe : p e₁ = p e₂
  · exact hp.isSeparatedMap e₁ e₂ hpe hne
  · obtain ⟨u, v, hu, hv, he₁, he₂, huv⟩ := t2_separation hpe
    exact ⟨p ⁻¹' u, p ⁻¹' v, hu.preimage hp.continuous, hv.preimage hp.continuous,
      he₁, he₂, huv.preimage p⟩

/-- Restricting a covering map to the preimage of any subset yields a covering map. -/
theorem isCoveringMap_restrictPreimage {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) (S : Set X) :
    IsCoveringMap (fun e : p ⁻¹' S ↦ (⟨p e.1, e.2⟩ : S)) :=
  hp.restrictPreimage S

/-- A finite dependent product of covering maps is a covering map. -/
theorem isCoveringMap_piMap {ι : Type u} [Finite ι]
    {E : ι → Type v} {X : ι → Type w}
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (X i)]
    {p : ∀ i, E i → X i} (hp : ∀ i, IsCoveringMap (p i)) :
    IsCoveringMap (fun (f : ∀ i, E i) (i : ι) ↦ p i (f i)) := by
  intro x
  let P : (∀ i, E i) → (∀ i, X i) := fun f i ↦ p i (f i)
  have hcov : ∀ i, IsEvenlyCovered (p i) (x i) (p i ⁻¹' {x i}) := fun i ↦ hp i (x i)
  have _ : ∀ i, DiscreteTopology (p i ⁻¹' {x i}) := fun i ↦ (hcov i).1
  choose U hxU hU hpU H hH using fun i ↦ (hcov i).2
  have hFdisc : DiscreteTopology (∀ i, p i ⁻¹' {x i}) := Pi.discreteTopology
  let W : Set (∀ i, X i) := Set.univ.pi U
  have hxW : x ∈ W := fun i _ ↦ hxU i
  have hW : IsOpen W := isOpen_set_pi Set.finite_univ fun i _ ↦ hU i
  have hPW_eq : P ⁻¹' W = Set.univ.pi (fun i ↦ p i ⁻¹' U i) := by
    ext f
    simp [P, W]
  have hPW : IsOpen (P ⁻¹' W) := by
    rw [hPW_eq]
    exact isOpen_set_pi Set.finite_univ fun i _ ↦ hpU i
  let Φ : (P ⁻¹' W) ≃ₜ W × (∀ i, p i ⁻¹' {x i}) :=
    { toFun := fun e ↦
        (⟨fun i ↦ (H i ⟨e.1 i, e.2 i trivial⟩).1.1,
            fun i _ ↦ (H i ⟨e.1 i, e.2 i trivial⟩).1.2⟩,
          fun i ↦ (H i ⟨e.1 i, e.2 i trivial⟩).2)
      invFun := fun y ↦
        ⟨fun i ↦ ((H i).symm (⟨y.1.1 i, y.1.2 i trivial⟩, y.2 i)).1,
          fun i _ ↦ ((H i).symm (⟨y.1.1 i, y.1.2 i trivial⟩, y.2 i)).2⟩
      left_inv := fun e ↦ by
        apply Subtype.ext
        funext i
        have h := (H i).left_inv ⟨e.1 i, e.2 i trivial⟩
        exact congrArg Subtype.val h
      right_inv := fun y ↦ by
        apply Prod.ext
        · apply Subtype.ext
          funext i
          have h := (H i).right_inv (⟨y.1.1 i, y.1.2 i trivial⟩, y.2 i)
          exact congrArg (fun z ↦ z.1.1) h
        · funext i
          have h := (H i).right_inv (⟨y.1.1 i, y.1.2 i trivial⟩, y.2 i)
          exact congrArg Prod.snd h
      continuous_toFun := by
        refine Continuous.prodMk ?_ ?_
        · refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
          have h1 : Continuous (fun e : P ⁻¹' W ↦ (⟨e.1 i, e.2 i trivial⟩ : p i ⁻¹' U i)) :=
            ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
          exact continuous_subtype_val.comp (continuous_fst.comp ((H i).continuous.comp h1))
        · refine continuous_pi fun i ↦ ?_
          have h1 : Continuous (fun e : P ⁻¹' W ↦ (⟨e.1 i, e.2 i trivial⟩ : p i ⁻¹' U i)) :=
            ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
          exact continuous_snd.comp ((H i).continuous.comp h1)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        have h1 : Continuous
            (fun y : W × (∀ i, p i ⁻¹' {x i}) ↦
              ((⟨y.1.1 i, y.1.2 i trivial⟩ : U i), y.2 i)) :=
          (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
            _).prodMk ((continuous_apply i).comp continuous_snd)
        exact continuous_subtype_val.comp ((H i).symm.continuous.comp h1) }
  have hEven : IsEvenlyCovered P x (∀ i, p i ⁻¹' {x i}) :=
    ⟨hFdisc, W, hxW, hW, hPW, Φ, fun e ↦ funext fun i ↦ hH i ⟨e.1 i, e.2 i trivial⟩⟩
  exact hEven.to_isEvenlyCovered_preimage

/-! ### Singular homology vanishing for weakly contractible spaces -/

private theorem subsingleton_homotopyGroup_zero_of_pathConnectedSpace
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X) :
    Subsingleton (HomotopyGroup (Fin 0) X x₀) := by
  have : Subsingleton (ZerothHomotopy X) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound (PathConnectedSpace.joined x y)
  exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton

/-- Positive-degree integral singular homology vanishes for a path-connected space whose positive
homotopy groups are all trivial. -/
theorem isZero_singularHomology_of_subsingleton_homotopyGroup
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)
    (hπ : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x₀)) (m : ℕ) :
    CategoryTheory.Limits.IsZero
      (((TauCeti.singularChains ℤ).obj (TopCat.of X)).homology (m + 1)) := by
  have hX : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) X x₀) := by
    intro k _
    cases k with
    | zero => exact subsingleton_homotopyGroup_zero_of_pathConnectedSpace x₀
    | succ j => exact hπ j
  exact TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup
    (X := TopCat.of X) (n := m + 2) (x := x₀) hX ℤ (Nat.succ_ne_zero m) (Nat.lt_succ_self (m + 1))

private theorem zerothHomotopy_fiber_eq_pathComponent {U : Type*} [TopologicalSpace U] (u₀ : U) :
    {u : U | ZerothHomotopy.mk u = ZerothHomotopy.mk u₀} = pathComponent u₀ := by
  ext u
  change ZerothHomotopy.mk u = ZerothHomotopy.mk u₀ ↔ Joined u₀ u
  exact ⟨fun h ↦ (Quotient.exact h).symm, fun h ↦ Quotient.sound h.symm⟩

private def pathComponentSigmaHomeomorph
    (U : Type) [TopologicalSpace U] [LocallyPathConnectedSpace U] :
    (Σ c : ZerothHomotopy U, {u : U | ZerothHomotopy.mk u = c}) ≃ₜ U :=
  { toFun := fun p ↦ p.2.1
    invFun := fun u ↦ ⟨ZerothHomotopy.mk u, u, rfl⟩
    left_inv := fun ⟨c, u, hu⟩ ↦ by
      cases hu
      rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_sigma fun _ ↦ continuous_subtype_val
    continuous_invFun := by
      rw [continuous_def]
      intro W hW
      have hC_open : ∀ c : ZerothHomotopy U, IsOpen {u : U | ZerothHomotopy.mk u = c} := by
        intro c
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, ZerothHomotopy.mk u₀ = c := Quotient.exists_rep c
        subst hu₀
        rw [zerothHomotopy_fiber_eq_pathComponent]
        exact IsOpen.pathComponent u₀
      let β : ZerothHomotopy U → Type := fun c ↦ {u : U | ZerothHomotopy.mk u = c}
      have hpre :
          (fun u : U ↦ (⟨ZerothHomotopy.mk u, u, rfl⟩ : Σ c : ZerothHomotopy U, β c)) ⁻¹' W =
            ⋃ c : ZerothHomotopy U, Subtype.val '' (Sigma.mk (β := β) c ⁻¹' W) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists]
        constructor
        · intro hu
          exact ⟨ZerothHomotopy.mk u, u, rfl, hu, rfl⟩
        · rintro ⟨c, v, hv, hvW, rfl⟩
          cases hv
          exact hvW
      rw [hpre]
      exact isOpen_iUnion fun c ↦
        (hC_open c).isOpenMap_subtype_val _ (hW.preimage continuous_sigmaMk) }

/-- Positive-degree integral singular homology vanishes for a locally path-connected space whose
positive homotopy groups vanish at every point. -/
theorem isZero_singularHomology_of_locallyPathConnectedSpace
    {U : Type} [TopologicalSpace U] [LocallyPathConnectedSpace U]
    (hπ : ∀ (u : U) (n : ℕ), Subsingleton (π_ (n + 1) U u)) (m : ℕ) :
    CategoryTheory.Limits.IsZero
      (((TauCeti.singularChains ℤ).obj (TopCat.of U)).homology (m + 1)) := by
  let ι := ZerothHomotopy U
  let C : ι → Set U := fun c ↦ {u : U | ZerothHomotopy.mk u = c}
  have hC_zero : ∀ c : ι,
      IsZero (((TauCeti.singularChains ℤ).obj (TopCat.of (C c))).homology (m + 1)) := by
    intro c
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, ZerothHomotopy.mk u₀ = c := Quotient.exists_rep c
    subst hu₀
    have hEq : C (ZerothHomotopy.mk u₀) = pathComponent u₀ :=
      zerothHomotopy_fiber_eq_pathComponent u₀
    have : PathConnectedSpace (C (ZerothHomotopy.mk u₀)) := by
      rw [← isPathConnected_iff_pathConnectedSpace, hEq]
      exact isPathConnected_pathComponent
    have hsub : pathComponent u₀ ⊆ C (ZerothHomotopy.mk u₀) := hEq.symm.subset
    have hπC : ∀ n : ℕ,
        Subsingleton (π_ (n + 1) (C (ZerothHomotopy.mk u₀)) ⟨u₀, rfl⟩) := by
      intro n
      have hbij := HomotopyGroup.bijective_map_subtypeVal_of_pathComponent_subset
        (N := Fin (n + 1)) (x := (⟨u₀, rfl⟩ : C (ZerothHomotopy.mk u₀))) (x' := u₀) hsub rfl
      have : Subsingleton (π_ (n + 1) U u₀) := hπ u₀ n
      exact hbij.1.subsingleton
    exact isZero_singularHomology_of_subsingleton_homotopyGroup
      (X := C (ZerothHomotopy.mk u₀)) ⟨u₀, rfl⟩ hπC m
  let X_ : ι → TopCat.{0} := fun c ↦ TopCat.of (C c)
  let hc := TauCeti.isColimitCofanSingularHomology
    (ι := ι) (X := X_)
    (C := ModuleCat.{0} ℤ) (R := ModuleCat.of ℤ ℤ) (k := m + 1)
  have hSigmaZero :
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Σ c : ι, X_ c))) := by
    rw [IsZero.iff_id_eq_zero]
    exact hc.hom_ext fun c ↦ (hC_zero c.as).eq_of_src _ _
  let e : TopCat.of (Σ c : ι, X_ c) ≃ₜ TopCat.of U := pathComponentSigmaHomeomorph U
  let iso := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
    (ModuleCat.of ℤ ℤ)).mapIso (TopCat.isoOfHomeo e)
  exact hSigmaZero.of_iso iso.symm

/-! ### Whitehead's open-cover asphericity gluing theorem -/

private theorem subsingleton_homotopyGroup_preimage
    {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [SimplyConnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p) {W : Set X}
    (hW_asph : ∀ (w : W) (n : ℕ), Subsingleton (π_ (n + 2) W w))
    (hW_inj : ∀ w : W,
      Function.Injective (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 W w → π_ 1 X w.1))
    (e : p ⁻¹' W) (n : ℕ) : Subsingleton (π_ (n + 1) (p ⁻¹' W) e) := by
  let pW : p ⁻¹' W → W := fun y ↦ ⟨p y.1, y.2⟩
  have hpW : IsCoveringMap pW := isCoveringMap_restrictPreimage hp W
  cases n with
  | zero =>
    have hpW_inj : Function.Injective
        (HomotopyGroup.map (N := Fin 1) (⟨pW, hpW.continuous⟩ : C(p ⁻¹' W, W))
          (rfl : pW e = pW e)) :=
      HomotopyGroup.map_injective hpW
    have hcomp_inj : Function.Injective
        (HomotopyGroup.map (N := Fin 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X))
            (rfl : (pW e).1 = (pW e).1) ∘
          HomotopyGroup.map (N := Fin 1) (⟨pW, hpW.continuous⟩ : C(p ⁻¹' W, W))
            (rfl : pW e = pW e)) :=
      (hW_inj (pW e)).comp hpW_inj
    have hfac :
        (HomotopyGroup.map (N := Fin 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X))
            (rfl : (pW e).1 = (pW e).1) ∘
          HomotopyGroup.map (N := Fin 1) (⟨pW, hpW.continuous⟩ : C(p ⁻¹' W, W))
            (rfl : pW e = pW e)) =
        (HomotopyGroup.map (N := Fin 1) (⟨p, hp.continuous⟩ : C(E, X))
            (rfl : p e.1 = p e.1) ∘
          HomotopyGroup.map (N := Fin 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' W, E))
            (rfl : e.1 = e.1)) := by
      rw [HomotopyGroup.map_comp_map, HomotopyGroup.map_comp_map]
      rfl
    rw [hfac] at hcomp_inj
    have hsub_inj : Function.Injective
        (HomotopyGroup.map (N := Fin 1) (⟨Subtype.val, continuous_subtype_val⟩ : C(p ⁻¹' W, E))
          (rfl : e.1 = e.1)) :=
      Function.Injective.of_comp hcomp_inj
    have : Subsingleton (π_ 1 E e.1) := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    exact hsub_inj.subsingleton
  | succ k =>
    exact (IsCoveringMap.subsingleton_homotopyGroup_iff hpW (rfl : pW e = pW e) k).mpr
      (hW_asph (pW e) k)

private theorem isZero_biprod {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B : C} [HasBinaryBiproduct A B] (hA : IsZero A) (hB : IsZero B) :
    IsZero (A ⊞ B) := by
  rw [IsZero.iff_id_eq_zero]
  apply biprod.hom_ext'
  · rw [Category.comp_id, Limits.comp_zero]
    exact hA.eq_of_src _ _
  · rw [Category.comp_id, Limits.comp_zero]
    exact hB.eq_of_src _ _

/-- **Whitehead's open-cover asphericity gluing theorem.**
If a path-connected, locally path-connected, semilocally simply connected space `X` is covered by
two open sets `U` and `V` such that `U`, `V`, and `U ∩ V` have trivial homotopy groups in all
degrees `≥ 2` at every point and their inclusions into `X` are `π₁`-injective at every point, then
`X` is aspherical. -/
theorem isAspherical_of_isOpen_union
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hU_asph : ∀ (u : U) (n : ℕ), Subsingleton (π_ (n + 2) U u))
    (hV_asph : ∀ (v : V) (n : ℕ), Subsingleton (π_ (n + 2) V v))
    (hUV_asph : ∀ (w : ↥(U ∩ V)) (n : ℕ), Subsingleton (π_ (n + 2) ↥(U ∩ V) w))
    (hU_inj : ∀ u : U, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 U u → π_ 1 X u.1))
    (hV_inj : ∀ v : V, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 V v → π_ 1 X v.1))
    (hUV_inj : ∀ w : ↥(U ∩ V), Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 ↥(U ∩ V) w → π_ 1 X w.1))
    (x₀ : X) : TauCeti.IsAspherical X x₀ := by
  let E := TauCeti.UniversalCover x₀
  let p : E → X := TauCeti.UniversalCover.proj (x₀ := x₀)
  let e₀ : E := (TauCeti.UniversalCover.basepointLift x₀).1
  have hp : IsCoveringMap p := TauCeti.UniversalCover.isCoveringMap x₀
  have he₀ : p e₀ = x₀ := TauCeti.UniversalCover.proj_basepointLift x₀
  have hsurj : Function.Surjective p := by
    rw [← Set.range_eq_univ, TauCeti.UniversalCover.range_proj x₀]
    exact Set.eq_univ_iff_forall.mpr fun y ↦ PathConnectedSpace.joined x₀ y
  let U' : Set E := p ⁻¹' U
  let V' : Set E := p ⁻¹' V
  have hU' : IsOpen U' := hU.preimage hp.continuous
  have hV' : IsOpen V' := hV.preimage hp.continuous
  have hU'V' : U' ∪ V' = Set.univ := by
    change p ⁻¹' U ∪ p ⁻¹' V = Set.univ
    rw [← Set.preimage_union, hUV, Set.preimage_univ]
  have : LocallyPathConnectedSpace U' := hU'.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace V' := hV'.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(U' ∩ V') := (hU'.inter hV').locallyPathConnectedSpace
  have hHU' : ∀ m : ℕ,
      IsZero (((TauCeti.singularChains ℤ).obj (TopCat.of U')).homology (m + 1)) :=
    isZero_singularHomology_of_locallyPathConnectedSpace
      (subsingleton_homotopyGroup_preimage hp hU_asph hU_inj)
  have hHV' : ∀ m : ℕ,
      IsZero (((TauCeti.singularChains ℤ).obj (TopCat.of V')).homology (m + 1)) :=
    isZero_singularHomology_of_locallyPathConnectedSpace
      (subsingleton_homotopyGroup_preimage hp hV_asph hV_inj)
  have hHU'V' : ∀ m : ℕ,
      IsZero (((TauCeti.singularChains ℤ).obj (TopCat.of ↥(U' ∩ V'))).homology (m + 1)) :=
    isZero_singularHomology_of_locallyPathConnectedSpace
      (subsingleton_homotopyGroup_preimage hp hUV_asph hUV_inj)
  have hHE : ∀ n : ℕ,
      IsZero (((TauCeti.singularChains ℤ).obj (TopCat.of E)).homology (n + 2)) := by
    intro n
    have hEx := TopCat.mayerVietoris_exact₃ (X := TopCat.of E) (ModuleCat.of ℤ ℤ)
      hU' hV' hU'V' (n + 2) (n + 1)
    exact hEx.isZero_of_both_isZero (isZero_biprod (hHU' (n + 1)) (hHV' (n + 1))) (hHU'V' n)
  have : Subsingleton (π_ 1 E e₀) := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  have hπE : ∀ k : ℕ, Subsingleton (π_ k E e₀) :=
    TauCeti.subsingleton_homotopyGroup_of_isZero_homology_singularChains e₀ hHE
  exact IsCoveringMap.isAspherical_of_subsingleton_homotopyGroup hp hsurj he₀ fun n ↦ hπE (n + 2)

end PaperLib.AlgebraicTopology
