/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.TopologicalSpace.ComplementPolyhedralProduct.DiscreteCone
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Covering
import PaperLib.Topology.CWComplex.LocalConnectivity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.Topology.CWComplex.Classical.CWType
import TauCeti.Topology.CWComplex.Classical.Extension
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.Topology.SeparatedMap

/-!
# Universal-cover pair reduction for aspherical CW pairs

This module establishes the reduction of the universal cover of a Hausdorff relative CW pair
`(X, B)` with aspherical total space `X`, higher-aspherical CW base `B`, and `π₁`-injective
inclusion `B ↪ X` to the discrete cone pair `(DiscreteCone Λ, DiscreteCone.baseSet Λ)` indexed by
the path components `Λ = ZerothHomotopy (proj ⁻¹' B)` of the lifted base:

1. `PaperLib.TopologicalSpace.cwComplexPathComponent`: every path component of a Hausdorff CW
   complex `B` inherits a CW complex structure from the cells of `B` whose centres lie in that
   component.
2. `PaperLib.TopologicalSpace.exists_pairHomotopyEquiv_universalCover_discreteCone`: the lifted
   pair `(UniversalCover x₀, proj ⁻¹' B)` is pair-homotopy-equivalent to
   `(DiscreteCone Λ, DiscreteCone.baseSet Λ)` with `Λ` nonempty.
3. `PaperLib.TopologicalSpace.nontrivial_zerothHomotopy_preimage_of_not_homotopyEquiv`: when the
   base inclusion `B ↪ X` is not a homotopy equivalence, `proj ⁻¹' B` has at least two path
   components.

All results are proved under standard Lean axioms.
-/

public section

open TopologicalSpace
open scoped Topology unitInterval

namespace PaperLib.TopologicalSpace

universe u

section PathComponentCW

/-- Every closed cell of a Hausdorff CW complex `B` either lies completely inside the image of a
path component `S = Subtype.val '' pathComponent b₀` or is disjoint from `S`. -/
private lemma closedCell_subset_or_disjoint_pathComponent
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {B : Set X} [Topology.CWComplex B] (b₀ : B) (n : ℕ)
    (i : Topology.CWComplex.cell B n) :
    let S : Set X := Subtype.val '' pathComponent b₀
    (Topology.CWComplex.map n i 0 ∈ S →
      Topology.CWComplex.map n i '' Metric.closedBall 0 1 ⊆ S) ∧
    (Topology.CWComplex.map n i 0 ∉ S →
      Disjoint (Topology.CWComplex.map n i '' Metric.closedBall 0 1) S) := by
  have : LocallyPathConnectedSpace B := Topology.CWComplex.locallyPathConnectedSpace
  have hclopen : IsClopen (pathComponent b₀) := IsClopen.pathComponent b₀
  have hclosed_sub : Topology.CWComplex.map n i '' Metric.closedBall 0 1 ⊆ B :=
    Topology.RelCWComplex.closedCell_subset_complex (C := B) n i
  let φ : Metric.closedBall (0 : Fin n → ℝ) 1 → B := fun x ↦
    ⟨Topology.CWComplex.map n i x.1, hclosed_sub ⟨x.1, x.2, rfl⟩⟩
  have hφ_cont : Continuous φ :=
    ((Topology.CWComplex.continuousOn n i).comp_continuous continuous_subtype_val fun x ↦ x.2)
      |>.subtype_mk fun x ↦ hclosed_sub ⟨x.1, x.2, rfl⟩
  have hpc : IsPathConnected (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : ConnectedSpace (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    isConnected_iff_connectedSpace.mp hpc.isConnected
  have hpre_clopen : IsClopen (φ ⁻¹' pathComponent b₀) := hclopen.preimage hφ_cont
  have hpre_eq : φ ⁻¹' pathComponent b₀ = ∅ ∨ φ ⁻¹' pathComponent b₀ = Set.univ :=
    isClopen_iff.mp hpre_clopen
  have h0_mem : (0 : Fin n → ℝ) ∈ Metric.closedBall 0 1 :=
    Metric.mem_closedBall_self zero_le_one
  let z0 : Metric.closedBall (0 : Fin n → ℝ) 1 := ⟨0, h0_mem⟩
  constructor
  · rintro h0 x ⟨u, hu, rfl⟩
    obtain ⟨b, hb, hbeq⟩ := h0
    have hz0 : z0 ∈ φ ⁻¹' pathComponent b₀ := by
      have : φ z0 = b := Subtype.ext hbeq.symm
      rw [Set.mem_preimage, this]
      exact hb
    have huniv : φ ⁻¹' pathComponent b₀ = Set.univ := by
      rcases hpre_eq with hEmpty | hUniv
      · rw [hEmpty] at hz0
        exact False.elim hz0
      · exact hUniv
    have hu_mem : (⟨u, hu⟩ : Metric.closedBall (0 : Fin n → ℝ) 1) ∈ φ ⁻¹' pathComponent b₀ := by
      rw [huniv]
      trivial
    exact ⟨φ ⟨u, hu⟩, hu_mem, rfl⟩
  · intro h0
    rw [Set.disjoint_left]
    rintro x ⟨u, hu, rfl⟩ ⟨b, hb, hbeq⟩
    have hu_mem : (⟨u, hu⟩ : Metric.closedBall (0 : Fin n → ℝ) 1) ∈ φ ⁻¹' pathComponent b₀ := by
      have : φ ⟨u, hu⟩ = b := Subtype.ext hbeq.symm
      rw [Set.mem_preimage, this]
      exact hb
    have huniv : φ ⁻¹' pathComponent b₀ = Set.univ := by
      rcases hpre_eq with hEmpty | hUniv
      · rw [hEmpty] at hu_mem
        exact False.elim hu_mem
      · exact hUniv
    have hz0 : z0 ∈ φ ⁻¹' pathComponent b₀ := by
      rw [huniv]
      trivial
    exact h0 ⟨φ z0, hz0, rfl⟩

/-- Every path component of a Hausdorff CW complex `B` carries a CW complex structure whose
`n`-cells are the `n`-cells of `B` whose centres lie in that path component. -/
@[instance_reducible]
noncomputable def cwComplexPathComponent {X : Type u} [TopologicalSpace X] [T2Space X]
    {B : Set X} [Topology.CWComplex B] (b₀ : B) :
    Topology.CWComplex (Subtype.val '' pathComponent b₀ : Set X) where
  cell n := {i : Topology.CWComplex.cell B n //
    Topology.CWComplex.map n i 0 ∈ (Subtype.val '' pathComponent b₀ : Set X)}
  map n i := Topology.CWComplex.map n i.1
  source_eq n i := Topology.CWComplex.source_eq n i.1
  continuousOn n i := Topology.CWComplex.continuousOn n i.1
  continuousOn_symm n i := Topology.CWComplex.continuousOn_symm n i.1
  pairwiseDisjoint' := by
    intro a _ b _ hab
    refine Topology.RelCWComplex.pairwiseDisjoint' (C := B) (Set.mem_univ ⟨a.1, a.2.1⟩)
      (Set.mem_univ ⟨b.1, b.2.1⟩) ?_
    intro hEq
    apply hab
    cases a with
    | mk na ia =>
      cases b with
      | mk nb ib =>
        simp only [Sigma.mk.inj_iff] at hEq ⊢
        rcases hEq with ⟨rfl, hji⟩
        refine ⟨rfl, ?_⟩
        rw [heq_eq_eq] at hji ⊢
        exact Subtype.ext hji
  mapsTo' n i := by
    classical
    obtain ⟨J, hJ⟩ := Topology.CWComplex.mapsTo (C := B) n i.1
    refine ⟨fun m ↦ (J m).subtype (fun j ↦
      Topology.CWComplex.map m j 0 ∈ (Subtype.val '' pathComponent b₀ : Set X)), ?_⟩
    intro x hx
    have hx_in_S : Topology.CWComplex.map n i.1 x ∈ (Subtype.val '' pathComponent b₀ : Set X) :=
      (closedCell_subset_or_disjoint_pathComponent b₀ n i.1).1 i.2
        ⟨x, Metric.sphere_subset_closedBall hx, rfl⟩
    have hx_mem := hJ hx
    simp only [Set.mem_iUnion, exists_prop] at hx_mem ⊢
    obtain ⟨m, hm, j, hj, hxj⟩ := hx_mem
    have hj_mem : Topology.CWComplex.map m j 0 ∈ (Subtype.val '' pathComponent b₀ : Set X) := by
      by_contra hnot
      exact Set.disjoint_left.mp
        ((closedCell_subset_or_disjoint_pathComponent b₀ m j).2 hnot) hxj hx_in_S
    exact ⟨m, hm, ⟨j, hj_mem⟩, Finset.mem_subtype.mpr hj, hxj⟩
  closed' A hAS hA := by
    have hAB : A ⊆ B := hAS.trans (Subtype.coe_image_subset B (pathComponent b₀))
    refine Topology.CWComplex.closed' (C := B) A hAB fun n j ↦ ?_
    by_cases hj : Topology.CWComplex.map n j 0 ∈ (Subtype.val '' pathComponent b₀ : Set X)
    · exact hA n ⟨j, hj⟩
    · have hdisj : Disjoint A (Topology.CWComplex.map n j '' Metric.closedBall 0 1) :=
        ((closedCell_subset_or_disjoint_pathComponent b₀ n j).2 hj).symm.mono_left hAS
      rw [hdisj.inter_eq]
      exact isClosed_empty
  union' := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun n ↦ Set.iUnion_subset fun i ↦ ?_
      exact (closedCell_subset_or_disjoint_pathComponent b₀ n i.1).1 i.2
    · intro x hx
      have hxB : x ∈ B := Subtype.coe_image_subset B (pathComponent b₀) hx
      rw [← Topology.CWComplex.union' (C := B)] at hxB
      simp only [Set.mem_iUnion] at hxB ⊢
      obtain ⟨n, j, hxj⟩ := hxB
      have hj : Topology.CWComplex.map n j 0 ∈ (Subtype.val '' pathComponent b₀ : Set X) := by
        by_contra hnot
        exact Set.disjoint_left.mp
          ((closedCell_subset_or_disjoint_pathComponent b₀ n j).2 hnot) hxj hx
      exact ⟨n, ⟨j, hj⟩, hxj⟩

end PathComponentCW

section UniversalCoverHelpers

/-- For any space `Y` and `y₀ : Y`, the inclusion `pathComponent y₀ ↪ Y` is injective on all
positive homotopy groups `π_{n+1}` because a homotopy on the path-connected cube `I × I^{n+1}`
anchored at `y₀` stays inside `pathComponent y₀`. -/
private lemma injective_homotopyGroup_map_pathComponent
    {Y : Type u} [TopologicalSpace Y] (y₀ : Y) (n : ℕ) :
    Function.Injective
      (HomotopyGroup.map (N := Fin (n + 1))
        (x := (⟨y₀, mem_pathComponent_self y₀⟩ : pathComponent y₀)) (y := y₀)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(pathComponent y₀, Y)) rfl) := by
  let ι : C(pathComponent y₀, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  intro a b hab
  induction a using Quotient.inductionOn with
  | h f =>
    induction b using Quotient.inductionOn with
    | h g =>
      have hhom : GenLoop.Homotopic (GenLoop.map ι rfl f) (GenLoop.map ι rfl g) :=
        Quotient.exact hab
      obtain ⟨H⟩ := hhom
      let q₀ : I × (Fin (n + 1) → I) := (0, fun _ ↦ 0)
      have hq₀ : H q₀ = y₀ := by
        have h0 : H (0, fun _ ↦ 0) = (GenLoop.map ι rfl f) (fun _ ↦ 0) := H.apply_zero (fun _ ↦ 0)
        rw [GenLoop.map_apply] at h0
        have hf0 : f.1 (fun _ ↦ 0) = ⟨y₀, mem_pathComponent_self y₀⟩ :=
          f.2 (fun _ ↦ 0) ⟨0, Or.inl rfl⟩
        exact h0.trans (congrArg Subtype.val hf0)
      have hmem : ∀ q : I × (Fin (n + 1) → I), H q ∈ pathComponent y₀ := fun q ↦ by
        let seg : Path q₀ q :=
          { toFun := fun s ↦ (s * q.1, fun i ↦ s * q.2 i)
            continuous_toFun :=
              (continuous_id.mul continuous_const).prodMk
                (continuous_pi fun i ↦ continuous_id.mul continuous_const)
            source' := by ext <;> simp [q₀]
            target' := by ext <;> simp }
        have hjoin : Joined (H q₀) (H q) := ⟨seg.map H.continuous⟩
        rw [hq₀] at hjoin
        exact hjoin
      refine Quotient.sound ⟨{
        toFun := fun q ↦ ⟨H q, hmem q⟩
        continuous_toFun := H.continuous.subtype_mk hmem
        map_zero_left := fun x ↦ by
          apply Subtype.ext
          exact (H.apply_zero x).trans (GenLoop.map_apply ι rfl f x)
        map_one_left := fun x ↦ by
          apply Subtype.ext
          exact (H.apply_one x).trans (GenLoop.map_apply ι rfl g x)
        prop' := fun t x hx ↦ by
          apply Subtype.ext
          exact (H.prop' t x hx).trans (GenLoop.map_apply ι rfl f x) }⟩

/-- Homeomorphism between `pathComponent b₀` as a subtype of `B` and its image
`Subtype.val '' pathComponent b₀` as a subtype of `X`. -/
private def pathComponentHomeomorphImage
    {X : Type u} [TopologicalSpace X] {B : Set X} (b₀ : B) :
    pathComponent b₀ ≃ₜ (Subtype.val '' pathComponent b₀ : Set X) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, Subtype.coe_image_subset B (pathComponent b₀) y.2⟩, by
    rcases y.2 with ⟨b, hb, hbeq⟩
    have : (⟨y.1, Subtype.coe_image_subset B (pathComponent b₀) ⟨b, hb, hbeq⟩⟩ : B) = b :=
      Subtype.ext hbeq.symm
    rw [this]
    exact hb⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Local connectivity and covering-map package for the universal cover of a Hausdorff relative CW
pair `(X, B)` with CW base `B`. -/
private lemma universalCover_setup_of_cwPair
    {X : Type u} [TopologicalSpace X] [T2Space X] {B : Set X}
    [Topology.CWComplex B] [Topology.RelCWComplex (Set.univ : Set X) B] (x₀ : X) :
    LocallyPathConnectedSpace X ∧
      TauCeti.SemilocallySimplyConnectedSpace X ∧
      IsCoveringMap (TauCeti.UniversalCover.proj (x₀ := x₀)) := by
  have hLPC : LocallyPathConnectedSpace X :=
    PaperLib.Topology.RelCWComplex.locallyPathConnectedSpace_univ_of_cwComplex_base (B := B)
  have hSLSC : TauCeti.SemilocallySimplyConnectedSpace X :=
    PaperLib.Topology.RelCWComplex.semilocallySimplyConnectedSpace_univ_of_cwComplex_base (B := B)
  exact ⟨hLPC, hSLSC, TauCeti.UniversalCover.isCoveringMap x₀⟩

/-- Every path component of the preimage `proj ⁻¹' B` in the universal cover of an aspherical
Hausdorff CW pair `(X, B)` with higher-aspherical `B` and `π₁`-injective `B ↪ X` is contractible.
-/
private lemma contractibleSpace_pathComponent_preimage
    {X : Type u} [TopologicalSpace X] [T2Space X] {B : Set X}
    [Topology.CWComplex B] [Topology.RelCWComplex (Set.univ : Set X) B]
    (hX : ∀ x : X, TauCeti.IsAspherical X x)
    (hBπ : ∀ (b : B) (n : ℕ), Subsingleton (π_ (n + 2) B b))
    (hBinj : ∀ b : B, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 B b → π_ 1 X b.1))
    (x₀ : X) (bt : (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' B : Set _)) :
    ContractibleSpace (pathComponent bt) := by
  obtain ⟨hLPC, hSLSC, hp⟩ := universalCover_setup_of_cwPair (B := B) x₀
  let E := TauCeti.UniversalCover x₀
  let p : E → X := TauCeti.UniversalCover.proj (x₀ := x₀)
  let Btilde : Set E := p ⁻¹' B
  have : T2Space E := hp.t2Space
  have hRelB : Topology.RelCWComplex Btilde (∅ : Set E) :=
    PaperLib.Topology.RelCWComplex.relCWComplexPreimage (C := B) (D := ∅) hp
  have : Topology.CWComplex Btilde := Topology.RelCWComplex.toCWComplex Btilde
  have hpB : IsCoveringMap (B.restrictPreimage p) := hp.restrictPreimage B
  have hBtilde_pi : ∀ n : ℕ, Subsingleton (π_ (n + 1) Btilde bt) := by
    intro n
    cases n with
    | zero =>
      let ιBt : C(Btilde, E) := ⟨Subtype.val, continuous_subtype_val⟩
      let ιB : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
      let pC : C(E, X) := ⟨p, hp.continuous⟩
      let pBC : C(Btilde, B) := ⟨B.restrictPreimage p, hpB.continuous⟩
      have hcomp_eq : ιB.comp pBC = pC.comp ιBt := rfl
      have h1 : Function.Injective
          (HomotopyGroup.map (N := Fin 1) pBC (rfl : pBC bt = pBC bt)) :=
        HomotopyGroup.map_injective hpB
      have h2 : Function.Injective
          (HomotopyGroup.map (N := Fin 1) ιB (rfl : ιB (pBC bt) = (pBC bt).1)) :=
        hBinj (pBC bt)
      have hcomp_inj : Function.Injective
          (HomotopyGroup.map (N := Fin 1) (pC.comp ιBt) (rfl : (pC.comp ιBt) bt = p bt.1)) := by
        have hEq := HomotopyGroup.map_comp_map_of_comp_eq (N := Fin 1) hcomp_eq
          (rfl : ιB (pBC bt) = (pBC bt).1) (rfl : pBC bt = pBC bt)
          (rfl : (pC.comp ιBt) bt = p bt.1)
        exact hEq ▸ h2.comp h1
      have hιBt_inj : Function.Injective
          (HomotopyGroup.map (N := Fin 1) ιBt (rfl : ιBt bt = bt.1)) := by
        have hEq := HomotopyGroup.map_comp_map (N := Fin 1) pC (rfl : pC bt.1 = p bt.1)
          ιBt (rfl : ιBt bt = bt.1)
        exact Function.Injective.of_comp (f := HomotopyGroup.map (N := Fin 1) pC rfl)
          (hEq.symm ▸ hcomp_inj)
      have hE1 : Subsingleton (π_ 1 E bt.1) :=
        IsCoveringMap.subsingleton_homotopyGroup_of_isAspherical hp rfl (hX (p bt.1)) 0
      exact hιBt_inj.subsingleton
    | succ m =>
      exact (hpB.subsingleton_homotopyGroup_iff (e := bt) rfl m).mpr
        (hBπ (B.restrictPreimage p bt) m)
  let C : Set Btilde := pathComponent bt
  let c₀ : C := ⟨bt, mem_pathComponent_self bt⟩
  have hC_pi : ∀ n : ℕ, Subsingleton (π_ (n + 1) C c₀) := fun n ↦
    (injective_homotopyGroup_map_pathComponent bt n).subsingleton
  have : PathConnectedSpace C :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
  have : Topology.CWComplex (Subtype.val '' C : Set E) := cwComplexPathComponent bt
  have : TauCeti.CWType (Subtype.val '' C : Set E) :=
    TauCeti.CWType.of_cwComplex (Subtype.val '' C)
  have : TauCeti.CWType C := (pathComponentHomeomorphImage bt).cwType
  exact TauCeti.contractibleSpace_of_subsingleton_homotopyGroup c₀ hC_pi

/-- In any contractible space, the constant map at a given point is homotopic to the identity. -/
private lemma nonempty_homotopy_const_id_of_contractible
    {Y : Type u} [TopologicalSpace Y] [ContractibleSpace Y] (y₀ : Y) :
    Nonempty ((ContinuousMap.const Y y₀).Homotopy (ContinuousMap.id Y)) := by
  obtain ⟨y₁, ⟨H₁⟩⟩ := (contractible_iff_id_nullhomotopic Y).mp inferInstance
  let α : Path y₀ y₁ := PathConnectedSpace.somePath y₀ y₁
  let H₀ : (ContinuousMap.const Y y₀).Homotopy (ContinuousMap.const Y y₁) :=
    { toFun := fun q ↦ α q.1
      continuous_toFun := α.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ α.source
      map_one_left := fun _ ↦ α.target }
  exact ⟨H₀.trans H₁.symm⟩

end UniversalCoverHelpers

section MainTheorems

/-- **Universal-cover pair reduction to a discrete cone.** Let `(X, B)` be a Hausdorff relative CW
pair whose base `B` is a nonempty CW complex, with `X` path-connected and aspherical, `B`
higher-aspherical (`π_{n+2}(B, b) = 0`), and `B ↪ X` injective on `π₁`. Then for any basepoint
`x₀ : X`, the lifted pair `(UniversalCover x₀, proj ⁻¹' B)` is pair-homotopy-equivalent to the
discrete cone pair `(DiscreteCone Λ, DiscreteCone.baseSet Λ)` over
`Λ = ZerothHomotopy (proj ⁻¹' B)`, with `Λ` nonempty. -/
theorem exists_pairHomotopyEquiv_universalCover_discreteCone
    {X : Type u} [TopologicalSpace X] [T2Space X] {B : Set X}
    [Topology.CWComplex B] [Topology.RelCWComplex (Set.univ : Set X) B]
    (hB : B.Nonempty) [PathConnectedSpace X]
    (hX : ∀ x : X, TauCeti.IsAspherical X x)
    (hBπ : ∀ (b : B) (n : ℕ), Subsingleton (π_ (n + 2) B b))
    (hBinj : ∀ b : B, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 B b → π_ 1 X b.1))
    (x₀ : X) :
    let E := TauCeti.UniversalCover x₀
    let Btilde : Set E := TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' B
    let Λ := ZerothHomotopy Btilde
    Nonempty Λ ∧
      ∃ (f : C(E, DiscreteCone Λ)) (g : C(DiscreteCone Λ, E)),
        Set.MapsTo f Btilde (DiscreteCone.baseSet Λ) ∧
        Set.MapsTo g (DiscreteCone.baseSet Λ) Btilde ∧
        (∃ H : (g.comp f).Homotopy (ContinuousMap.id E),
          ∀ t : unitInterval, Set.MapsTo (fun e ↦ H (t, e)) Btilde Btilde) ∧
        (∃ H : (f.comp g).Homotopy (ContinuousMap.id (DiscreteCone Λ)),
          ∀ t : unitInterval,
            Set.MapsTo (fun w ↦ H (t, w)) (DiscreteCone.baseSet Λ) (DiscreteCone.baseSet Λ)) := by
  obtain ⟨hLPC, hSLSC, hp⟩ := universalCover_setup_of_cwPair (B := B) x₀
  let E := TauCeti.UniversalCover x₀
  let p : E → X := TauCeti.UniversalCover.proj (x₀ := x₀)
  let Btilde : Set E := p ⁻¹' B
  let Λ := ZerothHomotopy Btilde
  have hp_surj : Function.Surjective p := TauCeti.UniversalCover.proj_surjective
  have : T2Space E := hp.t2Space
  have hRelB : Topology.RelCWComplex Btilde (∅ : Set E) :=
    Topology.RelCWComplex.relCWComplexPreimage (C := B) (D := ∅) hp
  have : Topology.CWComplex Btilde := Topology.RelCWComplex.toCWComplex Btilde
  have : Topology.RelCWComplex (Set.univ : Set E) Btilde :=
    Topology.RelCWComplex.relCWComplexPreimage (C := (Set.univ : Set X)) (D := B) hp
  have : LocallyPathConnectedSpace Btilde := Topology.CWComplex.locallyPathConnectedSpace
  have hBtilde_nonempty : Nonempty Btilde := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨e, he⟩ := hp_surj b
    exact ⟨⟨e, by change p e ∈ B; rw [he]; exact hb⟩⟩
  have hΛ : Nonempty Λ := inferInstance
  let e₀ : E := Classical.arbitrary E
  have hE_contractible : ContractibleSpace E :=
    Topology.RelCWComplex.contractibleSpace_of_cwComplex_base_of_subsingleton_homotopyGroup
      (B := Btilde) e₀ (fun n ↦
        IsCoveringMap.subsingleton_homotopyGroup_of_isAspherical hp rfl (hX (p e₀)) n)
  -- Step 1: Construct `f : C(E, DiscreteCone Λ)` sending each `bt ∈ Btilde` to `base [bt]`.
  let fB : C(Btilde, DiscreteCone Λ) :=
    { toFun := fun bt ↦ DiscreteCone.base (ZerothHomotopy.mk bt)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro bt
        have hopen : IsOpen (pathComponent bt) := IsOpen.pathComponent bt
        have heq : (fun x : Btilde ↦ DiscreteCone.base (ZerothHomotopy.mk x)) =ᶠ[𝓝 bt]
            fun _ ↦ DiscreteCone.base (ZerothHomotopy.mk bt) := by
          filter_upwards [hopen.mem_nhds (mem_pathComponent_self bt)] with x hx
          congr 1
          exact (Quotient.sound hx).symm
        exact continuousAt_const.congr heq.symm }
  obtain ⟨F, hF⟩ := TauCeti.exists_extension_of_contractibleSpace
    (C := (Set.univ : Set E)) (D := Btilde) fB
  let f : C(E, DiscreteCone Λ) :=
    { toFun := fun e ↦ F ⟨e, Set.mem_univ e⟩
      continuous_toFun := F.continuous.comp (continuous_id.subtype_mk Set.mem_univ) }
  have hf_on_B : ∀ bt : Btilde, f bt.1 = DiscreteCone.base (ZerothHomotopy.mk bt) := fun bt ↦ hF bt
  have hf_maps : Set.MapsTo f Btilde (DiscreteCone.baseSet Λ) := fun e he ↦ by
    rw [DiscreteCone.baseSet_def]
    exact ⟨ZerothHomotopy.mk ⟨e, he⟩, (hf_on_B ⟨e, he⟩).symm⟩
  -- Step 2: Construct `g : C(DiscreteCone Λ, E)` by connecting `e₀` to chosen representatives.
  choose rep hrep using fun c : Λ ↦ ZerothHomotopy.mk_surjective c
  let rayPath : ∀ c : Λ, Path e₀ (rep c).1 := fun c ↦ PathConnectedSpace.somePath e₀ (rep c).1
  let gFun : DiscreteCone Λ → E :=
    Quotient.lift (fun q : Λ × I ↦ rayPath q.1 q.2) fun p₁ p₂ hrel ↦ by
      rcases p₁ with ⟨c₁, t₁⟩
      rcases p₂ with ⟨c₂, t₂⟩
      rcases (DiscreteCone.setoid_r_iff (Λ := Λ)).mp hrel with ⟨ht1, ht2⟩ | ⟨hc, ht⟩
      · dsimp only at ht1 ht2
        rw [ht1, ht2, (rayPath c₁).source, (rayPath c₂).source]
      · dsimp only at hc ht
        subst hc; subst ht; rfl
  have hg_mk : ∀ (c : Λ) (t : I), gFun (DiscreteCone.mk c t) = rayPath c t := fun c t ↦ by
    rw [DiscreteCone.mk_def]
    rfl
  let g : C(DiscreteCone Λ, E) :=
    { toFun := gFun
      continuous_toFun := DiscreteCone.continuous_lift fun c ↦ by
        simpa only [hg_mk] using (rayPath c).continuous }
  have hg_base : ∀ c : Λ, g (DiscreteCone.base c) = (rep c).1 := fun c ↦ by
    change gFun (DiscreteCone.base c) = (rep c).1
    rw [DiscreteCone.base_def, hg_mk]
    exact (rayPath c).target
  have hg_maps : Set.MapsTo g (DiscreteCone.baseSet Λ) Btilde := by
    intro w hw
    rw [DiscreteCone.baseSet_def] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [hg_base c]
    exact (rep c).2
  -- Step 3: Pair homotopy `f ∘ g ≃ id` preserving `baseSet Λ`.
  have hfg_base : ∀ c : Λ, (f.comp g) (DiscreteCone.base c) = DiscreteCone.base c := fun c ↦ by
    change f (g (DiscreteCone.base c)) = DiscreteCone.base c
    rw [hg_base c, hf_on_B (rep c), hrep c]
  have hH_fg : ∃ H : (f.comp g).Homotopy (ContinuousMap.id (DiscreteCone Λ)),
      ∀ t : unitInterval,
        Set.MapsTo (fun w ↦ H (t, w)) (DiscreteCone.baseSet Λ) (DiscreteCone.baseSet Λ) :=
    DiscreteCone.exists_pairHomotopy_id (f.comp g) hfg_base
  -- Step 4: Pair homotopy `g ∘ f ≃ id` preserving `Btilde`, built componentwise and extended.
  have hcomp_contractible : ∀ c : Λ, ContractibleSpace (pathComponent (rep c)) := fun c ↦
    contractibleSpace_pathComponent_preimage hX hBπ hBinj x₀ (rep c)
  have hHc : ∀ c : Λ, Nonempty
      ((ContinuousMap.const (pathComponent (rep c))
        (⟨rep c, mem_pathComponent_self (rep c)⟩ : pathComponent (rep c)))
        |>.Homotopy (ContinuousMap.id (pathComponent (rep c)))) := fun c ↦ by
    have := hcomp_contractible c
    exact nonempty_homotopy_const_id_of_contractible (Y := pathComponent (rep c))
      ⟨rep c, mem_pathComponent_self (rep c)⟩
  let Hc : ∀ c : Λ,
      (ContinuousMap.const (pathComponent (rep c))
        (⟨rep c, mem_pathComponent_self (rep c)⟩ : pathComponent (rep c)))
        |>.Homotopy (ContinuousMap.id (pathComponent (rep c))) := fun c ↦ (hHc c).some
  have hmem_comp : ∀ bt : Btilde, bt ∈ pathComponent (rep (ZerothHomotopy.mk bt)) := fun bt ↦
    Quotient.exact (hrep (ZerothHomotopy.mk bt))
  let gfB : C(Btilde, Btilde) :=
    ⟨fun bt ↦ ⟨(g.comp f) bt.1, hg_maps (hf_maps bt.2)⟩,
      ((g.comp f).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let idB : C(Btilde, Btilde) :=
    ⟨fun bt ↦ ⟨(ContinuousMap.id E) bt.1, bt.2⟩,
      ((ContinuousMap.id E).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let HB_fun : I × Btilde → Btilde := fun q ↦
    (Hc (ZerothHomotopy.mk q.2) (q.1, ⟨q.2, hmem_comp q.2⟩)).1
  have hHB_cont : Continuous HB_fun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, bt₀⟩
    let c₀ : Λ := ZerothHomotopy.mk bt₀
    let U : Set (I × Btilde) := Set.univ ×ˢ pathComponent (rep c₀)
    have hU_open : IsOpen U := isOpen_univ.prod (IsOpen.pathComponent (rep c₀))
    have hU_mem : (t₀, bt₀) ∈ U := ⟨Set.mem_univ t₀, hmem_comp bt₀⟩
    let localFun : U → Btilde := fun q ↦ (Hc c₀ (q.1.1, ⟨q.1.2, q.2.2⟩)).1
    have hlocal_cont : Continuous localFun :=
      continuous_subtype_val.comp ((Hc c₀).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2)))
    have hcontOn : ContinuousOn HB_fun U := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hlocal_cont.congr fun q ↦ ?_
      have hcq : ZerothHomotopy.mk q.1.2 = c₀ := by
        have hjoin : Joined (rep c₀) q.1.2 := q.2.2
        exact (Quotient.sound hjoin).symm.trans (hrep c₀)
      have hpoint : ∀ (c : Λ) (_ : c = c₀) (hm : q.1.2 ∈ pathComponent (rep c)),
          (Hc c (q.1.1, ⟨q.1.2, hm⟩)).1 = (Hc c₀ (q.1.1, ⟨q.1.2, q.2.2⟩)).1 := by
        rintro _ rfl _
        rfl
      exact (hpoint (ZerothHomotopy.mk q.1.2) hcq (hmem_comp q.1.2)).symm
    exact hcontOn.continuousAt (hU_open.mem_nhds hU_mem)
  let HB : gfB.Homotopy idB :=
    { toFun := HB_fun
      continuous_toFun := hHB_cont
      map_zero_left := fun bt ↦ by
        apply Subtype.ext
        have h0 := congrArg (fun x : pathComponent (rep (ZerothHomotopy.mk bt)) ↦ x.1.1)
          ((Hc (ZerothHomotopy.mk bt)).apply_zero ⟨bt, hmem_comp bt⟩)
        change (Hc (ZerothHomotopy.mk bt) (0, ⟨bt, hmem_comp bt⟩)).1.1 = g (f bt.1)
        rw [h0, hf_on_B bt, hg_base (ZerothHomotopy.mk bt)]
        rfl
      map_one_left := fun bt ↦ by
        change (Hc (ZerothHomotopy.mk bt) (1, ⟨bt, hmem_comp bt⟩)).1 = bt
        exact congrArg Subtype.val
          ((Hc (ZerothHomotopy.mk bt)).apply_one ⟨bt, hmem_comp bt⟩) }
  have hH_gf : ∃ H : (g.comp f).Homotopy (ContinuousMap.id E),
      ∀ t : unitInterval, Set.MapsTo (fun e ↦ H (t, e)) Btilde Btilde :=
    Topology.RelCWComplex.exists_pairHomotopy_of_contractible
      (X := E) (B := Btilde) (Y := E) (A := Btilde)
      (f := g.comp f) (g := ContinuousMap.id E)
      (fun e he ↦ hg_maps (hf_maps he)) (fun _ he ↦ he) HB
  exact ⟨hΛ, f, g, hf_maps, hg_maps, hH_gf, hH_fg⟩

/-- **Nontriviality of the lifted base components.** Under the hypotheses of
`exists_pairHomotopyEquiv_universalCover_discreteCone`, if the inclusion `B ↪ X` is not the forward
map of a homotopy equivalence `B ≃ₕ X`, then the preimage `proj ⁻¹' B` in the universal cover
`UniversalCover x₀` has at least two path components. -/
theorem nontrivial_zerothHomotopy_preimage_of_not_homotopyEquiv
    {X : Type u} [TopologicalSpace X] [T2Space X] {B : Set X}
    [Topology.CWComplex B] [Topology.RelCWComplex (Set.univ : Set X) B]
    (hB : B.Nonempty) [PathConnectedSpace X]
    (hX : ∀ x : X, TauCeti.IsAspherical X x)
    (hBπ : ∀ (b : B) (n : ℕ), Subsingleton (π_ (n + 2) B b))
    (hBinj : ∀ b : B, Function.Injective
      (HomotopyGroup.map (N := Fin 1) ⟨Subtype.val, continuous_subtype_val⟩ rfl :
        π_ 1 B b → π_ 1 X b.1))
    (hnontriv : ¬ ∃ e : ContinuousMap.HomotopyEquiv B X,
      e.toFun = ⟨Subtype.val, continuous_subtype_val⟩)
    (x₀ : X) :
    Nontrivial (ZerothHomotopy (TauCeti.UniversalCover.proj (x₀ := x₀) ⁻¹' B)) := by
  obtain ⟨hLPC, hSLSC, hp⟩ := universalCover_setup_of_cwPair (B := B) x₀
  let E := TauCeti.UniversalCover x₀
  let p : E → X := TauCeti.UniversalCover.proj (x₀ := x₀)
  let Btilde : Set E := p ⁻¹' B
  have hp_surj : Function.Surjective p := TauCeti.UniversalCover.proj_surjective
  have hpB : IsCoveringMap (B.restrictPreimage p) := hp.restrictPreimage B
  by_contra hnot
  have hsub : Subsingleton (ZerothHomotopy Btilde) := not_nontrivial_iff_subsingleton.mp hnot
  have hBtilde_nonempty : Nonempty Btilde := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨e, he⟩ := hp_surj b
    exact ⟨⟨e, by change p e ∈ B; rw [he]; exact hb⟩⟩
  have hBtilde_pc : PathConnectedSpace Btilde :=
    { nonempty := hBtilde_nonempty
      joined := fun a b ↦ Quotient.exact (Subsingleton.elim (ZerothHomotopy.mk a)
        (ZerothHomotopy.mk b)) }
  have hB_pc : PathConnectedSpace B :=
    { nonempty := hB.to_subtype
      joined := fun a b ↦ by
        obtain ⟨ea, hea⟩ := hp_surj a.1
        obtain ⟨eb, heb⟩ := hp_surj b.1
        let at' : Btilde := ⟨ea, by change p ea ∈ B; rw [hea]; exact a.2⟩
        let bt' : Btilde := ⟨eb, by change p eb ∈ B; rw [heb]; exact b.2⟩
        have hjoin : Joined at' bt' := PathConnectedSpace.joined at' bt'
        have hmap := hjoin.map hpB.continuous
        have ha_eq : B.restrictPreimage p at' = a := Subtype.ext hea
        have hb_eq : B.restrictPreimage p bt' = b := Subtype.ext heb
        rw [ha_eq, hb_eq] at hmap
        exact hmap }
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hweak : ι.IsWeakHomotopyEquivalence := by
    rw [ContinuousMap.isWeakHomotopyEquivalence_iff_joined]
    refine ⟨fun y ↦ ?_, fun a b _ ↦ PathConnectedSpace.joined a b, fun n b ↦ ?_⟩
    · obtain ⟨b, hb⟩ := hB
      exact ⟨⟨b, hb⟩, PathConnectedSpace.joined b y⟩
    · cases n with
      | zero =>
        refine ⟨hBinj b, ?_⟩
        intro a
        let g : FundamentalGroup X b.1 := HomotopyGroup.pi1EquivFundamentalGroup a
        let γ : Path b.1 b.1 := Quotient.out (FundamentalGroup.toPath g)
        have hγ_eq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
          FundamentalGroup.fromPath_mk_out g
        obtain ⟨e₁, he₁⟩ := hp_surj b.1
        let e₁B : Btilde := ⟨e₁, by change p e₁ ∈ B; rw [he₁]; exact b.2⟩
        have hγ0 : γ.toContinuousMap 0 = p e₁ := by
          simp only [Path.coe_toContinuousMap, Path.source, he₁]
        let γtMap : C(I, E) := hp.liftPath γ.toContinuousMap e₁ hγ0
        let e₂ : E := γtMap 1
        have hγt_lifts : ∀ t : I, p (γtMap t) = γ t := fun t ↦
          congrFun (hp.liftPath_lifts γ.toContinuousMap e₁ hγ0) t
        have he₂ : p e₂ = b.1 := (hγt_lifts 1).trans γ.target
        let e₂B : Btilde := ⟨e₂, by change p e₂ ∈ B; rw [he₂]; exact b.2⟩
        let γt : Path e₁ e₂ :=
          { toContinuousMap := γtMap
            source' := hp.liftPath_zero γ.toContinuousMap e₁ hγ0
            target' := rfl }
        let αt : Path e₁B e₂B := PathConnectedSpace.somePath e₁B e₂B
        have hhom_E : Path.Homotopic (αt.map continuous_subtype_val) γt :=
          SimplyConnectedSpace.paths_homotopic (αt.map continuous_subtype_val) γt
        obtain ⟨H⟩ := hhom_E
        let α : Path b b :=
          { toFun := fun t ↦ ⟨p (αt t).1, (αt t).2⟩
            continuous_toFun :=
              (hp.continuous.comp (continuous_subtype_val.comp αt.continuous)).subtype_mk
                fun t ↦ (αt t).2
            source' := Subtype.ext (by
              change p (αt 0).1 = b.1
              rw [αt.source]
              exact he₁)
            target' := Subtype.ext (by
              change p (αt 1).1 = b.1
              rw [αt.target]
              exact he₂) }
        have hhom_X : Path.Homotopic (α.map continuous_subtype_val) γ :=
          ⟨{ toFun := fun q ↦ p (H q)
             continuous_toFun := hp.continuous.comp H.continuous
             map_zero_left := fun t ↦ congrArg p (H.apply_zero t)
             map_one_left := fun t ↦ (congrArg p (H.apply_one t)).trans (hγt_lifts t)
             prop' := fun t s hs ↦ by
               rcases hs with rfl | rfl
               · exact congrArg p (H.prop' t 0 (Or.inl rfl))
               · exact congrArg p (H.prop' t 1 (Or.inr rfl)) }⟩
        let αClass : π_ 1 B b :=
          HomotopyGroup.pi1EquivFundamentalGroup.symm
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α))
        refine ⟨αClass, ?_⟩
        apply HomotopyGroup.pi1EquivFundamentalGroup.injective
        rw [HomotopyGroup.pi1EquivFundamentalGroup_map, Equiv.apply_symm_apply,
          FundamentalGroup.mapOfEq_rfl, TauCeti.FundamentalGroup.map_fromPath]
        have hq : Path.Homotopic.Quotient.mk (α.map ι.continuous) =
            Path.Homotopic.Quotient.mk γ := Quotient.sound hhom_X
        rw [hq, hγ_eq]
      | succ m =>
        have hdom : Subsingleton (π_ (m + 2) B b) := hBπ b m
        have hcod : Subsingleton (π_ (m + 2) X b.1) := (hX b.1).subsingleton_homotopyGroup m
        exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦
          ⟨Classical.arbitrary (π_ (m + 2) B b), Subsingleton.elim _ y⟩⟩
  exact hnontriv (Topology.RelCWComplex.exists_homotopyEquiv_subtypeVal_of_isWeakHomotopyEquivalence
    hweak)

end MainTheorems

end TopologicalSpace

end PaperLib
