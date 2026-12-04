module

public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.BassSerreReconstruction
public import PaperLib.GroupTheory.BassSerreCyclicJSJTwist.EllipticHyperbolicAxes
public import PaperLib.GroupTheory.Subgroup.VirtuallyAbelian
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import TauCeti.GroupTheory.GTree.Collapse
public import TauCeti.GroupTheory.GTree.JSJ
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge

import Mathlib.Data.ZMod.Basic

/-!
# Cyclic Splittings, Compatibility, Refinements, and Cyclic JSJ Trees

This module develops the Bass–Serre theory of cyclic (and virtually cyclic) splittings and JSJ
trees on top of `TauCeti.GTree.IsJSJ` and `TauCeti.GTree.collapse` under standard Lean axioms:

1. **Cyclic subgroup family and virtual abelianity** (`Group.cyclicSubgroupFamily`):
   subgroup-, conjugation-, and isomorphism-closed family of cyclic subgroups, plus the
   implication `IsVirtuallyCyclic G → Group.IsVirtuallyAbelian G`.
2. **Pullbacks, cyclic splittings, and one-edge specializations** (`TauCeti.GTree.comapHom`,
   `TauCeti.GTree.IsCyclicSplitting`, `Monoid.PushoutI.segmentSpanningTree`,
   `Monoid.PushoutI.segmentBassSerreGTree`, `HNNExtension.loopBassSerreGTree`,
   `TauCeti.GraphOfGroups.isRelative_cyclic_treeBassSerreGTree`): minimal relative cyclic
   $G$-trees, closure under `TauCeti.GTree.collapse` and group equivalences, and criteria for
   segment amalgams, HNN loops, and reconstructed graph-of-groups trees.
3. **Collapses, elliptic compatibility, and common refinements** (`TauCeti.GTree.IsEquivIso`,
   `TauCeti.GTree.IsCollapseOf`, `TauCeti.GTree.HasCommonRefinement`,
   `TauCeti.GTree.IsEllipticCompatible`): collapse vs. domination, edge-stabilizer preservation,
   compatibility under common refinements, and the hyperbolic-edge obstruction
   `TauCeti.GTree.not_hasCommonRefinement_of_hyperbolic_edge`.
4. **Cyclic JSJ trees** (`Group.IsCyclicJSJTree`): deformation-space invariance, domination
   characterizations, a rigid-vertex / finite-stabilizer criterion
   `Group.IsCyclicJSJTree.of_forall_finite_stabilizer`, and concrete witnesses on `ZMod 6`,
   `Multiplicative ℤ`, and incompatible torus splittings of `Multiplicative (ℤ × ℤ)`.

*Self-containment note*: Built directly on `TauCeti.GroupTheory.GTree.*` and `OneEdge` without
importing legacy `PaperLib.GroupTheory.BassSerre.{SegmentSplitting, LoopSplitting}` or
`SubgroupTheorem` because those upstream modules currently fail to compile on pinned
`Mathlib`/`TauCeti`.
-/

public section

universe u v u₁ v₁ u₂ v₂ w x

open TauCeti

/-! ### 1. Cyclic Subgroup Family and Virtual Abelianity -/

namespace Group

/-- The family of cyclic subgroups of a group `G`. -/
def cyclicSubgroupFamily (G : Type w) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | IsCyclic H}

/-- Definitional unfolding of `Group.cyclicSubgroupFamily`. -/
theorem cyclicSubgroupFamily_def (G : Type w) [Group G] :
    cyclicSubgroupFamily G = {H : Subgroup G | IsCyclic H} := by rfl

/-- Membership characterization for `Group.cyclicSubgroupFamily`. -/
@[simp]
theorem mem_cyclicSubgroupFamily_iff {G : Type w} [Group G] {H : Subgroup G} :
    H ∈ cyclicSubgroupFamily G ↔ IsCyclic H := Iff.rfl

/-- The trivial subgroup belongs to `Group.cyclicSubgroupFamily`. -/
theorem bot_mem_cyclicSubgroupFamily (G : Type w) [Group G] : ⊥ ∈ cyclicSubgroupFamily G := by
  rw [mem_cyclicSubgroupFamily_iff]; infer_instance

/-- Every cyclic subgroup `Subgroup.zpowers g` belongs to `Group.cyclicSubgroupFamily`. -/
theorem zpowers_mem_cyclicSubgroupFamily {G : Type w} [Group G] (g : G) :
    Subgroup.zpowers g ∈ cyclicSubgroupFamily G := by
  rw [mem_cyclicSubgroupFamily_iff]; infer_instance

/-- Subgroups of cyclic subgroups belong to `Group.cyclicSubgroupFamily`. -/
theorem cyclicSubgroupFamily_mono {G : Type w} [Group G] {H K : Subgroup G}
    (hK : K ≤ H) (hH : H ∈ cyclicSubgroupFamily G) : K ∈ cyclicSubgroupFamily G := by
  rw [mem_cyclicSubgroupFamily_iff] at hH ⊢
  have : IsCyclic H := hH
  exact isCyclic_of_injective (Subgroup.inclusion hK) (Subgroup.inclusion_injective hK)

/-- Conjugates of cyclic subgroups belong to `Group.cyclicSubgroupFamily`. -/
theorem cyclicSubgroupFamily_map_conj {G : Type w} [Group G] {H : Subgroup G}
    (hH : H ∈ cyclicSubgroupFamily G) (g : G) :
    H.map (MulAut.conj g : G →* G) ∈ cyclicSubgroupFamily G := by
  rw [mem_cyclicSubgroupFamily_iff] at hH ⊢
  have : IsCyclic H := hH
  exact isCyclic_of_surjective ((MulAut.conj g).subgroupMap H).toMonoidHom
    ((MulAut.conj g).subgroupMap H).surjective

/-- Any group isomorphism preserves `Group.cyclicSubgroupFamily`. -/
theorem cyclicSubgroupFamily_map_mulEquiv {G : Type w} {G' : Type x} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} (hH : H ∈ cyclicSubgroupFamily G) :
    H.map e.toMonoidHom ∈ cyclicSubgroupFamily G' := by
  rw [mem_cyclicSubgroupFamily_iff] at hH ⊢
  have : IsCyclic H := hH
  exact isCyclic_of_surjective (e.subgroupMap H).toMonoidHom (e.subgroupMap H).surjective

/-- Every virtually cyclic group is virtually abelian. -/
theorem IsVirtuallyCyclic.isVirtuallyAbelian (G : Type w) [Group G] [IsVirtuallyCyclic G] :
    IsVirtuallyAbelian G := by
  obtain ⟨H, hcyc, hfin, _⟩ :=
    IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal (G := G)
  have : IsCyclic H := hcyc; have : H.FiniteIndex := hfin
  have : IsMulCommutative H := inferInstance
  exact IsVirtuallyAbelian.of_subgroup_finiteIndex H IsVirtuallyCommutative.isVirtuallyAbelian

end Group

/-! ### 2. Pullbacks, Cyclic Splittings, and One-Edge Specializations -/

namespace TauCeti.GTree

section ComapHom

variable {G : Type w} {H : Type x} [Group G] [Group H]

/-- Pulling back an $H$-tree `T` along a group homomorphism `φ : G →* H`. -/
@[expose] def comapHom (T : GTree.{u, v} H) (φ : G →* H) : GTree.{u, v} G where
  toSerreGraph := T.toSerreGraph
  isTree := T.isTree
  action := T.action.comp φ
  action_smul_ne_rev g e := T.action_smul_ne_rev (φ g) e

/-- Definitional unfolding of `(T.comapHom φ).action`. -/
theorem comapHom_def (T : GTree.{u, v} H) (φ : G →* H) :
    (T.comapHom φ).action = T.action.comp φ := rfl

/-- Vertex action on `T.comapHom φ`. -/
@[simp] theorem comapHom_smul_vertex (T : GTree.{u, v} H) (φ : G →* H) (g : G)
    (v : (T.comapHom φ).V) : g • v = φ g • (show T.V from v) := rfl

/-- Dart action on `T.comapHom φ`. -/
@[simp] theorem comapHom_smul_dart (T : GTree.{u, v} H) (φ : G →* H) (g : G)
    (e : (T.comapHom φ).E) : g • e = φ g • (show T.E from e) := rfl

/-- Vertex stabilizer in `T.comapHom φ`. -/
@[simp] theorem stabilizer_comapHom_vertex (T : GTree.{u, v} H) (φ : G →* H)
    (v : (T.comapHom φ).V) :
    @MulAction.stabilizer G (T.comapHom φ).V _ (T.comapHom φ).instMulActionV v =
      (@MulAction.stabilizer H T.V _ T.instMulActionV (show T.V from v)).comap φ := rfl

/-- Dart stabilizer in `T.comapHom φ`. -/
@[simp] theorem stabilizer_comapHom_dart (T : GTree.{u, v} H) (φ : G →* H)
    (e : (T.comapHom φ).E) :
    @MulAction.stabilizer G (T.comapHom φ).E _ (T.comapHom φ).instMulActionE e =
      (@MulAction.stabilizer H T.E _ T.instMulActionE (show T.E from e)).comap φ := rfl

/-- Ellipticity equivalence under `T.comapHom φ`. -/
@[simp] theorem comapHom_isElliptic_iff (T : GTree.{u, v} H) (φ : G →* H) (g : G) :
    (T.comapHom φ).IsElliptic g ↔ T.IsElliptic (φ g) := by
  simp only [isElliptic_iff, comapHom_smul_vertex]; rfl

/-- Hyperbolicity equivalence under `T.comapHom φ`. -/
@[simp] theorem comapHom_isHyperbolic_iff (T : GTree.{u, v} H) (φ : G →* H) (g : G) :
    (T.comapHom φ).IsHyperbolic g ↔ T.IsHyperbolic (φ g) := by
  simp only [isHyperbolic_iff, comapHom_smul_vertex]; rfl

/-- A pullback along a surjective homomorphism `φ : G →* H` preserves minimality. -/
theorem comapHom_isMinimal_of_surjective (T : GTree.{u, v} H) (φ : G →* H)
    (hφ : Function.Surjective φ) (hT : T.IsMinimal) : (T.comapHom φ).IsMinimal := by
  rw [isMinimal_iff] at hT ⊢
  refine fun S h1 h2 h3 ↦ hT S h1 h2 fun h v hv ↦ ?_
  obtain ⟨g, rfl⟩ := hφ h; exact h3 g v hv

end ComapHom

variable {G : Type w} [Group G]

private theorem stabilizer_smul_dart_eq {T : GTree.{u, v} G} (g : G) (e : T.E) :
    MulAction.stabilizer G (g • e) =
      (MulAction.stabilizer G e).map (MulAut.conj g : G →* G) := by
  ext x
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map]
  refine ⟨fun hx ↦ ⟨g⁻¹ * x * g, by rw [mul_smul, mul_smul, hx, inv_smul_smul], by
    simp [MulAut.conj_apply]; group⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  change (g * y * g⁻¹) • (g • e) = g • e
  rw [mul_smul, mul_smul, inv_smul_smul, hy]

/-- A $G$-tree `T` is a **cyclic splitting relative to `ℋ`** if `T` is minimal and every dart
stabilizer of `T` is cyclic while every subgroup in `ℋ` is elliptic in `T`. -/
def IsCyclicSplitting (ℋ : Set (Subgroup G)) (T : GTree.{u, v} G) : Prop :=
  T.IsMinimal ∧ T.IsRelative (Group.cyclicSubgroupFamily G) ℋ

/-- Definitional unfolding of `TauCeti.GTree.IsCyclicSplitting`. -/
theorem isCyclicSplitting_def (ℋ : Set (Subgroup G)) (T : GTree.{u, v} G) :
    T.IsCyclicSplitting ℋ = (T.IsMinimal ∧ T.IsRelative (Group.cyclicSubgroupFamily G) ℋ) := by
  rfl

/-- Characterization of `TauCeti.GTree.IsCyclicSplitting`. -/
@[simp] theorem isCyclicSplitting_iff {ℋ : Set (Subgroup G)} {T : GTree.{u, v} G} :
    T.IsCyclicSplitting ℋ ↔ T.IsMinimal ∧ T.IsRelative (Group.cyclicSubgroupFamily G) ℋ :=
  Iff.rfl

/-- A cyclic splitting is minimal. -/
theorem IsCyclicSplitting.isMinimal {ℋ : Set (Subgroup G)} {T : GTree.{u, v} G}
    (hT : T.IsCyclicSplitting ℋ) : T.IsMinimal := hT.1

/-- A cyclic splitting is `(cyclicSubgroupFamily G, ℋ)`-relative. -/
theorem IsCyclicSplitting.isRelative {ℋ : Set (Subgroup G)} {T : GTree.{u, v} G}
    (hT : T.IsCyclicSplitting ℋ) : T.IsRelative (Group.cyclicSubgroupFamily G) ℋ := hT.2

/-- Every dart stabilizer of a cyclic splitting is cyclic. -/
theorem IsCyclicSplitting.isCyclic_stabilizer_dart {ℋ : Set (Subgroup G)} {T : GTree.{u, v} G}
    (hT : T.IsCyclicSplitting ℋ) (e : T.E) : IsCyclic (MulAction.stabilizer G e) :=
  hT.2.stabilizer_mem e

/-- Every subgroup in `ℋ` is elliptic in a cyclic splitting relative to `ℋ`. -/
theorem IsCyclicSplitting.isEllipticSubgroup {ℋ : Set (Subgroup G)} {T : GTree.{u, v} G}
    (hT : T.IsCyclicSplitting ℋ) {H : Subgroup G} (hH : H ∈ ℋ) : T.IsEllipticSubgroup H :=
  hT.2.isEllipticSubgroup hH

/-- Antitonicity of `TauCeti.GTree.IsCyclicSplitting` in the elliptic family `ℋ`. -/
theorem IsCyclicSplitting.mono_relative {ℋ ℋ' : Set (Subgroup G)} {T : GTree.{u, v} G}
    (hT : T.IsCyclicSplitting ℋ) (hℋ : ℋ' ⊆ ℋ) : T.IsCyclicSplitting ℋ' :=
  ⟨hT.1, hT.2.mono Set.Subset.rfl hℋ⟩

/-- Cyclic splittings are preserved under `TauCeti.GTree.collapse`. -/
theorem IsCyclicSplitting.collapse {ℋ : Set (Subgroup G)} {T : GTree.{u, v} G}
    (hT : T.IsCyclicSplitting ℋ) (S : Set T.E) (hS : ∀ e ∈ S, T.rev e ∈ S)
    (hG : ∀ g : G, ∀ e ∈ S, g • e ∈ S) : (T.collapse S hS hG).IsCyclicSplitting ℋ :=
  ⟨hT.1.collapse (S := S) (hS := hS) (hG := hG),
    hT.2.collapse (S := S) (hS := hS) (hG := hG)⟩

/-- Transporting a cyclic splitting along a group isomorphism `φ : G ≃* G'`. -/
theorem IsCyclicSplitting.mapGroupEquiv {G' : Type x} [Group G'] {ℋ : Set (Subgroup G)}
    {T : GTree.{u, v} G} (hT : T.IsCyclicSplitting ℋ) (φ : G ≃* G') :
    (T.mapGroupEquiv φ).IsCyclicSplitting ((fun H : Subgroup G ↦ H.map φ.toMonoidHom) '' ℋ) := by
  refine ⟨isMinimal_iff.mpr fun S hSne hSconv hSinv ↦ ?_, isRelative_iff.mpr ⟨fun e ↦ ?_, ?_⟩⟩
  · exact (isMinimal_iff.mp hT.1) S hSne (by simpa only [mapGroupEquiv_toSerreGraph] using hSconv)
      fun g v hv ↦ by
        have h1 := hSinv (φ g) v hv
        change (φ g) • (show (T.mapGroupEquiv φ).V from v) ∈ S at h1
        rwa [mapGroupEquiv_smul_vertex, MulEquiv.symm_apply_apply] at h1
  · rw [Group.mem_cyclicSubgroupFamily_iff, stabilizer_mapGroupEquiv_dart]
    exact Group.cyclicSubgroupFamily_map_mulEquiv φ (hT.isCyclic_stabilizer_dart _)
  · rintro K ⟨H, hH, rfl⟩
    rw [isEllipticSubgroup_iff_forall]
    obtain ⟨v, hv⟩ := isEllipticSubgroup_iff_forall.mp (hT.isEllipticSubgroup hH)
    refine ⟨v, fun k hk ↦ ?_⟩
    rw [Subgroup.mem_map] at hk; obtain ⟨h, hh, rfl⟩ := hk
    have hhv := hv h hh
    change (φ h) • (show (T.mapGroupEquiv φ).V from v) = v
    rwa [mapGroupEquiv_smul_vertex, MulEquiv.symm_apply_apply]

/-- Transporting cyclic edge stabilizers across Bass–Serre reconstruction: if `T` is reconstructed
via `L : T.Lifting` and every edge group of `L.quotientGraphOfGroups` is cyclic, then every dart
stabilizer of `T` is cyclic. -/
theorem Lifting.isCyclic_stabilizer_dart_of_quotient {T : GTree.{u, v} G} (L : T.Lifting)
    (hcyc : ∀ g : T.quotient.GeomEdge, IsCyclic (L.edgeStabilizer g)) (e : T.E) :
    IsCyclic (MulAction.stabilizer G e) := by
  let d₀ := TauCeti.SerreGraph.GeomEdge.out T.quotient
    (T.quotient.toGeomEdge (T.quotientMap.mapE e))
  have hy := hcyc (T.quotient.toGeomEdge (T.quotientMap.mapE e)); rw [L.edgeStabilizer_def] at hy
  have hgeom : T.quotient.toGeomEdge d₀ = T.quotient.toGeomEdge (T.quotientMap.mapE e) :=
    T.quotient.toGeomEdge_out _
  rcases T.quotient.toGeomEdge_eq_toGeomEdge_iff.mp hgeom with h_eq | h_rev
  · have horb : T.quotientMap.mapE e = T.quotientMap.mapE (L.dart d₀) := by
      rw [L.quotientMap_dart, h_eq]
    obtain ⟨g, hg⟩ := T.quotientMap_mapE_eq_iff.mp horb.symm
    rw [← hg, stabilizer_smul_dart_eq]; exact Group.cyclicSubgroupFamily_map_conj hy g
  · have horb : T.quotientMap.mapE e = T.quotientMap.mapE (T.rev (L.dart d₀)) := by
      rw [T.quotientMap.map_rev, L.quotientMap_dart, h_rev]
    obtain ⟨g, hg⟩ := T.quotientMap_mapE_eq_iff.mp horb.symm
    rw [← hg, stabilizer_smul_dart_eq, T.stabilizer_rev]
    exact Group.cyclicSubgroupFamily_map_conj hy g

end TauCeti.GTree

namespace Monoid.PushoutI

open TauCeti.GraphOfGroups TauCeti.SerreGraph

/-- Canonical spanning tree of the segment Serre graph `TauCeti.SerreGraph.segment`. -/
@[expose] noncomputable def segmentSpanningTree : segment.SpanningTree :=
  Classical.choice (segment.exists_spanningTree segment_isTree.connected)

private theorem mem_segmentSpanningTree_darts (e : segment.E) :
    e ∈ segmentSpanningTree.darts := by
  let p := segmentSpanningTree.path (false : segment.V) (true : segment.V)
  have hp_ne : Path.darts segment p ≠ [] := fun hnil ↦
    Bool.false_ne_true (Path.eq_of_darts_eq_nil segment p hnil)
  have hd_mem := segmentSpanningTree.mem_of_mem_darts_path (List.head_mem hp_ne)
  cases e <;> cases ha : (Path.darts segment p).head hp_ne <;> simp only [ha] at hd_mem
  exacts [hd_mem, segmentSpanningTree.rev_mem true hd_mem,
    segmentSpanningTree.rev_mem false hd_mem, hd_mem]

/-- Nonemptiness of the dart set of `Monoid.PushoutI.segmentSpanningTree`. -/
theorem segmentSpanningTree_darts_nonempty : segmentSpanningTree.darts.Nonempty :=
  ⟨false, mem_segmentSpanningTree_darts false⟩

section SegmentBassSerre

variable {A B : Type w} {C : Type x} [Group A] [Group B] [Group C]
  {f : C →* A} {g : C →* B} (hf : Function.Injective f) (hg : Function.Injective g)

/-- Canonical Bass–Serre tree of an amalgamated free product `A *_C B` (for injective inclusions
`f : C →* A` and `g : C →* B`) constructed from the universal tree of `segment f g hf hg`. -/
@[expose] noncomputable def segmentBassSerreGTree :
    TauCeti.GTree.{w, w} (PushoutI (segmentMaps f g hf hg)) :=
  ((segment f g hf hg).treeBassSerreGTree segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V)).mapGroupEquiv
    (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty)

/-- Definitional unfolding of `Monoid.PushoutI.segmentBassSerreGTree`. -/
theorem segmentBassSerreGTree_def :
    segmentBassSerreGTree hf hg =
      ((segment f g hf hg).treeBassSerreGTree segmentSpanningTree
        (false : TauCeti.SerreGraph.segment.V)).mapGroupEquiv
        (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty) := rfl

/-- Underlying Serre graph of `Monoid.PushoutI.segmentBassSerreGTree`. -/
theorem segmentBassSerreGTree_toSerreGraph :
    (segmentBassSerreGTree hf hg).toSerreGraph =
      @TauCeti.GTree.toSerreGraph _ TauCeti.GraphOfGroups.π₁.instGroup
        (bassSerreTree (segment f g hf hg) (false : TauCeti.SerreGraph.segment.V)) := rfl

/-- Left base vertex `A` of `segmentBassSerreGTree hf hg`. -/
noncomputable def segmentBassSerreLeftVertex : (segmentBassSerreGTree hf hg).V :=
  (segment f g hf hg).treeBaseVertex segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V) (false : TauCeti.SerreGraph.segment.V)

/-- Definitional unfolding of `Monoid.PushoutI.segmentBassSerreLeftVertex`. -/
theorem segmentBassSerreLeftVertex_def :
    segmentBassSerreLeftVertex hf hg =
      (segment f g hf hg).treeBaseVertex segmentSpanningTree
        (false : TauCeti.SerreGraph.segment.V) (false : TauCeti.SerreGraph.segment.V) := by rfl

/-- Right base vertex `B` of `segmentBassSerreGTree hf hg`. -/
noncomputable def segmentBassSerreRightVertex : (segmentBassSerreGTree hf hg).V :=
  (segment f g hf hg).treeBaseVertex segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V) (true : TauCeti.SerreGraph.segment.V)

/-- Definitional unfolding of `Monoid.PushoutI.segmentBassSerreRightVertex`. -/
theorem segmentBassSerreRightVertex_def :
    segmentBassSerreRightVertex hf hg =
      (segment f g hf hg).treeBaseVertex segmentSpanningTree
        (false : TauCeti.SerreGraph.segment.V) (true : TauCeti.SerreGraph.segment.V) := by rfl

/-- Base dart from left vertex `A` to right vertex `B` in `segmentBassSerreGTree hf hg`. -/
noncomputable def segmentBassSerreBaseDart : (segmentBassSerreGTree hf hg).E :=
  (segment f g hf hg).treeBaseDart segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V) (false : TauCeti.SerreGraph.segment.E)

/-- Definitional unfolding of `Monoid.PushoutI.segmentBassSerreBaseDart`. -/
theorem segmentBassSerreBaseDart_def :
    segmentBassSerreBaseDart hf hg =
      (segment f g hf hg).treeBaseDart segmentSpanningTree
        (false : TauCeti.SerreGraph.segment.V) (false : TauCeti.SerreGraph.segment.E) := by rfl

/-- Source of `segmentBassSerreBaseDart`. -/
@[simp] theorem segmentBassSerre_src_baseDart :
    (segmentBassSerreGTree hf hg).src (segmentBassSerreBaseDart hf hg) =
      segmentBassSerreLeftVertex hf hg :=
  (segment f g hf hg).treeBassSerre_src_baseDart segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V) (false : TauCeti.SerreGraph.segment.E)

/-- Target of `segmentBassSerreBaseDart`. -/
@[simp] theorem segmentBassSerre_tgt_baseDart :
    (segmentBassSerreGTree hf hg).tgt (segmentBassSerreBaseDart hf hg) =
      segmentBassSerreRightVertex hf hg :=
  (segment f g hf hg).treeBassSerre_tgt_baseDart_of_mem segmentSpanningTree
    (false : TauCeti.SerreGraph.segment.V)
    (mem_segmentSpanningTree_darts (false : TauCeti.SerreGraph.segment.E))

/-- Stabilizer of the left base vertex of `segmentBassSerreGTree` equals `(of false).range`. -/
@[simp] theorem stabilizer_segmentBassSerre_leftVertex :
    MulAction.stabilizer (PushoutI (segmentMaps f g hf hg)) (segmentBassSerreLeftVertex hf hg) =
      MonoidHom.range (G := A)
        (of (φ := segmentMaps f g hf hg) (false : TauCeti.SerreGraph.segment.V)) := by
  let a₀ : TauCeti.SerreGraph.segment.V := false
  have hst : MulAction.stabilizer (PushoutI (segmentMaps f g hf hg))
      (segmentBassSerreLeftVertex hf hg) =
      (MulAction.stabilizer (π₁Tree (segment f g hf hg) segmentSpanningTree.darts)
        ((segment f g hf hg).treeBaseVertex segmentSpanningTree a₀ a₀)).map
        (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty).toMonoidHom := by
    rw [segmentBassSerreLeftVertex_def]
    exact TauCeti.GTree.stabilizer_mapGroupEquiv_vertex
      ((segment f g hf hg).treeBassSerreGTree segmentSpanningTree a₀)
      (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty) _
  rw [hst, (segment f g hf hg).stabilizer_treeBaseVertex segmentSpanningTree a₀ a₀]
  ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨_, ⟨a, rfl⟩, h⟩ ↦ ⟨a, h ▸ (π₁Tree.equivPushoutI_of
    segmentSpanningTree_darts_nonempty a₀ a).symm⟩, fun ⟨a, h⟩ ↦ ⟨π₁Tree.of
    segmentSpanningTree.darts a₀ a, ⟨a, rfl⟩,
    (π₁Tree.equivPushoutI_of segmentSpanningTree_darts_nonempty a₀ a).trans h⟩⟩

/-- Stabilizer of the right base vertex of `segmentBassSerreGTree` equals `(of true).range`. -/
@[simp] theorem stabilizer_segmentBassSerre_rightVertex :
    MulAction.stabilizer (PushoutI (segmentMaps f g hf hg)) (segmentBassSerreRightVertex hf hg) =
      MonoidHom.range (G := B)
        (of (φ := segmentMaps f g hf hg) (true : TauCeti.SerreGraph.segment.V)) := by
  let a₀ : TauCeti.SerreGraph.segment.V := false; let b₁ : TauCeti.SerreGraph.segment.V := true
  have hst : MulAction.stabilizer (PushoutI (segmentMaps f g hf hg))
      (segmentBassSerreRightVertex hf hg) =
      (MulAction.stabilizer (π₁Tree (segment f g hf hg) segmentSpanningTree.darts)
        ((segment f g hf hg).treeBaseVertex segmentSpanningTree a₀ b₁)).map
        (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty).toMonoidHom := by
    rw [segmentBassSerreRightVertex_def]
    exact TauCeti.GTree.stabilizer_mapGroupEquiv_vertex
      ((segment f g hf hg).treeBassSerreGTree segmentSpanningTree a₀)
      (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty) _
  rw [hst, (segment f g hf hg).stabilizer_treeBaseVertex segmentSpanningTree a₀ b₁]
  ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨_, ⟨b, rfl⟩, h⟩ ↦ ⟨b, h ▸ (π₁Tree.equivPushoutI_of
    segmentSpanningTree_darts_nonempty b₁ b).symm⟩, fun ⟨b, h⟩ ↦ ⟨π₁Tree.of
    segmentSpanningTree.darts b₁ b, ⟨b, rfl⟩,
    (π₁Tree.equivPushoutI_of segmentSpanningTree_darts_nonempty b₁ b).trans h⟩⟩

/-- Stabilizer of the base dart of `segmentBassSerreGTree` equals `(base _).range`. -/
@[simp] theorem stabilizer_segmentBassSerre_baseDart :
    MulAction.stabilizer (PushoutI (segmentMaps f g hf hg)) (segmentBassSerreBaseDart hf hg) =
      (base (segmentMaps f g hf hg)).range := by
  let a₀ : TauCeti.SerreGraph.segment.V := false; let e₀ : TauCeti.SerreGraph.segment.E := false
  have hst : MulAction.stabilizer (PushoutI (segmentMaps f g hf hg))
      (segmentBassSerreBaseDart hf hg) =
      (MulAction.stabilizer (π₁Tree (segment f g hf hg) segmentSpanningTree.darts)
        ((segment f g hf hg).treeBaseDart segmentSpanningTree a₀ e₀)).map
        (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty).toMonoidHom := by
    rw [segmentBassSerreBaseDart_def]
    exact TauCeti.GTree.stabilizer_mapGroupEquiv_dart
      ((segment f g hf hg).treeBassSerreGTree segmentSpanningTree a₀)
      (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty) _
  rw [hst, (segment f g hf hg).stabilizer_treeBaseDart segmentSpanningTree a₀ e₀]
  have hbase_eq : ∀ c : C, (π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty)
      (π₁Tree.of segmentSpanningTree.darts a₀ (f c : (segment f g hf hg).vertexGroup a₀)) =
      base (segmentMaps f g hf hg) c := fun c ↦ by
    have heq := π₁Tree.equivPushoutI_of (f := f) (g := g) (hf := hf) (hg := hg)
      segmentSpanningTree_darts_nonempty a₀ (f c : (segment f g hf hg).vertexGroup a₀)
    have hbase := Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg) a₀ c
    rw [segmentMaps_false] at hbase; exact heq.trans hbase
  ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    let c' : C := c; refine ⟨c', ?_⟩
    rw [π₁Tree.edgeHom_apply, segment_α_false]; exact (hbase_eq c').symm
  · rintro ⟨c, rfl⟩
    let c' : (segment f g hf hg).edgeGroup (TauCeti.SerreGraph.segment.toGeomEdge e₀) := c
    refine ⟨π₁Tree.edgeHom segmentSpanningTree.darts e₀ c', ⟨c', rfl⟩, ?_⟩
    rw [π₁Tree.edgeHom_apply, segment_α_false]; exact hbase_eq c

/-- Every vertex of `segmentBassSerreGTree` lies in the orbit of the left or right base vertex. -/
theorem exists_smul_segmentBassSerre_vertex (v : (segmentBassSerreGTree hf hg).V) :
    (∃ γ : PushoutI (segmentMaps f g hf hg), γ • segmentBassSerreLeftVertex hf hg = v) ∨
    (∃ γ : PushoutI (segmentMaps f g hf hg), γ • segmentBassSerreRightVertex hf hg = v) := by
  let 𝔸 := segment f g hf hg; let a₀ : TauCeti.SerreGraph.segment.V := false
  let b₁ : TauCeti.SerreGraph.segment.V := true
  let v₀ : (𝔸.treeBassSerreGTree segmentSpanningTree a₀).V := v
  let e := π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty
  cases hv : (bassSerreProjection 𝔸 a₀).mapV v₀ with
  | false =>
    have horb : (bassSerreProjection 𝔸 a₀).mapV (𝔸.treeBaseVertex segmentSpanningTree a₀ a₀) =
        (bassSerreProjection 𝔸 a₀).mapV v₀ := by rw [hv, bassSerreProjection_mapV_treeBaseVertex]
    obtain ⟨γ, hγ⟩ := (𝔸.orbit_treeBassSerreVertex_eq_iff segmentSpanningTree a₀ _ _).mpr horb
    exact Or.inl ⟨e γ, by
      change e.symm (e γ) • 𝔸.treeBaseVertex segmentSpanningTree a₀ a₀ = v₀
      rw [MulEquiv.symm_apply_apply, hγ]⟩
  | true =>
    have horb : (bassSerreProjection 𝔸 a₀).mapV (𝔸.treeBaseVertex segmentSpanningTree a₀ b₁) =
        (bassSerreProjection 𝔸 a₀).mapV v₀ := by rw [hv, bassSerreProjection_mapV_treeBaseVertex]
    obtain ⟨γ, hγ⟩ := (𝔸.orbit_treeBassSerreVertex_eq_iff segmentSpanningTree a₀ _ _).mpr horb
    exact Or.inr ⟨e γ, by
      change e.symm (e γ) • 𝔸.treeBaseVertex segmentSpanningTree a₀ b₁ = v₀
      rw [MulEquiv.symm_apply_apply, hγ]⟩

/-- Every dart of `segmentBassSerreGTree` lies in the orbit of `segmentBassSerreBaseDart` or its
reversal. -/
theorem exists_smul_segmentBassSerre_dart (d : (segmentBassSerreGTree hf hg).E) :
    (∃ γ : PushoutI (segmentMaps f g hf hg), γ • segmentBassSerreBaseDart hf hg = d) ∨
    (∃ γ : PushoutI (segmentMaps f g hf hg),
      γ • (segmentBassSerreGTree hf hg).rev (segmentBassSerreBaseDart hf hg) = d) := by
  let 𝔸 := segment f g hf hg; let a₀ : TauCeti.SerreGraph.segment.V := false
  let e₀ : TauCeti.SerreGraph.segment.E := false; let e₁ : TauCeti.SerreGraph.segment.E := true
  let d₀ : (𝔸.treeBassSerreGTree segmentSpanningTree a₀).E := d
  let eq := π₁Tree.equivPushoutI f g hf hg segmentSpanningTree_darts_nonempty
  cases hd : (bassSerreProjection 𝔸 a₀).mapE d₀ with
  | false =>
    have horb : (bassSerreProjection 𝔸 a₀).mapE (𝔸.treeBaseDart segmentSpanningTree a₀ e₀) =
        (bassSerreProjection 𝔸 a₀).mapE d₀ := by rw [hd, bassSerreProjection_mapE_treeBaseDart]
    obtain ⟨γ, hγ⟩ := (𝔸.orbit_treeBassSerreDart_eq_iff segmentSpanningTree a₀ _ _).mpr horb
    exact Or.inl ⟨eq γ, by
      change eq.symm (eq γ) • 𝔸.treeBaseDart segmentSpanningTree a₀ e₀ = d₀
      rw [MulEquiv.symm_apply_apply, hγ]⟩
  | true =>
    have hrev : (𝔸.treeBassSerreGTree segmentSpanningTree a₀).rev
        (𝔸.treeBaseDart segmentSpanningTree a₀ e₀) = 𝔸.treeBaseDart segmentSpanningTree a₀ e₁ :=
      𝔸.treeBassSerre_rev_baseDart_of_mem segmentSpanningTree a₀
        (mem_segmentSpanningTree_darts e₀)
    have horb : (bassSerreProjection 𝔸 a₀).mapE (𝔸.treeBaseDart segmentSpanningTree a₀ e₁) =
        (bassSerreProjection 𝔸 a₀).mapE d₀ := by rw [hd, bassSerreProjection_mapE_treeBaseDart]
    obtain ⟨γ, hγ⟩ := (𝔸.orbit_treeBassSerreDart_eq_iff segmentSpanningTree a₀ _ _).mpr horb
    exact Or.inr ⟨eq γ, by
      change eq.symm (eq γ) •
        (𝔸.treeBassSerreGTree segmentSpanningTree a₀).rev
          (𝔸.treeBaseDart segmentSpanningTree a₀ e₀) = d₀
      rw [MulEquiv.symm_apply_apply, hrev, hγ]⟩

/-- When neither factor inclusion is surjective (`f.range ≠ ⊤` and `g.range ≠ ⊤`), the amalgam
tree `segmentBassSerreGTree hf hg` is minimal. -/
theorem isMinimal_segmentBassSerreGTree (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤) :
    (segmentBassSerreGTree hf hg).IsMinimal := by
  let T := segmentBassSerreGTree hf hg; let v₀ := segmentBassSerreLeftVertex hf hg
  let v₁ := segmentBassSerreRightVertex hf hg; let d₀ := segmentBassSerreBaseDart hf hg
  have hφ : ∀ v : TauCeti.SerreGraph.segment.V, Function.Injective (segmentMaps f g hf hg v) :=
    fun v ↦ by
      cases v
      · rw [segmentMaps_false]; exact hf
      · rw [segmentMaps_true]; exact hg
  rw [TauCeti.GTree.isMinimal_iff]; intro S ⟨w, hw⟩ hconv hinv
  have step01 : v₀ ∈ S → v₁ ∈ S := fun hv₀ ↦ by
    obtain ⟨b, hb⟩ : ∃ b : B, b ∉ g.range := by
      by_contra h; push Not at h; exact hg_ne (by ext z; simp [h z])
    let x : PushoutI (segmentMaps f g hf hg) :=
      of (φ := segmentMaps f g hf hg) (true : TauCeti.SerreGraph.segment.V) b
    have hxb : x • v₁ = v₁ := by
      rw [← MulAction.mem_stabilizer_iff, stabilizer_segmentBassSerre_rightVertex]; exact ⟨b, rfl⟩
    have hx_ne : x • T.rev d₀ ≠ T.rev d₀ := fun hrev ↦ by
      have hd : x ∈ MulAction.stabilizer (PushoutI (segmentMaps f g hf hg)) d₀ := by
        rw [← T.stabilizer_rev, MulAction.mem_stabilizer_iff]; exact hrev
      rw [stabilizer_segmentBassSerre_baseDart, MonoidHom.mem_range] at hd; obtain ⟨c, hc⟩ := hd
      have hbase := Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg)
        (true : TauCeti.SerreGraph.segment.V) c
      rw [segmentMaps_true] at hbase
      exact hb ⟨c, Monoid.PushoutI.of_injective hφ (true : TauCeti.SerreGraph.segment.V)
        (hbase.trans hc)⟩
    let h1 : Quiver.Hom v₀ v₁ :=
      ⟨d₀, segmentBassSerre_src_baseDart hf hg, segmentBassSerre_tgt_baseDart hf hg⟩
    let h2 : Quiver.Hom v₁ (x • v₀) := ⟨x • T.rev d₀,
      by rw [T.src_smul, T.src_rev, segmentBassSerre_tgt_baseDart, hxb],
      by rw [T.tgt_smul, T.tgt_rev, segmentBassSerre_src_baseDart]⟩
    have hd₀_mem : d₀ ∈ TauCeti.SerreGraph.Path.darts T.toSerreGraph
        ((Quiver.Path.nil.cons h1).cons h2) := by
      simp only [h1, h2, TauCeti.SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton,
        true_or, or_true]
    have htgt := hconv.tgt_mem hv₀ (hinv x v₀ hv₀)
      ((TauCeti.SerreGraph.Path.isReduced_cons_cons T.toSerreGraph Quiver.Path.nil h1 h2).mpr
        ⟨TauCeti.SerreGraph.Path.isReduced_toPath T.toSerreGraph h1, hx_ne⟩)
      hd₀_mem
    rwa [segmentBassSerre_tgt_baseDart] at htgt
  have step10 : v₁ ∈ S → v₀ ∈ S := fun hv₁ ↦ by
    obtain ⟨a, ha⟩ : ∃ a : A, a ∉ f.range := by
      by_contra h; push Not at h; exact hf_ne (by ext z; simp [h z])
    let x : PushoutI (segmentMaps f g hf hg) :=
      of (φ := segmentMaps f g hf hg) (false : TauCeti.SerreGraph.segment.V) a
    have hxa : x • v₀ = v₀ := by
      rw [← MulAction.mem_stabilizer_iff, stabilizer_segmentBassSerre_leftVertex]; exact ⟨a, rfl⟩
    have hx_ne : x • d₀ ≠ d₀ := fun hd_eq ↦ by
      have hd := MulAction.mem_stabilizer_iff.mpr hd_eq
      rw [stabilizer_segmentBassSerre_baseDart, MonoidHom.mem_range] at hd; obtain ⟨c, hc⟩ := hd
      have hbase := Monoid.PushoutI.of_apply_eq_base (segmentMaps f g hf hg)
        (false : TauCeti.SerreGraph.segment.V) c
      rw [segmentMaps_false] at hbase
      exact ha ⟨c, Monoid.PushoutI.of_injective hφ (false : TauCeti.SerreGraph.segment.V)
        (hbase.trans hc)⟩
    let h1 : Quiver.Hom v₁ v₀ := ⟨T.rev d₀, by rw [T.src_rev, segmentBassSerre_tgt_baseDart],
      by rw [T.tgt_rev, segmentBassSerre_src_baseDart]⟩
    let h2 : Quiver.Hom v₀ (x • v₁) := ⟨x • d₀,
      by rw [T.src_smul, segmentBassSerre_src_baseDart, hxa],
      by rw [T.tgt_smul, segmentBassSerre_tgt_baseDart]⟩
    have hrev_mem : T.rev d₀ ∈ TauCeti.SerreGraph.Path.darts T.toSerreGraph
        ((Quiver.Path.nil.cons h1).cons h2) := by
      simp only [h1, h2, TauCeti.SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton,
        true_or, or_true]
    have htgt := hconv.tgt_mem hv₁ (hinv x v₁ hv₁)
      ((TauCeti.SerreGraph.Path.isReduced_cons_cons T.toSerreGraph Quiver.Path.nil h1 h2).mpr
        ⟨TauCeti.SerreGraph.Path.isReduced_toPath T.toSerreGraph h1,
          by simpa only [h1, h2, T.rev_rev] using hx_ne⟩)
      hrev_mem
    rwa [T.tgt_rev, segmentBassSerre_src_baseDart] at htgt
  have hpair : v₀ ∈ S ∧ v₁ ∈ S := by
    rcases exists_smul_segmentBassSerre_vertex hf hg w with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    · have hv₀ : v₀ ∈ S := by have h := hinv γ⁻¹ (γ • v₀) hw; rwa [inv_smul_smul] at h
      exact ⟨hv₀, step01 hv₀⟩
    · have hv₁ : v₁ ∈ S := by have h := hinv γ⁻¹ (γ • v₁) hw; rwa [inv_smul_smul] at h
      exact ⟨step10 hv₁, hv₁⟩
  ext v; refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
  rcases exists_smul_segmentBassSerre_vertex hf hg v with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact hinv γ _ hpair.1
  · exact hinv γ _ hpair.2

/-- If `C` is cyclic and `f.range ≠ ⊤`, `g.range ≠ ⊤`, then `segmentBassSerreGTree hf hg` is a
cyclic splitting of `A *_C B` relative to any elliptic family `ℋ`. -/
theorem isCyclicSplitting_segmentBassSerreGTree [IsCyclic C]
    (hf_ne : f.range ≠ ⊤) (hg_ne : g.range ≠ ⊤)
    {ℋ : Set (Subgroup (PushoutI (segmentMaps f g hf hg)))}
    (hℋ : ∀ H ∈ ℋ, (segmentBassSerreGTree hf hg).IsEllipticSubgroup H) :
    (segmentBassSerreGTree hf hg).IsCyclicSplitting ℋ := by
  refine ⟨isMinimal_segmentBassSerreGTree hf hg hf_ne hg_ne,
    TauCeti.GTree.isRelative_iff.mpr ⟨fun d ↦ ?_, fun H hH ↦ hℋ H hH⟩⟩
  rw [Group.mem_cyclicSubgroupFamily_iff]
  have hbase_cyc : IsCyclic ↥(MulAction.stabilizer (PushoutI (segmentMaps f g hf hg))
      (segmentBassSerreBaseDart hf hg)) := by
    rw [stabilizer_segmentBassSerre_baseDart]
    exact isCyclic_of_surjective _ (base (segmentMaps f g hf hg)).rangeRestrict_surjective
  rcases exists_smul_segmentBassSerre_dart hf hg d with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · rw [TauCeti.GTree.stabilizer_smul_dart_eq]
    exact Group.cyclicSubgroupFamily_map_conj hbase_cyc γ
  · rw [TauCeti.GTree.stabilizer_smul_dart_eq, TauCeti.GTree.stabilizer_rev]
    exact Group.cyclicSubgroupFamily_map_conj hbase_cyc γ

end SegmentBassSerre

end Monoid.PushoutI

namespace HNNExtension

open TauCeti.GraphOfGroups
open TauCeti.SerreGraph (rose roseTree roseTree_darts)

section LoopBassSerre

variable {B : Type w} [Group B] {C₁ C₂ : Subgroup B} (φ : C₁ ≃* C₂)

private noncomputable abbrev loopA :
    GraphOfGroups.{0, 0, w, w} (rose Unit) :=
  loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
    (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective))

private theorem loopRangeEquiv_fwd_rel (a : C₁.subtype.range) :
    (HNNExtension.t : HNNExtension B C₁ C₂ φ) * HNNExtension.of (a : B) =
      HNNExtension.of (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
        (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective))
        a : B) * HNNExtension.t := by
  rcases a with ⟨_, ⟨c, rfl⟩⟩
  have hψ : (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
      (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective))
      (MonoidHom.ofInjective C₁.subtype_injective c) : B) = (φ c : B) := by
    rw [loopEquiv_ofInjective]; rfl
  change (HNNExtension.t : HNNExtension B C₁ C₂ φ) * HNNExtension.of (c : B) =
    HNNExtension.of (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
      (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective))
      (MonoidHom.ofInjective C₁.subtype_injective c) : B) * HNNExtension.t
  rw [hψ]; exact HNNExtension.t_mul_of c

private theorem loopRangeEquiv_bwd_rel (a : C₁) :
    (HNNExtension.t : HNNExtension B C₁.subtype.range (C₂.subtype.comp φ.toMonoidHom).range
        (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
          (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective)))) *
      HNNExtension.of (a : B) = HNNExtension.of ((φ a : C₂) : B) * HNNExtension.t := by
  have hφa : ((φ a : C₂) : B) = (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom)
      C₁.subtype_injective
      (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective))
      (MonoidHom.ofInjective C₁.subtype_injective a) : B) := by
    rw [loopEquiv_ofInjective]; rfl
  rw [hφa]; exact HNNExtension.t_mul_of (MonoidHom.ofInjective C₁.subtype_injective a)

private noncomputable def loopRangeEquiv :
    HNNExtension B C₁.subtype.range (C₂.subtype.comp φ.toMonoidHom).range
        (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
          (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective))) ≃*
      HNNExtension B C₁ C₂ φ :=
  MonoidHom.toMulEquiv
    (HNNExtension.lift HNNExtension.of HNNExtension.t (loopRangeEquiv_fwd_rel φ))
    (HNNExtension.lift HNNExtension.of HNNExtension.t (loopRangeEquiv_bwd_rel φ))
    (HNNExtension.hom_ext
      (by ext x; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, HNNExtension.lift_of])
      (by simp only [MonoidHom.comp_apply, MonoidHom.id_apply, HNNExtension.lift_t]))
    (HNNExtension.hom_ext
      (by ext x; simp only [MonoidHom.comp_apply, MonoidHom.id_apply, HNNExtension.lift_of])
      (by simp only [MonoidHom.comp_apply, MonoidHom.id_apply, HNNExtension.lift_t]))

private theorem loopRangeEquiv_of (b : B) :
    loopRangeEquiv φ (HNNExtension.of b) = HNNExtension.of b := by
  change (HNNExtension.lift HNNExtension.of HNNExtension.t (loopRangeEquiv_fwd_rel φ))
    (HNNExtension.of b) = HNNExtension.of b
  exact HNNExtension.lift_of ..

private theorem loopRangeEquiv_t : loopRangeEquiv φ HNNExtension.t = HNNExtension.t := by
  change (HNNExtension.lift HNNExtension.of HNNExtension.t (loopRangeEquiv_fwd_rel φ))
    HNNExtension.t = HNNExtension.t
  exact HNNExtension.lift_t ..

private noncomputable def loopπ₁Equiv :
    π₁Tree (loopA φ) (roseTree Unit).darts ≃* HNNExtension B C₁ C₂ φ :=
  (MulEquiv.cast (M := π₁Tree _) (roseTree_darts Unit)).trans
    ((π₁Tree.equivHNNExtension C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
      (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective))).trans
      (loopRangeEquiv φ))

private theorem loopπ₁Equiv_def :
    loopπ₁Equiv φ =
      (MulEquiv.cast (M := π₁Tree _) (roseTree_darts Unit)).trans
        ((π₁Tree.equivHNNExtension C₁.subtype (C₂.subtype.comp φ.toMonoidHom)
          C₁.subtype_injective (C₂.subtype_injective.comp
            (show Function.Injective φ.toMonoidHom from φ.injective))).trans
          (loopRangeEquiv φ)) := rfl

/-- Canonical Bass–Serre tree of an HNN extension `HNNExtension B C₁ C₂ φ` constructed from the
universal tree of the loop graph of groups. -/
@[expose] noncomputable def loopBassSerreGTree :
    TauCeti.GTree.{w, w} (HNNExtension B C₁ C₂ φ) :=
  ((loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
      (C₂.subtype_injective.comp
        (show Function.Injective φ.toMonoidHom from φ.injective))).treeBassSerreGTree
    (roseTree Unit) (default : (rose Unit).V)).comapHom
    (((MulEquiv.cast (M := π₁Tree _) (roseTree_darts Unit)).symm.toMonoidHom.comp
      (π₁Tree.equivHNNExtension C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
        (C₂.subtype_injective.comp
          (show Function.Injective φ.toMonoidHom from φ.injective))).symm.toMonoidHom).comp
      (HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
        have hφa : ((φ a : C₂) : B) = (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom)
            C₁.subtype_injective (C₂.subtype_injective.comp
              (show Function.Injective φ.toMonoidHom from φ.injective))
            (MonoidHom.ofInjective C₁.subtype_injective a) : B) := by
          rw [loopEquiv_ofInjective]; rfl
        rw [hφa]; exact HNNExtension.t_mul_of (MonoidHom.ofInjective C₁.subtype_injective a)))

/-- Definitional unfolding of `HNNExtension.loopBassSerreGTree`. -/
theorem loopBassSerreGTree_def :
    loopBassSerreGTree φ =
      ((loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
          (C₂.subtype_injective.comp
            (show Function.Injective φ.toMonoidHom from φ.injective))).treeBassSerreGTree
        (roseTree Unit) (default : (rose Unit).V)).comapHom
        (((MulEquiv.cast (M := π₁Tree _) (roseTree_darts Unit)).symm.toMonoidHom.comp
          (π₁Tree.equivHNNExtension C₁.subtype (C₂.subtype.comp φ.toMonoidHom)
            C₁.subtype_injective (C₂.subtype_injective.comp
              (show Function.Injective φ.toMonoidHom from φ.injective))).symm.toMonoidHom).comp
          (HNNExtension.lift HNNExtension.of HNNExtension.t fun a ↦ by
            have hφa : ((φ a : C₂) : B) = (loopEquiv C₁.subtype (C₂.subtype.comp φ.toMonoidHom)
                C₁.subtype_injective (C₂.subtype_injective.comp
                  (show Function.Injective φ.toMonoidHom from φ.injective))
                (MonoidHom.ofInjective C₁.subtype_injective a) : B) := by
              rw [loopEquiv_ofInjective]; rfl
            rw [hφa]; exact HNNExtension.t_mul_of (MonoidHom.ofInjective C₁.subtype_injective a)))
              :=
  rfl

/-- Underlying Serre graph of `HNNExtension.loopBassSerreGTree`. -/
theorem loopBassSerreGTree_toSerreGraph :
    (loopBassSerreGTree φ).toSerreGraph =
      (bassSerreTree (loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
        (C₂.subtype_injective.comp (show Function.Injective φ.toMonoidHom from φ.injective)))
        (default : (rose Unit).V)).toSerreGraph := rfl

/-- Base vertex of `loopBassSerreGTree φ`. -/
noncomputable def loopBassSerreBaseVertex : (loopBassSerreGTree φ).V :=
  (loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
    (C₂.subtype_injective.comp
      (show Function.Injective φ.toMonoidHom from φ.injective))).treeBaseVertex
    (roseTree Unit) (default : (rose Unit).V) (default : (rose Unit).V)

/-- Definitional unfolding of `HNNExtension.loopBassSerreBaseVertex`. -/
theorem loopBassSerreBaseVertex_def :
    loopBassSerreBaseVertex φ =
      (loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
        (C₂.subtype_injective.comp
          (show Function.Injective φ.toMonoidHom from φ.injective))).treeBaseVertex
        (roseTree Unit) (default : (rose Unit).V) (default : (rose Unit).V) := by rfl

/-- Base dart of `loopBassSerreGTree φ` (corresponding to `t⁻¹`). -/
noncomputable def loopBassSerreBaseDart : (loopBassSerreGTree φ).E :=
  (loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
    (C₂.subtype_injective.comp
      (show Function.Injective φ.toMonoidHom from φ.injective))).treeBaseDart
    (roseTree Unit) (default : (rose Unit).V) (((), true) : (rose Unit).E)

/-- Definitional unfolding of `HNNExtension.loopBassSerreBaseDart`. -/
theorem loopBassSerreBaseDart_def :
    loopBassSerreBaseDart φ =
      (loop C₁.subtype (C₂.subtype.comp φ.toMonoidHom) C₁.subtype_injective
        (C₂.subtype_injective.comp
          (show Function.Injective φ.toMonoidHom from φ.injective))).treeBaseDart
        (roseTree Unit) (default : (rose Unit).V) (((), true) : (rose Unit).E) := by rfl

/-- Source of `loopBassSerreBaseDart φ`. -/
@[simp] theorem loopBassSerreGTree_src_baseDart :
    (loopBassSerreGTree φ).src (loopBassSerreBaseDart φ) = loopBassSerreBaseVertex φ := by
  rw [loopBassSerreBaseDart_def, loopBassSerreBaseVertex_def]
  exact (loopA φ).treeBassSerre_src_baseDart (roseTree Unit)
    (default : (rose Unit).V) (((), true) : (rose Unit).E)

/-- Target of `loopBassSerreBaseDart φ`. -/
@[simp] theorem loopBassSerreGTree_tgt_baseDart :
    (loopBassSerreGTree φ).tgt (loopBassSerreBaseDart φ) =
      (HNNExtension.t⁻¹ : HNNExtension B C₁ C₂ φ) • loopBassSerreBaseVertex φ := by
  let T₀ := roseTree Unit; let a₀ : (rose Unit).V := default; let e₀ : (rose Unit).E := ((), true)
  have hcast : ∀ T' : Set (rose Unit).E, (h : T' = ∅) →
      MulEquiv.cast (M := π₁Tree (loopA φ)) h (π₁Tree.edge T' e₀) = π₁Tree.edge ∅ e₀ := by
    intro T' h; cases h; rfl
  have hedge : loopπ₁Equiv φ (π₁Tree.edge (𝔸 := loopA φ) T₀.darts e₀) =
      (HNNExtension.t⁻¹ : HNNExtension B C₁ C₂ φ) := by
    rw [loopπ₁Equiv_def, MulEquiv.trans_apply, MulEquiv.trans_apply, hcast _ (roseTree_darts Unit),
      π₁Tree.equivHNNExtension_edge_true C₁.subtype (C₂.subtype.comp φ.toMonoidHom)
        C₁.subtype_injective _, map_inv, loopRangeEquiv_t]
  rw [loopBassSerreBaseDart_def, loopBassSerreBaseVertex_def]
  change ((loopA φ).treeBassSerreGTree T₀ a₀).tgt ((loopA φ).treeBaseDart T₀ a₀ e₀) =
    (loopπ₁Equiv φ).symm (HNNExtension.t⁻¹ : HNNExtension B C₁ C₂ φ) •
      (loopA φ).treeBaseVertex T₀ a₀ a₀
  rw [(loopA φ).treeBassSerre_tgt_baseDart T₀ a₀ e₀,
    (MulEquiv.symm_apply_eq (loopπ₁Equiv φ)).mpr hedge.symm]; rfl

private theorem loopCastEquiv_of (b : B) :
    loopπ₁Equiv φ (π₁Tree.of (roseTree Unit).darts (default : (rose Unit).V) b) =
      HNNExtension.of b := by
  have hcast : ∀ T' : Set (rose Unit).E, (h : T' = ∅) →
      MulEquiv.cast (M := π₁Tree (loopA φ)) h (π₁Tree.of T' (default : (rose Unit).V) b) =
        π₁Tree.of ∅ (() : (rose Unit).V) b := by
    intro T' h; cases h; rfl
  rw [loopπ₁Equiv_def, MulEquiv.trans_apply, MulEquiv.trans_apply, hcast _ (roseTree_darts Unit),
    π₁Tree.equivHNNExtension_of C₁.subtype (C₂.subtype.comp φ.toMonoidHom)
      C₁.subtype_injective _ b, loopRangeEquiv_of]

/-- Stabilizer of the base vertex of `loopBassSerreGTree φ` equals `HNNExtension.of.range`. -/
@[simp] theorem stabilizer_loopBassSerre_baseVertex :
    MulAction.stabilizer (HNNExtension B C₁ C₂ φ) (loopBassSerreBaseVertex φ) =
      (HNNExtension.of (φ := φ)).range := by
  let v₀ : (rose Unit).V := default
  have hst : MulAction.stabilizer (HNNExtension B C₁ C₂ φ) (loopBassSerreBaseVertex φ) =
      (MulAction.stabilizer (π₁Tree (loopA φ) (roseTree Unit).darts)
        ((loopA φ).treeBaseVertex (roseTree Unit) v₀ v₀)).map (loopπ₁Equiv φ).toMonoidHom := by
    rw [loopBassSerreBaseVertex_def]
    exact TauCeti.GTree.stabilizer_mapGroupEquiv_vertex
      ((loopA φ).treeBassSerreGTree (roseTree Unit) v₀) (loopπ₁Equiv φ) _
  rw [hst, (loopA φ).stabilizer_treeBaseVertex]
  ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨_, ⟨b, rfl⟩, h⟩ ↦ ⟨b, h ▸ (loopCastEquiv_of φ b).symm⟩, fun ⟨b, h⟩ ↦
    ⟨π₁Tree.of (roseTree Unit).darts v₀ b, ⟨b, rfl⟩, (loopCastEquiv_of φ b).trans h⟩⟩

/-- Stabilizer of the base dart `((), true)` of `loopBassSerreGTree φ` equals
`(HNNExtension.of.comp C₁.subtype).range`. -/
@[simp] theorem stabilizer_loopBassSerre_baseDart :
    MulAction.stabilizer (HNNExtension B C₁ C₂ φ) (loopBassSerreBaseDart φ) =
      (HNNExtension.of.comp C₁.subtype : C₁ →* HNNExtension B C₁ C₂ φ).range := by
  let v₀ : (rose Unit).V := default; let e₀ : (rose Unit).E := ((), true)
  have hst : MulAction.stabilizer (HNNExtension B C₁ C₂ φ) (loopBassSerreBaseDart φ) =
      (MulAction.stabilizer (π₁Tree (loopA φ) (roseTree Unit).darts)
        ((loopA φ).treeBaseDart (roseTree Unit) v₀ e₀)).map (loopπ₁Equiv φ).toMonoidHom := by
    rw [loopBassSerreBaseDart_def]
    exact TauCeti.GTree.stabilizer_mapGroupEquiv_dart
      ((loopA φ).treeBassSerreGTree (roseTree Unit) v₀) (loopπ₁Equiv φ) _
  rw [hst, (loopA φ).stabilizer_treeBaseDart]
  ext x; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom,
    MonoidHom.comp_apply, Subgroup.coe_subtype]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    let c' : ↥C₁ := c; refine ⟨c', ?_⟩
    rw [π₁Tree.edgeHom_apply]
    change HNNExtension.of (c' : B) = loopπ₁Equiv φ
      (π₁Tree.of (roseTree Unit).darts default ((loopA φ).α ((), true) c'))
    rw [loop_α_true]; exact (loopCastEquiv_of φ (c' : B)).symm
  · rintro ⟨c, rfl⟩
    let c' : (loopA φ).edgeGroup ((rose Unit).toGeomEdge e₀) := c
    refine ⟨π₁Tree.edgeHom (roseTree Unit).darts e₀ c', ⟨c', rfl⟩, ?_⟩
    rw [π₁Tree.edgeHom_apply]
    change loopπ₁Equiv φ (π₁Tree.of (roseTree Unit).darts default ((loopA φ).α ((), true) c')) =
      HNNExtension.of (c : B)
    rw [loop_α_true]; exact loopCastEquiv_of φ (c : B)

/-- Every vertex of `loopBassSerreGTree φ` lies in the `HNNExtension B C₁ C₂ φ`-orbit of
`loopBassSerreBaseVertex φ`. -/
theorem exists_smul_loopBassSerre_vertex (v : (loopBassSerreGTree φ).V) :
    ∃ γ : HNNExtension B C₁ C₂ φ, γ • loopBassSerreBaseVertex φ = v := by
  let a₀ : (rose Unit).V := default; let v₀ : ((loopA φ).treeBassSerreGTree (roseTree Unit) a₀).V :=
    v
  have horb : (bassSerreProjection (loopA φ) a₀).mapV
      ((loopA φ).treeBaseVertex (roseTree Unit) a₀ a₀) =
      (bassSerreProjection (loopA φ) a₀).mapV v₀ := by
    rw [bassSerreProjection_mapV_treeBaseVertex]; exact Subsingleton.elim _ _
  obtain ⟨γ, hγ⟩ := ((loopA φ).orbit_treeBassSerreVertex_eq_iff (roseTree Unit) a₀ _ _).mpr horb
  exact ⟨loopπ₁Equiv φ γ, by
    change (loopπ₁Equiv φ).symm (loopπ₁Equiv φ γ) •
      (loopA φ).treeBaseVertex (roseTree Unit) a₀ a₀ = v₀
    rw [MulEquiv.symm_apply_apply, hγ]⟩

/-- Every dart of `loopBassSerreGTree φ` lies in the orbit of `loopBassSerreBaseDart φ` or its
reversal. -/
theorem exists_smul_loopBassSerre_dart (d : (loopBassSerreGTree φ).E) :
    (∃ γ : HNNExtension B C₁ C₂ φ, γ • loopBassSerreBaseDart φ = d) ∨
    (∃ γ : HNNExtension B C₁ C₂ φ, γ • (loopBassSerreGTree φ).rev (loopBassSerreBaseDart φ) =
      d) := by
  let T₀ := roseTree Unit; let a₀ : (rose Unit).V := default
  let eFalse : (rose Unit).E := ((), false); let eTrue : (rose Unit).E := ((), true)
  let d₀ : ((loopA φ).treeBassSerreGTree T₀ a₀).E := d
  cases hd : (bassSerreProjection (loopA φ) a₀).mapE d₀ with
  | mk u b =>
    cases u; cases b
    · have horb : (bassSerreProjection (loopA φ) a₀).mapE ((loopA φ).treeBaseDart T₀ a₀ eFalse) =
          (bassSerreProjection (loopA φ) a₀).mapE d₀ := by
        rw [hd, bassSerreProjection_mapE_treeBaseDart]
      obtain ⟨γ, hγ⟩ := ((loopA φ).orbit_treeBassSerreDart_eq_iff T₀ a₀ _ _).mpr horb
      have hrev_e : (rose Unit).rev eTrue = eFalse := rfl
      refine Or.inr ⟨loopπ₁Equiv φ (γ * (π₁Tree.edge (𝔸 := loopA φ) T₀.darts eTrue)⁻¹), ?_⟩
      change (loopπ₁Equiv φ).symm _ • ((loopA φ).treeBassSerreGTree T₀ a₀).rev
        ((loopA φ).treeBaseDart T₀ a₀ eTrue) = d₀
      rw [MulEquiv.symm_apply_apply, (loopA φ).treeBassSerre_rev_baseDart T₀ a₀ eTrue,
        hrev_e, mul_smul, inv_smul_smul, hγ]
    · have horb : (bassSerreProjection (loopA φ) a₀).mapE ((loopA φ).treeBaseDart T₀ a₀ eTrue) =
          (bassSerreProjection (loopA φ) a₀).mapE d₀ := by
        rw [hd, bassSerreProjection_mapE_treeBaseDart]
      obtain ⟨γ, hγ⟩ := ((loopA φ).orbit_treeBassSerreDart_eq_iff T₀ a₀ _ _).mpr horb
      exact Or.inl ⟨loopπ₁Equiv φ γ, by
        change (loopπ₁Equiv φ).symm (loopπ₁Equiv φ γ) • (loopA φ).treeBaseDart T₀ a₀ eTrue = d₀
        rw [MulEquiv.symm_apply_apply, hγ]⟩

/-- `loopBassSerreGTree φ` is always minimal (since the group acts transitively on vertices). -/
theorem isMinimal_loopBassSerreGTree : (loopBassSerreGTree φ).IsMinimal := by
  rw [TauCeti.GTree.isMinimal_iff]; intro S ⟨v₀, hv₀⟩ _ hinv; ext v
  refine ⟨fun _ ↦ Set.mem_univ v, fun _ ↦ ?_⟩
  obtain ⟨γ₀, hγ₀⟩ := exists_smul_loopBassSerre_vertex φ v₀
  obtain ⟨γ₁, hγ₁⟩ := exists_smul_loopBassSerre_vertex φ v
  have hbase : loopBassSerreBaseVertex φ ∈ S := by
    have h1 := hinv γ₀⁻¹ v₀ hv₀; rwa [← hγ₀, inv_smul_smul] at h1
  have hv := hinv γ₁ _ hbase; rwa [hγ₁] at hv

/-- If `C₁` is cyclic, then `loopBassSerreGTree φ` is a cyclic splitting of `HNNExtension B C₁ C₂ φ`
relative to any elliptic family `ℋ`. -/
theorem isCyclicSplitting_loopBassSerreGTree [IsCyclic C₁]
    {ℋ : Set (Subgroup (HNNExtension B C₁ C₂ φ))}
    (hℋ : ∀ H ∈ ℋ, (loopBassSerreGTree φ).IsEllipticSubgroup H) :
    (loopBassSerreGTree φ).IsCyclicSplitting ℋ := by
  refine ⟨isMinimal_loopBassSerreGTree φ,
    TauCeti.GTree.isRelative_iff.mpr ⟨fun d ↦ ?_, fun H hH ↦ hℋ H hH⟩⟩
  rw [Group.mem_cyclicSubgroupFamily_iff]
  have hbase_cyc : IsCyclic ↥(MulAction.stabilizer (HNNExtension B C₁ C₂ φ)
      (loopBassSerreBaseDart φ)) := by
    rw [stabilizer_loopBassSerre_baseDart]
    exact isCyclic_of_surjective _ (HNNExtension.of.comp C₁.subtype).rangeRestrict_surjective
  rcases exists_smul_loopBassSerre_dart φ d with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · rw [TauCeti.GTree.stabilizer_smul_dart_eq]
    exact Group.cyclicSubgroupFamily_map_conj hbase_cyc γ
  · rw [TauCeti.GTree.stabilizer_smul_dart_eq, TauCeti.GTree.stabilizer_rev]
    exact Group.cyclicSubgroupFamily_map_conj hbase_cyc γ

end LoopBassSerre

end HNNExtension

namespace TauCeti.GraphOfGroups

/-- On `𝔸.treeBassSerreGTree S a`, if every edge group `𝔸.edgeGroup g` is cyclic, then the tree is
`(cyclicSubgroupFamily, ℋ)`-relative whenever every subgroup in `ℋ` is elliptic. -/
theorem isRelative_cyclic_treeBassSerreGTree
    {Γ : TauCeti.SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ)
    (S : Γ.SpanningTree) (a : Γ.V) (hcyc : ∀ g : Γ.GeomEdge, IsCyclic (𝔸.edgeGroup g))
    {ℋ : Set (Subgroup (π₁Tree 𝔸 S.darts))}
    (hℋ : ∀ H ∈ ℋ, (𝔸.treeBassSerreGTree S a).IsEllipticSubgroup H) :
    (𝔸.treeBassSerreGTree S a).IsRelative (Group.cyclicSubgroupFamily (π₁Tree 𝔸 S.darts)) ℋ := by
  refine TauCeti.GTree.isRelative_iff.mpr ⟨fun d ↦ ?_, fun H hH ↦ hℋ H hH⟩
  rw [Group.mem_cyclicSubgroupFamily_iff]
  induction d using 𝔸.bassSerreTree_dart_induction_on a with | h e p =>
  rw [← 𝔸.treeDartMk_def S a e p]
  have horb : (bassSerreProjection 𝔸 a).mapE (𝔸.treeDartMk S a e p) =
      (bassSerreProjection 𝔸 a).mapE (𝔸.treeBaseDart S a e) := by
    rw [treeDartMk_def, bassSerreProjection_mapE_bassSerreDart, Γ.dart_val,
      bassSerreProjection_mapE_treeBaseDart]
  obtain ⟨γ, hγ⟩ := (𝔸.orbit_treeBassSerreDart_eq_iff S a _ _).mpr horb.symm
  rw [← hγ, TauCeti.GTree.stabilizer_smul_dart_eq, 𝔸.stabilizer_treeBaseDart S a e]
  have : IsCyclic (𝔸.edgeGroup (Γ.toGeomEdge e)) := hcyc (Γ.toGeomEdge e)
  exact Group.cyclicSubgroupFamily_map_conj (isCyclic_of_surjective _
    (π₁Tree.edgeHom (𝔸 := 𝔸) S.darts e).rangeRestrict_surjective) γ

end TauCeti.GraphOfGroups

/-! ### 3. Collapses, Compatibility, and Common Refinements -/

namespace TauCeti.GTree

variable {G : Type w} [Group G]

/-- Two $G$-trees `T₁` and `T₂` are **$G$-equivariantly isomorphic** if there exists a Serre-graph
isomorphism between their underlying trees preserving the $G$-action on vertices and darts. -/
def IsEquivIso (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) : Prop :=
  ∃ φ : T₁.toSerreGraph.Iso T₂.toSerreGraph,
    (∀ g : G, ∀ v : T₁.V, φ.equivV (g • v) = g • φ.equivV v) ∧
    (∀ g : G, ∀ e : T₁.E, φ.equivE (g • e) = g • φ.equivE e)

/-- Definitional unfolding of `TauCeti.GTree.IsEquivIso`. -/
theorem isEquivIso_def (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) :
    T₁.IsEquivIso T₂ =
      (∃ φ : T₁.toSerreGraph.Iso T₂.toSerreGraph,
        (∀ g : G, ∀ v : T₁.V, φ.equivV (g • v) = g • φ.equivV v) ∧
        (∀ g : G, ∀ e : T₁.E, φ.equivE (g • e) = g • φ.equivE e)) := by rfl

/-- Characterization of `TauCeti.GTree.IsEquivIso`. -/
@[simp] theorem isEquivIso_iff {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G} :
    T₁.IsEquivIso T₂ ↔
      ∃ φ : T₁.toSerreGraph.Iso T₂.toSerreGraph,
        (∀ g : G, ∀ v : T₁.V, φ.equivV (g • v) = g • φ.equivV v) ∧
        (∀ g : G, ∀ e : T₁.E, φ.equivE (g • e) = g • φ.equivE e) := Iff.rfl

/-- Reflexivity of `TauCeti.GTree.IsEquivIso`. -/
theorem IsEquivIso.refl (T : GTree.{u, v} G) : T.IsEquivIso T :=
  ⟨SerreGraph.Iso.refl T.toSerreGraph, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `TauCeti.GTree.IsEquivIso`. -/
theorem IsEquivIso.symm {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (h : T₁.IsEquivIso T₂) : T₂.IsEquivIso T₁ := by
  obtain ⟨φ, hV, hE⟩ := h
  refine ⟨φ.symm, fun g v ↦ φ.equivV.injective ?_, fun g e ↦ φ.equivE.injective ?_⟩
  · simp only [SerreGraph.Iso.symm_equivV, Equiv.apply_symm_apply, hV]
  · simp only [SerreGraph.Iso.symm_equivE, Equiv.apply_symm_apply, hE]

/-- Equivariantly isomorphic $G$-trees dominate each other. -/
theorem IsEquivIso.dominates {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (h : T₁.IsEquivIso T₂) : T₁.Dominates T₂ :=
  let ⟨φ, hV, _⟩ := h; dominates_iff_nonempty.mpr ⟨⟨φ.equivV, hV⟩⟩

/-- Equivariantly isomorphic $G$-trees lie in the same deformation space. -/
theorem IsEquivIso.sameDeformationSpace {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (h : T₁.IsEquivIso T₂) : T₁.SameDeformationSpace T₂ :=
  sameDeformationSpace_iff.mpr ⟨h.dominates, h.symm.dominates⟩

/-- A $G$-tree `T₂` is a **collapse** of `T₁` (`T₁.IsCollapseOf T₂`) if collapsing a $G$-invariant
reversal-closed subset of darts `S ⊆ T₁.E` produces a $G$-tree equivariantly isomorphic to `T₂`. -/
def IsCollapseOf (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) : Prop :=
  ∃ (S : Set T₁.E) (hS : ∀ e ∈ S, T₁.rev e ∈ S) (hG : ∀ g : G, ∀ e ∈ S, g • e ∈ S),
    (T₁.collapse S hS hG).IsEquivIso T₂

/-- Definitional unfolding of `TauCeti.GTree.IsCollapseOf`. -/
theorem isCollapseOf_def (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) :
    T₁.IsCollapseOf T₂ =
      (∃ (S : Set T₁.E) (hS : ∀ e ∈ S, T₁.rev e ∈ S) (hG : ∀ g : G, ∀ e ∈ S, g • e ∈ S),
        (T₁.collapse S hS hG).IsEquivIso T₂) := by rfl

/-- Characterization of `TauCeti.GTree.IsCollapseOf`. -/
@[simp] theorem isCollapseOf_iff {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G} :
    T₁.IsCollapseOf T₂ ↔
      ∃ (S : Set T₁.E) (hS : ∀ e ∈ S, T₁.rev e ∈ S) (hG : ∀ g : G, ∀ e ∈ S, g • e ∈ S),
        (T₁.collapse S hS hG).IsEquivIso T₂ := Iff.rfl

/-- Every $G$-tree is a trivial (empty-set) collapse of itself. -/
theorem IsCollapseOf.refl (T : GTree.{u, v} G) : T.IsCollapseOf T := by
  have hS : ∀ e ∈ (∅ : Set T.E), T.rev e ∈ (∅ : Set T.E) := fun _ h ↦ h
  have hG : ∀ g : G, ∀ e ∈ (∅ : Set T.E), g • e ∈ (∅ : Set T.E) := fun _ _ h ↦ h
  let fV := Equiv.ofBijective (T.collapseHom ∅ hS hG)
    ⟨T.collapseHom_empty_injective hS hG, T.collapseHom_surjective ∅ hS hG⟩
  let eqE : (T.collapse ∅ hS hG).E ≃ T.E :=
    ⟨Subtype.val, fun e ↦ ⟨e, Set.notMem_empty e⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  have heqV_mk : ∀ a : T.V, fV.symm (T.collapseHom ∅ hS hG a) = a := fun a ↦ fV.symm_apply_apply a
  have heqV_inv : ∀ x : (T.collapse ∅ hS hG).V, T.collapseHom ∅ hS hG (fV.symm x) = x :=
    fun x ↦ fV.apply_symm_apply x
  refine ⟨∅, hS, hG, ⟨fV.symm, eqE, fun e ↦ ?_, fun e ↦ (T.collapse_rev_val ∅ hS hG e).symm⟩,
    fun g x ↦ ?_, fun g e ↦ T.collapse_smul_val ∅ hS hG g e⟩
  · change T.src e.1 = fV.symm ((T.collapse ∅ hS hG).src e)
    rw [T.collapse_src ∅ hS hG e, heqV_mk]
  · change fV.symm (g • x) = g • fV.symm x
    nth_rw 1 [← heqV_inv x]; rw [← (T.collapseHom ∅ hS hG).map_smul, heqV_mk]

/-- If `T₁` collapses to `T₂`, then `T₁` dominates `T₂`. -/
theorem IsCollapseOf.dominates {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (h : T₁.IsCollapseOf T₂) : T₁.Dominates T₂ :=
  let ⟨S, hS, hG, hφ⟩ := h; (T₁.dominates_collapse S hS hG).trans hφ.dominates

/-- Collapses preserve minimality. -/
theorem IsCollapseOf.isMinimal {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (hcol : T₁.IsCollapseOf T₂) (hmin : T₁.IsMinimal) : T₂.IsMinimal := by
  obtain ⟨S, hS, hG, φ, hV, _⟩ := hcol
  have hcm := hmin.collapse (S := S) (hS := hS) (hG := hG); rw [isMinimal_iff] at hcm ⊢
  intro U ⟨y₀, hy₀⟩ hUconv hUinv
  have hpre_conv : (T₁.collapse S hS hG).IsConvex (φ.equivV ⁻¹' U) :=
    SerreGraph.isConvex_iff.mpr fun a ha b hb p hp e he ↦ by
      have hp' := φ.toHom.isReduced_mapPath (fun _ _ _ h ↦ φ.equivE.injective h) p hp
      have he' : φ.equivE e ∈ SerreGraph.Path.darts T₂.toSerreGraph (φ.toHom.toPrefunctor.mapPath p)
        := by rw [φ.toHom.darts_mapPath, List.mem_map]; exact ⟨e, he, rfl⟩
      change φ.equivV ((T₁.collapse S hS hG).src e) ∈ U
      rw [← φ.map_src e]; exact hUconv.src_mem ha hb hp' he'
  have huniv := hcm (φ.equivV ⁻¹' U) ⟨φ.equivV.symm y₀, by simp [hy₀]⟩ hpre_conv fun g x hx ↦ by
    change φ.equivV (g • x) ∈ U; rw [hV]; exact hUinv g _ hx
  ext y; refine ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ ?_⟩
  have hmem : φ.equivV.symm y ∈ φ.equivV ⁻¹' U := by rw [huniv]; trivial
  simpa only [Set.mem_preimage, Equiv.apply_symm_apply] using hmem

/-- Every dart stabilizer of a collapse `T₂` is literally equal to a dart stabilizer of `T₁`. -/
theorem IsCollapseOf.exists_stabilizer_dart_eq {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (hcol : T₁.IsCollapseOf T₂) (e₂ : T₂.E) :
    ∃ e₁ : T₁.E, MulAction.stabilizer G e₂ = MulAction.stabilizer G e₁ := by
  obtain ⟨S, hS, hG, φ, _, hE⟩ := hcol; let d := φ.equivE.symm e₂; refine ⟨d.1, ?_⟩
  rw [← stabilizer_collapse_dart (T := T₁) (S := S) (hS := hS) (hG := hG) d]
  ext g; simp only [MulAction.mem_stabilizer_iff]
  exact ⟨fun hg ↦ φ.equivE.injective (by rw [hE, Equiv.apply_symm_apply, hg]), fun hg ↦ by
    have := congrArg φ.equivE hg; rwa [hE, Equiv.apply_symm_apply] at this⟩

/-- Collapses preserve `(𝒜, ℋ)`-relativity whenever `T₁` is `(𝒜, ℋ)`-relative. -/
theorem IsCollapseOf.isRelative {𝒜 ℋ : Set (Subgroup G)} {T₁ : GTree.{u₁, v₁} G}
    {T₂ : GTree.{u₂, v₂} G} (hcol : T₁.IsCollapseOf T₂) (hr : T₁.IsRelative 𝒜 ℋ) :
    T₂.IsRelative 𝒜 ℋ := by
  rw [isRelative_iff]
  refine ⟨fun e₂ ↦ ?_, fun H hH ↦ hcol.dominates.isEllipticSubgroup (hr.isEllipticSubgroup hH)⟩
  obtain ⟨e₁, heq⟩ := hcol.exists_stabilizer_dart_eq e₂; rw [heq]; exact hr.stabilizer_mem e₁

/-- Collapses preserve cyclic splittings. -/
theorem IsCollapseOf.isCyclicSplitting {ℋ : Set (Subgroup G)} {T₁ : GTree.{u₁, v₁} G}
    {T₂ : GTree.{u₂, v₂} G} (hcol : T₁.IsCollapseOf T₂) (hT : T₁.IsCyclicSplitting ℋ) :
    T₂.IsCyclicSplitting ℋ :=
  ⟨hcol.isMinimal hT.1, hcol.isRelative hT.2⟩

/-- Two $G$-trees `T₁` and `T₂` are **elliptically compatible** if every dart stabilizer of `T₁` is
elliptic in `T₂` and every dart stabilizer of `T₂` is elliptic in `T₁`. -/
def IsEllipticCompatible (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) : Prop :=
  (∀ e₁ : T₁.E, T₂.IsEllipticSubgroup (MulAction.stabilizer G e₁)) ∧
  (∀ e₂ : T₂.E, T₁.IsEllipticSubgroup (MulAction.stabilizer G e₂))

/-- Definitional unfolding of `TauCeti.GTree.IsEllipticCompatible`. -/
theorem isEllipticCompatible_def (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) :
    T₁.IsEllipticCompatible T₂ =
      ((∀ e₁ : T₁.E, T₂.IsEllipticSubgroup (MulAction.stabilizer G e₁)) ∧
        (∀ e₂ : T₂.E, T₁.IsEllipticSubgroup (MulAction.stabilizer G e₂))) := by rfl

/-- Characterization of `TauCeti.GTree.IsEllipticCompatible`. -/
@[simp] theorem isEllipticCompatible_iff {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G} :
    T₁.IsEllipticCompatible T₂ ↔
      (∀ e₁ : T₁.E, T₂.IsEllipticSubgroup (MulAction.stabilizer G e₁)) ∧
      (∀ e₂ : T₂.E, T₁.IsEllipticSubgroup (MulAction.stabilizer G e₂)) := Iff.rfl

/-- Symmetry of `TauCeti.GTree.IsEllipticCompatible`. -/
theorem IsEllipticCompatible.symm {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (h : T₁.IsEllipticCompatible T₂) : T₂.IsEllipticCompatible T₁ := ⟨h.2, h.1⟩

/-- If `T₁` collapses to `T₂`, then `T₁` and `T₂` are elliptically compatible. -/
theorem IsCollapseOf.isEllipticCompatible {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (hcol : T₁.IsCollapseOf T₂) : T₁.IsEllipticCompatible T₂ := by
  refine ⟨fun e₁ ↦ hcol.dominates.isEllipticSubgroup (T₁.isEllipticSubgroup_stabilizer_dart e₁),
    fun e₂ ↦ ?_⟩
  obtain ⟨e₁, heq⟩ := hcol.exists_stabilizer_dart_eq e₂; rw [heq]
  exact T₁.isEllipticSubgroup_stabilizer_dart e₁

/-- Two $G$-trees `T₁` and `T₂` **admit a common refinement** (with intermediate tree in
universes `u, v`) if there is a $G$-tree `T : GTree.{u, v} G` collapsing to both `T₁` and `T₂`. -/
def HasCommonRefinement (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) : Prop :=
  ∃ T : GTree.{u, v} G, T.IsCollapseOf T₁ ∧ T.IsCollapseOf T₂

/-- Definitional unfolding of `TauCeti.GTree.HasCommonRefinement`. -/
theorem hasCommonRefinement_def (T₁ : GTree.{u₁, v₁} G) (T₂ : GTree.{u₂, v₂} G) :
    HasCommonRefinement.{u, v} T₁ T₂ =
      (∃ T : GTree.{u, v} G, T.IsCollapseOf T₁ ∧ T.IsCollapseOf T₂) := by rfl

/-- Characterization of `TauCeti.GTree.HasCommonRefinement`. -/
@[simp] theorem hasCommonRefinement_iff {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G} :
    HasCommonRefinement.{u, v} T₁ T₂ ↔
      ∃ T : GTree.{u, v} G, T.IsCollapseOf T₁ ∧ T.IsCollapseOf T₂ := Iff.rfl

/-- Symmetry of `TauCeti.GTree.HasCommonRefinement`. -/
theorem HasCommonRefinement.symm {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (h : HasCommonRefinement.{u, v} T₁ T₂) : HasCommonRefinement.{u, v} T₂ T₁ :=
  let ⟨T, h₁, h₂⟩ := h; ⟨T, h₂, h₁⟩

/-- Any pair of $G$-trees admitting a common refinement is elliptically compatible. -/
theorem HasCommonRefinement.isEllipticCompatible {T₁ : GTree.{u₁, v₁} G} {T₂ : GTree.{u₂, v₂} G}
    (h : HasCommonRefinement.{u, v} T₁ T₂) : T₁.IsEllipticCompatible T₂ := by
  obtain ⟨T, h₁, h₂⟩ := h; refine ⟨fun e₁ ↦ ?_, fun e₂ ↦ ?_⟩
  · obtain ⟨e, heq⟩ := h₁.exists_stabilizer_dart_eq e₁; rw [heq]
    exact h₂.dominates.isEllipticSubgroup (T.isEllipticSubgroup_stabilizer_dart e)
  · obtain ⟨e, heq⟩ := h₂.exists_stabilizer_dart_eq e₂; rw [heq]
    exact h₁.dominates.isEllipticSubgroup (T.isEllipticSubgroup_stabilizer_dart e)

/-- **Hyperbolic-Edge Compatibility Obstruction**: if some dart stabilizer of `T₁` is not elliptic
in `T₂` (for instance, contains an element acting hyperbolically on `T₂`), then `T₁` and `T₂` are
not elliptically compatible and admit no common refinement. -/
theorem not_hasCommonRefinement_of_not_isEllipticSubgroup {T₁ : GTree.{u₁, v₁} G}
    {T₂ : GTree.{u₂, v₂} G} {e₁ : T₁.E}
    (hnot : ¬ T₂.IsEllipticSubgroup (MulAction.stabilizer G e₁)) :
    ¬ T₁.IsEllipticCompatible T₂ ∧ ¬ HasCommonRefinement.{u, v} T₁ T₂ :=
  ⟨fun h ↦ hnot (h.1 e₁), fun h ↦ hnot (h.isEllipticCompatible.1 e₁)⟩

/-- **Hyperbolic-Edge Obstruction**: if an element `g` fixes a dart `e₁` of `T₁` while acting
hyperbolically on `T₂`, then `T₁` and `T₂` are incompatible and admit no common refinement. -/
theorem not_hasCommonRefinement_of_hyperbolic_edge {T₁ : GTree.{u₁, v₁} G}
    {T₂ : GTree.{u₂, v₂} G} {e₁ : T₁.E} {g : G}
    (hg₁ : g ∈ MulAction.stabilizer G e₁) (hg₂ : T₂.IsHyperbolic g) :
    ¬ T₁.IsEllipticCompatible T₂ ∧ ¬ HasCommonRefinement.{u, v} T₁ T₂ :=
  not_hasCommonRefinement_of_not_isEllipticSubgroup fun h ↦
    (not_isHyperbolic_iff.mpr (h.isElliptic hg₁)) hg₂

end TauCeti.GTree

/-! ### 4. Cyclic JSJ Trees and Concrete Witnesses -/

namespace Group

/-- A $G$-tree `T` is a **cyclic JSJ tree** of `G` relative to `ℋ` if it is a JSJ tree
(`TauCeti.GTree.IsJSJ`) over the family `Group.cyclicSubgroupFamily G` of cyclic subgroups. -/
def IsCyclicJSJTree (G : Type w) [Group G] (ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) : Prop :=
  T.IsJSJ (cyclicSubgroupFamily G) ℋ

/-- Definitional unfolding of `Group.IsCyclicJSJTree`. -/
theorem isCyclicJSJTree_def (G : Type w) [Group G] (ℋ : Set (Subgroup G))
    (T : TauCeti.GTree.{u, v} G) :
    IsCyclicJSJTree G ℋ T = T.IsJSJ (cyclicSubgroupFamily G) ℋ := by rfl

/-- Characterization of `Group.IsCyclicJSJTree`. -/
@[simp] theorem isCyclicJSJTree_iff {G : Type w} [Group G] {ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} :
    IsCyclicJSJTree G ℋ T ↔ T.IsJSJ (cyclicSubgroupFamily G) ℋ := Iff.rfl

/-- A cyclic JSJ tree is a cyclic splitting. -/
theorem IsCyclicJSJTree.isCyclicSplitting {G : Type w} [Group G] {ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} (hT : IsCyclicJSJTree G ℋ T) : T.IsCyclicSplitting ℋ :=
  ⟨hT.isMinimal, hT.isRelative⟩

/-- Two cyclic JSJ trees in the same universe belong to the same deformation space. -/
theorem IsCyclicJSJTree.sameDeformationSpace {G : Type w} [Group G] {ℋ : Set (Subgroup G)}
    {T₁ T₂ : TauCeti.GTree.{u, v} G}
    (h₁ : IsCyclicJSJTree G ℋ T₁) (h₂ : IsCyclicJSJTree G ℋ T₂) :
    T₁.SameDeformationSpace T₂ :=
  TauCeti.GTree.IsJSJ.sameDeformationSpace h₁ h₂

/-- A universally elliptic cyclic splitting dominating a cyclic JSJ tree is itself a cyclic JSJ
tree. -/
theorem IsCyclicJSJTree.of_dominates {G : Type w} [Group G] {ℋ : Set (Subgroup G)}
    {T T' : TauCeti.GTree.{u, v} G} (hT : IsCyclicJSJTree G ℋ T)
    (hm : T'.IsMinimal) (hr : T'.IsRelative (cyclicSubgroupFamily G) ℋ)
    (hu : T'.IsUniversallyElliptic (cyclicSubgroupFamily G) ℋ) (hdom : T'.Dominates T) :
    IsCyclicJSJTree G ℋ T' :=
  TauCeti.GTree.IsJSJ.of_dominates hT hm hr hu hdom

/-- Characterization of cyclic JSJ trees via the deformation space of a cyclic JSJ tree. -/
theorem IsCyclicJSJTree.isCyclicJSJTree_iff_sameDeformationSpace {G : Type w} [Group G]
    {ℋ : Set (Subgroup G)} {T T' : TauCeti.GTree.{u, v} G} (hT : IsCyclicJSJTree G ℋ T) :
    IsCyclicJSJTree G ℋ T' ↔
      T'.IsCyclicSplitting ℋ ∧ T'.IsUniversallyElliptic (cyclicSubgroupFamily G) ℋ ∧
        T.SameDeformationSpace T' := by
  simpa only [isCyclicJSJTree_iff, TauCeti.GTree.isCyclicSplitting_iff, and_assoc] using
    TauCeti.GTree.IsJSJ.isJSJ_iff_sameDeformationSpace (T' := T') hT

/-- Rigid-vertex criterion: any cyclic splitting whose vertex stabilizers are all universally
elliptic over cyclic subgroups relative to `ℋ` is a cyclic JSJ tree. -/
theorem IsCyclicJSJTree.of_forall_isRigidVertex {G : Type w} [Group G] {ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} (hT : T.IsCyclicSplitting ℋ)
    (hrig : ∀ v : T.V, T.IsRigidVertex (cyclicSubgroupFamily G) ℋ v) : IsCyclicJSJTree G ℋ T :=
  TauCeti.GTree.IsJSJ.of_forall_isRigidVertex hT.1 hT.2 hrig

/-- Finite vertex-stabilizer criterion: any cyclic splitting whose vertex stabilizers are all finite
has universally elliptic vertex stabilizers and is therefore a cyclic JSJ tree relative to `ℋ`. -/
theorem IsCyclicJSJTree.of_forall_finite_stabilizer {G : Type w} [Group G] {ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} (hT : T.IsCyclicSplitting ℋ)
    (hfin : ∀ v : T.V, Finite (MulAction.stabilizer G v)) : IsCyclicJSJTree G ℋ T := by
  refine IsCyclicJSJTree.of_forall_isRigidVertex hT fun v ↦ ?_
  rw [TauCeti.GTree.isRigidVertex_iff, TauCeti.GTree.isUniversallyEllipticSubgroup_iff]
  intro T' _ _
  have : Finite (MulAction.stabilizer G v) := hfin v
  have : Group.FG (MulAction.stabilizer G v) := inferInstance
  have hfin_g : ∀ h : MulAction.stabilizer G v, IsOfFinOrder (h : G) := fun h ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite h)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
      simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpow⟩
  obtain ⟨x, hx⟩ := TauCeti.GTree.exists_fixed_vertex_of_fg_isElliptic
    (T := T'.ofSubgroup (MulAction.stabilizer G v))
    (fun h ↦ (T'.ofSubgroup_isElliptic_iff _ _).mpr (T'.isElliptic_of_isOfFinOrder (hfin_g h)))
  exact TauCeti.GTree.isEllipticSubgroup_iff_forall.mpr ⟨x, fun g hg ↦ hx ⟨g, hg⟩⟩

/-- Free-action criterion: any cyclic splitting with trivial vertex stabilizers is a cyclic JSJ
tree relative to `ℋ`. -/
theorem IsCyclicJSJTree.of_forall_stabilizer_eq_bot {G : Type w} [Group G] {ℋ : Set (Subgroup G)}
    {T : TauCeti.GTree.{u, v} G} (hT : T.IsCyclicSplitting ℋ)
    (hbot : ∀ v : T.V, MulAction.stabilizer G v = ⊥) : IsCyclicJSJTree G ℋ T :=
  TauCeti.GTree.IsJSJ.of_forall_stabilizer_eq_bot hT.1 hT.2 hbot

/-- The one-vertex tree `TauCeti.GTree.point G` is a cyclic JSJ tree whenever `G` is finite. -/
theorem isCyclicJSJTree_point_of_finite (G : Type w) [Group G] [Finite G]
    (ℋ : Set (Subgroup G)) : IsCyclicJSJTree G ℋ (TauCeti.GTree.point.{u, v} G) :=
  IsCyclicJSJTree.of_forall_finite_stabilizer
    ⟨TauCeti.GTree.point_isMinimal G, TauCeti.GTree.point_isRelative G (cyclicSubgroupFamily G) ℋ⟩
    fun _ ↦ inferInstance

/-- The standard line `ℤ`-tree `TauCeti.GTree.line` is a cyclic JSJ tree of `Multiplicative ℤ`
relative to any `ℋ ⊆ {⊥}`. -/
theorem isCyclicJSJTree_line_int {ℋ : Set (Subgroup (Multiplicative ℤ))} (hℋ : ℋ ⊆ {⊥}) :
    IsCyclicJSJTree (Multiplicative ℤ) ℋ TauCeti.GTree.line :=
  TauCeti.GTree.line_isJSJ (bot_mem_cyclicSubgroupFamily _) hℋ

/-- Positive and negative cyclic JSJ witnesses: `ZMod 6` has the point tree as its cyclic JSJ tree,
`Multiplicative ℤ` has `TauCeti.GTree.line` (and not `TauCeti.GTree.point`) as a cyclic JSJ tree.
-/
theorem exists_cyclicJSJTree_finite_and_infinite_witness :
    Nontrivial (Multiplicative (ZMod 6)) ∧
    IsCyclicJSJTree (Multiplicative (ZMod 6)) ∅
      (TauCeti.GTree.point.{0, 0} (Multiplicative (ZMod 6))) ∧
    IsCyclicJSJTree (Multiplicative ℤ) {⊥} TauCeti.GTree.line ∧
    ¬ IsCyclicJSJTree (Multiplicative ℤ) {⊥}
      (TauCeti.GTree.point.{0, 0} (Multiplicative ℤ)) :=
  ⟨⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩,
    isCyclicJSJTree_point_of_finite _ ∅, isCyclicJSJTree_line_int Set.Subset.rfl,
    TauCeti.GTree.not_point_isJSJ_int (bot_mem_cyclicSubgroupFamily _) Set.Subset.rfl⟩

/-- Concrete hyperbolic-edge obstruction witness: on `Multiplicative (ℤ × ℤ)`, the horizontal and
vertical coordinate line trees `T₁` and `T₂` are cyclic splittings whose edge stabilizers fail
elliptic compatibility (`¬ T₁.IsEllipticCompatible T₂`), so `T₁` and `T₂` admit no common
refinement in any universe. -/
theorem exists_incompatible_cyclicSplittings_witness :
    ∃ (T₁ T₂ : TauCeti.GTree.{0, 0} (Multiplicative (ℤ × ℤ))),
      T₁.IsCyclicSplitting ∅ ∧ T₂.IsCyclicSplitting ∅ ∧
      (∃ (e₁ : T₁.E) (g : Multiplicative (ℤ × ℤ)),
        g ∈ MulAction.stabilizer (Multiplicative (ℤ × ℤ)) e₁ ∧ T₂.IsHyperbolic g) ∧
      ¬ T₁.IsEllipticCompatible T₂ ∧
      ¬ TauCeti.GTree.HasCommonRefinement.{u, v} T₁ T₂ := by
  let p₁ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.fst ℤ ℤ)
  let p₂ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)
  let T₁ := TauCeti.GTree.line.comapHom p₁; let T₂ := TauCeti.GTree.line.comapHom p₂
  have hcyc_of_surj : ∀ p : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ,
      p.ker ≃* Multiplicative ℤ →
      (TauCeti.GTree.line.comapHom p).IsRelative (cyclicSubgroupFamily _) ∅ := fun p hker ↦
    TauCeti.GTree.isRelative_iff.mpr ⟨fun e ↦ by
      rw [mem_cyclicSubgroupFamily_iff, TauCeti.GTree.stabilizer_comapHom_dart]
      let e₀ : TauCeti.GTree.line.E := e
      have hker_eq : (MulAction.stabilizer (Multiplicative ℤ) e₀).comap p = p.ker := by
        rw [TauCeti.GTree.line_stabilizer_dart e₀]; rfl
      rw [hker_eq]; exact isCyclic_of_surjective hker.symm.toMonoidHom hker.symm.surjective,
      fun _ h ↦ False.elim h⟩
  have hker₁ : p₁.ker ≃* Multiplicative ℤ :=
    ⟨⟨fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x.1).2,
      fun z ↦ ⟨Multiplicative.ofAdd (0, Multiplicative.toAdd z), rfl⟩,
      fun ⟨x, hx⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by
        have hx0 : (Multiplicative.toAdd x).1 = 0 := congrArg Multiplicative.toAdd (hx : p₁ x = 1)
        ext <;> simp [hx0])),
      fun _ ↦ by simp⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ ↦ Multiplicative.toAdd.injective (by simp)⟩
  have hker₂ : p₂.ker ≃* Multiplicative ℤ :=
    ⟨⟨fun x ↦ Multiplicative.ofAdd (Multiplicative.toAdd x.1).1,
      fun z ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd z, 0), rfl⟩,
      fun ⟨x, hx⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by
        have hx0 : (Multiplicative.toAdd x).2 = 0 := congrArg Multiplicative.toAdd (hx : p₂ x = 1)
        ext <;> simp [hx0])),
      fun _ ↦ by simp⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ ↦ Multiplicative.toAdd.injective (by simp)⟩
  let g₀ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (0, 1); let e₁ : T₁.E := (0, false)
  have hg₁ : g₀ ∈ MulAction.stabilizer (Multiplicative (ℤ × ℤ)) e₁ := by
    rw [MulAction.mem_stabilizer_iff, TauCeti.GTree.comapHom_smul_dart]
    have hp₁g : p₁ g₀ = 1 := rfl; rw [hp₁g, one_smul]
  have hg₂ : T₂.IsHyperbolic g₀ :=
    (TauCeti.GTree.comapHom_isHyperbolic_iff _ _ _).mpr
      (TauCeti.GTree.line_isHyperbolic (by decide : p₂ g₀ ≠ 1))
  have hne := TauCeti.GTree.not_hasCommonRefinement_of_hyperbolic_edge.{u, v} hg₁ hg₂
  exact ⟨T₁, T₂,
    ⟨TauCeti.GTree.line.comapHom_isMinimal_of_surjective p₁
      (fun z ↦ ⟨Multiplicative.ofAdd (Multiplicative.toAdd z, 0), rfl⟩)
      TauCeti.GTree.line_isMinimal, hcyc_of_surj p₁ hker₁⟩,
    ⟨TauCeti.GTree.line.comapHom_isMinimal_of_surjective p₂
      (fun z ↦ ⟨Multiplicative.ofAdd (0, Multiplicative.toAdd z), rfl⟩)
      TauCeti.GTree.line_isMinimal, hcyc_of_surj p₂ hker₂⟩,
    ⟨e₁, g₀, hg₁, hg₂⟩, hne.1, hne.2⟩

end Group
