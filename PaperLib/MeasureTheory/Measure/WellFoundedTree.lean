module

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Bases
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.WellFoundedOrder
import TauCeti.Order.Chain

/-!
# Measures on Countably Branching Well-Founded Trees

This module develops rooted well-founded countable trees (`MeasureTheory.RootedWFCountableTree`),
their pointwise-convergence clopen topology (`MeasureTheory.RootedWFCountableTree.treeTopology`),
weak* and successor-determined convergence of bounded positive measures on such trees, sequential
compactness, the Argyros–Georgiou–Motakis tree-measure splitting lemma, and the finite prefix-set
benchmark $[\mathbb{N}]^{\le k}$ (`MeasureTheory.PrefixFinsetTree`).

## Main declarations

* `MeasureTheory.RootedWFCountableTree`, `cone`, `immSucc`, `pred`, `treeTopology`
* `MeasureTheory.TreeMeasure.supp`, `IsWStarLimit`, `IsSuccLimit`, `exists_subseq_wStarLimit`,
  `exists_subseq_succLimit`
* `MeasureTheory.TreeMeasure.wStarLimit_singleton_eq`, `wStarLimit_singleton_eq_of_finite`,
  `wStarLimit_singleton_eq_exhaustion`, `succLimit_singleton_le_wStarLimit`,
  `wStarLimit_singleton_eq_succLimit_iff`
* `MeasureTheory.TreeMeasure.exists_pairwiseIncomparable_support`,
  `exists_partition_splitting_succLimit`, `exists_splitting_succLimit`
* `MeasureTheory.PrefixFinsetTree`, `MeasureTheory.TreeMeasure.diracPairSeq`,
  `diracPairSeq_isWStarLimit`, `diracPairSeq_isSuccLimit`
-/

public section

open Filter Function Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Rooted Well-Founded Countable Trees -/

/-- A rooted well-founded countable tree: a countable partial order with a least element `⊥` in
which every principal downset `Set.Iic t` is finite and linearly ordered, and every strictly
increasing chain terminates (upward well-foundedness). -/
class RootedWFCountableTree (T : Type*) [PartialOrder T] [OrderBot T] [Countable T] : Prop where
  /-- Every principal downset `Set.Iic t` is finite. -/
  iic_finite : ∀ t : T, (Set.Iic t).Finite
  /-- Every principal downset `Set.Iic t` is totally ordered. -/
  iic_isChain : ∀ t : T, IsChain (· ≤ ·) (Set.Iic t)
  /-- Upward well-foundedness: there are no infinite strictly ascending chains. -/
  wellFounded_gt : WellFounded (fun a b : T ↦ b < a)

namespace RootedWFCountableTree

section BasicDefs
variable {T : Type*} [PartialOrder T]
/-- The upper cone `V_t = {s : T | t ≤ s}` rooted at `t`. -/
@[expose] def cone (t : T) : Set T := Set.Ici t
/-- Membership characterization for `cone`. -/
@[simp] theorem mem_cone_iff {s t : T} : s ∈ cone t ↔ t ≤ s := Iff.rfl
/-- Every node belongs to its own upper cone. -/
theorem self_mem_cone (t : T) : t ∈ cone t := le_rfl
/-- Cone inclusion reverses the tree partial order. -/
theorem cone_subset_cone_iff {s t : T} : cone t ⊆ cone s ↔ s ≤ t :=
  ⟨fun h ↦ h (self_mem_cone t), fun h _ hx ↦ h.trans hx⟩
/-- The set `S(t) = {s : T | t ⋖ s}` of immediate successors of `t`. -/
@[expose] def immSucc (t : T) : Set T := {s : T | t ⋖ s}
/-- Membership characterization for `immSucc`. -/
@[simp] theorem mem_immSucc_iff {t s : T} : s ∈ immSucc t ↔ t ⋖ s := Iff.rfl
/-- Every immediate successor of `t` is strictly greater than `t`. -/
theorem lt_of_mem_immSucc {t s : T} (hs : s ∈ immSucc t) : t < s := hs.lt
/-- No node is an immediate successor of itself. -/
theorem notMem_immSucc_self (t : T) : t ∉ immSucc t := fun h ↦ h.lt.false
/-- Immediate successors of a node in `cone u` remain in `cone u`. -/
theorem immSucc_subset_cone {r u : T} (hr : r ∈ cone u) : immSucc r ⊆ cone u :=
  fun _ hs ↦ hr.trans hs.le
/-- A node `{t}` is disjoint from its immediate successors `immSucc t`. -/
theorem disjoint_singleton_immSucc (t : T) : Disjoint ({t} : Set T) (immSucc t) :=
  Set.disjoint_singleton_left.mpr (notMem_immSucc_self t)
/-- `{t}` is disjoint from the union of cones of immediate successors of `t`. -/
theorem disjoint_singleton_biUnion_immSucc (t : T) : Disjoint {t} (⋃ s ∈ immSucc t, cone s) := by
  refine Set.disjoint_singleton_left.mpr ?_
  simp only [mem_iUnion, mem_immSucc_iff, mem_cone_iff, exists_prop, not_exists, not_and]
  exact fun _ hs hst ↦ hs.lt.not_ge hst
/-- `{t}` is disjoint from the union of strict upper cones of immediate successors of `t`. -/
theorem disjoint_singleton_biUnion_cone_sdiff (t : T) :
    Disjoint ({t} : Set T) (⋃ s ∈ immSucc t, (cone s \ {s})) :=
  (disjoint_singleton_biUnion_immSucc t).mono_right (Set.iUnion₂_mono fun _ _ ↦ Set.sdiff_subset)
/-- `immSucc t` is disjoint from the union of strict upper cones of immediate successors of `t`. -/
theorem disjoint_immSucc_biUnion_cone_sdiff (t : T) :
    Disjoint (immSucc t) (⋃ s ∈ immSucc t, (cone s \ {s})) := by
  rw [Set.disjoint_left]; intro _ hx hx_u
  simp only [mem_iUnion, Set.mem_sdiff, exists_prop] at hx_u
  obtain ⟨_, hs, hsx, hxs⟩ := hx_u; exact hx.2 hs.lt (lt_of_le_of_ne hsx (Ne.symm hxs))
/-- The basic clopen set `cone t \ ⋃ s ∈ F, cone s` associated with `t` and finite `F`. -/
@[expose] def basicNeighborhood (t : T) (F : Finset T) : Set T := cone t \ ⋃ s ∈ F, cone s
/-- Membership characterization for `basicNeighborhood`. -/
@[simp] theorem mem_basicNeighborhood_iff {t x : T} {F : Finset T} :
    x ∈ basicNeighborhood t F ↔ t ≤ x ∧ ∀ s ∈ F, ¬(s ≤ x) := by simp [basicNeighborhood]
/-- Criterion for `t` to belong to `basicNeighborhood t F`. -/
theorem self_mem_basicNeighborhood_iff {t : T} {F : Finset T} :
    t ∈ basicNeighborhood t F ↔ ∀ s ∈ F, ¬(s ≤ t) := by simp [basicNeighborhood]
/-- If `F ⊆ immSucc t`, then `t` belongs to `basicNeighborhood t F`. -/
theorem self_mem_basicNeighborhood {t : T} {F : Finset T} (hF : (F : Set T) ⊆ immSucc t) :
    t ∈ basicNeighborhood t F :=
  self_mem_basicNeighborhood_iff.mpr fun _ hs hst ↦ (hF hs).lt.not_ge hst
end BasicDefs

section Bot
variable {T : Type*} [PartialOrder T] [OrderBot T]
/-- The cone of the root `⊥` is the entire tree `Set.univ`. -/
@[simp] theorem cone_bot : cone (⊥ : T) = Set.univ := by ext s; simp
end Bot

section Order
variable {T : Type*} [PartialOrder T] [OrderBot T] [Countable T] [hT : RootedWFCountableTree T]
/-- Every rooted well-founded countable tree satisfies `WellFoundedGT`. -/
instance (priority := 100) instWellFoundedGT : WellFoundedGT T := hT.wellFounded_gt
/-- Every rooted well-founded countable tree satisfies `WellFoundedLT`. -/
instance (priority := 100) instWellFoundedLT : WellFoundedLT T :=
  RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun f ↦ by
    have hmem : ∀ n : ℕ, f n ∈ Set.Iic (f 0) := fun n ↦ by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact (f.map_rel_iff.mpr (Nat.lt_succ_self n)).le.trans ih
    obtain ⟨_, _, hmn, heq⟩ := (hT.iic_finite (f 0)).exists_lt_map_eq_of_forall_mem hmem
    exact (f.map_rel_iff.mpr hmn).ne' heq⟩
omit [OrderBot T] [Countable T] hT in
/-- Any chain in a rooted well-founded tree is finite. -/
theorem isChain_finite [WellFoundedLT T] [WellFoundedGT T] {s : Set T}
    (hs : IsChain (· ≤ ·) s) : s.Finite := by
  have hlt : IsChain (· < ·) s := fun _ hx _ hy hne ↦
    (hs hx hy hne).elim (fun h ↦ Or.inl (lt_of_le_of_ne h hne))
      (fun h ↦ Or.inr (lt_of_le_of_ne h hne.symm))
  exact hlt.finite_of_wellFoundedLT_of_wellFoundedGT
/-- Two predecessors of a common node `c` are comparable. -/
theorem le_or_le_of_le_of_le {a b c : T} (ha : a ≤ c) (hb : b ≤ c) : a ≤ b ∨ b ≤ a :=
  (eq_or_ne a b).elim (fun h ↦ Or.inl h.le) (hT.iic_isChain c ha hb)
/-- Any two upper cones in a tree are disjoint or comparable by inclusion. -/
theorem cone_disjoint_or_subset (s t : T) :
    Disjoint (cone s) (cone t) ∨ cone s ⊆ cone t ∨ cone t ⊆ cone s := by
  by_cases h : (cone s ∩ cone t).Nonempty
  · obtain ⟨_, hxs, hxt⟩ := h
    exact (le_or_le_of_le_of_le hxs hxt).elim
      (fun hst ↦ Or.inr (Or.inr (cone_subset_cone_iff.mpr hst)))
      (fun hts ↦ Or.inr (Or.inl (cone_subset_cone_iff.mpr hts)))
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))
/-- Every non-root node `t ≠ ⊥` has an immediate predecessor. -/
theorem exists_covBy_of_ne_bot {t : T} (ht : t ≠ ⊥) : ∃ p : T, p ⋖ t := by
  obtain ⟨p, hp_mem, hp_max⟩ := ((hT.iic_isChain t).mono Set.Iio_subset_Iic_self).exists_isGreatest
    ((hT.iic_finite t).subset Set.Iio_subset_Iic_self) ⟨⊥, bot_lt_iff_ne_bot.mpr ht⟩
  exact ⟨p, hp_mem, fun _ hpc hct ↦ hpc.not_ge (hp_max hct)⟩
/-- Immediate predecessors are unique in a tree. -/
theorem covBy_unique {p₁ p₂ t : T} (h₁ : p₁ ⋖ t) (h₂ : p₂ ⋖ t) : p₁ = p₂ :=
  (le_or_le_of_le_of_le h₁.le h₂.le).elim (fun h ↦ h.eq_of_not_lt fun hlt ↦ h₁.2 hlt h₂.1)
    (fun h ↦ (h.eq_of_not_lt fun hlt ↦ h₂.2 hlt h₁.1).symm)
/-- The unique immediate predecessor of `t` (with `pred ⊥ = ⊥`). -/
noncomputable def pred (t : T) : T := by
  classical exact if ht : t = ⊥ then ⊥ else (exists_covBy_of_ne_bot ht).choose
/-- The predecessor of the root `⊥` is `⊥`. -/
@[simp] theorem pred_bot : pred (⊥ : T) = ⊥ := by classical simp [pred]
/-- Every non-root node is covered by `pred t`. -/
theorem pred_covBy {t : T} (ht : t ≠ ⊥) : pred t ⋖ t := by
  classical simpa [pred, ht] using (exists_covBy_of_ne_bot ht).choose_spec
/-- Characterization of the covering relation via `pred`. -/
theorem covBy_iff_eq_pred {s t : T} : s ⋖ t ↔ t ≠ ⊥ ∧ s = pred t := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, h⟩ ↦ h ▸ pred_covBy ht⟩
  have ht : t ≠ ⊥ := fun hbot ↦ not_lt_of_ge bot_le (hbot ▸ h.lt)
  exact ⟨ht, covBy_unique h (pred_covBy ht)⟩
/-- If `s ⋖ t`, then `pred t = s`. -/
theorem pred_eq_of_covBy {s t : T} (h : s ⋖ t) : pred t = s :=
  (covBy_iff_eq_pred.mp h).2.symm
/-- If `t < u`, there exists a unique immediate successor `s ∈ immSucc t` with `s ≤ u`. -/
theorem exists_immSucc_le_of_lt {t u : T} (htu : t < u) : ∃ s ∈ immSucc t, s ≤ u := by
  let S : Set T := {x ∈ Set.Iic u | t < x}
  have hfin : S.Finite := (hT.iic_finite u).subset fun _ hx ↦ hx.1
  have hchain : IsChain (· ≤ ·) S := (hT.iic_isChain u).mono fun _ hx ↦ hx.1
  obtain ⟨s, ⟨hsu, hts⟩, hs_min⟩ := hchain.exists_isLeast hfin ⟨u, le_rfl, htu⟩
  exact ⟨s, ⟨hts, fun _ htc hcs ↦ hcs.not_ge (hs_min ⟨hcs.le.trans hsu, htc⟩)⟩, hsu⟩
/-- Uniqueness of the immediate successor of `t` below `u` for `t < u`. -/
theorem existsUnique_immSucc_le_of_lt {t u : T} (htu : t < u) :
    ∃! s : T, s ∈ immSucc t ∧ s ≤ u := by
  obtain ⟨s, hs, hsu⟩ := exists_immSucc_le_of_lt htu
  refine ⟨s, ⟨hs, hsu⟩, fun s' hs' ↦ (le_or_le_of_le_of_le hsu hs'.2).elim
    (fun h ↦ (h.eq_of_not_lt fun hlt ↦ hs'.1.2 hs.lt hlt).symm)
    (fun h ↦ h.eq_of_not_lt fun hlt ↦ hs.2 hs'.1.lt hlt)⟩
/-- Partition of `cone t` into `{t}` and the cones of its immediate successors. -/
theorem cone_eq_singleton_union_biUnion_immSucc (t : T) :
    cone t = {t} ∪ ⋃ s ∈ immSucc t, cone s := by
  ext x
  simp only [mem_cone_iff, mem_union, mem_singleton_iff, mem_iUnion, mem_immSucc_iff, exists_prop]
  refine ⟨fun htx ↦ (eq_or_lt_of_le htx).elim (fun h ↦ Or.inl h.symm)
    (fun h ↦ Or.inr (exists_immSucc_le_of_lt h)), ?_⟩
  rintro (rfl | ⟨_, hs, hsx⟩)
  · exact le_rfl
  · exact hs.le.trans hsx
/-- The upper cones of distinct immediate successors of `t` are pairwise disjoint. -/
theorem pairwiseDisjoint_cone_immSucc (t : T) : (immSucc t).PairwiseDisjoint cone := by
  intro _ hs₁ _ hs₂ hne; rw [Function.onFun, Set.disjoint_left]; intro _ hx₁ hx₂
  exact (le_or_le_of_le_of_le hx₁ hx₂).elim
    (fun h ↦ hne (h.eq_of_not_lt fun hlt ↦ hs₂.2 hs₁.lt hlt))
    (fun h ↦ hne (h.eq_of_not_lt fun hlt ↦ hs₁.2 hs₂.lt hlt).symm)
/-- Immediate successor sets of distinct tree nodes are pairwise disjoint. -/
theorem pairwiseDisjoint_immSucc : Pairwise (Disjoint on fun t : T ↦ immSucc t) :=
  fun _ _ huv ↦ Set.disjoint_left.mpr fun _ hsu hsv ↦ huv (covBy_unique hsu hsv)
/-- If `s` is an immediate successor of `r ∉ cone u` and lies in `cone u`, then `s = u`. -/
theorem mem_immSucc_inter_cone_eq {r u s : T}
    (hs : s ∈ immSucc r ∩ cone u) (hr : r ∉ cone u) : s = u := by
  rcases hs with ⟨hrs, hus⟩
  exact (le_or_le_of_le_of_le hrs.le hus).elim
    (fun hru ↦ (hus.eq_of_not_lt fun hlt ↦
      hrs.2 (hru.lt_of_ne fun heq ↦ hr (heq ▸ le_rfl)) hlt).symm)
    (fun hur ↦ False.elim (hr hur))
/-- If `r ∉ cone u`, then `immSucc r ∩ cone u ⊆ {u}`. -/
theorem immSucc_inter_cone_subset {r u : T} (hr : r ∉ cone u) : immSucc r ∩ cone u ⊆ {u} :=
  fun _ hs ↦ mem_immSucc_inter_cone_eq hs hr
/-- Triple partition of `cone t` into `{t}`, `immSucc t`, and strict successor cones. -/
theorem cone_eq_triple_partition (t : T) :
    cone t = {t} ∪ immSucc t ∪ ⋃ s ∈ immSucc t, (cone s \ {s}) := by
  ext x; simp only [mem_cone_iff, mem_union, mem_singleton_iff, mem_immSucc_iff, mem_iUnion,
    Set.mem_sdiff, exists_prop]
  refine ⟨fun htx ↦ (eq_or_lt_of_le htx).elim (fun h ↦ Or.inl (Or.inl h.symm)) fun hlt ↦
    let ⟨s, hs, hsx⟩ := exists_immSucc_le_of_lt hlt
    (eq_or_ne x s).elim (fun h ↦ Or.inl (Or.inr (h ▸ hs))) (fun h ↦ Or.inr ⟨s, hs, hsx, h⟩),
    ?_⟩
  rintro ((rfl | hs) | ⟨_, hs, hsx, -⟩)
  · exact le_rfl
  · exact hs.le
  · exact hs.le.trans hsx
/-- Strict upper cones `cone s \ {s}` of distinct immediate successors of `t` are disjoint. -/
theorem pairwiseDisjoint_cone_sdiff_immSucc (t : T) :
    (immSucc t).PairwiseDisjoint (fun s ↦ cone s \ {s}) :=
  (pairwiseDisjoint_cone_immSucc t).mono fun _ ↦ Set.sdiff_subset
/-- Minimal elements of `F : Finset T` have pairwise disjoint cones with the same union. -/
theorem finset_cone_biUnion_minimal (F : Finset T) :
    ∃ M ⊆ F, (M : Set T).PairwiseDisjoint cone ∧ (⋃ t ∈ F, cone t) = ⋃ t ∈ M, cone t := by
  classical
  let M : Finset T := F.filter (fun t ↦ ∀ s ∈ F, s ≤ t → s = t)
  refine ⟨M, Finset.filter_subset _ _, fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, ?_⟩
  · rw [Function.onFun, Set.disjoint_left]; intro _ hx₁ hx₂
    simp only [Finset.mem_coe, Finset.mem_filter, M] at hs₁ hs₂
    exact (le_or_le_of_le_of_le hx₁ hx₂).elim (fun h ↦ hne (hs₂.2 s₁ hs₁.1 h))
      (fun h ↦ hne (hs₁.2 s₂ hs₂.1 h).symm)
  · ext x; simp only [mem_iUnion, exists_prop]; constructor
    · rintro ⟨t, htF, htx⟩
      let S : Set T := {s ∈ (F : Set T) | s ≤ t}
      have hfin : S.Finite := F.finite_toSet.subset fun _ hs ↦ hs.1
      have hchain : IsChain (· ≤ ·) S := (hT.iic_isChain t).mono fun _ hs ↦ hs.2
      obtain ⟨m, ⟨hmF, hmt⟩, hm_min⟩ := hchain.exists_isLeast hfin ⟨t, htF, le_rfl⟩
      exact ⟨m, Finset.mem_filter.mpr ⟨hmF, fun s hsF hsm ↦
        le_antisymm hsm (hm_min ⟨hsF, hsm.trans hmt⟩)⟩, hmt.trans htx⟩
    · rintro ⟨m, hmM, hmx⟩; exact ⟨m, (Finset.mem_filter.mp hmM).1, hmx⟩
end Order

/-! ### Tree Topology and Clopen Neighborhood Base -/

section Topology
/-- Indicator embedding `t ↦ (s ↦ decide (s ≤ t))` into `{false, true}^T`. -/
noncomputable def treeIndicator {T : Type*} [PartialOrder T] (t s : T) : Bool := by
  classical exact decide (s ≤ t)
private theorem treeIndicator_apply {T : Type*} [PartialOrder T] (t s : T) :
    treeIndicator t s = true ↔ s ≤ t := by classical simp [treeIndicator]
private theorem treeIndicator_apply_false {T : Type*} [PartialOrder T] (t s : T) :
    treeIndicator t s = false ↔ ¬(s ≤ t) := by classical simp [treeIndicator]
private theorem treeIndicator_injective {T : Type*} [PartialOrder T] :
    Function.Injective (treeIndicator (T := T)) := fun t₁ t₂ h ↦ le_antisymm
  ((treeIndicator_apply t₂ t₁).mp (h ▸ (treeIndicator_apply t₁ t₁).mpr le_rfl))
  ((treeIndicator_apply t₁ t₂).mp (h.symm ▸ (treeIndicator_apply t₂ t₂).mpr le_rfl))
/-- The pointwise convergence topology on `T`, induced by `treeIndicator` into `T → Bool`. -/
@[instance_reducible]
noncomputable def treeTopology (T : Type*) [PartialOrder T] : TopologicalSpace T :=
  TopologicalSpace.induced (treeIndicator (T := T)) Pi.topologicalSpace
/-- Every upper cone `cone t` is clopen in `treeTopology T`. -/
theorem isClopen_cone {T : Type*} [PartialOrder T] (t : T) :
    @IsClopen T (treeTopology T) (cone t) := by
  let _ : TopologicalSpace T := treeTopology T
  have hcont : Continuous (fun x : T ↦ treeIndicator x t) :=
    (continuous_apply t).comp (continuous_induced_dom (f := treeIndicator (T := T)))
  have hpre : cone t = (fun x : T ↦ treeIndicator x t) ⁻¹' {true} := by
    ext x; simp [cone, treeIndicator_apply]
  rw [hpre]; exact ⟨(isClosed_discrete _).preimage hcont, (isOpen_discrete _).preimage hcont⟩
/-- Every basic neighborhood `basicNeighborhood t F` is clopen in `treeTopology T`. -/
theorem isClopen_basicNeighborhood {T : Type*} [PartialOrder T] (t : T) (F : Finset T) :
    @IsClopen T (treeTopology T) (basicNeighborhood t F) := by
  let _ : TopologicalSpace T := treeTopology T
  exact (isClopen_cone t).diff ⟨isClosed_biUnion_finset fun s _ ↦ (isClopen_cone s).isClosed,
    isOpen_biUnion fun s _ ↦ (isClopen_cone s).isOpen⟩
/-- The pointwise convergence topology `treeTopology T` is Hausdorff (`T2Space`). -/
theorem t2Space_treeTopology (T : Type*) [PartialOrder T] : @T2Space T (treeTopology T) := by
  let _ : TopologicalSpace T := treeTopology T
  exact (⟨Topology.IsInducing.induced _, treeIndicator_injective⟩ :
    Topology.IsEmbedding (treeIndicator (T := T))).t2Space
/-- The pointwise convergence topology on a rooted well-founded countable tree is compact. -/
theorem compactSpace_treeTopology (T : Type*) [PartialOrder T] [OrderBot T] [Countable T]
    [RootedWFCountableTree T] : @CompactSpace T (treeTopology T) := by
  let _ : TopologicalSpace T := treeTopology T
  have hemb : Topology.IsEmbedding (treeIndicator (T := T)) :=
    ⟨Topology.IsInducing.induced _, treeIndicator_injective⟩
  have isOpen_coord : ∀ (s : T) (b : Bool), IsOpen {g : T → Bool | g s = b} := fun s b ↦ by
    have : {g : T → Bool | g s = b} = (fun g : T → Bool ↦ g s) ⁻¹' {b} := rfl
    rw [this]; exact (isOpen_discrete {b}).preimage (continuous_apply s)
  have hclosed : IsClosed (Set.range (treeIndicator (T := T))) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro f hf
    by_cases hbot : f ⊥ = false
    · refine Filter.mem_of_superset ((isOpen_coord ⊥ false).mem_nhds hbot) ?_
      rintro _ hg ⟨t, rfl⟩; exact (treeIndicator_apply_false t ⊥).mp hg bot_le
    have hbot' : f ⊥ = true := Bool.eq_true_of_not_eq_false hbot
    by_cases hdown : ∃ s₁ s₂ : T, s₁ ≤ s₂ ∧ f s₁ = false ∧ f s₂ = true
    · obtain ⟨s₁, s₂, h12, hs1, hs2⟩ := hdown
      refine Filter.mem_of_superset
        (((isOpen_coord s₁ false).inter (isOpen_coord s₂ true)).mem_nhds ⟨hs1, hs2⟩) ?_
      rintro _ ⟨hg1, hg2⟩ ⟨t, rfl⟩
      exact (treeIndicator_apply_false t s₁).mp hg1 (h12.trans ((treeIndicator_apply t s₂).mp hg2))
    by_cases hchain : ∃ s₁ s₂ : T, f s₁ = true ∧ f s₂ = true ∧ ¬(s₁ ≤ s₂) ∧ ¬(s₂ ≤ s₁)
    · obtain ⟨s₁, s₂, hs1, hs2, hn12, hn21⟩ := hchain
      refine Filter.mem_of_superset
        (((isOpen_coord s₁ true).inter (isOpen_coord s₂ true)).mem_nhds ⟨hs1, hs2⟩) ?_
      rintro _ ⟨hg1, hg2⟩ ⟨t, rfl⟩
      exact (le_or_le_of_le_of_le ((treeIndicator_apply t s₁).mp hg1)
        ((treeIndicator_apply t s₂).mp hg2)).elim hn12 hn21
    exfalso; apply hf
    let A : Set T := {s : T | f s = true}
    have hA_chain : IsChain (· ≤ ·) A := fun s₁ hs₁ s₂ hs₂ _ ↦ by
      by_contra hnot; push Not at hnot; exact hchain ⟨s₁, s₂, hs₁, hs₂, hnot.1, hnot.2⟩
    obtain ⟨t, htA, ht_max⟩ := hA_chain.exists_isGreatest (isChain_finite hA_chain) ⟨⊥, hbot'⟩
    refine ⟨t, funext fun s ↦ ?_⟩
    by_cases hst : s ≤ t
    · rw [(treeIndicator_apply t s).mpr hst]; by_contra hfs
      exact hdown ⟨s, t, hst, Bool.eq_false_of_not_eq_true (Ne.symm hfs), htA⟩
    · rw [(treeIndicator_apply_false t s).mpr hst]; by_contra hfs
      exact hst (ht_max (Bool.eq_true_of_not_eq_false (Ne.symm hfs)))
  exact (Topology.IsClosedEmbedding.mk hemb hclosed).compactSpace
/-- Basic clopen neighborhoods `basicNeighborhood t F` (`F ⊆ immSucc t`) form a basis at `t`. -/
theorem nhds_hasBasis_basicNeighborhood {T : Type*} [PartialOrder T] [OrderBot T] [Countable T]
    [RootedWFCountableTree T] (t : T) :
    (@nhds T (treeTopology T) t).HasBasis
      (fun F : Finset T ↦ (F : Set T) ⊆ immSucc t) (fun F ↦ basicNeighborhood t F) := by
  let _ : TopologicalSpace T := treeTopology T
  rw [Filter.hasBasis_iff]; intro U
  refine ⟨fun hU ↦ ?_, fun ⟨F, hF, hFU⟩ ↦ Filter.mem_of_superset
    ((isClopen_basicNeighborhood t F).isOpen.mem_nhds (self_mem_basicNeighborhood hF)) hFU⟩
  obtain ⟨V, hVU, hVopen, htV⟩ := mem_nhds_iff.mp hU
  rw [treeTopology, isOpen_induced_iff] at hVopen
  obtain ⟨W, hWopen, rfl⟩ := hVopen
  obtain ⟨I, u, hu_open, hsub⟩ := isOpen_pi_iff.mp hWopen _ htV
  classical
  let F : Finset T := (I.filter fun i ↦ ¬(i ≤ t)).biUnion fun v ↦
    if htv : t < v then {(exists_immSucc_le_of_lt htv).choose} else ∅
  have hF_sub : (F : Set T) ⊆ immSucc t := fun s hs ↦ by
    simp only [Finset.coe_biUnion, Finset.mem_coe, mem_iUnion, exists_prop, F] at hs
    obtain ⟨v, _, hv⟩ := hs; split_ifs at hv with htv
    · rw [Finset.mem_singleton] at hv; exact hv ▸ (exists_immSucc_le_of_lt htv).choose_spec.1
    · simp at hv
  refine ⟨F, hF_sub, fun x hx ↦ hVU (hsub fun i hi ↦ ?_)⟩
  by_cases hit : i ≤ t
  · have hx_eq : treeIndicator x i = treeIndicator t i := by
      rw [(treeIndicator_apply x i).mpr (hit.trans (mem_basicNeighborhood_iff.mp hx).1),
        (treeIndicator_apply t i).mpr hit]
    exact hx_eq ▸ (hu_open i hi).2
  · have hix : ¬(i ≤ x) := fun hix ↦
      (le_or_le_of_le_of_le (mem_basicNeighborhood_iff.mp hx).1 hix).elim
        (fun hti ↦
          let hlt : t < i := lt_of_le_of_ne hti (fun heq ↦ hit (heq ▸ le_rfl))
          have hs_mem : (exists_immSucc_le_of_lt hlt).choose ∈ F :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hit⟩,
              by rw [dite_eq_left hlt, Finset.mem_singleton]⟩
          (mem_basicNeighborhood_iff.mp hx).2 _ hs_mem
            ((exists_immSucc_le_of_lt hlt).choose_spec.2.trans hix))
        hit
    have hx_eq : treeIndicator x i = treeIndicator t i := by
      rw [(treeIndicator_apply_false x i).mpr hix, (treeIndicator_apply_false t i).mpr hit]
    exact hx_eq ▸ (hu_open i hi).2

variable {T : Type*} [PartialOrder T] [OrderBot T] [Countable T] [hT : RootedWFCountableTree T]

private lemma basicNeighborhood_subset_of_mem {t₁ t₂ : T} {F₁ F₂ : Finset T}
    (h₁ : (F₁ : Set T) ⊆ immSucc t₁) (ht₂ : t₂ ∈ basicNeighborhood t₁ F₁) (hne : t₁ ≠ t₂) :
    basicNeighborhood t₂ F₂ ⊆ basicNeighborhood t₁ F₁ := by
  intro x hx
  have ht12 : t₁ < t₂ := lt_of_le_of_ne (mem_basicNeighborhood_iff.mp ht₂).1 hne
  obtain ⟨s₀, hs₀_imm, hs₀t2⟩ := exists_immSucc_le_of_lt ht12
  have hx2 : t₂ ≤ x := (mem_basicNeighborhood_iff.mp hx).1
  refine mem_basicNeighborhood_iff.mpr ⟨ht12.le.trans hx2, fun s hsF hsx ↦ ?_⟩
  have heq : s₀ = s := by
    by_contra hnes
    exact Set.disjoint_left.mp (pairwiseDisjoint_cone_immSucc t₁ hs₀_imm (h₁ hsF) hnes)
      (hs₀t2.trans hx2) hsx
  exact (mem_basicNeighborhood_iff.mp ht₂).2 s₀ (heq ▸ hsF) hs₀t2

private lemma mem_basicNeighborhood_of_lt_inter {t₁ t₂ x : T} {F₁ : Finset T}
    (h₁ : (F₁ : Set T) ⊆ immSucc t₁) (hx₁ : x ∈ basicNeighborhood t₁ F₁)
    (ht₂x : t₂ ≤ x) (h12 : t₁ < t₂) : t₂ ∈ basicNeighborhood t₁ F₁ := by
  obtain ⟨s, hs_imm, hst2⟩ := exists_immSucc_le_of_lt h12
  refine mem_basicNeighborhood_iff.mpr ⟨h12.le, fun s' hs'F hs't2 ↦ ?_⟩
  have heq : s = s' := by
    by_contra hnes
    exact Set.disjoint_left.mp (pairwiseDisjoint_cone_immSucc t₁ hs_imm (h₁ hs'F) hnes) hst2 hs't2
  exact (mem_basicNeighborhood_iff.mp hx₁).2 s (heq ▸ hs'F) (hst2.trans ht₂x)

/-- Every clopen set in `treeTopology T` is a finite pairwise disjoint union of basic clopen
neighborhoods `basicNeighborhood t (F t)` with `(F t : Set T) ⊆ immSucc t`. -/
theorem isClopen_eq_biUnion_basicNeighborhood {U : Set T}
    (hU : @IsClopen T (treeTopology T) U) :
    ∃ (K : Finset T) (F : T → Finset T),
      (∀ t ∈ K, (F t : Set T) ⊆ immSucc t) ∧
      (K : Set T).PairwiseDisjoint (fun t ↦ basicNeighborhood t (F t)) ∧
      U = ⋃ t ∈ K, basicNeighborhood t (F t) := by
  classical
  let _ : TopologicalSpace T := treeTopology T
  have _ : CompactSpace T := compactSpace_treeTopology T
  choose F_pt hF_imm hF_sub using fun (t : T) (htU : t ∈ U) ↦
    (nhds_hasBasis_basicNeighborhood t).mem_iff.mp (hU.isOpen.mem_nhds htU)
  obtain ⟨S, hSU⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun t : U ↦ basicNeighborhood t.1 (F_pt t.1 t.2))
    (fun t ↦ (isClopen_basicNeighborhood t.1 _).isOpen)
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, self_mem_basicNeighborhood (hF_imm t ht)⟩)
  let S_vals : Finset T := S.image Subtype.val
  let F : T → Finset T := fun t ↦ if ht : t ∈ U then F_pt t ht else ∅
  have hS_sub_U : ∀ t ∈ S_vals, t ∈ U := fun _ ht ↦
    let ⟨p, _, hp⟩ := Finset.mem_image.mp ht; hp ▸ p.2
  have hF_imm' : ∀ t ∈ S_vals, (F t : Set T) ⊆ immSucc t := fun t ht ↦ by
    simp only [F, dite_eq_left (hS_sub_U t ht)]; exact hF_imm t (hS_sub_U t ht)
  have hU_eq_S : U = ⋃ t ∈ S_vals, basicNeighborhood t (F t) := by
    refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun t ht ↦ by
      simp only [F, dite_eq_left (hS_sub_U t ht)]; exact hF_sub t (hS_sub_U t ht))
    intro x hxU; have hxS := hSU hxU; simp only [mem_iUnion, exists_prop] at hxS
    obtain ⟨p, hpS, hxp⟩ := hxS
    exact mem_iUnion₂.mpr ⟨p.1, Finset.mem_image.mpr ⟨p, hpS, rfl⟩, by simpa [F, p.2] using hxp⟩
  let K : Finset T := S_vals.filter fun t ↦
    ∀ t' ∈ S_vals, t' ≠ t → t ∉ basicNeighborhood t' (F t')
  refine ⟨K, F, fun t ht ↦ hF_imm' t (Finset.mem_filter.mp ht).1, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
    have hK₁ := Finset.mem_filter.mp ht₁; have hK₂ := Finset.mem_filter.mp ht₂
    exact (le_or_le_of_le_of_le (mem_basicNeighborhood_iff.mp hx₁).1
        (mem_basicNeighborhood_iff.mp hx₂).1).elim
      (fun h12 ↦ hK₂.2 t₁ hK₁.1 hne (mem_basicNeighborhood_of_lt_inter (hF_imm' t₁ hK₁.1) hx₁
        (mem_basicNeighborhood_iff.mp hx₂).1 (lt_of_le_of_ne h12 hne)))
      (fun h21 ↦ hK₁.2 t₂ hK₂.1 hne.symm (mem_basicNeighborhood_of_lt_inter (hF_imm' t₂ hK₂.1) hx₂
        (mem_basicNeighborhood_iff.mp hx₁).1 (lt_of_le_of_ne h21 hne.symm)))
  · rw [hU_eq_S]; refine Set.Subset.antisymm ?_
      (Set.iUnion₂_mono' fun t htK ↦ ⟨t, (Finset.mem_filter.mp htK).1, Subset.rfl⟩)
    simp only [Set.iUnion_subset_iff]; intro t htS x hx
    let Anc : Set T := {t' ∈ (S_vals : Set T) | t ∈ basicNeighborhood t' (F t')}
    have hAnc_chain : IsChain (· ≤ ·) Anc :=
      (hT.iic_isChain t).mono fun _ ha ↦ (mem_basicNeighborhood_iff.mp ha.2).1
    obtain ⟨m, ⟨hmS, htm⟩, hm_min⟩ := hAnc_chain.exists_isLeast
      (S_vals.finite_toSet.subset fun _ ha ↦ ha.1)
      ⟨t, htS, self_mem_basicNeighborhood (hF_imm' t htS)⟩
    have hmK : m ∈ K := Finset.mem_filter.mpr ⟨hmS, fun t' ht'S hne hmt' ↦
      hne (le_antisymm (mem_basicNeighborhood_iff.mp hmt').1
        (hm_min ⟨ht'S, basicNeighborhood_subset_of_mem (hF_imm' t' ht'S) hmt' hne htm⟩))⟩
    exact Set.mem_iUnion₂.mpr ⟨m, hmK, (eq_or_ne m t).elim (fun h ↦ h ▸ hx)
      (fun hne ↦ basicNeighborhood_subset_of_mem (hF_imm' m hmS) htm hne hx)⟩

end Topology

end RootedWFCountableTree

/-! ### Convergence and Splitting of Measures on Trees -/

namespace TreeMeasure

open RootedWFCountableTree

section SupportDefs
variable {T : Type*} [MeasurableSpace T]
/-- The discrete support of a measure on `T`: the set of singletons with positive mass. -/
@[expose] def supp (μ : Measure T) : Set T := {t : T | μ {t} ≠ 0}
/-- Membership characterization for `TreeMeasure.supp`. -/
@[simp] theorem mem_supp_iff {μ : Measure T} {t : T} : t ∈ supp μ ↔ μ {t} ≠ 0 := Iff.rfl
/-- The support `supp μ` equals the set of nodes with strictly positive singleton mass. -/
theorem supp_eq_setOf_singleton_pos (μ : Measure T) : supp μ = {t : T | 0 < μ {t}} := by
  ext t; simp [pos_iff_ne_zero]
/-- For pairwise disjointly supported `(μ i)`, every node eventually leaves `supp (μ i)`. -/
theorem eventually_notMem_supp_of_pairwise_disjoint {μ : ℕ → Measure T}
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i))) (t : T) :
    ∀ᶠ i in atTop, t ∉ supp (μ i) := by
  by_cases h : ∃ i₀ : ℕ, t ∈ supp (μ i₀)
  · obtain ⟨i₀, hi₀⟩ := h; rw [Filter.eventually_atTop]
    exact ⟨i₀ + 1, fun i hi hti ↦ Set.disjoint_left.mp (hdisj (Nat.ne_of_gt hi)) hti hi₀⟩
  · exact Eventually.of_forall fun i hti ↦ h ⟨i, hti⟩
end SupportDefs

section LimitDefs
variable {T : Type*} [PartialOrder T] [MeasurableSpace T]
/-- Weak* convergence on a rooted well-founded countable tree: convergence on upper cones. -/
@[expose] def IsWStarLimit (μ : ℕ → Measure T) (ν : Measure T) : Prop :=
  ∀ t : T, Tendsto (fun i ↦ μ i (Set.Ici t)) atTop (𝓝 (ν (Set.Ici t)))
/-- Definitional characterization of `TreeMeasure.IsWStarLimit`. -/
theorem isWStarLimit_def {μ : ℕ → Measure T} {ν : Measure T} :
    IsWStarLimit μ ν ↔ ∀ t : T, Tendsto (fun i ↦ μ i (Set.Ici t)) atTop (𝓝 (ν (Set.Ici t))) :=
  Iff.rfl
/-- Weak* convergence phrased in terms of upper cones `cone t`. -/
theorem isWStarLimit_iff_tendsto_cone {μ : ℕ → Measure T} {ν : Measure T} :
    IsWStarLimit μ ν ↔ ∀ t : T, Tendsto (fun i ↦ μ i (cone t)) atTop (𝓝 (ν (cone t))) :=
  Iff.rfl
/-- Successor-determined convergence: for every `t`, `μ i (immSucc t) → ν {t}`. -/
@[expose] def IsSuccLimit (μ : ℕ → Measure T) (ν : Measure T) : Prop :=
  ∀ t : T, Tendsto (fun i ↦ μ i (immSucc t)) atTop (𝓝 (ν {t}))
/-- Definitional characterization of `TreeMeasure.IsSuccLimit`. -/
theorem isSuccLimit_def {μ : ℕ → Measure T} {ν : Measure T} :
    IsSuccLimit μ ν ↔ ∀ t : T, Tendsto (fun i ↦ μ i (immSucc t)) atTop (𝓝 (ν {t})) :=
  Iff.rfl
/-- Weak* convergence is preserved under passing to a subsequence. -/
theorem IsWStarLimit.comp_strictMono {μ : ℕ → Measure T} {ν : Measure T}
    (h : IsWStarLimit μ ν) {σ : ℕ → ℕ} (hσ : StrictMono σ) : IsWStarLimit (μ ∘ σ) ν :=
  fun t ↦ (h t).comp hσ.tendsto_atTop
/-- Successor-determined convergence is preserved under passing to a subsequence. -/
theorem IsSuccLimit.comp_strictMono {μ : ℕ → Measure T} {ν : Measure T}
    (h : IsSuccLimit μ ν) {σ : ℕ → ℕ} (hσ : StrictMono σ) : IsSuccLimit (μ ∘ σ) ν :=
  fun t ↦ (h t).comp hσ.tendsto_atTop
end LimitDefs

section DiscreteMeasures
variable {T : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
/-- The complement of `supp μ` has `μ`-measure zero. -/
theorem measure_compl_supp (μ : Measure T) : μ (supp μ)ᶜ = 0 := by
  rw [← μ.tsum_indicator_apply_singleton (supp μ)ᶜ .of_discrete, tsum_eq_zero_iff]
  intro t; by_cases ht : t ∈ (supp μ)ᶜ
  · simp [ht, show μ {t} = 0 by simpa [supp] using ht]
  · simp [Set.indicator_of_notMem ht]
/-- Any set disjoint from `supp μ` has `μ`-measure zero. -/
theorem measure_eq_zero_of_disjoint_supp {μ : Measure T} {s : Set T} (h : Disjoint s (supp μ)) :
    μ s = 0 := measure_mono_null h.subset_compl_right (measure_compl_supp μ)
/-- Intersecting `s` with `supp μ` on the right preserves `μ`-measure. -/
@[simp] theorem measure_inter_supp (μ : Measure T) (s : Set T) : μ (s ∩ supp μ) = μ s := by
  have hdisj : Disjoint (s ∩ supp μ) (s \ supp μ) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  conv_rhs => rw [(Set.inter_union_sdiff s (supp μ)).symm]
  rw [measure_union hdisj .of_discrete, measure_eq_zero_of_disjoint_supp disjoint_sdiff_self_left,
    add_zero]
/-- Intersecting `s` with `supp μ` on the left preserves `μ`-measure. -/
@[simp] theorem measure_supp_inter (μ : Measure T) (s : Set T) : μ (supp μ ∩ s) = μ s := by
  rw [Set.inter_comm, measure_inter_supp]
private theorem measure_eq_tsum_singleton (μ : Measure T) (s : Set T) :
    μ s = ∑' t : T, s.indicator (fun x ↦ μ {x}) t :=
  (μ.tsum_indicator_apply_singleton s .of_discrete).symm
private theorem measure_univ_eq_tsum_singleton (μ : Measure T) : μ Set.univ = ∑' t : T, μ {t} := by
  simpa using measure_eq_tsum_singleton μ Set.univ
/-- Any finite measure on a countable discrete space can be approximated on `s` to within `δ > 0`
by a finite subset `F ⊆ s`. -/
theorem exists_finset_subset_measure_diff_le {μ : Measure T} [IsFiniteMeasure μ] (s : Set T)
    {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ F : Finset T, (F : Set T) ⊆ s ∧ μ (s \ F) ≤ δ := by
  classical
  by_cases hs : μ s = 0
  · exact ⟨∅, by simp, le_trans (measure_mono Set.sdiff_subset) (hs.le.trans bot_le)⟩
  have hlt : (∑' t : T, s.indicator (fun x ↦ μ {x}) t) - δ <
      ∑' t : T, s.indicator (fun x ↦ μ {x}) t := by
    rw [← measure_eq_tsum_singleton]; exact ENNReal.sub_lt_self (measure_ne_top μ s) hs hδ.ne'
  rw [tsum_eq_iSup_sum] at hlt; obtain ⟨F₀, hF₀⟩ := lt_iSup_iff.mp hlt
  let F : Finset T := F₀.filter (· ∈ s)
  have hF_sub : (F : Set T) ⊆ s := fun _ hx ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hF_eq : μ F = ∑ x ∈ F₀, s.indicator (fun t ↦ μ {t}) x := by
    have hdisj : (F : Set T).PairwiseDisjoint (fun t ↦ ({t} : Set T)) :=
      fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy
    have hF_union : (F : Set T) = ⋃ t ∈ F, {t} := by ext y; simp
    rw [hF_union, measure_biUnion_finset hdisj (fun _ _ ↦ .of_discrete)]
    simp only [F, Finset.sum_filter, Set.indicator_apply]
  refine ⟨F, hF_sub, ?_⟩
  have hsplit : μ s = μ F + μ (s \ F) := by
    rw [← measure_union disjoint_sdiff_self_right .of_discrete, Set.union_sdiff_cancel hF_sub]
  have hle : μ s ≤ μ F + δ := tsub_le_iff_right.mp (by
    rw [measure_eq_tsum_singleton, tsum_eq_iSup_sum, hF_eq]; exact hF₀.le)
  rw [hsplit] at hle; exact ENNReal.le_of_add_le_add_left (measure_ne_top μ F) hle
/-- Pairwise disjointly supported measures eventually assign measure `0` to every `F : Finset T`. -/
theorem eventually_measure_finset_eq_zero_of_pairwise_disjoint {μ : ℕ → Measure T}
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i))) (F : Finset T) :
    ∀ᶠ i in atTop, μ i F = 0 := by
  have hev : ∀ᶠ i in atTop, ∀ t ∈ F, μ i {t} = 0 := by
    rw [Filter.eventually_all_finset]; intro t _
    filter_upwards [eventually_notMem_supp_of_pairwise_disjoint hdisj t] with i hi
    by_contra hne; exact hi hne
  filter_upwards [hev] with i hi
  have hF_eq : (F : Set T) = ⋃ t ∈ F, {t} := by ext x; simp
  rw [hF_eq, measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun _ _ ↦ .of_discrete)]
  exact Finset.sum_eq_zero hi
end DiscreteMeasures

section SupportAndLimits
section BotLimit
variable {T : Type*} [PartialOrder T] [OrderBot T] [MeasurableSpace T]
/-- Uniform total-mass bounds pass to weak* limits. -/
theorem IsWStarLimit.measure_univ_le {μ : ℕ → Measure T} {ν : Measure T}
    (h : IsWStarLimit μ ν) {C : ℝ≥0∞} (hC : ∀ i, μ i Set.univ ≤ C) : ν Set.univ ≤ C := by
  rw [← cone_bot]
  exact le_of_tendsto (h ⊥) (Eventually.of_forall fun i ↦ by simpa [cone_bot] using hC i)
/-- A weak* limit of uniformly bounded measures is a finite measure. -/
theorem IsWStarLimit.isFiniteMeasure {μ : ℕ → Measure T} {ν : Measure T}
    (h : IsWStarLimit μ ν) (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C) : IsFiniteMeasure ν :=
  let ⟨_, hC, hle⟩ := hbound; ⟨(h.measure_univ_le hle).trans_lt hC⟩
end BotLimit
variable {T : Type*} [PartialOrder T] [OrderBot T] [Countable T] [RootedWFCountableTree T]
  [MeasurableSpace T] [MeasurableSingletonClass T]
omit [OrderBot T] [RootedWFCountableTree T] [MeasurableSingletonClass T] in
/-- Successor-determined limits of measures on a countable space are unique. -/
theorem IsSuccLimit.unique {μ : ℕ → Measure T} {ν₁ ν₂ : Measure T}
    (h₁ : IsSuccLimit μ ν₁) (h₂ : IsSuccLimit μ ν₂) : ν₁ = ν₂ :=
  Measure.ext_of_singleton fun t ↦ tendsto_nhds_unique (h₁ t) (h₂ t)
/-- Uniform total-mass bounds pass to successor-determined limits. -/
theorem IsSuccLimit.measure_univ_le {μ : ℕ → Measure T} {ν : Measure T}
    (h : IsSuccLimit μ ν) {C : ℝ≥0∞} (hC : ∀ i, μ i Set.univ ≤ C) : ν Set.univ ≤ C := by
  rw [measure_univ_eq_tsum_singleton, tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ le_of_tendsto (tendsto_finsetSum F fun t _ ↦ h t)
    (Eventually.of_forall fun i ↦ ?_)
  rw [← measure_biUnion_finset (fun _ _ _ _ huv ↦ pairwiseDisjoint_immSucc huv)
    (fun _ _ ↦ .of_discrete)]
  exact (measure_mono (Set.subset_univ _)).trans (hC i)
/-- A successor-determined limit of uniformly bounded measures is a finite measure. -/
theorem IsSuccLimit.isFiniteMeasure {μ : ℕ → Measure T} {ν : Measure T}
    (h : IsSuccLimit μ ν) (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C) : IsFiniteMeasure ν :=
  let ⟨_, hC, hle⟩ := hbound; ⟨(h.measure_univ_le hle).trans_lt hC⟩
/-- Weak* limits of uniformly bounded measures on a rooted well-founded tree are unique. -/
theorem IsWStarLimit.unique {μ : ℕ → Measure T} {ν₁ ν₂ : Measure T}
    (h₁ : IsWStarLimit μ ν₁) (h₂ : IsWStarLimit μ ν₂)
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C) : ν₁ = ν₂ := by
  have _ : IsFiniteMeasure ν₁ := h₁.isFiniteMeasure hbound
  exact Measure.ext_of_Ici_of_wellFoundedGT ν₁ ν₂ fun t ↦ tendsto_nhds_unique (h₁ t) (h₂ t)
private lemma measure_basicNeighborhood_eq {t : T} {F : Finset T}
    (hF : (F : Set T) ⊆ immSucc t) (ρ : Measure T) [IsFiniteMeasure ρ] :
    ρ (basicNeighborhood t F) = ρ (cone t) - ∑ s ∈ F, ρ (cone s) := by
  have hsub : (⋃ s ∈ F, cone s) ⊆ cone t :=
    Set.iUnion₂_subset fun s hs _ hxs ↦ (hF hs).le.trans hxs
  have hunion : ρ (⋃ s ∈ F, cone s) = ∑ s ∈ F, ρ (cone s) :=
    measure_biUnion_finset ((pairwiseDisjoint_cone_immSucc t).subset hF) fun _ _ ↦ .of_discrete
  rw [basicNeighborhood, measure_sdiff hsub MeasurableSet.of_discrete.nullMeasurableSet
    (measure_ne_top ρ _), hunion]
/-- For uniformly bounded measures, weak* convergence equals convergence on clopen sets. -/
theorem isWStarLimit_iff_tendsto_isClopen {μ : ℕ → Measure T} {ν : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C) :
    IsWStarLimit μ ν ↔ IsFiniteMeasure ν ∧
      ∀ U : Set T, @IsClopen T (treeTopology T) U →
        Tendsto (fun i ↦ μ i U) atTop (𝓝 (ν U)) := by
  refine ⟨fun hW ↦ ⟨hW.isFiniteMeasure hbound, fun U hU ↦ ?_⟩,
    fun ⟨_, hcl⟩ t ↦ hcl (cone t) (isClopen_cone t)⟩
  have hfin : IsFiniteMeasure ν := hW.isFiniteMeasure hbound
  obtain ⟨K, F, hF_imm, hK_disj, rfl⟩ := isClopen_eq_biUnion_basicNeighborhood hU
  have hμ_eq : ∀ i, μ i (⋃ t ∈ K, basicNeighborhood t (F t)) =
      ∑ t ∈ K, μ i (basicNeighborhood t (F t)) := fun i ↦
    measure_biUnion_finset hK_disj fun _ _ ↦ .of_discrete
  have hν_eq : ν (⋃ t ∈ K, basicNeighborhood t (F t)) =
      ∑ t ∈ K, ν (basicNeighborhood t (F t)) :=
    measure_biUnion_finset hK_disj fun _ _ ↦ .of_discrete
  simp_rw [hμ_eq]; rw [hν_eq]; refine tendsto_finsetSum K fun t htK ↦ ?_
  obtain ⟨C, hC, hle⟩ := hbound
  have _ : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ ⟨(hle i).trans_lt hC⟩
  simp_rw [measure_basicNeighborhood_eq (hF_imm t htK) (μ _)]
  rw [measure_basicNeighborhood_eq (hF_imm t htK) ν]
  exact ENNReal.Tendsto.sub (hW t) (tendsto_finsetSum _ fun s _ ↦ hW s)
    (Or.inl (measure_ne_top ν _))
end SupportAndLimits

/-! ### Sequential Compactness for Weak* and Successor-Determined Limits -/

section Subsequences
variable {T : Type*} [PartialOrder T] [OrderBot T] [Countable T] [RootedWFCountableTree T]
  [MeasurableSpace T] [MeasurableSingletonClass T]

omit [PartialOrder T] [OrderBot T] [RootedWFCountableTree T] in
private theorem measure_sum_dirac_singleton (w : T → ℝ≥0∞) (a : T) :
    Measure.sum (fun t : T ↦ w t • Measure.dirac t) {a} = w a := by
  classical
  rw [Measure.sum_apply_of_countable]
  have hsingle : ∀ t : T, (w t • Measure.dirac t) {a} = if t = a then w a else 0 := fun t ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]
    by_cases hta : t = a <;> simp [hta]
  simp_rw [hsingle]; exact tsum_ite_eq a (fun _ ↦ w a)

/-- Every uniformly bounded sequence of measures on `T` has a subsequence converging weak* to a
finite measure on `T`. -/
theorem exists_subseq_wStarLimit {μ : ℕ → Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C) :
    ∃ (ν : Measure T) (σ : ℕ → ℕ), IsFiniteMeasure ν ∧ StrictMono σ ∧ IsWStarLimit (μ ∘ σ) ν := by
  obtain ⟨C, hC, hle⟩ := hbound
  obtain ⟨v, σ, hσ, hv⟩ := CompactSpace.tendsto_subseq (fun i t ↦ μ i (cone t))
  have hv_t : ∀ t : T, Tendsto (fun k ↦ μ (σ k) (cone t)) atTop (𝓝 (v t)) :=
    fun t ↦ (tendsto_pi_nhds.mp hv) t
  have hsum_le : ∀ t : T, ∑' s : immSucc t, v s.1 ≤ v t := fun t ↦ by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ le_of_tendsto_of_tendsto'
      (tendsto_finsetSum F fun s _ ↦ hv_t s.1) (hv_t t) fun k ↦ ?_
    have hdisj : (F : Set (immSucc t)).PairwiseDisjoint (fun s : immSucc t ↦ cone s.1) :=
      fun s₁ _ s₂ _ hne ↦ pairwiseDisjoint_cone_immSucc t s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne)
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ .of_discrete]
    exact measure_mono (Set.iUnion₂_subset fun s _ ↦ cone_subset_cone_iff.mpr s.2.le)
  let w : T → ℝ≥0∞ := fun t ↦ v t - ∑' s : immSucc t, v s.1
  let ν : Measure T := Measure.sum (fun t : T ↦ w t • Measure.dirac t)
  have hν_cone : ∀ t : T, ν (cone t) = v t := fun t ↦ by
    induction t using WellFoundedGT.induction with
    | ind t ih =>
      have hunion : cone t = {t} ∪ ⋃ s : immSucc t, cone s.1 := by
        rw [cone_eq_singleton_union_biUnion_immSucc t]; ext x; simp
      have hdisj₁ : Disjoint {t} (⋃ s : immSucc t, cone s.1) := by
        convert disjoint_singleton_biUnion_immSucc t using 1; ext x; simp
      have hdisj₂ : Pairwise (Disjoint on fun s : immSucc t ↦ cone s.1) :=
        fun s₁ s₂ hne ↦ pairwiseDisjoint_cone_immSucc t s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne)
      have htsum : ∑' s : immSucc t, ν (cone s.1) = ∑' s : immSucc t, v s.1 :=
        tsum_congr fun s ↦ ih s.1 s.2.lt
      rw [hunion, measure_union hdisj₁ .of_discrete, measure_iUnion hdisj₂ fun _ ↦ .of_discrete,
        measure_sum_dirac_singleton w t, htsum]
      exact tsub_add_cancel_of_le (hsum_le t)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    rw [← cone_bot, hν_cone ⊥]
    exact (le_of_tendsto (hv_t ⊥) (Eventually.of_forall fun k ↦
      (measure_mono (Set.subset_univ _)).trans (hle (σ k)))).trans_lt hC⟩
  refine ⟨ν, σ, hν_fin, hσ, fun t ↦ ?_⟩
  change Tendsto (fun k ↦ μ (σ k) (cone t)) atTop (𝓝 (ν (cone t)))
  rw [hν_cone t]; exact hv_t t

/-- Every uniformly bounded sequence of measures on `T` has a subsequence converging in the
successor-determined sense to a finite measure on `T`. -/
theorem exists_subseq_succLimit {μ : ℕ → Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C) :
    ∃ (ν : Measure T) (σ : ℕ → ℕ), IsFiniteMeasure ν ∧ StrictMono σ ∧ IsSuccLimit (μ ∘ σ) ν := by
  obtain ⟨C, hC, hle⟩ := hbound
  obtain ⟨w, σ, hσ, hv⟩ := CompactSpace.tendsto_subseq (fun i t ↦ μ i (immSucc t))
  let ν : Measure T := Measure.sum (fun t : T ↦ w t • Measure.dirac t)
  have hS : IsSuccLimit (μ ∘ σ) ν := fun t ↦ by
    change Tendsto (fun k ↦ μ (σ k) (immSucc t)) atTop (𝓝 (ν {t}))
    rw [measure_sum_dirac_singleton w t]; exact (tendsto_pi_nhds.mp hv) t
  exact ⟨ν, σ, hS.isFiniteMeasure ⟨C, hC, fun k ↦ hle (σ k)⟩, hσ, hS⟩
end Subsequences

/-! ### Formula Relating Weak* and Successor-Determined Limits -/

section FormulaWSucc
variable {T : Type*} [PartialOrder T] [OrderBot T] [Countable T] [RootedWFCountableTree T]
  [MeasurableSpace T] [MeasurableSingletonClass T]

private theorem measure_cone_eq_singleton_add_tsum {ν : Measure T} (t : T) :
    ν (cone t) = ν {t} + ∑' s : immSucc t, ν (cone s.1) := by
  have hunion : cone t = {t} ∪ ⋃ s : immSucc t, cone s.1 := by
    rw [cone_eq_singleton_union_biUnion_immSucc t]; ext x; simp
  have hdisj₁ : Disjoint {t} (⋃ s : immSucc t, cone s.1) := by
    convert disjoint_singleton_biUnion_immSucc t using 1; ext x; simp
  have hdisj₂ : Pairwise (Disjoint on fun s : immSucc t ↦ cone s.1) :=
    fun s₁ s₂ hne ↦ pairwiseDisjoint_cone_immSucc t s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne)
  rw [hunion, measure_union hdisj₁ .of_discrete, measure_iUnion hdisj₂ fun _ ↦ .of_discrete]

private theorem measure_cone_split_finset {t : T} {F : Finset T}
    (hF : (F : Set T) ⊆ immSucc t) (ρ : Measure T) :
    ρ (cone t) = ρ {t} + ρ (immSucc t) + (∑ s ∈ F, ρ (cone s \ {s})) +
      ρ (⋃ s ∈ immSucc t \ (F : Set T), (cone s \ {s})) := by
  have hunion_tail : (⋃ s ∈ immSucc t, (cone s \ {s})) =
      (⋃ s ∈ F, (cone s \ {s})) ∪ (⋃ s ∈ immSucc t \ (F : Set T), (cone s \ {s})) := by
    ext x; simp only [mem_iUnion, mem_union, Set.mem_sdiff, exists_prop]
    exact ⟨fun ⟨s, hs, hx⟩ ↦ (Classical.em (s ∈ F)).elim (fun hsF ↦ Or.inl ⟨s, hsF, hx⟩)
      (fun hsF ↦ Or.inr ⟨s, ⟨hs, hsF⟩, hx⟩),
      fun h ↦ h.elim (fun ⟨s, hsF, hx⟩ ↦ ⟨s, hF hsF, hx⟩) (fun ⟨s, ⟨hs, _⟩, hx⟩ ↦ ⟨s, hs, hx⟩)⟩
  have hdisj_tail :
      Disjoint (⋃ s ∈ F, (cone s \ {s})) (⋃ s ∈ immSucc t \ (F : Set T), (cone s \ {s})) := by
    rw [Set.disjoint_left]; rintro _ hx₁ hx₂
    simp only [mem_iUnion, Set.mem_sdiff, exists_prop] at hx₁ hx₂
    obtain ⟨s₁, hs₁F, hxs₁⟩ := hx₁; obtain ⟨s₂, ⟨hs₂_imm, hs₂nF⟩, hxs₂⟩ := hx₂
    exact Set.disjoint_left.mp
      (pairwiseDisjoint_cone_sdiff_immSucc t (hF hs₁F) hs₂_imm (fun h ↦ hs₂nF (h ▸ hs₁F)))
      hxs₁ hxs₂
  have hd2 : Disjoint ({t} ∪ immSucc t) (⋃ s ∈ immSucc t, (cone s \ {s})) :=
    Disjoint.union_left (disjoint_singleton_biUnion_cone_sdiff t)
      (disjoint_immSucc_biUnion_cone_sdiff t)
  rw [cone_eq_triple_partition t, measure_union hd2 .of_discrete,
    measure_union (disjoint_singleton_immSucc t) .of_discrete, hunion_tail,
    measure_union hdisj_tail .of_discrete,
    measure_biUnion_finset ((pairwiseDisjoint_cone_sdiff_immSucc t).subset hF)
      fun _ _ ↦ .of_discrete]
  simp only [add_assoc]

omit [PartialOrder T] [OrderBot T] [Countable T] [RootedWFCountableTree T]
  [MeasurableSingletonClass T] in
private lemma tendsto_singleton_zero {μ : ℕ → Measure T}
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i))) (s : T) :
    Tendsto (fun i ↦ μ i {s}) atTop (𝓝 0) :=
  let ⟨_, hN⟩ := Filter.eventually_atTop.mp (eventually_notMem_supp_of_pairwise_disjoint hdisj s)
  tendsto_atTop_of_eventually_const fun i hi ↦ not_not.mp (hN i hi)

omit [OrderBot T] [RootedWFCountableTree T] in
private lemma tendsto_cone_sdiff_singleton {μ : ℕ → Measure T} {ν : Measure T}
    (hfin : ∀ i, IsFiniteMeasure (μ i)) (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (s : T) :
    Tendsto (fun i ↦ μ i (cone s \ {s})) atTop (𝓝 (ν (cone s))) := by
  have hsplit : ∀ i, μ i (cone s \ {s}) = μ i (cone s) - μ i {s} := fun i ↦
    measure_sdiff (Set.singleton_subset_iff.mpr (self_mem_cone s))
      MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top (μ i) _)
  simp_rw [hsplit]
  have hWs : Tendsto (fun i ↦ μ i (cone s)) atTop (𝓝 (ν (cone s))) := hW s
  simpa using ENNReal.Tendsto.sub hWs (tendsto_singleton_zero hdisj s) (Or.inr ENNReal.zero_ne_top)

private lemma pref_le_cone_of_finset {μ : ℕ → Measure T} {ν η : Measure T}
    (hfin : ∀ i, IsFiniteMeasure (μ i)) (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (hS : IsSuccLimit μ η)
    (t : T) {F : Finset T} (hF : (F : Set T) ⊆ immSucc t) :
    η {t} + ∑ s ∈ F, ν (cone s) ≤ ν (cone t) := by
  have h_pref : Tendsto (fun i ↦ μ i {t} + μ i (immSucc t) + ∑ s ∈ F, μ i (cone s \ {s}))
      atTop (𝓝 (η {t} + ∑ s ∈ F, ν (cone s))) := by
    simpa using ((tendsto_singleton_zero hdisj t).add (hS t)).add
      (tendsto_finsetSum F fun s _ ↦ tendsto_cone_sdiff_singleton hfin hdisj hW s)
  have hWt : Tendsto (fun i ↦ μ i (cone t)) atTop (𝓝 (ν (cone t))) := hW t
  refine le_of_tendsto_of_tendsto' h_pref hWt fun i ↦ ?_
  rw [measure_cone_split_finset hF (μ i)]; exact le_self_add

/-- For any bounded disjointly supported sequence with both a weak* limit `ν` and a
successor-determined limit `η`, we always have `η {t} ≤ ν {t}` at every node `t`. -/
theorem succLimit_singleton_le_wStarLimit {μ : ℕ → Measure T} {ν η : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (hS : IsSuccLimit μ η) (t : T) : η {t} ≤ ν {t} := by
  classical
  obtain ⟨C, hC, hle⟩ := hbound
  have hfin_μ : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ ⟨(hle i).trans_lt hC⟩
  have hfin_ν : IsFiniteMeasure ν := hW.isFiniteMeasure ⟨C, hC, hle⟩
  have h_sup : η {t} + ∑' s : immSucc t, ν (cone s.1) ≤ ν (cone t) := by
    rw [tsum_eq_iSup_sum, ENNReal.add_iSup]
    refine iSup_le fun G ↦ ?_
    have hG_sub : ((G.image Subtype.val : Finset T) : Set T) ⊆ immSucc t := fun _ hx ↦ by
      simp only [Finset.coe_image, mem_image, Finset.mem_coe, Subtype.exists] at hx
      obtain ⟨_, hs, -, rfl⟩ := hx; exact hs
    have hG_sum : ∑ s ∈ G, ν (cone s.1) = ∑ s ∈ G.image Subtype.val, ν (cone s) := by
      rw [Finset.sum_image]; exact fun _ _ _ _ h ↦ Subtype.ext h
    rw [hG_sum]; exact pref_le_cone_of_finset hfin_μ hdisj hW hS t hG_sub
  rw [measure_cone_eq_singleton_add_tsum t] at h_sup
  have h_tsum_ne : ∑' s : immSucc t, ν (cone s.1) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (by rw [measure_cone_eq_singleton_add_tsum t]; exact le_add_self) (measure_lt_top ν (cone t)))
  exact ENNReal.le_of_add_le_add_right h_tsum_ne h_sup

private theorem tendsto_tail_finset_of_wStarLimit_of_succLimit
    {μ : ℕ → Measure T} {ν η : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (hS : IsSuccLimit μ η)
    (t : T) {F : Finset T} (hF : (F : Set T) ⊆ immSucc t) :
    Tendsto (fun i ↦ μ i (⋃ s ∈ immSucc t \ (F : Set T), (cone s \ {s}))) atTop
      (𝓝 ((ν {t} - η {t}) + (∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F, ν (cone s)))) := by
  classical
  obtain ⟨C, hC, hle⟩ := hbound
  have hfin_μ : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ ⟨(hle i).trans_lt hC⟩
  have hfin_ν : IsFiniteMeasure ν := hW.isFiniteMeasure ⟨C, hC, hle⟩
  have h_pref_lim : Tendsto (fun i ↦ μ i {t} + μ i (immSucc t) + ∑ s ∈ F, μ i (cone s \ {s}))
      atTop (𝓝 (η {t} + ∑ s ∈ F, ν (cone s))) := by
    simpa using ((tendsto_singleton_zero hdisj t).add (hS t)).add
      (tendsto_finsetSum F fun s _ ↦ tendsto_cone_sdiff_singleton hfin_μ hdisj hW s)
  have h_eq : ∀ i, μ i (⋃ s ∈ immSucc t \ (F : Set T), (cone s \ {s})) =
      μ i (cone t) - (μ i {t} + μ i (immSucc t) + ∑ s ∈ F, μ i (cone s \ {s})) := fun i ↦ by
    have h_ne : μ i {t} + μ i (immSucc t) + ∑ s ∈ F, μ i (cone s \ {s}) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne⟩
    rw [measure_cone_split_finset hF (μ i)]; exact (ENNReal.add_sub_cancel_left h_ne).symm
  have h_tail_lim : Tendsto (fun i ↦ μ i (⋃ s ∈ immSucc t \ (F : Set T), (cone s \ {s}))) atTop
      (𝓝 (ν (cone t) - (η {t} + ∑ s ∈ F, ν (cone s)))) := by
    simp_rw [h_eq]; exact ENNReal.Tendsto.sub (hW t) h_pref_lim (Or.inl (measure_ne_top ν _))
  have h_sum_le_tsum : ∑ s ∈ F, ν (cone s) ≤ ∑' s : immSucc t, ν (cone s.1) := by
    let f : {x // x ∈ F} ↪ immSucc t :=
      ⟨fun x ↦ ⟨x.1, hF x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun p : immSucc t ↦ p.1) h)⟩
    have hF_sum : ∑ s ∈ F, ν (cone s) = ∑ s ∈ F.attach.map f, ν (cone s.1) := by
      rw [Finset.sum_map]; exact (Finset.sum_attach F fun s ↦ ν (cone s)).symm
    rw [hF_sum, tsum_eq_iSup_sum]
    exact le_iSup (fun G : Finset (immSucc t) ↦ ∑ s ∈ G, ν (cone s.1)) (F.attach.map f)
  have h_add :
      ((ν {t} - η {t}) + (∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F, ν (cone s))) +
        (η {t} + ∑ s ∈ F, ν (cone s)) = ν (cone t) := by
    calc _ = ((ν {t} - η {t}) + η {t}) +
        ((∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F, ν (cone s)) + ∑ s ∈ F, ν (cone s)) := by ac_rfl
      _ = ν {t} + ∑' s : immSucc t, ν (cone s.1) := by
          rw [tsub_add_cancel_of_le (succLimit_singleton_le_wStarLimit ⟨C, hC, hle⟩ hdisj hW hS t),
            tsub_add_cancel_of_le h_sum_le_tsum]
      _ = ν (cone t) := (measure_cone_eq_singleton_add_tsum t).symm
  have h_target_eq : ν (cone t) - (η {t} + ∑ s ∈ F, ν (cone s)) =
      (ν {t} - η {t}) + (∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F, ν (cone s)) :=
    (ENNReal.eq_sub_of_add_eq (ne_of_lt (lt_of_le_of_lt
      (pref_le_cone_of_finset hfin_μ hdisj hW hS t hF) (measure_lt_top ν (cone t)))) h_add).symm
  rwa [h_target_eq] at h_tail_lim

/-- When `immSucc t` is finite, `ν {t} = η {t}`. -/
theorem wStarLimit_singleton_eq_of_finite {μ : ℕ → Measure T} {ν η : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (hS : IsSuccLimit μ η) {t : T} (ht : (immSucc t).Finite) :
    ν {t} = η {t} := by
  let F : Finset T := ht.toFinset
  have hF : (F : Set T) = immSucc t := ht.coe_toFinset
  have hlim := tendsto_tail_finset_of_wStarLimit_of_succLimit hbound hdisj hW hS t hF.subset
  have h_tail_empty : (⋃ s ∈ immSucc t \ (F : Set T), (cone s \ {s})) = ∅ := by simp [hF]
  rw [h_tail_empty] at hlim; simp only [measure_empty] at hlim
  have heq0 : (ν {t} - η {t}) + (∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F, ν (cone s)) = 0 :=
    tendsto_nhds_unique hlim tendsto_const_nhds
  exact le_antisymm (tsub_eq_zero_iff_le.mp (add_eq_zero.mp heq0).1)
    (succLimit_singleton_le_wStarLimit hbound hdisj hW hS t)

/-- Unified exhaustion formula relating weak* and successor-determined limits at `t` along any
monotone finite exhaustion `F : ℕ → Finset T` of `immSucc t`. -/
theorem wStarLimit_singleton_eq_exhaustion {μ : ℕ → Measure T} {ν η : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (hS : IsSuccLimit μ η) (t : T)
    {F : ℕ → Finset T} (hF_mono : Monotone F) (hF_union : ⋃ j : ℕ, (F j : Set T) = immSucc t) :
    Tendsto (fun j ↦ limUnder atTop (fun i ↦ μ i (⋃ s ∈ immSucc t \ (F j : Set T), cone s \ {s})))
      atTop (𝓝 (ν {t} - η {t})) ∧
    ν {t} = η {t} +
      limUnder atTop (fun j ↦
        limUnder atTop (fun i ↦ μ i (⋃ s ∈ immSucc t \ (F j : Set T), cone s \ {s}))) := by
  obtain ⟨C, hC, hle⟩ := hbound
  have hfin_ν : IsFiniteMeasure ν := hW.isFiniteMeasure ⟨C, hC, hle⟩
  have hF_sub : ∀ j, (F j : Set T) ⊆ immSucc t := fun j ↦
    hF_union ▸ Set.subset_iUnion (fun k : ℕ ↦ (F k : Set T)) j
  have h_inner : ∀ j, limUnder atTop (fun i ↦ μ i (⋃ s ∈ immSucc t \ (F j : Set T), cone s \ {s})) =
      (ν {t} - η {t}) + (∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F j, ν (cone s)) := fun j ↦
    (tendsto_tail_finset_of_wStarLimit_of_succLimit ⟨C, hC, hle⟩ hdisj hW hS t
      (hF_sub j)).limUnder_eq
  simp_rw [h_inner]
  have h_sum_lim : Tendsto (fun j ↦ ∑ s ∈ F j, ν (cone s)) atTop
      (𝓝 (∑' s : immSucc t, ν (cone s.1))) := by
    let U : ℕ → Set T := fun j ↦ ⋃ s ∈ F j, cone s
    have hU_eq : ∀ j, ν (U j) = ∑ s ∈ F j, ν (cone s) := fun j ↦
      measure_biUnion_finset ((pairwiseDisjoint_cone_immSucc t).subset (hF_sub j))
        fun _ _ ↦ .of_discrete
    have hU_union : (⋃ j, U j) = ⋃ s : immSucc t, cone s.1 := by
      ext x; simp only [U, mem_iUnion, exists_prop]
      exact ⟨fun ⟨j, s, hsF, hxs⟩ ↦ ⟨⟨s, hF_sub j hsF⟩, hxs⟩,
        fun ⟨⟨s, hs⟩, hxs⟩ ↦ let ⟨j, hj⟩ := mem_iUnion.mp (hF_union ▸ hs); ⟨j, s, hj, hxs⟩⟩
    have hdisj_all : Pairwise (Disjoint on fun s : immSucc t ↦ cone s.1) :=
      fun s₁ s₂ hne ↦ pairwiseDisjoint_cone_immSucc t s₁.2 s₂.2 (Subtype.coe_ne_coe.mpr hne)
    have hU_lim : Tendsto (fun j ↦ ν (U j)) atTop (𝓝 (ν (⋃ j, U j))) :=
      tendsto_measure_iUnion_atTop (μ := ν) fun _ _ hj ↦
        Set.iUnion₂_subset fun s hs ↦
          Set.subset_biUnion_of_mem (u := fun s ↦ cone s) (hF_mono hj hs)
    rw [hU_union, measure_iUnion hdisj_all fun _ ↦ .of_discrete] at hU_lim
    simpa [hU_eq] using hU_lim
  have h_tsum_ne : ∑' s : immSucc t, ν (cone s.1) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (by rw [measure_cone_eq_singleton_add_tsum t]; exact le_add_self) (measure_lt_top ν (cone t)))
  have h_diff_lim : Tendsto (fun j ↦ ∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F j, ν (cone s))
      atTop (𝓝 0) := by
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds h_sum_lim (Or.inl h_tsum_ne)
  have h_outer : Tendsto
      (fun j ↦ (ν {t} - η {t}) + (∑' s : immSucc t, ν (cone s.1) - ∑ s ∈ F j, ν (cone s)))
      atTop (𝓝 (ν {t} - η {t})) := by simpa using tendsto_const_nhds.add h_diff_lim
  refine ⟨h_outer, ?_⟩; rw [h_outer.limUnder_eq]
  exact (add_tsub_cancel_of_le (succLimit_singleton_le_wStarLimit ⟨C, hC, hle⟩ hdisj hW hS t)).symm

/-- Explicit formula relating the weak* limit `ν` and successor-determined limit `η` along any
injective enumeration `e : ℕ → T` of `immSucc t`. -/
theorem wStarLimit_singleton_eq {μ : ℕ → Measure T} {ν η : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (hS : IsSuccLimit μ η) (t : T)
    {e : ℕ → T} (he_inj : Function.Injective e) (he_range : Set.range e = immSucc t) :
    Tendsto (fun j ↦ limUnder atTop (fun i ↦ μ i (⋃ k ≥ j, (cone (e k) \ {e k}))))
      atTop (𝓝 (ν {t} - η {t})) ∧
    ν {t} = η {t} +
      limUnder atTop (fun j ↦ limUnder atTop (fun i ↦ μ i (⋃ k ≥ j, (cone (e k) \ {e k})))) := by
  classical
  let F : ℕ → Finset T := fun j ↦ (Finset.range j).image e
  have hF_mono : Monotone F := fun _ _ hj ↦ Finset.image_subset_image (Finset.range_mono hj)
  have hF_union : ⋃ j : ℕ, (F j : Set T) = immSucc t := by
    rw [← he_range]; ext x
    simp only [F, Finset.coe_image, Finset.coe_range, mem_iUnion, mem_image, mem_Iio, mem_range]
    exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
  have hset_eq : ∀ j : ℕ,
      (⋃ s ∈ immSucc t \ (F j : Set T), cone s \ {s}) = ⋃ k ≥ j, (cone (e k) \ {e k}) := fun j ↦ by
    ext x
    simp only [F, Finset.coe_image, Finset.coe_range, mem_iUnion, Set.mem_sdiff, exists_prop]
    refine ⟨fun ⟨s, ⟨hs_imm, hs_not⟩, hx⟩ ↦ ?_, fun ⟨k, hjk, hx⟩ ↦ ⟨e k, ⟨he_range ▸ ⟨k, rfl⟩,
      fun ⟨m, hmj, hme⟩ ↦ by have := Set.mem_Iio.mp hmj; have := he_inj hme; omega⟩, hx⟩⟩
    obtain ⟨k, rfl⟩ := he_range ▸ hs_imm
    exact ⟨k, not_lt.mp fun hkj ↦ hs_not ⟨k, Set.mem_Iio.mpr hkj, rfl⟩, hx⟩
  simpa only [hset_eq] using
    wStarLimit_singleton_eq_exhaustion hbound hdisj hW hS t hF_mono hF_union

/-- The weak* and successor-determined limits agree at `t` iff the iterated tail limit vanishes. -/
theorem wStarLimit_singleton_eq_succLimit_iff {μ : ℕ → Measure T} {ν η : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    (hW : IsWStarLimit μ ν) (hS : IsSuccLimit μ η) (t : T)
    {e : ℕ → T} (he_inj : Function.Injective e) (he_range : Set.range e = immSucc t) :
    ν {t} = η {t} ↔ limUnder atTop
      (fun j ↦ limUnder atTop (fun i ↦ μ i (⋃ k ≥ j, (cone (e k) \ {e k})))) = 0 := by
  have hfor := (wStarLimit_singleton_eq hbound hdisj hW hS t he_inj he_range).2
  have _ : IsFiniteMeasure η := hS.isFiniteMeasure hbound
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by rw [hfor, h0, add_zero]⟩
  have h' : η {t} + 0 = η {t} +
      limUnder atTop (fun j ↦ limUnder atTop (fun i ↦ μ i (⋃ k ≥ j, (cone (e k) \ {e k})))) := by
    rw [add_zero]; exact heq ▸ hfor
  exact ((ENNReal.add_right_inj (measure_ne_top η {t})).mp h').symm

end FormulaWSucc

/-! ### Pairwise Incomparable High-Mass Supports (`prop:agm-incomparable`) -/

section Incomparable

variable {T : Type*} [PartialOrder T] [OrderBot T] [Countable T] [hT : RootedWFCountableTree T]
  [MeasurableSpace T] [MeasurableSingletonClass T]

/-- Extraction of pairwise incomparable high-mass support subsets from any uniformly bounded,
disjointly supported sequence of measures on a rooted well-founded countable tree. -/
theorem exists_pairwiseIncomparable_support {μ : ℕ → Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : ℕ → ℕ) (G : ℕ → Set T),
      StrictMono σ ∧ (∀ i, G i ⊆ supp (μ (σ i))) ∧
      (∀ i, μ (σ i) (Set.univ \ G i) ≤ ENNReal.ofReal ε) ∧
      (∀ i j, i ≠ j → ∀ s ∈ G i, ∀ t ∈ G j, ¬(s ≤ t) ∧ ¬(t ≤ s)) := by
  classical
  obtain ⟨C, hC, hle⟩ := hbound
  obtain ⟨ν, τ, hν_fin, hτ, hW⟩ := exists_subseq_wStarLimit ⟨C, hC, hle⟩
  let μ' : ℕ → Measure T := μ ∘ τ
  have hdisj' : Pairwise (Disjoint on fun i ↦ supp (μ' i)) :=
    fun _ _ hij ↦ hdisj (hτ.injective.ne hij)
  have hfin' : ∀ i, IsFiniteMeasure (μ' i) := fun i ↦ ⟨(hle (τ i)).trans_lt hC⟩
  have hε4_lt_2 : ENNReal.ofReal (ε / 4) < ENNReal.ofReal (ε / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨K, -, hK⟩ := exists_finset_subset_measure_diff_le (μ := ν) Set.univ
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 4))
  let D : Finset T := K.biUnion fun k ↦ (hT.iic_finite k).toFinset
  have hStep : ∀ (idx : ℕ) (H : Finset T), (H : Set T) ∩ D = ∅ →
      ∃ (idx' : ℕ) (G : Finset T), idx < idx' ∧ (G : Set T) ⊆ supp (μ' idx') ∧
        (G : Set T) ∩ D = ∅ ∧ μ' idx' (Set.univ \ G) ≤ ENNReal.ofReal ε ∧
        (∀ s ∈ H, ∀ t ∈ G, ¬(s ≤ t) ∧ ¬(t ≤ s)) := by
    intro idx H hHD
    let U : Set T := ⋃ h ∈ H, cone h
    have hU_sub : U ⊆ Set.univ \ K := fun x hx ↦ ⟨Set.mem_univ x, fun hxK ↦ by
      simp only [U, mem_iUnion, mem_cone_iff, exists_prop] at hx
      obtain ⟨h, hhH, hhx⟩ := hx
      exact Set.notMem_empty h (hHD ▸ ⟨hhH,
        Finset.mem_biUnion.mpr ⟨x, hxK, (Set.Finite.mem_toFinset _).mpr hhx⟩⟩)⟩
    obtain ⟨M, -, hM_disj, hUM⟩ := finset_cone_biUnion_minimal H
    have hU_tendsto : Tendsto (fun i ↦ μ' i U) atTop (𝓝 (ν U)) := by
      have hU_eq : U = ⋃ h ∈ M, cone h := hUM
      rw [hU_eq]; simp_rw [measure_biUnion_finset hM_disj fun _ _ ↦ .of_discrete]
      exact tendsto_finsetSum M fun h _ ↦ hW h
    let E : Finset T := D ∪ H.biUnion fun h ↦ (hT.iic_finite h).toFinset
    obtain ⟨idx', h_idx', hE0, hU_lt⟩ := ((eventually_gt_atTop idx).and
      ((eventually_measure_finset_eq_zero_of_pairwise_disjoint hdisj' E).and
        (hU_tendsto (Iio_mem_nhds (((measure_mono hU_sub).trans hK).trans_lt hε4_lt_2))))).exists
    let S : Set T := supp (μ' idx') \ ((E : Set T) ∪ U)
    have h_diff_S : μ' idx' (Set.univ \ S) ≤ ENNReal.ofReal (ε / 2) := by
      have hsub : Set.univ \ S ⊆ (supp (μ' idx'))ᶜ ∪ (E : Set T) ∪ U := fun x hx_not ↦
        if hxs : x ∈ supp (μ' idx') then
          if hxE : x ∈ (E : Set T) then Or.inl (Or.inr hxE)
          else if hxU : x ∈ U then Or.inr hxU
          else False.elim (hx_not.2 ⟨hxs, fun h ↦ h.elim hxE hxU⟩)
        else Or.inl (Or.inl hxs)
      calc μ' idx' (Set.univ \ S)
        _ ≤ μ' idx' ((supp (μ' idx'))ᶜ ∪ (E : Set T) ∪ U) := measure_mono hsub
        _ ≤ μ' idx' (supp (μ' idx'))ᶜ + μ' idx' E + μ' idx' U :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ ≤ 0 + 0 + ENNReal.ofReal (ε / 2) := by
            rw [measure_compl_supp, hE0]; exact add_le_add (by simp) hU_lt.le
        _ = ENNReal.ofReal (ε / 2) := by simp
    obtain ⟨G, hGS, hG_diff⟩ := exists_finset_subset_measure_diff_le (μ := μ' idx') S
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2))
    refine ⟨idx', G, h_idx', fun x hx ↦ (hGS hx).1, ?_, ?_, ?_⟩
    · rw [Set.eq_empty_iff_forall_notMem]
      exact fun x ⟨hxG, hxD⟩ ↦ (hGS hxG).2 (Or.inl (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_coe.mp hxD))))
    · have hsub_G : Set.univ \ (G : Set T) ⊆ (Set.univ \ S) ∪ (S \ (G : Set T)) := fun x hx_not ↦
        if hxS : x ∈ S then Or.inr ⟨hxS, fun hxG ↦ hx_not.2 hxG⟩ else Or.inl ⟨Set.mem_univ x, hxS⟩
      calc μ' idx' (Set.univ \ G)
        _ ≤ μ' idx' ((Set.univ \ S) ∪ (S \ G)) := measure_mono hsub_G
        _ ≤ μ' idx' (Set.univ \ S) + μ' idx' (S \ G) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add h_diff_S hG_diff
        _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    · intro s hsH t htG; have htS := hGS htG
      exact ⟨fun hst ↦ htS.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨s, hsH, hst⟩)), fun hts ↦
        htS.2 (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨s, hsH, (Set.Finite.mem_toFinset _).mpr hts⟩))))⟩
  let State := { p : ℕ × Finset T × Finset T //
    (p.2.1 : Set T) ⊆ supp (μ' p.1) ∧ (p.2.2 : Set T) ∩ D = ∅ ∧
    (p.2.1 : Set T) ⊆ (p.2.2 : Set T) ∧ μ' p.1 (Set.univ \ p.2.1) ≤ ENNReal.ofReal ε }
  have h0 := hStep 0 ∅ (by simp)
  let seq : ℕ → State := Nat.rec
    ⟨(h0.choose, h0.choose_spec.choose, h0.choose_spec.choose), h0.choose_spec.choose_spec.2.1,
      h0.choose_spec.choose_spec.2.2.1, Set.Subset.rfl, h0.choose_spec.choose_spec.2.2.2.1⟩
    fun _ st ↦
      let hst := hStep st.1.1 st.1.2.2 st.2.2.1
      ⟨(hst.choose, hst.choose_spec.choose, st.1.2.2 ∪ hst.choose_spec.choose),
        hst.choose_spec.choose_spec.2.1,
        by rw [Finset.coe_union, Set.union_inter_distrib_right, st.2.2.1,
             hst.choose_spec.choose_spec.2.2.1, Set.empty_union],
        by rw [Finset.coe_union]; exact Set.subset_union_right, hst.choose_spec.choose_spec.2.2.2.1⟩
  have hseq_lt : ∀ n, (seq n).1.1 < (seq (n + 1)).1.1 := fun n ↦
    (hStep (seq n).1.1 (seq n).1.2.2 (seq n).2.2.1).choose_spec.choose_spec.1
  have hseq_H_mono : ∀ ⦃i j : ℕ⦄, i ≤ j →
      ((seq i).1.2.2 : Set T) ⊆ ((seq j).1.2.2 : Set T) := fun i j hij ↦ by
    induction hij with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      refine ih.trans ?_; change ((seq m).1.2.2 : Set T) ⊆ ((seq m).1.2.2 ∪ _ : Finset T)
      rw [Finset.coe_union]; exact Set.subset_union_left
  have hseq_incomp : ∀ (n : ℕ), ∀ s ∈ (seq n).1.2.2, ∀ t ∈ (seq (n + 1)).1.2.1,
      ¬(s ≤ t) ∧ ¬(t ≤ s) := fun n s hs t ht ↦
    (hStep (seq n).1.1 (seq n).1.2.2 (seq n).2.2.1).choose_spec.choose_spec.2.2.2.2 s hs t ht
  refine ⟨fun n ↦ τ (seq n).1.1, fun n ↦ ((seq n).1.2.1 : Set T),
    hτ.comp (strictMono_nat_of_lt_succ hseq_lt), fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2.2.2, ?_⟩
  intro i j hij s hs t ht
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact hseq_incomp (i + k) s (hseq_H_mono (Nat.le_add_right i k) ((seq i).2.2.2.1 hs)) t ht
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    have hin := hseq_incomp (j + k) t
      (hseq_H_mono (Nat.le_add_right j k) ((seq j).2.2.2.1 ht)) s hs
    exact ⟨hin.2, hin.1⟩

end Incomparable

/-! ### The Splitting Lemma (`lem:agm-splitting`) -/

section Splitting

variable {T : Type*} [PartialOrder T] [OrderBot T] [Countable T] [RootedWFCountableTree T]
  [MeasurableSpace T] [MeasurableSingletonClass T]

/-- Partition-level splitting lemma without passing to a subsequence: if a bounded disjointly
supported sequence `(μ_i)` converges in the successor-determined sense to `ν`, then each
`supp (μ i)` partitions into `A i ⊔ B i` so that `(μ i).restrict (A i)` converges both weak* and
successor-wise to `ν`, while `((μ i).restrict (B i)) (immSucc t)` is eventually zero for every
node `t`. -/
theorem exists_partition_splitting_succLimit {μ : ℕ → Measure T} {ν : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i))) (hS : IsSuccLimit μ ν) :
    ∃ A B : ℕ → Set T, (∀ i, Disjoint (A i) (B i)) ∧ (∀ i, A i ∪ B i = supp (μ i)) ∧
      IsWStarLimit (fun i ↦ (μ i).restrict (A i)) ν ∧
      IsSuccLimit (fun i ↦ (μ i).restrict (A i)) ν ∧
      (∀ t : T, ∀ᶠ i in atTop, ((μ i).restrict (B i)) (immSucc t) = 0) ∧
      IsSuccLimit (fun i ↦ (μ i).restrict (B i)) 0 := by
  classical
  obtain ⟨C, hC, hle⟩ := hbound
  have hfin_μ : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ ⟨(hle i).trans_lt hC⟩
  have hfin_ν : IsFiniteMeasure ν := hS.isFiniteMeasure ⟨C, hC, hle⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat T
  let F : ℕ → Finset T := fun m ↦ (Finset.range m).image enum
  have hF_mono : Monotone F := fun _ _ hm ↦ Finset.image_subset_image (Finset.range_mono hm)
  have hF_union : ⋃ m : ℕ, (F m : Set T) = Set.univ := by
    ext t; simp only [mem_iUnion, Finset.mem_coe, F, Finset.mem_image, Finset.mem_range, mem_univ,
      iff_true]
    obtain ⟨n, rfl⟩ := henum t; exact ⟨n + 1, n, Nat.lt_succ_self n, rfl⟩
  have herr_tendsto : ∀ m : ℕ,
      Tendsto (fun i ↦ ∑ r ∈ F m, |(μ i (immSucc r)).toReal - (ν {r}).toReal|) atTop (𝓝 0) := by
    intro m; have h0 : ∑ _r ∈ F m, (0 : ℝ) = 0 := by simp
    rw [← h0]; refine tendsto_finsetSum (F m) fun r _ ↦ ?_
    have h_real : Tendsto (fun i ↦ (μ i (immSucc r)).toReal) atTop (𝓝 (ν {r}).toReal) :=
      (ENNReal.tendsto_toReal (measure_ne_top ν {r})).comp (hS r)
    simpa using (h_real.sub (tendsto_const_nhds (x := (ν {r}).toReal))).abs
  have hN_step : ∀ m : ℕ, ∃ M : ℕ, ∀ i ≥ M,
      ∑ r ∈ F (m + 1), |(μ i (immSucc r)).toReal - (ν {r}).toReal| ≤ 1 / ((m : ℝ) + 2) := fun m ↦ by
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    simpa [Filter.eventually_atTop] using (herr_tendsto (m + 1)).eventually (ge_mem_nhds hpos)
  let N : ℕ → ℕ := Nat.rec 0 fun m prev ↦ max (prev + 1) (hN_step m).choose
  have hN_strictMono : StrictMono N := strictMono_nat_of_lt_succ fun m ↦
    lt_max_of_lt_left (Nat.lt_succ_self (N m))
  have hN_bound : ∀ m i, N m ≤ i →
      ∑ r ∈ F m, |(μ i (immSucc r)).toReal - (ν {r}).toReal| ≤ 1 / ((m : ℝ) + 1) := by
    intro m i hi; cases m with
    | zero => simp [F]
    | succ m =>
      have hM : (hN_step m).choose ≤ i := (le_max_right (N m + 1) _).trans hi
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        (hN_step m).choose_spec i hM
  let k : ℕ → ℕ := fun i ↦
    (Finset.range (i + 1)).sup fun m ↦ @ite _ (N m ≤ i) (Classical.propDecidable _) m 0
  have hk_le : ∀ i, N (k i) ≤ i := fun i ↦ Finset.sup_induction (p := fun m ↦ N m ≤ i)
    (by simp [N]) (fun {a} ha {b} hb ↦ by rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;>
      simp [h, ha, hb])
    (fun m _ ↦ by split_ifs with hm <;> [exact hm; simp [N]])
  have hk_ge : ∀ m i, N m ≤ i → m ≤ k i := fun m i hmi ↦
    calc m = @ite _ (N m ≤ i) (Classical.propDecidable _) m 0 := by simp [hmi]
      _ ≤ k i := Finset.le_sup
          (f := fun m ↦ @ite _ (N m ≤ i) (Classical.propDecidable _) m 0)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_strictMono.id_le m).trans hmi)))
  have hk_tendsto : Tendsto k atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨N m, fun i hi ↦ hk_ge m i hi⟩
  let A : ℕ → Set T := fun i ↦ supp (μ i) ∩ ⋃ r ∈ F (k i), immSucc r
  let B : ℕ → Set T := fun i ↦ supp (μ i) \ A i
  have h_ev_A : ∀ t : T, ∀ᶠ i in atTop, immSucc t ∩ supp (μ i) ⊆ A i := fun t ↦
    let ⟨m₀, hm₀⟩ := mem_iUnion.mp (hF_union ▸ Set.mem_univ t)
    Filter.eventually_atTop.mpr ⟨N m₀, fun i hi _ ⟨hx_imm, hx_supp⟩ ↦
      ⟨hx_supp, Set.mem_iUnion₂.mpr ⟨t, hF_mono (hk_ge m₀ i hi) (Finset.mem_coe.mp hm₀), hx_imm⟩⟩⟩
  have h_ev_B0 : ∀ t : T, ∀ᶠ i in atTop, ((μ i).restrict (B i)) (immSucc t) = 0 := fun t ↦ by
    filter_upwards [h_ev_A t] with i hi
    rw [Measure.restrict_apply .of_discrete]
    exact measure_eq_zero_of_disjoint_supp (Set.disjoint_left.mpr fun _ ⟨hx1, hx2⟩ hx3 ↦
      hx2.2 (hi ⟨hx1, hx3⟩))
  have h_S_B0 : IsSuccLimit (fun i ↦ (μ i).restrict (B i)) 0 := fun t ↦ by
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h_ev_B0 t)
    simp only [FunLike.coe_zero, Pi.zero_apply]; exact tendsto_atTop_of_eventually_const hN₀
  have h_S_A : IsSuccLimit (fun i ↦ (μ i).restrict (A i)) ν := fun t ↦ by
    have hev_eq : ∀ᶠ i in atTop, ((μ i).restrict (A i)) (immSucc t) = μ i (immSucc t) := by
      filter_upwards [h_ev_A t] with i hi
      rw [Measure.restrict_apply .of_discrete, ← measure_inter_supp (μ i) (immSucc t)]
      congr 1; ext x
      exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2.1⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hi ⟨hx1, hx2⟩⟩⟩
    exact (hS t).congr' (hev_eq.mono fun _ h ↦ h.symm)
  have h_W_A : IsWStarLimit (fun i ↦ (μ i).restrict (A i)) ν := by
    intro t
    have hν_tail : Tendsto (fun m ↦ (ν (Set.univ \ F m)).toReal) atTop (𝓝 0) := by
      have hU_lim : Tendsto (fun m ↦ ν (F m : Set T)) atTop (𝓝 (ν Set.univ)) := by
        rw [← hF_union]
        exact tendsto_measure_iUnion_atTop fun _ _ hm ↦ Finset.coe_subset.mpr (hF_mono hm)
      simp_rw [fun m ↦ measure_sdiff (Set.subset_univ (F m : Set T))
        MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top ν _)]
      have h_lim0 : Tendsto (fun m ↦ ν Set.univ - ν (F m : Set T)) atTop
          (𝓝 (ν Set.univ - ν Set.univ)) :=
        ENNReal.Tendsto.sub tendsto_const_nhds hU_lim (Or.inl (measure_ne_top ν _))
      rw [tsub_self] at h_lim0
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_lim0
    have h_bound_lim :
        Tendsto (fun i ↦ (1 : ℝ) / ((k i : ℝ) + 1) + (ν (Set.univ \ F (k i))).toReal)
          atTop (𝓝 0) := by
      have h_inv : Tendsto (fun i ↦ (1 : ℝ) / ((k i : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hk_tendsto).atTop_add tendsto_const_nhds)
      simpa using h_inv.add (hν_tail.comp hk_tendsto)
    have h_real_lim : Tendsto (fun i ↦ (((μ i).restrict (A i)) (cone t)).toReal) atTop
        (𝓝 (ν (cone t)).toReal) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_bound_lim
      filter_upwards [eventually_notMem_supp_of_pairwise_disjoint hdisj t] with i hti
      let Fc : Finset T := (F (k i)).filter (· ∈ cone t)
      have h_inter_eq : cone t ∩ A i = supp (μ i) ∩ ⋃ r ∈ Fc, immSucc r := by
        ext x; simp only [mem_inter_iff, A, mem_iUnion, exists_prop, Fc, Finset.mem_filter]
        refine ⟨fun ⟨hxt, hxs, r, hrF, hxr⟩ ↦ ⟨hxs, r, ⟨hrF, by
          by_contra hr_not; exact hti (mem_immSucc_inter_cone_eq ⟨hxr, hxt⟩ hr_not ▸ hxs)⟩, hxr⟩,
          fun ⟨hxs, r, ⟨hrF, hrt⟩, hxr⟩ ↦ ⟨immSucc_subset_cone hrt hxr, hxs, r, hrF, hxr⟩⟩
      have h_mu_real : (((μ i).restrict (A i)) (cone t)).toReal =
          ∑ r ∈ Fc, (μ i (immSucc r)).toReal := by
        rw [Measure.restrict_apply .of_discrete, h_inter_eq, Set.inter_comm, measure_inter_supp,
          measure_biUnion_finset (fun _ _ _ _ hr ↦ pairwiseDisjoint_immSucc hr)
            fun _ _ ↦ .of_discrete, ENNReal.toReal_sum fun r _ ↦ measure_ne_top (μ i) _]
      have h_nu_Fc : ∑ r ∈ Fc, (ν {r}).toReal = (ν ((F (k i) : Set T) ∩ cone t)).toReal := by
        have hFc_eq : (Fc : Set T) = (F (k i) : Set T) ∩ cone t := by ext x; simp [Fc]
        rw [← hFc_eq, ← ENNReal.toReal_sum fun r _ ↦ measure_ne_top ν _,
          ← measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
            fun _ _ ↦ .of_discrete]
        congr 2; ext x; simp
      have h_nu_diff : (ν (cone t)).toReal - (ν ((F (k i) : Set T) ∩ cone t)).toReal =
          (ν (cone t \ F (k i))).toReal := by
        have hsub : (F (k i) : Set T) ∩ cone t ⊆ cone t := Set.inter_subset_right
        have heq_set : cone t \ ((F (k i) : Set T) ∩ cone t) = cone t \ F (k i) := by ext x; simp
        rw [← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top ν _),
          ← measure_sdiff hsub MeasurableSet.of_discrete.nullMeasurableSet (measure_ne_top ν _),
          heq_set]
      have h_err1 : |∑ r ∈ Fc, (μ i (immSucc r)).toReal - ∑ r ∈ Fc, (ν {r}).toReal| ≤
            1 / ((k i : ℝ) + 1) := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ r ∈ Fc, |(μ i (immSucc r)).toReal - (ν {r}).toReal| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ F (k i), |(μ i (immSucc r)).toReal - (ν {r}).toReal| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ abs_nonneg _
          _ ≤ 1 / ((k i : ℝ) + 1) := hN_bound (k i) i (hk_le i)
      have h_err2 : |∑ r ∈ Fc, (ν {r}).toReal - (ν (cone t)).toReal| ≤
            (ν (Set.univ \ F (k i))).toReal := by
        rw [h_nu_Fc, abs_sub_comm, h_nu_diff, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono (measure_ne_top ν _)
          (measure_mono (Set.sdiff_subset_sdiff_left (Set.subset_univ _)))
      calc ‖(((μ i).restrict (A i)) (cone t)).toReal - (ν (cone t)).toReal‖
        _ = |∑ r ∈ Fc, (μ i (immSucc r)).toReal - (ν (cone t)).toReal| := by
            rw [Real.norm_eq_abs, h_mu_real]
        _ ≤ |∑ r ∈ Fc, (μ i (immSucc r)).toReal - ∑ r ∈ Fc, (ν {r}).toReal| +
            |∑ r ∈ Fc, (ν {r}).toReal - (ν (cone t)).toReal| := abs_sub_le _ _ _
        _ ≤ 1 / ((k i : ℝ) + 1) + (ν (Set.univ \ F (k i))).toReal := add_le_add h_err1 h_err2
    have h_ofReal := ENNReal.tendsto_ofReal h_real_lim
    rw [ENNReal.ofReal_toReal (measure_ne_top ν _)] at h_ofReal
    refine h_ofReal.congr fun i ↦ ENNReal.ofReal_toReal (ne_of_lt (by
      rw [Measure.restrict_apply .of_discrete]
      exact (measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top (μ i) _)))
  exact ⟨A, B, fun _ ↦ disjoint_sdiff_self_right,
    fun _ ↦ Set.union_sdiff_cancel Set.inter_subset_left, h_W_A, h_S_A, h_ev_B0, h_S_B0⟩

/-- The Argyros–Georgiou–Motakis splitting lemma: for any bounded disjointly supported sequence
`(μ_i)` with `IsSuccLimit μ ν`, there exist a strictly increasing subsequence `σ` and partitions
`A i ⊔ B i = supp (μ (σ i))` such that `(μ (σ i)).restrict (A i)` converges both weak* and
successor-wise to `ν`, while `((μ (σ i)).restrict (B i)) (immSucc t)` is eventually zero for
every `t : T`. -/
theorem exists_splitting_succLimit {μ : ℕ → Measure T} {ν : Measure T}
    (hbound : ∃ C < ⊤, ∀ i, μ i Set.univ ≤ C)
    (hdisj : Pairwise (Disjoint on fun i ↦ supp (μ i))) (hS : IsSuccLimit μ ν) :
    ∃ (σ : ℕ → ℕ) (A B : ℕ → Set T), StrictMono σ ∧ (∀ i, Disjoint (A i) (B i)) ∧
      (∀ i, A i ∪ B i = supp (μ (σ i))) ∧ IsWStarLimit (fun i ↦ (μ (σ i)).restrict (A i)) ν ∧
      IsSuccLimit (fun i ↦ (μ (σ i)).restrict (A i)) ν ∧
      (∀ t : T, ∀ᶠ i in atTop, ((μ (σ i)).restrict (B i)) (immSucc t) = 0) ∧
      IsSuccLimit (fun i ↦ (μ (σ i)).restrict (B i)) 0 :=
  let ⟨A, B, h_disj, h_union, hW, hS_A, hB0, hS_B⟩ :=
    exists_partition_splitting_succLimit hbound hdisj hS
  ⟨id, A, B, strictMono_id, h_disj, h_union, hW, hS_A, hB0, hS_B⟩

end Splitting

end TreeMeasure

/-! ### Benchmark: Finite Prefix Tree $[\mathbb{N}]^{\le k}$ and Pair-Dirac Example -/

/-- The tree $[\mathbb{N}]^{\le k}$ of finite subsets of `ℕ` of cardinality at most `k`, ordered by
initial segments. -/
@[ext]
structure PrefixFinsetTree (k : ℕ) : Type where
  /-- The underlying finite subset of `ℕ`. -/
  val : Finset ℕ
  /-- The cardinality bound `val.card ≤ k`. -/
  card_le : val.card ≤ k

namespace PrefixFinsetTree
/-- `PrefixFinsetTree k` is countable. -/
instance instCountable (k : ℕ) : Countable (PrefixFinsetTree k) :=
  Function.Injective.countable (f := PrefixFinsetTree.val) fun _ _ h ↦ PrefixFinsetTree.ext h
/-- Initial-segment partial order on `PrefixFinsetTree k`. -/
instance instPartialOrder (k : ℕ) : PartialOrder (PrefixFinsetTree k) where
  le s t := s.val ⊆ t.val ∧ ∀ x ∈ s.val, ∀ y ∈ t.val, y ≤ x → y ∈ s.val
  le_refl s := ⟨Subset.rfl, fun _ _ _ hy _ ↦ hy⟩
  le_trans _ _ _ hst htu := ⟨hst.1.trans htu.1, fun x hxs y hyu hyx ↦
    hst.2 x hxs y (htu.2 x (hst.1 hxs) y hyu hyx) hyx⟩
  le_antisymm _ _ hst hts := PrefixFinsetTree.ext (Finset.Subset.antisymm hst.1 hts.1)
/-- Characterization of the initial-segment order on `PrefixFinsetTree k`. -/
@[simp] theorem le_iff {k : ℕ} {s t : PrefixFinsetTree k} :
    s ≤ t ↔ s.val ⊆ t.val ∧ ∀ x ∈ s.val, ∀ y ∈ t.val, y ≤ x → y ∈ s.val := Iff.rfl
/-- The empty subset `∅` is the least element of `PrefixFinsetTree k`. -/
instance instOrderBot (k : ℕ) : OrderBot (PrefixFinsetTree k) where
  bot := ⟨∅, Nat.zero_le k⟩
  bot_le _ := ⟨Finset.empty_subset _, fun _ hx ↦ by simp at hx⟩
/-- The underlying finite set of `⊥ : PrefixFinsetTree k` is `∅`. -/
@[simp] theorem val_bot (k : ℕ) : (⊥ : PrefixFinsetTree k).val = ∅ := rfl
/-- The discrete measurable space `⊤` on `PrefixFinsetTree k`. -/
instance instMeasurableSpace (k : ℕ) : MeasurableSpace (PrefixFinsetTree k) := ⊤
/-- `PrefixFinsetTree k` carries the discrete measurable space structure. -/
instance instDiscreteMeasurableSpace (k : ℕ) : DiscreteMeasurableSpace (PrefixFinsetTree k) :=
  inferInstance
/-- `PrefixFinsetTree k` is a rooted well-founded countable tree. -/
instance instRootedWFCountableTree (k : ℕ) : RootedWFCountableTree (PrefixFinsetTree k) where
  iic_finite t := Set.Finite.of_finite_image (t.val.powerset.finite_toSet.subset fun _ ⟨_, hst, h⟩ ↦
    h ▸ Finset.mem_coe.mpr (Finset.mem_powerset.mpr hst.1)) fun _ _ _ _ h ↦ PrefixFinsetTree.ext h
  iic_isChain t := fun s₁ hs₁ s₂ hs₂ _ ↦ by
    by_contra hnot; rw [not_or] at hnot
    obtain ⟨x, hx1, hx2⟩ := Finset.not_subset.mp fun hsub ↦
      hnot.1 ⟨hsub, fun x hxs y hys hyx ↦ hs₁.2 x hxs y (hs₂.1 hys) hyx⟩
    obtain ⟨y, hy2, hy1⟩ := Finset.not_subset.mp fun hsub ↦
      hnot.2 ⟨hsub, fun x hxs y hys hyx ↦ hs₂.2 x hxs y (hs₁.1 hys) hyx⟩
    exact (le_total x y).elim (fun hxy ↦ hx2 (hs₂.2 y hy2 x (hs₁.1 hx1) hxy))
      (fun hyx ↦ hy1 (hs₁.2 x hx1 y (hs₂.1 hy2) hyx))
  wellFounded_gt := InvImage.wf (fun t : PrefixFinsetTree k ↦ k - t.val.card) Nat.lt_wfRel.wf
    |>.mono fun a b hba ↦
      have hssub : b.val ⊂ a.val := Finset.ssubset_iff_subset_ne.mpr
        ⟨hba.le.1, fun heq ↦ hba.ne (PrefixFinsetTree.ext heq)⟩
      Nat.sub_lt_sub_left (lt_of_lt_of_le (Finset.card_lt_card hssub) a.card_le)
        (Finset.card_lt_card hssub)
/-- The singleton `{n}` in `PrefixFinsetTree 2`. -/
@[expose] def singletonNode (n : ℕ) : PrefixFinsetTree 2 := ⟨{n}, by simp⟩
/-- The pair node `{i, i + 1}` in `PrefixFinsetTree 2` (`[ℕ]^{≤ 2}`). -/
@[expose] def pairNode (i : ℕ) : PrefixFinsetTree 2 := ⟨{i, i + 1}, Finset.card_le_two⟩
/-- The underlying set of `singletonNode n` is `{n}`. -/
@[simp] theorem val_singletonNode (n : ℕ) : (singletonNode n).val = {n} := rfl
/-- The underlying set of `pairNode i` is `{i, i + 1}`. -/
@[simp] theorem val_pairNode (i : ℕ) : (pairNode i).val = {i, i + 1} := rfl
/-- The map `i ↦ pairNode i` is injective. -/
theorem pairNode_injective : Function.Injective pairNode := fun i j hij ↦ by
  have heq : ({i, i + 1} : Finset ℕ) = {j, j + 1} := congrArg PrefixFinsetTree.val hij
  have hi : i ∈ ({j, j + 1} : Finset ℕ) := heq ▸ Finset.mem_insert_self i _
  have hj : j ∈ ({i, i + 1} : Finset ℕ) := heq.symm ▸ Finset.mem_insert_self j _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj; omega
/-- Every singleton node `singletonNode n` is an immediate successor of `⊥`. -/
theorem bot_covBy_singletonNode (n : ℕ) : (⊥ : PrefixFinsetTree 2) ⋖ singletonNode n := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, fun c hbc hcs ↦ ?_⟩
  · have := congrArg PrefixFinsetTree.val h; simp [singletonNode] at this
  · have h1 : (⊥ : PrefixFinsetTree 2).val.card < c.val.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hbc.le.1, fun h ↦ hbc.ne (PrefixFinsetTree.ext h)⟩)
    have h2 : c.val.card < (singletonNode n).val.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hcs.le.1, fun h ↦ hcs.ne (PrefixFinsetTree.ext h)⟩)
    simp only [val_bot, Finset.card_empty, val_singletonNode, Finset.card_singleton] at h1 h2
    omega
/-- Immediate successors of `⊥` in `PrefixFinsetTree 2` are precisely the singleton nodes. -/
theorem mem_immSucc_bot_iff {s : PrefixFinsetTree 2} :
    s ∈ RootedWFCountableTree.immSucc (⊥ : PrefixFinsetTree 2) ↔ ∃ n, s = singletonNode n := by
  refine ⟨fun hs ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ bot_covBy_singletonNode n⟩
  have hgt : 0 < s.val.card := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs.le.1, fun h ↦ hs.ne (PrefixFinsetTree.ext h)⟩)
  have hcard : s.val.card = 1 := by
    by_contra hne1
    have h2 : s.val.card = 2 := by have := s.card_le; omega
    let c : PrefixFinsetTree 2 := ⟨{s.val.min' (Finset.card_pos.mp hgt)}, by simp⟩
    have hbc : (⊥ : PrefixFinsetTree 2) < c := lt_of_le_of_ne bot_le fun h ↦ by
      have := congrArg PrefixFinsetTree.val h; simp [c] at this
    have hcs : c < s := ⟨⟨Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _),
      fun x hx y hy hyx ↦ by
        rw [Finset.mem_singleton] at hx ⊢; subst hx
        exact le_antisymm hyx (Finset.min'_le _ _ hy)⟩,
      fun hsc ↦ by
        have hcard_le := Finset.card_le_card hsc.1
        have hc1 : c.val.card = 1 := by simp [c]
        omega⟩
    exact hs.2 hbc hcs
  obtain ⟨n, hn⟩ := Finset.card_eq_one.mp hcard; exact ⟨n, PrefixFinsetTree.ext hn⟩
/-- Nodes of cardinality `2` in `PrefixFinsetTree 2` are leaves (have no immediate successors). -/
theorem immSucc_eq_empty_of_card_eq_two {t : PrefixFinsetTree 2} (ht : t.val.card = 2) :
    RootedWFCountableTree.immSucc t = ∅ := by
  ext s; simp only [RootedWFCountableTree.mem_immSucc_iff, mem_empty_iff_false, iff_false]; intro hs
  have hlt : t.val.card < s.val.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hs.le.1, fun h ↦ hs.ne (PrefixFinsetTree.ext h)⟩)
  have := s.card_le; omega
end PrefixFinsetTree

namespace TreeMeasure
open PrefixFinsetTree RootedWFCountableTree
/-- The disjointly supported sequence of Dirac point masses `δ_{{i, i+1}}` on `[ℕ]^{≤ 2}`. -/
noncomputable def diracPairSeq (i : ℕ) : Measure (PrefixFinsetTree 2) := Measure.dirac (pairNode i)
/-- Each measure `diracPairSeq i` has total mass at most `1`. -/
theorem diracPairSeq_bounded (i : ℕ) : diracPairSeq i Set.univ ≤ 1 := by simp [diracPairSeq]
/-- The measures `diracPairSeq i` have pairwise disjoint discrete supports. -/
theorem diracPairSeq_disjointlySupported :
    Pairwise (Disjoint on fun i ↦ supp (diracPairSeq i)) := fun i j hij ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
  simp only [mem_supp_iff, diracPairSeq, Measure.dirac_apply' _ .of_discrete] at hxi hxj
  have h1 : x = pairNode i := by by_contra hne; simp [Set.indicator_of_notMem
    (Set.notMem_singleton_iff.mpr (Ne.symm hne))] at hxi
  have h2 : x = pairNode j := by by_contra hne; simp [Set.indicator_of_notMem
    (Set.notMem_singleton_iff.mpr (Ne.symm hne))] at hxj
  exact hij (pairNode_injective (h1.symm.trans h2))
/-- On `[ℕ]^{≤ 2}`, the sequence `δ_{{i, i+1}}` converges weak* to `δ_⊥`. -/
theorem diracPairSeq_isWStarLimit :
    IsWStarLimit diracPairSeq (Measure.dirac (⊥ : PrefixFinsetTree 2)) := by
  intro t; by_cases hbot : t = ⊥
  · subst hbot; simp [diracPairSeq]
  · obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hbot (PrefixFinsetTree.ext h)
    have h0 : (Measure.dirac (⊥ : PrefixFinsetTree 2)) (Set.Ici t) = 0 := by
      rw [Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem]
      exact fun h ↦ hbot (le_bot_iff.mp h)
    rw [h0]; refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun i hi ↦ ?_
    rw [diracPairSeq, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem]; intro hti
    have hm_pair : m ∈ (pairNode i).val := hti.1 hm
    simp only [val_pairNode, Finset.mem_insert, Finset.mem_singleton] at hm_pair; omega
/-- On `[ℕ]^{≤ 2}`, the sequence `δ_{{i, i+1}}` has successor-determined limit `0`, strictly
distinct from its weak* limit `δ_⊥`. -/
theorem diracPairSeq_isSuccLimit : IsSuccLimit diracPairSeq 0 := by
  intro t; simp only [FunLike.coe_zero, Pi.zero_apply]
  rcases Nat.lt_trichotomy t.val.card 1 with h0 | h1 | h2
  · have htbot : t = ⊥ := PrefixFinsetTree.ext (Finset.card_eq_zero.mp (by omega))
    subst htbot; refine tendsto_atTop_of_eventually_const (i₀ := 0) fun i _ ↦ ?_
    rw [diracPairSeq, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem]; intro hpair
    obtain ⟨n, hn⟩ := mem_immSucc_bot_iff.mp hpair
    have hcard := congrArg (fun x : PrefixFinsetTree 2 ↦ x.val.card) hn
    have h2' : (pairNode i).val.card = 2 := by
      simp [val_pairNode, Finset.card_pair (Nat.ne_of_lt (Nat.lt_succ_self i))]
    have h1' : (singletonNode n).val.card = 1 := by simp [val_singletonNode]
    omega
  · obtain ⟨n, hn⟩ := Finset.card_eq_one.mp h1
    refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun i hi ↦ ?_
    rw [diracPairSeq, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_notMem]; intro himm
    have hn_mem : n ∈ (pairNode i).val := himm.le.1 (hn ▸ Finset.mem_singleton_self n)
    simp only [val_pairNode, Finset.mem_insert, Finset.mem_singleton] at hn_mem; omega
  · have hcard2 : t.val.card = 2 := by have := t.card_le; omega
    rw [immSucc_eq_empty_of_card_eq_two hcard2]; simp
/-- The Dirac mass `δ_⊥` on `PrefixFinsetTree 2` is nonzero. -/
theorem dirac_bot_ne_zero : Measure.dirac (⊥ : PrefixFinsetTree 2) ≠ 0 := fun h ↦ by
  have h1 := congrFun (congrArg DFunLike.coe h) {⊥}
  simp [Measure.dirac_apply' _ .of_discrete] at h1
end TreeMeasure
end MeasureTheory
