module

public import PaperLib.Order.Domain.Basis
public import PaperLib.Order.Frame.Point
public import PaperLib.Order.Domain.HofmannMislove
public import Mathlib.Order.Interval.Basic

import PaperLib.Order.Domain.Algebraic
import PaperLib.Order.Domain.ChainContinuous
import PaperLib.Order.Frame.Regular
import PaperLib.Order.Domain.RoundedIdealCompletion
import PaperLib.Order.Domain.ContinuousDomainTopology
import PaperLib.Topology.CompactOpen.CoreCompact
import PaperLib.Topology.DomainTopology.CSpace
import PaperLib.Topology.DomainTopology.Rudin
import PaperLib.Topology.Order.ScottExponential
import PaperLib.Topology.Order.ScottLawson
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Directed
import Mathlib.Order.PFilter
import Mathlib.Order.ScottContinuity
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.Sets.Opens

/-!
# Way-Below Interpolation, Scott Continuity, and Continuous Domains

This module develops continuous domain theory over directed-complete partial orders (dcpos)
using standard Lean axioms: strong way-below interpolation, Scott-open bases, characterizations
of Scott continuity, complete distributivity of Scott opens, completely prime filters and their
Hofmann--Mislove correspondence, and explicit continuous non-algebraic real-interval domains.

## Main definitions

* `PaperLib.Order.WayBelowInterpolation.wayBelowOpen`: basic Scott-open way-below upper set.
* `PaperLib.Order.WayBelowInterpolation.completelyDistribLatticeScottOpens`: explicit
  `CompletelyDistribLattice` structure on `Opens (Topology.WithScott D)`.
* `PaperLib.Order.WayBelowInterpolation.pointCompletelyPrimeFilter` and
  `PaperLib.Order.WayBelowInterpolation.pointScottOpenFilter`: principal point neighborhood filters.
* `PaperLib.Order.WayBelowInterpolation.completelyPrimeFilterOrderIso` and
  `PaperLib.Order.WayBelowInterpolation.localePointOrderIso`: canonical order isomorphisms
  identifying a continuous dcpo `D` with the completely prime filters and locale points of its
  Scott-open frame.

## Main results

* `PaperLib.Order.WayBelowInterpolation.wayBelow_continuousDcpo_interpolation`: binary,
  finite-set, ascending/descending countable-chain, and round-filter Urysohn interpolation.
* `PaperLib.Order.WayBelowInterpolation.isTopologicalBasis_wayBelowIoi_domainBasis`: open basis
  theorem for arbitrary domain bases in the Scott topology.
* `PaperLib.Order.WayBelowInterpolation.scottContinuous_iff_wayBelow_filteredLift`,
  `PaperLib.Order.WayBelowInterpolation.scottContinuous_iff_doubleBasis_filteredLift`, and
  `PaperLib.Order.WayBelowInterpolation.scottContinuous_iff_preimage_wayBelowIoi`:
  characterizations of `ScottContinuous` maps on continuous partial orders.
* `PaperLib.Order.WayBelowInterpolation.isCompletelyDistributive_scottOpens`,
  `PaperLib.Order.WayBelowInterpolation.wayBelow_scottOpens_iff_exists_isCompactSaturated`, and
  `PaperLib.Order.WayBelowInterpolation.isCompletelyPrimeFilter_scottOpenFilter_iff_kernel`:
  complete distributivity, way-below characterization, and Hofmann--Mislove kernel equivalence
  for `Opens (Topology.WithScott D)`.
* `PaperLib.Order.WayBelowInterpolation.isContinuousPreorder_nonemptyInterval_real_od`,
  `PaperLib.Order.WayBelowInterpolation.not_isAlgebraicPreorder_nonemptyInterval_real_od`,
  `PaperLib.Order.WayBelowInterpolation.isContinuousPreorder_nonemptyInterval_Icc_od`, and
  `PaperLib.Order.WayBelowInterpolation.isCompactElement_nonemptyInterval_Icc_od_iff`:
  unpointed and pointed continuous non-algebraic real-interval domains.

## References

* G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. Mislove, and D. S. Scott,
  *Continuous Lattices and Domains*, Cambridge University Press, 2003,
  DOI `10.1017/cbo9780511542725`.
* K. H. Hofmann and J. D. Lawson, *The Spectral Theory of Distributive Continuous Lattices*,
  Trans. Amer. Math. Soc. 246 (1978), 285--310, DOI `10.1090/s0002-9947-1978-0515540-7`.
* K. H. Hofmann and M. W. Mislove, *Local compactness and continuous lattices*,
  Lecture Notes in Mathematics 871, Springer, 1981, DOI `10.1007/bfb0089908`.
-/

public section

namespace PaperLib.Order.WayBelowInterpolation

open _root_.Order _root_.Topology
open _root_.TopologicalSpace
open scoped Topology

section Interpolation

/-- Binary interpolation for the way-below relation in any continuous preorder. -/
theorem wayBelow_binary_interpolation {D : Type*} [Preorder D] [Order.IsContinuousPreorder D]
    {x z : D} (hxz : Order.WayBelow x z) :
    ∃ y : D, Order.WayBelow x y ∧ Order.WayBelow y z := by
  let S : Set D := {w : D | ∃ y : D, Order.WayBelow w y ∧ Order.WayBelow y z}
  have hSne : S.Nonempty := by
    obtain ⟨y, hyz⟩ := Order.IsContinuousPreorder.nonempty_wayBelow z
    obtain ⟨w, hwy⟩ := Order.IsContinuousPreorder.nonempty_wayBelow y
    exact ⟨w, y, hwy, hyz⟩
  have hSdir : DirectedOn (· ≤ ·) S := by
    rintro w₁ ⟨y₁, hw₁y₁, hy₁z⟩ w₂ ⟨y₂, hw₂y₂, hy₂z⟩
    obtain ⟨y, hyz, hy₁y, hy₂y⟩ :=
      Order.IsContinuousPreorder.directedOn_wayBelow z y₁ hy₁z y₂ hy₂z
    have hw₁y : Order.WayBelow w₁ y := Order.wayBelow_le_trans hw₁y₁ hy₁y
    have hw₂y : Order.WayBelow w₂ y := Order.wayBelow_le_trans hw₂y₂ hy₂y
    obtain ⟨w, hwy, hw₁w, hw₂w⟩ :=
      Order.IsContinuousPreorder.directedOn_wayBelow y w₁ hw₁y w₂ hw₂y
    exact ⟨w, ⟨y, hwy, hyz⟩, hw₁w, hw₂w⟩
  have hSLUB : IsLUB S z := by
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro w ⟨y, hwy, hyz⟩
      exact hwy.le_of_preorder.trans hyz.le_of_preorder
    · refine (Order.IsContinuousPreorder.isLUB_wayBelow z).2 fun y hyz ↦ ?_
      refine (Order.IsContinuousPreorder.isLUB_wayBelow y).2 fun w hwy ↦ ?_
      exact hu ⟨y, hwy, hyz⟩
  obtain ⟨w, ⟨y, hwy, hyz⟩, hxw⟩ :=
    (Order.wayBelow_iff.mp hxz) z hSne hSdir hSLUB le_rfl
  exact ⟨y, Order.le_wayBelow_trans hxw hwy, hyz⟩

/-- Finite-set interpolation for `Order.WayBelow` in any continuous preorder. -/
theorem wayBelow_finset_interpolation {D : Type*} [Preorder D] [Order.IsContinuousPreorder D]
    (F : Finset D) {z : D} (hF : ∀ a ∈ F, Order.WayBelow a z) :
    ∃ y : D, (∀ a ∈ F, Order.WayBelow a y) ∧ Order.WayBelow y z := by
  classical
  induction F using Finset.induction with
  | empty =>
    obtain ⟨y, hyz⟩ := Order.IsContinuousPreorder.nonempty_wayBelow z
    exact ⟨y, fun _ h ↦ False.elim (Finset.notMem_empty _ h), hyz⟩
  | @insert a F' _ ih =>
    obtain ⟨y', hy'F, hy'z⟩ := ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    have haz : Order.WayBelow a z := hF a (Finset.mem_insert_self a F')
    obtain ⟨w, hwz, hy'w, haw⟩ :=
      Order.IsContinuousPreorder.directedOn_wayBelow z y' hy'z a haz
    obtain ⟨y, hwy, hyz⟩ := wayBelow_binary_interpolation hwz
    refine ⟨y, fun b hb ↦ ?_, hyz⟩
    rcases Finset.mem_insert.mp hb with rfl | hbF'
    · exact Order.le_wayBelow_trans haw hwy
    · exact Order.WayBelow.trans (hy'F b hbF') (Order.le_wayBelow_trans hy'w hwy)

/-- Iterative ascending countable-chain interpolation between `x ≪ z`. -/
theorem wayBelow_ascending_chain_interpolation {D : Type*} [Preorder D]
    [Order.IsContinuousPreorder D] {x z : D} (hxz : Order.WayBelow x z) :
    ∃ f : ℕ → D, Order.WayBelow x (f 0) ∧
      (∀ n : ℕ, Order.WayBelow (f n) (f (n + 1))) ∧ ∀ n : ℕ, Order.WayBelow (f n) z := by
  let step : {y : D // Order.WayBelow y z} → {y : D // Order.WayBelow y z} := fun y ↦
    ⟨(wayBelow_binary_interpolation y.2).choose,
      (wayBelow_binary_interpolation y.2).choose_spec.2⟩
  have hstep : ∀ y : {y : D // Order.WayBelow y z}, Order.WayBelow y.1 (step y).1 := fun y ↦
    (wayBelow_binary_interpolation y.2).choose_spec.1
  obtain ⟨y₀, hxy₀, hy₀z⟩ := wayBelow_binary_interpolation hxz
  let seq : ℕ → {y : D // Order.WayBelow y z} := Nat.rec ⟨y₀, hy₀z⟩ fun _ p ↦ step p
  exact ⟨fun n ↦ (seq n).1, hxy₀, fun n ↦ hstep (seq n), fun n ↦ (seq n).2⟩

/-- Iterative descending countable-chain interpolation between `x ≪ z`. -/
theorem wayBelow_descending_chain_interpolation {D : Type*} [Preorder D]
    [Order.IsContinuousPreorder D] {x z : D} (hxz : Order.WayBelow x z) :
    ∃ g : ℕ → D, Order.WayBelow (g 0) z ∧
      (∀ n : ℕ, Order.WayBelow (g (n + 1)) (g n)) ∧ ∀ n : ℕ, Order.WayBelow x (g n) := by
  let step : {y : D // Order.WayBelow x y} → {y : D // Order.WayBelow x y} := fun y ↦
    ⟨(wayBelow_binary_interpolation y.2).choose,
      (wayBelow_binary_interpolation y.2).choose_spec.1⟩
  have hstep : ∀ y : {y : D // Order.WayBelow x y}, Order.WayBelow (step y).1 y.1 := fun y ↦
    (wayBelow_binary_interpolation y.2).choose_spec.2
  obtain ⟨y₀, hxy₀, hy₀z⟩ := wayBelow_binary_interpolation hxz
  let seq : ℕ → {y : D // Order.WayBelow x y} := Nat.rec ⟨y₀, hxy₀⟩ fun _ p ↦ step p
  exact ⟨fun n ↦ (seq n).1, hy₀z, fun n ↦ hstep (seq n), fun n ↦ (seq n).2⟩

/-- The directed supremum of an ascending way-below chain bounded by `z` lies below `z` and
stays strictly above every chain element in the way-below order. -/
theorem directedSup_ascending_chain_props {D : Type*} [PartialOrder D] [Order.IsDirectedComplete D]
    {f : ℕ → D} {z : D} (hf_step : ∀ n : ℕ, Order.WayBelow (f n) (f (n + 1)))
    (hf_top : ∀ n : ℕ, Order.WayBelow (f n) z) :
    ∃ (hne : (Set.range f).Nonempty) (hdir : DirectedOn (· ≤ ·) (Set.range f)),
      Order.directedSup (Set.range f) hne hdir ≤ z ∧
        ∀ n : ℕ, Order.WayBelow (f n) (Order.directedSup (Set.range f) hne hdir) := by
  have hmono : Monotone f := by
    refine monotone_nat_of_le_succ fun n ↦ (hf_step n).le_of_preorder
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨f (max m n), ⟨max m n, rfl⟩, hmono (le_max_left m n), hmono (le_max_right m n)⟩
  have hLUB : IsLUB (Set.range f) (Order.directedSup (Set.range f) hne hdir) :=
    Order.isLUB_directedSup hne hdir
  refine ⟨hne, hdir, hLUB.2 ?_, fun n ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hf_top n).le_of_preorder
  · exact Order.wayBelow_le_trans (hf_step n) (hLUB.1 ⟨n + 1, rfl⟩)

/-- Urysohn-type round-filter separation: whenever `x ≪ z` in a continuous preorder, there exists
a round filter `F` containing `z` and contained in `Order.wayBelowIoi x`. -/
theorem wayBelow_roundFilter_separation {D : Type*} [Preorder D] [Order.IsContinuousPreorder D]
    {x z : D} (hxz : Order.WayBelow x z) :
    ∃ F : Set D, PaperLib.Order.HofmannMislove.IsRoundFilter F ∧
      z ∈ F ∧ F ⊆ Order.wayBelowIoi x := by
  obtain ⟨g, hg0, hg_step, hxg⟩ := wayBelow_descending_chain_interpolation hxz
  have hg_anti : Antitone g := by
    refine antitone_nat_of_succ_le fun n ↦ (hg_step n).le_of_preorder
  let F : Set D := ⋃ n : ℕ, Set.Ici (g n)
  have hzF : z ∈ F := Set.mem_iUnion.mpr ⟨0, hg0.le_of_preorder⟩
  have hFp : Order.IsPFilter F := by
    refine Order.IsPFilter.of_def ⟨z, hzF⟩ ?_ ?_
    · rintro a ha b hb
      rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hb with ⟨n, hn⟩
      refine ⟨g (max m n), Set.mem_iUnion.mpr ⟨max m n, le_rfl⟩, ?_, ?_⟩
      · exact (hg_anti (le_max_left m n)).trans hm
      · exact (hg_anti (le_max_right m n)).trans hn
    · exact fun {a b} hab ha ↦ by
        rcases Set.mem_iUnion.mp ha with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_Ici.mpr ((Set.mem_Ici.mp hn).trans hab)⟩
  have hFr : PaperLib.Order.HofmannMislove.IsRoundFilter F := by
    rw [PaperLib.Order.HofmannMislove.isRoundFilter_iff]
    refine ⟨hFp, fun y hy ↦ ?_⟩
    rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
    refine ⟨g (n + 1), Set.mem_iUnion.mpr ⟨n + 1, le_rfl⟩, ?_⟩
    exact Order.wayBelow_le_trans (hg_step n) hn
  refine ⟨F, hFr, hzF, fun y hy ↦ ?_⟩
  rcases Set.mem_iUnion.mp hy with ⟨n, hn⟩
  exact Order.wayBelow_le_trans (hxg n) hn

/-- Strong density interpolation suite for continuous partial orders (in particular, continuous
dcpos): binary interpolation, finite-set interpolation, ascending and descending countable-chain
interpolation, and Urysohn-type round-filter separation. -/
theorem wayBelow_continuousDcpo_interpolation
    {D : Type*} [PartialOrder D] [Order.IsContinuousPreorder D] :
    (∀ ⦃x z : D⦄, Order.WayBelow x z → ∃ y : D, Order.WayBelow x y ∧ Order.WayBelow y z) ∧
    (∀ (F : Finset D) (z : D), (∀ a ∈ F, Order.WayBelow a z) →
      ∃ y : D, (∀ a ∈ F, Order.WayBelow a y) ∧ Order.WayBelow y z) ∧
    (∀ ⦃x z : D⦄, Order.WayBelow x z →
      ∃ f : ℕ → D, Order.WayBelow x (f 0) ∧
        (∀ n : ℕ, Order.WayBelow (f n) (f (n + 1))) ∧ ∀ n : ℕ, Order.WayBelow (f n) z) ∧
    (∀ ⦃x z : D⦄, Order.WayBelow x z →
      ∃ g : ℕ → D, Order.WayBelow (g 0) z ∧
        (∀ n : ℕ, Order.WayBelow (g (n + 1)) (g n)) ∧ ∀ n : ℕ, Order.WayBelow x (g n)) ∧
    (∀ ⦃x z : D⦄, Order.WayBelow x z →
      ∃ F : Set D, PaperLib.Order.HofmannMislove.IsRoundFilter F ∧
        z ∈ F ∧ F ⊆ Order.wayBelowIoi x) :=
  ⟨fun _ _ h ↦ wayBelow_binary_interpolation h,
   fun F z hF ↦ wayBelow_finset_interpolation (z := z) F hF,
   fun _ _ h ↦ wayBelow_ascending_chain_interpolation h,
   fun _ _ h ↦ wayBelow_descending_chain_interpolation h,
   fun _ _ h ↦ wayBelow_roundFilter_separation h⟩

end Interpolation

section ScottBases

/-- In a continuous preorder, every way-below upper set `Order.wayBelowIoi x` is open in the
canonical Scott topology `Topology.scott D Set.univ`. -/
theorem isOpen_wayBelowIoi_scott {D : Type*} [Preorder D] [Order.IsContinuousPreorder D]
    (x : D) : IsOpen[Topology.scott D Set.univ] (Order.wayBelowIoi x) :=
  PaperLib.Topology.isOpen_wayBelowIoi_scott x

/-- The way-below upper sets `Order.wayBelowIoi x` (`x ≪ y`) form a neighborhood basis at `y`
in any continuous preorder equipped with the Scott topology. -/
theorem nhds_hasBasis_wayBelowIoi_scott {D : Type*} [Preorder D] [Order.IsContinuousPreorder D]
    [TopologicalSpace D] [Topology.IsScott D Set.univ] (y : D) :
    (𝓝 y).HasBasis (fun x : D ↦ Order.WayBelow x y) Order.wayBelowIoi :=
  Topology.IsScott.nhds_hasBasis_wayBelowIoi y

/-- The family `Set.range Order.wayBelowIoi` is a topological basis for `Topology.scott D Set.univ`
for any continuous preorder `D`. -/
theorem isTopologicalBasis_wayBelowIoi_scott {D : Type*} [Preorder D]
    [Order.IsContinuousPreorder D] :
    @TopologicalSpace.IsTopologicalBasis D (Topology.scott D Set.univ)
      (Set.range (Order.wayBelowIoi : D → Set D)) :=
  PaperLib.Topology.isTopologicalBasis_wayBelowIoi_scott

/-- A set `U` is Scott-open in a continuous preorder iff every `y ∈ U` admits some `x ≪ y` with
`Order.wayBelowIoi x ⊆ U`. -/
theorem isOpen_scott_iff_exists_wayBelowIoi {D : Type*} [Preorder D]
    [Order.IsContinuousPreorder D] {U : Set D} :
    IsOpen[Topology.scott D Set.univ] U ↔
      ∀ y ∈ U, ∃ x : D, Order.WayBelow x y ∧ Order.wayBelowIoi x ⊆ U := by
  let _ : TopologicalSpace D := Topology.scott D Set.univ
  have _ : Topology.IsScott D Set.univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_wayBelow]
  refine ⟨fun ⟨hUup, hUwb⟩ y hy ↦ ?_, fun hU ↦ ⟨fun a b hab ha ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨x, hxU, hxy⟩ := hUwb y hy
    exact ⟨x, hxy, (Order.wayBelowIoi_subset_Ici x).trans (fun _ hz ↦ hUup hz hxU)⟩
  · obtain ⟨x, hxa, hxU⟩ := hU a ha
    exact hxU (Order.wayBelow_le_trans hxa hab)
  · obtain ⟨x, hxy, hxU⟩ := hU y hy
    obtain ⟨w, hxw, hwy⟩ := wayBelow_binary_interpolation hxy
    exact ⟨w, hxU hxw, hwy⟩

/-- For any domain basis `B : Set D`, the sets `Order.wayBelowIoi b` (`b ∈ B`, `b ≪ y`) form a
neighborhood basis at `y` in the Scott topology. -/
theorem nhds_hasBasis_wayBelowIoi_domainBasis {D : Type*} [Preorder D] {B : Set D}
    (hB : Order.IsDomainBasis B) [TopologicalSpace D] [Topology.IsScott D Set.univ] (y : D) :
    (𝓝 y).HasBasis (fun b : D ↦ b ∈ B ∧ Order.WayBelow b y) Order.wayBelowIoi := by
  have : Order.IsContinuousPreorder D := hB.isContinuousPreorder
  refine ⟨fun U ↦ ?_⟩
  rw [mem_nhds_iff]
  constructor
  · rintro ⟨V, hVU, hVopen, hyV⟩
    have hVup : IsUpperSet V := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hVopen
    have hVdir : DirSupInacc V := dirSupInaccOn_univ.mp
      (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ).mp hVopen).2
    obtain ⟨hne, hdir, hLUB⟩ := hB y
    obtain ⟨b, ⟨hbB, hby⟩, hbV⟩ := hVdir hne hdir hLUB hyV
    refine ⟨b, ⟨hbB, hby⟩, ?_⟩
    exact (Order.wayBelowIoi_subset_Ici b).trans (fun _ hz ↦ (hVup hz hbV)) |>.trans hVU
  · rintro ⟨b, ⟨_, hby⟩, hbU⟩
    exact ⟨Order.wayBelowIoi b, hbU, Topology.IsScott.isOpen_wayBelowIoi b, hby⟩

/-- Domain-basis theorem: for any `B : Set D` satisfying `Order.IsDomainBasis B`, the family
`{U : Set D | ∃ b ∈ B, U = Order.wayBelowIoi b}` is an open basis of `Topology.scott D Set.univ`. -/
theorem isTopologicalBasis_wayBelowIoi_domainBasis {D : Type*} [Preorder D] {B : Set D}
    (hB : Order.IsDomainBasis B) :
    @TopologicalSpace.IsTopologicalBasis D (Topology.scott D Set.univ)
      {U : Set D | ∃ b ∈ B, U = Order.wayBelowIoi b} := by
  have h_eq : {U : Set D | ∃ b ∈ B, U = Order.wayBelowIoi b} =
      (fun b : D ↦ Order.wayBelowIoi b) '' B := by
    ext U
    simp [eq_comm]
  rw [h_eq]
  exact PaperLib.Topology.isTopologicalBasis_wayBelowIoi_of_isDomainBasis hB

/-- Domain-basis theorem in `Topology.WithScott D`. -/
theorem isTopologicalBasis_wayBelowIoi_domainBasis_withScott {D : Type*} [Preorder D]
    {B : Set D} (hB : Order.IsDomainBasis B) :
    TopologicalSpace.IsTopologicalBasis
      {U : Set (Topology.WithScott D) |
        ∃ b ∈ B, U = Order.wayBelowIoi (Topology.WithScott.toScott b)} := by
  have hC : Order.IsContinuousPreorder D := hB.isContinuousPreorder
  refine @TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (Topology.WithScott D) _ _ ?_ ?_
  · rintro U ⟨b, _, rfl⟩
    exact Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott b)
  · intro y U hyU hUopen
    let _ : TopologicalSpace D := Topology.scott D Set.univ
    have hUopen' : IsOpen (Topology.WithScott.ofScott ⁻¹' U) := hUopen
    have h_basis := isTopologicalBasis_wayBelowIoi_domainBasis hB
    obtain ⟨V, ⟨b, hbB, rfl⟩, hyV, hVU⟩ :=
      h_basis.exists_subset_of_mem_open hyU hUopen'
    refine ⟨Order.wayBelowIoi (Topology.WithScott.toScott b), ⟨b, hbB, rfl⟩, hyV, ?_⟩
    intro z hz
    exact hVU hz

end ScottBases

section ScottContinuity

/-- Characterization of Scott-continuous maps via way-below LUBs: a monotone map `f : D → E`
from a continuous partial order `D` to a partial order `E` is Scott-continuous iff `f y` is the
least upper bound of `{f x | x ≪ y}` for every `y : D`. -/
theorem scottContinuous_iff_wayBelow_isLUB {D E : Type*}
    [PartialOrder D] [Order.IsContinuousPreorder D] [PartialOrder E]
    {f : D → E} (hf : Monotone f) :
    ScottContinuous f ↔ ∀ y : D, IsLUB (f '' {x : D | Order.WayBelow x y}) (f y) := by
  constructor
  · intro hfsc y
    exact hfsc (Order.IsContinuousPreorder.nonempty_wayBelow y)
      (Order.IsContinuousPreorder.directedOn_wayBelow y)
      (Order.IsContinuousPreorder.isLUB_wayBelow y)
  · intro hLUB S hSne hSdir y hyLUB
    refine ⟨?_, fun e he ↦ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact hf (hyLUB.1 hs)
    · refine (hLUB y).2 ?_
      rintro _ ⟨x, hxy, rfl⟩
      obtain ⟨s, hsS, hxs⟩ := (Order.wayBelow_iff.mp hxy) y hSne hSdir hyLUB le_rfl
      exact (hf hxs).trans (he ⟨s, hsS, rfl⟩)

/-- Characterization of Scott-continuous maps via `Order.directedSup` over `{x | x ≪ y}`. -/
theorem scottContinuous_iff_wayBelow_eq_directedSup {D E : Type*}
    [PartialOrder D] [Order.IsContinuousPreorder D]
    [PartialOrder E] [Order.IsDirectedComplete E]
    {f : D → E} (hf : Monotone f) :
    ScottContinuous f ↔
      ∀ y : D, f y = Order.directedSup (f '' {x : D | Order.WayBelow x y})
        ((Order.IsContinuousPreorder.nonempty_wayBelow y).image f)
        (directedOn_image.mpr ((Order.IsContinuousPreorder.directedOn_wayBelow y).mono
          fun _ _ h ↦ hf h)) := by
  rw [scottContinuous_iff_wayBelow_isLUB hf]
  refine forall_congr' fun y ↦ ?_
  have hsup := Order.isLUB_directedSup
    ((Order.IsContinuousPreorder.nonempty_wayBelow y).image f)
    (directedOn_image.mpr ((Order.IsContinuousPreorder.directedOn_wayBelow y).mono
      fun _ _ h ↦ hf h))
  exact ⟨fun h ↦ h.unique hsup, fun heq ↦ heq ▸ hsup⟩

/-- Filtered-lift characterization of Scott-continuous maps between continuous partial orders:
`ScottContinuous f ↔ Monotone f ∧ ∀ y e, e ≪ f y → ∃ x, x ≪ y ∧ e ≤ f x`. -/
theorem scottContinuous_iff_wayBelow_filteredLift {D E : Type*}
    [PartialOrder D] [Order.IsContinuousPreorder D]
    [PartialOrder E] [Order.IsContinuousPreorder E]
    {f : D → E} :
    ScottContinuous f ↔
      Monotone f ∧
        ∀ (y : D) (e : E), Order.WayBelow e (f y) → ∃ x : D, Order.WayBelow x y ∧ e ≤ f x := by
  constructor
  · intro hfsc
    have hf : Monotone f := hfsc.monotone
    refine ⟨hf, fun y e hefy ↦ ?_⟩
    have hLUB : IsLUB (f '' {x : D | Order.WayBelow x y}) (f y) :=
      (scottContinuous_iff_wayBelow_isLUB hf).mp hfsc y
    have hne : (f '' {x : D | Order.WayBelow x y}).Nonempty :=
      (Order.IsContinuousPreorder.nonempty_wayBelow y).image f
    have hdir : DirectedOn (· ≤ ·) (f '' {x : D | Order.WayBelow x y}) :=
      directedOn_image.mpr ((Order.IsContinuousPreorder.directedOn_wayBelow y).mono
        fun _ _ h ↦ hf h)
    obtain ⟨_, ⟨x, hxy, rfl⟩, hex⟩ := (Order.wayBelow_iff.mp hefy) (f y) hne hdir hLUB le_rfl
    exact ⟨x, hxy, hex⟩
  · rintro ⟨hf, hlift⟩
    rw [scottContinuous_iff_wayBelow_isLUB hf]
    intro y
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rintro _ ⟨x, hxy, rfl⟩
      exact hf hxy.le_of_preorder
    · refine (Order.IsContinuousPreorder.isLUB_wayBelow (f y)).2 fun e hefy ↦ ?_
      obtain ⟨x, hxy, hex⟩ := hlift y e hefy
      exact hex.trans (hu ⟨x, hxy, rfl⟩)

/-- Strict filtered-lift characterization of Scott-continuous maps between continuous partial
orders: `ScottContinuous f ↔ Monotone f ∧ ∀ y e, e ≪ f y → ∃ x, x ≪ y ∧ e ≪ f x`. -/
theorem scottContinuous_iff_wayBelow_strictFilteredLift {D E : Type*}
    [PartialOrder D] [Order.IsContinuousPreorder D]
    [PartialOrder E] [Order.IsContinuousPreorder E]
    {f : D → E} :
    ScottContinuous f ↔
      Monotone f ∧
        ∀ (y : D) (e : E), Order.WayBelow e (f y) →
          ∃ x : D, Order.WayBelow x y ∧ Order.WayBelow e (f x) := by
  rw [scottContinuous_iff_wayBelow_filteredLift]
  refine and_congr_right fun _ ↦ ⟨fun h y e hefy ↦ ?_, fun h y e hefy ↦ ?_⟩
  · obtain ⟨e', hee', he'fy⟩ := wayBelow_binary_interpolation hefy
    obtain ⟨x, hxy, he'fx⟩ := h y e' he'fy
    exact ⟨x, hxy, Order.wayBelow_le_trans hee' he'fx⟩
  · obtain ⟨x, hxy, hefx⟩ := h y e hefy
    exact ⟨x, hxy, hefx.le_of_preorder⟩

/-- Basis filtered-lift characterization of Scott continuity on an arbitrary `Order.IsDomainBasis B`
of the domain `D`. -/
theorem scottContinuous_iff_basis_filteredLift {D E : Type*}
    [PartialOrder D] {B : Set D} (hB : Order.IsDomainBasis B)
    [PartialOrder E] [Order.IsContinuousPreorder E]
    {f : D → E} :
    ScottContinuous f ↔
      Monotone f ∧
        ∀ (y : D) (e : E), Order.WayBelow e (f y) →
          ∃ b ∈ B, Order.WayBelow b y ∧ e ≤ f b := by
  have : Order.IsContinuousPreorder D := hB.isContinuousPreorder
  rw [scottContinuous_iff_wayBelow_filteredLift]
  refine and_congr_right fun hf ↦ ⟨fun h y e hefy ↦ ?_, fun h y e hefy ↦ ?_⟩
  · have hfsc : ScottContinuous f :=
      scottContinuous_iff_wayBelow_filteredLift.mpr ⟨hf, h⟩
    obtain ⟨hne, hdir, hLUB⟩ := hB y
    have hLUBf : IsLUB (f '' (B ∩ {b : D | Order.WayBelow b y})) (f y) :=
      hfsc hne hdir hLUB
    have hdirf : DirectedOn (· ≤ ·) (f '' (B ∩ {b : D | Order.WayBelow b y})) :=
      directedOn_image.mpr (hdir.mono fun _ _ hle ↦ hf hle)
    obtain ⟨_, ⟨b, ⟨hbB, hby⟩, rfl⟩, hefb⟩ :=
      (Order.wayBelow_iff.mp hefy) (f y) (hne.image f) hdirf hLUBf le_rfl
    exact ⟨b, hbB, hby, hefb⟩
  · obtain ⟨b, _, hby, hefb⟩ := h y e hefy
    exact ⟨b, hby, hefb⟩

/-- Double-basis filtered-lift characterization of Scott continuity between partial orders equipped
with `Order.IsDomainBasis` bases `B ⊆ D` and `C ⊆ E`. -/
theorem scottContinuous_iff_doubleBasis_filteredLift {D E : Type*}
    [PartialOrder D] {B : Set D} (hB : Order.IsDomainBasis B)
    [PartialOrder E] {C : Set E} (hC : Order.IsDomainBasis C)
    {f : D → E} :
    ScottContinuous f ↔
      Monotone f ∧
        ∀ (y : D) (c : E), c ∈ C → Order.WayBelow c (f y) →
          ∃ b ∈ B, Order.WayBelow b y ∧ c ≤ f b := by
  have : Order.IsContinuousPreorder D := hB.isContinuousPreorder
  have : Order.IsContinuousPreorder E := hC.isContinuousPreorder
  rw [scottContinuous_iff_basis_filteredLift hB]
  refine and_congr_right fun _ ↦ ⟨fun h y c _ hcy ↦ h y c hcy, fun h y e hefy ↦ ?_⟩
  obtain ⟨hne, hdir, hLUB⟩ := hC (f y)
  obtain ⟨c, ⟨hcC, hcfy⟩, hec⟩ :=
    (Order.wayBelow_iff.mp hefy) (f y) hne hdir hLUB le_rfl
  obtain ⟨b, hbB, hby, hcfb⟩ := h y c hcC hcfy
  exact ⟨b, hbB, hby, hec.trans hcfb⟩

/-- A map from a partial order to a continuous partial order is Scott-continuous iff the preimage
of every way-below upper set `Order.wayBelowIoi e` is open in `Topology.scott D Set.univ`. -/
theorem scottContinuous_iff_preimage_wayBelowIoi {D E : Type*}
    [PartialOrder D] [PartialOrder E] [Order.IsContinuousPreorder E]
    {f : D → E} :
    ScottContinuous f ↔
      ∀ e : E, IsOpen[Topology.scott D Set.univ] (f ⁻¹' Order.wayBelowIoi e) := by
  let _ : TopologicalSpace D := Topology.scott D Set.univ
  let _ : TopologicalSpace E := Topology.scott E Set.univ
  have _ : Topology.IsScott D Set.univ := ⟨rfl⟩
  have _ : Topology.IsScott E Set.univ := ⟨rfl⟩
  rw [← PaperLib.Order.ContinuousDomain.scottTopology_continuous_iff_scottContinuous
    (D := D) (E := E)]
  constructor
  · intro hfcont e
    exact (Topology.IsScott.isOpen_wayBelowIoi e).preimage hfcont
  · intro hpre
    rw [(Topology.IsScott.isTopologicalBasis_wayBelowIoi (P := E)).continuous_iff]
    rintro _ ⟨e, rfl⟩
    exact hpre e

end ScottContinuity

universe u

section ScottOpensCompleteDistributivity

/-- The open way-below upper set `Order.wayBelowIoi (Topology.WithScott.toScott x)` in the
frame `TopologicalSpace.Opens (Topology.WithScott D)`. -/
@[expose] def wayBelowOpen {D : Type*} [Preorder D] [Order.IsContinuousPreorder D] (x : D) :
    Opens (Topology.WithScott D) :=
  ⟨Order.wayBelowIoi (Topology.WithScott.toScott x),
    Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott x)⟩

/-- Definitional unfolding for `wayBelowOpen`. -/
theorem wayBelowOpen_def {D : Type*} [Preorder D] [Order.IsContinuousPreorder D] (x : D) :
    wayBelowOpen x =
      ⟨Order.wayBelowIoi (Topology.WithScott.toScott x),
        Topology.IsScott.isOpen_wayBelowIoi (Topology.WithScott.toScott x)⟩ := rfl

/-- Membership characterization for `wayBelowOpen`. -/
@[simp, grind =] theorem mem_wayBelowOpen_iff {D : Type*} [Preorder D]
    [Order.IsContinuousPreorder D] {x : D} {y : Topology.WithScott D} :
    y ∈ wayBelowOpen x ↔ Order.WayBelow x (Topology.WithScott.ofScott y) := Iff.rfl

/-- Every principal upper set `Set.Ici (Topology.WithScott.toScott x)` is compact and saturated
in `Topology.WithScott D`. -/
theorem isCompactSaturated_Ici_withScott {D : Type*} [Preorder D] (x : D) :
    TopologicalSpace.IsCompactSaturated (Set.Ici (Topology.WithScott.toScott x)) := by
  refine ⟨PaperLib.Order.ContinuousDomain.isCompact_Ici_scott (Topology.WithScott.toScott x), ?_⟩
  intro y z hzy hy
  rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton] at hzy
  exact Set.mem_Ici.mpr ((Set.mem_Ici.mp hy).trans hzy)

/-- In `Opens (Topology.WithScott D)` for a continuous preorder `D`, if `x` lies in `U`, then
`wayBelowOpen x` is totally below `U`. -/
theorem totallyBelow_wayBelowOpen_of_mem {D : Type*} [Preorder D] [Order.IsContinuousPreorder D]
    {x : D} {U : Opens (Topology.WithScott D)} (hxU : Topology.WithScott.toScott x ∈ U) :
    Order.TotallyBelow (wayBelowOpen x) U := by
  intro 𝒮 hU𝒮
  have hxS : Topology.WithScott.toScott x ∈ (sSup 𝒮 : Opens (Topology.WithScott D)) := hU𝒮 hxU
  rw [Opens.mem_sSup] at hxS
  obtain ⟨W, hW𝒮, hxW⟩ := hxS
  refine ⟨W, hW𝒮, fun z hzV ↦ ?_⟩
  have hup : IsUpperSet (W : Set (Topology.WithScott D)) :=
    Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) W.isOpen
  exact hup (Order.WayBelow.le_of_preorder hzV) hxW

/-- Characterization of `Order.TotallyBelow` in `Opens (Topology.WithScott D)` for any
continuous preorder `D`. -/
theorem totallyBelow_scottOpens_iff {D : Type*} [Preorder D] [Order.IsContinuousPreorder D]
    {V U : Opens (Topology.WithScott D)} :
    Order.TotallyBelow V U ↔
      ∃ x : D, Topology.WithScott.toScott x ∈ U ∧ V ≤ wayBelowOpen x := by
  constructor
  · intro hVU
    let 𝒮 : Set (Opens (Topology.WithScott D)) :=
      {W : Opens (Topology.WithScott D) |
        ∃ x : D, Topology.WithScott.toScott x ∈ U ∧ W = wayBelowOpen x}
    have hU𝒮 : U ≤ sSup 𝒮 := by
      intro y hyU
      obtain ⟨x, hxU, hxy⟩ :=
        ((Topology.IsScott.isOpen_iff_wayBelow (P := Topology.WithScott D)).mp U.isOpen).2 y hyU
      rw [Opens.mem_sSup]
      refine ⟨wayBelowOpen (Topology.WithScott.ofScott x),
        ⟨Topology.WithScott.ofScott x, hxU, rfl⟩, hxy⟩
    obtain ⟨W, ⟨x, hxU, rfl⟩, hVW⟩ := hVU hU𝒮
    exact ⟨x, hxU, hVW⟩
  · rintro ⟨x, hxU, hVx⟩
    exact (totallyBelow_wayBelowOpen_of_mem hxU).mono hVx le_rfl

/-- **Complete Distributivity of Scott Opens**: for every continuous preorder (in particular every
continuous dcpo) `D`, `Opens (Topology.WithScott D)` satisfies `Order.IsCompletelyDistributive`. -/
theorem isCompletelyDistributive_scottOpens (D : Type*) [Preorder D]
    [Order.IsContinuousPreorder D] :
    Order.IsCompletelyDistributive (Opens (Topology.WithScott D)) where
  eq_sSup_totallyBelow U := by
    refine le_antisymm (sSup_le fun _ hV ↦ hV.le) fun y hyU ↦ ?_
    obtain ⟨x, hxU, hxy⟩ :=
      ((Topology.IsScott.isOpen_iff_wayBelow (P := Topology.WithScott D)).mp U.isOpen).2 y hyU
    have hVU : Order.TotallyBelow (wayBelowOpen (Topology.WithScott.ofScott x)) U :=
      totallyBelow_wayBelowOpen_of_mem hxU
    exact (le_sSup (s := {W : Opens (Topology.WithScott D) | Order.TotallyBelow W U}) hVU) hxy

/-- Every continuous preorder (in particular every continuous dcpo) has a continuous frame of
Scott-open subsets. -/
theorem isContinuousPreorder_scottOpens (D : Type*) [Preorder D]
    [Order.IsContinuousPreorder D] :
    Order.IsContinuousPreorder (Opens (Topology.WithScott D)) :=
  let _ : Order.IsCompletelyDistributive (Opens (Topology.WithScott D)) :=
    isCompletelyDistributive_scottOpens D
  Order.IsCompletelyDistributive.toIsContinuousPreorder (Opens (Topology.WithScott D))

/-- Explicit `CompletelyDistribLattice` structure on `Opens (Topology.WithScott D)` for every
continuous preorder (in particular every continuous dcpo) `D`, extending its canonical
`CompleteLattice` structure. -/
@[expose, instance_reducible]
noncomputable def completelyDistribLatticeScottOpens (D : Type u) [Preorder D]
    [Order.IsContinuousPreorder D] :
    CompletelyDistribLattice (Opens (Topology.WithScott D)) :=
  let _ : TopologicalSpace.IsCSpace (Topology.WithScott D) :=
    PaperLib.Order.HofmannMislove.isCSpace_withScott_of_isContinuousPreorder D
  TopologicalSpace.IsCSpace.completelyDistribLatticeOpens

/-- The `CompleteLattice` underlying `completelyDistribLatticeScottOpens D` equals the canonical
`CompleteLattice` on `Opens (Topology.WithScott D)`. -/
theorem completelyDistribLatticeScottOpens_toCompleteLattice (D : Type u) [Preorder D]
    [Order.IsContinuousPreorder D] :
    (completelyDistribLatticeScottOpens D).toCompleteLattice =
      (inferInstance : CompleteLattice (Opens (Topology.WithScott D))) := rfl

/-- Arbitrary `iInf`-over-`iSup` complete distributivity identity in
`Opens (Topology.WithScott D)` for any continuous preorder `D`. -/
theorem scottOpens_iInf_iSup_eq {D : Type u} [Preorder D] [Order.IsContinuousPreorder D]
    {ι : Type u} {κ : ι → Type u} (f : ∀ i, κ i → Opens (Topology.WithScott D)) :
    (⨅ i, ⨆ j, f i j) = ⨆ g : ∀ i, κ i, ⨅ i, f i (g i) :=
  let _ : TopologicalSpace.IsCSpace (Topology.WithScott D) :=
    PaperLib.Order.HofmannMislove.isCSpace_withScott_of_isContinuousPreorder D
  TopologicalSpace.IsCSpace.opens_iInf_iSup_eq f

/-- Frame infinite distributivity law in `Opens (Topology.WithScott D)`. -/
theorem scottOpens_inf_sSup_eq {D : Type*} [Preorder D] (U : Opens (Topology.WithScott D))
    (𝒮 : Set (Opens (Topology.WithScott D))) :
    U ⊓ sSup 𝒮 = ⨆ V ∈ 𝒮, U ⊓ V := inf_sSup_eq

/-- Spatiality of the frame of Scott-open sets `Opens (Topology.WithScott D)`. -/
theorem isSpatial_scottOpens (D : Type*) [Preorder D] :
    Order.IsSpatial (Opens (Topology.WithScott D)) := inferInstance

/-- Characterization of `Order.WayBelow` in `Opens (Topology.WithScott D)` via finite joins of
basis opens `wayBelowOpen x` with `x ∈ U`. -/
theorem wayBelow_scottOpens_iff_exists_finset_wayBelowOpen {D : Type*} [Preorder D]
    [Order.IsContinuousPreorder D] {V U : Opens (Topology.WithScott D)} :
    Order.WayBelow V U ↔
      ∃ F : Finset D, (∀ x ∈ F, Topology.WithScott.toScott x ∈ U) ∧
        V ≤ ⨆ x ∈ F, wayBelowOpen x := by
  classical
  constructor
  · intro hVU
    let 𝒟 : Set (Opens (Topology.WithScott D)) :=
      {W : Opens (Topology.WithScott D) |
        ∃ F : Finset D, (∀ x ∈ F, Topology.WithScott.toScott x ∈ U) ∧
          W = ⨆ x ∈ F, wayBelowOpen x}
    have h𝒟ne : 𝒟.Nonempty := ⟨⊥, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩
    have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      refine ⟨⨆ x ∈ F₁ ∪ F₂, wayBelowOpen x, ⟨F₁ ∪ F₂, fun x hx ↦
        (Finset.mem_union.mp hx).elim (hF₁ x) (hF₂ x), rfl⟩,
        iSup₂_le fun x hx ↦ le_iSup₂ (f := fun x _ ↦ wayBelowOpen x) x
          (Finset.mem_union_left F₂ hx),
        iSup₂_le fun x hx ↦ le_iSup₂ (f := fun x _ ↦ wayBelowOpen x) x
          (Finset.mem_union_right F₁ hx)⟩
    have h𝒟lub : IsLUB 𝒟 U := by
      refine ⟨?_, fun B hB y hyU ↦ ?_⟩
      · rintro _ ⟨F, hF, rfl⟩
        exact iSup₂_le fun x hx ↦ (totallyBelow_wayBelowOpen_of_mem (hF x hx)).le
      · obtain ⟨x, hxU, hxy⟩ :=
          ((Topology.IsScott.isOpen_iff_wayBelow (P := Topology.WithScott D)).mp U.isOpen).2 y hyU
        have hFB : (⨆ z ∈ ({Topology.WithScott.ofScott x} : Finset D), wayBelowOpen z) ≤ B :=
          hB ⟨{Topology.WithScott.ofScott x}, fun z hz ↦ (Finset.mem_singleton.mp hz) ▸ hxU, rfl⟩
        exact hFB ((le_iSup₂ (f := fun z _ ↦ wayBelowOpen z) (Topology.WithScott.ofScott x)
          (Finset.mem_singleton_self _)) hxy)
    obtain ⟨_, ⟨F, hF, rfl⟩, hVF⟩ := (Order.wayBelow_iff.mp hVU) U h𝒟ne h𝒟dir h𝒟lub le_rfl
    exact ⟨F, hF, hVF⟩
  · rintro ⟨F, hF, hVF⟩
    have hFwb : ∀ (G : Finset D), (∀ x ∈ G, Topology.WithScott.toScott x ∈ U) →
        Order.WayBelow (⨆ x ∈ G, wayBelowOpen x) U := fun G ↦ by
      induction G using Finset.induction with
      | empty => intro _; simp [Order.bot_wayBelow U]
      | @insert a G' _ ih =>
        intro hG
        rw [Finset.iSup_insert]
        exact (totallyBelow_wayBelowOpen_of_mem
          (hG a (Finset.mem_insert_self a G'))).wayBelow.sup_left
          (ih fun x hx ↦ hG x (Finset.mem_insert_of_mem hx))
    exact (hFwb F hF).mono hVF le_rfl

/-- Characterization of `Order.WayBelow` in `Opens (Topology.WithScott D)` via compact saturated
interpolants: `V ≪ U` iff `V ⊆ K ⊆ U` for some compact saturated `K`. -/
theorem wayBelow_scottOpens_iff_exists_isCompactSaturated {D : Type*} [Preorder D]
    [Order.IsContinuousPreorder D] {V U : Opens (Topology.WithScott D)} :
    Order.WayBelow V U ↔
      ∃ K : Set (Topology.WithScott D),
        TopologicalSpace.IsCompactSaturated K ∧
          (V : Set (Topology.WithScott D)) ⊆ K ∧ K ⊆ (U : Set (Topology.WithScott D)) := by
  classical
  constructor
  · intro hVU
    obtain ⟨F, hF, hVF⟩ := wayBelow_scottOpens_iff_exists_finset_wayBelowOpen.mp hVU
    let K : Set (Topology.WithScott D) := ⋃ x ∈ F, Set.Ici (Topology.WithScott.toScott x)
    have hKsat : TopologicalSpace.IsCompactSaturated K :=
      Finset.induction_on (motive := fun G ↦ TopologicalSpace.IsCompactSaturated
          (⋃ x ∈ G, Set.Ici (Topology.WithScott.toScott x))) F
        (by simpa using TopologicalSpace.isCompactSaturated_empty (X := Topology.WithScott D))
        fun a _ _ ih ↦ by
          simpa [Finset.set_biUnion_insert] using (isCompactSaturated_Ici_withScott a).union ih
    refine ⟨K, hKsat, fun y hyV ↦ ?_, fun y hyK ↦ ?_⟩
    · have hyU : y ∈ ((⨆ x ∈ F, wayBelowOpen x : Opens (Topology.WithScott D)) :
          Set (Topology.WithScott D)) := hVF hyV
      simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, mem_wayBelowOpen_iff] at hyU
      obtain ⟨x, hxF, hxy⟩ := hyU
      exact Set.mem_iUnion₂.mpr ⟨x, hxF, Set.mem_Ici.mpr hxy.le_of_preorder⟩
    · obtain ⟨x, hxF, hxy⟩ := Set.mem_iUnion₂.mp hyK
      exact Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) U.isOpen
        (Set.mem_Ici.mp hxy) (hF x hxF)
  · rintro ⟨K, hKsat, hVK, hKU⟩
    rw [PaperLib.TopologicalSpace.Opens.wayBelow_iff_finite_subcover]
    intro ι W hcov
    obtain ⟨F, hFK⟩ := hKsat.isCompact.elim_finite_subcover
      (fun i ↦ (W i : Set (Topology.WithScott D))) (fun i ↦ (W i).isOpen) (hKU.trans hcov)
    exact ⟨F, hVK.trans hFK⟩

end ScottOpensCompleteDistributivity

section CompletelyPrimeAndHofmannMislove

/-- The completely prime filter of Scott-open neighborhoods of a point `x : D` in
`Opens (Topology.WithScott D)`. -/
@[expose] def pointCompletelyPrimeFilter {D : Type*} [Preorder D] (x : D) :
    Order.CompletelyPrimeFilter (Opens (Topology.WithScott D)) :=
  (Locale.localePointOfSpacePoint (Topology.WithScott D)
    (Topology.WithScott.toScott x)).toCompletelyPrimeFilter

/-- Definitional unfolding for `pointCompletelyPrimeFilter`. -/
theorem pointCompletelyPrimeFilter_def {D : Type*} [Preorder D] (x : D) :
    pointCompletelyPrimeFilter x =
      (Locale.localePointOfSpacePoint (Topology.WithScott D)
        (Topology.WithScott.toScott x)).toCompletelyPrimeFilter := rfl

/-- Membership characterization for `pointCompletelyPrimeFilter`. -/
@[simp, grind =] theorem mem_pointCompletelyPrimeFilter_iff {D : Type*} [Preorder D] {x : D}
    {U : Opens (Topology.WithScott D)} :
    U ∈ pointCompletelyPrimeFilter x ↔ Topology.WithScott.toScott x ∈ U := Iff.rfl

/-- The principal Hofmann--Mislove Scott-open filter on `Opens (Topology.WithScott D)`
corresponding to the compact saturated set `Set.Ici (Topology.WithScott.toScott x)`. -/
@[expose] def pointScottOpenFilter {D : Type*} [Preorder D] (x : D) :
    PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens (Topology.WithScott D)) :=
  PaperLib.Order.HofmannMislove.scottOpenFilterOfCompactSaturated
    ⟨Set.Ici (Topology.WithScott.toScott x), isCompactSaturated_Ici_withScott x⟩

/-- Definitional unfolding for `pointScottOpenFilter`. -/
theorem pointScottOpenFilter_def {D : Type*} [Preorder D] (x : D) :
    pointScottOpenFilter x =
      PaperLib.Order.HofmannMislove.scottOpenFilterOfCompactSaturated
        ⟨Set.Ici (Topology.WithScott.toScott x), isCompactSaturated_Ici_withScott x⟩ := rfl

/-- Membership characterization for `pointScottOpenFilter`. -/
@[simp, grind =] theorem mem_pointScottOpenFilter_iff {D : Type*} [Preorder D] {x : D}
    {U : Opens (Topology.WithScott D)} :
    U ∈ pointScottOpenFilter x ↔ Topology.WithScott.toScott x ∈ U := by
  change Set.Ici (Topology.WithScott.toScott x) ⊆ (U : Set (Topology.WithScott D)) ↔ _
  exact ⟨fun h ↦ h (Set.mem_Ici.mpr le_rfl), fun hx _ hy ↦
    Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) U.isOpen (Set.mem_Ici.mp hy) hx⟩

/-- Every principal point Scott-open filter `pointScottOpenFilter x` is proper. -/
theorem isProper_pointScottOpenFilter {D : Type*} [Preorder D] (x : D) :
    (pointScottOpenFilter x).IsProper :=
  PaperLib.Order.HofmannMislove.ScottOpenFilter.isProper_iff_bot_notMem.mpr fun h ↦ by
    simp only [mem_pointScottOpenFilter_iff] at h; exact h

/-- The underlying set of `pointScottOpenFilter x` coincides with `pointCompletelyPrimeFilter x`.
-/
theorem coe_pointScottOpenFilter_eq_pointCompletelyPrimeFilter {D : Type*} [Preorder D] (x : D) :
    (pointScottOpenFilter x : Set (Opens (Topology.WithScott D))) =
      (pointCompletelyPrimeFilter x : Set (Opens (Topology.WithScott D))) := by ext U; simp

/-- Every principal point filter `pointScottOpenFilter x` is completely prime. -/
theorem isCompletelyPrimeFilter_pointScottOpenFilter {D : Type*} [Preorder D] (x : D) :
    Order.IsCompletelyPrimeFilter
      (pointScottOpenFilter x : Set (Opens (Topology.WithScott D))) := by
  rw [coe_pointScottOpenFilter_eq_pointCompletelyPrimeFilter]
  exact (pointCompletelyPrimeFilter x).isCompletelyPrimeFilter

/-- The Hofmann--Mislove compact saturated kernel of `pointScottOpenFilter x` is
`Set.Ici (Topology.WithScott.toScott x)`. -/
theorem compactSaturatedKernel_pointScottOpenFilter {D : Type*} [Preorder D] (x : D) :
    PaperLib.Order.HofmannMislove.compactSaturatedKernel (pointScottOpenFilter x) =
      Set.Ici (Topology.WithScott.toScott x) := by
  ext y
  rw [PaperLib.Order.HofmannMislove.mem_compactSaturatedKernel_iff]
  refine ⟨fun hy ↦ ?_, fun hy U hU ↦ Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ)
    U.isOpen (Set.mem_Ici.mp hy) (mem_pointScottOpenFilter_iff.mp hU)⟩
  by_contra hnot
  let U : Opens (Topology.WithScott D) := ⟨(Set.Iic y)ᶜ, isClosed_Iic.isOpen_compl⟩
  exact hy U (mem_pointScottOpenFilter_iff.mpr fun hle ↦ hnot (Set.mem_Ici.mpr hle))
    (Set.mem_Iic.mpr le_rfl)

/-- On a poset `D`, `pointCompletelyPrimeFilter` reflects and preserves the partial order. -/
theorem pointCompletelyPrimeFilter_le_iff {D : Type*} [PartialOrder D] {x y : D} :
    pointCompletelyPrimeFilter x ≤ pointCompletelyPrimeFilter y ↔ x ≤ y := by
  refine ⟨fun hle ↦ ?_, fun hxy U hxU ↦ Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ)
    U.isOpen hxy (mem_pointCompletelyPrimeFilter_iff.mp hxU)⟩
  by_contra hnot
  let U : Opens (Topology.WithScott D) :=
    ⟨(Set.Iic (Topology.WithScott.toScott y))ᶜ, isClosed_Iic.isOpen_compl⟩
  have hxU : U ∈ pointCompletelyPrimeFilter x := fun hle' ↦ hnot hle'
  exact (hle hxU) (Set.mem_Iic.mpr le_rfl)

/-- On a poset `D`, `pointCompletelyPrimeFilter` is injective. -/
theorem pointCompletelyPrimeFilter_injective {D : Type*} [PartialOrder D] :
    Function.Injective (pointCompletelyPrimeFilter (D := D)) := fun _ _ h ↦
  le_antisymm (pointCompletelyPrimeFilter_le_iff.mp h.le)
    (pointCompletelyPrimeFilter_le_iff.mp h.symm.le)

/-- In any continuous dcpo `D`, every completely prime filter on `Opens (Topology.WithScott D)`
arises from a unique point `x : D`. -/
theorem existsUnique_pointCompletelyPrimeFilter {D : Type*} [PartialOrder D]
    [Order.IsDirectedComplete D] [Order.IsContinuousPreorder D]
    (F : Order.CompletelyPrimeFilter (Opens (Topology.WithScott D))) :
    ∃! x : D, F = pointCompletelyPrimeFilter x := by
  let ξ := (Locale.PT.orderIsoCompletelyPrimeFilter (Opens (Topology.WithScott D))).symm F
  let x : D := Topology.WithScott.ofScott ((Locale.homeomorphPTOpens (Topology.WithScott D)).symm ξ)
  have hF : F = pointCompletelyPrimeFilter x := by
    ext U
    rw [mem_pointCompletelyPrimeFilter_iff]
    change U ∈ F ↔ (Locale.homeomorphPTOpens (Topology.WithScott D)).symm ξ ∈ U
    rw [Locale.mem_open_homeomorphPTOpens_symm_iff]
    exact (Locale.PT.ofCompletelyPrimeFilter_apply F U).symm
  exact ⟨x, hF, fun y hy ↦ pointCompletelyPrimeFilter_injective (hy.symm.trans hF)⟩

/-- Canonical order isomorphism `D ≃o Order.CompletelyPrimeFilter (Opens (Topology.WithScott D))`
for any continuous dcpo `D`. -/
@[expose] noncomputable def completelyPrimeFilterOrderIso (D : Type*) [PartialOrder D]
    [Order.IsDirectedComplete D] [Order.IsContinuousPreorder D] :
    D ≃o Order.CompletelyPrimeFilter (Opens (Topology.WithScott D)) where
  toFun := pointCompletelyPrimeFilter
  invFun F := Topology.WithScott.ofScott
    ((Locale.homeomorphPTOpens (Topology.WithScott D)).symm
      ((Locale.PT.orderIsoCompletelyPrimeFilter (Opens (Topology.WithScott D))).symm F))
  left_inv x := by
    apply pointCompletelyPrimeFilter_injective
    ext U; dsimp only
    rw [mem_pointCompletelyPrimeFilter_iff, Topology.WithScott.toScott_ofScott,
      Locale.mem_open_homeomorphPTOpens_symm_iff,
      Locale.PT.orderIsoCompletelyPrimeFilter_symm_apply,
      Locale.PT.ofCompletelyPrimeFilter_apply, mem_pointCompletelyPrimeFilter_iff]
  right_inv F := by
    ext U; dsimp only
    rw [mem_pointCompletelyPrimeFilter_iff, Topology.WithScott.toScott_ofScott,
      Locale.mem_open_homeomorphPTOpens_symm_iff,
      Locale.PT.orderIsoCompletelyPrimeFilter_symm_apply, Locale.PT.ofCompletelyPrimeFilter_apply]
  map_rel_iff' := pointCompletelyPrimeFilter_le_iff

/-- Evaluation formula for `completelyPrimeFilterOrderIso`. -/
@[simp, grind =] theorem completelyPrimeFilterOrderIso_apply {D : Type*} [PartialOrder D]
    [Order.IsDirectedComplete D] [Order.IsContinuousPreorder D] (x : D) :
    completelyPrimeFilterOrderIso D x = pointCompletelyPrimeFilter x := rfl

/-- Canonical order isomorphism `D ≃o Locale.PT (Opens (Topology.WithScott D))` for any continuous
dcpo `D`. -/
@[expose] noncomputable def localePointOrderIso (D : Type*) [PartialOrder D]
    [Order.IsDirectedComplete D] [Order.IsContinuousPreorder D] :
    D ≃o Locale.PT (Opens (Topology.WithScott D)) :=
  (completelyPrimeFilterOrderIso D).trans
    (Locale.PT.orderIsoCompletelyPrimeFilter (Opens (Topology.WithScott D))).symm

/-- Evaluation formula for `localePointOrderIso`. -/
@[simp, grind =] theorem localePointOrderIso_apply {D : Type*} [PartialOrder D]
    [Order.IsDirectedComplete D] [Order.IsContinuousPreorder D] (x : D) :
    localePointOrderIso D x =
      Locale.localePointOfSpacePoint (Topology.WithScott D) (Topology.WithScott.toScott x) :=
  FrameHom.ext fun _ ↦ rfl

/-- On any continuous dcpo `D`, a Hofmann--Mislove `ScottOpenFilter` on
`Opens (Topology.WithScott D)` is completely prime iff it is the principal point filter
`pointScottOpenFilter x` for a unique `x : D`. -/
theorem isCompletelyPrimeFilter_scottOpenFilter_iff {D : Type*} [PartialOrder D]
    [Order.IsDirectedComplete D] [Order.IsContinuousPreorder D]
    (ℱ : PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens (Topology.WithScott D))) :
    Order.IsCompletelyPrimeFilter (ℱ : Set (Opens (Topology.WithScott D))) ↔
      ∃! x : D, ℱ = pointScottOpenFilter x := by
  constructor
  · intro hcp
    obtain ⟨x, hx, hxuniq⟩ := existsUnique_pointCompletelyPrimeFilter
      (Order.CompletelyPrimeFilter.ofSet (ℱ : Set (Opens (Topology.WithScott D))) hcp)
    refine ⟨x, PaperLib.Order.HofmannMislove.ScottOpenFilter.ext_coe ?_, fun y hy ↦ hxuniq y ?_⟩
    · rw [coe_pointScottOpenFilter_eq_pointCompletelyPrimeFilter, ← hx]; rfl
    · ext U; change U ∈ ℱ ↔ U ∈ pointCompletelyPrimeFilter y; rw [hy]; simp
  · rintro ⟨x, hx, _⟩; rw [hx]; exact isCompletelyPrimeFilter_pointScottOpenFilter x

/-- Kernel form: on a continuous dcpo `D`, a `ScottOpenFilter` `ℱ` on
`Opens (Topology.WithScott D)` is completely prime iff its Hofmann--Mislove compact saturated kernel
is the principal upper set `Set.Ici (Topology.WithScott.toScott x)` of some `x : D`. -/
theorem isCompletelyPrimeFilter_scottOpenFilter_iff_kernel {D : Type*} [PartialOrder D]
    [Order.IsDirectedComplete D] [Order.IsContinuousPreorder D]
    (ℱ : PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens (Topology.WithScott D))) :
    Order.IsCompletelyPrimeFilter (ℱ : Set (Opens (Topology.WithScott D))) ↔
      ∃ x : D,
        PaperLib.Order.HofmannMislove.compactSaturatedKernel ℱ =
          Set.Ici (Topology.WithScott.toScott x) := by
  rw [isCompletelyPrimeFilter_scottOpenFilter_iff]
  constructor
  · rintro ⟨x, hx, _⟩; exact ⟨x, hx ▸ compactSaturatedKernel_pointScottOpenFilter x⟩
  · rintro ⟨x, hker⟩
    refine ⟨x, PaperLib.Order.HofmannMislove.ScottOpenFilter.ext_coe ?_, fun y hy ↦ ?_⟩
    · ext U; change U ∈ ℱ ↔ U ∈ pointScottOpenFilter x
      rw [PaperLib.Order.HofmannMislove.mem_filter_iff_compactSaturatedKernel_subset, hker,
        mem_pointScottOpenFilter_iff]
      exact ⟨fun h ↦ h (Set.mem_Ici.mpr le_rfl), fun hxU z hz ↦
        Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) U.isOpen (Set.mem_Ici.mp hz) hxU⟩
    · have hker_eq : Set.Ici (Topology.WithScott.toScott y) =
          Set.Ici (Topology.WithScott.toScott x) := by
        rw [← compactSaturatedKernel_pointScottOpenFilter y, ← hy, hker]
      exact le_antisymm (Set.mem_Ici.mp (hker_eq.symm ▸ Set.mem_Ici.mpr le_rfl))
        (Set.mem_Ici.mp (hker_eq ▸ Set.mem_Ici.mpr le_rfl))

/-- The two-point compact saturated subset `↑(true, false) ∪ ↑(false, true)` of
`Topology.WithScott (Bool × Bool)`. -/
def boolProdTwoPointCompactSaturated :
    {K : Set (Topology.WithScott (Bool × Bool)) // TopologicalSpace.IsCompactSaturated K} :=
  ⟨Set.Ici (Topology.WithScott.toScott ((true, false) : Bool × Bool)) ∪
      Set.Ici (Topology.WithScott.toScott ((false, true) : Bool × Bool)),
    (isCompactSaturated_Ici_withScott ((true, false) : Bool × Bool)).union
      (isCompactSaturated_Ici_withScott ((false, true) : Bool × Bool))⟩

/-- The proper non-completely-prime `ScottOpenFilter` on `Opens (Topology.WithScott (Bool × Bool))`
corresponding via Hofmann--Mislove to `boolProdTwoPointCompactSaturated`. -/
def boolProdTwoPointScottOpenFilter :
    PaperLib.Order.HofmannMislove.ScottOpenFilter (Opens (Topology.WithScott (Bool × Bool))) :=
  PaperLib.Order.HofmannMislove.scottOpenFilterOfCompactSaturated
    boolProdTwoPointCompactSaturated

/-- `boolProdTwoPointScottOpenFilter` is proper. -/
theorem isProper_boolProdTwoPointScottOpenFilter :
    boolProdTwoPointScottOpenFilter.IsProper := by
  rw [PaperLib.Order.HofmannMislove.ScottOpenFilter.isProper_iff_bot_notMem,
    boolProdTwoPointScottOpenFilter,
    PaperLib.Order.HofmannMislove.mem_scottOpenFilterOfCompactSaturated_iff]
  exact fun hbot ↦ hbot (Or.inl (Set.mem_Ici.mpr le_rfl))

/-- `boolProdTwoPointScottOpenFilter` is NOT a completely prime filter, separating general proper
Hofmann--Mislove `ScottOpenFilter`s from point completely prime filters. -/
theorem not_isCompletelyPrimeFilter_boolProdTwoPointScottOpenFilter :
    ¬ Order.IsCompletelyPrimeFilter
      (boolProdTwoPointScottOpenFilter : Set (Opens (Topology.WithScott (Bool × Bool)))) := by
  intro hcp
  let U₁ : Opens (Topology.WithScott (Bool × Bool)) :=
    ⟨(Set.Iic (Topology.WithScott.toScott ((false, true) : Bool × Bool)))ᶜ,
      isClosed_Iic.isOpen_compl⟩
  let U₂ : Opens (Topology.WithScott (Bool × Bool)) :=
    ⟨(Set.Iic (Topology.WithScott.toScott ((true, false) : Bool × Bool)))ᶜ,
      isClosed_Iic.isOpen_compl⟩
  have hsup_mem : sSup ({U₁, U₂} : Set (Opens (Topology.WithScott (Bool × Bool)))) ∈
      boolProdTwoPointScottOpenFilter := by
    rw [boolProdTwoPointScottOpenFilter,
      PaperLib.Order.HofmannMislove.mem_scottOpenFilterOfCompactSaturated_iff]
    intro p hp; rw [SetLike.mem_coe, Opens.mem_sSup]
    rcases hp with hp₁ | hp₂
    · exact ⟨U₁, Set.mem_insert U₁ {U₂}, fun hle ↦
        absurd ((Set.mem_Ici.mp hp₁).trans hle).1 (by decide)⟩
    · exact ⟨U₂, Set.mem_insert_of_mem U₁ (Set.mem_singleton U₂), fun hle ↦
        absurd ((Set.mem_Ici.mp hp₂).trans hle).2 (by decide)⟩
  obtain ⟨W, hWset, hWmem⟩ := hcp.exists_mem_of_sSup_mem hsup_mem
  change W ∈ boolProdTwoPointScottOpenFilter at hWmem
  rw [boolProdTwoPointScottOpenFilter,
    PaperLib.Order.HofmannMislove.mem_scottOpenFilterOfCompactSaturated_iff] at hWmem
  rcases Set.mem_insert_iff.mp hWset with rfl | hW₂
  · exact hWmem (Or.inr (Set.mem_Ici.mpr le_rfl)) (Set.mem_Iic.mpr le_rfl)
  · rw [Set.mem_singleton_iff.mp hW₂] at hWmem
    exact hWmem (Or.inl (Set.mem_Ici.mpr le_rfl)) (Set.mem_Iic.mpr le_rfl)

/-- **Completely Prime Filters and Hofmann--Mislove Witness**:
1. For every continuous dcpo `D`, points of `D` are order-isomorphic to
   `Order.CompletelyPrimeFilter (Opens (Topology.WithScott D))`, and a Hofmann--Mislove
   `ScottOpenFilter` on `Opens (Topology.WithScott D)` is completely prime iff it equals
   `pointScottOpenFilter x` (with kernel `Set.Ici (Topology.WithScott.toScott x)`) for a unique
   `x : D`.
2. On `Bool × Bool`, `pointScottOpenFilter (true, false)` is proper and completely prime, whereas
   `boolProdTwoPointScottOpenFilter` is proper yet not completely prime (its Hofmann--Mislove
   compact saturated kernel is `Set.Ici (true, false) ∪ Set.Ici (false, true)`). -/
private theorem scottOpenFilter_completelyPrime_hofmannMislove_witness :
    (∀ (D : Type u) [PartialOrder D] [Order.IsDirectedComplete D]
      [Order.IsContinuousPreorder D],
      Nonempty (D ≃o Order.CompletelyPrimeFilter (Opens (Topology.WithScott D))) ∧
      (∀ ℱ : PaperLib.Order.HofmannMislove.ScottOpenFilter
          (Opens (Topology.WithScott D)),
        Order.IsCompletelyPrimeFilter (ℱ : Set (Opens (Topology.WithScott D))) ↔
          ∃! x : D, ℱ = pointScottOpenFilter x ∧
            PaperLib.Order.HofmannMislove.compactSaturatedKernel ℱ =
              Set.Ici (Topology.WithScott.toScott x))) ∧
    ((pointScottOpenFilter ((true, false) : Bool × Bool)).IsProper ∧
      Order.IsCompletelyPrimeFilter
        (pointScottOpenFilter ((true, false) : Bool × Bool) :
          Set (Opens (Topology.WithScott (Bool × Bool)))) ∧
      PaperLib.Order.HofmannMislove.compactSaturatedKernel
        (pointScottOpenFilter ((true, false) : Bool × Bool)) =
        Set.Ici (Topology.WithScott.toScott ((true, false) : Bool × Bool))) ∧
    (boolProdTwoPointScottOpenFilter.IsProper ∧
      ¬ Order.IsCompletelyPrimeFilter
        (boolProdTwoPointScottOpenFilter :
          Set (Opens (Topology.WithScott (Bool × Bool)))) ∧
      PaperLib.Order.HofmannMislove.compactSaturatedKernel
        boolProdTwoPointScottOpenFilter =
        Set.Ici (Topology.WithScott.toScott ((true, false) : Bool × Bool)) ∪
          Set.Ici (Topology.WithScott.toScott ((false, true) : Bool × Bool))) := by
  refine ⟨fun D _ _ _ ↦ ⟨⟨completelyPrimeFilterOrderIso D⟩, fun ℱ ↦ ?_⟩, ?_, ?_⟩
  · rw [isCompletelyPrimeFilter_scottOpenFilter_iff]
    exact ⟨fun ⟨x, hx, hu⟩ ↦ ⟨x, ⟨hx, hx ▸ compactSaturatedKernel_pointScottOpenFilter x⟩,
        fun y hy ↦ hu y hy.1⟩,
      fun ⟨x, ⟨hx, _⟩, hu⟩ ↦
        ⟨x, hx, fun y hy ↦ hu y ⟨hy, hy ▸ compactSaturatedKernel_pointScottOpenFilter y⟩⟩⟩
  · exact ⟨isProper_pointScottOpenFilter ((true, false) : Bool × Bool),
      isCompletelyPrimeFilter_pointScottOpenFilter ((true, false) : Bool × Bool),
      compactSaturatedKernel_pointScottOpenFilter ((true, false) : Bool × Bool)⟩
  · have _ : Order.IsContinuousPreorder (Bool × Bool) :=
      (Order.isAlgebraicPreorder_of_wellFoundedGT (P := Bool × Bool)).isContinuousPreorder
    exact ⟨isProper_boolProdTwoPointScottOpenFilter,
      not_isCompletelyPrimeFilter_boolProdTwoPointScottOpenFilter,
      (PaperLib.Order.HofmannMislove.hofmannMislove_scottOpenFilter_soberCompactBij
        (Topology.WithScott (Bool × Bool))).2.2.2 boolProdTwoPointCompactSaturated⟩

end CompletelyPrimeAndHofmannMislove

section RealIntervalDomain

private lemma le_of_sub_one_div_le {x y : ℝ} (h : ∀ n : ℕ, x - 1 / (n + 1 : ℝ) ≤ y) : x ≤ y := by
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hlt))
  linarith [h n]

private lemma le_of_le_add_one_div {x y : ℝ} (h : ∀ n : ℕ, y ≤ x + 1 / (n + 1 : ℝ)) : y ≤ x := by
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (lt_of_not_ge hlt))
  linarith [h n]

private lemma intervalDual_le_iff {α : Type*} [LE α] {I J : (NonemptyInterval α)ᵒᵈ} :
    I ≤ J ↔ I.ofDual.fst ≤ J.ofDual.fst ∧ J.ofDual.snd ≤ I.ofDual.snd := Iff.rfl

private def mkRealOD (x y : ℝ) (h : x ≤ y) : (NonemptyInterval ℝ)ᵒᵈ :=
  OrderDual.toDual ⟨⟨x, y⟩, h⟩

@[simp] private lemma mkRealOD_fst (x y : ℝ) (h : x ≤ y) : (mkRealOD x y h).ofDual.fst = x := rfl

@[simp] private lemma mkRealOD_snd (x y : ℝ) (h : x ≤ y) : (mkRealOD x y h).ofDual.snd = y := rfl

private noncomputable def shrinkReal (J : (NonemptyInterval ℝ)ᵒᵈ) (n : ℕ) :
    (NonemptyInterval ℝ)ᵒᵈ :=
  mkRealOD (J.ofDual.fst - 1 / (n + 1 : ℝ)) (J.ofDual.snd + 1 / (n + 1 : ℝ)) <| by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    linarith [J.ofDual.fst_le_snd]

@[simp] private lemma shrinkReal_fst (J : (NonemptyInterval ℝ)ᵒᵈ) (n : ℕ) :
    (shrinkReal J n).ofDual.fst = J.ofDual.fst - 1 / (n + 1 : ℝ) := rfl

@[simp] private lemma shrinkReal_snd (J : (NonemptyInterval ℝ)ᵒᵈ) (n : ℕ) :
    (shrinkReal J n).ofDual.snd = J.ofDual.snd + 1 / (n + 1 : ℝ) := rfl

private lemma shrinkReal_mono (J : (NonemptyInterval ℝ)ᵒᵈ) : Monotone (shrinkReal J) := by
  intro m n hmn
  have hdiv : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  rw [intervalDual_le_iff, shrinkReal_fst, shrinkReal_fst, shrinkReal_snd, shrinkReal_snd]
  exact ⟨by linarith, by linarith⟩

private lemma shrinkReal_isLUB (J : (NonemptyInterval ℝ)ᵒᵈ)
    : IsLUB (Set.range (shrinkReal J)) J := by
  refine ⟨?_, fun V hV ↦ intervalDual_le_iff.mpr
    ⟨le_of_sub_one_div_le fun n ↦ (intervalDual_le_iff.mp (hV ⟨n, rfl⟩)).1,
     le_of_le_add_one_div fun n ↦ (intervalDual_le_iff.mp (hV ⟨n, rfl⟩)).2⟩⟩
  rintro _ ⟨n, rfl⟩
  have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  rw [intervalDual_le_iff, shrinkReal_fst, shrinkReal_snd]
  exact ⟨by linarith, by linarith⟩

private lemma exists_isLUB_nonemptyInterval_real_od {D : Set (NonemptyInterval ℝ)ᵒᵈ}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ U : (NonemptyInterval ℝ)ᵒᵈ,
      U.ofDual.fst = sSup ((fun I : (NonemptyInterval ℝ)ᵒᵈ ↦ I.ofDual.fst) '' D) ∧
      U.ofDual.snd = sInf ((fun I : (NonemptyInterval ℝ)ᵒᵈ ↦ I.ofDual.snd) '' D) ∧
      IsLUB D U := by
  obtain ⟨I₀, hI₀⟩ := hne
  let L := (fun I : (NonemptyInterval ℝ)ᵒᵈ ↦ I.ofDual.fst) '' D
  let R := (fun I : (NonemptyInterval ℝ)ᵒᵈ ↦ I.ofDual.snd) '' D
  have hcross : ∀ I ∈ D, ∀ J ∈ D, I.ofDual.fst ≤ J.ofDual.snd := fun I hI J hJ ↦ by
    obtain ⟨K, _, hIK, hJK⟩ := hdir I hI J hJ; exact hIK.1.trans (K.ofDual.fst_le_snd.trans hJK.2)
  have hLbdd : BddAbove L := ⟨I₀.ofDual.snd, by rintro _ ⟨I, hI, rfl⟩; exact hcross I hI I₀ hI₀⟩
  have hRbdd : BddBelow R := ⟨I₀.ofDual.fst, by rintro _ ⟨J, hJ, rfl⟩; exact hcross I₀ hI₀ J hJ⟩
  have hLR : sSup L ≤ sInf R := le_csInf ⟨_, I₀, hI₀, rfl⟩
    (by rintro _ ⟨J, hJ, rfl⟩; exact csSup_le ⟨_, I₀, hI₀, rfl⟩ (by
      rintro _ ⟨I, hI, rfl⟩; exact hcross I hI J hJ))
  refine ⟨mkRealOD _ _ hLR, rfl, rfl, ⟨fun I hI ↦ ⟨le_csSup hLbdd ⟨I, hI, rfl⟩,
    csInf_le hRbdd ⟨I, hI, rfl⟩⟩, fun V hV ↦ ⟨csSup_le ⟨_, I₀, hI₀, rfl⟩
      (by rintro _ ⟨I, hI, rfl⟩; exact (hV hI).1),
    le_csInf ⟨_, I₀, hI₀, rfl⟩ (by rintro _ ⟨I, hI, rfl⟩; exact (hV hI).2)⟩⟩⟩

/-- The reverse-inclusion real-interval poset `(NonemptyInterval ℝ)ᵒᵈ` is directed-complete. -/
theorem isDirectedComplete_nonemptyInterval_real_od :
    Order.IsDirectedComplete (NonemptyInterval ℝ)ᵒᵈ where
  exists_isLUB _ hne hdir :=
    let ⟨U, _, _, hU⟩ := exists_isLUB_nonemptyInterval_real_od hne hdir; ⟨U, hU⟩

/-- `(NonemptyInterval ℝ)ᵒᵈ` is unpointed: it has no bottom element. -/
theorem not_exists_isBot_nonemptyInterval_real_od :
    ¬ ∃ B : (NonemptyInterval ℝ)ᵒᵈ, IsBot B := by
  rintro ⟨B, hB⟩
  have hle := hB (mkRealOD (B.ofDual.fst - 1) B.ofDual.snd (by linarith [B.ofDual.fst_le_snd]))
  rw [intervalDual_le_iff, mkRealOD_fst] at hle; linarith [hle.1]

/-- Characterization of `Order.WayBelow` on `(NonemptyInterval ℝ)ᵒᵈ` as strict interior
inclusion: `I ≪ J ↔ I.ofDual.fst < J.ofDual.fst ∧ J.ofDual.snd < I.ofDual.snd`. -/
theorem wayBelow_nonemptyInterval_real_od_iff {I J : (NonemptyInterval ℝ)ᵒᵈ} :
    Order.WayBelow I J ↔ I.ofDual.fst < J.ofDual.fst ∧ J.ofDual.snd < I.ofDual.snd := by
  constructor
  · intro hIJ
    obtain ⟨_, ⟨n, rfl⟩, hIn⟩ := (Order.wayBelow_iff.mp hIJ) (D := Set.range (shrinkReal J)) J
      ⟨shrinkReal J 0, 0, rfl⟩ (shrinkReal_mono J).isChain_range.directedOn (shrinkReal_isLUB J)
      le_rfl
    rw [intervalDual_le_iff, shrinkReal_fst, shrinkReal_snd] at hIn
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact ⟨by linarith [hIn.1], by linarith [hIn.2]⟩
  · rintro ⟨hfst, hsnd⟩ D u hne hdir hDlub hJu
    obtain ⟨U, hUf, hUs, hUlub⟩ := exists_isLUB_nonemptyInterval_real_od hne hdir
    obtain rfl := hDlub.unique hUlub; obtain ⟨I₀, hI₀⟩ := hne
    have hcross : ∀ A ∈ D, ∀ B ∈ D, A.ofDual.fst ≤ B.ofDual.snd := fun A hA B hB ↦ by
      obtain ⟨K, _, hAK, hBK⟩ := hdir A hA B hB; exact hAK.1.trans (K.ofDual.fst_le_snd.trans hBK.2)
    have hLbdd : BddAbove ((fun X : (NonemptyInterval ℝ)ᵒᵈ ↦ X.ofDual.fst) '' D) :=
      ⟨I₀.ofDual.snd, by rintro _ ⟨A, hA, rfl⟩; exact hcross A hA I₀ hI₀⟩
    have hRbdd : BddBelow ((fun X : (NonemptyInterval ℝ)ᵒᵈ ↦ X.ofDual.snd) '' D) :=
      ⟨I₀.ofDual.fst, by rintro _ ⟨B, hB, rfl⟩; exact hcross I₀ hI₀ B hB⟩
    obtain ⟨_, ⟨K₁, hK₁, rfl⟩, hIK₁⟩ :=
      (lt_csSup_iff hLbdd ⟨_, I₀, hI₀, rfl⟩).mp (hUf ▸ lt_of_lt_of_le hfst hJu.1)
    obtain ⟨_, ⟨K₂, hK₂, rfl⟩, hK₂I⟩ :=
      (csInf_lt_iff hRbdd ⟨_, I₀, hI₀, rfl⟩).mp (hUs ▸ lt_of_le_of_lt hJu.2 hsnd)
    obtain ⟨K, hK, hK₁K, hK₂K⟩ := hdir K₁ hK₁ K₂ hK₂
    exact ⟨K, hK, hIK₁.le.trans hK₁K.1, hK₂K.2.trans hK₂I.le⟩

/-- The real-interval domain `(NonemptyInterval ℝ)ᵒᵈ` is a continuous preorder. -/
theorem isContinuousPreorder_nonemptyInterval_real_od :
    Order.IsContinuousPreorder (NonemptyInterval ℝ)ᵒᵈ where
  nonempty_wayBelow J :=
    ⟨mkRealOD (J.ofDual.fst - 1) (J.ofDual.snd + 1) (by linarith [J.ofDual.fst_le_snd]),
      wayBelow_nonemptyInterval_real_od_iff.mpr (by simp)⟩
  directedOn_wayBelow J I₁ hI₁ I₂ hI₂ := by
    obtain ⟨h₁f, h₁s⟩ := wayBelow_nonemptyInterval_real_od_iff.mp hI₁
    obtain ⟨h₂f, h₂s⟩ := wayBelow_nonemptyInterval_real_od_iff.mp hI₂
    have hmax := max_lt h₁f h₂f; have hmin := lt_min h₁s h₂s
    refine ⟨mkRealOD (max I₁.ofDual.fst I₂.ofDual.fst) (min I₁.ofDual.snd I₂.ofDual.snd)
        (hmax.le.trans (J.ofDual.fst_le_snd.trans hmin.le)),
      wayBelow_nonemptyInterval_real_od_iff.mpr ⟨hmax, hmin⟩,
      ⟨le_max_left _ _, min_le_left _ _⟩, ⟨le_max_right _ _, min_le_right _ _⟩⟩
  isLUB_wayBelow J := by
    refine ⟨fun _ h ↦ h.le_of_preorder, fun V hV ↦ ?_⟩
    have hdn : ∀ n : ℕ, shrinkReal J n ≤ V := fun n ↦ hV (wayBelow_nonemptyInterval_real_od_iff.mpr
      (by have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
          rw [shrinkReal_fst, shrinkReal_snd]; exact ⟨by linarith, by linarith⟩))
    exact ⟨le_of_sub_one_div_le fun n ↦ (hdn n).1, le_of_le_add_one_div fun n ↦ (hdn n).2⟩

/-- `(NonemptyInterval ℝ)ᵒᵈ` has no compact elements. -/
theorem not_isCompactElement_nonemptyInterval_real_od (I : (NonemptyInterval ℝ)ᵒᵈ) :
    ¬ IsCompactElement I := fun hI ↦
  lt_irrefl _ (wayBelow_nonemptyInterval_real_od_iff.mp
    (Order.wayBelow_self_iff_isCompactElement.mpr hI)).1

/-- `(NonemptyInterval ℝ)ᵒᵈ` is NOT an algebraic preorder. -/
theorem not_isAlgebraicPreorder_nonemptyInterval_real_od :
    ¬ Order.IsAlgebraicPreorder (NonemptyInterval ℝ)ᵒᵈ := fun h ↦
  let ⟨K, hK, _⟩ := h.nonempty_compact_wayBelow (OrderDual.toDual (NonemptyInterval.pure (0 : ℝ)))
  not_isCompactElement_nonemptyInterval_real_od K hK

private def mkIccOD {a b : ℝ} (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (h : x ≤ y) : (NonemptyInterval (Set.Icc a b))ᵒᵈ :=
  OrderDual.toDual ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩

@[simp] private lemma mkIccOD_fst {a b : ℝ} (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (h : x ≤ y) : (mkIccOD x y hx hy h).ofDual.fst.1 = x := rfl

@[simp] private lemma mkIccOD_snd {a b : ℝ} (x y : ℝ) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (h : x ≤ y) : (mkIccOD x y hx hy h).ofDual.snd.1 = y := rfl

private noncomputable def shrinkIcc {a b : ℝ} (J : (NonemptyInterval (Set.Icc a b))ᵒᵈ) (n : ℕ) :
    (NonemptyInterval (Set.Icc a b))ᵒᵈ :=
  have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have hab : a ≤ b := J.ofDual.fst.2.1.trans J.ofDual.fst.2.2
  have hfs : J.ofDual.fst.1 ≤ J.ofDual.snd.1 := Subtype.coe_le_coe.mpr J.ofDual.fst_le_snd
  mkIccOD (max a (J.ofDual.fst.1 - 1 / (n + 1 : ℝ))) (min b (J.ofDual.snd.1 + 1 / (n + 1 : ℝ)))
    ⟨le_max_left _ _, max_le hab (le_trans (by linarith) J.ofDual.fst.2.2)⟩
    ⟨le_min hab (le_trans J.ofDual.snd.2.1 (by linarith)), min_le_left _ _⟩
    (max_le (le_min hab (by linarith [J.ofDual.fst.2.1]))
      (le_min (by linarith [J.ofDual.fst.2.2]) (by linarith)))

@[simp] private lemma shrinkIcc_fst {a b : ℝ} (J : (NonemptyInterval (Set.Icc a b))ᵒᵈ) (n : ℕ) :
    (shrinkIcc J n).ofDual.fst.1 = max a (J.ofDual.fst.1 - 1 / (n + 1 : ℝ)) := rfl

@[simp] private lemma shrinkIcc_snd {a b : ℝ} (J : (NonemptyInterval (Set.Icc a b))ᵒᵈ) (n : ℕ) :
    (shrinkIcc J n).ofDual.snd.1 = min b (J.ofDual.snd.1 + 1 / (n + 1 : ℝ)) := rfl

private lemma shrinkIcc_mono {a b : ℝ} (J : (NonemptyInterval (Set.Icc a b))ᵒᵈ) :
    Monotone (shrinkIcc J) := fun m n hmn ↦ by
  have hdiv : 1 / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact ⟨max_le_max_left _ (by linarith), min_le_min_left _ (by linarith)⟩

private lemma shrinkIcc_isLUB {a b : ℝ} (J : (NonemptyInterval (Set.Icc a b))ᵒᵈ) :
    IsLUB (Set.range (shrinkIcc J)) J := by
  refine ⟨?_, fun V hV ↦ ⟨le_of_sub_one_div_le fun n ↦ le_trans (le_max_right _ _)
      (intervalDual_le_iff.mp (hV ⟨n, rfl⟩)).1,
    le_of_le_add_one_div fun n ↦ le_trans (intervalDual_le_iff.mp (hV ⟨n, rfl⟩)).2
      (min_le_right _ _)⟩⟩
  rintro _ ⟨n, rfl⟩; have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  exact ⟨max_le J.ofDual.fst.2.1 (by linarith), le_min J.ofDual.snd.2.2 (by linarith)⟩

private lemma exists_isLUB_nonemptyInterval_Icc_od {a b : ℝ}
    {D : Set (NonemptyInterval (Set.Icc a b))ᵒᵈ}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ U : (NonemptyInterval (Set.Icc a b))ᵒᵈ,
      U.ofDual.fst.1 = sSup ((fun I : (NonemptyInterval (Set.Icc a b))ᵒᵈ ↦ I.ofDual.fst.1) '' D) ∧
      U.ofDual.snd.1 = sInf ((fun I : (NonemptyInterval (Set.Icc a b))ᵒᵈ ↦ I.ofDual.snd.1) '' D) ∧
      IsLUB D U := by
  obtain ⟨I₀, hI₀⟩ := hne
  let L := (fun I : (NonemptyInterval (Set.Icc a b))ᵒᵈ ↦ I.ofDual.fst.1) '' D
  let R := (fun I : (NonemptyInterval (Set.Icc a b))ᵒᵈ ↦ I.ofDual.snd.1) '' D
  have hLne : L.Nonempty := ⟨_, I₀, hI₀, rfl⟩
  have hRne : R.Nonempty := ⟨_, I₀, hI₀, rfl⟩
  have hcross : ∀ I ∈ D, ∀ J ∈ D, I.ofDual.fst.1 ≤ J.ofDual.snd.1 := fun I hI J hJ ↦ by
    obtain ⟨K, _, hIK, hJK⟩ := hdir I hI J hJ
    exact le_trans hIK.1 (le_trans K.ofDual.fst_le_snd hJK.2)
  have hLbdd : BddAbove L := ⟨b, by rintro _ ⟨I, _, rfl⟩; exact I.ofDual.fst.2.2⟩
  have hRbdd : BddBelow R := ⟨a, by rintro _ ⟨I, _, rfl⟩; exact I.ofDual.snd.2.1⟩
  have hLa : a ≤ sSup L := I₀.ofDual.fst.2.1.trans (le_csSup hLbdd ⟨I₀, hI₀, rfl⟩)
  have hLb : sSup L ≤ b := csSup_le hLne (by rintro _ ⟨I, _, rfl⟩; exact I.ofDual.fst.2.2)
  have hRa : a ≤ sInf R := le_csInf hRne (by rintro _ ⟨I, _, rfl⟩; exact I.ofDual.snd.2.1)
  have hRb : sInf R ≤ b := (csInf_le hRbdd ⟨I₀, hI₀, rfl⟩).trans I₀.ofDual.snd.2.2
  have hLR : sSup L ≤ sInf R := le_csInf hRne (by rintro _ ⟨J, hJ, rfl⟩; exact csSup_le hLne (by
      rintro _ ⟨I, hI, rfl⟩; exact hcross I hI J hJ))
  refine ⟨mkIccOD _ _ ⟨hLa, hLb⟩ ⟨hRa, hRb⟩ hLR, rfl, rfl,
    ⟨fun I hI ↦ ⟨le_csSup hLbdd ⟨I, hI, rfl⟩, csInf_le hRbdd ⟨I, hI, rfl⟩⟩,
     fun V hV ↦ ⟨csSup_le hLne (by rintro _ ⟨I, hI, rfl⟩; exact (hV hI).1),
       le_csInf hRne (by rintro _ ⟨I, hI, rfl⟩; exact (hV hI).2)⟩⟩⟩

/-- For any `a, b : ℝ`, the bounded reverse-inclusion interval poset
`(NonemptyInterval (Set.Icc a b))ᵒᵈ` is directed-complete. -/
theorem isDirectedComplete_nonemptyInterval_Icc_od (a b : ℝ) :
    Order.IsDirectedComplete (NonemptyInterval (Set.Icc a b))ᵒᵈ where
  exists_isLUB _ hne hdir :=
    let ⟨U, _, _, hU⟩ := exists_isLUB_nonemptyInterval_Icc_od hne hdir; ⟨U, hU⟩

/-- For `a < b`, `(NonemptyInterval (Set.Icc a b))ᵒᵈ` is pointed with bottom `[a, b]`. -/
theorem exists_isBot_nonemptyInterval_Icc_od {a b : ℝ} (hab : a < b) :
    ∃ B : (NonemptyInterval (Set.Icc a b))ᵒᵈ, IsBot B :=
  ⟨mkIccOD a b (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le,
    fun I ↦ ⟨I.ofDual.fst.2.1, I.ofDual.snd.2.2⟩⟩

/-- Characterization of `Order.WayBelow` on `(NonemptyInterval (Set.Icc a b))ᵒᵈ` as strict interior
inclusion away from the boundary endpoints `a, b`. -/
theorem wayBelow_nonemptyInterval_Icc_od_iff {a b : ℝ}
    {I J : (NonemptyInterval (Set.Icc a b))ᵒᵈ} :
    Order.WayBelow I J ↔
      (I.ofDual.fst.1 = a ∨ I.ofDual.fst < J.ofDual.fst) ∧
        (I.ofDual.snd.1 = b ∨ J.ofDual.snd < I.ofDual.snd) := by
  constructor
  · intro hIJ; have hle := hIJ.le_of_preorder
    obtain ⟨_, ⟨n, rfl⟩, hIn⟩ := (Order.wayBelow_iff.mp hIJ) (D := Set.range (shrinkIcc J)) J
      ⟨shrinkIcc J 0, 0, rfl⟩ (shrinkIcc_mono J).isChain_range.directedOn (shrinkIcc_isLUB J)
      le_rfl
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    constructor <;> by_contra hnot <;> push Not at hnot
    · have haI : a < I.ofDual.fst.1 := lt_of_le_of_ne I.ofDual.fst.2.1 (Ne.symm hnot.1)
      have hIJf : I.ofDual.fst = J.ofDual.fst := le_antisymm hle.1 hnot.2
      exact (max_lt haI (by rw [hIJf]; linarith)).not_ge (intervalDual_le_iff.mp hIn).1
    · have hIb : I.ofDual.snd.1 < b := lt_of_le_of_ne I.ofDual.snd.2.2 hnot.1
      have hIJs : J.ofDual.snd = I.ofDual.snd := le_antisymm hle.2 hnot.2
      exact (lt_min hIb (by rw [← hIJs]; linarith)).not_ge (intervalDual_le_iff.mp hIn).2
  · rintro ⟨hfst, hsnd⟩ D u hne hdir hDlub hJu
    obtain ⟨U, hUf, hUs, hUlub⟩ := exists_isLUB_nonemptyInterval_Icc_od hne hdir
    obtain ⟨I₀, hI₀⟩ := hne; obtain rfl := hDlub.unique hUlub
    have hK₁ : ∃ K₁ ∈ D, I.ofDual.fst ≤ K₁.ofDual.fst := by
      rcases hfst with ha | hlt
      · exact ⟨I₀, hI₀, Subtype.coe_le_coe.mp (by rw [ha]; exact I₀.ofDual.fst.2.1)⟩
      · have hLbdd : BddAbove ((fun X ↦ X.ofDual.fst.1) '' D) :=
          ⟨b, by rintro _ ⟨X, _, rfl⟩; exact X.ofDual.fst.2.2⟩
        obtain ⟨_, ⟨K₁, hK₁, rfl⟩, hlt₁⟩ := (lt_csSup_iff hLbdd ⟨_, I₀, hI₀, rfl⟩).mp
          (by rw [← hUf]; exact lt_of_lt_of_le (Subtype.coe_lt_coe.mpr hlt) hJu.1)
        exact ⟨K₁, hK₁, hlt₁.le⟩
    have hK₂ : ∃ K₂ ∈ D, K₂.ofDual.snd ≤ I.ofDual.snd := by
      rcases hsnd with hb | hlt
      · exact ⟨I₀, hI₀, Subtype.coe_le_coe.mp (by rw [hb]; exact I₀.ofDual.snd.2.2)⟩
      · have hRbdd : BddBelow ((fun X ↦ X.ofDual.snd.1) '' D) :=
          ⟨a, by rintro _ ⟨X, _, rfl⟩; exact X.ofDual.snd.2.1⟩
        obtain ⟨_, ⟨K₂, hK₂, rfl⟩, hlt₂⟩ := (csInf_lt_iff hRbdd ⟨_, I₀, hI₀, rfl⟩).mp
          (by rw [← hUs]; exact lt_of_le_of_lt hJu.2 (Subtype.coe_lt_coe.mpr hlt))
        exact ⟨K₂, hK₂, hlt₂.le⟩
    obtain ⟨K₁, hK₁, h₁⟩ := hK₁; obtain ⟨K₂, hK₂, h₂⟩ := hK₂
    obtain ⟨K, hK, hK₁K, hK₂K⟩ := hdir K₁ hK₁ K₂ hK₂
    exact ⟨K, hK, h₁.trans hK₁K.1, hK₂K.2.trans h₂⟩

/-- For `a < b`, `(NonemptyInterval (Set.Icc a b))ᵒᵈ` is a continuous preorder. -/
theorem isContinuousPreorder_nonemptyInterval_Icc_od {a b : ℝ} (hab : a < b) :
    Order.IsContinuousPreorder (NonemptyInterval (Set.Icc a b))ᵒᵈ where
  nonempty_wayBelow J :=
    ⟨mkIccOD a b (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le,
      wayBelow_nonemptyInterval_Icc_od_iff.mpr ⟨Or.inl rfl, Or.inl rfl⟩⟩
  directedOn_wayBelow J I₁ hI₁ I₂ hI₂ := by
    have h₁le := hI₁.le_of_preorder; have h₂le := hI₂.le_of_preorder
    obtain ⟨h₁f, h₁s⟩ := wayBelow_nonemptyInterval_Icc_od_iff.mp hI₁
    obtain ⟨h₂f, h₂s⟩ := wayBelow_nonemptyInterval_Icc_od_iff.mp hI₂
    let K : (NonemptyInterval (Set.Icc a b))ᵒᵈ := OrderDual.toDual
      ⟨⟨max I₁.ofDual.fst I₂.ofDual.fst, min I₁.ofDual.snd I₂.ofDual.snd⟩,
        (max_le h₁le.1 h₂le.1).trans (J.ofDual.fst_le_snd.trans (le_min h₁le.2 h₂le.2))⟩
    refine ⟨K, wayBelow_nonemptyInterval_Icc_od_iff.mpr ⟨?_, ?_⟩,
      ⟨le_max_left _ _, min_le_left _ _⟩, ⟨le_max_right _ _, min_le_right _ _⟩⟩
    · rcases h₁f with h₁a | h₁lt <;> rcases h₂f with h₂a | h₂lt
      · exact Or.inl (by change max I₁.ofDual.fst.1 I₂.ofDual.fst.1 = a; rw [h₁a, h₂a, max_self])
      · exact Or.inr (lt_of_eq_of_lt (max_eq_right (show I₁.ofDual.fst ≤ I₂.ofDual.fst from
          h₁a.le.trans I₂.ofDual.fst.2.1)) h₂lt)
      · exact Or.inr (lt_of_eq_of_lt (max_eq_left (show I₂.ofDual.fst ≤ I₁.ofDual.fst from
          h₂a.le.trans I₁.ofDual.fst.2.1)) h₁lt)
      · exact Or.inr (max_lt h₁lt h₂lt)
    · rcases h₁s with h₁b | h₁lt <;> rcases h₂s with h₂b | h₂lt
      · exact Or.inl (by change min I₁.ofDual.snd.1 I₂.ofDual.snd.1 = b; rw [h₁b, h₂b, min_self])
      · exact Or.inr (lt_of_lt_of_eq h₂lt (min_eq_right (show I₂.ofDual.snd ≤ I₁.ofDual.snd from
          I₂.ofDual.snd.2.2.trans h₁b.ge)).symm)
      · exact Or.inr (lt_of_lt_of_eq h₁lt (min_eq_left (show I₁.ofDual.snd ≤ I₂.ofDual.snd from
          I₁.ofDual.snd.2.2.trans h₂b.ge)).symm)
      · exact Or.inr (lt_min h₁lt h₂lt)
  isLUB_wayBelow J := by
    refine ⟨fun _ h ↦ h.le_of_preorder, fun V hV ↦ ?_⟩
    have hwb : ∀ n : ℕ, Order.WayBelow (shrinkIcc J n) J := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      refine wayBelow_nonemptyInterval_Icc_od_iff.mpr ⟨?_, ?_⟩
      · by_cases hJa : J.ofDual.fst.1 ≤ a + 1 / (n + 1 : ℝ)
        · exact Or.inl (by rw [shrinkIcc_fst]; exact max_eq_left (by linarith))
        · exact Or.inr (Subtype.coe_lt_coe.mp (shrinkIcc_fst J n ▸
            max_lt (by linarith) (by linarith)))
      · by_cases hJb : b ≤ J.ofDual.snd.1 + 1 / (n + 1 : ℝ)
        · exact Or.inl (by rw [shrinkIcc_snd]; exact min_eq_left hJb)
        · exact Or.inr (Subtype.coe_lt_coe.mp (shrinkIcc_snd J n ▸
            lt_min (by linarith) (by linarith)))
    exact ⟨le_of_sub_one_div_le fun n ↦ le_trans (le_max_right _ _) (hV (hwb n)).1,
      le_of_le_add_one_div fun n ↦ le_trans (hV (hwb n)).2 (min_le_right _ _)⟩

/-- An interval `[x, y]` in `(NonemptyInterval (Set.Icc a b))ᵒᵈ` is compact iff `x = a` and
`y = b`. -/
theorem isCompactElement_nonemptyInterval_Icc_od_iff {a b : ℝ}
    {I : (NonemptyInterval (Set.Icc a b))ᵒᵈ} :
    IsCompactElement I ↔ I.ofDual.fst.1 = a ∧ I.ofDual.snd.1 = b := by
  rw [← Order.wayBelow_self_iff_isCompactElement, wayBelow_nonemptyInterval_Icc_od_iff]; simp

/-- For `a < b`, `(NonemptyInterval (Set.Icc a b))ᵒᵈ` is NOT an algebraic preorder. -/
theorem not_isAlgebraicPreorder_nonemptyInterval_Icc_od {a b : ℝ} (hab : a < b) :
    ¬ Order.IsAlgebraicPreorder (NonemptyInterval (Set.Icc a b))ᵒᵈ := by
  intro h
  let J : (NonemptyInterval (Set.Icc a b))ᵒᵈ :=
    OrderDual.toDual (NonemptyInterval.pure ⟨b, Set.right_mem_Icc.mpr hab.le⟩)
  let B := mkIccOD a b (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab.le
  have hJB : J ≤ B := ((Order.isAlgebraicPreorder_iff_compact_le.mp h).2.2 J).2 fun K hK ↦ by
    obtain ⟨hKa, hKb⟩ := isCompactElement_nonemptyInterval_Icc_od_iff.mp hK.1
    rw [intervalDual_le_iff]
    exact ⟨Subtype.coe_le_coe.mp (by rw [hKa]; exact B.ofDual.fst.2.1),
      Subtype.coe_le_coe.mp (by rw [hKb]; exact B.ofDual.snd.2.2)⟩
  exact hab.not_ge (Subtype.coe_le_coe.mp (intervalDual_le_iff.mp hJB).1)

/-- Concrete separating witness on `(NonemptyInterval ℝ)ᵒᵈ` and
`(NonemptyInterval (Set.Icc (0 : ℝ) 1))ᵒᵈ`: both are continuous dcpos failing algebraicity, while
the former is unpointed and the latter is pointed with bottom `[0, 1]`. -/
private theorem realIntervalDomain_witness :
    Order.IsDirectedComplete (NonemptyInterval ℝ)ᵒᵈ ∧
      Order.IsContinuousPreorder (NonemptyInterval ℝ)ᵒᵈ ∧
      ¬ Order.IsAlgebraicPreorder (NonemptyInterval ℝ)ᵒᵈ ∧
      (¬ ∃ B : (NonemptyInterval ℝ)ᵒᵈ, IsBot B) ∧
      Order.IsDirectedComplete (NonemptyInterval (Set.Icc (0 : ℝ) 1))ᵒᵈ ∧
      Order.IsContinuousPreorder (NonemptyInterval (Set.Icc (0 : ℝ) 1))ᵒᵈ ∧
      ¬ Order.IsAlgebraicPreorder (NonemptyInterval (Set.Icc (0 : ℝ) 1))ᵒᵈ ∧
      (∃ B : (NonemptyInterval (Set.Icc (0 : ℝ) 1))ᵒᵈ, IsBot B) :=
  ⟨isDirectedComplete_nonemptyInterval_real_od, isContinuousPreorder_nonemptyInterval_real_od,
    not_isAlgebraicPreorder_nonemptyInterval_real_od, not_exists_isBot_nonemptyInterval_real_od,
    isDirectedComplete_nonemptyInterval_Icc_od 0 1,
    isContinuousPreorder_nonemptyInterval_Icc_od zero_lt_one,
    not_isAlgebraicPreorder_nonemptyInterval_Icc_od zero_lt_one,
    exists_isBot_nonemptyInterval_Icc_od zero_lt_one⟩

end RealIntervalDomain

end PaperLib.Order.WayBelowInterpolation
