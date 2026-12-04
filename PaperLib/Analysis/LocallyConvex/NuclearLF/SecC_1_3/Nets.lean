/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import TauCeti.Analysis.Normed.Module.Dual.ClosedRangeCounterexample

import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Nets, Cauchy Nets, and Completeness in Topological Vector Spaces

This module develops the theory of nets, convergence of nets, Cauchy nets, equivalence of Cauchy
nets, the Bartle–Smiley net–filter correspondence, completeness of subsets via nets, and the
equivalence between sequential completeness and completeness in first-countable topological
additive groups (in particular, metrizable topological vector spaces).

A directed set is modeled directly via Mathlib's `[Preorder J] [IsDirectedOrder J] [Nonempty J]`,
and a net in `E` is a plain function `f : J → E`, bridging directly to `Filter.Tendsto`,
`Filter.atTop`, `Cauchy`, `CauchySeq`, `IsComplete`, and `CompleteSpace`.

## Main declarations

- `LocallyConvex.NetTendsto`, `LocallyConvex.netTendsto_def`, `LocallyConvex.netTendsto_iff`,
  `LocallyConvex.netTendsto_iff_tendsto`, `LocallyConvex.NetTendsto.unique`,
  `LocallyConvex.IsNetConvergent`, `LocallyConvex.isNetConvergent_def`,
  `LocallyConvex.isNetConvergent_iff`, `LocallyConvex.isNetConvergent_iff_exists_tendsto`:
  net convergence in additive groups and its equivalence with `Filter.Tendsto f Filter.atTop (𝓝 x)`.
- `LocallyConvex.IsCauchyNet`, `LocallyConvex.isCauchyNet_def`, `LocallyConvex.isCauchyNet_iff`,
  `LocallyConvex.isCauchyNet_iff_cauchy_map`, `LocallyConvex.isCauchyNet_iff_cauchySeq`,
  `LocallyConvex.NetTendsto.isCauchyNet`: Cauchy nets and their equivalence with `CauchySeq` and
  Cauchy image filters.
- `LocallyConvex.CauchyNetEquiv`, `LocallyConvex.cauchyNetEquiv_def`,
  `LocallyConvex.cauchyNetEquiv_iff`, `LocallyConvex.cauchyNetEquiv_iff_netTendsto_zero`,
  `LocallyConvex.CauchyNetEquiv.refl`, `LocallyConvex.CauchyNetEquiv.symm`,
  `LocallyConvex.CauchyNetEquiv.trans`, `LocallyConvex.CauchyNetEquiv.netTendsto`:
  equivalence relation on Cauchy nets and limit preservation.
- `LocallyConvex.FilterNetIndex`, `LocallyConvex.filterNetMap`,
  `LocallyConvex.map_filterNetMap_atTop`, `LocallyConvex.cauchy_iff_isCauchyNet_filterNetMap`,
  `LocallyConvex.le_nhds_iff_netTendsto_filterNetMap`: the Bartle–Smiley net–filter correspondence.
- `LocallyConvex.IsNetComplete`, `LocallyConvex.isNetComplete_def`,
  `LocallyConvex.isNetComplete_iff`, `LocallyConvex.isNetComplete_iff_t2_and_isComplete`,
  `LocallyConvex.completeSpace_iff_isNetComplete_univ`,
  `LocallyConvex.completeSpace_iff_forall_cauchyNet_converges`: completeness of subsets and spaces
  characterized via Cauchy nets.
- `LocallyConvex.exists_monotone_cauchySeq_of_isCauchyNet`,
  `LocallyConvex.isComplete_iff_cauchySeq_nat_converges`,
  `LocallyConvex.completeSpace_iff_cauchySeq_nat_converges`: direct net-to-sequence extraction and
  equivalence of sequential completeness with completeness when `𝓝 (0 : E)` is countably generated.
- `LocallyConvex.isNetComplete_Icc_real`, `LocallyConvex.isNetComplete_univ_euclideanSpace`,
  `LocallyConvex.not_isNetComplete_Ioo_real`,
  `LocallyConvex.not_isNetComplete_univ_finiteSupportL2`:
  concrete positive and negative completeness witnesses.

## Source correspondence

- Nuclear LF-space notes, Section C.1.3 (Definition C.1.3.1): net convergence, Cauchy nets,
  equivalence of Cauchy nets, net–filter completeness, and sequential completeness in
  first-countable topological vector spaces.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped Pointwise Uniformity

namespace LocallyConvex

/-! ### Net convergence -/

section NetConvergence

variable {J E : Type*} [Preorder J] [AddCommGroup E] [TopologicalSpace E]

/-- A net `f : J → E` converges to `x : E` if for every neighborhood `U` of `0`, eventually
`x - f j ∈ U`. -/
def NetTendsto (f : J → E) (x : E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ j₀ : J, ∀ j : J, j₀ ≤ j → x - f j ∈ U

/-- Definitional unfolding of `LocallyConvex.NetTendsto`. -/
theorem netTendsto_def (f : J → E) (x : E) :
    NetTendsto f x = (∀ U ∈ 𝓝 (0 : E), ∃ j₀ : J, ∀ j : J, j₀ ≤ j → x - f j ∈ U) := rfl

/-- Characterization of `LocallyConvex.NetTendsto`. -/
@[simp, grind =]
theorem netTendsto_iff {f : J → E} {x : E} :
    NetTendsto f x ↔ ∀ U ∈ 𝓝 (0 : E), ∃ j₀ : J, ∀ j : J, j₀ ≤ j → x - f j ∈ U := Iff.rfl

/-- A net `f : J → E` is convergent if it converges to some point `x : E`. -/
def IsNetConvergent (f : J → E) : Prop :=
  ∃ x : E, NetTendsto f x

/-- Definitional unfolding of `LocallyConvex.IsNetConvergent`. -/
theorem isNetConvergent_def (f : J → E) :
    IsNetConvergent f = (∃ x : E, NetTendsto f x) := rfl

/-- Characterization of `LocallyConvex.IsNetConvergent`. -/
@[simp, grind =]
theorem isNetConvergent_iff {f : J → E} :
    IsNetConvergent f ↔ ∃ x : E, NetTendsto f x := Iff.rfl

end NetConvergence

section NetConvergenceGroup

variable {J E : Type*} [Preorder J] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- In a topological additive group, net convergence along a nonempty directed set agrees with
filter convergence `Filter.Tendsto f Filter.atTop (𝓝 x)`. -/
theorem netTendsto_iff_tendsto [IsDirectedOrder J] [Nonempty J] {f : J → E} {x : E} :
    NetTendsto f x ↔ Tendsto f atTop (𝓝 x) := by
  have hsub : Tendsto (fun j ↦ x - f j) atTop (𝓝 0) ↔ Tendsto f atTop (𝓝 x) := by
    rw [← tendsto_sub_nhds_zero_iff (x := x) (u := f)]
    constructor
    · intro h
      simpa only [neg_sub, neg_zero] using h.neg
    · intro h
      simpa only [neg_sub, neg_zero] using h.neg
  rw [← hsub, tendsto_def]
  simp only [NetTendsto, mem_atTop_sets, mem_preimage]

/-- In a Hausdorff topological additive group, a net on a nonempty directed set has at most one
limit. -/
theorem NetTendsto.unique [T2Space E] [IsDirectedOrder J] [Nonempty J] {f : J → E} {x y : E}
    (hx : NetTendsto f x) (hy : NetTendsto f y) : x = y :=
  tendsto_nhds_unique (netTendsto_iff_tendsto.mp hx) (netTendsto_iff_tendsto.mp hy)

/-- A net on a nonempty directed set in a topological additive group is net-convergent if and only
if it has a `Filter.atTop` limit. -/
theorem isNetConvergent_iff_exists_tendsto [IsDirectedOrder J] [Nonempty J] {f : J → E} :
    IsNetConvergent f ↔ ∃ x : E, Tendsto f atTop (𝓝 x) :=
  exists_congr fun _ ↦ netTendsto_iff_tendsto

end NetConvergenceGroup

/-! ### Cauchy nets -/

section CauchyNet

variable {J E : Type*} [Preorder J] [AddCommGroup E] [TopologicalSpace E]

/-- A net `f : J → E` is Cauchy if for every neighborhood `U` of `0`, eventually `f j₁ - f j₂ ∈ U`
for all pairs beyond a common index `j₀`. -/
def IsCauchyNet (f : J → E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ j₀ : J, ∀ j₁ j₂ : J, j₀ ≤ j₁ → j₀ ≤ j₂ → f j₁ - f j₂ ∈ U

/-- Definitional unfolding of `LocallyConvex.IsCauchyNet`. -/
theorem isCauchyNet_def (f : J → E) :
    IsCauchyNet f =
      (∀ U ∈ 𝓝 (0 : E), ∃ j₀ : J, ∀ j₁ j₂ : J, j₀ ≤ j₁ → j₀ ≤ j₂ → f j₁ - f j₂ ∈ U) := rfl

/-- Characterization of `LocallyConvex.IsCauchyNet`. -/
@[simp, grind =]
theorem isCauchyNet_iff {f : J → E} :
    IsCauchyNet f ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ j₀ : J, ∀ j₁ j₂ : J, j₀ ≤ j₁ → j₀ ≤ j₂ → f j₁ - f j₂ ∈ U := Iff.rfl

/-- Every convergent net in a topological additive group is a Cauchy net. -/
theorem NetTendsto.isCauchyNet [IsTopologicalAddGroup E] {f : J → E} {x : E}
    (hf : NetTendsto f x) : IsCauchyNet f := by
  intro U hU
  obtain ⟨V, hV, hVsub⟩ := exists_nhds_half_neg hU
  obtain ⟨j₀, hj₀⟩ := hf V hV
  refine ⟨j₀, fun j₁ j₂ h₁ h₂ ↦ ?_⟩
  have h1 := hj₀ j₁ h₁
  have h2 := hj₀ j₂ h₂
  have hmem : (x - f j₂) - (x - f j₁) ∈ U := hVsub _ h2 _ h1
  simpa [sub_sub_sub_cancel_left] using hmem

end CauchyNet

section CauchyNetUniform

variable {J E : Type*} [Preorder J] [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]

/-- On a nonempty directed set in a uniform additive group, `IsCauchyNet f` is equivalent to the
image filter `Filter.map f Filter.atTop` being Cauchy. -/
theorem isCauchyNet_iff_cauchy_map [IsDirectedOrder J] [Nonempty J] {f : J → E} :
    IsCauchyNet f ↔ Cauchy (map f atTop) := by
  rw [cauchy_map_iff', uniformity_eq_comap_nhds_zero_swapped E, tendsto_comap_iff,
    prod_atTop_atTop_eq, tendsto_def]
  constructor
  · intro hf U hU
    change ∀ᶠ p : J × J in atTop, f p.1 - f p.2 ∈ U
    rw [eventually_atTop_prod_self]
    exact hf U hU
  · intro hf U hU
    have hmem : ∀ᶠ p : J × J in atTop, f p.1 - f p.2 ∈ U := hf U hU
    exact eventually_atTop_prod_self.mp hmem

/-- On a nonempty directed set in a uniform additive group, `IsCauchyNet f` is equivalent to
Mathlib's `CauchySeq f`. -/
theorem isCauchyNet_iff_cauchySeq [IsDirectedOrder J] [Nonempty J] {f : J → E} :
    IsCauchyNet f ↔ CauchySeq f :=
  isCauchyNet_iff_cauchy_map

end CauchyNetUniform

/-! ### Equivalence of Cauchy nets -/

section CauchyNetEquiv

variable {J K L E : Type*} [Preorder J] [Preorder K] [Preorder L]
  [AddCommGroup E] [TopologicalSpace E]

/-- Two nets `f : J → E` and `g : K → E` are Cauchy-equivalent if for every neighborhood `U` of
`0`, eventually `f j - g k ∈ U`. -/
def CauchyNetEquiv (f : J → E) (g : K → E) : Prop :=
  ∀ U ∈ 𝓝 (0 : E), ∃ (j₀ : J) (k₀ : K), ∀ j k, j₀ ≤ j → k₀ ≤ k → f j - g k ∈ U

/-- Definitional unfolding of `LocallyConvex.CauchyNetEquiv`. -/
theorem cauchyNetEquiv_def (f : J → E) (g : K → E) :
    CauchyNetEquiv f g =
      (∀ U ∈ 𝓝 (0 : E), ∃ (j₀ : J) (k₀ : K), ∀ j k, j₀ ≤ j → k₀ ≤ k → f j - g k ∈ U) := rfl

/-- Characterization of `LocallyConvex.CauchyNetEquiv`. -/
@[simp, grind =]
theorem cauchyNetEquiv_iff {f : J → E} {g : K → E} :
    CauchyNetEquiv f g ↔
      ∀ U ∈ 𝓝 (0 : E), ∃ (j₀ : J) (k₀ : K), ∀ j k, j₀ ≤ j → k₀ ≤ k → f j - g k ∈ U := Iff.rfl

/-- Two nets are Cauchy-equivalent if and only if their difference net on the product preorder
`J × K` converges to `0`. -/
theorem cauchyNetEquiv_iff_netTendsto_zero [IsTopologicalAddGroup E] {f : J → E} {g : K → E} :
    CauchyNetEquiv f g ↔ NetTendsto (fun p : J × K ↦ f p.1 - g p.2) 0 := by
  constructor
  · intro h U hU
    obtain ⟨j₀, k₀, hjk⟩ := h (-U) (neg_mem_nhds_zero E hU)
    refine ⟨(j₀, k₀), fun p hp ↦ ?_⟩
    have hmem : f p.1 - g p.2 ∈ -U := hjk p.1 p.2 hp.1 hp.2
    simpa [Set.mem_neg] using hmem
  · intro h U hU
    obtain ⟨p₀, hp₀⟩ := h (-U) (neg_mem_nhds_zero E hU)
    refine ⟨p₀.1, p₀.2, fun j k hj hk ↦ ?_⟩
    have hmem : (0 : E) - (f j - g k) ∈ -U := hp₀ (j, k) ⟨hj, hk⟩
    simpa [Set.mem_neg] using hmem

/-- Every Cauchy net is Cauchy-equivalent to itself. -/
theorem CauchyNetEquiv.refl {f : J → E} (hf : IsCauchyNet f) : CauchyNetEquiv f f := by
  intro U hU
  obtain ⟨j₀, hj₀⟩ := hf U hU
  exact ⟨j₀, j₀, fun j₁ j₂ h₁ h₂ ↦ hj₀ j₁ j₂ h₁ h₂⟩

/-- Cauchy equivalence of nets is symmetric in a topological additive group. -/
theorem CauchyNetEquiv.symm [IsTopologicalAddGroup E] {f : J → E} {g : K → E}
    (h : CauchyNetEquiv f g) : CauchyNetEquiv g f := by
  intro U hU
  obtain ⟨j₀, k₀, hjk⟩ := h (-U) (neg_mem_nhds_zero E hU)
  refine ⟨k₀, j₀, fun k j hk hj ↦ ?_⟩
  have hmem : f j - g k ∈ -U := hjk j k hj hk
  simpa [Set.mem_neg, neg_sub] using hmem

/-- Cauchy equivalence of nets is transitive across a directed middle index set `K`. -/
theorem CauchyNetEquiv.trans [IsTopologicalAddGroup E] [IsDirectedOrder K]
    {f : J → E} {g : K → E} {h : L → E}
    (hfg : CauchyNetEquiv f g) (hgh : CauchyNetEquiv g h) : CauchyNetEquiv f h := by
  intro U hU
  obtain ⟨V, hV, hVadd⟩ := exists_nhds_zero_half hU
  obtain ⟨j₀, k₁, h₁⟩ := hfg V hV
  obtain ⟨k₂, l₀, h₂⟩ := hgh V hV
  obtain ⟨k, hk₁, hk₂⟩ := directed_of (· ≤ ·) k₁ k₂
  refine ⟨j₀, l₀, fun j l hj hl ↦ ?_⟩
  have hsum : (f j - g k) + (g k - h l) ∈ U := hVadd _ (h₁ j k hj hk₁) _ (h₂ k l hk₂ hl)
  simpa [sub_add_sub_cancel] using hsum

/-- If `f` and `g` are Cauchy-equivalent on a directed index set `J` and `f` converges to `x`,
then `g` also converges to `x`. -/
theorem CauchyNetEquiv.netTendsto [IsTopologicalAddGroup E] [IsDirectedOrder J]
    {f : J → E} {g : K → E} {x : E}
    (hfg : CauchyNetEquiv f g) (hf : NetTendsto f x) : NetTendsto g x := by
  intro U hU
  obtain ⟨V, hV, hVadd⟩ := exists_nhds_zero_half hU
  obtain ⟨j₁, hj₁⟩ := hf V hV
  obtain ⟨j₂, k₀, hjk⟩ := hfg V hV
  obtain ⟨j, h₁, h₂⟩ := directed_of (· ≤ ·) j₁ j₂
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hsum : (x - f j) + (f j - g k) ∈ U := hVadd _ (hj₁ j h₁) _ (hjk j k h₂ hk)
  simpa [sub_add_sub_cancel] using hsum

end CauchyNetEquiv

/-! ### Bartle–Smiley net–filter correspondence -/

section FilterNet

variable {α : Type*}

/-- The Bartle–Smiley directed index set associated to a filter `F : Filter α`, consisting of pairs
`(S, x)` with `S ∈ F` and `x ∈ S`, ordered by reverse inclusion on the first component. -/
def FilterNetIndex (F : Filter α) : Type _ :=
  {p : Set α × α // p.1 ∈ F ∧ p.2 ∈ p.1}

/-- Reverse-inclusion preorder on `FilterNetIndex F`. -/
instance instPreorderFilterNetIndex (F : Filter α) : Preorder (FilterNetIndex F) where
  le p q := q.1.1 ⊆ p.1.1
  le_refl _ := Subset.rfl
  le_trans _ _ _ hpq hqr := hqr.trans hpq

/-- A proper filter has a nonempty Bartle–Smiley index set. -/
instance instNonemptyFilterNetIndex (F : Filter α) [F.NeBot] : Nonempty (FilterNetIndex F) := by
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (univ_mem (f := F))
  exact ⟨⟨(univ, x), univ_mem, hx⟩⟩

/-- The Bartle–Smiley index set of a proper filter is directed. -/
instance instIsDirectedOrderFilterNetIndex (F : Filter α) [F.NeBot] :
    IsDirectedOrder (FilterNetIndex F) where
  directed p q := by
    have hinter : p.1.1 ∩ q.1.1 ∈ F := inter_mem p.2.1 q.2.1
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hinter
    exact ⟨⟨(p.1.1 ∩ q.1.1, x), hinter, hx⟩, inter_subset_left, inter_subset_right⟩

/-- The canonical net `FilterNetIndex F → α` associated to a filter `F`, projecting `(S, x) ↦ x`. -/
def filterNetMap (F : Filter α) : FilterNetIndex F → α :=
  fun p ↦ p.1.2

/-- Definitional unfolding of `LocallyConvex.filterNetMap`. -/
theorem filterNetMap_def (F : Filter α) (p : FilterNetIndex F) :
    filterNetMap F p = p.1.2 := rfl

/-- Evaluation of `LocallyConvex.filterNetMap`. -/
@[simp, grind =]
theorem filterNetMap_apply (F : Filter α) (p : FilterNetIndex F) :
    filterNetMap F p = p.1.2 := rfl

/-- The Bartle–Smiley correspondence: pushing forward `Filter.atTop` along `filterNetMap F`
recovers the proper filter `F`. -/
theorem map_filterNetMap_atTop (F : Filter α) [F.NeBot] :
    map (filterNetMap F) atTop = F := by
  ext s
  rw [mem_map, mem_atTop_sets]
  constructor
  · rintro ⟨p₀, hp₀⟩
    refine mem_of_superset p₀.2.1 fun x hx ↦ ?_
    exact hp₀ ⟨(p₀.1.1, x), p₀.2.1, hx⟩ Subset.rfl
  · intro hs
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
    exact ⟨⟨(s, x), hs, hx⟩, fun q hq ↦ hq q.2.2⟩

end FilterNet

section FilterNetGroup

variable {E : Type*} [AddCommGroup E]

/-- A proper filter on a uniform additive group is Cauchy if and only if its Bartle–Smiley net is a
Cauchy net. -/
theorem cauchy_iff_isCauchyNet_filterNetMap [UniformSpace E] [IsUniformAddGroup E]
    (F : Filter E) [F.NeBot] :
    Cauchy F ↔ IsCauchyNet (filterNetMap F) := by
  rw [isCauchyNet_iff_cauchy_map, map_filterNetMap_atTop]

/-- A proper filter on a topological additive group converges to `x` if and only if its
Bartle–Smiley net converges to `x`. -/
theorem le_nhds_iff_netTendsto_filterNetMap [TopologicalSpace E] [IsTopologicalAddGroup E]
    (F : Filter E) [F.NeBot] (x : E) :
    F ≤ 𝓝 x ↔ NetTendsto (filterNetMap F) x := by
  rw [netTendsto_iff_tendsto, Tendsto, map_filterNetMap_atTop]

end FilterNetGroup

/-! ### Completeness of subsets and spaces via nets -/

section NetCompleteness

universe u

/-- A subset `A` of a topological additive group `E : Type u` is net-complete if `A` is Hausdorff
and every `Type u`-indexed Cauchy net in `A` converges to a point of `A`. -/
def IsNetComplete {E : Type u} [AddCommGroup E] [TopologicalSpace E] (A : Set E) : Prop :=
  T2Space A ∧
    ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J] (f : J → E),
      (∀ j, f j ∈ A) → IsCauchyNet f → ∃ x ∈ A, NetTendsto f x

/-- Definitional unfolding of `LocallyConvex.IsNetComplete`. -/
theorem isNetComplete_def {E : Type u} [AddCommGroup E] [TopologicalSpace E] (A : Set E) :
    IsNetComplete A =
      (T2Space A ∧
        ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J] (f : J → E),
          (∀ j, f j ∈ A) → IsCauchyNet f → ∃ x ∈ A, NetTendsto f x) := rfl

/-- Characterization of `LocallyConvex.IsNetComplete`. -/
@[simp, grind =]
theorem isNetComplete_iff {E : Type u} [AddCommGroup E] [TopologicalSpace E] {A : Set E} :
    IsNetComplete A ↔
      T2Space A ∧
        ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J] (f : J → E),
          (∀ j, f j ∈ A) → IsCauchyNet f → ∃ x ∈ A, NetTendsto f x := Iff.rfl

private def FilterNetSubIndex {α : Type u} (F : Filter α) (A : Set α) : Type u :=
  {p : Set α × α // p.1 ∈ F ∧ p.2 ∈ p.1 ∧ p.1 ⊆ A}

private instance instPreorderFilterNetSubIndex {α : Type u} (F : Filter α) (A : Set α) :
    Preorder (FilterNetSubIndex F A) where
  le p q := q.1.1 ⊆ p.1.1
  le_refl _ := Subset.rfl
  le_trans _ _ _ hpq hqr := hqr.trans hpq

private lemma nonempty_filterNetSubIndex {α : Type u} {F : Filter α} [F.NeBot] {A : Set α}
    (hA : A ∈ F) : Nonempty (FilterNetSubIndex F A) := by
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hA
  exact ⟨⟨(A, x), hA, hx, Subset.rfl⟩⟩

private lemma isDirectedOrder_filterNetSubIndex {α : Type u} {F : Filter α} [F.NeBot] {A : Set α} :
    IsDirectedOrder (FilterNetSubIndex F A) where
  directed p q := by
    have hinter : p.1.1 ∩ q.1.1 ∈ F := inter_mem p.2.1 q.2.1
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hinter
    exact ⟨⟨(p.1.1 ∩ q.1.1, x), hinter, hx, inter_subset_left.trans p.2.2.2⟩,
      inter_subset_left, inter_subset_right⟩

private def filterNetSubMap {α : Type u} (F : Filter α) (A : Set α) :
    FilterNetSubIndex F A → α :=
  fun p ↦ p.1.2

private lemma map_filterNetSubMap_atTop {α : Type u} {F : Filter α} [F.NeBot] {A : Set α}
    (hA : A ∈ F) : map (filterNetSubMap F A) atTop = F := by
  have : Nonempty (FilterNetSubIndex F A) := nonempty_filterNetSubIndex hA
  have : IsDirectedOrder (FilterNetSubIndex F A) := isDirectedOrder_filterNetSubIndex
  ext s
  rw [mem_map, mem_atTop_sets]
  constructor
  · rintro ⟨p₀, hp₀⟩
    refine mem_of_superset p₀.2.1 fun x hx ↦ ?_
    exact hp₀ ⟨(p₀.1.1, x), p₀.2.1, hx, p₀.2.2.2⟩ Subset.rfl
  · intro hs
    have hsA : s ∩ A ∈ F := inter_mem hs hA
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hsA
    refine ⟨⟨(s ∩ A, x), hsA, hx, inter_subset_right⟩, fun q hq ↦ ?_⟩
    exact (hq q.2.2.1).1

/-- In a uniform additive group, net completeness of a subset `A` is equivalent to `T2Space A`
together with Mathlib's filter completeness `IsComplete A`. -/
theorem isNetComplete_iff_t2_and_isComplete {E : Type u} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] (A : Set E) :
    IsNetComplete A ↔ T2Space A ∧ IsComplete A := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hNet F hFcauchy hFA
    have : F.NeBot := hFcauchy.1
    have hA_mem : A ∈ F := le_principal_iff.mp hFA
    have : Nonempty (FilterNetSubIndex F A) := nonempty_filterNetSubIndex hA_mem
    have : IsDirectedOrder (FilterNetSubIndex F A) := isDirectedOrder_filterNetSubIndex
    have hmap : map (filterNetSubMap F A) atTop = F := map_filterNetSubMap_atTop hA_mem
    have hfA : ∀ j : FilterNetSubIndex F A, filterNetSubMap F A j ∈ A := fun j ↦ j.2.2.2 j.2.2.1
    have hfcauchy : IsCauchyNet (filterNetSubMap F A) := by
      rw [isCauchyNet_iff_cauchy_map, hmap]
      exact hFcauchy
    obtain ⟨x, hxA, hfx⟩ := hNet (FilterNetSubIndex F A) (filterNetSubMap F A) hfA hfcauchy
    refine ⟨x, hxA, ?_⟩
    rw [netTendsto_iff_tendsto, Tendsto, hmap] at hfx
    exact hfx
  · intro hComp J _ _ _ f hfA hfcauchy
    have hFcauchy : Cauchy (map f atTop) := isCauchyNet_iff_cauchy_map.mp hfcauchy
    have hFA : map f atTop ≤ 𝓟 A := by
      rw [le_principal_iff, mem_map]
      exact Filter.Eventually.of_forall hfA
    obtain ⟨x, hxA, hfx⟩ := hComp (map f atTop) hFcauchy hFA
    exact ⟨x, hxA, netTendsto_iff_tendsto.mpr hfx⟩

/-- A Hausdorff uniform additive group is complete if and only if `Set.univ` is net-complete. -/
theorem completeSpace_iff_isNetComplete_univ {E : Type u} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E] :
    CompleteSpace E ↔ IsNetComplete (univ : Set E) := by
  rw [completeSpace_iff_isComplete_univ, isNetComplete_iff_t2_and_isComplete]
  exact ⟨fun h ↦ ⟨inferInstance, h⟩, fun h ↦ h.2⟩

/-- A Hausdorff uniform additive group is complete if and only if every Cauchy net indexed by a
directed set in the same universe converges. -/
theorem completeSpace_iff_forall_cauchyNet_converges {E : Type u} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [T2Space E] :
    CompleteSpace E ↔
      ∀ (J : Type u) [Preorder J] [IsDirectedOrder J] [Nonempty J] (f : J → E),
        IsCauchyNet f → IsNetConvergent f := by
  rw [completeSpace_iff_isNetComplete_univ, isNetComplete_iff]
  constructor
  · intro h J _ _ _ f hf
    obtain ⟨x, _, hx⟩ := h.2 J f (fun _ ↦ mem_univ _) hf
    exact ⟨x, hx⟩
  · intro h
    refine ⟨inferInstance, fun J _ _ _ f _ hf ↦ ?_⟩
    obtain ⟨x, hx⟩ := h J f hf
    exact ⟨x, mem_univ x, hx⟩

end NetCompleteness

/-! ### Sequential completeness in first-countable topological additive groups -/

section SequentialCompleteness

/-- Direct net-to-sequence extraction: in an additive commutative group with topology whose
neighborhood filter at `0` is countably generated, every Cauchy net `f : J → E` on a directed set
admits a monotone sequence of indices `j : ℕ → J` such that `f ∘ j` is Cauchy and Cauchy-equivalent
to `f` (so in any topological additive group, every limit of `f ∘ j` is a limit of `f`). -/
theorem exists_monotone_cauchySeq_of_isCauchyNet {J E : Type*} [Preorder J] [IsDirectedOrder J]
    [AddCommGroup E] [TopologicalSpace E] [(𝓝 (0 : E)).IsCountablyGenerated] {f : J → E}
    (hf : IsCauchyNet f) :
    ∃ j : ℕ → J, Monotone j ∧ IsCauchyNet (f ∘ j) ∧ CauchyNetEquiv f (f ∘ j) := by
  obtain ⟨U, hU⟩ := (𝓝 (0 : E)).exists_antitone_basis
  have hstep : ∀ n : ℕ, ∃ j₀ : J, ∀ i₁ i₂ : J, j₀ ≤ i₁ → j₀ ≤ i₂ → f i₁ - f i₂ ∈ U n :=
    fun n ↦ hf (U n) (hU.mem n)
  let c : ℕ → J := fun n ↦ (hstep n).choose
  have hc : ∀ n i₁ i₂, c n ≤ i₁ → c n ≤ i₂ → f i₁ - f i₂ ∈ U n :=
    fun n ↦ (hstep n).choose_spec
  let j : ℕ → J := Nat.rec (c 0) fun n prev ↦ (directed_of (· ≤ ·) prev (c (n + 1))).choose
  have hj_le_succ : ∀ n, j n ≤ j (n + 1) :=
    fun n ↦ (directed_of (· ≤ ·) (j n) (c (n + 1))).choose_spec.1
  have hc_le_j : ∀ n, c n ≤ j n
    | 0 => le_rfl
    | n + 1 => (directed_of (· ≤ ·) (j n) (c (n + 1))).choose_spec.2
  have hj_mono : Monotone j := monotone_nat_of_le_succ hj_le_succ
  have hfcauchy : IsCauchyNet (f ∘ j) := by
    intro W hW
    obtain ⟨n, hUnW⟩ := hU.mem_iff.mp hW
    refine ⟨n, fun k₁ k₂ hk₁ hk₂ ↦ hUnW ?_⟩
    exact hc n (j k₁) (j k₂) ((hc_le_j n).trans (hj_mono hk₁)) ((hc_le_j n).trans (hj_mono hk₂))
  have hequiv : CauchyNetEquiv f (f ∘ j) := by
    intro W hW
    obtain ⟨n, hUnW⟩ := hU.mem_iff.mp hW
    refine ⟨j n, n, fun i k hi hk ↦ hUnW ?_⟩
    exact hc n i (j k) ((hc_le_j n).trans hi) ((hc_le_j n).trans (hj_mono hk))
  exact ⟨j, hj_mono, hfcauchy, hequiv⟩

/-- In a uniform additive group with countably generated `𝓝 (0 : E)`, a subset `A` is complete if
and only if every Cauchy sequence in `A` converges to a point of `A`. -/
theorem isComplete_iff_cauchySeq_nat_converges {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [(𝓝 (0 : E)).IsCountablyGenerated] (A : Set E) :
    IsComplete A ↔ ∀ u : ℕ → E, (∀ n, u n ∈ A) → IsCauchyNet u → ∃ x ∈ A, NetTendsto u x := by
  constructor
  · intro hA u huA hu
    have hFcauchy : Cauchy (map u atTop) := isCauchyNet_iff_cauchy_map.mp hu
    have hFA : map u atTop ≤ 𝓟 A := by
      rw [le_principal_iff, mem_map]
      exact Filter.Eventually.of_forall huA
    obtain ⟨x, hxA, hux⟩ := hA (map u atTop) hFcauchy hFA
    exact ⟨x, hxA, netTendsto_iff_tendsto.mpr hux⟩
  · intro hSeq F hFcauchy hFA
    have : F.NeBot := hFcauchy.1
    have hA_mem : A ∈ F := le_principal_iff.mp hFA
    have : Nonempty (FilterNetSubIndex F A) := nonempty_filterNetSubIndex hA_mem
    have : IsDirectedOrder (FilterNetSubIndex F A) := isDirectedOrder_filterNetSubIndex
    have hmap : map (filterNetSubMap F A) atTop = F := map_filterNetSubMap_atTop hA_mem
    have hfcauchy : IsCauchyNet (filterNetSubMap F A) := by
      rw [isCauchyNet_iff_cauchy_map, hmap]
      exact hFcauchy
    obtain ⟨j, _, hfj_cauchy, hfj_equiv⟩ := exists_monotone_cauchySeq_of_isCauchyNet hfcauchy
    have hfjA : ∀ n, (filterNetSubMap F A ∘ j) n ∈ A := fun n ↦ (j n).2.2.2 (j n).2.2.1
    obtain ⟨x, hxA, hfj_lim⟩ := hSeq (filterNetSubMap F A ∘ j) hfjA hfj_cauchy
    have hf_lim : NetTendsto (filterNetSubMap F A) x := hfj_equiv.symm.netTendsto hfj_lim
    refine ⟨x, hxA, ?_⟩
    rw [netTendsto_iff_tendsto, Tendsto, hmap] at hf_lim
    exact hf_lim

/-- In a uniform additive group with countably generated `𝓝 (0 : E)`, completeness is equivalent to
sequential completeness. -/
theorem completeSpace_iff_cauchySeq_nat_converges {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [(𝓝 (0 : E)).IsCountablyGenerated] :
    CompleteSpace E ↔ ∀ u : ℕ → E, IsCauchyNet u → IsNetConvergent u := by
  rw [completeSpace_iff_isComplete_univ, isComplete_iff_cauchySeq_nat_converges]
  constructor
  · intro h u hu
    obtain ⟨x, _, hx⟩ := h u (fun _ ↦ mem_univ _) hu
    exact ⟨x, hx⟩
  · intro h u _ hu
    obtain ⟨x, hx⟩ := h u hu
    exact ⟨x, mem_univ x, hx⟩

end SequentialCompleteness

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Positive witness: the closed interval `[0, 1] ⊆ ℝ` is net-complete. -/
theorem isNetComplete_Icc_real : IsNetComplete (Icc (0 : ℝ) 1) := by
  rw [isNetComplete_iff_t2_and_isComplete]
  exact ⟨inferInstance, isClosed_Icc.isComplete⟩

/-- Positive witness: `Set.univ` in `EuclideanSpace ℝ (Fin 2)` is net-complete. -/
theorem isNetComplete_univ_euclideanSpace :
    IsNetComplete (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  completeSpace_iff_isNetComplete_univ.mp inferInstance

/-- Negative witness: the open interval `(0, 1) ⊆ ℝ` is not net-complete. -/
theorem not_isNetComplete_Ioo_real : ¬ IsNetComplete (Ioo (0 : ℝ) 1) := by
  rw [isNetComplete_iff_t2_and_isComplete]
  rintro ⟨_, hcomp⟩
  have hcl : IsClosed (Ioo (0 : ℝ) 1) := hcomp.isClosed
  have hmem : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one (α := ℝ))]
    exact left_mem_Icc.mpr zero_le_one
  rw [hcl.closure_eq] at hmem
  exact lt_irrefl (0 : ℝ) hmem.1

/-- Negative witness: `Set.univ` in `TauCeti.finiteSupportL2 ℝ` is not net-complete. -/
theorem not_isNetComplete_univ_finiteSupportL2 :
    ¬ IsNetComplete (univ : Set (TauCeti.finiteSupportL2 ℝ)) := by
  rw [← completeSpace_iff_isNetComplete_univ]
  exact TauCeti.not_completeSpace_finiteSupportL2 ℝ

end Witnesses

end LocallyConvex
