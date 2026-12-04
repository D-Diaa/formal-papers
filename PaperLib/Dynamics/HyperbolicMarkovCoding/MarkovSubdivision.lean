module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.ReturnProjection

import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovInvariance

/-!
# Bowen's Markov Partition and Admissible Finite-Word Cylinders

Assembles Bowen's (1973, §3–4) finite Markov partition `BowenMarkovPartition 𝒟` from the
signature cells of `MarkovCells.lean` and the Markov invariance theorems of
`MarkovInvariance.lean`, proving:

1. `exists_bowenMarkovPartition`: existence of a finite `BowenMarkovPartition 𝒟` on any
   hyperbolic flow basic set `Λ`.
2. `exists_open_nhd_retMap` and `exists_open_nhd_retMapBack`: local continuity of the forward and
   backward first-return times and maps on open Markov rectangles.
3. `exists_core_mem_of_open_in_openRect` and `exists_open_finite_word_cylinder`: full-orbit core
   sampling and nonemptiness of every admissible finite-word cylinder.
-/

open Bundle Filter Manifold Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

/-! ### 1. Markov Partition Structure and Return-Map Wrappers -/

section PartitionStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- A finite Bowen Markov partition on the cross-section family `𝒟`, with pairwise disjoint
relatively open rectangles `openRect a`, compact bracket-closed closures `closedRect a`, compact
cut-frontier `badSet`, and forward/backward Markov invariance under the first-return maps. -/
public structure BowenMarkovPartition (𝒟 : CrossSectionFamily B) where
  /-- Number of Markov rectangles `m`. -/
  count : ℕ
  /-- Ambient transverse disk index `k(a)` containing rectangle `a`. -/
  diskOf : Fin count → Fin 𝒟.count
  /-- Relatively open Markov rectangle `A_a ⊆ 𝒟.midDisk (diskOf a) ∩ Λ`. -/
  openRect : Fin count → Set M
  /-- Closed Markov rectangle `R_a = closure (A_a)`. -/
  closedRect : Fin count → Set M
  /-- Regularized Markov cross-section `S = ⋃ a, R_a`. -/
  secSet : Set M
  /-- Union of open Markov rectangles `⋃ a, A_a`. -/
  openUnion : Set M
  /-- Compact cut-frontier set `F = ⋃ k, badDisk k`. -/
  badSet : Set M
  /-- Symbolic transition relation: `trans a b ↔ ∃ x ∈ A_a, firstRetMap x ∈ A_b`. -/
  trans : Fin count → Fin count → Prop
  secSet_eq : secSet = ⋃ a, closedRect a
  openUnion_eq : openUnion = ⋃ a, openRect a
  closedRect_eq : ∀ a, closedRect a = closure (openRect a)
  openRect_nonempty : ∀ a, (openRect a).Nonempty
  openRect_subset_mid : ∀ a, openRect a ⊆ 𝒟.midDisk (diskOf a) ∩ Λ
  closedRect_subset_mid : ∀ a, closedRect a ⊆ 𝒟.midDisk (diskOf a) ∩ Λ
  isCompact_closedRect : ∀ a, IsCompact (closedRect a)
  isCompact_secSet : IsCompact secSet
  isCompact_badSet : IsCompact badSet
  coreOpen_subset_secSet : 𝒟.coreOpenUnion ∩ Λ ⊆ secSet
  secSet_subset_midUnion : secSet ⊆ 𝒟.midUnion ∩ Λ
  openRect_pairwise_disjoint : ∀ a b, a ≠ b → Disjoint (openRect a) (openRect b)
  openRect_isOpen_in_disk :
    ∀ a, ∃ W : Set M, IsOpen W ∧ openRect a = W ∩ (𝒟.outerDisk (diskOf a) ∩ Λ)
  secSet_diff_badSet : secSet \ badSet = openUnion
  openRect_bracket_closed : ∀ a, ∀ x ∈ openRect a, ∀ y ∈ openRect a,
    flowBracket P (𝒟.chartIdx (diskOf a)) (𝒟.center (diskOf a)) x y ∈ openRect a
  closedRect_bracket_closed : ∀ a, ∀ x ∈ closedRect a, ∀ y ∈ closedRect a,
    flowBracket P (𝒟.chartIdx (diskOf a)) (𝒟.center (diskOf a)) x y ∈ closedRect a
  trans_iff : ∀ a b, trans a b ↔ ∃ x ∈ openRect a, firstRetMap 𝒟 secSet x ∈ openRect b
  forward_markov_open : ∀ a b, ∀ x ∈ openRect a, firstRetMap 𝒟 secSet x ∈ openRect b →
    ∀ z ∈ openRect a,
      flowBracket P (𝒟.chartIdx (diskOf a)) (𝒟.center (diskOf a)) x z = z →
      firstRetMap 𝒟 secSet z ∈ closedRect b ∧
      (firstRetMap 𝒟 secSet z ∈ openUnion → firstRetMap 𝒟 secSet z ∈ openRect b) ∧
      flowBracket P (𝒟.chartIdx (diskOf b)) (𝒟.center (diskOf b))
        (firstRetMap 𝒟 secSet x) (firstRetMap 𝒟 secSet z) = firstRetMap 𝒟 secSet z
  backward_markov_open : ∀ a b, ∀ x ∈ openRect b,
    firstRetMapBack 𝒟 secSet x ∈ openRect a →
    ∀ z ∈ openRect b,
      flowBracket P (𝒟.chartIdx (diskOf b)) (𝒟.center (diskOf b)) z x = z →
      firstRetMapBack 𝒟 secSet z ∈ closedRect a ∧
      (firstRetMapBack 𝒟 secSet z ∈ openUnion →
        firstRetMapBack 𝒟 secSet z ∈ openRect a) ∧
      flowBracket P (𝒟.chartIdx (diskOf a)) (𝒟.center (diskOf a))
        (firstRetMapBack 𝒟 secSet z) (firstRetMapBack 𝒟 secSet x) =
          firstRetMapBack 𝒟 secSet z
  dense_full_orbit_core : Dense {x : Λ | ∀ t : ℝ, φ t x.1 ∉ badSet}

/-- Forward first-return time on a `BowenMarkovPartition`. -/
@[expose] public noncomputable def BowenMarkovPartition.retTime
    (ℳ : BowenMarkovPartition 𝒟) (x : M) : ℝ :=
  firstRetTime 𝒟 ℳ.secSet x

/-- Forward first-return map on a `BowenMarkovPartition`. -/
@[expose] public noncomputable def BowenMarkovPartition.retMap
    (ℳ : BowenMarkovPartition 𝒟) (x : M) : M :=
  firstRetMap 𝒟 ℳ.secSet x

/-- Backward first-return time on a `BowenMarkovPartition`. -/
@[expose] public noncomputable def BowenMarkovPartition.retTimeBack
    (ℳ : BowenMarkovPartition 𝒟) (x : M) : ℝ :=
  firstRetTimeBack 𝒟 ℳ.secSet x

/-- Backward first-return map on a `BowenMarkovPartition`. -/
@[expose] public noncomputable def BowenMarkovPartition.retMapBack
    (ℳ : BowenMarkovPartition 𝒟) (x : M) : M :=
  firstRetMapBack 𝒟 ℳ.secSet x

@[simp] public lemma BowenMarkovPartition.retTime_eq
    (ℳ : BowenMarkovPartition 𝒟) (x : M) :
    ℳ.retTime x = firstRetTime 𝒟 ℳ.secSet x := rfl

@[simp] public lemma BowenMarkovPartition.retMap_eq
    (ℳ : BowenMarkovPartition 𝒟) (x : M) :
    ℳ.retMap x = firstRetMap 𝒟 ℳ.secSet x := rfl

@[simp] public lemma BowenMarkovPartition.retTimeBack_eq
    (ℳ : BowenMarkovPartition 𝒟) (x : M) :
    ℳ.retTimeBack x = firstRetTimeBack 𝒟 ℳ.secSet x := rfl

@[simp] public lemma BowenMarkovPartition.retMapBack_eq
    (ℳ : BowenMarkovPartition 𝒟) (x : M) :
    ℳ.retMapBack x = firstRetMapBack 𝒟 ℳ.secSet x := rfl

public lemma BowenMarkovPartition.secSet_subset_outerUnion (ℳ : BowenMarkovPartition 𝒟) :
    ℳ.secSet ⊆ 𝒟.outerUnion ∩ Λ :=
  fun _ hx ↦ ⟨𝒟.midUnion_subset_outerUnion (ℳ.secSet_subset_midUnion hx).1,
    (ℳ.secSet_subset_midUnion hx).2⟩

public lemma BowenMarkovPartition.openRect_subset_secSet
    (ℳ : BowenMarkovPartition 𝒟) (a : Fin ℳ.count) :
    ℳ.openRect a ⊆ ℳ.secSet := by
  rw [ℳ.secSet_eq]
  exact (ℳ.closedRect_eq a ▸ subset_closure).trans (Set.subset_iUnion _ a)

public lemma BowenMarkovPartition.openRect_subset_outerDisk
    (ℳ : BowenMarkovPartition 𝒟) (a : Fin ℳ.count) :
    ℳ.openRect a ⊆ 𝒟.outerDisk (ℳ.diskOf a) ∩ Λ :=
  fun _ hx ↦ ⟨𝒟.midDisk_subset_outerDisk _ (ℳ.openRect_subset_mid a hx).1,
    (ℳ.openRect_subset_mid a hx).2⟩

public lemma BowenMarkovPartition.closedRect_subset_outerDisk
    (ℳ : BowenMarkovPartition 𝒟) (a : Fin ℳ.count) :
    ℳ.closedRect a ⊆ 𝒟.outerDisk (ℳ.diskOf a) ∩ Λ :=
  fun _ hx ↦ ⟨𝒟.midDisk_subset_outerDisk _ (ℳ.closedRect_subset_mid a hx).1,
    (ℳ.closedRect_subset_mid a hx).2⟩

public lemma BowenMarkovPartition.retTime_spec
    (ℳ : BowenMarkovPartition 𝒟) {x : M} (hx : x ∈ ℳ.secSet) :
    ℳ.retTime x ∈ Set.Ioo 𝒟.τD (3 * 𝒟.α / 8) ∧
    ℳ.retMap x ∈ ℳ.secSet ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) (ℳ.retTime x), φ s x ∉ ℳ.secSet :=
  firstRetTime_spec 𝒟 ℳ.isCompact_secSet ℳ.coreOpen_subset_secSet
    ℳ.secSet_subset_outerUnion hx

public lemma BowenMarkovPartition.retTimeBack_spec
    (ℳ : BowenMarkovPartition 𝒟) {x : M} (hx : x ∈ ℳ.secSet) :
    ℳ.retTimeBack x ∈ Set.Ioo 𝒟.τD (3 * 𝒟.α / 8) ∧
    ℳ.retMapBack x ∈ ℳ.secSet ∧
    ∀ s ∈ Set.Ioo (0 : ℝ) (ℳ.retTimeBack x), φ (-s) x ∉ ℳ.secSet :=
  firstRetTimeBack_spec 𝒟 ℳ.isCompact_secSet ℳ.coreOpen_subset_secSet
    ℳ.secSet_subset_outerUnion hx

public lemma BowenMarkovPartition.retMapBack_retMap
    (ℳ : BowenMarkovPartition 𝒟) {x : M} (hx : x ∈ ℳ.secSet) :
    ℳ.retMapBack (ℳ.retMap x) = x :=
  firstRetMapBack_firstRetMap 𝒟 ℳ.isCompact_secSet ℳ.coreOpen_subset_secSet
    ℳ.secSet_subset_outerUnion hx

public lemma BowenMarkovPartition.retMap_retMapBack
    (ℳ : BowenMarkovPartition 𝒟) {x : M} (hx : x ∈ ℳ.secSet) :
    ℳ.retMap (ℳ.retMapBack x) = x :=
  firstRetMap_firstRetMapBack 𝒟 ℳ.isCompact_secSet ℳ.coreOpen_subset_secSet
    ℳ.secSet_subset_outerUnion hx

end PartitionStructure

/-! ### 2. Partition Existence, Return Continuity, and Admissible Cylinders -/

section PartitionExistenceAndCylinders

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {r : ℕ∞ω} {φ : ℝ → (M ≃ₘ^r⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
  {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
  {gRiem : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)}
  {Λ : Set M} {Es Eu : ∀ x : M, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} {C lam : ℝ}
  {h : IsUniformlyHyperbolicFlowSetWith φ X gRiem Λ Es Eu C lam}
  {𝒜 : FlowAtlas gRiem Λ} {P : FlowShadowingParams h 𝒜 1 1} {B : FlowBracketParams P}
  {𝒟 : CrossSectionFamily B}

/-- Existence of a finite `BowenMarkovPartition 𝒟` on any hyperbolic flow basic set `Λ`. -/
public theorem exists_bowenMarkovPartition
    (hΛ : IsHyperbolicFlowBasicSet φ X gRiem Λ) (𝒟 : CrossSectionFamily B) :
    Nonempty (BowenMarkovPartition 𝒟) := by
  classical
  obtain ⟨𝒮⟩ := exists_stepShadowCover hΛ 𝒟
  let CellIdx := {p : Fin 𝒟.count × (CutKey 𝒮 → Bool) // (sigCell 𝒮 p.1 p.2).Nonempty}
  let e : CellIdx ≃ Fin (Fintype.card CellIdx) := Fintype.equivFin CellIdx
  let count := Fintype.card CellIdx
  let diskOf : Fin count → Fin 𝒟.count := fun a ↦ (e.symm a).1.1
  let sigOf : Fin count → (CutKey 𝒮 → Bool) := fun a ↦ (e.symm a).1.2
  let openRect : Fin count → Set M := fun a ↦ sigCell 𝒮 (diskOf a) (sigOf a)
  let closedRect : Fin count → Set M := fun a ↦ closure (openRect a)
  let secSet : Set M := markovSecSet 𝒮
  let openUnion : Set M := ⋃ a, openRect a
  let badSet : Set M := ⋃ k : Fin 𝒟.count, badDisk 𝒮 k
  let trans : Fin count → Fin count → Prop :=
    fun a b ↦ ∃ x ∈ openRect a, firstRetMap 𝒟 secSet x ∈ openRect b
  have hSp := markovSecSet_props 𝒮
  have hiUnion_open :
      (⋃ k : Fin 𝒟.count, ⋃ σ : CutKey 𝒮 → Bool, sigCell 𝒮 k σ) = openUnion := by
    ext x; constructor
    · intro hx
      obtain ⟨k, σ, hxk⟩ := Set.mem_iUnion₂.mp hx
      refine Set.mem_iUnion.mpr ⟨e ⟨(k, σ), ⟨x, hxk⟩⟩, ?_⟩
      simpa only [openRect, diskOf, sigOf, Equiv.symm_apply_apply] using hxk
    · intro hx
      obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨diskOf a, sigOf a, hxa⟩
  have hiUnion_cl :
      (⋃ k : Fin 𝒟.count, ⋃ σ : CutKey 𝒮 → Bool, closure (sigCell 𝒮 k σ)) =
        ⋃ a, closedRect a := by
    ext x; constructor
    · intro hx
      obtain ⟨k, σ, hxk⟩ := Set.mem_iUnion₂.mp hx
      have hne : (sigCell 𝒮 k σ).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, closure_empty] at hxk
        exact hxk
      refine Set.mem_iUnion.mpr ⟨e ⟨(k, σ), hne⟩, ?_⟩
      simpa only [closedRect, openRect, diskOf, sigOf, Equiv.symm_apply_apply] using hxk
    · intro hx
      obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨diskOf a, sigOf a, hxa⟩
  have hopen_mid : ∀ a, openRect a ⊆ 𝒟.midDisk (diskOf a) ∩ Λ := fun a _ hx ↦
    𝒮.secDisk_subset_midDisk (diskOf a) hx.1.1
  have hcl_mid : ∀ a, closedRect a ⊆ 𝒟.midDisk (diskOf a) ∩ Λ := fun a ↦
    closure_minimal (hopen_mid a) ((𝒟.isCompact_midDisk _).inter_right h.2.1.isClosed).isClosed
  refine ⟨{
    count := count
    diskOf := diskOf
    openRect := openRect
    closedRect := closedRect
    secSet := secSet
    openUnion := openUnion
    badSet := badSet
    trans := trans
    secSet_eq := hSp.2.2.2.2.1.trans hiUnion_cl
    openUnion_eq := rfl
    closedRect_eq := fun _ ↦ rfl
    openRect_nonempty := fun a ↦ (e.symm a).2
    openRect_subset_mid := hopen_mid
    closedRect_subset_mid := hcl_mid
    isCompact_closedRect := fun a ↦
      ((𝒟.isCompact_midDisk _).inter_right h.2.1.isClosed).of_isClosed_subset isClosed_closure
        (hcl_mid a)
    isCompact_secSet := hSp.1
    isCompact_badSet := isCompact_iUnion (isCompact_badDisk 𝒮)
    coreOpen_subset_secSet := hSp.2.1
    secSet_subset_midUnion := hSp.2.2.2.1
    openRect_pairwise_disjoint := fun a b hab ↦
      sigCell_disjoint 𝒮 fun hpair ↦ hab (e.symm.injective (Subtype.ext hpair))
    openRect_isOpen_in_disk := fun a ↦ isOpen_sigCell 𝒮 (diskOf a) (sigOf a)
    secSet_diff_badSet := hSp.2.2.2.2.2.trans hiUnion_open
    openRect_bracket_closed := fun a _ hx _ hy ↦ sigCell_bracket_closed 𝒮 hx hy
    closedRect_bracket_closed := fun a _ hx _ hy ↦
      closure_bracket_closed 𝒟 (hopen_mid a)
        (fun _ hu _ hv ↦ sigCell_bracket_closed 𝒮 hu hv) hx hy
    trans_iff := fun _ _ ↦ Iff.rfl
    forward_markov_open := fun a b x hx hfx z hz hbr ↦ by
      have hm := forward_markov_sigCell 𝒮 hx hz hbr hfx
      refine ⟨hm.1, fun hmem ↦ hm.2.1 ?_, hm.2.2⟩
      rwa [hSp.2.2.2.2.2, hiUnion_open]
    backward_markov_open := fun a b x hx hfx z hz hbr ↦ by
      have hm := backward_markov_sigCell 𝒮 hx hz hbr hfx
      refine ⟨hm.1, fun hmem ↦ hm.2.1 ?_, hm.2.2⟩
      rwa [hSp.2.2.2.2.2, hiUnion_open]
    dense_full_orbit_core := dense_full_orbit_core_badDisk 𝒮 }⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Tube-lemma helper: if a closed set `K` avoids `φ '' [a, b] × {x₀}`, then it avoids
`φ '' [a, b] × U` for an open neighborhood `U` of `x₀`. -/
private lemma exists_nhds_avoid_closed_Icc
    (hφ : Continuous fun p : ℝ × M ↦ φ p.1 p.2)
    {K : Set M} (hK : IsClosed K) {x₀ : M} {a b : ℝ}
    (hav : ∀ s ∈ Set.Icc a b, φ s x₀ ∉ K) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ s ∈ Set.Icc a b, φ s x ∉ K := by
  have hsub :
      Set.Icc a b ×ˢ ({x₀} : Set M) ⊆ (fun p : ℝ × M ↦ φ p.1 p.2) ⁻¹' Kᶜ := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    have hxeq : x = x₀ := Set.mem_singleton_iff.mp hx
    subst hxeq
    exact hav s hs
  obtain ⟨V, U, _, hUo, hIV, hxU, hVU⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton
      (hK.isOpen_compl.preimage hφ) hsub
  exact ⟨U, hUo, hxU rfl, fun x hx s hs ↦ by
    have hmem := hVU (Set.mk_mem_prod (hIV hs) hx)
    exact hmem⟩

/-- Local continuity of the forward first-return time and map on open Markov rectangles. -/
public lemma BowenMarkovPartition.exists_open_nhd_retMap
    (ℳ : BowenMarkovPartition 𝒟) {a b : Fin ℳ.count}
    {x₀ : M} (hx₀ : x₀ ∈ ℳ.openRect a) (hfx₀ : ℳ.retMap x₀ ∈ ℳ.openRect b)
    {Ub : Set M} (hUbo : IsOpen Ub) (hfUb : ℳ.retMap x₀ ∈ Ub)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ua : Set M, IsOpen Ua ∧ x₀ ∈ Ua ∧
      ∀ x ∈ Ua ∩ ℳ.openRect a,
        ℳ.retMap x ∈ Ub ∩ ℳ.openRect b ∧ |ℳ.retTime x - ℳ.retTime x₀| < ε := by
  let t₀ := ℳ.retTime x₀
  let kb := ℳ.diskOf b
  have hsp₀ := ℳ.retTime_spec (ℳ.openRect_subset_secSet a hx₀)
  obtain ⟨Wb, hWbo, hWbeq⟩ := ℳ.openRect_isOpen_in_disk b
  let Ωb := flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh (𝒟.chartIdx kb) (𝒟.center kb)
  have hfpb := flowBoxDomain_props P (𝒟.center_mem kb) (𝒟.chart_cover kb)
  have hΩbo : IsOpen Ωb := isOpen_flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh _ _
  have hp_src : 𝒟.center kb ∈ (𝒜.chart (𝒟.chartIdx kb)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover kb (Metric.mem_ball_self 𝒜.δAt_pos)))
  let δ := min ε (𝒟.τD / 4)
  have hδ_pos : 0 < δ := lt_min hε (by positivity [𝒟.τD_pos])
  let dc := diskCoord h 𝒜 P.rBox (𝒟.chartIdx kb) (𝒟.center kb)
  let td := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx kb) (𝒟.center kb)
  let pr := projToDisk h 𝒜 P.rBox (𝒟.chartIdx kb) (𝒟.center kb)
  let W0 : Set M :=
    (Ωb ∩ (fun u ↦ ‖dc u‖) ⁻¹' Set.Iio (𝒟.rad kb)) ∩
    (Ωb ∩ (fun u ↦ |td u|) ⁻¹' Set.Iio δ) ∩ (Ωb ∩ pr ⁻¹' (Wb ∩ Ub))
  have hW0o : IsOpen W0 :=
    ((hfpb.2.1.norm.isOpen_inter_preimage hΩbo isOpen_Iio).inter
      (hfpb.2.2.1.abs.isOpen_inter_preimage hΩbo isOpen_Iio)).inter
      (hfpb.2.2.2.isOpen_inter_preimage hΩbo (hWbo.inter hUbo))
  have hfM := ℳ.openRect_subset_mid b hfx₀
  have hfO : φ t₀ x₀ ∈ 𝒟.outerDisk kb ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk kb hfM.1, hfM.2⟩
  have hfW0 : φ t₀ x₀ ∈ W0 := by
    have hfΩ : φ t₀ x₀ ∈ Ωb := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le
      (𝒟.chart_cover kb)
      (by rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk hfO.1)
    have hpr0 := projToDisk_flow_outerDisk 𝒟 hfO.1 (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply] at hpr0
    have hrad : ‖dc (φ t₀ x₀)‖ < 𝒟.rad kb := by
      obtain ⟨v, hv0, hvn, hv_eq⟩ := (mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem kb)
        hp_src).mp (midDisk_subset_halfOpen 𝒟 kb hfM.1)
      have hv_eq' : flowBox h 𝒜 (𝒟.chartIdx kb) (𝒟.center kb) v = φ t₀ x₀ := hv_eq
      have h0 := projToDisk_flow_flowBox P (𝒟.center_mem kb) (𝒟.chart_cover kb) hv0
        ((hvn.le.trans (half_le_self (𝒟.rad_pos kb).le)).trans (𝒟.rad_le_rBox_quarter kb))
        (s := 0) (by rw [abs_zero]; positivity [P.rBox_pos])
      rw [h.1.zero_apply, hv_eq'] at h0
      dsimp only [dc]; rw [h0.1]; linarith [𝒟.rad_pos kb]
    have hwb : φ t₀ x₀ ∈ Wb := (by rw [← hWbeq]; exact hfx₀ :
      φ t₀ x₀ ∈ Wb ∩ (𝒟.outerDisk kb ∩ Λ)).1
    exact ⟨⟨⟨hfΩ, hrad⟩, ⟨hfΩ, by
        simp only [Set.mem_preimage, Set.mem_Iio, td, hpr0.2.1, neg_zero, abs_zero]
        exact hδ_pos⟩⟩,
      ⟨hfΩ, by simp only [Set.mem_preimage, pr, hpr0.2.2]; exact ⟨hwb, hfUb⟩⟩⟩
  obtain ⟨Uav, hUavo, hx₀Uav, hUav⟩ := exists_nhds_avoid_closed_Icc h.1.contMDiff.continuous
    ℳ.isCompact_secSet.isClosed (x₀ := x₀) (a := 𝒟.τD) (b := t₀ - 𝒟.τD / 2)
    fun s hs ↦ hsp₀.2.2 s
      ⟨lt_of_lt_of_le 𝒟.τD_pos hs.1, by linarith [hs.2, 𝒟.τD_pos]⟩
  refine ⟨((φ t₀) ⁻¹' W0) ∩ Uav, (hW0o.preimage (φ t₀).continuous).inter hUavo,
    ⟨hfW0, hx₀Uav⟩, fun x ⟨⟨hxW0, hxUav⟩, hxa⟩ ↦ ?_⟩
  have hfp := hfpb.1 (φ t₀ x) hxW0.1.1.1
  let τ := td (φ t₀ x)
  have hτ_lt : |τ| < δ := hxW0.1.2.2
  have hpr_eq : φ (t₀ + τ) x = pr (φ t₀ x) := by
    rw [add_comm, h.1.add_apply]; exact hfp.2.2.2
  have hprO : pr (φ t₀ x) ∈ 𝒟.outerDisk kb ∩ Λ := by
    refine ⟨(mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem kb) hp_src).mpr
      ⟨dc (φ t₀ x), hfp.1, le_of_lt hxW0.1.1.2, rfl⟩, ?_⟩
    rw [← hpr_eq]; exact h.mem_of_flow _ (ℳ.openRect_subset_mid a hxa).2
  have hpr_rect : pr (φ t₀ x) ∈ ℳ.openRect b := by rw [hWbeq]; exact ⟨hxW0.2.2.1, hprO⟩
  have hpr_S : φ (t₀ + τ) x ∈ ℳ.secSet :=
    hpr_eq.symm ▸ ℳ.openRect_subset_secSet b hpr_rect
  have hτ_le4 : |τ| < 𝒟.τD / 4 := lt_of_lt_of_le hτ_lt (min_le_right _ _)
  have ht_pos : 0 < t₀ + τ := by
    have := abs_lt.mp hτ_le4; linarith [hsp₀.1.1, 𝒟.τD_pos]
  have hret_eq : ℳ.retTime x = t₀ + τ := by
    refine eq_firstRetTime_of_hit 𝒟 ℳ.isCompact_secSet ℳ.coreOpen_subset_secSet
      ℳ.secSet_subset_outerUnion (ℳ.openRect_subset_secSet a hxa) ht_pos hpr_S
      fun s hs hsS ↦ ?_
    by_cases hs1 : s ≤ 𝒟.τD
    · have := 𝒟.tauD_lt_of_flow_mem_outerUnion
        (ℳ.secSet_subset_outerUnion (ℳ.openRect_subset_secSet a hxa)).1
        (ℳ.secSet_subset_outerUnion hsS).1 hs.1.ne'
      rw [abs_of_pos hs.1] at this; linarith
    · by_cases hs2 : s ≤ t₀ - 𝒟.τD / 2
      · exact hUav x hxUav s ⟨le_of_not_ge hs1, hs2⟩ hsS
      · have hdiff_pos : 0 < (t₀ + τ) - s := sub_pos.mpr hs.2
        have hφ_sh : φ ((t₀ + τ) - s) (φ s x) ∈ 𝒟.outerUnion := by
          rw [← h.1.add_apply, sub_add_cancel]; exact (ℳ.secSet_subset_outerUnion hpr_S).1
        have h1 := 𝒟.tauD_lt_of_flow_mem_outerUnion
          (ℳ.secSet_subset_outerUnion hsS).1 hφ_sh hdiff_pos.ne'
        rw [abs_of_pos hdiff_pos] at h1
        have := abs_lt.mp hτ_le4; linarith
  refine ⟨?_, ?_⟩
  · rw [BowenMarkovPartition.retMap_eq, firstRetMap_eq, ← BowenMarkovPartition.retTime_eq,
      hret_eq, hpr_eq]
    exact ⟨hxW0.2.2.2, hpr_rect⟩
  · rw [hret_eq, add_sub_cancel_left]
    exact lt_of_lt_of_le hτ_lt (min_le_left _ _)

/-- Local continuity of the backward first-return time and map on open Markov rectangles. -/
public lemma BowenMarkovPartition.exists_open_nhd_retMapBack
    (ℳ : BowenMarkovPartition 𝒟) {a b : Fin ℳ.count}
    {x₀ : M} (hx₀ : x₀ ∈ ℳ.openRect b) (hfx₀ : ℳ.retMapBack x₀ ∈ ℳ.openRect a)
    {Ua : Set M} (hUao : IsOpen Ua) (hfUa : ℳ.retMapBack x₀ ∈ Ua)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Ub : Set M, IsOpen Ub ∧ x₀ ∈ Ub ∧
      ∀ x ∈ Ub ∩ ℳ.openRect b,
        ℳ.retMapBack x ∈ Ua ∩ ℳ.openRect a ∧
          |ℳ.retTimeBack x - ℳ.retTimeBack x₀| < ε := by
  let t₀ := ℳ.retTimeBack x₀
  let ka := ℳ.diskOf a
  have hsp₀ := ℳ.retTimeBack_spec (ℳ.openRect_subset_secSet b hx₀)
  obtain ⟨Wa, hWao, hWaeq⟩ := ℳ.openRect_isOpen_in_disk a
  let Ωa := flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh (𝒟.chartIdx ka) (𝒟.center ka)
  have hfpa := flowBoxDomain_props P (𝒟.center_mem ka) (𝒟.chart_cover ka)
  have hΩao : IsOpen Ωa := isOpen_flowBoxDomain 𝒜 P.rBox P.ηBox P.BCh _ _
  have hp_src : 𝒟.center ka ∈ (𝒜.chart (𝒟.chartIdx ka)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover ka (Metric.mem_ball_self 𝒜.δAt_pos)))
  let δ := min ε (𝒟.τD / 4)
  have hδ_pos : 0 < δ := lt_min hε (by positivity [𝒟.τD_pos])
  let dc := diskCoord h 𝒜 P.rBox (𝒟.chartIdx ka) (𝒟.center ka)
  let td := timeToDisk h 𝒜 P.rBox (𝒟.chartIdx ka) (𝒟.center ka)
  let pr := projToDisk h 𝒜 P.rBox (𝒟.chartIdx ka) (𝒟.center ka)
  let W0 : Set M :=
    (Ωa ∩ (fun u ↦ ‖dc u‖) ⁻¹' Set.Iio (𝒟.rad ka)) ∩
    (Ωa ∩ (fun u ↦ |td u|) ⁻¹' Set.Iio δ) ∩ (Ωa ∩ pr ⁻¹' (Wa ∩ Ua))
  have hW0o : IsOpen W0 :=
    ((hfpa.2.1.norm.isOpen_inter_preimage hΩao isOpen_Iio).inter
      (hfpa.2.2.1.abs.isOpen_inter_preimage hΩao isOpen_Iio)).inter
      (hfpa.2.2.2.isOpen_inter_preimage hΩao (hWao.inter hUao))
  have hfM := ℳ.openRect_subset_mid a hfx₀
  have hfO : φ (-t₀) x₀ ∈ 𝒟.outerDisk ka ∩ Λ :=
    ⟨𝒟.midDisk_subset_outerDisk ka hfM.1, hfM.2⟩
  have hfW0 : φ (-t₀) x₀ ∈ W0 := by
    have hfΩ : φ (-t₀) x₀ ∈ Ωa := ball_subset_flowBoxDomain 𝒜 P.rBox_pos P.ηBox_le
      (𝒟.chart_cover ka)
      (by rw [← B.δProj_eq]; exact 𝒟.mem_ball_δProj_of_mem_outerDisk hfO.1)
    have hpr0 := projToDisk_flow_outerDisk 𝒟 hfO.1 (s := 0)
      (by rw [abs_zero]; positivity [P.rBox_pos])
    rw [h.1.zero_apply] at hpr0
    have hrad : ‖dc (φ (-t₀) x₀)‖ < 𝒟.rad ka := by
      obtain ⟨v, hv0, hvn, hv_eq⟩ := (mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem ka)
        hp_src).mp (midDisk_subset_halfOpen 𝒟 ka hfM.1)
      have hv_eq' : flowBox h 𝒜 (𝒟.chartIdx ka) (𝒟.center ka) v = φ (-t₀) x₀ := hv_eq
      have h0 := projToDisk_flow_flowBox P (𝒟.center_mem ka) (𝒟.chart_cover ka) hv0
        ((hvn.le.trans (half_le_self (𝒟.rad_pos ka).le)).trans (𝒟.rad_le_rBox_quarter ka))
        (s := 0) (by rw [abs_zero]; positivity [P.rBox_pos])
      rw [h.1.zero_apply, hv_eq'] at h0
      dsimp only [dc]; rw [h0.1]; linarith [𝒟.rad_pos ka]
    have hwa : φ (-t₀) x₀ ∈ Wa := (by rw [← hWaeq]; exact hfx₀ :
      φ (-t₀) x₀ ∈ Wa ∩ (𝒟.outerDisk ka ∩ Λ)).1
    exact ⟨⟨⟨hfΩ, hrad⟩, ⟨hfΩ, by
        simp only [Set.mem_preimage, Set.mem_Iio, td, hpr0.2.1, neg_zero, abs_zero]
        exact hδ_pos⟩⟩,
      ⟨hfΩ, by simp only [Set.mem_preimage, pr, hpr0.2.2]; exact ⟨hwa, hfUa⟩⟩⟩
  obtain ⟨Uav, hUavo, hx₀Uav, hUav⟩ := exists_nhds_avoid_closed_Icc h.1.contMDiff.continuous
    ℳ.isCompact_secSet.isClosed (x₀ := x₀) (a := -(t₀ - 𝒟.τD / 2)) (b := -𝒟.τD)
    fun s hs ↦ by
      have hms := hsp₀.2.2 (-s)
        ⟨by linarith [hs.2, 𝒟.τD_pos], by linarith [hs.1, 𝒟.τD_pos]⟩
      rwa [neg_neg] at hms
  refine ⟨((φ (-t₀)) ⁻¹' W0) ∩ Uav, (hW0o.preimage (φ (-t₀)).continuous).inter hUavo,
    ⟨hfW0, hx₀Uav⟩, fun x ⟨⟨hxW0, hxUav⟩, hxb⟩ ↦ ?_⟩
  have hfp := hfpa.1 (φ (-t₀) x) hxW0.1.1.1
  let τ := td (φ (-t₀) x)
  have hτ_lt : |τ| < δ := hxW0.1.2.2
  have hpr_eq : φ (-(t₀ - τ)) x = pr (φ (-t₀) x) := by
    rw [show -(t₀ - τ) = τ + -t₀ by ring, h.1.add_apply]; exact hfp.2.2.2
  have hprO : pr (φ (-t₀) x) ∈ 𝒟.outerDisk ka ∩ Λ := by
    refine ⟨(mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem ka) hp_src).mpr
      ⟨dc (φ (-t₀) x), hfp.1, le_of_lt hxW0.1.1.2, rfl⟩, ?_⟩
    rw [← hpr_eq]; exact h.mem_of_flow _ (ℳ.openRect_subset_mid b hxb).2
  have hpr_rect : pr (φ (-t₀) x) ∈ ℳ.openRect a := by
    rw [hWaeq]; exact ⟨hxW0.2.2.1, hprO⟩
  have hpr_S : φ (-(t₀ - τ)) x ∈ ℳ.secSet :=
    hpr_eq.symm ▸ ℳ.openRect_subset_secSet a hpr_rect
  have hτ_le4 : |τ| < 𝒟.τD / 4 := lt_of_lt_of_le hτ_lt (min_le_right _ _)
  have ht_pos : 0 < t₀ - τ := by
    have := abs_lt.mp hτ_le4; linarith [hsp₀.1.1, 𝒟.τD_pos]
  have hret_eq : ℳ.retTimeBack x = t₀ - τ := by
    refine eq_firstRetTimeBack_of_hit 𝒟 ℳ.isCompact_secSet ℳ.coreOpen_subset_secSet
      ℳ.secSet_subset_outerUnion (ℳ.openRect_subset_secSet b hxb) ht_pos hpr_S
      fun s hs hsS ↦ ?_
    by_cases hs1 : s ≤ 𝒟.τD
    · have := 𝒟.tauD_lt_of_flow_mem_outerUnion
        (ℳ.secSet_subset_outerUnion (ℳ.openRect_subset_secSet b hxb)).1
        (ℳ.secSet_subset_outerUnion hsS).1 (neg_ne_zero.mpr hs.1.ne')
      rw [abs_neg, abs_of_pos hs.1] at this; linarith
    · by_cases hs2 : s ≤ t₀ - 𝒟.τD / 2
      · exact hUav x hxUav (-s) ⟨by linarith, by linarith⟩ hsS
      · have hdiff_pos : 0 < (t₀ - τ) - s := sub_pos.mpr hs.2
        have hφ_sh : φ (-((t₀ - τ) - s)) (φ (-s) x) ∈ 𝒟.outerUnion := by
          rw [← h.1.add_apply, show -((t₀ - τ) - s) + -s = -(t₀ - τ) by ring]
          exact (ℳ.secSet_subset_outerUnion hpr_S).1
        have h1 := 𝒟.tauD_lt_of_flow_mem_outerUnion
          (ℳ.secSet_subset_outerUnion hsS).1 hφ_sh (neg_ne_zero.mpr hdiff_pos.ne')
        rw [abs_neg, abs_of_pos hdiff_pos] at h1
        have := abs_lt.mp hτ_le4; linarith
  refine ⟨?_, ?_⟩
  · rw [BowenMarkovPartition.retMapBack_eq, firstRetMapBack_eq,
      ← BowenMarkovPartition.retTimeBack_eq, hret_eq, hpr_eq]
    exact ⟨hxW0.2.2.2, hpr_rect⟩
  · rw [hret_eq, sub_sub_cancel_left, abs_neg]
    exact lt_of_lt_of_le hτ_lt (min_le_left _ _)

/-- Every nonempty relatively open subset of `ℳ.openRect a` contains a point whose entire flow
orbit avoids `ℳ.badSet`. -/
public lemma BowenMarkovPartition.exists_core_mem_of_open_in_openRect
    (ℳ : BowenMarkovPartition 𝒟) {a : Fin ℳ.count} {W : Set M} (hWo : IsOpen W)
    (hne : (W ∩ ℳ.openRect a).Nonempty) :
    ∃ z ∈ W ∩ ℳ.openRect a, ∀ t : ℝ, φ t z ∉ ℳ.badSet := by
  let k := ℳ.diskOf a
  obtain ⟨Wa, hWao, hWaeq⟩ := ℳ.openRect_isOpen_in_disk a
  let ε := 𝒟.τD / 40
  have hε_pos : 0 < ε := by positivity [𝒟.τD_pos]
  have hε_le : ε ≤ P.rBox / (4 * max P.BCh 1 * max P.BCh 1) := by
    have h1 := 𝒟.α_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [ε]; linarith [𝒟.τD_le, 𝒟.τD_pos]
  have hrad_le : 𝒟.rad k / 2 ≤ P.rBox / (4 * max P.BCh 1) :=
    (half_le_self (𝒟.rad_pos k).le).trans (𝒟.rad_le_rBox k)
  obtain ⟨Wt, hWto, hWteq⟩ :=
    isOpen_flowTube_in_Lambda P (𝒟.center_mem k) (𝒟.chart_cover k) hrad_le hε_le
      (hWo.inter hWao)
  have hp_src : 𝒟.center k ∈ (𝒜.chart (𝒟.chartIdx k)).source :=
    𝒜.midSet_sub_source _ (𝒜.innerSet_sub_midSet _
      (𝒟.chart_cover k (Metric.mem_ball_self 𝒜.δAt_pos)))
  have hsub_eq :
      (W ∩ Wa) ∩ transDiskOpen h 𝒜 (𝒟.chartIdx k) (𝒟.center k) (𝒟.rad k / 2) ∩
        Λ = W ∩ ℳ.openRect a := by
    ext u; constructor
    · rintro ⟨⟨⟨huW, huWa⟩, huH⟩, huΛ⟩
      refine ⟨huW, ?_⟩
      rw [hWaeq]
      obtain ⟨v, hv0, hvn, rfl⟩ :=
        (mem_transDiskOpen_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mp huH
      have huO : flowBox h 𝒜 (𝒟.chartIdx k) (𝒟.center k) v ∈ 𝒟.outerDisk k :=
        (mem_transDisk_iff_flowBox h 𝒜 (𝒟.center_mem k) hp_src).mpr
          ⟨v, hv0, hvn.le.trans (half_le_self (𝒟.rad_pos k).le), rfl⟩
      exact ⟨huWa, huO, huΛ⟩
    · rintro ⟨huW, hua⟩
      have huWa : u ∈ Wa :=
        (by rw [← hWaeq]; exact hua : u ∈ Wa ∩ (𝒟.outerDisk k ∩ Λ)).1
      have huM := ℳ.openRect_subset_mid a hua
      exact ⟨⟨⟨huW, huWa⟩, midDisk_subset_halfOpen 𝒟 k huM.1⟩, huM.2⟩
  rw [hsub_eq] at hWteq
  obtain ⟨y₀, hy₀W, hy₀a⟩ := hne
  have hy₀_mem : y₀ ∈ Wt ∩ Λ := by
    rw [← hWteq]
    exact Set.mem_iUnion₂.mpr
      ⟨0, ⟨by linarith, hε_pos⟩, y₀, ⟨hy₀W, hy₀a⟩, h.1.zero_apply y₀⟩
  have hWt_sub : IsOpen ((Subtype.val : Λ → M) ⁻¹' Wt) := hWto.preimage continuous_subtype_val
  have hne_sub : ((Subtype.val : Λ → M) ⁻¹' Wt).Nonempty :=
    ⟨⟨y₀, hy₀_mem.2⟩, hy₀_mem.1⟩
  obtain ⟨⟨p, hpΛ⟩, hpWt, hpCore⟩ :=
    ℳ.dense_full_orbit_core.inter_open_nonempty _ hWt_sub hne_sub
  have hp_tube :
      p ∈ ⋃ s ∈ Set.Ioo (-ε) ε, (fun y ↦ φ s y) '' (W ∩ ℳ.openRect a) := by
    rw [hWteq]; exact ⟨hpWt, hpΛ⟩
  obtain ⟨s, _, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hp_tube
  refine ⟨z, hz, fun t ↦ ?_⟩
  have heq : φ t z = φ (t - s) (φ s z) := by rw [← h.1.add_apply, sub_add_cancel]
  rw [heq]; exact hpCore (t - s)

/-- Helper: every iterate `ℳ.retMap^[j] z` of a core point `z ∈ ℳ.secSet` lies in
`ℳ.openUnion`. -/
private lemma retMap_iterate_mem_openUnion_of_core
    (ℳ : BowenMarkovPartition 𝒟) {z : M} (hzS : z ∈ ℳ.secSet)
    (hcore : ∀ t : ℝ, φ t z ∉ ℳ.badSet) :
    ∀ j : ℕ, ℳ.retMap^[j] z ∈ ℳ.openUnion ∧ ∃ T : ℝ, ℳ.retMap^[j] z = φ T z := by
  intro j
  induction j with
  | zero =>
    refine ⟨?_, 0, (h.1.zero_apply z).symm⟩
    rw [← ℳ.secSet_diff_badSet, Function.iterate_zero_apply]
    exact ⟨hzS, by simpa only [h.1.zero_apply] using hcore 0⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hj_ou, T, hT⟩ := ih
    have hj_S : ℳ.retMap^[j] z ∈ ℳ.secSet := (ℳ.secSet_diff_badSet ▸ hj_ou).1
    have hsp := ℳ.retTime_spec hj_S
    have hT' : ℳ.retMap (ℳ.retMap^[j] z) = φ (ℳ.retTime (ℳ.retMap^[j] z) + T) z := by
      rw [BowenMarkovPartition.retMap_eq, firstRetMap_eq, ← BowenMarkovPartition.retTime_eq,
        hT, ← h.1.add_apply]
    refine ⟨?_, ℳ.retTime (ℳ.retMap^[j] z) + T, hT'⟩
    rw [← ℳ.secSet_diff_badSet]
    exact ⟨hsp.2.1, hT' ▸ hcore _⟩

/-- Every admissible finite word `c : Fin (n + 1) → Fin ℳ.count` has a nonempty relatively open
cylinder in `ℳ.openRect (c 0)`. -/
public theorem BowenMarkovPartition.exists_open_finite_word_cylinder
    (ℳ : BowenMarkovPartition 𝒟) {n : ℕ} (c : Fin (n + 1) → Fin ℳ.count)
    (hc : ∀ i : Fin n, ℳ.trans (c i.castSucc) (c i.succ)) :
    ∃ W : Set M, IsOpen W ∧
      (W ∩ ℳ.openRect (c 0)).Nonempty ∧
      ∀ x ∈ W ∩ ℳ.openRect (c 0),
        ∀ i : Fin (n + 1), ℳ.retMap^[i.1] x ∈ ℳ.openRect (c i) := by
  induction n with
  | zero =>
    refine ⟨Set.univ, isOpen_univ, ?_, fun x hx i ↦ ?_⟩
    · simpa only [Set.univ_inter] using ℳ.openRect_nonempty (c 0)
    · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi0; exact hx.2
  | succ n ih =>
    let c' : Fin (n + 1) → Fin ℳ.count := fun i ↦ c i.succ
    have hc' : ∀ i : Fin n, ℳ.trans (c' i.castSucc) (c' i.succ) := fun i ↦ hc i.succ
    obtain ⟨W', hW'o, ⟨y₁, hy₁W', hy₁_rect⟩, hW'cyl⟩ := ih c' hc'
    obtain ⟨x₀, hx₀_rect, hy₀_rect⟩ := (ℳ.trans_iff (c 0) (c 1)).mp (hc 0)
    let y₀ := ℳ.retMap x₀
    have hy₀_back : ℳ.retMapBack y₀ = x₀ :=
      ℳ.retMapBack_retMap (ℳ.openRect_subset_secSet _ hx₀_rect)
    obtain ⟨W₀, hW₀o, hy₀W₀, hW₀back⟩ := ℳ.exists_open_nhd_retMapBack hy₀_rect
      (hy₀_back.symm ▸ hx₀_rect) isOpen_univ trivial one_pos
    let k1 := ℳ.diskOf (c 1)
    let br := flowBracket P (𝒟.chartIdx k1) (𝒟.center k1)
    let v := br y₁ y₀
    have hv_rect : v ∈ ℳ.openRect (c 1) :=
      ℳ.openRect_bracket_closed (c 1) y₁ hy₁_rect y₀ hy₀_rect
    have hy₀O := ℳ.openRect_subset_outerDisk (c 1) hy₀_rect
    have hy₁O := ℳ.openRect_subset_outerDisk (c 1) hy₁_rect
    have hvO := ℳ.openRect_subset_outerDisk (c 1) hv_rect
    let D1 := ↥(𝒟.outerDisk k1 ∩ Λ)
    have hu_v : br v y₁ = y₁ := by
      calc br (br y₁ y₀) y₁ = br y₁ y₁ :=
            B.flowBracket_left (𝒟.center_mem k1) (𝒟.chart_cover k1) hy₁O.2 hy₀O.2 hy₁O.2
              (𝒟.dist_center_le_ρBrInner hy₁O.1) (𝒟.dist_center_le_ρBrInner hy₀O.1)
              (𝒟.dist_center_le_ρBrInner hy₁O.1)
        _ = y₁ :=
            B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k1) (𝒟.chart_cover k1) hy₁O.2
              (𝒟.outerDisk_subset_rBox k1 hy₁O.1) (𝒟.dist_center_le_ρBr hy₁O.1)
    have hw_v : br y₀ v = y₀ := by
      calc br y₀ (br y₁ y₀) = br y₀ y₀ :=
            B.flowBracket_right (𝒟.center_mem k1) (𝒟.chart_cover k1) hy₀O.2 hy₁O.2
              hy₀O.2 (𝒟.dist_center_le_ρBrInner hy₀O.1)
              (𝒟.dist_center_le_ρBrInner hy₁O.1) (𝒟.dist_center_le_ρBrInner hy₀O.1)
        _ = y₀ :=
            B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k1) (𝒟.chart_cover k1) hy₀O.2
              (𝒟.outerDisk_subset_rBox k1 hy₀O.1) (𝒟.dist_center_le_ρBr hy₀O.1)
    let N : Set D1 :=
      ((fun z : D1 ↦ br z.1 y₁) ⁻¹' W') ∩ ((fun z : D1 ↦ br y₀ z.1) ⁻¹' W₀)
    have hNo : IsOpen N :=
      (hW'o.preimage (continuous_br_left 𝒟 k1 hy₁O)).inter
        (hW₀o.preimage (continuous_br_right 𝒟 k1 hy₀O))
    obtain ⟨WN, hWNo, hWN_pre⟩ := isOpen_induced_iff.mp hNo
    have hv_WN : v ∈ WN := by
      have hvN : (⟨v, hvO⟩ : D1) ∈ N :=
        ⟨by change br v y₁ ∈ W'; rw [hu_v]; exact hy₁W',
         by change br y₀ v ∈ W₀; rw [hw_v]; exact hy₀W₀⟩
      have : (⟨v, hvO⟩ : D1) ∈ (Subtype.val : D1 → M) ⁻¹' WN := by
        rw [hWN_pre]; exact hvN
      exact this
    obtain ⟨z, ⟨hzWN, hz_rect⟩, hz_core⟩ :=
      ℳ.exists_core_mem_of_open_in_openRect hWNo ⟨v, hv_WN, hv_rect⟩
    have hzO := ℳ.openRect_subset_outerDisk (c 1) hz_rect
    have hzN : (⟨z, hzO⟩ : D1) ∈ N := by rw [← hWN_pre]; exact hzWN
    let u := br z y₁
    let w := br y₀ z
    have hu_rect : u ∈ ℳ.openRect (c 1) :=
      ℳ.openRect_bracket_closed (c 1) z hz_rect y₁ hy₁_rect
    have hw_rect : w ∈ ℳ.openRect (c 1) :=
      ℳ.openRect_bracket_closed (c 1) y₀ hy₀_rect z hz_rect
    have hu_W' : u ∈ W' ∩ ℳ.openRect (c 1) := ⟨hzN.1, hu_rect⟩
    have hw_W₀ : w ∈ W₀ ∩ ℳ.openRect (c 1) := ⟨hzN.2, hw_rect⟩
    have hu_z : br u z = z := by
      calc br (br z y₁) z = br z z :=
            B.flowBracket_left (𝒟.center_mem k1) (𝒟.chart_cover k1) hzO.2 hy₁O.2 hzO.2
              (𝒟.dist_center_le_ρBrInner hzO.1) (𝒟.dist_center_le_ρBrInner hy₁O.1)
              (𝒟.dist_center_le_ρBrInner hzO.1)
        _ = z :=
            B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k1) (𝒟.chart_cover k1) hzO.2
              (𝒟.outerDisk_subset_rBox k1 hzO.1) (𝒟.dist_center_le_ρBr hzO.1)
    have hz_w : br z w = z := by
      calc br z (br y₀ z) = br z z :=
            B.flowBracket_right (𝒟.center_mem k1) (𝒟.chart_cover k1) hzO.2 hy₀O.2 hzO.2
              (𝒟.dist_center_le_ρBrInner hzO.1) (𝒟.dist_center_le_ρBrInner hy₀O.1)
              (𝒟.dist_center_le_ρBrInner hzO.1)
        _ = z :=
            B.flowBracket_self_of_mem_transDisk (𝒟.center_mem k1) (𝒟.chart_cover k1) hzO.2
              (𝒟.outerDisk_subset_rBox k1 hzO.1) (𝒟.dist_center_le_ρBr hzO.1)
    have hback_w : ℳ.retMapBack w ∈ ℳ.openRect (c 0) := (hW₀back w hw_W₀).1.2
    have hback_z_ou : ℳ.retMapBack z ∈ ℳ.openUnion := by
      rw [← ℳ.secSet_diff_badSet]
      have hsp := ℳ.retTimeBack_spec (ℳ.openRect_subset_secSet (c 1) hz_rect)
      exact ⟨hsp.2.1, hz_core (-ℳ.retTimeBack z)⟩
    have hx_rect : ℳ.retMapBack z ∈ ℳ.openRect (c 0) :=
      (ℳ.backward_markov_open (c 0) (c 1) w hw_rect hback_w z hz_rect hz_w).2.1 hback_z_ou
    have hfwd_z : ∀ j : Fin (n + 1),
        ℳ.retMap^[j.1] z ∈ ℳ.openRect (c j.succ) ∧
        flowBracket P (𝒟.chartIdx (ℳ.diskOf (c j.succ))) (𝒟.center (ℳ.diskOf (c j.succ)))
          (ℳ.retMap^[j.1] u) (ℳ.retMap^[j.1] z) = ℳ.retMap^[j.1] z := by
      intro ⟨j, hj⟩
      induction j with
      | zero => exact ⟨hz_rect, hu_z⟩
      | succ j ihj =>
        obtain ⟨hzj, hbrj⟩ := ihj (Nat.lt_of_succ_lt hj)
        have huj : ℳ.retMap^[j] u ∈ ℳ.openRect (c ⟨j + 1, by omega⟩) :=
          hW'cyl u hu_W' ⟨j, Nat.lt_of_succ_lt hj⟩
        have huj1 : ℳ.retMap (ℳ.retMap^[j] u) ∈ ℳ.openRect (c ⟨j + 2, by omega⟩) := by
          rw [← Function.iterate_succ_apply' ℳ.retMap j u]
          exact hW'cyl u hu_W' ⟨j + 1, hj⟩
        have hm := ℳ.forward_markov_open (c ⟨j + 1, by omega⟩) (c ⟨j + 2, by omega⟩)
          (ℳ.retMap^[j] u) huj huj1 (ℳ.retMap^[j] z) hzj hbrj
        have hzj1_ou : ℳ.retMap (ℳ.retMap^[j] z) ∈ ℳ.openUnion := by
          rw [← Function.iterate_succ_apply' ℳ.retMap j z]
          exact (retMap_iterate_mem_openUnion_of_core ℳ
            (ℳ.openRect_subset_secSet (c 1) hz_rect) hz_core (j + 1)).1
        have hret_u : ℳ.retMap^[j + 1] u = ℳ.retMap (ℳ.retMap^[j] u) :=
          Function.iterate_succ_apply' ℳ.retMap j u
        have hret_z : ℳ.retMap^[j + 1] z = ℳ.retMap (ℳ.retMap^[j] z) :=
          Function.iterate_succ_apply' ℳ.retMap j z
        refine ⟨?_, ?_⟩
        · dsimp only; rw [hret_z]; exact hm.2.1 hzj1_ou
        · dsimp only; rw [hret_u, hret_z]; exact hm.2.2
    have hex_tail : ∀ k : ℕ, (hk : k ≤ n) →
        ∃ Wk : Set M, IsOpen Wk ∧ ℳ.retMap^[n - k] z ∈ Wk ∧
          ∀ y ∈ Wk ∩ ℳ.openRect (c ⟨n - k + 1, by omega⟩),
            ∀ r : ℕ, (hr : r ≤ k) →
              ℳ.retMap^[r] y ∈ ℳ.openRect (c ⟨n - k + r + 1, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨Set.univ, isOpen_univ, trivial, fun y hy r hr ↦ ?_⟩
        obtain rfl : r = 0 := Nat.le_zero.mp hr
        rw [Function.iterate_zero_apply]
        simpa only [Nat.add_zero] using hy.2
      | succ k ihk =>
        intro hk
        obtain ⟨Wk, hWko, hz_Wk, hWk⟩ := ihk (Nat.le_of_succ_le hk)
        have hidx : (n - (k + 1)).succ = n - k := by omega
        have hz_cur : ℳ.retMap^[n - (k + 1)] z ∈
            ℳ.openRect (c ⟨n - (k + 1) + 1, by omega⟩) :=
          (hfwd_z ⟨n - (k + 1), by omega⟩).1
        have hz_next : ℳ.retMap (ℳ.retMap^[n - (k + 1)] z) ∈
            ℳ.openRect (c ⟨n - k + 1, by omega⟩) := by
          rw [← Function.iterate_succ_apply' ℳ.retMap (n - (k + 1)) z, hidx]
          exact (hfwd_z ⟨n - k, by omega⟩).1
        have hz_next_Wk : ℳ.retMap (ℳ.retMap^[n - (k + 1)] z) ∈ Wk := by
          rw [← Function.iterate_succ_apply' ℳ.retMap (n - (k + 1)) z, hidx]
          exact hz_Wk
        obtain ⟨U, hUo, hzU, hU⟩ :=
          ℳ.exists_open_nhd_retMap hz_cur hz_next hWko hz_next_Wk one_pos
        refine ⟨U, hUo, hzU, fun y hy r hr ↦ ?_⟩
        cases r with
        | zero =>
          rw [Function.iterate_zero_apply]
          simpa only [Nat.add_zero] using hy.2
        | succ r =>
          have h1 := hWk (ℳ.retMap y) (hU y hy).1 r (Nat.le_of_succ_le_succ hr)
          have hnum : n - k + r + 1 = n - (k + 1) + (r + 1) + 1 := by omega
          have hfin : (⟨n - k + r + 1, by omega⟩ : Fin (n + 2)) =
              ⟨n - (k + 1) + (r + 1) + 1, by omega⟩ := Fin.ext hnum
          rw [Function.iterate_succ_apply, ← hfin]; exact h1
    obtain ⟨Wz, hWzo, hzWz, hWz⟩ := hex_tail n le_rfl
    simp only [Nat.sub_self, Function.iterate_zero_apply, Nat.zero_add] at hzWz hWz
    let x := ℳ.retMapBack z
    have hfx : ℳ.retMap x = z := ℳ.retMap_retMapBack (ℳ.openRect_subset_secSet (c 1) hz_rect)
    obtain ⟨Wx, hWxo, hxWx, hWx⟩ :=
      ℳ.exists_open_nhd_retMap hx_rect (hfx.symm ▸ hz_rect) hWzo (hfx.symm ▸ hzWz) one_pos
    refine ⟨Wx, hWxo, ⟨x, hxWx, hx_rect⟩, fun y hy i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => exact hy.2
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact hWz (ℳ.retMap y) (hWx y hy).1 j (by omega)

end PartitionExistenceAndCylinders

end Dynamics
