module

public import PaperLib.Topology.Hyperspace.Chabauty
public import PaperLib.Topology.Hyperspace.CompactLimits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import PaperLib.Topology.Metrizable.HilbertCube

/-!
# Nonempty Chabauty–Fell Hyperspace, Polish Structure, Kuratowski Limits, and Hausdorff Bridges

This module develops the **nonempty Chabauty–Fell hyperspace** `NonemptyChabautyCloseds Y`
($\mathcal{F}'(Y) = \{F \in 2^Y \mid F \neq \emptyset\}$) of nonempty closed subsets of a
topological space `Y`, equipped with the subspace topology inherited from
`TopologicalSpace.ChabautyCloseds Y`:

1. **Carrier, order, and canonical embeddings**: defines
   `TopologicalSpace.NonemptyChabautyCloseds Y` with `SetLike`, `Coe` into `ChabautyCloseds Y`,
   binary join `SemilatticeSup`, conditional top and nonempty-join structure (`OrderTop`, `SupSet`,
   `ConditionallyCompletePartialOrderSup` under `[Nonempty Y]`, together with a proof that no
   `CompleteSemilatticeSup` compatible with inclusion exists on nontrivial $T_1$ spaces because
   `sSup ∅` would be a bottom element), and canonical constructors `ofClosed`, `singleton`, and
   `ofNonemptyCompacts` (with `OrderEmbedding` and `Coe`).
2. **Open embedding, local compactness, Polishness, and Borel structure**: proves that
   `toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y` is an open embedding onto
   `chabautyHit Set.univ` (and a closed embedding when `[CompactSpace Y]`), deduces `T2Space`,
   `LocallyCompactSpace`, `SecondCountableTopology`, `MetrizableSpace`, `PolishSpace` (under
   `[LocallyCompactSpace Y] [R1Space Y] [SecondCountableTopology Y]`), `BorelSpace` (hence
   `StandardBorelSpace`), closedness of inclusion, continuity of binary union (`ContinuousSup`),
   and continuity of `singleton` and `ofNonemptyCompacts` under `[T2Space Y]`.
3. **Kuratowski sequential convergence characterization**: proves
   `TopologicalSpace.seqSetLimsup_subset_iff_forall_isCompact_disjoint` and
   `TopologicalSpace.subset_seqSetLiminf_iff_forall_isOpen_inter_nonempty`, yielding
   `NonemptyChabautyCloseds.tendsto_iff_seqSetLiminf_and_seqSetLimsup` and
   `NonemptyChabautyCloseds.tendsto_iff_seqSetLiminf_eq_and_seqSetLimsup_eq` over locally compact
   spaces (in particular locally compact Hausdorff spaces).
4. **Hausdorff distance bridges**: proves `subset_seqSetLiminf_of_tendsto_hausdorffEDist_zero`,
   `subset_seqSetLiminf_of_tendsto_hausdorffDist_zero` (via `Metric.infDist` and finite
   `hausdorffEDist` guards), `NonemptyChabautyCloseds.tendsto_of_tendsto_hausdorffEDist_zero`,
   `NonemptyChabautyCloseds.tendsto_of_tendsto_hausdorffDist_zero`, and the unguarded
   `NonemptyCompacts` corollary `tendsto_ofNonemptyCompacts_of_tendsto_hausdorffDist_zero`.
5. **Concrete examples on `ℝ` and `ℂ`**: exhibits nontriviality, Polishness, standard Borel
   structure, and non-compactness on `ℝ` (and Polishness/nontriviality on `ℂ`), the escaping-point
   sequence `{0, n} → {0}` in `NonemptyChabautyCloseds ℝ` with `hausdorffDist {0, n} {0} = n → ∞`,
   an alternating example with `seqSetLimsup = F` failing Chabauty convergence, and a `{0}` vs
   `Set.univ` example demonstrating sharpness of the `hausdorffEDist ≠ ⊤` guard.

## Main declarations

* `TopologicalSpace.NonemptyChabautyCloseds`, `TopologicalSpace.NonemptyChabautyCloseds.ofClosed`,
  `TopologicalSpace.NonemptyChabautyCloseds.singleton`,
  `TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompacts`,
  `TopologicalSpace.NonemptyChabautyCloseds.ofNonemptyCompactsOrderEmbedding`,
  `TopologicalSpace.NonemptyChabautyCloseds.toChabautyClosedsOrderEmbedding`,
  `TopologicalSpace.NonemptyChabautyCloseds.isLUB_sSup_of_nonempty`,
  `TopologicalSpace.NonemptyChabautyCloseds.not_completeSemilatticeSup`
* `TopologicalSpace.NonemptyChabautyCloseds.isOpenEmbedding_toChabautyCloseds`,
  `TopologicalSpace.NonemptyChabautyCloseds.tendsto_nhds_iff`,
  `TopologicalSpace.NonemptyChabautyCloseds.instT2Space`,
  `TopologicalSpace.NonemptyChabautyCloseds.instLocallyCompactSpace`,
  `TopologicalSpace.NonemptyChabautyCloseds.instSecondCountableTopology`,
  `TopologicalSpace.NonemptyChabautyCloseds.instMetrizableSpace`,
  `TopologicalSpace.NonemptyChabautyCloseds.instPolishSpace`,
  `TopologicalSpace.NonemptyChabautyCloseds.instBorelSpace`,
  `TopologicalSpace.NonemptyChabautyCloseds.continuous_singleton`,
  `TopologicalSpace.NonemptyChabautyCloseds.continuous_ofNonemptyCompacts`,
  `TopologicalSpace.NonemptyChabautyCloseds.homeomorphNonemptyCompacts`
* `TopologicalSpace.subset_seqSetLiminf_iff_forall_isOpen_inter_nonempty`,
  `TopologicalSpace.seqSetLimsup_subset_iff_forall_isCompact_disjoint`,
  `TopologicalSpace.NonemptyChabautyCloseds.tendsto_iff_seqSetLiminf_and_seqSetLimsup`,
  `TopologicalSpace.NonemptyChabautyCloseds.tendsto_iff_seqSetLiminf_eq_and_seqSetLimsup_eq`
* `TopologicalSpace.closure_subset_seqSetLiminf_of_tendsto_hausdorffEDist_zero`,
  `TopologicalSpace.closure_subset_seqSetLiminf_of_tendsto_hausdorffDist_zero`,
  `TopologicalSpace.NonemptyChabautyCloseds.tendsto_of_tendsto_hausdorffEDist_zero`,
  `TopologicalSpace.NonemptyChabautyCloseds.tendsto_of_tendsto_hausdorffDist_zero`,
  `NonemptyChabautyCloseds.tendsto_ofNonemptyCompacts_of_tendsto_hausdorffDist_zero`
* `TopologicalSpace.NonemptyChabautyCloseds.zeroNatPair`,
  `TopologicalSpace.NonemptyChabautyCloseds.tendsto_zeroNatPair_and_tendsto_hausdorffDist_atTop`,
  `TopologicalSpace.NonemptyChabautyCloseds.evenPairOddZero`,
  `TopologicalSpace.NonemptyChabautyCloseds.not_tendsto_evenPairOddZero`,
  `TopologicalSpace.NonemptyChabautyCloseds.not_tendsto_singleton_zero_top_real`,
  `TopologicalSpace.NonemptyChabautyCloseds.not_compactSpace_real`,
  `TopologicalSpace.NonemptyChabautyCloseds.polishSpace_complex`
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TopologicalSpace

/-! ### Part 1: Kuratowski Sequential Limit Criteria and Hausdorff Distance Bridges -/

section KuratowskiSequentialCriteria
variable {Y : Type*} [TopologicalSpace Y]

/-- A subset `F` lies in the Kuratowski sequential lower limit `seqSetLiminf S` if and only if
every open set `U` meeting `F` meets `S n` for all sufficiently large `n`. -/
theorem subset_seqSetLiminf_iff_forall_isOpen_inter_nonempty {S : ℕ → Set Y} {F : Set Y} :
    F ⊆ seqSetLiminf S ↔
      ∀ U : Set Y, IsOpen U → (F ∩ U).Nonempty → ∀ᶠ n in atTop, (U ∩ S n).Nonempty := by
  constructor
  · intro hsub U hU ⟨y, hyF, hyU⟩
    exact (mem_seqSetLiminf_iff_isOpen.mp (hsub hyF)) U hU hyU
  · intro hhit y hyF
    rw [mem_seqSetLiminf_iff_isOpen]
    intro U hU hyU
    exact hhit U hU ⟨y, hyF, hyU⟩

/-- If `seqSetLimsup S ⊆ F`, then every compact subset `K` disjoint from `F` is eventually disjoint
from `S n`. No local compactness or separation assumption on `Y` is needed for this direction. -/
theorem forall_isCompact_disjoint_of_seqSetLimsup_subset {S : ℕ → Set Y} {F : Set Y}
    (hsub : seqSetLimsup S ⊆ F) :
    ∀ K : Set Y, IsCompact K → Disjoint F K → ∀ᶠ n in atTop, Disjoint (S n) K := by
  intro K hK hFK
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ n in atTop, (S n ∩ K).Nonempty := by
    simpa only [Set.not_disjoint_iff_nonempty_inter] using hnot
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  obtain ⟨y₀, _⟩ := hn₀
  classical
  let T : Set ℕ := {n | (S n ∩ K).Nonempty}
  let x : ℕ → Y := fun n ↦
    if h : (S n ∩ K).Nonempty then h.some else y₀
  have hx_spec : ∀ {n : ℕ}, n ∈ T → x n ∈ S n ∩ K := fun {n} hn ↦ by
    have hn' : (S n ∩ K).Nonempty := hn
    simpa [x, hn'] using hn'.some_mem
  let l : Filter ℕ := atTop ⊓ 𝓟 T
  have hl_neBot : l.NeBot := frequently_mem_iff_neBot.mp hfreq
  have hl_freq : ∃ᶠ n in l, x n ∈ K := by
    have hev : ∀ᶠ n in l, x n ∈ K :=
      Filter.mem_of_superset (mem_inf_of_right (mem_principal_self T)) fun _ hn ↦ (hx_spec hn).2
    exact hev.frequently
  obtain ⟨y, hyK, hyCl⟩ := hK.exists_mapClusterPt_of_frequently hl_freq
  have hyLimsup : y ∈ seqSetLimsup S := by
    rw [mem_seqSetLimsup_iff]
    intro U hU
    have hfreqU : ∃ᶠ n in l, x n ∈ U :=
      (mapClusterPt_iff_frequently.mp hyCl) U hU
    have hfreq_inf : ∃ᶠ n in atTop, n ∈ T ∧ x n ∈ U := by
      simpa [l, frequently_inf_principal] using hfreqU
    refine hfreq_inf.mono fun n ⟨hnT, hxU⟩ ↦ ?_
    exact ⟨x n, hxU, (hx_spec hnT).1⟩
  exact Disjoint.notMem_of_mem_left hFK (hsub hyLimsup) hyK

/-- In a locally compact space `Y` (in particular whenever `[LocallyCompactSpace Y] [T2Space Y]`),
if a closed set `F` is eventually disjoint from `S n` on every compact set `K` disjoint from `F`,
then `seqSetLimsup S ⊆ F`. -/
theorem seqSetLimsup_subset_of_forall_isCompact_disjoint [LocallyCompactSpace Y]
    {S : ℕ → Set Y} {F : Set Y} (hF : IsClosed F)
    (hmiss : ∀ K : Set Y, IsCompact K → Disjoint F K → ∀ᶠ n in atTop, Disjoint (S n) K) :
    seqSetLimsup S ⊆ F := by
  intro y hy
  by_contra hyF
  obtain ⟨K, hK, hyInt, hKF⟩ := exists_compact_subset hF.isOpen_compl hyF
  have hEv : ∀ᶠ n in atTop, Disjoint (S n) K :=
    hmiss K hK (disjoint_compl_right.mono_right hKF)
  have hFreq : ∃ᶠ n in atTop, (interior K ∩ S n).Nonempty :=
    (mem_seqSetLimsup_iff.mp hy) (interior K) (isOpen_interior.mem_nhds hyInt)
  obtain ⟨n, ⟨z, hzInt, hzS⟩, hDisj⟩ := (hFreq.and_eventually hEv).exists
  exact Disjoint.notMem_of_mem_left hDisj hzS (interior_subset hzInt)

/-- **Kuratowski upper-limit characterization via compact miss sets**: in a locally compact space
`Y` (in particular whenever `[LocallyCompactSpace Y] [T2Space Y]`), a closed set `F` contains
`seqSetLimsup S` if and only if every compact set disjoint from `F` is eventually disjoint from
`S n`. -/
theorem seqSetLimsup_subset_iff_forall_isCompact_disjoint [LocallyCompactSpace Y]
    {S : ℕ → Set Y} {F : Set Y} (hF : IsClosed F) :
    seqSetLimsup S ⊆ F ↔
      ∀ K : Set Y, IsCompact K → Disjoint F K → ∀ᶠ n in atTop, Disjoint (S n) K :=
  ⟨forall_isCompact_disjoint_of_seqSetLimsup_subset,
    seqSetLimsup_subset_of_forall_isCompact_disjoint hF⟩

end KuratowskiSequentialCriteria

section HausdorffLiminfBridges

/-- In any pseudo-emetric space, if `Metric.hausdorffEDist (A n) B → 0`, then `closure B` is
contained in the Kuratowski lower limit `seqSetLiminf A`. -/
theorem closure_subset_seqSetLiminf_of_tendsto_hausdorffEDist_zero {Y : Type*}
    [PseudoEMetricSpace Y] {A : ℕ → Set Y} {B : Set Y}
    (hlim : Tendsto (fun n ↦ Metric.hausdorffEDist (A n) B) atTop (𝓝 0)) :
    closure B ⊆ seqSetLiminf A := by
  intro x hx
  rw [mem_seqSetLiminf_iff_isOpen]
  intro U hU hxU
  obtain ⟨y, hyU, hyB⟩ := mem_closure_iff.mp hx U hU hxU
  obtain ⟨ε, hεpos, hball⟩ := EMetric.isOpen_iff.mp hU y hyU
  filter_upwards [(tendsto_order.mp hlim).2 ε hεpos] with n hn
  rw [Metric.hausdorffEDist_comm] at hn
  obtain ⟨z, hzA, hyz⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hyB hn
  exact ⟨z, hball (by simpa [edist_comm] using hyz), hzA⟩

/-- In any pseudo-emetric space, if `Metric.hausdorffEDist (A n) B → 0`, then
`B ⊆ seqSetLiminf A`. -/
theorem subset_seqSetLiminf_of_tendsto_hausdorffEDist_zero {Y : Type*}
    [PseudoEMetricSpace Y] {A : ℕ → Set Y} {B : Set Y}
    (hlim : Tendsto (fun n ↦ Metric.hausdorffEDist (A n) B) atTop (𝓝 0)) :
    B ⊆ seqSetLiminf A :=
  subset_closure.trans (closure_subset_seqSetLiminf_of_tendsto_hausdorffEDist_zero hlim)

/-- In any pseudo-metric space, if `Metric.hausdorffDist (A n) B → 0` and eventually
`Metric.hausdorffEDist (A n) B ≠ ⊤` (guarding against `ENNReal.toReal ⊤ = 0`), then
`closure B ⊆ seqSetLiminf A`. -/
theorem closure_subset_seqSetLiminf_of_tendsto_hausdorffDist_zero {Y : Type*}
    [PseudoMetricSpace Y] {A : ℕ → Set Y} {B : Set Y}
    (hfin : ∀ᶠ n in atTop, Metric.hausdorffEDist (A n) B ≠ ⊤)
    (hlim : Tendsto (fun n ↦ Metric.hausdorffDist (A n) B) atTop (𝓝 0)) :
    closure B ⊆ seqSetLiminf A := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  intro x hx
  rw [mem_seqSetLiminf_iff_eventually_nonempty_and_infDist_lt]
  intro ε hε
  obtain ⟨y, hyB, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  have hDistEv : ∀ᶠ n in atTop, Metric.hausdorffDist (A n) B < ε / 2 :=
    (tendsto_order.mp hlim).2 (ε / 2) (half_pos hε)
  filter_upwards [hfin, hDistEv] with n hfin_n hdist_n
  have hAne : (A n).Nonempty := by
    rw [Metric.hausdorffEDist_comm] at hfin_n
    exact Metric.nonempty_of_hausdorffEDist_ne_top hBne hfin_n
  obtain ⟨z, hzA, hzy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyB hdist_n hfin_n
  refine ⟨hAne, lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hzA) ?_⟩
  calc
    dist x z ≤ dist x y + dist y z := dist_triangle x y z
    _ = dist x y + dist z y := by rw [dist_comm y z]
    _ < ε / 2 + ε / 2 := add_lt_add hxy hzy
    _ = ε := add_halves ε

/-- In any pseudo-metric space, if `Metric.hausdorffDist (A n) B → 0` and eventually
`Metric.hausdorffEDist (A n) B ≠ ⊤`, then `B ⊆ seqSetLiminf A`. -/
theorem subset_seqSetLiminf_of_tendsto_hausdorffDist_zero {Y : Type*}
    [PseudoMetricSpace Y] {A : ℕ → Set Y} {B : Set Y}
    (hfin : ∀ᶠ n in atTop, Metric.hausdorffEDist (A n) B ≠ ⊤)
    (hlim : Tendsto (fun n ↦ Metric.hausdorffDist (A n) B) atTop (𝓝 0)) :
    B ⊆ seqSetLiminf A :=
  subset_closure.trans (closure_subset_seqSetLiminf_of_tendsto_hausdorffDist_zero hfin hlim)

end HausdorffLiminfBridges

/-! ### Part 2: Nonempty Chabauty–Fell Hyperspace Carrier, Order, and Constructors -/

/-- The **nonempty Chabauty–Fell hyperspace**
$\mathcal{F}'(Y) = \{F \in 2^Y \mid F \neq \emptyset\}$ of nonempty closed subsets of a
topological space `Y`, carrying the subspace topology induced from
`TopologicalSpace.ChabautyCloseds Y`. -/
@[ext]
structure NonemptyChabautyCloseds (Y : Type*) [TopologicalSpace Y] where
  /-- The underlying Chabauty–Fell closed subset of `Y`. -/
  toChabautyCloseds : ChabautyCloseds Y
  /-- Nonemptiness witness for the underlying closed subset. -/
  nonempty' : (toChabautyCloseds : Set Y).Nonempty

namespace NonemptyChabautyCloseds

section CarrierOrder
variable {Y : Type*} [TopologicalSpace Y]

/-- `SetLike` instance identifying each element of `NonemptyChabautyCloseds Y` with its
nonempty closed carrier in `Y`. -/
instance instSetLike : SetLike (NonemptyChabautyCloseds Y) Y where
  coe F := (F.toChabautyCloseds : Set Y)
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr; exact SetLike.coe_injective h

/-- Canonical coercion from `NonemptyChabautyCloseds Y` to `ChabautyCloseds Y`. -/
instance instCoeChabautyCloseds : Coe (NonemptyChabautyCloseds Y) (ChabautyCloseds Y) :=
  ⟨toChabautyCloseds⟩

@[simp, grind =] theorem coe_toChabautyCloseds (F : NonemptyChabautyCloseds Y) :
    (F.toChabautyCloseds : Set Y) = F := rfl

@[simp, grind =] theorem coe_mk (C : ChabautyCloseds Y) (hC : (C : Set Y).Nonempty) :
    ((⟨C, hC⟩ : NonemptyChabautyCloseds Y) : Set Y) = C := rfl

@[simp, grind =] theorem mem_mk {C : ChabautyCloseds Y} {hC : (C : Set Y).Nonempty} {y : Y} :
    y ∈ (⟨C, hC⟩ : NonemptyChabautyCloseds Y) ↔ y ∈ C := Iff.rfl

@[simp, grind =] theorem mem_toChabautyCloseds {F : NonemptyChabautyCloseds Y} {y : Y} :
    y ∈ F.toChabautyCloseds ↔ y ∈ F := Iff.rfl

/-- Definitional unfolding of `toChabautyCloseds` on `⟨C, hC⟩`. -/
theorem toChabautyCloseds_mk (C : ChabautyCloseds Y) (hC : (C : Set Y).Nonempty) :
    (⟨C, hC⟩ : NonemptyChabautyCloseds Y).toChabautyCloseds = C := rfl

/-- Every element of `NonemptyChabautyCloseds Y` is nonempty. -/
protected theorem nonempty (F : NonemptyChabautyCloseds Y) : (F : Set Y).Nonempty := F.nonempty'

/-- Every element of `NonemptyChabautyCloseds Y` is a closed subset of `Y`. -/
protected theorem isClosed (F : NonemptyChabautyCloseds Y) : IsClosed (F : Set Y) :=
  F.toChabautyCloseds.isClosed

/-- Underlying `Closeds Y` of an element of `NonemptyChabautyCloseds Y`. -/
def toCloseds (F : NonemptyChabautyCloseds Y) : Closeds Y :=
  F.toChabautyCloseds.toCloseds

/-- Definitional unfolding of `NonemptyChabautyCloseds.toCloseds`. -/
theorem toCloseds_def (F : NonemptyChabautyCloseds Y) :
    F.toCloseds = F.toChabautyCloseds.toCloseds := rfl

@[simp, grind =] theorem coe_toCloseds (F : NonemptyChabautyCloseds Y) :
    (F.toCloseds : Set Y) = F := rfl

@[simp, grind =] theorem mem_toCloseds {F : NonemptyChabautyCloseds Y} {y : Y} :
    y ∈ F.toCloseds ↔ y ∈ F := Iff.rfl

/-- `NonemptyChabautyCloseds.toCloseds` is injective. -/
theorem toCloseds_injective : Injective (toCloseds : NonemptyChabautyCloseds Y → Closeds Y) :=
  fun _ _ h ↦ SetLike.coe_injective (congr_arg (SetLike.coe : Closeds Y → Set Y) h)

/-- Join-semilattice structure on `NonemptyChabautyCloseds Y` ordered by subset inclusion. -/
instance instSemilatticeSup : SemilatticeSup (NonemptyChabautyCloseds Y) where
  __ := PartialOrder.ofSetLike (NonemptyChabautyCloseds Y)
  sup F₁ F₂ := ⟨F₁.toChabautyCloseds ⊔ F₂.toChabautyCloseds,
    F₁.nonempty.mono subset_union_left⟩
  le_sup_left F₁ F₂ := le_sup_left (a := F₁.toChabautyCloseds) (b := F₂.toChabautyCloseds)
  le_sup_right F₁ F₂ := le_sup_right (a := F₁.toChabautyCloseds) (b := F₂.toChabautyCloseds)
  sup_le _ _ _ h₁ h₂ := @sup_le (ChabautyCloseds Y) _ _ _ _ h₁ h₂

/-- Characterization of the order on `NonemptyChabautyCloseds Y` by subset inclusion. -/
theorem le_iff {F₁ F₂ : NonemptyChabautyCloseds Y} : F₁ ≤ F₂ ↔ (F₁ : Set Y) ⊆ F₂ := Iff.rfl

@[simp, grind =] theorem toChabautyCloseds_le_iff {F₁ F₂ : NonemptyChabautyCloseds Y} :
    F₁.toChabautyCloseds ≤ F₂.toChabautyCloseds ↔ F₁ ≤ F₂ := Iff.rfl

@[simp, grind =] theorem coe_sup (F₁ F₂ : NonemptyChabautyCloseds Y) :
    ((F₁ ⊔ F₂ : NonemptyChabautyCloseds Y) : Set Y) = (F₁ : Set Y) ∪ F₂ := rfl

@[simp, grind =] theorem toChabautyCloseds_sup (F₁ F₂ : NonemptyChabautyCloseds Y) :
    (F₁ ⊔ F₂).toChabautyCloseds = F₁.toChabautyCloseds ⊔ F₂.toChabautyCloseds := rfl

/-- `toChabautyCloseds` as an order embedding `NonemptyChabautyCloseds Y ↪o ChabautyCloseds Y`. -/
def toChabautyClosedsOrderEmbedding : NonemptyChabautyCloseds Y ↪o ChabautyCloseds Y :=
  .ofMapLEIff toChabautyCloseds fun _ _ ↦ Iff.rfl

@[simp, grind =] theorem coe_toChabautyClosedsOrderEmbedding :
    ⇑(toChabautyClosedsOrderEmbedding (Y := Y)) = toChabautyCloseds := rfl

/-- Top element `⊤` of `NonemptyChabautyCloseds Y` when `Y` is nonempty, given by `Set.univ`. -/
instance instOrderTop [Nonempty Y] : OrderTop (NonemptyChabautyCloseds Y) where
  top := ⟨⊤, Set.univ_nonempty⟩
  le_top F := le_top (a := F.toChabautyCloseds)

/-- Default element of `NonemptyChabautyCloseds Y` when `Y` is nonempty, given by `⊤`. -/
instance instInhabited [Nonempty Y] : Inhabited (NonemptyChabautyCloseds Y) := ⟨⊤⟩

@[simp, grind =] theorem coe_top [Nonempty Y] :
    ((⊤ : NonemptyChabautyCloseds Y) : Set Y) = Set.univ := rfl

@[simp, grind .] theorem mem_top [Nonempty Y] (y : Y) :
    y ∈ (⊤ : NonemptyChabautyCloseds Y) := trivial

@[simp, grind =] theorem toChabautyCloseds_top [Nonempty Y] :
    (⊤ : NonemptyChabautyCloseds Y).toChabautyCloseds = ⊤ := rfl

/-- `SupSet` instance on `NonemptyChabautyCloseds Y` (taking `closure (⋃ F ∈ S, F)` for nonempty
families `S` and `⊤` for `S = ∅`). -/
noncomputable instance instSupSet [Nonempty Y] : SupSet (NonemptyChabautyCloseds Y) where
  sSup S := by
    classical
    exact if hS : S.Nonempty then
      ⟨sSup (toChabautyCloseds '' S), by
        obtain ⟨F, hF⟩ := hS
        obtain ⟨y, hy⟩ := F.nonempty
        rw [ChabautyCloseds.coe_sSup]
        exact ⟨y, subset_closure (mem_biUnion ⟨F, hF, rfl⟩ hy)⟩⟩
    else ⊤

/-- For any nonempty family `S : Set (NonemptyChabautyCloseds Y)`, `toChabautyCloseds` preserves
`sSup S`. -/
theorem toChabautyCloseds_sSup_of_nonempty [Nonempty Y] {S : Set (NonemptyChabautyCloseds Y)}
    (hS : S.Nonempty) :
    (sSup S).toChabautyCloseds = sSup (toChabautyCloseds '' S) := by
  classical
  change toChabautyCloseds (if h : S.Nonempty then _ else ⊤) = _
  simp [hS]

/-- Underlying carrier of `sSup S` for any nonempty family `S : Set (NonemptyChabautyCloseds Y)`. -/
theorem coe_sSup_of_nonempty [Nonempty Y] {S : Set (NonemptyChabautyCloseds Y)}
    (hS : S.Nonempty) :
    ((sSup S : NonemptyChabautyCloseds Y) : Set Y) = closure (⋃ F ∈ S, (F : Set Y)) := by
  rw [← coe_toChabautyCloseds, toChabautyCloseds_sSup_of_nonempty hS, ChabautyCloseds.coe_sSup]
  ext y
  simp

/-- For any nonempty family `S : Set (NonemptyChabautyCloseds Y)`, `sSup S` is the least upper
bound of `S`. -/
theorem isLUB_sSup_of_nonempty [Nonempty Y] {S : Set (NonemptyChabautyCloseds Y)}
    (hS : S.Nonempty) : IsLUB S (sSup S) := by
  refine ⟨fun F hF ↦ ?_, fun G hG ↦ ?_⟩
  · change F.toChabautyCloseds ≤ (sSup S).toChabautyCloseds
    rw [toChabautyCloseds_sSup_of_nonempty hS]
    exact le_sSup ⟨F, hF, rfl⟩
  · change (sSup S).toChabautyCloseds ≤ G.toChabautyCloseds
    rw [toChabautyCloseds_sSup_of_nonempty hS]
    exact sSup_le (by rintro _ ⟨F, hF, rfl⟩; exact hG hF)

/-- Whenever `F ∈ S`, `F ≤ sSup S`. -/
theorem le_sSup_of_mem [Nonempty Y] {S : Set (NonemptyChabautyCloseds Y)}
    {F : NonemptyChabautyCloseds Y} (hF : F ∈ S) : F ≤ sSup S :=
  (isLUB_sSup_of_nonempty ⟨F, hF⟩).1 hF

/-- Whenever `S` is nonempty and every element of `S` is below `G`, `sSup S ≤ G`. -/
theorem sSup_le_of_nonempty [Nonempty Y] {S : Set (NonemptyChabautyCloseds Y)} (hS : S.Nonempty)
    {G : NonemptyChabautyCloseds Y} (hG : ∀ F ∈ S, F ≤ G) : sSup S ≤ G :=
  (isLUB_sSup_of_nonempty hS).2 hG

/-- `NonemptyChabautyCloseds Y` is a conditionally complete partial order with suprema when `Y` is
nonempty. (It does *not* form a `CompleteSemilatticeSup` on nontrivial $T_1$ spaces because `∅` has
no least upper bound when there is no bottom nonempty closed set.) -/
noncomputable instance instConditionallyCompletePartialOrderSup [Nonempty Y] :
    ConditionallyCompletePartialOrderSup (NonemptyChabautyCloseds Y) where
  isLUB_csSup_of_directed _ _ hSne _ := isLUB_sSup_of_nonempty hSne

instance instIsEmpty [IsEmpty Y] : IsEmpty (NonemptyChabautyCloseds Y) :=
  ⟨fun F ↦ not_isEmpty_iff.mpr F.nonempty.to_type ‹_›⟩

@[simp] theorem isEmpty_iff : IsEmpty (NonemptyChabautyCloseds Y) ↔ IsEmpty Y :=
  ⟨fun h ↦ by
    by_contra hne
    rw [not_isEmpty_iff] at hne
    exact h.false (⊤ : NonemptyChabautyCloseds Y),
    fun _ ↦ inferInstance⟩

@[simp] theorem nonempty_iff : Nonempty (NonemptyChabautyCloseds Y) ↔ Nonempty Y := by
  simp_rw [← not_isEmpty_iff, isEmpty_iff]

instance instSubsingleton [Subsingleton Y] : Subsingleton (NonemptyChabautyCloseds Y) :=
  ⟨fun F₁ F₂ ↦ SetLike.coe_injective <| by
    rw [Subsingleton.eq_univ_of_nonempty F₁.nonempty,
      Subsingleton.eq_univ_of_nonempty F₂.nonempty]⟩

/-- Construct a `NonemptyChabautyCloseds Y` from a closed nonempty subset of `Y`. -/
def ofClosed (s : Set Y) (hs : IsClosed s) (hne : s.Nonempty) : NonemptyChabautyCloseds Y :=
  ⟨⟨⟨s, hs⟩⟩, hne⟩

/-- Definitional unfolding of `NonemptyChabautyCloseds.ofClosed`. -/
theorem ofClosed_def (s : Set Y) (hs : IsClosed s) (hne : s.Nonempty) :
    ofClosed s hs hne = ⟨⟨⟨s, hs⟩⟩, hne⟩ := rfl

@[simp, grind =] theorem coe_ofClosed (s : Set Y) (hs : IsClosed s) (hne : s.Nonempty) :
    (ofClosed s hs hne : Set Y) = s := rfl

@[simp, grind =] theorem mem_ofClosed (s : Set Y) (hs : IsClosed s) (hne : s.Nonempty) {y : Y} :
    y ∈ ofClosed s hs hne ↔ y ∈ s := Iff.rfl

@[simp, grind =] theorem toChabautyCloseds_ofClosed (s : Set Y) (hs : IsClosed s)
    (hne : s.Nonempty) :
    (ofClosed s hs hne).toChabautyCloseds = ⟨⟨s, hs⟩⟩ := rfl

instance instNontrivial [T0Space Y] [Nontrivial Y] : Nontrivial (NonemptyChabautyCloseds Y) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  refine ⟨⟨ofClosed (closure {x}) isClosed_closure ⟨x, subset_closure rfl⟩,
    ofClosed (closure {y}) isClosed_closure ⟨y, subset_closure rfl⟩, fun h ↦ hxy ?_⟩⟩
  have hcl : closure {x} = closure {y} :=
    congr_arg (SetLike.coe : NonemptyChabautyCloseds Y → Set Y) h
  exact (inseparable_iff_closure_eq.mpr hcl).eq

@[simp] theorem subsingleton_iff [T0Space Y] :
    Subsingleton (NonemptyChabautyCloseds Y) ↔ Subsingleton Y :=
  ⟨fun h ↦ by
    by_contra hnt
    rw [not_subsingleton_iff_nontrivial] at hnt
    exact false_of_nontrivial_of_subsingleton (NonemptyChabautyCloseds Y),
    fun _ ↦ inferInstance⟩

@[simp] theorem nontrivial_iff [T0Space Y] :
    Nontrivial (NonemptyChabautyCloseds Y) ↔ Nontrivial Y := by
  simp_rw [← not_subsingleton_iff_nontrivial, subsingleton_iff]

/-- Singleton element `{y}` in `NonemptyChabautyCloseds Y` when `Y` is a $T_1$ space. -/
def singleton [T1Space Y] (y : Y) : NonemptyChabautyCloseds Y :=
  ⟨ChabautyCloseds.singleton y, Set.singleton_nonempty y⟩

/-- Definitional unfolding of `NonemptyChabautyCloseds.singleton`. -/
theorem singleton_def [T1Space Y] (y : Y) :
    singleton y = ⟨ChabautyCloseds.singleton y, Set.singleton_nonempty y⟩ := rfl

@[simp, grind =] theorem coe_singleton [T1Space Y] (y : Y) :
    ((singleton y : NonemptyChabautyCloseds Y) : Set Y) = {y} := rfl

@[simp, grind =] theorem mem_singleton [T1Space Y] {x y : Y} :
    x ∈ singleton y ↔ x = y := Iff.rfl

@[simp, grind =] theorem toChabautyCloseds_singleton [T1Space Y] (y : Y) :
    (singleton y).toChabautyCloseds = ChabautyCloseds.singleton y := rfl

/-- `NonemptyChabautyCloseds.singleton` is injective on any $T_1$ space. -/
theorem singleton_injective [T1Space Y] :
    Injective (singleton : Y → NonemptyChabautyCloseds Y) :=
  fun _ _ h ↦ Set.singleton_injective
    (congr_arg (SetLike.coe : NonemptyChabautyCloseds Y → Set Y) h)

@[simp] theorem singleton_inj [T1Space Y] {x y : Y} :
    (singleton x : NonemptyChabautyCloseds Y) = singleton y ↔ x = y :=
  singleton_injective.eq_iff

@[simp] theorem singleton_le_iff [T1Space Y] {y : Y} {F : NonemptyChabautyCloseds Y} :
    singleton y ≤ F ↔ y ∈ F :=
  Set.singleton_subset_iff

/-- Whenever `Y` is a nontrivial $T_1$ space, `NonemptyChabautyCloseds Y` admits no bottom element
compatible with inclusion, and hence admits no `CompleteSemilatticeSup` instance extending its
partial order. -/
theorem not_orderBot [T1Space Y] [Nontrivial Y] :
    IsEmpty (OrderBot (NonemptyChabautyCloseds Y)) := by
  refine ⟨fun hBot ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  let b : NonemptyChabautyCloseds Y := @Bot.bot _ hBot.toBot
  obtain ⟨z, hz⟩ := b.nonempty
  have hzx : z = x := mem_singleton.mp (hBot.bot_le (singleton x) hz)
  have hzy : z = y := mem_singleton.mp (hBot.bot_le (singleton y) hz)
  exact hxy (hzx.symm.trans hzy)

/-- No `CompleteSemilatticeSup` on `NonemptyChabautyCloseds Y` can extend `instSemilatticeSup` when
`Y` is a nontrivial $T_1$ space, because `sSup ∅` would act as a bottom element. -/
theorem not_completeSemilatticeSup [T1Space Y] [Nontrivial Y]
    (inst : CompleteSemilatticeSup (NonemptyChabautyCloseds Y))
    (hOrd : inst.toPartialOrder = instSemilatticeSup.toPartialOrder) : False := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Y
  let b : NonemptyChabautyCloseds Y := @sSup _ inst.toSupSet ∅
  obtain ⟨z, hz⟩ := b.nonempty
  have hbx : b ≤ singleton x := by
    change @LE.le _ instSemilatticeSup.toPartialOrder.toLE b (singleton x)
    rw [← hOrd]
    exact @sSup_le _ inst ∅ (singleton x) (fun _ h ↦ h.elim)
  have hby : b ≤ singleton y := by
    change @LE.le _ instSemilatticeSup.toPartialOrder.toLE b (singleton y)
    rw [← hOrd]
    exact @sSup_le _ inst ∅ (singleton y) (fun _ h ↦ h.elim)
  exact hxy ((mem_singleton.mp (hbx hz)).symm.trans (mem_singleton.mp (hby hz)))

/-- Canonical inclusion of a nonempty compact subset `K : NonemptyCompacts Y` into
`NonemptyChabautyCloseds Y` when `Y` is Hausdorff (`T2Space`). -/
def ofNonemptyCompacts [T2Space Y] (K : NonemptyCompacts Y) : NonemptyChabautyCloseds Y :=
  ⟨⟨K.toCloseds⟩, K.nonempty⟩

/-- Definitional unfolding of `NonemptyChabautyCloseds.ofNonemptyCompacts`. -/
theorem ofNonemptyCompacts_def [T2Space Y] (K : NonemptyCompacts Y) :
    ofNonemptyCompacts K = ⟨⟨K.toCloseds⟩, K.nonempty⟩ := rfl

@[simp, grind =] theorem coe_ofNonemptyCompacts [T2Space Y] (K : NonemptyCompacts Y) :
    (ofNonemptyCompacts K : Set Y) = K := rfl

@[simp, grind =] theorem mem_ofNonemptyCompacts [T2Space Y] {K : NonemptyCompacts Y} {y : Y} :
    y ∈ ofNonemptyCompacts K ↔ y ∈ K := Iff.rfl

@[simp, grind =] theorem toChabautyCloseds_ofNonemptyCompacts [T2Space Y]
    (K : NonemptyCompacts Y) :
    (ofNonemptyCompacts K).toChabautyCloseds = ⟨K.toCloseds⟩ := rfl

@[simp, grind =] theorem toCloseds_ofNonemptyCompacts [T2Space Y] (K : NonemptyCompacts Y) :
    (ofNonemptyCompacts K).toCloseds = K.toCloseds := rfl

/-- `NonemptyChabautyCloseds.ofNonemptyCompacts` is injective. -/
theorem ofNonemptyCompacts_injective [T2Space Y] :
    Injective (ofNonemptyCompacts : NonemptyCompacts Y → NonemptyChabautyCloseds Y) :=
  fun _ _ h ↦ SetLike.coe_injective
    (congr_arg (SetLike.coe : NonemptyChabautyCloseds Y → Set Y) h)

@[simp] theorem ofNonemptyCompacts_inj [T2Space Y] {K₁ K₂ : NonemptyCompacts Y} :
    ofNonemptyCompacts K₁ = ofNonemptyCompacts K₂ ↔ K₁ = K₂ :=
  ofNonemptyCompacts_injective.eq_iff

@[simp, grind =] theorem ofNonemptyCompacts_singleton [T2Space Y] (y : Y) :
    ofNonemptyCompacts ({y} : NonemptyCompacts Y) = singleton y :=
  SetLike.coe_injective rfl

@[simp, grind =] theorem ofNonemptyCompacts_sup [T2Space Y] (K₁ K₂ : NonemptyCompacts Y) :
    ofNonemptyCompacts (K₁ ⊔ K₂) = ofNonemptyCompacts K₁ ⊔ ofNonemptyCompacts K₂ :=
  SetLike.coe_injective rfl

/-- `ofNonemptyCompacts` as an order embedding `NonemptyCompacts Y ↪o NonemptyChabautyCloseds Y`. -/
def ofNonemptyCompactsOrderEmbedding [T2Space Y] :
    NonemptyCompacts Y ↪o NonemptyChabautyCloseds Y :=
  .ofMapLEIff ofNonemptyCompacts fun _ _ ↦ Iff.rfl

@[simp, grind =] theorem coe_ofNonemptyCompactsOrderEmbedding [T2Space Y] :
    ⇑(ofNonemptyCompactsOrderEmbedding (Y := Y)) = ofNonemptyCompacts := rfl

/-- Canonical coercion from `NonemptyCompacts Y` to `NonemptyChabautyCloseds Y` when `Y` is
Hausdorff. -/
instance instCoeNonemptyCompacts [T2Space Y] :
    Coe (NonemptyCompacts Y) (NonemptyChabautyCloseds Y) :=
  ⟨ofNonemptyCompacts⟩

end CarrierOrder

/-! ### Part 3: Subspace Topology, Open Embedding, Polish & Borel Structure -/

section TopologyPolishBorel
variable {Y : Type*} [TopologicalSpace Y]

/-- Chabauty–Fell topology on `NonemptyChabautyCloseds Y`, induced from `ChabautyCloseds Y` via
`toChabautyCloseds`. -/
instance instTopologicalSpace : TopologicalSpace (NonemptyChabautyCloseds Y) :=
  TopologicalSpace.induced toChabautyCloseds inferInstance

/-- `toChabautyCloseds` is topology-inducing by definition. -/
theorem isInducing_toChabautyCloseds :
    IsInducing (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y) := ⟨rfl⟩

/-- `toChabautyCloseds` is injective. -/
theorem toChabautyCloseds_injective :
    Injective (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y) :=
  fun _ _ h ↦ SetLike.coe_injective (congr_arg (SetLike.coe : ChabautyCloseds Y → Set Y) h)

/-- `toChabautyCloseds` is a topological embedding into `ChabautyCloseds Y`. -/
theorem isEmbedding_toChabautyCloseds :
    IsEmbedding (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y) :=
  ⟨isInducing_toChabautyCloseds, toChabautyCloseds_injective⟩

/-- `toChabautyCloseds` is continuous. -/
@[fun_prop]
theorem continuous_toChabautyCloseds :
    Continuous (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y) :=
  isInducing_toChabautyCloseds.continuous

/-- The image of `toChabautyCloseds` in `ChabautyCloseds Y` is `chabautyHit Set.univ`. -/
theorem range_toChabautyCloseds_eq :
    Set.range (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y) =
      ChabautyCloseds.chabautyHit Set.univ := by
  ext C
  simp only [Set.mem_range, ChabautyCloseds.mem_chabautyHit, Set.inter_univ]
  exact ⟨fun ⟨F, hF⟩ ↦ hF ▸ F.nonempty, fun hC ↦ ⟨⟨C, hC⟩, rfl⟩⟩

/-- The image of `NonemptyChabautyCloseds Y` in `ChabautyCloseds Y` is open. -/
theorem isOpen_range_toChabautyCloseds :
    IsOpen (Set.range (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y)) := by
  rw [range_toChabautyCloseds_eq]
  exact ChabautyCloseds.isOpen_chabautyHit isOpen_univ

/-- **`toChabautyCloseds` is an open embedding** into `ChabautyCloseds Y`. -/
theorem isOpenEmbedding_toChabautyCloseds :
    IsOpenEmbedding (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y) :=
  ⟨isEmbedding_toChabautyCloseds, isOpen_range_toChabautyCloseds⟩

/-- When `Y` is compact, the image of `NonemptyChabautyCloseds Y` in `ChabautyCloseds Y` is also
closed, making `toChabautyCloseds` a clopen embedding. -/
theorem isClosed_range_toChabautyCloseds [CompactSpace Y] :
    IsClosed (Set.range (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y)) := by
  rw [range_toChabautyCloseds_eq]
  exact ChabautyCloseds.isClosed_chabautyHit isCompact_univ

/-- When `Y` is compact, `toChabautyCloseds` is a closed embedding. -/
theorem isClosedEmbedding_toChabautyCloseds [CompactSpace Y] :
    IsClosedEmbedding (toChabautyCloseds : NonemptyChabautyCloseds Y → ChabautyCloseds Y) :=
  ⟨isEmbedding_toChabautyCloseds, isClosed_range_toChabautyCloseds⟩

/-- When `Y` is compact, `NonemptyChabautyCloseds Y` is compact. -/
instance instCompactSpace [CompactSpace Y] : CompactSpace (NonemptyChabautyCloseds Y) :=
  isClosedEmbedding_toChabautyCloseds.compactSpace

/-- Chabauty miss set `{F : NonemptyChabautyCloseds Y | Disjoint (F : Set Y) K}`. -/
def chabautyMiss (K : Set Y) : Set (NonemptyChabautyCloseds Y) :=
  toChabautyCloseds ⁻¹' ChabautyCloseds.chabautyMiss K

/-- Chabauty hit set `{F : NonemptyChabautyCloseds Y | ((F : Set Y) ∩ U).Nonempty}`. -/
def chabautyHit (U : Set Y) : Set (NonemptyChabautyCloseds Y) :=
  toChabautyCloseds ⁻¹' ChabautyCloseds.chabautyHit U

/-- Definitional unfolding of `NonemptyChabautyCloseds.chabautyMiss`. -/
theorem chabautyMiss_def (K : Set Y) :
    chabautyMiss K = toChabautyCloseds ⁻¹' ChabautyCloseds.chabautyMiss K := rfl

/-- Definitional unfolding of `NonemptyChabautyCloseds.chabautyHit`. -/
theorem chabautyHit_def (U : Set Y) :
    chabautyHit U = toChabautyCloseds ⁻¹' ChabautyCloseds.chabautyHit U := rfl

@[simp, grind =] theorem mem_chabautyMiss {K : Set Y} {F : NonemptyChabautyCloseds Y} :
    F ∈ chabautyMiss K ↔ Disjoint (F : Set Y) K := Iff.rfl

@[simp, grind =] theorem mem_chabautyHit {U : Set Y} {F : NonemptyChabautyCloseds Y} :
    F ∈ chabautyHit U ↔ ((F : Set Y) ∩ U).Nonempty := Iff.rfl

/-- `chabautyMiss K` is open whenever `K` is compact. -/
theorem isOpen_chabautyMiss {K : Set Y} (hK : IsCompact K) : IsOpen (chabautyMiss K) :=
  (ChabautyCloseds.isOpen_chabautyMiss hK).preimage continuous_toChabautyCloseds

/-- `chabautyHit U` is open whenever `U` is open. -/
theorem isOpen_chabautyHit {U : Set Y} (hU : IsOpen U) : IsOpen (chabautyHit U) :=
  (ChabautyCloseds.isOpen_chabautyHit hU).preimage continuous_toChabautyCloseds

/-- `chabautyMiss U` is closed whenever `U` is open. -/
theorem isClosed_chabautyMiss {U : Set Y} (hU : IsOpen U) : IsClosed (chabautyMiss U) :=
  (ChabautyCloseds.isClosed_chabautyMiss hU).preimage continuous_toChabautyCloseds

/-- `chabautyHit K` is closed whenever `K` is compact. -/
theorem isClosed_chabautyHit {K : Set Y} (hK : IsCompact K) : IsClosed (chabautyHit K) :=
  (ChabautyCloseds.isClosed_chabautyHit hK).preimage continuous_toChabautyCloseds

@[simp] theorem chabautyHit_univ : (chabautyHit (Set.univ : Set Y)) = Set.univ := by
  ext F; simp [F.nonempty]

/-- **Chabauty–Fell hit-and-miss convergence characterization** on `NonemptyChabautyCloseds Y`:
a family `f : ι → NonemptyChabautyCloseds Y` converges to `F` along filter `l` iff every compact
`K` disjoint from `F` is eventually disjoint from `f i`, and every open `U` meeting `F`
eventually meets `f i`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → NonemptyChabautyCloseds Y}
    {F : NonemptyChabautyCloseds Y} :
    Tendsto f l (𝓝 F) ↔
      (∀ K : Set Y, IsCompact K → Disjoint (F : Set Y) K →
        ∀ᶠ i in l, Disjoint (f i : Set Y) K) ∧
      (∀ U : Set Y, IsOpen U → ((F : Set Y) ∩ U).Nonempty →
        ∀ᶠ i in l, ((f i : Set Y) ∩ U).Nonempty) := by
  rw [isInducing_toChabautyCloseds.tendsto_nhds_iff, ChabautyCloseds.tendsto_nhds_iff]
  rfl

/-- When `Y` is locally compact (in particular whenever `[LocallyCompactSpace Y] [T2Space Y]`),
`NonemptyChabautyCloseds Y` is Hausdorff (`T2Space`). -/
instance instT2Space [LocallyCompactSpace Y] : T2Space (NonemptyChabautyCloseds Y) :=
  isEmbedding_toChabautyCloseds.t2Space

/-- When `Y` is locally compact (in particular whenever `[LocallyCompactSpace Y] [T2Space Y]`),
`NonemptyChabautyCloseds Y` is locally compact (`LocallyCompactSpace`), as an open subspace of
the compact Hausdorff space `ChabautyCloseds Y`. -/
instance instLocallyCompactSpace [LocallyCompactSpace Y] :
    LocallyCompactSpace (NonemptyChabautyCloseds Y) :=
  isOpenEmbedding_toChabautyCloseds.locallyCompactSpace

/-- When `Y` is locally compact, `R1Space` (e.g. `T2Space`), and second countable,
`NonemptyChabautyCloseds Y` is second countable. -/
instance instSecondCountableTopology [LocallyCompactSpace Y] [R1Space Y]
    [SecondCountableTopology Y] : SecondCountableTopology (NonemptyChabautyCloseds Y) :=
  isInducing_toChabautyCloseds.secondCountableTopology

/-- When `Y` is locally compact, `R1Space` (e.g. `T2Space`), and second countable,
`NonemptyChabautyCloseds Y` is metrizable (`MetrizableSpace`). -/
instance instMetrizableSpace [LocallyCompactSpace Y] [R1Space Y] [SecondCountableTopology Y] :
    MetrizableSpace (NonemptyChabautyCloseds Y) :=
  isEmbedding_toChabautyCloseds.metrizableSpace

/-- **Polishness of `NonemptyChabautyCloseds Y`**: when `Y` is locally compact, `R1Space` (e.g.
`T2Space`), and second countable, `NonemptyChabautyCloseds Y` is a Polish space (as an open
subspace of the compact Hausdorff second-countable space `ChabautyCloseds Y`). -/
instance instPolishSpace [LocallyCompactSpace Y] [R1Space Y] [SecondCountableTopology Y] :
    PolishSpace (NonemptyChabautyCloseds Y) := by
  have hChabPolish : PolishSpace (ChabautyCloseds Y) :=
    polishSpace_of_compact_t2_secondCountable (ChabautyCloseds Y)
  have hRangePolish : PolishSpace (Set.range (toChabautyCloseds (Y := Y))) :=
    (isOpen_range_toChabautyCloseds (Y := Y)).polishSpace
  exact (isEmbedding_toChabautyCloseds (Y := Y)).toHomeomorph.isClosedEmbedding.polishSpace

/-- Canonical Borel measurable space on `NonemptyChabautyCloseds Y`. -/
instance instMeasurableSpace : MeasurableSpace (NonemptyChabautyCloseds Y) :=
  borel (NonemptyChabautyCloseds Y)

/-- `NonemptyChabautyCloseds Y` is a `BorelSpace` (hence a `StandardBorelSpace` whenever
`PolishSpace (NonemptyChabautyCloseds Y)` holds). -/
instance instBorelSpace : BorelSpace (NonemptyChabautyCloseds Y) := ⟨rfl⟩

/-- When `Y` is locally compact, the inclusion relation
`{(A, B) : NonemptyChabautyCloseds Y × NonemptyChabautyCloseds Y | A ≤ B}` is closed. -/
theorem isClosed_le [LocallyCompactSpace Y] :
    IsClosed {p : NonemptyChabautyCloseds Y × NonemptyChabautyCloseds Y | p.1 ≤ p.2} :=
  ChabautyCloseds.isClosed_le.preimage
    (continuous_toChabautyCloseds.prodMap continuous_toChabautyCloseds)

/-- Binary union `⊔` is continuous on `NonemptyChabautyCloseds Y`. -/
instance instContinuousSup : ContinuousSup (NonemptyChabautyCloseds Y) where
  continuous_sup := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, tendsto_nhds_iff]
    refine ⟨fun K hK hDisj ↦ ?_, fun U hU hHit ↦ ?_⟩
    · rw [coe_sup, Set.disjoint_union_left] at hDisj
      have h1 : ∀ᶠ q : NonemptyChabautyCloseds Y × NonemptyChabautyCloseds Y in 𝓝 p,
          Disjoint (q.1 : Set Y) K :=
        continuous_fst.tendsto p ((isOpen_chabautyMiss hK).mem_nhds hDisj.1)
      have h2 : ∀ᶠ q : NonemptyChabautyCloseds Y × NonemptyChabautyCloseds Y in 𝓝 p,
          Disjoint (q.2 : Set Y) K :=
        continuous_snd.tendsto p ((isOpen_chabautyMiss hK).mem_nhds hDisj.2)
      filter_upwards [h1, h2] with q hq1 hq2
      simpa [coe_sup, Set.disjoint_union_left] using ⟨hq1, hq2⟩
    · rw [coe_sup, Set.union_inter_distrib_right, Set.union_nonempty] at hHit
      rcases hHit with hHit1 | hHit2
      · have h1 : ∀ᶠ q : NonemptyChabautyCloseds Y × NonemptyChabautyCloseds Y in 𝓝 p,
            ((q.1 : Set Y) ∩ U).Nonempty :=
          continuous_fst.tendsto p ((isOpen_chabautyHit hU).mem_nhds hHit1)
        filter_upwards [h1] with q hq1
        exact hq1.mono (Set.inter_subset_inter_left U Set.subset_union_left)
      · have h2 : ∀ᶠ q : NonemptyChabautyCloseds Y × NonemptyChabautyCloseds Y in 𝓝 p,
            ((q.2 : Set Y) ∩ U).Nonempty :=
          continuous_snd.tendsto p ((isOpen_chabautyHit hU).mem_nhds hHit2)
        filter_upwards [h2] with q hq2
        exact hq2.mono (Set.inter_subset_inter_left U Set.subset_union_right)

/-- When `Y` is Hausdorff, the singleton map `Y → NonemptyChabautyCloseds Y` is continuous. -/
@[fun_prop]
theorem continuous_singleton [T2Space Y] :
    Continuous (singleton : Y → NonemptyChabautyCloseds Y) :=
  isInducing_toChabautyCloseds.continuous_iff.mpr ChabautyCloseds.continuous_singleton

/-- When `Y` is Hausdorff, the singleton map `Y → NonemptyChabautyCloseds Y` is an embedding. -/
theorem isEmbedding_singleton [T2Space Y] :
    IsEmbedding (singleton : Y → NonemptyChabautyCloseds Y) := by
  refine ⟨⟨le_antisymm continuous_singleton.le_induced ?_⟩, singleton_injective⟩
  intro U hU
  rw [isOpen_induced_iff]
  refine ⟨chabautyHit U, isOpen_chabautyHit hU, ?_⟩
  ext y
  simp

/-- When `Y` is Hausdorff, `singleton : Y → NonemptyChabautyCloseds Y` is Borel measurable when `Y`
is equipped with an `OpensMeasurableSpace` structure. -/
theorem measurable_singleton [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    Measurable (singleton : Y → NonemptyChabautyCloseds Y) :=
  continuous_singleton.measurable

/-- When `Y` is Hausdorff (`T2Space`), the canonical map
`ofNonemptyCompacts : NonemptyCompacts Y → NonemptyChabautyCloseds Y` is continuous from the
Vietoris topology to the Chabauty–Fell topology. -/
@[fun_prop]
theorem continuous_ofNonemptyCompacts [T2Space Y] :
    Continuous (ofNonemptyCompacts : NonemptyCompacts Y → NonemptyChabautyCloseds Y) := by
  rw [continuous_iff_continuousAt]
  intro K₀
  rw [ContinuousAt, tendsto_nhds_iff]
  refine ⟨fun C hC hDisj ↦ ?_, fun U hU hHit ↦ ?_⟩
  · have hsub : (K₀ : Set Y) ⊆ Cᶜ := Set.subset_compl_iff_disjoint_right.mpr hDisj
    have hOpen : IsOpen {L : NonemptyCompacts Y | (L : Set Y) ⊆ Cᶜ} :=
      NonemptyCompacts.isOpen_subsets_of_isOpen hC.isClosed.isOpen_compl
    filter_upwards [hOpen.mem_nhds hsub] with L hL
    exact Set.subset_compl_iff_disjoint_right.mp hL
  · have hOpen : IsOpen {L : NonemptyCompacts Y | ((L : Set Y) ∩ U).Nonempty} :=
      NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU
    exact hOpen.mem_nhds hHit

/-- When `Y` is compact Hausdorff, `ofNonemptyCompacts` promotes to a homeomorphism
`NonemptyCompacts Y ≃ₜ NonemptyChabautyCloseds Y` between the Vietoris and Chabauty–Fell
topologies. -/
noncomputable def homeomorphNonemptyCompacts [CompactSpace Y] [T2Space Y] :
    NonemptyCompacts Y ≃ₜ NonemptyChabautyCloseds Y where
  toFun := ofNonemptyCompacts
  invFun := fun F ↦ ⟨⟨(F : Set Y), F.isClosed.isCompact⟩, F.nonempty⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := continuous_ofNonemptyCompacts
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro s hs
    have himg :
        (fun F : NonemptyChabautyCloseds Y ↦
          (⟨⟨(F : Set Y), F.isClosed.isCompact⟩, F.nonempty⟩ : NonemptyCompacts Y)) ⁻¹' s =
          ofNonemptyCompacts '' s := by
      ext F
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hF
        exact ⟨⟨⟨(F : Set Y), F.isClosed.isCompact⟩, F.nonempty⟩, hF, rfl⟩
      · rintro ⟨K, hK, rfl⟩
        exact hK
    rw [himg]
    exact continuous_ofNonemptyCompacts.isClosedMap s hs

@[simp] theorem homeomorphNonemptyCompacts_apply [CompactSpace Y] [T2Space Y]
    (K : NonemptyCompacts Y) :
    homeomorphNonemptyCompacts K = ofNonemptyCompacts K := rfl

end TopologyPolishBorel

/-! ### Part 4: Kuratowski Sequential Convergence and Hausdorff Distance Convergence -/

section KuratowskiAndHausdorff
variable {Y : Type*} [TopologicalSpace Y]

/-- **Sequential Chabauty–Fell convergence via compact miss sets and Kuratowski lower limit**:
for any topological space `Y`, `A n → F` in `NonemptyChabautyCloseds Y` iff every compact set
disjoint from `F` is eventually disjoint from `A n` and
`F ⊆ seqSetLiminf (fun n ↦ (A n : Set Y))`. -/
theorem tendsto_iff_forall_isCompact_disjoint_and_subset_seqSetLiminf
    {A : ℕ → NonemptyChabautyCloseds Y} {F : NonemptyChabautyCloseds Y} :
    Tendsto A atTop (𝓝 F) ↔
      (∀ K : Set Y, IsCompact K → Disjoint (F : Set Y) K →
        ∀ᶠ n in atTop, Disjoint (A n : Set Y) K) ∧
      (F : Set Y) ⊆ seqSetLiminf (fun n ↦ (A n : Set Y)) := by
  rw [tendsto_nhds_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [subset_seqSetLiminf_iff_forall_isOpen_inter_nonempty]
  simp_rw [Set.inter_comm _ ((A _ : Set Y))]

/-- **Kuratowski sequential characterization of Chabauty–Fell convergence**: when `Y` is locally
compact (in particular whenever `[LocallyCompactSpace Y] [T2Space Y]`), a sequence
`A : ℕ → NonemptyChabautyCloseds Y` converges to `F` iff
`(F : Set Y) ⊆ seqSetLiminf (fun n ↦ (A n : Set Y))` and
`seqSetLimsup (fun n ↦ (A n : Set Y)) ⊆ (F : Set Y)`. -/
theorem tendsto_iff_seqSetLiminf_and_seqSetLimsup [LocallyCompactSpace Y]
    {A : ℕ → NonemptyChabautyCloseds Y} {F : NonemptyChabautyCloseds Y} :
    Tendsto A atTop (𝓝 F) ↔
      (F : Set Y) ⊆ seqSetLiminf (fun n ↦ (A n : Set Y)) ∧
      seqSetLimsup (fun n ↦ (A n : Set Y)) ⊆ (F : Set Y) := by
  rw [tendsto_iff_forall_isCompact_disjoint_and_subset_seqSetLiminf,
    seqSetLimsup_subset_iff_forall_isCompact_disjoint F.isClosed, and_comm]

/-- **Kuratowski equality form of Chabauty–Fell convergence**: when `Y` is locally compact (in
particular whenever `[LocallyCompactSpace Y] [T2Space Y]`), a sequence
`A : ℕ → NonemptyChabautyCloseds Y` converges to `F` iff both `seqSetLiminf` and `seqSetLimsup` of
`(A n : Set Y)` equal `(F : Set Y)`. -/
theorem tendsto_iff_seqSetLiminf_eq_and_seqSetLimsup_eq [LocallyCompactSpace Y]
    {A : ℕ → NonemptyChabautyCloseds Y} {F : NonemptyChabautyCloseds Y} :
    Tendsto A atTop (𝓝 F) ↔
      seqSetLiminf (fun n ↦ (A n : Set Y)) = (F : Set Y) ∧
      seqSetLimsup (fun n ↦ (A n : Set Y)) = (F : Set Y) := by
  rw [tendsto_iff_seqSetLiminf_and_seqSetLimsup]
  constructor
  · rintro ⟨hinf, hsup⟩
    have hmid : seqSetLiminf (fun n ↦ (A n : Set Y)) ⊆ seqSetLimsup (fun n ↦ (A n : Set Y)) :=
      seqSetLiminf_subset_seqSetLimsup (S := fun n ↦ (A n : Set Y))
    exact ⟨Subset.antisymm (hmid.trans hsup) hinf, Subset.antisymm hsup (hinf.trans hmid)⟩
  · rintro ⟨hinf, hsup⟩
    exact ⟨hinf.symm.subset, hsup.subset⟩

/-- If `A n → F` in `NonemptyChabautyCloseds Y` over a locally compact space `Y`, then
`seqSetLiminf (fun n ↦ (A n : Set Y)) = (F : Set Y)`. -/
theorem seqSetLiminf_eq_of_tendsto [LocallyCompactSpace Y]
    {A : ℕ → NonemptyChabautyCloseds Y} {F : NonemptyChabautyCloseds Y}
    (hA : Tendsto A atTop (𝓝 F)) :
    seqSetLiminf (fun n ↦ (A n : Set Y)) = (F : Set Y) :=
  (tendsto_iff_seqSetLiminf_eq_and_seqSetLimsup_eq.mp hA).1

/-- If `A n → F` in `NonemptyChabautyCloseds Y` over a locally compact space `Y`, then
`seqSetLimsup (fun n ↦ (A n : Set Y)) = (F : Set Y)`. -/
theorem seqSetLimsup_eq_of_tendsto [LocallyCompactSpace Y]
    {A : ℕ → NonemptyChabautyCloseds Y} {F : NonemptyChabautyCloseds Y}
    (hA : Tendsto A atTop (𝓝 F)) :
    seqSetLimsup (fun n ↦ (A n : Set Y)) = (F : Set Y) :=
  (tendsto_iff_seqSetLiminf_eq_and_seqSetLimsup_eq.mp hA).2

/-- **Hausdorff edistance convergence implies Chabauty–Fell convergence**: in any pseudo-emetric
space `Y`, if `Metric.hausdorffEDist (A n : Set Y) (B : Set Y) → 0`, then `A n → B` in
`NonemptyChabautyCloseds Y`. -/
theorem tendsto_of_tendsto_hausdorffEDist_zero {Z : Type*} [PseudoEMetricSpace Z]
    {A : ℕ → NonemptyChabautyCloseds Z} {B : NonemptyChabautyCloseds Z}
    (hlim : Tendsto (fun n ↦ Metric.hausdorffEDist (A n : Set Z) (B : Set Z)) atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 B) := by
  rw [tendsto_nhds_iff]
  refine ⟨fun K hK hBK ↦ ?_, fun U hU hBU ↦ ?_⟩
  · obtain ⟨r, hrpos, hr⟩ := Metric.exists_pos_forall_lt_edist hK B.isClosed hBK.symm
    filter_upwards [(tendsto_order.mp hlim).2 (r : ℝ≥0∞) (ENNReal.coe_pos.mpr hrpos)]
      with n hn
    rw [Set.disjoint_left]
    intro x hxAn hxK
    obtain ⟨y, hyB, hxy⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hxAn hn
    exact (hr x hxK y hyB).not_gt (by simpa [edist_comm] using hxy)
  · have hsub := subset_seqSetLiminf_of_tendsto_hausdorffEDist_zero hlim
    have hhit := subset_seqSetLiminf_iff_forall_isOpen_inter_nonempty.mp hsub U hU hBU
    exact hhit.mono fun n ⟨z, hzU, hzAn⟩ ↦ ⟨z, hzAn, hzU⟩

/-- **Hausdorff distance convergence implies Chabauty–Fell convergence**: in any pseudo-metric
space `Y`, if `Metric.hausdorffDist (A n : Set Y) (B : Set Y) → 0` and eventually
`Metric.hausdorffEDist (A n : Set Y) (B : Set Y) ≠ ⊤` (guarding against `ENNReal.toReal ⊤ = 0`),
then `A n → B` in `NonemptyChabautyCloseds Y`. -/
theorem tendsto_of_tendsto_hausdorffDist_zero {Z : Type*} [PseudoMetricSpace Z]
    {A : ℕ → NonemptyChabautyCloseds Z} {B : NonemptyChabautyCloseds Z}
    (hfin : ∀ᶠ n in atTop, Metric.hausdorffEDist (A n : Set Z) (B : Set Z) ≠ ⊤)
    (hlim : Tendsto (fun n ↦ Metric.hausdorffDist (A n : Set Z) (B : Set Z)) atTop (𝓝 0)) :
    Tendsto A atTop (𝓝 B) := by
  have heLim : Tendsto (fun n ↦ Metric.hausdorffEDist (A n : Set Z) (B : Set Z)) atTop (𝓝 0) := by
    have hofReal :
        Tendsto (fun n ↦ ENNReal.ofReal (Metric.hausdorffDist (A n : Set Z) (B : Set Z)))
          atTop (𝓝 0) := by
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hlim
      simpa [Function.comp_def] using hcomp
    refine hofReal.congr' (hfin.mono fun n hn ↦ ?_)
    exact ENNReal.ofReal_toReal hn
  exact tendsto_of_tendsto_hausdorffEDist_zero heLim

/-- For sequences of nonempty compact subsets of a metric space `Z`, convergence in
`Metric.hausdorffDist` automatically enjoys finite `hausdorffEDist` and therefore implies
Chabauty–Fell convergence of `ofNonemptyCompacts`. -/
theorem tendsto_ofNonemptyCompacts_of_tendsto_hausdorffDist_zero {Z : Type*} [MetricSpace Z]
    {K : ℕ → NonemptyCompacts Z} {K₀ : NonemptyCompacts Z}
    (hlim : Tendsto (fun n ↦ Metric.hausdorffDist (K n : Set Z) (K₀ : Set Z)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ofNonemptyCompacts (K n)) atTop (𝓝 (ofNonemptyCompacts K₀)) := by
  refine tendsto_of_tendsto_hausdorffDist_zero ?_ hlim
  exact Eventually.of_forall fun n ↦ Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (K n).nonempty K₀.nonempty (K n).isCompact.isBounded K₀.isCompact.isBounded

end KuratowskiAndHausdorff

/-! ### Part 5: Concrete Examples on `ℝ` and `ℂ` -/

section RealAndComplexWitnesses

/-- `NonemptyChabautyCloseds ℝ` is nontrivial. -/
theorem nontrivial_real : Nontrivial (NonemptyChabautyCloseds ℝ) := inferInstance

/-- `NonemptyChabautyCloseds ℝ` is a Polish space. -/
theorem polishSpace_real : PolishSpace (NonemptyChabautyCloseds ℝ) := inferInstance

/-- `NonemptyChabautyCloseds ℝ` is a standard Borel space. -/
theorem standardBorelSpace_real : StandardBorelSpace (NonemptyChabautyCloseds ℝ) := inferInstance

/-- `NonemptyChabautyCloseds ℂ` is nontrivial. -/
theorem nontrivial_complex : Nontrivial (NonemptyChabautyCloseds ℂ) := inferInstance

/-- `NonemptyChabautyCloseds ℂ` is a Polish space. -/
theorem polishSpace_complex : PolishSpace (NonemptyChabautyCloseds ℂ) := inferInstance

/-- `NonemptyChabautyCloseds ℂ` is a standard Borel space. -/
theorem standardBorelSpace_complex : StandardBorelSpace (NonemptyChabautyCloseds ℂ) := inferInstance

/-- Unlike `ChabautyCloseds ℝ`, `NonemptyChabautyCloseds ℝ` is not compact because
`{(n : ℝ)} → ⊥` in `ChabautyCloseds ℝ`. -/
theorem not_compactSpace_real : ¬ CompactSpace (NonemptyChabautyCloseds ℝ) := by
  intro hComp
  let f : ℕ → ChabautyCloseds ℝ := fun n ↦ (singleton (n : ℝ)).toChabautyCloseds
  have hBot : Tendsto f atTop (𝓝 (⊥ : ChabautyCloseds ℝ)) := by
    rw [ChabautyCloseds.tendsto_nhds_iff]
    refine ⟨fun K hK _ ↦ ?_, fun U _ hU ↦ ?_⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (sSup K)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      simp only [f, coe_toChabautyCloseds, coe_singleton, disjoint_singleton_left]
      intro hnK
      have hle : (n : ℝ) ≤ sSup K := le_csSup hK.bddAbove hnK
      have hlt : sSup K < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
      exact hlt.not_ge hle
    · simp at hU
  have hImgComp : IsCompact
      (Set.range (toChabautyCloseds : NonemptyChabautyCloseds ℝ → ChabautyCloseds ℝ)) :=
    isCompact_range continuous_toChabautyCloseds
  have hBotMem : (⊥ : ChabautyCloseds ℝ) ∈
      Set.range (toChabautyCloseds : NonemptyChabautyCloseds ℝ → ChabautyCloseds ℝ) :=
    hImgComp.isClosed.mem_of_tendsto hBot (Eventually.of_forall fun n ↦ ⟨singleton (n : ℝ), rfl⟩)
  rw [range_toChabautyCloseds_eq] at hBotMem
  simp at hBotMem

/-- Escaping-point two-point sequence `{0, n}` in `NonemptyChabautyCloseds ℝ`. -/
def zeroNatPair (n : ℕ) : NonemptyChabautyCloseds ℝ :=
  singleton (0 : ℝ) ⊔ singleton (n : ℝ)

/-- Definitional unfolding of `NonemptyChabautyCloseds.zeroNatPair`. -/
theorem zeroNatPair_def (n : ℕ) :
    zeroNatPair n = singleton (0 : ℝ) ⊔ singleton (n : ℝ) := rfl

@[simp, grind =] theorem coe_zeroNatPair (n : ℕ) :
    (zeroNatPair n : Set ℝ) = {(0 : ℝ), (n : ℝ)} := by
  rw [zeroNatPair, coe_sup, coe_singleton, coe_singleton, Set.singleton_union]

/-- Escaping-point Fell convergence: `{0, n} → {0}` in `NonemptyChabautyCloseds ℝ` as `n → ∞`. -/
theorem tendsto_zeroNatPair :
    Tendsto zeroNatPair atTop (𝓝 (singleton (0 : ℝ))) := by
  rw [tendsto_nhds_iff]
  refine ⟨fun K hK hDisj ↦ ?_, fun U _ hU ↦ ?_⟩
  · have h0K : (0 : ℝ) ∉ K := by simpa using hDisj.symm
    obtain ⟨N, hN⟩ := exists_nat_gt (sSup K)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [coe_zeroNatPair, Set.disjoint_left]
    rintro x (rfl | rfl) hxK
    · exact h0K hxK
    · exact ((hN.trans_le (Nat.cast_le.mpr hn)).not_ge (le_csSup hK.bddAbove hxK))
  · obtain ⟨x, hx0, hxU⟩ := hU
    rw [coe_singleton, Set.mem_singleton_iff] at hx0
    subst hx0
    exact Eventually.of_forall fun n ↦ ⟨0, by simp, hxU⟩

private lemma hausdorffDist_zero_nat_pair_generic {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (v : Z) (hv : ‖v‖ = 1) (n : ℕ) :
    Metric.hausdorffDist ({(0 : Z), (n : ℝ) • v} : Set Z) {0} = (n : ℝ) := by
  have hfin : Metric.hausdorffEDist ({(0 : Z), (n : ℝ) • v} : Set Z) {0} ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (insert_nonempty _ _)
      (singleton_nonempty _) ((Set.finite_singleton _).insert (0 : Z)).isBounded
      (Set.finite_singleton (0 : Z)).isBounded
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_infDist (Nat.cast_nonneg n) ?_ ?_
    · rintro x (rfl | rfl)
      · simp
      · simp [norm_smul, hv]
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [Metric.infDist_zero_of_mem (Set.mem_insert 0 _)]
      exact Nat.cast_nonneg n
  · have hmem : (n : ℝ) • v ∈ ({(0 : Z), (n : ℝ) • v} : Set Z) := Set.mem_insert_of_mem _ rfl
    calc
      (n : ℝ) = dist ((n : ℝ) • v) 0 := by simp [norm_smul, hv]
      _ = Metric.infDist ((n : ℝ) • v) {0} := Metric.infDist_singleton.symm
      _ ≤ Metric.hausdorffDist ({(0 : Z), (n : ℝ) • v} : Set Z) {0} :=
        Metric.infDist_le_hausdorffDist_of_mem hmem hfin

/-- Exact Hausdorff distance formula `hausdorffDist {0, n} {0} = n`. -/
theorem hausdorffDist_zeroNatPair_singleton_zero (n : ℕ) :
    Metric.hausdorffDist (zeroNatPair n : Set ℝ) (singleton (0 : ℝ) : Set ℝ) = (n : ℝ) := by
  rw [coe_zeroNatPair, coe_singleton]
  simpa using hausdorffDist_zero_nat_pair_generic (1 : ℝ) (by simp) n

/-- Separation witness: `{0, n} → {0}` in the Chabauty–Fell topology on `NonemptyChabautyCloseds ℝ`,
while `Metric.hausdorffDist {0, n} {0} = n → ∞` (so Fell convergence is strictly coarser than
Hausdorff metric convergence). -/
theorem tendsto_zeroNatPair_and_tendsto_hausdorffDist_atTop :
    Tendsto zeroNatPair atTop (𝓝 (singleton (0 : ℝ))) ∧
      Tendsto (fun n ↦ Metric.hausdorffDist (zeroNatPair n : Set ℝ) (singleton (0 : ℝ) : Set ℝ))
        atTop atTop := by
  refine ⟨tendsto_zeroNatPair, ?_⟩
  rw [show (fun n ↦ Metric.hausdorffDist (zeroNatPair n : Set ℝ) (singleton (0 : ℝ) : Set ℝ)) =
      (fun n : ℕ ↦ (n : ℝ)) from funext hausdorffDist_zeroNatPair_singleton_zero]
  exact tendsto_natCast_atTop_atTop

/-- Alternating sequence taking `{0, 1}` on even indices and `{0}` on odd indices. -/
noncomputable def evenPairOddZero (n : ℕ) : NonemptyChabautyCloseds ℝ := by
  classical exact if Even n then singleton (0 : ℝ) ⊔ singleton (1 : ℝ) else singleton (0 : ℝ)

/-- Definitional unfolding of `NonemptyChabautyCloseds.evenPairOddZero`. -/
theorem evenPairOddZero_def (n : ℕ) :
    evenPairOddZero n =
      (by
        classical
        exact if Even n then singleton (0 : ℝ) ⊔ singleton (1 : ℝ) else singleton (0 : ℝ)) :=
  rfl

@[simp] theorem evenPairOddZero_even {n : ℕ} (hn : Even n) :
    evenPairOddZero n = singleton (0 : ℝ) ⊔ singleton (1 : ℝ) := by
  classical simp [evenPairOddZero, hn]

@[simp] theorem evenPairOddZero_odd {n : ℕ} (hn : ¬ Even n) :
    evenPairOddZero n = singleton (0 : ℝ) := by
  classical simp [evenPairOddZero, hn]

/-- The Kuratowski upper limit of `evenPairOddZero` equals `{0, 1}`. -/
theorem seqSetLimsup_evenPairOddZero :
    seqSetLimsup (fun n ↦ (evenPairOddZero n : Set ℝ)) =
      ((singleton (0 : ℝ) ⊔ singleton (1 : ℝ) : NonemptyChabautyCloseds ℝ) : Set ℝ) := by
  refine Subset.antisymm ?_ ?_
  · refine seqSetLimsup_subset_of_forall_isCompact_disjoint
      (singleton (0 : ℝ) ⊔ singleton (1 : ℝ)).isClosed fun K _ hDisj ↦ ?_
    refine Eventually.of_forall fun n ↦ ?_
    by_cases hn : Even n
    · simpa [hn] using hDisj.symm
    · rw [evenPairOddZero_odd hn]
      exact hDisj.mono_left (by simp)
  · intro x hx
    rw [mem_seqSetLimsup_iff]
    intro U hU
    have hInf : {n : ℕ | Even n}.Infinite :=
      Set.infinite_of_forall_exists_gt fun (N : ℕ) ↦
        ⟨2 * (N + 1), ⟨N + 1, by ring⟩, by omega⟩
    refine (Nat.frequently_atTop_iff_infinite.mpr hInf).mono fun n ⟨_, hnEven⟩ ↦ ?_
    refine ⟨x, mem_of_mem_nhds hU, ?_⟩
    simpa [hnEven] using hx

/-- Sharpness of `seqSetLiminf` inclusion: `seqSetLimsup evenPairOddZero = {0, 1}`, yet
`evenPairOddZero` does **not** converge to `{0, 1}` in `NonemptyChabautyCloseds ℝ` (because `1`
misses odd indices, so `1 ∉ seqSetLiminf`). -/
theorem not_tendsto_evenPairOddZero :
    ¬ Tendsto evenPairOddZero atTop (𝓝 (singleton (0 : ℝ) ⊔ singleton (1 : ℝ))) := by
  intro hTend
  have hHit := (tendsto_nhds_iff.mp hTend).2 (Metric.ball (1 : ℝ) (1 / 2)) Metric.isOpen_ball
    ⟨1, by simp, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp hHit
  obtain ⟨z, hzA, hzBall⟩ := hk (2 * k + 1) (by omega)
  have hOdd : ¬ Even (2 * k + 1) := by
    rintro ⟨m, hm⟩
    omega
  simp only [evenPairOddZero_odd hOdd, coe_singleton, Set.mem_singleton_iff] at hzA
  subst hzA
  rw [Metric.mem_ball, Real.dist_eq] at hzBall
  norm_num at hzBall

/-- Sharpness of the `Metric.hausdorffEDist ≠ ⊤` guard in `tendsto_of_tendsto_hausdorffDist_zero`:
taking `A n = {0}` and `B = Set.univ` yields `Metric.hausdorffDist (A n) B = 0 → 0` (by Mathlib's
totalized `ENNReal.toReal ⊤ = 0`), yet `A` does not converge to `B` in
`NonemptyChabautyCloseds ℝ`. -/
theorem not_tendsto_singleton_zero_top_real :
    Tendsto (fun _ : ℕ ↦
        Metric.hausdorffDist ((singleton (0 : ℝ) : NonemptyChabautyCloseds ℝ) : Set ℝ)
          ((⊤ : NonemptyChabautyCloseds ℝ) : Set ℝ)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun _ : ℕ ↦ singleton (0 : ℝ)) atTop (𝓝 (⊤ : NonemptyChabautyCloseds ℝ)) := by
  have hed : Metric.hausdorffEDist ({(0 : ℝ)} : Set ℝ) Set.univ = ⊤ := by
    rw [Metric.hausdorffEDist_comm]
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt (Metric.hausdorffEDist (Set.univ : Set ℝ) {(0 : ℝ)}).toReal
    have hle : ((n : ℝ≥0∞)) ≤ Metric.hausdorffEDist (Set.univ : Set ℝ) {(0 : ℝ)} := by
      calc
        (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := by simp
        _ = edist (n : ℝ) 0 := by simp [edist_dist]
        _ = Metric.infEDist (n : ℝ) {(0 : ℝ)} := Metric.infEDist_singleton.symm
        _ ≤ Metric.hausdorffEDist (Set.univ : Set ℝ) {(0 : ℝ)} :=
          Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ (n : ℝ))
    have hlt : Metric.hausdorffEDist (Set.univ : Set ℝ) {(0 : ℝ)} < (n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hne]
      simpa only [ENNReal.ofReal_natCast] using
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hn)).mpr hn
    exact hlt.not_ge hle
  refine ⟨?_, ?_⟩
  · have hdist : Metric.hausdorffDist ({(0 : ℝ)} : Set ℝ) Set.univ = 0 := by
      simp [Metric.hausdorffDist, hed]
    simp [coe_singleton, coe_top, hdist]
  · intro hTend
    have hHit := (tendsto_nhds_iff.mp hTend).2 (Metric.ball (1 : ℝ) (1 / 2)) Metric.isOpen_ball
      ⟨1, mem_top 1, Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨_, z, hz0, hzBall⟩ := hHit.exists
    rw [coe_singleton, Set.mem_singleton_iff] at hz0
    subst hz0
    rw [Metric.mem_ball, Real.dist_eq] at hzBall
    norm_num at hzBall

/-- Escaping-point two-point sequence `{0, n}` in `NonemptyChabautyCloseds ℂ`. -/
noncomputable def zeroNatPairComplex (n : ℕ) : NonemptyChabautyCloseds ℂ :=
  singleton (0 : ℂ) ⊔ singleton (n : ℂ)

/-- Definitional unfolding of `NonemptyChabautyCloseds.zeroNatPairComplex`. -/
theorem zeroNatPairComplex_def (n : ℕ) :
    zeroNatPairComplex n = singleton (0 : ℂ) ⊔ singleton (n : ℂ) := rfl

@[simp, grind =] theorem coe_zeroNatPairComplex (n : ℕ) :
    (zeroNatPairComplex n : Set ℂ) = {(0 : ℂ), (n : ℂ)} := by
  rw [zeroNatPairComplex, coe_sup, coe_singleton, coe_singleton, Set.singleton_union]

/-- Separation witness on `ℂ`: `{0, n} → {0}` in `NonemptyChabautyCloseds ℂ`, while
`Metric.hausdorffDist {0, n} {0} = n → ∞`. -/
theorem tendsto_zeroNatPairComplex_and_tendsto_hausdorffDist_atTop :
    Tendsto zeroNatPairComplex atTop (𝓝 (singleton (0 : ℂ))) ∧
      Tendsto (fun n ↦ Metric.hausdorffDist (zeroNatPairComplex n : Set ℂ)
        (singleton (0 : ℂ) : Set ℂ)) atTop atTop := by
  have hTend : Tendsto zeroNatPairComplex atTop (𝓝 (singleton (0 : ℂ))) := by
    rw [tendsto_nhds_iff]
    refine ⟨fun K hK hDisj ↦ ?_, fun U _ hU ↦ ?_⟩
    · have h0K : (0 : ℂ) ∉ K := by simpa using hDisj.symm
      obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      obtain ⟨N, hN⟩ := exists_nat_gt R
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [coe_zeroNatPairComplex, Set.disjoint_left]
      rintro x (rfl | rfl) hxK
      · exact h0K hxK
      · have hle : (n : ℝ) ≤ R := by
          simpa [Metric.mem_closedBall, Complex.dist_eq] using hKR hxK
        exact (hN.trans_le (Nat.cast_le.mpr hn)).not_ge hle
    · obtain ⟨x, hx0, hxU⟩ := hU
      rw [coe_singleton, Set.mem_singleton_iff] at hx0
      subst hx0
      exact Eventually.of_forall fun n ↦ ⟨0, by simp, hxU⟩
  refine ⟨hTend, ?_⟩
  have hEq : (fun n ↦ Metric.hausdorffDist (zeroNatPairComplex n : Set ℂ)
      (singleton (0 : ℂ) : Set ℂ)) = (fun n : ℕ ↦ (n : ℝ)) := by
    ext n
    rw [coe_zeroNatPairComplex, coe_singleton]
    simpa using hausdorffDist_zero_nat_pair_generic (1 : ℂ) (by simp) n
  rw [hEq]
  exact tendsto_natCast_atTop_atTop

end RealAndComplexWitnesses

end NonemptyChabautyCloseds

end TopologicalSpace
