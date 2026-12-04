module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Separation.PerfectlyNormal

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Metrizable.Basic

/-!
# Sequence Dominance, Haleš's Monotone Bound, and Quasi-Normal Convergence

This module develops Baire-space sequence dominance properties, Haleš's measurable and continuous
monotone-decay bound, quasi-normal convergence (`TendstoQuasiNormally`), $QN$-spaces
(`IsQNSpace`), and the unconditional Tsaban–Zdomskyy characterization on perfectly normal spaces.

## Main declarations

- `Topology.IsDominatingSeq`, `Topology.IsFinitelyDominatingSeq`, `Topology.IsEventuallyBoundedSeq`,
  `Topology.isDominatingSeq_iff_le`, `Topology.not_isDominatingSeq_iff`,
  `Topology.isFinitelyDominatingSeq_iff_le`, `Topology.not_isFinitelyDominatingSeq_iff`,
  `Topology.isEventuallyBoundedSeq_iff_lt`, `Topology.not_isEventuallyBoundedSeq_iff`
- `Topology.realSeqToNatSeq`, `Topology.measurable_realSeqToNatSeq`,
  `Topology.forall_measurable_real_not_isDominatingSeq_iff_nat`,
  `Topology.forall_measurable_real_not_isFinitelyDominatingSeq_iff_nat`,
  `Topology.forall_measurable_real_isEventuallyBoundedSeq_iff_nat`
- `Topology.halesMonotoneSeries`, `Topology.halesMonotoneBound`,
  `Topology.lt_one_of_halesMonotoneBound_lt`,
  `Topology.measurable_halesMonotoneSeries`, `Topology.measurable_halesMonotoneBound`,
  `Topology.continuous_halesMonotoneSeries`, `Topology.continuous_halesMonotoneBound`,
  `Topology.exists_measurable_pos_bound_of_antitone_tendsto{_lt}`,
  `Topology.exists_continuous_pos_bound_of_antitone_tendsto{_lt}`
- `Topology.TendstoQuasiNormally`, `Topology.IsQNSpace`, `Topology.isQNSpace_of_countable`,
  `Topology.isQNSpace_of_forall_measurable_nat_isEventuallyBoundedSeq`,
  `Topology.isQNSpace_iff_forall_borelMeasurable_nat_isEventuallyBoundedSeq`,
  `Topology.isQNSpace_iff_forall_borelMeasurable_real_isEventuallyBoundedSeq`
- Positive/negative witnesses: `Topology.isDominatingSeq_univ_nat`,
  `Topology.exists_isFinitelyDominatingSeq_not_isDominatingSeq_nat`,
  `Topology.exists_not_isEventuallyBoundedSeq_not_isFinitelyDominatingSeq_nat`,
  `Topology.tendstoQuasiNormally_inv_nat_mul_min_one_abs_real`, `Topology.isQNSpace_nat`,
  `Topology.not_isQNSpace_baire`,
  `Topology.exists_continuous_tendsto_zero_not_tendstoQuasiNormally_baire`
-/

public section

open Filter Set
open scoped Topology

namespace Topology

/-! ### Baire-space sequence dominance -/

section SequenceDominance

section Preorder
variable {α : Type*} [Preorder α]

/-- A subset `Y ⊆ (ℕ → α)` is *dominating* if every `g : ℕ → α` is eventually strictly
dominated by some `f ∈ Y`. -/
def IsDominatingSeq (Y : Set (ℕ → α)) : Prop :=
  ∀ g : ℕ → α, ∃ f ∈ Y, ∀ᶠ n in atTop, g n < f n

/-- A subset `Y ⊆ (ℕ → α)` is *finitely dominating* if for every `g : ℕ → α` there is a finite
subset `B ⊆ Y` whose pointwise maximum eventually strictly exceeds `g`. -/
def IsFinitelyDominatingSeq (Y : Set (ℕ → α)) : Prop :=
  ∀ g : ℕ → α, ∃ B : Finset (ℕ → α), (B : Set (ℕ → α)) ⊆ Y ∧
    ∀ᶠ n in atTop, ∃ f ∈ B, g n < f n

/-- A subset `Y ⊆ (ℕ → α)` is *eventually bounded* if some `g : ℕ → α` eventually bounds every
`f ∈ Y` from above. -/
def IsEventuallyBoundedSeq (Y : Set (ℕ → α)) : Prop :=
  ∃ g : ℕ → α, ∀ f ∈ Y, ∀ᶠ n in atTop, f n ≤ g n

theorem isDominatingSeq_def (Y : Set (ℕ → α)) :
    IsDominatingSeq Y = ∀ g : ℕ → α, ∃ f ∈ Y, ∀ᶠ n in atTop, g n < f n := by rfl

@[simp, grind =]
theorem isDominatingSeq_iff {Y : Set (ℕ → α)} :
    IsDominatingSeq Y ↔ ∀ g : ℕ → α, ∃ f ∈ Y, ∀ᶠ n in atTop, g n < f n := Iff.rfl

theorem isFinitelyDominatingSeq_def (Y : Set (ℕ → α)) :
    IsFinitelyDominatingSeq Y = ∀ g : ℕ → α, ∃ B : Finset (ℕ → α), (B : Set (ℕ → α)) ⊆ Y ∧
      ∀ᶠ n in atTop, ∃ f ∈ B, g n < f n := by rfl

@[simp, grind =]
theorem isFinitelyDominatingSeq_iff {Y : Set (ℕ → α)} :
    IsFinitelyDominatingSeq Y ↔ ∀ g : ℕ → α, ∃ B : Finset (ℕ → α), (B : Set (ℕ → α)) ⊆ Y ∧
      ∀ᶠ n in atTop, ∃ f ∈ B, g n < f n := Iff.rfl

theorem isEventuallyBoundedSeq_def (Y : Set (ℕ → α)) :
    IsEventuallyBoundedSeq Y = ∃ g : ℕ → α, ∀ f ∈ Y, ∀ᶠ n in atTop, f n ≤ g n := by rfl

@[simp, grind =]
theorem isEventuallyBoundedSeq_iff {Y : Set (ℕ → α)} :
    IsEventuallyBoundedSeq Y ↔ ∃ g : ℕ → α, ∀ f ∈ Y, ∀ᶠ n in atTop, f n ≤ g n := Iff.rfl

/-- Dominance is upward-closed under set inclusion. -/
theorem IsDominatingSeq.mono {Y Z : Set (ℕ → α)} (h : IsDominatingSeq Y) (hYZ : Y ⊆ Z) :
    IsDominatingSeq Z := fun g ↦ let ⟨f, hfY, hfg⟩ := h g; ⟨f, hYZ hfY, hfg⟩

/-- Finite dominance is upward-closed under set inclusion. -/
theorem IsFinitelyDominatingSeq.mono {Y Z : Set (ℕ → α)} (h : IsFinitelyDominatingSeq Y)
    (hYZ : Y ⊆ Z) : IsFinitelyDominatingSeq Z :=
  fun g ↦ let ⟨B, hBY, hBg⟩ := h g; ⟨B, hBY.trans hYZ, hBg⟩

/-- Eventual boundedness is downward-closed under set inclusion. -/
theorem IsEventuallyBoundedSeq.mono {Y Z : Set (ℕ → α)} (h : IsEventuallyBoundedSeq Z)
    (hYZ : Y ⊆ Z) : IsEventuallyBoundedSeq Y := let ⟨g, hg⟩ := h; ⟨g, fun f hf ↦ hg f (hYZ hf)⟩

/-- Every dominating set of sequences is finitely dominating. -/
theorem IsDominatingSeq.isFinitelyDominatingSeq {Y : Set (ℕ → α)} (h : IsDominatingSeq Y) :
    IsFinitelyDominatingSeq Y := fun g ↦ by
  obtain ⟨f, hfY, hfg⟩ := h g
  exact ⟨{f}, by simpa using hfY, hfg.mono fun _ hn ↦ ⟨f, by simp, hn⟩⟩

/-- No eventually bounded set of sequences is finitely dominating. -/
theorem IsEventuallyBoundedSeq.not_isFinitelyDominatingSeq {Y : Set (ℕ → α)}
    (h : IsEventuallyBoundedSeq Y) : ¬ IsFinitelyDominatingSeq Y := fun hfd ↦ by
  obtain ⟨g, hg⟩ := h; obtain ⟨B, hBY, hBg⟩ := hfd g
  obtain ⟨n, ⟨f, hfB, hlt⟩, hle⟩ :=
    (hBg.and ((Filter.eventually_all_finset B).2 fun f hfB ↦ hg f (hBY hfB))).exists
  exact lt_irrefl (g n) (hlt.trans_le (hle f hfB))

/-- No eventually bounded set of sequences is dominating. -/
theorem IsEventuallyBoundedSeq.not_isDominatingSeq {Y : Set (ℕ → α)}
    (h : IsEventuallyBoundedSeq Y) : ¬ IsDominatingSeq Y :=
  fun hd ↦ h.not_isFinitelyDominatingSeq hd.isFinitelyDominatingSeq

/-- In a preorder without maximal elements (in particular `ℕ` or `ℝ`), dominance with strict `<`
is equivalent to dominance with weak `≤`. -/
theorem isDominatingSeq_iff_le [NoMaxOrder α] {Y : Set (ℕ → α)} :
    IsDominatingSeq Y ↔ ∀ g : ℕ → α, ∃ f ∈ Y, ∀ᶠ n in atTop, g n ≤ f n := by
  refine ⟨fun h g ↦ let ⟨f, hf, hfg⟩ := h g; ⟨f, hf, hfg.mono fun _ hn ↦ hn.le⟩, fun h g ↦ ?_⟩
  choose g' hg' using fun n ↦ exists_gt (g n)
  obtain ⟨f, hfY, hfg⟩ := h g'
  exact ⟨f, hfY, hfg.mono fun n hn ↦ (hg' n).trans_le hn⟩

/-- In a preorder without maximal elements (in particular `ℕ` or `ℝ`), finite dominance with
strict `<` is equivalent to finite dominance with weak `≤`. -/
theorem isFinitelyDominatingSeq_iff_le [NoMaxOrder α] {Y : Set (ℕ → α)} :
    IsFinitelyDominatingSeq Y ↔ ∀ g : ℕ → α, ∃ B : Finset (ℕ → α), (B : Set (ℕ → α)) ⊆ Y ∧
      ∀ᶠ n in atTop, ∃ f ∈ B, g n ≤ f n := by
  refine ⟨fun h g ↦ let ⟨B, hB, hBg⟩ := h g; ⟨B, hB, hBg.mono fun _ ⟨f, hf, hn⟩ ↦ ⟨f, hf, hn.le⟩⟩,
    fun h g ↦ ?_⟩
  choose g' hg' using fun n ↦ exists_gt (g n)
  obtain ⟨B, hBY, hBg⟩ := h g'
  exact ⟨B, hBY, hBg.mono fun n ⟨f, hfB, hn⟩ ↦ ⟨f, hfB, (hg' n).trans_le hn⟩⟩

/-- In a preorder without maximal elements, eventual boundedness with `≤` is equivalent to
eventual strict boundedness with `<`. -/
theorem isEventuallyBoundedSeq_iff_lt [NoMaxOrder α] {Y : Set (ℕ → α)} :
    IsEventuallyBoundedSeq Y ↔ ∃ g : ℕ → α, ∀ f ∈ Y, ∀ᶠ n in atTop, f n < g n := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨g, fun f hfY ↦ (hg f hfY).mono fun _ hn ↦ hn.le⟩⟩
  choose g' hg' using fun n ↦ exists_gt (g n)
  exact ⟨g', fun f hfY ↦ (hg f hfY).mono fun n hn ↦ hn.trans_lt (hg' n)⟩

end Preorder

section LinearOrder
variable {α : Type*} [LinearOrder α]

/-- Negation characterization of dominance in a linear order. -/
theorem not_isDominatingSeq_iff {Y : Set (ℕ → α)} :
    ¬ IsDominatingSeq Y ↔ ∃ g : ℕ → α, ∀ f ∈ Y, ∃ᶠ n in atTop, f n ≤ g n := by
  rw [isDominatingSeq_iff]; push Not; rfl

/-- Negation characterization of finite dominance in a linear order. -/
theorem not_isFinitelyDominatingSeq_iff {Y : Set (ℕ → α)} :
    ¬ IsFinitelyDominatingSeq Y ↔ ∃ g : ℕ → α, ∀ B : Finset (ℕ → α), (B : Set (ℕ → α)) ⊆ Y →
      ∃ᶠ n in atTop, ∀ f ∈ B, f n ≤ g n := by rw [isFinitelyDominatingSeq_iff]; push Not; rfl

/-- Negation characterization of eventual boundedness in a linear order. -/
theorem not_isEventuallyBoundedSeq_iff {Y : Set (ℕ → α)} :
    ¬ IsEventuallyBoundedSeq Y ↔ ∀ g : ℕ → α, ∃ f ∈ Y, ∃ᶠ n in atTop, g n < f n := by
  rw [isEventuallyBoundedSeq_iff]; push Not; rfl

end LinearOrder

/-- Canonical Borel measurable rounding map `(ℕ → ℝ) → (ℕ → ℕ)` sending `f` to
`n ↦ (⌊f n⌋ + 1).toNat`, strictly dominating `f` coordinatewise. -/
noncomputable def realSeqToNatSeq (f : ℕ → ℝ) (n : ℕ) : ℕ := (⌊f n⌋ + 1).toNat

theorem realSeqToNatSeq_def (f : ℕ → ℝ) :
    realSeqToNatSeq f = fun n ↦ (⌊f n⌋ + 1).toNat := by rfl

@[simp, grind =]
theorem realSeqToNatSeq_apply (f : ℕ → ℝ) (n : ℕ) :
    realSeqToNatSeq f n = (⌊f n⌋ + 1).toNat := by rfl

/-- Every coordinate `f n` is strictly bounded above by `(realSeqToNatSeq f n : ℝ)`. -/
theorem lt_realSeqToNatSeq (f : ℕ → ℝ) (n : ℕ) : f n < (realSeqToNatSeq f n : ℝ) :=
  (Int.lt_floor_add_one (f n)).trans_le (by exact_mod_cast Int.self_le_toNat (⌊f n⌋ + 1))

/-- The coordinatewise rounding map `realSeqToNatSeq : (ℕ → ℝ) → (ℕ → ℕ)` is Borel measurable. -/
theorem measurable_realSeqToNatSeq : Measurable realSeqToNatSeq :=
  Measurable.of_eval fun n ↦ (measurable_from_top (f := fun z : ℤ ↦ (z + 1).toNat)).comp
    (Int.measurable_floor.comp (measurable_pi_apply n))

private lemma measurable_natSeqToRealSeq : Measurable (fun (f : ℕ → ℕ) (n : ℕ) ↦ (f n : ℝ)) :=
  Measurable.of_eval fun n ↦ measurable_from_top.comp (measurable_pi_apply n)

/-- Non-dominance pulls back from `realSeqToNatSeq '' Y` to `Y : Set (ℕ → ℝ)`. -/
theorem not_isDominatingSeq_of_realSeqToNatSeq_image {Y : Set (ℕ → ℝ)}
    (h : ¬ IsDominatingSeq (realSeqToNatSeq '' Y)) : ¬ IsDominatingSeq Y := by
  rw [not_isDominatingSeq_iff] at h ⊢; obtain ⟨g, hg⟩ := h
  exact ⟨fun n ↦ (g n : ℝ), fun f hfY ↦ (hg _ ⟨f, hfY, rfl⟩).mono fun n hn ↦
    (lt_realSeqToNatSeq f n).le.trans (Nat.cast_le.2 hn)⟩

/-- Non-finite-dominance pulls back from `realSeqToNatSeq '' Y` to `Y : Set (ℕ → ℝ)`. -/
theorem not_isFinitelyDominatingSeq_of_realSeqToNatSeq_image {Y : Set (ℕ → ℝ)}
    (h : ¬ IsFinitelyDominatingSeq (realSeqToNatSeq '' Y)) : ¬ IsFinitelyDominatingSeq Y := by
  classical
  rw [not_isFinitelyDominatingSeq_iff] at h ⊢; obtain ⟨g, hg⟩ := h
  refine ⟨fun n ↦ (g n : ℝ), fun B hBY ↦ ?_⟩
  have hsub : ((B.image realSeqToNatSeq : Finset (ℕ → ℕ)) : Set (ℕ → ℕ)) ⊆
      realSeqToNatSeq '' Y := fun _ hu ↦ by
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨f, hfB, rfl⟩; exact ⟨f, hBY hfB, rfl⟩
  exact (hg (B.image realSeqToNatSeq) hsub).mono fun n hn f hfB ↦
    (lt_realSeqToNatSeq f n).le.trans (Nat.cast_le.2 (hn _ (Finset.mem_image_of_mem _ hfB)))

/-- Eventual boundedness pulls back from `realSeqToNatSeq '' Y` to `Y : Set (ℕ → ℝ)`. -/
theorem isEventuallyBoundedSeq_of_realSeqToNatSeq_image {Y : Set (ℕ → ℝ)}
    (h : IsEventuallyBoundedSeq (realSeqToNatSeq '' Y)) : IsEventuallyBoundedSeq Y :=
  let ⟨g, hg⟩ := h
  ⟨fun n ↦ (g n : ℝ), fun f hfY ↦ (hg _ ⟨f, hfY, rfl⟩).mono fun n hn ↦
    (lt_realSeqToNatSeq f n).le.trans (Nat.cast_le.2 hn)⟩

/-- For any measurable space `X`, every measurable map `X → ℕ → ℝ` has non-dominating range iff
every measurable map `X → ℕ → ℕ` has non-dominating range. -/
theorem forall_measurable_real_not_isDominatingSeq_iff_nat {X : Type*} [MeasurableSpace X] :
    (∀ f : X → ℕ → ℝ, Measurable f → ¬ IsDominatingSeq (range f)) ↔
      (∀ g : X → ℕ → ℕ, Measurable g → ¬ IsDominatingSeq (range g)) := by
  refine ⟨fun hR g hg ↦ ?_, fun hN f hf ↦ not_isDominatingSeq_of_realSeqToNatSeq_image
    (range_comp _ _ ▸ hN (realSeqToNatSeq ∘ f) (measurable_realSeqToNatSeq.comp hf))⟩
  have h1 := hR (fun x n ↦ (g x n : ℝ)) (measurable_natSeqToRealSeq.comp hg)
  rw [not_isDominatingSeq_iff] at h1 ⊢; obtain ⟨b, hb⟩ := h1
  refine ⟨realSeqToNatSeq b, ?_⟩; rintro _ ⟨x, rfl⟩
  exact (hb _ ⟨x, rfl⟩).mono fun n hn ↦ Nat.cast_le.1 (hn.trans_lt (lt_realSeqToNatSeq b n)).le

/-- For any measurable space `X`, every measurable map `X → ℕ → ℝ` has non-finitely-dominating
range iff every measurable map `X → ℕ → ℕ` has non-finitely-dominating range. -/
theorem forall_measurable_real_not_isFinitelyDominatingSeq_iff_nat {X : Type*} [MeasurableSpace X] :
    (∀ f : X → ℕ → ℝ, Measurable f → ¬ IsFinitelyDominatingSeq (range f)) ↔
      (∀ g : X → ℕ → ℕ, Measurable g → ¬ IsFinitelyDominatingSeq (range g)) := by
  classical
  refine ⟨fun hR g hg ↦ ?_, fun hN f hf ↦ not_isFinitelyDominatingSeq_of_realSeqToNatSeq_image
    (range_comp _ _ ▸ hN (realSeqToNatSeq ∘ f) (measurable_realSeqToNatSeq.comp hf))⟩
  let ι : (ℕ → ℕ) → (ℕ → ℝ) := fun u n ↦ (u n : ℝ)
  have h1 := hR (ι ∘ g) (measurable_natSeqToRealSeq.comp hg)
  rw [not_isFinitelyDominatingSeq_iff] at h1 ⊢; obtain ⟨b, hb⟩ := h1
  refine ⟨realSeqToNatSeq b, fun B hBg ↦ ?_⟩
  have hsub : ((B.image ι : Finset (ℕ → ℝ)) : Set (ℕ → ℝ)) ⊆ range (ι ∘ g) := fun _ hu ↦ by
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨v, hvB, rfl⟩
    rcases hBg hvB with ⟨x, rfl⟩; exact ⟨x, rfl⟩
  exact (hb (B.image ι) hsub).mono fun n hn v hvB ↦ Nat.cast_le.1
    ((hn (ι v) (Finset.mem_image_of_mem ι hvB)).trans_lt (lt_realSeqToNatSeq b n)).le

/-- For any measurable space `X`, every measurable map `X → ℕ → ℝ` has eventually bounded range
iff every measurable map `X → ℕ → ℕ` has eventually bounded range. -/
theorem forall_measurable_real_isEventuallyBoundedSeq_iff_nat {X : Type*} [MeasurableSpace X] :
    (∀ f : X → ℕ → ℝ, Measurable f → IsEventuallyBoundedSeq (range f)) ↔
      (∀ g : X → ℕ → ℕ, Measurable g → IsEventuallyBoundedSeq (range g)) := by
  refine ⟨fun hR g hg ↦ ?_, fun hN f hf ↦ isEventuallyBoundedSeq_of_realSeqToNatSeq_image
    (range_comp _ _ ▸ hN (realSeqToNatSeq ∘ f) (measurable_realSeqToNatSeq.comp hf))⟩
  obtain ⟨b, hb⟩ := hR (fun x n ↦ (g x n : ℝ)) (measurable_natSeqToRealSeq.comp hg)
  refine ⟨realSeqToNatSeq b, ?_⟩; rintro _ ⟨x, rfl⟩
  exact (hb _ ⟨x, rfl⟩).mono fun n hn ↦ Nat.cast_le.1 (hn.trans_lt (lt_realSeqToNatSeq b n)).le

end SequenceDominance

/-! ### Haleš's monotone series and bound -/

section HalesBound

variable {X : Type*}

/-- Haleš's dyadic series `∑' n, 2⁻¹ ^ n * min 1 (f n x)` associated to `f : ℕ → X → ℝ`. -/
noncomputable def halesMonotoneSeries (f : ℕ → X → ℝ) (x : X) : ℝ :=
  ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * min 1 (f n x)

/-- Haleš's strictly positive bound `max 1 (-logb 2 (2 - halesMonotoneSeries f x))` bounding the
decay index of a non-negative antitone null sequence `f`. -/
noncomputable def halesMonotoneBound (f : ℕ → X → ℝ) (x : X) : ℝ :=
  max 1 (-Real.logb 2 (2 - halesMonotoneSeries f x))

theorem halesMonotoneSeries_def (f : ℕ → X → ℝ) (x : X) :
    halesMonotoneSeries f x = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n * min 1 (f n x) := by rfl

theorem halesMonotoneBound_def (f : ℕ → X → ℝ) (x : X) :
    halesMonotoneBound f x = max 1 (-Real.logb 2 (2 - halesMonotoneSeries f x)) := by rfl

@[simp] theorem halesMonotoneSeries_zero (x : X) : halesMonotoneSeries (0 : ℕ → X → ℝ) x = 0 := by
  simp [halesMonotoneSeries_def]

@[simp] theorem halesMonotoneBound_zero (x : X) : halesMonotoneBound (0 : ℕ → X → ℝ) x = 1 := by
  rw [halesMonotoneBound_def, halesMonotoneSeries_zero, sub_zero,
    Real.logb_self_eq_one (by norm_num)]; norm_num

private lemma summable_inv_two_pow : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n := by
  simpa [one_div] using summable_geometric_two

private lemma tsum_inv_two_pow : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by
  simpa [one_div] using tsum_geometric_two

/-- The terms of Haleš's series are summable whenever `f n x ≥ 0` for all `n`. -/
theorem halesMonotoneSeries_summable {f : ℕ → X → ℝ} {x : X} (hnonneg : ∀ n, 0 ≤ f n x) :
    Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * min 1 (f n x) :=
  summable_inv_two_pow.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (le_min zero_le_one (hnonneg n)))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))

/-- Haleš's series is non-negative whenever `f n x ≥ 0` for all `n`. -/
theorem halesMonotoneSeries_nonneg {f : ℕ → X → ℝ} {x : X} (hnonneg : ∀ n, 0 ≤ f n x) :
    0 ≤ halesMonotoneSeries f x :=
  tsum_nonneg fun n ↦ mul_nonneg (by positivity) (le_min zero_le_one (hnonneg n))

/-- Haleš's series is strictly less than `2` whenever `f n x ≥ 0` and `∃ n, f n x < 1`. -/
theorem halesMonotoneSeries_lt_two {f : ℕ → X → ℝ} {x : X}
    (hnonneg : ∀ n, 0 ≤ f n x) (hlt : ∃ n, f n x < 1) : halesMonotoneSeries f x < 2 := by
  obtain ⟨n₀, hn₀⟩ := hlt
  exact ((halesMonotoneSeries_summable hnonneg).tsum_lt_tsum (i := n₀)
    (fun n ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ (f n x)))
    (mul_lt_of_lt_one_right (by positivity) ((min_le_right _ _).trans_lt hn₀))
    summable_inv_two_pow).trans_eq tsum_inv_two_pow

/-- Haleš's bound is always at least `1`. -/
theorem one_le_halesMonotoneBound (f : ℕ → X → ℝ) (x : X) : 1 ≤ halesMonotoneBound f x :=
  le_max_left _ _

/-- Haleš's bound is always strictly positive. -/
theorem halesMonotoneBound_pos (f : ℕ → X → ℝ) (x : X) : 0 < halesMonotoneBound f x :=
  zero_lt_one.trans_le (one_le_halesMonotoneBound f x)

/-- Core decay estimate for Haleš's bound: if `n ↦ f n x` is antitone, non-negative, and tends to
`0`, then `halesMonotoneBound f x < n` implies `f n x < 1`. -/
theorem lt_one_of_halesMonotoneBound_lt {f : ℕ → X → ℝ} {x : X} {n : ℕ}
    (hanti : Antitone fun k ↦ f k x) (hnonneg : ∀ k, 0 ≤ f k x)
    (hlim : Tendsto (fun k ↦ f k x) atTop (𝓝 0)) (hbn : halesMonotoneBound f x < n) :
    f n x < 1 := by
  by_contra hge; push Not at hge
  have hlt2 := halesMonotoneSeries_lt_two hnonneg ((tendsto_order.1 hlim).2 1 zero_lt_one).exists
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ k = 2 - (2 : ℝ)⁻¹ ^ n := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1), pow_succ']; ring
  have hterm : ∀ k ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ k = (2 : ℝ)⁻¹ ^ k * min 1 (f k x) :=
    fun k hk ↦ by
      rw [min_eq_left (hge.trans (hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))), mul_one]
  have hsum_le : 2 - (2 : ℝ)⁻¹ ^ n ≤ halesMonotoneSeries f x := by
    rw [← hsum_eq, halesMonotoneSeries_def, Finset.sum_congr rfl hterm]
    exact (halesMonotoneSeries_summable hnonneg).sum_le_tsum (Finset.range (n + 1))
      fun k _ ↦ mul_nonneg (by positivity) (le_min zero_le_one (hnonneg k))
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith)
    (by linarith : 2 - halesMonotoneSeries f x ≤ (2 : ℝ)⁻¹ ^ n)
  have h2 : Real.logb 2 ((2 : ℝ)⁻¹ ^ n) = -(n : ℝ) := by
    rw [Real.logb_pow, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]; ring
  have hn_le : (n : ℝ) ≤ halesMonotoneBound f x :=
    (show (n : ℝ) ≤ -Real.logb 2 (2 - halesMonotoneSeries f x) by linarith).trans (le_max_right _ _)
  linarith

/-- Haleš's series is measurable whenever every `f n` is measurable and non-negative. -/
theorem measurable_halesMonotoneSeries [MeasurableSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ n, Measurable (f n)) (hnonneg : ∀ n x, 0 ≤ f n x) :
    Measurable (halesMonotoneSeries f) :=
  measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ k ∈ Finset.range N, (2 : ℝ)⁻¹ ^ k * min 1 (f k x))
    (fun _ ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_const.min (hf k)))
    (tendsto_pi_nhds.2 fun x ↦
      (halesMonotoneSeries_summable (fun n ↦ hnonneg n x)).hasSum.tendsto_sum_nat)

/-- Haleš's bound is measurable whenever every `f n` is measurable and non-negative. -/
theorem measurable_halesMonotoneBound [MeasurableSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ n, Measurable (f n)) (hnonneg : ∀ n x, 0 ≤ f n x) :
    Measurable (halesMonotoneBound f) :=
  measurable_const.max (((Real.measurable_log.comp
    (measurable_const.sub (measurable_halesMonotoneSeries hf hnonneg))).div_const _).neg)

/-- Haleš's series is continuous whenever every `f n` is continuous and non-negative. -/
theorem continuous_halesMonotoneSeries [TopologicalSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ n, Continuous (f n)) (hnonneg : ∀ n x, 0 ≤ f n x) :
    Continuous (halesMonotoneSeries f) :=
  continuous_tsum (fun n ↦ continuous_const.mul (continuous_const.min (hf n)))
    summable_inv_two_pow fun n x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by positivity) (le_min zero_le_one (hnonneg n x)))]
      exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

/-- Haleš's bound is continuous whenever every `f n` is continuous, non-negative, and eventually
drops below `1` at every point. -/
theorem continuous_halesMonotoneBound [TopologicalSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ n, Continuous (f n)) (hnonneg : ∀ n x, 0 ≤ f n x) (hlt : ∀ x, ∃ n, f n x < 1) :
    Continuous (halesMonotoneBound f) :=
  continuous_const.max ((((continuous_const.sub (continuous_halesMonotoneSeries hf hnonneg)).log
    fun x ↦ ne_of_gt (sub_pos.2 (halesMonotoneSeries_lt_two (fun n ↦ hnonneg n x)
      (hlt x)))).div_const (Real.log 2)).neg)

/-- **Haleš's Monotone Bound Lemma** (measurable form). -/
theorem exists_measurable_pos_bound_of_antitone_tendsto [MeasurableSpace X]
    {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n)) (hanti : ∀ x, Antitone fun n ↦ f n x)
    (hnonneg : ∀ n x, 0 ≤ f n x) (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, 0 < h x) ∧ ∀ x (n : ℕ), h x < n → f n x < 1 :=
  ⟨halesMonotoneBound f, measurable_halesMonotoneBound hf hnonneg, halesMonotoneBound_pos f,
    fun x _ hbn ↦ lt_one_of_halesMonotoneBound_lt (hanti x) (fun k ↦ hnonneg k x) (hlim x) hbn⟩

/-- **Haleš's Monotone Bound Lemma** (measurable `ε`-threshold form). -/
theorem exists_measurable_pos_bound_of_antitone_tendsto_lt [MeasurableSpace X]
    {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n)) (hanti : ∀ x, Antitone fun n ↦ f n x)
    (hnonneg : ∀ n x, 0 ≤ f n x) (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X → ℝ, Measurable h ∧ (∀ x, 0 < h x) ∧ ∀ x (n : ℕ), h x < n → f n x < ε :=
  let ⟨h, hmeas, hpos, hbd⟩ := exists_measurable_pos_bound_of_antitone_tendsto
    (f := fun n x ↦ f n x / ε) (fun n ↦ (hf n).div_const ε)
    (fun x _ _ hmn ↦ div_le_div_of_nonneg_right (hanti x hmn) hε.le)
    (fun n x ↦ div_nonneg (hnonneg n x) hε.le)
    (fun x ↦ by simpa [zero_div] using (hlim x).div_const ε)
  ⟨h, hmeas, hpos, fun x n hbn ↦ (div_lt_one hε).1 (hbd x n hbn)⟩

/-- **Haleš's Monotone Bound Lemma** (continuous form). -/
theorem exists_continuous_pos_bound_of_antitone_tendsto [TopologicalSpace X]
    {f : ℕ → X → ℝ} (hf : ∀ n, Continuous (f n)) (hanti : ∀ x, Antitone fun n ↦ f n x)
    (hnonneg : ∀ n x, 0 ≤ f n x) (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    ∃ h : X → ℝ, Continuous h ∧ (∀ x, 0 < h x) ∧ ∀ x (n : ℕ), h x < n → f n x < 1 :=
  ⟨halesMonotoneBound f,
    continuous_halesMonotoneBound hf hnonneg
      (fun x ↦ ((tendsto_order.1 (hlim x)).2 1 zero_lt_one).exists),
    halesMonotoneBound_pos f,
    fun x _ hbn ↦ lt_one_of_halesMonotoneBound_lt (hanti x) (fun k ↦ hnonneg k x) (hlim x) hbn⟩

/-- **Haleš's Monotone Bound Lemma** (continuous `ε`-threshold form). -/
theorem exists_continuous_pos_bound_of_antitone_tendsto_lt [TopologicalSpace X]
    {f : ℕ → X → ℝ} (hf : ∀ n, Continuous (f n)) (hanti : ∀ x, Antitone fun n ↦ f n x)
    (hnonneg : ∀ n x, 0 ≤ f n x) (hlim : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X → ℝ, Continuous h ∧ (∀ x, 0 < h x) ∧ ∀ x (n : ℕ), h x < n → f n x < ε :=
  let ⟨h, hcont, hpos, hbd⟩ := exists_continuous_pos_bound_of_antitone_tendsto
    (f := fun n x ↦ f n x / ε) (fun n ↦ (hf n).div_const ε)
    (fun x _ _ hmn ↦ div_le_div_of_nonneg_right (hanti x hmn) hε.le)
    (fun n x ↦ div_nonneg (hnonneg n x) hε.le)
    (fun x ↦ by simpa [zero_div] using (hlim x).div_const ε)
  ⟨h, hcont, hpos, fun x n hbn ↦ (div_lt_one hε).1 (hbd x n hbn)⟩

end HalesBound

/-! ### Quasi-normal convergence, $QN$-spaces, and the Tsaban–Zdomskyy theorem -/

section QuasiNormal

/-- A sequence of real functions `f : ℕ → X → ℝ` *converges quasi-normally* to `g : X → ℝ` if
there exists `ε : ℕ → ℝ` tending to `0` such that `∀ x, ∀ᶠ n, |f n x - g x| ≤ ε n`. -/
def TendstoQuasiNormally {X : Type*} (f : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ x : X, ∀ᶠ n in atTop, |f n x - g x| ≤ ε n

/-- A topological space `X` is a *$QN$-space* if every sequence of continuous real functions on `X`
converging pointwise to `0` converges quasi-normally to `0`. -/
def IsQNSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
    (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) → TendstoQuasiNormally f 0

theorem tendstoQuasiNormally_def {X : Type*} (f : ℕ → X → ℝ) (g : X → ℝ) :
    TendstoQuasiNormally f g =
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ x : X, ∀ᶠ n in atTop, |f n x - g x| ≤ ε n := by
  rfl

@[simp, grind =]
theorem tendstoQuasiNormally_iff {X : Type*} {f : ℕ → X → ℝ} {g : X → ℝ} :
    TendstoQuasiNormally f g ↔
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ x : X, ∀ᶠ n in atTop, |f n x - g x| ≤ ε n := Iff.rfl

theorem isQNSpace_def (X : Type*) [TopologicalSpace X] :
    IsQNSpace X = ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) → TendstoQuasiNormally f 0 := by rfl

@[simp, grind =]
theorem isQNSpace_iff (X : Type*) [TopologicalSpace X] :
    IsQNSpace X ↔ ∀ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) →
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) → TendstoQuasiNormally f 0 := Iff.rfl

/-- Quasi-normal convergence implies pointwise convergence. -/
theorem TendstoQuasiNormally.tendsto_pointwise {X : Type*} {f : ℕ → X → ℝ} {g : X → ℝ}
    (h : TendstoQuasiNormally f g) (x : X) : Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  obtain ⟨ε, hε, hle⟩ := h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using
    squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (hle x) hε

/-- A sequence eventually agreeing pointwise with `g` converges quasi-normally to `g`. -/
theorem tendstoQuasiNormally_of_eventually_eq {X : Type*} {f : ℕ → X → ℝ} {g : X → ℝ}
    (h : ∀ x : X, ∀ᶠ n in atTop, f n x = g x) : TendstoQuasiNormally f g :=
  ⟨0, tendsto_const_nhds, fun x ↦ (h x).mono fun _ hn ↦ by simp [hn]⟩

private def strictMonoMajorant (b₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => b₀ 0
  | k + 1 => max (strictMonoMajorant b₀ k + 1) (b₀ (k + 1))

private lemma tendstoQuasiNormally_zero_of_bound {X : Type*} {f : ℕ → X → ℝ} (b₀ : ℕ → ℕ)
    (h : ∀ x : X, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ n ≥ strictMonoMajorant b₀ j, |f n x| ≤ 1 / (j + 1 : ℝ)) :
    TendstoQuasiNormally f 0 := by
  classical
  let b : ℕ → ℕ := strictMonoMajorant b₀
  have hb : StrictMono b :=
    strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hex : ∀ n : ℕ, ∃ m : ℕ, n < b m := fun n ↦
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hb.id_le (n + 1))⟩
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hex n) - 1
  have hle_idx : ∀ {j n : ℕ}, b j ≤ n → j ≤ idx n := fun hjn ↦
    Nat.le_sub_one_of_lt (hb.lt_iff_lt.1 (hjn.trans_lt (Nat.find_spec (hex _))))
  have hb_idx_le : ∀ {n : ℕ}, b 0 ≤ n → b (idx n) ≤ n := fun {n} h0n ↦ by
    have hne : Nat.find (hex n) ≠ 0 := fun h0 ↦ by
      have := Nat.find_spec (hex n); rw [h0] at this; omega
    exact Nat.le_of_not_lt (Nat.find_min (hex n) (Nat.sub_lt (Nat.pos_of_ne_zero hne) one_pos))
  refine ⟨fun n ↦ 1 / (idx n + 1 : ℝ), Metric.tendsto_atTop.2 fun δ hδ ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    refine ⟨b M, fun n hn ↦ ?_⟩
    have := hle_idx hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (show (1 : ℝ) / (idx n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) by gcongr).trans_lt hM
  · obtain ⟨j₀, hj₀⟩ := h x
    exact eventually_atTop.2 ⟨b j₀, fun n hn ↦ by
      rw [Pi.zero_apply, sub_zero]
      exact hj₀ (idx n) (hle_idx hn) n (hb_idx_le ((hb.monotone (Nat.zero_le j₀)).trans hn))⟩

private lemma le_strictMonoMajorant (b₀ : ℕ → ℕ) (k : ℕ) : b₀ k ≤ strictMonoMajorant b₀ k := by
  cases k with | zero => exact le_rfl | succ _ => exact le_max_right _ _

/-- Every countable topological space is a $QN$-space. -/
theorem isQNSpace_of_countable (X : Type*) [TopologicalSpace X] [Countable X] : IsQNSpace X := by
  intro f _ hlim
  rcases isEmpty_or_nonempty X with _ | _
  · exact ⟨0, tendsto_const_nhds, fun x ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat X
    have hM : ∀ k j : ℕ, ∃ M : ℕ, ∀ n ≥ M, |f n (e j)| ≤ 1 / (k + 1 : ℝ) := fun k j ↦
      let ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hlim (e j)) (1 / (k + 1 : ℝ)) (by positivity)
      ⟨M, fun n hn ↦ by simpa [Real.dist_eq] using (hM n hn).le⟩
    choose M hM using hM
    let b₀ : ℕ → ℕ := fun k ↦ (Finset.range (k + 1)).sup (M k)
    refine tendstoQuasiNormally_zero_of_bound b₀ fun x ↦ ?_
    obtain ⟨j₀, rfl⟩ := he x
    refine ⟨j₀, fun j hj n hn ↦ hM j j₀ n (((Finset.le_sup (f := M j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans (le_strictMonoMajorant b₀ j)).trans hn)⟩

/-- Sufficient condition for `IsQNSpace X` requiring only `[OpensMeasurableSpace X]`: if every
measurable map `X → ℕ → ℕ` has eventually bounded range, then `X` is a $QN$-space. -/
theorem isQNSpace_of_forall_measurable_nat_isEventuallyBoundedSeq {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (h : ∀ g : X → ℕ → ℕ, Measurable g → IsEventuallyBoundedSeq (range g)) : IsQNSpace X := by
  classical
  intro f hf hlim
  have hex : ∀ x : X, ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, |f n x| ≤ 1 / (k + 1 : ℝ) := fun x k ↦
    let ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hlim x) (1 / (k + 1 : ℝ)) (by positivity)
    ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).le⟩
  let g : X → ℕ → ℕ := fun x k ↦ Nat.find (hex x k)
  have hg_le : ∀ k m : ℕ, MeasurableSet {x : X | g x k ≤ m} := fun k m ↦ by
    have heq : {x : X | g x k ≤ m} = ⋂ n ≥ m, {x : X | |f n x| ≤ 1 / (k + 1 : ℝ)} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun hgm n hmn ↦ Nat.find_spec (hex x k) n (hgm.trans hmn),
        fun hall ↦ Nat.find_min' (hex x k) hall⟩
    exact heq ▸ (isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_Iic.preimage (hf n).abs).measurableSet
  have hg_meas : Measurable g := Measurable.of_eval fun k ↦ measurable_to_countable fun x₀ ↦ by
    rcases hgx : g x₀ k with _ | m
    · simpa [show (fun x ↦ g x k) ⁻¹' {0} = {x : X | g x k ≤ 0} by ext; simp] using hg_le k 0
    · have : (fun x ↦ g x k) ⁻¹' {m + 1} = {x : X | g x k ≤ m + 1} \ {x : X | g x k ≤ m} := by
        ext x; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]; omega
      exact this ▸ (hg_le k (m + 1)).diff (hg_le k m)
  obtain ⟨b₀, hb₀⟩ := h g hg_meas
  refine tendstoQuasiNormally_zero_of_bound b₀ fun x ↦ ?_
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (hb₀ (g x) ⟨x, rfl⟩)
  exact ⟨j₀, fun j hj n hn ↦
    Nat.find_spec (hex x j) n (((hj₀ j hj).trans (le_strictMonoMajorant b₀ j)).trans hn)⟩

/-! #### Internal machinery for the forward direction of Tsaban–Zdomskyy -/

private lemma tendsto_inv_two_pow_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma exists_forall_ge_lt_of_tendsto_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, a n < ε :=
  let ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha ε hε
  ⟨N, fun n hn ↦ (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN n hn)⟩

private lemma pair_ge_of_proj_gt (e : ℕ ≃ ℕ × ℕ) (π : ℕ × ℕ → ℕ) (L : ℕ) (p : ℕ × ℕ)
    (hp : ((Finset.range L).image fun m ↦ π (e m)).sup id < π p) : L ≤ e.symm p := by
  by_contra hlt; push Not at hlt
  exact absurd hp (not_lt.2 (Finset.le_sup (f := id)
    (Finset.mem_image.2 ⟨e.symm p, Finset.mem_range.2 hlt, by simp⟩)))

private lemma snd_ge_of_gt_biUnion_sup (e : ℕ ≃ ℕ × ℕ) (K : ℕ) (N : ℕ → ℕ) {m : ℕ}
    (hm : ((Finset.range K).biUnion fun k ↦
      (Finset.range (N k)).image fun n ↦ e.symm (k, n)).sup id < m)
    (hk : (e m).1 < K) : N (e m).1 ≤ (e m).2 := by
  by_contra hlt; push Not at hlt
  exact absurd hm (not_lt.2 (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨(e m).1,
    Finset.mem_range.2 hk, Finset.mem_image.2 ⟨(e m).2, Finset.mem_range.2 hlt, by simp⟩⟩)))

private lemma sheaf_amalgamation {X : Type*} [TopologicalSpace X] (hQN : IsQNSpace X)
    {u : ℕ → ℕ → X → ℝ} (hu_cont : ∀ k n, Continuous (u k n))
    (hu_ev : ∀ k x, ∀ᶠ n in atTop, u k n x ≤ (2 : ℝ)⁻¹ ^ (n + 2)) :
    ∃ M : ℕ → ℕ, (∀ k, k ≤ M k) ∧
      ∀ x : X, ∀ᶠ k in atTop, ∀ n ≥ M k, u k n x ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let h : ℕ → ℕ → X → ℝ := fun k n x ↦
    (1 / (k + 1 : ℝ)) * min 1 ((2 : ℝ) ^ (n + 2) * max 0 (u k n x - (2 : ℝ)⁻¹ ^ (n + 2)))
  have hh_nonneg : ∀ k n x, 0 ≤ h k n x := fun _ _ _ ↦
    mul_nonneg (by positivity) (le_min zero_le_one (mul_nonneg (by positivity) (le_max_left _ _)))
  let p : ℕ → X → ℝ := fun m x ↦ h (e m).1 (e m).2 x
  have hp_cont : ∀ m, Continuous (p m) := fun _ ↦ continuous_const.mul (continuous_const.min
    (continuous_const.mul (continuous_const.max ((hu_cont _ _).sub continuous_const))))
  have hp_lim : ∀ x, Tendsto (fun m ↦ p m x) atTop (𝓝 0) := fun x ↦
    Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      choose N hN using fun k ↦ eventually_atTop.1 (hu_ev k x)
      refine ⟨((Finset.range K).biUnion fun k ↦
        (Finset.range (N k)).image fun n ↦ e.symm (k, n)).sup id + 1, fun m hm ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh_nonneg _ _ _)]
      by_cases hk : K ≤ (e m).1
      · exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans_lt
          ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hK)
      · have hmax0 : max (0 : ℝ) (u (e m).1 (e m).2 x - (2 : ℝ)⁻¹ ^ ((e m).2 + 2)) = 0 :=
          max_eq_left (sub_nonpos.2 (hN _ _
            (snd_ge_of_gt_biUnion_sup e K N (Nat.lt_of_succ_le hm) (not_le.1 hk))))
        have hp0 : p m x = 0 := by dsimp only [p, h]; rw [hmax0]; simp
        linarith
  obtain ⟨δ, hδ_lim, hδ_le⟩ := hQN p hp_cont hp_lim
  choose L hL using fun k : ℕ ↦
    exists_forall_ge_lt_of_tendsto_zero hδ_lim (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
  let M : ℕ → ℕ := fun k ↦ max k (((Finset.range (L k)).image fun m ↦ (e m).2).sup id + 1)
  refine ⟨M, fun k ↦ le_max_left _ _, fun x ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hδ_le x)
  refine eventually_atTop.2
    ⟨((Finset.range m₀).image fun m ↦ (e m).1).sup id + 1, fun k hk n hn ↦ ?_⟩
  have h1 : h k n x ≤ δ (e.symm (k, n)) := by
    have := hm₀ _ (pair_ge_of_proj_gt e Prod.fst m₀ (k, n) (Nat.lt_of_succ_le hk))
    rw [Pi.zero_apply, sub_zero, abs_of_nonneg (hh_nonneg _ _ _)] at this; simpa [p] using this
  have hLk := pair_ge_of_proj_gt e Prod.snd (L k) (k, n)
    (Nat.lt_of_succ_le ((le_max_right _ _).trans hn))
  have hmin_lt : min (1 : ℝ) ((2 : ℝ) ^ (n + 2) * max 0 (u k n x - (2 : ℝ)⁻¹ ^ (n + 2))) < 1 :=
    lt_of_mul_lt_mul_left (by simpa [h] using h1.trans_lt (hL k _ hLk))
      (by positivity : (0 : ℝ) ≤ 1 / (k + 1 : ℝ))
  have hprod_lt : (2 : ℝ) ^ (n + 2) * max 0 (u k n x - (2 : ℝ)⁻¹ ^ (n + 2)) < 1 := by
    by_contra hge; push Not at hge; rw [min_eq_left hge] at hmin_lt; exact lt_irrefl _ hmin_lt
  have hdiff_lt : u k n x - (2 : ℝ)⁻¹ ^ (n + 2) < (2 : ℝ)⁻¹ ^ (n + 2) :=
    (le_max_right _ _).trans_lt (lt_of_mul_lt_mul_left (by simpa [← mul_pow] using hprod_lt)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 2)))
  have hhalf : (2 : ℝ)⁻¹ ^ (n + 2) + (2 : ℝ)⁻¹ ^ (n + 2) = (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [pow_succ (2 : ℝ)⁻¹ (n + 1)]; ring
  linarith

private def IsQNAble {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ f : ℕ → X → ℝ, (∀ n, Continuous (f n)) ∧ (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
    TendstoQuasiNormally f (A.indicator 1)

private lemma isQNAble_of_isClosed {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {F : Set X} (hF : IsClosed F) : IsQNAble F := by
  obtain ⟨ψ, hψ_zero, hψ_Icc⟩ :=
    perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance F hF
  refine ⟨fun n x ↦ max 0 (1 - (n + 1 : ℝ) * ψ x),
    fun _ ↦ continuous_const.max (continuous_const.sub (continuous_const.mul ψ.continuous)),
    fun _ x ↦ ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [(hψ_Icc x).1])⟩,
    tendstoQuasiNormally_of_eventually_eq fun x ↦ ?_⟩
  by_cases hx : x ∈ F
  · have hψ0 : ψ x = 0 := by simpa using (hψ_zero ▸ hx : x ∈ ψ ⁻¹' {0})
    exact Eventually.of_forall fun _ ↦ by simp [hψ0, indicator_of_mem hx]
  · have hψ_pos : 0 < ψ x :=
      lt_of_le_of_ne (hψ_Icc x).1 fun h0 ↦ hx (by rw [hψ_zero]; simpa using h0.symm)
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / ψ x)
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have := (div_le_iff₀ hψ_pos).1 (hN.trans (Nat.cast_le.2 hn))
    simp [indicator_of_notMem hx, max_eq_left (sub_nonpos.2 (by nlinarith : 1 ≤ (n + 1 : ℝ) * ψ x))]

private lemma isQNAble_compl {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsQNAble A) : IsQNAble Aᶜ := by
  obtain ⟨f, hf_cont, hf_Icc, ε, hε, hle⟩ := hA
  refine ⟨fun n x ↦ 1 - f n x, fun n ↦ continuous_const.sub (hf_cont n),
    fun n x ↦ ⟨by linarith [(hf_Icc n x).2], by linarith [(hf_Icc n x).1]⟩,
    ε, hε, fun x ↦ (hle x).mono fun n hn ↦ ?_⟩
  by_cases hx : x ∈ A
  · have hxc : x ∉ Aᶜ := not_not.2 hx
    simpa [indicator_of_mem hx, indicator_of_notMem hxc, abs_sub_comm] using hn
  · have hxc : x ∈ Aᶜ := hx
    simpa [indicator_of_notMem hx, indicator_of_mem hxc] using hn

private lemma isQNAble_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : IsQNAble A) (hB : IsQNAble B) : IsQNAble (A ∪ B) := by
  obtain ⟨f, hf_cont, hf_Icc, ε₁, hε₁, hle₁⟩ := hA
  obtain ⟨g, hg_cont, hg_Icc, ε₂, hε₂, hle₂⟩ := hB
  refine ⟨fun n x ↦ max (f n x) (g n x), fun n ↦ (hf_cont n).max (hg_cont n),
    fun n x ↦ ⟨le_max_of_le_left (hf_Icc n x).1, max_le (hf_Icc n x).2 (hg_Icc n x).2⟩,
    fun n ↦ max (ε₁ n) (ε₂ n), by simpa using hε₁.max hε₂, fun x ↦
      ((hle₁ x).and (hle₂ x)).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hind : (A ∪ B).indicator (1 : X → ℝ) x = max (A.indicator 1 x) (B.indicator 1 x) := by
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hmax : ∀ a b c d : ℝ, |max a b - max c d| ≤ max |a - c| |b - d| := fun a b c d ↦ by
    rw [abs_le]; constructor <;> cases le_total a b <;> cases le_total c d <;>
      simp_all [abs_le, le_max_iff] <;> grind
  exact hind ▸ (hmax _ _ _ _).trans (max_le_max hn₁ hn₂)

private lemma exists_continuous_Icc_eventually_abs_sub_indicator_le {X : Type*} [TopologicalSpace X]
    (hQN : IsQNSpace X) {A : ℕ → Set X} (hA : ∀ k, IsQNAble (A k)) :
    ∃ F : ℕ → X → ℝ, (∀ k, Continuous (F k)) ∧ (∀ k x, F k x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x : X, ∀ᶠ k in atTop, |F k x - (A k).indicator 1 x| ≤ (2 : ℝ)⁻¹ ^ k := by
  choose f hf_cont hf_Icc hf_qn using hA
  choose ε hε_lim hε_le using hf_qn
  choose M₀ hM₀ using fun k n : ℕ ↦
    exists_forall_ge_lt_of_tendsto_zero (hε_lim k) (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 4))
  let φ : ℕ → ℕ → ℕ := fun k n ↦ max n (M₀ k n)
  let g : ℕ → ℕ → X → ℝ := fun k n x ↦ f k (φ k n) x
  have hg_ev : ∀ k x, ∀ᶠ n in atTop, |g k n x - (A k).indicator 1 x| ≤ (2 : ℝ)⁻¹ ^ (n + 4) :=
    fun k x ↦ ((tendsto_atTop_mono (fun n ↦ le_max_left n (M₀ k n)) tendsto_id).eventually
      (hε_le k x)).mono fun n hn ↦ hn.trans (hM₀ k n _ (le_max_right _ _)).le
  have hu_ev : ∀ k x, ∀ᶠ n in atTop, |g k n x - g k (n + 1) x| ≤ (2 : ℝ)⁻¹ ^ (n + 2) :=
    fun k x ↦ ((hg_ev k x).and ((tendsto_add_atTop_nat 1).eventually (hg_ev k x))).mono
      fun n ⟨hn₁, hn₂⟩ ↦ by
        have htri : |g k n x - g k (n + 1) x| ≤
            |g k n x - (A k).indicator 1 x| + |g k (n + 1) x - (A k).indicator 1 x| := by
          simpa [abs_sub_comm (g k (n + 1) x)] using
            abs_sub_le (g k n x) ((A k).indicator 1 x) (g k (n + 1) x)
        have h1 : (2 : ℝ)⁻¹ ^ (n + 4) = (2 : ℝ)⁻¹ ^ 2 * (2 : ℝ)⁻¹ ^ (n + 2) := by ring
        have h2 : (2 : ℝ)⁻¹ ^ (n + 5) = (2 : ℝ)⁻¹ ^ 3 * (2 : ℝ)⁻¹ ^ (n + 2) := by ring
        have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 2) := by positivity
        nlinarith
  obtain ⟨M, hM_ge, hM_ev⟩ := sheaf_amalgamation hQN
    (u := fun k n x ↦ |g k n x - g k (n + 1) x|)
    (fun k n ↦ ((hf_cont k (φ k n)).sub (hf_cont k (φ k (n + 1)))).abs) hu_ev
  refine ⟨fun k x ↦ g k (M k) x, fun k ↦ hf_cont k (φ k (M k)),
    fun k x ↦ hf_Icc k (φ k (M k)) x, fun x ↦ (hM_ev x).mono fun k hk ↦ ?_⟩
  have htele : ∀ d : ℕ,
      |g k (M k) x - g k (d + M k) x| ≤ (2 : ℝ)⁻¹ ^ (M k) - (2 : ℝ)⁻¹ ^ (d + M k) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := hk (d + M k) (Nat.le_add_left _ _)
      have htri := abs_sub_le (g k (M k) x) (g k (d + M k) x) (g k (d + M k + 1) x)
      have hhalf : (2 : ℝ)⁻¹ ^ (d + M k) - (2 : ℝ)⁻¹ ^ (d + M k + 1) =
          (2 : ℝ)⁻¹ ^ (d + M k + 1) := by rw [pow_succ (2 : ℝ)⁻¹ (d + M k)]; ring
      rw [show d + 1 + M k = d + M k + 1 by omega]; linarith
  have hqn_g : TendstoQuasiNormally (g k) ((A k).indicator 1) :=
    ⟨fun n ↦ (2 : ℝ)⁻¹ ^ (n + 4), tendsto_inv_two_pow_zero.comp (tendsto_add_atTop_nat 4), hg_ev k⟩
  exact (le_of_tendsto (tendsto_const_nhds.sub
    ((hqn_g.tendsto_pointwise x).comp (tendsto_add_atTop_nat (M k)))).abs
    (Eventually.of_forall fun d ↦ (htele d).trans (sub_le_self _ (by positivity)))).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hM_ge k))

private lemma isQNAble_iUnion {X : Type*} [TopologicalSpace X] (hQN : IsQNSpace X)
    {A : ℕ → Set X} (hA : ∀ k, IsQNAble (A k)) : IsQNAble (⋃ k, A k) := by
  let B : ℕ → Set X := fun k ↦ ⋃ i ≤ k, A i
  have hB_qn : ∀ k, IsQNAble (B k) := fun k ↦ by
    induction k with
    | zero => simpa [show B 0 = A 0 by ext; simp [B]] using hA 0
    | succ k ih =>
      have : B (k + 1) = B k ∪ A (k + 1) := by
        ext x; simp only [B, mem_iUnion, mem_union, exists_prop]
        exact ⟨fun ⟨i, hi, hxi⟩ ↦ (Nat.le_succ_iff.1 hi).imp (fun h ↦ ⟨i, h, hxi⟩)
          (fun h ↦ by subst h; exact hxi),
          fun h ↦ h.elim (fun ⟨i, hi, hxi⟩ ↦ ⟨i, Nat.le_succ_of_le hi, hxi⟩)
            (fun h ↦ ⟨k + 1, le_rfl, h⟩)⟩
      exact this ▸ isQNAble_union ih (hA (k + 1))
  obtain ⟨F, hF_cont, hF_Icc, hF_ev⟩ :=
    exists_continuous_Icc_eventually_abs_sub_indicator_le hQN hB_qn
  refine ⟨F, hF_cont, hF_Icc, fun k ↦ (2 : ℝ)⁻¹ ^ k, tendsto_inv_two_pow_zero, fun x ↦ ?_⟩
  have hind_ev : ∀ᶠ k in atTop, (B k).indicator (1 : X → ℝ) x = (⋃ j, A j).indicator 1 x := by
    by_cases hx : x ∈ ⋃ j, A j
    · obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hx
      refine eventually_atTop.2 ⟨j₀, fun k hk ↦ ?_⟩
      have hxBk : x ∈ B k := mem_iUnion.2 ⟨j₀, mem_iUnion.2 ⟨hk, hj₀⟩⟩
      rw [indicator_of_mem hxBk, indicator_of_mem hx]
    · exact Eventually.of_forall fun k ↦ by
        have hxBk : x ∉ B k := fun h ↦ by
          rcases mem_iUnion.1 h with ⟨i, hi⟩; rcases mem_iUnion.1 hi with ⟨_, hxi⟩
          exact hx (mem_iUnion.2 ⟨i, hxi⟩)
        rw [indicator_of_notMem hxBk, indicator_of_notMem hx]
  exact ((hF_ev x).and hind_ev).mono fun _ ⟨hk₁, hk₂⟩ ↦ hk₂ ▸ hk₁

private lemma isQNAble_of_measurableSet {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    [m₀ : MeasurableSpace X] [BorelSpace X] (hQN : IsQNSpace X) {s : Set X}
    (hs : @MeasurableSet X m₀ s) : IsQNAble s := by
  have hborel : m₀ = borel X := BorelSpace.measurable_eq
  let m : MeasurableSpace X :=
    { MeasurableSet' := IsQNAble, measurableSet_empty := isQNAble_of_isClosed isClosed_empty,
      measurableSet_compl := fun _ ↦ isQNAble_compl,
      measurableSet_iUnion := fun _ ↦ isQNAble_iUnion hQN }
  have hle : m₀ ≤ m := by
    rw [hborel, borel]
    exact MeasurableSpace.generateFrom_le fun U hU ↦ by
      change IsQNAble U; simpa using isQNAble_compl (isQNAble_of_isClosed hU.isClosed_compl)
  exact hle s hs

/-- **Tsaban–Zdomskyy Theorem (`ℕ → ℕ` form)**: a perfectly normal topological space `X` (with
its Borel `σ`-algebra) is a $QN$-space if and only if every Borel measurable map `X → ℕ → ℕ` has
eventually bounded range. -/
theorem isQNSpace_iff_forall_borelMeasurable_nat_isEventuallyBoundedSeq {X : Type*}
    [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsQNSpace X ↔ ∀ g : X → ℕ → ℕ, Measurable g → IsEventuallyBoundedSeq (range g) := by
  refine ⟨fun hQN g hg ↦ ?_, isQNSpace_of_forall_measurable_nat_isEventuallyBoundedSeq⟩
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let B : ℕ → ℕ → Set X := fun n m ↦ {x : X | m ≤ g x n}
  obtain ⟨F, hF_cont, hF_Icc, hF_ev⟩ := exists_continuous_Icc_eventually_abs_sub_indicator_le hQN
    (A := fun k ↦ B (e k).1 (e k).2) fun k ↦ isQNAble_of_measurableSet hQN
      (((measurable_pi_apply _).comp hg) (MeasurableSet.of_discrete (s := Ici (e k).2)))
  let p : ℕ → X → ℝ := fun k x ↦ (1 / ((e k).1 + 1 : ℝ)) * F k x
  have hp_nonneg : ∀ k x, 0 ≤ p k x := fun k x ↦ mul_nonneg (by positivity) (hF_Icc k x).1
  have hp_lim : ∀ x, Tendsto (fun k ↦ p k x) atTop (𝓝 0) := fun x ↦
    Metric.tendsto_atTop.2 fun ε hε ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hF_ev x)
      obtain ⟨k₂, hk₂⟩ := exists_forall_ge_lt_of_tendsto_zero tendsto_inv_two_pow_zero hε
      refine ⟨max (max k₁ k₂) (((Finset.range K).biUnion fun n ↦
        (Finset.range (g x n + 1)).image fun m ↦ e.symm (n, m)).sup id + 1), fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp_nonneg k x)]
      by_cases hnK : K ≤ (e k).1
      · exact ((mul_le_of_le_one_right (by positivity) (hF_Icc k x).2).trans
          (by gcongr : (1 : ℝ) / ((e k).1 + 1 : ℝ) ≤ 1 / (K + 1 : ℝ))).trans_lt hK
      · have hgt : g x (e k).1 < (e k).2 := Nat.lt_of_succ_le
          (snd_ge_of_gt_biUnion_sup e K (fun n ↦ g x n + 1)
            (Nat.lt_of_succ_le ((le_max_right _ _).trans hk)) (not_le.1 hnK))
        have hF_le : F k x ≤ (2 : ℝ)⁻¹ ^ k := by
          have := hk₁ k ((le_max_left _ _).trans ((le_max_left _ _).trans hk))
          rwa [indicator_of_notMem (not_le.2 hgt : x ∉ B (e k).1 (e k).2), sub_zero,
            abs_of_nonneg (hF_Icc k x).1] at this
        have hdiv_le : (1 : ℝ) / ((e k).1 + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        exact ((mul_le_mul_of_nonneg_right hdiv_le (hF_Icc k x).1).trans_eq (one_mul _)).trans_lt
          (hF_le.trans_lt (hk₂ k ((le_max_right _ _).trans ((le_max_left _ _).trans hk))))
  obtain ⟨δ, hδ_lim, hδ_le⟩ := hQN p (fun k ↦ continuous_const.mul (hF_cont k)) hp_lim
  choose L₁ hL₁ using fun n : ℕ ↦
    exists_forall_ge_lt_of_tendsto_zero hδ_lim (by positivity : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)))
  obtain ⟨L₂, hL₂⟩ := exists_forall_ge_lt_of_tendsto_zero tendsto_inv_two_pow_zero
    (by norm_num : (0 : ℝ) < 1 / 2)
  let L : ℕ → ℕ := fun n ↦ max (L₁ n) L₂
  refine ⟨fun n ↦ ((Finset.range (L n)).image fun k ↦ (e k).2).sup id, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((hF_ev x).and (hδ_le x))
  refine eventually_atTop.2
    ⟨((Finset.range k₁).image fun k ↦ (e k).1).sup id + 1, fun n hn ↦ ?_⟩
  by_contra hgt; push Not at hgt
  let k : ℕ := e.symm (n, g x n)
  obtain ⟨hFk, hpk⟩ := hk₁ k (pair_ge_of_proj_gt e Prod.fst k₁ (n, g x n) (Nat.lt_of_succ_le hn))
  have hk_geL : L n ≤ k := pair_ge_of_proj_gt e Prod.snd (L n) (n, g x n) hgt
  have hδk := hL₁ n k ((le_max_left _ _).trans hk_geL)
  have hpowk := hL₂ k ((le_max_right _ _).trans hk_geL)
  rw [indicator_of_mem (by simp [B, k] : x ∈ B (e k).1 (e k).2), Pi.one_apply] at hFk
  have hF_gt : (1 : ℝ) / 2 < F k x := by have := (abs_le.1 hFk).1; linarith
  have hp_gt : 1 / (2 * (n + 1 : ℝ)) < p k x := by
    have hmul := mul_lt_mul_of_pos_left hF_gt (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
    have heq : (1 : ℝ) / (n + 1 : ℝ) * (1 / 2) = 1 / (2 * (n + 1 : ℝ)) := by
      rw [one_div_mul_one_div, mul_comm]
    simpa [p, k, heq] using hmul
  have hp_le : p k x ≤ δ k := by
    rw [Pi.zero_apply, sub_zero, abs_of_nonneg (hp_nonneg k x)] at hpk; exact hpk
  linarith

/-- **Tsaban–Zdomskyy Theorem (`ℕ → ℝ` form)**: a perfectly normal topological space `X` (with
its Borel `σ`-algebra) is a $QN$-space if and only if every Borel measurable map `X → ℕ → ℝ` has
eventually bounded range. -/
theorem isQNSpace_iff_forall_borelMeasurable_real_isEventuallyBoundedSeq {X : Type*}
    [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X] :
    IsQNSpace X ↔ ∀ f : X → ℕ → ℝ, Measurable f → IsEventuallyBoundedSeq (range f) :=
  isQNSpace_iff_forall_borelMeasurable_nat_isEventuallyBoundedSeq.trans
    forall_measurable_real_isEventuallyBoundedSeq_iff_nat.symm

end QuasiNormal

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- `Set.univ : Set (ℕ → ℕ)` is dominating (positive witness on `ℕ → ℕ`). -/
theorem isDominatingSeq_univ_nat : IsDominatingSeq (univ : Set (ℕ → ℕ)) :=
  fun g ↦ ⟨fun n ↦ g n + 1, trivial, Eventually.of_forall fun n ↦ Nat.lt_succ_self (g n)⟩

/-- `Set.univ : Set (ℕ → ℕ)` is finitely dominating. -/
theorem isFinitelyDominatingSeq_univ_nat : IsFinitelyDominatingSeq (univ : Set (ℕ → ℕ)) :=
  isDominatingSeq_univ_nat.isFinitelyDominatingSeq

/-- The family of constant sequences in `ℕ → ℕ` is eventually bounded (by `id`). -/
theorem isEventuallyBoundedSeq_range_const_nat :
    IsEventuallyBoundedSeq (range fun (c : ℕ) (_ : ℕ) ↦ c) :=
  ⟨id, by rintro _ ⟨c, rfl⟩; exact eventually_atTop.2 ⟨c, fun _ hn ↦ hn⟩⟩

/-- Strict separation witness: there exists a subset of `ℕ → ℕ` that is finitely dominating
without being dominating. -/
theorem exists_isFinitelyDominatingSeq_not_isDominatingSeq_nat :
    ∃ Y : Set (ℕ → ℕ), IsFinitelyDominatingSeq Y ∧ ¬ IsDominatingSeq Y := by
  classical
  let Y : Set (ℕ → ℕ) := {f | ∀ n, Odd n → f n = 0} ∪ {f | ∀ n, Even n → f n = 0}
  refine ⟨Y, fun g ↦ ?_, not_isDominatingSeq_iff.2 ⟨fun _ ↦ 1, fun f hf ↦
    Filter.frequently_atTop.2 fun N ↦ hf.elim
      (fun ho ↦ ⟨2 * N + 1, by omega, by simp [ho (2 * N + 1) ⟨N, rfl⟩]⟩)
      (fun he ↦ ⟨2 * N, by omega, by simp [he (2 * N) ⟨N, by omega⟩]⟩)⟩⟩
  let f₁ : ℕ → ℕ := fun n ↦ if Even n then g n + 1 else 0
  let f₂ : ℕ → ℕ := fun n ↦ if Odd n then g n + 1 else 0
  refine ⟨{f₁, f₂}, fun u hu ↦ ?_, Eventually.of_forall fun n ↦ (Nat.even_or_odd n).elim
    (fun he ↦ ⟨f₁, by simp, by simp [f₁, he]⟩) (fun ho ↦ ⟨f₂, by simp, by simp [f₂, ho]⟩)⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · exact Or.inl fun n hn ↦ by simp [f₁, Nat.not_even_iff_odd.2 hn]
  · exact Or.inr fun n hn ↦ by simp [f₂, Nat.not_odd_iff_even.2 hn]

/-- Strict separation witness: some `Y ⊆ (ℕ → ℕ)` is neither eventually bounded nor finitely
dominating. -/
theorem exists_not_isEventuallyBoundedSeq_not_isFinitelyDominatingSeq_nat :
    ∃ Y : Set (ℕ → ℕ), ¬ IsEventuallyBoundedSeq Y ∧ ¬ IsFinitelyDominatingSeq Y := by
  classical
  refine ⟨{f : ℕ → ℕ | ∀ n, Odd n → f n = 0}, not_isEventuallyBoundedSeq_iff.2 fun g ↦ ?_,
    not_isFinitelyDominatingSeq_iff.2 ⟨fun _ ↦ 1, fun B hBY ↦ Filter.frequently_atTop.2 fun N ↦
      ⟨2 * N + 1, by omega, fun f hfB ↦ by simp [hBY hfB (2 * N + 1) ⟨N, rfl⟩]⟩⟩⟩
  exact ⟨fun n ↦ if Even n then g n + 1 else 0, fun n hn ↦ by simp [Nat.not_even_iff_odd.2 hn],
    Filter.frequently_atTop.2 fun N ↦ ⟨2 * N, by omega, by simp⟩⟩

/-- Nontrivial positive witness for `TendstoQuasiNormally` on `ℝ`. -/
theorem tendstoQuasiNormally_inv_nat_mul_min_one_abs_real :
    TendstoQuasiNormally (fun (n : ℕ) (x : ℝ) ↦ ((n : ℝ) + 1)⁻¹ * min 1 |x|) 0 := by
  refine ⟨fun n ↦ ((n : ℝ) + 1)⁻¹,
    by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
    fun x ↦ Eventually.of_forall fun n ↦ ?_⟩
  rw [Pi.zero_apply, sub_zero,
    abs_of_nonneg (mul_nonneg (by positivity) (le_min zero_le_one (abs_nonneg x)))]
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

/-- Positive `[Nontrivial]` witness for `IsQNSpace`: `ℕ` is a $QN$-space. -/
theorem isQNSpace_nat : IsQNSpace ℕ := isQNSpace_of_countable ℕ

/-- Negative `[Nontrivial]` witness for `IsQNSpace`: Baire space `ℕ → ℕ` is not a $QN$-space. -/
theorem not_isQNSpace_baire : ¬ IsQNSpace (ℕ → ℕ) := by
  rw [isQNSpace_iff_forall_borelMeasurable_nat_isEventuallyBoundedSeq]
  exact fun h ↦ (h id measurable_id).not_isDominatingSeq (by simpa using isDominatingSeq_univ_nat)

/-- Negative `[Nontrivial]` witness for `TendstoQuasiNormally`: some continuous sequence on Baire
space `ℕ → ℕ` tends pointwise to `0` without converging quasi-normally to `0`. -/
theorem exists_continuous_tendsto_zero_not_tendstoQuasiNormally_baire :
    ∃ f : ℕ → (ℕ → ℕ) → ℝ, (∀ n, Continuous (f n)) ∧
      (∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) ∧ ¬ TendstoQuasiNormally f 0 := by
  have h := not_isQNSpace_baire; rw [isQNSpace_iff] at h; push Not at h; exact h

end Witnesses
end Topology
