module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Defs
public import Mathlib.MeasureTheory.Measure.MutuallySingular

import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Covering
import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_3.Measurability
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Measure-Theoretic Maximal Theorems for D-Sequences

This module proves the local and global measure-theoretic weak-type `(1, 1)` maximal inequalities
and almost-everywhere finiteness / singular-measure vanishing theorems for D-sequences and
D'-sequences on locally compact groups (Hewitt–Ross Vol. II, §44, Theorems 44.11 and 44.13).

## Main declarations

- `MeasureTheory.IsBorelDSequence.measure_inter_lt_dSeqSupMaximalMeasure_le`: local weak-type
  maximal inequality for `dSeqSupMaximalMeasure`:
  `μ (B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}) ≤ C / α * ν ((B ∩ {x | α < ...}) * U 0)`.
- `MeasureTheory.IsBorelDSequence.measure_inter_lt_dSeqMaximalMeasure_le_tail` and
  `MeasureTheory.IsBorelDSequence.measure_inter_lt_dSeqMaximalMeasure_le`: tail-localized and
  zero-level local weak-type maximal inequalities for `dSeqMaximalMeasure`.
- `MeasureTheory.IsBorelDSequence.measure_inter_eq_top_dSeqSupMaximalMeasure` and
  `MeasureTheory.IsBorelDSequence.measure_inter_eq_top_dSeqMaximalMeasure`: local a.e. finiteness
  on `B` whenever `μ (B * U 0) < ⊤` and `ν (B * U 0) < ⊤`.
- `MeasureTheory.IsBorelDSequence.measure_lt_dSeqSupMaximalMeasure_le` and
  `MeasureTheory.IsBorelDSequence.measure_lt_dSeqMaximalMeasure_le`: global weak-type maximal
  inequalities on a second-countable locally compact Hausdorff group when `closure (U 0)` is
  compact.
- `MeasureTheory.IsBorelDSequence.ae_dSeqSupMaximalMeasure_lt_top` and
  `MeasureTheory.IsBorelDSequence.ae_dSeqMaximalMeasure_lt_top`: global a.e. finiteness for any
  locally finite measure `ν`.
- `MeasureTheory.IsDPrimeSequence.ae_dSeqMaximalMeasure_eq_zero_of_mutuallySingular`: if `{U_k}`
  is a D'-sequence with `closure (U 0)` compact and `ν ⟂ₘ μ` is locally finite, then
  `dSeqMaximalMeasure μ ν U x = 0` for `μ`-almost every `x`.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### Local measure-theoretic maximal inequalities -/

section LocalMeasureMaximal

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant] {U : ℕ → Set G} {C : ℝ≥0}

/-- Local weak-type maximal inequality for the supremum maximal operator `dSeqSupMaximalMeasure`
along a Borel D-sequence: for any set `B` with `μ (B * U 0) ≠ ⊤` and any `0 < α < ⊤`,
`μ (B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}) ≤ C / α * ν ((B ∩ {x | α < ...}) * U 0)`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqSupMaximalMeasure_le
    (hU : IsBorelDSequence μ U C) (ν : Measure G)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ (B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}) ≤
      (C : ℝ≥0∞) / α * ν ((B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}) * U 0) := by
  let A : Set G := B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}
  have hAU : μ (A * U 0) ≠ ⊤ :=
    ne_top_of_le_ne_top hBU (measure_mono (Set.mul_subset_mul_right Set.inter_subset_left))
  let F' : Set (Set G) :=
    {S : Set G | ∃ x ∈ A, ∃ k : ℕ, S = x • U k ∧ α * μ (U k) < ν (x • U k)}
  have hcov : ∀ x ∈ A, ∃ k : ℕ, x • U k ∈ F' := by
    intro x hx
    obtain ⟨k, hk⟩ := lt_dSeqSupMaximalMeasure_iff.1 hx.2
    have hlt : α * μ (U k) < ν (x • U k) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl (hU.measure_ne_zero k))
        (Or.inl (hU.measure_ne_top k))).1 hk
    exact ⟨k, x, hx, k, rfl, hlt⟩
  obtain ⟨I, x, k, hmem, hdisj, -, -, hmeas⟩ :=
    hU.toIsDSequence.exists_countable_disjoint_covering hAU hcov
  have hbound : ∀ a : I, α * μ (U (k a)) ≤ ν (x a • U (k a)) := by
    intro a
    obtain ⟨y, -, m, hEq, hlt⟩ := (hmem a a.2).2
    have hμeq : μ (U m) = μ (U (k a)) := by
      calc
        μ (U m) = μ (y • U m) := (measure_smul μ y (U m)).symm
        _ = μ (x a • U (k a)) := by rw [← hEq]
        _ = μ (U (k a)) := measure_smul μ (x a) (U (k a))
    rw [← hμeq, hEq]
    exact hlt.le
  have hdisjSub : Pairwise fun a b : I ↦ Disjoint (x a • U (k a)) (x b • U (k b)) :=
    fun a b hab ↦ hdisj a.2 b.2 (Subtype.coe_ne_coe.2 hab)
  have hmeasSub : ∀ a : I, MeasurableSet (x a • U (k a)) := fun a ↦
    (hU.measurableSet (k a)).const_smul (x a)
  have hsubAU : (⋃ a : I, x a • U (k a)) ⊆ A * U 0 := by
    refine iUnion_subset fun a ↦ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Set.mul_mem_mul (hmem a a.2).1 (hU.subset_zero (k a) hu)
  have htsum_le : α * ∑' a : I, μ (U (k a)) ≤ ν (A * U 0) := by
    calc
      α * ∑' a : I, μ (U (k a))
          = ∑' a : I, α * μ (U (k a)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' a : I, ν (x a • U (k a)) := tsum_le_tsum hbound
      _ = ν (⋃ a : I, x a • U (k a)) := (measure_iUnion hdisjSub hmeasSub).symm
      _ ≤ ν (A * U 0) := measure_mono hsubAU
  have hdiv : ∑' a : I, μ (U (k a)) ≤ ν (A * U 0) / α := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hα0) (Or.inl hαtop), mul_comm]
    exact htsum_le
  calc
    μ A ≤ (C : ℝ≥0∞) * ∑' a : I, μ (U (k a)) := hmeas
    _ ≤ (C : ℝ≥0∞) * (ν (A * U 0) / α) := mul_le_mul_right hdiv _
    _ = (C : ℝ≥0∞) / α * ν (A * U 0) := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          ring

/-- Weakened local weak-type maximal inequality for `dSeqSupMaximalMeasure`, bounding the
right-hand side by `ν (B * U 0)`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqSupMaximalMeasure_le_mul
    (hU : IsBorelDSequence μ U C) (ν : Measure G)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ (B ∩ {x | α < dSeqSupMaximalMeasure μ ν U x}) ≤
      (C : ℝ≥0∞) / α * ν (B * U 0) :=
  (hU.measure_inter_lt_dSeqSupMaximalMeasure_le ν hBU hα0 hαtop).trans <|
    mul_le_mul_right (measure_mono (Set.mul_subset_mul_right Set.inter_subset_left)) _

/-- Tail-localized local weak-type maximal inequality for `dSeqMaximalMeasure`: for every `m : ℕ`,
`μ (B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) ≤ C / α * ν ((B ∩ {x | α < ...}) * U m)`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqMaximalMeasure_le_tail
    (hU : IsBorelDSequence μ U C) (ν : Measure G)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) (m : ℕ) :
    μ (B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) ≤
      (C : ℝ≥0∞) / α * ν ((B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) * U m) := by
  let A : Set G := B ∩ {x | α < dSeqMaximalMeasure μ ν U x}
  have hshift : IsBorelDSequence μ (fun k ↦ U (k + m)) C := hU.shift m
  have hAU : μ (A * U m) ≠ ⊤ := by
    have hsub : A * U m ⊆ B * U 0 :=
      Set.mul_subset_mul Set.inter_subset_left (hU.subset_zero m)
    exact ne_top_of_le_ne_top hBU (measure_mono hsub)
  have hsubTail : A ⊆ A ∩ {x | α < dSeqSupMaximalMeasure μ ν (fun k ↦ U (k + m)) x} := by
    intro x hx
    refine ⟨hx, ?_⟩
    change α < dSeqSupMaximalMeasure μ ν (fun k ↦ U (k + m)) x
    rw [← dSeqTailMaximalMeasure_eq_shift]
    exact hx.2.trans_le (dSeqMaximalMeasure_le_tail μ ν U m x)
  have hmain :=
    hshift.measure_inter_lt_dSeqSupMaximalMeasure_le_mul ν (B := A) (by simpa using hAU) hα0 hαtop
  exact (measure_mono hsubTail).trans (by simpa using hmain)

/-- Local weak-type maximal inequality for `dSeqMaximalMeasure` at level `U 0`:
`μ (B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) ≤ C / α * ν ((B ∩ {x | α < ...}) * U 0)`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqMaximalMeasure_le
    (hU : IsBorelDSequence μ U C) (ν : Measure G)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ (B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) ≤
      (C : ℝ≥0∞) / α * ν ((B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) * U 0) :=
  hU.measure_inter_lt_dSeqMaximalMeasure_le_tail ν hBU hα0 hαtop 0

/-- Weakened local weak-type maximal inequality for `dSeqMaximalMeasure`, bounding the right-hand
side by `ν (B * U 0)`. -/
theorem IsBorelDSequence.measure_inter_lt_dSeqMaximalMeasure_le_mul
    (hU : IsBorelDSequence μ U C) (ν : Measure G)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ (B ∩ {x | α < dSeqMaximalMeasure μ ν U x}) ≤
      (C : ℝ≥0∞) / α * ν (B * U 0) :=
  (hU.measure_inter_lt_dSeqMaximalMeasure_le ν hBU hα0 hαtop).trans <|
    mul_le_mul_right (measure_mono (Set.mul_subset_mul_right Set.inter_subset_left)) _

/-- Local almost-everywhere finiteness of `dSeqSupMaximalMeasure`: if `μ (B * U 0) < ⊤` and
`ν (B * U 0) < ⊤`, then `dSeqSupMaximalMeasure μ ν U` is finite `μ`-a.e. on `B`. -/
theorem IsBorelDSequence.measure_inter_eq_top_dSeqSupMaximalMeasure
    (hU : IsBorelDSequence μ U C) (ν : Measure G)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) (hνBU : ν (B * U 0) ≠ ⊤) :
    μ (B ∩ {x | dSeqSupMaximalMeasure μ ν U x = ⊤}) = 0 := by
  have hle : ∀ n : ℕ,
      μ (B ∩ {x | dSeqSupMaximalMeasure μ ν U x = ⊤}) ≤
        (C : ℝ≥0∞) * ν (B * U 0) / ((n + 1 : ℕ) : ℝ≥0∞) := by
    intro n
    have hsub : B ∩ {x | dSeqSupMaximalMeasure μ ν U x = ⊤} ⊆
        B ∩ {x | ((n + 1 : ℕ) : ℝ≥0∞) < dSeqSupMaximalMeasure μ ν U x} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      change ((n + 1 : ℕ) : ℝ≥0∞) < dSeqSupMaximalMeasure μ ν U x
      rw [hx.2]
      exact ENNReal.natCast_lt_top (n + 1)
    have hbound :=
      hU.measure_inter_lt_dSeqSupMaximalMeasure_le_mul ν hBU
        (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)) (ENNReal.natCast_ne_top (n + 1))
    calc
      μ (B ∩ {x | dSeqSupMaximalMeasure μ ν U x = ⊤})
          ≤ (C : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) * ν (B * U 0) :=
            (measure_mono hsub).trans hbound
      _ = (C : ℝ≥0∞) * ν (B * U 0) / ((n + 1 : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            ring
  have htend :
      Tendsto (fun n : ℕ ↦ (C : ℝ≥0∞) * ν (B * U 0) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
    have hfin : (C : ℝ≥0∞) * ν (B * U 0) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hνBU
    have hinv : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa only [ENNReal.div_eq_inv_mul, mul_zero] using
      (ENNReal.Tendsto.const_mul hinv (Or.inr hfin)).congr fun n ↦ mul_comm _ _
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

/-- Local almost-everywhere finiteness of `dSeqMaximalMeasure`: if `μ (B * U 0) < ⊤` and
`ν (B * U 0) < ⊤`, then `dSeqMaximalMeasure μ ν U` is finite `μ`-a.e. on `B`. -/
theorem IsBorelDSequence.measure_inter_eq_top_dSeqMaximalMeasure
    (hU : IsBorelDSequence μ U C) (ν : Measure G)
    {B : Set G} (hBU : μ (B * U 0) ≠ ⊤) (hνBU : ν (B * U 0) ≠ ⊤) :
    μ (B ∩ {x | dSeqMaximalMeasure μ ν U x = ⊤}) = 0 := by
  have hsub : B ∩ {x | dSeqMaximalMeasure μ ν U x = ⊤} ⊆
      B ∩ {x | dSeqSupMaximalMeasure μ ν U x = ⊤} := by
    intro x hx
    refine ⟨hx.1, eq_top_iff.2 ?_⟩
    exact hx.2 ▸ dSeqMaximalMeasure_le_sup μ ν U x
  exact measure_mono_null hsub (hU.measure_inter_eq_top_dSeqSupMaximalMeasure ν hBU hνBU)

end LocalMeasureMaximal

/-! ### Global measure-theoretic maximal inequalities and singular-measure vanishing -/

section GlobalMeasureMaximal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
  {U : ℕ → Set G} {C : ℝ≥0}

/-- Global weak-type maximal inequality for `dSeqSupMaximalMeasure` when `closure (U 0)` is
compact: `μ {x | α < dSeqSupMaximalMeasure μ ν U x} ≤ C / α * ν Set.univ`. -/
theorem IsBorelDSequence.measure_lt_dSeqSupMaximalMeasure_le
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0))) (ν : Measure G)
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ {x | α < dSeqSupMaximalMeasure μ ν U x} ≤ (C : ℝ≥0∞) / α * ν Set.univ := by
  let K : CompactExhaustion G := CompactExhaustion.choice G
  set S : Set G := {x | α < dSeqSupMaximalMeasure μ ν U x}
  have hmono : Monotone fun n : ℕ ↦ K n ∩ S := fun m n hmn ↦
    Set.inter_subset_inter_left S (K.subset hmn)
  have hunion : (⋃ n : ℕ, K n ∩ S) = S := by
    rw [← Set.iUnion_inter, K.iUnion_eq, Set.univ_inter]
  rw [← hunion, hmono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  have hcomp : IsCompact (K n * closure (U 0)) := (K.isCompact n).mul hK
  have hμfin : μ (K n * U 0) ≠ ⊤ :=
    ne_top_of_le_ne_top hcomp.measure_lt_top.ne
      (measure_mono (Set.mul_subset_mul_left subset_closure))
  exact (hU.measure_inter_lt_dSeqSupMaximalMeasure_le_mul ν hμfin hα0 hαtop).trans <|
    mul_le_mul_right (measure_mono (Set.subset_univ _)) _

/-- Global weak-type maximal inequality for `dSeqMaximalMeasure` when `closure (U 0)` is
compact: `μ {x | α < dSeqMaximalMeasure μ ν U x} ≤ C / α * ν Set.univ`. -/
theorem IsBorelDSequence.measure_lt_dSeqMaximalMeasure_le
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0))) (ν : Measure G)
    {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤) :
    μ {x | α < dSeqMaximalMeasure μ ν U x} ≤ (C : ℝ≥0∞) / α * ν Set.univ := by
  have hsub : {x | α < dSeqMaximalMeasure μ ν U x} ⊆ {x | α < dSeqSupMaximalMeasure μ ν U x} :=
    fun x (hx : α < dSeqMaximalMeasure μ ν U x) ↦
      hx.trans_le (dSeqMaximalMeasure_le_sup μ ν U x)
  exact (measure_mono hsub).trans (hU.measure_lt_dSeqSupMaximalMeasure_le hK ν hα0 hαtop)

/-- Global almost-everywhere finiteness of `dSeqSupMaximalMeasure` for every locally finite
measure `ν` when `closure (U 0)` is compact. -/
theorem IsBorelDSequence.ae_dSeqSupMaximalMeasure_lt_top
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    (ν : Measure G) [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂μ, dSeqSupMaximalMeasure μ ν U x < ⊤ := by
  have hloc : IsLocallyNull μ {x | dSeqSupMaximalMeasure μ ν U x = ⊤} := by
    rw [isLocallyNull_iff_isCompact]
    intro L hL
    have hcomp : IsCompact (L * closure (U 0)) := hL.mul hK
    have hμfin : μ (L * U 0) ≠ ⊤ :=
      ne_top_of_le_ne_top hcomp.measure_lt_top.ne
        (measure_mono (Set.mul_subset_mul_left subset_closure))
    have hνfin : ν (L * U 0) ≠ ⊤ :=
      ne_top_of_le_ne_top hcomp.measure_lt_top.ne
        (measure_mono (Set.mul_subset_mul_left subset_closure))
    rw [Set.inter_comm]
    exact hU.measure_inter_eq_top_dSeqSupMaximalMeasure ν hμfin hνfin
  rw [ae_iff]
  simpa only [not_lt, top_le_iff] using hloc.measure_eq_zero

/-- Global almost-everywhere finiteness of `dSeqMaximalMeasure` for every locally finite
measure `ν` when `closure (U 0)` is compact. -/
theorem IsBorelDSequence.ae_dSeqMaximalMeasure_lt_top
    (hU : IsBorelDSequence μ U C) (hK : IsCompact (closure (U 0)))
    (ν : Measure G) [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂μ, dSeqMaximalMeasure μ ν U x < ⊤ :=
  (hU.ae_dSeqSupMaximalMeasure_lt_top hK ν).mono fun x hx ↦
    (dSeqMaximalMeasure_le_sup μ ν U x).trans_lt hx

/-- **Singular-measure vanishing for D'-sequences.**
If `{U_k}` is a D'-sequence with `closure (U 0)` compact on a second-countable locally compact
Hausdorff group and `ν` is a locally finite Borel measure mutually singular with respect to `μ`
(`ν ⟂ₘ μ`), then `dSeqMaximalMeasure μ ν U x = 0` for `μ`-almost every `x`. -/
theorem IsDPrimeSequence.ae_dSeqMaximalMeasure_eq_zero_of_mutuallySingular
    [T2Space G]
    (hU : IsDPrimeSequence μ U C) (hK : IsCompact (closure (U 0)))
    {ν : Measure G} [IsLocallyFiniteMeasure ν] (hν : ν ⟂ₘ μ) :
    ∀ᵐ x ∂μ, dSeqMaximalMeasure μ ν U x = 0 := by
  have hPolish : PolishSpace G := polishSpace_of_locallyCompact_secondCountable_group
  have hreg : ν.Regular := by
    let _ : PolishSpace G := hPolish
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have houter : ν.OuterRegular := hreg.toOuterRegular
  obtain ⟨N, -, hνN, hμNc⟩ := hν
  have hzero_compact : ∀ (L : Set G), IsCompact L →
      ∀ (α : ℝ≥0∞), α ≠ 0 → α ≠ ⊤ →
        μ (L ∩ {x | α < dSeqMaximalMeasure μ ν U x}) = 0 := by
    intro L hL α hα0 hαtop
    let A : Set G := L ∩ {x | α < dSeqMaximalMeasure μ ν U x}
    have hcomp : IsCompact (L * closure (U 0)) := hL.mul hK
    have hμfin : μ (L * U 0) ≠ ⊤ :=
      ne_top_of_le_ne_top hcomp.measure_lt_top.ne
        (measure_mono (Set.mul_subset_mul_left subset_closure))
    have hAN : μ (A ∩ N) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
      rw [zero_add]
      rcases eq_or_ne C 0 with rfl | hC0
      · have h0 := hU.toIsBorelDSequence.measure_inter_lt_dSeqMaximalMeasure_le_mul
          ν hμfin hα0 hαtop
        simp only [ENNReal.coe_zero, ENNReal.zero_div, zero_mul, nonpos_iff_eq_zero] at h0
        exact (measure_mono Set.inter_subset_left).trans (by simp [A, h0])
      · let c : ℝ≥0∞ := (C : ℝ≥0∞) / α
        have hc0 : c ≠ 0 :=
          (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hC0) hαtop).ne'
        have hctop : c ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hα0
        let δ : ℝ≥0∞ := ε / c
        have hδpos : 0 < δ := ENNReal.div_pos hε.ne' hctop
        obtain ⟨W, hNW, hWopen, hνW⟩ := by
          let _ : ν.OuterRegular := houter
          exact Set.exists_isOpen_lt_of_lt (μ := ν) N δ (hνN ▸ hδpos)
        let Am : ℕ → Set G := fun m ↦ {x ∈ A ∩ N | x • U m ⊆ W}
        have hAm_mono : Monotone Am := fun m n hmn x hx ↦
          ⟨hx.1, (Set.smul_set_mono (hU.antitone hmn)).trans hx.2⟩
        have hAm_union : (⋃ m : ℕ, Am m) = A ∩ N := by
          ext x
          simp only [Set.mem_iUnion, Am, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨_, hx, -⟩
            exact hx
          · intro hx
            have hxW : x ∈ W := hNW hx.2
            have hpre : (fun u : G ↦ x * u) ⁻¹' W ∈ 𝓝 (1 : G) := by
              have hcont : ContinuousAt (fun u : G ↦ x * u) 1 :=
                (continuous_const.mul continuous_id).continuousAt
              exact hcont (by simpa using hWopen.mem_nhds hxW)
            obtain ⟨m, hm⟩ := hU.exists_subset_nhds _ hpre
            refine ⟨m, hx, ?_⟩
            rintro _ ⟨u, hu, rfl⟩
            exact hm hu
        rw [← hAm_union, hAm_mono.measure_iUnion]
        refine iSup_le fun m ↦ ?_
        have hAm_subL : Am m ⊆ L := fun x hx ↦ hx.1.1.1
        have hAm_sub : Am m ⊆ Am m ∩ {x | α < dSeqMaximalMeasure μ ν U x} :=
          fun x hx ↦ ⟨hx, hx.1.1.2⟩
        have hAmU_fin : μ (Am m * U 0) ≠ ⊤ :=
          ne_top_of_le_ne_top hμfin (measure_mono (Set.mul_subset_mul_right hAm_subL))
        have htail :=
          hU.toIsBorelDSequence.measure_inter_lt_dSeqMaximalMeasure_le_tail ν hAmU_fin hα0 hαtop m
        have hprodW : (Am m ∩ {x | α < dSeqMaximalMeasure μ ν U x}) * U m ⊆ W := by
          rintro _ ⟨x, hx, u, hu, rfl⟩
          exact hx.1.2 (Set.smul_mem_smul_set hu)
        calc
          μ (Am m)
              ≤ μ (Am m ∩ {x | α < dSeqMaximalMeasure μ ν U x}) := measure_mono hAm_sub
          _ ≤ c * ν ((Am m ∩ {x | α < dSeqMaximalMeasure μ ν U x}) * U m) := htail
          _ ≤ c * ν W := mul_le_mul_right (measure_mono hprodW) c
          _ ≤ c * δ := mul_le_mul_right hνW.le c
          _ = ε := ENNReal.mul_div_cancel hc0 hctop
    have hsplit : A ⊆ (A ∩ N) ∪ Nᶜ := fun x hx ↦ by
      by_cases hxN : x ∈ N
      · exact Or.inl ⟨hx, hxN⟩
      · exact Or.inr hxN
    exact measure_mono_null hsplit (measure_union_null hAN hμNc)
  have hloc : IsLocallyNull μ {x | 0 < dSeqMaximalMeasure μ ν U x} := by
    rw [isLocallyNull_iff_isCompact]
    intro L hL
    have hsub : {x | 0 < dSeqMaximalMeasure μ ν U x} ∩ L ⊆
        ⋃ n : ℕ, L ∩ {x | (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ < dSeqMaximalMeasure μ ν U x} := by
      rintro x ⟨hxpos, hxL⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hxpos.ne'
      refine Set.mem_iUnion.2 ⟨n, hxL, ?_⟩
      have hle : (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≤ ((n : ℝ≥0∞))⁻¹ := by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.le_succ n))
      exact hle.trans_lt hn
    refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
    have hne0 : ((((n + 1 : ℕ) : ℝ≥0∞))⁻¹) ≠ 0 :=
      ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (n + 1))
    have hnetop : ((((n + 1 : ℕ) : ℝ≥0∞))⁻¹) ≠ ⊤ :=
      ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
    exact hzero_compact L hL _ hne0 hnetop
  rw [ae_iff]
  have hset : {x | ¬ dSeqMaximalMeasure μ ν U x = 0} = {x | 0 < dSeqMaximalMeasure μ ν U x} := by
    ext x
    simp [pos_iff_ne_zero]
  rw [hset]
  exact hloc.measure_eq_zero

end GlobalMeasureMaximal

end MeasureTheory

end
