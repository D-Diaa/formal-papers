/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.MeasureAutomorphism
public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Admissible Dense Sequences and the Halmos Metric on `MeasureAlgebraAut μ`

This module develops finite-measure Boolean algebra estimates, countable admissible dense sequences
(`MeasureTheory.MeasureAlgebra.AdmissibleDenseSeq`) and their existence on $\sigma$-finite standard
Borel spaces (`MeasureTheory.MeasureAlgebra.exists_admissibleDenseSeq`), the two-sided dyadic Halmos
metric `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist`, and the separable topological group
`MeasureTheory.MeasureAlgebraAut.HalmosAut`.

## Main declarations

- `MeasureTheory.MeasureAlgebra.AdmissibleDenseSeq`,
  `MeasureTheory.MeasureAlgebra.exists_admissibleDenseSeq`.
- `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_def`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_summable`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_nonneg`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_self`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_comm`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_triangle`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_inv`,
  `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist_eq_zero_iff`.
- `MeasureTheory.MeasureAlgebraAut.HalmosAut`,
  `MeasureTheory.MeasureAlgebraAut.HalmosAut.instGroup`,
  `MeasureTheory.MeasureAlgebraAut.HalmosAut.instMetricSpace`,
  `MeasureTheory.MeasureAlgebraAut.HalmosAut.instIsTopologicalGroup`,
  `MeasureTheory.MeasureAlgebraAut.HalmosAut.instSeparableSpace`.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

namespace MeasureAlgebra

section FiniteMeasureHelpers

/-- Subadditivity of `MeasureAlgebra.measure` under join `a ⊔ b`. -/
theorem measure_sup_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a b : MeasureAlgebra μ) : (a ⊔ b).measure ≤ a.measure + b.measure :=
  le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf a b).le

/-- Subadditivity of `MeasureAlgebra.measure` under symmetric difference `a ∆ b`. -/
theorem measure_symmDiff_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a b : MeasureAlgebra μ) : (a ∆ b).measure ≤ a.measure + b.measure := by
  have hle : a ∆ b ≤ a ⊔ b := by
    rw [symmDiff_def]
    exact sup_le (sdiff_le.trans le_sup_left) (sdiff_le.trans le_sup_right)
  exact (MeasureAlgebra.measure_mono hle).trans (measure_sup_le_add a b)

/-- Finiteness of `(a ∆ b).measure` when `a` and `b` have finite measure. -/
theorem measure_symmDiff_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : MeasureAlgebra μ} (ha : a.measure < ⊤) (hb : b.measure < ⊤) :
    (a ∆ b).measure < ⊤ :=
  (measure_symmDiff_le_add a b).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)

/-- Real-valued subadditivity `((a ∆ b).measure).toReal ≤ a.measure.toReal + b.measure.toReal` for
finite-measure elements. -/
theorem toReal_symmDiff_le_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : MeasureAlgebra μ} (ha : a.measure < ⊤) (hb : b.measure < ⊤) :
    ((a ∆ b).measure).toReal ≤ a.measure.toReal + b.measure.toReal := by
  rw [← ENNReal.toReal_add ha.ne hb.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha.ne, hb.ne⟩) (measure_symmDiff_le_add a b)

/-- Triangle inequality for the Fréchet–Nikodym pseudometric `((a ∆ b).measure).toReal` on
finite-measure elements of `MeasureAlgebra μ`. -/
theorem toReal_symmDiff_triangle {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : MeasureAlgebra μ} (ha : a.measure < ⊤) (hb : b.measure < ⊤) (hc : c.measure < ⊤) :
    ((a ∆ c).measure).toReal ≤ ((a ∆ b).measure).toReal + ((b ∆ c).measure).toReal := by
  have hab : (a ∆ b).measure < ⊤ := measure_symmDiff_lt_top ha hb
  have hbc : (b ∆ c).measure < ⊤ := measure_symmDiff_lt_top hb hc
  have hle : a ∆ c ≤ (a ∆ b) ⊔ (b ∆ c) := symmDiff_triangle a b c
  have hm : (a ∆ c).measure ≤ (a ∆ b).measure + (b ∆ c).measure :=
    (MeasureAlgebra.measure_mono hle).trans (measure_sup_le_add (a ∆ b) (b ∆ c))
  rw [← ENNReal.toReal_add hab.ne hbc.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab.ne, hbc.ne⟩) hm

/-- Equality of finite-measure elements in `MeasureAlgebra μ` from vanishing real symmetric
difference measure. -/
theorem eq_of_toReal_symmDiff_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : MeasureAlgebra μ} (ha : a.measure < ⊤) (hb : b.measure < ⊤)
    (h : ((a ∆ b).measure).toReal = 0) : a = b := by
  have hlt : (a ∆ b).measure < ⊤ := measure_symmDiff_lt_top ha hb
  rw [ENNReal.toReal_eq_zero_iff] at h
  exact symmDiff_eq_bot.mp (MeasureAlgebra.measure_eq_zero_iff.mp (h.resolve_right hlt.ne))

/-- Lipschitz bound `|μ̄(x ⊓ z).toReal - μ̄(y ⊓ z).toReal| ≤ μ̄(x ∆ y).toReal` on finite-measure
elements. -/
theorem toReal_inf_sub_le_symmDiff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x y z : MeasureAlgebra μ} (hx : x.measure < ⊤) (hy : y.measure < ⊤) (_hz : z.measure < ⊤) :
    |((x ⊓ z).measure).toReal - ((y ⊓ z).measure).toReal| ≤ ((x ∆ y).measure).toReal := by
  have h_one : ∀ u v : MeasureAlgebra μ, u.measure < ⊤ → v.measure < ⊤ →
      ((u ⊓ z).measure).toReal - ((v ⊓ z).measure).toReal ≤ ((u ∆ v).measure).toReal := by
    intro u v hu hv
    have hvz : (v ⊓ z).measure < ⊤ := (MeasureAlgebra.measure_mono inf_le_left).trans_lt hv
    have huv : (u ∆ v).measure < ⊤ := measure_symmDiff_lt_top hu hv
    have hle : u ⊓ z ≤ (v ⊓ z) ⊔ (u ∆ v) := by
      calc u ⊓ z ≤ (v ⊔ (u \ v)) ⊓ z := inf_le_inf_right z le_sup_sdiff
        _ = (v ⊓ z) ⊔ ((u \ v) ⊓ z) := inf_sup_right v (u \ v) z
        _ ≤ (v ⊓ z) ⊔ (u ∆ v) := sup_le_sup_left (inf_le_left.trans le_sup_left) _
    have hm : (u ⊓ z).measure ≤ (v ⊓ z).measure + (u ∆ v).measure :=
      (MeasureAlgebra.measure_mono hle).trans (measure_sup_le_add (v ⊓ z) (u ∆ v))
    have hreal : ((u ⊓ z).measure).toReal ≤
        ((v ⊓ z).measure).toReal + ((u ∆ v).measure).toReal := by
      rw [← ENNReal.toReal_add hvz.ne huv.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hvz.ne, huv.ne⟩) hm
    linarith
  rw [abs_sub_le_iff]
  refine ⟨h_one x y hx hy, ?_⟩
  rw [symmDiff_comm]
  exact h_one y x hy hx

/-- Joint continuity bound for `((x₁ ⊓ y₁).measure).toReal` in terms of `x₁ ∆ x₂` and `y₁ ∆ y₂`. -/
theorem toReal_inf_symmDiff_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {x₁ x₂ y₁ y₂ : MeasureAlgebra μ}
    (hx₁ : x₁.measure < ⊤) (hx₂ : x₂.measure < ⊤) (hy₁ : y₁.measure < ⊤) (hy₂ : y₂.measure < ⊤) :
    ((x₁ ⊓ y₁).measure).toReal ≤
      ((x₂ ⊓ y₂).measure).toReal + ((x₁ ∆ x₂).measure).toReal + ((y₁ ∆ y₂).measure).toReal := by
  have hA := toReal_inf_sub_le_symmDiff hx₁ hx₂ hy₁
  have hB := toReal_inf_sub_le_symmDiff hy₁ hy₂ hx₂
  rw [inf_comm y₁ x₂, inf_comm y₂ x₂] at hB
  linarith [le_abs_self (((x₁ ⊓ y₁).measure).toReal - ((x₂ ⊓ y₁).measure).toReal),
    le_abs_self (((x₂ ⊓ y₁).measure).toReal - ((x₂ ⊓ y₂).measure).toReal)]

/-- Dominated convergence to zero for countable real series `∑' i, f n i`. -/
theorem tendsto_tsum_zero_of_dominated {α ι : Type*} {𝓕 : Filter α}
    {f : α → ι → ℝ} {g : ι → ℝ} (hg : Summable g)
    (hnonneg : ∀ n i, 0 ≤ f n i) (hle : ∀ n i, f n i ≤ g i)
    (htend : ∀ i, Tendsto (fun n ↦ f n i) 𝓕 (𝓝 0)) :
    Tendsto (fun n ↦ ∑' i, f n i) 𝓕 (𝓝 0) := by
  have hbound : ∀ᶠ n in 𝓕, ∀ i, ‖f n i‖ ≤ g i :=
    Eventually.of_forall fun n i ↦ by rw [Real.norm_of_nonneg (hnonneg n i)]; exact hle n i
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hg htend hbound

/-- Any sequence `f : ℕ+ → ℝ` tending to `0` at `atTop` has bounded range. -/
theorem bddAbove_range_of_tendsto_zero {f : ℕ+ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    BddAbove (Set.range f) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf 1 zero_lt_one)
  let M : ℝ := max 1 ((Finset.range (N : ℕ)).sup' ⟨0, Finset.mem_range.mpr N.pos⟩
    fun k ↦ if hk : 0 < k then f ⟨k, hk⟩ else 0)
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · have h1 : f n < 1 := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_lt] at hdist
      exact hdist.2
    exact h1.le.trans (le_max_left _ _)
  · push Not at hn
    have hk_mem : (n : ℕ) ∈ Finset.range (N : ℕ) := Finset.mem_range.mpr hn
    have hle := Finset.le_sup' (fun k ↦ if hk : 0 < k then f ⟨k, hk⟩ else 0) hk_mem
    simp only [n.pos, ↓reduceDIte] at hle
    exact hle.trans (le_max_right _ _)

/-- Countable subadditivity of `MeasureAlgebra.measure` under `MeasureAlgebra.cSup`. -/
theorem measure_cSup_le_tsum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → MeasureAlgebra μ) : (MeasureAlgebra.cSup f).measure ≤ ∑' j : ℕ, (f j).measure := by
  rw [MeasureAlgebra.cSup_def, MeasureAlgebra.measure_mk]
  refine (measure_iUnion_le _).trans_eq (tsum_congr fun j ↦ ?_)
  conv_rhs => rw [← Quotient.out_eq (f j)]
  rfl

/-- Every element of `MeasureAlgebra μ` has finite measure when `μ` is a finite measure. -/
theorem measure_lt_top_of_finite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (a : MeasureAlgebra μ) : a.measure < ⊤ := by
  induction a using MeasureAlgebra.ind with | _ A _ =>
  rw [MeasureAlgebra.measure_mk]
  exact measure_lt_top μ A

/-- Exhaustion of any element `a : MeasureAlgebra μ` by `spanningSets μ` when `μ` is
$\sigma$-finite. -/
theorem cSup_inf_spanningSets {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a : MeasureAlgebra μ) :
    MeasureAlgebra.cSup (fun k : ℕ ↦
      a ⊓ MeasureAlgebra.mk μ (spanningSets μ k) (measurableSet_spanningSets μ k)) = a := by
  induction a using MeasureAlgebra.ind with | _ B hB =>
  simp_rw [← MeasureAlgebra.mk_inter]
  rw [MeasureAlgebra.cSup_mk]
  congr 1
  rw [← inter_iUnion, iUnion_spanningSets μ, inter_univ]

/-- Tail decay `((a \ spanningSets μ k).measure).toReal → 0` for any finite-measure element `a`
on a $\sigma$-finite space. -/
theorem tendsto_measure_sdiff_spanningSets {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {a : MeasureAlgebra μ} (ha : a.measure < ⊤) :
    Tendsto (fun k : ℕ ↦ ((a \ MeasureAlgebra.mk μ (spanningSets μ k)
      (measurableSet_spanningSets μ k)).measure).toReal) atTop (𝓝 0) := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  rw [MeasureAlgebra.measure_mk] at ha
  have hA_eq : A = ⋃ k, A ∩ spanningSets μ k := by
    rw [← inter_iUnion, iUnion_spanningSets μ, inter_univ]
  have htend : Tendsto (fun k ↦ μ (A ∩ spanningSets μ k)) atTop (𝓝 (μ A)) := by
    have hmon : Monotone (fun k ↦ A ∩ spanningSets μ k) :=
      monotone_const.inter (monotone_spanningSets μ)
    simpa only [Function.comp_def, ← hA_eq] using tendsto_measure_iUnion_atTop hmon
  have htend_real : Tendsto (fun k ↦ (μ (A ∩ spanningSets μ k)).toReal) atTop (𝓝 (μ A).toReal) :=
    (ENNReal.continuousAt_toReal ha.ne).tendsto.comp htend
  have heq : (fun k : ℕ ↦
      ((MeasureAlgebra.mk μ A hA \ MeasureAlgebra.mk μ (spanningSets μ k)
        (measurableSet_spanningSets μ k)).measure).toReal) =
      fun k : ℕ ↦ (μ A).toReal - (μ (A ∩ spanningSets μ k)).toReal := by
    ext k
    rw [← MeasureAlgebra.mk_sdiff, MeasureAlgebra.measure_mk]
    have hset : A \ spanningSets μ k = A \ (A ∩ spanningSets μ k) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    have hsub : A ∩ spanningSets μ k ⊆ A := inter_subset_left
    have hfin_k : μ (A ∩ spanningSets μ k) ≠ ⊤ :=
      ((MeasureTheory.measure_mono hsub).trans_lt ha).ne
    rw [hset, measure_sdiff hsub (hA.inter (measurableSet_spanningSets μ k)).nullMeasurableSet
      hfin_k, ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hsub) ha.ne]
  rw [heq]
  simpa only [sub_self] using (tendsto_const_nhds (x := (μ A).toReal)).sub htend_real

end FiniteMeasureHelpers

/-- A countable sequence `(seq i)_{i ∈ ℕ}` of finite-measure elements in `MeasureAlgebra μ`
is **admissible dense** if its dyadic weighted measure sum `∑' i, 2⁻¹ ^ i * (seq i).measure.toReal`
converges and `{seq i | i ∈ ℕ}` is $d_\mu$-dense among all finite-measure elements of
`MeasureAlgebra μ`. -/
@[ext]
structure AdmissibleDenseSeq {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  /-- Underlying sequence of elements in `MeasureAlgebra μ`. -/
  seq : ℕ → MeasureAlgebra μ
  /-- Every element in the sequence has finite measure. -/
  measure_lt_top : ∀ i : ℕ, (seq i).measure < ⊤
  /-- Dyadic summability of the sequence measures. -/
  summable_weight : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i * (seq i).measure.toReal)
  /-- Density of the sequence in the ideal of finite-measure elements of `MeasureAlgebra μ`. -/
  dense : ∀ a : MeasureAlgebra μ, a.measure < ⊤ → ∀ ε : ℝ, 0 < ε →
    ∃ i : ℕ, ((a ∆ seq i).measure).toReal < ε

namespace AdmissibleDenseSeq

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} (A : AdmissibleDenseSeq μ)

/-- Every term of an admissible dense sequence has measure not equal to `⊤`. -/
lemma measure_ne_top (i : ℕ) : (A.seq i).measure ≠ ⊤ :=
  (A.measure_lt_top i).ne

/-- Shifted dyadic summability `∑' i, 2⁻¹ ^ (i + 1) * (A.seq i).measure.toReal` for an admissible
dense sequence. -/
lemma summable_half_weight :
    Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) * (A.seq i).measure.toReal) := by
  have heq : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) * (A.seq i).measure.toReal) =
      fun i : ℕ ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ i * (A.seq i).measure.toReal) := by
    ext i; rw [pow_succ']; ring
  rw [heq]
  exact A.summable_weight.mul_left (2 : ℝ)⁻¹

end AdmissibleDenseSeq

/-- Every $\sigma$-finite standard Borel measure space admits an admissible dense sequence in its
measure algebra `MeasureAlgebra μ`. -/
theorem exists_admissibleDenseSeq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [SigmaFinite μ] : Nonempty (AdmissibleDenseSeq μ) := by
  classical
  let S : ℕ → Set X := spanningSets μ
  have hSm : ∀ k, MeasurableSet (S k) := measurableSet_spanningSets μ
  have hSfin : ∀ k, μ (S k) < ⊤ := measure_spanningSets_lt_top μ
  have hfin : ∀ k, IsFiniteMeasure (μ.restrict (S k)) := fun k ↦
    ⟨by rw [Measure.restrict_apply_univ]; exact hSfin k⟩
  let lift : ∀ k : ℕ, MeasureAlgebra (μ.restrict (S k)) → MeasureAlgebra μ := fun k c ↦
    MeasureAlgebra.mk μ ((Quotient.out c).1 ∩ S k) ((Quotient.out c).2.inter (hSm k))
  have hlift_mk : ∀ (k : ℕ) (B : Set X) (hB : MeasurableSet B),
      lift k (MeasureAlgebra.mk (μ.restrict (S k)) B hB) =
        MeasureAlgebra.mk μ (B ∩ S k) (hB.inter (hSm k)) := by
    intro k B hB
    let c : MeasureAlgebra (μ.restrict (S k)) := MeasureAlgebra.mk (μ.restrict (S k)) B hB
    change MeasureAlgebra.mk μ ((Quotient.out c).1 ∩ S k) _ = _
    rw [MeasureAlgebra.mk_eq_mk_iff]
    have hset : ((Quotient.out c).1 ∩ S k) ∆ (B ∩ S k) = ((Quotient.out c).1 ∆ B) ∩ S k := by
      ext x; simp only [mem_symmDiff, mem_inter_iff]; tauto
    rw [hset, ← Measure.restrict_apply ((Quotient.out c).2.symmDiff hB),
      ← MeasureAlgebra.mk_eq_mk_iff]
    exact Quotient.out_eq c
  have hlift_meas : ∀ (k : ℕ) (c : MeasureAlgebra (μ.restrict (S k))),
      (lift k c).measure = c.measure := by
    intro k c
    change (MeasureAlgebra.mk μ ((Quotient.out c).1 ∩ S k) _).measure = c.measure
    rw [MeasureAlgebra.measure_mk, ← Measure.restrict_apply (Quotient.out c).2]
    conv_rhs => rw [← Quotient.out_eq c]
    rfl
  have hlift_symmDiff : ∀ (k : ℕ) (c₁ c₂ : MeasureAlgebra (μ.restrict (S k))),
      ((lift k c₁ ∆ lift k c₂).measure).toReal = @dist _ (@PseudoMetricSpace.toDist _
        (@MetricSpace.toPseudoMetricSpace _
          (@MeasureAlgebra.instMetricSpace _ _ (μ.restrict (S k)) (hfin k)))) c₁ c₂ := by
    intro k c₁ c₂
    let _ := hfin k
    change ((MeasureAlgebra.mk μ ((Quotient.out c₁).1 ∩ S k) _ ∆
      MeasureAlgebra.mk μ ((Quotient.out c₂).1 ∩ S k) _).measure).toReal = dist c₁ c₂
    rw [← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
    have hset : ((Quotient.out c₁).1 ∩ S k) ∆ ((Quotient.out c₂).1 ∩ S k) =
        ((Quotient.out c₁).1 ∆ (Quotient.out c₂).1) ∩ S k := by
      ext x; simp only [mem_symmDiff, mem_inter_iff]; tauto
    rw [hset, ← Measure.restrict_apply ((Quotient.out c₁).2.symmDiff (Quotient.out c₂).2)]
    have hc₁ : c₁ = MeasureAlgebra.mk (μ.restrict (S k)) (Quotient.out c₁).1
        (Quotient.out c₁).2 := (Quotient.out_eq c₁).symm
    have hc₂ : c₂ = MeasureAlgebra.mk (μ.restrict (S k)) (Quotient.out c₂).1
        (Quotient.out c₂).2 := (Quotient.out_eq c₂).symm
    conv_rhs => rw [hc₁, hc₂, MeasureAlgebra.dist_mk_mk]
    rfl
  let d : ∀ k : ℕ, ℕ → MeasureAlgebra (μ.restrict (S k)) := fun k ↦
    let _ := hfin k
    denseSeq (MeasureAlgebra (μ.restrict (S k)))
  have hd : ∀ k, DenseRange (d k) := fun k ↦ by
    let _ := hfin k
    exact denseRange_denseSeq (MeasureAlgebra (μ.restrict (S k)))
  let u : ℕ → MeasureAlgebra μ := fun n ↦
    lift (Nat.pairEquiv.symm n).1 (d (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2)
  have hu_lt : ∀ n, (u n).measure < ⊤ := fun n ↦ by
    let _ := hfin (Nat.pairEquiv.symm n).1
    rw [hlift_meas]
    exact measure_lt_top_of_finite _
  let idx : ℕ → ℕ := Nat.rec (Nat.ceil (u 0).measure.toReal) fun n ih ↦
    max (ih + 1) (Nat.ceil (u (n + 1)).measure.toReal)
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hceil_le : ∀ n, Nat.ceil (u n).measure.toReal ≤ idx n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hu_le_idx : ∀ n : ℕ, (u n).measure.toReal ≤ (Nat.cast (idx n) : ℝ) := fun n ↦ by
    have h1 : (u n).measure.toReal ≤ (Nat.cast (Nat.ceil (u n).measure.toReal) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.cast (Nat.ceil (u n).measure.toReal) : ℝ) ≤ (Nat.cast (idx n) : ℝ) :=
      Nat.mono_cast (hceil_le n)
    exact h1.trans h2
  let seq : ℕ → MeasureAlgebra μ := fun i ↦
    @dite (MeasureAlgebra μ) (∃ n : ℕ, idx n = i) (Classical.propDecidable _)
      (fun h ↦ u (Classical.choose h)) (fun _ ↦ ⊥)
  have hseq_idx : ∀ n, seq (idx n) = u n := fun n ↦ by
    dsimp only [seq]
    split_ifs with h
    · rw [hidx_mono.injective (Classical.choose_spec h)]
    · exact absurd ⟨n, rfl⟩ h
  have hseq_lt : ∀ i, (seq i).measure < ⊤ := fun i ↦ by
    dsimp only [seq]
    split_ifs
    · exact hu_lt _
    · rw [MeasureAlgebra.measure_bot]; exact ENNReal.zero_lt_top
  have hseq_le : ∀ i : ℕ, (seq i).measure.toReal ≤ (Nat.cast i : ℝ) := fun i ↦ by
    dsimp only [seq]
    split_ifs with h
    · have hspec : idx (Classical.choose h) = i := Classical.choose_spec h
      have hle := hu_le_idx (Classical.choose h)
      rwa [hspec] at hle
    · rw [MeasureAlgebra.measure_bot, ENNReal.toReal_zero]
      exact Nat.cast_nonneg i
  have hsum : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ i * (seq i).measure.toReal) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity)
      (fun i ↦ mul_le_mul_of_nonneg_left (hseq_le i) (by positivity)) ?_
    exact (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (2 : ℝ)⁻¹) (by norm_num)).congr
      fun i ↦ by ring
  refine ⟨⟨seq, hseq_lt, hsum, ?_⟩⟩
  intro a ha ε hε
  induction a using MeasureAlgebra.ind with | _ A hA =>
  rw [MeasureAlgebra.measure_mk] at ha
  have hA_eq : A = ⋃ k, A ∩ S k := by
    rw [← inter_iUnion, iUnion_spanningSets μ, inter_univ]
  have htend : Tendsto (fun k ↦ μ (A ∩ S k)) atTop (𝓝 (μ A)) := by
    have hmon : Monotone (fun k ↦ A ∩ S k) := monotone_const.inter (monotone_spanningSets μ)
    simpa only [Function.comp_def, ← hA_eq] using tendsto_measure_iUnion_atTop hmon
  have htend_real : Tendsto (fun k ↦ (μ (A ∩ S k)).toReal) atTop (𝓝 (μ A).toReal) :=
    (ENNReal.continuousAt_toReal ha.ne).tendsto.comp htend
  obtain ⟨k, hk⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htend_real (ε / 2) (half_pos hε))
  have hk0 := hk k le_rfl
  let ak : MeasureAlgebra (μ.restrict (S k)) := MeasureAlgebra.mk (μ.restrict (S k)) A hA
  let _ := hfin k
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (hd k) ak (ε / 2) (half_pos hε)
  let n : ℕ := Nat.pairEquiv (k, m)
  refine ⟨idx n, ?_⟩
  rw [hseq_idx n]
  have hun : u n = lift k (d k m) := by
    dsimp [u, n]
    rw [Nat.pairEquiv.symm_apply_apply]
  rw [hun]
  have ha_lt : (MeasureAlgebra.mk μ A hA).measure < ⊤ := by
    rw [MeasureAlgebra.measure_mk]; exact ha
  have hak_lt : (lift k ak).measure < ⊤ := by
    rw [hlift_meas]; exact measure_lt_top_of_finite ak
  have hdk_lt : (lift k (d k m)).measure < ⊤ := by
    rw [hlift_meas]; exact measure_lt_top_of_finite (d k m)
  have h1 : ((MeasureAlgebra.mk μ A hA ∆ lift k ak).measure).toReal < ε / 2 := by
    rw [hlift_mk k A hA, ← MeasureAlgebra.mk_symmDiff, MeasureAlgebra.measure_mk]
    have hset : A ∆ (A ∩ S k) = A \ (A ∩ S k) := by
      ext x; simp only [mem_symmDiff, Set.mem_sdiff, mem_inter_iff]; tauto
    have hsub : A ∩ S k ⊆ A := inter_subset_left
    have hfin_k : μ (A ∩ S k) ≠ ⊤ := ((MeasureTheory.measure_mono hsub).trans_lt ha).ne
    rw [hset, measure_sdiff hsub (hA.inter (hSm k)).nullMeasurableSet hfin_k,
      ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono hsub) ha.ne]
    rw [Real.dist_eq, abs_sub_comm] at hk0
    exact (le_abs_self _).trans_lt hk0
  have h2 : ((lift k ak ∆ lift k (d k m)).measure).toReal < ε / 2 := by
    rw [hlift_symmDiff k ak (d k m)]
    exact hm
  linarith [toReal_symmDiff_triangle ha_lt hak_lt hdk_lt]

end MeasureAlgebra

/-! ### 2. Halmos Metric `ρ` and Topological Group `HalmosAut` -/

namespace MeasureAlgebraAut

section HalmosMetric

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Two-sided dyadic Halmos distance `ρ(Φ, Ψ)` on `MeasureAlgebraAut μ` relative to an admissible
dense sequence `A : MeasureAlgebra.AdmissibleDenseSeq μ`. -/
noncomputable def admissibleHalmosDist (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) : ℝ :=
  ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) *
    (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
      ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal)

/-- Definitional unfolding of `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist`. -/
theorem admissibleHalmosDist_def (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    admissibleHalmosDist A Φ Ψ = ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) *
      (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
        ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal) :=
  rfl

/-- Nonnegativity of each summand in `admissibleHalmosDist`. -/
theorem admissibleHalmosDist_term_nonneg (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) (i : ℕ) :
    0 ≤ (2 : ℝ)⁻¹ ^ (i + 1) *
      (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
        ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal) := by
  positivity

/-- Termwise dominating bound for `admissibleHalmosDist` by
`2 * (2⁻¹ ^ i * (A.seq i).measure.toReal)`. -/
theorem admissibleHalmosDist_term_le (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) (i : ℕ) :
    (2 : ℝ)⁻¹ ^ (i + 1) *
      (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
        ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal) ≤
      2 * ((2 : ℝ)⁻¹ ^ i * (A.seq i).measure.toReal) := by
  have hi : (A.seq i).measure < ⊤ := A.measure_lt_top i
  have h1 : ((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal ≤
      (A.seq i).measure.toReal + (A.seq i).measure.toReal := by
    have h := MeasureAlgebra.toReal_symmDiff_le_add (a := Φ⁻¹ (A.seq i)) (b := Ψ⁻¹ (A.seq i))
      (by simpa using hi) (by simpa using hi)
    simpa using h
  have h2 : ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal ≤
      (A.seq i).measure.toReal + (A.seq i).measure.toReal := by
    have h := MeasureAlgebra.toReal_symmDiff_le_add (a := Φ (A.seq i)) (b := Ψ (A.seq i))
      (by simpa using hi) (by simpa using hi)
    simpa using h
  calc (2 : ℝ)⁻¹ ^ (i + 1) *
        (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
          ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal)
      ≤ (2 : ℝ)⁻¹ ^ (i + 1) * (4 * (A.seq i).measure.toReal) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 2 * ((2 : ℝ)⁻¹ ^ i * (A.seq i).measure.toReal) := by
        rw [pow_succ']; ring

/-- Summability of the defining series of `MeasureTheory.MeasureAlgebraAut.admissibleHalmosDist`. -/
theorem admissibleHalmosDist_summable (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) *
      (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
        ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal)) :=
  Summable.of_nonneg_of_le (admissibleHalmosDist_term_nonneg A Φ Ψ)
    (admissibleHalmosDist_term_le A Φ Ψ)
    (A.summable_weight.mul_left 2)

/-- Nonnegativity of the Halmos metric `admissibleHalmosDist`. -/
theorem admissibleHalmosDist_nonneg (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    0 ≤ admissibleHalmosDist A Φ Ψ :=
  tsum_nonneg (admissibleHalmosDist_term_nonneg A Φ Ψ)

/-- Distance from an automorphism to itself in `admissibleHalmosDist` is zero. -/
@[simp]
theorem admissibleHalmosDist_self (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ : MeasureAlgebraAut μ) :
    admissibleHalmosDist A Φ Φ = 0 := by
  simp [admissibleHalmosDist_def]

/-- Symmetry of the Halmos metric `admissibleHalmosDist`. -/
theorem admissibleHalmosDist_comm (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    admissibleHalmosDist A Φ Ψ = admissibleHalmosDist A Ψ Φ := by
  simp only [admissibleHalmosDist_def, symmDiff_comm]

/-- Triangle inequality for the Halmos metric `admissibleHalmosDist`. -/
theorem admissibleHalmosDist_triangle (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ Θ : MeasureAlgebraAut μ) :
    admissibleHalmosDist A Φ Θ ≤ admissibleHalmosDist A Φ Ψ + admissibleHalmosDist A Ψ Θ := by
  rw [admissibleHalmosDist_def, admissibleHalmosDist_def, admissibleHalmosDist_def,
    ← (admissibleHalmosDist_summable A Φ Ψ).tsum_add (admissibleHalmosDist_summable A Ψ Θ)]
  refine (admissibleHalmosDist_summable A Φ Θ).tsum_le_tsum (fun i ↦ ?_)
    ((admissibleHalmosDist_summable A Φ Ψ).add (admissibleHalmosDist_summable A Ψ Θ))
  have hi : (A.seq i).measure < ⊤ := A.measure_lt_top i
  have hinv := MeasureAlgebra.toReal_symmDiff_triangle (a := Φ⁻¹ (A.seq i))
    (b := Ψ⁻¹ (A.seq i)) (c := Θ⁻¹ (A.seq i))
    (by simpa using hi) (by simpa using hi) (by simpa using hi)
  have hfwd := MeasureAlgebra.toReal_symmDiff_triangle (a := Φ (A.seq i))
    (b := Ψ (A.seq i)) (c := Θ (A.seq i))
    (by simpa using hi) (by simpa using hi) (by simpa using hi)
  calc (2 : ℝ)⁻¹ ^ (i + 1) *
        (((Φ⁻¹ (A.seq i) ∆ Θ⁻¹ (A.seq i)).measure).toReal +
          ((Φ (A.seq i) ∆ Θ (A.seq i)).measure).toReal)
      ≤ (2 : ℝ)⁻¹ ^ (i + 1) *
        ((((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
            ((Ψ⁻¹ (A.seq i) ∆ Θ⁻¹ (A.seq i)).measure).toReal) +
          (((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal +
            ((Ψ (A.seq i) ∆ Θ (A.seq i)).measure).toReal)) :=
        mul_le_mul_of_nonneg_left (add_le_add hinv hfwd) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (i + 1) *
          (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
            ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal) +
        (2 : ℝ)⁻¹ ^ (i + 1) *
          (((Ψ⁻¹ (A.seq i) ∆ Θ⁻¹ (A.seq i)).measure).toReal +
            ((Ψ (A.seq i) ∆ Θ (A.seq i)).measure).toReal) := by
        ring

/-- Inversion is an isometry for `admissibleHalmosDist`:
`admissibleHalmosDist A Φ⁻¹ Ψ⁻¹ = admissibleHalmosDist A Φ Ψ`. -/
@[simp]
theorem admissibleHalmosDist_inv (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) :
    admissibleHalmosDist A Φ⁻¹ Ψ⁻¹ = admissibleHalmosDist A Φ Ψ := by
  simp only [admissibleHalmosDist_def, inv_inv, add_comm]

/-- Pointwise bound
`((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal ≤ 2 ^ (i + 1) * admissibleHalmosDist A Φ Ψ`. -/
theorem toReal_symmDiff_le_admissibleHalmosDist (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) (i : ℕ) :
    ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal ≤ 2 ^ (i + 1) * admissibleHalmosDist A Φ Ψ := by
  have hterm : (2 : ℝ)⁻¹ ^ (i + 1) *
      (((Φ⁻¹ (A.seq i) ∆ Ψ⁻¹ (A.seq i)).measure).toReal +
        ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal) ≤ admissibleHalmosDist A Φ Ψ :=
    (admissibleHalmosDist_summable A Φ Ψ).le_tsum i
      (fun j _ ↦ admissibleHalmosDist_term_nonneg A Φ Ψ j)
  have hle1 : (2 : ℝ)⁻¹ ^ (i + 1) * ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal ≤
      admissibleHalmosDist A Φ Ψ :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ENNReal.toReal_nonneg)
      (by positivity)).trans hterm
  calc ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal
      = 2 ^ (i + 1) * ((2 : ℝ)⁻¹ ^ (i + 1) *
          ((Φ (A.seq i) ∆ Ψ (A.seq i)).measure).toReal) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ 2 ^ (i + 1) * admissibleHalmosDist A Φ Ψ := mul_le_mul_of_nonneg_left hle1 (by positivity)

/-- Approximation bound for `((Φ a ∆ Ψ a).measure).toReal` on any finite-measure element `a` via
`A.seq i` and `admissibleHalmosDist A Φ Ψ`. -/
theorem toReal_symmDiff_eval_le (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ Ψ : MeasureAlgebraAut μ) {a : MeasureAlgebra μ} (ha : a.measure < ⊤) (i : ℕ) :
    ((Φ a ∆ Ψ a).measure).toReal ≤
      2 * ((a ∆ A.seq i).measure).toReal + 2 ^ (i + 1) * admissibleHalmosDist A Φ Ψ := by
  have hi : (A.seq i).measure < ⊤ := A.measure_lt_top i
  have hΦa : (Φ a).measure < ⊤ := by simpa using ha
  have hΨa : (Ψ a).measure < ⊤ := by simpa using ha
  have hΦi : (Φ (A.seq i)).measure < ⊤ := by simpa using hi
  have hΨi : (Ψ (A.seq i)).measure < ⊤ := by simpa using hi
  have h1 : ((Φ a ∆ Φ (A.seq i)).measure).toReal = ((a ∆ A.seq i).measure).toReal := by
    rw [← map_symmDiff, measure_apply]
  have h2 : ((Ψ (A.seq i) ∆ Ψ a).measure).toReal = ((a ∆ A.seq i).measure).toReal := by
    rw [symmDiff_comm, ← map_symmDiff, measure_apply]
  have htri1 := MeasureAlgebra.toReal_symmDiff_triangle hΦa hΦi hΨa
  have htri2 := MeasureAlgebra.toReal_symmDiff_triangle hΦi hΨi hΨa
  have hle_i := toReal_symmDiff_le_admissibleHalmosDist A Φ Ψ i
  linarith

private lemma eq_on_finite_of_eq_on_seq (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    {Φ Ψ : MeasureAlgebraAut μ} (hseq : ∀ i : ℕ, Φ (A.seq i) = Ψ (A.seq i))
    {a : MeasureAlgebra μ} (ha : a.measure < ⊤) : Φ a = Ψ a := by
  refine MeasureAlgebra.eq_of_toReal_symmDiff_eq_zero (by simpa using ha) (by simpa using ha) ?_
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ENNReal.toReal_nonneg
  obtain ⟨i, hi⟩ := A.dense a ha (ε / 2) (half_pos hε)
  have hΦa : (Φ a).measure < ⊤ := by simpa using ha
  have hΨa : (Ψ a).measure < ⊤ := by simpa using ha
  have hΦi : (Φ (A.seq i)).measure < ⊤ := by simpa using A.measure_lt_top i
  have h1 : ((Φ a ∆ Φ (A.seq i)).measure).toReal = ((a ∆ A.seq i).measure).toReal := by
    rw [← map_symmDiff, measure_apply]
  have h2 : ((Φ (A.seq i) ∆ Ψ a).measure).toReal = ((a ∆ A.seq i).measure).toReal := by
    rw [hseq i, symmDiff_comm, ← map_symmDiff, measure_apply]
  calc ((Φ a ∆ Ψ a).measure).toReal
      ≤ ((Φ a ∆ Φ (A.seq i)).measure).toReal + ((Φ (A.seq i) ∆ Ψ a).measure).toReal :=
        MeasureAlgebra.toReal_symmDiff_triangle hΦa hΦi hΨa
    _ = ((a ∆ A.seq i).measure).toReal + ((a ∆ A.seq i).measure).toReal := by
        rw [h1, h2]
    _ ≤ 0 + ε := by linarith

/-- Separation of points for `admissibleHalmosDist` on any $\sigma$-finite measure space. -/
@[simp]
theorem admissibleHalmosDist_eq_zero_iff [SigmaFinite μ] (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    {Φ Ψ : MeasureAlgebraAut μ} :
    admissibleHalmosDist A Φ Ψ = 0 ↔ Φ = Ψ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩
  have hseq : ∀ i : ℕ, Φ (A.seq i) = Ψ (A.seq i) := by
    intro i
    have hi : (A.seq i).measure < ⊤ := A.measure_lt_top i
    refine MeasureAlgebra.eq_of_toReal_symmDiff_eq_zero (by simpa using hi)
      (by simpa using hi) ?_
    have hle := toReal_symmDiff_le_admissibleHalmosDist A Φ Ψ i
    rw [h0, mul_zero] at hle
    exact le_antisymm hle ENNReal.toReal_nonneg
  ext a
  rw [← MeasureAlgebra.cSup_inf_spanningSets μ a, map_cSup, map_cSup]
  refine congrArg MeasureAlgebra.cSup (funext fun k ↦ eq_on_finite_of_eq_on_seq A hseq ?_)
  exact (MeasureAlgebra.measure_mono inf_le_right).trans_lt
    (by rw [MeasureAlgebra.measure_mk]; exact measure_spanningSets_lt_top μ k)

end HalmosMetric

/-- Type wrapper around `MeasureAlgebraAut μ` equipped with the Halmos metric
`admissibleHalmosDist A` associated to an admissible dense sequence
`A : MeasureAlgebra.AdmissibleDenseSeq μ`. -/
@[ext]
structure HalmosAut {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : MeasureAlgebra.AdmissibleDenseSeq μ) where
  /-- Underlying measure-algebra automorphism. -/
  toAut : MeasureAlgebraAut μ

namespace HalmosAut

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : MeasureAlgebra.AdmissibleDenseSeq μ}

/-- Coercion `HalmosAut.toAut` is injective. -/
theorem toAut_injective : Function.Injective (toAut : HalmosAut A → MeasureAlgebraAut μ) :=
  fun _ _ h ↦ HalmosAut.ext h

/-- Group structure on `HalmosAut A` inherited from `MeasureAlgebraAut μ`. -/
instance instGroup : Group (HalmosAut A) where
  one := ⟨1⟩
  mul Φ Ψ := ⟨Φ.toAut * Ψ.toAut⟩
  inv Φ := ⟨Φ.toAut⁻¹⟩
  mul_assoc Φ Ψ Θ := HalmosAut.ext (mul_assoc Φ.toAut Ψ.toAut Θ.toAut)
  one_mul Φ := HalmosAut.ext (one_mul Φ.toAut)
  mul_one Φ := HalmosAut.ext (mul_one Φ.toAut)
  inv_mul_cancel Φ := HalmosAut.ext (inv_mul_cancel Φ.toAut)

/-- Identity element of `HalmosAut A`. -/
@[simp, grind =]
theorem toAut_one : (1 : HalmosAut A).toAut = 1 := rfl

/-- Multiplication in `HalmosAut A`. -/
@[simp, grind =]
theorem toAut_mul (Φ Ψ : HalmosAut A) : (Φ * Ψ).toAut = Φ.toAut * Ψ.toAut := rfl

/-- Inversion in `HalmosAut A`. -/
@[simp, grind =]
theorem toAut_inv (Φ : HalmosAut A) : (Φ⁻¹).toAut = Φ.toAut⁻¹ := rfl

/-- Powers in `HalmosAut A`. -/
@[simp, grind =]
theorem toAut_pow (Φ : HalmosAut A) (n : ℕ) : (Φ ^ n).toAut = Φ.toAut ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, toAut_mul, ih]

/-- Metric space structure on `HalmosAut A` induced by `admissibleHalmosDist A` when `μ` is
$\sigma$-finite. -/
noncomputable instance instMetricSpace [SigmaFinite μ] : MetricSpace (HalmosAut A) where
  dist Φ Ψ := admissibleHalmosDist A Φ.toAut Ψ.toAut
  dist_self Φ := admissibleHalmosDist_self A Φ.toAut
  dist_comm Φ Ψ := admissibleHalmosDist_comm A Φ.toAut Ψ.toAut
  dist_triangle Φ Ψ Θ := admissibleHalmosDist_triangle A Φ.toAut Ψ.toAut Θ.toAut
  eq_of_dist_eq_zero h := HalmosAut.ext ((admissibleHalmosDist_eq_zero_iff A).mp h)

/-- Distance formula on `HalmosAut A` in terms of `admissibleHalmosDist`. -/
theorem dist_eq [SigmaFinite μ] (Φ Ψ : HalmosAut A) :
    dist Φ Ψ = admissibleHalmosDist A Φ.toAut Ψ.toAut := rfl

private lemma tendsto_eval_halmosAut [SigmaFinite μ] {α : Type*} {𝓕 : Filter α}
    {f : α → HalmosAut A} {Φ₀ : HalmosAut A} (hf : Tendsto f 𝓕 (𝓝 Φ₀))
    {a : MeasureAlgebra μ} (ha : a.measure < ⊤) :
    Tendsto (fun x ↦ (((f x).toAut a ∆ Φ₀.toAut a).measure).toReal) 𝓕 (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := A.dense a ha (ε / 3) (by positivity)
  have hf_ball : ∀ᶠ x in 𝓕, dist (f x) Φ₀ < ε / (3 * 2 ^ (i + 1)) :=
    (Metric.tendsto_nhds.mp hf) (ε / (3 * 2 ^ (i + 1))) (by positivity)
  filter_upwards [hf_ball] with x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle := toReal_symmDiff_eval_le A (f x).toAut Φ₀.toAut ha i
  rw [← dist_eq] at hle
  have hmul : 2 ^ (i + 1) * dist (f x) Φ₀ < ε / 3 := by
    calc 2 ^ (i + 1) * dist (f x) Φ₀
        < 2 ^ (i + 1) * (ε / (3 * 2 ^ (i + 1))) := mul_lt_mul_of_pos_left hx (by positivity)
      _ = ε / 3 := by field_simp
  linarith

private lemma tendsto_eval_inv_halmosAut [SigmaFinite μ] {α : Type*} {𝓕 : Filter α}
    {f : α → HalmosAut A} {Φ₀ : HalmosAut A} (hf : Tendsto f 𝓕 (𝓝 Φ₀))
    {a : MeasureAlgebra μ} (ha : a.measure < ⊤) :
    Tendsto (fun x ↦ (((f x).toAut⁻¹ a ∆ Φ₀.toAut⁻¹ a).measure).toReal) 𝓕 (𝓝 0) := by
  have hinv_tend : Tendsto (fun x ↦ (f x)⁻¹) 𝓕 (𝓝 Φ₀⁻¹) := by
    rw [Metric.tendsto_nhds] at hf ⊢
    intro ε hε
    filter_upwards [hf ε hε] with x hx
    rwa [dist_eq, toAut_inv, toAut_inv, admissibleHalmosDist_inv]
  simpa only [toAut_inv] using tendsto_eval_halmosAut hinv_tend ha

private lemma tendsto_mul_eval_toReal {Φ₁ Φ₂ Ψ₁ Ψ₂ : MeasureAlgebraAut μ}
    {a : MeasureAlgebra μ} (ha : a.measure < ⊤) :
    (((Φ₁ * Φ₂) a ∆ (Ψ₁ * Ψ₂) a).measure).toReal ≤
      ((Φ₁ a ∆ Ψ₁ a).measure).toReal + ((Φ₂ (Ψ₁ a) ∆ Ψ₂ (Ψ₁ a)).measure).toReal := by
  have hΦ₁a : (Φ₁ a).measure < ⊤ := by simpa using ha
  have hΨ₁a : (Ψ₁ a).measure < ⊤ := by simpa using ha
  have h12 : (Φ₂ (Φ₁ a)).measure < ⊤ := by simpa using hΦ₁a
  have h21 : (Φ₂ (Ψ₁ a)).measure < ⊤ := by simpa using hΨ₁a
  have h22 : (Ψ₂ (Ψ₁ a)).measure < ⊤ := by simpa using hΨ₁a
  rw [mul_apply, mul_apply]
  calc ((Φ₂ (Φ₁ a) ∆ Ψ₂ (Ψ₁ a)).measure).toReal
      ≤ ((Φ₂ (Φ₁ a) ∆ Φ₂ (Ψ₁ a)).measure).toReal +
          ((Φ₂ (Ψ₁ a) ∆ Ψ₂ (Ψ₁ a)).measure).toReal :=
        MeasureAlgebra.toReal_symmDiff_triangle h12 h21 h22
    _ = ((Φ₁ a ∆ Ψ₁ a).measure).toReal + ((Φ₂ (Ψ₁ a) ∆ Ψ₂ (Ψ₁ a)).measure).toReal := by
        rw [← map_symmDiff, measure_apply]

private lemma tendsto_mul_halmosAut_term [SigmaFinite μ] (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φ₀ Ψ₀ : HalmosAut A) (i : ℕ) :
    Tendsto (fun p : HalmosAut A × HalmosAut A ↦ (2 : ℝ)⁻¹ ^ (i + 1) *
      ((((p.1 * p.2).toAut⁻¹ (A.seq i) ∆ (Φ₀ * Ψ₀).toAut⁻¹ (A.seq i)).measure).toReal +
        (((p.1 * p.2).toAut (A.seq i) ∆ (Φ₀ * Ψ₀).toAut (A.seq i)).measure).toReal))
      (𝓝 (Φ₀, Ψ₀)) (𝓝 0) := by
  have hi : (A.seq i).measure < ⊤ := A.measure_lt_top i
  have hfst : Tendsto (fun p : HalmosAut A × HalmosAut A ↦ p.1) (𝓝 (Φ₀, Ψ₀)) (𝓝 Φ₀) :=
    continuous_fst.continuousAt
  have hsnd : Tendsto (fun p : HalmosAut A × HalmosAut A ↦ p.2) (𝓝 (Φ₀, Ψ₀)) (𝓝 Ψ₀) :=
    continuous_snd.continuousAt
  have h1 : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.1.toAut (A.seq i) ∆ Φ₀.toAut (A.seq i)).measure).toReal)) (𝓝 (Φ₀, Ψ₀)) (𝓝 0) :=
    tendsto_eval_halmosAut hfst hi
  have h2 : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.2.toAut (Φ₀.toAut (A.seq i)) ∆ Ψ₀.toAut (Φ₀.toAut (A.seq i))).measure).toReal))
      (𝓝 (Φ₀, Ψ₀)) (𝓝 0) :=
    tendsto_eval_halmosAut hsnd (a := Φ₀.toAut (A.seq i)) (by simpa using hi)
  have h12 : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.1.toAut (A.seq i) ∆ Φ₀.toAut (A.seq i)).measure).toReal +
        ((p.2.toAut (Φ₀.toAut (A.seq i)) ∆ Ψ₀.toAut (Φ₀.toAut (A.seq i))).measure).toReal))
      (𝓝 (Φ₀, Ψ₀)) (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  have hfwd : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.1 * p.2).toAut (A.seq i) ∆ (Φ₀ * Ψ₀).toAut (A.seq i)).measure).toReal)
      (𝓝 (Φ₀, Ψ₀)) (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun p ↦ tendsto_mul_eval_toReal (Φ₁ := p.1.toAut) (Φ₂ := p.2.toAut)
        (Ψ₁ := Φ₀.toAut) (Ψ₂ := Ψ₀.toAut) hi) h12
  have h3 : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.2.toAut⁻¹ (A.seq i) ∆ Ψ₀.toAut⁻¹ (A.seq i)).measure).toReal)) (𝓝 (Φ₀, Ψ₀)) (𝓝 0) :=
    tendsto_eval_inv_halmosAut hsnd hi
  have h4 : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.1.toAut⁻¹ (Ψ₀.toAut⁻¹ (A.seq i)) ∆ Φ₀.toAut⁻¹ (Ψ₀.toAut⁻¹ (A.seq i))).measure).toReal))
      (𝓝 (Φ₀, Ψ₀)) (𝓝 0) :=
    tendsto_eval_inv_halmosAut hfst (a := Ψ₀.toAut⁻¹ (A.seq i)) (by simpa using hi)
  have h34 : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.2.toAut⁻¹ (A.seq i) ∆ Ψ₀.toAut⁻¹ (A.seq i)).measure).toReal +
        ((p.1.toAut⁻¹ (Ψ₀.toAut⁻¹ (A.seq i)) ∆ Φ₀.toAut⁻¹ (Ψ₀.toAut⁻¹ (A.seq i))).measure).toReal))
      (𝓝 (Φ₀, Ψ₀)) (𝓝 0) := by
    simpa only [add_zero] using h3.add h4
  have hinv : Tendsto (fun p : HalmosAut A × HalmosAut A ↦
      (((p.1 * p.2).toAut⁻¹ (A.seq i) ∆ (Φ₀ * Ψ₀).toAut⁻¹ (A.seq i)).measure).toReal)
      (𝓝 (Φ₀, Ψ₀)) (𝓝 0) := by
    have hmul_inv : ∀ p : HalmosAut A × HalmosAut A,
        (p.1 * p.2).toAut⁻¹ = p.2.toAut⁻¹ * p.1.toAut⁻¹ := fun p ↦ mul_inv_rev _ _
    simp only [hmul_inv]
    exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
      (fun p ↦ tendsto_mul_eval_toReal (Φ₁ := p.2.toAut⁻¹) (Φ₂ := p.1.toAut⁻¹)
        (Ψ₁ := Ψ₀.toAut⁻¹) (Ψ₂ := Φ₀.toAut⁻¹) hi) h34
  simpa only [toAut_mul, toAut_inv, mul_inv_rev, mul_zero, add_zero] using
    (tendsto_const_nhds (x := (2 : ℝ)⁻¹ ^ (i + 1))).mul (hinv.add hfwd)

/-- Topological group structure on `HalmosAut A` for any $\sigma$-finite measure `μ`. -/
instance instIsTopologicalGroup [SigmaFinite μ] : IsTopologicalGroup (HalmosAut A) where
  continuous_inv := by
    refine Isometry.continuous (Isometry.of_dist_eq fun Φ Ψ ↦ ?_)
    rw [dist_eq, dist_eq, toAut_inv, toAut_inv, admissibleHalmosDist_inv]
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨Φ₀, Ψ₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have htend : Tendsto (fun p : HalmosAut A × HalmosAut A ↦ dist (p.1 * p.2) (Φ₀ * Ψ₀))
        (𝓝 (Φ₀, Ψ₀)) (𝓝 0) := by
      simp_rw [dist_eq, admissibleHalmosDist_def]
      exact MeasureAlgebra.tendsto_tsum_zero_of_dominated (A.summable_weight.mul_left 2)
        (fun p i ↦ admissibleHalmosDist_term_nonneg A (p.1 * p.2).toAut (Φ₀ * Ψ₀).toAut i)
        (fun p i ↦ admissibleHalmosDist_term_le A (p.1 * p.2).toAut (Φ₀ * Ψ₀).toAut i)
        (tendsto_mul_halmosAut_term A Φ₀ Ψ₀)
    filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with p hp
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hp

@[ext]
private structure FiniteMeasureElem {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) where
  val : MeasureAlgebra ν
  lt_top : val.measure < ⊤

private noncomputable instance instMetricSpaceFiniteMeasureElem {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) : MetricSpace (FiniteMeasureElem ν) where
  dist a b := ((a.val ∆ b.val).measure).toReal
  dist_self a := by simp
  dist_comm a b := by rw [symmDiff_comm]
  dist_triangle a b c := MeasureAlgebra.toReal_symmDiff_triangle a.lt_top b.lt_top c.lt_top
  eq_of_dist_eq_zero {a b} h :=
    FiniteMeasureElem.ext (MeasureAlgebra.eq_of_toReal_symmDiff_eq_zero a.lt_top b.lt_top h)

@[simp]
private lemma dist_finiteMeasureElem {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (a b : FiniteMeasureElem ν) : dist a b = ((a.val ∆ b.val).measure).toReal :=
  rfl

private lemma separableSpace_finiteMeasureElem {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (B : MeasureAlgebra.AdmissibleDenseSeq ν) : SeparableSpace (FiniteMeasureElem ν) := by
  let d : ℕ → FiniteMeasureElem ν := fun i ↦ ⟨B.seq i, B.measure_lt_top i⟩
  have hd : DenseRange d := by
    rw [Metric.denseRange_iff]
    intro a ε hε
    obtain ⟨i, hi⟩ := B.dense a.val a.lt_top ε hε
    exact ⟨i, hi⟩
  exact hd.separableSpace continuous_of_discreteTopology

private lemma continuous_halmosAut_coord [SigmaFinite μ] (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (g : HalmosAut A → MeasureAlgebraAut μ)
    (hg : ∀ Φ Ψ : HalmosAut A, admissibleHalmosDist A (g Φ) (g Ψ) = dist Φ Ψ) (i : ℕ) :
    Continuous (fun Φ : HalmosAut A ↦
      (⟨g Φ (A.seq i), by simpa using A.measure_lt_top i⟩ : FiniteMeasureElem μ)) := by
  refine Metric.continuous_iff.mpr fun Φ ε hε ↦ ⟨ε / 2 ^ (i + 1), by positivity, fun Ψ hΨ ↦ ?_⟩
  rw [dist_finiteMeasureElem]
  have hle := toReal_symmDiff_le_admissibleHalmosDist A (g Ψ) (g Φ) i
  rw [hg] at hle
  calc ((g Ψ (A.seq i) ∆ g Φ (A.seq i)).measure).toReal
      ≤ 2 ^ (i + 1) * dist Ψ Φ := hle
    _ < 2 ^ (i + 1) * (ε / 2 ^ (i + 1)) := mul_lt_mul_of_pos_left hΨ (by positivity)
    _ = ε := by field_simp

/-- Separability of `HalmosAut A` for any $\sigma$-finite measure `μ`. -/
instance instSeparableSpace [SigmaFinite μ] : SeparableSpace (HalmosAut A) := by
  let _ : SeparableSpace (FiniteMeasureElem μ) := separableSpace_finiteMeasureElem A
  have _ : SecondCountableTopology (FiniteMeasureElem μ) :=
    UniformSpace.secondCountable_of_separable (FiniteMeasureElem μ)
  let ι : HalmosAut A → (ℕ → FiniteMeasureElem μ) × (ℕ → FiniteMeasureElem μ) := fun Φ ↦
    (fun i ↦ ⟨Φ.toAut (A.seq i), by simpa using A.measure_lt_top i⟩,
     fun i ↦ ⟨Φ.toAut⁻¹ (A.seq i), by simpa using A.measure_lt_top i⟩)
  have hind : IsInducing ι := by
    refine isInducing_iff_nhds.mpr fun Φ₀ ↦ le_antisymm ?_ ?_
    · refine Continuous.continuousAt ?_ |>.le_comap
      exact Continuous.prodMk
        (continuous_pi fun i ↦ continuous_halmosAut_coord A (fun Φ ↦ Φ.toAut)
          (fun _ _ ↦ rfl) i)
        (continuous_pi fun i ↦ continuous_halmosAut_coord A (fun Φ ↦ Φ.toAut⁻¹)
          (fun Φ Ψ ↦ admissibleHalmosDist_inv A Φ.toAut Ψ.toAut) i)
    · rw [← Filter.tendsto_id', Metric.tendsto_nhds]
      intro ε hε
      let f : HalmosAut A → ℕ → ℝ := fun Φ i ↦ (2 : ℝ)⁻¹ ^ (i + 1) *
        (((Φ.toAut⁻¹ (A.seq i) ∆ Φ₀.toAut⁻¹ (A.seq i)).measure).toReal +
          ((Φ.toAut (A.seq i) ∆ Φ₀.toAut (A.seq i)).measure).toReal)
      have htend : Tendsto (fun Φ ↦ ∑' i, f Φ i)
          (comap ι (𝓝 (ι Φ₀))) (𝓝 0) := by
        refine MeasureAlgebra.tendsto_tsum_zero_of_dominated (A.summable_weight.mul_left 2)
          (fun Φ i ↦ admissibleHalmosDist_term_nonneg A Φ.toAut Φ₀.toAut i)
          (fun Φ i ↦ admissibleHalmosDist_term_le A Φ.toAut Φ₀.toAut i) (fun i ↦ ?_)
        have h1 : Tendsto (fun Φ ↦ dist ((ι Φ).1 i) ((ι Φ₀).1 i))
            (comap ι (𝓝 (ι Φ₀))) (𝓝 0) := by
          have hcont : Continuous
              (fun p : (ℕ → FiniteMeasureElem μ) × (ℕ → FiniteMeasureElem μ) ↦ p.1 i) :=
            (continuous_apply i).comp continuous_fst
          have hc : Tendsto (fun p : (ℕ → FiniteMeasureElem μ) × (ℕ → FiniteMeasureElem μ) ↦
              dist (p.1 i) ((ι Φ₀).1 i)) (𝓝 (ι Φ₀)) (𝓝 0) := by
            simpa only [dist_self] using
              (hcont.continuousAt (x := ι Φ₀)).tendsto.dist
                (tendsto_const_nhds (x := (ι Φ₀).1 i))
          exact hc.comp tendsto_comap
        have h2 : Tendsto (fun Φ ↦ dist ((ι Φ).2 i) ((ι Φ₀).2 i))
            (comap ι (𝓝 (ι Φ₀))) (𝓝 0) := by
          have hcont : Continuous
              (fun p : (ℕ → FiniteMeasureElem μ) × (ℕ → FiniteMeasureElem μ) ↦ p.2 i) :=
            (continuous_apply i).comp continuous_snd
          have hc : Tendsto (fun p : (ℕ → FiniteMeasureElem μ) × (ℕ → FiniteMeasureElem μ) ↦
              dist (p.2 i) ((ι Φ₀).2 i)) (𝓝 (ι Φ₀)) (𝓝 0) := by
            simpa only [dist_self] using
              (hcont.continuousAt (x := ι Φ₀)).tendsto.dist
                (tendsto_const_nhds (x := (ι Φ₀).2 i))
          exact hc.comp tendsto_comap
        simpa only [f, dist_finiteMeasureElem, mul_zero, add_zero] using
          tendsto_const_nhds.mul (h2.add h1)
      filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with Φ hΦ
      have hdist_eq : ∑' i, f Φ i = dist Φ Φ₀ := by
        rw [dist_eq, admissibleHalmosDist_def]
      rw [Real.dist_eq, sub_zero, hdist_eq, abs_of_nonneg dist_nonneg] at hΦ
      simpa only [id_eq] using hΦ
  have _ : SecondCountableTopology (HalmosAut A) := hind.secondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

end HalmosAut

end MeasureAlgebraAut

end MeasureTheory
