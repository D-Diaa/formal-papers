/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SimpleFunc
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-!
# Finite-Measure Simple Functions and Averaging Projections on $L^r$

This module develops finite-measure simple functions $\mathrm{Simp}_{\mathrm{fin}}(X, \mu;
\mathbb{K})$ and the finite-rank averaging projections $P_{\mathcal{P}}^{(r)}$ on $L^r(\nu;
\mathbb{K})$ associated with positive finite-measure partitions $\mathcal{P}$, culminating in the
uniform finite-rank approximation theorem for compact operators into $L^{q_1}(\nu; \mathbb{K})$
($1 \le q_1 < \infty$).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Interpolation.finMeasSimpleFunc`: the $\mathbb{K}$-linear subspace
  $\mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$ of measurable simple functions with
  finite-measure support.
* `PaperLib.Interpolation.PosFinMeasPartition`: a finite family of pairwise disjoint measurable
  sets of positive finite measure.
* `PaperLib.Interpolation.avgProj`: the finite-rank averaging projection $P_{\mathcal{P}}^{(r)}$
  on $L^r(\nu; \mathbb{K})$ associated with a positive finite-measure partition $\mathcal{P}$.

## Main results

* `PaperLib.Interpolation.denseRange_finMeasSimpleFuncToLp`: density of finite-measure simple
  functions in $L^p(\mu; \mathbb{K})$ for $1 \le p < \infty$.
* `PaperLib.Interpolation.isCompactOperator_avgProj`: finite rank and compactness of
  $P_{\mathcal{P}}^{(r)}$.
* `PaperLib.Interpolation.exists_posFinMeasPartition_refinement`: existence of a common positive
  finite-measure refinement fixing finitely many finite-measure simple functions.
* `PaperLib.Interpolation.exists_posFinMeasPartition_opNorm_sub_comp_le`: uniform finite-rank
  approximation $\lVert (I - P_{\mathcal{P}}^{(q_1)}) \circ T_1 \rVert \le \varepsilon$ for
  compact operators into $L^{q_1}(\nu; \mathbb{K})$ ($1 \le q_1 < \infty$).

## References

* M. A. Krasnosel'skii, *On a theorem of M. Riesz*, Dokl. Akad. Nauk SSSR **131** (1960), 246–248.
* M. A. Krasnosel'skii, P. P. Zabreiko, E. I. Pustyl'nik, and P. E. Sobolevskii, *Integral
  Operators in Spaces of Summable Functions*, Noordhoff, Leiden, 1976, Theorem 3.10,
  `doi:10.1007/978-94-010-1542-4`.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.Interpolation

section FinMeasSimpleFunc

/-- The $\mathbb{K}$-linear subspace $\mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$ of
measurable simple functions $s \colon X \to \mathbb{K}$ whose support $\{x : s(x) \ne 0\}$ has
finite $\mu$-measure. -/
def finMeasSimpleFunc (α 𝕜 : Type*) [MeasurableSpace α] (μ : Measure α) [RCLike 𝕜] :
    Submodule 𝕜 (SimpleFunc α 𝕜) where
  carrier := {s : SimpleFunc α 𝕜 | μ {x | s x ≠ 0} < ∞}
  zero_mem' := by simp
  add_mem' := by
    intro s₁ s₂ hs₁ hs₂
    change μ {x | (s₁ + s₂) x ≠ 0} < ∞
    have hsub : {x | (s₁ + s₂) x ≠ 0} ⊆ {x | s₁ x ≠ 0} ∪ {x | s₂ x ≠ 0} := by
      intro x hx
      rw [Set.mem_ofPred_eq, FunLike.coe_add, Pi.add_apply] at hx
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hx (by rw [h.1, h.2, add_zero])
    exact (measure_mono hsub).trans_lt
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hs₁, hs₂⟩))
  smul_mem' := by
    intro c s hs
    change μ {x | (c • s) x ≠ 0} < ∞
    have hsub : {x | (c • s) x ≠ 0} ⊆ {x | s x ≠ 0} := by
      intro x hx
      rw [Set.mem_ofPred_eq, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hx
      intro h0
      exact hx (by rw [h0, mul_zero])
    exact (measure_mono hsub).trans_lt hs

/-- Membership in `finMeasSimpleFunc` characterizes finite $\mu$-measure of the support
$\{x : s(x) \ne 0\}$. -/
theorem mem_finMeasSimpleFunc_iff {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} (s : SimpleFunc α 𝕜) :
    s ∈ finMeasSimpleFunc α 𝕜 μ ↔ μ {x | s x ≠ 0} < ∞ :=
  Iff.rfl

/-- Membership in `finMeasSimpleFunc` is equivalent to Mathlib's `SimpleFunc.FinMeasSupp`. -/
theorem finMeasSimpleFunc_iff_finMeasSupp {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} (s : SimpleFunc α 𝕜) :
    s ∈ finMeasSimpleFunc α 𝕜 μ ↔ s.FinMeasSupp μ := by
  rw [mem_finMeasSimpleFunc_iff, SimpleFunc.finMeasSupp_iff]
  constructor
  · intro hs y hy
    refine (measure_mono ?_).trans_lt hs
    intro x hx
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [Set.mem_ofPred_eq, hx]
    exact hy
  · intro h
    simpa [Function.support] using s.measure_support_lt_top h

/-- Every $s \in \mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$ belongs to $L^r(\mu; \mathbb{K})$
for every $r \in [1, \infty]$ (indeed for every $r \in [0, \infty]$). -/
theorem memLp_of_mem_finMeasSimpleFunc {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {s : SimpleFunc α 𝕜} (hs : s ∈ finMeasSimpleFunc α 𝕜 μ) (r : ℝ≥0∞) :
    MemLp (s : α → 𝕜) r μ := by
  rw [finMeasSimpleFunc_iff_finMeasSupp, SimpleFunc.finMeasSupp_iff] at hs
  exact s.memLp_of_finite_measure_preimage r hs

/-- Conversely, for $1 \le p < \infty$, every measurable simple function in $L^p(\mu; \mathbb{K})$
lies in $\mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$. -/
theorem mem_finMeasSimpleFunc_of_memLp {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {s : SimpleFunc α 𝕜}
    (hs : MemLp (s : α → 𝕜) p μ) :
    s ∈ finMeasSimpleFunc α 𝕜 μ := by
  rw [finMeasSimpleFunc_iff_finMeasSupp]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  exact SimpleFunc.finMeasSupp_iff.2 fun y hy ↦ by
    have hlt : μ (Function.support (s : α → 𝕜)) < ∞ :=
      SimpleFunc.measure_support_lt_top_of_memLp s hs hp0 hp
    refine (measure_mono ?_).trans_lt hlt
    intro x hx
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [Function.mem_support, hx]
    exact hy

/-- The canonical $\mathbb{K}$-linear embedding of
$\mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$ into $L^r(\mu; \mathbb{K})$. -/
def finMeasSimpleFuncToLp (α 𝕜 : Type*) [MeasurableSpace α] [RCLike 𝕜] (μ : Measure α)
    (r : ℝ≥0∞) :
    finMeasSimpleFunc α 𝕜 μ →ₗ[𝕜] Lp 𝕜 r μ where
  toFun s := (memLp_of_mem_finMeasSimpleFunc s.2 r).toLp (s.1 : α → 𝕜)
  map_add' s₁ s₂ := by
    apply Lp.ext
    filter_upwards [(memLp_of_mem_finMeasSimpleFunc (s₁ + s₂).2 r).coeFn_toLp,
      (memLp_of_mem_finMeasSimpleFunc s₁.2 r).coeFn_toLp,
      (memLp_of_mem_finMeasSimpleFunc s₂.2 r).coeFn_toLp,
      Lp.coeFn_add ((memLp_of_mem_finMeasSimpleFunc s₁.2 r).toLp s₁.1)
        ((memLp_of_mem_finMeasSimpleFunc s₂.2 r).toLp s₂.1)] with x h₁₂ h₁ h₂ hadd
    rw [h₁₂, hadd, Pi.add_apply, h₁, h₂]
    rfl
  map_smul' c s := by
    apply Lp.ext
    filter_upwards [(memLp_of_mem_finMeasSimpleFunc (c • s).2 r).coeFn_toLp,
      (memLp_of_mem_finMeasSimpleFunc s.2 r).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_mem_finMeasSimpleFunc s.2 r).toLp s.1)] with x hcs hs hsmul
    rw [RingHom.id_apply, hcs, hsmul, Pi.smul_apply, hs]
    rfl

@[simp]
theorem coeFn_finMeasSimpleFuncToLp {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) (r : ℝ≥0∞) (s : finMeasSimpleFunc α 𝕜 μ) :
    (finMeasSimpleFuncToLp α 𝕜 μ r s : α → 𝕜) =ᵐ[μ] (s.1 : α → 𝕜) :=
  (memLp_of_mem_finMeasSimpleFunc s.2 r).coeFn_toLp

theorem norm_finMeasSimpleFuncToLp_eq_eLpNorm {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) (r : ℝ≥0∞) (s : finMeasSimpleFunc α 𝕜 μ) :
    ‖finMeasSimpleFuncToLp α 𝕜 μ r s‖ = (eLpNorm (s.1 : α → 𝕜) r μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_finMeasSimpleFuncToLp μ r s)]

/-- For $1 \le p < \infty$, the image of $\mathrm{Simp}_{\mathrm{fin}}(X, \mu; \mathbb{K})$ is
dense in $L^p(\mu; \mathbb{K})$. -/
theorem denseRange_finMeasSimpleFuncToLp {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    (μ : Measure α) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (finMeasSimpleFuncToLp α 𝕜 μ p) := by
  have hd : Dense (Lp.simpleFunc 𝕜 p μ : Set (Lp 𝕜 p μ)) := Lp.simpleFunc.dense hp
  rw [Metric.denseRange_iff]
  intro f ε hε
  obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.1 (hd.closure_eq ▸ Set.mem_univ f) ε hε
  let g' : Lp.simpleFunc 𝕜 p μ := ⟨g, hg_mem⟩
  let s : SimpleFunc α 𝕜 := Lp.simpleFunc.toSimpleFunc g'
  have hs_memLp : MemLp (s : α → 𝕜) p μ := Lp.simpleFunc.memLp g'
  have hs_fin : s ∈ finMeasSimpleFunc α 𝕜 μ :=
    mem_finMeasSimpleFunc_of_memLp Fact.out hp hs_memLp
  refine ⟨⟨s, hs_fin⟩, ?_⟩
  have heq : finMeasSimpleFuncToLp α 𝕜 μ p ⟨s, hs_fin⟩ = g := by
    apply Lp.ext
    exact (coeFn_finMeasSimpleFuncToLp μ p ⟨s, hs_fin⟩).trans
      (Lp.simpleFunc.toSimpleFunc_eq_toFun g')
  simpa [dist_eq_norm, heq] using hfg

end FinMeasSimpleFunc

section AvgProj

/-- A **positive finite-measure partition** on $(Y, \mathcal{B}, \nu)$ is a finite family
$(F_1, \dots, F_m)$ ($m \ge 0$) of pairwise disjoint measurable subsets satisfying
$0 < \nu(F_k) < \infty$ for every $k$. -/
structure PosFinMeasPartition {β : Type*} [MeasurableSpace β] (ν : Measure β) where
  /-- Number of parts in the partition. -/
  card : ℕ
  /-- The measurable subsets $F_k$. -/
  sets : Fin card → Set β
  /-- Each part $F_k$ is measurable. -/
  measurableSet' : ∀ k, MeasurableSet (sets k)
  /-- Distinct parts $F_k$ are pairwise disjoint. -/
  pairwiseDisjoint' : Pairwise fun i j ↦ Disjoint (sets i) (sets j)
  /-- Each part $F_k$ has strictly positive measure. -/
  measure_pos' : ∀ k, 0 < ν (sets k)
  /-- Each part $F_k$ has finite measure. -/
  measure_lt_top' : ∀ k, ν (sets k) < ∞

/-- The empty positive finite-measure partition ($m = 0$). -/
def PosFinMeasPartition.empty {β : Type*} [MeasurableSpace β] (ν : Measure β) :
    PosFinMeasPartition ν where
  card := 0
  sets := Fin.elim0
  measurableSet' k := k.elim0
  pairwiseDisjoint' k := k.elim0
  measure_pos' k := k.elim0
  measure_lt_top' k := k.elim0

instance {β : Type*} [MeasurableSpace β] (ν : Measure β) :
    Inhabited (PosFinMeasPartition ν) :=
  ⟨PosFinMeasPartition.empty ν⟩

theorem PosFinMeasPartition.measurableSet {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (P : PosFinMeasPartition ν) (k : Fin P.card) : MeasurableSet (P.sets k) :=
  P.measurableSet' k

theorem PosFinMeasPartition.pairwiseDisjoint {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (P : PosFinMeasPartition ν) : Pairwise fun i j ↦ Disjoint (P.sets i) (P.sets j) :=
  P.pairwiseDisjoint'

theorem PosFinMeasPartition.measure_pos {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (P : PosFinMeasPartition ν) (k : Fin P.card) : 0 < ν (P.sets k) :=
  P.measure_pos' k

theorem PosFinMeasPartition.measure_lt_top {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (P : PosFinMeasPartition ν) (k : Fin P.card) : ν (P.sets k) < ∞ :=
  P.measure_lt_top' k

theorem PosFinMeasPartition.measureReal_pos {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (P : PosFinMeasPartition ν) (k : Fin P.card) : 0 < ν.real (P.sets k) :=
  ENNReal.toReal_pos (P.measure_pos k).ne' (P.measure_lt_top k).ne

private lemma integrableOn_of_memLp_of_measure_lt_top {β 𝕜 : Type*} [MeasurableSpace β]
    {ν : Measure β} [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)] (g : Lp 𝕜 r ν) {s : Set β}
    (hs : ν s < ∞) : IntegrableOn (g : β → 𝕜) s ν := by
  have hfin : IsFiniteMeasure (ν.restrict s) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hs⟩
  exact ((Lp.memLp g).mono_measure Measure.restrict_le_self).integrable Fact.out

private def avgCoeff {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (g : β → 𝕜) (k : Fin P.card) : 𝕜 :=
  (ν.real (P.sets k))⁻¹ • ∫ y in P.sets k, g y ∂ν

private lemma simpleFunc_sum_apply {ι β E : Type*} [MeasurableSpace β] [AddCommMonoid E]
    (s : Finset ι) (f : ι → SimpleFunc β E) (y : β) :
    (∑ i ∈ s, f i) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lp_coeFn_finset_sum {ι β E : Type*} [MeasurableSpace β] {ν : Measure β}
    [NormedAddCommGroup E] {r : ℝ≥0∞} (s : Finset ι) (f : ι → Lp E r ν) :
    (∑ i ∈ s, f i : Lp E r ν) =ᵐ[ν] fun y ↦ ∑ i ∈ s, (f i : β → E) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E r ν] with y hy
    simpa [Finset.sum_empty] using hy
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with y hadd hih
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_measurable {ι β : Type*} [MeasurableSpace β] (ν : Measure β)
    (s : Finset ι) (f : ι → β → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ y, ∑ i ∈ s, f i y ∂ν = ∑ i ∈ s, ∫⁻ y, f i y ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

/-- The averaging simple function $s_{\mathcal{P}}(g) \in \mathrm{Simp}_{\mathrm{fin}}(Y, \nu;
\mathbb{K})$ associated with a positive finite-measure partition $\mathcal{P}$ and a function
$g \colon Y \to \mathbb{K}$. -/
def avgSimpleFunc {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (g : β → 𝕜) : SimpleFunc β 𝕜 :=
  ∑ k : Fin P.card,
    SimpleFunc.piecewise (P.sets k) (P.measurableSet k)
      (SimpleFunc.const β (avgCoeff P g k)) (SimpleFunc.const β 0)

theorem avgSimpleFunc_apply_of_mem {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (g : β → 𝕜) {k : Fin P.card} {y : β} (hy : y ∈ P.sets k) :
    avgSimpleFunc P g y = (ν.real (P.sets k))⁻¹ • ∫ x in P.sets k, g x ∂ν := by
  rw [avgSimpleFunc, simpleFunc_sum_apply]
  rw [Finset.sum_eq_single k]
  · simp [SimpleFunc.piecewise_apply, hy, avgCoeff]
  · intro j _ hjk
    have hnot : y ∉ P.sets j :=
      fun hyj ↦ Set.disjoint_left.1 (P.pairwiseDisjoint hjk.symm) hy hyj
    simp [SimpleFunc.piecewise_apply, hnot]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem avgSimpleFunc_apply_of_notMem {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β}
    [RCLike 𝕜] (P : PosFinMeasPartition ν) (g : β → 𝕜) {y : β}
    (hy : ∀ k : Fin P.card, y ∉ P.sets k) :
    avgSimpleFunc P g y = 0 := by
  rw [avgSimpleFunc, simpleFunc_sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [SimpleFunc.piecewise_apply, hy j]

/-- `avgSimpleFunc P g` belongs to $\mathrm{Simp}_{\mathrm{fin}}(Y, \nu; \mathbb{K})$. -/
theorem avgSimpleFunc_mem_finMeasSimpleFunc {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β}
    [RCLike 𝕜] (P : PosFinMeasPartition ν) (g : β → 𝕜) :
    avgSimpleFunc P g ∈ finMeasSimpleFunc β 𝕜 ν := by
  rw [mem_finMeasSimpleFunc_iff]
  have hsub : {y : β | avgSimpleFunc P g y ≠ 0} ⊆ ⋃ k : Fin P.card, P.sets k := by
    intro y hy
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    exact hy (avgSimpleFunc_apply_of_notMem P g hnot)
  refine (measure_mono hsub).trans_lt ?_
  exact (measure_iUnion_fintype_le ν P.sets).trans_lt
    (ENNReal.sum_lt_top.2 fun k _ ↦ P.measure_lt_top k)

private lemma eLpNorm_avgSimpleFunc_le_of_top {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β}
    [RCLike 𝕜] (P : PosFinMeasPartition ν) (g : Lp 𝕜 ∞ ν) :
    eLpNorm (avgSimpleFunc P g : β → 𝕜) ∞ ν ≤ eLpNorm (g : β → 𝕜) ∞ ν := by
  rw [eLpNorm_exponent_top (avgSimpleFunc P g).stronglyMeasurable.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : ∃ k : Fin P.card, y ∈ P.sets k
  · obtain ⟨k, hyk⟩ := hy
    rw [avgSimpleFunc_apply_of_mem P g hyk]
    have hpos : 0 < ν.real (P.sets k) := P.measureReal_pos k
    have hne : ν (P.sets k) ≠ 0 := (P.measure_pos k).ne'
    have htop : ν (P.sets k) ≠ ∞ := (P.measure_lt_top k).ne
    have hae_le : ∀ᵐ x ∂(ν.restrict (P.sets k)), ‖g x‖ₑ ≤ eLpNorm (g : β → 𝕜) ∞ ν := by
      refine ae_restrict_of_ae ?_
      filter_upwards [eNorm_ae_le_eLpNormEssSup (g : β → 𝕜) ν] with x hx
      exact hx.trans eLpNormEssSup_le_eLpNorm_top
    calc
      ‖(ν.real (P.sets k))⁻¹ • ∫ x in P.sets k, g x ∂ν‖ₑ
          = (ν (P.sets k))⁻¹ * ‖∫ x in P.sets k, g x ∂ν‖ₑ := by
            rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hpos),
              ENNReal.ofReal_inv_of_pos hpos, Measure.real, ENNReal.ofReal_toReal htop]
      _ ≤ (ν (P.sets k))⁻¹ * ∫⁻ x in P.sets k, ‖g x‖ₑ ∂ν := by
            gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ (ν (P.sets k))⁻¹ * ∫⁻ _ in P.sets k, eLpNorm (g : β → 𝕜) ∞ ν ∂ν := by
            have hle := lintegral_mono_ae hae_le
            gcongr
      _ = (ν (P.sets k))⁻¹ * (ν (P.sets k) * eLpNorm (g : β → 𝕜) ∞ ν) := by
            rw [setLIntegral_const, mul_comm (eLpNorm (g : β → 𝕜) ∞ ν)]
      _ = eLpNorm (g : β → 𝕜) ∞ ν := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hne htop, one_mul]
  · push Not at hy
    rw [avgSimpleFunc_apply_of_notMem P g hy, eNorm_zero]
    exact bot_le

private lemma lintegral_avgSimpleFunc_part_le {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β}
    [RCLike 𝕜] {r : ℝ≥0∞} [Fact (1 ≤ r)] (P : PosFinMeasPartition ν) (g : Lp 𝕜 r ν)
    (hr : r ≠ ∞) (k : Fin P.card) :
    ν (P.sets k) * ‖avgCoeff P g k‖ₑ ^ r.toReal ≤ ∫⁻ x in P.sets k, ‖g x‖ₑ ^ r.toReal ∂ν := by
  have hr1 : 1 ≤ r.toReal := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hr (Fact.out : (1 : ℝ≥0∞) ≤ r)
  have hrpos : 0 < r.toReal := zero_lt_one.trans_le hr1
  have hpos : 0 < ν.real (P.sets k) := P.measureReal_pos k
  have hne : ν (P.sets k) ≠ 0 := (P.measure_pos k).ne'
  have htop : ν (P.sets k) ≠ ∞ := (P.measure_lt_top k).ne
  have hcoe : ‖avgCoeff P g k‖ₑ ≤ (ν (P.sets k))⁻¹ * ∫⁻ x in P.sets k, ‖g x‖ₑ ∂ν := by
    rw [avgCoeff, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hpos),
      ENNReal.ofReal_inv_of_pos hpos, Measure.real, ENNReal.ofReal_toReal htop]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  by_cases hreq : r.toReal = 1
  · rw [hreq]
    simp only [ENNReal.rpow_one]
    calc
      ν (P.sets k) * ‖avgCoeff P g k‖ₑ
          ≤ ν (P.sets k) * ((ν (P.sets k))⁻¹ * ∫⁻ x in P.sets k, ‖g x‖ₑ ∂ν) := by gcongr
      _ = ∫⁻ x in P.sets k, ‖g x‖ₑ ∂ν := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hne htop, one_mul]
  · have hrgt : 1 < r.toReal := lt_of_le_of_ne hr1 (Ne.symm hreq)
    set q : ℝ := r.toReal.conjExponent
    have hpq : r.toReal.HolderConjugate q := Real.HolderConjugate.conjExponent hrgt
    have hg_meas : AEMeasurable (fun x ↦ ‖g x‖ₑ) (ν.restrict (P.sets k)) :=
      (Lp.aestronglyMeasurable g).eNorm.mono_measure Measure.restrict_le_self
    have hholder :
        ∫⁻ x in P.sets k, ‖g x‖ₑ ∂ν ≤
          (∫⁻ x in P.sets k, ‖g x‖ₑ ^ r.toReal ∂ν) ^ (1 / r.toReal) *
            (ν (P.sets k)) ^ (1 / q) := by
      have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict (P.sets k)) hpq hg_meas
        (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simpa [Measure.restrict_apply_univ] using hmul
    have hpow :
        ‖avgCoeff P g k‖ₑ ^ r.toReal ≤
          ((ν (P.sets k))⁻¹ *
            ((∫⁻ x in P.sets k, ‖g x‖ₑ ^ r.toReal ∂ν) ^ (1 / r.toReal) *
              (ν (P.sets k)) ^ (1 / q))) ^ r.toReal := by
      refine ENNReal.rpow_le_rpow (hcoe.trans ?_) hrpos.le
      gcongr
    have hq_exp : (1 / q) * r.toReal = r.toReal - 1 := by
      have hinv := hpq.inv_add_inv_eq_one
      have hr0 : r.toReal ≠ 0 := hrpos.ne'
      field_simp at hinv ⊢
      linarith
    calc
      ν (P.sets k) * ‖avgCoeff P g k‖ₑ ^ r.toReal
          ≤ ν (P.sets k) *
              ((ν (P.sets k))⁻¹ ^ r.toReal *
                (((∫⁻ x in P.sets k, ‖g x‖ₑ ^ r.toReal ∂ν) ^ (1 / r.toReal)) ^ r.toReal *
                  ((ν (P.sets k)) ^ (1 / q)) ^ r.toReal)) := by
            gcongr
            exact hpow.trans_eq (by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hrpos.le,
                ENNReal.mul_rpow_of_nonneg _ _ hrpos.le])
      _ = ν (P.sets k) * (ν (P.sets k))⁻¹ ^ r.toReal *
            (ν (P.sets k)) ^ (r.toReal - 1) * ∫⁻ x in P.sets k, ‖g x‖ₑ ^ r.toReal ∂ν := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hrpos.ne', ENNReal.rpow_one,
              ← ENNReal.rpow_mul, hq_exp]
            ring
      _ = ∫⁻ x in P.sets k, ‖g x‖ₑ ^ r.toReal ∂ν := by
            have hpow_inv : (ν (P.sets k))⁻¹ ^ r.toReal = (ν (P.sets k) ^ r.toReal)⁻¹ := by
              rw [ENNReal.inv_rpow]
            have hmul_nu :
                ν (P.sets k) * (ν (P.sets k)) ^ (r.toReal - 1) = ν (P.sets k) ^ r.toReal := by
              nth_rw 1 [← ENNReal.rpow_one (ν (P.sets k))]
              rw [← ENNReal.rpow_add 1 (r.toReal - 1) hne htop, add_sub_cancel]
            have hcoeff_one :
                ν (P.sets k) * (ν (P.sets k))⁻¹ ^ r.toReal * (ν (P.sets k)) ^ (r.toReal - 1) =
                  1 := by
              calc
                ν (P.sets k) * (ν (P.sets k))⁻¹ ^ r.toReal * (ν (P.sets k)) ^ (r.toReal - 1)
                    = (ν (P.sets k) * (ν (P.sets k)) ^ (r.toReal - 1)) *
                        (ν (P.sets k) ^ r.toReal)⁻¹ := by rw [hpow_inv]; ring
                _ = ν (P.sets k) ^ r.toReal * (ν (P.sets k) ^ r.toReal)⁻¹ := by rw [hmul_nu]
                _ = 1 := ENNReal.mul_inv_cancel (ENNReal.rpow_pos (P.measure_pos k) htop).ne'
                    (ENNReal.rpow_ne_top_of_nonneg hrpos.le htop)
            rw [hcoeff_one, one_mul]

private lemma eLpNorm_avgSimpleFunc_le {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β}
    [RCLike 𝕜] (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] (g : Lp 𝕜 r ν) :
    eLpNorm (avgSimpleFunc P g : β → 𝕜) r ν ≤ eLpNorm (g : β → 𝕜) r ν := by
  by_cases hr : r = ∞
  · subst hr
    exact eLpNorm_avgSimpleFunc_le_of_top P g
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ r)).ne'
    have hr1 : 1 ≤ r.toReal := by
      simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hr (Fact.out : (1 : ℝ≥0∞) ≤ r)
    have hrpos : 0 < r.toReal := zero_lt_one.trans_le hr1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr
        (avgSimpleFunc P g).stronglyMeasurable.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr (Lp.aestronglyMeasurable g)]
    refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.2 hrpos.le)
    have hpt :
        (fun y : β ↦ ‖avgSimpleFunc P g y‖ₑ ^ r.toReal) =
          fun y : β ↦ ∑ k : Fin P.card, (P.sets k).indicator
            (fun _ ↦ ‖avgCoeff P g k‖ₑ ^ r.toReal) y := by
      ext y
      by_cases hy : ∃ k : Fin P.card, y ∈ P.sets k
      · obtain ⟨k, hyk⟩ := hy
        rw [avgSimpleFunc_apply_of_mem P g hyk, Finset.sum_eq_single k]
        · simp [Set.indicator_of_mem hyk, avgCoeff]
        · intro j _ hjk
          have hnot : y ∉ P.sets j :=
            fun hyj ↦ Set.disjoint_left.1 (P.pairwiseDisjoint hjk.symm) hyk hyj
          simp [Set.indicator_of_notMem hnot]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      · push Not at hy
        rw [avgSimpleFunc_apply_of_notMem P g hy, eNorm_zero, ENNReal.zero_rpow_of_pos hrpos]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Set.indicator_of_notMem (hy j)]
    rw [hpt, lintegral_finset_sum_measurable ν _ _ (fun k _ ↦
      Measurable.indicator measurable_const (P.measurableSet k))]
    have hterm :
        ∀ k : Fin P.card,
          ∫⁻ y, (P.sets k).indicator (fun _ ↦ ‖avgCoeff P g k‖ₑ ^ r.toReal) y ∂ν ≤
            ∫⁻ y in P.sets k, ‖g y‖ₑ ^ r.toReal ∂ν := by
      intro k
      rw [lintegral_indicator (P.measurableSet k), setLIntegral_const, mul_comm]
      exact lintegral_avgSimpleFunc_part_le P g hr k
    calc
      ∑ k : Fin P.card,
          ∫⁻ y, (P.sets k).indicator (fun _ ↦ ‖avgCoeff P g k‖ₑ ^ r.toReal) y ∂ν
          ≤ ∑ k : Fin P.card, ∫⁻ y in P.sets k, ‖g y‖ₑ ^ r.toReal ∂ν :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ∫⁻ y in ⋃ k : Fin P.card, P.sets k, ‖g y‖ₑ ^ r.toReal ∂ν := by
            symm
            exact (lintegral_iUnion P.measurableSet P.pairwiseDisjoint _).trans (tsum_fintype _)
      _ ≤ ∫⁻ y, ‖g y‖ₑ ^ r.toReal ∂ν := setLIntegral_le_lintegral _ _

/-- The averaging projection $P_{\mathcal{P}}^{(r)} \colon L^r(\nu; \mathbb{K}) \to L^r(\nu;
\mathbb{K})$ associated with a positive finite-measure partition $\mathcal{P}$. -/
def avgProj {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Lp 𝕜 r ν →L[𝕜] Lp 𝕜 r ν :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ finMeasSimpleFuncToLp β 𝕜 ν r
        ⟨avgSimpleFunc P g, avgSimpleFunc_mem_finMeasSimpleFunc P g⟩
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [coeFn_finMeasSimpleFuncToLp ν r
            ⟨avgSimpleFunc P (g₁ + g₂), avgSimpleFunc_mem_finMeasSimpleFunc P (g₁ + g₂)⟩,
          coeFn_finMeasSimpleFuncToLp ν r
            ⟨avgSimpleFunc P g₁, avgSimpleFunc_mem_finMeasSimpleFunc P g₁⟩,
          coeFn_finMeasSimpleFuncToLp ν r
            ⟨avgSimpleFunc P g₂, avgSimpleFunc_mem_finMeasSimpleFunc P g₂⟩,
          Lp.coeFn_add (finMeasSimpleFuncToLp β 𝕜 ν r
              ⟨avgSimpleFunc P g₁, avgSimpleFunc_mem_finMeasSimpleFunc P g₁⟩)
            (finMeasSimpleFuncToLp β 𝕜 ν r
              ⟨avgSimpleFunc P g₂, avgSimpleFunc_mem_finMeasSimpleFunc P g₂⟩)] with y h₁₂ h₁ h₂ hadd
        rw [h₁₂, hadd, Pi.add_apply, h₁, h₂]
        have hlin : ∀ k, avgCoeff P (g₁ + g₂) k = avgCoeff P g₁ k + avgCoeff P g₂ k := by
          intro k
          have hint₁ := integrableOn_of_memLp_of_measure_lt_top g₁ (P.measure_lt_top k)
          have hint₂ := integrableOn_of_memLp_of_measure_lt_top g₂ (P.measure_lt_top k)
          have hae : (fun x ↦ (g₁ + g₂ : Lp 𝕜 r ν) x) =ᵐ[ν.restrict (P.sets k)]
              fun x ↦ g₁ x + g₂ x :=
            ae_restrict_of_ae (Lp.coeFn_add g₁ g₂)
          simp only [avgCoeff]
          rw [integral_congr_ae hae, integral_add hint₁ hint₂, smul_add]
        by_cases hy : ∃ k : Fin P.card, y ∈ P.sets k
        · obtain ⟨k, hyk⟩ := hy
          rw [avgSimpleFunc_apply_of_mem P _ hyk, avgSimpleFunc_apply_of_mem P _ hyk,
            avgSimpleFunc_apply_of_mem P _ hyk]
          exact hlin k
        · push Not at hy
          rw [avgSimpleFunc_apply_of_notMem P _ hy, avgSimpleFunc_apply_of_notMem P _ hy,
            avgSimpleFunc_apply_of_notMem P _ hy, add_zero]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [coeFn_finMeasSimpleFuncToLp ν r
            ⟨avgSimpleFunc P (c • g), avgSimpleFunc_mem_finMeasSimpleFunc P (c • g)⟩,
          coeFn_finMeasSimpleFuncToLp ν r
            ⟨avgSimpleFunc P g, avgSimpleFunc_mem_finMeasSimpleFunc P g⟩,
          Lp.coeFn_smul c (finMeasSimpleFuncToLp β 𝕜 ν r
              ⟨avgSimpleFunc P g, avgSimpleFunc_mem_finMeasSimpleFunc P g⟩)] with y hcg hg hsmul
        rw [RingHom.id_apply, hcg, hsmul, Pi.smul_apply, hg]
        have hlin : ∀ k, avgCoeff P (c • g) k = c • avgCoeff P g k := by
          intro k
          have hae : (fun x ↦ (c • g : Lp 𝕜 r ν) x) =ᵐ[ν.restrict (P.sets k)]
              fun x ↦ c • g x :=
            ae_restrict_of_ae (Lp.coeFn_smul c g)
          simp only [avgCoeff]
          rw [integral_congr_ae hae, integral_smul, smul_comm]
        by_cases hy : ∃ k : Fin P.card, y ∈ P.sets k
        · obtain ⟨k, hyk⟩ := hy
          rw [avgSimpleFunc_apply_of_mem P _ hyk, avgSimpleFunc_apply_of_mem P _ hyk]
          exact hlin k
        · push Not at hy
          rw [avgSimpleFunc_apply_of_notMem P _ hy, avgSimpleFunc_apply_of_notMem P _ hy,
            smul_zero] }
    1
    (fun g ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_finMeasSimpleFuncToLp_eq_eLpNorm,
        Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_avgSimpleFunc_le P r g))

theorem coeFn_avgProj {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] (g : Lp 𝕜 r ν) :
    (avgProj P r g : β → 𝕜) =ᵐ[ν] (avgSimpleFunc P g : β → 𝕜) :=
  coeFn_finMeasSimpleFuncToLp ν r
    ⟨avgSimpleFunc P g, avgSimpleFunc_mem_finMeasSimpleFunc P g⟩

/-- Operator norm bound $\lVert P_{\mathcal{P}}^{(r)} \rVert \le 1$. -/
theorem norm_avgProj_le_one {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    ‖avgProj (𝕜 := 𝕜) P r‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Contractivity of the averaging projection: $\lVert P_{\mathcal{P}}^{(r)} g \rVert_{L^r(\nu)}
\le \lVert g \rVert_{L^r(\nu)}$. -/
theorem norm_avgProj_apply_le {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] (g : Lp 𝕜 r ν) :
    ‖avgProj (𝕜 := 𝕜) P r g‖ ≤ ‖g‖ :=
  (ContinuousLinearMap.le_opNorm (avgProj (𝕜 := 𝕜) P r) g).trans
    (mul_le_of_le_one_left (norm_nonneg g) (norm_avgProj_le_one (𝕜 := 𝕜) P r))

/-- Residual bound $\lVert (I - P_{\mathcal{P}}^{(r)}) g \rVert_{L^r(\nu)} \le 2 \lVert g
\rVert_{L^r(\nu)}$. -/
theorem norm_id_sub_avgProj_apply_le {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] (g : Lp 𝕜 r ν) :
    ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 r ν) - avgProj (𝕜 := 𝕜) P r) g‖ ≤ 2 * ‖g‖ := by
  calc
    ‖g - avgProj (𝕜 := 𝕜) P r g‖ ≤ ‖g‖ + ‖avgProj (𝕜 := 𝕜) P r g‖ := norm_sub_le _ _
    _ ≤ ‖g‖ + ‖g‖ := by gcongr; exact norm_avgProj_apply_le P r g
    _ = 2 * ‖g‖ := (two_mul _).symm

/-- Operator norm bound $\lVert I - P_{\mathcal{P}}^{(r)} \rVert \le 2$. -/
theorem norm_id_sub_avgProj_le_two {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    ‖ContinuousLinearMap.id 𝕜 (Lp 𝕜 r ν) - avgProj (𝕜 := 𝕜) P r‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_id_sub_avgProj_apply_le P r)

private lemma partIndicator_mem {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (k : Fin P.card) :
    SimpleFunc.piecewise (P.sets k) (P.measurableSet k)
      (SimpleFunc.const β (1 : 𝕜)) (SimpleFunc.const β 0) ∈ finMeasSimpleFunc β 𝕜 ν := by
  rw [mem_finMeasSimpleFunc_iff]
  refine (measure_mono ?_).trans_lt (P.measure_lt_top k)
  intro y hy
  by_contra hnot
  simp [SimpleFunc.piecewise_apply, hnot] at hy

/-- The indicator $[\mathbf{1}_{F_k}]_{L^r}$ of the $k$-th part of a positive finite-measure
partition $\mathcal{P}$ in $L^r(\nu; \mathbb{K})$. -/
def partIndicatorLp {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) (k : Fin P.card) : Lp 𝕜 r ν :=
  finMeasSimpleFuncToLp β 𝕜 ν r ⟨_, partIndicator_mem P k⟩

/-- The range of $P_{\mathcal{P}}^{(r)}$ lies in the finite-dimensional span of the partition
indicators $[\mathbf{1}_{F_k}]_{L^r}$. -/
theorem range_avgProj_le_span {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    LinearMap.range (avgProj (𝕜 := 𝕜) P r).toLinearMap ≤
      Submodule.span 𝕜 (Set.range (partIndicatorLp (𝕜 := 𝕜) P r)) := by
  rintro _ ⟨g, rfl⟩
  have heq : avgProj P r g = ∑ k : Fin P.card, avgCoeff P g k • partIndicatorLp P r k := by
    apply Lp.ext
    filter_upwards [coeFn_avgProj P r g,
      lp_coeFn_finset_sum (Finset.univ : Finset (Fin P.card))
        (fun k ↦ avgCoeff P g k • partIndicatorLp (𝕜 := 𝕜) P r k),
      Filter.eventually_all.2 fun k : Fin P.card ↦
        (Lp.coeFn_smul (avgCoeff P g k) (partIndicatorLp (𝕜 := 𝕜) P r k)).and
          (coeFn_finMeasSimpleFuncToLp (𝕜 := 𝕜) ν r ⟨_, partIndicator_mem P k⟩)]
      with y hy hsum hall
    rw [hy, hsum, avgSimpleFunc, simpleFunc_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨hx₁, hx₂⟩ := hall k
    rw [hx₁, Pi.smul_apply]
    change _ = avgCoeff P g k • (partIndicatorLp (𝕜 := 𝕜) P r k : β → 𝕜) y
    rw [partIndicatorLp, hx₂]
    simp [SimpleFunc.piecewise_apply, smul_eq_mul]
  change avgProj P r g ∈ Submodule.span 𝕜 (Set.range (partIndicatorLp (𝕜 := 𝕜) P r))
  rw [heq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self k))

/-- Every averaging projection $P_{\mathcal{P}}^{(r)}$ has finite rank and is therefore compact on
$L^r(\nu; \mathbb{K})$. -/
theorem isCompactOperator_avgProj {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    IsCompactOperator (avgProj (𝕜 := 𝕜) P r) := by
  let S : Submodule 𝕜 (Lp 𝕜 r ν) := Submodule.span 𝕜 (Set.range (partIndicatorLp P r))
  have hfin : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let Tcod : Lp 𝕜 r ν →L[𝕜] S :=
    (avgProj P r).codRestrict S (fun g ↦ range_avgProj_le_span P r ⟨g, rfl⟩)
  have hfac : (avgProj (𝕜 := 𝕜) P r : Lp 𝕜 r ν → Lp 𝕜 r ν) =
      ⇑(S.subtypeL) ∘ ⇑(ContinuousLinearMap.id 𝕜 S) ∘ ⇑Tcod := rfl
  rw [hfac]
  exact ((isCompactOperator_id_iff_finiteDimensional.2 hfin).comp_clm Tcod).clm_comp S.subtypeL

/-- Cross-exponent compatibility of averaging simple functions: if $g_1 =_{\nu\text{-a.e.}} g_2$,
then $s_{\mathcal{P}}(g_1) = s_{\mathcal{P}}(g_2)$ everywhere on $Y$. -/
theorem avgSimpleFunc_eq_of_ae_eq {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) {g₁ g₂ : β → 𝕜} (hg : g₁ =ᵐ[ν] g₂) :
    avgSimpleFunc P g₁ = avgSimpleFunc P g₂ := by
  ext y
  have hcoeff : ∀ k : Fin P.card, avgCoeff P g₁ k = avgCoeff P g₂ k := fun k ↦ by
    simp only [avgCoeff]
    rw [integral_congr_ae (ae_restrict_of_ae hg)]
  simp only [avgSimpleFunc, simpleFunc_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k]

/-- Cross-exponent compatibility of $P_{\mathcal{P}}^{(r)}$: if $g_1 \in L^{r_1}(\nu)$ and
$g_2 \in L^{r_2}(\nu)$ agree $\nu$-a.e., then $P_{\mathcal{P}}^{(r_1)}(g_1) =_{\nu\text{-a.e.}}
P_{\mathcal{P}}^{(r_2)}(g_2)$. -/
theorem coeFn_avgProj_ae_eq {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    {g₁ : Lp 𝕜 r₁ ν} {g₂ : Lp 𝕜 r₂ ν} (hg : (g₁ : β → 𝕜) =ᵐ[ν] (g₂ : β → 𝕜)) :
    (avgProj P r₁ g₁ : β → 𝕜) =ᵐ[ν] (avgProj P r₂ g₂ : β → 𝕜) := by
  filter_upwards [coeFn_avgProj P r₁ g₁, coeFn_avgProj P r₂ g₂] with y h₁ h₂
  rw [h₁, h₂, avgSimpleFunc_eq_of_ae_eq P hg]

/-- Invariance of adapted simple functions under averaging projections: if
$s = \sum_{k=1}^m c_k \mathbf{1}_{F_k}$, then $P_{\mathcal{P}}^{(r)}([s]_{L^r}) = [s]_{L^r}$. -/
theorem avgProj_sum_piecewise {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β} [RCLike 𝕜]
    (P : PosFinMeasPartition ν) (r : ℝ≥0∞) [Fact (1 ≤ r)] (c : Fin P.card → 𝕜) :
    let s : SimpleFunc β 𝕜 := ∑ k : Fin P.card,
      SimpleFunc.piecewise (P.sets k) (P.measurableSet k)
        (SimpleFunc.const β (c k)) (SimpleFunc.const β 0)
    ∃ hs : s ∈ finMeasSimpleFunc β 𝕜 ν,
      avgProj P r (finMeasSimpleFuncToLp β 𝕜 ν r ⟨s, hs⟩) =
        finMeasSimpleFuncToLp β 𝕜 ν r ⟨s, hs⟩ := by
  intro s
  have hs : s ∈ finMeasSimpleFunc β 𝕜 ν := by
    rw [mem_finMeasSimpleFunc_iff]
    have hsub : {y : β | s y ≠ 0} ⊆ ⋃ k : Fin P.card, P.sets k := by
      intro y hy
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hy
      simp only [s, simpleFunc_sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [SimpleFunc.piecewise_apply, hnot k]
    exact (measure_mono hsub).trans_lt ((measure_iUnion_fintype_le ν P.sets).trans_lt
      (ENNReal.sum_lt_top.2 fun k _ ↦ P.measure_lt_top k))
  refine ⟨hs, ?_⟩
  apply Lp.ext
  have hae : (finMeasSimpleFuncToLp β 𝕜 ν r ⟨s, hs⟩ : β → 𝕜) =ᵐ[ν] (s : β → 𝕜) :=
    coeFn_finMeasSimpleFuncToLp ν r ⟨s, hs⟩
  filter_upwards [coeFn_avgProj P r (finMeasSimpleFuncToLp β 𝕜 ν r ⟨s, hs⟩), hae] with y hy₁ hy₂
  rw [hy₁, avgSimpleFunc_eq_of_ae_eq P hae, hy₂]
  have hcoeff : ∀ k : Fin P.card, avgCoeff P s k = c k := by
    intro k
    have hint_eq : ∫ x in P.sets k, s x ∂ν = ∫ _ in P.sets k, c k ∂ν := by
      refine setIntegral_congr_fun (P.measurableSet k) fun x hx ↦ ?_
      simp only [s, simpleFunc_sum_apply]
      rw [Finset.sum_eq_single k]
      · simp [SimpleFunc.piecewise_apply, hx]
      · intro j _ hjk
        have hnot : x ∉ P.sets j :=
          fun hxj ↦ Set.disjoint_left.1 (P.pairwiseDisjoint hjk.symm) hx hxj
        simp [SimpleFunc.piecewise_apply, hnot]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    simp only [avgCoeff, hint_eq, setIntegral_const, smul_smul,
      inv_mul_cancel₀ (P.measureReal_pos k).ne', one_smul]
  simp only [avgSimpleFunc]
  rw [simpleFunc_sum_apply, simpleFunc_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hcoeff k]

end AvgProj

section CommonRefinementAndApprox

/-- **Common refinement of finite-measure simple functions**: for any finite family
$s_1, \dots, s_N \in \mathrm{Simp}_{\mathrm{fin}}(Y, \nu; \mathbb{K})$, there exists a positive
finite-measure partition $\mathcal{P}$ such that $P_{\mathcal{P}}^{(r)}([s_j]_{L^r}) =
[s_j]_{L^r}$ for every $j$ and every $r \in [1, \infty]$. -/
theorem exists_posFinMeasPartition_refinement {β 𝕜 : Type*} [MeasurableSpace β] {ν : Measure β}
    [RCLike 𝕜] {N : ℕ} (s : Fin N → finMeasSimpleFunc β 𝕜 ν) :
    ∃ P : PosFinMeasPartition ν, ∀ (j : Fin N) (r : ℝ≥0∞) [Fact (1 ≤ r)],
      avgProj P r (finMeasSimpleFuncToLp β 𝕜 ν r (s j)) =
        finMeasSimpleFuncToLp β 𝕜 ν r (s j) := by
  classical
  let Φ : SimpleFunc β (Fin N → 𝕜) := SimpleFunc.pi fun j ↦ (s j).1
  let V : Finset (Fin N → 𝕜) := Φ.range.filter fun v ↦ v ≠ 0 ∧ 0 < ν (Φ ⁻¹' {v})
  let e : Fin V.card ≃ V := V.equivFin.symm
  have hv_mem : ∀ k : Fin V.card, (e k).1 ∈ Φ.range ∧ (e k).1 ≠ 0 ∧ 0 < ν (Φ ⁻¹' {(e k).1}) :=
    fun k ↦ Finset.mem_filter.1 (e k).2
  have hv_lt : ∀ k : Fin V.card, ν (Φ ⁻¹' {(e k).1}) < ∞ := by
    intro k
    obtain ⟨_, hne, _⟩ := hv_mem k
    have hex : ∃ j : Fin N, (e k).1 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hsub : (Φ : β → Fin N → 𝕜) ⁻¹' {(e k).1} ⊆ {y : β | (s j).1 y ≠ 0} := by
      intro y hy
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
      have hyj : (s j).1 y = (e k).1 j := by simpa [Φ] using congrFun hy j
      rw [Set.mem_ofPred_eq, hyj]
      exact hj
    exact (measure_mono hsub).trans_lt (s j).2
  let P : PosFinMeasPartition ν :=
    { card := V.card
      sets := fun k ↦ Φ ⁻¹' {(e k).1}
      measurableSet' := fun k ↦ Φ.measurableSet_fiber (e k).1
      pairwiseDisjoint' := fun k₁ k₂ hne ↦ by
        dsimp only
        rw [Set.disjoint_left]
        intro y hy₁ hy₂
        apply hne
        apply e.injective
        apply Subtype.ext
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hy₁ hy₂
        exact hy₁.symm.trans hy₂
      measure_pos' := fun k ↦ (hv_mem k).2.2
      measure_lt_top' := hv_lt }
  refine ⟨P, fun j r _ ↦ ?_⟩
  let c : Fin P.card → 𝕜 := fun k ↦ (e k).1 j
  obtain ⟨hs_adapt, hadapt⟩ := avgProj_sum_piecewise P r c
  let s_adapt : SimpleFunc β 𝕜 := ∑ k : Fin P.card,
    SimpleFunc.piecewise (P.sets k) (P.measurableSet k)
      (SimpleFunc.const β (c k)) (SimpleFunc.const β 0)
  let Nnull : Finset (Fin N → 𝕜) := Φ.range.filter fun v ↦ v ≠ 0 ∧ ν (Φ ⁻¹' {v}) = 0
  have hnull : ν (⋃ v ∈ Nnull, (Φ : β → Fin N → 𝕜) ⁻¹' {v}) = 0 := by
    refine measure_biUnion_null_iff Nnull.countable_toSet |>.2 fun v hv ↦ ?_
    exact (Finset.mem_filter.1 hv).2.2
  have hae : ((s j).1 : β → 𝕜) =ᵐ[ν] (s_adapt : β → 𝕜) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hnull
    intro y hy
    change ¬ ((s j).1 y = s_adapt y) at hy
    by_cases hΦ0 : Φ y = 0
    · exfalso
      apply hy
      have hsj0 : (s j).1 y = 0 := by simpa [Φ] using congrFun hΦ0 j
      have hadapt0 : s_adapt y = 0 := by
        simp only [s_adapt, simpleFunc_sum_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : y ∉ P.sets k := by
          intro hyk
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hyk
          exact (hv_mem k).2.1 (hyk.symm.trans hΦ0)
        simp [SimpleFunc.piecewise_apply, hnot]
      rw [hsj0, hadapt0]
    · by_cases hpos : 0 < ν (Φ ⁻¹' {Φ y})
      · exfalso
        apply hy
        have hmemV : Φ y ∈ V := Finset.mem_filter.2 ⟨Φ.mem_range_self y, hΦ0, hpos⟩
        let k : Fin V.card := e.symm ⟨Φ y, hmemV⟩
        have hyk : y ∈ P.sets k := by
          change Φ y = (e k).1
          simp [k]
        simp only [s_adapt, simpleFunc_sum_apply]
        rw [Finset.sum_eq_single k]
        · simp only [SimpleFunc.piecewise_apply, hyk, ↓reduceIte, SimpleFunc.const_apply, c]
          have hek : (e k).1 = Φ y := by simp [k]
          rw [hek]
          simp [Φ, SimpleFunc.pi_apply]
        · intro i _ hik
          have hnot : y ∉ P.sets i :=
            fun hyi ↦ Set.disjoint_left.1 (P.pairwiseDisjoint hik.symm) hyk hyi
          simp [SimpleFunc.piecewise_apply, hnot]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      · have hzero : ν (Φ ⁻¹' {Φ y}) = 0 := le_antisymm (not_lt.1 hpos) bot_le
        refine Set.mem_iUnion.2 ⟨Φ y, Set.mem_iUnion.2 ⟨Finset.mem_filter.2
          ⟨Φ.mem_range_self y, hΦ0, hzero⟩, rfl⟩⟩
  have hLp_eq : finMeasSimpleFuncToLp β 𝕜 ν r (s j) =
      finMeasSimpleFuncToLp β 𝕜 ν r ⟨s_adapt, hs_adapt⟩ := by
    apply Lp.ext
    filter_upwards [coeFn_finMeasSimpleFuncToLp ν r (s j),
      coeFn_finMeasSimpleFuncToLp ν r ⟨s_adapt, hs_adapt⟩, hae] with y h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [hLp_eq]
  exact hadapt

/-- **Uniform finite-rank approximation of compact operators into $L^{q_1}$**: if $T_1 \colon
L^{p_1}(\mu; \mathbb{K}) \to L^{q_1}(\nu; \mathbb{K})$ is compact with $1 \le q_1 < \infty$,
then for every $\varepsilon > 0$ there is a positive finite-measure partition $\mathcal{P}$ such
that $\lVert (I - P_{\mathcal{P}}^{(q_1)}) \circ T_1 \rVert \le \varepsilon$. -/
theorem exists_posFinMeasPartition_opNorm_sub_comp_le {α β 𝕜 : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {p₁ q₁ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)] (hq₁ : q₁ ≠ ∞) (T₁ : Lp 𝕜 p₁ μ →L[𝕜] Lp 𝕜 q₁ ν)
    (hT₁ : IsCompactOperator T₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : PosFinMeasPartition ν,
      ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj P q₁).comp T₁‖ ≤ ε := by
  classical
  have htb : TotallyBounded (T₁ '' Metric.closedBall (0 : Lp 𝕜 p₁ μ) 1) :=
    hT₁.totallyBounded_image_closedBall 1
  obtain ⟨t, ht_fin, htcov⟩ := Metric.totallyBounded_iff.1 htb (ε / 4) (by positivity)
  let tFin : Finset (Lp 𝕜 q₁ ν) := ht_fin.toFinset
  have hcover : T₁ '' Metric.closedBall (0 : Lp 𝕜 p₁ μ) 1 ⊆
      ⋃ g ∈ tFin, Metric.ball g (ε / 4) := by
    intro y hy
    simpa [tFin, Set.mem_toFinset] using htcov hy
  have hdense := denseRange_finMeasSimpleFuncToLp (𝕜 := 𝕜) ν hq₁
  have happrox : ∀ g : tFin, ∃ s : finMeasSimpleFunc β 𝕜 ν,
      ‖g.1 - finMeasSimpleFuncToLp β 𝕜 ν q₁ s‖ < ε / 12 := by
    intro g
    obtain ⟨s, hs⟩ := Metric.denseRange_iff.1 hdense g.1 (ε / 12) (by positivity)
    exact ⟨s, by simpa [dist_eq_norm, norm_sub_rev] using hs⟩
  choose s_fin hs_dist using happrox
  let e : Fin tFin.card ≃ tFin := tFin.equivFin.symm
  obtain ⟨P, hP⟩ := exists_posFinMeasPartition_refinement (fun k : Fin tFin.card ↦ s_fin (e k))
  refine ⟨P, ContinuousLinearMap.opNorm_le_bound _ hε.le fun f ↦ ?_⟩
  by_cases hf0 : ‖f‖ = 0
  · have hf : f = 0 := norm_eq_zero.1 hf0
    simp [hf]
  · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let f₁ : Lp 𝕜 p₁ μ := (‖f‖⁻¹ : 𝕜) • f
    have hf₁_ball : f₁ ∈ Metric.closedBall (0 : Lp 𝕜 p₁ μ) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right, f₁, norm_smul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hfpos]
      rw [inv_mul_cancel₀ hfpos.ne']
    have hy_mem := hcover ⟨f₁, hf₁_ball, rfl⟩
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hy_mem
    obtain ⟨g, hg_mem, hdist⟩ := hy_mem
    let g_sub : tFin := ⟨g, hg_mem⟩
    let k : Fin tFin.card := e.symm g_sub
    have hek : e k = g_sub := by simp [k]
    have hfix : (ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁)
        (finMeasSimpleFuncToLp β 𝕜 ν q₁ (s_fin (e k))) = 0 := by
      rw [sub_apply, ContinuousLinearMap.id_apply, hP k q₁, sub_self]
    have hbound1 :
        ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁) (T₁ f₁)‖ < ε := by
      have hdecomp :
          (ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁) (T₁ f₁) =
            (ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁) (T₁ f₁ - g) +
              (ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁)
                (g - finMeasSimpleFuncToLp β 𝕜 ν q₁ (s_fin (e k))) := by
        rw [← map_add, sub_add_sub_cancel, map_sub, hfix, sub_zero]
      calc
        ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁) (T₁ f₁)‖
            ≤ ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁) (T₁ f₁ - g)‖ +
                ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁)
                  (g - finMeasSimpleFuncToLp β 𝕜 ν q₁ (s_fin (e k)))‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
        _ ≤ 2 * ‖T₁ f₁ - g‖ + 2 * ‖g - finMeasSimpleFuncToLp β 𝕜 ν q₁ (s_fin (e k))‖ := by
              gcongr
              · exact norm_id_sub_avgProj_apply_le P q₁ _
              · exact norm_id_sub_avgProj_apply_le P q₁ _
        _ < 2 * (ε / 4) + 2 * (ε / 12) := by
              have h1 : ‖T₁ f₁ - g‖ < ε / 4 := by simpa [dist_eq_norm] using hdist
              have h2 : ‖g - finMeasSimpleFuncToLp β 𝕜 ν q₁ (s_fin (e k))‖ < ε / 12 := by
                simpa [hek] using hs_dist g_sub
              linarith
        _ < ε := by linarith
    have hf_eq : f = (‖f‖ : 𝕜) • f₁ := by
      simp only [f₁, smul_smul]
      have hnz : (‖f‖ : 𝕜) ≠ 0 := by
        simpa [RCLike.ofReal_eq_zero] using hfpos.ne'
      rw [mul_inv_cancel₀ hnz, one_smul]
    calc
      ‖((ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁).comp T₁) f‖
          = ‖(‖f‖ : 𝕜) •
              (ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁) (T₁ f₁)‖ := by
            nth_rw 1 [hf_eq]
            rw [map_smul, ContinuousLinearMap.comp_apply]
      _ = ‖f‖ * ‖(ContinuousLinearMap.id 𝕜 (Lp 𝕜 q₁ ν) - avgProj (𝕜 := 𝕜) P q₁) (T₁ f₁)‖ := by
            rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hfpos]
      _ ≤ ‖f‖ * ε := by gcongr
      _ = ε * ‖f‖ := mul_comm _ _

end CommonRefinementAndApprox

end PaperLib.Interpolation
