/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.KolmogorovMaximal.ThreeSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Martingale.Convergence

/-!
# Lévy's Atom Criterion for Independent Random Series

This module establishes Paul Lévy's (1931) necessary and sufficient criterion for the sum of an
almost surely convergent series of mutually independent real-valued random variables to have at
least one atom (point mass of positive probability), together with convolution-continuity and
symmetric-difference corollaries and explicit atomic and atomless witnesses.

## Main declarations

* `ProbabilityTheory.exists_measure_limUnder_sum_pos_iff`: Lévy's atom criterion characterizing
  when an almost surely convergent series $\sum_{j=0}^{\infty} S_j$ of mutually independent
  measurable real random variables has an atom.
* `ProbabilityTheory.measure_add_limUnder_sum_eq_zero_of_not_exists_atom`: adding an independent
  measurable random variable $Z$ to an atomless independent random series produces an atomless sum.
* `ProbabilityTheory.not_exists_atom_of_symmetric_sub`: a convergent series of independent
  symmetrized differences $X_j - X'_j$ has no atom whenever $\sum_j \mu(X_j \neq X'_j) = \infty$
  or some term satisfies $\mu(X_j \neq X'_j) = 1$.
* `ProbabilityTheory.exists_measure_limUnder_sum_pos_geometric_dirac`: concrete atomic witness via
  a deterministic geometric series on a probability space.
* `ProbabilityTheory.not_exists_measure_limUnder_sum_pos_harmonic_rademacher`: concrete
  atomless witness via the harmonic Rademacher series on $(\mathbb{R}^{\mathbb{N}},
  \rho^{\otimes\mathbb{N}})$.

## References

* P. Lévy, *Sur les séries dont les termes sont des variables éventuelles indépendantes*,
  Studia Mathematica 3 (1931), 119–155.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

section AtomCriterion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma measurable_limUnder_sum_range {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) :
    Measurable (fun ω ↦ limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, S j ω)) := by
  have hpart : ∀ n, StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range n, S j ω) := fun n ↦
    (Finset.measurable_sum _ fun j _ ↦ hS j).stronglyMeasurable
  exact (StronglyMeasurable.limUnder hpart).measurable

private lemma measurable_limUnder_sum_Ico {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (n : ℕ) :
    Measurable (fun ω ↦ limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω)) := by
  have hpart : ∀ N, StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.Ico n N, S j ω) := fun N ↦
    (Finset.measurable_sum _ fun j _ ↦ hS j).stronglyMeasurable
  exact (StronglyMeasurable.limUnder hpart).measurable

private lemma ae_tail_eq_sub {μ : Measure Ω} {S : ℕ → Ω → ℝ}
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, S j ω) atTop (𝓝 L))
    (n : ℕ) :
    ∀ᵐ ω ∂μ,
      limUnder atTop (fun N ↦ ∑ j ∈ Finset.range N, S j ω) =
        (∑ j ∈ Finset.range n, S j ω) +
          limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω) := by
  filter_upwards [hconv] with ω ⟨L, hL⟩
  have h_eq : ∀ᶠ N in atTop,
      ∑ j ∈ Finset.Ico n N, S j ω =
        (∑ j ∈ Finset.range N, S j ω) - ∑ j ∈ Finset.range n, S j ω := by
    filter_upwards [Filter.eventually_ge_atTop n] with N hN
    rw [eq_sub_iff_add_eq', Finset.sum_range_add_sum_Ico _ hN]
  have htail : Tendsto (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω) atTop
      (𝓝 (L - ∑ j ∈ Finset.range n, S j ω)) :=
    (hL.sub tendsto_const_nhds).congr' (h_eq.mono fun _ h ↦ h.symm)
  rw [hL.limUnder_eq, htail.limUnder_eq, add_sub_cancel]

private lemma ae_tail_step {μ : Measure Ω} {S : ℕ → Ω → ℝ}
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, S j ω) atTop (𝓝 L))
    (n : ℕ) :
    ∀ᵐ ω ∂μ,
      limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω) =
        S n ω + limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico (n + 1) N, S j ω) := by
  filter_upwards [ae_tail_eq_sub hconv n, ae_tail_eq_sub hconv (n + 1)] with ω h1 h2
  rw [Finset.sum_range_succ] at h2
  linarith

private lemma indep_comap_lt_comap_ge {μ : Measure Ω} {S : ℕ → Ω → ℝ}
    (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ) (n : ℕ) :
    Indep (⨆ i ∈ {i : ℕ | i < n}, MeasurableSpace.comap (S i) inferInstance)
      (⨆ i ∈ {i : ℕ | n ≤ i}, MeasurableSpace.comap (S i) inferInstance) μ := by
  refine indep_iSup_of_disjoint (fun i ↦ (hS i).comap_le) hind ?_
  rw [Set.disjoint_left]
  intro i hi1 hi2
  exact Nat.not_le_of_gt hi1 hi2

private lemma measurable_sum_of_measurable (m : MeasurableSpace Ω) {S : ℕ → Ω → ℝ}
    (s : Finset ℕ) (hS : ∀ j ∈ s, Measurable[m] (S j)) :
    @Measurable Ω ℝ m Real.measurableSpace (fun ω ↦ ∑ j ∈ s, S j ω) := by
  let _ : MeasurableSpace Ω := m
  exact Finset.measurable_sum s hS

private lemma measurable_limUnder_of_measurable (m : MeasurableSpace Ω) {f : ℕ → Ω → ℝ}
    (hf : ∀ N, @Measurable Ω ℝ m Real.measurableSpace (f N)) :
    @Measurable Ω ℝ m Real.measurableSpace (fun ω ↦ limUnder atTop (fun N ↦ f N ω)) := by
  let _ : MeasurableSpace Ω := m
  exact (StronglyMeasurable.limUnder fun N ↦ (hf N).stronglyMeasurable).measurable

private lemma measurable_tail_comap_ge {S : ℕ → Ω → ℝ} (n : ℕ) :
    @Measurable Ω ℝ (⨆ i ∈ {i : ℕ | n ≤ i}, MeasurableSpace.comap (S i) inferInstance)
      Real.measurableSpace (fun ω ↦ limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω)) := by
  let mT : MeasurableSpace Ω :=
    ⨆ i ∈ {i : ℕ | n ≤ i}, MeasurableSpace.comap (S i) inferInstance
  have hSj : ∀ j, n ≤ j → @Measurable Ω ℝ mT Real.measurableSpace (S j) := fun j hj ↦
    (comap_measurable (S j)).mono (le_iSup₂_of_le j hj le_rfl) le_rfl
  exact measurable_limUnder_of_measurable mT fun N ↦
    measurable_sum_of_measurable mT (Finset.Ico n N) fun j hj ↦ hSj j (Finset.mem_Ico.mp hj).1

private lemma measurable_partial_comap_lt {S : ℕ → Ω → ℝ} (n : ℕ) :
    @Measurable Ω ℝ (⨆ i ∈ {i : ℕ | i < n}, MeasurableSpace.comap (S i) inferInstance)
      Real.measurableSpace (fun ω ↦ ∑ j ∈ Finset.range n, S j ω) := by
  let mP : MeasurableSpace Ω :=
    ⨆ i ∈ {i : ℕ | i < n}, MeasurableSpace.comap (S i) inferInstance
  have hSj : ∀ j, j < n → @Measurable Ω ℝ mP Real.measurableSpace (S j) := fun j hj ↦
    (comap_measurable (S j)).mono (le_iSup₂_of_le j hj le_rfl) le_rfl
  exact measurable_sum_of_measurable mP (Finset.range n) fun j hj ↦
    hSj j (Finset.mem_range.mp hj)

private lemma measurable_limUnder_comap_all {S : ℕ → Ω → ℝ} :
    @Measurable Ω ℝ
      (⨆ n : ℕ, ⨆ i ∈ {i : ℕ | i < n}, MeasurableSpace.comap (S i) inferInstance)
      Real.measurableSpace
      (fun ω ↦ limUnder atTop (fun N ↦ ∑ j ∈ Finset.range N, S j ω)) := by
  let mAll : MeasurableSpace Ω :=
    ⨆ n : ℕ, ⨆ i ∈ {i : ℕ | i < n}, MeasurableSpace.comap (S i) inferInstance
  have hSj : ∀ j, @Measurable Ω ℝ mAll Real.measurableSpace (S j) := fun j ↦
    (comap_measurable (S j)).mono
      (le_iSup_of_le (j + 1) (le_iSup₂_of_le j (Nat.lt_succ_self j) le_rfl)) le_rfl
  exact measurable_limUnder_of_measurable mAll fun N ↦
    measurable_sum_of_measurable mAll (Finset.range N) fun j _ ↦ hSj j

private lemma measure_add_eq_lintegral {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y μ) (x : ℝ) :
    μ {ω | X ω + Y ω = x} = ∫⁻ z, μ {ω | Y ω = x - z} ∂(μ.map X) := by
  have hdiag : MeasurableSet ({p : ℝ × ℝ | p.1 + p.2 = x}) :=
    (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = x} = {ω | X ω + Y ω = x} := rfl
  rw [← hpre, ← Measure.map_apply (hX.prodMk hY) hdiag,
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    Measure.prod_apply hdiag]
  refine lintegral_congr fun z ↦ ?_
  have hs : Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = x} = {x - z} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [hs, Measure.map_apply hY (measurableSet_singleton _)]
  rfl

omit mΩ in
private lemma measure_inter_add_eq_lintegral {m₁ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm₁ : m₁ ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[m₁] A)
    {X Y : Ω → ℝ} (hXm₁ : Measurable[m₁] X) (hY : Measurable Y)
    (hind : Indep m₁ (MeasurableSpace.comap Y inferInstance) μ) (x : ℝ) :
    μ (A ∩ {ω | X ω + Y ω = x}) =
      ∫⁻ ω in A, μ {ω' | Y ω' = x - X ω} ∂μ := by
  let f : Ω → ℝ × ℝ := fun ω ↦ (A.indicator (fun _ ↦ (1 : ℝ)) ω, X ω)
  have hfm₁ : @Measurable Ω (ℝ × ℝ) m₁ inferInstance f := by
    let _ : MeasurableSpace Ω := m₁
    exact (measurable_const.indicator hA).prodMk hXm₁
  have hf : Measurable f := hfm₁.mono hm₁ le_rfl
  have hfY : IndepFun f Y μ :=
    indep_of_indep_of_le_left hind hfm₁.comap_le
  let E : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 = 1 ∧ q.1.2 + q.2 = x}
  have hE : MeasurableSet E :=
    (isClosed_eq (continuous_fst.comp continuous_fst) continuous_const).measurableSet.inter
      (isClosed_eq ((continuous_snd.comp continuous_fst).add continuous_snd)
        continuous_const).measurableSet
  have hpre : (fun ω ↦ (f ω, Y ω)) ⁻¹' E = A ∩ {ω | X ω + Y ω = x} := by
    ext ω
    simp only [mem_preimage, E, mem_ofPred_eq, mem_inter_iff, f]
    by_cases hω : ω ∈ A <;> simp [hω]
  have hmap_apply : μ ((fun ω ↦ (f ω, Y ω)) ⁻¹' E) = (μ.map (fun ω ↦ (f ω, Y ω))) E :=
    (Measure.map_apply (hf.prodMk hY) hE).symm
  rw [← hpre, hmap_apply,
    hfY.map_prod_eq_prod_map_map hf.aemeasurable hY.aemeasurable,
    Measure.prod_apply hE]
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦ (μ.map Y) (Prod.mk p ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  rw [lintegral_map hmeas_g hf, ← lintegral_indicator (hm₁ _ hA)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω]
    have hs : Prod.mk (f ω) ⁻¹' E = {x - X ω} := by
      ext y
      simp only [mem_preimage, E, mem_ofPred_eq, mem_singleton_iff, f, Set.indicator_of_mem hω,
        true_and]
      constructor <;> intro h <;> linarith
    rw [hs, Measure.map_apply hY (measurableSet_singleton _)]
    rfl
  · simp only [Set.indicator_of_notMem hω]
    have hs : Prod.mk (f ω) ⁻¹' E = ∅ := by
      ext y
      simp only [mem_preimage, E, mem_ofPred_eq, mem_empty_iff_false, f,
        Set.indicator_of_notMem hω, zero_ne_one, false_and]
    rw [hs, measure_empty]

omit mΩ in
private lemma condExp_indicator_le_iSup_tail {m₁ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm₁ : m₁ ≤ mΩ)
    {X Y : Ω → ℝ} (hXm₁ : Measurable[m₁] X) (hY : Measurable Y)
    (hind : Indep m₁ (MeasurableSpace.comap Y inferInstance) μ) (x : ℝ) :
    μ[{ω | X ω + Y ω = x}.indicator (fun _ ↦ (1 : ℝ)) | m₁] ≤ᵐ[μ]
      fun _ ↦ ⨆ y : ℝ, μ.real {ω' | Y ω' = y} := by
  let q : ℝ := ⨆ y : ℝ, μ.real {ω' | Y ω' = y}
  have hbdd : BddAbove (range fun y : ℝ ↦ μ.real {ω' | Y ω' = y}) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact measureReal_le_one⟩
  have hX_meas : Measurable X := hXm₁.mono hm₁ le_rfl
  have hS_meas : MeasurableSet {ω | X ω + Y ω = x} :=
    (isClosed_eq continuous_id continuous_const).measurableSet.preimage (hX_meas.add hY)
  have hg_int : Integrable ({ω | X ω + Y ω = x}.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have h_le_trim :
      μ[{ω | X ω + Y ω = x}.indicator (fun _ ↦ (1 : ℝ)) | m₁] ≤ᵐ[μ.trim hm₁] fun _ ↦ q := by
    have h1 : Integrable (μ[{ω | X ω + Y ω = x}.indicator (fun _ ↦ (1 : ℝ)) | m₁])
        (μ.trim hm₁) :=
      integrable_condExp.trim hm₁ stronglyMeasurable_condExp
    have h2 : Integrable (fun _ : Ω ↦ q) (μ.trim hm₁) :=
      (integrable_const q).trim hm₁ stronglyMeasurable_const
    refine ae_le_of_forall_setIntegral_le h1 h2 fun A hA _ ↦ ?_
    have htrim1 : ∫ ω in A, μ[{ω | X ω + Y ω = x}.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω
        ∂(μ.trim hm₁) =
        ∫ ω in A, μ[{ω | X ω + Y ω = x}.indicator (fun _ ↦ (1 : ℝ)) | m₁] ω ∂μ :=
      (setIntegral_trim hm₁ stronglyMeasurable_condExp hA).symm
    have htrim2 : ∫ ω in A, q ∂(μ.trim hm₁) = ∫ ω in A, q ∂μ :=
      (setIntegral_trim hm₁ stronglyMeasurable_const hA).symm
    have hce := setIntegral_condExp hm₁ hg_int hA
    rw [htrim1, htrim2, hce]
    have hLHS : ∫ ω in A, {ω | X ω + Y ω = x}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
        μ.real (A ∩ {ω | X ω + Y ω = x}) := by
      rw [setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hRHS : ∫ _ in A, q ∂μ = q * μ.real A := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hLHS, hRHS]
    have hmeas_eq := measure_inter_add_eq_lintegral hm₁ hA hXm₁ hY hind x
    have hle_enn : μ (A ∩ {ω | X ω + Y ω = x}) ≤ ENNReal.ofReal q * μ A := by
      rw [hmeas_eq]
      calc
        ∫⁻ ω in A, μ {ω' | Y ω' = x - X ω} ∂μ
            ≤ ∫⁻ _ in A, ENNReal.ofReal q ∂μ := by
              refine setLIntegral_mono' (hm₁ _ hA) fun ω _ ↦ ?_
              have hq : μ.real {ω' | Y ω' = x - X ω} ≤ q := le_ciSup hbdd (x - X ω)
              rw [← ofReal_measureReal (measure_ne_top μ _)]
              exact ENNReal.ofReal_le_ofReal hq
        _ = ENNReal.ofReal q * μ A := by
              rw [setLIntegral_const]
    have hq_nonneg : 0 ≤ q := le_trans measureReal_nonneg (le_ciSup hbdd 0)
    have h_toReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)) hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq_nonneg] at h_toReal
    exact h_toReal
  exact ae_le_of_ae_le_trim h_le_trim

private lemma tendsto_iSup_tail_atom_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, S j ω) atTop (𝓝 L))
    {x : ℝ} (hx : 0 < μ {ω | limUnder atTop (fun N ↦ ∑ j ∈ Finset.range N, S j ω) = x}) :
    Tendsto (fun n ↦ ⨆ y : ℝ, μ.real {ω | limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω) = y})
      atTop (𝓝 1) := by
  let S_inf : Ω → ℝ := fun ω ↦ limUnder atTop (fun N ↦ ∑ j ∈ Finset.range N, S j ω)
  let T : ℕ → Ω → ℝ := fun n ω ↦ limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω)
  let P : ℕ → Ω → ℝ := fun n ω ↦ ∑ j ∈ Finset.range n, S j ω
  let q : ℕ → ℝ := fun n ↦ ⨆ y : ℝ, μ.real {ω | T n ω = y}
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun n ↦ ⨆ i ∈ {i : ℕ | i < n}, MeasurableSpace.comap (S i) inferInstance
      mono' := fun n m hnm ↦ iSup_le fun i ↦ iSup_le fun hi ↦
        le_iSup₂_of_le i (lt_of_lt_of_le hi hnm) le_rfl
      le' := fun n ↦ iSup_le fun i ↦ iSup_le fun _ ↦ (hS i).comap_le }
  let g : Ω → ℝ := {ω | S_inf ω = x}.indicator (fun _ ↦ (1 : ℝ))
  have hS_inf_mAll : Measurable[⨆ n, ℱ n] S_inf := measurable_limUnder_comap_all
  have hg_mAll : StronglyMeasurable[⨆ n, ℱ n] g := by
    have hset : MeasurableSet[⨆ n, ℱ n] {ω | S_inf ω = x} :=
      hS_inf_mAll (measurableSet_singleton x)
    let _ : MeasurableSpace Ω := ⨆ n, ℱ n
    exact (measurable_const.indicator hset).stronglyMeasurable
  have hg_int : Integrable g μ :=
    (integrable_const (1 : ℝ)).indicator
      ((measurable_limUnder_sum_range hS) (measurableSet_singleton x))
  have hlevy : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (μ[g | ℱ n]) ω) atTop (𝓝 (g ω)) :=
    hg_int.tendsto_ae_condExp hg_mAll
  have hcond_le : ∀ n, ∀ᵐ ω ∂μ, (μ[g | ℱ n]) ω ≤ q n := fun n ↦ by
    have h_ae_eq : g =ᵐ[μ] {ω | P n ω + T n ω = x}.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_tail_eq_sub hconv n] with ω hω
      change {ω | S_inf ω = x}.indicator (fun _ ↦ (1 : ℝ)) ω =
        {ω | P n ω + T n ω = x}.indicator (fun _ ↦ (1 : ℝ)) ω
      have hiff : S_inf ω = x ↔ P n ω + T n ω = x := by rw [show S_inf ω = P n ω + T n ω from hω]
      simp only [Set.indicator_apply, mem_ofPred_eq, hiff]
    have hce_eq : μ[g | ℱ n] =ᵐ[μ]
        μ[{ω | P n ω + T n ω = x}.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] :=
      condExp_congr_ae h_ae_eq
    have hind_n : Indep (ℱ n) (MeasurableSpace.comap (T n) inferInstance) μ :=
      indep_of_indep_of_le_right (indep_comap_lt_comap_ge hS hind n)
        (measurable_tail_comap_ge n).comap_le
    have hT_meas : Measurable[mΩ] (T n) := measurable_limUnder_sum_Ico hS n
    have hle := condExp_indicator_le_iSup_tail (ℱ.le n) (measurable_partial_comap_lt n)
      hT_meas hind_n x
    exact hce_eq.trans_le hle
  have hall : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (μ[g | ℱ n]) ω) atTop (𝓝 (g ω)) ∧
      ∀ n, (μ[g | ℱ n]) ω ≤ q n :=
    hlevy.and (ae_all_iff.mpr hcond_le)
  have hex : ∃ ω ∈ {ω | S_inf ω = x},
      Tendsto (fun n ↦ (μ[g | ℱ n]) ω) atTop (𝓝 (g ω)) ∧ ∀ n, (μ[g | ℱ n]) ω ≤ q n := by
    by_contra hnot
    push Not at hnot
    have hsub : {ω | S_inf ω = x} ⊆ {ω | ¬ (Tendsto (fun n ↦ (μ[g | ℱ n]) ω) atTop (𝓝 (g ω)) ∧
        ∀ n, (μ[g | ℱ n]) ω ≤ q n)} := fun ω hω ↦ by
      intro ⟨h1, h2⟩
      obtain ⟨n, hn⟩ := hnot ω hω h1
      exact not_le_of_gt hn (h2 n)
    have hzero : μ {ω | S_inf ω = x} = 0 :=
      measure_mono_null hsub (ae_iff.mp hall)
    exact (ne_of_gt hx) hzero
  obtain ⟨ω₀, hω₀_mem, hω₀_tend, hω₀_le⟩ := hex
  have hgω₀ : g ω₀ = 1 := Set.indicator_of_mem hω₀_mem _
  rw [hgω₀] at hω₀_tend
  have hq_le_one : ∀ n, q n ≤ 1 := fun n ↦
    ciSup_le fun y ↦ measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hω₀_tend tendsto_const_nhds hω₀_le hq_le_one

private lemma summable_ne_of_tail_atoms {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, S j ω) atTop (𝓝 L))
    (hq : Tendsto (fun n ↦ ⨆ y : ℝ,
      μ.real {ω | limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω) = y}) atTop (𝓝 1)) :
    ∃ c : ℕ → ℝ, Summable (fun j ↦ μ.real {ω | S j ω ≠ c j}) := by
  classical
  let T : ℕ → Ω → ℝ := fun n ω ↦ limUnder atTop (fun N ↦ ∑ j ∈ Finset.Ico n N, S j ω)
  let q : ℕ → ℝ := fun n ↦ ⨆ y : ℝ, μ.real {ω | T n ω = y}
  have h_choose : ∀ n : ℕ, ∃ y : ℝ, q n - 1 / ((n : ℝ) + 2) < μ.real {ω | T n ω = y} := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt : q n - 1 / ((n : ℝ) + 2) < q n := sub_lt_self _ hpos
    obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup hlt
    exact ⟨y, hy⟩
  choose y hy_gt using h_choose
  have hy_tend : Tendsto (fun n ↦ μ.real {ω | T n ω = y n}) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      refine h2.congr fun n ↦ ?_
      simp [Function.comp_apply]
      ring
    have h_low : Tendsto (fun n ↦ q n - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using hq.sub h_inv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_low tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ measureReal_le_one)
    have hlt := hy_gt n
    rw [one_div] at hlt
    exact le_of_lt hlt
  have hev : ∀ᶠ n in atTop, (3 / 4 : ℝ) ≤ μ.real {ω | T n ω = y n} :=
    hy_tend.eventually (Ici_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let c : ℕ → ℝ := fun j ↦ y j - y (j + 1)
  refine ⟨c, ?_⟩
  have hbound : ∀ N ≥ N₀,
      (3 / 4 : ℝ) * μ.real (⋃ k : ℕ, {ω | S (N + k) ω ≠ c (N + k)}) ≤
        1 - μ.real {ω | T N ω = y N} := by
    intro N hN
    let F : ℕ → Set Ω := fun k ↦
      {ω | (∀ j < k, S (N + j) ω = c (N + j)) ∧ S (N + k) ω ≠ c (N + k)}
    let G : ℕ → Set Ω := fun k ↦ {ω | T (N + k + 1) ω = y (N + k + 1)}
    have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦ by
      have h1 : MeasurableSet {ω | ∀ j < k, S (N + j) ω = c (N + j)} := by
        rw [show {ω | ∀ j < k, S (N + j) ω = c (N + j)} =
            ⋂ j ∈ Finset.range k, {ω | S (N + j) ω = c (N + j)} by
          ext ω; simp [Finset.mem_range]]
        exact Finset.measurableSet_biInter _ fun j _ ↦ (hS (N + j)) (measurableSet_singleton _)
      have h2 : MeasurableSet {ω | S (N + k) ω ≠ c (N + k)} :=
        ((hS (N + k)) (measurableSet_singleton _)).compl
      exact h1.inter h2
    have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦
      (measurable_limUnder_sum_Ico hS (N + k + 1)) (measurableSet_singleton _)
    have hF_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (F k₁) (F k₂)) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1.2 (h2.1 k₁ hlt)
      · exact h2.2 (h1.1 k₂ hgt)
    have hFG_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (F k₁ ∩ G k₁) (F k₂ ∩ G k₂)) :=
      fun _ _ hne ↦ (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hF_union : (⋃ k : ℕ, F k) = ⋃ k : ℕ, {ω | S (N + k) ω ≠ c (N + k)} := by
      ext ω
      simp only [mem_iUnion, F, mem_ofPred_eq]
      constructor
      · rintro ⟨k, _, hk⟩
        exact ⟨k, hk⟩
      · rintro ⟨k, hk⟩
        let k₀ := Nat.find (⟨k, hk⟩ : ∃ m, S (N + m) ω ≠ c (N + m))
        refine ⟨k₀, fun j hj ↦ ?_, Nat.find_spec (⟨k, hk⟩ : ∃ m, S (N + m) ω ≠ c (N + m))⟩
        by_contra hne
        exact Nat.find_min (⟨k, hk⟩ : ∃ m, S (N + m) ω ≠ c (N + m)) hj hne
    have hFG_indep : ∀ k, μ (F k ∩ G k) = μ (F k) * μ (G k) := fun k ↦ by
      have hind_k := indep_comap_lt_comap_ge hS hind (N + k + 1)
      let m1 : MeasurableSpace Ω :=
        ⨆ i ∈ {i : ℕ | i < N + k + 1}, MeasurableSpace.comap (S i) inferInstance
      let m2 : MeasurableSpace Ω :=
        ⨆ i ∈ {i : ℕ | N + k + 1 ≤ i}, MeasurableSpace.comap (S i) inferInstance
      have hF_m : MeasurableSet[m1] (F k) := by
        have hSj : ∀ i, i < N + k + 1 → Measurable[m1] (S i) := fun i hi ↦
          (comap_measurable (S i)).mono (le_iSup₂_of_le i hi le_rfl) le_rfl
        have h1 : MeasurableSet[m1] {ω | ∀ j < k, S (N + j) ω = c (N + j)} := by
          rw [show {ω | ∀ j < k, S (N + j) ω = c (N + j)} =
              ⋂ j ∈ Finset.range k, {ω | S (N + j) ω = c (N + j)} by
            ext ω; simp [Finset.mem_range]]
          exact @Finset.measurableSet_biInter _ _ m1 _ _ fun j hj ↦
            hSj (N + j) (by have := Finset.mem_range.mp hj; omega) (measurableSet_singleton _)
        have h2 : MeasurableSet[m1] {ω | S (N + k) ω ≠ c (N + k)} :=
          let _ : MeasurableSpace Ω := m1
          (hSj (N + k) (by omega) (measurableSet_singleton _)).compl
        let _ : MeasurableSpace Ω := m1
        exact h1.inter h2
      have hG_m : MeasurableSet[m2] (G k) :=
        (measurable_tail_comap_ge (N + k + 1)) (measurableSet_singleton _)
      exact (hind_k.indepSet_of_measurableSet hF_m hG_m).measure_inter_eq_mul
    have hstep_all : ∀ᵐ ω ∂μ, ∀ m : ℕ, T m ω = S m ω + T (m + 1) ω :=
      ae_all_iff.mpr fun m ↦ ae_tail_step hconv m
    have hsub_ae : (⋃ k : ℕ, F k ∩ G k) ≤ᵐ[μ] {ω | T N ω ≠ y N} := by
      filter_upwards [hstep_all] with ω hstep
      intro hmem
      simp only [mem_iUnion, mem_inter_iff, F, G, mem_ofPred_eq] at hmem
      obtain ⟨k, ⟨hprev, hne⟩, hGk⟩ := hmem
      have htelescope : ∀ m : ℕ, T N ω - y N =
          (∑ j ∈ Finset.range m, (S (N + j) ω - c (N + j))) + (T (N + m) ω - y (N + m)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hs := hstep (N + m)
          have hc : c (N + m) = y (N + m) - y (N + m + 1) := rfl
          have hidx : N + (m + 1) = N + m + 1 := by omega
          rw [hidx]
          linarith
      have hsum0 : ∑ j ∈ Finset.range k, (S (N + j) ω - c (N + j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ sub_eq_zero.mpr (hprev j (Finset.mem_range.mp hj))
      have htel := htelescope (k + 1)
      rw [Finset.sum_range_succ, hsum0, zero_add] at htel
      have hidx : N + (k + 1) = N + k + 1 := by omega
      rw [hidx, hGk, sub_self, add_zero] at htel
      intro hTN
      rw [hTN, sub_self] at htel
      exact hne (sub_eq_zero.mp htel.symm)
    have hmeas_ne : μ (⋃ k : ℕ, F k ∩ G k) ≤ μ {ω | T N ω ≠ y N} :=
      measure_mono_ae hsub_ae
    have htsum_le : ∑' k : ℕ, μ (F k ∩ G k) ≤ μ {ω | T N ω ≠ y N} := by
      rwa [← measure_iUnion hFG_disj (fun k ↦ (hF_meas k).inter (hG_meas k))]
    have htsum_real : ∑' k : ℕ, μ.real (F k) * μ.real (G k) ≤ μ.real {ω | T N ω ≠ y N} := by
      have h1 : (∑' k : ℕ, μ (F k ∩ G k)).toReal ≤ μ.real {ω | T N ω ≠ y N} :=
        ENNReal.toReal_mono (measure_ne_top μ _) htsum_le
      have hfin : ∑' k : ℕ, μ (F k ∩ G k) ≠ ∞ :=
        ne_top_of_le_ne_top (measure_ne_top μ _) htsum_le
      have htsum_eq : (∑' k : ℕ, μ (F k ∩ G k)).toReal =
          ∑' k : ℕ, (μ (F k ∩ G k)).toReal :=
        ENNReal.tsum_toReal_eq fun k ↦
          ne_top_of_le_ne_top hfin (le_tsum (fun m ↦ μ (F m ∩ G m)) k)
      rw [htsum_eq] at h1
      refine le_trans (le_of_eq ?_) h1
      refine tsum_congr fun k ↦ ?_
      rw [measureReal_def, hFG_indep k, ENNReal.toReal_mul]
      rfl
    have hF_summable : Summable (fun k : ℕ ↦ μ.real (F k)) := by
      have hle : ∑' k, μ (F k) ≤ μ univ := by
        rw [← measure_iUnion hF_disj hF_meas]
        exact measure_mono (Set.subset_univ _)
      have hne : ∑' k, μ (F k) ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ _) hle
      exact (tsum_measure_ne_top_iff_summable_measureReal F).mp hne
    have hFG_summable : Summable (fun k : ℕ ↦ μ.real (F k) * μ.real (G k)) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
        (fun k ↦ mul_le_of_le_one_right measureReal_nonneg measureReal_le_one) hF_summable
    have h34_le : (3 / 4 : ℝ) * ∑' k : ℕ, μ.real (F k) ≤
        ∑' k : ℕ, μ.real (F k) * μ.real (G k) := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hF_summable.mul_left _) hFG_summable
      rw [mul_comm (3 / 4 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hN₀ (N + k + 1) (by omega)) measureReal_nonneg
    have hF_union_real : ∑' k : ℕ, μ.real (F k) =
        μ.real (⋃ k : ℕ, {ω | S (N + k) ω ≠ c (N + k)}) := by
      rw [← hF_union, measureReal_def, measure_iUnion hF_disj hF_meas]
      have hne : ∑' k, μ (F k) ≠ ∞ :=
        (tsum_measure_ne_top_iff_summable_measureReal F).mpr hF_summable
      rw [ENNReal.tsum_toReal_eq (fun k ↦ ne_top_of_le_ne_top hne (le_tsum (fun m ↦ μ (F m)) k))]
      rfl
    have hcompl : μ.real {ω | T N ω ≠ y N} = 1 - μ.real {ω | T N ω = y N} := by
      have hm : MeasurableSet {ω | T N ω = y N} :=
        (measurable_limUnder_sum_Ico hS N) (measurableSet_singleton _)
      rw [show {ω | T N ω ≠ y N} = {ω | T N ω = y N}ᶜ from rfl,
        probReal_compl_eq_one_sub hm]
    rw [← hF_union_real, ← hcompl]
    exact le_trans h34_le htsum_real
  have hev_half : ∀ᶠ N in atTop, (7 / 8 : ℝ) < μ.real {ω | T N ω = y N} :=
    hy_tend.eventually (Ioi_mem_nhds (by norm_num : (7 / 8 : ℝ) < 1))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev_half
  let N := max N₀ N₁
  have hN_ge0 : N₀ ≤ N := le_max_left _ _
  have hN_ge1 : N₁ ≤ N := le_max_right _ _
  have hunion_lt : μ.real (⋃ k : ℕ, {ω | S (N + k) ω ≠ c (N + k)}) < 1 := by
    have hb := hbound N hN_ge0
    have hyN := hN₁ N hN_ge1
    linarith
  have hsum_shift : Summable (fun k : ℕ ↦ μ.real {ω | S (N + k) ω ≠ c (N + k)}) := by
    by_contra hnot
    let E : ℕ → Set Ω := fun k ↦ {ω | S (N + k) ω ≠ c (N + k)}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      ((hS (N + k)) (measurableSet_singleton _)).compl
    have hE_indep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ) := fun i j hij ↦ by
      have hne : N + i ≠ N + j := fun h ↦ hij (Nat.add_left_cancel h)
      have hind_ij := hind.indepFun hne
      have hms : ∀ k, MeasurableSet ({c (N + k)}ᶜ : Set ℝ) := fun _ ↦
        (measurableSet_singleton _).compl
      exact (indepSet_iff_measure_inter_eq_mul (hE_meas i) (hE_meas j) μ).mpr
        (hind_ij.measure_inter_preimage_eq_mul _ _ (hms i) (hms j))
    have hlimsup_one : μ.real (limsup E atTop) = 1 :=
      measureReal_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep hnot
    have hsub : limsup E atTop ⊆ ⋃ k : ℕ, E k := by
      intro ω hω
      rw [mem_limsup_iff_frequently_mem] at hω
      obtain ⟨k, hk⟩ := hω.exists
      exact mem_iUnion.mpr ⟨k, hk⟩
    have hle : μ.real (limsup E atTop) ≤ μ.real (⋃ k : ℕ, E k) :=
      measureReal_mono hsub
    linarith
  exact (summable_nat_add_iff N).mp (by simpa [Nat.add_comm] using hsum_shift)

private lemma exists_atom_each_term {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, S j ω) atTop (𝓝 L))
    {x : ℝ} (hx : 0 < μ {ω | limUnder atTop (fun N ↦ ∑ j ∈ Finset.range N, S j ω) = x})
    (j : ℕ) :
    ∃ a : ℝ, 0 < μ {ω | S j ω = a} := by
  let S_inf : Ω → ℝ := fun ω ↦ limUnder atTop (fun N ↦ ∑ i ∈ Finset.range N, S i ω)
  let R : Ω → ℝ := fun ω ↦
    (∑ i ∈ Finset.range j, S i ω) + limUnder atTop (fun N ↦ ∑ i ∈ Finset.Ico (j + 1) N, S i ω)
  have h_ae : S_inf =ᵐ[μ] fun ω ↦ R ω + S j ω := by
    filter_upwards [ae_tail_eq_sub hconv j, ae_tail_step hconv j] with ω h1 h2
    simp only [S_inf, R]
    linarith
  have hR_meas : Measurable R :=
    (Finset.measurable_sum _ fun i _ ↦ hS i).add (measurable_limUnder_sum_Ico hS (j + 1))
  have hR_indep : IndepFun R (S j) μ := by
    have hind_compl : Indep (⨆ i ∈ ({j}ᶜ : Set ℕ), MeasurableSpace.comap (S i) inferInstance)
        (⨆ i ∈ ({j} : Set ℕ), MeasurableSpace.comap (S i) inferInstance) μ :=
      indep_iSup_of_disjoint (fun i ↦ (hS i).comap_le) hind disjoint_compl_left
    rw [iSup_singleton] at hind_compl
    let mC : MeasurableSpace Ω :=
      ⨆ i ∈ ({j}ᶜ : Set ℕ), MeasurableSpace.comap (S i) inferInstance
    have hSi : ∀ i, i ≠ j → Measurable[mC] (S i) := fun i hi ↦
      (comap_measurable (S i)).mono (le_iSup₂_of_le i hi le_rfl) le_rfl
    have hR_mC : Measurable[mC] R := by
      let _ : MeasurableSpace Ω := mC
      have h1 : Measurable (fun ω ↦ ∑ i ∈ Finset.range j, S i ω) :=
        Finset.measurable_sum (Finset.range j) fun i hi ↦
          hSi i (ne_of_lt (Finset.mem_range.mp hi))
      have h2 : Measurable
          (fun ω ↦ limUnder atTop (fun N ↦ ∑ i ∈ Finset.Ico (j + 1) N, S i ω)) :=
        measurable_limUnder_of_measurable mC fun N ↦
          Finset.measurable_sum (Finset.Ico (j + 1) N) fun i hi ↦
            hSi i (by have := (Finset.mem_Ico.mp hi).1; omega)
      exact h1.add h2
    exact indep_of_indep_of_le_left hind_compl hR_mC.comap_le
  have hpos_add : 0 < μ {ω | R ω + S j ω = x} := by
    have hset_ae : ({ω | S_inf ω = x} : Set Ω) =ᵐ[μ] {ω | R ω + S j ω = x} := by
      filter_upwards [h_ae] with ω hω
      simp [hω]
    rwa [← measure_congr hset_ae]
  rw [measure_add_eq_lintegral hR_meas (hS j) hR_indep x] at hpos_add
  by_contra hno
  push Not at hno
  have hzero : ∫⁻ z, μ {ω | S j ω = x - z} ∂(μ.map R) = 0 := by
    have : (fun z ↦ μ {ω | S j ω = x - z}) = fun _ ↦ 0 := funext fun z ↦
      le_antisymm (hno (x - z)) bot_le
    rw [this, lintegral_zero]
  exact (ne_of_gt hpos_add) hzero

private lemma exists_atom_of_summable_ne {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun N ↦ ∑ j ∈ Finset.range N, S j ω) atTop (𝓝 L))
    {c : ℕ → ℝ} (hpos : ∀ j, 0 < μ {ω | S j ω = c j})
    (hsum : Summable (fun j ↦ μ.real {ω | S j ω ≠ c j})) :
    ∃ x : ℝ, 0 < μ {ω | limUnder atTop (fun N ↦ ∑ j ∈ Finset.range N, S j ω) = x} := by
  have hbc : μ (limsup (fun j ↦ {ω | S j ω ≠ c j}) atTop) = 0 :=
    measure_limsup_eq_zero_of_summable_measureReal hsum
  have hae_ev : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ j ≥ N, S j ω = c j := by
    have hcompl : ∀ᵐ ω ∂μ, ω ∉ limsup (fun j ↦ {ω | S j ω ≠ c j}) atTop :=
      compl_mem_ae_iff.mpr (by simpa using hbc)
    filter_upwards [hcompl] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hω
    exact ⟨N, fun j hj ↦ not_not.mp (hN j hj)⟩
  have h_union_one : μ (⋃ N : ℕ, {ω | ∀ j ≥ N, S j ω = c j}) = 1 := by
    have h_ae_univ : (⋃ N : ℕ, {ω | ∀ j ≥ N, S j ω = c j}) =ᵐ[μ] Set.univ := by
      filter_upwards [hae_ev] with ω hω
      simpa using hω
    rw [measure_congr h_ae_univ, measure_univ]
  have hex_N : ∃ N : ℕ, 0 < μ {ω | ∀ j ≥ N, S j ω = c j} := by
    by_contra hno
    push Not at hno
    have hzero : μ (⋃ N : ℕ, {ω | ∀ j ≥ N, S j ω = c j}) = 0 :=
      measure_iUnion_null fun N ↦ le_antisymm (hno N) bot_le
    rw [hzero] at h_union_one
    exact zero_ne_one h_union_one
  obtain ⟨N, hN_pos⟩ := hex_N
  let A : Set Ω := {ω | ∀ j < N, S j ω = c j}
  let B : Set Ω := {ω | ∀ j ≥ N, S j ω = c j}
  have hA_eq : A = ⋂ j ∈ Finset.range N, {ω | S j ω = c j} := by
    ext ω; simp [A, Finset.mem_range]
  have hA_pos : 0 < μ A := by
    rw [hA_eq]
    have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Finset.range N)
      (sets := fun j ↦ {c j}) (fun _ _ ↦ measurableSet_singleton _)
    rw [show (⋂ j ∈ Finset.range N, {ω | S j ω = c j}) =
        ⋂ j ∈ Finset.range N, S j ⁻¹' {c j} from rfl, hprod]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ne_of_gt (hpos j))
  have hAB_indep : μ (A ∩ B) = μ A * μ B := by
    have hind_N := indep_comap_lt_comap_ge hS hind N
    let m1 : MeasurableSpace Ω :=
      ⨆ i ∈ {i : ℕ | i < N}, MeasurableSpace.comap (S i) inferInstance
    let m2 : MeasurableSpace Ω :=
      ⨆ i ∈ {i : ℕ | N ≤ i}, MeasurableSpace.comap (S i) inferInstance
    have hA_m : MeasurableSet[m1] A := by
      have hSj : ∀ i, i < N → Measurable[m1] (S i) := fun i hi ↦
        (comap_measurable (S i)).mono (le_iSup₂_of_le i hi le_rfl) le_rfl
      rw [hA_eq]
      exact @Finset.measurableSet_biInter _ _ m1 _ _ fun j hj ↦
        hSj j (Finset.mem_range.mp hj) (measurableSet_singleton _)
    have hB_m : MeasurableSet[m2] B := by
      have hB_eq : B = ⋂ j : {j : ℕ // N ≤ j}, {ω | S j.1 ω = c j.1} := by
        ext ω; simp [B]
      rw [hB_eq]
      exact @MeasurableSet.iInter _ _ m2 _ _ fun j ↦
        ((comap_measurable (S j.1)).mono
          (le_iSup₂_of_le j.1 j.2 le_rfl) le_rfl)
          (measurableSet_singleton _)
    exact (hind_N.indepSet_of_measurableSet hA_m hB_m).measure_inter_eq_mul
  have hAB_pos : 0 < μ (A ∩ B) := by
    rw [hAB_indep]
    exact ENNReal.mul_pos (ne_of_gt hA_pos) (ne_of_gt hN_pos)
  have hex_ω : ∃ ω ∈ A ∩ B, ∃ L : ℝ,
      Tendsto (fun M ↦ ∑ j ∈ Finset.range M, S j ω) atTop (𝓝 L) := by
    by_contra hno
    push Not at hno
    have hsub : A ∩ B ⊆ {ω | ¬ ∃ L : ℝ,
        Tendsto (fun M ↦ ∑ j ∈ Finset.range M, S j ω) atTop (𝓝 L)} := fun ω hω ⟨L, hL⟩ ↦
      hno ω hω L hL
    have hzero : μ (A ∩ B) = 0 := measure_mono_null hsub (ae_iff.mp hconv)
    exact (ne_of_gt hAB_pos) hzero
  obtain ⟨ω₀, ⟨hω₀A, hω₀B⟩, L, hL⟩ := hex_ω
  refine ⟨L, lt_of_lt_of_le hAB_pos (measure_mono ?_)⟩
  intro ω ⟨hωA, hωB⟩
  have h_eq : ∀ M, ∑ j ∈ Finset.range M, S j ω = ∑ j ∈ Finset.range M, S j ω₀ := fun M ↦
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj : j < N
      · rw [hωA j hj, hω₀A j hj]
      · rw [hωB j (Nat.le_of_not_lt hj), hω₀B j (Nat.le_of_not_lt hj)]
  have hLω : Tendsto (fun M ↦ ∑ j ∈ Finset.range M, S j ω) atTop (𝓝 L) :=
    hL.congr fun M ↦ (h_eq M).symm
  exact hLω.limUnder_eq

/-- **Lévy's atom criterion for independent random series**: an almost surely convergent series
$\sum_{j=0}^{\infty} S_j$ of mutually independent measurable real-valued random variables on a
probability space has at least one atom if and only if there exists a deterministic sequence
$(c_j)_{j \in \mathbb{N}}$ such that $\mu(S_j = c_j) > 0$ for every $j$ and
$\sum_{j=0}^{\infty} \mu_{\mathbb{R}}(S_j \neq c_j) < \infty$. -/
theorem exists_measure_limUnder_sum_pos_iff {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L)) :
    (∃ x : ℝ, 0 < μ {ω | limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, S j ω) = x}) ↔
      ∃ c : ℕ → ℝ, (∀ j, 0 < μ {ω | S j ω = c j}) ∧
        Summable (fun j ↦ μ.real {ω | S j ω ≠ c j}) := by
  constructor
  · rintro ⟨x, hx⟩
    have hq := tendsto_iSup_tail_atom_one hS hind hconv hx
    obtain ⟨c₀, hc₀_sum⟩ := summable_ne_of_tail_atoms hS hind hconv hq
    have hc₀_tend : Tendsto (fun j ↦ μ.real {ω | S j ω ≠ c₀ j}) atTop (𝓝 0) :=
      hc₀_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hc₀_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have ha : ∀ j : ℕ, ∃ a : ℝ, 0 < μ {ω | S j ω = a} := fun j ↦
      exists_atom_each_term hS hind hconv hx j
    choose a ha_pos using ha
    let c : ℕ → ℝ := fun j ↦ if j < N then a j else c₀ j
    refine ⟨c, fun j ↦ ?_, ?_⟩
    · by_cases hj : j < N
      · simp only [c, hj, ↓reduceIte]
        exact ha_pos j
      · simp only [c, hj, ↓reduceIte]
        have hlt : μ.real {ω | S j ω ≠ c₀ j} < 1 / 2 := hN j (Nat.le_of_not_lt hj)
        have hcompl : μ.real {ω | S j ω = c₀ j} = 1 - μ.real {ω | S j ω ≠ c₀ j} := by
          have hm : MeasurableSet {ω | S j ω = c₀ j} := (hS j) (measurableSet_singleton _)
          rw [show {ω | S j ω ≠ c₀ j} = {ω | S j ω = c₀ j}ᶜ from rfl,
            probReal_compl_eq_one_sub hm]
          ring
        have hpos_real : 0 < μ.real {ω | S j ω = c₀ j} := by linarith
        exact (ENNReal.toReal_pos_iff.mp hpos_real).1
    · refine (summable_nat_add_iff N).mp ?_
      have h_eq : (fun j ↦ μ.real {ω | S (j + N) ω ≠ c (j + N)}) =
          fun j ↦ μ.real {ω | S (j + N) ω ≠ c₀ (j + N)} := funext fun j ↦ by
        have : ¬ j + N < N := by omega
        simp [c, this]
      rw [h_eq]
      exact (summable_nat_add_iff N).mpr hc₀_sum
  · rintro ⟨c, hpos, hsum⟩
    exact exists_atom_of_summable_ne hS hind hconv hpos hsum

/-- Adding a measurable real random variable $Z$ independent of an atomless almost surely
convergent series of independent random variables yields a sum with no atoms. -/
theorem measure_add_limUnder_sum_eq_zero_of_not_exists_atom {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Ω → ℝ} (hS : ∀ j, Measurable (S j)) (hind : iIndepFun S μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L))
    (hno : ¬ ∃ c : ℕ → ℝ, (∀ j, 0 < μ {ω | S j ω = c j}) ∧
      Summable (fun j ↦ μ.real {ω | S j ω ≠ c j}))
    {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_ind : IndepFun Z (fun ω ↦ limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, S j ω)) μ)
    (x : ℝ) :
    μ {ω | Z ω + limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, S j ω) = x} = 0 := by
  have hno_atom : ∀ y : ℝ, μ {ω | limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, S j ω) = y} = 0 :=
      fun y ↦ by
    by_contra hne
    have hpos : 0 < μ {ω | limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, S j ω) = y} :=
      pos_iff_ne_zero.mpr hne
    exact hno ((exists_measure_limUnder_sum_pos_iff hS hind hconv).mp ⟨y, hpos⟩)
  rw [measure_add_eq_lintegral hZ (measurable_limUnder_sum_range hS) hZ_ind x]
  simp [hno_atom]

private lemma measure_sub_eq_neg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hid : IdentDistrib X Y μ μ) (a : ℝ) :
    μ {ω | X ω - Y ω = -a} = μ {ω | X ω - Y ω = a} := by
  have hswap : IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (Y ω, X ω)) μ μ := by
    refine ⟨(hX.prodMk hY).aemeasurable, (hY.prodMk hX).aemeasurable, ?_⟩
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
      hXY.symm.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable, hid.map_eq]
  have hneg : IdentDistrib (fun ω ↦ X ω - Y ω) (fun ω ↦ Y ω - X ω) μ μ :=
    hswap.comp (continuous_fst.sub continuous_snd).measurable
  have h1 := hneg.measure_mem_eq (measurableSet_singleton a)
  have heq : (fun ω ↦ Y ω - X ω) ⁻¹' {a} = {ω | X ω - Y ω = -a} := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq] at h1
  exact h1.symm

private lemma measure_sub_eq_zero_of_measure_ne_eq_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hid : IdentDistrib X Y μ μ)
    (hne : μ {ω | X ω ≠ Y ω} = 1) (a : ℝ) :
    μ {ω | X ω - Y ω = a} = 0 := by
  have hdiag0 : μ {ω | X ω = Y ω} = 0 := by
    have hm : MeasurableSet {ω | X ω = Y ω} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet.preimage (hX.prodMk hY)
    have h1 := measure_compl hm (measure_ne_top μ _)
    rw [show {ω | X ω = Y ω}ᶜ = {ω | X ω ≠ Y ω} from rfl, hne, measure_univ] at h1
    have hle : μ {ω | X ω = Y ω} ≤ 1 := prob_le_one
    have hlt_top : μ {ω | X ω = Y ω} ≠ ∞ := measure_ne_top μ _
    have hreal := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top] at hreal
    simp only [ENNReal.toReal_one] at hreal
    have hr0 : (μ {ω | X ω = Y ω}).toReal = 0 := by linarith
    exact (ENNReal.toReal_eq_zero_iff (μ {ω | X ω = Y ω}) |>.mp hr0).resolve_right hlt_top
  have hsub0 : μ {ω | X ω + (-Y ω) = 0} = 0 := by
    convert hdiag0 using 2
    ext ω
    simp [add_neg_eq_zero]
  have hnegY : Measurable (fun ω ↦ -Y ω) := hY.neg
  have hind_neg : IndepFun X (fun ω ↦ -Y ω) μ :=
    hXY.comp measurable_id measurable_neg
  have h0_eq : {ω | X ω - Y ω = a} = {ω | (-Y ω) + X ω = a} := by
    ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hadd : μ {ω | X ω + (-Y ω) = 0} = ∫⁻ z, μ {ω | -Y ω = 0 - z} ∂(μ.map X) :=
    measure_add_eq_lintegral hX hnegY hind_neg 0
  rw [hsub0] at hadd
  have h_ae_zero : ∀ᵐ z ∂(μ.map X), μ {ω | X ω = z} = 0 := by
    have hmeas : Measurable (fun z : ℝ ↦ μ {ω | -Y ω = 0 - z}) := by
      have h1 : (fun z : ℝ ↦ μ {ω | -Y ω = 0 - z}) =
          fun z : ℝ ↦
            (μ.map (fun ω ↦ -Y ω)) (Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0}) := by
        funext z
        have hs : Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 0} = {0 - z} := by
          ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
          constructor <;> intro h <;> linarith
        rw [hs, Measure.map_apply hnegY (measurableSet_singleton _)]
        rfl
      rw [h1]
      exact measurable_measure_prodMk_left
        (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
    have hae := (lintegral_eq_zero_iff hmeas).mp hadd.symm
    filter_upwards [hae] with z hz
    have hset : {ω | -Y ω = 0 - z} = Y ⁻¹' {z} := by
      ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      constructor <;> intro h <;> linarith
    rw [hset] at hz
    have hY_eq : μ (X ⁻¹' {z}) = μ (Y ⁻¹' {z}) := hid.measure_mem_eq (measurableSet_singleton z)
    exact hY_eq.trans hz
  have hX_atomless : ∀ y : ℝ, μ {ω | X ω = y} = 0 := by
    intro y
    by_contra hpos
    have hmap_pos : (μ.map X) {y} ≠ 0 := by
      rw [Measure.map_apply hX (measurableSet_singleton y)]
      exact hpos
    have hmem : y ∈ {z | μ {ω | X ω = z} ≠ 0} := hpos
    have hnull : (μ.map X) {z | μ {ω | X ω = z} ≠ 0} = 0 := ae_iff.mp h_ae_zero
    have hle : (μ.map X) {y} ≤ (μ.map X) {z | μ {ω | X ω = z} ≠ 0} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [hnull] at hle
    exact hmap_pos (le_antisymm hle bot_le)
  rw [h0_eq, measure_add_eq_lintegral hnegY hX hind_neg.symm a]
  simp [hX_atomless]

/-- **Atomlessness of symmetrized independent random series**: let $(X_j)_{j \in \mathbb{N}}$ and
$(X'_j)_{j \in \mathbb{N}}$ be sequences of measurable real random variables such that
$(X_j - X'_j)_{j \in \mathbb{N}}$ are mutually independent, each pair $(X_j, X'_j)$ is
independent and identically distributed, and $\sum_{j=0}^{\infty} (X_j - X'_j)$ converges almost
surely. If either $\sum_{j=0}^{\infty} \mu_{\mathbb{R}}(X_j \neq X'_j) = \infty$ or some term
satisfies $\mu(X_j \neq X'_j) = 1$, then the series sum has no atoms. -/
theorem not_exists_atom_of_symmetric_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X X' : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hX' : ∀ j, Measurable (X' j))
    (hpair : ∀ j, IndepFun (X j) (X' j) μ) (hid : ∀ j, IdentDistrib (X j) (X' j) μ μ)
    (hind : iIndepFun (fun j ω ↦ X j ω - X' j ω) μ)
    (hconv : ∀ᵐ ω ∂μ, ∃ L : ℝ,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, (X j ω - X' j ω)) atTop (𝓝 L))
    (hcond : ¬ Summable (fun j ↦ μ.real {ω | X j ω ≠ X' j ω}) ∨
      ∃ j : ℕ, μ {ω | X j ω ≠ X' j ω} = 1) :
    ¬ ∃ x : ℝ,
      0 < μ {ω | limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, (X j ω - X' j ω)) = x} := by
  intro hatom
  have hS : ∀ j, Measurable (fun ω ↦ X j ω - X' j ω) := fun j ↦ (hX j).sub (hX' j)
  obtain ⟨c, hc_pos, hc_sum⟩ := (exists_measure_limUnder_sum_pos_iff hS hind hconv).mp hatom
  rcases hcond with hdiv | ⟨j, hj⟩
  · have hc_tend : Tendsto (fun j ↦ μ.real {ω | X j ω - X' j ω ≠ c j}) atTop (𝓝 0) :=
      hc_sum.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hc_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hc_zero : ∀ j ≥ N, c j = 0 := fun j hj ↦ by
      have hlt : μ.real {ω | X j ω - X' j ω ≠ c j} < 1 / 2 := hN j hj
      have hgt : (1 / 2 : ℝ) < μ.real {ω | X j ω - X' j ω = c j} := by
        have hm : MeasurableSet {ω | X j ω - X' j ω = c j} := (hS j) (measurableSet_singleton _)
        rw [show {ω | X j ω - X' j ω ≠ c j} = {ω | X j ω - X' j ω = c j}ᶜ from rfl,
          probReal_compl_eq_one_sub hm] at hlt
        linarith
      by_contra hcne
      have hsym : μ.real {ω | X j ω - X' j ω = -c j} = μ.real {ω | X j ω - X' j ω = c j} := by
        rw [measureReal_def, measureReal_def,
          measure_sub_eq_neg (hX j) (hX' j) (hpair j) (hid j) (c j)]
      have hdisj : Disjoint {ω | X j ω - X' j ω = c j} {ω | X j ω - X' j ω = -c j} := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        simp only [mem_ofPred_eq] at h1 h2
        have hce : c j = -c j := h1.symm.trans h2
        exact hcne (by linarith)
      have hsum_le :
          μ.real {ω | X j ω - X' j ω = c j} + μ.real {ω | X j ω - X' j ω = -c j} ≤ 1 := by
        rw [← measureReal_union hdisj ((hS j) (measurableSet_singleton _))]
        exact measureReal_le_one
      linarith
    have hsum_ne : Summable (fun j ↦ μ.real {ω | X j ω ≠ X' j ω}) := by
      refine (summable_nat_add_iff N).mp ?_
      have h_eq : (fun j ↦ μ.real {ω | X (j + N) ω ≠ X' (j + N) ω}) =
          fun j ↦ μ.real {ω | X (j + N) ω - X' (j + N) ω ≠ c (j + N)} := funext fun j ↦ by
        rw [hc_zero (j + N) (Nat.le_add_left N j)]
        congr 1; ext ω; simp [sub_eq_zero]
      rw [h_eq]
      exact (summable_nat_add_iff N).mpr hc_sum
    exact hdiv hsum_ne
  · have hzero := measure_sub_eq_zero_of_measure_ne_eq_one (hX j) (hX' j) (hpair j) (hid j) hj (c j)
    exact (ne_of_gt (hc_pos j)) hzero

end AtomCriterion

section Witnesses

open TauCeti.Probability

/-- Concrete atomic witness: the deterministic geometric series $\sum_{j=0}^{\infty} 2^{-j}$ on a
one-point probability space has an atom at $2$ (of probability $1$). -/
theorem exists_measure_limUnder_sum_pos_geometric_dirac :
    ∃ x : ℝ, 0 < (Measure.dirac () : Measure Unit)
      {_ω : Unit | limUnder atTop (fun n ↦ ∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ j)) = x} := by
  let S : ℕ → Unit → ℝ := fun j _ ↦ (1 / 2 : ℝ) ^ j
  have hS : ∀ j, Measurable (S j) := fun _ ↦ measurable_const
  have hind : iIndepFun S (Measure.dirac () : Measure Unit) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases h : ∀ i ∈ s, (1 / 2 : ℝ) ^ i ∈ sets i
    · have h1 : (⋂ i ∈ s, S i ⁻¹' sets i) = Set.univ := by
        ext ⟨⟩; simpa [S] using h
      rw [h1, measure_univ]
      symm
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi1 : S i ⁻¹' sets i = Set.univ := by ext ⟨⟩; simpa [S] using h i hi
      rw [hi1, measure_univ]
    · push Not at h
      obtain ⟨i₀, hi₀, hnot⟩ := h
      have h1 : (⋂ i ∈ s, S i ⁻¹' sets i) = ∅ := by
        ext ⟨⟩
        simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall, S]
        exact ⟨i₀, hi₀, hnot⟩
      rw [h1, measure_empty]
      symm
      refine Finset.prod_eq_zero hi₀ ?_
      have hi0 : S i₀ ⁻¹' sets i₀ = ∅ := by ext ⟨⟩; simpa [S] using hnot
      rw [hi0, measure_empty]
  have hconv : ∀ᵐ _ : Unit ∂(Measure.dirac ()), ∃ L : ℝ,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ()) atTop (𝓝 L) :=
    Filter.Eventually.of_forall fun _ ↦
      ⟨(1 - (1 / 2 : ℝ))⁻¹,
        (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tendsto_sum_nat⟩
  exact (exists_measure_limUnder_sum_pos_iff hS hind hconv).mpr
    ⟨fun j ↦ (1 / 2 : ℝ) ^ j, fun j ↦ by simp [S], by simp [S]⟩

/-- Concrete atomless witness: the harmonic Rademacher series
$\sum_{j=0}^{\infty} (j + 1)^{-1} \omega_j$ on $(\mathbb{R}^{\mathbb{N}}, \rho^{\otimes\mathbb{N}})$
converges almost surely and has no atoms. -/
theorem not_exists_measure_limUnder_sum_pos_harmonic_rademacher :
    ¬ ∃ x : ℝ, 0 < (Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure)
      {ω : ℕ → ℝ | limUnder atTop
        (fun n ↦ ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ * ω j) = x} := by
  let μR : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ rademacherMeasure
  let S : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ((j : ℝ) + 1)⁻¹ * ω j
  have hS : ∀ j, Measurable (S j) := fun j ↦ measurable_const.mul (measurable_pi_apply j)
  have hind : iIndepFun S μR :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ rademacherMeasure)
      (X := fun (j : ℕ) (x : ℝ) ↦ ((j : ℝ) + 1)⁻¹ * x) (fun _ ↦ by fun_prop)
  have hconv : ∀ᵐ ω ∂μR, ∃ L : ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, S j ω) atTop (𝓝 L) := by
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    filter_upwards [ae_exists_tendsto_harmonic_rademacher_smul e] with ω ⟨v, hv⟩
    refine ⟨v.ofLp 0, ?_⟩
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    have h1 := (hcont.tendsto v).comp hv
    refine h1.congr fun n ↦ ?_
    simp [Function.comp_apply, e, S]
  intro hatom
  obtain ⟨c, _, hc_sum⟩ := (exists_measure_limUnder_sum_pos_iff hS hind hconv).mp hatom
  have hhalf : ∀ j : ℕ, (1 / 2 : ℝ) ≤ μR.real {ω | S j ω ≠ c j} := fun j ↦ by
    have h_eq : {ω : ℕ → ℝ | S j ω = c j} =
        (fun ω : ℕ → ℝ ↦ ω j) ⁻¹' {((j : ℝ) + 1) * c j} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, S]
      have hpos : (j : ℝ) + 1 ≠ 0 := by positivity
      constructor
      · intro h
        calc ω j = ((j : ℝ) + 1) * (((j : ℝ) + 1)⁻¹ * ω j) := by field_simp
          _ = ((j : ℝ) + 1) * c j := by rw [h]
      · intro h
        rw [h]; field_simp
    have hmeas_eq : μR {ω | S j ω = c j} = rademacherMeasure {((j : ℝ) + 1) * c j} := by
      rw [h_eq, ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton _),
        Measure.infinitePi_map_eval]
    have hle_half : μR.real {ω | S j ω = c j} ≤ 1 / 2 := by
      rw [measureReal_def, hmeas_eq, rademacherMeasure_singleton]
      split_ifs <;> norm_num
    have hm : MeasurableSet {ω : ℕ → ℝ | S j ω = c j} := (hS j) (measurableSet_singleton _)
    rw [show {ω : ℕ → ℝ | S j ω ≠ c j} = {ω | S j ω = c j}ᶜ from rfl,
      probReal_compl_eq_one_sub hm]
    linarith
  have h0 := hc_sum.tendsto_atTop_zero
  have hle0 : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' h0 hhalf
  norm_num at hle0

end Witnesses

end ProbabilityTheory
