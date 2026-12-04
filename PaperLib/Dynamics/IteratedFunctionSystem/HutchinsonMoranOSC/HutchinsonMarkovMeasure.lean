/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.HutchinsonMoranOSC.ContractionOperator
public import PaperLib.Dynamics.IteratedFunctionSystem.InvariantMeasure
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Markov Transfer Operator, $W_1$-Wasserstein Contraction, and Invariant Measure

This module defines the Hutchinson--Barnsley Markov transfer operator
`PaperLib.Dynamics.ContractionIFS.markovOp` for a finite contraction iterated function system,
establishes explicit weighted and uniform $W_1$-Wasserstein contractivity bounds, and proves
existence, uniqueness, attractor support, finite first moment, and geometric $W_1$ convergence for
the Hutchinson--Barnsley invariant Borel probability measure under standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.ContractionIFS.markovOp`: the Markov transfer operator
  $M_p(\nu) = \sum_{i \in \iota} \max(p_i, 0)\, (w_i)_* \nu$.
* `PaperLib.Dynamics.ContractionIFS.invariantMeasure`: the Hutchinson--Barnsley invariant Borel
  probability measure associated to a contraction IFS and weights $p$.

## Main results

* `PaperLib.Dynamics.ContractionIFS.isProbabilityMeasure_markovOp`,
  `PaperLib.Dynamics.ContractionIFS.isProbabilityMeasure_iterate_markovOp`: preservation of Borel
  probability measures under $M_p$ and its iterates.
* `PaperLib.Dynamics.ContractionIFS.wassersteinEDist_one_markovOp_le`,
  `PaperLib.Dynamics.ContractionIFS.wassersteinEDist_one_markovOp_le_maxRatio`: weighted and
  uniform $W_1$-Wasserstein contractivity of $M_p$.
* `PaperLib.Dynamics.ContractionIFS.uniqueInvariantMeasure`,
  `PaperLib.Dynamics.ContractionIFS.markovOp_invariantMeasure`,
  `PaperLib.Dynamics.ContractionIFS.eq_invariantMeasure_of_markovOp_eq`,
  `PaperLib.Dynamics.ContractionIFS.support_invariantMeasure_eq`,
  `PaperLib.Dynamics.ContractionIFS.hasFiniteMoment_invariantMeasure`: uniqueness, invariance,
  full-attractor support for strictly positive weights, and finite first moment of the invariant
  measure.
* `PaperLib.Dynamics.ContractionIFS.wassersteinEDist_one_iterate_markovOp_le`,
  `PaperLib.Dynamics.ContractionIFS.tendsto_wassersteinEDist_one_iterate_markovOp`: geometric
  $W_1$ convergence of iterates $M_p^n \nu \to \mu_p$.

## References

* J. E. Hutchinson, *Fractals and Self Similarity* (1981), Indiana University Mathematics Journal
  30(5), 713--747, Section 4 (Invariant Measures), doi:10.1512/iumj.1981.30.30055.
* M. F. Barnsley, *Fractals Everywhere* (1993), Academic Press, Ch. IX (Measures on Fractals), ISBN
  978-0-12-079061-6.

## Tags

iterated function system, Markov operator, Wasserstein distance, Hutchinson measure, contraction
-/

public section

namespace PaperLib.Dynamics.ContractionIFS

open _root_.Dynamics (ContractionIFS)
open Set Filter Topology Metric MeasureTheory ENNReal
open scoped NNReal ENNReal MeasureTheory

universe u v

/-! ### Markov Transfer Operator, $W_1$ Contraction, and Invariant Measure -/

section MarkovOperatorAndWasserstein

variable {ι : Type u} {X : Type v} [Fintype ι] [Nonempty ι] [MetricSpace X]

/-- Hutchinson--Barnsley Markov transfer operator
$M_p(\nu) = \sum_{i \in \iota} \max(p_i, 0)\, (w_i)_*\nu$. -/
noncomputable def markovOp [MeasurableSpace X]
    (ifs : ContractionIFS ι X) (p : ι → ℝ) (ν : Measure X) : Measure X :=
  ∑ i : ι, ENNReal.ofReal (p i) • ν.map (ifs.map i)

/-- Definitional unfolding of `PaperLib.Dynamics.ContractionIFS.markovOp`. -/
theorem markovOp_def [MeasurableSpace X]
    (ifs : ContractionIFS ι X) (p : ι → ℝ) (ν : Measure X) :
    markovOp ifs p ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (ifs.map i) := by
  rfl

/-- Nonnegative probability weights preserve Borel probability measures under `markovOp`. -/
theorem isProbabilityMeasure_markovOp [MeasurableSpace X] [BorelSpace X]
    (ifs : ContractionIFS ι X) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ν : Measure X) [IsProbabilityMeasure ν] : IsProbabilityMeasure (markovOp ifs p ν) := by
  refine ⟨?_⟩
  rw [markovOp_def, sum_apply]
  have hterm (i : ι) :
      (ENNReal.ofReal (p i) • ν.map (ifs.map i)) Set.univ = ENNReal.ofReal (p i) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (ifs.measurable i) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one]

/-- Iterates of `PaperLib.Dynamics.ContractionIFS.markovOp` preserve Borel probability measures. -/
theorem isProbabilityMeasure_iterate_markovOp [MeasurableSpace X] [BorelSpace X]
    (ifs : ContractionIFS ι X) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure ((markovOp ifs p)^[n] ν) := by
  induction n with
  | zero => simpa
  | succ n _ =>
    rw [Function.iterate_succ_apply']
    exact isProbabilityMeasure_markovOp ifs hp0 hp1 _

/-- **Weighted $W_1$-Wasserstein contraction**:
$W_1(M_p \mu, M_p \nu) \le \bigl(\sum_i \max(p_i, 0)\, r_i\bigr)\, W_1(\mu, \nu)$. -/
theorem wassersteinEDist_one_markovOp_le [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (ifs : ContractionIFS ι X) (p : ι → ℝ)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 (markovOp ifs p μ) (markovOp ifs p ν) ≤
      (∑ i : ι, ENNReal.ofReal (p i) * (ifs.ratio i : ℝ≥0∞)) *
        TauCeti.wassersteinEDist 1 μ ν := by
  have hd : Measurable fun z : X × X ↦ edist z.1 z.2 := measurable_edist
  set c : ℝ≥0∞ := ∑ i : ι, ENNReal.ofReal (p i) * (ifs.ratio i : ℝ≥0∞)
  -- Step 1: Bound `W₁(M_p μ, M_p ν)` by `c * ∫ edist dπ` for any coupling `π` of `(μ, ν)`.
  have hstep (π : Measure (X × X)) (hπ : TauCeti.IsCoupling π μ ν) :
      TauCeti.wassersteinEDist 1 (markovOp ifs p μ) (markovOp ifs p ν) ≤
        c * ∫⁻ z, edist z.1 z.2 ∂π := by
    let π' := ∑ i : ι, ENNReal.ofReal (p i) • π.map (Prod.map (ifs.map i) (ifs.map i))
    have hπ' : TauCeti.IsCoupling π' (markovOp ifs p μ) (markovOp ifs p ν) := by
      have hsum := TauCeti.IsCoupling.sum fun i : ι ↦
        (hπ.map (ifs.measurable i) (ifs.measurable i)).smul (ENNReal.ofReal (p i))
      simpa only [Measure.sum_fintype, markovOp_def, π'] using hsum
    rw [TauCeti.wassersteinEDist_one_eq_transportCost hd]
    calc TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2)
            (markovOp ifs p μ) (markovOp ifs p ν)
          ≤ ∫⁻ z, edist z.1 z.2 ∂π' := TauCeti.transportCost_le_lintegral hπ' _
      _ = ∑ i : ι, ENNReal.ofReal (p i) *
            ∫⁻ z, edist z.1 z.2 ∂(π.map (Prod.map (ifs.map i) (ifs.map i))) := by
          rw [lintegral_finsetSum_measure]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [lintegral_smul_measure, smul_eq_mul]
      _ = ∑ i : ι, ENNReal.ofReal (p i) * ∫⁻ z, edist (ifs.map i z.1) (ifs.map i z.2) ∂π :=
          Finset.sum_congr rfl fun i _ ↦
            congrArg _ (lintegral_map hd ((ifs.measurable i).prodMap (ifs.measurable i)))
      _ ≤ ∑ i : ι, ENNReal.ofReal (p i) * ((ifs.ratio i : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂π) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((lintegral_mono fun z : X × X ↦ ifs.lipschitzWith i z.1 z.2).trans_eq
              (lintegral_const_mul _ hd)) zero_le
      _ = c * ∫⁻ z, edist z.1 z.2 ∂π := by simp only [c, Finset.sum_mul, mul_assoc]
  -- Step 2: Take the infimum over couplings `π` of `(μ, ν)`, handling `c = 0` via `μ.prod ν`.
  by_cases hc0 : c = 0
  · simpa [hc0] using hstep (μ.prod ν) (TauCeti.isCoupling_prod μ ν)
  · have hctop : c ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top
    rw [TauCeti.wassersteinEDist_one_eq_transportCost hd μ ν, mul_comm c,
      ← ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop)]
    refine TauCeti.le_transportCost fun π hπ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl hctop), mul_comm _ c]
    exact hstep π hπ

/-- **Uniform $W_1$-Wasserstein contraction**:
$W_1(M_p \mu, M_p \nu) \le r_{\max}\, W_1(\mu, \nu)$. -/
theorem wassersteinEDist_one_markovOp_le_maxRatio [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 (markovOp ifs p μ) (markovOp ifs p ν) ≤
      (ifs.maxRatio : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν := by
  refine (wassersteinEDist_one_markovOp_le ifs p μ ν).trans ?_
  gcongr
  calc ∑ i : ι, ENNReal.ofReal (p i) * (ifs.ratio i : ℝ≥0∞)
      ≤ ∑ i : ι, ENNReal.ofReal (p i) * (ifs.maxRatio : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (ENNReal.coe_le_coe.mpr (ifs.ratio_le_maxRatio i)) zero_le
    _ = (∑ i : ι, ENNReal.ofReal (p i)) * (ifs.maxRatio : ℝ≥0∞) := (Finset.sum_mul _ _ _).symm
    _ = (ifs.maxRatio : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1, ENNReal.ofReal_one, one_mul]

/-- The Hutchinson--Barnsley invariant Borel probability measure of `ifs` with weights `p`. -/
noncomputable def invariantMeasure [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] (ifs : ContractionIFS ι X) (p : ι → ℝ) : Measure X :=
  _root_.Dynamics.ifsInvariantMeasure ifs.isHyperbolicIFSWith p

/-- Definitional unfolding of `PaperLib.Dynamics.ContractionIFS.invariantMeasure`. -/
theorem invariantMeasure_def [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] (ifs : ContractionIFS ι X) (p : ι → ℝ) :
    invariantMeasure ifs p = _root_.Dynamics.ifsInvariantMeasure ifs.isHyperbolicIFSWith p := by
  rfl

/-- `invariantMeasure` is a probability measure for weights `p ≥ 0`, `∑ p = 1`. -/
theorem isProbabilityMeasure_invariantMeasure [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) : IsProbabilityMeasure (invariantMeasure ifs p) :=
  _root_.Dynamics.isProbabilityMeasure_ifsInvariantMeasure ifs.isHyperbolicIFSWith hp0 hp1

/-- `invariantMeasure` is a fixed point of `markovOp`. -/
theorem markovOp_invariantMeasure [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    markovOp ifs p (invariantMeasure ifs p) = invariantMeasure ifs p :=
  (_root_.Dynamics.ifsInvariantMeasure_eq_sum_map ifs.isHyperbolicIFSWith hp0 hp1).symm

/-- Any Borel probability measure fixed by `markovOp` equals `invariantMeasure`. -/
theorem eq_invariantMeasure_of_markovOp_eq [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : markovOp ifs p ν = ν) : ν = invariantMeasure ifs p :=
  _root_.Dynamics.eq_ifsInvariantMeasure_of_eq_sum_map ifs.isHyperbolicIFSWith hp0 hp1 hν.symm

/-- For positive weights, `(invariantMeasure ifs p).support = ifs.attractor`. -/
theorem support_invariantMeasure_eq [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    (invariantMeasure ifs p).support = (ifs.attractor : Set X) := by
  rw [ContractionIFS.attractor_def]
  exact _root_.Dynamics.support_ifsInvariantMeasure_eq ifs.isHyperbolicIFSWith hp0 hp1

/-- Supported on the compact attractor, `invariantMeasure` has finite first moment. -/
theorem hasFiniteMoment_invariantMeasure [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    TauCeti.HasFiniteMoment 1 (invariantMeasure ifs p) := by
  have : IsProbabilityMeasure (invariantMeasure ifs p) :=
    isProbabilityMeasure_invariantMeasure ifs hp0 hp1
  obtain ⟨x₀, _⟩ := ifs.attractor.nonempty
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ ifs.attractor.isCompact.isBounded ?_
  rw [ae_iff, ContractionIFS.attractor_def]
  exact _root_.Dynamics.ifsInvariantMeasure_attractor_compl ifs.isHyperbolicIFSWith p

/-- **Hutchinson--Barnsley Unique Invariant Measure Theorem**: unique Borel probability measure
fixed by `markovOp`. -/
theorem uniqueInvariantMeasure [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ markovOp ifs p μ = μ :=
  ⟨invariantMeasure ifs p,
    ⟨isProbabilityMeasure_invariantMeasure ifs hp0 hp1,
      markovOp_invariantMeasure ifs hp0 hp1⟩,
    fun μ ⟨hprob, hfix⟩ ↦ by
      have : IsProbabilityMeasure μ := hprob
      exact eq_invariantMeasure_of_markovOp_eq ifs hp0 hp1 hfix⟩

/-- **Geometric $W_1$-Wasserstein convergence**:
$W_1(M_p^n \nu, \mu) \le r_{\max}^n \, W_1(\nu, \mu)$. -/
theorem wassersteinEDist_one_iterate_markovOp_le [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (ifs : ContractionIFS ι X) {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (ν μ : Measure X) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (hμ : markovOp ifs p μ = μ) (n : ℕ) :
    TauCeti.wassersteinEDist 1 ((markovOp ifs p)^[n] ν) μ ≤
      (ifs.maxRatio : ℝ≥0∞) ^ n * TauCeti.wassersteinEDist 1 ν μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : IsProbabilityMeasure ((markovOp ifs p)^[n] ν) :=
      isProbabilityMeasure_iterate_markovOp ifs hp0 hp1 ν n
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    calc TauCeti.wassersteinEDist 1 (markovOp ifs p ((markovOp ifs p)^[n] ν)) μ
        = TauCeti.wassersteinEDist 1 (markovOp ifs p ((markovOp ifs p)^[n] ν))
            (markovOp ifs p μ) := by rw [hμ]
      _ ≤ (ifs.maxRatio : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ((markovOp ifs p)^[n] ν) μ :=
          wassersteinEDist_one_markovOp_le_maxRatio ifs hp0 hp1 _ μ
      _ ≤ (ifs.maxRatio : ℝ≥0∞) * ((ifs.maxRatio : ℝ≥0∞) ^ n * TauCeti.wassersteinEDist 1 ν μ) :=
          mul_le_mul_of_nonneg_left ih zero_le

/-- For $\nu$ with finite first moment on a second-countable complete metric space,
$W_1(M_p^n \nu, \mu) \to 0$ as $n \to \infty$. -/
theorem tendsto_wassersteinEDist_one_iterate_markovOp [CompleteSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ifs : ContractionIFS ι X) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ν : Measure X) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) :
    Tendsto (fun n ↦ TauCeti.wassersteinEDist 1 ((markovOp ifs p)^[n] ν)
      (invariantMeasure ifs p)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (invariantMeasure ifs p) :=
    isProbabilityMeasure_invariantMeasure ifs hp0 hp1
  have hfin : TauCeti.wassersteinEDist 1 ν (invariantMeasure ifs p) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hν).mp (hasFiniteMoment_invariantMeasure ifs hp0 hp1)
  have hzero : Tendsto (fun n ↦ (ifs.maxRatio : ℝ≥0∞) ^ n *
      TauCeti.wassersteinEDist 1 ν (invariantMeasure ifs p)) atTop (𝓝 0) := by
    simpa [zero_mul] using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.coe_lt_one_iff.mpr ifs.maxRatio_lt_one)) (Or.inr hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero (fun _ ↦ bot_le)
    fun n ↦ wassersteinEDist_one_iterate_markovOp_le ifs hp0 hp1 ν (invariantMeasure ifs p)
      (markovOp_invariantMeasure ifs hp0 hp1) n

end MarkovOperatorAndWasserstein

end PaperLib.Dynamics.ContractionIFS
