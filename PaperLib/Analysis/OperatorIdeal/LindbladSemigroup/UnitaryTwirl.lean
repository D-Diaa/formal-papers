/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive
public import PaperLib.MeasureTheory.Group.ProbabilityConvolution
public import Mathlib.MeasureTheory.Measure.DiracProba

import PaperLib.Analysis.OperatorIdeal.BipartiteTrace
import PaperLib.MeasureTheory.Integral.StronglyBorel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Strongly Continuous Unitary Twirling Channels on Trace-Class Operators

This module constructs unitary twirling superoperators on the trace-class endomorphism Banach
space `PaperLib.OperatorIdeal.TraceClassEnd H` over an arbitrary complete complex Hilbert space `H`
for families of unitaries `U : G → H →L[ℂ] H` that are only strongly continuous (`g ↦ U g x`
continuous for every `x : H`), without requiring operator-norm continuity or finite dimensionality
of `H`.

## Main declarations

- `PaperLib.OperatorIdeal.exists_finset_sum_traceClassRankOne_norm_sub_lt`: trace-norm approximation
  of trace-class operators by finite positive linear combinations of rank-one operators.
- `PaperLib.OperatorIdeal.norm_apply_of_mem_unitary`,
  `PaperLib.OperatorIdeal.norm_le_one_of_mem_unitary`,
  `PaperLib.OperatorIdeal.norm_unitaryConjCLM_le`,
  `PaperLib.OperatorIdeal.norm_unitaryConjCLM_apply_le_of_mem_unitary`,
  `PaperLib.OperatorIdeal.continuous_unitaryConjCLM_apply`,
  `PaperLib.OperatorIdeal.stronglyMeasurable_unitaryConjCLM_apply`,
  `PaperLib.OperatorIdeal.integrable_unitaryConjCLM_apply`,
  `PaperLib.OperatorIdeal.integrable_unitaryConjCLM_apply_of_mem_unitary`: unitary norm bounds and
  strong-to-trace-norm continuity, strong measurability, and Bochner integrability of
  `g ↦ unitaryConjCLM (U g) ρ`.
- `PaperLib.OperatorIdeal.unitaryTwirlCLM`, `PaperLib.OperatorIdeal.unitaryTwirlCLM_def`,
  `PaperLib.OperatorIdeal.unitaryTwirlCLM_apply`,
  `PaperLib.OperatorIdeal.norm_unitaryTwirlCLM_le_one`,
  `PaperLib.OperatorIdeal.isTracePreserving_unitaryTwirlCLM`,
  `PaperLib.OperatorIdeal.isTraceClassCP_unitaryTwirlCLM`,
  `PaperLib.OperatorIdeal.isTraceClassCPTP_unitaryTwirlCLM`,
  `PaperLib.OperatorIdeal.isDensityState_unitaryTwirlCLM`: the Bochner unitary twirling channel,
  its contraction norm bound, complete positivity, trace preservation, and state preservation.
- `PaperLib.OperatorIdeal.unitaryTwirlCLM_diracProba`,
  `PaperLib.OperatorIdeal.unitaryTwirlCLM_twoPointProba`,
  `PaperLib.OperatorIdeal.traceClassTraceCLM_mulLeft_unitaryTwirlCLM`,
  `PaperLib.OperatorIdeal.inner_toContinuousLinearMap_unitaryTwirlCLM_rankOne`: specialization to
  Dirac and symmetric two-point measures, observable expectation commutation, and diagonal overlaps.
- `PaperLib.OperatorIdeal.unitaryTwirlCLM_mconv_left_of_mul`,
  `PaperLib.OperatorIdeal.unitaryTwirlCLM_addConv_left`,
  `PaperLib.OperatorIdeal.unitaryTwirlCLM_mconv_left`,
  `PaperLib.OperatorIdeal.unitaryTwirlCLM_mconv_right_of_mul`,
  `PaperLib.OperatorIdeal.unitaryTwirlCLM_addConv_right`,
  `PaperLib.OperatorIdeal.unitaryTwirlCLM_mconv_right`: left and right convolution composition laws
  for multiplicative and additive probability measures.

## References

* O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics*, Vol. 2,
  2nd ed., Springer, 1997, `doi:10.1007/978-3-662-03444-6`.
* B. Simon, *Trace Ideals and Their Applications*, 2nd ed., AMS, 2005, `doi:10.1090/surv/120`.
* G. Lindblad, "On the generators of quantum dynamical semigroups", *Commun. Math. Phys.* **48**
  (1976), 119–130, `doi:10.1007/BF01608499`.
* V. Gorini, A. Kossakowski, and E. C. G. Sudarshan, "Completely positive dynamical semigroups of
  N-level systems", *J. Math. Phys.* **17** (1976), 821–825, `doi:10.1063/1.522979`.
* E. B. Davies, "Quantum dynamical semigroups and the neutron diffusion equation", *Rep. Math.
  Phys.* **11** (1977), 169–188, `doi:10.1016/0034-4877(77)90059-3`.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

open Filter Finset InnerProductSpace MeasureTheory Set TauCeti TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.OperatorIdeal

universe u v

/-! ### Finite-Rank Trace-Norm Approximation -/

section RankOneAndApprox

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every trace-class operator `ρ` can be approximated arbitrarily closely in trace norm by a
finite positive real linear combination of rank-one trace-class operators. -/
theorem exists_finset_sum_traceClassRankOne_norm_sub_lt (ρ : TraceClassEnd H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (v u : Fin k → H) (σ : Fin k → ℝ),
      (∀ i, 0 < σ i) ∧
      ‖ρ - ∑ i, (σ i : ℂ) • traceClassRankOne (v i) (u i)‖ < ε := by
  set T : H →L[ℂ] H := ρ.toContinuousLinearMap
  have hfin : T.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using ρ.mem_finiteSubmodule
  have hTc : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hT_sum, hsing⟩ :=
    hTc.exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
      simpa only [hsing] using NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hfin)
  obtain ⟨s, hs⟩ :=
    (hσ_sum.hasSum.eventually (lt_mem_nhds (sub_lt_self (∑' i, σ i) hε))).exists
  let R : TraceClassEnd H :=
    ∑ i ∈ s, (σ i : ℂ) • traceClassRankOne (f i) (e i)
  have hR_clm : R.toContinuousLinearMap = ∑ i ∈ s, (σ i : ℂ) • rankOne ℂ (f i) (e i) := by
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hT_sub_hasSum :
      HasSum (fun i : {i : ι // i ∉ s} ↦ (σ i.1 : ℂ) • rankOne ℂ (f i.1) (e i.1))
        (ρ - R).toContinuousLinearMap := by
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub, hR_clm]
    exact (s.hasSum_iff_compl).1 hT_sum
  have hnucl_le :
      (ρ - R).toContinuousLinearMap.nuclearENorm ≤
        ∑' i : {i : ι // i ∉ s}, ENNReal.ofReal (σ i.1) := by
    refine (ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum hT_sub_hasSum).trans_eq ?_
    refine tsum_congr fun i ↦ ?_
    rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne,
      ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, hf.1 i.1, he.1 i.1, ENNReal.ofReal_one,
      mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg (hσ₀ i.1)]
  have htail_eq : (∑' i : {i : ι // i ∉ s}, σ i.1) = (∑' i, σ i) - ∑ i ∈ s, σ i := by
    have hadd := hσ_sum.sum_add_tsum_subtype_compl s
    linarith
  have hnucl_real :
      (ρ - R).toContinuousLinearMap.nuclearENorm ≤
        ENNReal.ofReal (∑' i : {i : ι // i ∉ s}, σ i.1) := by
    refine hnucl_le.trans_eq ?_
    exact (ENNReal.ofReal_tsum_of_nonneg (fun i : {i : ι // i ∉ s} ↦ hσ₀ i.1)
      (hσ_sum.subtype _)).symm
  have hnorm_lt : ‖ρ - R‖ < ε := by
    rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    have hle : (ρ - R).toContinuousLinearMap.nuclearENorm.toReal ≤ ∑' i : {i : ι // i ∉ s}, σ i.1 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnucl_real).trans_eq
        (ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ hσ₀ i.1))
    linarith [hle, htail_eq, hs]
  let eqv : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, fun k ↦ f (eqv.symm k).1, fun k ↦ e (eqv.symm k).1, fun k ↦ σ (eqv.symm k).1,
    fun k ↦ hσ_pos (eqv.symm k).1, ?_⟩
  have hsum_eq :
      (∑ k : Fin s.card,
        (σ (eqv.symm k).1 : ℂ) •
          traceClassRankOne (f (eqv.symm k).1) (e (eqv.symm k).1)) = R := by
    rw [Fintype.sum_equiv eqv.symm _
      (fun i : s ↦ (σ i.1 : ℂ) • traceClassRankOne (f i.1) (e i.1))
        (fun _ ↦ rfl)]
    exact Finset.sum_coe_sort s fun i ↦ (σ i : ℂ) • traceClassRankOne (f i)
      (e i)
  rwa [hsum_eq]

end RankOneAndApprox

/-! ### Unitary Norm Bounds and Strong-to-Trace-Norm Continuity -/

section UnitaryBoundsAndContinuity

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every unitary bounded operator `U ∈ unitary (H →L[ℂ] H)` is an isometry on `H`. -/
theorem norm_apply_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (x : H) :
    ‖U x‖ = ‖x‖ := by
  have hleft : ContinuousLinearMap.adjoint U ∘L U = 1 := (Unitary.mem_iff.1 hU).1
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hin : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, hleft,
        one_apply_eq_self]
    have hre : RCLike.re ⟪U x, U x⟫_ℂ = RCLike.re ⟪x, x⟫_ℂ := congrArg RCLike.re hin
    simpa only [inner_self_eq_norm_sq] using hre
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- Every unitary bounded operator `U ∈ unitary (H →L[ℂ] H)` has operator norm at most `1`. -/
theorem norm_le_one_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 :=
  U.opNorm_le_bound zero_le_one fun x ↦
    (norm_apply_of_mem_unitary hU x).le.trans_eq (one_mul ‖x‖).symm

/-- Superoperator norm bound `‖unitaryConjCLM U‖ ≤ ‖U‖ ^ 2` for every `U : H →L[ℂ] H`. -/
theorem norm_unitaryConjCLM_le (U : H →L[ℂ] H) : ‖unitaryConjCLM U‖ ≤
    ‖U‖ ^ 2 := by
  rw [unitaryConjCLM_def]
  exact (norm_sandwichCLM_le U (ContinuousLinearMap.adjoint U)).trans_eq <| by
    rw [ContinuousLinearMap.adjoint.norm_map, sq]

/-- Unitary conjugation by `U ∈ unitary (H →L[ℂ] H)` does not increase the trace norm. -/
theorem norm_unitaryConjCLM_apply_le_of_mem_unitary {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (ρ : TraceClassEnd H) :
    ‖unitaryConjCLM U ρ‖ ≤ ‖ρ‖ :=
  (norm_unitaryConjCLM_apply_of_mem_unitary hU ρ).le

private lemma traceClassRankOne_sub_traceClassRankOne (v₁ u₁ v₂ u₂ : H) :
    traceClassRankOne v₁ u₁ -
      traceClassRankOne v₂ u₂ =
      traceClassRankOne (v₁ - v₂) u₁ +
        traceClassRankOne v₂ (u₁ - u₂) := by
  apply TauCeti.OperatorGauge.Carrier.ext
  ext x
  simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    toContinuousLinearMap_traceClassRankOne, sub_apply,
    add_apply, rankOne_apply, inner_sub_left, smul_sub, sub_smul]
  abel

private lemma continuous_unitaryConjCLM_traceClassRankOne {G : Type u} [TopologicalSpace G]
    {U : G → H →L[ℂ] H} (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) (v u : H) :
    Continuous (fun g ↦ unitaryConjCLM (U g)
      (traceClassRankOne v u)) := by
  simp_rw [PaperLib.ContinuousLinearMap.unitaryConjCLM_traceClassRankOne]
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hv_cont : Continuous (fun g ↦ U g v - U g₀ v) := (hU_sc v).sub continuous_const
  have hu_cont : Continuous (fun g ↦ U g u - U g₀ u) := (hU_sc u).sub continuous_const
  have hv_tend : Tendsto (fun g ↦ ‖U g v - U g₀ v‖) (𝓝 g₀) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hv_cont.norm.tendsto g₀
  have hu_tend : Tendsto (fun g ↦ ‖U g u - U g₀ u‖) (𝓝 g₀) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hu_cont.norm.tendsto g₀
  have hu_bdd : ∀ᶠ g in 𝓝 g₀, ‖U g u‖ ≤ ‖U g₀ u‖ + 1 := by
    filter_upwards [hu_tend (gt_mem_nhds one_pos)] with g hg
    change ‖U g u - U g₀ u‖ < 1 at hg
    calc ‖U g u‖ = ‖(U g u - U g₀ u) + U g₀ u‖ := by congr 1; abel
      _ ≤ ‖U g u - U g₀ u‖ + ‖U g₀ u‖ := norm_add_le _ _
      _ ≤ ‖U g₀ u‖ + 1 := by linarith
  have hv_lt : ∀ᶠ g in 𝓝 g₀, ‖U g v - U g₀ v‖ * (‖U g₀ u‖ + 1) < ε / 2 := by
    have hpos : 0 < ε / (2 * (‖U g₀ u‖ + 1)) := by positivity
    filter_upwards [hv_tend (gt_mem_nhds hpos)] with g hg
    change ‖U g v - U g₀ v‖ < ε / (2 * (‖U g₀ u‖ + 1)) at hg
    have h1 : 0 < ‖U g₀ u‖ + 1 := by positivity
    rw [← div_div] at hg
    exact (lt_div_iff₀ h1).mp hg
  have hu_lt : ∀ᶠ g in 𝓝 g₀, ‖U g₀ v‖ * ‖U g u - U g₀ u‖ < ε / 2 := by
    have hpos : 0 < ε / (2 * (‖U g₀ v‖ + 1)) := by positivity
    filter_upwards [hu_tend (gt_mem_nhds hpos)] with g hg
    change ‖U g u - U g₀ u‖ < ε / (2 * (‖U g₀ v‖ + 1)) at hg
    have h1 : 0 ≤ ‖U g₀ v‖ := norm_nonneg _
    have h2 : ‖U g₀ v‖ * ‖U g u - U g₀ u‖ ≤ (‖U g₀ v‖ + 1) * ‖U g u - U g₀ u‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    have h3 : (‖U g₀ v‖ + 1) * ‖U g u - U g₀ u‖ < ε / 2 := by
      have hp : 0 < ‖U g₀ v‖ + 1 := by positivity
      rw [← div_div] at hg
      exact (lt_div_iff₀' hp).mp hg
    linarith
  filter_upwards [hu_bdd, hv_lt, hu_lt] with g hbdd hv hu
  rw [dist_eq_norm, traceClassRankOne_sub_traceClassRankOne]
  calc ‖traceClassRankOne (U g v - U g₀ v) (U g u) +
          traceClassRankOne (U g₀ v) (U g u - U g₀ u)‖
      ≤ ‖traceClassRankOne (U g v - U g₀ v) (U g u)‖ +
          ‖traceClassRankOne (U g₀ v) (U g u - U g₀ u)‖ := norm_add_le _ _
    _ = ‖U g v - U g₀ v‖ * ‖U g u‖ + ‖U g₀ v‖ * ‖U g u - U g₀ u‖ := by
        rw [norm_traceClassRankOne,
          norm_traceClassRankOne]
    _ ≤ ‖U g v - U g₀ v‖ * (‖U g₀ u‖ + 1) + ‖U g₀ v‖ * ‖U g u - U g₀ u‖ := by
        gcongr
    _ < ε / 2 + ε / 2 := add_lt_add hv hu
    _ = ε := add_halves ε

/-- **Strong-to-trace-norm continuity:** if `U : G → H →L[ℂ] H` is uniformly norm-bounded and
strongly continuous (`g ↦ U g x` continuous for every `x : H`), then `g ↦ U g ρ (U g)†` is
continuous in the trace-class norm for every `ρ : TraceClassEnd H`. -/
theorem continuous_unitaryConjCLM_apply {G : Type u} [TopologicalSpace G]
    {U : G → H →L[ℂ] H} (hU_bound : ∃ C : ℝ, ∀ g, ‖U g‖ ≤ C)
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) (ρ : TraceClassEnd H) :
    Continuous (fun g ↦ unitaryConjCLM (U g) ρ) := by
  obtain ⟨C, hC⟩ := hU_bound
  let M : ℝ := (max C 0) ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound (g : G) : ‖unitaryConjCLM (U g)‖ ≤ M := by
    have hU_nonneg : 0 ≤ ‖U g‖ := norm_nonneg _
    have hUg_le : ‖U g‖ ≤ max C 0 := (hC g).trans (le_max_left C 0)
    calc ‖unitaryConjCLM (U g)‖ ≤ ‖U g‖ ^ 2 := norm_unitaryConjCLM_le (U g)
      _ ≤ (max C 0) ^ 2 := sq_le_sq' (by linarith) hUg_le
      _ ≤ M := le_add_of_nonneg_right zero_le_one
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, v, u, σ, _, hρ_approx⟩ :=
    exists_finset_sum_traceClassRankOne_norm_sub_lt ρ (ε := ε / (3 * M)) (by positivity)
  let R : TraceClassEnd H :=
    ∑ i : Fin k, (σ i : ℂ) • traceClassRankOne (v i) (u i)
  have hR_cont : Continuous (fun g ↦ unitaryConjCLM (U g) R) := by
    have hfun : (fun g ↦ unitaryConjCLM (U g) R) =
        fun g ↦ ∑ i : Fin k, (σ i : ℂ) •
          unitaryConjCLM (U g)
            (traceClassRankOne (v i) (u i)) := by
      ext1 g
      simp only [R, map_sum, map_smul]
    rw [hfun]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_unitaryConjCLM_traceClassRankOne hU_sc (v i) (u i)).const_smul (σ i : ℂ)
  have hR_nhds : ∀ᶠ g in 𝓝 g₀,
      dist (unitaryConjCLM (U g) R)
        (unitaryConjCLM (U g₀) R) < ε / 3 :=
    Metric.tendsto_nhds.1 hR_cont.continuousAt (ε / 3) (by positivity)
  filter_upwards [hR_nhds] with g hg
  rw [dist_eq_norm] at hg ⊢
  have hsplit :
      unitaryConjCLM (U g) ρ -
        unitaryConjCLM (U g₀) ρ =
        unitaryConjCLM (U g) (ρ - R) +
          (unitaryConjCLM (U g) R -
            unitaryConjCLM (U g₀) R) +
          unitaryConjCLM (U g₀) (R - ρ) := by
    simp only [map_sub]
    abel
  have h1 : ‖unitaryConjCLM (U g) (ρ - R)‖ < ε / 3 := by
    have hle := (unitaryConjCLM (U g)).le_opNorm (ρ - R)
    calc ‖unitaryConjCLM (U g) (ρ - R)‖
        ≤ ‖unitaryConjCLM (U g)‖ * ‖ρ - R‖ := hle
      _ ≤ M * ‖ρ - R‖ := mul_le_mul_of_nonneg_right (hM_bound g) (norm_nonneg _)
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hρ_approx hM_pos
      _ = ε / 3 := by field_simp
  have h2 : ‖unitaryConjCLM (U g₀) (R - ρ)‖ < ε / 3 := by
    have hle := (unitaryConjCLM (U g₀)).le_opNorm (R - ρ)
    have hRρ : ‖R - ρ‖ = ‖ρ - R‖ := norm_sub_rev R ρ
    calc ‖unitaryConjCLM (U g₀) (R - ρ)‖
        ≤ ‖unitaryConjCLM (U g₀)‖ * ‖R - ρ‖ := hle
      _ ≤ M * ‖ρ - R‖ := by
          rw [hRρ]
          exact mul_le_mul_of_nonneg_right (hM_bound g₀) (norm_nonneg _)
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hρ_approx hM_pos
      _ = ε / 3 := by field_simp
  rw [hsplit]
  calc ‖unitaryConjCLM (U g) (ρ - R) +
          (unitaryConjCLM (U g) R -
            unitaryConjCLM (U g₀) R) +
          unitaryConjCLM (U g₀) (R - ρ)‖
      ≤ ‖unitaryConjCLM (U g) (ρ - R) +
            (unitaryConjCLM (U g) R -
              unitaryConjCLM (U g₀) R)‖ +
          ‖unitaryConjCLM (U g₀) (R - ρ)‖ := norm_add_le _ _
    _ ≤ (‖unitaryConjCLM (U g) (ρ - R)‖ +
            ‖unitaryConjCLM (U g) R -
              unitaryConjCLM (U g₀) R‖) +
          ‖unitaryConjCLM (U g₀) (R - ρ)‖ := by
        gcongr
        exact norm_add_le _ _
    _ < (ε / 3 + ε / 3) + ε / 3 := by linarith
    _ = ε := by ring

/-- Strong measurability of `g ↦ unitaryConjCLM (U g) ρ` for uniformly norm-bounded,
strongly continuous families `U` on a separable space with open sets measurable. -/
theorem stronglyMeasurable_unitaryConjCLM_apply {G : Type u} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [SeparableSpace G]
    {U : G → H →L[ℂ] H} (hU_bound : ∃ C : ℝ, ∀ g, ‖U g‖ ≤ C)
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) (ρ : TraceClassEnd H) :
    StronglyMeasurable (fun g ↦ unitaryConjCLM (U g) ρ) :=
  (continuous_unitaryConjCLM_apply hU_bound hU_sc ρ).stronglyMeasurable_of_separableSpace

/-- Bochner integrability of `g ↦ unitaryConjCLM (U g) ρ` against any probability
measure `μ` when `U` is uniformly norm-bounded and strongly continuous. -/
theorem integrable_unitaryConjCLM_apply {G : Type u} [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [SeparableSpace G] (μ : MeasureTheory.ProbabilityMeasure G)
    {U : G → H →L[ℂ] H} (hU_bound : ∃ C : ℝ, ∀ g, ‖U g‖ ≤ C)
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) (ρ : TraceClassEnd H) :
    Integrable (fun g ↦ unitaryConjCLM (U g) ρ) (μ : Measure G) := by
  obtain ⟨C, hC⟩ := hU_bound
  refine Integrable.of_bound
    (stronglyMeasurable_unitaryConjCLM_apply ⟨C, hC⟩ hU_sc ρ).aestronglyMeasurable
    ((max C 0) ^ 2 * ‖ρ‖) (Filter.Eventually.of_forall fun g ↦ ?_)
  have hUg_le : ‖U g‖ ≤ max C 0 := (hC g).trans (le_max_left C 0)
  have hU_nonneg : 0 ≤ ‖U g‖ := norm_nonneg _
  calc ‖unitaryConjCLM (U g) ρ‖
      ≤ ‖unitaryConjCLM (U g)‖ * ‖ρ‖ :=
        (unitaryConjCLM (U g)).le_opNorm ρ
    _ ≤ ‖U g‖ ^ 2 * ‖ρ‖ :=
        mul_le_mul_of_nonneg_right (norm_unitaryConjCLM_le (U g)) (norm_nonneg ρ)
    _ ≤ (max C 0) ^ 2 * ‖ρ‖ :=
        mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hUg_le) (norm_nonneg ρ)

/-- Specialization of `integrable_unitaryConjCLM_apply` to unitary families `U`. -/
theorem integrable_unitaryConjCLM_apply_of_mem_unitary {G : Type u} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [SeparableSpace G]
    (μ : MeasureTheory.ProbabilityMeasure G) {U : G → H →L[ℂ] H}
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x))
    (ρ : TraceClassEnd H) :
    Integrable (fun g ↦ unitaryConjCLM (U g) ρ) (μ : Measure G) :=
  integrable_unitaryConjCLM_apply μ ⟨1, fun g ↦ norm_le_one_of_mem_unitary (hU g)⟩ hU_sc ρ

end UnitaryBoundsAndContinuity

/-! ### Unitary Twirling Channel, Complete Positivity, and Evaluations -/

section UnitaryTwirlChannel

variable {G : Type u} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [SeparableSpace G]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unitary twirling channel:** given a probability measure `μ` on `G` and a strongly continuous
family of unitaries `U : G → H →L[ℂ] H`, `unitaryTwirlCLM μ U hU hU_sc` maps `ρ` to the Bochner
integral `∫ g,
  unitaryConjCLM (U g) ρ ∂(μ : Measure G)` in `TraceClassEnd H`. -/
def unitaryTwirlCLM (μ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    TraceClassEnd H →L[ℂ] TraceClassEnd H :=
  LinearMap.mkContinuous
    { toFun := fun ρ ↦ ∫ g, unitaryConjCLM (U g) ρ ∂(μ : Measure G)
      map_add' := fun ρ₁ ρ₂ ↦ by
        simp_rw [map_add]
        exact integral_add
          (integrable_unitaryConjCLM_apply_of_mem_unitary μ hU hU_sc ρ₁)
          (integrable_unitaryConjCLM_apply_of_mem_unitary μ hU hU_sc ρ₂)
      map_smul' := fun c ρ ↦ by
        simp_rw [map_smul]
        exact integral_smul c (fun g ↦ unitaryConjCLM (U g) ρ) }
    1
    fun ρ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ g, unitaryConjCLM (U g) ρ ∂(μ : Measure G)‖
          ≤ ∫ g, ‖unitaryConjCLM (U g) ρ‖ ∂(μ : Measure G) :=
            norm_integral_le_integral_norm _
        _ = ∫ _ : G, ‖ρ‖ ∂(μ : Measure G) :=
            integral_congr_ae (Filter.Eventually.of_forall fun g ↦
              norm_unitaryConjCLM_apply_of_mem_unitary (hU g) ρ)
        _ = 1 * ‖ρ‖ := by
            simp [integral_const, smul_eq_mul]

/-- Definitional pointwise characterization of `OperatorIdeal.unitaryTwirlCLM`. -/
theorem unitaryTwirlCLM_def (μ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    ∀ ρ : TraceClassEnd H,
      unitaryTwirlCLM μ U hU hU_sc ρ =
        ∫ g, unitaryConjCLM (U g) ρ ∂(μ : Measure G) :=
  fun _ ↦ rfl

/-- Evaluation of `OperatorIdeal.unitaryTwirlCLM` as a Bochner integral over `(μ : Measure G)`. -/
@[grind =]
theorem unitaryTwirlCLM_apply (μ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x))
    (ρ : TraceClassEnd H) :
    unitaryTwirlCLM μ U hU hU_sc ρ =
      ∫ g, unitaryConjCLM (U g) ρ ∂(μ : Measure G) := (rfl)

/-- Every unitary twirling superoperator is a contraction: `‖unitaryTwirlCLM μ U hU hU_sc‖ ≤ 1`. -/
theorem norm_unitaryTwirlCLM_le_one (μ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    ‖unitaryTwirlCLM μ U hU hU_sc‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every unitary twirling superoperator is trace-preserving. -/
theorem isTracePreserving_unitaryTwirlCLM (μ : MeasureTheory.ProbabilityMeasure G)
    {U : G → H →L[ℂ] H} (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H))
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    IsTracePreserving (unitaryTwirlCLM μ U hU hU_sc) := by
  rw [isTracePreserving_iff]
  intro ρ
  rw [unitaryTwirlCLM_apply]
  have hcomm := ((TauCeti.traceClassTraceCLM ℂ H).restrictScalars ℝ).integral_comp_comm
    (integrable_unitaryConjCLM_apply_of_mem_unitary μ hU hU_sc ρ)
  simp only [ContinuousLinearMap.coe_restrictScalars'] at hcomm
  rw [← hcomm]
  have hcongr :
      (∫ g, TauCeti.traceClassTraceCLM ℂ H (unitaryConjCLM (U g) ρ) ∂(μ : Measure G)) =
        ∫ _ : G, TauCeti.traceClassTraceCLM ℂ H ρ ∂(μ : Measure G) :=
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦
      traceClassTraceCLM_unitaryConjCLM_of_mem_unitary (hU g) ρ)
  simpa [integral_const] using hcongr

/-- Every unitary twirling superoperator is completely positive on `TraceClassEnd H`. -/
theorem isTraceClassCP_unitaryTwirlCLM (μ : MeasureTheory.ProbabilityMeasure G)
    {U : G → H →L[ℂ] H} (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H))
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    IsTraceClassCP (unitaryTwirlCLM μ U hU hU_sc) := by
  rw [isTraceClassCP_iff]
  intro k M hM
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro B
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  let clmL : TraceClassEnd H →L[ℝ] (H →L[ℂ] H) :=
    (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).restrictScalars ℝ
  have hf_int (i j : Fin k) :
      Integrable (fun g ↦ unitaryConjCLM (U g) (M i j)) (μ : Measure G) :=
    integrable_unitaryConjCLM_apply_of_mem_unitary μ hU hU_sc (M i j)
  have hentry_int (i j : Fin k) :
      Integrable (fun g ↦ (unitaryConjCLM (U g) (M i j)).toContinuousLinearMap)
        (μ : Measure G) := by
    simpa [clmL] using clmL.integrable_comp (hf_int i j)
  have heval (i j : Fin k) :
      (unitaryTwirlCLM μ U hU hU_sc (M i j)).toContinuousLinearMap =
        ∫ g, (unitaryConjCLM (U g)
          (M i j)).toContinuousLinearMap ∂(μ : Measure G) := by
    rw [unitaryTwirlCLM_apply]
    simpa [clmL] using (clmL.integral_comp_comm (hf_int i j)).symm
  have hterm_int (i j : Fin k) :
      Integrable
        (fun g ↦ star (B i) * (unitaryConjCLM (U g) (M i j)).toContinuousLinearMap * B j)
        (μ : Measure G) :=
    (ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (star (B i)) (B j)).integrable_comp
      (hentry_int i j)
  have hrow_int (i : Fin k) :
      Integrable
        (fun g ↦ ∑ j, star (B i) *
          (unitaryConjCLM (U g) (M i j)).toContinuousLinearMap * B j)
        (μ : Measure G) :=
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  let q : G → H →L[ℂ] H := fun g ↦
    ∑ i, ∑ j, star (B i) * (unitaryConjCLM (U g) (M i j)).toContinuousLinearMap * B j
  have hq_int : Integrable q (μ : Measure G) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hrow_int i
  have hsum_int :
      (∑ i, ∑ j, star (B i) *
          ((M.map ⇑(unitaryTwirlCLM μ U hU hU_sc)).map
            TauCeti.OperatorGauge.Carrier.toContinuousLinearMap i j) * B j) =
        ∫ g, q g ∂(μ : Measure G) := by
    simp only [CStarMatrix.map_apply, heval]
    have hmul_comm (i j : Fin k) :
        star (B i) *
            (∫ g, (unitaryConjCLM (U g)
              (M i j)).toContinuousLinearMap ∂(μ : Measure G)) *
            B j =
          ∫ g, star (B i) *
            (unitaryConjCLM (U g) (M i j)).toContinuousLinearMap * B j
            ∂(μ : Measure G) := by
      let L := ContinuousLinearMap.mulLeftRight ℝ (H →L[ℂ] H) (star (B i)) (B j)
      simpa [L] using (L.integral_comp_comm (hentry_int i j)).symm
    have hrow (i : Fin k) :
        (∑ j, ∫ g, star (B i) *
            (unitaryConjCLM (U g) (M i j)).toContinuousLinearMap * B j
            ∂(μ : Measure G)) =
          ∫ g, ∑ j, star (B i) *
            (unitaryConjCLM (U g) (M i j)).toContinuousLinearMap * B j
            ∂(μ : Measure G) :=
      (integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j).symm
    simp_rw [hmul_comm, hrow]
    exact (integral_finsetSum Finset.univ fun i _ ↦ hrow_int i).symm
  rw [hsum_int]
  have hqx_int : Integrable (fun g ↦ q g x) (μ : Measure G) :=
    ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).integrable_comp hq_int
  let psi : H →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ x).restrictScalars ℝ)
  have hpsi : ∀ y : H, psi y = ⟪y, x⟫_ℂ := fun y ↦ by simp [psi, inner_conj_symm]
  have happly : (∫ g, q g ∂(μ : Measure G)) x = ∫ g, q g x ∂(μ : Measure G) :=
    (((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).integral_comp_comm hq_int).symm
  have hinner : ⟪∫ g, q g x ∂(μ : Measure G), x⟫_ℂ = ∫ g, ⟪q g x, x⟫_ℂ ∂(μ : Measure G) := by
    simpa only [hpsi] using (psi.integral_comp_comm hqx_int).symm
  rw [happly, hinner]
  have hpoint (g : G) :
      (RCLike.re ⟪q g x, x⟫_ℂ : ℂ) = ⟪q g x, x⟫_ℂ ∧ 0 ≤ RCLike.re ⟪q g x, x⟫_ℂ :=
    (ContinuousLinearMap.isPositive_iff_complex (q g)).1
      (ContinuousLinearMap.nonneg_iff_isPositive.1
        ((CStarMatrix.nonneg_iff_forall_sum_nonneg.1
          (isTraceClassCP_iff.1 (isTraceClassCP_unitaryConjCLM (U g)) k M hM))
          B)) x
  have him_int : Integrable (fun g ↦ ⟪q g x, x⟫_ℂ) (μ : Measure G) := by
    simpa only [hpsi] using psi.integrable_comp hqx_int
  have hre_comm :
      RCLike.re (∫ g, ⟪q g x, x⟫_ℂ ∂(μ : Measure G)) =
        ∫ g, RCLike.re ⟪q g x, x⟫_ℂ ∂(μ : Measure G) := by
    simpa only [RCLike.reCLM_apply] using (RCLike.reCLM.integral_comp_comm him_int).symm
  refine ⟨?_, ?_⟩
  · rw [hre_comm]
    have hcoe :
        ((∫ g, RCLike.re ⟪q g x, x⟫_ℂ ∂(μ : Measure G) : ℝ) : ℂ) =
          ∫ g, (RCLike.re ⟪q g x, x⟫_ℂ : ℂ) ∂(μ : Measure G) := by
      simpa only [Complex.ofRealCLM_apply, RCLike.reCLM_apply] using
        (Complex.ofRealCLM.integral_comp_comm (RCLike.reCLM.integrable_comp him_int)).symm
    exact hcoe.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ (hpoint g).1))
  · rw [hre_comm]
    exact integral_nonneg fun g ↦ (hpoint g).2

/-- Every unitary twirling superoperator is completely positive and trace-preserving (CPTP). -/
theorem isTraceClassCPTP_unitaryTwirlCLM (μ : MeasureTheory.ProbabilityMeasure G)
    {U : G → H →L[ℂ] H} (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H))
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    IsTraceClassCPTP (unitaryTwirlCLM μ U hU hU_sc) :=
  isTraceClassCPTP_iff.2
    ⟨isTraceClassCP_unitaryTwirlCLM μ hU hU_sc, isTracePreserving_unitaryTwirlCLM μ hU hU_sc⟩

/-- Every unitary twirling superoperator maps density states to density states. -/
theorem isDensityState_unitaryTwirlCLM (μ : MeasureTheory.ProbabilityMeasure G)
    {U : G → H →L[ℂ] H} (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H))
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) {ρ : TraceClassEnd H}
    (hρ : IsDensityState ρ) :
    IsDensityState (unitaryTwirlCLM μ U hU hU_sc ρ) :=
  (isTraceClassCPTP_unitaryTwirlCLM μ hU hU_sc).map_isDensityState hρ

/-- Twirling against a Dirac probability measure reduces to single unitary conjugation. -/
@[simp]
theorem unitaryTwirlCLM_diracProba (g : G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    unitaryTwirlCLM (MeasureTheory.diracProba g) U hU hU_sc =
      unitaryConjCLM (U g) := by
  ext1 ρ
  rw [unitaryTwirlCLM_apply]
  change ∫ y, unitaryConjCLM (U y) ρ ∂(Measure.dirac g) = _
  exact integral_dirac' _ g
    (stronglyMeasurable_unitaryConjCLM_apply ⟨1, fun y ↦ norm_le_one_of_mem_unitary (hU y)⟩ hU_sc ρ)

/-- Twirling against a symmetric two-point measure equals the symmetric midpoint average of the two
unitary conjugations. -/
theorem unitaryTwirlCLM_twoPointProba (g₁ g₂ : G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) :
    unitaryTwirlCLM (MeasureTheory.ProbabilityMeasure.twoPointProba g₁ g₂) U hU hU_sc =
      (1 / 2 : ℝ) • unitaryConjCLM (U g₁) +
        (1 / 2 : ℝ) • unitaryConjCLM (U g₂) := by
  ext1 ρ
  rw [unitaryTwirlCLM_apply, add_apply, smul_apply, smul_apply]
  exact MeasureTheory.ProbabilityMeasure.integral_twoPointProba' g₁ g₂
    (stronglyMeasurable_unitaryConjCLM_apply ⟨1, fun y ↦ norm_le_one_of_mem_unitary (hU y)⟩ hU_sc ρ)

/-- Expected value of a bounded observable `A : H →L[ℂ] H` against a twirled state equals the
integral of the conjugated expectation values. -/
theorem traceClassTraceCLM_mulLeft_unitaryTwirlCLM (μ : MeasureTheory.ProbabilityMeasure G)
    (U : G → H →L[ℂ] H) (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H))
    (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x)) (A : H →L[ℂ] H)
    (ρ : TraceClassEnd H) :
    TauCeti.traceClassTraceCLM ℂ H (mulLeftCLM A (unitaryTwirlCLM μ U hU hU_sc ρ)) =
      ∫ g, TauCeti.traceClassTraceCLM ℂ H
        (mulLeftCLM A (unitaryConjCLM (U g) ρ)) ∂(μ : Measure G) := by
  rw [unitaryTwirlCLM_apply]
  let L : TraceClassEnd H →L[ℝ] ℂ :=
    ((TauCeti.traceClassTraceCLM ℂ H).comp (mulLeftCLM A)).restrictScalars ℝ
  simpa [L] using
    (L.integral_comp_comm (integrable_unitaryConjCLM_apply_of_mem_unitary μ hU hU_sc ρ)).symm

/-- Matrix element `⟨x, Φ(|ψ⟩⟨ψ|) x⟩` of a unitary twirl applied to a pure rank-one operator
`|ψ⟩⟨ψ|` equals the average squared overlap `∫ g, |⟨x, U(g) ψ⟩|² dμ(g)`. -/
theorem inner_toContinuousLinearMap_unitaryTwirlCLM_rankOne
    (μ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x))
    (x ψ : H) :
    ⟪x, (unitaryTwirlCLM μ U hU hU_sc (traceClassRankOne ψ ψ)).toContinuousLinearMap x⟫_ℂ =
      ∫ g, ((‖⟪x, U g ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂(μ : Measure G) := by
  rw [unitaryTwirlCLM_apply]
  let L : TraceClassEnd H →L[ℝ] ℂ :=
    ((innerSL ℂ x).restrictScalars ℝ).comp
      (((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).comp
        ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).restrictScalars ℝ))
  have hcomm :=
    (L.integral_comp_comm
      (integrable_unitaryConjCLM_apply_of_mem_unitary μ hU hU_sc
        (traceClassRankOne ψ ψ))).symm
  have hL (ρ' : TraceClassEnd H) : ⟪x, ρ'.toContinuousLinearMap x⟫_ℂ =
    L ρ' := by
    simp [L]
  rw [hL, hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [← hL, PaperLib.ContinuousLinearMap.unitaryConjCLM_traceClassRankOne,
    toContinuousLinearMap_traceClassRankOne,
    rankOne_apply, inner_smul_right, ← inner_conj_symm ((U g) ψ) x, RCLike.conj_mul]
  norm_cast

end UnitaryTwirlChannel

/-! ### Semigroup and Convolution Composition Laws -/

section ConvolutionLaws

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma unitaryConjCLM_comp (A B : H →L[ℂ] H) :
    unitaryConjCLM (A ∘L B) =
      (unitaryConjCLM A).comp (unitaryConjCLM B) := by
  rw [unitaryConjCLM_def, unitaryConjCLM_def,
    unitaryConjCLM_def,
    sandwichCLM_comp, ContinuousLinearMap.adjoint_comp]

section LeftConvolution

variable {G : Type u} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [SeparableSpace G]

/-- Left-action additive convolution composition law: if `U (g₁ + g₂) = U g₁ ∘L U g₂`, then
twirling by `μ₁.addConv μ₂` equals `(unitaryTwirlCLM μ₁ U ...) ∘L (unitaryTwirlCLM μ₂ U ...)`. -/
theorem unitaryTwirlCLM_addConv_left [Add G] [MeasurableAdd₂ G]
    (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x))
    (hU_add : ∀ g₁ g₂ : G, U (g₁ + g₂) = U g₁ ∘L U g₂) :
    unitaryTwirlCLM (μ₁.addConv μ₂) U hU hU_sc =
      (unitaryTwirlCLM μ₁ U hU hU_sc).comp (unitaryTwirlCLM μ₂ U hU hU_sc) := by
  ext1 ρ
  rw [unitaryTwirlCLM_apply, ContinuousLinearMap.comp_apply, unitaryTwirlCLM_apply,
    unitaryTwirlCLM_apply]
  rw [MeasureTheory.ProbabilityMeasure.integral_addConv μ₁ μ₂
    (integrable_unitaryConjCLM_apply_of_mem_unitary (μ₁.addConv μ₂) hU hU_sc ρ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g₁ ↦ ?_)
  dsimp only
  have hinner :
      (fun g₂ ↦ unitaryConjCLM (U (g₁ + g₂)) ρ) =
        fun g₂ ↦ unitaryConjCLM (U g₁)
          (unitaryConjCLM (U g₂) ρ) := by
    ext1 g₂
    rw [hU_add g₁ g₂, unitaryConjCLM_comp, ContinuousLinearMap.comp_apply]
  rw [hinner]
  exact ((unitaryConjCLM (U g₁)).restrictScalars ℝ).integral_comp_comm
    (integrable_unitaryConjCLM_apply_of_mem_unitary μ₂ hU hU_sc ρ)

/-- Left-action convolution composition law: if `U (g₁ * g₂) = U g₁ ∘L U g₂`, then twirling by the
multiplicative convolution `μ₁.mconv μ₂` equals
`(unitaryTwirlCLM μ₁ U ...) ∘L (unitaryTwirlCLM μ₂ U ...)`. -/
@[to_additive existing unitaryTwirlCLM_addConv_left]
theorem unitaryTwirlCLM_mconv_left_of_mul [Mul G] [MeasurableMul₂ G]
    (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x))
    (hU_mul : ∀ g₁ g₂ : G, U (g₁ * g₂) = U g₁ ∘L U g₂) :
    unitaryTwirlCLM (μ₁.mconv μ₂) U hU hU_sc =
      (unitaryTwirlCLM μ₁ U hU hU_sc).comp (unitaryTwirlCLM μ₂ U hU hU_sc) := by
  ext1 ρ
  rw [unitaryTwirlCLM_apply, ContinuousLinearMap.comp_apply, unitaryTwirlCLM_apply,
    unitaryTwirlCLM_apply]
  rw [MeasureTheory.ProbabilityMeasure.integral_mconv μ₁ μ₂
    (integrable_unitaryConjCLM_apply_of_mem_unitary (μ₁.mconv μ₂) hU hU_sc ρ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g₁ ↦ ?_)
  dsimp only
  have hinner :
      (fun g₂ ↦ unitaryConjCLM (U (g₁ * g₂)) ρ) =
        fun g₂ ↦ unitaryConjCLM (U g₁)
          (unitaryConjCLM (U g₂) ρ) := by
    ext1 g₂
    rw [hU_mul g₁ g₂, unitaryConjCLM_comp, ContinuousLinearMap.comp_apply]
  rw [hinner]
  exact ((unitaryConjCLM (U g₁)).restrictScalars ℝ).integral_comp_comm
    (integrable_unitaryConjCLM_apply_of_mem_unitary μ₂ hU hU_sc ρ)

/-- Multiplicative left-action convolution law for a monoid homomorphism
`U : G →* unitary (H →L[ℂ] H)`. -/
theorem unitaryTwirlCLM_mconv_left [Monoid G] [MeasurableMul₂ G]
    (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure G) (U : G →* unitary (H →L[ℂ] H))
    (hU_sc : ∀ x : H, Continuous (fun g ↦ (U g : H →L[ℂ] H) x)) :
    unitaryTwirlCLM (μ₁.mconv μ₂) (fun g ↦ (U g : H →L[ℂ] H)) (fun g ↦ (U g).2) hU_sc =
      (unitaryTwirlCLM μ₁ (fun g ↦ (U g : H →L[ℂ] H)) (fun g ↦ (U g).2) hU_sc).comp
        (unitaryTwirlCLM μ₂ (fun g ↦ (U g : H →L[ℂ] H)) (fun g ↦ (U g).2) hU_sc) :=
  unitaryTwirlCLM_mconv_left_of_mul μ₁ μ₂ (fun g ↦ (U g : H →L[ℂ] H)) (fun g ↦ (U g).2) hU_sc
    fun g₁ g₂ ↦ by rw [map_mul]; rfl

end LeftConvolution

section RightConvolution

variable {G : Type u} [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]

/-- Right-action additive convolution composition law: if `U (g₁ + g₂) = U g₂ ∘L U g₁`, then
twirling by `μ₁.addConv μ₂` equals `(unitaryTwirlCLM μ₂ U ...) ∘L (unitaryTwirlCLM μ₁ U ...)`. -/
theorem unitaryTwirlCLM_addConv_right [Add G] [ContinuousAdd G]
    (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x))
    (hU_add : ∀ g₁ g₂ : G, U (g₁ + g₂) = U g₂ ∘L U g₁) :
    unitaryTwirlCLM (μ₁.addConv μ₂) U hU hU_sc =
      (unitaryTwirlCLM μ₂ U hU hU_sc).comp (unitaryTwirlCLM μ₁ U hU hU_sc) := by
  ext1 ρ
  rw [unitaryTwirlCLM_apply, ContinuousLinearMap.comp_apply, unitaryTwirlCLM_apply,
    unitaryTwirlCLM_apply]
  rw [MeasureTheory.ProbabilityMeasure.integral_addConv μ₁ μ₂
    (integrable_unitaryConjCLM_apply_of_mem_unitary (μ₁.addConv μ₂) hU hU_sc ρ)]
  have hprod_cont : Continuous (fun p : G × G ↦ unitaryConjCLM (U (p.1 + p.2)) ρ) :=
    (continuous_unitaryConjCLM_apply ⟨1, fun g ↦ norm_le_one_of_mem_unitary (hU g)⟩ hU_sc ρ).comp
      continuous_add
  have hprod_int :
      Integrable (fun p : G × G ↦ unitaryConjCLM (U (p.1 + p.2)) ρ)
        ((μ₁ : Measure G).prod (μ₂ : Measure G)) := by
    refine Integrable.of_bound
      (hprod_cont.stronglyMeasurable_of_separableSpace.aestronglyMeasurable) ‖ρ‖
      (Filter.Eventually.of_forall fun p ↦ ?_)
    exact norm_unitaryConjCLM_apply_le_of_mem_unitary (hU (p.1 + p.2)) ρ
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun g₁ g₂ ↦ unitaryConjCLM (U (g₁ + g₂)) ρ) hprod_int
  rw [hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g₂ ↦ ?_)
  dsimp only
  have hinner :
      (fun g₁ ↦ unitaryConjCLM (U (g₁ + g₂)) ρ) =
        fun g₁ ↦ unitaryConjCLM (U g₂)
          (unitaryConjCLM (U g₁) ρ) := by
    ext1 g₁
    rw [hU_add g₁ g₂, unitaryConjCLM_comp, ContinuousLinearMap.comp_apply]
  rw [hinner]
  exact ((unitaryConjCLM (U g₂)).restrictScalars ℝ).integral_comp_comm
    (integrable_unitaryConjCLM_apply_of_mem_unitary μ₁ hU hU_sc ρ)

/-- Right-action convolution composition law: if `U (g₁ * g₂) = U g₂ ∘L U g₁`, then twirling by
the multiplicative convolution `μ₁.mconv μ₂` equals
`(unitaryTwirlCLM μ₂ U ...) ∘L (unitaryTwirlCLM μ₁ U ...)`. -/
@[to_additive existing unitaryTwirlCLM_addConv_right]
theorem unitaryTwirlCLM_mconv_right_of_mul [Mul G] [ContinuousMul G]
    (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure G) (U : G → H →L[ℂ] H)
    (hU : ∀ g, U g ∈ unitary (H →L[ℂ] H)) (hU_sc : ∀ x : H, Continuous (fun g ↦ U g x))
    (hU_mul : ∀ g₁ g₂ : G, U (g₁ * g₂) = U g₂ ∘L U g₁) :
    unitaryTwirlCLM (μ₁.mconv μ₂) U hU hU_sc =
      (unitaryTwirlCLM μ₂ U hU hU_sc).comp (unitaryTwirlCLM μ₁ U hU hU_sc) := by
  ext1 ρ
  rw [unitaryTwirlCLM_apply, ContinuousLinearMap.comp_apply, unitaryTwirlCLM_apply,
    unitaryTwirlCLM_apply]
  rw [MeasureTheory.ProbabilityMeasure.integral_mconv μ₁ μ₂
    (integrable_unitaryConjCLM_apply_of_mem_unitary (μ₁.mconv μ₂) hU hU_sc ρ)]
  have hprod_cont : Continuous (fun p : G × G ↦ unitaryConjCLM (U (p.1 * p.2)) ρ) :=
    (continuous_unitaryConjCLM_apply ⟨1, fun g ↦ norm_le_one_of_mem_unitary (hU g)⟩ hU_sc ρ).comp
      continuous_mul
  have hprod_int :
      Integrable (fun p : G × G ↦ unitaryConjCLM (U (p.1 * p.2)) ρ)
        ((μ₁ : Measure G).prod (μ₂ : Measure G)) := by
    refine Integrable.of_bound
      (hprod_cont.stronglyMeasurable_of_separableSpace.aestronglyMeasurable) ‖ρ‖
      (Filter.Eventually.of_forall fun p ↦ ?_)
    exact norm_unitaryConjCLM_apply_le_of_mem_unitary (hU (p.1 * p.2)) ρ
  have hswap := MeasureTheory.integral_integral_swap
    (f := fun g₁ g₂ ↦ unitaryConjCLM (U (g₁ * g₂)) ρ) hprod_int
  rw [hswap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g₂ ↦ ?_)
  dsimp only
  have hinner :
      (fun g₁ ↦ unitaryConjCLM (U (g₁ * g₂)) ρ) =
        fun g₁ ↦ unitaryConjCLM (U g₂)
          (unitaryConjCLM (U g₁) ρ) := by
    ext1 g₁
    rw [hU_mul g₁ g₂, unitaryConjCLM_comp, ContinuousLinearMap.comp_apply]
  rw [hinner]
  exact ((unitaryConjCLM (U g₂)).restrictScalars ℝ).integral_comp_comm
    (integrable_unitaryConjCLM_apply_of_mem_unitary μ₁ hU hU_sc ρ)

/-- Multiplicative right-action convolution law for an opposite-monoid homomorphism
`U : Gᵐᵒᵖ →* unitary (H →L[ℂ] H)`. -/
theorem unitaryTwirlCLM_mconv_right [Monoid G] [ContinuousMul G]
    (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure G) (U : Gᵐᵒᵖ →* unitary (H →L[ℂ] H))
    (hU_sc : ∀ x : H, Continuous (fun g ↦ (U (MulOpposite.op g) : H →L[ℂ] H) x)) :
    unitaryTwirlCLM (μ₁.mconv μ₂) (fun g ↦ (U (MulOpposite.op g) : H →L[ℂ] H))
        (fun g ↦ (U (MulOpposite.op g)).2) hU_sc =
      (unitaryTwirlCLM μ₂ (fun g ↦ (U (MulOpposite.op g) : H →L[ℂ] H))
          (fun g ↦ (U (MulOpposite.op g)).2) hU_sc).comp
        (unitaryTwirlCLM μ₁ (fun g ↦ (U (MulOpposite.op g) : H →L[ℂ] H))
          (fun g ↦ (U (MulOpposite.op g)).2) hU_sc) :=
  unitaryTwirlCLM_mconv_right_of_mul μ₁ μ₂ (fun g ↦ (U (MulOpposite.op g) : H →L[ℂ] H))
    (fun g ↦ (U (MulOpposite.op g)).2) hU_sc fun g₁ g₂ ↦ by
      rw [MulOpposite.op_mul, map_mul]
      rfl

end RightConvolution

end ConvolutionLaws

/-! ### Concrete Dephasing Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

/-- **Concrete dephasing witness on `EuclideanSpace ℂ (Fin 2)`:** twirling the phase-gate family
`g ↦ |e₀⟩⟨e₀| + e^{i g} |e₁⟩⟨e₁|` against `twoPointProba (0 : ℝ) Real.pi` gives a CPTP channel
that maps the maximally coherent pure density state `|ψ⟩⟨ψ|` (`ψ = (e₀ + e₁) / √2`, `‖ψ‖ = 1`)
to the maximally mixed density state `ρ' = (1 / 2) I₂`, strictly reducing purity from
`tr (|ψ⟩⟨ψ|²) = 1` to `tr (ρ'²) = 1 / 2` and producing a state that is not rank-one. -/
private theorem exists_unitaryTwirlCLM_dephasing_euclidFinTwo_witness :
    ∃ (U : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hU : ∀ g : ℝ, U g ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (hU_sc : ∀ x : EuclideanSpace ℂ (Fin 2), Continuous (fun g ↦ U g x))
      (ψ : EuclideanSpace ℂ (Fin 2))
      (ρ' : TraceClassEnd (EuclideanSpace ℂ (Fin 2))),
      ‖ψ‖ = 1 ∧
      IsDensityState (traceClassRankOne ψ ψ) ∧
      IsTraceClassCPTP
        (unitaryTwirlCLM (MeasureTheory.ProbabilityMeasure.twoPointProba (0 : ℝ) Real.pi)
          U hU hU_sc) ∧
      ρ' =
        unitaryTwirlCLM (MeasureTheory.ProbabilityMeasure.twoPointProba (0 : ℝ) Real.pi)
          U hU hU_sc (traceClassRankOne ψ ψ) ∧
      IsDensityState ρ' ∧
      TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin 2))
          (mulLeftCLM ρ'.toContinuousLinearMap ρ') = (1 / 2 : ℂ) ∧
      ∀ v u : EuclideanSpace ℂ (Fin 2), ρ' ≠ traceClassRankOne v u := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e₀ e₀
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e₁ e₁
  let U : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun g ↦
    P₀ + Complex.exp (Complex.I * (g : ℂ)) • P₁
  have hP₀_adj : ContinuousLinearMap.adjoint P₀ = P₀ := (isPositive_rankOne_self e₀).isSelfAdjoint
  have hP₁_adj : ContinuousLinearMap.adjoint P₁ = P₁ := (isPositive_rankOne_self e₁).isSelfAdjoint
  have hP_sum : P₀ + P₁ = 1 := by
    ext x j
    fin_cases j <;> simp [P₀, P₁, e₀, e₁, rankOne_apply, EuclideanSpace.inner_single_left]
  have hU_adj (g : ℝ) :
      ContinuousLinearMap.adjoint (U g) = P₀ + Complex.exp (-(Complex.I * (g : ℂ))) • P₁ := by
    simp only [U, map_add, map_smulₛₗ, hP₀_adj, hP₁_adj, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hU : ∀ g : ℝ, U g ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    intro g
    rw [Unitary.mem_iff]
    have hexp_mul :
        Complex.exp (-(Complex.I * (g : ℂ))) * Complex.exp (Complex.I * (g : ℂ)) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp_mul' :
        Complex.exp (Complex.I * (g : ℂ)) * Complex.exp (-(Complex.I * (g : ℂ))) = 1 := by
      rw [mul_comm, hexp_mul]
    constructor
    · change ContinuousLinearMap.adjoint (U g) * U g = 1
      rw [hU_adj g]
      ext x j
      fin_cases j
      · simp [U, P₀, P₁, e₀, e₁, rankOne_apply, EuclideanSpace.inner_single_left]
      · simp [U, P₀, P₁, e₀, e₁, rankOne_apply, EuclideanSpace.inner_single_left,
          ← mul_assoc, hexp_mul]
    · change U g * ContinuousLinearMap.adjoint (U g) = 1
      rw [hU_adj g]
      ext x j
      fin_cases j
      · simp [U, P₀, P₁, e₀, e₁, rankOne_apply, EuclideanSpace.inner_single_left]
      · simp [U, P₀, P₁, e₀, e₁, rankOne_apply, EuclideanSpace.inner_single_left,
          ← mul_assoc, hexp_mul']
  have hU_sc : ∀ x : EuclideanSpace ℂ (Fin 2), Continuous (fun g : ℝ ↦ U g x) := fun x ↦ by
    simp only [U, add_apply, smul_apply]
    exact continuous_const.add
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
        continuous_const)
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let ψ : EuclideanSpace ℂ (Fin 2) := c • (e₀ + e₁)
  have hψ_norm : ‖ψ‖ = 1 := by
    have hin : ⟪e₀ + e₁, e₀ + e₁⟫_ℂ = (2 : ℂ) := by
      simp only [inner_add_left, inner_add_right]
      have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
      have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
      have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
      have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
      rw [h00, h01, h10, h11]
      norm_num
    have hnorm_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
      have hre := congrArg RCLike.re hin
      rw [inner_self_eq_norm_sq] at hre
      simpa using hre
    have hnorm_sum : ‖e₀ + e₁‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    have hc_pos : 0 < 1 / Real.sqrt 2 := by positivity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hnorm_sum]
    field_simp
  let μ := MeasureTheory.ProbabilityMeasure.twoPointProba (0 : ℝ) Real.pi
  let Φ := unitaryTwirlCLM μ U hU hU_sc
  let ρ₀ := traceClassRankOne ψ ψ
  let ρ' := Φ ρ₀
  have hρ₀ : IsDensityState ρ₀ :=
    isDensityState_traceClassRankOne hψ_norm
  have hΦ : IsTraceClassCPTP Φ := isTraceClassCPTP_unitaryTwirlCLM μ hU hU_sc
  have hρ' : IsDensityState ρ' :=
    isDensityState_unitaryTwirlCLM μ hU hU_sc hρ₀
  have hU0 : U 0 = 1 := by
    simp [U, hP_sum]
  have hUpi : U Real.pi = P₀ - P₁ := by
    dsimp only [U]
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ext x
    simp [sub_eq_add_neg]
  have hρ'_clm :
      ρ'.toContinuousLinearMap =
        (1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    have htwirl :
        ρ' = (1 / 2 : ℝ) • unitaryConjCLM (U 0) ρ₀ +
          (1 / 2 : ℝ) • unitaryConjCLM (U Real.pi) ρ₀ := by
      simpa only [ρ', Φ, μ, add_apply, smul_apply] using
        congrArg (fun Ψ ↦ Ψ ρ₀) (unitaryTwirlCLM_twoPointProba (0 : ℝ) Real.pi U hU hU_sc)
    have hU0ψ : U 0 ψ = ψ := by simp [hU0]
    have hUpiψ : U Real.pi ψ = c • (e₀ - e₁) := by
      ext j
      fin_cases j <;>
        simp [hUpi, P₀, P₁, e₀, e₁, ψ, rankOne_apply, EuclideanSpace.inner_single_left]
    have hc_conj : starRingEnd ℂ c = c := by simp [c]
    have hcsq : c ^ 2 = (1 / 2 : ℂ) := by
      rw [sq]
      simp only [c, ← Complex.ofReal_mul]
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]
      norm_num
    have hconj0 : unitaryConjCLM (U 0) ρ₀ =
      traceClassRankOne ψ ψ := by
      dsimp only [ρ₀]
      rw [PaperLib.ContinuousLinearMap.unitaryConjCLM_traceClassRankOne, hU0ψ]
    have hconj1 :
        unitaryConjCLM (U Real.pi) ρ₀ =
          traceClassRankOne (c • (e₀ - e₁)) (c • (e₀ - e₁)) := by
      dsimp only [ρ₀]
      rw [PaperLib.ContinuousLinearMap.unitaryConjCLM_traceClassRankOne, hUpiψ]
    rw [htwirl, hconj0, hconj1]
    have hadd :
        ((1 / 2 : ℝ) • traceClassRankOne ψ ψ +
            (1 / 2 : ℝ) •
              traceClassRankOne (c • (e₀ - e₁)) (c • (e₀ -
                e₁))).toContinuousLinearMap =
          (1 / 2 : ℂ) • rankOne ℂ ψ ψ +
            (1 / 2 : ℂ) • rankOne ℂ (c • (e₀ - e₁)) (c • (e₀ - e₁)) := by
      simp_rw [← algebraMap_smul ℂ (1 / 2 : ℝ), Complex.coe_algebraMap]
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        toContinuousLinearMap_traceClassRankOne,
        toContinuousLinearMap_traceClassRankOne]
      norm_num
    rw [hadd]
    ext x j
    fin_cases j <;>
      simp [ψ, e₀, e₁, rankOne_apply, EuclideanSpace.inner_single_left, hc_conj] <;>
      · ring_nf
        rw [hcsq]
        ring
  have htr_sq :
      TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin 2))
          (mulLeftCLM ρ'.toContinuousLinearMap ρ') = (1 / 2 : ℂ) := by
    have hmul :
        mulLeftCLM ρ'.toContinuousLinearMap ρ' = (1 / 2 : ℂ) • ρ' := by
      apply TauCeti.OperatorGauge.Carrier.ext
      rw [toContinuousLinearMap_mulLeftCLM,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, hρ'_clm]
      ext x
      simp [smul_apply]
    rw [hmul, map_smul, (isDensityState_iff.1 hρ').2, smul_eq_mul, mul_one]
  have hnot_rankOne : ∀ v u : EuclideanSpace ℂ (Fin 2), ρ' ≠
    traceClassRankOne v u := by
    intro v u heq
    have happ0 := congrArg (fun T : TraceClassEnd (EuclideanSpace ℂ (Fin 2)) ↦
      T.toContinuousLinearMap e₀) heq
    have happ1 := congrArg (fun T : TraceClassEnd (EuclideanSpace ℂ (Fin 2)) ↦
      T.toContinuousLinearMap e₁) heq
    rw [hρ'_clm, toContinuousLinearMap_traceClassRankOne] at happ0 happ1
    simp only [smul_apply, one_apply_eq_self, rankOne_apply] at happ0 happ1
    have h0_coord := congrArg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y 0) happ0
    have h1_coord0 := congrArg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y 0) happ1
    have h1_coord1 := congrArg (fun y : EuclideanSpace ℂ (Fin 2) ↦ y 1) happ1
    simp only [Fin.isValue, one_div, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
      ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, zero_eq_mul, e₀, e₁]
      at h0_coord h1_coord0 h1_coord1
    have hv0_ne : v.ofLp 0 ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero] at h0_coord
      norm_num at h0_coord
    have hu1_zero : ⟪u, EuclideanSpace.single 1 1⟫_ℂ = 0 := by
      rcases h1_coord0 with h | h
      · exact h
      · exact absurd h hv0_ne
    rw [hu1_zero, zero_mul] at h1_coord1
    norm_num at h1_coord1
  exact ⟨U, hU, hU_sc, ψ, ρ', hψ_norm, hρ₀, hΦ, rfl, hρ', htr_sq, hnot_rankOne⟩

end Witness

end PaperLib.OperatorIdeal
