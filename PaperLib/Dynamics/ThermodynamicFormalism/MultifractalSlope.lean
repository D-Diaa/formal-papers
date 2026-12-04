module

public import PaperLib.Dynamics.ThermodynamicFormalism.RuelleAnalytics
public import PaperLib.Dynamics.HyperbolicMarkovCoding.BirkhoffRatioDichotomy

import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy
import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
import PaperLib.Dynamics.ThermodynamicFormalism.ConvexPressureApprox.Basic
import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction
import TauCeti.Probability.Ergodic.CondExpProjection
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Multifractal Slope Function and Legendre Duality for One-Sided SFTs

Develops the implicit multifractal slope function $\beta(q)$ solving
$\mathcal{P}(\beta(q)\varphi + q\psi) = 0$ for strictly negative one-sided $\rho$-Hölder
potentials $\varphi < 0$ on primitive finite-alphabet shifts of finite type
`OneSidedMarkovSpace T`, together with its real-analyticity, convexity, derivative formula,
asymptotic ratio limits, and Legendre transform $\beta^*(\alpha)$ (with concrete Bernoulli and
proportional witnesses in `PaperLib.Dynamics.ThermodynamicFormalism.SlopeWitnesses`):

- Implicit slope function `Dynamics.sftSlopeBeta`
  (`Dynamics.existsUnique_sftTopologicalPressure_eq_zero`), global convexity
  (`Dynamics.convexOn_sftSlopeBeta`), real-analyticity (`Dynamics.analyticAt_sftSlopeBeta`),
  and exact equilibrium-ratio derivative (`Dynamics.hasDerivAt_sftSlopeBeta`,
  `Dynamics.deriv_sftSlopeBeta_eq_neg_ratio`).
- Invariant-measure ratio endpoints `Dynamics.invRatioInf` and `Dynamics.invRatioSup`,
  cyclic periodic SFT points `Dynamics.periodicMarkovSeq`
  (`Dynamics.isPeriodicPt_periodicMarkovSeq`, `Dynamics.periodic_measure_mem_invariantRatios`),
  equivalence with `birkhoffRatioLower` / `birkhoffRatioUpper` on one-sided full shifts
  (`Dynamics.invRatioInf_fullRel_eq_birkhoffRatioLower`,
  `Dynamics.invRatioSup_fullRel_eq_birkhoffRatioUpper`), and asymptotic limits of $-\beta'(q)$ as
  $q \to \pm\infty$ (`Dynamics.tendsto_neg_deriv_sftSlopeBeta_atTop`,
  `Dynamics.tendsto_neg_deriv_sftSlopeBeta_atBot`).
- Legendre transform `Dynamics.sftBetaStar`: nonnegativity (`Dynamics.sftBetaStar_nonneg`),
  concavity (`Dynamics.concaveOn_sftBetaStar`), closed-interval continuity
  (`Dynamics.continuousOn_sftBetaStar`), and interior slope attainment
  (`Dynamics.exists_neg_deriv_sftSlopeBeta_eq_and_sftBetaStar_eq`).

## Main declarations

- `Dynamics.sftSlopeBeta`, `Dynamics.sftSlopeBeta_def`,
  `Dynamics.existsUnique_sftTopologicalPressure_eq_zero`,
  `Dynamics.sftTopologicalPressure_sftSlopeBeta`,
  `Dynamics.eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero`,
  `Dynamics.convexOn_sftSlopeBeta`, `Dynamics.analyticAt_sftSlopeBeta`,
  `Dynamics.hasDerivAt_sftSlopeBeta`, `Dynamics.deriv_sftSlopeBeta_eq_neg_ratio`.
- `Dynamics.invariantMeasureRatios`, `Dynamics.invRatioInf`, `Dynamics.invRatioSup`,
  `Dynamics.invRatioInf_le_invRatioSup`, `Dynamics.periodicMarkovSeq`,
  `Dynamics.periodicMarkovSeq_def`, `Dynamics.periodicMarkovSeq_val_apply`,
  `Dynamics.isPeriodicPt_periodicMarkovSeq`, `Dynamics.periodicMarkovSeq_fullRel_eq_periodicSeq`,
  `Dynamics.periodic_measure_mem_invariantRatios`,
  `Dynamics.invRatioInf_fullRel_eq_birkhoffRatioLower`,
  `Dynamics.invRatioSup_fullRel_eq_birkhoffRatioUpper`,
  `Dynamics.tendsto_neg_deriv_sftSlopeBeta_atTop`,
  `Dynamics.tendsto_neg_deriv_sftSlopeBeta_atBot`.
- `Dynamics.sftBetaStar`, `Dynamics.sftBetaStar_def`, `Dynamics.sftBetaStar_nonneg`,
  `Dynamics.concaveOn_sftBetaStar`, `Dynamics.continuousOn_sftBetaStar`,
  `Dynamics.exists_neg_deriv_sftSlopeBeta_eq_and_sftBetaStar_eq`.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal ContDiff

namespace Dynamics

section SlopeFunction

/-- Implicit multifractal slope parameter `β(q) := inf {β | P_T(β • φ + q • ψ) ≤ 0}` solving
`sftTopologicalPressure T (β • φ + q • ψ) = 0` when `φ < 0`. -/
@[expose] noncomputable def sftSlopeBeta {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) (q : ℝ) : ℝ :=
  sInf {β : ℝ | sftTopologicalPressure T (β • φ + q • ψ) ≤ 0}

lemma sftSlopeBeta_def {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) (q : ℝ) :
    sftSlopeBeta T φ ψ q = sInf {β : ℝ | sftTopologicalPressure T (β • φ + q • ψ) ≤ 0} := rfl

private lemma exists_neg_upper_of_isOneSidedHolder_neg {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ1 : ρ < 1) {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (hφ_neg : ∀ x, φ x < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, φ x ≤ -δ := by
  have hneg_hol : IsOneSidedHolder ρ (fun x ↦ -φ x) := by
    convert hφ.smul (-1) using 1
    ext x; simp
  obtain ⟨δ, hδ, hlo⟩ := exists_pos_le_of_isOneSidedHolder hneg_hol hρ1
    (fun x ↦ neg_pos.mpr (hφ_neg x))
  exact ⟨δ, hδ, fun x ↦ by have := hlo x; linarith⟩

private lemma pressure_beta_strictAnti_bound {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ}
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    {δ : ℝ} (hφ_le : ∀ x, φ x ≤ -δ) (q : ℝ) :
    ∀ {β₁ β₂ : ℝ}, β₁ ≤ β₂ →
      sftTopologicalPressure T (β₂ • φ + q • ψ) ≤
        sftTopologicalPressure T (β₁ • φ + q • ψ) - (β₂ - β₁) * δ := by
  intro β₁ β₂ hβ
  let Mφ := oneSidedSupNorm φ
  let Mψ := oneSidedSupNorm ψ
  have hL (β : ℝ) : ∀ x, -(|β| * Mφ + |q| * Mψ) ≤ (β • φ + q • ψ) x := fun x ↦ by
    have h1 := abs_apply_le_oneSidedSupNorm hφ x
    have h2 := abs_apply_le_oneSidedSupNorm hψ x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [abs_le.mp h1, abs_le.mp h2, neg_abs_le β, le_abs_self β,
      neg_abs_le q, le_abs_self q]
  have hB (β : ℝ) : ∀ x, (β • φ + q • ψ) x ≤ |β| * Mφ + |q| * Mψ := fun x ↦ by
    have h1 := abs_apply_le_oneSidedSupNorm hφ x
    have h2 := abs_apply_le_oneSidedSupNorm hψ x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [abs_le.mp h1, abs_le.mp h2, neg_abs_le β, le_abs_self β,
      neg_abs_le q, le_abs_self q]
  have hpt : ∀ x, (β₂ • φ + q • ψ) x ≤ (β₁ • φ + q • ψ) x - (β₂ - β₁) * δ := fun x ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hφ_le x, sub_nonneg.mpr hβ]
  have hmono := sftTopologicalPressure_mono (hL β₂)
    (fun x ↦ sub_le_sub (hB β₁ x) le_rfl) hpt
  rw [show (fun x ↦ (β₁ • φ + q • ψ) x - (β₂ - β₁) * δ) =
      fun x ↦ (β₁ • φ + q • ψ) x + (-(β₂ - β₁) * δ) from by ext x; ring,
    sftTopologicalPressure_add_const (hL β₁) (hB β₁)] at hmono
  linarith

private lemma pressure_beta_strictAnti {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) (q : ℝ) :
    StrictAnti (fun β : ℝ ↦ sftTopologicalPressure T (β • φ + q • ψ)) := by
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hρ1 hφ hφ_neg
  intro β₁ β₂ hβ
  have hle := pressure_beta_strictAnti_bound hφ hψ hφ_le q hβ.le
  have hpos : 0 < (β₂ - β₁) * δ := mul_pos (sub_pos.mpr hβ) hδ
  linarith

/-- For a primitive finite-alphabet SFT `T`, `ρ`-Hölder potentials `φ, ψ` (`0 < ρ < 1`) with
`φ < 0` everywhere, and every `q : ℝ`, there exists a unique `β : ℝ` satisfying
`sftTopologicalPressure T (β • φ + q • ψ) = 0`. -/
theorem existsUnique_sftTopologicalPressure_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) (q : ℝ) :
    ∃! β : ℝ, sftTopologicalPressure T (β • φ + q • ψ) = 0 := by
  have hne : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hρ1 hφ hφ_neg
  let f : ℝ → ℝ := fun β ↦ sftTopologicalPressure T (β • φ + q • ψ)
  have hanti : StrictAnti f := pressure_beta_strictAnti hρ1 hφ hψ hφ_neg q
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro β
    have han := analyticAt_sftTopologicalPressure_add_smul hprim hρ0 hρ1 (hψ.smul q) hφ β
    have heq : (fun t : ℝ ↦ sftTopologicalPressure T (q • ψ + t • φ)) = f := by
      ext t; simp [f, add_comm]
    rw [heq] at han
    exact han.continuousAt
  let P0 := f 0
  let R : ℝ := (|P0| + 1) / δ
  have hR_pos : 0 < R := by positivity
  have h_upper : f R < 0 := by
    have h1 := pressure_beta_strictAnti_bound hφ hψ hφ_le q hR_pos.le
    have hRδ : R * δ = |P0| + 1 := div_mul_cancel₀ _ hδ.ne'
    have hle : P0 ≤ |P0| := le_abs_self P0
    dsimp [f] at h1 ⊢
    linarith
  have h_lower : 0 < f (-R) := by
    have h1 := pressure_beta_strictAnti_bound hφ hψ hφ_le q (neg_nonpos.mpr hR_pos.le)
    have hRδ : R * δ = |P0| + 1 := div_mul_cancel₀ _ hδ.ne'
    have hle : -|P0| ≤ P0 := neg_abs_le P0
    dsimp [f] at h1 ⊢
    linarith
  have hivt := intermediate_value_Icc' (a := -R) (b := R) (by linarith) hcont.continuousOn
  obtain ⟨β₀, _, hβ₀⟩ := hivt ⟨h_upper.le, h_lower.le⟩
  refine ⟨β₀, hβ₀, fun β hβ ↦ hanti.injective (hβ.trans hβ₀.symm)⟩

/-- `sftSlopeBeta T φ ψ q` solves
`sftTopologicalPressure T (sftSlopeBeta T φ ψ q • φ + q • ψ) = 0`. -/
theorem sftTopologicalPressure_sftSlopeBeta
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) (q : ℝ) :
    sftTopologicalPressure T (sftSlopeBeta T φ ψ q • φ + q • ψ) = 0 := by
  have hne : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨β₀, hβ₀, _⟩ :=
    existsUnique_sftTopologicalPressure_eq_zero hprim hρ0 hρ1 hφ hψ hφ_neg q
  have hanti : StrictAnti (fun β : ℝ ↦ sftTopologicalPressure T (β • φ + q • ψ)) :=
    pressure_beta_strictAnti hρ1 hφ hψ hφ_neg q
  have hset : {β : ℝ | sftTopologicalPressure T (β • φ + q • ψ) ≤ 0} = Set.Ici β₀ := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    rw [← hβ₀]
    exact ⟨fun h ↦ not_lt.mp fun hlt ↦ (hanti hlt).not_ge h, fun h ↦ hanti.antitone h⟩
  rw [sftSlopeBeta_def, hset, csInf_Ici]
  exact hβ₀

/-- Uniqueness characterization of `sftSlopeBeta T φ ψ q`. -/
theorem eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) {q β : ℝ}
    (hP : sftTopologicalPressure T (β • φ + q • ψ) = 0) :
    β = sftSlopeBeta T φ ψ q := by
  obtain ⟨β₀, _, huniq⟩ :=
    existsUnique_sftTopologicalPressure_eq_zero hprim hρ0 hρ1 hφ hψ hφ_neg q
  exact (huniq β hP).trans
    (huniq (sftSlopeBeta T φ ψ q)
      (sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q)).symm

/-- Global convexity of `q ↦ sftSlopeBeta T φ ψ q` on `ℝ`. -/
theorem convexOn_sftSlopeBeta
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    ConvexOn ℝ Set.univ (sftSlopeBeta T φ ψ) := by
  have hne : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  refine ⟨convex_univ, ?_⟩
  intro q₁ _ q₂ _ a b ha hb hab
  set q := a * q₁ + b * q₂
  set β₁ := sftSlopeBeta T φ ψ q₁
  set β₂ := sftSlopeBeta T φ ψ q₂
  set β := sftSlopeBeta T φ ψ q
  have h1 : sftTopologicalPressure T (β₁ • φ + q₁ • ψ) = 0 :=
    sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q₁
  have h2 : sftTopologicalPressure T (β₂ • φ + q₂ • ψ) = 0 :=
    sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q₂
  have h0 : sftTopologicalPressure T (β • φ + q • ψ) = 0 :=
    sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q
  have hpot : (a * β₁ + b * β₂) • φ + q • ψ =
      a • (β₁ • φ + q₁ • ψ) + b • (β₂ • φ + q₂ • ψ) := by
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q]; ring
  have hconv := sftTopologicalPressure_convex_combo hprim hρ0 hρ1
    ((hφ.smul β₁).add (hψ.smul q₁)) ((hφ.smul β₂).add (hψ.smul q₂)) ha hb hab
  rw [← hpot, h1, h2, mul_zero, mul_zero, add_zero, ← h0] at hconv
  have hanti := pressure_beta_strictAnti hρ1 hφ hψ hφ_neg q
  change β ≤ a * β₁ + b * β₂
  by_contra hgt
  exact (hanti (not_le.mp hgt)).not_ge hconv

private lemma pressure_fderiv_at_slopeBeta
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) (q₀ : ℝ)
    {ν : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (oneSidedMarkovShift T) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift T)
      (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ) ν =
      sftTopologicalPressure T (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ)) :
    let β₀ := sftSlopeBeta T φ ψ q₀
    let F : ℝ × ℝ → ℝ := fun p ↦ sftTopologicalPressure T (p.1 • φ + p.2 • ψ)
    AnalyticAt ℝ F (β₀, q₀) ∧
      (fderiv ℝ F (β₀, q₀)) (1, 0) = ∫ x, φ x ∂ν ∧
      (fderiv ℝ F (β₀, q₀)) (0, 1) = ∫ x, ψ x ∂ν ∧
      ∫ x, φ x ∂ν < 0 := by
  intro β₀ F
  let η : OneSidedMarkovSpace T → ℝ := β₀ • φ + q₀ • ψ
  have hη : IsOneSidedHolder ρ η := (hφ.smul β₀).add (hψ.smul q₀)
  have hF_an : AnalyticAt ℝ F (β₀, q₀) :=
    analyticAt_sftTopologicalPressure_prod hprim hρ0 hρ1 hφ hψ β₀ q₀
  have hF_diff : DifferentiableAt ℝ F (β₀, q₀) := hF_an.differentiableAt
  have hd_beta : HasDerivAt (fun s : ℝ ↦ F (β₀ + s, q₀)) (∫ x, φ x ∂ν) 0 := by
    have hd := hasDerivAt_sftTopologicalPressure_add_smul_zero hprim hρ0 hρ1 hη hφ hν hν_fe
    have heq : (fun s : ℝ ↦ sftTopologicalPressure T (η + s • φ)) =
        fun s : ℝ ↦ F (β₀ + s, q₀) := by ext s; congr 1; ext x; simp [η]; ring
    rwa [← heq]
  have hd_q : HasDerivAt (fun t : ℝ ↦ F (β₀, q₀ + t)) (∫ x, ψ x ∂ν) 0 := by
    have hd := hasDerivAt_sftTopologicalPressure_add_smul_zero hprim hρ0 hρ1 hη hψ hν hν_fe
    have heq : (fun t : ℝ ↦ sftTopologicalPressure T (η + t • ψ)) =
        fun t : ℝ ↦ F (β₀, q₀ + t) := by ext t; congr 1; ext x; simp [η]; ring
    rwa [← heq]
  have hDF_10 : fderiv ℝ F (β₀, q₀) (1, 0) = ∫ x, φ x ∂ν := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (β₀ + s, q₀)) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add β₀).prodMk (hasDerivAt_const (0 : ℝ) q₀)
    have hF0 : HasFDerivAt F (fderiv ℝ F (β₀, q₀)) (β₀ + 0, q₀) := by
      simpa using hF_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ F (β₀ + s, q₀)) (fderiv ℝ F (β₀, q₀) (1, 0)) 0 := by
      simpa [Function.comp_def] using hF0.comp_hasDerivAt 0 hcurve
    exact hcomp.unique hd_beta
  have hDF_01 : fderiv ℝ F (β₀, q₀) (0, 1) = ∫ x, ψ x ∂ν := by
    have hcurve : HasDerivAt (fun t : ℝ ↦ (β₀, q₀ + t)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) β₀).prodMk ((hasDerivAt_id (0 : ℝ)).const_add q₀)
    have hF0 : HasFDerivAt F (fderiv ℝ F (β₀, q₀)) (β₀, q₀ + 0) := by
      simpa using hF_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (β₀, q₀ + t)) (fderiv ℝ F (β₀, q₀) (0, 1)) 0 := by
      simpa [Function.comp_def] using hF0.comp_hasDerivAt 0 hcurve
    exact hcomp.unique hd_q
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hρ1 hφ hφ_neg
  have hdβ_neg : ∫ x, φ x ∂ν < 0 := by
    have hint_le : ∫ x, φ x ∂ν ≤ ∫ _x : OneSidedMarkovSpace T, (-δ) ∂ν :=
      integral_mono (hφ.integrable hρ1 ν) (integrable_const _) hφ_le
    have hconst : ∫ _x : OneSidedMarkovSpace T, (-δ) ∂ν = -δ := by simp [probReal_univ]
    linarith
  exact ⟨hF_an, hDF_10, hDF_01, hdβ_neg⟩

private noncomputable def slopeShearCLE (dβ dq : ℝ) (hdβ : dβ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (dβ * p.1 + dq * p.2, p.2)
  map_add' _ _ := by
    ext
    · simp; ring
    · simp
  map_smul' _ _ := by
    ext
    · simp; ring
    · simp
  invFun p := (dβ⁻¹ * (p.1 - dq * p.2), p.2)
  left_inv := fun ⟨u, v⟩ ↦ by
    ext
    · dsimp only; field_simp; ring
    · rfl
  right_inv := fun ⟨w, v⟩ ↦ by
    ext
    · dsimp only; field_simp; ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma exists_analyticAt_implicit_zero
    {F : ℝ × ℝ → ℝ} {β₀ q₀ dβ dq : ℝ}
    (hF_an : AnalyticAt ℝ F (β₀, q₀)) (hF0 : F (β₀, q₀) = 0)
    (hDF_10 : fderiv ℝ F (β₀, q₀) (1, 0) = dβ)
    (hDF_01 : fderiv ℝ F (β₀, q₀) (0, 1) = dq) (hdβ : dβ ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g q₀ ∧ ∀ᶠ q in 𝓝 q₀, F (g q, q) = 0 := by
  let DΦ := slopeShearCLE dβ dq hdβ
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (F p, p.2)
  have hΦ_cd : ContDiffAt ℝ ω Φ (β₀, q₀) := hF_an.contDiffAt.prodMk contDiffAt_snd
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (β₀, q₀) := by
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (β₀, q₀) :=
      hasFDerivAt_snd
    have hf := hF_an.differentiableAt.hasFDerivAt.prodMk hsnd
    refine hf.congr_fderiv (ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_)
    have huv : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
    have hlin : fderiv ℝ F (β₀, q₀) (u, v) = dβ * u + dq * v := by
      rw [huv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hDF_10, hDF_01]
      ring
    ext
    · dsimp only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, DΦ, slopeShearCLE]
      exact hlin
    · rfl
  have hΦ_val : Φ (β₀, q₀) = (0, q₀) := by ext <;> [exact hF0; rfl]
  let Ψ : ℝ × ℝ → ℝ × ℝ := hΦ_cd.localInverse hΦ_fderiv (by simp)
  have hΨ_cd : ContDiffAt ℝ ω Ψ (0, q₀) := by
    rw [← hΦ_val]
    exact hΦ_cd.to_localInverse hΦ_fderiv (by simp)
  have hΨ_rinv : ∀ᶠ w in 𝓝 (0, q₀), Φ (Ψ w) = w := by
    rw [← hΦ_val]
    exact (hΦ_cd.hasStrictFDerivAt hΦ_fderiv (by simp)).eventually_right_inverse
  let ιR : ℝ → ℝ × ℝ := fun q ↦ (0, q)
  have hι_cd : ContDiff ℝ ω ιR := contDiff_const.prodMk contDiff_id
  have hι_tendsto : Tendsto ιR (𝓝 q₀) (𝓝 (0, q₀)) := hι_cd.continuous.continuousAt.tendsto
  let g : ℝ → ℝ := fun q ↦ (Ψ (ιR q)).1
  have hΨι_cd : ContDiffAt ℝ ω (fun q ↦ Ψ (ιR q)) q₀ :=
    ContDiffAt.comp q₀ hΨ_cd (hι_cd.contDiffAt (x := q₀))
  have hg_cd : ContDiffAt ℝ ω g q₀ := contDiffAt_fst.comp q₀ hΨι_cd
  refine ⟨g, hg_cd.analyticAt, ?_⟩
  filter_upwards [hι_tendsto.eventually hΨ_rinv] with q hq
  have hq2 : (Ψ (ιR q)).2 = q := congr_arg Prod.snd hq
  have hq1 : F (Ψ (ιR q)) = 0 := congr_arg Prod.fst hq
  have hpair : (g q, q) = Ψ (ιR q) := Prod.ext rfl hq2.symm
  rw [hpair]
  exact hq1

/-- Real-analyticity of `sftSlopeBeta T φ ψ` at every `q₀ : ℝ`. -/
theorem analyticAt_sftSlopeBeta
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) (q₀ : ℝ) :
    AnalyticAt ℝ (sftSlopeBeta T φ ψ) q₀ := by
  obtain ⟨β₀, hβ₀_eq⟩ : ∃ β₀ : ℝ, β₀ = sftSlopeBeta T φ ψ q₀ := ⟨_, rfl⟩
  let η : OneSidedMarkovSpace T → ℝ := β₀ • φ + q₀ • ψ
  have hη : IsOneSidedHolder ρ η := (hφ.smul β₀).add (hψ.smul q₀)
  obtain ⟨ν, ⟨_, hν_mp, hν_fe⟩, _⟩ := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hη
  have hν_fe' : measureFreeEnergy (oneSidedMarkovShift T)
      (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ) ν =
      sftTopologicalPressure T (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ) := by
    simpa [← hβ₀_eq, η] using hν_fe
  obtain ⟨hF_an, hDF_10, hDF_01, hdβ_neg⟩ :=
    pressure_fderiv_at_slopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q₀ hν_mp hν_fe'
  have hP0 : sftTopologicalPressure T (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ) = 0 :=
    sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q₀
  obtain ⟨g, hg_an, hg_ev⟩ := exists_analyticAt_implicit_zero
    (F := fun p : ℝ × ℝ ↦ sftTopologicalPressure T (p.1 • φ + p.2 • ψ))
    hF_an hP0 hDF_10 hDF_01 hdβ_neg.ne
  have h_ev : sftSlopeBeta T φ ψ =ᶠ[𝓝 q₀] g := by
    filter_upwards [hg_ev] with q hq
    exact (eq_sftSlopeBeta_of_sftTopologicalPressure_eq_zero hprim hρ0 hρ1 hφ hψ hφ_neg hq).symm
  exact hg_an.congr h_ev.symm

private lemma deriv_implicit_zero
    {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {q₀ dβ dq : ℝ}
    (hF_diff : DifferentiableAt ℝ F (g q₀, q₀))
    (hDF_10 : fderiv ℝ F (g q₀, q₀) (1, 0) = dβ)
    (hDF_01 : fderiv ℝ F (g q₀, q₀) (0, 1) = dq) (hdβ : dβ ≠ 0)
    (hg_diff : DifferentiableAt ℝ g q₀)
    (hconst : (fun q ↦ F (g q, q)) = fun _ ↦ (0 : ℝ)) :
    HasDerivAt g (-dq / dβ) q₀ := by
  have hpair_deriv : HasDerivAt (fun q ↦ (g q, q)) (deriv g q₀, 1) q₀ :=
    hg_diff.hasDerivAt.prodMk (hasDerivAt_id q₀)
  have hcomp : HasDerivAt (fun q ↦ F (g q, q))
      (fderiv ℝ F (g q₀, q₀) (deriv g q₀, 1)) q₀ :=
    HasFDerivAt.comp_hasDerivAt (f := fun q ↦ (g q, q)) q₀ hF_diff.hasFDerivAt hpair_deriv
  have hzero : fderiv ℝ F (g q₀, q₀) (deriv g q₀, 1) = 0 := by
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const q₀ 0)
  have hvec : (deriv g q₀, (1 : ℝ)) = deriv g q₀ • (1, 0) + (1 : ℝ) • (0, 1) := by ext <;> simp
  have hlin : fderiv ℝ F (g q₀, q₀) (deriv g q₀, 1) = dβ * deriv g q₀ + dq := by
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hDF_10, hDF_01, one_mul]
    ring
  have hderiv_eq : deriv g q₀ = -dq / dβ := by
    rw [hlin] at hzero
    exact eq_div_of_mul_eq hdβ (by linarith)
  rw [← hderiv_eq]
  exact hg_diff.hasDerivAt

/-- Exact first-derivative formula for `sftSlopeBeta T φ ψ` at `q₀`: if `ν` is the unique
equilibrium probability measure for `sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ`, then
`HasDerivAt (sftSlopeBeta T φ ψ) (-(∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν)) q₀`. -/
theorem hasDerivAt_sftSlopeBeta
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0)
    {q₀ : ℝ} {ν : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (oneSidedMarkovShift T) ν ν)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift T)
      (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ) ν =
      sftTopologicalPressure T (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ)) :
    HasDerivAt (sftSlopeBeta T φ ψ) (-(∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν)) q₀ := by
  obtain ⟨hF_an, hDF_10, hDF_01, hdβ_neg⟩ :=
    pressure_fderiv_at_slopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q₀ hν hν_fe
  have han_β := analyticAt_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q₀
  have hconst : (fun q ↦ sftTopologicalPressure T (sftSlopeBeta T φ ψ q • φ + q • ψ)) =
      fun _ ↦ (0 : ℝ) := by
    ext q; exact sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q
  exact deriv_implicit_zero hF_an.differentiableAt hDF_10 hDF_01 hdβ_neg.ne
    han_β.differentiableAt hconst

/-- Pointwise equilibrium-ratio form of `deriv (sftSlopeBeta T φ ψ) q₀`. -/
theorem deriv_sftSlopeBeta_eq_neg_ratio
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) (q₀ : ℝ) :
    ∃ (ν : Measure (OneSidedMarkovSpace T)), IsProbabilityMeasure ν ∧
      MeasurePreserving (oneSidedMarkovShift T) ν ν ∧
      measureFreeEnergy (oneSidedMarkovShift T) (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ) ν =
        sftTopologicalPressure T (sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ) ∧
      ∫ x, φ x ∂ν < 0 ∧
      deriv (sftSlopeBeta T φ ψ) q₀ = -(∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) := by
  let η := sftSlopeBeta T φ ψ q₀ • φ + q₀ • ψ
  have hη : IsOneSidedHolder ρ η := (hφ.smul _).add (hψ.smul q₀)
  obtain ⟨ν, ⟨hprob, hmp, hfe⟩, _⟩ := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hη
  have hIφ_neg : ∫ x, φ x ∂ν < 0 :=
    (pressure_fderiv_at_slopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q₀ hmp hfe).2.2.2
  exact ⟨ν, hprob, hmp, hfe, hIφ_neg,
    (hasDerivAt_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg hmp hfe).deriv⟩

end SlopeFunction

section InvariantRatiosAndLegendre

/-- Set of invariant-measure integral ratios `(∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν)` over
`oneSidedMarkovShift T`-invariant probability measures `ν`. -/
@[expose] def invariantMeasureRatios {ι : Type*} [MeasurableSpace ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (ν : Measure (OneSidedMarkovSpace T)),
    IsProbabilityMeasure ν ∧ MeasurePreserving (oneSidedMarkovShift T) ν ν ∧
    r = (∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν)}

lemma invariantMeasureRatios_def {ι : Type*} [MeasurableSpace ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) :
    invariantMeasureRatios T φ ψ =
      {r : ℝ | ∃ (ν : Measure (OneSidedMarkovSpace T)),
        IsProbabilityMeasure ν ∧ MeasurePreserving (oneSidedMarkovShift T) ν ν ∧
        r = (∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν)} := rfl

@[simp, grind =] lemma mem_invariantMeasureRatios_iff {ι : Type*} [MeasurableSpace ι]
    {T : ι → ι → Prop} {φ ψ : OneSidedMarkovSpace T → ℝ} {r : ℝ} :
    r ∈ invariantMeasureRatios T φ ψ ↔
      ∃ (ν : Measure (OneSidedMarkovSpace T)),
        IsProbabilityMeasure ν ∧ MeasurePreserving (oneSidedMarkovShift T) ν ν ∧
        r = (∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) := Iff.rfl

/-- Infimum of invariant-measure ratios `∫ ψ ∂ν / ∫ φ ∂ν` over all
`oneSidedMarkovShift T`-invariant probability measures `ν`. -/
@[expose] noncomputable def invRatioInf {ι : Type*} [MeasurableSpace ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sInf (invariantMeasureRatios T φ ψ)

lemma invRatioInf_def {ι : Type*} [MeasurableSpace ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) :
    invRatioInf T φ ψ = sInf (invariantMeasureRatios T φ ψ) := rfl

/-- Supremum of invariant-measure ratios `∫ ψ ∂ν / ∫ φ ∂ν` over all
`oneSidedMarkovShift T`-invariant probability measures `ν`. -/
@[expose] noncomputable def invRatioSup {ι : Type*} [MeasurableSpace ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sSup (invariantMeasureRatios T φ ψ)

lemma invRatioSup_def {ι : Type*} [MeasurableSpace ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) :
    invRatioSup T φ ψ = sSup (invariantMeasureRatios T φ ψ) := rfl

/-- Uniform negative upper bound on `∫ φ dν` and uniform bound on `|(∫ ψ dν)/(∫ φ dν)|`
over all probability measures `ν` when `φ < 0`. -/
lemma invariantMeasureRatios_bdd {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} {ρ : ℝ} (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ x, φ x ≤ -δ) ∧
      ∀ {ν : Measure (OneSidedMarkovSpace T)}, IsProbabilityMeasure ν →
        ∫ x, φ x ∂ν ≤ -δ ∧ |(∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν)| ≤ oneSidedSupNorm ψ / δ := by
  obtain ⟨δ, hδ, hφ_le⟩ := exists_neg_upper_of_isOneSidedHolder_neg hρ1 hφ hφ_neg
  refine ⟨δ, hδ, hφ_le, fun {ν} hprob ↦ ?_⟩
  have hIφ : ∫ x, φ x ∂ν ≤ -δ := by
    have hint := integral_mono (hφ.integrable hρ1 ν) (integrable_const _) hφ_le
    simpa [probReal_univ] using hint
  have hIψ : |∫ x, ψ x ∂ν| ≤ oneSidedSupNorm ψ := by
    have hle : |∫ x, ψ x ∂ν| ≤ ∫ x, |ψ x| ∂ν := abs_integral_le_integral_abs
    have hbdd : ∫ x, |ψ x| ∂ν ≤ ∫ _x : OneSidedMarkovSpace T, oneSidedSupNorm ψ ∂ν :=
      integral_mono (hψ.integrable hρ1 ν).abs (integrable_const _)
        (abs_apply_le_oneSidedSupNorm hψ)
    simpa [probReal_univ] using hle.trans hbdd
  have hneg : ∫ x, φ x ∂ν < 0 := by linarith
  have habs_den : δ ≤ |∫ x, φ x ∂ν| := by rw [abs_of_neg hneg]; linarith
  have hratio : |(∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν)| ≤ oneSidedSupNorm ψ / δ := by
    rw [abs_div]
    exact div_le_div₀ (oneSidedSupNorm_nonneg ψ) hIψ hδ habs_den
  exact ⟨hIφ, hratio⟩

/-- Nonemptiness and boundedness above and below of `invariantMeasureRatios T φ ψ`. -/
lemma invariantMeasureRatios_nonempty_bddBelow_bddAbove
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    (invariantMeasureRatios T φ ψ).Nonempty ∧
      BddBelow (invariantMeasureRatios T φ ψ) ∧
      BddAbove (invariantMeasureRatios T φ ψ) := by
  obtain ⟨ν₀, ⟨hprob₀, hmp₀, _⟩, _⟩ := existsUnique_oneSided_equilibrium hprim hρ0 hρ1 hφ
  obtain ⟨δ, _, _, hbd⟩ := invariantMeasureRatios_bdd hρ1 hφ hψ hφ_neg
  refine ⟨⟨_, ν₀, hprob₀, hmp₀, rfl⟩,
    ⟨-(oneSidedSupNorm ψ / δ), fun r ⟨_, hprob, _, hr⟩ ↦ hr ▸ (abs_le.mp (hbd hprob).2).1⟩,
    ⟨oneSidedSupNorm ψ / δ, fun r ⟨_, hprob, _, hr⟩ ↦ hr ▸ (abs_le.mp (hbd hprob).2).2⟩⟩

/-- Ordering `invRatioInf T φ ψ ≤ invRatioSup T φ ψ` on primitive SFTs. -/
theorem invRatioInf_le_invRatioSup
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    invRatioInf T φ ψ ≤ invRatioSup T φ ψ := by
  obtain ⟨⟨r, hr⟩, hbb, hba⟩ :=
    invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρ0 hρ1 hφ hψ hφ_neg
  exact (csInf_le hbb hr).trans (le_csSup hba hr)

private lemma fullRel_birkhoffRatio_isBoundedUnder {ι : Type*} {ρ : ℝ}
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    {δ : ℝ} (hδ : 0 < δ) (hφ_le : ∀ x, φ x ≤ -δ) (x₀ : OneSidedMarkovSpace (FullRel ι)) :
    let r : ℕ → ℝ := fun n ↦
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n x₀ /
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ n x₀
    (∀ n ≥ 1, |r n| ≤ oneSidedSupNorm ψ / δ) ∧
      atTop.IsBoundedUnder (· ≤ ·) r ∧ atTop.IsBoundedUnder (· ≥ ·) r := by
  set σ := oneSidedMarkovShift (FullRel ι)
  intro r
  have hbd : ∀ n ≥ 1, |r n| ≤ oneSidedSupNorm ψ / δ := fun n hn ↦ by
    have hSφ_le : birkhoffSum σ φ n x₀ ≤ -(n : ℝ) * δ := by
      rw [birkhoffSum]
      exact (Finset.sum_le_sum fun k _ ↦ hφ_le _).trans_eq (by simp)
    have hSψ_le : |birkhoffSum σ ψ n x₀| ≤ (n : ℝ) * oneSidedSupNorm ψ := by
      rw [birkhoffSum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ abs_apply_le_oneSidedSupNorm hψ _).trans_eq (by simp))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have habs_den : (n : ℝ) * δ ≤ |birkhoffSum σ φ n x₀| := by
      rw [abs_of_neg (by linarith [mul_pos hn_pos hδ])]; linarith
    exact (abs_div _ _).trans_le
      ((div_le_div₀ (by positivity [oneSidedSupNorm_nonneg ψ]) hSψ_le
        (mul_pos hn_pos hδ) habs_den).trans_eq (mul_div_mul_left _ _ hn_pos.ne'))
  exact ⟨hbd, ⟨oneSidedSupNorm ψ / δ, eventually_atTop.mpr ⟨1, fun n hn ↦
      (le_abs_self _).trans (hbd n hn)⟩⟩,
    ⟨-(oneSidedSupNorm ψ / δ),
      eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_le.mp (hbd n hn)).1⟩⟩⟩

/-- Periodic SFT sequence obtained by repeating a nonempty cyclically `T`-admissible word
`w : Fin l → ι`. -/
@[expose] def periodicMarkovSeq {ι : Type*} {T : ι → ι → Prop} {l : ℕ} (hl : 0 < l)
    (w : Fin l → ι) (hw : ∀ j : Fin l, T (w j) (w ⟨(j.1 + 1) % l, Nat.mod_lt _ hl⟩)) :
    OneSidedMarkovSpace T :=
  ⟨fun k ↦ w ⟨k % l, Nat.mod_lt k hl⟩, fun k ↦ by
    simpa [Nat.mod_add_mod] using hw ⟨k % l, Nat.mod_lt k hl⟩⟩

lemma periodicMarkovSeq_def {ι : Type*} {T : ι → ι → Prop} {l : ℕ} (hl : 0 < l) (w : Fin l → ι)
    (hw : ∀ j : Fin l, T (w j) (w ⟨(j.1 + 1) % l, Nat.mod_lt _ hl⟩)) :
    periodicMarkovSeq hl w hw =
      ⟨fun k ↦ w ⟨k % l, Nat.mod_lt k hl⟩, fun k ↦ by
        simpa [Nat.mod_add_mod] using hw ⟨k % l, Nat.mod_lt k hl⟩⟩ := rfl

@[simp, grind =] lemma periodicMarkovSeq_val_apply {ι : Type*} {T : ι → ι → Prop}
    {l : ℕ} (hl : 0 < l) (w : Fin l → ι)
    (hw : ∀ j : Fin l, T (w j) (w ⟨(j.1 + 1) % l, Nat.mod_lt _ hl⟩)) (k : ℕ) :
    (periodicMarkovSeq hl w hw).1 k = w ⟨k % l, Nat.mod_lt k hl⟩ := rfl

/-- `periodicMarkovSeq hl w hw` is a periodic point of period `l` under `oneSidedMarkovShift T`. -/
theorem isPeriodicPt_periodicMarkovSeq {ι : Type*} {T : ι → ι → Prop} {l : ℕ} (hl : 0 < l)
    (w : Fin l → ι) (hw : ∀ j : Fin l, T (w j) (w ⟨(j.1 + 1) % l, Nat.mod_lt _ hl⟩)) :
    Function.IsPeriodicPt (oneSidedMarkovShift T) l (periodicMarkovSeq hl w hw) := by
  ext k
  simp [oneSidedMarkovShift_iterate_val_apply, Nat.add_mod_right]

/-- Compatibility of `periodicMarkovSeq` with `periodicSeq` on the full shift `FullRel ι`. -/
lemma periodicMarkovSeq_fullRel_eq_periodicSeq {ι : Type*} {l : ℕ} (hl : 0 < l) (w : Fin l → ι) :
    periodicMarkovSeq (T := FullRel ι) hl w (fun _ ↦ trivial) = periodicSeq hl w := by
  ext k
  rfl

/-- Periodic-orbit Birkhoff ratios along any cyclically `T`-admissible periodic word belong to
`invariantMeasureRatios T φ ψ`. -/
theorem periodic_measure_mem_invariantRatios
    {ι : Type*} [MeasurableSpace ι] {T : ι → ι → Prop}
    {φ ψ : OneSidedMarkovSpace T → ℝ}
    (hφ_m : Measurable φ) (hψ_m : Measurable ψ)
    {l : ℕ} (hl : 0 < l) (w : Fin l → ι)
    (hw : ∀ j : Fin l, T (w j) (w ⟨(j.1 + 1) % l, Nat.mod_lt _ hl⟩)) :
    (birkhoffSum (oneSidedMarkovShift T) ψ l (periodicMarkovSeq hl w hw) /
        birkhoffSum (oneSidedMarkovShift T) φ l (periodicMarkovSeq hl w hw)) ∈
      invariantMeasureRatios T φ ψ := by
  set σ := oneSidedMarkovShift T
  let x₀ := periodicMarkovSeq hl w hw
  let μsum : Measure (OneSidedMarkovSpace T) :=
    Measure.sum (fun k : Fin l ↦ Measure.dirac (σ^[k.1] x₀))
  let ν : Measure (OneSidedMarkovSpace T) := (l : ℝ≥0∞)⁻¹ • μsum
  have hl_ne0 : (l : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hl_ne_top : (l : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top l
  have hν_univ : ν Set.univ = 1 := by
    simp [ν, μsum, Finset.card_univ, nsmul_eq_mul,
      ENNReal.inv_mul_cancel hl_ne0 hl_ne_top]
  have hprob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hσ_meas : Measurable σ := measurable_oneSidedMarkovShift T
  have hper : σ^[l] x₀ = x₀ := isPeriodicPt_periodicMarkovSeq hl w hw
  have hmap : Measure.map σ ν = ν := by
    ext s hs
    rw [Measure.map_apply hσ_meas hs]
    simp only [ν, μsum, smul_apply, Measure.sum_apply _ (hσ_meas hs),
      Measure.sum_apply _ hs, tsum_fintype, smul_eq_mul]
    congr 1
    have hshift : ∑ k : Fin l, Measure.dirac (σ^[k.1] x₀) (σ ⁻¹' s) =
        ∑ k : Fin l, Measure.dirac (σ^[k.1 + 1] x₀) s := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Measure.map_apply hσ_meas hs, Measure.map_dirac' hσ_meas, Function.iterate_succ_apply']
    have hrange : ∑ k : Fin l, Measure.dirac (σ^[k.1 + 1] x₀) s =
        ∑ k ∈ Finset.range l, Measure.dirac (σ^[k + 1] x₀) s :=
      Fin.sum_univ_eq_sum_range (fun j ↦ Measure.dirac (σ^[j + 1] x₀) s) l
    have hrange0 : ∑ k : Fin l, Measure.dirac (σ^[k.1] x₀) s =
        ∑ k ∈ Finset.range l, Measure.dirac (σ^[k] x₀) s :=
      Fin.sum_univ_eq_sum_range (fun j ↦ Measure.dirac (σ^[j] x₀) s) l
    rw [hshift, hrange, hrange0]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [hm, Finset.sum_range_succ, Finset.sum_range_succ',
      Function.iterate_zero_apply, ← Nat.succ_eq_add_one, ← hm, hper]
  have hmp : MeasurePreserving σ ν ν := ⟨hσ_meas, hmap⟩
  have hint (f : OneSidedMarkovSpace T → ℝ) (hf : Measurable f) :
      ∫ x, f x ∂ν = (l : ℝ)⁻¹ * birkhoffSum σ f l x₀ := by
    have h_int_sum : Integrable f μsum :=
      integrable_sum_measure_iff.mpr
        ⟨fun k ↦ ⟨hf.aestronglyMeasurable, by
          rw [HasFiniteIntegral, lintegral_dirac' _ hf.eNorm]
          exact eNorm_lt_top⟩, Summable.of_finite⟩
    have h_sum := integral_sum_measure h_int_sum
    rw [show ν = (l : ℝ≥0∞)⁻¹ • μsum from rfl, integral_smul_measure, h_sum,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, tsum_fintype]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ∫ x, f x ∂Measure.dirac (σ^[j] x₀)) l, birkhoffSum]
    exact Finset.sum_congr rfl fun k _ ↦ integral_dirac' f (σ^[k] x₀) hf.stronglyMeasurable
  refine ⟨ν, hprob, hmp, ?_⟩
  rw [hint ψ hψ_m, hint φ hφ_m]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  rw [mul_div_mul_left _ _ (inv_ne_zero hl0)]

private lemma ae_subseq_birkhoff_of_l1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : ℕ → α → ℝ}
    (hf_meas : ∀ n, Measurable (f n)) (hg_meas : ∀ n, Measurable (g n))
    {f₀ g₀ : α → ℝ} (hf₀_meas : Measurable f₀) (hg₀_meas : Measurable g₀)
    (hf_int : ∀ n, Integrable (fun x ↦ |f n x - f₀ x|) μ)
    (hg_int : ∀ n, Integrable (fun x ↦ |g n x - g₀ x|) μ)
    (hf_tend : Tendsto (fun n ↦ ∫ x, |f n x - f₀ x| ∂μ) atTop (𝓝 0))
    (hg_tend : Tendsto (fun n ↦ ∫ x, |g n x - g₀ x| ∂μ) atTop (𝓝 0)) :
    ∃ (ns : ℕ → ℕ), StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (f₀ x)) ∧
        Tendsto (fun k ↦ g (ns k) x) atTop (𝓝 (g₀ x)) := by
  let err (n : ℕ) (x : α) : ℝ := |f n x - f₀ x| + |g n x - g₀ x|
  have herr_tend : Tendsto (fun n ↦ ∫ x, err n x ∂μ) atTop (𝓝 0) := by
    have hsum : (fun n ↦ ∫ x, err n x ∂μ) =
        fun n ↦ (∫ x, |f n x - f₀ x| ∂μ) + (∫ x, |g n x - g₀ x| ∂μ) := funext fun n ↦
      integral_add (hf_int n) (hg_int n)
    rw [hsum]
    simpa using hf_tend.add hg_tend
  have hpick : ∀ k : ℕ, ∃ N : ℕ, ∫ x, err N x ∂μ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hlt := herr_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ k))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
    exact ⟨N, hN N le_rfl⟩
  choose N0 hN0 using hpick
  have hpick_mono : ∀ (k : ℕ) (prev : ℕ), ∃ M : ℕ, prev < M ∧ ∫ x, err M x ∂μ < (1 / 2 : ℝ) ^ k :=
    fun k prev ↦ by
      have hlt := herr_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ k))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
      exact ⟨max N (prev + 1), by omega, hN _ (le_max_left _ _)⟩
  let ns : ℕ → ℕ := Nat.rec (N0 0) fun k prev ↦ (hpick_mono (k + 1) prev).choose
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦
    (hpick_mono (k + 1) (ns k)).choose_spec.1
  have hns_bound : ∀ k : ℕ, ∫ x, err (ns k) x ∂μ < (1 / 2 : ℝ) ^ k := fun k ↦ by
    cases k with
    | zero => exact hN0 0
    | succ k => exact (hpick_mono (k + 1) (ns k)).choose_spec.2
  have herr_meas (n : ℕ) : Measurable (err n) :=
    (continuous_abs.measurable.comp ((hf_meas n).sub hf₀_meas)).add
      (continuous_abs.measurable.comp ((hg_meas n).sub hg₀_meas))
  have herr_lint (k : ℕ) :
      ∫⁻ x, ENNReal.ofReal (err (ns k) x) ∂μ ≤ ENNReal.ofReal ((1 / 2) ^ k) := by
    have hnonneg : 0 ≤ᵐ[μ] err (ns k) := Eventually.of_forall fun x ↦ by positivity [err]
    have hint_err : Integrable (err (ns k)) μ := (hf_int (ns k)).add (hg_int (ns k))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_err hnonneg]
    exact ENNReal.ofReal_le_ofReal (hns_bound k).le
  have htsum_lt : ∫⁻ x, (∑' k : ℕ, ENNReal.ofReal (err (ns k) x)) ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (herr_meas (ns k)).ennreal_ofReal.aemeasurable]
    have hsum_le : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (err (ns k) x) ∂μ) ≤
        ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
      tsum_le_tsum herr_lint
    have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) < ⊤ := by
      have hs : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
      exact ENNReal.ofReal_lt_top
    exact hsum_le.trans_lt hgeom
  have hae_fin : ∀ᵐ x ∂μ, (∑' k : ℕ, ENNReal.ofReal (err (ns k) x)) ≠ ⊤ :=
    (ae_lt_top (Measurable.tsum fun k ↦ (herr_meas (ns k)).ennreal_ofReal) htsum_lt.ne).mono
      fun _ h ↦ h.ne
  refine ⟨ns, hns_mono, hae_fin.mono fun x hx ↦ ?_⟩
  have htend0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (err (ns k) x)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx
  have htend_real : Tendsto (fun k : ℕ ↦ err (ns k) x) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend0
    simp only [Function.comp_def, ENNReal.toReal_zero] at h
    exact h.congr fun k ↦ ENNReal.toReal_ofReal (by positivity [err])
  have hf_sub : Tendsto (fun k ↦ |f (ns k) x - f₀ x|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun k ↦ le_add_of_nonneg_right (abs_nonneg _)) htend_real
  have hg_sub : Tendsto (fun k ↦ |g (ns k) x - g₀ x|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun k ↦ le_add_of_nonneg_left (abs_nonneg _)) htend_real
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hf_sub),
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hg_sub)⟩

private lemma birkhoffRatio_le_invariant_ratio
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ : ℝ} (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0)
    {ν : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν ν) :
    birkhoffRatioLower φ ψ ≤ (∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) ∧
      (∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) ≤ birkhoffRatioUpper φ ψ := by
  set σ := oneSidedMarkovShift (FullRel ι)
  obtain ⟨δ, hδ, hφ_le, hbd⟩ := invariantMeasureRatios_bdd hρ1 hφ hψ hφ_neg
  have hIφ_neg : ∫ x, φ x ∂ν < 0 := by linarith [(hbd ‹IsProbabilityMeasure ν›).1]
  have hφ_m : Measurable φ := hφ.measurable hρ1
  have hψ_m : Measurable ψ := hψ.measurable hρ1
  have hφ_mem : MemLp φ 2 ν := MemLp.of_bound hφ_m.aestronglyMeasurable (oneSidedSupNorm φ)
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_apply_le_oneSidedSupNorm hφ x)
  have hψ_mem : MemLp ψ 2 ν := MemLp.of_bound hψ_m.aestronglyMeasurable (oneSidedSupNorm ψ)
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_apply_le_oneSidedSupNorm hψ x)
  have hφ_tend := TauCeti.Probability.tendsto_integral_abs_birkhoffAverage_sub_condExp σ hmp hφ_mem
  have hψ_tend := TauCeti.Probability.tendsto_integral_abs_birkhoffAverage_sub_condExp σ hmp hψ_mem
  let φ_bar := ν[φ | MeasurableSpace.invariants σ]
  let ψ_bar := ν[ψ | MeasurableSpace.invariants σ]
  have hσ_meas : Measurable σ := measurable_oneSidedMarkovShift (FullRel ι)
  have hba_meas (g : OneSidedMarkovSpace (FullRel ι) → ℝ) (hg : Measurable g) (n : ℕ) :
      Measurable (birkhoffAverage ℝ σ g n) := by
    have heq : birkhoffAverage ℝ σ g n =
        fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (σ^[k] x) := by
      ext x; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [heq]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ hg.comp (hσ_meas.iterate k))
  have hφ_bar_m : Measurable φ_bar :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.invariants σ)).measurable.mono
      (MeasurableSpace.invariants_le σ) le_rfl
  have hψ_bar_m : Measurable ψ_bar :=
    (stronglyMeasurable_condExp (m := MeasurableSpace.invariants σ)).measurable.mono
      (MeasurableSpace.invariants_le σ) le_rfl
  have hba_int (g : OneSidedMarkovSpace (FullRel ι) → ℝ) (hg : Integrable g ν) (n : ℕ) :
      Integrable (birkhoffAverage ℝ σ g n) ν := by
    have hsum_int : ∀ m : ℕ, Integrable (fun x ↦ ∑ k ∈ Finset.range m, g (σ^[k] x)) ν := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((hmp.iterate k).integrable_comp_of_integrable hg)
    have heq : birkhoffAverage ℝ σ g n =
        fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (σ^[k] x) := by
      ext x; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
    rw [heq]
    exact Integrable.const_mul (hsum_int n) _
  obtain ⟨ns, hns_mono, hae⟩ := ae_subseq_birkhoff_of_l1
    (hba_meas φ hφ_m) (hba_meas ψ hψ_m) hφ_bar_m hψ_bar_m
    (fun n ↦ ((hba_int φ (hφ.integrable hρ1 ν) n).sub integrable_condExp).abs)
    (fun n ↦ ((hba_int ψ (hψ.integrable hρ1 ν) n).sub integrable_condExp).abs)
    hφ_tend hψ_tend
  have hlow_bdd : BddBelow (Set.range fun x₀ : OneSidedMarkovSpace (FullRel ι) ↦
      Filter.liminf (fun n : ℕ ↦ birkhoffSum σ ψ n x₀ / birkhoffSum σ φ n x₀) atTop) := by
    refine ⟨-(oneSidedSupNorm ψ / δ), ?_⟩
    rintro _ ⟨x₀, rfl⟩
    have hpr := fullRel_birkhoffRatio_isBoundedUnder hψ hδ hφ_le x₀
    exact le_liminf_of_le hpr.2.1.isCoboundedUnder_ge (eventually_atTop.mpr ⟨1, fun n hn ↦
      (abs_le.mp (hpr.1 n hn)).1⟩)
  have hup_bdd : BddAbove (Set.range fun x₀ : OneSidedMarkovSpace (FullRel ι) ↦
      Filter.limsup (fun n : ℕ ↦ birkhoffSum σ ψ n x₀ / birkhoffSum σ φ n x₀) atTop) := by
    refine ⟨oneSidedSupNorm ψ / δ, ?_⟩
    rintro _ ⟨x₀, rfl⟩
    have hpr := fullRel_birkhoffRatio_isBoundedUnder hψ hδ hφ_le x₀
    exact limsup_le_of_le hpr.2.2.isCoboundedUnder_le (eventually_atTop.mpr ⟨1, fun n hn ↦
      (le_abs_self _).trans (hpr.1 n hn)⟩)
  have hae_ratio : ∀ᵐ x₀ ∂ν,
      birkhoffRatioLower φ ψ * (-φ_bar x₀) ≤ -ψ_bar x₀ ∧
      -ψ_bar x₀ ≤ birkhoffRatioUpper φ ψ * (-φ_bar x₀) := by
    refine hae.mono fun x₀ ⟨htφ, htψ⟩ ↦ ?_
    let r : ℕ → ℝ := fun n ↦ birkhoffSum σ ψ n x₀ / birkhoffSum σ φ n x₀
    have hpr := fullRel_birkhoffRatio_isBoundedUnder hψ hδ hφ_le x₀
    have hφ_le_ba : ∀ k ≥ 1, birkhoffAverage ℝ σ φ (ns k) x₀ ≤ -δ := fun k hk ↦ by
      have hkpos : 1 ≤ ns k := hk.trans (hns_mono.id_le k)
      have hn_pos : (0 : ℝ) < ns k := Nat.cast_pos.mpr hkpos
      rw [birkhoffAverage, smul_eq_mul, birkhoffSum]
      have hsum : ∑ i ∈ Finset.range (ns k), φ (σ^[i] x₀) ≤ (ns k : ℝ) * (-δ) :=
        (Finset.sum_le_sum fun i _ ↦ hφ_le _).trans_eq (by simp)
      nlinarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le),
        inv_mul_cancel₀ hn_pos.ne']
    have hφ_bar_le : φ_bar x₀ ≤ -δ := le_of_tendsto htφ (eventually_atTop.mpr ⟨1, hφ_le_ba⟩)
    have hφ_bar_neg : φ_bar x₀ < 0 := by linarith
    have hsub_tend : Tendsto (fun k ↦ r (ns k)) atTop (𝓝 (ψ_bar x₀ / φ_bar x₀)) := by
      have hdiv := htψ.div htφ hφ_bar_neg.ne
      refine hdiv.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      have hkpos : (ns k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hk.trans (hns_mono.id_le k)))
      dsimp only [Pi.div_apply, birkhoffAverage, smul_eq_mul, r]
      rw [mul_div_mul_left _ _ (inv_ne_zero hkpos)]
    have hratio_ge : birkhoffRatioLower φ ψ ≤ ψ_bar x₀ / φ_bar x₀ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev := hsub_tend.eventually (gt_mem_nhds (by linarith : ψ_bar x₀ / φ_bar x₀ <
        ψ_bar x₀ / φ_bar x₀ + ε))
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      have hfreq : ∃ᶠ n in atTop, r n ≤ ψ_bar x₀ / φ_bar x₀ + ε := by
        rw [frequently_atTop]
        intro N
        exact ⟨ns (max N K), (le_max_left N K).trans (hns_mono.id_le _),
          (hK _ (le_max_right N K)).le⟩
      have hinf : birkhoffRatioLower φ ψ ≤ Filter.liminf r atTop := by
        rw [birkhoffRatioLower_def]
        exact csInf_le hlow_bdd ⟨x₀, rfl⟩
      exact hinf.trans (liminf_le_of_frequently_le hfreq hpr.2.2)
    have hratio_le : ψ_bar x₀ / φ_bar x₀ ≤ birkhoffRatioUpper φ ψ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev := hsub_tend.eventually (lt_mem_nhds (by linarith : ψ_bar x₀ / φ_bar x₀ - ε <
        ψ_bar x₀ / φ_bar x₀))
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev
      have hfreq : ∃ᶠ n in atTop, ψ_bar x₀ / φ_bar x₀ - ε ≤ r n := by
        rw [frequently_atTop]
        intro N
        exact ⟨ns (max N K), (le_max_left N K).trans (hns_mono.id_le _),
          (hK _ (le_max_right N K)).le⟩
      have hle := le_limsup_of_frequently_le hfreq hpr.2.1
      have hsup : Filter.limsup r atTop ≤ birkhoffRatioUpper φ ψ := by
        rw [birkhoffRatioUpper_def]
        exact le_csSup hup_bdd ⟨x₀, rfl⟩
      linarith
    have hneg_bar : 0 < -φ_bar x₀ := neg_pos.mpr hφ_bar_neg
    have hdiv_cancel : (ψ_bar x₀ / φ_bar x₀) * (-φ_bar x₀) = -ψ_bar x₀ := by
      field_simp [hφ_bar_neg.ne]
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hratio_ge hneg_bar.le).trans_eq hdiv_cancel
    · exact hdiv_cancel.symm.le.trans (mul_le_mul_of_nonneg_right hratio_le hneg_bar.le)
  have hL : ∫ x₀, birkhoffRatioLower φ ψ * (-φ_bar x₀) ∂ν ≤ ∫ x₀, -ψ_bar x₀ ∂ν :=
    integral_mono_ae (integrable_condExp.neg.const_mul _) integrable_condExp.neg
      (hae_ratio.mono fun _ h ↦ h.1)
  have hR : ∫ x₀, -ψ_bar x₀ ∂ν ≤ ∫ x₀, birkhoffRatioUpper φ ψ * (-φ_bar x₀) ∂ν :=
    integral_mono_ae integrable_condExp.neg (integrable_condExp.neg.const_mul _)
      (hae_ratio.mono fun _ h ↦ h.2)
  have hint_φ : ∫ x₀, φ_bar x₀ ∂ν = ∫ x, φ x ∂ν :=
    integral_condExp (MeasurableSpace.invariants_le σ)
  have hint_ψ : ∫ x₀, ψ_bar x₀ ∂ν = ∫ x, ψ x ∂ν :=
    integral_condExp (MeasurableSpace.invariants_le σ)
  rw [integral_const_mul, integral_neg, integral_neg, hint_φ, hint_ψ] at hL hR
  exact ⟨(le_div_iff_of_neg hIφ_neg).mpr (by linarith),
    (div_le_iff_of_neg hIφ_neg).mpr (by linarith)⟩

/-- On a full shift `FullRel ι`, `invRatioInf (FullRel ι) φ ψ` equals `birkhoffRatioLower φ ψ`. -/
theorem invRatioInf_fullRel_eq_birkhoffRatioLower
    {ι : Type*} [Finite ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) :
    invRatioInf (FullRel ι) φ ψ = birkhoffRatioLower φ ψ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  obtain ⟨⟨r₀, hr₀⟩, hbb, _⟩ :=
    invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρ0 hρ1 hφ hψ hφ_neg
  have hge : birkhoffRatioLower φ ψ ≤ invRatioInf (FullRel ι) φ ψ := by
    refine le_csInf ⟨r₀, hr₀⟩ ?_
    rintro _ ⟨ν, hprob, hmp, rfl⟩
    exact (birkhoffRatio_le_invariant_ratio hρ1 hφ hψ hφ_neg hmp).1
  have hper_sub : periodicBirkhoffRatios φ ψ 1 ⊆ invariantMeasureRatios (FullRel ι) φ ψ := by
    rintro _ ⟨l, hl, _, w, rfl⟩
    simpa [periodicMarkovSeq_fullRel_eq_periodicSeq] using
      periodic_measure_mem_invariantRatios (hφ.measurable hρ1) (hψ.measurable hρ1)
        hl w (fun _ ↦ trivial)
  have hclos : Set.Icc (birkhoffRatioLower φ ψ) (birkhoffRatioUpper φ ψ) =
      closure (periodicBirkhoffRatios φ ψ 1) :=
    Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios hρ0 hρ1 hφ hψ hφ_neg 1
  have hmem_clos : birkhoffRatioLower φ ψ ∈ closure (periodicBirkhoffRatios φ ψ 1) := by
    rw [← hclos]
    exact ⟨le_rfl, birkhoffRatioLower_le_birkhoffRatioUpper hρ1 hφ hψ hφ_neg⟩
  have hle : invRatioInf (FullRel ι) φ ψ ≤ birkhoffRatioLower φ ψ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [Metric.mem_closure_iff] at hmem_clos
    obtain ⟨r, hr_per, hr_dist⟩ := hmem_clos ε hε
    have hr_inv : r ∈ invariantMeasureRatios (FullRel ι) φ ψ := hper_sub hr_per
    have hinf_le : invRatioInf (FullRel ι) φ ψ ≤ r := csInf_le hbb hr_inv
    rw [Real.dist_eq] at hr_dist
    linarith [(abs_lt.mp hr_dist).1]
  exact le_antisymm hle hge

/-- On a full shift `FullRel ι`, `invRatioSup (FullRel ι) φ ψ` equals `birkhoffRatioUpper φ ψ`. -/
theorem invRatioSup_fullRel_eq_birkhoffRatioUpper
    {ι : Type*} [Finite ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (hψ : IsOneSidedHolder ρ ψ) (hφ_neg : ∀ x, φ x < 0) :
    invRatioSup (FullRel ι) φ ψ = birkhoffRatioUpper φ ψ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hprim : (Matrix.transitionMatrix ℝ (FullRel ι)).IsPrimitive :=
    isPrimitive_transitionMatrix_fullRel
  obtain ⟨⟨r₀, hr₀⟩, _, hba⟩ :=
    invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρ0 hρ1 hφ hψ hφ_neg
  have hle : invRatioSup (FullRel ι) φ ψ ≤ birkhoffRatioUpper φ ψ := by
    refine csSup_le ⟨r₀, hr₀⟩ ?_
    rintro _ ⟨ν, hprob, hmp, rfl⟩
    exact (birkhoffRatio_le_invariant_ratio hρ1 hφ hψ hφ_neg hmp).2
  have hper_sub : periodicBirkhoffRatios φ ψ 1 ⊆ invariantMeasureRatios (FullRel ι) φ ψ := by
    rintro _ ⟨l, hl, _, w, rfl⟩
    simpa [periodicMarkovSeq_fullRel_eq_periodicSeq] using
      periodic_measure_mem_invariantRatios (hφ.measurable hρ1) (hψ.measurable hρ1)
        hl w (fun _ ↦ trivial)
  have hclos : Set.Icc (birkhoffRatioLower φ ψ) (birkhoffRatioUpper φ ψ) =
      closure (periodicBirkhoffRatios φ ψ 1) :=
    Icc_birkhoffRatio_eq_closure_periodicBirkhoffRatios hρ0 hρ1 hφ hψ hφ_neg 1
  have hmem_clos : birkhoffRatioUpper φ ψ ∈ closure (periodicBirkhoffRatios φ ψ 1) := by
    rw [← hclos]
    exact ⟨birkhoffRatioLower_le_birkhoffRatioUpper hρ1 hφ hψ hφ_neg, le_rfl⟩
  have hge : birkhoffRatioUpper φ ψ ≤ invRatioSup (FullRel ι) φ ψ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [Metric.mem_closure_iff] at hmem_clos
    obtain ⟨r, hr_per, hr_dist⟩ := hmem_clos ε hε
    have hr_inv : r ∈ invariantMeasureRatios (FullRel ι) φ ψ := hper_sub hr_per
    have hle_sup : r ≤ invRatioSup (FullRel ι) φ ψ := le_csSup hba hr_inv
    rw [Real.dist_eq] at hr_dist
    linarith [(abs_lt.mp hr_dist).2]
  exact le_antisymm hle hge

private lemma inv_ratio_tangent_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0)
    {r : ℝ} (hr : r ∈ invariantMeasureRatios T φ ψ) (q : ℝ) :
    0 ≤ sftSlopeBeta T φ ψ q + r * q := by
  obtain ⟨ν, hprob, hmp, rfl⟩ := hr
  obtain ⟨δ, _, _, hbd⟩ := invariantMeasureRatios_bdd hρ1 hφ hψ hφ_neg
  have hIφ_neg : ∫ x, φ x ∂ν < 0 := by linarith [(hbd hprob).1]
  have hfe := measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim hρ0 hρ1
    ((hφ.smul (sftSlopeBeta T φ ψ q)).add (hψ.smul q)) hmp
  rw [sftTopologicalPressure_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q,
    measureFreeEnergy_def] at hfe
  have hlin : ∫ x, (sftSlopeBeta T φ ψ q • φ + q • ψ) x ∂ν =
      sftSlopeBeta T φ ψ q * ∫ x, φ x ∂ν + q * ∫ x, ψ x ∂ν := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add ((hφ.integrable hρ1 ν).const_mul _) ((hψ.integrable hρ1 ν).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hlin] at hfe
  have hks_nn : 0 ≤ (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) ν).toReal :=
    ENNReal.toReal_nonneg
  have hmul_le : sftSlopeBeta T φ ψ q * ∫ x, φ x ∂ν + q * ∫ x, ψ x ∂ν ≤ 0 := by linarith
  have hsub : q * ∫ x, ψ x ∂ν = ((∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) * q) * ∫ x, φ x ∂ν := by
    field_simp [hIφ_neg.ne]
  have hfac : (sftSlopeBeta T φ ψ q + (∫ x, ψ x ∂ν) / (∫ x, φ x ∂ν) * q) * ∫ x, φ x ∂ν ≤ 0 := by
    linarith
  nlinarith

private lemma neg_deriv_sftSlopeBeta_mem_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) (q : ℝ) :
    -deriv (sftSlopeBeta T φ ψ) q ∈ Set.Icc (invRatioInf T φ ψ) (invRatioSup T φ ψ) := by
  obtain ⟨_, hbb, hba⟩ :=
    invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρ0 hρ1 hφ hψ hφ_neg
  obtain ⟨ν, hprob, hmp, _, _, hderiv⟩ :=
    deriv_sftSlopeBeta_eq_neg_ratio hprim hρ0 hρ1 hφ hψ hφ_neg q
  have hmem : -deriv (sftSlopeBeta T φ ψ) q ∈ invariantMeasureRatios T φ ψ :=
    ⟨ν, hprob, hmp, by rw [hderiv]; ring⟩
  exact ⟨csInf_le hbb hmem, le_csSup hba hmem⟩

private lemma deriv_sftSlopeBeta_monotone
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    Monotone (deriv (sftSlopeBeta T φ ψ)) := by
  have hconv := convexOn_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg
  have hdiff : ∀ q, DifferentiableAt ℝ (sftSlopeBeta T φ ψ) q :=
    fun q ↦ (analyticAt_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q).differentiableAt
  have hmon := hconv.monotoneOn_deriv (fun x _ ↦ hdiff x)
  exact fun q₁ q₂ hq ↦ hmon (Set.mem_univ q₁) (Set.mem_univ q₂) hq

private lemma convexOn_le_add_deriv {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {q r : ℝ} (hq : DifferentiableAt ℝ f q) :
    f q + deriv f q * (r - q) ≤ f r := by
  rcases lt_trichotomy q r with hlt | rfl | hgt
  · have hs := hf.deriv_le_slope (Set.mem_univ q) (Set.mem_univ r) hlt hq
    rw [slope_def_field] at hs
    have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hlt.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul
    linarith
  · simp
  · have hs := hf.slope_le_deriv (Set.mem_univ r) (Set.mem_univ q) hgt hq
    rw [slope_def_field] at hs
    have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hgt.le)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at hmul
    linarith

/-- As `q → +∞`, `-deriv (sftSlopeBeta T φ ψ) q` converges to `invRatioInf T φ ψ`. -/
theorem tendsto_neg_deriv_sftSlopeBeta_atTop
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    Tendsto (fun q : ℝ ↦ -deriv (sftSlopeBeta T φ ψ) q) atTop (𝓝 (invRatioInf T φ ψ)) := by
  let β := sftSlopeBeta T φ ψ
  let g : ℝ → ℝ := fun q ↦ -deriv β q
  have hg_anti : Antitone g := (deriv_sftSlopeBeta_monotone hprim hρ0 hρ1 hφ hψ hφ_neg).neg
  have hg_ge : ∀ q, invRatioInf T φ ψ ≤ g q :=
    fun q ↦ (neg_deriv_sftSlopeBeta_mem_Icc hprim hρ0 hρ1 hφ hψ hφ_neg q).1
  have h_bdd : BddBelow (Set.range g) := ⟨invRatioInf T φ ψ, by rintro _ ⟨q, rfl⟩; exact hg_ge q⟩
  let L := ⨅ q, g q
  have ht : Tendsto g atTop (𝓝 L) := tendsto_atTop_ciInf hg_anti h_bdd
  have hL_ge : invRatioInf T φ ψ ≤ L := le_ciInf hg_ge
  have hL_le : L ≤ invRatioInf T φ ψ := by
    by_contra hlt
    have hgap : 0 < L - invRatioInf T φ ψ := sub_pos.mpr (not_le.mp hlt)
    let δ := (L - invRatioInf T φ ψ) / 2
    have hδ : 0 < δ := by positivity
    have hnb := invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρ0 hρ1 hφ hψ hφ_neg
    have h_inf_lt : invRatioInf T φ ψ < invRatioInf T φ ψ + δ := by dsimp [δ]; linarith
    obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff hnb.2.1 hnb.1).mp h_inf_lt
    have hr_le : ∀ q : ℝ, r + δ ≤ g q := fun q ↦ by
      have h1 : L ≤ g q := ciInf_le h_bdd q
      have h2 : r + δ < L := by dsimp [δ] at hr_lt ⊢; linarith
      linarith
    have hderiv_le : ∀ q : ℝ, deriv β q ≤ -(r + δ) := fun q ↦ by
      have := hr_le q; dsimp [g] at this; linarith
    have hdiff : ∀ q : ℝ, DifferentiableAt ℝ β q :=
      fun q ↦ (analyticAt_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q).differentiableAt
    let Q := max (1 : ℝ) ((|β 0| + 1) / δ)
    have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope β (deriv β) hQ_pos
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt) (fun x _ ↦ (hdiff x).hasDerivAt)
    rw [sub_zero] at hc
    have h_diff_eq : β Q - β 0 = deriv β c * Q := (div_eq_iff hQ_pos.ne').mp hc.symm
    have hslope : β Q - β 0 ≤ -(r + δ) * Q :=
      h_diff_eq ▸ mul_le_mul_of_nonneg_right (hderiv_le c) hQ_pos.le
    have hQδ : |β 0| + 1 ≤ δ * Q := by
      rw [mul_comm, ← div_le_iff₀ hδ]; exact le_max_right _ _
    have hneg_tan : β Q + r * Q < 0 := by linarith [le_abs_self (β 0)]
    exact hneg_tan.not_ge (inv_ratio_tangent_nonneg hprim hρ0 hρ1 hφ hψ hφ_neg hr_mem Q)
  rwa [← le_antisymm hL_le hL_ge]

/-- As `q → -∞`, `-deriv (sftSlopeBeta T φ ψ) q` converges to `invRatioSup T φ ψ`. -/
theorem tendsto_neg_deriv_sftSlopeBeta_atBot
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    Tendsto (fun q : ℝ ↦ -deriv (sftSlopeBeta T φ ψ) q) atBot (𝓝 (invRatioSup T φ ψ)) := by
  let β := sftSlopeBeta T φ ψ
  let g : ℝ → ℝ := fun q ↦ -deriv β q
  have hg_anti : Antitone g := (deriv_sftSlopeBeta_monotone hprim hρ0 hρ1 hφ hψ hφ_neg).neg
  have hg_le : ∀ q, g q ≤ invRatioSup T φ ψ :=
    fun q ↦ (neg_deriv_sftSlopeBeta_mem_Icc hprim hρ0 hρ1 hφ hψ hφ_neg q).2
  have h_bdd : BddAbove (Set.range g) := ⟨invRatioSup T φ ψ, by rintro _ ⟨q, rfl⟩; exact hg_le q⟩
  let M := ⨆ q, g q
  have ht : Tendsto g atBot (𝓝 M) := by
    have hmon : Monotone (fun q : ℝ ↦ g (-q)) := fun a b hab ↦ hg_anti (neg_le_neg hab)
    have h_bdd' : BddAbove (Set.range (fun q : ℝ ↦ g (-q))) :=
      ⟨invRatioSup T φ ψ, by rintro _ ⟨q, rfl⟩; exact hg_le (-q)⟩
    have ht' : Tendsto (fun q : ℝ ↦ g (-q)) atTop (𝓝 (⨆ q, g (-q))) :=
      tendsto_atTop_ciSup hmon h_bdd'
    have hsup_eq : (⨆ q : ℝ, g (-q)) = M := by
      refine le_antisymm (ciSup_le fun q ↦ le_ciSup h_bdd (-q)) (ciSup_le fun q ↦ ?_)
      simpa using le_ciSup h_bdd' (-q)
    rw [hsup_eq] at ht'
    simpa [Function.comp_def] using ht'.comp tendsto_neg_atBot_atTop
  have hM_le : M ≤ invRatioSup T φ ψ := ciSup_le hg_le
  have hM_ge : invRatioSup T φ ψ ≤ M := by
    by_contra hlt
    have hgap : 0 < invRatioSup T φ ψ - M := sub_pos.mpr (not_le.mp hlt)
    let δ := (invRatioSup T φ ψ - M) / 2
    have hδ : 0 < δ := by positivity
    have hnb := invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρ0 hρ1 hφ hψ hφ_neg
    have h_lt_sup : invRatioSup T φ ψ - δ < invRatioSup T φ ψ := by dsimp [δ]; linarith
    obtain ⟨r, hr_mem, hr_gt⟩ := (lt_csSup_iff hnb.2.2 hnb.1).mp h_lt_sup
    have hr_ge : ∀ q : ℝ, g q ≤ r - δ := fun q ↦ by
      have h1 : g q ≤ M := le_ciSup h_bdd q
      have h2 : M < r - δ := by dsimp [δ] at hr_gt ⊢; linarith
      linarith
    have hderiv_ge : ∀ q : ℝ, -(r - δ) ≤ deriv β q := fun q ↦ by
      have := hr_ge q; dsimp [g] at this; linarith
    have hdiff : ∀ q : ℝ, DifferentiableAt ℝ β q :=
      fun q ↦ (analyticAt_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q).differentiableAt
    let Q := max (1 : ℝ) ((|β 0| + 1) / δ)
    have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope β (deriv β) (neg_lt_zero.mpr hQ_pos)
      (fun x _ ↦ (hdiff x).continuousAt.continuousWithinAt) (fun x _ ↦ (hdiff x).hasDerivAt)
    rw [sub_neg_eq_add, zero_add] at hc
    have h_diff_eq : β 0 - β (-Q) = deriv β c * Q := (div_eq_iff hQ_pos.ne').mp hc.symm
    have hslope : -(r - δ) * Q ≤ β 0 - β (-Q) :=
      h_diff_eq ▸ mul_le_mul_of_nonneg_right (hderiv_ge c) hQ_pos.le
    have hQδ : |β 0| + 1 ≤ δ * Q := by
      rw [mul_comm, ← div_le_iff₀ hδ]; exact le_max_right _ _
    have hneg_tan : β (-Q) + r * (-Q) < 0 := by linarith [le_abs_self (β 0)]
    exact hneg_tan.not_ge (inv_ratio_tangent_nonneg hprim hρ0 hρ1 hφ hψ hφ_neg hr_mem (-Q))
  rwa [← le_antisymm hM_le hM_ge]

/-- Legendre conjugate `β*(α) := inf_{q ∈ ℝ} (β(q) + α q)` of `sftSlopeBeta T φ ψ`. -/
@[expose] noncomputable def sftBetaStar {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) (α : ℝ) : ℝ :=
  sInf (Set.range fun q : ℝ ↦ sftSlopeBeta T φ ψ q + α * q)

lemma sftBetaStar_def {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (φ ψ : OneSidedMarkovSpace T → ℝ) (α : ℝ) :
    sftBetaStar T φ ψ α = sInf (Set.range fun q : ℝ ↦ sftSlopeBeta T φ ψ q + α * q) := rfl

private lemma sftSlopeBeta_add_mul_nonneg_of_mem_Icc
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0)
    {α : ℝ} (hα : α ∈ Set.Icc (invRatioInf T φ ψ) (invRatioSup T φ ψ)) (q : ℝ) :
    0 ≤ sftSlopeBeta T φ ψ q + α * q := by
  have hnb := invariantMeasureRatios_nonempty_bddBelow_bddAbove hprim hρ0 hρ1 hφ hψ hφ_neg
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hεq : 0 < ε / (-q) := div_pos hε (neg_pos.mpr hq_neg)
    obtain ⟨r, hr_mem, hr_gt⟩ := (lt_csSup_iff hnb.2.2 hnb.1).mp
      (by linarith : invRatioSup T φ ψ - ε / (-q) < invRatioSup T φ ψ)
    have htan := inv_ratio_tangent_nonneg hprim hρ0 hρ1 hφ hψ hφ_neg hr_mem q
    have hr_lo : α - ε / (-q) < r := lt_of_le_of_lt (sub_le_sub_right hα.2 _) hr_gt
    have hmul : r * q < (α - ε / (-q)) * q := mul_lt_mul_of_neg_right hr_lo hq_neg
    have heq : (α - ε / (-q)) * q = α * q + ε := by field_simp [hq_neg.ne]; ring
    linarith
  · obtain ⟨r, hr_mem⟩ := hnb.1
    simpa using inv_ratio_tangent_nonneg hprim hρ0 hρ1 hφ hψ hφ_neg hr_mem 0
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hεq : 0 < ε / q := div_pos hε hq_pos
    obtain ⟨r, hr_mem, hr_lt⟩ := (csInf_lt_iff hnb.2.1 hnb.1).mp
      (by linarith : invRatioInf T φ ψ < invRatioInf T φ ψ + ε / q)
    have htan := inv_ratio_tangent_nonneg hprim hρ0 hρ1 hφ hψ hφ_neg hr_mem q
    have hr_hi : r < α + ε / q := by linarith [hα.1]
    have hmul : r * q < (α + ε / q) * q := mul_lt_mul_of_pos_right hr_hi hq_pos
    have heq : (α + ε / q) * q = α * q + ε := by field_simp [hq_pos.ne']
    linarith

/-- Nonnegativity of `sftBetaStar T φ ψ` on `[invRatioInf T φ ψ, invRatioSup T φ ψ]`. -/
theorem sftBetaStar_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0)
    {α : ℝ} (hα : α ∈ Set.Icc (invRatioInf T φ ψ) (invRatioSup T φ ψ)) :
    0 ≤ sftBetaStar T φ ψ α := by
  rw [sftBetaStar_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  exact sftSlopeBeta_add_mul_nonneg_of_mem_Icc hprim hρ0 hρ1 hφ hψ hφ_neg hα q

/-- Concavity of `sftBetaStar T φ ψ` on `[invRatioInf T φ ψ, invRatioSup T φ ψ]`. -/
theorem concaveOn_sftBetaStar
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    ConcaveOn ℝ (Set.Icc (invRatioInf T φ ψ) (invRatioSup T φ ψ)) (sftBetaStar T φ ψ) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro α₁ hα₁ α₂ hα₂ a b ha hb hab
  let α := a * α₁ + b * α₂
  have hbdd₁ : BddBelow (Set.range fun q : ℝ ↦ sftSlopeBeta T φ ψ q + α₁ * q) := ⟨0, by
    rintro _ ⟨q, rfl⟩
    exact sftSlopeBeta_add_mul_nonneg_of_mem_Icc hprim hρ0 hρ1 hφ hψ hφ_neg hα₁ q⟩
  have hbdd₂ : BddBelow (Set.range fun q : ℝ ↦ sftSlopeBeta T φ ψ q + α₂ * q) := ⟨0, by
    rintro _ ⟨q, rfl⟩
    exact sftSlopeBeta_add_mul_nonneg_of_mem_Icc hprim hρ0 hρ1 hφ hψ hφ_neg hα₂ q⟩
  change a * sftBetaStar T φ ψ α₁ + b * sftBetaStar T φ ψ α₂ ≤ sftBetaStar T φ ψ α
  rw [sftBetaStar_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨q, rfl⟩
  have h1 : sftBetaStar T φ ψ α₁ ≤ sftSlopeBeta T φ ψ q + α₁ * q := csInf_le hbdd₁ ⟨q, rfl⟩
  have h2 : sftBetaStar T φ ψ α₂ ≤ sftSlopeBeta T φ ψ q + α₂ * q := csInf_le hbdd₂ ⟨q, rfl⟩
  have hmul : a * sftBetaStar T φ ψ α₁ + b * sftBetaStar T φ ψ α₂ ≤
      a * (sftSlopeBeta T φ ψ q + α₁ * q) + b * (sftSlopeBeta T φ ψ q + α₂ * q) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlin : a * (sftSlopeBeta T φ ψ q + α₁ * q) + b * (sftSlopeBeta T φ ψ q + α₂ * q) =
      sftSlopeBeta T φ ψ q + α * q := by
    calc a * (sftSlopeBeta T φ ψ q + α₁ * q) + b * (sftSlopeBeta T φ ψ q + α₂ * q)
        = (a + b) * sftSlopeBeta T φ ψ q + (a * α₁ + b * α₂) * q := by ring
      _ = sftSlopeBeta T φ ψ q + α * q := by rw [hab, one_mul]
  exact hmul.trans_eq hlin

private lemma concaveOn_endpoint_lower_bound {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {e m x : ℝ} (he : e ∈ s) (hm : m ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : (1 - t) * e + t * m = x) {ε : ℝ}
    (ht_lt : t * |f m - f e| < ε) :
    f e - ε < f x := by
  have hcv := hf.2 he hm (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul] at hcv
  rw [hx] at hcv
  have h1 : (1 - t) * f e + t * f m = f e + t * (f m - f e) := by ring
  have h2 : -(t * |f m - f e|) ≤ t * (f m - f e) := by
    nlinarith [neg_abs_le (f m - f e), ht0]
  linarith

/-- Closed-interval continuity of `sftBetaStar T φ ψ` on
`[invRatioInf T φ ψ, invRatioSup T φ ψ]`. -/
theorem continuousOn_sftBetaStar
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0) :
    ContinuousOn (sftBetaStar T φ ψ) (Set.Icc (invRatioInf T φ ψ) (invRatioSup T φ ψ)) := by
  let a := invRatioInf T φ ψ
  let b := invRatioSup T φ ψ
  have hab : a ≤ b := invRatioInf_le_invRatioSup hprim hρ0 hρ1 hφ hψ hφ_neg
  have hconc := concaveOn_sftBetaStar hprim hρ0 hρ1 hφ hψ hφ_neg
  have hbdd (x : ℝ) (hx : x ∈ Set.Icc a b) :
      BddBelow (Set.range fun q : ℝ ↦ sftSlopeBeta T φ ψ q + x * q) := ⟨0, by
    rintro _ ⟨q, rfl⟩
    exact sftSlopeBeta_add_mul_nonneg_of_mem_Icc hprim hρ0 hρ1 hφ hψ hφ_neg hx q⟩
  rcases eq_or_lt_of_le hab with heq | hlt
  · change ContinuousOn (sftBetaStar T φ ψ) (Set.Icc a b)
    rw [heq, Set.Icc_self]
    exact continuousOn_singleton (sftBetaStar T φ ψ) b
  · rw [Metric.continuousOn_iff]
    intro x₀ hx₀ ε hε
    have h_upper : ∃ δ₁ > 0, ∀ x ∈ Set.Icc a b, dist x x₀ < δ₁ →
        sftBetaStar T φ ψ x - sftBetaStar T φ ψ x₀ < ε := by
      have hne_r : (Set.range fun q : ℝ ↦ sftSlopeBeta T φ ψ q + x₀ * q).Nonempty :=
        Set.range_nonempty _
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := (csInf_lt_iff (hbdd x₀ hx₀) hne_r).mp
        (by rw [← sftBetaStar_def]; linarith :
          sInf (Set.range fun q : ℝ ↦ sftSlopeBeta T φ ψ q + x₀ * q) <
            sftBetaStar T φ ψ x₀ + ε / 2)
      let δ₁ := (ε / 2) / (|q| + 1)
      refine ⟨δ₁, by positivity, fun x hx hdist ↦ ?_⟩
      have hcs : sftBetaStar T φ ψ x ≤ sftSlopeBeta T φ ψ q + x * q :=
        csInf_le (hbdd x hx) ⟨q, rfl⟩
      rw [Real.dist_eq] at hdist
      have hdiff : |(x - x₀) * q| < ε / 2 := by
        rw [abs_mul]
        calc |x - x₀| * |q| < δ₁ * (|q| + 1) :=
              mul_lt_mul' hdist.le (by linarith [abs_nonneg q]) (abs_nonneg _) (by positivity)
          _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
      linarith [(abs_lt.mp hdiff).2]
    obtain ⟨δ₁, hδ₁, hup⟩ := h_upper
    let m := (a + b) / 2
    have hm : m ∈ Set.Icc (invRatioInf T φ ψ) (invRatioSup T φ ψ) :=
      ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have h_lower : ∃ δ₂ > 0, ∀ x ∈ Set.Icc a b, dist x x₀ < δ₂ →
        sftBetaStar T φ ψ x₀ - ε < sftBetaStar T φ ψ x := by
      have hconc_open :
          ContinuousOn (sftBetaStar T φ ψ) (Set.Ioo (invRatioInf T φ ψ) (invRatioSup T φ ψ)) :=
        hconc.continuousOn_interior.mono (by rw [interior_Icc])
      by_cases hx₀_a : x₀ = a
      · subst hx₀_a
        have hma : 0 < m - a := by dsimp [m]; linarith
        let K := |sftBetaStar T φ ψ m - sftBetaStar T φ ψ a| + 1
        refine ⟨min (m - a) (ε * (m - a) / K), lt_min hma (by positivity), fun x hx hdist ↦ ?_⟩
        rw [Real.dist_eq] at hdist
        have hlt_min := (abs_lt.mp hdist).2
        have hxm : x ≤ m := by linarith [min_le_left (m - a) (ε * (m - a) / K)]
        let t := (x - a) / (m - a)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hma.le
        have ht1 : t ≤ 1 := (div_le_one hma).mpr (sub_le_sub_right hxm a)
        have hx_eq : (1 - t) * a + t * m = x := by dsimp [t]; field_simp [hma.ne']; ring
        have ht_lt : t * |sftBetaStar T φ ψ m - sftBetaStar T φ ψ a| < ε := by
          have h1 : x - a < ε * (m - a) / K :=
            by linarith [min_le_right (m - a) (ε * (m - a) / K)]
          have h2 : t < ε / K := by
            dsimp [t]
            rw [div_lt_div_iff₀ hma (by positivity : 0 < K)]
            have hmul := mul_lt_mul_of_pos_right h1 (by positivity : 0 < K)
            rw [div_mul_cancel₀ _ (by positivity : K ≠ 0)] at hmul
            linarith
          have h3 : |sftBetaStar T φ ψ m - sftBetaStar T φ ψ a| < K := by dsimp [K]; linarith
          calc t * |sftBetaStar T φ ψ m - sftBetaStar T φ ψ a|
              ≤ t * K := mul_le_mul_of_nonneg_left h3.le ht0
            _ < (ε / K) * K := mul_lt_mul_of_pos_right h2 (by positivity : 0 < K)
            _ = ε := div_mul_cancel₀ _ (by positivity : K ≠ 0)
        exact concaveOn_endpoint_lower_bound hconc ⟨le_rfl, hlt.le⟩ hm ht0 ht1 hx_eq ht_lt
      · by_cases hx₀_b : x₀ = b
        · subst hx₀_b
          have hbm : 0 < b - m := by dsimp [m]; linarith
          let K := |sftBetaStar T φ ψ m - sftBetaStar T φ ψ b| + 1
          refine ⟨min (b - m) (ε * (b - m) / K), lt_min hbm (by positivity), fun x hx hdist ↦ ?_⟩
          rw [Real.dist_eq] at hdist
          have hlt_min := (abs_lt.mp hdist).1
          have hmx : m ≤ x := by linarith [min_le_left (b - m) (ε * (b - m) / K)]
          let t := (b - x) / (b - m)
          have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.2) hbm.le
          have ht1 : t ≤ 1 := (div_le_one hbm).mpr (sub_le_sub_left hmx b)
          have hx_eq : (1 - t) * b + t * m = x := by dsimp [t]; field_simp [hbm.ne']; ring
          have ht_lt : t * |sftBetaStar T φ ψ m - sftBetaStar T φ ψ b| < ε := by
            have h1 : b - x < ε * (b - m) / K :=
              by linarith [min_le_right (b - m) (ε * (b - m) / K)]
            have h2 : t < ε / K := by
              dsimp [t]
              rw [div_lt_div_iff₀ hbm (by positivity : 0 < K)]
              have hmul := mul_lt_mul_of_pos_right h1 (by positivity : 0 < K)
              rw [div_mul_cancel₀ _ (by positivity : K ≠ 0)] at hmul
              linarith
            have h3 : |sftBetaStar T φ ψ m - sftBetaStar T φ ψ b| < K := by dsimp [K]; linarith
            calc t * |sftBetaStar T φ ψ m - sftBetaStar T φ ψ b|
                ≤ t * K := mul_le_mul_of_nonneg_left h3.le ht0
              _ < (ε / K) * K := mul_lt_mul_of_pos_right h2 (by positivity : 0 < K)
              _ = ε := div_mul_cancel₀ _ (by positivity : K ≠ 0)
          exact concaveOn_endpoint_lower_bound hconc ⟨hlt.le, le_rfl⟩ hm ht0 ht1 hx_eq ht_lt
        · have hx₀_int : x₀ ∈ Set.Ioo (invRatioInf T φ ψ) (invRatioSup T φ ψ) :=
            ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_a), lt_of_le_of_ne hx₀.2 hx₀_b⟩
          have hcwa := (hconc_open x₀ hx₀_int).continuousAt (isOpen_Ioo.mem_nhds hx₀_int)
          rw [Metric.continuousAt_iff] at hcwa
          obtain ⟨δ₂, hδ₂, hball⟩ := hcwa ε hε
          refine ⟨δ₂, hδ₂, fun x _ hdist ↦ ?_⟩
          have hd := hball hdist
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).1]
    obtain ⟨δ₂, hδ₂, hlo⟩ := h_lower
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlo x hx (hdist.trans_le (min_le_right _ _))],
      hup x hx (hdist.trans_le (min_le_left _ _))⟩

/-- For every interior ratio `α ∈ (invRatioInf T φ ψ, invRatioSup T φ ψ)`, there exists `q : ℝ`
with `-deriv (sftSlopeBeta T φ ψ) q = α` and
`sftBetaStar T φ ψ α = sftSlopeBeta T φ ψ q + α * q`. -/
theorem exists_neg_deriv_sftSlopeBeta_eq_and_sftBetaStar_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ ψ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hψ : IsOneSidedHolder ρ ψ)
    (hφ_neg : ∀ x, φ x < 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (invRatioInf T φ ψ) (invRatioSup T φ ψ)) :
    ∃ q : ℝ, -deriv (sftSlopeBeta T φ ψ) q = α ∧
      sftBetaStar T φ ψ α = sftSlopeBeta T φ ψ q + α * q := by
  let β := sftSlopeBeta T φ ψ
  let g : ℝ → ℝ := fun q ↦ -deriv β q
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro q
    exact (analyticAt_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg q).deriv.continuousAt.neg
  have ht_top := tendsto_neg_deriv_sftSlopeBeta_atTop hprim hρ0 hρ1 hφ hψ hφ_neg
  have ht_bot := tendsto_neg_deriv_sftSlopeBeta_atBot hprim hρ0 hρ1 hφ hψ hφ_neg
  obtain ⟨q_hi, hq_hi⟩ := eventually_atTop.mp (ht_top.eventually (gt_mem_nhds hα.1))
  obtain ⟨q_lo, hq_lo⟩ := eventually_atBot.mp (ht_bot.eventually (lt_mem_nhds hα.2))
  let a := min q_lo q_hi
  let b := max q_lo q_hi
  have ha_le_b : a ≤ b := min_le_max
  have hg_anti : Antitone g := (deriv_sftSlopeBeta_monotone hprim hρ0 hρ1 hφ hψ hφ_neg).neg
  have hga : α ≤ g a := (hq_lo q_lo le_rfl).le.trans (hg_anti (min_le_left _ _))
  have hgb : g b ≤ α := (hg_anti (le_max_right _ _)).trans (hq_hi q_hi le_rfl).le
  have hivt := intermediate_value_Icc' ha_le_b hg_cont.continuousOn ⟨hgb, hga⟩
  obtain ⟨q, _, hq⟩ := hivt
  refine ⟨q, hq, ?_⟩
  have hconv := convexOn_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg
  have hdiff : ∀ r, DifferentiableAt ℝ β r :=
    fun r ↦ (analyticAt_sftSlopeBeta hprim hρ0 hρ1 hφ hψ hφ_neg r).differentiableAt
  have htan : ∀ r : ℝ, β q + α * q ≤ β r + α * r := fun r ↦ by
    have hderiv_q : deriv β q = -α := by dsimp [g] at hq; linarith
    have hle := convexOn_le_add_deriv hconv (r := r) (hdiff q)
    rw [hderiv_q] at hle
    linarith
  have hbdd : BddBelow (Set.range fun r : ℝ ↦ β r + α * r) :=
    ⟨β q + α * q, by rintro _ ⟨r, rfl⟩; exact htan r⟩
  exact le_antisymm (csInf_le hbdd ⟨q, rfl⟩) (le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨r, rfl⟩; exact htan r))

end InvariantRatiosAndLegendre

end Dynamics
