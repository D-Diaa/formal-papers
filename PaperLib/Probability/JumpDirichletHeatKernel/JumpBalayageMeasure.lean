module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpPenalizedCompare
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpIkedaLower
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.UrysohnsLemma

/-!
# Riesz–Hunt Balayage Measure

Constructs a Green-potential balayage measure onto every nonempty compact obstacle
$K \subseteq \mathbb{R}^d$ under the transience regime `(if β = 0 then α else 2) < d` via
Riesz–Markov–Kakutani representation of penalized resolvents and Prokhorov weak-compactness
limits ($c \to \infty$, $\varepsilon \to 0^+$, $\lambda \to 0^+$).

## Main declarations

* `ProbabilityTheory.greenPotentialBCF`: the Green potential of a compactly supported continuous
  function, packaged as a bounded continuous function.
* `ProbabilityTheory.exists_balayageMeasure`: existence of a sub-probability balayage measure
  supported on a nonempty compact set $K$ with the survival-probability and Green-potential bounds.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction CompactlySupported

namespace ProbabilityTheory

section PenalizedRiesz

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma isCompact_infDist_le {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hKne : K.Nonempty) (ε : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} := by
  have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} :=
    isClosed_le (Metric.continuous_infDist_pt K) continuous_const
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  have hR0 : 0 ≤ R := by
    obtain ⟨k, hk⟩ := hKne
    exact dist_nonneg.trans (hR hk).le
  have hsub : {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + max ε 0 + 1) := by
    intro z hz
    have hlt : Metric.infDist z K < max ε 0 + 1 :=
      hz.trans_lt ((le_max_left ε 0).trans_lt (lt_add_one _))
    obtain ⟨k, hk, hzk⟩ := (Metric.infDist_lt_iff hKne).mp hlt
    rw [Metric.mem_closedBall]
    have hkR : dist k 0 < R := hR hk
    linarith [dist_triangle z k 0]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + max ε 0 + 1)).of_isClosed_subset
    hclosed hsub

private lemma continuous_and_bounded_pointwiseResolvent (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    Continuous (pointwiseResolvent hadm lam f) ∧
      ∀ z, |pointwiseResolvent hadm lam f z| ≤ M / lam := by
  refine ⟨?_, abs_pointwiseResolvent_le hadm hlam hf_meas hM hf_bdd⟩
  have hc := continuousOn_openResolvent hadm isOpen_univ hlam hf_meas hM hf_bdd
  rw [continuousOn_univ] at hc
  simpa only [openResolvent_univ] using hc

private noncomputable def pointwiseResolventBCF (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℝ where
  toFun := pointwiseResolvent hadm lam f
  continuous_toFun :=
    (continuous_and_bounded_pointwiseResolvent hadm hlam hf_meas hM hf_bdd).1
  map_bounded' := by
    refine ⟨2 * (M / lam), fun x y ↦ ?_⟩
    have hbd := (continuous_and_bounded_pointwiseResolvent hadm hlam hf_meas hM hf_bdd).2
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])

private noncomputable def compactMapToBCF (f : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
  f.toBoundedContinuousFunction

private lemma clusterPt_of_isCompact_finiteMeasure
    {S : Set (FiniteMeasure (EuclideanSpace ℝ (Fin d)))} (hS : IsCompact S)
    {μs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))} (hmem : ∀ n, μs n ∈ S) :
    ∃ μ ∈ S, ClusterPt μ (Filter.map μs atTop) :=
  hS.exists_clusterPt (Filter.le_principal_iff.mpr (Filter.mem_map.mpr
    (Filter.univ_mem' hmem)))

private lemma clusterPt_comap_neBot {α : Type*} [TopologicalSpace α]
    {μs : ℕ → α} {μ : α} (hcl : ClusterPt μ (Filter.map μs atTop)) :
    (Filter.comap μs (𝓝 μ) ⊓ atTop).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  rw [Filter.inf_eq_bot_iff] at hbot
  obtain ⟨A, hA, B, hB, hAB⟩ := hbot
  obtain ⟨U, hU, hUA⟩ := Filter.mem_comap.mp hA
  have hUc : Uᶜ ∈ Filter.map μs atTop := by
    rw [Filter.mem_map]
    refine Filter.mem_of_superset hB fun n hn hUn ↦ ?_
    have hnA : n ∈ A := hUA hUn
    have hne : n ∈ A ∩ B := ⟨hnA, hn⟩
    rw [hAB] at hne
    exact hne
  have hbot2 : (𝓝 μ ⊓ Filter.map μs atTop) = ⊥ :=
    Filter.inf_eq_bot_iff.mpr ⟨U, hU, Uᶜ, hUc, inter_compl_self U⟩
  exact hcl.ne hbot2

private lemma le_of_clusterPt_finiteMeasure
    {μs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {μ : FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    (hcl : ClusterPt μ (Filter.map μs atTop))
    {Φ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : Continuous Φ)
    {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (hle : ∀ᶠ n in atTop, b n ≤ Φ (μs n)) :
    B ≤ Φ μ := by
  let G : Filter ℕ := Filter.comap μs (𝓝 μ) ⊓ atTop
  have _ : G.NeBot := clusterPt_comap_neBot hcl
  have hG1 : Tendsto (fun n ↦ b n) G (𝓝 B) := hb.mono_left inf_le_right
  have hG2 : Tendsto (fun n ↦ Φ (μs n)) G (𝓝 (Φ μ)) :=
    (hΦ.continuousAt.tendsto.comp Filter.tendsto_comap).mono_left inf_le_left
  exact le_of_tendsto_of_tendsto hG1 hG2 (hle.filter_mono inf_le_right)

private lemma ge_of_clusterPt_finiteMeasure
    {μs : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {μ : FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    (hcl : ClusterPt μ (Filter.map μs atTop))
    {Φ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : Continuous Φ)
    {b : ℕ → ℝ} {B : ℝ} (hb : Tendsto b atTop (𝓝 B))
    (hge : ∀ᶠ n in atTop, Φ (μs n) ≤ b n) :
    Φ μ ≤ B := by
  let G : Filter ℕ := Filter.comap μs (𝓝 μ) ⊓ atTop
  have _ : G.NeBot := clusterPt_comap_neBot hcl
  have hG1 : Tendsto (fun n ↦ Φ (μs n)) G (𝓝 (Φ μ)) :=
    (hΦ.continuousAt.tendsto.comp Filter.tendsto_comap).mono_left inf_le_left
  have hG2 : Tendsto (fun n ↦ b n) G (𝓝 B) := hb.mono_left inf_le_right
  exact le_of_tendsto_of_tendsto hG1 hG2 (hge.filter_mono inf_le_right)

private lemma isCompact_finiteMeasure_le_one_compl_zero
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F) :
    IsCompact {μ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) |
      μ.mass ≤ 1 ∧ (μ : Measure (EuclideanSpace ℝ (Fin d))) Fᶜ = 0} := by
  have hset : {μ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) |
      μ.mass ≤ 1 ∧ (μ : Measure (EuclideanSpace ℝ (Fin d))) Fᶜ = 0} =
      {μ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) |
        μ.mass ≤ (1 : ℝ≥0) ∧ ∀ _n : ℕ, μ Fᶜ ≤ (0 : ℝ≥0)} := by
    ext μ
    simp only [Set.mem_ofPred_eq, and_congr_right_iff, forall_const]
    intro _
    constructor
    · intro h
      have h0 : (μ Fᶜ : ℝ≥0∞) = 0 := by
        rw [MeasureTheory.FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h]
      exact (ENNReal.coe_eq_zero.mp h0).le
    · intro h
      have h0 : (μ Fᶜ : ℝ≥0∞) = 0 := ENNReal.coe_eq_zero.mpr (le_antisymm h zero_le)
      rw [MeasureTheory.FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h0
      exact h0
  rw [hset]
  exact isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (1 : ℝ≥0)
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0)) atTop (𝓝 0))
    (fun _ ↦ hF) (Or.inr monotone_const)

private lemma mass_eq_real_univ (μ : FiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    (μ.mass : ℝ) = (μ : Measure (EuclideanSpace ℝ (Fin d))).real Set.univ := by
  rw [MeasureTheory.measureReal_def, ← MeasureTheory.FiniteMeasure.ennreal_mass,
    ENNReal.coe_toReal]

private lemma measureReal_univ_le_one_iff (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    μ.real Set.univ ≤ 1 ↔ μ Set.univ ≤ 1 := by
  rw [MeasureTheory.measureReal_def]
  constructor
  · intro h
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
    exact ENNReal.ofReal_le_one.mpr h
  · intro h
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

private lemma pointwiseResolvent_one (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam (1 : EuclideanSpace ℝ (Fin d) → ℝ) x = lam⁻¹ := by
  have hres : pointwiseResolvent hadm lam (1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        pointwiseSemigroup hadm t (1 : EuclideanSpace ℝ (Fin d) → ℝ) x := rfl
  have hsem : ∀ t > (0 : ℝ),
      pointwiseSemigroup hadm t (1 : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 :=
    fun t ht ↦ by
      have hdef : pointwiseSemigroup hadm t (1 : EuclideanSpace ℝ (Fin d) → ℝ) x =
          ∫ z, pCan hadm t x z * (1 : ℝ) := rfl
      rw [hdef]
      simpa only [mul_one] using integral_pCan_eq_one hadm ht x
  calc pointwiseResolvent hadm lam (1 : EuclideanSpace ℝ (Fin d) → ℝ) x
      = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
          pointwiseSemigroup hadm t (1 : EuclideanSpace ℝ (Fin d) → ℝ) x := hres
    _ = ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          rw [hsem t ht, mul_one]
    _ = lam⁻¹ := (integrableOn_exp_Ioi_val hlam).2

lemma c_c_abs_le_norm (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (z : EuclideanSpace ℝ (Fin d)) :
    |φ z| ≤ ‖φ.toBoundedContinuousFunction‖ := by
  have h := φ.toBoundedContinuousFunction.norm_coe_le_norm z
  rw [Real.norm_eq_abs] at h
  exact h

private lemma penalizedResolvent_zero_fn (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    penalizedResolvent hadm F lam c (0 : EuclideanSpace ℝ (Fin d) → ℝ) y = 0 := by
  have h := abs_penalizedResolvent_le hadm hF hlam hc measurable_zero le_rfl
    (fun _ ↦ by simp) y
  rw [zero_div] at h
  exact abs_nonpos_iff.mp h

private noncomputable def penalizedLinearMap (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    C_c(EuclideanSpace ℝ (Fin d), ℝ) →ₚ[ℝ] ℝ where
  toFun φ := c * penalizedResolvent hadm F lam c (F.indicator φ) y
  map_add' φ ψ := by
    have hadd : F.indicator (⇑(φ + ψ)) = fun z ↦ F.indicator φ z + F.indicator ψ z := by
      ext z; by_cases hz : z ∈ F <;> simp [hz]
    have hm1 : Measurable (F.indicator φ) := φ.continuous.measurable.indicator hF
    have hm2 : Measurable (F.indicator ψ) := ψ.continuous.measurable.indicator hF
    have hb1 : ∀ z, |F.indicator φ z| ≤ ‖φ.toBoundedContinuousFunction‖ := fun z ↦ by
      by_cases hz : z ∈ F
      · simpa [hz] using c_c_abs_le_norm φ z
      · simp [hz, norm_nonneg]
    have hb2 : ∀ z, |F.indicator ψ z| ≤ ‖ψ.toBoundedContinuousFunction‖ := fun z ↦ by
      by_cases hz : z ∈ F
      · simpa [hz] using c_c_abs_le_norm ψ z
      · simp [hz, norm_nonneg]
    rw [hadd, penalizedResolvent_add hadm hF hlam hc hm1 (norm_nonneg _) hb1
      hm2 (norm_nonneg _) hb2 y, mul_add]
  map_smul' a φ := by
    have hsmul : F.indicator (⇑(a • φ)) = fun z ↦ a * F.indicator φ z := by
      ext z; by_cases hz : z ∈ F <;> simp [hz, smul_eq_mul]
    rw [hsmul, penalizedResolvent_const_mul, RingHom.id_apply, smul_eq_mul]
    ring
  monotone' φ ψ hle := by
    have hm1 : Measurable (F.indicator φ) := φ.continuous.measurable.indicator hF
    have hm2 : Measurable (F.indicator ψ) := ψ.continuous.measurable.indicator hF
    have hb1 : ∀ z, |F.indicator φ z| ≤ ‖φ.toBoundedContinuousFunction‖ := fun z ↦ by
      by_cases hz : z ∈ F
      · simpa [hz] using c_c_abs_le_norm φ z
      · simp [hz, norm_nonneg]
    have hb2 : ∀ z, |F.indicator ψ z| ≤ ‖ψ.toBoundedContinuousFunction‖ := fun z ↦ by
      by_cases hz : z ∈ F
      · simpa [hz] using c_c_abs_le_norm ψ z
      · simp [hz, norm_nonneg]
    refine mul_le_mul_of_nonneg_left (penalizedResolvent_mono hadm hF hlam hc hm1 (norm_nonneg _)
      hb1 hm2 (norm_nonneg _) hb2 (fun z ↦ ?_) y) hc
    by_cases hz : z ∈ F
    · simpa [hz] using hle z
    · simp [hz]

private lemma penalizedLinearMap_apply (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    penalizedLinearMap hadm hF hlam hc y φ =
      c * penalizedResolvent hadm F lam c (F.indicator φ) y := rfl

private noncomputable def penalizedRieszMeasure (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  RealRMK.rieszMeasure (penalizedLinearMap hadm hF hlam hc y)

private lemma penalizedRieszMeasure_compl_eq_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    penalizedRieszMeasure hadm hF.measurableSet hlam hc y Fᶜ = 0 := by
  by_cases hFe : F = ∅
  · subst hFe
    have hlin0 : ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
        penalizedLinearMap hadm MeasurableSet.empty hlam hc y φ = 0 := fun φ ↦ by
      have hind : (∅ : Set (EuclideanSpace ℝ (Fin d))).indicator
          (φ : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
        ext z; simp
      rw [penalizedLinearMap_apply, hind,
        penalizedResolvent_zero_fn hadm MeasurableSet.empty hlam hc y, mul_zero]
    have hcomp : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
        penalizedRieszMeasure hadm MeasurableSet.empty hlam hc y K = 0 := fun K hK ↦ by
      obtain ⟨χ, hχ1, hχ_supp, _, hχ_bd⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (Set.subset_univ K)
      let χc : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨χ, hasCompactSupport_def.mpr hχ_supp⟩
      have hle := RealRMK.rieszMeasure_le_of_eq_one
        (penalizedLinearMap hadm MeasurableSet.empty hlam hc y)
        (f := χc) (fun z ↦ (hχ_bd z).1) hK (fun z hz ↦ hχ1 hz)
      rw [hlin0 χc, ENNReal.ofReal_zero] at hle
      exact le_antisymm hle zero_le
    have hU : (∅ : Set (EuclideanSpace ℝ (Fin d)))ᶜ =
        ⋃ k : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ) := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, not_false_eq_true, Set.mem_iUnion,
        Metric.mem_closedBall, true_iff]
      exact exists_nat_ge (dist z 0)
    rw [hU]
    exact measure_iUnion_null fun k ↦ hcomp _ (isCompact_closedBall 0 k)
  · have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFe
    let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ) ∩
        {z : EuclideanSpace ℝ (Fin d) | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z F}
    have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (k : ℝ)).inter_right
        (isClosed_le continuous_const (Metric.continuous_infDist_pt F))
    have hK_sub : ∀ k, K k ⊆ Fᶜ := fun k z hz ↦ by
      intro hzF
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have h0 : Metric.infDist z F = 0 := Metric.infDist_zero_of_mem hzF
      have hle : ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z F := hz.2
      linarith
    have hK_null : ∀ k, penalizedRieszMeasure hadm hF.measurableSet hlam hc y (K k) = 0 := by
      intro k
      obtain ⟨χ, hχ1, hχ_supp, hχ_tsupp, hχ_bd⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen
          (hK_comp k) hF.isClosed.isOpen_compl (hK_sub k)
      let χc : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨χ, hasCompactSupport_def.mpr hχ_supp⟩
      have hind0 : F.indicator (χc : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
        ext z
        by_cases hz : z ∈ F
        · have hnot : z ∉ tsupport χ := fun hm ↦ (hχ_tsupp hm) hz
          rw [Set.indicator_of_mem hz, Pi.zero_apply]
          exact image_eq_zero_of_notMem_tsupport hnot
        · rw [Set.indicator_of_notMem hz, Pi.zero_apply]
      have hΛ0 : penalizedLinearMap hadm hF.measurableSet hlam hc y χc = 0 := by
        rw [penalizedLinearMap_apply, hind0,
          penalizedResolvent_zero_fn hadm hF.measurableSet hlam hc y, mul_zero]
      have hle := RealRMK.rieszMeasure_le_of_eq_one
        (penalizedLinearMap hadm hF.measurableSet hlam hc y)
        (f := χc) (fun z ↦ (hχ_bd z).1) (hK_comp k) (fun z hz ↦ hχ1 hz)
      rw [hΛ0, ENNReal.ofReal_zero] at hle
      exact le_antisymm hle zero_le
    have hsub_u : Fᶜ ⊆ ⋃ k : ℕ, K k := by
      intro z hzF
      have hinf_pos : 0 < Metric.infDist z F :=
        (hF.isClosed.notMem_iff_infDist_pos hFne).mp hzF
      obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hinf_pos
      obtain ⟨k₂, hk₂⟩ := exists_nat_ge (dist z (0 : EuclideanSpace ℝ (Fin d)))
      refine Set.mem_iUnion.mpr ⟨max k₁ k₂, ?_, ?_⟩
      · exact hk₂.trans (Nat.cast_le.mpr (le_max_right k₁ k₂))
      · have hle1 : ((max k₁ k₂ : ℕ) + 1 : ℝ)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ := by
          gcongr
          exact le_max_left k₁ k₂
        exact hle1.trans (by simpa only [one_div] using hk₁.le)
    exact measure_mono_null hsub_u (measure_iUnion_null hK_null)

private lemma isFiniteMeasure_penalizedRieszMeasure (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    IsFiniteMeasure (penalizedRieszMeasure hadm hF.measurableSet hlam hc y) := by
  let μ := penalizedRieszMeasure hadm hF.measurableSet hlam hc y
  obtain ⟨χ, hχ1, hχ_supp, _, hχ_bd⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hF isOpen_univ (Set.subset_univ F)
  let χc : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨χ, hasCompactSupport_def.mpr hχ_supp⟩
  have hF_top : μ F < ⊤ :=
    (RealRMK.rieszMeasure_le_of_eq_one (penalizedLinearMap hadm hF.measurableSet hlam hc y)
      (f := χc) (fun z ↦ (hχ_bd z).1) hF (fun z hz ↦ hχ1 hz)).trans_lt ENNReal.ofReal_lt_top
  have hFc : μ Fᶜ = 0 := penalizedRieszMeasure_compl_eq_zero hadm hF hlam hc y
  have huniv : μ Set.univ < ⊤ := by
    calc μ Set.univ
        ≤ μ F + μ Fᶜ := by
          have : Set.univ ⊆ F ∪ Fᶜ := fun z _ ↦ em (z ∈ F)
          exact (measure_mono this).trans (measure_union_le F Fᶜ)
      _ = μ F := by rw [hFc, add_zero]
      _ < ⊤ := hF_top
  exact ⟨huniv⟩

private lemma integral_penalizedRieszMeasure_of_continuous_bounded
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d))
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g) :
    let _ := isFiniteMeasure_penalizedRieszMeasure hadm hF hlam hc y
    ∫ z, g z ∂(penalizedRieszMeasure hadm hF.measurableSet hlam hc y) =
      c * penalizedResolvent hadm F lam c (F.indicator g) y := by
  intro _
  let μ := penalizedRieszMeasure hadm hF.measurableSet hlam hc y
  have hFc : μ Fᶜ = 0 := penalizedRieszMeasure_compl_eq_zero hadm hF hlam hc y
  obtain ⟨χ, hχ1, hχ_supp, _, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hF isOpen_univ (Set.subset_univ F)
  let φc : C_c(EuclideanSpace ℝ (Fin d), ℝ) :=
    ⟨⟨fun z ↦ χ z * g z, χ.continuous.mul hg_cont⟩,
      (hasCompactSupport_def.mpr hχ_supp).mul_right⟩
  have hae : g =ᵐ[μ] (φc : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hmem : ∀ᵐ z ∂μ, z ∈ F := (ae_iff.mpr hFc)
    filter_upwards [hmem] with z hz
    change g z = χ z * g z
    rw [show χ z = 1 from hχ1 hz, one_mul]
  have hind : F.indicator (φc : EuclideanSpace ℝ (Fin d) → ℝ) = F.indicator g := by
    ext z
    by_cases hz : z ∈ F
    · simp only [Set.indicator_of_mem hz]
      change χ z * g z = g z
      rw [show χ z = 1 from hχ1 hz, one_mul]
    · simp [hz]
  rw [integral_congr_ae hae]
  dsimp only [μ, penalizedRieszMeasure]
  rw [RealRMK.integral_rieszMeasure, penalizedLinearMap_apply, hind]

private lemma penalizedRieszMeasure_univ_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    (penalizedRieszMeasure hadm hF.measurableSet hlam hc y).real Set.univ =
      1 - lam * penalizedResolvent hadm F lam c 1 y := by
  have : IsFiniteMeasure (penalizedRieszMeasure hadm hF.measurableSet hlam hc y) :=
    isFiniteMeasure_penalizedRieszMeasure hadm hF hlam hc y
  have hint := integral_penalizedRieszMeasure_of_continuous_bounded hadm hF hlam hc y
    (g := fun _ ↦ (1 : ℝ)) continuous_const
  have huniv : ∫ _z, (1 : ℝ) ∂(penalizedRieszMeasure hadm hF.measurableSet hlam hc y) =
      (penalizedRieszMeasure hadm hF.measurableSet hlam hc y).real Set.univ := by
    simp [measureReal_def]
  rw [huniv] at hint
  have hsub := pointwiseResolvent_sub_penalizedResolvent hadm hF.measurableSet hlam hc
    (f := (1 : EuclideanSpace ℝ (Fin d) → ℝ)) measurable_const zero_le_one
    (fun _ ↦ by simp) y
  have hcongr : (fun z ↦ c * F.indicator (pointwiseResolvent hadm lam
      (1 : EuclideanSpace ℝ (Fin d) → ℝ)) z) =
      fun z ↦ (c * lam⁻¹) * F.indicator (fun _ ↦ (1 : ℝ)) z := by
    ext z
    by_cases hz : z ∈ F
    · simp [hz, pointwiseResolvent_one hadm hlam z]
    · simp [hz]
  rw [hcongr, penalizedResolvent_const_mul, pointwiseResolvent_one hadm hlam y] at hsub
  have hmul : lam * (lam⁻¹ - penalizedResolvent hadm F lam c 1 y) =
      lam * (c * lam⁻¹ * penalizedResolvent hadm F lam c (F.indicator (fun _ ↦ (1 : ℝ))) y) :=
    congrArg (lam * ·) hsub
  have hlam0 : lam ≠ 0 := hlam.ne'
  calc (penalizedRieszMeasure hadm hF.measurableSet hlam hc y).real Set.univ
      = c * penalizedResolvent hadm F lam c (F.indicator (fun _ ↦ (1 : ℝ))) y := hint
    _ = lam * (c * lam⁻¹ *
          penalizedResolvent hadm F lam c (F.indicator (fun _ ↦ (1 : ℝ))) y) := by
          field_simp [hlam0]
    _ = lam * (lam⁻¹ - penalizedResolvent hadm F lam c 1 y) := hmul.symm
    _ = 1 - lam * penalizedResolvent hadm F lam c 1 y := by
          rw [mul_sub, mul_inv_cancel₀ hlam0]

private lemma penalizedRieszMeasure_univ_le_one (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d)) :
    penalizedRieszMeasure hadm hF.measurableSet hlam hc y Set.univ ≤ 1 := by
  have : IsFiniteMeasure (penalizedRieszMeasure hadm hF.measurableSet hlam hc y) :=
    isFiniteMeasure_penalizedRieszMeasure hadm hF hlam hc y
  have hreal : (penalizedRieszMeasure hadm hF.measurableSet hlam hc y).real Set.univ ≤ 1 := by
    rw [penalizedRieszMeasure_univ_eq hadm hF hlam hc y]
    have hnn : 0 ≤ penalizedResolvent hadm F lam c 1 y :=
      penalizedResolvent_nonneg hadm F lam hc (fun _ ↦ zero_le_one) y
    linarith [mul_nonneg hlam.le hnn]
  exact (measureReal_univ_le_one_iff _).mp hreal

private lemma penalizedRieszMeasure_integral_pointwiseResolvent
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin d))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    let _ := isFiniteMeasure_penalizedRieszMeasure hadm hF hlam hc y
    ∫ z, pointwiseResolvent hadm lam φ z
        ∂(penalizedRieszMeasure hadm hF.measurableSet hlam hc y) =
      pointwiseResolvent hadm lam φ y - penalizedResolvent hadm F lam c φ y := by
  intro _
  have hcont : Continuous (pointwiseResolvent hadm lam (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (continuous_and_bounded_pointwiseResolvent hadm hlam φ.continuous.measurable
      (norm_nonneg _) (c_c_abs_le_norm φ)).1
  rw [integral_penalizedRieszMeasure_of_continuous_bounded hadm hF hlam hc y hcont]
  rw [← penalizedResolvent_const_mul]
  exact (pointwiseResolvent_sub_penalizedResolvent hadm hF.measurableSet hlam hc
    φ.continuous.measurable (norm_nonneg _) (c_c_abs_le_norm φ) y).symm

private lemma c_c_memLp_two (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    MemLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume := by
  have hts : IsCompact (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := φ.hasCompactSupport
  have hle : ∀ z, ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) z‖ ≤
      (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)).indicator
        (fun _ ↦ ‖φ.toBoundedContinuousFunction‖) z := by
    intro z
    by_cases hz : z ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
      exact c_c_abs_le_norm φ z
    · rw [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz, norm_zero]
  have hmem : MemLp ((tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)).indicator
      (fun _ ↦ ‖φ.toBoundedContinuousFunction‖)) 2 volume :=
    memLp_indicator_const 2 hts.measurableSet.nullMeasurableSet _ (Or.inr hts.measure_lt_top.ne)
  exact hmem.mono' φ.continuous.measurable.aestronglyMeasurable (ae_of_all _ hle)

private lemma c_c_eqOn_closedBall_zero (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, φ z = 0 := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun z hz ↦ ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ hz ?_
  have hzR : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := hR hm
  exact Metric.ball_subset_ball (le_max_left R 1) hzR

private lemma exists_muEps (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ μ : FiniteMeasure (EuclideanSpace ℝ (Fin d)),
      μ.mass ≤ 1 ∧
      (μ : Measure (EuclideanSpace ℝ (Fin d)))
        {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε}ᶜ = 0 ∧
      (y ∈ Kᶜ → 1 - lam * openResolvent hadm Kᶜ lam 1 y ≤ (μ.mass : ℝ)) ∧
      (∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) →
        ∫ z, pointwiseResolvent hadm lam φ z ∂μ ≤ pointwiseResolvent hadm lam φ y) ∧
      (∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) → (∀ z ∈ Kᶜ, φ z = 0) →
        ∫ z, pointwiseResolvent hadm lam φ z ∂μ = pointwiseResolvent hadm lam φ y) := by
  let F : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε}
  have hF : IsCompact F := isCompact_infDist_le hK hKne ε
  let μn : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨penalizedRieszMeasure hadm hF.measurableSet hlam (Nat.cast_nonneg n) y,
      isFiniteMeasure_penalizedRieszMeasure hadm hF hlam (Nat.cast_nonneg n) y⟩
  let S : Set (FiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
    {μ | μ.mass ≤ 1 ∧ (μ : Measure (EuclideanSpace ℝ (Fin d))) Fᶜ = 0}
  have hmem : ∀ n, μn n ∈ S := fun n ↦ by
    refine ⟨?_, penalizedRieszMeasure_compl_eq_zero hadm hF hlam (Nat.cast_nonneg n) y⟩
    have hle1 := penalizedRieszMeasure_univ_le_one hadm hF hlam (Nat.cast_nonneg n) y
    have hreal : ((μn n).mass : ℝ) ≤ 1 := by
      rw [mass_eq_real_univ]
      exact (measureReal_univ_le_one_iff _).mpr hle1
    exact NNReal.coe_le_coe.mp hreal
  obtain ⟨μ, hμS, hcl⟩ := clusterPt_of_isCompact_finiteMeasure
    (isCompact_finiteMeasure_le_one_compl_zero hF) hmem
  refine ⟨μ, hμS.1, hμS.2, ?_, ?_, ?_⟩
  · intro hy
    let b : ℕ → ℝ := fun n ↦ 1 - lam * penalizedResolvent hadm F lam (n : ℝ) 1 y
    have hanti : Antitone (fun n : ℕ ↦ penalizedResolvent hadm F lam (n : ℝ) 1 y) :=
      fun m n hmn ↦ penalizedResolvent_antitone_c hadm hF.measurableSet hlam
        (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) measurable_const zero_le_one
        (fun _ ↦ by simp) (fun _ ↦ zero_le_one) y
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ penalizedResolvent hadm F lam (n : ℝ) 1 y) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg (α := ℝ) n)
        (fun _ ↦ zero_le_one) y
    have hb_lim : Tendsto b atTop
        (𝓝 (1 - lam * ⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) 1 y)) :=
      tendsto_const_nhds.sub ((tendsto_atTop_ciInf hanti hbdd).const_mul lam)
    have hmass_cont : Continuous (fun ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        (ν.mass : ℝ)) :=
      NNReal.continuous_coe.comp MeasureTheory.FiniteMeasure.continuous_mass
    have hle : ∀ᶠ n in atTop, b n ≤ ((μn n).mass : ℝ) := eventually_atTop.mpr ⟨0, fun n _ ↦ by
      rw [mass_eq_real_univ]
      exact (penalizedRieszMeasure_univ_eq hadm hF hlam (Nat.cast_nonneg n) y).symm.le⟩
    have hlim_le := le_of_clusterPt_finiteMeasure hcl hmass_cont hb_lim hle
    have hopen := penalized_limit_one_le_openResolvent_one hadm hK.isClosed hε hlam hy
    linarith [mul_le_mul_of_nonneg_left hopen hlam.le]
  · intro φ hφ_nn
    let g := pointwiseResolventBCF hadm hlam φ.continuous.measurable (norm_nonneg _)
      (c_c_abs_le_norm φ)
    have hcont : Continuous (fun ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        ∫ z, g z ∂ν) :=
      MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction g
    have hle : ∀ᶠ n in atTop,
        (∫ z, g z ∂(μn n)) ≤ pointwiseResolvent hadm lam φ y :=
      eventually_atTop.mpr ⟨0, fun (n : ℕ) _ ↦ by
        dsimp only [μn]
        change ∫ z, pointwiseResolvent hadm lam φ z
          ∂(penalizedRieszMeasure hadm hF.measurableSet hlam (Nat.cast_nonneg (α := ℝ) n) y) ≤
            pointwiseResolvent hadm lam φ y
        rw [penalizedRieszMeasure_integral_pointwiseResolvent hadm hF hlam
          (Nat.cast_nonneg (α := ℝ) n) y φ]
        have hnn : 0 ≤ penalizedResolvent hadm F lam (n : ℝ) φ y :=
          penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg (α := ℝ) n) hφ_nn y
        linarith⟩
    exact ge_of_clusterPt_finiteMeasure hcl hcont tendsto_const_nhds hle
  · intro φ hφ_nn hφ_zero
    let g := pointwiseResolventBCF hadm hlam φ.continuous.measurable (norm_nonneg _)
      (c_c_abs_le_norm φ)
    have hcont : Continuous (fun ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        ∫ z, g z ∂ν) :=
      MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction g
    have hle1 : ∫ z, g z ∂μ ≤ pointwiseResolvent hadm lam φ y := by
      have hle : ∀ᶠ n in atTop, (∫ z, g z ∂(μn n)) ≤ pointwiseResolvent hadm lam φ y :=
        eventually_atTop.mpr ⟨0, fun (n : ℕ) _ ↦ by
          dsimp only [μn]
          change ∫ z, pointwiseResolvent hadm lam φ z
            ∂(penalizedRieszMeasure hadm hF.measurableSet hlam (Nat.cast_nonneg (α := ℝ) n) y) ≤
              pointwiseResolvent hadm lam φ y
          rw [penalizedRieszMeasure_integral_pointwiseResolvent hadm hF hlam
            (Nat.cast_nonneg (α := ℝ) n) y φ]
          linarith [penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg (α := ℝ) n) hφ_nn y]⟩
      exact ge_of_clusterPt_finiteMeasure hcl hcont tendsto_const_nhds hle
    have hanti : Antitone (fun n : ℕ ↦ penalizedResolvent hadm F lam (n : ℝ) φ y) :=
      fun m n hmn ↦ penalizedResolvent_antitone_c hadm hF.measurableSet hlam
        (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) φ.continuous.measurable (norm_nonneg _)
        (c_c_abs_le_norm φ) hφ_nn y
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ penalizedResolvent hadm F lam (n : ℝ) φ y) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact penalizedResolvent_nonneg hadm F lam (Nat.cast_nonneg (α := ℝ) n) hφ_nn y
    have hinf0 : (⨅ n : ℕ, penalizedResolvent hadm F lam (n : ℝ) φ y) = 0 :=
      penalized_limit_eq_zero_of_compl hadm hK.isClosed hε hlam φ.continuous.measurable
        (norm_nonneg _) (c_c_abs_le_norm φ) hφ_nn (c_c_memLp_two φ) hφ_zero y
    have hb_lim : Tendsto (fun n : ℕ ↦
          pointwiseResolvent hadm lam φ y - penalizedResolvent hadm F lam (n : ℝ) φ y)
        atTop (𝓝 (pointwiseResolvent hadm lam φ y)) := by
      have ht := (tendsto_const_nhds (x := pointwiseResolvent hadm lam φ y)).sub
        (tendsto_atTop_ciInf hanti hbdd)
      rwa [hinf0, sub_zero] at ht
    have hge : ∀ᶠ (n : ℕ) in atTop,
        pointwiseResolvent hadm lam φ y - penalizedResolvent hadm F lam (n : ℝ) φ y ≤
          ∫ z, g z ∂(μn n) := eventually_atTop.mpr ⟨0, fun (n : ℕ) _ ↦ by
      dsimp only [μn]
      change _ ≤ ∫ z, pointwiseResolvent hadm lam φ z
        ∂(penalizedRieszMeasure hadm hF.measurableSet hlam (Nat.cast_nonneg (α := ℝ) n) y)
      rw [penalizedRieszMeasure_integral_pointwiseResolvent hadm hF hlam
        (Nat.cast_nonneg (α := ℝ) n) y φ]⟩
    have hle2 : pointwiseResolvent hadm lam φ y ≤ ∫ z, g z ∂μ :=
      le_of_clusterPt_finiteMeasure hcl hcont hb_lim hge
    exact le_antisymm hle1 hle2

private lemma exists_muLam (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ μ : FiniteMeasure (EuclideanSpace ℝ (Fin d)),
      μ.mass ≤ 1 ∧
      (μ : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ = 0 ∧
      (y ∈ Kᶜ → 1 - lam * openResolvent hadm Kᶜ lam 1 y ≤ (μ.mass : ℝ)) ∧
      (∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) →
        ∫ z, pointwiseResolvent hadm lam φ z ∂μ ≤ pointwiseResolvent hadm lam φ y) ∧
      (∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) → (∀ z ∈ Kᶜ, φ z = 0) →
        ∫ z, pointwiseResolvent hadm lam φ z ∂μ = pointwiseResolvent hadm lam φ y) := by
  let ε : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hchoose := fun k : ℕ ↦
    exists_muEps hadm hK hKne (hε_pos k) hlam y
  choose μk hμk_mass hμk_supp hμk_lb hμk_le hμk_eq using hchoose
  let F₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ 1}
  have hF₁ : IsCompact F₁ := isCompact_infDist_le hK hKne 1
  let S : Set (FiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
    {μ | μ.mass ≤ 1 ∧ (μ : Measure (EuclideanSpace ℝ (Fin d))) F₁ᶜ = 0}
  have hmem : ∀ k, μk k ∈ S := fun k ↦ by
    refine ⟨hμk_mass k, ?_⟩
    have hsub : F₁ᶜ ⊆ {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε k}ᶜ := by
      intro z hz hle
      apply hz
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k by positivity]
      have hle' : Metric.infDist z K ≤ ε k := hle
      exact hle'.trans (inv_le_one_of_one_le₀ hk1)
    exact measure_mono_null hsub (hμk_supp k)
  obtain ⟨μ, hμS, hcl⟩ := clusterPt_of_isCompact_finiteMeasure
    (isCompact_finiteMeasure_le_one_compl_zero hF₁) hmem
  have hsupp_K : (μ : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ = 0 := by
    let C : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k₀ m ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ) ∩
        {z : EuclideanSpace ℝ (Fin d) | ε k₀ ≤ Metric.infDist z K}
    have hC_null : ∀ k₀ m : ℕ, (μ : Measure (EuclideanSpace ℝ (Fin d))) (C k₀ m) = 0 := by
      intro k₀ m
      have hC_comp : IsCompact (C k₀ m) :=
        (isCompact_closedBall 0 m).inter_right
          (isClosed_le continuous_const (Metric.continuous_infDist_pt K))
      let V : Set (EuclideanSpace ℝ (Fin d)) :=
        {z : EuclideanSpace ℝ (Fin d) | ε (k₀ + 1) < Metric.infDist z K}
      have hV_open : IsOpen V := isOpen_lt continuous_const (Metric.continuous_infDist_pt K)
      have hCV : C k₀ m ⊆ V := fun z hz ↦ by
        have hlt : ε (k₀ + 1) < ε k₀ := by
          dsimp only [ε]
          gcongr
          linarith
        have hge : ε k₀ ≤ Metric.infDist z K := hz.2
        exact hlt.trans_le hge
      obtain ⟨χ, hχ1, hχ_supp, hχ_tsupp, hχ_bd⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hC_comp hV_open hCV
      let χc : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨χ, hasCompactSupport_def.mpr hχ_supp⟩
      have hcont : Continuous (fun ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
          ∫ z, compactMapToBCF χc z ∂ν) :=
        MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction
          (compactMapToBCF χc)
      have hint0 : ∀ k ≥ k₀ + 1, ∫ z, compactMapToBCF χc z ∂(μk k) = 0 := by
        intro k hk
        refine integral_eq_zero_of_ae ?_
        have hmem_k : ∀ᵐ z ∂(μk k : Measure (EuclideanSpace ℝ (Fin d))),
            z ∈ {z : EuclideanSpace ℝ (Fin d) | Metric.infDist z K ≤ ε k} :=
          ae_iff.mpr (hμk_supp k)
        filter_upwards [hmem_k] with z hz
        have hnot : z ∉ tsupport χ := fun hm ↦ by
          have hv : ε (k₀ + 1) < Metric.infDist z K := hχ_tsupp hm
          have hle : ε k ≤ ε (k₀ + 1) := by
            dsimp only [ε]
            gcongr
          have hzk : Metric.infDist z K ≤ ε k := hz
          linarith
        exact image_eq_zero_of_notMem_tsupport hnot
      have hle_0 : ∫ z, compactMapToBCF χc z ∂μ ≤ 0 :=
        ge_of_clusterPt_finiteMeasure hcl hcont tendsto_const_nhds
          (eventually_atTop.mpr ⟨k₀ + 1, fun k hk ↦ (hint0 k hk).le⟩)
      have hnn_int : 0 ≤ ∫ z, compactMapToBCF χc z ∂μ :=
        integral_nonneg fun z ↦ (hχ_bd z).1
      have heq0 : ∫ z, compactMapToBCF χc z ∂μ = 0 := le_antisymm hle_0 hnn_int
      have hbound : Set.indicator (C k₀ m) (fun _ ↦ (1 : ℝ)) ≤ fun z ↦ compactMapToBCF χc z := by
        intro z
        by_cases hz : z ∈ C k₀ m
        · rw [Set.indicator_of_mem hz]
          change 1 ≤ χ z
          rw [show χ z = 1 from hχ1 hz]
        · rw [Set.indicator_of_notMem hz]
          exact (hχ_bd z).1
      have hC_real : (μ : Measure (EuclideanSpace ℝ (Fin d))).real (C k₀ m) = 0 := by
        have hind_eq : ∫ z, Set.indicator (C k₀ m) (fun _ ↦ (1 : ℝ)) z ∂(μ : Measure _) =
            (μ : Measure (EuclideanSpace ℝ (Fin d))).real (C k₀ m) := by
          rw [integral_indicator hC_comp.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
        have hle_real : (μ : Measure (EuclideanSpace ℝ (Fin d))).real (C k₀ m) ≤
            ∫ z, compactMapToBCF χc z ∂μ := by
          rw [← hind_eq]
          exact integral_mono ((integrable_const (1 : ℝ)).indicator hC_comp.measurableSet)
            ((compactMapToBCF χc).integrable _) hbound
        linarith [measureReal_nonneg (μ := (μ : Measure (EuclideanSpace ℝ (Fin d)))) (s := C k₀ m)]
      have hne : (μ : Measure (EuclideanSpace ℝ (Fin d))) (C k₀ m) ≠ ⊤ := measure_ne_top _ _
      exact (measureReal_eq_zero_iff hne).mp hC_real
    have hKc_sub : Kᶜ ⊆ ⋃ k₀ : ℕ, ⋃ m : ℕ, C k₀ m := by
      intro z hzK
      have hpos : 0 < Metric.infDist z K := (hK.isClosed.notMem_iff_infDist_pos hKne).mp hzK
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hpos
      obtain ⟨m, hm⟩ := exists_nat_ge (dist z (0 : EuclideanSpace ℝ (Fin d)))
      refine Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨m, ?_, ?_⟩⟩
      · exact hm
      · change ε k₀ ≤ Metric.infDist z K
        simpa only [ε, one_div] using hk₀.le
    exact measure_mono_null hKc_sub (measure_iUnion_null fun k₀ ↦ measure_iUnion_null (hC_null k₀))
  refine ⟨μ, hμS.1, hsupp_K, ?_, ?_, ?_⟩
  · intro hy
    have hmass_cont : Continuous (fun ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        (ν.mass : ℝ)) :=
      NNReal.continuous_coe.comp MeasureTheory.FiniteMeasure.continuous_mass
    exact le_of_clusterPt_finiteMeasure hcl hmass_cont tendsto_const_nhds
      (eventually_atTop.mpr ⟨0, fun k _ ↦ hμk_lb k hy⟩)
  · intro φ hφ_nn
    let g := pointwiseResolventBCF hadm hlam φ.continuous.measurable (norm_nonneg _)
      (c_c_abs_le_norm φ)
    have hcont : Continuous (fun ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        ∫ z, g z ∂ν) :=
      MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction g
    exact ge_of_clusterPt_finiteMeasure hcl hcont tendsto_const_nhds
      (eventually_atTop.mpr ⟨0, fun k _ ↦ hμk_le k φ hφ_nn⟩)
  · intro φ hφ_nn hφ_zero
    let g := pointwiseResolventBCF hadm hlam φ.continuous.measurable (norm_nonneg _)
      (c_c_abs_le_norm φ)
    have hcont : Continuous (fun ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        ∫ z, g z ∂ν) :=
      MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction g
    have h1 := ge_of_clusterPt_finiteMeasure hcl hcont tendsto_const_nhds
      (eventually_atTop.mpr ⟨0, fun k _ ↦ (hμk_eq k φ hφ_nn hφ_zero).le⟩)
    have h2 := le_of_clusterPt_finiteMeasure hcl hcont tendsto_const_nhds
      (eventually_atTop.mpr ⟨0, fun k _ ↦ (hμk_eq k φ hφ_nn hφ_zero).ge⟩)
    exact le_antisymm h1 h2

private lemma pointwiseResolvent_antitone_lam (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ)
    {M : ℝ} (hM : 0 ≤ M) (hφ_bdd : ∀ z, |φ z| ≤ M) (hφ_nn : ∀ z, 0 ≤ φ z)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam₂ φ x ≤ pointwiseResolvent hadm lam₁ φ x := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hle
  refine setIntegral_mono_on
    (integrableOn_exp_pointwiseSemigroup hadm hlam₂ hφ_meas hM hφ_bdd x)
    (integrableOn_exp_pointwiseSemigroup hadm hlam₁ hφ_meas hM hφ_bdd x)
    measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := ht.out.le
  refine mul_le_mul_of_nonneg_right ?_ (pointwiseSemigroup_nonneg hadm t hφ_nn x)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle ht0))

private lemma pointwiseResolvent_le_greenPotential (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {lam : ℝ} (hlam : 0 < lam)
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (hφ_nn : ∀ z, 0 ≤ φ z)
    (x : EuclideanSpace ℝ (Fin d)) :
    pointwiseResolvent hadm lam φ x ≤
      ∫ z, greenFunction (pCan hadm) x z * φ z := by
  have hlim := tendsto_pointwiseResolvent_zero hadm htrans φ.hasCompactSupport φ.continuous x
  have hle : ∀ᶠ s in nhdsWithin 0 (Ioi 0),
      pointwiseResolvent hadm lam φ x ≤ pointwiseResolvent hadm s φ x := by
    filter_upwards [Ioo_mem_nhdsGT hlam] with s hs
    exact pointwiseResolvent_antitone_lam hadm hs.1 hs.2.le φ.continuous.measurable
      (norm_nonneg _) (c_c_abs_le_norm φ) hφ_nn x
  exact ge_of_tendsto hlim hle

/-- Green potential $G \varphi(x) = \int G(x, z) \varphi(z)\,dz$ of a compactly supported
continuous function $\varphi$, packaged as a bounded continuous function. -/
noncomputable def greenPotentialBCF (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℝ where
  toFun x := ∫ z, greenFunction (pCan hadm) x z * φ z
  continuous_toFun :=
    (continuous_and_bounded_greenPotential hadm htrans φ.hasCompactSupport φ.continuous).1
  map_bounded' := by
    obtain ⟨M, hM, hbd⟩ :=
      (continuous_and_bounded_greenPotential hadm htrans φ.hasCompactSupport φ.continuous).2
    refine ⟨2 * M, fun x y ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])

lemma tendsto_inv_nat_add_one :
    Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  simpa only [one_div] using h

lemma exists_balayageMeasure (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)),
      (ν : Measure (EuclideanSpace ℝ (Fin d))) Set.univ ≤ 1 ∧
      (ν : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ = 0 ∧
      (y ∈ Kᶜ → ∀ {t : ℝ}, 0 < t →
        1 - survivalProb (pDCan hadm Kᶜ) Kᶜ t y volume ≤
          (ν : Measure (EuclideanSpace ℝ (Fin d))).real K) ∧
      (∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) →
        ∫ x, (∫ z, greenFunction (pCan hadm) x z * φ z) ∂ν ≤
          ∫ z, greenFunction (pCan hadm) y z * φ z) ∧
      (∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) → (∀ z ∈ Kᶜ, φ z = 0) →
        ∫ x, (∫ z, greenFunction (pCan hadm) x z * φ z) ∂ν =
          ∫ z, greenFunction (pCan hadm) y z * φ z) := by
  let lam : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ by positivity
  have hchoose := fun j : ℕ ↦ exists_muLam hadm hK hKne (hlam_pos j) y
  choose μj hμj_mass hμj_supp hμj_lb hμj_le hμj_eq using hchoose
  let S : Set (FiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
    {ν | ν.mass ≤ 1 ∧ (ν : Measure (EuclideanSpace ℝ (Fin d))) Kᶜ = 0}
  have hmem : ∀ j, μj j ∈ S := fun j ↦ ⟨hμj_mass j, hμj_supp j⟩
  obtain ⟨ν, hνS, hcl⟩ := clusterPt_of_isCompact_finiteMeasure
    (isCompact_finiteMeasure_le_one_compl_zero hK) hmem
  have huniv_le : (ν : Measure (EuclideanSpace ℝ (Fin d))) Set.univ ≤ 1 := by
    rw [← measureReal_univ_le_one_iff, ← mass_eq_real_univ]
    exact NNReal.coe_le_coe.mpr hνS.1
  have hlam_tend0 : Tendsto lam atTop (𝓝 0) := tendsto_inv_nat_add_one
  have hlam_tend_within : Tendsto lam atTop (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlam_tend0, eventually_atTop.mpr ⟨0, fun j _ ↦ hlam_pos j⟩⟩
  refine ⟨ν, huniv_le, hνS.2, ?_, ?_, ?_⟩
  · intro hy t ht
    let s : ℝ := 1 - survivalProb (pDCan hadm Kᶜ) Kᶜ t y volume
    have hb_lim : Tendsto (fun j : ℕ ↦ Real.exp (-(lam j * t)) * s) atTop (𝓝 s) := by
      have ht1 : Tendsto (fun j : ℕ ↦ Real.exp (-(lam j * t))) atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp
          (by simpa only [neg_zero, zero_mul] using (hlam_tend0.mul_const t).neg)
      simpa only [Real.exp_zero, one_mul] using ht1.mul_const s
    have hmass_cont : Continuous (fun ρ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        (ρ.mass : ℝ)) :=
      NNReal.continuous_coe.comp MeasureTheory.FiniteMeasure.continuous_mass
    have hle_j : ∀ᶠ j in atTop, Real.exp (-(lam j * t)) * s ≤ ((μj j).mass : ℝ) :=
      eventually_atTop.mpr ⟨0, fun j _ ↦
        (one_sub_lam_mul_openResolvent_one_ge hadm hK.isClosed.isOpen_compl
          (hlam_pos j) ht y).trans (hμj_lb j hy)⟩
    have hmass_ge := le_of_clusterPt_finiteMeasure hcl hmass_cont hb_lim hle_j
    have hK_eq : (ν : Measure (EuclideanSpace ℝ (Fin d))).real K = (ν.mass : ℝ) := by
      have hcompl := measureReal_compl (μ := (ν : Measure (EuclideanSpace ℝ (Fin d))))
        hK.measurableSet
      have hKc : (ν : Measure (EuclideanSpace ℝ (Fin d))).real Kᶜ = 0 := by
        simp [measureReal_def, hνS.2]
      rw [mass_eq_real_univ]
      linarith
    linarith
  · intro φ hφ_nn
    have hle_m : ∀ m : ℕ,
        ∫ x, pointwiseResolvent hadm (lam m) φ x ∂ν ≤
          ∫ z, greenFunction (pCan hadm) y z * φ z := by
      intro m
      let g := pointwiseResolventBCF hadm (hlam_pos m) φ.continuous.measurable
        (norm_nonneg _) (c_c_abs_le_norm φ)
      have hcont : Continuous (fun ρ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
          ∫ x, g x ∂ρ) :=
        MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction g
      have hle_j : ∀ᶠ j in atTop,
          (∫ x, g x ∂(μj j)) ≤ ∫ z, greenFunction (pCan hadm) y z * φ z := by
        refine eventually_atTop.mpr ⟨m, fun j hj ↦ ?_⟩
        have hlam_le : lam j ≤ lam m := by
          dsimp only [lam]
          gcongr
        have hmono : ∫ x, g x ∂(μj j) ≤
            ∫ x, pointwiseResolvent hadm (lam j) φ x ∂(μj j) := by
          refine integral_mono ?_ ?_ fun x ↦
            pointwiseResolvent_antitone_lam hadm (hlam_pos j) hlam_le
              φ.continuous.measurable (norm_nonneg _) (c_c_abs_le_norm φ) hφ_nn x
          · exact g.integrable _
          · exact (pointwiseResolventBCF hadm (hlam_pos j) φ.continuous.measurable
              (norm_nonneg _) (c_c_abs_le_norm φ)).integrable _
        exact hmono.trans ((hμj_le j φ hφ_nn).trans
          (pointwiseResolvent_le_greenPotential hadm htrans (hlam_pos j) φ hφ_nn y))
      exact ge_of_clusterPt_finiteMeasure hcl hcont tendsto_const_nhds hle_j
    have hG_int : Integrable (fun x ↦ ∫ z, greenFunction (pCan hadm) x z * φ z)
        (ν : Measure (EuclideanSpace ℝ (Fin d))) :=
      (greenPotentialBCF hadm htrans φ).integrable _
    let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∫ z, greenFunction (pCan hadm) x z * φ z
    have hlim_m : Tendsto (fun m : ℕ ↦ ∫ x, pointwiseResolvent hadm (lam m) φ x ∂ν)
        atTop (𝓝 (∫ x, bound x ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence bound
        (fun m ↦ (measurable_pointwiseResolvent hadm (lam m)
          φ.continuous.measurable).aestronglyMeasurable)
        hG_int
        (fun m ↦ ae_of_all _ fun x ↦ by
          have hnn : 0 ≤ pointwiseResolvent hadm (lam m) φ x :=
            pointwiseResolvent_nonneg hadm (lam m) hφ_nn x
          rw [Real.norm_of_nonneg hnn]
          exact pointwiseResolvent_le_greenPotential hadm htrans (hlam_pos m) φ hφ_nn x)
        (ae_of_all _ fun x ↦
          (tendsto_pointwiseResolvent_zero hadm htrans φ.hasCompactSupport
            φ.continuous x).comp hlam_tend_within)
    exact le_of_tendsto hlim_m (eventually_atTop.mpr ⟨0, fun m _ ↦ hle_m m⟩)
  · intro φ hφ_nn hφ_zero
    let G := greenPotentialBCF hadm htrans φ
    have hcont : Continuous (fun ρ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
        ∫ x, G x ∂ρ) :=
      MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction G
    have hupper : ∫ x, G x ∂ν ≤ G y := by
      have hlam_m := fun m ↦ (pointwiseResolvent_le_greenPotential hadm htrans (hlam_pos m) φ hφ_nn)
      have hle_m : ∀ m : ℕ,
          ∫ x, pointwiseResolvent hadm (lam m) φ x ∂ν ≤ G y := fun m ↦ by
        let g := pointwiseResolventBCF hadm (hlam_pos m) φ.continuous.measurable
          (norm_nonneg _) (c_c_abs_le_norm φ)
        have hc_g : Continuous (fun ρ : FiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦
            ∫ x, g x ∂ρ) :=
          MeasureTheory.FiniteMeasure.continuous_integral_boundedContinuousFunction g
        have hle_j : ∀ᶠ j in atTop, (∫ x, g x ∂(μj j)) ≤ G y :=
          eventually_atTop.mpr ⟨m, fun j hj ↦ by
            have hlam_le : lam j ≤ lam m := by dsimp only [lam]; gcongr
            have hmono : ∫ x, g x ∂(μj j) ≤
                ∫ x, pointwiseResolvent hadm (lam j) φ x ∂(μj j) :=
              integral_mono (g.integrable _)
                ((pointwiseResolventBCF hadm (hlam_pos j) φ.continuous.measurable
                  (norm_nonneg _) (c_c_abs_le_norm φ)).integrable _)
                (fun x ↦ pointwiseResolvent_antitone_lam hadm (hlam_pos j) hlam_le
                  φ.continuous.measurable (norm_nonneg _) (c_c_abs_le_norm φ) hφ_nn x)
            exact hmono.trans ((hμj_eq j φ hφ_nn hφ_zero).le.trans
              (pointwiseResolvent_le_greenPotential hadm htrans (hlam_pos j) φ hφ_nn y))⟩
        exact ge_of_clusterPt_finiteMeasure hcl hc_g tendsto_const_nhds hle_j
      have hlim_m : Tendsto (fun m : ℕ ↦ ∫ x, pointwiseResolvent hadm (lam m) φ x ∂ν)
          atTop (𝓝 (∫ x, G x ∂ν)) :=
        tendsto_integral_of_dominated_convergence (fun x ↦ G x)
          (fun m ↦ (measurable_pointwiseResolvent hadm (lam m)
            φ.continuous.measurable).aestronglyMeasurable)
          (G.integrable _)
          (fun m ↦ ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (pointwiseResolvent_nonneg hadm (lam m) hφ_nn x)]
            exact hlam_m m x)
          (ae_of_all _ fun x ↦
            (tendsto_pointwiseResolvent_zero hadm htrans φ.hasCompactSupport
              φ.continuous x).comp hlam_tend_within)
      exact le_of_tendsto hlim_m (eventually_atTop.mpr ⟨0, fun m _ ↦ hle_m m⟩)
    have hlower : G y ≤ ∫ x, G x ∂ν := by
      have hb_lim : Tendsto (fun j : ℕ ↦ pointwiseResolvent hadm (lam j) φ y) atTop (𝓝 (G y)) :=
        (tendsto_pointwiseResolvent_zero hadm htrans φ.hasCompactSupport
          φ.continuous y).comp hlam_tend_within
      have hge_j : ∀ᶠ j in atTop,
          pointwiseResolvent hadm (lam j) φ y ≤ ∫ x, G x ∂(μj j) :=
        eventually_atTop.mpr ⟨0, fun j _ ↦ by
          rw [← hμj_eq j φ hφ_nn hφ_zero]
          refine integral_mono ?_ (G.integrable _) fun x ↦
            pointwiseResolvent_le_greenPotential hadm htrans (hlam_pos j) φ hφ_nn x
          exact (pointwiseResolventBCF hadm (hlam_pos j) φ.continuous.measurable
            (norm_nonneg _) (c_c_abs_le_norm φ)).integrable _⟩
      exact le_of_clusterPt_finiteMeasure hcl hcont hb_lim hge_j
    exact le_antisymm hupper hlower

end PenalizedRiesz

end ProbabilityTheory
