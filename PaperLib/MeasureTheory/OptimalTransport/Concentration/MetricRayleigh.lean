module

public import PaperLib.MeasureTheory.OptimalTransport.Concentration.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Function.LocalLipschitzConstant

/-!
# Metric Rayleigh Eigenvalues and Separation Bounds

This module defines the metric Rayleigh quotient and $k$-th min-max Rayleigh eigenvalue
$\lambda_k(\mu)$ on a pseudo-metric measure space $(X, d, \mu)$ using
`TauCeti.localLipschitzConstant`, and proves the eigenvalue–separation inequality
(Shioya Proposition 2.38):
$$\mathrm{Sep}(\mu; \kappa_0, \dots, \kappa_k)^2 \cdot \lambda_k(\mu) \cdot \min_i \kappa_i \le 4,$$
together with the resulting $k$-Lévy criterion ($\lambda_k(\mu_n) \to \infty \implies k$-Lévy
family).

## Main declarations

* `MeasureTheory.metricRayleighQuotient`, `MeasureTheory.metricRayleighQuotient_def`: metric
  Rayleigh quotient built from `TauCeti.localLipschitzConstant`.
* `MeasureTheory.metricRayleighEigenvalue`, `MeasureTheory.metricRayleighEigenvalue_le`: $k$-th
  metric Rayleigh eigenvalue over $(k + 1)$-dimensional subspaces of Lipschitz functions.
* `MeasureTheory.separationDist_sq_mul_metricRayleighEigenvalue_le`: squared eigenvalue–separation
  inequality.
* `MeasureTheory.separationDist_le_two_div_sqrt_metricRayleighEigenvalue`: square-root
  eigenvalue–separation inequality.
* `MeasureTheory.isKLevyFamily_of_tendsto_metricRayleighEigenvalue`: divergence of the $k$-th
  metric Rayleigh eigenvalue implies a $k$-Lévy family.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section MetricRayleigh

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The metric Rayleigh quotient of `u` with respect to `μ`:
`(∫⁻ x, localLipschitzConstant u x ^ 2 ∂μ) / (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ)`. -/
def metricRayleighQuotient (μ : Measure X) (u : X → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂μ) / ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ

/-- Definitional unfolding of `MeasureTheory.metricRayleighQuotient`. -/
theorem metricRayleighQuotient_def (μ : Measure X) (u : X → ℝ) :
    metricRayleighQuotient μ u =
      (∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂μ) / ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ := rfl

/-- The $k$-th metric Rayleigh eigenvalue $\lambda_k(\mu)$ over $(k+1)$-dimensional subspaces of
globally Lipschitz functions with positive $L^2(\mu)$-norm off $0$. -/
def metricRayleighEigenvalue (μ : Measure X) (k : ℕ) : ℝ≥0∞ :=
  ⨅ (L : Submodule ℝ (X → ℝ)) (_ : Module.finrank ℝ L = k + 1)
    (_ : ∀ u ∈ L, ∃ K : ℝ≥0, LipschitzWith K u)
    (_ : ∀ u ∈ L, u ≠ 0 → 0 < ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ),
    ⨆ (u ∈ L) (_ : u ≠ 0), metricRayleighQuotient μ u

/-- Upper bound criterion for `MeasureTheory.metricRayleighEigenvalue`. -/
theorem metricRayleighEigenvalue_le {μ : Measure X} {k : ℕ} {c : ℝ≥0∞}
    (L : Submodule ℝ (X → ℝ)) (hdim : Module.finrank ℝ L = k + 1)
    (hlip : ∀ u ∈ L, ∃ K : ℝ≥0, LipschitzWith K u)
    (hpos : ∀ u ∈ L, u ≠ 0 → 0 < ∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ)
    (hbound : ∀ u ∈ L, u ≠ 0 → metricRayleighQuotient μ u ≤ c) :
    metricRayleighEigenvalue μ k ≤ c :=
  iInf_le_of_le L <| iInf_le_of_le hdim <| iInf_le_of_le hlip <| iInf_le_of_le hpos <|
    iSup₂_le fun u hu ↦ iSup_le fun hu0 ↦ hbound u hu hu0

private lemma ofReal_sq_mul_metricRayleighEigenvalue_le [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ} {κ : Fin (k + 1) → ℝ≥0∞}
    (hκ : ∀ i, 0 < κ i) {d : ℝ} (hd : 0 < d) (hlt_sep : ENNReal.ofReal d < separationDist μ κ) :
    ENNReal.ofReal d ^ 2 *
      (metricRayleighEigenvalue μ k * Finset.univ.inf' Finset.univ_nonempty κ) ≤ 4 := by
  set κ_min : ℝ≥0∞ := Finset.univ.inf' Finset.univ_nonempty κ
  have hκ_min_pos : 0 < κ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hκ i
  rw [separationDist_def] at hlt_sep; simp only [lt_iSup_iff] at hlt_sep
  obtain ⟨A, hAm, hAμ, hdD⟩ := hlt_sep
  set D : ℝ≥0∞ := ⨅ (i : Fin (k + 1)) (j : Fin (k + 1)) (_ : i ≠ j), setInfEdist (A i) (A j)
  obtain ⟨d₁, hd_lt_d₁, hd₁_lt_D⟩ : ∃ d₁ : ℝ, d < d₁ ∧ ENNReal.ofReal d₁ < D := by
    rcases eq_or_ne D ∞ with hDtop | hDfin
    · exact ⟨d + 1, by linarith, by rw [hDtop]; exact ENNReal.ofReal_lt_top⟩
    · have hDpos : 0 < D.toReal := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hdD).ne' hDfin
      have hltR : d < D.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hDpos).mp (by rwa [ENNReal.ofReal_toReal hDfin])
      refine ⟨(d + D.toReal) / 2, by linarith, ?_⟩
      have hof := (ENNReal.ofReal_lt_ofReal_iff hDpos).mpr
        (by linarith : (d + D.toReal) / 2 < D.toReal)
      rwa [ENNReal.ofReal_toReal hDfin] at hof
  set r : ℝ := d / 2; set r' : ℝ := d₁ / 2
  have hr : 0 < r := half_pos hd; have hrr' : r < r' := by simp only [r, r']; linarith
  let K_r : ℝ≥0 := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
  let u : Fin (k + 1) → X → ℝ := fun i x ↦ max (1 - Metric.infDist x (A i) / r) 0
  have hu_lip : ∀ i, LipschitzWith K_r (u i) := fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [u, Real.dist_eq, K_r]
    have h1 := abs_max_sub_max_le_abs (1 - Metric.infDist x (A i) / r)
      (1 - Metric.infDist y (A i) / r) 0
    have h2 : |(1 - Metric.infDist x (A i) / r) - (1 - Metric.infDist y (A i) / r)| =
        r⁻¹ * |Metric.infDist x (A i) - Metric.infDist y (A i)| := by
      rw [show (1 - Metric.infDist x (A i) / r) - (1 - Metric.infDist y (A i) / r) =
          -(r⁻¹ * (Metric.infDist x (A i) - Metric.infDist y (A i))) by ring,
        abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    exact h1.trans <| h2.trans_le <| mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt (A i)).dist_le_mul x y)
      (inv_pos.mpr hr).le
  have hA_ne : ∀ i, (A i).Nonempty := fun i ↦
    nonempty_of_measure_ne_zero ((hκ i).trans_le (hAμ i)).ne'
  have hu_on_A : ∀ i, ∀ x ∈ A i, u i x = 1 := fun i x hx ↦ by
    simp [u, Metric.infDist_zero_of_mem hx]
  have hu_zero : ∀ i, ∀ x, x ∉ Metric.thickening r (A i) → u i x = 0 := fun i x hx ↦
    max_eq_right <| by
      have hge : r ≤ Metric.infDist x (A i) := by
        by_contra hlt
        exact hx ((Metric.mem_thickening_iff_infDist_lt (hA_ne i)).mpr (not_le.mp hlt))
      linarith [(one_le_div hr).mpr hge]
  let W : Fin (k + 1) → Set X := fun i ↦ Metric.thickening r' (A i)
  have hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j) := fun i j hij ↦
    disjoint_left.mpr fun x hxi hxj ↦ by
      obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hxi
      obtain ⟨b, hb, hxb⟩ := Metric.mem_thickening_iff.mp hxj
      have hab_edist : ENNReal.ofReal d₁ < ENNReal.ofReal (dist a b) := by
        rw [← edist_dist]
        exact hd₁_lt_D.trans_le (((iInf_le _ i).trans ((iInf_le _ j).trans (iInf_le _ hij))).trans
          (setInfEdist_le_edist ha hb))
      have hab_pos : 0 < dist a b := by
        by_contra h0; push Not at h0
        rw [le_antisymm h0 dist_nonneg, ENNReal.ofReal_zero] at hab_edist
        exact not_lt_zero hab_edist
      have hab : d₁ < dist a b := (ENNReal.ofReal_lt_ofReal_iff hab_pos).mp hab_edist
      have htri : dist a b ≤ dist x a + dist x b := by rw [dist_comm x a]; exact dist_triangle a x b
      linarith [show d₁ = 2 * r' by simp only [r']; ring]
  have hU_sub_W : ∀ i, Metric.thickening r (A i) ⊆ W i := fun i ↦ Metric.thickening_mono hrr'.le _
  have hsum_on_W : ∀ (c : Fin (k + 1) → ℝ) (i : Fin (k + 1)) (w : X), w ∈ W i →
      (∑ j, c j • u j) w = c i * u i w := fun c i w hw ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hu_zero j w fun h ↦ disjoint_left.mp (hW_disj hji.symm) hw (hU_sub_W j h), mul_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hu_indep : LinearIndependent ℝ u := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    obtain ⟨a, ha⟩ := hA_ne i; have hval := congrFun hc a
    rwa [hsum_on_W c i a (Metric.self_subset_thickening (by linarith) _ ha), hu_on_A i a ha,
      mul_one] at hval
  let L : Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range u)
  have hL_eval : ∀ v ∈ L, v ≠ 0 →
      0 < ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ ∧ metricRayleighQuotient μ v ≤ ENNReal.ofReal r⁻¹ ^ 2 / κ_min := by
    intro v hv hv0; rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv; obtain ⟨c, rfl⟩ := hv
    have hfin : (c.sum fun i a ↦ a • u i) = ∑ i : Fin (k + 1), c i • u i :=
      Finsupp.sum_fintype c (fun i a ↦ a • u i) (fun _ ↦ zero_smul _ _)
    have hc_pos : 0 < ∑ i : Fin (k + 1), ‖c i‖ₑ ^ 2 := by
      have hex : ∃ i, c i ≠ 0 := by
        by_contra hall; push Not at hall; apply hv0; rw [hfin]; ext x; simp [hall]
      obtain ⟨i, hi⟩ := hex
      have hsq_pos : 0 < ‖c i‖ₑ ^ 2 := by
        rw [sq]; exact ENNReal.mul_pos (eNorm_pos.mpr hi).ne' (eNorm_pos.mpr hi).ne'
      exact hsq_pos.trans_le
        (Finset.single_le_sum (f := fun j ↦ ‖c j‖ₑ ^ 2) (fun _ _ ↦ bot_le) (Finset.mem_univ i))
    have hc_fin : ∑ i : Fin (k + 1), ‖c i‖ₑ ^ 2 ≠ ∞ :=
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.pow_lt_top eNorm_lt_top).ne
    have hden : κ_min * (∑ i, ‖c i‖ₑ ^ 2) ≤ ∫⁻ x, ‖(c.sum fun i a ↦ a • u i) x‖ₑ ^ 2 ∂μ := by
      have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := fun _ _ h ↦
        (hW_disj h).mono (Metric.self_subset_thickening (by linarith) _)
          (Metric.self_subset_thickening (by linarith) _)
      calc κ_min * (∑ i, ‖c i‖ₑ ^ 2)
          = ∑ i, ‖c i‖ₑ ^ 2 * κ_min := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ i, ‖c i‖ₑ ^ 2 * μ (A i) := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_right ((Finset.inf'_le κ (Finset.mem_univ i)).trans (hAμ i)) _
        _ = ∑ i, ∫⁻ x in A i, ‖(∑ j, c j • u j) x‖ₑ ^ 2 ∂μ :=
            Finset.sum_congr rfl fun i _ ↦ (setLIntegral_const _ _).symm.trans <|
              setLIntegral_congr_fun (hAm i) fun x hx ↦ by
                rw [hsum_on_W c i x (Metric.self_subset_thickening (by linarith) _ hx),
                  hu_on_A i x hx, mul_one]
        _ = ∫⁻ x in ⋃ i, A i, ‖(∑ j, c j • u j) x‖ₑ ^ 2 ∂μ := by
            rw [lintegral_iUnion hAm hA_disj, tsum_fintype]
        _ ≤ ∫⁻ x, ‖(c.sum fun i a ↦ a • u i) x‖ₑ ^ 2 ∂μ := by
            rw [hfin]; exact setLIntegral_le_lintegral _ _
    have hnum : ∫⁻ x, TauCeti.localLipschitzConstant (c.sum fun i a ↦ a • u i) x ^ 2 ∂μ ≤
        ENNReal.ofReal r⁻¹ ^ 2 * ∑ i, ‖c i‖ₑ ^ 2 := by
      rw [hfin]; let v_sum : X → ℝ := ∑ i : Fin (k + 1), c i • u i
      have hW_meas : ∀ i, MeasurableSet (W i) := fun _ ↦ Metric.isOpen_thickening.measurableSet
      have hcompl_zero : ∀ x ∈ (⋃ i, W i)ᶜ,
          TauCeti.localLipschitzConstant v_sum x = 0 := fun x hx ↦ by
        have hball : ∀ y ∈ Metric.ball x (r' - r), v_sum y = 0 := fun y hy ↦ by
          simp only [v_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [hu_zero i y fun hyi ↦ by
            obtain ⟨a, ha, hya⟩ := Metric.mem_thickening_iff.mp hyi
            have hxa : dist x a < r' := (dist_triangle x y a).trans_lt <| by
              rw [dist_comm x y]; linarith [Metric.mem_ball.mp hy]
            exact hx (mem_iUnion.mpr ⟨i, Metric.mem_thickening_iff.mpr ⟨a, ha, hxa⟩⟩), mul_zero]
        refine nonpos_iff_eq_zero.mp <| TauCeti.localLipschitzConstant_le_of_eventually_le ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x (sub_pos.mpr hrr'))] with y hy
        rw [hball y hy, hball x (Metric.mem_ball_self (sub_pos.mpr hrr')), edist_self]; exact bot_le
      have hWi_bd : ∀ i, ∀ x ∈ W i,
          TauCeti.localLipschitzConstant v_sum x ≤ ‖c i‖ₑ * ENNReal.ofReal r⁻¹ := fun i x hx ↦ by
        have hlip_on : LipschitzOnWith (‖c i‖₊ * K_r) v_sum (W i) :=
          LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
            dsimp only [v_sum]
            rw [hsum_on_W c i y hy, hsum_on_W c i z hz, Real.dist_eq, ← mul_sub, abs_mul,
              NNReal.coe_mul, coe_nnNorm, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.dist_eq] using (hu_lip i).dist_le_mul y z) (abs_nonneg _)
        have hle := hlip_on.localLipschitzConstant_le (Metric.isOpen_thickening.mem_nhds hx)
        rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm] at hle
        rwa [ENNReal.ofReal_eq_coe_nnreal (inv_pos.mpr hr).le]
      have hzero_int : ∫⁻ x in (⋃ i, W i)ᶜ, TauCeti.localLipschitzConstant v_sum x ^ 2 ∂μ = 0 :=
        (setLIntegral_congr_fun (MeasurableSet.iUnion hW_meas).compl fun x hx ↦ by
          rw [hcompl_zero x hx, zero_pow two_ne_zero]).trans (by simp)
      rw [← lintegral_add_compl _ (MeasurableSet.iUnion hW_meas), hzero_int, add_zero,
        lintegral_iUnion hW_meas hW_disj, tsum_fintype]
      calc ∑ i, ∫⁻ x in W i, TauCeti.localLipschitzConstant v_sum x ^ 2 ∂μ
          ≤ ∑ i, ∫⁻ _x in W i, (‖c i‖ₑ * ENNReal.ofReal r⁻¹) ^ 2 ∂μ :=
            Finset.sum_le_sum fun i _ ↦ setLIntegral_mono' (hW_meas i) fun x hx ↦
              pow_le_pow_left' (hWi_bd i x hx) 2
        _ = ∑ i, (‖c i‖ₑ * ENNReal.ofReal r⁻¹) ^ 2 * μ (W i) :=
            Finset.sum_congr rfl fun i _ ↦ setLIntegral_const (W i) _
        _ ≤ ∑ i, (‖c i‖ₑ * ENNReal.ofReal r⁻¹) ^ 2 * 1 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_right prob_le_one _
        _ = ENNReal.ofReal r⁻¹ ^ 2 * ∑ i, ‖c i‖ₑ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_one, mul_pow, mul_comm]
    refine ⟨(ENNReal.mul_pos hκ_min_pos.ne' hc_pos.ne').trans_le hden, ?_⟩
    rw [metricRayleighQuotient_def]
    exact (ENNReal.div_le_div hnum hden).trans_eq <| by
      rw [mul_comm κ_min, mul_comm (ENNReal.ofReal r⁻¹ ^ 2),
        ENNReal.mul_div_mul_left _ _ hc_pos.ne' hc_fin]
  have hlam_le : metricRayleighEigenvalue μ k ≤ ENNReal.ofReal r⁻¹ ^ 2 / κ_min :=
    metricRayleighEigenvalue_le L (by rw [finrank_span_eq_card hu_indep, Fintype.card_fin])
      (fun v hv ↦ by
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv; obtain ⟨c, rfl⟩ := hv
        rw [Finsupp.sum_fintype c (fun i a ↦ a • u i) (fun _ ↦ zero_smul _ _)]
        refine ⟨∑ i : Fin (k + 1), ‖c i‖₊ * K_r, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
          coe_nnNorm, Real.dist_eq]
        rw [← Finset.sum_sub_distrib, Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
          rw [← mul_sub, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.dist_eq] using (hu_lip i).dist_le_mul x y) (abs_nonneg _))
      (fun v hv hv0 ↦ (hL_eval v hv hv0).1) (fun v hv hv0 ↦ (hL_eval v hv hv0).2)
  have hκ_fin : κ_min ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top _ _)
    ((Finset.inf'_le κ (Finset.mem_univ ⟨0, Nat.succ_pos k⟩)).trans (hAμ _))
  have hΛ_le : metricRayleighEigenvalue μ k * κ_min ≤ ENNReal.ofReal r⁻¹ ^ 2 :=
    (mul_le_mul_left hlam_le _).trans_eq (ENNReal.div_mul_cancel hκ_min_pos.ne' hκ_fin)
  have hprod : ENNReal.ofReal d ^ 2 * ENNReal.ofReal r⁻¹ ^ 2 = 4 := by
    rw [← mul_pow, ← ENNReal.ofReal_mul hd.le,
      show d * r⁻¹ = 2 by simp only [r]; field_simp [hd.ne'], ENNReal.ofReal_ofNat]; norm_num
  exact (mul_le_mul_right hΛ_le _).trans_eq hprod

/-- **Eigenvalue–separation inequality**:
`separationDist μ κ ^ 2 * (metricRayleighEigenvalue μ k * min_i κ_i) ≤ 4`. -/
theorem separationDist_sq_mul_metricRayleighEigenvalue_le [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ} {κ : Fin (k + 1) → ℝ≥0∞}
    (hκ : ∀ i, 0 < κ i) :
    separationDist μ κ ^ 2 *
      (metricRayleighEigenvalue μ k * Finset.univ.inf' Finset.univ_nonempty κ) ≤ 4 := by
  set Λ : ℝ≥0∞ := metricRayleighEigenvalue μ k * Finset.univ.inf' Finset.univ_nonempty κ with hΛ_def
  set S : ℝ≥0∞ := separationDist μ κ with hS_def
  rcases eq_or_ne S 0 with hS0 | hS0; · simp [hS0]
  rcases eq_or_ne S ∞ with hStop | hSfin
  · have hΛ0 : Λ = 0 := by
      by_contra hΛne; rcases eq_or_ne Λ ∞ with hΛtop | hΛfin
      · have h1 := ofReal_sq_mul_metricRayleighEigenvalue_le μ hκ zero_lt_one
          (by rw [← hS_def, hStop]; exact ENNReal.ofReal_lt_top)
        rw [← hΛ_def, hΛtop, ENNReal.ofReal_one, one_pow, one_mul] at h1
        exact (by norm_num : (4 : ℝ≥0∞) < ∞).not_ge h1
      · set d : ℝ := Real.sqrt (5 / Λ.toReal)
        have hΛR : 0 < Λ.toReal := ENNReal.toReal_pos hΛne hΛfin
        have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
        have h1 := ofReal_sq_mul_metricRayleighEigenvalue_le μ hκ hd_pos
          (by rw [← hS_def, hStop]; exact ENNReal.ofReal_lt_top)
        rw [← hΛ_def, ← ENNReal.ofReal_toReal hΛfin, ← ENNReal.ofReal_pow hd_pos.le,
          ← ENNReal.ofReal_mul (sq_nonneg d), Real.sq_sqrt (by positivity),
          div_mul_cancel₀ _ hΛR.ne', show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num] at h1
        linarith [(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1]
    simp [hΛ0]
  · have hSR_pos : 0 < S.toReal := ENNReal.toReal_pos hS0 hSfin
    have hseq : ∀ n : ℕ, ENNReal.ofReal (S.toReal * (1 - (n + 2 : ℝ)⁻¹)) ^ 2 * Λ ≤ 4 := fun n ↦ by
      have hinv_pos : 0 < (n + 2 : ℝ)⁻¹ := by positivity
      have hinv_lt : (n + 2 : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine ofReal_sq_mul_metricRayleighEigenvalue_le μ hκ (mul_pos hSR_pos (by linarith)) ?_
      rw [← hS_def]
      have hlt : ENNReal.ofReal (S.toReal * (1 - (n + 2 : ℝ)⁻¹)) < ENNReal.ofReal S.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hSR_pos).mpr (by nlinarith)
      rwa [ENNReal.ofReal_toReal hSfin] at hlt
    have hreal : Tendsto (fun n : ℕ ↦ S.toReal * (1 - (n + 2 : ℝ)⁻¹)) atTop (𝓝 S.toReal) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n + 2 : ℝ)⁻¹) atTop (𝓝 (1 - 0)))
    have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (S.toReal * (1 - (n + 2 : ℝ)⁻¹)))
        atTop (𝓝 S) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      rwa [ENNReal.ofReal_toReal hSfin] at h
    exact le_of_tendsto (ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp hof) (Or.inl (pow_ne_zero 2 hS0)))
      (Eventually.of_forall hseq)

/-- **Square-root eigenvalue–separation inequality**:
`separationDist μ κ ≤ 2 / (metricRayleighEigenvalue μ k * min_i κ_i) ^ (2⁻¹ : ℝ)`. -/
theorem separationDist_le_two_div_sqrt_metricRayleighEigenvalue [OpensMeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : ℕ} {κ : Fin (k + 1) → ℝ≥0∞}
    (hκ : ∀ i, 0 < κ i) :
    separationDist μ κ ≤
      2 / (metricRayleighEigenvalue μ k * Finset.univ.inf' Finset.univ_nonempty κ) ^ (2⁻¹ : ℝ) := by
  set Λ : ℝ≥0∞ := metricRayleighEigenvalue μ k * Finset.univ.inf' Finset.univ_nonempty κ
  have hsq : separationDist μ κ ^ 2 * Λ ≤ 4 :=
    separationDist_sq_mul_metricRayleighEigenvalue_le μ hκ
  rcases eq_or_ne Λ 0 with hΛ0 | hΛ0
  · rw [hΛ0, ENNReal.zero_rpow_of_pos (by positivity), ENNReal.div_zero two_ne_zero]; exact le_top
  rcases eq_or_ne Λ ∞ with hΛtop | hΛfin
  · have hS0 : separationDist μ κ = 0 := by
      by_contra hS; rw [hΛtop, ENNReal.mul_top (pow_ne_zero 2 hS)] at hsq
      exact (by norm_num : (4 : ℝ≥0∞) < ∞).not_ge hsq
    simp [hS0]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hΛ0) hΛfin).ne')
    (Or.inl (ENNReal.rpow_ne_top_of_nonneg (by positivity) hΛfin))]
  have hpow : (separationDist μ κ * Λ ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
      inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two, ENNReal.rpow_two]
    exact hsq.trans (by norm_num)
  have h1 := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one,
    ENNReal.rpow_one] at h1

/-- **Divergence of the $k$-th metric Rayleigh eigenvalue implies a $k$-Lévy family**: if
`metricRayleighEigenvalue (μ n) k → ∞`, then `IsKLevyFamily k μ`. -/
theorem isKLevyFamily_of_tendsto_metricRayleighEigenvalue {k : ℕ}
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, OpensMeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (μ n)]
    (htend : Tendsto (fun n ↦ metricRayleighEigenvalue (μ n) k) atTop (𝓝 ⊤)) :
    IsKLevyFamily k μ := by
  intro κ hκ
  set κ_min : ℝ≥0∞ := Finset.univ.inf' Finset.univ_nonempty κ
  have hκ_pos : 0 < κ_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hκ i
  have hdiv_zero :
      Tendsto (fun n ↦ (2 : ℝ≥0∞) / (metricRayleighEigenvalue (μ n) k * κ_min) ^ (2⁻¹ : ℝ))
        atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]; intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hεfin; · exact ⟨0, fun _ _ ↦ le_top⟩
    rcases eq_or_ne κ_min ∞ with htop | hfin
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend.eventually (Ici_mem_nhds (by simp : (1 : ℝ≥0∞) < ⊤)))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [htop, ENNReal.mul_top (zero_lt_one.trans_le (hN n hn)).ne',
        ENNReal.top_rpow_of_pos (by positivity), ENNReal.div_top]; exact bot_le
    · have hbound_lt : (2 / ε) ^ (2 : ℝ) / κ_min < ⊤ :=
        ENNReal.div_lt_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity)
            (ENNReal.div_ne_top (by simp) hε.ne'))
          hκ_pos.ne'
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (Ici_mem_nhds hbound_lt))
      refine ⟨N, fun n hn ↦ ENNReal.div_le_of_le_mul ?_⟩
      have hmul : (2 / ε) ^ (2 : ℝ) ≤ metricRayleighEigenvalue (μ n) k * κ_min :=
        (ENNReal.div_mul_cancel hκ_pos.ne' hfin).symm.le.trans (mul_le_mul_left (hN n hn) _)
      have hsqrt : 2 / ε ≤ (metricRayleighEigenvalue (μ n) k * κ_min) ^ (2⁻¹ : ℝ) := by
        have h1 := ENNReal.rpow_le_rpow hmul (by positivity : (0 : ℝ) ≤ 2⁻¹)
        rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at h1
      rw [mul_comm]
      exact (ENNReal.div_mul_cancel hε.ne' hεfin).symm.le.trans (mul_le_mul_left hsqrt _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv_zero
    (fun _ ↦ bot_le) (fun n ↦ separationDist_le_two_div_sqrt_metricRayleighEigenvalue (μ n) hκ)

end MetricRayleigh

end MeasureTheory
