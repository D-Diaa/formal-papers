module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannAvgLimit

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong $L^1$ Spatial Density and Reciprocal Damping Denominator Limits

For any weak $L^1$ Boltzmann limit `W : WeakBoltzmannLimit B f₀`, upgrades bounded velocity
averaging to full-sequence strong $L^1$ convergence of the spatial density
$\rho_n(t, x) = \int_{\mathbb{R}^d} f_n(t, x, v)\,dv$ and proves full-sequence strong $L^1$
convergence of the reciprocal four-fold damping denominator $D_{m_n}^{-1} \to 1$ on bounded
velocity-sphere cylinders.

## Main declarations

- `MeasureTheory.weakBoltzmannLimit_tendsto_L1_spatialDensity`: full spatial density convergence
  $\int f_n(t, x, v)\,dv \to \int f(t, x, v)\,dv$ in $L^1((0, T] \times \overline{B}(0, R_x))$.
- `MeasureTheory.weakBoltzmannLimit_tendsto_L1_inv_dampedDenom`: reciprocal four-fold damping
  denominator convergence $D_{m_n}^{-1} \to 1$ in
  $L^1((0, T] \times \overline{B}(0, R_x) \times \overline{B}(0, R)^2 \times \mathbb{S}^{d-1})$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Strong $L^1$ Spatial Density Convergence -/

section SpatialDensityLimit

/-- Full-sequence strong $L^1((0, T] \times \overline{B}(0, R_x))$ convergence of the spatial
density $\rho_n(t, x) = \int_{\mathbb{R}^d} f_n(t, x, v)\,dv \to \int f(t, x, v)\,dv$. -/
theorem weakBoltzmannLimit_tendsto_L1_spatialDensity {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx : ℝ} (hT : 0 < T) (hRx : 0 < Rx) :
    Tendsto (fun n ↦ ∫ p : ℝ × EuclideanSpace ℝ (Fin d) in
        Set.Ioc 0 T ×ˢ Metric.closedBall 0 Rx,
      |(∫ v : EuclideanSpace ℝ (Fin d), W.S.f n p.1 p.2 v) -
        ∫ v : EuclideanSpace ℝ (Fin d), W.fSt p.1 p.2 v|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_Rx : Set E := Metric.closedBall (0 : E) Rx
  let μ : Measure (ℝ × E) := volume.restrict (Set.Ioc 0 T ×ˢ B_Rx)
  have h1m : Measurable (fun _ : E ↦ (1 : ℝ)) := measurable_const
  have h1b : ∀ v : E, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  have hw := W.weak_spacetime T hT
  have hfn_full : ∀ n, Integrable (fun p : ℝ × E ↦ ∫ v : E, W.S.f n p.1 p.2 v) μ ∧
      ∀ᵐ p : ℝ × E ∂μ, Integrable (fun v : E ↦ W.S.f n p.1 p.2 v) volume := fun n ↦ by
    have h := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := Set.univ)
      zero_le_one h1m h1b (W.S.meas n) (hw.1 n)
    exact ⟨by simpa only [Measure.restrict_univ, one_mul] using h.1,
      by simpa only [Measure.restrict_univ, one_mul] using h.2.1⟩
  have hfst_full : Integrable (fun p : ℝ × E ↦ ∫ v : E, W.fSt p.1 p.2 v) μ ∧
      ∀ᵐ p : ℝ × E ∂μ, Integrable (fun v : E ↦ W.fSt p.1 p.2 v) volume := by
    have h := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := Set.univ)
      zero_le_one h1m h1b W.fSt_meas hw.2.1
    exact ⟨by simpa only [Measure.restrict_univ, one_mul] using h.1,
      by simpa only [Measure.restrict_univ, one_mul] using h.2.1⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := max 1 (Real.sqrt (8 * T * (W.S.C₀ + 1) / ε))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_sq : 8 * T * (W.S.C₀ + 1) / ε ≤ R ^ 2 := by
    have h1 : Real.sqrt (8 * T * (W.S.C₀ + 1) / ε) ≤ R := le_max_right _ _
    have hnn : 0 ≤ 8 * T * (W.S.C₀ + 1) / ε := by
      have hC1 : 0 ≤ W.S.C₀ + 1 := by linarith [W.S.hC₀]
      positivity
    rw [← Real.sq_sqrt hnn]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (8 * T * (W.S.C₀ + 1) / ε)]) h1
  let B_R : Set E := Metric.closedBall (0 : E) R
  have htail_n : ∀ n, (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_Rᶜ),
      W.S.f n q.1 q.2.1 q.2.2) ≤ T * (W.S.C₀ / R ^ 2) := fun n ↦ by
    have hsub : Set.Ioc 0 T ×ˢ ((Set.univ : Set E) ×ˢ B_Rᶜ) ⊆
        Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) :=
      Set.prod_mono Subset.rfl (Set.subset_univ _)
    have hprod : Integrable (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.univ ×ˢ B_Rᶜ))) := by
      have hi : Integrable (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
          (volume.restrict (Set.Ioc 0 T ×ˢ ((Set.univ : Set E) ×ˢ B_Rᶜ))) :=
        (hw.1 n).mono_measure (Measure.restrict_mono hsub le_rfl)
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hprod]
    calc (∫ t in Set.Ioc (0 : ℝ) T, ∫ p : E × E in Set.univ ×ˢ B_Rᶜ, W.S.f n t p.1 p.2)
        ≤ ∫ _ in Set.Ioc (0 : ℝ) T, W.S.C₀ / R ^ 2 :=
          integral_mono_ae hprod.integral_prod_left
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
              have hle : (∫ p : E × E in Set.univ ×ˢ B_Rᶜ, W.S.f n t p.1 p.2) ≤
                  ∫ p : E × E in Set.univ ×ˢ B_Rᶜ,
                    (1 + ‖p.2‖ ^ 2) * W.S.f n t p.1 p.2 / R ^ 2 := by
                refine setIntegral_mono_on (W.S.integrable_slice n ht.1.le).integrableOn
                  ((W.S.integrable_vel_moment n ht.1.le).div_const _).integrableOn
                  (MeasurableSet.univ.prod measurableSet_closedBall.compl) fun p hp ↦ ?_
                have hgt : R < ‖p.2‖ := by
                  simpa [B_R, Metric.mem_closedBall, dist_zero_right, not_le] using hp.2
                have hR2 : R ^ 2 ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith
                rw [le_div_iff₀ (sq_pos_of_pos hR_pos), mul_comm]
                exact mul_le_mul_of_nonneg_right hR2 (W.S.nonneg n ht.1.le p.1 p.2)
              refine hle.trans ?_
              rw [integral_div]
              exact div_le_div_of_nonneg_right
                ((setIntegral_le_integral (W.S.integrable_vel_moment n ht.1.le)
                  (Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
                    (W.S.nonneg n ht.1.le p.1 p.2))).trans (W.S.integral_vel_moment_le n ht.1.le))
                (sq_nonneg R))
      _ = T * (W.S.C₀ / R ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le]
  have htail_st : (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_Rᶜ),
      W.fSt q.1 q.2.1 q.2.2) ≤ T * (W.S.C₀ / R ^ 2) := by
    have hsub : Set.Ioc 0 T ×ˢ ((Set.univ : Set E) ×ˢ B_Rᶜ) ⊆
        Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) :=
      Set.prod_mono Subset.rfl (Set.subset_univ _)
    have hlim := hw.tendsto_setIntegral (s := Set.Ioc 0 T ×ˢ ((Set.univ : Set E) ×ˢ B_Rᶜ))
      (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_closedBall.compl))
    rw [Measure.restrict_restrict_of_subset hsub] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall htail_n)
  have htail_bound : ∀ {g : ℝ → E → E → ℝ},
      Measurable (fun q : ℝ × (E × E) ↦ g q.1 q.2.1 q.2.2) →
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x v, 0 ≤ g t x v) →
      IntegrableOn (fun q : ℝ × (E × E) ↦ g q.1 q.2.1 q.2.2) (Set.Ioc 0 T ×ˢ Set.univ) volume →
      Integrable (fun p : ℝ × E ↦ ∫ v in B_Rᶜ, g p.1 p.2 v) μ ∧
      (∫ p, (∫ v in B_Rᶜ, g p.1 p.2 v) ∂μ) ≤
        ∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ (Set.univ ×ˢ B_Rᶜ), g q.1 q.2.1 q.2.2 := by
    intro g hgm hgnn hgi
    let S_c : Set (ℝ × (E × E)) := Set.Ioc 0 T ×ˢ ((Set.univ : Set E) ×ˢ B_Rᶜ)
    have hSc_m : MeasurableSet S_c :=
      measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_closedBall.compl)
    let g_c : ℝ → E → E → ℝ := fun t x v ↦ if R < ‖v‖ then g t x v else 0
    have hgc_m : Measurable (fun q : ℝ × (E × E) ↦ g_c q.1 q.2.1 q.2.2) :=
      Measurable.ite (measurableSet_lt measurable_const
        (continuous_norm.measurable.comp measurable_snd.snd)) hgm measurable_const
    have hgc_i : IntegrableOn (fun q : ℝ × (E × E) ↦ g_c q.1 q.2.1 q.2.2)
        (Set.Ioc 0 T ×ˢ Set.univ) volume :=
      hgi.mono' hgc_m.aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono fun q hq ↦ by
          dsimp only [g_c]; split_ifs
          · rw [Real.norm_of_nonneg (hgnn q.1 hq.1 q.2.1 q.2.2)]
          · rw [norm_zero]; exact hgnn q.1 hq.1 q.2.1 q.2.2)
    obtain ⟨hi_c, _, hle_c⟩ := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rᶜ)
      (g := g_c) zero_le_one h1m h1b hgc_m hgc_i
    have hcongr_p : ∀ p : ℝ × E,
        (∫ v in B_Rᶜ, (1 : ℝ) * g_c p.1 p.2 v) = ∫ v in B_Rᶜ, g p.1 p.2 v :=
      fun p ↦ setIntegral_congr_fun measurableSet_closedBall.compl fun v hv ↦ by
        have hgt : R < ‖v‖ := by
          simpa [B_R, Metric.mem_closedBall, dist_zero_right, not_le] using hv
        dsimp only [g_c]; simp [hgt]
    have hi_c' : Integrable (fun p : ℝ × E ↦ ∫ v in B_Rᶜ, g p.1 p.2 v) μ :=
      hi_c.congr (Eventually.of_forall hcongr_p)
    have hle_c' : (∫ p, |∫ v in B_Rᶜ, g p.1 p.2 v| ∂μ) ≤
        1 * ∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ, |g_c q.1 q.2.1 q.2.2| := by
      have h := hle_c
      rwa [integral_congr_ae (Eventually.of_forall fun p ↦ by rw [hcongr_p p])] at h
    refine ⟨hi_c', ?_⟩
    have hnn_p : ∀ᵐ p : ℝ × E ∂μ, 0 ≤ ∫ v in B_Rᶜ, g p.1 p.2 v :=
      (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_closedBall)).mono fun p hp ↦
        setIntegral_nonneg measurableSet_closedBall.compl fun v _ ↦ hgnn p.1 hp.1 p.2 v
    rw [← integral_congr_ae (hnn_p.mono fun p hp ↦ abs_of_nonneg hp)]
    refine hle_c'.trans_eq ?_
    rw [one_mul]
    have hEq_ind : (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ, |g_c q.1 q.2.1 q.2.2|) =
        ∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ, S_c.indicator (fun q ↦ g q.1 q.2.1 q.2.2) q :=
      setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) fun q hq ↦ by
        dsimp only [g_c]
        by_cases hgt : R < ‖q.2.2‖
        · have hv : q.2.2 ∈ B_Rᶜ := by
            simpa [B_R, Metric.mem_closedBall, dist_zero_right, not_le] using hgt
          simp only [hgt, ↓reduceIte, abs_of_nonneg (hgnn q.1 hq.1 q.2.1 q.2.2),
            indicator_of_mem (show q ∈ S_c from ⟨hq.1, Set.mem_univ _, hv⟩)]
        · have hv : q.2.2 ∉ B_Rᶜ := by
            simpa [B_R, Metric.mem_closedBall, dist_zero_right, not_le] using hgt
          simp only [hgt, ↓reduceIte, abs_zero,
            indicator_of_notMem (fun (h : q ∈ S_c) ↦ hv h.2.2)]
    rw [hEq_ind, setIntegral_indicator hSc_m,
      Set.inter_eq_right.mpr (Set.prod_mono Subset.rfl (Set.subset_univ _))]
  have hv_lim := weakBoltzmannLimit_tendsto_L1_velocityAvg hd hB W hT hRx hR_pos
    zero_le_one h1m h1b
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hv_lim) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hball_n : Integrable (fun p : ℝ × E ↦ ∫ v in B_R, (1 : ℝ) * W.S.f n p.1 p.2 v) μ :=
    (velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_R)
      zero_le_one h1m h1b (W.S.meas n) (hw.1 n)).1
  have hball_st : Integrable (fun p : ℝ × E ↦ ∫ v in B_R, (1 : ℝ) * W.fSt p.1 p.2 v) μ :=
    (velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_R)
      zero_le_one h1m h1b W.fSt_meas hw.2.1).1
  have hball_diff : Integrable (fun p : ℝ × E ↦
      |(∫ v in B_R, (1 : ℝ) * W.S.f n p.1 p.2 v) - ∫ v in B_R, (1 : ℝ) * W.fSt p.1 p.2 v|) μ :=
    (hball_n.sub hball_st).abs
  obtain ⟨ht_ni, ht_nle⟩ := htail_bound (W.S.meas n) (fun t ht x v ↦ W.S.nonneg n ht.1.le x v)
    (hw.1 n)
  obtain ⟨ht_si, ht_sle⟩ := htail_bound W.fSt_meas (fun t _ x v ↦ W.fSt_nn t x v) hw.2.1
  have htri_ae : ∀ᵐ p : ℝ × E ∂μ,
      |(∫ v : E, W.S.f n p.1 p.2 v) - ∫ v : E, W.fSt p.1 p.2 v| ≤
        |(∫ v in B_R, (1 : ℝ) * W.S.f n p.1 p.2 v) - ∫ v in B_R, (1 : ℝ) * W.fSt p.1 p.2 v| +
        ((∫ v in B_Rᶜ, W.S.f n p.1 p.2 v) + ∫ v in B_Rᶜ, W.fSt p.1 p.2 v) := by
    filter_upwards [(hfn_full n).2, hfst_full.2,
      ae_restrict_mem (measurableSet_Ioc.prod measurableSet_closedBall)] with p h1 h2 hp
    have he1 := integral_add_compl (measurableSet_closedBall (x := (0 : E)) (ε := R)) h1
    have he2 := integral_add_compl (measurableSet_closedBall (x := (0 : E)) (ε := R)) h2
    have hnn1 : 0 ≤ ∫ v in B_Rᶜ, W.S.f n p.1 p.2 v :=
      setIntegral_nonneg measurableSet_closedBall.compl fun v _ ↦ W.S.nonneg n hp.1.1.le p.2 v
    have hnn2 : 0 ≤ ∫ v in B_Rᶜ, W.fSt p.1 p.2 v :=
      setIntegral_nonneg measurableSet_closedBall.compl fun v _ ↦ W.fSt_nn p.1 p.2 v
    simp only [one_mul]
    rw [← he1, ← he2, show ((∫ v in B_R, W.S.f n p.1 p.2 v) + ∫ v in B_Rᶜ, W.S.f n p.1 p.2 v) -
        ((∫ v in B_R, W.fSt p.1 p.2 v) + ∫ v in B_Rᶜ, W.fSt p.1 p.2 v) =
      ((∫ v in B_R, W.S.f n p.1 p.2 v) - ∫ v in B_R, W.fSt p.1 p.2 v) +
        ((∫ v in B_Rᶜ, W.S.f n p.1 p.2 v) - ∫ v in B_Rᶜ, W.fSt p.1 p.2 v) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2])
  have hmid : (∫ p, |(∫ v in B_R, (1 : ℝ) * W.S.f n p.1 p.2 v) -
      ∫ v in B_R, (1 : ℝ) * W.fSt p.1 p.2 v| ∂μ) < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  have htail_eps : 2 * (T * (W.S.C₀ / R ^ 2)) ≤ ε / 2 := by
    have h1 := (div_le_iff₀ hε).mp hR_sq
    rw [show 2 * (T * (W.S.C₀ / R ^ 2)) = (2 * T * W.S.C₀) / R ^ 2 by ring,
      div_le_iff₀ (sq_pos_of_pos hR_pos)]
    nlinarith [W.S.hC₀]
  have ht_sum : Integrable (fun p : ℝ × E ↦
      (∫ v in B_Rᶜ, W.S.f n p.1 p.2 v) + ∫ v in B_Rᶜ, W.fSt p.1 p.2 v) μ := ht_ni.add ht_si
  calc (∫ p, |(∫ v : E, W.S.f n p.1 p.2 v) - ∫ v : E, W.fSt p.1 p.2 v| ∂μ)
      ≤ ∫ p, (|(∫ v in B_R, (1 : ℝ) * W.S.f n p.1 p.2 v) -
          ∫ v in B_R, (1 : ℝ) * W.fSt p.1 p.2 v| +
          ((∫ v in B_Rᶜ, W.S.f n p.1 p.2 v) + ∫ v in B_Rᶜ, W.fSt p.1 p.2 v)) ∂μ :=
        integral_mono_ae ((hfn_full n).1.sub hfst_full.1).abs
          (hball_diff.add ht_sum) htri_ae
    _ = (∫ p, |(∫ v in B_R, (1 : ℝ) * W.S.f n p.1 p.2 v) -
          ∫ v in B_R, (1 : ℝ) * W.fSt p.1 p.2 v| ∂μ) +
        ((∫ p, (∫ v in B_Rᶜ, W.S.f n p.1 p.2 v) ∂μ) +
          ∫ p, (∫ v in B_Rᶜ, W.fSt p.1 p.2 v) ∂μ) := by
        rw [integral_add hball_diff ht_sum, integral_add ht_ni ht_si]
    _ < ε / 2 + (T * (W.S.C₀ / R ^ 2) + T * (W.S.C₀ / R ^ 2)) := by
        linarith [ht_nle.trans (htail_n n), ht_sle.trans htail_st]
    _ ≤ ε := by linarith

end SpatialDensityLimit

/-! ### Section 2: Strong $L^1$ Convergence of the Reciprocal Damping Denominator -/

section DampedDenomLimit

/-- Elementary pointwise bound on `|(dampedCollisionDenom m a₁ a₂ b₁ b₂)⁻¹ - 1|` via a cutoff
level `M > 0`. -/
private lemma abs_inv_dampedCollisionDenom_sub_one_le {m : ℕ} {M a₁ a₂ b₁ b₂ : ℝ}
    (hM : 0 < M) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    |(dampedCollisionDenom m a₁ a₂ b₁ b₂)⁻¹ - 1| ≤
      ((m : ℝ) + 1)⁻¹ * (4 * M + 2 * M ^ 2) + M⁻¹ * (a₁ + a₂ + b₁ + b₂) := by
  let ε : ℝ := ((m : ℝ) + 1)⁻¹
  let S : ℝ := a₁ + a₂ + b₁ + b₂ + a₁ * a₂ + b₁ * b₂
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hD_ge : 1 ≤ dampedCollisionDenom m a₁ a₂ b₁ b₂ := by
    rw [dampedCollisionDenom_apply]; linarith [mul_nonneg hε.le hS]
  have hD_pos : 0 < dampedCollisionDenom m a₁ a₂ b₁ b₂ := lt_of_lt_of_le zero_lt_one hD_ge
  have hinv_le : (dampedCollisionDenom m a₁ a₂ b₁ b₂)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD_ge
  rw [abs_of_nonpos (sub_nonpos.mpr hinv_le), neg_sub]
  have hsub_eq : 1 - (dampedCollisionDenom m a₁ a₂ b₁ b₂)⁻¹ =
      ε * S / dampedCollisionDenom m a₁ a₂ b₁ b₂ := by
    rw [dampedCollisionDenom_apply]
    dsimp only [ε, S]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hD_pos.ne', hm1]
    ring
  by_cases hle : a₁ ≤ M ∧ a₂ ≤ M ∧ b₁ ≤ M ∧ b₂ ≤ M
  · have hS_le : S ≤ 4 * M + 2 * M ^ 2 := by
      dsimp only [S]
      have h1 : a₁ * a₂ ≤ M ^ 2 := by rw [sq]; exact mul_le_mul hle.1 hle.2.1 ha₂ hM.le
      have h2 : b₁ * b₂ ≤ M ^ 2 := by rw [sq]; exact mul_le_mul hle.2.2.1 hle.2.2.2 hb₂ hM.le
      linarith [hle.1, hle.2.1, hle.2.2.1, hle.2.2.2]
    have h1 : 1 - (dampedCollisionDenom m a₁ a₂ b₁ b₂)⁻¹ ≤ ε * S := by
      rw [hsub_eq]; exact div_le_self (mul_nonneg hε.le hS) hD_ge
    have h2 : 0 ≤ M⁻¹ * (a₁ + a₂ + b₁ + b₂) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hS_le hε.le]
  · have hsum_gt : M < a₁ + a₂ + b₁ + b₂ := by
      by_contra hnot; push Not at hnot
      exact hle ⟨by linarith, by linarith, by linarith, by linarith⟩
    have h1 : 1 ≤ M⁻¹ * (a₁ + a₂ + b₁ + b₂) := by
      rw [← div_eq_inv_mul, one_le_div hM]; exact hsum_gt.le
    have h2 : 0 ≤ (dampedCollisionDenom m a₁ a₂ b₁ b₂)⁻¹ := inv_nonneg.mpr hD_pos.le
    have h3 : 0 ≤ ε * (4 * M + 2 * M ^ 2) := by positivity
    linarith

/-- Slice-level `lintegral` bound for the four collision velocities over `Ω_R × S^{d-1}` using
the involutive measure-preserving elastic collision map `elasticCollisionEquiv`. -/
private lemma four_vel_slice_lintegral_le {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g) (hg_nn : ∀ v, 0 ≤ g v)
    {R : ℝ} (hR : 0 < R) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω_R : Set (E × E) := Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
    let B_2R : Set E := Metric.closedBall 0 (2 * R)
    (∫⁻ r : (E × E) × E in Ω_R ×ˢ (Set.univ : Set E),
        ENNReal.ofReal (g r.1.1 + g r.1.2 + g (elasticPostVel r.1.1 r.1.2 r.2) +
          g (elasticPostVelStar r.1.1 r.1.2 r.2))
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
      4 * volume B_2R * sphereSurfaceMeasure d Set.univ *
        ∫⁻ v : E, ENNReal.ofReal (g v) := by
  intro E Ω_R B_2R
  let B_R : Set E := Metric.closedBall 0 R
  have hgm_e : Measurable (fun v : E ↦ ENNReal.ofReal (g v)) :=
    ENNReal.continuous_ofReal.measurable.comp hg_m
  have h1m : Measurable (fun p : E × E ↦ ENNReal.ofReal (g p.1)) := hgm_e.comp measurable_fst
  have h2m : Measurable (fun p : E × E ↦ ENNReal.ofReal (g p.2)) := hgm_e.comp measurable_snd
  have hm_r : Measurable (fun r : (E × E) × E ↦ ENNReal.ofReal
      (g r.1.1 + g r.1.2 + g (elasticPostVel r.1.1 r.1.2 r.2) +
        g (elasticPostVelStar r.1.1 r.1.2 r.2))) := by
    have hp1 : Measurable (fun r : (E × E) × E ↦ elasticPostVel r.1.1 r.1.2 r.2) := by
      simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
    have hp2 : Measurable (fun r : (E × E) × E ↦ elasticPostVelStar r.1.1 r.1.2 r.2) := by
      simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
    exact ENNReal.continuous_ofReal.measurable.comp
      ((((hg_m.comp measurable_fst.fst).add (hg_m.comp measurable_fst.snd)).add
        (hg_m.comp hp1)).add (hg_m.comp hp2))
  rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm _ hm_r.aemeasurable]
  have hω : ∀ᵐ ω : E ∂sphereSurfaceMeasure d,
      (∫⁻ p : E × E in Ω_R, ENNReal.ofReal (g p.1 + g p.2 + g (elasticPostVel p.1 p.2 ω) +
          g (elasticPostVelStar p.1 p.2 ω)) ∂(volume.prod volume)) ≤
        4 * volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) :=
    ae_norm_eq_one_sphereSurfaceMeasure.mono fun ω hω1 ↦ by
      have h3m : Measurable (fun p : E × E ↦ ENNReal.ofReal (g (elasticPostVel p.1 p.2 ω))) :=
        hgm_e.comp (by
          simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable)
      have h4m : Measurable (fun p : E × E ↦
          ENNReal.ofReal (g (elasticPostVelStar p.1 p.2 ω))) :=
        hgm_e.comp (by
          simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable)
      have hsplit : (∫⁻ p : E × E in Ω_R, ENNReal.ofReal (g p.1 + g p.2 +
            g (elasticPostVel p.1 p.2 ω) + g (elasticPostVelStar p.1 p.2 ω))
            ∂(volume.prod volume)) =
          (∫⁻ p in Ω_R, ENNReal.ofReal (g p.1) ∂(volume.prod volume)) +
          (∫⁻ p in Ω_R, ENNReal.ofReal (g p.2) ∂(volume.prod volume)) +
          (∫⁻ p in Ω_R, ENNReal.ofReal (g (elasticPostVel p.1 p.2 ω)) ∂(volume.prod volume)) +
          (∫⁻ p in Ω_R, ENNReal.ofReal (g (elasticPostVelStar p.1 p.2 ω))
            ∂(volume.prod volume)) := by
        have h12m : Measurable (fun p : E × E ↦ ENNReal.ofReal (g p.1) + ENNReal.ofReal (g p.2)) :=
          h1m.add h2m
        have h123m : Measurable (fun p : E × E ↦
            ENNReal.ofReal (g p.1) + ENNReal.ofReal (g p.2) +
              ENNReal.ofReal (g (elasticPostVel p.1 p.2 ω))) := h12m.add h3m
        simp_rw [ENNReal.ofReal_add
            (add_nonneg (add_nonneg (hg_nn _) (hg_nn _)) (hg_nn _)) (hg_nn _),
          ENNReal.ofReal_add (add_nonneg (hg_nn _) (hg_nn _)) (hg_nn _),
          ENNReal.ofReal_add (hg_nn _) (hg_nn _)]
        rw [lintegral_add_left h123m, lintegral_add_left h12m, lintegral_add_left h1m]
      rw [hsplit]
      have hBR_le : volume B_R ≤ volume B_2R :=
        measure_mono (Metric.closedBall_subset_closedBall (by linarith))
      have hI1 : (∫⁻ p in Ω_R, ENNReal.ofReal (g p.1) ∂(volume.prod volume)) ≤
          volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) := by
        dsimp only [Ω_R]; rw [← Measure.prod_restrict, lintegral_prod _ h1m.aemeasurable]
        simp_rw [lintegral_const, Measure.restrict_apply_univ]
        rw [lintegral_mul_const _ hgm_e, mul_comm]
        exact mul_le_mul' hBR_le (setLIntegral_le_lintegral _ _)
      have hI2 : (∫⁻ p in Ω_R, ENNReal.ofReal (g p.2) ∂(volume.prod volume)) ≤
          volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) := by
        dsimp only [Ω_R]; rw [← Measure.prod_restrict, lintegral_prod_symm _ h2m.aemeasurable]
        simp_rw [lintegral_const, Measure.restrict_apply_univ]
        rw [lintegral_mul_const _ hgm_e, mul_comm]
        exact mul_le_mul' hBR_le (setLIntegral_le_lintegral _ _)
      have hsub_post : Ω_R ⊆ (elasticCollisionEquiv ω hω1) ⁻¹' (B_2R ×ˢ B_2R) := by
        rintro ⟨v, vStar⟩ ⟨hv, hvs⟩
        have hvR : ‖v‖ ≤ R := by simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hv
        have hvsR : ‖vStar‖ ≤ R := by
          simpa [B_R, Metric.mem_closedBall, dist_zero_right] using hvs
        have hen := norm_sq_elasticPostVel_add_norm_sq v vStar hω1
        have h1sq : ‖elasticPostVel v vStar ω‖ ^ 2 ≤ (2 * R) ^ 2 := by
          nlinarith [sq_nonneg ‖elasticPostVelStar v vStar ω‖, norm_nonneg v, norm_nonneg vStar]
        have h2sq : ‖elasticPostVelStar v vStar ω‖ ^ 2 ≤ (2 * R) ^ 2 := by
          nlinarith [sq_nonneg ‖elasticPostVel v vStar ω‖, norm_nonneg v, norm_nonneg vStar]
        exact ⟨by simpa [B_2R, Metric.mem_closedBall, dist_zero_right] using
            le_of_sq_le_sq h1sq (by linarith),
          by simpa [B_2R, Metric.mem_closedBall, dist_zero_right] using
            le_of_sq_le_sq h2sq (by linarith)⟩
      have hmp_ω : MeasurePreserving (elasticCollisionEquiv ω hω1)
          (volume.prod volume) (volume.prod volume) := by
        simpa only [Measure.volume_eq_prod] using measurePreserving_elasticCollisionEquiv ω hω1
      have hemb := (elasticCollisionEquiv ω hω1).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      have hres_ω := hmp_ω.restrict_preimage_emb hemb (B_2R ×ˢ B_2R)
      have hI3 : (∫⁻ p in Ω_R, ENNReal.ofReal (g (elasticPostVel p.1 p.2 ω))
            ∂(volume.prod volume)) ≤ volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) := by
        calc (∫⁻ p in Ω_R, ENNReal.ofReal (g (elasticPostVel p.1 p.2 ω)) ∂(volume.prod volume))
            ≤ ∫⁻ p in (elasticCollisionEquiv ω hω1) ⁻¹' (B_2R ×ˢ B_2R),
                ENNReal.ofReal (g (elasticCollisionEquiv ω hω1 p).1) ∂(volume.prod volume) :=
              lintegral_mono_set hsub_post
          _ = ∫⁻ q in B_2R ×ˢ B_2R, ENNReal.ofReal (g q.1) ∂(volume.prod volume) :=
              hres_ω.lintegral_comp_emb hemb (fun q : E × E ↦ ENNReal.ofReal (g q.1))
          _ ≤ volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) := by
              rw [← Measure.prod_restrict, lintegral_prod _ h1m.aemeasurable]
              simp_rw [lintegral_const, Measure.restrict_apply_univ]
              rw [lintegral_mul_const _ hgm_e, mul_comm]
              exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      have hI4 : (∫⁻ p in Ω_R, ENNReal.ofReal (g (elasticPostVelStar p.1 p.2 ω))
            ∂(volume.prod volume)) ≤ volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) := by
        calc (∫⁻ p in Ω_R, ENNReal.ofReal (g (elasticPostVelStar p.1 p.2 ω))
                ∂(volume.prod volume))
            ≤ ∫⁻ p in (elasticCollisionEquiv ω hω1) ⁻¹' (B_2R ×ˢ B_2R),
                ENNReal.ofReal (g (elasticCollisionEquiv ω hω1 p).2) ∂(volume.prod volume) :=
              lintegral_mono_set hsub_post
          _ = ∫⁻ q in B_2R ×ˢ B_2R, ENNReal.ofReal (g q.2) ∂(volume.prod volume) :=
              hres_ω.lintegral_comp_emb hemb (fun q : E × E ↦ ENNReal.ofReal (g q.2))
          _ ≤ volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) := by
              rw [← Measure.prod_restrict, lintegral_prod_symm _ h2m.aemeasurable]
              simp_rw [lintegral_const, Measure.restrict_apply_univ]
              rw [lintegral_mul_const _ hgm_e, mul_comm]
              exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      calc _ ≤ (volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v)) +
              (volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v)) +
              (volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v)) +
              (volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v)) := by gcongr
        _ = 4 * volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v) := by ring
  calc (∫⁻ ω : E, (∫⁻ p : E × E in Ω_R, ENNReal.ofReal (g p.1 + g p.2 +
          g (elasticPostVel p.1 p.2 ω) + g (elasticPostVelStar p.1 p.2 ω))
          ∂(volume.prod volume)) ∂sphereSurfaceMeasure d)
      ≤ ∫⁻ _ : E, (4 * volume B_2R * ∫⁻ v : E, ENNReal.ofReal (g v)) ∂sphereSurfaceMeasure d :=
        lintegral_mono_ae hω
    _ = 4 * volume B_2R * sphereSurfaceMeasure d Set.univ * ∫⁻ v : E, ENNReal.ofReal (g v) := by
        rw [lintegral_const]; ring

/-- Full-sequence strong $L^1$ convergence of the reciprocal four-fold damping denominator
$D_{m_n}^{-1} \to 1$ on $(0, T] \times \overline{B}(0, R_x) \times (\overline{B}(0, R)^2) \times
\mathbb{S}^{d-1}$. -/
theorem weakBoltzmannLimit_tendsto_L1_inv_dampedDenom {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (W : WeakBoltzmannLimit B f₀) {T Rx R : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hR : 0 < R) :
    let B_Rx : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 Rx
    let Ω_R : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
    Tendsto (fun n ↦
      ∫ q in Set.Ioc 0 T ×ˢ (B_Rx ×ˢ (Ω_R ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))),
        |(dampedCollisionDenom (W.S.idx n)
            (W.S.f n q.1 q.2.1 q.2.2.1.1) (W.S.f n q.1 q.2.1 q.2.2.1.2)
            (W.S.f n q.1 q.2.1 (elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))
            (W.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2)))⁻¹ - 1|
      ∂(volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))))
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B_Rx : Set E := Metric.closedBall 0 Rx
  let B_R : Set E := Metric.closedBall 0 R
  let B_2R : Set E := Metric.closedBall 0 (2 * R)
  let Ω_R : Set (E × E) := B_R ×ˢ B_R
  let μ0 : Measure (ℝ × (E × ((E × E) × E))) :=
    volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))
  let Dom : Set (ℝ × (E × ((E × E) × E))) := Set.Ioc 0 T ×ˢ (B_Rx ×ˢ (Ω_R ×ˢ Set.univ))
  have hDom_m : MeasurableSet Dom := measurableSet_Ioc.prod (measurableSet_closedBall.prod
    ((measurableSet_closedBall.prod measurableSet_closedBall).prod MeasurableSet.univ))
  have hB_Rx_fin : volume B_Rx < ⊤ := by
    dsimp only [B_Rx]
    rw [Measure.addHaar_closedBall (volume : Measure E) (0 : E) hRx.le]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hDom_fin : μ0 Dom < ⊤ := by
    dsimp only [μ0, Dom, Ω_R]
    simp only [Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hB_Rx_fin
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)
        (measure_lt_top _ _)))
  have hpost1_m : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦
      (q.1, (q.2.1, elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))) := by
    simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
  have hpost2_m : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦
      (q.1, (q.2.1, elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2))) := by
    simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
  let a1 : ℕ → ℝ × (E × ((E × E) × E)) → ℝ := fun n q ↦ W.S.f n q.1 q.2.1 q.2.2.1.1
  let a2 : ℕ → ℝ × (E × ((E × E) × E)) → ℝ := fun n q ↦ W.S.f n q.1 q.2.1 q.2.2.1.2
  let b1 : ℕ → ℝ × (E × ((E × E) × E)) → ℝ := fun n q ↦
    W.S.f n q.1 q.2.1 (elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2)
  let b2 : ℕ → ℝ × (E × ((E × E) × E)) → ℝ := fun n q ↦
    W.S.f n q.1 q.2.1 (elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2)
  have hm_a1 : ∀ n, Measurable (a1 n) := fun n ↦
    (W.S.meas n).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst.fst))
  have hm_a2 : ∀ n, Measurable (a2 n) := fun n ↦
    (W.S.meas n).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst.snd))
  have hm_b1 : ∀ n, Measurable (b1 n) := fun n ↦ (W.S.meas n).comp hpost1_m
  have hm_b2 : ∀ n, Measurable (b2 n) := fun n ↦ (W.S.meas n).comp hpost2_m
  let C_four : ℝ := 4 * volume.real B_2R * (sphereSurfaceMeasure d).real Set.univ * T * W.S.C₀
  have hC_four_nn : 0 ≤ C_four := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) hT.le) W.S.hC₀
  have hfour_le : ∀ n, (∫⁻ q in Dom, ENNReal.ofReal (a1 n q + a2 n q + b1 n q + b2 n q) ∂μ0) ≤
      ENNReal.ofReal C_four := fun n ↦ by
    have hm_sum : Measurable (fun q ↦ ENNReal.ofReal (a1 n q + a2 n q + b1 n q + b2 n q)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((((hm_a1 n).add (hm_a2 n)).add (hm_b1 n)).add (hm_b2 n))
    dsimp only [μ0, Dom]
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, lintegral_prod _ hm_sum.aemeasurable]
    have hslice : ∀ t : ℝ, 0 ≤ t →
        (∫⁻ y : E × ((E × E) × E),
            ENNReal.ofReal (a1 n (t, y) + a2 n (t, y) + b1 n (t, y) + b2 n (t, y))
          ∂(volume.restrict B_Rx).prod
            (((volume.prod volume).prod (sphereSurfaceMeasure d)).restrict (Ω_R ×ˢ Set.univ))) ≤
          ENNReal.ofReal (4 * volume.real B_2R * (sphereSurfaceMeasure d).real Set.univ * W.S.C₀) :=
      fun t ht ↦ by
        have hm_t : Measurable (fun y : E × ((E × E) × E) ↦
            ENNReal.ofReal (a1 n (t, y) + a2 n (t, y) + b1 n (t, y) + b2 n (t, y))) :=
          hm_sum.comp ((measurable_const (a := t)).prodMk measurable_id)
        rw [lintegral_prod _ hm_t.aemeasurable]
        have hfx_t_m : Measurable (fun p : E × E ↦ ENNReal.ofReal (W.S.f n t p.1 p.2)) :=
          ENNReal.continuous_ofReal.measurable.comp
            ((W.S.meas n).comp ((measurable_const (a := t)).prodMk measurable_id))
        have hslice_C0 : (∫⁻ x : E, ∫⁻ v : E, ENNReal.ofReal (W.S.f n t x v)) ≤
            ENNReal.ofReal W.S.C₀ := by
          rw [← lintegral_prod _ hfx_t_m.aemeasurable, ← Measure.volume_eq_prod,
            ← ofReal_integral_eq_lintegral_ofReal (W.S.integrable_slice n ht)
              (Eventually.of_forall fun p ↦ W.S.nonneg n ht p.1 p.2)]
          exact ENNReal.ofReal_le_ofReal (W.S.integral_slice_le n ht)
        calc (∫⁻ x in B_Rx, ∫⁻ r : (E × E) × E in Ω_R ×ˢ Set.univ,
                ENNReal.ofReal (a1 n (t, x, r) + a2 n (t, x, r) + b1 n (t, x, r) + b2 n (t, x, r))
              ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
            ≤ ∫⁻ x in B_Rx, 4 * volume B_2R * sphereSurfaceMeasure d Set.univ *
                ∫⁻ v : E, ENNReal.ofReal (W.S.f n t x v) :=
              lintegral_mono fun x ↦ four_vel_slice_lintegral_le
                ((W.S.meas n).comp ((measurable_const (a := t)).prodMk
                  ((measurable_const (a := x)).prodMk measurable_id)))
                (W.S.nonneg n ht x) hR
          _ ≤ ∫⁻ x : E, 4 * volume B_2R * sphereSurfaceMeasure d Set.univ *
                ∫⁻ v : E, ENNReal.ofReal (W.S.f n t x v) := setLIntegral_le_lintegral _ _
          _ = 4 * volume B_2R * sphereSurfaceMeasure d Set.univ *
                ∫⁻ x : E, ∫⁻ v : E, ENNReal.ofReal (W.S.f n t x v) :=
              lintegral_const_mul _ hfx_t_m.lintegral_prod_right'
          _ ≤ 4 * volume B_2R * sphereSurfaceMeasure d Set.univ * ENNReal.ofReal W.S.C₀ :=
              mul_le_mul_right hslice_C0 _
          _ = ENNReal.ofReal (4 * volume.real B_2R * (sphereSurfaceMeasure d).real Set.univ *
                W.S.C₀) := by
              have hnn1 : 0 ≤ 4 * volume.real B_2R := mul_nonneg (by norm_num) ENNReal.toReal_nonneg
              have hnn2 : 0 ≤ 4 * volume.real B_2R * (sphereSurfaceMeasure d).real Set.univ :=
                mul_nonneg hnn1 ENNReal.toReal_nonneg
              rw [ENNReal.ofReal_mul hnn2, ENNReal.ofReal_mul hnn1,
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
                Measure.real_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
                Measure.real_def, ENNReal.ofReal_toReal (measure_lt_top _ _).ne]
    exact (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      hslice t ht.1.le)).trans_eq (by
        have hnn3 : 0 ≤ 4 * volume.real B_2R * (sphereSurfaceMeasure d).real Set.univ * W.S.C₀ :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg) W.S.hC₀
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hnn3]
        congr 1; dsimp only [C_four]; ring)
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := max 1 (2 * C_four / ε)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bound : M⁻¹ * C_four ≤ ε / 2 := by
    have h1 : 2 * C_four / ε ≤ M := le_max_right _ _
    rw [← div_eq_inv_mul, div_le_iff₀ hM_pos]
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  let K_M : ℝ := (4 * M + 2 * M ^ 2) * μ0.real Dom
  have hKM_nn : 0 ≤ K_M := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hidx_lim : Tendsto (fun n ↦ ((W.S.idx n : ℝ) + 1)⁻¹ * K_M) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_mul, Function.comp_def] using
      (h0.comp W.S.idx_mono.tendsto_atTop).mul_const K_M
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hidx_lim) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hF_m : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦
      |(dampedCollisionDenom (W.S.idx n) (a1 n q) (a2 n q) (b1 n q) (b2 n q))⁻¹ - 1|) := by
    simp only [dampedCollisionDenom_apply]
    exact continuous_abs.measurable.comp
      (((measurable_const.add (measurable_const.mul
        ((((((hm_a1 n).add (hm_a2 n)).add (hm_b1 n)).add (hm_b2 n)).add
          ((hm_a1 n).mul (hm_a2 n))).add ((hm_b1 n).mul (hm_b2 n))))).inv).sub measurable_const)
  have hF_int : IntegrableOn (fun q ↦
      |(dampedCollisionDenom (W.S.idx n) (a1 n q) (a2 n q) (b1 n q) (b2 n q))⁻¹ - 1|) Dom μ0 :=
    (integrableOn_const (C := (1 : ℝ)) hDom_fin.ne).mono' hF_m.aestronglyMeasurable
      ((ae_restrict_mem hDom_m).mono fun q hq ↦ by
        have hnn := W.S.nonneg n hq.1.1.le q.2.1
        have hD_ge : 1 ≤ dampedCollisionDenom (W.S.idx n) (a1 n q) (a2 n q) (b1 n q) (b2 n q) := by
          rw [dampedCollisionDenom_apply]
          have h1 : 0 ≤ a1 n q := hnn _; have h2 : 0 ≤ a2 n q := hnn _
          have h3 : 0 ≤ b1 n q := hnn _; have h4 : 0 ≤ b2 n q := hnn _
          have hε : 0 ≤ ((W.S.idx n : ℝ) + 1)⁻¹ := by positivity
          have hS : 0 ≤ a1 n q + a2 n q + b1 n q + b2 n q + a1 n q * a2 n q + b1 n q * b2 n q := by
            positivity
          linarith [mul_nonneg hε hS]
        have hinv_nn :
            0 ≤ (dampedCollisionDenom (W.S.idx n) (a1 n q) (a2 n q) (b1 n q) (b2 n q))⁻¹ :=
          inv_nonneg.mpr (zero_le_one.trans hD_ge)
        rw [Real.norm_of_nonneg (abs_nonneg _),
          abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hD_ge))]
        linarith)
  have hlint_le : (∫⁻ q in Dom, ENNReal.ofReal
      |(dampedCollisionDenom (W.S.idx n) (a1 n q) (a2 n q) (b1 n q) (b2 n q))⁻¹ - 1| ∂μ0) ≤
      ENNReal.ofReal (((W.S.idx n : ℝ) + 1)⁻¹ * K_M + M⁻¹ * C_four) := by
    have hm_sum_n : Measurable (fun q ↦ ENNReal.ofReal (a1 n q + a2 n q + b1 n q + b2 n q)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((((hm_a1 n).add (hm_a2 n)).add (hm_b1 n)).add (hm_b2 n))
    have hpt : ∀ᵐ q ∂μ0.restrict Dom,
        ENNReal.ofReal
          |(dampedCollisionDenom (W.S.idx n) (a1 n q) (a2 n q) (b1 n q) (b2 n q))⁻¹ - 1| ≤
        ENNReal.ofReal (((W.S.idx n : ℝ) + 1)⁻¹ * (4 * M + 2 * M ^ 2)) +
          ENNReal.ofReal M⁻¹ * ENNReal.ofReal (a1 n q + a2 n q + b1 n q + b2 n q) :=
      (ae_restrict_mem hDom_m).mono fun q hq ↦ by
        have hnn := W.S.nonneg n hq.1.1.le q.2.1
        have h1 := abs_inv_dampedCollisionDenom_sub_one_le (m := W.S.idx n) (M := M)
          (a₁ := a1 n q) (a₂ := a2 n q) (b₁ := b1 n q) (b₂ := b2 n q)
          hM_pos (hnn _) (hnn _) (hnn _) (hnn _)
        have hsum_nn : 0 ≤ a1 n q + a2 n q + b1 n q + b2 n q :=
          add_nonneg (add_nonneg (add_nonneg (hnn _) (hnn _)) (hnn _)) (hnn _)
        have hterm2_nn : 0 ≤ M⁻¹ * (a1 n q + a2 n q + b1 n q + b2 n q) :=
          mul_nonneg (inv_nonneg.mpr hM_pos.le) hsum_nn
        exact (ENNReal.ofReal_le_ofReal h1).trans_eq (by
          rw [ENNReal.ofReal_add (by positivity) hterm2_nn,
            ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)])
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const,
      lintegral_const_mul _ hm_sum_n]
    have hterm1 : ENNReal.ofReal (((W.S.idx n : ℝ) + 1)⁻¹ * (4 * M + 2 * M ^ 2)) * μ0 Dom =
        ENNReal.ofReal (((W.S.idx n : ℝ) + 1)⁻¹ * K_M) := by
      rw [← ENNReal.ofReal_toReal hDom_fin.ne, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [K_M]; rw [Measure.real_def]; ring
    rw [hterm1]
    exact (add_le_add le_rfl ((mul_le_mul_right (hfour_le n) _).trans_eq
      (ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)).symm)).trans_eq
      (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (by positivity)] at hfin
  have hNn : ((W.S.idx n : ℝ) + 1)⁻¹ * K_M < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  linarith

end DampedDenomLimit

end MeasureTheory
