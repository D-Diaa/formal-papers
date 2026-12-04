module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannDenomLimit

import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannLossHelpers

/-!
# Strong $L^1$ Boltzmann Velocity Averaging, Density, Damping Denominator, and Loss Frequency Limits

For any weak $L^1$ Boltzmann limit `W : WeakBoltzmannLimit B f₀`, proves strong
$L^1((0, T] \times \overline{B}(0, R_x) \times \overline{B}(0, R_v))$ convergence of both the
unregularized collision loss frequency $L(f_n)$ and the damped loss frequency
$\widetilde{L}_{m_n}(f_n)$ to $L(f)$, while re-exporting via `BoltzmannDenomLimit` (and
`BoltzmannAvgLimit`) the companion strong $L^1$ limits for bounded velocity averages, full spatial
density, and the reciprocal four-fold damping denominator $D_{m_n}^{-1} \to 1$.

## Main declarations

* `MeasureTheory.weakBoltzmannLimit_tendsto_L1_lossFreq`: strong
  $L^1((0, T] \times \overline{B}(0, R_x) \times \overline{B}(0, R_v))$ convergence of both
  `boltzmannLossFreq B (W.S.f n)` and `dampedCollisionLossFreq B (W.S.idx n) (W.S.f n)` to
  `boltzmannLossFreq B W.fSt`.

## Source correspondence

* `\label{sec:nkd-boltzmann-renormalized}`: `MeasureTheory.weakBoltzmannLimit_tendsto_L1_lossFreq`
* `\label{def:w2m014-boltzmann-kernel}`: `MeasureTheory.weakBoltzmannLimit_tendsto_L1_lossFreq`
* `\label{prop:nkd-boltzmann-velocity-loss-limit}`:
  `MeasureTheory.weakBoltzmannLimit_tendsto_L1_lossFreq`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- Strong $L^1$ convergence of the discrepancy `boltzmannLossFreq B (W.S.f n) -
dampedCollisionLossFreq B (W.S.idx n) (W.S.f n)` to `0` on `(0, T] × (B_{Rx} × B_{Rv})`. -/
private lemma tendsto_L1_lossFreq_sub_damped {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx Rv : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hRv : 0 < Rv) :
    Tendsto (fun n ↦ ∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in
        Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv),
      |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A := boltzmannAngularIntegral B
  let B_Rx : Set E := Metric.closedBall 0 Rx
  let B_Rv : Set E := Metric.closedBall 0 Rv
  let Dom : Set (ℝ × (E × E)) := Set.Ioc 0 T ×ˢ (B_Rx ×ˢ B_Rv)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hη1_pos : 0 < ε / (16 * T * (W.S.C₀ + 1)) := by
    have hC1 : 0 < W.S.C₀ + 1 := by linarith [W.S.hC₀]
    positivity
  obtain ⟨R₀, _, hR₀⟩ := boltzmann_angular_cobounded_ball hB hRv hη1_pos
  let RStar : ℝ := max 1 R₀
  have htail : ∀ vStar : E, RStar < ‖vStar‖ →
      (∫ v in B_Rv, A (v - vStar)) ≤ (ε / (16 * T * (W.S.C₀ + 1))) * (1 + ‖vStar‖ ^ 2) :=
    fun vStar hv ↦ hR₀ vStar (lt_of_le_of_lt (le_max_right _ _) hv)
  obtain ⟨Λ, hΛ⟩ := Filter.eventually_atTop.mp
    ((tendsto_integral_angular_high_tail hB (Rv + RStar)).eventually (Iio_mem_nhds hη1_pos))
  have hΛ_bound : (∫ z in Metric.closedBall (0 : E) (Rv + RStar),
      ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) <
      ε / (16 * T * (W.S.C₀ + 1)) := hΛ Λ le_rfl
  let c_L : ℝ := (Λ : ℝ) * volume.real B_Rv * (sphereSurfaceMeasure d).real Set.univ * T * W.S.cLog
  have hcL_nn : 0 ≤ c_L := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg Λ)
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) hT.le) W.S.hcLog
  have hL_lim : Tendsto (fun L : ℝ ↦ c_L / Real.log L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := c_L)).mul
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (hL_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 8)))
  let L_cut : ℝ := max 2 L₀
  have hL_ge2 : 2 ≤ L_cut := le_max_left _ _
  have hlogL_pos : 0 < Real.log L_cut := Real.log_pos (by linarith)
  have hL_bound : c_L / Real.log L_cut < ε / 8 := hL₀ L_cut (le_max_right _ _)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_integral_angular_sub_trunc hB (Rv + RStar)).comp
      W.S.idx_mono.tendsto_atTop).eventually (Iio_mem_nhds hη1_pos))
  let R_big : ℝ := max Rv RStar
  have hR_big_pos : 0 < R_big := lt_of_lt_of_le hRv (le_max_left _ _)
  let μ0 : Measure (ℝ × (E × ((E × E) × E))) :=
    volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))
  let Dom4 : Set (ℝ × (E × ((E × E) × E))) :=
    Set.Ioc 0 T ×ˢ (B_Rx ×ˢ ((Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ))
  have hD_eps : 0 < ε / (8 * ((Λ : ℝ) * L_cut + 1)) := by
    have h1 : 0 < (Λ : ℝ) * L_cut + 1 := by
      have h2 : 0 ≤ (Λ : ℝ) * L_cut := mul_nonneg (Nat.cast_nonneg Λ) (by linarith)
      linarith
    positivity
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    (weakBoltzmannLimit_tendsto_L1_inv_dampedDenom W hT hRx hR_big_pos))
    (ε / (8 * ((Λ : ℝ) * L_cut + 1))) hD_eps
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  let m := W.S.idx n
  obtain ⟨hL_int, hLd_int⟩ := integrableOn_dampedLossFreq_slab hB W (Rx := Rx) hT hRv n
  have hL_m := measurable_boltzmannLossFreq_spacetime hB (W.S.meas n)
  have hLd_m := (measurable_dampedCollisionOp_param hB.measurable m (W.S.meas n)).2.1
  let Dval : ℝ → E → E → E → E → ℝ := fun t x v vStar ω ↦
    dampedCollisionDenom m (W.S.f n t x v) (W.S.f n t x vStar)
      (W.S.f n t x (elasticPostVel v vStar ω)) (W.S.f n t x (elasticPostVelStar v vStar ω))
  let I_D : ℝ := ∫ q in Dom4, |(Dval q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2)⁻¹ - 1| ∂μ0
  have hID_nn : 0 ≤ I_D := integral_nonneg fun _ ↦ abs_nonneg _
  have hID_lt : (Λ : ℝ) * L_cut * I_D < ε / 8 := by
    have h := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hID_nn] at h
    have hpos : 0 < (Λ : ℝ) * L_cut + 1 := by
      have h2 : 0 ≤ (Λ : ℝ) * L_cut := mul_nonneg (Nat.cast_nonneg Λ) (by linarith)
      linarith
    have h1 := (lt_div_iff₀ (by positivity : 0 < 8 * ((Λ : ℝ) * L_cut + 1))).mp h
    have h2 : (Λ : ℝ) * L_cut ≤ (Λ : ℝ) * L_cut + 1 := by linarith
    nlinarith [hID_nn]
  have hI2_nn : 0 ≤ ∫ z in Metric.closedBall (0 : E) (Rv + RStar),
      (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z) := by
    refine integral_nonneg_of_ae ((ae_restrict_of_ae hB.ae_integrable).mono fun z hBz ↦ ?_)
    have hBmi : Integrable (truncBoltzmannKernel B m z) (sphereSurfaceMeasure d) :=
      hBz.mono' (measurable_truncBoltzmannKernel_comp hB.measurable m measurable_const
        measurable_id).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)]
          exact truncBoltzmannKernel_le hB.nonneg m _ _)
    exact sub_nonneg.mpr (integral_mono hBmi hBz fun ω ↦ truncBoltzmannKernel_le hB.nonneg m _ _)
  have hI3_nn : 0 ≤ ∫ z in Metric.closedBall (0 : E) (Rv + RStar),
      ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d :=
    setIntegral_nonneg measurableSet_closedBall fun z _ ↦
      integral_nonneg fun ω ↦ by
        split_ifs
        · exact hB.nonneg z ω
        · exact le_rfl
  let RHS_real : ℝ :=
    T * (ε / (16 * T * (W.S.C₀ + 1)) * W.S.C₀) +
    T * ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
      (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) * W.S.C₀) +
    T * ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
      ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) * W.S.C₀) +
    c_L / Real.log L_cut + (Λ : ℝ) * L_cut * I_D
  have hlint_slab : (∫⁻ q : ℝ × (E × E) in Dom,
      ENNReal.ofReal |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        dampedCollisionLossFreq B m (W.S.f n q.1 q.2.1) q.2.2|) ≤ ENNReal.ofReal RHS_real := by
    have hm_diff_e : Measurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
          dampedCollisionLossFreq B m (W.S.f n q.1 q.2.1) q.2.2|) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp (hL_m.sub hLd_m))
    dsimp only [Dom]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm_diff_e.aemeasurable]
    have hslice_pt : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 T),
        (∫⁻ p : E × E in B_Rx ×ˢ B_Rv,
          ENNReal.ofReal |boltzmannLossFreq B (W.S.f n t p.1) p.2 -
            dampedCollisionLossFreq B m (W.S.f n t p.1) p.2|) ≤
        ENNReal.ofReal (ε / (16 * T * (W.S.C₀ + 1)) * W.S.C₀) +
        ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
          (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) * W.S.C₀) +
        ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
          ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) * W.S.C₀) +
        ENNReal.ofReal ((Λ : ℝ) * volume.real B_Rv * (sphereSurfaceMeasure d).real Set.univ *
          W.S.cLog / Real.log L_cut) +
        ENNReal.ofReal ((Λ : ℝ) * L_cut) *
          (∫⁻ x in B_Rx, ∫⁻ r : (E × E) × E in
            (Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ,
              ENNReal.ofReal |(Dval t x r.1.1 r.1.2 r.2)⁻¹ - 1|
            ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) :=
      (ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ)) (b := T))).mono fun t ht ↦
        lintegral_lossFreq_sub_damped_slice_le hB m Λ (Rx := Rx) hRv hη1_pos.le hL_ge2
          htail ((W.S.meas n).comp ((measurable_const (a := t)).prodMk measurable_id))
          (W.S.nonneg n ht.1.le) (W.S.integrable_slice n ht.1.le) (W.S.integral_slice_le n ht.1.le)
          (W.S.integrable_vel_moment n ht.1.le) (W.S.integral_vel_moment_le n ht.1.le)
          (W.S.llogl_int n t ht.1.le) (W.S.llogl_le n t ht.1.le)
    refine (lintegral_mono_ae hslice_pt).trans ?_
    have hm_D4r : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦
        |(Dval q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2)⁻¹ - 1|) := by
      have hp1 : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦
          (q.1, (q.2.1, elasticPostVel q.2.2.1.1 q.2.2.1.2 q.2.2.2))) := by
        simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
      have hp2 : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦
          (q.1, (q.2.1, elasticPostVelStar q.2.2.1.1 q.2.2.1.2 q.2.2.2))) := by
        simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
      have ha1 : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦ W.S.f n q.1 q.2.1 q.2.2.1.1) :=
        (W.S.meas n).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
          measurable_snd.snd.fst.fst))
      have ha2 : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦ W.S.f n q.1 q.2.1 q.2.2.1.2) :=
        (W.S.meas n).comp (measurable_fst.prodMk (measurable_snd.fst.prodMk
          measurable_snd.snd.fst.snd))
      have hb1 := (W.S.meas n).comp hp1; have hb2 := (W.S.meas n).comp hp2
      dsimp only [Dval]; simp only [dampedCollisionDenom_apply]
      exact continuous_abs.measurable.comp (((measurable_const.add (measurable_const.mul
        (((((ha1.add ha2).add hb1).add hb2).add (ha1.mul ha2)).add
          (hb1.mul hb2)))).inv).sub measurable_const)
    have hm_D4 : Measurable (fun q : ℝ × (E × ((E × E) × E)) ↦
        ENNReal.ofReal |(Dval q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2)⁻¹ - 1|) :=
      ENNReal.continuous_ofReal.measurable.comp hm_D4r
    have hD_int_eq : (∫⁻ t in Set.Ioc (0 : ℝ) T, ∫⁻ x in B_Rx,
        ∫⁻ r : (E × E) × E in
          (Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ,
            ENNReal.ofReal |(Dval t x r.1.1 r.1.2 r.2)⁻¹ - 1|
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) = ENNReal.ofReal I_D := by
      have hDom4_fin : μ0 Dom4 < ⊤ := by
        dsimp only [μ0, Dom4]; simp only [Measure.prod_prod, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
          measure_closedBall_lt_top (ENNReal.mul_lt_top
            (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)
            (measure_lt_top _ _)))
      have hDom4_m : MeasurableSet Dom4 := measurableSet_Ioc.prod (measurableSet_closedBall.prod
        ((measurableSet_closedBall.prod measurableSet_closedBall).prod MeasurableSet.univ))
      have hD4_int : IntegrableOn (fun q : ℝ × (E × ((E × E) × E)) ↦
          |(Dval q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2)⁻¹ - 1|) Dom4 μ0 :=
        (integrableOn_const (C := (1 : ℝ)) hDom4_fin.ne).mono' hm_D4r.aestronglyMeasurable
          ((ae_restrict_mem hDom4_m).mono fun q hq ↦ by
            have hnn := W.S.nonneg n hq.1.1.le q.2.1
            have hD_ge : 1 ≤ Dval q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2 :=
              dampedCollisionDenom_ge_one (m := m) (hnn _) (hnn _) (hnn _) (hnn _)
            have hinv_nn : 0 ≤ (Dval q.1 q.2.1 q.2.2.1.1 q.2.2.1.2 q.2.2.2)⁻¹ :=
              inv_nonneg.mpr (zero_le_one.trans hD_ge)
            rw [Real.norm_of_nonneg (abs_nonneg _),
              abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hD_ge))]
            linarith)
      symm
      rw [ofReal_integral_eq_lintegral_ofReal hD4_int (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      dsimp only [μ0, Dom4]
      rw [← Measure.prod_restrict, lintegral_prod _ hm_D4.aemeasurable]
      have hm_D4_u : Measurable (Function.uncurry fun (t : ℝ) (r : E × ((E × E) × E)) ↦
          ENNReal.ofReal |(Dval t r.1 r.2.1.1 r.2.1.2 r.2.2)⁻¹ - 1|) := hm_D4
      refine lintegral_congr fun t ↦ ?_
      rw [← Measure.prod_restrict, lintegral_prod _ hm_D4_u.of_uncurry_left.aemeasurable]
    have hm_D4_t : Measurable (fun t : ℝ ↦ ∫⁻ x in B_Rx, ∫⁻ r : (E × E) × E in
        (Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ,
          ENNReal.ofReal |(Dval t x r.1.1 r.1.2 r.2)⁻¹ - 1|
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) := by
      have h1 : Measurable (fun q : ℝ × E ↦ ∫⁻ r : (E × E) × E in
          (Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ,
            ENNReal.ofReal |(Dval q.1 q.2 r.1.1 r.1.2 r.2)⁻¹ - 1|
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) :=
        (hm_D4.comp MeasurableEquiv.prodAssoc.measurable).lintegral_prod_right'
      exact h1.lintegral_prod_right'
    rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
      lintegral_add_left measurable_const, lintegral_add_left measurable_const,
      setLIntegral_const, setLIntegral_const, setLIntegral_const, setLIntegral_const,
      lintegral_const_mul _ hm_D4_t, hD_int_eq, Real.volume_Ioc, sub_zero]
    have hnn1 : 0 ≤ ε / (16 * T * (W.S.C₀ + 1)) * W.S.C₀ := mul_nonneg hη1_pos.le W.S.hC₀
    have hnn2 : 0 ≤ (∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) * W.S.C₀ :=
      mul_nonneg hI2_nn W.S.hC₀
    have hnn3 : 0 ≤ (∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) * W.S.C₀ :=
      mul_nonneg hI3_nn W.S.hC₀
    have hnn4 : 0 ≤ (Λ : ℝ) * volume.real B_Rv * (sphereSurfaceMeasure d).real Set.univ *
        W.S.cLog / Real.log L_cut :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg Λ) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) W.S.hcLog) hlogL_pos.le
    have hnn5 : 0 ≤ (Λ : ℝ) * L_cut := mul_nonneg (Nat.cast_nonneg Λ) (by linarith)
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn2, ← ENNReal.ofReal_mul hnn3,
      ← ENNReal.ofReal_mul hnn4, ← ENNReal.ofReal_mul hnn5,
      ← ENNReal.ofReal_add (mul_nonneg hnn1 hT.le) (mul_nonneg hnn2 hT.le),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hnn1 hT.le) (mul_nonneg hnn2 hT.le))
        (mul_nonneg hnn3 hT.le),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (mul_nonneg hnn1 hT.le)
        (mul_nonneg hnn2 hT.le)) (mul_nonneg hnn3 hT.le)) (mul_nonneg hnn4 hT.le),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hnn1 hT.le)
        (mul_nonneg hnn2 hT.le)) (mul_nonneg hnn3 hT.le)) (mul_nonneg hnn4 hT.le))
        (mul_nonneg hnn5 hID_nn)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp only [RHS_real, c_L]; ring
  have hRHS_nn : 0 ≤ RHS_real := by
    dsimp only [RHS_real]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg hT.le (mul_nonneg hη1_pos.le W.S.hC₀))
      (mul_nonneg hT.le (mul_nonneg hI2_nn W.S.hC₀)))
      (mul_nonneg hT.le (mul_nonneg hI3_nn W.S.hC₀)))
      (div_nonneg hcL_nn hlogL_pos.le))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg Λ) (by linarith)) hID_nn)
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_slab
  have hdiff_abs : IntegrableOn (fun q : ℝ × (E × E) ↦
      |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        dampedCollisionLossFreq B m (W.S.f n q.1 q.2.1) q.2.2|) Dom volume :=
    (hL_int.sub hLd_int).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff_abs (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal hRHS_nn] at hfin
  have hbound_mul : ∀ x : ℝ, x ≤ ε / (16 * T * (W.S.C₀ + 1)) →
      T * (x * W.S.C₀) ≤ ε / 8 := fun x hx ↦ by
    have hC1 : 0 < W.S.C₀ + 1 := by linarith [W.S.hC₀]
    have h1 := (le_div_iff₀ (by positivity : 0 < 16 * T * (W.S.C₀ + 1))).mp hx
    have h2 : W.S.C₀ ≤ W.S.C₀ + 1 := by linarith
    nlinarith [W.S.hC₀]
  have hN1_lt : (∫ z in Metric.closedBall (0 : E) (Rv + RStar),
      (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) <
      ε / (16 * T * (W.S.C₀ + 1)) := hN₁ n (le_trans (le_max_left _ _) hn)
  have hT1_le := hbound_mul _ le_rfl
  have hT2_le := hbound_mul _ hN1_lt.le
  have hT3_le := hbound_mul _ hΛ_bound.le
  dsimp only [RHS_real] at hfin
  linarith

/-- Full-sequence strong $L^1((0, T] \times \overline{B}(0, R_x) \times \overline{B}(0, R_v))$
convergence of both the unregularized collision loss frequency `boltzmannLossFreq B (W.S.f n)` and
the damped loss frequency `dampedCollisionLossFreq B (W.S.idx n) (W.S.f n)` to
`boltzmannLossFreq B W.fSt`. -/
theorem weakBoltzmannLimit_tendsto_L1_lossFreq {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx Rv : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hRv : 0 < Rv) :
    Tendsto (fun n ↦ ∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in
        Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv),
      |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ ∫ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in
        Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv),
      |dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 -
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Dom : Set (ℝ × (E × E)) :=
    Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)
  have hPartA : Tendsto (fun n ↦ ∫ q : ℝ × (E × E) in Dom,
      |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hη_pos : 0 < ε / (8 * T * (W.S.C₀ + 1)) := by
      have hC1 : 0 < W.S.C₀ + 1 := by linarith [W.S.hC₀]
      positivity
    obtain ⟨R₀, _, hR₀⟩ := boltzmann_angular_cobounded_ball hB hRv hη_pos
    let RStar : ℝ := max 1 R₀
    have hRStar_pos : 0 < RStar := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have htail : ∀ vStar : E, RStar < ‖vStar‖ →
        (∫ v in Metric.closedBall (0 : E) Rv, boltzmannAngularIntegral B (v - vStar)) ≤
          (ε / (8 * T * (W.S.C₀ + 1))) * (1 + ‖vStar‖ ^ 2) :=
      fun vStar hv ↦ hR₀ vStar (lt_of_le_of_lt (le_max_right _ _) hv)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_integral_angular_sub_min hB (Rv + RStar)).eventually (Iio_mem_nhds hη_pos))
    have htrunc : (∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        (boltzmannAngularIntegral B z - min (M₀ : ℝ) (boltzmannAngularIntegral B z))) ≤
        ε / (8 * T * (W.S.C₀ + 1)) := (hM₀ M₀ le_rfl).le
    have htr_lim := tendsto_L1_lossFreq_trunc hd hB W hT hRx hRv hRStar_pos (Nat.cast_nonneg M₀)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htr_lim) (ε / 2) (half_pos hε)
    let Ltr : (ℝ → E → E → ℝ) → ℝ → E → E → ℝ := fun g t x v ↦
      ∫ vStar in Metric.closedBall (0 : E) RStar,
        min (M₀ : ℝ) (boltzmannAngularIntegral B (v - vStar)) * g t x vStar
    obtain ⟨hLst_i, hLtrst_i, hst_le⟩ := lossFreq_sub_trunc_slab_le hB hT hRv (Rx := Rx)
      (Nat.cast_nonneg M₀) hη_pos.le hη_pos.le W.S.hC₀ htail htrunc W.fSt_meas
      (fun t _ x v ↦ W.fSt_nn t x v) (weakBoltzmannLimit_fSt_ae_vel_moment W)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    obtain ⟨hLn_i, hLtrn_i, hn_le⟩ := lossFreq_sub_trunc_slab_le hB hT hRv (Rx := Rx)
      (Nat.cast_nonneg M₀) hη_pos.le hη_pos.le W.S.hC₀ htail htrunc (W.S.meas n)
      (fun t ht x v ↦ W.S.nonneg n ht.1.le x v)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        ⟨W.S.integrable_vel_moment n ht.1.le, W.S.integral_vel_moment_le n ht.1.le⟩)
    have hmid : (∫ q : ℝ × (E × E) in Dom,
        |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) < ε / 2 := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
    have hA_i : IntegrableOn (fun q : ℝ × (E × E) ↦
        |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 - Ltr (W.S.f n) q.1 q.2.1 q.2.2|)
        Dom volume := (hLn_i.sub hLtrn_i).abs
    have hB_i : IntegrableOn (fun q : ℝ × (E × E) ↦
        |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) Dom volume :=
      (hLtrn_i.sub hLtrst_i).abs
    have hC_i : IntegrableOn (fun q : ℝ × (E × E) ↦
        |boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|)
        Dom volume := (hLst_i.sub hLtrst_i).abs
    have hAB_i : IntegrableOn (fun q : ℝ × (E × E) ↦
        |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 - Ltr (W.S.f n) q.1 q.2.1 q.2.2| +
        |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) Dom volume := hA_i.add hB_i
    have hD_i : IntegrableOn (fun q : ℝ × (E × E) ↦
        |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
          boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) Dom volume := (hLn_i.sub hLst_i).abs
    have htri : (∫ q : ℝ × (E × E) in Dom,
        |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
          boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) ≤
        (∫ q : ℝ × (E × E) in Dom,
          |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 - Ltr (W.S.f n) q.1 q.2.1 q.2.2|) +
        (∫ q : ℝ × (E × E) in Dom,
          |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) +
        ∫ q : ℝ × (E × E) in Dom,
          |boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2| := by
      have hle := integral_mono hD_i (hAB_i.add hC_i) fun q ↦ by
        dsimp only [Pi.add_apply]
        have h1 := abs_sub_le (boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2)
          (Ltr (W.S.f n) q.1 q.2.1 q.2.2) (boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2)
        have h2 := abs_sub_le (Ltr (W.S.f n) q.1 q.2.1 q.2.2) (Ltr W.fSt q.1 q.2.1 q.2.2)
          (boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2)
        rw [abs_sub_comm (Ltr W.fSt q.1 q.2.1 q.2.2)] at h2
        linarith
      refine hle.trans_eq ?_
      change (∫ q in Dom, ((|boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
          Ltr (W.S.f n) q.1 q.2.1 q.2.2| +
          |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) +
        |boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|)) = _
      rw [integral_add hAB_i hC_i, integral_add hA_i hB_i]
    have herr_le : T * (ε / (8 * T * (W.S.C₀ + 1)) + ε / (8 * T * (W.S.C₀ + 1))) * W.S.C₀ ≤
        ε / 4 := by
      have hden : 0 < 8 * T * (W.S.C₀ + 1) := by
        have hC1 : 0 < W.S.C₀ + 1 := by linarith [W.S.hC₀]
        positivity
      rw [show T * (ε / (8 * T * (W.S.C₀ + 1)) + ε / (8 * T * (W.S.C₀ + 1))) * W.S.C₀ =
          (2 * T * W.S.C₀ * ε) / (8 * T * (W.S.C₀ + 1)) by ring, div_le_iff₀ hden]
      nlinarith [W.S.hC₀]
    have hn_le' : (∫ q : ℝ × (E × E) in Dom,
        |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 - Ltr (W.S.f n) q.1 q.2.1 q.2.2|) ≤
        ε / 4 := hn_le.trans herr_le
    have hst_le' : (∫ q : ℝ × (E × E) in Dom,
        |boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) ≤
        ε / 4 := hst_le.trans herr_le
    linarith
  refine ⟨hPartA, ?_⟩
  have hdiff := tendsto_L1_lossFreq_sub_damped hB W hT hRx hRv
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using hdiff.add hPartA)
  obtain ⟨hL_i, hLd_i⟩ := integrableOn_dampedLossFreq_slab hB W (Rx := Rx) hT hRv n
  have hLst_i : IntegrableOn (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2)
      Dom volume := by
    obtain ⟨R₀, _, hR₀⟩ := boltzmann_angular_cobounded_ball hB hRv one_pos
    exact (lossFreq_sub_trunc_slab_le hB hT hRv (Rx := Rx) zero_le_one zero_le_one
      (integral_nonneg fun z ↦ sub_nonneg.mpr (min_le_right _ _)) W.S.hC₀
      (fun vStar hv ↦ hR₀ vStar (lt_of_le_of_lt (le_max_right 1 R₀) hv)) le_rfl W.fSt_meas
      (fun t _ x v ↦ W.fSt_nn t x v) (weakBoltzmannLimit_fSt_ae_vel_moment W)).1
  have h1_i : IntegrableOn (fun q : ℝ × (E × E) ↦
      |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2|) Dom volume :=
    (hL_i.sub hLd_i).abs
  have h2_i : IntegrableOn (fun q : ℝ × (E × E) ↦
      |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) Dom volume := (hL_i.sub hLst_i).abs
  have h0_i : IntegrableOn (fun q : ℝ × (E × E) ↦
      |dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2 -
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|) Dom volume := (hLd_i.sub hLst_i).abs
  have hle := integral_mono h0_i (h1_i.add h2_i) fun q ↦ by
    dsimp only [Pi.add_apply]
    rw [abs_sub_comm (boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2)]
    exact abs_sub_le _ _ _
  refine hle.trans_eq ?_
  change (∫ q in Dom, (|boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2| +
      |boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2 -
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2|)) = _
  rw [integral_add h1_i h2_i]

end MeasureTheory
