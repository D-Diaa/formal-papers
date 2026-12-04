module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSubsol
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSupersol

/-!
# Global DiPerna–Lions Mild and Renormalized Boltzmann Limit

Combines the exponential supersolution inequality (`BoltzmannSupersol`), the renormalized
subsolution inequality (`BoltzmannSubsol`), the characteristic equivalence lemma
(`characteristic_mild_eq_of_sub_super`), the global entropy dissipation lower semicontinuity
(`BoltzmannDissipLimit`), and uniform Galilean moment plus $L \log L$ confinement to construct
the canonical continuous-in-$L^1$ mild representative `mildCanonicalRep` of a
`WeakBoltzmannLimit B f₀` and verify every property of a global DiPerna–Lions Boltzmann trajectory
in `exists_boltzmann_global_mild_limit`.

## Main declarations

- **Canonical mild representative**: `MeasureTheory.mildCanonicalRep`,
  `MeasureTheory.mildCanonicalRep_def`, `MeasureTheory.mildCanonicalRep_of_nonpos`,
  `MeasureTheory.mildCanonicalRep_zero`.
- **Global mild & renormalized limit**: `MeasureTheory.exists_boltzmann_global_mild_limit`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Uniform $L \log L$ Confinement and Strong $L^1$ Convergence -/

section UniformL1Tools

private lemma weakBoltzmannLimit_llogl_unif_bound {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ t : ℝ, 0 ≤ t →
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        W.fT t p.1 p.2 * |Real.log (W.fT t p.1 p.2)|) ≤ C_L := by
  let C_L : ℝ := max 0 (phaseBoltzmannHFunctional f₀ + 2 * W.S.C₀ +
    4 * Real.exp (-1) * (4 * Real.pi) ^ d)
  refine ⟨C_L, le_max_left _ _, fun t ht ↦ ?_⟩
  obtain ⟨_, _, hH_le⟩ := weakBoltzmannLimit_H_inequality hd hB W ht
  have hD_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (W.fT s) :=
    setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      (weakBoltzmannLimit_H_inequality hd hB W hs.1.le).1
  have hH_t : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      W.fT t p.1 p.2 * Real.log (W.fT t p.1 p.2)) ≤ phaseBoltzmannHFunctional f₀ := by
    rw [← phaseBoltzmannHFunctional_def]; linarith
  exact (integrable_mul_abs_log_and_bound (W.fT_meas t ht) (W.fT_nn t ht)
    (W.moment_le t ht).1 (W.moment_le t ht).2 (W.H_int t ht) hH_t).2.trans (le_max_right _ _)

private lemma lintegral_ofReal_le_of_ae_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : ℕ → α → ℝ} {g : α → ℝ} {C : ℝ≥0∞}
    (hm : ∀ n, Measurable (h n))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (g x)))
    (hle : ∀ n, (∫⁻ x, ENNReal.ofReal (h n x) ∂μ) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ C :=
  calc (∫⁻ x, ENNReal.ofReal (g x) ∂μ)
      = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (h n x)) atTop ∂μ :=
        lintegral_congr_ae (hae.mono fun _ hx ↦
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (h n x) ∂μ) atTop :=
        lintegral_liminf_le fun n ↦ ENNReal.continuous_ofReal.measurable.comp (hm n)
    _ ≤ C := liminf_le_of_frequently_le' (Eventually.of_forall hle).frequently

private lemma tendsto_L1_of_ae_unif_moment_llogl {d : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hu_meas : ∀ n, Measurable (u n)) (hu_nn : ∀ n p, 0 ≤ u n p)
    (hv_meas : Measurable v) (hv_nn : ∀ p, 0 ≤ v p)
    (hae : ∀ᵐ p ∂volume, Tendsto (fun n ↦ u n p) atTop (𝓝 (v p)))
    (hmom : ∀ n, Integrable (fun p ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) volume ∧
      (∫ p, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) ≤ C₁)
    (hlog : ∀ n, Integrable (fun p ↦ u n p * |Real.log (u n p)|) volume ∧
      (∫ p, u n p * |Real.log (u n p)|) ≤ C₂) :
    Integrable v volume ∧
    Tendsto (fun n ↦ ∫ p, |u n p - v p|) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hu_int : ∀ n, Integrable (u n) volume := fun n ↦
    (hmom n).1.mono' (hu_meas n).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (hu_nn n p)]
      have h1 : 1 ≤ 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
      nlinarith [hu_nn n p])
  have hu_mass_le : ∀ n, (∫ p, u n p) ≤ C₁ := fun n ↦
    (integral_mono (hu_int n) (hmom n).1 fun p ↦ by
      have h1 : 1 ≤ 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
      nlinarith [hu_nn n p]).trans (hmom n).2
  have hv_int : Integrable v volume := by
    refine ⟨hv_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle : (∫⁻ p, ENNReal.ofReal (v p)) ≤ ENNReal.ofReal C₁ :=
      lintegral_ofReal_le_of_ae_tendsto hu_meas hae fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hu_int n) (Eventually.of_forall (hu_nn n))]
        exact ENNReal.ofReal_le_ofReal (hu_mass_le n)
    have heq : (∫⁻ p, ‖v p‖ₑ) = ∫⁻ p, ENNReal.ofReal (v p) :=
      lintegral_congr fun p ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hv_nn p)]
    rw [heq]; exact hle.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hv_int, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R0, hR0⟩ := exists_nat_gt (6 * C₁ / ε + 1)
  let R : ℝ := max 1 (R0 : ℝ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_sq : 2 * (C₁ / R ^ 2) < ε / 3 := by
    have hRgt : 6 * C₁ / ε < R := lt_of_lt_of_le (by linarith) (le_max_right 1 (R0 : ℝ))
    have h1 : 6 * C₁ < R ^ 2 * ε := ((div_lt_iff₀ hε).mp hRgt).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith [le_max_left 1 (R0 : ℝ)]) hε.le)
    rw [show 2 * (C₁ / R ^ 2) = 2 * C₁ / R ^ 2 by ring, div_lt_iff₀ (sq_pos_of_pos hR_pos)]
    linarith
  let M : ℝ := Real.exp (6 * C₂ / ε + 1) + 2
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hlogM_pos : 0 < Real.log M :=
    Real.log_pos (by dsimp only [M]; linarith [Real.exp_pos (6 * C₂ / ε + 1)])
  have hM_tail : 2 * (C₂ / Real.log M) < ε / 3 := by
    have hlogM_gt : 6 * C₂ / ε < Real.log M := by
      have h1 := Real.log_lt_log (Real.exp_pos _) (show Real.exp (6 * C₂ / ε + 1) < M by
        dsimp only [M]; linarith)
      rw [Real.log_exp] at h1; linarith
    have h1 : 6 * C₂ < Real.log M * ε := (div_lt_iff₀ hε).mp hlogM_gt
    rw [show 2 * (C₂ / Real.log M) = 2 * C₂ / Real.log M by ring, div_lt_iff₀ hlogM_pos]
    linarith
  let K : Set (E × E) := Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
  have hK_meas : MeasurableSet K := measurableSet_closedBall.prod measurableSet_closedBall
  have hK_fin : volume K < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top
  have hu_tail : ∀ n, (∫ p in Kᶜ, u n p) ≤ C₁ / R ^ 2 := fun n ↦ by
    have hpt : ∀ p ∈ Kᶜ, u n p ≤ (R ^ 2)⁻¹ * ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) := fun p hp ↦ by
      have hge : R ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
        by_contra hlt; push Not at hlt
        apply hp; refine ⟨?_, ?_⟩ <;>
          · rw [Metric.mem_closedBall, dist_zero_right]
            nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, norm_nonneg p.1, norm_nonneg p.2]
      calc u n p = (R ^ 2)⁻¹ * (R ^ 2 * u n p) := by
            rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hR_pos).ne', one_mul]
        _ ≤ (R ^ 2)⁻¹ * ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (hu_nn n p))
              (by positivity)
    calc (∫ p in Kᶜ, u n p)
        ≤ ∫ p in Kᶜ, (R ^ 2)⁻¹ * ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) :=
          setIntegral_mono_on (hu_int n).integrableOn ((hmom n).1.const_mul _).integrableOn
            hK_meas.compl hpt
      _ ≤ ∫ p, (R ^ 2)⁻¹ * ((1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u n p) :=
          setIntegral_le_integral ((hmom n).1.const_mul _)
            (Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (hu_nn n p)))
      _ = (R ^ 2)⁻¹ * ∫ p, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * u n p := integral_const_mul _ _
      _ ≤ (R ^ 2)⁻¹ * C₁ := mul_le_mul_of_nonneg_left (hmom n).2 (by positivity)
      _ = C₁ / R ^ 2 := by ring
  have hv_tail : (∫ p in Kᶜ, v p) ≤ C₁ / R ^ 2 := by
    have hle : (∫⁻ p in Kᶜ, ENNReal.ofReal (v p)) ≤ ENNReal.ofReal (C₁ / R ^ 2) :=
      lintegral_ofReal_le_of_ae_tendsto hu_meas (ae_restrict_of_ae hae) fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hu_int n).integrableOn
          (Eventually.of_forall (hu_nn n))]
        exact ENNReal.ofReal_le_ofReal (hu_tail n)
    rw [← ofReal_integral_eq_lintegral_ofReal hv_int.integrableOn
      (Eventually.of_forall hv_nn)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have htrunc_pt : ∀ s : ℝ, 0 ≤ s → s - min s M ≤ (Real.log M)⁻¹ * (s * |Real.log s|) := by
    intro s hs
    by_cases hle : s ≤ M
    · rw [min_eq_left hle, sub_self]; positivity
    · push Not at hle
      have hlog_ge : Real.log M ≤ Real.log s := Real.log_le_log hM_pos hle.le
      rw [min_eq_right hle.le, abs_of_pos (lt_of_lt_of_le hlogM_pos hlog_ge)]
      have h2 : s ≤ (Real.log M)⁻¹ * (s * Real.log s) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hlogM_pos]
        exact mul_le_mul_of_nonneg_left hlog_ge hs
      linarith
  have hmin_int : ∀ {w : E × E → ℝ}, Integrable w volume → (∀ p, 0 ≤ w p) →
      IntegrableOn (fun p ↦ min (w p) M) K volume := fun {w} hw hwnn ↦
    (integrableOn_const (C := M) hK_fin.ne).mono'
      (hw.aestronglyMeasurable.restrict.inf (aestronglyMeasurable_const (b := M)))
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (le_min (hwnn p) hM_pos.le)]; exact min_le_right _ _)
  have hu_trunc : ∀ n, (∫ p in K, (u n p - min (u n p) M)) ≤ C₂ / Real.log M := fun n ↦ by
    calc (∫ p in K, (u n p - min (u n p) M))
        ≤ ∫ p in K, (Real.log M)⁻¹ * (u n p * |Real.log (u n p)|) :=
          setIntegral_mono_on ((hu_int n).integrableOn.sub (hmin_int (hu_int n) (hu_nn n)))
            ((hlog n).1.const_mul _).integrableOn hK_meas fun p _ ↦ htrunc_pt (u n p) (hu_nn n p)
      _ ≤ ∫ p, (Real.log M)⁻¹ * (u n p * |Real.log (u n p)|) :=
          setIntegral_le_integral ((hlog n).1.const_mul _)
            (Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
              (mul_nonneg (hu_nn n p) (abs_nonneg _)))
      _ = (Real.log M)⁻¹ * ∫ p, u n p * |Real.log (u n p)| := integral_const_mul _ _
      _ ≤ (Real.log M)⁻¹ * C₂ := mul_le_mul_of_nonneg_left (hlog n).2 (by positivity)
      _ = C₂ / Real.log M := by ring
  have hv_trunc : (∫ p in K, (v p - min (v p) M)) ≤ C₂ / Real.log M := by
    have hi_v : IntegrableOn (fun p ↦ v p - min (v p) M) K volume :=
      hv_int.integrableOn.sub (hmin_int hv_int hv_nn)
    have hle : (∫⁻ p in K, ENNReal.ofReal (v p - min (v p) M)) ≤ ENNReal.ofReal (C₂ / Real.log M) :=
      lintegral_ofReal_le_of_ae_tendsto
        (fun n ↦ (hu_meas n).sub ((hu_meas n).min measurable_const))
        (ae_restrict_of_ae (hae.mono fun p hp ↦ hp.sub (hp.min tendsto_const_nhds))) fun n ↦ by
          have hi_u : IntegrableOn (fun p ↦ u n p - min (u n p) M) K volume :=
            (hu_int n).integrableOn.sub (hmin_int (hu_int n) (hu_nn n))
          dsimp only [Pi.sub_apply]
          rw [← ofReal_integral_eq_lintegral_ofReal hi_u
            (Eventually.of_forall fun p ↦ sub_nonneg.mpr (min_le_left _ _))]
          exact ENNReal.ofReal_le_ofReal (hu_trunc n)
    rw [← ofReal_integral_eq_lintegral_ofReal hi_v
      (Eventually.of_forall fun p ↦ sub_nonneg.mpr (min_le_left _ _))] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hbd_lim : Tendsto (fun n ↦ ∫ p in K, |min (u n p) M - min (v p) M|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ∫ p in K, |min (u n p) M - min (v p) M|) atTop
        (𝓝 (∫ _ in K, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence (bound := fun _ ↦ 2 * M)
        (fun n ↦ (continuous_abs.measurable.comp (((hu_meas n).min measurable_const).sub
          (hv_meas.min measurable_const))).aestronglyMeasurable)
        (integrableOn_const hK_fin.ne)
        (fun n ↦ Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_le]
          constructor <;>
            linarith [le_min (hu_nn n p) hM_pos.le, min_le_right (u n p) M,
              le_min (hv_nn p) hM_pos.le, min_le_right (v p) M])
        (ae_restrict_of_ae (hae.mono fun p hp ↦ by
          simpa only [sub_self, abs_zero] using
            ((hp.min (tendsto_const_nhds (x := M))).sub
              (tendsto_const_nhds (x := min (v p) M))).abs))
    simpa only [integral_zero] using h0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd_lim) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hsplit : (∫ p, |u n p - v p|) =
      (∫ p in K, |u n p - v p|) + ∫ p in Kᶜ, |u n p - v p| :=
    (integral_add_compl hK_meas ((hu_int n).sub hv_int).abs).symm
  have hK_le : (∫ p in K, |u n p - v p|) ≤
      (∫ p in K, (u n p - min (u n p) M)) + (∫ p in K, (v p - min (v p) M)) +
        ∫ p in K, |min (u n p) M - min (v p) M| := by
    have hi1 : IntegrableOn (fun p ↦ u n p - min (u n p) M) K volume :=
      (hu_int n).integrableOn.sub (hmin_int (hu_int n) (hu_nn n))
    have hi2 : IntegrableOn (fun p ↦ v p - min (v p) M) K volume :=
      hv_int.integrableOn.sub (hmin_int hv_int hv_nn)
    have hi3 : IntegrableOn (fun p ↦ |min (u n p) M - min (v p) M|) K volume :=
      ((hmin_int (hu_int n) (hu_nn n)).sub (hmin_int hv_int hv_nn)).abs
    have hi12 : IntegrableOn (fun p ↦ (u n p - min (u n p) M) + (v p - min (v p) M)) K volume :=
      hi1.add hi2
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
    refine setIntegral_mono_on ((hu_int n).sub hv_int).abs.integrableOn (hi12.add hi3)
      hK_meas fun p _ ↦ ?_
    have h1 : 0 ≤ u n p - min (u n p) M := sub_nonneg.mpr (min_le_left _ _)
    have h2 : 0 ≤ v p - min (v p) M := sub_nonneg.mpr (min_le_left _ _)
    rw [show u n p - v p =
        (u n p - min (u n p) M) - (v p - min (v p) M) + (min (u n p) M - min (v p) M) by ring]
    calc _ ≤ |(u n p - min (u n p) M) - (v p - min (v p) M)| + |min (u n p) M - min (v p) M| :=
          abs_add_le _ _
      _ ≤ (|u n p - min (u n p) M| + |v p - min (v p) M|) + |min (u n p) M - min (v p) M| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = _ := by rw [abs_of_nonneg h1, abs_of_nonneg h2]
  have hKc_le : (∫ p in Kᶜ, |u n p - v p|) ≤ (∫ p in Kᶜ, u n p) + ∫ p in Kᶜ, v p := by
    rw [← integral_add (hu_int n).integrableOn hv_int.integrableOn]
    refine setIntegral_mono_on ((hu_int n).sub hv_int).abs.integrableOn
      ((hu_int n).integrableOn.add hv_int.integrableOn) hK_meas.compl fun p _ ↦ by
      calc |u n p - v p| ≤ |u n p| + |v p| := abs_sub _ _
        _ = u n p + v p := by rw [abs_of_nonneg (hu_nn n p), abs_of_nonneg (hv_nn p)]
  have hbd_n : (∫ p in K, |min (u n p) M - min (v p) M|) < ε / 3 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hK_meas
      fun _ _ ↦ abs_nonneg _)] at h
  linarith [hu_tail n, hv_tail, hu_trunc n, hv_trunc]

end UniformL1Tools

/-! ### Section 2: Almost-Everywhere Congruence of Collision Operators and Dissipation -/

section CollisionCongr

private lemma boltzmannDissip_congr_ae' {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hEq : g₁ =ᵐ[volume] g₂) :
    (∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      g₁ q.1.1 = g₂ q.1.1 ∧ g₁ q.1.2 = g₂ q.1.2 ∧
      g₁ (elasticPostVel q.1.1 q.1.2 q.2) = g₂ (elasticPostVel q.1.1 q.1.2 q.2) ∧
      g₁ (elasticPostVelStar q.1.1 q.1.2 q.2) = g₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) ∧
    boltzmannEntropyDissipation B g₁ = boltzmannEntropyDissipation B g₂ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hEq)
  have h1 : ∀ᵐ p : E × E ∂(volume.prod volume), p.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.mpr hN_null)
  have h2 : ∀ᵐ p : E × E ∂(volume.prod volume), p.2 ∉ N :=
    Measure.quasiMeasurePreserving_snd.ae (compl_mem_ae_iff.mpr hN_null)
  let S : Set (E × (E × E)) := {q | elasticPostVel q.2.1 q.2.2 q.1 ∉ N ∧
    elasticPostVelStar q.2.1 q.2.2 q.1 ∉ N}
  have hS_meas : MeasurableSet S := by
    have hc1 : Continuous (fun q : E × (E × E) ↦ elasticPostVel q.2.1 q.2.2 q.1) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hc2 : Continuous (fun q : E × (E × E) ↦ elasticPostVelStar q.2.1 q.2.2 q.1) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact (hN_meas.preimage hc1.measurable).compl.inter (hN_meas.preimage hc2.measurable).compl
  have hprodS : ∀ᵐ q : (E × E) × E ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      (q.2, q.1) ∈ S :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hS_meas).mpr
        (ae_norm_eq_one_sphereSurfaceMeasure.mono fun ω hω ↦ by
          have hmp : MeasurePreserving (elasticCollisionEquiv ω hω)
              (volume.prod volume) (volume.prod volume) := by
            simpa only [Measure.volume_eq_prod] using measurePreserving_elasticCollisionEquiv ω hω
          filter_upwards [hmp.quasiMeasurePreserving.ae h1, hmp.quasiMeasurePreserving.ae h2]
            with p hp1 hp2
          exact ⟨hp1, hp2⟩))
  have hnotN : ∀ v : E, v ∉ N → g₁ v = g₂ v := fun v hv ↦ by by_contra hne; exact hv (hN_sub hne)
  have h4 : ∀ᵐ q : (E × E) × E ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      g₁ q.1.1 = g₂ q.1.1 ∧ g₁ q.1.2 = g₂ q.1.2 ∧
      g₁ (elasticPostVel q.1.1 q.1.2 q.2) = g₂ (elasticPostVel q.1.1 q.1.2 q.2) ∧
      g₁ (elasticPostVelStar q.1.1 q.1.2 q.2) = g₂ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_fst.ae h2, hprodS] with q hq1 hq2 ⟨hqp1, hqp2⟩
    exact ⟨hnotN _ hq1, hnotN _ hq2, hnotN _ hqp1, hnotN _ hqp2⟩
  refine ⟨h4, ?_⟩
  rw [boltzmannEntropyDissipation_def, boltzmannEntropyDissipation_def]
  congr 1
  exact integral_congr_ae ((Measure.ae_ae_of_ae_prod h4).mono fun p hp ↦
    integral_congr_ae (hp.mono fun ω ⟨e1, e2, e3, e4⟩ ↦ by
      dsimp only at e1 e2 e3 e4 ⊢; rw [e1, e2, e3, e4]))

private lemma boltzmannOp_spacetime_congr_ae {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hEq : (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ f₁ q.1 q.2.1 q.2.2)
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)] fun q ↦ f₂ q.1 q.2.1 q.2.2) :
    ∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      f₁ q.1 q.2.1 q.2.2 = f₂ q.1 q.2.1 q.2.2 ∧
      boltzmannGainInnerIntegrand B (f₁ q.1 q.2.1) q.2.2 =ᵐ[volume.prod (sphereSurfaceMeasure d)]
        boltzmannGainInnerIntegrand B (f₂ q.1 q.2.1) q.2.2 ∧
      boltzmannLossInnerIntegrand B (f₁ q.1 q.2.1) q.2.2 =ᵐ[volume]
        boltzmannLossInnerIntegrand B (f₂ q.1 q.2.1) q.2.2 ∧
      boltzmannGainOp B (f₁ q.1 q.2.1) q.2.2 = boltzmannGainOp B (f₂ q.1 q.2.1) q.2.2 ∧
      boltzmannLossOp B (f₁ q.1 q.2.1) q.2.2 = boltzmannLossOp B (f₂ q.1 q.2.1) q.2.2 ∧
      boltzmannCollisionOp B (f₁ q.1 q.2.1) q.2.2 =
        boltzmannCollisionOp B (f₂ q.1 q.2.1) q.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let μI : Measure (ℝ × (E × E)) := volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hEq)
  have hnotN : ∀ q : ℝ × (E × E), q ∉ N → f₁ q.1 q.2.1 q.2.2 = f₂ q.1 q.2.1 q.2.2 :=
    fun q hq ↦ by by_contra hne; exact hq (hN_sub hne)
  have hμI_prod : μI = (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
    dsimp only [μI]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  let eA : (ℝ × (E × E)) × E ≃ᵐ (ℝ × E) × (E × E) :=
    (MeasurableEquiv.prodAssoc.symm.prodCongr (MeasurableEquiv.refl E)).trans
      MeasurableEquiv.prodAssoc
  have heA_mp : MeasurePreserving eA (μI.prod volume)
      (((volume.restrict (Set.Ioi (0 : ℝ))).prod volume).prod (volume.prod volume)) := by
    rw [hμI_prod]
    have h1 := (measurePreserving_prodAssoc (volume.restrict (Set.Ioi (0 : ℝ)))
      (volume : Measure E) (volume : Measure E)).symm.prod
      (MeasurePreserving.id (volume : Measure E))
    have h2 := measurePreserving_prodAssoc ((volume.restrict (Set.Ioi (0 : ℝ))).prod
      (volume : Measure E)) (volume : Measure E) (volume : Measure E)
    have hfn : (⇑eA : (ℝ × (E × E)) × E → (ℝ × E) × (E × E)) =
        ⇑(MeasurableEquiv.prodAssoc : ((ℝ × E) × E) × E ≃ᵐ (ℝ × E) × (E × E)) ∘
          Prod.map (⇑(MeasurableEquiv.prodAssoc : (ℝ × E) × E ≃ᵐ ℝ × (E × E)).symm) id := by
      ext ⟨⟨_, _, _⟩, _⟩ <;> rfl
    rw [hfn]
    simpa only [Measure.volume_eq_prod] using h2.comp h1
  let eSwap : (ℝ × (E × E)) × E ≃ᵐ (ℝ × (E × E)) × E :=
    (eA.trans ((MeasurableEquiv.refl (ℝ × E)).prodCongr MeasurableEquiv.prodComm)).trans eA.symm
  have hmp_eSwap : MeasurePreserving eSwap (μI.prod volume) (μI.prod volume) := by
    have hcomp : (⇑eSwap : (ℝ × (E × E)) × E → (ℝ × (E × E)) × E) =
        ⇑eA.symm ∘ Prod.map (id : ℝ × E → ℝ × E) (Prod.swap : E × E → E × E) ∘ ⇑eA := by
      ext ⟨⟨_, _, _⟩, _⟩ <;> rfl
    rw [hcomp]
    exact heA_mp.symm.comp
      (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp heA_mp)
  have h0a : ∀ᵐ r : (ℝ × (E × E)) × E ∂μI.prod volume, r.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae (compl_mem_ae_iff.mpr hN_null)
  have h0b : ∀ᵐ r : (ℝ × (E × E)) × E ∂μI.prod volume, (r.1.1, (r.1.2.1, r.2)) ∉ N :=
    hmp_eSwap.quasiMeasurePreserving.ae h0a
  have hloss_ae : ∀ᵐ q : ℝ × (E × E) ∂μI, ∀ᵐ vStar : E ∂volume, (q.1, (q.2.1, vStar)) ∉ N :=
    Measure.ae_ae_of_ae_prod h0b
  -- Gain congruence via `elasticCollisionEquiv ω hω` for a.e. `ω`
  let S : Set (E × ((ℝ × (E × E)) × E)) :=
    {r | (r.2.1.1, (r.2.1.2.1, elasticPostVel r.2.1.2.2 r.2.2 r.1)) ∉ N ∧
      (r.2.1.1, (r.2.1.2.1, elasticPostVelStar r.2.1.2.2 r.2.2 r.1)) ∉ N}
  have hS_meas : MeasurableSet S := by
    have hc1 : Continuous (fun r : E × ((ℝ × (E × E)) × E) ↦
        (r.2.1.1, (r.2.1.2.1, elasticPostVel r.2.1.2.2 r.2.2 r.1))) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hc2 : Continuous (fun r : E × ((ℝ × (E × E)) × E) ↦
        (r.2.1.1, (r.2.1.2.1, elasticPostVelStar r.2.1.2.2 r.2.2 r.1))) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact (hN_meas.preimage hc1.measurable).compl.inter (hN_meas.preimage hc2.measurable).compl
  have hgain_prod : ∀ᵐ r : (ℝ × (E × E)) × (E × E) ∂μI.prod (volume.prod (sphereSurfaceMeasure d)),
      (r.1.1, (r.1.2.1, elasticPostVel r.1.2.2 r.2.1 r.2.2)) ∉ N ∧
      (r.1.1, (r.1.2.1, elasticPostVelStar r.1.2.2 r.2.1 r.2.2)) ∉ N := by
    let eR : (ℝ × (E × E)) × (E × E) ≃ᵐ E × ((ℝ × (E × E)) × E) :=
      MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
    have heR_mp : MeasurePreserving eR (μI.prod (volume.prod (sphereSurfaceMeasure d)))
        ((sphereSurfaceMeasure d).prod (μI.prod volume)) :=
      Measure.measurePreserving_swap.comp
        (measurePreserving_prodAssoc μI (volume : Measure E) (sphereSurfaceMeasure d)).symm
    have hS_ae : ∀ᵐ r : E × ((ℝ × (E × E)) × E) ∂(sphereSurfaceMeasure d).prod (μI.prod volume),
        r ∈ S := by
      refine (Measure.ae_prod_iff_ae_ae hS_meas).mpr
        (ae_norm_eq_one_sphereSurfaceMeasure.mono fun ω hω ↦ ?_)
      have hcoll_mp : MeasurePreserving (elasticCollisionEquiv ω hω)
          (volume.prod volume) (volume.prod volume) := by
        simpa only [Measure.volume_eq_prod] using measurePreserving_elasticCollisionEquiv ω hω
      have hmap_mp : MeasurePreserving
          (⇑eA.symm ∘ Prod.map (id : ℝ × E → ℝ × E) (elasticCollisionEquiv ω hω) ∘ ⇑eA)
          (μI.prod volume) (μI.prod volume) :=
        heA_mp.symm.comp (((MeasurePreserving.id _).prod hcoll_mp).comp heA_mp)
      filter_upwards [hmap_mp.quasiMeasurePreserving.ae h0a,
        hmap_mp.quasiMeasurePreserving.ae h0b] with r hr1 hr2
      exact ⟨hr1, hr2⟩
    exact heR_mp.quasiMeasurePreserving.ae hS_ae
  have hgain_ae : ∀ᵐ q : ℝ × (E × E) ∂μI,
      ∀ᵐ p : E × E ∂volume.prod (sphereSurfaceMeasure d),
        (q.1, (q.2.1, elasticPostVel q.2.2 p.1 p.2)) ∉ N ∧
        (q.1, (q.2.1, elasticPostVelStar q.2.2 p.1 p.2)) ∉ N :=
    Measure.ae_ae_of_ae_prod hgain_prod
  filter_upwards [compl_mem_ae_iff.mpr hN_null, hloss_ae, hgain_ae] with q hq hql hqg
  have hfq : f₁ q.1 q.2.1 q.2.2 = f₂ q.1 q.2.1 q.2.2 := hnotN q hq
  have hg_inn : boltzmannGainInnerIntegrand B (f₁ q.1 q.2.1) q.2.2
      =ᵐ[volume.prod (sphereSurfaceMeasure d)]
      boltzmannGainInnerIntegrand B (f₂ q.1 q.2.1) q.2.2 :=
    hqg.mono fun p ⟨hp1, hp2⟩ ↦ by
      rw [boltzmannGainInnerIntegrand_apply, boltzmannGainInnerIntegrand_apply,
        hnotN _ hp1, hnotN _ hp2]
  have hl_inn : boltzmannLossInnerIntegrand B (f₁ q.1 q.2.1) q.2.2 =ᵐ[volume]
      boltzmannLossInnerIntegrand B (f₂ q.1 q.2.1) q.2.2 :=
    hql.mono fun vStar hvStar ↦ by
      rw [boltzmannLossInnerIntegrand_apply, boltzmannLossInnerIntegrand_apply, hnotN _ hvStar]
  have hg_op : boltzmannGainOp B (f₁ q.1 q.2.1) q.2.2 = boltzmannGainOp B (f₂ q.1 q.2.1) q.2.2 := by
    rw [boltzmannGainOp_apply, boltzmannGainOp_apply]
    exact integral_congr_ae ((Measure.ae_ae_of_ae_prod hg_inn).mono fun _ hvs ↦
      integral_congr_ae hvs)
  have hl_op : boltzmannLossOp B (f₁ q.1 q.2.1) q.2.2 = boltzmannLossOp B (f₂ q.1 q.2.1) q.2.2 := by
    rw [boltzmannLossOp_eq_mul_lossFreq, boltzmannLossOp_eq_mul_lossFreq, hfq]
    congr 1
    rw [boltzmannLossFreq_apply, boltzmannLossFreq_apply]
    exact integral_congr_ae (hql.mono fun vStar hvStar ↦ by
      dsimp only; rw [hnotN _ hvStar])
  have hcoll_op : boltzmannCollisionOp B (f₁ q.1 q.2.1) q.2.2 =
      boltzmannCollisionOp B (f₂ q.1 q.2.1) q.2.2 := by
    rw [boltzmannCollisionOp_apply, boltzmannCollisionOp_apply, hg_op, hl_op]
  exact ⟨hfq, hg_inn, hl_inn, hg_op, hl_op, hcoll_op⟩

end CollisionCongr

/-! ### Section 3: Canonical Continuous-in-$L^1$ Mild Representative -/

section CanonicalMildRepresentative

/-- Canonical mild representative reconstructed along free-streaming characteristics from
`W.fSt` and `f₀`. -/
noncomputable def mildCanonicalRep {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : WeakBoltzmannLimit B f₀) (t : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t ≤ 0 then f₀ x v
  else max 0 (f₀ (x - t • v) v +
    ∫ s in Set.Ioc (0 : ℝ) t, boltzmannCollisionOp B (W.fSt s ((x - t • v) + s • v)) v)

/-- Unfolding equation for `mildCanonicalRep`. -/
lemma mildCanonicalRep_def {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : WeakBoltzmannLimit B f₀) (t : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    mildCanonicalRep B f₀ W t x v =
      if t ≤ 0 then f₀ x v
      else max 0 (f₀ (x - t • v) v +
        ∫ s in Set.Ioc (0 : ℝ) t, boltzmannCollisionOp B (W.fSt s ((x - t • v) + s • v)) v) := rfl

/-- For nonpositive times $t \le 0$, the canonical mild representative equals the initial datum
$f_0$. -/
@[simp] lemma mildCanonicalRep_of_nonpos {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : WeakBoltzmannLimit B f₀) {t : ℝ} (ht : t ≤ 0) (x v : EuclideanSpace ℝ (Fin d)) :
    mildCanonicalRep B f₀ W t x v = f₀ x v := by
  simp only [mildCanonicalRep_def, ht, ↓reduceIte]

/-- At $t = 0$, the canonical mild representative equals the initial datum $f_0$. -/
lemma mildCanonicalRep_zero {d : ℕ}
    (B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : WeakBoltzmannLimit B f₀) (x v : EuclideanSpace ℝ (Fin d)) :
    mildCanonicalRep B f₀ W 0 x v = f₀ x v :=
  mildCanonicalRep_of_nonpos B f₀ W le_rfl x v

private lemma measurable_mildCanonicalRep {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      mildCanonicalRep B f₀ W q.1 q.2.1 q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hf0_meas : Measurable (Function.uncurry f₀) := by
    simpa only [W.fT_zero] using W.fT_meas 0 le_rfl
  have hQ_meas : Measurable (fun q : ℝ × (E × E) ↦
      boltzmannCollisionOp B (W.fSt q.1 q.2.1) q.2.2) :=
    (measurable_boltzmannGainOp_param hB.measurable W.fSt_meas).2.2
  have hint_meas : Measurable (fun q : ℝ × (E × E) ↦
      ∫ s in Set.Ioc (0 : ℝ) q.1,
        boltzmannCollisionOp B (W.fSt s ((q.2.1 - q.1 • q.2.2) + s • q.2.2)) q.2.2) := by
    have heq : (fun q : ℝ × (E × E) ↦ ∫ s in Set.Ioc (0 : ℝ) q.1,
          boltzmannCollisionOp B (W.fSt s ((q.2.1 - q.1 • q.2.2) + s • q.2.2)) q.2.2) =
        fun q : ℝ × (E × E) ↦ ∫ s : ℝ, if 0 < s ∧ s ≤ q.1 then
          boltzmannCollisionOp B (W.fSt s ((q.2.1 - q.1 • q.2.2) + s • q.2.2)) q.2.2 else 0 := by
      funext q; rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by
        by_cases hs : 0 < s ∧ s ≤ q.1 <;> simp only [Set.indicator, Set.mem_Ioc, hs, ↓reduceIte])
    rw [heq]
    have hm_int : Measurable (fun r : (ℝ × (E × E)) × ℝ ↦
        if 0 < r.2 ∧ r.2 ≤ r.1.1 then
          boltzmannCollisionOp B (W.fSt r.2 ((r.1.2.1 - r.1.1 • r.1.2.2) + r.2 • r.1.2.2)) r.1.2.2
        else 0) :=
      Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)))
        (hQ_meas.comp (by fun_prop : Continuous fun r : (ℝ × (E × E)) × ℝ ↦
          (r.2, ((r.1.2.1 - r.1.1 • r.1.2.2) + r.2 • r.1.2.2, r.1.2.2))).measurable)
        measurable_const
    exact hm_int.stronglyMeasurable.integral_prod_right'.measurable
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (hf0_meas.comp measurable_snd) (measurable_const.max ?_)
  exact (hf0_meas.comp (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
    (q.2.1 - q.1 • q.2.2, q.2.2)).measurable).add hint_meas

private lemma ae_char_mild_props {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      (∀ T : ℝ, 0 < T →
        IntervalIntegrable
          (fun s ↦ boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T) ∧
      (∀ t : ℝ, 0 ≤ t →
        mildCanonicalRep B f₀ W t (p.1 + t • p.2) p.2 =
          f₀ p.1 p.2 +
            ∫ s in (0 : ℝ)..t, boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2) ∧
      ContinuousOn (fun t ↦ mildCanonicalRep B f₀ W t (p.1 + t • p.2) p.2) (Set.Ici 0) ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
        mildCanonicalRep B f₀ W t (p.1 + t • p.2) p.2 = W.fSt t (p.1 + t • p.2) p.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsup := weakBoltzmannLimit_ae_supersol hd hB W
  have hsub := weakBoltzmannLimit_ae_subsol hd hB W (hsup.mono fun _ h ↦ h.1)
  filter_upwards [hsup, hsub] with p ⟨hgl_ii, hsup_ae⟩ ⟨hloss_ii, N₀, hN₀_null, h0N₀, hsub_ineq⟩
  have hQ_ii : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun s ↦ boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2)
        volume 0 T := fun T hT ↦ by
    simpa only [boltzmannCollisionOp_apply] using (hgl_ii T hT).2.sub (hloss_ii T hT)
  -- Enlarge `N₀` by the null set on `Ioi 0` where supersolution fails
  let N_sup : Set ℝ := {t ∈ Set.Ioi (0 : ℝ) | ¬ (f₀ p.1 p.2 *
      Real.exp (-(∫ r in (0 : ℝ)..t, boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2)) +
      (∫ s in (0 : ℝ)..t, boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 *
        Real.exp (-(∫ r in s..t, boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2))) ≤
      W.fSt t (p.1 + t • p.2) p.2)}
  have hNsup_null : volume N_sup = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hsup_ae
    refine measure_mono_null (fun t ht ↦ ?_) hsup_ae
    exact fun h ↦ ht.2 (h ht.1)
  let N : Set ℝ := N₀ ∪ N_sup
  have hN_null : volume N = 0 := measure_union_null hN₀_null hNsup_null
  have h0N : (0 : ℝ) ∉ N := fun h ↦ h.elim h0N₀ fun h1 ↦ lt_irrefl 0 h1.1
  let u : ℝ → ℝ := fun t ↦ if t = 0 then f₀ p.1 p.2 else W.fSt t (p.1 + t • p.2) p.2
  let g : ℝ → ℝ := fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2
  let ℓ : ℝ → ℝ := fun s ↦ boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2
  have hmild_eq : ∀ t : ℝ, 0 ≤ t → t ∉ N →
      u t = f₀ p.1 p.2 +
        ∫ s in (0 : ℝ)..t, boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2 := by
    intro t ht htN
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp only [T]; linarith
    have huℓ_ii : IntervalIntegrable (fun s ↦ u s * ℓ s) volume 0 T :=
      (hloss_ii T hT).congr fun s hs ↦ by
        rw [Set.uIoc_of_le hT.le] at hs
        have hne : s ≠ 0 := ne_of_gt hs.1
        simp only [u, ℓ, hne, ↓reduceIte, boltzmannLossOp_eq_mul_lossFreq]
    have hsub_T : ∀ t₁ ∈ Set.Icc (0 : ℝ) T, ∀ t₂ ∈ Set.Icc (0 : ℝ) T,
        t₁ ∉ N → t₂ ∉ N → t₁ ≤ t₂ → u t₂ - u t₁ ≤ ∫ s in t₁..t₂, (g s - u s * ℓ s) := by
      intro t₁ ht₁ t₂ ht₂ ht₁N ht₂N h12
      have h1 := hsub_ineq t₁ ht₁.1 t₂ ht₂.1 (fun h ↦ ht₁N (Or.inl h))
        (fun h ↦ ht₂N (Or.inl h)) h12
      refine h1.trans_eq (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_))
      rw [Set.uIoc_of_le h12] at hs
      have hs_pos : 0 < s := lt_of_le_of_lt ht₁.1 hs.1
      simp only [u, g, ℓ, hs_pos.ne', ↓reduceIte, boltzmannCollisionOp_apply,
        boltzmannLossOp_eq_mul_lossFreq]
    have hsup_T : ∀ r ∈ Set.Icc (0 : ℝ) T, r ∉ N →
        u 0 * Real.exp (-(∫ s in (0 : ℝ)..r, ℓ s)) +
          ∫ s in (0 : ℝ)..r, g s * Real.exp (-(∫ s' in s..r, ℓ s')) ≤ u r := by
      intro r hr hrN
      rcases hr.1.eq_or_lt with rfl | hr_pos
      · simp [u]
      · simp only [u, ↓reduceIte, hr_pos.ne']
        by_contra hnot; exact hrN (Or.inr ⟨hr_pos, hnot⟩)
    have hres := characteristic_mild_eq_of_sub_super hT.le hN_null h0N
      (fun s _ ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn _ _) _)
      (hgl_ii T hT).2 (hgl_ii T hT).1 huℓ_ii hsub_T hsup_T t ⟨ht, by dsimp only [T]; linarith⟩ htN
    rw [show u 0 = f₀ p.1 p.2 by simp [u]] at hres
    refine hres.trans (congrArg (f₀ p.1 p.2 + ·)
      (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)))
    rw [Set.uIoc_of_le ht] at hs
    simp only [u, hs.1.ne', ↓reduceIte, boltzmannCollisionOp_apply,
      boltzmannLossOp_eq_mul_lossFreq, boltzmannGainOp_apply]
  let w : ℝ → ℝ := fun t ↦
    f₀ p.1 p.2 + ∫ s in (0 : ℝ)..t, boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2
  have hw_cont : ContinuousOn w (Set.Ici (0 : ℝ)) := by
    intro t ht
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp only [T]; linarith [Set.mem_Ici.mp ht]
    have hcc : ContinuousOn w (Set.Icc (0 : ℝ) T) :=
      continuousOn_const.add (Set.uIcc_of_le hT.le ▸
        intervalIntegral.continuousOn_primitive_interval' (hQ_ii T hT) Set.left_mem_uIcc)
    have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici (0 : ℝ)] t :=
      Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (show t < T by dsimp only [T]; linarith))))
        fun s ⟨hs1, hs2⟩ ↦ ⟨hs1, hs2.le⟩
    exact (hcc t ⟨ht, by dsimp only [T]; linarith⟩).mono_of_mem_nhdsWithin hmem
  have hw_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ w t := fun t ht ↦ by
    have hseq : ∀ k : ℕ, ∃ t_k ∈ Set.Ioo t (t + 1 / ((k : ℝ) + 1)), t_k ∉ N := fun k ↦ by
      have hpos : volume (Set.Ioo t (t + 1 / ((k : ℝ) + 1))) ≠ 0 := by
        rw [Real.volume_Ioo, add_sub_cancel_left]
        exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      by_contra hall; push Not at hall
      exact hpos (measure_mono_null hall hN_null)
    choose tk htk_mem htkN using hseq
    have htk_lim : Tendsto tk atTop (𝓝[Set.Ici (0 : ℝ)] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun k ↦ show 0 ≤ tk k by linarith [(htk_mem k).1])
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (htk_mem k).1)]
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hk])
      linarith [(htk_mem k).2]
    have hwtk_nn : ∀ k, 0 ≤ w (tk k) := fun k ↦ by
      have hpos : 0 < tk k := lt_of_le_of_lt ht (htk_mem k).1
      dsimp only [w]
      rw [← hmild_eq (tk k) hpos.le (htkN k)]
      simp only [u, hpos.ne', ↓reduceIte]; exact W.fSt_nn _ _ _
    exact ge_of_tendsto ((hw_cont t ht).tendsto.comp htk_lim) (Eventually.of_forall hwtk_nn)
  have hfCan_eq : ∀ t : ℝ, 0 ≤ t →
      mildCanonicalRep B f₀ W t (p.1 + t • p.2) p.2 = w t := fun t ht ↦ by
    dsimp only [mildCanonicalRep, w]
    split_ifs with hle
    · have ht0 : t = 0 := le_antisymm hle ht
      subst ht0; simp
    · push Not at hle
      rw [add_sub_cancel_right, ← intervalIntegral.integral_of_le hle.le,
        max_eq_right (hw_nn t ht)]
  refine ⟨hQ_ii, hfCan_eq, hw_cont.congr hfCan_eq, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hN_null)] with t ht htN
  rw [hfCan_eq t ht.le]
  dsimp only [w]
  rw [← hmild_eq t ht.le htN]
  simp only [u, ht.ne', ↓reduceIte]

private lemma mildCanonicalRep_ae_eq_fSt {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      mildCanonicalRep B f₀ W q.1 q.2.1 q.2.2)
    =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)]
    fun q ↦ W.fSt q.1 q.2.1 q.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  let S : Set ((E × E) × ℝ) :=
    {r | mildCanonicalRep B f₀ W r.2 (r.1.1 + r.2 • r.1.2) r.1.2 =
      W.fSt r.2 (r.1.1 + r.2 • r.1.2) r.1.2}
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable (fun r : (E × E) × ℝ ↦
        mildCanonicalRep B f₀ W r.2 (r.1.1 + r.2 • r.1.2) r.1.2) :=
      (measurable_mildCanonicalRep hB W).comp (by fun_prop : Continuous fun r : (E × E) × ℝ ↦
        (r.2, (r.1.1 + r.2 • r.1.2, r.1.2))).measurable
    have hm2 : Measurable (fun r : (E × E) × ℝ ↦ W.fSt r.2 (r.1.1 + r.2 • r.1.2) r.1.2) :=
      W.fSt_meas.comp (by fun_prop : Continuous fun r : (E × E) × ℝ ↦
        (r.2, (r.1.1 + r.2 • r.1.2, r.1.2))).measurable
    exact measurableSet_eq_fun hm1 hm2
  have hae_swap : ∀ᵐ r : (E × E) × ℝ ∂volume.prod (volume.restrict (Set.Ioi (0 : ℝ))), r ∈ S :=
    (Measure.ae_prod_iff_ae_ae hS_meas).mpr ((ae_char_mild_props hd hB W).mono fun _ h ↦ h.2.2.2)
  have hae_gal : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      mildCanonicalRep B f₀ W q.1 (q.2.1 + q.1 • q.2.2) q.2.2 =
        W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2 := by
    have hprod : (volume : Measure (ℝ × (E × E))).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) =
        (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_swap
  have hsymm : ∀ q : ℝ × (E × E), e.symm q = (q.1, (q.2.1 - q.1 • q.2.2, q.2.2)) := fun _ ↦ rfl
  have hpre : e.symm ⁻¹' (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))) =
      Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    ext q; simp [hsymm]
  have hmp := (measurePreserving_galileanSpacetime d).symm.restrict_preimage_emb
    e.symm.measurableEmbedding (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)))
  rw [hpre] at hmp
  exact (hmp.quasiMeasurePreserving.ae hae_gal).mono fun q hq ↦ by
    have hq' := hq
    rw [hsymm] at hq'
    simpa only [sub_add_cancel] using hq'

private lemma weakBoltzmannLimit_fT_cont_pair {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (W : WeakBoltzmannLimit B f₀)
    {φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ) :
    ContinuousOn (fun t : ℝ ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), W.fT t p.1 p.2 * φ p)
      (Set.Ici (0 : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨η, hη, heq⟩ := W.S.equicont φ (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top))
    hφ_cs (ε / 2) (by positivity)
  refine ⟨η, hη, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hφ_bd : ∃ C : ℝ, ∀ p : E × E, |φ p| ≤ C := by
    obtain ⟨C, hC⟩ := hφ_cs.exists_bound_of_continuous hφ_cd.continuous
    exact ⟨C, fun p ↦ by simpa only [Real.norm_eq_abs] using hC p⟩
  obtain ⟨C, hC⟩ := hφ_bd
  have hlim₁ := (W.weak_time t₀ ht₀).tendsto_integral_mul hφ_cd.continuous.aestronglyMeasurable
    ⟨C, Eventually.of_forall hC⟩
  have hlim₂ := (W.weak_time t ht).tendsto_integral_mul hφ_cd.continuous.aestronglyMeasurable
    ⟨C, Eventually.of_forall hC⟩
  have hdiff_lim : Tendsto (fun n ↦ |(∫ p : E × E, W.S.f n t p.1 p.2 * φ p) -
        (∫ p : E × E, W.S.f n t₀ p.1 p.2 * φ p)|) atTop
      (𝓝 |(∫ p : E × E, W.fT t p.1 p.2 * φ p) - (∫ p : E × E, W.fT t₀ p.1 p.2 * φ p)|) :=
    (hlim₂.sub hlim₁).abs
  have hle : |(∫ p : E × E, W.fT t p.1 p.2 * φ p) - (∫ p : E × E, W.fT t₀ p.1 p.2 * φ p)| ≤
      ε / 2 :=
    le_of_tendsto hdiff_lim (Eventually.of_forall fun n ↦ (heq n t₀ t ht₀ ht
      (by rwa [abs_sub_comm])).le)
  linarith

private lemma mildCanonicalRep_seq_tendsto_L1 {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {tk : ℕ → ℝ} (htk_nn : ∀ k, 0 ≤ tk k)
    (htk_lim : Tendsto tk atTop (𝓝 t₀))
    (htk_eq : ∀ k,
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mildCanonicalRep B f₀ W (tk k) p.1 p.2) =ᵐ[volume]
      fun p ↦ W.fT (tk k) p.1 p.2) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      mildCanonicalRep B f₀ W t₀ p.1 p.2) volume ∧
    Tendsto (fun k ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      |mildCanonicalRep B f₀ W (tk k) p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2|)
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C_L, hCL_nn, hCL⟩ := weakBoltzmannLimit_llogl_unif_bound hd hB W
  have hchar := ae_char_mild_props hd hB W
  have hmeas_t : ∀ t : ℝ, Measurable (fun p : E × E ↦ mildCanonicalRep B f₀ W t p.1 p.2) := fun t ↦
    (measurable_mildCanonicalRep hB W).comp
      (by fun_prop : Continuous fun p : E × E ↦ (t, p)).measurable
  have hnn_t : ∀ t : ℝ, ∀ p : E × E, 0 ≤ mildCanonicalRep B f₀ W t p.1 p.2 := fun t p ↦ by
    dsimp only [mildCanonicalRep]; split_ifs
    · rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl _ _
    · exact le_max_left 0 _
  let g : ℕ → E × E → ℝ := fun k p ↦ mildCanonicalRep B f₀ W (tk k) (p.1 + tk k • p.2) p.2
  let g₀ : E × E → ℝ := fun p ↦ mildCanonicalRep B f₀ W t₀ (p.1 + t₀ • p.2) p.2
  have hg_ae : ∀ᵐ p : E × E ∂volume, Tendsto (fun k ↦ g k p) atTop (𝓝 (g₀ p)) := by
    filter_upwards [hchar] with p ⟨_, _, hcont, _⟩
    exact (hcont t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      htk_lim (Eventually.of_forall htk_nn))
  have hg_mom : ∀ k, Integrable (fun p : E × E ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g k p) volume ∧
      (∫ p : E × E, (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g k p) ≤ W.S.C₀ := fun k ↦ by
    have heq_k : (fun p : E × E ↦ (1 + ‖p.1 - tk k • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
          mildCanonicalRep B f₀ W (tk k) p.1 p.2) =ᵐ[volume]
        fun p : E × E ↦ (1 + ‖p.1 - tk k • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * W.fT (tk k) p.1 p.2 :=
      (htk_eq k).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    have hi_sh := ((W.moment_le (tk k) (htk_nn k)).1).congr heq_k.symm
    have hi_g : Integrable (fun p : E × E ↦ (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * g k p) volume := by
      simpa only [add_sub_cancel_right] using
        (integrable_phaseShear_iff (tk k) (fun p : E × E ↦
          (1 + ‖p.1 - tk k • p.2‖ ^ 2 + ‖p.2‖ ^ 2) *
            mildCanonicalRep B f₀ W (tk k) p.1 p.2)).mpr hi_sh
    refine ⟨hi_g, ?_⟩
    have hval := integral_phaseShear_eq (tk k) (fun p : E × E ↦
      (1 + ‖p.1 - tk k • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * mildCanonicalRep B f₀ W (tk k) p.1 p.2)
    simpa only [add_sub_cancel_right] using
      hval.trans_le ((integral_congr_ae heq_k).trans_le (W.moment_le (tk k) (htk_nn k)).2)
  have hg_log : ∀ k, Integrable (fun p : E × E ↦ g k p * |Real.log (g k p)|) volume ∧
      (∫ p : E × E, g k p * |Real.log (g k p)|) ≤ C_L := fun k ↦ by
    have heq_k : (fun p : E × E ↦ mildCanonicalRep B f₀ W (tk k) p.1 p.2 *
          |Real.log (mildCanonicalRep B f₀ W (tk k) p.1 p.2)|) =ᵐ[volume]
        fun p : E × E ↦ W.fT (tk k) p.1 p.2 * |Real.log (W.fT (tk k) p.1 p.2)| :=
      (htk_eq k).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    have hi_sh := (W.llogl_int (tk k) (htk_nn k)).congr heq_k.symm
    have hi_g : Integrable (fun p : E × E ↦ g k p * |Real.log (g k p)|) volume :=
      (integrable_phaseShear_iff (tk k) (fun p : E × E ↦
        mildCanonicalRep B f₀ W (tk k) p.1 p.2 *
          |Real.log (mildCanonicalRep B f₀ W (tk k) p.1 p.2)|)).mpr hi_sh
    refine ⟨hi_g, ?_⟩
    have hval := integral_phaseShear_eq (tk k) (fun p : E × E ↦
      mildCanonicalRep B f₀ W (tk k) p.1 p.2 * |Real.log (mildCanonicalRep B f₀ W (tk k) p.1 p.2)|)
    exact hval.trans_le ((integral_congr_ae heq_k).trans_le (hCL (tk k) (htk_nn k)))
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦
    (hmeas_t (tk k)).comp (phaseShearEquiv d (tk k)).continuous.measurable
  have hg₀_meas : Measurable g₀ :=
    (hmeas_t t₀).comp (phaseShearEquiv d t₀).continuous.measurable
  obtain ⟨hg₀_int, hg_L1⟩ := tendsto_L1_of_ae_unif_moment_llogl W.S.hC₀ hCL_nn
    hg_meas (fun k p ↦ hnn_t (tk k) (p.1 + tk k • p.2, p.2)) hg₀_meas
    (fun p ↦ hnn_t t₀ (p.1 + t₀ • p.2, p.2)) hg_ae hg_mom hg_log
  have hg_int : ∀ k, Integrable (g k) volume := fun k ↦
    (hg_mom k).1.mono' (hg_meas k).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
      dsimp only [g]
      rw [Real.norm_of_nonneg (hnn_t (tk k) (p.1 + tk k • p.2, p.2))]
      nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, hnn_t (tk k) (p.1 + tk k • p.2, p.2)])
  refine ⟨?_, ?_⟩
  · exact (integrable_phaseShear_iff t₀ (fun p : E × E ↦
      mildCanonicalRep B f₀ W t₀ p.1 p.2)).mp hg₀_int
  · have h := tendsto_L1_phaseShear_of_dispersive_tendsto hg_int hg₀_int hg_L1 htk_lim
    simpa only [g, g₀, sub_add_cancel] using h

private lemma mildCanonicalRep_ae_eq_fT_all_times {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    ∀ t : ℝ, 0 ≤ t →
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mildCanonicalRep B f₀ W t p.1 p.2) =ᵐ[volume]
      fun p ↦ W.fT t p.1 p.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hst_eq := mildCanonicalRep_ae_eq_fSt hd hB W
  have hprod : (volume : Measure (ℝ × (E × E))).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hae_slice : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (fun p : E × E ↦ mildCanonicalRep B f₀ W t p.1 p.2) =ᵐ[volume]
        fun p ↦ W.fT t p.1 p.2 := by
    have h1 : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
        (fun p : E × E ↦ mildCanonicalRep B f₀ W t p.1 p.2) =ᵐ[volume]
          fun p ↦ W.fSt t p.1 p.2 :=
      Measure.ae_ae_of_ae_prod (hprod ▸ hst_eq)
    filter_upwards [h1, W.ae_eq_spacetime] with t ht1 ht2
    exact ht1.trans ht2.symm
  intro t₀ ht₀
  have hseq : ∀ k : ℕ, ∃ t_k ∈ Set.Ioo t₀ (t₀ + 1 / ((k : ℝ) + 1)),
      (fun p : E × E ↦ mildCanonicalRep B f₀ W t_k p.1 p.2) =ᵐ[volume]
        fun p ↦ W.fT t_k p.1 p.2 := fun k ↦ by
    have hpos : volume (Set.Ioo t₀ (t₀ + 1 / ((k : ℝ) + 1))) ≠ 0 := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hsub : Set.Ioo t₀ (t₀ + 1 / ((k : ℝ) + 1)) ⊆ Set.Ioi (0 : ℝ) := fun s hs ↦
      lt_of_le_of_lt ht₀ hs.1
    have hrest : ∀ᵐ s ∂volume.restrict (Set.Ioo t₀ (t₀ + 1 / ((k : ℝ) + 1))),
        (fun p : E × E ↦ mildCanonicalRep B f₀ W s p.1 p.2) =ᵐ[volume]
          fun p ↦ W.fT s p.1 p.2 :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hsub le_rfl)).ae_le hae_slice
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hrest
    by_contra hall; push Not at hall
    exact hpos (measure_mono_null (fun s hs ↦ show ¬ (s ∈ Set.Ioo t₀ (t₀ + 1 / ((k : ℝ) + 1)) →
      (fun p : E × E ↦ mildCanonicalRep B f₀ W s p.1 p.2) =ᵐ[volume] fun p ↦ W.fT s p.1 p.2) from
      fun h ↦ hall s hs (h hs)) hrest)
  choose tk htk_mem htk_eq using hseq
  have htk_nn : ∀ k, 0 ≤ tk k := fun k ↦ le_trans ht₀ (htk_mem k).1.le
  have htk_lim : Tendsto tk atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (htk_mem k).1)]
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hk])
    linarith [(htk_mem k).2]
  obtain ⟨hfCan_t₀_int, hfCan_L1⟩ :=
    mildCanonicalRep_seq_tendsto_L1 hd hB W ht₀ htk_nn htk_lim htk_eq
  have hpair_eq : ∀ φ : E × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ p : E × E, φ p * (mildCanonicalRep B f₀ W t₀ p.1 p.2 - W.fT t₀ p.1 p.2)) = 0 := by
    intro φ hφ_cd hφ_cs
    obtain ⟨C, hC⟩ := hφ_cs.exists_bound_of_continuous hφ_cd.continuous
    have hmul_int : ∀ {w : E × E → ℝ}, Integrable w volume →
        Integrable (fun p : E × E ↦ φ p * w p) volume := fun {w} hw ↦
      (hw.norm.const_mul C).mono'
        (hφ_cd.continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC p) (norm_nonneg _))
    have hlim_can : Tendsto (fun k ↦ ∫ p : E × E, φ p * mildCanonicalRep B f₀ W (tk k) p.1 p.2)
        atTop (𝓝 (∫ p : E × E, φ p * mildCanonicalRep B f₀ W t₀ p.1 p.2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hfCan_L1.const_mul C)
      have htk_i : Integrable (fun p : E × E ↦ mildCanonicalRep B f₀ W (tk k) p.1 p.2) volume :=
        (W.mass_eq (tk k) (htk_nn k)).1.congr (htk_eq k).symm
      rw [Real.norm_eq_abs, ← integral_sub (hmul_int htk_i) (hmul_int hfCan_t₀_int)]
      calc |∫ p : E × E, (φ p * mildCanonicalRep B f₀ W (tk k) p.1 p.2 -
              φ p * mildCanonicalRep B f₀ W t₀ p.1 p.2)|
          ≤ ∫ p : E × E, |φ p * mildCanonicalRep B f₀ W (tk k) p.1 p.2 -
              φ p * mildCanonicalRep B f₀ W t₀ p.1 p.2| := abs_integral_le_integral_abs
        _ ≤ ∫ p : E × E, C * |mildCanonicalRep B f₀ W (tk k) p.1 p.2 -
              mildCanonicalRep B f₀ W t₀ p.1 p.2| :=
            integral_mono ((hmul_int htk_i).sub (hmul_int hfCan_t₀_int)).abs
              ((htk_i.sub hfCan_t₀_int).abs.const_mul C) fun p ↦ by
              rw [← mul_sub, abs_mul]
              exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hC p)
                (abs_nonneg _)
        _ = C * ∫ p : E × E, |mildCanonicalRep B f₀ W (tk k) p.1 p.2 -
              mildCanonicalRep B f₀ W t₀ p.1 p.2| := integral_const_mul _ _
    have hlim_fT : Tendsto (fun k ↦ ∫ p : E × E, φ p * W.fT (tk k) p.1 p.2)
        atTop (𝓝 (∫ p : E × E, φ p * W.fT t₀ p.1 p.2)) := by
      have hcont := weakBoltzmannLimit_fT_cont_pair W hφ_cd hφ_cs
      have hlim_in : Tendsto tk atTop (𝓝[Set.Ici (0 : ℝ)] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htk_lim
          (Eventually.of_forall htk_nn)
      simpa only [Function.comp_def, mul_comm (φ _)] using (hcont t₀ ht₀).tendsto.comp hlim_in
    have hseq_eq : ∀ k, (∫ p : E × E, φ p * mildCanonicalRep B f₀ W (tk k) p.1 p.2) =
        ∫ p : E × E, φ p * W.fT (tk k) p.1 p.2 := fun k ↦
      integral_congr_ae ((htk_eq k).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    have heq_lim := tendsto_nhds_unique (hlim_can.congr hseq_eq) hlim_fT
    have hsub_eq : (∫ p : E × E, φ p * (mildCanonicalRep B f₀ W t₀ p.1 p.2 - W.fT t₀ p.1 p.2)) =
        (∫ p : E × E, φ p * mildCanonicalRep B f₀ W t₀ p.1 p.2) -
          ∫ p : E × E, φ p * W.fT t₀ p.1 p.2 := by
      rw [← integral_sub (hmul_int hfCan_t₀_int) (hmul_int (W.mass_eq t₀ ht₀).1)]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ mul_sub _ _ _)
    linarith
  have : (volume : Measure (E × E)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hge : 0 ≤ᵐ[volume] fun p : E × E ↦
      mildCanonicalRep B f₀ W t₀ p.1 p.2 - W.fT t₀ p.1 p.2 :=
    ae_nonneg_of_integral_contDiff_smul_nonneg
      (hfCan_t₀_int.sub (W.mass_eq t₀ ht₀).1).locallyIntegrable
      fun φ hφ_cd hφ_cs _ ↦ (hpair_eq φ hφ_cd hφ_cs).ge
  have hle : 0 ≤ᵐ[volume] fun p : E × E ↦
      W.fT t₀ p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2 :=
    ae_nonneg_of_integral_contDiff_smul_nonneg
      ((W.mass_eq t₀ ht₀).1.sub hfCan_t₀_int).locallyIntegrable fun φ hφ_cd hφ_cs _ ↦ by
        have hneg : (∫ p : E × E, φ p * (W.fT t₀ p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2)) =
            -(∫ p : E × E, φ p * (mildCanonicalRep B f₀ W t₀ p.1 p.2 - W.fT t₀ p.1 p.2)) := by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
        rw [hneg, hpair_eq φ hφ_cd hφ_cs, neg_zero]
  filter_upwards [hge, hle] with p h1 h2
  exact le_antisymm (sub_nonneg.mp h2) (sub_nonneg.mp h1)

private lemma mildCanonicalRep_continuous_L1 {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ →
      eLpNorm (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mildCanonicalRep B f₀ W t p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2) 1 volume <
        ENNReal.ofReal ε := by
  let E := EuclideanSpace ℝ (Fin d)
  have hall_eq := mildCanonicalRep_ae_eq_fT_all_times hd hB W
  intro t₀ ht₀ ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ k : ℕ, ∃ t_k : ℝ, 0 ≤ t_k ∧ |t_k - t₀| < 1 / ((k : ℝ) + 1) ∧
      ENNReal.ofReal ε ≤ eLpNorm (fun p : E × E ↦
        mildCanonicalRep B f₀ W t_k p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2) 1 volume :=
    fun k ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  choose tk htk_nn htk_dist htk_ge using hseq
  have htk_lim : Tendsto tk atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (htk_dist k) ((one_div_le_one_div_of_le (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hk])).trans hK.le)
  have hfCan_L1 := (mildCanonicalRep_seq_tendsto_L1 hd hB W ht₀ htk_nn htk_lim
    (fun k ↦ hall_eq (tk k) (htk_nn k))).2
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hfCan_L1) ε hε
  have hK_lt : (∫ p : E × E,
      |mildCanonicalRep B f₀ W (tk K) p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2|) < ε := by
    have h := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  have hi_diff : Integrable (fun p : E × E ↦
      mildCanonicalRep B f₀ W (tk K) p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2) volume :=
    ((W.mass_eq (tk K) (htk_nn K)).1.congr (hall_eq (tk K) (htk_nn K)).symm).sub
      ((W.mass_eq t₀ ht₀).1.congr (hall_eq t₀ ht₀).symm)
  have heLp_eq : eLpNorm (fun p : E × E ↦
      mildCanonicalRep B f₀ W (tk K) p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2) 1 volume =
      ENNReal.ofReal (∫ p : E × E,
        |mildCanonicalRep B f₀ W (tk K) p.1 p.2 - mildCanonicalRep B f₀ W t₀ p.1 p.2|) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hi_diff.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hi_diff.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal_abs _
  have hK_ge := heLp_eq ▸ htk_ge K
  linarith [(ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)).mp hK_ge]

end CanonicalMildRepresentative

/-! ### Section 4: Distributional Renormalized Equation and Global Mild Limit Theorem -/

section GlobalMildLimitTheorem

private lemma mildCanonicalRep_renormalized_eq {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {β : ℝ → ℝ} (hβ : IsAdmissibleRenormalizer β)
    {φ : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_tsupp : tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    let f := mildCanonicalRep B f₀ W
    Integrable (fun q ↦ β (f q.1 q.2.1 q.2.2) *
        (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2) +
      derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2) *
        boltzmannCollisionOp B (f q.1 q.2.1) q.2.2 * φ q) volume ∧
    (∫ q, (β (f q.1 q.2.1 q.2.2) *
        (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2) +
      derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2) *
        boltzmannCollisionOp B (f q.1 q.2.1) q.2.2 * φ q)) = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let f := mildCanonicalRep B f₀ W
  obtain ⟨C, hC_nn, hC⟩ := hβ.exists_derivWithin_bound
  have hβ_nn : ∀ t x v, 0 ≤ f t x v := fun t x v ↦ by
    dsimp only [f, mildCanonicalRep]; split_ifs
    · rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl _ _
    · exact le_max_left 0 _
  have hβ_growth : ∀ r : ℝ, 0 ≤ r → |β r| ≤ |β 0| + C * r := fun r hr ↦ by
    have hftc := integral_derivWithin_comp_of_eq_add_integral_nonneg (a := 0) (b := r) hr hβ
      (u := id) (q := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
      (fun t _ ↦ by simp) (fun t ht ↦ ht.1)
    have hdiff : |β r - β 0| ≤ C * r := by
      dsimp only [id] at hftc
      rw [hftc, intervalIntegral.integral_of_le hr]
      have hint_d : IntegrableOn (fun s ↦ derivWithin β (Set.Ici 0) s * 1) (Set.Ioc 0 r) volume :=
        ((hβ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
          Set.Icc_subset_Ici_self |>.mul continuousOn_const).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hfin : volume (Set.Ioc (0 : ℝ) r) ≠ ∞ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      calc |∫ s in Set.Ioc 0 r, derivWithin β (Set.Ici 0) s * 1|
          ≤ ∫ s in Set.Ioc 0 r, |derivWithin β (Set.Ici 0) s * 1| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Set.Ioc 0 r, C :=
            setIntegral_mono_on hint_d.abs (integrableOn_const hfin) measurableSet_Ioc fun s hs ↦ by
              rw [mul_one]
              nlinarith [hC s hs.1.le, hs.1, abs_nonneg (derivWithin β (Set.Ici 0) s)]
        _ = C * r := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hr, mul_comm]
    have htri : |β r| ≤ |β r - β 0| + |β 0| := by
      simpa only [sub_add_cancel] using abs_add_le (β r - β 0) (β 0)
    linarith
  have hf_meas : Measurable (fun q : ℝ × (E × E) ↦ f q.1 q.2.1 q.2.2) :=
    measurable_mildCanonicalRep hB W
  have hβ_cont_max : Continuous (fun r : ℝ ↦ β (max 0 r)) :=
    hβ.contDiffOn.continuousOn.comp_continuous (continuous_const.max continuous_id)
      (fun _ ↦ le_max_left 0 _)
  have hβ'_cont_max : Continuous (fun r : ℝ ↦ derivWithin β (Set.Ici 0) (max 0 r)) :=
    (hβ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp_continuous
      (continuous_const.max continuous_id) (fun _ ↦ le_max_left 0 _)
  let U : ℝ → E → E → ℝ := fun t x v ↦ β (f t x v)
  let R : ℝ → E → E → ℝ := fun t x v ↦
    derivWithin β (Set.Ici 0) (f t x v) * boltzmannCollisionOp B (W.fSt t x) v
  have hU_meas : Measurable (fun q : ℝ × (E × E) ↦ U q.1 q.2.1 q.2.2) := by
    have heq : (fun q : ℝ × (E × E) ↦ U q.1 q.2.1 q.2.2) =
        fun q ↦ β (max 0 (f q.1 q.2.1 q.2.2)) := by
      funext q; dsimp only [U]; rw [max_eq_right (hβ_nn _ _ _)]
    rw [heq]; exact hβ_cont_max.measurable.comp hf_meas
  have hQ_meas : Measurable (fun q : ℝ × (E × E) ↦
      boltzmannCollisionOp B (W.fSt q.1 q.2.1) q.2.2) :=
    (measurable_boltzmannGainOp_param hB.measurable W.fSt_meas).2.2
  have hR_meas : Measurable (fun q : ℝ × (E × E) ↦ R q.1 q.2.1 q.2.2) := by
    have hβ'_meas : Measurable (fun q : ℝ × (E × E) ↦
        derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2)) := by
      have heq : (fun q : ℝ × (E × E) ↦ derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2)) =
          fun q ↦ derivWithin β (Set.Ici 0) (max 0 (f q.1 q.2.1 q.2.2)) := by
        funext q; rw [max_eq_right (hβ_nn _ _ _)]
      rw [heq]; exact hβ'_cont_max.measurable.comp hf_meas
    exact hβ'_meas.mul hQ_meas
  have hf_ae_fSt := mildCanonicalRep_ae_eq_fSt hd hB W
  have hbox : ∀ q₀ : ℝ × (E × E), q₀ ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E)) →
      let K : Set (ℝ × (E × E)) := Set.Icc (q₀.1 / 2) (q₀.1 + 1) ×ˢ
        (Metric.closedBall q₀.2.1 1 ×ˢ Metric.closedBall q₀.2.2 1)
      K ∈ 𝓝[Set.Ioi (0 : ℝ) ×ˢ Set.univ] q₀ ∧ IsCompact K ∧
      K ⊆ Set.Ioc (0 : ℝ) (q₀.1 + 1) ×ˢ Set.univ ∧ K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
    intro q₀ hq₀
    have ht₀ : 0 < q₀.1 := hq₀.1
    refine ⟨nhdsWithin_le_nhds (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
        (prod_mem_nhds (Metric.closedBall_mem_nhds _ one_pos)
          (Metric.closedBall_mem_nhds _ one_pos))),
      isCompact_Icc.prod ((isCompact_closedBall (q₀.2.1 : E) 1).prod
        (isCompact_closedBall (q₀.2.2 : E) 1)),
      fun q hq ↦ ⟨⟨by change 0 < q.1; have h1 : q₀.1 / 2 ≤ q.1 := hq.1.1; linarith,
        hq.1.2⟩, trivial⟩,
      fun q hq ↦ ⟨by change 0 < q.1; have h1 : q₀.1 / 2 ≤ q.1 := hq.1.1; linarith, trivial⟩⟩
  have hU_loc : LocallyIntegrableOn (fun q : ℝ × (E × E) ↦ U q.1 q.2.1 q.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
    intro q₀ hq₀
    have ht₀ : 0 < q₀.1 := hq₀.1
    obtain ⟨hK_mem, hK_comp, hK_sub, hK_sub_Ioi⟩ := hbox q₀ hq₀
    have hfSt_slab : IntegrableOn (fun q : ℝ × (E × E) ↦ W.fSt q.1 q.2.1 q.2.2)
        (Set.Ioc (0 : ℝ) (q₀.1 + 1) ×ˢ Set.univ) volume :=
      (W.weak_spacetime (q₀.1 + 1) (by linarith)).2.1
    have hfSt_K := hfSt_slab.mono_set hK_sub
    have hdom := (integrableOn_const (C := |β 0|) hK_comp.measure_lt_top.ne).add
      (hfSt_K.const_mul C)
    refine ⟨_, hK_mem, hdom.mono' hU_meas.aestronglyMeasurable ?_⟩
    filter_upwards [(Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hK_sub_Ioi le_rfl)).ae_le hf_ae_fSt] with q hq
    dsimp only [U, f, Pi.add_apply]
    rw [Real.norm_eq_abs, ← hq]; exact hβ_growth (f q.1 q.2.1 q.2.2) (hβ_nn _ _ _)
  have hgl_loc := weakBoltzmannLimit_gain_loss_local_integrable hd hB W
  have hR_loc : LocallyIntegrableOn (fun q : ℝ × (E × E) ↦ R q.1 q.2.1 q.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
    intro q₀ hq₀
    obtain ⟨hK_mem, hK_comp, _, hK_sub_Ioi⟩ := hbox q₀ hq₀
    have hdom := ((hgl_loc.2.2.1.integrableOn_compact_subset hK_sub_Ioi hK_comp).add
      (hgl_loc.2.2.2.integrableOn_compact_subset hK_sub_Ioi hK_comp)).const_mul C
    refine ⟨_, hK_mem, hdom.mono' hR_meas.aestronglyMeasurable ?_⟩
    filter_upwards [(Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono hK_sub_Ioi le_rfl)).ae_le hf_ae_fSt] with q hq
    have hf_nn : 0 ≤ W.fSt q.1 q.2.1 q.2.2 := W.fSt_nn _ _ _
    have h1p_pos : 0 < 1 + W.fSt q.1 q.2.1 q.2.2 := by linarith
    have hβ'_le : |derivWithin β (Set.Ici 0) (W.fSt q.1 q.2.1 q.2.2)| ≤
        C / (1 + W.fSt q.1 q.2.1 q.2.2) := by
      rw [le_div_iff₀ h1p_pos, mul_comm]; exact hC _ hf_nn
    set Qp := boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2
    set Qm := boltzmannLossOp B (W.fSt q.1 q.2.1) q.2.2
    have hQp_nn : 0 ≤ Qp := by
      dsimp only [Qp]; rw [boltzmannGainOp_apply]
      exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn _ _ _)) (W.fSt_nn _ _ _)
    have hQm_nn : 0 ≤ Qm := by
      dsimp only [Qm]; rw [boltzmannLossOp_eq_mul_lossFreq]
      exact mul_nonneg hf_nn (boltzmannLossFreq_nonneg hB (W.fSt_nn _ _) _)
    dsimp only [R, f, Pi.add_apply]
    rw [hq, Real.norm_eq_abs, abs_mul, boltzmannCollisionOp_apply]
    have habs_sub : |Qp - Qm| ≤ Qp + Qm :=
      (abs_sub Qp Qm).trans_eq (by rw [abs_of_nonneg hQp_nn, abs_of_nonneg hQm_nn])
    calc |derivWithin β (Set.Ici 0) (W.fSt q.1 q.2.1 q.2.2)| * |Qp - Qm|
        ≤ (C / (1 + W.fSt q.1 q.2.1 q.2.2)) * (Qp + Qm) :=
          mul_le_mul hβ'_le habs_sub (abs_nonneg _) (div_nonneg hC_nn h1p_pos.le)
      _ = C * (Qp / (1 + W.fSt q.1 q.2.1 q.2.2) + Qm / (1 + W.fSt q.1 q.2.1 q.2.2)) := by ring
  have hchar : ∀ᵐ p : E × E ∂volume, ∀ t₁ ∈ Set.Ioi (0 : ℝ), ∀ t₂ ∈ Set.Ioi (0 : ℝ),
      U t₂ (p.1 + t₂ • p.2) p.2 - U t₁ (p.1 + t₁ • p.2) p.2 =
        ∫ s in t₁..t₂, R s (p.1 + s • p.2) p.2 := by
    filter_upwards [ae_char_mild_props hd hB W] with p ⟨hQ_ii, hf_mild, _, _⟩
    have hstep : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ t₂ →
        U t₂ (p.1 + t₂ • p.2) p.2 - U t₁ (p.1 + t₁ • p.2) p.2 =
          ∫ s in t₁..t₂, R s (p.1 + s • p.2) p.2 := fun t₁ t₂ ht₁ h12 ↦ by
      have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
      have hQ_12 : IntervalIntegrable
          (fun s ↦ boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t₂ :=
        (hQ_ii t₂ ht₂).mono_set (by
          rw [Set.uIcc_of_le h12, Set.uIcc_of_le ht₂.le]
          exact Set.Icc_subset_Icc ht₁.le le_rfl)
      have hu_eq : ∀ t ∈ Set.Icc t₁ t₂, f t (p.1 + t • p.2) p.2 =
          f t₁ (p.1 + t₁ • p.2) p.2 +
            ∫ s in t₁..t, boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2 := fun t ht ↦ by
        dsimp only [f]
        rw [hf_mild t (le_trans ht₁.le ht.1), hf_mild t₁ ht₁.le]
        have h01 : IntervalIntegrable
            (fun s ↦ boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 t₁ :=
          hQ_ii t₁ ht₁
        have h1t : IntervalIntegrable
            (fun s ↦ boltzmannCollisionOp B (W.fSt s (p.1 + s • p.2)) p.2) volume t₁ t :=
          hQ_12.mono_set (by
            rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le h12]; exact Set.Icc_subset_Icc le_rfl ht.2)
        linarith [intervalIntegral.integral_add_adjacent_intervals h01 h1t]
      exact integral_derivWithin_comp_of_eq_add_integral_nonneg h12 hβ hQ_12 hu_eq
        (fun t _ ↦ hβ_nn _ _ _)
    intro t₁ ht₁ t₂ ht₂
    rcases le_total t₁ t₂ with h12 | h21
    · exact hstep t₁ t₂ ht₁ h12
    · have h := hstep t₂ t₁ ht₂ h21
      rw [intervalIntegral.integral_symm t₂ t₁]; linarith
  obtain ⟨hInt_R, hZero_R⟩ := transport_dist_eq_zero_of_ae_characteristic_eq
    hU_meas hR_meas hU_loc hR_loc hchar hφ_cd hφ_cs hφ_tsupp
  -- Replace `boltzmannCollisionOp B (W.fSt q.1 q.2.1) q.2.2` by `boltzmannCollisionOp B (f ...)`
  have hcoll_ae := (boltzmannOp_spacetime_congr_ae (B := B) hf_ae_fSt).mono fun _ h ↦ h.2.2.2.2.2
  have hcongr : (fun q : ℝ × (E × E) ↦ U q.1 q.2.1 q.2.2 *
        (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
        R q.1 q.2.1 q.2.2 * φ q) =ᵐ[volume]
      fun q : ℝ × (E × E) ↦ β (f q.1 q.2.1 q.2.2) *
        (deriv (fun s ↦ φ (s, q.2)) q.1 + fderiv ℝ (fun z ↦ φ (q.1, (z, q.2.2))) q.2.1 q.2.2) +
        derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2) *
          boltzmannCollisionOp B (f q.1 q.2.1) q.2.2 * φ q := by
    rw [ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)] at hcoll_ae
    filter_upwards [hcoll_ae] with q hq
    by_cases hmem : q ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))
    · dsimp only [U, R]; rw [hq hmem]
    · have hφ0 : φ q = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hmem (hφ_tsupp h)
      dsimp only [U, R]; rw [hφ0, mul_zero, mul_zero]
  exact ⟨hInt_R.congr hcongr, (integral_congr_ae hcongr).symm.trans hZero_R⟩

/-- **Global DiPerna–Lions Boltzmann Mild and Renormalized Limit Theorem**:
for $d \ge 1$, any admissible collision kernel `B`, and any nonnegative measurable initial datum
`f₀` with finite `boltzmannInitialBound f₀ < ⊤`, there exists a global phase-space density `f`
satisfying every property of a DiPerna–Lions global renormalized Boltzmann trajectory. -/
theorem exists_boltzmann_global_mild_limit {d : ℕ} (hd : 1 ≤ d)
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₀_meas : Measurable (Function.uncurry f₀))
    (hf₀_nn : ∀ x v : EuclideanSpace ℝ (Fin d), 0 ≤ f₀ x v)
    (hf₀_fin : boltzmannInitialBound f₀ < ⊤) :
    let E := EuclideanSpace ℝ (Fin d)
    ∃ f : ℝ → E → E → ℝ,
      (∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ f t x v) ∧
      (∀ t : ℝ, 0 ≤ t → Integrable (fun p : E × E ↦ f t p.1 p.2) volume) ∧
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ →
        eLpNorm (fun p : E × E ↦ f t p.1 p.2 - f t₀ p.1 p.2) 1 volume < ENNReal.ofReal ε) ∧
      (∀ᵐ (q : ℝ × (E × E)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
        Integrable (boltzmannGainInnerIntegrand B (f q.1 q.2.1) q.2.2)
          (volume.prod (sphereSurfaceMeasure d))) ∧
      (∀ᵐ (q : ℝ × (E × E)) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
        Integrable (boltzmannLossInnerIntegrand B (f q.1 q.2.1) q.2.2) volume) ∧
      LocallyIntegrableOn (fun q : ℝ × (E × E) ↦
          boltzmannGainOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (fun q : ℝ × (E × E) ↦
          boltzmannLossOp B (f q.1 q.2.1) q.2.2 / (1 + f q.1 q.2.1 q.2.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
      (∀ β : ℝ → ℝ, IsAdmissibleRenormalizer β →
        ∀ φ : ℝ × (E × E) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
          Integrable (fun q ↦ β (f q.1 q.2.1 q.2.2) *
              (deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2) +
            derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2) *
              boltzmannCollisionOp B (f q.1 q.2.1) q.2.2 * φ q) volume ∧
          (∫ q, (β (f q.1 q.2.1 q.2.2) *
              (deriv (fun s ↦ φ (s, q.2)) q.1 +
                fderiv ℝ (fun x ↦ φ (q.1, (x, q.2.2))) q.2.1 q.2.2) +
            derivWithin β (Set.Ici 0) (f q.1 q.2.1 q.2.2) *
              boltzmannCollisionOp B (f q.1 q.2.1) q.2.2 * φ q)) = 0) ∧
      f 0 = f₀ ∧
      (∀ t : ℝ, 0 ≤ t → (∫ p : E × E, f t p.1 p.2) = ∫ p : E × E, f₀ p.1 p.2) ∧
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun p : E × E ↦ f t p.1 p.2 • p.2) volume ∧
        (∫ p : E × E, f t p.1 p.2 • p.2) = ∫ p : E × E, f₀ p.1 p.2 • p.2) ∧
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun p : E × E ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) volume ∧
        (∫ p : E × E, (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) ≤
          ∫ p : E × E, (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) * f₀ p.1 p.2) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
        Integrable (fun x : E ↦ boltzmannEntropyDissipation B (f s x)) volume) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x : E ∂volume,
        Integrable (fun q : (E × E) × E ↦ B (q.1.1 - q.1.2) q.2 *
          (f s x (elasticPostVel q.1.1 q.1.2 q.2) * f s x (elasticPostVelStar q.1.1 q.1.2 q.2) -
            f s x q.1.1 * f s x q.1.2) *
          Real.log ((f s x (elasticPostVel q.1.1 q.1.2 q.2) *
            f s x (elasticPostVelStar q.1.1 q.1.2 q.2)) / (f s x q.1.1 * f s x q.1.2)))
          ((volume.prod volume).prod (sphereSurfaceMeasure d))) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ᵐ x : E ∂volume,
        ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
          0 < B (q.1.1 - q.1.2) q.2 →
            (f s x (elasticPostVel q.1.1 q.1.2 q.2) *
                f s x (elasticPostVelStar q.1.1 q.1.2 q.2) = 0 ↔
              f s x q.1.1 * f s x q.1.2 = 0)) ∧
      (∀ t : ℝ, 0 ≤ t →
        Integrable (fun p : E × E ↦ f t p.1 p.2 * |Real.log (f t p.1 p.2)|) volume ∧
        0 ≤ phaseBoltzmannEntropyDissipation B (f t) ∧
        IntegrableOn (fun s ↦ phaseBoltzmannEntropyDissipation B (f s)) (Set.Ioc 0 t) volume ∧
        phaseBoltzmannHFunctional (f t) +
            (∫ s in Set.Ioc (0 : ℝ) t, phaseBoltzmannEntropyDissipation B (f s)) ≤
          phaseBoltzmannHFunctional f₀) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨W⟩ := exists_weakBoltzmannLimit hB hf₀_meas hf₀_nn hf₀_fin
  let f := mildCanonicalRep B f₀ W
  have hf_nn : ∀ t : ℝ, 0 ≤ t → ∀ x v, 0 ≤ f t x v := fun t _ x v ↦ by
    dsimp only [f, mildCanonicalRep]; split_ifs
    · exact hf₀_nn x v
    · exact le_max_left 0 _
  have hf_zero : f 0 = f₀ := funext fun x ↦ funext fun v ↦ mildCanonicalRep_zero B f₀ W x v
  have hf_eq_fSt := mildCanonicalRep_ae_eq_fSt hd hB W
  have hf_eq_fT := mildCanonicalRep_ae_eq_fT_all_times hd hB W
  have hgl_st := weakBoltzmannLimit_gain_loss_local_integrable hd hB W
  have hop_st := boltzmannOp_spacetime_congr_ae (B := B) hf_eq_fSt
  have hdiss_fT := weakBoltzmannLimit_dissip_fT hd hB W
  have hslice_fT : ∀ t : ℝ, 0 ≤ t → ∀ᵐ x : E, f t x =ᵐ[volume] W.fT t x := fun t ht ↦ by
    have hprod : (fun p : E × E ↦ f t p.1 p.2) =ᵐ[volume.prod volume] fun p ↦ W.fT t p.1 p.2 := by
      rw [← Measure.volume_eq_prod]; exact hf_eq_fT t ht
    exact Measure.ae_ae_of_ae_prod hprod
  have hD_eq : ∀ t : ℝ, 0 ≤ t →
      phaseBoltzmannEntropyDissipation B (f t) = phaseBoltzmannEntropyDissipation B (W.fT t) :=
    fun t ht ↦ by
      rw [phaseBoltzmannEntropyDissipation_def, phaseBoltzmannEntropyDissipation_def]
      exact integral_congr_ae ((hslice_fT t ht).mono fun _ hx ↦
        (boltzmannDissip_congr_ae' (B := B) hx).2)
  have hH_eq : ∀ t : ℝ, 0 ≤ t →
      phaseBoltzmannHFunctional (f t) = phaseBoltzmannHFunctional (W.fT t) := fun t ht ↦ by
    rw [phaseBoltzmannHFunctional_def, phaseBoltzmannHFunctional_def]
    exact integral_congr_ae ((hf_eq_fT t ht).mono fun p hp ↦ by dsimp only [f] at hp ⊢; rw [hp])
  refine ⟨f, hf_nn, ?_, mildCanonicalRep_continuous_L1 hd hB W, ?_, ?_, ?_, ?_,
    fun β hβ φ hφ1 hφ2 hφ3 ↦ mildCanonicalRep_renormalized_eq hd hB W hβ hφ1 hφ2 hφ3,
    hf_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t ht ↦ (W.mass_eq t ht).1.congr (hf_eq_fT t ht).symm
  · filter_upwards [hgl_st.1, hop_st] with q hq ⟨_, hgi, _, _, _, _⟩
    exact hq.congr hgi.symm
  · filter_upwards [hgl_st.2.1, hop_st] with q hq ⟨_, _, hli, _, _, _⟩
    exact hq.congr hli.symm
  · refine hgl_st.2.2.1.congr ?_
    filter_upwards [hop_st] with q ⟨hfq, _, _, hgp, _, _⟩
    dsimp only [f]; rw [hfq, hgp]
  · refine hgl_st.2.2.2.congr ?_
    filter_upwards [hop_st] with q ⟨hfq, _, _, _, hlp, _⟩
    dsimp only [f]; rw [hfq, hlp]
  · intro t ht
    rw [integral_congr_ae (hf_eq_fT t ht), (W.mass_eq t ht).2]
  · intro t ht
    have hcongr : (fun p : E × E ↦ f t p.1 p.2 • p.2) =ᵐ[volume]
        fun p : E × E ↦ W.fT t p.1 p.2 • p.2 :=
      (hf_eq_fT t ht).mono fun p hp ↦ by dsimp only [f] at hp ⊢; rw [hp]
    exact ⟨(W.mom_eq t ht).1.congr hcongr.symm,
      (integral_congr_ae hcongr).trans (W.mom_eq t ht).2⟩
  · intro t ht
    have hcongr : (fun p : E × E ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * f t p.1 p.2) =ᵐ[volume]
        fun p : E × E ↦ (‖p.1 - t • p.2‖ ^ 2 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2 :=
      (hf_eq_fT t ht).mono fun p hp ↦ by dsimp only [f] at hp ⊢; rw [hp]
    exact ⟨(W.gal_le t ht).1.congr hcongr.symm,
      (integral_congr_ae hcongr).trans_le (W.gal_le t ht).2⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdiss_fT.1] with s hs hsp
    exact hsp.congr ((hslice_fT s hs.le).mono fun _ hx ↦
      (boltzmannDissip_congr_ae' (B := B) hx).2.symm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdiss_fT.2.1] with s hs hsi
    filter_upwards [hsi, hslice_fT s hs.le] with _ hxi hx
    exact hxi.congr ((boltzmannDissip_congr_ae' (B := B) hx).1.mono fun _ ⟨e1, e2, e3, e4⟩ ↦ by
      dsimp only; rw [e1, e2, e3, e4])
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hdiss_fT.2.2.1] with s hs hsz
    filter_upwards [hsz, hslice_fT s hs.le] with _ hzx hx
    filter_upwards [hzx, (boltzmannDissip_congr_ae' (B := B) hx).1] with _ hzq ⟨e1, e2, e3, e4⟩
    intro hBpos; rw [e1, e2, e3, e4]; exact hzq hBpos
  · intro t ht
    obtain ⟨hDn, hDi, hHle⟩ := weakBoltzmannLimit_H_inequality hd hB W ht
    have hlog_congr : (fun p : E × E ↦ f t p.1 p.2 * |Real.log (f t p.1 p.2)|) =ᵐ[volume]
        fun p : E × E ↦ W.fT t p.1 p.2 * |Real.log (W.fT t p.1 p.2)| :=
      (hf_eq_fT t ht).mono fun p hp ↦ by dsimp only [f] at hp ⊢; rw [hp]
    have hD_Ioc : (fun s ↦ phaseBoltzmannEntropyDissipation B (f s)) =ᵐ[volume.restrict
        (Set.Ioc (0 : ℝ) t)] fun s ↦ phaseBoltzmannEntropyDissipation B (W.fT s) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hD_eq s hs.1.le
    refine ⟨(W.llogl_int t ht).congr hlog_congr.symm, (hD_eq t ht).symm ▸ hDn,
      hDi.congr hD_Ioc.symm, ?_⟩
    rw [hH_eq t ht, integral_congr_ae hD_Ioc]
    exact hHle

end GlobalMildLimitTheorem

end MeasureTheory
