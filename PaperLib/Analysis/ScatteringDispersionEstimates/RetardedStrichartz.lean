module

public import PaperLib.Analysis.ScatteringDispersionEstimates.ChristKiselev
public import PaperLib.Analysis.ScatteringDispersionEstimates.MixedNormDuality

import TauCeti.Analysis.PDE.Schrodinger.Dispersive
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Two-Pair Retarded Strichartz Estimates and Rescaled Schrödinger Evolutions

This module combines direct mixed-norm homogeneous Strichartz estimates
(`PaperLib.Analysis.ScatteringDispersionEstimates.MixedNormDuality`) with the Christ–Kiselev
retarded integral lemma (`PaperLib.Analysis.ScatteringDispersionEstimates.ChristKiselev`) and
Bochner–Minkowski integration along $L^1_t L^2_x$ forcing to establish full two-pair retarded
inhomogeneous Strichartz estimates, together with concrete multi-dimensional specializations for
the rescaled free Schrödinger propagator $t \mapsto S(\gamma t) = \exp(i \gamma t \Delta)$
($\gamma \neq 0$) across all non-endpoint $(d / 2)$-admissible exponent pairs and the energy pair
$(\infty, 2)$.

## Main declarations

* `TauCeti.eLpNorm_mixed_apply_retarded_le_lintegral`: Bochner–Minkowski mixed-norm bound for
  retarded set integrals $t \mapsto U(t) \int_{I \cap (-\infty, t)} g(s)\, ds$ against a
  homogeneous bound on $U$.
* `TauCeti.HasDispersiveDecay.exists_eLpNorm_mixed_retarded_le`: abstract two-pair forward retarded
  inhomogeneous Strichartz estimate on $I \cap (-\infty, t)$ for any measurable
  $I \subseteq \mathbb{R}$, covering all $\sigma$-admissible pairs $(q_1, r_1)$
  ($2 < q_1 \le \infty$, $r_1 < \infty$) and $(q_2, r_2)$ ($2 < q_2 \le \infty$).
* `TauCeti.HasDispersiveDecay.exists_eLpNorm_mixed_retarded_intervalIntegral_le`: abstract two-pair
  oriented retarded Duhamel Strichartz estimate for $t \mapsto \int_{t_0}^t U(t) U(s)^* F(s)\, ds$
  on any measurable order-connected time domain $I \subseteq \mathbb{R}$ containing $t_0$.
* `TauCeti.hasDispersiveDecay_schrodingerPropagator_mul`: dispersive decay of rate $d / 2$ for the
  rescaled free Schrödinger propagator $t \mapsto S(\gamma t)$ ($\gamma \neq 0$).
* `TauCeti.exists_eLpNorm_mixed_schrodingerPropagator_mul_le_of_admissible`: direct mixed-norm
  homogeneous Strichartz estimate for $t \mapsto S(\gamma (t - t_0)) f$ on any measurable subset
  $I \subseteq \mathbb{R}$ at all $(d / 2)$-admissible pairs with $2 < q \le \infty$ and
  $r < \infty$ (including $(\infty, 2)$).
* `TauCeti.exists_eLpNorm_mixed_retarded_schrodingerPropagator_mul_le_of_admissible`: two-pair
  retarded Duhamel Strichartz estimate for $t \mapsto \int_{t_0}^t S(\gamma (t - s)) F(s)\, ds$ on
  any measurable order-connected $I \subseteq \mathbb{R}$ containing $t_0$, across all
  $(d / 2)$-admissible pairs $(q_1, r_1)$ ($2 < q_1 \le \infty$, $r_1 < \infty$) and $(q_2, r_2)$
  ($2 < q_2 \le \infty$).
* `TauCeti.schrodingerPropagator_strichartz_nonvacuous_witness`: non-vacuity witness on $\mathbb{R}$
  using the indicator of $(0, 1)$.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct Topology

namespace TauCeti

/-! ### Continuity of retarded integrals and Bochner–Minkowski bound for `L¹_t L²_x` forcing -/

section BochnerMinkowski

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Continuity of the retarded Bochner integral `t ↦ ∫ s in I ∩ Iio t, g s` whenever `g` is
integrable on `I`. -/
private theorem continuous_setIntegral_inter_Iio {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} {g : ℝ → E} (hg : IntegrableOn g I volume) :
    Continuous fun t : ℝ ↦ ∫ s in I ∩ Iio t, g s := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  have hrew (S : Set ℝ) (hS : MeasurableSet S) :
      ∫ s in I ∩ S, g s = ∫ s in I, S.indicator g s := by
    rw [integral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]
  rw [ContinuousAt]
  simp_rw [hrew _ measurableSet_Iio]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
    (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Iio)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun s ↦ by
      by_cases hs : s ∈ Iio t <;> simp [hs])
    hg.norm ?_
  have hne_ae : ∀ᵐ s ∂(volume.restrict I), s ≠ t₀ := by
    have hvol : (volume.restrict I) {t₀} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton t₀)]
      exact measure_mono_null inter_subset_left (by simp)
    exact ae_iff.2 (by simp [hvol])
  filter_upwards [hne_ae] with s hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioi_mem_nhds hlt) fun t ht ↦ by
      dsimp only; rw [Set.indicator_of_mem hlt, Set.indicator_of_mem ht])
  · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Iio_mem_nhds hgt) fun t ht ↦ by
      dsimp only
      rw [Set.indicator_of_notMem (not_lt_of_gt hgt), Set.indicator_of_notMem (not_lt_of_gt ht)])

/-- Finite triangle inequality for `eLpNorm · r μ` on `Lp ℂ 2 μ` over a `Finset` when `1 ≤ r`. -/
private theorem eLpNorm_Lp_finset_sum_le {ι : Type*} (s : Finset ι) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (v : ι → Lp ℂ 2 μ) :
    eLpNorm ((∑ i ∈ s, v i : Lp ℂ 2 μ) : X → ℂ) r μ ≤ ∑ i ∈ s, eLpNorm (v i) r μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := eLpNorm_add_le (f := (v a : X → ℂ))
      (g := ((∑ i ∈ s, v i : Lp ℂ 2 μ) : X → ℂ)) (p := r) (μ := μ) hr
    exact ((eLpNorm_congr_ae (Lp.coeFn_add _ _)).le.trans hadd).trans (add_le_add_right ih _)

/-- Pointwise lower-semicontinuity Fatou lemma for `eLpNorm · q ν` of `ℝ≥0∞`-valued functions:
if `f x ≤ liminf_n g_n x` a.e. and `eLpNorm (g_n) q ν ≤ C_n` with `C_n → K`, then
`eLpNorm f q ν ≤ K` for every `0 ≤ q ≤ ∞`. -/
private theorem eLpNorm_ennreal_le_of_ae_le_liminf {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {q : ℝ≥0∞} {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) {g : ℕ → α → ℝ≥0∞}
    (hg : ∀ n, AEMeasurable (g n) ν) {C : ℕ → ℝ≥0∞} {K : ℝ≥0∞}
    (hle_liminf : ∀ᵐ x ∂ν, f x ≤ atTop.liminf (fun n ↦ g n x))
    (hbound : ∀ n, eLpNorm (g n) q ν ≤ C n) (htend : Tendsto C atTop (𝓝 K)) :
    eLpNorm f q ν ≤ K := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero hf.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hf.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    have hae_le (n : ℕ) : ∀ᵐ x ∂ν, g n x ≤ C n := by
      have hb := hbound n
      rw [eLpNorm_exponent_top (hg n).aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm] at hb
      simp only [eNorm_eq_self] at hb
      exact (ENNReal.ae_le_essSup (g n)).mono fun _ h ↦ h.trans hb
    have hall : ∀ᵐ x ∂ν, ∀ n, g n x ≤ C n := ae_all_iff.2 hae_le
    refine essSup_le_of_ae_le K ?_
    filter_upwards [hle_liminf, hall] with x hlim hx
    exact hlim.trans ((liminf_le_liminf (Eventually.of_forall hx)).trans_eq htend.liminf_eq)
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [← ENNReal.rpow_le_rpow_iff hqr, eLpNorm_rpow_eq_lintegral hq0 hq_top hf]
    have hae_pow : ∀ᵐ x ∂ν, f x ^ q.toReal ≤ atTop.liminf (fun n ↦ g n x ^ q.toReal) := by
      filter_upwards [hle_liminf] with x hx
      calc f x ^ q.toReal ≤ (atTop.liminf fun n ↦ g n x) ^ q.toReal :=
            ENNReal.rpow_le_rpow hx hqr.le
        _ ≤ atTop.liminf fun n ↦ g n x ^ q.toReal := by
            refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
            rw [le_liminf_iff']
            intro z hz
            have hz_lt : z ^ q.toReal⁻¹ < atTop.liminf fun n ↦ g n x := by
              have hlt : z < (atTop.liminf fun n ↦ g n x) ^ q.toReal := hz.trans hy
              have hpow := (ENNReal.rpow_lt_rpow_iff (inv_pos.2 hqr)).2 hlt
              rwa [ENNReal.rpow_rpow_inv hqr.ne'] at hpow
            have hev_z : ∀ᶠ n in atTop, z ^ q.toReal⁻¹ ≤ g n x := by
              have hself : (atTop.liminf fun n ↦ g n x) ≤ atTop.liminf fun n ↦ g n x := le_rfl
              rw [le_liminf_iff'] at hself
              exact hself (z ^ q.toReal⁻¹) hz_lt
            exact hev_z.mono fun n hn ↦ by
              have := ENNReal.rpow_le_rpow hn hqr.le
              rwa [ENNReal.rpow_inv_rpow hqr.ne'] at this
    calc ∫⁻ x, f x ^ q.toReal ∂ν
        ≤ ∫⁻ x, atTop.liminf (fun n ↦ g n x ^ q.toReal) ∂ν := lintegral_mono_ae hae_pow
      _ ≤ atTop.liminf fun n ↦ ∫⁻ x, g n x ^ q.toReal ∂ν :=
          lintegral_liminf_le' fun n ↦ (hg n).pow_const _
      _ ≤ atTop.liminf fun n ↦ C n ^ q.toReal := by
          refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
          rw [← eLpNorm_rpow_eq_lintegral hq0 hq_top (hg n)]
          exact ENNReal.rpow_le_rpow (hbound n) hqr.le
      _ = K ^ q.toReal := ((ENNReal.continuous_rpow_const.tendsto K).comp htend).liminf_eq

/-- **Bochner–Minkowski mixed-norm bound for retarded integrals.** If a family of continuous linear
operators `U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` satisfies the homogeneous mixed-norm bound
`‖t ↦ ‖U t v‖_{L^{r₁}(μ)}‖_{L^{q₁}(I)} ≤ K * ‖v‖ₑ` (`1 ≤ q₁ ≤ ∞`, `1 ≤ r₁ ≤ ∞`), then for any
`g : ℝ → Lp ℂ 2 μ` integrable on `I`,
`‖t ↦ ‖U t (∫ s in I ∩ Iio t, g s)‖_{L^{r₁}(μ)}‖_{L^{q₁}(I)} ≤ K * ∫⁻ s in I, ‖g s‖ₑ`. -/
theorem eLpNorm_mixed_apply_retarded_le_lintegral {q₁ r₁ : ℝ≥0∞} (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    {I : Set ℝ} {K : ℝ≥0∞}
    (hK : ∀ v : Lp ℂ 2 μ,
      eLpNorm (fun t ↦ eLpNorm (U t v) r₁ μ) q₁ (volume.restrict I) ≤ K * ‖v‖ₑ)
    {g : ℝ → Lp ℂ 2 μ} (hg : IntegrableOn g I volume) :
    eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, g s)) r₁ μ) q₁ (volume.restrict I) ≤
      K * ∫⁻ s in I, ‖g s‖ₑ := by
  set ν : Measure ℝ := volume.restrict I
  rcases eq_or_ne (∫⁻ s, ‖g s‖ₑ ∂ν) 0 with hg0 | hg_pos
  · have hae0 : ∀ᵐ s ∂ν, g s = 0 := by
      have h1 := (lintegral_eq_zero_iff' hg.aestronglyMeasurable.eNorm).1 hg0
      filter_upwards [h1] with s hs
      exact eNorm_eq_zero.1 hs
    have hint0 (t : ℝ) : ∫ s in I ∩ Iio t, g s = 0 := by
      refine integral_eq_zero_of_ae ?_
      exact ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hae0
    have hlhs : (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, g s)) r₁ μ) = 0 := by
      ext t
      rw [hint0 t, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      rfl
    rw [hlhs, eLpNorm_zero]
    exact zero_le
  rcases eq_or_ne K ∞ with rfl | hK_ne_top
  · rw [ENNReal.top_mul hg_pos]
    exact le_top
  have hstep_simple (ψ : SimpleFunc ℝ (Lp ℂ 2 μ)) (hψ : Integrable ψ ν) :
      eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ψ s)) r₁ μ) q₁ ν ≤
        K * ∫⁻ s, ‖ψ s‖ₑ ∂ν := by
    have hψ_meas_ret : AEStronglyMeasurable
        (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ψ s)) r₁ μ) ν :=
      ((aestronglyMeasurable_clm_apply (fun x ↦ (hU_meas x).restrict)
        (continuous_setIntegral_inter_Iio hψ).aestronglyMeasurable).aemeasurable_eLpNorm_Lp
          .rfl r₁).aestronglyMeasurable
    have hpoint (t : ℝ) :
        eLpNorm (U t (∫ s in I ∩ Iio t, ψ s)) r₁ μ ≤
          ∑ v ∈ ψ.range, ν (ψ ⁻¹' {v}) * eLpNorm (U t v) r₁ μ := by
      have hνB : (volume : Measure ℝ).restrict (I ∩ Iio t) = ν.restrict (Iio t) := by
        rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_comm]
      have hint_sum : ∫ s in I ∩ Iio t, ψ s =
          ∑ v ∈ ψ.range, ((ν.restrict (Iio t)).real (ψ ⁻¹' {v})) • v := by
        rw [hνB]
        exact SimpleFunc.integral_eq_sum ψ hψ.restrict
      rw [hint_sum, map_sum]
      refine (eLpNorm_Lp_finset_sum_le ψ.range hr₁ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
      rw [ContinuousLinearMap.map_smul_of_tower]
      have hsmul : eLpNorm ((((ν.restrict (Iio t)).real (ψ ⁻¹' {v})) • U t v : Lp ℂ 2 μ) : X → ℂ)
          r₁ μ = ‖(ν.restrict (Iio t)).real (ψ ⁻¹' {v})‖ₑ * eLpNorm (U t v) r₁ μ := by
        have hcoe := Lp.coeFn_smul ((ν.restrict (Iio t)).real (ψ ⁻¹' {v})) (U t v)
        rw [eLpNorm_congr_ae hcoe]
        exact eLpNorm_const_smul ((ν.restrict (Iio t)).real (ψ ⁻¹' {v})) (U t v : X → ℂ) r₁ μ
      rw [hsmul]
      gcongr
      rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def]
      exact ENNReal.ofReal_toReal_le.trans (Measure.restrict_apply_le _ _)
    have hsum_fn :
        (∑ v ∈ ψ.range, fun t ↦ ν (ψ ⁻¹' {v}) * eLpNorm (U t v) r₁ μ) =
          fun t ↦ ∑ v ∈ ψ.range, ν (ψ ⁻¹' {v}) * eLpNorm (U t v) r₁ μ := by
      funext t; simp
    have hlint_ψ : ∑ v ∈ ψ.range, ν (ψ ⁻¹' {v}) * ‖v‖ₑ = ∫⁻ s, ‖ψ s‖ₑ ∂ν := by
      have hmap : ∫⁻ s, ‖ψ s‖ₑ ∂ν = (ψ.map (fun v : Lp ℂ 2 μ ↦ ‖v‖ₑ)).lintegral ν :=
        SimpleFunc.lintegral_eq_lintegral (ψ.map (fun v : Lp ℂ 2 μ ↦ ‖v‖ₑ)) ν
      rw [hmap, SimpleFunc.map_lintegral]
      exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
    calc eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ψ s)) r₁ μ) q₁ ν
        ≤ eLpNorm (fun t ↦ ∑ v ∈ ψ.range, ν (ψ ⁻¹' {v}) * eLpNorm (U t v) r₁ μ) q₁ ν :=
            eLpNorm_mono_eNorm hψ_meas_ret fun t ↦ by simpa only [eNorm_eq_self] using hpoint t
      _ ≤ ∑ v ∈ ψ.range, eLpNorm (fun t ↦ ν (ψ ⁻¹' {v}) * eLpNorm (U t v) r₁ μ) q₁ ν := by
            rw [← hsum_fn]
            exact eLpNorm_sum_le hq₁
      _ = ∑ v ∈ ψ.range, ν (ψ ⁻¹' {v}) * eLpNorm (fun t ↦ eLpNorm (U t v) r₁ μ) q₁ ν := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            exact eLpNorm_const_mul_ennreal
              ((hU_meas v).restrict.aemeasurable_eLpNorm_Lp .rfl r₁).aestronglyMeasurable
      _ ≤ ∑ v ∈ ψ.range, ν (ψ ⁻¹' {v}) * (K * ‖v‖ₑ) :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_right (hK v) _
      _ = K * ∑ v ∈ ψ.range, ν (ψ ⁻¹' {v}) * ‖v‖ₑ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [mul_left_comm]
      _ = K * ∫⁻ s, ‖ψ s‖ₑ ∂ν := by rw [hlint_ψ]
  have hd : hg.toL1 g ∈ closure (Set.range ((↑) : Lp.simpleFunc (Lp ℂ 2 μ) 1 ν →
      Lp (Lp ℂ 2 μ) 1 ν)) :=
    (Lp.simpleFunc.denseRange (E := Lp ℂ 2 μ) (μ := ν) ENNReal.one_ne_top) (hg.toL1 g)
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 hd
  choose φ hφ using hu_mem
  let ψ (n : ℕ) : SimpleFunc ℝ (Lp ℂ 2 μ) := Lp.simpleFunc.toSimpleFunc (φ n)
  have hψ_ae (n : ℕ) : (ψ n : ℝ → Lp ℂ 2 μ) =ᵐ[ν] (u n : ℝ → Lp ℂ 2 μ) := by
    rw [← hφ n]
    exact Lp.simpleFunc.toSimpleFunc_eq_toFun (φ n)
  have hψ_int (n : ℕ) : Integrable (ψ n) ν :=
    memLp_one_iff_integrable.1 (Lp.simpleFunc.memLp (φ n))
  have hdist_tend : Tendsto (fun n ↦ ∫⁻ s, ‖ψ n s - g s‖ₑ ∂ν) atTop (𝓝 0) := by
    have hnorm_tend : Tendsto (fun n ↦ ‖u n - hg.toL1 g‖ₑ) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ‖(0 : Lp (Lp ℂ 2 μ) 1 ν)‖ₑ := by simp
      rw [h0]
      exact (Continuous.tendsto continuous_eNorm _).comp
        (by simpa [sub_self] using hu_tend.sub (tendsto_const_nhds (x := hg.toL1 g)))
    refine hnorm_tend.congr fun n ↦ ?_
    rw [Lp.eNorm_def]
    have hsub_ae : ((u n - hg.toL1 g : Lp (Lp ℂ 2 μ) 1 ν) : ℝ → Lp ℂ 2 μ) =ᵐ[ν]
        ⇑(ψ n) - g := by
      filter_upwards [Lp.coeFn_sub (u n) (hg.toL1 g), hψ_ae n, hg.coeFn_toL1] with s h1 h2 h3
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
    rw [eLpNorm_congr_ae hsub_ae,
      eLpNorm_one_eq_lintegral_eNorm ((hψ_int n).aestronglyMeasurable.sub hg.aestronglyMeasurable)]
    rfl
  have hψ_lint_tend : Tendsto (fun n ↦ ∫⁻ s, ‖ψ n s‖ₑ ∂ν) atTop (𝓝 (∫⁻ s, ‖g s‖ₑ ∂ν)) := by
    have h1 : Tendsto (fun n ↦ ‖u n‖ₑ) atTop (𝓝 ‖hg.toL1 g‖ₑ) :=
      (Continuous.tendsto continuous_eNorm _).comp hu_tend
    have hrew_n (n : ℕ) : ‖u n‖ₑ = ∫⁻ s, ‖ψ n s‖ₑ ∂ν := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (hψ_ae n).symm,
        eLpNorm_one_eq_lintegral_eNorm (hψ_int n).aestronglyMeasurable]
    have hrew_g : ‖hg.toL1 g‖ₑ = ∫⁻ s, ‖g s‖ₑ ∂ν := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae hg.coeFn_toL1,
        eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    simpa only [hrew_n, hrew_g] using h1
  have hU_tend (t : ℝ) :
      Tendsto (fun n ↦ U t (∫ s in I ∩ Iio t, ψ n s)) atTop
        (𝓝 (U t (∫ s in I ∩ Iio t, g s))) := by
    refine ((U t).continuous.tendsto _).comp ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have henorm_zero : Tendsto (fun n ↦ ‖(∫ s in I ∩ Iio t, ψ n s) -
        (∫ s in I ∩ Iio t, g s)‖ₑ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tend
        (fun _ ↦ zero_le) fun n ↦ ?_
      rw [← integral_sub
        ((hψ_int n).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
        (hg.mono_set inter_subset_left)]
      exact (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl)
    have hreal : Tendsto (fun n ↦ (‖(∫ s in I ∩ Iio t, ψ n s) -
        (∫ s in I ∩ Iio t, g s)‖ₑ).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henorm_zero
    refine hreal.congr fun n ↦ ?_
    rw [dist_eq_norm, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  have hliminf_le (t : ℝ) :
      eLpNorm (U t (∫ s in I ∩ Iio t, g s)) r₁ μ ≤
        atTop.liminf (fun n ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ψ n s)) r₁ μ) := by
    have hlsc : LowerSemicontinuous (fun w : Lp ℂ 2 μ ↦ eLpNorm w r₁ μ) :=
      lowerSemicontinuous_eLpNorm_Lp .rfl r₁
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rw [le_liminf_iff']
    intro z hz
    have hev : ∀ᶠ w : Lp ℂ 2 μ in 𝓝 (U t (∫ s in I ∩ Iio t, g s)), c < eLpNorm w r₁ μ :=
      hlsc _ c hc
    exact ((hU_tend t).eventually hev).mono fun n hn ↦ hz.le.trans hn.le
  have hg_ret_meas :
      AEMeasurable (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, g s)) r₁ μ) ν :=
    (aestronglyMeasurable_clm_apply (fun x ↦ (hU_meas x).restrict)
      (continuous_setIntegral_inter_Iio hg).aestronglyMeasurable).aemeasurable_eLpNorm_Lp .rfl r₁
  have hψ_ret_meas (n : ℕ) :
      AEMeasurable (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ψ n s)) r₁ μ) ν :=
    (aestronglyMeasurable_clm_apply (fun x ↦ (hU_meas x).restrict)
      (continuous_setIntegral_inter_Iio (hψ_int n)).aestronglyMeasurable).aemeasurable_eLpNorm_Lp
        .rfl r₁
  have hK_tend :
      Tendsto (fun n ↦ K * ∫⁻ s, ‖ψ n s‖ₑ ∂ν) atTop (𝓝 (K * ∫⁻ s, ‖g s‖ₑ ∂ν)) :=
    ENNReal.Tendsto.const_mul hψ_lint_tend (Or.inr hK_ne_top)
  exact eLpNorm_ennreal_le_of_ae_le_liminf hg_ret_meas hψ_ret_meas (ae_of_all _ hliminf_le)
    (fun n ↦ hstep_simple (ψ n) (hψ_int n)) hK_tend

end BochnerMinkowski

/-! ### Abstract two-pair retarded inhomogeneous Strichartz estimates -/

section AbstractRetarded

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private theorem enorm_normed_mul_le {E : Type*} [NormedAddCommGroup E] {x y : E} {M : ℝ≥0}
    (h : ‖x‖ ≤ (M : ℝ) * ‖y‖) : ‖x‖ₑ ≤ (M : ℝ≥0∞) * ‖y‖ₑ := by
  have hnn : ‖x‖₊ ≤ M * ‖y‖₊ := by exact_mod_cast h
  simpa only [eNorm_eq_nnNorm, ENNReal.coe_mul] using ENNReal.coe_le_coe.2 hnn

/-- Unified homogeneous mixed-norm bound on `I ⊆ ℝ` for a dispersive family `U` at any
`σ`-admissible pair `(q₁, r₁)` with `2 < q₁` and `r₁ ≠ ∞` (covering both non-endpoint pairs
`2 < q₁ < ∞, r₁ < ∞` and the energy pair `(∞, 2)`). -/
theorem HasDispersiveDecay.exists_eLpNorm_mixed_apply_restrict_le {σ : ℝ} {M₀ M₁ : ℝ≥0}
    {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q₁ r₁ : ℝ≥0∞} (hq₁ : 2 < q₁) (hr₁_top : r₁ ≠ ∞)
    (hadm₁ : IsStrichartzAdmissible σ q₁ r₁) :
    ∃ C₁ : ℝ≥0, ∀ (I : Set ℝ) (v : Lp ℂ 2 μ),
      eLpNorm (fun t ↦ eLpNorm (U t v) r₁ μ) q₁ (volume.restrict I) ≤ C₁ * ‖v‖ₑ := by
  rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
  · obtain ⟨-, rfl⟩ := isStrichartzAdmissible_top_left_iff.1 hadm₁
    refine ⟨M₁, fun I v ↦ ?_⟩
    have hm : AEStronglyMeasurable (fun t ↦ eLpNorm (U t v) 2 μ) (volume.restrict I) :=
      ((hU_meas v).restrict.aemeasurable_eLpNorm_Lp .rfl 2).aestronglyMeasurable
    rw [eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ ?_)
    rw [eNorm_eq_self, ← Lp.eNorm_def]
    exact enorm_normed_mul_le
      (((U t).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hU.norm_le t) (norm_nonneg v)))
  · set q₁₀ : ℝ≥0 := q₁.toNNReal
    have hq₁_coe : (q₁₀ : ℝ≥0∞) = q₁ := ENNReal.coe_toNNReal hq₁_top
    have hq₁₀ : 2 < q₁₀ := by rw [← hq₁_coe] at hq₁; exact_mod_cast hq₁
    have hr₁_one : 1 ≤ r₁ := one_le_two.trans hadm₁.two_le_space
    have : r₁.conjExponent.HolderConjugate r₁ :=
      (ENNReal.HolderConjugate.conjExponent hr₁_one).symm
    obtain ⟨C₁, hC₁⟩ := hU.exists_eLpNorm_mixed_apply_le hU_adj_meas
      (r' := r₁.conjExponent) hq₁₀ hr₁_top (hq₁_coe.symm ▸ hadm₁)
    refine ⟨C₁, fun I v ↦ ?_⟩
    rw [← hq₁_coe]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC₁ v (hU_meas v))

/-- **Abstract two-pair forward retarded inhomogeneous Strichartz estimate.** Let `U` have
dispersive decay of rate `σ` on a σ-finite space `(X, μ)`, let `(q₁, r₁)` be a `σ`-admissible pair
with `2 < q₁ ≤ ∞` and `r₁ < ∞`, and let `(q₂, r₂)` be a `σ`-admissible pair with `2 < q₂ ≤ ∞` and
Hölder conjugates `p₂` of `q₂` and `r₂'` of `r₂`. Then there exists `C : ℝ≥0` such that for every
measurable set `I ⊆ ℝ` and every almost everywhere strongly measurable `F : ℝ → L²(X, μ)` with
`s ↦ (U s)† (F s)` integrable on `I`,
`‖t ↦ ‖U t (∫ s in I ∩ Iio t, (U s)† (F s))‖_{L^{r₁}(μ)}‖_{L^{q₁}(I)}
  ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}(μ)}`. -/
theorem HasDispersiveDecay.exists_eLpNorm_mixed_retarded_le {σ : ℝ} {M₀ M₁ : ℝ≥0}
    {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q₁ r₁ : ℝ≥0∞} (hq₁ : 2 < q₁) (hr₁_top : r₁ ≠ ∞)
    (hadm₁ : IsStrichartzAdmissible σ q₁ r₁)
    {p₂ q₂ r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) [p₂.HolderConjugate q₂] [r₂'.HolderConjugate r₂]
    (hadm₂ : IsStrichartzAdmissible σ q₂ r₂) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), MeasurableSet I → ∀ F : ℝ → Lp ℂ 2 μ,
      AEStronglyMeasurable F volume →
      IntegrableOn (fun s ↦ ((U s)†) (F s)) I volume →
      eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) r₁ μ) q₁
          (volume.restrict I) ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
  have hr₁_one : 1 ≤ r₁ := one_le_two.trans hadm₁.two_le_space
  have hq₁_one : 1 ≤ q₁ := one_le_two.trans hq₁.le
  rcases eq_or_ne q₂ ∞ with rfl | hq₂_top
  · obtain ⟨-, rfl⟩ := isStrichartzAdmissible_top_left_iff.1 hadm₂
    have hp₂_eq : p₂ = 1 := ENNReal.HolderConjugate.unique ∞ p₂ 1
    have hr₂'_eq : r₂' = 2 := by
      have : (2 : ℝ≥0∞).HolderConjugate 2 := NNReal.HolderConjugate.two_two.coe_ennreal
      exact ENNReal.HolderConjugate.unique 2 r₂' 2
    subst hp₂_eq hr₂'_eq
    obtain ⟨C₁, hC₁⟩ :=
      hU.exists_eLpNorm_mixed_apply_restrict_le hU_meas hU_adj_meas hq₁ hr₁_top hadm₁
    refine ⟨C₁ * M₁, fun I _ F hF hUF ↦ ?_⟩
    have hb := eLpNorm_mixed_apply_retarded_le_lintegral hq₁_one hr₁_one hU_meas (hC₁ I) hUF
    refine hb.trans ?_
    have hnorm_le (s : ℝ) : ‖((U s)†) (F s)‖ₑ ≤ (M₁ : ℝ≥0∞) * eLpNorm (F s) 2 μ := by
      have hle : ‖((U s)†) (F s)‖ ≤ (M₁ : ℝ) * ‖F s‖ := by
        calc ‖((U s)†) (F s)‖ ≤ ‖(U s)†‖ * ‖F s‖ := ((U s)†).le_opNorm (F s)
          _ = ‖U s‖ * ‖F s‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ ≤ (M₁ : ℝ) * ‖F s‖ := mul_le_mul_of_nonneg_right (hU.norm_le s) (norm_nonneg _)
      rw [← Lp.eNorm_def]
      exact enorm_normed_mul_le hle
    have hF_meas2 : AEStronglyMeasurable (fun s ↦ eLpNorm (F s) 2 μ) (volume.restrict I) :=
      (hF.restrict.aemeasurable_eLpNorm_Lp .rfl 2).aestronglyMeasurable
    have hlint : ∫⁻ s in I, ‖((U s)†) (F s)‖ₑ ≤
        (M₁ : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 (volume.restrict I) := by
      calc ∫⁻ s in I, ‖((U s)†) (F s)‖ₑ
          ≤ ∫⁻ s in I, (M₁ : ℝ≥0∞) * eLpNorm (F s) 2 μ := lintegral_mono hnorm_le
        _ = (M₁ : ℝ≥0∞) * ∫⁻ s in I, eLpNorm (F s) 2 μ :=
            lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ = (M₁ : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 (volume.restrict I) := by
            rw [eLpNorm_one_eq_lintegral_eNorm hF_meas2]
            simp only [eNorm_eq_self]
    calc (C₁ : ℝ≥0∞) * ∫⁻ s in I, ‖((U s)†) (F s)‖ₑ
        ≤ (C₁ : ℝ≥0∞) * ((M₁ : ℝ≥0∞) *
            eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 (volume.restrict I)) :=
          mul_le_mul_right hlint _
      _ = ((C₁ * M₁ : ℝ≥0) : ℝ≥0∞) *
            eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 (volume.restrict I) := by
          rw [ENNReal.coe_mul, mul_assoc]
  set q₂₀ : ℝ≥0 := q₂.toNNReal
  have hq₂_coe : (q₂₀ : ℝ≥0∞) = q₂ := ENNReal.coe_toNNReal hq₂_top
  have hq₂₀ : 2 < q₂₀ := by rw [← hq₂_coe] at hq₂; exact_mod_cast hq₂
  have hp₂_top : p₂ ≠ ∞ := by
    rintro rfl
    have hq₂_one : q₂ = 1 := ENNReal.HolderConjugate.unique ∞ q₂ 1
    rw [hq₂_one] at hq₂
    norm_num at hq₂
  set p₂₀ : ℝ≥0 := p₂.toNNReal
  have hp₂_coe : (p₂₀ : ℝ≥0∞) = p₂ := ENNReal.coe_toNNReal hp₂_top
  have hpq₂₀ : p₂₀.HolderConjugate q₂₀ := by
    rw [← ENNReal.holderConjugate_coe_iff, hp₂_coe, hq₂_coe]
    infer_instance
  have hadm₂₀ : IsStrichartzAdmissible σ (q₂₀ : ℝ≥0∞) r₂ := hq₂_coe.symm ▸ hadm₂
  rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
  · obtain ⟨-, rfl⟩ := isStrichartzAdmissible_top_left_iff.1 hadm₁
    obtain ⟨C₂, hC₂⟩ := hU.exists_enorm_integral_adjoint_le (r' := r₂') hq₂₀ hpq₂₀ hadm₂₀
    refine ⟨M₁ * C₂, fun I hI F hF hUF ↦ ?_⟩
    have hm_ret : AEStronglyMeasurable
        (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) 2 μ) (volume.restrict I) :=
      ((aestronglyMeasurable_clm_apply (fun x ↦ (hU_meas x).restrict)
        (continuous_setIntegral_inter_Iio hUF).aestronglyMeasurable).aemeasurable_eLpNorm_Lp
          .rfl 2).aestronglyMeasurable
    rw [eLpNorm_exponent_top hm_ret]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun t ↦ ?_)
    rw [eNorm_eq_self, ← Lp.eNorm_def]
    have hnorm_U : ‖U t (∫ s in I ∩ Iio t, ((U s)†) (F s))‖ₑ ≤
        (M₁ : ℝ≥0∞) * ‖∫ s in I ∩ Iio t, ((U s)†) (F s)‖ₑ :=
      enorm_normed_mul_le
        (((U t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hU.norm_le t) (norm_nonneg _)))
    let F' : ℝ → Lp ℂ 2 μ := (I ∩ Iio t).indicator F
    have hF'_meas : AEStronglyMeasurable F' volume := hF.indicator (hI.inter measurableSet_Iio)
    have hUF'_eq : (fun s ↦ ((U s)†) (F' s)) =
        (I ∩ Iio t).indicator (fun s ↦ ((U s)†) (F s)) := by
      ext s; by_cases hs : s ∈ I ∩ Iio t <;> simp [F', hs]
    have hUF'_int : Integrable (fun s ↦ ((U s)†) (F' s)) volume := by
      rw [hUF'_eq, integrable_indicator_iff (hI.inter measurableSet_Iio)]
      exact hUF.mono_set inter_subset_left
    have hint_eq : ∫ s in I ∩ Iio t, ((U s)†) (F s) = ∫ s, ((U s)†) (F' s) := by
      rw [hUF'_eq, integral_indicator (hI.inter measurableSet_Iio)]
    have heLp_F' :
        eLpNorm (fun s ↦ eLpNorm (F' s) r₂' μ) p₂₀ volume ≤
          eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
      have hind_eq : (fun s ↦ eLpNorm (F' s) r₂' μ) =
          (I ∩ Iio t).indicator (fun s ↦ eLpNorm (F s) r₂' μ) := by
        ext s
        by_cases hs : s ∈ I ∩ Iio t
        · simp [F', hs]
        · rw [Set.indicator_of_notMem hs]
          dsimp only [F']
          rw [Set.indicator_of_notMem hs, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
      rw [← hp₂_coe, hind_eq,
        eLpNorm_indicator_eq_eLpNorm_restrict (hI.inter measurableSet_Iio).nullMeasurableSet]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    calc ‖U t (∫ s in I ∩ Iio t, ((U s)†) (F s))‖ₑ
        ≤ (M₁ : ℝ≥0∞) * ‖∫ s, ((U s)†) (F' s)‖ₑ := by rw [← hint_eq]; exact hnorm_U
      _ ≤ (M₁ : ℝ≥0∞) * ((C₂ : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F' s) r₂' μ) p₂₀ volume) :=
          mul_le_mul_right (hC₂ F' hF'_meas hUF'_int) _
      _ ≤ ((M₁ * C₂ : ℝ≥0) : ℝ≥0∞) *
            eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
          rw [ENNReal.coe_mul, mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right heLp_F' _) _
  · set q₁₀ : ℝ≥0 := q₁.toNNReal
    have hq₁_coe : (q₁₀ : ℝ≥0∞) = q₁ := ENNReal.coe_toNNReal hq₁_top
    have hq₁₀ : 2 < q₁₀ := by rw [← hq₁_coe] at hq₁; exact_mod_cast hq₁
    have hadm₁₀ : IsStrichartzAdmissible σ (q₁₀ : ℝ≥0∞) r₁ := hq₁_coe.symm ▸ hadm₁
    have : r₁.conjExponent.HolderConjugate r₁ :=
      (ENNReal.HolderConjugate.conjExponent hr₁_one).symm
    obtain ⟨C₀, hC₀⟩ := hU.exists_eLpNorm_mixed_apply_integral_adjoint_le hU_meas hU_adj_meas
      (r₁' := r₁.conjExponent) (r₂' := r₂') hq₁₀ hr₁_top hadm₁₀ hq₂₀ hpq₂₀ hadm₂₀
    have hp₂₀_ge_one : (1 : ℝ≥0) ≤ p₂₀ := hpq₂₀.coe.lt.le
    have hp₂₀_lt_two : p₂₀ < 2 := by
      have hinv : (2 : ℝ)⁻¹ < (p₂₀ : ℝ)⁻¹ := by
        have h1 : (q₂₀ : ℝ)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (by exact_mod_cast hq₂₀)
        have h2 := hpq₂₀.coe.inv_add_inv_eq_one
        linarith
      have hp_pos : (0 : ℝ) < p₂₀ := hpq₂₀.coe.pos
      have : (p₂₀ : ℝ) < 2 := (inv_lt_inv₀ two_pos hp_pos).1 hinv
      exact_mod_cast this
    have hp₂_lt_q₁ : p₂₀ < q₁₀ := hp₂₀_lt_two.trans hq₁₀
    have hr₂'_ne_zero : r₂' ≠ 0 := ENNReal.HolderConjugate.ne_zero r₂' r₂
    set Kck : ℝ≥0∞ :=
      (2 : ℝ≥0∞) ^ (-(1 / (p₂₀ : ℝ))) *
        (1 - (2 : ℝ≥0∞) ^ (-((1 / (p₂₀ : ℝ)) - 1 / (q₁₀ : ℝ))))⁻¹
    have hKck_ne_top : Kck ≠ ∞ := by
      refine ENNReal.mul_ne_top ?_ ?_
      · rw [ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
      · have hβ_pos : 0 < (1 / (p₂₀ : ℝ)) - 1 / (q₁₀ : ℝ) :=
          sub_pos.2 (one_div_lt_one_div_of_lt hpq₂₀.coe.pos (by exact_mod_cast hp₂_lt_q₁))
        have hlt1 : (2 : ℝ≥0∞) ^ (-((1 / (p₂₀ : ℝ)) - 1 / (q₁₀ : ℝ))) < 1 := by
          rw [← ENNReal.rpow_zero (x := (2 : ℝ≥0∞))]
          exact ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top (by linarith)
        exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hlt1).ne'
    refine ⟨Kck.toNNReal * C₀, fun I hI F hF hUF ↦ ?_⟩
    have hfull (A : Set ℝ) (hA : MeasurableSet A) (hA_sub : A ⊆ I) :
        eLpNorm (fun t ↦ eLpNorm (U t (∫ s in A, ((U s)†) (F s))) r₁ μ) q₁₀
            (volume.restrict I) ≤
          (C₀ : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂₀ (volume.restrict A) := by
      let FA : ℝ → Lp ℂ 2 μ := A.indicator F
      have hFA_meas : AEStronglyMeasurable FA volume := hF.indicator hA
      have hUFA_eq : (fun s ↦ ((U s)†) (FA s)) = A.indicator (fun s ↦ ((U s)†) (F s)) := by
        ext s; by_cases hs : s ∈ A <;> simp [FA, hs]
      have hUFA_int : Integrable (fun s ↦ ((U s)†) (FA s)) volume := by
        rw [hUFA_eq, integrable_indicator_iff hA]
        exact hUF.mono_set hA_sub
      have hint_eq : ∫ s in A, ((U s)†) (F s) = ∫ s, ((U s)†) (FA s) := by
        rw [hUFA_eq, integral_indicator hA]
      have heLp_FA : eLpNorm (fun s ↦ eLpNorm (FA s) r₂' μ) p₂₀ volume =
          eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂₀ (volume.restrict A) := by
        have hind : (fun s ↦ eLpNorm (FA s) r₂' μ) =
            A.indicator (fun s ↦ eLpNorm (F s) r₂' μ) := by
          ext s
          by_cases hs : s ∈ A
          · simp [FA, hs]
          · rw [Set.indicator_of_notMem hs]
            dsimp only [FA]
            rw [Set.indicator_of_notMem hs, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
        rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]
      rw [hint_eq, ← heLp_FA]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC₀ FA hFA_meas hUFA_int)
    rw [← hq₁_coe, ← hp₂_coe, ENNReal.coe_mul, ENNReal.coe_toNNReal hKck_ne_top]
    exact christKiselev_retarded_le hp₂₀_ge_one hp₂_lt_q₁ hr₁_one hr₂'_ne_zero hU_meas hI hF hUF
      hfull

/-- **Abstract two-pair oriented retarded Duhamel Strichartz estimate** on any measurable
order-connected time domain `I ⊆ ℝ` with basepoint `t₀ ∈ I`: for any `σ`-admissible pairs
`(q₁, r₁)` (`2 < q₁ ≤ ∞`, `r₁ < ∞`) and `(q₂, r₂)` (`2 < q₂ ≤ ∞`, Hölder conjugates `p₂, r₂'`),
`‖t ↦ ‖∫ s in t₀..t, U t ((U s)† (F s))‖_{L^{r₁}(μ)}‖_{L^{q₁}(I)}
  ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}(μ)}`. -/
theorem HasDispersiveDecay.exists_eLpNorm_mixed_retarded_intervalIntegral_le {σ : ℝ} {M₀ M₁ : ℝ≥0}
    {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q₁ r₁ : ℝ≥0∞} (hq₁ : 2 < q₁) (hr₁_top : r₁ ≠ ∞)
    (hadm₁ : IsStrichartzAdmissible σ q₁ r₁)
    {p₂ q₂ r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) [p₂.HolderConjugate q₂] [r₂'.HolderConjugate r₂]
    (hadm₂ : IsStrichartzAdmissible σ q₂ r₂) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), MeasurableSet I → I.OrdConnected → ∀ t₀ ∈ I,
      ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F volume →
      IntegrableOn (fun s ↦ ((U s)†) (F s)) I volume →
      eLpNorm (fun t ↦ eLpNorm ((∫ s in t₀..t, U t (((U s)†) (F s)) : Lp ℂ 2 μ) : X → ℂ) r₁ μ) q₁
          (volume.restrict I) ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
  have hq₁_one : 1 ≤ q₁ := one_le_two.trans hq₁.le
  obtain ⟨Cf, hCf⟩ := hU.exists_eLpNorm_mixed_retarded_le hU_meas hU_adj_meas hq₁ hr₁_top hadm₁
    (p₂ := p₂) (r₂' := r₂') hq₂ hadm₂
  let Urev : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun t ↦ U (-t)
  have hUrev : HasDispersiveDecay μ σ M₀ M₁ Urev := by
    refine ⟨hU.sigma_pos, fun t ↦ hU.norm_le (-t), fun s t hst g hg ↦ ?_⟩
    have hst' : -s ≠ -t := neg_inj.ne.2 hst
    have hnorm : ‖-s - -t‖ₑ = ‖s - t‖ₑ := by
      have : -s - -t = -(s - t) := by ring
      rw [this, eNorm_neg]
    simpa only [Urev, hnorm] using hU.eLpNorm_top_le hst' g hg
  have hneg_mp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    Measure.measurePreserving_neg volume
  have hUrev_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ Urev t v) volume := fun v ↦
    (hU_meas v).comp_measurePreserving hneg_mp
  have hUrev_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((Urev t)†) (G t)) volume := fun G hG ↦ by
    have h1 := hU_adj_meas (fun t ↦ G (-t)) (hG.comp_measurePreserving hneg_mp)
    have h2 := h1.comp_measurePreserving hneg_mp
    simpa only [Urev, Function.comp_def, neg_neg] using h2
  obtain ⟨Cb, hCb⟩ := hUrev.exists_eLpNorm_mixed_retarded_le hUrev_meas hUrev_adj_meas hq₁ hr₁_top
    hadm₁ (p₂ := p₂) (r₂' := r₂') hq₂ hadm₂
  refine ⟨Cf + Cb, fun I hI hI_ord t₀ ht₀ F hF hUF ↦ ?_⟩
  set Ipos : Set ℝ := I ∩ Ici t₀
  set Ineg : Set ℝ := I ∩ Iio t₀
  have hIpos_m : MeasurableSet Ipos := hI.inter measurableSet_Ici
  have hIneg_m : MeasurableSet Ineg := hI.inter measurableSet_Iio
  have hU_pull (t : ℝ) (ht : t ∈ I) :
      ∫ s in t₀..t, U t (((U s)†) (F s)) = U t (∫ s in t₀..t, ((U s)†) (F s)) := by
    have hint : IntervalIntegrable (fun s ↦ ((U s)†) (F s)) volume t₀ t := by
      rw [intervalIntegrable_iff]
      exact hUF.mono_set (uIoc_subset_uIcc.trans (hI_ord.uIcc_subset ht₀ ht))
    exact (U t).intervalIntegral_comp_comm hint
  have hpos_ae (t : ℝ) (ht : t ∈ Ipos) :
      ∫ s in t₀..t, ((U s)†) (F s) = ∫ s in Ipos ∩ Iio t, ((U s)†) (F s) := by
    rw [intervalIntegral.integral_of_le ht.2]
    refine setIntegral_congr_set ?_
    have hsub1 : Ioc t₀ t ⊆ Ipos ∩ Iio t ∪ {t} := by
      intro s hs
      by_cases hst : s = t
      · exact Or.inr hst
      · exact Or.inl ⟨⟨hI_ord.out ht₀ ht.1 ⟨hs.1.le, hs.2⟩, hs.1.le⟩, lt_of_le_of_ne hs.2 hst⟩
    have hsub2 : Ipos ∩ Iio t ⊆ Ioc t₀ t ∪ {t₀} := by
      intro s hs
      by_cases hst0 : s = t₀
      · exact Or.inr hst0
      · exact Or.inl ⟨lt_of_le_of_ne hs.1.2 (Ne.symm hst0), hs.2.le⟩
    exact ae_eq_set.2
      ⟨measure_mono_null (fun s ⟨h1, h2⟩ ↦ (hsub1 h1).resolve_left h2) (by simp),
       measure_mono_null (fun s ⟨h1, h2⟩ ↦ (hsub2 h1).resolve_left h2) (by simp)⟩
  set Irev : Set ℝ := (fun s : ℝ ↦ -s) ⁻¹' (I ∩ Iic t₀)
  have hIrev_m : MeasurableSet Irev := measurable_neg (hI.inter measurableSet_Iic)
  let Frev : ℝ → Lp ℂ 2 μ := fun s ↦ F (-s)
  have hFrev_meas : AEStronglyMeasurable Frev volume := hF.comp_measurePreserving hneg_mp
  have hneg_emb : MeasurableEmbedding (fun s : ℝ ↦ -s) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hUFrev_int : IntegrableOn (fun s ↦ ((Urev s)†) (Frev s)) Irev volume := by
    have h1 : IntegrableOn (fun s ↦ ((U s)†) (F s)) (I ∩ Iic t₀) volume :=
      hUF.mono_set inter_subset_left
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at h1
    exact hneg_emb.integrableOn_map_iff.1 h1
  have hneg_ae (t : ℝ) (ht : t ∈ Ineg) :
      ∫ s in t₀..t, ((U s)†) (F s) = -(∫ u in Irev ∩ Iio (-t), ((Urev u)†) (Frev u)) := by
    rw [intervalIntegral.integral_of_ge ht.2.le]
    congr 1
    have hset_eq : Ioc t t₀ = (I ∩ Iic t₀) ∩ Ioi t :=
      Subset.antisymm (fun s hs ↦ ⟨⟨hI_ord.out ht.1 ht₀ ⟨hs.1.le, hs.2⟩, hs.2⟩, hs.1⟩)
        (fun s hs ↦ ⟨hs.2, hs.1.2⟩)
    rw [hset_eq]
    have hmap := hneg_emb.setIntegral_map (μ := (volume : Measure ℝ))
      (fun s ↦ ((U s)†) (F s)) ((I ∩ Iic t₀) ∩ Ioi t)
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    rw [hmap]
    have hpre : (fun s : ℝ ↦ -s) ⁻¹' ((I ∩ Iic t₀) ∩ Ioi t) = Irev ∩ Iio (-t) := by
      ext u; simp [Irev]
    rw [hpre]
  let g : ℝ → ℝ≥0∞ :=
    fun t ↦ eLpNorm ((∫ s in t₀..t, U t (((U s)†) (F s)) : Lp ℂ 2 μ) : X → ℂ) r₁ μ
  let gpos : ℝ → ℝ≥0∞ :=
    Ipos.indicator fun t ↦ eLpNorm (U t (∫ s in Ipos ∩ Iio t, ((U s)†) (F s))) r₁ μ
  let gneg : ℝ → ℝ≥0∞ :=
    Ineg.indicator fun t ↦ eLpNorm (Urev (-t) (∫ u in Irev ∩ Iio (-t), ((Urev u)†) (Frev u))) r₁ μ
  have hg_eq (t : ℝ) (ht : t ∈ I) : g t = gpos t + gneg t := by
    by_cases hle : t₀ ≤ t
    · have htpos : t ∈ Ipos := ⟨ht, hle⟩
      have htneg : t ∉ Ineg := fun h ↦ not_lt_of_ge hle h.2
      simp only [g, gpos, gneg, Set.indicator_of_mem htpos, Set.indicator_of_notMem htneg, add_zero]
      rw [hU_pull t ht, hpos_ae t htpos]
    · have hlt : t < t₀ := lt_of_not_ge hle
      have htneg : t ∈ Ineg := ⟨ht, hlt⟩
      have htpos : t ∉ Ipos := fun h ↦ hle h.2
      simp only [g, gpos, gneg, Set.indicator_of_notMem htpos, Set.indicator_of_mem htneg, zero_add]
      rw [hU_pull t ht, hneg_ae t htneg, map_neg, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
      simp [Urev]
  have hgpos_bound :
      eLpNorm gpos q₁ (volume.restrict I) ≤
        Cf * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hIpos_m.nullMeasurableSet,
      Measure.restrict_restrict hIpos_m, inter_eq_self_of_subset_left inter_subset_left]
    exact (hCf Ipos hIpos_m F hF (hUF.mono_set inter_subset_left)).trans
      (mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)) _)
  have hmp_neg_restrict (S : Set ℝ) (hS : MeasurableSet S) :
      MeasurePreserving (fun t : ℝ ↦ -t)
        (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' S)) (volume.restrict S) := by
    refine ⟨measurable_neg, ?_⟩
    have hrm := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg hS
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hrm
    exact hrm.symm
  have hgneg_bound :
      eLpNorm gneg q₁ (volume.restrict I) ≤
        Cb * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hIneg_m.nullMeasurableSet,
      Measure.restrict_restrict hIneg_m, inter_eq_self_of_subset_left inter_subset_left]
    have hpre_Ineg : (fun t : ℝ ↦ -t) ⁻¹' ((fun t : ℝ ↦ -t) ⁻¹' Ineg) = Ineg := by
      ext x; simp
    have hmp_Ineg : MeasurePreserving (fun t : ℝ ↦ -t)
        (volume.restrict Ineg) (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' Ineg)) := by
      simpa only [hpre_Ineg] using
        hmp_neg_restrict ((fun t : ℝ ↦ -t) ⁻¹' Ineg) (measurable_neg hIneg_m)
    have hmeas_rev : AEStronglyMeasurable
        (fun u ↦ eLpNorm (Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) r₁ μ)
        (volume.restrict Irev) :=
      ((aestronglyMeasurable_clm_apply (fun x ↦ (hUrev_meas x).restrict)
        (continuous_setIntegral_inter_Iio hUFrev_int).aestronglyMeasurable).aemeasurable_eLpNorm_Lp
          .rfl r₁).aestronglyMeasurable
    have hsub_rev : ((fun t : ℝ ↦ -t) ⁻¹' Ineg) ⊆ Irev := fun x hx ↦ ⟨hx.1, hx.2.le⟩
    have hmeas_sub : AEStronglyMeasurable
        (fun u ↦ eLpNorm (Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) r₁ μ)
        (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' Ineg)) :=
      hmeas_rev.mono_measure (Measure.restrict_mono hsub_rev le_rfl)
    have hcomp_eq := eLpNorm_comp_measurePreserving (p := q₁) hmeas_sub hmp_Ineg
    have hnorm_Frev :
        eLpNorm (fun s ↦ eLpNorm (Frev s) r₂' μ) p₂ (volume.restrict Irev) ≤
          eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
      have hmp_Irev : MeasurePreserving (fun s : ℝ ↦ -s)
          (volume.restrict Irev) (volume.restrict (I ∩ Iic t₀)) :=
        hmp_neg_restrict (I ∩ Iic t₀) (hI.inter measurableSet_Iic)
      have hFm : AEStronglyMeasurable (fun s ↦ eLpNorm (F s) r₂' μ)
          (volume.restrict (I ∩ Iic t₀)) :=
        ((hF.mono_measure (Measure.restrict_le_self)).aemeasurable_eLpNorm_Lp
          .rfl r₂').aestronglyMeasurable
      have hce := eLpNorm_comp_measurePreserving (p := p₂) hFm hmp_Irev
      change eLpNorm ((fun s ↦ eLpNorm (F s) r₂' μ) ∘ fun s ↦ -s) p₂ (volume.restrict Irev) ≤ _
      rw [hce]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    calc eLpNorm (fun t ↦ eLpNorm (Urev (-t) (∫ u in Irev ∩ Iio (-t), ((Urev u)†) (Frev u))) r₁ μ)
          q₁ (volume.restrict Ineg)
        = eLpNorm (fun u ↦ eLpNorm (Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) r₁ μ)
            q₁ (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' Ineg)) := hcomp_eq
      _ ≤ eLpNorm (fun u ↦ eLpNorm (Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) r₁ μ)
            q₁ (volume.restrict Irev) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hsub_rev le_rfl)
      _ ≤ Cb * eLpNorm (fun s ↦ eLpNorm (Frev s) r₂' μ) p₂ (volume.restrict Irev) :=
          hCb Irev hIrev_m Frev hFrev_meas hUFrev_int
      _ ≤ Cb * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) :=
          mul_le_mul_right hnorm_Frev _
  have hcongr : g =ᵐ[volume.restrict I] gpos + gneg := by
    filter_upwards [ae_restrict_mem hI] with t ht
    exact hg_eq t ht
  calc eLpNorm g q₁ (volume.restrict I)
      = eLpNorm (gpos + gneg) q₁ (volume.restrict I) := eLpNorm_congr_ae hcongr
    _ ≤ eLpNorm gpos q₁ (volume.restrict I) + eLpNorm gneg q₁ (volume.restrict I) :=
        eLpNorm_add_le hq₁_one
    _ ≤ Cf * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) +
          Cb * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) :=
        add_le_add hgpos_bound hgneg_bound
    _ = ((Cf + Cb : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
        rw [ENNReal.coe_add, add_mul]

end AbstractRetarded

/-! ### Multi-dimensional rescaled free Schrödinger Strichartz estimates -/

section RescaledSchrodinger

private theorem nontrivial_of_admissible_finrank_retarded {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q r : ℝ≥0∞}
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q r) :
    Nontrivial E := by
  have hpos : 0 < (Module.finrank ℝ E : ℝ) := by linarith [hadm.sigma_pos]
  exact Module.nontrivial_of_finrank_pos (by exact_mod_cast hpos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem adjoint_schrodingerPropagator_mul (γ t : ℝ) :
    (schrodingerPropagator (E := E) ℂ (γ * t))† = schrodingerPropagator ℂ (-(γ * t)) := by
  rw [schrodingerPropagator_def, schrodingerPropagator_def, adjoint_phasePropagator]

private theorem schrodingerPropagator_mul_sub_apply (γ t s : ℝ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    schrodingerPropagator ℂ (γ * (t - s)) f =
      schrodingerPropagator ℂ (γ * t) (schrodingerPropagator ℂ (-(γ * s)) f) := by
  have hmul : γ * (t - s) = γ * t + -(γ * s) := by ring
  rw [hmul, schrodingerPropagator_def, schrodingerPropagator_def, schrodingerPropagator_def,
    phasePropagator_add_apply]

/-- **Multi-dimensional rescaled Schrödinger dispersive decay.** For any nonzero real scaling
factor `γ ≠ 0` on a nontrivial `d`-dimensional real inner product space `E`, the rescaled free
Schrödinger propagator `t ↦ schrodingerPropagator ℂ (γ * t)` has dispersive decay of rate `d / 2`
with dispersive constant `(4π |γ|) ^ (-d / 2)` and unitary operator-norm bound `1`. -/
theorem hasDispersiveDecay_schrodingerPropagator_mul [Nontrivial E] {γ : ℝ} (hγ : γ ≠ 0) :
    HasDispersiveDecay (volume : Measure E) ((Module.finrank ℝ E : ℝ) / 2)
      ((4 * Real.pi * |γ|) ^ (-(Module.finrank ℝ E : ℝ) / 2)).toNNReal 1
      (fun t ↦ schrodingerPropagator ℂ (γ * t)) := by
  have hd : 0 < (Module.finrank ℝ E : ℝ) / 2 := by
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    positivity
  refine ⟨hd, fun t ↦ ?_, fun s t hst g hg ↦ ?_⟩
  · dsimp only
    rw [schrodingerPropagator_def]
    simpa using norm_phasePropagator_le (E := E) (F := ℂ) laplacianSymbol (γ * t)
  · dsimp only
    have hst' : γ * (s - t) ≠ 0 := mul_ne_zero hγ (sub_ne_zero.2 hst)
    have hγpos : 0 < |γ| := abs_pos.2 hγ
    have hst_pos : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
    have hk : (((4 * Real.pi * |γ|) ^ (-(Module.finrank ℝ E : ℝ) / 2)).toNNReal : ℝ≥0∞) *
          ‖s - t‖ₑ ^ (-((Module.finrank ℝ E : ℝ) / 2)) =
        ENNReal.ofReal ((4 * Real.pi * |γ * (s - t)|) ^ (-(Module.finrank ℝ E : ℝ) / 2)) := by
      rw [ENNReal.ofNNReal_toNNReal, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_pos hst_pos, ← ENNReal.ofReal_mul (by positivity),
        abs_mul, ← mul_assoc, Real.mul_rpow (by positivity) hst_pos.le, neg_div]
    rw [adjoint_schrodingerPropagator_mul, ← schrodingerPropagator_mul_sub_apply, hk]
    exact eLpNorm_schrodingerPropagator_le hst' g hg

/-- **Direct mixed-norm homogeneous Strichartz estimate for the rescaled Schrödinger propagator.**
For any `γ ≠ 0` and any `(d / 2)`-admissible pair `(q, r)` with `2 < q ≤ ∞` and `r < ∞` (covering
all non-endpoint pairs `2 < q < ∞, r < ∞` as well as the energy conservation pair `(∞, 2)`), there
exists `C : ℝ≥0` such that for every subset `I ⊆ ℝ`, every initial time `t₀ : ℝ`, and every
`f ∈ L²(E)`,
`‖t ↦ ‖S(γ (t - t₀)) f‖_{L^r(E)}‖_{L^q(I)} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_mixed_schrodingerPropagator_mul_le_of_admissible {γ : ℝ} (hγ : γ ≠ 0)
    {q r : ℝ≥0∞} (hq : 2 < q) (hr_top : r ≠ ∞)
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q r) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ) (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure E)),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ (γ * (t - t₀)) f) r (volume : Measure E))
          q (volume.restrict I) ≤
        C * ‖f‖ₑ := by
  have := nontrivial_of_admissible_finrank_retarded hadm
  have hdisp := hasDispersiveDecay_schrodingerPropagator_mul (E := E) hγ
  have hU_meas : ∀ v : Lp ℂ 2 (volume : Measure E),
      AEStronglyMeasurable (fun t ↦ schrodingerPropagator ℂ (γ * t) v) volume := fun v ↦
    ((continuous_phasePropagator_apply laplacianSymbol v).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((schrodingerPropagator ℂ (γ * t))†) (G t)) volume :=
    fun G hG ↦ by
      simp_rw [adjoint_schrodingerPropagator_mul]
      refine aestronglyMeasurable_clm_apply (fun v ↦ ?_) hG
      exact ((continuous_phasePropagator_apply laplacianSymbol v).comp
        (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  obtain ⟨C, hC⟩ :=
    hdisp.exists_eLpNorm_mixed_apply_restrict_le hU_meas hU_adj_meas hq hr_top hadm
  refine ⟨C, fun I t₀ f ↦ ?_⟩
  have hrew : (fun t ↦ eLpNorm (schrodingerPropagator ℂ (γ * (t - t₀)) f) r (volume : Measure E)) =
      fun t ↦ eLpNorm (schrodingerPropagator ℂ (γ * t)
        (schrodingerPropagator ℂ (-(γ * t₀)) f)) r (volume : Measure E) := by
    funext t
    rw [schrodingerPropagator_mul_sub_apply]
  have hnorm_eq : ‖schrodingerPropagator ℂ (-(γ * t₀)) f‖ₑ = ‖f‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, schrodingerPropagator_def, norm_phasePropagator_apply]
  rw [hrew, ← hnorm_eq]
  exact hC I (schrodingerPropagator ℂ (-(γ * t₀)) f)

/-- **Two-pair retarded inhomogeneous Strichartz estimate for the rescaled Schrödinger propagator.**
For any `γ ≠ 0` and any two `(d / 2)`-admissible pairs `(q₁, r₁)` (`2 < q₁ ≤ ∞`, `r₁ < ∞`) and
`(q₂, r₂)` (`2 < q₂ ≤ ∞`, Hölder conjugates `p₂` of `q₂` and `r₂'` of `r₂`), there exists `C : ℝ≥0`
such that for every measurable order-connected time domain `I ⊆ ℝ`, basepoint `t₀ ∈ I`, and almost
everywhere strongly measurable `F : ℝ → L²(E)` with `s ↦ S(-γ s) F(s)` integrable on `I`,
`‖t ↦ ‖∫ s in t₀..t, S(γ (t - s)) F(s)‖_{L^{r₁}(E)}‖_{L^{q₁}(I)}
  ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}(E)}`. -/
theorem exists_eLpNorm_mixed_retarded_schrodingerPropagator_mul_le_of_admissible {γ : ℝ}
    (hγ : γ ≠ 0) {q₁ r₁ : ℝ≥0∞} (hq₁ : 2 < q₁) (hr₁_top : r₁ ≠ ∞)
    (hadm₁ : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q₁ r₁)
    {p₂ q₂ r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) [p₂.HolderConjugate q₂] [r₂'.HolderConjugate r₂]
    (hadm₂ : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q₂ r₂) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), MeasurableSet I → I.OrdConnected → ∀ t₀ ∈ I,
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F volume →
      IntegrableOn (fun s ↦ schrodingerPropagator ℂ (-(γ * s)) (F s)) I volume →
      eLpNorm (fun t ↦ eLpNorm
          ((∫ s in t₀..t, schrodingerPropagator ℂ (γ * (t - s)) (F s) :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) r₁ (volume : Measure E))
          q₁ (volume.restrict I) ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' (volume : Measure E)) p₂ (volume.restrict I) := by
  have := nontrivial_of_admissible_finrank_retarded hadm₁
  have hdisp := hasDispersiveDecay_schrodingerPropagator_mul (E := E) hγ
  have hU_meas : ∀ v : Lp ℂ 2 (volume : Measure E),
      AEStronglyMeasurable (fun t ↦ schrodingerPropagator ℂ (γ * t) v) volume := fun v ↦
    ((continuous_phasePropagator_apply laplacianSymbol v).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((schrodingerPropagator ℂ (γ * t))†) (G t)) volume :=
    fun G hG ↦ by
      simp_rw [adjoint_schrodingerPropagator_mul]
      refine aestronglyMeasurable_clm_apply (fun v ↦ ?_) hG
      exact ((continuous_phasePropagator_apply laplacianSymbol v).comp
        (continuous_const.mul continuous_id).neg).aestronglyMeasurable
  obtain ⟨C, hC⟩ :=
    hdisp.exists_eLpNorm_mixed_retarded_intervalIntegral_le hU_meas hU_adj_meas hq₁ hr₁_top hadm₁
      (p₂ := p₂) (r₂' := r₂') hq₂ hadm₂
  refine ⟨C, fun I hI hI_ord t₀ ht₀ F hF hSF ↦ ?_⟩
  have hSF' : IntegrableOn (fun s ↦ ((schrodingerPropagator ℂ (γ * s))†) (F s)) I volume := by
    simpa only [adjoint_schrodingerPropagator_mul] using hSF
  simpa only [adjoint_schrodingerPropagator_mul, ← schrodingerPropagator_mul_sub_apply] using
    hC I hI hI_ord t₀ ht₀ F hF hSF'

/-- Non-vacuity witness on `ℝ`: the indicator of `(0, 1)` is a nonzero element of `L²(ℝ)` whose
free Schrödinger evolution `t ↦ S(t) f` has finite, explicitly bounded `L⁶_t L⁶_x` mixed Strichartz
norm on `ℝ` (`(6, 6)` is the one-dimensional diagonal `(1 / 2)`-admissible pair). -/
theorem schrodingerPropagator_strichartz_nonvacuous_witness :
    ∃ (C : ℝ≥0) (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 ∧
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 6 (volume : Measure ℝ)) 6 volume ≤
        C * ‖f‖ₑ ∧
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 6 (volume : Measure ℝ)) 6 volume <
        ∞ := by
  have hadm : IsStrichartzAdmissible ((Module.finrank ℝ ℝ : ℝ) / 2) (6 : ℝ≥0∞) 6 := by
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hfin]
    have hdiag := isStrichartzAdmissible_diagonal (σ := (1 : ℝ) / 2) (by norm_num)
    have h6 : (diagonalStrichartzExponent ((1 : ℝ) / 2) : ℝ≥0∞) = 6 := by
      have : diagonalStrichartzExponent ((1 : ℝ) / 2) = 6 := by
        ext; rw [coe_diagonalStrichartzExponent (by norm_num)]; norm_num
      exact_mod_cast this
    simpa only [Nat.cast_one, h6] using hdiag
  obtain ⟨C, hC⟩ := exists_eLpNorm_mixed_schrodingerPropagator_mul_le_of_admissible (E := ℝ)
    (γ := 1) one_ne_zero (q := 6) (r := 6) (by norm_num) (by simp) hadm
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hfin : volume (Ioo (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ioo]; simp
  set f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hmeas hfin (1 : ℂ)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hnorm : ‖f‖ₑ = 0 := by rw [h0]; simp
    rw [Lp.eNorm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
      eLpNorm_indicator_const hmeas.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top] at hnorm
    simp [Real.volume_Ioo] at hnorm
  have hle : eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) 6 (volume : Measure ℝ))
      6 volume ≤ C * ‖f‖ₑ := by
    simpa only [Measure.restrict_univ, one_mul, sub_zero] using hC univ 0 f
  exact ⟨C, f, hf_ne, hle, hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)⟩

end RescaledSchrodinger

end TauCeti
