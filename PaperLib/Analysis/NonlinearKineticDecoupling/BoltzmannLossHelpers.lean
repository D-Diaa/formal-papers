module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannDenomLimit

/-!
# Helper Estimates for Strong $L^1$ Boltzmann Loss Frequency Convergence

Provides modular truncation, slice `lintegral`, and integrability estimates supporting
`weakBoltzmannLimit_tendsto_L1_lossFreq` in `BoltzmannVelocityLimit.lean`.

## Main declarations

- Elementary bounds & measurability: `MeasureTheory.dampedCollisionDenom_ge_one`,
  `MeasureTheory.lintegral_closedBall_sub_le`,
  `MeasureTheory.measurable_boltzmannLossFreq_spacetime`,
  `MeasureTheory.weakBoltzmannLimit_fSt_ae_vel_moment`.
- Angular truncation & slab convergence: `MeasureTheory.tendsto_integral_angular_sub_min`,
  `MeasureTheory.lossFreq_sub_trunc_slab_le`, `MeasureTheory.tendsto_L1_lossFreq_trunc_ball`,
  `MeasureTheory.tendsto_L1_lossFreq_trunc`.
- Damped loss comparison & integrability: `MeasureTheory.lintegral_lossFreq_sub_damped_slice_le`,
  `MeasureTheory.integrableOn_dampedLossFreq_slab`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- Implicit-index convenience form of `one_le_dampedCollisionDenom`:
`1 ≤ dampedCollisionDenom m a₁ a₂ b₁ b₂` for nonnegative inputs (retained for downstream
reverse-cone callers). -/
lemma dampedCollisionDenom_ge_one {m : ℕ} {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    1 ≤ dampedCollisionDenom m a₁ a₂ b₁ b₂ :=
  one_le_dampedCollisionDenom m ha₁ ha₂ hb₁ hb₂

/-- Translation shift inequality: for `‖vStar‖ ≤ R₂`, the `lintegral` of `F (v - vStar)` over
`closedBall 0 R₁` is bounded by the `lintegral` of `F` over `closedBall 0 (R₁ + R₂)`. -/
lemma lintegral_closedBall_sub_le {d : ℕ} {R₁ R₂ : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {vStar : EuclideanSpace ℝ (Fin d)}
    (hvStar : ‖vStar‖ ≤ R₂) :
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₁, F (v - vStar)) ≤
      ∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R₁ + R₂), F z := by
  let E := EuclideanSpace ℝ (Fin d); let e : E ≃ᵐ E := MeasurableEquiv.subRight vStar
  have hpre : e ⁻¹' Metric.closedBall (-vStar) R₁ = Metric.closedBall (0 : E) R₁ := by
    ext v; change dist (v - vStar) (-vStar) ≤ R₁ ↔ dist v 0 ≤ R₁; simp [dist_eq_norm]
  have hsub : Metric.closedBall (-vStar) R₁ ⊆ Metric.closedBall (0 : E) (R₁ + R₂) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖z + vStar‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    calc ‖z‖ = ‖(z + vStar) - vStar‖ := by congr 1; abel
      _ ≤ ‖z + vStar‖ + ‖vStar‖ := norm_sub_le _ _
      _ ≤ R₁ + R₂ := add_le_add h1 hvStar
  have hres := (measurePreserving_sub_right volume vStar).restrict_preimage_emb
    e.measurableEmbedding (Metric.closedBall (-vStar) R₁)
  rw [← hpre]
  exact (hres.lintegral_comp_emb e.measurableEmbedding F).trans_le (lintegral_mono_set hsub)

/-- Local integrability of the translated angular cross-section `v ↦ A (v - vStar)` on
`closedBall 0 Rv`. -/
private lemma integrableOn_angular_sub_ball {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (Rv : ℝ) (vStar : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun v ↦ boltzmannAngularIntegral B (v - vStar))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv) volume := by
  let E := EuclideanSpace ℝ (Fin d); let e : E ≃ᵐ E := MeasurableEquiv.subRight vStar
  have hpre : e ⁻¹' Metric.closedBall (-vStar) Rv = Metric.closedBall (0 : E) Rv := by
    ext v; change dist (v - vStar) (-vStar) ≤ Rv ↔ dist v 0 ≤ Rv; simp [dist_eq_norm]
  have hres := (measurePreserving_sub_right volume vStar).restrict_preimage_emb
    e.measurableEmbedding (Metric.closedBall (-vStar) Rv)
  rw [← hpre]
  exact (hres.integrable_comp_emb e.measurableEmbedding).mpr
    (hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _))

/-- Joint measurability of `q ↦ boltzmannLossFreq B (g q.1 q.2.1) q.2.2`. -/
lemma measurable_boltzmannLossFreq_spacetime {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_m : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      boltzmannLossFreq B (g q.1 q.2.1) q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let eA : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)) := MeasurableEquiv.prodAssoc
  have hg' : Measurable (Function.uncurry fun (z : ℝ × E) (v : E) ↦ g z.1 z.2 v) :=
    hg_m.comp eA.measurable
  exact (measurable_boltzmannLossFreq_param hB hg').comp eA.symm.measurable

/-- Angular integrability of the damped loss integrand in `ω` for fixed `(v, vStar)`. -/
private lemma integrable_dampedLoss_omega {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (m : ℕ)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_m : Measurable h) (hh_nn : ∀ w, 0 ≤ h w)
    {v vStar : EuclideanSpace ℝ (Fin d)}
    (hBi : Integrable (B (v - vStar)) (sphereSurfaceMeasure d)) :
    Integrable (fun ω ↦ truncBoltzmannKernel B m (v - vStar) ω * h vStar /
      dampedCollisionDenom m (h v) (h vStar)
        (h (elasticPostVel v vStar ω)) (h (elasticPostVelStar v vStar ω)))
      (sphereSurfaceMeasure d) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm_den : Measurable (fun ω : E ↦ dampedCollisionDenom m (h v) (h vStar)
      (h (elasticPostVel v vStar ω)) (h (elasticPostVelStar v vStar ω))) := by
    have hp1 : Measurable (fun ω : E ↦ elasticPostVel v vStar ω) := by
      simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
    have hp2 : Measurable (fun ω : E ↦ elasticPostVelStar v vStar ω) := by
      simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
    have h1 : Measurable (fun ω : E ↦ h (elasticPostVel v vStar ω)) := hh_m.comp hp1
    have h2 : Measurable (fun ω : E ↦ h (elasticPostVelStar v vStar ω)) := hh_m.comp hp2
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((measurable_const.add measurable_const).add h1).add h2).add measurable_const).add
        (h1.mul h2)))
  have hm_in : Measurable (fun ω : E ↦ truncBoltzmannKernel B m (v - vStar) ω * h vStar /
      dampedCollisionDenom m (h v) (h vStar)
        (h (elasticPostVel v vStar ω)) (h (elasticPostVelStar v vStar ω))) :=
    ((measurable_truncBoltzmannKernel_comp hB.measurable m measurable_const measurable_id).mul
      measurable_const).div hm_den
  refine (hBi.mul_const (h vStar)).mono' hm_in.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hD_ge := dampedCollisionDenom_ge_one (m := m) (hh_nn v) (hh_nn vStar)
    (hh_nn (elasticPostVel v vStar ω)) (hh_nn (elasticPostVelStar v vStar ω))
  have hnum_nn := mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m (v - vStar) ω) (hh_nn vStar)
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (zero_le_one.trans hD_ge))]
  exact (div_le_self hnum_nn hD_ge).trans
    (mul_le_mul_of_nonneg_right (truncBoltzmannKernel_le hB.nonneg m _ _) (hh_nn vStar))

/-- For a.e. `t ∈ (0, T]`, the spacetime weak limit `W.fSt t` inherits the uniform velocity-moment
bound `W.S.C₀` from `W.fT t`. -/
lemma weakBoltzmannLimit_fSt_ae_vel_moment {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (W : WeakBoltzmannLimit B f₀) {T : ℝ} :
    ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 T),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * W.fSt t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * W.fSt t p.1 p.2) ≤ W.S.C₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 T),
      (fun p : E × E ↦ W.fT t p.1 p.2) =ᵐ[volume] fun p ↦ W.fSt t p.1 p.2 :=
    ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Ioi_self W.ae_eq_spacetime
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t ht heq
  obtain ⟨hmom_i, hmom_le⟩ := W.moment_le t ht.1.le
  have hdom : Integrable (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2) volume :=
    hmom_i.mono'
      (((continuous_const.add (continuous_norm.pow 2)).comp continuous_snd).measurable.mul
      (W.fT_meas t ht.1.le)).aestronglyMeasurable (Eventually.of_forall fun p ↦ by
        have hnn := W.fT_nn t ht.1.le p.1 p.2
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖p.1 - t • p.2‖]) hnn)
  have hcongr : (fun p : E × E ↦ (1 + ‖p.2‖ ^ 2) * W.fT t p.1 p.2) =ᵐ[volume]
      fun p ↦ (1 + ‖p.2‖ ^ 2) * W.fSt t p.1 p.2 := heq.mono fun p hp ↦ by
    dsimp only at hp ⊢; rw [hp]
  refine ⟨hdom.congr hcongr, ?_⟩
  rw [← integral_congr_ae hcongr]
  exact (integral_mono hdom hmom_i fun p ↦
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg ‖p.1 - t • p.2‖])
      (W.fT_nn t ht.1.le p.1 p.2)).trans hmom_le

/-- Truncated angular-integral error `∫_{B_R} (A z - min M (A z)) → 0` as `M → ∞`. -/
lemma tendsto_integral_angular_sub_min {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (R : ℝ) :
    Tendsto (fun M : ℕ ↦
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (boltzmannAngularIntegral B z - min (M : ℝ) (boltzmannAngularIntegral B z)))
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A := boltzmannAngularIntegral B
  have hA_m : Measurable A := hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hA_int : IntegrableOn A (Metric.closedBall (0 : E) R) volume :=
    hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _)
  have hmain := tendsto_integral_of_dominated_convergence A
    (F := fun M : ℕ ↦ fun z : E ↦ A z - min (M : ℝ) (A z))
    (f := fun _ : E ↦ (0 : ℝ))
    (fun M ↦ (hA_m.sub (measurable_const.min hA_m)).aestronglyMeasurable)
    hA_int
    (fun M ↦ Eventually.of_forall fun z ↦ by
      have hnn := hB.angularIntegral_nonneg z
      have hmin_nn : 0 ≤ min (M : ℝ) (A z) := le_min (Nat.cast_nonneg M) hnn
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]; linarith)
    (Eventually.of_forall fun z ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (A z)) fun M hM ↦ ?_
      have hle : A z ≤ (M : ℝ) := (Nat.le_ceil (A z)).trans (Nat.cast_le.mpr hM)
      rw [min_eq_right hle, sub_self])
  simpa only [integral_zero] using hmain

/-- Single-time-slice `lintegral` bound for the loss frequency and its doubly truncated
approximation on `B_{Rx} × B_{Rv}`. -/
private lemma lintegral_lossFreq_sub_trunc_slice_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {Rx Rv RStar M η₁ η₂ C₀ C_A : ℝ}
    (hM : 0 ≤ M) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hC₀ : 0 ≤ C₀) (hCA_nn : 0 ≤ C_A)
    (hCA : ∀ vStar : EuclideanSpace ℝ (Fin d),
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
        boltzmannAngularIntegral B (v - vStar)) ≤ C_A * (1 + ‖vStar‖ ^ 2))
    (htail : ∀ vStar : EuclideanSpace ℝ (Fin d), RStar < ‖vStar‖ →
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
        boltzmannAngularIntegral B (v - vStar)) ≤ η₁ * (1 + ‖vStar‖ ^ 2))
    (htrunc : (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Rv + RStar),
        (boltzmannAngularIntegral B z - min M (boltzmannAngularIntegral B z))) ≤ η₂)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_m : Measurable (Function.uncurry g)) (hg_nn : ∀ x v, 0 ≤ g x v)
    (hmom_i : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume)
    (hmom_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) ≤ C₀) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ltr : E → E → ℝ := fun x v ↦
      ∫ vStar in Metric.closedBall (0 : E) RStar,
        min M (boltzmannAngularIntegral B (v - vStar)) * g x vStar
    (∫⁻ p : E × E in Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv,
      ENNReal.ofReal (boltzmannLossFreq B (g p.1) p.2)) ≤ ENNReal.ofReal (C_A * C₀) ∧
    (∫⁻ p : E × E in Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv,
      ENNReal.ofReal |boltzmannLossFreq B (g p.1) p.2 - Ltr p.1 p.2|) ≤
      ENNReal.ofReal ((η₁ + η₂) * C₀) := by
  intro E Ltr
  let A := boltzmannAngularIntegral B
  let B_Rx : Set E := Metric.closedBall 0 Rx
  let B_Rv : Set E := Metric.closedBall 0 Rv
  let B_Rs : Set E := Metric.closedBall 0 RStar
  have hA_m : Measurable A := hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hA_trunc_int : IntegrableOn (fun z : E ↦ A z - min M (A z))
      (Metric.closedBall (0 : E) (Rv + RStar)) volume :=
    (hB.locallyIntegrable_angularIntegral.integrableOn_isCompact (isCompact_closedBall _ _)).mono'
      (hA_m.sub ((measurable_const (a := M)).min hA_m)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        have hnn := hB.angularIntegral_nonneg z
        have hm_nn : 0 ≤ min M (A z) := le_min hM hnn
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]; linarith)
  obtain ⟨hLt_i, hLt_le, hLt_ae⟩ := integrableOn_boltzmannLossFreq_ball hB hCA hg_m hg_nn hmom_i
  have hsub : B_Rx ×ˢ B_Rv ⊆ (Set.univ : Set E) ×ˢ B_Rv :=
    Set.prod_mono (Set.subset_univ _) Subset.rfl
  have hL_bound : (∫⁻ p : E × E in B_Rx ×ˢ B_Rv,
      ENNReal.ofReal (boltzmannLossFreq B (g p.1) p.2)) ≤ ENNReal.ofReal (C_A * C₀) := by
    refine (lintegral_mono_set hsub).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hLt_i
      (Eventually.of_forall fun p ↦ boltzmannLossFreq_nonneg hB (hg_nn p.1) p.2)]
    exact ENNReal.ofReal_le_ofReal (hLt_le.trans (mul_le_mul_of_nonneg_left hmom_le hCA_nn))
  refine ⟨hL_bound, (lintegral_mono_set hsub).trans ?_⟩
  have hpt_ae : ∀ᵐ p : E × E ∂volume.restrict ((Set.univ : Set E) ×ˢ B_Rv),
      ENNReal.ofReal |boltzmannLossFreq B (g p.1) p.2 - Ltr p.1 p.2| ≤
        (∫⁻ vStar in B_Rsᶜ, ENNReal.ofReal (A (p.2 - vStar) * g p.1 vStar)) +
        ∫⁻ vStar in B_Rs, ENNReal.ofReal ((A (p.2 - vStar) - min M (A (p.2 - vStar))) *
          g p.1 vStar) :=
    hLt_ae.mono fun p hp ↦ by
      have htr_i : Integrable (fun vStar : E ↦ min M (A (p.2 - vStar)) * g p.1 vStar)
          (volume.restrict B_Rs) :=
        hp.integrableOn.mono'
          (((measurable_const (a := M)).min (hA_m.comp ((measurable_const (a := p.2)).sub
            measurable_id))).mul (hg_m.comp ((measurable_const (a := p.1)).prodMk
            measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun vStar ↦ by
            have hnn := hg_nn p.1 vStar
            rw [Real.norm_of_nonneg (mul_nonneg (le_min hM (hB.angularIntegral_nonneg _)) hnn)]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) hnn)
      have hdiff_eq : boltzmannLossFreq B (g p.1) p.2 - Ltr p.1 p.2 =
          (∫ vStar in B_Rsᶜ, A (p.2 - vStar) * g p.1 vStar) +
          ∫ vStar in B_Rs, (A (p.2 - vStar) - min M (A (p.2 - vStar))) * g p.1 vStar := by
        dsimp only [Ltr]
        have hadd := integral_add_compl (measurableSet_closedBall (x := (0 : E)) (ε := RStar)) hp
        change (∫ vStar, A (p.2 - vStar) * g p.1 vStar) - _ = _
        rw [← hadd, add_sub_right_comm, ← integral_sub hp.integrableOn htr_i, add_comm]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun vStar ↦ by ring)
      have hnn1 : 0 ≤ ∫ vStar in B_Rsᶜ, A (p.2 - vStar) * g p.1 vStar :=
        setIntegral_nonneg measurableSet_closedBall.compl fun vStar _ ↦
          mul_nonneg (hB.angularIntegral_nonneg _) (hg_nn p.1 vStar)
      have hnn2 : 0 ≤ ∫ vStar in B_Rs, (A (p.2 - vStar) - min M (A (p.2 - vStar))) * g p.1 vStar :=
        setIntegral_nonneg measurableSet_closedBall fun vStar _ ↦
          mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (hg_nn p.1 vStar)
      rw [hdiff_eq, abs_of_nonneg (add_nonneg hnn1 hnn2), ENNReal.ofReal_add hnn1 hnn2,
        ofReal_integral_eq_lintegral_ofReal hp.integrableOn (Eventually.of_forall fun vStar ↦
          mul_nonneg (hB.angularIntegral_nonneg _) (hg_nn p.1 vStar)),
        ofReal_integral_eq_lintegral_ofReal ((hp.integrableOn.sub htr_i).congr
          (Eventually.of_forall fun vStar ↦ by dsimp only [Pi.sub_apply]; ring))
          (Eventually.of_forall fun vStar ↦
            mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (hg_nn p.1 vStar))]
  have hK1_m : Measurable (fun r : (E × E) × E ↦ ENNReal.ofReal (A (r.1.2 - r.2) * g r.1.1 r.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((hA_m.comp (measurable_fst.snd.sub measurable_snd)).mul
        (hg_m.comp (measurable_fst.fst.prodMk measurable_snd)))
  have hK2_m : Measurable (fun r : (E × E) × E ↦
      ENNReal.ofReal ((A (r.1.2 - r.2) - min M (A (r.1.2 - r.2))) * g r.1.1 r.2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((((hA_m.comp (measurable_fst.snd.sub measurable_snd)).sub
        ((measurable_const (a := M)).min (hA_m.comp (measurable_fst.snd.sub measurable_snd))))).mul
        (hg_m.comp (measurable_fst.fst.prodMk measurable_snd)))
  refine (lintegral_mono_ae hpt_ae).trans ?_
  rw [lintegral_add_left hK1_m.lintegral_prod_right',
    Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hTerm1 : (∫⁻ p : E × E, (∫⁻ vStar in B_Rsᶜ, ENNReal.ofReal (A (p.2 - vStar) * g p.1 vStar))
      ∂(volume.prod (volume.restrict B_Rv))) ≤ ENNReal.ofReal (η₁ * C₀) := by
    rw [lintegral_prod _ hK1_m.lintegral_prod_right'.aemeasurable]
    have hx1 : ∀ x : E, (∫⁻ v in B_Rv, ∫⁻ vStar in B_Rsᶜ,
          ENNReal.ofReal (A (v - vStar) * g x vStar)) ≤
        ∫⁻ vStar : E, ENNReal.ofReal (η₁ * ((1 + ‖vStar‖ ^ 2) * g x vStar)) := fun x ↦ by
      have hm_x : Measurable (Function.uncurry fun (v vStar : E) ↦
          ENNReal.ofReal (A (v - vStar) * g x vStar)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((hA_m.comp (measurable_fst.sub measurable_snd)).mul
            (hg_m.comp ((measurable_const (a := x)).prodMk measurable_snd)))
      rw [lintegral_lintegral_swap hm_x.aemeasurable]
      refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall.compl).mono
        fun vStar hvStar ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
      have hgt : RStar < ‖vStar‖ := by
        simpa [B_Rs, Metric.mem_closedBall, dist_zero_right, not_le] using hvStar
      simp_rw [ENNReal.ofReal_mul' (hg_nn x vStar)]
      have hm_Av : Measurable (fun v : E ↦ ENNReal.ofReal (A (v - vStar))) :=
        ENNReal.continuous_ofReal.measurable.comp
          (hA_m.comp (measurable_id.sub (measurable_const (a := vStar))))
      rw [lintegral_mul_const _ hm_Av,
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_angular_sub_ball hB Rv vStar)
          (Eventually.of_forall fun _ ↦ hB.angularIntegral_nonneg _),
        ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ hB.angularIntegral_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (htail vStar hgt) (hg_nn x vStar))
    refine (lintegral_mono hx1).trans ?_
    have hm_mom : Measurable (fun p : E × E ↦
        ENNReal.ofReal (η₁ * ((1 + ‖p.2‖ ^ 2) * g p.1 p.2))) :=
      ENNReal.continuous_ofReal.measurable.comp ((measurable_const (a := η₁)).mul
        (((continuous_const.add (continuous_norm.pow 2)).comp continuous_snd).measurable.mul hg_m))
    rw [← lintegral_prod _ hm_mom.aemeasurable, ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal (hmom_i.const_mul η₁)
        (Eventually.of_forall fun p ↦ mul_nonneg hη₁ (mul_nonneg (by positivity) (hg_nn p.1 p.2))),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmom_le hη₁)
  have hTerm2 : (∫⁻ p : E × E, (∫⁻ vStar in B_Rs,
        ENNReal.ofReal ((A (p.2 - vStar) - min M (A (p.2 - vStar))) * g p.1 vStar))
      ∂(volume.prod (volume.restrict B_Rv))) ≤ ENNReal.ofReal (η₂ * C₀) := by
    rw [lintegral_prod _ hK2_m.lintegral_prod_right'.aemeasurable]
    have hx2 : ∀ x : E, (∫⁻ v in B_Rv, ∫⁻ vStar in B_Rs,
          ENNReal.ofReal ((A (v - vStar) - min M (A (v - vStar))) * g x vStar)) ≤
        ∫⁻ vStar : E, ENNReal.ofReal (η₂ * ((1 + ‖vStar‖ ^ 2) * g x vStar)) := fun x ↦ by
      have hm_x : Measurable (Function.uncurry fun (v vStar : E) ↦
          ENNReal.ofReal ((A (v - vStar) - min M (A (v - vStar))) * g x vStar)) :=
        ENNReal.continuous_ofReal.measurable.comp
          (((hA_m.sub ((measurable_const (a := M)).min hA_m)).comp
            (measurable_fst.sub measurable_snd)).mul
            (hg_m.comp ((measurable_const (a := x)).prodMk measurable_snd)))
      rw [lintegral_lintegral_swap hm_x.aemeasurable]
      refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall).mono
        fun vStar hvStar ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
      have hleR : ‖vStar‖ ≤ RStar := by
        simpa [B_Rs, Metric.mem_closedBall, dist_zero_right] using hvStar
      simp_rw [ENNReal.ofReal_mul (sub_nonneg.mpr (min_le_right _ _))]
      have hm_sub : Measurable (fun v : E ↦
          ENNReal.ofReal (A (v - vStar) - min M (A (v - vStar)))) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((hA_m.sub ((measurable_const (a := M)).min hA_m)).comp
            (measurable_id.sub (measurable_const (a := vStar))))
      rw [lintegral_mul_const _ hm_sub]
      have hsh := lintegral_closedBall_sub_le (R₁ := Rv) (R₂ := RStar)
        (F := fun z ↦ ENNReal.ofReal (A z - min M (A z))) hleR
      rw [← ofReal_integral_eq_lintegral_ofReal hA_trunc_int
        (Eventually.of_forall fun _ ↦ sub_nonneg.mpr (min_le_right _ _))] at hsh
      refine (mul_le_mul_left (hsh.trans (ENNReal.ofReal_le_ofReal htrunc)) _).trans ?_
      rw [← ENNReal.ofReal_mul hη₂]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hg_nn x vStar) (by linarith [sq_nonneg ‖vStar‖])) hη₂)
    refine (lintegral_mono hx2).trans ?_
    have hm_mom : Measurable (fun p : E × E ↦
        ENNReal.ofReal (η₂ * ((1 + ‖p.2‖ ^ 2) * g p.1 p.2))) :=
      ENNReal.continuous_ofReal.measurable.comp ((measurable_const (a := η₂)).mul
        (((continuous_const.add (continuous_norm.pow 2)).comp continuous_snd).measurable.mul hg_m))
    rw [← lintegral_prod _ hm_mom.aemeasurable, ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal (hmom_i.const_mul η₂)
        (Eventually.of_forall fun p ↦ mul_nonneg hη₂ (mul_nonneg (by positivity) (hg_nn p.1 p.2))),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmom_le hη₂)
  exact (add_le_add hTerm1 hTerm2).trans_eq (by
    rw [← ENNReal.ofReal_add (mul_nonneg hη₁ hC₀) (mul_nonneg hη₂ hC₀)]; congr 1; ring)

/-- Uniform slab $L^1$ approximation of `boltzmannLossFreq B (g t x) v` by the doubly truncated
loss operator `∫ v* ∈ B_{RStar}, min M (A (v - v*)) * g t x v*`, together with `IntegrableOn` of
both operators on `(0, T] × (B_{Rx} × B_{Rv})`. -/
lemma lossFreq_sub_trunc_slab_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) {T Rx Rv RStar M η₁ η₂ C₀ : ℝ}
    (hT : 0 < T) (hRv : 0 < Rv) (hM : 0 ≤ M)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hC₀ : 0 ≤ C₀)
    (htail : ∀ vStar : EuclideanSpace ℝ (Fin d), RStar < ‖vStar‖ →
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
        boltzmannAngularIntegral B (v - vStar)) ≤ η₁ * (1 + ‖vStar‖ ^ 2))
    (htrunc : (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Rv + RStar),
        (boltzmannAngularIntegral B z - min M (boltzmannAngularIntegral B z))) ≤ η₂)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_m : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2))
    (hg_nn : ∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x v, 0 ≤ g t x v)
    (hg_mom : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 T),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖p.2‖ ^ 2) * g t p.1 p.2) volume ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (1 + ‖p.2‖ ^ 2) * g t p.1 p.2) ≤ C₀) :
    let E := EuclideanSpace ℝ (Fin d)
    let Dom : Set (ℝ × (E × E)) :=
      Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)
    let Ltr : ℝ → E → E → ℝ := fun t x v ↦
      ∫ vStar in Metric.closedBall (0 : E) RStar,
        min M (boltzmannAngularIntegral B (v - vStar)) * g t x vStar
    IntegrableOn (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (g q.1 q.2.1) q.2.2) Dom volume ∧
    IntegrableOn (fun q : ℝ × (E × E) ↦ Ltr q.1 q.2.1 q.2.2) Dom volume ∧
    (∫ q : ℝ × (E × E) in Dom, |boltzmannLossFreq B (g q.1 q.2.1) q.2.2 - Ltr q.1 q.2.1 q.2.2|) ≤
      T * (η₁ + η₂) * C₀ := by
  intro E Dom Ltr
  let A := boltzmannAngularIntegral B
  have hA_m : Measurable A := hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hL_m := measurable_boltzmannLossFreq_spacetime hB hg_m
  have hLtr_m : Measurable (fun q : ℝ × (E × E) ↦ Ltr q.1 q.2.1 q.2.2) := by
    have hK_m : Measurable (fun r : (ℝ × (E × E)) × E ↦
        min M (A (r.1.2.2 - r.2)) * g r.1.1 r.1.2.1 r.2) :=
      ((measurable_const (a := M)).min (hA_m.comp (measurable_fst.snd.snd.sub measurable_snd))).mul
        (hg_m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)))
    exact hK_m.stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨C_A, hCA_nn, hCA⟩ := boltzmann_angular_global_ball_bound hB hRv
  have hslice_all : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc 0 T),
      (∫⁻ p : E × E in Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv,
        ENNReal.ofReal (boltzmannLossFreq B (g t p.1) p.2)) ≤ ENNReal.ofReal (C_A * C₀) ∧
      (∫⁻ p : E × E in Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv,
        ENNReal.ofReal |boltzmannLossFreq B (g t p.1) p.2 - Ltr t p.1 p.2|) ≤
        ENNReal.ofReal ((η₁ + η₂) * C₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hg_mom] with t ht ⟨hmom_i, hmom_le⟩
    exact lintegral_lossFreq_sub_trunc_slice_le hB hM hη₁ hη₂ hC₀ hCA_nn hCA htail htrunc
      (hg_m.comp ((measurable_const (a := t)).prodMk measurable_id)) (hg_nn t ht) hmom_i hmom_le
  have hL_lint : (∫⁻ q : ℝ × (E × E) in Dom,
      ENNReal.ofReal (boltzmannLossFreq B (g q.1 q.2.1) q.2.2)) ≤
      ENNReal.ofReal (T * (C_A * C₀)) := by
    have hm_Le : Measurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal (boltzmannLossFreq B (g q.1 q.2.1) q.2.2)) :=
      ENNReal.continuous_ofReal.measurable.comp hL_m
    dsimp only [Dom]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm_Le.aemeasurable]
    exact (lintegral_mono_ae (hslice_all.mono fun _ h ↦ h.1)).trans_eq (by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hT.le])
  have hdiff_lint : (∫⁻ q : ℝ × (E × E) in Dom,
      ENNReal.ofReal |boltzmannLossFreq B (g q.1 q.2.1) q.2.2 - Ltr q.1 q.2.1 q.2.2|) ≤
      ENNReal.ofReal (T * (η₁ + η₂) * C₀) := by
    have hm_de : Measurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal |boltzmannLossFreq B (g q.1 q.2.1) q.2.2 - Ltr q.1 q.2.1 q.2.2|) :=
      ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp (hL_m.sub hLtr_m))
    dsimp only [Dom]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm_de.aemeasurable]
    exact (lintegral_mono_ae (hslice_all.mono fun _ h ↦ h.2)).trans_eq (by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, ← ENNReal.ofReal_mul hT.le]
      congr 1; ring)
  have hDom_m : MeasurableSet Dom :=
    measurableSet_Ioc.prod (measurableSet_closedBall.prod measurableSet_closedBall)
  have hL_int : IntegrableOn (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (g q.1 q.2.1) q.2.2)
      Dom volume :=
    ⟨hL_m.aestronglyMeasurable, by
      rw [HasFiniteIntegral]
      have hcongr : (∫⁻ q in Dom, ‖boltzmannLossFreq B (g q.1 q.2.1) q.2.2‖ₑ) =
          ∫⁻ q in Dom, ENNReal.ofReal (boltzmannLossFreq B (g q.1 q.2.1) q.2.2) :=
        lintegral_congr_ae ((ae_restrict_mem hDom_m).mono fun q hq ↦
          Real.eNorm_eq_ofReal (boltzmannLossFreq_nonneg hB (hg_nn q.1 hq.1 q.2.1) q.2.2))
      rw [hcongr]; exact lt_of_le_of_lt hL_lint ENNReal.ofReal_lt_top⟩
  have hdiff_int : IntegrableOn (fun q : ℝ × (E × E) ↦
      boltzmannLossFreq B (g q.1 q.2.1) q.2.2 - Ltr q.1 q.2.1 q.2.2) Dom volume :=
    ⟨(hL_m.sub hLtr_m).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs]]
      exact lt_of_le_of_lt hdiff_lint ENNReal.ofReal_lt_top⟩
  have hLtr_int : IntegrableOn (fun q : ℝ × (E × E) ↦ Ltr q.1 q.2.1 q.2.2) Dom volume :=
    (hL_int.sub hdiff_int).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  refine ⟨hL_int, hLtr_int, ?_⟩
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_lint
  rwa [← ofReal_integral_eq_lintegral_ofReal hdiff_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hT.le (add_nonneg hη₁ hη₂)) hC₀)] at hfin

/-- Strong $L^1((0, T] \times \overline{B}(0, R_x) \times \overline{B}(0, R_v))$ convergence of
the doubly truncated loss operator for arbitrary velocity cutoff radius `Rv : ℝ`, via
`weakBoltzmannLimit_tendsto_L1_velocityAvg` and dominated convergence in $v$. -/
lemma tendsto_L1_lossFreq_trunc_ball {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx Rv RStar M : ℝ} (hT : 0 < T) (hRx : 0 < Rx)
    (hRStar : 0 < RStar) (hM : 0 ≤ M) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ltr : (ℝ → E → E → ℝ) → ℝ → E → E → ℝ := fun g t x v ↦
      ∫ vStar in Metric.closedBall (0 : E) RStar,
        min M (boltzmannAngularIntegral B (v - vStar)) * g t x vStar
    Tendsto (fun n ↦ ∫ q : ℝ × (E × E) in
        Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv),
      |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) atTop (𝓝 0) := by
  intro E Ltr
  let A := boltzmannAngularIntegral B
  let B_Rx : Set E := Metric.closedBall 0 Rx
  let B_Rv : Set E := Metric.closedBall 0 Rv
  let B_Rs : Set E := Metric.closedBall 0 RStar
  let μtx : Measure (ℝ × E) := volume.restrict (Set.Ioc 0 T ×ˢ B_Rx)
  have hA_m : Measurable A := hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hψ_m : ∀ v : E, Measurable (fun vStar : E ↦ min M (A (v - vStar))) := fun v ↦
    (measurable_const (a := M)).min (hA_m.comp ((measurable_const (a := v)).sub measurable_id))
  have hψ_bdd : ∀ v vStar : E, |min M (A (v - vStar))| ≤ M := fun v vStar ↦ by
    rw [abs_of_nonneg (le_min hM (hB.angularIntegral_nonneg _))]; exact min_le_left _ _
  have hLtr_m : ∀ {g : ℝ → E → E → ℝ},
      Measurable (fun q : ℝ × (E × E) ↦ g q.1 q.2.1 q.2.2) →
      Measurable (fun q : ℝ × (E × E) ↦ Ltr g q.1 q.2.1 q.2.2) := fun {g} hgm ↦
    (((measurable_const (a := M)).min (hA_m.comp (measurable_fst.snd.snd.sub measurable_snd))).mul
      (hgm.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        measurable_snd)))).stronglyMeasurable.integral_prod_right.measurable
  have hslab_le : ∀ {g : ℝ → E → E → ℝ},
      (∀ t ∈ Set.Ioc (0 : ℝ) T, ∀ x v, 0 ≤ g t x v) →
      (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ, g q.1 q.2.1 q.2.2) ≤ T * W.S.C₀ →
      (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ, |g q.1 q.2.1 q.2.2|) ≤ T * W.S.C₀ :=
    fun hgnn hle ↦ by
      rwa [setIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ)
        fun q hq ↦ abs_of_nonneg (hgnn q.1 hq.1 q.2.1 q.2.2)]
  have hfn_slab : ∀ n, (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ,
      W.S.f n q.1 q.2.1 q.2.2) ≤ T * W.S.C₀ := fun n ↦ by
    have hprod : Integrable (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
      have hi : Integrable (fun q : ℝ × (E × E) ↦ W.S.f n q.1 q.2.1 q.2.2)
          (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))) :=
        (W.weak_spacetime T hT).1 n
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod _ hprod]
    calc (∫ t in Set.Ioc (0 : ℝ) T, ∫ p : E × E, W.S.f n t p.1 p.2)
        ≤ ∫ _ in Set.Ioc (0 : ℝ) T, W.S.C₀ :=
          integral_mono_ae hprod.integral_prod_left
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ W.S.integral_slice_le n ht.1.le)
      _ = T * W.S.C₀ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le]
  have hfst_slab : (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ Set.univ, W.fSt q.1 q.2.1 q.2.2) ≤
      T * W.S.C₀ := by
    have hlim := (W.weak_spacetime T hT).tendsto_setIntegral (s := Set.Ioc 0 T ×ˢ Set.univ)
      (measurableSet_Ioc.prod MeasurableSet.univ)
    rw [Measure.restrict_restrict_of_subset Subset.rfl] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall hfn_slab)
  have hv_bound : ∀ n (v : E),
      (∫ p in Set.Ioc 0 T ×ˢ B_Rx, |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v|) ≤
        2 * M * T * W.S.C₀ := fun n v ↦ by
    obtain ⟨h1i, _, h1le⟩ := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rs)
      hM (hψ_m v) (hψ_bdd v) (W.S.meas n) ((W.weak_spacetime T hT).1 n)
    obtain ⟨h2i, _, h2le⟩ := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rs)
      hM (hψ_m v) (hψ_bdd v) W.fSt_meas (W.weak_spacetime T hT).2.1
    have hsub_i : Integrable (fun p : ℝ × E ↦ |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v|)
        μtx := (h1i.sub h2i).abs
    have htri : (∫ p, |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v| ∂μtx) ≤
        (∫ p, |Ltr (W.S.f n) p.1 p.2 v| ∂μtx) + ∫ p, |Ltr W.fSt p.1 p.2 v| ∂μtx :=
      (integral_mono hsub_i (h1i.abs.add h2i.abs) fun _ ↦ abs_sub _ _).trans_eq
        (integral_add h1i.abs h2i.abs)
    have hb1 := h1le.trans (mul_le_mul_of_nonneg_left
      (hslab_le (fun t ht x v ↦ W.S.nonneg n ht.1.le x v) (hfn_slab n)) hM)
    have hb2 := h2le.trans (mul_le_mul_of_nonneg_left
      (hslab_le (fun t _ x v ↦ W.fSt_nn t x v) hfst_slab) hM)
    linarith
  let eA : ((ℝ × E) × E) ≃ᵐ (ℝ × (E × E)) := MeasurableEquiv.prodAssoc
  have hmp : MeasurePreserving eA (volume.prod volume) volume := by
    simpa only [Measure.volume_eq_prod] using
      measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) (volume : Measure E)
  have hF_eq : ∀ n,
      (∫ q : ℝ × (E × E) in Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv),
        |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) =
      ∫ v in B_Rv, ∫ p in Set.Ioc 0 T ×ˢ B_Rx,
        |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v| := fun n ↦ by
    have hpre : eA ⁻¹' (Set.Ioc 0 T ×ˢ (B_Rx ×ˢ B_Rv)) = (Set.Ioc 0 T ×ˢ B_Rx) ×ˢ B_Rv := by
      ext ⟨⟨t, x⟩, v⟩; exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.1, ⟨h.1.2, h.2⟩⟩⟩
    have hres := hmp.restrict_preimage_emb eA.measurableEmbedding (Set.Ioc 0 T ×ˢ (B_Rx ×ˢ B_Rv))
    have hdiff_i : Integrable (fun r : (ℝ × E) × E ↦
        |Ltr (W.S.f n) r.1.1 r.1.2 r.2 - Ltr W.fSt r.1.1 r.1.2 r.2|)
        (μtx.prod (volume.restrict B_Rv)) := by
      have hm_r : Measurable (fun r : (ℝ × E) × E ↦
          |Ltr (W.S.f n) r.1.1 r.1.2 r.2 - Ltr W.fSt r.1.1 r.1.2 r.2|) :=
        continuous_abs.measurable.comp (((hLtr_m (W.S.meas n)).sub (hLtr_m W.fSt_meas)).comp
          eA.measurable)
      have hm_re : Measurable (fun r : (ℝ × E) × E ↦
          ENNReal.ofReal |Ltr (W.S.f n) r.1.1 r.1.2 r.2 - Ltr W.fSt r.1.1 r.1.2 r.2|) :=
        ENNReal.continuous_ofReal.measurable.comp hm_r
      refine ⟨hm_r.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (abs_nonneg _),
        lintegral_prod_symm _ hm_re.aemeasurable]
      have hv_le : ∀ v : E, (∫⁻ p : ℝ × E, ENNReal.ofReal
            |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v| ∂μtx) ≤
          ENNReal.ofReal (2 * M * T * W.S.C₀) := fun v ↦ by
        obtain ⟨h1i, _, _⟩ := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rs)
          hM (hψ_m v) (hψ_bdd v) (W.S.meas n) ((W.weak_spacetime T hT).1 n)
        obtain ⟨h2i, _, _⟩ := velocityAvg_integrable_and_L1_le (S_x := B_Rx) (S_v := B_Rs)
          hM (hψ_m v) (hψ_bdd v) W.fSt_meas (W.weak_spacetime T hT).2.1
        have hsub_i : Integrable (fun p : ℝ × E ↦
            |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v|) μtx := (h1i.sub h2i).abs
        rw [← ofReal_integral_eq_lintegral_ofReal hsub_i
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hv_bound n v)
      exact lt_of_le_of_lt ((lintegral_mono hv_le).trans_eq (setLIntegral_const _ _))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)
    rw [← hres.integral_comp eA.measurableEmbedding (fun q : ℝ × (E × E) ↦
      |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|)]
    change (∫ r in eA ⁻¹' (Set.Ioc 0 T ×ˢ (B_Rx ×ˢ B_Rv)),
      |Ltr (W.S.f n) r.1.1 r.1.2 r.2 - Ltr W.fSt r.1.1 r.1.2 r.2| ∂volume.prod volume) = _
    rw [hpre, ← Measure.prod_restrict, integral_prod_symm _ hdiff_i]
  simp_rw [hF_eq]
  have hmain := tendsto_integral_of_dominated_convergence (fun _ : E ↦ 2 * M * T * W.S.C₀)
    (μ := volume.restrict B_Rv)
    (F := fun n (v : E) ↦ ∫ p in Set.Ioc 0 T ×ˢ B_Rx,
      |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v|)
    (f := fun _ : E ↦ (0 : ℝ))
    (fun n ↦ by
      have hm_f : Measurable (Function.uncurry fun (p : ℝ × E) (v : E) ↦
          |Ltr (W.S.f n) p.1 p.2 v - Ltr W.fSt p.1 p.2 v|) :=
        continuous_abs.measurable.comp
          (((hLtr_m (W.S.meas n)).sub (hLtr_m W.fSt_meas)).comp eA.measurable)
      exact (hm_f.stronglyMeasurable.integral_prod_left (μ := μtx)).aestronglyMeasurable)
    (integrableOn_const measure_closedBall_lt_top.ne)
    (fun n ↦ Eventually.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      exact hv_bound n v)
    (Eventually.of_forall fun v ↦
      weakBoltzmannLimit_tendsto_L1_velocityAvg hd hB W hT hRx hRStar hM (hψ_m v) (hψ_bdd v))
  simpa only [integral_zero] using hmain

/-- Reverse-cone compatibility wrapper around `tendsto_L1_lossFreq_trunc_ball` retaining the
positional radius positivity argument `hRv : 0 < Rv` (required by immutable external caller
`BoltzmannVelocityLimit.lean:331` outside this shard's `allowed_prefixes`). -/
lemma tendsto_L1_lossFreq_trunc {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx Rv RStar M : ℝ} (hT : 0 < T) (hRx : 0 < Rx) (hRv : 0 < Rv)
    (hRStar : 0 < RStar) (hM : 0 ≤ M) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ltr : (ℝ → E → E → ℝ) → ℝ → E → E → ℝ := fun g t x v ↦
      ∫ vStar in Metric.closedBall (0 : E) RStar,
        min M (boltzmannAngularIntegral B (v - vStar)) * g t x vStar
    Tendsto (fun n ↦ ∫ q : ℝ × (E × E) in
        Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv),
      |Ltr (W.S.f n) q.1 q.2.1 q.2.2 - Ltr W.fSt q.1 q.2.1 q.2.2|) atTop (𝓝 0) := by
  intro E Ltr
  let _ := hRv
  exact tendsto_L1_lossFreq_trunc_ball hd hB W hT hRx hRStar hM

/-- Pointwise `lintegral` decomposition of `|L(h)(v) - L̃_m(h)(v)|` into velocity-tail,
kernel-truncation, large-kernel, $L\log L$ large-value, and damping-denominator terms. -/
private lemma dampedLoss_sub_pt_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (m Λ : ℕ) {RStar L_cut : ℝ} (hL_ge2 : 2 ≤ L_cut)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh_m : Measurable h) (hh_nn : ∀ w, 0 ≤ h w)
    (v : EuclideanSpace ℝ (Fin d))
    (hp : Integrable (fun vStar ↦ boltzmannAngularIntegral B (v - vStar) * h vStar) volume) :
    let E := EuclideanSpace ℝ (Fin d)
    let A := boltzmannAngularIntegral B
    let Dval : E → E → ℝ := fun vStar ω ↦
      dampedCollisionDenom m (h v) (h vStar)
        (h (elasticPostVel v vStar ω)) (h (elasticPostVelStar v vStar ω))
    ENNReal.ofReal |boltzmannLossFreq B h v - dampedCollisionLossFreq B m h v| ≤
      (∫⁻ vStar : E, if RStar < ‖vStar‖ then ENNReal.ofReal (A (v - vStar) * h vStar) else 0) +
      (∫⁻ vStar : E, if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((A (v - vStar) -
        boltzmannAngularIntegral (truncBoltzmannKernel B m) (v - vStar)) * h vStar) else 0) +
      (∫⁻ vStar : E, if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((∫ ω, (if (Λ : ℝ) < B (v - vStar) ω
        then B (v - vStar) ω else 0) ∂sphereSurfaceMeasure d) * h vStar) else 0) +
      (∫⁻ vStar : E, if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((Λ : ℝ) *
        (sphereSurfaceMeasure d).real Set.univ *
        (h vStar * |Real.log (h vStar)| / Real.log L_cut)) else 0) +
      ∫⁻ vStar : E, if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((Λ : ℝ) * L_cut) *
        ∫⁻ ω, ENNReal.ofReal |(Dval vStar ω)⁻¹ - 1| ∂sphereSurfaceMeasure d else 0 := by
  intro E A Dval
  have hlogL_pos : 0 < Real.log L_cut := Real.log_pos (by linarith)
  have hA_m : Measurable A := hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hm_tB : Measurable (boltzmannAngularIntegral (truncBoltzmannKernel B m)) :=
    (measurable_truncBoltzmannKernel hB.measurable m).stronglyMeasurable
      |>.integral_prod_right.measurable
  have hm_hi : Measurable (fun z : E ↦
      ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) :=
    (Measurable.ite (measurableSet_lt measurable_const hB.measurable) hB.measurable
      measurable_const).stronglyMeasurable.integral_prod_right.measurable
  have hshift_ae : ∀ᵐ vStar : E ∂volume, Integrable (B (v - vStar)) (sphereSurfaceMeasure d) :=
    (Measure.measurePreserving_sub_left (volume : Measure E) v).quasiMeasurePreserving.ae
      hB.ae_integrable
  let t1 : E → ℝ≥0∞ := fun vStar ↦
    if RStar < ‖vStar‖ then ENNReal.ofReal (A (v - vStar) * h vStar) else 0
  let t2 : E → ℝ≥0∞ := fun vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((A (v - vStar) -
      boltzmannAngularIntegral (truncBoltzmannKernel B m) (v - vStar)) * h vStar) else 0
  let t3 : E → ℝ≥0∞ := fun vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((∫ ω, (if (Λ : ℝ) < B (v - vStar) ω then
      B (v - vStar) ω else 0) ∂sphereSurfaceMeasure d) * h vStar) else 0
  let t4 : E → ℝ≥0∞ := fun vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((Λ : ℝ) * (sphereSurfaceMeasure d).real Set.univ *
      (h vStar * |Real.log (h vStar)| / Real.log L_cut)) else 0
  let t5 : E → ℝ≥0∞ := fun vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((Λ : ℝ) * L_cut) *
      ∫⁻ ω, ENNReal.ofReal |(Dval vStar ω)⁻¹ - 1| ∂sphereSurfaceMeasure d else 0
  have hm_Dω : ∀ vStar : E, Measurable (fun ω : E ↦ ENNReal.ofReal |(Dval vStar ω)⁻¹ - 1|) :=
    fun vStar ↦ by
      have hp1 : Measurable (fun ω : E ↦ elasticPostVel v vStar ω) := by
        simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
      have hp2 : Measurable (fun ω : E ↦ elasticPostVelStar v vStar ω) := by
        simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
      have h1 : Measurable (fun ω : E ↦ h (elasticPostVel v vStar ω)) := hh_m.comp hp1
      have h2 : Measurable (fun ω : E ↦ h (elasticPostVelStar v vStar ω)) := hh_m.comp hp2
      dsimp only [Dval]; simp only [dampedCollisionDenom_apply]
      exact ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        (((measurable_const.add (measurable_const.mul
          (((((measurable_const.add measurable_const).add h1).add h2).add measurable_const).add
            (h1.mul h2)))).inv).sub measurable_const))
  have hm1 : Measurable t1 :=
    Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
      (ENNReal.continuous_ofReal.measurable.comp
        ((hA_m.comp ((measurable_const (a := v)).sub measurable_id)).mul hh_m)) measurable_const
  have hm2 : Measurable t2 :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (ENNReal.continuous_ofReal.measurable.comp
        (((hA_m.sub hm_tB).comp ((measurable_const (a := v)).sub measurable_id)).mul hh_m))
      measurable_const
  have hm3 : Measurable t3 :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (ENNReal.continuous_ofReal.measurable.comp
        ((hm_hi.comp ((measurable_const (a := v)).sub measurable_id)).mul hh_m)) measurable_const
  have hm4 : Measurable t4 :=
    Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
        ((hh_m.mul (continuous_abs.measurable.comp (Real.measurable_log.comp hh_m))).div_const _)))
      measurable_const
  rw [abs_of_nonneg (sub_nonneg.mpr
    (dampedCollisionLossFreq_le_boltzmannLossFreq hB m hh_m hh_nn v hp))]
  have hswap : ∀ vStar ω, dampedCollisionDenom m
      (h (elasticPostVel v vStar ω)) (h (elasticPostVelStar v vStar ω))
      (h v) (h vStar) = Dval vStar ω := fun vStar ω ↦
    dampedCollisionDenom_swap_pairs m _ _ _ _
  have hdm_i : Integrable (fun vStar : E ↦
      ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
        Dval vStar ω ∂sphereSurfaceMeasure d) volume := by
    have hm_in : Measurable (fun vStar : E ↦
        ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
          Dval vStar ω ∂sphereSurfaceMeasure d) := by
      have hp1 : Measurable (fun q : E × E ↦ elasticPostVel v q.1 q.2) := by
        simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
      have hp2 : Measurable (fun q : E × E ↦ elasticPostVelStar v q.1 q.2) := by
        simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
      have hden : Measurable (fun q : E × E ↦ Dval q.1 q.2) := by
        dsimp only [Dval]; simp only [dampedCollisionDenom_apply]
        have h1 : Measurable (fun _ : E × E ↦ h v) := measurable_const
        have h2 : Measurable (fun q : E × E ↦ h q.1) := hh_m.comp measurable_fst
        have h3 : Measurable (fun q : E × E ↦ h (elasticPostVel v q.1 q.2)) := hh_m.comp hp1
        have h4 : Measurable (fun q : E × E ↦ h (elasticPostVelStar v q.1 q.2)) := hh_m.comp hp2
        exact measurable_const.add (measurable_const.mul
          (((((h1.add h2).add h3).add h4).add (h1.mul h2)).add (h3.mul h4)))
      exact (((measurable_truncBoltzmannKernel_comp hB.measurable m
        ((measurable_const (a := v)).sub measurable_fst) measurable_snd).mul
        (hh_m.comp measurable_fst)).div hden).stronglyMeasurable.integral_prod_right.measurable
    refine hp.mono' hm_in.aestronglyMeasurable (hshift_ae.mono fun vStar hBi ↦ ?_)
    have hnn_in : 0 ≤ ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
        Dval vStar ω ∂sphereSurfaceMeasure d :=
      integral_nonneg fun ω ↦ div_nonneg
        (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _) (hh_nn _))
        (zero_le_one.trans (dampedCollisionDenom_ge_one (hh_nn _) (hh_nn _)
          (hh_nn _) (hh_nn _)))
    rw [Real.norm_of_nonneg hnn_in]
    change _ ≤ (∫ ω, B (v - vStar) ω ∂sphereSurfaceMeasure d) * h vStar
    rw [← integral_mul_const]
    exact integral_mono (integrable_dampedLoss_omega hB m hh_m hh_nn hBi) (hBi.mul_const _)
      fun ω ↦ (div_le_self (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _) (hh_nn _))
        (dampedCollisionDenom_ge_one (hh_nn _) (hh_nn _) (hh_nn _) (hh_nn _))).trans
        (mul_le_mul_of_nonneg_right (truncBoltzmannKernel_le hB.nonneg m _ _) (hh_nn _))
  have hsub_eq : boltzmannLossFreq B h v - dampedCollisionLossFreq B m h v =
      ∫ vStar, (A (v - vStar) * h vStar -
        ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
          Dval vStar ω ∂sphereSurfaceMeasure d) := by
    have hL_dm : dampedCollisionLossFreq B m h v =
        ∫ vStar, ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
          Dval vStar ω ∂sphereSurfaceMeasure d := by
      change (∫ vStar, ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
        dampedCollisionDenom m (h (elasticPostVel v vStar ω)) (h (elasticPostVelStar v vStar ω))
          (h v) (h vStar) ∂sphereSurfaceMeasure d) = _
      simp_rw [hswap]
    change (∫ vStar, A (v - vStar) * h vStar) - _ = _
    rw [hL_dm, ← integral_sub hp hdm_i]
  have hnn_sub : ∀ᵐ vStar : E ∂volume, 0 ≤ A (v - vStar) * h vStar -
      ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
        Dval vStar ω ∂sphereSurfaceMeasure d :=
    hshift_ae.mono fun vStar hBi ↦ by
      rw [sub_nonneg]
      change _ ≤ (∫ ω, B (v - vStar) ω ∂sphereSurfaceMeasure d) * h vStar
      rw [← integral_mul_const]
      exact integral_mono (integrable_dampedLoss_omega hB m hh_m hh_nn hBi) (hBi.mul_const _)
        fun ω ↦ (div_le_self (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _) (hh_nn _))
          (dampedCollisionDenom_ge_one (hh_nn _) (hh_nn _) (hh_nn _) (hh_nn _))).trans
          (mul_le_mul_of_nonneg_right (truncBoltzmannKernel_le hB.nonneg m _ _) (hh_nn _))
  have hdiff_v : Integrable (fun vStar : E ↦ A (v - vStar) * h vStar -
      ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
        Dval vStar ω ∂sphereSurfaceMeasure d) volume := hp.sub hdm_i
  change ENNReal.ofReal _ ≤ (∫⁻ vStar, t1 vStar) + (∫⁻ vStar, t2 vStar) +
    (∫⁻ vStar, t3 vStar) + (∫⁻ vStar, t4 vStar) + ∫⁻ vStar, t5 vStar
  have hm12 : Measurable (fun vStar : E ↦ t1 vStar + t2 vStar) := hm1.add hm2
  have hm123 : Measurable (fun vStar : E ↦ t1 vStar + t2 vStar + t3 vStar) := hm12.add hm3
  have hm1234 : Measurable (fun vStar : E ↦ t1 vStar + t2 vStar + t3 vStar + t4 vStar) :=
    hm123.add hm4
  rw [hsub_eq, ofReal_integral_eq_lintegral_ofReal hdiff_v hnn_sub,
    ← lintegral_add_left hm1, ← lintegral_add_left hm12, ← lintegral_add_left hm123,
    ← lintegral_add_left hm1234]
  refine lintegral_mono_ae (hshift_ae.mono fun vStar hBi ↦ ?_)
  by_cases hv : RStar < ‖vStar‖
  · have hnn_dm : 0 ≤ ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
        Dval vStar ω ∂sphereSurfaceMeasure d :=
      integral_nonneg fun ω ↦ div_nonneg
        (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _) (hh_nn _))
        (zero_le_one.trans (dampedCollisionDenom_ge_one (hh_nn _) (hh_nn _)
          (hh_nn _) (hh_nn _)))
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ hnn_dm)).trans ?_
    have ht1_eq : t1 vStar = ENNReal.ofReal (A (v - vStar) * h vStar) := by
      dsimp only [t1]; simp [hv]
    rw [← ht1_eq]
    exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
  · have hv_le : ‖vStar‖ ≤ RStar := not_lt.mp hv
    have hBmi : Integrable (truncBoltzmannKernel B m (v - vStar)) (sphereSurfaceMeasure d) :=
      hBi.mono' (measurable_truncBoltzmannKernel_comp hB.measurable m measurable_const
        measurable_id).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)]
          exact truncBoltzmannKernel_le hB.nonneg m _ _)
    have hdm_ω := integrable_dampedLoss_omega hB m hh_m hh_nn hBi
    have hsplit_ω : A (v - vStar) * h vStar -
        (∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
          Dval vStar ω ∂sphereSurfaceMeasure d) =
        (A (v - vStar) - boltzmannAngularIntegral (truncBoltzmannKernel B m) (v - vStar)) *
          h vStar +
        ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar *
          (1 - (Dval vStar ω)⁻¹) ∂sphereSurfaceMeasure d := by
      have h1 : boltzmannAngularIntegral (truncBoltzmannKernel B m) (v - vStar) * h vStar -
          (∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar /
            Dval vStar ω ∂sphereSurfaceMeasure d) =
          ∫ ω, truncBoltzmannKernel B m (v - vStar) ω * h vStar *
            (1 - (Dval vStar ω)⁻¹) ∂sphereSurfaceMeasure d := by
        change (∫ ω, truncBoltzmannKernel B m (v - vStar) ω ∂sphereSurfaceMeasure d) * h vStar -
            _ = _
        rw [← integral_mul_const, ← integral_sub (hBmi.mul_const _) hdm_ω]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          dsimp only [Pi.sub_apply]; rw [div_eq_mul_inv]; ring)
      linarith
    have hnn_1 : 0 ≤ (A (v - vStar) -
        boltzmannAngularIntegral (truncBoltzmannKernel B m) (v - vStar)) * h vStar :=
      mul_nonneg (sub_nonneg.mpr (integral_mono hBmi hBi
        fun ω ↦ truncBoltzmannKernel_le hB.nonneg m _ _)) (hh_nn _)
    have hnn_2_pt : ∀ ω, 0 ≤ truncBoltzmannKernel B m (v - vStar) ω * h vStar *
        (1 - (Dval vStar ω)⁻¹) := fun ω ↦
      mul_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _) (hh_nn _))
        (sub_nonneg.mpr (inv_le_one_of_one_le₀
          (dampedCollisionDenom_ge_one (hh_nn _) (hh_nn _) (hh_nn _) (hh_nn _))))
    have h2_int : Integrable (fun ω ↦ truncBoltzmannKernel B m (v - vStar) ω * h vStar *
        (1 - (Dval vStar ω)⁻¹)) (sphereSurfaceMeasure d) :=
      ((hBmi.mul_const _).sub hdm_ω).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.sub_apply]; rw [div_eq_mul_inv]; ring)
    rw [hsplit_ω, ENNReal.ofReal_add hnn_1 (integral_nonneg hnn_2_pt),
      ofReal_integral_eq_lintegral_ofReal h2_int (Eventually.of_forall hnn_2_pt)]
    have h2_le : (∫⁻ ω, ENNReal.ofReal (truncBoltzmannKernel B m (v - vStar) ω * h vStar *
          (1 - (Dval vStar ω)⁻¹)) ∂sphereSurfaceMeasure d) ≤
        t3 vStar + t4 vStar + t5 vStar := by
      have hm_hi_ω : Measurable (fun ω : E ↦ ENNReal.ofReal
          ((if (Λ : ℝ) < B (v - vStar) ω then B (v - vStar) ω else 0) * h vStar)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((Measurable.ite (measurableSet_lt measurable_const
            (hB.measurable.comp ((measurable_const (a := v - vStar)).prodMk measurable_id)))
            (hB.measurable.comp ((measurable_const (a := v - vStar)).prodMk measurable_id))
            measurable_const).mul measurable_const)
      have hhi_i : Integrable (fun ω ↦ (if (Λ : ℝ) < B (v - vStar) ω then
          B (v - vStar) ω else 0) * h vStar) (sphereSurfaceMeasure d) :=
        (hBi.mul_const _).mono' ((Measurable.ite (measurableSet_lt measurable_const
          (hB.measurable.comp ((measurable_const (a := v - vStar)).prodMk measurable_id)))
          (hB.measurable.comp ((measurable_const (a := v - vStar)).prodMk measurable_id))
          measurable_const).mul measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            split_ifs
            · rw [Real.norm_of_nonneg (mul_nonneg (hB.nonneg _ _) (hh_nn _))]
            · rw [zero_mul, norm_zero]; exact mul_nonneg (hB.nonneg _ _) (hh_nn _))
      have ht3_eq : t3 vStar = ∫⁻ ω, ENNReal.ofReal ((if (Λ : ℝ) < B (v - vStar) ω then
          B (v - vStar) ω else 0) * h vStar) ∂sphereSurfaceMeasure d := by
        dsimp only [t3]; simp only [hv_le, ↓reduceIte]
        rw [← integral_mul_const,
          ofReal_integral_eq_lintegral_ofReal hhi_i (Eventually.of_forall fun ω ↦ by
            dsimp only; split_ifs
            · exact mul_nonneg (hB.nonneg _ _) (hh_nn _)
            · simp)]
      have ht4_eq : t4 vStar = ∫⁻ _ : E, ENNReal.ofReal ((Λ : ℝ) *
          (h vStar * |Real.log (h vStar)| / Real.log L_cut))
          ∂sphereSurfaceMeasure d := by
        dsimp only [t4]; simp only [hv_le, ↓reduceIte]
        rw [lintegral_const,
          ← ENNReal.ofReal_toReal (measure_lt_top (sphereSurfaceMeasure d) Set.univ).ne,
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg Λ)
            (div_nonneg (mul_nonneg (hh_nn _) (abs_nonneg _)) hlogL_pos.le)),
          ← Measure.real_def]
        congr 1; ring
      have ht5_eq : t5 vStar = ∫⁻ ω, ENNReal.ofReal ((Λ : ℝ) * L_cut) *
          ENNReal.ofReal |(Dval vStar ω)⁻¹ - 1| ∂sphereSurfaceMeasure d := by
        dsimp only [t5]; simp only [hv_le, ↓reduceIte]
        rw [← lintegral_const_mul _ (hm_Dω vStar)]
      have hm_hi4 : Measurable (fun ω : E ↦
          ENNReal.ofReal ((if (Λ : ℝ) < B (v - vStar) ω then B (v - vStar) ω else 0) *
            h vStar) +
          ENNReal.ofReal ((Λ : ℝ) *
            (h vStar * |Real.log (h vStar)| / Real.log L_cut))) :=
        hm_hi_ω.add measurable_const
      rw [ht3_eq, ht4_eq, ht5_eq, ← lintegral_add_left hm_hi_ω, ← lintegral_add_left hm_hi4]
      refine lintegral_mono fun ω ↦ ?_
      have hD_ge := dampedCollisionDenom_ge_one (m := m) (hh_nn v) (hh_nn vStar)
        (hh_nn (elasticPostVel v vStar ω)) (hh_nn (elasticPostVelStar v vStar ω))
      have hinv_le : (Dval vStar ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD_ge
      have h1mD_le : 1 - (Dval vStar ω)⁻¹ ≤ 1 := by
        linarith [inv_nonneg.mpr (zero_le_one.trans hD_ge)]
      by_cases hBgt : (Λ : ℝ) < B (v - vStar) ω
      · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_add_right (le_add_right le_rfl))
        simp only [hBgt, ↓reduceIte]
        exact (mul_le_of_le_one_right (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
          (hh_nn _)) h1mD_le).trans
          (mul_le_mul_of_nonneg_right (truncBoltzmannKernel_le hB.nonneg m _ _) (hh_nn _))
      · have hBle : truncBoltzmannKernel B m (v - vStar) ω ≤ (Λ : ℝ) :=
          (truncBoltzmannKernel_le hB.nonneg m _ _).trans (not_lt.mp hBgt)
        by_cases hfgt : L_cut < h vStar
        · refine (ENNReal.ofReal_le_ofReal ?_).trans (le_add_right (le_add_left le_rfl))
          have hlog_ge : Real.log L_cut ≤ |Real.log (h vStar)| := by
            have h1 := Real.log_le_log (by linarith) hfgt.le
            rw [abs_of_nonneg (hlogL_pos.le.trans h1)]; exact h1
          have hf_le : h vStar ≤ h vStar * |Real.log (h vStar)| / Real.log L_cut :=
            (le_div_iff₀ hlogL_pos).mpr (mul_le_mul_of_nonneg_left hlog_ge (hh_nn _))
          exact (mul_le_of_le_one_right (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
            (hh_nn _)) h1mD_le).trans (mul_le_mul hBle hf_le (hh_nn _) (Nat.cast_nonneg Λ))
        · have hfle : h vStar ≤ L_cut := not_lt.mp hfgt
          have hprod_le : truncBoltzmannKernel B m (v - vStar) ω * h vStar *
              (1 - (Dval vStar ω)⁻¹) ≤ ((Λ : ℝ) * L_cut) * |(Dval vStar ω)⁻¹ - 1| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hinv_le), neg_sub]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hBle hfle (hh_nn _) (Nat.cast_nonneg Λ)) (sub_nonneg.mpr hinv_le)
          refine (ENNReal.ofReal_le_ofReal hprod_le).trans ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg Λ) (by linarith))]
          exact le_add_left le_rfl
    have ht2_eq : t2 vStar = ENNReal.ofReal ((A (v - vStar) -
        boltzmannAngularIntegral (truncBoltzmannKernel B m) (v - vStar)) * h vStar) := by
      dsimp only [t2]; simp [hv_le]
    rw [← ht2_eq]
    calc t2 vStar + (∫⁻ ω, ENNReal.ofReal (truncBoltzmannKernel B m (v - vStar) ω *
            h vStar * (1 - (Dval vStar ω)⁻¹)) ∂sphereSurfaceMeasure d)
        ≤ t2 vStar + (t3 vStar + t4 vStar + t5 vStar) := add_le_add le_rfl h2_le
      _ ≤ t1 vStar + t2 vStar + t3 vStar + t4 vStar + t5 vStar := by
          simp only [add_assoc]; exact le_add_left le_rfl

/-- Single-time-slice `lintegral` bound on the discrepancy `|L(g) - L̃_m(g)|` over `B_{Rx} × B_{Rv}`
decomposed into velocity-tail, kernel-truncation, large-kernel, $L\log L$ large-value, and
damping-denominator pieces. -/
lemma lintegral_lossFreq_sub_damped_slice_le {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (m Λ : ℕ)
    {Rx Rv RStar η₁ L_cut C₀ cLog : ℝ} (hRv : 0 < Rv) (hη₁ : 0 ≤ η₁) (hL_ge2 : 2 ≤ L_cut)
    (htail : ∀ vStar : EuclideanSpace ℝ (Fin d), RStar < ‖vStar‖ →
      (∫ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) Rv,
        boltzmannAngularIntegral B (v - vStar)) ≤ η₁ * (1 + ‖vStar‖ ^ 2))
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_m : Measurable (Function.uncurry g)) (hg_nn : ∀ x v, 0 ≤ g x v)
    (hg_int : Integrable (Function.uncurry g) volume)
    (hg_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), g p.1 p.2) ≤ C₀)
    (hg_mom_i : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) volume)
    (hg_mom_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 + ‖p.2‖ ^ 2) * g p.1 p.2) ≤ C₀)
    (hg_llogl_i : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      g p.1 p.2 * |Real.log (g p.1 p.2)|) volume)
    (hg_llogl_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      g p.1 p.2 * |Real.log (g p.1 p.2)|) ≤ cLog) :
    let E := EuclideanSpace ℝ (Fin d)
    let A := boltzmannAngularIntegral B
    let R_big : ℝ := max Rv RStar
    let Dval : E → E → E → E → ℝ := fun x v vStar ω ↦
      dampedCollisionDenom m (g x v) (g x vStar)
        (g x (elasticPostVel v vStar ω)) (g x (elasticPostVelStar v vStar ω))
    (∫⁻ p : E × E in Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv,
      ENNReal.ofReal |boltzmannLossFreq B (g p.1) p.2 -
        dampedCollisionLossFreq B m (g p.1) p.2|) ≤
      ENNReal.ofReal (η₁ * C₀) +
      ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) * C₀) +
      ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) * C₀) +
      ENNReal.ofReal ((Λ : ℝ) * volume.real (Metric.closedBall (0 : E) Rv) *
        (sphereSurfaceMeasure d).real Set.univ * cLog / Real.log L_cut) +
      ENNReal.ofReal ((Λ : ℝ) * L_cut) *
        (∫⁻ x in Metric.closedBall 0 Rx, ∫⁻ r : (E × E) × E in
          (Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ,
            ENNReal.ofReal |(Dval x r.1.1 r.1.2 r.2)⁻¹ - 1|
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) := by
  intro E A R_big Dval
  let B_Rx : Set E := Metric.closedBall 0 Rx
  let B_Rv : Set E := Metric.closedBall 0 Rv
  let B_Rs : Set E := Metric.closedBall 0 RStar
  have hlogL_pos : 0 < Real.log L_cut := Real.log_pos (by linarith)
  have hA_m : Measurable A := hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hm_tB : Measurable (boltzmannAngularIntegral (truncBoltzmannKernel B m)) :=
    (measurable_truncBoltzmannKernel hB.measurable m).stronglyMeasurable
      |>.integral_prod_right.measurable
  have hm_hi : Measurable (fun z : E ↦
      ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) :=
    (Measurable.ite (measurableSet_lt measurable_const hB.measurable) hB.measurable
      measurable_const).stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨_, _, hCA⟩ := boltzmann_angular_global_ball_bound hB hRv
  obtain ⟨_, _, hLt_ae⟩ := integrableOn_boltzmannLossFreq_ball hB hCA hg_m hg_nn hg_mom_i
  let T1 : E × E → E → ℝ≥0∞ := fun p vStar ↦
    if RStar < ‖vStar‖ then ENNReal.ofReal (A (p.2 - vStar) * g p.1 vStar) else 0
  let T2 : E × E → E → ℝ≥0∞ := fun p vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((A (p.2 - vStar) -
      boltzmannAngularIntegral (truncBoltzmannKernel B m) (p.2 - vStar)) * g p.1 vStar) else 0
  let T3 : E × E → E → ℝ≥0∞ := fun p vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((∫ ω, (if (Λ : ℝ) < B (p.2 - vStar) ω then
      B (p.2 - vStar) ω else 0) ∂sphereSurfaceMeasure d) * g p.1 vStar) else 0
  let T4 : E × E → E → ℝ≥0∞ := fun p vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((Λ : ℝ) * (sphereSurfaceMeasure d).real Set.univ *
      (g p.1 vStar * |Real.log (g p.1 vStar)| / Real.log L_cut)) else 0
  let T5 : E × E → E → ℝ≥0∞ := fun p vStar ↦
    if ‖vStar‖ ≤ RStar then ENNReal.ofReal ((Λ : ℝ) * L_cut) *
      ∫⁻ ω, ENNReal.ofReal |(Dval p.1 p.2 vStar ω)⁻¹ - 1| ∂sphereSurfaceMeasure d else 0
  have hs_lt : MeasurableSet {q : (E × E) × E | RStar < ‖q.2‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_snd)
  have hs_le : MeasurableSet {q : (E × E) × E | ‖q.2‖ ≤ RStar} :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  have hm_T1 : Measurable (Function.uncurry T1) := Measurable.ite hs_lt
    (ENNReal.continuous_ofReal.measurable.comp
      ((hA_m.comp (measurable_fst.snd.sub measurable_snd)).mul
        (hg_m.comp (measurable_fst.fst.prodMk measurable_snd)))) measurable_const
  have hm_T2 : Measurable (Function.uncurry T2) := Measurable.ite hs_le
    (ENNReal.continuous_ofReal.measurable.comp
      (((hA_m.sub hm_tB).comp (measurable_fst.snd.sub measurable_snd)).mul
        (hg_m.comp (measurable_fst.fst.prodMk measurable_snd)))) measurable_const
  have hm_T3 : Measurable (Function.uncurry T3) := Measurable.ite hs_le
    (ENNReal.continuous_ofReal.measurable.comp
      ((hm_hi.comp (measurable_fst.snd.sub measurable_snd)).mul
        (hg_m.comp (measurable_fst.fst.prodMk measurable_snd)))) measurable_const
  have hm_T4 : Measurable (Function.uncurry T4) := Measurable.ite hs_le
    (ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
      (((hg_m.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (continuous_abs.measurable.comp (Real.measurable_log.comp
          (hg_m.comp (measurable_fst.fst.prodMk measurable_snd))))).div_const _)))
    measurable_const
  have hm_D5 : Measurable (fun r : ((E × E) × E) × E ↦
      ENNReal.ofReal |(Dval r.1.1.1 r.1.1.2 r.1.2 r.2)⁻¹ - 1|) := by
    have hp1 : Measurable (fun r : ((E × E) × E) × E ↦
        (r.1.1.1, elasticPostVel r.1.1.2 r.1.2 r.2)) := by
      simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
    have hp2 : Measurable (fun r : ((E × E) × E) × E ↦
        (r.1.1.1, elasticPostVelStar r.1.1.2 r.1.2 r.2)) := by
      simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
    have ha1 : Measurable (fun r : ((E × E) × E) × E ↦ g r.1.1.1 r.1.1.2) :=
      hg_m.comp (measurable_fst.fst.fst.prodMk measurable_fst.fst.snd)
    have ha2 : Measurable (fun r : ((E × E) × E) × E ↦ g r.1.1.1 r.1.2) :=
      hg_m.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)
    have hb1 := hg_m.comp hp1; have hb2 := hg_m.comp hp2
    dsimp only [Dval]; simp only [dampedCollisionDenom_apply]
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
      (((measurable_const.add (measurable_const.mul
        (((((ha1.add ha2).add hb1).add hb2).add (ha1.mul ha2)).add
          (hb1.mul hb2)))).inv).sub measurable_const))
  have hm_T5 : Measurable (Function.uncurry T5) :=
    Measurable.ite hs_le (measurable_const.mul hm_D5.lintegral_prod_right') measurable_const
  have hpt_p : ∀ᵐ p : E × E ∂volume.restrict (B_Rx ×ˢ B_Rv),
      ENNReal.ofReal |boltzmannLossFreq B (g p.1) p.2 - dampedCollisionLossFreq B m (g p.1) p.2| ≤
        (∫⁻ vStar : E, T1 p vStar) + (∫⁻ vStar : E, T2 p vStar) +
        (∫⁻ vStar : E, T3 p vStar) + (∫⁻ vStar : E, T4 p vStar) +
        ∫⁻ vStar : E, T5 p vStar :=
    (ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Set.subset_univ _) Subset.rfl : B_Rx ×ˢ B_Rv ⊆ Set.univ ×ˢ B_Rv) hLt_ae).mono
      fun p hp ↦ dampedLoss_sub_pt_le hB m Λ hL_ge2 hg_m.of_uncurry_left (hg_nn p.1) p.2 hp
  refine (lintegral_mono_ae hpt_p).trans ?_
  have hiT1 : Measurable (fun p : E × E ↦ ∫⁻ vStar : E, T1 p vStar) := hm_T1.lintegral_prod_right'
  have hiT2 : Measurable (fun p : E × E ↦ ∫⁻ vStar : E, T2 p vStar) := hm_T2.lintegral_prod_right'
  have hiT3 : Measurable (fun p : E × E ↦ ∫⁻ vStar : E, T3 p vStar) := hm_T3.lintegral_prod_right'
  have hiT4 : Measurable (fun p : E × E ↦ ∫⁻ vStar : E, T4 p vStar) := hm_T4.lintegral_prod_right'
  have hi12 : Measurable (fun p : E × E ↦ (∫⁻ vStar, T1 p vStar) + ∫⁻ vStar, T2 p vStar) :=
    hiT1.add hiT2
  have hi123 : Measurable (fun p : E × E ↦
      (∫⁻ vStar, T1 p vStar) + (∫⁻ vStar, T2 p vStar) + ∫⁻ vStar, T3 p vStar) := hi12.add hiT3
  have hi1234 : Measurable (fun p : E × E ↦
      (∫⁻ vStar, T1 p vStar) + (∫⁻ vStar, T2 p vStar) + (∫⁻ vStar, T3 p vStar) +
        ∫⁻ vStar, T4 p vStar) := hi123.add hiT4
  rw [lintegral_add_left hi1234, lintegral_add_left hi123, lintegral_add_left hi12,
    lintegral_add_left hiT1]
  have hB1 : (∫⁻ p : E × E in B_Rx ×ˢ B_Rv, ∫⁻ vStar : E, T1 p vStar) ≤
      ENNReal.ofReal (η₁ * C₀) := by
    refine (lintegral_mono_set (Set.prod_mono (Set.subset_univ _) Subset.rfl :
      B_Rx ×ˢ B_Rv ⊆ Set.univ ×ˢ B_Rv)).trans ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hiT1.aemeasurable]
    have hx : ∀ x : E, (∫⁻ v in B_Rv, ∫⁻ vStar : E, T1 (x, v) vStar) ≤
        ∫⁻ vStar : E, ENNReal.ofReal (η₁ * ((1 + ‖vStar‖ ^ 2) * g x vStar)) := fun x ↦ by
      have hm1_x : Measurable (Function.uncurry fun (v vStar : E) ↦ T1 (x, v) vStar) :=
        Measurable.ite (measurableSet_lt measurable_const
          (continuous_norm.measurable.comp measurable_snd))
          (ENNReal.continuous_ofReal.measurable.comp
            ((hA_m.comp (measurable_fst.sub measurable_snd)).mul
              (hg_m.comp ((measurable_const (a := x)).prodMk measurable_snd)))) measurable_const
      rw [lintegral_lintegral_swap hm1_x.aemeasurable]
      refine lintegral_mono fun vStar ↦ ?_
      by_cases hv : RStar < ‖vStar‖
      · dsimp only [T1]; simp only [hv, ↓reduceIte]
        simp_rw [ENNReal.ofReal_mul' (hg_nn x vStar)]
        have hm_Av : Measurable (fun v : E ↦ ENNReal.ofReal (A (v - vStar))) :=
          ENNReal.continuous_ofReal.measurable.comp
            (hA_m.comp (measurable_id.sub (measurable_const (a := vStar))))
        rw [lintegral_mul_const _ hm_Av,
          ← ofReal_integral_eq_lintegral_ofReal (integrableOn_angular_sub_ball hB Rv vStar)
            (Eventually.of_forall fun _ ↦ hB.angularIntegral_nonneg _),
          ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ hB.angularIntegral_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (htail vStar hv) (hg_nn x vStar))
      · dsimp only [T1]; simp [hv]
    refine (lintegral_mono hx).trans ?_
    have hm_m : Measurable (fun p : E × E ↦ ENNReal.ofReal (η₁ * ((1 + ‖p.2‖ ^ 2) * g p.1 p.2))) :=
      ENNReal.continuous_ofReal.measurable.comp ((measurable_const (a := η₁)).mul
        (((continuous_const.add (continuous_norm.pow 2)).comp continuous_snd).measurable.mul hg_m))
    rw [← lintegral_prod _ hm_m.aemeasurable, ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal (hg_mom_i.const_mul _)
        (Eventually.of_forall fun p ↦ mul_nonneg hη₁ (mul_nonneg (by positivity) (hg_nn p.1 p.2))),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_mom_le hη₁)
  have hB2 : (∫⁻ p : E × E in B_Rx ×ˢ B_Rv, ∫⁻ vStar : E, T2 p vStar) ≤
      ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) * C₀) := by
    have hAi := hB.locallyIntegrable_angularIntegral.integrableOn_isCompact
      (isCompact_closedBall (0 : E) (Rv + RStar))
    have hnn_sub_z : ∀ᵐ z : E ∂volume.restrict (Metric.closedBall (0 : E) (Rv + RStar)),
        0 ≤ A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z :=
      (ae_restrict_of_ae hB.ae_integrable).mono fun z hBz ↦ by
        have hBmi : Integrable (truncBoltzmannKernel B m z) (sphereSurfaceMeasure d) :=
          hBz.mono' (measurable_truncBoltzmannKernel_comp hB.measurable m measurable_const
            measurable_id).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)]
              exact truncBoltzmannKernel_le hB.nonneg m _ _)
        exact sub_nonneg.mpr
          (integral_mono hBmi hBz fun ω ↦ truncBoltzmannKernel_le hB.nonneg m _ _)
    have hsub_i : IntegrableOn (fun z : E ↦
        A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)
        (Metric.closedBall (0 : E) (Rv + RStar)) volume :=
      hAi.mono' (hA_m.sub hm_tB).aestronglyMeasurable (hnn_sub_z.mono fun z hz ↦ by
        have hnn : 0 ≤ boltzmannAngularIntegral (truncBoltzmannKernel B m) z :=
          integral_nonneg fun ω ↦ truncBoltzmannKernel_nonneg hB.nonneg m _ _
        rw [Real.norm_of_nonneg hz]; linarith)
    have hI_nn : 0 ≤ ∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z) :=
      integral_nonneg_of_ae hnn_sub_z
    refine (lintegral_mono_set (Set.prod_mono (Set.subset_univ _) Subset.rfl :
      B_Rx ×ˢ B_Rv ⊆ Set.univ ×ˢ B_Rv)).trans ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hiT2.aemeasurable]
    have hx : ∀ x : E, (∫⁻ v in B_Rv, ∫⁻ vStar : E, T2 (x, v) vStar) ≤
        ENNReal.ofReal (∫ z in Metric.closedBall (0 : E) (Rv + RStar),
          (A z - boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) *
        ∫⁻ vStar : E, ENNReal.ofReal (g x vStar) := fun x ↦ by
      have hm2_x : Measurable (Function.uncurry fun (v vStar : E) ↦ T2 (x, v) vStar) :=
        Measurable.ite (measurableSet_le (continuous_norm.measurable.comp measurable_snd)
          measurable_const)
          (ENNReal.continuous_ofReal.measurable.comp
            (((hA_m.sub hm_tB).comp (measurable_fst.sub measurable_snd)).mul
              (hg_m.comp ((measurable_const (a := x)).prodMk measurable_snd)))) measurable_const
      have hm_gx : Measurable (fun vStar : E ↦ ENNReal.ofReal (g x vStar)) :=
        ENNReal.continuous_ofReal.measurable.comp hg_m.of_uncurry_left
      rw [lintegral_lintegral_swap hm2_x.aemeasurable, ← lintegral_const_mul _ hm_gx]
      refine lintegral_mono fun vStar ↦ ?_
      by_cases hv : ‖vStar‖ ≤ RStar
      · dsimp only [T2]; simp only [hv, ↓reduceIte]
        simp_rw [ENNReal.ofReal_mul' (hg_nn x vStar)]
        have hm_sub : Measurable (fun v : E ↦ ENNReal.ofReal (A (v - vStar) -
            boltzmannAngularIntegral (truncBoltzmannKernel B m) (v - vStar))) :=
          ENNReal.continuous_ofReal.measurable.comp
            ((hA_m.sub hm_tB).comp (measurable_id.sub (measurable_const (a := vStar))))
        rw [lintegral_mul_const _ hm_sub]
        have hsh := lintegral_closedBall_sub_le (R₁ := Rv) (R₂ := RStar)
          (F := fun z ↦ ENNReal.ofReal (A z -
            boltzmannAngularIntegral (truncBoltzmannKernel B m) z)) hv
        rw [← ofReal_integral_eq_lintegral_ofReal hsub_i hnn_sub_z] at hsh
        exact mul_le_mul_left hsh _
      · dsimp only [T2]; simp [hv]
    refine (lintegral_mono hx).trans ?_
    have hm_ge : Measurable (fun p : E × E ↦ ENNReal.ofReal (g p.1 p.2)) :=
      ENNReal.continuous_ofReal.measurable.comp hg_m
    have hg_int' : Integrable (fun p : E × E ↦ g p.1 p.2) volume := hg_int
    rw [lintegral_const_mul _ hm_ge.lintegral_prod_right',
      ← lintegral_prod _ hm_ge.aemeasurable, ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal hg_int' (Eventually.of_forall fun p ↦ hg_nn p.1 p.2),
      ← ENNReal.ofReal_mul hI_nn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_le hI_nn)
  have hB3 : (∫⁻ p : E × E in B_Rx ×ˢ B_Rv, ∫⁻ vStar : E, T3 p vStar) ≤
      ENNReal.ofReal ((∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) * C₀) := by
    have hAi := hB.locallyIntegrable_angularIntegral.integrableOn_isCompact
      (isCompact_closedBall (0 : E) (Rv + RStar))
    have hhi_i : IntegrableOn (fun z : E ↦
        ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d)
        (Metric.closedBall (0 : E) (Rv + RStar)) volume :=
      hAi.mono' hm_hi.aestronglyMeasurable ((ae_restrict_of_ae hB.ae_integrable).mono fun z hBz ↦ by
        have hnn : 0 ≤ ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d :=
          integral_nonneg fun ω ↦ by
            split_ifs
            · exact hB.nonneg z ω
            · exact le_rfl
        rw [Real.norm_of_nonneg hnn]
        exact integral_mono (hBz.mono' (Measurable.ite (measurableSet_lt measurable_const
          (hB.measurable.comp ((measurable_const (a := z)).prodMk measurable_id)))
          (hB.measurable.comp ((measurable_const (a := z)).prodMk measurable_id))
          measurable_const).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
            split_ifs
            · rw [Real.norm_of_nonneg (hB.nonneg z ω)]
            · rw [norm_zero]; exact hB.nonneg z ω)) hBz fun ω ↦ by
          split_ifs
          · exact le_rfl
          · exact hB.nonneg z ω)
    have hI_nn : 0 ≤ ∫ z in Metric.closedBall (0 : E) (Rv + RStar),
        ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d :=
      setIntegral_nonneg measurableSet_closedBall fun z _ ↦
        integral_nonneg fun ω ↦ by
          split_ifs
          · exact hB.nonneg z ω
          · exact le_rfl
    refine (lintegral_mono_set (Set.prod_mono (Set.subset_univ _) Subset.rfl :
      B_Rx ×ˢ B_Rv ⊆ Set.univ ×ˢ B_Rv)).trans ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hiT3.aemeasurable]
    have hx : ∀ x : E, (∫⁻ v in B_Rv, ∫⁻ vStar : E, T3 (x, v) vStar) ≤
        ENNReal.ofReal (∫ z in Metric.closedBall (0 : E) (Rv + RStar),
          ∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0) ∂sphereSurfaceMeasure d) *
        ∫⁻ vStar : E, ENNReal.ofReal (g x vStar) := fun x ↦ by
      have hm3_x : Measurable (Function.uncurry fun (v vStar : E) ↦ T3 (x, v) vStar) :=
        Measurable.ite (measurableSet_le (continuous_norm.measurable.comp measurable_snd)
          measurable_const)
          (ENNReal.continuous_ofReal.measurable.comp
            ((hm_hi.comp (measurable_fst.sub measurable_snd)).mul
              (hg_m.comp ((measurable_const (a := x)).prodMk measurable_snd)))) measurable_const
      have hm_gx : Measurable (fun vStar : E ↦ ENNReal.ofReal (g x vStar)) :=
        ENNReal.continuous_ofReal.measurable.comp hg_m.of_uncurry_left
      rw [lintegral_lintegral_swap hm3_x.aemeasurable, ← lintegral_const_mul _ hm_gx]
      refine lintegral_mono fun vStar ↦ ?_
      by_cases hv : ‖vStar‖ ≤ RStar
      · dsimp only [T3]; simp only [hv, ↓reduceIte]
        simp_rw [ENNReal.ofReal_mul' (hg_nn x vStar)]
        have hm_hv : Measurable (fun v : E ↦ ENNReal.ofReal (∫ ω, (if (Λ : ℝ) < B (v - vStar) ω
            then B (v - vStar) ω else 0) ∂sphereSurfaceMeasure d)) :=
          ENNReal.continuous_ofReal.measurable.comp
            (hm_hi.comp (measurable_id.sub (measurable_const (a := vStar))))
        rw [lintegral_mul_const _ hm_hv]
        have hsh := lintegral_closedBall_sub_le (R₁ := Rv) (R₂ := RStar)
          (F := fun z ↦ ENNReal.ofReal (∫ ω, (if (Λ : ℝ) < B z ω then B z ω else 0)
            ∂sphereSurfaceMeasure d)) hv
        rw [← ofReal_integral_eq_lintegral_ofReal hhi_i (Eventually.of_forall fun z ↦
          integral_nonneg fun ω ↦ by
            split_ifs
            · exact hB.nonneg z ω
            · exact le_rfl)] at hsh
        exact mul_le_mul_left hsh _
      · dsimp only [T3]; simp [hv]
    refine (lintegral_mono hx).trans ?_
    have hm_ge : Measurable (fun p : E × E ↦ ENNReal.ofReal (g p.1 p.2)) :=
      ENNReal.continuous_ofReal.measurable.comp hg_m
    have hg_int' : Integrable (fun p : E × E ↦ g p.1 p.2) volume := hg_int
    rw [lintegral_const_mul _ hm_ge.lintegral_prod_right',
      ← lintegral_prod _ hm_ge.aemeasurable, ← Measure.volume_eq_prod,
      ← ofReal_integral_eq_lintegral_ofReal hg_int' (Eventually.of_forall fun p ↦ hg_nn p.1 p.2),
      ← ENNReal.ofReal_mul hI_nn]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg_le hI_nn)
  have hB4 : (∫⁻ p : E × E in B_Rx ×ˢ B_Rv, ∫⁻ vStar : E, T4 p vStar) ≤
      ENNReal.ofReal ((Λ : ℝ) * volume.real B_Rv * (sphereSurfaceMeasure d).real Set.univ *
        cLog / Real.log L_cut) := by
    refine (lintegral_mono_set (Set.prod_mono (Set.subset_univ _) Subset.rfl :
      B_Rx ×ˢ B_Rv ⊆ Set.univ ×ˢ B_Rv)).trans ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hiT4.aemeasurable]
    have hll_m : Measurable (fun p : E × E ↦ ENNReal.ofReal ((Λ : ℝ) *
        (sphereSurfaceMeasure d).real Set.univ *
        (g p.1 p.2 * |Real.log (g p.1 p.2)| / Real.log L_cut))) :=
      ENNReal.continuous_ofReal.measurable.comp (measurable_const.mul
        ((hg_m.mul (continuous_abs.measurable.comp (Real.measurable_log.comp hg_m))).div_const _))
    have hx : ∀ x : E, (∫⁻ v in B_Rv, ∫⁻ vStar : E, T4 (x, v) vStar) ≤
        volume B_Rv * ∫⁻ vStar : E, ENNReal.ofReal ((Λ : ℝ) *
          (sphereSurfaceMeasure d).real Set.univ *
          (g x vStar * |Real.log (g x vStar)| / Real.log L_cut)) := fun x ↦ by
      calc (∫⁻ v in B_Rv, ∫⁻ vStar : E, T4 (x, v) vStar)
          ≤ ∫⁻ _ in B_Rv, ∫⁻ vStar : E, ENNReal.ofReal ((Λ : ℝ) *
              (sphereSurfaceMeasure d).real Set.univ *
              (g x vStar * |Real.log (g x vStar)| / Real.log L_cut)) :=
            lintegral_mono fun _ ↦ lintegral_mono fun vStar ↦ by
              dsimp only [T4]; split_ifs
              · exact le_rfl
              · exact zero_le
        _ = volume B_Rv * _ := by rw [setLIntegral_const, mul_comm]
    refine (lintegral_mono hx).trans ?_
    rw [lintegral_const_mul _ hll_m.lintegral_prod_right',
      ← lintegral_prod _ hll_m.aemeasurable, ← Measure.volume_eq_prod]
    have hll_i : Integrable (fun p : E × E ↦ (Λ : ℝ) * (sphereSurfaceMeasure d).real Set.univ *
        (g p.1 p.2 * |Real.log (g p.1 p.2)| / Real.log L_cut)) volume :=
      (hg_llogl_i.div_const _).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hll_i (Eventually.of_forall fun p ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg Λ) ENNReal.toReal_nonneg)
        (div_nonneg (mul_nonneg (hg_nn p.1 p.2) (abs_nonneg _)) hlogL_pos.le)),
      integral_const_mul, integral_div, ← ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← Measure.real_def]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show volume.real B_Rv * ((Λ : ℝ) * (sphereSurfaceMeasure d).real Set.univ *
        ((∫ p : E × E, g p.1 p.2 * |Real.log (g p.1 p.2)|) / Real.log L_cut)) =
      (Λ : ℝ) * volume.real B_Rv * (sphereSurfaceMeasure d).real Set.univ *
        (∫ p : E × E, g p.1 p.2 * |Real.log (g p.1 p.2)|) / Real.log L_cut by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg_llogl_le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg Λ) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg))
      hlogL_pos.le
  have hB5 : (∫⁻ p : E × E in B_Rx ×ˢ B_Rv, ∫⁻ vStar : E, T5 p vStar) ≤
      ENNReal.ofReal ((Λ : ℝ) * L_cut) *
        (∫⁻ x in B_Rx, ∫⁻ r : (E × E) × E in
          (Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ,
            ENNReal.ofReal |(Dval x r.1.1 r.1.2 r.2)⁻¹ - 1|
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) := by
    have hm5 : Measurable (Function.uncurry fun (x : E) (q : (E × E) × E) ↦
        ENNReal.ofReal |(Dval x q.1.1 q.1.2 q.2)⁻¹ - 1|) := by
      have hp1 : Measurable (fun q : E × ((E × E) × E) ↦
          (q.1, elasticPostVel q.2.1.1 q.2.1.2 q.2.2)) := by
        simp only [elasticPostVel_apply]; exact (by fun_prop : Continuous _).measurable
      have hp2 : Measurable (fun q : E × ((E × E) × E) ↦
          (q.1, elasticPostVelStar q.2.1.1 q.2.1.2 q.2.2)) := by
        simp only [elasticPostVelStar_apply]; exact (by fun_prop : Continuous _).measurable
      have ha1 : Measurable (fun q : E × ((E × E) × E) ↦ g q.1 q.2.1.1) :=
        hg_m.comp (measurable_fst.prodMk measurable_snd.fst.fst)
      have ha2 : Measurable (fun q : E × ((E × E) × E) ↦ g q.1 q.2.1.2) :=
        hg_m.comp (measurable_fst.prodMk measurable_snd.fst.snd)
      have hb1 := hg_m.comp hp1; have hb2 := hg_m.comp hp2
      dsimp only [Function.uncurry, Dval]; simp only [dampedCollisionDenom_apply]
      exact ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        (((measurable_const.add (measurable_const.mul
          (((((ha1.add ha2).add hb1).add hb2).add (ha1.mul ha2)).add
            (hb1.mul hb2)))).inv).sub measurable_const))
    have hiT5 : Measurable (fun p : E × E ↦ ∫⁻ vStar : E, T5 p vStar) := hm_T5.lintegral_prod_right'
    have hm5_int : Measurable (fun x : E ↦ ∫⁻ r : (E × E) × E in
        (Metric.closedBall 0 R_big ×ˢ Metric.closedBall 0 R_big) ×ˢ Set.univ,
          ENNReal.ofReal |(Dval x r.1.1 r.1.2 r.2)⁻¹ - 1|
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) := hm5.lintegral_prod_right'
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hiT5.aemeasurable, ← lintegral_const_mul _ hm5_int]
    refine lintegral_mono fun x ↦ ?_
    have hm_x : Measurable (fun q : (E × E) × E ↦
        ENNReal.ofReal |(Dval x q.1.1 q.1.2 q.2)⁻¹ - 1|) := hm5.of_uncurry_left
    have hm_xv : Measurable (fun z : E × E ↦
        ∫⁻ ω, ENNReal.ofReal |(Dval x z.1 z.2 ω)⁻¹ - 1| ∂sphereSurfaceMeasure d) :=
      hm_x.lintegral_prod_right'
    have hm_xv_u : Measurable (Function.uncurry fun (v vStar : E) ↦
        ∫⁻ ω, ENNReal.ofReal |(Dval x v vStar ω)⁻¹ - 1| ∂sphereSurfaceMeasure d) := hm_xv
    have hm_xv' : Measurable (fun v : E ↦ ∫⁻ vStar in Metric.closedBall (0 : E) R_big,
        ∫⁻ ω, ENNReal.ofReal |(Dval x v vStar ω)⁻¹ - 1| ∂sphereSurfaceMeasure d) :=
      hm_xv.lintegral_prod_right'
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hm_x.aemeasurable]
    dsimp only
    rw [← Measure.prod_restrict, lintegral_prod _ hm_xv.aemeasurable,
      ← lintegral_const_mul _ hm_xv']
    refine (lintegral_mono_set (Metric.closedBall_subset_closedBall (le_max_left _ _) :
      B_Rv ⊆ Metric.closedBall 0 R_big)).trans (lintegral_mono fun v ↦ ?_)
    rw [← lintegral_const_mul _ hm_xv_u.of_uncurry_left]
    have hT5_ind : ∀ vStar : E, T5 (x, v) vStar =
        B_Rs.indicator (fun vStar ↦ ENNReal.ofReal ((Λ : ℝ) * L_cut) *
          ∫⁻ ω, ENNReal.ofReal |(Dval x v vStar ω)⁻¹ - 1| ∂sphereSurfaceMeasure d) vStar :=
      fun vStar ↦ by
        dsimp only [T5]; by_cases hv : ‖vStar‖ ≤ RStar
        · have hmem : vStar ∈ B_Rs := by
            simpa [B_Rs, Metric.mem_closedBall, dist_zero_right] using hv
          simp [hv, hmem]
        · have hmem : vStar ∉ B_Rs := by
            simpa [B_Rs, Metric.mem_closedBall, dist_zero_right] using hv
          simp [hv, hmem]
    simp_rw [hT5_ind]
    rw [lintegral_indicator measurableSet_closedBall]
    exact lintegral_mono_set (Metric.closedBall_subset_closedBall (le_max_right _ _))
  gcongr

/-- Slab integrability of `boltzmannLossFreq` and `dampedCollisionLossFreq` for the $n$-th damped
approximation `W.S.f n` on $(0, T] \times (\overline{B}(0, R_x) \times \overline{B}(0, R_v))$. -/
lemma integrableOn_dampedLossFreq_slab {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Rx Rv : ℝ} (hT : 0 < T) (hRv : 0 < Rv) (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let Dom : Set (ℝ × (E × E)) :=
      Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ Metric.closedBall 0 Rv)
    IntegrableOn (fun q : ℝ × (E × E) ↦ boltzmannLossFreq B (W.S.f n q.1 q.2.1) q.2.2)
      Dom volume ∧
    IntegrableOn (fun q : ℝ × (E × E) ↦
      dampedCollisionLossFreq B (W.S.idx n) (W.S.f n q.1 q.2.1) q.2.2) Dom volume := by
  intro E Dom
  obtain ⟨R₀, _, hR₀⟩ := boltzmann_angular_cobounded_ball hB hRv one_pos
  obtain ⟨hL_i, _, _⟩ := lossFreq_sub_trunc_slab_le hB hT hRv zero_le_one zero_le_one
    (integral_nonneg fun z ↦ sub_nonneg.mpr (min_le_right _ _)) W.S.hC₀
    (fun vStar hv ↦ hR₀ vStar (lt_of_le_of_lt (le_max_right 1 R₀) hv)) le_rfl (W.S.meas n)
    (fun t ht x v ↦ W.S.nonneg n ht.1.le x v)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      ⟨W.S.integrable_vel_moment n ht.1.le, W.S.integral_vel_moment_le n ht.1.le⟩)
  refine ⟨hL_i, ?_⟩
  have hLd_m := (measurable_dampedCollisionOp_param hB.measurable (W.S.idx n) (W.S.meas n)).2.1
  obtain ⟨_, _, hCA⟩ := boltzmann_angular_global_ball_bound hB hRv
  have hA_m : Measurable (boltzmannAngularIntegral B) :=
    hB.measurable.stronglyMeasurable.integral_prod_right.measurable
  have hDom_m : MeasurableSet Dom :=
    measurableSet_Ioc.prod (measurableSet_closedBall.prod measurableSet_closedBall)
  have hset : MeasurableSet {q : ℝ × (E × E) |
      Integrable (fun vStar ↦ boltzmannAngularIntegral B (q.2.2 - vStar) *
        W.S.f n q.1 q.2.1 vStar) volume} :=
    measurableSet_integrable (((hA_m.comp (measurable_fst.snd.snd.sub measurable_snd)).mul
      ((W.S.meas n).comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
        measurable_snd)))) : Measurable (Function.uncurry fun (q : ℝ × (E × E)) (vStar : E) ↦
          boltzmannAngularIntegral B (q.2.2 - vStar) * W.S.f n q.1 q.2.1 vStar)).stronglyMeasurable
  have hae_L : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict Dom,
      Integrable (fun vStar ↦ boltzmannAngularIntegral B (q.2.2 - vStar) *
        W.S.f n q.1 q.2.1 vStar) volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.ae_prod_iff_ae_ae hset]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have hm_t : Measurable (Function.uncurry (W.S.f n t)) :=
      (W.S.meas n).comp ((measurable_const (a := t)).prodMk measurable_id)
    exact ae_restrict_of_ae_restrict_of_subset (Set.prod_mono (Set.subset_univ _) Subset.rfl)
      (integrableOn_boltzmannLossFreq_ball hB hCA hm_t
        (W.S.nonneg n ht.1.le) (W.S.integrable_vel_moment n ht.1.le)).2.2
  refine hL_i.mono' hLd_m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hDom_m, hae_L] with q hq hLq
  rw [Real.norm_of_nonneg (dampedCollisionLossFreq_nonneg hB.nonneg (W.S.idx n)
    (W.S.nonneg n hq.1.1.le q.2.1) q.2.2)]
  exact dampedCollisionLossFreq_le_boltzmannLossFreq hB (W.S.idx n)
    ((W.S.meas n).comp ((measurable_const (a := q.1)).prodMk
      ((measurable_const (a := q.2.1)).prodMk measurable_id)))
    (W.S.nonneg n hq.1.1.le q.2.1) q.2.2 hLq

end MeasureTheory
