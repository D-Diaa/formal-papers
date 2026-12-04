module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSupersolLimit

import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannLossHelpers
import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannVelocityLimit

/-!
# DiPerna–Lions Exponential Duhamel Supersolution Inequality

Combines the localized good-set weak $L^1$ supersolution inequality `supersol_goodSet_le` in
`BoltzmannSupersolLimit` with monotone convergence over spatial-density, velocity-energy, and
collision-kernel truncations to establish the global exponential Duhamel supersolution inequality
along almost every free-streaming characteristic.

## Main declarations

- `MeasureTheory.weakBoltzmannLimit_ae_supersol`: for almost every characteristic
  $(y, v) \in \mathbb{R}^{2d}$, both $t \mapsto L(f_{\mathrm{st}}(t, y + t v))(v)$ and
  $t \mapsto Q^+(f_{\mathrm{st}}(t, y + t v))(v)$ are interval-integrable on $[0, T]$ for every
  $T > 0$, and for almost every $t > 0$,
  $$f_0(y, v) e^{-\int_0^t L(f_{\mathrm{st}}(r, y + r v))(v)\,dr} +
    \int_0^t Q^+(f_{\mathrm{st}}(s, y + s v))(v)
      e^{-\int_s^t L(f_{\mathrm{st}}(r, y + r v))(v)\,dr}\,ds \le f_{\mathrm{st}}(t, y + t v, v).$$
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section SupersolExhaustion

private lemma lintegral_ball_exhaust {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Ry Rv R : ℝ} (hT : 0 < T) (hRy : 0 < Ry) (hRv : 0 < Rv) (hR : 0 < R)
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv)) :
    let E := EuclideanSpace ℝ (Fin d)
    let Rx := Ry + T * Rv
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    let μR : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict (Set.Ioc 0 T ×ˢ Metric.closedBall 0 Rx)).prod
        ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
    (∫⁻ q in S, ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) +
    (∫⁻ r, ENNReal.ofReal (B (r.1.2.1 - r.1.2.2) r.2 *
      (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
      charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1) ∂μR) ≤
    ∫⁻ q in S, ENNReal.ofReal (W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Rx := Ry + T * Rv
  let B_Rx : Set E := Metric.closedBall 0 Rx
  let B_Ry : Set E := Metric.closedBall 0 Ry
  let B_Rv : Set E := Metric.closedBall 0 Rv
  let B_R : Set E := Metric.closedBall 0 R
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  let T0 := ((ℝ × E) × (E × E)) × E
  let μR : Measure T0 :=
    ((volume.restrict (Set.Ioc 0 T ×ˢ B_Rx)).prod ((volume.prod volume).restrict Ω)).prod
      (sphereSurfaceMeasure d)
  let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
  have hRx : 0 < Rx := by dsimp only [Rx]; nlinarith
  have hLst_meas : Measurable (fun q : ℝ × (E × E) ↦ L_st q.1 q.2.1 q.2.2) :=
    measurable_boltzmannLossFreq_spacetime hB W.fSt_meas
  have hLst_nn : ∀ r x w, 0 ≤ L_st r x w := fun r x w ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn r x) w
  have hS_slab : S ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) :=
    hS_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  -- Step 1: Extract subsequence `φ₁` with a.e. convergence of spatial density `ρ_n → ρ`
  let ρn : ℕ → ℝ × E → ℝ := fun n z ↦ ∫ v : E, W.S.f n z.1 z.2 v
  let ρ : ℝ × E → ℝ := fun z ↦ ∫ v : E, W.fSt z.1 z.2 v
  have hmpA : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × E) × E ≃ᵐ ℝ × (E × E))
      ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume)
      (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))) := by
    have h1 := measurePreserving_prodAssoc (volume.restrict (Set.Ioc (0 : ℝ) T))
      (volume : Measure E) (volume : Measure E)
    have hL : (volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume : Measure E) =
        volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hR' : (volume.restrict (Set.Ioc (0 : ℝ) T)).prod ((volume : Measure E).prod volume) =
        volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) := by
      rw [Measure.volume_eq_prod (α := ℝ), Measure.volume_eq_prod (α := E),
        ← Measure.prod_restrict, Measure.restrict_univ]
    rwa [hL, hR'] at h1
  have hρn_int : ∀ n, IntegrableOn (ρn n) (Set.Ioc 0 T ×ˢ B_Rx) volume := fun n ↦ by
    have hi : IntegrableOn (ρn n) (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) volume :=
      ((hmpA.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
        ((W.weak_spacetime T hT).1 n)).integral_prod_left
    exact hi.mono_set (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hρ_int : IntegrableOn ρ (Set.Ioc 0 T ×ˢ B_Rx) volume := by
    have hi : IntegrableOn ρ (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) volume :=
      ((hmpA.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr
        (W.weak_spacetime T hT).2.1).integral_prod_left
    exact hi.mono_set (Set.prod_mono Subset.rfl (Set.subset_univ _))
  obtain ⟨φ₁, hφ₁_mono, hρ_ae⟩ := exists_subseq_ae_tendsto_of_L1 hρn_int hρ_int
    (weakBoltzmannLimit_tendsto_L1_spatialDensity hd hB W hT hRx)
  let W₁ := W.subseq hφ₁_mono
  -- Step 2: Further subsequence `φ₂` with a.e. `D_n⁻¹ → 1` on `Ioc 0 T × B_Rx × B_R² × S^{d-1}`
  let μD : Measure (ℝ × (E × ((E × E) × E))) :=
    (volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))).restrict
      (Set.Ioc 0 T ×ˢ (B_Rx ×ˢ ((B_R ×ˢ B_R) ×ˢ Set.univ)))
  have hμD_fin : IsFiniteMeasure μD := ⟨by
    rw [Measure.restrict_apply_univ, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top measure_closedBall_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top)
        (measure_lt_top (sphereSurfaceMeasure d) _)))⟩
  let invD : ℕ → ℝ × (E × ((E × E) × E)) → ℝ := fun n r ↦
    (dampedCollisionDenom (W₁.S.idx n)
      (W₁.S.f n r.1 r.2.1 r.2.2.1.1) (W₁.S.f n r.1 r.2.1 r.2.2.1.2)
      (W₁.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))
      (W₁.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)))⁻¹
  have hinvD_int : ∀ n, Integrable (invD n) μD := fun n ↦ by
    have hD_meas : Measurable (invD n) := by
      have hf1 : Measurable (fun r : ℝ × (E × ((E × E) × E)) ↦ W₁.S.f n r.1 r.2.1 r.2.2.1.1) :=
        (W₁.S.meas n).comp (by fun_prop : Continuous fun r : ℝ × (E × ((E × E) × E)) ↦
          (r.1, (r.2.1, r.2.2.1.1))).measurable
      have hf2 : Measurable (fun r : ℝ × (E × ((E × E) × E)) ↦ W₁.S.f n r.1 r.2.1 r.2.2.1.2) :=
        (W₁.S.meas n).comp (by fun_prop : Continuous fun r : ℝ × (E × ((E × E) × E)) ↦
          (r.1, (r.2.1, r.2.2.1.2))).measurable
      have hf3 : Measurable (fun r : ℝ × (E × ((E × E) × E)) ↦
          W₁.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2)) :=
        (W₁.S.meas n).comp (by simp only [elasticPostVel_apply]; fun_prop : Continuous fun
          r : ℝ × (E × ((E × E) × E)) ↦
            (r.1, (r.2.1, elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))).measurable
      have hf4 : Measurable (fun r : ℝ × (E × ((E × E) × E)) ↦
          W₁.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)) :=
        (W₁.S.meas n).comp (by simp only [elasticPostVelStar_apply]; fun_prop : Continuous fun
          r : ℝ × (E × ((E × E) × E)) ↦
            (r.1, (r.2.1, elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2))).measurable
      exact (measurable_const.add (measurable_const.mul
        (((((hf1.add hf2).add hf3).add hf4).add (hf1.mul hf2)).add (hf3.mul hf4)))).inv
    refine (integrable_const (1 : ℝ)).mono' hD_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_closedBall.prod
      ((measurableSet_closedBall.prod measurableSet_closedBall).prod
        MeasurableSet.univ)))] with r hr
    have hpos := dampedCollisionDenom_pos (W₁.S.idx n)
      (W₁.S.nonneg n hr.1.1.le r.2.1 r.2.2.1.1) (W₁.S.nonneg n hr.1.1.le r.2.1 r.2.2.1.2)
      (W₁.S.nonneg n hr.1.1.le r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))
      (W₁.S.nonneg n hr.1.1.le r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2))
    have hge1 : 1 ≤ dampedCollisionDenom (W₁.S.idx n)
        (W₁.S.f n r.1 r.2.1 r.2.2.1.1) (W₁.S.f n r.1 r.2.1 r.2.2.1.2)
        (W₁.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))
        (W₁.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)) := by
      rw [dampedCollisionDenom_apply]
      have hnn := W₁.S.nonneg n hr.1.1.le r.2.1
      have : 0 ≤ (1 / ((W₁.S.idx n : ℝ) + 1)) * (W₁.S.f n r.1 r.2.1 r.2.2.1.1 +
          W₁.S.f n r.1 r.2.1 r.2.2.1.2 +
          W₁.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2) +
          W₁.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2) +
          W₁.S.f n r.1 r.2.1 r.2.2.1.1 * W₁.S.f n r.1 r.2.1 r.2.2.1.2 +
          W₁.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2) *
            W₁.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)) := by
        refine mul_nonneg (by positivity) ?_
        have h1 := hnn r.2.2.1.1; have h2 := hnn r.2.2.1.2
        have h3 := hnn (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2)
        have h4 := hnn (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)
        nlinarith
      rw [one_div] at this; linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact inv_le_one_of_one_le₀ hge1
  obtain ⟨φ₂, hφ₂_mono, hDen_ae⟩ := exists_subseq_ae_tendsto_of_L1 hinvD_int (integrable_const 1)
    (weakBoltzmannLimit_tendsto_L1_inv_dampedDenom W₁ hT hRx hR)
  let W₂ := W₁.subseq hφ₂_mono
  -- Step 3: Further subsequence `φ₃` with a.e. characteristic convergence of `∫ |L̃_n^# - L^#| → 0`
  let Δ : ℕ → E × E → ℝ := fun n p ↦ ∫ r in Set.Ioc 0 T,
    |dampedCollisionLossFreq B (W₂.S.idx n) (W₂.S.f n r (p.1 + r • p.2)) p.2 -
      L_st r (p.1 + r • p.2) p.2|
  have hΔ_int_lim : (∀ n, IntegrableOn (Δ n) (B_Ry ×ˢ B_Rv) volume) ∧
      Tendsto (fun n ↦ ∫ p in B_Ry ×ˢ B_Rv, |Δ n p - 0|) atTop (𝓝 0) := by
    let e := galileanSpacetimeEquiv d
    have hsub_img : e '' (Set.Ioc 0 T ×ˢ (B_Ry ×ˢ B_Rv)) ⊆ Set.Ioc 0 T ×ˢ (B_Rx ×ˢ B_Rv) := by
      rintro _ ⟨⟨r, y, v⟩, ⟨hr, hy, hv⟩, rfl⟩
      refine ⟨hr, ?_, hv⟩
      dsimp only at hy hv
      rw [Metric.mem_closedBall, dist_zero_right] at hy hv ⊢
      calc ‖y + r • v‖ ≤ ‖y‖ + ‖r • v‖ := norm_add_le _ _
        _ = ‖y‖ + |r| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖y‖ + r * ‖v‖ := by rw [abs_of_pos hr.1]
        _ ≤ Ry + T * Rv := by nlinarith [hr.2, norm_nonneg v]
    have hmp := (measurePreserving_galileanSpacetime d).restrict_preimage_emb e.measurableEmbedding
      (e '' (Set.Ioc 0 T ×ˢ (B_Ry ×ˢ B_Rv)))
    rw [Set.preimage_image_eq _ e.injective] at hmp
    have hdiff_int : ∀ n, IntegrableOn (fun q : ℝ × (E × E) ↦
        |dampedCollisionLossFreq B (W₂.S.idx n) (W₂.S.f n q.1 q.2.1) q.2.2 -
          L_st q.1 q.2.1 q.2.2|) (Set.Ioc 0 T ×ˢ (B_Rx ×ˢ B_Rv)) volume := fun n ↦ by
      have hLt_i := (integrableOn_dampedLossFreq_slab hB W₂ (Rx := Rx) hT hRv n).2
      have hL_st_i : IntegrableOn (fun q : ℝ × (E × E) ↦ L_st q.1 q.2.1 q.2.2)
          (Set.Ioc 0 T ×ˢ (B_Rx ×ˢ B_Rv)) volume := by
        have hK_sub : Set.Icc (0 : ℝ) T ×ˢ (B_Rx ×ˢ B_Rv) ⊆ Set.Ici (0 : ℝ) ×ˢ Set.univ :=
          Set.prod_mono Set.Icc_subset_Ici_self (Set.subset_univ _)
        exact ((weakBoltzmannLimit_lossFreq_locallyIntegrableOn hB W₂).integrableOn_compact_subset
          hK_sub (isCompact_Icc.prod ((isCompact_closedBall (0 : E) Rx).prod
            (isCompact_closedBall (0 : E) Rv)))).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl)
      exact (hLt_i.sub hL_st_i).abs
    have hdiff_sh : ∀ n, IntegrableOn (fun q : ℝ × (E × E) ↦
        |dampedCollisionLossFreq B (W₂.S.idx n) (W₂.S.f n q.1 (q.2.1 + q.1 • q.2.2)) q.2.2 -
          L_st q.1 (q.2.1 + q.1 • q.2.2) q.2.2|)
        (Set.Ioc 0 T ×ˢ (B_Ry ×ˢ B_Rv)) volume := fun n ↦ by
      have h0 : IntegrableOn (fun q : ℝ × (E × E) ↦
          |dampedCollisionLossFreq B (W₂.S.idx n) (W₂.S.f n q.1 q.2.1) q.2.2 -
            L_st q.1 q.2.1 q.2.2|) (e '' (Set.Ioc 0 T ×ˢ (B_Ry ×ˢ B_Rv))) volume :=
        (hdiff_int n).mono_set hsub_img
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr h0
    refine ⟨fun n ↦ ?_, ?_⟩
    · have h1 := hdiff_sh n
      rw [IntegrableOn, Measure.volume_eq_prod (α := ℝ), ← Measure.prod_restrict] at h1
      exact h1.integral_prod_right
    · have hlim := (weakBoltzmannLimit_tendsto_L1_lossFreq hd hB W₂ hT hRx hRv).2
      refine squeeze_zero (fun n ↦ setIntegral_nonneg (measurableSet_closedBall.prod
          measurableSet_closedBall) fun _ _ ↦ abs_nonneg _) (fun n ↦ ?_) hlim
      have h1 := hdiff_sh n
      rw [IntegrableOn, Measure.volume_eq_prod (α := ℝ), ← Measure.prod_restrict] at h1
      have heq_Δ : (∫ p in B_Ry ×ˢ B_Rv, |Δ n p - 0|) =
          ∫ q in Set.Ioc 0 T ×ˢ (B_Ry ×ˢ B_Rv),
            |dampedCollisionLossFreq B (W₂.S.idx n) (W₂.S.f n q.1 (q.2.1 + q.1 • q.2.2)) q.2.2 -
              L_st q.1 (q.2.1 + q.1 • q.2.2) q.2.2| := by
        rw [setIntegral_congr_fun (measurableSet_closedBall.prod measurableSet_closedBall)
            fun p _ ↦ by rw [sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
              fun _ _ ↦ abs_nonneg _)],
          ← integral_prod_symm _ h1]
        rw [Measure.volume_eq_prod (α := ℝ), ← Measure.prod_restrict]
      have htr := hmp.integral_comp' (g := fun q : ℝ × (E × E) ↦
          |dampedCollisionLossFreq B (W₂.S.idx n) (W₂.S.f n q.1 q.2.1) q.2.2 -
            L_st q.1 q.2.1 q.2.2|)
      simp only [e, galileanSpacetimeEquiv_apply] at htr
      rw [heq_Δ, htr]
      exact setIntegral_mono_set (hdiff_int n) (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hsub_img)
  obtain ⟨φ₃, hφ₃_mono, hΔ_ae⟩ := exists_subseq_ae_tendsto_of_L1 hΔ_int_lim.1
    (integrable_zero (E × E) ℝ (volume.restrict (B_Ry ×ˢ B_Rv))) hΔ_int_lim.2
  let W₃ := W₂.subseq hφ₃_mono
  have hρ_ae3 : ∀ᵐ z ∂volume.restrict (Set.Ioc 0 T ×ˢ B_Rx),
      Tendsto (fun n ↦ ∫ v : E, W₃.S.f n z.1 z.2 v) atTop (𝓝 (ρ z)) :=
    hρ_ae.mono fun z hz ↦ hz.comp (hφ₂_mono.comp hφ₃_mono).tendsto_atTop
  have hDen_ae3 : ∀ᵐ r ∂μD, Tendsto (fun n ↦ (dampedCollisionDenom (W₃.S.idx n)
      (W₃.S.f n r.1 r.2.1 r.2.2.1.1) (W₃.S.f n r.1 r.2.1 r.2.2.1.2)
      (W₃.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))
      (W₃.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)))⁻¹) atTop (𝓝 1) :=
    hDen_ae.mono fun r hr ↦ hr.comp hφ₃_mono.tendsto_atTop
  -- Step 4: Exhaust `Ioc 0 T × B_Rx` by good sets `E_m` and kernel truncations `B_m`
  let Eset : ℕ → Set (ℝ × E) := fun m ↦
    {z ∈ Set.Ioc 0 T ×ˢ B_Rx | ρ z ≤ (m : ℝ) ∧
      ∀ j : ℕ, m ≤ j → (∫ v : E, W₃.S.f j z.1 z.2 v) ≤ (m : ℝ) + 1}
  have hρ_meas : Measurable ρ :=
    (W.fSt_meas.comp (MeasurableEquiv.prodAssoc :
      (ℝ × E) × E ≃ᵐ ℝ × (E × E)).measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hρ3_meas : ∀ j, Measurable (fun z : ℝ × E ↦ ∫ v : E, W₃.S.f j z.1 z.2 v) := fun j ↦
    ((W₃.S.meas j).comp (MeasurableEquiv.prodAssoc :
      (ℝ × E) × E ≃ᵐ ℝ × (E × E)).measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hEset_meas : ∀ m, MeasurableSet (Eset m) := fun m ↦ by
    have hEq : Eset m = (Set.Ioc 0 T ×ˢ B_Rx) ∩ ({z | ρ z ≤ (m : ℝ)} ∩
        ⋂ j : ℕ, ⋂ (_ : m ≤ j), {z | (∫ v : E, W₃.S.f j z.1 z.2 v) ≤ (m : ℝ) + 1}) := by
      ext z; simp [Eset]
    rw [hEq]
    exact (measurableSet_Ioc.prod measurableSet_closedBall).inter
      ((measurableSet_le hρ_meas measurable_const).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_le (hρ3_meas j) measurable_const))
  have hEset_sub : ∀ m, Eset m ⊆ Set.Ioc 0 T ×ˢ B_Rx := fun m _ h ↦ h.1
  have hEset_mono : ∀ m₁ m₂, m₁ ≤ m₂ → Eset m₁ ⊆ Eset m₂ := fun m₁ m₂ h12 z hz ↦
    ⟨hz.1, hz.2.1.trans (Nat.cast_le.mpr h12), fun j hj ↦
      (hz.2.2 j (h12.trans hj)).trans (by linarith [Nat.cast_le (α := ℝ).mpr h12])⟩
  have hEset_cover : ∀ᵐ z ∂volume.restrict (Set.Ioc 0 T ×ˢ B_Rx), ∃ m : ℕ, z ∈ Eset m := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_closedBall),
      hρ_ae3] with z hz hlim
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
    obtain ⟨M0, hM0⟩ := exists_nat_ge (ρ z)
    refine ⟨max N M0, hz, hM0.trans (Nat.cast_le.mpr (le_max_right N M0)), fun j hj ↦ ?_⟩
    have hd1 := hN j ((le_max_left N M0).trans hj)
    rw [Real.dist_eq] at hd1
    have h1 := (abs_lt.mp hd1).2
    have h2 : (M0 : ℝ) ≤ ((max N M0 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right N M0)
    linarith
  -- Step 5: Apply `supersol_goodSet_le` at each `m` and take `iSup` via monotone convergence
  let g_m : ℕ → T0 → ℝ≥0∞ := fun m r ↦
    (Eset m).indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1.1 *
      ENNReal.ofReal (truncBoltzmannKernel B m (r.1.2.1 - r.1.2.2) r.2 *
        (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
        charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1)
  have hf0_int_S : IntegrableOn (fun q : ℝ × (E × E) ↦
      f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2) S volume := by
    have hf0_i : Integrable (fun p : E × E ↦ f₀ p.1 p.2) volume := by
      simpa only [W.fT_zero] using (W.weak_time 0 le_rfl).2.1
    have hf0_nn : ∀ x v, 0 ≤ f₀ x v := fun x v ↦ by rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl x v
    have hfinT : volume (Set.Ioc (0 : ℝ) T) ≠ ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hslab : IntegrableOn (fun q : ℝ × (E × E) ↦ f₀ q.2.1 q.2.2)
        (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ)) hfinT).mul_prod hf0_i
    have hmE : Measurable (fun q : ℝ × (E × E) ↦ charExpFactor L_st 0 q.1 q.2.1 q.2.2) :=
      (measurable_charExpFactor hLst_meas).comp (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
        (((0 : ℝ), q.1), (q.2.1, q.2.2))).measurable
    refine (hslab.mono_set hS_slab).mono'
      ((hslab.mono_set hS_slab).aestronglyMeasurable.mul hmE.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf0_nn _ _) (charExpFactor_pos _ _ _ _ _).le)]
    exact (mul_le_mul_of_nonneg_left (charExpFactor_le_one hLst_nn 0 q.1 q.2.1 q.2.2)
      (hf0_nn _ _)).trans_eq (mul_one _)
  have hfSt_int_S : IntegrableOn (fun q : ℝ × (E × E) ↦
      W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) S volume := by
    let e := galileanSpacetimeEquiv d
    have hpre : e ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) = Set.Ioc 0 T ×ˢ Set.univ := by
      ext ⟨_, _, _⟩; simp [e]
    have hmp := (measurePreserving_galileanSpacetime d).restrict_preimage_emb e.measurableEmbedding
      (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))
    rw [hpre] at hmp
    have hi0 : IntegrableOn (fun q : ℝ × (E × E) ↦ W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
        (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) volume :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr (W.weak_spacetime T hT).2.1
    exact hi0.mono_set hS_slab
  have hstep_m : ∀ m : ℕ,
      (∫⁻ q in S, ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) +
      (∫⁻ r, g_m m r ∂μR) ≤
      ∫⁻ q in S, ENNReal.ofReal (W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) := fun m ↦ by
    have hsh_mono : StrictMono (fun n : ℕ ↦ m + n) := fun _ _ hab ↦ Nat.add_lt_add_left hab m
    let W_m := W₃.subseq hsh_mono
    have hρm_le : ∀ n, ∀ z ∈ Eset m, (∫ v : E, W_m.S.f n z.1 z.2 v) ≤ (m : ℝ) + 1 :=
      fun n z hz ↦ hz.2.2 (m + n) (Nat.le_add_right m n)
    have hρst_le : ∀ z ∈ Eset m, ρ z ≤ (m : ℝ) + 1 := fun z hz ↦ by linarith [hz.2.1]
    have hDen_m : ∀ᵐ r ∂μD, Tendsto (fun n ↦ (dampedCollisionDenom (W_m.S.idx n)
        (W_m.S.f n r.1 r.2.1 r.2.2.1.1) (W_m.S.f n r.1 r.2.1 r.2.2.1.2)
        (W_m.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))
        (W_m.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)))⁻¹) atTop (𝓝 1) :=
      hDen_ae3.mono fun r hr ↦ hr.comp hsh_mono.tendsto_atTop
    have hΔ_m : ∀ᵐ p : E × E ∂volume.restrict (B_Ry ×ˢ B_Rv),
        Tendsto (fun n ↦ ∫ r in Set.Ioc 0 T,
          |dampedCollisionLossFreq B (W_m.S.idx n) (W_m.S.f n r (p.1 + r • p.2)) p.2 -
            boltzmannLossFreq B (W_m.fSt r (p.1 + r • p.2)) p.2|) atTop (𝓝 0) :=
      hΔ_ae.mono fun p hp ↦ hp.comp hsh_mono.tendsto_atTop
    have hgs := supersol_goodSet_le hd hB W_m hT hRy hRv hR (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      (hEset_meas m) (hEset_sub m) hρm_le hρst_le hDen_m hΔ_m hS hS_sub m
    let μBox_m : Measure T0 :=
      ((volume.restrict (Eset m)).prod ((volume.prod volume).restrict Ω)).prod
        (sphereSurfaceMeasure d)
    have hI0_eq : ENNReal.ofReal (∫ q in S, f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2) =
        ∫⁻ q in S, ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2) :=
      ofReal_integral_eq_lintegral_ofReal hf0_int_S (Eventually.of_forall fun q ↦
        mul_nonneg (by rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl _ _)
          (charExpFactor_pos _ _ _ _ _).le)
    have hIR_eq : ENNReal.ofReal (∫ q in S, W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) =
        ∫⁻ q in S, ENNReal.ofReal (W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) :=
      ofReal_integral_eq_lintegral_ofReal hfSt_int_S
        (Eventually.of_forall fun _ ↦ W.fSt_nn _ _ _)
    obtain ⟨_, hw_post_m⟩ := weakBoltzmannLimit_goodSet_tensor_weakL1 hd hB W_m hT hRx hR
      (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (hEset_meas m) (hEset_sub m) hρm_le hρst_le
    have hI2_int : Integrable (fun r : T0 ↦
        (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
        (truncBoltzmannKernel B m (r.1.2.1 - r.1.2.2) r.2 *
          charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1)) μBox_m := by
      have hm_w : Measurable (fun r : T0 ↦ truncBoltzmannKernel B m (r.1.2.1 - r.1.2.2) r.2 *
          charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1) :=
        (measurable_truncBoltzmannKernel_comp hB.measurable m
          (by fun_prop : Continuous fun r : T0 ↦ r.1.2.1 - r.1.2.2).measurable measurable_snd).mul
          ((measurable_charExpTestWeight hLst_meas T hS).comp
            (by fun_prop : Continuous fun r : T0 ↦ (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable)
      refine (hw_post_m.2.1.const_mul (((m : ℝ) + 1) * T)).mono'
        (hw_post_m.2.1.aestronglyMeasurable.mul hm_w.aestronglyMeasurable)
        (Eventually.of_forall fun r ↦ ?_)
      have h1_nn : 0 ≤ W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) :=
        mul_nonneg (W.fSt_nn _ _ _) (W.fSt_nn _ _ _)
      have hΦ := charExpTestWeight_bounds hLst_nn hT S hS hLst_meas r.1.1.1 r.1.1.2 r.1.2.1
      rw [Real.norm_of_nonneg (mul_nonneg h1_nn
        (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _) hΦ.1)),
        mul_comm (((m : ℝ) + 1) * T)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (truncBoltzmannKernel_le_cast m _ _)
        hΦ.2 hΦ.1 (by positivity)) h1_nn
    have hI2_eq : ENNReal.ofReal (∫ r, (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
          (truncBoltzmannKernel B m (r.1.2.1 - r.1.2.2) r.2 *
            charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1) ∂μBox_m) =
        ∫⁻ r, g_m m r ∂μR := by
      rw [ofReal_integral_eq_lintegral_ofReal hI2_int (Eventually.of_forall fun r ↦
        mul_nonneg (mul_nonneg (W.fSt_nn _ _ _) (W.fSt_nn _ _ _))
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
            (charExpTestWeight_bounds hLst_nn hT S hS hLst_meas _ _ _).1))]
      have hμ_eq : μBox_m = μR.restrict (((Eset m ×ˢ Set.univ) ×ˢ Set.univ)) := by
        dsimp only [μBox_m, μR]
        rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
          Measure.restrict_univ, Measure.restrict_restrict_of_subset (hEset_sub m)]
      have hset_m : MeasurableSet (((Eset m ×ˢ (Set.univ : Set (E × E))) ×ˢ (Set.univ : Set E))) :=
        ((hEset_meas m).prod MeasurableSet.univ).prod MeasurableSet.univ
      rw [hμ_eq, ← lintegral_indicator hset_m]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [g_m]
      by_cases hr : r.1.1 ∈ Eset m
      · have hmem : r ∈ (Eset m ×ˢ (Set.univ : Set (E × E))) ×ˢ (Set.univ : Set E) :=
          ⟨⟨hr, trivial⟩, trivial⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hr, one_mul]; congr 1; ring
      · have hnot : r ∉ (Eset m ×ˢ (Set.univ : Set (E × E))) ×ˢ (Set.univ : Set E) :=
          fun h ↦ hr h.1.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hr, zero_mul]
    rw [← hI0_eq, ← hI2_eq, ← hIR_eq, ← ENNReal.ofReal_add
      (setIntegral_nonneg hS fun _ _ ↦ mul_nonneg
        (by rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl _ _) (charExpFactor_pos _ _ _ _ _).le)
      (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (W.fSt_nn _ _ _) (W.fSt_nn _ _ _))
        (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
          (charExpTestWeight_bounds hLst_nn hT S hS hLst_meas _ _ _).1))]
    exact ENNReal.ofReal_le_ofReal hgs
  have hg_meas : ∀ m, Measurable (g_m m) := fun m ↦
    ((measurable_const.indicator (hEset_meas m)).comp
      (measurable_fst.comp measurable_fst)).mul
      (ENNReal.continuous_ofReal.measurable.comp
        (((measurable_truncBoltzmannKernel_comp hB.measurable m
            (by fun_prop : Continuous fun r : T0 ↦ r.1.2.1 - r.1.2.2).measurable measurable_snd).mul
          (((W.fSt_meas.comp (by simp only [elasticPostVel_apply]; fun_prop :
              Continuous fun r : T0 ↦
                (r.1.1.1, (r.1.1.2, elasticPostVel r.1.2.1 r.1.2.2 r.2))).measurable).mul
            (W.fSt_meas.comp (by simp only [elasticPostVelStar_apply]; fun_prop :
              Continuous fun r : T0 ↦
                (r.1.1.1, (r.1.1.2, elasticPostVelStar r.1.2.1 r.1.2.2 r.2))).measurable)))).mul
        ((measurable_charExpTestWeight hLst_meas T hS).comp
          (by fun_prop : Continuous fun r : T0 ↦ (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable)))
  have hg_mono : Monotone g_m := fun m₁ m₂ h12 r ↦ by
    dsimp only [g_m]
    refine mul_le_mul' (Set.indicator_le_indicator_of_subset (hEset_mono m₁ m₂ h12)
      (fun _ ↦ bot_le) r.1.1) (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (truncBoltzmannKernel_mono hB.nonneg h12 _ _) (mul_nonneg (W.fSt_nn _ _ _) (W.fSt_nn _ _ _)))
      (charExpTestWeight_bounds hLst_nn hT S hS hLst_meas _ _ _).1
  have hsup_eq : (∫⁻ r, ⨆ m, g_m m r ∂μR) =
      ∫⁻ r, ENNReal.ofReal (B (r.1.2.1 - r.1.2.2) r.2 *
        (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
        charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1) ∂μR := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae hEset_cover)] with r ⟨m₀, hm₀⟩
    refine le_antisymm (iSup_le fun m ↦ ?_) ?_
    · dsimp only [g_m]
      calc (Eset m).indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1.1 * _
          ≤ 1 * ENNReal.ofReal (B (r.1.2.1 - r.1.2.2) r.2 *
              (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
                W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
              charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1) :=
            mul_le_mul' (by by_cases h : r.1.1 ∈ Eset m <;> simp [h])
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (truncBoltzmannKernel_le hB.nonneg m _ _)
                (mul_nonneg (W.fSt_nn _ _ _) (W.fSt_nn _ _ _)))
                (charExpTestWeight_bounds hLst_nn hT S hS hLst_meas _ _ _).1))
        _ = _ := one_mul _
    · obtain ⟨m₁, hm₁⟩ := exists_nat_ge (max ‖r.1.2.1 - r.1.2.2‖ (B (r.1.2.1 - r.1.2.2) r.2))
      let m := max m₀ m₁
      refine le_trans ?_ (le_iSup (fun k ↦ g_m k r) m)
      have hm_in : r.1.1 ∈ Eset m := hEset_mono m₀ m (le_max_left m₀ m₁) hm₀
      have hnorm : ‖r.1.2.1 - r.1.2.2‖ ≤ (m : ℝ) + 1 := by
        have h1 : ‖r.1.2.1 - r.1.2.2‖ ≤ (m₁ : ℝ) := (le_max_left _ _).trans hm₁
        have h2 : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right m₀ m₁)
        linarith
      have hBle : B (r.1.2.1 - r.1.2.2) r.2 ≤ (m : ℝ) + 1 := by
        have h1 : B (r.1.2.1 - r.1.2.2) r.2 ≤ (m₁ : ℝ) := (le_max_right _ _).trans hm₁
        have h2 : (m₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right m₀ m₁)
        linarith
      have htrunc : truncBoltzmannKernel B m (r.1.2.1 - r.1.2.2) r.2 =
          B (r.1.2.1 - r.1.2.2) r.2 := by
        simp only [truncBoltzmannKernel_apply, hnorm, ↓reduceIte, min_eq_left hBle]
      dsimp only [g_m]
      rw [Set.indicator_of_mem hm_in, one_mul, htrunc]
  dsimp only
  rw [← hsup_eq, lintegral_iSup hg_meas hg_mono, ENNReal.add_iSup]
  exact iSup_le hstep_m

private lemma supersol_box_le {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Ry Rv : ℝ} (hT : 0 < T) (hRy : 0 < Ry) (hRv : 0 < Rv)
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv)) :
    let E := EuclideanSpace ℝ (Fin d)
    let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
    (∫⁻ q in S, ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) +
    (∫⁻ q in S, ∫⁻ s in Set.Ioc 0 q.1,
      ENNReal.ofReal (boltzmannGainOp B (W.fSt s (q.2.1 + s • q.2.2)) q.2.2 *
        charExpFactor L_st s q.1 q.2.1 q.2.2)) ≤
    ∫⁻ q in S, ENNReal.ofReal (W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Rx := Ry + T * Rv
  let B_Rx : Set E := Metric.closedBall 0 Rx
  let T0 := ((ℝ × E) × (E × E)) × E
  let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
  have hLst_meas : Measurable (fun q : ℝ × (E × E) ↦ L_st q.1 q.2.1 q.2.2) :=
    measurable_boltzmannLossFreq_spacetime hB W.fSt_meas
  have hLst_nn : ∀ r x w, 0 ≤ L_st r x w := fun r x w ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn r x) w
  have hS_slab : S ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) :=
    hS_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  let μAll : Measure T0 :=
    ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod (volume.prod volume)).prod
      (sphereSurfaceMeasure d)
  let G : T0 → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (B (r.1.2.1 - r.1.2.2) r.2 *
    (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
      W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
    charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1)
  have hG_meas : Measurable G :=
    ENNReal.continuous_ofReal.measurable.comp
      (((hB.measurable.comp ((by fun_prop : Continuous fun r : T0 ↦
            r.1.2.1 - r.1.2.2).measurable.prodMk measurable_snd)).mul
        ((W.fSt_meas.comp (by simp only [elasticPostVel_apply]; fun_prop : Continuous fun r : T0 ↦
            (r.1.1.1, (r.1.1.2, elasticPostVel r.1.2.1 r.1.2.2 r.2))).measurable).mul
         (W.fSt_meas.comp (by simp only [elasticPostVelStar_apply]; fun_prop :
            Continuous fun r : T0 ↦
            (r.1.1.1, (r.1.1.2, elasticPostVelStar r.1.2.1 r.1.2.2 r.2))).measurable))).mul
      ((measurable_charExpTestWeight hLst_meas T hS).comp
        (by fun_prop : Continuous fun r : T0 ↦ (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable))
  -- Exhaust `Ω_R` over `R = n + 1`
  let Ωn : ℕ → Set (E × E) := fun n ↦ {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2}
  have hΩn_meas : ∀ n, MeasurableSet (Ωn n) := fun n ↦
    measurableSet_le ((continuous_norm.pow 2).comp continuous_fst |>.add
      ((continuous_norm.pow 2).comp continuous_snd)).measurable measurable_const
  let Gn : ℕ → T0 → ℝ≥0∞ := fun n r ↦
    (Set.Ioc 0 T ×ˢ B_Rx).indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1.1 *
      ((Ωn n).indicator (fun _ ↦ (1 : ℝ≥0∞)) r.1.2 * G r)
  have hGn_meas : ∀ n, Measurable (Gn n) := fun n ↦
    ((measurable_const.indicator (measurableSet_Ioc.prod measurableSet_closedBall)).comp
      (measurable_fst.comp measurable_fst)).mul
      (((measurable_const.indicator (hΩn_meas n)).comp
        (measurable_snd.comp measurable_fst)).mul hG_meas)
  have hGn_mono : Monotone Gn := fun n₁ n₂ h12 r ↦ by
    dsimp only [Gn]
    refine mul_le_mul' le_rfl (mul_le_mul' (Set.indicator_le_indicator_of_subset ?_
      (fun _ ↦ bot_le) r.1.2) le_rfl)
    intro p hp
    have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((n₁ : ℝ) + 1) ^ 2 := hp
    change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ ((n₂ : ℝ) + 1) ^ 2
    have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by linarith [Nat.cast_le (α := ℝ).mpr h12]
    nlinarith
  have hGn_le : ∀ n : ℕ,
      (∫⁻ q in S, ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) +
      (∫⁻ r, Gn n r ∂μAll) ≤
      ∫⁻ q in S, ENNReal.ofReal (W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) := fun n ↦ by
    have hball := lintegral_ball_exhaust hd hB W hT hRy hRv (by positivity : 0 < (n : ℝ) + 1)
      hS hS_sub
    have hset_n : MeasurableSet (((Set.Ioc 0 T ×ˢ B_Rx) ×ˢ Ωn n) ×ˢ (Set.univ : Set E)) :=
      MeasurableSet.prod (MeasurableSet.prod (measurableSet_Ioc.prod measurableSet_closedBall)
        (hΩn_meas n)) MeasurableSet.univ
    have hμ_eq : ((volume.restrict (Set.Ioc 0 T ×ˢ B_Rx)).prod
          ((volume.prod volume).restrict (Ωn n))).prod (sphereSurfaceMeasure d) =
        μAll.restrict (((Set.Ioc 0 T ×ˢ B_Rx) ×ˢ Ωn n) ×ˢ (Set.univ : Set E)) := by
      dsimp only [μAll]
      rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict_of_subset (Set.prod_mono Subset.rfl (Set.subset_univ _))]
    have hInt_eq : (∫⁻ r, G r ∂((volume.restrict (Set.Ioc 0 T ×ˢ B_Rx)).prod
          ((volume.prod volume).restrict (Ωn n))).prod (sphereSurfaceMeasure d)) =
        ∫⁻ r, Gn n r ∂μAll := by
      rw [hμ_eq, ← lintegral_indicator hset_n]
      refine lintegral_congr fun r ↦ ?_
      dsimp only [Gn]
      by_cases h1 : r.1.1 ∈ Set.Ioc 0 T ×ˢ B_Rx
      · by_cases h2 : r.1.2 ∈ Ωn n
        · have hm : r ∈ ((Set.Ioc 0 T ×ˢ B_Rx) ×ˢ Ωn n) ×ˢ (Set.univ : Set E) := ⟨⟨h1, h2⟩, trivial⟩
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            one_mul, one_mul]
        · have hm : r ∉ ((Set.Ioc 0 T ×ˢ B_Rx) ×ˢ Ωn n) ×ˢ (Set.univ : Set E) := fun h ↦ h2 h.1.2
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h2, zero_mul, mul_zero]
      · have hm : r ∉ ((Set.Ioc 0 T ×ˢ B_Rx) ×ˢ Ωn n) ×ˢ (Set.univ : Set E) := fun h ↦ h1 h.1.1
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem h1, zero_mul]
    dsimp only at hball
    rw [← hInt_eq]
    exact hball
  have hsup_G : (∫⁻ r, ⨆ n, Gn n r ∂μAll) = ∫⁻ r, G r ∂μAll := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)))] with r hr
    by_cases hRx_mem : r.1.1.2 ∈ B_Rx
    · have h1 : r.1.1 ∈ Set.Ioc 0 T ×ˢ B_Rx := ⟨hr.1, hRx_mem⟩
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · dsimp only [Gn]; rw [Set.indicator_of_mem h1, one_mul]
        by_cases h2 : r.1.2 ∈ Ωn n <;> simp [h2]
      · obtain ⟨n, hn⟩ := exists_nat_ge (‖r.1.2.1‖ ^ 2 + ‖r.1.2.2‖ ^ 2)
        refine le_trans ?_ (le_iSup (fun k ↦ Gn k r) n)
        have h2 : r.1.2 ∈ Ωn n := by
          dsimp only [Ωn]
          have hle : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          exact hn.trans hle
        dsimp only [Gn]
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul, one_mul]
    · have hnot : r.1.1 ∉ Set.Ioc 0 T ×ˢ B_Rx := fun h ↦ hRx_mem h.2
      have hΦ0 : charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1 = 0 := by
        rw [charExpTestWeight_apply]; split_ifs with hs
        · have h0 : ∀ t : ℝ, S.indicator (fun _ ↦ (1 : ℝ))
              (t, (r.1.1.2 - r.1.1.1 • r.1.2.1, r.1.2.1)) = 0 := fun t ↦ by
            have hnt : (t, (r.1.1.2 - r.1.1.1 • r.1.2.1, r.1.2.1)) ∉ S := fun hm ↦ by
              have hy := (hS_sub hm).2.1; have hv := (hS_sub hm).2.2
              rw [Metric.mem_closedBall, dist_zero_right] at hy hv
              apply hRx_mem; rw [Metric.mem_closedBall, dist_zero_right]
              have hrew : r.1.1.2 = (r.1.1.2 - r.1.1.1 • r.1.2.1) + r.1.1.1 • r.1.2.1 := by abel
              rw [hrew]
              calc ‖(r.1.1.2 - r.1.1.1 • r.1.2.1) + r.1.1.1 • r.1.2.1‖
                  ≤ ‖r.1.1.2 - r.1.1.1 • r.1.2.1‖ + ‖r.1.1.1 • r.1.2.1‖ := norm_add_le _ _
                _ = ‖r.1.1.2 - r.1.1.1 • r.1.2.1‖ + |r.1.1.1| * ‖r.1.2.1‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
                _ = ‖r.1.1.2 - r.1.1.1 • r.1.2.1‖ + r.1.1.1 * ‖r.1.2.1‖ := by rw [abs_of_pos hs.1]
                _ ≤ Ry + T * Rv := by nlinarith
            exact Set.indicator_of_notMem hnt _
          rw [setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [h0 t, zero_mul],
            integral_zero]
        · rfl
      have hG0 : G r = 0 := by dsimp only [G]; rw [hΦ0, mul_zero, ENNReal.ofReal_zero]
      have hGn0 : ∀ n, Gn n r = 0 := fun n ↦ by
        dsimp only [Gn]; rw [Set.indicator_of_notMem hnot, zero_mul]
      simp only [hGn0, hG0, iSup_const]
  have hAll_le :
      (∫⁻ q in S, ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) +
      (∫⁻ r, G r ∂μAll) ≤
      ∫⁻ q in S, ENNReal.ofReal (W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2) := by
    rw [← hsup_G, lintegral_iSup hGn_meas hGn_mono, ENNReal.add_iSup]
    exact iSup_le hGn_le
  -- Identify `∫⁻ G ∂μAll` with `∫⁻ q in S, ∫⁻ s in Ioc 0 q.1, ofReal (Q^+(fSt)^# * E)`
  have hG_id : (∫⁻ r, G r ∂μAll) =
      ∫⁻ q in S, ∫⁻ s in Set.Ioc 0 q.1,
        ENNReal.ofReal (boltzmannGainOp B (W.fSt s (q.2.1 + s • q.2.2)) q.2.2 *
          charExpFactor L_st s q.1 q.2.1 q.2.2) := by
    have hGain_ae := (weakBoltzmannLimit_gain_loss_local_integrable hd hB W).1
    have hGain_meas := (measurable_boltzmannGainOp_param hB.measurable W.fSt_meas).1
    have hGain_nn : ∀ s x v, 0 ≤ boltzmannGainOp B (W.fSt s x) v := fun s x v ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn _ _ _)) (W.fSt_nn _ _ _)
    let eA : (ℝ × E) × E ≃ᵐ ℝ × (E × E) := MeasurableEquiv.prodAssoc
    have hmpA : MeasurePreserving eA
        ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume)
        (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))) := by
      have h1 := measurePreserving_prodAssoc (volume.restrict (Set.Ioc (0 : ℝ) T))
        (volume : Measure E) (volume : Measure E)
      have hL : (volume.restrict (Set.Ioc (0 : ℝ) T)).prod (volume : Measure E) =
          volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hR' : (volume.restrict (Set.Ioc (0 : ℝ) T)).prod ((volume : Measure E).prod volume) =
          volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) := by
        rw [Measure.volume_eq_prod (α := ℝ), Measure.volume_eq_prod (α := E),
          ← Measure.prod_restrict, Measure.restrict_univ]
      rwa [hL, hR'] at h1
    have hGain_ae_slab : ∀ᵐ p : (ℝ × E) × E
        ∂(volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod volume,
        Integrable (boltzmannGainInnerIntegrand B (W.fSt p.1.1 p.1.2) p.2)
          (volume.prod (sphereSurfaceMeasure d)) :=
      hmpA.quasiMeasurePreserving.ae ((Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono (Set.prod_mono Set.Ioc_subset_Ioi_self Subset.rfl) le_rfl)).ae_le
        hGain_ae)
    have hGain_ae_z : ∀ᵐ z : ℝ × E ∂volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E)),
        ∀ᵐ v : E ∂volume, Integrable (boltzmannGainInnerIntegrand B (W.fSt z.1 z.2) v)
          (volume.prod (sphereSurfaceMeasure d)) :=
      Measure.ae_ae_of_ae_prod hGain_ae_slab
    have hG_inn : Measurable (fun p : (ℝ × E) × (E × E) ↦
        ∫⁻ ω, G (p, ω) ∂sphereSurfaceMeasure d) := hG_meas.lintegral_prod_right'
    have hmid : (∫⁻ r, G r ∂μAll) =
        ∫⁻ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
          ENNReal.ofReal (boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2 *
            charExpTestWeight L_st T S q.1 q.2.1 q.2.2) := by
      rw [lintegral_prod _ hG_meas.aemeasurable, lintegral_prod _ hG_inn.aemeasurable]
      have hslice : ∀ᵐ z : ℝ × E ∂volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E)),
          (∫⁻ p : E × E, ∫⁻ ω, G ((z, p), ω) ∂sphereSurfaceMeasure d ∂volume.prod volume) =
          ∫⁻ v : E, ENNReal.ofReal (boltzmannGainOp B (W.fSt z.1 z.2) v *
            charExpTestWeight L_st T S z.1 z.2 v) := by
        filter_upwards [hGain_ae_z] with z hz
        rw [lintegral_prod (fun p : E × E ↦ ∫⁻ ω, G ((z, p), ω) ∂sphereSurfaceMeasure d)
          (hG_inn.comp (by fun_prop : Continuous fun p : E × E ↦ (z, p)).measurable).aemeasurable]
        refine lintegral_congr_ae (hz.mono fun v hv ↦ ?_)
        have hpull : ∀ vStar ω, G ((z, (v, vStar)), ω) =
            ENNReal.ofReal (boltzmannGainInnerIntegrand B (W.fSt z.1 z.2) v (vStar, ω)) *
              ENNReal.ofReal (charExpTestWeight L_st T S z.1 z.2 v) := fun vStar ω ↦ by
          dsimp only [G]
          rw [boltzmannGainInnerIntegrand_apply, ← mul_assoc (B (v - vStar) ω),
            ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn _ _ _))
              (W.fSt_nn _ _ _))]
        simp_rw [hpull, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        rw [← lintegral_prod (fun p : E × E ↦ ENNReal.ofReal
              (boltzmannGainInnerIntegrand B (W.fSt z.1 z.2) v p))
              (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hv.aemeasurable),
          ← ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall fun p ↦
            mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn _ _ _)) (W.fSt_nn _ _ _)),
          integral_prod _ hv]
        change ENNReal.ofReal (boltzmannGainOp B (W.fSt z.1 z.2) v) *
          ENNReal.ofReal (charExpTestWeight L_st T S z.1 z.2 v) = _
        rw [← ENNReal.ofReal_mul (hGain_nn z.1 z.2 v)]
      rw [lintegral_congr_ae hslice,
        ← lintegral_prod (fun p : (ℝ × E) × E ↦ ENNReal.ofReal
            (boltzmannGainOp B (W.fSt p.1.1 p.1.2) p.2 *
              charExpTestWeight L_st T S p.1.1 p.1.2 p.2))
          ((ENNReal.continuous_ofReal.measurable.comp
            (hGain_meas.mul (measurable_charExpTestWeight hLst_meas T hS))).comp
              eA.measurable).aemeasurable,
        ← hmpA.lintegral_comp_emb eA.measurableEmbedding]
      rfl
    rw [hmid]
    exact lintegral_gain_mul_charExpTestWeight_eq hGain_meas hLst_meas hGain_nn hLst_nn hS hS_slab
  rwa [hG_id] at hAll_le

/-- **DiPerna–Lions Exponential Duhamel Supersolution Inequality**: for almost every
characteristic $(y, v) \in \mathbb{R}^{2d}$ of a weak $L^1$ Boltzmann limit $W$, both
$s \mapsto L(f_{\mathrm{st}}(s, y + s v))(v)$ and $s \mapsto Q^+(f_{\mathrm{st}}(s, y + s v))(v)$
are interval-integrable on $[0, T]$ for every $T > 0$, and for almost every $t > 0$,
$$f_0(y, v) e^{-\int_0^t L(f_{\mathrm{st}}(r, y + r v))(v)\,dr} +
  \int_0^t Q^+(f_{\mathrm{st}}(s, y + s v))(v)
    e^{-\int_s^t L(f_{\mathrm{st}}(r, y + r v))(v)\,dr}\,ds \le f_{\mathrm{st}}(t, y + t v, v).$$ -/
theorem weakBoltzmannLimit_ae_supersol {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂volume,
      (∀ T : ℝ, 0 < T →
        IntervalIntegrable
          (fun s ↦ boltzmannLossFreq B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T ∧
        IntervalIntegrable
          (fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        f₀ p.1 p.2 *
            Real.exp (-(∫ r in (0 : ℝ)..t, boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2)) +
          (∫ s in (0 : ℝ)..t, boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 *
            Real.exp (-(∫ r in s..t, boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2))) ≤
          W.fSt t (p.1 + t • p.2) p.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
  have hLst_meas : Measurable (fun q : ℝ × (E × E) ↦ L_st q.1 q.2.1 q.2.2) :=
    measurable_boltzmannLossFreq_spacetime hB W.fSt_meas
  have hLst_nn : ∀ r x w, 0 ≤ L_st r x w := fun r x w ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn r x) w
  have hGain_meas : Measurable (fun q : ℝ × (E × E) ↦ boltzmannGainOp B (W.fSt q.1 q.2.1) q.2.2) :=
    (measurable_boltzmannGainOp_param hB.measurable W.fSt_meas).1
  have hGain_nn : ∀ s x v, 0 ≤ boltzmannGainOp B (W.fSt s x) v := fun s x v ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (hB.nonneg _ _) (W.fSt_nn _ _ _)) (W.fSt_nn _ _ _)
  have hf0_meas : Measurable (Function.uncurry f₀) := by
    simpa only [W.fT_zero] using W.fT_meas 0 le_rfl
  let lhsE : ℝ × (E × E) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2) +
    ∫⁻ s in Set.Ioc 0 q.1, ENNReal.ofReal (boltzmannGainOp B (W.fSt s (q.2.1 + s • q.2.2)) q.2.2 *
      charExpFactor L_st s q.1 q.2.1 q.2.2)
  let rhsE : ℝ × (E × E) → ℝ≥0∞ := fun q ↦ ENNReal.ofReal (W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
  have hlhsE_meas : Measurable lhsE := by
    have h1 : Measurable (fun q : ℝ × (E × E) ↦
        ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) :=
      ENNReal.continuous_ofReal.measurable.comp ((hf0_meas.comp measurable_snd).mul
        ((measurable_charExpFactor hLst_meas).comp (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
          (((0 : ℝ), q.1), (q.2.1, q.2.2))).measurable))
    have h2 : Measurable (fun q : ℝ × (E × E) ↦ ∫⁻ s : ℝ, (if 0 < s ∧ s ≤ q.1 then
        ENNReal.ofReal (boltzmannGainOp B (W.fSt s (q.2.1 + s • q.2.2)) q.2.2 *
          charExpFactor L_st s q.1 q.2.1 q.2.2) else 0)) := by
      refine Measurable.lintegral_prod_right' (f := fun r : (ℝ × (E × E)) × ℝ ↦
        if 0 < r.2 ∧ r.2 ≤ r.1.1 then
          ENNReal.ofReal (boltzmannGainOp B (W.fSt r.2 (r.1.2.1 + r.2 • r.1.2.2)) r.1.2.2 *
            charExpFactor L_st r.2 r.1.1 r.1.2.1 r.1.2.2) else 0) ?_
      refine Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))) ?_ measurable_const
      refine ENNReal.continuous_ofReal.measurable.comp ?_
      have hmapQ : Continuous (fun r : (ℝ × (E × E)) × ℝ ↦
          (r.2, (r.1.2.1 + r.2 • r.1.2.2, r.1.2.2))) := by fun_prop
      have hmapE : Continuous (fun r : (ℝ × (E × E)) × ℝ ↦
          ((r.2, r.1.1), (r.1.2.1, r.1.2.2))) := by fun_prop
      exact (hGain_meas.comp hmapQ.measurable).mul
        ((measurable_charExpFactor hLst_meas).comp hmapE.measurable)
    have h2_eq : (fun q : ℝ × (E × E) ↦ ∫⁻ s in Set.Ioc 0 q.1,
        ENNReal.ofReal (boltzmannGainOp B (W.fSt s (q.2.1 + s • q.2.2)) q.2.2 *
          charExpFactor L_st s q.1 q.2.1 q.2.2)) =
        fun q : ℝ × (E × E) ↦ ∫⁻ s : ℝ, (if 0 < s ∧ s ≤ q.1 then
          ENNReal.ofReal (boltzmannGainOp B (W.fSt s (q.2.1 + s • q.2.2)) q.2.2 *
            charExpFactor L_st s q.1 q.2.1 q.2.2) else 0) := by
      funext q; rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioc 0 q.1
      · simp only [Set.indicator_of_mem hs, hs.1, hs.2, and_self, ↓reduceIte]
      · have hnot : ¬ (0 < s ∧ s ≤ q.1) := hs
        simp only [Set.indicator_of_notMem hs, hnot, ↓reduceIte]
    exact h1.add (h2_eq ▸ h2)
  have hrhsE_meas : Measurable rhsE :=
    ENNReal.continuous_ofReal.measurable.comp
      (W.fSt_meas.comp (continuous_galileanSpacetimeEquiv d).measurable)
  -- Pointwise a.e. inequality `lhsE q ≤ rhsE q` on each box `Ioc 0 (m+1) × (B_{m+1} × B_{m+1})`
  have hae_box : ∀ m : ℕ, ∀ᵐ q : ℝ × (E × E) ∂volume.restrict
      (Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ (Metric.closedBall 0 ((m : ℝ) + 1) ×ˢ
        Metric.closedBall 0 ((m : ℝ) + 1))), lhsE q ≤ rhsE q := fun m ↦ by
    let T : ℝ := (m : ℝ) + 1
    let Box : Set (ℝ × (E × E)) := Set.Ioc 0 T ×ˢ (Metric.closedBall 0 T ×ˢ Metric.closedBall 0 T)
    have hBox_meas : MeasurableSet Box :=
      measurableSet_Ioc.prod (measurableSet_closedBall.prod measurableSet_closedBall)
    have hT : 0 < T := by positivity
    have hRHS_fin : ∫⁻ q in Box, rhsE q < ∞ := by
      let e := galileanSpacetimeEquiv d
      have hpre : e ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) = Set.Ioc 0 T ×ˢ Set.univ := by
        ext ⟨_, _, _⟩; simp [e]
      have hmp := (measurePreserving_galileanSpacetime d).restrict_preimage_emb
        e.measurableEmbedding (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))
      rw [hpre] at hmp
      have hi0 : IntegrableOn (fun q : ℝ × (E × E) ↦ W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
          (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) volume :=
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr (W.weak_spacetime T hT).2.1
      have hi : IntegrableOn (fun q : ℝ × (E × E) ↦ W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
          Box volume := hi0.mono_set (Set.prod_mono Subset.rfl (Set.subset_univ _))
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ W.fSt_nn _ _ _)]
      exact ENNReal.ofReal_lt_top
    have hnull_k : ∀ k : ℕ, volume ({q ∈ Box | rhsE q + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
        lhsE q}) = 0 := fun k ↦ by
      let S : Set (ℝ × (E × E)) :=
        {q ∈ Box | rhsE q + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ lhsE q}
      have hS_meas : MeasurableSet S := hBox_meas.inter
        (measurableSet_le (hrhsE_meas.add measurable_const) hlhsE_meas)
      have hS_sub : S ⊆ Box := fun _ h ↦ h.1
      have hsup := supersol_box_le hd hB W hT hT hT hS_meas hS_sub
      have hsum_le : (∫⁻ q in S, rhsE q) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) * volume S ≤
          ∫⁻ q in S, lhsE q := by
        calc (∫⁻ q in S, rhsE q) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) * volume S
            = (∫⁻ q in S, rhsE q) + ∫⁻ _ in S, ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
              rw [setLIntegral_const]
          _ = ∫⁻ q in S, (rhsE q + ENNReal.ofReal (1 / ((k : ℝ) + 1))) :=
              (lintegral_add_left hrhsE_meas _).symm
          _ ≤ ∫⁻ q in S, lhsE q :=
              lintegral_mono_ae ((ae_restrict_mem hS_meas).mono fun q hq ↦ hq.2)
      have hlhs_eq : (∫⁻ q in S, lhsE q) =
          (∫⁻ q in S, ENNReal.ofReal (f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) +
          (∫⁻ q in S, ∫⁻ s in Set.Ioc 0 q.1,
            ENNReal.ofReal (boltzmannGainOp B (W.fSt s (q.2.1 + s • q.2.2)) q.2.2 *
              charExpFactor L_st s q.1 q.2.1 q.2.2)) :=
        lintegral_add_left (ENNReal.continuous_ofReal.measurable.comp
          ((hf0_meas.comp measurable_snd).mul ((measurable_charExpFactor hLst_meas).comp
            (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
              (((0 : ℝ), q.1), (q.2.1, q.2.2))).measurable))) _
      have hle_self : (∫⁻ q in S, rhsE q) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) * volume S ≤
          ∫⁻ q in S, rhsE q := hsum_le.trans (hlhs_eq ▸ hsup)
      have hfinS : (∫⁻ q in S, rhsE q) ≠ ∞ :=
        ((lintegral_mono_set hS_sub).trans_lt hRHS_fin).ne
      have hmul0 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) * volume S = 0 := by
        have h1 : (∫⁻ q in S, rhsE q) + ENNReal.ofReal (1 / ((k : ℝ) + 1)) * volume S ≤
            (∫⁻ q in S, rhsE q) + 0 := by rwa [add_zero]
        exact le_antisymm ((ENNReal.add_le_add_iff_left hfinS).mp h1) bot_le
      rcases mul_eq_zero.mp hmul0 with h0 | h0
      · exfalso; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' h0
      · exact h0
    rw [ae_restrict_iff' hBox_meas, ae_iff]
    refine measure_mono_null (t := ⋃ k : ℕ, {q ∈ Box |
        rhsE q + ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ lhsE q}) ?_ (measure_iUnion_null hnull_k)
    intro q hq; push Not at hq
    rcases hq with ⟨hqBox, hlt⟩
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
    have hr_fin : r ≠ ∞ := (hr_lt.trans_le le_top).ne
    have hsub_fin : r - rhsE q ≠ ∞ := ne_top_of_le_ne_top hr_fin tsub_le_self
    have hdiff_pos : 0 < (r - rhsE q).toReal :=
      ENNReal.toReal_pos (tsub_pos_of_lt hr_gt).ne' hsub_fin
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hdiff_pos
    refine Set.mem_iUnion.mpr ⟨k, hqBox, ?_⟩
    have h1 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ r - rhsE q := by
      rw [← ENNReal.ofReal_toReal hsub_fin]
      exact ENNReal.ofReal_le_ofReal hk.le
    calc rhsE q + ENNReal.ofReal (1 / ((k : ℝ) + 1))
        ≤ rhsE q + (r - rhsE q) := add_le_add le_rfl h1
      _ = r := add_tsub_cancel_of_le hr_gt.le
      _ ≤ lhsE q := hr_lt.le
  -- Exhaust `Ioi 0 × univ` by `Box_m`
  have hae_all : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      lhsE q ≤ rhsE q := by
    have hiUnion : (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (E × E))) =
        ⋃ m : ℕ, Set.Ioc (0 : ℝ) ((m : ℝ) + 1) ×ˢ
          (Metric.closedBall 0 ((m : ℝ) + 1) ×ˢ Metric.closedBall 0 ((m : ℝ) + 1)) := by
      ext ⟨t, x, v⟩; constructor
      · rintro ⟨ht, _⟩
        obtain ⟨m, hm⟩ := exists_nat_ge (max t (max ‖x‖ ‖v‖))
        refine Set.mem_iUnion.mpr ⟨m, ⟨ht, by linarith [le_max_left t (max ‖x‖ ‖v‖)]⟩,
          ⟨?_, ?_⟩⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          linarith [(le_max_left ‖x‖ ‖v‖).trans (le_max_right t _)]
        · rw [Metric.mem_closedBall, dist_zero_right]
          linarith [(le_max_right ‖x‖ ‖v‖).trans (le_max_right t _)]
      · rintro ⟨_, ⟨m, rfl⟩, ht, _⟩; exact ⟨ht.1, trivial⟩
    rw [hiUnion, ae_restrict_iUnion_iff]
    exact hae_box
  -- Disintegrate to `∀ᵐ p, ...` and combine with characteristic loss-frequency integrability
  have hae_char : ∀ᵐ p : E × E ∂volume, ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      lhsE (t, p) ≤ rhsE (t, p) := by
    have hprod : (volume : Measure (ℝ × (E × E))).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) =
        (volume.restrict (Set.Ioi (0 : ℝ))).prod volume := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod] at hae_all
    have hswap : ∀ᵐ q : (E × E) × ℝ ∂(volume : Measure (E × E)).prod
        (volume.restrict (Set.Ioi (0 : ℝ))), lhsE (q.2, q.1) ≤ rhsE (q.2, q.1) :=
      (Measure.measurePreserving_swap (μ := (volume : Measure (E × E)))
        (ν := volume.restrict (Set.Ioi (0 : ℝ)))).quasiMeasurePreserving.ae hae_all
    exact Measure.ae_ae_of_ae_prod hswap
  filter_upwards [ae_locallyIntegrableOn_char_Ici (F := L_st)
    (weakBoltzmannLimit_lossFreq_locallyIntegrableOn hB W), hae_char] with p hpL hpSup
  have hL_ii : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun s ↦ L_st s (p.1 + s • p.2) p.2) volume 0 T := fun T hT ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      ((hpL.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self)
  have hQ_ii : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) volume 0 T := by
    intro T hT
    have hvol_pos : volume (Set.Ioo T (T + 1)) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hae_Ioo : ∀ᵐ t ∂volume.restrict (Set.Ioo T (T + 1)), lhsE (t, p) ≤ rhsE (t, p) :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (μ := (volume : Measure ℝ))
        (fun t (ht : t ∈ Set.Ioo T (T + 1)) ↦ hT.trans ht.1) le_rfl)).ae_le hpSup
    have hne : (Set.Ioo T (T + 1) ∩ {t | lhsE (t, p) ≤ rhsE (t, p)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_Ioo
      have hsub : Set.Ioo T (T + 1) ⊆ {t | ¬ (t ∈ Set.Ioo T (T + 1) → lhsE (t, p) ≤ rhsE (t, p))} :=
        fun t ht h ↦ Set.eq_empty_iff_forall_notMem.mp hempty t ⟨ht, h ht⟩
      exact hvol_pos (measure_mono_null hsub hae_Ioo)
    obtain ⟨t₀, ht₀_mem, ht₀_le⟩ := hne
    have hE0_pos : 0 < charExpFactor L_st 0 t₀ p.1 p.2 := charExpFactor_pos _ _ _ _ _
    have hE_ge : ∀ s ∈ Set.Ioc 0 T,
        charExpFactor L_st 0 t₀ p.1 p.2 ≤ charExpFactor L_st s t₀ p.1 p.2 := fun s hs ↦ by
      rw [charExpFactor_apply, charExpFactor_apply]
      refine Real.exp_le_exp.mpr (neg_le_neg (setIntegral_mono_set
        ((hpL.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self) (Eventually.of_forall fun r ↦ hLst_nn r _ _)
        (Eventually.of_forall fun r hr ↦ ⟨hs.1.trans hr.1, hr.2⟩)))
    have hQ_lint : (∫⁻ s in Set.Ioc 0 T,
        ENNReal.ofReal (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2)) < ∞ := by
      have hmul : ENNReal.ofReal (charExpFactor L_st 0 t₀ p.1 p.2) *
          (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2)) ≤
          rhsE (t₀, p) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (charExpFactor L_st 0 t₀ p.1 p.2) *
                ENNReal.ofReal (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2))
            ≤ ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal
                (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 *
                  charExpFactor L_st s t₀ p.1 p.2) :=
              lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                rw [← ENNReal.ofReal_mul hE0_pos.le, mul_comm]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_left (hE_ge s hs) (hGain_nn _ _ _)))
          _ ≤ ∫⁻ s in Set.Ioc 0 t₀, ENNReal.ofReal
                (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 *
                  charExpFactor L_st s t₀ p.1 p.2) :=
              lintegral_mono_set (Set.Ioc_subset_Ioc_right ht₀_mem.1.le)
          _ ≤ lhsE (t₀, p) := le_add_self
          _ ≤ rhsE (t₀, p) := ht₀_le
      have hlt := hmul.trans_lt (ENNReal.ofReal_lt_top : rhsE (t₀, p) < ∞)
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hE0_pos).ne'] at hlt
      exact lt_irrefl ∞ hlt
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ?_
    have hQm : Measurable (fun s : ℝ ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2) :=
      hGain_meas.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, (p.1 + s • p.2, p.2))).measurable
    refine ⟨hQm.aestronglyMeasurable, ?_⟩
    simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hGain_nn _ _ _)] using
      hQ_lint
  refine ⟨fun T hT ↦ ⟨hL_ii T hT, hQ_ii T hT⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hpSup] with t ht hle
  have ht_pos : 0 < t := ht
  have hprod_int : IntegrableOn (fun s ↦ boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 *
      charExpFactor L_st s t p.1 p.2) (Set.Ioc 0 t) volume := by
    have hQi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mp (hQ_ii t ht_pos)
    have hEm : Measurable (fun s : ℝ ↦ charExpFactor L_st s t p.1 p.2) :=
      (measurable_charExpFactor hLst_meas).comp
        (by fun_prop : Continuous fun s : ℝ ↦ ((s, t), p)).measurable
    refine hQi.mono' (hQi.aestronglyMeasurable.mul hEm.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hGain_nn _ _ _) (charExpFactor_pos _ _ _ _ _).le)]
    exact (mul_le_mul_of_nonneg_left (charExpFactor_le_one hLst_nn s t p.1 p.2)
      (hGain_nn _ _ _)).trans_eq (mul_one _)
  have hQ_eq : (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal
      (boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 * charExpFactor L_st s t p.1 p.2)) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, boltzmannGainOp B (W.fSt s (p.1 + s • p.2)) p.2 *
        Real.exp (-(∫ r in s..t, L_st r (p.1 + r • p.2) p.2))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hprod_int (Eventually.of_forall fun _ ↦
      mul_nonneg (hGain_nn _ _ _) (charExpFactor_pos _ _ _ _ _).le),
      intervalIntegral.integral_of_le ht_pos.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [charExpFactor_apply, intervalIntegral.integral_of_le hs.2]
  have hE0_eq : charExpFactor L_st 0 t p.1 p.2 =
      Real.exp (-(∫ r in (0 : ℝ)..t, L_st r (p.1 + r • p.2) p.2)) := by
    rw [charExpFactor_apply, intervalIntegral.integral_of_le ht_pos.le]
  dsimp only [lhsE, rhsE] at hle
  rw [hQ_eq, hE0_eq, ← ENNReal.ofReal_add
    (mul_nonneg (by rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl _ _) (Real.exp_pos _).le)
    (intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦
      mul_nonneg (hGain_nn _ _ _) (Real.exp_pos _).le)] at hle
  have hfin := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (add_nonneg
      (mul_nonneg (by rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl _ _) (Real.exp_pos _).le)
      (intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦
        mul_nonneg (hGain_nn _ _ _) (Real.exp_pos _).le)),
    ENNReal.toReal_ofReal (W.fSt_nn t (p.1 + t • p.2) p.2)] at hfin

end SupersolExhaustion

end MeasureTheory
