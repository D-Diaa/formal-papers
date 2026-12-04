module

public import PaperLib.Probability.BrownianMotion.KilledBessel

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.BrownianMotion.StrongMarkov
import PaperLib.Probability.FunctionalLimit.PathConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Killed 1D Brownian Motion Path-Space Equivalence and Exponential-Area Boundary Limits

Building on `PaperLib.Probability.BrownianMotion.KilledBessel`, this module establishes:
1. **Killed 1D Brownian motion and path-space radial equivalence**: one-step reflection density
   (`IsBrownianReal.measure_killed_one_step`), finite-dimensional Markov law
   (`IsBrownianReal.lintegral_killed_grid`), telescoping Doob $h$-transform
   (`iteratedKernelLIntegral_dirichlet_eq_bessel3D`), finite-grid equivalence
   (`lintegral_killed_grid_eq_bessel3D`), and full path-space radial equivalence
   (`lintegral_killed_path_eq_bessel3D`, `integral_killed_path_eq_bessel3D`).
2. **Exponential-area boundary limits, uniform convergence, and radial identity**: `x ↓ 0`
   convergence for bounded `h` continuous on `(0, ∞)`, compact-uniform convergence on
   `c ∈ [-M, M]`, continuity in `c`, and the killed exponential-area radial identity.

## Main declarations

* `ProbabilityTheory.IsBrownianReal.measure_killed_one_step`,
  `ProbabilityTheory.IsBrownianReal.lintegral_killed_grid`,
  `ProbabilityTheory.iteratedKernelLIntegral_dirichlet_eq_bessel3D`,
  `ProbabilityTheory.lintegral_killed_grid_eq_bessel3D`,
  `ProbabilityTheory.lintegral_killed_path_eq_bessel3D`,
  `ProbabilityTheory.integrable_killed_path_of_bessel3D`,
  `ProbabilityTheory.integral_killed_path_eq_bessel3D`.
* `ProbabilityTheory.IsIndepBrownian.tendsto_integral_exp_area_mul_div_bessel3D`,
  `ProbabilityTheory.IsIndepBrownian.tendstoUniformlyOn_integral_exp_area_div_bessel3D`,
  `ProbabilityTheory.IsIndepBrownian.continuous_integral_exp_area_mul_div_bessel3D`,
  `ProbabilityTheory.integral_killed_exp_area_eq_bessel3D`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Killed 1D Brownian Motion and Telescoping Path-Space Radial Equivalence -/

section KilledBrownianEquivalence

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {W : Fin 3 → ℝ≥0 → Ω' → ℝ}

/-- Every `IsBrownianReal B P` admits a clean version `W` with everywhere continuous paths,
everywhere `W 0 ω = 0`, and measurable marginals `W t` agreeing with `B` almost surely. -/
private lemma exists_clean_brownian (hB : IsBrownianReal B P) :
    ∃ W : ℝ≥0 → Ω → ℝ, IsBrownianReal W P ∧ (∀ ω, Continuous (W · ω)) ∧
      (∀ ω, W 0 ω = 0) ∧ (∀ t, Measurable (W t)) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω := by
  classical
  let N₀ : Set Ω := toMeasurable P {ω | ¬ Continuous (B · ω)}
  have hN₀_ae : ∀ᵐ ω ∂P, ω ∉ N₀ :=
    compl_mem_ae_iff.mpr ((measure_toMeasurable _).trans (ae_iff.mp hB.cont))
  let W₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₀ then 0 else B t ω
  have hW₀_cont (ω : Ω) : Continuous (W₀ · ω) := by
    by_cases hω : ω ∈ N₀
    · simpa only [W₀, ite_eq_left hω] using continuous_const
    · simpa only [W₀, ite_eq_right hω] using
        (by by_contra h; exact hω (subset_toMeasurable P _ h) : Continuous (B · ω))
  let f : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ W₀ t ω, hW₀_cont ω⟩
  have hf_ae : AEMeasurable f P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun t _ ↦ (hB.aemeasurable t).congr (hN₀_ae.mono fun ω hω ↦ (ite_eq_right hω).symm)
  let f' : Ω → C(ℝ≥0, ℝ) := hf_ae.mk f
  let N₁ : Set Ω := toMeasurable P {ω | f' ω 0 ≠ 0}
  have hN₁_null : P N₁ = 0 := (measure_toMeasurable _).trans (ae_iff.mp (by
    filter_upwards [hN₀_ae, hB.eval_zero_ae_eq_zero, hf_ae.ae_eq_mk] with ω hω h0 hmk
    have hval : f ω 0 = f' ω 0 := congrFun (congrArg DFunLike.coe hmk) 0
    simpa only [not_not, ← hval, show f ω 0 = B 0 ω from ite_eq_right hω] using h0))
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N₁ then 0 else f' ω t
  have hW_cont (ω : Ω) : Continuous (W · ω) := by
    by_cases hω : ω ∈ N₁
    · simpa only [W, ite_eq_left hω] using continuous_const
    · simpa only [W, ite_eq_right hω] using (f' ω).continuous
  have hW_zero (ω : Ω) : W 0 ω = 0 := by
    by_cases hω : ω ∈ N₁
    · exact ite_eq_left hω
    · rw [show W 0 ω = f' ω 0 from ite_eq_right hω]
      by_contra hne; exact hω (subset_toMeasurable P _ hne)
  have hBW : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω = W t ω := by
    filter_upwards [hN₀_ae, compl_mem_ae_iff.mpr hN₁_null, hf_ae.ae_eq_mk] with ω h0 h1 hmk t
    change B t ω = if ω ∈ N₁ then 0 else f' ω t
    rw [ite_eq_right h1, ← congrFun (congrArg DFunLike.coe hmk) t]; exact (ite_eq_right h0).symm
  exact ⟨W, ⟨hB.toIsPreBrownianReal.congr fun t ↦ hBW.mono fun _ h ↦ h t,
    Eventually.of_forall hW_cont⟩, hW_cont, hW_zero, fun t ↦ Measurable.ite
    (measurableSet_toMeasurable P _) measurable_const
    ((ContinuousMap.measurable_eval t).comp hf_ae.measurable_mk), hBW⟩

/-- Sign symmetry of standard Wiener measure on `C(unitInterval, ℝ)`. -/
private lemma stdWienerMeasure_map_neg :
    (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ -γ) = stdWienerMeasure := by
  let W₀ := gluedWienerProcess; have hcont := continuous_gluedWienerProcess
  have h1 := hasLaw_unitIntervalRestrict_stdWienerMeasure
    isBrownianReal_gluedWienerProcess.toIsPreBrownianReal hcont
  have h2 := hasLaw_unitIntervalRestrict_stdWienerMeasure
    isBrownianReal_gluedWienerProcess.toIsPreBrownianReal.neg (fun ω ↦ (hcont ω).neg)
  have hcomp : unitIntervalRestrict (-W₀) (fun ω ↦ (hcont ω).neg) =
      (fun γ : C(unitInterval, ℝ) ↦ -γ) ∘ unitIntervalRestrict W₀ hcont := by
    ext ω s; simp only [Function.comp_apply, unitIntervalRestrict_apply, ContinuousMap.neg_apply]
    rfl
  calc (stdWienerMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ -γ)
      = (stdWienerInfinitePi.map (unitIntervalRestrict W₀ hcont)).map (fun γ ↦ -γ) := by
          rw [h1.map_eq]
    _ = stdWienerInfinitePi.map ((fun γ : C(unitInterval, ℝ) ↦ -γ) ∘
          unitIntervalRestrict W₀ hcont) :=
          AEMeasurable.map_map_of_aemeasurable continuous_neg.measurable.aemeasurable
            h1.aemeasurable
    _ = stdWienerMeasure := by rw [← hcomp, h2.map_eq]

/-- Survival of `x + W` on `[0, t]` coincides with `t < levelPassageTime (-W) x`. -/
private lemma survive_eq_lt_levelPassageTime {W : ℝ≥0 → Ω → ℝ} (hW_cont : ∀ ω, Continuous (W · ω))
    (x : ℝ) (t : ℝ≥0) :
    {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + W s ω} =
      {ω | (t : WithTop ℝ≥0) < levelPassageTime (fun s ω ↦ -W s ω) x ω} := by
  ext ω
  let W' : ℝ≥0 → Ω → ℝ := fun s ω ↦ -W s ω
  have hneg_cont : Continuous (W' · ω) := (hW_cont ω).neg
  change (∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + W s ω) ↔ (t : WithTop ℝ≥0) < levelPassageTime W' x ω
  rw [← not_le, levelPassageTime_le_iff_le_processRunningMax hneg_cont t, not_le]
  refine ⟨fun h ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨s₀, hs₀, hmax⟩ := exists_mem_Icc_eq_processRunningMax hneg_cont t
    rw [← hmax]; dsimp only [W']; linarith [h s₀ hs₀]
  · have hle := le_processRunningMax_of_mem_Icc hneg_cont hs; dsimp only [W'] at hle; linarith

/-- Comap measurability of a rescaled `unitIntervalRestrict` relative to the underlying process. -/
private lemma comap_unitIntervalRestrict_scaled_le {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hcont : ∀ ω, Continuous (fun u ↦ (√(T : ℝ))⁻¹ * W (T * u) ω)) :
    MeasurableSpace.comap
      (unitIntervalRestrict (fun u ω ↦ (√(T : ℝ))⁻¹ * W (T * u) ω) hcont) inferInstance ≤
      MeasurableSpace.comap (fun ω s ↦ W s ω) inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval_of_dense (D := Set.univ) dense_univ,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  rw [MeasurableSpace.comap_comp,
    show ((fun γ : C(unitInterval, ℝ) ↦ γ s.1) ∘
      unitIntervalRestrict (fun u ω ↦ (√(T : ℝ))⁻¹ * W (T * u) ω) hcont) =
      (fun g : ℝ≥0 → ℝ ↦ (√(T : ℝ))⁻¹ * g (T * ⟨s.1.1, unitInterval.nonneg s.1⟩)) ∘
        (fun ω r ↦ W r ω) from funext fun ω ↦ by simp [unitIntervalRestrict_apply],
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_const.mul (measurable_pi_apply _)).comap_le

/-- Reflection step for a clean 1D Brownian motion: hitting `0` by time `t` and ending in
`Spos ⊆ (0, ∞)` has the same probability as ending in `-Spos`. -/
private lemma measure_hit_and_end_eq_neg {W : ℝ≥0 → Ω → ℝ} (hW_bm : IsBrownianReal W P)
    (hW_cont : ∀ ω, Continuous (W · ω)) (hW_zero : ∀ ω, W 0 ω = 0)
    (hW_meas : ∀ s, Measurable (W s)) {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t)
    {Spos : Set ℝ} (hSpos : MeasurableSet Spos) (hSpos_sub : Spos ⊆ Ioi 0) :
    P ({ω | levelPassageTime (fun s ω ↦ -W s ω) x ω ≤ (t : WithTop ℝ≥0)} ∩
        {ω | x + W t ω ∈ Spos}) =
      P {ω | x + W t ω ∈ Neg.neg ⁻¹' Spos} := by
  have := (hW_bm.hasLaw_eval 0).isProbabilityMeasure
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  let W' : ℝ≥0 → Ω → ℝ := fun s ω ↦ -W s ω
  have hW'_bm : IsBrownianReal W' P :=
    ⟨hW_bm.toIsPreBrownianReal.neg, Eventually.of_forall fun ω ↦ (hW_cont ω).neg⟩
  have hW'_cont (ω : Ω) : Continuous (W' · ω) := (hW_cont ω).neg
  have hW'_meas (s : ℝ≥0) : Measurable (W' s) := (hW_meas s).neg
  let hms : ∀ s, StronglyMeasurable (W' s) := fun s ↦ (hW'_meas s).stronglyMeasurable
  have hW'_filt := hW'_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
  let τ := levelPassageTime W' x
  have hτ_st : IsStoppingTime (Filtration.natural W' hms) τ :=
    isStoppingTime_levelPassageTime (fun s ↦ (Filtration.stronglyAdapted_natural hms s).measurable)
      hW'_cont x
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    (mem_ae_iff_prob_eq_one (measurableSet_lt (measurable_levelPassageTime hW'_meas hW'_cont x)
      measurable_const)).mpr <| by
      simpa [driftedBrownian_zero_one] using hW'_filt.prob_levelPassageTime_driftedBrownian_lt_top
        hW'_cont (fun ω ↦ by simp [W', hW_zero ω]) (le_rfl : (0 : ℝ) ≤ 0) hx
  have hτ_ne_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτ_fin.mono fun _ h ↦ h.ne
  let Wsh := shiftedBrownian W' τ
  have hWsh_bm := hW'_filt.isBrownianReal_shiftedBrownian
    (Eventually.of_forall hW'_cont) hτ_st hτ_ne_top
  have hWsh_cont (ω : Ω) : Continuous (Wsh · ω) :=
    ((hW'_cont ω).comp (continuous_id.add continuous_const)).sub continuous_const
  let Wsc : ℝ≥0 → Ω → ℝ := fun u ω ↦ (√(t : ℝ))⁻¹ * Wsh (t * u) ω
  have hWsc_cont (ω : Ω) : Continuous (Wsc · ω) :=
    continuous_const.mul ((hWsh_cont ω).comp (continuous_const.mul continuous_id))
  let U : Ω → C(unitInterval, ℝ) := unitIntervalRestrict Wsc hWsc_cont
  have hU_meas : Measurable U := measurable_unitIntervalRestrict hWsc_cont
    (fun u ↦ measurable_const.mul (measurable_shiftedBrownian hW'_meas hW'_cont hτ_st (t * u)))
  have hU_law : HasLaw U stdWienerMeasure P :=
    hasLaw_unitIntervalRestrict_stdWienerMeasure (hWsh_bm.toIsPreBrownianReal.smul ht.ne') hWsc_cont
  let τR : Ω → ℝ := fun ω ↦ (((τ ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  have hτR_meas : Measurable τR := NNReal.continuous_coe.measurable.comp
    ((measurable_levelPassageTime hW'_meas hW'_cont x).untopD (0 : ℝ≥0))
  have hind_τU : IndepFun τR U P :=
    (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (hW'_filt.indep_shiftedBrownian_stoppedMeasurableSpace hW'_cont hτ_st hτ_ne_top)
      (NNReal.continuous_coe.measurable.comp (hτ_st.measurable.untopD (0 : ℝ≥0))).comap_le)
      (comap_unitIntervalRestrict_scaled_le hWsc_cont)).symm
  have hpair_neg : P.map (fun ω ↦ (τR ω, -U ω)) = P.map (fun ω ↦ (τR ω, U ω)) := by
    rw [show (fun ω ↦ (τR ω, -U ω)) = (Prod.map id Neg.neg) ∘ (fun ω ↦ (τR ω, U ω)) from rfl,
      ← Measure.map_map (measurable_id.prodMap continuous_neg.measurable)
        (hτR_meas.prodMk hU_meas),
      hind_τU.map_prod_eq_prod_map_map hτR_meas.aemeasurable hU_meas.aemeasurable, hU_law.map_eq,
      ← Measure.map_prod_map _ _ measurable_id continuous_neg.measurable,
      Measure.map_id, stdWienerMeasure_map_neg]
  let toI : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  let evalEnd : ℝ × C(unitInterval, ℝ) → ℝ :=
    fun p ↦ -(√(t : ℝ) * p.2 (toI (((t : ℝ) - p.1) / (t : ℝ))))
  have hevalEnd : Measurable evalEnd :=
    (continuous_const.mul (continuous_eval.comp (continuous_snd.prodMk
      ((continuous_projIcc : Continuous toI).comp
        ((continuous_const.sub continuous_fst).div_const _))))).neg.measurable
  let E : Set (ℝ × C(unitInterval, ℝ)) := {p | p.1 ∈ Icc (0 : ℝ) (t : ℝ) ∧ evalEnd p ∈ Spos}
  have hE_meas : MeasurableSet E :=
    (measurableSet_Icc.preimage measurable_fst).inter (hSpos.preimage hevalEnd)
  have haux : ∀ᵐ ω ∂P, (τ ω ≤ (t : WithTop ℝ≥0) ↔ τR ω ∈ Icc (0 : ℝ) (t : ℝ)) ∧
      (τ ω ≤ (t : WithTop ℝ≥0) → evalEnd (τR ω, U ω) = x + W t ω) := by
    filter_upwards [hτ_fin] with ω hfin
    have hspec := levelPassageTime_spec_of_lt_top (hW'_cont ω)
      (by simp [W', hW_zero ω, hx.le]) hfin
    have hiff : τ ω ≤ (t : WithTop ℝ≥0) ↔ τR ω ∈ Icc (0 : ℝ) (t : ℝ) := by
      cases hτ : τ ω with
      | top => exact (hfin.ne hτ).elim
      | coe u =>
        simp only [τR, hτ, WithTop.untopD_coe, mem_Icc, NNReal.coe_nonneg, true_and,
          NNReal.coe_le_coe]
        exact WithTop.coe_le_coe
    refine ⟨hiff, fun hle ↦ ?_⟩
    set sI : unitInterval := toI (((t : ℝ) - τR ω) / (t : ℝ))
    have hmem : ((t : ℝ) - τR ω) / (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr (hiff.mp hle).2) htR.le,
        (div_le_one htR).mpr (by linarith [NNReal.coe_nonneg ((τ ω).untopD 0)])⟩
    have hproj : (sI : ℝ) = ((t : ℝ) - τR ω) / (t : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
    let sNN : ℝ≥0 := ⟨(sI : ℝ), unitInterval.nonneg sI⟩
    have hmul : t * sNN + (τ ω).untopD 0 = t := NNReal.coe_injective <| by
      change (t : ℝ) * (sI : ℝ) + τR ω = (t : ℝ); rw [hproj]; field_simp [htR.ne']; ring
    have hUval : U ω sI = (√(t : ℝ))⁻¹ * (W' t ω - x) := by
      rw [unitIntervalRestrict_apply Wsc hWsc_cont ω sI]
      dsimp only [Wsc, Wsh]; rw [shiftedBrownian_apply, hmul, hspec.1]
    dsimp only [evalEnd]
    rw [show toI (((t : ℝ) - τR ω) / (t : ℝ)) = sI from rfl, hUval, ← mul_assoc,
      mul_inv_cancel₀ (sqrt_pos.mpr htR).ne', one_mul]; simp only [W']; ring
  have hpre_pos : {ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | x + W t ω ∈ Spos} =ᵐ[P]
      (fun ω ↦ (τR ω, U ω)) ⁻¹' E :=
    haux.mono fun ω ⟨hiff, heval⟩ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨hiff.mp h1, by rwa [heval h1]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hiff.mpr h1, by change x + W t ω ∈ Spos; rwa [← heval (hiff.mpr h1)]⟩⟩
  have hpre_neg : {ω | x + W t ω ∈ Neg.neg ⁻¹' Spos} =ᵐ[P] (fun ω ↦ (τR ω, -U ω)) ⁻¹' E :=
    haux.mono fun ω ⟨hiff, heval⟩ ↦ by
      have heval_neg : τ ω ≤ (t : WithTop ℝ≥0) → evalEnd (τR ω, -U ω) = -(x + W t ω) := fun hle ↦ by
        have := heval hle; dsimp only [evalEnd] at *; simp only [ContinuousMap.neg_apply]; linarith
      refine ⟨fun h2 ↦ ?_, fun ⟨h1, h2⟩ ↦ by
        change -(x + W t ω) ∈ Spos; rwa [← heval_neg (hiff.mpr h1)]⟩
      have hle : τ ω ≤ (t : WithTop ℝ≥0) := by
        rw [levelPassageTime_le_iff_le_processRunningMax (hW'_cont ω) t]
        have := le_processRunningMax_of_mem_Icc (hW'_cont ω) (⟨bot_le, le_rfl⟩ : t ∈ Icc 0 t)
        have hneg : 0 < -(x + W t ω) := hSpos_sub h2; simp only [W'] at this; linarith
      exact ⟨hiff.mp hle, by rw [heval_neg hle]; exact h2⟩
  have hnegU_meas : Measurable (fun ω ↦ -U ω) := continuous_neg.measurable.comp hU_meas
  rw [measure_congr hpre_pos, ← Measure.map_apply (hτR_meas.prodMk hU_meas) hE_meas,
    ← hpair_neg, Measure.map_apply (hτR_meas.prodMk hnegU_meas) hE_meas, ← measure_congr hpre_neg]

/-- Pointwise identity relating `gaussianPDF` to `ENNReal.ofReal (heatKernel1D ...)`. -/
private lemma gaussianPDF_eq_ofReal_heatKernel1D (x : ℝ) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    gaussianPDF x t y = ENNReal.ofReal (heatKernel1D (t : ℝ) (x - y)) := by
  rw [gaussianPDF, gaussianPDFReal, heatKernel1D_of_pos (NNReal.coe_pos.mpr ht)]
  congr 1; rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]

/-- Gaussian marginal probabilities for `x + W t` and `-(x + W t)` expressed via `heatKernel1D`. -/
private lemma measure_add_brownian_eq_lintegral_heatKernel {W : ℝ≥0 → Ω → ℝ}
    (hW_bm : IsBrownianReal W P) (hW_meas : ∀ s, Measurable (W s))
    (x : ℝ) {t : ℝ≥0} (ht : 0 < t) {Spos : Set ℝ} (hSpos : MeasurableSet Spos) :
    P {ω | x + W t ω ∈ Spos} = ∫⁻ y in Spos, ENNReal.ofReal (heatKernel1D (t : ℝ) (x - y)) ∧
      P {ω | x + W t ω ∈ Neg.neg ⁻¹' Spos} =
        ∫⁻ y in Spos, ENNReal.ofReal (heatKernel1D (t : ℝ) (x + y)) := by
  have hlaw_pos : HasLaw (fun ω ↦ x + W t ω) (gaussianReal x t) P := by
    simpa [zero_add] using gaussianReal_const_add (hW_bm.toIsPreBrownianReal.hasLaw_eval t) x
  have hlaw_neg : HasLaw (fun ω ↦ -(x + W t ω)) (gaussianReal (-x) t) P := by
    have hX_meas : Measurable (fun ω ↦ x + W t ω) := measurable_const.add (hW_meas t)
    refine ⟨hX_meas.neg.aemeasurable, ?_⟩
    rw [show (fun ω ↦ -(x + W t ω)) = Neg.neg ∘ (fun ω ↦ x + W t ω) from rfl,
      ← Measure.map_map continuous_neg.measurable hX_meas, hlaw_pos.map_eq, gaussianReal_map_neg]
  refine ⟨?_, ?_⟩
  · change P ((fun ω ↦ x + W t ω) ⁻¹' Spos) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw_pos.aemeasurable hSpos, hlaw_pos.map_eq,
      gaussianReal_of_var_ne_zero x ht.ne', withDensity_apply _ hSpos]
    exact setLIntegral_congr_fun hSpos fun y _ ↦ gaussianPDF_eq_ofReal_heatKernel1D x ht y
  · change P ((fun ω ↦ -(x + W t ω)) ⁻¹' Spos) = _
    rw [← Measure.map_apply_of_aemeasurable hlaw_neg.aemeasurable hSpos, hlaw_neg.map_eq,
      gaussianReal_of_var_ne_zero (-x) ht.ne', withDensity_apply _ hSpos]
    exact setLIntegral_congr_fun hSpos fun y _ ↦ by
      rw [gaussianPDF_eq_ofReal_heatKernel1D (-x) ht y,
        show -x - y = -(x + y) by ring, heatKernel1D_neg]

/-- **Single-step killed 1D Brownian density (reflection principle)**: for any standard 1D Brownian
motion `B`, starting point `x > 0`, time `t > 0`, and Borel set `S ⊆ ℝ`,
`P ({∀ s ∈ [0, t], 0 < x + B s} ∩ {x + B t ∈ S}) = ∫⁻ y in S ∩ Ioi 0, ofReal (k_t(x, y))`. -/
theorem IsBrownianReal.measure_killed_one_step (hB : IsBrownianReal B P)
    {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t) {S : Set ℝ} (hS : MeasurableSet S) :
    P ({ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω} ∩ {ω | x + B t ω ∈ S}) =
      ∫⁻ y in S ∩ Ioi (0 : ℝ), ENNReal.ofReal (dirichletHalfLineKernel (t : ℝ) x y) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨W, hW_bm, hW_cont, hW_zero, hW_meas, hBW⟩ := exists_clean_brownian hB
  rw [show P ({ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω} ∩ {ω | x + B t ω ∈ S}) =
      P ({ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + W s ω} ∩ {ω | x + W t ω ∈ S}) from
    measure_congr (hBW.mono fun ω hω ↦ ⟨fun ⟨h1, h2⟩ ↦
      ⟨fun s hs ↦ by rw [← hω s]; exact h1 s hs, by change x + W t ω ∈ S; rw [← hω t]; exact h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ by rw [hω s]; exact h1 s hs,
        by change x + B t ω ∈ S; rw [hω t]; exact h2⟩⟩)]
  let τ := levelPassageTime (fun s ω ↦ -W s ω) x
  let Spos : Set ℝ := S ∩ Ioi 0
  have hSpos : MeasurableSet Spos := hS.inter measurableSet_Ioi
  have hsurv_inter : {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + W s ω} ∩ {ω | x + W t ω ∈ S} =
      {ω | (t : WithTop ℝ≥0) < τ ω} ∩ {ω | x + W t ω ∈ Spos} := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, Spos, mem_Ioi]
    have hiff := Set.ext_iff.mp (survive_eq_lt_levelPassageTime hW_cont x t) ω
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hiff.mp h1, h2, h1 t ⟨bot_le, le_rfl⟩⟩,
      fun ⟨h1, h2, _⟩ ↦ ⟨hiff.mpr h1, h2⟩⟩
  have hhit_meas : MeasurableSet {ω | τ ω ≤ (t : WithTop ℝ≥0)} := measurableSet_le
    (measurable_levelPassageTime (fun s ↦ (hW_meas s).neg) (fun ω ↦ (hW_cont ω).neg) x)
    measurable_const
  have hadd : P ({ω | (t : WithTop ℝ≥0) < τ ω} ∩ {ω | x + W t ω ∈ Spos}) +
      P ({ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | x + W t ω ∈ Spos}) = P {ω | x + W t ω ∈ Spos} := by
    have hdisj : Disjoint ({ω | (t : WithTop ℝ≥0) < τ ω} ∩ {ω | x + W t ω ∈ Spos})
        ({ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | x + W t ω ∈ Spos}) :=
      Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_left.mpr fun ω h1 h2 ↦ not_le_of_gt (mem_ofPred_eq.mp h1) (mem_ofPred_eq.mp h2))
    have hunion : ({ω | (t : WithTop ℝ≥0) < τ ω} ∩ {ω | x + W t ω ∈ Spos}) ∪
        ({ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩ {ω | x + W t ω ∈ Spos}) = {ω | x + W t ω ∈ Spos} := by
      ext ω; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.right And.right, fun h ↦ (lt_or_ge (t : WithTop ℝ≥0) (τ ω)).elim
        (fun h1 ↦ Or.inl ⟨h1, h⟩) (fun h2 ↦ Or.inr ⟨h2, h⟩)⟩
    rw [← measure_union hdisj (hhit_meas.inter ((measurable_const.add (hW_meas t)) hSpos)), hunion]
  have hrefl := measure_hit_and_end_eq_neg hW_bm hW_cont hW_zero hW_meas hx ht hSpos
    inter_subset_right
  obtain ⟨hP1, hP2⟩ := measure_add_brownian_eq_lintegral_heatKernel hW_bm hW_meas x ht hSpos
  have hfin2 : (∫⁻ y in Spos, ENNReal.ofReal (heatKernel1D (t : ℝ) (x + y))) ≠ ⊤ := by
    rw [← hP2]; exact measure_ne_top P _
  rw [hsurv_inter]
  have hdir_meas :
      Measurable (fun y : ℝ ↦ ENNReal.ofReal (dirichletHalfLineKernel (t : ℝ) x y)) := by
    simp_rw [dirichletHalfLineKernel_def]
    exact ENNReal.measurable_ofReal.comp
      (((measurable_heatKernel1D _).comp (measurable_const.sub measurable_id)).sub
        ((measurable_heatKernel1D _).comp (measurable_const.add measurable_id)))
  have hsum_dir : (∫⁻ y in Spos, ENNReal.ofReal (dirichletHalfLineKernel (t : ℝ) x y)) +
      (∫⁻ y in Spos, ENNReal.ofReal (heatKernel1D (t : ℝ) (x + y))) =
      ∫⁻ y in Spos, ENNReal.ofReal (heatKernel1D (t : ℝ) (x - y)) := by
    rw [← lintegral_add_left hdir_meas]
    exact setLIntegral_congr_fun hSpos fun y hy ↦ by
      rw [← ENNReal.ofReal_add (dirichletHalfLineKernel_nonneg _ hx.le hy.2.le)
        (heatKernel1D_nonneg _ _), dirichletHalfLineKernel_def, sub_add_cancel]
  rw [hrefl, hP1, hP2] at hadd
  exact (ENNReal.add_left_inj hfin2).mp (hadd.trans hsum_dir.symm)

/-- Invariance of `iteratedKernelLIntegral` under shifting the time grid (preserving step sizes). -/
private lemma iteratedKernelLIntegral_congr_diff (K : ℝ → ℝ → ℝ → ℝ) :
    ∀ {k : ℕ} (s₁ s₂ : Fin (k + 1) → ℝ≥0),
      (∀ j : Fin k, ((s₁ j.succ : ℝ) - (s₁ j.castSucc : ℝ)) =
        ((s₂ j.succ : ℝ) - (s₂ j.castSucc : ℝ))) →
      ∀ (z : ℝ) (g : (Fin k → ℝ) → ℝ≥0∞),
        iteratedKernelLIntegral K s₁ z g = iteratedKernelLIntegral K s₂ z g
  | 0, _, _, _, _, _ => rfl
  | _ + 1, s₁, s₂, hdiff, z, g => by
      simp only [iteratedKernelLIntegral_succ]
      have h0 := hdiff 0; simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h0; rw [h0]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      congr 1
      exact iteratedKernelLIntegral_congr_diff K (fun j ↦ s₁ j.succ) (fun j ↦ s₂ j.succ)
        (fun j ↦ by simpa only [Fin.castSucc_succ] using hdiff j.succ) u _

/-- Clean-version induction for the killed 1D Brownian finite-grid transition law. -/
private lemma lintegral_killed_grid_clean :
    ∀ {m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {W : ℝ≥0 → Ω₀ → ℝ},
      IsBrownianReal W P₀ → (∀ ω, Continuous (W · ω)) → (∀ ω, W 0 ω = 0) →
      (∀ s, Measurable (W s)) → ∀ {x : ℝ}, 0 < x → ∀ {t : Fin (m + 1) → ℝ≥0},
      t 0 = 0 → StrictMono t → ∀ {f : (Fin m → ℝ) → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last m)), 0 < x + W s ω}.indicator
            (fun ω ↦ f (fun j : Fin m ↦ x + W (t j.succ) ω)) ω ∂P₀ =
          iteratedKernelLIntegral dirichletHalfLineKernel t x f
  | 0, _, _, _, W, hW, _, hW0, _, x, hx, t, ht0, _, f, _ => by
      have := (hW.hasLaw_eval 0).isProbabilityMeasure
      simp only [iteratedKernelLIntegral_zero]
      have hcongr : ∀ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last 0)), 0 < x + W s ω}.indicator
          (fun ω ↦ f (fun j : Fin 0 ↦ x + W (t j.succ) ω)) ω = f Fin.elim0 := fun ω ↦ by
        rw [indicator_of_mem (fun s hs ↦ by
          have hs0 : s = 0 := le_antisymm (hs.2.trans (by simp [ht0])) bot_le
          rw [hs0, hW0 ω, add_zero]; exact hx)]
        congr 1; ext j; exact j.elim0
      simp_rw [hcongr, lintegral_const, measure_univ, mul_one]
  | m + 1, Ω₀, _, P₀, W, hW, hW_cont, _, hW_meas, x, hx, t, ht0, ht, f, hf => by
      have := (hW.hasLaw_eval 0).isProbabilityMeasure
      let t₁ : ℝ≥0 := t 1
      have ht1_pos : 0 < t₁ := by rw [← ht0]; exact ht (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      let Wsh : ℝ≥0 → Ω₀ → ℝ := fun u ω ↦ W (u + t₁) ω - W t₁ ω
      let hms : ∀ s, StronglyMeasurable (W s) := fun s ↦ (hW_meas s).stronglyMeasurable
      have hW_filt := hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hms
      have hτ_st := isStoppingTime_const (Filtration.natural W hms) t₁
      have hWsh_bm : IsBrownianReal Wsh P₀ := hW_filt.isBrownianReal_shiftedBrownian
        (Eventually.of_forall hW_cont) hτ_st (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top)
      have hWsh_cont (ω : Ω₀) : Continuous (Wsh · ω) :=
        ((hW_cont ω).comp (continuous_id.add continuous_const)).sub continuous_const
      have hWsh_meas (u : ℝ≥0) : Measurable (Wsh u) := (hW_meas (u + t₁)).sub (hW_meas t₁)
      let A₁ : Set Ω₀ := {ω | ∀ s ∈ Icc (0 : ℝ≥0) t₁, 0 < x + W s ω}
      have hA₁_mem : MeasurableSet[Filtration.natural W hms t₁] A₁ := by
        have hst := isStoppingTime_levelPassageTime
          (fun s ↦ ((Filtration.stronglyAdapted_natural hms s).measurable).neg)
          (fun ω ↦ (hW_cont ω).neg) x
        have hcompl :
            A₁ = {ω | levelPassageTime (fun s ω ↦ -W s ω) x ω ≤ (t₁ : WithTop ℝ≥0)}ᶜ := by
          dsimp only [A₁]; rw [survive_eq_lt_levelPassageTime hW_cont x t₁]
          ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_le]
        rw [hcompl]; exact (hst t₁).compl
      let t' : Fin (m + 1) → ℝ≥0 := fun j ↦ t j.succ - t₁
      have ht'0 : t' 0 = 0 := by simp [t', t₁]
      have ht'_strict : StrictMono t' := fun a b hab ↦ by
        have h1 : t₁ ≤ t a.succ := ht.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le a))
        have hlt : t a.succ < t b.succ := ht (Fin.succ_lt_succ_iff.mpr hab)
        have hltR : (t a.succ : ℝ) < (t b.succ : ℝ) := NNReal.coe_lt_coe.mpr hlt
        exact NNReal.coe_lt_coe.mp
          (by rw [NNReal.coe_sub h1, NNReal.coe_sub (h1.trans hlt.le)]; linarith)
      let T' : ℝ≥0 := t' (Fin.last m) + 1
      have hT'_pos : (0 : ℝ≥0) < T' := by positivity
      have hT'R : (0 : ℝ) < (T' : ℝ) := NNReal.coe_pos.mpr hT'_pos
      let Wsc : ℝ≥0 → Ω₀ → ℝ := fun u ω ↦ (√(T' : ℝ))⁻¹ * Wsh (T' * u) ω
      have hWsc_cont (ω : Ω₀) : Continuous (Wsc · ω) :=
        continuous_const.mul ((hWsh_cont ω).comp (continuous_const.mul continuous_id))
      let U : Ω₀ → C(unitInterval, ℝ) := unitIntervalRestrict Wsc hWsc_cont
      have hU_meas : Measurable U := measurable_unitIntervalRestrict hWsc_cont
        (fun u ↦ measurable_const.mul (hWsh_meas (T' * u)))
      have hU_law : HasLaw U stdWienerMeasure P₀ := hasLaw_unitIntervalRestrict_stdWienerMeasure
        (hWsh_bm.toIsPreBrownianReal.smul hT'_pos.ne') hWsc_cont
      let X₁ : Ω₀ → ℝ := fun ω ↦ x + W t₁ ω
      have hpair_Ft1 : Measurable[Filtration.natural W hms t₁]
          (fun ω ↦ (A₁.indicator (1 : Ω₀ → ℝ≥0∞) ω, X₁ ω)) :=
        (measurable_const.indicator hA₁_mem).prodMk
          (measurable_const.add (Filtration.stronglyAdapted_natural hms t₁).measurable)
      have hind_XU : IndepFun (fun ω ↦ (A₁.indicator (1 : Ω₀ → ℝ≥0∞) ω, X₁ ω)) U P₀ := by
        have hsm := hW_filt.indep_shiftedBrownian_stoppedMeasurableSpace hW_cont hτ_st
          (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top)
        rw [IsStoppingTime.measurableSpace_const] at hsm
        exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right hsm hpair_Ft1.comap_le)
          (comap_unitIntervalRestrict_scaled_le hWsc_cont)).symm
      let toI : ℝ≥0 → unitInterval := fun u ↦ Set.projIcc 0 1 zero_le_one ((u : ℝ) / (T' : ℝ))
      have hUval (ω : Ω₀) (u : ℝ≥0) (hu : u ≤ t' (Fin.last m)) :
          √(T' : ℝ) * U ω (toI u) = Wsh u ω := by
        let sNN : ℝ≥0 := ⟨(toI u : ℝ), unitInterval.nonneg (toI u)⟩
        have hmul : T' * sNN = u := NNReal.coe_injective <| by
          have hle1 : (u : ℝ) / (T' : ℝ) ≤ 1 := (div_le_one hT'R).mpr
            (by dsimp [T']; linarith [NNReal.coe_le_coe.mpr hu])
          have hproj : (toI u : ℝ) = (u : ℝ) / (T' : ℝ) := congrArg Subtype.val
            (Set.projIcc_of_mem zero_le_one ⟨div_nonneg u.coe_nonneg hT'R.le, hle1⟩)
          change (T' : ℝ) * (toI u : ℝ) = (u : ℝ); rw [hproj]; field_simp [hT'R.ne']
        rw [unitIntervalRestrict_apply Wsc hWsc_cont ω (toI u)]; dsimp only [Wsc]
        rw [hmul, ← mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr hT'R).ne', one_mul]
      let Φ : ℝ → C(unitInterval, ℝ) → ℝ≥0∞ := fun y γ ↦
        {γ' : C(unitInterval, ℝ) | ∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)),
            0 < y + √(T' : ℝ) * γ' (toI u)}.indicator
          (fun γ' ↦ f (Fin.cons y (fun j : Fin m ↦ y + √(T' : ℝ) * γ' (toI (t' j.succ))))) γ
      have hΦ_meas : Measurable (Function.uncurry Φ) := by
        let Sset : Set (ℝ × C(unitInterval, ℝ)) :=
          {p | ∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)), 0 < p.1 + √(T' : ℝ) * p.2 (toI u)}
        have hSset_open : IsOpen Sset := by
          rw [isOpen_iff_mem_nhds]; rintro ⟨y, γ⟩ hy
          obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr bot_le⟩
            (continuous_const.add (continuous_const.mul (γ.continuous.comp
              (continuous_projIcc.comp (NNReal.continuous_coe.div_const _))))).continuousOn
          let ε : ℝ := (y + √(T' : ℝ) * γ (toI u₀)) / (2 * (1 + √(T' : ℝ)))
          have hε : 0 < ε := div_pos (hy u₀ hu₀) (by positivity)
          rw [nhds_prod_eq]
          filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds y hε)
            (Metric.ball_mem_nhds γ hε)] with p ⟨hy', hγ'⟩ u hu
          have h1 : |p.1 - y| < ε := by simpa [Real.dist_eq] using hy'
          have h2 : |p.2 (toI u) - γ (toI u)| < ε :=
            lt_of_le_of_lt (by simpa [Real.dist_eq] using
              ContinuousMap.dist_apply_le_dist (toI u) (f := p.2) (g := γ)) hγ'
          have hlow : y + √(T' : ℝ) * γ (toI u₀) ≤ y + √(T' : ℝ) * γ (toI u) := hmin hu
          have hmul_ε : (1 + √(T' : ℝ)) * ε = (y + √(T' : ℝ) * γ (toI u₀)) / 2 := by
            dsimp [ε]; field_simp [show (1 + √(T' : ℝ)) ≠ 0 by positivity]
          have hdiff : |(p.1 + √(T' : ℝ) * p.2 (toI u)) - (y + √(T' : ℝ) * γ (toI u))| ≤
              |p.1 - y| + √(T' : ℝ) * |p.2 (toI u) - γ (toI u)| := by
            rw [show (p.1 + √(T' : ℝ) * p.2 (toI u)) - (y + √(T' : ℝ) * γ (toI u)) =
              (p.1 - y) + √(T' : ℝ) * (p.2 (toI u) - γ (toI u)) by ring]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)])
          have hlt : |p.1 - y| + √(T' : ℝ) * |p.2 (toI u) - γ (toI u)| <
              (1 + √(T' : ℝ)) * ε := by nlinarith [sqrt_nonneg (T' : ℝ)]
          linarith [(abs_lt.mp (lt_of_le_of_lt hdiff hlt)).1, hy u₀ hu₀]
        have hbase : Measurable (fun p : ℝ × C(unitInterval, ℝ) ↦
            f (Fin.cons p.1 (fun j : Fin m ↦ p.1 + √(T' : ℝ) * p.2 (toI (t' j.succ))))) :=
          hf.comp (measurable_pi_iff.mpr fun j ↦ Fin.cases measurable_fst (fun i ↦
            measurable_fst.add (measurable_const.mul
              ((ContinuousMap.measurable_eval (toI (t' i.succ))).comp measurable_snd))) j)
        rw [show Function.uncurry Φ = Sset.indicator (fun p ↦
            f (Fin.cons p.1 (fun j : Fin m ↦ p.1 + √(T' : ℝ) * p.2 (toI (t' j.succ))))) by
          ext ⟨y, γ⟩; dsimp only [Function.uncurry, Φ]
          by_cases h : (y, γ) ∈ Sset
          · rw [indicator_of_mem h, indicator_of_mem (show γ ∈ _ from h)]
          · rw [indicator_of_notMem h, indicator_of_notMem (show γ ∉ _ from h)]]
        exact hbase.indicator hSset_open.measurableSet
      have hpt (ω : Ω₀) :
          {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last (m + 1))), 0 < x + W s ω}.indicator
            (fun ω ↦ f (fun j : Fin (m + 1) ↦ x + W (t j.succ) ω)) ω =
          A₁.indicator (1 : Ω₀ → ℝ≥0∞) ω * Φ (X₁ ω) (U ω) := by
        have ht1_le : t₁ ≤ t (Fin.last (m + 1)) := ht.monotone (Fin.le_last 1)
        have htlast_eq : t' (Fin.last m) + t₁ = t (Fin.last (m + 1)) := tsub_add_cancel_of_le ht1_le
        have hsplit : (∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last (m + 1))), 0 < x + W s ω) ↔
            (ω ∈ A₁ ∧ ∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)),
              0 < X₁ ω + √(T' : ℝ) * U ω (toI u)) := by
          refine ⟨fun h ↦ ⟨fun s hs ↦ h s ⟨hs.1, hs.2.trans ht1_le⟩, fun u hu ↦ ?_⟩,
            fun ⟨h1, h2⟩ s hs ↦ ?_⟩
          · rw [hUval ω u hu.2]
            have := h (u + t₁) ⟨bot_le, (add_le_add_left hu.2 t₁).trans_eq htlast_eq⟩
            dsimp only [X₁, Wsh]; linarith
          · rcases le_or_gt s t₁ with hle | hgt
            · exact h1 s ⟨hs.1, hle⟩
            · have hu_le : s - t₁ ≤ t' (Fin.last m) :=
                tsub_le_iff_right.mpr (hs.2.trans_eq htlast_eq.symm)
              have := h2 (s - t₁) ⟨bot_le, hu_le⟩
              rw [hUval ω (s - t₁) hu_le] at this
              dsimp only [X₁, Wsh] at this; rw [tsub_add_cancel_of_le hgt.le] at this; linarith
        have hvec_eq : (fun j : Fin (m + 1) ↦ x + W (t j.succ) ω) =
            Fin.cons (X₁ ω) (fun j : Fin m ↦ X₁ ω + √(T' : ℝ) * U ω (toI (t' j.succ))) := by
          ext j; refine Fin.cases (by simp [X₁, t₁]) (fun i ↦ ?_) j
          simp only [Fin.cons_succ]; rw [hUval ω _ (ht'_strict.monotone (Fin.le_last _))]
          have h1 : t₁ ≤ t i.succ.succ := ht.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
          dsimp only [X₁, Wsh, t']; rw [tsub_add_cancel_of_le h1]; ring
        by_cases hA : ω ∈ A₁
        · by_cases hB' : ∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)),
              0 < X₁ ω + √(T' : ℝ) * U ω (toI u)
          · rw [indicator_of_mem (hsplit.mpr ⟨hA, hB'⟩), indicator_of_mem hA, Pi.one_apply,
              one_mul, hvec_eq]; dsimp only [Φ]; rw [indicator_of_mem hB']
          · rw [indicator_of_notMem (mt hsplit.mp (fun h ↦ hB' h.2)), indicator_of_mem hA,
              Pi.one_apply, one_mul]; dsimp only [Φ]; rw [indicator_of_notMem hB']
        · rw [indicator_of_notMem (mt hsplit.mp (fun h ↦ hA h.1)), indicator_of_notMem hA, zero_mul]
      simp_rw [hpt]
      have hpair_meas : Measurable (fun ω ↦ (A₁.indicator (1 : Ω₀ → ℝ≥0∞) ω, X₁ ω)) :=
        hpair_Ft1.mono ((Filtration.natural W hms).le t₁) le_rfl
      have hG_meas :
          Measurable (fun p : (ℝ≥0∞ × ℝ) × C(unitInterval, ℝ) ↦ p.1.1 * Φ p.1.2 p.2) :=
        (measurable_fst.comp measurable_fst).mul
          (hΦ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hstep1 : ∫⁻ ω, A₁.indicator (1 : Ω₀ → ℝ≥0∞) ω * Φ (X₁ ω) (U ω) ∂P₀ =
          ∫⁻ ω, A₁.indicator (1 : Ω₀ → ℝ≥0∞) ω * (∫⁻ γ, Φ (X₁ ω) γ ∂stdWienerMeasure) ∂P₀ := by
        rw [← lintegral_map hG_meas (hpair_meas.prodMk hU_meas),
          hind_XU.map_prod_eq_prod_map_map hpair_meas.aemeasurable hU_meas.aemeasurable,
          hU_law.map_eq, lintegral_prod _ hG_meas.aemeasurable]
        simp_rw [show ∀ ab : ℝ≥0∞ × ℝ, ∫⁻ γ, ab.1 * Φ ab.2 γ ∂stdWienerMeasure =
          ab.1 * ∫⁻ γ, Φ ab.2 γ ∂stdWienerMeasure from fun ab ↦
          lintegral_const_mul _ (hΦ_meas.comp (measurable_const.prodMk measurable_id))]
        exact lintegral_map (measurable_fst.mul
          ((hΦ_meas.lintegral_prod_right').comp measurable_snd)) hpair_meas
      have hΦ_eval (y : ℝ) (hy : 0 < y) : ∫⁻ γ, Φ y γ ∂stdWienerMeasure =
          iteratedKernelLIntegral dirichletHalfLineKernel (fun j ↦ t j.succ) y
            (fun z ↦ f (Fin.cons y z)) := by
        have hΦy_meas : Measurable (Φ y) := hΦ_meas.comp (measurable_const.prodMk measurable_id)
        rw [← hU_law.map_eq, lintegral_map hΦy_meas hU_meas]
        simp_rw [show ∀ ω, Φ y (U ω) =
            {ω | ∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)), 0 < y + Wsh u ω}.indicator
              (fun ω ↦ f (Fin.cons y (fun j : Fin m ↦ y + Wsh (t' j.succ) ω))) ω from fun ω ↦ by
          have heq : (∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)), 0 < y + √(T' : ℝ) * U ω (toI u)) ↔
              (∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)), 0 < y + Wsh u ω) :=
            forall₂_congr fun u hu ↦ by rw [hUval ω u hu.2]
          dsimp only [Φ]
          by_cases h : ∀ u ∈ Icc (0 : ℝ≥0) (t' (Fin.last m)), 0 < y + Wsh u ω
          · rw [indicator_of_mem (heq.mpr h), indicator_of_mem h]
            congr 2; ext j; rw [hUval ω _ (ht'_strict.monotone (Fin.le_last _))]
          · rw [indicator_of_notMem (mt heq.mp h), indicator_of_notMem h]]
        have hfy : Measurable (fun z : Fin m → ℝ ↦ f (Fin.cons y z)) := hf.comp
          (measurable_pi_iff.mpr fun j ↦ Fin.cases measurable_const measurable_pi_apply j)
        rw [lintegral_killed_grid_clean hWsh_bm hWsh_cont (fun ω ↦ by simp [Wsh]) hWsh_meas
          hy ht'0 ht'_strict hfy]
        refine iteratedKernelLIntegral_congr_diff dirichletHalfLineKernel t' (fun j ↦ t j.succ)
          (fun j ↦ ?_) y _
        have h1 : t₁ ≤ t j.castSucc.succ := ht.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
        have h2 : t₁ ≤ t j.succ.succ := ht.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
        dsimp only [t']; rw [NNReal.coe_sub h2, NNReal.coe_sub h1]; ring
      have hX₁_meas : Measurable X₁ := measurable_const.add (hW_meas t₁)
      have hA₁_meas : MeasurableSet A₁ := ((Filtration.natural W hms).le t₁) A₁ hA₁_mem
      have hμ₁_eq : (P₀.restrict A₁).map X₁ = (volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun y ↦ ENNReal.ofReal (dirichletHalfLineKernel (t₁ : ℝ) x y)) :=
        Measure.ext fun S hS ↦ by
          rw [Measure.map_apply hX₁_meas hS, Measure.restrict_apply (hX₁_meas hS),
            inter_comm, withDensity_apply _ hS, Measure.restrict_restrict hS]
          exact hW.measure_killed_one_step hx ht1_pos hS
      let g : ℝ → ℝ≥0∞ := fun y ↦ ∫⁻ γ, Φ y γ ∂stdWienerMeasure
      have hg_meas : Measurable g := hΦ_meas.lintegral_prod_right'
      have hdir_meas :
          Measurable (fun y : ℝ ↦ ENNReal.ofReal (dirichletHalfLineKernel (t₁ : ℝ) x y)) := by
        simp_rw [dirichletHalfLineKernel_def]
        exact ENNReal.measurable_ofReal.comp
          (((measurable_heatKernel1D _).comp (measurable_const.sub measurable_id)).sub
            ((measurable_heatKernel1D _).comp (measurable_const.add measurable_id)))
      rw [hstep1, show ∫⁻ ω, A₁.indicator (1 : Ω₀ → ℝ≥0∞) ω * g (X₁ ω) ∂P₀ =
          ∫⁻ ω in A₁, g (X₁ ω) ∂P₀ by
            rw [← lintegral_indicator hA₁_meas]
            exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ A₁ <;> simp [h],
        ← lintegral_map hg_meas hX₁_meas, hμ₁_eq,
        lintegral_withDensity_eq_lintegral_mul _ hdir_meas hg_meas]
      simp only [iteratedKernelLIntegral_succ, ht0, NNReal.coe_zero, sub_zero]
      exact setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        simp only [Pi.mul_apply, g, hΦ_eval y hy, t₁]

/-- **Finite-dimensional killed transition law of 1D Brownian motion**: for any standard 1D Brownian
motion `B`, starting point `x > 0`, strictly increasing grid `0 = t 0 < t 1 < ... < t m`, and
measurable `f : (Fin m → ℝ) → ℝ≥0∞`,
`∫⁻ ω, {∀ s ∈ [0, t m], 0 < x + B s ω}.indicator (fun ω ↦ f (fun j ↦ x + B (t j.succ) ω)) ω ∂P
  = iteratedKernelLIntegral dirichletHalfLineKernel t x f`. -/
theorem IsBrownianReal.lintegral_killed_grid (hB : IsBrownianReal B P)
    {x : ℝ} (hx : 0 < x) {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (ht0 : t 0 = 0) (ht : StrictMono t)
    {f : (Fin m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last m)), 0 < x + B s ω}.indicator
        (fun ω ↦ f (fun j : Fin m ↦ x + B (t j.succ) ω)) ω ∂P =
      iteratedKernelLIntegral dirichletHalfLineKernel t x f := by
  obtain ⟨W, hW_bm, hW_cont, hW_zero, hW_meas, hBW⟩ := exists_clean_brownian hB
  have hcongr : {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last m)), 0 < x + B s ω}.indicator
      (fun ω ↦ f (fun j : Fin m ↦ x + B (t j.succ) ω)) =ᵐ[P]
      {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last m)), 0 < x + W s ω}.indicator
      (fun ω ↦ f (fun j : Fin m ↦ x + W (t j.succ) ω)) := by
    filter_upwards [hBW] with ω hω
    have heq : (∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last m)), 0 < x + B s ω) ↔
        (∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last m)), 0 < x + W s ω) :=
      forall₂_congr fun s _ ↦ by rw [hω s]
    by_cases h : ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last m)), 0 < x + W s ω
    · rw [indicator_of_mem (heq.mpr h), indicator_of_mem h]; congr 1; ext j; rw [hω _]
    · rw [indicator_of_notMem (mt heq.mp h), indicator_of_notMem h]
  rw [lintegral_congr_ae hcongr]
  exact lintegral_killed_grid_clean hW_bm hW_cont hW_zero hW_meas hx ht0 ht hf

/-- **Telescoping kernel identity (Doob $h$-transform)**: for `m ≥ 1`, `x > 0`, and strictly
increasing grid `t : Fin (m + 2) → ℝ≥0`,
`iteratedKernelLIntegral dirichletHalfLineKernel t x f =
  ENNReal.ofReal x * iteratedKernelLIntegral bessel3DTransitionDensity t x
    (fun y ↦ f y / ENNReal.ofReal (y (Fin.last m)))`. -/
theorem iteratedKernelLIntegral_dirichlet_eq_bessel3D :
    ∀ {m : ℕ} {t : Fin (m + 2) → ℝ≥0} (_ : StrictMono t) {x : ℝ} (_ : 0 < x)
      {f : (Fin (m + 1) → ℝ) → ℝ≥0∞}, Measurable f →
      iteratedKernelLIntegral dirichletHalfLineKernel t x f =
        ENNReal.ofReal x *
          iteratedKernelLIntegral bessel3DTransitionDensity t x
            (fun y ↦ f y / ENNReal.ofReal (y (Fin.last m)))
  | 0, t, ht, x, hx, f, hf => by
      simp only [iteratedKernelLIntegral_succ, iteratedKernelLIntegral_zero, Fin.last_zero,
        Fin.cons_zero]
      have hdt : (0 : ℝ) < (t 1 : ℝ) - (t 0 : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht (Fin.mk_lt_mk.mpr Nat.zero_lt_one)))
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [bessel3DTransitionDensity_of_pos hdt hx hy, ENNReal.ofReal_mul (div_pos hy hx).le,
        ENNReal.ofReal_div_of_pos hx]
      have hxc : ENNReal.ofReal x * (ENNReal.ofReal y / ENNReal.ofReal x) = ENNReal.ofReal y := by
        rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
      have hyc : ENNReal.ofReal y * (f (Fin.cons y Fin.elim0) / ENNReal.ofReal y) =
          f (Fin.cons y Fin.elim0) := by
        rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hy).ne' ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (dirichletHalfLineKernel ((t 1 : ℝ) - (t 0 : ℝ)) x y) *
              f (Fin.cons y Fin.elim0)
          = ENNReal.ofReal (dirichletHalfLineKernel ((t 1 : ℝ) - (t 0 : ℝ)) x y) *
              (ENNReal.ofReal y * (f (Fin.cons y Fin.elim0) / ENNReal.ofReal y)) := by rw [hyc]
        _ = (ENNReal.ofReal x * (ENNReal.ofReal y / ENNReal.ofReal x)) *
              ENNReal.ofReal (dirichletHalfLineKernel ((t 1 : ℝ) - (t 0 : ℝ)) x y) *
              (f (Fin.cons y Fin.elim0) / ENNReal.ofReal y) := by rw [hxc]; ring
        _ = _ := by ring
  | m + 1, t, ht, x, hx, f, hf => by
      rw [iteratedKernelLIntegral_succ, iteratedKernelLIntegral_succ]
      have hdt : (0 : ℝ) < (t 1 : ℝ) - (t 0 : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht (Fin.mk_lt_mk.mpr Nat.zero_lt_one)))
      have ht_tail : StrictMono (fun j : Fin (m + 2) ↦ t j.succ) :=
        fun a b hab ↦ ht (Fin.succ_lt_succ_iff.mpr hab)
      have hcons_last (y : ℝ) (z : Fin (m + 1) → ℝ) :
          Fin.cons (α := fun _ ↦ ℝ) y z (Fin.last (m + 1)) = z (Fin.last m) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hfy : Measurable (fun z : Fin (m + 1) → ℝ ↦ f (Fin.cons y z)) :=
        hf.comp (measurable_pi_iff.mpr fun j ↦
          Fin.cases measurable_const (fun i ↦ measurable_pi_apply i) j)
      rw [iteratedKernelLIntegral_dirichlet_eq_bessel3D ht_tail hy hfy,
        bessel3DTransitionDensity_of_pos hdt hx hy, ENNReal.ofReal_mul (div_pos hy hx).le,
        ENNReal.ofReal_div_of_pos hx]
      simp_rw [hcons_last]
      have hxc : ENNReal.ofReal x * (ENNReal.ofReal y / ENNReal.ofReal x) = ENNReal.ofReal y := by
        rw [mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top]
      rw [← mul_assoc (ENNReal.ofReal x), ← mul_assoc (ENNReal.ofReal x), hxc]; ring

/-- **Finite-grid killed Brownian / 3D Bessel radial equivalence**: for any 1D standard Brownian
motion `B` under `P`, 3D independent pre-Brownian motion `W` under `P'`, `x > 0`, strictly
increasing grid `0 = t 0 < t 1 < ... < t (m + 1)`, and measurable `f : (Fin (m + 1) → ℝ) → ℝ≥0∞`,
`∫⁻ ω, {∀ s ∈ [0, t (last)], 0 < x + B s ω}.indicator (fun ω ↦ f (x + B (t j.succ) ω)) ∂P =
  ENNReal.ofReal x * ∫⁻ ω', f (bessel3D x W (t j.succ) ω') /
    ENNReal.ofReal (bessel3D x W (t (last)) ω') ∂P'`. -/
theorem lintegral_killed_grid_eq_bessel3D (hB : IsBrownianReal B P) (hW : IsIndepPreBrownian W P')
    {x : ℝ} (hx : 0 < x) {m : ℕ} {t : Fin (m + 2) → ℝ≥0} (ht0 : t 0 = 0) (ht : StrictMono t)
    {f : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) (t (Fin.last (m + 1))), 0 < x + B s ω}.indicator
        (fun ω ↦ f (fun j : Fin (m + 1) ↦ x + B (t j.succ) ω)) ω ∂P =
      ENNReal.ofReal x *
        ∫⁻ ω', f (fun j : Fin (m + 1) ↦ bessel3D x W (t j.succ) ω') /
          ENNReal.ofReal (bessel3D x W (t (Fin.last (m + 1))) ω') ∂P' := by
  rw [hB.lintegral_killed_grid hx ht0 ht hf,
    iteratedKernelLIntegral_dirichlet_eq_bessel3D ht hx hf]
  congr 1
  exact (hW.lintegral_bessel3D_grid hx.le ht0 ht
    (hf.div (ENNReal.measurable_ofReal.comp (measurable_pi_apply (Fin.last m))))).symm

/-- Shared measurability helper for the path-space survival event `{∀ s ∈ [0, t], 0 < x + B s}`. -/
private lemma nullMeasurableSet_survive_path (hB : IsBrownianReal B P)
    (hB_cont : ∀ ω, Continuous (B · ω)) (x : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ x + B s.1 ω, continuous_const.add ((hB_cont ω).comp continuous_subtype_val)⟩
    AEMeasurable γB P ∧ NullMeasurableSet {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω} P := by
  intro γB
  have hγB_ae : AEMeasurable γB P := (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr
    fun s _ ↦ (hB.aemeasurable s.1).const_add x
  have hopen : IsOpen {γ : C(Icc (0 : ℝ≥0) t, ℝ) | ∀ s : Icc (0 : ℝ≥0) t, 0 < γ s} := by
    rw [isOpen_iff_mem_nhds]; intro γ hγ
    let _ : Nonempty (Icc (0 : ℝ≥0) t) := ⟨⟨0, bot_le, ht.le⟩⟩
    obtain ⟨s₀, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty γ.continuous.continuousOn
    filter_upwards [Metric.ball_mem_nhds γ (hγ s₀)] with γ' hγ' s
    have hdist := lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist s (f := γ') (g := γ)) hγ'
    rw [Real.dist_eq] at hdist; have hmin_s : γ s₀ ≤ γ s := hmin (mem_univ s)
    linarith [(abs_lt.mp hdist).1]
  refine ⟨hγB_ae, ?_⟩
  rw [show {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω} =
      γB ⁻¹' {γ | ∀ s : Icc (0 : ℝ≥0) t, 0 < γ s} by ext ω; simp [γB]]
  exact hγB_ae.nullMeasurable hopen.measurableSet

/-- Shared measurability helper for the 3D Bessel continuous path map `γR`. -/
private lemma aemeasurable_bessel3D_path (hW : IsIndepBrownian W P')
    (hW_cont : ∀ i ω', Continuous (W i · ω')) (x : ℝ) (t : ℝ≥0) :
    AEMeasurable (fun ω' ↦ (⟨fun s : Icc (0 : ℝ≥0) t ↦ bessel3D x W s.1 ω',
      (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩ :
      C(Icc (0 : ℝ≥0) t, ℝ))) P' :=
  (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun s _ ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (Finset.aemeasurable_sum Finset.univ fun i _ ↦
        (((hW.1.coord i).aemeasurable s.1).const_add _).pow_const 2)

/-- Equality of path-space measures on `C(Icc 0 t, ℝ)` underlying the killed-Brownian / 3D-Bessel
radial equivalence. -/
private lemma measure_killed_path_eq_bessel3D (hB : IsBrownianReal B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t) :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ x + B s.1 ω, continuous_const.add ((hB_cont ω).comp continuous_subtype_val)⟩
    let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
      ⟨fun s ↦ bessel3D x W s.1 ω',
        (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩
    (P.restrict {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}).map γB =
      (ENNReal.ofReal x •
        (P'.withDensity fun ω' ↦ (ENNReal.ofReal (bessel3D x W t ω'))⁻¹)).map γR := by
  intro γB γR
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨hγB_ae, hS_surv_nm⟩ := nullMeasurableSet_survive_path hB hB_cont x ht
  have hγR_ae := aemeasurable_bessel3D_path hW hW_cont x t
  let S_surv : Set Ω := {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}
  let wR : Ω' → ℝ≥0∞ := fun ω' ↦ (ENNReal.ofReal (bessel3D x W t ω'))⁻¹
  let _ : IsFiniteMeasure ((P.restrict S_surv).map γB) :=
    Measure.isFiniteMeasure_map (P.restrict S_surv) γB
  have hγR_w_ae : AEMeasurable γR (ENNReal.ofReal x • P'.withDensity wR) :=
    (hγR_ae.mono_ac (withDensity_absolutelyContinuous P' wR)).smul_measure _
  have hwR_ae : AEMeasurable wR P' := (ENNReal.measurable_ofReal.comp_aemeasurable
    (hW.toIsIndepPreBrownian.hasLaw_bessel3D hx.le ht).aemeasurable).inv
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]; intro I
  let J : Finset ℝ≥0 := insert 0 (insert t (I.image Subtype.val))
  have hJ0 : (0 : ℝ≥0) ∈ J := Finset.mem_insert_self _ _
  have hJt : t ∈ J := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hJcard : 2 ≤ J.card := by
    calc 2 = ({0, t} : Finset ℝ≥0).card := by rw [Finset.card_pair ht.ne]
      _ ≤ J.card := Finset.card_le_card fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
  set m : ℕ := J.card - 2
  have hcard_eq : J.card = m + 2 := by omega
  let s : Fin (m + 2) ↪o ℝ≥0 := J.orderEmbOfFin hcard_eq
  have hs0 : s 0 = 0 := le_antisymm (by
    obtain ⟨k, hk⟩ := Set.mem_range.mp (by rw [J.range_orderEmbOfFin hcard_eq]; exact hJ0)
    rw [← hk]; exact s.monotone (Fin.zero_le k)) bot_le
  have hslast : s (Fin.last (m + 1)) = t := le_antisymm (by
    have hm := J.orderEmbOfFin_mem hcard_eq (Fin.last (m + 1))
    simp only [J, Finset.mem_insert, Finset.mem_image] at hm
    rcases hm with h | h | ⟨u, _, hu⟩
    · rw [h]; exact ht.le
    · exact h.le
    · rw [← hu]; exact u.2.2) (by
    obtain ⟨k, hk⟩ := Set.mem_range.mp (by rw [J.range_orderEmbOfFin hcard_eq]; exact hJt)
    rw [← hk]; exact s.monotone (Fin.le_last k))
  have hidx (u : I) : ∃ k : Fin (m + 2), s k = u.1.1 := Set.mem_range.mp (by
    rw [J.range_orderEmbOfFin hcard_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ u.2)))
  have hidx_pos (u : I) (hu0 : u.1.1 ≠ 0) : 0 < (hidx u).choose.1 := by
    by_contra hle
    exact hu0 (by rw [← (hidx u).choose_spec,
      show (hidx u).choose = 0 from Fin.ext (by change (hidx u).choose.1 = 0; omega), hs0])
  let proj : (Fin (m + 1) → ℝ) → (I → ℝ) := fun y u ↦
    if h0 : u.1.1 = 0 then x
    else y ⟨(hidx u).choose.1 - 1, by have := hidx_pos u h0; have := (hidx u).choose.2; omega⟩
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun u ↦ by
    dsimp only [proj]; split_ifs <;> [exact measurable_const; exact measurable_pi_apply _]
  have hproj_eval (g : ℝ≥0 → ℝ) (hg0 : g 0 = x) :
      proj (fun j : Fin (m + 1) ↦ g (s j.succ)) = fun u : I ↦ g u.1.1 := by
    ext u; simp only [proj]; split_ifs with hu0
    · rw [hu0, hg0]
    · congr 1
      have hpos := hidx_pos u hu0
      have hfin : (⟨(hidx u).choose.1 - 1, by have := (hidx u).choose.2; omega⟩ :
          Fin (m + 1)).succ = (hidx u).choose := Fin.ext (by simp; omega)
      rw [hfin, (hidx u).choose_spec]
  refine Measure.ext fun A hA ↦ ?_
  have hgrid := lintegral_killed_grid_eq_bessel3D hB hW.toIsIndepPreBrownian hx hs0 s.strictMono
    (measurable_one.indicator (hproj_meas hA))
  rw [hslast] at hgrid
  have hLHS : (((P.restrict S_surv).map γB).map (ContinuousMap.evalFinset I)) A =
      ∫⁻ ω, S_surv.indicator (fun ω ↦ (proj ⁻¹' A).indicator 1
        (fun j : Fin (m + 1) ↦ x + B (s j.succ) ω)) ω ∂P := by
    have hev : Measurable (ContinuousMap.evalFinset I : C(Icc (0 : ℝ≥0) t, ℝ) → I → ℝ) :=
      ContinuousMap.measurable_evalFinset I
    have hnmB : NullMeasurableSet (γB ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A)) P :=
      hγB_ae.nullMeasurable (hev hA)
    rw [Measure.map_apply hev hA, Measure.map_apply_of_aemeasurable hγB_ae.restrict (hev hA),
      Measure.restrict_apply₀' hS_surv_nm, ← lintegral_indicator_one₀ (hnmB.inter hS_surv_nm)]
    refine lintegral_congr_ae (hB.eval_zero_ae_eq_zero.mono fun ω h0 ↦ ?_)
    have hproj_B : proj (fun j : Fin (m + 1) ↦ x + B (s j.succ) ω) =
        ContinuousMap.evalFinset I (γB ω) := by
      rw [ContinuousMap.evalFinset_def]
      exact hproj_eval (fun r ↦ x + B r ω) (by rw [h0, add_zero])
    by_cases h1 : ω ∈ S_surv
    · by_cases h2 : ContinuousMap.evalFinset I (γB ω) ∈ A
      · have h2' : (fun j : Fin (m + 1) ↦ x + B (s j.succ) ω) ∈ proj ⁻¹' A := by
          rw [mem_preimage, hproj_B]; exact h2
        have h21 : ω ∈ γB ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A) ∩ S_surv := ⟨h2, h1⟩
        rw [indicator_of_mem h21, indicator_of_mem h1, indicator_of_mem h2',
          Pi.one_apply, Pi.one_apply]
      · have h2' : (fun j : Fin (m + 1) ↦ x + B (s j.succ) ω) ∉ proj ⁻¹' A := by
          rw [mem_preimage, hproj_B]; exact h2
        have h21 : ω ∉ γB ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A) ∩ S_surv := fun h ↦ h2 h.1
        rw [indicator_of_notMem h21, indicator_of_mem h1, indicator_of_notMem h2']
    · have h21 : ω ∉ γB ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A) ∩ S_surv := fun h ↦ h1 h.2
      rw [indicator_of_notMem h21, indicator_of_notMem h1]
  have hRHS :
      (((ENNReal.ofReal x • P'.withDensity wR).map γR).map (ContinuousMap.evalFinset I)) A =
      ENNReal.ofReal x * ∫⁻ ω', (proj ⁻¹' A).indicator 1
        (fun j : Fin (m + 1) ↦ bessel3D x W (s j.succ) ω') /
        ENNReal.ofReal (bessel3D x W t ω') ∂P' := by
    have hnmR : NullMeasurableSet (γR ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A)) P' :=
      hγR_ae.nullMeasurable ((ContinuousMap.measurable_evalFinset I) hA)
    have hind_ae : AEMeasurable ((γR ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A)).indicator
        (1 : Ω' → ℝ≥0∞)) P' := aemeasurable_const.indicator₀ hnmR
    rw [Measure.map_apply (ContinuousMap.measurable_evalFinset I) hA,
      Measure.map_apply_of_aemeasurable hγR_w_ae ((ContinuousMap.measurable_evalFinset I) hA),
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← lintegral_indicator_one₀ (hnmR.mono_ac (withDensity_absolutelyContinuous P' wR)),
      lintegral_withDensity_eq_lintegral_mul₀ hwR_ae hind_ae]
    congr 1
    refine lintegral_congr_ae ((ae_all_iff.mpr fun i ↦ (hW.1.coord i).eval_zero_ae_eq_zero).mono
      fun ω' h0 ↦ ?_)
    have hR0 : bessel3D x W 0 ω' = x := by
      rw [bessel3D_apply, ← norm_euclideanDisplacedProcess,
        show euclideanDisplacedProcess (bessel3DOrigin x) W 0 ω' = bessel3DOrigin x by
          ext i; simp [euclideanDisplacedProcess_apply, h0 i], norm_bessel3DOrigin, abs_of_pos hx]
    have hproj_R : proj (fun j : Fin (m + 1) ↦ bessel3D x W (s j.succ) ω') =
        ContinuousMap.evalFinset I (γR ω') := by
      rw [ContinuousMap.evalFinset_def]; exact hproj_eval (fun r ↦ bessel3D x W r ω') hR0
    simp only [Pi.mul_apply, wR]
    by_cases h2 : ContinuousMap.evalFinset I (γR ω') ∈ A
    · have h2' : (fun j : Fin (m + 1) ↦ bessel3D x W (s j.succ) ω') ∈ proj ⁻¹' A := by
        rw [mem_preimage, hproj_R]; exact h2
      have h2m : ω' ∈ γR ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A) := h2
      rw [indicator_of_mem h2m, indicator_of_mem h2', Pi.one_apply, Pi.one_apply, mul_one,
        div_eq_mul_inv, one_mul]
    · have h2' : (fun j : Fin (m + 1) ↦ bessel3D x W (s j.succ) ω') ∉ proj ⁻¹' A := by
        rw [mem_preimage, hproj_R]; exact h2
      have h2m : ω' ∉ γR ⁻¹' (ContinuousMap.evalFinset I ⁻¹' A) := h2
      rw [indicator_of_notMem h2m, indicator_of_notMem h2', mul_zero, ENNReal.zero_div]
  rw [hLHS, hRHS]; exact hgrid

/-- **Path-space killed 1D Brownian / 3D Bessel radial equivalence**: for any 1D Brownian motion
`B` under `P` with everywhere continuous paths, 3D independent Brownian motion `W` under `P'`
with everywhere continuous paths, `x > 0`, `t > 0`, and any Borel measurable path functional
`F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ≥0∞`,
`∫⁻ ω, {∀ s ∈ [0, t], 0 < x + B s ω}.indicator (fun ω ↦ F (s ↦ x + B s ω)) ∂P =
  ENNReal.ofReal x * ∫⁻ ω', F (s ↦ bessel3D x W s ω') / ENNReal.ofReal (bessel3D x W t ω') ∂P'`. -/
theorem lintegral_killed_path_eq_bessel3D (hB : IsBrownianReal B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t)
    {F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ x + B s.1 ω, continuous_const.add ((hB_cont ω).comp continuous_subtype_val)⟩
    let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
      ⟨fun s ↦ bessel3D x W s.1 ω', (continuous_bessel3D fun i ↦ hW_cont i ω').comp
        continuous_subtype_val⟩
    ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}.indicator (fun ω ↦ F (γB ω)) ω ∂P =
      ENNReal.ofReal x *
        ∫⁻ ω', F (γR ω') / ENNReal.ofReal (bessel3D x W t ω') ∂P' := by
  intro γB γR
  obtain ⟨hγB_ae, hS_surv_nm⟩ := nullMeasurableSet_survive_path hB hB_cont x ht
  have hγR_ae := aemeasurable_bessel3D_path hW hW_cont x t
  let S_surv : Set Ω := {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}
  let wR : Ω' → ℝ≥0∞ := fun ω' ↦ (ENNReal.ofReal (bessel3D x W t ω'))⁻¹
  have hwR_ae : AEMeasurable wR P' := (ENNReal.measurable_ofReal.comp_aemeasurable
    (hW.toIsIndepPreBrownian.hasLaw_bessel3D hx.le ht).aemeasurable).inv
  have hγR_w_ae : AEMeasurable γR (ENNReal.ofReal x • P'.withDensity wR) :=
    (hγR_ae.mono_ac (withDensity_absolutelyContinuous P' wR)).smul_measure _
  have hμ_eq := measure_killed_path_eq_bessel3D hB hW hB_cont hW_cont hx ht
  have h1 : ∫⁻ γ, F γ ∂((P.restrict S_surv).map γB) =
      ∫⁻ ω, S_surv.indicator (fun ω ↦ F (γB ω)) ω ∂P := by
    rw [lintegral_map' hF.aemeasurable hγB_ae.restrict, lintegral_indicator₀ hS_surv_nm]
  have h2 : ∫⁻ γ, F γ ∂((ENNReal.ofReal x • P'.withDensity wR).map γR) =
      ENNReal.ofReal x * ∫⁻ ω', F (γR ω') / ENNReal.ofReal (bessel3D x W t ω') ∂P' := by
    have hFγR : AEMeasurable (fun ω' ↦ F (γR ω')) P' := hF.comp_aemeasurable hγR_ae
    rw [lintegral_map' hF.aemeasurable hγR_w_ae, lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [lintegral_withDensity_eq_lintegral_mul₀ hwR_ae hFγR]
    exact lintegral_congr fun ω' ↦ by simp only [Pi.mul_apply, wR]; rw [div_eq_mul_inv, mul_comm]
  rw [← h1, hμ_eq, h2]

/-- Integrability transfer from the 3D Bessel radial expectation to the killed 1D Brownian path
functional. -/
theorem integrable_killed_path_of_bessel3D (hB : IsBrownianReal B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t)
    {F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} (hF : Measurable F) (hF_nn : ∀ γ, 0 ≤ F γ)
    (hint : Integrable (fun ω' ↦
      F ⟨fun s ↦ bessel3D x W s.1 ω', (continuous_bessel3D fun i ↦ hW_cont i ω').comp
        continuous_subtype_val⟩ / bessel3D x W t ω') P') :
    Integrable ({ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}.indicator fun ω ↦
      F ⟨fun s ↦ x + B s.1 ω,
        continuous_const.add ((hB_cont ω).comp continuous_subtype_val)⟩) P := by
  let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
    ⟨fun s ↦ x + B s.1 ω, continuous_const.add ((hB_cont ω).comp continuous_subtype_val)⟩
  let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
    ⟨fun s ↦ bessel3D x W s.1 ω',
      (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩
  let S_surv : Set Ω := {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}
  obtain ⟨hγB_ae, hS_surv_nm⟩ := nullMeasurableSet_survive_path hB hB_cont x ht
  refine ⟨(hF.comp_aemeasurable hγB_ae).aestronglyMeasurable.indicator₀ hS_surv_nm, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ ω, ‖S_surv.indicator (fun ω ↦ F (γB ω)) ω‖ₑ ∂P) =
      ∫⁻ ω, S_surv.indicator (fun ω ↦ ENNReal.ofReal (F (γB ω))) ω ∂P from lintegral_congr fun ω ↦
        by by_cases hω : ω ∈ S_surv <;> simp [hω, Real.eNorm_eq_ofReal (hF_nn _)],
    lintegral_killed_path_eq_bessel3D hB hW hB_cont hW_cont hx ht
      (F := fun γ ↦ ENNReal.ofReal (F γ)) (ENNReal.measurable_ofReal.comp hF),
    show ∫⁻ ω', ENNReal.ofReal (F (γR ω')) / ENNReal.ofReal (bessel3D x W t ω') ∂P' =
      ∫⁻ ω', ‖F (γR ω') / bessel3D x W t ω'‖ₑ ∂P' from lintegral_congr_ae
        ((hW.toIsIndepPreBrownian.ae_pos_bessel3D hx.le ht).mono fun ω' hpos ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal (div_nonneg (hF_nn _) hpos.le),
            ENNReal.ofReal_div_of_pos hpos])]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.hasFiniteIntegral

/-- **Bochner-integral path-space killed 1D Brownian / 3D Bessel radial equivalence**: for any
nonnegative Borel measurable path functional `F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ` with
`F (bessel3D x W) / bessel3D x W t` integrable under `P'`,
`∫ ω, {∀ s ∈ [0, t], 0 < x + B s ω}.indicator (fun ω ↦ F (x + B · ω)) ∂P =
  x * ∫ ω', F (bessel3D x W · ω') / bessel3D x W t ω' ∂P'`. -/
theorem integral_killed_path_eq_bessel3D (hB : IsBrownianReal B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t)
    {F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} (hF : Measurable F) (hF_nn : ∀ γ, 0 ≤ F γ)
    (hint : Integrable (fun ω' ↦
      F ⟨fun s ↦ bessel3D x W s.1 ω', (continuous_bessel3D fun i ↦ hW_cont i ω').comp
        continuous_subtype_val⟩ / bessel3D x W t ω') P') :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ x + B s.1 ω, continuous_const.add ((hB_cont ω).comp continuous_subtype_val)⟩
    let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
      ⟨fun s ↦ bessel3D x W s.1 ω',
        (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩
    ∫ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}.indicator (fun ω ↦ F (γB ω)) ω ∂P =
      x * ∫ ω', F (γR ω') / bessel3D x W t ω' ∂P' := by
  intro γB γR
  let S_surv : Set Ω := {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}
  have hint_lhs := integrable_killed_path_of_bessel3D hB hW hB_cont hW_cont hx ht hF hF_nn hint
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ hF_nn _) ω)
      hint_lhs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω' ↦ div_nonneg (hF_nn _) (bessel3D_nonneg x W t ω'))
      hint.aestronglyMeasurable,
    show ∫⁻ ω, ENNReal.ofReal (S_surv.indicator (fun ω ↦ F (γB ω)) ω) ∂P =
      ∫⁻ ω, S_surv.indicator (fun ω ↦ ENNReal.ofReal (F (γB ω))) ω ∂P from
        lintegral_congr fun ω ↦ by by_cases hω : ω ∈ S_surv <;> simp [hω],
    lintegral_killed_path_eq_bessel3D hB hW hB_cont hW_cont hx ht
      (F := fun γ ↦ ENNReal.ofReal (F γ)) (ENNReal.measurable_ofReal.comp hF),
    lintegral_congr_ae ((hW.toIsIndepPreBrownian.ae_pos_bessel3D hx.le ht).mono fun ω' hpos ↦
      (ENNReal.ofReal_div_of_pos hpos).symm),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le]

end KilledBrownianEquivalence

/-! ### 2. Exponential-Area Boundary Limits, Uniform Convergence, and Radial Identity -/

section ExponentialAreaLimits

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- Continuity of the pathwise time integral `γ ↦ ∫ s in (0 : ℝ)..(t : ℝ), γ (projIcc 0 t s)`. -/
private lemma continuous_pathTimeIntegral (t : ℝ≥0) :
    Continuous (fun γ : C(Icc (0 : ℝ≥0) t, ℝ) ↦
      ∫ s in (0 : ℝ)..(t : ℝ), γ (Set.projIcc (0 : ℝ≥0) t bot_le s.toNNReal)) := by
  rw [Metric.continuous_iff]; intro γ ε hε
  refine ⟨ε / ((t : ℝ) + 1), div_pos hε (by positivity), fun γ' hγ' ↦ ?_⟩
  have hcont (η : C(Icc (0 : ℝ≥0) t, ℝ)) :
      Continuous (fun s : ℝ ↦ η (Set.projIcc (0 : ℝ≥0) t bot_le s.toNNReal)) :=
    η.continuous.comp (continuous_projIcc.comp continuous_real_toNNReal)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    ((hcont γ').intervalIntegrable _ _) ((hcont γ).intervalIntegrable _ _)]
  have hle : |∫ s in (0 : ℝ)..(t : ℝ),
        (γ' (Set.projIcc (0 : ℝ≥0) t bot_le s.toNNReal) -
          γ (Set.projIcc (0 : ℝ≥0) t bot_le s.toNNReal))| ≤ dist γ' γ * |(t : ℝ) - 0| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (C := dist γ' γ) fun s _ ↦ by
      simpa only [Real.norm_eq_abs, ← Real.dist_eq] using ContinuousMap.dist_apply_le_dist
        (Set.projIcc (0 : ℝ≥0) t bot_le s.toNNReal) (f := γ') (g := γ)
  rw [sub_zero, abs_of_nonneg t.coe_nonneg] at hle
  have h1 : dist γ' γ * (t : ℝ) < (ε / ((t : ℝ) + 1)) * ((t : ℝ) + 1) := by
    have hpos : 0 ≤ dist γ' γ := dist_nonneg; nlinarith [t.coe_nonneg]
  rw [div_mul_cancel₀ _ (by positivity : (t : ℝ) + 1 ≠ 0)] at h1
  exact lt_of_le_of_lt hle h1

/-- Almost-everywhere measurability of the Bessel time integral
`ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω`. -/
private lemma aemeasurable_integral_bessel3D (hW : IsIndepBrownian W P) (x : ℝ) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) P := by
  classical
  have hcont_ae : ∀ᵐ ω ∂P, ∀ i : Fin 3, Continuous (W i · ω) :=
    ae_all_iff.mpr fun i ↦ hW.ae_continuous i
  let N : Set Ω := toMeasurable P {ω | ¬ ∀ i : Fin 3, Continuous (W i · ω)}
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N :=
    compl_mem_ae_iff.mpr ((measure_toMeasurable _).trans (ae_iff.mp hcont_ae))
  let γR : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
    if hω : ω ∈ N then ContinuousMap.const _ 0
    else ⟨fun s ↦ bessel3D x W s.1 ω,
      (continuous_bessel3D (by by_contra h; exact hω (subset_toMeasurable P _ h))).comp
        continuous_subtype_val⟩
  have hγR_ae : AEMeasurable γR P :=
    (ContinuousMap.aemeasurable_iff_eval_of_dense dense_univ).mpr fun s _ ↦
      (Real.continuous_sqrt.measurable.comp_aemeasurable
        (Finset.aemeasurable_sum Finset.univ fun i _ ↦
          (((hW.1.coord i).aemeasurable s.1).const_add (bessel3DOrigin x i)).pow_const 2)).congr
        (hN_ae.mono fun ω hω ↦ by simp [γR, hω, bessel3D_apply])
  refine ((continuous_pathTimeIntegral t).measurable.comp_aemeasurable hγR_ae).congr ?_
  filter_upwards [hN_ae] with ω hω
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  simp only [γR, dite_eq_right hω, ContinuousMap.coe_mk]
  rw [Set.projIcc_of_mem (a := (0 : ℝ≥0)) bot_le ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩]

/-- Pathwise Lipschitz bound on the Bessel time integral:
`|∫_0^t R^x_s ds - ∫_0^t R^0_s ds| ≤ t * |x|` whenever all three coordinates are continuous. -/
private lemma abs_integral_bessel3D_sub_zero_le {x : ℝ} {t : ℝ≥0} {ω : Ω}
    (hW_cont : ∀ i : Fin 3, Continuous (W i · ω)) :
    |(∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) -
        (∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω)| ≤
      (t : ℝ) * |x| := by
  have hc (y : ℝ) : Continuous (fun s : ℝ ↦ bessel3D y W s.toNNReal ω) :=
    (continuous_bessel3D hW_cont).comp continuous_real_toNNReal
  rw [← intervalIntegral.integral_sub
    ((hc x).intervalIntegrable _ _) ((hc 0).intervalIntegrable _ _)]
  have h : |∫ s in (0 : ℝ)..(t : ℝ),
        (bessel3D x W s.toNNReal ω - bessel3D 0 W s.toNNReal ω)| ≤ |x| * |(t : ℝ) - 0| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (C := |x|) fun s _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_bessel3D_sub_zero_le x W s.toNNReal ω
  rwa [sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] at h

/-- Pointwise convergence `bessel3D x W t ω → bessel3D 0 W t ω` as `x → 0` in `𝓝[≥] 0`. -/
private lemma tendsto_bessel3D_nhdsGE_zero (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun x ↦ bessel3D x W t ω) (𝓝[≥] 0) (𝓝 (bessel3D 0 W t ω)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with x hx
  have hx' : |x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_bessel3D_sub_zero_le x W t ω) hx'

/-- **Boundary limit as `x ↓ 0` for exponential-area 3D Bessel functionals with terminal factor
`h`**: for `hW : IsIndepBrownian W P`, `t > 0`, `c : ℝ`, and any measurable `h : ℝ → ℝ` bounded
by `B` (`∀ y, |h y| ≤ B`) and continuous on `(0, ∞)`,
`∫ ω, exp (c * R^x_t - ∫_0^t R^x_s ds) * h (R^x_t) / R^x_t ∂P` converges as `x → 0` in `𝓝[≥] 0`
to the corresponding expectation at `x = 0`. -/
theorem IsIndepBrownian.tendsto_integral_exp_area_mul_div_bessel3D (hW : IsIndepBrownian W P)
    {t : ℝ≥0} (ht : 0 < t) (c : ℝ) {B : ℝ} (hB : 0 ≤ B) {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_bd : ∀ y, |h y| ≤ B) (hh_cont : ContinuousOn h (Ioi 0)) :
    Tendsto (fun x ↦ ∫ ω,
        exp (c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) *
          h (bessel3D x W t ω) / bessel3D x W t ω ∂P) (𝓝[≥] 0)
      (𝓝 (∫ ω,
        exp (c * bessel3D 0 W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω) *
          h (bessel3D 0 W t ω) / bessel3D 0 W t ω ∂P)) := by
  let F : ℝ → Ω → ℝ := fun x ω ↦
    exp (c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) *
      h (bessel3D x W t ω)
  refine hW.toIsIndepPreBrownian.tendsto_integral_div_bessel3D ht zero_lt_one hB (abs_nonneg c)
    (F := F) (fun x hx ↦ ?_) (fun x _ ↦ ?_) ?_
  · have hR_ae := (hW.toIsIndepPreBrownian.hasLaw_bessel3D hx.1 ht).aemeasurable
    exact ((Real.measurable_exp.comp_aemeasurable ((hR_ae.const_mul c).sub
      (aemeasurable_integral_bessel3D hW x t))).mul
      (hh_meas.comp_aemeasurable hR_ae)).aestronglyMeasurable
  · refine Eventually.of_forall fun ω ↦ ?_
    dsimp only [F]; rw [abs_mul, abs_of_pos (exp_pos _)]
    have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ bessel3D_nonneg x W s.toNNReal ω
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) (bessel3D_nonneg x W t ω)
    calc exp (c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) *
          |h (bessel3D x W t ω)|
        ≤ exp (|c| * bessel3D x W t ω) * B :=
          mul_le_mul (exp_le_exp.mpr (by linarith)) (hh_bd _) (abs_nonneg _) (exp_pos _).le
      _ = B * exp (|c| * bessel3D x W t ω) := mul_comm _ _
  · filter_upwards [ae_all_iff.mpr fun i ↦ hW.ae_continuous i,
      hW.toIsIndepPreBrownian.ae_pos_bessel3D le_rfl ht] with ω hW_cont hR0
    have hR_lim := tendsto_bessel3D_nhdsGE_zero W t ω
    have hA_lim : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) (𝓝[≥] 0)
        (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by positivity : (0 : ℝ) < (t : ℝ) + 1)))]
        with x hx
      have hx' : |x| < ε / ((t : ℝ) + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      rw [Real.dist_eq]
      have h2 : (t : ℝ) * |x| < ((t : ℝ) + 1) * (ε / ((t : ℝ) + 1)) := by
        nlinarith [abs_nonneg x, t.coe_nonneg]
      rw [mul_div_cancel₀ _ (by positivity : (t : ℝ) + 1 ≠ 0)] at h2
      exact lt_of_le_of_lt (abs_integral_bessel3D_sub_zero_le hW_cont) h2
    exact (Real.continuous_exp.continuousAt.tendsto.comp ((hR_lim.const_mul c).sub hA_lim)).mul
      ((hh_cont.continuousAt (Ioi_mem_nhds hR0)).tendsto.comp hR_lim)

/-- Mean-value exponential Lipschitz bound: `|exp u - exp v| ≤ |u - v| * (exp u + exp v)`. -/
private lemma abs_exp_sub_exp_le (u v : ℝ) : |exp u - exp v| ≤ |u - v| * (exp u + exp v) := by
  have h1 (a b : ℝ) (hab : a ≤ b) : exp b - exp a ≤ (b - a) * exp b := by
    have h := add_one_le_exp (a - b)
    have h2 : exp a = exp b * exp (a - b) := by rw [← exp_add]; congr 1; ring
    calc exp b - exp a = exp b * (1 - exp (a - b)) := by rw [h2]; ring
      _ ≤ exp b * (b - a) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = (b - a) * exp b := mul_comm _ _
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr huv)),
      abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact (h1 u v huv).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos u).le) (sub_nonneg.mpr huv))
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact (h1 v u hvu).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos v).le) (sub_nonneg.mpr hvu))

/-- **Compact-uniform boundary convergence as `x ↓ 0` in the linear endpoint coefficient `c`**:
for `hW : IsIndepBrownian W P`, `t > 0`, and any `M ≥ 0`,
`fun x c ↦ ∫ ω, exp (c * R^x_t - ∫_0^t R^x_s ds) / R^x_t ∂P` converges uniformly on `c ∈ [-M, M]`
to its `x = 0` limit as `x → 0` in `𝓝[≥] 0`. -/
theorem IsIndepBrownian.tendstoUniformlyOn_integral_exp_area_div_bessel3D
    (hW : IsIndepBrownian W P) {t : ℝ≥0} (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn
      (fun x c ↦ ∫ ω,
        exp (c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) /
          bessel3D x W t ω ∂P)
      (fun c ↦ ∫ ω,
        exp (c * bessel3D 0 W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω) /
          bessel3D 0 W t ω ∂P)
      (𝓝[≥] 0) (Icc (-M) M) := by
  have := hW.toIsIndepPreBrownian.isProbabilityMeasure
  let f : ℝ → ℝ → Ω → ℝ := fun x c ω ↦
    exp (c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) /
      bessel3D x W t ω
  let B_dom : ℝ → Ω → ℝ := fun x ω ↦
    exp (M * bessel3D x W t ω) / bessel3D x W t ω +
      exp (M * bessel3D 0 W t ω) / bessel3D 0 W t ω
  let E_dom : ℝ → Ω → ℝ := fun x ω ↦
    (M + (t : ℝ)) * |x| * (exp (M * bessel3D x W t ω) + exp (M * bessel3D 0 W t ω)) /
        bessel3D x W t ω +
      |x| * exp (M * bessel3D 0 W t ω) / (bessel3D x W t ω * bessel3D 0 W t ω)
  let D : ℝ → Ω → ℝ := fun x ω ↦ min (E_dom x ω) (B_dom x ω)
  have hIcc_mem : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
  have hf_int (x : ℝ) (hx : 0 ≤ x) (c : ℝ) : Integrable (f x c) P := by
    have hR_ae := (hW.toIsIndepPreBrownian.hasLaw_bessel3D hx ht).aemeasurable
    refine (hW.toIsIndepPreBrownian.integrable_exp_div_bessel3D hx ht |c|).mono'
      ((Real.measurable_exp.comp_aemeasurable
        ((hR_ae.const_mul c).sub (aemeasurable_integral_bessel3D hW x t))).div
        hR_ae).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (exp_pos _), abs_of_nonneg (bessel3D_nonneg _ _ _ _)]
    have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ bessel3D_nonneg x W s.toNNReal ω
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) (bessel3D_nonneg x W t ω)
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (bessel3D_nonneg _ _ _ _)
  have hD_nn (x : ℝ) (ω : Ω) : 0 ≤ D x ω := by
    dsimp only [D, E_dom, B_dom]
    have h1 := bessel3D_nonneg x W t ω; have h0 := bessel3D_nonneg 0 W t ω
    exact le_min (add_nonneg (div_nonneg (by positivity) h1)
        (div_nonneg (by positivity) (mul_nonneg h1 h0)))
      (add_nonneg (div_nonneg (exp_pos _).le h1) (div_nonneg (exp_pos _).le h0))
  have hD_meas (x : ℝ) (hx : 0 ≤ x) : AEStronglyMeasurable (D x) P := by
    have hR_ae := (hW.toIsIndepPreBrownian.hasLaw_bessel3D hx ht).aemeasurable
    have h0_ae := (hW.toIsIndepPreBrownian.hasLaw_bessel3D le_rfl ht).aemeasurable
    have heR := Real.measurable_exp.comp_aemeasurable (hR_ae.const_mul M)
    have he0 := Real.measurable_exp.comp_aemeasurable (h0_ae.const_mul M)
    exact ((((heR.add he0).const_mul ((M + (t : ℝ)) * |x|)).div hR_ae).add
      ((he0.const_mul |x|).div (hR_ae.mul h0_ae))).aestronglyMeasurable.inf
      ((heR.div hR_ae).add (he0.div h0_ae)).aestronglyMeasurable
  set C₁ : ℝ :=
    (2 / ((t : ℝ) * √(2 * π * (t : ℝ)) * (3 - (3 / 2 + 3) / 2)) + 1) +
      exp (((3 / 2 : ℝ) * ((3 / 2 + 3) / 2) / ((3 / 2 + 3) / 2 - 3 / 2)) * M * 1) *
        ∫ y, exp (((3 / 2 : ℝ) * ((3 / 2 + 3) / 2) / ((3 / 2 + 3) / 2 - 3 / 2)) * M * y)
          ∂chiMeasure 3 √(t : ℝ)
  have hD_rpow (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Integrable (fun ω ↦ (D x ω) ^ (3 / 2 : ℝ)) P ∧ ∫ ω, (D x ω) ^ (3 / 2 : ℝ) ∂P ≤ 8 * C₁ := by
    have hdom_x := hW.toIsIndepPreBrownian.integrable_exp_div_bessel3D_rpow hx.1 ht M
      (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 3)
    have hdom_0 := hW.toIsIndepPreBrownian.integrable_exp_div_bessel3D_rpow le_rfl ht M
      (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 3)
    have hdom_sum := (hdom_x.add hdom_0).const_mul 4
    have hpt (ω : Ω) : (D x ω) ^ (3 / 2 : ℝ) ≤
        4 * ((exp (M * bessel3D x W t ω) / bessel3D x W t ω) ^ (3 / 2 : ℝ) +
          (exp (M * bessel3D 0 W t ω) / bessel3D 0 W t ω) ^ (3 / 2 : ℝ)) :=
      (Real.rpow_le_rpow (hD_nn x ω) (min_le_right _ _) (by positivity)).trans
        (add_rpow_three_halves_le (div_nonneg (exp_pos _).le (bessel3D_nonneg _ _ _ _))
          (div_nonneg (exp_pos _).le (bessel3D_nonneg _ _ _ _)))
    have hint_D : Integrable (fun ω ↦ (D x ω) ^ (3 / 2 : ℝ)) P :=
      hdom_sum.mono' ((hD_meas x hx.1).aemeasurable.pow_const (3 / 2 : ℝ)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hD_nn x ω) _)]; exact hpt ω)
    refine ⟨hint_D, ?_⟩
    have hle := integral_mono hint_D hdom_sum hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add hdom_x hdom_0] at hle
    have hbx := hW.toIsIndepPreBrownian.integral_exp_div_bessel3D_rpow_le hx.1 hx.2
      (abs_of_nonneg hM).le ht (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 3)
    have hb0 := hW.toIsIndepPreBrownian.integral_exp_div_bessel3D_rpow_le le_rfl zero_le_one
      (abs_of_nonneg hM).le ht (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 3)
    dsimp only [C₁] at *; linarith
  have hD_lim : ∀ᵐ ω ∂P, Tendsto (fun x ↦ D x ω) (𝓝[≥] 0) (𝓝 0) := by
    filter_upwards [hW.toIsIndepPreBrownian.ae_pos_bessel3D le_rfl ht] with ω hR0
    have hR_lim := tendsto_bessel3D_nhdsGE_zero W t ω
    have hE_lim : Tendsto (fun x ↦ E_dom x ω) (𝓝[≥] 0) (𝓝 0) := by
      have habs : Tendsto (fun x : ℝ ↦ |x|) (𝓝[≥] 0) (𝓝 0) := by
        simpa only [abs_zero] using
          (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have ht1 : Tendsto (fun x ↦ (M + (t : ℝ)) * |x| *
          (exp (M * bessel3D x W t ω) + exp (M * bessel3D 0 W t ω)) / bessel3D x W t ω)
          (𝓝[≥] 0) (𝓝 0) := by
        have h := Tendsto.div ((habs.const_mul (M + (t : ℝ))).mul
          ((Real.continuous_exp.continuousAt.tendsto.comp (hR_lim.const_mul M)).add
            (tendsto_const_nhds (x := exp (M * bessel3D 0 W t ω))))) hR_lim hR0.ne'
        rw [mul_zero, zero_mul, zero_div] at h; exact h.congr (fun _ ↦ rfl)
      have ht2 : Tendsto (fun x ↦ |x| * exp (M * bessel3D 0 W t ω) /
          (bessel3D x W t ω * bessel3D 0 W t ω)) (𝓝[≥] 0) (𝓝 0) := by
        have h := Tendsto.div (habs.mul (tendsto_const_nhds (x := exp (M * bessel3D 0 W t ω))))
          (hR_lim.mul (tendsto_const_nhds (x := bessel3D 0 W t ω))) (mul_pos hR0 hR0).ne'
        rw [zero_mul, zero_div] at h; exact h.congr (fun _ ↦ rfl)
      simpa only [add_zero] using ht1.add ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_lim
      (fun x ↦ hD_nn x ω) (fun x ↦ min_le_left _ _)
  have hD_int_lim : Tendsto (fun x ↦ ∫ ω, D x ω ∂P) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_integral_of_ae_tendsto_of_bound_rpow
      (Filter.eventually_of_mem hIcc_mem fun x hx ↦ hD_meas x hx.1)
      (Filter.eventually_of_mem hIcc_mem fun x _ ↦ Eventually.of_forall fun ω ↦ hD_nn x ω)
      (Filter.eventually_of_mem hIcc_mem fun x hx ↦ (hD_rpow x hx).1)
      (Filter.eventually_of_mem hIcc_mem fun x hx ↦ (hD_rpow x hx).2) hD_lim
  have hD_bound (x : ℝ) (hx : 0 ≤ x) (c : ℝ) (hc : c ∈ Icc (-M) M) :
      ∀ᵐ ω ∂P, |f x c ω - f 0 c ω| ≤ D x ω := by
    have hc_abs : |c| ≤ M := abs_le.mpr hc
    filter_upwards [ae_all_iff.mpr fun i ↦ hW.ae_continuous i,
      hW.toIsIndepPreBrownian.ae_pos_bessel3D hx ht,
      hW.toIsIndepPreBrownian.ae_pos_bessel3D le_rfl ht] with ω hW_cont hRx hR0
    have hAx_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ bessel3D_nonneg x W s.toNNReal ω
    have hA0_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ bessel3D_nonneg 0 W s.toNNReal ω
    set u : ℝ := c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω
    set v : ℝ := c * bessel3D 0 W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω
    have heu : exp u ≤ exp (M * bessel3D x W t ω) := exp_le_exp.mpr (by
      have h1 := mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc_abs) hRx.le; linarith)
    have hev : exp v ≤ exp (M * bessel3D 0 W t ω) := exp_le_exp.mpr (by
      have h1 := mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc_abs) hR0.le; linarith)
    refine le_min ?_ ?_
    · have huv : |u - v| ≤ (M + (t : ℝ)) * |x| := by
        rw [show u - v = c * (bessel3D x W t ω - bessel3D 0 W t ω) -
            ((∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) -
              (∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω)) by dsimp [u, v]; ring]
        calc |c * (bessel3D x W t ω - bessel3D 0 W t ω) - _|
            ≤ |c| * |bessel3D x W t ω - bessel3D 0 W t ω| +
                |(∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) -
                  (∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω)| := by
              rw [← abs_mul]; exact abs_sub _ _
          _ ≤ M * |x| + (t : ℝ) * |x| :=
              add_le_add (mul_le_mul hc_abs (abs_bessel3D_sub_zero_le x W t ω) (abs_nonneg _) hM)
                (abs_integral_bessel3D_sub_zero_le hW_cont)
          _ = (M + (t : ℝ)) * |x| := by ring
      rw [show f x c ω - f 0 c ω = (exp u - exp v) / bessel3D x W t ω +
          exp v * (bessel3D 0 W t ω - bessel3D x W t ω) / (bessel3D x W t ω * bessel3D 0 W t ω) by
            dsimp only [f, u, v]; field_simp [hRx.ne', hR0.ne']; ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div, abs_of_pos hRx]
        exact div_le_div_of_nonneg_right ((abs_exp_sub_exp_le u v).trans (mul_le_mul huv
          (add_le_add heu hev) (add_nonneg (exp_pos _).le (exp_pos _).le) (by positivity))) hRx.le
      · rw [abs_div, abs_mul, abs_of_pos (exp_pos v), abs_of_pos (mul_pos hRx hR0), abs_sub_comm]
        refine div_le_div_of_nonneg_right ?_ (mul_pos hRx hR0).le
        rw [mul_comm |x|]
        exact mul_le_mul hev (abs_bessel3D_sub_zero_le x W t ω) (abs_nonneg _) (exp_pos _).le
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · dsimp only [f]; rw [abs_div, abs_of_pos (exp_pos _), abs_of_pos hRx]
        exact div_le_div_of_nonneg_right heu hRx.le
      · dsimp only [f]; rw [abs_div, abs_of_pos (exp_pos _), abs_of_pos hR0]
        exact div_le_div_of_nonneg_right hev hR0.le
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hIcc_mem, Metric.tendsto_nhds.mp hD_int_lim ε hε] with x hx hDx c hc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (hD_nn x))] at hDx
  rw [Real.dist_eq, abs_sub_comm, ← integral_sub (hf_int x hx.1 c) (hf_int 0 le_rfl c)]
  have hD_int : Integrable (D x) P :=
    ((hW.toIsIndepPreBrownian.integrable_exp_div_bessel3D hx.1 ht M).add
      (hW.toIsIndepPreBrownian.integrable_exp_div_bessel3D le_rfl ht M)).mono' (hD_meas x hx.1)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hD_nn x ω)]; exact min_le_right _ _)
  exact lt_of_le_of_lt (abs_integral_le_integral_abs.trans
    (integral_mono_ae ((hf_int x hx.1 c).sub (hf_int 0 le_rfl c)).norm hD_int
      (hD_bound x hx.1 c hc))) hDx

/-- **Parameter continuity in `c`**: for `hW : IsIndepBrownian W P`, `x ≥ 0`, `t > 0`, and any
bounded measurable `h : ℝ → ℝ`, the map
`c ↦ ∫ ω, exp (c * R^x_t - ∫_0^t R^x_s ds) * h (R^x_t) / R^x_t ∂P` is continuous on `ℝ`. -/
theorem IsIndepBrownian.continuous_integral_exp_area_mul_div_bessel3D (hW : IsIndepBrownian W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) {B : ℝ} {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_bd : ∀ y, |h y| ≤ B) :
    Continuous (fun c : ℝ ↦ ∫ ω,
      exp (c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) *
        h (bessel3D x W t ω) / bessel3D x W t ω ∂P) := by
  rw [continuous_iff_continuousAt]; intro c₀
  have hR_ae := (hW.toIsIndepPreBrownian.hasLaw_bessel3D hx ht).aemeasurable
  have hA_ae := aemeasurable_integral_bessel3D hW x t
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun ω ↦ B * (exp ((|c₀| + 1) * bessel3D x W t ω) / bessel3D x W t ω))
    (Filter.Eventually.of_forall fun c ↦
      (((Real.measurable_exp.comp_aemeasurable ((hR_ae.const_mul c).sub hA_ae)).mul
        (hh_meas.comp_aemeasurable hR_ae)).div hR_ae).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds c₀ zero_lt_one) fun c hc ↦
      Eventually.of_forall fun ω ↦ ?_)
    ((hW.toIsIndepPreBrownian.integrable_exp_div_bessel3D hx ht (|c₀| + 1)).const_mul B)
    (Eventually.of_forall fun ω ↦ (((Real.continuous_exp.comp
      ((continuous_id.mul continuous_const).sub continuous_const)).mul
      continuous_const).div_const _).continuousAt)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (exp_pos _),
    abs_of_nonneg (bessel3D_nonneg _ _ _ _), ← mul_div_assoc]
  have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ bessel3D_nonneg x W s.toNNReal ω
  have hc_le : c ≤ |c₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2, le_abs_self c₀]
  refine div_le_div_of_nonneg_right ?_ (bessel3D_nonneg _ _ _ _)
  calc exp (c * bessel3D x W t ω - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω) *
        |h (bessel3D x W t ω)|
      ≤ exp ((|c₀| + 1) * bessel3D x W t ω) * B := mul_le_mul (exp_le_exp.mpr (by
          have h1 := mul_le_mul_of_nonneg_right hc_le (bessel3D_nonneg x W t ω); linarith))
          (hh_bd _) (abs_nonneg _) (exp_pos _).le
    _ = B * exp ((|c₀| + 1) * bessel3D x W t ω) := mul_comm _ _

/-- **Killed exponential-area radial identity**: for 1D Brownian motion `B` under `P` and 3D
independent Brownian motion `W'` under `P'` with everywhere continuous paths, `x > 0`, `t > 0`,
`c : ℝ`, and any bounded nonnegative measurable `h : ℝ → ℝ`,
`∫ ω, {∀ s ∈ [0, t], 0 < x + B s ω}.indicator
    (fun ω ↦ exp (c * (x + B t ω) - ∫_0^t (x + B s ω) ds) * h (x + B t ω)) ∂P =
  x * ∫ ω', exp (c * R^x_t - ∫_0^t R^x_s ds) * h (R^x_t) / R^x_t ∂P'`. -/
theorem integral_killed_exp_area_eq_bessel3D (hB : IsBrownianReal B P)
    {W' : Fin 3 → ℝ≥0 → Ω' → ℝ} (hW : IsIndepBrownian W' P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W' i · ω'))
    {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t) (c : ℝ)
    {B_h : ℝ} {h : ℝ → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ y, 0 ≤ h y)
    (hh_bd : ∀ y, h y ≤ B_h) :
    ∫ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}.indicator (fun ω ↦
        exp (c * (x + B t ω) - ∫ s in (0 : ℝ)..(t : ℝ), (x + B s.toNNReal ω)) *
          h (x + B t ω)) ω ∂P =
      x * ∫ ω',
        exp (c * bessel3D x W' t ω' - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W' s.toNNReal ω') *
          h (bessel3D x W' t ω') / bessel3D x W' t ω' ∂P' := by
  let tEnd : Icc (0 : ℝ≥0) t := ⟨t, bot_le, le_rfl⟩
  let F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ := fun γ ↦
    exp (c * γ tEnd - ∫ s in (0 : ℝ)..(t : ℝ), γ (Set.projIcc (0 : ℝ≥0) t bot_le s.toNNReal)) *
      h (γ tEnd)
  have hF_meas : Measurable F :=
    (Real.measurable_exp.comp (((ContinuousMap.measurable_eval tEnd).const_mul c).sub
      (continuous_pathTimeIntegral t).measurable)).mul
      (hh_meas.comp (ContinuousMap.measurable_eval tEnd))
  have hF_nn : ∀ γ, 0 ≤ F γ := fun γ ↦ mul_nonneg (exp_pos _).le (hh_nn _)
  have hF_eval (g : ℝ≥0 → ℝ) (hg : Continuous g) :
      F ⟨fun s ↦ g s.1, hg.comp continuous_subtype_val⟩ =
        exp (c * g t - ∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal) * h (g t) := by
    dsimp only [F, tEnd, ContinuousMap.coe_mk]; congr 2; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le t.coe_nonneg] at hs
    rw [Set.projIcc_of_mem (a := (0 : ℝ≥0)) bot_le ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩]
  have hint : Integrable (fun ω' ↦ F ⟨fun s ↦ bessel3D x W' s.1 ω',
      (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩ /
        bessel3D x W' t ω') P' := by
    refine ((hW.toIsIndepPreBrownian.integrable_exp_div_bessel3D hx.le ht |c|).const_mul
      (max B_h 0)).mono'
      ((hF_meas.comp_aemeasurable (aemeasurable_bessel3D_path hW hW_cont x t)).div
        (hW.toIsIndepPreBrownian.hasLaw_bessel3D hx.le ht).aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω' ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hF_nn _) (bessel3D_nonneg _ _ _ _)),
      hF_eval (fun s ↦ bessel3D x W' s ω') (continuous_bessel3D fun i ↦ hW_cont i ω'),
      ← mul_div_assoc]
    have hA_nn : 0 ≤ ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W' s.toNNReal ω' :=
      intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ bessel3D_nonneg x W' s.toNNReal ω'
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) (bessel3D_nonneg x W' t ω')
    refine div_le_div_of_nonneg_right ?_ (bessel3D_nonneg _ _ _ _)
    calc exp (c * bessel3D x W' t ω' - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W' s.toNNReal ω') *
          h (bessel3D x W' t ω')
        ≤ exp (|c| * bessel3D x W' t ω') * max B_h 0 := mul_le_mul (exp_le_exp.mpr (by linarith))
          ((hh_bd _).trans (le_max_left _ _)) (hh_nn _) (exp_pos _).le
      _ = max B_h 0 * exp (|c| * bessel3D x W' t ω') := mul_comm _ _
  have hmain := integral_killed_path_eq_bessel3D hB hW hB_cont hW_cont hx ht hF_meas hF_nn hint
  simpa only [hF_eval (fun s ↦ x + B s _) (continuous_const.add (hB_cont _)),
    hF_eval (fun s ↦ bessel3D x W' s _) (continuous_bessel3D fun i ↦ hW_cont i _)] using hmain

end ExponentialAreaLimits

/-! ### 3. Domain-Authentic Wiener-Space Witness -/

section Witness

/-- Domain-authentic `[Nontrivial]` Wiener-space witness realizing the killed 1D Brownian / 3D
Bessel radial equivalence and its compact-uniform `x ↓ 0` boundary limit on `stdWienerInfinitePi`
and `piGluedWienerMeasure (Fin 3)`. -/
theorem exists_gluedWiener_killedBessel_witness :
    ∃ (Ω₁ Ω₃ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₃)
      (_ : Nontrivial Ω₁) (_ : Nontrivial Ω₃)
      (P₁ : Measure Ω₁) (P₃ : Measure Ω₃)
      (B : ℝ≥0 → Ω₁ → ℝ) (W : Fin 3 → ℝ≥0 → Ω₃ → ℝ),
      IsBrownianReal B P₁ ∧ IsIndepBrownian W P₃ ∧
      (∀ ω, Continuous (B · ω)) ∧ (∀ i ω', Continuous (W i · ω')) ∧
      (∀ {x : ℝ}, 0 < x → ∀ {t : ℝ≥0}, 0 < t → ∀ (c : ℝ),
        ∫ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < x + B s ω}.indicator (fun ω ↦
            exp (c * (x + B t ω) - ∫ s in (0 : ℝ)..(t : ℝ), (x + B s.toNNReal ω))) ω ∂P₁ =
          x * ∫ ω',
            exp (c * bessel3D x W t ω' - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω') /
              bessel3D x W t ω' ∂P₃) ∧
      (∀ {t : ℝ≥0}, 0 < t → ∀ {M : ℝ}, 0 ≤ M →
        TendstoUniformlyOn
          (fun x c ↦ ∫ ω',
            exp (c * bessel3D x W t ω' - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D x W s.toNNReal ω') /
              bessel3D x W t ω' ∂P₃)
          (fun c ↦ ∫ ω',
            exp (c * bessel3D 0 W t ω' - ∫ s in (0 : ℝ)..(t : ℝ), bessel3D 0 W s.toNNReal ω') /
              bessel3D 0 W t ω' ∂P₃)
          (𝓝[≥] 0) (Icc (-M) M)) := by
  have : Nontrivial C(unitInterval, ℝ) :=
    ⟨⟨ContinuousMap.const _ 0, ContinuousMap.const _ 1, fun h ↦ by
      have := congrFun (congrArg DFunLike.coe h) ⟨0, le_rfl, zero_le_one⟩; norm_num at this⟩⟩
  have hW3 := isIndepBrownian_piGluedWienerProcess (Fin 3)
  refine ⟨ℕ → C(unitInterval, ℝ), Fin 3 → ℕ → C(unitInterval, ℝ), inferInstance, inferInstance,
    inferInstance, inferInstance, stdWienerInfinitePi, piGluedWienerMeasure (Fin 3),
    gluedWienerProcess, piGluedWienerProcess (Fin 3), isBrownianReal_gluedWienerProcess, hW3,
    continuous_gluedWienerProcess, fun i ω' ↦ continuous_gluedWienerProcess (ω' i), ?_,
    fun {_} ht {_} hM ↦ hW3.tendstoUniformlyOn_integral_exp_area_div_bessel3D ht hM⟩
  intro x hx t ht c
  simpa only [mul_one] using integral_killed_exp_area_eq_bessel3D
    isBrownianReal_gluedWienerProcess hW3 continuous_gluedWienerProcess
    (fun i ω' ↦ continuous_gluedWienerProcess (ω' i)) hx ht c
    (B_h := 1) (h := fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)

end Witness

end ProbabilityTheory
