module

public import PaperLib.Probability.ParabolicSPDE.StochCutEta
import PaperLib.Probability.ParabolicSPDE.StochTimeBounds
import PaperLib.Probability.ParabolicSPDE.BesselDuality
import PaperLib.Probability.SPDE.StochasticPairing

/-!
# Stochastic Time-Averaging Limit for Weak SPDE Solutions

This module completes the stochastic side of the weak-to-mild bridge by proving the cutoff-tail
bound and the main `L²(P)` approximation theorem `exists_weakTimeAvg_stoch_l2_close`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Topology TauCeti PaperLib.Probability
open scoped ENNReal NNReal Real Convolution InnerProductSpace Laplacian Gradient

section StochTimeAvgMain

variable {d : ℕ} {Ω : Type*}

private lemma term3_cutoff_tail_bound {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : @Measure Ω mΩ} {T t : ℝ≥0} (htT : t ≤ T) {p δ ε C_χ α_χ h : ℝ}
    (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    (r_idx m K : ℕ) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    (ha_sm : ∀ i k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m i)] (fun ω => a i ω k α))
    (ha_bdd : ∃ M_a : ℝ, ∀ i ω k α, |a i ω k α| ≤ M_a) :
    let E := EuclideanSpace ℝ (Fin d)
    let u := dyadicTimeGrid T m
    let N := 2 ^ m
    let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
    let I_tail : ℝ := ∫ z : E,
      (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ.indicator (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z
    let K₁_t : ℝ := 3 * C_χ * I_R * I_tail
    let K₂ : ℝ := 3 * C_χ * I_R
    ∫⁻ ω, ‖cylElemIntegral β u N K (fun i ω k => ∫ y : E,
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEta δ (χ r_idx) ψ (max ((t : ℝ) - (u i : ℝ)) 0 + ε) y) t ω -
        cylElemIntegral β u N K (fun i ω k => ∫ y : E,
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε) ⋆
              fun z => 2 * ψ z - Δ ψ z)) y) t ω‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (bdgConst 2) *
        (ENNReal.ofReal K₁_t *
          (ENNReal.ofReal ((T : ℝ) * K₁_t) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖spatialElemField u N K h S a s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                ∂volume ∂nnvolume ∂P) ^ (2 / p)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E u N I_R I_tail K₁_t K₂
  have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hIR_nn : 0 ≤ I_R := integral_nonneg fun _ => abs_nonneg _
  have hG_int : Integrable (fun z : E => Real.exp (-α_χ * ‖z‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq hχ.2.1
  have hR_int : Integrable (besselDualityKernel δ : E → ℝ) volume :=
    integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  obtain ⟨M₁, hM₁⟩ := hψ1.continuous.bounded_above_of_compact_support hcψ.laplacian
  have hM₀' : ∀ x : E, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  have hM₁' : ∀ x : E, |Δ ψ x| ≤ M₁ := fun x => by simpa [Real.norm_eq_abs] using hM₁ x
  let v (i : ℕ) : ℝ := max ((t : ℝ) - (u i : ℝ)) 0 + ε
  have hv_mem (i : ℕ) : v i ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) := by
    have hmax : max ((t : ℝ) - (u i : ℝ)) 0 ≤ (T : ℝ) :=
      max_le (by linarith [NNReal.coe_nonneg (u i)]) (NNReal.coe_nonneg T)
    exact ⟨by linarith [le_max_right ((t : ℝ) - (u i : ℝ)) 0], by linarith⟩
  have hv_pos (i : ℕ) : 0 < v i := lt_of_lt_of_le (half_pos hε) (hv_mem i).1
  have hconv_lin (i : ℕ) (z : E) :
      (heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w) z =
        2 * (heatKernel (v i) ⋆ ψ) z - (heatKernel (v i) ⋆ Δ ψ) z := by
    have hK := integrable_heatKernel (E := E) (hv_pos i)
    have hi1 : Integrable (fun y : E => heatKernel (v i) y * (2 * ψ (z - y))) volume :=
      (hK.norm.const_mul (2 * |M₀|)).mono'
        (hK.aestronglyMeasurable.mul
          ((continuous_const.mul hψ.continuous).comp (continuous_const.sub continuous_id)
            ).aestronglyMeasurable)
        (.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
          calc |heatKernel (v i) y| * (2 * |ψ (z - y)|)
              ≤ |heatKernel (v i) y| * (2 * |M₀|) := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ((hM₀' _).trans (le_abs_self M₀)) two_pos.le)
                (abs_nonneg _)
            _ = 2 * |M₀| * |heatKernel (v i) y| := by ring)
    have hi2 : Integrable (fun y : E => heatKernel (v i) y * Δ ψ (z - y)) volume :=
      (hK.norm.const_mul |M₁|).mono'
        (hK.aestronglyMeasurable.mul
          (hψ1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (.of_forall fun y => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |M₁|]
          exact mul_le_mul_of_nonneg_left ((hM₁' _).trans (le_abs_self M₁)) (abs_nonneg _))
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hsub : (fun y : E => heatKernel (v i) y * (2 * ψ (z - y) - Δ ψ (z - y))) =
        fun y : E => heatKernel (v i) y * (2 * ψ (z - y)) - heatKernel (v i) y * Δ ψ (z - y) :=
      funext fun y => mul_sub _ _ _
    rw [hsub, integral_sub hi1 hi2]
    congr 1
    have hmul : (fun y : E => heatKernel (v i) y * (2 * ψ (z - y))) =
        fun y : E => 2 * (heatKernel (v i) y * ψ (z - y)) := funext fun y => by ring
    rw [hmul, integral_const_mul]
  let diffTwo (i : ℕ) (z : E) : ℝ :=
    cutTwoSubLap (χ r_idx) ψ (v i) z - (heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w) z
  let diffEta (i : ℕ) : E → ℝ := besselDualityKernel δ ⋆ diffTwo i
  have hdiffTwo_bd (i : ℕ) (z : E) :
      |diffTwo i z| ≤ (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ.indicator
        (fun y => 3 * C_χ * Real.exp (-α_χ * ‖y‖ ^ 2)) z := by
    have htail := hχ.2.2.2 r_idx (v i) (hv_mem i)
    have h1 := htail.2.2.2.2.2.1 z
    have h2 := htail.2.2.2.2.2.2.1 z
    have hrew : diffTwo i z =
        2 * (χ r_idx z * (heatKernel (v i) ⋆ ψ) z - (heatKernel (v i) ⋆ ψ) z) -
        (Δ (fun y => χ r_idx y * (heatKernel (v i) ⋆ ψ) y) z - (heatKernel (v i) ⋆ Δ ψ) z) := by
      have hcp : cutPhi (χ r_idx) ψ (v i) = fun y => χ r_idx y * (heatKernel (v i) ⋆ ψ) y :=
        funext (cutPhi_def _ _ _)
      dsimp only [diffTwo]; rw [cutTwoSubLap_def, hcp, hconv_lin i z]; ring
    rw [hrew]
    by_cases hz : z ∈ (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ
    · simp only [Set.indicator_of_mem hz] at h1 h2 ⊢
      have htri := abs_sub (2 * (χ r_idx z * (heatKernel (v i) ⋆ ψ) z - (heatKernel (v i) ⋆ ψ) z))
        (Δ (fun y => χ r_idx y * (heatKernel (v i) ⋆ ψ) y) z - (heatKernel (v i) ⋆ Δ ψ) z)
      rw [abs_mul, abs_two] at htri; linarith
    · simp only [Set.indicator_of_notMem hz] at h1 h2 ⊢
      have hz1 : χ r_idx z * (heatKernel (v i) ⋆ ψ) z - (heatKernel (v i) ⋆ ψ) z = 0 :=
        abs_nonpos_iff.mp h1
      have hz2 :
          Δ (fun y => χ r_idx y * (heatKernel (v i) ⋆ ψ) y) z - (heatKernel (v i) ⋆ Δ ψ) z = 0 :=
        abs_nonpos_iff.mp h2
      rw [hz1, hz2]; simp
  have hdiffTwo_unif (i : ℕ) (z : E) : |diffTwo i z| ≤ 3 * C_χ := by
    refine (hdiffTwo_bd i z).trans ?_
    by_cases hz : z ∈ (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ
    · rw [Set.indicator_of_mem hz]
      have he : Real.exp (-α_χ * ‖z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])
      nlinarith [hχ.1]
    · rw [Set.indicator_of_notMem hz]; linarith [hχ.1]
  have hdiffTwo_cont (i : ℕ) : Continuous (diffTwo i) := by
    have hK := integrable_heatKernel (E := E) (hv_pos i)
    have h2 : Continuous (heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w) :=
      (hcψ.mul_left.sub hcψ.laplacian).continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        hK.locallyIntegrable ((continuous_const.mul hψ.continuous).sub hψ1.continuous)
    exact (continuous_cutTwoSubLap hχ r_idx (hv_mem i)).sub h2
  have hdiffTwo_int (i : ℕ) : Integrable (diffTwo i) volume :=
    (hG_int.const_mul (3 * C_χ)).mono' (hdiffTwo_cont i).aestronglyMeasurable
      (.of_forall fun z => by
      rw [Real.norm_eq_abs]
      refine (hdiffTwo_bd i z).trans ?_
      by_cases hz : z ∈ (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        exact mul_nonneg (by linarith [hχ.1]) (Real.exp_pos _).le)
  have hconv (i : ℕ) := besselDualityKernel_conv_bounds hδ0 hδ1 (hdiffTwo_int i) (hdiffTwo_unif i)
  have hL1 (i : ℕ) : ∫⁻ y : E, ‖diffEta i y‖ₑ ∂volume ≤ ENNReal.ofReal K₁_t := by
    have hdom_int : Integrable (fun z : E =>
        (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ.indicator
          (fun y => 3 * C_χ * Real.exp (-α_χ * ‖y‖ ^ 2)) z) volume :=
      (hG_int.const_mul (3 * C_χ)).indicator Metric.isOpen_ball.measurableSet.compl
    have hL1_g : ∫ z : E, |diffTwo i z| ≤ 3 * C_χ * I_tail := by
      calc ∫ z : E, |diffTwo i z|
          ≤ ∫ z : E, (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ.indicator
              (fun y => 3 * C_χ * Real.exp (-α_χ * ‖y‖ ^ 2)) z :=
            integral_mono (hdiffTwo_int i).abs hdom_int (hdiffTwo_bd i)
        _ = ∫ z : E, (3 * C_χ) * ((Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ.indicator
              (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z) := by
            refine integral_congr_ae (.of_forall fun z => ?_)
            by_cases hz : z ∈ (Metric.ball (0 : E) ((r_idx : ℝ) + 1))ᶜ <;> simp [hz]
        _ = 3 * C_χ * I_tail := integral_const_mul _ _
    exact (hconv i).2.1.trans (ENNReal.ofReal_le_ofReal (by
      dsimp only [K₁_t]
      exact (mul_le_mul_of_nonneg_left hL1_g hIR_nn).trans_eq (by ring)))
  have hLinf (i : ℕ) (y : E) : |diffEta i y| ≤ K₂ := (hconv i).2.2 y
  have hdiff_eq (ω : Ω) :
      cylElemIntegral β u N K (fun i ω k => ∫ y : E,
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEta δ (χ r_idx) ψ (v i) y) t ω -
        cylElemIntegral β u N K (fun i ω k => ∫ y : E,
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            (besselDualityKernel δ ⋆ (heatKernel (v i) ⋆ fun z => 2 * ψ z - Δ ψ z)) y) t ω =
      cylElemIntegral β u N K (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * diffEta i y) t ω := by
    rw [← cylElemIntegral_sub]
    congr 1; ext i ω k
    have hη1_bd (y : E) : |cutEta δ (χ r_idx) ψ (v i) y| ≤ 3 * C_χ * I_R := by
      have hint1 : Integrable (cutTwoSubLap (χ r_idx) ψ (v i)) volume :=
        (hG_int.const_mul (3 * C_χ)).mono'
          (continuous_cutTwoSubLap hχ r_idx (hv_mem i)).aestronglyMeasurable
          (.of_forall fun z => by
            simpa [Real.norm_eq_abs] using abs_cutTwoSubLap_le hχ r_idx (hv_mem i) z)
      have hbd1 (z : E) : |cutTwoSubLap (χ r_idx) ψ (v i) z| ≤ 3 * C_χ :=
        (abs_cutTwoSubLap_le hχ r_idx (hv_mem i) z).trans (by
          simpa using mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
      exact ((besselDualityKernel_conv_bounds hδ0 hδ1 hint1 hbd1).2.2 y).trans_eq (by ring)
    have hg2_bd (z : E) : |(heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w) z| ≤ 3 * C_χ := by
      rw [hconv_lin i z]
      have htail := hχ.2.2.2 r_idx (v i) (hv_mem i)
      have h1 := htail.2.2.1 z
      have h2 := htail.2.2.2.1 z
      have he : Real.exp (-α_χ * ‖z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])
      have htri := abs_sub (2 * (heatKernel (v i) ⋆ ψ) z) ((heatKernel (v i) ⋆ Δ ψ) z)
      rw [abs_mul, abs_two] at htri
      nlinarith [hχ.1, Real.exp_pos (-α_χ * ‖z‖ ^ 2)]
    have hg2_int : Integrable (heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w) volume := by
      have hK := integrable_heatKernel (E := E) (hv_pos i)
      exact integrable_convolution_real hK
        ((hψ.continuous.integrable_of_hasCompactSupport hcψ).const_mul 2 |>.sub
          (hψ1.continuous.integrable_of_hasCompactSupport hcψ.laplacian))
    have hη2 := besselDualityKernel_conv_bounds hδ0 hδ1 hg2_int hg2_bd
    have hb1 := (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEta hδ0 hδ1 hχ r_idx (hv_mem i)).aestronglyMeasurable hη1_bd).1
    have hb2 := (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      hη2.1.aestronglyMeasurable hη2.2.2).1
    rw [← integral_sub hb1 hb2]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only; rw [← mul_sub]; congr 1
    have hi1 : Integrable (fun z : E =>
        besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ (v i) (y - z)) volume :=
      (hR_int.norm.const_mul (3 * C_χ)).mono'
        (hR_int.aestronglyMeasurable.mul
          ((continuous_cutTwoSubLap hχ r_idx (hv_mem i)).comp (continuous_const.sub continuous_id)
            ).aestronglyMeasurable)
        (.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (3 * C_χ)]
          have hbd1 : |cutTwoSubLap (χ r_idx) ψ (v i) (y - z)| ≤ 3 * C_χ :=
            (abs_cutTwoSubLap_le hχ r_idx (hv_mem i) _).trans (by
              simpa using mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖]))
                (by linarith [hχ.1]))
          exact mul_le_mul_of_nonneg_left hbd1 (abs_nonneg _))
    have hi2 : Integrable (fun z : E =>
        besselDualityKernel δ z * (heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z)) volume :=
      (hR_int.norm.const_mul (3 * C_χ)).mono'
        (hR_int.aestronglyMeasurable.mul
          (hg2_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left (volume : Measure E) y).quasiMeasurePreserving))
        (.of_forall fun z => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (3 * C_χ)]
          exact mul_le_mul_of_nonneg_left (hg2_bd _) (abs_nonneg _))
    have he1 : cutEta δ (χ r_idx) ψ (v i) y =
        ∫ z : E, besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ (v i) (y - z) := by
      rw [cutEta_def, convolution_def]; rfl
    have he2 : (besselDualityKernel δ ⋆ (heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w)) y =
        ∫ z : E, besselDualityKernel δ z *
          (heatKernel (v i) ⋆ fun w => 2 * ψ w - Δ ψ w) (y - z) := by
      rw [convolution_def]; rfl
    have he3 : diffEta i y = ∫ z : E, besselDualityKernel δ z * diffTwo i (y - z) := by
      dsimp only [diffEta]; rw [convolution_def]; rfl
    rw [he1, he2, he3, ← integral_sub hi1 hi2]
    exact integral_congr_ae (.of_forall fun z => by dsimp only [diffTwo]; ring)
  refine (lintegral_congr fun ω => congrArg (fun x : ℝ => ‖x‖ₑ ^ (2 : ℝ)) (hdiff_eq ω)).le.trans ?_
  exact lintegral_enorm_cylElemIntegral_pair_sq_le htT hp hh hβ hβ_cont ha_sm ha_bdd
    (fun i _ => (hconv i).1.aestronglyMeasurable) (fun i _ => hL1 i) (fun i _ => hLinf i)

private lemma lintegral_seq_rpow_le_of_sub {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {T : ℝ≥0} {p : ℝ} (hp : 0 ≤ p)
    {H F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH_am : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => H q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_am : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume))) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) *
        ((∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖H s ω k y - F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) +
        (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P)) := by
  have hqm := quasiMeasurePreserving_swap_assoc (d := d) (P := P)
    (μ := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) Measure.restrict_le_self
  have hm1 : AEMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      (∑' k : ℕ, ‖H q.1.2 q.1.1 k q.2 - F q.1.2 q.1.1 k q.2‖ₑ ^ (2 : ℝ)) ^ (p / 2))
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) :=
    (AEMeasurable.tsum fun k => (((hH_am k).comp_quasiMeasurePreserving hqm).sub
      ((hF_am k).comp_quasiMeasurePreserving hqm)).eNorm.pow_const (2 : ℝ)).pow_const _
  have hm2 : AEMeasurable (fun q : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      (∑' k : ℕ, ‖F q.1.2 q.1.1 k q.2‖ₑ ^ (2 : ℝ)) ^ (p / 2))
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) :=
    (AEMeasurable.tsum fun k =>
      ((hF_am k).comp_quasiMeasurePreserving hqm).eNorm.pow_const (2 : ℝ)).pow_const _
  set c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2))
  have hc_ne : c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          c * ((∑' k : ℕ, ‖H s ω k y - F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) +
            (∑' k : ℕ, ‖F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ∂volume ∂nnvolume ∂P := by
        refine lintegral_mono fun ω => lintegral_mono fun s => lintegral_mono fun y => ?_
        have hpt := tsum_add_enorm_sq_rpow_le hp
          (fun k => H s ω k y - F s ω k y) (fun k => F s ω k y)
        simpa only [sub_add_cancel] using hpt
    _ = c * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          ((∑' k : ℕ, ‖H s ω k y - F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) +
            (∑' k : ℕ, ‖F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ∂volume ∂nnvolume ∂P := by
        simp_rw [lintegral_const_mul' _ _ hc_ne]
    _ = c * ((∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖H s ω k y - F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) +
        (∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P)) := by
        rw [lintegral_triple_add_prod hm1 hm2]

private lemma tendsto_term2b_bound {p T_r t_r c₁ c₂ : ℝ} (hp : 2 ≤ p) {B_H : ℝ≥0∞}
    (hBH_lt : B_H < ⊤) :
    Tendsto (fun M : ℕ =>
      let Δ_M := t_r / ((M + 1 : ℕ) : ℝ)
      let K₁' := c₁ * Δ_M
      let K₂' := c₂ * Δ_M
      ENNReal.ofReal (t_r ^ 2) *
        (ENNReal.ofReal (bdgConst 2) *
          (ENNReal.ofReal K₁' *
            (ENNReal.ofReal (T_r * K₁') ^ (p / 2 - 1) * ENNReal.ofReal K₂' * B_H) ^ (2 / p))))
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hΔ_tend : Tendsto (fun M : ℕ => t_r / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hK1_tend : Tendsto (fun M : ℕ => ENNReal.ofReal (c₁ * (t_r / ((M + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hΔ_tend)
  have hK2_tend : Tendsto (fun M : ℕ => ENNReal.ofReal (c₂ * (t_r / ((M + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hΔ_tend)
  have hTK1_base : Tendsto (fun M : ℕ => ENNReal.ofReal (T_r * (c₁ * (t_r / ((M + 1 : ℕ) : ℝ)))))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hΔ_tend))
  have hTK1_tend : Tendsto (fun M : ℕ =>
      ENNReal.ofReal (T_r * (c₁ * (t_r / ((M + 1 : ℕ) : ℝ)))) ^ (p / 2 - 1))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (p / 2 - 1))) :=
    (ENNReal.continuous_rpow_const (y := p / 2 - 1)).continuousAt.tendsto.comp hTK1_base
  have hfin0 : (0 : ℝ≥0∞) ^ (p / 2 - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.zero_ne_top
  have hprod1 : Tendsto (fun M : ℕ =>
      ENNReal.ofReal (T_r * (c₁ * (t_r / ((M + 1 : ℕ) : ℝ)))) ^ (p / 2 - 1) *
        ENNReal.ofReal (c₂ * (t_r / ((M + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.mul hTK1_tend (Or.inr ENNReal.zero_ne_top)
      hK2_tend (Or.inr hfin0)
  have hprod2 : Tendsto (fun M : ℕ =>
      (ENNReal.ofReal (T_r * (c₁ * (t_r / ((M + 1 : ℕ) : ℝ)))) ^ (p / 2 - 1) *
        ENNReal.ofReal (c₂ * (t_r / ((M + 1 : ℕ) : ℝ))) * B_H) ^ (2 / p)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const hprod1 (Or.inr hBH_lt.ne)
    rw [zero_mul] at h1
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2 / p)] using
      (ENNReal.continuous_rpow_const (y := 2 / p)).continuousAt.tendsto.comp h1
  have hprod3 := ENNReal.Tendsto.mul hK1_tend (Or.inr ENNReal.zero_ne_top) hprod2
    (Or.inr ENNReal.zero_ne_top)
  rw [mul_zero] at hprod3
  have hfin_c : ENNReal.ofReal (t_r ^ 2) * ENNReal.ofReal (bdgConst 2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  simpa [mul_assoc, mul_zero] using ENNReal.Tendsto.const_mul hprod3 (Or.inr hfin_c)

private lemma tendsto_term3_bound {p T_r c₁ K₂ α_χ : ℝ} (hp : 2 ≤ p) (hα : 0 < α_χ)
    {B_H : ℝ≥0∞} (hBH_lt : B_H < ⊤) :
    Tendsto (fun r_idx : ℕ =>
      let I_tail := ∫ z : EuclideanSpace ℝ (Fin d),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
          (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z
      let K₁_t := c₁ * I_tail
      ENNReal.ofReal (bdgConst 2) *
        (ENNReal.ofReal K₁_t *
          (ENNReal.ofReal (T_r * K₁_t) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * B_H) ^ (2 / p)))
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have htail_t := tendsto_integral_gaussian_tail (d := d) hα
  have hK1_tend : Tendsto (fun r_idx : ℕ => ENNReal.ofReal (c₁ *
      ∫ z : EuclideanSpace ℝ (Fin d),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
          (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul htail_t)
  have hTK1_base : Tendsto (fun r_idx : ℕ => ENNReal.ofReal (T_r * (c₁ *
      ∫ z : EuclideanSpace ℝ (Fin d),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
          (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul htail_t))
  have hTK1_tend : Tendsto (fun r_idx : ℕ => ENNReal.ofReal (T_r * (c₁ *
      ∫ z : EuclideanSpace ℝ (Fin d),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
          (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z)) ^ (p / 2 - 1))
      atTop (𝓝 ((0 : ℝ≥0∞) ^ (p / 2 - 1))) :=
    (ENNReal.continuous_rpow_const (y := p / 2 - 1)).continuousAt.tendsto.comp hTK1_base
  have hfin0 : (0 : ℝ≥0∞) ^ (p / 2 - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.zero_ne_top
  have hfin_r : (0 : ℝ≥0∞) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * B_H ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hfin0 ENNReal.ofReal_ne_top) hBH_lt.ne
  have hprod2 : Tendsto (fun r_idx : ℕ =>
      (ENNReal.ofReal (T_r * (c₁ * ∫ z : EuclideanSpace ℝ (Fin d),
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((r_idx : ℝ) + 1))ᶜ.indicator
          (fun y => Real.exp (-α_χ * ‖y‖ ^ 2)) z)) ^ (p / 2 - 1) *
        ENNReal.ofReal K₂ * B_H) ^ (2 / p))
      atTop (𝓝 (((0 : ℝ≥0∞) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * B_H) ^ (2 / p))) :=
    (ENNReal.continuous_rpow_const (y := 2 / p)).continuousAt.tendsto.comp
      (ENNReal.Tendsto.mul_const
        (ENNReal.Tendsto.mul_const hTK1_tend (Or.inr ENNReal.ofReal_ne_top))
        (Or.inr hBH_lt.ne))
  have hfin_p2 : ((0 : ℝ≥0∞) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * B_H) ^ (2 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin_r
  have hprod3 := ENNReal.Tendsto.mul hK1_tend (Or.inr hfin_p2) hprod2 (Or.inr ENNReal.zero_ne_top)
  rw [zero_mul] at hprod3
  simpa [mul_zero] using ENNReal.Tendsto.const_mul hprod3 (Or.inr ENNReal.ofReal_ne_top)

private lemma stronglyMeasurable_cylElemPair_at {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T t : ℝ≥0} {h : ℝ} (m K : ℕ)
    (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (ha_sm : ∀ i k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m i)] (fun ω => a i ω k α))
    (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (hg : ∀ i, Continuous (g i)) :
    StronglyMeasurable (fun ω => cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
      (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * g i y) t ω) := by
  have hrew : (fun ω => cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
      (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * g i y) t ω) =
      fun ω => ∑ i ∈ range (2 ^ m), ∑ k ∈ range K,
        (∫ y : EuclideanSpace ℝ (Fin d),
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * g i y) *
        (β k (min t (dyadicTimeGrid T m (i + 1))) ω -
          β k (min t (dyadicTimeGrid T m i)) ω) := funext fun ω => cylElemIntegral_def ..
  rw [hrew]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  have hcoef : StronglyMeasurable (fun ω => ∫ y : EuclideanSpace ℝ (Fin d),
      (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * g i y) :=
    ((Finset.stronglyMeasurable_fun_sum S fun α _ =>
      ((ha_sm i k α).mono (ℱ.le _)).comp_measurable measurable_fst |>.indicator
        ((measurableSet_spatialBox h α).preimage measurable_snd)).mul
      ((hg i).stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
  exact hcoef.mul
    (((hβ.stronglyAdapted k _).mono (ℱ.le _)).sub ((hβ.stronglyAdapted k _).mono (ℱ.le _)))

/-- **Stochastic time-averaging `L²(P)` limit**: for fixed `t ∈ (0, T]`, `ε > 0`, `ψ ∈ C_c^∞`,
and uniform heat-cutoff sequence `χ` on `[ε / 2, T + 2 ε]`, the time-averaged cylindrical Wiener
integral `weakTimeAvgOp t M (fun j r => I (cutPhi (χ r_idx) ψ (t - s_j + ε)) (min r (τ ω)) ω)`
is arbitrarily close in `L²(P)` on `{ω | t ≤ τ ω}` to the mild pairing `∫ x, g t ω x * Φ x`
for all sufficiently large `(r_idx, M)` simultaneously. -/
theorem exists_weakTimeAvg_stoch_l2_close
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) {p δ ε C_χ α_χ : ℝ}
    (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun s ω k => ∫ x, σ s ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ s ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ s ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ s ω k, AEStronglyMeasurable (besselPotentialOp δ (σ s ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ s ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ s ω k y) volume)
    {g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_sm : StronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => g q.1 q.2.1 q.2.2))
    {m K : ℕ → ℕ} {h : ℕ → ℝ} {S : ℕ → Finset (Fin d → ℤ)}
    {a : ℕ → ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (hh : ∀ n, 0 < h n)
    (ha_sm : ∀ n j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T (m n) j)]
      (fun ω => a n j ω k α))
    (ha_bdd : ∀ n, ∃ M_a : ℝ, ∀ j ω k α, |a n j ω k α| ≤ M_a)
    (hmesh : Tendsto (fun n => (T : ℝ) / (2 : ℝ) ^ (m n)) atTop (𝓝 0))
    (happ : Tendsto (fun n => ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ y : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n)
          (S n) (a n) s ω k y - (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun s => besselPotentialOp δ (σ s ω k) y) s‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P) atTop (𝓝 0))
    (hpair : Tendsto (fun n => ∫⁻ ω,
      ‖(∫ x : EuclideanSpace ℝ (Fin d), g t ω x *
          (if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ)
            else heatKernel ε ⋆ ψ) x) -
        cylElemIntegral β (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n)
          (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
            (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
              (besselDualityKernel δ ⋆ (heatKernel
                (max ((t : ℝ) - (dyadicTimeGrid T (m n) i : ℝ)) 0 + ε) ⋆
                  fun z => 2 * ψ z - Δ ψ z)) y) t ω‖ₑ ^ (2 : ℝ) ∂P)
      atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ R₀ M₀ : ℕ, ∀ r_idx ≥ R₀, ∀ M ≥ M₀,
      ∫⁻ ω in {ω | t ≤ τ ω},
        ‖weakTimeAvgOp t M (fun j r =>
            I (cutPhi (χ r_idx) ψ ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε))
              (min r (τ ω)) ω) -
          (∫ x : EuclideanSpace ℝ (Fin d), g t ω x *
            (if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ)
              else heatKernel ε ⋆ ψ) x)‖ₑ ^ (2 : ℝ) ∂P < ENNReal.ofReal η := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let E := EuclideanSpace ℝ (Fin d)
  have hp0 : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ
  let I_R : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), |besselDualityKernel δ z|
  let I_G : ℝ := ∫ z : EuclideanSpace ℝ (Fin d), Real.exp (-α_χ * ‖z‖ ^ 2)
  let K₁ : ℝ := 3 * C_χ * I_R * I_G
  let K₂ : ℝ := 3 * C_χ * I_R
  let F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun s ω k y =>
    (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun s => besselPotentialOp δ (σ s ω k) y) s
  let H (n : ℕ) : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    spatialElemField (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n) (h n) (S n) (a n)
  let I_F : ℝ≥0∞ := ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) (τ ω), ∫⁻ y : EuclideanSpace ℝ (Fin d),
    (∑' k : ℕ, ‖besselPotentialOp δ (σ s ω k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
  let D_p (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
    (∑' k : ℕ, ‖H n s ω k y - F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
  let I_H (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
    (∑' k : ℕ, ‖H n s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P
  have hIF_eq : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
      (∑' k : ℕ, ‖F s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P = I_F := by
    refine lintegral_congr fun ω => ?_
    have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right (hτT ω)
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hrτ : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simp only [Set.indicator_of_mem hrτ, Set.indicator_of_mem (hsub hrτ), F]
    · by_cases hrT : r ∈ Set.Ioc (0 : ℝ≥0) T
      · simp only [Set.indicator_of_mem hrT, Set.indicator_of_notMem hrτ, F, eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos, tsum_zero, ENNReal.zero_rpow_of_pos hp2_pos,
          lintegral_zero]
      · simp only [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hrτ]
  have hF_prop := fun k => stopped_besselPotential_lp_props hp hτ hτT hG_joint hG_sec hG_fin k
  have hIH_le (n : ℕ) : I_H n ≤ ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (D_p n + I_F) := by
    have hH_am : ∀ k, AEStronglyMeasurable
        (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => H n q.1 q.2.1 k q.2.2)
        (nnvolume.prod (P.prod volume)) := fun k =>
      (spatialElemField_joint_stronglyMeasurable
        (fun j _ k _ α _ => (ha_sm n j k α).mono (ℱ.le _)) k).aestronglyMeasurable
    have hle := lintegral_seq_rpow_le_of_sub (T := T) hp0.le (F := F) hH_am (fun k => (hF_prop k).1)
    rw [hIF_eq] at hle
    exact hle
  set B_H : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (3 * p / 2)) * (1 + I_F)
  have hBH_lt : B_H < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hG_fin⟩)
  set η₀ : ℝ := η / 100
  have hη₀ : 0 < η₀ := by positivity
  have hη₀_pos : (0 : ℝ≥0∞) < ENNReal.ofReal η₀ := ENNReal.ofReal_pos.mpr hη₀
  have hD_ev1 : ∀ᶠ n in atTop, D_p n < 1 :=
    happ.eventually (Iio_mem_nhds zero_lt_one)
  have hT1_tend : Tendsto (fun n => 2 * (1 + ENNReal.ofReal ((t : ℝ) ^ 2)) *
      (ENNReal.ofReal K₁ *
        (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * D_p n) ^ (2 / p)))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun n =>
        ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * D_p n) atTop (𝓝 0) := by
      have hfin : ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top
      have h1 := ENNReal.Tendsto.const_mul happ (Or.inr hfin)
      rw [mul_zero] at h1
      exact h1
    have hrpow : Tendsto (fun n =>
        (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * D_p n) ^ (2 / p))
        atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2 / p)] using
        (ENNReal.continuous_rpow_const (y := 2 / p)).continuousAt.tendsto.comp hmul
    have hfin2 : 2 * (1 + ENNReal.ofReal ((t : ℝ) ^ 2)) * ENNReal.ofReal K₁ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)) ENNReal.ofReal_ne_top
    have := ENNReal.Tendsto.const_mul hrpow (Or.inr hfin2)
    simpa [mul_assoc, mul_zero] using this
  have hT2a_tend : Tendsto (fun n => ENNReal.ofReal (((T : ℝ) / (2 : ℝ) ^ (m n)) ^ 2) *
      (ENNReal.ofReal K₁ *
        (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * B_H) ^ (2 / p)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ENNReal.ofReal (((T : ℝ) / (2 : ℝ) ^ (m n)) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_pow 2).continuousAt.tendsto.comp hmesh)
    have hfin : ENNReal.ofReal K₁ *
        (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * B_H) ^ (2 / p) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (ENNReal.mul_ne_top
            (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
              ENNReal.ofReal_ne_top) hBH_lt.ne))
    simpa [zero_mul] using ENNReal.Tendsto.mul_const hsq (Or.inr hfin)
  have hev_n : ∃ n : ℕ, D_p n < 1 ∧
      2 * (1 + ENNReal.ofReal ((t : ℝ) ^ 2)) *
        (ENNReal.ofReal K₁ *
          (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * D_p n) ^ (2 / p)) <
        ENNReal.ofReal η₀ ∧
      ENNReal.ofReal (((T : ℝ) / (2 : ℝ) ^ (m n)) ^ 2) *
        (ENNReal.ofReal K₁ *
          (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ * B_H) ^ (2 / p)) <
        ENNReal.ofReal η₀ ∧
      (∫⁻ ω, ‖(∫ x : E, g t ω x * Φ x) -
        cylElemIntegral β (dyadicTimeGrid T (m n)) (2 ^ (m n)) (K n)
          (fun i ω k => ∫ y : E,
            (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
              (besselDualityKernel δ ⋆ (heatKernel
                (max ((t : ℝ) - (dyadicTimeGrid T (m n) i : ℝ)) 0 + ε) ⋆
                  fun z => 2 * ψ z - Δ ψ z)) y) t ω‖ₑ ^ (2 : ℝ) ∂P) < ENNReal.ofReal η₀ :=
    (hD_ev1.and ((hT1_tend.eventually (Iio_mem_nhds hη₀_pos)).and
      ((hT2a_tend.eventually (Iio_mem_nhds hη₀_pos)).and
        (hpair.eventually (Iio_mem_nhds hη₀_pos))))).exists
  obtain ⟨n, hDn1, hT1_lt, hT2a_lt, hT4_lt⟩ := hev_n
  have hIHn_le : I_H n ≤ B_H :=
    (hIH_le n).trans (mul_le_mul_right (add_le_add hDn1.le le_rfl) _)
  -- Choose `M₀` so Term 2b `< ENNReal.ofReal η₀` for all `M ≥ M₀` (uniformly in `r_idx`).
  have hT2b_tend := tendsto_term2b_bound (T_r := (T : ℝ)) (t_r := (t : ℝ))
    (c₁ := 6 * C_χ * I_R * I_G) (c₂ := 6 * C_χ * I_R) hp hBH_lt
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hT2b_tend.eventually (Iio_mem_nhds hη₀_pos))
  -- Choose `R₀` so Term 3 `< ENNReal.ofReal η₀` for all `r_idx ≥ R₀` (uniformly in `M`).
  have hT3_tend := tendsto_term3_bound (d := d) (T_r := (T : ℝ)) (c₁ := 3 * C_χ * I_R) (K₂ := K₂)
    hp hχ.2.1 hBH_lt
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hT3_tend.eventually (Iio_mem_nhds hη₀_pos))
  refine ⟨R₀, M₀, fun r_idx hr_idx M hM => ?_⟩
  let u := dyadicTimeGrid T (m n)
  let N := 2 ^ (m n)
  let φ (j : ℕ) (x : E) : ℝ :=
    cutPhi (χ r_idx) ψ ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε) x
  let J_phi (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := cylElemIntegral β u N (K n)
    (fun i ω k => ∫ y : E,
      (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
        cutEta δ (χ r_idx) ψ ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε) y) r ω
  let J' (r : ℝ≥0) (ω : Ω) : ℝ := cylElemIntegral β u N (K n)
    (fun i ω k => ∫ y : E,
      (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
        cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) r ω
  let A₀ (ω : Ω) : ℝ := weakTimeAvgOp t M (fun j r => I (φ j) (min r (τ ω)) ω)
  let A₁ (ω : Ω) : ℝ := weakTimeAvgOp t M (fun j r => J_phi j r ω)
  let A₁_stop (ω : Ω) : ℝ := weakTimeAvgOp t M (fun j r => J_phi j (min r (τ ω)) ω)
  let A₂ (ω : Ω) : ℝ := J_phi (M + 1) t ω + ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ω ∂nnvolume
  let A₃ (ω : Ω) : ℝ := cylElemIntegral β u N (K n) (fun i ω k => ∫ y : E,
    (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
      cutEta δ (χ r_idx) ψ (max ((t : ℝ) - (u i : ℝ)) 0 + ε) y) t ω
  let A₄ (ω : Ω) : ℝ := cylElemIntegral β u N (K n) (fun i ω k => ∫ y : E,
    (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
      (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε) ⋆
        fun z => 2 * ψ z - Δ ψ z)) y) t ω
  let A₅ (ω : Ω) : ℝ := ∫ x : E, g t ω x * Φ x
  have hA₁_eq {ω : Ω} (hω : t ≤ τ ω) : A₁_stop ω = A₁ ω := by
    dsimp only [A₁_stop, A₁]
    rw [weakTimeAvgOp_def, weakTimeAvgOp_def, min_eq_left hω]
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrt : r ≤ t := hr.2.trans (weakTimeGrid_le t M (Nat.succ_le_of_lt (mem_range.mp hj)))
    rw [min_eq_left (hrt.trans hω)]
  -- Measurability of `A₁, A₂, A₃, A₄, A₅` for splitting the `lintegral` sum.
  have hmem_s (j : ℕ) (hj : j ≤ M + 1) :
      (t : ℝ) - (weakTimeGrid t M j : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [NNReal.coe_le_coe.mpr (weakTimeGrid_le t M hj), NNReal.coe_le_coe.mpr htT],
      by linarith [NNReal.coe_nonneg (weakTimeGrid t M j), NNReal.coe_le_coe.mpr htT]⟩
  have hJphi_sm (j : ℕ) (hj : j ≤ M + 1) :
      StronglyMeasurable (fun q : ℝ≥0 × Ω => J_phi j q.1 q.2) :=
    stronglyMeasurable_cylElemCutEta hδ0 hδ1 hχ r_idx (m n) (K n) (hmem_s j hj) (S n) (a n)
      hβ hβ_cont (ha_sm n)
  have hA₁_sm : StronglyMeasurable A₁ := by
    have hrew : A₁ = fun ω => J_phi (M + 1) t ω - ∑ j ∈ range (M + 1),
        (((M + 1 : ℕ) : ℝ) / (t : ℝ)) *
          ∫ r in Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1)),
            (J_phi (j + 1) r ω - J_phi j r ω) ∂nnvolume := funext fun ω => weakTimeAvgOp_def ..
    rw [hrew]
    refine ((hJphi_sm (M + 1) le_rfl).comp_measurable (measurable_const.prodMk measurable_id)).sub
      (Finset.stronglyMeasurable_fun_sum _ fun j hj => stronglyMeasurable_const.mul ?_)
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    exact ((hJphi_sm (j + 1) hj1).sub (hJphi_sm j ((Nat.le_succ j).trans hj1))).integral_prod_left
  have hA₂_sm : StronglyMeasurable A₂ := by
    refine ((hJphi_sm (M + 1) le_rfl).comp_measurable
      (measurable_const.prodMk measurable_id)).add ?_
    let J'_c (r : ℝ≥0) (ω : Ω) : ℝ := cylElemIntegral β u N (K n) (fun i ω k =>
      ∑ α ∈ S n, a n i ω k α * ∫ y in spatialBox (h n) α,
        cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume) r ω
    have hJ'c_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω => J'_c q.1 q.2) :=
      stronglyMeasurable_cylElemCutEtaDeriv htT hδ0 hδ1 hε (hh n) hψ hcψ hχ r_idx (m n) (K n)
        (S n) (a n) hβ hβ_cont (ha_sm n)
    have heq : (fun ω => ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ω ∂nnvolume) =
        fun ω => ∫ r in Set.Ioc (0 : ℝ≥0) t, J'_c r ω ∂nnvolume := funext fun ω => by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      dsimp only [J', J'_c]
      rw [cylElemIntegral_def, cylElemIntegral_def]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hmem : (t : ℝ) - (r : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
        ⟨by linarith [NNReal.coe_le_coe.mpr hr.2],
          by linarith [NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr htT]⟩
      rw [(boxSum_mul_integrable_and_eq (hh n) (S n) (fun α => a n i ω k α)
        (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hmem).aestronglyMeasurable
        (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hmem).2).2]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.2))]
    rw [heq]
    exact hJ'c_sm.integral_prod_left
  have hA₃_sm : StronglyMeasurable A₃ :=
    stronglyMeasurable_cylElemPair_at (m n) (K n) (S n) (a n) hβ (ha_sm n)
      (fun i => cutEta δ (χ r_idx) ψ (max ((t : ℝ) - (u i : ℝ)) 0 + ε)) fun i => by
        have hv : max ((t : ℝ) - (u i : ℝ)) 0 + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) := by
          have hmax : max ((t : ℝ) - (u i : ℝ)) 0 ≤ (T : ℝ) :=
            max_le (by linarith [NNReal.coe_nonneg (u i), NNReal.coe_le_coe.mpr htT])
              (NNReal.coe_nonneg T)
          exact ⟨by linarith [le_max_right ((t : ℝ) - (u i : ℝ)) 0], by linarith⟩
        exact continuous_cutEta hδ0 hδ1 hχ r_idx hv
  have hA₄_sm : StronglyMeasurable A₄ :=
    stronglyMeasurable_cylElemPair_at (m n) (K n) (S n) (a n) hβ (ha_sm n)
      (fun i => besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε) ⋆
        fun z => 2 * ψ z - Δ ψ z)) fun i => by
        have hv_pos : 0 < max ((t : ℝ) - (u i : ℝ)) 0 + ε :=
          lt_of_lt_of_le hε (by linarith [le_max_right ((t : ℝ) - (u i : ℝ)) 0])
        have hψ1 : ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := hψ.laplacian (by simp)
        have hconv_c : Continuous (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε) ⋆
            fun z => 2 * ψ z - Δ ψ z) :=
          (hcψ.mul_left.sub hcψ.laplacian).continuous_convolution_right
            (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_heatKernel hv_pos).locallyIntegrable
            ((continuous_const.mul hψ.continuous).sub hψ1.continuous)
        obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
        obtain ⟨M₁, hM₁⟩ := hψ1.continuous.bounded_above_of_compact_support hcψ.laplacian
        have hconv_bd : ∀ z : E, |(heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε) ⋆
            fun w => 2 * ψ w - Δ ψ w) z| ≤
            (2 * |M₀| + |M₁|) * ∫ w : E, |heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε) w| :=
          abs_convolution_le_of_bdd (integrable_heatKernel hv_pos)
            ((continuous_const.mul hψ.continuous).sub hψ1.continuous) fun w => by
            have h1 : |ψ w| ≤ |M₀| :=
              (show |ψ w| ≤ M₀ by simpa [Real.norm_eq_abs] using hM₀ w).trans (le_abs_self M₀)
            have h2 : |Δ ψ w| ≤ |M₁| :=
              (show |Δ ψ w| ≤ M₁ by simpa [Real.norm_eq_abs] using hM₁ w).trans (le_abs_self M₁)
            have htri := abs_sub (2 * ψ w) (Δ ψ w)
            rw [abs_mul, abs_two] at htri
            dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith
        exact continuous_convolution_of_integrable_of_bdd_continuous
          (integrable_besselDualityKernel hδ0 (by linarith)) hconv_c _ hconv_bd
  have hA₅_sm : StronglyMeasurable A₅ := by
    have hΦ_cont : Continuous Φ := by
      have hKε := integrable_heatKernel (E := E) hε
      obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
      have hM₀' : ∀ x : E, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
      have hKεψ_c : Continuous (heatKernel ε ⋆ ψ) :=
        continuous_convolution_of_integrable_of_bdd_continuous hKε hψ.continuous M₀ hM₀'
      by_cases hδlt : δ < 1
      · simp only [Φ, ite_eq_left hδlt]
        exact continuous_convolution_of_integrable_of_bdd_continuous
          (integrable_besselKernel (sub_pos.mpr hδlt)) hKεψ_c _
          (abs_convolution_le_of_bdd hKε hψ.continuous hM₀')
      · simp only [Φ, ite_eq_right hδlt]; exact hKεψ_c
    exact ((hg_sm.comp_measurable (measurable_const.prodMk measurable_id)).mul
      (hΦ_cont.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right'
  -- Bound each of the 5 terms by `< ENNReal.ofReal η₀`.
  have hB1 : ∫⁻ ω, ‖A₀ ω - A₁_stop ω‖ₑ ^ (2 : ℝ) ∂P < ENNReal.ofReal η₀ :=
    (term1_weakTimeAvg_sub_elem_le ht0 htT hp hδ0 hδ1 hε hχ hτ hτT hβ hβ_cont hI hσ_loc
      hG_joint hG_sec hG_fin hσ_ae hh ha_sm ha_bdd happ n r_idx M).trans_lt hT1_lt
  have hB2b : ∫⁻ ω, ‖A₁ ω - A₂ ω‖ₑ ^ (2 : ℝ) ∂P < ENNReal.ofReal η₀ :=
    (term2b_taylor_bound ht0 htT hp hδ0 hδ1 hε (hh n) hψ hcψ hχ r_idx (m n) (K n) M (S n) (a n)
      hβ hβ_cont (ha_sm n) (ha_bdd n)).trans_lt (lt_of_le_of_lt (by dsimp only; gcongr) (hM₀ M hM))
  have hB2a : ∫⁻ ω, ‖A₂ ω - A₃ ω‖ₑ ^ (2 : ℝ) ∂P < ENNReal.ofReal η₀ := by
    have hdiff (ω : Ω) : ‖A₂ ω - A₃ ω‖ₑ = ‖∑ i ∈ range N, ∑ k ∈ range (K n),
        ∫ r in Set.Ioc (min t (u i)) (min t (u (i + 1))),
          (∫ y : E, (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
            cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
            (β k (min t (u (i + 1))) ω - β k r ω) ∂nnvolume‖ₑ := by
      have hftc := (ftc_elem_identity htT hδ0 hδ1 hε (hh n) hψ hcψ hχ r_idx (m n) (K n) M
        (S n) (a n) hβ_cont ω).2
      have heq : A₂ ω - A₃ ω = -(∑ i ∈ range N, ∑ k ∈ range (K n),
          ∫ r in Set.Ioc (min t (u i)) (min t (u (i + 1))),
            (∫ y : E, (∑ α ∈ S n, (spatialBox (h n) α).indicator (fun _ => a n i ω k α) y) *
              cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
              (β k (min t (u (i + 1))) ω - β k r ω) ∂nnvolume) := by
        dsimp only [A₂, A₃]; linarith
      rw [heq, eNorm_neg]
    simp_rw [hdiff]
    exact (term2a_orthogonality_bound htT hp hδ0 hδ1 hε (hh n) hψ hcψ hχ r_idx (m n) (K n)
      (S n) (a n) hβ hβ_cont (ha_sm n) (ha_bdd n)).trans_lt
      (lt_of_le_of_lt (by gcongr) hT2a_lt)
  have hB3 : ∫⁻ ω, ‖A₃ ω - A₄ ω‖ₑ ^ (2 : ℝ) ∂P < ENNReal.ofReal η₀ :=
    (term3_cutoff_tail_bound htT hp hδ0 hδ1 hε (hh n) hψ hcψ hχ r_idx (m n) (K n) (S n) (a n)
      hβ hβ_cont (ha_sm n) (ha_bdd n)).trans_lt
      (lt_of_le_of_lt (by dsimp only; gcongr) (hR₀ r_idx hr_idx))
  have hB4 : ∫⁻ ω, ‖A₄ ω - A₅ ω‖ₑ ^ (2 : ℝ) ∂P < ENNReal.ofReal η₀ := by
    have hrev : (fun ω => ‖A₄ ω - A₅ ω‖ₑ ^ (2 : ℝ)) = fun ω => ‖A₅ ω - A₄ ω‖ₑ ^ (2 : ℝ) :=
      funext fun ω => by rw [eNorm_sub_rev]
    rw [hrev]; exact hT4_lt
  -- Combine all 5 terms via `enorm_sub_sq_five_le` on `{ω | t ≤ τ ω}`.
  let μ_t : Measure Ω := P.restrict {ω | t ≤ τ ω}
  have hle_P : μ_t ≤ P := Measure.restrict_le_self
  have h5_pt : ∀ ω ∈ {ω | t ≤ τ ω},
      ‖A₀ ω - A₅ ω‖ₑ ^ (2 : ℝ) ≤
        16 * (‖A₁ ω - A₂ ω‖ₑ ^ (2 : ℝ) + (‖A₂ ω - A₃ ω‖ₑ ^ (2 : ℝ) +
          (‖A₃ ω - A₄ ω‖ₑ ^ (2 : ℝ) + (‖A₄ ω - A₅ ω‖ₑ ^ (2 : ℝ) +
            ‖A₀ ω - A₁_stop ω‖ₑ ^ (2 : ℝ))))) := fun ω hω => by
    have h := enorm_sub_sq_five_le (A₀ ω) (A₁ ω) (A₂ ω) (A₃ ω) (A₄ ω) (A₅ ω)
    rw [hA₁_eq hω]
    refine h.trans_eq ?_; ring
  have hm12 : Measurable (fun ω => ‖A₁ ω - A₂ ω‖ₑ ^ (2 : ℝ)) :=
    (hA₁_sm.sub hA₂_sm).eNorm.pow_const (2 : ℝ)
  have hm23 : Measurable (fun ω => ‖A₂ ω - A₃ ω‖ₑ ^ (2 : ℝ)) :=
    (hA₂_sm.sub hA₃_sm).eNorm.pow_const (2 : ℝ)
  have hm34 : Measurable (fun ω => ‖A₃ ω - A₄ ω‖ₑ ^ (2 : ℝ)) :=
    (hA₃_sm.sub hA₄_sm).eNorm.pow_const (2 : ℝ)
  have hm45 : Measurable (fun ω => ‖A₄ ω - A₅ ω‖ₑ ^ (2 : ℝ)) :=
    (hA₄_sm.sub hA₅_sm).eNorm.pow_const (2 : ℝ)
  have hτ_meas : Measurable τ := measurable_of_isStoppingTime hτ
  have hset_meas : MeasurableSet {ω | t ≤ τ ω} := measurableSet_le measurable_const hτ_meas
  calc ∫⁻ ω in {ω | t ≤ τ ω}, ‖A₀ ω - A₅ ω‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∫⁻ ω in {ω | t ≤ τ ω},
          16 * (‖A₁ ω - A₂ ω‖ₑ ^ (2 : ℝ) + (‖A₂ ω - A₃ ω‖ₑ ^ (2 : ℝ) +
            (‖A₃ ω - A₄ ω‖ₑ ^ (2 : ℝ) + (‖A₄ ω - A₅ ω‖ₑ ^ (2 : ℝ) +
              ‖A₀ ω - A₁_stop ω‖ₑ ^ (2 : ℝ))))) ∂P :=
        setLIntegral_mono' hset_meas h5_pt
    _ = 16 * ((∫⁻ ω, ‖A₁ ω - A₂ ω‖ₑ ^ (2 : ℝ) ∂μ_t) +
          ((∫⁻ ω, ‖A₂ ω - A₃ ω‖ₑ ^ (2 : ℝ) ∂μ_t) +
            ((∫⁻ ω, ‖A₃ ω - A₄ ω‖ₑ ^ (2 : ℝ) ∂μ_t) +
              ((∫⁻ ω, ‖A₄ ω - A₅ ω‖ₑ ^ (2 : ℝ) ∂μ_t) +
                (∫⁻ ω, ‖A₀ ω - A₁_stop ω‖ₑ ^ (2 : ℝ) ∂μ_t))))) := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_left hm12, lintegral_add_left hm23,
          lintegral_add_left hm34, lintegral_add_left hm45]
    _ ≤ 16 * ((∫⁻ ω, ‖A₁ ω - A₂ ω‖ₑ ^ (2 : ℝ) ∂P) +
          ((∫⁻ ω, ‖A₂ ω - A₃ ω‖ₑ ^ (2 : ℝ) ∂P) +
            ((∫⁻ ω, ‖A₃ ω - A₄ ω‖ₑ ^ (2 : ℝ) ∂P) +
              ((∫⁻ ω, ‖A₄ ω - A₅ ω‖ₑ ^ (2 : ℝ) ∂P) +
                (∫⁻ ω, ‖A₀ ω - A₁_stop ω‖ₑ ^ (2 : ℝ) ∂P))))) := by
        gcongr
    _ ≤ 16 * (ENNReal.ofReal η₀ + (ENNReal.ofReal η₀ +
          (ENNReal.ofReal η₀ + (ENNReal.ofReal η₀ + ENNReal.ofReal η₀)))) := by
        gcongr
    _ = ENNReal.ofReal (80 * η₀) := by
        rw [← ENNReal.ofReal_add hη₀.le hη₀.le,
          ← ENNReal.ofReal_add hη₀.le (by positivity),
          ← ENNReal.ofReal_add hη₀.le (by positivity),
          ← ENNReal.ofReal_add hη₀.le (by positivity),
          show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
    _ < ENNReal.ofReal η := ENNReal.ofReal_lt_ofReal_iff hη |>.mpr (by dsimp only [η₀]; linarith)

end StochTimeAvgMain

end ProbabilityTheory
