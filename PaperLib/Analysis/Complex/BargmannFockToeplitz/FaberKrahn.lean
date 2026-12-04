module

public import PaperLib.Analysis.Complex.BargmannFockToeplitz.HusimiDensity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# The Nicola–Tilli Faber–Krahn Inequality on the Bargmann–Fock Space

Building on the Husimi phase-space density `PaperLib.Complex.BargmannFockSpace.husimiDensity` and
its superlevel distribution from `PaperLib.Analysis.Complex.BargmannFockToeplitz.HusimiDensity`,
this module establishes the quantitative logarithmic level-measure inequality and the sharp
Nicola–Tilli (2022) Faber–Krahn inequality on `_root_.Complex.BargmannFockSpace α` (`α > 0`):
1. **Logarithmic superlevel-measure inequality**: combines `LocallyLipschitzOn` coarea
   (`TauCeti.Analysis.BoundedVariation.Coarea`), the sharp planar Euclidean isoperimetric inequality
   (`TauCeti.Analysis.BoundedVariation.Isoperimetric`), and regularized divergence integration
   across level bands (`{z | a < u z ∧ u z < b}`) via
   `PaperLib.Complex.BargmannFockSpace.husimiLogGrad` to prove
   `log (t₂ / t₁) ≤ (α / π) * (μ t₁ - μ t₂)` (`0 < t₁ < t₂ ≤ M`) and `μ t → +∞` as `t → 0⁺`.
2. **Nicola–Tilli Faber–Krahn inequality**: uses a bathtub comparison, a measure-preserving
   rearrangement pushforward `T(z) = μ(u z)` onto `Ici 0`, and exponential integration on `[0, s₀)`
   and `(s₀, ∞)` to prove
   `∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α ≤ (1 - exp (-(α / π) * volume.real Ω)) * ‖f‖ ^ 2`
   for every null-measurable `Ω : Set ℂ` with `volume Ω ≠ ∞`, plus the unit-norm and `α = π`
   Lebesgue specializations.
3. **Coherent-state disc saturation and finite-measure sharpness**: proves exact equality for
   `Complex.fockNormKernel α w₀` on both `Metric.ball w₀ R` and `Metric.closedBall w₀ R` (`0 ≤ R`),
   and exhibits `Ω = Set.univ` (`volume univ = ∞`, `volume.real univ = 0`) as a witness to the
   sharpness of the finite-measure hypothesis under real-valued measure conventions.
4. **Galbis weighted disjoint-set convexity bound**: proves
   `∑ i ∈ s, ε i * ∫_{Ω i} ‖f z‖ ^ 2 dμ_α ≤ 1 - exp (-(α / π) * ∑ i ∈ s, ε i * volume.real (Ω i))`
   for finite pairwise disjoint null-measurable sets of finite measure and weights `ε i ∈ [0, 1]`.

## Main declarations

- `PaperLib.Complex.BargmannFockSpace.log_div_le_mul_sub_volume_real_husimiDensity_gt`
- `PaperLib.Complex.BargmannFockSpace.tendsto_volume_real_husimiDensity_gt_nhdsGT_zero`
- `PaperLib.Complex.BargmannFockSpace.setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one`
- `PaperLib.Complex.BargmannFockSpace.setIntegral_norm_sq_le_one_sub_exp`
- `PaperLib.Complex.BargmannFockSpace.setIntegral_norm_sq_exp_pi_le_one_sub_exp`
- `PaperLib.Complex.BargmannFockSpace.setIntegral_fockNormKernel_closedBall_eq`
- `PaperLib.Complex.BargmannFockSpace.setIntegral_fockNormKernel_ball_eq`
- `PaperLib.Complex.BargmannFockSpace.one_sub_exp_volume_real_univ_lt_setIntegral_fockNormKernel`
- `PaperLib.Complex.BargmannFockSpace.sum_mul_setIntegral_norm_sq_le_one_sub_exp`
- `PaperLib.Complex.BargmannFockSpace.sum_mul_setIntegral_norm_sq_le_one_sub_exp_mul_norm_sq`

## References

- F. Nicola and P. Tilli, *The Faber–Krahn inequality for the short-time Fourier transform*,
  Invent. Math. 230 (2022), no. 1, 1–30. DOI: 10.1007/s00222-022-01119-8.
- K. Zhu, *Analysis on Fock Spaces*, Graduate Texts in Mathematics 263, Springer, 2012.
  DOI: 10.1007/978-1-4419-8801-0.
- L. Grafakos, *Modern Fourier Analysis*, Graduate Texts in Mathematics 250, Springer, 2014.
  DOI: 10.1007/978-1-4939-1230-8.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace InnerProductSpace TestFunction
open scoped Real ENNReal ContDiff Distributions Topology

namespace PaperLib.Complex.BargmannFockSpace

open _root_.Complex _root_.Complex.BargmannFockSpace

section FaberKrahnTheory

variable {α : ℝ} [hα : Fact (0 < α)]

/-! ### 1. Coarea, Planar Isoperimetry, and the Logarithmic Level-Measure Inequality -/

/-- Whole-plane perimeter of `{t < u}` is bounded above by its perimeter inside the open level
band `{a < u < b}` whenever `0 < a < t < b`. -/
private lemma perimeter_top_le_perimeter_band (f : BargmannFockSpace α) {a b t : ℝ}
    (ha : 0 < a) (ht : t ∈ Ioo a b) :
    TauCeti.perimeter volume ⊤ {z : ℂ | t < husimiDensity α f z} ≤
      TauCeti.perimeter volume
        ⟨{z : ℂ | a < husimiDensity α f z ∧ husimiDensity α f z < b},
          (isOpen_lt continuous_const (continuous_husimiDensity f)).inter
            (isOpen_lt (continuous_husimiDensity f) continuous_const)⟩
        {z : ℂ | t < husimiDensity α f z} := by
  let u := husimiDensity α f
  let S : Set ℂ := {z : ℂ | t < u z}
  let Ω : Opens ℂ := ⟨{z : ℂ | a < u z ∧ u z < b},
    (isOpen_lt continuous_const (continuous_husimiDensity f)).inter
      (isOpen_lt (continuous_husimiDensity f) continuous_const)⟩
  have hSm : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet
  rw [TauCeti.perimeter_eq_iSup hSm.nullMeasurableSet,
    TauCeti.perimeter_eq_iSup hSm.nullMeasurableSet]
  refine iSup₂_le fun φ hφ ↦ ?_
  let δ : ℝ := min (t - a) (b - t) / 3
  have hδ : 0 < δ := div_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by norm_num)
  have haδ : a + 2 * δ < t := by
    have hle : δ ≤ (t - a) / 3 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hbδ : t < b - 2 * δ := by
    have hle : δ ≤ (b - t) / 3 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  let χ_low : ℂ → ℝ := fun z ↦ Real.smoothTransition ((u z - (a + δ)) / δ)
  let χ_high : ℂ → ℝ := fun z ↦ Real.smoothTransition (((b - δ) - u z) / δ)
  let χ : ℂ → ℝ := fun z ↦ χ_low z * χ_high z
  let ψ : ℂ → ℝ := fun z ↦ 1 - χ_high z
  have hχ_low_s : ContDiff ℝ ∞ χ_low :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_husimiDensity f).sub contDiff_const).div_const δ)
  have hχ_high_s : ContDiff ℝ ∞ χ_high :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_husimiDensity f)).div_const δ)
  let K : Set ℂ := {z : ℂ | a + δ / 2 ≤ u z} ∩ {z : ℂ | u z ≤ b - δ / 2}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (continuous_husimiDensity f)).inter
      (isClosed_le (continuous_husimiDensity f) continuous_const)
  have hK_cpt : IsCompact K :=
    (isCompact_husimiDensity_ge f (by positivity : 0 < a + δ / 2)).of_isClosed_subset hK_closed
      inter_subset_left
  have hK_sub : K ⊆ (Ω : Set ℂ) := fun z ⟨hz1, hz2⟩ ↦
    ⟨by linarith [(mem_ofPred_eq.mp hz1 : a + δ / 2 ≤ u z)],
     by linarith [(mem_ofPred_eq.mp hz2 : u z ≤ b - δ / 2)]⟩
  have hΦ_supp : Function.support (fun z : ℂ ↦ χ z • (φ : ℂ → ℂ) z) ⊆ K := fun z hz ↦ by
    by_contra hzK
    rw [mem_inter_iff, not_and_or] at hzK
    have hχ0 : χ z = 0 := by
      rcases hzK with h1 | h2
      · have hle : (u z - (a + δ)) / δ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp (show ¬ a + δ / 2 ≤ u z from h1)])
            hδ.le
        simp [χ, χ_low, Real.smoothTransition.zero_of_nonpos hle]
      · have hle : ((b - δ) - u z) / δ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.mp (show ¬ u z ≤ b - δ / 2 from h2)])
            hδ.le
        simp [χ, χ_high, Real.smoothTransition.zero_of_nonpos hle]
    exact hz (by simp [hχ0])
  let Φ : 𝓓(Ω, ℂ) :=
    ⟨fun z ↦ χ z • (φ : ℂ → ℂ) z, (hχ_low_s.mul hχ_high_s).smul φ.contDiff,
      .of_support_subset_isCompact hK_cpt hΦ_supp,
      (closure_minimal hΦ_supp hK_closed).trans hK_sub⟩
  have hΦ_norm : ∀ z : ℂ, ‖Φ z‖ ≤ 1 := fun z ↦ by
    have h0 : 0 ≤ χ z :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 : χ z ≤ 1 :=
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
    calc ‖Φ z‖ = χ z * ‖(φ : ℂ → ℂ) z‖ := by
          change ‖χ z • (φ : ℂ → ℂ) z‖ = _
          rw [norm_smul, Real.norm_of_nonneg h0]
      _ ≤ 1 * 1 := mul_le_mul h1 (hφ z) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let L : Set ℂ := {z : ℂ | b - 2 * δ ≤ u z}
  have hL_closed : IsClosed L := isClosed_le continuous_const (continuous_husimiDensity f)
  have hL_cpt : IsCompact L := isCompact_husimiDensity_ge f (ha.trans (ht.1.trans hbδ))
  have hL_sub : L ⊆ S := fun z hz ↦ hbδ.trans_le hz
  have hΨ_supp : Function.support (fun z : ℂ ↦ ψ z • (φ : ℂ → ℂ) z) ⊆ L := fun z hz ↦ by
    by_contra hzL
    have hlt : u z < b - 2 * δ := not_le.mp hzL
    have hge1 : 1 ≤ ((b - δ) - u z) / δ := (one_le_div hδ).mpr (by linarith)
    have hψ0 : ψ z = 0 := by simp [ψ, χ_high, Real.smoothTransition.one_of_one_le hge1]
    exact hz (by simp [hψ0])
  let Ψ : 𝓓(⊤, ℂ) :=
    ⟨fun z ↦ ψ z • (φ : ℂ → ℂ) z, (contDiff_const.sub hχ_high_s).smul φ.contDiff,
      .of_support_subset_isCompact hL_cpt hΨ_supp, subset_univ _⟩
  have hdivΨ_int : ∫ z in S, divergenceCLM Ψ z = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzS ↦ ?_,
      TestFunction.integral_divergenceCLM_eq_zero Ψ]
    have hzL : z ∉ tsupport (Ψ : ℂ → ℂ) :=
      fun hm ↦ hzS (hL_sub (closure_minimal hΨ_supp hL_closed hm))
    have hev0 : (Ψ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hzL
    rw [divergenceCLM_apply, hev0.fderiv_eq, fderiv_const_apply (0 : ℂ),
      ContinuousLinearMap.toLinearMap_zero, map_zero]
  have hdiv_eq : EqOn (divergenceCLM φ) (fun z ↦ divergenceCLM Φ z + divergenceCLM Ψ z) S := by
    intro z (hz : t < u z)
    have hnhd : {w : ℂ | a + 2 * δ < u w} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (continuous_husimiDensity f)).mem_nhds (haδ.trans hz)
    have hev : (φ : ℂ → ℂ) =ᶠ[𝓝 z] (Φ : ℂ → ℂ) + (Ψ : ℂ → ℂ) := by
      filter_upwards [hnhd] with w (hw : a + 2 * δ < u w)
      have h1 : 1 ≤ (u w - (a + δ)) / δ := (one_le_div hδ).mpr (by linarith)
      have hχ1 : χ_low w = 1 := Real.smoothTransition.one_of_one_le h1
      change (φ : ℂ → ℂ) w = χ w • (φ : ℂ → ℂ) w + ψ w • (φ : ℂ → ℂ) w
      rw [← add_smul, show χ w + ψ w = 1 by simp [χ, ψ, hχ1], one_smul]
    have hΦd : DifferentiableAt ℝ (Φ : ℂ → ℂ) z := Φ.contDiff.differentiable (by simp) z
    have hΨd : DifferentiableAt ℝ (Ψ : ℂ → ℂ) z := Ψ.contDiff.differentiable (by simp) z
    rw [divergenceCLM_apply, hev.fderiv_eq, fderiv_add hΦd hΨd,
      ContinuousLinearMap.toLinearMap_add, map_add, ← divergenceCLM_apply, ← divergenceCLM_apply]
  have hΦ_int : IntegrableOn (divergenceCLM Φ) S volume :=
    ((divergenceCLM Φ).continuous.integrable_of_hasCompactSupport
      (divergenceCLM Φ).hasCompactSupport).integrableOn
  have hΨ_int : IntegrableOn (divergenceCLM Ψ) S volume :=
    ((divergenceCLM Ψ).continuous.integrable_of_hasCompactSupport
      (divergenceCLM Ψ).hasCompactSupport).integrableOn
  have heq_int : (∫ z in S, divergenceCLM φ z) = ∫ z in S, divergenceCLM Φ z := by
    rw [setIntegral_congr_fun hSm hdiv_eq, integral_add hΦ_int hΨ_int, hdivΨ_int, add_zero]
  rw [heq_int]
  exact le_iSup₂ (f := fun (Φ' : 𝓓(Ω, ℂ)) (_ : ∀ x, ‖Φ' x‖ ≤ 1) ↦
    ENNReal.ofReal (∫ x in S, divergenceCLM Φ' x)) Φ hΦ_norm

/-- Coarea and 2D Euclidean isoperimetric lower bound across an open Husimi level band. -/
private lemma coarea_isoperimetric_band_le (f : BargmannFockSpace α) {z_max : ℂ}
    (hmax : IsMaxOn (husimiDensity α f) univ z_max) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hbM : b < husimiDensity α f z_max) :
    (b - a) * (2 * Real.sqrt (Real.pi * volume.real {z : ℂ | b < husimiDensity α f z})) ≤
      ∫ z in {z : ℂ | a < husimiDensity α f z ∧ husimiDensity α f z < b},
        ‖fderiv ℝ (husimiDensity α f) z‖ := by
  let u := husimiDensity α f
  let Bnd : Set ℂ := {z : ℂ | a < u z ∧ u z < b}
  let Ω : Opens ℂ := ⟨Bnd,
    (isOpen_lt continuous_const (continuous_husimiDensity f)).inter
      (isOpen_lt (continuous_husimiDensity f) continuous_const)⟩
  have hM_pos : 0 < u z_max := (ha.trans hab).trans hbM
  have hμb_pos : 0 < volume.real {z : ℂ | b < u z} := by
    have hst := strictAntiOn_volume_real_husimiDensity_gt f z_max ⟨ha.trans hab, hbM.le⟩
      ⟨hM_pos, le_rfl⟩ hbM
    change volume.real {z : ℂ | u z_max < u z} < volume.real {z : ℂ | b < u z} at hst
    rwa [volume_real_husimiDensity_gt_eq_zero_of_isMaxOn f hmax le_rfl] at hst
  have hball_vol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    rw [measureReal_def, Complex.volume_ball]; simp
  have hiso : ∀ t ∈ Ioo a b,
      ENNReal.ofReal (2 * Real.sqrt (Real.pi * volume.real {z : ℂ | b < u z})) ≤
        TauCeti.perimeter volume Ω {z : ℂ | t < u z} := by
    intro t ht
    have ht_pos : 0 < t := ha.trans ht.1
    have hμt_ge : volume.real {z : ℂ | b < u z} ≤ volume.real {z : ℂ | t < u z} :=
      measureReal_mono (fun _ hz ↦ ht.2.trans hz) (volume_husimiDensity_gt_ne_top f ht_pos)
    have hvol_ne0 : volume {z : ℂ | t < u z} ≠ 0 := fun h0 ↦ by
      have hr : volume.real {z : ℂ | t < u z} = 0 := by simp [measureReal_def, h0]
      linarith
    have hiso_t := (isOpen_lt continuous_const (continuous_husimiDensity f)
      |>.measurableSet.nullMeasurableSet).ofReal_mul_volume_real_rpow_mul_le_perimeter
        (volume_husimiDensity_gt_ne_top f ht_pos) hvol_ne0
    rw [Complex.finrank_real_complex, Nat.cast_ofNat, hball_vol,
      show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul Real.pi_pos.le]
        at hiso_t
    exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans
      (hiso_t.trans (perimeter_top_le_perimeter_band f ha ht))
  have hlip : LocallyLipschitzOn Ω u :=
    ((contDiff_husimiDensity f).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
      |>.locallyLipschitz.locallyLipschitzOn
  have hcoarea := hlip.lintegral_perimeter_eq_setLIntegral_enorm_fderiv (μ := volume)
  have hgrad_cont : Continuous fun z : ℂ ↦ ‖fderiv ℝ u z‖ :=
    ((contDiff_husimiDensity f).continuous_fderiv (by simp)).norm
  have hgrad_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖) Bnd volume :=
    (hgrad_cont.continuousOn.integrableOn_compact
      (isCompact_husimiDensity_ge f ha)).mono_set fun _ hz ↦ hz.1.le
  have hrhs : (∫⁻ z in Ω, ‖fderiv ℝ u z‖ₑ) =
      ENNReal.ofReal (∫ z in Bnd, ‖fderiv ℝ u z‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgrad_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
    refine setLIntegral_congr_fun Ω.isOpen.measurableSet fun z _ ↦ ?_
    exact (eNorm_norm (fderiv ℝ u z)).symm.trans (Real.eNorm_of_nonneg (norm_nonneg _))
  have hlhs : ENNReal.ofReal ((b - a) * (2 * Real.sqrt (Real.pi * volume.real {z : ℂ | b < u z}))) ≤
      ∫⁻ t, TauCeti.perimeter volume Ω {z : ℂ | t < u z} := by
    calc ENNReal.ofReal ((b - a) * (2 * Real.sqrt (Real.pi * volume.real {z : ℂ | b < u z})))
        = ENNReal.ofReal (2 * Real.sqrt (Real.pi * volume.real {z : ℂ | b < u z})) *
            ENNReal.ofReal (b - a) := by
          rw [mul_comm (b - a), ENNReal.ofReal_mul (by positivity)]
      _ = ∫⁻ _ in Ioo a b,
            ENNReal.ofReal (2 * Real.sqrt (Real.pi * volume.real {z : ℂ | b < u z})) := by
          rw [setLIntegral_const, Real.volume_Ioo]
      _ ≤ ∫⁻ t in Ioo a b, TauCeti.perimeter volume Ω {z : ℂ | t < u z} :=
          setLIntegral_mono' measurableSet_Ioo hiso
      _ ≤ ∫⁻ t, TauCeti.perimeter volume Ω {z : ℂ | t < u z} :=
          setLIntegral_le_lintegral (Ioo a b) _
  rw [hcoarea, hrhs] at hlhs
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp hlhs

/-- Regularized divergence identity upper bound across an open Husimi level band. -/
private lemma divergence_band_upper_le (f : BargmannFockSpace α) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    (∫ z in {z : ℂ | a < husimiDensity α f z ∧ husimiDensity α f z < b},
        ‖fderiv ℝ (husimiDensity α f) z‖ ^ 2 / husimiDensity α f z) ≤
      4 * α * (b - a) * volume.real {z : ℂ | a < husimiDensity α f z} := by
  have hpos : 0 < α := hα.out
  let u := husimiDensity α f
  let Bnd : Set ℂ := {z : ℂ | a < u z ∧ u z < b}
  have hBnd_m : MeasurableSet Bnd :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet.inter
      (isOpen_lt (continuous_husimiDensity f) continuous_const).measurableSet
  choose η hη_s hη_nn hη_le1 hη_zero hη_one _ using fun k : ℕ ↦
    TauCeti.exists_contDiff_plateau
      (a := a + (b - a) / (8 * ((k : ℝ) + 1)))
      (b := b - (b - a) / (8 * ((k : ℝ) + 1)))
      (δ := (b - a) / (8 * ((k : ℝ) + 1)))
      (div_pos (sub_pos.mpr hab) (by positivity))
  let εs : ℕ → ℝ := fun k ↦ (b - a) / (8 * ((k : ℝ) + 1))
  have hεs_pos : ∀ k, 0 < εs k := fun k ↦ div_pos (sub_pos.mpr hab) (by positivity)
  have hstep : ∀ k : ℕ,
      (∫ z in Bnd, η k (u z) * (‖fderiv ℝ u z‖ ^ 2 / u z)) ≤
        4 * α * (b - a) * volume.real {z : ℂ | a < u z} := by
    intro k
    have hη_cs : ContDiff ℝ ∞ (η k) := hη_s k
    have hη_low : ∀ s ≤ a + εs k, η k s = 0 := fun s hs ↦
      hη_zero k s fun hm ↦ not_lt.mpr hs hm.1
    have hη_high : ∀ s, b - εs k ≤ s → η k s = 0 := fun s hs ↦
      hη_zero k s fun hm ↦ not_lt.mpr hs hm.2
    let Ψ : ℝ → ℝ := fun s ↦ ∫ τ in (a - 1)..s, η k τ
    have hΨ_deriv : ∀ s, HasDerivAt Ψ (η k s) s := fun s ↦
      (hη_cs.continuous.integral_hasStrictDerivAt (a - 1) s).hasDerivAt
    have hΨ_s : ContDiff ℝ ∞ Ψ := by
      refine contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hΨ_deriv s).differentiableAt, ?_⟩
      rwa [show deriv Ψ = η k from funext fun s ↦ (hΨ_deriv s).deriv]
    have hΨ_zero : ∀ s ≤ a + εs k, Ψ s = 0 := fun s hs ↦ by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_).trans
        intervalIntegral.integral_zero
      rcases le_total (a - 1) s with hle | hle
      · rw [uIcc_of_le hle] at hτ; exact hη_low τ (hτ.2.trans hs)
      · rw [uIcc_of_ge hle] at hτ; exact hη_low τ (hτ.2.trans (by linarith [hεs_pos k]))
    have hΨ_le : ∀ s, Ψ s ≤ (b - a) * (Ioi a).indicator 1 s := fun s ↦ by
      by_cases hsa : a < s
      · rw [indicator_of_mem hsa, Pi.one_apply, mul_one]
        have hi : ∀ x y, IntervalIntegrable (η k) volume x y :=
          fun x y ↦ hη_cs.continuous.intervalIntegrable x y
        have ha0 : ∫ τ in (a - 1)..a, η k τ = 0 := hΨ_zero a (by linarith [hεs_pos k])
        have hsplit : Ψ s = ∫ τ in a..s, η k τ := by
          dsimp only [Ψ]
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi (a - 1) a) (hi a s), ha0,
            zero_add]
        rw [hsplit]
        rcases le_or_gt s b with hsb | hsb
        · exact (intervalIntegral.integral_mono_on hsa.le (hi a s) intervalIntegrable_const
            fun τ _ ↦ hη_le1 k τ).trans (by simp [hsb])
        · have hhigh0 : ∫ τ in b..s, η k τ = 0 := by
            refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_).trans
              intervalIntegral.integral_zero
            rw [uIcc_of_le hsb.le] at hτ
            exact hη_high τ (by linarith [hτ.1, hεs_pos k])
          rw [← intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b s), hhigh0,
            add_zero]
          exact (intervalIntegral.integral_mono_on hab.le (hi a b) intervalIntegrable_const
            fun τ _ ↦ hη_le1 k τ).trans (by simp)
      · rw [hΨ_zero s (by linarith [not_lt.mp hsa, hεs_pos k]), indicator_of_notMem hsa, mul_zero]
    let W : ℂ → ℂ := fun z ↦ Ψ (u z) • husimiLogGrad α f z
    have hW_s : ContDiff ℝ ∞ W := by
      rw [contDiff_iff_contDiffAt]
      intro z₀
      rcases lt_or_ge (u z₀) (a + εs k) with hz₀ | hz₀
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt (continuous_husimiDensity f) continuous_const).mem_nhds hz₀]
          with z (hz : u z < a + εs k)
        simp [W, hΨ_zero (u z) hz.le]
      · have hfz₀ : f z₀ ≠ 0 := (husimiDensity_pos_iff f z₀).mp (by linarith [hεs_pos k])
        exact ((hΨ_s.comp (contDiff_husimiDensity f)).contDiffAt).smul
          ((contDiffOn_husimiLogGrad f).contDiffAt
            ((isOpen_ne_fun f.continuous continuous_const).mem_nhds hfz₀))
    let Kε : Set ℂ := {z : ℂ | a + εs k / 2 ≤ u z}
    have hKε_cpt : IsCompact Kε := isCompact_husimiDensity_ge f (by positivity)
    have hW_supp : Function.support W ⊆ Kε := fun z hz ↦ by
      by_contra hzK
      have hlt : u z < a + εs k / 2 := not_le.mp (show ¬ a + εs k / 2 ≤ u z from hzK)
      exact hz (by simp [W, hΨ_zero (u z) (by linarith [hεs_pos k])])
    let W_tf : 𝓓(⊤, ℂ) :=
      ⟨W, hW_s, .of_support_subset_isCompact hKε_cpt hW_supp, subset_univ _⟩
    have hdivW : ∀ z : ℂ,
        divergenceCLM W_tf z =
          η k (u z) * (‖fderiv ℝ u z‖ ^ 2 / u z) - 4 * α * Ψ (u z) := fun z ↦ by
      rcases lt_or_ge (u z) (a + εs k) with hz | hz
      · have hev : (W_tf : ℂ → ℂ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isOpen_lt (continuous_husimiDensity f) continuous_const).mem_nhds hz]
            with w (hw : u w < a + εs k)
          change W w = 0; simp [W, hΨ_zero (u w) hw.le]
        rw [divergenceCLM_apply, hev.fderiv_eq, fderiv_const_apply (0 : ℂ),
          ContinuousLinearMap.toLinearMap_zero, map_zero, hη_low (u z) hz.le,
          hΨ_zero (u z) hz.le]
        ring
      · have hu_pos : 0 < u z := by linarith [hεs_pos k]
        have hfz : f z ≠ 0 := (husimiDensity_pos_iff f z).mp hu_pos
        have hΨu : HasFDerivAt (fun w : ℂ ↦ Ψ (u w))
            (η k (u z) • (u z • innerSL ℝ (husimiLogGrad α f z))) z :=
          (hΨ_deriv (u z)).comp_hasFDerivAt z (hasFDerivAt_husimiDensity_of_ne_zero f hfz)
        rw [divergenceCLM_apply]
        change LinearMap.trace ℝ ℂ (fderiv ℝ W z : ℂ →ₗ[ℝ] ℂ) = _
        rw [TauCeti.trace_fderiv_smul hΨu.differentiableAt
          (hasFDerivAt_husimiLogGrad f hfz).differentiableAt,
          trace_fderiv_husimiLogGrad f hfz, hΨu.fderiv, norm_fderiv_husimiDensity_eq f hfz]
        simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
        field_simp [hu_pos.ne']; ring
    have hΨ_int : Integrable (fun z : ℂ ↦ Ψ (u z)) volume :=
      (hΨ_s.continuous.comp (continuous_husimiDensity f)).integrable_of_hasCompactSupport
        (.of_support_subset_isCompact hKε_cpt fun z hz ↦ by
          by_contra hzK
          have hlt : u z < a + εs k / 2 := not_le.mp (show ¬ a + εs k / 2 ≤ u z from hzK)
          exact hz (hΨ_zero (u z) (by linarith [hεs_pos k])))
    have hdiv_int : Integrable (divergenceCLM W_tf) volume :=
      (divergenceCLM W_tf).continuous.integrable_of_hasCompactSupport
        (divergenceCLM W_tf).hasCompactSupport
    have hBnd_eq : (∫ z in Bnd, η k (u z) * (‖fderiv ℝ u z‖ ^ 2 / u z)) =
        ∫ z : ℂ, (divergenceCLM W_tf z + 4 * α * Ψ (u z)) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        rw [mem_ofPred_eq, not_and_or, not_lt, not_lt] at hz
        rcases hz with h1 | h2
        · simp [hη_low (u z) (by linarith [hεs_pos k])]
        · simp [hη_high (u z) (by linarith [hεs_pos k])]]
      congr 1; ext z; rw [hdivW z]; ring
    have hind_int : Integrable (fun z : ℂ ↦
        (b - a) * {w : ℂ | a < u w}.indicator 1 z) volume := by
      have hi1 : Integrable ({w : ℂ | a < u w}.indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const (C := (1 : ℝ))
          (volume_husimiDensity_gt_ne_top f ha)).integrable_indicator
          (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet
      exact hi1.const_mul (b - a)
    have hmono_pt : ∀ z : ℂ, Ψ (u z) ≤ (b - a) * {w : ℂ | a < u w}.indicator 1 z := fun z ↦ by
      have h1 := hΨ_le (u z)
      by_cases hz : a < u z
      · have hL : (Ioi a).indicator (1 : ℝ → ℝ) (u z) = 1 := indicator_of_mem hz 1
        have hR : {w : ℂ | a < u w}.indicator (1 : ℂ → ℝ) z = 1 := indicator_of_mem hz 1
        rw [hL] at h1; rw [hR]; exact h1
      · have hL : (Ioi a).indicator (1 : ℝ → ℝ) (u z) = 0 := indicator_of_notMem hz 1
        have hR : {w : ℂ | a < u w}.indicator (1 : ℂ → ℝ) z = 0 := indicator_of_notMem hz 1
        rw [hL] at h1; rw [hR]; exact h1
    calc (∫ z in Bnd, η k (u z) * (‖fderiv ℝ u z‖ ^ 2 / u z))
        = (∫ z : ℂ, divergenceCLM W_tf z) + 4 * α * ∫ z : ℂ, Ψ (u z) := by
          rw [hBnd_eq, integral_add hdiv_int (hΨ_int.const_mul (4 * α)), integral_const_mul]
      _ = 4 * α * ∫ z : ℂ, Ψ (u z) := by
          rw [TestFunction.integral_divergenceCLM_eq_zero W_tf, zero_add]
      _ ≤ 4 * α * ∫ z : ℂ, (b - a) * {w : ℂ | a < u w}.indicator 1 z :=
          mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono hΨ_int hind_int hmono_pt)
            (by positivity)
      _ = 4 * α * (b - a) * volume.real {z : ℂ | a < u z} := by
          rw [integral_const_mul, integral_indicator_one
            (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet]
          ring
  let F : ℕ → ℂ → ℝ := fun k z ↦ η k (u z) * (‖fderiv ℝ u z‖ ^ 2 / u z)
  have hgrad_cont : Continuous fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2 :=
    (((contDiff_husimiDensity f).continuous_fderiv (by simp)).norm).pow 2
  have hdom_int : Integrable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2 / u z) (volume.restrict Bnd) :=
    ((hgrad_cont.continuousOn.div (continuous_husimiDensity f).continuousOn
      fun _ hz ↦ (ha.trans_le hz).ne').integrableOn_compact
      (isCompact_husimiDensity_ge f ha)).mono_set fun _ hz ↦ hz.1.le
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) (volume.restrict Bnd) := fun k ↦
    (((hη_s k).continuous.comp (continuous_husimiDensity f)).aestronglyMeasurable).mul
      hdom_int.aestronglyMeasurable
  have hF_bdd : ∀ k, ∀ᵐ z ∂volume.restrict Bnd, ‖F k z‖ ≤ ‖fderiv ℝ u z‖ ^ 2 / u z := fun k ↦ by
    filter_upwards [ae_restrict_mem hBnd_m] with z hz
    have hq_nn : 0 ≤ ‖fderiv ℝ u z‖ ^ 2 / u z := div_nonneg (sq_nonneg _) (ha.trans hz.1).le
    rw [Real.norm_of_nonneg (mul_nonneg (hη_nn k _) hq_nn)]
    exact mul_le_of_le_one_left hq_nn (hη_le1 k _)
  have hF_lim : ∀ᵐ z ∂volume.restrict Bnd,
      Tendsto (fun k ↦ F k z) atTop (𝓝 (‖fderiv ℝ u z‖ ^ 2 / u z)) := by
    filter_upwards [ae_restrict_mem hBnd_m] with z ⟨hza, hzb⟩
    refine tendsto_const_nhds.congr' ?_
    let m : ℝ := min (u z - a) (b - u z)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (4 * m))
    filter_upwards [eventually_ge_atTop N] with k hk
    have h2ε : 2 * εs k ≤ m := by
      have hk_gt : (b - a) / (4 * m) < (k : ℝ) + 1 :=
        hN.trans_le (by linarith [(Nat.cast_le (α := ℝ)).mpr hk])
      rw [div_lt_iff₀ (mul_pos (by norm_num) (lt_min (sub_pos.mpr hza) (sub_pos.mpr hzb)))] at hk_gt
      dsimp only [εs]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have hmem : u z ∈
        Icc (a + (b - a) / (8 * ((k : ℝ) + 1)) + (b - a) / (8 * ((k : ℝ) + 1)))
          (b - (b - a) / (8 * ((k : ℝ) + 1)) - (b - a) / (8 * ((k : ℝ) + 1))) :=
      ⟨by dsimp only [εs] at h2ε; linarith [min_le_left (u z - a) (b - u z)],
       by dsimp only [εs] at h2ε; linarith [min_le_right (u z - a) (b - u z)]⟩
    simp only [F, hη_one k (u z) hmem, one_mul]
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence _ hF_meas hdom_int hF_bdd hF_lim)
    (Eventually.of_forall hstep)

/-- Fundamental finite-difference inequality across an open Husimi level band `(a, b)` below `M`. -/
private lemma band_diff_div_le (f : BargmannFockSpace α) {z_max : ℂ}
    (hmax : IsMaxOn (husimiDensity α f) univ z_max) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hbM : b < husimiDensity α f z_max) :
    (b - a) / b ≤
      (α / Real.pi) *
        (volume.real {z : ℂ | a < husimiDensity α f z} /
          volume.real {z : ℂ | b < husimiDensity α f z}) *
        (volume.real {z : ℂ | a < husimiDensity α f z} -
          volume.real {z : ℂ | b < husimiDensity α f z}) := by
  have hpos : 0 < α := hα.out
  let u := husimiDensity α f
  let μ : ℝ → ℝ := fun t ↦ volume.real {z : ℂ | t < u z}
  let Bnd : Set ℂ := {z : ℂ | a < u z ∧ u z < b}
  have hBnd_m : MeasurableSet Bnd :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet.inter
      (isOpen_lt (continuous_husimiDensity f) continuous_const).measurableSet
  have hM_pos : 0 < u z_max := (ha.trans hab).trans hbM
  have hμb_pos : 0 < μ b := by
    have hst := strictAntiOn_volume_real_husimiDensity_gt f z_max ⟨ha.trans hab, hbM.le⟩
      ⟨hM_pos, le_rfl⟩ hbM
    change volume.real {z : ℂ | u z_max < u z} < μ b at hst
    rwa [volume_real_husimiDensity_gt_eq_zero_of_isMaxOn f hmax le_rfl] at hst
  have hμab_pos : 0 < μ a - μ b :=
    sub_pos.mpr (strictAntiOn_volume_real_husimiDensity_gt f z_max ⟨ha, (hab.trans hbM).le⟩
      ⟨ha.trans hab, hbM.le⟩ hab)
  have hμa_pos : 0 < μ a := by linarith
  have hb_pos : 0 < b := ha.trans hab
  let A : ℝ := 4 * α * (b - a) * μ a
  let B : ℝ := b * (μ a - μ b)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  let s : ℝ := Real.sqrt A
  let r : ℝ := Real.sqrt B
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hA_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hB_pos
  have hgrad_cont : Continuous fun z : ℂ ↦ ‖fderiv ℝ u z‖ :=
    ((contDiff_husimiDensity f).continuous_fderiv (by simp)).norm
  have hgrad_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖) Bnd volume :=
    (hgrad_cont.continuousOn.integrableOn_compact
      (isCompact_husimiDensity_ge f ha)).mono_set fun _ hz ↦ hz.1.le
  have hdom_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2 / u z) Bnd volume :=
    (((hgrad_cont.pow 2).continuousOn.div (continuous_husimiDensity f).continuousOn
      fun _ hz ↦ (ha.trans_le hz).ne').integrableOn_compact
      (isCompact_husimiDensity_ge f ha)).mono_set fun _ hz ↦ hz.1.le
  have hBnd_fin : volume Bnd ≠ (∞ : ℝ≥0∞) :=
    ne_top_of_le_ne_top (volume_husimiDensity_gt_ne_top f ha) (measure_mono fun _ hz ↦ hz.1)
  have hpt : ∀ z ∈ Bnd,
      2 * r * s * ‖fderiv ℝ u z‖ ≤ B * (‖fderiv ℝ u z‖ ^ 2 / u z) + A * b := by
    intro z ⟨hza, hzb⟩
    have hu_pos : 0 < u z := ha.trans hza
    have hrs : r ^ 2 = B ∧ s ^ 2 = A := ⟨Real.sq_sqrt hB_pos.le, Real.sq_sqrt hA_pos.le⟩
    have hmul : 2 * r * s * ‖fderiv ℝ u z‖ * u z ≤ B * ‖fderiv ℝ u z‖ ^ 2 + A * (u z) ^ 2 := by
      nlinarith [hrs.1, hrs.2, sq_nonneg (r * ‖fderiv ℝ u z‖ - s * u z)]
    have hdiv : 2 * r * s * ‖fderiv ℝ u z‖ ≤ B * (‖fderiv ℝ u z‖ ^ 2 / u z) + A * u z := by
      calc 2 * r * s * ‖fderiv ℝ u z‖
          = (2 * r * s * ‖fderiv ℝ u z‖ * u z) / u z := by field_simp [hu_pos.ne']
        _ ≤ (B * ‖fderiv ℝ u z‖ ^ 2 + A * (u z) ^ 2) / u z := by gcongr
        _ = B * (‖fderiv ℝ u z‖ ^ 2 / u z) + A * u z := by field_simp [hu_pos.ne']
    nlinarith
  have hrhs_int : IntegrableOn (fun z : ℂ ↦ B * (‖fderiv ℝ u z‖ ^ 2 / u z) + A * b) Bnd volume :=
    Integrable.add (hdom_int.const_mul B) (integrableOn_const (C := A * b) hBnd_fin)
  have hcs_lin : 2 * r * s * (∫ z in Bnd, ‖fderiv ℝ u z‖) ≤ 2 * r ^ 2 * s ^ 2 := by
    calc 2 * r * s * (∫ z in Bnd, ‖fderiv ℝ u z‖)
        = ∫ z in Bnd, 2 * r * s * ‖fderiv ℝ u z‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ z in Bnd, (B * (‖fderiv ℝ u z‖ ^ 2 / u z) + A * b) :=
          setIntegral_mono_on (hgrad_int.const_mul _) hrhs_int hBnd_m hpt
      _ = B * (∫ z in Bnd, ‖fderiv ℝ u z‖ ^ 2 / u z) + A * b * volume.real Bnd := by
          rw [integral_add (hdom_int.const_mul B) (integrableOn_const (C := A * b) hBnd_fin),
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (volume.real Bnd)]
      _ ≤ B * A + A * B := by
          rw [volume_real_husimiDensity_Ioo_eq_sub f ha hab,
            show A * b * (μ a - μ b) = A * B by dsimp only [B]; ring]
          have hdiv_le : (∫ z in Bnd, ‖fderiv ℝ u z‖ ^ 2 / u z) ≤ A :=
            divergence_band_upper_le f ha hab
          exact add_le_add (mul_le_mul_of_nonneg_left hdiv_le hB_pos.le) le_rfl
      _ = 2 * r ^ 2 * s ^ 2 := by
          rw [Real.sq_sqrt hB_pos.le, Real.sq_sqrt hA_pos.le]; ring
  have hint_le : (∫ z in Bnd, ‖fderiv ℝ u z‖) ≤ r * s := by
    have hpos_rs : 0 < 2 * r * s := by positivity
    nlinarith
  have hco := coarea_isoperimetric_band_le f hmax ha hab hbM
  have hsq_both :
      ((b - a) * (2 * Real.sqrt (Real.pi * μ b))) ^ 2 ≤ A * B := by
    calc ((b - a) * (2 * Real.sqrt (Real.pi * μ b))) ^ 2
        ≤ (∫ z in Bnd, ‖fderiv ℝ u z‖) ^ 2 := pow_le_pow_left₀ (by positivity) hco 2
      _ ≤ (r * s) ^ 2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hint_le 2
      _ = A * B := by rw [mul_pow, Real.sq_sqrt hB_pos.le, Real.sq_sqrt hA_pos.le, mul_comm]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq_both
  dsimp only [A, B] at hsq_both
  have h1 : (b - a) * (Real.pi * μ b) ≤ α * μ a * (μ a - μ b) * b := by
    have h4 : 4 * ((b - a) * (Real.pi * μ b)) ≤ 4 * (α * μ a * (μ a - μ b) * b) := by nlinarith
    linarith
  have h2 : (b - a) ≤ (α * μ a * (μ a - μ b) * b) / (Real.pi * μ b) :=
    (le_div_iff₀ (mul_pos Real.pi_pos hμb_pos)).mpr h1
  have h3 : (b - a) / b ≤ ((α * μ a * (μ a - μ b) * b) / (Real.pi * μ b)) / b :=
    div_le_div_of_nonneg_right h2 hb_pos.le
  refine h3.trans_eq ?_
  dsimp only [μ, u]
  have hμb_ne : volume.real {z : ℂ | b < husimiDensity α f z} ≠ 0 := hμb_pos.ne'
  field_simp [hb_pos.ne', hμb_ne, Real.pi_pos.ne']

/-- Logarithmic level-measure inequality for the Husimi superlevel distribution: for every global
maximizer `z_max` of `husimiDensity α f` (`f ≠ 0`) and `0 < t₁ < t₂ ≤ husimiDensity α f z_max`,
`log (t₂ / t₁) ≤ (α / π) * (μ t₁ - μ t₂)`. -/
theorem log_div_le_mul_sub_volume_real_husimiDensity_gt {f : BargmannFockSpace α}
    {z_max : ℂ} (hmax : IsMaxOn (husimiDensity α f) univ z_max) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ husimiDensity α f z_max) :
    Real.log (t₂ / t₁) ≤
      (α / Real.pi) *
        (volume.real {z : ℂ | t₁ < husimiDensity α f z} -
          volume.real {z : ℂ | t₂ < husimiDensity α f z}) := by
  have hpos : 0 < α := hα.out
  let u := husimiDensity α f
  let μ : ℝ → ℝ := fun t ↦ volume.real {z : ℂ | t < u z}
  have hstrict : ∀ s₂ : ℝ, t₁ < s₂ → s₂ < u z_max →
      Real.log (s₂ / t₁) ≤ (α / Real.pi) * (μ t₁ - μ s₂) := by
    intro s₂ hs₁₂ hs₂M
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hM_pos : 0 < u z_max := (ht₁.trans hs₁₂).trans hs₂M
    have hμs₂_pos : 0 < μ s₂ := by
      have hst := strictAntiOn_volume_real_husimiDensity_gt f z_max ⟨ht₁.trans hs₁₂, hs₂M.le⟩
        ⟨hM_pos, le_rfl⟩ hs₂M
      change volume.real {z : ℂ | u z_max < u z} < μ s₂ at hst
      rwa [volume_real_husimiDensity_gt_eq_zero_of_isMaxOn f hmax le_rfl] at hst
    have hμ_diff_nn : 0 ≤ μ t₁ - μ s₂ :=
      sub_nonneg.mpr ((strictAntiOn_volume_real_husimiDensity_gt f z_max ⟨ht₁, (hs₁₂.trans hs₂M).le⟩
        ⟨ht₁.trans hs₁₂, hs₂M.le⟩ hs₁₂).le)
    let η : ℝ := (ε / 2) / ((α / Real.pi) * (μ t₁ - μ s₂) + 1)
    have hη_pos : 0 < η := div_pos (half_pos hε) (by positivity)
    have hη_err : (α / Real.pi) * η * (μ t₁ - μ s₂) ≤ ε / 2 := by
      dsimp only [η]
      calc (α / Real.pi) * ((ε / 2) / ((α / Real.pi) * (μ t₁ - μ s₂) + 1)) * (μ t₁ - μ s₂)
          = (ε / 2) * (((α / Real.pi) * (μ t₁ - μ s₂)) /
              ((α / Real.pi) * (μ t₁ - μ s₂) + 1)) := by ring
        _ ≤ (ε / 2) * 1 := by
            gcongr
            exact (div_le_one (by positivity)).mpr (by linarith)
        _ = ε / 2 := mul_one _
    have hunif : UniformContinuousOn μ (Icc t₁ s₂) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        ((continuousOn_volume_real_husimiDensity_gt f).mono fun x hx ↦ ht₁.trans_le hx.1)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp hunif (η * μ s₂) (mul_pos hη_pos hμs₂_pos)
    obtain ⟨N₀, hN₀⟩ :=
      exists_nat_gt (max ((s₂ - t₁) / δ) ((s₂ - t₁) ^ 2 / ((ε / 2) * t₁ ^ 2)))
    let N : ℕ := N₀ + 1
    have hN_pos : 0 < (N : ℝ) := by positivity
    have hstep_δ : (s₂ - t₁) / N < δ := by
      have hgt : (s₂ - t₁) / δ < N :=
        (le_max_left _ _).trans_lt (hN₀.trans (by dsimp only [N]; push_cast; linarith))
      rwa [div_lt_iff₀ hN_pos, ← div_lt_iff₀' hδ_pos]
    have hstep_err : (s₂ - t₁) ^ 2 / (N * t₁ ^ 2) ≤ ε / 2 := by
      have hgt : (s₂ - t₁) ^ 2 / ((ε / 2) * t₁ ^ 2) < N :=
        (le_max_right _ _).trans_lt (hN₀.trans (by dsimp only [N]; push_cast; linarith))
      rw [div_lt_iff₀ (by positivity)] at hgt
      rw [div_le_iff₀ (by positivity)]
      linarith
    let s : ℕ → ℝ := fun k ↦ t₁ + (k : ℝ) * ((s₂ - t₁) / N)
    have hs0 : s 0 = t₁ := by simp [s]
    have hsN : s N = s₂ := by dsimp only [s]; rw [mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel]
    have hterm : ∀ k ∈ Finset.range N,
        Real.log (s (k + 1)) - Real.log (s k) ≤
          (α / Real.pi) * (1 + η) * (μ (s k) - μ (s (k + 1))) +
            ((s₂ - t₁) / N) ^ 2 / t₁ ^ 2 := by
      intro k hk
      have hk_lt : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      have hsk_ge : t₁ ≤ s k := le_add_of_nonneg_right (by positivity)
      have hsk_pos : 0 < s k := ht₁.trans_le hsk_ge
      have hsk_diff : s (k + 1) - s k = (s₂ - t₁) / N := by dsimp only [s]; push_cast; ring
      have hsk_lt : s k < s (k + 1) := by linarith [div_pos (sub_pos.mpr hs₁₂) hN_pos]
      have hsk1_le : s (k + 1) ≤ s₂ := by
        dsimp only [s]
        have hmul : ((k + 1 : ℕ) : ℝ) * ((s₂ - t₁) / N) ≤ s₂ - t₁ := by
          rw [Nat.cast_add, Nat.cast_one, mul_div_assoc', div_le_iff₀ hN_pos]
          nlinarith [sub_pos.mpr hs₁₂]
        linarith
      have hsk1_pos : 0 < s (k + 1) := ht₁.trans (hsk_ge.trans_lt hsk_lt)
      have hband := band_diff_div_le f hmax hsk_pos hsk_lt (hsk1_le.trans_lt hs₂M)
      have hμ_ge : μ s₂ ≤ μ (s (k + 1)) := by
        rcases hsk1_le.eq_or_lt with heq | hlt
        · rw [heq]
        · exact (strictAntiOn_volume_real_husimiDensity_gt f z_max
            ⟨hsk1_pos, (hlt.trans hs₂M).le⟩ ⟨ht₁.trans hs₁₂, hs₂M.le⟩ hlt).le
      have hμ_osc : μ (s k) - μ (s (k + 1)) ≤ η * μ (s (k + 1)) := by
        have hd : dist (μ (s k)) (μ (s (k + 1))) < η * μ s₂ :=
          hδ (s k) ⟨hsk_ge, hsk_lt.le.trans hsk1_le⟩ (s (k + 1)) ⟨hsk_ge.trans hsk_lt.le, hsk1_le⟩
            (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hsk_lt), hsk_diff];
                exact hstep_δ)
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2, mul_le_mul_of_nonneg_left hμ_ge hη_pos.le]
      have hratio : μ (s k) / μ (s (k + 1)) ≤ 1 + η := by
        rw [div_le_iff₀ (hμs₂_pos.trans_le hμ_ge)]; linarith
      have hμk_nn : 0 ≤ μ (s k) - μ (s (k + 1)) :=
        sub_nonneg.mpr ((strictAntiOn_volume_real_husimiDensity_gt f z_max
          ⟨hsk_pos, (hsk_lt.le.trans hsk1_le).trans hs₂M.le⟩
          ⟨hsk1_pos, hsk1_le.trans hs₂M.le⟩ hsk_lt).le)
      have hlog_le : Real.log (s (k + 1)) - Real.log (s k) ≤
          (s (k + 1) - s k) / s (k + 1) + ((s₂ - t₁) / N) ^ 2 / t₁ ^ 2 := by
        rw [← Real.log_div hsk1_pos.ne' hsk_pos.ne']
        have hl1 := Real.log_le_sub_one_of_pos (div_pos hsk1_pos hsk_pos)
        have hdiff_alg : s (k + 1) / s k - 1 - (s (k + 1) - s k) / s (k + 1) =
            (s (k + 1) - s k) ^ 2 / (s k * s (k + 1)) := by
          field_simp [hsk_pos.ne', hsk1_pos.ne']
        have hfrac : (s (k + 1) - s k) ^ 2 / (s k * s (k + 1)) ≤
            ((s₂ - t₁) / N) ^ 2 / t₁ ^ 2 := by
          rw [hsk_diff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ht₁)
            (by rw [sq]; exact mul_le_mul hsk_ge (hsk_ge.trans hsk_lt.le) ht₁.le hsk_pos.le)
        linarith
      have hband' : (s (k + 1) - s k) / s (k + 1) ≤
          (α / Real.pi) * (1 + η) * (μ (s k) - μ (s (k + 1))) :=
        hband.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hratio (by positivity)) hμk_nn)
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_range_sub (fun k ↦ Real.log (s k)) N, hsN, hs0,
      ← Real.log_div (ht₁.trans hs₁₂).ne' ht₁.ne', Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have htele : ∑ k ∈ Finset.range N, (μ (s k) - μ (s (k + 1))) = μ t₁ - μ s₂ := by
      have ht' := Finset.sum_range_sub (fun k ↦ -μ (s k)) N
      simp only [neg_sub_neg] at ht'
      rw [ht', hsN, hs0]
    rw [htele, show (N : ℝ) * (((s₂ - t₁) / N) ^ 2 / t₁ ^ 2) = (s₂ - t₁) ^ 2 / (N * t₁ ^ 2) by
      field_simp [hN_pos.ne', ht₁.ne']] at hsum
    linarith
  rcases ht₂.eq_or_lt with rfl | ht₂_lt
  · let seq : ℕ → ℝ := fun n ↦ t₁ + (1 - 1 / ((n : ℝ) + 2)) * (u z_max - t₁)
    have hseq_lim : Tendsto seq atTop (𝓝 (u z_max)) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (_root_.tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring
      have h1 : Tendsto (fun n : ℕ ↦ t₁ + (1 - 1 / ((n : ℝ) + 2)) * (u z_max - t₁)) atTop
          (𝓝 (t₁ + (1 - 0) * (u z_max - t₁))) :=
        ((tendsto_const_nhds (x := (1 : ℝ)).sub h0).mul_const (u z_max - t₁)).const_add t₁
      simpa only [sub_zero, one_mul, add_sub_cancel] using h1
    have hM_pos : 0 < u z_max := ht₁.trans ht₁₂
    have hlhs_lim : Tendsto (fun n ↦ Real.log (seq n / t₁)) atTop (𝓝 (Real.log (u z_max / t₁))) :=
      ((Real.continuousAt_log (div_pos hM_pos ht₁).ne').tendsto).comp (hseq_lim.div_const t₁)
    have hrhs_lim : Tendsto (fun n ↦ (α / Real.pi) * (μ t₁ - μ (seq n))) atTop
        (𝓝 ((α / Real.pi) * (μ t₁ - μ (u z_max)))) := by
      have hμ_at : ContinuousAt μ (u z_max) :=
        (continuousOn_volume_real_husimiDensity_gt f).continuousAt (Ioi_mem_nhds hM_pos)
      exact (tendsto_const_nhds.sub (hμ_at.tendsto.comp hseq_lim)).const_mul (α / Real.pi)
    refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun n ↦ ?_)
    have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hfrac_lt1 : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact hstrict (seq n)
      (lt_add_of_pos_right t₁ (mul_pos (by linarith) (sub_pos.mpr ht₁₂)))
      (by dsimp only [seq]; nlinarith [sub_pos.mpr ht₁₂])
  · exact hstrict t₂ ht₁₂ ht₂_lt

/-- For every nonzero `f : BargmannFockSpace α`, the superlevel measure
`volume.real {z : ℂ | t < husimiDensity α f z}` diverges to `+∞` as `t → 0⁺`. -/
theorem tendsto_volume_real_husimiDensity_gt_nhdsGT_zero {f : BargmannFockSpace α} (hf : f ≠ 0) :
    Tendsto (fun t : ℝ ↦ volume.real {z : ℂ | t < husimiDensity α f z}) (𝓝[>] 0) atTop := by
  have hpos : 0 < α := hα.out
  obtain ⟨z_max, hmax, hM_pos⟩ := exists_isMaxOn_husimiDensity hf
  let M : ℝ := husimiDensity α f z_max
  have hlog_atTop : Tendsto (fun t : ℝ ↦ (Real.pi / α) * (Real.log M - Real.log t))
      (𝓝[>] 0) atTop := by
    have hneg : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact ((tendsto_atTop_add_const_left _ (Real.log M) hneg).const_mul_atTop'
      (div_pos Real.pi_pos hpos)).congr fun t ↦ by ring
  refine tendsto_atTop_mono' _ ?_ hlog_atTop
  filter_upwards [Ioo_mem_nhdsGT hM_pos] with t ⟨ht0, htM⟩
  have hineq := log_div_le_mul_sub_volume_real_husimiDensity_gt hmax ht0 htM le_rfl
  rw [volume_real_husimiDensity_gt_eq_zero_of_isMaxOn f hmax le_rfl, sub_zero,
    Real.log_div hM_pos.ne' ht0.ne'] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (div_pos Real.pi_pos hpos).le
  rw [← mul_assoc] at hmul
  rw [show Real.pi / α * (α / Real.pi) = 1 by field_simp [Real.pi_pos.ne', hpos.ne'],
    one_mul] at hmul
  simpa only [M, div_mul_eq_mul_div] using hmul

/-! ### 2. Nicola–Tilli Faber–Krahn Inequality and Coherent-State Saturation -/

private lemma exists_husimiDensity_level_of_pos {f : BargmannFockSpace α} {z_max : ℂ}
    (hf : f ≠ 0) (hmax : IsMaxOn (husimiDensity α f) univ z_max)
    (hM_pos : 0 < husimiDensity α f z_max) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ t₀ ∈ Ioo 0 (husimiDensity α f z_max),
      volume.real {z : ℂ | t₀ < husimiDensity α f z} = s₀ := by
  let M : ℝ := husimiDensity α f z_max
  let μ : ℝ → ℝ := fun t ↦ volume.real {z : ℂ | t < husimiDensity α f z}
  have hev := (tendsto_volume_real_husimiDensity_gt_nhdsGT_zero hf).eventually_gt_atTop s₀
  obtain ⟨t₁, ht₁_s, ht₁_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT hM_pos)).exists
  have hcont : ContinuousOn μ (Icc t₁ M) :=
    (continuousOn_volume_real_husimiDensity_gt f).mono fun x hx ↦ ht₁_Ioo.1.trans_le hx.1
  have hμM : μ M = 0 := volume_real_husimiDensity_gt_eq_zero_of_isMaxOn f hmax le_rfl
  obtain ⟨t₀, ht₀_Icc, ht₀_eq⟩ :=
    intermediate_value_Icc' ht₁_Ioo.2.le hcont ⟨by rw [hμM]; exact hs₀.le, ht₁_s.le⟩
  have ht₀_ne : t₀ ≠ M := fun hEq ↦ hs₀.ne (by rw [← ht₀_eq, hEq, hμM])
  exact ⟨t₀, ⟨ht₁_Ioo.1.trans_le ht₀_Icc.1, lt_of_le_of_ne ht₀_Icc.2 ht₀_ne⟩, ht₀_eq⟩

private lemma bathtub_setIntegral_husimiDensity_le (f : BargmannFockSpace α) {Ω : Set ℂ}
    (hΩ_m : NullMeasurableSet Ω volume) (hΩ_fin : volume Ω ≠ (∞ : ℝ≥0∞)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hvol_eq : volume.real Ω = volume.real {z : ℂ | t₀ < husimiDensity α f z}) :
    (∫ z in Ω, husimiDensity α f z) ≤
      ∫ z in {z : ℂ | t₀ < husimiDensity α f z}, husimiDensity α f z := by
  let u := husimiDensity α f
  let S : Set ℂ := {z : ℂ | t₀ < u z}
  let Ω' : Set ℂ := toMeasurable volume Ω
  have hΩ'_m : MeasurableSet Ω' := measurableSet_toMeasurable volume Ω
  have hSm : MeasurableSet S :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet
  have hΩ'_fin : volume Ω' ≠ (∞ : ℝ≥0∞) := by rwa [measure_toMeasurable]
  have hΩ'_vol : volume.real Ω' = volume.real S := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def, hvol_eq]
  have hpt : ∀ z : ℂ, Ω'.indicator (fun w ↦ u w - t₀) z ≤ S.indicator (fun w ↦ u w - t₀) z := by
    intro z
    by_cases hzS : t₀ < u z <;> by_cases hzΩ : z ∈ Ω' <;>
      simp [S, hzS, hzΩ] <;> linarith
  have hΩ'_int : Integrable (Ω'.indicator (fun w ↦ u w - t₀)) volume :=
    ((integrable_husimiDensity f).integrableOn.sub
      (integrableOn_const hΩ'_fin)).integrable_indicator
      hΩ'_m
  have hS_int : Integrable (S.indicator (fun w ↦ u w - t₀)) volume :=
    ((integrable_husimiDensity f).integrableOn.sub
      (integrableOn_const (volume_husimiDensity_gt_ne_top f ht₀))).integrable_indicator hSm
  have hineq := integral_mono hΩ'_int hS_int hpt
  rw [integral_indicator hΩ'_m, integral_indicator hSm,
    integral_sub (integrable_husimiDensity f).integrableOn (integrableOn_const hΩ'_fin),
    integral_sub (integrable_husimiDensity f).integrableOn
      (integrableOn_const (volume_husimiDensity_gt_ne_top f ht₀)),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hΩ'_vol,
    setIntegral_congr_set hΩ_m.toMeasurable_ae_eq] at hineq
  linarith

private lemma map_volume_restrict_husimiDensity_pos {f : BargmannFockSpace α} {z_max : ℂ}
    (hf : f ≠ 0) (hmax : IsMaxOn (husimiDensity α f) univ z_max)
    (hM_pos : 0 < husimiDensity α f z_max) :
    (volume.restrict {z : ℂ | 0 < husimiDensity α f z}).map
        (fun z ↦ volume.real {w : ℂ | husimiDensity α f z < husimiDensity α f w}) =
      volume.restrict (Ici (0 : ℝ)) := by
  let u := husimiDensity α f
  let Upos : Set ℂ := {z : ℂ | 0 < u z}
  let μ : ℝ → ℝ := fun t ↦ volume.real {w : ℂ | t < u w}
  let T : ℂ → ℝ := fun z ↦ μ (u z)
  have hUpos_m : MeasurableSet Upos :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet
  have hT_aem : AEMeasurable T (volume.restrict Upos) :=
    ((continuousOn_volume_real_husimiDensity_gt f).comp (continuous_husimiDensity f).continuousOn
      fun _ hz ↦ hz).aemeasurable hUpos_m
  symm
  refine Measure.ext_of_Iic' (volume.restrict (Ici (0 : ℝ)))
    ((volume.restrict Upos).map T) (fun a ↦ ?_) (fun a ↦ ?_)
  · rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ici, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  · rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ici, Real.volume_Icc, sub_zero,
      Measure.map_apply_of_aemeasurable hT_aem measurableSet_Iic, Measure.restrict_apply' hUpos_m]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [ENNReal.ofReal_of_nonpos ha.le]
      have hemp : T ⁻¹' Iic a ∩ Upos = ∅ := by
        ext z
        simp only [T, μ, mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          not_and]
        intro hle _
        linarith [measureReal_nonneg (μ := volume) (s := {w : ℂ | u z < u w})]
      rw [hemp, measure_empty]
    · rw [ENNReal.ofReal_zero]
      have hsub : T ⁻¹' Iic 0 ∩ Upos ⊆ {z : ℂ | u z = u z_max} := by
        rintro z ⟨hz_le, hz_pos⟩
        rcases (hmax (mem_univ z)).eq_or_lt with heq | hlt
        · exact heq
        · have hst := strictAntiOn_volume_real_husimiDensity_gt f z_max ⟨hz_pos, hlt.le⟩
            ⟨hM_pos, le_rfl⟩ hlt
          change volume.real {w : ℂ | u z_max < u w} < μ (u z) at hst
          rw [volume_real_husimiDensity_gt_eq_zero_of_isMaxOn f hmax le_rfl] at hst
          exact False.elim (not_lt.mpr hz_le hst)
      exact (le_antisymm ((measure_mono hsub).trans_eq
        (volume_husimiDensity_eq_zero f hM_pos)) zero_le).symm
    · obtain ⟨t_a, ht_a_Ioo, ht_a_eq⟩ := exists_husimiDensity_level_of_pos hf hmax hM_pos ha
      have hset : T ⁻¹' Iic a ∩ Upos = {z : ℂ | t_a ≤ u z} := by
        ext z; simp only [T, mem_inter_iff, mem_preimage, mem_Iic, Upos, mem_ofPred_eq]
        refine ⟨fun ⟨_hz_le, hz_pos⟩ ↦ ?_, fun hge ↦ ⟨?_, ht_a_Ioo.1.trans_le hge⟩⟩
        · by_contra hlt
          have hgt_μ : a < μ (u z) := by
            rw [← ht_a_eq]
            exact strictAntiOn_volume_real_husimiDensity_gt f z_max ⟨hz_pos, hmax (mem_univ z)⟩
              ⟨ht_a_Ioo.1, ht_a_Ioo.2.le⟩ (not_le.mp hlt)
          linarith
        · rw [← ht_a_eq]
          exact measureReal_mono (fun _ hw ↦ hge.trans_lt hw)
            (volume_husimiDensity_gt_ne_top f ht_a_Ioo.1)
      have hunion : {z : ℂ | t_a ≤ u z} = {z : ℂ | t_a < u z} ∪ {z : ℂ | u z = t_a} := by
        ext z; simp [le_iff_lt_or_eq, eq_comm]
      rw [hset, hunion,
        measure_union (Set.disjoint_left.mpr fun _ (h1 : t_a < u _) (h2 : u _ = t_a) ↦ h1.ne' h2)
          (isClosed_eq (continuous_husimiDensity f) continuous_const).measurableSet,
        volume_husimiDensity_eq_zero f ht_a_Ioo.1, add_zero, ← ht_a_eq, measureReal_def,
        ENNReal.ofReal_toReal (volume_husimiDensity_gt_ne_top f ht_a_Ioo.1)]

/-- Unit-norm **Nicola–Tilli Faber–Krahn inequality** on `BargmannFockSpace α`: for every
`f : BargmannFockSpace α` with `‖f‖ = 1` and every planar Lebesgue null-measurable set `Ω : Set ℂ`
with `volume Ω ≠ ∞`,
`∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α ≤ 1 - exp (-(α / π) * volume.real Ω)`. -/
theorem setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one {f : BargmannFockSpace α}
    (hf : ‖f‖ = 1) {Ω : Set ℂ} (hΩ_m : NullMeasurableSet Ω volume)
    (hΩ_fin : volume Ω ≠ (∞ : ℝ≥0∞)) :
    (∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) ≤
      1 - Real.exp (-(α / Real.pi) * volume.real Ω) := by
  have hpos : 0 < α := hα.out
  rw [← setIntegral_husimiDensity_eq f Ω]
  rcases eq_or_ne (volume Ω) 0 with hΩ0 | hΩ0
  · have hreal0 : volume.real Ω = 0 := by simp [measureReal_def, hΩ0]
    rw [Measure.restrict_eq_zero.mpr hΩ0, integral_zero_measure, hreal0, mul_zero, Real.exp_zero,
      sub_self]
  have hf_ne0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  let u := husimiDensity α f
  let Upos : Set ℂ := {z : ℂ | 0 < u z}
  let μ : ℝ → ℝ := fun t ↦ volume.real {w : ℂ | t < u w}
  let T : ℂ → ℝ := fun z ↦ μ (u z)
  let s₀ : ℝ := volume.real Ω
  have hs₀_pos : 0 < s₀ := ENNReal.toReal_pos hΩ0 hΩ_fin
  obtain ⟨z_max, hmax, hM_pos⟩ := exists_isMaxOn_husimiDensity hf_ne0
  obtain ⟨t₀, ht₀_Ioo, ht₀_eq⟩ := exists_husimiDensity_level_of_pos hf_ne0 hmax hM_pos hs₀_pos
  have hbath : (∫ z in Ω, u z) ≤ ∫ z in {z : ℂ | t₀ < u z}, u z :=
    bathtub_setIntegral_husimiDensity_le f hΩ_m hΩ_fin ht₀_Ioo.1 ht₀_eq.symm
  let Shi : Set ℂ := {z : ℂ | t₀ < u z}
  let Slo : Set ℂ := {z : ℂ | 0 < u z ∧ u z < t₀}
  have hUpos_m : MeasurableSet Upos :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet
  have hShi_m : MeasurableSet Shi :=
    (isOpen_lt continuous_const (continuous_husimiDensity f)).measurableSet
  have hSlo_m : MeasurableSet Slo :=
    hUpos_m.inter (isOpen_lt (continuous_husimiDensity f) continuous_const).measurableSet
  have hI_sum : (∫ z in Shi, u z) + (∫ z in Slo, u z) = 1 := by
    have hU_tot : (∫ z in Upos, u z) = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦
        le_antisymm (not_lt.mp hz) (husimiDensity_nonneg f z),
        (integral_husimiDensity_eq_norm_sq f), hf, one_pow]
    let Seq : Set ℂ := {z : ℂ | u z = t₀}
    have hSeq_m : MeasurableSet Seq :=
      (isClosed_eq (continuous_husimiDensity f) continuous_const).measurableSet
    have hpart : Upos = Slo ∪ (Seq ∪ Shi) := by
      ext z; simp only [Upos, Slo, Seq, Shi, mem_ofPred_eq, mem_union]
      refine ⟨fun hz0 ↦ ?_, ?_⟩
      · rcases lt_trichotomy (u z) t₀ with hlt | rfl | hgt
        · exact Or.inl ⟨hz0, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hgt)
      · rintro (⟨hz0, -⟩ | rfl | hgt); exacts [hz0, ht₀_Ioo.1, ht₀_Ioo.1.trans hgt]
    have hd1 : Disjoint Slo (Seq ∪ Shi) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h2 with hz2 | hz2
      · exact (h1.2 : u _ < t₀).ne hz2
      · exact ((h1.2 : u _ < t₀).trans hz2).false
    have hd2 : Disjoint Seq Shi :=
      Set.disjoint_left.mpr fun _ (h1 : u _ = t₀) (h2 : t₀ < u _) ↦ h2.ne' h1
    have hSeq_int0 : (∫ z in Seq, u z) = 0 := by
      rw [Measure.restrict_eq_zero.mpr (volume_husimiDensity_eq_zero f ht₀_Ioo.1),
        integral_zero_measure]
    rw [hpart, setIntegral_union hd1 (hSeq_m.union hShi_m)
      (integrable_husimiDensity f).integrableOn (integrable_husimiDensity f).integrableOn,
      setIntegral_union hd2 hShi_m (integrable_husimiDensity f).integrableOn
        (integrable_husimiDensity f).integrableOn, hSeq_int0, zero_add, add_comm] at hU_tot
    exact hU_tot
  let g : ℝ → ℝ := fun s ↦ t₀ * Real.exp ((α / Real.pi) * (s₀ - s))
  let G : ℝ → ℝ := fun s ↦ -(Real.pi / α) * t₀ * Real.exp ((α / Real.pi) * (s₀ - s))
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (g s) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ : ℝ ↦ (α / Real.pi) * (s₀ - τ)) (-(α / Real.pi)) s := by
      simpa using ((hasDerivAt_id s).const_sub s₀).const_mul (α / Real.pi)
    refine (hlin.exp.const_mul (-(Real.pi / α) * t₀)).congr_deriv ?_
    dsimp only [g]; field_simp [hpos.ne', Real.pi_pos.ne']
  have hT_cont : ContinuousOn T Upos :=
    (continuousOn_volume_real_husimiDensity_gt f).comp (continuous_husimiDensity f).continuousOn
      fun _ hz ↦ hz
  have hT_aem : AEMeasurable T (volume.restrict Upos) := hT_cont.aemeasurable hUpos_m
  have hmap := map_volume_restrict_husimiDensity_pos hf_ne0 hmax hM_pos
  have hShi_pre : T ⁻¹' Iio s₀ ∩ Upos = Shi := by
    ext z; simp only [T, mem_inter_iff, mem_preimage, mem_Iio, Upos, Shi, mem_ofPred_eq]
    refine ⟨fun ⟨_hz_lt, hz_pos⟩ ↦ ?_, fun hgt ↦ ⟨?_, ht₀_Ioo.1.trans hgt⟩⟩
    · by_contra hle
      have hge_μ : s₀ ≤ μ (u z) := by
        rw [← ht₀_eq]
        exact measureReal_mono (fun _ hw ↦ (not_lt.mp hle).trans_lt hw)
          (volume_husimiDensity_gt_ne_top f hz_pos)
      linarith
    · rw [← ht₀_eq]
      exact strictAntiOn_volume_real_husimiDensity_gt f z_max
        ⟨ht₀_Ioo.1, ht₀_Ioo.2.le⟩ ⟨ht₀_Ioo.1.trans hgt, hmax (mem_univ z)⟩ hgt
  have hpt_hi : ∀ z ∈ Shi, u z ≤ g (T z) := fun z hz ↦ by
    have hlog := log_div_le_mul_sub_volume_real_husimiDensity_gt hmax
      ht₀_Ioo.1 hz (hmax (mem_univ z))
    rw [ht₀_eq] at hlog
    have hexp_le := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos (ht₀_Ioo.1.trans hz) ht₀_Ioo.1), div_le_iff₀ ht₀_Ioo.1] at hexp_le
    dsimp only [g, T]; linarith
  have hg_cont : Continuous g := by fun_prop
  have hg_hi_eq : (∫ z in Shi, g (T z)) =
      (Real.pi / α) * t₀ * (Real.exp ((α / Real.pi) * s₀) - 1) := by
    have hmap_hi : (Measure.map T ((volume.restrict Upos).restrict (T ⁻¹' Iio s₀))) =
        ((volume.restrict Upos).map T).restrict (Iio s₀) :=
      (Measure.restrict_map_of_aemeasurable hT_aem measurableSet_Iio).symm
    have hIco : Ici (0 : ℝ) ∩ Iio s₀ = Ico (0 : ℝ) s₀ := rfl
    calc (∫ z in Shi, g (T z))
        = ∫ z, g (T z) ∂((volume.restrict Upos).restrict (T ⁻¹' Iio s₀)) := by
          rw [Measure.restrict_restrict' hUpos_m, hShi_pre]
      _ = ∫ s, g s ∂(Measure.map T ((volume.restrict Upos).restrict (T ⁻¹' Iio s₀))) := by
          rw [integral_map (hT_aem.mono_measure Measure.restrict_le_self)
            hg_cont.aestronglyMeasurable]
      _ = ∫ s in Ico 0 s₀, g s := by
          rw [hmap_hi, hmap, Measure.restrict_restrict measurableSet_Iio, inter_comm, hIco]
      _ = ∫ s in (0 : ℝ)..s₀, g s := by
          rw [setIntegral_congr_set Ico_ae_eq_Ioc, intervalIntegral.integral_of_le hs₀_pos.le]
      _ = G s₀ - G 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
            (hg_cont.intervalIntegrable 0 s₀)
      _ = (Real.pi / α) * t₀ * (Real.exp ((α / Real.pi) * s₀) - 1) := by
          dsimp only [G]; rw [sub_self, mul_zero, Real.exp_zero, sub_zero]; ring
  have hgT_hi_int : IntegrableOn (fun z ↦ g (T z)) Shi volume :=
    ((hg_cont.comp_continuousOn
      (hT_cont.mono (show {z : ℂ | t₀ ≤ u z} ⊆ Upos from fun _ hz ↦ ht₀_Ioo.1.trans_le hz)))
      |>.integrableOn_compact (isCompact_husimiDensity_ge f ht₀_Ioo.1)).mono_set
      fun _ hz ↦ le_of_lt (mem_ofPred_eq.mp hz)
  have hI_hi_le : (∫ z in Shi, u z) ≤
      (Real.pi / α) * t₀ * (Real.exp ((α / Real.pi) * s₀) - 1) :=
    (setIntegral_mono_on (integrable_husimiDensity f).integrableOn
      hgT_hi_int hShi_m hpt_hi).trans_eq
      hg_hi_eq
  have hSlo_pre : T ⁻¹' Ioi s₀ ∩ Upos = Slo := by
    ext z; simp only [T, mem_inter_iff, mem_preimage, mem_Ioi, Upos, Slo, mem_ofPred_eq]
    refine ⟨fun ⟨_hz_gt, hz_pos⟩ ↦ ⟨hz_pos, ?_⟩, fun ⟨hz_pos, hz_lt⟩ ↦ ⟨?_, hz_pos⟩⟩
    · by_contra hge
      have hle_μ : μ (u z) ≤ s₀ := by
        rw [← ht₀_eq]
        exact measureReal_mono (fun _ hw ↦ (not_lt.mp hge).trans_lt hw)
          (volume_husimiDensity_gt_ne_top f ht₀_Ioo.1)
      linarith
    · rw [← ht₀_eq]
      exact strictAntiOn_volume_real_husimiDensity_gt f z_max
        ⟨hz_pos, (hz_lt.trans ht₀_Ioo.2).le⟩ ⟨ht₀_Ioo.1, ht₀_Ioo.2.le⟩ hz_lt
  have hpt_lo : ∀ z ∈ Slo, g (T z) ≤ u z := fun z ⟨hz_pos, hz_lt⟩ ↦ by
    have hlog := log_div_le_mul_sub_volume_real_husimiDensity_gt hmax
      hz_pos hz_lt ht₀_Ioo.2.le
    rw [ht₀_eq] at hlog
    have hexp_le := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (div_pos ht₀_Ioo.1 hz_pos), div_le_iff₀ hz_pos] at hexp_le
    dsimp only [g, T]
    have hinv : Real.exp ((α / Real.pi) * (s₀ - T z)) =
        (Real.exp ((α / Real.pi) * (T z - s₀)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have hlin : Tendsto (fun s : ℝ ↦ (α / Real.pi) * (s - s₀)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-s₀) tendsto_id).const_mul_atTop (div_pos hpos Real.pi_pos)
    have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp ((α / Real.pi) * (s₀ - s))) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).congr fun s ↦ by
        dsimp only [Function.comp_apply, id_eq]; congr 1; ring
    have hmul := hexp0.const_mul (-(Real.pi / α) * t₀)
    rw [mul_zero] at hmul
    exact hmul.congr fun s ↦ by dsimp only [G]
  have hg_lo_eq : (∫ z in Slo, g (T z)) = (Real.pi / α) * t₀ := by
    have hmap_lo : Measure.map T ((volume.restrict Upos).restrict (T ⁻¹' Ioi s₀)) =
        ((volume.restrict Upos).map T).restrict (Ioi s₀) :=
      (Measure.restrict_map_of_aemeasurable hT_aem measurableSet_Ioi).symm
    calc (∫ z in Slo, g (T z))
        = ∫ z, g (T z) ∂((volume.restrict Upos).restrict (T ⁻¹' Ioi s₀)) := by
          rw [Measure.restrict_restrict' hUpos_m, hSlo_pre]
      _ = ∫ s, g s ∂(Measure.map T ((volume.restrict Upos).restrict (T ⁻¹' Ioi s₀))) := by
          rw [integral_map (hT_aem.mono_measure Measure.restrict_le_self)
            hg_cont.aestronglyMeasurable]
      _ = ∫ s in Ioi s₀, g s := by
          rw [hmap_lo, hmap, Measure.restrict_restrict measurableSet_Ioi,
            inter_eq_self_of_subset_left fun s hs ↦ hs₀_pos.le.trans (mem_Ioi.mp hs).le]
      _ = (Real.pi / α) * t₀ := by
          rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ ↦ hG_deriv s)
            (fun s _ ↦ mul_nonneg ht₀_Ioo.1.le (Real.exp_nonneg _)) hG_lim]
          dsimp only [G]
          rw [sub_self, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_mul, neg_neg]
  have hgT_lo_int : IntegrableOn (fun z ↦ g (T z)) Slo volume := by
    refine (integrable_husimiDensity f).integrableOn.mono'
      ((hg_cont.comp_continuousOn
        (hT_cont.mono (show Slo ⊆ Upos from fun _ hz ↦ hz.1))).aestronglyMeasurable hSlo_m) ?_
    filter_upwards [ae_restrict_mem hSlo_m] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg ht₀_Ioo.1.le (Real.exp_nonneg _))]
    exact hpt_lo z hz
  have hI_lo_ge : (Real.pi / α) * t₀ ≤ ∫ z in Slo, u z :=
    hg_lo_eq.symm.le.trans
      (setIntegral_mono_on hgT_lo_int (integrable_husimiDensity f).integrableOn hSlo_m hpt_lo)
  let E : ℝ := Real.exp ((α / Real.pi) * s₀)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_ge1 : 0 ≤ E - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hcomb : (∫ z in Shi, u z) ≤ (1 - ∫ z in Shi, u z) * (E - 1) :=
    hI_hi_le.trans (mul_le_mul_of_nonneg_right (by linarith [hI_sum, hI_lo_ge]) hE_ge1)
  have hShi_bound : (∫ z in Shi, u z) ≤ 1 - Real.exp (-(α / Real.pi) * s₀) := by
    have hexp_inv : Real.exp (-(α / Real.pi) * s₀) = E⁻¹ := by
      dsimp only [E]; rw [← Real.exp_neg, neg_mul]
    rw [hexp_inv, show 1 - E⁻¹ = (E - 1) / E by field_simp [hE_pos.ne'], le_div_iff₀ hE_pos]
    linarith
  exact hbath.trans hShi_bound

/-- Homogeneous **Nicola–Tilli Faber–Krahn inequality** on `BargmannFockSpace α`: for every
`f : BargmannFockSpace α` and every planar Lebesgue null-measurable set `Ω : Set ℂ` with
`volume Ω ≠ ∞`,
`∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α ≤ (1 - exp (-(α / π) * volume.real Ω)) * ‖f‖ ^ 2`. -/
theorem setIntegral_norm_sq_le_one_sub_exp (f : BargmannFockSpace α) {Ω : Set ℂ}
    (hΩ_m : NullMeasurableSet Ω volume) (hΩ_fin : volume Ω ≠ (∞ : ℝ≥0∞)) :
    (∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) ≤
      (1 - Real.exp (-(α / Real.pi) * volume.real Ω)) * ‖f‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · let g : BargmannFockSpace α := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
    have hg_bound := setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one hg_norm hΩ_m hΩ_fin
    have hg_eq : (∫ z in Ω, ‖g z‖ ^ 2 ∂gaussianPlanarMeasure α) =
        (‖f‖ ^ 2)⁻¹ * ∫ z in Ω, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
      rw [← integral_const_mul]
      congr 1; ext z
      have hgz : g z = ((‖f‖⁻¹ : ℝ) : ℂ) * f z := by
        dsimp only [g]
        rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hgz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f)),
        mul_pow, inv_pow]
    rw [hg_eq] at hg_bound
    have hres := (inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp hg_bound
    rwa [mul_comm] at hres

section PiScale

local instance instFactRealPiPos : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩

/-- Explicit planar Lebesgue form of the **Nicola–Tilli Faber–Krahn inequality** at normalized
scale `α = π`: for every unit-norm `f : BargmannFockSpace Real.pi` and null-measurable `Ω : Set ℂ`
with `volume Ω ≠ ∞`, `∫ z in Ω, ‖f z‖ ^ 2 * exp (-π * ‖z‖ ^ 2) ≤ 1 - exp (-volume.real Ω)`. -/
theorem setIntegral_norm_sq_exp_pi_le_one_sub_exp {f : BargmannFockSpace Real.pi} (hf : ‖f‖ = 1)
    {Ω : Set ℂ} (hΩ_m : NullMeasurableSet Ω volume) (hΩ_fin : volume Ω ≠ (∞ : ℝ≥0∞)) :
    (∫ z in Ω, ‖f z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) ≤ 1 - Real.exp (-volume.real Ω) := by
  have hbound := setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one hf hΩ_m hΩ_fin
  rw [← setIntegral_husimiDensity_eq f Ω, div_self Real.pi_pos.ne', neg_one_mul] at hbound
  refine le_trans ?_ hbound
  refine le_of_eq (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
  rw [husimiDensity_apply, div_self Real.pi_pos.ne', one_mul]

end PiScale

/-- Coherent-state saturation on closed Euclidean discs: `fockNormKernel α w₀` attains exact
equality in the Nicola–Tilli Faber–Krahn inequality on `Metric.closedBall w₀ R` (`0 ≤ R`). -/
theorem setIntegral_fockNormKernel_closedBall_eq (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in closedBall w₀ R, ‖fockNormKernel α w₀ z‖ ^ 2 ∂gaussianPlanarMeasure α) =
      1 - Real.exp (-(α / Real.pi) * volume.real (closedBall w₀ R)) := by
  have hpos : 0 < α := hα.out
  rw [← setIntegral_husimiDensity_eq (fockNormKernel α w₀) (closedBall w₀ R)]
  have hdens : ∀ z : ℂ, husimiDensity α (fockNormKernel α w₀) z =
      (α / Real.pi) * Real.exp (-α * ‖z - w₀‖ ^ 2) := fun z ↦ by
    rw [husimiDensity_eq_mul_norm_inner_fockNormKernel_sq (fockNormKernel α w₀) z,
      norm_inner_fockNormKernel, ← Real.exp_nat_mul, Nat.cast_ofNat]
    congr 2; ring
  have hset : closedBall w₀ R = {z : ℂ | 0 ≤ ‖z - w₀‖ ∧ ‖z - w₀‖ ≤ R} := by
    ext z; simp [dist_eq_norm]
  have hcont : Continuous fun z : ℂ ↦ (α / Real.pi) * Real.exp (-α * ‖z - w₀‖ ^ 2) := by fun_prop
  have hpolar := TauCeti.integral_annulus_eq_integral_circleMap (z₀ := w₀) le_rfl hR
    hcont.continuousOn
  have hslice : ∀ r : ℝ, 0 ≤ r →
      r • (∫ θ in -Real.pi..Real.pi,
        (α / Real.pi) * Real.exp (-α * ‖circleMap w₀ r θ - w₀‖ ^ 2)) =
        2 * α * r * Real.exp (-α * r ^ 2) := fun r hr ↦ by
    have hnorm : ∀ θ, ‖circleMap w₀ r θ - w₀‖ = r := fun θ ↦ by simp [abs_of_nonneg hr]
    simp_rw [hnorm]
    rw [intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    field_simp [Real.pi_pos.ne']
  let F : ℝ → ℝ := fun r ↦ -Real.exp (-α * r ^ 2)
  have hF_deriv : ∀ r : ℝ, HasDerivAt F (2 * α * r * Real.exp (-α * r ^ 2)) r := fun r ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ -α * s ^ 2) (-α * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (-α)
    refine hq.exp.neg.congr_deriv ?_
    ring
  have hvol : volume.real (closedBall w₀ R) = R ^ 2 * Real.pi := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR,
      ENNReal.toReal_ofReal (sq_nonneg R), ENNReal.coe_toReal, NNReal.coe_real_pi]
  simp_rw [hdens]
  rw [hset, hpolar, intervalIntegral.integral_congr fun r hr ↦
    hslice r (by rw [uIcc_of_le hR] at hr; exact hr.1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF_deriv r)
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * α * r * Real.exp (-α * r ^ 2)).intervalIntegrable
        0 R), ← hset, hvol]
  dsimp only [F]
  rw [zero_pow two_ne_zero, mul_zero, Real.exp_zero, sub_neg_eq_add]
  have hexp : -(α / Real.pi) * (R ^ 2 * Real.pi) = -α * R ^ 2 := by
    field_simp [Real.pi_pos.ne']
  rw [hexp]
  ring

/-- Coherent-state saturation on open Euclidean discs: `fockNormKernel α w₀` attains exact equality
in the Nicola–Tilli Faber–Krahn inequality on `Metric.ball w₀ R` (`0 ≤ R`). -/
theorem setIntegral_fockNormKernel_ball_eq (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in ball w₀ R, ‖fockNormKernel α w₀ z‖ ^ 2 ∂gaussianPlanarMeasure α) =
      1 - Real.exp (-(α / Real.pi) * volume.real (ball w₀ R)) := by
  rw [← setIntegral_husimiDensity_eq (fockNormKernel α w₀) (ball w₀ R)]
  have hae : ball w₀ R =ᵐ[volume] closedBall w₀ R := by
    have hsphere : volume (sphere w₀ R) = 0 := MeasureTheory.Measure.addHaar_sphere volume w₀ R
    have hdiff : closedBall w₀ R \ ball w₀ R ⊆ sphere w₀ R := fun z ⟨h1, h2⟩ ↦ by
      simp only [mem_closedBall, mem_ball, not_lt] at h1 h2
      exact mem_sphere.mpr (le_antisymm h1 h2)
    exact ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr ball_subset_closedBall],
      measure_mono_null hdiff hsphere⟩
  have hvol_eq : volume.real (ball w₀ R) = volume.real (closedBall w₀ R) := by
    rw [measureReal_def, measureReal_def, Complex.volume_ball, Complex.volume_closedBall]
  rw [setIntegral_congr_set hae, hvol_eq,
    setIntegral_husimiDensity_eq (fockNormKernel α w₀) (closedBall w₀ R),
    setIntegral_fockNormKernel_closedBall_eq w₀ hR]

/-- Sharpness of the finite-measure hypothesis `volume Ω ≠ ∞` when formulated with real-valued
planar measure `volume.real Ω`: on `Ω = univ`, `1 - exp (-(α / π) * volume.real univ) = 0`, whereas
`∫ z in univ, ‖fockNormKernel α 0 z‖ ^ 2 ∂gaussianPlanarMeasure α = 1`. -/
theorem one_sub_exp_volume_real_univ_lt_setIntegral_fockNormKernel :
    1 - Real.exp (-(α / Real.pi) * volume.real (univ : Set ℂ)) <
      ∫ z in (univ : Set ℂ), ‖fockNormKernel α 0 z‖ ^ 2 ∂gaussianPlanarMeasure α := by
  have huniv_top : volume (univ : Set ℂ) = (∞ : ℝ≥0∞) := by
    by_contra hfin
    let C : ℝ := volume.real (univ : Set ℂ) + 1
    have hC_pos : 0 < C := by positivity
    let R : ℝ := Real.sqrt (C / Real.pi)
    have hle : volume.real (ball (0 : ℂ) R) ≤ volume.real (univ : Set ℂ) :=
      measureReal_mono (subset_univ _) hfin
    rw [measureReal_def, Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg (C / Real.pi)),
      Real.sq_sqrt (div_pos hC_pos Real.pi_pos).le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (div_pos hC_pos Real.pi_pos).le, ENNReal.coe_toReal,
      NNReal.coe_real_pi, div_mul_cancel₀ C Real.pi_pos.ne'] at hle
    linarith [show C = volume.real (univ : Set ℂ) + 1 from rfl]
  have hreal0 : volume.real (univ : Set ℂ) = 0 := by
    rw [measureReal_def, huniv_top, ENNReal.toReal_top]
  rw [hreal0, mul_zero, Real.exp_zero, sub_self, setIntegral_univ,
    ← (fockNormKernel α 0).norm_sq_eq_integral, norm_fockNormKernel, one_pow]
  exact zero_lt_one

/-! ### 3. Galbis Weighted Finite Disjoint-Set Convexity Bound -/

/-- **Galbis weighted disjoint-set convexity bound** (unit-norm form): for any finite family of
pairwise disjoint planar Lebesgue null-measurable sets `Ω i` (`i ∈ s`) of finite planar measure,
weights `ε i ∈ [0, 1]`, and `f : BargmannFockSpace α` with `‖f‖ = 1`,
`∑ i ∈ s, ε i * ∫_{Ω i} ‖f z‖ ^ 2 dμ_α ≤ 1 - exp (-(α / π) * ∑ i ∈ s, ε i * volume.real (Ω i))`. -/
theorem sum_mul_setIntegral_norm_sq_le_one_sub_exp {ι : Type*} (s : Finset ι) {Ω : ι → Set ℂ}
    (hd : (s : Set ι).PairwiseDisjoint Ω)
    (hΩ_m : ∀ i ∈ s, NullMeasurableSet (Ω i) volume)
    (hΩ_fin : ∀ i ∈ s, volume (Ω i) ≠ (∞ : ℝ≥0∞))
    {ε : ι → ℝ} (hε : ∀ i ∈ s, ε i ∈ Icc 0 1)
    {f : BargmannFockSpace α} (hf : ‖f‖ = 1) :
    (∑ i ∈ s, ε i * (∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α)) ≤
      1 - Real.exp (-(α / Real.pi) * ∑ i ∈ s, ε i * volume.real (Ω i)) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n : ℕ, s.card = n := ⟨s.card, rfl⟩
  induction n generalizing s ε with
  | zero =>
    rw [Finset.card_eq_zero.mp hn]
    simp
  | succ n ih =>
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀_s, hi₀_min⟩ := s.exists_min_image ε hs_ne
    let c : ℝ := ε i₀
    have hc_Icc : c ∈ Icc 0 1 := hε i₀ hi₀_s
    let U : Set ℂ := ⋃ i ∈ s, Ω i
    have hU_m : NullMeasurableSet U volume :=
      NullMeasurableSet.biUnion s.countable_toSet hΩ_m
    have hU_fin : volume U ≠ (∞ : ℝ≥0∞) :=
      ((measure_biUnion_finset_le s Ω).trans_lt
        (ENNReal.sum_lt_top.mpr fun i hi ↦ (hΩ_fin i hi).lt_top)).ne
    have hU_vol : volume.real U = ∑ i ∈ s, volume.real (Ω i) :=
      measureReal_biUnion_finset₀ hd.aedisjoint hΩ_m hΩ_fin
    have hU_int : (∑ i ∈ s, ∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) =
        ∫ z in U, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
      simp_rw [← setIntegral_husimiDensity_eq f]
      have hterm_int : ∀ i ∈ s, Integrable ((Ω i).indicator (husimiDensity α f)) volume := by
        intro i hi
        refine ((integrable_husimiDensity f).integrableOn.integrable_indicator
          (measurableSet_toMeasurable volume (Ω i))).congr ?_
        exact indicator_ae_eq_of_ae_eq_set (hΩ_m i hi).toMeasurable_ae_eq
      have hpt : U.indicator (husimiDensity α f) =
          fun z ↦ ∑ i ∈ s, (Ω i).indicator (husimiDensity α f) z := by
        ext z
        by_cases hzU : ∃ i ∈ s, z ∈ Ω i
        · obtain ⟨i₁, hi₁_s, hzi₁⟩ := hzU
          have hz_mem : z ∈ U := mem_iUnion₂.mpr ⟨i₁, hi₁_s, hzi₁⟩
          rw [indicator_of_mem hz_mem, Finset.sum_eq_single i₁
            (fun j hj hji ↦ indicator_of_notMem
              (Set.disjoint_left.mp (hd hi₁_s hj hji.symm) hzi₁) _)
            (fun hni₁ ↦ False.elim (hni₁ hi₁_s)), indicator_of_mem hzi₁]
        · push Not at hzU
          have hz_nmem : z ∉ U := fun hm ↦ by
            obtain ⟨i₁, hi₁_s, hzi₁⟩ := mem_iUnion₂.mp hm
            exact hzU i₁ hi₁_s hzi₁
          rw [indicator_of_notMem hz_nmem,
            Finset.sum_eq_zero fun i hi ↦ indicator_of_notMem (hzU i hi) _]
      rw [← integral_indicator₀ hU_m, hpt, integral_finsetSum s hterm_int]
      exact Finset.sum_congr rfl fun i hi ↦ (integral_indicator₀ (hΩ_m i hi)).symm
    have hfk_U := setIntegral_norm_sq_le_one_sub_exp_of_norm_eq_one hf hU_m hU_fin
    rw [← hU_int, hU_vol] at hfk_U
    rcases hc_Icc.2.eq_or_lt with hc1 | hc_lt1
    · have hε_eq1 : ∀ i ∈ s, ε i = 1 := fun i hi ↦
        le_antisymm (hε i hi).2 (hc1 ▸ hi₀_min i hi)
      have hlhs1 : (∑ i ∈ s, ε i * (∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α)) =
          ∑ i ∈ s, ∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hε_eq1 i hi, one_mul]
      have hrhs1 : (∑ i ∈ s, ε i * volume.real (Ω i)) = ∑ i ∈ s, volume.real (Ω i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hε_eq1 i hi, one_mul]
      rwa [hlhs1, hrhs1]
    · have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt1
      let s' : Finset ι := s.erase i₀
      let ε' : ι → ℝ := fun i ↦ (ε i - c) / (1 - c)
      have hs'_card : s'.card = n := by
        rw [Finset.card_erase_of_mem hi₀_s, hn, Nat.add_sub_cancel]
      have hε'_Icc : ∀ i ∈ s', ε' i ∈ Icc 0 1 := fun i hi ↦ by
        have his : i ∈ s := Finset.mem_of_mem_erase hi
        refine ⟨div_nonneg (sub_nonneg.mpr (hi₀_min i his)) h1c_pos.le,
          (div_le_one h1c_pos).mpr (sub_le_sub_right (hε i his).2 c)⟩
      have hih := ih s' (hd.subset (Finset.erase_subset i₀ s))
        (fun i hi ↦ hΩ_m i (Finset.mem_of_mem_erase hi))
        (fun i hi ↦ hΩ_fin i (Finset.mem_of_mem_erase hi)) hε'_Icc hs'_card
      have hdecomp : ∀ x : ι → ℝ,
          (∑ i ∈ s, ε i * x i) = c * (∑ i ∈ s, x i) + (1 - c) * ∑ i ∈ s', ε' i * x i := by
        intro x
        have hmul_ε' : ∀ i, (1 - c) * (ε' i * x i) = (ε i - c) * x i := fun i ↦ by
          dsimp only [ε']
          rw [← mul_assoc, mul_div_cancel₀ _ h1c_pos.ne']
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [hmul_ε']
        have herase : (∑ i ∈ s', (ε i - c) * x i) = ∑ i ∈ s, (ε i - c) * x i := by
          rw [← Finset.add_sum_erase s (fun i ↦ (ε i - c) * x i) hi₀_s]
          have h0 : (ε i₀ - c) * x i₀ = 0 := by dsimp only [c]; ring
          rw [h0, zero_add]
        rw [herase, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      let X : ℝ := (α / Real.pi) * ∑ i ∈ s, volume.real (Ω i)
      let Y : ℝ := (α / Real.pi) * ∑ i ∈ s', ε' i * volume.real (Ω i)
      let Z : ℝ := c * X + (1 - c) * Y
      have hZ_eq : -(α / Real.pi) * (∑ i ∈ s, ε i * volume.real (Ω i)) = -Z := by
        rw [hdecomp (fun i ↦ volume.real (Ω i))]
        dsimp only [Z, X, Y]; ring
      have hconv : Real.exp (-Z) ≤ c * Real.exp (-X) + (1 - c) * Real.exp (-Y) := by
        have h1 : Real.exp (-X) = Real.exp (-Z) * Real.exp (Z - X) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-Y) = Real.exp (-Z) * Real.exp (Z - Y) := by
          rw [← Real.exp_add]; congr 1; ring
        have he1 := Real.add_one_le_exp (Z - X)
        have he2 := Real.add_one_le_exp (Z - Y)
        have hlin_id : c * (Z - X + 1) + (1 - c) * (Z - Y + 1) = 1 := by
          dsimp only [Z]; ring
        rw [h1, h2]
        calc Real.exp (-Z)
            = Real.exp (-Z) * (c * (Z - X + 1) + (1 - c) * (Z - Y + 1)) := by
              rw [hlin_id, mul_one]
          _ ≤ Real.exp (-Z) * (c * Real.exp (Z - X) + (1 - c) * Real.exp (Z - Y)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
              exact add_le_add (mul_le_mul_of_nonneg_left he1 hc_Icc.1)
                (mul_le_mul_of_nonneg_left he2 h1c_pos.le)
          _ = c * (Real.exp (-Z) * Real.exp (Z - X)) +
                (1 - c) * (Real.exp (-Z) * Real.exp (Z - Y)) := by ring
      rw [hdecomp (fun i ↦ ∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α), hZ_eq]
      have hfk_X : (∑ i ∈ s, ∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) ≤
          1 - Real.exp (-X) := by simpa only [X, neg_mul] using hfk_U
      have hih_Y : (∑ i ∈ s', ε' i * (∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α)) ≤
          1 - Real.exp (-Y) := by simpa only [Y, neg_mul] using hih
      nlinarith [hc_Icc.1, h1c_pos]

/-- Homogeneous **Galbis weighted disjoint-set convexity bound** for arbitrary
`f : BargmannFockSpace α`. -/
theorem sum_mul_setIntegral_norm_sq_le_one_sub_exp_mul_norm_sq {ι : Type*} (s : Finset ι)
    {Ω : ι → Set ℂ} (hd : (s : Set ι).PairwiseDisjoint Ω)
    (hΩ_m : ∀ i ∈ s, NullMeasurableSet (Ω i) volume)
    (hΩ_fin : ∀ i ∈ s, volume (Ω i) ≠ (∞ : ℝ≥0∞))
    {ε : ι → ℝ} (hε : ∀ i ∈ s, ε i ∈ Icc 0 1) (f : BargmannFockSpace α) :
    (∑ i ∈ s, ε i * (∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α)) ≤
      (1 - Real.exp (-(α / Real.pi) * ∑ i ∈ s, ε i * volume.real (Ω i))) * ‖f‖ ^ 2 := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · let g : BargmannFockSpace α := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
    have hg_bound := sum_mul_setIntegral_norm_sq_le_one_sub_exp s hd hΩ_m hΩ_fin hε hg_norm
    have hg_eq : (∑ i ∈ s, ε i * (∫ z in Ω i, ‖g z‖ ^ 2 ∂gaussianPlanarMeasure α)) =
        (‖f‖ ^ 2)⁻¹ * ∑ i ∈ s, ε i * (∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_eq : (∫ z in Ω i, ‖g z‖ ^ 2 ∂gaussianPlanarMeasure α) =
          (‖f‖ ^ 2)⁻¹ * ∫ z in Ω i, ‖f z‖ ^ 2 ∂gaussianPlanarMeasure α := by
        rw [← integral_const_mul]
        congr 1; ext z
        have hgz : g z = ((‖f‖⁻¹ : ℝ) : ℂ) * f z := by
          dsimp only [g]
          rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [hgz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg f)),
          mul_pow, inv_pow]
      rw [hi_eq]; ring
    rw [hg_eq] at hg_bound
    have hres := (inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp hg_bound
    rwa [mul_comm] at hres

end FaberKrahnTheory

end PaperLib.Complex.BargmannFockSpace
