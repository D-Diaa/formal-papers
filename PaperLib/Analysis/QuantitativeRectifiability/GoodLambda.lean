module

public import PaperLib.Analysis.QuantitativeRectifiability.ADMaximal
import PaperLib.Analysis.QuantitativeRectifiability.KernelSmearing
import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Continuity, Finite-Scale `L²` Finiteness, and Good-`λ` Inequality

This file proves the four ingredients bridging the smearing weak-`(1, 1)` estimate on bi-Lipschitz
pieces to the global $L^2$ Littlewood–Paley inequality on a uniformly rectifiable set:

1. `MeasureTheory.continuous_dyadicKernel_integral` and
   `MeasureTheory.continuous_finiteScale_squareFunction`: continuity of each dyadic convolution
   `Q_k f` and of the finite-scale discrete square function `S_S f` for `f ∈ L²(μH[d] ⌞ E)`.
2. `MeasureTheory.finiteScale_squareFunction_lintegral_lt_top`: finiteness of the `L²` integral of
   `S_S f` on `E` via one-scale Schur's test, implying finite measure of every superlevel set `Ω_λ`.
3. `MeasureTheory.large_scale_comparison`: pointwise Lipschitz oscillation estimate controlling
   large scales (`R_ψ 2^k > 40 r_j`) on `E ∩ B(x_j, r_j)` by a nearby reference point `x'_j` plus
   the Hardy–Littlewood maximal function at an arbitrary point `x₀ ∈ E ∩ B(x_j, r_j)`.
4. `MeasureTheory.ur_squareFunction_goodLambda`: the David–Semmes good-`λ` distributional
   inequality for ALL finite scale sets `S : Finset ℤ` on a uniformly rectifiable set `E`.
-/

namespace MeasureTheory

open scoped ENNReal NNReal
open Filter

section GoodLambdaHelpers

/-- Continuity of the single-scale dyadic kernel convolution `x ↦ ∫ y in E, ψ_{d,k}(x - y) f y`
for `f ∈ L²(μH[d] ⌞ E)` on any $(d, C)$-ADR set `E`. -/
public theorem continuous_dyadicKernel_integral {m d : ℕ} (hd : 1 ≤ d) {C : ℝ} (_hC : 0 < C)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 (μH[d].restrict E)) (k : ℤ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
      ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) := by
  obtain ⟨R, M, L, hR_ge, hM_ge, hL_ge, hψ_supp, hψ_sup, hψ_lip⟩ :=
    hψ.exists_support_sup_lip_bounds
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  have hL_pos : 0 < L := by linarith
  let fm : EuclideanSpace ℝ (Fin m) → ℝ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μH[d].restrict E] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfm_memLp : MemLp fm 2 (μH[d].restrict E) := hf.ae_eq hfm_ae
  have hψk_cont : Continuous (dyadicScaledKernel d ψ k) :=
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hψk_sup : ∀ z, |dyadicScaledKernel d ψ k z| ≤ M * ((2 : ℝ) ^ (-k)) ^ d := fun z ↦ by
    rw [dyadicScaledKernel_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_sup _) (by positivity)
  have hψk_zero : ∀ z, R * (2 : ℝ) ^ k ≤ ‖z‖ → dyadicScaledKernel d ψ k z = 0 := fun z hz ↦ by
    rw [dyadicScaledKernel_apply]
    have h1 : R ≤ ‖(2 : ℝ) ^ (-k) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R = (2 : ℝ) ^ (-k) * (R * (2 : ℝ) ^ k) := by
            rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ (-k) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
    rw [hψ_supp _ h1, mul_zero]
  have hψk_lip : ∀ u v, |dyadicScaledKernel d ψ k u - dyadicScaledKernel d ψ k v| ≤
      L * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖u - v‖ := fun u v ↦ by
    rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity)]
    have h1 := hψ_lip ((2 : ℝ) ^ (-k) • u) ((2 : ℝ) ^ (-k) • v)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
    calc ((2 : ℝ) ^ (-k)) ^ d * |ψ ((2 : ℝ) ^ (-k) • u) - ψ ((2 : ℝ) ^ (-k) • v)|
        ≤ ((2 : ℝ) ^ (-k)) ^ d * (L * ((2 : ℝ) ^ (-k) * ‖u - v‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L * ((2 : ℝ) ^ (-k)) ^ (d + 1) * ‖u - v‖ := by rw [pow_succ]; ring
  rw [continuous_iff_continuousAt]
  intro x₀
  let A : ℝ := R * (2 : ℝ) ^ k + 1
  let B : Set (EuclideanSpace ℝ (Fin m)) := E ∩ Metric.ball x₀ A
  have hB_meas : MeasurableSet B := hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hB_fin : μH[d] B < ⊤ := by
    obtain ⟨e₀, he₀⟩ := hE.nonempty
    have hsub : B ⊆ E ∩ Metric.ball e₀ (A + dist x₀ e₀ + 1) := by
      intro y hy
      refine ⟨hy.1, Metric.mem_ball.mpr ?_⟩
      linarith [dist_triangle y x₀ e₀, Metric.mem_ball.mp hy.2]
    exact (measure_mono hsub).trans_lt
      ((hE.global_upper_bound hd he₀ (by dsimp [A]; positivity)).trans_lt ENNReal.ofReal_lt_top)
  have hfm_intB : Integrable fm (μH[d].restrict B) := by
    have hL1 : ∫⁻ y in B, ENNReal.ofReal |fm y| ∂μH[d] < ⊤ := by
      calc ∫⁻ y in B, ENNReal.ofReal |fm y| ∂μH[d]
          ≤ ∫⁻ y in B, (1 + ENNReal.ofReal (fm y ^ 2)) ∂μH[d] := by
            refine lintegral_mono fun y ↦ ?_
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [sq_nonneg (|fm y| - 1), sq_abs (fm y)]
        _ = μH[d] B + ∫⁻ y in B, ENNReal.ofReal (fm y ^ 2) ∂μH[d] := by
            rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
        _ ≤ μH[d] B + ∫⁻ y in E, ENNReal.ofReal (fm y ^ 2) ∂μH[d] :=
            add_le_add_right (lintegral_mono_set Set.inter_subset_left) _
        _ < ⊤ := by
            rw [lintegral_ofReal_sq_eq_ofReal_integral_sq hfm_memLp]
            exact ENNReal.add_lt_top.mpr ⟨hB_fin, ENNReal.ofReal_lt_top⟩
    refine ⟨hfm_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [Real.eNorm_eq_ofReal_abs] using hL1
  have hQ_eqB : ∀ x, dist x x₀ < 1 →
      (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) =
        ∫ y in B, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] := fun x hx ↦ by
    have h1 : (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) =
        ∫ y in E, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] :=
      integral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have hrhs : (∫ y in B, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d]) =
        ∫ y in E, B.indicator (fun y ↦ dyadicScaledKernel d ψ k (x - y) * fm y) y ∂μH[d] := by
      rw [integral_indicator hB_meas, Measure.restrict_restrict hB_meas,
        Set.inter_eq_left.mpr Set.inter_subset_left]
    rw [h1, hrhs]
    refine integral_congr_ae (ae_restrict_of_forall_mem hE.isClosed.measurableSet fun y hyE ↦ ?_)
    dsimp only
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
    · rw [Set.indicator_of_notMem hyB]
      have hfar₀ : A ≤ dist y x₀ := by
        by_contra hlt; exact hyB ⟨hyE, Metric.mem_ball.mpr (lt_of_not_ge hlt)⟩
      have hfar : R * (2 : ℝ) ^ k ≤ ‖x - y‖ := by
        rw [← dist_eq_norm, dist_comm]
        have htri := dist_triangle y x x₀
        dsimp only [A] at hfar₀; linarith
      rw [hψk_zero _ hfar, zero_mul]
  let K_lip : ℝ := L * ((2 : ℝ) ^ (-k)) ^ (d + 1) * (∫ y in B, |fm y| ∂μH[d]) + 1
  have hKlip_pos : 0 < K_lip := by
    have : 0 ≤ ∫ y in B, |fm y| ∂μH[d] := integral_nonneg fun _ ↦ abs_nonneg _
    dsimp [K_lip]; positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / K_lip), lt_min zero_lt_one (div_pos hε hKlip_pos), fun x hx ↦ ?_⟩
  have hx1 : dist x x₀ < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x x₀ < ε / K_lip := lt_of_lt_of_le hx (min_le_right _ _)
  rw [Real.dist_eq, hQ_eqB x hx1, hQ_eqB x₀ (by simp)]
  have hint_prod : ∀ z : EuclideanSpace ℝ (Fin m),
      Integrable (fun y ↦ dyadicScaledKernel d ψ k (z - y) * fm y) (μH[d].restrict B) := fun z ↦ by
    have hm : AEStronglyMeasurable (fun y ↦ dyadicScaledKernel d ψ k (z - y) * fm y)
        (μH[d].restrict B) :=
      ((hψk_cont.comp (continuous_const.sub continuous_id)).measurable.mul
        hfm_meas).aestronglyMeasurable
    exact (hfm_intB.norm.const_mul (M * ((2 : ℝ) ^ (-k)) ^ d)).mono' hm (ae_of_all _ fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hψk_sup _) (norm_nonneg _))
  have hint_diff : Integrable (fun y ↦ |dyadicScaledKernel d ψ k (x - y) -
      dyadicScaledKernel d ψ k (x₀ - y)| * |fm y|) (μH[d].restrict B) := by
    have hm : AEStronglyMeasurable (fun y ↦ |dyadicScaledKernel d ψ k (x - y) -
          dyadicScaledKernel d ψ k (x₀ - y)| * |fm y|) (μH[d].restrict B) :=
      ((continuous_abs.measurable.comp
        ((hψk_cont.comp (continuous_const.sub continuous_id)).measurable.sub
          (hψk_cont.comp (continuous_const.sub continuous_id)).measurable)).mul
        (continuous_abs.measurable.comp hfm_meas)).aestronglyMeasurable
    exact (hfm_intB.norm.const_mul (L * ((2 : ℝ) ^ (-k)) ^ (d + 1) * dist x x₀)).mono' hm
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hsub : (x - y) - (x₀ - y) = x - x₀ := by abel
        simpa only [hsub, ← dist_eq_norm] using hψk_lip (x - y) (x₀ - y))
  have hsub_eq : (∫ y in B, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d]) -
        (∫ y in B, dyadicScaledKernel d ψ k (x₀ - y) * fm y ∂μH[d]) =
      ∫ y in B, (dyadicScaledKernel d ψ k (x - y) - dyadicScaledKernel d ψ k (x₀ - y)) * fm y
        ∂μH[d] := by
    rw [← integral_sub (hint_prod x) (hint_prod x₀)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hsub_eq]
  have hbound : |∫ y in B, (dyadicScaledKernel d ψ k (x - y) -
        dyadicScaledKernel d ψ k (x₀ - y)) * fm y ∂μH[d]| ≤ K_lip * dist x x₀ := by
    calc |∫ y in B, (dyadicScaledKernel d ψ k (x - y) -
            dyadicScaledKernel d ψ k (x₀ - y)) * fm y ∂μH[d]|
        ≤ ∫ y in B, |(dyadicScaledKernel d ψ k (x - y) -
            dyadicScaledKernel d ψ k (x₀ - y)) * fm y| ∂μH[d] := abs_integral_le_integral_abs
      _ = ∫ y in B, |dyadicScaledKernel d ψ k (x - y) -
            dyadicScaledKernel d ψ k (x₀ - y)| * |fm y| ∂μH[d] :=
          integral_congr_ae (ae_of_all _ fun y ↦ abs_mul _ _)
      _ ≤ ∫ y in B, (L * ((2 : ℝ) ^ (-k)) ^ (d + 1) * dist x x₀) * |fm y| ∂μH[d] :=
          integral_mono hint_diff (hfm_intB.norm.const_mul _) fun y ↦ by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hsub : (x - y) - (x₀ - y) = x - x₀ := by abel
            simpa only [hsub, ← dist_eq_norm] using hψk_lip (x - y) (x₀ - y)
      _ = L * ((2 : ℝ) ^ (-k)) ^ (d + 1) * dist x x₀ * ∫ y in B, |fm y| ∂μH[d] :=
          integral_const_mul _ _
      _ ≤ K_lip * dist x x₀ := by
          dsimp only [K_lip]; nlinarith [dist_nonneg (x := x) (y := x₀)]
  calc |∫ y in B, (dyadicScaledKernel d ψ k (x - y) -
          dyadicScaledKernel d ψ k (x₀ - y)) * fm y ∂μH[d]|
      ≤ K_lip * dist x x₀ := hbound
    _ < K_lip * (ε / K_lip) := mul_lt_mul_of_pos_left hx2 hKlip_pos
    _ = ε := mul_div_cancel₀ ε hKlip_pos.ne'

/-- Continuity of the finite-scale discrete square function `S_S f` on `ℝ^m`. -/
public theorem continuous_finiteScale_squareFunction {m d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 (μH[d].restrict E)) (S : Finset ℤ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦
      Real.sqrt (∑ k ∈ S,
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)) :=
  Real.continuous_sqrt.comp (continuous_finsetSum S fun k _ ↦
    (continuous_dyadicKernel_integral hd hC hE hψ hf k).pow 2)

/-- One-scale Schur's test: for every single scale `k : ℤ` and `f ∈ L²(μH[d] ⌞ E)`, the single-scale
convolution `Q_k f` has finite `L²` integral on `E`. -/
private theorem singleScale_lintegral_sq_lt_top {m d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC : 0 < C)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 (μH[d].restrict E)) (k : ℤ) :
    ∫⁻ x in E, ENNReal.ofReal
      ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d] < ⊤ := by
  obtain ⟨R, M, _, hR_ge, hM_ge, _, hψ_supp, hψ_sup, _⟩ := hψ.exists_support_sup_lip_bounds
  have hR_pos : 0 < R := by linarith
  have hM_pos : 0 < M := by linarith
  have hloc_E : IsLocallyFiniteMeasure (μH[d].restrict E) := hE.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict E) := inferInstance
  let fm : EuclideanSpace ℝ (Fin m) → ℝ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μH[d].restrict E] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfm_memLp : MemLp fm 2 (μH[d].restrict E) := hf.ae_eq hfm_ae
  have hψk_cont : Continuous (dyadicScaledKernel d ψ k) :=
    continuous_const.mul (hψ.contDiff.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
  have hψk_sup : ∀ z, |dyadicScaledKernel d ψ k z| ≤ M * ((2 : ℝ) ^ (-k)) ^ d := fun z ↦ by
    rw [dyadicScaledKernel_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hψ_sup _) (by positivity)
  have hψk_zero : ∀ z, R * (2 : ℝ) ^ k ≤ ‖z‖ → dyadicScaledKernel d ψ k z = 0 := fun z hz ↦ by
    rw [dyadicScaledKernel_apply]
    have h1 : R ≤ ‖(2 : ℝ) ^ (-k) • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc R = (2 : ℝ) ^ (-k) * (R * (2 : ℝ) ^ k) := by
            rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
        _ ≤ (2 : ℝ) ^ (-k) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
    rw [hψ_supp _ h1, mul_zero]
  let A_k : ℝ := M * ((12 : ℝ) ^ m * C) * R ^ d
  have hAk_pos : 0 < A_k := by dsimp [A_k]; positivity
  have hL1_row : ∀ x ∈ E,
      ∫⁻ y in E, ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| ∂μH[d] ≤
        ENNReal.ofReal A_k := fun x hxE ↦ by
    let Bx := E ∩ Metric.ball x (R * (2 : ℝ) ^ k)
    have hBx_meas : MeasurableSet Bx :=
      hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
    calc ∫⁻ y in E, ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| ∂μH[d]
        ≤ ∫⁻ y in E, Bx.indicator (fun _ ↦ ENNReal.ofReal (M * ((2 : ℝ) ^ (-k)) ^ d)) y
            ∂μH[d] := by
          refine setLIntegral_mono' hE.isClosed.measurableSet fun y hyE ↦ ?_
          by_cases hyB : y ∈ Bx
          · rw [Set.indicator_of_mem hyB]; exact ENNReal.ofReal_le_ofReal (hψk_sup _)
          · rw [Set.indicator_of_notMem hyB]
            have hfar : R * (2 : ℝ) ^ k ≤ ‖x - y‖ := by
              rw [← dist_eq_norm, dist_comm]
              by_contra hlt; exact hyB ⟨hyE, Metric.mem_ball.mpr (lt_of_not_ge hlt)⟩
            rw [hψk_zero _ hfar, abs_zero, ENNReal.ofReal_zero]
      _ = ENNReal.ofReal (M * ((2 : ℝ) ^ (-k)) ^ d) * μH[d] Bx := by
          rw [lintegral_indicator hBx_meas, Measure.restrict_restrict hBx_meas,
            Set.inter_eq_left.mpr Set.inter_subset_left, setLIntegral_const]
      _ ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ (-k)) ^ d) *
            ENNReal.ofReal (((12 : ℝ) ^ m * C) * (R * (2 : ℝ) ^ k) ^ d) :=
          mul_le_mul_right (hE.global_upper_bound hd hxE (by positivity)) _
      _ = ENNReal.ofReal A_k := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : ((2 : ℝ) ^ (-k)) ^ d * (R * (2 : ℝ) ^ k) ^ d = R ^ d := by
            rw [mul_pow, ← mul_assoc, mul_comm (((2 : ℝ) ^ (-k)) ^ d), mul_assoc, ← mul_pow,
              zpow_neg, inv_mul_cancel₀ (by positivity), one_pow, mul_one]
          dsimp only [A_k]; linear_combination M * ((12 : ℝ) ^ m * C) * hpow
  have hL1_col : ∀ y ∈ E,
      ∫⁻ x in E, ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| ∂μH[d] ≤
        ENNReal.ofReal A_k := fun y hyE ↦ by
    have hsym : ∀ x, |dyadicScaledKernel d ψ k (x - y)| = |dyadicScaledKernel d ψ k (y - x)| :=
      fun x ↦ by
        rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply,
          show (2 : ℝ) ^ (-k) • (x - y) = -((2 : ℝ) ^ (-k) • (y - x)) by
            rw [← smul_neg, neg_sub],
          hψ.2.2, mul_neg, abs_neg]
    simp_rw [hsym]
    exact hL1_row y hyE
  have hpt : ∀ x ∈ E,
      ENNReal.ofReal ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ≤
        ENNReal.ofReal A_k *
          ∫⁻ y in E, ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| *
            ENNReal.ofReal (fm y ^ 2) ∂μH[d] := fun x hxE ↦ by
    have hQ_eq : (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) =
        ∫ y in E, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d] :=
      integral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    let Kx : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)|
    have hKx_meas : Measurable Kx :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (hψk_cont.comp (continuous_const.sub continuous_id)).measurable)
    have habs_le : ENNReal.ofReal |∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]| ≤
        (∫⁻ y in E, Kx y ∂μH[d]) ^ (1 / 2 : ℝ) *
          (∫⁻ y in E, Kx y * ENNReal.ofReal (fm y ^ 2) ∂μH[d]) ^ (1 / 2 : ℝ) := by
      have h1 : ENNReal.ofReal |∫ y in E, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d]| ≤
          ∫⁻ y in E, Kx y ^ (1 / 2 : ℝ) * (Kx y ^ (1 / 2 : ℝ) * ENNReal.ofReal |fm y|) ∂μH[d] := by
        calc ENNReal.ofReal |∫ y in E, dyadicScaledKernel d ψ k (x - y) * fm y ∂μH[d]|
            ≤ ∫⁻ y in E, ‖dyadicScaledKernel d ψ k (x - y) * fm y‖ₑ ∂μH[d] := by
              rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
          _ = ∫⁻ y in E, Kx y ^ (1 / 2 : ℝ) * (Kx y ^ (1 / 2 : ℝ) * ENNReal.ofReal |fm y|)
                ∂μH[d] := by
              refine lintegral_congr fun y ↦ ?_
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]
              congr 1
              dsimp only [Kx]
              have hhalf_add : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
              rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
                hhalf_add, ENNReal.rpow_one]
      have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μH[d].restrict E) hpq
        (hKx_meas.pow_const (1 / 2 : ℝ)).aemeasurable
        ((hKx_meas.pow_const (1 / 2 : ℝ)).mul
          (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hfm_meas))).aemeasurable
      rw [hQ_eq]
      refine h1.trans (h2.trans_eq ?_)
      congr 1
      · congr 1; exact lintegral_congr fun y ↦ by
          rw [← ENNReal.rpow_mul]; norm_num
      · congr 1; exact lintegral_congr fun y ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul]
          norm_num
          rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hsq := ENNReal.rpow_le_rpow habs_le zero_le_two
    have hhalf2 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      hhalf2, ENNReal.rpow_one, ENNReal.rpow_one] at hsq
    exact hsq.trans (mul_le_mul_left (hL1_row x hxE) _)
  have hmeas_prod : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal |dyadicScaledKernel d ψ k (q.1 - q.2)| * ENNReal.ofReal (fm q.2 ^ 2)) :=
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (hψk_cont.measurable.comp (measurable_fst.sub measurable_snd)))
    ).mul (ENNReal.measurable_ofReal.comp ((hfm_meas.comp measurable_snd).pow_const 2))
  calc ∫⁻ x in E, ENNReal.ofReal
          ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d]
      ≤ ∫⁻ x in E, ENNReal.ofReal A_k *
          ∫⁻ y in E, ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| *
            ENNReal.ofReal (fm y ^ 2) ∂μH[d] ∂μH[d] :=
        setLIntegral_mono' hE.isClosed.measurableSet hpt
    _ = ENNReal.ofReal A_k * ∫⁻ x in E, ∫⁻ y in E,
          ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| *
            ENNReal.ofReal (fm y ^ 2) ∂μH[d] ∂μH[d] :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal A_k * ∫⁻ y in E, ∫⁻ x in E,
          ENNReal.ofReal |dyadicScaledKernel d ψ k (x - y)| *
            ENNReal.ofReal (fm y ^ 2) ∂μH[d] ∂μH[d] := by
        rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    _ ≤ ENNReal.ofReal A_k * ∫⁻ y in E, ENNReal.ofReal A_k * ENNReal.ofReal (fm y ^ 2) ∂μH[d] := by
        refine mul_le_mul_right (setLIntegral_mono' hE.isClosed.measurableSet fun y hyE ↦ ?_) _
        simp_rw [mul_comm _ (ENNReal.ofReal (fm y ^ 2))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (hL1_col y hyE) _
    _ = ENNReal.ofReal A_k *
          (ENNReal.ofReal A_k * ∫⁻ y in E, ENNReal.ofReal (fm y ^ 2) ∂μH[d]) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := by
        rw [lintegral_ofReal_sq_eq_ofReal_integral_sq hfm_memLp]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Finiteness of the `L²` integral of the finite-scale discrete square function `S_S f` on `E`. -/
public theorem finiteScale_squareFunction_lintegral_lt_top {m d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    (hC : 0 < C) {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 (μH[d].restrict E)) (S : Finset ℤ) :
    ∫⁻ x in E, ENNReal.ofReal (∑ k ∈ S,
      (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d] < ⊤ := by
  have heq : (fun x ↦ ENNReal.ofReal (∑ k ∈ S,
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)) =
      fun x ↦ ∑ k ∈ S, ENNReal.ofReal
        ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) := by
    ext x
    exact ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _
  rw [heq, lintegral_finsetSum S (f := fun k x ↦ ENNReal.ofReal
    ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)) fun k _ ↦
      ENNReal.measurable_ofReal.comp
        ((continuous_dyadicKernel_integral hd hC hE hψ hf k).pow 2).measurable]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ singleScale_lintegral_sq_lt_top hd hC hE hψ hf k

/-- Every superlevel set `{x ∈ E | t < S_S f x}` (`t > 0`) has finite `μH[d]`-measure. -/
public theorem measure_superlevel_squareFunction_lt_top {m d : ℕ} (hd : 1 ≤ d) {C : ℝ}
    (hC : 0 < C) {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 (μH[d].restrict E))
    (S : Finset ℤ) {t : ℝ} (ht : 0 < t) :
    μH[d] {x ∈ E | t < Real.sqrt (∑ k ∈ S,
      (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} < ⊤ := by
  set Ω := {x ∈ E | t < Real.sqrt (∑ k ∈ S,
    (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)}
  have hΩ_meas : MeasurableSet Ω :=
    hE.isClosed.measurableSet.inter
      (measurableSet_lt measurable_const
        (continuous_finiteScale_squareFunction hd hC hE hψ hf S).measurable)
  have hmul : ENNReal.ofReal (t ^ 2) * μH[d] Ω < ⊤ := by
    calc ENNReal.ofReal (t ^ 2) * μH[d] Ω
        = ∫⁻ _ in Ω, ENNReal.ofReal (t ^ 2) ∂μH[d] := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Ω, ENNReal.ofReal (∑ k ∈ S,
            (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d] := by
          refine setLIntegral_mono' hΩ_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have h1 := pow_le_pow_left₀ ht.le hx.2.le 2
          rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
      _ ≤ ∫⁻ x in E, ENNReal.ofReal (∑ k ∈ S,
            (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d] :=
          lintegral_mono_set fun x hx ↦ hx.1
      _ < ⊤ := finiteScale_squareFunction_lintegral_lt_top hd hC hE hψ hf S
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ht)).ne'] at hmul
  exact lt_irrefl _ hmul

/-- **Large-scale comparison estimate.** On a ball `E ∩ B(x_j, r_j)` with a nearby reference point
`x'_j ∈ E` (`dist x_j x'_j < 21 r_j`) and a point `x₀ ∈ E ∩ B(x_j, r_j)` where `M_E f x₀ ≤ M₀`,
the large-scale square function (`R_ψ 2^k > 40 r_j`) at any `x ∈ E ∩ B(x_j, r_j)` is controlled by
the square function at `x'_j` plus `C_large * M₀`. -/
private theorem large_scale_comparison {m d : ℕ} (hd : 1 ≤ d) {C R_ψ L_ψ : ℝ}
    (hC : 0 < C) (hR_ge : 1 ≤ R_ψ) (hL_pos : 0 < L_ψ)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hψ_supp : ∀ z, R_ψ ≤ ‖z‖ → ψ z = 0)
    (hψ_lip : ∀ u v, |ψ u - ψ v| ≤ L_ψ * ‖u - v‖)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSetWith d C E)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : MemLp f 2 (μH[d].restrict E))
    {x_j x'_j x₀ : EuclideanSpace ℝ (Fin m)} {r_j M₀ : ℝ}
    (hr_j : 0 < r_j) (hM₀ : 0 < M₀)
    (hdist' : dist x_j x'_j < 21 * r_j)
    (hx₀ : x₀ ∈ E ∩ Metric.ball x_j r_j)
    (hM_x₀ : TauCeti.maximalFunction (μH[d].restrict E) f x₀ ≤ ENNReal.ofReal M₀)
    (S : Finset ℤ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ E ∩ Metric.ball x_j r_j) :
    let S_large := S.filter (fun k ↦ 40 * r_j < R_ψ * (2 : ℝ) ^ k)
    let Q : ℤ → EuclideanSpace ℝ (Fin m) → ℝ := fun k z ↦
      ∫ y in E, dyadicScaledKernel d ψ k (z - y) * f y ∂μH[d]
    Real.sqrt (∑ k ∈ S_large, Q k x ^ 2) ≤
      Real.sqrt (∑ k ∈ S, Q k x'_j ^ 2) +
        3 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * R_ψ * M₀ := by
  intro S_large Q
  have hR_pos : 0 < R_ψ := by linarith
  let fm : EuclideanSpace ℝ (Fin m) → ℝ := hf.aestronglyMeasurable.mk f
  have hfm_meas : Measurable fm := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfm_ae : f =ᵐ[μH[d].restrict E] fm := hf.aestronglyMeasurable.ae_eq_mk
  have hfm_memLp : MemLp fm 2 (μH[d].restrict E) := hf.ae_eq hfm_ae
  have hdist_xx' : dist x x'_j < 22 * r_j := by
    have htri := dist_triangle x x_j x'_j
    linarith [Metric.mem_ball.mp hx.2]
  have hdist_x0x : dist x x₀ < 2 * r_j := by
    have htri := dist_triangle x x_j x₀
    rw [dist_comm x_j x₀] at htri
    linarith [Metric.mem_ball.mp hx.2, Metric.mem_ball.mp hx₀.2]
  have hdist_x0x' : dist x'_j x₀ < 22 * r_j := by
    have htri := dist_triangle x'_j x_j x₀
    rw [dist_comm x'_j x_j, dist_comm x_j x₀] at htri
    linarith [Metric.mem_ball.mp hx₀.2]
  have hdiff_k : ∀ k ∈ S_large, |Q k x - Q k x'_j| ≤
      22 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * M₀ * r_j * (2 : ℝ) ^ (-k) := fun k hk ↦ by
    have hk_gt : 40 * r_j < R_ψ * (2 : ℝ) ^ k := (Finset.mem_filter.mp hk).2
    let rk : ℝ := 2 * R_ψ * (2 : ℝ) ^ k
    have hrk_pos : 0 < rk := by dsimp [rk]; positivity
    let Bk : Set (EuclideanSpace ℝ (Fin m)) := E ∩ Metric.ball x₀ rk
    have hBk_meas : MeasurableSet Bk :=
      hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
    have hBk_up : μH[d] Bk ≤ ENNReal.ofReal (((12 : ℝ) ^ m * C) * rk ^ d) :=
      hE.global_upper_bound hd hx₀.1 hrk_pos
    have hBk_fin : μH[d] Bk < ⊤ := hBk_up.trans_lt ENNReal.ofReal_lt_top
    have hψk_zero : ∀ z, R_ψ * (2 : ℝ) ^ k ≤ ‖z‖ → dyadicScaledKernel d ψ k z = 0 := fun z hz ↦ by
      rw [dyadicScaledKernel_apply]
      have h1 : R_ψ ≤ ‖(2 : ℝ) ^ (-k) • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc R_ψ = (2 : ℝ) ^ (-k) * (R_ψ * (2 : ℝ) ^ k) := by
              rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
          _ ≤ (2 : ℝ) ^ (-k) * ‖z‖ := mul_le_mul_of_nonneg_left hz (by positivity)
      rw [hψ_supp _ h1, mul_zero]
    have hψk_lip : ∀ u v, |dyadicScaledKernel d ψ k u - dyadicScaledKernel d ψ k v| ≤
        L_ψ * ((2 : ℝ) ^ (-k)) ^ d * (2 : ℝ) ^ (-k) * ‖u - v‖ := fun u v ↦ by
      rw [dyadicScaledKernel_apply, dyadicScaledKernel_apply, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity)]
      have h1 := hψ_lip ((2 : ℝ) ^ (-k) • u) ((2 : ℝ) ^ (-k) • v)
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
      calc ((2 : ℝ) ^ (-k)) ^ d * |ψ ((2 : ℝ) ^ (-k) • u) - ψ ((2 : ℝ) ^ (-k) • v)|
          ≤ ((2 : ℝ) ^ (-k)) ^ d * (L_ψ * ((2 : ℝ) ^ (-k) * ‖u - v‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = L_ψ * ((2 : ℝ) ^ (-k)) ^ d * (2 : ℝ) ^ (-k) * ‖u - v‖ := by ring
    have hfm_intBk : Integrable fm (μH[d].restrict Bk) := by
      have hL1 : ∫⁻ y in Bk, ENNReal.ofReal |fm y| ∂μH[d] < ⊤ := by
        calc ∫⁻ y in Bk, ENNReal.ofReal |fm y| ∂μH[d]
            ≤ ∫⁻ y in Bk, (1 + ENNReal.ofReal (fm y ^ 2)) ∂μH[d] := by
              refine lintegral_mono fun y ↦ ?_
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith [sq_nonneg (|fm y| - 1), sq_abs (fm y)]
          _ = μH[d] Bk + ∫⁻ y in Bk, ENNReal.ofReal (fm y ^ 2) ∂μH[d] := by
              rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
          _ ≤ μH[d] Bk + ∫⁻ y in E, ENNReal.ofReal (fm y ^ 2) ∂μH[d] :=
              add_le_add_right (lintegral_mono_set Set.inter_subset_left) _
          _ < ⊤ := by
              rw [lintegral_ofReal_sq_eq_ofReal_integral_sq hfm_memLp]
              exact ENNReal.add_lt_top.mpr ⟨hBk_fin, ENNReal.ofReal_lt_top⟩
      refine ⟨hfm_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      simpa only [Real.eNorm_eq_ofReal_abs] using hL1
    have hQ_Bk : ∀ z, dist z x₀ < 22 * r_j →
        Q k z = ∫ y in Bk, dyadicScaledKernel d ψ k (z - y) * fm y ∂μH[d] := fun z hz ↦ by
      have h1 : Q k z = ∫ y in E, dyadicScaledKernel d ψ k (z - y) * fm y ∂μH[d] :=
        integral_congr_ae (hfm_ae.mono fun y hy ↦ by dsimp only; rw [hy])
      have hrhs : (∫ y in Bk, dyadicScaledKernel d ψ k (z - y) * fm y ∂μH[d]) =
          ∫ y in E, Bk.indicator (fun y ↦ dyadicScaledKernel d ψ k (z - y) * fm y) y ∂μH[d] := by
        rw [integral_indicator hBk_meas, Measure.restrict_restrict hBk_meas,
          Set.inter_eq_left.mpr Set.inter_subset_left]
      rw [h1, hrhs]
      refine integral_congr_ae (ae_restrict_of_forall_mem hE.isClosed.measurableSet fun y hyE ↦ ?_)
      dsimp only
      by_cases hyB : y ∈ Bk
      · rw [Set.indicator_of_mem hyB]
      · rw [Set.indicator_of_notMem hyB]
        have hfar0 : rk ≤ dist y x₀ := by
          by_contra hlt; exact hyB ⟨hyE, Metric.mem_ball.mpr (lt_of_not_ge hlt)⟩
        have hfar : R_ψ * (2 : ℝ) ^ k ≤ ‖z - y‖ := by
          rw [← dist_eq_norm, dist_comm]
          have htri := dist_triangle y z x₀
          dsimp only [rk] at hfar0; linarith
        rw [hψk_zero _ hfar, zero_mul]
    have hψ_cont : Continuous ψ := by
      rw [Metric.continuous_iff]
      intro a ε hε
      refine ⟨ε / L_ψ, div_pos hε hL_pos, fun b hb ↦ ?_⟩
      rw [Real.dist_eq]
      calc |ψ b - ψ a| ≤ L_ψ * ‖b - a‖ := hψ_lip b a
        _ = L_ψ * dist b a := by rw [dist_eq_norm]
        _ < L_ψ * (ε / L_ψ) := mul_lt_mul_of_pos_left hb hL_pos
        _ = ε := mul_div_cancel₀ ε hL_pos.ne'
    have hψk_cont : Continuous (dyadicScaledKernel d ψ k) :=
      continuous_const.mul (hψ_cont.comp (continuous_const_smul ((2 : ℝ) ^ (-k))))
    have hψk_bdd : ∀ u, |dyadicScaledKernel d ψ k u| ≤
        (L_ψ * R_ψ + |ψ 0|) * ((2 : ℝ) ^ (-k)) ^ d := fun u ↦ by
      rw [dyadicScaledKernel_apply, abs_mul, abs_of_nonneg (by positivity), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hu : R_ψ ≤ ‖(2 : ℝ) ^ (-k) • u‖
      · rw [hψ_supp _ hu, abs_zero]; positivity
      · have h1 := hψ_lip ((2 : ℝ) ^ (-k) • u) 0
        rw [sub_zero] at h1
        have h2 := abs_sub_abs_le_abs_sub (ψ ((2 : ℝ) ^ (-k) • u)) (ψ 0)
        nlinarith [lt_of_not_ge hu]
    have hint_z : ∀ z, Integrable (fun y ↦ dyadicScaledKernel d ψ k (z - y) * fm y)
        (μH[d].restrict Bk) := fun z ↦ by
      have hm : AEStronglyMeasurable (fun y ↦ dyadicScaledKernel d ψ k (z - y) * fm y)
          (μH[d].restrict Bk) :=
        ((hψk_cont.comp (continuous_const.sub continuous_id)).measurable.mul
          hfm_meas).aestronglyMeasurable
      exact (hfm_intBk.norm.const_mul ((L_ψ * R_ψ + |ψ 0|) * ((2 : ℝ) ^ (-k)) ^ d)).mono' hm
        (ae_of_all _ fun y ↦ by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hψk_bdd _) (norm_nonneg _))
    have hsub_eq : Q k x - Q k x'_j =
        ∫ y in Bk, (dyadicScaledKernel d ψ k (x - y) - dyadicScaledKernel d ψ k (x'_j - y)) * fm y
          ∂μH[d] := by
      rw [hQ_Bk x (by linarith), hQ_Bk x'_j hdist_x0x', ← integral_sub (hint_z x) (hint_z x'_j)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have hball_int : ∫⁻ y in Bk, ENNReal.ofReal |fm y| ∂μH[d] ≤
        ENNReal.ofReal (((12 : ℝ) ^ m * C) * rk ^ d * M₀) := by
      have hμ_ball : (μH[d].restrict E) (Metric.ball x₀ rk) = μH[d] Bk := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
      have hfeq : ∫⁻ y in Bk, ENNReal.ofReal |fm y| ∂μH[d] =
          ∫⁻ y in Metric.ball x₀ rk, ‖f y‖ₑ ∂(μH[d].restrict E) := by
        rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Set.inter_comm]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hfm_ae]
          with y hy
        rw [hy, Real.eNorm_eq_ofReal_abs]
      rw [hfeq]
      calc ∫⁻ y in Metric.ball x₀ rk, ‖f y‖ₑ ∂(μH[d].restrict E)
          ≤ (μH[d].restrict E) (Metric.ball x₀ rk) *
              TauCeti.maximalFunction (μH[d].restrict E) f x₀ :=
            TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hrk_pos
              (hμ_ball ▸ hBk_fin.ne)
        _ ≤ ENNReal.ofReal (((12 : ℝ) ^ m * C) * rk ^ d) * ENNReal.ofReal M₀ := by
            rw [hμ_ball]; exact mul_le_mul' hBk_up hM_x₀
        _ = ENNReal.ofReal (((12 : ℝ) ^ m * C) * rk ^ d * M₀) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hK_c : 0 ≤ L_ψ * ((2 : ℝ) ^ (-k)) ^ d * (2 : ℝ) ^ (-k) * (22 * r_j) := by positivity
    have hdiff_enn : ENNReal.ofReal |Q k x - Q k x'_j| ≤
        ENNReal.ofReal (22 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * M₀ * r_j *
          (2 : ℝ) ^ (-k)) := by
      rw [hsub_eq]
      calc ENNReal.ofReal |∫ y in Bk, (dyadicScaledKernel d ψ k (x - y) -
              dyadicScaledKernel d ψ k (x'_j - y)) * fm y ∂μH[d]|
          ≤ ∫⁻ y in Bk, ‖(dyadicScaledKernel d ψ k (x - y) -
              dyadicScaledKernel d ψ k (x'_j - y)) * fm y‖ₑ ∂μH[d] := by
            rw [← Real.eNorm_eq_ofReal_abs]; exact eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ y in Bk, ENNReal.ofReal (L_ψ * ((2 : ℝ) ^ (-k)) ^ d * (2 : ℝ) ^ (-k) * (22 * r_j)) *
              ENNReal.ofReal |fm y| ∂μH[d] := by
            refine lintegral_mono fun y ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have hsub : (x - y) - (x'_j - y) = x - x'_j := by abel
            have h1 := hψk_lip (x - y) (x'_j - y)
            rw [hsub, ← dist_eq_norm] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left hdist_xx'.le (by positivity))
        _ = ENNReal.ofReal (L_ψ * ((2 : ℝ) ^ (-k)) ^ d * (2 : ℝ) ^ (-k) * (22 * r_j)) *
              ∫⁻ y in Bk, ENNReal.ofReal |fm y| ∂μH[d] :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (L_ψ * ((2 : ℝ) ^ (-k)) ^ d * (2 : ℝ) ^ (-k) * (22 * r_j)) *
              ENNReal.ofReal (((12 : ℝ) ^ m * C) * rk ^ d * M₀) :=
            mul_le_mul_right hball_int _
        _ = ENNReal.ofReal (22 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * M₀ * r_j *
              (2 : ℝ) ^ (-k)) := by
            rw [← ENNReal.ofReal_mul hK_c]
            congr 1
            have hpow : ((2 : ℝ) ^ (-k)) ^ d * rk ^ d = (2 * R_ψ) ^ d := by
              dsimp only [rk]
              rw [mul_pow, ← mul_assoc, mul_comm (((2 : ℝ) ^ (-k)) ^ d), mul_assoc, ← mul_pow,
                zpow_neg, inv_mul_cancel₀ (by positivity), one_pow, mul_one]
            linear_combination (22 * L_ψ * ((12 : ℝ) ^ m * C) * M₀ * r_j * (2 : ℝ) ^ (-k)) * hpow
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdiff_enn
  have hsum_diff : Real.sqrt (∑ k ∈ S_large, (Q k x - Q k x'_j) ^ 2) ≤
      3 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * R_ψ * M₀ := by
    have hgeom : ∑ k ∈ S_large, (2 : ℝ) ^ (-k) ≤ 4 / (40 * r_j / R_ψ) :=
      sum_zpow_neg_le_of_lower_bound S_large (by positivity) fun k hk ↦ by
        have hk_gt : 40 * r_j < R_ψ * (2 : ℝ) ^ k := (Finset.mem_filter.mp hk).2
        rw [div_le_iff₀ hR_pos, mul_comm ((2 : ℝ) ^ k) R_ψ]
        exact hk_gt.le
    calc Real.sqrt (∑ k ∈ S_large, (Q k x - Q k x'_j) ^ 2)
        ≤ ∑ k ∈ S_large, |Q k x - Q k x'_j| := sqrt_sum_sq_le_sum_abs S_large _
      _ ≤ ∑ k ∈ S_large, (22 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * M₀ * r_j) *
            (2 : ℝ) ^ (-k) := Finset.sum_le_sum hdiff_k
      _ = (22 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * M₀ * r_j) *
            ∑ k ∈ S_large, (2 : ℝ) ^ (-k) := (Finset.mul_sum _ _ _).symm
      _ ≤ (22 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * M₀ * r_j) *
            (4 / (40 * r_j / R_ψ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = (22 / 10 : ℝ) * (L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * R_ψ * M₀) := by
          field_simp [hr_j.ne', hR_pos.ne']; ring
      _ ≤ 3 * L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * R_ψ * M₀ := by
          have : 0 ≤ L_ψ * ((12 : ℝ) ^ m * C) * (2 * R_ψ) ^ d * R_ψ * M₀ := by positivity
          linarith
  have htri : Real.sqrt (∑ k ∈ S_large, Q k x ^ 2) ≤
      Real.sqrt (∑ k ∈ S_large, Q k x'_j ^ 2) +
        Real.sqrt (∑ k ∈ S_large, (Q k x - Q k x'_j) ^ 2) := by
    have heq : ∑ k ∈ S_large, Q k x ^ 2 =
        ∑ k ∈ S_large, (Q k x'_j + (Q k x - Q k x'_j)) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    exact sqrt_sum_sq_add_le S_large _ _
  have hmono : Real.sqrt (∑ k ∈ S_large, Q k x'_j ^ 2) ≤ Real.sqrt (∑ k ∈ S, Q k x'_j ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
      fun _ _ _ ↦ sq_nonneg _)
  linarith

private theorem measure_sub_bad_of_piece {m d : ℕ}
    {K Bad : Set (EuclideanSpace ℝ (Fin m))}
    (hK_meas : MeasurableSet K) (hBad_meas : MeasurableSet Bad)
    {a : ℝ} (ha : 0 ≤ a)
    (hK_lo : ENNReal.ofReal (2 * a) ≤ μH[d] K)
    (hBad_hi : μH[d] (K ∩ Bad) ≤ ENNReal.ofReal a) :
    ENNReal.ofReal a ≤ μH[d] (K \ Bad) := by
  have hunion : (K \ Bad) ∪ (K ∩ Bad) = K := Set.sdiff_union_inter K Bad
  have hdisj : Disjoint (K \ Bad) (K ∩ Bad) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2
  have hsum : μH[d] (K \ Bad) + μH[d] (K ∩ Bad) = μH[d] K := by
    rw [← measure_union hdisj (hK_meas.inter hBad_meas), hunion]
  have hineq : ENNReal.ofReal a + ENNReal.ofReal a ≤ μH[d] (K \ Bad) + ENNReal.ofReal a := by
    calc ENNReal.ofReal a + ENNReal.ofReal a
        = ENNReal.ofReal (2 * a) := by rw [← ENNReal.ofReal_add ha ha, two_mul]
      _ ≤ μH[d] K := hK_lo
      _ = μH[d] (K \ Bad) + μH[d] (K ∩ Bad) := hsum.symm
      _ ≤ μH[d] (K \ Bad) + ENNReal.ofReal a := add_le_add_right hBad_hi _
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hineq

private theorem measure_bad_le_of_good_lower {m d : ℕ}
    {Ω Bad : Set (EuclideanSpace ℝ (Fin m))}
    (hΩ_meas : MeasurableSet Ω) (hBad_meas : MeasurableSet Bad)
    (hBad_sub : Bad ⊆ Ω) (hΩ_fin : μH[d] Ω < ⊤)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1)
    (hgood : ENNReal.ofReal η * μH[d] Ω ≤ μH[d] (Ω \ Bad)) :
    μH[d] Bad ≤ ENNReal.ofReal (1 - η) * μH[d] Ω := by
  have hsum : μH[d] Bad + μH[d] (Ω \ Bad) = μH[d] Ω := by
    rw [← measure_union disjoint_sdiff_self_right (hΩ_meas.diff hBad_meas),
      Set.union_sdiff_cancel hBad_sub]
  have hineq : μH[d] Bad + ENNReal.ofReal η * μH[d] Ω ≤
      ENNReal.ofReal (1 - η) * μH[d] Ω + ENNReal.ofReal η * μH[d] Ω := by
    calc μH[d] Bad + ENNReal.ofReal η * μH[d] Ω
        ≤ μH[d] Bad + μH[d] (Ω \ Bad) := add_le_add_right hgood _
      _ = μH[d] Ω := hsum
      _ = (ENNReal.ofReal (1 - η) + ENNReal.ofReal η) * μH[d] Ω := by
          rw [← ENNReal.ofReal_add (by linarith) hη_pos.le, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (1 - η) * μH[d] Ω + ENNReal.ofReal η * μH[d] Ω := add_mul _ _ _
  exact (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ_fin.ne)).mp hineq

/-- **David–Semmes good-`λ` distributional inequality on a uniformly rectifiable set.**
For every $(d, C, \theta, M)$-UR set `E ⊆ ℝ^m`, every `f ∈ L²(μH[d] ⌞ E)`, every finite scale set
`S : Finset ℤ`, and every `t > 0`, the measure of `{x ∈ E | (1 + δ) t < S_S f x ∧ M_E f x ≤ γ t}`
is at most `(1 - η)` times the measure of `{x ∈ E | t < S_S f x}`, where `0 < η < 1`, `δ > 0`,
`γ > 0` depend only on `(m, d, C, θ, M, ψ)` and satisfy `(1 + δ) ^ 2 * (1 - η) ≤ 1 - η / 2`. -/
public theorem ur_squareFunction_goodLambda {m d : ℕ} (hd : 1 ≤ d)
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) {M : ℝ≥0} (hM : 0 < (M : ℝ))
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ η δ γ : ℝ, 0 < η ∧ η < 1 ∧ 0 < δ ∧ 0 < γ ∧
      (1 + δ) ^ 2 * (1 - η) ≤ 1 - η / 2 ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsUniformlyRectifiableSetWith d C θ M E →
        ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
          ∀ (S : Finset ℤ) {t : ℝ}, 0 < t →
            μH[d] {x ∈ E | (1 + δ) * t < Real.sqrt (∑ k ∈ S,
                (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∧
              TauCeti.maximalFunction (μH[d].restrict E) f x ≤ ENNReal.ofReal (γ * t)} ≤
              ENNReal.ofReal (1 - η) *
                μH[d] {x ∈ E | t < Real.sqrt (∑ k ∈ S,
                  (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2)} := by
  obtain ⟨R_ψ, _, L_ψ, hR_ge, _, hL_ge, hψ_supp, _, hψ_lip⟩ := hψ.exists_support_sup_lip_bounds
  have hR_pos : 0 < R_ψ := by linarith
  have hL_pos : 0 < L_ψ := by linarith
  obtain ⟨θ', C_Γ, L₁, L₂, hθ', hC_Γ, hL₁, hL₂, hBP⟩ :=
    exists_global_bilipschitz_of_ur (m := m) (d := d) hd hC hθ hM
  obtain ⟨C_smear, hCsmear_pos, hsmear⟩ :=
    PaperLib.Analysis.QuantitativeRectifiability.bilipschitz_piece_smearing_weak11
      (m := m) (d := d) hd hC hC_Γ hL₁ hL₂ hψ
  let C_glob : ℝ := (12 : ℝ) ^ m * C
  have hCglob_pos : 0 < C_glob := by dsimp [C_glob]; positivity
  let C_large : ℝ := 3 * L_ψ * C_glob * (2 * R_ψ) ^ d * R_ψ
  have hClarge_pos : 0 < C_large := by dsimp [C_large]; positivity
  let c₀ : ℝ := min C⁻¹ (θ' / 2)
  have hc₀_pos : 0 < c₀ := lt_min (inv_pos.mpr hC) (half_pos hθ')
  let η : ℝ := min (1 / 2) (c₀ / (2 * C_glob * (5 : ℝ) ^ d))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_lt : η < 1 := lt_of_le_of_lt hη_half (by norm_num)
  have hη_c0 : η * (C_glob * (5 : ℝ) ^ d) ≤ c₀ := by
    have h1 : η ≤ c₀ / (2 * C_glob * (5 : ℝ) ^ d) := min_le_right _ _
    have h2 : η * (2 * C_glob * (5 : ℝ) ^ d) ≤ c₀ :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith [show (0 : ℝ) < C_glob * (5 : ℝ) ^ d by positivity]
  let δ : ℝ := min (1 / 2) (η / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eta : δ ≤ η / 8 := min_le_right _ _
  have hjump : (1 + δ) ^ 2 * (1 - η) ≤ 1 - η / 2 := by
    have hsq : δ ^ 2 ≤ δ / 2 := by nlinarith
    nlinarith
  let γ : ℝ := min (δ / (2 * C_large)) (θ' * δ / (4 * C_smear * C_glob * (51 : ℝ) ^ d))
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_large : C_large * γ ≤ δ / 2 := by
    have h1 : γ ≤ δ / (2 * C_large) := min_le_left _ _
    have h2 : γ * (2 * C_large) ≤ δ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  have hγ_smear : (C_smear / (δ / 2)) * (C_glob * (51 : ℝ) ^ d * γ) ≤ θ' / 2 := by
    have h1 : γ ≤ θ' * δ / (4 * C_smear * C_glob * (51 : ℝ) ^ d) := min_le_right _ _
    have h2 : γ * (4 * C_smear * C_glob * (51 : ℝ) ^ d) ≤ θ' * δ :=
      (le_div_iff₀ (by positivity)).mp h1
    have h3 : (C_smear / (δ / 2)) * (C_glob * (51 : ℝ) ^ d * γ) =
        (γ * (4 * C_smear * C_glob * (51 : ℝ) ^ d)) / (2 * δ) := by
      field_simp [hδ_pos.ne']; ring
    rw [h3, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨η, δ, γ, hη_pos, hη_lt, hδ_pos, hγ_pos, hjump, fun E hUR f hf S t ht ↦ ?_⟩
  have hE : IsADRegularSetWith d C E := hUR.isADRegularSetWith
  have hloc_E : IsLocallyFiniteMeasure (μH[d].restrict E) := hE.isLocallyFiniteMeasure_restrict
  have : SigmaFinite (μH[d].restrict E) := inferInstance
  let Q : ℤ → EuclideanSpace ℝ (Fin m) → ℝ := fun k x ↦
    ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]
  let Sf : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ Real.sqrt (∑ k ∈ S, Q k x ^ 2)
  have hSf_cont : Continuous Sf := continuous_finiteScale_squareFunction hd hC hE hψ hf S
  let Ω : Set (EuclideanSpace ℝ (Fin m)) := {x ∈ E | t < Sf x}
  let Bad : Set (EuclideanSpace ℝ (Fin m)) :=
    {x ∈ E | (1 + δ) * t < Sf x ∧ TauCeti.maximalFunction (μH[d].restrict E) f x ≤
      ENNReal.ofReal (γ * t)}
  have hΩ_meas : MeasurableSet Ω :=
    hE.isClosed.measurableSet.inter (measurableSet_lt measurable_const hSf_cont.measurable)
  have hM_meas : Measurable (TauCeti.maximalFunction (μH[d].restrict E) f) := by
    let fm := hf.aestronglyMeasurable.mk f
    have heq : TauCeti.maximalFunction (μH[d].restrict E) f =
        TauCeti.maximalFunction (μH[d].restrict E) fm := by
      ext x
      exact TauCeti.maximalFunction_congr_ae
        (hf.aestronglyMeasurable.ae_eq_mk.mono fun y hy ↦ by rw [hy])
    rw [heq]
    exact TauCeti.measurable_maximalFunction_of_sFinite
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.eNorm.aemeasurable
  have hBad_meas : MeasurableSet Bad :=
    hE.isClosed.measurableSet.inter
      ((measurableSet_lt measurable_const hSf_cont.measurable).inter
        (measurableSet_le hM_meas measurable_const))
  have hBad_sub_Ω : Bad ⊆ Ω := fun x hx ↦ ⟨hx.1, by nlinarith [hx.2.1]⟩
  have hΩ_fin : μH[d] Ω < ⊤ := measure_superlevel_squareFunction_lt_top hd hC hE hψ hf S ht
  change μH[d] Bad ≤ ENNReal.ofReal (1 - η) * μH[d] Ω
  -- Handle the degenerate zero-diameter case (`E` a singleton).
  by_cases hdiam0 : Metric.ediam E = 0
  · obtain ⟨e₀, he₀⟩ := hE.nonempty
    have hE_eq : E = {e₀} :=
      (Set.subsingleton_iff_singleton he₀).mp (Metric.ediam_eq_zero_iff.mp hdiam0)
    have hμE0 : μH[d] E = 0 := by
      rw [hE_eq]
      exact (Measure.nullSingletonClass_hausdorff _
        (by positivity : (0 : ℝ) < (d : ℝ))).measure_singleton e₀
    have hBad0 : μH[d] Bad = 0 :=
      le_antisymm ((measure_mono (show Bad ⊆ E from fun x hx ↦ hx.1)).trans hμE0.le) bot_le
    rw [hBad0]; exact bot_le
  -- Split into Case 1 (`Ω = E`) and Case 2 (`E \ Ω` nonempty).
  by_cases hdiff_ne : (E \ Ω).Nonempty
  swap
  · -- Case 1: `Ω = E`, so `μH[d] E = μH[d] Ω < ⊤` and `0 < ediam E < ⊤`.
    have hΩ_eq_E : Ω = E := by
      ext x; constructor
      · exact fun hx ↦ hx.1
      · intro hxE
        by_contra hxΩ
        exact hdiff_ne ⟨x, hxE, hxΩ⟩
    obtain ⟨x₀, hx₀⟩ := hE.nonempty
    have hE_fin : μH[d] E < ⊤ := hΩ_eq_E ▸ hΩ_fin
    have hdiam_lt_top : Metric.ediam E < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      let Rbig : ℝ := max 1 (C * (μH[d] E).toReal + 1)
      have hRbig_ge1 : 1 ≤ Rbig := le_max_left _ _
      have hRbig_pos : 0 < Rbig := lt_of_lt_of_le zero_lt_one hRbig_ge1
      have hlo := hE.lower_bound hx₀ hRbig_pos (htop ▸ le_top)
      have hle : ENNReal.ofReal (C⁻¹ * Rbig ^ d) ≤ μH[d] E :=
        hlo.trans (measure_mono Set.inter_subset_left)
      rw [← ENNReal.ofReal_toReal hE_fin.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
        at hle
      have hpow : Rbig ≤ Rbig ^ d := le_self_pow₀ hRbig_ge1 (by omega)
      have h1 : C * (μH[d] E).toReal + 1 ≤ Rbig := le_max_right _ _
      have h2 : C⁻¹ * (C * (μH[d] E).toReal + 1) ≤ (μH[d] E).toReal :=
        (mul_le_mul_of_nonneg_left (h1.trans hpow) (inv_nonneg.mpr hC.le)).trans hle
      have h3 : C * (C⁻¹ * (C * (μH[d] E).toReal + 1)) ≤ C * (μH[d] E).toReal :=
        mul_le_mul_of_nonneg_left h2 hC.le
      rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h3
      linarith
    let D : ℝ := (Metric.ediam E).toReal
    have hD_pos : 0 < D := ENNReal.toReal_pos hdiam0 hdiam_lt_top.ne
    have hD_eq : ENNReal.ofReal D = Metric.ediam E := ENNReal.ofReal_toReal hdiam_lt_top.ne
    by_cases hex : ∃ x₁ ∈ E,
        TauCeti.maximalFunction (μH[d].restrict E) f x₁ ≤ ENNReal.ofReal (γ * t)
    swap
    · have hBad_empty : Bad = ∅ := by
        ext x; simp only [Bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxE _; exact fun hM ↦ hex ⟨x, hxE, hM⟩
      rw [hBad_empty, measure_empty]; exact bot_le
    obtain ⟨x₁, hx₁E, hMx₁⟩ := hex
    obtain ⟨g, K, hK_cpt, hK_sub, hK_lo, hK_emb, hg_lip, hg_anti, hΓ_adr, hΓ_diam⟩ :=
      hBP hUR hx₀ hD_pos hD_eq.le
    have hE_sub_ball : ∀ z ∈ E, E ⊆ Metric.ball z (50 * D) := fun z hz y hy ↦ by
      rw [Metric.mem_ball]
      have hed : edist y z ≤ ENNReal.ofReal D := hD_eq ▸ Metric.edist_le_ediam_of_mem hy hz
      rw [edist_dist] at hed
      have hdle : dist y z ≤ D := (ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp hed
      linarith
    let f₁ : EuclideanSpace ℝ (Fin m) → ℝ := (Metric.ball x₀ (50 * D)).indicator f
    have hf₁_memLp : MemLp f₁ 2 (μH[d].restrict E) :=
      hf.indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
    have hf₁_eqE : ∀ y ∈ E, f₁ y = f y := fun y hy ↦
      Set.indicator_of_mem (hE_sub_ball x₀ hx₀ hy) f
    have hQ_eq : ∀ k x, ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f₁ y ∂μH[d] = Q k x :=
      fun k x ↦ integral_congr_ae (ae_restrict_of_forall_mem hE.isClosed.measurableSet
        fun y hy ↦ by dsimp only; rw [hf₁_eqE y hy])
    have hKBad_sub : K ∩ Bad ⊆ {x ∈ K | (δ / 2) * t < Real.sqrt (∑ k ∈ S,
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f₁ y ∂μH[d]) ^ 2)} := by
      intro x ⟨hxK, hxBad⟩
      refine ⟨hxK, ?_⟩
      simp_rw [hQ_eq]
      exact lt_trans (by nlinarith) hxBad.2.1
    have hf₁_L1 : ∫⁻ y in E, ENNReal.ofReal |f₁ y| ∂μH[d] ≤
        ENNReal.ofReal (C_glob * (51 * D) ^ d * (γ * t)) := by
      have hE_sub51 : E ⊆ Metric.ball x₁ (51 * D) :=
        (hE_sub_ball x₁ hx₁E).trans (Metric.ball_subset_ball (by linarith))
      have hμ_ball : (μH[d].restrict E) (Metric.ball x₁ (51 * D)) =
          μH[d] (E ∩ Metric.ball x₁ (51 * D)) := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
      have hup := hE.global_upper_bound hd hx₁E (by positivity : 0 < 51 * D)
      have heq1 : ∫⁻ y in E, ENNReal.ofReal |f₁ y| ∂μH[d] =
          ∫⁻ y in Metric.ball x₁ (51 * D), ‖f y‖ₑ ∂(μH[d].restrict E) := by
        rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
          Set.inter_eq_right.mpr hE_sub51]
        refine lintegral_congr_ae
          (ae_restrict_of_forall_mem hE.isClosed.measurableSet fun y hy ↦ ?_)
        dsimp only
        rw [hf₁_eqE y hy, Real.eNorm_eq_ofReal_abs]
      rw [heq1]
      calc ∫⁻ y in Metric.ball x₁ (51 * D), ‖f y‖ₑ ∂(μH[d].restrict E)
          ≤ (μH[d].restrict E) (Metric.ball x₁ (51 * D)) *
              TauCeti.maximalFunction (μH[d].restrict E) f x₁ :=
            TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (by positivity)
              (hμ_ball ▸ (hup.trans_lt ENNReal.ofReal_lt_top).ne)
        _ ≤ ENNReal.ofReal (C_glob * (51 * D) ^ d) * ENNReal.ofReal (γ * t) := by
            rw [hμ_ball]; exact mul_le_mul' hup hMx₁
        _ = ENNReal.ofReal (C_glob * (51 * D) ^ d * (γ * t)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hKBad_le : μH[d] (K ∩ Bad) ≤ ENNReal.ofReal (θ' / 2 * D ^ d) := by
      have hsm := hsmear hE hg_lip hg_anti hΓ_adr hΓ_diam hx₀ hD_pos hK_cpt hK_sub hK_emb S
        hf₁_memLp (show 0 < (δ / 2) * t by positivity)
      calc μH[d] (K ∩ Bad)
          ≤ ENNReal.ofReal (C_smear / ((δ / 2) * t)) *
              ∫⁻ y in E, ENNReal.ofReal |f₁ y| ∂μH[d] := (measure_mono hKBad_sub).trans hsm
        _ ≤ ENNReal.ofReal (C_smear / ((δ / 2) * t)) *
              ENNReal.ofReal (C_glob * (51 * D) ^ d * (γ * t)) := mul_le_mul_right hf₁_L1 _
        _ = ENNReal.ofReal (((C_smear / (δ / 2)) * (C_glob * (51 : ℝ) ^ d * γ)) * D ^ d) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [mul_pow]; field_simp [hδ_pos.ne', ht.ne']
        _ ≤ ENNReal.ofReal (θ' / 2 * D ^ d) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hγ_smear (by positivity))
    have hKdiff : ENNReal.ofReal (θ' / 2 * D ^ d) ≤ μH[d] (K \ Bad) :=
      measure_sub_bad_of_piece hK_cpt.isClosed.measurableSet hBad_meas (by positivity)
        (by simpa [show 2 * (θ' / 2 * D ^ d) = θ' * D ^ d by ring] using hK_lo) hKBad_le
    have hE_up : μH[d] E ≤ ENNReal.ofReal (C_glob * (5 * D) ^ d) := by
      have hsub : E ⊆ E ∩ Metric.ball x₀ (5 * D) := fun y hy ↦ by
        refine ⟨hy, Metric.mem_ball.mpr ?_⟩
        have hed : edist y x₀ ≤ ENNReal.ofReal D := hD_eq ▸ Metric.edist_le_ediam_of_mem hy hx₀
        rw [edist_dist] at hed
        linarith [(ENNReal.ofReal_le_ofReal_iff hD_pos.le).mp hed]
      exact (measure_mono hsub).trans (hE.global_upper_bound hd hx₀ (by positivity))
    have hgood : ENNReal.ofReal η * μH[d] Ω ≤ μH[d] (Ω \ Bad) := by
      rw [hΩ_eq_E]
      calc ENNReal.ofReal η * μH[d] E
          ≤ ENNReal.ofReal η * ENNReal.ofReal (C_glob * (5 * D) ^ d) :=
            mul_le_mul_right hE_up _
        _ = ENNReal.ofReal (η * (C_glob * (5 : ℝ) ^ d) * D ^ d) := by
            rw [← ENNReal.ofReal_mul hη_pos.le]; congr 1; rw [mul_pow]; ring
        _ ≤ ENNReal.ofReal (c₀ * D ^ d) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hη_c0 (by positivity))
        _ ≤ ENNReal.ofReal (θ' / 2 * D ^ d) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        _ ≤ μH[d] (K \ Bad) := hKdiff
        _ ≤ μH[d] (E \ Bad) := measure_mono (Set.sdiff_subset_sdiff_left fun x hx ↦ (hK_sub hx).1)
    exact measure_bad_le_of_good_lower hΩ_meas hBad_meas hBad_sub_Ω hΩ_fin hη_pos hη_lt hgood
  -- Case 2: `E \ Ω` is nonempty. Apply the Vitali 5r covering lemma on `Ω`.
  have hdiff_closed : IsClosed (E \ Ω) := by
    have heq : E \ Ω = E ∩ Sf ⁻¹' Set.Iic t := by
      ext x; simp only [Ω, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Iic, not_and, not_lt]
      exact ⟨fun ⟨hxE, h⟩ ↦ ⟨hxE, h hxE⟩, fun ⟨hxE, hle⟩ ↦ ⟨hxE, fun _ ↦ hle⟩⟩
    rw [heq]
    exact hE.isClosed.inter (isClosed_Iic.preimage hSf_cont)
  let r : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ Metric.infDist x (E \ Ω) / 20
  have hr_pos : ∀ x ∈ Ω, 0 < r x := fun x hx ↦ by
    have hnot : x ∉ E \ Ω := fun h ↦ h.2 hx
    exact div_pos ((hdiff_closed.notMem_iff_infDist_pos hdiff_ne).mp hnot) (by norm_num)
  have hB5_sub : ∀ x ∈ Ω, E ∩ Metric.ball x (5 * r x) ⊆ Ω := fun x hx y ⟨hyE, hyB⟩ ↦ by
    by_contra hyΩ
    have h1 : Metric.infDist x (E \ Ω) ≤ dist x y := Metric.infDist_le_dist_of_mem ⟨hyE, hyΩ⟩
    have h2 : dist y x < 5 * r x := Metric.mem_ball.mp hyB
    rw [dist_comm] at h2
    have h3 : 0 < r x := hr_pos x hx
    dsimp only [r] at h2 h3; linarith
  have hB1_sub : ∀ x ∈ Ω, E ∩ Metric.ball x (r x) ⊆ Ω := fun x hx ↦
    (Set.inter_subset_inter_right E (Metric.ball_subset_ball (by linarith [hr_pos x hx]))).trans
      (hB5_sub x hx)
  have hr_diam : ∀ x ∈ Ω, ENNReal.ofReal (r x) ≤ Metric.ediam E := fun x hx ↦ by
    have hlt : Metric.infDist x (E \ Ω) < 21 * r x := by
      have := hr_pos x hx; dsimp only [r] at this ⊢; linarith
    obtain ⟨x', hx', hdx'⟩ := (Metric.infDist_lt_iff hdiff_ne).mp hlt
    have hle : r x ≤ dist x x' := by
      have h1 : Metric.infDist x (E \ Ω) ≤ dist x x' := Metric.infDist_le_dist_of_mem hx'
      have := hr_pos x hx; dsimp only [r] at this ⊢; linarith
    calc ENNReal.ofReal (r x)
        ≤ ENNReal.ofReal (dist x x') := ENNReal.ofReal_le_ofReal hle
      _ = edist x x' := (edist_dist x x').symm
      _ ≤ Metric.ediam E := Metric.edist_le_ediam_of_mem hx.1 hx'.1
  let R_max : ℝ := max 1 (C * (μH[d] Ω).toReal)
  have hr_bdd : ∀ x ∈ Ω, r x ≤ R_max := fun x hx ↦ by
    have hlo : ENNReal.ofReal (C⁻¹ * r x ^ d) ≤ μH[d] Ω :=
      (hE.lower_bound hx.1 (hr_pos x hx) (hr_diam x hx)).trans (measure_mono (hB1_sub x hx))
    rw [← ENNReal.ofReal_toReal hΩ_fin.ne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      at hlo
    have hpow_le : r x ^ d ≤ C * (μH[d] Ω).toReal := by
      have h1 := mul_le_mul_of_nonneg_left hlo hC.le
      rwa [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at h1
    by_cases h1 : r x ≤ 1
    · exact h1.trans (le_max_left _ _)
    · exact ((le_self_pow₀ (le_of_not_ge h1) (by omega)).trans hpow_le).trans (le_max_right _ _)
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball Ω id r R_max hr_bdd 5 (by norm_num)
  have hu_count : u.Countable :=
    hu_disj.countable_of_isOpen (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Metric.nonempty_ball.mpr (hr_pos x (hu_sub hx)))
  have : Countable u := hu_count.to_subtype
  -- Local good-set lower bound on every disjoint Vitali ball `E ∩ B(x_j, r_j)`.
  have hlocal : ∀ j : u,
      ENNReal.ofReal η * μH[d] (E ∩ Metric.ball j.1 (5 * r j.1)) ≤
        μH[d] ((E ∩ Metric.ball j.1 (r j.1)) \ Bad) := fun j ↦ by
    have hjΩ : j.1 ∈ Ω := hu_sub j.2
    have hrj : 0 < r j.1 := hr_pos j.1 hjΩ
    have hB5_up : μH[d] (E ∩ Metric.ball j.1 (5 * r j.1)) ≤
        ENNReal.ofReal (C_glob * (5 * r j.1) ^ d) :=
      hE.global_upper_bound hd hjΩ.1 (by positivity)
    suffices hcore : ENNReal.ofReal (c₀ * r j.1 ^ d) ≤
        μH[d] ((E ∩ Metric.ball j.1 (r j.1)) \ Bad) by
      calc ENNReal.ofReal η * μH[d] (E ∩ Metric.ball j.1 (5 * r j.1))
          ≤ ENNReal.ofReal η * ENNReal.ofReal (C_glob * (5 * r j.1) ^ d) :=
            mul_le_mul_right hB5_up _
        _ = ENNReal.ofReal (η * (C_glob * (5 : ℝ) ^ d) * r j.1 ^ d) := by
            rw [← ENNReal.ofReal_mul hη_pos.le]; congr 1; rw [mul_pow]; ring
        _ ≤ ENNReal.ofReal (c₀ * r j.1 ^ d) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hη_c0 (by positivity))
        _ ≤ μH[d] ((E ∩ Metric.ball j.1 (r j.1)) \ Bad) := hcore
    by_cases hex0 : ∃ x₀ ∈ E ∩ Metric.ball j.1 (r j.1),
        TauCeti.maximalFunction (μH[d].restrict E) f x₀ ≤ ENNReal.ofReal (γ * t)
    swap
    · -- Subcase 2A: no point in `B_j` has `M_E f ≤ γ t`, so `B_j \ Bad = B_j`.
      have hdisj_bad : (E ∩ Metric.ball j.1 (r j.1)) \ Bad = E ∩ Metric.ball j.1 (r j.1) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, and_iff_left_iff_imp]
        intro hx hbad; exact hex0 ⟨x, hx, hbad.2.2⟩
      rw [hdisj_bad]
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (by positivity))).trans (hE.lower_bound hjΩ.1 hrj (hr_diam j.1 hjΩ))
    -- Subcase 2B: pick `x₀ ∈ B_j` with `M_E f x₀ ≤ γ t`, split scales, and apply smearing.
    obtain ⟨x₀, hx₀, hMx₀⟩ := hex0
    have hlt' : Metric.infDist j.1 (E \ Ω) < 21 * r j.1 := by
      have hrj' : 0 < Metric.infDist j.1 (E \ Ω) / 20 := hrj
      dsimp only [r]; linarith
    obtain ⟨x'_j, hx'_j, hdist'⟩ := (Metric.infDist_lt_iff hdiff_ne).mp hlt'
    have hSf_x' : Sf x'_j ≤ t := by
      by_contra hgt; exact hx'_j.2 ⟨hx'_j.1, lt_of_not_ge hgt⟩
    obtain ⟨g, K, hK_cpt, hK_sub, hK_lo, hK_emb, hg_lip, hg_anti, hΓ_adr, hΓ_diam⟩ :=
      hBP hUR hjΩ.1 hrj (hr_diam j.1 hjΩ)
    let S_small : Finset ℤ := S.filter (fun k ↦ R_ψ * (2 : ℝ) ^ k ≤ 40 * r j.1)
    let S_large : Finset ℤ := S.filter (fun k ↦ 40 * r j.1 < R_ψ * (2 : ℝ) ^ k)
    let f₁ : EuclideanSpace ℝ (Fin m) → ℝ := (Metric.ball j.1 (50 * r j.1)).indicator f
    have hf₁_memLp : MemLp f₁ 2 (μH[d].restrict E) :=
      hf.indicator Metric.isOpen_ball.measurableSet.nullMeasurableSet
    have hQ_small_eq : ∀ k ∈ S_small, ∀ x ∈ K,
        ∫ y in E, dyadicScaledKernel d ψ k (x - y) * f₁ y ∂μH[d] = Q k x := fun k hk x hxK ↦ by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [f₁]
      by_cases hyB : y ∈ Metric.ball j.1 (50 * r j.1)
      · rw [Set.indicator_of_mem hyB]
      · rw [Set.indicator_of_notMem hyB, mul_zero]
        have hfar_j : 50 * r j.1 ≤ dist y j.1 := by
          by_contra hlt; exact hyB (Metric.mem_ball.mpr (lt_of_not_ge hlt))
        have hxk : R_ψ * (2 : ℝ) ^ k ≤ 40 * r j.1 := (Finset.mem_filter.mp hk).2
        have hfar : R_ψ * (2 : ℝ) ^ k ≤ ‖x - y‖ := by
          rw [← dist_eq_norm, dist_comm]
          have htri := dist_triangle y x j.1
          linarith [Metric.mem_ball.mp (hK_sub hxK).2]
        have h0 : dyadicScaledKernel d ψ k (x - y) = 0 := by
          rw [dyadicScaledKernel_apply]
          have h1 : R_ψ ≤ ‖(2 : ℝ) ^ (-k) • (x - y)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            calc R_ψ = (2 : ℝ) ^ (-k) * (R_ψ * (2 : ℝ) ^ k) := by
                  rw [zpow_neg]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
              _ ≤ (2 : ℝ) ^ (-k) * ‖x - y‖ := mul_le_mul_of_nonneg_left hfar (by positivity)
          rw [hψ_supp _ h1, mul_zero]
        rw [h0, zero_mul]
    have hKBad_sub : K ∩ Bad ⊆ {x ∈ K | (δ / 2) * t < Real.sqrt (∑ k ∈ S_small,
        (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f₁ y ∂μH[d]) ^ 2)} := by
      intro x ⟨hxK, hxBad⟩
      refine ⟨hxK, ?_⟩
      have hsum_split : ∑ k ∈ S, Q k x ^ 2 =
          ∑ k ∈ S_small, Q k x ^ 2 + ∑ k ∈ S_large, Q k x ^ 2 := by
        have h1 := (Finset.sum_filter_add_sum_filter_not S
          (fun k ↦ R_ψ * (2 : ℝ) ^ k ≤ 40 * r j.1) (fun k ↦ Q k x ^ 2)).symm
        rw [h1]; congr 1
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k; simp only [S_large, Finset.mem_filter, not_le]
      have hsqrt_split : Sf x ≤
          Real.sqrt (∑ k ∈ S_small, Q k x ^ 2) + Real.sqrt (∑ k ∈ S_large, Q k x ^ 2) := by
        dsimp only [Sf]; rw [hsum_split]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt (Finset.sum_nonneg (s := S_small) fun k _ ↦ sq_nonneg (Q k x)),
          Real.sq_sqrt (Finset.sum_nonneg (s := S_large) fun k _ ↦ sq_nonneg (Q k x)),
          Real.sqrt_nonneg (∑ k ∈ S_small, Q k x ^ 2),
          Real.sqrt_nonneg (∑ k ∈ S_large, Q k x ^ 2)]
      have hlarge := large_scale_comparison hd hC hR_ge hL_pos hψ_supp hψ_lip hE hf hrj
        (by positivity) hdist' hx₀ hMx₀ S (hK_sub hxK)
      have hsmall_eq : ∑ k ∈ S_small,
            (∫ y in E, dyadicScaledKernel d ψ k (x - y) * f₁ y ∂μH[d]) ^ 2 =
          ∑ k ∈ S_small, Q k x ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hQ_small_eq k hk x hxK]
      rw [hsmall_eq]
      have hlarge_le : Real.sqrt (∑ k ∈ S_large, Q k x ^ 2) ≤ t + (δ / 2) * t := by
        have h1 : C_large * (γ * t) ≤ (δ / 2) * t := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hγ_large ht.le
        dsimp only [C_large, C_glob] at h1
        dsimp only [S_large, Q] at hlarge
        linarith [hxBad.2.1]
      linarith [hxBad.2.1]
    have hf₁_L1 : ∫⁻ y in E, ENNReal.ofReal |f₁ y| ∂μH[d] ≤
        ENNReal.ofReal (C_glob * (51 * r j.1) ^ d * (γ * t)) := by
      have hball_sub : Metric.ball j.1 (50 * r j.1) ⊆ Metric.ball x₀ (51 * r j.1) := by
        intro y hy
        rw [Metric.mem_ball] at hy ⊢
        have htri := dist_triangle y j.1 x₀
        rw [dist_comm j.1 x₀] at htri
        linarith [Metric.mem_ball.mp hx₀.2]
      have hμ_ball : (μH[d].restrict E) (Metric.ball x₀ (51 * r j.1)) =
          μH[d] (E ∩ Metric.ball x₀ (51 * r j.1)) := by
        rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_comm]
      have hup := hE.global_upper_bound hd hx₀.1 (by positivity : 0 < 51 * r j.1)
      calc ∫⁻ y in E, ENNReal.ofReal |f₁ y| ∂μH[d]
          = ∫⁻ y in Metric.ball j.1 (50 * r j.1), ‖f y‖ₑ ∂(μH[d].restrict E) := by
            have hind : (fun y ↦ ENNReal.ofReal |f₁ y|) =
                (Metric.ball j.1 (50 * r j.1)).indicator (fun y ↦ ‖f y‖ₑ) := by
              ext y; dsimp only [f₁]
              by_cases hy : y ∈ Metric.ball j.1 (50 * r j.1)
              · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.eNorm_eq_ofReal_abs]
              · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, abs_zero,
                  ENNReal.ofReal_zero]
            rw [hind, lintegral_indicator Metric.isOpen_ball.measurableSet]
        _ ≤ ∫⁻ y in Metric.ball x₀ (51 * r j.1), ‖f y‖ₑ ∂(μH[d].restrict E) :=
            lintegral_mono_set hball_sub
        _ ≤ (μH[d].restrict E) (Metric.ball x₀ (51 * r j.1)) *
              TauCeti.maximalFunction (μH[d].restrict E) f x₀ :=
            TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction (by positivity)
              (hμ_ball ▸ (hup.trans_lt ENNReal.ofReal_lt_top).ne)
        _ ≤ ENNReal.ofReal (C_glob * (51 * r j.1) ^ d) * ENNReal.ofReal (γ * t) := by
            rw [hμ_ball]; exact mul_le_mul' hup hMx₀
        _ = ENNReal.ofReal (C_glob * (51 * r j.1) ^ d * (γ * t)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have hKBad_le : μH[d] (K ∩ Bad) ≤ ENNReal.ofReal (θ' / 2 * r j.1 ^ d) := by
      have hsm := hsmear hE hg_lip hg_anti hΓ_adr hΓ_diam hjΩ.1 hrj hK_cpt hK_sub hK_emb S_small
        hf₁_memLp (show 0 < (δ / 2) * t by positivity)
      calc μH[d] (K ∩ Bad)
          ≤ ENNReal.ofReal (C_smear / ((δ / 2) * t)) *
              ∫⁻ y in E, ENNReal.ofReal |f₁ y| ∂μH[d] := (measure_mono hKBad_sub).trans hsm
        _ ≤ ENNReal.ofReal (C_smear / ((δ / 2) * t)) *
              ENNReal.ofReal (C_glob * (51 * r j.1) ^ d * (γ * t)) := mul_le_mul_right hf₁_L1 _
        _ = ENNReal.ofReal (((C_smear / (δ / 2)) * (C_glob * (51 : ℝ) ^ d * γ)) * r j.1 ^ d) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [mul_pow]; field_simp [hδ_pos.ne', ht.ne']
        _ ≤ ENNReal.ofReal (θ' / 2 * r j.1 ^ d) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hγ_smear (by positivity))
    have hKdiff : ENNReal.ofReal (θ' / 2 * r j.1 ^ d) ≤ μH[d] (K \ Bad) :=
      measure_sub_bad_of_piece hK_cpt.isClosed.measurableSet hBad_meas (by positivity)
        (by simpa [show 2 * (θ' / 2 * r j.1 ^ d) = θ' * r j.1 ^ d by ring] using hK_lo) hKBad_le
    calc ENNReal.ofReal (c₀ * r j.1 ^ d)
        ≤ ENNReal.ofReal (θ' / 2 * r j.1 ^ d) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
      _ ≤ μH[d] (K \ Bad) := hKdiff
      _ ≤ μH[d] ((E ∩ Metric.ball j.1 (r j.1)) \ Bad) :=
          measure_mono (Set.sdiff_subset_sdiff_left hK_sub)
  -- Sum the local good-set lower bounds over the countable Vitali subfamily `u`.
  have hΩ_cov : Ω ⊆ ⋃ j : u, (E ∩ Metric.ball j.1 (5 * r j.1)) := by
    intro x hx
    obtain ⟨b, hbu, hsub⟩ := hu_cov x hx
    exact Set.mem_iUnion.mpr ⟨⟨b, hbu⟩, hx.1, hsub (Metric.mem_ball_self (hr_pos x hx))⟩
  have hdisj_good :
      Pairwise (Function.onFun Disjoint fun j : u ↦ (E ∩ Metric.ball j.1 (r j.1)) \ Bad) := by
    intro a b hab
    have hball : Disjoint (Metric.ball a.1 (r a.1)) (Metric.ball b.1 (r b.1)) :=
      hu_disj a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
    exact hball.mono (Set.sdiff_subset.trans Set.inter_subset_right)
      (Set.sdiff_subset.trans Set.inter_subset_right)
  have hmeas_good : ∀ j : u, MeasurableSet ((E ∩ Metric.ball j.1 (r j.1)) \ Bad) := fun _ ↦
    (hE.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet).diff hBad_meas
  have hunion_sub : (⋃ j : u, (E ∩ Metric.ball j.1 (r j.1)) \ Bad) ⊆ Ω \ Bad :=
    Set.iUnion_subset fun j ↦ Set.sdiff_subset_sdiff_left (hB1_sub j.1 (hu_sub j.2))
  have hgood : ENNReal.ofReal η * μH[d] Ω ≤ μH[d] (Ω \ Bad) := by
    calc ENNReal.ofReal η * μH[d] Ω
        ≤ ENNReal.ofReal η * μH[d] (⋃ j : u, (E ∩ Metric.ball j.1 (5 * r j.1))) :=
          mul_le_mul_right (measure_mono hΩ_cov) _
      _ ≤ ENNReal.ofReal η * ∑' j : u, μH[d] (E ∩ Metric.ball j.1 (5 * r j.1)) :=
          mul_le_mul_right (measure_iUnion_le _) _
      _ = ∑' j : u, ENNReal.ofReal η * μH[d] (E ∩ Metric.ball j.1 (5 * r j.1)) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' j : u, μH[d] ((E ∩ Metric.ball j.1 (r j.1)) \ Bad) := tsum_le_tsum hlocal
      _ = μH[d] (⋃ j : u, (E ∩ Metric.ball j.1 (r j.1)) \ Bad) :=
          (measure_iUnion hdisj_good hmeas_good).symm
      _ ≤ μH[d] (Ω \ Bad) := measure_mono hunion_sub
  exact measure_bad_le_of_good_lower hΩ_meas hBad_meas hBad_sub_Ω hΩ_fin hη_pos hη_lt hgood

end GoodLambdaHelpers

end MeasureTheory
