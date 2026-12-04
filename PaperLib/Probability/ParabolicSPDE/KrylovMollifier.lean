module

public import PaperLib.Probability.ParabolicSPDE.KrylovBesselCalculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Smooth Radial Unit-Mass Mollifiers and Bessel Scaling Estimates

Constructs an explicit smooth radial unit-mass mollifier family `mollifier E ε` on a
finite-dimensional real inner product space `E` and proves optimal $L^1$ scaling bounds:
- `∫ |Δ (mollifier E ε)| = ε ^ (-2) * ∫ |Δ (stdMollifier E)|`
- `∫ |besselPotentialOp r (Δ (mollifier E ε))| ≤ C * ε ^ (r - 2)` for `r ∈ (0, 2)`
- `∫ |besselInvTest β (mollifier E ε)| ≤ C * ε ^ (-β)` for `β ∈ (0, 2)` and `ε ∈ (0, 1]`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped Convolution ENNReal InnerProductSpace Laplacian NNReal

namespace ProbabilityTheory

namespace KrylovBessel

section RadialMollifier

variable (E : Type*) [NormedAddCommGroup E]

/-- Unnormalized smooth radial bump supported in `closedBall 0 (1 / 2)`, identically `1` on
`closedBall 0 (1 / 4)`. -/
noncomputable def rawRadialBump (x : E) : ℝ :=
  smoothTransition (2 - 4 * ‖x‖)

theorem rawRadialBump_nonneg (x : E) : 0 ≤ rawRadialBump E x :=
  smoothTransition.nonneg _

theorem rawRadialBump_radial {x y : E} (h : ‖x‖ = ‖y‖) :
    rawRadialBump E x = rawRadialBump E y := by
  simp [rawRadialBump, h]

@[simp]
theorem rawRadialBump_neg (x : E) : rawRadialBump E (-x) = rawRadialBump E x :=
  rawRadialBump_radial E (norm_neg x)

theorem rawRadialBump_eq_one_of_norm_le {x : E} (hx : ‖x‖ ≤ 1 / 4) :
    rawRadialBump E x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem rawRadialBump_eq_zero_of_norm_ge {x : E} (hx : 1 / 2 ≤ ‖x‖) :
    rawRadialBump E x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem tsupport_rawRadialBump_subset :
    tsupport (rawRadialBump E) ⊆ closedBall (0 : E) (1 / 2) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  exact hx (rawRadialBump_eq_zero_of_norm_ge E hgt.le)

variable [InnerProductSpace ℝ E]

theorem contDiff_rawRadialBump : ContDiff ℝ (⊤ : ℕ∞) (rawRadialBump E) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hA : ContinuousAt (fun y : E ↦ 2 - 4 * ‖y‖) 0 := by fun_prop
    have hB : ∀ᶠ y in 𝓝 (0 : E), (1 : ℝ) ≤ 2 - 4 * ‖y‖ :=
      hA.eventually (le_mem_nhds (by norm_num))
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (hB.mono fun y hy ↦ ?_)
    exact smoothTransition.one_of_one_le hy
  · exact smoothTransition.contDiffAt.comp x
      (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)))

variable [FiniteDimensional ℝ E]

theorem hasCompactSupport_rawRadialBump : HasCompactSupport (rawRadialBump E) :=
  (isCompact_closedBall (0 : E) (1 / 2)).of_isClosed_subset isClosed_closure
    (tsupport_rawRadialBump_subset E)

variable [MeasurableSpace E] [BorelSpace E]

theorem integral_rawRadialBump_pos : 0 < ∫ x : E, rawRadialBump E x := by
  have hint : Integrable (rawRadialBump E) volume :=
    (contDiff_rawRadialBump E).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_rawRadialBump E)
  have hball : 0 < ∫ x in ball (0 : E) (1 / 4), rawRadialBump E x := by
    have heq : ∫ x in ball (0 : E) (1 / 4), rawRadialBump E x =
        (volume (ball (0 : E) (1 / 4))).toReal := by
      have hc : ∀ x ∈ ball (0 : E) (1 / 4), rawRadialBump E x = 1 := fun x hx ↦
        rawRadialBump_eq_one_of_norm_le E (mem_ball_zero_iff.mp hx).le
      rw [setIntegral_congr_fun measurableSet_ball hc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
    rw [heq]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 (by norm_num)).ne' measure_ball_lt_top.ne
  have hle : ∫ x in ball (0 : E) (1 / 4), rawRadialBump E x ≤ ∫ x : E, rawRadialBump E x :=
    setIntegral_le_integral hint (.of_forall (rawRadialBump_nonneg E))
  linarith

/-- Normalized radial unit-mass smooth mollifier supported in `closedBall 0 (1 / 2)`. -/
noncomputable def stdMollifier (x : E) : ℝ :=
  (∫ y : E, rawRadialBump E y)⁻¹ * rawRadialBump E x

theorem stdMollifier_nonneg (x : E) : 0 ≤ stdMollifier E x :=
  mul_nonneg (inv_nonneg.mpr (integral_rawRadialBump_pos E).le) (rawRadialBump_nonneg E x)

theorem stdMollifier_radial {x y : E} (h : ‖x‖ = ‖y‖) :
    stdMollifier E x = stdMollifier E y := by
  simp [stdMollifier, rawRadialBump_radial E h]

@[simp]
theorem stdMollifier_neg (x : E) : stdMollifier E (-x) = stdMollifier E x :=
  stdMollifier_radial E (norm_neg x)

theorem contDiff_stdMollifier : ContDiff ℝ (⊤ : ℕ∞) (stdMollifier E) :=
  contDiff_const.mul (contDiff_rawRadialBump E)

theorem tsupport_stdMollifier_subset :
    tsupport (stdMollifier E) ⊆ closedBall (0 : E) (1 / 2) := by
  have hsub : Function.support (stdMollifier E) ⊆ Function.support (rawRadialBump E) := by
    intro x hx h0; exact hx (by simp [stdMollifier, h0])
  exact (closure_mono hsub).trans (tsupport_rawRadialBump_subset E)

theorem hasCompactSupport_stdMollifier : HasCompactSupport (stdMollifier E) :=
  (isCompact_closedBall (0 : E) (1 / 2)).of_isClosed_subset isClosed_closure
    (tsupport_stdMollifier_subset E)

@[simp]
theorem integral_stdMollifier : ∫ x : E, stdMollifier E x = 1 := by
  simp only [stdMollifier, integral_const_mul]
  exact inv_mul_cancel₀ (integral_rawRadialBump_pos E).ne'

/-- `L¹`-normalized dilated radial mollifier `η_ε(x) = ε ^ (-d) * stdMollifier (ε⁻¹ • x)`. -/
noncomputable def mollifier (ε : ℝ) (x : E) : ℝ :=
  ε ^ (-(Module.finrank ℝ E : ℝ)) * stdMollifier E (ε⁻¹ • x)

theorem mollifier_nonneg {ε : ℝ} (hε : 0 < ε) (x : E) : 0 ≤ mollifier E ε x :=
  mul_nonneg (rpow_pos_of_pos hε _).le (stdMollifier_nonneg E _)

theorem mollifier_radial (ε : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    mollifier E ε x = mollifier E ε y := by
  simp only [mollifier]
  rw [stdMollifier_radial E (x := ε⁻¹ • x) (y := ε⁻¹ • y) (by simp [norm_smul, h])]

@[simp]
theorem mollifier_neg (ε : ℝ) (x : E) : mollifier E ε (-x) = mollifier E ε x :=
  mollifier_radial E ε (norm_neg x)

theorem contDiff_mollifier (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier E ε) :=
  contDiff_const.mul ((contDiff_stdMollifier E).comp (contDiff_const_smul ε⁻¹))

theorem tsupport_mollifier_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifier E ε) ⊆ closedBall (0 : E) (ε / 2) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  have hmem : ε⁻¹ • x ∈ tsupport (stdMollifier E) :=
    subset_tsupport _ (fun h0 ↦ hx (by simp [mollifier, h0]))
  have hnorm := mem_closedBall_zero_iff.mp (tsupport_stdMollifier_subset E hmem)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, inv_mul_le_iff₀ hε] at hnorm
  linarith

theorem hasCompactSupport_mollifier {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollifier E ε) :=
  (isCompact_closedBall (0 : E) (ε / 2)).of_isClosed_subset isClosed_closure
    (tsupport_mollifier_subset E hε)

@[simp]
theorem integral_mollifier {ε : ℝ} (hε : 0 < ε) : ∫ x : E, mollifier E ε x = 1 := by
  simp only [mollifier, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (stdMollifier E) hε.le,
    integral_stdMollifier E, smul_eq_mul, mul_one]
  rw [rpow_neg hε.le, rpow_natCast, inv_mul_cancel₀ (pow_pos hε _).ne']

theorem integrable_mollifier {ε : ℝ} (hε : 0 < ε) : Integrable (mollifier E ε) volume :=
  (contDiff_mollifier E ε).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_mollifier E hε)

/-- Translated smooth radial test `φ_{x,ε}(y) = mollifier ε (x - y)`. -/
noncomputable def mollifierTest (ε : ℝ) (x y : E) : ℝ :=
  mollifier E ε (x - y)

@[simp]
theorem mollifierTest_apply (ε : ℝ) (x y : E) :
    mollifierTest E ε x y = mollifier E ε (x - y) := rfl

theorem contDiff_mollifierTest (ε : ℝ) (x : E) : ContDiff ℝ (⊤ : ℕ∞) (mollifierTest E ε x) :=
  (contDiff_mollifier E ε).comp (contDiff_const.sub contDiff_id)

theorem tsupport_mollifierTest_subset {ε : ℝ} (hε : 0 < ε) (x : E) :
    tsupport (mollifierTest E ε x) ⊆ closedBall x (ε / 2) := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  exact mem_closedBall_zero_iff.mp (tsupport_mollifier_subset E hε (subset_tsupport _ hy))

theorem hasCompactSupport_mollifierTest {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasCompactSupport (mollifierTest E ε x) :=
  (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure
    (tsupport_mollifierTest_subset E hε x)

/-- Scaling formula for the Laplacian of `mollifier E ε`. -/
theorem laplacian_mollifier {ε : ℝ} (hε : 0 < ε) (x : E) :
    Δ (mollifier E ε) x =
      ε ^ (-(Module.finrank ℝ E : ℝ) - 2) * Δ (stdMollifier E) (ε⁻¹ • x) := by
  have hc2 : ContDiff ℝ 2 (fun y : E ↦ stdMollifier E (ε⁻¹ • y)) :=
    ((contDiff_stdMollifier E).comp (contDiff_const_smul ε⁻¹)).of_le (by simp)
  have hsmul : Δ (mollifier E ε) x =
      ε ^ (-(Module.finrank ℝ E : ℝ)) * Δ (fun y : E ↦ stdMollifier E (ε⁻¹ • y)) x := by
    have hfun : mollifier E ε =
        (ε ^ (-(Module.finrank ℝ E : ℝ))) • fun y : E ↦ stdMollifier E (ε⁻¹ • y) := by
      ext y; rfl
    rw [hfun]
    simpa only [smul_eq_mul] using
      InnerProductSpace.laplacian_smul (ε ^ (-(Module.finrank ℝ E : ℝ))) (hc2.contDiffAt (x := x))
  rw [hsmul, laplacian_comp_smul_right ε⁻¹ (stdMollifier E)]
  dsimp only
  rw [smul_eq_mul, ← mul_assoc]
  congr 1
  rw [sub_eq_add_neg, rpow_add hε, show ε ^ (-2 : ℝ) = ε⁻¹ ^ 2 by
    rw [rpow_neg hε.le, rpow_two, inv_pow]]

/-- `L¹` scaling of `Δ (mollifier E ε)`: `∫ |Δ η_ε| = ε ^ (-2) * ∫ |Δ η|`. -/
theorem integral_abs_laplacian_mollifier {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E, |Δ (mollifier E ε) x| = ε ^ (-2 : ℝ) * ∫ x : E, |Δ (stdMollifier E) x| := by
  have hcongr : ∀ x : E, |Δ (mollifier E ε) x| =
      ε ^ (-(Module.finrank ℝ E : ℝ) - 2) * |Δ (stdMollifier E) (ε⁻¹ • x)| := fun x ↦ by
    rw [laplacian_mollifier E hε x, abs_mul, abs_of_pos (rpow_pos_of_pos hε _)]
  simp_rw [hcongr]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y : E ↦ |Δ (stdMollifier E) y|) hε.le,
    smul_eq_mul, ← mul_assoc]
  congr 1
  rw [sub_eq_add_neg, rpow_add hε, rpow_neg hε.le, rpow_natCast]
  field_simp [(pow_pos hε _).ne']

/-- **Optimal $L^1$ scaling of `G_r ⋆ Δ η_ε`**: for every `r ∈ (0, 2)`, there exists `C ≥ 0` such
that `∫ x, |besselPotentialOp r (Δ (mollifier E ε)) x| ≤ C * ε ^ (r - 2)` for all `ε > 0`. -/
theorem exists_integral_abs_besselPotentialOp_laplacian_mollifier_le
    {r : ℝ} (hr₀ : 0 < r) (hr₂ : r < 2) :
    ∃ C ≥ 0, ∀ ε : ℝ, 0 < ε →
      ∫ x : E, |besselPotentialOp r (Δ (mollifier E ε)) x| ≤ C * ε ^ (r - 2) := by
  obtain ⟨C₂, hC₂⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 2
  let C_Δ : ℝ := ∫ x : E, |Δ (stdMollifier E) x|
  have hC_Δ : 0 ≤ C_Δ := integral_nonneg fun _ ↦ abs_nonneg _
  let C_K : ℝ := (Module.finrank ℝ E : ℝ) * max C₂ 0
  have hC_K : 0 ≤ C_K := by positivity
  let C : ℝ := (Real.Gamma (r / 2))⁻¹ * ((2 / r) * C_Δ + (2 / (2 - r)) * C_K)
  have hγ : 0 < (Real.Gamma (r / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hr₀))
  refine ⟨C, by positivity, fun ε hε ↦ ?_⟩
  have hη_c2 : ContDiff ℝ 2 (mollifier E ε) := (contDiff_mollifier E ε).of_le (by simp)
  have hη_cs : HasCompactSupport (mollifier E ε) := hasCompactSupport_mollifier E hε
  obtain ⟨M, hM⟩ := hη_c2.continuous_laplacian.bounded_above_of_compact_support hη_cs.laplacian
  have hΔ_int : Integrable (Δ (mollifier E ε)) volume :=
    hη_c2.continuous_laplacian.integrable_of_hasCompactSupport hη_cs.laplacian
  have hconv_int : Integrable (besselPotentialOp r (Δ (mollifier E ε))) volume := by
    rw [besselPotentialOp_eq_convolution]
    exact (integrable_besselKernel hr₀).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hΔ_int
  have hsub_pt : ∀ x : E,
      |besselPotentialOp r (Δ (mollifier E ε)) x| ≤ (Real.Gamma (r / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          t ^ (r / 2 - 1) * exp (-t) * |(heatKernel t ⋆ Δ (mollifier E ε)) x| := fun x ↦ by
    rw [besselPotentialOp_eq_subordination hr₀ hη_c2.continuous_laplacian.aestronglyMeasurable hM x,
      abs_mul, abs_of_pos hγ]
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    calc |∫ t in Ioi (0 : ℝ), t ^ (r / 2 - 1) * exp (-t) * (heatKernel t ⋆ Δ (mollifier E ε)) x|
        ≤ ∫ t in Ioi (0 : ℝ),
            |t ^ (r / 2 - 1) * exp (-t) * (heatKernel t ⋆ Δ (mollifier E ε)) x| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun t : ℝ ↦ t ^ (r / 2 - 1) * exp (-t) * (heatKernel t ⋆ Δ (mollifier E ε)) x)
      _ = ∫ t in Ioi (0 : ℝ),
            t ^ (r / 2 - 1) * exp (-t) * |(heatKernel t ⋆ Δ (mollifier E ε)) x| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
          have ht' : 0 < t := ht
          rw [abs_mul, abs_of_nonneg (by positivity)]
  have hmeas_tx : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal (p.2 ^ (r / 2 - 1) * exp (-p.2) *
        |(heatKernel p.2 ⋆ Δ (mollifier E ε)) p.1|)) := by
    have hsm : StronglyMeasurable (fun q : ℝ × E ↦ (heatKernel q.1 ⋆ Δ (mollifier E ε)) q.2) :=
      stronglyMeasurable_heatKernel_convolution hη_c2.continuous_laplacian
    refine ENNReal.measurable_ofReal.comp ?_
    exact ((measurable_snd.pow_const _).mul (continuous_exp.measurable.comp measurable_snd.neg)).mul
      (continuous_abs.measurable.comp
        (hsm.measurable.comp (measurable_snd.prodMk measurable_fst)))
  have hinner_small : ∀ t ∈ Ioc (0 : ℝ) (ε ^ 2),
      ∫⁻ x : E, ENNReal.ofReal (t ^ (r / 2 - 1) * exp (-t) *
        |(heatKernel t ⋆ Δ (mollifier E ε)) x|) ≤
      ENNReal.ofReal (t ^ (r / 2 - 1) * (C_Δ * ε ^ (-2 : ℝ))) := fun t ht ↦ by
    have ht' : 0 < t := ht.1
    have hc : 0 ≤ t ^ (r / 2 - 1) * exp (-t) := by positivity
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hci : Integrable (heatKernel t ⋆ Δ (mollifier E ε)) volume :=
      (integrable_heatKernel ht').integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hΔ_int
    rw [← ofReal_integral_eq_lintegral_ofReal hci.abs (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hL1 : ∫ x : E, |(heatKernel t ⋆ Δ (mollifier E ε)) x| ≤ C_Δ * ε ^ (-2 : ℝ) := by
      have h1 := integral_abs_convolution_le (integrable_heatKernel ht') hΔ_int
      have hK1 : ∫ x : E, |heatKernel t x| = 1 := by
        simpa only [abs_of_pos (heatKernel_pos ht' _)] using integral_heatKernel (E := E) ht'
      rw [hK1, one_mul, integral_abs_laplacian_mollifier E hε] at h1
      linarith
    have he1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    calc t ^ (r / 2 - 1) * exp (-t) * ∫ x : E, |(heatKernel t ⋆ Δ (mollifier E ε)) x|
        ≤ t ^ (r / 2 - 1) * 1 * (C_Δ * ε ^ (-2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) hL1
            (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ = t ^ (r / 2 - 1) * (C_Δ * ε ^ (-2 : ℝ)) := by ring
  have hinner_large : ∀ t ∈ Ioi (ε ^ 2),
      ∫⁻ x : E, ENNReal.ofReal (t ^ (r / 2 - 1) * exp (-t) *
        |(heatKernel t ⋆ Δ (mollifier E ε)) x|) ≤
      ENNReal.ofReal (C_K * t ^ (r / 2 - 2)) := fun t ht ↦ by
    have ht' : 0 < t := (sq_pos_of_pos hε).trans ht
    have hc : 0 ≤ t ^ (r / 2 - 1) * exp (-t) := by positivity
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hci : Integrable (heatKernel t ⋆ Δ (mollifier E ε)) volume :=
      (integrable_heatKernel ht').integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hΔ_int
    rw [← ofReal_integral_eq_lintegral_ofReal hci.abs (.of_forall fun _ ↦ abs_nonneg _),
      ← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨Mη, hMη⟩ := hη_c2.continuous.bounded_above_of_compact_support hη_cs
    have hswap_Δ : heatKernel t ⋆ Δ (mollifier E ε) = Δ (heatKernel t : E → ℝ) ⋆ mollifier E ε := by
      ext x
      rw [← hη_cs.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_heatKernel ht').locallyIntegrable hη_c2]
      exact laplacian_heatKernel_convolution ht' hη_c2.continuous.aestronglyMeasurable
        (.of_forall hMη) x
    have hΔK_int : Integrable (Δ (heatKernel t : E → ℝ)) volume := by
      refine ((integrable_iteratedFDeriv_heatKernel (E := E) ht' 2).norm.const_mul
        (Module.finrank ℝ E : ℝ)).mono'
        ((contDiff_heatKernel (k := ⊤) t).of_le (by simp)).continuous_laplacian.aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      refine (norm_laplacian_le _ y).trans_eq ?_
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    have hL1 : ∫ x : E, |(heatKernel t ⋆ Δ (mollifier E ε)) x| ≤ C_K * t ^ (-1 : ℝ) := by
      rw [hswap_Δ]
      have h1 := integral_abs_convolution_le hΔK_int (integrable_mollifier E hε)
      have hη1 : ∫ x : E, |mollifier E ε x| = 1 := by
        simpa only [abs_of_nonneg (mollifier_nonneg E hε _)] using integral_mollifier E hε
      have hΔK_bd : ∫ x : E, |Δ (heatKernel t : E → ℝ) x| ≤ C_K * t ^ (-1 : ℝ) := by
        have h2 := hC₂ t ht'
        have hpow2 : (-(2 : ℕ) : ℝ) / 2 = -1 := by norm_num
        rw [hpow2] at h2
        calc ∫ x : E, |Δ (heatKernel t : E → ℝ) x|
            = ∫ x : E, ‖Δ (heatKernel t : E → ℝ) x‖ := by simp only [Real.norm_eq_abs]
          _ ≤ ∫ x : E,
                (Module.finrank ℝ E : ℝ) * ‖iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) x‖ := by
              refine integral_mono hΔK_int.norm
                ((integrable_iteratedFDeriv_heatKernel ht' 2).norm.const_mul _) fun y ↦ ?_
              refine (norm_laplacian_le _ y).trans_eq ?_
              rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
          _ = (Module.finrank ℝ E : ℝ) * ∫ x : E, ‖iteratedFDeriv ℝ 2 (heatKernel t) x‖ :=
              integral_const_mul _ _
          _ ≤ (Module.finrank ℝ E : ℝ) * (max C₂ 0 * t ^ (-1 : ℝ)) := by
              gcongr; exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          _ = C_K * t ^ (-1 : ℝ) := by simp only [C_K]; ring
      rw [hη1, mul_one] at h1
      exact h1.trans hΔK_bd
    have he1 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    calc t ^ (r / 2 - 1) * exp (-t) * ∫ x : E, |(heatKernel t ⋆ Δ (mollifier E ε)) x|
        ≤ t ^ (r / 2 - 1) * 1 * (C_K * t ^ (-1 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) hL1
            (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
      _ = C_K * (t ^ (r / 2 - 1) * t ^ (-1 : ℝ)) := by ring
      _ = C_K * t ^ (r / 2 - 2) := by rw [← rpow_add ht']; congr 2; ring
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) (ε ^ 2),
      ENNReal.ofReal (t ^ (r / 2 - 1) * (C_Δ * ε ^ (-2 : ℝ))) =
      ENNReal.ofReal ((2 / r) * C_Δ * ε ^ (r - 2)) := by
    have hi : IntegrableOn (fun t : ℝ ↦ t ^ (r / 2 - 1) * (C_Δ * ε ^ (-2 : ℝ)))
        (Ioc 0 (ε ^ 2)) volume := by
      have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (r / 2 - 1)) volume 0 (ε ^ 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε2.le] at h1
      exact h1.mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioc).mono
      fun t ht ↦ by have ht' : 0 < t := ht.1; positivity),
      integral_mul_const, ← intervalIntegral.integral_of_le hε2.le,
      integral_rpow (Or.inl (by linarith))]
    congr 1
    have hsub : r / 2 - 1 + 1 = r / 2 := by ring
    have hpow : (ε ^ 2) ^ (r / 2) = ε ^ r := by
      rw [← rpow_natCast, ← rpow_mul hε.le]; congr 1; push_cast; ring
    have hmul : ε ^ r * ε ^ (-2 : ℝ) = ε ^ (r - 2) := by
      rw [← rpow_add hε]; congr 1
    rw [hsub, zero_rpow (half_pos hr₀).ne', sub_zero, hpow]
    calc ε ^ r / (r / 2) * (C_Δ * ε ^ (-2 : ℝ))
        = (2 / r) * C_Δ * (ε ^ r * ε ^ (-2 : ℝ)) := by field_simp [hr₀.ne']
      _ = (2 / r) * C_Δ * ε ^ (r - 2) := by rw [hmul]
  have hpart2 : ∫⁻ t in Ioi (ε ^ 2), ENNReal.ofReal (C_K * t ^ (r / 2 - 2)) =
      ENNReal.ofReal ((2 / (2 - r)) * C_K * ε ^ (r - 2)) := by
    have hexp : r / 2 - 2 < -1 := by linarith
    have hi : IntegrableOn (fun t : ℝ ↦ C_K * t ^ (r / 2 - 2)) (Ioi (ε ^ 2)) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp hε2).const_mul C_K
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by have ht' : 0 < t := hε2.trans ht; positivity),
      integral_const_mul, integral_Ioi_rpow_of_lt hexp hε2]
    congr 1
    have h1 : r / 2 - 2 + 1 = (r - 2) / 2 := by ring
    have hpow : (ε ^ 2) ^ ((r - 2) / 2) = ε ^ (r - 2) := by
      rw [← rpow_natCast, ← rpow_mul hε.le]; congr 1; push_cast; ring
    have hr2' : 2 - r ≠ 0 := by linarith
    have hr2'' : r - 2 ≠ 0 := by linarith
    rw [h1, hpow]; field_simp [hr2', hr2'']; ring
  have htot : ∫⁻ x : E, ENNReal.ofReal |besselPotentialOp r (Δ (mollifier E ε)) x| ≤
      ENNReal.ofReal (C * ε ^ (r - 2)) := by
    have hpt_en : ∀ x : E, ENNReal.ofReal |besselPotentialOp r (Δ (mollifier E ε)) x| ≤
        ENNReal.ofReal (Real.Gamma (r / 2))⁻¹ *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (r / 2 - 1) * exp (-t) *
            |(heatKernel t ⋆ Δ (mollifier E ε)) x|) := fun x ↦ by
      have hi_t : IntegrableOn (fun t : ℝ ↦ t ^ (r / 2 - 1) * exp (-t) *
          |(heatKernel t ⋆ Δ (mollifier E ε)) x|) (Ioi 0) volume := by
        have hdom : IntegrableOn (fun t : ℝ ↦ M * (t ^ (r / 2 - 1) * exp (-t))) (Ioi 0) volume :=
          ((Real.GammaIntegral_convergent (half_pos hr₀)).congr_fun
            (fun t _ ↦ mul_comm _ _) measurableSet_Ioi).const_mul M
        have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (r / 2 - 1) * exp (-t) *
            |(heatKernel t ⋆ Δ (mollifier E ε)) x|) (volume.restrict (Ioi 0)) := by
          have hsm : StronglyMeasurable
              (fun q : ℝ × E ↦ (heatKernel q.1 ⋆ Δ (mollifier E ε)) q.2) :=
            stronglyMeasurable_heatKernel_convolution hη_c2.continuous_laplacian
          have h1 := (measurable_id.pow_const (r / 2 - 1)).mul
            (continuous_exp.measurable.comp measurable_neg)
          exact (h1.mul (continuous_abs.measurable.comp
            (hsm.measurable.comp (measurable_id.prodMk measurable_const)))).aestronglyMeasurable
        refine hdom.mono' hm ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
        have ht' : 0 < t := ht
        rw [Real.norm_of_nonneg (by positivity)]
        calc t ^ (r / 2 - 1) * exp (-t) * |(heatKernel t ⋆ Δ (mollifier E ε)) x|
            ≤ t ^ (r / 2 - 1) * exp (-t) * M :=
              mul_le_mul_of_nonneg_left (norm_heatKernel_convolution_le ht' (.of_forall hM) x)
                (by positivity)
          _ = M * (t ^ (r / 2 - 1) * exp (-t)) := by ring
      rw [← ofReal_integral_eq_lintegral_ofReal hi_t ((ae_restrict_mem measurableSet_Ioi).mono
        fun t ht ↦ by have ht' : 0 < t := ht; positivity), ← ENNReal.ofReal_mul hγ.le]
      exact ENNReal.ofReal_le_ofReal (hsub_pt x)
    calc ∫⁻ x : E, ENNReal.ofReal |besselPotentialOp r (Δ (mollifier E ε)) x|
        ≤ ∫⁻ x : E, ENNReal.ofReal (Real.Gamma (r / 2))⁻¹ *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (r / 2 - 1) * exp (-t) *
              |(heatKernel t ⋆ Δ (mollifier E ε)) x|) := lintegral_mono hpt_en
      _ = ENNReal.ofReal (Real.Gamma (r / 2))⁻¹ *
            ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : E, ENNReal.ofReal (t ^ (r / 2 - 1) * exp (-t) *
              |(heatKernel t ⋆ Δ (mollifier E ε)) x|) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_lintegral_swap hmeas_tx.aemeasurable]
      _ ≤ ENNReal.ofReal (Real.Gamma (r / 2))⁻¹ *
            (ENNReal.ofReal ((2 / r) * C_Δ * ε ^ (r - 2)) +
              ENNReal.ofReal ((2 / (2 - r)) * C_K * ε ^ (r - 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← Ioc_union_Ioi_eq_Ioi hε2.le]
          refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
          · exact (setLIntegral_mono' measurableSet_Ioc hinner_small).trans_eq hpart1
          · exact (setLIntegral_mono' measurableSet_Ioi hinner_large).trans_eq hpart2
      _ = ENNReal.ofReal (C * ε ^ (r - 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hγ.le]
          congr 1; simp only [C]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hconv_int.abs (.of_forall fun _ ↦ abs_nonneg _)] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

/-- **Optimal $L^1$ scaling of `besselInvTest β (mollifier E ε)`**: for every `β ∈ (0, 2)`, there
exists `C ≥ 0` such that `∫ x, |besselInvTest β (mollifier E ε) x| ≤ C * ε ^ (-β)` for all
`ε ∈ (0, 1]`. -/
theorem exists_integral_abs_besselInvTest_mollifier_le {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) :
    ∃ C ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) 1,
      ∫ x : E, |besselInvTest β (mollifier E ε) x| ≤ C * ε ^ (-β) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_integral_abs_besselPotentialOp_laplacian_mollifier_le E (sub_pos.mpr hβ₂) (by linarith)
  refine ⟨1 + C₁, by positivity, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have h2β : 0 < 2 - β := sub_pos.mpr hβ₂
  have hη_c2 : ContDiff ℝ 2 (mollifier E ε) := (contDiff_mollifier E ε).of_le (by simp)
  have hη_cs : HasCompactSupport (mollifier E ε) := hasCompactSupport_mollifier E hε0
  have h1_int : Integrable (besselPotentialOp (2 - β) (mollifier E ε)) volume := by
    rw [besselPotentialOp_eq_convolution]
    exact (integrable_besselKernel h2β).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_mollifier E hε0)
  have h2_int : Integrable (besselPotentialOp (2 - β) (Δ (mollifier E ε))) volume := by
    rw [besselPotentialOp_eq_convolution]
    exact (integrable_besselKernel h2β).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (hη_c2.continuous_laplacian.integrable_of_hasCompactSupport hη_cs.laplacian)
  have hsplit : ∀ x : E, besselInvTest β (mollifier E ε) x =
      besselPotentialOp (2 - β) (mollifier E ε) x -
        besselPotentialOp (2 - β) (Δ (mollifier E ε)) x := fun x ↦ by
    rw [besselInvTest_def, besselPotentialOp_def, besselPotentialOp_def, besselPotentialOp_def]
    simp_rw [mul_sub]
    obtain ⟨M₁, hM₁⟩ := hη_c2.continuous.bounded_above_of_compact_support hη_cs
    obtain ⟨M₂, hM₂⟩ := hη_c2.continuous_laplacian.bounded_above_of_compact_support hη_cs.laplacian
    have ha : Integrable (fun y : E ↦ besselKernel (2 - β) (x - y) * mollifier E ε y) volume :=
      (((integrable_besselKernel h2β).comp_sub_left x).const_mul M₁).mono'
        (((integrable_besselKernel h2β).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
          hη_c2.continuous.aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselKernel_nonneg h2β _)]
          calc besselKernel (2 - β) (x - y) * |mollifier E ε y|
              ≤ besselKernel (2 - β) (x - y) * M₁ :=
                mul_le_mul_of_nonneg_left (hM₁ y) (besselKernel_nonneg h2β _)
            _ = M₁ * besselKernel (2 - β) (x - y) := mul_comm _ _)
    have hb : Integrable (fun y : E ↦ besselKernel (2 - β) (x - y) * Δ (mollifier E ε) y) volume :=
      (((integrable_besselKernel h2β).comp_sub_left x).const_mul M₂).mono'
        (((integrable_besselKernel h2β).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume x)).mul
          hη_c2.continuous_laplacian.aestronglyMeasurable)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselKernel_nonneg h2β _)]
          calc besselKernel (2 - β) (x - y) * |Δ (mollifier E ε) y|
              ≤ besselKernel (2 - β) (x - y) * M₂ :=
                mul_le_mul_of_nonneg_left (hM₂ y) (besselKernel_nonneg h2β _)
            _ = M₂ * besselKernel (2 - β) (x - y) := mul_comm _ _)
    exact integral_sub ha hb
  have hI1 : ∫ x : E, |besselPotentialOp (2 - β) (mollifier E ε) x| ≤ 1 := by
    have hle := integral_abs_convolution_le (integrable_besselKernel h2β)
      (integrable_mollifier E hε0)
    rw [← besselPotentialOp_eq_convolution] at hle
    have hG1 : ∫ x : E, |besselKernel (2 - β) x| = 1 := by
      simpa only [abs_of_nonneg (besselKernel_nonneg h2β _)] using
        integral_besselKernel (E := E) h2β
    have hη1 : ∫ x : E, |mollifier E ε x| = 1 := by
      simpa only [abs_of_nonneg (mollifier_nonneg E hε0 _)] using integral_mollifier E hε0
    rw [hG1, hη1, mul_one] at hle
    exact hle
  have h1le : (1 : ℝ) ≤ ε ^ (-β) := one_le_rpow_of_pos_of_le_one_of_nonpos hε0 hε1 (by linarith)
  have hI2 := hC₁ ε hε0
  rw [show 2 - β - 2 = -β by ring] at hI2
  calc ∫ x : E, |besselInvTest β (mollifier E ε) x|
      ≤ ∫ x : E, (|besselPotentialOp (2 - β) (mollifier E ε) x| +
          |besselPotentialOp (2 - β) (Δ (mollifier E ε)) x|) := by
        refine integral_mono (integrable_besselInvTest hβ₂ hη_c2 hη_cs).abs
          (h1_int.abs.add h2_int.abs) fun x ↦ ?_
        rw [hsplit x]; exact abs_sub _ _
    _ = (∫ x : E, |besselPotentialOp (2 - β) (mollifier E ε) x|) +
          ∫ x : E, |besselPotentialOp (2 - β) (Δ (mollifier E ε)) x| :=
        integral_add h1_int.abs h2_int.abs
    _ ≤ ε ^ (-β) + C₁ * ε ^ (-β) := add_le_add (hI1.trans h1le) hI2
    _ = (1 + C₁) * ε ^ (-β) := by ring

end RadialMollifier

end KrylovBessel

end ProbabilityTheory
