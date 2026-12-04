module

public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.HeatFrullani
public import PaperLib.Analysis.Distribution.LogarithmicLaplacian.Remainder

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Fourier–Laplace Pole Cancellation and Distributional Inversion of `log(-Δ)`

This module completes the distributional fundamental-solution identity for the Chen–Véron kernel
`ψ_d ‖x‖ + R_log(x)` (`dim E ≥ 3`) under standard Lean axioms:

1. **One-dimensional Laplace–resolvent pole cancellation**: for every `u > 0` and every spectral
   parameter `s > 0` with `s ≠ 1`, combining the truncated Helmholtz Laplace integral
   `∫_{v ∈ (0, u)} exp(-(u - v)) exp(-v s) dv = (exp(-u) - exp(-u s)) / (s - 1)` with the
   integrated heat-subordination remainder
   `(exp(-u) - exp(-u s)) ∫_{t ∈ (0, 1)} Γ(t)⁻¹ ∫_{v > 0} h_t(v) exp(-v s) dv dt`
   cancels the simple pole `(s - 1)⁻¹` and leaves `(exp(-u) - exp(-u s)) / log s`.
2. **Distributional fundamental-solution identity**
   (`Distribution.integral_logLaplacianPointwise_smul_helmholtz_add_chenVeronRemainder`): for
   `3 ≤ dim E` and `φ ∈ 𝓓(E, ℝ)`, pairing `logLaplacianPointwise φ` against
   `x ↦ ψ_d ‖x‖ + R_log(x)` reduces via global Fubini on `E ×ˢ Ioi 0`, Chapman–Kolmogorov, and
   Parseval against `ψ_S = 𝓕⁻ φ` to the nonnegative Frullani multiplier
   `(exp(-u) - exp(-4π² u ‖ξ‖²)) / (u log(4π² ‖ξ‖²))`, whose `u`-integral equals `1` a.e. on `E`,
   recovering `(φ 0 : ℂ)` by Fourier inversion.

## Main declarations

* `Distribution.integral_logLaplacianPointwise_smul_helmholtz_add_chenVeronRemainder`:
  distributional pairing identity
  `∫ x : E, logLaplacianPointwise φ x • (helmholtzRadialProfile (dim E) ‖x‖ + R_log x) = φ 0`
  for `3 ≤ dim E` and `φ : 𝓓((⊤ : Opens E), ℝ)`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Convolution Distributions FourierTransform Real RealInnerProductSpace
  SchwartzMap

namespace Distribution

/-! ### 1. One-dimensional Laplace–resolvent pole cancellation -/

section LaplaceResolvent

private lemma measurable_helmholtzHeatWeight_uncurry :
    Measurable fun p : ℝ × ℝ ↦ helmholtzHeatWeight p.1 p.2 := by
  let f_ite : (ℝ × ℝ) → ℝ → ℝ := fun p s ↦
    if 0 < s then (p.2 ^ (p.1 - 1) - (p.2 + s) ^ (p.1 - 1)) * Real.exp (-s) else 0
  have h_ite : Measurable (Function.uncurry f_ite) := by
    change Measurable fun q : (ℝ × ℝ) × ℝ ↦
      if 0 < q.2 then (q.1.2 ^ (q.1.1 - 1) - (q.1.2 + q.2) ^ (q.1.1 - 1)) * Real.exp (-q.2) else 0
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ measurable_const
    have ht1 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.1.1 - 1 :=
      (measurable_fst.comp measurable_fst).sub measurable_const
    have hv : Measurable fun q : (ℝ × ℝ) × ℝ ↦ q.1.2 := measurable_snd.comp measurable_fst
    exact ((hv.pow ht1).sub ((hv.add measurable_snd).pow ht1)).mul measurable_snd.neg.exp
  have hsm : StronglyMeasurable fun p : ℝ × ℝ ↦ ∫ s : ℝ, f_ite p s :=
    h_ite.stronglyMeasurable.integral_prod_right
  have heq : (fun p : ℝ × ℝ ↦ helmholtzHeatWeight p.1 p.2) = fun p ↦ ∫ s : ℝ, f_ite p s := by
    ext ⟨t, v⟩
    rw [helmholtzHeatWeight_def, ← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (.of_forall fun s ↦ by by_cases hs : 0 < s <;> simp [f_ite, hs])
  rw [heq]
  exact hsm.measurable

/-- Nonnegativity of `(exp (-u) - exp (-(u * s))) / (u * log s)` for `u > 0`, `s > 0`, `s ≠ 1`. -/
private lemma frullani_log_kernel_nonneg {u s : ℝ} (hu : 0 < u) (hs : 0 < s) (hs1 : s ≠ 1) :
    0 ≤ (Real.exp (-u) - Real.exp (-(u * s))) / (u * Real.log s) := by
  rcases lt_or_gt_of_ne hs1 with hlt | hgt
  · have hlog : Real.log s < 0 := Real.log_neg hs hlt
    have hexp : Real.exp (-u) ≤ Real.exp (-(u * s)) := Real.exp_le_exp.mpr (by nlinarith)
    exact div_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hu.le hlog.le)
  · have hlog : 0 < Real.log s := Real.log_pos hgt
    have hexp : Real.exp (-(u * s)) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by nlinarith)
    exact div_nonneg (by linarith) (mul_nonneg hu.le hlog.le)

/-- Laplace transform of `helmholtzHeatWeight t` (`t ∈ (0, 1)`, `s > 0`, `s ≠ 1`), together with
the concavity bound `0 ≤ (s ^ (1 - t) - 1) / (s - 1) ≤ 1`. -/
private lemma integrableOn_and_integral_helmholtzHeatWeight_mul_exp {t s : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hs1 : s ≠ 1) :
    IntegrableOn (fun v : ℝ ↦ helmholtzHeatWeight t v * Real.exp (-(v * s))) (Ioi 0) volume ∧
      (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v * Real.exp (-(v * s)) =
        (s ^ (1 - t) - 1) / (s - 1) ∧
      0 ≤ (s ^ (1 - t) - 1) / (s - 1) ∧ (s ^ (1 - t) - 1) / (s - 1) ≤ 1 := by
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hconv_exp : ∀ z > (0 : ℝ),
      ∫ v in Ioo (0 : ℝ) z, Real.exp (-(z - v)) * Real.exp (-(v * s)) =
        (Real.exp (-z) - Real.exp (-(z * s))) / (s - 1) := fun z hz ↦ by
    let F : ℝ → ℝ := fun v ↦ Real.exp (-z + (1 - s) * v) / (1 - s)
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) z,
        HasDerivAt F (Real.exp (-(z - v)) * Real.exp (-(v * s))) v := fun v _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ -z + (1 - s) * w) (1 - s) v := by
        simpa using ((hasDerivAt_id v).const_mul (1 - s)).const_add (-z)
      refine (h1.exp.div_const (1 - s)).congr_deriv ?_
      rw [← Real.exp_add, show -(z - v) + -(v * s) = -z + (1 - s) * v by ring]
      field_simp [h1ms]
    have hcont : Continuous (fun v : ℝ ↦ Real.exp (-(z - v)) * Real.exp (-(v * s))) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 z)
    rw [intervalIntegral.integral_of_le hz.le, integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc]; dsimp only [F]
    rw [show -z + (1 - s) * z = -(z * s) by ring, mul_zero, add_zero]
    field_simp [h1ms, hs_sub]; ring
  have hlap_rpow : IntegrableOn (fun v : ℝ ↦ v ^ (t - 1) * Real.exp (-(v * s))) (Ioi 0) volume ∧
      ∫ v in Ioi (0 : ℝ), v ^ (t - 1) * Real.exp (-(v * s)) = Real.Gamma t * s ^ (-t) := by
    let sc : ℝ → ℝ := fun v ↦ s * v
    have hsc_img : sc '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext x; simp only [mem_image, mem_Ioi, sc]
      refine ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ mul_pos hs hv, fun hx ↦ ⟨x / s, div_pos hx hs, ?_⟩⟩
      field_simp [hs.ne']
    have hsc_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt sc s (Ioi 0) v := fun v _ ↦ by
      simpa using ((hasDerivAt_id v).const_mul s).hasDerivWithinAt
    have hsc_mono : MonotoneOn sc (Ioi (0 : ℝ)) := fun _ _ _ _ hle ↦
      mul_le_mul_of_nonneg_left hle hs.le
    have hgam := Real.GammaIntegral_convergent ht.1
    rw [← hsc_img] at hgam
    have hpull := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      measurableSet_Ioi hsc_deriv hsc_mono (fun w : ℝ ↦ Real.exp (-w) * w ^ (t - 1))).mp hgam
    have heq : EqOn (fun v : ℝ ↦ s • (Real.exp (-(s * v)) * (s * v) ^ (t - 1)))
        (fun v ↦ s ^ t * (v ^ (t - 1) * Real.exp (-(v * s)))) (Ioi 0) :=
      fun v (hv : 0 < v) ↦ by
        dsimp only [smul_eq_mul]
        rw [Real.mul_rpow hs.le hv.le, show s * (Real.exp (-(s * v)) *
            (s ^ (t - 1) * v ^ (t - 1))) = (s ^ (1 : ℝ) * s ^ (t - 1)) *
            (v ^ (t - 1) * Real.exp (-(v * s))) by rw [Real.rpow_one, mul_comm s v]; ring,
          ← Real.rpow_add hs, add_sub_cancel]
    have hint : IntegrableOn (fun v : ℝ ↦ v ^ (t - 1) * Real.exp (-(v * s))) (Ioi 0) volume := by
      have h1 := (IntegrableOn.congr_fun hpull heq measurableSet_Ioi).const_mul (s ^ (-t))
      refine IntegrableOn.congr_fun h1 (fun v _ ↦ ?_) measurableSet_Ioi
      change s ^ (-t) * (s ^ t * (v ^ (t - 1) * Real.exp (-(v * s)))) = _
      rw [← mul_assoc, ← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero, one_mul]
    refine ⟨hint, ?_⟩
    have hval := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi
      hsc_deriv hsc_mono (fun w : ℝ ↦ Real.exp (-w) * w ^ (t - 1))
    rw [hsc_img, ← Real.Gamma_eq_integral ht.1,
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hval
    rw [Real.rpow_neg hs.le, hval, mul_comm (s ^ t), mul_inv_cancel_right₀
      (Real.rpow_pos_of_pos hs t).ne']
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let G : ℝ × ℝ → ℝ := S.indicator fun p ↦
    p.1 ^ (t - 1) * Real.exp (-(p.1 - p.2)) * Real.exp (-(p.2 * s))
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    (((measurable_fst.pow_const _).mul (measurable_fst.sub measurable_snd).neg.exp).mul
      (measurable_snd.mul measurable_const).neg.exp).indicator hS_meas |>.aestronglyMeasurable
  have hshift : ∀ v > (0 : ℝ),
      IntegrableOn (fun z : ℝ ↦ z ^ (t - 1) * Real.exp (-(z - v))) (Ioi v) volume ∧
      ∫ z in Ioi v, z ^ (t - 1) * Real.exp (-(z - v)) =
        ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w) := fun v hv ↦ by
    let sh : ℝ → ℝ := fun w ↦ v + w
    have hsh_img : sh '' Ioi (0 : ℝ) = Ioi v := by
      ext z; simp only [mem_image, mem_Ioi, sh]
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ by linarith, fun hz ↦ ⟨z - v, sub_pos.mpr hz, by ring⟩⟩
    have hsh_deriv : ∀ w ∈ Ioi (0 : ℝ), HasDerivWithinAt sh 1 (Ioi 0) w := fun w _ ↦ by
      simpa using ((hasDerivAt_id w).const_add v).hasDerivWithinAt
    have hsh_mono : MonotoneOn sh (Ioi (0 : ℝ)) := fun _ _ _ _ hle ↦ by dsimp [sh]; linarith
    have hexp0 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Ioi 0) volume :=
      by simpa using Real.GammaIntegral_convergent (s := 1) one_pos
    have hvw_int : IntegrableOn (fun w : ℝ ↦ (v + w) ^ (t - 1) * Real.exp (-w)) (Ioi 0) volume :=
      (hexp0.const_mul (v ^ (t - 1))).mono'
        ((((measurable_const.add measurable_id).pow_const _).mul
          measurable_id.neg.exp).aestronglyMeasurable)
        (ae_restrict_mem measurableSet_Ioi |>.mono fun w (_ : 0 < w) ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hv (by linarith) (by linarith [ht.2]))
            (Real.exp_pos _).le)
    refine ⟨?_, ?_⟩
    · rw [← hsh_img, integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
        measurableSet_Ioi hsh_deriv hsh_mono]
      exact IntegrableOn.congr_fun hvw_int
        (fun w _ ↦ by dsimp only [sh]; simp [show v + w - v = w by ring]) measurableSet_Ioi
    · rw [← hsh_img, integral_image_eq_integral_deriv_smul_of_monotoneOn
        measurableSet_Ioi hsh_deriv hsh_mono]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        dsimp only [sh]; simp [show v + w - v = w by ring]
  have hG_int : Integrable G (μ.prod μ) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have heq_v : (fun z : ℝ ↦ G (z, v)) = (Ioi v).indicator
          fun z ↦ (z ^ (t - 1) * Real.exp (-(z - v))) * Real.exp (-(v * s)) := by
        ext z; by_cases hvz : v < z <;> simp [G, S, hvz]
      rw [heq_v, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi hv.le)]
      exact (hshift v hv).1.mul_const _
    · refine hlap_rpow.1.mono' hG_meas.prod_swap.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have heq_n : EqOn (fun z : ℝ ↦ ‖G (z, v)‖) ((Ioi v).indicator
          fun z ↦ (z ^ (t - 1) * Real.exp (-(z - v))) * Real.exp (-(v * s))) (Ioi 0) :=
        fun z _ ↦ by
          by_cases hvz : v < z
          · have hm : (z, v) ∈ S := hvz
            have hz0 : 0 < z := lt_trans hv hvz
            dsimp only [G]
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem (mem_Ioi.mpr hvz),
              Real.norm_of_nonneg (by positivity)]
          · simp [G, S, hvz]
      have hvw_le : ∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w) ≤ v ^ (t - 1) := by
        have h := helmholtzHeatWeight_nonneg ht.2 hv
        rw [helmholtzHeatWeight_eq_sub ht.2 hv] at h; linarith
      calc ∫ z, ‖G (z, v)‖ ∂μ
          = ∫ z in Ioi v, (z ^ (t - 1) * Real.exp (-(z - v))) * Real.exp (-(v * s)) := by
            rw [setIntegral_congr_fun measurableSet_Ioi heq_n,
              setIntegral_indicator measurableSet_Ioi,
              inter_eq_self_of_subset_right (Ioi_subset_Ioi hv.le)]
        _ = (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) * Real.exp (-(v * s)) := by
            rw [integral_mul_const, (hshift v hv).2]
        _ ≤ v ^ (t - 1) * Real.exp (-(v * s)) :=
            mul_le_mul_of_nonneg_right hvw_le (Real.exp_pos _).le
  have hz_slice : EqOn (fun z : ℝ ↦ ∫ v, G (z, v) ∂μ)
      (fun z ↦ z ^ (t - 1) * ((Real.exp (-z) - Real.exp (-(z * s))) / (s - 1))) (Ioi 0) :=
    fun z (hz : 0 < z) ↦ by
      have heq : EqOn (fun v : ℝ ↦ G (z, v)) ((Iio z).indicator
          fun v ↦ z ^ (t - 1) * (Real.exp (-(z - v)) * Real.exp (-(v * s)))) (Ioi 0) :=
        fun v _ ↦ by by_cases hvz : v < z <;> simp [G, S, hvz, mul_assoc]
      calc ∫ v, G (z, v) ∂μ
          = ∫ v in Ioo (0 : ℝ) z, z ^ (t - 1) * (Real.exp (-(z - v)) * Real.exp (-(v * s))) := by
            rw [setIntegral_congr_fun measurableSet_Ioi heq,
              setIntegral_indicator measurableSet_Iio]; rfl
        _ = z ^ (t - 1) * ((Real.exp (-z) - Real.exp (-(z * s))) / (s - 1)) := by
            rw [integral_const_mul, hconv_exp z hz]
  have hv_slice : EqOn (fun v : ℝ ↦ ∫ z, G (z, v) ∂μ)
      (fun v ↦ (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) * Real.exp (-(v * s)))
      (Ioi 0) := fun v (hv : 0 < v) ↦ by
    dsimp only
    have heq : EqOn (fun z : ℝ ↦ G (z, v)) ((Ioi v).indicator
        fun z ↦ (z ^ (t - 1) * Real.exp (-(z - v))) * Real.exp (-(v * s))) (Ioi 0) :=
      fun z _ ↦ by by_cases hvz : v < z <;> simp [G, S, hvz]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_self_of_subset_right (Ioi_subset_Ioi hv.le), integral_mul_const, (hshift v hv).2]
  have hsh_int : IntegrableOn
      (fun v : ℝ ↦ (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) * Real.exp (-(v * s)))
      (Ioi 0) volume :=
    IntegrableOn.congr_fun hG_int.integral_prod_right hv_slice measurableSet_Ioi
  have hsh_val : ∫ v in Ioi (0 : ℝ),
      (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) * Real.exp (-(v * s)) =
      (Real.Gamma t - Real.Gamma t * s ^ (-t)) / (s - 1) := by
    have hz_eq : EqOn (fun z : ℝ ↦
        z ^ (t - 1) * ((Real.exp (-z) - Real.exp (-(z * s))) / (s - 1)))
        (fun z ↦ (s - 1)⁻¹ * (Real.exp (-z) * z ^ (t - 1) - z ^ (t - 1) * Real.exp (-(z * s))))
        (Ioi 0) := fun _ _ ↦ by ring
    calc ∫ v, (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) * Real.exp (-(v * s)) ∂μ
        = ∫ v, ∫ z, G (z, v) ∂μ ∂μ := setIntegral_congr_fun measurableSet_Ioi hv_slice.symm
      _ = ∫ z, ∫ v, G (z, v) ∂μ ∂μ :=
          (integral_integral_swap (f := fun z v ↦ G (z, v)) hG_int).symm
      _ = ∫ z in Ioi (0 : ℝ), (s - 1)⁻¹ *
            (Real.exp (-z) * z ^ (t - 1) - z ^ (t - 1) * Real.exp (-(z * s))) :=
          setIntegral_congr_fun measurableSet_Ioi (hz_slice.trans hz_eq)
      _ = (Real.Gamma t - Real.Gamma t * s ^ (-t)) / (s - 1) := by
          rw [integral_const_mul, integral_sub (Real.GammaIntegral_convergent ht.1)
            hlap_rpow.1, ← Real.Gamma_eq_integral ht.1, hlap_rpow.2, div_eq_inv_mul]
  have hwt_eq : EqOn (fun v : ℝ ↦ helmholtzHeatWeight t v * Real.exp (-(v * s)))
      (fun v ↦ v ^ (t - 1) * Real.exp (-(v * s)) -
        (∫ w in Ioi (0 : ℝ), (v + w) ^ (t - 1) * Real.exp (-w)) * Real.exp (-(v * s))) (Ioi 0) :=
    fun v (hv : 0 < v) ↦ by dsimp only; rw [helmholtzHeatWeight_eq_sub ht.2 hv]; ring
  have hwt_int : IntegrableOn (fun v : ℝ ↦ helmholtzHeatWeight t v * Real.exp (-(v * s)))
      (Ioi 0) volume :=
    IntegrableOn.congr_fun (Integrable.sub hlap_rpow.1 hsh_int) hwt_eq.symm measurableSet_Ioi
  have hwt_val : (Real.Gamma t)⁻¹ *
      ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v * Real.exp (-(v * s)) =
      (s ^ (1 - t) - 1) / (s - 1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hwt_eq,
      integral_sub hlap_rpow.1 hsh_int, hlap_rpow.2, hsh_val]
    have hgt_ne : Real.Gamma t ≠ 0 := (Real.Gamma_pos_of_pos ht.1).ne'
    have hs1mt : s * s ^ (-t) = s ^ (1 - t) := by
      conv_lhs => rw [show s * s ^ (-t) = s ^ (1 : ℝ) * s ^ (-t) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hs, sub_eq_add_neg]
    rw [← hs1mt]
    field_simp [hgt_ne, hs_sub]
    ring
  refine ⟨hwt_int, hwt_val, ?_⟩
  rcases lt_or_gt_of_ne hs1 with hlt | hgt
  · have hs_le : s ≤ s ^ (1 - t) :=
      calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
        _ ≤ s ^ (1 - t) :=
          Real.rpow_le_rpow_of_exponent_ge hs hlt.le (by linarith [ht.1] : 1 - t ≤ 1)
    have hs_lt1 : s ^ (1 - t) ≤ 1 :=
      calc s ^ (1 - t) ≤ 1 ^ (1 - t) :=
            Real.rpow_le_rpow hs.le hlt.le (by linarith [ht.2] : 0 ≤ 1 - t)
        _ = 1 := Real.one_rpow _
    exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
      (div_le_one_of_neg (by linarith)).mpr (by linarith)⟩
  · have hs_ge1 : 1 ≤ s ^ (1 - t) := Real.one_le_rpow hgt.le (by linarith [ht.2])
    have hs_le : s ^ (1 - t) ≤ s :=
      calc s ^ (1 - t) ≤ s ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith [ht.1] : 1 - t ≤ 1)
        _ = s := Real.rpow_one s
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- **One-dimensional Laplace–resolvent cancellation** (`u > 0`, `s > 0`, `s ≠ 1`). -/
private lemma integral_helmholtz_laplace_cancel {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    (hs1 : s ≠ 1) :
    (∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) * Real.exp (-(v * s))) +
      (Real.exp (-u) - Real.exp (-(u * s))) *
        (∫ t in Ioo (0 : ℝ) 1,
          (Real.Gamma t)⁻¹ * ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v * Real.exp (-(v * s))) =
      (Real.exp (-u) - Real.exp (-(u * s))) / Real.log s := by
  have hs_sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hlogs_ne : Real.log s ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hs hs1
  have hconv_u : ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) * Real.exp (-(v * s)) =
      (Real.exp (-u) - Real.exp (-(u * s))) / (s - 1) := by
    let F : ℝ → ℝ := fun v ↦ Real.exp (-u + (1 - s) * v) / (1 - s)
    have hderiv : ∀ v ∈ uIcc (0 : ℝ) u,
        HasDerivAt F (Real.exp (-(u - v)) * Real.exp (-(v * s))) v := fun v _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ -u + (1 - s) * w) (1 - s) v := by
        simpa using ((hasDerivAt_id v).const_mul (1 - s)).const_add (-u)
      refine (h1.exp.div_const (1 - s)).congr_deriv ?_
      rw [← Real.exp_add, show -(u - v) + -(v * s) = -u + (1 - s) * v by ring]
      field_simp [h1ms]
    have hcont : Continuous (fun v : ℝ ↦ Real.exp (-(u - v)) * Real.exp (-(v * s))) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 u)
    rw [intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo] at hftc
    rw [hftc]; dsimp only [F]
    rw [show -u + (1 - s) * u = -(u * s) by ring, mul_zero, add_zero]
    field_simp [h1ms, hs_sub]; ring
  have ht_val : ∫ t in Ioo (0 : ℝ) 1, (s ^ (1 - t) - 1) / (s - 1) =
      (Real.log s)⁻¹ - (s - 1)⁻¹ := by
    let F : ℝ → ℝ := fun t ↦ -Real.exp ((1 - t) * Real.log s) / Real.log s - t
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (s ^ (1 - t) - 1) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun w : ℝ ↦ (1 - w) * Real.log s) (-Real.log s) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (Real.log s)
      refine (((h1.exp.neg.div_const (Real.log s)).sub (hasDerivAt_id t))).congr_deriv ?_
      rw [Real.rpow_def_of_pos hs, mul_comm (Real.log s) (1 - t)]
      field_simp [hlogs_ne]
    have hcont : Continuous (fun t : ℝ ↦ s ^ (1 - t) - 1) :=
      (continuous_const.rpow (continuous_const.sub continuous_id) (fun _ ↦ Or.inl hs.ne')).sub
        continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
    have hdiv : (fun t : ℝ ↦ (s ^ (1 - t) - 1) / (s - 1)) =
        fun t ↦ (s - 1)⁻¹ * (s ^ (1 - t) - 1) := funext fun _ ↦ div_eq_inv_mul _ _
    rw [hdiv, integral_const_mul, hftc]
    dsimp only [F]
    simp only [sub_self, zero_mul, Real.exp_zero, sub_zero, one_mul, Real.exp_log hs]
    field_simp [hs_sub, hlogs_ne]; ring
  rw [hconv_u, setIntegral_congr_fun measurableSet_Ioo
    (fun t ht ↦ (integrableOn_and_integral_helmholtzHeatWeight_mul_exp ht hs hs1).2.1), ht_val]
  field_simp [hs_sub, hlogs_ne]; ring

end LaplaceResolvent

/-! ### 2. Distributional fundamental-solution identity (`dim E ≥ 3`) -/

section DistributionalInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Distributional fundamental-solution identity for `ψ_d ‖·‖ + R_log`** (`dim E ≥ 3`):
for every test function `φ : 𝓓((⊤ : Opens E), ℝ)`,
`∫ x : E, logLaplacianPointwise φ x • (helmholtzRadialProfile (dim E) ‖x‖ + R_log x) = φ 0`. -/
theorem integral_logLaplacianPointwise_smul_helmholtz_add_chenVeronRemainder
    (hd : 3 ≤ Module.finrank ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x : E, logLaplacianPointwise (φ : E → ℝ) x •
        (helmholtzRadialProfile (Module.finrank ℝ E) ‖x‖ + (chenVeronRemainder x : ℂ)) =
      (φ 0 : ℂ) := by
  let d : ℕ := Module.finrank ℝ E
  have hd1 : 1 ≤ Module.finrank ℝ E := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let Φ : E → ℂ := fun x ↦ helmholtzRadialProfile d ‖x‖ + (chenVeronRemainder x : ℂ)
  have hΦ_mem : MemLogTail Φ := memLogTail_helmholtz_add_chenVeronRemainder hd
  -- Step 1: Global Fubini on `E ×ˢ Ioi 0` using `exists_integral_abs_heatFrullaniIntegrand_le`.
  obtain ⟨C_hf, _, h_hf⟩ := exists_integral_abs_heatFrullaniIntegrand_le hd1 φ
  let μ_u : Measure ℝ := volume.restrict (Ioi 0)
  let P : E × ℝ → ℂ := fun p ↦ heatFrullaniIntegrand (φ : E → ℝ) p.1 p.2 • Φ p.1
  have hP_meas : AEStronglyMeasurable P (volume.prod μ_u) :=
    (measurable_heatFrullaniIntegrand_uncurry φ.continuous).aestronglyMeasurable.smul
      hΦ_mem.1.comp_fst
  have hP_int : Integrable P (volume.prod μ_u) := by
    rw [integrable_prod_iff hP_meas]
    refine ⟨.of_forall fun x ↦ (h_hf x).1.smul_const (Φ x), ?_⟩
    refine (hΦ_mem.2.const_mul C_hf).mono' hP_meas.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hnorm_eq : (fun u : ℝ ↦ ‖P (x, u)‖) =
        fun u ↦ |heatFrullaniIntegrand (φ : E → ℝ) x u| * ‖Φ x‖ :=
      funext fun u ↦ by dsimp only [P]; rw [norm_smul, Real.norm_eq_abs]
    rw [hnorm_eq, integral_mul_const]
    have h1x : 0 < 1 + ‖x‖ := by positivity
    calc (∫ u in Ioi (0 : ℝ), |heatFrullaniIntegrand (φ : E → ℝ) x u|) * ‖Φ x‖
        ≤ (C_hf * (1 + ‖x‖) ^ (-(d : ℝ))) * ‖Φ x‖ :=
          mul_le_mul_of_nonneg_right (h_hf x).2 (norm_nonneg _)
      _ = C_hf * (‖Φ x‖ / (1 + ‖x‖) ^ d) := by
          rw [Real.rpow_neg h1x.le, Real.rpow_natCast, div_eq_mul_inv]; ring
  have hswap_global : ∫ x : E, logLaplacianPointwise (φ : E → ℝ) x • Φ x =
      ∫ u in Ioi (0 : ℝ), ∫ x : E, heatFrullaniIntegrand (φ : E → ℝ) x u • Φ x := by
    have hx_eq : (fun x : E ↦ logLaplacianPointwise (φ : E → ℝ) x • Φ x) =
        fun x ↦ ∫ u, P (x, u) ∂μ_u := funext fun x ↦ by
      rw [logLaplacianPointwise_eq_heatFrullani_integral hd1 φ x, ← integral_smul_const]
    rw [hx_eq, integral_integral_swap hP_int]
  -- Step 2: Inverse Schwartz Fourier transform `ψ_S = 𝓕⁻ φ_S` and heat-Fourier Parseval formula.
  let φ_S : 𝓢(E, ℂ) := (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  let ψ_S : 𝓢(E, ℂ) := 𝓕⁻ φ_S
  let lam : E → ℝ := fun ξ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  have hlam_meas : Measurable lam :=
    (continuous_const.mul (continuous_norm.pow 2)).measurable
  have hφS_apply : ∀ x : E, φ_S x = (φ x : ℂ) := fun _ ↦ rfl
  have h𝓕ψ : ∀ x : E, 𝓕 (ψ_S : E → ℂ) x = (φ x : ℂ) := fun x ↦ by
    rw [show (ψ_S : E → ℂ) = 𝓕⁻ (φ_S : E → ℂ) from SchwartzMap.fourierInv_coe φ_S,
      congrFun (φ_S.continuous.fourier_fourierInv_eq φ_S.integrable (𝓕 φ_S).integrable) x,
      hφS_apply x]
  have hφ0_eq : (φ 0 : ℂ) = ∫ ξ : E, ψ_S ξ := by
    rw [← h𝓕ψ 0, Real.fourier_eq]; simp
  have hheat_fourier : ∀ {s : ℝ}, 0 < s →
      ∫ y : E, TauCeti.heatKernel s y • (φ y : ℂ) =
        ∫ ξ : E, Real.exp (-(s * lam ξ)) • ψ_S ξ := fun {s} hs ↦ by
    have hk_intC : Integrable (fun x : E ↦ (TauCeti.heatKernel s x : ℂ)) volume :=
      (TauCeti.integrable_heatKernel hs).ofReal
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
      (L := innerₗ E) Real.continuous_fourierChar continuous_inner hk_intC
      (ψ_S.integrable (μ := volume))
    rw [flip_innerₗ] at h
    have hlhs : (fun ξ : E ↦
        (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
          (fun x : E ↦ (TauCeti.heatKernel s x : ℂ)) ξ) • (ψ_S : E → ℂ) ξ) =
        fun ξ : E ↦ Real.exp (-(s * lam ξ)) • ψ_S ξ := funext fun ξ ↦ by
      change 𝓕 (fun x : E ↦ (TauCeti.heatKernel s x : ℂ)) ξ • ψ_S ξ = _
      rw [TauCeti.fourier_heatKernel hs ξ, Complex.real_smul]
      congr 3; dsimp [lam]; ring
    have hrhs : (fun y : E ↦ (TauCeti.heatKernel s y : ℂ) •
        VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) (ψ_S : E → ℂ) y) =
        fun y : E ↦ TauCeti.heatKernel s y • (φ y : ℂ) := funext fun y ↦ by
      change (TauCeti.heatKernel s y : ℂ) • 𝓕 (ψ_S : E → ℂ) y = _
      rw [h𝓕ψ y, Complex.real_smul, smul_eq_mul]
    rw [hlhs, hrhs] at h
    exact h.symm
  have hξ_ae : ∀ᵐ ξ : E ∂volume, 0 < lam ξ ∧ lam ξ ≠ 1 := by
    have h0 : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : E))
    have hsph : ∀ᵐ ξ : E ∂volume, ξ ∉ sphere (0 : E) (2 * Real.pi)⁻¹ :=
      compl_mem_ae_iff.mpr (Measure.addHaar_sphere_of_ne_zero volume 0
        (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
    filter_upwards [h0, hsph] with ξ hξ0 hξs
    have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    refine ⟨by dsimp [lam]; positivity, fun h1 ↦ hξs ?_⟩
    rw [mem_sphere_zero_iff_norm]
    have hsq : (2 * Real.pi * ‖ξ‖) ^ 2 = 1 ^ 2 := by dsimp [lam] at h1; linarith
    have heq : 2 * Real.pi * ‖ξ‖ = 1 := (sq_eq_sq₀ (by positivity) zero_le_one).mp hsq
    field_simp [Real.pi_ne_zero] at heq ⊢; linarith
  have hφ_int : Integrable (φ : E → ℝ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  obtain ⟨M₀, hM₀_raw⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  let M_φ : ℝ := max 1 M₀
  have hMφ_pos : 0 < M_φ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hφ_bd : ∀ y : E, ‖φ y‖ ≤ M_φ := fun y ↦ (hM₀_raw y).trans (le_max_right 1 M₀)
  have hinv_gam_cont : ContinuousOn (fun t : ℝ ↦ (Real.Gamma t)⁻¹) (Ioo 0 1) := fun t ht ↦
    ((Real.differentiableAt_Gamma fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m, ht.1]).continuousAt.inv₀
      (Real.Gamma_pos_of_pos ht.1).ne').continuousWithinAt
  -- Step 3: For every `u > 0`, evaluate `∫ x : E, heatFrullaniIntegrand φ x u • Φ x`.
  have hu_pair : ∀ u > (0 : ℝ),
      ∫ x : E, heatFrullaniIntegrand (φ : E → ℝ) x u • Φ x =
        ∫ ξ : E, ((Real.exp (-u) - Real.exp (-(u * lam ξ))) / (u * Real.log (lam ξ))) • ψ_S ξ :=
    fun u hu ↦ by
      have hconv_int : Integrable (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) volume := by
        let Q_c : E × E → ℝ := fun p ↦ TauCeti.heatKernel u (p.1 - p.2) * φ p.2
        have hQc_meas : AEStronglyMeasurable Q_c (volume.prod volume) := by
          simp only [Q_c, TauCeti.heatKernel_apply]
          exact (((measurable_const.pow_const _).mul
            ((((continuous_fst.sub continuous_snd).norm.pow 2).measurable.neg.div
              measurable_const).exp)).mul (φ.continuous.measurable.comp measurable_snd))
              |>.aestronglyMeasurable
        have hQc_int : Integrable Q_c (volume.prod volume) := by
          rw [integrable_prod_iff' hQc_meas]
          refine ⟨.of_forall fun y ↦
            ((TauCeti.integrable_heatKernel hu).comp_sub_right y).mul_const (φ y), ?_⟩
          refine hφ_int.norm.mono' hQc_meas.prod_swap.norm.integral_prod_right'
            (.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hn : (fun x : E ↦ ‖Q_c (x, y)‖) =
              fun x ↦ TauCeti.heatKernel u (x - y) * ‖φ y‖ := funext fun x ↦ by
            dsimp only [Q_c]; rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hu _).le]
          rw [hn, integral_mul_const, integral_sub_right_eq_self (TauCeti.heatKernel u) y,
            TauCeti.integral_heatKernel hu, one_mul]
        exact Integrable.congr hQc_int.integral_prod_left
          (.of_forall fun x ↦ by dsimp only; rw [convolution_lsmul_swap]; rfl)
      have hgu_int : Integrable (fun x : E ↦ heatFrullaniIntegrand (φ : E → ℝ) x u) volume :=
        ((hφ_int.const_mul (Real.exp (-u))).sub hconv_int).div_const u
      have hgu_bd : ∀ x : E, ‖heatFrullaniIntegrand (φ : E → ℝ) x u‖ ≤ (2 * M_φ) / u := fun x ↦ by
        rw [heatFrullaniIntegrand_def, Real.norm_eq_abs, abs_div, abs_of_pos hu]
        have h1 : |Real.exp (-u) * φ x| ≤ M_φ := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (Real.exp_le_one_iff.mpr (by linarith))).trans
            (by simpa [Real.norm_eq_abs] using hφ_bd x)
        have h2 : |(TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x| ≤ M_φ := by
          simpa [Real.norm_eq_abs] using TauCeti.norm_heatKernel_convolution_le hu
            (.of_forall hφ_bd) x
        exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) hu.le
      have hgu_intC : Integrable (fun x : E ↦ (heatFrullaniIntegrand (φ : E → ℝ) x u : ℂ)) volume :=
        hgu_int.ofReal
      have hR_pair := integrable_chenVeronRemainder_smul_and_integral_eq hd hgu_intC
        (M := (2 * M_φ) / u) (fun x ↦ by simpa using hgu_bd x)
      have hR_int : Integrable
          (fun x : E ↦ heatFrullaniIntegrand (φ : E → ℝ) x u • (chenVeronRemainder x : ℂ))
          volume :=
        hR_pair.1.congr (.of_forall fun _ ↦ by simp [Complex.real_smul, mul_comm])
      obtain ⟨C_ψ, hCψ_pos, hfar_ψ⟩ := exists_norm_helmholtzRadialProfile_le_atTop d
      have hψ_loc := locallyIntegrable_helmholtzRadialProfile_norm (E := E) hd
      have hψ_smul_int : ∀ {h : E → ℝ}, Integrable h volume → (∃ B ≥ 0, ∀ x : E, ‖h x‖ ≤ B) →
          Integrable (fun x : E ↦ h x • helmholtzRadialProfile d ‖x‖) volume := by
        intro h hh_int ⟨B, _, hB⟩
        have hm : AEStronglyMeasurable (fun x : E ↦ h x • helmholtzRadialProfile d ‖x‖) volume :=
          hh_int.aestronglyMeasurable.smul hψ_loc.aestronglyMeasurable
        have hin : IntegrableOn (fun x : E ↦ h x • helmholtzRadialProfile d ‖x‖)
            (closedBall (0 : E) 1) volume := by
          refine ((hψ_loc.integrableOn_isCompact (isCompact_closedBall 0 1)).norm.const_mul B).mono'
            hm.restrict ?_
          filter_upwards [ae_restrict_mem measurableSet_closedBall] with x _
          rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
        have hout : IntegrableOn (fun x : E ↦ h x • helmholtzRadialProfile d ‖x‖)
            (closedBall (0 : E) 1)ᶜ volume := by
          refine (hh_int.norm.integrableOn.const_mul C_ψ).mono' hm.restrict ?_
          filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
          have hx1 : 1 ≤ ‖x‖ := le_of_lt (by simpa [mem_closedBall] using hx)
          have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
          have hrp1 : ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) ≤ 1 :=
            calc ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) ≤ ‖x‖ ^ (0 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : -(((d : ℝ) - 1) / 2) ≤ 0)
              _ = 1 := Real.rpow_zero ‖x‖
          rw [norm_smul, mul_comm C_ψ]
          exact mul_le_mul_of_nonneg_left
            ((hfar_ψ ‖x‖ hx1).1.trans (mul_le_of_le_one_right hCψ_pos.le hrp1)) (norm_nonneg _)
        rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) 1)]
        exact hin.union hout
      have hψ_gu_int : Integrable
          (fun x : E ↦ heatFrullaniIntegrand (φ : E → ℝ) x u • helmholtzRadialProfile d ‖x‖)
          volume :=
        hψ_smul_int hgu_int ⟨(2 * M_φ) / u, by positivity, hgu_bd⟩
      -- Substep 3a: Pairing against `ψ_d ‖·‖`.
      have hψ_val : ∫ x : E,
          heatFrullaniIntegrand (φ : E → ℝ) x u • helmholtzRadialProfile d ‖x‖ =
          ∫ ξ : E, (u⁻¹ * ∫ v in Ioo (0 : ℝ) u,
            Real.exp (-(u - v)) * Real.exp (-(v * lam ξ))) • ψ_S ξ := by
        let W_xy : E × E → ℂ := fun p ↦
          (TauCeti.heatKernel u (p.1 - p.2) * φ p.2) • helmholtzRadialProfile d ‖p.1‖
        have hW_meas : AEStronglyMeasurable W_xy (volume.prod volume) := by
          have hk : Measurable fun p : E × E ↦ TauCeti.heatKernel u (p.1 - p.2) * φ p.2 := by
            simp only [TauCeti.heatKernel_apply]
            exact ((measurable_const.pow_const _).mul
              ((((continuous_fst.sub continuous_snd).norm.pow 2).measurable.neg.div
                measurable_const).exp)).mul (φ.continuous.measurable.comp measurable_snd)
          exact hk.aestronglyMeasurable.smul hψ_loc.aestronglyMeasurable.comp_fst
        have hW_int : Integrable W_xy (volume.prod volume) := by
          rw [integrable_prod_iff' hW_meas]
          let B_ψ : ℝ := (4 * Real.pi * u) ^ (-(d : ℝ) / 2) *
            (∫ x in closedBall (0 : E) 1, ‖helmholtzRadialProfile d ‖x‖‖) + C_ψ
          refine ⟨.of_forall fun y ↦ ?_, ?_⟩
          · have h1 := (integrable_heatKernel_smul_helmholtzRadialProfile hd hu y).smul (φ y)
            refine h1.congr (.of_forall fun x ↦ ?_)
            dsimp only [W_xy, Pi.smul_apply]
            rw [← neg_sub y x, TauCeti.heatKernel_neg, mul_comm (TauCeti.heatKernel u _), mul_smul]
          · refine (hφ_int.norm.const_mul B_ψ).mono' hW_meas.prod_swap.norm.integral_prod_right'
              (.of_forall fun y ↦ ?_)
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            have hi_y : Integrable
                (fun x : E ↦ TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖x‖) volume :=
              (integrable_heatKernel_smul_helmholtzRadialProfile hd hu y).congr
                (.of_forall fun x ↦ by dsimp only; rw [← neg_sub y x, TauCeti.heatKernel_neg])
            have hn_eq : (fun x : E ↦ ‖W_xy (x, y)‖) =
                fun x ↦ ‖TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖x‖‖ * ‖φ y‖ :=
              funext fun x ↦ by
                dsimp only [W_xy]; rw [norm_smul, norm_mul, norm_smul, mul_right_comm]
            rw [hn_eq, integral_mul_const]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [← setIntegral_univ, ← union_compl_self (closedBall (0 : E) 1),
              setIntegral_union disjoint_compl_right isClosed_closedBall.measurableSet.compl
                hi_y.norm.integrableOn hi_y.norm.integrableOn]
            have hb_in : ∫ x in closedBall (0 : E) 1,
                ‖TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖x‖‖ ≤
                (4 * Real.pi * u) ^ (-(d : ℝ) / 2) *
                  ∫ x in closedBall (0 : E) 1, ‖helmholtzRadialProfile d ‖x‖‖ := by
              rw [← integral_const_mul]
              refine setIntegral_mono_on hi_y.norm.integrableOn
                ((hψ_loc.integrableOn_isCompact (isCompact_closedBall 0 1)).norm.const_mul _)
                measurableSet_closedBall fun x _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hu _).le]
              exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hu _) (norm_nonneg _)
            have hb_out : ∫ x in (closedBall (0 : E) 1)ᶜ,
                ‖TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖x‖‖ ≤ C_ψ := by
              have hK_sub : Integrable (fun x : E ↦ TauCeti.heatKernel u (x - y)) volume :=
                (TauCeti.integrable_heatKernel hu).comp_sub_right y
              calc ∫ x in (closedBall (0 : E) 1)ᶜ,
                      ‖TauCeti.heatKernel u (x - y) • helmholtzRadialProfile d ‖x‖‖
                  ≤ ∫ x in (closedBall (0 : E) 1)ᶜ, C_ψ * TauCeti.heatKernel u (x - y) := by
                    refine setIntegral_mono_on hi_y.norm.integrableOn
                      (hK_sub.integrableOn.const_mul C_ψ)
                      isClosed_closedBall.measurableSet.compl fun x hx ↦ ?_
                    have hx1 : 1 ≤ ‖x‖ := le_of_lt (by simpa [mem_closedBall] using hx)
                    have hd_real : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
                    have hrp1 : ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) ≤ 1 :=
                      calc ‖x‖ ^ (-(((d : ℝ) - 1) / 2)) ≤ ‖x‖ ^ (0 : ℝ) :=
                            Real.rpow_le_rpow_of_exponent_le hx1
                              (by linarith : -(((d : ℝ) - 1) / 2) ≤ 0)
                        _ = 1 := Real.rpow_zero ‖x‖
                    rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hu _).le,
                      mul_comm C_ψ]
                    exact mul_le_mul_of_nonneg_left
                      ((hfar_ψ ‖x‖ hx1).1.trans (mul_le_of_le_one_right hCψ_pos.le hrp1))
                      (TauCeti.heatKernel_pos hu _).le
                _ ≤ ∫ x : E, C_ψ * TauCeti.heatKernel u (x - y) :=
                    setIntegral_le_integral (hK_sub.const_mul C_ψ)
                      (.of_forall fun _ ↦ mul_nonneg hCψ_pos.le (TauCeti.heatKernel_pos hu _).le)
                _ = C_ψ := by
                    rw [integral_const_mul, integral_sub_right_eq_self (TauCeti.heatKernel u) y,
                      TauCeti.integral_heatKernel hu, mul_one]
            dsimp only [B_ψ]; linarith
        have hy0 : ∀ᵐ y : E ∂volume, y ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : E))
        have hW_slice : (fun y : E ↦ ∫ x : E, W_xy (x, y)) =ᵐ[volume]
            fun y ↦ φ y • (Real.exp (-u) • helmholtzRadialProfile d ‖y‖ -
              ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v y : ℝ) : ℂ)) :=
          hy0.mono fun y hy ↦ by
            dsimp only
            have h1 : (fun x : E ↦ W_xy (x, y)) =
                fun x ↦ φ y • (TauCeti.heatKernel u (y - x) • helmholtzRadialProfile d ‖x‖) :=
              funext fun x ↦ by
                dsimp only [W_xy]
                rw [← neg_sub y x, TauCeti.heatKernel_neg, mul_comm (TauCeti.heatKernel u _),
                  mul_smul]
            rw [h1, integral_smul, integral_heatKernel_smul_helmholtzRadialProfile hd hu hy]
        have hconv_ψ : ∫ x : E,
            (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x • helmholtzRadialProfile d ‖x‖ =
            ∫ y : E, φ y • (Real.exp (-u) • helmholtzRadialProfile d ‖y‖ -
              ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v y : ℝ) : ℂ)) := by
          have hl : (fun x : E ↦
              (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x • helmholtzRadialProfile d ‖x‖) =
              fun x ↦ ∫ y : E, W_xy (x, y) := funext fun x ↦ by
            rw [convolution_lsmul_swap, ← integral_smul_const]; rfl
          rw [hl, integral_integral_swap hW_int]
          exact integral_congr_ae hW_slice
        have hφ_ψ_int : Integrable
            (fun x : E ↦ (Real.exp (-u) * φ x) • helmholtzRadialProfile d ‖x‖) volume :=
          hψ_smul_int (hφ_int.const_mul _)
            ⟨Real.exp (-u) * M_φ, by positivity, fun x ↦ by
              rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact mul_le_mul_of_nonneg_left (hφ_bd x) (Real.exp_pos _).le⟩
        have hconv_ψ_int : Integrable
            (fun x : E ↦ (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x • helmholtzRadialProfile d ‖x‖)
            volume :=
          hψ_smul_int hconv_int ⟨M_φ, hMφ_pos.le, fun x ↦
            TauCeti.norm_heatKernel_convolution_le hu (.of_forall hφ_bd) x⟩
        have hdiff_ψ : ∫ x : E,
            heatFrullaniIntegrand (φ : E → ℝ) x u • helmholtzRadialProfile d ‖x‖ =
            u⁻¹ • ∫ y : E, φ y •
              ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v y : ℝ) : ℂ) := by
          have hrew : (fun x : E ↦
              heatFrullaniIntegrand (φ : E → ℝ) x u • helmholtzRadialProfile d ‖x‖) =
              fun x ↦ u⁻¹ • ((Real.exp (-u) * φ x) • helmholtzRadialProfile d ‖x‖ -
                (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x • helmholtzRadialProfile d ‖x‖) :=
            funext fun x ↦ by
              rw [heatFrullaniIntegrand_def, div_eq_inv_mul, mul_smul, sub_smul]
          rw [hrew, integral_smul, integral_sub hφ_ψ_int hconv_ψ_int, hconv_ψ,
            ← integral_sub hφ_ψ_int (hW_int.integral_prod_right.congr hW_slice)]
          congr 1
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          rw [mul_comm (Real.exp (-u)) (φ y), mul_smul, smul_sub, sub_sub_cancel]
        let μ_ioo : Measure ℝ := volume.restrict (Ioo 0 u)
        let U_yv : E × ℝ → ℂ := fun p ↦
          (Real.exp (-(u - p.2)) * TauCeti.heatKernel p.2 p.1) • (φ p.1 : ℂ)
        have hUyv_meas : AEStronglyMeasurable U_yv (volume.prod μ_ioo) := by
          have hk : Measurable fun p : E × ℝ ↦
              Real.exp (-(u - p.2)) * TauCeti.heatKernel p.2 p.1 := by
            simp only [TauCeti.heatKernel_apply]
            exact ((measurable_const.sub measurable_snd).neg.exp).mul
              (((measurable_const.mul measurable_snd).pow_const _).mul
                (((continuous_fst.norm.pow 2).measurable.neg.div
                  (measurable_const.mul measurable_snd)).exp))
          exact hk.aestronglyMeasurable.smul
            (Complex.continuous_ofReal.comp φ.continuous).aestronglyMeasurable.comp_fst
        have hUyv_v : ∀ v ∈ Ioo (0 : ℝ) u, Integrable (fun y : E ↦ U_yv (y, v)) volume ∧
            ∀ y : E, ‖U_yv (y, v)‖ ≤ M_φ * TauCeti.heatKernel v y := fun v hv ↦ by
          have hpt : ∀ y : E, ‖U_yv (y, v)‖ ≤ M_φ * TauCeti.heatKernel v y := fun y ↦ by
            dsimp only [U_yv]
            have hk_nn : 0 ≤ TauCeti.heatKernel v y := (TauCeti.heatKernel_pos hv.1 y).le
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hk_nn),
              Complex.norm_real]
            calc (Real.exp (-(u - v)) * TauCeti.heatKernel v y) * ‖φ y‖
                ≤ (1 * TauCeti.heatKernel v y) * M_φ :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (Real.exp_le_one_iff.mpr (by linarith [hv.2]))
                    hk_nn) (hφ_bd y) (norm_nonneg _) (mul_nonneg zero_le_one hk_nn)
              _ = M_φ * TauCeti.heatKernel v y := by ring
          have hcont_y : Continuous fun y : E ↦ U_yv (y, v) := by
            dsimp only [U_yv]
            exact (continuous_const.mul (TauCeti.contDiff_heatKernel v (k := 0)).continuous).smul
              (Complex.continuous_ofReal.comp φ.continuous)
          exact ⟨((TauCeti.integrable_heatKernel hv.1).const_mul M_φ).mono'
            hcont_y.aestronglyMeasurable (.of_forall hpt), hpt⟩
        have hUyv_int : Integrable U_yv (volume.prod μ_ioo) := by
          rw [integrable_prod_iff' hUyv_meas]
          refine ⟨ae_restrict_mem measurableSet_Ioo |>.mono fun v hv ↦ (hUyv_v v hv).1, ?_⟩
          refine (integrableOn_const (C := M_φ) measure_Ioo_lt_top.ne).mono'
            hUyv_meas.prod_swap.norm.integral_prod_right' ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc ∫ y : E, ‖U_yv (y, v)‖
              ≤ ∫ y : E, M_φ * TauCeti.heatKernel v y :=
                integral_mono (hUyv_v v hv).1.norm
                  ((TauCeti.integrable_heatKernel hv.1).const_mul M_φ) (hUyv_v v hv).2
            _ = M_φ := by rw [integral_const_mul, TauCeti.integral_heatKernel hv.1, mul_one]
        let V_vξ : ℝ × E → ℂ := fun p ↦
          (Real.exp (-(u - p.1)) * Real.exp (-(p.1 * lam p.2))) • ψ_S p.2
        have hVvξ_meas : AEStronglyMeasurable V_vξ (μ_ioo.prod volume) :=
          (((measurable_const.sub measurable_fst).neg.exp.mul
            ((measurable_fst.mul
              (hlam_meas.comp measurable_snd)).neg.exp)).aestronglyMeasurable).smul
            ψ_S.continuous.aestronglyMeasurable.comp_snd
        have hVvξ_ξ : ∀ ξ : E, Integrable (fun v : ℝ ↦ V_vξ (v, ξ)) μ_ioo := fun ξ ↦ by
          have hcont_v : Continuous fun v : ℝ ↦
              Real.exp (-(u - v)) * Real.exp (-(v * lam ξ)) := by fun_prop
          exact (hcont_v.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).smul_const
            (ψ_S ξ)
        have hVvξ_int : Integrable V_vξ (μ_ioo.prod volume) := by
          rw [integrable_prod_iff' hVvξ_meas]
          refine ⟨.of_forall hVvξ_ξ, ?_⟩
          refine (ψ_S.integrable.norm.const_mul u).mono'
            hVvξ_meas.prod_swap.norm.integral_prod_right' (.of_forall fun ξ ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc ∫ v, ‖V_vξ (v, ξ)‖ ∂μ_ioo
              ≤ ∫ _ in Ioo (0 : ℝ) u, ‖ψ_S ξ‖ := by
                refine setIntegral_mono_on (hVvξ_ξ ξ).norm
                  (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun v hv ↦ ?_
                dsimp only [V_vξ]
                rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                have h1 : Real.exp (-(u - v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.2])
                have h2 : Real.exp (-(v * lam ξ)) ≤ 1 := Real.exp_le_one_iff.mpr
                  (by nlinarith [hv.1, show 0 ≤ lam ξ by dsimp [lam]; positivity])
                exact mul_le_of_le_one_left (norm_nonneg _)
                  ((mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1))
            _ = u * ‖ψ_S ξ‖ := by
                rw [setIntegral_const, smul_eq_mul]
                simp [Measure.real, ENNReal.toReal_ofReal hu.le]
        rw [hdiff_ψ]
        have hy_eq : (fun y : E ↦ φ y •
            ∫ v in Ioo (0 : ℝ) u, ((Real.exp (-(u - v)) * TauCeti.heatKernel v y : ℝ) : ℂ)) =
            fun y ↦ ∫ v, U_yv (y, v) ∂μ_ioo := funext fun y ↦ by
          rw [← integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
          dsimp only [U_yv]; simp [Complex.real_smul, mul_comm]
        rw [hy_eq, integral_integral_swap hUyv_int]
        have hv_eq : EqOn (fun v : ℝ ↦ ∫ y : E, U_yv (y, v))
            (fun v ↦ ∫ ξ : E, V_vξ (v, ξ)) (Ioo 0 u) := fun v hv ↦ by
          dsimp only
          have h1 : (fun y : E ↦ U_yv (y, v)) =
              fun y ↦ Real.exp (-(u - v)) • (TauCeti.heatKernel v y • (φ y : ℂ)) :=
            funext fun _ ↦ by dsimp only [U_yv]; rw [mul_smul]
          have h2 : (fun ξ : E ↦ V_vξ (v, ξ)) =
              fun ξ ↦ Real.exp (-(u - v)) • (Real.exp (-(v * lam ξ)) • ψ_S ξ) :=
            funext fun _ ↦ by dsimp only [V_vξ]; rw [mul_smul]
          rw [h1, integral_smul, hheat_fourier hv.1, ← integral_smul, h2]
        rw [setIntegral_congr_fun measurableSet_Ioo hv_eq, integral_integral_swap hVvξ_int,
          ← integral_smul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp only [V_vξ]
        rw [integral_smul_const, smul_smul]
      have hi_exp_ψ : ∀ {c : ℝ}, 0 < c →
          Integrable (fun ξ : E ↦ Real.exp (-(c * lam ξ)) • ψ_S ξ) volume := fun {c} hc ↦ by
        refine ψ_S.integrable.norm.mono'
          (((hlam_meas.const_mul c).neg.exp).aestronglyMeasurable.smul
            ψ_S.continuous.aestronglyMeasurable)
          (.of_forall fun ξ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hc, show 0 ≤ lam ξ by dsimp [lam]; positivity]))
      -- Substep 3b: Pairing against `chenVeronRemainder`.
      have hR_val : ∃ f_R : E → ℂ, Integrable f_R volume ∧
          (∫ x : E, heatFrullaniIntegrand (φ : E → ℝ) x u • (chenVeronRemainder x : ℂ) =
            ∫ ξ : E, f_R ξ) ∧
          f_R =ᵐ[volume] fun ξ : E ↦ (u⁻¹ * ((Real.exp (-u) - Real.exp (-(u * lam ξ))) *
            ∫ t in Ioo (0 : ℝ) 1, (Real.Gamma t)⁻¹ *
              ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v * Real.exp (-(v * lam ξ)))) • ψ_S ξ := by
        have hkv_gu : ∀ v > (0 : ℝ),
            ∫ x : E, TauCeti.heatKernel v x • (heatFrullaniIntegrand (φ : E → ℝ) x u : ℂ) =
              u⁻¹ • ∫ ξ : E, ((Real.exp (-u) - Real.exp (-(u * lam ξ))) *
                Real.exp (-(v * lam ξ))) • ψ_S ξ := fun v hv ↦ by
          let C_xy : E × E → ℝ := fun p ↦
            TauCeti.heatKernel v p.1 * (TauCeti.heatKernel u (p.1 - p.2) * φ p.2)
          have hCxy_meas : AEStronglyMeasurable C_xy (volume.prod volume) := by
            simp only [C_xy, TauCeti.heatKernel_apply]
            exact (((measurable_const.pow_const _).mul
              (((continuous_fst.norm.pow 2).measurable.neg.div measurable_const).exp)).mul
              (((measurable_const.pow_const _).mul
                ((((continuous_fst.sub continuous_snd).norm.pow 2).measurable.neg.div
                  measurable_const).exp)).mul (φ.continuous.measurable.comp measurable_snd)))
              |>.aestronglyMeasurable
          have hck : ∀ y : E, ∫ x : E, TauCeti.heatKernel v x * TauCeti.heatKernel u (x - y) =
              TauCeti.heatKernel (v + u) y := fun y ↦ by
            have heq : (fun x : E ↦ TauCeti.heatKernel v x * TauCeti.heatKernel u (x - y)) =
                fun x ↦ TauCeti.heatKernel v x • TauCeti.heatKernel u (y - x) :=
              funext fun x ↦ by rw [← neg_sub y x, TauCeti.heatKernel_neg, smul_eq_mul]
            rw [heq]
            exact congrFun (TauCeti.heatKernel_convolution_heatKernel hv hu) y
          have hCxy_int : Integrable C_xy (volume.prod volume) := by
            rw [integrable_prod_iff' hCxy_meas]
            refine ⟨.of_forall fun y ↦ ?_, ?_⟩
            · have hcont_x : Continuous fun x : E ↦ C_xy (x, y) := by
                dsimp only [C_xy]
                exact (TauCeti.contDiff_heatKernel v (k := 0)).continuous.mul
                  (((TauCeti.contDiff_heatKernel u (k := 0)).continuous.comp
                    (continuous_id.sub continuous_const)).mul continuous_const)
              refine ((TauCeti.integrable_heatKernel hv).const_mul
                ((4 * Real.pi * u) ^ (-(d : ℝ) / 2) * ‖φ y‖)).mono'
                hcont_x.aestronglyMeasurable (.of_forall fun x ↦ ?_)
              dsimp only [C_xy]
              rw [norm_mul, norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hv _).le,
                Real.norm_of_nonneg (TauCeti.heatKernel_pos hu _).le]
              calc TauCeti.heatKernel v x * (TauCeti.heatKernel u (x - y) * ‖φ y‖)
                  ≤ TauCeti.heatKernel v x * ((4 * Real.pi * u) ^ (-(d : ℝ) / 2) * ‖φ y‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le hu _) (norm_nonneg _))
                      (TauCeti.heatKernel_pos hv _).le
                _ = _ := by ring
            · refine (hφ_int.norm.const_mul
                ((4 * Real.pi * (v + u)) ^ (-(d : ℝ) / 2))).mono'
                hCxy_meas.prod_swap.norm.integral_prod_right' (.of_forall fun y ↦ ?_)
              rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
              have hn : (fun x : E ↦ ‖C_xy (x, y)‖) =
                  fun x ↦ (TauCeti.heatKernel v x * TauCeti.heatKernel u (x - y)) * ‖φ y‖ :=
                funext fun x ↦ by
                  dsimp only [C_xy]
                  rw [norm_mul, norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hv _).le,
                    Real.norm_of_nonneg (TauCeti.heatKernel_pos hu _).le, mul_assoc]
              rw [hn, integral_mul_const, hck y]
              exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le (add_pos hv hu) y)
                (norm_nonneg _)
          have hconv_ck : ∫ x : E,
              TauCeti.heatKernel v x • ((TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x : ℂ) =
              ∫ ξ : E, Real.exp (-((v + u) * lam ξ)) • ψ_S ξ := by
            have hreal : ∫ x : E, TauCeti.heatKernel v x * (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x =
                ∫ y : E, TauCeti.heatKernel (v + u) y * φ y := by
              have hl : (fun x : E ↦
                  TauCeti.heatKernel v x * (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x) =
                  fun x ↦ ∫ y : E, C_xy (x, y) := funext fun x ↦ by
                rw [convolution_lsmul_swap, ← integral_const_mul]; rfl
              have hr : (fun y : E ↦ ∫ x : E, C_xy (x, y)) =
                  fun y ↦ TauCeti.heatKernel (v + u) y * φ y := funext fun y ↦ by
                have h1 : (fun x : E ↦ C_xy (x, y)) =
                    fun x ↦ (TauCeti.heatKernel v x * TauCeti.heatKernel u (x - y)) * φ y :=
                  funext fun _ ↦ by dsimp only [C_xy]; ring
                rw [h1, integral_mul_const, hck y]
              rw [hl, integral_integral_swap hCxy_int, hr]
            have hC1 : ∫ x : E,
                TauCeti.heatKernel v x • ((TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x : ℂ) =
                ((∫ x : E,
                  TauCeti.heatKernel v x * (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x : ℝ) : ℂ) := by
              simpa [Complex.real_smul] using
                (integral_ofReal (𝕜 := ℂ) (f := fun x : E ↦
                  TauCeti.heatKernel v x * (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x))
            have hC2 : ∫ y : E, TauCeti.heatKernel (v + u) y • (φ y : ℂ) =
                ((∫ y : E, TauCeti.heatKernel (v + u) y * φ y : ℝ) : ℂ) := by
              simpa [Complex.real_smul] using
                (integral_ofReal (𝕜 := ℂ) (f := fun y : E ↦ TauCeti.heatKernel (v + u) y * φ y))
            rw [hC1, hreal, ← hC2, hheat_fourier (add_pos hv hu)]
          have hi1 : Integrable
              (fun x : E ↦ Real.exp (-u) • (TauCeti.heatKernel v x • (φ x : ℂ))) volume := by
            have hkv_cont : Continuous (TauCeti.heatKernel v : E → ℝ) :=
              (TauCeti.contDiff_heatKernel v (k := 0)).continuous
            have hcont1 : Continuous fun x : E ↦
                Real.exp (-u) • (TauCeti.heatKernel v x • (φ x : ℂ)) := by fun_prop
            refine ((TauCeti.integrable_heatKernel hv).const_mul (Real.exp (-u) * M_φ)).mono'
              hcont1.aestronglyMeasurable (.of_forall fun x ↦ ?_)
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (TauCeti.heatKernel_pos hv x).le, Complex.norm_real]
            calc Real.exp (-u) * (TauCeti.heatKernel v x * ‖φ x‖)
                ≤ Real.exp (-u) * (TauCeti.heatKernel v x * M_φ) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (hφ_bd x) (TauCeti.heatKernel_pos hv x).le)
                    (Real.exp_pos _).le
              _ = (Real.exp (-u) * M_φ) * TauCeti.heatKernel v x := by ring
          have hi2 : Integrable (fun x : E ↦
              TauCeti.heatKernel v x • ((TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x : ℂ)) volume := by
            have hr : Integrable
                (fun x : E ↦ TauCeti.heatKernel v x * (TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x)
                volume :=
              hCxy_int.integral_prod_left.congr (.of_forall fun x ↦ by
                dsimp only
                rw [convolution_lsmul_swap, ← integral_const_mul]; rfl)
            exact hr.ofReal.congr (.of_forall fun _ ↦ by simp [Complex.real_smul])
          have hi_exp_u : Integrable
              (fun ξ : E ↦ Real.exp (-u) • (Real.exp (-(v * lam ξ)) • ψ_S ξ)) volume :=
            (hi_exp_ψ hv).smul (Real.exp (-u))
          have hrew : (fun x : E ↦
              TauCeti.heatKernel v x • (heatFrullaniIntegrand (φ : E → ℝ) x u : ℂ)) =
              fun x ↦ u⁻¹ • (Real.exp (-u) • (TauCeti.heatKernel v x • (φ x : ℂ)) -
                TauCeti.heatKernel v x • ((TauCeti.heatKernel u ⋆ (φ : E → ℝ)) x : ℂ)) :=
            funext fun x ↦ by
              rw [heatFrullaniIntegrand_def]; simp [Complex.real_smul, div_eq_inv_mul]; ring
          rw [hrew, integral_smul, integral_sub hi1 hi2, integral_smul, hheat_fourier hv, hconv_ck,
            ← integral_smul, ← integral_sub hi_exp_u (hi_exp_ψ (add_pos hv hu))]
          congr 1
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          rw [show -((v + u) * lam ξ) = -(u * lam ξ) + -(v * lam ξ) by ring, Real.exp_add]
          simp only [Complex.real_smul]; push_cast; ring
        let μ_t : Measure ℝ := volume.restrict (Ioo 0 1)
        let μ_v : Measure ℝ := volume.restrict (Ioi 0)
        let μ_tv : Measure (ℝ × ℝ) := μ_t.prod μ_v
        let R_Ξ : (ℝ × ℝ) × E → ℂ := fun q ↦
          ((Real.Gamma q.1.1)⁻¹ * helmholtzHeatWeight q.1.1 q.1.2 *
            ((Real.exp (-u) - Real.exp (-(u * lam q.2))) * Real.exp (-(q.1.2 * lam q.2)))) •
            ψ_S q.2
        have hRΞ_meas : AEStronglyMeasurable R_Ξ (μ_tv.prod volume) := by
          have hg : AEStronglyMeasurable (fun q : (ℝ × ℝ) × E ↦ (Real.Gamma q.1.1)⁻¹)
              (μ_tv.prod volume) :=
            ((hinv_gam_cont.aestronglyMeasurable measurableSet_Ioo).comp_fst).comp_fst
          have hw1 : Measurable fun q : (ℝ × ℝ) × E ↦ helmholtzHeatWeight q.1.1 q.1.2 :=
            measurable_helmholtzHeatWeight_uncurry.comp measurable_fst
          have hw2 : Measurable fun q : (ℝ × ℝ) × E ↦
              (Real.exp (-u) - Real.exp (-(u * lam q.2))) * Real.exp (-(q.1.2 * lam q.2)) :=
            (measurable_const.sub
              ((measurable_const.mul (hlam_meas.comp measurable_snd)).neg.exp)).mul
              (((measurable_snd.comp measurable_fst).mul
                (hlam_meas.comp measurable_snd)).neg.exp)
          exact ((hg.mul hw1.aestronglyMeasurable).mul hw2.aestronglyMeasurable).smul
            ψ_S.continuous.aestronglyMeasurable.comp_snd
        have hRΞ_slice : ∀ {ξ : E}, 0 < lam ξ → lam ξ ≠ 1 →
            Integrable (fun p : ℝ × ℝ ↦ R_Ξ (p, ξ)) μ_tv ∧
              ∫ p : ℝ × ℝ, ‖R_Ξ (p, ξ)‖ ∂μ_tv ≤ 2 * ‖ψ_S ξ‖ ∧
              ∫ p : ℝ × ℝ, R_Ξ (p, ξ) ∂μ_tv =
                ((Real.exp (-u) - Real.exp (-(u * lam ξ))) *
                  ∫ t in Ioo (0 : ℝ) 1, (Real.Gamma t)⁻¹ *
                    ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v * Real.exp (-(v * lam ξ))) •
                  ψ_S ξ := by
          intro ξ hξ0 hξ1
          have hmeas_ξ : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ R_Ξ (p, ξ)) μ_tv := by
            have hg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Real.Gamma p.1)⁻¹) μ_tv :=
              (hinv_gam_cont.aestronglyMeasurable measurableSet_Ioo).comp_fst
            have hw1 : Measurable fun p : ℝ × ℝ ↦ helmholtzHeatWeight p.1 p.2 :=
              measurable_helmholtzHeatWeight_uncurry
            have hw2 : Measurable fun p : ℝ × ℝ ↦
                (Real.exp (-u) - Real.exp (-(u * lam ξ))) * Real.exp (-(p.2 * lam ξ)) :=
              measurable_const.mul ((measurable_snd.mul measurable_const).neg.exp)
            exact ((hg.mul hw1.aestronglyMeasurable).mul hw2.aestronglyMeasurable).smul
              (aestronglyMeasurable_const (b := ψ_S ξ))
          have hexp_diff_le : |Real.exp (-u) - Real.exp (-(u * lam ξ))| ≤ 2 :=
            (abs_sub _ _).trans (by
              rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
              have h1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              have h2 : Real.exp (-(u * lam ξ)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith)
              linarith)
          have ht_bound : ∀ t ∈ Ioo (0 : ℝ) 1,
              Integrable (fun v : ℝ ↦ R_Ξ ((t, v), ξ)) μ_v ∧
              ∫ v : ℝ, ‖R_Ξ ((t, v), ξ)‖ ∂μ_v ≤ 2 * ‖ψ_S ξ‖ := fun t ht ↦ by
            have hwt := integrableOn_and_integral_helmholtzHeatWeight_mul_exp ht hξ0 hξ1
            have hfun : (fun v : ℝ ↦ R_Ξ ((t, v), ξ)) = fun v ↦
                (((Real.Gamma t)⁻¹ * (Real.exp (-u) - Real.exp (-(u * lam ξ)))) *
                  (helmholtzHeatWeight t v * Real.exp (-(v * lam ξ)))) • ψ_S ξ :=
              funext fun v ↦ by dsimp only [R_Ξ]; congr 1; ring
            have hint_v : Integrable (fun v : ℝ ↦ R_Ξ ((t, v), ξ)) μ_v := by
              rw [hfun]
              exact (hwt.1.const_mul _).smul_const (ψ_S ξ)
            refine ⟨hint_v, ?_⟩
            have hn_eq : EqOn (fun v : ℝ ↦ ‖R_Ξ ((t, v), ξ)‖)
                (fun v ↦ (|Real.exp (-u) - Real.exp (-(u * lam ξ))| * ‖ψ_S ξ‖) *
                  ((Real.Gamma t)⁻¹ * (helmholtzHeatWeight t v * Real.exp (-(v * lam ξ)))))
                (Ioi 0) := fun v (hv : 0 < v) ↦ by
              dsimp only [R_Ξ]
              rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
                abs_of_pos (inv_pos.mpr (Real.Gamma_pos_of_pos ht.1)),
                abs_of_nonneg (helmholtzHeatWeight_nonneg ht.2 hv),
                abs_of_pos (Real.exp_pos _)]; ring
            rw [setIntegral_congr_fun measurableSet_Ioi hn_eq, integral_const_mul,
              integral_const_mul, hwt.2.1]
            calc (|Real.exp (-u) - Real.exp (-(u * lam ξ))| * ‖ψ_S ξ‖) *
                    ((lam ξ ^ (1 - t) - 1) / (lam ξ - 1))
                ≤ (2 * ‖ψ_S ξ‖) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hexp_diff_le (norm_nonneg _))
                    hwt.2.2.2 hwt.2.2.1 (by positivity)
              _ = 2 * ‖ψ_S ξ‖ := mul_one _
          have hint_tv : Integrable (fun p : ℝ × ℝ ↦ R_Ξ (p, ξ)) μ_tv := by
            rw [integrable_prod_iff hmeas_ξ]
            refine ⟨ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ (ht_bound t ht).1, ?_⟩
            refine (integrableOn_const (C := 2 * ‖ψ_S ξ‖) measure_Ioo_lt_top.ne).mono'
              hmeas_ξ.norm.integral_prod_right' ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
            exact (ht_bound t ht).2
          refine ⟨hint_tv, ?_, ?_⟩
          · rw [integral_prod _ hint_tv.norm]
            calc ∫ t in Ioo (0 : ℝ) 1, ∫ v : ℝ, ‖R_Ξ ((t, v), ξ)‖ ∂μ_v
                ≤ ∫ _ in Ioo (0 : ℝ) 1, (2 * ‖ψ_S ξ‖) :=
                  setIntegral_mono_on hint_tv.norm.integral_prod_left
                    (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo
                    fun t ht ↦ (ht_bound t ht).2
              _ = 2 * ‖ψ_S ξ‖ := by simp [Measure.real]
          · rw [integral_prod _ hint_tv]
            have ht_eq : EqOn (fun t : ℝ ↦ ∫ v : ℝ, R_Ξ ((t, v), ξ) ∂μ_v)
                (fun t ↦ ((Real.exp (-u) - Real.exp (-(u * lam ξ))) *
                  ((Real.Gamma t)⁻¹ *
                    ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v * Real.exp (-(v * lam ξ)))) •
                  ψ_S ξ) (Ioo 0 1) := fun t _ ↦ by
              dsimp only
              have hv_eq : (fun v : ℝ ↦ R_Ξ ((t, v), ξ)) = fun v ↦
                  ((Real.exp (-u) - Real.exp (-(u * lam ξ))) *
                    ((Real.Gamma t)⁻¹ * (helmholtzHeatWeight t v * Real.exp (-(v * lam ξ))))) •
                    ψ_S ξ := funext fun v ↦ by dsimp only [R_Ξ]; congr 1; ring
              rw [hv_eq, integral_smul_const, integral_const_mul, integral_const_mul]
            rw [setIntegral_congr_fun measurableSet_Ioo ht_eq, integral_smul_const,
              integral_const_mul]
        have hRΞ_int : Integrable R_Ξ (μ_tv.prod volume) := by
          rw [integrable_prod_iff' hRΞ_meas]
          refine ⟨hξ_ae.mono fun ξ hξ ↦ (hRΞ_slice hξ.1 hξ.2).1, ?_⟩
          refine (ψ_S.integrable.norm.const_mul 2).mono'
            hRΞ_meas.prod_swap.norm.integral_prod_right' (hξ_ae.mono fun ξ hξ ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact (hRΞ_slice hξ.1 hξ.2).2.1
        refine ⟨fun ξ ↦ u⁻¹ • ∫ p : ℝ × ℝ, R_Ξ (p, ξ) ∂μ_tv,
          hRΞ_int.integral_prod_right.smul u⁻¹, ?_,
          hξ_ae.mono fun ξ hξ ↦ by dsimp only; rw [(hRΞ_slice hξ.1 hξ.2).2.2, smul_smul]⟩
        dsimp only
        have hlhs_eq : ∫ x : E,
            heatFrullaniIntegrand (φ : E → ℝ) x u • (chenVeronRemainder x : ℂ) =
            ∫ x : E, chenVeronRemainder x • (heatFrullaniIntegrand (φ : E → ℝ) x u : ℂ) :=
          integral_congr_ae (.of_forall fun _ ↦ by simp [Complex.real_smul, mul_comm])
        rw [hlhs_eq, hR_pair.2]
        have hp_eq : EqOn
            (fun t : ℝ ↦ (Real.Gamma t)⁻¹ • ∫ v in Ioi (0 : ℝ), helmholtzHeatWeight t v •
              ∫ x : E, TauCeti.heatKernel v x • (heatFrullaniIntegrand (φ : E → ℝ) x u : ℂ))
            (fun t : ℝ ↦ u⁻¹ • ∫ v : ℝ, (∫ ξ : E, R_Ξ ((t, v), ξ)) ∂μ_v) (Ioo 0 1) :=
          fun t _ ↦ by
            dsimp only
            have hv_eq : EqOn
                (fun v : ℝ ↦ (Real.Gamma t)⁻¹ • (helmholtzHeatWeight t v •
                  ∫ x : E, TauCeti.heatKernel v x • (heatFrullaniIntegrand (φ : E → ℝ) x u : ℂ)))
                (fun v : ℝ ↦ u⁻¹ • ∫ ξ : E, R_Ξ ((t, v), ξ)) (Ioi 0) :=
              fun v (hv : 0 < v) ↦ by
                dsimp only
                rw [hkv_gu v hv, smul_comm (helmholtzHeatWeight t v) u⁻¹,
                  smul_comm (Real.Gamma t)⁻¹ u⁻¹, ← integral_smul, ← integral_smul]
                congr 1
                refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
                dsimp only [R_Ξ]; rw [smul_smul, smul_smul, mul_assoc]
            rw [← integral_smul, setIntegral_congr_fun measurableSet_Ioi hv_eq, integral_smul]
        rw [setIntegral_congr_fun measurableSet_Ioo hp_eq, integral_smul,
          ← integral_prod _ hRΞ_int.integral_prod_left, integral_integral_swap hRΞ_int,
          ← integral_smul]
      -- Substep 3c: Combine `hψ_val` and `hR_val` via `integral_helmholtz_laplace_cancel`.
      obtain ⟨f_R, hfR_int, hfR_int_eq, hfR_ae⟩ := hR_val
      let f_ψ : E → ℂ := fun ξ ↦
        (u⁻¹ * ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) * Real.exp (-(v * lam ξ))) • ψ_S ξ
      have hfψ_int : Integrable f_ψ volume := by
        refine (ψ_S.integrable.norm.const_mul 1).mono' ?_ (.of_forall fun ξ ↦ ?_)
        · let f_v : E → ℝ → ℝ := fun ξ v ↦
            if v ∈ Ioo (0 : ℝ) u then Real.exp (-(u - v)) * Real.exp (-(v * lam ξ)) else 0
          have hm_v : Measurable (Function.uncurry f_v) := by
            change Measurable fun q : E × ℝ ↦
              if q.2 ∈ Ioo (0 : ℝ) u then Real.exp (-(u - q.2)) * Real.exp (-(q.2 * lam q.1))
              else 0
            exact Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
              (((measurable_const.sub measurable_snd).neg.exp).mul
                (((measurable_snd.mul (hlam_meas.comp measurable_fst)).neg.exp)))
              measurable_const
          have hsm : StronglyMeasurable fun ξ : E ↦
              ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) * Real.exp (-(v * lam ξ)) := by
            have h1 : StronglyMeasurable fun ξ : E ↦ ∫ v : ℝ, f_v ξ v :=
              hm_v.stronglyMeasurable.integral_prod_right
            have heq_f : (fun ξ : E ↦
                ∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) * Real.exp (-(v * lam ξ))) =
                fun ξ : E ↦ ∫ v : ℝ, f_v ξ v := by
              ext ξ; dsimp only [f_v]; rw [← integral_indicator measurableSet_Ioo]
              exact integral_congr_ae (.of_forall fun v ↦ by
                by_cases hv : v ∈ Ioo (0 : ℝ) u <;> simp [hv])
            rwa [heq_f]
          exact ((measurable_const.mul hsm.measurable).aestronglyMeasurable).smul
            ψ_S.continuous.aestronglyMeasurable
        · dsimp only [f_ψ]
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu), one_mul]
          have hcont_v : Continuous fun v : ℝ ↦
              Real.exp (-(u - v)) * Real.exp (-(v * lam ξ)) := by fun_prop
          have hbd_v : |∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) * Real.exp (-(v * lam ξ))| ≤ u :=
            calc |∫ v in Ioo (0 : ℝ) u, Real.exp (-(u - v)) * Real.exp (-(v * lam ξ))|
                ≤ ∫ v in Ioo (0 : ℝ) u, |Real.exp (-(u - v)) * Real.exp (-(v * lam ξ))| :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ _ in Ioo (0 : ℝ) u, (1 : ℝ) := by
                  refine setIntegral_mono_on
                    (hcont_v.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).abs
                    (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun v hv ↦ ?_
                  rw [abs_of_pos (by positivity)]
                  have h1 : Real.exp (-(u - v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.2])
                  have h2 : Real.exp (-(v * lam ξ)) ≤ 1 := Real.exp_le_one_iff.mpr
                    (by nlinarith [hv.1, show 0 ≤ lam ξ by dsimp [lam]; positivity])
                  exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
              _ = u := by simp [Measure.real, ENNReal.toReal_ofReal hu.le]
          exact mul_le_of_le_one_left (norm_nonneg _)
            ((mul_le_mul_of_nonneg_left hbd_v (inv_pos.mpr hu).le).trans_eq
              (inv_mul_cancel₀ hu.ne'))
      have hsplit_Φ : (fun x : E ↦ heatFrullaniIntegrand (φ : E → ℝ) x u • Φ x) =
          fun x ↦ heatFrullaniIntegrand (φ : E → ℝ) x u • helmholtzRadialProfile d ‖x‖ +
            heatFrullaniIntegrand (φ : E → ℝ) x u • (chenVeronRemainder x : ℂ) :=
        funext fun _ ↦ smul_add _ _ _
      rw [hsplit_Φ, integral_add hψ_gu_int hR_int, hψ_val, hfR_int_eq,
        show (∫ ξ : E, (u⁻¹ * ∫ v in Ioo (0 : ℝ) u,
          Real.exp (-(u - v)) * Real.exp (-(v * lam ξ))) • ψ_S ξ) = ∫ ξ : E, f_ψ ξ from rfl,
        ← integral_add hfψ_int hfR_int]
      refine integral_congr_ae ((hξ_ae.and hfR_ae).mono fun ξ ⟨hξ, hfR_ξ⟩ ↦ ?_)
      dsimp only [Pi.add_apply, f_ψ]
      rw [hfR_ξ, ← add_smul, ← mul_add, integral_helmholtz_laplace_cancel hu hξ.1 hξ.2]
      congr 1; ring
  -- Step 4: Integrate over `u ∈ Ioi 0` via Fubini on `Ioi 0 ×ˢ E` and apply `hφ0_eq`.
  let K_Ξ : ℝ × E → ℂ := fun p ↦
    ((Real.exp (-p.1) - Real.exp (-(p.1 * lam p.2))) / (p.1 * Real.log (lam p.2))) • ψ_S p.2
  have hKΞ_meas : AEStronglyMeasurable K_Ξ (μ_u.prod volume) :=
    (((measurable_fst.neg.exp.sub
      ((measurable_fst.mul (hlam_meas.comp measurable_snd)).neg.exp)).div
      (measurable_fst.mul (Real.measurable_log.comp
        (hlam_meas.comp measurable_snd)))).aestronglyMeasurable).smul
      ψ_S.continuous.aestronglyMeasurable.comp_snd
  have hKΞ_slice : ∀ {ξ : E}, 0 < lam ξ → lam ξ ≠ 1 →
      Integrable (fun u : ℝ ↦ K_Ξ (u, ξ)) μ_u ∧
        ∫ u : ℝ, ‖K_Ξ (u, ξ)‖ ∂μ_u = ‖ψ_S ξ‖ ∧
        ∫ u : ℝ, K_Ξ (u, ξ) ∂μ_u = ψ_S ξ := by
    intro ξ hξ0 hξ1
    have hlog_ne : Real.log (lam ξ) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hξ0 hξ1
    have hfrul := integral_frullani_exp_sub_exp_div hξ0
    have hfun : (fun u : ℝ ↦ K_Ξ (u, ξ)) = fun u ↦
        ((Real.log (lam ξ))⁻¹ * ((Real.exp (-u) - Real.exp (-(lam ξ * u))) / u)) • ψ_S ξ :=
      funext fun u ↦ by
        dsimp only [K_Ξ]; congr 1
        rw [mul_comm u (lam ξ)]; ring
    have hint_u : Integrable (fun u : ℝ ↦ K_Ξ (u, ξ)) μ_u := by
      rw [hfun]; exact (hfrul.1.const_mul _).smul_const (ψ_S ξ)
    have hval_s : ∫ u in Ioi (0 : ℝ),
        (Real.exp (-u) - Real.exp (-(u * lam ξ))) / (u * Real.log (lam ξ)) = 1 := by
      have heq : (fun u : ℝ ↦
          (Real.exp (-u) - Real.exp (-(u * lam ξ))) / (u * Real.log (lam ξ))) =
          fun u ↦ (Real.log (lam ξ))⁻¹ * ((Real.exp (-u) - Real.exp (-(lam ξ * u))) / u) :=
        funext fun u ↦ by
          rw [mul_comm u (lam ξ)]; ring
      rw [heq, integral_const_mul, hfrul.2, inv_mul_cancel₀ hlog_ne]
    refine ⟨hint_u, ?_, ?_⟩
    · have hn_eq : EqOn (fun u : ℝ ↦ ‖K_Ξ (u, ξ)‖)
          (fun u ↦ ((Real.exp (-u) - Real.exp (-(u * lam ξ))) / (u * Real.log (lam ξ))) *
            ‖ψ_S ξ‖) (Ioi 0) := fun u (hu : 0 < u) ↦ by
        dsimp only [K_Ξ]
        rw [norm_smul, Real.norm_of_nonneg (frullani_log_kernel_nonneg hu hξ0 hξ1)]
      rw [setIntegral_congr_fun measurableSet_Ioi hn_eq, integral_mul_const, hval_s, one_mul]
    · dsimp only [K_Ξ]
      rw [integral_smul_const, hval_s, one_smul]
  have hKΞ_int : Integrable K_Ξ (μ_u.prod volume) := by
    rw [integrable_prod_iff' hKΞ_meas]
    refine ⟨hξ_ae.mono fun ξ hξ ↦ (hKΞ_slice hξ.1 hξ.2).1, ?_⟩
    refine ψ_S.integrable.norm.mono' hKΞ_meas.prod_swap.norm.integral_prod_right'
      (hξ_ae.mono fun ξ hξ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), (hKΞ_slice hξ.1 hξ.2).2.1]
  rw [hswap_global, setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ hu_pair u hu),
    integral_integral_swap hKΞ_int,
    integral_congr_ae (hξ_ae.mono fun ξ hξ ↦ (hKΞ_slice hξ.1 hξ.2).2.2), hφ0_eq]

end DistributionalInversion

end Distribution

end
