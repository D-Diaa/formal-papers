module

public import PaperLib.Analysis.PDE.FractionalDiffusionWave.Transposition
public import PaperLib.Analysis.PDE.DirichletEigenbasis
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Spectral Mittag-Leffler Witnesses and Non-Uniqueness for Fractional Adjoint PDEs

Constructs explicit nonzero spacetime solutions of the backward Riemann--Liouville fractional
adjoint diffusion-wave problem using Mittag--Leffler functions $E_{3/2, 3/2}$ and $E_{3/2, 2}$
paired with spatial Dirichlet eigenmodes, and establishes a boundary-condition sharpness witness.

## Main declarations

* `PDE.unitBall_nonzero_isFractionalAdjointSolution`: nonzero Mittag--Leffler adjoint solution on
  the planar unit disk $B(0, 1) \subset \mathbb{R}^2$ using the principal Dirichlet eigenmode.
* `PDE.oneDim_sin_isFractionalAdjointSolution_pos`: explicit one-dimensional $\sin$ Mittag--Leffler
  adjoint witness on $(0, \pi)$ with strictly positive boundary observation energy.
* `PDE.fractionalAdjoint_not_unique_without_dirichlet`: spatially constant nonzero witness
  satisfying all interior, fractional, terminal, and homogeneous Neumann conditions on any smooth
  connected domain $\Omega \subset \mathbb{R}^N$ ($N \ge 1$) while failing the Dirichlet condition.

All results are proved strictly under standard Lean axioms.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Real

namespace PDE

/-! ### Temporal Mittag-Leffler Helpers -/

private def posHalfPow (s : ℝ) : ℝ := s * Real.sqrt s

private lemma posHalfPow_eq_rpow {s : ℝ} (hs : 0 ≤ s) :
    posHalfPow s = s ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simp [posHalfPow]
  · rw [posHalfPow, Real.sqrt_eq_rpow]
    conv_lhs => lhs; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hpos]
    norm_num

private lemma hasDerivAt_posHalfPow (s : ℝ) :
    HasDerivAt posHalfPow ((3 / 2 : ℝ) * Real.sqrt s) s := by
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · have hz : (3 / 2 : ℝ) * Real.sqrt s = 0 := by simp [Real.sqrt_eq_zero_of_nonpos hlt.le]
    rw [hz]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy
    simp [posHalfPow, Real.sqrt_eq_zero_of_nonpos hy.le]
  · simp only [Real.sqrt_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (posHalfPow (0 + t) - posHalfPow 0)) =ᶠ[𝓝[≠] 0]
        Real.sqrt := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_compl_singleton_iff] at ht
      simp only [zero_add, posHalfPow, Real.sqrt_zero, mul_zero, sub_zero, smul_eq_mul]
      rw [inv_mul_cancel_left₀ ht]
    have h0 := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    rw [Real.sqrt_zero] at h0
    exact h0.congr' hev.symm
  · refine ((hasDerivAt_id s).mul (Real.hasDerivAt_sqrt hgt.ne')).congr_deriv ?_
    have hsq : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hgt.le
    have hne : Real.sqrt s ≠ 0 := Real.sqrt_ne_zero'.mpr hgt
    rw [one_div]
    calc 1 * Real.sqrt s + s * (2 * Real.sqrt s)⁻¹
        = 1 * Real.sqrt s + (Real.sqrt s * Real.sqrt s) * (2 * Real.sqrt s)⁻¹ := by rw [hsq]
      _ = (3 / 2 : ℝ) * Real.sqrt s := by field_simp [hne]; ring

private lemma contDiff_one_posHalfPow : ContDiff ℝ 1 posHalfPow := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_posHalfPow s).differentiableAt, ?_⟩
  have hderiv : deriv posHalfPow = fun s ↦ (3 / 2 : ℝ) * Real.sqrt s :=
    funext fun s ↦ (hasDerivAt_posHalfPow s).deriv
  rw [hderiv]
  exact continuous_const.mul Real.continuous_sqrt

private lemma contDiffAt_two_posHalfPow {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ 2 posHalfPow s := by
  have hev : posHalfPow =ᶠ[𝓝 s] fun y : ℝ ↦ y ^ (3 / 2 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact posHalfPow_eq_rpow hy.le
  exact (Real.contDiffAt_rpow_const (n := 2) (Or.inl hs.ne')).congr_of_eventuallyEq hev

private def mlTemporalW (lam t : ℝ) : ℝ :=
  Real.sqrt (1 - t) * Real.mittagLeffler (3 / 2) (3 / 2) (-lam * posHalfPow (1 - t))

private def mlTemporalPhi (lam t : ℝ) : ℝ :=
  (1 - t) * Real.mittagLeffler (3 / 2) 2 (-lam * posHalfPow (1 - t))

private lemma continuous_mlTemporalW (lam : ℝ) : Continuous (mlTemporalW lam) := by
  refine (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).mul ?_
  exact (Real.contDiff_mittagLeffler (by norm_num) (3 / 2)).continuous.comp
    (continuous_const.mul (contDiff_one_posHalfPow.continuous.comp
      (continuous_const.sub continuous_id)))

private lemma contDiff_one_mlTemporalPhi (lam : ℝ) : ContDiff ℝ 1 (mlTemporalPhi lam) := by
  refine (contDiff_const.sub contDiff_id).mul ?_
  exact ((Real.contDiff_mittagLeffler (by norm_num) 2).of_le (by simp)).comp
    (contDiff_const.mul (contDiff_one_posHalfPow.comp (contDiff_const.sub contDiff_id)))

private lemma contDiffAt_two_mlTemporalPhi (lam : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (mlTemporalPhi lam) t := by
  have harg : ContDiffAt ℝ 2 (fun s : ℝ ↦ -lam * posHalfPow (1 - s)) t :=
    contDiffAt_const.mul ((contDiffAt_two_posHalfPow (sub_pos.mpr ht.2)).comp t
      (contDiffAt_const.sub contDiffAt_id))
  exact (contDiffAt_const.sub contDiffAt_id).mul
    (((Real.contDiff_mittagLeffler (by norm_num) 2).of_le (by simp)).contDiffAt.comp t harg)

private lemma hasDerivAt_mlTemporalPhi_of_lt_one (lam : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (mlTemporalPhi lam)
      (-Real.mittagLeffler (3 / 2) 1 (-lam * posHalfPow (1 - t))) t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have hpr := Real.hasDerivAt_rpow_mul_prabhakar (by norm_num : (0 : ℝ) < 3 / 2) 2 1 (-lam) h1t
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
    Real.rpow_one, Real.rpow_zero, one_mul, Real.prabhakar_one_gamma] at hpr
  have hpr' := hpr.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds h1t] with y hy
    rw [posHalfPow_eq_rpow hy.le] :
      (fun y : ℝ ↦ y * Real.mittagLeffler (3 / 2) 2 (-lam * y ^ (3 / 2 : ℝ))) =ᶠ[𝓝 (1 - t)]
        fun y : ℝ ↦ y * Real.mittagLeffler (3 / 2) 2 (-lam * posHalfPow y)).symm
  rw [← posHalfPow_eq_rpow h1t.le] at hpr'
  refine (hpr'.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).congr_deriv ?_
  ring

private lemma deriv_mlTemporalPhi_one (lam : ℝ) : deriv (mlTemporalPhi lam) 1 = -1 := by
  let g : ℝ → ℝ := fun t ↦ -Real.mittagLeffler (3 / 2) 1 (-lam * posHalfPow (1 - t))
  have hcont1 : Continuous (deriv (mlTemporalPhi lam)) :=
    (contDiff_one_mlTemporalPhi lam).continuous_deriv (by simp)
  have hcont2 : Continuous g :=
    ((Real.contDiff_mittagLeffler (by norm_num) 1).continuous.comp
      (continuous_const.mul (contDiff_one_posHalfPow.continuous.comp
        (continuous_const.sub continuous_id)))).neg
  have hev : deriv (mlTemporalPhi lam) =ᶠ[𝓝[<] (1 : ℝ)] g :=
    eventually_nhdsWithin_of_forall fun t ht ↦ (hasDerivAt_mlTemporalPhi_of_lt_one lam ht).deriv
  have hval : deriv (mlTemporalPhi lam) 1 = g 1 :=
    tendsto_nhds_unique (hcont1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  rw [hval]
  simp [g, posHalfPow, Real.mittagLeffler_zero]

private lemma iteratedDeriv_two_mlTemporalPhi (lam : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (mlTemporalPhi lam) t = -lam * mlTemporalW lam t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hev : deriv (mlTemporalPhi lam) =ᶠ[𝓝 t]
      fun r : ℝ ↦ -Real.mittagLefflerOne (3 / 2) (-lam * (1 - r) ^ (3 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    rw [(hasDerivAt_mlTemporalPhi_of_lt_one lam hr.2).deriv,
      posHalfPow_eq_rpow (sub_nonneg.mpr hr.2.le), Real.mittagLefflerOne_def]
  have hml := Real.hasDerivAt_mittagLefflerOne_mul_rpow (by norm_num : (0 : ℝ) < 3 / 2) (-lam) h1t
  have hcomp : HasDerivAt
      (fun r : ℝ ↦ -Real.mittagLefflerOne (3 / 2) (-lam * (1 - r) ^ (3 / 2 : ℝ)))
      (-lam * mlTemporalW lam t) t := by
    refine (hml.comp t ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).neg.congr_deriv ?_
    have hsq : (1 - t) ^ ((3 / 2 : ℝ) - 1) = Real.sqrt (1 - t) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [hsq, ← posHalfPow_eq_rpow h1t.le]
    dsimp only [mlTemporalW]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hcomp.congr_of_eventuallyEq hev).deriv]

private lemma riemannLiouvilleIntegralRight_mlTemporalW {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    MeasureTheory.riemannLiouvilleIntegralRight (1 / 2) 1 (mlTemporalW lam) t =
      mlTemporalPhi lam t := by
  rw [MeasureTheory.riemannLiouvilleIntegralRight_def]
  let f : ℕ → ℝ → ℝ := fun n s ↦
    ((-lam) ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) *
      (((s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
        (1 - s) ^ ((3 / 2 : ℝ) * n + 1 / 2))
  have hsum_s : ∀ s ∈ Ioo t (1 : ℝ),
      ((s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) • mlTemporalW lam s = ∑' n : ℕ, f n s := by
    intro s hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hml := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 2) (3 / 2)
      (-lam * (1 - s) ^ (3 / 2 : ℝ))
    have hterm : ∀ n : ℕ,
        (((s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * Real.sqrt (1 - s)) *
          ((-lam * (1 - s) ^ (3 / 2 : ℝ)) ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) =
        f n s := by
      intro n
      have hrp : Real.sqrt (1 - s) * ((1 - s) ^ (3 / 2 : ℝ)) ^ n =
          (1 - s) ^ ((3 / 2 : ℝ) * n + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1s.le, ← Real.rpow_add h1s]
        ring_nf
      dsimp only [f]
      rw [mul_pow, ← hrp]
      ring
    have hts := (hml.mul_left
      (((s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * Real.sqrt (1 - s))).tsum_eq
    dsimp only [mlTemporalW]
    rw [posHalfPow_eq_rpow h1s.le, smul_eq_mul, ← mul_assoc, ← hts]
    exact tsum_congr hterm
  rw [setIntegral_congr_fun measurableSet_Ioo hsum_s]
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioo t 1)) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hp2 : (0 : ℝ) ≤ (3 / 2 : ℝ) * n + 1 / 2 := by positivity
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact ((continuous_id.sub continuous_const).continuousOn.rpow_const (s := Ioo t 1)
        fun s hs ↦ Or.inl (sub_ne_zero.mpr hs.1.ne')).div_const _
    · exact (continuous_const.sub continuous_id).continuousOn.rpow_const (s := Ioo t 1)
        fun _ _ ↦ Or.inr hp2
  have hker_int : IntegrableOn
      (fun s : ℝ ↦ (s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) (Ioo t 1) := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1)) volume 0 (1 - t) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (s - t) ^ ((1 / 2 : ℝ) - 1)) volume t 1 := by
      simpa [sub_self] using h0.comp_sub_right t
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).mp h1).div_const _
  have hsum_norm : Summable (fun n : ℕ ↦ lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) :=
    (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 2) (3 / 2) lam).summable
  have hf_lint : (∑' n : ℕ, ∫⁻ s in Ioo t 1, ‖f n s‖ₑ) ≠ ⊤ := by
    let C : ℝ≥0∞ := ∫⁻ s in Ioo t 1, ‖(s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)‖ₑ
    have hC : C < ⊤ := hker_int.2
    have hle : ∀ n : ℕ, (∫⁻ s in Ioo t 1, ‖f n s‖ₑ) ≤
        ENNReal.ofReal (lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) * C := by
      intro n
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have h1s_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
      have hrp_le : (1 - s) ^ ((3 / 2 : ℝ) * n + 1 / 2) ≤ 1 :=
        Real.rpow_le_one h1s_nn (by linarith [ht.1, hs.1]) (by positivity)
      have hst_nn : 0 ≤ (s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2) :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.1.le) _)
          (Real.Gamma_pos_of_pos (by norm_num)).le
      have hG_nn : 0 ≤ Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2) :=
        (Real.Gamma_pos_of_pos (by positivity)).le
      have hc_nn : 0 ≤ lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2) :=
        div_nonneg (pow_nonneg hlam.le _) hG_nn
      have hnorm_le : ‖f n s‖ ≤ (lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) *
          ‖(s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)‖ := by
        dsimp only [f]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg,
          abs_of_pos hlam, abs_of_nonneg hG_nn, abs_of_nonneg hst_nn,
          abs_of_nonneg (Real.rpow_nonneg h1s_nn _)]
        simpa using (by gcongr : (lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) *
          (((s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) *
            (1 - s) ^ ((3 / 2 : ℝ) * n + 1 / 2)) ≤
          (lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) *
            (((s - t) ^ ((1 / 2 : ℝ) - 1) / Real.Gamma (1 / 2)) * 1))
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc_nn]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    have hsum_enn : (∑' n : ℕ,
        ENNReal.ofReal (lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2))) < ⊤ := by
      change (∑' n : ℕ,
        ((lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)).toNNReal : ℝ≥0∞)) < ⊤
      exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr hsum_norm.toNNReal).lt_top
    have htot : (∑' n : ℕ, ∫⁻ s in Ioo t 1, ‖f n s‖ₑ) ≤
        (∑' n : ℕ, ENNReal.ofReal (lam ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2))) * C := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hle
    exact (htot.trans_lt (ENNReal.mul_lt_top hsum_enn hC)).ne
  rw [MeasureTheory.integral_tsum hf_meas hf_lint]
  have hterm_int : ∀ n : ℕ, (∫ s in Ioo t 1, f n s) =
      (1 - t) * ((-lam * (1 - t) ^ (3 / 2 : ℝ)) ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 2)) := by
    intro n
    have hpull : (∫ s in Ioo t 1, f n s) =
        ((-lam) ^ n / Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2)) *
          MeasureTheory.riemannLiouvilleIntegralRight (1 / 2) 1
            (fun s ↦ (1 - s) ^ ((3 / 2 : ℝ) * n + 1 / 2)) t := by
      rw [MeasureTheory.riemannLiouvilleIntegralRight_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp [f, smul_eq_mul]
    have hgt_neg1 : (-1 : ℝ) < (3 / 2 : ℝ) * n + 1 / 2 := by
      linarith [show (0 : ℝ) ≤ (3 / 2 : ℝ) * n + 1 / 2 by positivity]
    rw [hpull, MeasureTheory.riemannLiouvilleIntegralRight_sub_rpow
      (by norm_num : (0 : ℝ) < 1 / 2) hgt_neg1 ht.2]
    have hG_ne : Real.Gamma ((3 / 2 : ℝ) * n + 3 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    have hrp_split : (1 - t) ^ ((1 / 2 : ℝ) + ((3 / 2 : ℝ) * n + 1 / 2)) =
        (1 - t) * ((1 - t) ^ (3 / 2 : ℝ)) ^ n := by
      rw [show (1 / 2 : ℝ) + ((3 / 2 : ℝ) * n + 1 / 2) = 1 + (3 / 2 : ℝ) * n by ring,
        Real.rpow_add (sub_pos.mpr ht.2), Real.rpow_one, Real.rpow_mul h1t_nn, Real.rpow_natCast]
    rw [show (3 / 2 : ℝ) * n + 1 / 2 + 1 = (3 / 2 : ℝ) * n + 3 / 2 by ring,
      show (1 / 2 : ℝ) + ((3 / 2 : ℝ) * n + 1 / 2) + 1 = (3 / 2 : ℝ) * n + 2 by ring,
      hrp_split, mul_pow]
    field_simp [hG_ne]
  simp_rw [hterm_int]
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hml2 := (Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 2) 2
    (-lam * (1 - t) ^ (3 / 2 : ℝ))).mul_left (1 - t)
  rw [hml2.tsum_eq]
  dsimp only [mlTemporalPhi]
  rw [posHalfPow_eq_rpow h1t_nn]

private lemma exists_mlTemporal_ne_zero (lam : ℝ) :
    ∃ t₀ ∈ Ioo (0 : ℝ) 1, mlTemporalW lam t₀ ≠ 0 ∧ mlTemporalPhi lam t₀ ≠ 0 := by
  let g₁ : ℝ → ℝ := fun t ↦ Real.mittagLeffler (3 / 2) (3 / 2) (-lam * posHalfPow (1 - t))
  let g₂ : ℝ → ℝ := fun t ↦ Real.mittagLeffler (3 / 2) 2 (-lam * posHalfPow (1 - t))
  have hg₁_cont : ContinuousAt g₁ 1 :=
    ((Real.contDiff_mittagLeffler (by norm_num) (3 / 2)).continuous.comp
      (continuous_const.mul (contDiff_one_posHalfPow.continuous.comp
        (continuous_const.sub continuous_id)))).continuousAt
  have hg₂_cont : ContinuousAt g₂ 1 :=
    ((Real.contDiff_mittagLeffler (by norm_num) 2).continuous.comp
      (continuous_const.mul (contDiff_one_posHalfPow.continuous.comp
        (continuous_const.sub continuous_id)))).continuousAt
  have hg₁_pos : 0 < g₁ 1 := by
    simpa [g₁, posHalfPow, Real.mittagLeffler_zero] using
      inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2))
  have hg₂_pos : 0 < g₂ 1 := by
    simp [g₂, posHalfPow, Real.mittagLeffler_zero]
  have hev1 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < g₁ t := hg₁_cont.eventually (lt_mem_nhds hg₁_pos)
  have hev2 : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < g₂ t := hg₂_cont.eventually (lt_mem_nhds hg₂_pos)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hev1.and hev2)
  let t₀ : ℝ := 1 - min (δ / 2) (1 / 2)
  have hm2 : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [min_le_right (δ / 2) (1 / 2)], by linarith⟩
  have ht₀_dist : dist t₀ 1 < δ := by
    rw [Real.dist_eq, show t₀ - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg, abs_of_pos hm2]
    linarith [min_le_left (δ / 2) (1 / 2)]
  obtain ⟨h1, h2⟩ := hball ht₀_dist
  have h1t₀ : 0 < 1 - t₀ := sub_pos.mpr ht₀_mem.2
  exact ⟨t₀, ht₀_mem, mul_ne_zero (Real.sqrt_ne_zero'.mpr h1t₀) h1.ne',
    mul_ne_zero h1t₀.ne' h2.ne'⟩

private lemma separable_isFractionalAdjointSolution {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {lam : ℝ} (hlam : 0 < lam)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_lap : ∀ x ∈ Ω, Laplacian.laplacian ψ x = -lam * ψ x)
    (hψ_bc : ∀ x ∈ frontier Ω, ψ x = 0) (hψ_ne : ψ ≠ 0) :
    let w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ mlTemporalW lam t * ψ x
    let φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t x ↦ mlTemporalPhi lam t * ψ x
    w ≠ 0 ∧ φ ≠ 0 ∧ -ψ ≠ 0 ∧ IsFractionalAdjointSolution (3 / 2) 1 Ω w φ 0 (-ψ) := by
  intro w φ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, ψ x₀ ≠ 0 := Function.ne_iff.mp hψ_ne
  obtain ⟨t₀, _, hwT₀, hφT₀⟩ := exists_mlTemporal_ne_zero lam
  refine ⟨fun h0 ↦ (mul_eq_zero.mp (congrFun (congrFun h0 t₀) x₀)).elim hwT₀ hx₀,
    fun h0 ↦ (mul_eq_zero.mp (congrFun (congrFun h0 t₀) x₀)).elim hφT₀ hx₀,
    fun h0 ↦ hψ_ne (neg_eq_zero.mp h0), ?_⟩
  rw [isFractionalAdjointSolution_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact ((continuous_mlTemporalW lam).mul
      continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · intro x _
    refine ⟨fun t _ ↦ ((contDiff_one_mlTemporalPhi lam).mul contDiff_const).contDiffAt,
      fun t ht ↦ (contDiffAt_two_mlTemporalPhi lam ht).mul contDiffAt_const, ?_⟩
    have heq : EqOn (iteratedDeriv 2 (fun r ↦ φ r x))
        (fun s ↦ -lam * mlTemporalW lam s * ψ x) (Ioo 0 1) := by
      intro s hs
      have hfun : (fun r ↦ φ r x) = (fun r ↦ ψ x * mlTemporalPhi lam r) :=
        funext fun r ↦ mul_comm _ _
      rw [hfun, iteratedDeriv_const_mul (ψ x) (contDiffAt_two_mlTemporalPhi lam hs),
        iteratedDeriv_two_mlTemporalPhi lam hs]
      ring
    have hint_c : IntegrableOn (fun s ↦ -lam * mlTemporalW lam s * ψ x) (Ioo 0 1) :=
      ((continuous_const.mul (continuous_mlTemporalW lam)).mul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact hint_c.congr_fun heq.symm measurableSet_Ioo
  · intro x _ t ht
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num]
    have hpull : MeasureTheory.riemannLiouvilleIntegralRight (1 / 2) 1 (fun s ↦ w s x) t =
        MeasureTheory.riemannLiouvilleIntegralRight (1 / 2) 1 (mlTemporalW lam) t * ψ x := by
      rw [MeasureTheory.riemannLiouvilleIntegralRight_def,
        MeasureTheory.riemannLiouvilleIntegralRight_def, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [w, smul_eq_mul]
      ring
    rw [hpull, riemannLiouvilleIntegralRight_mlTemporalW hlam ht]
  · intro t _
    exact hψ_cd.const_smul (mlTemporalW lam t)
  · intro t ht x hx
    have hfun : (fun r ↦ φ r x) = (fun r ↦ ψ x * mlTemporalPhi lam r) :=
      funext fun r ↦ mul_comm _ _
    rw [hfun, iteratedDeriv_const_mul (ψ x) (contDiffAt_two_mlTemporalPhi lam ht),
      iteratedDeriv_two_mlTemporalPhi lam ht]
    have hlap_smul : Laplacian.laplacian (fun y ↦ mlTemporalW lam t * ψ y) x =
        mlTemporalW lam t * Laplacian.laplacian ψ x := by
      have hmul := (contDiffAt_const (c := mlTemporalW lam t) (x := x)).laplacian_fun_mul
        (hψ_cd.contDiffAt (x := x))
      have hgrad_c : gradient (fun _ : EuclideanSpace ℝ (Fin N) ↦ mlTemporalW lam t) x = 0 :=
        gradient_const x (mlTemporalW lam t)
      have hlap_c : Laplacian.laplacian
          (fun _ : EuclideanSpace ℝ (Fin N) ↦ mlTemporalW lam t) x = 0 := by
        rw [TauCeti.laplacian_eq_traceL]
        simp
      rw [hgrad_c, hlap_c] at hmul
      simpa using hmul
    dsimp only [w]
    rw [hlap_smul, hψ_lap x hx]
    ring
  · intro t _ x hx
    simp [w, hψ_bc x hx]
  · intro x _
    refine ⟨by simp [φ, mlTemporalPhi], ?_⟩
    have hfun : (fun s ↦ φ s x) = (fun s ↦ ψ x * mlTemporalPhi lam s) :=
      funext fun s ↦ mul_comm _ _
    have hd1 : DifferentiableAt ℝ (mlTemporalPhi lam) 1 :=
      (contDiff_one_mlTemporalPhi lam).differentiable (by simp) 1
    rw [hfun, deriv_const_mul (ψ x) hd1, deriv_mlTemporalPhi_one lam]
    change ψ x * -1 = -ψ x
    ring

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- **Non-Vacuity Witness (Unit Ball Mittag--Leffler Solution)**: on the planar open unit ball
`B(0, 1) ⊂ ℝ²` with `α = 3 / 2` and `T = 1`, there exist explicit nonzero functions `(w, φ)`
constructed from the principal Dirichlet eigenfunction `D.eigfun 0` and `Real.mittagLeffler`
satisfying `IsFractionalAdjointSolution (3 / 2) 1 (Metric.ball 0 1) w φ 0 (-D.eigfun 0)`. -/
theorem unitBall_nonzero_isFractionalAdjointSolution :
    ∃ (D : DirichletEigenbasis (n := 2) le_rfl
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
        (TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one)
        (Metric.nonempty_ball.mpr zero_lt_one))
      (w φ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      w ≠ 0 ∧ φ ≠ 0 ∧ -D.eigfun 0 ≠ 0 ∧
      IsFractionalAdjointSolution (3 / 2) 1
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) w φ 0 (-D.eigfun 0) := by
  obtain ⟨D, _⟩ := exists_dirichletEigenbasis_unitBall (n := 2) le_rfl
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  have hψ_ne : D.eigfun 0 ≠ 0 := fun h0 ↦ by
    have hint := D.eigfun_inner_self 0
    rw [h0] at hint
    simp at hint
  obtain ⟨hw, hφ, hneg, hadj⟩ := separable_isFractionalAdjointSolution (Ω := B) D.eigval_zero_pos
    ((D.eigfun_contDiff 0).of_le (by simp))
    (fun x hx ↦ D.eigfun_laplacian 0 x (subset_closure hx))
    (fun x hx ↦ D.eigfun_dirichlet 0 x hx) hψ_ne
  exact ⟨D, _, _, hw, hφ, hneg, hadj⟩

private def oneDimEquiv : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single (0 : Fin 1) t
  left_inv x := by
    ext i
    fin_cases i
    simp
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (EuclideanSpace.proj (0 : Fin 1)).continuous
  continuous_invFun := by
    have h : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
        fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext t i
      fin_cases i
      simp
    rw [h]
    exact continuous_id.smul continuous_const

private lemma dirac_eq_hausdorffMeasure_zero_restrict {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (x : X) :
    (μHE[0] : Measure X).restrict {x} = Measure.dirac x := by
  ext s hs
  rw [Measure.euclideanHausdorffMeasure_zero, Measure.restrict_apply hs]
  by_cases hx : x ∈ s
  · have hinter : s ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hx)
    rw [hinter, Measure.hausdorffMeasure_zero_singleton, Measure.dirac_apply' x hs,
      indicator_of_mem hx, Pi.one_apply]
  · have hinter : s ∩ {x} = ∅ := inter_singleton_eq_empty.mpr hx
    rw [hinter, measure_empty, Measure.dirac_apply' x hs, indicator_of_notMem hx]

private lemma gradient_oneDim_comp {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) (EuclideanSpace.single (0 : Fin 1) t) =
      EuclideanSpace.single (0 : Fin 1) (deriv f t) := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hp : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      p (EuclideanSpace.single (0 : Fin 1) t) := p.hasFDerivAt
  have h1 : HasDerivAt f (deriv f t)
      ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (EuclideanSpace.single (0 : Fin 1) t)) := by
    simpa using hf.hasDerivAt
  have hcomp := h1.comp_hasFDerivAt (EuclideanSpace.single (0 : Fin 1) t) hp
  have hg : HasGradientAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0))
      (EuclideanSpace.single (0 : Fin 1) (deriv f t)) (EuclideanSpace.single (0 : Fin 1) t) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    simp [p, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  exact hg.gradient

/-- **One-Dimensional Sine Mittag--Leffler Adjoint Witness**: on `(0, π) ⊂ ℝ¹` with
defining function `ρ(x) = x₀(π - x₀)/π`, the explicit separable Mittag--Leffler functions
`w(t, x) = (1 - t)^{1/2} E_{3/2, 3/2}(-(1 - t)^{3/2}) sin(x₀)` and
`φ(t, x) = (1 - t) E_{3/2, 2}(-(1 - t)^{3/2}) sin(x₀)` solve the fractional adjoint problem
with terminal data `(0, -sin)` and strictly positive boundary observation energy. -/
theorem oneDim_sin_isFractionalAdjointSolution_pos :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < Real.pi}
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0 * (Real.pi - x 0) / Real.pi
    let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦
      Real.sqrt (1 - t) *
        Real.mittagLeffler (3 / 2) (3 / 2) (-(1 - t) * Real.sqrt (1 - t)) * Real.sin (x 0)
    let φ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t x ↦
      (1 - t) * Real.mittagLeffler (3 / 2) 2 (-(1 - t) * Real.sqrt (1 - t)) * Real.sin (x 0)
    w ≠ 0 ∧ φ ≠ 0 ∧ IsBoundaryPartition Ω (frontier Ω) ∅ ∧
      IsFractionalAdjointSolution (3 / 2) 1 Ω w φ 0 (fun x ↦ -Real.sin (x 0)) ∧
      0 < ∫ t in (0 : ℝ)..1, ∫ x in frontier Ω,
        (outwardNormalDeriv ρ (w t) x) ^ 2 ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  intro Ω ρ w φ
  let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
  let a₀ : EuclideanSpace ℝ (Fin 1) := oneDimEquiv.symm 0
  let b₀ : EuclideanSpace ℝ (Fin 1) := oneDimEquiv.symm Real.pi
  have hw_eq : w = fun t x ↦ mlTemporalW 1 t * ψ x := by
    ext t x
    simp only [w, mlTemporalW, posHalfPow, ψ]
    ring_nf
  have hφ_eq : φ = fun t x ↦ mlTemporalPhi 1 t * ψ x := by
    ext t x
    simp only [φ, mlTemporalPhi, posHalfPow, ψ]
    ring_nf
  have hfr : frontier Ω = {a₀, b₀} := by
    have hpre : Ω = oneDimEquiv.toHomeomorph ⁻¹' Ioo 0 Real.pi := rfl
    rw [hpre, ← oneDimEquiv.toHomeomorph.preimage_frontier, frontier_Ioo Real.pi_pos]
    ext x
    simp only [mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph, mem_insert_iff,
      mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (oneDimEquiv.symm_apply_eq.mpr h.symm).symm
      · exact Or.inr (oneDimEquiv.symm_apply_eq.mpr h.symm).symm
    · rintro (rfl | rfl)
      · exact Or.inl (oneDimEquiv.apply_symm_apply 0)
      · exact Or.inr (oneDimEquiv.apply_symm_apply Real.pi)
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (Real.contDiff_sin.comp (EuclideanSpace.proj (0 : Fin 1)).contDiff).of_le le_top
  have hψ_lap : ∀ x : EuclideanSpace ℝ (Fin 1), Laplacian.laplacian ψ x = -1 * ψ x := by
    intro x
    let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hp : ∀ z : EuclideanSpace ℝ (Fin 1),
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) p z :=
      fun z ↦ p.hasFDerivAt
    have hf1 : fderiv ℝ ψ = fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (y 0) • p := by
      ext y v
      have hd : HasFDerivAt ψ (Real.cos (y 0) • p) y := by
        refine ((Real.hasDerivAt_sin (y 0)).comp_hasFDerivAt y (hp y)).congr_fderiv ?_
        ext w
        simp [p, smul_eq_mul]
      rw [hd.fderiv]
    have hud : DifferentiableAt ℝ (fderiv ℝ ψ) x := by
      rw [hf1]
      exact (Real.differentiable_cos.comp p.differentiable).differentiableAt.smul_const p
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 1) ℝ) hud,
      Fin.sum_univ_one]
    let g₁ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun y ↦ fderiv ℝ ψ y (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    have hg₁_eq : g₁ = fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (y 0) := by
      ext y
      simp [g₁, hf1, p]
    have hg₁ : HasFDerivAt g₁ (-Real.sin (x 0) • p) x := by
      rw [hg₁_eq]
      refine ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x (hp x)).congr_fderiv ?_
      ext w
      simp [p, smul_eq_mul]
    change fderiv ℝ g₁ x (EuclideanSpace.basisFun (Fin 1) ℝ 0) = -1 * ψ x
    rw [hg₁.fderiv]
    simp [p, ψ]
  have hψ_bc : ∀ x ∈ frontier Ω, ψ x = 0 := by
    intro x hx
    rw [hfr, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · change Real.sin ((EuclideanSpace.single (0 : Fin 1) (0 : ℝ)) 0) = 0
      simp
    · change Real.sin ((EuclideanSpace.single (0 : Fin 1) Real.pi) 0) = 0
      simp
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hval := congrFun h0 (EuclideanSpace.single 0 (Real.pi / 2))
    simp [ψ] at hval
  obtain ⟨hw_ne, hφ_ne, _, hadj⟩ := separable_isFractionalAdjointSolution (Ω := Ω) zero_lt_one
    hψ_cd (fun x _ ↦ hψ_lap x) hψ_bc hψ_ne
  have hpart : IsBoundaryPartition Ω (frontier Ω) ∅ := by
    rw [isBoundaryPartition_iff]
    exact ⟨isClosed_frontier.measurableSet, MeasurableSet.empty, (union_empty _).symm,
      disjoint_empty _⟩
  refine ⟨hw_eq ▸ hw_ne, hφ_eq ▸ hφ_ne, hpart, ?_, ?_⟩
  · rw [hw_eq, hφ_eq]
    exact hadj
  · let r : ℝ → ℝ := fun s ↦ s * (Real.pi - s) / Real.pi
    have hr_deriv : ∀ s : ℝ, HasDerivAt r ((Real.pi - 2 * s) / Real.pi) s := fun s ↦ by
      refine (((hasDerivAt_id s).mul
        ((hasDerivAt_const s Real.pi).sub (hasDerivAt_id s))).div_const Real.pi).congr_deriv ?_
      simp
      ring
    have hgrad_ρ : ∀ s : ℝ, gradient ρ (EuclideanSpace.single (0 : Fin 1) s) =
        EuclideanSpace.single 0 ((Real.pi - 2 * s) / Real.pi) := fun s ↦ by
      rw [gradient_oneDim_comp (hr_deriv s).differentiableAt, (hr_deriv s).deriv]
    have hgrad_w : ∀ (t s : ℝ), gradient (w t) (EuclideanSpace.single (0 : Fin 1) s) =
        EuclideanSpace.single 0 (mlTemporalW 1 t * Real.cos s) := fun t s ↦ by
      let f : ℝ → ℝ := fun u ↦ mlTemporalW 1 t * Real.sin u
      have hf : HasDerivAt f (mlTemporalW 1 t * Real.cos s) s :=
        (Real.hasDerivAt_sin s).const_mul (mlTemporalW 1 t)
      have hw_fun : w t = fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0) := by rw [hw_eq]
      rw [hw_fun, gradient_oneDim_comp hf.differentiableAt, hf.deriv]
    have hsurf_eq : TauCeti.PDE.surfaceMeasure Ω = Measure.dirac a₀ + Measure.dirac b₀ := by
      have hdisj : Disjoint ({a₀} : Set (EuclideanSpace ℝ (Fin 1))) {b₀} :=
        disjoint_singleton.mpr fun h ↦ Real.pi_pos.ne (oneDimEquiv.symm.injective h)
      rw [TauCeti.PDE.surfaceMeasure_def, Nat.sub_self, hfr,
        show ({a₀, b₀} : Set (EuclideanSpace ℝ (Fin 1))) = {a₀} ∪ {b₀} from rfl,
        Measure.restrict_union hdisj (measurableSet_singleton _),
        dirac_eq_hausdorffMeasure_zero_restrict, dirac_eq_hausdorffMeasure_zero_restrict]
    have hinner : ∀ t : ℝ,
        (∫ x in frontier Ω, (outwardNormalDeriv ρ (w t) x) ^ 2
          ∂(TauCeti.PDE.surfaceMeasure Ω)) = 2 * (mlTemporalW 1 t) ^ 2 := by
      intro t
      have hrest : (TauCeti.PDE.surfaceMeasure Ω).restrict (frontier Ω) =
          Measure.dirac a₀ + Measure.dirac b₀ := by
        rw [TauCeti.PDE.surfaceMeasure_def,
          Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self,
          ← TauCeti.PDE.surfaceMeasure_def, hsurf_eq]
      rw [hrest,
        integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
        integral_dirac, integral_dirac]
      have ha_val : outwardNormalDeriv ρ (w t) a₀ = -mlTemporalW 1 t := by
        change outwardNormalDeriv ρ (w t) (EuclideanSpace.single 0 0) = -mlTemporalW 1 t
        rw [outwardNormalDeriv_eq_neg_inner_gradient, hgrad_w t 0, hgrad_ρ 0]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Real.pi_ne_zero]
      have hb_val : outwardNormalDeriv ρ (w t) b₀ = -mlTemporalW 1 t := by
        change outwardNormalDeriv ρ (w t) (EuclideanSpace.single 0 Real.pi) = -mlTemporalW 1 t
        rw [outwardNormalDeriv_eq_neg_inner_gradient, hgrad_w t Real.pi, hgrad_ρ Real.pi]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, PiLp.ofLp_single,
          star_trivial, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Pi.single_eq_same, Real.cos_pi, mul_neg, mul_one]
        field_simp [Real.pi_ne_zero]
        ring
      rw [ha_val, hb_val]
      ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    obtain ⟨t₀, ht₀_mem, hwT₀, _⟩ := exists_mlTemporal_ne_zero 1
    have hg_cont : Continuous (fun t : ℝ ↦ 2 * (mlTemporalW 1 t) ^ 2) :=
      continuous_const.mul ((continuous_mlTemporalW 1).pow 2)
    have hg_int : IntegrableOn (fun t : ℝ ↦ 2 * (mlTemporalW 1 t) ^ 2) (Ioo (0 : ℝ) 1) :=
      hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun t ↦ by positivity) hg_int]
    have hsupp_open : IsOpen
        (Function.support (fun t : ℝ ↦ 2 * (mlTemporalW 1 t) ^ 2) ∩ Ioo (0 : ℝ) 1) :=
      (hg_cont.isOpen_preimage ({0}ᶜ) isOpen_compl_singleton).inter isOpen_Ioo
    exact hsupp_open.measure_pos volume
      ⟨t₀, mul_ne_zero two_ne_zero (pow_ne_zero 2 hwT₀), ht₀_mem⟩

/-- **Sharpness Witness (Non-Uniqueness Without Homogeneous Dirichlet Data)**: on any smooth
connected domain `Ω ⊆ ℝ^N` (`N ≥ 1`), omitting the Dirichlet condition `w = 0` on `frontier Ω`
admits nonzero functions `w(t, x) = (1 - t)^{1/2} / Γ(3/2)` and `φ(t, x) = 1 - t` satisfying
all interior, fractional, regularity, terminal, and homogeneous Neumann conditions. -/
theorem fractionalAdjoint_not_unique_without_dirichlet {N : ℕ} (hN : 1 ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    (ρ : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∃ w φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      w ≠ 0 ∧ φ ≠ 0 ∧
      (∀ x ∈ closure Ω, IntegrableOn (fun s ↦ w s x) (Ioo 0 1)) ∧
      (∀ x ∈ closure Ω,
        (∀ t ∈ Icc 0 1, ContDiffAt ℝ 1 (fun s ↦ φ s x) t) ∧
        (∀ t ∈ Ioo 0 1, ContDiffAt ℝ 2 (fun s ↦ φ s x) t) ∧
        IntegrableOn (fun s ↦ iteratedDeriv 2 (fun r ↦ φ r x) s) (Ioo 0 1)) ∧
      (∀ x ∈ closure Ω,
        EqOn (MeasureTheory.riemannLiouvilleIntegralRight (2 - (3 / 2 : ℝ)) 1
          (fun s ↦ w s x)) (fun t ↦ φ t x) (Ioo 0 1)) ∧
      (∀ t ∈ Ioo 0 1, ContDiff ℝ 2 (w t)) ∧
      (∀ t ∈ Ioo 0 1, ∀ x ∈ Ω,
        iteratedDeriv 2 (fun s ↦ φ s x) t = Laplacian.laplacian (w t) x) ∧
      (∀ t ∈ Ioo 0 1, ∀ x ∈ frontier Ω, outwardNormalDeriv ρ (w t) x = 0) ∧
      (∀ x ∈ closure Ω, φ 1 x = 0 ∧ deriv (fun s ↦ φ s x) 1 = -1) ∧
      ¬ (∀ t ∈ Ioo 0 1, ∀ x ∈ frontier Ω, w t x = 0) := by
  let w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t _ ↦
    Real.sqrt (1 - t) / Real.Gamma (3 / 2)
  let φ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t _ ↦ 1 - t
  have hG_pos : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hd_sub : ∀ r : ℝ, deriv (fun s : ℝ ↦ 1 - s) r = -1 := fun r ↦ by simp
  have h2_zero : (fun s : ℝ ↦ iteratedDeriv 2 (fun r : ℝ ↦ 1 - r) s) = 0 := funext fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd_sub]
    simp
  refine ⟨w, φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrFun (congrFun h0 0) 0
    simp only [w, sub_zero, Real.sqrt_one, Pi.zero_apply, div_eq_zero_iff, one_ne_zero,
      false_or] at hval
    exact hG_pos.ne' hval
  · intro h0
    have hval := congrFun (congrFun h0 0) 0
    simp [φ] at hval
  · intro _ _
    exact ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).div_const
      _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · intro _ _
    have hφ_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (1 : ℝ) - s) := contDiff_const.sub contDiff_id
    refine ⟨fun t _ ↦ hφ_cd.contDiffAt.of_le (by simp),
      fun t _ ↦ hφ_cd.contDiffAt.of_le (by simp), ?_⟩
    rw [h2_zero]
    exact integrableOn_zero
  · intro _ _ t ht
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num]
    have hpull : MeasureTheory.riemannLiouvilleIntegralRight (1 / 2) 1
        (fun s ↦ Real.sqrt (1 - s) / Real.Gamma (3 / 2)) t =
        (Real.Gamma (3 / 2))⁻¹ *
          MeasureTheory.riemannLiouvilleIntegralRight (1 / 2) 1
            (fun s ↦ (1 - s) ^ (1 / 2 : ℝ)) t := by
      rw [MeasureTheory.riemannLiouvilleIntegralRight_def,
        MeasureTheory.riemannLiouvilleIntegralRight_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [Real.sqrt_eq_rpow, smul_eq_mul, smul_eq_mul]
      ring
    rw [hpull, MeasureTheory.riemannLiouvilleIntegralRight_sub_rpow
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1 / 2) ht.2]
    have hG2 : Real.Gamma ((1 / 2 : ℝ) + 1 / 2 + 1) = 1 := by
      rw [show (1 / 2 : ℝ) + 1 / 2 + 1 = 2 by norm_num]
      simp
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, hG2, div_one,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    field_simp [hG_pos.ne']
    rfl
  · intro t _
    exact contDiff_const
  · intro t _ x _
    have h2 : iteratedDeriv 2 (fun s : ℝ ↦ 1 - s) t = 0 := congrFun h2_zero t
    have hlap : Laplacian.laplacian (w t) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL]
      simp [w]
    exact h2.trans hlap.symm
  · intro t _ x _
    simp [outwardNormalDeriv_def, w]
  · intro _ _
    exact ⟨by simp [φ], hd_sub 1⟩
  · intro hbc
    obtain ⟨x, hx⟩ := frontier_nonempty_of_isSmoothConnectedDomain hN hΩ
    have h0 := hbc (1 / 2) (by norm_num) x hx
    simp only [w, div_eq_zero_iff] at h0
    rcases h0 with hsq | hG
    · have hpos : 0 < Real.sqrt (1 - (1 / 2 : ℝ)) := Real.sqrt_pos.mpr (by norm_num)
      exact hpos.ne' hsq
    · exact hG_pos.ne' hG

end PDE

end
