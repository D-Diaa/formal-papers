module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.BallSobolev
public import PaperLib.Analysis.PDE.NavierStokesRegularity.ZeroSliceEnergy

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Basic.Interpolation
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Test-Function, Mollifier, and Fixed-$(r, K)$ Vorticity Bounds on Zero-Component Cylinders

Establishes the analytic ingredients for passing to the limit in `sliceEnergyBound_of_zero_comp`:
scale-free bounds on the truncated test functions `vortG` and `vortPhi` (with $M = 2K$) and
pointwise convergence `vortG p (n + 1) y → vortGInf p y`, $L^2(Q_R)$ convergence and a.e.
subsequence extraction for the spatial slice mollifier `sliceConv`, ball
$H^1 \hookrightarrow L^{10/3}$ Sobolev interpolation (`ball_rpow_ten_div_three_le_of_contDiff`),
Hölder and Fatou-type integral estimates, and the fixed-$(r, K)$ vorticity estimate
`zeroSlice_vorticity_fixed_r_K`.

## Main results

- `vortG_sq_le_vortPhi_two_mul`, `vortPhi_le_rpow_add_one`, `rpow_le_vortGInf_sq_clean`:
  scale-free bounds for the truncated vorticity test functions.
- `tendsto_setIntegral_sq_sliceConv_sub`, `exists_subseq_tendsto_ae_of_tendsto_setIntegral_sq`:
  $L^2(Q_R)$ convergence and a.e. convergent subsequence extraction for `sliceConv`.
- `ball_rpow_ten_div_three_le_of_contDiff`, `holder_rpow_ten_div_three_mul`:
  $L^{10/3}$ ball Sobolev interpolation and Hölder estimates.
- `zeroSlice_vorticity_fixed_r_K`: fixed-$(r, K)$ vorticity estimate on zero-component cylinders.
- `add_rpow_five_div_three_le`: elementary $(a + b)^{5/3}$ power-sum inequality.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open PaperLib.Analysis.IncompressibleNavierStokesRegularity
open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient NNReal Real RealInnerProductSpace Topology

/-! ### 1. Clean scale-free test-function bounds (M = 2K) -/

@[simp] lemma vortGInf_zero (p : ℝ) : vortGInf p 0 = 0 := intervalIntegral.integral_same

lemma vortHWeight_le_two_mul {p : ℝ} (hp : 7 / 5 ≤ p) {K : ℝ} (hK : 0 < K) (y : ℝ) :
    vortHWeight p K y ≤ vortHWeight p (2 * K) y := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rwa [vortHWeight_even, vortHWeight_even] at h
  by_cases hy2K : y ≤ 2 * K
  · have heq : vortHWeight p (2 * K) y = vortHWeightInf p y :=
      vortHWeight_eq_inf_of_abs_le (by positivity) (by rwa [abs_of_nonneg hy])
    rw [heq]
    exact vortHWeight_le_inf hp K y
  · push Not at hy2K
    have hz : vortHWeight p K y = 0 :=
      vortHWeight_eq_zero_of_le_abs hK (by rw [abs_of_nonneg hy]; exact hy2K.le)
    rw [hz]
    exact vortHWeight_nonneg hp (2 * K) y

lemma vortG_sq_le_vortPhi_two_mul {p : ℝ} (hp : 7 / 5 ≤ p) {K : ℝ} (hK : 0 < K) (y : ℝ) :
    (vortG p K y) ^ 2 ≤ 4 * p ^ 2 * (vortPhi p (2 * K) y + 1) := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rwa [vortG_odd, neg_sq, vortPhi_even] at h
  have h2K : 0 < 2 * K := by positivity
  by_cases hy2K : y ≤ 2 * K
  · calc (vortG p K y) ^ 2 ≤ 4 * p ^ 2 * (y ^ 2 + 1) ^ (p / 2) := vortG_sq_le_rpow hp K y
      _ = 4 * p ^ 2 * (vortPhi p (2 * K) y + 1) := by
          rw [vortPhi_eq_rpow_of_abs_le h2K (by rwa [abs_of_nonneg hy])]; ring
  · push Not at hy2K
    have hG_const : vortG p K y = vortG p K (2 * K) := by
      have hc := (contDiff_vortHWeight p K).continuous.sqrt
      rw [vortG_def, vortG_def]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 * K))
        (hc.intervalIntegrable (2 * K) y)]
      have hz : ∫ t in (2 * K)..y, Real.sqrt (vortHWeight p K t) = 0 := by
        have hcon : ∫ t in (2 * K)..y, Real.sqrt (vortHWeight p K t) =
            ∫ _ in (2 * K)..y, (0 : ℝ) :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hy2K.le] at ht
            rw [vortHWeight_eq_zero_of_le_abs hK
              (by rw [abs_of_nonneg (by linarith [ht.1, hK])]; exact ht.1), Real.sqrt_zero]
        rw [hcon, intervalIntegral.integral_zero]
      rw [hz, add_zero]
    have hPhi_mono : vortPhi p (2 * K) (2 * K) ≤ vortPhi p (2 * K) y := by
      have hc := (contDiff_vortPsi p (2 * K)).continuous
      rw [vortPhi_def, vortPhi_def]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 * K))
        (hc.intervalIntegrable (2 * K) y)]
      have hnn : 0 ≤ ∫ t in (2 * K)..y, vortPsi p (2 * K) t :=
        intervalIntegral.integral_nonneg hy2K.le fun t ht ↦
          vortPsi_nonneg_of_nonneg hp (2 * K) (by linarith [ht.1])
      linarith
    calc (vortG p K y) ^ 2 = (vortG p K (2 * K)) ^ 2 := by rw [hG_const]
      _ ≤ 4 * p ^ 2 * ((2 * K) ^ 2 + 1) ^ (p / 2) := vortG_sq_le_rpow hp K (2 * K)
      _ = 4 * p ^ 2 * (vortPhi p (2 * K) (2 * K) + 1) := by
          rw [vortPhi_eq_rpow_of_abs_le h2K (by rw [abs_of_pos h2K])]; ring
      _ ≤ 4 * p ^ 2 * (vortPhi p (2 * K) y + 1) := by gcongr

lemma vortPhi_le_rpow_add_one {p : ℝ} (hp : 7 / 5 ≤ p) (M y : ℝ) :
    vortPhi p M y ≤ (y ^ 2 + 1) ^ (p / 2) := by
  linarith [vortPhi_le_rpow hp M y]

private lemma hasDerivAt_sq_add_one_rpow_quarter (p t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) ^ (p / 4))
      ((p / 2) * t * (t ^ 2 + 1) ^ ((p - 4) / 4)) t := by
  have hpos : t ^ 2 + 1 ≠ 0 := by positivity
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).add_const 1)
  have h3 := h2.rpow_const (p := p / 4) (Or.inl hpos)
  convert h3 using 1
  rw [show p / 4 - 1 = (p - 4) / 4 by ring]
  ring

private lemma vortGInf_odd' (p y : ℝ) : vortGInf p (-y) = -vortGInf p y := by
  rw [vortGInf_def, vortGInf_def]
  have hev : ∀ t, vortHWeightInf p (-t) = vortHWeightInf p t := fun t ↦ by
    simp [vortHWeightInf_def]
  calc ∫ t in (0 : ℝ)..(-y), Real.sqrt (vortHWeightInf p t)
      = ∫ t in (-0 : ℝ)..(-y), Real.sqrt (vortHWeightInf p t) := by rw [neg_zero]
    _ = -∫ t in (-y)..(-0 : ℝ), Real.sqrt (vortHWeightInf p t) :=
        intervalIntegral.integral_symm (-y) (-0)
    _ = -∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeightInf p (-t)) := by
        congr 1
        exact (intervalIntegral.integral_comp_neg (fun t ↦ Real.sqrt (vortHWeightInf p t))).symm
    _ = -∫ t in (0 : ℝ)..y, Real.sqrt (vortHWeightInf p t) := by
        simp only [hev]

lemma rpow_le_vortGInf_sq_clean {p : ℝ} (hp : 7 / 5 ≤ p) (y : ℝ) :
    (y ^ 2 + 1) ^ (p / 2) ≤ 2 * (vortGInf p y) ^ 2 + 2 := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rwa [neg_sq, vortGInf_odd', neg_sq] at h
  have hlow : ∀ t : ℝ, 0 ≤ t →
      (p / 2) * t * (t ^ 2 + 1) ^ ((p - 4) / 4) ≤ Real.sqrt (vortHWeightInf p t) := by
    intro t ht
    have hp1 : p / 4 ≤ p - 1 := by linarith
    have hquad : (p / 2 * t) ^ 2 ≤ p * ((p - 1) * t ^ 2 + 1) := by
      nlinarith [sq_nonneg t]
    have hpow_le : (p / 2 * t) ^ 2 * (t ^ 2 + 1) ^ ((p - 4) / 2) ≤ vortHWeightInf p t :=
      mul_le_mul_of_nonneg_right hquad (Real.rpow_nonneg (by positivity) _)
    have hsq_eq : Real.sqrt ((p / 2 * t) ^ 2 * (t ^ 2 + 1) ^ ((p - 4) / 2)) =
        (p / 2) * t * (t ^ 2 + 1) ^ ((p - 4) / 4) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (by linarith) ht),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ t ^ 2 + 1),
        show (p - 4) / 2 * (1 / 2 : ℝ) = (p - 4) / 4 by ring]
    exact hsq_eq ▸ Real.sqrt_le_sqrt hpow_le
  have hc_rhs : Continuous (fun t : ℝ ↦ (p / 2) * t * (t ^ 2 + 1) ^ ((p - 4) / 4)) :=
    (continuous_const.mul continuous_id).mul
      (Continuous.rpow_const (by fun_prop) fun t ↦ Or.inl (by positivity))
  have hc_inf : Continuous (fun t ↦ Real.sqrt (vortHWeightInf p t)) :=
    (contDiff_vortHWeightInf p).continuous.sqrt
  have hint_low : ∫ t in (0 : ℝ)..y, (p / 2) * t * (t ^ 2 + 1) ^ ((p - 4) / 4) =
      (y ^ 2 + 1) ^ (p / 4) - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_sq_add_one_rpow_quarter p t) (hc_rhs.intervalIntegrable 0 y)]
    simp
  have hle : (y ^ 2 + 1) ^ (p / 4) - 1 ≤ vortGInf p y := by
    rw [← hint_low]
    exact intervalIntegral.integral_mono_on hy (hc_rhs.intervalIntegrable 0 y)
      (hc_inf.intervalIntegrable 0 y) fun t ht ↦ hlow t ht.1
  have hG_nn : 0 ≤ vortGInf p y :=
    intervalIntegral.integral_nonneg hy fun _ _ ↦ Real.sqrt_nonneg _
  have hpos_le : (y ^ 2 + 1) ^ (p / 4) ≤ vortGInf p y + 1 := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hpos_le 2
  rw [← Real.rpow_natCast ((y ^ 2 + 1) ^ (p / 4)) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ y ^ 2 + 1),
    show p / 4 * ((2 : ℕ) : ℝ) = p / 2 by simp only [Nat.cast_ofNat]; ring] at hsq
  have h2 : (vortGInf p y + 1) ^ 2 ≤ 2 * (vortGInf p y) ^ 2 + 2 := by
    nlinarith [sq_nonneg (vortGInf p y - 1)]
  exact hsq.trans h2

lemma contDiff_vortG (p M : ℝ) : ContDiff ℝ 1 (vortG p M) := by
  have hder : deriv (vortG p M) = fun y ↦ Real.sqrt (vortHWeight p M y) :=
    funext fun y ↦ (hasDerivAt_vortG p M y).deriv
  rw [contDiff_one_iff_deriv]
  exact ⟨fun y ↦ (hasDerivAt_vortG p M y).differentiableAt,
    hder ▸ (contDiff_vortHWeight p M).continuous.sqrt⟩

lemma tendsto_vortG_nat (p y : ℝ) :
    Tendsto (fun n : ℕ ↦ vortG p (n + 1 : ℝ) y) atTop (𝓝 (vortGInf p y)) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |y|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : |y| ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  exact (vortG_eq_inf_of_abs_le (by positivity) h1).symm

/-! ### 2. $L^2(Q_R)$ convergence and a.e. subsequence for `sliceConv` -/

lemma tendsto_setIntegral_sq_sliceConv_sub {R : ℝ} (hR : 0 < R) (hR₃ : R < 3 / 4)
    {f : Spacetime3 → ℝ} (hf : MemLp f 2 (volume.restrict (parabolicCyl (0, 0) (3 / 4)))) :
    Tendsto (fun r : ℝ ↦ ∫ z in euclidBall 0 R ×ˢ Ioo (-R ^ 2) 0,
        |(if hr : 0 < r then
            sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z else 0) - f z| ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let B_R : Set Vec3 := euclidBall 0 R
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  let Q_R : Set Spacetime3 := B_R ×ˢ Ioo (-R ^ 2) 0
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hprod₃ : (volume : Measure Spacetime3).restrict Q₃ =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hprodR3 : (volume : Measure Spacetime3).restrict (B_R ×ˢ I₃) =
      (volume.restrict B_R).prod (volume.restrict I₃) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hB₃_m : MeasurableSet B₃ := (isOpen_euclidBall 0 (3 / 4)).measurableSet
  have hB_R_m : MeasurableSet B_R := (isOpen_euclidBall 0 R).measurableSet
  have hQ_R_sub : Q_R ⊆ B_R ×ˢ I₃ :=
    Set.prod_mono Subset.rfl (Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl)
  have hQ₃_sub : B_R ×ˢ I₃ ⊆ Q₃ := by
    rw [hQ₃_eq]
    refine Set.prod_mono ?_ Subset.rfl
    dsimp only [B_R, B₃]
    rw [euclidBall_def, euclidBall_def]
    exact ball_subset_ball hR₃.le
  have hf_sq :
      Integrable (fun z ↦ f z ^ 2) ((volume.restrict B₃).prod (volume.restrict I₃)) := by
    rw [← hprod₃]
    exact hf.integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hf_prod_m : AEStronglyMeasurable f ((volume.restrict B₃).prod (volume.restrict I₃)) :=
    hprod₃ ▸ hf.aestronglyMeasurable
  let f' : Spacetime3 → ℝ := hf_prod_m.mk f
  have hff' : f =ᵐ[(volume.restrict B₃).prod (volume.restrict I₃)] f' :=
    hf_prod_m.ae_eq_mk
  have hff'_sl :
      ∀ᵐ t ∂volume.restrict I₃, ∀ᵐ y ∂volume.restrict B₃, f (y, t) = f' (y, t) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := volume.restrict I₃) (ν := volume.restrict B₃)).quasiMeasurePreserving.ae hff')
  have hf_sl_int := ((integrable_prod_iff' hf_sq.aestronglyMeasurable).mp hf_sq).1
  have hf_sl_mem :
      ∀ᵐ t ∂volume.restrict I₃, MemLp (fun x ↦ f (x, t)) 2 (volume.restrict B₃) := by
    filter_upwards [hf_sl_int, hff'_sl] with t hst ht_ae
    have hm : AEStronglyMeasurable (fun x ↦ f (x, t)) (volume.restrict B₃) :=
      ((hf_prod_m.stronglyMeasurable_mk.comp_measurable
        (measurable_id.prodMk (measurable_const (a := t)))).aestronglyMeasurable :
        AEStronglyMeasurable (fun x ↦ f' (x, t)) (volume.restrict B₃)).congr
        (ht_ae.mono fun _ h ↦ h.symm)
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
    simpa [HasFiniteIntegral, Real.norm_eq_abs, eNorm_pow, Real.rpow_two] using
      hst.hasFiniteIntegral
  have hf_outer_int :
      Integrable (fun t ↦ 4 * ∫ x in B₃, f (x, t) ^ 2) (volume.restrict I₃) := by
    have h1 := ((integrable_prod_iff' hf_sq.aestronglyMeasurable).mp hf_sq).2
    refine (h1.congr (Eventually.of_forall fun t ↦ integral_congr_ae
      (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (sq_nonneg _)))).const_mul 4
  let phi (r : ℝ) : ContDiffBump (0 : Vec3) :=
    if hr : 0 < r then spatialBump hr else spatialBump zero_lt_one
  have hphi_rOut : Tendsto (fun r ↦ (phi r).rOut) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun r ↦ (phi r).rOut) =ᶠ[𝓝[>] 0] id := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      simp [phi, hr, spatialBump_rOut]
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' hev.symm
  let f_sl (t : ℝ) : Vec3 → ℝ := B₃.indicator fun x ↦ f (x, t)
  have hf_sl_whole (t : ℝ) (ht : MemLp (fun x ↦ f (x, t)) 2 (volume.restrict B₃)) :
      MemLp (f_sl t) 2 volume :=
    (memLp_indicator_iff_restrict hB₃_m.nullMeasurableSet).mpr ht
  have hconv_eq (r : ℝ) (hr : 0 < r) (t : ℝ) (x : Vec3) :
      sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t) =
        ((phi r).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_sl t) x := by
    have hphi_eq : spatialBump hr = phi r := by simp [phi, hr]
    rw [sliceConv_apply, spatialMollify_eq_convolution, hphi_eq]
  have hpt : ∀ᵐ t ∂volume.restrict I₃,
      Tendsto (fun r : ℝ ↦ ∫ x in B_R,
          |(if hr : 0 < r then
              sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t)
            else 0) - f (x, t)| ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hf_sl_mem] with t ht
    have hft_mem := hf_sl_whole t ht
    let G (r : ℝ) : Vec3 → ℝ :=
      (phi r).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_sl t - f_sl t
    have hconv_mem (r : ℝ) : MemLp
        ((phi r).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_sl t) 2 volume :=
      (Lp.memLp (TauCeti.normedBumpLp ENNReal.ofNat_ne_top (phi r) volume
        (hft_mem.toLp (f_sl t)))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (phi r) hft_mem)
    have hG_mem (r : ℝ) : MemLp (G r) 2 volume := (hconv_mem r).sub hft_mem
    have heLp : Tendsto (fun r ↦ eLpNorm (G r - 0) 2 volume) (𝓝[>] 0) (𝓝 0) := by
      refine (TauCeti.tendsto_eLpNorm_normed_convolution_sub
        (E := Vec3) (F := ℝ) (mu := volume) ENNReal.ofNat_ne_top hphi_rOut hft_mem).congr ?_
      intro r; simp [G]
    have hfull := MeasureTheory.tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub
      MemLp.zero hG_mem heLp
    have hfull0 : Tendsto (fun r ↦ ∫ x : Vec3, ‖G r x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hfull
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfull0
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg hB_R_m fun _ _ ↦ sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hcongr :
        ∫ x in B_R, |(if hr' : 0 < r then
            sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr') f (x, t)
          else 0) - f (x, t)| ^ 2 =
        ∫ x in B_R, ‖G r x‖ ^ 2 := by
      refine setIntegral_congr_fun hB_R_m fun x hx ↦ ?_
      have hx3 : x ∈ B₃ := by
        change x ∈ euclidBall 0 R at hx; change x ∈ euclidBall 0 (3 / 4)
        rw [euclidBall_def] at hx ⊢; exact ball_subset_ball hR₃.le hx
      simp only [hr, ↓reduceDIte, hconv_eq r hr t x, G, Pi.sub_apply, f_sl, hx3,
        indicator_of_mem, Real.norm_eq_abs]
    rw [hcongr]
    exact setIntegral_le_integral ((hG_mem r).integrable_sq.congr
      (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs, sq_abs]))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hB₃_sub_R : B_R ⊆ B₃ := by
    rw [show B_R = euclidBall 0 R from rfl, show B₃ = euclidBall 0 (3 / 4) from rfl,
      euclidBall_def, euclidBall_def]
    exact ball_subset_ball hR₃.le
  have hslice_le (r : ℝ) (hr : 0 < r) : ∀ᵐ t ∂volume.restrict I₃,
      IntegrableOn (fun x ↦
        |sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t) - f (x, t)| ^ 2)
        B_R volume ∧
      ∫ x in B_R,
        |sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t) - f (x, t)| ^ 2 ≤
        4 * ∫ x in B₃, f (x, t) ^ 2 := by
    filter_upwards [hf_sl_mem] with t ht
    have hft_mem := hf_sl_whole t ht
    have hconv_mem : MemLp
        ((phi r).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_sl t) 2 volume :=
      (Lp.memLp (TauCeti.normedBumpLp ENNReal.ofNat_ne_top (phi r) volume
        (hft_mem.toLp (f_sl t)))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (phi r) hft_mem)
    let G := ((phi r).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_sl t) - f_sl t
    have hG_mem : MemLp G 2 volume := hconv_mem.sub hft_mem
    have hG_sq : Integrable (fun x ↦ ‖G x‖ ^ 2) volume :=
      hG_mem.integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
    have hint_B_R : IntegrableOn (fun x ↦
        |sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t) - f (x, t)| ^ 2)
        B_R volume := by
      refine (hG_sq.integrableOn (s := B_R)).congr_fun ?_ hB_R_m
      intro x hx
      simp only [G, Pi.sub_apply, hconv_eq r hr t x, f_sl, hB₃_sub_R hx, indicator_of_mem,
        Real.norm_eq_abs]
    refine ⟨hint_B_R, ?_⟩
    have hnorm_G : ‖hG_mem.toLp G‖ ≤ 2 * ‖hft_mem.toLp (f_sl t)‖ := by
      have h_eq : hG_mem.toLp G = hconv_mem.toLp _ - hft_mem.toLp (f_sl t) := by
        ext1
        filter_upwards [hG_mem.coeFn_toLp, hconv_mem.coeFn_toLp, hft_mem.coeFn_toLp,
          Lp.coeFn_sub (hconv_mem.toLp _) (hft_mem.toLp (f_sl t))] with x h1 h2 h3 hsub
        simp only [G, Pi.sub_apply] at h1
        rw [h1, hsub, Pi.sub_apply, h2, h3]
      have htri : ‖hG_mem.toLp G‖ ≤ ‖hconv_mem.toLp _‖ + ‖hft_mem.toLp (f_sl t)‖ := by
        rw [h_eq]; exact norm_sub_le _ _
      have h1_le : ‖hconv_mem.toLp _‖ ≤ ‖hft_mem.toLp (f_sl t)‖ := by
        rw [Lp.norm_toLp, Lp.norm_toLp]
        exact ENNReal.toReal_mono hft_mem.eLpNorm_ne_top
          (TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (phi r) hft_mem)
      linarith
    have hsq_eq : ∫ x : Vec3, ‖G x‖ ^ 2 = ‖hG_mem.toLp G‖ ^ 2 :=
      (hG_mem.norm_toLp_sq).symm
    have hft_sq_eq : ∫ x : Vec3, ‖f_sl t x‖ ^ 2 = ‖hft_mem.toLp (f_sl t)‖ ^ 2 :=
      (hft_mem.norm_toLp_sq).symm
    have hft_int_B3 : ∫ x : Vec3, ‖f_sl t x‖ ^ 2 = ∫ x in B₃, f (x, t) ^ 2 := by
      have hsq_ind : (fun x : Vec3 ↦ ‖f_sl t x‖ ^ 2) =
          B₃.indicator (fun x ↦ f (x, t) ^ 2) := by
        ext x; by_cases hx : x ∈ B₃ <;> simp [f_sl, hx]
      rw [hsq_ind, integral_indicator hB₃_m]
    calc ∫ x in B_R,
          |sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t) - f (x, t)| ^ 2
        = ∫ x in B_R, ‖G x‖ ^ 2 := setIntegral_congr_fun hB_R_m fun x hx ↦ by
            simp only [G, Pi.sub_apply, hconv_eq r hr t x, f_sl, hB₃_sub_R hx, indicator_of_mem,
              Real.norm_eq_abs]
      _ ≤ ∫ x : Vec3, ‖G x‖ ^ 2 :=
          setIntegral_le_integral hG_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖hG_mem.toLp G‖ ^ 2 := hsq_eq
      _ ≤ (2 * ‖hft_mem.toLp (f_sl t)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_G 2
      _ = 4 * ∫ x in B₃, f (x, t) ^ 2 := by rw [mul_pow, ← hft_sq_eq, hft_int_B3]; ring
  have : IsFiniteMeasure (volume.restrict Q₃) :=
    ⟨by simp [Q₃, volume_parabolicCyl_lt_top]⟩
  have hB₃_fin : volume B₃ < ⊤ := by
    dsimp only [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B₃) := ⟨by simp [hB₃_fin]⟩
  have hI₃_fin : volume I₃ < ⊤ := measure_Ioo_lt_top
  have hint_prod (r : ℝ) (hr : 0 < r) :
      Integrable (fun z : Spacetime3 ↦
        |sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z - f z| ^ 2)
        ((volume.restrict B_R).prod (volume.restrict I₃)) := by
    have hm_sc := memLp_sliceConv_on_prod (R := R) Subset.rfl hr
      (hf.integrable one_le_two)
      (memLp_slice_integral_abs_of_memLp_two hB₃_fin hI₃_fin (hQ₃_eq ▸ hf))
    have hm_f : MemLp f 2 (volume.restrict (B_R ×ˢ I₃)) :=
      hf.mono_measure (Measure.restrict_mono hQ₃_sub le_rfl)
    have hm_diff : MemLp
        (fun z ↦ sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z - f z) 2
        (volume.restrict (B_R ×ˢ I₃)) :=
      hm_sc.sub hm_f
    rw [← hprodR3]
    exact hm_diff.integrable_sq.congr (Eventually.of_forall fun _ ↦ by
      simp only [sq_abs])
  have houter_meas (r : ℝ) (hr : 0 < r) :
      AEStronglyMeasurable (fun t ↦ ∫ x in B_R,
        |sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t) - f (x, t)| ^ 2)
        (volume.restrict I₃) :=
    (hint_prod r hr).aestronglyMeasurable.prod_swap.integral_prod_right'
  have hlim_outer : Tendsto (fun r : ℝ ↦ ∫ t in I₃,
      ∫ x in B_R, |(if hr : 0 < r then
          sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t)
        else 0) - f (x, t)| ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hzero : ∫ _ in I₃, (0 : ℝ) = 0 := by simp
    conv_rhs => rw [← hzero]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 4 * ∫ x in B₃, f (x, t) ^ 2) ?_ ?_ hf_outer_int hpt
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (houter_meas r hr).congr (Eventually.of_forall fun t ↦ by simp [hr])
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      filter_upwards [hslice_le r hr] with t ⟨_, ht⟩
      have hnn : 0 ≤ ∫ x in B_R,
          |sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f (x, t) - f (x, t)| ^ 2 :=
        setIntegral_nonneg hB_R_m fun _ _ ↦ sq_nonneg _
      simpa only [hr, ↓reduceDIte, Real.norm_of_nonneg hnn] using ht
  have hlim_BR : Tendsto (fun r : ℝ ↦ ∫ z in B_R ×ˢ I₃,
      |(if hr : 0 < r then
          sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) f z
        else 0) - f z| ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine hlim_outer.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [hr, ↓reduceDIte]
    rw [hprodR3, integral_prod_symm _ (hint_prod r hr)]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦
    setIntegral_nonneg (hB_R_m.prod measurableSet_Ioo) fun _ _ ↦ sq_nonneg _) ?_ hlim_BR
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hint_R3 : IntegrableOn (fun z : Spacetime3 ↦
      |(if hr' : 0 < r then
          sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr') f z
        else 0) - f z| ^ 2) (B_R ×ˢ I₃) volume := by
    rw [IntegrableOn, hprodR3]
    exact (hint_prod r hr).congr (Eventually.of_forall fun _ ↦ by simp [hr])
  exact setIntegral_mono_set hint_R3
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hQ_R_sub.eventuallySubset

lemma exists_subseq_tendsto_ae_of_tendsto_setIntegral_sq {S : Set Spacetime3} (hS : MeasurableSet S)
    {δ : ℝ} (hδ : 0 < δ) {g : ℝ → Spacetime3 → ℝ} {f : Spacetime3 → ℝ}
    (hg_int : ∀ r, 0 < r → IntegrableOn (fun z ↦ |g r z - f z| ^ 2) S volume)
    (hlim : Tendsto (fun r : ℝ ↦ ∫ z in S, |g r z - f z| ^ 2) (𝓝[>] 0) (𝓝 0)) :
    ∃ rseq : ℕ → ℝ, (∀ n, rseq n ∈ Ioo 0 δ) ∧ Tendsto rseq atTop (𝓝 0) ∧
      (Tendsto (fun n ↦ ∫ z in S, |g (rseq n) z - f z| ^ 2) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂volume.restrict S, Tendsto (fun n ↦ g (rseq n) z) atTop (𝓝 (f z))) := by
  have hex (n : ℕ) : ∃ r : ℝ, r ∈ Ioo 0 (min δ (1 / ((n : ℝ) + 1))) ∧
      ∫ z in S, |g r z - f z| ^ 2 < (1 / 2 : ℝ) ^ n := by
    have hpos : 0 < min δ (1 / ((n : ℝ) + 1)) := lt_min hδ (by positivity)
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min δ (1 / ((n : ℝ) + 1))) :=
      Ioo_mem_nhdsGT hpos
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ z in S, |g r z - f z| ^ 2 < (1 / 2 : ℝ) ^ n :=
      (tendsto_order.1 hlim).2 ((1 / 2 : ℝ) ^ n) (by positivity)
    exact (h1.and h2).exists
  choose rseq hr_mem hr_lt using hex
  refine ⟨rseq, fun n ↦ ⟨(hr_mem n).1, (hr_mem n).2.trans_le (min_le_left _ _)⟩,
    ?_, ?_, ?_⟩
  · have hlim0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun n ↦ (hr_mem n).1.le)
      (fun n ↦ (hr_mem n).2.le.trans (min_le_right _ _)) hlim0
  · refine squeeze_zero (fun n ↦ setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _)
      (fun n ↦ (hr_lt n).le) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · let μ := volume.restrict S
    have h_int (n : ℕ) : Integrable (fun z ↦ |g (rseq n) z - f z| ^ 2) μ :=
      hg_int (rseq n) (hr_mem n).1
    have hsm (n : ℕ) : AEMeasurable (fun z ↦ ENNReal.ofReal (|g (rseq n) z - f z| ^ 2)) μ :=
      (h_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hint_le (n : ℕ) : ∫⁻ z, ENNReal.ofReal (|g (rseq n) z - f z| ^ 2) ∂μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (h_int n) (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hr_lt n).le
    have htsum_lt :
        ∫⁻ z, ∑' n : ℕ, ENNReal.ofReal (|g (rseq n) z - f z| ^ 2) ∂μ < ⊤ := by
      rw [lintegral_tsum hsm]
      calc ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal (|g (rseq n) z - f z| ^ 2) ∂μ
          ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum hint_le
        _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        _ < ⊤ := ENNReal.ofReal_lt_top
    refine (ae_lt_top' (AEMeasurable.tsum hsm) htsum_lt.ne).mono fun z hz ↦ ?_
    have hlim_en :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal (|g (rseq n) z - f z| ^ 2)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    have hlim_sq : Tendsto (fun n : ℕ ↦ |g (rseq n) z - f z| ^ 2) atTop (𝓝 0) := by
      have htr := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_en).congr
        fun n ↦ ENNReal.toReal_ofReal (sq_nonneg (|g (rseq n) z - f z|))
      simpa only [ENNReal.toReal_zero] using htr
    have hlim_abs : Tendsto (fun n ↦ |g (rseq n) z - f z|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
      simp only [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr (fun n ↦ Real.sqrt_sq (abs_nonneg _))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hlim_abs)

/-! ### 3. Ball Sobolev interpolation, Hölder estimates, and fixed-$(r, K)$ vorticity bound -/

lemma vortG_abs_le_two_mul {p : ℝ} (_hp : 7 / 5 ≤ p) {K : ℝ} (hK : 0 < K) (y : ℝ) :
    |vortG p K y| ≤ vortG p K (2 * K) := by
  wlog hy : 0 ≤ y generalizing y
  · have h := this (-y) (by linarith)
    rwa [vortG_odd, abs_neg] at h
  have hG_nn : 0 ≤ vortG p K y :=
    intervalIntegral.integral_nonneg hy fun _ _ ↦ Real.sqrt_nonneg _
  rw [abs_of_nonneg hG_nn]
  have hc := (contDiff_vortHWeight p K).continuous.sqrt
  by_cases hy2K : y ≤ 2 * K
  · rw [vortG_def, vortG_def]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
      (hc.intervalIntegrable y (2 * K))]
    have hnn : 0 ≤ ∫ t in y..(2 * K), Real.sqrt (vortHWeight p K t) :=
      intervalIntegral.integral_nonneg hy2K fun _ _ ↦ Real.sqrt_nonneg _
    linarith
  · push Not at hy2K
    rw [vortG_def, vortG_def]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (2 * K))
      (hc.intervalIntegrable (2 * K) y)]
    have hz : ∫ t in (2 * K)..y, Real.sqrt (vortHWeight p K t) = 0 := by
      have hcon : ∫ t in (2 * K)..y, Real.sqrt (vortHWeight p K t) =
          ∫ _ in (2 * K)..y, (0 : ℝ) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hy2K.le] at ht
          rw [vortHWeight_eq_zero_of_le_abs hK
            (by rw [abs_of_nonneg (by linarith [ht.1, hK])]; exact ht.1), Real.sqrt_zero]
      rw [hcon, intervalIntegral.integral_zero]
    rw [hz, add_zero]

lemma integrable_and_integral_le_of_tendsto_ae_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {fn : ℕ → α → ℝ} {f : α → ℝ} {M_bd : ℝ} (hM : 0 ≤ M_bd)
    (hfn_nn : ∀ n x, 0 ≤ fn n x) (hf_nn : ∀ x, 0 ≤ f x)
    (hfn_int : ∀ n, Integrable (fn n) μ) (hf_m : AEStronglyMeasurable f μ)
    (hfn_le : ∀ n, ∫ x, fn n x ∂μ ≤ M_bd)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ M_bd := by
  have hlim_ae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[μ]
      fun x ↦ liminf (fun n ↦ ENNReal.ofReal (fn n x)) atTop := by
    refine hlim.mono fun x hx ↦ ?_
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq).symm
  have hfatou : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal M_bd := by
    rw [lintegral_congr_ae hlim_ae]
    refine (lintegral_liminf_le' (f := fun n x ↦ ENNReal.ofReal (fn n x)) fun n ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        (hfn_int n).aestronglyMeasurable.aemeasurable).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.of_forall fun n ↦ ?_).frequently
    have hlin := ofReal_integral_eq_lintegral_ofReal (hfn_int n) (Eventually.of_forall (hfn_nn n))
    rw [← hlin]
    exact ENNReal.ofReal_le_ofReal (hfn_le n)
  have hf_int : Integrable f μ := by
    refine ⟨hf_m, ?_⟩
    change ∫⁻ x, ‖f x‖ₑ ∂μ < ⊤
    have hcongr : ∫⁻ x, ‖f x‖ₑ ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
      lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hf_nn x)]
    rw [hcongr]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf_int, ?_⟩
  have hlin_f := ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn)
  rw [← ENNReal.ofReal_le_ofReal_iff hM, hlin_f]
  exact hfatou

lemma ball_rpow_ten_div_three_le_of_contDiff {R' : ℝ} (hR' : 0 < R')
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in euclidBall 0 R', |φ x| ^ (10 / 3 : ℝ) ≤
      ballH1L6Const * ((∫ x in euclidBall 0 R', (φ x) ^ 2) ^ (2 / 3 : ℝ)) *
        ((∑ j : Fin 3, ∫ x in euclidBall 0 R', (fderiv ℝ φ x (single j 1)) ^ 2) +
          R'⁻¹ ^ 2 * ∫ x in euclidBall 0 R', (φ x) ^ 2) := by
  let B' : Set Vec3 := ball 0 R'
  have hB'_fin : volume B' < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B') := ⟨by simp [hB'_fin]⟩
  let w : Vec3 → Vec3 := fun x ↦ single 0 (φ x)
  have hw_eq : w = fun x ↦ φ x • (single 0 (1 : ℝ) : Vec3) := by
    funext x; ext i; fin_cases i <;> simp [w, PiLp.smul_apply]
  have hw_cd : ContDiff ℝ 1 w := by
    rw [hw_eq]; exact hφ.smul contDiff_const
  let G : Vec3 → VelGrad3 := fun x i j ↦ ∇ (fun y ↦ w y i) x j
  have hw_weak : HasWeakVelGradOn B' w G :=
    hasWeakVelGradOn_of_contDiffOn isOpen_ball hw_cd.contDiffOn
  have hw_mem : MemLp w 2 (volume.restrict B') := by
    obtain ⟨Cw, hCw⟩ := (isCompact_closedBall (0 : Vec3) R').exists_bound_of_continuousOn
      hw_cd.continuous.continuousOn
    refine MemLp.of_bound hw_cd.continuous.aestronglyMeasurable (max Cw 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hCw x (ball_subset_closedBall hx)).trans (le_max_left _ _)
  have hG_c (i j : Fin 3) : Continuous (fun x ↦ G x i j) := by
    have hwi : ContDiff ℝ 1 (fun y ↦ w y i) :=
      (proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw_cd
    have heq : (fun x ↦ G x i j) = fun x ↦ fderiv ℝ (fun y ↦ w y i) x (single j 1) := by
      ext x
      have hm : ∇ (fun y ↦ w y i) x j = ⟪∇ (fun y ↦ w y i) x, single j (1 : ℝ)⟫ := by
        rw [PiLp.inner_apply]; simp
      dsimp only [G]
      rw [hm, inner_gradient_left]
    rw [heq]
    exact ((hwi.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const)
  have hG_mem (i j : Fin 3) : MemLp (fun x ↦ G x i j) 2 (volume.restrict B') := by
    obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : Vec3) R').exists_bound_of_continuousOn
      (hG_c i j).continuousOn
    refine MemLp.of_bound (hG_c i j).aestronglyMeasurable (max Cg 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hCg x (ball_subset_closedBall hx)).trans (le_max_left _ _)
  have hex (i : Fin 3) := exists_w1p_of_hasWeakVelGradOn (Ω := B') isOpen_ball hw_weak hw_mem
    hG_mem i
  let u : Fin 3 → TauCeti.W1p volume ⟨ball (0 : Vec3) R', isOpen_ball⟩ 2 :=
    fun i ↦ (hex i).choose
  have h10 := setIntegral_ball_norm_rpow_ten_div_three_le_of_w1p_coords (x₀ := (0 : Vec3)) hR' u
    (fun i ↦ (hex i).choose_spec.1)
    (fun i ↦ (hex i).choose_spec.2)
  have hnorm_w (x : Vec3) : ‖w x‖ = |φ x| := by
    simp [w, Real.norm_eq_abs]
  have hG_sum (x : Vec3) : ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 =
      ∑ j : Fin 3, (fderiv ℝ φ x (single j 1)) ^ 2 := by
    have hgrad_0 (j : Fin 3) : G x 0 j = fderiv ℝ φ x (single j 1) := by
      have hw0 : (fun y ↦ w y 0) = φ := funext fun y ↦ by simp [w]
      have hm : ∇ (fun y ↦ w y 0) x j = ⟪∇ (fun y ↦ w y 0) x, single j (1 : ℝ)⟫ := by
        rw [PiLp.inner_apply]; simp
      dsimp only [G]
      rw [hm, inner_gradient_left, hw0]
    have hgrad_1 (j : Fin 3) : G x 1 j = 0 := by
      have hw1 : (fun y ↦ w y 1) = 0 := funext fun y ↦ by simp [w]
      have hm : ∇ (fun y ↦ w y 1) x j = ⟪∇ (fun y ↦ w y 1) x, single j (1 : ℝ)⟫ := by
        rw [PiLp.inner_apply]; simp
      dsimp only [G]
      rw [hm, inner_gradient_left, hw1]; simp
    have hgrad_2 (j : Fin 3) : G x 2 j = 0 := by
      have hw2 : (fun y ↦ w y 2) = 0 := funext fun y ↦ by simp [w]
      have hm : ∇ (fun y ↦ w y 2) x j = ⟪∇ (fun y ↦ w y 2) x, single j (1 : ℝ)⟫ := by
        rw [PiLp.inner_apply]; simp
      dsimp only [G]
      rw [hm, inner_gradient_left, hw2]; simp
    simp only [Fin.sum_univ_three, hgrad_0, hgrad_1, hgrad_2, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
  have hG_int_j (j : Fin 3) :
      IntegrableOn (fun x ↦ (fderiv ℝ φ x (single j 1)) ^ 2) B' volume := by
    have heq : (fun x ↦ (fderiv ℝ φ x (single j 1)) ^ 2) = fun x ↦ G x 0 j ^ 2 :=
      funext fun x ↦ by
      have hw0 : (fun y ↦ w y 0) = φ := funext fun y ↦ by simp [w]
      have hm : ∇ (fun y ↦ w y 0) x j = ⟪∇ (fun y ↦ w y 0) x, single j (1 : ℝ)⟫ := by
        rw [PiLp.inner_apply]; simp
      dsimp only [G]; rw [hm, inner_gradient_left, hw0]
    rw [heq]
    exact (hG_mem 0 j).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hsum_int : ∫ x in B', ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2 =
      ∑ j : Fin 3, ∫ x in B', (fderiv ℝ φ x (single j 1)) ^ 2 := by
    calc ∫ x in B', ∑ i : Fin 3, ∑ j : Fin 3, G x i j ^ 2
        = ∫ x in B', ∑ j : Fin 3, (fderiv ℝ φ x (single j 1)) ^ 2 := by
          refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ hG_sum x
      _ = ∑ j : Fin 3, ∫ x in B', (fderiv ℝ φ x (single j 1)) ^ 2 := by
          simp only [Fin.sum_univ_three]
          have h01 := integral_add (hG_int_j 0) (hG_int_j 1)
          have h012 := integral_add ((hG_int_j 0).add (hG_int_j 1)) (hG_int_j 2)
          simpa only [Pi.add_apply] using h012.trans (congrArg (· + _) h01)
  rw [show ∫ x in ball (0 : Vec3) R', ∑ i, ∑ j, G x i j ^ 2 =
      ∑ j : Fin 3, ∫ x in B', (fderiv ℝ φ x (single j 1)) ^ 2 from hsum_int] at h10
  dsimp only [B'] at h10
  simpa only [← euclidBall_def, hnorm_w, sq_abs] using h10

lemma holder_rpow_ten_div_three_mul {Q : Set Spacetime3} (hQ_m : MeasurableSet Q)
    {a f : Spacetime3 → ℝ} {p : ℝ} (hp : 0 < p)
    (ha_m : AEStronglyMeasurable a (volume.restrict Q))
    (ha_int : IntegrableOn (fun z ↦ |a z| ^ (10 / 3 : ℝ)) Q volume)
    (hf_m : AEStronglyMeasurable f (volume.restrict Q))
    (hf_int : IntegrableOn (fun z ↦ (f z ^ 2 + 1) ^ (5 / 7 * p)) Q volume) :
    IntegrableOn (fun z ↦ |a z| * (f z ^ 2 + 1) ^ (p / 2)) Q volume ∧
      ∫ z in Q, |a z| * (f z ^ 2 + 1) ^ (p / 2) ≤
        (∫ z in Q, |a z| ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) *
          (∫ z in Q, (f z ^ 2 + 1) ^ (5 / 7 * p)) ^ (7 / 10 : ℝ) := by
  let μ := volume.restrict Q
  have hpq : Real.HolderConjugate (10 / 3 : ℝ) (10 / 7 : ℝ) :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have ha_abs_m : AEStronglyMeasurable (fun z ↦ |a z|) μ :=
    continuous_abs.comp_aestronglyMeasurable ha_m
  have h1 : MemLp (fun z ↦ |a z|) (ENNReal.ofReal (10 / 3)) μ := by
    refine (integrable_norm_rpow_iff ha_abs_m (by norm_num) ENNReal.ofReal_ne_top).1 ?_
    have ha_int' : Integrable (fun z ↦ |a z| ^ (10 / 3 : ℝ)) μ := ha_int
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 3), Real.norm_eq_abs,
      abs_abs] using ha_int'
  have hm_g : AEStronglyMeasurable (fun z ↦ (f z ^ 2 + 1) ^ (p / 2)) μ :=
    (Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
      ((hf_m.pow 2).add aestronglyMeasurable_const)
  have h2 : MemLp (fun z ↦ (f z ^ 2 + 1) ^ (p / 2)) (ENNReal.ofReal (10 / 7)) μ := by
    refine (integrable_norm_rpow_iff hm_g (by norm_num) ENNReal.ofReal_ne_top).1 ?_
    refine hf_int.congr_fun (fun z _ ↦ ?_) hQ_m
    have hnn : 0 ≤ (f z ^ 2 + 1) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg hnn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 10 / 7),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ f z ^ 2 + 1),
      show p / 2 * (10 / 7 : ℝ) = 5 / 7 * p by ring]
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (10 / 3)) (ENNReal.ofReal (10 / 7)) 1 :=
    ⟨by
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
  have hint : Integrable (fun z ↦ |a z| * (f z ^ 2 + 1) ^ (p / 2)) μ :=
    @MemLp.integrable_mul Spacetime3 _ μ ℝ _ (ENNReal.ofReal (10 / 3)) (ENNReal.ofReal (10 / 7))
      _ _ h1 h2 htriple
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun z ↦ abs_nonneg (a z))
    (Eventually.of_forall fun z ↦ Real.rpow_nonneg (by positivity) _) h1 h2
  refine ⟨hint, ?_⟩
  have hpow2 : ∫ z in Q, ((f z ^ 2 + 1) ^ (p / 2)) ^ (10 / 7 : ℝ) =
      ∫ z in Q, (f z ^ 2 + 1) ^ (5 / 7 * p) := by
    refine setIntegral_congr_fun hQ_m fun z _ ↦ ?_
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ f z ^ 2 + 1),
      show p / 2 * (10 / 7 : ℝ) = 5 / 7 * p by ring]
  rw [hpow2, show (1 : ℝ) / (10 / 3) = 3 / 10 by norm_num,
    show (1 : ℝ) / (10 / 7) = 7 / 10 by norm_num] at hhold
  exact hhold

lemma zeroSlice_vorticity_fixed_r_K {v : Spacetime3 → Vec3} {q : Spacetime3 → ℝ}
    {H : Spacetime3 → VelGrad3}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v q)
    (_hslice : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 4 : ℝ) ^ 2) 0),
      MemLp (fun x ↦ v (x, t)) 2 (volume.restrict (euclidBall 0 (3 / 4))) ∧
      (∫ x in euclidBall 0 (3 / 4), ‖v (x, t)‖ ^ 2) ≤ (hsw.2.2.2.2.2.2.2.2.choose) ∧
      HasWeakVelGradOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)) (fun x ↦ H (x, t)) ∧
      IsDistributionalDivFreeOn (euclidBall 0 (3 / 4)) (fun x ↦ v (x, t)))
    (hH_meas : AEStronglyMeasurable H (volume.restrict (parabolicCyl (0, 0) (3 / 4))))
    (hH_int : IntegrableOn (fun z ↦ velGradNormSq (H z)) (parabolicCyl (0, 0) (3 / 4)) volume)
    (_hmom : IsDistributionalMomentumOn (euclidBall 0 (3 / 4)) (-(3 / 4 : ℝ) ^ 2) 0 v H q)
    (_hv2 : ∀ᵐ z ∂volume.restrict (parabolicCyl (0, 0) (3 / 4)), v z 2 = 0)
    {R' R r p K B : ℝ} (hR' : 1 / 2 ≤ R') (hRR' : R' < R) (hR₃ : R < 3 / 4)
    (hr : 0 < r) (hrR : r < 3 / 4 - R) (hp : 7 / 5 ≤ p) (hK : 0 < K)
    (hB_nonneg : 0 ≤ B)
    (ht_bd : ∀ᵐ t₂ ∂volume.restrict (Ioo (-R' ^ 2) 0),
      ∫ x in euclidBall 0 R,
        (radCut R' R x) ^ 2 *
          vortPhi p (2 * K) (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr)
            (vorticityComp H) (x, t₂)) ≤ B)
    (hgrad_bd : ∑ j : Fin 3, ∫ z in euclidBall 0 R ×ˢ Ioo (-R' ^ 2) 0,
      (radCut R' R z.1) ^ 2 *
        vortHWeight p (2 * K) (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr)
          (vorticityComp H) z) *
        (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) (vorticityComp H) j z) ^ 2 ≤ B) :
    let vort := vorticityComp H
    let Q_R' := euclidBall 0 R' ×ˢ Ioo (-R' ^ 2) 0
    let V₃ := volume.real (euclidBall 0 (3 / 4))
    IntegrableOn
        (fun z ↦ |vortG p K (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort z)| ^
          (10 / 3 : ℝ))
        Q_R' volume ∧
      ∫ z in Q_R',
          |vortG p K (sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort z)| ^ (10 / 3 : ℝ) ≤
        2 * ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (5 / 3 : ℝ) := by
  let vort := vorticityComp H
  let vort_r := sliceConv (euclidBall 0 (3 / 4)) (spatialBump hr) vort
  let B₃ : Set Vec3 := euclidBall 0 (3 / 4)
  let I₃ : Set ℝ := Ioo (-(3 / 4 : ℝ) ^ 2) 0
  let Q₃ : Set Spacetime3 := parabolicCyl (0, 0) (3 / 4)
  let B' : Set Vec3 := euclidBall 0 R'
  let I' : Set ℝ := Ioo (-R' ^ 2) 0
  let B_R : Set Vec3 := euclidBall 0 R
  let Q_R' : Set Spacetime3 := B' ×ˢ I'
  let V₃ := volume.real B₃
  have hR'_pos : 0 < R' := by linarith
  have hQ₃_eq : Q₃ = B₃ ×ˢ I₃ := by
    ext w; simp [Q₃, B₃, I₃, parabolicCyl_def, euclidBall_def]
  have hprod₃ : (volume : Measure Spacetime3).restrict Q₃ =
      (volume.restrict B₃).prod (volume.restrict I₃) := by
    rw [hQ₃_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have hI'_sub : I' ⊆ I₃ := Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  have hB'_sub_R : B' ⊆ B_R := by
    dsimp only [B', B_R]; rw [euclidBall_def, euclidBall_def]; exact ball_subset_ball hRR'.le
  have hBR_sub_3 : B_R ⊆ B₃ := by
    dsimp only [B_R, B₃]; rw [euclidBall_def, euclidBall_def]; exact ball_subset_ball hR₃.le
  have hH_2 (i j : Fin 3) : MemLp (fun w ↦ H w i j) 2 (volume.restrict Q₃) := by
    refine (memLp_two_iff_integrable_sq ?_).mpr (hH_int.mono' ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable hH_meas
    · exact (((continuous_apply j).comp (continuous_apply i)).comp_aestronglyMeasurable
        hH_meas).pow 2
    · filter_upwards with w
      rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i))
  have hQ₃_fin : volume Q₃ < ⊤ := volume_parabolicCyl_lt_top (0, 0) (3 / 4)
  have : IsFiniteMeasure (volume.restrict Q₃) := ⟨by simp [hQ₃_fin]⟩
  have hB₃_fin : volume B₃ < ⊤ := by
    dsimp only [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top
  have hI₃_fin : volume I₃ < ⊤ := measure_Ioo_lt_top
  have hω_2 : MemLp vort 2 (volume.restrict Q₃) := (hH_2 1 0).sub (hH_2 0 1)
  have hω_1 : IntegrableOn vort Q₃ volume := hω_2.integrable one_le_two
  have hω_sl : MemLp (fun s ↦ ∫ y in B₃, |vort (y, s)|) 2 (volume.restrict I₃) :=
    memLp_slice_integral_abs_of_memLp_two hB₃_fin hI₃_fin (hQ₃_eq ▸ hω_2)
  have hωr_mem_QR' : MemLp vort_r 2 (volume.restrict Q_R') :=
    memLp_sliceConv_on_prod hI'_sub hr hω_1 hω_sl
  have hprod_QR' : (volume : Measure Spacetime3).restrict Q_R' =
      (volume.restrict B').prod (volume.restrict I') := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hprod_RI' : (volume : Measure Spacetime3).restrict (B_R ×ˢ I') =
      (volume.restrict B_R).prod (volume.restrict I') := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hQ_R'_fin : volume Q_R' < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (by dsimp only [B']; rw [euclidBall_def]; exact measure_ball_lt_top) measure_Ioo_lt_top
  have : IsFiniteMeasure (volume.restrict Q_R') := ⟨by simp [hQ_R'_fin]⟩
  have hG_m : AEStronglyMeasurable (fun z ↦ vortG p K (vort_r z)) (volume.restrict Q_R') :=
    (contDiff_vortG p K).continuous.comp_aestronglyMeasurable hωr_mem_QR'.aestronglyMeasurable
  have hG_pow_m : AEStronglyMeasurable (fun z ↦ |vortG p K (vort_r z)| ^ (10 / 3 : ℝ))
      (volume.restrict Q_R') :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable hG_m)
  have hG_pow_int :
      IntegrableOn (fun z ↦ |vortG p K (vort_r z)| ^ (10 / 3 : ℝ)) Q_R' volume := by
    have hbd := vortG_abs_le_two_mul hp hK
    refine (integrableOn_const (hs := hQ_R'_fin.ne)
        (C := (vortG p K (2 * K)) ^ (10 / 3 : ℝ))).mono' hG_pow_m
        (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hbd (vort_r z)) (by norm_num)
  refine ⟨hG_pow_int, ?_⟩
  have hG_prod_int : Integrable (fun z ↦ |vortG p K (vort_r z)| ^ (10 / 3 : ℝ))
      ((volume.restrict B').prod (volume.restrict I')) := by
    rwa [← hprod_QR']
  have hω_prod : Integrable vort ((volume.restrict B₃).prod (volume.restrict I₃)) := by
    rwa [IntegrableOn, hprod₃] at hω_1
  have hω_slice_1 := ((integrable_prod_iff' hω_prod.aestronglyMeasurable).mp hω_prod).1
  have hω_slice_1_I' : ∀ᵐ t ∂volume.restrict I',
      Integrable (fun x ↦ vort (x, t)) (volume.restrict B₃) :=
    ae_restrict_of_ae_restrict_of_subset hI'_sub hω_slice_1
  have hωr_mem_RI' : MemLp vort_r 2 (volume.restrict (B_R ×ˢ I')) :=
    memLp_sliceConv_on_prod hI'_sub hr hω_1 hω_sl
  obtain ⟨Cψ, hCψ_nn, hψ_bd⟩ := vortPsi_bdd hp (by positivity : 0 < 2 * K)
  have hΦ_lip : ∀ y₁ y₂ : ℝ,
      |vortPhi p (2 * K) y₁ - vortPhi p (2 * K) y₂| ≤ Cψ * |y₁ - y₂| :=
    fun y₁ y₂ ↦ by
      have hnorm : ∀ x ∈ univ, ‖vortPsi p (2 * K) x‖ ≤ Cψ := fun x _ ↦ by
        rw [Real.norm_eq_abs]; exact hψ_bd x
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (hasDerivAt_vortPhi p (2 * K) x).hasDerivWithinAt) hnorm convex_univ
        (mem_univ y₂) (mem_univ y₁)
  have hΦ_mem_RI' : MemLp (fun z ↦ vortPhi p (2 * K) (vort_r z)) 2
      (volume.restrict (B_R ×ˢ I')) := by
    refine (hωr_mem_RI'.norm.const_mul Cψ).mono'
      ((contDiff_vortPhi p (2 * K)).continuous.comp_aestronglyMeasurable
        hωr_mem_RI'.aestronglyMeasurable) (Eventually.of_forall fun z ↦ ?_)
    have hbd := hΦ_lip (vort_r z) 0
    have h0 : vortPhi p (2 * K) 0 = 0 := by simp [vortPhi_def]
    rw [h0, sub_zero, sub_zero] at hbd
    rwa [Real.norm_eq_abs, Real.norm_eq_abs]
  have hB_R_fin : volume B_R < ⊤ := by
    dsimp only [B_R]; rw [euclidBall_def]; exact measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B_R) := ⟨by simp [hB_R_fin]⟩
  have hRI'_fin : volume (B_R ×ˢ I') < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hB_R_fin measure_Ioo_lt_top
  have : IsFiniteMeasure (volume.restrict (B_R ×ˢ I')) := ⟨by simp [hRI'_fin]⟩
  have hΦ_int_RI' : IntegrableOn (fun z ↦ vortPhi p (2 * K) (vort_r z)) (B_R ×ˢ I') volume :=
    hΦ_mem_RI'.integrable one_le_two
  have hΦ_sl_I' : ∀ᵐ t ∂volume.restrict I',
      IntegrableOn (fun x ↦ vortPhi p (2 * K) (vort_r (x, t))) B_R volume := by
    have hp1 : Integrable (fun z ↦ vortPhi p (2 * K) (vort_r z))
        ((volume.restrict B_R).prod (volume.restrict I')) := by
      rwa [IntegrableOn, hprod_RI'] at hΦ_int_RI'
    exact ((integrable_prod_iff' hp1.aestronglyMeasurable).mp hp1).1
  let grad_term : Fin 3 → Spacetime3 → ℝ := fun j z ↦
    (radCut R' R z.1) ^ 2 * vortHWeight p (2 * K) (vort_r z) *
      (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j z) ^ 2
  obtain ⟨CH, LH, _, _, hCH_bd, _⟩ := vortHWeight_bdd_lip hp (by positivity : 0 < 2 * K)
  have hgrad_int (j : Fin 3) : Integrable (grad_term j)
      ((volume.restrict B_R).prod (volume.restrict I')) := by
    have hm_j : MemLp (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j) 2
        (volume.restrict (B_R ×ˢ I')) :=
      memLp_sliceConvDeriv_on_prod hI'_sub hr hω_1 hω_sl j
    rw [← hprod_RI']
    refine (hm_j.integrable_sq.norm.const_mul CH).mono'
      ((((((contDiff_radCut R' R).pow 2).continuous.comp
        continuous_fst).aestronglyMeasurable).mul
        ((contDiff_vortHWeight p (2 * K)).continuous.comp_aestronglyMeasurable
          hωr_mem_RI'.aestronglyMeasurable)).mul (hm_j.aestronglyMeasurable.pow 2))
      (Eventually.of_forall fun z ↦ ?_)
    have hnn : 0 ≤ grad_term j z :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (vortHWeight_nonneg hp (2 * K) _)) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]
    have hχ₁_le : (radCut R' R z.1) ^ 2 ≤ 1 := by
      have h0 := radCut_nonneg R' R z.1
      have h1 := radCut_le_one R' R z.1
      nlinarith
    have h1 : (radCut R' R z.1) ^ 2 * vortHWeight p (2 * K) (vort_r z) ≤ CH := by
      calc (radCut R' R z.1) ^ 2 * vortHWeight p (2 * K) (vort_r z)
          ≤ 1 * CH := mul_le_mul hχ₁_le ((le_abs_self _).trans (hCH_bd _))
              (vortHWeight_nonneg hp (2 * K) _) zero_le_one
        _ = CH := one_mul _
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  let D : ℝ → ℝ := fun t ↦ ∑ j : Fin 3, ∫ x in B_R, grad_term j (x, t)
  have hD_int : Integrable D (volume.restrict I') := by
    have heq : D = fun t ↦ (∫ x in B_R, grad_term 0 (x, t)) +
        (∫ x in B_R, grad_term 1 (x, t)) + (∫ x in B_R, grad_term 2 (x, t)) := by
      funext t; simp [D, Fin.sum_univ_three]
    rw [heq]
    exact ((hgrad_int 0).integral_prod_right.add (hgrad_int 1).integral_prod_right).add
      (hgrad_int 2).integral_prod_right
  have hD_tot : ∫ t in I', D t ≤ B := by
    have hsum_eq : ∫ t in I', D t =
        ∑ j : Fin 3, ∫ t in I', ∫ x in B_R, grad_term j (x, t) := by
      have heq : D = fun t ↦ (∫ x in B_R, grad_term 0 (x, t)) +
          (∫ x in B_R, grad_term 1 (x, t)) + (∫ x in B_R, grad_term 2 (x, t)) := by
        funext t; simp [D, Fin.sum_univ_three]
      rw [heq]
      have h01 := integral_add (hgrad_int 0).integral_prod_right
        (hgrad_int 1).integral_prod_right
      have h012 := integral_add ((hgrad_int 0).integral_prod_right.add
        (hgrad_int 1).integral_prod_right) (hgrad_int 2).integral_prod_right
      simp only [Fin.sum_univ_three]
      simpa only [Pi.add_apply] using h012.trans (congrArg (· + _) h01)
    have hfub (j : Fin 3) : ∫ t in I', ∫ x in B_R, grad_term j (x, t) =
        ∫ z in B_R ×ˢ I', grad_term j z := by
      rw [hprod_RI', integral_prod_symm _ (hgrad_int j)]
    rw [hsum_eq]
    simp_rw [hfub]
    exact hgrad_bd
  have hB_R_m : MeasurableSet B_R := (isOpen_euclidBall 0 R).measurableSet
  have hB'_m : MeasurableSet B' := (isOpen_euclidBall 0 R').measurableSet
  have hB'_fin : volume B' < ⊤ := by
    dsimp only [B']; rw [euclidBall_def]; exact measure_ball_lt_top
  have hmaj_bd : ∀ᵐ t ∂volume.restrict I',
      ∫ x in B', |vortG p K (vort_r (x, t))| ^ (10 / 3 : ℝ) ≤
        ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) *
          (D t + R'⁻¹ ^ 2 * (4 * p ^ 2 * (B + V₃))) := by
    filter_upwards [ht_bd, hω_slice_1_I', hΦ_sl_I'] with t ht_t hω_t hΦ_t
    have hωr_eq : (fun x ↦ vort_r (x, t)) =
        spatialMollify B₃ (spatialBump hr) (fun y ↦ vort (y, t)) := by
      funext x; exact sliceConv_apply B₃ (spatialBump hr) vort (x, t)
    have hωr_cd : ContDiff ℝ ∞ (fun x ↦ vort_r (x, t)) := by
      rw [hωr_eq]
      exact contDiff_spatialMollify (isOpen_euclidBall 0 (3 / 4)).measurableSet
        (spatialBump hr) hω_t
    have hφ_cd : ContDiff ℝ 1 (fun x ↦ vortG p K (vort_r (x, t))) :=
      (contDiff_vortG p K).comp (hωr_cd.of_le (by simp))
    have hsob := ball_rpow_ten_div_three_le_of_contDiff hR'_pos hφ_cd
    have hvol_le : volume.real B' ≤ V₃ := by
      dsimp only [V₃]
      exact measureReal_mono (hB'_sub_R.trans hBR_sub_3)
        (by dsimp only [B₃]; rw [euclidBall_def]; exact measure_ball_lt_top.ne)
    have hL2_le : ∫ x in B', (vortG p K (vort_r (x, t))) ^ 2 ≤ 4 * p ^ 2 * (B + V₃) := by
      have hpt (x : Vec3) (hx : x ∈ B') :
          (vortG p K (vort_r (x, t))) ^ 2 ≤
            4 * p ^ 2 * ((radCut R' R x) ^ 2 * vortPhi p (2 * K) (vort_r (x, t)) + 1) := by
        have hcut : radCut R' R x = 1 :=
          radCut_eq_one_of_mem_ball hR'_pos.le hRR' hx
        rw [hcut, one_pow, one_mul]
        exact vortG_sq_le_vortPhi_two_mul hp hK _
      have hint_cut : IntegrableOn
          (fun x ↦ (radCut R' R x) ^ 2 * vortPhi p (2 * K) (vort_r (x, t))) B_R volume := by
        refine hΦ_t.norm.mono'
          ((((contDiff_radCut R' R).pow 2).continuous.aestronglyMeasurable).mul
            hΦ_t.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
        have hnn : 0 ≤ (radCut R' R x) ^ 2 * vortPhi p (2 * K) (vort_r (x, t)) :=
          mul_nonneg (sq_nonneg _) (vortPhi_nonneg hp (2 * K) _)
        rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (vortPhi_nonneg hp (2 * K) _)]
        have h1 : (radCut R' R x) ^ 2 ≤ 1 := by
          have := radCut_nonneg R' R x; have := radCut_le_one R' R x; nlinarith
        exact mul_le_of_le_one_left (vortPhi_nonneg hp (2 * K) _) h1
      have hG_sq_int : IntegrableOn (fun x ↦ (vortG p K (vort_r (x, t))) ^ 2) B' volume :=
        ((hφ_cd.continuous.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Vec3) R')).mono_set
          (by dsimp only [B']; rw [euclidBall_def]; exact ball_subset_closedBall)
      have hint_rhs : IntegrableOn
          (fun x ↦ 4 * p ^ 2 *
            ((radCut R' R x) ^ 2 * vortPhi p (2 * K) (vort_r (x, t)) + 1))
          B' volume :=
        ((hint_cut.mono_set hB'_sub_R).add (integrableOn_const (hs := hB'_fin.ne))).const_mul _
      calc ∫ x in B', (vortG p K (vort_r (x, t))) ^ 2
          ≤ ∫ x in B', 4 * p ^ 2 * ((radCut R' R x) ^ 2 *
              vortPhi p (2 * K) (vort_r (x, t)) + 1) :=
            setIntegral_mono_on hG_sq_int hint_rhs hB'_m hpt
        _ = 4 * p ^ 2 * ((∫ x in B', (radCut R' R x) ^ 2 *
              vortPhi p (2 * K) (vort_r (x, t))) + volume.real B') := by
            rw [integral_const_mul, integral_add (hint_cut.mono_set hB'_sub_R)
              (integrableOn_const (hs := hB'_fin.ne)),
              setIntegral_const, smul_eq_mul, mul_one]
        _ ≤ 4 * p ^ 2 * ((∫ x in B_R, (radCut R' R x) ^ 2 *
              vortPhi p (2 * K) (vort_r (x, t))) + V₃) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (setIntegral_mono_set hint_cut (Eventually.of_forall fun _ ↦
                mul_nonneg (sq_nonneg _) (vortPhi_nonneg hp (2 * K) _)) hB'_sub_R.eventuallySubset)
              hvol_le) (by positivity)
        _ ≤ 4 * p ^ 2 * (B + V₃) :=
            mul_le_mul_of_nonneg_left (add_le_add ht_t le_rfl) (by positivity)
    have hgrad_le_D : ∑ j : Fin 3, ∫ x in B',
        (fderiv ℝ (fun y ↦ vortG p K (vort_r (y, t))) x
        (single j 1)) ^ 2 ≤ D t := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hfd_eq (x : Vec3) :
          (fderiv ℝ (fun y ↦ vortG p K (vort_r (y, t))) x (single j 1)) ^ 2 =
          vortHWeight p K (vort_r (x, t)) *
            (sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j (x, t)) ^ 2 := by
        have hg1 := hasDerivAt_vortG p K (vort_r (x, t))
        have hg2 := ((hωr_cd.differentiable (by simp) x).hasFDerivAt)
        have hcomp := (hg1.comp_hasFDerivAt x hg2).fderiv
        change fderiv ℝ (fun y ↦ vortG p K (vort_r (y, t))) x = _ at hcomp
        rw [hcomp, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hd_eq : fderiv ℝ (fun y ↦ vort_r (y, t)) x (single j 1) =
            sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j (x, t) := by
          rw [sliceConvDeriv_apply, hωr_eq]
        rw [hd_eq, mul_pow, Real.sq_sqrt (vortHWeight_nonneg hp K _)]
      have hpt_j (x : Vec3) (hx : x ∈ B') :
          (fderiv ℝ (fun y ↦ vortG p K (vort_r (y, t))) x (single j 1)) ^ 2 ≤
            grad_term j (x, t) := by
        rw [hfd_eq x]
        have hcut : radCut R' R x = 1 :=
          radCut_eq_one_of_mem_ball hR'_pos.le hRR' hx
        dsimp only [grad_term]
        rw [hcut, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_right (vortHWeight_le_two_mul hp hK _) (sq_nonneg _)
      have hint_lhs : IntegrableOn
          (fun x ↦ (fderiv ℝ (fun y ↦ vortG p K (vort_r (y, t))) x
            (single j 1)) ^ 2) B' volume :=
        (((((hφ_cd.fderiv_right (m := 0) le_rfl).continuous.clm_apply continuous_const).pow
          2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Vec3) R')).mono_set
          (by dsimp only [B']; rw [euclidBall_def]; exact ball_subset_closedBall))
      have hint_rhs : IntegrableOn (fun x ↦ grad_term j (x, t)) B_R volume := by
        have hcont : Continuous (fun x ↦ grad_term j (x, t)) := by
          have hd_eq (x : Vec3) :
              sliceConvDeriv (euclidBall 0 (3 / 4)) (spatialBump hr) vort j (x, t) =
                fderiv ℝ (fun y ↦ vort_r (y, t)) x (single j 1) := by
            rw [sliceConvDeriv_apply, hωr_eq]
          dsimp only [grad_term]
          simp_rw [hd_eq]
          exact ((((contDiff_radCut R' R).pow 2).continuous).mul
            ((contDiff_vortHWeight p (2 * K)).continuous.comp hωr_cd.continuous)).mul
            (((hωr_cd.fderiv_right (m := 0) (by simp)).continuous.clm_apply
              continuous_const).pow 2)
        exact (hcont.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : Vec3) R)).mono_set
          (by dsimp only [B_R]; rw [euclidBall_def]; exact ball_subset_closedBall)
      calc ∫ x in B', (fderiv ℝ (fun y ↦ vortG p K (vort_r (y, t))) x (single j 1)) ^ 2
          ≤ ∫ x in B', grad_term j (x, t) := setIntegral_mono_on hint_lhs
              (hint_rhs.mono_set hB'_sub_R)
              hB'_m hpt_j
        _ ≤ ∫ x in B_R, grad_term j (x, t) := setIntegral_mono_set hint_rhs
              (Eventually.of_forall fun _ ↦
                mul_nonneg (mul_nonneg (sq_nonneg _) (vortHWeight_nonneg hp (2 * K) _))
                  (sq_nonneg _)) hB'_sub_R.eventuallySubset
    have hL2_nn : 0 ≤ ∫ x in B', (vortG p K (vort_r (x, t))) ^ 2 :=
      setIntegral_nonneg hB'_m fun _ _ ↦ sq_nonneg _
    have hBV_nn : 0 ≤ 4 * p ^ 2 * (B + V₃) := by
      have : 0 ≤ V₃ := measureReal_nonneg
      positivity
    have hgrad_nn : 0 ≤ ∑ j : Fin 3, ∫ x in B',
        (fderiv ℝ (fun y ↦ vortG p K (vort_r (y, t))) x (single j 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg hB'_m fun _ _ ↦ sq_nonneg _
    refine hsob.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL2_nn hL2_le (by norm_num))
        ballH1L6Const_pos.le)
      (add_le_add hgrad_le_D (mul_le_mul_of_nonneg_left hL2_le (sq_nonneg _)))
      (add_nonneg hgrad_nn (mul_nonneg (sq_nonneg _) hL2_nn))
      (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg hBV_nn _))
  have hfub_G : ∫ z in Q_R', |vortG p K (vort_r z)| ^ (10 / 3 : ℝ) =
      ∫ t in I', ∫ x in B', |vortG p K (vort_r (x, t))| ^ (10 / 3 : ℝ) := by
    rw [hprod_QR', integral_prod_symm _ hG_prod_int]
  have hmaj_int : Integrable (fun t ↦ ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) *
      (D t + R'⁻¹ ^ 2 * (4 * p ^ 2 * (B + V₃)))) (volume.restrict I') :=
    (hD_int.add (integrable_const _)).const_mul _
  have hint_t : ∫ t in I', ∫ x in B', |vortG p K (vort_r (x, t))| ^ (10 / 3 : ℝ) ≤
      ∫ t in I', ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) *
        (D t + R'⁻¹ ^ 2 * (4 * p ^ 2 * (B + V₃))) :=
    integral_mono_ae hG_prod_int.integral_prod_right hmaj_int hmaj_bd
  have hvol_I' : volume.real I' = R' ^ 2 := by
    rw [Measure.real, Real.volume_Ioo, sub_neg_eq_add, zero_add,
      ENNReal.toReal_ofReal (sq_nonneg R')]
  have hcalc : ∫ t in I', ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) *
      (D t + R'⁻¹ ^ 2 * (4 * p ^ 2 * (B + V₃))) ≤
      2 * ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (5 / 3 : ℝ) := by
    have hV₃_nn : 0 ≤ V₃ := measureReal_nonneg
    have hBV_nn : 0 ≤ 4 * p ^ 2 * (B + V₃) := by positivity
    rw [integral_const_mul, integral_add hD_int (integrable_const _), setIntegral_const,
      hvol_I', smul_eq_mul]
    have hinv_cancel :
        R' ^ 2 * (R'⁻¹ ^ 2 * (4 * p ^ 2 * (B + V₃))) = 4 * p ^ 2 * (B + V₃) := by
      field_simp [hR'_pos.ne']
    rw [hinv_cancel]
    have hB_le : B ≤ 4 * p ^ 2 * (B + V₃) := by
      have hp2 : 1 ≤ 4 * p ^ 2 := by nlinarith
      nlinarith
    have hsum_le :
        (∫ t in I', D t) + 4 * p ^ 2 * (B + V₃) ≤ 2 * (4 * p ^ 2 * (B + V₃)) := by
      linarith [hD_tot, hB_le]
    have hexp : (4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) * (4 * p ^ 2 * (B + V₃)) =
        (4 * p ^ 2 * (B + V₃)) ^ (5 / 3 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (4 * p ^ 2 * (B + V₃))]
      rw [← Real.rpow_add_of_nonneg hBV_nn (by norm_num) (by norm_num)]
      norm_num
    calc ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) *
          ((∫ t in I', D t) + 4 * p ^ 2 * (B + V₃))
        ≤ ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) *
            (2 * (4 * p ^ 2 * (B + V₃))) :=
          mul_le_mul_of_nonneg_left hsum_le
            (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg hBV_nn _))
      _ = 2 * ballH1L6Const * ((4 * p ^ 2 * (B + V₃)) ^ (2 / 3 : ℝ) *
            (4 * p ^ 2 * (B + V₃))) := by ring
      _ = 2 * ballH1L6Const * (4 * p ^ 2 * (B + V₃)) ^ (5 / 3 : ℝ) := by rw [hexp]
  exact hfub_G ▸ hint_t.trans hcalc

lemma add_rpow_five_div_three_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (5 / 3 : ℝ) ≤
      (2 : ℝ) ^ (5 / 3 : ℝ) * (a ^ (5 / 3 : ℝ) + b ^ (5 / 3 : ℝ)) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ (5 / 3 : ℝ) ≤ (2 * max a b) ^ (5 / 3 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hm (by norm_num)
  rw [Real.mul_rpow (by norm_num) (le_max_iff.mpr (Or.inl ha))] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    linarith [Real.rpow_nonneg ha (5 / 3 : ℝ)]
  · rw [max_eq_left hba]
    linarith [Real.rpow_nonneg hb (5 / 3 : ℝ)]


end IncompressibleNavierStokes

end
