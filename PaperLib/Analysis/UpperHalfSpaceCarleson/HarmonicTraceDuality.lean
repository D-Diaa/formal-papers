module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.Campanato
public import PaperLib.Analysis.UpperHalfSpaceCarleson.HarmonicScaling
public import PaperLib.Analysis.UpperHalfSpaceCarleson.LittlewoodPaley

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.PeakFunction
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Harmonic Carleson–Campanato Duality Kernel Estimates (`\label{thm:uhc-harmonic-trace}`)

This module establishes the three analytic building blocks underlying the unconditional converse
harmonic Carleson–Campanato trace theorem (`\label{thm:uhc-harmonic-trace}`, Theorem 1 of
Xiao 2015) for every `α ∈ (-1, 1)` on an arbitrary nontrivial finite-dimensional real inner product
space `E`:

1. **`L²` approximate identity on balls**
   (`tendsto_setIntegral_mul_poissonExtension_of_memLp_ball`): for locally `L²`, tail-integrable
   `f` and `g ∈ L²(E)` supported in `B(x₀, r)`,
   `∫_{B(x₀, r)} g(x) P_ε f(x) dx → ∫_E g(x) f(x) dx` as `ε → 0⁺`.
2. **Zero-mean Poisson gradient decay and exterior Carleson integral**
   (`norm_gradient_poissonExtension_zero_mean_le`, `lintegral_exterior_rpow_le`): if `g ∈ L²(E)` is
   supported in `B(x₀, r)` with `∫ g = 0`, then outside `B(x₀, 2r) × (0, 2r)` one has
   `‖∇_{x, t} P_t g(x, t)‖ ≤ C r (‖x - x₀‖ + t)^{-(n + 2)} ∫_{B(x₀, r)} |g|`.
3. **Carleson–Poisson gradient pairing bound**
   (`lintegral_norm_gradient_mul_poissonExtension_le`): for every `v ∈ H^{α, 2}(E × (0, ∞))` and
   zero-mean `g ∈ L²(E)` supported in `B(x₀, r)`,
   `∫_E ∫_0^∞ ‖∇ v(x, t)‖ · ‖∇ P_t g(x, t)‖ · t dt dx ≤ C r^{n/2 + α} ‖v‖_{H^{α, 2}} ‖g‖_{L²}`.

## Main declarations

* `MeasureTheory.tendsto_setIntegral_mul_poissonExtension_of_memLp_ball`.
* `MeasureTheory.norm_gradient_poissonExtension_zero_mean_le`.
* `MeasureTheory.lintegral_norm_gradient_mul_poissonExtension_le`.
-/

@[expose] public section

noncomputable section

open Filter Gradient InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

private lemma withLp_ext_htd {E : Type*} {z w : WithLp 2 (E × ℝ)}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w :=
  (WithLp.equiv 2 (E × ℝ)).injective (Prod.ext h1 h2)

/-! ### 1. Approximate identity, zero-mean Poisson decay, and exterior Carleson pairing -/

section ConverseDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`L²` approximate identity for the Poisson extension** on a ball for locally `L²`,
tail-integrable boundary data: if `f` is locally `L²` on `ball x₀ (2r)` with Poisson tail
integrability and `g ∈ L²(E)` is supported in `ball x₀ r`, then
`∫ x in ball x₀ r, g x * poissonExtension f x ε → ∫ x : E, g x * f x` as `ε → 0⁺`. -/
theorem tendsto_setIntegral_mul_poissonExtension_of_memLp_ball {x₀ : E} {r : ℝ} (hr : 0 < r)
    {f g : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_lp2 : MemLp f 2 (volume.restrict (ball x₀ (2 * r))))
    (hf_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((finrank ℝ E : ℝ) + 1)) * |f y|) volume)
    (hg_lp : MemLp g 2 volume) (hg_supp : ∀ y ∉ ball x₀ r, g y = 0) :
    Tendsto (fun ε : ℝ ↦ ∫ x in ball x₀ r, g x * poissonExtension f x ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : E, g x * f x)) := by
  set n : ℕ := finrank ℝ E
  set B2 : Set E := ball x₀ (2 * r)
  set floc : E → ℝ := B2.indicator f
  set ffar : E → ℝ := B2ᶜ.indicator f
  have hfloc_lp : MemLp floc 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hf_lp2
  have hfloc_tail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |floc y|) volume :=
    hf_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (by linarith [norm_nonneg y] : (1 : ℝ) + ‖y‖ ≠ 0)).aestronglyMeasurable.mul
      hfloc_lp.aestronglyMeasurable.norm)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg y]) _)]
        by_cases hy : y ∈ B2
        · simp [floc, hy]
        · simp only [floc, hy, not_false_eq_true, indicator_of_notMem, abs_zero, mul_zero]
          exact mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg y]) _) (abs_nonneg _))
  have hffar_meas : AEStronglyMeasurable ffar volume := hf_meas.indicator measurableSet_ball.compl
  have hffar_tail : Integrable
      (fun y : E ↦ (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |ffar y|) volume :=
    hf_tail.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (by linarith [norm_nonneg y] : (1 : ℝ) + ‖y‖ ≠ 0)).aestronglyMeasurable.mul
      hffar_meas.norm)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_abs,
          abs_of_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg y]) _)]
        by_cases hy : y ∈ B2ᶜ
        · simp [ffar, hy]
        · simp only [ffar, hy, not_false_eq_true, indicator_of_notMem, abs_zero, mul_zero]
          exact mul_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg y]) _) (abs_nonneg _))
  have hloc_lim : Tendsto (fun ε : ℝ ↦ ∫ x : E, g x * poissonExtension floc x ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : E, g x * f x)) := by
    set G : Lp ℝ 2 (volume : Measure E) := hg_lp.toLp g
    set F : Lp ℝ 2 (volume : Measure E) := hfloc_lp.toLp floc
    set L : E → ℝ := fun z ↦ ⟪G, (volume : Measure E).translateLp 2 (-z) F⟫_ℝ
    have hL_cont : Continuous L :=
      continuous_const.inner
        ((Measure.continuous_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) F).comp continuous_neg)
    have hL_zero : L 0 = ∫ x : E, g x * f x := by
      dsimp only [L]
      rw [neg_zero, Measure.translateLp_zero, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_lp.coeFn_toLp, hfloc_lp.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      by_cases hxB : x ∈ ball x₀ r
      · have hxB2 : x ∈ B2 := ball_subset_ball (by linarith) hxB
        simp [floc, hxB2, mul_comm]
      · simp [hg_supp x hxB]
    have hL_supp : ∀ z : E, 3 * r ≤ ‖z‖ → L z = 0 := fun z hz ↦ by
      dsimp only [L]
      rw [L2.inner_def]
      have hae : (fun x : E ↦ ⟪G x, ((volume : Measure E).translateLp 2 (-z) F) x⟫_ℝ) =ᵐ[volume]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hg_lp.coeFn_toLp, Measure.coeFn_translateLp (mu := volume) (-z) F,
          (quasiMeasurePreserving_add_right volume (-z)).ae hfloc_lp.coeFn_toLp]
          with x hx1 hx2 hx3
        rw [hx1, hx2, Function.comp_apply, hx3, ← sub_eq_add_neg,
          real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
        by_cases hxB : x ∈ ball x₀ r
        · have hxz : x - z ∉ B2 := by
            intro hmem
            have h1 : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hxB
            have h2 : ‖x - z - x₀‖ < 2 * r := by simpa [B2, mem_ball, dist_eq_norm] using hmem
            have h3 : ‖z‖ ≤ ‖x - x₀‖ + ‖x - z - x₀‖ := by
              calc ‖z‖ = ‖(x - x₀) - (x - z - x₀)‖ := by congr 1; abel
                _ ≤ ‖x - x₀‖ + ‖x - z - x₀‖ := norm_sub_le _ _
            linarith
          simp [floc, hxz]
        · simp [hg_supp x hxB]
      exact (integral_congr_ae hae).trans (by simp)
    have hL_int : Integrable L volume := by
      have hind : Integrable ((ball (0 : E) (3 * r)).indicator L) volume :=
        (integrable_indicator_iff measurableSet_ball).mpr
          ((hL_cont.locallyIntegrable.integrableOn_isCompact
            (isCompact_closedBall 0 (3 * r))).mono_set ball_subset_closedBall)
      refine hind.congr (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ ball (0 : E) (3 * r)
      · simp [hz]
      · have hz_ge : 3 * r ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
        simp [hz, hL_supp z hz_ge]
    have hdecay : Tendsto (fun x : E ↦ ‖x‖ ^ n * poissonKernel 1 x)
        (Bornology.cobounded E) (𝓝 0) := by
      set cP : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) * Real.pi ^ (-(((n : ℝ) + 1) / 2))
      have hcP : 0 ≤ cP := mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (Real.rpow_pos_of_pos Real.pi_pos _).le
      have hsq : Tendsto (fun x : E ↦ cP * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)))
          (Bornology.cobounded E) (𝓝 0) := by
        have h1 : Tendsto (fun x : E ↦ ‖x‖ ^ 2 + 1) (Bornology.cobounded E) atTop :=
          (Filter.tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cobounded_atTop (E := E))
            |>.atTop_add tendsto_const_nhds
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1).const_mul cP
      refine squeeze_zero (fun x ↦ mul_nonneg (pow_nonneg (norm_nonneg x) n)
        (poissonKernel_pos one_pos x).le) (fun x ↦ ?_) hsq
      rw [poissonKernel_def, mul_one]
      have hpow_le : (‖x‖ : ℝ) ^ n ≤ (‖x‖ ^ 2 + 1) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast ‖x‖ n]
        calc ‖x‖ ^ (n : ℝ)
          _ = (‖x‖ ^ 2) ^ ((n : ℝ) / 2) := by
              rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]; congr 1; ring
          _ ≤ (‖x‖ ^ 2 + 1) ^ ((n : ℝ) / 2) :=
              Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right zero_le_one) (by positivity)
      calc ‖x‖ ^ n * (cP * (‖x‖ ^ 2 + 1 ^ 2) ^ (-(((n : ℝ) + 1) / 2)))
        _ ≤ (‖x‖ ^ 2 + 1) ^ ((n : ℝ) / 2) *
              (cP * (‖x‖ ^ 2 + 1) ^ (-(((n : ℝ) + 1) / 2))) := by
            rw [one_pow]
            exact mul_le_mul_of_nonneg_right hpow_le
              (mul_nonneg hcP (Real.rpow_nonneg (by positivity) _))
        _ = cP * ((‖x‖ ^ 2 + 1) ^ ((n : ℝ) / 2) *
              (‖x‖ ^ 2 + 1) ^ (-(((n : ℝ) + 1) / 2))) := by ring
        _ = cP * (‖x‖ ^ 2 + 1) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; congr 2; ring
    have hpeak := tendsto_integral_comp_smul_smul_of_integrable (μ := volume)
      (fun x ↦ (poissonKernel_pos one_pos x).le) (integral_poissonKernel one_pos) hdecay
      hL_int hL_cont.continuousAt
    rw [hL_zero] at hpeak
    refine (hpeak.comp tendsto_inv_nhdsGT_zero).congr'
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
    dsimp only [Function.comp_apply]
    have hP_eq (z : E) : (ε⁻¹ ^ finrank ℝ E * poissonKernel 1 (ε⁻¹ • z)) • L z =
        poissonKernel ε z * L z := by
      rw [smul_eq_mul, poissonKernel_scaling hε z, inv_pow, ← Real.rpow_natCast ε (finrank ℝ E),
        Real.rpow_neg hε.le]
    rw [integral_congr_ae (.of_forall hP_eq)]
    have hPε_int : Integrable (poissonKernel ε : E → ℝ) volume := integrable_poissonKernel hε
    let hclm : Lp ℝ 2 (volume : Measure E) →L[ℝ] ℝ := innerSL ℝ G
    have hcomm := hclm.integral_comp_comm
      (TauCeti.integrable_smul_translateLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hPε_int F)
    have hlhs : ∫ z : E, poissonKernel ε z * L z =
        ⟪G, TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (poissonKernel ε) volume F⟫_ℝ := by
      rw [TauCeti.convolutionLp_apply (by norm_num) hPε_int F]
      change (∫ z : E, poissonKernel ε z * L z) =
        hclm (∫ z : E, poissonKernel ε z • (volume : Measure E).translateLp 2 (-z) F)
      rw [← hcomm]
      exact integral_congr_ae (.of_forall fun z ↦ by simp [hclm, L])
    rw [hlhs, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg_lp.coeFn_toLp,
      TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        hPε_int hfloc_lp] with x hx1 hx2
    rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      mul_comm _ (g x)]
    congr 1
    rw [MeasureTheory.convolution_lsmul_swap, poissonExtension_def]
    simp only [smul_eq_mul]
  have hslice_cont {h : E → ℝ} (hh_meas : AEStronglyMeasurable h volume)
      (hh_tail : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |h y|) volume)
      {ε : ℝ} (hε : 0 < ε) : Continuous (fun x : E ↦ poissonExtension h x ε) :=
    (continuousOn_poissonExtension_of_tail hh_meas hh_tail).comp_continuous
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) fun _ ↦ hε
  have hfar_lim : Tendsto (fun ε : ℝ ↦ ∫ x in ball x₀ r, g x * poissonExtension ffar x ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Fact ((volume : Measure E) (ball x₀ r) < ⊤) := ⟨measure_ball_lt_top⟩
    have hg_int : IntegrableOn g (ball x₀ r) volume :=
      (hg_lp.restrict (ball x₀ r)).integrable one_le_two
    set cP : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) * Real.pi ^ (-(((n : ℝ) + 1) / 2))
    have hcP : 0 < cP := mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.rpow_pos_of_pos Real.pi_pos _)
    set M_far : ℝ := ((1 + ‖x₀‖ + 2 * r) / r) ^ ((n : ℝ) + 1)
    have hM_far : 0 < M_far := by positivity
    set K_far : ℝ := cP * M_far *
      (∫ x in ball x₀ r, |g x|) *
      (∫ y : E, (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |ffar y|)
    have hK_nn : 0 ≤ K_far := mul_nonneg (mul_nonneg (mul_nonneg hcP.le hM_far.le)
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _))
      (integral_nonneg fun y ↦ mul_nonneg
        (Real.rpow_nonneg (by linarith [norm_nonneg y]) _) (abs_nonneg _))
    have hzero : Tendsto (fun ε : ℝ ↦ K_far * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul K_far
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_) hzero
    have hpt_far (x : E) (hx : x ∈ ball x₀ r) :
        |poissonExtension ffar x ε| ≤
          cP * M_far * ε * ∫ y : E, (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |ffar y| := by
      have hx_lt : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
      have hint_xy := integrable_poissonKernel_mul_of_tail hffar_meas hffar_tail x hε
      rw [poissonExtension_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_y (y : E) : ‖poissonKernel ε (x - y) * ffar y‖ ≤
          (cP * M_far * ε) * ((1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |ffar y|) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hε _)]
        by_cases hy : y ∈ B2ᶜ
        · have hy_ge : 2 * r ≤ ‖y - x₀‖ := by simpa [B2, mem_ball, dist_eq_norm] using hy
          have hxy_ge : ‖y - x₀‖ / 2 ≤ ‖x - y‖ := by
            have h1 : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
              calc ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
                _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
                _ = ‖x - y‖ + ‖x - x₀‖ := add_comm _ _
            linarith
          have hxy_r : r ≤ ‖x - y‖ := by linarith
          have h1y : 1 + ‖y‖ ≤ ((1 + ‖x₀‖ + 2 * r) / r) * ‖x - y‖ := by
            have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
              calc ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1; abel
                _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
            rw [div_mul_eq_mul_div, le_div_iff₀ hr]
            nlinarith [norm_nonneg x₀]
          have hsq_ge : ‖x - y‖ ≤ Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2) :=
            Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
          have h1y' : 1 + ‖y‖ ≤
              ((1 + ‖x₀‖ + 2 * r) / r) * Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2) :=
            h1y.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
          have hpow := Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg y]) h1y'
            (by linarith [Nat.cast_nonneg (α := ℝ) n] : -((n : ℝ) + 1) ≤ 0)
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            show (1 / 2 : ℝ) * -((n : ℝ) + 1) = -(((n : ℝ) + 1) / 2) by ring] at hpow
          have hpow' : (‖x - y‖ ^ 2 + ε ^ 2) ^ (-(((n : ℝ) + 1) / 2)) ≤
              M_far * (1 + ‖y‖) ^ (-((n : ℝ) + 1)) := by
            have hinv : M_far⁻¹ = ((1 + ‖x₀‖ + 2 * r) / r) ^ (-((n : ℝ) + 1)) := by
              dsimp only [M_far]; rw [← Real.rpow_neg (by positivity)]
            rw [← hinv] at hpow
            exact (inv_mul_le_iff₀ hM_far).mp hpow
          calc poissonKernel ε (x - y) * |ffar y|
            _ = (cP * ε * (‖x - y‖ ^ 2 + ε ^ 2) ^ (-(((n : ℝ) + 1) / 2))) * |ffar y| := by
                rw [poissonKernel_def]
            _ ≤ (cP * ε * (M_far * (1 + ‖y‖) ^ (-((n : ℝ) + 1)))) * |ffar y| :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow' (by positivity)) (abs_nonneg _)
            _ = (cP * M_far * ε) * ((1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |ffar y|) := by ring
        · simp [ffar, hy]
      exact (integral_mono hint_xy.norm (hffar_tail.const_mul _) hdom_y).trans_eq
        (integral_const_mul _ _)
    have hcont_far : ContinuousOn (fun x : E ↦ poissonExtension ffar x ε) (ball x₀ r) :=
      (hslice_cont hffar_meas hffar_tail hε).continuousOn
    have hint_gfar : IntegrableOn (fun x : E ↦ g x * poissonExtension ffar x ε)
        (ball x₀ r) volume := by
      refine (hg_int.norm.mul_const
        (cP * M_far * ε * ∫ y : E, (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |ffar y|)).mono'
        (hg_int.aestronglyMeasurable.mul (hcont_far.aestronglyMeasurable measurableSet_ball)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (g x)]
      exact mul_le_mul_of_nonneg_left (hpt_far x hx) (norm_nonneg _)
    calc ‖∫ x in ball x₀ r, g x * poissonExtension ffar x ε‖
      _ ≤ ∫ x in ball x₀ r, ‖g x * poissonExtension ffar x ε‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in ball x₀ r, |g x| *
            (cP * M_far * ε * ∫ y : E, (1 + ‖y‖) ^ (-((n : ℝ) + 1)) * |ffar y|) := by
          refine setIntegral_mono_on hint_gfar.norm (hg_int.abs.mul_const _) measurableSet_ball
            fun x hx ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hpt_far x hx) (abs_nonneg _)
      _ = K_far * ε := by rw [integral_mul_const]; dsimp only [K_far]; ring
  have hsum := hloc_lim.add hfar_lim
  rw [add_zero] at hsum
  refine hsum.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ ?_)
  have hloc_eq : ∫ x : E, g x * poissonExtension floc x ε =
      ∫ x in ball x₀ r, g x * poissonExtension floc x ε := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (.of_forall fun x ↦ by
      by_cases hx : x ∈ ball x₀ r <;> simp [hx, hg_supp x])
  rw [hloc_eq]
  have : Fact ((volume : Measure E) (ball x₀ r) < ⊤) := ⟨measure_ball_lt_top⟩
  have hg_int : IntegrableOn g (ball x₀ r) volume :=
    (hg_lp.restrict (ball x₀ r)).integrable one_le_two
  have hcont_loc : ContinuousOn (fun x : E ↦ poissonExtension floc x ε) (closedBall x₀ r) :=
    (hslice_cont hfloc_lp.aestronglyMeasurable hfloc_tail hε).continuousOn
  obtain ⟨M_loc, hM_loc⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hcont_loc
  have hint1 : IntegrableOn (fun x : E ↦ g x * poissonExtension floc x ε) (ball x₀ r) volume := by
    refine (hg_int.norm.mul_const M_loc).mono'
      (hg_int.aestronglyMeasurable.mul
        ((hcont_loc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM_loc x (ball_subset_closedBall hx)) (norm_nonneg _)
  have hsplit_f (x : E) : poissonExtension f x ε =
      poissonExtension floc x ε + poissonExtension ffar x ε := by
    rw [poissonExtension_def, poissonExtension_def, poissonExtension_def, ← integral_add
      (integrable_poissonKernel_mul_of_tail hfloc_lp.aestronglyMeasurable hfloc_tail x hε)
      (integrable_poissonKernel_mul_of_tail hffar_meas hffar_tail x hε)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← mul_add]; congr 1
    by_cases hy : y ∈ B2 <;> simp [floc, ffar, hy]
  have hint_tot : IntegrableOn (fun x : E ↦ g x * poissonExtension f x ε) (ball x₀ r) volume := by
    have hcont_tot : ContinuousOn (fun x : E ↦ poissonExtension f x ε) (closedBall x₀ r) :=
      (hslice_cont hf_meas hf_tail hε).continuousOn
    obtain ⟨M_tot, hM_tot⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hcont_tot
    refine (hg_int.norm.mul_const M_tot).mono'
      (hg_int.aestronglyMeasurable.mul
        ((hcont_tot.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM_tot x (ball_subset_closedBall hx)) (norm_nonneg _)
  have hint2 : IntegrableOn (fun x : E ↦ g x * poissonExtension ffar x ε) (ball x₀ r) volume :=
    (hint_tot.sub hint1).congr_fun
      (fun x _ ↦ by dsimp only [Pi.sub_apply]; rw [hsplit_f x]; ring) measurableSet_ball
  rw [← integral_add hint1 hint2]
  exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by rw [hsplit_f x]; ring

/-- **Zero-mean cancellation for the Poisson gradient**: if `φ : E → ℝ` is supported in
`B(x₀, r)`, belongs to `L²(E)`, and satisfies `∫ φ = 0`, then for every `(x, t) ∈ E × (0, ∞)`
outside the Carleson box `B(x₀, 2r) × (0, 2r)`,
`‖∇_{x, t} (P_t φ)(x, t)‖ ≤ C * r * (‖x - x₀‖ + t)^{-(n + 2)} * ∫ y in B(x₀, r), |φ y|`. -/
theorem norm_gradient_poissonExtension_zero_mean_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {x₀ : E} {r : ℝ}, 0 < r → ∀ {φ : E → ℝ}, MemLp φ 2 volume →
      (∀ y ∉ ball x₀ r, φ y = 0) → ∫ y : E, φ y = 0 →
      ∀ (x : E) {t : ℝ}, 0 < t → (x ∉ ball x₀ (2 * r) ∨ 2 * r ≤ t) →
        ‖∇ (toUpperHalfSpace (poissonExtension φ)) (WithLp.toLp 2 (x, t))‖ ≤
          C * r * (‖x - x₀‖ + t) ^ (-((finrank ℝ E : ℝ) + 2)) *
            ∫ y in ball x₀ r, |φ y| := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_norm_fderiv_fderiv_poissonKernel_le (E := E)
  refine ⟨C₂ * (2 : ℝ) ^ (n + 2), by positivity,
    fun {x₀} {r} hr {φ} hφ_lp hφ_supp hφ_zero x {t} ht hext ↦ ?_⟩
  set K : WithLp 2 (E × ℝ) → ℝ := toUpperHalfSpace (fun (w : E) (s : ℝ) ↦ poissonKernel s w)
  have hφ_tail := integrable_poisson_tail_of_memLp_two hφ_lp
  have hφ_int : Integrable φ volume := by
    have : Fact ((volume : Measure E) (ball x₀ r) < ⊤) := ⟨measure_ball_lt_top⟩
    have h1 : IntegrableOn φ (ball x₀ r) volume :=
      (hφ_lp.restrict (ball x₀ r)).integrable one_le_two
    rw [← integrable_indicator_iff measurableSet_ball] at h1
    refine h1.congr (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ r
    · simp [hy]
    · simp [hy, hφ_supp y hy]
  have hfderiv := fderiv_poissonExtension_of_tail hφ_lp.aestronglyMeasurable hφ_tail x ht
  rw [gradient, LinearIsometryEquiv.norm_map, hfderiv]
  set c₀ : WithLp 2 (E × ℝ) →L[ℝ] ℝ := fderiv ℝ K (WithLp.toLp 2 (x - x₀, t))
  have hsub_zero : ∫ y : E, φ y • c₀ = 0 := by
    rw [integral_smul_const, hφ_zero, zero_smul]
  have h1_int : Integrable (fun y : E ↦ φ y • fderiv ℝ K (WithLp.toLp 2 (x - y, t))) volume :=
    integrable_smul_fderiv_poissonKernel_of_tail hφ_lp.aestronglyMeasurable hφ_tail x ht
  have h2_int : Integrable (fun y : E ↦ φ y • c₀) volume := hφ_int.smul_const c₀
  have hint_diff : Integrable (fun y : E ↦
      φ y • (fderiv ℝ K (WithLp.toLp 2 (x - y, t)) - c₀)) volume :=
    (h1_int.sub h2_int).congr (.of_forall fun y ↦ (smul_sub (φ y) _ _).symm)
  have heq_int : ∫ y : E, φ y • fderiv ℝ K (WithLp.toLp 2 (x - y, t)) =
      ∫ y in ball x₀ r, φ y • (fderiv ℝ K (WithLp.toLp 2 (x - y, t)) - c₀) := by
    have h1 : ∫ y : E, φ y • fderiv ℝ K (WithLp.toLp 2 (x - y, t)) =
        ∫ y : E, φ y • (fderiv ℝ K (WithLp.toLp 2 (x - y, t)) - c₀) := by
      simp_rw [smul_sub]
      rw [integral_sub h1_int h2_int, hsub_zero, sub_zero]
    rw [h1, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ r
    · simp [hy]
    · simp [hy, hφ_supp y hy]
  rw [heq_int]
  have hseg_bd (y : E) (hy : y ∈ ball x₀ r) :
      ‖fderiv ℝ K (WithLp.toLp 2 (x - y, t)) - c₀‖ ≤
        C₂ * (2 : ℝ) ^ (n + 2) * r * (‖x - x₀‖ + t) ^ (-(n + 2)) := by
    set z₁ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x - y, t)
    set z₀ : WithLp 2 (E × ℝ) := WithLp.toLp 2 (x - x₀, t)
    have hy_lt : ‖y - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
    have hlow_seg : ∀ w ∈ segment ℝ z₀ z₁,
        (‖x - x₀‖ + t) / 2 ≤ ‖w.fst‖ + t ∧ w.snd = t := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      have h2 : (a • z₀ + b • z₁).snd = t := by
        change a * t + b * t = t
        calc a * t + b * t = (a + b) * t := (add_mul a b t).symm
          _ = 1 * t := by rw [hab]
          _ = t := one_mul t
      refine ⟨?_, h2⟩
      have hfst : (a • z₀ + b • z₁).fst = (x - x₀) - b • (y - x₀) := by
        change a • (x - x₀) + b • (x - y) = (x - x₀) - b • (y - x₀)
        have ha' : a = 1 - b := by linarith
        rw [ha']
        module
      have hb_le : b ≤ 1 := by linarith
      have hby : ‖b • (y - x₀)‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        exact (mul_le_mul_of_nonneg_left hy_lt.le hb).trans (mul_le_of_le_one_left hr.le hb_le)
      have htri : ‖x - x₀‖ - r ≤ ‖(a • z₀ + b • z₁).fst‖ := by
        rw [hfst]
        linarith [norm_sub_norm_le (x - x₀) (b • (y - x₀))]
      rcases hext with hx_out | ht_ge
      · have hx_ge : 2 * r ≤ ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hx_out
        linarith
      · linarith [norm_nonneg (a • z₀ + b • z₁).fst]
    have hmv := (convex_segment z₀ z₁).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ K) (C := C₂ * ((‖x - x₀‖ + t) / 2) ^ (-(n + 2)))
      (fun w hw ↦ by
        have hwt : w ∈ upperHalfSpaceSet E := by
          rw [mem_upperHalfSpaceSet_iff, (hlow_seg w hw).2]; exact ht
        exact ((contDiffOn_poissonKernel.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds hwt))
          |>.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (fun w hw ↦ by
        obtain ⟨hl, hws⟩ := hlow_seg w hw
        have hw_eq : w = WithLp.toLp 2 (w.fst, t) := withLp_ext_htd rfl hws
        rw [hw_eq]
        exact (hbd₂ w.fst ht).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hl
            (by linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)])) hC₂.le))
      (left_mem_segment ℝ z₀ z₁) (right_mem_segment ℝ z₀ z₁)
    have hdist : ‖z₁ - z₀‖ ≤ r := by
      have hz_sub : z₁ - z₀ = WithLp.toLp 2 (x₀ - y, (0 : ℝ)) :=
        withLp_ext_htd (show (x - y) - (x - x₀) = x₀ - y by abel) (sub_self t)
      rw [hz_sub]
      have hsq : ‖WithLp.toLp 2 (x₀ - y, (0 : ℝ))‖ ^ 2 = ‖y - x₀‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [norm_sub_rev]
      nlinarith [norm_nonneg (WithLp.toLp 2 (x₀ - y, (0 : ℝ))), norm_nonneg (y - x₀)]
    calc ‖fderiv ℝ K z₁ - c₀‖
      _ ≤ C₂ * ((‖x - x₀‖ + t) / 2) ^ (-(n + 2)) * ‖z₁ - z₀‖ := hmv
      _ ≤ C₂ * ((‖x - x₀‖ + t) / 2) ^ (-(n + 2)) * r :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = C₂ * (2 : ℝ) ^ (n + 2) * r * (‖x - x₀‖ + t) ^ (-(n + 2)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr zero_le_two),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg]
          ring
  calc ‖∫ y in ball x₀ r, φ y • (fderiv ℝ K (WithLp.toLp 2 (x - y, t)) - c₀)‖
    _ ≤ ∫ y in ball x₀ r, ‖φ y • (fderiv ℝ K (WithLp.toLp 2 (x - y, t)) - c₀)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in ball x₀ r,
          (C₂ * (2 : ℝ) ^ (n + 2) * r * (‖x - x₀‖ + t) ^ (-(n + 2))) * |φ y| := by
        refine setIntegral_mono_on hint_diff.integrableOn.norm
          (hφ_int.integrableOn.abs.const_mul _) measurableSet_ball fun y hy ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hseg_bd y hy) (abs_nonneg _)
    _ = C₂ * (2 : ℝ) ^ (n + 2) * r * (‖x - x₀‖ + t) ^ (-(n + 2)) *
          ∫ y in ball x₀ r, |φ y| := by rw [integral_const_mul]

/-- **Exterior Carleson power integral**: for `α ∈ (-1, 1)`, the exterior integral of
`t^α * (‖x - x₀‖ + t)^{-(n + 2)}` over `((ball x₀ (2r))ᶜ ×ˢ Ioo 0 (2r))` and `univ ×ˢ Ici (2r)`
is bounded by `C(E, α) * r^{α - 1}`. -/
private lemma lintegral_exterior_rpow_le {α : ℝ} (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : E) {r : ℝ}, 0 < r →
      (∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r),
          ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-((finrank ℝ E : ℝ) + 2)))) +
      (∫⁻ x : E, ∫⁻ t in Ici (2 * r),
          ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-((finrank ℝ E : ℝ) + 2)))) ≤
        ENNReal.ofReal (C * r ^ (α - 1)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hbase_int : Integrable (fun y : E ↦ (1 + ‖y‖) ^ (-(n + 2))) volume := by
    have h1 := integrable_norm_add_rpow_neg (E := E) one_pos
    refine h1.mono' (((continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (by positivity : (1 : ℝ) + ‖y‖ ≠ 0)).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), add_comm (1 : ℝ) ‖y‖]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg y]) (by linarith)
  set I₀ : ℝ := ∫ y : E, (1 + ‖y‖) ^ (-(n + 2))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  set C₀ : ℝ := I₀ * 2 ^ finrank ℝ E * ((2 : ℝ) ^ (α + 1) / (α + 1)) +
    I₀ * ((2 : ℝ) ^ (α - 1) / (1 - α)) + 1
  have hC₀_pos : 0 < C₀ := by
    have h1 : 0 < α + 1 := by linarith
    have h2 : 0 < 1 - α := by linarith
    positivity
  refine ⟨C₀, hC₀_pos, fun x₀ {r} hr ↦ ?_⟩
  have hpiece1 : ∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r),
        ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) ≤
      ENNReal.ofReal (I₀ * 2 ^ finrank ℝ E * ((2 : ℝ) ^ (α + 1) / (α + 1)) * r ^ (α - 1)) := by
    have ht_int : ∫⁻ t in Ioo (0 : ℝ) (2 * r), ENNReal.ofReal (t ^ α) =
        ENNReal.ofReal ((2 * r) ^ (α + 1) / (α + 1)) := by
      have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ α) (Ioo 0 (2 * r)) volume :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff (by positivity : 0 < 2 * r)).mpr hα_gt
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le α),
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * r),
        integral_rpow (Or.inl hα_gt), Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]
    have hpt_x (x : E) (hx : x ∈ (ball x₀ (2 * r))ᶜ) :
        ∫⁻ t in Ioo (0 : ℝ) (2 * r), ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) ≤
          ENNReal.ofReal (r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2))) *
            ENNReal.ofReal ((2 * r) ^ (α + 1) / (α + 1)) := by
      have hx_ge : 2 * r ≤ ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hx
      calc ∫⁻ t in Ioo (0 : ℝ) (2 * r), ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2)))
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) (2 * r),
              ENNReal.ofReal (r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2))) *
                ENNReal.ofReal (t ^ α) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
            have ht0 : 0 < t := ht.1
            have hlow : r * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ≤ ‖x - x₀‖ + t := by
              rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * r)]
              have hmul : r * ((2 * r)⁻¹ * ‖x - x₀‖) = ‖x - x₀‖ / 2 := by field_simp
              linarith
            have hpow : (‖x - x₀‖ + t) ^ (-(n + 2)) ≤
                r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2)) :=
              (Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)).trans_eq
                (Real.mul_rpow hr.le (by positivity))
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal
              ((mul_comm (t ^ α) _).trans_le
                (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht0.le α)))
        _ = ENNReal.ofReal (r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2))) *
              ∫⁻ t in Ioo (0 : ℝ) (2 * r), ENNReal.ofReal (t ^ α) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = _ := by rw [ht_int]
    have hint_tr : Integrable (fun x : E ↦
        r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2))) volume :=
      ((hbase_int.comp_smul (inv_ne_zero (by positivity : (2 * r) ≠ 0))).comp_sub_right x₀)
        |>.const_mul _
    have hx_int : ∫ x : E, r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2)) =
        I₀ * 2 ^ finrank ℝ E * r ^ (-2 : ℝ) := by
      rw [integral_const_mul, integral_sub_right_eq_self
        (fun z : E ↦ (1 + ‖(2 * r)⁻¹ • z‖) ^ (-(n + 2))) x₀,
        Measure.integral_comp_smul volume (fun z : E ↦ (1 + ‖z‖) ^ (-(n + 2))) (2 * r)⁻¹,
        inv_pow, inv_inv, abs_of_pos (pow_pos (by positivity : 0 < 2 * r) _),
        smul_eq_mul, mul_pow]
      have hrpow : r ^ (-(n + 2)) * r ^ finrank ℝ E = r ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast r (finrank ℝ E), ← Real.rpow_add hr]; congr 1; ring
      calc r ^ (-(n + 2)) * ((2 ^ finrank ℝ E * r ^ finrank ℝ E) * I₀)
        _ = I₀ * 2 ^ finrank ℝ E * (r ^ (-(n + 2)) * r ^ finrank ℝ E) := by ring
        _ = I₀ * 2 ^ finrank ℝ E * r ^ (-2 : ℝ) := by rw [hrpow]
    calc ∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r),
          ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2)))
      _ ≤ ∫⁻ x in (ball x₀ (2 * r))ᶜ,
            ENNReal.ofReal (r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2))) *
              ENNReal.ofReal ((2 * r) ^ (α + 1) / (α + 1)) :=
          setLIntegral_mono' measurableSet_ball.compl hpt_x
      _ ≤ ∫⁻ x : E,
            ENNReal.ofReal (r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2))) *
              ENNReal.ofReal ((2 * r) ^ (α + 1) / (α + 1)) :=
          setLIntegral_le_lintegral _ _
      _ = (∫⁻ x : E, ENNReal.ofReal (r ^ (-(n + 2)) * (1 + ‖(2 * r)⁻¹ • (x - x₀)‖) ^ (-(n + 2)))) *
            ENNReal.ofReal ((2 * r) ^ (α + 1) / (α + 1)) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (I₀ * 2 ^ finrank ℝ E * r ^ (-2 : ℝ)) *
            ENNReal.ofReal ((2 * r) ^ (α + 1) / (α + 1)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_tr (.of_forall fun _ ↦ by positivity),
            hx_int]
      _ = ENNReal.ofReal (I₀ * 2 ^ finrank ℝ E * ((2 : ℝ) ^ (α + 1) / (α + 1)) * r ^ (α - 1)) := by
          have h1 : 0 < α + 1 := by linarith
          rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le]
          congr 1
          have hrpow : r ^ (-2 : ℝ) * r ^ (α + 1) = r ^ (α - 1) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          calc I₀ * 2 ^ finrank ℝ E * r ^ (-2 : ℝ) * ((2 : ℝ) ^ (α + 1) * r ^ (α + 1) / (α + 1))
            _ = I₀ * 2 ^ finrank ℝ E * ((2 : ℝ) ^ (α + 1) / (α + 1)) *
                  (r ^ (-2 : ℝ) * r ^ (α + 1)) := by ring
            _ = _ := by rw [hrpow]
  have hpiece2 : ∫⁻ x : E, ∫⁻ t in Ici (2 * r),
        ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) ≤
      ENNReal.ofReal (I₀ * ((2 : ℝ) ^ (α - 1) / (1 - α)) * r ^ (α - 1)) := by
    have hmeas : AEMeasurable (fun p : E × ℝ ↦
        ENNReal.ofReal (p.2 ^ α * (‖p.1 - x₀‖ + p.2) ^ (-(n + 2))))
        ((volume : Measure E).prod (volume.restrict (Ici (2 * r)))) := by
      have hcont : ContinuousOn (fun p : E × ℝ ↦
          p.2 ^ α * (‖p.1 - x₀‖ + p.2) ^ (-(n + 2))) (Set.univ ×ˢ Ici (2 * r)) := by
        refine (continuousOn_snd.rpow_const fun p hp ↦ Or.inl ?_).mul
          (((continuous_fst.sub continuous_const).norm.continuousOn.add continuousOn_snd).rpow_const
            fun p hp ↦ Or.inl ?_)
        · have hp2 : 2 * r ≤ p.2 := hp.2; exact (by linarith : 0 < p.2).ne'
        · have hp2 : 2 * r ≤ p.2 := hp.2; exact (by linarith [norm_nonneg (p.1 - x₀)] :
            0 < ‖p.1 - x₀‖ + p.2).ne'
      have h1 := (hcont.aestronglyMeasurable
        (μ := (volume : Measure E).prod (volume : Measure ℝ))
        (MeasurableSet.univ.prod measurableSet_Ici)).aemeasurable.ennreal_ofReal
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
    rw [lintegral_lintegral_swap hmeas]
    have hspatial_t (t : ℝ) (ht : t ∈ Ici (2 * r)) :
        ∫⁻ x : E, ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) =
          ENNReal.ofReal (I₀ * t ^ (α - 2)) := by
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
      have hrew (x : E) : t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2)) =
          (t ^ α * t ^ (-(n + 2))) * (1 + ‖t⁻¹ • (x - x₀)‖) ^ (-(n + 2)) := by
        have h1 : ‖x - x₀‖ + t = t * (1 + ‖t⁻¹ • (x - x₀)‖) := by
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht_pos]; field_simp; ring
        rw [h1, Real.mul_rpow ht_pos.le (by positivity), mul_assoc]
      have hint : Integrable (fun x : E ↦ t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) volume :=
        (((hbase_int.comp_smul (inv_ne_zero ht_pos.ne')).comp_sub_right x₀).const_mul _).congr
          (.of_forall fun x ↦ (hrew x).symm)
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg ht_pos.le _)
          (Real.rpow_nonneg (by positivity) _))]
      congr 1
      simp_rw [hrew]
      rw [integral_const_mul, integral_sub_right_eq_self
        (fun z : E ↦ (1 + ‖t⁻¹ • z‖) ^ (-(n + 2))) x₀,
        Measure.integral_comp_smul volume (fun z : E ↦ (1 + ‖z‖) ^ (-(n + 2))) t⁻¹,
        inv_pow, inv_inv, abs_of_pos (pow_pos ht_pos _), smul_eq_mul]
      have htpow : t ^ α * t ^ (-(n + 2)) * t ^ finrank ℝ E = t ^ (α - 2) := by
        rw [← Real.rpow_natCast t (finrank ℝ E), ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
        congr 1; ring
      calc t ^ α * t ^ (-(n + 2)) * (t ^ finrank ℝ E * I₀)
        _ = (t ^ α * t ^ (-(n + 2)) * t ^ finrank ℝ E) * I₀ := by ring
        _ = I₀ * t ^ (α - 2) := by rw [htpow, mul_comm]
    have hcongr := setLIntegral_congr_fun (μ := volume) measurableSet_Ici
      (fun t ht ↦ hspatial_t t ht)
    have hIci_Ioi : (volume : Measure ℝ).restrict (Ici (2 * r)) = volume.restrict (Ioi (2 * r)) :=
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
    rw [hcongr, hIci_Ioi]
    have hint_Ioi : IntegrableOn (fun t : ℝ ↦ I₀ * t ^ (α - 2)) (Ioi (2 * r)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : α - 2 < -1) (by positivity)).const_mul I₀
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := lt_trans (by positivity) ht; positivity),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : α - 2 < -1) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [show α - 2 + 1 = α - 1 by ring,
      show -(2 * r) ^ (α - 1) / (α - 1) = (2 * r) ^ (α - 1) / (1 - α) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring,
      Real.mul_rpow zero_le_two hr.le]
    ring
  calc _ ≤ ENNReal.ofReal (I₀ * 2 ^ finrank ℝ E * ((2 : ℝ) ^ (α + 1) / (α + 1)) * r ^ (α - 1)) +
        ENNReal.ofReal (I₀ * ((2 : ℝ) ^ (α - 1) / (1 - α)) * r ^ (α - 1)) :=
      add_le_add hpiece1 hpiece2
    _ ≤ ENNReal.ofReal (C₀ * r ^ (α - 1)) := by
        have h1 : 0 < α + 1 := by linarith
        have h2 : 0 < 1 - α := by linarith
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr_pos : 0 ≤ r ^ (α - 1) := Real.rpow_nonneg hr.le _
        dsimp [C₀]; nlinarith

/-- **Single-shift Carleson pairing bound**: if `v ∈ H^{α, 2}(E × (0, ∞))` and `g ∈ L²(E)` is
supported in `B(x₀, r)` with `∫ g = 0`, then
`∫_E ∫_{Ioi 0} ‖∇_{x, t} v(x, t)‖ * ‖∇_{x, t} (P_t g)(x, t)‖ * t dt dx`
is at most `C * r^{n/2 + α} * ‖v‖_{H^{α, 2}} * ‖g‖_{L²}`. -/
theorem lintegral_norm_gradient_mul_poissonExtension_le [Nontrivial E] {α : ℝ}
    (hα_gt : -1 < α) (hα_lt : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : E → ℝ → ℝ}, MemHarmonicCarleson α v →
      ∀ {x₀ : E} {r : ℝ}, 0 < r → ∀ {g : E → ℝ}, MemLp g 2 volume →
      (∀ y ∉ ball x₀ r, g y = 0) → ∫ y : E, g y = 0 →
        ∫⁻ p : E × ℝ,
            ENNReal.ofReal (‖∇ (toUpperHalfSpace v) (WithLp.toLp 2 (p.1, p.2))‖ *
              ‖∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))‖ * p.2)
          ∂((volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))) ≤
        ENNReal.ofReal (C * r ^ ((finrank ℝ E : ℝ) / 2 + α) *
          (harmonicCarlesonSeminorm α v).toReal * Real.sqrt (∫ y : E, g y ^ 2)) := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set vB : ℝ := volume.real (ball (0 : E) 1)
  have hvB : 0 < vB :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set V1 : ℝ := volume.real (ball (0 : WithLp 2 (E × ℝ)) 1)
  have hV1 : 0 < V1 := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : WithLp 2 (E × ℝ)) one_pos).ne' measure_ball_lt_top.ne
  set C_int : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * n + 2 * α + 2) / V1)
  obtain ⟨C_zm, hC_zm, hzm_bd⟩ := norm_gradient_poissonExtension_zero_mean_le (E := E)
  obtain ⟨C_ext, hC_ext, hext_bd⟩ := lintegral_exterior_rpow_le (E := E) hα_gt hα_lt
  set C_tent : ℝ := Real.sqrt ((2 : ℝ) ^ (2 * α + n) / 2)
  set C_out : ℝ := C_int * C_zm * C_ext * Real.sqrt vB
  set C_tot : ℝ := C_tent + C_out + 1
  refine ⟨C_tot, by positivity, fun {v} hv {x₀} {r} hr {g} hg_lp hg_supp hg_zero ↦ ?_⟩
  set B : Set E := ball x₀ r
  have hB_meas : MeasurableSet B := measurableSet_ball
  set S : ℝ := (harmonicCarlesonSeminorm α v).toReal
  have hS_nn : 0 ≤ S := ENNReal.toReal_nonneg
  have hS_eq : ENNReal.ofReal S = harmonicCarlesonSeminorm α v := ENNReal.ofReal_toReal hv.2.ne
  set N_sq : ℝ := ∫ y : E, g y ^ 2
  have hN_sq_nn : 0 ≤ N_sq := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_grad (x : E) {t : ℝ} (ht : 0 < t) :
      ‖∇ (toUpperHalfSpace v) (WithLp.toLp 2 (x, t))‖ ≤ C_int * t ^ (α - 1) * S := by
    have h1 := norm_fderiv_upperHalfSpace_le_harmonicCarlesonSeminorm α hv.1 x ht
    rw [← hS_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    rwa [totalGradNormSq_eq_norm_gradient_sq, Real.sqrt_sq (norm_nonneg _)] at h2
  have hg_l1_le : ∫ y in B, |g y| ≤ Real.sqrt (vB * r ^ n) * Real.sqrt N_sq := by
    have hg_abs_lp : MemLp (fun y : E ↦ |g y|) 2 volume := hg_lp.abs
    have h1B_lp : MemLp (B.indicator fun _ : E ↦ (1 : ℝ)) 2 volume :=
      memLp_indicator_const 2 hB_meas.nullMeasurableSet 1 (Or.inr measure_ball_lt_top.ne)
    have hcs := @abs_real_inner_le_norm (Lp ℝ 2 (volume : Measure E)) _ _
      (hg_abs_lp.toLp _) (h1B_lp.toLp _)
    have hinn : ⟪hg_abs_lp.toLp (fun y ↦ |g y|), h1B_lp.toLp (B.indicator fun _ ↦ (1 : ℝ))⟫_ℝ =
        ∫ y in B, |g y| := by
      rw [L2.inner_def]
      have hcongr : (fun y : E ↦ ⟪(hg_abs_lp.toLp (fun z ↦ |g z|)) y,
          (h1B_lp.toLp (B.indicator fun _ ↦ (1 : ℝ))) y⟫_ℝ) =ᵐ[volume]
          B.indicator (fun y ↦ |g y|) := by
        filter_upwards [hg_abs_lp.coeFn_toLp, h1B_lp.coeFn_toLp] with y hy1 hy2
        rw [hy1, hy2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
        by_cases hy : y ∈ B <;> simp [hy]
      rw [integral_congr_ae hcongr, integral_indicator hB_meas]
    have hnorm1 : ‖hg_abs_lp.toLp (fun y ↦ |g y|)‖ = Real.sqrt N_sq := by
      have hsq_eq : ‖hg_abs_lp.toLp (fun y ↦ |g y|)‖ ^ 2 = N_sq := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (hg_abs_lp.coeFn_toLp.mono fun y hy ↦ ?_)
        change ⟪(hg_abs_lp.toLp (fun z ↦ |g z|)) y, (hg_abs_lp.toLp (fun z ↦ |g z|)) y⟫_ℝ = g y ^ 2
        rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq_abs]
      rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
    have hnorm2 : ‖h1B_lp.toLp (B.indicator fun _ ↦ (1 : ℝ))‖ = Real.sqrt (vB * r ^ n) := by
      have hsq_eq : ‖h1B_lp.toLp (B.indicator fun _ ↦ (1 : ℝ))‖ ^ 2 = vB * r ^ n := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hcongr : (fun y : E ↦
            ⟪(h1B_lp.toLp (B.indicator fun _ ↦ (1 : ℝ))) y,
             (h1B_lp.toLp (B.indicator fun _ ↦ (1 : ℝ))) y⟫_ℝ) =ᵐ[volume]
            B.indicator (fun _ ↦ (1 : ℝ)) := by
          filter_upwards [h1B_lp.coeFn_toLp] with y hy
          change ⟪(h1B_lp.toLp _) y, (h1B_lp.toLp _) y⟫_ℝ = _
          rw [hy]; by_cases hyB : y ∈ B <;> simp [hyB]
        rw [integral_congr_ae hcongr, integral_indicator hB_meas, setIntegral_const, smul_eq_mul,
          mul_one, measureReal_def, Measure.addHaar_ball_of_pos volume x₀ hr,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
          mul_comm, Real.rpow_natCast]
      rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _)]
    have hpos_int : 0 ≤ ∫ y in B, |g y| := setIntegral_nonneg hB_meas fun _ _ ↦ abs_nonneg _
    rw [hinn, abs_of_nonneg hpos_int, hnorm1, hnorm2, mul_comm] at hcs
    exact hcs
  set μP : Measure (E × ℝ) := (volume : Measure E).prod (volume.restrict (Ioi (0 : ℝ)))
  have hμP_eq : μP = (volume.prod volume).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) := by
    dsimp [μP]; rw [← Measure.prod_restrict, Measure.restrict_univ]
  set Gg : E × ℝ → WithLp 2 (E × ℝ) :=
    fun p ↦ ∇ (toUpperHalfSpace (poissonExtension g)) (WithLp.toLp 2 (p.1, p.2))
  set Gv : E × ℝ → WithLp 2 (E × ℝ) :=
    fun p ↦ ∇ (toUpperHalfSpace v) (WithLp.toLp 2 (p.1, p.2))
  set H : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖Gv p‖ * ‖Gg p‖ * p.2)
  have hg_harm := isHarmonicOnUpperHalfSpace_poissonExtension_of_tail
    hg_lp.aestronglyMeasurable (integrable_poisson_tail_of_memLp_two hg_lp)
  have hcont_v : ContinuousOn (fun p : E × ℝ ↦ Gv p) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
    hv.1.gradient.continuousOn.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn fun p hp ↦ hp.2
  have hcont_g : ContinuousOn (fun p : E × ℝ ↦ Gg p) (Set.univ ×ˢ Ioi (0 : ℝ)) :=
    hg_harm.gradient.continuousOn.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.continuousOn fun p hp ↦ hp.2
  have hH_meas_on : ∀ {W : Set (E × ℝ)}, MeasurableSet W → W ⊆ Set.univ ×ˢ Ioi (0 : ℝ) →
      AEMeasurable H ((volume.prod volume).restrict W) := fun {W} hW hWsub ↦
    ((((hcont_v.mono hWsub).norm.mul (hcont_g.mono hWsub).norm).mul
      (continuousOn_snd.mono hWsub)).aestronglyMeasurable hW).aemeasurable.ennreal_ofReal
  have hH_meas : AEMeasurable H μP := by
    rw [hμP_eq]; exact hH_meas_on (MeasurableSet.univ.prod measurableSet_Ioi) Subset.rfl
  set T2 : Set (E × ℝ) := ball x₀ (2 * r) ×ˢ Ioo (0 : ℝ) (2 * r)
  set E1 : Set (E × ℝ) := (ball x₀ (2 * r))ᶜ ×ˢ Ioo (0 : ℝ) (2 * r)
  set E2 : Set (E × ℝ) := Set.univ ×ˢ Ici (2 * r)
  have hmT2 : MeasurableSet T2 := measurableSet_ball.prod measurableSet_Ioo
  have hmE1 : MeasurableSet E1 := measurableSet_ball.compl.prod measurableSet_Ioo
  have hmE2 : MeasurableSet E2 := MeasurableSet.univ.prod measurableSet_Ici
  have hcover_ae : H ≤ᵐ[μP] fun p ↦ T2.indicator H p + E1.indicator H p + E2.indicator H p := by
    rw [hμP_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
    have ht0 : 0 < p.2 := hp.2
    by_cases ht2 : p.2 < 2 * r
    · by_cases hx2 : p.1 ∈ ball x₀ (2 * r)
      · have hpT : p ∈ T2 := ⟨hx2, ⟨ht0, ht2⟩⟩
        rw [indicator_of_mem hpT]; exact le_self_add.trans le_self_add
      · have hpE1 : p ∈ E1 := ⟨hx2, ⟨ht0, ht2⟩⟩
        rw [indicator_of_mem hpE1]; exact le_add_self.trans le_self_add
    · have hpE2 : p ∈ E2 := ⟨trivial, not_lt.mp ht2⟩
      rw [indicator_of_mem hpE2]; exact le_add_self
  have hsplit_le : ∫⁻ p, H p ∂μP ≤
      (∫⁻ x in ball x₀ (2 * r), ∫⁻ t in Ioo (0 : ℝ) (2 * r), H (x, t)) +
      ((∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r), H (x, t)) +
       (∫⁻ x : E, ∫⁻ t in Ici (2 * r), H (x, t))) := by
    have h1 := lintegral_mono_ae hcover_ae
    rw [lintegral_add_right' _ (hH_meas.indicator hmE2),
      lintegral_add_right' _ (hH_meas.indicator hmE1),
      lintegral_indicator hmT2, lintegral_indicator hmE1, lintegral_indicator hmE2,
      add_assoc] at h1
    have hrect {A : Set E} {J : Set ℝ} (hA : MeasurableSet A) (hJ : MeasurableSet J)
        (hJsub : J ⊆ Ioi (0 : ℝ)) :
        ∫⁻ p in A ×ˢ J, H p ∂μP = ∫⁻ x in A, ∫⁻ t in J, H (x, t) := by
      have hsub : A ×ˢ J ⊆ Set.univ ×ˢ Ioi (0 : ℝ) := prod_mono (subset_univ _) hJsub
      rw [hμP_eq, Measure.restrict_restrict (hA.prod hJ), inter_eq_self_of_subset_left hsub,
        ← Measure.prod_restrict,
        lintegral_prod _ (by rw [Measure.prod_restrict]; exact hH_meas_on (hA.prod hJ) hsub)]
    rw [hrect measurableSet_ball measurableSet_Ioo Ioo_subset_Ioi_self,
      hrect measurableSet_ball.compl measurableSet_Ioo Ioo_subset_Ioi_self,
      hrect MeasurableSet.univ measurableSet_Ici (Ici_subset_Ioi.mpr (by positivity)),
      Measure.restrict_univ] at h1
    exact h1
  have htent_le : ∫⁻ x in ball x₀ (2 * r), ∫⁻ t in Ioo (0 : ℝ) (2 * r), H (x, t) ≤
      ENNReal.ofReal (C_tent * r ^ (n / 2 + α) * S * Real.sqrt N_sq) := by
    set μT : Measure (E × ℝ) :=
      (volume.restrict (ball x₀ (2 * r))).prod (volume.restrict (Ioo (0 : ℝ) (2 * r)))
    have hμT_eq : μT = (volume.prod volume).restrict T2 := by
      dsimp [μT, T2]; rw [Measure.prod_restrict]
    have hH_meas_T : AEMeasurable H μT := by
      rw [hμT_eq]; exact hH_meas_on hmT2 (prod_mono (subset_univ _) Ioo_subset_Ioi_self)
    have hswap : ∫⁻ x in ball x₀ (2 * r), ∫⁻ t in Ioo (0 : ℝ) (2 * r), H (x, t) =
        ∫⁻ p, H p ∂μT := (lintegral_prod H hH_meas_T).symm
    rw [hswap]
    set Fv : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖Gv p‖ * Real.sqrt p.2)
    set Fg : E × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (‖Gg p‖ * Real.sqrt p.2)
    have hsub_T : T2 ⊆ Set.univ ×ˢ Ioi (0 : ℝ) := prod_mono (subset_univ _) Ioo_subset_Ioi_self
    have hFv_meas : AEMeasurable Fv μT := by
      rw [hμT_eq]
      exact (((hcont_v.mono hsub_T).norm.mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_snd.mono hsub_T))).aestronglyMeasurable
        hmT2).aemeasurable.ennreal_ofReal
    have hFg_meas : AEMeasurable Fg μT := by
      rw [hμT_eq]
      exact (((hcont_g.mono hsub_T).norm.mul
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_snd.mono hsub_T))).aestronglyMeasurable
        hmT2).aemeasurable.ennreal_ofReal
    have hH_prod : H =ᵐ[μT] fun p ↦ Fv p * Fg p := by
      rw [hμT_eq]
      filter_upwards [ae_restrict_mem hmT2] with p hp
      have ht0 : 0 ≤ p.2 := hp.2.1.le
      dsimp only [H, Fv, Fg]
      rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
      congr 1
      calc ‖Gv p‖ * ‖Gg p‖ * p.2
        _ = ‖Gv p‖ * ‖Gg p‖ * (Real.sqrt p.2 * Real.sqrt p.2) := by rw [Real.mul_self_sqrt ht0]
        _ = (‖Gv p‖ * Real.sqrt p.2) * (‖Gg p‖ * Real.sqrt p.2) := by ring
    have hcs_T := ENNReal.lintegral_mul_le_Lp_mul_Lq μT Real.HolderConjugate.two_two
      hFv_meas hFg_meas
    rw [lintegral_congr_ae hH_prod]
    have hFv_sq : ∫⁻ p, Fv p ^ (2 : ℝ) ∂μT ≤
        ENNReal.ofReal ((2 * r) ^ (2 * α + n) * S ^ 2) := by
      have hcongr_v : (fun p : E × ℝ ↦ Fv p ^ (2 : ℝ)) =ᵐ[μT]
          fun p ↦ ENNReal.ofReal (totalGradNormSq v p.1 p.2 * p.2) := by
        rw [hμT_eq]
        filter_upwards [ae_restrict_mem hmT2] with p hp
        have ht0 : 0 ≤ p.2 := hp.2.1.le
        dsimp only [Fv]
        rw [ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
          mul_pow, Real.sq_sqrt ht0, totalGradNormSq_eq_norm_gradient_sq]
      have hmeas_v2 : AEMeasurable
          (fun p : E × ℝ ↦ ENNReal.ofReal (totalGradNormSq v p.1 p.2 * p.2)) μT := by
        rw [hμT_eq]
        exact ((((hcont_v.mono hsub_T).norm.pow 2).congr
          fun p _ ↦ totalGradNormSq_eq_norm_gradient_sq v p.1 p.2).mul
            (continuousOn_snd.mono hsub_T)
          |>.aestronglyMeasurable hmT2).aemeasurable.ennreal_ofReal
      rw [lintegral_congr_ae hcongr_v, lintegral_prod _ hmeas_v2]
      have hcar := le_harmonicCarlesonSeminorm_sq (α := α) (u := v) x₀ (r := 2 * r)
        (by positivity)
      rw [← hS_eq, ← ENNReal.ofReal_pow hS_nn] at hcar
      have hmul := mul_le_mul' (le_refl (ENNReal.ofReal ((2 * r) ^ (2 * α + n)))) hcar
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add (by positivity : 0 < 2 * r), add_neg_cancel, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hmul
      exact hmul
    have hFg_sq : ∫⁻ p, Fg p ^ (2 : ℝ) ∂μT ≤ ENNReal.ofReal ((1 / 2 : ℝ) * N_sq) := by
      have hsub_meas : μT ≤ μP := Measure.prod_mono Measure.restrict_le_self
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
      have hcongr_g : (fun p : E × ℝ ↦ Fg p ^ (2 : ℝ)) =ᵐ[μP]
          fun p ↦ ENNReal.ofReal (totalGradNormSq (poissonExtension g) p.1 p.2 * p.2) := by
        rw [hμP_eq]
        filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with p hp
        have ht0 : 0 ≤ p.2 := le_of_lt hp.2
        dsimp only [Fg]
        rw [ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
          mul_pow, Real.sq_sqrt ht0, totalGradNormSq_eq_norm_gradient_sq]
      calc ∫⁻ p, Fg p ^ (2 : ℝ) ∂μT
        _ ≤ ∫⁻ p, Fg p ^ (2 : ℝ) ∂μP := lintegral_mono' hsub_meas le_rfl
        _ = ∫⁻ p, ENNReal.ofReal (totalGradNormSq (poissonExtension g) p.1 p.2 * p.2) ∂μP :=
            lintegral_congr_ae hcongr_g
        _ = ENNReal.ofReal ((1 / 2 : ℝ) * N_sq) := by
            have hint_g := integrable_totalGradNormSq_poissonExtension_mul hg_lp
            have hval_g := integral_totalGradNormSq_poissonExtension_mul hg_lp
            have hnn_g : 0 ≤ᵐ[μP]
                fun p : E × ℝ ↦ totalGradNormSq (poissonExtension g) p.1 p.2 * p.2 := by
              rw [hμP_eq]
              filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)]
                with p hp
              exact mul_nonneg (totalGradNormSq_nonneg _ _ _) (le_of_lt hp.2)
            rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnn_g,
              integral_prod _ hint_g, hval_g]
    calc ∫⁻ a, Fv a * Fg a ∂μT
      _ ≤ (∫⁻ a, Fv a ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) *
            (∫⁻ a, Fg a ^ (2 : ℝ) ∂μT) ^ (1 / (2 : ℝ)) := hcs_T
      _ ≤ ENNReal.ofReal ((2 * r) ^ (2 * α + n) * S ^ 2) ^ (1 / 2 : ℝ) *
            ENNReal.ofReal ((1 / 2 : ℝ) * N_sq) ^ (1 / 2 : ℝ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hFv_sq (by positivity))
            (ENNReal.rpow_le_rpow hFg_sq (by positivity))
      _ = ENNReal.ofReal (C_tent * r ^ (n / 2 + α) * S * Real.sqrt N_sq) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
          congr 1
          rw [Real.mul_rpow zero_le_two hr.le, Real.sqrt_mul (by positivity),
            Real.sqrt_mul (by positivity), Real.sqrt_sq hS_nn,
            Real.sqrt_mul (by positivity)]
          have hr_sqrt : Real.sqrt (r ^ (2 * α + n)) = r ^ (n / 2 + α) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; congr 1; ring
          have hct : Real.sqrt ((2 : ℝ) ^ (2 * α + n)) * Real.sqrt (1 / 2 : ℝ) = C_tent := by
            dsimp only [C_tent]
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
          rw [hr_sqrt]
          calc Real.sqrt (2 ^ (2 * α + n)) * r ^ (n / 2 + α) * S *
                (Real.sqrt (1 / 2) * Real.sqrt N_sq)
            _ = (Real.sqrt (2 ^ (2 * α + n)) * Real.sqrt (1 / 2)) *
                  r ^ (n / 2 + α) * S * Real.sqrt N_sq := by ring
            _ = C_tent * r ^ (n / 2 + α) * S * Real.sqrt N_sq := by rw [hct]
  have hout_le :
      (∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r), H (x, t)) +
      (∫⁻ x : E, ∫⁻ t in Ici (2 * r), H (x, t)) ≤
        ENNReal.ofReal (C_out * r ^ (n / 2 + α) * S * Real.sqrt N_sq) := by
    set L1g : ℝ := ∫ y in B, |g y|
    have hL1g_nn : 0 ≤ L1g := setIntegral_nonneg hB_meas fun _ _ ↦ abs_nonneg _
    set M_coef : ℝ := C_int * C_zm * r * S * L1g
    have hM_nn : 0 ≤ M_coef := by positivity
    have hpt_ext (x : E) {t : ℝ} (ht : 0 < t) (hext : x ∉ ball x₀ (2 * r) ∨ 2 * r ≤ t) :
        H (x, t) ≤ ENNReal.ofReal M_coef *
          ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) := by
      dsimp only [H]
      rw [← ENNReal.ofReal_mul hM_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := hv_grad x ht
      have h2 := hzm_bd hr hg_lp hg_supp hg_zero x ht hext
      have h3 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 ht.le
      have htpow : t ^ (α - 1) * t = t ^ α := by
        conv_lhs => rhs; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]; congr 1; ring
      refine h4.trans_eq ?_
      dsimp only [M_coef, L1g]
      calc C_int * t ^ (α - 1) * S * (C_zm * r * (‖x - x₀‖ + t) ^ (-(n + 2)) * ∫ y in B, |g y|) * t
        _ = C_int * C_zm * r * S * (∫ y in B, |g y|) *
              ((t ^ (α - 1) * t) * (‖x - x₀‖ + t) ^ (-(n + 2))) := by ring
        _ = _ := by rw [htpow]
    have hE1_le : ∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r), H (x, t) ≤
        ENNReal.ofReal M_coef *
          ∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r),
            ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) := by
      calc ∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r), H (x, t)
        _ ≤ ∫⁻ x in (ball x₀ (2 * r))ᶜ, ENNReal.ofReal M_coef *
              ∫⁻ t in Ioo (0 : ℝ) (2 * r),
                ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) := by
            refine setLIntegral_mono' measurableSet_ball.compl fun x hx ↦ ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ioo fun t ht ↦ hpt_ext x ht.1 (Or.inl hx)
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hE2_le : ∫⁻ x : E, ∫⁻ t in Ici (2 * r), H (x, t) ≤
        ENNReal.ofReal M_coef *
          ∫⁻ x : E, ∫⁻ t in Ici (2 * r),
            ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) := by
      calc ∫⁻ x : E, ∫⁻ t in Ici (2 * r), H (x, t)
        _ ≤ ∫⁻ x : E, ENNReal.ofReal M_coef *
              ∫⁻ t in Ici (2 * r),
                ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))) := by
            refine lintegral_mono fun x ↦ ?_
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact setLIntegral_mono' measurableSet_Ici fun t ht ↦
              hpt_ext x (lt_of_lt_of_le (by positivity) ht) (Or.inr ht)
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc _ ≤ ENNReal.ofReal M_coef *
            ((∫⁻ x in (ball x₀ (2 * r))ᶜ, ∫⁻ t in Ioo (0 : ℝ) (2 * r),
                ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2)))) +
             (∫⁻ x : E, ∫⁻ t in Ici (2 * r),
                ENNReal.ofReal (t ^ α * (‖x - x₀‖ + t) ^ (-(n + 2))))) := by
          rw [mul_add]; exact add_le_add hE1_le hE2_le
      _ ≤ ENNReal.ofReal M_coef * ENNReal.ofReal (C_ext * r ^ (α - 1)) :=
          mul_le_mul' le_rfl (hext_bd x₀ hr)
      _ ≤ ENNReal.ofReal (C_out * r ^ (n / 2 + α) * S * Real.sqrt N_sq) := by
          rw [← ENNReal.ofReal_mul hM_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          have hL1_step : M_coef * (C_ext * r ^ (α - 1)) ≤
              C_int * C_zm * r * S * (Real.sqrt (vB * r ^ n) * Real.sqrt N_sq) *
                (C_ext * r ^ (α - 1)) := by
            dsimp only [M_coef]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_l1_le (by positivity)) (by positivity)
          refine hL1_step.trans_eq ?_
          rw [Real.sqrt_mul hvB.le, show Real.sqrt (r ^ n) = r ^ (n / 2) by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]; congr 1; ring]
          have hrpow : r * r ^ (n / 2) * r ^ (α - 1) = r ^ (n / 2 + α) := by
            conv_lhs => lhs; lhs; rw [← Real.rpow_one r]
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
          dsimp only [C_out]
          calc C_int * C_zm * r * S * (Real.sqrt vB * r ^ (n / 2) * Real.sqrt N_sq) *
                (C_ext * r ^ (α - 1))
            _ = (C_int * C_zm * C_ext * Real.sqrt vB) *
                  (r * r ^ (n / 2) * r ^ (α - 1)) * S * Real.sqrt N_sq := by ring
            _ = _ := by rw [hrpow]
  refine hsplit_le.trans ((add_le_add htent_le hout_le).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfac : 0 ≤ r ^ (n / 2 + α) * S * Real.sqrt N_sq := by positivity
  dsimp only [C_tot]; nlinarith

end ConverseDuality

end MeasureTheory
