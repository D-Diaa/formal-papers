module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesStrip
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Real-Axis Trace Convergence for Compact Beltrami Solutions

This module establishes the averaged `L¹` trace convergence theorem
`Complex.tendsto_avg_fderiv_real_trace`: under the global weighted Wirtinger bounds from
`SemmesWeight`, the global `L²` Beurling identity from `SemmesKernel`, and a four-region
decomposition of `ν := ∂̄ ρ` around the horizontal strip `semmesHorizStrip A σ η`, the averaged
`L¹([-A, A])` distance between `fderiv ℝ ρ (x + σ * ε * I) 1` and `deriv ρ (x : ℂ)` converges
to `0` as `η → 0⁺` for both signs `σ ∈ {1, -1}`.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace ComplexConjugate
open scoped ENNReal NNReal Topology ContDiff

namespace Complex

open PaperLib.Complex

/-! ### 3. Averaged `L¹` Trace Convergence of `∂_x ρ(x ± iε) → deriv ρ x` -/

section RealAxisTrace

/-- Strip integral bound for `semmesBeurlingKernelOp ν S` via Tonelli and the horizontal
Cauchy-squared integral. If `semmesHorizStrip A σ η` lies at distance `≥ d > 0` from `S` and
`|σ * ε - w.im| ≥ c * |w.im|` on `[η, 2η] × S`, then
`η⁻¹ * ∫ z in semmesHorizStrip A σ η, ‖semmesBeurlingKernelOp ν S z‖ ≤`
`c⁻¹ * ∫ w in S, ‖ν w‖ / |w.im|`. -/
private lemma strip_kernel_bound {ν : ℂ → ℂ} {S : Set ℂ} (hSm : MeasurableSet S)
    {A σ η c : ℝ} (hη : 0 < η) (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c)
    (hν_int : Integrable ν volume)
    (hdiv1 : Integrable (fun w : ℂ ↦ ‖ν w‖ / |w.im|) volume)
    {d : ℝ} (hd : 0 < d)
    (hsep : ∀ z ∈ semmesHorizStrip A σ η, ∀ w ∈ S, d ≤ ‖z - w‖)
    (hsep_im : ∀ ε ∈ Icc η (2 * η), ∀ w ∈ S, c * |w.im| ≤ |σ * ε - w.im|) :
    η⁻¹ * ∫ z in semmesHorizStrip A σ η, ‖semmesBeurlingKernelOp ν S z‖ ≤
      c⁻¹ * ∫ w in S, ‖ν w‖ / |w.im| := by
  have hcont : ContinuousOn (semmesBeurlingKernelOp ν S) (semmesHorizStrip A σ η) :=
    continuousOn_semmesBeurlingKernelOp hSm hν_int hd hsep
  have hcomp : IsCompact (semmesHorizStrip A σ η) := by
    rcases hσ with rfl | rfl
    · rw [semmesHorizStrip_eq_preimage_pos]
      exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
        (isCompact_Icc.prod isCompact_Icc)
    · rw [semmesHorizStrip_eq_preimage_neg]
      exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
        (isCompact_Icc.prod isCompact_Icc)
  have hint_strip : IntegrableOn (fun z : ℂ ↦ ‖semmesBeurlingKernelOp ν S z‖)
      (semmesHorizStrip A σ η) volume :=
    hcont.norm.integrableOn_compact hcomp
  rw [← setIntegral_semmesHorizStrip_eq hσ hint_strip]
  let F : ℝ × ℝ → ℝ := fun p ↦ ‖semmesBeurlingKernelOp ν S ((p.2 : ℂ) + ((σ * p.1 : ℝ) : ℂ) * I)‖
  have hF_cont : ContinuousOn F (Icc η (2 * η) ×ˢ Icc (-A) A) := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + ((σ * p.1 : ℝ) : ℂ) * I)
        (Icc η (2 * η) ×ˢ Icc (-A) A) :=
      ((Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst)).mul
          continuous_const)).continuousOn
    have hm : MapsTo (fun p : ℝ × ℝ ↦ (p.2 : ℂ) + ((σ * p.1 : ℝ) : ℂ) * I)
        (Icc η (2 * η) ×ˢ Icc (-A) A) (semmesHorizStrip A σ η) := fun p hp ↦ by
      refine mem_semmesHorizStrip_iff.mpr ⟨by simpa using hp.2, ?_⟩
      have him : ((p.2 : ℂ) + ((σ * p.1 : ℝ) : ℂ) * I).im = σ * p.1 := by simp
      rw [him]
      rcases hσ with rfl | rfl
      · simpa using hp.1
      · simpa [mul_assoc] using hp.1
    exact (hcont.comp hmap hm).norm
  have hF_int : IntegrableOn F (Icc η (2 * η) ×ˢ Icc (-A) A) (volume.prod volume) :=
    hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hF_ofReal : ENNReal.ofReal
      (∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x)) =
      ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ENNReal.ofReal (F (ε, x)) := by
    rw [← setIntegral_prod F hF_int,
      ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← Measure.prod_restrict, lintegral_prod]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (by rw [Measure.prod_restrict]; exact hF_int.aestronglyMeasurable.aemeasurable)
  let K : ℝ → ℝ → ℂ → ℝ≥0∞ := fun ε x w ↦
    ENNReal.ofReal ((‖(x : ℂ) + ((σ * ε : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹)
  have hpt : ∀ ε ∈ Icc η (2 * η), ∀ x ∈ Icc (-A) A,
      ENNReal.ofReal (F (ε, x)) ≤
        ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in S, ‖ν w‖ₑ * K ε x w := by
    intro ε hεm x hxm
    set z : ℂ := (x : ℂ) + ((σ * ε : ℝ) : ℂ) * I
    have hz_mem : z ∈ semmesHorizStrip A σ η := by
      refine mem_semmesHorizStrip_iff.mpr ⟨by simpa [z] using hxm, ?_⟩
      have him : z.im = σ * ε := by simp [z]
      rw [him]
      rcases hσ with rfl | rfl <;> simpa [mul_assoc] using hεm
    have hi := integrable_semmesBeurlingKernelOp_integrand hSm hν_int hd (hsep z hz_mem)
    have hnorm_le : F (ε, x) ≤ Real.pi⁻¹ * ∫ w : ℂ, ‖((z - w) ^ 2)⁻¹ * S.indicator ν w‖ := by
      simp only [F, semmesBeurlingKernelOp_apply]
      rw [norm_mul, norm_neg, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    calc ENNReal.ofReal (F (ε, x))
        ≤ ENNReal.ofReal (Real.pi⁻¹ * ∫ w : ℂ, ‖((z - w) ^ 2)⁻¹ * S.indicator ν w‖) :=
          ENNReal.ofReal_le_ofReal hnorm_le
      _ = ENNReal.ofReal Real.pi⁻¹ *
            ENNReal.ofReal (∫ w : ℂ, ‖((z - w) ^ 2)⁻¹ * S.indicator ν w‖) :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w : ℂ, ‖((z - w) ^ 2)⁻¹ * S.indicator ν w‖ₑ := by
          rw [ofReal_integral_norm_eq_lintegral_eNorm hi]
      _ = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in S, ‖ν w‖ₑ * K ε x w := by
          congr 1
          rw [← lintegral_indicator hSm]
          congr 1; ext w
          by_cases hw : w ∈ S
          · rw [indicator_of_mem hw, indicator_of_mem hw, ← ofReal_norm, norm_mul,
              norm_inv, norm_pow, mul_comm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
          · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero, eNorm_zero]
  have htonelli :
      ENNReal.ofReal (∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x)) ≤
        ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ w in S, ‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w := by
    rw [hF_ofReal]
    calc ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ENNReal.ofReal (F (ε, x))
        ≤ ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A,
            (ENNReal.ofReal Real.pi⁻¹ * ∫⁻ w in S, ‖ν w‖ₑ * K ε x w) := by
          refine setLIntegral_mono' measurableSet_Icc fun ε hεm ↦ ?_
          exact setLIntegral_mono' measurableSet_Icc fun x hxm ↦ hpt ε hεm x hxm
      _ = ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ∫⁻ w in S, ‖ν w‖ₑ * K ε x w := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ w in S, ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ‖ν w‖ₑ * K ε x w := by
          congr 1
          have hsw1 : ∀ ε : ℝ,
              ∫⁻ x in Icc (-A) A, ∫⁻ w in S, ‖ν w‖ₑ * K ε x w =
                ∫⁻ w in S, ∫⁻ x in Icc (-A) A, ‖ν w‖ₑ * K ε x w := fun ε ↦ by
            have hmK : Measurable (fun p : ℝ × ℂ ↦ K ε p.1 p.2) := by
              refine ENNReal.measurable_ofReal.comp ?_
              have hz : Measurable (fun p : ℝ × ℂ ↦
                  (p.1 : ℂ) + ((σ * ε : ℝ) : ℂ) * I - p.2) :=
                ((Complex.continuous_ofReal.measurable.comp measurable_fst).add
                  measurable_const).sub measurable_snd
              exact (hz.norm.pow_const 2).inv
            refine lintegral_lintegral_swap (f := fun x w ↦ ‖ν w‖ₑ * K ε x w) ?_
            change AEMeasurable (fun p : ℝ × ℂ ↦ ‖ν p.2‖ₑ * K ε p.1 p.2) _
            exact (hν_int.aestronglyMeasurable.restrict.eNorm.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd).mul hmK.aemeasurable
          simp_rw [hsw1]
          refine lintegral_lintegral_swap
            (f := fun ε w ↦ ∫⁻ x in Icc (-A) A, ‖ν w‖ₑ * K ε x w) ?_
          change AEMeasurable (fun p : ℝ × ℂ ↦ ∫⁻ x in Icc (-A) A, ‖ν p.2‖ₑ * K p.1 x p.2) _
          refine AEMeasurable.lintegral_prod_right'
            (f := fun q : (ℝ × ℂ) × ℝ ↦ ‖ν q.1.2‖ₑ * K q.1.1 q.2 q.1.2) ?_
          have hq1 : QuasiMeasurePreserving (fun p : (ℝ × ℂ) × ℝ ↦ p.1.2)
              (((volume.restrict (Icc η (2 * η))).prod (volume.restrict S)).prod
                (volume.restrict (Icc (-A) A))) (volume.restrict S) :=
            Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_fst
          have hmK' : Measurable (fun p : (ℝ × ℂ) × ℝ ↦ K p.1.1 p.2 p.1.2) := by
            refine ENNReal.measurable_ofReal.comp ?_
            have hz : Measurable (fun p : (ℝ × ℂ) × ℝ ↦
                (p.2 : ℂ) + ((σ * p.1.1 : ℝ) : ℂ) * I - p.1.2) :=
              ((Complex.continuous_ofReal.measurable.comp measurable_snd).add
                ((Complex.continuous_ofReal.measurable.comp
                  (measurable_const.mul (measurable_fst.comp measurable_fst))).mul
                  measurable_const)).sub (measurable_snd.comp measurable_fst)
            exact (hz.norm.pow_const 2).inv
          exact (hν_int.aestronglyMeasurable.restrict.eNorm.comp_quasiMeasurePreserving hq1).mul
            hmK'.aemeasurable
      _ ≤ ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ w in S, ‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w := by
          gcongr with w
          calc ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, ‖ν w‖ₑ * K ε x w
              = ∫⁻ ε in Icc η (2 * η), ‖ν w‖ₑ * ∫⁻ x in Icc (-A) A, K ε x w := by
                congr 1; ext ε; exact lintegral_const_mul' _ _ eNorm_lt_top.ne
            _ = ‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x in Icc (-A) A, K ε x w :=
                lintegral_const_mul' _ _ eNorm_lt_top.ne
            _ ≤ ‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w := by
                gcongr with ε; exact Measure.restrict_le_self
  have hinner : ∀ᵐ w : ℂ ∂volume.restrict S,
      ENNReal.ofReal Real.pi⁻¹ * (‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w) ≤
        ENNReal.ofReal (c⁻¹ * η) * ENNReal.ofReal (‖ν w‖ / |w.im|) := by
    filter_upwards [ae_restrict_mem hSm, ae_restrict_of_ae ae_im_ne_zero] with w hw hzim
    have him_pos : 0 < |w.im| := abs_pos.mpr hzim
    have hε_bd : ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w ≤
        ENNReal.ofReal (Real.pi * η / (c * |w.im|)) := by
      have h1 : ∀ ε ∈ Icc η (2 * η),
          ∫⁻ x : ℝ, K ε x w ≤ ENNReal.ofReal (Real.pi / (c * |w.im|)) := by
        intro ε hεm
        have hgap : c * |w.im| ≤ |σ * ε - w.im| := hsep_im ε hεm w hw
        have hne : σ * ε ≠ w.im := sub_ne_zero.mp (abs_pos.mp ((mul_pos hc him_pos).trans_le hgap))
        have hI := integrable_and_integral_norm_sub_sq_inv w hne
        have heq : ∫⁻ x : ℝ, K ε x w = ENNReal.ofReal (Real.pi / |σ * ε - w.im|) := by
          rw [← hI.2]
          exact (ofReal_integral_eq_lintegral_ofReal hI.1
            (Eventually.of_forall fun _ ↦ by positivity)).symm
        rw [heq]
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos hc him_pos) hgap)
      calc ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w
          ≤ ∫⁻ _ in Icc η (2 * η), ENNReal.ofReal (Real.pi / (c * |w.im|)) :=
            setLIntegral_mono' measurableSet_Icc h1
        _ = ENNReal.ofReal (Real.pi / (c * |w.im|)) * volume (Icc η (2 * η)) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (Real.pi * η / (c * |w.im|)) := by
            rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    calc ENNReal.ofReal Real.pi⁻¹ * (‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w)
        ≤ ENNReal.ofReal Real.pi⁻¹ * (‖ν w‖ₑ * ENNReal.ofReal (Real.pi * η / (c * |w.im|))) := by
          gcongr
      _ = ENNReal.ofReal (c⁻¹ * η) * ENNReal.ofReal (‖ν w‖ / |w.im|) := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi⁻¹),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ * η)]
          congr 1
          field_simp [Real.pi_pos.ne', hc.ne', him_pos.ne']
  have hfinal : ENNReal.ofReal (∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x)) ≤
      ENNReal.ofReal (c⁻¹ * η * ∫ w in S, ‖ν w‖ / |w.im|) := by
    calc ENNReal.ofReal (∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x))
        ≤ ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ w in S, ‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w := htonelli
      _ = ∫⁻ w in S, ENNReal.ofReal Real.pi⁻¹ *
            (‖ν w‖ₑ * ∫⁻ ε in Icc η (2 * η), ∫⁻ x : ℝ, K ε x w) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ w in S, ENNReal.ofReal (c⁻¹ * η) * ENNReal.ofReal (‖ν w‖ / |w.im|) :=
          lintegral_mono_ae hinner
      _ = ENNReal.ofReal (c⁻¹ * η) * ∫⁻ w in S, ENNReal.ofReal (‖ν w‖ / |w.im|) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (c⁻¹ * η * ∫ w in S, ‖ν w‖ / |w.im|) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hdiv1.integrableOn
            (Eventually.of_forall fun _ ↦ by positivity),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ c⁻¹ * η)]
  have hreal : ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x) ≤
      c⁻¹ * η * ∫ w in S, ‖ν w‖ / |w.im| :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))).mp hfinal
  calc η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A, F (ε, x)
      ≤ η⁻¹ * (c⁻¹ * η * ∫ w in S, ‖ν w‖ / |w.im|) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = c⁻¹ * ∫ w in S, ‖ν w‖ / |w.im| := by field_simp [hη.ne']

/-- Identify an `L^∞` real-line limit `g₀` with `x ↦ deriv ρ (x : ℂ)` a.e. on `[-A, A]` via
ACL horizontal FTC averaged over `ε ∈ [η, 2η]` followed by the Lebesgue differentiation theorem. -/
private lemma ae_eq_deriv_of_tendsto_avg {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hdiff_real : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ))
    {A C_g : ℝ} (hA : 0 < A) {g₀ : ℝ → ℂ}
    (hg₀_meas : Measurable g₀) (hg₀_norm : ∀ x : ℝ, ‖g₀ x‖ ≤ C_g)
    (hg₀_int : IntegrableOn g₀ (Icc (-A) A) volume)
    (hfd_int : ∀ η : ℝ, 0 < η →
      IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1) (semmesHorizStrip A 1 η) volume)
    (hmain_pos : Tendsto (fun η : ℝ ↦ η⁻¹ * ∫ ε in Icc η (2 * η),
        ∫ x in Icc (-A) A, ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 - g₀ x‖)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x : ℝ ∂volume.restrict (Icc (-A) A), g₀ x = deriv (ρ : ℂ → ℂ) (x : ℂ) := by
  have hFTC_eq : ∀ b ∈ Icc (-A) A,
      ρ (b : ℂ) - ρ ((-A : ℝ) : ℂ) = ∫ x in (-A)..b, g₀ x := by
    intro b hb
    have hsub_int : ∫ x in (-A)..b, g₀ x = ∫ x in Icc (-A) b, g₀ x := by
      rw [intervalIntegral.integral_of_le hb.1, ← integral_Icc_eq_integral_Ioc]
    have hdiff_ae := hρ.isQuasiconformalHomeomorphOn.ae_differentiableAt
    have hslice_diff : ∀ᵐ ε : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume,
        DifferentiableAt ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) := by
      have hmp : MeasurePreserving measurableEquivRealProd.symm (volume.prod volume) volume := by
        rw [← Measure.volume_eq_prod]; exact volume_preserving_equiv_real_prod.symm
      have hprod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
          DifferentiableAt ℝ (ρ : ℂ → ℂ) ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
        have h := hmp.quasiMeasurePreserving.ae (by simpa using hdiff_ae)
        filter_upwards [h] with p hp
        rcases p with ⟨x, y⟩
        simpa [measurableEquivRealProd, equivRealProdCLM_symm_apply] using hp
      have hsw : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
          DifferentiableAt ℝ (ρ : ℂ → ℂ) ((p.2 : ℂ) + (p.1 : ℂ) * I) :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
      exact Measure.ae_ae_of_ae_prod hsw
    have havg_eq : ∀ η : ℝ, 0 < η →
        (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
            (ρ ((b : ℂ) + (ε : ℂ) * I) - ρ (((-A : ℝ) : ℂ) + (ε : ℂ) * I)) =
          (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
            ∫ x in Icc (-A) b, fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 := by
      intro η hη
      congr 1
      have ⟨hacl_x, _⟩ := hρ.isQuasiconformalHomeomorphOn.isACLOn (-A) A η (2 * η)
        (by linarith) (by linarith) (subset_univ _)
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have h1 : ∀ᵐ ε : ℝ ∂volume, ε ∈ Icc η (2 * η) →
          AbsolutelyContinuousOnInterval (fun x : ℝ ↦ ρ ((x : ℂ) + (ε : ℂ) * I)) (-A) A :=
        (ae_restrict_iff' measurableSet_Icc).mp hacl_x
      filter_upwards [h1, hslice_diff] with ε hacl hdx hεm
      have hac_b : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ ρ ((x : ℂ) + (ε : ℂ) * I))
          (-A) b :=
        (hacl hεm).mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hb))
      have hftc := hac_b.integral_deriv_eq_sub_of_finiteDimensional
      rw [← hftc, intervalIntegral.integral_of_le hb.1, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [hdx] with x hdiff _
      have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (ε : ℂ) * I) (1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).add_const
          ((ε : ℂ) * I)
      exact (hdiff.hasFDerivAt.comp_hasDerivAt x hline).deriv
    have hlhs_tend : Tendsto (fun η : ℝ ↦ (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
          (ρ ((b : ℂ) + (ε : ℂ) * I) - ρ (((-A : ℝ) : ℂ) + (ε : ℂ) * I)))
        (𝓝[>] 0) (𝓝 (ρ (b : ℂ) - ρ ((-A : ℝ) : ℂ))) := by
      let φ : ℝ → ℂ := fun ε ↦ ρ ((b : ℂ) + (ε : ℂ) * I) - ρ (((-A : ℝ) : ℂ) + (ε : ℂ) * I)
      have hφ_cont : Continuous φ :=
        (ρ.continuous.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).sub
        (ρ.continuous.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)))
      have hφ0 : φ 0 = ρ (b : ℂ) - ρ ((-A : ℝ) : ℂ) := by simp [φ]
      rw [Metric.tendsto_nhds]
      intro ε₀ hε₀
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := 0)))
        (ε₀ / 2) (half_pos hε₀)
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ_pos)] with η ⟨hη_pos, hη_lt⟩
      have hconst_int : ∫ _ in Icc η (2 * η), φ 0 = (η : ℂ) * φ 0 := by
        rw [setIntegral_const, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), Complex.real_smul]
        congr 1; push_cast; ring
      have hint_φ : IntegrableOn φ (Icc η (2 * η)) volume :=
        hφ_cont.continuousOn.integrableOn_compact isCompact_Icc
      have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
      have hsub_eq : (η : ℂ)⁻¹ * (∫ ε in Icc η (2 * η), φ ε) - φ 0 =
          (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η), (φ ε - φ 0) := by
        rw [integral_sub hint_φ (integrableOn_const measure_Icc_lt_top.ne), hconst_int, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hηc, one_mul]
      rw [dist_eq_norm, ← hφ0, hsub_eq, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hη_pos.le]
      have hbound_int : ‖∫ ε in Icc η (2 * η), (φ ε - φ 0)‖ ≤ η * (ε₀ / 2) := by
        have h1 := norm_integral_le_integral_norm (fun ε ↦ φ ε - φ 0)
          (μ := volume.restrict (Icc η (2 * η)))
        have h2 : ∫ ε in Icc η (2 * η), ‖φ ε - φ 0‖ ≤ ∫ _ in Icc η (2 * η), (ε₀ / 2) := by
          refine setIntegral_mono_on (hint_φ.sub (integrableOn_const measure_Icc_lt_top.ne)).norm
            (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc fun ε hεm ↦ ?_
          have hd : dist ε 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_pos.le.trans hεm.1)]
            linarith [hεm.2]
          rw [← dist_eq_norm]
          exact (hδ hd).le
        calc ‖∫ ε in Icc η (2 * η), (φ ε - φ 0)‖
            ≤ ∫ ε in Icc η (2 * η), ‖φ ε - φ 0‖ := h1
          _ ≤ ∫ _ in Icc η (2 * η), (ε₀ / 2) := h2
          _ = η * (ε₀ / 2) := by
              rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
                ENNReal.toReal_ofReal (by linarith)]
              ring
      calc η⁻¹ * ‖∫ ε in Icc η (2 * η), (φ ε - φ 0)‖
          ≤ η⁻¹ * (η * (ε₀ / 2)) := mul_le_mul_of_nonneg_left hbound_int (by positivity)
        _ = ε₀ / 2 := by field_simp [hη_pos.ne']
        _ < ε₀ := half_lt_self hε₀
    have hrhs_tend : Tendsto (fun η : ℝ ↦ (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
          ∫ x in Icc (-A) b, fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1)
        (𝓝[>] 0) (𝓝 (∫ x in Icc (-A) b, g₀ x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmain_pos
      filter_upwards [self_mem_nhdsWithin] with η hη_mem
      have hη_pos : 0 < η := hη_mem
      have hU_vol : volume (semmesHorizStrip A 1 η) = ENNReal.ofReal (2 * A * η) :=
        volume_semmesHorizStrip hA (Or.inl rfl)
      have hfd_intU := hfd_int η hη_pos
      have hsub_rect :
          equivRealProdCLM ⁻¹' (Icc (-A) b ×ˢ Icc η (2 * η)) ⊆ semmesHorizStrip A 1 η := by
        intro z hz; rw [semmesHorizStrip_eq_preimage_pos]
        exact ⟨⟨hz.1.1, hz.1.2.trans hb.2⟩, hz.2⟩
      have hfd_intB : IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1)
          (equivRealProdCLM ⁻¹' (Icc (-A) b ×ˢ Icc η (2 * η))) volume :=
        hfd_intU.mono_set hsub_rect
      have hmp : MeasurePreserving measurableEquivRealProd.symm (volume.prod volume) volume := by
        rw [← Measure.volume_eq_prod]; exact volume_preserving_equiv_real_prod.symm
      have hpre : measurableEquivRealProd.symm ⁻¹'
          (equivRealProdCLM ⁻¹' (Icc (-A) b ×ˢ Icc η (2 * η))) = Icc (-A) b ×ˢ Icc η (2 * η) := by
        ext p; simp [measurableEquivRealProd]
      have hprod_fd : Integrable
          (fun p : ℝ × ℝ ↦ fderiv ℝ (ρ : ℂ → ℂ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1)
          ((volume.restrict (Icc (-A) b)).prod (volume.restrict (Icc η (2 * η)))) := by
        have h := (hmp.integrableOn_comp_preimage
          measurableEquivRealProd.symm.measurableEmbedding).mpr hfd_intB
        rw [hpre] at h
        have h' : IntegrableOn
            (fun p : ℝ × ℝ ↦ fderiv ℝ (ρ : ℂ → ℂ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1)
            (Icc (-A) b ×ˢ Icc η (2 * η)) (volume.prod volume) :=
          h.congr_fun (fun ⟨x, y⟩ _ ↦ by
            simp [measurableEquivRealProd, equivRealProdCLM_symm_apply])
            (measurableSet_Icc.prod measurableSet_Icc)
        rw [IntegrableOn, ← Measure.prod_restrict] at h'
        exact h'
      have hint_ε_fd : IntegrableOn (fun ε : ℝ ↦
            ∫ x in Icc (-A) b, fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1)
          (Icc η (2 * η)) volume :=
        hprod_fd.swap.integral_prod_left
      have hconst_int : ∫ _ in Icc η (2 * η), (∫ x in Icc (-A) b, g₀ x) =
          (η : ℂ) * ∫ x in Icc (-A) b, g₀ x := by
        rw [setIntegral_const, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), Complex.real_smul]
        congr 1; push_cast; ring
      have hg₀_b : IntegrableOn g₀ (Icc (-A) b) volume :=
        hg₀_int.mono_set (Icc_subset_Icc le_rfl hb.2)
      have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
      have hsub_eq : (η : ℂ)⁻¹ * (∫ ε in Icc η (2 * η),
              ∫ x in Icc (-A) b, fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1) -
            ∫ x in Icc (-A) b, g₀ x =
          (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
            ((∫ x in Icc (-A) b, fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1) -
              ∫ x in Icc (-A) b, g₀ x) := by
        rw [integral_sub hint_ε_fd (integrableOn_const measure_Icc_lt_top.ne), hconst_int, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hηc, one_mul]
      rw [hsub_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnorm_le := norm_integral_le_integral_norm
        (fun ε : ℝ ↦ (∫ x in Icc (-A) b, fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1) -
          ∫ x in Icc (-A) b, g₀ x) (μ := volume.restrict (Icc η (2 * η)))
      refine hnorm_le.trans ?_
      have hprod_big : Integrable
          (fun p : ℝ × ℝ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 - g₀ p.1‖)
          ((volume.restrict (Icc (-A) A)).prod (volume.restrict (Icc η (2 * η)))) := by
        have hg₀_U : IntegrableOn (fun z : ℂ ↦ g₀ z.re) (semmesHorizStrip A 1 η) volume := by
          refine (integrableOn_const (C := C_g)
            (by rw [hU_vol]; exact ENNReal.ofReal_ne_top)).mono'
            ((hg₀_meas.comp Complex.continuous_re.measurable).aestronglyMeasurable.restrict)
            (Eventually.of_forall fun z ↦ hg₀_norm z.re)
        have h := (hmp.integrableOn_comp_preimage
          measurableEquivRealProd.symm.measurableEmbedding).mpr ((hfd_intU.sub hg₀_U).norm)
        have hpreA : measurableEquivRealProd.symm ⁻¹' semmesHorizStrip A 1 η =
            Icc (-A) A ×ˢ Icc η (2 * η) := by
          rw [semmesHorizStrip_eq_preimage_pos]; ext p; simp [measurableEquivRealProd]
        rw [hpreA] at h
        have h' : IntegrableOn
            (fun p : ℝ × ℝ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 - g₀ p.1‖)
            (Icc (-A) A ×ˢ Icc η (2 * η)) (volume.prod volume) :=
          h.congr_fun (fun ⟨x, y⟩ _ ↦ by
            simp [measurableEquivRealProd, equivRealProdCLM_symm_apply])
            (measurableSet_Icc.prod measurableSet_Icc)
        rw [IntegrableOn, ← Measure.prod_restrict] at h'
        exact h'
      have hint_big : IntegrableOn (fun ε : ℝ ↦ ∫ x in Icc (-A) A,
            ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 - g₀ x‖)
          (Icc η (2 * η)) volume :=
        hprod_big.swap.integral_prod_left
      refine integral_mono_ae
        ((hint_ε_fd.sub (integrableOn_const measure_Icc_lt_top.ne)).norm) hint_big ?_
      filter_upwards [hprod_fd.swap.prod_right_ae, hprod_big.swap.prod_right_ae] with ε hε_fd hε_big
      have hε_fd' : IntegrableOn (fun x : ℝ ↦ fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1)
          (Icc (-A) b) volume := hε_fd
      have hε_big' : IntegrableOn (fun x : ℝ ↦
            ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 - g₀ x‖)
          (Icc (-A) A) volume := hε_big
      rw [← integral_sub hε_fd' hg₀_b]
      have h1 := norm_integral_le_integral_norm
        (fun x : ℝ ↦ fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 - g₀ x)
        (μ := volume.restrict (Icc (-A) b))
      refine h1.trans ?_
      exact setIntegral_mono_set hε_big' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun x hx ↦ ⟨hx.1, hx.2.trans hb.2⟩)
    rw [hsub_int]
    have hcongr : Tendsto (fun η : ℝ ↦ (η : ℂ)⁻¹ * ∫ ε in Icc η (2 * η),
          ∫ x in Icc (-A) b, fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1)
        (𝓝[>] 0) (𝓝 (ρ (b : ℂ) - ρ ((-A : ℝ) : ℂ))) :=
      hlhs_tend.congr' (by filter_upwards [self_mem_nhdsWithin] with η hη; exact havg_eq η hη)
    exact tendsto_nhds_unique hcongr hrhs_tend
  have hii : IntervalIntegrable g₀ volume (-A) A :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hg₀_int.mono_set Ioc_subset_Icc_self)
  have hldt := hii.ae_hasDerivAt_integral
  have hne_l : ∀ᵐ x : ℝ ∂volume, x ≠ -A := by simp [ae_iff]
  have hne_r : ∀ᵐ x : ℝ ∂volume, x ≠ A := by simp [ae_iff]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hldt, hne_l, hne_r] with x hx hxl hxr hxm
  have hx_open : x ∈ Ioo (-A) A :=
    ⟨lt_of_le_of_ne hxm.1 hxl.symm, lt_of_le_of_ne hxm.2 hxr⟩
  have hx_u : x ∈ uIcc (-A) A := by rwa [uIcc_of_le (by linarith)]
  have hda_int : HasDerivAt (fun t : ℝ ↦ ∫ s in (-A)..t, g₀ s) (g₀ x) x :=
    hx hx_u (-A) left_mem_uIcc
  have hev : (fun t : ℝ ↦ ∫ s in (-A)..t, g₀ s) =ᶠ[𝓝 x]
      fun t : ℝ ↦ ρ (t : ℂ) - ρ ((-A : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_open] with t ht
    exact (hFTC_eq t (Ioo_subset_Icc_self ht)).symm
  have hda1 : HasDerivAt (fun t : ℝ ↦ ρ (t : ℂ) - ρ ((-A : ℝ) : ℂ)) (g₀ x) x :=
    hda_int.congr_of_eventuallyEq hev.symm
  have hda2 : HasDerivAt (fun t : ℝ ↦ ρ (t : ℂ) - ρ ((-A : ℝ) : ℂ))
      (deriv (ρ : ℂ → ℂ) (x : ℂ)) x := by
    have h1 : HasDerivAt (ρ : ℂ → ℂ) (deriv (ρ : ℂ → ℂ) (x : ℂ)) (x : ℂ) :=
      (hdiff_real x).hasDerivAt
    exact (h1.comp_ofReal).sub_const (ρ ((-A : ℝ) : ℂ))
  exact hda1.unique hda2

/-- **Averaged `L¹` trace convergence of `∂_x ρ(x ± iε) → deriv ρ x`**: for a compactly supported
`k`-Beltrami solution `ρ` satisfying uniform singular TWB integrability, Gehring reverse Hölder,
weak quasisymmetry, Lipschitz regularity along `ℝ`, and complex differentiability everywhere on `ℝ`,
the vertical-averaged `L¹([-A, A])` distance between the horizontal partial derivative
`fderiv ℝ ρ (x + σ * ε * I) 1` and the real-axis complex derivative `deriv ρ (x : ℂ)` converges
to `0` as `η → 0⁺` for both signs `σ ∈ {1, -1}`. -/
theorem tendsto_avg_fderiv_real_trace {k p C_G H L : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformSingularTWB μ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ)
    (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|)
    (hdiff_real : ∀ t : ℝ, DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ))
    {A : ℝ} (hA : 0 < A) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Tendsto
      (fun η : ℝ ↦ η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
        ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + ((σ * ε : ℝ) : ℂ) * I) 1 -
          deriv (ρ : ℂ → ℂ) (x : ℂ)‖)
      (𝓝[>] 0) (𝓝 0) := by
  let ν : ℂ → ℂ := planarWirtingerDerivBar (ρ : ℂ → ℂ)
  -- Step 1: Global Beurling `L²` identity, compact support, and weighted bounds.
  obtain ⟨hν_mem2, hdz_mem2, hbeurl_eq⟩ := beurlingL2_planarWirtingerDerivBar_beltrami hρ hG
  obtain ⟨C_W, hCW_pos, hCW1, _, hdiv1_μ, hdiv2_μ⟩ :=
    exists_global_weighted_wirtinger_bounds hρ hTWB hG hH hL hqs hlip
  obtain ⟨R, hR⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' : ℝ := max R 1
  have hν_ae_supp : ∀ᵐ w : ℂ ∂volume, w ∉ closedBall (0 : ℂ) R' → ν w = 0 := by
    filter_upwards [hρ.ae_planarWirtingerDerivBar_eq] with w hbel hw
    have hnot_ts : w ∉ tsupport μ := fun ht ↦
      hw (closedBall_subset_closedBall (le_max_left R 1) (hR ht))
    have hμ0 : μ w = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
    simp [ν, hbel, hμ0]
  have hν_int : Integrable ν volume := by
    have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R')) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
    have h1 : IntegrableOn ν (closedBall (0 : ℂ) R') volume :=
      (hν_mem2.restrict _).integrable one_le_two
    have hind : Integrable ((closedBall (0 : ℂ) R').indicator ν) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr h1
    refine hind.congr ?_
    filter_upwards [hν_ae_supp] with w hw
    by_cases hmem : w ∈ closedBall (0 : ℂ) R'
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem, hw hmem]
  have hdiv1 : Integrable (fun w : ℂ ↦ ‖ν w‖ / |w.im|) volume :=
    hdiv1_μ.congr (hρ.ae_planarWirtingerDerivBar_eq.mono fun w hw ↦ by simp [ν, hw])
  have hdiv2 : Integrable (fun w : ℂ ↦ ‖ν w‖ ^ 2 / |w.im|) volume :=
    hdiv2_μ.congr (hρ.ae_planarWirtingerDerivBar_eq.mono fun w hw ↦ by simp [ν, hw])
  have hν_sing : ∀ t : ℝ,
      Integrable (fun w : ℂ ↦ ‖ν w‖ / (‖w - (t : ℂ)‖ * |w.im|)) volume ∧
        ∫ w : ℂ, ‖ν w‖ / (‖w - (t : ℂ)‖ * |w.im|) ≤ C_W := fun t ↦ by
    obtain ⟨hi, hbd⟩ := hCW1 t
    have hae : (fun w : ℂ ↦ ‖μ w * planarWirtingerDeriv (ρ : ℂ → ℂ) w‖ /
          (‖w - (t : ℂ)‖ * |w.im|)) =ᵐ[volume]
        fun w : ℂ ↦ ‖ν w‖ / (‖w - (t : ℂ)‖ * |w.im|) :=
      hρ.ae_planarWirtingerDerivBar_eq.mono fun w hw ↦ by simp [ν, hw]
    exact ⟨hi.congr hae, (integral_congr_ae hae).symm.le.trans hbd⟩
  -- Step 2: Pointwise identity `fderiv ℝ ρ z 1 = 1 + (∂ρ z - 1) + ν z` everywhere.
  have hfd_eq_wirtinger : ∀ z : ℂ,
      fderiv ℝ (ρ : ℂ → ℂ) z 1 =
        1 + (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) + ν z := fun z ↦ by
    simp only [ν, planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
    ring
  have hfd_eq_beurl : ∀ᵐ z : ℂ ∂volume,
      fderiv ℝ (ρ : ℂ → ℂ) z 1 = 1 + (TauCeti.beurlingL2 ℂ (hν_mem2.toLp ν)) z + ν z := by
    have hcoe : (⇑(TauCeti.beurlingL2 ℂ (hν_mem2.toLp ν))) =ᵐ[volume]
        fun z : ℂ ↦ planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1 := by
      rw [hbeurl_eq]; exact hdz_mem2.coeFn_toLp
    filter_upwards [hcoe] with z hz
    rw [hfd_eq_wirtinger z, hz]
  -- Step 3: Define the trace candidate `g₀ x := 1 - π⁻¹ ∫ ((x - w)²)⁻¹ * ν w`.
  let g₀ : ℝ → ℂ := fun x ↦ 1 - (Real.pi : ℂ)⁻¹ * ∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ν w
  let g_away : ℝ → ℂ → ℂ := fun δ z ↦ 1 + semmesBeurlingKernelOp ν {w : ℂ | δ ≤ |w.im|} z
  have hker_g₀_int : ∀ x : ℝ, Integrable (fun w : ℂ ↦ (((x : ℂ) - w) ^ 2)⁻¹ * ν w) volume := by
    intro x
    obtain ⟨hi, _⟩ := hν_sing x
    refine hi.mono'
      ((((measurable_const.sub measurable_id).pow_const 2).inv).aestronglyMeasurable.mul
        hν_mem2.aestronglyMeasurable) ?_
    filter_upwards [ae_im_ne_zero] with w hzim
    rw [norm_mul, norm_inv, norm_pow, norm_sub_rev (x : ℂ) w]
    have him_le : |w.im| ≤ ‖w - (x : ℂ)‖ := by
      have : (w - (x : ℂ)).im = w.im := by simp
      rw [← this]; exact abs_im_le_norm (w - (x : ℂ))
    have hpos_im : 0 < |w.im| := abs_pos.mpr hzim
    have hpos_n : 0 < ‖w - (x : ℂ)‖ := hpos_im.trans_le him_le
    have hprod : ‖w - (x : ℂ)‖ * |w.im| ≤ ‖w - (x : ℂ)‖ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left him_le hpos_n.le
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hpos_n hpos_im) hprod
  have hg₀_norm : ∀ x : ℝ, ‖g₀ x‖ ≤ 1 + Real.pi⁻¹ * C_W := fun x ↦ by
    obtain ⟨hi, hbd⟩ := hν_sing x
    have h1 : ‖∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ν w‖ ≤ C_W := by
      refine (norm_integral_le_of_norm_le hi ?_).trans hbd
      filter_upwards [ae_im_ne_zero] with w hzim
      rw [norm_mul, norm_inv, norm_pow, norm_sub_rev (x : ℂ) w]
      have him_le : |w.im| ≤ ‖w - (x : ℂ)‖ := by
        have : (w - (x : ℂ)).im = w.im := by simp
        rw [← this]; exact abs_im_le_norm (w - (x : ℂ))
      have hpos_im : 0 < |w.im| := abs_pos.mpr hzim
      have hpos_n : 0 < ‖w - (x : ℂ)‖ := hpos_im.trans_le him_le
      have hprod : ‖w - (x : ℂ)‖ * |w.im| ≤ ‖w - (x : ℂ)‖ ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left him_le hpos_n.le
      rw [mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hpos_n hpos_im) hprod
    calc ‖g₀ x‖ ≤ ‖(1 : ℂ)‖ + ‖(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ν w‖ :=
          norm_sub_le _ _
      _ = 1 + Real.pi⁻¹ * ‖∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ν w‖ := by
          rw [norm_one, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ 1 + Real.pi⁻¹ * C_W := by gcongr
  have hg₀_meas : Measurable g₀ := by
    have hcont_n : ∀ n : ℕ, Continuous (fun x : ℝ ↦ g_away ((n : ℝ) + 1)⁻¹ (x : ℂ)) := fun n ↦ by
      have hSn : MeasurableSet {w : ℂ | ((n : ℝ) + 1)⁻¹ ≤ |w.im|} :=
        (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Ici
      have hsep : ∀ z ∈ {z : ℂ | z.im = 0}, ∀ w ∈ {w : ℂ | ((n : ℝ) + 1)⁻¹ ≤ |w.im|},
          ((n : ℝ) + 1)⁻¹ ≤ ‖z - w‖ := by
        intro z hz w hw
        have hzim : z.im = 0 := hz
        have him : (z - w).im = -w.im := by simp [hzim]
        calc ((n : ℝ) + 1)⁻¹ ≤ |w.im| := hw
          _ = |(z - w).im| := by rw [him, abs_neg]
          _ ≤ ‖z - w‖ := abs_im_le_norm (z - w)
      have hc := continuousOn_semmesBeurlingKernelOp hSn hν_int (by positivity) hsep
      refine continuous_const.add ?_
      rw [continuous_iff_continuousAt]
      intro x
      exact (hc.comp_continuous Complex.continuous_ofReal (fun t ↦ by simp)).continuousAt
    have htend : ∀ x : ℝ,
        Tendsto (fun n : ℕ ↦ g_away ((n : ℝ) + 1)⁻¹ (x : ℂ)) atTop (𝓝 (g₀ x)) := by
      intro x
      have hSn : ∀ n : ℕ, MeasurableSet {w : ℂ | ((n : ℝ) + 1)⁻¹ ≤ |w.im|} := fun n ↦
        (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Ici
      have ht : Tendsto (fun n : ℕ ↦
            ∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ({w : ℂ | ((n : ℝ) + 1)⁻¹ ≤ |w.im|}).indicator ν w)
          atTop (𝓝 (∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ν w)) := by
        refine tendsto_integral_of_dominated_convergence
          (bound := fun w ↦ ‖(((x : ℂ) - w) ^ 2)⁻¹ * ν w‖)
          (fun n ↦ (((measurable_const.sub measurable_id).pow_const 2).inv).aestronglyMeasurable
            |>.mul
            (hν_mem2.aestronglyMeasurable.indicator (hSn n)))
          (hker_g₀_int x).norm
          (fun n ↦ Eventually.of_forall fun w ↦ by
            by_cases hw : ((n : ℝ) + 1)⁻¹ ≤ |w.im|
            · rw [indicator_of_mem hw]
            · rw [indicator_of_notMem hw, mul_zero, norm_zero]; exact norm_nonneg _)
          (by
            filter_upwards [ae_im_ne_zero] with w hzim
            have hpos : 0 < |w.im| := abs_pos.mpr hzim
            obtain ⟨N, hN⟩ := exists_nat_gt |w.im|⁻¹
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop N] with n hn
            have hle : ((n : ℝ) + 1)⁻¹ ≤ |w.im| := by
              have h1 : |w.im|⁻¹ < (n : ℝ) + 1 :=
                hN.trans_le (le_trans (Nat.cast_le.mpr hn) (by linarith))
              exact ((inv_lt_comm₀ (by positivity) hpos).mpr h1).le
            rw [indicator_of_mem hle])
      simpa only [g_away, semmesBeurlingKernelOp_apply, g₀, neg_mul, sub_eq_add_neg] using
        (tendsto_const_nhds (x := (1 : ℂ))).add
          ((tendsto_const_nhds (x := -(Real.pi : ℂ)⁻¹)).mul ht)
    exact measurable_of_tendsto_metrizable (fun n ↦ (hcont_n n).measurable)
      (tendsto_pi_nhds.mpr htend)
  have hg₀_int : IntegrableOn g₀ (Icc (-A) A) volume := by
    refine (integrableOn_const (C := 1 + Real.pi⁻¹ * C_W) measure_Icc_lt_top.ne).mono'
      hg₀_meas.aestronglyMeasurable.restrict (Eventually.of_forall hg₀_norm)
  -- Step 4: Difference `∫_{[-A,A]} ‖g₀ x - g_away δ x‖ ≤ ∫_{|Im|<δ} ‖ν w‖ / |w.im|`.
  have hg₀_sub_away : ∀ {δ : ℝ}, 0 < δ →
      ∫ x in Icc (-A) A, ‖g₀ x - g_away δ (x : ℂ)‖ ≤
        ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| := by
    intro δ hδ
    let S_lt : Set ℂ := {w : ℂ | |w.im| < δ}
    let S_ge : Set ℂ := {w : ℂ | δ ≤ |w.im|}
    have hSlt_m : MeasurableSet S_lt :=
      (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Iio
    have hSge_m : MeasurableSet S_ge :=
      (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Ici
    have hc_away : Continuous (fun x : ℝ ↦ g_away δ (x : ℂ)) := by
      have hsep : ∀ z ∈ {z : ℂ | z.im = 0}, ∀ w ∈ S_ge, δ ≤ ‖z - w‖ := by
        intro z hz w hw
        have hzim : z.im = 0 := hz
        have him : (z - w).im = -w.im := by simp [hzim]
        calc δ ≤ |w.im| := hw
          _ = |(z - w).im| := by rw [him, abs_neg]
          _ ≤ ‖z - w‖ := abs_im_le_norm (z - w)
      have hc := continuousOn_semmesBeurlingKernelOp hSge_m hν_int hδ hsep
      exact continuous_const.add (hc.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp)
    have hint_diff : IntegrableOn (fun x : ℝ ↦ ‖g₀ x - g_away δ (x : ℂ)‖) (Icc (-A) A) volume :=
      (hg₀_int.sub (hc_away.continuousOn.integrableOn_compact isCompact_Icc)).norm
    have hpt_x : ∀ x : ℝ,
        ENNReal.ofReal ‖g₀ x - g_away δ (x : ℂ)‖ ≤
          ENNReal.ofReal Real.pi⁻¹ *
            ∫⁻ w in S_lt, ‖ν w‖ₑ * ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹) := by
      intro x
      have hi_all := hker_g₀_int x
      have hi_ge : Integrable (fun w : ℂ ↦ (((x : ℂ) - w) ^ 2)⁻¹ * S_ge.indicator ν w) volume := by
        refine hi_all.norm.mono'
          ((((measurable_const.sub measurable_id).pow_const 2).inv).aestronglyMeasurable.mul
            (hν_mem2.aestronglyMeasurable.indicator hSge_m)) (Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ S_ge
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw, mul_zero, norm_zero]; exact norm_nonneg _
      have hi_lt : Integrable (fun w : ℂ ↦ (((x : ℂ) - w) ^ 2)⁻¹ * S_lt.indicator ν w) volume := by
        refine hi_all.norm.mono'
          ((((measurable_const.sub measurable_id).pow_const 2).inv).aestronglyMeasurable.mul
            (hν_mem2.aestronglyMeasurable.indicator hSlt_m)) (Eventually.of_forall fun w ↦ ?_)
        by_cases hw : w ∈ S_lt
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw, mul_zero, norm_zero]; exact norm_nonneg _
      have hdiff_x : g₀ x - g_away δ (x : ℂ) =
          -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * S_lt.indicator ν w := by
        dsimp only [g₀, g_away, semmesBeurlingKernelOp_apply]
        have hpart : ∀ w : ℂ,
            (((x : ℂ) - w) ^ 2)⁻¹ * ν w - (((x : ℂ) - w) ^ 2)⁻¹ * S_ge.indicator ν w =
              (((x : ℂ) - w) ^ 2)⁻¹ * S_lt.indicator ν w := fun w ↦ by
          by_cases hw : |w.im| < δ
          · have h1 : w ∈ S_lt := hw
            have h2 : w ∉ S_ge := not_le.mpr hw
            rw [indicator_of_mem h1, indicator_of_notMem h2, mul_zero, sub_zero]
          · have h1 : w ∉ S_lt := hw
            have h2 : w ∈ S_ge := not_lt.mp hw
            rw [indicator_of_notMem h1, indicator_of_mem h2, mul_zero, sub_self]
        calc (1 - (Real.pi : ℂ)⁻¹ * (∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ν w)) -
              (1 + -(Real.pi : ℂ)⁻¹ * (∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * S_ge.indicator ν w))
            = -(Real.pi : ℂ)⁻¹ *
                ((∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * ν w) -
                  (∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * S_ge.indicator ν w)) := by ring
          _ = -(Real.pi : ℂ)⁻¹ *
                ∫ w : ℂ, ((((x : ℂ) - w) ^ 2)⁻¹ * ν w -
                  (((x : ℂ) - w) ^ 2)⁻¹ * S_ge.indicator ν w) := by
              rw [← integral_sub hi_all hi_ge]
          _ = -(Real.pi : ℂ)⁻¹ * ∫ w : ℂ, (((x : ℂ) - w) ^ 2)⁻¹ * S_lt.indicator ν w := by
              congr 2; ext w; exact hpart w
      have hnorm : ‖g₀ x - g_away δ (x : ℂ)‖ ≤
          Real.pi⁻¹ * ∫ w : ℂ, ‖(((x : ℂ) - w) ^ 2)⁻¹ * S_lt.indicator ν w‖ := by
        rw [hdiff_x, norm_mul, norm_neg, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      calc ENNReal.ofReal ‖g₀ x - g_away δ (x : ℂ)‖
          ≤ ENNReal.ofReal (Real.pi⁻¹ * ∫ w : ℂ, ‖(((x : ℂ) - w) ^ 2)⁻¹ * S_lt.indicator ν w‖) :=
            ENNReal.ofReal_le_ofReal hnorm
        _ = ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w : ℂ, ‖(((x : ℂ) - w) ^ 2)⁻¹ * S_lt.indicator ν w‖ₑ := by
            rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_norm_eq_lintegral_eNorm hi_lt]
        _ = ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w in S_lt, ‖ν w‖ₑ * ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹) := by
            congr 1
            rw [← lintegral_indicator hSlt_m]
            congr 1; ext w
            by_cases hw : w ∈ S_lt
            · rw [indicator_of_mem hw, indicator_of_mem hw, ← ofReal_norm, norm_mul,
                norm_inv, norm_pow, mul_comm, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
            · rw [indicator_of_notMem hw, indicator_of_notMem hw, mul_zero, eNorm_zero]
    have hbound_e : ENNReal.ofReal (∫ x in Icc (-A) A, ‖g₀ x - g_away δ (x : ℂ)‖) ≤
        ENNReal.ofReal (∫ w in S_lt, ‖ν w‖ / |w.im|) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_diff
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      have hmK : Measurable (fun p : ℝ × ℂ ↦ ENNReal.ofReal ((‖(p.1 : ℂ) - p.2‖ ^ 2)⁻¹)) :=
        ENNReal.measurable_ofReal.comp
          ((((Complex.continuous_ofReal.measurable.comp measurable_fst).sub
            measurable_snd).norm.pow_const 2).inv)
      calc ∫⁻ x in Icc (-A) A, ENNReal.ofReal ‖g₀ x - g_away δ (x : ℂ)‖
          ≤ ∫⁻ x in Icc (-A) A, ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w in S_lt, ‖ν w‖ₑ * ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹) :=
            setLIntegral_mono' measurableSet_Icc fun x _ ↦ hpt_x x
        _ = ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ x in Icc (-A) A, ∫⁻ w in S_lt, ‖ν w‖ₑ * ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w in S_lt, ∫⁻ x in Icc (-A) A,
                ‖ν w‖ₑ * ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹) := by
            congr 1
            refine lintegral_lintegral_swap ?_
            exact (hν_int.aestronglyMeasurable.restrict.eNorm.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd).mul hmK.aemeasurable
        _ ≤ ENNReal.ofReal Real.pi⁻¹ *
              ∫⁻ w in S_lt, ‖ν w‖ₑ * ∫⁻ x : ℝ, ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹) := by
            gcongr with w
            rw [lintegral_const_mul' _ _ eNorm_lt_top.ne]
            gcongr
            exact Measure.restrict_le_self
        _ = ∫⁻ w in S_lt, ENNReal.ofReal Real.pi⁻¹ *
              (‖ν w‖ₑ * ∫⁻ x : ℝ, ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹)) :=
            (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
        _ ≤ ∫⁻ w in S_lt, ENNReal.ofReal (‖ν w‖ / |w.im|) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_of_ae ae_im_ne_zero] with w hzim
            have hI := integrable_and_integral_norm_sub_sq_inv w (y := 0) (Ne.symm hzim)
            have heq : ∀ x : ℝ, (‖(x : ℂ) - w‖ ^ 2)⁻¹ =
                (‖(x : ℂ) + ((0 : ℝ) : ℂ) * I - w‖ ^ 2)⁻¹ := fun x ↦ by simp
            have hint0 : ∫⁻ x : ℝ, ENNReal.ofReal ((‖(x : ℂ) - w‖ ^ 2)⁻¹) =
                ENNReal.ofReal (Real.pi / |w.im|) := by
              simp_rw [heq]
              rw [← ofReal_integral_eq_lintegral_ofReal hI.1
                (Eventually.of_forall fun _ ↦ by positivity), hI.2]
              simp
            rw [hint0, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
              ← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi⁻¹)]
            refine ENNReal.ofReal_le_ofReal ?_
            have him_pos : 0 < |w.im| := abs_pos.mpr hzim
            field_simp [Real.pi_pos.ne', him_pos.ne']
            exact le_rfl
        _ = ENNReal.ofReal (∫ w in S_lt, ‖ν w‖ / |w.im|) :=
            (ofReal_integral_eq_lintegral_ofReal hdiv1.integrableOn
              (Eventually.of_forall fun _ ↦ by positivity)).symm
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)).mp hbound_e
  -- Step 5: Main quantitative convergence estimate to `g₀` for any sign `τ ∈ {1, -1}`!
  have hmain_g₀ : ∀ {τ : ℝ}, (τ = 1 ∨ τ = -1) →
      Tendsto
        (fun η : ℝ ↦ η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
          ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + ((τ * ε : ℝ) : ℂ) * I) 1 - g₀ x‖)
        (𝓝[>] 0) (𝓝 0) := by
    intro τ hτ
    have hquant : ∀ {δ η : ℝ}, 0 < δ → 0 < η → 8 * η ≤ δ →
        η⁻¹ * ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
            ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + ((τ * ε : ℝ) : ℂ) * I) 1 - g₀ x‖ ≤
          2 * A * (Real.pi⁻¹ * (32 * η / δ ^ 3) * (∫ w : ℂ, ‖ν w‖)) +
            6 * (∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im|) +
            Real.sqrt (8 * A) * Real.sqrt (∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ ^ 2 / |w.im|) := by
      intro δ η hδ hη h8η
      set U : Set ℂ := semmesHorizStrip A τ η
      have hUm : MeasurableSet U := measurableSet_semmesHorizStrip A τ η
      have hUvol : volume U = ENNReal.ofReal (2 * A * η) := volume_semmesHorizStrip hA hτ
      have hUfin : volume U ≠ (∞ : ℝ≥0∞) := by rw [hUvol]; exact ENNReal.ofReal_ne_top
      have hUvol_r : (volume U).toReal = 2 * A * η := by
        rw [hUvol, ENNReal.toReal_ofReal (by positivity)]
      -- Integrability of `fderiv ℝ ρ z 1 - g₀ z.re` on `U`.
      have hfd_intU : IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1) U volume := by
        have hfinU : IsFiniteMeasure (volume.restrict U) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hUvol.trans_lt ENNReal.ofReal_lt_top⟩
        have h1 : MemLp (fun z : ℂ ↦ 1 + (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) + ν z) 2
            (volume.restrict U) :=
          ((memLp_const (1 : ℂ)).add (hdz_mem2.restrict U)).add (hν_mem2.restrict U)
        have h2 : IntegrableOn (fun z : ℂ ↦ 1 + (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) + ν z)
            U volume := h1.integrable one_le_two
        exact h2.congr_fun (fun z _ ↦ (hfd_eq_wirtinger z).symm) hUm
      have hg₀_intU : IntegrableOn (fun z : ℂ ↦ g₀ z.re) U volume := by
        refine (integrableOn_const (C := 1 + Real.pi⁻¹ * C_W) hUfin).mono'
          ((hg₀_meas.comp Complex.continuous_re.measurable).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun z ↦ hg₀_norm z.re)
      have hLHS_eq : ∫ ε in Icc η (2 * η), ∫ x in Icc (-A) A,
            ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + ((τ * ε : ℝ) : ℂ) * I) 1 - g₀ x‖ =
          ∫ z in U, ‖fderiv ℝ (ρ : ℂ → ℂ) z 1 - g₀ z.re‖ := by
        have h := setIntegral_semmesHorizStrip_eq (E := ℝ) hτ (hfd_intU.sub hg₀_intU).norm
        convert h using 1
        congr 1; ext ε; congr 1; ext x; simp
      rw [hLHS_eq]
      -- Four disjoint measurable regions covering `ℂ`.
      set S₁ : Set ℂ := {w : ℂ | δ ≤ |w.im|}
      set S₂ : Set ℂ := {w : ℂ | |w.im| ≤ η / 2}
      set S₃ : Set ℂ := {w : ℂ | 4 * η ≤ |w.im| ∧ |w.im| < δ}
      set S₄ : Set ℂ := {w : ℂ | η / 2 < |w.im| ∧ |w.im| < 4 * η}
      have hmS₁ : MeasurableSet S₁ :=
        (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Ici
      have hmS₂ : MeasurableSet S₂ :=
        (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Iic
      have hmS₃ : MeasurableSet S₃ :=
        ((continuous_abs.comp Complex.continuous_im).measurable measurableSet_Ici).inter
          ((continuous_abs.comp Complex.continuous_im).measurable measurableSet_Iio)
      have hmS₄ : MeasurableSet S₄ :=
        ((continuous_abs.comp Complex.continuous_im).measurable measurableSet_Ioi).inter
          ((continuous_abs.comp Complex.continuous_im).measurable measurableSet_Iio)
      let ν₁ := S₁.indicator ν
      let ν₂ := S₂.indicator ν
      let ν₃ := S₃.indicator ν
      let ν₄ := S₄.indicator ν
      have hν₁_m2 : MemLp ν₁ 2 volume := hν_mem2.indicator hmS₁.nullMeasurableSet
      have hν₂_m2 : MemLp ν₂ 2 volume := hν_mem2.indicator hmS₂.nullMeasurableSet
      have hν₃_m2 : MemLp ν₃ 2 volume := hν_mem2.indicator hmS₃.nullMeasurableSet
      have hν₄_m2 : MemLp ν₄ 2 volume := hν_mem2.indicator hmS₄.nullMeasurableSet
      have hsum_ν : ∀ w : ℂ, ν w = ν₁ w + ν₂ w + ν₃ w + ν₄ w := fun w ↦ by
        by_cases h1 : δ ≤ |w.im|
        · have m1 : w ∈ S₁ := h1
          have m2 : w ∉ S₂ := by simp only [S₂, mem_ofPred_eq, not_le]; linarith
          have m3 : w ∉ S₃ := by simp only [S₃, mem_ofPred_eq, not_and, not_lt]; intro _; exact h1
          have m4 : w ∉ S₄ := by simp only [S₄, mem_ofPred_eq, not_and, not_lt]; intro _; linarith
          simp [ν₁, ν₂, ν₃, ν₄, m1, m2, m3, m4]
        · push Not at h1
          by_cases h2 : |w.im| ≤ η / 2
          · have m1 : w ∉ S₁ := not_le.mpr h1
            have m2 : w ∈ S₂ := h2
            have m3 : w ∉ S₃ := by simp only [S₃, mem_ofPred_eq, not_and, not_lt]; intro h; linarith
            have m4 : w ∉ S₄ := by simp only [S₄, mem_ofPred_eq, not_and, not_lt]; intro h; linarith
            simp [ν₁, ν₂, ν₃, ν₄, m1, m2, m3, m4]
          · push Not at h2
            by_cases h3 : 4 * η ≤ |w.im|
            · have m1 : w ∉ S₁ := not_le.mpr h1
              have m2 : w ∉ S₂ := not_le.mpr h2
              have m3 : w ∈ S₃ := ⟨h3, h1⟩
              have m4 : w ∉ S₄ := by
                simp only [S₄, mem_ofPred_eq, not_and, not_lt]; intro _; exact h3
              simp [ν₁, ν₂, ν₃, ν₄, m1, m2, m3, m4]
            · push Not at h3
              have m1 : w ∉ S₁ := not_le.mpr h1
              have m2 : w ∉ S₂ := not_le.mpr h2
              have m3 : w ∉ S₃ := by
                simp only [S₃, mem_ofPred_eq, not_and, not_lt]; intro h; linarith
              have m4 : w ∈ S₄ := ⟨h2, h3⟩
              simp [ν₁, ν₂, ν₃, ν₄, m1, m2, m3, m4]
      have htoLp_sum : hν_mem2.toLp ν =
          hν₁_m2.toLp ν₁ + hν₂_m2.toLp ν₂ + hν₃_m2.toLp ν₃ + hν₄_m2.toLp ν₄ := by
        apply Lp.ext
        filter_upwards [hν_mem2.coeFn_toLp,
          Lp.coeFn_add (hν₁_m2.toLp ν₁ + hν₂_m2.toLp ν₂ + hν₃_m2.toLp ν₃) (hν₄_m2.toLp ν₄),
          Lp.coeFn_add (hν₁_m2.toLp ν₁ + hν₂_m2.toLp ν₂) (hν₃_m2.toLp ν₃),
          Lp.coeFn_add (hν₁_m2.toLp ν₁) (hν₂_m2.toLp ν₂),
          hν₁_m2.coeFn_toLp, hν₂_m2.coeFn_toLp, hν₃_m2.coeFn_toLp, hν₄_m2.coeFn_toLp]
          with w hw ha1 ha2 ha3 h1 h2 h3 h4
        rw [hw, ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, h1, h2, h3, h4]
        exact hsum_ν w
      have hB_sum : (TauCeti.beurlingL2 ℂ (hν_mem2.toLp ν) : ℂ → ℂ) =ᵐ[volume] fun z ↦
          (TauCeti.beurlingL2 ℂ (hν₁_m2.toLp ν₁)) z +
          (TauCeti.beurlingL2 ℂ (hν₂_m2.toLp ν₂)) z +
          (TauCeti.beurlingL2 ℂ (hν₃_m2.toLp ν₃)) z +
          (TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z := by
        rw [htoLp_sum, map_add, map_add, map_add]
        filter_upwards [
          Lp.coeFn_add (TauCeti.beurlingL2 ℂ (hν₁_m2.toLp ν₁) +
            TauCeti.beurlingL2 ℂ (hν₂_m2.toLp ν₂) + TauCeti.beurlingL2 ℂ (hν₃_m2.toLp ν₃))
            (TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)),
          Lp.coeFn_add (TauCeti.beurlingL2 ℂ (hν₁_m2.toLp ν₁) +
            TauCeti.beurlingL2 ℂ (hν₂_m2.toLp ν₂)) (TauCeti.beurlingL2 ℂ (hν₃_m2.toLp ν₃)),
          Lp.coeFn_add (TauCeti.beurlingL2 ℂ (hν₁_m2.toLp ν₁))
            (TauCeti.beurlingL2 ℂ (hν₂_m2.toLp ν₂))] with z ha1 ha2 ha3
        rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply]
      -- Off-support kernel identification for `ν₁`, `ν₂`, `ν₃` on `U`.
      have hU_abs_im : ∀ z ∈ U, η ≤ |z.im| ∧ |z.im| ≤ 2 * η := fun z hz ↦ by
        rcases hτ with rfl | rfl
        · have ⟨h1, h2⟩ := (mem_semmesHorizStrip_iff.mp hz).2; simp only [one_mul] at h1 h2
          rw [abs_of_nonneg (hη.le.trans h1)]; exact ⟨h1, h2⟩
        · have ⟨h1, h2⟩ := (mem_semmesHorizStrip_iff.mp hz).2; simp only [neg_one_mul] at h1 h2
          rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
      have hsep1 : ∀ z ∈ U, ∀ w ∈ S₁, δ / 2 ≤ ‖z - w‖ := fun z hz w hw ↦ by
        have hzim := (hU_abs_im z hz).2
        have : δ / 2 ≤ |z.im - w.im| := by
          have := abs_sub_abs_le_abs_sub w.im z.im
          rw [abs_sub_comm] at this
          have h1 : δ ≤ |w.im| := hw
          linarith
        exact this.trans (by simpa [sub_im] using abs_im_le_norm (z - w))
      have hsep2 : ∀ z ∈ U, ∀ w ∈ S₂, η / 2 ≤ ‖z - w‖ := fun z hz w hw ↦ by
        have hzim := (hU_abs_im z hz).1
        have : η / 2 ≤ |z.im - w.im| := by
          have := abs_sub_abs_le_abs_sub z.im w.im
          have h2 : |w.im| ≤ η / 2 := hw
          linarith
        exact this.trans (by simpa [sub_im] using abs_im_le_norm (z - w))
      have hsep3 : ∀ z ∈ U, ∀ w ∈ S₃, 2 * η ≤ ‖z - w‖ := fun z hz w hw ↦ by
        have hzim := (hU_abs_im z hz).2
        have : 2 * η ≤ |z.im - w.im| := by
          have := abs_sub_abs_le_abs_sub w.im z.im
          rw [abs_sub_comm] at this
          have h3 : 4 * η ≤ |w.im| := hw.1
          linarith
        exact this.trans (by simpa [sub_im] using abs_im_le_norm (z - w))
      have hker1 : (fun z : ℂ ↦ (TauCeti.beurlingL2 ℂ (hν₁_m2.toLp ν₁)) z) =ᵐ[volume.restrict U]
          semmesBeurlingKernelOp ν S₁ := by
        rw [show semmesBeurlingKernelOp ν S₁ = fun z : ℂ ↦ -(Real.pi : ℂ)⁻¹ *
          ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * ν₁ w from funext fun z ↦ semmesBeurlingKernelOp_apply ν S₁ z]
        refine beurlingL2_ae_eq_kernel_off_support hν₁_m2 (S := S₁ ∩ closedBall (0 : ℂ) R')
          (R := R') hUm (half_pos hδ) inter_subset_right ?_ (fun z hz w hw ↦ hsep1 z hz w hw.1)
        filter_upwards [hν_ae_supp] with w hw hnot
        by_cases hm : w ∈ S₁
        · have hb : w ∉ closedBall (0 : ℂ) R' := fun h ↦ hnot ⟨hm, h⟩
          simp [ν₁, hm, hw hb]
        · simp [ν₁, hm]
      have hker2 : (fun z : ℂ ↦ (TauCeti.beurlingL2 ℂ (hν₂_m2.toLp ν₂)) z) =ᵐ[volume.restrict U]
          semmesBeurlingKernelOp ν S₂ := by
        rw [show semmesBeurlingKernelOp ν S₂ = fun z : ℂ ↦ -(Real.pi : ℂ)⁻¹ *
          ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * ν₂ w from funext fun z ↦ semmesBeurlingKernelOp_apply ν S₂ z]
        refine beurlingL2_ae_eq_kernel_off_support hν₂_m2 (S := S₂ ∩ closedBall (0 : ℂ) R')
          (R := R') hUm (half_pos hη) inter_subset_right ?_ (fun z hz w hw ↦ hsep2 z hz w hw.1)
        filter_upwards [hν_ae_supp] with w hw hnot
        by_cases hm : w ∈ S₂
        · have hb : w ∉ closedBall (0 : ℂ) R' := fun h ↦ hnot ⟨hm, h⟩
          simp [ν₂, hm, hw hb]
        · simp [ν₂, hm]
      have hker3 : (fun z : ℂ ↦ (TauCeti.beurlingL2 ℂ (hν₃_m2.toLp ν₃)) z) =ᵐ[volume.restrict U]
          semmesBeurlingKernelOp ν S₃ := by
        rw [show semmesBeurlingKernelOp ν S₃ = fun z : ℂ ↦ -(Real.pi : ℂ)⁻¹ *
          ∫ w : ℂ, ((z - w) ^ 2)⁻¹ * ν₃ w from funext fun z ↦ semmesBeurlingKernelOp_apply ν S₃ z]
        refine beurlingL2_ae_eq_kernel_off_support hν₃_m2 (S := S₃ ∩ closedBall (0 : ℂ) R')
          (R := R') hUm (by linarith) inter_subset_right ?_ (fun z hz w hw ↦ hsep3 z hz w hw.1)
        filter_upwards [hν_ae_supp] with w hw hnot
        by_cases hm : w ∈ S₃
        · have hb : w ∉ closedBall (0 : ℂ) R' := fun h ↦ hnot ⟨hm, h⟩
          simp [ν₃, hm, hw hb]
        · simp [ν₃, hm]
      -- Integrability of each piece on `U`.
      have hU_comp : IsCompact U := by
        rcases hτ with rfl | rfl
        · rw [show U = semmesHorizStrip A 1 η from rfl, semmesHorizStrip_eq_preimage_pos]
          exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
            (isCompact_Icc.prod isCompact_Icc)
        · rw [show U = semmesHorizStrip A (-1) η from rfl, semmesHorizStrip_eq_preimage_neg]
          exact equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
            (isCompact_Icc.prod isCompact_Icc)
      have hint_k1 : IntegrableOn (fun z : ℂ ↦ ‖g_away δ z - g_away δ (z.re : ℂ)‖) U volume := by
        have hc2_on : ContinuousOn (fun z : ℂ ↦ g_away δ (z.re : ℂ)) U := by
          have hc := continuousOn_semmesBeurlingKernelOp hmS₁ hν_int (half_pos hδ)
            (U := {z : ℂ | z.im = 0}) (fun z hz w hw ↦ by
              have hzim : z.im = 0 := hz
              have him : (z - w).im = -w.im := by simp [hzim]
              calc δ / 2 ≤ δ := by linarith
                _ ≤ |w.im| := hw
                _ = |(z - w).im| := by rw [him, abs_neg]
                _ ≤ ‖z - w‖ := abs_im_le_norm _)
          exact continuousOn_const.add
            (hc.comp (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn
              (fun z _ ↦ by simp))
        have hc1_on : ContinuousOn (g_away δ) U :=
          continuousOn_const.add (continuousOn_semmesBeurlingKernelOp hmS₁ hν_int (half_pos hδ)
            hsep1)
        exact (hc1_on.sub hc2_on).norm.integrableOn_compact hU_comp
      have hint_g0 : IntegrableOn (fun z : ℂ ↦ ‖g_away δ (z.re : ℂ) - g₀ z.re‖) U volume := by
        have hc2_on : ContinuousOn (fun z : ℂ ↦ g_away δ (z.re : ℂ)) U := by
          have hc := continuousOn_semmesBeurlingKernelOp hmS₁ hν_int (half_pos hδ)
            (U := {z : ℂ | z.im = 0}) (fun z hz w hw ↦ by
              have hzim : z.im = 0 := hz
              have him : (z - w).im = -w.im := by simp [hzim]
              calc δ / 2 ≤ δ := by linarith
                _ ≤ |w.im| := hw
                _ = |(z - w).im| := by rw [him, abs_neg]
                _ ≤ ‖z - w‖ := abs_im_le_norm _)
          exact continuousOn_const.add
            (hc.comp (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn
              (fun z _ ↦ by simp))
        exact ((hc2_on.integrableOn_compact hU_comp).sub hg₀_intU).norm
      have hint_k2 : IntegrableOn (fun z : ℂ ↦ ‖semmesBeurlingKernelOp ν S₂ z‖) U volume :=
        (continuousOn_semmesBeurlingKernelOp hmS₂ hν_int (half_pos hη) hsep2).norm
          |>.integrableOn_compact hU_comp
      have hint_k3 : IntegrableOn (fun z : ℂ ↦ ‖semmesBeurlingKernelOp ν S₃ z‖) U volume :=
        (continuousOn_semmesBeurlingKernelOp hmS₃ hν_int (by linarith) hsep3).norm
          |>.integrableOn_compact hU_comp
      have hint_b4 : IntegrableOn (fun z : ℂ ↦ ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖)
          U volume := by
        have hfinU : IsFiniteMeasure (volume.restrict U) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hUvol.trans_lt ENNReal.ofReal_lt_top⟩
        exact ((Lp.memLp (TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄))).restrict U).integrable
          one_le_two |>.norm
      have hint_νU : IntegrableOn (fun z : ℂ ↦ ‖ν z‖) U volume := hν_int.norm.integrableOn
      -- Triangle inequality on `U`.
      have htri_ae : ∀ᵐ z : ℂ ∂volume.restrict U,
          ‖fderiv ℝ (ρ : ℂ → ℂ) z 1 - g₀ z.re‖ ≤
            ‖g_away δ z - g_away δ (z.re : ℂ)‖ +
            ‖g_away δ (z.re : ℂ) - g₀ z.re‖ +
            ‖semmesBeurlingKernelOp ν S₂ z‖ +
            ‖semmesBeurlingKernelOp ν S₃ z‖ +
            ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖ +
            ‖ν z‖ := by
        filter_upwards [ae_restrict_of_ae hfd_eq_beurl, ae_restrict_of_ae hB_sum,
          hker1, hker2, hker3] with z hfd hB hk1 hk2 hk3
        have hdec : fderiv ℝ (ρ : ℂ → ℂ) z 1 - g₀ z.re =
            (g_away δ z - g_away δ (z.re : ℂ)) +
            (g_away δ (z.re : ℂ) - g₀ z.re) +
            semmesBeurlingKernelOp ν S₂ z +
            semmesBeurlingKernelOp ν S₃ z +
            (TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z +
            ν z := by
          rw [hfd, hB, hk1, hk2, hk3]
          simp only [g_away]
          ring
        rw [hdec]
        calc ‖(g_away δ z - g_away δ (z.re : ℂ)) + (g_away δ (z.re : ℂ) - g₀ z.re) +
              semmesBeurlingKernelOp ν S₂ z + semmesBeurlingKernelOp ν S₃ z +
              (TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z + ν z‖
            ≤ ‖(g_away δ z - g_away δ (z.re : ℂ)) + (g_away δ (z.re : ℂ) - g₀ z.re) +
                semmesBeurlingKernelOp ν S₂ z + semmesBeurlingKernelOp ν S₃ z +
                (TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖ + ‖ν z‖ := norm_add_le _ _
          _ ≤ ‖(g_away δ z - g_away δ (z.re : ℂ)) + (g_away δ (z.re : ℂ) - g₀ z.re) +
                semmesBeurlingKernelOp ν S₂ z + semmesBeurlingKernelOp ν S₃ z‖ +
                ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖ + ‖ν z‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ ‖(g_away δ z - g_away δ (z.re : ℂ)) + (g_away δ (z.re : ℂ) - g₀ z.re) +
                semmesBeurlingKernelOp ν S₂ z‖ + ‖semmesBeurlingKernelOp ν S₃ z‖ +
                ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖ + ‖ν z‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ ‖(g_away δ z - g_away δ (z.re : ℂ)) + (g_away δ (z.re : ℂ) - g₀ z.re)‖ +
                ‖semmesBeurlingKernelOp ν S₂ z‖ + ‖semmesBeurlingKernelOp ν S₃ z‖ +
                ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖ + ‖ν z‖ := by
              gcongr; exact norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      have hi_12 : IntegrableOn (fun z : ℂ ↦ ‖g_away δ z - g_away δ (z.re : ℂ)‖ +
          ‖g_away δ (z.re : ℂ) - g₀ z.re‖) U volume := hint_k1.add hint_g0
      have hi_123 : IntegrableOn (fun z : ℂ ↦ ‖g_away δ z - g_away δ (z.re : ℂ)‖ +
          ‖g_away δ (z.re : ℂ) - g₀ z.re‖ + ‖semmesBeurlingKernelOp ν S₂ z‖) U volume :=
        hi_12.add hint_k2
      have hi_1234 : IntegrableOn (fun z : ℂ ↦ ‖g_away δ z - g_away δ (z.re : ℂ)‖ +
          ‖g_away δ (z.re : ℂ) - g₀ z.re‖ + ‖semmesBeurlingKernelOp ν S₂ z‖ +
          ‖semmesBeurlingKernelOp ν S₃ z‖) U volume := hi_123.add hint_k3
      have hi_12345 : IntegrableOn (fun z : ℂ ↦ ‖g_away δ z - g_away δ (z.re : ℂ)‖ +
          ‖g_away δ (z.re : ℂ) - g₀ z.re‖ + ‖semmesBeurlingKernelOp ν S₂ z‖ +
          ‖semmesBeurlingKernelOp ν S₃ z‖ +
          ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖) U volume := hi_1234.add hint_b4
      have hi_all6 : IntegrableOn (fun z : ℂ ↦ ‖g_away δ z - g_away δ (z.re : ℂ)‖ +
          ‖g_away δ (z.re : ℂ) - g₀ z.re‖ + ‖semmesBeurlingKernelOp ν S₂ z‖ +
          ‖semmesBeurlingKernelOp ν S₃ z‖ +
          ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖ + ‖ν z‖) U volume := hi_12345.add hint_νU
      have hsum_le : ∫ z in U, ‖fderiv ℝ (ρ : ℂ → ℂ) z 1 - g₀ z.re‖ ≤
          (∫ z in U, ‖g_away δ z - g_away δ (z.re : ℂ)‖) +
          (∫ z in U, ‖g_away δ (z.re : ℂ) - g₀ z.re‖) +
          (∫ z in U, ‖semmesBeurlingKernelOp ν S₂ z‖) +
          (∫ z in U, ‖semmesBeurlingKernelOp ν S₃ z‖) +
          (∫ z in U, ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖) +
          (∫ z in U, ‖ν z‖) := by
        have h0 := integral_mono_ae (hfd_intU.sub hg₀_intU).norm hi_all6 htri_ae
        rw [integral_add hi_12345 hint_νU, integral_add hi_1234 hint_b4,
          integral_add hi_123 hint_k3, integral_add hi_12 hint_k2,
          integral_add hint_k1 hint_g0] at h0
        exact h0
      -- Bound each of the 6 terms after multiplying by `η⁻¹`.
      have hterm1 : η⁻¹ * ∫ z in U, ‖g_away δ z - g_away δ (z.re : ℂ)‖ ≤
          2 * A * (Real.pi⁻¹ * (32 * η / δ ^ 3) * (∫ w : ℂ, ‖ν w‖)) := by
        have hpt1 : ∀ z ∈ U, ‖g_away δ z - g_away δ (z.re : ℂ)‖ ≤
            Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖ := by
          intro z hz
          have hsep_re : ∀ w ∈ S₁, δ / 2 ≤ ‖(z.re : ℂ) - w‖ := fun w hw ↦ by
            have him : ((z.re : ℂ) - w).im = -w.im := by simp
            calc δ / 2 ≤ δ := by linarith
              _ ≤ |w.im| := hw
              _ = |((z.re : ℂ) - w).im| := by rw [him, abs_neg]
              _ ≤ ‖(z.re : ℂ) - w‖ := abs_im_le_norm _
          have hlip1 := norm_semmesBeurlingKernelOp_sub_le hmS₁ hν_int (half_pos hδ)
            (hsep1 z hz) hsep_re
          have hsub_z : z - (z.re : ℂ) = (z.im : ℂ) * I := by
            apply Complex.ext <;> simp
          have hnorm_z : ‖z - (z.re : ℂ)‖ ≤ 2 * η := by
            rw [hsub_z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact (hU_abs_im z hz).2
          have hbd1 : ‖g_away δ z - g_away δ (z.re : ℂ)‖ =
              ‖semmesBeurlingKernelOp ν S₁ z - semmesBeurlingKernelOp ν S₁ (z.re : ℂ)‖ := by
            simp only [g_away, S₁, add_sub_add_left_eq_sub]
          rw [hbd1]
          calc ‖semmesBeurlingKernelOp ν S₁ z - semmesBeurlingKernelOp ν S₁ (z.re : ℂ)‖
              ≤ Real.pi⁻¹ * (2 / (δ / 2) ^ 3) * (∫ w : ℂ, ‖ν w‖) * ‖z - (z.re : ℂ)‖ := hlip1
            _ ≤ Real.pi⁻¹ * (2 / (δ / 2) ^ 3) * (∫ w : ℂ, ‖ν w‖) * (2 * η) :=
                mul_le_mul_of_nonneg_left hnorm_z
                  (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
            _ = Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖ := by
                field_simp [hδ.ne']; ring
        have hi_le : ∫ z in U, ‖g_away δ z - g_away δ (z.re : ℂ)‖ ≤
            (2 * A * η) * (Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖) := by
          have hconst : IntegrableOn (fun _ : ℂ ↦ Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖)
              U volume := integrableOn_const hUfin
          calc ∫ z in U, ‖g_away δ z - g_away δ (z.re : ℂ)‖
              ≤ ∫ _ in U, Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖ :=
                setIntegral_mono_on hint_k1 hconst hUm hpt1
            _ = (2 * A * η) * (Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖) := by
                rw [setIntegral_const, smul_eq_mul, measureReal_def, hUvol_r]
        calc η⁻¹ * ∫ z in U, ‖g_away δ z - g_away δ (z.re : ℂ)‖
            ≤ η⁻¹ * ((2 * A * η) * (Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖)) :=
              mul_le_mul_of_nonneg_left hi_le (by positivity)
          _ = 2 * A * (Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖) := by
              field_simp [hη.ne']
      have hterm2 : η⁻¹ * ∫ z in U, ‖g_away δ (z.re : ℂ) - g₀ z.re‖ ≤
          ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| := by
        rw [← setIntegral_semmesHorizStrip_eq hτ hint_g0]
        have hre : (fun ε : ℝ ↦ ∫ x in Icc (-A) A,
            ‖g_away δ (((x : ℂ) + ((τ * ε : ℝ) : ℂ) * I).re : ℂ) -
              g₀ ((x : ℂ) + ((τ * ε : ℝ) : ℂ) * I).re‖) =
            fun _ : ℝ ↦ ∫ x in Icc (-A) A, ‖g₀ x - g_away δ (x : ℂ)‖ := funext fun ε ↦ by
          congr 1; ext x; simp [norm_sub_rev]
        rw [hre, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        have heq : η⁻¹ * ((2 * η - η) * ∫ x in Icc (-A) A, ‖g₀ x - g_away δ (x : ℂ)‖) =
            ∫ x in Icc (-A) A, ‖g₀ x - g_away δ (x : ℂ)‖ := by field_simp [hη.ne']; ring
        rw [heq]
        exact hg₀_sub_away hδ
      have hterm3 : η⁻¹ * ∫ z in U, ‖semmesBeurlingKernelOp ν S₂ z‖ ≤
          ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| := by
        have hsep_im2 : ∀ ε ∈ Icc η (2 * η), ∀ w ∈ S₂, 1 * |w.im| ≤ |τ * ε - w.im| := by
          intro ε hεm w hw
          have habs_τ : |τ * ε| = ε := by
            rcases hτ with rfl | rfl
            · rw [one_mul, abs_of_nonneg (hη.le.trans hεm.1)]
            · rw [neg_one_mul, abs_neg, abs_of_nonneg (hη.le.trans hεm.1)]
          have h1 := abs_sub_abs_le_abs_sub (τ * ε) w.im
          rw [habs_τ] at h1
          have hw2 : |w.im| ≤ η / 2 := hw
          linarith [hεm.1]
        have hb := strip_kernel_bound hmS₂ hη hτ one_pos hν_int hdiv1 (half_pos hη)
          hsep2 hsep_im2
        rw [inv_one, one_mul] at hb
        refine hb.trans (setIntegral_mono_set hdiv1.integrableOn
          (Eventually.of_forall fun _ ↦ by positivity) ?_)
        exact Eventually.of_forall fun w hw ↦ by
          have : |w.im| ≤ η / 2 := hw
          change |w.im| < δ; linarith
      have hterm4 : η⁻¹ * ∫ z in U, ‖semmesBeurlingKernelOp ν S₃ z‖ ≤
          2 * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| := by
        have hsep_im3 : ∀ ε ∈ Icc η (2 * η), ∀ w ∈ S₃, (1 / 2) * |w.im| ≤ |τ * ε - w.im| := by
          intro ε hεm w hw
          have habs_τ : |τ * ε| = ε := by
            rcases hτ with rfl | rfl
            · rw [one_mul, abs_of_nonneg (hη.le.trans hεm.1)]
            · rw [neg_one_mul, abs_neg, abs_of_nonneg (hη.le.trans hεm.1)]
          have h1 := abs_sub_abs_le_abs_sub w.im (τ * ε)
          rw [abs_sub_comm, habs_τ] at h1
          have hw3 : 4 * η ≤ |w.im| := hw.1
          linarith [hεm.2]
        have hb := strip_kernel_bound hmS₃ hη hτ (by norm_num : (0 : ℝ) < 1 / 2)
          hν_int hdiv1 (by linarith) hsep3 hsep_im3
        rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hb
        refine hb.trans (mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hdiv1.integrableOn
            (Eventually.of_forall fun _ ↦ by positivity)
            (Eventually.of_forall fun w hw ↦ hw.2)) (by norm_num))
      have hterm5 : η⁻¹ * ∫ z in U, ‖(TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)) z‖ ≤
          Real.sqrt (8 * A) * Real.sqrt (∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ ^ 2 / |w.im|) := by
        set u := TauCeti.beurlingL2 ℂ (hν₄_m2.toLp ν₄)
        have hcs := setIntegral_norm_le_sqrt_mul_lpNorm (Lp.memLp u) hUm hUfin
        have hu_toLp : (Lp.memLp u).toLp (⇑u) = u := by
          apply Lp.ext
          exact (Lp.memLp u).coeFn_toLp
        rw [hu_toLp, hUvol_r] at hcs
        have hB_norm : ‖u‖ ≤ ‖hν₄_m2.toLp ν₄‖ := by
          have := (TauCeti.beurlingL2 ℂ).le_opNorm (hν₄_m2.toLp ν₄)
          exact this.trans (mul_le_of_le_one_left (norm_nonneg _) TauCeti.norm_beurlingL2_le)
        have hν₄_norm : ‖hν₄_m2.toLp ν₄‖ ≤
            Real.sqrt (4 * η * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ ^ 2 / |w.im|) := by
          have hsq : ‖hν₄_m2.toLp ν₄‖ = Real.sqrt (∫ w : ℂ, ‖ν₄ w‖ ^ 2) := by
            rw [Lp.norm_def, eLpNorm_congr_ae hν₄_m2.coeFn_toLp,
              hν₄_m2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
            simp only [ENNReal.toReal_ofNat, Real.rpow_two]
            rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
              ← one_div, ← Real.sqrt_eq_rpow]
          rw [hsq]
          refine Real.sqrt_le_sqrt ?_
          have heq4 : ∫ w : ℂ, ‖ν₄ w‖ ^ 2 = ∫ w in S₄, ‖ν w‖ ^ 2 := by
            rw [← integral_indicator hmS₄]
            congr 1; ext w; by_cases hw : w ∈ S₄ <;> simp [ν₄, hw]
          rw [heq4, ← integral_const_mul]
          have hsub4 : S₄ ⊆ {w : ℂ | |w.im| < δ} := fun w hw ↦ by
            change |w.im| < δ; linarith [hw.2]
          have hm_lt : MeasurableSet {w : ℂ | |w.im| < δ} :=
            (continuous_abs.comp Complex.continuous_im).measurable measurableSet_Iio
          calc ∫ w in S₄, ‖ν w‖ ^ 2
              ≤ ∫ w in S₄, 4 * η * (‖ν w‖ ^ 2 / |w.im|) := by
                refine setIntegral_mono_on (hν_mem2.norm.integrable_sq.integrableOn)
                  (hdiv2.const_mul (4 * η)).integrableOn hmS₄ fun w hw ↦ ?_
                have him_pos : 0 < |w.im| := by linarith [hw.1]
                have him_lt : |w.im| < 4 * η := hw.2
                have h1 : 1 ≤ 4 * η / |w.im| := (one_le_div him_pos).mpr him_lt.le
                have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ν w‖)
                calc ‖ν w‖ ^ 2 = 1 * ‖ν w‖ ^ 2 := (one_mul _).symm
                  _ ≤ (4 * η / |w.im|) * ‖ν w‖ ^ 2 := this
                  _ = 4 * η * (‖ν w‖ ^ 2 / |w.im|) := by ring
            _ ≤ ∫ w in {w : ℂ | |w.im| < δ}, 4 * η * (‖ν w‖ ^ 2 / |w.im|) :=
                setIntegral_mono_set (hdiv2.const_mul (4 * η)).integrableOn
                  (Eventually.of_forall fun _ ↦ by positivity)
                  (Eventually.of_forall fun w hw ↦ hsub4 hw)
        calc η⁻¹ * ∫ z in U, ‖u z‖
            ≤ η⁻¹ * (Real.sqrt (2 * A * η) * ‖u‖) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ η⁻¹ * (Real.sqrt (2 * A * η) *
                Real.sqrt (4 * η * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ ^ 2 / |w.im|)) := by
              gcongr; exact hB_norm.trans hν₄_norm
          _ = Real.sqrt (8 * A) *
                Real.sqrt (∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ ^ 2 / |w.im|) := by
              have hprod_sqrt : Real.sqrt (2 * A * η) * Real.sqrt (4 * η) =
                  Real.sqrt (8 * A) * η := by
                rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * A * η),
                  show (2 * A * η) * (4 * η) = (8 * A) * η ^ 2 by ring,
                  Real.sqrt_mul (by positivity : 0 ≤ 8 * A), Real.sqrt_sq hη.le]
              rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * η), ← mul_assoc, ← mul_assoc]
              have hmul : η⁻¹ * Real.sqrt (2 * A * η) * Real.sqrt (4 * η) =
                  Real.sqrt (8 * A) := by
                rw [mul_assoc, hprod_sqrt]
                field_simp [hη.ne']
              rw [hmul]
      have hterm6 : η⁻¹ * ∫ z in U, ‖ν z‖ ≤
          2 * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| := by
        have hsubU : U ⊆ {w : ℂ | |w.im| < δ} := fun z hz ↦ by
          change |z.im| < δ; linarith [(hU_abs_im z hz).2]
        have hi_le : ∫ z in U, ‖ν z‖ ≤ 2 * η * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| := by
          rw [← integral_const_mul]
          calc ∫ z in U, ‖ν z‖
              ≤ ∫ z in U, 2 * η * (‖ν z‖ / |z.im|) := by
                refine setIntegral_mono_on hint_νU (hdiv1.const_mul (2 * η)).integrableOn
                  hUm fun z hz ↦ ?_
                have hpos : 0 < |z.im| := hη.trans_le (hU_abs_im z hz).1
                have hle : |z.im| ≤ 2 * η := (hU_abs_im z hz).2
                have h1 : 1 ≤ 2 * η / |z.im| := (one_le_div hpos).mpr hle
                calc ‖ν z‖ = 1 * ‖ν z‖ := (one_mul _).symm
                  _ ≤ (2 * η / |z.im|) * ‖ν z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
                  _ = 2 * η * (‖ν z‖ / |z.im|) := by ring
            _ ≤ ∫ w in {w : ℂ | |w.im| < δ}, 2 * η * (‖ν w‖ / |w.im|) :=
                setIntegral_mono_set (hdiv1.const_mul (2 * η)).integrableOn
                  (Eventually.of_forall fun _ ↦ by positivity)
                  (Eventually.of_forall fun z hz ↦ hsubU hz)
        calc η⁻¹ * ∫ z in U, ‖ν z‖
            ≤ η⁻¹ * (2 * η * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im|) :=
              mul_le_mul_of_nonneg_left hi_le (by positivity)
          _ = 2 * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| := by field_simp [hη.ne']
      -- Sum all six terms!
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hη.le)
      simp only [mul_add] at hmul
      linarith
    -- Convert quantitative estimate into `Tendsto ... (𝓝[>] 0) (𝓝 0)`.
    rw [Metric.tendsto_nhds]
    intro ε₀ hε₀
    have hd1 := tendsto_setIntegral_im_lt_zero hdiv1 (fun _ ↦ by positivity)
    have hd2 := tendsto_setIntegral_im_lt_zero hdiv2 (fun _ ↦ by positivity)
    have ht1 : Tendsto (fun n : ℕ ↦ 6 * ∫ w in {w : ℂ | |w.im| < ((n : ℝ) + 1)⁻¹},
        ‖ν w‖ / |w.im|) atTop (𝓝 0) := by simpa using hd1.const_mul 6
    have ht2_sq : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ w in {w : ℂ | |w.im| < ((n : ℝ) + 1)⁻¹},
        ‖ν w‖ ^ 2 / |w.im|)) atTop (𝓝 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp hd2
      rw [Real.sqrt_zero] at hc
      exact hc
    have ht2 : Tendsto (fun n : ℕ ↦ Real.sqrt (8 * A) *
        Real.sqrt (∫ w in {w : ℂ | |w.im| < ((n : ℝ) + 1)⁻¹}, ‖ν w‖ ^ 2 / |w.im|))
        atTop (𝓝 0) := by simpa using ht2_sq.const_mul (Real.sqrt (8 * A))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht1) (ε₀ / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht2) (ε₀ / 3) (by linarith)
    set N : ℕ := max N₁ N₂
    set δ : ℝ := ((N : ℝ) + 1)⁻¹
    have hδ_pos : 0 < δ := by positivity
    have hbd1 : 6 * ∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ / |w.im| < ε₀ / 3 := by
      have h := hN₁ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ by positivity))] at h
      exact h
    have hbd2 : Real.sqrt (8 * A) *
        Real.sqrt (∫ w in {w : ℂ | |w.im| < δ}, ‖ν w‖ ^ 2 / |w.im|) < ε₀ / 3 := by
      have h := hN₂ N (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    set M : ℝ := 2 * A * (Real.pi⁻¹ * (32 / δ ^ 3) * ∫ w : ℂ, ‖ν w‖)
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _))
    set η₀ : ℝ := min (δ / 8) (ε₀ / (3 * (M + 1)))
    have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hη₀_pos] with η ⟨hη_pos, hη_lt⟩
    have h8η : 8 * η ≤ δ := by linarith [hη_lt.le.trans (min_le_left _ _)]
    have hbd0 : 2 * A * (Real.pi⁻¹ * (32 * η / δ ^ 3) * (∫ w : ℂ, ‖ν w‖)) < ε₀ / 3 := by
      have heq : 2 * A * (Real.pi⁻¹ * (32 * η / δ ^ 3) * ∫ w : ℂ, ‖ν w‖) = M * η := by
        simp only [M]; ring
      rw [heq]
      have hlt2 : η < ε₀ / (3 * (M + 1)) := hη_lt.trans_le (min_le_right _ _)
      calc M * η ≤ (M + 1) * η := by nlinarith
        _ < (M + 1) * (ε₀ / (3 * (M + 1))) := mul_lt_mul_of_pos_left hlt2 (by linarith)
        _ = ε₀ / 3 := by field_simp [(by linarith : M + 1 ≠ 0)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _))]
    exact (hquant hδ_pos hη_pos h8η).trans_lt (by linarith)
  -- Step 6: Identify `g₀ =ᵐ[volume.restrict (Icc (-A) A)] fun x ↦ deriv ρ (x : ℂ)` via ACL + FTC.
  have hfd_int : ∀ η : ℝ, 0 < η →
      IntegrableOn (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1) (semmesHorizStrip A 1 η) volume := by
    intro η _
    have hU_vol : volume (semmesHorizStrip A 1 η) = ENNReal.ofReal (2 * A * η) :=
      volume_semmesHorizStrip hA (Or.inl rfl)
    have hfinU : IsFiniteMeasure (volume.restrict (semmesHorizStrip A 1 η)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU_vol.trans_lt ENNReal.ofReal_lt_top⟩
    have h1 : MemLp (fun z : ℂ ↦ 1 + (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) + ν z) 2
        (volume.restrict (semmesHorizStrip A 1 η)) :=
      ((memLp_const (1 : ℂ)).add (hdz_mem2.restrict _)).add (hν_mem2.restrict _)
    have h2 : IntegrableOn (fun z : ℂ ↦ 1 + (planarWirtingerDeriv (ρ : ℂ → ℂ) z - 1) + ν z)
        (semmesHorizStrip A 1 η) volume := h1.integrable one_le_two
    exact h2.congr_fun (fun z _ ↦ (hfd_eq_wirtinger z).symm)
      (measurableSet_semmesHorizStrip A 1 η)
  have hmain_pos : Tendsto (fun η : ℝ ↦ η⁻¹ * ∫ ε in Icc η (2 * η),
        ∫ x in Icc (-A) A, ‖fderiv ℝ (ρ : ℂ → ℂ) ((x : ℂ) + (ε : ℂ) * I) 1 - g₀ x‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [one_mul] using hmain_g₀ (Or.inl rfl)
  have hg₀_eq_deriv : ∀ᵐ x : ℝ ∂volume.restrict (Icc (-A) A),
      g₀ x = deriv (ρ : ℂ → ℂ) (x : ℂ) :=
    ae_eq_deriv_of_tendsto_avg hρ hdiff_real hA hg₀_meas hg₀_norm hg₀_int hfd_int hmain_pos
  -- Step 7: Substitute `g₀ =ᵐ deriv ρ` into `hmain_g₀ hσ`.
  refine (hmain_g₀ hσ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η _
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun ε _ ↦ ?_
  refine setIntegral_congr_ae measurableSet_Icc ?_
  have h1 := (ae_restrict_iff' measurableSet_Icc).mp hg₀_eq_deriv
  filter_upwards [h1] with x hx hxm
  rw [hx hxm]

end RealAxisTrace

end Complex
