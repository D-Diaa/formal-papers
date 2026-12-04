module

public import PaperLib.Probability.SPDE.DampedStochasticConv
public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Damped Feedback Variation-of-Constants Equation

Unconditional proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
damped variation-of-constants identity for feedback-coupled Burgers mild SPDEs: if `Z` solves a
Burgers weak mild SPDE and `Y_fb` solves a feedback Burgers mild SPDE with feedback drift
`lam • (Z - Y_fb)`, then `Z - Y_fb` solves the `lam`-damped mild difference equation driven by
`dampedMildConv b ev hev lam (I_Z - I_Y)`.

## Main results

- `PaperLib.ProbabilityTheory.damped_variation_of_constants_diff`: damped mild difference identity
  for `Z - Y_fb`.

##
- `\label{thm:damped-voc-diff}`: `damped_variation_of_constants_diff`.
-/

public section

noncomputable section

universe u v

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Scalar Exponential Kernel Identities and Linear Volterra FTC -/

section ScalarVolterra

/-- Elementary exponential integral identity: for `u ≤ t`,
`lam * ∫ r in Ioo u t, exp(-(μ + lam) * (t - r)) * exp(-μ * (r - u)) =
  exp(-μ * (t - u)) - exp(-(μ + lam) * (t - u))`. -/
private lemma exp_damping_kernel_integral {μ lam u t : ℝ} (hut : u ≤ t) :
    lam * ∫ r in Ioo u t, Real.exp (-(μ + lam) * (t - r)) * Real.exp (-μ * (r - u)) =
      Real.exp (-μ * (t - u)) - Real.exp (-(μ + lam) * (t - u)) := by
  by_cases hlam : lam = 0
  · simp [hlam]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hut]
    have hsimp : ∀ r : ℝ,
        Real.exp (-(μ + lam) * (t - r)) * Real.exp (-μ * (r - u)) =
          Real.exp (-(μ + lam) * t + μ * u) * Real.exp (lam * r) := fun r ↦ by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [hsimp, intervalIntegral.integral_const_mul]
    let F : ℝ → ℝ := fun r ↦ Real.exp (lam * r) / lam
    have hderiv : ∀ r ∈ uIcc u t, HasDerivAt F (Real.exp (lam * r)) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ lam * x) lam r := by
        simpa using (hasDerivAt_id r).const_mul lam
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (Real.exp (lam * r) * lam) r :=
        h1.exp
      simpa [F, mul_div_cancel_right₀ _ hlam] using h2.div_const lam
    have hint : IntervalIntegrable (fun r ↦ Real.exp (lam * r)) volume u t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable u t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp [F]
    have hcancel : lam * (Real.exp (-(μ + lam) * t + μ * u) *
        (Real.exp (lam * t) / lam - Real.exp (lam * u) / lam)) =
        Real.exp (-(μ + lam) * t + μ * u) * Real.exp (lam * t) -
        Real.exp (-(μ + lam) * t + μ * u) * Real.exp (lam * u) := by
      field_simp [hlam]
    rw [hcancel, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> ring

/-- 1D scalar linear Volterra inversion via the Fundamental Theorem of Calculus:
if `u` is continuous on `[0, T]` and `u s + lam * ∫ r in Ioo 0 s, u r = rhs s` for all `s ∈ [0, T]`,
then `u t = rhs t - lam * ∫ s in Ioo 0 t, exp(-lam * (t - s)) * rhs s` for all `t ∈ [0, T]`. -/
private lemma scalar_volterra_inversion {u rhs : ℝ → ℝ} {lam T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Icc 0 T))
    (heq : ∀ s ∈ Icc (0 : ℝ) T, u s + lam * (∫ r in Ioo 0 s, u r) = rhs s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u t = rhs t - lam * ∫ s in Ioo 0 t, Real.exp (-lam * (t - s)) * rhs s := by
  let U : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, u r
  have hU_eq : ∀ s ∈ Icc (0 : ℝ) T, U s = ∫ r in Ioo 0 s, u r := fun s hs ↦ by
    dsimp [U]; rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
  have hU_cont : ContinuousOn U (Icc 0 T) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (by rw [uIcc_of_le hT]; exact hu_cont.integrableOn_Icc)
    exact h1.mono (by rw [uIcc_of_le hT])
  have hrhs_cont : ContinuousOn rhs (Icc 0 T) :=
    (hu_cont.add (continuousOn_const.mul hU_cont)).congr fun s hs ↦ by
      simp only [Pi.add_apply, Pi.mul_apply]
      rw [← heq s hs, hU_eq s hs]
  have hU_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt U (u s) s := fun s hs ↦ by
    have hu_sub : ContinuousOn u (Icc 0 t) := hu_cont.mono (Icc_subset_Icc_right ht.2)
    have hsm : StronglyMeasurableAtFilter u (𝓝 s) volume := by
      have h1 := hu_sub.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc s
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hs.1 hs.2)] at h1
    exact intervalIntegral.integral_hasDerivAt_right (a := 0) (b := s)
      ((hu_sub.mono (by rw [uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le))
        |>.intervalIntegrable) hsm (hu_sub.continuousAt (Icc_mem_nhds hs.1 hs.2))
  let G : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * U s
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt G (Real.exp (lam * s) * rhs s) s := fun s hs ↦ by
    have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (Real.exp (lam * s) * lam) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).exp
    have hmul : HasDerivAt G (Real.exp (lam * s) * lam * U s + Real.exp (lam * s) * u s) s :=
      hexp_d.mul (hU_deriv s hs)
    have hval : Real.exp (lam * s) * lam * U s + Real.exp (lam * s) * u s =
        Real.exp (lam * s) * rhs s := by
      have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      rw [← heq s hsT, ← hU_eq s hsT]; ring
    rwa [hval] at hmul
  have hint_er : IntervalIntegrable (fun s ↦ Real.exp (lam * s) * rhs s) volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ Real.exp (lam * s) * rhs s) (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hrhs_cont.mono (Icc_subset_Icc_right ht.2))
    exact hcont.intervalIntegrable
  have hG_ftc : ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * rhs s = G t - G 0 := by
    have hG_cont : ContinuousOn G (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (hU_cont.mono (Icc_subset_Icc_right ht.2))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hG_cont hG_deriv hint_er
  have hG0 : G 0 = 0 := by simp [G, U]
  rw [hG0, sub_zero, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hG_ftc
  have hU_val : U t = ∫ s in Ioo 0 t, Real.exp (-lam * (t - s)) * rhs s := by
    have h1 : Real.exp (-lam * t) * (Real.exp (lam * t) * U t) = U t := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [← h1, show Real.exp (lam * t) * U t = G t from rfl, ← hG_ftc, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmain := heq t ht
  rw [← hU_eq t ht, hU_val] at hmain
  linarith

/-- 1D Fubini identity for damped exponential convolution of a scalar Bochner convolution:
`∫ u in Ioo 0 t, exp(-μ * (t - u)) * g u - lam * ∫ r in Ioo 0 t, exp(-(μ + lam) * (t - r)) *`
`(∫ u in Ioo 0 r, exp(-μ * (r - u)) * g u) = ∫ u in Ioo 0 t, exp(-(μ + lam) * (t - u)) * g u`. -/
private lemma damped_scalar_conv_fubini {g : ℝ → ℝ} {μ lam t : ℝ} (hμ : 0 ≤ μ) (hlam : 0 ≤ lam)
    (_ht : 0 ≤ t) (hg_int : IntegrableOn g (Ioo 0 t) volume) :
    (∫ u in Ioo 0 t, Real.exp (-μ * (t - u)) * g u) -
      lam * (∫ r in Ioo 0 t, Real.exp (-(μ + lam) * (t - r)) *
        (∫ u in Ioo 0 r, Real.exp (-μ * (r - u)) * g u)) =
      ∫ u in Ioo 0 t, Real.exp (-(μ + lam) * (t - u)) * g u := by
  let μt := volume.restrict (Ioo (0 : ℝ) t)
  let F : ℝ × ℝ → ℝ := fun q ↦
    if q.2 < q.1 then
      Real.exp (-(μ + lam) * (t - q.1)) * Real.exp (-μ * (q.1 - q.2)) * g q.2
    else 0
  have hF_meas : AEStronglyMeasurable F (μt.prod μt) := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} :=
      measurableSet_lt measurable_snd measurable_fst
    have h1 : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ Real.exp (-(μ + lam) * (t - q.1)) * Real.exp (-μ * (q.1 - q.2)))
        (μt.prod μt) :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_fst))).mul
        (Real.continuous_exp.comp (continuous_const.mul
          (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g q.2) (μt.prod μt) :=
      hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hprod : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ Real.exp (-(μ + lam) * (t - q.1)) * Real.exp (-μ * (q.1 - q.2)) * g q.2)
        (μt.prod μt) := h1.mul h2
    exact hprod.restrict.piecewise hset.nullMeasurableSet aestronglyMeasurable_const.restrict
  have hF_int : Integrable F (μt.prod μt) := by
    have hdom : Integrable (fun q : ℝ × ℝ ↦ ‖g q.2‖) (μt.prod μt) := by
      rw [integrable_prod_iff]
      · refine ⟨Eventually.of_forall fun _ ↦ hg_int.norm, ?_⟩
        exact integrable_const (∫ y, ‖‖g y‖‖ ∂μt)
      · exact hg_int.norm.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
    refine hdom.mono' hF_meas ?_
    have hae1 : ∀ᵐ q : ℝ × ℝ ∂(μt.prod μt), q.1 ∈ Ioo 0 t :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_restrict_mem measurableSet_Ioo)
    refine hae1.mono fun q hq1 ↦ ?_
    dsimp [F]; split_ifs with hlt
    · rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have he1 : Real.exp (-(μ + lam) * (t - q.1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hq1.2])
      have he2 : Real.exp (-μ * (q.1 - q.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlt])
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (Real.exp_pos _).le he1).trans he2)
    · simp
  have hlhs_eq :
      ∫ r in Ioo 0 t, Real.exp (-(μ + lam) * (t - r)) *
        (∫ u in Ioo 0 r, Real.exp (-μ * (r - u)) * g u) =
      ∫ r in Ioo 0 t, (∫ u in Ioo 0 t, F (r, u)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [← integral_const_mul]
    have hind : (fun u ↦ F (r, u)) =
        (Iio r).indicator (fun u ↦ Real.exp (-(μ + lam) * (t - r)) *
          (Real.exp (-μ * (r - u)) * g u)) := by
      ext u; dsimp [F]; by_cases h : u < r <;> simp [h, mul_assoc]
    have hsub : Ioo 0 t ∩ Iio r = Ioo 0 r := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iio, hsub]
  have hrhs_eq :
      lam * ∫ u in Ioo 0 t, (∫ r in Ioo 0 t, F (r, u)) =
      ∫ u in Ioo 0 t, (Real.exp (-μ * (t - u)) - Real.exp (-(μ + lam) * (t - u))) * g u := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hind : (fun r ↦ F (r, u)) =
        (Ioi u).indicator (fun r ↦ (Real.exp (-(μ + lam) * (t - r)) *
          Real.exp (-μ * (r - u))) * g u) := by
      ext r; dsimp [F]; by_cases h : u < r <;> simp [h]
    have hsub : Ioo 0 t ∩ Ioi u = Ioo u t := by
      ext r; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hu.1.trans h1, h2⟩, h1⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioi, hsub, integral_mul_const, ← mul_assoc,
      exp_damping_kernel_integral hu.2.le]
  rw [hlhs_eq, integral_integral_swap (f := fun r u ↦ F (r, u)) hF_int, hrhs_eq]
  have hint1 : IntegrableOn (fun u ↦ Real.exp (-μ * (t - u)) * g u) (Ioo 0 t) volume :=
    hg_int.norm.mono'
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hu.2])))
  have hint2 : IntegrableOn (fun u ↦ Real.exp (-(μ + lam) * (t - u)) * g u) (Ioo 0 t) volume :=
    hg_int.norm.mono'
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hu.2])))
  have hsub_int : IntegrableOn (fun u ↦
      (Real.exp (-μ * (t - u)) - Real.exp (-(μ + lam) * (t - u))) * g u) (Ioo 0 t) volume := by
    refine (hint1.sub hint2).congr_fun (fun u _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioo
  rw [← integral_sub hint1 hsub_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by ring

end ScalarVolterra

/-! ### 3. Damped Feedback Variation-of-Constants Identity -/

section DampedVariationOfConstants

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- **Damped feedback variation-of-constants equation**: if `Z` is a Burgers weak mild solution
with coefficients `(b₀, F₀, σ₀)` and stochastic convolution `I_Z`, and `Y_fb` is a feedback
Burgers mild solution with coefficients `(bDrift, FDrift, σ)`, feedback drift `lam • (Z - Y_fb)`,
and stochastic convolution `I_Y`, then `P`-a.s., for all `t : ℝ≥0`, `Z - Y_fb` satisfies the
`lam`-damped mild difference equation with `I_diff := dampedMildConv b ev hev lam (I_Z - I_Y)`. -/
theorem damped_variation_of_constants_diff [BorelSpace H] {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g lam : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hlam : 0 ≤ lam)
    {b₀ F₀ bDrift FDrift : ℝ → H → H} {σ₀ σ : ℝ → H → (H₀ →L[ℝ] H)} {z₀ x₀ : H}
    {Z Y_fb I_Z I_Y : ℝ≥0 → Ω → H}
    (hb₀_meas : Measurable (Function.uncurry b₀)) (hF₀_meas : Measurable (Function.uncurry F₀))
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb₀ : HasLinearGrowth M_g b₀) (hF₀ : HasLinearGrowth M_g F₀)
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hZ_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Z t ω))
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y_fb t ω))
    (hIZ_conv : IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ₀ (s : ℝ) (Z s ω)) I_Z)
    (hIY_conv : IsMildStochasticConv ℱ P β b ev e₀ 0 (fun s ω ↦ σ (s : ℝ) (Y_fb s ω)) I_Y)
    (hmildZ : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      Z t ω = b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t : ℝ) z₀ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ),
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ((t : ℝ) - s)
            (b₀ s (Z s.toNNReal ω))) +
        burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
          (fun s ↦ F₀ s (Z s.toNNReal ω)) (t : ℝ) + I_Z t ω)
    (hmildY : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      Y_fb t ω = b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ),
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ((t : ℝ) - s)
            (bDrift s (Y_fb s.toNNReal ω) + lam • (Z s.toNNReal ω - Y_fb s.toNNReal ω))) +
        burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
          (fun s ↦ FDrift s (Y_fb s.toNNReal ω)) (t : ℝ) + I_Y t ω) :
    let hev := (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
    let I_diff := dampedMildConv b ev hev lam (fun t ω ↦ I_Z t ω - I_Y t ω)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Z t ω - Y_fb t ω =
        Real.exp (-lam * (t : ℝ)) • b.spectralSemigroupOp ev hev (t : ℝ) (z₀ - x₀) +
        (∫ s in Ioo (0 : ℝ) (t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - s)
            (b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω))) +
        burgersConvOp b ev hev ϑ lam
          (fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)) (t : ℝ) +
        I_diff t ω := by
  intro hev I_diff
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hIZ_ct := (isMildStochasticConv_iff.mp hIZ_conv).2.1
  have hIY_ct := (isMildStochasticConv_iff.mp hIY_conv).2.1
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  -- Upgrade hmildZ and hmildY to simultaneous a.e. equations on [0, T] for any T > 0
  have hae_on_T : ∀ T : ℝ, 0 < T → ∀ᵐ ω ∂P,
      (∀ r ∈ Icc (0 : ℝ) T,
        Z r.toNNReal ω = b.spectralSemigroupOp ev hev r z₀ +
          (∫ s in Ioo 0 r, b.spectralSemigroupOp ev hev (r - s) (b₀ s (Z s.toNNReal ω))) +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ F₀ s (Z s.toNNReal ω)) r + I_Z r.toNNReal ω) ∧
      (∀ r ∈ Icc (0 : ℝ) T,
        Y_fb r.toNNReal ω = b.spectralSemigroupOp ev hev r x₀ +
          (∫ s in Ioo 0 r, b.spectralSemigroupOp ev hev (r - s)
            (bDrift s (Y_fb s.toNNReal ω) + lam • (Z s.toNNReal ω - Y_fb s.toNNReal ω))) +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y_fb s.toNNReal ω)) r +
          I_Y r.toNNReal ω) := fun T hT ↦ by
    have hq_ae : ∀ᵐ ω ∂P, ∀ q : ℚ,
        Z (q : ℝ).toNNReal ω = b.spectralSemigroupOp ev hev (((q : ℝ).toNNReal : ℝ≥0) : ℝ) z₀ +
          (∫ s in Ioo 0 (((q : ℝ).toNNReal : ℝ≥0) : ℝ),
            b.spectralSemigroupOp ev hev ((((q : ℝ).toNNReal : ℝ≥0) : ℝ) - s)
              (b₀ s (Z s.toNNReal ω))) +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ F₀ s (Z s.toNNReal ω))
            (((q : ℝ).toNNReal : ℝ≥0) : ℝ) + I_Z (q : ℝ).toNNReal ω ∧
        Y_fb (q : ℝ).toNNReal ω = b.spectralSemigroupOp ev hev (((q : ℝ).toNNReal : ℝ≥0) : ℝ) x₀ +
          (∫ s in Ioo 0 (((q : ℝ).toNNReal : ℝ≥0) : ℝ),
            b.spectralSemigroupOp ev hev ((((q : ℝ).toNNReal : ℝ≥0) : ℝ) - s)
              (bDrift s (Y_fb s.toNNReal ω) + lam • (Z s.toNNReal ω - Y_fb s.toNNReal ω))) +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y_fb s.toNNReal ω))
            (((q : ℝ).toNNReal : ℝ≥0) : ℝ) + I_Y (q : ℝ).toNNReal ω :=
      ae_all_iff.mpr fun q ↦ (hmildZ (q : ℝ).toNNReal).and (hmildY (q : ℝ).toNNReal)
    refine hq_ae.mono fun ω hω ↦ ?_
    have hZ_r : Continuous (fun s : ℝ ↦ Z s.toNNReal ω) := (hZ_cont ω).comp continuous_real_toNNReal
    have hY_r : Continuous (fun s : ℝ ↦ Y_fb s.toNNReal ω) :=
      (hY_cont ω).comp continuous_real_toNNReal
    obtain ⟨RZ, hRZ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hZ_r.continuousOn
    obtain ⟨RY, hRY⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hY_r.continuousOn
    have hRZ_nn : 0 ≤ RZ := (norm_nonneg _).trans (hRZ 0 ⟨le_rfl, hT.le⟩)
    have hRY_nn : 0 ≤ RY := (norm_nonneg _).trans (hRY 0 ⟨le_rfl, hT.le⟩)
    have hcont_drift : ∀ {g : ℝ → H} (hg_m : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
        {C : ℝ} (hC : 0 ≤ C) (hg_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖g s‖ ≤ C),
        ContinuousOn (fun r ↦ ∫ s in Ioo 0 r, b.spectralSemigroupOp ev hev (r - s) (g s))
          (Icc 0 T) := fun {g} hg_m {C} hC hg_bd ↦ by
      have hg_lp : IntegrableOn (fun s ↦ ‖g s‖ ^ (2 : ℝ)) (Ioo 0 T) volume :=
        (integrableOn_const (C := C ^ (2 : ℝ)) (by simp)).mono'
          ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
            hg_m.norm)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hg_bd s hs) (by norm_num))
      have hfac := continuousOn_factorizationOp b hev hgap.tendsto_atTop (p := 2) (η := 1)
        (by norm_num) (by norm_num) (by norm_num) hT le_rfl hg_m hg_lp
      refine hfac.congr fun r hr ↦ ?_
      rw [factorizationOp_apply]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
    have hcont_burg : ∀ {g : ℝ → H} (hg_m : AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
        {C : ℝ} (hC : 0 ≤ C) (hg_bd : ∀ s ∈ Ioo (0 : ℝ) T, ‖g s‖ ≤ C),
        ContinuousOn (burgersConvOp b ev hev ϑ 0 g) (Icc 0 T) := fun {g} hg_m {C} hC hg_bd ↦ by
      let pF : ℝ := 1 / (1 - ϑ) + 1
      have hpF : 1 / (1 - ϑ) < pF := lt_add_one _
      have hpF_pos : 0 < pF := lt_trans (div_pos zero_lt_one (sub_pos.mpr hϑ.2)) hpF
      have hg_lp : IntegrableOn (fun s ↦ ‖g s‖ ^ pF) (Ioo 0 T) volume :=
        (integrableOn_const (C := C ^ pF) (by simp)).mono'
          ((continuous_id.rpow_const fun _ ↦ Or.inr hpF_pos.le).comp_aestronglyMeasurable
            hg_m.norm)
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hg_bd s hs) hpF_pos.le)
      exact continuousOn_burgersConvOp b hev hgap.tendsto_atTop hϑ hpF hT le_rfl hg_m hg_lp
    have hcont_eq : ∀ {L R : ℝ → H}, ContinuousOn L (Icc 0 T) → ContinuousOn R (Icc 0 T) →
        (∀ q : ℚ, (q : ℝ) ∈ Icc 0 T → L (q : ℝ) = R (q : ℝ)) →
        ∀ r ∈ Icc (0 : ℝ) T, L r = R r := fun {L R} hLc hRc hq_eq r hr ↦ by
      obtain ⟨q, hq_le, hq_tend⟩ : ∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ Icc 0 T) ∧
          Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 r) := by
        have hmem : ∀ n : ℕ, ∃ q : ℚ, (q : ℝ) ∈ Icc 0 T ∧
            |(q : ℝ) - r| < 1 / ((n : ℝ) + 1) := fun n ↦ by
          have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          by_cases hr0 : r = 0
          · exact ⟨0, ⟨by norm_num, by simpa using hT.le⟩, by simpa [hr0] using hε⟩
          · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
            obtain ⟨q_r, hq_lt, hq_gt⟩ := exists_rat_btwn (max_lt hr_pos (sub_lt_self r hε))
            refine ⟨q_r, ⟨(le_max_left _ _).trans hq_lt.le, hq_gt.le.trans hr.2⟩, ?_⟩
            rw [abs_of_neg (sub_neg.mpr hq_gt), neg_sub]
            linarith [le_max_right (0 : ℝ) (r - 1 / ((n : ℝ) + 1))]
        choose q hq1 hq2 using hmem
        refine ⟨q, hq1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun n hn ↦ (hq2 n).trans_le ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)⟩
      have hq_within : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝[Icc 0 T] r) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_tend
          (Eventually.of_forall hq_le)
      exact tendsto_nhds_unique ((hLc r hr).tendsto.comp hq_within)
        (((hRc r hr).tendsto.comp hq_within).congr fun n ↦ (hq_eq (q n) (hq_le n)).symm)
    constructor
    · refine hcont_eq hZ_r.continuousOn
        ((((b.continuous_spectralSemigroupOp_real_apply ev hev z₀).continuousOn.add
          (hcont_drift (C := M_g * (1 + RZ))
            ((hb₀_meas.comp (measurable_id.prodMk hZ_r.measurable)).aestronglyMeasurable)
            (mul_nonneg hM.le (by linarith)) fun s hs ↦
              ((hasLinearGrowth_iff.mp hb₀).2 s hs.1 _).trans
                (mul_le_mul_of_nonneg_left
                  (add_le_add_right (hRZ s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))).add
          (hcont_burg (C := M_g * (1 + RZ))
            ((hF₀_meas.comp (measurable_id.prodMk hZ_r.measurable)).aestronglyMeasurable)
            (mul_nonneg hM.le (by linarith)) fun s hs ↦
              ((hasLinearGrowth_iff.mp hF₀).2 s hs.1 _).trans
                (mul_le_mul_of_nonneg_left
                  (add_le_add_right (hRZ s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))).add
          ((hIZ_ct ω).comp continuous_real_toNNReal).continuousOn) fun q hq ↦ ?_
      have hcoe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.1
      simpa [hcoe] using (hω q).1
    · refine hcont_eq hY_r.continuousOn
        ((((b.continuous_spectralSemigroupOp_real_apply ev hev x₀).continuousOn.add
          (hcont_drift (C := M_g * (1 + RY) + lam * (RZ + RY))
            (((hb_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable).add
              ((hZ_r.sub hY_r).const_smul lam).aestronglyMeasurable)
            (add_nonneg (mul_nonneg hM.le (by linarith))
              (mul_nonneg hlam (add_nonneg hRZ_nn hRY_nn)))
            fun s hs ↦ by
              exact (norm_add_le _ _).trans (add_le_add
                (((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
                  (mul_le_mul_of_nonneg_left
                    (add_le_add_right (hRY s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))
                (by
                  simp only [Pi.smul_apply, Pi.sub_apply]
                  rw [norm_smul, Real.norm_of_nonneg hlam]
                  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
                    (add_le_add (hRZ s ⟨hs.1.le, hs.2.le⟩) (hRY s ⟨hs.1.le, hs.2.le⟩))) hlam)))).add
          (hcont_burg (C := M_g * (1 + RY))
            ((hF_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable)
            (mul_nonneg hM.le (by linarith)) fun s hs ↦
              ((hasLinearGrowth_iff.mp hF).2 s hs.1 _).trans
                (mul_le_mul_of_nonneg_left
                  (add_le_add_right (hRY s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))).add
          ((hIY_ct ω).comp continuous_real_toNNReal).continuousOn) fun q hq ↦ ?_
      have hcoe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.1
      simpa [hcoe] using (hω q).2
  -- Prove the damped mild identity simultaneously for all t : ℝ≥0 via mode-by-mode Volterra FTC
  have hae_all : ∀ᵐ ω ∂P, ∀ N : ℕ,
      (∀ r ∈ Icc (0 : ℝ) ((N : ℝ) + 1),
        Z r.toNNReal ω = b.spectralSemigroupOp ev hev r z₀ +
          (∫ s in Ioo 0 r, b.spectralSemigroupOp ev hev (r - s) (b₀ s (Z s.toNNReal ω))) +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ F₀ s (Z s.toNNReal ω)) r + I_Z r.toNNReal ω) ∧
      (∀ r ∈ Icc (0 : ℝ) ((N : ℝ) + 1),
        Y_fb r.toNNReal ω = b.spectralSemigroupOp ev hev r x₀ +
          (∫ s in Ioo 0 r, b.spectralSemigroupOp ev hev (r - s)
            (bDrift s (Y_fb s.toNNReal ω) + lam • (Z s.toNNReal ω - Y_fb s.toNNReal ω))) +
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y_fb s.toNNReal ω)) r +
          I_Y r.toNNReal ω) :=
    ae_all_iff.mpr fun N ↦ hae_on_T ((N : ℝ) + 1) (by positivity)
  filter_upwards [hae_all] with ω hω_all
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  let T : ℝ := (N : ℝ) + 1
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨hZ_eq, hY_eq⟩ := hω_all N
  let D : ℝ → H := fun s ↦ Z s.toNNReal ω - Y_fb s.toNNReal ω
  let Δb : ℝ → H := fun s ↦ b₀ s (Z s.toNNReal ω) - bDrift s (Y_fb s.toNNReal ω)
  let ΔF : ℝ → H := fun s ↦ F₀ s (Z s.toNNReal ω) - FDrift s (Y_fb s.toNNReal ω)
  let ΔI : ℝ → H := fun s ↦ I_Z s.toNNReal ω - I_Y s.toNNReal ω
  have hZ_r : Continuous (fun s : ℝ ↦ Z s.toNNReal ω) := (hZ_cont ω).comp continuous_real_toNNReal
  have hY_r : Continuous (fun s : ℝ ↦ Y_fb s.toNNReal ω) :=
    (hY_cont ω).comp continuous_real_toNNReal
  have hD_r : Continuous D := hZ_r.sub hY_r
  have hΔI_r : Continuous ΔI := ((hIZ_ct ω).sub (hIY_ct ω)).comp continuous_real_toNNReal
  obtain ⟨RZ, hRZ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hZ_r.continuousOn
  obtain ⟨RY, hRY⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hY_r.continuousOn
  have hRZ_nn : 0 ≤ RZ := (norm_nonneg _).trans (hRZ 0 ⟨le_rfl, hT.le⟩)
  have hRY_nn : 0 ≤ RY := (norm_nonneg _).trans (hRY 0 ⟨le_rfl, hT.le⟩)
  have hΔb_int : IntegrableOn Δb (Ioo 0 T) volume :=
    (integrableOn_const (C := M_g * (1 + RZ) + M_g * (1 + RY)) (by simp)).mono'
      (((hb₀_meas.comp (measurable_id.prodMk hZ_r.measurable)).aestronglyMeasurable).sub
        ((hb_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (norm_sub_le _ _).trans (add_le_add
        (((hasLinearGrowth_iff.mp hb₀).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (hRZ s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))
        (((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (hRY s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))))
  have hΔF_int : IntegrableOn ΔF (Ioo 0 T) volume :=
    (integrableOn_const (C := M_g * (1 + RZ) + M_g * (1 + RY)) (by simp)).mono'
      (((hF₀_meas.comp (measurable_id.prodMk hZ_r.measurable)).aestronglyMeasurable).sub
        ((hF_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable))
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (norm_sub_le _ _).trans (add_le_add
        (((hasLinearGrowth_iff.mp hF₀).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (hRZ s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))
        (((hasLinearGrowth_iff.mp hF).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (hRY s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))))
  have hburg_inner : ∀ {r : ℝ} {lam' : ℝ} {g : ℝ → H}, r ∈ Icc 0 T → 0 ≤ lam' →
      AEStronglyMeasurable g (volume.restrict (Ioo 0 T)) →
      (∃ C ≥ 0, ∀ s ∈ Ioo 0 T, ‖g s‖ ≤ C) → ∀ k : ℕ,
      ⟪burgersConvOp b ev hev ϑ lam' g r, b k⟫_ℝ =
        ev k ^ ϑ * ∫ s in Ioo 0 r, Real.exp (-(ev k + lam') * (r - s)) * ⟪g s, b k⟫_ℝ :=
    fun {r lam' g} hr hlam' hg_m ⟨C, hC, hg_bd⟩ k ↦ by
      rw [burgersConvOp_apply, ← real_inner_comm _ (b k), ← innerSL_apply_apply ℝ (b k)]
      have hg_r : AEStronglyMeasurable g (volume.restrict (Ioo 0 r)) :=
        hg_m.mono_set (Ioo_subset_Ioo_right hr.2)
      have hint : IntegrableOn (fun s ↦ if hs : s < r then
          Real.exp (-lam' * (r - s)) •
            b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs) (g s) else 0)
          (Ioo 0 r) volume := by
        have hdom : IntegrableOn (fun s ↦ (HilbertBasis.spectralSmoothingConst ϑ * C) *
            (r - s) ^ (-ϑ)) (Ioo 0 r) volume :=
          (integrableOn_rpow_sub_Ioo hϑ.2 hr.1).1.const_mul _
        have hsm : AEStronglyMeasurable (fun s ↦ if hs : s < r then
            Real.exp (-lam' * (r - s)) •
              b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs) (g s) else 0)
            (volume.restrict (Ioo 0 r)) := by
          refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n s ↦
            ∑ j ∈ Finset.range n, (Real.exp (-(ev j + lam') * (r - s)) *
              ev j ^ ϑ * ⟪g s, b j⟫_ℝ) • b j) ?_ ?_
          · intro n
            refine Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun j _ ↦ ?_
            have hsc : AEStronglyMeasurable (fun s ↦ Real.exp (-(ev j + lam') * (r - s)) *
                ev j ^ ϑ * ⟪g s, b j⟫_ℝ) (volume.restrict (Ioo 0 r)) :=
              (((Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id))).mul
                continuous_const).aestronglyMeasurable.mul
                (((innerSL ℝ (b j)).continuous.comp_aestronglyMeasurable hg_r).congr
                  (Eventually.of_forall fun _ ↦ real_inner_comm _ _)))
            exact hsc.smul (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ b j) _)
          · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
            simp only [hs.2, ↓reduceDIte]
            have hhas := b.hasSum_repr (Real.exp (-lam' * (r - s)) •
              b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs.2) (g s))
            refine hhas.tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
              b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (r - s)
                (sub_pos.mpr hs.2) (g s) j, HilbertBasis.repr_apply_apply,
              real_inner_comm (b j) (g s)]
            have hexp : Real.exp (-(ev j + lam') * (r - s)) =
                Real.exp (-lam' * (r - s)) * Real.exp (-ev j * (r - s)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
        refine hdom.mono' hsm ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
        simp only [hs.2, ↓reduceDIte]
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he1 : Real.exp (-lam' * (r - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        have hsw := b.norm_spectralWeightedSemigroup_le hev (c := 0) hev hϑ.1.le (sub_pos.mpr hs.2)
        have hsw_nn := (norm_nonneg _).trans hsw
        exact (mul_le_of_le_one_left (norm_nonneg _) he1).trans
          (((b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs.2)).le_opNorm (g s)).trans
            ((mul_le_mul hsw (hg_bd s ⟨hs.1, hs.2.trans_le hr.2⟩) (norm_nonneg _) hsw_nn).trans_eq
              (by simp only [zero_div, neg_zero, zero_mul, Real.exp_zero, mul_one]; ring)))
      rw [← (innerSL ℝ (b k)).integral_comp_comm hint, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      simp only [hs.2, ↓reduceDIte]
      rw [innerSL_apply_apply, inner_smul_right, ← HilbertBasis.repr_apply_apply,
        b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (r - s) (sub_pos.mpr hs.2)
          (g s) k, HilbertBasis.repr_apply_apply, real_inner_comm (b k) (g s),
        show Real.exp (-(ev k + lam') * (r - s)) =
          Real.exp (-lam' * (r - s)) * Real.exp (-ev k * (r - s)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
  have hsemi_inner : ∀ {r : ℝ} {lam' : ℝ} {g : ℝ → H}, r ∈ Icc 0 T → 0 ≤ lam' →
      IntegrableOn g (Ioo 0 T) volume → ∀ k : ℕ,
      ⟪∫ s in Ioo 0 r, Real.exp (-lam' * (r - s)) • b.spectralSemigroupOp ev hev (r - s) (g s),
        b k⟫_ℝ =
      ∫ s in Ioo 0 r, Real.exp (-(ev k + lam') * (r - s)) * ⟪g s, b k⟫_ℝ :=
    fun {r lam' g} hr hlam' hg_i k ↦ by
      have hg_r : AEStronglyMeasurable g (volume.restrict (Ioo 0 r)) :=
        hg_i.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right hr.2)
      have hsm : AEStronglyMeasurable (fun s ↦ Real.exp (-lam' * (r - s)) •
          b.spectralSemigroupOp ev hev (r - s) (g s)) (volume.restrict (Ioo 0 r)) := by
        refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n s ↦
          ∑ j ∈ Finset.range n, (Real.exp (-(ev j + lam') * (r - s)) * ⟪g s, b j⟫_ℝ) • b j)
          ?_ ?_
        · intro n
          refine Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun j _ ↦ ?_
          have hsc : AEStronglyMeasurable (fun s ↦ Real.exp (-(ev j + lam') * (r - s)) *
              ⟪g s, b j⟫_ℝ) (volume.restrict (Ioo 0 r)) :=
            ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
              (((innerSL ℝ (b j)).continuous.comp_aestronglyMeasurable hg_r).congr
                (Eventually.of_forall fun _ ↦ real_inner_comm _ _)))
          exact hsc.smul (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ b j) _)
        · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_
          have hhas := b.hasSum_repr (Real.exp (-lam' * (r - s)) •
            b.spectralSemigroupOp ev hev (r - s) (g s))
          refine hhas.tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
            b.repr_spectralSemigroupOp, max_eq_left (sub_nonneg.mpr hs.2.le),
            HilbertBasis.repr_apply_apply, real_inner_comm (b j) (g s)]
          have hexp : Real.exp (-(ev j + lam') * (r - s)) =
              Real.exp (-lam' * (r - s)) * Real.exp (-ev j * (r - s)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
      have hint : IntegrableOn (fun s ↦ Real.exp (-lam' * (r - s)) •
          b.spectralSemigroupOp ev hev (r - s) (g s)) (Ioo 0 r) volume :=
        (hg_i.mono_set (Ioo_subset_Ioo_right hr.2)).norm.mono' hsm
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
            have he1 : Real.exp (-lam' * (r - s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
            exact (mul_le_of_le_one_left (norm_nonneg _) he1).trans
              (((b.spectralSemigroupOp ev hev (r - s)).le_opNorm (g s)).trans
                (mul_le_of_le_one_left (norm_nonneg _)
                  (b.norm_spectralSemigroupOp_le_one ev hev _))))
      rw [← real_inner_comm _ (b k), ← innerSL_apply_apply ℝ (b k),
        ← (innerSL ℝ (b k)).integral_comp_comm hint]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [innerSL_apply_apply, inner_smul_right, ← HilbertBasis.repr_apply_apply,
        b.repr_spectralSemigroupOp, max_eq_left (sub_nonneg.mpr hs.2.le),
        HilbertBasis.repr_apply_apply, real_inner_comm (b k) (g s),
        show Real.exp (-(ev k + lam') * (r - s)) =
          Real.exp (-lam' * (r - s)) * Real.exp (-ev k * (r - s)) by
          rw [← Real.exp_add]; congr 1; ring]
      ring
  -- Show equality of both sides in H by checking inner product with every basis vector b k
  refine b.repr.injective (lp.ext (funext fun k ↦ ?_))
  simp only [HilbertBasis.repr_apply_apply]
  rw [real_inner_comm (Z t ω - Y_fb t ω) (b k), real_inner_comm _ (b k)]
  have htT : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.coe_nonneg, by dsimp [T]; linarith⟩
  let u : ℝ → ℝ := fun s ↦ Real.exp (ev k * s) * ⟪D s, b k⟫_ℝ
  let rhs : ℝ → ℝ := fun s ↦
    ⟪z₀ - x₀, b k⟫_ℝ +
      (∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪Δb r, b k⟫_ℝ) +
      ev k ^ ϑ * (∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪ΔF r, b k⟫_ℝ) +
      Real.exp (ev k * s) * ⟪ΔI s, b k⟫_ℝ
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((innerSL ℝ (b k)).continuous.comp hD_r).congr fun _ ↦ real_inner_comm _ _)).continuousOn
  have hu_volterra : ∀ s ∈ Icc (0 : ℝ) T, u s + lam * ∫ r in Ioo 0 s, u r = rhs s := fun s hs ↦ by
    have hZ_s := hZ_eq s hs; have hY_s := hY_eq s hs
    have hD_s : ⟪D s, b k⟫_ℝ = ⟪Z s.toNNReal ω, b k⟫_ℝ - ⟪Y_fb s.toNNReal ω, b k⟫_ℝ :=
      inner_sub_left _ _ _
    have hZ_b0 : IntegrableOn (fun r ↦ b₀ r (Z r.toNNReal ω)) (Ioo 0 T) volume :=
      (integrableOn_const (C := M_g * (1 + RZ)) (by simp)).mono'
        (hb₀_meas.comp (measurable_id.prodMk hZ_r.measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          ((hasLinearGrowth_iff.mp hb₀).2 r hr.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (hRZ r ⟨hr.1.le, hr.2.le⟩) 1) hM.le))
    have hY_b1 : IntegrableOn (fun r ↦ bDrift r (Y_fb r.toNNReal ω) + lam • D r) (Ioo 0 T) volume :=
      ((integrableOn_const (C := M_g * (1 + RY)) (by simp)).mono'
        (hb_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          ((hasLinearGrowth_iff.mp hb).2 r hr.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (hRY r ⟨hr.1.le, hr.2.le⟩) 1) hM.le))).add
        ((hD_r.const_smul lam).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hZk : ⟪Z s.toNNReal ω, b k⟫_ℝ =
        Real.exp (-ev k * s) * ⟪z₀, b k⟫_ℝ +
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪b₀ r (Z r.toNNReal ω), b k⟫_ℝ) +
          ev k ^ ϑ * (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪F₀ r (Z r.toNNReal ω), b k⟫_ℝ) +
          ⟪I_Z s.toNNReal ω, b k⟫_ℝ := by
      rw [hZ_s, inner_add_left, inner_add_left, inner_add_left]
      have h1 : ⟪b.spectralSemigroupOp ev hev s z₀, b k⟫_ℝ =
          Real.exp (-ev k * s) * ⟪z₀, b k⟫_ℝ := by
        have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (b.isSelfAdjoint_spectralSemigroupOp ev hev s)
        have hsym : ⟪b.spectralSemigroupOp ev hev s z₀, b k⟫_ℝ =
            ⟪z₀, b.spectralSemigroupOp ev hev s (b k)⟫_ℝ := hsa z₀ (b k)
        rw [hsym, b.spectralSemigroupOp_apply_basis, max_eq_left hs.1, inner_smul_right]
      have h2 := hsemi_inner (lam' := 0) hs le_rfl hZ_b0 k
      simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, add_zero] at h2
      have h3 := hburg_inner (lam' := 0) (g := fun r ↦ F₀ r (Z r.toNNReal ω)) hs le_rfl
        (hF₀_meas.comp (measurable_id.prodMk hZ_r.measurable)).aestronglyMeasurable
        ⟨M_g * (1 + RZ), mul_nonneg hM.le (by linarith), fun r hr ↦
          ((hasLinearGrowth_iff.mp hF₀).2 r hr.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (hRZ r ⟨hr.1.le, hr.2.le⟩) 1) hM.le)⟩ k
      simp only [add_zero] at h3
      rw [h1, h2, h3]
    have hYk : ⟪Y_fb s.toNNReal ω, b k⟫_ℝ =
        Real.exp (-ev k * s) * ⟪x₀, b k⟫_ℝ +
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) *
            ⟪bDrift r (Y_fb r.toNNReal ω) + lam • D r, b k⟫_ℝ) +
          ev k ^ ϑ * (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) *
            ⟪FDrift r (Y_fb r.toNNReal ω), b k⟫_ℝ) +
          ⟪I_Y s.toNNReal ω, b k⟫_ℝ := by
      rw [hY_s, inner_add_left, inner_add_left, inner_add_left]
      have h1 : ⟪b.spectralSemigroupOp ev hev s x₀, b k⟫_ℝ =
          Real.exp (-ev k * s) * ⟪x₀, b k⟫_ℝ := by
        have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (b.isSelfAdjoint_spectralSemigroupOp ev hev s)
        have hsym : ⟪b.spectralSemigroupOp ev hev s x₀, b k⟫_ℝ =
            ⟪x₀, b.spectralSemigroupOp ev hev s (b k)⟫_ℝ := hsa x₀ (b k)
        rw [hsym, b.spectralSemigroupOp_apply_basis, max_eq_left hs.1, inner_smul_right]
      have h2 := hsemi_inner (lam' := 0) hs le_rfl hY_b1 k
      simp only [neg_zero, zero_mul, Real.exp_zero, one_smul, add_zero] at h2
      have h3 := hburg_inner (lam' := 0) (g := fun r ↦ FDrift r (Y_fb r.toNNReal ω)) hs le_rfl
        (hF_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable
        ⟨M_g * (1 + RY), mul_nonneg hM.le (by linarith), fun r hr ↦
          ((hasLinearGrowth_iff.mp hF).2 r hr.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (hRY r ⟨hr.1.le, hr.2.le⟩) 1) hM.le)⟩ k
      simp only [add_zero] at h3
      rw [h1, h2, h3]
    have hmul_exp : ∀ (g : ℝ → H), IntegrableOn g (Ioo 0 T) volume →
        Real.exp (ev k * s) * (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪g r, b k⟫_ℝ) =
        ∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪g r, b k⟫_ℝ := fun g _ ↦ by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hF0_i : IntegrableOn (fun r ↦ F₀ r (Z r.toNNReal ω)) (Ioo 0 T) volume :=
      (integrableOn_const (C := M_g * (1 + RZ)) (by simp)).mono'
        (hF₀_meas.comp (measurable_id.prodMk hZ_r.measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          ((hasLinearGrowth_iff.mp hF₀).2 r hr.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (hRZ r ⟨hr.1.le, hr.2.le⟩) 1) hM.le))
    have hFY_i : IntegrableOn (fun r ↦ FDrift r (Y_fb r.toNNReal ω)) (Ioo 0 T) volume :=
      (integrableOn_const (C := M_g * (1 + RY)) (by simp)).mono'
        (hF_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          ((hasLinearGrowth_iff.mp hF).2 r hr.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (hRY r ⟨hr.1.le, hr.2.le⟩) 1) hM.le))
    have hinner_exp_int : ∀ (g : ℝ → H), IntegrableOn g (Ioo 0 T) volume →
        IntegrableOn (fun r ↦ Real.exp (ev k * r) * ⟪g r, b k⟫_ℝ) (Ioo 0 s) volume := fun g hg ↦
      ((hg.mono_set (Ioo_subset_Ioo_right hs.2)).norm.const_mul
          (Real.exp (ev k * T) * ‖b k‖)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
            (hg.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right hs.2))).congr
            (Eventually.of_forall fun _ ↦ real_inner_comm _ _)))
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have he : Real.exp (ev k * r) ≤ Real.exp (ev k * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr.2.le.trans hs.2) (hev k))
          exact (mul_le_mul he (abs_real_inner_le_norm _ _) (abs_nonneg _)
            (Real.exp_pos _).le).trans_eq (by ring))
    have hU_eq : u s = Real.exp (ev k * s) * ⟪Z s.toNNReal ω, b k⟫_ℝ -
        Real.exp (ev k * s) * ⟪Y_fb s.toNNReal ω, b k⟫_ℝ := by
      dsimp [u]; rw [hD_s, mul_sub]
    rw [hU_eq, hZk, hYk]
    simp only [mul_add, ← mul_assoc (Real.exp (ev k * s)) (Real.exp (-ev k * s)), ← Real.exp_add,
      show ev k * s + -ev k * s = 0 by ring, Real.exp_zero, one_mul,
      mul_left_comm (Real.exp (ev k * s)) (ev k ^ ϑ)]
    rw [hmul_exp _ hZ_b0, hmul_exp _ hY_b1, hmul_exp _ hF0_i, hmul_exp _ hFY_i]
    have hsplit_b : (∫ r in Ioo 0 s, Real.exp (ev k * r) *
        ⟪bDrift r (Y_fb r.toNNReal ω) + lam • D r, b k⟫_ℝ) =
        (∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪bDrift r (Y_fb r.toNNReal ω), b k⟫_ℝ) +
        lam * ∫ r in Ioo 0 s, u r := by
      have hYb_i : IntegrableOn (fun r ↦ bDrift r (Y_fb r.toNNReal ω)) (Ioo 0 T) volume :=
        (integrableOn_const (C := M_g * (1 + RY)) (by simp)).mono'
          (hb_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
            ((hasLinearGrowth_iff.mp hb).2 r hr.1 _).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right (hRY r ⟨hr.1.le, hr.2.le⟩) 1) hM.le))
      have hD_i : IntegrableOn (fun r ↦ D r) (Ioo 0 T) volume :=
        hD_r.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← integral_const_mul, ← integral_add (hinner_exp_int _ hYb_i)
        ((hinner_exp_int _ hD_i).const_mul lam)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [inner_add_left, real_inner_smul_left]; ring
    have hsub_b : (∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪b₀ r (Z r.toNNReal ω), b k⟫_ℝ) -
        (∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪bDrift r (Y_fb r.toNNReal ω), b k⟫_ℝ) =
        ∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪Δb r, b k⟫_ℝ := by
      have hYb_i : IntegrableOn (fun r ↦ bDrift r (Y_fb r.toNNReal ω)) (Ioo 0 T) volume :=
        (integrableOn_const (C := M_g * (1 + RY)) (by simp)).mono'
          (hb_meas.comp (measurable_id.prodMk hY_r.measurable)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
            ((hasLinearGrowth_iff.mp hb).2 r hr.1 _).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right (hRY r ⟨hr.1.le, hr.2.le⟩) 1) hM.le))
      rw [← integral_sub (hinner_exp_int _ hZ_b0) (hinner_exp_int _ hYb_i)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      dsimp [Δb]; rw [inner_sub_left]; ring
    have hsub_F : (∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪F₀ r (Z r.toNNReal ω), b k⟫_ℝ) -
        (∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪FDrift r (Y_fb r.toNNReal ω), b k⟫_ℝ) =
        ∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪ΔF r, b k⟫_ℝ := by
      rw [← integral_sub (hinner_exp_int _ hF0_i) (hinner_exp_int _ hFY_i)]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      dsimp [ΔF]; rw [inner_sub_left]; ring
    rw [hsplit_b]; dsimp [rhs, ΔI]; rw [inner_sub_left, inner_sub_left, ← hsub_b, ← hsub_F]; ring
  have hvol := scalar_volterra_inversion hT.le hu_cont hu_volterra htT
  -- Multiply hvol by exp(-ev k * t) and apply exp_damping_kernel_integral + Fubini
  have hD_t_eq : ⟪D (t : ℝ), b k⟫_ℝ = Real.exp (-ev k * (t : ℝ)) * u (t : ℝ) := by
    dsimp [u]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hD_coe : D (t : ℝ) = Z t ω - Y_fb t ω := by dsimp [D]; simp
  rw [← hD_coe, hD_t_eq, hvol, mul_sub]
  -- Evaluate each of the 4 terms in rhs
  have hΔb_k_int : IntegrableOn (fun s ↦ ⟪Δb s, b k⟫_ℝ) (Ioo 0 (t : ℝ)) volume :=
    ((hΔb_int.mono_set (Ioo_subset_Ioo_right htT.2)).norm.const_mul ‖b k‖).mono'
      (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
        (hΔb_int.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right htT.2))).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _))
  have hΔF_k_int : IntegrableOn (fun s ↦ ⟪ΔF s, b k⟫_ℝ) (Ioo 0 (t : ℝ)) volume :=
    ((hΔF_int.mono_set (Ioo_subset_Ioo_right htT.2)).norm.const_mul ‖b k‖).mono'
      (((innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable
        (hΔF_int.aestronglyMeasurable.mono_set (Ioo_subset_Ioo_right htT.2))).congr
        (Eventually.of_forall fun _ ↦ real_inner_comm _ _))
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _))
  have hsplit_rhs : Real.exp (-ev k * (t : ℝ)) * (lam * ∫ s in Ioo 0 (t : ℝ),
        Real.exp (-lam * ((t : ℝ) - s)) * rhs s) =
      lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (Real.exp (-ev k * s) * ⟪z₀ - x₀, b k⟫_ℝ)) +
      lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪Δb r, b k⟫_ℝ)) +
      ev k ^ ϑ * (lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪ΔF r, b k⟫_ℝ))) +
      lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * ⟪ΔI s, b k⟫_ℝ) := by
    have hpull : Real.exp (-ev k * (t : ℝ)) * (lam * ∫ s in Ioo 0 (t : ℝ),
          Real.exp (-lam * ((t : ℝ) - s)) * rhs s) =
        lam * ∫ s in Ioo 0 (t : ℝ),
          Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * (Real.exp (-ev k * s) * rhs s) := by
      rw [mul_left_comm, ← integral_const_mul]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hpull]
    have hterm_eq : ∀ s ∈ Ioo 0 (t : ℝ),
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * (Real.exp (-ev k * s) * rhs s) =
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * (Real.exp (-ev k * s) * ⟪z₀ - x₀, b k⟫_ℝ) +
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪Δb r, b k⟫_ℝ) +
        ev k ^ ϑ * (Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪ΔF r, b k⟫_ℝ)) +
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * ⟪ΔI s, b k⟫_ℝ := fun s _ ↦ by
      have hconv_s : ∀ (g : ℝ → ℝ),
          Real.exp (-ev k * s) * (∫ r in Ioo 0 s, Real.exp (ev k * r) * g r) =
          ∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * g r := fun g ↦ by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      simp only [rhs, mul_add]
      rw [hconv_s, mul_left_comm (Real.exp (-ev k * s)) (ev k ^ ϑ), hconv_s,
        ← mul_assoc (Real.exp (-ev k * s)), ← Real.exp_add,
        show -ev k * s + ev k * s = 0 by ring, Real.exp_zero, one_mul]
      ring
    have hi1 : IntegrableOn (fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
        (Real.exp (-ev k * s) * ⟪z₀ - x₀, b k⟫_ℝ)) (Ioo 0 (t : ℝ)) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi2 : IntegrableOn (fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
        (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪Δb r, b k⟫_ℝ)) (Ioo 0 (t : ℝ)) volume := by
      have hcont : ContinuousOn (fun s ↦ ∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪Δb r, b k⟫_ℝ)
          (Icc 0 (t : ℝ)) := by
        have hint_T : IntegrableOn (fun r ↦ Real.exp (ev k * r) * ⟪Δb r, b k⟫_ℝ)
            (uIcc 0 (t : ℝ)) volume := by
          rw [uIcc_of_le t.coe_nonneg, integrableOn_Icc_iff_integrableOn_Ioo]
          exact (hΔb_k_int.norm.const_mul (Real.exp (ev k * (t : ℝ)))).mono'
            ((Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
              hΔb_k_int.aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.le (hev k))) (abs_nonneg _))
        refine ((intervalIntegral.continuousOn_primitive_interval hint_T).mono
          (by rw [uIcc_of_le t.coe_nonneg])).congr fun s hs ↦ by
            dsimp only
            rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      have hcont_prod : ContinuousOn (fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (Real.exp (-ev k * s) * ∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪Δb r, b k⟫_ℝ))
          (Icc 0 (t : ℝ)) :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          |>.continuousOn).mul (((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn).mul hcont)
      refine (hcont_prod.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun s _ ↦ ?_)
        measurableSet_Ioo
      dsimp only; congr 1; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hi3 : IntegrableOn (fun s ↦ ev k ^ ϑ * (Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
        (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪ΔF r, b k⟫_ℝ))) (Ioo 0 (t : ℝ)) volume := by
      have hcont : ContinuousOn (fun s ↦ ∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪ΔF r, b k⟫_ℝ)
          (Icc 0 (t : ℝ)) := by
        have hint_T : IntegrableOn (fun r ↦ Real.exp (ev k * r) * ⟪ΔF r, b k⟫_ℝ)
            (uIcc 0 (t : ℝ)) volume := by
          rw [uIcc_of_le t.coe_nonneg, integrableOn_Icc_iff_integrableOn_Ioo]
          exact (hΔF_k_int.norm.const_mul (Real.exp (ev k * (t : ℝ)))).mono'
            ((Real.continuous_exp.comp
              (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
              hΔF_k_int.aestronglyMeasurable)
            ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2.le (hev k))) (abs_nonneg _))
        refine ((intervalIntegral.continuousOn_primitive_interval hint_T).mono
          (by rw [uIcc_of_le t.coe_nonneg])).congr fun s hs ↦ by
            dsimp only
            rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
      have hcont_prod : ContinuousOn (fun s ↦ ev k ^ ϑ * (Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (Real.exp (-ev k * s) * ∫ r in Ioo 0 s, Real.exp (ev k * r) * ⟪ΔF r, b k⟫_ℝ)))
          (Icc 0 (t : ℝ)) :=
        (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          |>.continuousOn).mul (((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).continuousOn).mul hcont)).const_mul (ev k ^ ϑ)
      refine (hcont_prod.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun s _ ↦ ?_)
        measurableSet_Ioo
      dsimp only; congr 2; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hi4 : IntegrableOn (fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * ⟪ΔI s, b k⟫_ℝ)
        (Ioo 0 (t : ℝ)) volume :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (((innerSL ℝ (b k)).continuous.comp hΔI_r).congr fun _ ↦ real_inner_comm _ _)).continuousOn
        |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hi12 : IntegrableOn (fun s ↦
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * (Real.exp (-ev k * s) * ⟪z₀ - x₀, b k⟫_ℝ) +
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪Δb r, b k⟫_ℝ))
        (Ioo 0 (t : ℝ)) volume := hi1.add hi2
    have hi123 : IntegrableOn (fun s ↦
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * (Real.exp (-ev k * s) * ⟪z₀ - x₀, b k⟫_ℝ) +
        Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪Δb r, b k⟫_ℝ) +
        ev k ^ ϑ * (Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
          (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪ΔF r, b k⟫_ℝ)))
        (Ioo 0 (t : ℝ)) volume := hi12.add hi3
    rw [setIntegral_congr_fun measurableSet_Ioo hterm_eq,
      integral_add hi123 hi4, integral_add hi12 hi3,
      integral_add hi1 hi2, integral_const_mul]
    ring
  rw [hsplit_rhs]
  -- Simplify each of the 4 differences
  have ht1 : Real.exp (-ev k * (t : ℝ)) * ⟪z₀ - x₀, b k⟫_ℝ -
      lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
        (Real.exp (-ev k * s) * ⟪z₀ - x₀, b k⟫_ℝ)) =
      ⟪Real.exp (-lam * (t : ℝ)) • b.spectralSemigroupOp ev hev (t : ℝ) (z₀ - x₀), b k⟫_ℝ := by
    have hmul : (fun s ↦ Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
        (Real.exp (-ev k * s) * ⟪z₀ - x₀, b k⟫_ℝ)) =
        fun s ↦ (Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * Real.exp (-ev k * (s - 0))) *
          ⟪z₀ - x₀, b k⟫_ℝ := by ext s; simp [mul_assoc]
    rw [hmul, integral_mul_const, ← mul_assoc, exp_damping_kernel_integral t.coe_nonneg]
    have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (b.isSelfAdjoint_spectralSemigroupOp ev hev (t : ℝ))
    have hsym : ⟪b.spectralSemigroupOp ev hev (t : ℝ) (z₀ - x₀), b k⟫_ℝ =
        ⟪z₀ - x₀, b.spectralSemigroupOp ev hev (t : ℝ) (b k)⟫_ℝ := hsa (z₀ - x₀) (b k)
    rw [real_inner_smul_left, hsym,
      b.spectralSemigroupOp_apply_basis, max_eq_left t.coe_nonneg, inner_smul_right,
      show Real.exp (-(ev k + lam) * ((t : ℝ) - 0)) =
        Real.exp (-lam * (t : ℝ)) * Real.exp (-ev k * (t : ℝ)) by
        rw [← Real.exp_add]; congr 1; ring]
    simp; ring
  have ht2 : Real.exp (-ev k * (t : ℝ)) *
        (∫ r in Ioo 0 (t : ℝ), Real.exp (ev k * r) * ⟪Δb r, b k⟫_ℝ) -
      lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
        (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪Δb r, b k⟫_ℝ)) =
      ⟪∫ s in Ioo 0 (t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) •
        b.spectralSemigroupOp ev hev ((t : ℝ) - s) (Δb s), b k⟫_ℝ := by
    have h1 : Real.exp (-ev k * (t : ℝ)) *
          (∫ r in Ioo 0 (t : ℝ), Real.exp (ev k * r) * ⟪Δb r, b k⟫_ℝ) =
        ∫ u in Ioo 0 (t : ℝ), Real.exp (-ev k * ((t : ℝ) - u)) * ⟪Δb u, b k⟫_ℝ := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h1, damped_scalar_conv_fubini (hev k) hlam t.coe_nonneg hΔb_k_int,
      hsemi_inner htT hlam hΔb_int k]
  have ht3 : Real.exp (-ev k * (t : ℝ)) * (ev k ^ ϑ *
        (∫ r in Ioo 0 (t : ℝ), Real.exp (ev k * r) * ⟪ΔF r, b k⟫_ℝ)) -
      ev k ^ ϑ * (lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) *
        (∫ r in Ioo 0 s, Real.exp (-ev k * (s - r)) * ⟪ΔF r, b k⟫_ℝ))) =
      ⟪burgersConvOp b ev hev ϑ lam ΔF (t : ℝ), b k⟫_ℝ := by
    have h1 : Real.exp (-ev k * (t : ℝ)) *
          (∫ r in Ioo 0 (t : ℝ), Real.exp (ev k * r) * ⟪ΔF r, b k⟫_ℝ) =
        ∫ u in Ioo 0 (t : ℝ), Real.exp (-ev k * ((t : ℝ) - u)) * ⟪ΔF u, b k⟫_ℝ := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [mul_left_comm (Real.exp (-ev k * (t : ℝ))), h1, ← mul_sub,
      damped_scalar_conv_fubini (hev k) hlam t.coe_nonneg hΔF_k_int,
      hburg_inner htT hlam hΔF_int.aestronglyMeasurable
        ⟨M_g * (1 + RZ) + M_g * (1 + RY), add_nonneg (mul_nonneg hM.le (by linarith))
          (mul_nonneg hM.le (by linarith)), fun s hs ↦ (norm_sub_le _ _).trans (add_le_add
            (((hasLinearGrowth_iff.mp hF₀).2 s hs.1 _).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right (hRZ s ⟨hs.1.le, hs.2.le⟩) 1) hM.le))
            (((hasLinearGrowth_iff.mp hF).2 s hs.1 _).trans
              (mul_le_mul_of_nonneg_left
                (add_le_add_right (hRY s ⟨hs.1.le, hs.2.le⟩) 1) hM.le)))⟩ k]
  have ht4 : Real.exp (-ev k * (t : ℝ)) * (Real.exp (ev k * (t : ℝ)) * ⟪ΔI (t : ℝ), b k⟫_ℝ) -
      lam * (∫ s in Ioo 0 (t : ℝ), Real.exp (-(ev k + lam) * ((t : ℝ) - s)) * ⟪ΔI s, b k⟫_ℝ) =
      ⟪I_diff t ω, b k⟫_ℝ := by
    rw [← mul_assoc, ← Real.exp_add, show -ev k * (t : ℝ) + ev k * (t : ℝ) = 0 by ring,
      Real.exp_zero, one_mul]
    dsimp [I_diff, ΔI]
    simp only [Real.toNNReal_coe]
    rw [dampedMildConv_apply, inner_sub_left (I_Z t ω - I_Y t ω), real_inner_smul_left]
    congr 1; congr 1
    have hfac_eq : factorizationOp b ev hev 1 lam
          (fun s ↦ I_Z s.toNNReal ω - I_Y s.toNNReal ω) (t : ℝ) =
        ∫ s in Ioo 0 (t : ℝ), Real.exp (-lam * ((t : ℝ) - s)) •
          b.spectralSemigroupOp ev hev ((t : ℝ) - s) (ΔI s) := by
      rw [factorizationOp_apply]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp [ΔI]
    rw [hfac_eq, hsemi_inner htT hlam
      (hΔI_r.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) k]
  rw [inner_add_left, inner_add_left, inner_add_left]
  dsimp [rhs]
  simp only [mul_add]
  linarith [ht1, ht2, ht3, ht4]

end DampedVariationOfConstants

end PaperLib.ProbabilityTheory
