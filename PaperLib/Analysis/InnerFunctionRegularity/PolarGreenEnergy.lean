module

public import PaperLib.Analysis.InnerFunctionRegularity.PolarRegions

import PaperLib.Analysis.InnerFunctionRegularity.PolarGreenIdentity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Global and Carleson-Square Littlewood–Paley $L^2$ Energy Bounds

Unconditional $L^2$ Littlewood–Paley energy estimates on the open unit disc
`Metric.ball (0 : ℂ) 1` and on polar Carleson squares `Complex.garnettCarlesonSquare θ₀ h`
for holomorphic maps bounded by $1$ in modulus, proved under standard Lean axioms.

## Main declarations

- `Complex.littlewoodPaleyEnergy_unitDisc_le`
- `Complex.littlewoodPaleyEnergy_garnettCarlesonSquare_le`
-/

public section

namespace Complex

open MeasureTheory Metric Real Set Filter Topology
open scoped ENNReal

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma pcirc_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    pcirc r θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pcirc hr0]; exact hr1

private lemma one_sub_norm_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ :=
  sub_pos.mpr (mem_ball_zero_iff.mp hz)

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma measurable_open_indicator_of_continuousOn {s : Set ℂ} {g : ℂ → ℝ≥0∞}
    (hs : IsOpen s) (hg : ContinuousOn g s) : Measurable (s.indicator g) :=
  measurable_of_isOpen fun u hu ↦ by
    rw [show s.indicator g ⁻¹' u =
        (s ∩ g ⁻¹' u) ∪ (sᶜ ∩ (fun _ : ℂ ↦ (0 : ℝ≥0∞)) ⁻¹' u) by
      ext x; by_cases hx : x ∈ s <;> simp [hx]]
    exact (hg.isOpen_inter_preimage hs hu).measurableSet.union
      (hs.measurableSet.compl.inter (measurable_const hu.measurableSet))

private lemma diskMobiusSub_eq_fn (a : ℂ) :
    diskMobiusSub a = fun z ↦ (z - a) / (1 - (starRingEnd ℂ) a * z) :=
  funext fun z ↦ by rw [diskMobiusSub_def, Complex.star_def]

private lemma integrable_prod_Ioc_of_continuousOn {G : ℝ → ℝ → ℝ} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc r₁ r₂ ×ˢ Icc θ₁ θ₂)) :
    Integrable (Function.uncurry G)
      ((volume.restrict (Ioc r₁ r₂)).prod (volume.restrict (Ioc θ₁ θ₂))) := by
  rw [Measure.prod_restrict]
  exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma setLIntegral_unitDisc_eq_polar {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in ball (0 : ℂ) 1, F z) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, F (pcirc r θ) := by
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hsym : Measurable Complex.polarCoord.symm :=
    (Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm).measurable
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator F (Complex.polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((hF.indicator measurableSet_ball).comp hsym)
  rw [show _root_.polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0 : ℝ), (∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r •
      (ball (0 : ℂ) 1).indicator F (Complex.polarCoord.symm (r, θ))) = (Ioo (0 : ℝ) 1).indicator
        (fun r ↦ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, F (pcirc r θ)) r := fun r hr ↦ by
    by_cases hr1 : r < 1
    · rw [indicator_of_mem (show r ∈ Ioo (0 : ℝ) 1 from ⟨hr, hr1⟩)]
      simp_rw [smul_eq_mul]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
      have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hr1
      rw [indicator_of_mem hmem, Complex.polarCoord_symm_apply, pcirc, Complex.exp_mul_I]
      simp [mul_add]
    · rw [indicator_of_notMem (fun (h : r ∈ Ioo (0 : ℝ) 1) ↦ hr1 h.2)]
      refine (setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_).trans lintegral_zero
      have hnot : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr]; exact hr1
      rw [indicator_of_notMem hnot, smul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]

private lemma littlewoodPaley_annulus_bound {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {a b : ℝ} (ha0 : 0 < a) (ha_half : a ≤ 1 / 2) (hab : a < b) (hb1 : b < 1) :
    ∫ r in a..b, ∫ θ in (-π)..π, Real.log (b / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r ≤
      π / 2 + 8 * π * √a := by
  have hgreen := green_second_identity_garnettPolarBox_log_div hf (c := b) (θ₁ := -π) (θ₂ := π)
    (ha0.trans hab) ha0 hab.le hb1 (by linarith [pi_pos])
  have hterm_b : ∫ θ in (-π)..π, Real.log (b / b) * b *
      deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) b = 0 := by
    simp [div_self (ha0.trans hab).ne']
  have hpcirc_pi : ∀ r : ℝ, pcirc r π = pcirc r (-π) := fun r ↦ by
    simp only [pcirc, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
      inv_one]
  have hterm_ang :
      (∫ r in a..b, (Real.log (b / r) / r) * deriv (fun φ : ℝ ↦ ‖f (pcirc r φ)‖ ^ 2) π) -
      (∫ r in a..b, (Real.log (b / r) / r) *
        deriv (fun φ : ℝ ↦ ‖f (pcirc r φ)‖ ^ 2) (-π)) = 0 :=
    sub_eq_zero.mpr <| intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le hab.le] at hr
      rw [deriv_norm_sq_angular_eq hf (ha0.le.trans hr.1) (hr.2.trans_lt hb1) π,
        deriv_norm_sq_angular_eq hf (ha0.le.trans hr.1) (hr.2.trans_lt hb1) (-π)]
      change Real.log (b / r) / r *
          (2 * (star (f (pcirc r π)) * (Complex.I * pcirc r π * deriv f (pcirc r π))).re) =
        Real.log (b / r) / r *
          (2 * (star (f (pcirc r (-π))) *
            (Complex.I * pcirc r (-π) * deriv f (pcirc r (-π)))).re)
      rw [hpcirc_pi r]
  have hu_b : ∫ θ in (-π)..π, ‖f (pcirc b θ)‖ ^ 2 ≤ 2 * π := by
    have hcont : Continuous (fun θ : ℝ ↦ ‖f (pcirc b θ)‖ ^ 2) :=
      (continuous_norm.comp (hf.continuousOn.comp_continuous (by fun_prop)
        (pcirc_mem_ball (ha0.trans hab).le hb1))).pow 2
    have hle := intervalIntegral.integral_mono_on (by linarith [pi_pos])
      (hcont.intervalIntegrable (-π) π) (continuousOn_const.intervalIntegrable (μ := volume))
      fun θ _ ↦ pow_le_one₀ (norm_nonneg _) (hb _ (pcirc_mem_ball (ha0.trans hab).le hb1 θ))
    simpa [sub_neg_eq_add, two_mul] using hle
  have hu_a : 0 ≤ ∫ θ in (-π)..π, ‖f (pcirc a θ)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun _ _ ↦ sq_nonneg _
  have hlog_a : Real.log (b / a) * a ≤ 2 * √a := by
    have hsqrt : 0 < √a := Real.sqrt_pos.mpr ha0
    have h1 : Real.log (b / a) ≤ Real.log (1 / a) :=
      Real.log_le_log (div_pos (ha0.trans hab) ha0) (div_le_div_of_nonneg_right hb1.le ha0.le)
    have h2 : Real.log (1 / a) = 2 * Real.log (1 / √a) := by
      rw [show (1 : ℝ) / a = (1 / √a) ^ 2 by rw [div_pow, one_pow, Real.sq_sqrt ha0.le],
        Real.log_pow]
      norm_num
    have h3 : Real.log (1 / √a) ≤ 1 / √a := by
      linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt)]
    have h4 : Real.log (b / a) ≤ 2 * (1 / √a) := by linarith
    calc Real.log (b / a) * a ≤ (2 * (1 / √a)) * a := mul_le_mul_of_nonneg_right h4 ha0.le
      _ = (2 * (1 / √a)) * (√a * √a) := by rw [Real.mul_self_sqrt ha0.le]
      _ = 2 * √a := by field_simp [hsqrt.ne']
  have hterm_a : -(∫ θ in (-π)..π, Real.log (b / a) * a *
      deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) a) ≤ 32 * π * √a := by
    have hlog_nn : 0 ≤ Real.log (b / a) * a :=
      mul_nonneg (Real.log_nonneg ((one_le_div ha0).mpr hab.le)) ha0.le
    have hpt : ∀ θ : ℝ, |Real.log (b / a) * a * deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) a| ≤
        16 * √a := fun θ ↦ by
      have hz := pcirc_mem_ball ha0.le (hab.trans hb1) θ
      have hf'_le : ‖deriv f (pcirc a θ)‖ ≤ 4 := by
        have hsp := norm_deriv_le_two_mul_one_sub_norm_div_of_ball hf hb hz
        rw [norm_pcirc ha0.le] at hsp
        exact hsp.trans
          ((div_le_iff₀ (by linarith)).mpr (by linarith [norm_nonneg (f (pcirc a θ))]))
      have hd_le : |deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) a| ≤ 8 :=
        (abs_deriv_norm_sq_radial_le hf hb ha0.le (hab.trans hb1) θ).trans (by linarith)
      rw [abs_mul, abs_of_nonneg hlog_nn]; nlinarith [Real.sqrt_nonneg a]
    have habs := intervalIntegral.abs_integral_le_integral_abs (a := -π) (b := π) (μ := volume)
      (f := fun θ ↦ Real.log (b / a) * a * deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) a)
      (by linarith [pi_pos])
    have hint_abs := (intervalIntegrable_deriv_radial hf (c := b) (θ₁ := -π) (θ₂ := π) ha0
      (hab.trans hb1) (by linarith [pi_pos])).norm
    have hle := intervalIntegral.integral_mono_on (by linarith [pi_pos]) hint_abs
      (continuousOn_const.intervalIntegrable (μ := volume)) fun θ _ ↦ hpt θ
    simp only [intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs] at hle
    linarith [neg_le_abs (∫ θ in (-π)..π, Real.log (b / a) * a *
      deriv (fun s : ℝ ↦ ‖f (pcirc s θ)‖ ^ 2) a)]
  linarith

/-- **Global $L^2$ Littlewood–Paley energy bound on the unit disc**: for every holomorphic function
$f : \mathbb{C} \to \mathbb{C}$ on $\mathbb{D}$ with $\|f(z)\| \le 1$ on $\mathbb{D}$,
$\int_{\mathbb{D}} (1 - \|z\|) \|f'(z)\|^2 \, dA(z) \le \frac{\pi}{2}$. -/
theorem littlewoodPaleyEnergy_unitDisc_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) :
    (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2)) ≤
      ENNReal.ofReal (π / 2) := by
  have hf1 := hf.deriv isOpen_ball
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 4) ^ 2
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 4)
  have ha0 : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have ha_half : ∀ n, a n ≤ 1 / 2 := fun n ↦ by
    dsimp [a]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb1 : ∀ n, b n < 1 := fun n ↦ by
    dsimp [b]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 4) by positivity]
  have hab : ∀ n, a n < b n := fun n ↦ by
    have hge : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 4) hge
    have h2 : a n ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    dsimp [b]; linarith
  have ha_anti : Antitone a := fun _ _ hmn ↦
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (by gcongr) 2)
  have hb_mono : Monotone b := fun m n hmn ↦ by
    dsimp [b]
    linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 4)
      (by gcongr : (m : ℝ) + 4 ≤ (n : ℝ) + 4)]
  let S : ℕ → Set ℂ := fun n ↦ {z : ℂ | a n < ‖z‖ ∧ ‖z‖ < b n}
  have hS_open : ∀ n, IsOpen (S n) := fun n ↦
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let F : ℕ → ℂ → ℝ≥0∞ := fun n ↦ (S n).indicator fun z ↦
    ENNReal.ofReal (Real.log (b n / ‖z‖) * ‖deriv f z‖ ^ 2)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦ by
    refine measurable_open_indicator_of_continuousOn (hS_open n)
      (ENNReal.continuous_ofReal.comp_continuousOn ?_)
    have hlog : ContinuousOn (fun z : ℂ ↦ Real.log (b n / ‖z‖)) (S n) :=
      ContinuousOn.log (continuousOn_const.div continuous_norm.continuousOn
        fun z (hz : z ∈ S n) ↦ ((ha0 n).trans hz.1).ne')
        fun z (hz : z ∈ S n) ↦ (div_pos ((ha0 n).trans (hab n)) ((ha0 n).trans hz.1)).ne'
    exact hlog.mul ((continuous_norm.comp_continuousOn (hf1.continuousOn.mono
      fun z (hz : z ∈ S n) ↦ mem_ball_zero_iff.mpr (hz.2.trans (hb1 n)))).pow 2)
  have hF_mono : Monotone F := fun m n hmn z ↦ by
    dsimp [F]
    by_cases hm : z ∈ S m
    · have hn : z ∈ S n := ⟨(ha_anti hmn).trans_lt hm.1, hm.2.trans_le (hb_mono hmn)⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (Real.log_le_log (div_pos ((ha0 m).trans (hab m)) ((ha0 m).trans hm.1))
          (div_le_div_of_nonneg_right (hb_mono hmn) ((ha0 m).trans hm.1).le)) (sq_nonneg _))
    · rw [indicator_of_notMem hm]; exact bot_le
  have hFn_le : ∀ n, (∫⁻ z in ball (0 : ℂ) 1, F n z) ≤
      ENNReal.ofReal (π / 2 + 8 * π * √(a n)) := by
    intro n; rw [setLIntegral_unitDisc_eq_polar (hF_meas n)]
    have hsub : Ioo (a n) (b n) ⊆ Ioo (0 : ℝ) 1 := fun r hr ↦
      ⟨(ha0 n).trans hr.1, hr.2.trans (hb1 n)⟩
    have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * (∫⁻ θ in Ioo (-π) π, F n (pcirc r θ)) =
        (Ioo (a n) (b n)).indicator (fun r ↦ ENNReal.ofReal (∫ θ in (-π)..π,
          Real.log (b n / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r)) r := fun r hr ↦ by
      by_cases hmem : r ∈ Ioo (a n) (b n)
      · rw [indicator_of_mem hmem]
        have hcont : ContinuousOn (fun θ : ℝ ↦ Real.log (b n / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r)
            (Icc (-π) π) :=
          (continuousOn_const.mul ((continuous_norm.comp (hf1.continuousOn.comp_continuous
            (by fun_prop) (pcirc_mem_ball hr.1.le hr.2))).pow 2).continuousOn).mul
            continuousOn_const
        have hnn : ∀ θ, 0 ≤ Real.log (b n / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r := fun θ ↦
          mul_nonneg (mul_nonneg (Real.log_nonneg ((one_le_div hr.1).mpr hmem.2.le)) (sq_nonneg _))
            hr.1.le
        rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
          ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
            (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦ hnn θ),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
        have hSm : pcirc r θ ∈ S n := by
          simp only [S, mem_ofPred_eq, norm_pcirc hr.1.le]; exact hmem
        dsimp [F]; rw [indicator_of_mem hSm, norm_pcirc hr.1.le, ← ENNReal.ofReal_mul hr.1.le]
        congr 1; ring
      · rw [indicator_of_notMem hmem]
        refine mul_eq_zero.mpr (Or.inr
          ((setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_).trans lintegral_zero))
        have hSm : pcirc r θ ∉ S n := by
          simp only [S, mem_ofPred_eq, norm_pcirc hr.1.le]; exact hmem
        dsimp [F]; rw [indicator_of_notMem hSm]
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
    have hbox_c : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (b n / p.1) *
        ‖deriv f (pcirc p.1 p.2)‖ ^ 2 * p.1) (Icc (a n) (b n) ×ˢ Icc (-π) π) := by
      set B := Icc (a n) (b n) ×ˢ Icc (-π) π
      have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (b n / p.1)) B :=
        ContinuousOn.log (continuousOn_const.div continuousOn_fst
          fun p (hp : p ∈ B) ↦ ((ha0 n).trans_le hp.1.1).ne')
          fun p (hp : p ∈ B) ↦ (div_pos ((ha0 n).trans (hab n)) ((ha0 n).trans_le hp.1.1)).ne'
      have hmap : MapsTo (fun p : ℝ × ℝ ↦ pcirc p.1 p.2) B (ball (0 : ℂ) 1) := fun p hp ↦
        pcirc_mem_ball ((ha0 n).trans_le hp.1.1).le (hp.1.2.trans_lt (hb1 n)) p.2
      exact (hlog.mul ((continuous_norm.comp_continuousOn (hf1.continuousOn.comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ pcirc p.1 p.2).continuousOn hmap)).pow 2)).mul
        continuousOn_fst
    have hr_int : IntegrableOn (fun r ↦ ∫ θ in (-π)..π,
        Real.log (b n / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r) (Ioo (a n) (b n)) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hrew : (fun r ↦ ∫ θ in (-π)..π, Real.log (b n / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r) =
          fun r ↦ ∫ θ in Ioc (-π) π, Real.log (b n / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r :=
        funext fun r ↦ intervalIntegral.integral_of_le (by linarith [pi_pos])
      rw [hrew]
      exact (integrable_prod_Ioc_of_continuousOn
        (G := fun r θ ↦ Real.log (b n / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r)
        hbox_c).integral_prod_left
    rw [← ofReal_integral_eq_lintegral_ofReal hr_int
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ ↦
            mul_nonneg (mul_nonneg (Real.log_nonneg ((one_le_div ((ha0 n).trans hr.1)).mpr hr.2.le))
              (sq_nonneg _)) ((ha0 n).trans hr.1).le),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hab n).le]
    exact ENNReal.ofReal_le_ofReal (littlewoodPaley_annulus_bound hf hb (ha0 n) (ha_half n)
      (hab n) (hb1 n))
  have hae_le : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)),
      ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) ≤ ⨆ n, F n z := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (show ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 by rw [ae_iff]; simp)] with
      z hz hz0
    have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hlog_ge : 1 - ‖z‖ ≤ Real.log (1 / ‖z‖) := by
      rw [one_div, Real.log_inv]; linarith [Real.log_le_sub_one_of_pos hr0]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlog_ge (sq_nonneg _))).trans ?_
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / √‖z‖)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (1 - ‖z‖))
    have hev : ∀ᶠ n : ℕ in atTop,
        F n z = ENNReal.ofReal (Real.log (b n / ‖z‖) * ‖deriv f z‖ ^ 2) := by
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
      have hgt : a n < ‖z‖ := by
        have h1 : 1 / √‖z‖ < (n : ℝ) + 4 := by
          have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left _ _).trans hn); linarith
        have h2 := pow_lt_pow_left₀ ((div_lt_iff₀ (Real.sqrt_pos.mpr hr0)).mp h1) zero_le_one
          (by norm_num : 2 ≠ 0)
        rw [one_pow, mul_pow, Real.sq_sqrt hr0.le] at h2
        dsimp [a]; rwa [div_lt_iff₀ (by positivity), mul_comm]
      have hlt : ‖z‖ < b n := by
        have h1 : 1 / (1 - ‖z‖) < (n : ℝ) + 4 := by
          have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans hn); linarith
        have h1' : 1 < ((n : ℝ) + 4) * (1 - ‖z‖) := (div_lt_iff₀ (sub_pos.mpr hr1)).mp h1
        have h2 : 1 / ((n : ℝ) + 4) < 1 - ‖z‖ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
        dsimp [b]; linarith
      exact indicator_of_mem (show z ∈ S n from ⟨hgt, hlt⟩) _
    have hb_lim : Tendsto b atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hlim : Tendsto (fun n ↦ F n z) atTop
        (𝓝 (ENNReal.ofReal (Real.log (1 / ‖z‖) * ‖deriv f z‖ ^ 2))) :=
      Tendsto.congr' (hev.mono fun _ h ↦ h.symm) <|
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((Real.continuousAt_log (div_pos one_pos hr0).ne').tendsto.comp
            (hb_lim.div_const ‖z‖)).mul_const _)
    exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ le_iSup (fun k ↦ F k z) n)
  refine (lintegral_mono_ae hae_le).trans ?_
  rw [lintegral_iSup hF_meas hF_mono]
  refine iSup_le fun m ↦ ?_
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (π / 2 + 8 * π * √(a n))) atTop
      (𝓝 (ENNReal.ofReal (π / 2))) := by
    have hsq : ∀ n : ℕ, √(a n) = 1 / ((n : ℝ) + 4) := fun n ↦ by
      dsimp [a]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    simp_rw [hsq]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa [mul_zero, add_zero] using (tendsto_const_nhds (x := π / 2)).add (h0.const_mul (8 * π))
  exact ge_of_tendsto hlim_rhs <| (eventually_ge_atTop m).mono fun n hmn ↦
    (lintegral_mono (hF_mono hmn)).trans (hFn_le n)

/-- **Carleson square $L^2$ Littlewood–Paley energy bound**: there exists a universal constant
$C > 0$ such that for every holomorphic $f : \mathbb{C} \to \mathbb{C}$ on $\mathbb{D}$ with
$\|f(z)\| \le 1$ on $\mathbb{D}$, every $\theta_0 \in \mathbb{R}$, and every $h \in (0, 1/2]$,
$\int_{Q(\theta_0, h)} (1 - \|z\|) \|f'(z)\|^2 \, dA(z) \le C h$. -/
theorem littlewoodPaleyEnergy_garnettCarlesonSquare_le :
    ∃ C > (0 : ℝ), ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → ∀ θ₀ : ℝ, ∀ {h : ℝ}, 0 < h → h ≤ 1 / 2 →
        (∫⁻ z in garnettCarlesonSquare θ₀ h,
          ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2)) ≤ ENNReal.ofReal (C * h) := by
  refine ⟨16 * π, by positivity, fun {f} hf hb θ₀ {h} hh0 hh2 ↦ ?_⟩
  set w : ℂ := pcirc (1 - h) (θ₀ + h / 2)
  have hw_norm : ‖w‖ = 1 - h := norm_pcirc (by linarith) _
  have hw_disc : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hw_norm]; linarith
  have hnw_disc : -w ∈ ball (0 : ℂ) 1 := by simpa using hw_disc
  let ψ : ℂ → ℂ := diskMobiusSub w
  let g : ℂ → ℂ := fun ζ ↦ f (diskMobiusSub (-w) ζ)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) := by
    rw [show ψ = diskMobiusSub w from rfl, diskMobiusSub_eq_fn]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.mp hw_disc)
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun _ hz ↦ mem_ball_zero_iff.mpr (norm_diskMobiusSub_lt_one hw_disc hz)
  have hnw_diff : DifferentiableOn ℂ (diskMobiusSub (-w)) (ball (0 : ℂ) 1) := by
    rw [diskMobiusSub_eq_fn]
    exact TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.mp hnw_disc)
  have hnw_maps : MapsTo (diskMobiusSub (-w)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun _ hz ↦ mem_ball_zero_iff.mpr (norm_diskMobiusSub_lt_one hnw_disc hz)
  have hleft_inv : LeftInvOn (diskMobiusSub (-w)) ψ (ball (0 : ℂ) 1) := by
    rw [show ψ = diskMobiusSub w from rfl, diskMobiusSub_eq_fn (-w), diskMobiusSub_eq_fn w]
    exact TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hw_disc)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hf.comp hnw_diff hnw_maps
  have hg_b : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ hb _ (hnw_maps hζ)
  have hcomp_deriv : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = deriv g (ψ z) * deriv ψ z :=
    fun z hz ↦ by
      have hψ_at := (hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hg_at := (hg_diff.differentiableAt (isOpen_ball.mem_nhds (hψ_maps hz))).hasDerivAt
      have hev : (g ∘ ψ) =ᶠ[𝓝 z] f := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun u hu ↦ by simp [g, hleft_inv hu]⟩
      exact hev.deriv_eq ▸ (hg_at.comp z hψ_at).deriv
  have hweight : ∀ z ∈ garnettCarlesonSquare θ₀ h, 1 - ‖z‖ ≤ 32 * h * (1 - ‖ψ z‖) :=
    fun z hz ↦ by
      rcases mem_garnettCarlesonSquare_iff.mp hz with ⟨hz_disc, h1h, θ, ⟨hθ1, hθ2⟩, hzeq⟩
      have hsub : ‖z - w‖ ≤ 3 / 2 * h := by
        have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I) -
            Complex.exp (((θ₀ + h / 2 : ℝ) : ℂ) * Complex.I)‖ ≤ |θ - (θ₀ + h / 2)| := by
          rw [show Complex.exp ((θ : ℂ) * Complex.I) -
                Complex.exp (((θ₀ + h / 2 : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((θ₀ + h / 2 : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (Complex.I * ((θ - (θ₀ + h / 2) : ℝ) : ℂ)) - 1) by
            rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
            norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          simpa [Real.norm_eq_abs] using
            Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - (θ₀ + h / 2))
        have hdecomp : z - w =
            (((‖z‖ - (1 - h) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            (((1 - h : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
              Complex.exp (((θ₀ + h / 2 : ℝ) : ℂ) * Complex.I))) := by
          conv_lhs => rw [hzeq]
          dsimp [w, pcirc]; push_cast; ring
        rw [hdecomp]
        have htri := norm_add_le
          (((‖z‖ - (1 - h) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (((1 - h : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
            Complex.exp (((θ₀ + h / 2 : ℝ) : ℂ) * Complex.I)))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith)] at htri
        have habs : |θ - (θ₀ + h / 2)| ≤ h / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [mem_ball_zero_iff.mp hz_disc]
      have hden_le : ‖1 - star w * z‖ ≤ 4 * h := by
        have htri : ‖1 - star w * z‖ ≤ (1 - ‖w‖ ^ 2) + ‖w‖ * ‖z - w‖ := by
          have hid : 1 - star w * z = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) - star w * (z - w) := by
            have hmul : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            rw [Complex.ofReal_sub, Complex.ofReal_one, ← hmul]; ring
          have hw1 : ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖w‖ ^ 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (one_sub_norm_sq_pos hw_disc).le]
          have hw2 : ‖star w * (z - w)‖ = ‖w‖ * ‖z - w‖ := by rw [norm_mul, norm_star]
          rw [hid]
          exact (norm_sub_le _ _).trans_eq (by rw [hw1, hw2])
        rw [hw_norm] at htri
        nlinarith [norm_nonneg w, norm_nonneg (z - w)]
      have hden_ne : 1 - star w * z ≠ 0 := by
        simpa [Complex.star_def] using TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz_disc hw_disc
      have hden_pos : 0 < ‖1 - star w * z‖ := norm_pos_iff.mpr hden_ne
      have hsq : (1 - ‖z‖) / (16 * h) ≤ 1 - ‖ψ z‖ ^ 2 := by
        have hmob : 1 - ‖ψ z‖ ^ 2 =
            (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star w * z‖ ^ 2 := by
          have hn : ‖1 - star w * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
          rw [show ψ z = (z - w) / (1 - star w * z) from diskMobiusSub_def w z, norm_div, div_pow,
            one_sub_div hn, norm_one_sub_star_mul_sq_sub_norm_sub_sq]
        rw [hmob, hw_norm]
        have hnum : h * (1 - ‖z‖) ≤ (1 - (1 - h) ^ 2) * (1 - ‖z‖ ^ 2) :=
          mul_le_mul (by nlinarith)
            (by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz_disc])
            (one_sub_norm_pos hz_disc).le (by nlinarith)
        calc (1 - ‖z‖) / (16 * h) = (h * (1 - ‖z‖)) / (16 * h ^ 2) := by field_simp [hh0.ne']
          _ ≤ (1 - (1 - h) ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star w * z‖ ^ 2 :=
              div_le_div₀ (by nlinarith [one_sub_norm_pos hz_disc]) hnum (sq_pos_of_pos hden_pos)
                (by nlinarith)
      have : (1 - ‖z‖) / (16 * h) ≤ 2 * (1 - ‖ψ z‖) := hsq.trans (by
        nlinarith [norm_nonneg (ψ z), norm_diskMobiusSub_lt_one hw_disc hz_disc])
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * h)).mp this |>.trans_eq (by ring)
  let ψ' : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv ψ z)).restrictScalars ℝ)
  have hψ'_fderiv : ∀ z ∈ garnettCarlesonSquare θ₀ h,
      HasFDerivWithinAt ψ (ψ' z) (garnettCarlesonSquare θ₀ h) z := fun z hz ↦
    (((hψ_diff.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt)
  have hψ'_det : ∀ z : ℂ, |(ψ' z).det| = ‖deriv ψ z‖ ^ 2 := fun z ↦ by
    have hdet : (ψ' z).det = ‖deriv ψ z‖ ^ 2 := by
      simp [ψ', ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
        Complex.normSq_eq_norm_sq]
    rw [hdet, abs_of_nonneg (sq_nonneg _)]
  have hψ_inj : InjOn ψ (garnettCarlesonSquare θ₀ h) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h1 := congrArg (diskMobiusSub (-w)) heq
    rwa [hleft_inv hz₁.1, hleft_inv hz₂.1] at h1
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_garnettCarlesonSquare θ₀ h) hψ'_fderiv hψ_inj
    (fun ζ ↦ ENNReal.ofReal ((1 - ‖ζ‖) * ‖deriv g ζ‖ ^ 2))
  have himg_sub : ψ '' garnettCarlesonSquare θ₀ h ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact hψ_maps hz.1
  calc (∫⁻ z in garnettCarlesonSquare θ₀ h, ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2))
      ≤ ∫⁻ z in garnettCarlesonSquare θ₀ h,
          ENNReal.ofReal (32 * h) * ENNReal.ofReal ((1 - ‖ψ z‖) * ‖deriv f z‖ ^ 2) :=
        setLIntegral_mono' (measurableSet_garnettCarlesonSquare θ₀ h) fun z hz ↦ by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by
            have := mul_le_mul_of_nonneg_right (hweight z hz) (sq_nonneg ‖deriv f z‖); linarith)
    _ = ENNReal.ofReal (32 * h) *
          ∫⁻ z in garnettCarlesonSquare θ₀ h, ENNReal.ofReal ((1 - ‖ψ z‖) * ‖deriv f z‖ ^ 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (32 * h) *
          ∫⁻ ζ in ψ '' garnettCarlesonSquare θ₀ h,
            ENNReal.ofReal ((1 - ‖ζ‖) * ‖deriv g ζ‖ ^ 2) := by
        rw [hchg]; congr 1
        refine setLIntegral_congr_fun (measurableSet_garnettCarlesonSquare θ₀ h) fun z hz ↦ ?_
        rw [hψ'_det z, ← ENNReal.ofReal_mul (sq_nonneg _), hcomp_deriv z hz.1, norm_mul, mul_pow]
        congr 1; ring
    _ ≤ ENNReal.ofReal (32 * h) *
          ∫⁻ ζ in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖ζ‖) * ‖deriv g ζ‖ ^ 2) :=
        mul_le_mul_right (lintegral_mono_set himg_sub) _
    _ ≤ ENNReal.ofReal (32 * h) * ENNReal.ofReal (π / 2) :=
        mul_le_mul_right (littlewoodPaleyEnergy_unitDisc_le hg_diff hg_b) _
    _ = ENNReal.ofReal (16 * π * h) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

end Complex
