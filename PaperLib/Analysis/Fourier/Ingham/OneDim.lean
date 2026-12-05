module

public import Mathlib.Analysis.Fourier.FourierTransform

import PaperLib.Analysis.Complex.HalfPlaneHardy.SzegoJensen
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# One-Dimensional Ingham--Levinson Uniqueness

This module proves the one-dimensional Ingham--Levinson quasi-analytic uniqueness theorem:
if $h \in L^1(\mathbb{R}; \mathbb{C})$ vanishes almost everywhere on $(-r, r)$ ($r > 0$) and its
Fourier transform satisfies $\|\mathcal{F}h(\xi)\| \le C \exp(-\theta(|\xi|)\,|\xi|)$ for an
Ingham decay profile $\theta \colon \mathbb{R} \to \mathbb{R}$ (nonincreasing and nonnegative on
$[0, \infty)$, $\theta(t) \to 0$ as $t \to \infty$, and $\sum_{m=1}^\infty \theta(m)/m = \infty$),
then $h = 0$ almost everywhere (and identically when $h$ is continuous).

No monotonicity assumption is imposed on $t \mapsto t\,\theta(t)$: the contour estimate on
$[x - |x|/2, x + |x|/2] \times [\pm \varepsilon, \pm |x|/4]$ uses only antitoneity of $\theta$ on
$[0, \infty)$ to bound $\theta(|t|)|t| \ge \frac{1}{2}\theta(3|x|/2)|x|$ for $|t - x| \le |x|/2$.

## Main declarations

* `MeasureTheory.IsInghamDecayProfile`, `MeasureTheory.isInghamDecayProfile_def`,
  `MeasureTheory.isInghamDecayProfile_iff`: decay profile predicate and unfolding API, with
  dot-notation accessors and `.tsum_ofReal_eq_top`.
* `MeasureTheory.ingham_levinson_oneDim`: $L^1$ one-dimensional Ingham--Levinson uniqueness.
* `MeasureTheory.ingham_levinson_oneDim_continuous`,
  `MeasureTheory.ingham_levinson_oneDim_eq_zero`: continuous variants concluding pointwise and
  functional vanishing.
* `MeasureTheory.isInghamDecayProfile_inv_log`: positive witness
  $t \mapsto 1 / \log(e + |t|)$.
* `MeasureTheory.not_isInghamDecayProfile_rpow_neg_half`: negative witness
  $t \mapsto (1 + |t|)^{-1/2}$.
* `MeasureTheory.exists_ne_zero_vanishing_interval_inv_sq_decay`: nonvanishing smooth bump on
  $[1, 3]$ vanishing on $(-1, 1)$ with $O((1 + |\xi|)^{-2})$ Fourier decay.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal FourierTransform Interval Real

namespace MeasureTheory

/-! ### Section 1: Ingham Decay Profiles -/

/-- A function `θ : ℝ → ℝ` is an **Ingham decay profile** if it is nonnegative and nonincreasing
on `[0, ∞)`, tends to `0` at `+∞`, and satisfies the non-integrability condition
`¬ Summable (fun m : ℕ ↦ θ m / m)`. -/
def IsInghamDecayProfile (θ : ℝ → ℝ) : Prop :=
  AntitoneOn θ (Set.Ici 0) ∧
    (∀ t : ℝ, 0 ≤ t → 0 ≤ θ t) ∧
    Tendsto θ atTop (𝓝 0) ∧
    ¬ Summable (fun m : ℕ ↦ θ m / m)

/-- Definitional expansion of `MeasureTheory.IsInghamDecayProfile`. -/
theorem isInghamDecayProfile_def (θ : ℝ → ℝ) :
    IsInghamDecayProfile θ =
      (AntitoneOn θ (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ θ t) ∧
        Tendsto θ atTop (𝓝 0) ∧ ¬ Summable (fun m : ℕ ↦ θ m / m)) := by rw [IsInghamDecayProfile]

/-- Characterization of `MeasureTheory.IsInghamDecayProfile`. -/
@[simp, grind =]
theorem isInghamDecayProfile_iff {θ : ℝ → ℝ} :
    IsInghamDecayProfile θ ↔
      AntitoneOn θ (Set.Ici 0) ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ θ t) ∧
        Tendsto θ atTop (𝓝 0) ∧ ¬ Summable (fun m : ℕ ↦ θ m / m) := by rw [IsInghamDecayProfile]

namespace IsInghamDecayProfile

theorem antitoneOn {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) : AntitoneOn θ (Set.Ici 0) := hθ.1

theorem nonneg {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) : ∀ t : ℝ, 0 ≤ t → 0 ≤ θ t := hθ.2.1

theorem tendsto_zero {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) : Tendsto θ atTop (𝓝 0) := hθ.2.2.1

theorem not_summable {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) :
    ¬ Summable (fun m : ℕ ↦ θ m / m) := hθ.2.2.2

/-- The extended-nonnegative series `∑' m : ℕ, ENNReal.ofReal (θ m / m)` diverges to `⊤`. -/
theorem tsum_ofReal_eq_top {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) :
    ∑' m : ℕ, ENNReal.ofReal (θ m / m) = ⊤ := by
  by_contra hne
  have hlt : (∑' m : ℕ, ENNReal.ofReal (θ m / m)) < ⊤ := lt_top_iff_ne_top.mpr hne
  have hnn : ∀ m : ℕ, 0 ≤ θ m / m := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | _
    · simp
    · exact div_nonneg (hθ.nonneg m (by positivity)) (by positivity)
  refine hθ.not_summable (summable_of_sum_le
    (c := (∑' m : ℕ, ENNReal.ofReal (θ m / m)).toReal) hnn (fun s ↦ ?_))
  have hsum : ∑ m ∈ s, ENNReal.ofReal (θ m / m) ≤ ∑' m : ℕ, ENNReal.ofReal (θ m / m) :=
    sum_le_tsum s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hnn m)] at hsum
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hsum

/-- An Ingham decay profile is strictly positive on `[0, ∞)`. -/
theorem pos {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ) {t : ℝ} (ht : 0 ≤ t) : 0 < θ t := by
  by_contra hle
  push Not at hle
  have ht0 : θ t = 0 := le_antisymm hle (hθ.nonneg t ht)
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hev : ∀ m : ℕ, N ≤ m → θ m / m = 0 := fun m hm ↦ by
    have hm_ge : t ≤ (m : ℝ) := hN.trans (by exact_mod_cast hm)
    have hle0 : θ m ≤ 0 := ht0 ▸ hθ.antitoneOn ht (ht.trans hm_ge) hm_ge
    rw [le_antisymm hle0 (hθ.nonneg m (Nat.cast_nonneg m)), zero_div]
  have hsum : Summable (fun m : ℕ ↦ θ ((m + N : ℕ) : ℝ) / ((m + N : ℕ) : ℝ)) := by
    have hzero : (fun m : ℕ ↦ θ ((m + N : ℕ) : ℝ) / ((m + N : ℕ) : ℝ)) = 0 := by
      ext m; simp only [Pi.zero_apply]
      simpa [Nat.cast_add] using hev (m + N) (Nat.le_add_left N m)
    rw [hzero]; exact summable_zero
  exact hθ.not_summable ((summable_nat_add_iff N).mp (by simpa [Nat.cast_add] using hsum))

end IsInghamDecayProfile

/-! ### Section 2: One-Sided Fourier--Laplace Transforms -/

section OneSidedTransforms
private def hMinus (h₀ : ℝ → ℂ) (r₀ : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Iic (-r₀), h₀ s * Complex.exp (-2 * π * I * z * s)

private def hPlus (h₀ : ℝ → ℂ) (r₀ : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ici r₀, h₀ s * Complex.exp (-2 * π * I * z * s)

private lemma hPlus_eq_hMinus_neg (h₀ : ℝ → ℂ) (r₀ : ℝ) (z : ℂ) :
    hPlus h₀ r₀ z = hMinus (fun s ↦ h₀ (-s)) r₀ (-z) := by
  rw [hPlus, hMinus, ← integral_indicator measurableSet_Ici,
    ← integral_indicator measurableSet_Iic, ← integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  by_cases hs : s ∈ Set.Iic (-r₀)
  · have hns : -s ∈ Set.Ici r₀ := by
      rw [Set.mem_Ici]; rw [Set.mem_Iic] at hs; linarith
    rw [Set.indicator_of_mem hns, Set.indicator_of_mem hs]
    congr 1; simp only [Complex.ofReal_neg]; ring_nf
  · have hns : -s ∉ Set.Ici r₀ := by
      rw [Set.mem_Ici]; rw [Set.mem_Iic] at hs; linarith
    rw [Set.indicator_of_notMem hns, Set.indicator_of_notMem hs]

private lemma neg_two_pi_mul_I_mul_re (z : ℂ) (s : ℝ) :
    (-2 * (π : ℂ) * I * z * (s : ℂ)).re = 2 * π * z.im * s := by
  rw [show (-2 * (π : ℂ) * I * z * (s : ℂ)) = ((-2 * π * s : ℝ) : ℂ) * (I * z) by
    push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, sub_zero, zero_sub]
  ring

private lemma integrableOn_hMinus_integrand {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ} (hz : 0 ≤ z.im) :
    IntegrableOn (fun s : ℝ ↦ h₀ s * Complex.exp (-2 * π * I * z * s)) (Set.Iic (-r₀)) volume := by
  refine hh₀.norm.integrableOn.mono' ?_ ?_
  · exact ((hh₀.aestronglyMeasurable.mul (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-2 * π * I * z * s)).aestronglyMeasurable)).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [norm_mul, Complex.norm_exp, neg_two_pi_mul_I_mul_re]
    have hnonpos : 2 * π * z.im * s ≤ 0 := by
      have hs0 : s ≤ 0 := hs.out.trans (by linarith)
      have hpi : 0 ≤ 2 * π * z.im := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hpi hs0
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hnonpos)

private lemma norm_hMinus_le {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖hMinus h₀ r₀ z‖ ≤ (∫ s : ℝ, ‖h₀ s‖) * Real.exp (-2 * π * r₀ * z.im) := by
  rw [hMinus]
  calc ‖∫ s in Set.Iic (-r₀), h₀ s * Complex.exp (-2 * π * I * z * s)‖
      ≤ ∫ s in Set.Iic (-r₀), ‖h₀ s * Complex.exp (-2 * π * I * z * s)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Iic (-r₀), ‖h₀ s‖ * Real.exp (-2 * π * r₀ * z.im) := by
        refine setIntegral_mono_on (integrableOn_hMinus_integrand hh₀ hr₀ hz).norm
          (hh₀.norm.integrableOn.mul_const _) measurableSet_Iic fun s hs ↦ ?_
        rw [norm_mul, Complex.norm_exp, neg_two_pi_mul_I_mul_re]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hpi : 0 ≤ 2 * π * z.im := by positivity
        have h1 : 2 * π * z.im * s ≤ 2 * π * z.im * (-r₀) :=
          mul_le_mul_of_nonneg_left hs hpi
        linarith
    _ = (∫ s in Set.Iic (-r₀), ‖h₀ s‖) * Real.exp (-2 * π * r₀ * z.im) := integral_mul_const _ _
    _ ≤ (∫ s : ℝ, ‖h₀ s‖) * Real.exp (-2 * π * r₀ * z.im) :=
        mul_le_mul_of_nonneg_right
          (setIntegral_le_integral hh₀.norm (.of_forall fun _ ↦ norm_nonneg _))
          (Real.exp_pos _).le

private lemma norm_hMinus_le_l1 {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖hMinus h₀ r₀ z‖ ≤ ∫ s : ℝ, ‖h₀ s‖ := by
  refine (norm_hMinus_le hh₀ hr₀ hz).trans ?_
  refine mul_le_of_le_one_right (integral_nonneg fun _ ↦ norm_nonneg _)
    (Real.exp_le_one_iff.mpr ?_)
  have hpi : 0 ≤ 2 * π * r₀ := by positivity
  nlinarith

private lemma norm_hPlus_le {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ} (hz : z.im ≤ 0) :
    ‖hPlus h₀ r₀ z‖ ≤ (∫ s : ℝ, ‖h₀ s‖) * Real.exp (2 * π * r₀ * z.im) := by
  rw [hPlus_eq_hMinus_neg]
  have hle := norm_hMinus_le hh₀.comp_neg hr₀ (z := -z) (by simp [hz])
  simpa [integral_neg_eq_self (fun s ↦ ‖h₀ s‖), Complex.neg_im] using hle

private lemma norm_hPlus_le_l1 {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ} (hz : z.im ≤ 0) :
    ‖hPlus h₀ r₀ z‖ ≤ ∫ s : ℝ, ‖h₀ s‖ := by
  refine (norm_hPlus_le hh₀ hr₀ hz).trans ?_
  refine mul_le_of_le_one_right (integral_nonneg fun _ ↦ norm_nonneg _)
    (Real.exp_le_one_iff.mpr ?_)
  have hpi : 0 ≤ 2 * π * r₀ := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hpi hz

private lemma continuousOn_hMinus {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : ContinuousOn (hMinus h₀ r₀) {z : ℂ | 0 ≤ z.im} := by
  intro z₀ hz₀
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖h₀ s‖)
    (eventually_nhdsWithin_of_forall fun z hz ↦
      (integrableOn_hMinus_integrand hh₀ hr₀ hz).aestronglyMeasurable) ?_
    hh₀.norm.integrableOn ?_
  · refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [norm_mul, Complex.norm_exp, neg_two_pi_mul_I_mul_re]
    have hnonpos : 2 * π * z.im * s ≤ 0 := by
      have hz' : 0 ≤ z.im := hz
      have hs0 : s ≤ 0 := hs.out.trans (by linarith)
      have hpi : 0 ≤ 2 * π * z.im := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hpi hs0
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hnonpos)
  · filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
    exact (by fun_prop : Continuous fun z : ℂ ↦
      h₀ s * Complex.exp (-2 * π * I * z * s)).continuousWithinAt.tendsto

private lemma continuousOn_hPlus {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : ContinuousOn (hPlus h₀ r₀) {z : ℂ | z.im ≤ 0} := by
  rw [show hPlus h₀ r₀ = fun z ↦ hMinus (fun s ↦ h₀ (-s)) r₀ (-z) from
    funext (hPlus_eq_hMinus_neg h₀ r₀)]
  exact (continuousOn_hMinus hh₀.comp_neg hr₀).comp continuous_neg.continuousOn
    (fun z hz ↦ by simpa using hz)

private lemma differentiableOn_hMinus {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : DifferentiableOn ℂ (hMinus h₀ r₀) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  let δ : ℝ := z₀.im / 2
  have hδ : 0 < δ := half_pos hz₀
  let K : ℂ → ℝ → ℂ := fun z s ↦ h₀ s * Complex.exp (-2 * π * I * z * s)
  let K' : ℂ → ℝ → ℂ := fun z s ↦ (-2 * π * I * s) * h₀ s * Complex.exp (-2 * π * I * z * s)
  have hz_im : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.im := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hre : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    have h1 : -(z₀.im / 2) ≤ z.im - z₀.im := (abs_le.mp (hre.trans hz.le)).1
    dsimp only [δ]; linarith
  have hK'_meas : AEStronglyMeasurable (K' z₀) (volume.restrict (Set.Iic (-r₀))) :=
    (((by fun_prop : Continuous fun s : ℝ ↦
      (-2 * (π : ℂ) * I * (s : ℂ))).aestronglyMeasurable.mul hh₀.aestronglyMeasurable).mul
      (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-2 * (π : ℂ) * I * z₀ * (s : ℂ))).aestronglyMeasurable).restrict
  have hbd : ∀ᵐ s ∂(volume.restrict (Set.Iic (-r₀))), ∀ z ∈ Metric.ball z₀ δ,
      ‖K' z s‖ ≤ δ⁻¹ * ‖h₀ s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs z hz
    have hs_neg : s ≤ -r₀ := hs.out
    have hs_abs : ‖(-2 * (π : ℂ) * I * (s : ℂ))‖ = 2 * π * (-s) := by
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (hs_neg.trans (by linarith))]
    dsimp only [K']; rw [norm_mul, norm_mul, hs_abs, Complex.norm_exp, neg_two_pi_mul_I_mul_re]
    have h1 : 2 * π * (-s) ≤ δ⁻¹ * Real.exp (2 * π * z.im * (-s)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hδ]
      have hexp1 : 2 * π * δ * (-s) ≤ Real.exp (2 * π * δ * (-s)) := by
        linarith [Real.add_one_le_exp (2 * π * δ * (-s))]
      have hexp2 : Real.exp (2 * π * δ * (-s)) ≤ Real.exp (2 * π * z.im * (-s)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hz_im z hz) (by positivity)) (by linarith))
      linarith [show (2 * π * (-s)) * δ = 2 * π * δ * (-s) by ring]
    have hfac : 2 * π * (-s) * Real.exp (2 * π * z.im * s) ≤ δ⁻¹ := by
      rw [show 2 * π * z.im * s = -(2 * π * z.im * (-s)) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact h1
    calc 2 * π * (-s) * ‖h₀ s‖ * Real.exp (2 * π * z.im * s)
        = (2 * π * (-s) * Real.exp (2 * π * z.im * s)) * ‖h₀ s‖ := by ring
      _ ≤ δ⁻¹ * ‖h₀ s‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  have hdiff : ∀ᵐ s ∂(volume.restrict (Set.Iic (-r₀))), ∀ z ∈ Metric.ball z₀ δ,
      HasDerivAt (fun w : ℂ ↦ K w s) (K' z s) z := .of_forall fun s z _ ↦ by
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-2 * π * I * w * s))
        (Complex.exp (-2 * π * I * z * s) * (-2 * π * I * s)) z := by
      refine (((hasDerivAt_id z).const_mul (-2 * (π : ℂ) * I)).mul_const
        (s : ℂ)).cexp.congr_deriv ?_
      simp only [id_eq, mul_one]
    exact (hd.const_mul (h₀ s)).congr_deriv (by dsimp only [K']; ring)
  have hmeas_z : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (K z) (volume.restrict (Set.Iic (-r₀))) :=
    Eventually.of_forall fun z ↦
      (hh₀.aestronglyMeasurable.mul (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-2 * (π : ℂ) * I * z * (s : ℂ))).aestronglyMeasurable).restrict
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := K')
    (Metric.ball_mem_nhds z₀ hδ) hmeas_z (integrableOn_hMinus_integrand hh₀ hr₀ hz₀.le)
    hK'_meas hbd (hh₀.norm.integrableOn.const_mul δ⁻¹) hdiff).2.differentiableAt
    |>.differentiableWithinAt

private lemma differentiableOn_hPlus {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : DifferentiableOn ℂ (hPlus h₀ r₀) {z : ℂ | z.im < 0} := by
  rw [show hPlus h₀ r₀ = fun z ↦ hMinus (fun s ↦ h₀ (-s)) r₀ (-z) from
    funext (hPlus_eq_hMinus_neg h₀ r₀)]
  exact (differentiableOn_hMinus hh₀.comp_neg hr₀).comp differentiable_neg.differentiableOn
    (fun z hz ↦ by simpa using hz)

private lemma hMinus_add_hPlus_eq_fourier {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hvan : ∀ s ∈ Set.Ioo (-r₀) r₀, h₀ s = 0) (u : ℝ) :
    hMinus h₀ r₀ u + hPlus h₀ r₀ u = 𝓕 h₀ u := by
  let F : ℝ → ℂ := fun s ↦ h₀ s * Complex.exp (-2 * π * I * u * s)
  have hF_int : Integrable F volume := by
    refine hh₀.norm.mono' (hh₀.aestronglyMeasurable.mul ?_) (.of_forall fun s ↦ ?_)
    · exact (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (-2 * (π : ℂ) * I * (u : ℂ) * (s : ℂ))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, neg_two_pi_mul_I_mul_re, Complex.ofReal_im, mul_zero,
        zero_mul, Real.exp_zero, mul_one]
  have hdisj : Disjoint (Set.Iic (-r₀)) (Set.Ici r₀) := by
    rw [Set.disjoint_iff]; intro s ⟨hs1, hs2⟩; linarith [hs1.out, hs2.out]
  rw [hMinus, hPlus, ← setIntegral_union hdisj measurableSet_Ici hF_int.integrableOn
    hF_int.integrableOn]
  have hcompl : ∀ s ∉ Set.Iic (-r₀) ∪ Set.Ici r₀, F s = 0 := fun s hs ↦ by
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hs
    simp only [F, hvan s hs, zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only [F]; rw [smul_eq_mul, mul_comm (h₀ s)]
  congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
end OneSidedTransforms

/-! ### Section 3: Cauchy Integral on a Rectangle and Contour Estimate -/

section ContourEstimate
private lemma integral_sub_center_add_mul_I_inv (L c : ℝ) (hc : c ≠ 0) :
    (∫ u : ℝ in (-L)..L, ((u : ℂ) + (c : ℂ) * I)⁻¹) = (-2 * Real.arctan (L / c) : ℝ) * I := by
  have hden : ∀ u : ℝ, u ^ 2 + c ^ 2 ≠ 0 := fun u ↦ by positivity
  have huc : ∀ u : ℝ, (u : ℂ) + (c : ℂ) * I ≠ 0 := fun u heq ↦
    hc (by simpa using congrArg Complex.im heq)
  have hrew : ∀ u : ℝ, ((u : ℂ) + (c : ℂ) * I)⁻¹ =
      ((u / (u ^ 2 + c ^ 2) : ℝ) : ℂ) - I * ((c / (u ^ 2 + c ^ 2) : ℝ) : ℂ) := fun u ↦ by
    have h1 : ((u : ℂ) + (c : ℂ) * I) * ((u : ℂ) - (c : ℂ) * I) = ((u ^ 2 + c ^ 2 : ℝ) : ℂ) := calc
      ((u : ℂ) + (c : ℂ) * I) * ((u : ℂ) - (c : ℂ) * I) = (u : ℂ) ^ 2 - ((c : ℂ) * I) ^ 2 := by ring
      _ = ((u ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [mul_pow, Complex.I_sq]; push_cast; ring
    have hd : ((u ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hden u)
    apply mul_left_cancel₀ (huc u); rw [mul_inv_cancel₀ (huc u)]
    have hcalc : ((u : ℂ) + (c : ℂ) * I) *
        (((u / (u ^ 2 + c ^ 2) : ℝ) : ℂ) - I * ((c / (u ^ 2 + c ^ 2) : ℝ) : ℂ)) =
        (((u : ℂ) + (c : ℂ) * I) * ((u : ℂ) - (c : ℂ) * I)) / ((u ^ 2 + c ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcalc, h1, div_self hd]
  have hF : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦
      ((Real.log (t ^ 2 + c ^ 2) / 2 : ℝ) : ℂ) - I * ((Real.arctan (t / c) : ℝ) : ℂ))
      ((u : ℂ) + (c : ℂ) * I)⁻¹ u := fun u ↦ by
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2 + c ^ 2) / 2)
        (u / (u ^ 2 + c ^ 2)) u := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + c ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (c ^ 2)
      have hd2 := (Real.hasDerivAt_log (hden u)).comp u hd1
      exact (hd2.div_const 2).congr_deriv (by ring)
    have hatan : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / c)) (c / (u ^ 2 + c ^ 2)) u := by
      have ht1 : HasDerivAt (fun t : ℝ ↦ t / c) c⁻¹ u := by
        simpa using (hasDerivAt_id u).div_const c
      refine ((Real.hasDerivAt_arctan (u / c)).comp u ht1).congr_deriv ?_
      have h1c : 1 + (u / c) ^ 2 ≠ 0 := by positivity
      field_simp [hc, hden u, h1c]; ring
    exact ((hlog.ofReal_comp).sub ((hatan.ofReal_comp).const_mul I)).congr_deriv (hrew u).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u)
    (((continuous_ofReal.add (continuous_const.mul continuous_const)).continuousOn.inv₀
      (fun u _ ↦ huc u)).intervalIntegrable)]
  simp only [neg_sq, Real.arctan_neg, neg_div, Complex.ofReal_neg]; push_cast; ring

private lemma integral_horiz_inv_sub (x L y : ℝ) (hy : y ≠ 1) :
    (∫ t : ℝ in (x - L)..(x + L), ((t : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) =
      (-2 * Real.arctan (L / (y - 1)) : ℝ) * I := by
  have hc := intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ ((t : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) x (a := -L) (b := L)
  rw [show -L + x = x - L by ring, show L + x = x + L by ring] at hc; rw [← hc]
  have hcongr : (∫ u : ℝ in (-L)..L, ((↑(u + x) : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) =
      ∫ u : ℝ in (-L)..L, ((u : ℂ) + ((y - 1 : ℝ) : ℂ) * I)⁻¹ :=
    intervalIntegral.integral_congr fun u _ ↦ by congr 1; push_cast; ring
  rw [hcongr, integral_sub_center_add_mul_I_inv L (y - 1) (sub_ne_zero.mpr hy)]

private lemma integral_boundary_rect_inv_sub {x L a b : ℝ} (hL : 0 < L) (ha : a < 1) (hb : 1 < b) :
    (∫ t : ℝ in (x - L)..(x + L), ((t : ℂ) + (a : ℂ) * I - ((x : ℂ) + I))⁻¹) -
      (∫ t : ℝ in (x - L)..(x + L), ((t : ℂ) + (b : ℂ) * I - ((x : ℂ) + I))⁻¹) +
      I • (∫ y : ℝ in a..b, (((x + L : ℝ) : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) -
      I • (∫ y : ℝ in a..b, (((x - L : ℝ) : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) =
      2 * (π : ℂ) * I := by
  let c₁ : ℝ := a - 1; let d₁ : ℝ := b - 1
  have hc₁ : c₁ < 0 := sub_neg.mpr ha; have hd₁ : 0 < d₁ := sub_pos.mpr hb
  have hbot := integral_horiz_inv_sub x L a ha.ne
  have htop := integral_horiz_inv_sub x L b hb.ne'
  rw [show a - 1 = c₁ by rfl, show L / c₁ = -(L / (-c₁)) by ring_nf, Real.arctan_neg] at hbot
  have hvert : (∫ y : ℝ in a..b, (((x + L : ℝ) : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) -
      (∫ y : ℝ in a..b, (((x - L : ℝ) : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) =
      ((2 * Real.arctan (d₁ / L) + 2 * Real.arctan ((-c₁) / L) : ℝ) : ℂ) := by
    have hint1 : IntervalIntegrable (fun v : ℝ ↦ ((L : ℂ) + (v : ℂ) * I)⁻¹) volume c₁ d₁ :=
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn.inv₀
        fun v _ heq ↦ hL.ne' (by simpa using congrArg Complex.re heq)).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun v : ℝ ↦ (((-L : ℝ) : ℂ) + (v : ℂ) * I)⁻¹) volume c₁ d₁ := by
      refine ((continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn.inv₀
        fun v _ heq ↦ hL.ne' ?_).intervalIntegrable
      have hre := congrArg (fun z : ℂ ↦ z.re) heq; simp at hre; linarith
    have hshift_fn : ∀ u : ℝ,
        (∫ y : ℝ in a..b, (((x + u : ℝ) : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) =
          ∫ v : ℝ in c₁..d₁, ((u : ℂ) + (v : ℂ) * I)⁻¹ := fun u ↦ by
      have hrew : (fun y : ℝ ↦ (((x + u : ℝ) : ℂ) + (y : ℂ) * I - ((x : ℂ) + I))⁻¹) =
          fun y : ℝ ↦ ((u : ℂ) + ((y - 1 : ℝ) : ℂ) * I)⁻¹ := funext fun y ↦ by
        congr 1; push_cast; ring
      rw [hrew]
      exact intervalIntegral.integral_comp_sub_right (fun v : ℝ ↦ ((u : ℂ) + (v : ℂ) * I)⁻¹) 1
    have hs1 := hshift_fn L; have hs2 := hshift_fn (-L)
    rw [show x + -L = x - L by ring] at hs2
    rw [hs1, hs2, ← intervalIntegral.integral_sub hint1 hint2]
    have hdiff_F : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ ((2 * Real.arctan (t / L) : ℝ) : ℂ))
        (((L : ℂ) + (v : ℂ) * I)⁻¹ - (((-L : ℝ) : ℂ) + (v : ℂ) * I)⁻¹) v := fun v ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan (t / L)) (2 * L / (L ^ 2 + v ^ 2)) v := by
        refine (((Real.hasDerivAt_arctan (v / L)).comp v
          ((hasDerivAt_id v).div_const L)).const_mul 2).congr_deriv ?_
        have h1L : 1 + (v / L) ^ 2 ≠ 0 := by positivity
        have hden : L ^ 2 + v ^ 2 ≠ 0 := by positivity
        field_simp [hL.ne', h1L, hden]
      refine hd1.ofReal_comp.congr_deriv ?_
      have h1 : (L : ℂ) + (v : ℂ) * I ≠ 0 := fun heq ↦
        hL.ne' (by simpa using congrArg Complex.re heq)
      have h2 : ((-L : ℝ) : ℂ) + (v : ℂ) * I ≠ 0 := fun heq ↦ by
        have hre := congrArg (fun z : ℂ ↦ z.re) heq; simp at hre; linarith
      have hden : (L : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : L ^ 2 + v ^ 2 ≠ 0)
      push_cast at h2; rw [eq_sub_iff_add_eq]; push_cast; field_simp [h1, h2, hden]
      calc (2 * (L : ℂ) * (-(L : ℂ) + (v : ℂ) * I) + ((L : ℂ) ^ 2 + (v : ℂ) ^ 2)) *
            ((L : ℂ) + (v : ℂ) * I)
          = 2 * (L : ℂ) * ((v : ℂ) * I) ^ 2 - 2 * (L : ℂ) ^ 3 +
              ((L : ℂ) ^ 2 + (v : ℂ) ^ 2) * ((L : ℂ) + (v : ℂ) * I) := by ring
        _ = 2 * (L : ℂ) * (-(v : ℂ) ^ 2) - 2 * (L : ℂ) ^ 3 +
              ((L : ℂ) ^ 2 + (v : ℂ) ^ 2) * ((L : ℂ) + (v : ℂ) * I) := by
            rw [mul_pow, Complex.I_sq]; ring
        _ = ((L : ℂ) ^ 2 + (v : ℂ) ^ 2) * (-(L : ℂ) + (v : ℂ) * I) := by ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hdiff_F v) (hint1.sub hint2),
      show c₁ / L = -((-c₁) / L) by ring, Real.arctan_neg]; push_cast; ring
  have harc1 : Real.arctan (L / (-c₁)) + Real.arctan ((-c₁) / L) = π / 2 := by
    rw [show L / (-c₁) = ((-c₁) / L)⁻¹ by field_simp,
      Real.arctan_inv_of_pos (div_pos (neg_pos.mpr hc₁) hL)]; ring
  have harc2 : Real.arctan (L / d₁) + Real.arctan (d₁ / L) = π / 2 := by
    rw [show L / d₁ = (d₁ / L)⁻¹ by field_simp, Real.arctan_inv_of_pos (div_pos hd₁ hL)]; ring
  rw [hbot, htop, smul_eq_mul, smul_eq_mul, add_sub_assoc, ← mul_sub, hvert]
  have hsum : (-2 * -Real.arctan (L / (-c₁)) : ℝ) * I - (-2 * Real.arctan (L / d₁) : ℝ) * I +
      I * ((2 * Real.arctan (d₁ / L) + 2 * Real.arctan ((-c₁) / L) : ℝ) : ℂ) =
      (2 * ((Real.arctan (L / (-c₁)) + Real.arctan ((-c₁) / L)) +
        (Real.arctan (L / d₁) + Real.arctan (d₁ / L))) : ℝ) * I := by push_cast; ring
  rw [hsum, harc1, harc2]; push_cast; ring

private lemma cauchy_rect_formula {G : ℂ → ℂ} {x L a b : ℝ}
    (hL : 0 < L) (ha : a < 1) (hb : 1 < b)
    (hGc : ContinuousOn G ([[x - L, x + L]] ×ℂ [[a, b]]))
    (hGd : DifferentiableOn ℂ G (Ioo (x - L) (x + L) ×ℂ Ioo a b)) :
    let z₀ : ℂ := (x : ℂ) + I
    (∫ t : ℝ in (x - L)..(x + L), G ((t : ℂ) + (a : ℂ) * I) / ((t : ℂ) + (a : ℂ) * I - z₀)) -
      (∫ t : ℝ in (x - L)..(x + L), G ((t : ℂ) + (b : ℂ) * I) / ((t : ℂ) + (b : ℂ) * I - z₀)) +
      I • (∫ y : ℝ in a..b,
        G (((x + L : ℝ) : ℂ) + (y : ℂ) * I) / (((x + L : ℝ) : ℂ) + (y : ℂ) * I - z₀)) -
      I • (∫ y : ℝ in a..b,
        G (((x - L : ℝ) : ℂ) + (y : ℂ) * I) / (((x - L : ℝ) : ℂ) + (y : ℂ) * I - z₀)) =
      (2 * π * I) * G z₀ := by
  intro z₀
  let z₁ : ℂ := ((x - L : ℝ) : ℂ) + (a : ℂ) * I; let w₁ : ℂ := ((x + L : ℝ) : ℂ) + (b : ℂ) * I
  have hz₁_re : z₁.re = x - L := by simp [z₁]
  have hz₁_im : z₁.im = a := by simp [z₁]
  have hw₁_re : w₁.re = x + L := by simp [w₁]
  have hw₁_im : w₁.im = b := by simp [w₁]
  have hz₀_open : z₀ ∈ Ioo (x - L) (x + L) ×ℂ Ioo a b := by
    simp only [Complex.mem_reProdIm, Set.mem_Ioo, z₀, add_re, ofReal_re, I_re, add_zero, add_im,
      ofReal_im, I_im, zero_add]
    exact ⟨⟨by linarith, by linarith⟩, ⟨ha, hb⟩⟩
  have hopen : IsOpen (Ioo (x - L) (x + L) ×ℂ Ioo a b) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hrect_nhds : [[x - L, x + L]] ×ℂ [[a, b]] ∈ 𝓝 z₀ :=
    Filter.mem_of_superset (hopen.mem_nhds hz₀_open)
      (Complex.reProdIm_subset_iff.mpr (Set.prod_mono
        (Ioo_subset_Icc_self.trans Icc_subset_uIcc) (Ioo_subset_Icc_self.trans Icc_subset_uIcc)))
  have hF_cont : ContinuousOn (dslope G z₀) ([[z₁.re, w₁.re]] ×ℂ [[z₁.im, w₁.im]]) := by
    rw [hz₁_re, hw₁_re, hz₁_im, hw₁_im]
    exact (continuousOn_dslope hrect_nhds).2 ⟨hGc, hGd.differentiableAt (hopen.mem_nhds hz₀_open)⟩
  have hF_diff : ∀ z ∈ (Ioo (min z₁.re w₁.re) (max z₁.re w₁.re) ×ℂ
      Ioo (min z₁.im w₁.im) (max z₁.im w₁.im)) \ {z₀}, DifferentiableAt ℂ (dslope G z₀) z := by
    intro z hz
    rw [hz₁_re, hw₁_re, hz₁_im, hw₁_im, min_eq_left (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith), max_eq_right (by linarith)] at hz
    exact (differentiableAt_dslope_of_ne hz.2).2 (hGd.differentiableAt (hopen.mem_nhds hz.1))
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (dslope G z₀) z₁ w₁ {z₀} (Set.countable_singleton z₀) hF_cont hF_diff
  rw [hz₁_re, hw₁_re, hz₁_im, hw₁_im] at hcauchy
  have hsub_horiz : ∀ y : ℝ, y ≠ 1 → y ∈ [[a, b]] →
      (∫ t : ℝ in (x - L)..(x + L), dslope G z₀ ((t : ℂ) + (y : ℂ) * I)) =
        (∫ t : ℝ in (x - L)..(x + L),
          G ((t : ℂ) + (y : ℂ) * I) / ((t : ℂ) + (y : ℂ) * I - z₀)) -
          G z₀ * (∫ t : ℝ in (x - L)..(x + L), ((t : ℂ) + (y : ℂ) * I - z₀)⁻¹) :=
    fun y hy1 hyab ↦ by
      have hne : ∀ t : ℝ, (t : ℂ) + (y : ℂ) * I ≠ z₀ := fun t heq ↦
        hy1 (by simpa [z₀] using congrArg Complex.im heq)
      have hcontG : ContinuousOn (fun t : ℝ ↦ G ((t : ℂ) + (y : ℂ) * I)) [[x - L, x + L]] :=
        hGc.comp (by fun_prop) fun t ht ↦ by simpa [Complex.mem_reProdIm] using ⟨ht, hyab⟩
      have hcont_inv : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) + (y : ℂ) * I - z₀)⁻¹) [[x - L, x + L]] :=
        ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
          fun t _ ↦ sub_ne_zero.mpr (hne t)
      have hcongr : EqOn (fun t : ℝ ↦ dslope G z₀ ((t : ℂ) + (y : ℂ) * I))
          (fun t : ℝ ↦ G ((t : ℂ) + (y : ℂ) * I) / ((t : ℂ) + (y : ℂ) * I - z₀) -
            G z₀ * ((t : ℂ) + (y : ℂ) * I - z₀)⁻¹) [[x - L, x + L]] := fun t _ ↦ by
        dsimp only; rw [dslope_of_ne _ (hne t), slope_def_field]; ring
      have hint1 : IntervalIntegrable (fun t : ℝ ↦
          G ((t : ℂ) + (y : ℂ) * I) / ((t : ℂ) + (y : ℂ) * I - z₀)) volume (x - L) (x + L) :=
        (hcontG.div ((continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
          fun t _ ↦ sub_ne_zero.mpr (hne t)).intervalIntegrable
      have hint2 : IntervalIntegrable
          (fun t : ℝ ↦ G z₀ * ((t : ℂ) + (y : ℂ) * I - z₀)⁻¹) volume (x - L) (x + L) :=
        (continuousOn_const.mul hcont_inv).intervalIntegrable
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul]
  have hsub_vert : ∀ u : ℝ, u ≠ x → u ∈ [[x - L, x + L]] →
      (∫ y : ℝ in a..b, dslope G z₀ ((u : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in a..b, G ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - z₀)) -
          G z₀ * (∫ y : ℝ in a..b, ((u : ℂ) + (y : ℂ) * I - z₀)⁻¹) := fun u hux huL ↦ by
    have hne : ∀ y : ℝ, (u : ℂ) + (y : ℂ) * I ≠ z₀ := fun y heq ↦
      hux (by simpa [z₀] using congrArg Complex.re heq)
    have hcontG : ContinuousOn (fun y : ℝ ↦ G ((u : ℂ) + (y : ℂ) * I)) [[a, b]] :=
      hGc.comp (by fun_prop) fun y hy ↦ by simpa [Complex.mem_reProdIm] using ⟨huL, hy⟩
    have hcont_inv : ContinuousOn (fun y : ℝ ↦ ((u : ℂ) + (y : ℂ) * I - z₀)⁻¹) [[a, b]] :=
      ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀ fun y _ ↦ sub_ne_zero.mpr (hne y)
    have hcongr : EqOn (fun y : ℝ ↦ dslope G z₀ ((u : ℂ) + (y : ℂ) * I))
        (fun y : ℝ ↦ G ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - z₀) -
          G z₀ * ((u : ℂ) + (y : ℂ) * I - z₀)⁻¹) [[a, b]] := fun y _ ↦ by
      dsimp only; rw [dslope_of_ne _ (hne y), slope_def_field]; ring
    have hint1 : IntervalIntegrable
        (fun y : ℝ ↦ G ((u : ℂ) + (y : ℂ) * I) / ((u : ℂ) + (y : ℂ) * I - z₀)) volume a b :=
      (hcontG.div ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn fun y _ ↦ sub_ne_zero.mpr (hne y)).intervalIntegrable
    have hint2 : IntervalIntegrable
        (fun y : ℝ ↦ G z₀ * ((u : ℂ) + (y : ℂ) * I - z₀)⁻¹) volume a b :=
      (continuousOn_const.mul hcont_inv).intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul]
  rw [hsub_horiz a ha.ne Set.left_mem_uIcc, hsub_horiz b hb.ne' Set.right_mem_uIcc,
    hsub_vert (x + L) (by linarith) Set.right_mem_uIcc,
    hsub_vert (x - L) (by linarith) Set.left_mem_uIcc] at hcauchy
  have hinv := integral_boundary_rect_inv_sub (x := x) hL ha hb
  simp only [smul_eq_mul] at hcauchy hinv ⊢
  rw [← sub_eq_zero]; linear_combination hcauchy + G z₀ * hinv

private lemma norm_cexp_neg_mul_sq_sub (α u y : ℝ) :
    ‖Complex.exp (-((α : ℂ) * (((u : ℂ) + (y : ℂ) * I) ^ 2)))‖ =
      Real.exp (α * y ^ 2 - α * u ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, sq, add_re, add_im, mul_im, I_re, I_im]; ring

private lemma norm_hMinus_add_I_le {θ : ℝ → ℝ} (hθ_anti : AntitoneOn θ (Set.Ici 0))
    (hθ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ θ t) (hθ_lim : Tendsto θ atTop (𝓝 0))
    {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hvan : ∀ s ∈ Set.Ioo (-r₀) r₀, h₀ s = 0)
    {C₀ : ℝ} (hdec : ∀ ξ : ℝ, ‖𝓕 h₀ ξ‖ ≤ C₀ * Real.exp (-θ |ξ| * |ξ|)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ X₀ : ℝ, 8 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ |x| → ‖hMinus h₀ r₀ ((x : ℂ) + I)‖ ≤
        K * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hθ_lim) (π * r₀ / 2) (by positivity)
  let X₀ : ℝ := max 8 (max T₀ 0); let M₁ : ℝ := ∫ s : ℝ, ‖h₀ s‖; let C₀' : ℝ := max C₀ 0
  let K : ℝ := max 1 ((C₀' + 6 * M₁) / (2 * π))
  have hM₁ : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hC₀' : 0 ≤ C₀' := le_max_right _ _
  refine ⟨K, le_max_left _ _, X₀, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx8 : 8 ≤ |x| := (le_max_left _ _).trans hx; have hx_pos : 0 < |x| := by linarith
  let L : ℝ := |x| / 2; let Y : ℝ := |x| / 4; let α : ℝ := 4 * π * r₀ / |x|
  have hL : 4 ≤ L := by dsimp only [L]; linarith
  have hY : 2 ≤ Y := by dsimp only [Y]; linarith
  have hα : 0 < α := by positivity
  let z₀ : ℂ := (x : ℂ) + I
  let Φ : ℂ → ℂ := fun z ↦ Complex.exp (-((α : ℂ) * (z - (x : ℂ)) ^ 2))
  let Kplus : ℂ → ℂ := fun z ↦ hMinus h₀ r₀ z * Φ z / (z - z₀)
  let Kminus : ℂ → ℂ := fun z ↦ hPlus h₀ r₀ z * Φ z / (z - z₀)
  have hΦ_diff : Differentiable ℂ Φ := by fun_prop
  have hΦ_norm : ∀ t y : ℝ, ‖Φ ((t : ℂ) + (y : ℂ) * I)‖ =
      Real.exp (α * y ^ 2 - α * (t - x) ^ 2) := fun t y ↦ by
    dsimp only [Φ]
    rw [show (t : ℂ) + (y : ℂ) * I - (x : ℂ) = ((t - x : ℝ) : ℂ) + (y : ℂ) * I by push_cast; ring]
    exact norm_cexp_neg_mul_sq_sub α (t - x) y
  have hΦ_z₀ : 1 ≤ ‖Φ z₀‖ := by
    have h1 := hΦ_norm x 1; simp only [ofReal_one, one_mul, sub_self] at h1
    rw [h1, one_pow, mul_one, sq, mul_zero, mul_zero, sub_zero, Real.one_le_exp_iff]; exact hα.le
  have hθ_small : θ (3 * |x| / 2) ≤ π * r₀ / 2 := by
    have hge : T₀ ≤ 3 * |x| / 2 := by
      have h1 : T₀ ≤ X₀ := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hmem := hT₀ (3 * |x| / 2) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ_nn _ (by linarith))] at hmem
    exact hmem.le
  have hexp_cmp : Real.exp (-(π * r₀ / 4) * |x|) ≤
      Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) :=
    Real.exp_le_exp.mpr (by nlinarith [hx_pos])
  have hK_top_bot : (∀ t : ℝ, ‖Kplus ((t : ℂ) + (Y : ℂ) * I)‖ ≤
      M₁ * Real.exp (-(π * r₀ / 4) * |x|)) ∧
      (∀ t : ℝ, ‖Kminus ((t : ℂ) + (-Y : ℂ) * I)‖ ≤ M₁ * Real.exp (-(π * r₀ / 4) * |x|)) := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [Kplus]; rw [norm_div, norm_mul, hΦ_norm t Y]
      have hden : 1 ≤ ‖(t : ℂ) + (Y : ℂ) * I - z₀‖ := by
        have him := Complex.abs_im_le_norm ((t : ℂ) + (Y : ℂ) * I - z₀)
        simp only [z₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
          zero_add, add_zero] at him
        exact (show 1 ≤ |Y - 1| by rw [abs_of_nonneg (by linarith)]; linarith).trans him
      have hhm := norm_hMinus_le hh₀ hr₀ (z := (t : ℂ) + (Y : ℂ) * I) (by simp; linarith)
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
        zero_add, add_zero, ofReal_re] at hhm
      have hexp : -2 * π * r₀ * Y + (α * Y ^ 2 - α * (t - x) ^ 2) ≤ -(π * r₀ / 4) * |x| := by
        have hcalc : -2 * π * r₀ * Y + α * Y ^ 2 = -(π * r₀ / 4) * |x| := by
          dsimp only [Y, α]; field_simp [hx_pos.ne']; ring
        nlinarith [hα.le, sq_nonneg (t - x)]
      calc ‖hMinus h₀ r₀ ((t : ℂ) + (Y : ℂ) * I)‖ * Real.exp (α * Y ^ 2 - α * (t - x) ^ 2) /
            ‖(t : ℂ) + (Y : ℂ) * I - z₀‖
          ≤ (M₁ * Real.exp (-2 * π * r₀ * Y)) * Real.exp (α * Y ^ 2 - α * (t - x) ^ 2) / 1 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hhm (Real.exp_pos _).le) zero_lt_one hden
        _ ≤ M₁ * Real.exp (-(π * r₀ / 4) * |x|) := by
            rw [div_one, mul_assoc, ← Real.exp_add]; gcongr
    · dsimp only [Kminus]; rw [norm_div, norm_mul, ← Complex.ofReal_neg, hΦ_norm t (-Y)]
      have hden : 1 ≤ ‖(t : ℂ) + ((-Y : ℝ) : ℂ) * I - z₀‖ := by
        have him := Complex.abs_im_le_norm ((t : ℂ) + ((-Y : ℝ) : ℂ) * I - z₀)
        simp only [z₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
          zero_add, add_zero, ofReal_re] at him
        exact (show 1 ≤ |-Y - 1| by rw [abs_of_nonpos (by linarith)]; linarith).trans him
      have hhp := norm_hPlus_le hh₀ hr₀ (z := (t : ℂ) + ((-Y : ℝ) : ℂ) * I) (by simp; linarith)
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
        zero_add, add_zero, ofReal_re] at hhp
      have hexp : 2 * π * r₀ * (-Y) + (α * (-Y) ^ 2 - α * (t - x) ^ 2) ≤ -(π * r₀ / 4) * |x| := by
        have hcalc : 2 * π * r₀ * (-Y) + α * (-Y) ^ 2 = -(π * r₀ / 4) * |x| := by
          dsimp only [Y, α]; field_simp [hx_pos.ne']; ring
        nlinarith [hα.le, sq_nonneg (t - x)]
      calc ‖hPlus h₀ r₀ ((t : ℂ) + ((-Y : ℝ) : ℂ) * I)‖ *
              Real.exp (α * (-Y) ^ 2 - α * (t - x) ^ 2) /
              ‖(t : ℂ) + ((-Y : ℝ) : ℂ) * I - z₀‖
          ≤ (M₁ * Real.exp (2 * π * r₀ * (-Y))) *
              Real.exp (α * (-Y) ^ 2 - α * (t - x) ^ 2) / 1 :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hhp (Real.exp_pos _).le) zero_lt_one hden
        _ ≤ M₁ * Real.exp (-(π * r₀ / 4) * |x|) := by
            rw [div_one, mul_assoc, ← Real.exp_add]; gcongr
  have hvert_bound : ∀ (ε : ℝ), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∀ (s : ℝ), s = x + L ∨ s = x - L →
      ‖∫ y : ℝ in ε..Y, Kplus ((s : ℂ) + (y : ℂ) * I)‖ ≤ M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) ∧
      ‖∫ y : ℝ in (-Y)..(-ε), Kminus ((s : ℂ) + (y : ℂ) * I)‖ ≤
        M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) := fun ε hε s hs_eq ↦ by
    have hden1 : ∀ y : ℝ, 1 ≤ ‖(s : ℂ) + (y : ℂ) * I - z₀‖ := fun y ↦ by
      have hre := Complex.abs_re_le_norm ((s : ℂ) + (y : ℂ) * I - z₀)
      simp only [z₀, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hre
      have hL_le : L ≤ ‖(s : ℂ) + (y : ℂ) * I - z₀‖ := by
        rcases hs_eq with rfl | rfl
        · rwa [add_sub_cancel_left, abs_of_nonneg (by linarith)] at hre
        · rwa [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith)] at hre
      linarith
    have hsx : (s - x) ^ 2 = L ^ 2 := by rcases hs_eq with rfl | rfl <;> ring
    have hexp_s : ∀ y : ℝ, |y| ≤ Y → Real.exp (α * y ^ 2 - α * (s - x) ^ 2) ≤
        Real.exp (-(π * r₀ / 4) * |x|) := fun y hy ↦ by
      refine Real.exp_le_exp.mpr ?_; rw [hsx]
      have hy2 : y ^ 2 ≤ Y ^ 2 := by nlinarith [abs_le.mp hy]
      have hcalc : α * Y ^ 2 - α * L ^ 2 = -(3 * π * r₀ / 4) * |x| := by
        dsimp only [Y, L, α]; field_simp [hx_pos.ne']; ring
      have h1 : α * y ^ 2 - α * L ^ 2 ≤ α * Y ^ 2 - α * L ^ 2 := by gcongr
      have hpi : 0 ≤ π * r₀ * |x| := by positivity
      linarith
    have hY_abs : |Y - ε| = Y - ε := abs_of_nonneg (by linarith [hε.2, hY])
    have hY_abs' : |-ε - -Y| = Y - ε := (abs_of_nonneg (by linarith [hε.2, hY])).trans (by ring)
    have hlen : Y - ε ≤ |x| := by dsimp only [Y]; linarith [hε.1]
    refine ⟨(intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := Y)
        (C := M₁ * Real.exp (-(π * r₀ / 4) * |x|)) fun y hy ↦ ?_).trans ?_,
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := -Y) (b := -ε)
        (C := M₁ * Real.exp (-(π * r₀ / 4) * |x|)) fun y hy ↦ ?_).trans ?_⟩
    · rw [Set.uIoc_of_le (by linarith [hε.2, hY])] at hy
      dsimp only [Kplus]; rw [norm_div, norm_mul, hΦ_norm s y]
      have := norm_hMinus_le_l1 hh₀ hr₀ (z := (s : ℂ) + (y : ℂ) * I)
        (by simp; linarith [hy.1, hε.1])
      have := hden1 y; have := hexp_s y (abs_le.mpr ⟨by linarith [hy.1, hε.1], hy.2⟩)
      calc ‖hMinus h₀ r₀ _‖ * Real.exp _ / ‖_‖
          ≤ M₁ * Real.exp (-(π * r₀ / 4) * |x|) / 1 := by gcongr
        _ = M₁ * Real.exp (-(π * r₀ / 4) * |x|) := div_one _
    · rw [hY_abs]; exact (mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring)
    · rw [Set.uIoc_of_le (by linarith [hε.2, hY])] at hy
      dsimp only [Kminus]; rw [norm_div, norm_mul, hΦ_norm s y]
      have := norm_hPlus_le_l1 hh₀ hr₀ (z := (s : ℂ) + (y : ℂ) * I) (by simp; linarith [hy.2, hε.1])
      have := hden1 y; have := hexp_s y (abs_le.mpr ⟨hy.1.le, by linarith [hy.2, hε.1]⟩)
      calc ‖hPlus h₀ r₀ _‖ * Real.exp _ / ‖_‖ ≤ M₁ * Real.exp (-(π * r₀ / 4) * |x|) / 1 := by gcongr
        _ = M₁ * Real.exp (-(π * r₀ / 4) * |x|) := div_one _
    · rw [hY_abs']; exact (mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq (by ring)
  have hhoriz_edge :
      ‖∫ t in (x - L)..(x + L), Kplus ((t : ℂ) + (Y : ℂ) * I)‖ ≤
        M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) ∧
      ‖∫ t in (x - L)..(x + L), Kminus ((t : ℂ) + (-Y : ℂ) * I)‖ ≤
        M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) := by
    have hlen : |x + L - (x - L)| = |x| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ x + L - (x - L))]; dsimp only [L]; ring
    exact ⟨(intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hK_top_bot.1 t).trans_eq
        (by rw [hlen]; ring),
      (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hK_top_bot.2 t).trans_eq
        (by rw [hlen]; ring)⟩
  have hrect_ineq : ∀ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      2 * π * ‖hMinus h₀ r₀ z₀‖ * ‖Φ z₀‖ ≤
        ‖(∫ t in (x - L)..(x + L), Kplus ((t : ℂ) + (ε : ℂ) * I)) +
          (∫ t in (x - L)..(x + L), Kminus ((t : ℂ) + (-ε : ℂ) * I))‖ +
          6 * M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) := fun ε hε ↦ by
    have hεY : ε ≤ Y := by linarith [hε.2, hY]
    have hnegεY : -Y ≤ -ε := by linarith [hε.2, hY]
    have hGc_pos : ContinuousOn (fun z ↦ hMinus h₀ r₀ z * Φ z) ([[x - L, x + L]] ×ℂ [[ε, Y]]) :=
      ((continuousOn_hMinus hh₀ hr₀).mono fun z hz ↦ by
        rw [Complex.mem_reProdIm, Set.uIcc_of_le hεY] at hz
        exact hε.1.le.trans hz.2.1).mul hΦ_diff.continuous.continuousOn
    have hGd_pos : DifferentiableOn ℂ (fun z ↦ hMinus h₀ r₀ z * Φ z)
        (Ioo (x - L) (x + L) ×ℂ Ioo ε Y) :=
      ((differentiableOn_hMinus hh₀ hr₀).mono fun z hz ↦ by
        rw [Complex.mem_reProdIm] at hz; exact hε.1.trans hz.2.1).mul hΦ_diff.differentiableOn
    have hc_pos := cauchy_rect_formula (by linarith : 0 < L)
      (by linarith [hε.2]) (by linarith) hGc_pos hGd_pos
    have hF_neg_cont : ContinuousOn Kminus ([[x - L, x + L]] ×ℂ [[-Y, -ε]]) :=
      (((continuousOn_hPlus hh₀ hr₀).mono fun z hz ↦ by
        rw [Complex.mem_reProdIm, Set.uIcc_of_le hnegεY] at hz
        exact hz.2.2.trans (by linarith [hε.1])).mul hΦ_diff.continuous.continuousOn).div
        (continuousOn_id.sub continuousOn_const) fun z hz heq ↦ by
          rw [Complex.mem_reProdIm, Set.uIcc_of_le hnegεY] at hz
          have him := congrArg Complex.im (sub_eq_zero.mp heq)
          simp only [z₀, add_im, ofReal_im, I_im, zero_add] at him; linarith [hz.2.2, hε.1]
    have hF_neg_diff : DifferentiableOn ℂ Kminus (Ioo (x - L) (x + L) ×ℂ Ioo (-Y) (-ε)) :=
      (((differentiableOn_hPlus hh₀ hr₀).mono fun z hz ↦ by
        rw [Complex.mem_reProdIm] at hz; exact hz.2.2.trans (by linarith [hε.1])).mul
          hΦ_diff.differentiableOn).div
        (differentiableOn_id.sub (differentiableOn_const z₀)) fun z hz heq ↦ by
          rw [Complex.mem_reProdIm] at hz
          have him := congrArg Complex.im (sub_eq_zero.mp heq)
          simp only [z₀, add_im, ofReal_im, I_im, zero_add] at him; linarith [hz.2.2, hε.1]
    let z₂ : ℂ := ((x - L : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * I
    let w₂ : ℂ := ((x + L : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * I
    have hz₂_re : z₂.re = x - L := by simp [z₂]
    have hz₂_im : z₂.im = -Y := by simp [z₂]
    have hw₂_re : w₂.re = x + L := by simp [w₂]
    have hw₂_im : w₂.im = -ε := by simp [w₂]
    have hc_neg := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      Kminus z₂ w₂ (by rwa [hz₂_re, hw₂_re, hz₂_im, hw₂_im])
      (by rwa [hz₂_re, hw₂_re, hz₂_im, hw₂_im, min_eq_left (by linarith),
        max_eq_right (by linarith), min_eq_left hnegεY, max_eq_right hnegεY])
    rw [hz₂_re, hw₂_re, hz₂_im, hw₂_im] at hc_neg
    have hsub := congrArg₂ (· - ·) hc_pos hc_neg
    rw [sub_zero] at hsub
    have hlhs : 2 * π * ‖hMinus h₀ r₀ z₀‖ * ‖Φ z₀‖ =
        ‖(2 * (π : ℂ) * I) * (hMinus h₀ r₀ z₀ * Φ z₀)‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]; ring
    rw [hlhs, ← hsub]
    have hR1 := (hvert_bound ε hε (x + L) (Or.inl rfl)).1
    have hL1 := (hvert_bound ε hε (x - L) (Or.inr rfl)).1
    have hR2 := (hvert_bound ε hε (x + L) (Or.inl rfl)).2
    have hL2 := (hvert_bound ε hε (x - L) (Or.inr rfl)).2
    have hrearr : ∀ bp tp rp lp bm tm rm lm : ℂ,
        (bp - tp + I • rp - I • lp) - (bm - tm + I • rm - I • lm) =
        (bp + tm) - tp - bm + I • rp - I • lp - I • rm + I • lm := fun _ _ _ _ _ _ _ _ ↦ by
      simp only [smul_eq_mul]; ring
    change ‖_‖ ≤ _; simp only [Complex.ofReal_neg]; rw [hrearr]
    calc ‖_‖ ≤ ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ := by
          grw [norm_add_le, norm_sub_le, norm_sub_le, norm_add_le, norm_sub_le, norm_sub_le]
      _ ≤ ‖(∫ t in (x - L)..(x + L), Kplus ((t : ℂ) + (ε : ℂ) * I)) +
            (∫ t in (x - L)..(x + L), Kminus ((t : ℂ) + (-ε : ℂ) * I))‖ +
            6 * M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) := by
          simp only [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
          linarith [hhoriz_edge.1, hhoriz_edge.2, hR1, hL1, hR2, hL2]
  let slitFn : ℝ → ℝ → ℂ := fun ε t ↦
    Kplus ((t : ℂ) + (ε : ℂ) * I) + Kminus ((t : ℂ) + (-ε : ℂ) * I)
  have hslit_cont : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ContinuousOn (fun t : ℝ ↦ Kplus ((t : ℂ) + (ε : ℂ) * I)) (Set.uIcc (x - L) (x + L)) ∧
      ContinuousOn (fun t : ℝ ↦ Kminus ((t : ℂ) + (-ε : ℂ) * I))
        (Set.uIcc (x - L) (x + L)) := fun ε hε ↦ by
    have hc1 := (continuousOn_hMinus hh₀ hr₀).comp (by fun_prop)
      (fun t _ ↦ by simp [hε.1.le] : Set.MapsTo (fun t : ℝ ↦ (t : ℂ) + (ε : ℂ) * I)
        (Set.uIcc (x - L) (x + L)) {z : ℂ | 0 ≤ z.im})
    have hc2 := (continuousOn_hPlus hh₀ hr₀).comp (by fun_prop)
      (fun t _ ↦ by simp [hε.1.le] : Set.MapsTo (fun t : ℝ ↦ (t : ℂ) + (-ε : ℂ) * I)
        (Set.uIcc (x - L) (x + L)) {z : ℂ | z.im ≤ 0})
    refine ⟨hc1.mul (hΦ_diff.continuous.comp (by fun_prop)).continuousOn |>.div
        (by fun_prop) fun t _ heq ↦ ?_,
      hc2.mul (hΦ_diff.continuous.comp (by fun_prop)).continuousOn |>.div
        (by fun_prop) fun t _ heq ↦ ?_⟩
    · have him := congrArg Complex.im (sub_eq_zero.mp heq)
      simp only [z₀, add_im, ofReal_im, ofReal_re, mul_im, I_re, mul_zero, I_im, mul_one,
        zero_add, add_zero] at him
      linarith [hε.2]
    · have him := congrArg Complex.im (sub_eq_zero.mp heq)
      simp only [z₀, add_im, ofReal_im, ofReal_re, mul_im, neg_im, neg_re, I_re, mul_zero,
        I_im, mul_one, zero_add, add_zero] at him
      linarith [hε.1]
  have hslit_lim : Tendsto (fun ε : ℝ ↦ ∫ t in (x - L)..(x + L), slitFn ε t)
      (𝓝[>] 0) (𝓝 (∫ t in (x - L)..(x + L), 𝓕 h₀ t * Φ t / ((t : ℂ) - z₀))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 4 * M₁ * Real.exp (α / 4)) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      exact (((hslit_cont ε hε).1.add (hslit_cont ε hε).2).aestronglyMeasurable
        measurableSet_uIcc).mono_measure (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      filter_upwards with t _
      have hd1 : 1 / 2 ≤ ‖(t : ℂ) + (ε : ℂ) * I - z₀‖ := by
        have him := Complex.abs_im_le_norm ((t : ℂ) + (ε : ℂ) * I - z₀)
        simp only [z₀, sub_im, add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one,
          zero_add, add_zero] at him
        exact (show (1 / 2 : ℝ) ≤ |ε - 1| by
          rw [abs_of_nonpos (by linarith [hε.2])]; linarith [hε.2]).trans him
      have hd2 : 1 / 2 ≤ ‖(t : ℂ) + (-ε : ℂ) * I - z₀‖ := by
        have him := Complex.abs_im_le_norm ((t : ℂ) + (-ε : ℂ) * I - z₀)
        simp only [z₀, sub_im, add_im, ofReal_im, mul_im, neg_im, I_re, mul_zero, neg_re, I_im,
          mul_one, zero_add, add_zero] at him
        exact (show (1 / 2 : ℝ) ≤ |-ε - 1| by
          rw [abs_of_nonpos (by linarith [hε.1])]; linarith [hε.1]).trans him
      have hhm := norm_hMinus_le_l1 hh₀ hr₀ (z := (t : ℂ) + (ε : ℂ) * I) (by simp [hε.1.le])
      have hhp := norm_hPlus_le_l1 hh₀ hr₀ (z := (t : ℂ) + (-ε : ℂ) * I) (by simp [hε.1.le])
      have hα_e : α * ε ^ 2 ≤ α / 4 := by
        have h1 : ε ^ 2 ≤ 1 / 4 := by nlinarith [hε.1, hε.2]
        nlinarith [mul_le_mul_of_nonneg_left h1 hα.le]
      have hα_tx : 0 ≤ α * (t - x) ^ 2 := mul_nonneg hα.le (sq_nonneg _)
      have hphi1 : ‖Φ ((t : ℂ) + (ε : ℂ) * I)‖ ≤ Real.exp (α / 4) := by
        rw [hΦ_norm t ε]; exact Real.exp_le_exp.mpr (by linarith)
      have hphi2 : ‖Φ ((t : ℂ) + (-ε : ℂ) * I)‖ ≤ Real.exp (α / 4) := by
        rw [← Complex.ofReal_neg, hΦ_norm t (-ε)]
        simp only [neg_sq]; exact Real.exp_le_exp.mpr (by linarith)
      calc ‖slitFn ε t‖ ≤ ‖Kplus ((t : ℂ) + (ε : ℂ) * I)‖ + ‖Kminus ((t : ℂ) + (-ε : ℂ) * I)‖ :=
            norm_add_le _ _
        _ ≤ M₁ * Real.exp (α / 4) / (1 / 2) + M₁ * Real.exp (α / 4) / (1 / 2) := by
            dsimp only [Kplus, Kminus]; gcongr <;> rw [norm_div, norm_mul] <;> gcongr
        _ = 4 * M₁ * Real.exp (α / 4) := by ring
    · filter_upwards with t _
      have harg1 : Tendsto (fun ε : ℝ ↦ (t : ℂ) + (ε : ℂ) * I) (𝓝[>] 0)
          (𝓝[{z : ℂ | 0 ≤ z.im}] (t : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
            (t : ℂ) + (ε : ℂ) * I).tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by simp [hε.le])
      have harg2 : Tendsto (fun ε : ℝ ↦ (t : ℂ) + (-ε : ℂ) * I) (𝓝[>] 0)
          (𝓝[{z : ℂ | z.im ≤ 0}] (t : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
            (t : ℂ) + (-ε : ℂ) * I).tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ by simp [hε.le])
      have hlim1 := ((continuousOn_hMinus hh₀ hr₀) (t : ℂ) (by simp)).tendsto.comp harg1
      have hlim2 := ((continuousOn_hPlus hh₀ hr₀) (t : ℂ) (by simp)).tendsto.comp harg2
      have hne_t : (t : ℂ) - z₀ ≠ 0 := fun heq ↦ by
        have him := congrArg Complex.im (sub_eq_zero.mp heq); simp [z₀] at him
      have hphi_p : Tendsto (fun ε : ℝ ↦ Φ ((t : ℂ) + (ε : ℂ) * I)) (𝓝[>] 0) (𝓝 (Φ t)) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
          Φ ((t : ℂ) + (ε : ℂ) * I)).tendsto 0).mono_left nhdsWithin_le_nhds
      have hphi_m : Tendsto (fun ε : ℝ ↦ Φ ((t : ℂ) + (-ε : ℂ) * I)) (𝓝[>] 0) (𝓝 (Φ t)) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
          Φ ((t : ℂ) + (-ε : ℂ) * I)).tendsto 0).mono_left nhdsWithin_le_nhds
      have hden_p : Tendsto (fun ε : ℝ ↦ (t : ℂ) + (ε : ℂ) * I - z₀) (𝓝[>] 0)
          (𝓝 ((t : ℂ) - z₀)) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
          (t : ℂ) + (ε : ℂ) * I - z₀).tendsto 0).mono_left nhdsWithin_le_nhds
      have hden_m : Tendsto (fun ε : ℝ ↦ (t : ℂ) + (-ε : ℂ) * I - z₀) (𝓝[>] 0)
          (𝓝 ((t : ℂ) - z₀)) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
          (t : ℂ) + (-ε : ℂ) * I - z₀).tendsto 0).mono_left nhdsWithin_le_nhds
      have hsum_lim :=
        ((hlim1.mul hphi_p).div hden_p hne_t).add ((hlim2.mul hphi_m).div hden_m hne_t)
      refine hsum_lim.congr' (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq ?_
      congr 1; rw [← add_div, ← add_mul, hMinus_add_hPlus_eq_fourier hh₀ hr₀ hvan t]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦
      ‖(∫ t in (x - L)..(x + L), Kplus ((t : ℂ) + (ε : ℂ) * I)) +
        (∫ t in (x - L)..(x + L), Kminus ((t : ℂ) + (-ε : ℂ) * I))‖ +
        6 * M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|)) (𝓝[>] 0)
      (𝓝 (‖∫ t in (x - L)..(x + L), 𝓕 h₀ t * Φ t / ((t : ℂ) - z₀)‖ +
          6 * M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|))) := by
    refine (hslit_lim.norm.congr' ?_).add_const _
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact congrArg norm (intervalIntegral.integral_add
      (hslit_cont ε hε).1.intervalIntegrable (hslit_cont ε hε).2.intervalIntegrable)
  have hle_lim : 2 * π * ‖hMinus h₀ r₀ z₀‖ * ‖Φ z₀‖ ≤
      ‖∫ t in (x - L)..(x + L), 𝓕 h₀ t * Φ t / ((t : ℂ) - z₀)‖ +
        6 * M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
          exact hrect_ineq ε hε)
  have hslit_bound : ‖∫ t in (x - L)..(x + L), 𝓕 h₀ t * Φ t / ((t : ℂ) - z₀)‖ ≤
      C₀' * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := x - L) (b := x + L)
      (C := C₀' * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|)) fun t ht ↦ ?_).trans_eq ?_
    · rw [Set.uIoc_of_le (by linarith)] at ht; dsimp only [L] at ht; rw [norm_div, norm_mul]
      have hden : 1 ≤ ‖(t : ℂ) - z₀‖ := by simpa [z₀] using Complex.abs_im_le_norm ((t : ℂ) - z₀)
      have hphi : ‖Φ t‖ ≤ 1 := by
        have h0 := hΦ_norm t 0; simp only [ofReal_zero, zero_mul, add_zero] at h0
        rw [h0, sq, mul_zero, mul_zero, zero_sub, Real.exp_le_one_iff]
        nlinarith [hα.le, sq_nonneg (t - x)]
      have htx : |t - x| ≤ |x| / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_lo : |x| / 2 ≤ |t| := by
        have := abs_sub_abs_le_abs_sub x t; rw [abs_sub_comm] at this; linarith
      have ht_hi : |t| ≤ 3 * |x| / 2 := calc
        |t| = |(t - x) + x| := by rw [sub_add_cancel]
        _ ≤ |t - x| + |x| := abs_add_le _ _
        _ ≤ |x| / 2 + |x| := by linarith
        _ = 3 * |x| / 2 := by ring
      have hθ_ge : θ (3 * |x| / 2) ≤ θ |t| :=
        hθ_anti (Set.mem_Ici.mpr (abs_nonneg t)) (Set.mem_Ici.mpr (by linarith [hx_pos])) ht_hi
      have hexp_t : Real.exp (-θ |t| * |t|) ≤ Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : (1 / 2 : ℝ) * θ (3 * |x| / 2) * |x| ≤ θ |t| * |t| := calc
          (1 / 2 : ℝ) * θ (3 * |x| / 2) * |x| = θ (3 * |x| / 2) * (|x| / 2) := by ring
          _ ≤ θ |t| * |t| := mul_le_mul hθ_ge ht_lo (by linarith [hx_pos]) (hθ_nn _ (abs_nonneg t))
        linarith
      calc ‖𝓕 h₀ t‖ * ‖Φ t‖ / ‖(t : ℂ) - z₀‖ ≤ ‖𝓕 h₀ t‖ * 1 / 1 := by gcongr
        _ ≤ C₀' * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by
            rw [mul_one, div_one]
            exact (hdec t).trans (mul_le_mul (le_max_left _ _) hexp_t (Real.exp_pos _).le hC₀')
    · rw [abs_of_nonneg (by linarith : 0 ≤ x + L - (x - L)),
        show x + L - (x - L) = |x| by dsimp only [L]; ring]; ring
  have h2pi_le : 2 * π * ‖hMinus h₀ r₀ z₀‖ ≤
      (C₀' + 6 * M₁) * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := calc
    2 * π * ‖hMinus h₀ r₀ z₀‖ ≤ 2 * π * ‖hMinus h₀ r₀ z₀‖ * ‖Φ z₀‖ :=
      le_mul_of_one_le_right (by positivity) hΦ_z₀
    _ ≤ ‖∫ t in (x - L)..(x + L), 𝓕 h₀ t * Φ t / ((t : ℂ) - z₀)‖ +
          6 * M₁ * |x| * Real.exp (-(π * r₀ / 4) * |x|) := hle_lim
    _ ≤ C₀' * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) +
          6 * M₁ * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by gcongr
    _ = (C₀' + 6 * M₁) * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by ring
  calc ‖hMinus h₀ r₀ z₀‖
      = (2 * π)⁻¹ * (2 * π * ‖hMinus h₀ r₀ z₀‖) := by field_simp [Real.pi_ne_zero]
    _ ≤ ((C₀' + 6 * M₁) / (2 * π)) * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by
        rw [show ((C₀' + 6 * M₁) / (2 * π)) * |x| *
              Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) =
            (2 * π)⁻¹ * ((C₀' + 6 * M₁) * |x| *
              Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|)) by ring]
        gcongr
    _ ≤ K * |x| * Real.exp (-(1 / 2 : ℝ) * θ (3 * |x| / 2) * |x|) := by
        gcongr; exact le_max_right _ _

end ContourEstimate

/-! ### Section 4: Right-Half-Plane Hardy Reduction and Szegő--Jensen Vanishing -/

section HardyVanishing

private lemma isOpen_re_gt (σ₀ : ℝ) : IsOpen {s : ℂ | σ₀ < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma isOpen_im_gt (y₀ : ℝ) : IsOpen {z : ℂ | y₀ < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

private lemma isRightHalfPlaneHardy_hMinus {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Complex.IsRightHalfPlaneHardy (fun w : ℂ ↦ hMinus h₀ r₀ (I * (w + 1)))
      (fun t : ℝ ↦ hMinus h₀ r₀ (-(t : ℂ) + I)) 0 := by
  let G : ℂ → ℂ := fun w ↦ hMinus h₀ r₀ (I * (w + 1))
  let g : ℝ → ℂ := fun t ↦ hMinus h₀ r₀ (-(t : ℂ) + I)
  let M₁ : ℝ := ∫ s : ℝ, ‖h₀ s‖
  have hM₁ : 0 ≤ M₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hG_diff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} :=
    (differentiableOn_hMinus hh₀ hr₀).comp
      (differentiable_const I |>.mul
        (differentiable_id.add (differentiable_const 1))).differentiableOn
      fun w hw ↦ by
        rw [Set.mem_ofPred_eq] at hw ⊢
        simp only [mul_im, I_re, zero_mul, I_im, one_mul, add_re, one_re, zero_add]; linarith
  have hg_cont : Continuous g :=
    (continuousOn_hMinus hh₀ hr₀).comp_continuous (by fun_prop) fun t ↦ by simp
  have hG_bd : ∀ ε : ℝ, 0 ≤ ε → ∀ t : ℝ, ‖G ((ε : ℂ) + (t : ℂ) * I)‖ ≤ M₁ := fun ε hε t ↦ by
    refine norm_hMinus_le_l1 hh₀ hr₀ ?_
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, add_re, ofReal_re, mul_re, I_im, mul_one,
      ofReal_im, one_re]; linarith
  have hg_bd : ∀ t : ℝ, ‖g t‖ ≤ M₁ := fun t ↦ norm_hMinus_le_l1 hh₀ hr₀ (by simp)
  rw [Complex.isRightHalfPlaneHardy_iff]
  refine ⟨(Complex.analyticOnNhd_iff_differentiableOn (isOpen_re_gt 0)).mpr hG_diff,
    hg_cont.aestronglyMeasurable, ?_, M₁ ^ 2, sq_nonneg M₁, ?_, ?_⟩
  · intro a b _
    have hlim : Tendsto (fun ε : ℝ ↦ ∫ t in a..b,
        ‖G (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I) - g t‖ ^ 2) (𝓝[>] 0) (𝓝 (∫ _ in a..b, (0 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (2 * M₁) ^ 2) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hc : Continuous (fun t : ℝ ↦ G (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I) - g t) :=
          ((hG_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simp [hε]).sub hg_cont)
        exact (hc.norm.pow 2).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards with t _
        rw [zero_add, Real.norm_of_nonneg (sq_nonneg _)]
        calc ‖G ((ε : ℂ) + (t : ℂ) * I) - g t‖ ^ 2
            ≤ (‖G ((ε : ℂ) + (t : ℂ) * I)‖ + ‖g t‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
          _ ≤ (2 * M₁) ^ 2 := by gcongr; linarith [hG_bd ε hε.le t, hg_bd t]
      · filter_upwards with t _
        have harg : Tendsto (fun ε : ℝ ↦ I * (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I + 1)) (𝓝[>] 0)
            (𝓝[{z : ℂ | 0 ≤ z.im}] (-(t : ℂ) + I)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous (fun ε : ℝ ↦ I * (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I + 1)) := by
              fun_prop
            have h0 : I * (((0 + (0 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I + 1) = -(t : ℂ) + I := by
              simp only [add_zero, Complex.ofReal_zero, zero_add]
              calc I * ((t : ℂ) * I + 1) = (t : ℂ) * (I * I) + I := by ring
                _ = -(t : ℂ) + I := by rw [Complex.I_mul_I]; ring
            rw [← h0]; exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            simp only [mul_im, I_re, zero_mul, I_im, one_mul, add_re, ofReal_re, mul_re,
              ofReal_im, one_re]; linarith
        have hpt := ((continuousOn_hMinus hh₀ hr₀) (-(t : ℂ) + I) (by simp)).tendsto.comp harg
        have hpt' : Tendsto (fun ε : ℝ ↦
            hMinus h₀ r₀ (I * (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I + 1)) - g t) (𝓝[>] 0) (𝓝 0) := by
          simpa [g] using hpt.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ g t) _ _)
        simpa [G] using hpt'.norm.pow 2
    simpa using hlim
  · intro a
    refine ⟨(hg_cont.norm.pow 2).integrableOn_Icc, ?_⟩
    exact (intervalIntegral.integral_mono_on (by linarith)
      ((hg_cont.norm.pow 2).intervalIntegrable a (a + 1))
      (intervalIntegrable_const (c := M₁ ^ 2) (a := a) (b := a + 1)) fun t _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hg_bd t) 2).trans_eq (by simp)
  · intro ε hε a
    have hc : Continuous (fun t : ℝ ↦ ‖G (((0 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
      (hG_diff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by simp [hε]).norm.pow 2
    refine (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable a (a + 1))
      (intervalIntegrable_const (c := M₁ ^ 2) (a := a) (b := a + 1)) fun t _ ↦ ?_).trans_eq
      (by simp)
    rw [zero_add]; exact pow_le_pow_left₀ (norm_nonneg _) (hG_bd ε hε.le t) 2

private lemma summable_log_mul_add_div_sq {K : ℝ} (hK : 1 ≤ K) :
    Summable (fun m : ℕ ↦ Real.log (K * (m + 1)) / (m : ℝ) ^ 2) := by
  have hdom : Summable (fun m : ℕ ↦ 2 * Real.sqrt (2 * K) * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hdom
  · rcases eq_or_ne m 0 with rfl | _ <;>
      [simp; exact div_nonneg (Real.log_nonneg (by nlinarith [show (1 : ℝ) ≤ m + 1 by linarith]))
        (sq_nonneg _)]
  · rcases eq_or_ne m 0 with rfl | hm
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero]; positivity
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have harg : 0 < K * ((m : ℝ) + 1) := by positivity
      have hsqrt_le : Real.log (K * ((m : ℝ) + 1)) ≤ 2 * Real.sqrt (K * ((m : ℝ) + 1)) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr harg)
        rw [Real.log_sqrt harg.le] at h1; linarith
      have hsqrt_m : Real.sqrt (K * ((m : ℝ) + 1)) ≤ Real.sqrt (2 * K) * Real.sqrt m := by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hdiv : Real.sqrt (m : ℝ) / (m : ℝ) ^ 2 = ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_sub (by linarith)]
        norm_num [Real.rpow_neg (by linarith : (0 : ℝ) ≤ m)]
      calc Real.log (K * ((m : ℝ) + 1)) / (m : ℝ) ^ 2
          ≤ (2 * (Real.sqrt (2 * K) * Real.sqrt m)) / (m : ℝ) ^ 2 := by gcongr; linarith
        _ = 2 * Real.sqrt (2 * K) * ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [← hdiv]; ring

private lemma summable_of_summable_even_div {θ : ℝ → ℝ}
    (hθ_anti : AntitoneOn θ (Set.Ici 0)) (hθ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ θ t)
    (heven : Summable (fun m : ℕ ↦ θ (2 * m) / m)) :
    Summable (fun k : ℕ ↦ θ k / k) := by
  have hnn : ∀ k : ℕ, 0 ≤ θ k / k := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | _
    · simp
    · exact div_nonneg (hθ_nn k (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
  let B : ℝ := θ 1 + (3 / 2 : ℝ) * ∑' m : ℕ, θ (2 * m) / m
  refine summable_of_sum_le (c := B) hnn (fun s ↦ ?_)
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have hs_le : ∑ k ∈ s, θ k / k ≤ ∑ k ∈ Finset.range (2 * N + 2), θ k / k :=
    Finset.sum_le_sum_of_subset_of_nonneg (hN.trans (Finset.range_mono (by omega)))
      (fun k _ _ ↦ hnn k)
  have hpair : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), θ k / k =
      ∑ m ∈ Finset.range n, (θ (2 * m) / (2 * m : ℕ) + θ (2 * m + 1) / (2 * m + 1 : ℕ)) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast; ring
  have hterm : ∀ m : ℕ, 1 ≤ m →
      θ (2 * m) / (2 * m : ℕ) + θ (2 * m + 1) / (2 * m + 1 : ℕ) ≤
        (3 / 2 : ℝ) * (θ (2 * m) / m) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hanti : θ ((2 * m + 1 : ℕ) : ℝ) ≤ θ ((2 * m : ℕ) : ℝ) :=
      hθ_anti (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by push_cast; linarith)
    have hodd : θ ((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ θ (2 * m) / m := by
      push_cast [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at hanti ⊢
      exact (div_le_div_of_nonneg_right hanti (by positivity)).trans
        (div_le_div_of_nonneg_left (hθ_nn _ (by positivity)) hm_pos (by linarith))
    have hev_eq : θ ((2 * m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = (1 / 2 : ℝ) * (θ (2 * m) / m) := by
      push_cast [Nat.cast_mul, Nat.cast_ofNat]; ring
    push_cast [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at hodd hev_eq ⊢; linarith
  have hsum_even_nn : ∀ m : ℕ, 0 ≤ θ (2 * m) / m := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | _ <;>
      [simp; exact div_nonneg (hθ_nn _ (by positivity)) (by positivity)]
  have hsplit : ∑ m ∈ Finset.range (N + 1),
      (θ (2 * m) / (2 * m : ℕ) + θ (2 * m + 1) / (2 * m + 1 : ℕ)) =
      θ 0 / (0 : ℕ) + θ 1 / (1 : ℕ) + ∑ m ∈ Finset.Ico 1 (N + 1),
        (θ (2 * m) / (2 * m : ℕ) + θ (2 * m + 1) / (2 * m + 1 : ℕ)) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]; simp
  calc ∑ k ∈ s, θ k / k
      ≤ ∑ k ∈ Finset.range (2 * (N + 1)), θ k / k := by simpa [mul_add] using hs_le
    _ = ∑ m ∈ Finset.range (N + 1),
          (θ (2 * m) / (2 * m : ℕ) + θ (2 * m + 1) / (2 * m + 1 : ℕ)) := hpair (N + 1)
    _ = θ 0 / (0 : ℕ) + θ 1 / (1 : ℕ) + ∑ m ∈ Finset.Ico 1 (N + 1),
          (θ (2 * m) / (2 * m : ℕ) + θ (2 * m + 1) / (2 * m + 1 : ℕ)) := hsplit
    _ ≤ θ 1 + ∑ m ∈ Finset.Ico 1 (N + 1), (3 / 2 : ℝ) * (θ (2 * m) / m) := by
        simp only [Nat.cast_zero, div_zero, Nat.cast_one, div_one, zero_add]
        gcongr with m hm; exact hterm m (Finset.mem_Ico.mp hm).1
    _ ≤ θ 1 + ∑ m ∈ Finset.range (N + 1), (3 / 2 : ℝ) * (θ (2 * m) / m) :=
        add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
          (fun m _ _ ↦ mul_nonneg (by norm_num) (hsum_even_nn m)))
    _ ≤ B := by
        dsimp only [B]; rw [← Finset.mul_sum]; gcongr
        exact heven.sum_le_tsum (Finset.range (N + 1)) (fun m _ ↦ hsum_even_nn m)

private lemma hMinus_eq_zero_of_decay {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hvan : ∀ s ∈ Set.Ioo (-r₀) r₀, h₀ s = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 h₀ ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|)) :
    ∀ u : ℝ, hMinus h₀ r₀ u = 0 := by
  obtain ⟨C, hC⟩ := hdec
  obtain ⟨K, hK1, X₀, _, hcontour⟩ :=
    norm_hMinus_add_I_le hθ.antitoneOn hθ.nonneg hθ.tendsto_zero hh₀ hr₀ hvan hC
  let G : ℂ → ℂ := fun w ↦ hMinus h₀ r₀ (I * (w + 1))
  let g : ℝ → ℂ := fun t ↦ hMinus h₀ r₀ (-(t : ℂ) + I)
  have hG : Complex.IsRightHalfPlaneHardy G g 0 := isRightHalfPlaneHardy_hMinus hh₀ hr₀
  have hG_zero : ∀ w : ℂ, 0 < w.re → G w = 0 := fun w₀ hw₀ ↦ by
    by_contra hw₀_ne
    let D : ℝ := w₀.re
    let y₀ : ℝ := w₀.im
    have hD : 0 < D := hw₀
    have hval : G ((0 + D : ℝ) + (y₀ : ℂ) * I) ≠ 0 := by
      simpa [D, y₀, zero_add, Complex.re_add_im w₀] using hw₀_ne
    have hae_ne : ∀ᵐ t : ℝ ∂volume, g t ≠ 0 := hG.ae_ne_zero ⟨w₀, hw₀, hw₀_ne⟩
    have hnegLog_int := (hG.szego_jensen_inequality hD y₀ hval).2.2.1
    let F : ℝ → ℝ := fun t ↦ Real.negLog ‖g t‖ * Real.poissonKernelRight D (t - y₀)
    have hF_nn : ∀ t : ℝ, 0 ≤ F t := fun t ↦
      mul_nonneg (Real.negLog_nonneg _) (Real.poissonKernelRight_nonneg hD.le _)
    have hsum_F : Summable (fun m : ℕ ↦ ∫ t in Set.Ico (m : ℝ) (m + 1 : ℝ), F t) := by
      refine summable_of_sum_le (c := ∫ t : ℝ, F t)
        (fun m ↦ integral_nonneg fun t ↦ hF_nn t) (fun s ↦ ?_)
      have hdisj : (s : Set ℕ).PairwiseDisjoint (fun m : ℕ ↦ Set.Ico (m : ℝ) (m + 1 : ℝ)) := by
        intro i _ j _ hij; rw [Function.onFun, Set.disjoint_iff]; intro t ⟨hti, htj⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hij1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [hti.2, htj.1]
        · have hji1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [htj.2, hti.1]
      rw [← integral_biUnion_finset s (fun m _ ↦ measurableSet_Ico) hdisj
        (fun _ _ ↦ hnegLog_int.integrableOn)]
      exact setIntegral_le_integral hnegLog_int (.of_forall hF_nn)
    let M₀ : ℕ := max (Nat.ceil X₀) (max 3 (Nat.ceil (|y₀| + 1 + D)))
    have hlower : ∀ m : ℕ, M₀ ≤ m →
        (D / (16 * π)) * (θ (2 * m) / m) ≤
          (∫ t in Set.Ico (m : ℝ) (m + 1 : ℝ), F t) +
            (D / (8 * π)) * (Real.log (K * (m + 1)) / (m : ℝ) ^ 2) := fun m hm ↦ by
      have hm_X₀ : X₀ ≤ m :=
        (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_left _ _).trans hm)
      have hm_3 : 3 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
      have hm_yD : |y₀| + 1 + D ≤ m :=
        (Nat.le_ceil _).trans
          (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm))
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hm_3)
      let A : ℝ := (1 / 2 : ℝ) * θ (2 * m) * m - Real.log (K * (m + 1))
      have hae_on : ∀ᵐ t ∂(volume.restrict (Set.Ico (m : ℝ) (m + 1 : ℝ))),
          (D / (8 * π * (m : ℝ) ^ 2)) * A ≤ F t := by
        filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hae_ne] with t ht hgt
        have ht_nn : 0 ≤ t := by linarith [ht.1, hm_pos]
        have hgt_bd : ‖g t‖ ≤ K * t * Real.exp (-(1 / 2 : ℝ) * θ (3 * t / 2) * t) := by
          have h1 := hcontour (-t) (by rw [abs_neg, abs_of_nonneg ht_nn]; exact hm_X₀.trans ht.1)
          simpa [g, abs_neg, abs_of_nonneg ht_nn] using h1
        have hKt_pos : 0 < K * t := by
          have ht_pos : 0 < t := by linarith [ht.1, hm_pos]
          positivity
        have hlog_neg : (1 / 2 : ℝ) * θ (3 * t / 2) * t - Real.log (K * t) ≤ Real.negLog ‖g t‖ := by
          rw [Real.negLog_eq_max_neg_log]; refine le_trans ?_ (le_max_right _ _)
          have h1 := Real.log_le_log (norm_pos_iff.mpr hgt) hgt_bd
          rw [Real.log_mul hKt_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1; linarith
        have h3t2 : 3 * t / 2 ≤ 2 * (m : ℝ) := by
          have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm_3
          linarith [ht.2]
        have hθ_ge : θ (2 * m) ≤ θ (3 * t / 2) :=
          hθ.antitoneOn (Set.mem_Ici.mpr (by linarith [ht_nn]))
            (Set.mem_Ici.mpr (by positivity)) h3t2
        have hnegLog_A : A ≤ Real.negLog ‖g t‖ := by
          have hlog_le := Real.log_le_log hKt_pos (by gcongr; linarith [ht.2] : K * t ≤ K * (m + 1))
          have := mul_le_mul hθ_ge ht.1 hm_pos.le (hθ.nonneg _ (by linarith [ht_nn]))
          dsimp only [A]; linarith
        have hpk_ge : D / (8 * π * (m : ℝ) ^ 2) ≤ Real.poissonKernelRight D (t - y₀) := by
          rw [Real.poissonKernelRight_apply, div_le_div_iff₀ (by positivity) (by positivity)]
          have hty : |t - y₀| ≤ 2 * m := calc
            |t - y₀| ≤ |t| + |y₀| := abs_sub _ _
            _ = t + |y₀| := by rw [abs_of_nonneg ht_nn]
            _ ≤ m + 1 + |y₀| := by linarith [ht.2]
            _ ≤ 2 * m := by linarith
          have hty_sq : (t - y₀) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
            have := sq_le_sq' (abs_le.mp hty).1 (abs_le.mp hty).2; linarith
          have hD_sq : D ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
            have hDm : D ≤ 2 * m := by linarith [abs_nonneg y₀]
            nlinarith [hD]
          have hsum_sq : D ^ 2 + (t - y₀) ^ 2 ≤ 8 * (m : ℝ) ^ 2 := by linarith
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_sq Real.pi_pos.le)
            hD.le).trans_eq (by ring)
        have hpk_pos : 0 < D / (8 * π * (m : ℝ) ^ 2) := by positivity
        rcases le_or_gt 0 A with hA | hA
        · exact (mul_le_mul hpk_ge hnegLog_A hA (Real.poissonKernelRight_nonneg hD.le _)).trans_eq
            (mul_comm _ _)
        · exact (mul_nonpos_of_nonneg_of_nonpos hpk_pos.le hA.le).trans (hF_nn t)
      have hint_mono := setIntegral_mono_ae_restrict
        (integrableOn_const (by simp) :
          IntegrableOn (fun _ : ℝ ↦ (D / (8 * π * (m : ℝ) ^ 2)) * A)
            (Set.Ico (m : ℝ) (m + 1 : ℝ)) volume)
        hnegLog_int.integrableOn hae_on
      rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith),
        show (m : ℝ) + 1 - m = 1 by ring, one_smul] at hint_mono
      have hcalc : (D / (8 * π * (m : ℝ) ^ 2)) * A = (D / (16 * π)) * (θ (2 * m) / m) -
          (D / (8 * π)) * (Real.log (K * (m + 1)) / (m : ℝ) ^ 2) := by
        dsimp only [A]; field_simp [Real.pi_ne_zero, hm_pos.ne']; ring
      linarith
    have heven_tail : Summable (fun n : ℕ ↦ θ (2 * (n + M₀)) / (n + M₀ : ℕ)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (hθ.nonneg _ (by positivity))
        (Nat.cast_nonneg _)) (fun n ↦ ?_)
        (((hsum_F.comp_injective (add_left_injective M₀)).add
          (((summable_log_mul_add_div_sq hK1).mul_left (D / (8 * π))).comp_injective
            (add_left_injective M₀))).mul_left ((D / (16 * π))⁻¹))
      have hlow := hlower (n + M₀) (Nat.le_add_left M₀ n)
      rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]; simpa [Nat.cast_add] using hlow
    exact hθ.not_summable (summable_of_summable_even_div hθ.antitoneOn hθ.nonneg
      ((summable_nat_add_iff M₀).mp (by simpa [Nat.cast_add] using heven_tail)))
  have hH_above : ∀ z : ℂ, 1 < z.im → hMinus h₀ r₀ z = 0 := fun z hz ↦ by
    let w : ℂ := -I * z - 1
    have hw : 0 < w.re := by
      simp only [w, sub_re, mul_re, neg_re, I_re, neg_zero, zero_mul, neg_im, I_im, one_re]
      linarith
    have heq : I * (w + 1) = z := by
      dsimp only [w]
      calc I * (-I * z - 1 + 1) = -(I * I) * z := by ring
        _ = z := by rw [Complex.I_mul_I]; ring
    rw [← heq]; exact hG_zero w hw
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_conv : Convex ℝ U := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change 0 < (a • z₁ + b • z₂).im
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa [U] using hz₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hz₁) (mul_nonneg hb (le_of_lt hz₂))
  have hH_anal : AnalyticOnNhd ℂ (hMinus h₀ r₀) U :=
    (Complex.analyticOnNhd_iff_differentiableOn (isOpen_im_gt 0)).mpr
      (differentiableOn_hMinus hh₀ hr₀)
  have hev_zero : hMinus h₀ r₀ =ᶠ[𝓝 (2 * I)] 0 := by
    filter_upwards [(isOpen_im_gt 1).mem_nhds (by simp : (1 : ℝ) < (2 * I : ℂ).im)] with z hz
    exact hH_above z hz
  have hH_U : Set.EqOn (hMinus h₀ r₀) 0 U :=
    hH_anal.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conv.isPreconnected (by simp [U])
      hev_zero
  intro u
  have hlim_u : Tendsto (fun t : ℝ ↦ (u : ℂ) + (t : ℂ) * I) (𝓝[>] 0)
      (𝓝[{z : ℂ | 0 ≤ z.im}] (u : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        (u : ℂ) + (t : ℂ) * I).tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by simp [ht.le])
  exact tendsto_nhds_unique (((continuousOn_hMinus hh₀ hr₀) (u : ℂ) (by simp)).tendsto.comp hlim_u)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
      (hH_U (by simp [U, ht])).symm))

end HardyVanishing

/-! ### Section 5: Main Uniqueness Theorems -/

section MainTheorems

private lemma ingham_levinson_oneDim_of_continuous {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {h₀ : ℝ → ℂ} (hh₀ : Integrable h₀ volume) (hc₀ : Continuous h₀)
    (hvan : ∀ s ∈ Set.Ioo (-r₀) r₀, h₀ s = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 h₀ ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|)) :
    h₀ = 0 := by
  have hminus_zero : ∀ u : ℝ, hMinus h₀ r₀ u = 0 :=
    hMinus_eq_zero_of_decay hθ hh₀ hr₀ hvan hdec
  let h₀_rev : ℝ → ℂ := fun s ↦ h₀ (-s)
  have hvan_rev : ∀ s ∈ Set.Ioo (-r₀) r₀, h₀_rev s = 0 := fun s hs ↦
    hvan (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hdec_rev : ∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 h₀_rev ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|) := by
    obtain ⟨C, hC⟩ := hdec
    refine ⟨C, fun ξ ↦ ?_⟩
    have hfeq : 𝓕 h₀_rev ξ = 𝓕 h₀ (-ξ) := by
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun s ↦ ?_)
      simp only [h₀_rev, neg_neg, smul_eq_mul]; congr 2
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [hfeq]; simpa [abs_neg] using hC (-ξ)
  have hminus_rev_zero : ∀ u : ℝ, hMinus h₀_rev r₀ u = 0 :=
    hMinus_eq_zero_of_decay hθ hh₀.comp_neg hr₀ hvan_rev hdec_rev
  have hF_zero : 𝓕 h₀ = 0 := by
    ext u; rw [← hMinus_add_hPlus_eq_fourier hh₀ hr₀ hvan u, hminus_zero u,
      hPlus_eq_hMinus_neg]
    simpa [Complex.ofReal_neg] using hminus_rev_zero (-u)
  exact hc₀.eq_zero_of_fourier_eq_zero hh₀ hF_zero

/-- **One-dimensional Ingham--Levinson uniqueness theorem (`L¹` version).**
If `h ∈ L¹(ℝ; ℂ)` vanishes almost everywhere on an open interval `(-r, r)` (`r > 0`) and its
Fourier transform satisfies `‖𝓕 h ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|)` for an Ingham decay
profile `θ`, then `h =ᵐ[volume] 0`. -/
theorem ingham_levinson_oneDim {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {r : ℝ} (hr : 0 < r) {h : ℝ → ℂ} (hh : Integrable h volume)
    (hvan : ∀ᵐ s ∂volume, s ∈ Set.Ioo (-r) r → h s = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 h ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|)) :
    h =ᵐ[volume] 0 := by
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦ ContDiffBump.shrinking hr₀ n
  let hₙ : ℕ → ℝ → ℂ := fun n ↦ ((φ n).normed volume) ⋆[lsmul ℝ ℝ, volume] h
  have hₙ_zero : ∀ n : ℕ, hₙ n = 0 := fun n ↦ by
    have hhₙ : Integrable (hₙ n) volume :=
      (φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hh
    have hcₙ : Continuous (hₙ n) := (φ n).hasCompactSupport_normed.continuous_convolution_left
      (lsmul ℝ ℝ) (φ n).continuous_normed hh.locallyIntegrable
    have hvanₙ : ∀ s ∈ Set.Ioo (-r₀) r₀, hₙ n s = 0 := fun s hs ↦ by
      dsimp only [hₙ]; rw [convolution_def]; refine integral_eq_zero_of_ae ?_
      filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ)
        s).quasiMeasurePreserving.ae hvan] with t ht
      by_cases hmem : t ∈ Function.support ((φ n).normed volume)
      · rw [(φ n).support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
        have hrout : (φ n).rOut ≤ r₀ := by
          dsimp only [φ]; rw [ContDiffBump.rOut_shrinking]; exact div_le_self hr₀.le (by linarith)
        have hst : s - t ∈ Set.Ioo (-r) r := abs_lt.mp <| calc
          |s - t| ≤ |s| + |t| := abs_sub _ _
          _ < r₀ + r₀ := add_lt_add (abs_lt.mpr hs) (hmem.trans_le hrout)
          _ = r := add_halves r
        rw [lsmul_apply, ht hst, smul_zero]; rfl
      · rw [Function.notMem_support.mp hmem, lsmul_apply, zero_smul]; rfl
    have hdecₙ : ∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 (hₙ n) ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|) := by
      obtain ⟨C, hC⟩ := hdec; refine ⟨C, fun ξ ↦ ?_⟩
      let ψ : ℝ → ℂ := fun t ↦ ((φ n).normed volume t : ℂ)
      have hψ_int : Integrable ψ volume := (φ n).integrable_normed.ofReal
      have hconv_eq : hₙ n = ψ ⋆[mul ℂ ℂ, volume] h := by
        ext x; simp only [hₙ, convolution_def, lsmul_apply, mul_apply', ψ, Complex.real_smul]
      rw [hconv_eq, Real.fourier_mul_convolution_eq hψ_int hh ξ, norm_mul]
      have hψ_bd : ‖𝓕 ψ ξ‖ ≤ 1 := (Real.norm_fourier_le_integral_norm ψ ξ).trans_eq <| by
        have hnorm : (fun t : ℝ ↦ ‖ψ t‖) = (φ n).normed volume := by
          ext t; simp [ψ, Complex.norm_real, Real.norm_of_nonneg ((φ n).nonneg_normed t)]
        rw [hnorm, (φ n).integral_normed]
      exact (mul_le_mul_of_nonneg_right hψ_bd (norm_nonneg _)).trans (by rw [one_mul]; exact hC ξ)
    exact ingham_levinson_oneDim_of_continuous hθ hr₀ hhₙ hcₙ hvanₙ hdecₙ
  have hlim := TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top
    (ContDiffBump.tendsto_rOut_shrinking hr₀) (memLp_one_iff_integrable.mpr hh)
  have hconst : (fun n : ℕ ↦ eLpNorm (hₙ n - h) 1 volume) = fun _ ↦ eLpNorm h 1 volume := by
    ext n; rw [hₙ_zero n, zero_sub, eLpNorm_neg]
  rw [hconst] at hlim
  exact (eLpNorm_eq_zero_iff (f := h) one_ne_zero).mp
    (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **One-dimensional Ingham--Levinson uniqueness theorem (pointwise continuous version).**
If `h ∈ L¹(ℝ; ℂ)` is continuous, vanishes on `(-r, r)` (`r > 0`), and its Fourier transform
satisfies `‖𝓕 h ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|)` for an Ingham decay profile `θ`, then
`h s = 0` for every `s : ℝ`. -/
theorem ingham_levinson_oneDim_continuous {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {r : ℝ} (hr : 0 < r) {h : ℝ → ℂ} (hh : Integrable h volume) (hc : Continuous h)
    (hvan : ∀ s ∈ Set.Ioo (-r) r, h s = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 h ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|)) :
    ∀ s : ℝ, h s = 0 :=
  congrFun ((hc.ae_eq_iff_eq volume continuous_zero).mp
    (ingham_levinson_oneDim hθ hr hh (.of_forall hvan) hdec))

/-- **One-dimensional Ingham--Levinson uniqueness theorem (functional equality version).**
Under the hypotheses of `MeasureTheory.ingham_levinson_oneDim_continuous`, `h = 0`. -/
theorem ingham_levinson_oneDim_eq_zero {θ : ℝ → ℝ} (hθ : IsInghamDecayProfile θ)
    {r : ℝ} (hr : 0 < r) {h : ℝ → ℂ} (hh : Integrable h volume) (hc : Continuous h)
    (hvan : ∀ s ∈ Set.Ioo (-r) r, h s = 0)
    (hdec : ∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 h ξ‖ ≤ C * Real.exp (-θ |ξ| * |ξ|)) :
    h = 0 :=
  funext (ingham_levinson_oneDim_continuous hθ hr hh hc hvan hdec)

end MainTheorems

/-! ### Section 6: Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive Ingham profile witness:** `θ t = 1 / Real.log (Real.exp 1 + |t|)` is an Ingham
decay profile. -/
theorem isInghamDecayProfile_inv_log :
    IsInghamDecayProfile (fun t ↦ 1 / Real.log (Real.exp 1 + |t|)) := by
  let θ : ℝ → ℝ := fun t ↦ 1 / Real.log (Real.exp 1 + |t|)
  have hlog_ge : ∀ t : ℝ, 1 ≤ Real.log (Real.exp 1 + |t|) := fun t ↦ by
    nth_rw 1 [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (abs_nonneg t))
  have hanti : AntitoneOn θ (Set.Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [θ]; refine one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (hlog_ge x)) ?_
    refine Real.log_le_log (by positivity) ?_; rw [abs_of_nonneg hx, abs_of_nonneg hy]; linarith
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ θ t := fun t _ ↦
    one_div_nonneg.mpr (le_trans zero_le_one (hlog_ge t))
  have hlim : Tendsto θ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
      (tendsto_const_nhds.add_atTop (tendsto_abs_atTop_atTop.comp tendsto_id)))
  have hnot_sum : ¬ Summable (fun m : ℕ ↦ θ m / m) := by
    have hf_nn : ∀ m : ℕ, 0 ≤ θ m / m := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | _ <;>
        [simp; exact div_nonneg (hnn m (by positivity)) (by positivity)]
    have hf_mono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → θ n / n ≤ θ m / m := fun m n hm hmn ↦
      div_le_div₀ (hnn m (Nat.cast_nonneg m))
        (hanti (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn))
        (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)
    rw [← summable_condensed_iff_of_nonneg hf_nn hf_mono]
    intro hcond
    have hpow_eq : ∀ k : ℕ, (2 : ℝ) ^ k * (θ ((2 ^ k : ℕ) : ℝ) / (2 ^ k : ℕ)) =
        θ ((2 ^ k : ℕ) : ℝ) := fun k ↦ by
      have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero; push_cast; field_simp [h2k]
    have hcmp : ∀ k : ℕ, (1 : ℝ) / (k + 2 : ℕ) ≤ θ ((2 ^ k : ℕ) : ℝ) := fun k ↦ by
      dsimp only [θ]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hle_exp : Real.exp 1 + |((2 ^ k : ℕ) : ℝ)| ≤ Real.exp ((k + 2 : ℕ) : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat]
        have h1 : Real.exp 1 ≤ Real.exp ((k + 1 : ℕ) : ℝ) :=
          Real.exp_le_exp.mpr (by push_cast; linarith)
        have h2 : (2 : ℝ) ^ k ≤ Real.exp ((k + 1 : ℕ) : ℝ) := calc
          (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two h2e k
          _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ Real.exp ((k + 1 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by push_cast; linarith)
        calc Real.exp 1 + (2 : ℝ) ^ k ≤ 2 * Real.exp ((k + 1 : ℕ) : ℝ) := by linarith
          _ ≤ Real.exp 1 * Real.exp ((k + 1 : ℕ) : ℝ) := by gcongr
          _ = Real.exp ((k + 2 : ℕ) : ℝ) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one (hlog_ge _))
        ((Real.log_le_log (by positivity) hle_exp).trans_eq (Real.log_exp _))
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ (hcmp k).trans_eq (hpow_eq k).symm) hcond))
  exact ⟨hanti, hnn, hlim, hnot_sum⟩

/-- **Negative sharpness witness for the decay profile condition:**
`t ↦ (1 + |t|) ^ (-(1 / 2 : ℝ))` fails `IsInghamDecayProfile` because `∑ m^{-3/2} < ∞`. -/
theorem not_isInghamDecayProfile_rpow_neg_half :
    ¬ IsInghamDecayProfile (fun t : ℝ ↦ (1 + |t|) ^ (-(1 / 2 : ℝ))) := by
  intro hθ
  have hdom : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  refine hθ.not_summable (Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_) hdom)
  · rcases eq_or_ne m 0 with rfl | _ <;> [simp; positivity]
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have h1m : (m : ℝ) ≤ 1 + |(m : ℝ)| := by rw [abs_of_nonneg hm_pos.le]; linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos hm_pos h1m (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      calc (1 + |(m : ℝ)|) ^ (-(1 / 2 : ℝ)) / m
          ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) / m := div_le_div_of_nonneg_right hrpow hm_pos.le
        _ = ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [Real.rpow_neg hm_pos.le, div_eq_mul_inv, ← mul_inv,
              show (m : ℝ) ^ (1 / 2 : ℝ) * m = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 : ℝ) by
                rw [Real.rpow_one],
              ← Real.rpow_add hm_pos]
            norm_num

/-- **Counterexample below the quasi-analytic threshold:** there exists a nontrivial continuous
integrable function `h : ℝ → ℂ` vanishing on `(-1, 1)` whose Fourier transform decays as
`O((1 + |ξ|)⁻²)`. -/
theorem exists_ne_zero_vanishing_interval_inv_sq_decay :
    ∃ h : ℝ → ℂ, Integrable h volume ∧ Continuous h ∧
      (∀ s ∈ Set.Ioo (-1 : ℝ) 1, h s = 0) ∧
      (∃ s : ℝ, h s ≠ 0) ∧
      (∃ C : ℝ, ∀ ξ : ℝ, ‖𝓕 h ξ‖ ≤ C / (1 + |ξ|) ^ 2) := by
  let φ : ContDiffBump (2 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let h : ℝ → ℂ := fun s ↦ (φ s : ℂ)
  have hc : Continuous h := Complex.continuous_ofReal.comp φ.continuous
  have hsupp : HasCompactSupport h := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hh : Integrable h volume := hc.integrable_of_hasCompactSupport hsupp
  have hvan : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, h s = 0 := fun s hs ↦ by
    have hdist : φ.rOut ≤ dist s 2 := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; dsimp only [φ]; linarith [hs.2]
    dsimp only [h]; rw [φ.zero_of_le_dist hdist, Complex.ofReal_zero]
  have hne : ∃ s : ℝ, h s ≠ 0 := ⟨2, by
    dsimp only [h]
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))]
    simp⟩
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := Complex.ofRealCLM.contDiff.comp φ.contDiff
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hcd hsupp 2
  refine ⟨h, hh, hc, hvan, hne, C, fun ξ ↦ ?_⟩
  rw [le_div_iff₀' (by positivity)]; simpa [Real.norm_eq_abs] using hC ξ

end Witnesses

end MeasureTheory

