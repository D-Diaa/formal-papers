module

public import PaperLib.Analysis.Fourier.PaleyWienerSampling

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Paley–Wiener Interval Concentration

For bandwidth $B \in \mathbb{R}$ and window length $s \in \mathbb{R}$, the *Paley–Wiener
interval concentration* $\lambda_B(s)$ (`MeasureTheory.Lp.paleyWienerConcentration B s`) is
\[
  \lambda_B(s) \coloneqq \sup_{\substack{f \in \mathrm{PW}^2_B \\ \|f\|_{L^2} = 1}}
    \int_{-s/2}^{s/2} |f(x)|^2\,\mathrm{d}x.
\]
Building on `PaperLib.Analysis.Fourier.PaleyWienerSampling`, this module establishes the
foundational analytic properties of $\lambda_B(s)$ under standard Lean axioms:

1. **Definition, nonemptiness, and boundary evaluations**: nonemptiness of the unit sphere in
   $\mathrm{PW}^2_B$ for $B > 0$, upper bound $1$, boundary vanishing for $s \le 0$ or $B \le 0$,
   and $0 \le \lambda_B(s) \le 1$.
2. **Homogeneous concentration, translation, dilation scaling, and monotonicity**: homogeneous
   bound on $[-s/2, s/2]$ and on arbitrary contiguous intervals $[a, b]$, dilation identity
   $\lambda_B(s) = \lambda_{1/2}(2Bs)$ for $B > 0$, and monotonicity in both $B$ and $s$.
3. **Lipschitz regularity, fundamental theorem of calculus, and limit at $+\infty$**: pointwise
   bound $|f(x)|^2 \le 2B \|f\|_{L^2}^2$, the linear bound $\lambda_B(s) \le 2Bs$, global
   $(2B)$-Lipschitz continuity (`1`-Lipschitz at $B = 1/2$), almost-everywhere differentiability,
   derivative bounds $0 \le \lambda_B'(s) \le 2B$, $\int_0^s \lambda_B'(x)\,\mathrm{d}x =
   \lambda_B(s)$, $\lim_{s \to \infty} \lambda_B(s) = 1$, and $\int_0^\infty \lambda_B'(x)\,
   \mathrm{d}x = 1$.
4. **Strict inequality $\lambda_B(s) < 1$ and sharpness witness**: Montel normal-family compactness
   on entire extensions (`TauCeti.montel`), Fatou's lemma, and analytic continuation show
   $\lambda_B(s) < 1$ for all $B, s \in \mathbb{R}$; normalized interval indicators give
   unit-norm $L^2$ witnesses outside $\mathrm{PW}^2_B$ with strictly greater concentration.

## Main declarations

* `MeasureTheory.Lp.paleyWienerConcentration`, `MeasureTheory.Lp.paleyWienerConcentration_def`
* `MeasureTheory.Lp.nonempty_isPaleyWiener_norm_eq_one`,
  `MeasureTheory.Lp.bddAbove_paleyWienerConcentration_image`,
  `MeasureTheory.Lp.paleyWienerConcentration_of_nonpos_right`,
  `MeasureTheory.Lp.paleyWienerConcentration_zero_right`,
  `MeasureTheory.Lp.paleyWienerConcentration_of_nonpos_left`,
  `MeasureTheory.Lp.paleyWienerConcentration_zero_left`,
  `MeasureTheory.Lp.paleyWienerConcentration_nonneg`,
  `MeasureTheory.Lp.paleyWienerConcentration_le_one`,
  `MeasureTheory.Lp.exists_paleyWiener_integral_gt`
* `MeasureTheory.Lp.integral_norm_sq_Icc_le_paleyWienerConcentration`,
  `MeasureTheory.Lp.integral_norm_sq_Icc_le_paleyWienerConcentration_of_norm_eq_one`,
  `MeasureTheory.Lp.integral_norm_sq_Icc_arbitrary_le_paleyWienerConcentration`,
  `MeasureTheory.Lp.sSup_integral_norm_sq_Icc_eq_paleyWienerConcentration`,
  `MeasureTheory.Lp.paleyWienerConcentration_eq_half_mul`,
  `MeasureTheory.Lp.paleyWienerConcentration_mono_left`,
  `MeasureTheory.Lp.paleyWienerConcentration_mono_right`
* `MeasureTheory.Lp.IsPaleyWiener.ae_norm_sq_le`,
  `MeasureTheory.Lp.paleyWienerConcentration_le_two_mul_mul`,
  `MeasureTheory.Lp.lipschitzWith_paleyWienerConcentration`,
  `MeasureTheory.Lp.lipschitzWith_one_paleyWienerConcentration_half`,
  `MeasureTheory.Lp.ae_differentiableAt_paleyWienerConcentration`,
  `MeasureTheory.Lp.deriv_paleyWienerConcentration_nonneg`,
  `MeasureTheory.Lp.deriv_paleyWienerConcentration_le`,
  `MeasureTheory.Lp.deriv_paleyWienerConcentration_half_le`,
  `MeasureTheory.Lp.deriv_paleyWienerConcentration_eq_two_mul_mul`,
  `MeasureTheory.Lp.integral_deriv_paleyWienerConcentration_Ioc`,
  `MeasureTheory.Lp.tendsto_paleyWienerConcentration_atTop`,
  `MeasureTheory.Lp.integrableOn_deriv_paleyWienerConcentration_Ioi`,
  `MeasureTheory.Lp.integral_deriv_paleyWienerConcentration_Ioi`
* `MeasureTheory.Lp.paleyWienerConcentration_lt_one`,
  `MeasureTheory.Lp.paleyWienerConcentration_pos`,
  `MeasureTheory.Lp.paleyWienerConcentration_pos_iff`,
  `MeasureTheory.Lp.exists_norm_eq_one_not_isPaleyWiener_integral_gt`
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory.Lp

section Helpers

private lemma integrable_norm_sq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume :=
  (Lp.memLp f).norm.integrable_sq

private lemma setIntegral_norm_sq_le (f : Lp ℂ 2 (volume : Measure ℝ)) (S : Set ℝ) :
    ∫ x in S, ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq f]
  exact setIntegral_le_integral (integrable_norm_sq f) (.of_forall fun _ ↦ sq_nonneg _)

private lemma integral_norm_sq_Icc_eq_translate (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x in Set.Icc a b, ‖f x‖ ^ 2 =
      ∫ y in Set.Icc (-(b - a) / 2) ((b - a) / 2),
        ‖Gabor.translateLp (-((a + b) / 2)) f y‖ ^ 2 := by
  set c : ℝ := (a + b) / 2
  set s : ℝ := b - a
  have hpre : (fun y : ℝ ↦ y + c) ⁻¹' Set.Icc a b = Set.Icc (-s / 2) (s / 2) := by
    ext y
    simp only [mem_preimage, mem_Icc, c, s]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun y : ℝ ↦ y + c) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume c
  have h1 : ∫ x in Set.Icc a b, ‖f x‖ ^ 2 =
      ∫ y in Set.Icc (-s / 2) (s / 2), ‖f (y + c)‖ ^ 2 := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight c)
      (fun x : ℝ ↦ ‖f x‖ ^ 2)]
  rw [h1]
  refine setIntegral_congr_ae measurableSet_Icc ?_
  filter_upwards [Gabor.coeFn_translateLp (-c) f] with y hy _
  simp only [Gabor.translateFun_apply, sub_neg_eq_add] at hy
  rw [hy]

private lemma integral_norm_sq_Icc_eq_dilate {c : ℝ} (hc : 0 < c) (s : ℝ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x in Set.Icc (-s / 2) (s / 2), ‖Lp.dilateLinearIsometryEquiv ℝ ℂ c hc.ne' g x‖ ^ 2 =
      ∫ y in Set.Icc (-(c * s) / 2) ((c * s) / 2), ‖g y‖ ^ 2 := by
  have hcoe : ∫ x in Set.Icc (-s / 2) (s / 2),
      ‖Lp.dilateLinearIsometryEquiv ℝ ℂ c hc.ne' g x‖ ^ 2 =
      ∫ x in Set.Icc (-s / 2) (s / 2), c * ‖g (c * x)‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv c hc.ne' g] with x hx _
    simp only [Module.finrank_self, Nat.cast_one, smul_eq_mul, Complex.real_smul] at hx
    rw [hx, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg c) _), abs_of_pos hc, mul_pow,
      ← Real.rpow_natCast (c ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hc.le]
    norm_num
  have hsmul : c • Set.Icc (-s / 2) (s / 2) = Set.Icc (-(c * s) / 2) ((c * s) / 2) := by
    ext y
    simp only [mem_smul_set, smul_eq_mul, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      constructor <;> nlinarith
    · intro ⟨hy1, hy2⟩
      refine ⟨c⁻¹ * y, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hc.ne' y⟩
      · have : -s / 2 * c ≤ y := by linarith
        calc -s / 2 = c⁻¹ * (-s / 2 * c) := by field_simp [hc.ne']
          _ ≤ c⁻¹ * y := by gcongr
      · have : y ≤ s / 2 * c := by linarith
        calc c⁻¹ * y ≤ c⁻¹ * (s / 2 * c) := by gcongr
          _ = s / 2 := by field_simp [hc.ne']
  rw [hcoe, integral_const_mul]
  have hcomp := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
    (fun y : ℝ ↦ ‖g y‖ ^ 2) (Set.Icc (-s / 2) (s / 2)) hc
  simp only [smul_eq_mul, Module.finrank_self, pow_one] at hcomp
  rw [hcomp, hsmul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma eq_zero_of_differentiable_of_lintegral_norm_sq_eq_zero_open {G : ℂ → ℂ}
    (hG : Differentiable ℂ G) {U : Set ℝ} (hU : IsOpen U) (hUne : U.Nonempty)
    (hzero : ∫⁻ x in U, ENNReal.ofReal (‖G (x : ℂ)‖ ^ 2) = 0) :
    ∀ z : ℂ, G z = 0 := by
  have hcont : Continuous fun x : ℝ ↦ G (x : ℂ) := hG.continuous.comp Complex.continuous_ofReal
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal (‖G (x : ℂ)‖ ^ 2) :=
    (ENNReal.continuous_ofReal.comp (hcont.norm.pow 2)).measurable
  have hae : ∀ᵐ x ∂volume, x ∈ U → G (x : ℂ) = 0 := by
    have h1 := (lintegral_eq_zero_iff hmeas).mp hzero
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet] at h1
    filter_upwards [h1] with x hx hxU
    have hx0 : ‖G (x : ℂ)‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp (hx hxU)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hx0 (sq_nonneg _)))
  have hpt : ∀ x ∈ U, G (x : ℂ) = 0 := by
    intro x hx
    by_contra hne
    let V : Set ℝ := U ∩ (fun y : ℝ ↦ G (y : ℂ)) ⁻¹' {(0 : ℂ)}ᶜ
    have hV_open : IsOpen V := hU.inter (isOpen_compl_singleton.preimage hcont)
    have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx, hne⟩
    have hV_null : volume V = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
      exact fun h ↦ hy.2 (h hy.1)
    exact hV_pos.ne' hV_null
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hfreq : ∃ᶠ z in nhdsWithin (x₀ : ℂ) {(x₀ : ℂ)}ᶜ, G z = 0 := by
    rw [Filter.frequently_iff]
    intro W hW
    rw [mem_nhdsWithin] at hW
    obtain ⟨S, hS_open, hx₀S, hSW⟩ := hW
    obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hS_open (x₀ : ℂ) hx₀S
    set t : ℝ := min (r / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (half_pos hδ)
    have hx_mem_U : x₀ + t ∈ U := hδU (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    have hx_mem_S : ((x₀ + t : ℝ) : ℂ) ∈ S := hrS (by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, add_sub_cancel_left,
        Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr))
    have hx_ne : ((x₀ + t : ℝ) : ℂ) ∈ ({(x₀ : ℂ)}ᶜ : Set ℂ) := by
      rw [mem_compl_singleton_iff, ne_eq, Complex.ofReal_inj]
      linarith
    exact ⟨((x₀ + t : ℝ) : ℂ), hSW ⟨hx_mem_S, hx_ne⟩, hpt _ hx_mem_U⟩
  have hG_ana : AnalyticOnNhd ℂ G Set.univ := hG.differentiableOn.analyticOnNhd isOpen_univ
  intro z
  exact hG_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
    hfreq (mem_univ z)

end Helpers

/-! ### 1. Definition, Nonemptiness, and Boundary Bounds -/

/-- The Paley–Wiener interval concentration `λ_B(s)`: the supremum of `∫ x in [-s/2, s/2], ‖f x‖²`
over all unit-norm `f ∈ PW²_B`. -/
def paleyWienerConcentration (B s : ℝ) : ℝ :=
  sSup ((fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2) ''
    {f | IsPaleyWiener B f ∧ ‖f‖ = 1})

theorem paleyWienerConcentration_def (B s : ℝ) :
    paleyWienerConcentration B s =
      sSup ((fun f : Lp ℂ 2 (volume : Measure ℝ) ↦
          ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2) ''
        {f | IsPaleyWiener B f ∧ ‖f‖ = 1}) := by
  unfold paleyWienerConcentration; rfl

/-- Any element of `PW²_B` with nonpositive bandwidth `B ≤ 0` is zero in `L²(ℝ, ℂ)`. -/
theorem IsPaleyWiener.eq_zero_of_nonpos {B : ℝ} (hB : B ≤ 0)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) : f = 0 := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  rw [map_zero]
  refine Lp.ext ?_
  have hae_ne : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  rw [isPaleyWiener_iff] at hf
  filter_upwards [hf, hae_ne, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ hne h0
  have hlt : B < |ξ| := lt_of_le_of_lt hB (abs_pos.mpr hne)
  exact (hξ hlt).trans h0.symm

/-- For nonpositive bandwidth `B ≤ 0`, the unit sphere in `PW²_B` is empty. -/
theorem empty_isPaleyWiener_norm_eq_one_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    {f : Lp ℂ 2 (volume : Measure ℝ) | IsPaleyWiener B f ∧ ‖f‖ = 1} = ∅ := by
  ext f
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hf hnorm
  have hf0 : f = 0 := hf.eq_zero_of_nonpos hB
  rw [hf0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- For positive bandwidth `0 < B`, the unit sphere in `PW²_B` is nonempty. -/
theorem nonempty_isPaleyWiener_norm_eq_one {B : ℝ} (hB : 0 < B) :
    {f : Lp ℂ 2 (volume : Measure ℝ) | IsPaleyWiener B f ∧ ‖f‖ = 1}.Nonempty := by
  obtain ⟨f₀, hf₀_ne, hf₀_pw⟩ := exists_nonzero_lp_isPaleyWiener hB
  have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
  refine ⟨((‖f₀‖⁻¹ : ℝ) : ℂ) • f₀, hf₀_pw.smul _, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le),
    inv_mul_cancel₀ hf₀_pos.ne']

/-- The concentration image over unit-norm functions in `PW²_B` is bounded above by `1`. -/
theorem bddAbove_paleyWienerConcentration_image (B s : ℝ) :
    BddAbove ((fun f : Lp ℂ 2 (volume : Measure ℝ) ↦
        ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2) ''
      {f | IsPaleyWiener B f ∧ ‖f‖ = 1}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, ⟨-, hfn⟩, rfl⟩
  calc ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2
      ≤ ‖f‖ ^ 2 := setIntegral_norm_sq_le f _
    _ = 1 := by rw [hfn, one_pow]

/-- When `s ≤ 0`, `paleyWienerConcentration B s = 0`. -/
theorem paleyWienerConcentration_of_nonpos_right (B : ℝ) {s : ℝ} (hs : s ≤ 0) :
    paleyWienerConcentration B s = 0 := by
  rw [paleyWienerConcentration_def]
  have hvol : volume (Set.Icc (-s / 2) (s / 2)) = 0 := by
    rw [Real.volume_Icc]
    have hle : s / 2 - -s / 2 ≤ 0 := by linarith
    simp [hle]
  have hconst : ∀ y ∈ (fun f : Lp ℂ 2 (volume : Measure ℝ) ↦
      ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2) ''
      {f | IsPaleyWiener B f ∧ ‖f‖ = 1}, y = 0 := by
    rintro _ ⟨f, -, rfl⟩
    simp [Measure.restrict_eq_zero.mpr hvol]
  exact le_antisymm (Real.sSup_le (fun y hy ↦ (hconst y hy).le) le_rfl)
    (Real.sSup_nonneg fun y hy ↦ (hconst y hy).ge)

@[simp]
theorem paleyWienerConcentration_zero_right (B : ℝ) :
    paleyWienerConcentration B 0 = 0 :=
  paleyWienerConcentration_of_nonpos_right B le_rfl

/-- When `B ≤ 0`, `paleyWienerConcentration B s = 0`. -/
theorem paleyWienerConcentration_of_nonpos_left {B : ℝ} (hB : B ≤ 0) (s : ℝ) :
    paleyWienerConcentration B s = 0 := by
  rw [paleyWienerConcentration_def, empty_isPaleyWiener_norm_eq_one_of_nonpos hB, image_empty,
    Real.sSup_empty]

@[simp]
theorem paleyWienerConcentration_zero_left (s : ℝ) :
    paleyWienerConcentration 0 s = 0 :=
  paleyWienerConcentration_of_nonpos_left le_rfl s

/-- `paleyWienerConcentration B s` is always nonnegative. -/
theorem paleyWienerConcentration_nonneg (B s : ℝ) :
    0 ≤ paleyWienerConcentration B s := by
  rw [paleyWienerConcentration_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨f, -, rfl⟩
  exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _

/-- `paleyWienerConcentration B s` is always at most `1`. -/
theorem paleyWienerConcentration_le_one (B s : ℝ) :
    paleyWienerConcentration B s ≤ 1 := by
  rw [paleyWienerConcentration_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨f, ⟨-, hfn⟩, rfl⟩
  calc ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2
      ≤ ‖f‖ ^ 2 := setIntegral_norm_sq_le f _
    _ = 1 := by rw [hfn, one_pow]

/-- Supremum approximation: for `0 < B` and any `r < λ_B(s)`, there exists a unit-norm
`f ∈ PW²_B` whose energy on `[-s/2, s/2]` strictly exceeds `r`. -/
theorem exists_paleyWiener_integral_gt {B : ℝ} (hB : 0 < B) (s : ℝ) {r : ℝ}
    (hr : r < paleyWienerConcentration B s) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      IsPaleyWiener B f ∧ ‖f‖ = 1 ∧ r < ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 := by
  obtain ⟨f₀, hf₀⟩ := nonempty_isPaleyWiener_norm_eq_one hB
  have hne : ((fun f : Lp ℂ 2 (volume : Measure ℝ) ↦
      ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2) ''
      {f | IsPaleyWiener B f ∧ ‖f‖ = 1}).Nonempty := ⟨_, ⟨f₀, hf₀, rfl⟩⟩
  rw [paleyWienerConcentration_def] at hr
  obtain ⟨_, ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hr
  exact ⟨f, hf_pw, hf_norm, hlt⟩

/-! ### 2. Homogeneous Bound, Arbitrary Intervals, Dilation Scaling, and Monotonicity -/

/-- Homogeneous interval concentration inequality on `[-s/2, s/2]` for all `f ∈ PW²_B`. -/
theorem integral_norm_sq_Icc_le_paleyWienerConcentration {B : ℝ} (s : ℝ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) :
    ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 ≤ paleyWienerConcentration B s * ‖f‖ ^ 2 := by
  by_cases hf0 : f = 0
  · subst hf0
    have h0 : ∫ x in Set.Icc (-s / 2) (s / 2), ‖(0 : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx _
      rw [hx]
      simp
    rw [h0, norm_zero, sq, mul_zero, mul_zero]
  · have hfn_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    set g : Lp ℂ 2 (volume : Measure ℝ) := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hg_pw : IsPaleyWiener B g := hf.smul _
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le),
        inv_mul_cancel₀ hfn_pos.ne']
    have hg_int : ∫ x in Set.Icc (-s / 2) (s / 2), ‖g x‖ ^ 2 ≤ paleyWienerConcentration B s := by
      rw [paleyWienerConcentration_def]
      exact le_csSup (bddAbove_paleyWienerConcentration_image B s) ⟨g, ⟨hg_pw, hg_norm⟩, rfl⟩
    have hscale : ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 =
        ‖f‖ ^ 2 * ∫ x in Set.Icc (-s / 2) (s / 2), ‖g x‖ ^ 2 := by
      have hfg : f = (‖f‖ : ℂ) • g := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hfn_pos.ne', Complex.ofReal_one,
          one_smul]
      nth_rw 1 [hfg]
      have hcoe : ∫ x in Set.Icc (-s / 2) (s / 2), ‖((‖f‖ : ℂ) • g) x‖ ^ 2 =
          ∫ x in Set.Icc (-s / 2) (s / 2), ‖f‖ ^ 2 * ‖g x‖ ^ 2 := by
        refine setIntegral_congr_ae measurableSet_Icc ?_
        filter_upwards [Lp.coeFn_smul (‖f‖ : ℂ) g] with x hx _
        rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hfn_pos.le, mul_pow]
      rw [hcoe, integral_const_mul]
    rw [hscale, mul_comm (paleyWienerConcentration B s)]
    exact mul_le_mul_of_nonneg_left hg_int (sq_nonneg _)

/-- Unit-norm specialization of `integral_norm_sq_Icc_le_paleyWienerConcentration`. -/
theorem integral_norm_sq_Icc_le_paleyWienerConcentration_of_norm_eq_one {B : ℝ} (s : ℝ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) (hfn : ‖f‖ = 1) :
    ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 ≤ paleyWienerConcentration B s := by
  simpa [hfn] using integral_norm_sq_Icc_le_paleyWienerConcentration s hf

/-- Concentration inequality on an arbitrary interval `[a, b]` by translation invariance of `PW²_B`.
-/
theorem integral_norm_sq_Icc_arbitrary_le_paleyWienerConcentration {B : ℝ} (a b : ℝ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) :
    ∫ x in Set.Icc a b, ‖f x‖ ^ 2 ≤ paleyWienerConcentration B (b - a) * ‖f‖ ^ 2 := by
  rw [integral_norm_sq_Icc_eq_translate a b f]
  have htr : IsPaleyWiener B (Gabor.translateLp (-((a + b) / 2)) f) := hf.translate _
  have hle := integral_norm_sq_Icc_le_paleyWienerConcentration (b - a) htr
  simpa only [LinearIsometryEquiv.norm_map] using hle

/-- Translation invariance of the concentration supremum over any contiguous interval `[a, b]`. -/
theorem sSup_integral_norm_sq_Icc_eq_paleyWienerConcentration (B a b : ℝ) :
    sSup ((fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ ∫ x in Set.Icc a b, ‖f x‖ ^ 2) ''
        {f | IsPaleyWiener B f ∧ ‖f‖ = 1}) =
      paleyWienerConcentration B (b - a) := by
  rw [paleyWienerConcentration_def]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
    refine ⟨Gabor.translateLp (-((a + b) / 2)) f, ⟨hf_pw.translate _, ?_⟩, ?_⟩
    · simpa only [LinearIsometryEquiv.norm_map] using hf_norm
    · exact (integral_norm_sq_Icc_eq_translate a b f).symm
  · rintro ⟨g, ⟨hg_pw, hg_norm⟩, rfl⟩
    set c : ℝ := (a + b) / 2
    refine ⟨Gabor.translateLp c g, ⟨hg_pw.translate c, ?_⟩, ?_⟩
    · simpa only [LinearIsometryEquiv.norm_map] using hg_norm
    · rw [integral_norm_sq_Icc_eq_translate a b (Gabor.translateLp c g), ← Gabor.translateLp_add,
        neg_add_cancel, Gabor.translateLp_zero]

/-- General dilation invariance: for `0 < c`, `λ_{c B}(s) = λ_B(c s)`. -/
theorem paleyWienerConcentration_dilate (B : ℝ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    paleyWienerConcentration (c * B) s = paleyWienerConcentration B (c * s) := by
  rw [paleyWienerConcentration_def, paleyWienerConcentration_def]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
    let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc.ne'
    refine ⟨D.symm f, ⟨?_, ?_⟩, ?_⟩
    · rw [Lp.dilateLinearIsometryEquiv_symm]
      have hdil := hf_pw.dilate (inv_ne_zero hc.ne')
      rwa [abs_inv, abs_of_pos hc, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hdil
    · simpa only [LinearIsometryEquiv.norm_map] using hf_norm
    · have h := (integral_norm_sq_Icc_eq_dilate hc s (D.symm f)).symm
      rwa [D.apply_symm_apply] at h
  · rintro ⟨g, ⟨hg_pw, hg_norm⟩, rfl⟩
    let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc.ne'
    refine ⟨D g, ⟨?_, ?_⟩, integral_norm_sq_Icc_eq_dilate hc s g⟩
    · have hdil := hg_pw.dilate hc.ne'
      rwa [abs_of_pos hc] at hdil
    · simpa only [LinearIsometryEquiv.norm_map] using hg_norm

/-- Reduction of arbitrary positive bandwidth `B > 0` to `B = 1 / 2`:
`λ_B(s) = λ_{1/2}(2 B s)`. -/
theorem paleyWienerConcentration_eq_half_mul {B : ℝ} (hB : 0 < B) (s : ℝ) :
    paleyWienerConcentration B s = paleyWienerConcentration (1 / 2) (2 * B * s) := by
  have h2B : 0 < 2 * B := by linarith
  have h := paleyWienerConcentration_dilate (1 / 2) h2B s
  rwa [show 2 * B * (1 / 2 : ℝ) = B by ring] at h

/-- `paleyWienerConcentration` is monotone in the bandwidth `B`. -/
theorem paleyWienerConcentration_mono_left {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) (s : ℝ) :
    paleyWienerConcentration B₁ s ≤ paleyWienerConcentration B₂ s := by
  by_cases hB₁ : B₁ ≤ 0
  · rw [paleyWienerConcentration_of_nonpos_left hB₁]
    exact paleyWienerConcentration_nonneg B₂ s
  · push Not at hB₁
    rw [paleyWienerConcentration_def, paleyWienerConcentration_def]
    refine csSup_le_csSup (bddAbove_paleyWienerConcentration_image B₂ s) ?_ ?_
    · obtain ⟨f, hf⟩ := nonempty_isPaleyWiener_norm_eq_one hB₁
      exact ⟨_, ⟨f, hf, rfl⟩⟩
    · rintro _ ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
      exact ⟨f, ⟨hf_pw.mono hB, hf_norm⟩, rfl⟩

/-- `paleyWienerConcentration B` is monotone in the window length `s`. -/
theorem paleyWienerConcentration_mono_right (B : ℝ) :
    Monotone (paleyWienerConcentration B) := by
  intro s t hst
  by_cases hB : B ≤ 0
  · simp [paleyWienerConcentration_of_nonpos_left hB]
  · push Not at hB
    rw [paleyWienerConcentration_def, paleyWienerConcentration_def]
    refine csSup_le ?_ ?_
    · obtain ⟨f, hf⟩ := nonempty_isPaleyWiener_norm_eq_one hB
      exact ⟨_, ⟨f, hf, rfl⟩⟩
    · rintro _ ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
      have hsub : Set.Icc (-s / 2) (s / 2) ⊆ Set.Icc (-t / 2) (t / 2) := by
        intro x ⟨hx1, hx2⟩
        exact ⟨by linarith, by linarith⟩
      have hle : ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 ≤
          ∫ x in Set.Icc (-t / 2) (t / 2), ‖f x‖ ^ 2 :=
        setIntegral_mono_set ((integrable_norm_sq f).integrableOn)
          (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
      exact hle.trans (le_csSup (bddAbove_paleyWienerConcentration_image B t)
        ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩)

/-! ### 3. Pointwise Bound, Lipschitz Regularity, FTC, and Limit at `+∞` -/

/-- Pointwise bound for `f ∈ PW²_B` (`0 ≤ B`): `‖f x‖ ^ 2 ≤ 2 * B * ‖f‖ ^ 2` almost everywhere. -/
theorem IsPaleyWiener.ae_norm_sq_le {B : ℝ} (hB : 0 ≤ B)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : IsPaleyWiener B f) :
    ∀ᵐ x ∂volume, ‖f x‖ ^ 2 ≤ 2 * B * ‖f‖ ^ 2 := by
  filter_upwards [hf.coeFn_ae_eq_paleyWienerExt] with x hx
  have hbd := Lp.norm_paleyWienerExt_le hB f (x : ℂ)
  simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at hbd
  rw [hx]
  calc ‖Lp.paleyWienerExt B f (x : ℂ)‖ ^ 2
      ≤ (Real.sqrt (2 * B) * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
    _ = 2 * B * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- Linear upper bound `λ_B(s) ≤ 2 B s` for `0 ≤ B` and `0 ≤ s`. -/
theorem paleyWienerConcentration_le_two_mul_mul {B : ℝ} (hB : 0 ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    paleyWienerConcentration B s ≤ 2 * B * s := by
  rw [paleyWienerConcentration_def]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
  have hbd : ∀ᵐ x ∂(volume.restrict (Set.Icc (-s / 2) (s / 2))), ‖f x‖ ^ 2 ≤ 2 * B := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hf_pw.ae_norm_sq_le hB] with x hx
    simpa [hf_norm] using hx
  have hle : ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 ≤
      ∫ _ in Set.Icc (-s / 2) (s / 2), (2 * B : ℝ) :=
    integral_mono_ae ((integrable_norm_sq f).integrableOn)
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) hbd
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- Global `(2B)`-Lipschitz continuity of `s ↦ λ_B(s)` for `0 ≤ B`. -/
theorem lipschitzWith_paleyWienerConcentration {B : ℝ} (hB : 0 ≤ B) :
    LipschitzWith (Real.toNNReal (2 * B)) (paleyWienerConcentration B) := by
  rw [lipschitzWith_iff_dist_le_mul]
  have hcoe : ((Real.toNNReal (2 * B) : ℝ≥0) : ℝ) = 2 * B := Real.coe_toNNReal _ (by positivity)
  rw [hcoe]
  suffices hmono_diff : ∀ {s t : ℝ}, s ≤ t →
      paleyWienerConcentration B t - paleyWienerConcentration B s ≤ 2 * B * (t - s) by
    intro s t
    rcases le_total s t with hst | hts
    · rw [dist_comm (paleyWienerConcentration B s), dist_comm s t, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (paleyWienerConcentration_mono_right B hst)), Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hmono_diff hst
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (paleyWienerConcentration_mono_right B hts)),
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hmono_diff hts
  intro s t hst
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · simp [paleyWienerConcentration_of_nonpos_left le_rfl]
  · by_cases hs : s ≤ 0
    · rw [paleyWienerConcentration_of_nonpos_right B hs, sub_zero]
      rcases le_or_gt t 0 with ht | ht
      · rw [paleyWienerConcentration_of_nonpos_right B ht]
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hst)
      · exact (paleyWienerConcentration_le_two_mul_mul hB ht.le).trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    · push Not at hs
      let S : Set ℝ := Set.Icc (-s / 2) (s / 2)
      let T : Set ℝ := Set.Icc (-t / 2) (t / 2)
      have hST : S ⊆ T := fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
      have hvol : volume.real (T \ S) = t - s := by
        rw [measureReal_def, measure_sdiff hST measurableSet_Icc.nullMeasurableSet
          isCompact_Icc.measure_lt_top.ne, Real.volume_Icc, Real.volume_Icc]
        have hlenS : s / 2 - -s / 2 = s := by ring
        have hlenT : t / 2 - -t / 2 = t := by ring
        rw [hlenS, hlenT, ← ENNReal.ofReal_sub _ hs.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
      have hsup : paleyWienerConcentration B t ≤
          paleyWienerConcentration B s + 2 * B * (t - s) := by
        rw [paleyWienerConcentration_def]
        refine csSup_le ?_ ?_
        · obtain ⟨f, hf⟩ := nonempty_isPaleyWiener_norm_eq_one hB_pos
          exact ⟨_, ⟨f, hf, rfl⟩⟩
        · rintro _ ⟨f, ⟨hf_pw, hf_norm⟩, rfl⟩
          have hsplit := setIntegral_sdiff measurableSet_Icc (f := fun x : ℝ ↦ ‖f x‖ ^ 2)
            ((integrable_norm_sq f).integrableOn) hST
          have hS_le : ∫ x in S, ‖f x‖ ^ 2 ≤ paleyWienerConcentration B s :=
            integral_norm_sq_Icc_le_paleyWienerConcentration_of_norm_eq_one s hf_pw hf_norm
          have hbd : ∀ᵐ x ∂(volume.restrict (T \ S)), ‖f x‖ ^ 2 ≤ 2 * B := by
            refine ae_restrict_of_ae ?_
            filter_upwards [hf_pw.ae_norm_sq_le hB] with x hx
            simpa [hf_norm] using hx
          have hdiff_le : ∫ x in T \ S, ‖f x‖ ^ 2 ≤ 2 * B * (t - s) := by
            have h1 : ∫ x in T \ S, ‖f x‖ ^ 2 ≤ ∫ _ in T \ S, (2 * B : ℝ) :=
              integral_mono_ae ((integrable_norm_sq f).integrableOn)
                (integrableOn_const (hs := (isCompact_Icc.measure_lt_top.trans_le'
                  (measure_mono sdiff_subset)).ne)) hbd
            refine h1.trans_eq ?_
            rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
          change ∫ x in T, ‖f x‖ ^ 2 ≤ _
          linarith
      linarith

/-- At bandwidth `B = 1 / 2`, `paleyWienerConcentration (1 / 2)` is `1`-Lipschitz. -/
theorem lipschitzWith_one_paleyWienerConcentration_half :
    LipschitzWith 1 (paleyWienerConcentration (1 / 2)) := by
  simpa using lipschitzWith_paleyWienerConcentration (B := 1 / 2) (by norm_num)

/-- At `B = 1 / 2`, `λ_{1/2}(s) ≤ s` for `0 ≤ s`. -/
theorem paleyWienerConcentration_half_le {s : ℝ} (hs : 0 ≤ s) :
    paleyWienerConcentration (1 / 2) s ≤ s := by
  simpa using paleyWienerConcentration_le_two_mul_mul (B := 1 / 2) (by norm_num) hs

/-- `paleyWienerConcentration B` is continuous on `ℝ` for every `B : ℝ`. -/
theorem continuous_paleyWienerConcentration (B : ℝ) :
    Continuous (paleyWienerConcentration B) := by
  by_cases hB : 0 ≤ B
  · exact (lipschitzWith_paleyWienerConcentration hB).continuous
  · push Not at hB
    have hconst : paleyWienerConcentration B = fun _ ↦ 0 :=
      funext (paleyWienerConcentration_of_nonpos_left hB.le)
    rw [hconst]
    exact continuous_const

/-- `paleyWienerConcentration B` is differentiable Lebesgue-almost everywhere on `ℝ`. -/
theorem ae_differentiableAt_paleyWienerConcentration (B : ℝ) :
    ∀ᵐ s ∂volume, DifferentiableAt ℝ (paleyWienerConcentration B) s :=
  (paleyWienerConcentration_mono_right B).ae_differentiableAt

/-- `deriv (paleyWienerConcentration B) s` is everywhere nonnegative on `ℝ`. -/
theorem deriv_paleyWienerConcentration_nonneg (B s : ℝ) :
    0 ≤ deriv (paleyWienerConcentration B) s :=
  (paleyWienerConcentration_mono_right B).deriv_nonneg

/-- For `0 ≤ B`, `deriv (paleyWienerConcentration B) s ≤ 2 * B` everywhere on `ℝ`. -/
theorem deriv_paleyWienerConcentration_le {B : ℝ} (hB : 0 ≤ B) (s : ℝ) :
    deriv (paleyWienerConcentration B) s ≤ 2 * B := by
  have hbd := norm_deriv_le_of_lipschitz (x₀ := s) (lipschitzWith_paleyWienerConcentration hB)
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at hbd
  exact (le_abs_self _).trans hbd

/-- At bandwidth `B = 1 / 2`, `deriv (paleyWienerConcentration (1 / 2)) s ≤ 1` everywhere. -/
theorem deriv_paleyWienerConcentration_half_le (s : ℝ) :
    deriv (paleyWienerConcentration (1 / 2)) s ≤ 1 := by
  simpa using deriv_paleyWienerConcentration_le (B := 1 / 2) (by norm_num) s

/-- Derivative scaling for `paleyWienerConcentration` when `0 < B`:
`deriv (paleyWienerConcentration B) s = 2 * B * deriv (paleyWienerConcentration (1 / 2))
  (2 * B * s)`. -/
theorem deriv_paleyWienerConcentration_eq_two_mul_mul {B : ℝ} (hB : 0 < B) (s : ℝ) :
    deriv (paleyWienerConcentration B) s =
      2 * B * deriv (paleyWienerConcentration (1 / 2)) (2 * B * s) := by
  have hfun : paleyWienerConcentration B =
      fun x ↦ paleyWienerConcentration (1 / 2) (2 * B * x) :=
    funext (paleyWienerConcentration_eq_half_mul hB)
  rw [hfun, deriv_comp_mul_left, smul_eq_mul]

/-- Fundamental theorem of calculus for `paleyWienerConcentration`:
`∫ x in Set.Ioc 0 s, deriv (paleyWienerConcentration B) x = paleyWienerConcentration B s`
for `0 ≤ B` and `0 ≤ s`. -/
theorem integral_deriv_paleyWienerConcentration_Ioc {B : ℝ} (hB : 0 ≤ B) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in Set.Ioc 0 s, deriv (paleyWienerConcentration B) x = paleyWienerConcentration B s := by
  have hac : AbsolutelyContinuousOnInterval (paleyWienerConcentration B) 0 s :=
    (lipschitzWith_paleyWienerConcentration hB).lipschitzOnWith.absolutelyContinuousOnInterval
  have hftc := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hs, paleyWienerConcentration_zero_right, sub_zero] at hftc
  exact hftc

/-- For `0 < B`, `paleyWienerConcentration B s → 1` as `s → +∞`. -/
theorem tendsto_paleyWienerConcentration_atTop {B : ℝ} (hB : 0 < B) :
    Tendsto (paleyWienerConcentration B) atTop (𝓝 1) := by
  obtain ⟨f, hf_pw, hf_norm⟩ := nonempty_isPaleyWiener_norm_eq_one hB
  have hint : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) volume := integrable_norm_sq f
  have hfull : ∫ x : ℝ, ‖f x‖ ^ 2 = 1 := by
    rw [Lp.integral_norm_sq_eq_norm_sq f, hf_norm, one_pow]
  have htend_interval :
      Tendsto (fun s : ℝ ↦ ∫ x in (-s / 2)..(s / 2), ‖f x‖ ^ 2) atTop (𝓝 1) := by
    rw [← hfull]
    have ha : Tendsto (fun s : ℝ ↦ -s / 2) atTop atBot := by
      have hneg : Tendsto (fun s : ℝ ↦ -s) atTop atBot := tendsto_neg_atTop_atBot
      simpa only [div_eq_mul_inv, neg_div] using
        hneg.atBot_mul_const (by positivity : (0 : ℝ) < 2⁻¹)
    have hb : Tendsto (fun s : ℝ ↦ s / 2) atTop atTop := by
      have h1 : (fun s : ℝ ↦ s / 2) = fun s : ℝ ↦ s * 2⁻¹ := funext fun s ↦ div_eq_mul_inv s 2
      rw [h1]
      exact tendsto_id.atTop_mul_const (by positivity : (0 : ℝ) < 2⁻¹)
    exact intervalIntegral_tendsto_integral hint ha hb
  have htend_Icc :
      Tendsto (fun s : ℝ ↦ ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2) atTop (𝓝 1) := by
    refine htend_interval.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend_Icc tendsto_const_nhds ?_ ?_
  · intro s
    exact integral_norm_sq_Icc_le_paleyWienerConcentration_of_norm_eq_one s hf_pw hf_norm
  · intro s
    exact paleyWienerConcentration_le_one B s

/-- For `0 ≤ B`, `deriv (paleyWienerConcentration B)` is integrable on `(0, ∞)`. -/
theorem integrableOn_deriv_paleyWienerConcentration_Ioi {B : ℝ} (hB : 0 ≤ B) :
    IntegrableOn (deriv (paleyWienerConcentration B)) (Set.Ioi 0) volume := by
  by_cases hB0 : B = 0
  · subst hB0
    have hconst : deriv (paleyWienerConcentration 0) = fun _ ↦ 0 := by
      ext s
      rw [show paleyWienerConcentration 0 = fun _ ↦ 0 from
        funext (paleyWienerConcentration_of_nonpos_left le_rfl)]
      simp
    rw [hconst]
    exact integrableOn_zero
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto 1 0 (fun s ↦ ?_) tendsto_id ?_
    · rcases le_total 0 s with hs | hs
      · exact ((lipschitzWith_paleyWienerConcentration hB).lipschitzOnWith
          (s := uIcc 0 s)).absolutelyContinuousOnInterval.intervalIntegrable_deriv.1
      · simp [Ioc_eq_empty_of_le hs]
    · have htend := tendsto_paleyWienerConcentration_atTop hB_pos
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      dsimp only [id_eq]
      rw [intervalIntegral.integral_of_le hs]
      have hcongr : ∫ x in Set.Ioc 0 s, ‖deriv (paleyWienerConcentration B) x‖ =
          ∫ x in Set.Ioc 0 s, deriv (paleyWienerConcentration B) x := by
        refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
        rw [Real.norm_of_nonneg (deriv_paleyWienerConcentration_nonneg B x)]
      rw [hcongr, integral_deriv_paleyWienerConcentration_Ioc hB hs]

/-- For `0 < B`, `∫ x in Set.Ioi 0, deriv (paleyWienerConcentration B) x = 1`. -/
theorem integral_deriv_paleyWienerConcentration_Ioi {B : ℝ} (hB : 0 < B) :
    ∫ x in Set.Ioi 0, deriv (paleyWienerConcentration B) x = 1 := by
  have hint := integrableOn_deriv_paleyWienerConcentration_Ioi hB.le
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have h2 : Tendsto (fun s : ℝ ↦ ∫ x in (0 : ℝ)..s, deriv (paleyWienerConcentration B) x)
      atTop (𝓝 1) := by
    refine (tendsto_paleyWienerConcentration_atTop hB).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [intervalIntegral.integral_of_le hs, integral_deriv_paleyWienerConcentration_Ioc hB.le hs]
  exact tendsto_nhds_unique h1 h2

/-! ### 4. Strict Bound `< 1`, Positivity, and Non-Bandlimited Sharpness Witness -/

/-- Strict concentration bound: `paleyWienerConcentration B s < 1` for all `B, s : ℝ`. -/
theorem paleyWienerConcentration_lt_one (B s : ℝ) :
    paleyWienerConcentration B s < 1 := by
  by_cases hB : B ≤ 0
  · rw [paleyWienerConcentration_of_nonpos_left hB]; exact zero_lt_one
  push Not at hB
  by_cases hs : s ≤ 0
  · rw [paleyWienerConcentration_of_nonpos_right B hs]; exact zero_lt_one
  push Not at hs
  by_contra hnot
  have heq : paleyWienerConcentration B s = 1 :=
    le_antisymm (paleyWienerConcentration_le_one B s) (le_of_not_gt hnot)
  let J : Set ℝ := Set.Icc (-s / 2) (s / 2)
  let S_img : Set ℝ :=
    (fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ ∫ x in J, ‖f x‖ ^ 2) ''
      {f | IsPaleyWiener B f ∧ ‖f‖ = 1}
  have hS_ne : S_img.Nonempty := by
    obtain ⟨f, hf⟩ := nonempty_isPaleyWiener_norm_eq_one hB
    exact ⟨_, ⟨f, hf, rfl⟩⟩
  have hex : ∀ n : ℕ, ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      (IsPaleyWiener B f ∧ ‖f‖ = 1) ∧ 1 - 1 / ((n : ℝ) + 1) < ∫ x in J, ‖f x‖ ^ 2 := by
    intro n
    have hlt : 1 - 1 / ((n : ℝ) + 1) < sSup S_img := by
      rw [← paleyWienerConcentration_def, heq]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨f, hf, rfl⟩, hflt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨f, hf, hflt⟩
  choose f hf hflt using hex
  let F : ℕ → ℂ → ℂ := fun n z ↦ Lp.paleyWienerExt B (f n) z
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) Set.univ :=
    fun n ↦ (Lp.differentiable_paleyWienerExt B (f n)).differentiableOn
  have hF_bd : TauCeti.IsLocallyBoundedOn F Set.univ := by
    refine TauCeti.isLocallyBoundedOn_def.mpr fun K _ hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine ⟨Real.sqrt (2 * B) * Real.exp (2 * Real.pi * B * max R 0), fun n z hz ↦ ?_⟩
    have hbd := Lp.norm_paleyWienerExt_le hB.le (f n) z
    rw [(hf n).2, mul_one] at hbd
    have hzim : |z.im| ≤ max R 0 :=
      (Complex.abs_im_le_norm z).trans ((hR z hz).trans (le_max_left R 0))
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by gcongr)) (Real.sqrt_nonneg _))
  obtain ⟨φ, G, hφ, hG_diff, hconv⟩ := TauCeti.montel isOpen_univ hF_diff hF_bd
  have hG : Differentiable ℂ G :=
    fun z ↦ (hG_diff z (mem_univ z)).differentiableAt (isOpen_univ.mem_nhds (mem_univ z))
  have hpoint : ∀ z : ℂ, Tendsto (fun k ↦ F (φ k) z) atTop (𝓝 (G z)) :=
    fun z ↦ hconv.tendsto_at (mem_univ z)
  have hI_one : ∫ x in J, ‖G (x : ℂ)‖ ^ 2 = 1 := by
    have hdom_int : IntegrableOn (fun _ : ℝ ↦ (2 * B : ℝ)) J volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hmeas_F : ∀ k : ℕ,
        AEStronglyMeasurable (fun x : ℝ ↦ ‖F (φ k) (x : ℂ)‖ ^ 2) (volume.restrict J) := by
      intro k
      exact (((Lp.differentiable_paleyWienerExt B (f (φ k))).continuous.comp
        Complex.continuous_ofReal).norm.pow 2).aestronglyMeasurable
    have hbd_F : ∀ k : ℕ,
        ∀ᵐ (x : ℝ) ∂(volume.restrict J), ‖‖F (φ k) (x : ℂ)‖ ^ 2‖ ≤ 2 * B := by
      intro k
      refine .of_forall fun (x : ℝ) ↦ ?_
      have h1 := Lp.norm_paleyWienerExt_le hB.le (f (φ k)) (x : ℂ)
      simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one,
        (hf (φ k)).2] at h1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖F (φ k) (x : ℂ)‖ ^ 2 ≤ (Real.sqrt (2 * B)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 2 * B := Real.sq_sqrt (by positivity)
    have hlim_F : ∀ᵐ (x : ℝ) ∂(volume.restrict J),
        Tendsto (fun k ↦ ‖F (φ k) (x : ℂ)‖ ^ 2) atTop (𝓝 (‖G (x : ℂ)‖ ^ 2)) :=
      .of_forall fun (x : ℝ) ↦ (hpoint (x : ℂ)).norm.pow 2
    have htend_G := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ 2 * B) hmeas_F
      hdom_int hbd_F hlim_F
    have hF_eq_f : ∀ k : ℕ,
        ∫ x in J, ‖F (φ k) (x : ℂ)‖ ^ 2 = ∫ x in J, ‖f (φ k) x‖ ^ 2 := by
      intro k
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [(hf (φ k)).1.coeFn_ae_eq_paleyWienerExt] with x hx _
      rw [hx]
    have htend_f : Tendsto (fun k ↦ ∫ x in J, ‖f (φ k) x‖ ^ 2) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 1
              (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
        simpa only [sub_zero] using tendsto_const_nhds.sub hinv
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
        (fun k ↦ (hflt (φ k)).le) (fun k ↦ ?_)
      calc ∫ x in J, ‖f (φ k) x‖ ^ 2 ≤ ‖f (φ k)‖ ^ 2 := setIntegral_norm_sq_le _ _
        _ = 1 := by rw [(hf (φ k)).2, one_pow]
    exact tendsto_nhds_unique (htend_G.congr fun k ↦ hF_eq_f k) htend_f
  have hIoi_zero : ∫⁻ x in Set.Ioi (s / 2), ENNReal.ofReal (‖G (x : ℂ)‖ ^ 2) = 0 := by
    have hliminf : ∫⁻ x in Set.Ioi (s / 2), ENNReal.ofReal (‖G (x : ℂ)‖ ^ 2) ≤
        liminf (fun k : ℕ ↦
          ∫⁻ x in Set.Ioi (s / 2), ENNReal.ofReal (‖F (φ k) (x : ℂ)‖ ^ 2)) atTop := by
      have hmeas : ∀ k : ℕ, Measurable (fun x : ℝ ↦ ENNReal.ofReal (‖F (φ k) (x : ℂ)‖ ^ 2)) :=
        fun k ↦ (ENNReal.continuous_ofReal.comp
          (((Lp.differentiable_paleyWienerExt B (f (φ k))).continuous.comp
            Complex.continuous_ofReal).norm.pow 2)).measurable
      have hl := lintegral_liminf_le (u := atTop) (μ := volume.restrict (Set.Ioi (s / 2))) hmeas
      have hlim_eq : (fun x : ℝ ↦ liminf (fun k : ℕ ↦
          ENNReal.ofReal (‖F (φ k) (x : ℂ)‖ ^ 2)) atTop) =
          fun x : ℝ ↦ ENNReal.ofReal (‖G (x : ℂ)‖ ^ 2) := by
        ext x
        exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hpoint (x : ℂ)).norm.pow 2)).liminf_eq
      rwa [hlim_eq] at hl
    have hbound : ∀ k : ℕ, ∫⁻ x in Set.Ioi (s / 2), ENNReal.ofReal (‖F (φ k) (x : ℂ)‖ ^ 2) ≤
        ENNReal.ofReal (1 / ((φ k : ℝ) + 1)) := by
      intro k
      have hint_F : IntegrableOn (fun x : ℝ ↦ ‖F (φ k) (x : ℂ)‖ ^ 2) (Set.Ioi (s / 2)) volume := by
        refine (integrable_norm_sq (f (φ k))).integrableOn.congr_fun_ae ?_
        filter_upwards [ae_restrict_of_ae (hf (φ k)).1.coeFn_ae_eq_paleyWienerExt] with x hx
        rw [hx]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_F (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq_f : ∫ x in Set.Ioi (s / 2), ‖F (φ k) (x : ℂ)‖ ^ 2 =
          ∫ x in Set.Ioi (s / 2), ‖f (φ k) x‖ ^ 2 := by
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [(hf (φ k)).1.coeFn_ae_eq_paleyWienerExt] with x hx _
        rw [hx]
      have hsplit := integral_add_compl (s := J) measurableSet_Icc
        (integrable_norm_sq (f (φ k)))
      have hfull : ∫ x : ℝ, ‖f (φ k) x‖ ^ 2 = 1 := by
        rw [Lp.integral_norm_sq_eq_norm_sq, (hf (φ k)).2, one_pow]
      have hsub : Set.Ioi (s / 2) ⊆ Jᶜ := fun x (hx : s / 2 < x) hmem ↦ by
        exact not_le_of_gt hx hmem.2
      have hmono := setIntegral_mono_set (integrable_norm_sq (f (φ k))).integrableOn
        (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
      rw [heq_f]
      linarith [hflt (φ k)]
    have hlim_zero : liminf (fun k : ℕ ↦
        ∫⁻ x in Set.Ioi (s / 2), ENNReal.ofReal (‖F (φ k) (x : ℂ)‖ ^ 2)) atTop ≤ 0 := by
      have htend0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 1
              (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)))
      calc liminf (fun k : ℕ ↦
            ∫⁻ x in Set.Ioi (s / 2), ENNReal.ofReal (‖F (φ k) (x : ℂ)‖ ^ 2)) atTop
          ≤ liminf (fun k : ℕ ↦ ENNReal.ofReal (1 / ((φ k : ℝ) + 1))) atTop :=
            liminf_le_liminf (.of_forall hbound)
        _ = 0 := htend0.liminf_eq
    exact le_antisymm (hliminf.trans hlim_zero) bot_le
  have hG0 : ∀ z : ℂ, G z = 0 :=
    eq_zero_of_differentiable_of_lintegral_norm_sq_eq_zero_open hG isOpen_Ioi
      ⟨s / 2 + 1, by simp⟩ hIoi_zero
  have hI_zero : ∫ x in J, ‖G (x : ℂ)‖ ^ 2 = 0 := by
    simp [hG0]
  exact zero_ne_one (hI_zero.symm.trans hI_one)

/-- For `0 < B` and `0 < s`, `0 < paleyWienerConcentration B s`. -/
theorem paleyWienerConcentration_pos {B s : ℝ} (hB : 0 < B) (hs : 0 < s) :
    0 < paleyWienerConcentration B s := by
  obtain ⟨f, hf_pw, hf_norm⟩ := nonempty_isPaleyWiener_norm_eq_one hB
  have hlt : 0 < ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 := by
    refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) ?_
    intro h0
    have heq0 : ∫ x in Set.Ioo (-s / 2) (s / 2), ‖Lp.paleyWienerExt B f (x : ℂ)‖ ^ 2 = 0 := by
      have h1 : ∫ x in Set.Ioo (-s / 2) (s / 2), ‖f x‖ ^ 2 =
          ∫ x in Set.Icc (-s / 2) (s / 2), ‖f x‖ ^ 2 :=
        setIntegral_congr_set Ioo_ae_eq_Icc
      have h2 : ∫ x in Set.Ioo (-s / 2) (s / 2), ‖Lp.paleyWienerExt B f (x : ℂ)‖ ^ 2 =
          ∫ x in Set.Ioo (-s / 2) (s / 2), ‖f x‖ ^ 2 := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [hf_pw.coeFn_ae_eq_paleyWienerExt] with x hx _
        rw [hx]
      rw [h2, h1, ← h0]
    have hint_F : IntegrableOn (fun x : ℝ ↦ ‖Lp.paleyWienerExt B f (x : ℂ)‖ ^ 2)
        (Set.Ioo (-s / 2) (s / 2)) volume := by
      refine (integrable_norm_sq f).integrableOn.congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae hf_pw.coeFn_ae_eq_paleyWienerExt] with x hx
      rw [hx]
    have hlint0 : ∫⁻ x in Set.Ioo (-s / 2) (s / 2),
        ENNReal.ofReal (‖Lp.paleyWienerExt B f (x : ℂ)‖ ^ 2) = 0 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_F (.of_forall fun _ ↦ sq_nonneg _), heq0,
        ENNReal.ofReal_zero]
    have hG0 := eq_zero_of_differentiable_of_lintegral_norm_sq_eq_zero_open
      (Lp.differentiable_paleyWienerExt B f) isOpen_Ioo ⟨0, by linarith, by linarith⟩ hlint0
    have hf0 : f = 0 := Lp.ext (by
      filter_upwards [hf_pw.coeFn_ae_eq_paleyWienerExt,
        Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx h0
      rw [hx, hG0 _, h0, Pi.zero_apply])
    rw [hf0, norm_zero] at hf_norm
    exact zero_ne_one hf_norm
  exact hlt.trans_le
    (integral_norm_sq_Icc_le_paleyWienerConcentration_of_norm_eq_one s hf_pw hf_norm)

/-- Exact positivity characterization: `0 < paleyWienerConcentration B s ↔ 0 < B ∧ 0 < s`. -/
theorem paleyWienerConcentration_pos_iff {B s : ℝ} :
    0 < paleyWienerConcentration B s ↔ 0 < B ∧ 0 < s := by
  refine ⟨fun hpos ↦ ⟨?_, ?_⟩, fun ⟨hB, hs⟩ ↦ paleyWienerConcentration_pos hB hs⟩
  · by_contra hle
    push Not at hle
    rw [paleyWienerConcentration_of_nonpos_left hle] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hle
    push Not at hle
    rw [paleyWienerConcentration_of_nonpos_right B hle] at hpos
    exact lt_irrefl 0 hpos

/-- Sharpness witness: for every `B : ℝ` and `s > 0`, the normalized indicator of `[-s/2, s/2]`
has unit `L²` norm, is not in `PW²_B`, and achieves interval concentration `1 > λ_B(s)`. -/
theorem exists_norm_eq_one_not_isPaleyWiener_integral_gt (B : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ g : Lp ℂ 2 (volume : Measure ℝ), ‖g‖ = 1 ∧ ¬ IsPaleyWiener B g ∧
      paleyWienerConcentration B s < ∫ x in Set.Icc (-s / 2) (s / 2), ‖g x‖ ^ 2 := by
  let J : Set ℝ := Set.Icc (-s / 2) (s / 2)
  have hvol_real : volume.real J = s := by
    rw [measureReal_def, Real.volume_Icc]
    have hlen : s / 2 - -s / 2 = s := by ring
    rw [hlen, ENNReal.toReal_ofReal hs.le]
  let c : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  let g : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (s := J) measurableSet_Icc isCompact_Icc.measure_lt_top.ne c
  have hg_norm : ‖g‖ = 1 := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, hvol_real]
    have hc_norm : ‖c‖ = (Real.sqrt s)⁻¹ := by
      simp [c, Complex.norm_real]
    rw [hc_norm, ← Real.sqrt_eq_rpow, inv_mul_cancel₀ (Real.sqrt_pos.mpr hs).ne']
  have hg_int : ∫ x in J, ‖g x‖ ^ 2 = 1 := by
    have hcoe : ∫ x in J, ‖g x‖ ^ 2 = ∫ _ in J, (s⁻¹ : ℝ) := by
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hg_ae : (g : ℝ → ℂ) =ᵐ[volume] J.indicator (fun _ : ℝ ↦ c) :=
        indicatorConstLp_coeFn
      filter_upwards [hg_ae] with x hx hxJ
      rw [hx, Set.indicator_of_mem hxJ]
      simp only [c, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)),
        inv_pow, Real.sq_sqrt hs.le]
    rw [hcoe, setIntegral_const, smul_eq_mul, hvol_real, mul_inv_cancel₀ hs.ne']
  refine ⟨g, hg_norm, fun hpw ↦ ?_, hg_int ▸ paleyWienerConcentration_lt_one B s⟩
  have hle := integral_norm_sq_Icc_le_paleyWienerConcentration_of_norm_eq_one s hpw hg_norm
  rw [hg_int] at hle
  exact (paleyWienerConcentration_lt_one B s).not_ge hle

end MeasureTheory.Lp
