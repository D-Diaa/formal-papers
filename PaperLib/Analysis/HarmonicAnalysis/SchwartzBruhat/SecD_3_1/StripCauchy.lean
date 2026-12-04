module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Vertical-Strip Cauchy Integral Representations and Derivative Bounds

Cauchy integral representations on vertical strips in `ℂ`, rectangular-contour higher-derivative
representations and horizontal contour bounds, `k ≥ 1` vertical-line Cauchy derivative estimates,
circle-Cauchy derivative bounds, weighted-derivative stability on strictly contained vertical
substrips, and `C^∞` vertical-slice derivative identities for holomorphic functions on open strips
`Complex.verticalStripSet I`.

## Main declarations

* `Complex.verticalStripSet`, `Complex.verticalStripSet_def`, `Complex.mem_verticalStripSet_iff`,
  `Complex.isOpen_verticalStripSet`, `Complex.verticalStripSet_mono`,
  `Complex.verticalStripSet_nonempty`: open and closed vertical strips over real subsets.
* `Complex.verticalStrip_cauchy_integral_eq`, `Complex.norm_le_verticalStrip_cauchy`,
  `Complex.norm_le_verticalStrip_cauchy_integral_norm`: vertical-strip Cauchy integral formula and
  norm domination by the two boundary vertical lines.
* `Complex.norm_inv_pow_horiz_le`, `Complex.norm_pow_vertical_sub_eq`,
  `Complex.integral_boundary_rect_sub_pow_inv_mul`,
  `Complex.verticalStrip_rect_cauchy_iteratedDeriv_eq`,
  `Complex.verticalStrip_rect_cauchy_pow_mul_iteratedDeriv_eq`,
  `Complex.norm_horiz_verticalStrip_cauchy_le`,
  `Complex.norm_horiz_verticalStrip_cauchy_pow_mul_le`,
  `Complex.integrable_inv_pow_mul_vertical_of_bdd`,
  `Complex.verticalStrip_cauchy_iteratedDeriv_eq`,
  `Complex.norm_iteratedDeriv_le_verticalStrip_cauchy_integral_norm`,
  `Complex.norm_iteratedDeriv_pow_mul_le_verticalStrip_cauchy`,
  `Complex.norm_iteratedDeriv_le_of_verticalStrip_cauchy`: arbitrary-order rectangular-contour
  Cauchy integral representations, horizontal contour decay bounds, and `k ≥ 1` vertical-line
  integral derivative estimates.
* `Complex.norm_iteratedDeriv_le_of_bdd_verticalStrip`,
  `Complex.norm_iteratedDeriv_le_of_bdd_verticalStrip_Icc`,
  `Complex.exists_norm_iteratedDeriv_le_verticalStrip`,
  `Complex.norm_pow_mul_iteratedDeriv_le_of_bdd_verticalStrip`: quantitative Cauchy bounds for
  higher derivatives and polynomial-weighted higher derivatives on strictly contained substrips.
* `Complex.bdd_pow_mul_iteratedDeriv_of_bdd_pow_mul`, `Complex.bdd_pow_mul_iteratedDeriv_Ioo`:
  boundedness of `s ^ N * ∂_s^k ϕ(s)` on strictly contained vertical substrips from boundedness of
  `s ^ N * ϕ(s)`.
* `Complex.contDiff_verticalSlice`, `Complex.iteratedDeriv_verticalSlice`,
  `Complex.norm_iteratedFDeriv_verticalSlice`: real smoothness and iterated derivative identities
  along vertical lines.

All declarations in this module are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexOrder ContDiff Interval

namespace Complex

/-! ### Vertical strips over subsets of `ℝ` -/

/-- The vertical strip `{s : ℂ | s.re ∈ I}` over a real subset `I : Set ℝ`. -/
def verticalStripSet (I : Set ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ I}

/-- Definitional unfolding of `Complex.verticalStripSet`. -/
theorem verticalStripSet_def (I : Set ℝ) : verticalStripSet I = {s : ℂ | s.re ∈ I} := rfl

@[simp, grind =]
theorem mem_verticalStripSet_iff {I : Set ℝ} {s : ℂ} : s ∈ verticalStripSet I ↔ s.re ∈ I :=
  Iff.rfl

/-- The vertical strip over an open real set is open in `ℂ`. -/
theorem isOpen_verticalStripSet {I : Set ℝ} (hI : IsOpen I) : IsOpen (verticalStripSet I) :=
  hI.preimage continuous_re

/-- Vertical strips are monotone in the base set `I`. -/
theorem verticalStripSet_mono {I J : Set ℝ} (h : I ⊆ J) :
    verticalStripSet I ⊆ verticalStripSet J :=
  fun _ hs ↦ h hs

/-- The vertical strip over a nonempty real set is nonempty. -/
theorem verticalStripSet_nonempty {I : Set ℝ} (hI : I.Nonempty) : (verticalStripSet I).Nonempty :=
  let ⟨x, hx⟩ := hI
  ⟨(x : ℂ), by simpa using hx⟩

/-! ### Vertical-strip Cauchy integral representation -/

private lemma norm_inv_horiz_le {x y : ℝ} {z : ℂ} {T : ℝ}
    (hy : y = T ∨ y = -T) (hT : |z.im| < T) :
    ‖((x : ℂ) + (y : ℂ) * I - z)⁻¹‖ ≤ (T - |z.im|)⁻¹ := by
  have hpos : 0 < T - |z.im| := sub_pos.mpr hT
  have him : T - |z.im| ≤ |((x : ℂ) + (y : ℂ) * I - z).im| := by
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add]
    rcases hy with hy | hy
    · rw [hy]
      exact (show T - |z.im| ≤ T - z.im by linarith [le_abs_self z.im]).trans (le_abs_self _)
    · rw [hy]
      exact (show T - |z.im| ≤ -(-T - z.im) by linarith [neg_abs_le z.im]).trans (neg_le_abs _)
  rw [norm_inv]
  exact inv_anti₀ hpos (him.trans (abs_im_le_norm _))

/-- **Vertical-strip Cauchy integral formula**: if `F` is holomorphic on
`verticalStripSet (Ioo a b)` with `a < c < z.re < d < b`, bounded on `verticalStripSet (Icc c d)`,
and `(σ + i y - z)⁻¹ * F` is integrable on the two vertical lines `σ = c` and `σ = d`, then `F z`
equals `(2π)⁻¹` times the difference of the right and left vertical-line Cauchy integrals. -/
theorem verticalStrip_cauchy_integral_eq {a c d b : ℝ} {z : ℂ} {F : ℂ → ℂ}
    (hac : a < c) (hcz : c < z.re) (hzd : z.re < d) (hdb : d < b)
    (hF : DifferentiableOn ℂ F (verticalStripSet (Ioo a b)))
    (hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M)
    (hint_c : Integrable (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I))
      volume)
    (hint_d : Integrable (fun y : ℝ ↦ ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I))
      volume) :
    F z = ((2 * (Real.pi : ℂ))⁻¹) *
      ((∫ y : ℝ, ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I))) := by
  obtain ⟨M, hM⟩ := hbound
  have hM' : ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ max M 0 :=
    fun s hs ↦ (hM s hs).trans (le_max_left _ _)
  have hcd : c ≤ d := (hcz.trans hzd).le
  have hhoriz : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      Tendsto (fun T : ℝ ↦ ∫ x : ℝ in c..d,
        ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I - z)⁻¹ * F ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm'
      (a := fun T : ℝ ↦ (T - |z.im|)⁻¹ * max M 0 * |d - c|) ?_ ?_
    · filter_upwards [eventually_gt_atTop |z.im|] with T hT
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [Set.uIoc_of_le hcd] at hx
      have hxcd : x ∈ Icc c d := ⟨hx.1.le, hx.2⟩
      have hys : sgn * T = T ∨ sgn * T = -T := by
        rcases hsgn with rfl | rfl <;> simp
      rw [norm_mul]
      refine mul_le_mul (norm_inv_horiz_le hys hT) (hM' _ ?_) (norm_nonneg _)
        (inv_nonneg.mpr (sub_pos.mpr hT).le)
      simpa [mem_verticalStripSet_iff] using hxcd
    · have hsub : Tendsto (fun T : ℝ ↦ T - |z.im|) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).congr fun T ↦ (sub_eq_add_neg T |z.im|).symm
      have h0 : Tendsto (fun T : ℝ ↦ (T - |z.im|)⁻¹ * max M 0 * |d - c|)
          atTop (𝓝 (0 * max M 0 * |d - c|)) :=
        ((tendsto_inv_atTop_zero.comp hsub).mul_const _).mul_const _
      simpa using h0
  have hbot : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in c..d,
      ((x : ℂ) + ((-T : ℝ) : ℂ) * I - z)⁻¹ * F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz (-1) (Or.inr rfl)
  have htop : Tendsto (fun T : ℝ ↦ ∫ x : ℝ in c..d,
      ((x : ℂ) + (T : ℂ) * I - z)⁻¹ * F ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhoriz 1 (Or.inl rfl)
  have hright := (intervalIntegral_tendsto_integral hint_d
    tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have hleft := (intervalIntegral_tendsto_integral hint_c
    tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have htot := ((hbot.sub htop).add hright).sub hleft
  have hev : ∀ᶠ T : ℝ in atTop,
      (∫ x : ℝ in c..d, ((x : ℂ) + ((-T : ℝ) : ℂ) * I - z)⁻¹ * F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in c..d, ((x : ℂ) + (T : ℂ) * I - z)⁻¹ * F ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ y : ℝ in -T..T, ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in -T..T, ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I)) =
      (2 * (Real.pi : ℂ) * I) * F z := by
    filter_upwards [eventually_gt_atTop |z.im|] with T hT
    have hrect := integral_boundary_rect_sub_inv_smul (E := ℂ) (F := F) (a := c) (b := d)
      (c := -T) (d := T) (s₀ := z) hcz hzd
      (by linarith [neg_abs_le z.im]) (by linarith [le_abs_self z.im]) fun w hw ↦
      hF.differentiableAt ((isOpen_verticalStripSet isOpen_Ioo).mem_nhds
        ⟨hac.trans_le hw.1.1, hw.1.2.trans_lt hdb⟩)
    simpa only [smul_eq_mul] using hrect
  have hlim := tendsto_nhds_unique (htot.congr' hev) tendsto_const_nhds
  simp only [sub_zero, zero_add] at hlim
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * (Real.pi : ℂ) * I) * F z =
      I * ((∫ y : ℝ, ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I))) := by
    rw [mul_sub, ← hlim]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcancel : (2 * (Real.pi : ℂ)) * F z =
      (∫ y : ℝ, ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I)) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc I * (2 * (Real.pi : ℂ) * F z) = (2 * (Real.pi : ℂ) * I) * F z := by ring
      _ = _ := hmul
  rw [← hcancel, inv_mul_cancel_left₀ h2pi]

/-- Norm estimate from the vertical-strip Cauchy integral formula: `‖F z‖` is bounded by
`(2π)⁻¹` times the sum of norms of the two vertical-line Cauchy integrals. -/
theorem norm_le_verticalStrip_cauchy {a c d b : ℝ} {z : ℂ} {F : ℂ → ℂ}
    (hac : a < c) (hcz : c < z.re) (hzd : z.re < d) (hdb : d < b)
    (hF : DifferentiableOn ℂ F (verticalStripSet (Ioo a b)))
    (hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M)
    (hint_c : Integrable (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I))
      volume)
    (hint_d : Integrable (fun y : ℝ ↦ ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I))
      volume) :
    ‖F z‖ ≤ (2 * Real.pi)⁻¹ *
      (‖∫ y : ℝ, ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I)‖ +
        ‖∫ y : ℝ, ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I)‖) := by
  rw [verticalStrip_cauchy_integral_eq hac hcz hzd hdb hF hbound hint_c hint_d, norm_mul, norm_inv]
  have hpi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hpi]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)

/-- Integral-of-norms form of the vertical-strip Cauchy bound. -/
theorem norm_le_verticalStrip_cauchy_integral_norm {a c d b : ℝ} {z : ℂ} {F : ℂ → ℂ}
    (hac : a < c) (hcz : c < z.re) (hzd : z.re < d) (hdb : d < b)
    (hF : DifferentiableOn ℂ F (verticalStripSet (Ioo a b)))
    (hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M)
    (hint_c : Integrable (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I))
      volume)
    (hint_d : Integrable (fun y : ℝ ↦ ((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I))
      volume) :
    ‖F z‖ ≤ (2 * Real.pi)⁻¹ *
      ((∫ y : ℝ, ‖((d : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((d : ℂ) + (y : ℂ) * I)‖) +
        (∫ y : ℝ, ‖((c : ℂ) + (y : ℂ) * I - z)⁻¹ * F ((c : ℂ) + (y : ℂ) * I)‖)) :=
  (norm_le_verticalStrip_cauchy hac hcz hzd hdb hF hbound hint_c hint_d).trans <|
    mul_le_mul_of_nonneg_left
      (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))
      (by positivity)

/-! ### Higher-order rectangular-contour Cauchy formulas and vertical-line bounds -/

private lemma differentiableOn_iteratedDeriv_open {U : Set ℂ} (hU : IsOpen U) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k ϕ) U := by
  induction k with
  | zero => simpa using hϕ
  | succ k ih =>
    simpa [iteratedDeriv_succ] using ih.deriv hU

/-- Pointwise bound on a horizontal line `Im(s) = y` (`y ≠ z.im`) for the higher-order Cauchy
kernel `((x + y * I - z) ^ (k + 1))⁻¹`. -/
theorem norm_inv_pow_horiz_le {x y : ℝ} {z : ℂ} (hy : y ≠ z.im) (k : ℕ) :
    ‖(((x : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹‖ ≤ (|y - z.im| ^ (k + 1))⁻¹ := by
  have him : |y - z.im| ≤ ‖(x : ℂ) + (y : ℂ) * I - z‖ := by
    simpa using abs_im_le_norm ((x : ℂ) + (y : ℂ) * I - z)
  have hpos : 0 < |y - z.im| ^ (k + 1) := pow_pos (abs_pos.mpr (sub_ne_zero.mpr hy)) (k + 1)
  rw [norm_inv, norm_pow]
  exact inv_anti₀ hpos (pow_le_pow_left₀ (abs_nonneg _) him (k + 1))

/-- Euclidean coordinate formula for `‖(σ + t * I - z) ^ (k + 1)‖`. -/
theorem norm_pow_vertical_sub_eq (σ t : ℝ) (z : ℂ) (k : ℕ) :
    ‖((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1)‖ =
      (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2) := by
  set w : ℂ := (σ : ℂ) + (t : ℂ) * I - z
  have hw_sq : ‖w‖ ^ 2 = |σ - z.re| ^ 2 + |t - z.im| ^ 2 := by
    have hre : w.re = σ - z.re := by simp [w]
    have him : w.im = t - z.im := by simp [w]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, ← sq, ← sq, sq_abs, sq_abs]
  have hw_nonneg : 0 ≤ |σ - z.re| ^ 2 + |t - z.im| ^ 2 := by positivity
  have hw_norm : ‖w‖ = (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← hw_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg w)]
  rw [norm_pow, hw_norm, ← Real.rpow_natCast ((|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ ((1 : ℝ) / 2))
    (k + 1), ← Real.rpow_mul hw_nonneg]
  congr 1
  push_cast
  ring

private lemma hasDerivAt_intervalIntegral_pow_inv_mul {γ : ℝ → ℂ} (hγ : Continuous γ)
    {p q : ℝ} {g : ℝ → ℂ} (hg : ContinuousOn g [[p, q]]) {z₀ : ℂ}
    (hz₀ : ∀ t ∈ [[p, q]], γ t ≠ z₀) (k : ℕ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t : ℝ in p..q, (((γ t - z) ^ (k + 1))⁻¹) * g t)
      ((k + 1 : ℂ) * ∫ t : ℝ in p..q, (((γ t - z₀) ^ (k + 2))⁻¹) * g t) z₀ := by
  have hK_comp : IsCompact (γ '' [[p, q]]) := isCompact_uIcc.image hγ
  have hK_open : IsOpen (γ '' [[p, q]])ᶜ := hK_comp.isClosed.isOpen_compl
  have hz₀_mem : z₀ ∈ (γ '' [[p, q]])ᶜ := by
    rintro ⟨t, ht, rfl⟩
    exact hz₀ t ht rfl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hK_open z₀ hz₀_mem
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr_pos
  have hdist : ∀ z ∈ ball z₀ δ, ∀ t ∈ [[p, q]], δ ≤ ‖γ t - z‖ := by
    intro z hz t ht
    have hnotin : γ t ∉ ball z₀ r := fun hmem ↦ hr_sub hmem ⟨t, ht, rfl⟩
    have hrle : r ≤ dist (γ t) z₀ := by simpa [Metric.mem_ball, not_lt] using hnotin
    have htri : dist (γ t) z₀ ≤ dist (γ t) z + dist z z₀ := dist_triangle (γ t) z z₀
    have hzd : dist z z₀ < δ := mem_ball.mp hz
    simp only [Complex.dist_eq] at hrle htri hzd
    have hδ_eq : δ = r / 2 := rfl
    linarith
  have hne : ∀ z ∈ ball z₀ δ, ∀ t ∈ [[p, q]], γ t - z ≠ 0 := by
    intro z hz t ht h0
    have hle := hdist z hz t ht
    rw [h0, norm_zero] at hle
    linarith
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg.norm
  have hM' : ∀ t ∈ [[p, q]], ‖g t‖ ≤ max M 0 := fun t ht ↦ by
    have hle := hM t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  let F : ℂ → ℝ → ℂ := fun z t ↦ (((γ t - z) ^ (k + 1))⁻¹) * g t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ ((k + 1 : ℂ) * (((γ t - z) ^ (k + 2))⁻¹)) * g t
  have hcontF : ∀ z ∈ ball z₀ δ, ContinuousOn (F z) [[p, q]] := fun z hz ↦
    ((((hγ.continuousOn.sub continuousOn_const).pow (k + 1)).inv₀ fun t ht ↦
      pow_ne_zero _ (hne z hz t ht)).mul hg)
  have hcontF' : ContinuousOn (F' z₀) [[p, q]] :=
    ((continuousOn_const.mul (((hγ.continuousOn.sub continuousOn_const).pow (k + 2)).inv₀
      fun t ht ↦ pow_ne_zero _ (hne z₀ (mem_ball_self hδ) t ht))).mul hg)
  have hderiv : ∀ t ∈ [[p, q]], ∀ z ∈ ball z₀ δ, HasDerivAt (fun w : ℂ ↦ F w t) (F' z t) z := by
    intro t ht z hz
    have hsub : HasDerivAt (fun w : ℂ ↦ γ t - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (γ t)
    have hpow : HasDerivAt (fun w : ℂ ↦ (γ t - w) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (γ t - z) ^ k * (-1)) z := by
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using hsub.fun_pow (k + 1)
    have hinv := hpow.inv (pow_ne_zero _ (hne z hz t ht))
    have hdeq : -(((k + 1 : ℕ) : ℂ) * (γ t - z) ^ k * (-1)) / ((γ t - z) ^ (k + 1)) ^ 2 =
        (k + 1 : ℂ) * ((γ t - z) ^ (k + 2))⁻¹ := by
      have hnz : γ t - z ≠ 0 := hne z hz t ht
      push_cast
      field_simp [hnz]
      ring
    exact (hinv.congr_deriv hdeq).mul_const (g t)
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := p) (b := q) (x₀ := z₀) (F := F) (F' := F')
    (bound := fun _ : ℝ ↦ ((k : ℝ) + 1) * (δ⁻¹ ^ (k + 2)) * max M 0)
    (ball_mem_nhds z₀ hδ)
    (by
      filter_upwards [ball_mem_nhds z₀ hδ] with z hz
      exact ((hcontF z hz).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hcontF z₀ (mem_ball_self hδ)).intervalIntegrable)
    ((hcontF'.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (by
      filter_upwards with t ht z hz
      have ht' := uIoc_subset_uIcc ht
      have hk1_norm : ‖((k + 1 : ℂ))‖ = (k : ℝ) + 1 := by
        rw [show (k + 1 : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinv_le : ‖((γ t - z) ^ (k + 2))⁻¹‖ ≤ δ⁻¹ ^ (k + 2) := by
        rw [norm_inv, norm_pow, ← inv_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
          (inv_anti₀ hδ (hdist z hz t ht')) (k + 2)
      calc ‖F' z t‖
          = ‖(k + 1 : ℂ)‖ * ‖((γ t - z) ^ (k + 2))⁻¹‖ * ‖g t‖ := by
            simp only [F', norm_mul]
        _ ≤ ((k : ℝ) + 1) * (δ⁻¹ ^ (k + 2)) * max M 0 := by
            rw [hk1_norm]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (hM' t ht')
              (norm_nonneg _) (by positivity))
    intervalIntegrable_const
    (by
      filter_upwards with t ht z hz
      exact hderiv t (uIoc_subset_uIcc ht) z hz)
  have hlin : ∫ t : ℝ in p..q, F' z₀ t =
      (k + 1 : ℂ) * ∫ t : ℝ in p..q, (((γ t - z₀) ^ (k + 2))⁻¹) * g t := by
    have heq : (fun t : ℝ ↦ F' z₀ t) =
        fun t : ℝ ↦ (k + 1 : ℂ) * ((((γ t - z₀) ^ (k + 2))⁻¹) * g t) := by
      ext t; simp only [F', mul_assoc]
    rw [heq, intervalIntegral.integral_const_mul]
  simpa [F, hlin] using hmain.2

/-- **Higher-order Cauchy integral formula on a rectangle**: for any `k : ℕ`, if `F : ℂ → ℂ`
is differentiable at every point of `[c, d] × [u, v]` and `z ∈ (c, d) × (u, v)`, then the
counterclockwise boundary integral of `((s - z) ^ (k + 1))⁻¹ * F s` equals
`((2 * π * I) / k!) * iteratedDeriv k F z`. -/
theorem integral_boundary_rect_sub_pow_inv_mul {F : ℂ → ℂ} {c d u v : ℝ} {z : ℂ}
    (hc : c < z.re) (hd : z.re < d) (hu : u < z.im) (hv : z.im < v)
    (hF : ∀ w ∈ (Icc c d) ×ℂ (Icc u v), DifferentiableAt ℂ F w) (k : ℕ) :
    (∫ x : ℝ in c..d, (((↑x + ↑u * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑u * I)) -
      (∫ x : ℝ in c..d, (((↑x + ↑v * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑v * I)) +
      I * (∫ y : ℝ in u..v, (((↑d + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑d + ↑y * I)) -
      I * (∫ y : ℝ in u..v, (((↑c + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑c + ↑y * I)) =
      ((2 * (Real.pi : ℂ) * I) / (k.factorial : ℂ)) * iteratedDeriv k F z := by
  let U : Set ℂ := (Ioo c d) ×ℂ (Ioo u v)
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hF_U : DifferentiableOn ℂ F U := fun w hw ↦
    (hF w ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩).differentiableWithinAt
  have hF_cont : ContinuousOn F ((Icc c d) ×ℂ (Icc u v)) := fun w hw ↦
    (hF w hw).continuousAt.continuousWithinAt
  have hcd : c ≤ d := (hc.trans hd).le
  have huv : u ≤ v := (hu.trans hv).le
  have hc_bot : ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (u : ℂ) * I)) [[c, d]] :=
    hF_cont.comp (continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ by
      rw [uIcc_of_le hcd] at hx
      exact ⟨by simpa using hx, by simpa using left_mem_Icc.mpr huv⟩
  have hc_top : ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (v : ℂ) * I)) [[c, d]] :=
    hF_cont.comp (continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ by
      rw [uIcc_of_le hcd] at hx
      exact ⟨by simpa using hx, by simpa using right_mem_Icc.mpr huv⟩
  have hc_right : ContinuousOn (fun y : ℝ ↦ F ((d : ℂ) + (y : ℂ) * I)) [[u, v]] :=
    hF_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      fun y hy ↦ by
        rw [uIcc_of_le huv] at hy
        exact ⟨by simpa using right_mem_Icc.mpr hcd, by simpa using hy⟩
  have hc_left : ContinuousOn (fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * I)) [[u, v]] :=
    hF_cont.comp (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
      fun y hy ↦ by
        rw [uIcc_of_le huv] at hy
        exact ⟨by simpa using left_mem_Icc.mpr hcd, by simpa using hy⟩
  let B : ℕ → ℂ → ℂ := fun n w ↦
    (∫ x : ℝ in c..d, (((↑x + ↑u * I - w) ^ (n + 1))⁻¹) * F (↑x + ↑u * I)) -
      (∫ x : ℝ in c..d, (((↑x + ↑v * I - w) ^ (n + 1))⁻¹) * F (↑x + ↑v * I)) +
      I * (∫ y : ℝ in u..v, (((↑d + ↑y * I - w) ^ (n + 1))⁻¹) * F (↑d + ↑y * I)) -
      I * (∫ y : ℝ in u..v, (((↑c + ↑y * I - w) ^ (n + 1))⁻¹) * F (↑c + ↑y * I))
  have hind : ∀ n : ℕ, ∀ w ∈ U, B n w = ((2 * (Real.pi : ℂ) * I) / (n.factorial : ℂ)) *
      iteratedDeriv n F w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hrect := integral_boundary_rect_sub_inv_smul (E := ℂ) (F := F)
        (a := c) (b := d) (c := u) (d := v) (s₀ := w) hw.1.1 hw.1.2 hw.2.1 hw.2.2 hF
      simpa [B, smul_eq_mul] using hrect
    | succ n ih =>
      intro w hw
      have hbot := hasDerivAt_intervalIntegral_pow_inv_mul
        (γ := fun x : ℝ ↦ (x : ℂ) + (u : ℂ) * I) (by fun_prop) hc_bot (z₀ := w)
        (fun x _ heq ↦ by
          have him := congrArg Complex.im heq
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add] at him
          linarith [hw.2.1]) n
      have htop := hasDerivAt_intervalIntegral_pow_inv_mul
        (γ := fun x : ℝ ↦ (x : ℂ) + (v : ℂ) * I) (by fun_prop) hc_top (z₀ := w)
        (fun x _ heq ↦ by
          have him := congrArg Complex.im heq
          simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add] at him
          linarith [hw.2.2]) n
      have hright := hasDerivAt_intervalIntegral_pow_inv_mul
        (γ := fun y : ℝ ↦ (d : ℂ) + (y : ℂ) * I) (by fun_prop) hc_right (z₀ := w)
        (fun y _ heq ↦ by
          have hre := congrArg Complex.re heq
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero] at hre
          linarith [hw.1.2]) n
      have hleft := hasDerivAt_intervalIntegral_pow_inv_mul
        (γ := fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * I) (by fun_prop) hc_left (z₀ := w)
        (fun y _ heq ↦ by
          have hre := congrArg Complex.re heq
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero] at hre
          linarith [hw.1.1]) n
      have hLHS : HasDerivAt (B n) ((n + 1 : ℂ) * B (n + 1) w) w := by
        have hcomb := (((hbot.fun_sub htop).fun_add (hright.const_mul I)).fun_sub
          (hleft.const_mul I))
        dsimp only [B]
        refine hcomb.congr_deriv ?_
        ring
      have hFk_diff : DifferentiableOn ℂ (iteratedDeriv n F) U :=
        differentiableOn_iteratedDeriv_open hU_open hF_U n
      have hRHS_diff : HasDerivAt
          (fun s : ℂ ↦ ((2 * (Real.pi : ℂ) * I) / (n.factorial : ℂ)) * iteratedDeriv n F s)
          (((2 * (Real.pi : ℂ) * I) / (n.factorial : ℂ)) * iteratedDeriv (n + 1) F w) w := by
        have hda := (hFk_diff.differentiableAt (hU_open.mem_nhds hw)).hasDerivAt
        rw [← iteratedDeriv_succ] at hda
        exact hda.const_mul _
      have hcongr : B n =ᶠ[𝓝 w]
          (fun s : ℂ ↦ ((2 * (Real.pi : ℂ) * I) / (n.factorial : ℂ)) * iteratedDeriv n F s) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hw) fun s hs ↦ ih s hs
      have heq_deriv : (n + 1 : ℂ) * B (n + 1) w =
          ((2 * (Real.pi : ℂ) * I) / (n.factorial : ℂ)) * iteratedDeriv (n + 1) F w :=
        hLHS.unique (hRHS_diff.congr_of_eventuallyEq hcongr)
      have hn1_ne : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
      have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      calc B (n + 1) w
          = (n + 1 : ℂ)⁻¹ * ((n + 1 : ℂ) * B (n + 1) w) := by
            rw [inv_mul_cancel_left₀ hn1_ne]
        _ = (n + 1 : ℂ)⁻¹ *
              (((2 * (Real.pi : ℂ) * I) / (n.factorial : ℂ)) * iteratedDeriv (n + 1) F w) := by
            rw [heq_deriv]
        _ = ((2 * (Real.pi : ℂ) * I) / (((n + 1).factorial : ℕ) : ℂ)) *
              iteratedDeriv (n + 1) F w := by
            rw [Nat.factorial_succ]
            push_cast
            field_simp [hn1_ne, hfac_ne]
  exact hind k z ⟨⟨hc, hd⟩, ⟨hu, hv⟩⟩

/-- **Finite-height counterclockwise rectangular Cauchy formula** for `iteratedDeriv k F z` on
`[c, d] × [-T, T]` for arbitrary `k : ℕ`. -/
theorem verticalStrip_rect_cauchy_iteratedDeriv_eq {F : ℂ → ℂ} {c d T : ℝ} {z : ℂ}
    (hcz : c < z.re) (hzd : z.re < d) (hT : |z.im| < T)
    (hF : ∀ w ∈ (Icc c d) ×ℂ (Icc (-T) T), DifferentiableAt ℂ F w) (k : ℕ) :
    iteratedDeriv k F z =
      -((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (I * ∫ y : ℝ in -T..T, (((↑c + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑c + ↑y * I)) +
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (I * ∫ y : ℝ in -T..T, (((↑d + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑d + ↑y * I)) +
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (∫ x : ℝ in c..d, (((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I)) -
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (∫ x : ℝ in c..d, (((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I)) := by
  have hu : -T < z.im := by linarith [neg_abs_le z.im]
  have hv : z.im < T := by linarith [le_abs_self z.im]
  have hrect := integral_boundary_rect_sub_pow_inv_mul hcz hzd hu hv hF k
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hcoeff : ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
      ((2 * (Real.pi : ℂ) * I) / (k.factorial : ℂ)) = 1 := by
    field_simp [h2piI, hfac]
  calc iteratedDeriv k F z
      = (((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
          ((2 * (Real.pi : ℂ) * I) / (k.factorial : ℂ))) * iteratedDeriv k F z := by
        rw [hcoeff, one_mul]
    _ = ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
          (((2 * (Real.pi : ℂ) * I) / (k.factorial : ℂ)) * iteratedDeriv k F z) := by ring
    _ = _ := by
        rw [← hrect]
        ring

/-- Finite-height counterclockwise rectangular Cauchy formula specialized to `s ↦ s ^ N * ϕ s`
on any closed substrip `Icc c d ⊆ S` (`S` open). -/
theorem verticalStrip_rect_cauchy_pow_mul_iteratedDeriv_eq {S : Set ℝ} (hS : IsOpen S)
    {c d T : ℝ} (hsub : Icc c d ⊆ S) {z : ℂ} (hcz : c < z.re) (hzd : z.re < d)
    (hT : |z.im| < T) (N k : ℕ) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet S)) :
    iteratedDeriv k (fun s : ℂ ↦ s ^ N * ϕ s) z =
      -((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (I * ∫ y : ℝ in -T..T,
          (((↑c + ↑y * I - z) ^ (k + 1))⁻¹) * ((↑c + ↑y * I) ^ N * ϕ (↑c + ↑y * I))) +
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (I * ∫ y : ℝ in -T..T,
          (((↑d + ↑y * I - z) ^ (k + 1))⁻¹) * ((↑d + ↑y * I) ^ N * ϕ (↑d + ↑y * I))) +
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (∫ x : ℝ in c..d,
          (((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * ((↑x + ↑(-T) * I) ^ N * ϕ (↑x + ↑(-T) * I))) -
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (∫ x : ℝ in c..d,
          (((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * ((↑x + ↑T * I) ^ N * ϕ (↑x + ↑T * I))) := by
  refine verticalStrip_rect_cauchy_iteratedDeriv_eq hcz hzd hT (fun w hw ↦ ?_) k
  have hwS : w ∈ verticalStripSet S := hsub hw.1
  exact ((differentiableOn_id.pow N).mul hϕ).differentiableAt
    ((isOpen_verticalStripSet hS).mem_nhds hwS)

private lemma intervalIntegrable_horiz_norm_pow_inv_mul {F : ℂ → ℂ} {c d y : ℝ} {z : ℂ}
    (hcd : c ≤ d) (hy : y ≠ z.im) (hF : ContinuousOn F (verticalStripSet (Icc c d))) (k : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ ‖(((↑x + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑y * I)‖) volume c d := by
  have hcont_line : ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) [[c, d]] := by
    rw [uIcc_of_le hcd]
    exact hF.comp (continuous_ofReal.add continuous_const).continuousOn
      fun x hx ↦ by simpa [mem_verticalStripSet_iff] using hx
  have hne : ∀ x ∈ [[c, d]], ((x : ℂ) + (y : ℂ) * I - z) ^ (k + 1) ≠ 0 := fun x _ ↦
    pow_ne_zero (k + 1) fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add, zero_im] at him
      exact hy (sub_eq_zero.mp him)
  have hcont_ker : ContinuousOn
      (fun x : ℝ ↦ (((x : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹) [[c, d]] :=
    (((continuous_ofReal.add continuous_const).sub continuous_const).pow (k + 1)).continuousOn.inv₀
      hne
  exact (hcont_ker.mul hcont_line).norm.intervalIntegrable

/-- **Horizontal contour norm bound on vertical strips**: for `c ≤ d`, `|z.im| < T`, `k : ℕ`,
and any `F` continuous on `verticalStripSet (Icc c d)` bounded by `M`, the sum of the two
horizontal contour norm integrals weighted by `k! / (2 * π)` is bounded by
`(k! * (d - c) * M / (2 * π)) * ((|T - z.im| ^ (k + 1))⁻¹ + (|-T - z.im| ^ (k + 1))⁻¹)`. -/
theorem norm_horiz_verticalStrip_cauchy_le {F : ℂ → ℂ} {c d T M : ℝ} {z : ℂ}
    (hcd : c ≤ d) (hT : |z.im| < T)
    (hF : ContinuousOn F (verticalStripSet (Icc c d)))
    (hM : ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M) (k : ℕ) :
    ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ x : ℝ in c..d,
          ‖(((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I)‖) +
      ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ x : ℝ in c..d,
          ‖(((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I)‖) ≤
      ((k.factorial : ℝ) * (d - c) * M / (2 * Real.pi)) *
        ((|T - z.im| ^ (k + 1))⁻¹ + (|-T - z.im| ^ (k + 1))⁻¹) := by
  have hneg_ne : -T ≠ z.im := by linarith [neg_abs_le z.im]
  have hpos_ne : T ≠ z.im := by linarith [le_abs_self z.im]
  have hline : ∀ (y : ℝ) (hy : y ≠ z.im),
      ∫ x : ℝ in c..d,
        ‖(((↑x + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑y * I)‖ ≤
        (|y - z.im| ^ (k + 1))⁻¹ * M * (d - c) := fun y hy ↦ by
    have hint := intervalIntegrable_horiz_norm_pow_inv_mul hcd hy hF k
    have hpt : ∀ x ∈ [[c, d]],
        ‖(((↑x + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑y * I)‖ ≤
          (|y - z.im| ^ (k + 1))⁻¹ * M := fun x hx ↦ by
      rw [uIcc_of_le hcd] at hx
      have hxcd : (x : ℂ) + (y : ℂ) * I ∈ verticalStripSet (Icc c d) := by
        simpa [mem_verticalStripSet_iff] using hx
      rw [norm_mul]
      exact mul_le_mul (norm_inv_pow_horiz_le hy k) (hM _ hxcd) (norm_nonneg _) (by positivity)
    have hmono := intervalIntegral.integral_mono_on hcd hint intervalIntegrable_const
      (fun x hx ↦ hpt x (uIcc_of_le hcd ▸ hx))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono.trans_eq (by ring)
  have hbot := hline (-T) hneg_ne
  have htop := hline T hpos_ne
  have hc_pos : 0 ≤ (k.factorial : ℝ) / (2 * Real.pi) := by positivity
  calc ((k.factorial : ℝ) / (2 * Real.pi)) *
          (∫ x : ℝ in c..d, ‖(((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I)‖) +
        ((k.factorial : ℝ) / (2 * Real.pi)) *
          (∫ x : ℝ in c..d, ‖(((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I)‖)
      ≤ ((k.factorial : ℝ) / (2 * Real.pi)) * ((|-T - z.im| ^ (k + 1))⁻¹ * M * (d - c)) +
          ((k.factorial : ℝ) / (2 * Real.pi)) * ((|T - z.im| ^ (k + 1))⁻¹ * M * (d - c)) :=
        add_le_add (mul_le_mul_of_nonneg_left hbot hc_pos) (mul_le_mul_of_nonneg_left htop hc_pos)
    _ = ((k.factorial : ℝ) * (d - c) * M / (2 * Real.pi)) *
          ((|T - z.im| ^ (k + 1))⁻¹ + (|-T - z.im| ^ (k + 1))⁻¹) := by ring

/-- Horizontal contour norm bound specialized to `s ↦ s ^ N * ϕ s` with the supremum constant
`k! * (d - c) * sSup {‖s ^ N * ϕ s‖ | s ∈ verticalStripSet (Icc c d)} / (2 * π)`. -/
theorem norm_horiz_verticalStrip_cauchy_pow_mul_le {S : Set ℝ}
    {c d T : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ S) {z : ℂ} (hT : |z.im| < T)
    (N k : ℕ) {ϕ : ℂ → ℂ} (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet S))
    (hbdd : BddAbove ((fun s : ℂ ↦ ‖s ^ N * ϕ s‖) '' verticalStripSet (Icc c d))) :
    ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ x : ℝ in c..d, ‖(((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) *
          ((↑x + ↑(-T) * I) ^ N * ϕ (↑x + ↑(-T) * I))‖) +
      ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ x : ℝ in c..d, ‖(((↑x + ↑T * I - z) ^ (k + 1))⁻¹) *
          ((↑x + ↑T * I) ^ N * ϕ (↑x + ↑T * I))‖) ≤
      ((k.factorial : ℝ) * (d - c) *
          sSup ((fun s : ℂ ↦ ‖s ^ N * ϕ s‖) '' verticalStripSet (Icc c d)) / (2 * Real.pi)) *
        ((|T - z.im| ^ (k + 1))⁻¹ + (|-T - z.im| ^ (k + 1))⁻¹) :=
  norm_horiz_verticalStrip_cauchy_le hcd hT
    (((continuousOn_id.pow N).mul hϕ.continuousOn).mono (verticalStripSet_mono hsub))
    (fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩) k

private lemma inv_pow_vertical_norm_le_inv_one_add_sq {σ : ℝ} {z : ℂ} (hσ : σ ≠ z.re)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (|σ - z.re| ^ (k + 1)) * (1 + (|σ - z.re|⁻¹ * (t - z.im)) ^ 2) ≤
      (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2) := by
  set δ : ℝ := |σ - z.re|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hσ)
  set base : ℝ := 1 + (δ⁻¹ * (t - z.im)) ^ 2
  have hbase_ge : 1 ≤ base := by
    have : 0 ≤ (δ⁻¹ * (t - z.im)) ^ 2 := sq_nonneg _
    linarith
  have hexp_ge : 1 ≤ ((k : ℝ) + 1) / 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hsq : |σ - z.re| ^ 2 + |t - z.im| ^ 2 = δ ^ 2 * base := by
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have hδ_sq : δ ^ 2 = (σ - z.re) ^ 2 := sq_abs (σ - z.re)
    simp only [base]
    rw [sq_abs, sq_abs, ← hδ_sq]
    field_simp [hδ_ne]
  have hδ_pow : (δ ^ 2) ^ (((k : ℝ) + 1) / 2) = δ ^ (k + 1) := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
    have harg : ((2 : ℕ) : ℝ) * (((k : ℝ) + 1) / 2) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [harg, Real.rpow_natCast]
  have hbase_rpow : base ≤ base ^ (((k : ℝ) + 1) / 2) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase_ge hexp_ge
  rw [hsq, Real.mul_rpow (sq_nonneg δ) (by positivity), hδ_pow]
  exact mul_le_mul_of_nonneg_left hbase_rpow (pow_nonneg hδ.le _)

/-- **Vertical-line integrability and explicit bound for `k ≥ 1` Cauchy kernels**: if `1 ≤ k`,
`σ ≠ z.re`, and `t ↦ F (σ + t * I)` is continuous and bounded by `M`, then both
`t ↦ ((σ + t * I - z) ^ (k + 1))⁻¹ * F (σ + t * I)` and its real norm denominator
`‖F (σ + t * I)‖ / (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)` are integrable on `ℝ`,
with integral bounded by `max M 0 * Real.pi / |σ - z.re| ^ k`. -/
theorem integrable_inv_pow_mul_vertical_of_bdd {σ M : ℝ} {z : ℂ} (hσ : σ ≠ z.re)
    {F : ℂ → ℂ} (hF : Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)))
    (hM : ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    Integrable
        (fun t : ℝ ↦ (((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((σ : ℂ) + (t : ℂ) * I))
        volume ∧
      Integrable
        (fun t : ℝ ↦ ‖F ((σ : ℂ) + (t : ℂ) * I)‖ /
          (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2))
        volume ∧
      ∫ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ /
          (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2) ≤
        max M 0 * Real.pi / |σ - z.re| ^ k := by
  set δ : ℝ := |σ - z.re|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hσ)
  set C : ℝ := max M 0 / δ ^ (k + 1)
  have hC : 0 ≤ C := div_nonneg (le_max_right M 0) (pow_nonneg hδ.le _)
  let g : ℝ → ℝ := fun t ↦ C * (1 + (δ⁻¹ * (t - z.im)) ^ 2)⁻¹
  have hg_int : Integrable g volume :=
    ((integrable_inv_one_add_mul_sq (inv_ne_zero hδ.ne')).comp_sub_right z.im).const_mul C
  have hg_integral : ∫ t : ℝ, g t = max M 0 * Real.pi / δ ^ k := by
    have hshift : ∫ t : ℝ, (1 + (δ⁻¹ * (t - z.im)) ^ 2)⁻¹ =
        ∫ u : ℝ, (1 + (δ⁻¹ * u) ^ 2)⁻¹ :=
      integral_sub_right_eq_self (μ := volume) (fun u : ℝ ↦ (1 + (δ⁻¹ * u) ^ 2)⁻¹) z.im
    rw [integral_const_mul, hshift, integral_univ_inv_one_add_mul_sq δ⁻¹,
      abs_of_pos (inv_pos.mpr hδ)]
    have hδ_ne : δ ≠ 0 := hδ.ne'
    simp only [C]
    rw [pow_succ']
    field_simp [hδ_ne]
  have hne_vert : ∀ t : ℝ, ((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1) ≠ 0 := fun t ↦
    pow_ne_zero (k + 1) fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at hre
      exact hσ (sub_eq_zero.mp hre)
  have hcont_c : Continuous
      (fun t : ℝ ↦ (((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((σ : ℂ) + (t : ℂ) * I)) :=
    (((continuous_const.add (continuous_ofReal.mul continuous_const)).sub
      continuous_const).pow (k + 1)).inv₀ hne_vert |>.mul hF
  have hnorm_eq : ∀ t : ℝ,
      ‖(((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((σ : ℂ) + (t : ℂ) * I)‖ =
        ‖F ((σ : ℂ) + (t : ℂ) * I)‖ /
          (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2) := fun t ↦ by
    rw [norm_mul, norm_inv, norm_pow_vertical_sub_eq, inv_mul_eq_div]
  have hpt : ∀ t : ℝ,
      ‖(((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((σ : ℂ) + (t : ℂ) * I)‖ ≤ g t := fun t ↦ by
    rw [hnorm_eq t]
    have hlow := inv_pow_vertical_norm_le_inv_one_add_sq hσ hk t
    have hpos_low : 0 < δ ^ (k + 1) * (1 + (δ⁻¹ * (t - z.im)) ^ 2) := by positivity
    have hdiv : ‖F ((σ : ℂ) + (t : ℂ) * I)‖ /
        (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2) ≤
        max M 0 / (δ ^ (k + 1) * (1 + (δ⁻¹ * (t - z.im)) ^ 2)) :=
      div_le_div₀ (le_max_right M 0) ((hM t).trans (le_max_left M 0)) hpos_low hlow
    have hg_eq : max M 0 / (δ ^ (k + 1) * (1 + (δ⁻¹ * (t - z.im)) ^ 2)) = g t := by
      simp only [g, C, div_eq_mul_inv, mul_inv]; ring
    exact hdiv.trans_eq hg_eq
  have hint_c : Integrable
      (fun t : ℝ ↦ (((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((σ : ℂ) + (t : ℂ) * I))
      volume :=
    hg_int.mono' hcont_c.aestronglyMeasurable (Eventually.of_forall hpt)
  have hint_r : Integrable
      (fun t : ℝ ↦ ‖F ((σ : ℂ) + (t : ℂ) * I)‖ /
        (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) volume :=
    hint_c.norm.congr (Eventually.of_forall hnorm_eq)
  have hmono : ∫ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * I)‖ /
      (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2) ≤ ∫ t : ℝ, g t :=
    integral_mono hint_r hg_int fun t ↦ by rw [← hnorm_eq t]; exact hpt t
  exact ⟨hint_c, hint_r, hmono.trans_eq hg_integral⟩

/-- **Arbitrary-order vertical-strip Cauchy integral formula** (`T → ∞`): for any `k : ℕ`,
`Icc c d ⊆ S` (`S` open), `c < z.re < d`, `F` holomorphic on `verticalStripSet S` and bounded on
`verticalStripSet (Icc c d)` with integrable boundary kernels, `iteratedDeriv k F z` equals
`(k! / (2π))` times the difference of the right and left vertical-line Cauchy integrals. -/
theorem verticalStrip_cauchy_iteratedDeriv_eq {S : Set ℝ} (hS : IsOpen S)
    {c d : ℝ} (hsub : Icc c d ⊆ S) {z : ℂ} (hcz : c < z.re) (hzd : z.re < d)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (verticalStripSet S))
    (hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M) (k : ℕ)
    (hint_c : Integrable
      (fun y : ℝ ↦ (((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((c : ℂ) + (y : ℂ) * I))
      volume)
    (hint_d : Integrable
      (fun y : ℝ ↦ (((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((d : ℂ) + (y : ℂ) * I))
      volume) :
    iteratedDeriv k F z = ((k.factorial : ℂ) / (2 * (Real.pi : ℂ))) *
      ((∫ y : ℝ, (((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((d : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, (((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((c : ℂ) + (y : ℂ) * I))) := by
  obtain ⟨M, hM⟩ := hbound
  have hcd : c ≤ d := (hcz.trans hzd).le
  have hcont_cd : ContinuousOn F (verticalStripSet (Icc c d)) :=
    hF.continuousOn.mono (verticalStripSet_mono hsub)
  let A : ℝ := (k.factorial : ℝ) * (d - c) * M / (2 * Real.pi)
  have hhoriz_zero : Tendsto (fun T : ℝ ↦
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (∫ x : ℝ in c..d, (((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I)) -
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (∫ x : ℝ in c..d, (((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun T : ℝ ↦ A * ((|T - z.im| ^ (k + 1))⁻¹ + (|-T - z.im| ^ (k + 1))⁻¹)) ?_ ?_
    · filter_upwards [eventually_gt_atTop |z.im|] with T hT
      have hcoeff_norm : ‖(k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)‖ =
          (k.factorial : ℝ) / (2 * Real.pi) := by
        rw [norm_div, Complex.norm_natCast, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one]
      have htri := norm_sub_le
        (((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
          (∫ x : ℝ in c..d, (((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I)))
        (((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
          (∫ x : ℝ in c..d, (((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I)))
      have h1 : ‖((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
          (∫ x : ℝ in c..d, (((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I))‖ ≤
          ((k.factorial : ℝ) / (2 * Real.pi)) *
            (∫ x : ℝ in c..d, ‖(((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I)‖) := by
        rw [norm_mul, hcoeff_norm]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hcd) (by positivity)
      have h2 : ‖((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
          (∫ x : ℝ in c..d, (((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I))‖ ≤
          ((k.factorial : ℝ) / (2 * Real.pi)) *
            (∫ x : ℝ in c..d, ‖(((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I)‖) := by
        rw [norm_mul, hcoeff_norm]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hcd) (by positivity)
      exact (htri.trans (add_le_add h1 h2)).trans
        (norm_horiz_verticalStrip_cauchy_le hcd hT hcont_cd hM k)
    · have ht1 : Tendsto (fun T : ℝ ↦ (|T - z.im| ^ (k + 1))⁻¹) atTop (𝓝 0) := by
        have hsub' : Tendsto (fun T : ℝ ↦ T - z.im) atTop atTop :=
          (tendsto_id.atTop_add tendsto_const_nhds).congr fun T ↦ (sub_eq_add_neg T z.im).symm
        have habs : Tendsto (fun T : ℝ ↦ |T - z.im|) atTop atTop :=
          tendsto_abs_atTop_atTop.comp hsub'
        exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp habs)
      have ht2 : Tendsto (fun T : ℝ ↦ (|-T - z.im| ^ (k + 1))⁻¹) atTop (𝓝 0) := by
        have hsub' : Tendsto (fun T : ℝ ↦ -T - z.im) atTop atBot :=
          (tendsto_neg_atTop_atBot.atBot_add tendsto_const_nhds).congr
            fun T ↦ (sub_eq_add_neg (-T) z.im).symm
        have habs : Tendsto (fun T : ℝ ↦ |-T - z.im|) atTop atTop :=
          tendsto_abs_atBot_atTop.comp hsub'
        exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp habs)
      simpa using (ht1.add ht2).const_mul A
  have hvert_d := (intervalIntegral_tendsto_integral hint_d tendsto_neg_atTop_atBot
    tendsto_id).const_mul ((k.factorial : ℂ) / (2 * (Real.pi : ℂ)))
  have hvert_c := (intervalIntegral_tendsto_integral hint_c tendsto_neg_atTop_atBot
    tendsto_id).const_mul ((k.factorial : ℂ) / (2 * (Real.pi : ℂ)))
  have htot := ((hvert_d.sub hvert_c).add hhoriz_zero)
  have hev : ∀ᶠ T : ℝ in atTop,
      ((k.factorial : ℂ) / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ in -T..T, (((↑d + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑d + ↑y * I)) -
        ((k.factorial : ℂ) / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ in -T..T, (((↑c + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑c + ↑y * I)) +
        (((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
            (∫ x : ℝ in c..d, (((↑x + ↑(-T) * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑(-T) * I)) -
          ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
            (∫ x : ℝ in c..d, (((↑x + ↑T * I - z) ^ (k + 1))⁻¹) * F (↑x + ↑T * I))) =
        iteratedDeriv k F z := by
    filter_upwards [eventually_gt_atTop |z.im|] with T hT
    have hrect := verticalStrip_rect_cauchy_iteratedDeriv_eq (F := F) hcz hzd hT
      (fun w hw ↦ hF.differentiableAt ((isOpen_verticalStripSet hS).mem_nhds (hsub hw.1))) k
    have hc_simp : -((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (I * ∫ y : ℝ in -T..T, (((↑c + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑c + ↑y * I)) =
        -((k.factorial : ℂ) / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ in -T..T, (((↑c + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑c + ↑y * I)) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
    have hd_simp : ((k.factorial : ℂ) / (2 * (Real.pi : ℂ) * I)) *
        (I * ∫ y : ℝ in -T..T, (((↑d + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑d + ↑y * I)) =
        ((k.factorial : ℂ) / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ in -T..T, (((↑d + ↑y * I - z) ^ (k + 1))⁻¹) * F (↑d + ↑y * I)) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
    rw [hc_simp, hd_simp] at hrect
    rw [hrect]
    ring
  have hlim := tendsto_nhds_unique (htot.congr' hev) tendsto_const_nhds
  rw [← hlim]
  ring

/-- **Higher-order vertical-line Cauchy derivative domination (`k ≥ 1`)**: if `F` is holomorphic on
`verticalStripSet S` (`S` open) and bounded on `verticalStripSet (Icc c d)` (`Icc c d ⊆ S`), then
for every `z` with `c < z.re < d` and every `1 ≤ k`, `‖iteratedDeriv k F z‖` is bounded by
`k! / (2π)` times the sum of the boundary vertical-line integrals with Euclidean denominator
`(|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ ((k + 1) / 2)`. -/
theorem norm_iteratedDeriv_le_verticalStrip_cauchy_integral_norm {S : Set ℝ} (hS : IsOpen S)
    {c d : ℝ} (hsub : Icc c d ⊆ S) {z : ℂ} (hcz : c < z.re) (hzd : z.re < d)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (verticalStripSet S))
    (hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedDeriv k F z‖ ≤
      ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ t : ℝ, ‖F ((c : ℂ) + (t : ℂ) * I)‖ /
          (|c - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) +
      ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ t : ℝ, ‖F ((d : ℂ) + (t : ℂ) * I)‖ /
          (|d - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) := by
  obtain ⟨M, hM⟩ := hbound
  have hcd : c ≤ d := (hcz.trans hzd).le
  have hcont_line : ∀ σ ∈ Icc c d, Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) :=
    fun σ hσ ↦ (hF.continuousOn.mono (verticalStripSet_mono hsub)).comp_continuous
      (continuous_const.add (continuous_ofReal.mul continuous_const))
      fun t ↦ by simpa [mem_verticalStripSet_iff] using hσ
  have hint_c := (integrable_inv_pow_mul_vertical_of_bdd hcz.ne
    (hcont_line c (left_mem_Icc.mpr hcd))
    (fun t ↦ hM _ (by simpa [mem_verticalStripSet_iff] using left_mem_Icc.mpr hcd)) hk).1
  have hint_d := (integrable_inv_pow_mul_vertical_of_bdd hzd.ne'
    (hcont_line d (right_mem_Icc.mpr hcd))
    (fun t ↦ hM _ (by simpa [mem_verticalStripSet_iff] using right_mem_Icc.mpr hcd)) hk).1
  have hform := verticalStrip_cauchy_iteratedDeriv_eq hS hsub hcz hzd hF ⟨M, hM⟩ k hint_c hint_d
  have hcoeff_norm : ‖(k.factorial : ℂ) / (2 * (Real.pi : ℂ))‖ =
      (k.factorial : ℝ) / (2 * Real.pi) := by
    rw [norm_div, Complex.norm_natCast, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_eq : ∀ (σ : ℝ) (t : ℝ),
      ‖(((σ : ℂ) + (t : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((σ : ℂ) + (t : ℂ) * I)‖ =
        ‖F ((σ : ℂ) + (t : ℂ) * I)‖ /
          (|σ - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2) := fun σ t ↦ by
    rw [norm_mul, norm_inv, norm_pow_vertical_sub_eq, inv_mul_eq_div]
  calc ‖iteratedDeriv k F z‖
      = ((k.factorial : ℝ) / (2 * Real.pi)) *
          ‖(∫ y : ℝ, (((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((d : ℂ) + (y : ℂ) * I)) -
            (∫ y : ℝ,
              (((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((c : ℂ) + (y : ℂ) * I))‖ := by
        rw [hform, norm_mul, hcoeff_norm]
    _ ≤ ((k.factorial : ℝ) / (2 * Real.pi)) *
          ((∫ y : ℝ,
              ‖(((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((c : ℂ) + (y : ℂ) * I)‖) +
            (∫ y : ℝ,
              ‖(((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ * F ((d : ℂ) + (y : ℂ) * I)‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ‖(∫ y : ℝ, (((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                F ((d : ℂ) + (y : ℂ) * I)) -
              (∫ y : ℝ, (((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                F ((c : ℂ) + (y : ℂ) * I))‖
            ≤ ‖∫ y : ℝ, (((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                  F ((d : ℂ) + (y : ℂ) * I)‖ +
                ‖∫ y : ℝ, (((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                  F ((c : ℂ) + (y : ℂ) * I)‖ :=
              norm_sub_le _ _
          _ ≤ (∫ y : ℝ, ‖(((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                  F ((d : ℂ) + (y : ℂ) * I)‖) +
                (∫ y : ℝ, ‖(((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                  F ((c : ℂ) + (y : ℂ) * I)‖) :=
              add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
          _ = (∫ y : ℝ, ‖(((c : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                  F ((c : ℂ) + (y : ℂ) * I)‖) +
                (∫ y : ℝ, ‖(((d : ℂ) + (y : ℂ) * I - z) ^ (k + 1))⁻¹ *
                  F ((d : ℂ) + (y : ℂ) * I)‖) :=
              add_comm _ _
    _ = ((k.factorial : ℝ) / (2 * Real.pi)) *
          (∫ t : ℝ, ‖F ((c : ℂ) + (t : ℂ) * I)‖ /
            (|c - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) +
        ((k.factorial : ℝ) / (2 * Real.pi)) *
          (∫ t : ℝ, ‖F ((d : ℂ) + (t : ℂ) * I)‖ /
            (|d - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) := by
        simp_rw [hnorm_eq, mul_add]

/-- **Higher-order vertical-line Cauchy derivative domination (`k ≥ 1`) for `s ^ N * ϕ s`**:
if `ϕ` is holomorphic on `verticalStripSet S` (`S` open) and `s ^ N * ϕ s` is bounded on
`verticalStripSet (Icc c d)` (`Icc c d ⊆ S`), then for every `z` with `c < z.re < d` and `1 ≤ k`,
`‖iteratedDeriv k (fun s ↦ s ^ N * ϕ s) z‖` is bounded by `k! / (2π)` times the sum of the two
boundary vertical-line integrals. -/
theorem norm_iteratedDeriv_pow_mul_le_verticalStrip_cauchy {S : Set ℝ} (hS : IsOpen S)
    {c d : ℝ} (hsub : Icc c d ⊆ S) {z : ℂ} (hcz : c < z.re) (hzd : z.re < d)
    (N : ℕ) {ϕ : ℂ → ℂ} (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet S))
    (hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ϕ s‖ ≤ M)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedDeriv k (fun s : ℂ ↦ s ^ N * ϕ s) z‖ ≤
      ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ t : ℝ, ‖(c : ℂ) + (t : ℂ) * I‖ ^ N * ‖ϕ ((c : ℂ) + (t : ℂ) * I)‖ /
          (|c - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) +
      ((k.factorial : ℝ) / (2 * Real.pi)) *
        (∫ t : ℝ, ‖(d : ℂ) + (t : ℂ) * I‖ ^ N * ‖ϕ ((d : ℂ) + (t : ℂ) * I)‖ /
          (|d - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) := by
  have hF : DifferentiableOn ℂ (fun s : ℂ ↦ s ^ N * ϕ s) (verticalStripSet S) :=
    (differentiableOn_id.pow N).mul hϕ
  simpa only [norm_mul, norm_pow] using
    norm_iteratedDeriv_le_verticalStrip_cauchy_integral_norm hS hsub hcz hzd hF hbound hk

/-- Uniform `z`-independent derivative estimate on `verticalStripSet (Icc (c + ε) (d - ε))`
deduced directly from the `k ≥ 1` vertical-line Cauchy domination. -/
theorem norm_iteratedDeriv_le_of_verticalStrip_cauchy {S : Set ℝ} (hS : IsOpen S)
    {c d ε M : ℝ} (hsub : Icc c d ⊆ S) (hε : 0 < ε)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (verticalStripSet S))
    (hM : ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ verticalStripSet (Icc (c + ε) (d - ε))) :
    ‖iteratedDeriv k F z‖ ≤ (k.factorial : ℝ) * max M 0 / ε ^ k := by
  have hcz : c < z.re := by linarith [hz.1]
  have hzd : z.re < d := by linarith [hz.2]
  have hcd : c ≤ d := (hcz.trans hzd).le
  have hcont_line : ∀ σ ∈ Icc c d, Continuous (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) :=
    fun σ hσ ↦ (hF.continuousOn.mono (verticalStripSet_mono hsub)).comp_continuous
      (continuous_const.add (continuous_ofReal.mul continuous_const))
      fun t ↦ by simpa [mem_verticalStripSet_iff] using hσ
  have hc_int := (integrable_inv_pow_mul_vertical_of_bdd hcz.ne
    (hcont_line c (left_mem_Icc.mpr hcd))
    (fun t ↦ hM _ (by simpa [mem_verticalStripSet_iff] using left_mem_Icc.mpr hcd)) hk).2.2
  have hd_int := (integrable_inv_pow_mul_vertical_of_bdd hzd.ne'
    (hcont_line d (right_mem_Icc.mpr hcd))
    (fun t ↦ hM _ (by simpa [mem_verticalStripSet_iff] using right_mem_Icc.mpr hcd)) hk).2.2
  have hεc : ε ≤ |c - z.re| := by
    rw [abs_of_neg (sub_neg.mpr hcz)]; linarith [hz.1]
  have hεd : ε ≤ |d - z.re| := by
    rw [abs_of_pos (sub_pos.mpr hzd)]; linarith [hz.2]
  have hbc : max M 0 * Real.pi / |c - z.re| ^ k ≤ max M 0 * Real.pi / ε ^ k :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hε k)
      (pow_le_pow_left₀ hε.le hεc k)
  have hbd : max M 0 * Real.pi / |d - z.re| ^ k ≤ max M 0 * Real.pi / ε ^ k :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hε k)
      (pow_le_pow_left₀ hε.le hεd k)
  have hc_pos : 0 ≤ (k.factorial : ℝ) / (2 * Real.pi) := by positivity
  calc ‖iteratedDeriv k F z‖
      ≤ ((k.factorial : ℝ) / (2 * Real.pi)) *
          (∫ t : ℝ, ‖F ((c : ℂ) + (t : ℂ) * I)‖ /
            (|c - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) +
        ((k.factorial : ℝ) / (2 * Real.pi)) *
          (∫ t : ℝ, ‖F ((d : ℂ) + (t : ℂ) * I)‖ /
            (|d - z.re| ^ 2 + |t - z.im| ^ 2) ^ (((k : ℝ) + 1) / 2)) :=
        norm_iteratedDeriv_le_verticalStrip_cauchy_integral_norm hS hsub hcz hzd hF ⟨M, hM⟩ hk
    _ ≤ ((k.factorial : ℝ) / (2 * Real.pi)) * (max M 0 * Real.pi / ε ^ k) +
        ((k.factorial : ℝ) / (2 * Real.pi)) * (max M 0 * Real.pi / ε ^ k) :=
        add_le_add (mul_le_mul_of_nonneg_left (hc_int.trans hbc) hc_pos)
          (mul_le_mul_of_nonneg_left (hd_int.trans hbd) hc_pos)
    _ = (k.factorial : ℝ) * max M 0 / ε ^ k := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
        ring

/-! ### Quantitative Cauchy derivative bounds on vertical strips -/

private lemma closedBall_subset_verticalStrip_Ioo {a b r : ℝ} {z : ℂ}
    (hra : r < z.re - a) (hrb : r < b - z.re) :
    closedBall z r ⊆ verticalStripSet (Ioo a b) := by
  intro w hw
  have hre : |w.re - z.re| ≤ r := by
    have h1 := abs_re_le_norm (w - z)
    rw [sub_re] at h1
    exact h1.trans (by simpa [Complex.dist_eq] using mem_closedBall.mp hw)
  rcases abs_le.mp hre with ⟨hl, hu⟩
  exact ⟨by linarith, by linarith⟩

/-- **Circle Cauchy derivative estimate on an open vertical strip**: if `F` is holomorphic and
bounded by `M` on `verticalStripSet (Ioo a b)`, then at every `z` with `0 < r < min (z.re - a)
(b - z.re)`, `‖iteratedDeriv k F z‖ ≤ k! * M / r ^ k`. -/
theorem norm_iteratedDeriv_le_of_bdd_verticalStrip {a b r M : ℝ} {z : ℂ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStripSet (Ioo a b)))
    (hM : ∀ s ∈ verticalStripSet (Ioo a b), ‖F s‖ ≤ M)
    (hr : 0 < r) (hra : r < z.re - a) (hrb : r < b - z.re) (k : ℕ) :
    ‖iteratedDeriv k F z‖ ≤ (k.factorial : ℝ) * M / r ^ k := by
  have hsub : closedBall z r ⊆ verticalStripSet (Ioo a b) :=
    closedBall_subset_verticalStrip_Ioo hra hrb
  have hci := (hF.mono hsub).circleIntegral_one_div_sub_center_pow_smul hr k
  have hnorm_ci : ‖∮ w in C(z, r), (1 / (w - z) ^ (k + 1)) • F w‖ ≤
      2 * Real.pi * r * (M / r ^ (k + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hdist : ‖w - z‖ = r := by simpa [Complex.dist_eq] using mem_sphere.mp hw
    have hw_mem : w ∈ verticalStripSet (Ioo a b) := hsub (sphere_subset_closedBall hw)
    rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hdist, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hM w hw_mem) (pow_nonneg hr.le _)
  rw [hci, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one,
    Complex.norm_natCast] at hnorm_ci
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrk_pos : (0 : ℝ) < r ^ k := pow_pos hr k
  have hrk1 : r ^ (k + 1) = r * r ^ k := by ring
  rw [hrk1] at hnorm_ci
  have hsimp : 2 * Real.pi * r * (M / (r * r ^ k)) = 2 * Real.pi * (M / r ^ k) := by
    field_simp [hr.ne', hrk_pos.ne']
  rw [hsimp] at hnorm_ci
  have hmul : 2 * Real.pi / (k.factorial : ℝ) * ‖iteratedDeriv k F z‖ ≤
      2 * Real.pi / (k.factorial : ℝ) * ((k.factorial : ℝ) * M / r ^ k) := by
    calc 2 * Real.pi / (k.factorial : ℝ) * ‖iteratedDeriv k F z‖
        ≤ 2 * Real.pi * (M / r ^ k) := hnorm_ci
      _ = 2 * Real.pi / (k.factorial : ℝ) * ((k.factorial : ℝ) * M / r ^ k) := by
          field_simp [hfac_pos.ne']
  exact le_of_mul_le_mul_left hmul (div_pos h2pi_pos hfac_pos)

/-- Uniform Cauchy derivative estimate on `Icc c d` inside an open strip `Ioo a b`:
if `a < c`, `d < b`, and `0 < r < min (c - a) (b - d)`, then `‖iteratedDeriv k F z‖ ≤ k! * M / r^k`
for every `z ∈ verticalStripSet (Icc c d)`. -/
theorem norm_iteratedDeriv_le_of_bdd_verticalStrip_Icc {a c d b r M : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStripSet (Ioo a b)))
    (hM : ∀ s ∈ verticalStripSet (Ioo a b), ‖F s‖ ≤ M)
    (hr : 0 < r) (hrc : r < c - a) (hrd : r < b - d) (k : ℕ)
    {z : ℂ} (hz : z ∈ verticalStripSet (Icc c d)) :
    ‖iteratedDeriv k F z‖ ≤ (k.factorial : ℝ) * M / r ^ k :=
  norm_iteratedDeriv_le_of_bdd_verticalStrip hF hM hr
    (hrc.trans_le (sub_le_sub_right hz.1 a))
    (hrd.trans_le (sub_le_sub_left hz.2 b)) k

/-- Quantitative polynomial-weighted derivative bound on a closed substrip: if `ϕ` is holomorphic on
`verticalStripSet (Ioo a b)` and `‖w ^ j * ϕ w‖ ≤ M j` for `0 ≤ j ≤ N`, then for every
`z ∈ verticalStripSet (Icc c d)` and `0 < r < min (c - a) (b - d)`,
`‖z ^ N * iteratedDeriv k ϕ z‖ ≤ (k! / r ^ k) * ∑ j ≤ N, C(N, j) * r ^ (N - j) * M j`. -/
theorem norm_pow_mul_iteratedDeriv_le_of_bdd_verticalStrip {a c d b r : ℝ} {N k : ℕ}
    {ϕ : ℂ → ℂ} {M : ℕ → ℝ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet (Ioo a b)))
    (hM : ∀ j ≤ N, ∀ w ∈ verticalStripSet (Ioo a b), ‖w ^ j * ϕ w‖ ≤ M j)
    (hr : 0 < r) (hrc : r < c - a) (hrd : r < b - d)
    {z : ℂ} (hz : z ∈ verticalStripSet (Icc c d)) :
    ‖z ^ N * iteratedDeriv k ϕ z‖ ≤
      ((k.factorial : ℝ) / r ^ k) *
        ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * M j := by
  have hra : r < z.re - a := hrc.trans_le (sub_le_sub_right hz.1 a)
  have hrb : r < b - z.re := hrd.trans_le (sub_le_sub_left hz.2 b)
  have hsub : closedBall z r ⊆ verticalStripSet (Ioo a b) :=
    closedBall_subset_verticalStrip_Ioo hra hrb
  have hci := (hϕ.mono hsub).circleIntegral_one_div_sub_center_pow_smul hr k
  set B : ℝ := ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * M j
  have hzw : ∀ w ∈ sphere z r, ‖z ^ N * ϕ w‖ ≤ B := fun w hw ↦ by
    have hdist : ‖w - z‖ = r := by simpa [Complex.dist_eq] using mem_sphere.mp hw
    have hw_mem : w ∈ verticalStripSet (Ioo a b) := hsub (sphere_subset_closedBall hw)
    have hnorm_z : ‖z‖ ≤ ‖w‖ + r := by
      calc ‖z‖ = ‖w - (w - z)‖ := by ring_nf
        _ ≤ ‖w‖ + ‖w - z‖ := norm_sub_le w (w - z)
        _ = ‖w‖ + r := by rw [hdist]
    have hpow : ‖z‖ ^ N ≤
        ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * ‖w‖ ^ j := by
      calc ‖z‖ ^ N ≤ (‖w‖ + r) ^ N := pow_le_pow_left₀ (norm_nonneg z) hnorm_z N
        _ = ∑ j ∈ Finset.range (N + 1), ‖w‖ ^ j * r ^ (N - j) * (N.choose j : ℝ) := add_pow ‖w‖ r N
        _ = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * ‖w‖ ^ j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    calc ‖z ^ N * ϕ w‖ = ‖z‖ ^ N * ‖ϕ w‖ := by rw [norm_mul, norm_pow]
      _ ≤ (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * ‖w‖ ^ j) * ‖ϕ w‖ :=
          mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * r ^ (N - j) * ‖w ^ j * ϕ w‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_pow]; ring
      _ ≤ B := Finset.sum_le_sum fun j hj ↦ by
          have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_left (hM j hjN w hw_mem)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _))
  have hmul_ci : ∮ w in C(z, r), (1 / (w - z) ^ (k + 1)) • (z ^ N * ϕ w) =
      (2 * (Real.pi : ℂ) * I / (k.factorial : ℂ)) * (z ^ N * iteratedDeriv k ϕ z) := by
    have hconst := circleIntegral.integral_const_mul (z ^ N)
      (f := fun w ↦ (1 / (w - z) ^ (k + 1)) • ϕ w) (c := z) (R := r)
    have heq : (fun w ↦ (1 / (w - z) ^ (k + 1)) • (z ^ N * ϕ w)) =
        fun w ↦ z ^ N * ((1 / (w - z) ^ (k + 1)) • ϕ w) := by
      ext w; simp only [smul_eq_mul]; ring
    rw [heq, hconst, hci, smul_eq_mul]
    ring
  have hnorm_ci : ‖∮ w in C(z, r), (1 / (w - z) ^ (k + 1)) • (z ^ N * ϕ w)‖ ≤
      2 * Real.pi * r * (B / r ^ (k + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hdist : ‖w - z‖ = r := by simpa [Complex.dist_eq] using mem_sphere.mp hw
    rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hdist, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hzw w hw) (pow_nonneg hr.le _)
  rw [hmul_ci, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one,
    Complex.norm_natCast] at hnorm_ci
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hrk_pos : (0 : ℝ) < r ^ k := pow_pos hr k
  have hrk1 : r ^ (k + 1) = r * r ^ k := by ring
  rw [hrk1] at hnorm_ci
  have hsimp : 2 * Real.pi * r * (B / (r * r ^ k)) = 2 * Real.pi * (B / r ^ k) := by
    field_simp [hr.ne', hrk_pos.ne']
  rw [hsimp] at hnorm_ci
  have hmul : 2 * Real.pi / (k.factorial : ℝ) * ‖z ^ N * iteratedDeriv k ϕ z‖ ≤
      2 * Real.pi / (k.factorial : ℝ) * ((k.factorial : ℝ) / r ^ k * B) := by
    calc 2 * Real.pi / (k.factorial : ℝ) * ‖z ^ N * iteratedDeriv k ϕ z‖
        ≤ 2 * Real.pi * (B / r ^ k) := hnorm_ci
      _ = 2 * Real.pi / (k.factorial : ℝ) * ((k.factorial : ℝ) / r ^ k * B) := by
          field_simp [hfac_pos.ne', hrk_pos.ne']
  exact le_of_mul_le_mul_left hmul (div_pos h2pi_pos hfac_pos)

/-! ### Boundedness of higher derivatives on vertical substrips -/

private lemma exists_expanded_Icc_subset {S : Set ℝ} (hS : IsOpen S) {c d : ℝ}
    (hcd : c ≤ d) (hsub : Icc c d ⊆ S) :
    ∃ ε > 0, Icc (c - ε) (d + ε) ⊆ S := by
  have hc : c ∈ S := hsub (left_mem_Icc.mpr hcd)
  have hd : d ∈ S := hsub (right_mem_Icc.mpr hcd)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hS c hc
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hS d hd
  refine ⟨min (ε₁ / 2) (ε₂ / 2), lt_min (half_pos hε₁) (half_pos hε₂), fun x hx ↦ ?_⟩
  rcases lt_or_ge x c with hxc | hcx
  · refine hball₁ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxc)]
    have : c - min (ε₁ / 2) (ε₂ / 2) ≤ x := hx.1
    linarith [min_le_left (ε₁ / 2) (ε₂ / 2)]
  · rcases le_or_gt x d with hxd | hdx
    · exact hsub ⟨hcx, hxd⟩
    · refine hball₂ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hdx)]
      have : x ≤ d + min (ε₁ / 2) (ε₂ / 2) := hx.2
      linarith [min_le_right (ε₁ / 2) (ε₂ / 2)]

/-- If `F` is holomorphic on `verticalStripSet S` (for open `S ⊆ ℝ`) and bounded on every closed
substrip `verticalStripSet (Icc c d)` with `Icc c d ⊆ S`, then every iterated derivative
`iteratedDeriv k F` is also bounded on every such closed substrip. -/
theorem exists_norm_iteratedDeriv_le_verticalStrip {S : Set ℝ} (hS : IsOpen S) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (verticalStripSet S))
    (hbdd : ∀ c d : ℝ, Icc c d ⊆ S → ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖F s‖ ≤ M)
    (k : ℕ) {c d : ℝ} (hsub : Icc c d ⊆ S) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖iteratedDeriv k F s‖ ≤ M := by
  by_cases hcd : c ≤ d
  · obtain ⟨ε, hε, hexp⟩ := exists_expanded_Icc_subset hS hcd hsub
    obtain ⟨M, hM⟩ := hbdd (c - ε) (d + ε) hexp
    refine ⟨(k.factorial : ℝ) * max M 0 / (ε / 2) ^ k, fun z hz ↦ ?_⟩
    have hIoo_sub : Ioo (c - ε) (d + ε) ⊆ S := Ioo_subset_Icc_self.trans hexp
    exact norm_iteratedDeriv_le_of_bdd_verticalStrip_Icc
      (hF.mono (verticalStripSet_mono hIoo_sub))
      (fun s hs ↦ (hM s (verticalStripSet_mono Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
      (half_pos hε) (by linarith) (by linarith) k hz
  · refine ⟨0, fun s hs ↦ ?_⟩
    exact absurd (hs.1.trans hs.2) hcd

private lemma bdd_lower_pow_of_bdd_pow_verticalStrip {S : Set ℝ} {N m : ℕ}
    {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ (verticalStripSet S))
    {c d : ℝ} (hsub : Icc c d ⊆ S)
    (hM : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ψ s‖ ≤ M) :
    ∃ M' : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ (N - m) * ψ s‖ ≤ M' := by
  obtain ⟨M, hM⟩ := hM
  have hcomp : IsCompact (Icc c d ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have hsub_strip : Icc c d ×ℂ Icc (-1 : ℝ) 1 ⊆ verticalStripSet S :=
    fun s hs ↦ hsub hs.1
  have hcont : ContinuousOn (fun s : ℂ ↦ ‖s ^ (N - m) * ψ s‖) (Icc c d ×ℂ Icc (-1 : ℝ) 1) :=
    ((continuousOn_id.pow (N - m)).mul (hψ.mono hsub_strip)).norm
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max M K, fun s hs ↦ ?_⟩
  by_cases hs1 : 1 ≤ ‖s‖
  · have hpow_le : ‖s‖ ^ (N - m) ≤ ‖s‖ ^ N := pow_le_pow_right₀ hs1 (Nat.sub_le N m)
    calc ‖s ^ (N - m) * ψ s‖ = ‖s‖ ^ (N - m) * ‖ψ s‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖s‖ ^ N * ‖ψ s‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = ‖s ^ N * ψ s‖ := by rw [norm_mul, norm_pow]
      _ ≤ M := hM s hs
      _ ≤ max M K := le_max_left _ _
  · push Not at hs1
    have him : s.im ∈ Icc (-1 : ℝ) 1 := by
      have habs : |s.im| ≤ 1 := (abs_im_le_norm s).trans hs1.le
      exact abs_le.mp habs
    have hmem : s ∈ Icc c d ×ℂ Icc (-1 : ℝ) 1 := ⟨hs, him⟩
    have hle := hK s hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_right _ _)

/-- **Vertical-strip derivative stability for polynomial-weighted holomorphic functions** (general
open base set `S ⊆ ℝ`): if `ϕ` is holomorphic on `verticalStripSet S` and `s ^ N * ϕ s` is bounded
on every closed substrip `verticalStripSet (Icc c d)` with `Icc c d ⊆ S`, then for every `k : ℕ`,
`s ^ N * iteratedDeriv k ϕ s` is bounded on every such closed substrip. -/
theorem bdd_pow_mul_iteratedDeriv_of_bdd_pow_mul {S : Set ℝ} (hS : IsOpen S) (N : ℕ) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet S))
    (hbdd : ∀ c d : ℝ, Icc c d ⊆ S → ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ϕ s‖ ≤ M)
    (k : ℕ) {c d : ℝ} (hsub : Icc c d ⊆ S) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M := by
  induction k using Nat.strongRecOn generalizing c d with
  | ind k ih =>
    have hF_diff : DifferentiableOn ℂ (fun s : ℂ ↦ s ^ N * ϕ s) (verticalStripSet S) :=
      (differentiableOn_id.pow N).mul hϕ
    obtain ⟨M_top, hM_top⟩ := exists_norm_iteratedDeriv_le_verticalStrip hS hF_diff hbdd k hsub
    have hterm_bdd : ∀ i ∈ Finset.Ico 1 (k + 1),
        ∃ B : ℝ, ∀ s ∈ verticalStripSet (Icc c d),
          ‖(k.choose i : ℂ) * iteratedDeriv i (· ^ N) s * iteratedDeriv (k - i) ϕ s‖ ≤ B := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      have hlt : k - i < k := Nat.sub_lt (by omega) (by omega)
      have hsub_ih := ih (k - i) hlt hsub
      have hcont_deriv : ContinuousOn (iteratedDeriv (k - i) ϕ) (verticalStripSet S) :=
        (differentiableOn_iteratedDeriv_open (isOpen_verticalStripSet hS) hϕ (k - i)).continuousOn
      obtain ⟨B₀, hB₀⟩ := bdd_lower_pow_of_bdd_pow_verticalStrip (m := i) hcont_deriv hsub hsub_ih
      refine ⟨(k.choose i : ℝ) * (N.descFactorial i : ℝ) * max B₀ 0, fun s hs ↦ ?_⟩
      rw [iteratedDeriv_pow]
      calc ‖(k.choose i : ℂ) * ((N.descFactorial i : ℂ) * s ^ (N - i)) *
              iteratedDeriv (k - i) ϕ s‖
          = (k.choose i : ℝ) * (N.descFactorial i : ℝ) *
              ‖s ^ (N - i) * iteratedDeriv (k - i) ϕ s‖ := by
            rw [show (k.choose i : ℂ) * ((N.descFactorial i : ℂ) * s ^ (N - i)) *
                iteratedDeriv (k - i) ϕ s =
              ((k.choose i : ℂ) * (N.descFactorial i : ℂ)) *
                (s ^ (N - i) * iteratedDeriv (k - i) ϕ s) by ring,
              norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ (k.choose i : ℝ) * (N.descFactorial i : ℝ) * max B₀ 0 :=
            mul_le_mul_of_nonneg_left ((hB₀ s hs).trans (le_max_left _ _)) (by positivity)
    choose B hB using hterm_bdd
    refine ⟨max M_top 0 + ∑ i ∈ Finset.Ico 1 (k + 1),
        if hi : i ∈ Finset.Ico 1 (k + 1) then B i hi else 0, fun s hs ↦ ?_⟩
    have hsS : s ∈ verticalStripSet S := verticalStripSet_mono hsub hs
    have hnhds : verticalStripSet S ∈ 𝓝 s := (isOpen_verticalStripSet hS).mem_nhds hsS
    have hcd_pow : ContDiffAt ℂ k (fun w : ℂ ↦ w ^ N) s := (contDiff_id.pow N).contDiffAt
    have hcd_phi : ContDiffAt ℂ k ϕ s :=
      ((hϕ.contDiffOn (isOpen_verticalStripSet hS) (n := ⊤)).contDiffAt hnhds).of_le (by simp)
    have hleib : iteratedDeriv k (fun w : ℂ ↦ w ^ N * ϕ w) s =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) * iteratedDeriv i (· ^ N) s * iteratedDeriv (k - i) ϕ s := by
      simpa [Pi.mul_def] using iteratedDeriv_mul hcd_pow hcd_phi
    have hsplit : ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) * iteratedDeriv i (· ^ N) s * iteratedDeriv (k - i) ϕ s =
        s ^ N * iteratedDeriv k ϕ s +
          ∑ i ∈ Finset.Ico 1 (k + 1),
            (k.choose i : ℂ) * iteratedDeriv i (· ^ N) s * iteratedDeriv (k - i) ϕ s := by
      have h0 : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp
    have heq : s ^ N * iteratedDeriv k ϕ s =
        iteratedDeriv k (fun w : ℂ ↦ w ^ N * ϕ w) s -
          ∑ i ∈ Finset.Ico 1 (k + 1),
            (k.choose i : ℂ) * iteratedDeriv i (· ^ N) s * iteratedDeriv (k - i) ϕ s := by
      rw [hleib, hsplit]; ring
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ((hM_top s hs).trans (le_max_left _ _)) ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    simpa [hi] using hB i hi s hs

/-- Bounded-open-interval specialization: if `ϕ` is holomorphic on `verticalStripSet (Ioo a b)`
and `s ^ N * ϕ s` is bounded on `verticalStripSet (Ioo c d)` for every nonempty open interval
`Ioo c d` with `closure (Ioo c d) ⊆ Ioo a b`, then for every `k : ℕ`,
`s ^ N * iteratedDeriv k ϕ s` satisfies the same condition. -/
theorem bdd_pow_mul_iteratedDeriv_Ioo {a b : ℝ} (N : ℕ) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet (Ioo a b)))
    (hbdd : ∀ c d : ℝ, c < d → closure (Ioo c d) ⊆ Ioo a b →
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Ioo c d), ‖s ^ N * ϕ s‖ ≤ M)
    (k : ℕ) {c d : ℝ} (hcd : c < d) (hcl : closure (Ioo c d) ⊆ Ioo a b) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet (Ioo c d), ‖s ^ N * iteratedDeriv k ϕ s‖ ≤ M := by
  have hbdd_Icc : ∀ c' d' : ℝ, Icc c' d' ⊆ Ioo a b →
      ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c' d'), ‖s ^ N * ϕ s‖ ≤ M := by
    intro c' d' hsub
    by_cases hle : c' ≤ d'
    · obtain ⟨ε, hε, hexp⟩ := exists_expanded_Icc_subset isOpen_Ioo hle hsub
      have hlt : c' - ε < d' + ε := by linarith
      have hcl' : closure (Ioo (c' - ε) (d' + ε)) ⊆ Ioo a b := by
        rw [closure_Ioo hlt.ne]; exact hexp
      obtain ⟨M, hM⟩ := hbdd (c' - ε) (d' + ε) hlt hcl'
      exact ⟨M, fun s hs ↦ hM s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
    · exact ⟨0, fun s hs ↦ absurd (hs.1.trans hs.2) hle⟩
  have hsub_cd : Icc c d ⊆ Ioo a b := by rwa [closure_Ioo hcd.ne] at hcl
  obtain ⟨M, hM⟩ := bdd_pow_mul_iteratedDeriv_of_bdd_pow_mul isOpen_Ioo N hϕ hbdd_Icc k hsub_cd
  exact ⟨M, fun s hs ↦ hM s (Ioo_subset_Icc_self hs)⟩

/-! ### Smoothness and iterated derivatives along vertical lines -/

/-- A function holomorphic on `verticalStripSet S` (for open `S ⊆ ℝ`) restricts to a `C^∞` real
function along every vertical line `t ↦ ϕ (a + t * I)` with `a ∈ S`. -/
theorem contDiff_verticalSlice {S : Set ℝ} (hS : IsOpen S) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet S)) {a : ℝ} (ha : a ∈ S) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ϕ ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hcd_C : ContDiffOn ℂ (⊤ : ℕ∞) ϕ (verticalStripSet S) :=
    hϕ.contDiffOn (isOpen_verticalStripSet hS)
  have hcd_R : ContDiffOn ℝ (⊤ : ℕ∞) ϕ (verticalStripSet S) := hcd_C.restrict_scalars ℝ
  have hline : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * Complex.I) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  have hmem : (a : ℂ) + (t : ℂ) * Complex.I ∈ verticalStripSet S := by simp [ha]
  have hϕ_at : ContDiffAt ℝ (⊤ : ℕ∞) ϕ ((a : ℂ) + (t : ℂ) * Complex.I) :=
    hcd_R.contDiffAt ((isOpen_verticalStripSet hS).mem_nhds hmem)
  exact hϕ_at.comp t hline.contDiffAt

/-- Iterated real derivatives along a vertical line equal `I ^ k` times the complex iterated
derivatives: `∂_t^k (ϕ (a + t * I)) = I ^ k * ∂_s^k ϕ (a + t * I)`. -/
theorem iteratedDeriv_verticalSlice {S : Set ℝ} (hS : IsOpen S) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet S)) {a : ℝ} (ha : a ∈ S) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ ϕ ((a : ℂ) + (u : ℂ) * Complex.I)) t =
      Complex.I ^ k * iteratedDeriv k ϕ ((a : ℂ) + (t : ℂ) * Complex.I) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun u : ℝ ↦ ϕ ((a : ℂ) + (u : ℂ) * Complex.I)) =
        fun u : ℝ ↦ Complex.I ^ k * iteratedDeriv k ϕ ((a : ℂ) + (u : ℂ) * Complex.I) :=
      funext ih
    rw [hfun]
    have hdiff_k : DifferentiableOn ℂ (iteratedDeriv k ϕ) (verticalStripSet S) :=
      differentiableOn_iteratedDeriv_open (isOpen_verticalStripSet hS) hϕ k
    have hmem : (a : ℂ) + (t : ℂ) * Complex.I ∈ verticalStripSet S := by simp [ha]
    have hda : HasDerivAt (iteratedDeriv k ϕ)
        (deriv (iteratedDeriv k ϕ) ((a : ℂ) + (t : ℂ) * Complex.I))
        ((a : ℂ) + (t : ℂ) * Complex.I) :=
      (hdiff_k.differentiableAt ((isOpen_verticalStripSet hS).mem_nhds hmem)).hasDerivAt
    have hline : HasDerivAt (fun u : ℝ ↦ (a : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * Complex.I) Complex.I t := by
        simpa [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact h1.const_add (a : ℂ)
    have hcomp : HasDerivAt (fun u : ℝ ↦ iteratedDeriv k ϕ ((a : ℂ) + (u : ℂ) * Complex.I))
        (Complex.I * deriv (iteratedDeriv k ϕ) ((a : ℂ) + (t : ℂ) * Complex.I)) t := by
      have hfd := (hda.hasFDerivAt.restrictScalars ℝ).comp t hline.hasFDerivAt
      simpa [Function.comp_def] using hfd.hasDerivAt
    have hmul := hcomp.const_mul (Complex.I ^ k)
    rw [hmul.deriv, ← iteratedDeriv_succ, pow_succ]
    ring

/-- The norm of the `k`-th real Fréchet derivative along a vertical line equals the norm of the
`k`-th complex derivative. -/
theorem norm_iteratedFDeriv_verticalSlice {S : Set ℝ} (hS : IsOpen S) {ϕ : ℂ → ℂ}
    (hϕ : DifferentiableOn ℂ ϕ (verticalStripSet S)) {a : ℝ} (ha : a ∈ S) (k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ k (fun u : ℝ ↦ ϕ ((a : ℂ) + (u : ℂ) * Complex.I)) t‖ =
      ‖iteratedDeriv k ϕ ((a : ℂ) + (t : ℂ) * Complex.I)‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_verticalSlice hS hϕ ha k t,
    norm_mul, norm_pow, norm_I, one_pow, one_mul]

end Complex
