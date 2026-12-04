module

public import PaperLib.Analysis.InnerFunctionRegularity.PolarRegions

import PaperLib.Analysis.InnerFunctionRegularity.CarlesonStripDecomp
import PaperLib.Analysis.InnerFunctionRegularity.PolarOscillation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Garnett Stopping Dichotomy on Polar Carleson Squares

Proves both directions of Garnett's quantitative $L^2$ Littlewood–Paley stopping dichotomy
`Complex.garnett_stopping_dichotomy` (high-to-low) and `Complex.garnett_stopping_dichotomy_up`
(low-to-high) under standard Lean axioms: if a bounded holomorphic function jumps from
$\ge \varepsilon / 2$ to $\le \varepsilon / 4$ (or vice versa) between the top half of
$Q(\theta_0, h)$ and the top halves of angularly disjoint sub-squares covering at least
$(1 - \varepsilon^2 / 16) h$ of the base arc, then the $L^2$ Littlewood–Paley energy of $f$ on
the $1/4$-pseudohyperbolic neighborhood of $Q(\theta_0, h) \setminus \bigcup_j Q(\theta_j, h_j)$
is bounded below by $c\,\varepsilon^4 h$.

## Main declarations

- `Complex.garnett_stopping_dichotomy`
- `Complex.garnett_stopping_dichotomy_up`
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

private lemma intervalIntegrable_norm_f_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntervalIntegrable (fun θ ↦ ‖f (pcirc r θ)‖ ^ 2) volume a b :=
  ((continuous_norm.comp_continuousOn (hf.continuousOn.comp
    (by fun_prop : Continuous fun θ : ℝ ↦ pcirc r θ).continuousOn fun θ _ ↦
      pcirc_mem_ball hr0 hr1 θ)).pow 2).intervalIntegrable

private lemma list_sum_map_le {α M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {L : List α} {f g : α → M} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => exact add_le_add (h x (by simp)) (ih fun y hy ↦ h y (by simp [hy]))

private lemma list_sum_map_const_mul {α : Type*} (L : List α) (c : ℝ) (f : α → ℝ) :
    (L.map fun x ↦ c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_add {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map fun x ↦ f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_filter_split {α : Type*} (L : List α) (p : α → Bool) (f : α → ℝ) :
    (L.map f).sum = ((L.filter p).map f).sum + ((L.filter fun x ↦ !p x).map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases p x <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true, List.map_cons, List.sum_cons, ih] <;> ring

private lemma list_sum_adjPairs_le {α M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] (L : List α) (fL fR : α → M)
    (hnn : ∀ x ∈ L, 0 ≤ fL x ∧ 0 ≤ fR x) :
    ((garnettAdjPairs L).map fun p ↦ fR p.1 + fL p.2).sum ≤ (L.map fun x ↦ fL x + fR x).sum := by
  have hstr : ∀ (x : α) (xs : List α), (∀ y ∈ x :: xs, 0 ≤ fL y ∧ 0 ≤ fR y) →
      ((garnettAdjPairs (x :: xs)).map fun p ↦ fR p.1 + fL p.2).sum + fL x ≤
        ((x :: xs).map fun y ↦ fL y + fR y).sum := fun x xs ↦ by
    induction xs generalizing x with
    | nil =>
      intro h
      simp only [garnettAdjPairs_singleton, List.map_nil, List.sum_nil, List.map_cons,
        List.sum_cons, zero_add, add_zero]
      exact le_add_of_nonneg_right (h x (by simp)).2
    | cons y ys ih =>
      intro h; have ih' := ih y fun z hz ↦ h z (by simp [hz])
      simp only [garnettAdjPairs_cons_cons, List.map_cons, List.sum_cons] at ih' ⊢
      rw [show fR x + fL y + ((garnettAdjPairs (y :: ys)).map fun p ↦ fR p.1 + fL p.2).sum +
          fL x =
        fL x + fR x + (((garnettAdjPairs (y :: ys)).map fun p ↦ fR p.1 + fL p.2).sum + fL y)
          by ac_rfl]
      exact add_le_add_right ih' _
  cases L with
  | nil => simp
  | cons x xs => exact (le_add_of_nonneg_right (hnn x (by simp)).1).trans (hstr x xs hnn)

private def segHitSet (s : GarnettSeg) (w : ℂ) : Set ℝ :=
  {t ∈ Icc s.lo s.hi | w ∈ ball (s.pt t) ((1 - ‖s.pt t‖) / 16)}

private lemma isOpen_seg_hit_prod (s : GarnettSeg) :
    IsOpen {p : ℝ × ℂ | ‖p.2 - s.pt p.1‖ < (1 - ‖s.pt p.1‖) / 16} :=
  isOpen_lt (continuous_norm.comp (continuous_snd.sub (s.continuous_pt.comp continuous_fst)))
    ((continuous_const.sub
      (continuous_norm.comp (s.continuous_pt.comp continuous_fst))).div_const 16)

private lemma isOpen_seg_hit (s : GarnettSeg) (w : ℂ) :
    IsOpen {t : ℝ | w ∈ ball (s.pt t) ((1 - ‖s.pt t‖) / 16)} := by
  rw [show {t : ℝ | w ∈ ball (s.pt t) ((1 - ‖s.pt t‖) / 16)} =
      {t : ℝ | ‖w - s.pt t‖ < (1 - ‖s.pt t‖) / 16} by ext t; simp [mem_ball, dist_eq_norm]]
  exact isOpen_lt (continuous_norm.comp (continuous_const.sub s.continuous_pt))
    ((continuous_const.sub (continuous_norm.comp s.continuous_pt)).div_const 16)

private lemma measurable_volume_segHitSet (s : GarnettSeg) :
    Measurable (fun w ↦ volume (segHitSet s w)) := by
  let g : ℝ → ℂ → ℝ≥0∞ := fun t w ↦
    {p : ℝ × ℂ | ‖p.2 - s.pt p.1‖ < (1 - ‖s.pt p.1‖) / 16}.indicator (fun _ ↦ 1) (t, w)
  have hgm : Measurable (Function.uncurry g) :=
    measurable_const.indicator (isOpen_seg_hit_prod s).measurableSet
  rw [show (fun w ↦ volume (segHitSet s w)) = fun w ↦ ∫⁻ t in Icc s.lo s.hi, g t w from
    funext fun w ↦ by
      have hrew : (fun t ↦ g t w) =
          {t : ℝ | w ∈ ball (s.pt t) ((1 - ‖s.pt t‖) / 16)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext t; dsimp [g]
        by_cases h : ‖w - s.pt t‖ < (1 - ‖s.pt t‖) / 16 <;> simp [h, mem_ball, dist_eq_norm]
      rw [hrew, lintegral_indicator (isOpen_seg_hit s w).measurableSet, lintegral_const,
        Measure.restrict_restrict (isOpen_seg_hit s w).measurableSet, Measure.restrict_apply_univ,
        one_mul]
      congr 1; ext t; simp [segHitSet, and_comm]]
  exact hgm.lintegral_prod_left

private lemma seg_bInt_le_amgm {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (s : GarnettSeg) (hle : s.lo ≤ s.hi) (hsub : ∀ t ∈ Icc s.lo s.hi, s.pt t ∈ ball (0 : ℂ) 1)
    {α : ℝ} (hα : 0 < α) :
    s.bInt f ≤ (α / 2) * s.len + (1 / (2 * α)) * s.bSq f := by
  have h1c : ContinuousOn (fun t ↦ 1 - ‖s.pt t‖) (Icc s.lo s.hi) :=
    continuousOn_const.sub (continuous_norm.comp s.continuous_pt).continuousOn
  have h2c : ContinuousOn (fun t ↦ ‖deriv f (s.pt t)‖) (Icc s.lo s.hi) :=
    continuous_norm.comp_continuousOn ((hf.deriv isOpen_ball).continuousOn.comp
      s.continuous_pt.continuousOn hsub)
  have hint1 : IntervalIntegrable (fun t ↦ (1 - ‖s.pt t‖) * ‖deriv f (s.pt t)‖) volume s.lo s.hi :=
    (h1c.mul h2c).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun t ↦ (1 - ‖s.pt t‖) ^ 2 * ‖deriv f (s.pt t)‖ ^ 2)
      volume s.lo s.hi := ((h1c.pow 2).mul (h2c.pow 2)).intervalIntegrable_of_Icc hle
  have hmono := intervalIntegral.integral_mono_on hle hint1
    ((continuousOn_const (c := α / 2) |>.intervalIntegrable (μ := volume)).add
      (hint2.const_mul (1 / (2 * α)))) fun t _ ↦ by
    set u := (1 - ‖s.pt t‖) * ‖deriv f (s.pt t)‖
    have hdiv : u ≤ α / 2 + (1 / (2 * α)) * u ^ 2 := by
      rw [show α / 2 + (1 / (2 * α)) * u ^ 2 = (α ^ 2 + u ^ 2) / (2 * α) by field_simp [hα.ne']]
      exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (u - α)])
    simpa [u, mul_pow] using hdiv
  rw [intervalIntegral.integral_add (continuousOn_const.intervalIntegrable (μ := volume))
    (hint2.const_mul _), intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul] at hmono
  rw [GarnettSeg.bInt_def, GarnettSeg.bSq_def, GarnettSeg.len_def]; linarith

private lemma seg_bSq_le_lintegral_hitSet {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {Ω : Set ℂ} (hΩ : Ω ⊆ ball (0 : ℂ) 1) (s : GarnettSeg) (hle : s.lo ≤ s.hi)
    (hcl : ∀ t ∈ Icc s.lo s.hi, s.pt t ∈ closure Ω ∧ s.pt t ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (s.bSq f) ≤ ENNReal.ofReal (256 / π) *
      ∫⁻ w in diskHyperbolicNbhd Ω (1 / 4),
        volume (segHitSet s w) * ENNReal.ofReal (‖deriv f w‖ ^ 2) := by
  set W : Set ℂ := diskHyperbolicNbhd Ω (1 / 4)
  have hW_meas : MeasurableSet W := measurableSet_diskHyperbolicNbhd hΩ (1 / 4)
  have hsq_c : ContinuousOn (fun t ↦ (1 - ‖s.pt t‖) ^ 2 * ‖deriv f (s.pt t)‖ ^ 2)
      (Icc s.lo s.hi) :=
    ((continuousOn_const.sub (continuous_norm.comp s.continuous_pt).continuousOn).pow 2).mul
      ((continuous_norm.comp_continuousOn ((hf.deriv isOpen_ball).continuousOn.comp
        s.continuous_pt.continuousOn fun t ht ↦ (hcl t ht).2)).pow 2)
  rw [show ENNReal.ofReal (s.bSq f) = ∫⁻ t in Icc s.lo s.hi,
      ENNReal.ofReal ((1 - ‖s.pt t‖) ^ 2 * ‖deriv f (s.pt t)‖ ^ 2) by
    rw [GarnettSeg.bSq_def]
    rw [intervalIntegral.integral_of_le hle, setIntegral_congr_set Ioc_ae_eq_Icc,
      ofReal_integral_eq_lintegral_ofReal hsq_c.integrableOn_Icc
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ by positivity)]]
  let G : ℝ → ℂ → ℝ≥0∞ := fun t w ↦
    (ball (s.pt t) ((1 - ‖s.pt t‖) / 16)).indicator (fun w ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2)) w
  have hpt : ∀ t ∈ Icc s.lo s.hi,
      ENNReal.ofReal ((1 - ‖s.pt t‖) ^ 2 * ‖deriv f (s.pt t)‖ ^ 2) ≤
        ENNReal.ofReal (256 / π) * ∫⁻ w in W, G t w := fun t ht ↦ by
    set z := s.pt t; have hz := (hcl t ht).2; have h1z : 0 < 1 - ‖z‖ := one_sub_norm_pos hz
    have hball_sub : ball z ((1 - ‖z‖) / 16) ⊆ W := by
      rw [show (1 - ‖z‖) / 16 = (1 / 16 : ℝ) * (1 - ‖z‖) by ring]
      exact ball_subset_diskHyperbolicNbhd_of_mem_closure (hcl t ht).1 hz (by norm_num)
        (by norm_num)
    have hmv := norm_deriv_sq_le_setLIntegral_ball hf (z₀ := z) (ρ := (1 - ‖z‖) / 16)
      (by linarith) (by linarith)
    have hrew : (∫⁻ w in W, G t w) =
        ∫⁻ w in ball z ((1 - ‖z‖) / 16), ENNReal.ofReal (‖deriv f w‖ ^ 2) := by
      dsimp [G]; rw [lintegral_indicator measurableSet_ball,
        Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr hball_sub]
    rw [hrew, ENNReal.ofReal_mul (sq_nonneg _)]
    refine (mul_le_mul_right hmv _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2; have hne1 := pi_ne_zero; have hne2 : 1 - ‖z‖ ≠ 0 := h1z.ne'
    field_simp [hne1, hne2]; norm_num
  have hmeas_G : AEMeasurable (Function.uncurry G)
      ((volume.restrict (Icc s.lo s.hi)).prod (volume.restrict W)) := by
    rw [show Function.uncurry G = {p : ℝ × ℂ | ‖p.2 - s.pt p.1‖ < (1 - ‖s.pt p.1‖) / 16}.indicator
        (fun p : ℝ × ℂ ↦ ENNReal.ofReal (‖deriv f p.2‖ ^ 2)) by
      ext ⟨t, w⟩; dsimp [Function.uncurry, G]
      by_cases h : ‖w - s.pt t‖ < (1 - ‖s.pt t‖) / 16 <;> simp [h, mem_ball, dist_eq_norm],
      Measure.prod_restrict]
    exact (ContinuousOn.aemeasurable (s := Icc s.lo s.hi ×ˢ W)
      (ENNReal.continuous_ofReal.comp_continuousOn ((continuous_norm.comp_continuousOn
        ((hf.deriv isOpen_ball).continuousOn.comp continuousOn_snd fun (p : ℝ × ℂ)
          (hp : p ∈ Icc s.lo s.hi ×ˢ W) ↦ diskHyperbolicNbhd_subset_ball Ω (1 / 4) hp.2)).pow 2))
      (measurableSet_Icc.prod hW_meas)).indicator (isOpen_seg_hit_prod s).measurableSet
  calc (∫⁻ t in Icc s.lo s.hi, ENNReal.ofReal ((1 - ‖s.pt t‖) ^ 2 * ‖deriv f (s.pt t)‖ ^ 2))
      ≤ ∫⁻ t in Icc s.lo s.hi, ENNReal.ofReal (256 / π) * ∫⁻ w in W, G t w :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ = ENNReal.ofReal (256 / π) * ∫⁻ t in Icc s.lo s.hi, ∫⁻ w in W, G t w :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (256 / π) * ∫⁻ w in W, ∫⁻ t in Icc s.lo s.hi, G t w := by
        rw [lintegral_lintegral_swap hmeas_G]
    _ = ENNReal.ofReal (256 / π) *
        ∫⁻ w in W, volume (segHitSet s w) * ENNReal.ofReal (‖deriv f w‖ ^ 2) := by
        congr 1; refine setLIntegral_congr_fun hW_meas fun w _ ↦ ?_
        rw [show (fun t ↦ G t w) = {t : ℝ | w ∈ ball (s.pt t) ((1 - ‖s.pt t‖) / 16)}.indicator
            (fun _ ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2)) by
          ext t; dsimp [G]; by_cases h : w ∈ ball (s.pt t) ((1 - ‖s.pt t‖) / 16)
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show t ∈ _ from h)]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show t ∉ _ from h)],
          lintegral_indicator (isOpen_seg_hit s w).measurableSet, lintegral_const,
          Measure.restrict_restrict (isOpen_seg_hit s w).measurableSet,
          Measure.restrict_apply_univ, mul_comm]
        congr 2; ext t; simp [segHitSet, and_comm]

private lemma norm_pcirc_sub_ge_angle {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 3 / 4 ≤ r₁) (hr₂ : 3 / 4 ≤ r₂)
    (hθ : |θ₁ - θ₂| ≤ 1 / 4) : 3 / 8 * |θ₁ - θ₂| ≤ ‖pcirc r₁ θ₁ - pcirc r₂ θ₂‖ := by
  have hsin_ge : ∀ x : ℝ, |x| ≤ 1 → |x| / 2 ≤ |Real.sin x| := fun x hx ↦ by
    have hpos : ∀ {y : ℝ}, 0 < y → y ≤ 1 → y / 2 ≤ Real.sin y := fun {y} hy hy1 ↦ by
      have := Real.sin_gt_sub_cube hy; nlinarith [sq_nonneg y]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have h1 := hpos (neg_pos.mpr hlt) (by linarith [(abs_le.mp hx).1])
      rw [abs_of_neg hlt, ← abs_neg (Real.sin x), ← Real.sin_neg, abs_of_pos (by linarith)]
      exact h1
    · simp
    · have h1 := hpos hgt (abs_le.mp hx).2; rwa [abs_of_pos hgt, abs_of_pos (by linarith)]
  have hsq : 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ‖pcirc r₁ θ₁ - pcirc r₂ θ₂‖ ^ 2 := by
    have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at this
      linarith [Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, pcirc, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    have h1 : (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) * (r₁ * Real.cos θ₁ - r₂ * Real.cos θ₂) +
        (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) * (r₁ * Real.sin θ₁ - r₂ * Real.sin θ₂) =
        r₁ ^ 2 * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) + r₂ ^ 2 * (Real.cos θ₂ ^ 2 + Real.sin θ₂ ^ 2)
          - 2 * r₁ * r₂ * (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂) := by ring
    rw [h1, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub, hcos]
    nlinarith [sq_nonneg (r₁ - r₂)]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsin := hsin_ge ((θ₁ - θ₂) / 2) (by rw [abs_div, abs_of_pos h2pos]; linarith)
  rw [abs_div, abs_of_pos h2pos] at hsin
  have h1 : (|θ₁ - θ₂| / 4) ^ 2 ≤ Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have := mul_le_mul (show 9 / 4 ≤ 4 * r₁ * r₂ by nlinarith) h1 (sq_nonneg _) (by positivity)
  nlinarith [norm_nonneg (pcirc r₁ θ₁ - pcirc r₂ θ₂), abs_nonneg (θ₁ - θ₂),
    show (3 / 8 * |θ₁ - θ₂|) ^ 2 = 9 / 4 * (|θ₁ - θ₂| / 4) ^ 2 by ring]

private lemma pcirc_hit_bounds {w : ℂ} {r θ : ℝ} (hr0 : 0 ≤ r)
    (h : w ∈ ball (pcirc r θ) ((1 - r) / 16)) :
    16 / 17 * (1 - ‖w‖) < 1 - r ∧ 1 - r < 16 / 15 * (1 - ‖w‖) ∧
      ‖w - pcirc r θ‖ < 1 / 15 * (1 - ‖w‖) := by
  have hd : ‖w - pcirc r θ‖ < (1 - r) / 16 := by simpa [mem_ball, dist_eq_norm] using h
  have h1 := norm_le_norm_sub_add w (pcirc r θ); rw [norm_pcirc hr0] at h1
  have h2 := norm_le_norm_sub_add (pcirc r θ) w; rw [norm_pcirc hr0, norm_sub_rev] at h2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma volume_le_of_diam {A : Set ℝ} {D : ℝ} (hd : ∀ x ∈ A, ∀ y ∈ A, |x - y| ≤ D) :
    volume A ≤ ENNReal.ofReal (2 * D) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine (measure_mono (show A ⊆ Icc (x₀ - D) (x₀ + D) from fun x hx ↦
      ⟨by linarith [(abs_le.mp (hd x hx x₀ hx₀)).1],
        by linarith [(abs_le.mp (hd x hx x₀ hx₀)).2]⟩)).trans ?_
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma list_sum_volume_le_of_pairwise_disjoint {As : List (Set ℝ)} {T : Set ℝ}
    (hm : ∀ A ∈ As, MeasurableSet A) (hsub : ∀ A ∈ As, A ⊆ T) (hd : As.Pairwise Disjoint) :
    (As.map volume).sum ≤ volume T := by
  have haux : ∀ L : List (Set ℝ), (∀ A ∈ L, MeasurableSet A) → L.Pairwise Disjoint →
      MeasurableSet (⋃ A ∈ L, A) ∧ (L.map volume).sum = volume (⋃ A ∈ L, A) := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons A rest ih =>
      intro hmL hdL; have hd' := List.pairwise_cons.mp hdL
      obtain ⟨hmeas_r, hvol_r⟩ := ih (fun B hB ↦ hmL B (by simp [hB])) hd'.2
      simp only [List.map_cons, List.sum_cons, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      exact ⟨(hmL A (by simp)).union hmeas_r, by
        rw [hvol_r, measure_union (Set.disjoint_iUnion₂_right.mpr hd'.1) hmeas_r]⟩
  rw [(haux As hm hd).2]; exact measure_mono (Set.iUnion₂_subset hsub)

private lemma list_sum_setLIntegral_le_of_pairwise_disjoint {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0∞} {As : List (Set α)} {T : Set α}
    (hm : ∀ A ∈ As, MeasurableSet A) (hsub : ∀ A ∈ As, A ⊆ T) (hd : As.Pairwise Disjoint) :
    (As.map fun A ↦ ∫⁻ x in A, g x ∂μ).sum ≤ ∫⁻ x in T, g x ∂μ := by
  have haux : ∀ L : List (Set α), (∀ A ∈ L, MeasurableSet A) → L.Pairwise Disjoint →
      MeasurableSet (⋃ A ∈ L, A) ∧
        (L.map fun A ↦ ∫⁻ x in A, g x ∂μ).sum = ∫⁻ x in ⋃ A ∈ L, A, g x ∂μ := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons A rest ih =>
      intro hmL hdL; have hd' := List.pairwise_cons.mp hdL
      obtain ⟨hmeas_r, hint_r⟩ := ih (fun B hB ↦ hmL B (by simp [hB])) hd'.2
      simp only [List.map_cons, List.sum_cons, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
      exact ⟨(hmL A (by simp)).union hmeas_r, by
        rw [hint_r, Measure.restrict_union (Set.disjoint_iUnion₂_right.mpr hd'.1) hmeas_r,
          lintegral_add_measure]⟩
  rw [(haux As hm hd).2]; exact lintegral_mono_set (Set.iUnion₂_subset hsub)

private lemma strip_open_mem_carlesonDiff {θ₀ h R : ℝ} (hh4 : h ≤ 1 / 4)
    (hR1 : R < 1) {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ)
    (hsub : ∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
      θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h ∧ 1 - h_sub j < R)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k →
      Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j)) (Ioo (θ_sub k) (θ_sub k + h_sub k)))
    {s : ℝ × ℝ × ℝ} (hs1 : θ₀ ≤ s.1) (hs12 : s.1 < s.2.1) (hs2 : s.2.1 ≤ θ₀ + h)
    (hsr2 : s.2.2 ≤ R)
    (htype : (∃ j ∈ F, s.1 = θ_sub j ∧ s.2.1 = θ_sub j + h_sub j ∧ s.2.2 = 1 - h_sub j) ∨
      (s.2.2 = R ∧ ∀ j ∈ F, Disjoint (Ioo s.1 s.2.1) (Ioo (θ_sub j) (θ_sub j + h_sub j))))
    {r θ : ℝ} (hr : r ∈ Ioo (1 - h) s.2.2) (hθ : θ ∈ Ioo s.1 s.2.1) :
    pcirc r θ ∈ garnettCarlesonSquare θ₀ h \
      ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j) := by
  have hr0 : 0 < r := by linarith [hr.1]
  refine ⟨mul_exp_mem_garnettCarlesonSquare hr0.le hr.1.le ((hr.2.trans_le hsr2).trans hR1)
    ⟨hs1.trans hθ.1.le, hθ.2.le.trans hs2⟩, ?_⟩
  simp only [Set.mem_iUnion, not_exists]; intro j hj ⟨_, hj_r, θ', ⟨hθ'1, hθ'2⟩, hzeq⟩
  obtain ⟨_, _, hj_lo, hj_hi, _⟩ := hsub j hj
  rw [norm_pcirc hr0.le] at hj_r hzeq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') (by simpa [pcirc] using hzeq))
  have hk_real : θ = θ' + k * (2 * π) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    linarith
  have hk0 : k = 0 := by
    by_contra hkne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
    have h2 : |θ - θ'| ≤ h := abs_le.mpr ⟨by linarith [hθ.1, hθ'2], by linarith [hθ.2, hθ'1]⟩
    have h3 : |θ - θ'| = |(k : ℝ)| * (2 * π) := by
      rw [show θ - θ' = (k : ℝ) * (2 * π) by linarith, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [Real.two_le_pi]
  have hθeq : θ = θ' := by simpa [hk0] using hk_real
  rw [← hθeq] at hθ'1 hθ'2
  have hno_disj : ¬Disjoint (Ioo s.1 s.2.1) (Ioo (θ_sub j) (θ_sub j + h_sub j)) := fun hd ↦ by
    have hlt : max s.1 (θ_sub j) < min s.2.1 (θ_sub j + h_sub j) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hs12, by linarith [hθ.1]⟩, ⟨by linarith [hθ.2], by linarith⟩⟩
    let m := (max s.1 (θ_sub j) + min s.2.1 (θ_sub j + h_sub j)) / 2
    exact Set.disjoint_left.mp hd
      (show m ∈ Ioo s.1 s.2.1 from ⟨by dsimp [m]; linarith [le_max_left s.1 (θ_sub j)],
        by dsimp [m]; linarith [min_le_left s.2.1 (θ_sub j + h_sub j)]⟩)
      (show m ∈ Ioo (θ_sub j) (θ_sub j + h_sub j) from
        ⟨by dsimp [m]; linarith [le_max_right s.1 (θ_sub j)],
         by dsimp [m]; linarith [min_le_right s.2.1 (θ_sub j + h_sub j)]⟩)
  rcases htype with ⟨k, hkF, hs1k, hs2k, _⟩ | ⟨_, hd⟩
  · by_cases hjk : j = k
    · subst hjk; linarith [hr.2]
    · exact hno_disj (by rw [hs1k, hs2k]; exact hdisj k hkF j hj (Ne.symm hjk))
  · exact hno_disj (hd j hj)

private lemma strip_subset_closure_carlesonDiff {θ₀ h R : ℝ} (hh4 : h ≤ 1 / 4)
    (hR1 : R < 1) {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ)
    (hsub : ∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
      θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h ∧ 1 - h_sub j < R)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k →
      Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j)) (Ioo (θ_sub k) (θ_sub k + h_sub k)))
    {s : ℝ × ℝ × ℝ} (hs1 : θ₀ ≤ s.1) (hs12 : s.1 < s.2.1) (hs2 : s.2.1 ≤ θ₀ + h)
    (hsr1 : 1 - h < s.2.2) (hsr2 : s.2.2 ≤ R)
    (htype : (∃ j ∈ F, s.1 = θ_sub j ∧ s.2.1 = θ_sub j + h_sub j ∧ s.2.2 = 1 - h_sub j) ∨
      (s.2.2 = R ∧ ∀ j ∈ F, Disjoint (Ioo s.1 s.2.1) (Ioo (θ_sub j) (θ_sub j + h_sub j)))) :
    garnettPolarBox (1 - h) s.2.2 s.1 s.2.1 ⊆
      closure (garnettCarlesonSquare θ₀ h \
        ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)) := by
  rintro z ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
  have hmem_cl : (r, θ) ∈ closure (Ioo (1 - h) s.2.2 ×ˢ Ioo s.1 s.2.1) := by
    rw [closure_prod_eq, closure_Ioo hsr1.ne, closure_Ioo hs12.ne]; exact ⟨hr, hθ⟩
  exact (closure_mono (by
    rintro _ ⟨⟨r', θ'⟩, ⟨hr', hθ'⟩, rfl⟩
    exact strip_open_mem_carlesonDiff hh4 hR1 F θ_sub h_sub hsub hdisj hs1 hs12 hs2 hsr2 htype
      hr' hθ'))
    (image_closure_subset_closure_image (by fun_prop : Continuous fun p : ℝ × ℝ ↦ pcirc p.1 p.2)
      ⟨(r, θ), hmem_cl, rfl⟩)

private lemma carleson_segs_overlap_bound {θ₀ h R : ℝ} (hh4 : h ≤ 1 / 4)
    (S : List (ℝ × ℝ × ℝ)) (hne : S ≠ [])
    (hadj : ∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1)
    (hpw : S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1))
    (hS_b : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R)
    (hS_A : ∀ s ∈ S, s.2.2 < R → s.2.2 = 1 - (s.2.1 - s.1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ((garnettCarlesonSegs θ₀ h R S hne).map fun s ↦ volume (segHitSet s w)).sum ≤
      ENNReal.ofReal (6 * (1 - ‖w‖)) := by
  classical
  set d : ℝ := 1 - ‖w‖; have hd0 : 0 < d := one_sub_norm_pos hw
  have hdist_hit : ∀ {r₁ r₂ θ₁ θ₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ →
      w ∈ ball (pcirc r₁ θ₁) ((1 - r₁) / 16) → w ∈ ball (pcirc r₂ θ₂) ((1 - r₂) / 16) →
      ‖pcirc r₁ θ₁ - pcirc r₂ θ₂‖ < 2 / 15 * d := fun {r₁ r₂ θ₁ θ₂} hr1 hr2 hw1 hw2 ↦ by
    have hb1 := (pcirc_hit_bounds hr1 hw1).2.2; have hb2 := (pcirc_hit_bounds hr2 hw2).2.2
    have htri := norm_sub_le_norm_sub_add_norm_sub (pcirc r₁ θ₁) w (pcirc r₂ θ₂)
    rw [norm_sub_rev (pcirc r₁ θ₁) w] at htri; linarith
  have hang_hit : ∀ {r₁ r₂ θ₁ θ₂ : ℝ}, 3 / 4 ≤ r₁ → 3 / 4 ≤ r₂ →
      θ₁ ∈ Icc θ₀ (θ₀ + h) → θ₂ ∈ Icc θ₀ (θ₀ + h) →
      w ∈ ball (pcirc r₁ θ₁) ((1 - r₁) / 16) → w ∈ ball (pcirc r₂ θ₂) ((1 - r₂) / 16) →
      |θ₁ - θ₂| ≤ 1 / 2 * d := fun {r₁ r₂ θ₁ θ₂} hr1 hr2 hθ1 hθ2 hw1 hw2 ↦ by
    have := hdist_hit (by linarith) (by linarith) hw1 hw2
    have := norm_pcirc_sub_ge_angle (θ₁ := θ₁) (θ₂ := θ₂) hr1 hr2
      (abs_le.mpr ⟨by linarith [hθ1.1, hθ2.2], by linarith [hθ1.2, hθ2.1]⟩); linarith
  have hvert_vol : ∀ {θ r₁ r₂ : ℝ}, 3 / 4 ≤ r₁ →
      volume (segHitSet (.vert θ r₁ r₂) w) ≤ ENNReal.ofReal (4 / 15 * d) := fun {θ r₁ r₂} hr1 ↦ by
    refine (volume_le_of_diam (D := 2 / 15 * d) fun x hx y hy ↦ ?_).trans_eq (by congr 1; ring)
    simp only [segHitSet, GarnettSeg.lo_vert, GarnettSeg.hi_vert, GarnettSeg.pt_vert,
      mem_ofPred_eq] at hx hy
    rw [norm_pcirc (by linarith [hx.1.1])] at hx; rw [norm_pcirc (by linarith [hy.1.1])] at hy
    have h1 := hdist_hit (by linarith [hx.1.1]) (by linarith [hy.1.1]) hx.2 hy.2
    have h2 := abs_norm_sub_norm_le (pcirc x θ) (pcirc y θ)
    rw [norm_pcirc (by linarith [hx.1.1]), norm_pcirc (by linarith [hy.1.1])] at h2; linarith
  have htop_vol :
      volume (segHitSet (.horiz (1 - h) θ₀ (θ₀ + h)) w) ≤ ENNReal.ofReal (1 * d) := by
    refine (volume_le_of_diam (D := 1 / 2 * d) fun x hx y hy ↦ ?_).trans_eq (by congr 1; ring)
    simp only [segHitSet, GarnettSeg.lo_horiz, GarnettSeg.hi_horiz, GarnettSeg.pt_horiz,
      mem_ofPred_eq] at hx hy
    rw [norm_pcirc (by linarith)] at hx hy
    exact hang_hit (by linarith) (by linarith) hx.1 hy.1 hx.2 hy.2
  set SA := S.filter fun s ↦ decide (s.2.2 < R)
  have hbot_vol : (SA.map fun s ↦ volume (segHitSet (.horiz s.2.2 s.1 s.2.1) w)).sum ≤
      ENNReal.ofReal (1 * d) := by
    by_cases hex : ∃ s ∈ SA, ∃ θ ∈ Icc s.1 s.2.1, w ∈ ball (pcirc s.2.2 θ) ((1 - s.2.2) / 16)
    · obtain ⟨s₀, hs₀, θ₀', hθ₀', hw₀⟩ := hex
      have hs₀b := hS_b s₀ (List.mem_filter.mp hs₀).1
      let A : ℝ × ℝ × ℝ → Set ℝ := fun s ↦
        Ioo s.1 s.2.1 ∩ {θ | w ∈ ball (pcirc s.2.2 θ) ((1 - s.2.2) / 16)}
      have hvol_eq : (SA.map fun s ↦ volume (segHitSet (.horiz s.2.2 s.1 s.2.1) w)).sum =
          ((SA.map A).map volume).sum := by
        rw [List.map_map]; congr 1; refine List.map_congr_left fun s hs ↦ ?_
        have hb' := hS_b s (List.mem_filter.mp hs).1
        dsimp [Function.comp, segHitSet, A]
        simp_rw [norm_pcirc (by linarith : (0 : ℝ) ≤ s.2.2)]
        rw [show {t | t ∈ Icc s.1 s.2.1 ∧ w ∈ ball (pcirc s.2.2 t) ((1 - s.2.2) / 16)} =
          Icc s.1 s.2.1 ∩ {θ | w ∈ ball (pcirc s.2.2 θ) ((1 - s.2.2) / 16)} from rfl]
        exact measure_congr (EventuallyEqSet.inter Ioo_ae_eq_Icc.symm EventuallyEqSet.rfl)
      rw [hvol_eq]
      refine (list_sum_volume_le_of_pairwise_disjoint (As := SA.map A)
        (T := Icc (θ₀' - 1 / 2 * d) (θ₀' + 1 / 2 * d)) ?_ ?_ ?_).trans ?_
      · intro U hU; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hU
        have hb' := hS_b s (List.mem_filter.mp hs).1
        have hopen : IsOpen {θ | w ∈ ball (pcirc s.2.2 θ) ((1 - s.2.2) / 16)} := by
          simpa [GarnettSeg.pt_horiz, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s.2.2)] using
            isOpen_seg_hit (.horiz s.2.2 s.1 s.2.1) w
        exact measurableSet_Ioo.inter hopen.measurableSet
      · intro U hU; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hU
        intro θ hθ; have hb' := hS_b s (List.mem_filter.mp hs).1
        have h := hang_hit (by linarith) (by linarith)
          ⟨hb'.1.trans hθ.1.1.le, hθ.1.2.le.trans hb'.2.2.1⟩
          ⟨hs₀b.1.trans hθ₀'.1, hθ₀'.2.trans hs₀b.2.2.1⟩ hθ.2 hw₀
        exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
      · rw [List.pairwise_map]
        exact (hpw.filter _).imp fun hle ↦ Set.disjoint_left.mpr fun _ x1 x2 ↦
          by linarith [x1.1.2, x2.1.1]
      · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · push Not at hex
      rw [List.sum_eq_zero fun x hx ↦ by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
        have hb' := hS_b u (List.mem_filter.mp hu).1
        have hem : segHitSet (.horiz u.2.2 u.1 u.2.1) w = ∅ := by
          ext θ
          simp only [segHitSet, GarnettSeg.lo_horiz, GarnettSeg.hi_horiz, GarnettSeg.pt_horiz,
            mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
            norm_pcirc (by linarith : (0 : ℝ) ≤ u.2.2)]
          exact fun hθ ↦ hex u hu θ hθ
        rw [hem, measure_empty]]; exact bot_le
  have hjump_vol : ((garnettAdjPairs S).map fun p ↦ volume
      (segHitSet (.vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2)) w)).sum ≤
      ENNReal.ofReal (3 * d) := by
    by_cases hex : ∃ p ∈ garnettAdjPairs S,
        (segHitSet (.vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2)) w).Nonempty
    · obtain ⟨p₀, hp₀, r₀', hr₀'⟩ := hex
      obtain ⟨hp₀1, hp₀2⟩ := mem_of_mem_garnettAdjPairs hp₀
      have hb₀1 := hS_b p₀.1 hp₀1; have hb₀2 := hS_b p₀.2 hp₀2
      simp only [segHitSet, GarnettSeg.lo_vert, GarnettSeg.hi_vert, GarnettSeg.pt_vert,
        mem_ofPred_eq] at hr₀'
      have hr₀'_ge : 3 / 4 ≤ r₀' := by linarith [le_min hb₀1.2.2.2.1.le hb₀2.2.2.2.1.le, hr₀'.1.1]
      rw [norm_pcirc (by linarith)] at hr₀'
      set φ₀ : ℝ := p₀.1.2.1
      have hφ₀_mem : φ₀ ∈ Icc θ₀ (θ₀ + h) := ⟨hb₀1.1.trans hb₀1.2.1.le, hb₀1.2.2.1⟩
      let hitEnd (θ : ℝ) (s : ℝ × ℝ × ℝ) : Prop :=
        s.2.2 < R ∧ ∃ r ∈ Icc s.2.2 R, w ∈ ball (pcirc r θ) ((1 - r) / 16)
      let fL : ℝ × ℝ × ℝ → ℝ≥0∞ := fun s ↦ if hitEnd s.1 s then ENNReal.ofReal (4 / 15 * d) else 0
      let fR : ℝ × ℝ × ℝ → ℝ≥0∞ := fun s ↦
        if hitEnd s.2.1 s then ENNReal.ofReal (4 / 15 * d) else 0
      have hpair_le : ∀ p ∈ garnettAdjPairs S,
          volume (segHitSet (.vert p.1.2.1 (min p.1.2.2 p.2.2.2) (max p.1.2.2 p.2.2.2)) w) ≤
            fR p.1 + fL p.2 := fun p hp ↦ by
        obtain ⟨hp1, hp2⟩ := mem_of_mem_garnettAdjPairs hp
        have hb1 := hS_b p.1 hp1; have hb2 := hS_b p.2 hp2; have hpeq := hadj p hp
        rcases (segHitSet (.vert p.1.2.1 (min p.1.2.2 p.2.2.2)
            (max p.1.2.2 p.2.2.2)) w).eq_empty_or_nonempty with hem | ⟨r, hr⟩
        · rw [hem, measure_empty]; exact bot_le
        · simp only [segHitSet, GarnettSeg.lo_vert, GarnettSeg.hi_vert, GarnettSeg.pt_vert,
            mem_ofPred_eq] at hr
          have hr_ge : 3 / 4 ≤ r := by linarith [le_min hb1.2.2.2.1.le hb2.2.2.2.1.le, hr.1.1]
          rw [norm_pcirc (by linarith)] at hr
          have hv := hvert_vol (θ := p.1.2.1) (r₁ := min p.1.2.2 p.2.2.2)
            (r₂ := max p.1.2.2 p.2.2.2) (by linarith [le_min hb1.2.2.2.1.le hb2.2.2.2.1.le])
          rcases lt_trichotomy p.1.2.2 p.2.2.2 with hlt | heq | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hr
            have hc : hitEnd p.1.2.1 p.1 :=
              ⟨hlt.trans_le hb2.2.2.2.2, r, ⟨hr.1.1, hr.1.2.trans hb2.2.2.2.2⟩, hr.2⟩
            exact hv.trans (by dsimp only [fR]; simp only [hc, ↓reduceIte]; exact le_self_add)
          · refine (measure_mono (show _ ⊆ Icc p.1.2.2 p.1.2.2 from fun t ht ↦ by
              simpa [segHitSet, heq] using ht.1)).trans ?_
            rw [Real.volume_Icc, sub_self, ENNReal.ofReal_zero]; exact bot_le
          · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hr
            have hc : hitEnd p.2.1 p.2 :=
              ⟨hgt.trans_le hb1.2.2.2.2, r, ⟨hr.1.1, hr.1.2.trans hb1.2.2.2.2⟩, hpeq ▸ hr.2⟩
            exact hv.trans (by dsimp only [fL]; simp only [hc, ↓reduceIte]; exact le_add_self)
      let B : ℝ × ℝ × ℝ → Set ℝ := fun s ↦ Ioo s.1 s.2.1 ∩ Ioo (φ₀ - 3 / 2 * d) (φ₀ + 3 / 2 * d)
      have hstrip_vol : ∀ s ∈ S, fL s + fR s ≤ volume (B s) := fun s hs ↦ by
        have hb' := hS_b s hs
        by_cases hact : hitEnd s.1 s ∨ hitEnd s.2.1 s
        · have h_lhs : fL s + fR s ≤ ENNReal.ofReal (8 / 15 * d) := by
            have hL : fL s ≤ ENNReal.ofReal (4 / 15 * d) := by dsimp [fL]; split_ifs <;> simp
            have hR : fR s ≤ ENNReal.ofReal (4 / 15 * d) := by dsimp [fR]; split_ifs <;> simp
            exact (add_le_add hL hR).trans_eq
              (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)
          refine h_lhs.trans (by
            dsimp [B]; rw [Ioo_inter_Ioo, Real.volume_Ioo]; refine ENNReal.ofReal_le_ofReal ?_
            rcases hact with ⟨hltR, r, hr, hwr⟩ | ⟨hltR, r, hr, hwr⟩
            · have : 16 / 17 * d < 1 - r :=
                (pcirc_hit_bounds (by linarith [hb'.2.2.2.1, hr.1]) hwr).1
              have := hS_A s hs hltR
              have habs := abs_le.mp (hang_hit (by linarith [hb'.2.2.2.1, hr.1]) hr₀'_ge
                ⟨hb'.1, hb'.2.1.le.trans hb'.2.2.1⟩ hφ₀_mem hwr hr₀'.2)
              linarith [le_min (by linarith [hr.1] : s.1 + 16 / 17 * d ≤ s.2.1)
                (by linarith : s.1 + 16 / 17 * d ≤ φ₀ + 3 / 2 * d),
                max_le (le_rfl : s.1 ≤ s.1) (by linarith : φ₀ - 3 / 2 * d ≤ s.1)]
            · have : 16 / 17 * d < 1 - r :=
                (pcirc_hit_bounds (by linarith [hb'.2.2.2.1, hr.1]) hwr).1
              have := hS_A s hs hltR
              have habs := abs_le.mp (hang_hit (by linarith [hb'.2.2.2.1, hr.1]) hr₀'_ge
                ⟨hb'.1.trans hb'.2.1.le, hb'.2.2.1⟩ hφ₀_mem hwr hr₀'.2)
              linarith [le_min (le_rfl : s.2.1 ≤ s.2.1) (by linarith : s.2.1 ≤ φ₀ + 3 / 2 * d),
                max_le (by linarith [hr.1] : s.1 ≤ s.2.1 - 16 / 17 * d)
                  (by linarith : φ₀ - 3 / 2 * d ≤ s.2.1 - 16 / 17 * d)])
        · push Not at hact
          dsimp only [fL, fR]; simp only [hact.1, hact.2, ↓reduceIte, add_zero]; exact bot_le
      refine ((list_sum_map_le hpair_le).trans
        ((list_sum_adjPairs_le S fL fR fun _ _ ↦ ⟨bot_le, bot_le⟩).trans
          (list_sum_map_le hstrip_vol))).trans ?_
      rw [show (S.map fun s ↦ volume (B s)) = (S.map B).map volume by rw [List.map_map]; rfl]
      refine (list_sum_volume_le_of_pairwise_disjoint (As := S.map B)
        (T := Ioo (φ₀ - 3 / 2 * d) (φ₀ + 3 / 2 * d))
        (fun U hU ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hU; exact measurableSet_Ioo.inter measurableSet_Ioo)
        (fun U hU ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hU; exact Set.inter_subset_right)
        (by rw [List.pairwise_map]; exact hpw.imp fun hle ↦ Set.disjoint_left.mpr fun _ x1 x2 ↦
          by linarith [x1.1.2, x2.1.1])).trans ?_
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · push Not at hex
      rw [List.sum_eq_zero fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; rw [hex p hp, measure_empty]]; exact bot_le
  simp only [garnettCarlesonSegs_def, List.map_cons, List.sum_cons, List.map_append,
    List.sum_append, List.map_map, Function.comp_def]
  refine (add_le_add htop_vol (add_le_add (hvert_vol (by linarith)) (add_le_add
    (hvert_vol (by linarith)) (add_le_add hbot_vol hjump_vol)))).trans ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma carleson_segs_energy_of_logInt_ge {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {θ₀ h R ε k : ℝ}
    (_hh0 : 0 < h) (hh4 : h ≤ 1 / 4) (hR_lo : 1 - h < R) (hR_lt1 : R < 1)
    (hε0 : 0 < ε) (hk : 0 < k) {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ)
    (hsub : ∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
      θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h ∧ 1 - h_sub j < R)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k →
      Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j)) (Ioo (θ_sub k) (θ_sub k + h_sub k)))
    (S : List (ℝ × ℝ × ℝ)) (hne : S ≠ [])
    (hhead : (S.head hne).1 = θ₀) (hlast : (S.getLast hne).2.1 = θ₀ + h)
    (hadj : ∀ p ∈ garnettAdjPairs S, p.1.2.1 = p.2.1)
    (hpw : S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1))
    (hS_mem : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R ∧
      ((∃ j ∈ F, s.1 = θ_sub j ∧ s.2.1 = θ_sub j + h_sub j ∧ s.2.2 = 1 - h_sub j) ∨
        (s.2.2 = R ∧ ∀ j ∈ F, Disjoint (Ioo s.1 s.2.1)
          (Ioo (θ_sub j) (θ_sub j + h_sub j)))))
    (hS_sum : (S.map fun s ↦ s.2.1 - s.1).sum = h)
    (hlogInt_ge :
      k * ε ^ 2 * h ≤ ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum) :
    ENNReal.ofReal (π / 36864 * k ^ 2 * ε ^ 4 * h) ≤
      ∫⁻ z in diskHyperbolicNbhd
        (garnettCarlesonSquare θ₀ h \ ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)) (1 / 4),
        ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) := by
  set Ω : Set ℂ :=
    garnettCarlesonSquare θ₀ h \ ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)
  have hΩ_sub : Ω ⊆ ball (0 : ℂ) 1 :=
    Set.sdiff_subset.trans (garnettCarlesonSquare_subset_ball θ₀ h)
  have hS_b : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R :=
    fun s hs ↦ let h := hS_mem s hs; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hS_cl : ∀ s ∈ S, garnettPolarBox (1 - h) s.2.2 s.1 s.2.1 ⊆ closure Ω := fun s hs ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS_mem s hs
    exact strip_subset_closure_carlesonDiff hh4 hR_lt1 F θ_sub h_sub hsub hdisj h1 h2 h3 h4 h5 h6
  set segs : List GarnettSeg := garnettCarlesonSegs θ₀ h R S hne
  have hsegs_cl : ∀ seg ∈ segs, seg.lo ≤ seg.hi ∧
      ∀ t ∈ Icc seg.lo seg.hi,
        seg.pt t ∈ closure Ω ∧ seg.pt t ∈ ball (0 : ℂ) 1 ∧ 1 / 2 ≤ ‖seg.pt t‖ := by
    intro seg hseg
    have hbox_pt : ∀ {s : ℝ × ℝ × ℝ}, s ∈ S → ∀ {r θ : ℝ}, r ∈ Icc (1 - h) s.2.2 →
        θ ∈ Icc s.1 s.2.1 →
        pcirc r θ ∈ closure Ω ∧ pcirc r θ ∈ ball (0 : ℂ) 1 ∧ 1 / 2 ≤ ‖pcirc r θ‖ :=
      fun {s} hs {r θ} hr hθ ↦ ⟨hS_cl s hs (mem_garnettPolarBox_iff.mpr ⟨r, hr, θ, hθ, rfl⟩),
        pcirc_mem_ball (by linarith [hr.1])
          ((hr.2.trans (hS_b s hs).2.2.2.2).trans_lt hR_lt1) θ,
        by rw [norm_pcirc (by linarith [hr.1])]; linarith [hr.1]⟩
    simp only [segs, garnettCarlesonSegs_def, List.mem_cons, List.mem_append] at hseg
    rcases hseg with rfl | rfl | rfl | hbot_m | hjump_m
    · refine ⟨by simp only [GarnettSeg.lo_horiz, GarnettSeg.hi_horiz]; linarith, fun θ hθ ↦ ?_⟩
      have hgen : ∀ (M : List (ℝ × ℝ × ℝ)) (hneM : M ≠ []),
          (∀ p ∈ garnettAdjPairs M, p.1.2.1 = p.2.1) → (∀ s ∈ M, s.1 ≤ s.2.1) →
          (M.head hneM).1 ≤ θ → θ ≤ (M.getLast hneM).2.1 → ∃ s ∈ M, θ ∈ Icc s.1 s.2.1 := by
        intro M; induction M with
        | nil => intro h; exact (h rfl).elim
        | cons a rest ih =>
          intro _ hadjM hleM hlo hhi
          cases rest with
          | nil =>
            simp only [List.head_cons] at hlo; simp only [List.getLast_singleton] at hhi
            exact ⟨a, by simp, hlo, hhi⟩
          | cons b t =>
            simp only [List.head_cons] at hlo
            rcases le_or_gt θ a.2.1 with hle | hgt
            · exact ⟨a, by simp, hlo, hle⟩
            · have hab : a.2.1 = b.1 := hadjM (a, b) (by simp)
              obtain ⟨s, hsM, hsθ⟩ := ih (List.cons_ne_nil _ _)
                (fun p hp ↦ hadjM p (by simp [hp]))
                (fun s hs ↦ hleM s (by simp [hs])) (by simpa [hab] using hgt.le)
                (by simpa [List.getLast_cons (List.cons_ne_nil b t)] using hhi)
              exact ⟨s, by simp [hsM], hsθ⟩
      obtain ⟨s, hsS, hsθ⟩ :=
        hgen S hne hadj (fun s hs ↦ (hS_b s hs).2.1.le) (hhead.symm ▸ hθ.1) (hlast.symm ▸ hθ.2)
      exact hbox_pt hsS ⟨le_rfl, (hS_b s hsS).2.2.2.1.le⟩ hsθ
    · have hb' := hS_b _ (List.head_mem hne)
      exact ⟨hb'.2.2.2.1.le, fun _ hr ↦
        hbox_pt (List.head_mem hne) hr ⟨hhead.le, hhead ▸ hb'.2.1.le⟩⟩
    · have hb' := hS_b _ (List.getLast_mem hne)
      exact ⟨hb'.2.2.2.1.le, fun _ hr ↦
        hbox_pt (List.getLast_mem hne) hr ⟨hlast ▸ hb'.2.1.le, hlast.ge⟩⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hbot_m
      have hsS := (List.mem_filter.mp hs).1; have hb' := hS_b s hsS
      exact ⟨hb'.2.1.le, fun _ hθ ↦ hbox_pt hsS ⟨hb'.2.2.2.1.le, le_rfl⟩ hθ⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hjump_m
      obtain ⟨hp1, hp2⟩ := mem_of_mem_garnettAdjPairs hp
      have hb1 := hS_b p.1 hp1; have hb2 := hS_b p.2 hp2; have hpeq := hadj p hp
      refine ⟨min_le_max, fun r hr ↦ ?_⟩
      rcases le_total p.1.2.2 p.2.2.2 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hr
        exact hbox_pt hp2 ⟨hb1.2.2.2.1.le.trans hr.1, hr.2⟩ ⟨hpeq.ge, hpeq ▸ hb2.2.1.le⟩
      · rw [min_eq_right hle, max_eq_left hle] at hr
        exact hbox_pt hp1 ⟨hb2.2.2.2.1.le.trans hr.1, hr.2⟩ ⟨hb1.2.1.le, le_rfl⟩
  have hbInt_ge : (k / 2) * ε ^ 2 * h ≤ (segs.map (GarnettSeg.bInt f)).sum := by
    have h1 : (segs.map (GarnettSeg.logInt f)).sum ≤ 2 * (segs.map (GarnettSeg.bInt f)).sum := by
      rw [← list_sum_map_const_mul]
      exact list_sum_map_le fun s hs ↦ s.logInt_le_two_bInt hf (hsegs_cl s hs).1
        fun t ht ↦ ⟨((hsegs_cl s hs).2 t ht).2.2,
          mem_ball_zero_iff.mp ((hsegs_cl s hs).2 t ht).2.1⟩
    linarith
  have hlen_le : (segs.map GarnettSeg.len).sum ≤ 6 * h := by
    have hbot_len : ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum ≤ h := by
      have := list_sum_filter_split S (fun s ↦ decide (s.2.2 < R)) (fun s ↦ s.2.1 - s.1)
      have : 0 ≤ ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum := by
        simpa using list_sum_map_le (L := S.filter fun s ↦ !decide (s.2.2 < R))
          (f := fun _ ↦ (0 : ℝ)) (g := fun s ↦ s.2.1 - s.1) fun s hs ↦
            by linarith [(hS_b s (List.mem_filter.mp hs).1).2.1]
      linarith
    have hjump_len :
        ((garnettAdjPairs S).map fun p ↦ max p.1.2.2 p.2.2.2 - min p.1.2.2 p.2.2.2).sum ≤
          2 * h := by
      have h1 : ((garnettAdjPairs S).map fun p ↦ max p.1.2.2 p.2.2.2 - min p.1.2.2 p.2.2.2).sum ≤
          ((garnettAdjPairs S).map fun p ↦ (p.1.2.1 - p.1.1) + (p.2.2.1 - p.2.1)).sum :=
        list_sum_map_le fun p hp ↦ by
          obtain ⟨hp1, hp2⟩ := mem_of_mem_garnettAdjPairs hp
          have hb1 := hS_b p.1 hp1; have hb2 := hS_b p.2 hp2
          rcases lt_trichotomy p.1.2.2 p.2.2.2 with hlt | heq | hgt
          · rw [max_eq_right hlt.le, min_eq_left hlt.le]
            rcases (hS_mem p.1 hp1).2.2.2.2.2 with ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;>
              linarith [hb2.2.2.2.2, hb2.2.1]
          · rw [heq, max_self, min_self, sub_self]; linarith [hb1.2.1, hb2.2.1]
          · rw [max_eq_left hgt.le, min_eq_right hgt.le]
            rcases (hS_mem p.2 hp2).2.2.2.2.2 with ⟨_, _, _, _, _⟩ | ⟨_, _⟩ <;>
              linarith [hb1.2.2.2.2, hb1.2.1]
      have h2 := list_sum_adjPairs_le S (fun s ↦ s.2.1 - s.1) (fun s ↦ s.2.1 - s.1)
        fun s hs ↦ ⟨by linarith [(hS_b s hs).2.1], by linarith [(hS_b s hs).2.1]⟩
      rw [list_sum_map_add S, hS_sum] at h2; linarith
    rw [show GarnettSeg.len = fun s ↦ s.hi - s.lo from funext GarnettSeg.len_def]
    simp only [segs, garnettCarlesonSegs_def, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, GarnettSeg.lo_horiz, GarnettSeg.hi_horiz,
      GarnettSeg.lo_vert, GarnettSeg.hi_vert]
    linarith [(hS_b _ (List.head_mem hne)).2.2.2.2, (hS_b _ (List.getLast_mem hne)).2.2.2.2]
  have hbSq_ge : k ^ 2 / 24 * ε ^ 4 * h ≤ (segs.map (GarnettSeg.bSq f)).sum := by
    set α : ℝ := k / 12 * ε ^ 2
    have hα : 0 < α := by positivity
    have hamgm : (segs.map (GarnettSeg.bInt f)).sum ≤
        (α / 2) * (segs.map GarnettSeg.len).sum +
        (1 / (2 * α)) * (segs.map (GarnettSeg.bSq f)).sum := by
      rw [← list_sum_map_const_mul, ← list_sum_map_const_mul, ← list_sum_map_add]
      exact list_sum_map_le fun s hs ↦ seg_bInt_le_amgm hf s (hsegs_cl s hs).1
        (fun t ht ↦ ((hsegs_cl s hs).2 t ht).2.1) hα
    have hlen_mul : (α / 2) * (segs.map GarnettSeg.len).sum ≤ (k / 4) * ε ^ 2 * h := by
      have h1 := mul_le_mul_of_nonneg_left hlen_le (half_pos hα).le
      exact h1.trans_eq (by dsimp [α]; ring)
    have h1 : (k / 4) * ε ^ 2 * h ≤ (6 / (k * ε ^ 2)) * (segs.map (GarnettSeg.bSq f)).sum := by
      rw [show 1 / (2 * α) = 6 / (k * ε ^ 2) by
        dsimp [α]; field_simp [hk.ne', hε0.ne']; ring] at hamgm
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k * ε ^ 2) / 6)
    rw [show (k * ε ^ 2 / 6) * ((6 / (k * ε ^ 2)) * (segs.map (GarnettSeg.bSq f)).sum) =
      (segs.map (GarnettSeg.bSq f)).sum by field_simp [hk.ne', hε0.ne']] at h2
    exact le_trans (le_of_eq (by ring)) h2
  have hoverlap : ∀ w ∈ ball (0 : ℂ) 1,
      (segs.map fun s ↦ volume (segHitSet s w)).sum ≤ ENNReal.ofReal (6 * (1 - ‖w‖)) :=
    fun _ hw ↦ carleson_segs_overlap_bound hh4 S hne hadj hpw hS_b (fun s hs hlt ↦ by
      rcases (hS_mem s hs).2.2.2.2.2 with ⟨_, _, _, _, _⟩ | ⟨hr, _⟩
      · linarith
      · exact (hlt.ne hr).elim) hw
  set E := ∫⁻ w in diskHyperbolicNbhd Ω (1 / 4), ENNReal.ofReal ((1 - ‖w‖) * ‖deriv f w‖ ^ 2)
  have hsum_bSq : ENNReal.ofReal ((segs.map (GarnettSeg.bSq f)).sum) ≤
      ENNReal.ofReal (256 / π) * ∫⁻ w in diskHyperbolicNbhd Ω (1 / 4),
        (segs.map fun s ↦ volume (segHitSet s w)).sum * ENNReal.ofReal (‖deriv f w‖ ^ 2) := by
    have hseg_nn : ∀ s ∈ segs, 0 ≤ s.bSq f := fun s hs ↦
      intervalIntegral.integral_nonneg (hsegs_cl s hs).1 fun _ _ ↦ by positivity
    have hderiv_am : AEMeasurable (fun w ↦ ENNReal.ofReal (‖deriv f w‖ ^ 2))
        (volume.restrict (diskHyperbolicNbhd Ω (1 / 4))) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((continuous_norm.comp_continuousOn ((hf.deriv isOpen_ball).continuousOn.mono
          (diskHyperbolicNbhd_subset_ball Ω (1 / 4)))).pow 2)).aemeasurable
        (measurableSet_diskHyperbolicNbhd hΩ_sub (1 / 4))
    have hgen : ∀ L : List GarnettSeg, (∀ s ∈ L, s ∈ segs) →
        ENNReal.ofReal ((L.map (GarnettSeg.bSq f)).sum) ≤ ENNReal.ofReal (256 / π) *
          ∫⁻ w in diskHyperbolicNbhd Ω (1 / 4),
            (L.map fun s ↦ volume (segHitSet s w)).sum * ENNReal.ofReal (‖deriv f w‖ ^ 2) := by
      intro L hL; induction L with
      | nil => simp
      | cons s ts ih =>
        have hsS := hL s (by simp)
        have hts_nn : 0 ≤ (ts.map (GarnettSeg.bSq f)).sum := by
          simpa using list_sum_map_le (L := ts) (f := fun _ ↦ (0 : ℝ)) (g := GarnettSeg.bSq f)
            fun u hu ↦ hseg_nn u (hL u (by simp [hu]))
        simp only [List.map_cons, List.sum_cons]
        rw [ENNReal.ofReal_add (hseg_nn s hsS) hts_nn]
        refine (add_le_add (seg_bSq_le_lintegral_hitSet hf hΩ_sub s (hsegs_cl s hsS).1
          fun t ht ↦ ⟨((hsegs_cl s hsS).2 t ht).1, ((hsegs_cl s hsS).2 t ht).2.1⟩)
          (ih fun u hu ↦ hL u (by simp [hu]))).trans_eq ?_
        have ham : AEMeasurable
            (fun w ↦ volume (segHitSet s w) * ENNReal.ofReal (‖deriv f w‖ ^ 2))
            (volume.restrict (diskHyperbolicNbhd Ω (1 / 4))) :=
          (measurable_volume_segHitSet s).aemeasurable.mul hderiv_am
        rw [← mul_add, ← lintegral_add_left' ham]
        congr 1; refine setLIntegral_congr_fun (measurableSet_diskHyperbolicNbhd hΩ_sub (1 / 4))
          fun w _ ↦ by rw [add_mul]
    exact hgen segs fun _ h ↦ h
  have hE_ge :
      ENNReal.ofReal ((segs.map (GarnettSeg.bSq f)).sum) ≤ ENNReal.ofReal (1536 / π) * E := by
    refine hsum_bSq.trans ((mul_le_mul_right (by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_diskHyperbolicNbhd hΩ_sub (1 / 4)) fun w hw ↦ ?_
      have hw_d := diskHyperbolicNbhd_subset_ball Ω (1 / 4) hw
      refine (mul_le_mul_left (hoverlap w hw_d) _).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), mul_assoc,
        ← ENNReal.ofReal_mul (one_sub_norm_pos hw_d).le] :
      (∫⁻ w in diskHyperbolicNbhd Ω (1 / 4),
        (segs.map fun s ↦ volume (segHitSet s w)).sum * ENNReal.ofReal (‖deriv f w‖ ^ 2)) ≤
        ENNReal.ofReal 6 * E) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
  have hinv := mul_le_mul_right ((ENNReal.ofReal_le_ofReal hbSq_ge).trans hE_ge)
    (ENNReal.ofReal (π / 1536))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    show π / 1536 * (1536 / π) = 1 by field_simp [pi_ne_zero], ENNReal.ofReal_one, one_mul] at hinv
  exact (ENNReal.ofReal_le_ofReal (by ring_nf; linarith)).trans hinv

private lemma polarStrips_log_area_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {θ₀ h R : ℝ} (hh4 : h ≤ 1 / 4) (hR_lt1 : R < 1)
    {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ)
    (hsub : ∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
      θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h ∧ 1 - h_sub j < R)
    (hdisj : ∀ j ∈ F, ∀ k ∈ F, j ≠ k →
      Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j)) (Ioo (θ_sub k) (θ_sub k + h_sub k)))
    (S : List (ℝ × ℝ × ℝ)) (hpw : S.Pairwise (fun s₁ s₂ ↦ s₁.2.1 ≤ s₂.1))
    (hS_mem : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R ∧
      ((∃ j ∈ F, s.1 = θ_sub j ∧ s.2.1 = θ_sub j + h_sub j ∧ s.2.2 = 1 - h_sub j) ∨
        (s.2.2 = R ∧ ∀ j ∈ F, Disjoint (Ioo s.1 s.2.1)
          (Ioo (θ_sub j) (θ_sub j + h_sub j))))) :
    ENNReal.ofReal ((S.map fun s ↦ ∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r).sum) ≤
      2 * ∫⁻ w in diskHyperbolicNbhd
        (garnettCarlesonSquare θ₀ h \ ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)) (1 / 4),
        ENNReal.ofReal ((1 - ‖w‖) * ‖deriv f w‖ ^ 2) := by
  set Ω : Set ℂ :=
    garnettCarlesonSquare θ₀ h \ ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)
  set W : Set ℂ := diskHyperbolicNbhd Ω (1 / 4)
  have hΩ_sub : Ω ⊆ ball (0 : ℂ) 1 :=
    Set.sdiff_subset.trans (garnettCarlesonSquare_subset_ball θ₀ h)
  have hΩ_sub_W : Ω ⊆ W := subset_diskHyperbolicNbhd hΩ_sub (by norm_num)
  set α : ℝ := θ₀ + h / 2
  set rot : ℂ ≃ₗᵢ[ℝ] ℂ := _root_.rotation (Circle.exp α)
  let box : ℝ × ℝ × ℝ → Set (ℝ × ℝ) := fun s ↦ Ioo (1 - h) s.2.2 ×ˢ Ioo (s.1 - α) (s.2.1 - α)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal p.1 •
    W.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖) * ‖deriv f w‖ ^ 2))
      (rot (Complex.polarCoord.symm p))
  have hrot_eq : ∀ r φ : ℝ, rot (Complex.polarCoord.symm (r, φ)) = pcirc r (φ + α) := fun r φ ↦ by
    dsimp only [rot]
    rw [_root_.rotation_apply, Circle.coe_exp, Complex.polarCoord_symm_apply]
    dsimp only
    rw [show (↑(Real.cos φ) + ↑(Real.sin φ) * Complex.I : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) by
      rw [Complex.exp_mul_I]; push_cast; rfl, pcirc]
    rw [show ((φ + α : ℝ) : ℂ) * Complex.I = (α : ℂ) * Complex.I + (φ : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add]
    ring
  have hstrip_le : ∀ s ∈ S,
      ENNReal.ofReal (∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r) ≤
      2 * ∫⁻ p in box s, G p := fun s hs ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS_mem s hs
    have hshift : (∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
          Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r) =
        ∫ r in (1 - h)..s.2.2, ∫ φ in (s.1 - α)..(s.2.1 - α),
          Real.log (R / r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2 * r := by
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      symm
      rw [intervalIntegral.integral_comp_add_right
        (fun θ ↦ Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r) α,
        sub_add_cancel, sub_add_cancel]
    have hpc : Continuous (fun p : ℝ × ℝ ↦ pcirc p.1 (p.2 + α)) := by fun_prop
    set rc : Set (ℝ × ℝ) := Icc (1 - h) s.2.2 ×ˢ Icc (s.1 - α) (s.2.1 - α)
    have hmap : MapsTo (fun p : ℝ × ℝ ↦ pcirc p.1 (p.2 + α)) rc (ball (0 : ℂ) 1) := fun p hp ↦
      pcirc_mem_ball (by linarith [hp.1.1]) ((hp.1.2.trans h5).trans_lt hR_lt1) (p.2 + α)
    have hF_c : ContinuousOn (fun p : ℝ × ℝ ↦
        p.1 * ((1 - p.1) * ‖deriv f (pcirc p.1 (p.2 + α))‖ ^ 2)) rc :=
      (continuousOn_fst.mul ((continuousOn_const.sub continuousOn_fst).mul
        ((continuous_norm.comp_continuousOn
          ((hf.deriv isOpen_ball).continuousOn.comp hpc.continuousOn hmap)).pow 2)))
    have hlog_c : ContinuousOn (fun p : ℝ × ℝ ↦
        Real.log (R / p.1) * ‖deriv f (pcirc p.1 (p.2 + α))‖ ^ 2 * p.1) rc :=
      ((ContinuousOn.log (continuousOn_const.div continuousOn_fst fun p hp ↦
          by linarith [hp.1.1])
          fun p hp ↦ (div_pos (by linarith) (by linarith [hp.1.1])).ne').mul
        ((continuous_norm.comp_continuousOn
          ((hf.deriv isOpen_ball).continuousOn.comp hpc.continuousOn hmap)).pow 2)).mul
        continuousOn_fst
    have hpt_le : ∀ r ∈ Icc (1 - h) s.2.2, ∀ φ ∈ Icc (s.1 - α) (s.2.1 - α),
        Real.log (R / r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2 * r ≤
          2 * (r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) := fun r hr φ _ ↦ by
      have hr0 : 0 < r := by linarith [hr.1]
      have hr1 : r < 1 := (hr.2.trans h5).trans_lt hR_lt1
      have hlog1 : Real.log (R / r) ≤ 1 / r - 1 :=
        (Real.log_le_log (div_pos (by linarith) hr0)
          (div_le_div_of_nonneg_right hR_lt1.le hr0.le)).trans
          (Real.log_le_sub_one_of_pos (div_pos one_pos hr0))
      have hlog2 : Real.log (R / r) * r ≤ 1 - r := by
        have := mul_le_mul_of_nonneg_right hlog1 hr0.le
        rwa [sub_mul, div_mul_cancel₀ _ hr0.ne', one_mul] at this
      have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
      have hr2 : 1 ≤ 2 * r := by linarith [hr.1, hh4]
      have hle_r : Real.log (R / r) * r ≤ 2 * (r * (1 - r)) := calc
        Real.log (R / r) * r ≤ 1 - r := hlog2
        _ = 1 * (1 - r) := (one_mul _).symm
        _ ≤ (2 * r) * (1 - r) := mul_le_mul_of_nonneg_right hr2 h1r
        _ = 2 * (r * (1 - r)) := by ring
      calc Real.log (R / r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2 * r
          = (Real.log (R / r) * r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2 := by ring
        _ ≤ (2 * (r * (1 - r))) * ‖deriv f (pcirc r (φ + α))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle_r (sq_nonneg _)
        _ = 2 * (r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) := by ring
    have hlog_int : Integrable (fun p : ℝ × ℝ ↦
        Real.log (R / p.1) * ‖deriv f (pcirc p.1 (p.2 + α))‖ ^ 2 * p.1)
        ((volume.restrict (Ioc (1 - h) s.2.2)).prod
          (volume.restrict (Ioc (s.1 - α) (s.2.1 - α)))) := by
      rw [Measure.prod_restrict]
      exact (hlog_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hF_int : Integrable (fun p : ℝ × ℝ ↦
        p.1 * ((1 - p.1) * ‖deriv f (pcirc p.1 (p.2 + α))‖ ^ 2))
        ((volume.restrict (Ioc (1 - h) s.2.2)).prod
          (volume.restrict (Ioc (s.1 - α) (s.2.1 - α)))) := by
      rw [Measure.prod_restrict]
      exact (hF_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have h2_le : (∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
          Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r) ≤
        2 * ∫ r in (1 - h)..s.2.2, ∫ φ in (s.1 - α)..(s.2.1 - α),
          r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2) := by
      have hintL : IntervalIntegrable (fun r ↦ ∫ φ in (s.1 - α)..(s.2.1 - α),
          Real.log (R / r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2 * r) volume (1 - h) s.2.2 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4.le]
        simp_rw [intervalIntegral.integral_of_le (by linarith : s.1 - α ≤ s.2.1 - α)]
        exact hlog_int.integral_prod_left
      have hintR : IntervalIntegrable (fun r ↦ 2 * ∫ φ in (s.1 - α)..(s.2.1 - α),
          r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) volume (1 - h) s.2.2 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h4.le]
        simp_rw [intervalIntegral.integral_of_le (by linarith : s.1 - α ≤ s.2.1 - α)]
        exact hF_int.integral_prod_left.const_mul 2
      rw [hshift, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h4.le hintL hintR fun r hr ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      have hc1 : ContinuousOn (fun φ : ℝ ↦
          Real.log (R / r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2 * r) (Icc (s.1 - α) (s.2.1 - α)) :=
        hlog_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hφ ↦ ⟨hr, hφ⟩
      have hc2 : ContinuousOn (fun φ : ℝ ↦
          2 * (r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2))) (Icc (s.1 - α) (s.2.1 - α)) :=
        continuousOn_const.mul (hF_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hφ ↦ ⟨hr, hφ⟩)
      exact intervalIntegral.integral_mono_on (by linarith)
        (hc1.intervalIntegrable_of_Icc (by linarith))
        (hc2.intervalIntegrable_of_Icc (by linarith)) fun φ hφ ↦ hpt_le r hr φ hφ
    have hbox_eq : ENNReal.ofReal (∫ r in (1 - h)..s.2.2, ∫ φ in (s.1 - α)..(s.2.1 - α),
          r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) =
        ∫⁻ p in box s, G p := by
      have h_out_nn : ∀ᵐ r ∂volume.restrict (Ioo (1 - h) s.2.2),
          0 ≤ ∫ φ in (s.1 - α)..(s.2.1 - α), r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2) :=
        ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
            mul_nonneg (by linarith [hr.1]) (mul_nonneg
              (sub_nonneg.mpr ((hr.2.le.trans h5).trans_lt hR_lt1).le) (sq_nonneg _))
      have h_out_int : IntegrableOn (fun r ↦ ∫ φ in (s.1 - α)..(s.2.1 - α),
          r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) (Ioo (1 - h) s.2.2) := by
        have hi : IntegrableOn (fun r ↦ ∫ φ in (s.1 - α)..(s.2.1 - α),
            r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) (Ioc (1 - h) s.2.2) := by
          simp_rw [intervalIntegral.integral_of_le (by linarith : s.1 - α ≤ s.2.1 - α)]
          exact hF_int.integral_prod_left
        exact hi.mono_set Ioo_subset_Ioc_self
      rw [intervalIntegral.integral_of_le h4.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ofReal_integral_eq_lintegral_ofReal h_out_int h_out_nn]
      have h_inner : ∀ r ∈ Ioo (1 - h) s.2.2,
          ENNReal.ofReal (∫ φ in (s.1 - α)..(s.2.1 - α),
            r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) =
          ∫⁻ φ in Ioo (s.1 - α) (s.2.1 - α),
            ENNReal.ofReal (r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2)) := fun r hr ↦ by
        have hc_r : ContinuousOn (fun φ : ℝ ↦ r * ((1 - r) * ‖deriv f (pcirc r (φ + α))‖ ^ 2))
            (Icc (s.1 - α) (s.2.1 - α)) :=
          hF_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hφ ↦ ⟨Ioo_subset_Icc_self hr, hφ⟩
        rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact ofReal_integral_eq_lintegral_ofReal
          (hc_r.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ mul_nonneg (by linarith [hr.1])
            (mul_nonneg (sub_nonneg.mpr ((hr.2.le.trans h5).trans_lt hR_lt1).le) (sq_nonneg _)))
      rw [setLIntegral_congr_fun measurableSet_Ioo h_inner]
      have hmeas_F : AEMeasurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (p.1 * ((1 - p.1) * ‖deriv f (pcirc p.1 (p.2 + α))‖ ^ 2)))
          ((volume.prod volume).restrict (Ioo (1 - h) s.2.2 ×ˢ Ioo (s.1 - α) (s.2.1 - α))) := by
        rw [← Measure.volume_eq_prod]
        exact (ENNReal.continuous_ofReal.comp_continuousOn
          (hF_c.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).aemeasurable
          (measurableSet_Ioo.prod measurableSet_Ioo)
      rw [← MeasureTheory.setLIntegral_prod _ hmeas_F, ← Measure.volume_eq_prod]
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hr0 : 0 < p.1 := by linarith [hp.1.1]
      have hmem_Ω : rot (Complex.polarCoord.symm p) ∈ Ω := by
        rw [show p = (p.1, p.2) from rfl, hrot_eq]
        exact strip_open_mem_carlesonDiff hh4 hR_lt1 F θ_sub h_sub hsub hdisj h1 h2 h3 h5 h6
          hp.1 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      dsimp only [G]; rw [smul_eq_mul, indicator_of_mem (hΩ_sub_W hmem_Ω), hrot_eq,
        norm_pcirc hr0.le, ENNReal.ofReal_mul hr0.le]
    refine (ENNReal.ofReal_le_ofReal h2_le).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hbox_eq]
  have hofReal_sum : ENNReal.ofReal ((S.map fun s ↦ ∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r).sum) ≤
      (S.map fun s ↦ ENNReal.ofReal (∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r)).sum := by
    let g : ℝ × ℝ × ℝ → ℝ := fun s ↦
      ∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1, Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r
    change ENNReal.ofReal (S.map g).sum ≤ (S.map fun s ↦ ENNReal.ofReal (g s)).sum
    clear hpw hS_mem hstrip_le
    induction S with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  refine hofReal_sum.trans ((list_sum_map_le hstrip_le).trans ?_)
  have hmul2 : (S.map fun s ↦ (2 : ℝ≥0∞) * ∫⁻ p in box s, G p).sum =
      2 * ((S.map box).map fun A ↦ ∫⁻ p in A, G p).sum := by
    rw [List.map_map]
    clear hpw hS_mem hstrip_le hofReal_sum
    induction S with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
      rw [ih, mul_add]
  rw [hmul2]
  gcongr
  refine (list_sum_setLIntegral_le_of_pairwise_disjoint (As := S.map box)
    (T := Complex.polarCoord.target) ?_ ?_ ?_).trans_eq ?_
  · intro A hA; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hA
    exact measurableSet_Ioo.prod measurableSet_Ioo
  · intro A hA; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hA
    obtain ⟨h1, _, h3, _, _, _⟩ := hS_mem s hs
    intro p hp
    dsimp only [box] at hp; rw [mem_prod, mem_Ioo, mem_Ioo] at hp
    rw [Complex.polarCoord_target, mem_prod, mem_Ioi, mem_Ioo]
    have hα : α = θ₀ + h / 2 := rfl
    refine ⟨by linarith [hp.1.1, hh4], ?_, ?_⟩
    · linarith [hp.2.1, h1, hα, hh4, Real.two_le_pi]
    · linarith [hp.2.2, h3, hα, hh4, Real.two_le_pi]
  · rw [List.pairwise_map]
    exact hpw.imp fun hle ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦ by linarith [hp1.2.2, hp2.2.1]
  · dsimp only [G]
    rw [show Complex.polarCoord.target = _root_.polarCoord.target from
      Complex.polarCoord_target.trans _root_.polarCoord_target.symm]
    rw [Complex.lintegral_comp_polarCoord_symm
      (fun z ↦ W.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖) * ‖deriv f w‖ ^ 2)) (rot z))]
    rw [rot.measurePreserving.lintegral_comp_emb rot.toHomeomorph.measurableEmbedding
      (W.indicator fun w ↦ ENNReal.ofReal ((1 - ‖w‖) * ‖deriv f w‖ ^ 2))]
    exact lintegral_indicator (measurableSet_diskHyperbolicNbhd hΩ_sub (1 / 4)) _

/-- **Garnett's Stopping Dichotomy**: there exists a universal constant $c > 0$ such that if $f$ is
holomorphic on $\mathbb{D}$ with $\|f\| \le 1$, $Q = Q(\theta_0, h)$ ($0 < h \le 1/4$) has
$\|f(z)\| \ge \varepsilon / 2$ on the top half of $Q$, and $Q_j = Q(\theta_j, h_j) \subset Q$
($j \in F$, $h_j \le h / 2$) have pairwise disjoint open angular intervals, $\|f(z)\| \le
\varepsilon / 4$ on the top half of each $Q_j$, and $\sum_{j \in F} h_j \ge (1 - \varepsilon^2 /
16) h$, then the $L^2$ Littlewood–Paley energy on the $1/4$-pseudohyperbolic neighborhood of
$\Omega = Q \setminus \bigcup_{j \in F} Q_j$ is at least $c \varepsilon^4 h$. -/
theorem garnett_stopping_dichotomy :
    ∃ c > (0 : ℝ), ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ∀ {θ₀ h ε : ℝ}, 0 < h → h ≤ 1 / 4 → 0 < ε → ε ≤ 1 →
      (∀ z ∈ garnettCarlesonTopHalf θ₀ h, ε / 2 ≤ ‖f z‖) →
      ∀ {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ),
      (∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
        θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h) →
      (∀ j ∈ F, ∀ k ∈ F, j ≠ k →
        Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j))
          (Ioo (θ_sub k) (θ_sub k + h_sub k))) →
      (∀ j ∈ F, ∀ z ∈ garnettCarlesonTopHalf (θ_sub j) (h_sub j), ‖f z‖ ≤ ε / 4) →
      (1 - ε ^ 2 / 16) * h ≤ ∑ j ∈ F, h_sub j →
      ENNReal.ofReal (c * ε ^ 4 * h) ≤
        ∫⁻ z in diskHyperbolicNbhd
          (garnettCarlesonSquare θ₀ h \ ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)) (1 / 4),
          ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) := by
  refine ⟨π / 9437184, by positivity, fun {f} hf hb {θ₀ h ε} hh0 hh4 hε0 hε1 htop {ι} F θ_sub
    h_sub hsub hdisj hbot hcov ↦ ?_⟩
  set R : ℝ := if hF : F.Nonempty then (1 + F.sup' hF fun j ↦ 1 - h_sub j) / 2 else 1 - h / 4
  have hR_lt1 : R < 1 := by
    dsimp [R]; split_ifs with hF
    · have := (Finset.sup'_lt_iff hF).mpr fun j hj ↦ (by linarith [(hsub j hj).1] : 1 - h_sub j < 1)
      linarith
    · linarith
  have hR_sub : ∀ j ∈ F, 1 - h_sub j < R := fun j hj ↦ by
    have hF : F.Nonempty := ⟨j, hj⟩; dsimp [R]; simp only [hF, ↓reduceDIte]
    have := Finset.le_sup' (fun k ↦ 1 - h_sub k) hj
    have := (Finset.sup'_lt_iff hF).mpr fun k hk ↦ (by linarith [(hsub k hk).1] : 1 - h_sub k < 1)
    linarith
  have hR_lo : 1 - h < R := by
    dsimp [R]; split_ifs with hF
    · obtain ⟨j, hj⟩ := hF; linarith [Finset.le_sup' (fun k ↦ 1 - h_sub k) hj, (hsub j hj).2.1]
    · linarith
  obtain ⟨S, hne, hhead, hlast, hadj, hpw, hS_mem, hS_sum, hfil_map⟩ :=
    exists_garnettCarlesonStrips hh0 hR_lo F θ_sub h_sub
      (fun j hj ↦ let h := hsub j hj; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hR_sub j hj⟩) hdisj
  have hS_b : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R :=
    fun s hs ↦ let h := hS_mem s hs; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hgb := green_strips_log_bound_garnett hf hb (by linarith : h ≤ 1 / 2) hR_lo hR_lt1 S hne
    hhead hlast hadj hpw hS_b
  have htop_ge : ε ^ 2 / 4 * h ≤ ∫ θ in θ₀..(θ₀ + h), ‖f (pcirc (1 - h) θ)‖ ^ 2 := by
    have hle := intervalIntegral.integral_mono_on (a := θ₀) (b := θ₀ + h) (by linarith)
      (continuousOn_const (c := ε ^ 2 / 4) |>.intervalIntegrable (μ := volume))
      (intervalIntegrable_norm_f_sq hf (r := 1 - h) (by linarith) (by linarith)) fun θ hθ ↦ by
        have := htop _ (mul_exp_mem_garnettCarlesonTopHalf
          (by linarith) le_rfl (by linarith) hh0 hθ)
        nlinarith [norm_nonneg (f (pcirc (1 - h) θ))]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hA_len : ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum =
      ∑ j ∈ F, h_sub j := by simpa [add_sub_cancel_left] using hfil_map fun p ↦ p.2 - p.1
  have hB_len : ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum =
      h - ∑ j ∈ F, h_sub j := by
    have := list_sum_filter_split S (fun s ↦ decide (s.2.2 < R)) (fun s ↦ s.2.1 - s.1); linarith
  have hsum_F_le : ∑ j ∈ F, h_sub j ≤ h := by
    have : 0 ≤ ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum := by
      simpa using list_sum_map_le (L := S.filter fun s ↦ !decide (s.2.2 < R))
        (f := fun _ ↦ (0 : ℝ)) (g := fun s ↦ s.2.1 - s.1) fun s hs ↦
          by linarith [(hS_b s (List.mem_filter.mp hs).1).2.1]
    linarith
  have hbot_le : (S.map fun s ↦ ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum ≤
      ε ^ 2 / 8 * h := by
    rw [list_sum_filter_split S (fun s ↦ decide (s.2.2 < R))]
    have hA : ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum ≤
        ε ^ 2 / 16 * ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum := by
      rw [← list_sum_map_const_mul]; refine list_sum_map_le fun s hs ↦ ?_
      obtain ⟨hsS, hlt⟩ := List.mem_filter.mp hs; have hb' := hS_b s hsS
      have hle := intervalIntegral.integral_mono_on hb'.2.1.le
        (intervalIntegrable_norm_f_sq hf (r := s.2.2) (by linarith) (hb'.2.2.2.2.trans_lt hR_lt1))
        (continuousOn_const (c := ε ^ 2 / 16) |>.intervalIntegrable (μ := volume)) fun θ hθ ↦ by
          have htop_s : ‖f (pcirc s.2.2 θ)‖ ≤ ε / 4 := by
            rcases (hS_mem s hsS).2.2.2.2.2 with ⟨j, hjF, h1, h2, h3⟩ | ⟨hr, _⟩
            · rw [h3]; exact hbot j hjF _ (mul_exp_mem_garnettCarlesonTopHalf
                (by linarith [(hsub j hjF).2.1]) le_rfl (by linarith [(hsub j hjF).1])
                (hsub j hjF).1 ⟨h1 ▸ hθ.1, h2 ▸ hθ.2⟩)
            · exact ((of_decide_eq_true hlt).ne hr).elim
          nlinarith [norm_nonneg (f (pcirc s.2.2 θ))]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
    have hB : ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum ≤
        ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum :=
      list_sum_map_le fun s hs ↦ by
        have hb' := hS_b s (List.mem_filter.mp hs).1
        simpa [intervalIntegral.integral_const, smul_eq_mul] using
          intervalIntegral.integral_mono_on hb'.2.1.le
            (intervalIntegrable_norm_f_sq hf (r := s.2.2) (by linarith)
              (hb'.2.2.2.2.trans_lt hR_lt1))
            (continuousOn_const (c := (1 : ℝ)) |>.intervalIntegrable (μ := volume)) fun θ _ ↦ by
              have := hb _ (pcirc_mem_ball (by linarith) (hb'.2.2.2.2.trans_lt hR_lt1) θ)
              nlinarith [norm_nonneg (f (pcirc s.2.2 θ))]
    nlinarith [sq_nonneg ε]
  have hlog : (1 / 16 : ℝ) * ε ^ 2 * h ≤
      ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum := by linarith
  have hres := carleson_segs_energy_of_logInt_ge hf hh0 hh4 hR_lo hR_lt1 hε0
    (by norm_num : (0 : ℝ) < 1 / 16) F θ_sub h_sub
    (fun j hj ↦ let h := hsub j hj; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hR_sub j hj⟩)
    hdisj S hne hhead hlast hadj hpw hS_mem hS_sum hlog
  refine le_trans ?_ hres; apply ENNReal.ofReal_le_ofReal; ring_nf; exact le_rfl

/-- **Garnett's Stopping Dichotomy (Low-to-High Direction)**: there exists a universal constant
$c > 0$ such that if $f$ is holomorphic on $\mathbb{D}$ with $\|f\| \le 1$, $Q = Q(\theta_0, h)$
($0 < h \le 1/4$) has $\|f(z)\| \le \varepsilon / 4$ on the top half of $Q$, and $Q_j =
Q(\theta_j, h_j) \subset Q$ ($j \in F$, $h_j \le h / 2$) have pairwise disjoint open angular
intervals, $\|f(z)\| \ge \varepsilon / 2$ on the top half of each $Q_j$, and
$\sum_{j \in F} h_j \ge (1 - \varepsilon^2 / 16) h$, then the $L^2$ Littlewood–Paley energy on
$\mathcal{N}_{1/4}(Q \setminus \bigcup_{j \in F} Q_j)$ is at least $c \varepsilon^4 h$. -/
theorem garnett_stopping_dichotomy_up :
    ∃ c > (0 : ℝ), ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      ∀ {θ₀ h ε : ℝ}, 0 < h → h ≤ 1 / 4 → 0 < ε → ε ≤ 1 →
      (∀ z ∈ garnettCarlesonTopHalf θ₀ h, ‖f z‖ ≤ ε / 4) →
      ∀ {ι : Type*} (F : Finset ι) (θ_sub h_sub : ι → ℝ),
      (∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
        θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h) →
      (∀ j ∈ F, ∀ k ∈ F, j ≠ k →
        Disjoint (Ioo (θ_sub j) (θ_sub j + h_sub j))
          (Ioo (θ_sub k) (θ_sub k + h_sub k))) →
      (∀ j ∈ F, ∀ z ∈ garnettCarlesonTopHalf (θ_sub j) (h_sub j), ε / 2 ≤ ‖f z‖) →
      (1 - ε ^ 2 / 16) * h ≤ ∑ j ∈ F, h_sub j →
      ENNReal.ofReal (c * ε ^ 4 * h) ≤
        ∫⁻ z in diskHyperbolicNbhd
          (garnettCarlesonSquare θ₀ h \ ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)) (1 / 4),
          ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) := by
  refine ⟨π / 37748736, by positivity, fun {f} hf hb {θ₀ h ε} hh0 hh4 hε0 hε1 htop {ι} F θ_sub
    h_sub hsub hdisj hbot hcov ↦ ?_⟩
  set R : ℝ := if hF : F.Nonempty then (1 + F.sup' hF fun j ↦ 1 - h_sub j) / 2 else 1 - h / 4
  have hR_lt1 : R < 1 := by
    dsimp [R]; split_ifs with hF
    · have := (Finset.sup'_lt_iff hF).mpr fun j hj ↦ (by linarith [(hsub j hj).1] : 1 - h_sub j < 1)
      linarith
    · linarith
  have hR_sub : ∀ j ∈ F, 1 - h_sub j < R := fun j hj ↦ by
    have hF : F.Nonempty := ⟨j, hj⟩; dsimp [R]; simp only [hF, ↓reduceDIte]
    have := Finset.le_sup' (fun k ↦ 1 - h_sub k) hj
    have := (Finset.sup'_lt_iff hF).mpr fun k hk ↦ (by linarith [(hsub k hk).1] : 1 - h_sub k < 1)
    linarith
  have hR_lo : 1 - h < R := by
    dsimp [R]; split_ifs with hF
    · obtain ⟨j, hj⟩ := hF; linarith [Finset.le_sup' (fun k ↦ 1 - h_sub k) hj, (hsub j hj).2.1]
    · linarith
  have hsub' : ∀ j ∈ F, 0 < h_sub j ∧ h_sub j ≤ h / 2 ∧
      θ₀ ≤ θ_sub j ∧ θ_sub j + h_sub j ≤ θ₀ + h ∧ 1 - h_sub j < R :=
    fun j hj ↦ let h := hsub j hj; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hR_sub j hj⟩
  obtain ⟨S, hne, hhead, hlast, hadj, hpw, hS_mem, hS_sum, hfil_map⟩ :=
    exists_garnettCarlesonStrips hh0 hR_lo F θ_sub h_sub hsub' hdisj
  have hS_b : ∀ s ∈ S, θ₀ ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ θ₀ + h ∧ 1 - h < s.2.2 ∧ s.2.2 ≤ R :=
    fun s hs ↦ let h := hS_mem s hs; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hgb := green_strips_up_bound_garnett hf hb (by linarith : h ≤ 1 / 2) hR_lo hR_lt1 S hne
    hhead hlast hadj hpw hS_b
  have htop_le : ∫ θ in θ₀..(θ₀ + h), ‖f (pcirc (1 - h) θ)‖ ^ 2 ≤ ε ^ 2 / 16 * h := by
    have hle := intervalIntegral.integral_mono_on (a := θ₀) (b := θ₀ + h) (by linarith)
      (intervalIntegrable_norm_f_sq hf (r := 1 - h) (by linarith) (by linarith))
      (continuousOn_const (c := ε ^ 2 / 16) |>.intervalIntegrable (μ := volume)) fun θ hθ ↦ by
        have := htop _ (mul_exp_mem_garnettCarlesonTopHalf
          (by linarith) le_rfl (by linarith) hh0 hθ)
        nlinarith [norm_nonneg (f (pcirc (1 - h) θ))]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  have hA_len : ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum =
      ∑ j ∈ F, h_sub j := by simpa [add_sub_cancel_left] using hfil_map fun p ↦ p.2 - p.1
  have hbot_ge : 15 / 64 * ε ^ 2 * h ≤
      (S.map fun s ↦ ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum := by
    rw [list_sum_filter_split S (fun s ↦ decide (s.2.2 < R))]
    have hA : ε ^ 2 / 4 * ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦ s.2.1 - s.1).sum ≤
        ((S.filter fun s ↦ decide (s.2.2 < R)).map fun s ↦
          ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum := by
      rw [← list_sum_map_const_mul]; refine list_sum_map_le fun s hs ↦ ?_
      obtain ⟨hsS, hlt⟩ := List.mem_filter.mp hs; have hb' := hS_b s hsS
      have hle := intervalIntegral.integral_mono_on hb'.2.1.le
        (continuousOn_const (c := ε ^ 2 / 4) |>.intervalIntegrable (μ := volume))
        (intervalIntegrable_norm_f_sq hf (r := s.2.2) (by linarith) (hb'.2.2.2.2.trans_lt hR_lt1))
        fun θ hθ ↦ by
          have hbot_s : ε / 2 ≤ ‖f (pcirc s.2.2 θ)‖ := by
            rcases (hS_mem s hsS).2.2.2.2.2 with ⟨j, hjF, h1, h2, h3⟩ | ⟨hr, _⟩
            · rw [h3]; exact hbot j hjF _ (mul_exp_mem_garnettCarlesonTopHalf
                (by linarith [(hsub j hjF).2.1]) le_rfl (by linarith [(hsub j hjF).1])
                (hsub j hjF).1 ⟨h1 ▸ hθ.1, h2 ▸ hθ.2⟩)
            · exact ((of_decide_eq_true hlt).ne hr).elim
          nlinarith [norm_nonneg (f (pcirc s.2.2 θ))]
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
    have hB : 0 ≤ ((S.filter fun s ↦ !decide (s.2.2 < R)).map fun s ↦
        ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum := by
      simpa using list_sum_map_le (L := S.filter fun s ↦ !decide (s.2.2 < R))
        (f := fun _ ↦ (0 : ℝ)) (g := fun s ↦ ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2)
        fun s hs ↦ intervalIntegral.integral_nonneg (hS_b s (List.mem_filter.mp hs).1).2.1.le
          fun _ _ ↦ sq_nonneg _
    have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
    have hcov15 : 15 / 16 * h ≤ ∑ j ∈ F, h_sub j := by nlinarith
    nlinarith [sq_nonneg ε]
  by_cases hlog : (1 / 32 : ℝ) * ε ^ 2 * h ≤
      ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum
  · have hres := carleson_segs_energy_of_logInt_ge hf hh0 hh4 hR_lo hR_lt1 hε0
      (by norm_num : (0 : ℝ) < 1 / 32) F θ_sub h_sub hsub' hdisj S hne hhead hlast hadj hpw
      hS_mem hS_sum hlog
    refine le_trans ?_ hres; apply ENNReal.ofReal_le_ofReal; ring_nf; exact le_rfl
  · push Not at hlog
    change (S.map fun s ↦ ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum -
        (∫ θ in θ₀..(θ₀ + h), ‖f (pcirc (1 - h) θ)‖ ^ 2) ≤
      4 * (S.map fun s ↦ ∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r).sum +
      2 * ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum at hgb
    have harea_ge : 1 / 64 * ε ^ 2 * h ≤ (S.map fun s ↦ ∫ r in (1 - h)..s.2.2, ∫ θ in s.1..s.2.1,
        Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r).sum := by
      set X : ℝ := ε ^ 2 * h
      have hX : 0 ≤ X := mul_nonneg (sq_nonneg ε) hh0.le
      have htop_le' : ∫ θ in θ₀..(θ₀ + h), ‖f (pcirc (1 - h) θ)‖ ^ 2 ≤ 1 / 16 * X :=
        htop_le.trans_eq (by dsimp [X]; ring)
      have hbot_ge' : 15 / 64 * X ≤
          (S.map fun s ↦ ∫ θ in s.1..s.2.1, ‖f (pcirc s.2.2 θ)‖ ^ 2).sum := by
        refine le_trans ?_ hbot_ge; dsimp [X]; ring_nf; exact le_rfl
      have hlog' : ((garnettCarlesonSegs θ₀ h R S hne).map (GarnettSeg.logInt f)).sum <
          1 / 32 * X := hlog.trans_eq (by dsimp [X]; ring)
      have h4 : (1 / 16 : ℝ) * X ≤ 4 * (S.map fun s ↦ ∫ r in (1 - h)..s.2.2,
          ∫ θ in s.1..s.2.1, Real.log (R / r) * ‖deriv f (pcirc r θ)‖ ^ 2 * r).sum := by
        linarith
      dsimp [X] at h4; linarith
    have harea_le := polarStrips_log_area_le hf hh4 hR_lt1 F θ_sub h_sub hsub' hdisj S hpw hS_mem
    have hE8 : ENNReal.ofReal (1 / 64 * ε ^ 2 * h) ≤
        2 * ∫⁻ z in diskHyperbolicNbhd
          (garnettCarlesonSquare θ₀ h \ ⋃ j ∈ F, garnettCarlesonSquare (θ_sub j) (h_sub j)) (1 / 4),
          ENNReal.ofReal ((1 - ‖z‖) * ‖deriv f z‖ ^ 2) :=
      (ENNReal.ofReal_le_ofReal harea_ge).trans harea_le
    have hdiv := mul_le_mul_right hE8 (ENNReal.ofReal (1 / 2))
    rw [← ENNReal.ofReal_mul (by positivity)] at hdiv
    conv_rhs at hdiv =>
      rw [← mul_assoc,
        show (ENNReal.ofReal (1 / 2) : ℝ≥0∞) * 2 = 1 by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
          norm_num,
        one_mul]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hdiv
    have hpi : π / 37748736 ≤ 1 / 128 := by linarith [Real.pi_lt_four]
    have hpow : ε ^ 4 ≤ ε ^ 2 := by
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
        _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hε2 (sq_nonneg _)
        _ = ε ^ 2 := mul_one _
    have hprod : π / 37748736 * ε ^ 4 ≤ 1 / 128 * ε ^ 2 :=
      mul_le_mul hpi hpow (by positivity) (by positivity)
    calc π / 37748736 * ε ^ 4 * h ≤ 1 / 128 * ε ^ 2 * h :=
          mul_le_mul_of_nonneg_right hprod hh0.le
      _ = 1 / 2 * (1 / 64 * ε ^ 2 * h) := by ring

end Complex
