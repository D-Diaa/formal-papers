module

public import PaperLib.Analysis.RotationalWaterWaves.PrincipalEigenmode
public import PaperLib.Analysis.RotationalWaterWaves.StripHolder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strip Sobolev Interpolation and Sharp Picone Inequalities

Establishes the analytic strip calculus, Sobolev interpolation, and sharp Sturm–Liouville Picone
estimates on the closed unit strip $\overline{S} = \mathbb{R} \times [0, 1]$:

1. Parameter-dependent vertical interval-integral continuity, differentiation under the integral
   sign, uniform difference-quotient limits, and Fubini swap on strip rectangles.
2. Elementary two-dimensional Sobolev embedding $H^1([a, a+1] \times [0, 1]) \hookrightarrow
   L^{2m}$ for every $m \ge 1$ and $L^{2m}$–Lipschitz exponential $L^\infty$ interpolation.
3. Sharp Picone inequality for $u \in C^1([0, 1])$ with $u(0) = 0$ derived from the principal
   dispersion eigenpair and spectral gap.

## Main declarations

- `WaterWave.hasDerivAt_q_of_contDiffOn_one`, `WaterWave.hasDerivWithinAt_p_of_contDiffOn_one`,
  `WaterWave.contDiffOn_slice_p_of_contDiffOn_one`: $C^1(\overline{S})$ slice derivative helpers.
- `WaterWave.continuousOn_intervalIntegral_p`, `WaterWave.hasDerivAt_intervalIntegral_p`,
  `WaterWave.intervalIntegral_swap_rect`: strip integral calculus.
- `WaterWave.cauchy_schwarz_interval`, `WaterWave.cauchy_schwarz_rect`,
  `WaterWave.sobolev_L2m_box_le`, `WaterWave.sup_exp_of_H1_exp_and_lipschitz`:
  2D Sobolev and $L^{2m}$–Lipschitz exponential $L^\infty$ interpolation.
- `WaterWave.integral_deriv_mul_phi_div_cube`, `WaterWave.picone_laminar_le`:
  Sturm–Liouville orthogonality and sharp Picone inequality.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Strip $C^1$/$C^2$ slice calculus and rectangular integral calculus -/

section StripCalculus

/-- Horizontal derivative of a $C^1(\overline{S})$ function at any $(q, p) \in \overline{S}$. -/
theorem hasDerivAt_q_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ u q' p) (stripDerivQ u q p) q := by
  rw [stripDerivQ_eq_fderivWithin_of_contDiffOn_one hu hp]
  exact hasDerivAt_stripDerivQ_of_contDiffOn_one hu hp

/-- Vertical within-$[0, 1]$ derivative of a $C^1(\overline{S})$ function at $(q, p)$. -/
theorem hasDerivWithinAt_p_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ u q p') (stripDerivP u q p) (Icc (0 : ℝ) 1) p := by
  rw [stripDerivP_eq_fderivWithin_of_contDiffOn_one hu hp]
  exact hasDerivWithinAt_stripDerivP_of_contDiffOn_one hu hp

/-- Every vertical slice $p \mapsto u(q, p)$ of a $C^1(\overline{S})$ function is $C^1([0, 1])$. -/
theorem contDiffOn_slice_p_of_contDiffOn_one {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) (q : ℝ) :
    ContDiffOn ℝ 1 (fun p ↦ u q p) (Icc (0 : ℝ) 1) :=
  hu.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hp ↦ ⟨mem_univ q, hp⟩

/-- Continuity of $q \mapsto \int_0^1 F(q, p)\,dp$ on $[a, b]$ for continuous $F$ on
$[a, b] \times [0, 1]$. -/
theorem continuousOn_intervalIntegral_p {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, F q p) (Icc a b) := by
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro q hq ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun q' hq' hdist ↦ ?_⟩
  have hcont_q : ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
  have hcont_q' : ContinuousOn (fun p ↦ F q' p) (Icc (0 : ℝ) 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq', hp⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (hcont_q'.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    (hcont_q.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
  have hle : |∫ p in (0 : ℝ)..1, (F q' p - F q p)| ≤ ∫ p in (0 : ℝ)..1, |F q' p - F q p| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := fun p ↦ F q' p - F q p) zero_le_one
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1, |F q' p - F q p| ≤ ε / 2 := fun p hp ↦ by
    have hd : dist (q', p) (q, p) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    have hb := hδ_bound (q', p) ⟨hq', hp⟩ (q, p) ⟨hq, hp⟩ hd
    rw [Real.dist_eq] at hb; exact hb.le
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((hcont_q'.sub hcont_q).abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  dsimp only [Pi.sub_apply] at hmono
  linarith

/-- Continuity of $p \mapsto \int_a^b F(q, p)\,dq$ on $[0, 1]$ for continuous $F$ on
$[a, b] \times [0, 1]$. -/
theorem continuousOn_intervalIntegral_q {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun p ↦ ∫ q in a..b, F q p) (Icc (0 : ℝ) 1) := by
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif (ε / (2 * (b - a + 1))) (by positivity)
  refine ⟨δ, hδ, fun p' hp' hdist ↦ ?_⟩
  have hcont_p : ContinuousOn (fun q ↦ F q p) (Icc a b) :=
    hF.comp (continuousOn_id.prodMk continuousOn_const) fun q hq ↦ ⟨hq, hp⟩
  have hcont_p' : ContinuousOn (fun q ↦ F q p') (Icc a b) :=
    hF.comp (continuousOn_id.prodMk continuousOn_const) fun q hq ↦ ⟨hq, hp'⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    (hcont_p'.intervalIntegrable_of_Icc (μ := volume) hab)
    (hcont_p.intervalIntegrable_of_Icc (μ := volume) hab)]
  have hle : |∫ q in a..b, (F q p' - F q p)| ≤ ∫ q in a..b, |F q p' - F q p| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := a) (b := b)
        (f := fun q ↦ F q p' - F q p) hab
  have hpt : ∀ q ∈ Icc a b, |F q p' - F q p| ≤ ε / (2 * (b - a + 1)) := fun q hq ↦ by
    have hd : dist (q, p') (q, p) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist
    have hb := hδ_bound (q, p') ⟨hq, hp'⟩ (q, p) ⟨hq, hp⟩ hd
    rw [Real.dist_eq] at hb; exact hb.le
  have hmono := intervalIntegral.integral_mono_on hab
    ((hcont_p'.sub hcont_p).abs.intervalIntegrable_of_Icc (μ := volume) hab)
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  dsimp only [Pi.sub_apply] at hmono
  have hlt : (b - a) * (ε / (2 * (b - a + 1))) < ε := by
    have hpos : 0 < b - a + 1 := by linarith
    have h1 : (b - a) * (ε / (2 * (b - a + 1))) ≤ (b - a + 1) * (ε / (2 * (b - a + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (b - a + 1) * (ε / (2 * (b - a + 1))) = ε / 2 := by field_simp [hpos.ne']
    linarith
  linarith

/-- Fubini swap for continuous integrands on a closed rectangle $[a, b] \times [0, 1]$. -/
theorem intervalIntegral_swap_rect {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    (∫ q in a..b, ∫ p in (0 : ℝ)..1, F q p) = ∫ p in (0 : ℝ)..1, ∫ q in a..b, F q p := by
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  refine (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
  rw [uIoc_of_le hab, uIoc_of_le zero_le_one]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-- Differentiation under the vertical interval integral $\int_0^1 F(q, p)\,dp$. -/
theorem hasDerivAt_intervalIntegral_p {F Fq : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (Function.uncurry F) closedUnitStrip)
    (hFq_cont : ContinuousOn (Function.uncurry Fq) closedUnitStrip)
    (hd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ F q' p) (Fq q p) q) (q : ℝ) :
    HasDerivAt (fun q' ↦ ∫ p in (0 : ℝ)..1, F q' p) (∫ p in (0 : ℝ)..1, Fq q p) q := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hbox_sub : Icc (q - 1) (q + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip :=
    fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hFq_cont.mono hbox_sub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun q' hq'_ne hdist ↦ ?_⟩
  have hne : q' - q ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hq'_ne)
  have hlt1 : |q' - q| < 1 := by
    rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hltδ : |q' - q| < δ := by
    rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hc_q' : ContinuousOn (fun p ↦ F q' p) (Icc (0 : ℝ) 1) :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hc_q : ContinuousOn (fun p ↦ F q p) (Icc (0 : ℝ) 1) :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hc_Fq : ContinuousOn (fun p ↦ Fq q p) (Icc (0 : ℝ) 1) :=
    hFq_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨mem_univ _, hp⟩
  have hc_quot : ContinuousOn (fun p ↦ (F q' p - F q p) / (q' - q)) (Icc (0 : ℝ) 1) :=
    (hc_q'.sub hc_q).div_const (q' - q)
  have hslope_eq : slope (fun t ↦ ∫ p in (0 : ℝ)..1, F t p) q q' - ∫ p in (0 : ℝ)..1, Fq q p =
      ∫ p in (0 : ℝ)..1, ((F q' p - F q p) / (q' - q) - Fq q p) := by
    rw [slope_def_field, ← intervalIntegral.integral_sub
      (hc_q'.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc_q.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      ← intervalIntegral.integral_div, ← intervalIntegral.integral_sub
      (hc_quot.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc_Fq.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
  rw [Real.dist_eq, hslope_eq]
  have hle : |∫ p in (0 : ℝ)..1, ((F q' p - F q p) / (q' - q) - Fq q p)| ≤
      ∫ p in (0 : ℝ)..1, |(F q' p - F q p) / (q' - q) - Fq q p| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 1)
        (f := fun p ↦ (F q' p - F q p) / (q' - q) - Fq q p) zero_le_one
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1, |(F q' p - F q p) / (q' - q) - Fq q p| ≤ ε / 2 := by
    intro p hp
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hq'_ne) with hlt | hgt
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ F t p) (fun t ↦ Fq t p)
        hlt (fun t _ ↦ (hd t p hp).continuousAt.continuousWithinAt) (fun t _ ↦ hd t p hp)
      have hdiv : (F q' p - F q p) / (q' - q) = Fq ξ p := by
        have h1 : (F q' p - F q p) / (q' - q) = (F q p - F q' p) / (q - q') := by
          field_simp [hne, sub_ne_zero.mpr (ne_of_gt hlt)]; ring
        rw [h1, hξ_eq]
      rw [hdiv]
      have hξ_in : ξ ∈ Icc (q - 1) (q + 1) := by
        rw [abs_lt] at hlt1; constructor <;> linarith [hξ_mem.1, hξ_mem.2]
      have hξ_dist : dist (ξ, p) (q, p) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        rw [abs_lt] at hltδ ⊢; constructor <;> linarith [hξ_mem.1, hξ_mem.2]
      have hb := hδ_bound (ξ, p) ⟨hξ_in, hp⟩ (q, p) ⟨⟨by linarith, by linarith⟩, hp⟩ hξ_dist
      rw [Real.dist_eq] at hb; exact hb.le
    · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ F t p) (fun t ↦ Fq t p)
        hgt (fun t _ ↦ (hd t p hp).continuousAt.continuousWithinAt) (fun t _ ↦ hd t p hp)
      rw [← hξ_eq]
      have hξ_in : ξ ∈ Icc (q - 1) (q + 1) := by
        rw [abs_lt] at hlt1; constructor <;> linarith [hξ_mem.1, hξ_mem.2]
      have hξ_dist : dist (ξ, p) (q, p) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        rw [abs_lt] at hltδ ⊢; constructor <;> linarith [hξ_mem.1, hξ_mem.2]
      have hb := hδ_bound (ξ, p) ⟨hξ_in, hp⟩ (q, p) ⟨⟨by linarith, by linarith⟩, hp⟩ hξ_dist
      rw [Real.dist_eq] at hb; exact hb.le
  have hc_abs : ContinuousOn (fun p ↦ |(F q' p - F q p) / (q' - q) - Fq q p|) (Icc (0 : ℝ) 1) :=
    (hc_quot.sub hc_Fq).abs
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hc_abs.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
    intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hmono
  linarith

/-- Uniform limit of horizontal difference quotients $D_\tau F(q, p) = (F(q + \tau, p) - F(q, p))
/ \tau \to F_q(q, p)$ on $[a, b] \times [0, 1]$ as $\tau \to 0^+$. -/
theorem tendsto_diffQuot_uniformOn_rect {F Fq : ℝ → ℝ → ℝ}
    (hFq_cont : ContinuousOn (Function.uncurry Fq) closedUnitStrip)
    (hd : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun q' ↦ F q' p) (Fq q p) q)
    {a b : ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ δ → ∀ q ∈ Icc a b, ∀ p ∈ Icc (0 : ℝ) 1,
      |(F (q + τ) p - F q p) / τ - Fq q p| ≤ ε := by
  have hsub : Icc a (b + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (hFq_cont.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif ε hε
  refine ⟨min 1 (δ / 2), lt_min zero_lt_one (half_pos hδ), fun τ hτ_pos hτ_le q hq p hp ↦ ?_⟩
  have hτ_le1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
  have hτ_ltδ : τ < δ := lt_of_le_of_lt (hτ_le.trans (min_le_right _ _)) (half_lt_self hδ)
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ F t p) (fun t ↦ Fq t p)
    (by linarith : q < q + τ)
    (fun t _ ↦ (hd t p hp).continuousAt.continuousWithinAt) (fun t _ ↦ hd t p hp)
  have hslope : (F (q + τ) p - F q p) / τ = Fq ξ p := by
    simpa [add_sub_cancel_left] using hξ_eq.symm
  rw [hslope]
  have hξ_in : ξ ∈ Icc a (b + 1) := ⟨by linarith [hq.1, hξ_mem.1], by linarith [hq.2, hξ_mem.2]⟩
  have hq_in : q ∈ Icc a (b + 1) := ⟨hq.1, by linarith [hq.2]⟩
  have hdist : dist (ξ, p) (q, p) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      abs_of_pos (sub_pos.mpr hξ_mem.1)]
    linarith [hξ_mem.2]
  have hb := hδ_bound (ξ, p) ⟨hξ_in, hp⟩ (q, p) ⟨hq_in, hp⟩ hdist
  rw [Real.dist_eq] at hb; exact hb.le

end StripCalculus

/-! ### Cauchy–Schwarz, 2D Sobolev $H^1 \hookrightarrow L^{2m}$, and $L^{2m}$–Lipschitz bounds -/

section SobolevInterpolation

/-- Cauchy–Schwarz inequality for continuous functions on an interval $[a, b]$. -/
theorem cauchy_schwarz_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  set A := ∫ x in a..b, f x ^ 2
  set B := ∫ x in a..b, f x * g x
  set C := ∫ x in a..b, g x ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 + (2 * t) * (f x * g x) + g x ^ 2 := by ext x; ring
    have hi1 : IntervalIntegrable (fun x ↦ t ^ 2 * f x ^ 2) volume a b :=
      ((hf.pow 2).const_mul _).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable (fun x ↦ (2 * t) * (f x * g x)) volume a b :=
      ((hf.mul hg).const_mul _).intervalIntegrable_of_Icc hab
    have hi3 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable_of_Icc hab
    rw [hexp, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_contra hlt
    push Not at hlt
    have hB_ne : B ≠ 0 := by
      intro hB0; rw [hB0, zero_pow two_ne_zero, ← hA0, zero_mul] at hlt; linarith
    have h := hquad (-(C + 1) / (2 * B))
    rw [← hA0, zero_mul, zero_add] at h
    have heq : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hB_ne]
    linarith
  · have h := hquad (-B / A)
    have hmul := mul_nonneg hA_pos.le h
    have hid : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    linarith

/-- Two-dimensional Cauchy–Schwarz inequality on a closed strip rectangle $[a, b] \times [0, 1]$. -/
theorem cauchy_schwarz_rect {f g : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc (0 : ℝ) 1))
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    (∫ q in a..b, ∫ p in (0 : ℝ)..1, f q p * g q p) ^ 2 ≤
      (∫ q in a..b, ∫ p in (0 : ℝ)..1, f q p ^ 2) *
        (∫ q in a..b, ∫ p in (0 : ℝ)..1, g q p ^ 2) := by
  set A := ∫ q in a..b, ∫ p in (0 : ℝ)..1, f q p ^ 2
  set B := ∫ q in a..b, ∫ p in (0 : ℝ)..1, f q p * g q p
  set C := ∫ q in a..b, ∫ p in (0 : ℝ)..1, g q p ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ q in a..b, ∫ p in (0 : ℝ)..1, (t * f q p + g q p) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hinner : ∀ q ∈ Icc a b,
        (∫ p in (0 : ℝ)..1, (t * f q p + g q p) ^ 2) =
          t ^ 2 * (∫ p in (0 : ℝ)..1, f q p ^ 2) +
            (2 * t) * (∫ p in (0 : ℝ)..1, f q p * g q p) +
            (∫ p in (0 : ℝ)..1, g q p ^ 2) := by
      intro q hq
      have hfq : ContinuousOn (fun p ↦ f q p) (Icc (0 : ℝ) 1) :=
        hf.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
      have hgq : ContinuousOn (fun p ↦ g q p) (Icc (0 : ℝ) 1) :=
        hg.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
      have hexp : (fun p ↦ (t * f q p + g q p) ^ 2) =
          fun p ↦ t ^ 2 * f q p ^ 2 + (2 * t) * (f q p * g q p) + g q p ^ 2 := by ext p; ring
      have hi1 : IntervalIntegrable (fun p ↦ t ^ 2 * f q p ^ 2) volume 0 1 :=
        ((hfq.pow 2).const_mul _).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun p ↦ (2 * t) * (f q p * g q p)) volume 0 1 :=
        ((hfq.mul hgq).const_mul _).intervalIntegrable_of_Icc zero_le_one
      have hi3 : IntervalIntegrable (fun p ↦ g q p ^ 2) volume 0 1 :=
        (hgq.pow 2).intervalIntegrable_of_Icc zero_le_one
      rw [hexp, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcongr : (∫ q in a..b, ∫ p in (0 : ℝ)..1, (t * f q p + g q p) ^ 2) =
        ∫ q in a..b, (t ^ 2 * (∫ p in (0 : ℝ)..1, f q p ^ 2) +
          (2 * t) * (∫ p in (0 : ℝ)..1, f q p * g q p) + (∫ p in (0 : ℝ)..1, g q p ^ 2)) :=
      intervalIntegral.integral_congr fun q hq ↦ hinner q (by rwa [uIcc_of_le hab] at hq)
    rw [hcongr] at hnn
    have hc1 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, f q p ^ 2) (Icc a b) :=
      continuousOn_intervalIntegral_p (F := fun q p ↦ f q p ^ 2)
        (show ContinuousOn (Function.uncurry fun q p ↦ f q p ^ 2) _ from hf.pow 2)
    have hc2 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, f q p * g q p) (Icc a b) :=
      continuousOn_intervalIntegral_p (F := fun q p ↦ f q p * g q p)
        (show ContinuousOn (Function.uncurry fun q p ↦ f q p * g q p) _ from hf.mul hg)
    have hc3 : ContinuousOn (fun q ↦ ∫ p in (0 : ℝ)..1, g q p ^ 2) (Icc a b) :=
      continuousOn_intervalIntegral_p (F := fun q p ↦ g q p ^ 2)
        (show ContinuousOn (Function.uncurry fun q p ↦ g q p ^ 2) _ from hg.pow 2)
    have hi1 : IntervalIntegrable (fun q ↦ t ^ 2 * ∫ p in (0 : ℝ)..1, f q p ^ 2) volume a b :=
      (hc1.const_mul _).intervalIntegrable_of_Icc hab
    have hi2 : IntervalIntegrable
        (fun q ↦ (2 * t) * ∫ p in (0 : ℝ)..1, f q p * g q p) volume a b :=
      (hc2.const_mul _).intervalIntegrable_of_Icc hab
    have hi3 : IntervalIntegrable (fun q ↦ ∫ p in (0 : ℝ)..1, g q p ^ 2) volume a b :=
      hc3.intervalIntegrable_of_Icc hab
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_contra hlt
    push Not at hlt
    have hB_ne : B ≠ 0 := by
      intro hB0; rw [hB0, zero_pow two_ne_zero, ← hA0, zero_mul] at hlt; linarith
    have h := hquad (-(C + 1) / (2 * B))
    rw [← hA0, zero_mul, zero_add] at h
    have heq : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hB_ne]
    linarith
  · have h := hquad (-B / A)
    have hmul := mul_nonneg hA_pos.le h
    have hid : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    linarith

private lemma hasDerivAt_abs_pow_succ {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * x * |x| ^ (r - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ |t| ^ (r + 1)) =ᶠ[𝓝 x] fun t ↦ (-t) ^ (r + 1) :=
      Filter.mem_of_superset (Iio_mem_nhds hx) fun t ht ↦ by
        change |t| ^ (r + 1) = (-t) ^ (r + 1); rw [abs_of_neg ht]
    have hd := ((hasDerivAt_id x).neg.pow (r + 1)).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    rw [abs_of_neg hx]
    have hpow : (-x) ^ r = (-x) ^ (r - 1) * (-x) := by rw [← pow_succ, Nat.sub_add_cancel hr]
    simp only [Nat.add_sub_cancel, Pi.neg_apply, id_eq, hpow]
    ring
  · rw [mul_zero, zero_mul]
    rw [hasDerivAt_iff_tendsto_slope]
    have hbound : ∀ t : ℝ, t ≠ 0 → |slope (fun y : ℝ ↦ |y| ^ (r + 1)) 0 t| ≤ |t| ^ r := by
      intro t ht
      rw [slope_def_field, abs_zero, zero_pow (Nat.succ_ne_zero r), sub_zero, sub_zero,
        abs_div, abs_of_nonneg (pow_nonneg (abs_nonneg t) _), pow_succ,
        mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht)]
    have hzero : Tendsto (fun t : ℝ ↦ |t| ^ r) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ |t| ^ r) (𝓝 (0 : ℝ)) (𝓝 (|0| ^ r)) :=
        (continuous_abs.pow r).continuousAt
      rw [abs_zero, zero_pow (by omega)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' (Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hbound t (mem_compl_singleton_iff.mp ht)) hzero
  · have hev : (fun t : ℝ ↦ |t| ^ (r + 1)) =ᶠ[𝓝 x] fun t ↦ t ^ (r + 1) :=
      Filter.mem_of_superset (Ioi_mem_nhds hx) fun t ht ↦ by
        change |t| ^ (r + 1) = t ^ (r + 1); rw [abs_of_pos ht]
    have hd := ((hasDerivAt_id x).pow (r + 1)).congr_of_eventuallyEq hev
    refine hd.congr_deriv ?_
    rw [abs_of_pos hx]
    have hpow : x ^ r = x ^ (r - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hr]
    simp only [Nat.add_sub_cancel, id_eq, hpow]
    ring

private lemma abs_pow_succ_le_integral_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : b - a = 1)
    {m : ℕ} (hm : 1 ≤ m)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hc_f : ContinuousOn f (Icc a b)) (hc_f' : ContinuousOn f' (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    |f x| ^ (m + 1) ≤
      ∫ t in a..b, (|f t| ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t|) := by
  have hle : a ≤ b := by linarith
  have hcomp_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ |f τ| ^ (m + 1))
        ((((m + 1 : ℕ) : ℝ) * f t * |f t| ^ (m - 1)) * f' t) (Icc a b) t := fun t ht ↦
    (hasDerivAt_abs_pow_succ hm (f t)).comp_hasDerivWithinAt t (hd t ht)
  have hcont_d : ContinuousOn
      (fun t ↦ (((m + 1 : ℕ) : ℝ) * f t * |f t| ^ (m - 1)) * f' t) (Icc a b) :=
    (((continuousOn_const.mul hc_f).mul (hc_f.abs.pow (m - 1))).mul hc_f')
  have hpoint : ∀ y ∈ Icc a b, |f x| ^ (m + 1) ≤
      |f y| ^ (m + 1) + ∫ t in a..b, ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t| := by
    intro y hy
    have hdiff_le : |(|f x| ^ (m + 1)) - |f y| ^ (m + 1)| ≤
        ∫ t in a..b, ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t| := by
      have hftc : |f x| ^ (m + 1) - |f y| ^ (m + 1) =
          ∫ t in y..x, (((m + 1 : ℕ) : ℝ) * f t * |f t| ^ (m - 1)) * f' t := by
        rcases le_total y x with hyx | hxy
        · have hsub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
          exact (integral_eq_sub_of_hasDerivWithinAt_Icc hyx
            (fun t ht ↦ (hcomp_deriv t (hsub ht)).mono hsub) (hcont_d.mono hsub)).symm
        · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
          rw [intervalIntegral.integral_symm,
            integral_eq_sub_of_hasDerivWithinAt_Icc hxy
              (fun t ht ↦ (hcomp_deriv t (hsub ht)).mono hsub) (hcont_d.mono hsub)]
          ring
      rw [hftc]
      have hnorm_d : ∀ t : ℝ,
          |(((m + 1 : ℕ) : ℝ) * f t * |f t| ^ (m - 1)) * f' t| =
            ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t| := by
        intro t
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1)),
          abs_of_nonneg (pow_nonneg (abs_nonneg (f t)) (m - 1))]
        have hpow : |f t| ^ m = |f t| ^ (m - 1) * |f t| := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
        rw [hpow]; ring
      have hbound_yx : |∫ t in y..x, (((m + 1 : ℕ) : ℝ) * f t * |f t| ^ (m - 1)) * f' t| ≤
          ∫ t in min y x..max y x, ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t| := by
        rcases le_total y x with hyx | hxy
        · rw [min_eq_left hyx, max_eq_right hyx]
          simpa only [Real.norm_eq_abs, hnorm_d] using
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := y) (b := x)
              (f := fun t ↦ (((m + 1 : ℕ) : ℝ) * f t * |f t| ^ (m - 1)) * f' t) hyx
        · rw [min_eq_right hxy, max_eq_left hxy, intervalIntegral.integral_symm, abs_neg]
          simpa only [Real.norm_eq_abs, hnorm_d] using
            intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := x) (b := y)
              (f := fun t ↦ (((m + 1 : ℕ) : ℝ) * f t * |f t| ^ (m - 1)) * f' t) hxy
      have hsub_int : (∫ t in min y x..max y x, ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t|) ≤
          ∫ t in a..b, ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t| := by
        have hcont_g : ContinuousOn (fun t ↦ ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t|) (Icc a b) :=
          (continuousOn_const.mul (hc_f.abs.pow m)).mul hc_f'.abs
        have hmin_ge : a ≤ min y x := le_min hy.1 hx.1
        have hmax_le : max y x ≤ b := max_le hy.2 hx.2
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          ((hcont_g.mono (Icc_subset_Icc_right
            (min_le_max.trans hmax_le))).intervalIntegrable_of_Icc (μ := volume) hmin_ge)
          ((hcont_g.mono (Icc_subset_Icc hmin_ge hmax_le)).intervalIntegrable_of_Icc
            (μ := volume) min_le_max)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          ((hcont_g.mono (Icc_subset_Icc_right hmax_le)).intervalIntegrable_of_Icc
            (μ := volume) (hmin_ge.trans min_le_max))
          ((hcont_g.mono (Icc_subset_Icc_left
            (hmin_ge.trans min_le_max))).intervalIntegrable_of_Icc (μ := volume) hmax_le)
        have hnn1 : 0 ≤ ∫ t in a..min y x, ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t| :=
          intervalIntegral.integral_nonneg hmin_ge fun _ _ ↦ by positivity
        have hnn2 : 0 ≤ ∫ t in max y x..b, ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t| :=
          intervalIntegral.integral_nonneg hmax_le fun _ _ ↦ by positivity
        linarith
      exact hbound_yx.trans hsub_int
    linarith [(abs_le.mp hdiff_le).2]
  have hc_p1 : ContinuousOn (fun t ↦ |f t| ^ (m + 1)) (Icc a b) := hc_f.abs.pow (m + 1)
  have hc_p2 : ContinuousOn (fun t ↦ ((m + 1 : ℕ) : ℝ) * |f t| ^ m * |f' t|) (Icc a b) :=
    (continuousOn_const.mul (hc_f.abs.pow m)).mul hc_f'.abs
  have hint := intervalIntegral.integral_mono_on hle intervalIntegrable_const
    ((hc_p1.intervalIntegrable_of_Icc (μ := volume) hle).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul, hab, one_mul,
    intervalIntegral.integral_add (hc_p1.intervalIntegrable_of_Icc (μ := volume) hle)
      intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, hab, one_mul,
    ← intervalIntegral.integral_add (hc_p1.intervalIntegrable_of_Icc (μ := volume) hle)
      (hc_p2.intervalIntegrable_of_Icc (μ := volume) hle)] at hint
  exact hint

/-- Elementary two-dimensional Sobolev embedding $H^1([a, a + 1] \times [0, 1]) \hookrightarrow
L^{2m}$ for every $m \ge 1$ and $g \in C^1(\overline{S})$. -/
theorem sobolev_L2m_box_le {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) closedUnitStrip) (a : ℝ) :
    ∀ m : ℕ, 1 ≤ m →
      (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ (2 * m)) ≤
        (((m + 1).factorial : ℕ) : ℝ) ^ 2 *
          (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
            (g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2)) ^ m := by
  have hab : a ≤ a + 1 := by linarith
  have hsub : Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1 ⊆ closedUnitStrip := fun _ hz ↦ ⟨mem_univ _, hz.2⟩
  have hcg : ContinuousOn (Function.uncurry g) (Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1) :=
    hg.continuousOn.mono hsub
  have hcq : ContinuousOn (Function.uncurry (stripDerivQ g)) (Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivQ_of_contDiffOn_one hg).mono hsub
  have hcp : ContinuousOn (Function.uncurry (stripDerivP g)) (Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_stripDerivP_of_contDiffOn_one hg).mono hsub
  set E := ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
    (g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2)
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg hab fun _ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    have hle : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ 2) ≤ E := by
      refine intervalIntegral.integral_mono_on hab
        ((continuousOn_intervalIntegral_p (F := fun q p ↦ g q p ^ 2)
          (show ContinuousOn (Function.uncurry fun q p ↦ g q p ^ 2) _ from
            hcg.pow 2)).intervalIntegrable_of_Icc hab)
        ((continuousOn_intervalIntegral_p
          (F := fun q p ↦ g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2)
          (show ContinuousOn (Function.uncurry fun q p ↦
            g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2) _ from
              ((hcg.pow 2).add (hcq.pow 2)).add (hcp.pow 2))).intervalIntegrable_of_Icc hab)
        fun q hq ↦ ?_
      have hcg_q : ContinuousOn (fun p ↦ g q p) (Icc (0 : ℝ) 1) :=
        hcg.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
      have hcq_q : ContinuousOn (fun p ↦ stripDerivQ g q p) (Icc (0 : ℝ) 1) :=
        hcq.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
      have hcp_q : ContinuousOn (fun p ↦ stripDerivP g q p) (Icc (0 : ℝ) 1) :=
        hcp.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hq, hp⟩
      exact intervalIntegral.integral_mono_on zero_le_one
        ((hcg_q.pow 2).intervalIntegrable_of_Icc zero_le_one)
        ((((hcg_q.pow 2).add (hcq_q.pow 2)).add (hcp_q.pow 2)).intervalIntegrable_of_Icc
          zero_le_one)
        fun p _ ↦ by linarith [sq_nonneg (stripDerivQ g q p), sq_nonneg (stripDerivP g q p)]
    have hfac : ((((1 + 1).factorial : ℕ) : ℝ) ^ 2) = 4 := by norm_num [Nat.factorial]
    rw [hfac, pow_one, mul_one]; linarith
  | succ k hk ih =>
    let A : ℝ → ℝ := fun p ↦
      ∫ t in a..(a + 1), (|g t p| ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * |g t p| ^ k * |stripDerivQ g t p|)
    let B : ℝ → ℝ := fun q ↦
      ∫ τ in (0 : ℝ)..1, (|g q τ| ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * |g q τ| ^ k * |stripDerivP g q τ|)
    have hc_FA : ContinuousOn (Function.uncurry fun t p ↦
        |g t p| ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * |g t p| ^ k * |stripDerivQ g t p|)
        (Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1) :=
      (hcg.abs.pow (k + 1)).add ((continuousOn_const.mul (hcg.abs.pow k)).mul hcq.abs)
    have hc_FB : ContinuousOn (Function.uncurry fun q τ ↦
        |g q τ| ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * |g q τ| ^ k * |stripDerivP g q τ|)
        (Icc a (a + 1) ×ˢ Icc (0 : ℝ) 1) :=
      (hcg.abs.pow (k + 1)).add ((continuousOn_const.mul (hcg.abs.pow k)).mul hcp.abs)
    have hcA : ContinuousOn A (Icc (0 : ℝ) 1) := continuousOn_intervalIntegral_q hab hc_FA
    have hcB : ContinuousOn B (Icc a (a + 1)) := continuousOn_intervalIntegral_p hc_FB
    have hA_bound : ∀ q ∈ Icc a (a + 1), ∀ p ∈ Icc (0 : ℝ) 1, |g q p| ^ (k + 1) ≤ A p :=
      fun q hq p hp ↦ abs_pow_succ_le_integral_Icc (by ring) hk
        (fun t _ ↦ (hasDerivAt_q_of_contDiffOn_one hg hp).hasDerivWithinAt)
        (hcg.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hp⟩)
        (hcq.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hp⟩) hq
    have hB_bound : ∀ q ∈ Icc a (a + 1), ∀ p ∈ Icc (0 : ℝ) 1, |g q p| ^ (k + 1) ≤ B q :=
      fun q hq p hp ↦ abs_pow_succ_le_integral_Icc (by ring) hk
        (fun τ hτ ↦ hasDerivWithinAt_p_of_contDiffOn_one hg hτ)
        (hcg.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hq, hτ⟩)
        (hcp.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hq, hτ⟩) hp
    have hprod_le : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ (2 * (k + 1))) ≤
        (∫ q in a..(a + 1), B q) * (∫ p in (0 : ℝ)..1, A p) := by
      have hinner : ∀ q ∈ Icc a (a + 1),
          (∫ p in (0 : ℝ)..1, g q p ^ (2 * (k + 1))) ≤ B q * ∫ p in (0 : ℝ)..1, A p := by
        intro q hq
        have hpt : ∀ p ∈ Icc (0 : ℝ) 1, g q p ^ (2 * (k + 1)) ≤ B q * A p := fun p hp ↦ by
          have heq : g q p ^ (2 * (k + 1)) = |g q p| ^ (k + 1) * |g q p| ^ (k + 1) := by
            rw [← pow_add, show k + 1 + (k + 1) = 2 * (k + 1) by omega]
            conv_rhs => rw [pow_mul, sq_abs, ← pow_mul]
          rw [heq]
          exact mul_le_mul (hB_bound q hq p hp) (hA_bound q hq p hp)
            (pow_nonneg (abs_nonneg _) _)
            (le_trans (pow_nonneg (abs_nonneg _) _) (hB_bound q hq p hp))
        have hle1 := intervalIntegral.integral_mono_on zero_le_one
          (((hcg.pow (2 * (k + 1))).comp (continuousOn_const.prodMk continuousOn_id)
            fun p hp ↦ ⟨hq, hp⟩).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
          ((hcA.const_mul (B q)).intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt
        rwa [intervalIntegral.integral_const_mul] at hle1
      have houter := intervalIntegral.integral_mono_on hab
        ((continuousOn_intervalIntegral_p (F := fun q p ↦ g q p ^ (2 * (k + 1)))
          (show ContinuousOn (Function.uncurry fun q p ↦ g q p ^ (2 * (k + 1))) _ from
            hcg.pow (2 * (k + 1)))).intervalIntegrable_of_Icc (μ := volume) hab)
        ((hcB.mul_const _).intervalIntegrable_of_Icc (μ := volume) hab) hinner
      rwa [intervalIntegral.integral_mul_const] at houter
    set cK : ℝ := (((k + 1).factorial : ℕ) : ℝ) ^ 2
    have hA_sq : (∫ p in (0 : ℝ)..1, A p) ^ 2 ≤ ((k + 2 : ℝ) ^ 2 * cK) * E ^ (k + 1) := by
      have hswap : (∫ p in (0 : ℝ)..1, A p) =
          ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
            |g q p| ^ k * (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|) := by
        rw [← intervalIntegral_swap_rect hab hc_FA]
        refine intervalIntegral.integral_congr fun q _ ↦
          intervalIntegral.integral_congr fun p _ ↦ ?_
        rw [pow_succ]; ring
      rw [hswap]
      have hcs := cauchy_schwarz_rect hab
        (f := fun q p ↦ |g q p| ^ k)
        (g := fun q p ↦ |g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|)
        (show ContinuousOn (Function.uncurry fun q p ↦ |g q p| ^ k) _ from hcg.abs.pow k)
        (show ContinuousOn (Function.uncurry fun q p ↦
          |g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|) _ from
            hcg.abs.add (continuousOn_const.mul hcq.abs))
      have hpow2 : ∀ q p, (|g q p| ^ k) ^ 2 = g q p ^ (2 * k) := fun q p ↦ by
        rw [← pow_mul, mul_comm, pow_mul, sq_abs, ← pow_mul]
      rw [show (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, (|g q p| ^ k) ^ 2) =
          ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ (2 * k) by simp_rw [hpow2]] at hcs
      have hlin_le : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
            (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|) ^ 2) ≤ (k + 2 : ℝ) ^ 2 * E := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hab
          ((continuousOn_intervalIntegral_p
            (F := fun q p ↦ (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|) ^ 2)
            (show ContinuousOn (Function.uncurry fun q p ↦
              (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|) ^ 2) _ from
                (hcg.abs.add (continuousOn_const.mul hcq.abs)).pow 2)).intervalIntegrable_of_Icc
            hab)
          (((continuousOn_intervalIntegral_p
            (F := fun q p ↦ g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2)
            (show ContinuousOn (Function.uncurry fun q p ↦
              g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2) _ from
                ((hcg.pow 2).add (hcq.pow 2)).add (hcp.pow 2))).const_mul
              ((k + 2 : ℝ) ^ 2)).intervalIntegrable_of_Icc hab)
          fun q hq ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((((hcg.abs.add (continuousOn_const.mul hcq.abs)).pow 2).comp
            (continuousOn_const.prodMk continuousOn_id)
            fun p hp ↦ ⟨hq, hp⟩).intervalIntegrable_of_Icc zero_le_one)
          (((((hcg.pow 2).add (hcq.pow 2)).add (hcp.pow 2)).const_mul ((k + 2 : ℝ) ^ 2) |>.comp
            (continuousOn_const.prodMk continuousOn_id)
            fun p hp ↦ ⟨hq, hp⟩).intervalIntegrable_of_Icc zero_le_one)
          fun p _ ↦ ?_
        have h1 : (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|) ^ 2 ≤
            (1 + ((k + 1 : ℕ) : ℝ) ^ 2) * (g q p ^ 2 + stripDerivQ g q p ^ 2) := by
          have hsq := sq_nonneg (((k + 1 : ℕ) : ℝ) * |g q p| - |stripDerivQ g q p|)
          nlinarith [sq_abs (g q p), sq_abs (stripDerivQ g q p)]
        have h2 : (1 + ((k + 1 : ℕ) : ℝ) ^ 2) ≤ (k + 2 : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [sq_nonneg (g q p), sq_nonneg (stripDerivQ g q p),
          sq_nonneg (stripDerivP g q p)]
      have hI_nn : 0 ≤ ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ (2 * k) :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hmul := mul_le_mul ih hlin_le
        (intervalIntegral.integral_nonneg hab fun _ _ ↦
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (pow_nonneg hE_nn k))
      calc (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
              |g q p| ^ k * (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|)) ^ 2
          ≤ (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ (2 * k)) *
              (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
                (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivQ g q p|) ^ 2) := hcs
        _ ≤ (cK * E ^ k) * ((k + 2 : ℝ) ^ 2 * E) := hmul
        _ = ((k + 2 : ℝ) ^ 2 * cK) * E ^ (k + 1) := by rw [pow_succ]; ring
    have hB_sq : (∫ q in a..(a + 1), B q) ^ 2 ≤ ((k + 2 : ℝ) ^ 2 * cK) * E ^ (k + 1) := by
      have hrew : (∫ q in a..(a + 1), B q) =
          ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
            |g q p| ^ k * (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|) := by
        refine intervalIntegral.integral_congr fun q _ ↦
          intervalIntegral.integral_congr fun p _ ↦ ?_
        rw [pow_succ]; ring
      rw [hrew]
      have hcs := cauchy_schwarz_rect hab
        (f := fun q p ↦ |g q p| ^ k)
        (g := fun q p ↦ |g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|)
        (show ContinuousOn (Function.uncurry fun q p ↦ |g q p| ^ k) _ from hcg.abs.pow k)
        (show ContinuousOn (Function.uncurry fun q p ↦
          |g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|) _ from
            hcg.abs.add (continuousOn_const.mul hcp.abs))
      have hpow2 : ∀ q p, (|g q p| ^ k) ^ 2 = g q p ^ (2 * k) := fun q p ↦ by
        rw [← pow_mul, mul_comm, pow_mul, sq_abs, ← pow_mul]
      rw [show (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, (|g q p| ^ k) ^ 2) =
          ∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ (2 * k) by simp_rw [hpow2]] at hcs
      have hlin_le : (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
            (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|) ^ 2) ≤ (k + 2 : ℝ) ^ 2 * E := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hab
          ((continuousOn_intervalIntegral_p
            (F := fun q p ↦ (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|) ^ 2)
            (show ContinuousOn (Function.uncurry fun q p ↦
              (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|) ^ 2) _ from
                (hcg.abs.add (continuousOn_const.mul hcp.abs)).pow 2)).intervalIntegrable_of_Icc
            hab)
          (((continuousOn_intervalIntegral_p
            (F := fun q p ↦ g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2)
            (show ContinuousOn (Function.uncurry fun q p ↦
              g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2) _ from
                ((hcg.pow 2).add (hcq.pow 2)).add (hcp.pow 2))).const_mul
              ((k + 2 : ℝ) ^ 2)).intervalIntegrable_of_Icc hab)
          fun q hq ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((((hcg.abs.add (continuousOn_const.mul hcp.abs)).pow 2).comp
            (continuousOn_const.prodMk continuousOn_id)
            fun p hp ↦ ⟨hq, hp⟩).intervalIntegrable_of_Icc zero_le_one)
          (((((hcg.pow 2).add (hcq.pow 2)).add (hcp.pow 2)).const_mul ((k + 2 : ℝ) ^ 2) |>.comp
            (continuousOn_const.prodMk continuousOn_id)
            fun p hp ↦ ⟨hq, hp⟩).intervalIntegrable_of_Icc zero_le_one)
          fun p _ ↦ ?_
        have h1 : (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|) ^ 2 ≤
            (1 + ((k + 1 : ℕ) : ℝ) ^ 2) * (g q p ^ 2 + stripDerivP g q p ^ 2) := by
          have hsq := sq_nonneg (((k + 1 : ℕ) : ℝ) * |g q p| - |stripDerivP g q p|)
          nlinarith [sq_abs (g q p), sq_abs (stripDerivP g q p)]
        have h2 : (1 + ((k + 1 : ℕ) : ℝ) ^ 2) ≤ (k + 2 : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [sq_nonneg (g q p), sq_nonneg (stripDerivQ g q p),
          sq_nonneg (stripDerivP g q p)]
      have hmul := mul_le_mul ih hlin_le
        (intervalIntegral.integral_nonneg hab fun _ _ ↦
          intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (pow_nonneg hE_nn k))
      calc (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
              |g q p| ^ k * (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|)) ^ 2
          ≤ (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1, g q p ^ (2 * k)) *
              (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
                (|g q p| + ((k + 1 : ℕ) : ℝ) * |stripDerivP g q p|) ^ 2) := hcs
        _ ≤ (cK * E ^ k) * ((k + 2 : ℝ) ^ 2 * E) := hmul
        _ = ((k + 2 : ℝ) ^ 2 * cK) * E ^ (k + 1) := by rw [pow_succ]; ring
    have hfac_eq : (((((k + 1 + 1).factorial : ℕ) : ℝ) ^ 2)) = (k + 2 : ℝ) ^ 2 * cK := by
      dsimp only [cK]
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
    rw [hfac_eq]
    have hxy := sq_nonneg ((∫ q in a..(a + 1), B q) - (∫ p in (0 : ℝ)..1, A p))
    nlinarith [hprod_le, hA_sq, hB_sq]

/-- Exponential $L^\infty$ interpolation from unit-box $H^1$ decay and a global Lipschitz bound:
if $g \in C^1(\overline{S})$ is $L$-Lipschitz on $[Q_0, \infty) \times [0, 1]$ and
$\|g\|_{H^1([a, a+1] \times [0, 1])}^2 \le C_E e^{-2 \sigma a}$ for all $a \ge Q_0 \ge 0$, then
for every $m \ge 1$ there exists $K > 0$ such that
$|g(q, p)| \le K e^{-(m / (m + 1)) \sigma q}$ on $[Q_0, \infty) \times [0, 1]$. -/
theorem sup_exp_of_H1_exp_and_lipschitz {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) closedUnitStrip)
    {Q₀ L σ C_E : ℝ} (hQ₀ : 0 ≤ Q₀) (hL : 0 < L) (hσ : 0 < σ) (hC_E : 0 < C_E)
    (hlip : ∀ q₁ q₂ p₁ p₂ : ℝ, Q₀ ≤ q₁ → Q₀ ≤ q₂ → p₁ ∈ Icc (0 : ℝ) 1 → p₂ ∈ Icc (0 : ℝ) 1 →
      |g q₁ p₁ - g q₂ p₂| ≤ L * (|q₁ - q₂| + |p₁ - p₂|))
    (hH1 : ∀ a ≥ Q₀,
      (∫ q in a..(a + 1), ∫ p in (0 : ℝ)..1,
        (g q p ^ 2 + stripDerivQ g q p ^ 2 + stripDerivP g q p ^ 2)) ≤
        C_E * Real.exp (-2 * σ * a))
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ K > 0, ∀ q ≥ Q₀, ∀ p ∈ Icc (0 : ℝ) 1,
      |g q p| ≤ K * Real.exp (-(((m : ℝ) / ((m : ℝ) + 1)) * σ) * q) := by
  let cM : ℝ := (((m + 1).factorial : ℕ) : ℝ) ^ 2 * C_E ^ m
  have hcM_pos : 0 < cM := by
    have hf : (0 : ℝ) < ((m + 1).factorial : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  let K : ℝ := max 1 (max (16 * L ^ 2 * 4 ^ m * cM) (4 * 4 ^ m * cM))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  let γ : ℝ := ((m : ℝ) / ((m : ℝ) + 1)) * σ
  refine ⟨K, hK_pos, fun q hq p hp ↦ ?_⟩
  set A := |g q p|
  rcases eq_or_lt_of_le (show 0 ≤ A from abs_nonneg _) with hA0 | hA_pos
  · rw [← hA0]; positivity
  have hL2m : (∫ t in q..(q + 1), ∫ τ in (0 : ℝ)..1, g t τ ^ (2 * m)) ≤
      cM * Real.exp (-2 * (m : ℝ) * σ * q) := by
    have h1 := sobolev_L2m_box_le hg q m hm
    have h2 : (∫ t in q..(q + 1), ∫ τ in (0 : ℝ)..1,
        (g t τ ^ 2 + stripDerivQ g t τ ^ 2 + stripDerivP g t τ ^ 2)) ^ m ≤
        (C_E * Real.exp (-2 * σ * q)) ^ m :=
      pow_le_pow_left₀ (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by positivity) (hH1 q hq) m
    have h3 : (C_E * Real.exp (-2 * σ * q)) ^ m = C_E ^ m * Real.exp (-2 * (m : ℝ) * σ * q) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 1; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg (((m + 1).factorial : ℕ) : ℝ))
    calc (∫ t in q..(q + 1), ∫ τ in (0 : ℝ)..1, g t τ ^ (2 * m))
        ≤ (((m + 1).factorial : ℕ) : ℝ) ^ 2 * (C_E * Real.exp (-2 * σ * q)) ^ m := h1.trans hmul
      _ = cM * Real.exp (-2 * (m : ℝ) * σ * q) := by rw [h3]; dsimp only [cM]; ring
  let r : ℝ := min (1 / 2) (A / (4 * L))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_le_AL : r ≤ A / (4 * L) := min_le_right _ _
  let pL : ℝ := if p + r ≤ 1 then p else p - r
  have hpL_nn : 0 ≤ pL := by
    dsimp only [pL]; split_ifs with h
    · exact hp.1
    · linarith
  have hpL_top : pL + r ≤ 1 := by
    dsimp only [pL]; split_ifs with h
    · exact h
    · linarith [hp.2]
  have hpL_dist : ∀ τ ∈ Icc pL (pL + r), |τ - p| ≤ r := by
    intro τ hτ
    dsimp only [pL] at hτ
    split_ifs at hτ with h
    · rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    · rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
  have hsub_box : r ^ 2 * (A / 2) ^ (2 * m) ≤
      ∫ t in q..(q + 1), ∫ τ in (0 : ℝ)..1, g t τ ^ (2 * m) := by
    have hcg : ContinuousOn (Function.uncurry g) (Icc q (q + 1) ×ˢ Icc (0 : ℝ) 1) :=
      hg.continuousOn.mono fun _ hz ↦ ⟨mem_univ _, hz.2⟩
    have hinner : ∀ t ∈ Icc q (q + r),
        r * (A / 2) ^ (2 * m) ≤ ∫ τ in (0 : ℝ)..1, g t τ ^ (2 * m) := by
      intro t ht
      have ht_in : t ∈ Icc q (q + 1) := ⟨ht.1, by linarith [ht.2, hr_le_half]⟩
      have hcg_t : ContinuousOn (fun τ ↦ g t τ ^ (2 * m)) (Icc (0 : ℝ) 1) :=
        (hcg.pow (2 * m)).comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨ht_in, hτ⟩
      have hpt : ∀ τ ∈ Icc pL (pL + r), (A / 2) ^ (2 * m) ≤ g t τ ^ (2 * m) := by
        intro τ hτ
        have hτ_in : τ ∈ Icc (0 : ℝ) 1 := ⟨hpL_nn.trans hτ.1, hτ.2.trans hpL_top⟩
        have hlip_pt := hlip t q τ p (hq.trans ht.1) hq hτ_in hp
        have hdt : |t - q| ≤ r := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
        have hdτ : |τ - p| ≤ r := hpL_dist τ hτ
        have h2Lr : L * (|t - q| + |τ - p|) ≤ A / 2 := by
          have h1 : |t - q| + |τ - p| ≤ 2 * r := by linarith
          have h2 : L * (2 * r) ≤ L * (2 * (A / (4 * L))) := by
            nlinarith [hr_le_AL, hL]
          have h3 : L * (2 * (A / (4 * L))) = A / 2 := by field_simp [hL.ne']; ring
          nlinarith
        have hage : A / 2 ≤ |g t τ| := by
          have htri : |g q p| - |g t τ| ≤ |g t τ - g q p| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          linarith
        have hpow_eq : g t τ ^ (2 * m) = |g t τ| ^ (2 * m) := by
          conv_rhs => rw [pow_mul, sq_abs, ← pow_mul]
        rw [hpow_eq]
        exact pow_le_pow_left₀ (by positivity) hage (2 * m)
      have h1 := intervalIntegral.integral_mono_on (by linarith : pL ≤ pL + r)
        intervalIntegrable_const
        ((hcg_t.mono (Icc_subset_Icc hpL_nn hpL_top)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h1
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        ((hcg_t.mono (Icc_subset_Icc_right (by linarith : pL ≤ 1))).intervalIntegrable_of_Icc
          (μ := volume) hpL_nn)
        ((hcg_t.mono (Icc_subset_Icc hpL_nn hpL_top)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        ((hcg_t.mono (Icc_subset_Icc_right hpL_top)).intervalIntegrable_of_Icc
          (μ := volume) (by linarith))
        ((hcg_t.mono (Icc_subset_Icc_left (by linarith : 0 ≤ pL + r))).intervalIntegrable_of_Icc
          (μ := volume) hpL_top)
      have hnn1 : 0 ≤ ∫ τ in (0 : ℝ)..pL, g t τ ^ (2 * m) :=
        intervalIntegral.integral_nonneg hpL_nn fun _ _ ↦ by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hnn2 : 0 ≤ ∫ τ in (pL + r)..1, g t τ ^ (2 * m) :=
        intervalIntegral.integral_nonneg hpL_top fun _ _ ↦ by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      linarith
    have hc_int : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..1, g t τ ^ (2 * m)) (Icc q (q + 1)) :=
      continuousOn_intervalIntegral_p (F := fun t τ ↦ g t τ ^ (2 * m))
        (show ContinuousOn (Function.uncurry fun t τ ↦ g t τ ^ (2 * m)) _ from hcg.pow (2 * m))
    have h2 := intervalIntegral.integral_mono_on (by linarith : q ≤ q + r)
      intervalIntegrable_const
      ((hc_int.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith)) hinner
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, ← mul_assoc,
      ← sq] at h2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hc_int.mono (Icc_subset_Icc_right (by linarith : q + r ≤ q + 1))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith : q ≤ q + r))
      ((hc_int.mono (Icc_subset_Icc_left (by linarith : q ≤ q + r))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith : q + r ≤ q + 1))
    have hnn : 0 ≤ ∫ t in (q + r)..(q + 1), ∫ τ in (0 : ℝ)..1, g t τ ^ (2 * m) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ by
          rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
    linarith
  have hmain : r ^ 2 * (A / 2) ^ (2 * m) ≤ cM * Real.exp (-2 * (m : ℝ) * σ * q) :=
    hsub_box.trans hL2m
  have hpow4 : (A / 2) ^ (2 * m) = A ^ (2 * m) / 4 ^ m := by
    rw [div_pow]; congr 1; rw [pow_mul]; norm_num
  have hK_ge_pow : ∀ n : ℕ, 1 ≤ n → K ≤ K ^ n := fun n hn ↦ by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ n := pow_le_pow_right₀ hK_ge1 hn
  rcases le_total (A / (4 * L)) (1 / 2) with hcase | hcase
  · have hr_eq : r = A / (4 * L) := min_eq_right hcase
    rw [hr_eq, hpow4] at hmain
    have hA_pow : A ^ (2 * m + 2) ≤
        (16 * L ^ 2 * 4 ^ m * cM) * Real.exp (-2 * (m : ℝ) * σ * q) := by
      have hden : (0 : ℝ) < 16 * L ^ 2 * 4 ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_left hmain hden.le
      have hlhs : 16 * L ^ 2 * 4 ^ m * ((A / (4 * L)) ^ 2 * (A ^ (2 * m) / 4 ^ m)) =
          A ^ (2 * m + 2) := by
        rw [pow_add]; field_simp [hL.ne']; ring
      linarith
    have hK1 : 16 * L ^ 2 * 4 ^ m * cM ≤ K ^ (2 * m + 2) :=
      (le_trans (le_max_left _ _) (le_max_right _ _)).trans (hK_ge_pow (2 * m + 2) (by omega))
    have hexp_eq : Real.exp (-2 * (m : ℝ) * σ * q) = Real.exp (-γ * q) ^ (2 * m + 2) := by
      rw [← Real.exp_nat_mul]; congr 1
      dsimp only [γ]
      have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hm1_ne]
    have hpow_le : A ^ (2 * m + 2) ≤ (K * Real.exp (-γ * q)) ^ (2 * m + 2) := by
      rw [mul_pow, ← hexp_eq]
      exact hA_pow.trans (mul_le_mul_of_nonneg_right hK1 (Real.exp_pos _).le)
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le
  · have hr_eq : r = 1 / 2 := min_eq_left hcase
    rw [hr_eq, hpow4] at hmain
    have hA_pow : A ^ (2 * m) ≤ (4 * 4 ^ m * cM) * Real.exp (-2 * (m : ℝ) * σ * q) := by
      have hden : (0 : ℝ) < 4 * 4 ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_left hmain hden.le
      have hlhs : 4 * 4 ^ m * ((1 / 2) ^ 2 * (A ^ (2 * m) / 4 ^ m)) = A ^ (2 * m) := by
        field_simp; ring
      linarith
    have hK2 : 4 * 4 ^ m * cM ≤ K ^ (2 * m) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans (hK_ge_pow (2 * m) (by omega))
    have hexp_le : Real.exp (-2 * (m : ℝ) * σ * q) ≤ Real.exp (-γ * q) ^ (2 * m) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hγ_le : γ ≤ σ := by
        have hfrac : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)
        dsimp only [γ]; nlinarith
      have hq_nn : 0 ≤ q := hQ₀.trans hq
      have hmq : 0 ≤ 2 * (m : ℝ) * q := by positivity
      push_cast
      nlinarith [mul_nonneg hmq (sub_nonneg.mpr hγ_le)]
    have hpow_le : A ^ (2 * m) ≤ (K * Real.exp (-γ * q)) ^ (2 * m) := by
      rw [mul_pow]
      exact hA_pow.trans (mul_le_mul hK2 hexp_le (Real.exp_pos _).le (by positivity))
    exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow_le

end SobolevInterpolation

/-! ### Sturm–Liouville integration by parts and sharp Picone inequality -/

section PiconeInequality

private lemma hasDerivWithinAt_Icc_of_contDiffOn_one {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (0 : ℝ) 1)) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt u (derivWithin u (Icc (0 : ℝ) 1) p) (Icc (0 : ℝ) 1) p :=
  (hu.differentiableOn one_ne_zero p hp).hasDerivWithinAt

private lemma continuousOn_derivWithin_Icc_of_contDiffOn_one {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc (0 : ℝ) 1)) :
    ContinuousOn (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) u (Icc (0 : ℝ) 1) := hu
  exact contDiffOn_zero.mp ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mp
    h1).2.2

/-- Integration-by-parts orthogonality identity against a dispersion eigenfunction:
$\int_0^1 u' \varphi_1' / H_p^3 - u(1)\varphi_1(1) = \lambda_1^2 \int_0^1 u \varphi_1 / H_p$
for every $u \in C^1([0, 1])$ with $u(0) = 0$. -/
theorem integral_deriv_mul_phi_div_cube {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam : ℝ} {φ u : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hpe : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hu : ContDiffOn ℝ 1 u (Icc (0 : ℝ) 1)) (hu0 : u 0 = 0) :
    (∫ p in (0 : ℝ)..1,
        derivWithin u (Icc (0 : ℝ) 1) p * derivWithin φ (Icc (0 : ℝ) 1) p /
          laminarDerivProfile Ω s p ^ 3) - u 1 * φ 1 =
      lam ^ 2 * ∫ p in (0 : ℝ)..1, u p * φ p / laminarDerivProfile Ω s p := by
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  have hu'_cont := continuousOn_derivWithin_Icc_of_contDiffOn_one hu
  have hφ'_cont := continuousOn_derivWithin_Icc_of_contDiffOn_one hpe.robin.1
  have hprod_deriv : ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ ↦ u τ * (derivWithin φ (Icc (0 : ℝ) 1) τ /
          laminarDerivProfile Ω s τ ^ 3))
        (derivWithin u (Icc (0 : ℝ) 1) p *
            (derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3) -
          lam ^ 2 * (u p * φ p / laminarDerivProfile Ω s p))
        (Icc (0 : ℝ) 1) p := by
    intro p hp
    have h1 := hasDerivWithinAt_Icc_of_contDiffOn_one hu hp
    have h2 := hpe.robin.2.2.2.2 p hp
    refine (h1.mul h2).congr_deriv ?_; ring
  have hc1 : ContinuousOn (fun p ↦ derivWithin u (Icc (0 : ℝ) 1) p *
      (derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3)) (Icc (0 : ℝ) 1) :=
    hu'_cont.mul (hφ'_cont.div (hHp_cont.pow 3) fun p hp ↦
      (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne')
  have hc2 : ContinuousOn (fun p ↦ lam ^ 2 * (u p * φ p / laminarDerivProfile Ω s p))
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul ((hu.continuousOn.mul hpe.robin.continuousOn_phi).div hHp_cont
      fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc zero_le_one hprod_deriv (hc1.sub hc2)
  rw [hu0, zero_mul, sub_zero, hpe.robin.2.2.2.1,
    mul_div_cancel_left₀ _ (pow_pos (laminarDerivProfile_pos
      (hs.radicand_pos (right_mem_Icc.mpr zero_le_one))) 3).ne',
    intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
    intervalIntegral.integral_const_mul] at hftc
  have heq : (∫ p in (0 : ℝ)..1, derivWithin u (Icc (0 : ℝ) 1) p *
      (derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3)) =
      ∫ p in (0 : ℝ)..1, derivWithin u (Icc (0 : ℝ) 1) p *
        derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3 :=
    intervalIntegral.integral_congr fun _ _ ↦ (mul_div_assoc _ _ _).symm
  linarith

/-- Sharp Picone inequality on $[0, 1]$: for every $u \in C^1([0, 1])$ with $u(0) = 0$,
$\lambda_1^2 \int_0^1 u^2 / H_p \le \int_0^1 (u')^2 / H_p^3 - u(1)^2$. -/
theorem picone_laminar_le {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s lam : ℝ} {φ u : ℝ → ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hpe : IsPrincipalDispersionEigenpair Ω s lam φ)
    (hu : ContDiffOn ℝ 1 u (Icc (0 : ℝ) 1)) (hu0 : u 0 = 0) :
    lam ^ 2 * (∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p) ≤
      (∫ p in (0 : ℝ)..1,
          derivWithin u (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) - u 1 ^ 2 := by
  have hHp_cont := continuousOn_laminarDerivProfile hΩ hs
  obtain ⟨δμ, hδμ, hgap⟩ := exists_spectral_gap_of_isPrincipalDispersionEigenpair hΩ hs hpe
  set N₁ := ∫ p in (0 : ℝ)..1, φ p ^ 2 / laminarDerivProfile Ω s p
  have hN₁_pos : 0 < N₁ := intervalIntegral.integral_pos zero_lt_one
    ((hpe.robin.continuousOn_phi.pow 2).div hHp_cont fun p hp ↦
      (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
    (fun p hp ↦ div_nonneg (sq_nonneg _)
      (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hp))).le)
    ⟨1, right_mem_Icc.mpr zero_le_one,
      div_pos (sq_pos_of_pos (hpe.phi_pos (right_mem_Ioc.mpr zero_lt_one)))
        (laminarDerivProfile_pos (hs.radicand_pos (right_mem_Icc.mpr zero_le_one)))⟩
  set c := (∫ p in (0 : ℝ)..1, u p * φ p / laminarDerivProfile Ω s p) / N₁
  let v : ℝ → ℝ := fun p ↦ u p - c * φ p
  have hv_cd1 : ContDiffOn ℝ 1 v (Icc (0 : ℝ) 1) := hu.sub (contDiffOn_const.mul hpe.robin.1)
  have hv0 : v 0 = 0 := by simp [v, hu0, hpe.robin.2.2.1]
  have hv_deriv : ∀ p ∈ Icc (0 : ℝ) 1, derivWithin v (Icc (0 : ℝ) 1) p =
      derivWithin u (Icc (0 : ℝ) 1) p - c * derivWithin φ (Icc (0 : ℝ) 1) p := fun p hp ↦
    ((hasDerivWithinAt_Icc_of_contDiffOn_one hu hp).sub
      ((hasDerivWithinAt_Icc_of_contDiffOn_one hpe.robin.1 hp).const_mul c)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one p hp)
  have hv_orth : (∫ p in (0 : ℝ)..1, v p * φ p / laminarDerivProfile Ω s p) = 0 := by
    have hsplit : (fun p ↦ v p * φ p / laminarDerivProfile Ω s p) =
        fun p ↦ u p * φ p / laminarDerivProfile Ω s p -
          c * (φ p ^ 2 / laminarDerivProfile Ω s p) := by ext p; dsimp only [v]; ring
    have hc1 : ContinuousOn (fun p ↦ u p * φ p / laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
      (hu.continuousOn.mul hpe.robin.continuousOn_phi).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    have hc2 : ContinuousOn (fun p ↦ c * (φ p ^ 2 / laminarDerivProfile Ω s p)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hpe.robin.continuousOn_phi.pow 2).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
    rw [hsplit,
      intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_const_mul]
    dsimp only [c]; field_simp [hN₁_pos.ne']; ring
  have hgap_v := hgap v hv_cd1 hv0 hv_orth
  have hcross := integral_deriv_mul_phi_div_cube hΩ hs hpe hv_cd1 hv0
  rw [hv_orth, mul_zero] at hcross
  have hphi_ray := integral_deriv_mul_phi_div_cube hΩ hs hpe hpe.robin.1 hpe.robin.2.2.1
  have hphi_ray' : (∫ p in (0 : ℝ)..1,
      derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) - φ 1 ^ 2 =
      lam ^ 2 * N₁ := by
    dsimp only [N₁]
    simpa only [sq] using hphi_ray
  have hL2_split : (∫ p in (0 : ℝ)..1, u p ^ 2 / laminarDerivProfile Ω s p) =
      c ^ 2 * N₁ + ∫ p in (0 : ℝ)..1, v p ^ 2 / laminarDerivProfile Ω s p := by
    have hexp : (fun p ↦ u p ^ 2 / laminarDerivProfile Ω s p) =
        fun p ↦ c ^ 2 * (φ p ^ 2 / laminarDerivProfile Ω s p) +
          (2 * c) * (v p * φ p / laminarDerivProfile Ω s p) +
          v p ^ 2 / laminarDerivProfile Ω s p := by ext p; dsimp only [v]; ring
    have hc1 : ContinuousOn (fun p ↦ c ^ 2 * (φ p ^ 2 / laminarDerivProfile Ω s p))
        (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hpe.robin.continuousOn_phi.pow 2).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
    have hc2 : ContinuousOn (fun p ↦ (2 * c) * (v p * φ p / laminarDerivProfile Ω s p))
        (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hv_cd1.continuousOn.mul hpe.robin.continuousOn_phi).div hHp_cont
        fun p hp ↦ (laminarDerivProfile_pos (hs.radicand_pos hp)).ne')
    have hc3 : ContinuousOn (fun p ↦ v p ^ 2 / laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) :=
      (hv_cd1.continuousOn.pow 2).div hHp_cont fun p hp ↦
        (laminarDerivProfile_pos (hs.radicand_pos hp)).ne'
    rw [hexp, intervalIntegral.integral_add
      ((hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one).add
        (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one))
      (hc3.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_add
      (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hv_orth,
      mul_zero, add_zero]
  have hE_split : (∫ p in (0 : ℝ)..1,
        derivWithin u (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) - u 1 ^ 2 =
      c ^ 2 * ((∫ p in (0 : ℝ)..1,
        derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) - φ 1 ^ 2) +
      ((∫ p in (0 : ℝ)..1,
        derivWithin v (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) - v 1 ^ 2) := by
    have hv'_cont := continuousOn_derivWithin_Icc_of_contDiffOn_one hv_cd1
    have hφ'_cont := continuousOn_derivWithin_Icc_of_contDiffOn_one hpe.robin.1
    have hcongr : (∫ p in (0 : ℝ)..1,
        derivWithin u (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) =
        ∫ p in (0 : ℝ)..1, (c ^ 2 * (derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 /
            laminarDerivProfile Ω s p ^ 3) +
          (2 * c) * (derivWithin v (Icc (0 : ℝ) 1) p * derivWithin φ (Icc (0 : ℝ) 1) p /
            laminarDerivProfile Ω s p ^ 3) +
          derivWithin v (Icc (0 : ℝ) 1) p ^ 2 / laminarDerivProfile Ω s p ^ 3) := by
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      rw [uIcc_of_le zero_le_one] at hp
      have hdv := hv_deriv p hp
      have hu_eq : derivWithin u (Icc (0 : ℝ) 1) p =
          c * derivWithin φ (Icc (0 : ℝ) 1) p + derivWithin v (Icc (0 : ℝ) 1) p := by linarith
      rw [hu_eq]; ring
    have hc1 : ContinuousOn (fun p ↦ c ^ 2 * (derivWithin φ (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile Ω s p ^ 3)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hφ'_cont.pow 2).div (hHp_cont.pow 3) fun p hp ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne')
    have hc2 : ContinuousOn (fun p ↦ (2 * c) * (derivWithin v (Icc (0 : ℝ) 1) p *
        derivWithin φ (Icc (0 : ℝ) 1) p / laminarDerivProfile Ω s p ^ 3)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hv'_cont.mul hφ'_cont).div (hHp_cont.pow 3) fun p hp ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne')
    have hc3 : ContinuousOn (fun p ↦ derivWithin v (Icc (0 : ℝ) 1) p ^ 2 /
        laminarDerivProfile Ω s p ^ 3) (Icc (0 : ℝ) 1) :=
      (hv'_cont.pow 2).div (hHp_cont.pow 3) fun p hp ↦
        (pow_pos (laminarDerivProfile_pos (hs.radicand_pos hp)) 3).ne'
    rw [hcongr, intervalIntegral.integral_add
      ((hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one).add
        (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one))
      (hc3.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_add
      (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hu1 : u 1 = c * φ 1 + v 1 := by dsimp only [v]; ring
    have hcross_eq : (∫ p in (0 : ℝ)..1,
        derivWithin v (Icc (0 : ℝ) 1) p * derivWithin φ (Icc (0 : ℝ) 1) p /
          laminarDerivProfile Ω s p ^ 3) = v 1 * φ 1 := sub_eq_zero.mp hcross
    rw [hu1, hcross_eq]; ring
  have hv_nn : 0 ≤ ∫ p in (0 : ℝ)..1, v p ^ 2 / laminarDerivProfile Ω s p :=
    intervalIntegral.integral_nonneg zero_le_one fun p hp ↦
      div_nonneg (sq_nonneg _) (laminarDerivProfile_pos (hs.radicand_pos hp)).le
  rw [hL2_split, hE_split, hphi_ray']
  nlinarith

end PiconeInequality

end WaterWave
