module

public import PaperLib.Geometry.Metric.CATKappa.Rescaling
public import PaperLib.Geometry.Metric.MetricCone
public import PaperLib.Geometry.Sphere.Slerp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Alexandrov Angles, Cosine Comparison, and Cone Geodesics in $\mathrm{CAT}(\kappa)$ Spaces

This module develops hinge angle geometry, constant-curvature cosine comparison along minimizing
geodesics, and Euclidean cone geodesics in $\mathrm{CAT}(\kappa)$ metric spaces:

1. **Point-triple Alexandrov angles (`Metric.IsCATKappaSpace.catKappaAngle`)**: existence of the
   Alexandrov angle between canonical `catKappaGeodesic` segments, symmetry, $[0, \pi]$ bounds,
   upper bound by `comparisonAngleK`, hinge triangle inequality, coincidence with `catZeroAngle`
   for $\kappa \le 0$, and rescaling invariance.
2. **Geodesic cosine inequalities**: exact spherical ($\kappa > 0$), hyperbolic ($\kappa < 0$), and
   Euclidean ($\kappa = 0$) comparison inequalities along geodesic segments, together with a
   truncated cone-angle variant for $\kappa = 1$.
3. **Geodesics in Euclidean cones over $\mathrm{CAT}(1)$ spaces**: explicit canonical geodesics
   `Metric.IsCATKappaSpace.coneGeodesic`, geodesic space structure
   `Metric.IsCATKappaSpace.isGeodesicSpace_metricCone`, and positive-curvature rescaled cone
   wrapper `Metric.IsCATKappaSpace.isGeodesicSpace_metricCone_rescaled`.

## Main declarations

- `Metric.catKappaAngle`, `Metric.IsCATKappaSpace.catKappaAngle`, `Metric.catKappaAngle_def`,
  `Metric.catKappaAngle_comm`, `Metric.catKappaAngle_nonneg`, `Metric.catKappaAngle_le_pi`,
  `Metric.catKappaAngle_le_comparisonAngleK`, `Metric.catKappaAngle_triangle`,
  `Metric.catKappaAngle_eq_catZeroAngle_of_nonpos`, `Metric.catKappaAngle_rescaled`.
- `Metric.IsCATKappaSpace.geodesic_cosine_inequality_of_pos_of_edist_sum_lt`,
  `Metric.IsCATKappaSpace.geodesic_cosine_inequality_of_pos_of_edist_lt`,
  `Metric.IsCATKappaSpace.geodesic_cosine_inequality_of_pos`,
  `Metric.IsCATKappaSpace.geodesic_cosine_inequality_coneAngle`,
  `Metric.IsCATKappaSpace.geodesic_cosine_inequality_of_neg`,
  `Metric.IsCATKappaSpace.geodesic_cosine_inequality_of_nonpos`,
  `Metric.IsCATKappaSpace.geodesic_cosine_inequality`.
- `Metric.IsCATKappaSpace.coneGeodesic`, `Metric.IsCATKappaSpace.isGeodesicSegment_coneGeodesic`,
  `Metric.IsCATKappaSpace.isGeodesicSpace_metricCone`,
  `Metric.IsCATKappaSpace.isGeodesicSpace_metricCone_rescaled`.

## Source correspondence

Standard Alexandrov angle theory and constant-curvature triangle cosine comparison
(Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, Ch. I.5 and Ch. II.1–II.2).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal RealInnerProductSpace Topology

namespace Metric

/-! ### 1. Point-Triple Alexandrov Angles in $\mathrm{CAT}(\kappa)$ Spaces -/

section CATKappaAngle

/-- Point-triple Alexandrov angle $\angle_p(x, y)$ in a $\mathrm{CAT}(\kappa)$ space, defined as
the Alexandrov angle between the canonical segments `catKappaGeodesic κ h p x` and
`catKappaGeodesic κ h p y` (evaluating to $\pi / 2$ whenever $x = p$, $y = p$, or either
distance reaches $D_\kappa$). -/
noncomputable def catKappaAngle (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x y : X) : ℝ :=
  alexandrovAngle (catKappaGeodesic κ h p x) (catKappaGeodesic κ h p y)

/-- Dot-notation alias for `Metric.catKappaAngle`. -/
noncomputable abbrev IsCATKappaSpace.catKappaAngle {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (p x y : X) : ℝ :=
  Metric.catKappaAngle κ h p x y

lemma catKappaAngle_def (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x y : X) :
    catKappaAngle κ h p x y =
      alexandrovAngle (catKappaGeodesic κ h p x) (catKappaGeodesic κ h p y) := rfl

lemma catKappaAngle_comm (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x y : X) : catKappaAngle κ h p x y = catKappaAngle κ h p y x :=
  alexandrovAngle_comm (by simp)

private lemma catKappaAngle_eq_pi_div_two_of_eq_left {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {p x y : X} (hx : x = p ∨ ¬ edist p x < catKappaDiameter κ) :
    catKappaAngle κ h p x y = Real.pi / 2 := by
  have hconst : ∀ t, catKappaGeodesic κ h p x t = p := fun t ↦ by
    rcases hx with hxp | hnot
    · subst hxp; exact catKappaGeodesic_self h x t
    · exact catKappaGeodesic_of_not_edist_lt h hnot t
  rw [catKappaAngle_def]
  exact alexandrovAngle_eq_of_tendsto (tendsto_const_nhds.congr fun q ↦ by simp [hconst])

@[simp, grind =]
theorem catKappaAngle_left_self (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p y : X) : catKappaAngle κ h p p y = Real.pi / 2 :=
  catKappaAngle_eq_pi_div_two_of_eq_left h (Or.inl rfl)

@[simp, grind =]
theorem catKappaAngle_right_self (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x : X) : catKappaAngle κ h p x p = Real.pi / 2 := by
  rw [catKappaAngle_comm, catKappaAngle_left_self]

theorem catKappaAngle_of_not_edist_lt_left {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {p x y : X} (hpx : ¬ edist p x < catKappaDiameter κ) :
    catKappaAngle κ h p x y = Real.pi / 2 :=
  catKappaAngle_eq_pi_div_two_of_eq_left h (Or.inr hpx)

theorem catKappaAngle_of_not_edist_lt_right {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {p x y : X} (hpy : ¬ edist p y < catKappaDiameter κ) :
    catKappaAngle κ h p x y = Real.pi / 2 := by
  rw [catKappaAngle_comm]
  exact catKappaAngle_of_not_edist_lt_left h hpy

private lemma small_param_perim_lt {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {p x y : X} (hpx : edist p x < catKappaDiameter κ) (hpy : edist p y < catKappaDiameter κ) :
    ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∃ t₀ ∈ Ioc (0 : ℝ) 1,
      edist p (catKappaGeodesic κ h p x s₀) + edist p (catKappaGeodesic κ h p y t₀) +
        edist (catKappaGeodesic κ h p x s₀) (catKappaGeodesic κ h p y t₀) <
          2 * catKappaDiameter κ := by
  rcases le_or_gt κ 0 with hκ | hκ
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rw [catKappaDiameter_of_nonpos hκ, ENNReal.mul_top two_ne_zero]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨edist_lt_top _ _, edist_lt_top _ _⟩,
      edist_lt_top _ _⟩
  · set r := Real.sqrt κ
    have hr : 0 < r := Real.sqrt_pos.2 hκ
    set s₀ := min 1 (Real.pi / (4 * r * (dist p x + 1)))
    set t₀ := min 1 (Real.pi / (4 * r * (dist p y + 1)))
    have hs₀ : s₀ ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_min one_pos (div_pos Real.pi_pos (by positivity)), min_le_left _ _⟩
    have ht₀ : t₀ ∈ Ioc (0 : ℝ) 1 :=
      ⟨lt_min one_pos (div_pos Real.pi_pos (by positivity)), min_le_left _ _⟩
    refine ⟨s₀, hs₀, t₀, ht₀, ?_⟩
    rw [edist_sum_lt_two_mul_catKappaDiameter_iff]
    intro _
    have hγ := isGeodesicSegment_catKappaGeodesic h hpx
    have hσ := isGeodesicSegment_catKappaGeodesic h hpy
    have h1 : dist p (catKappaGeodesic κ h p x s₀) = s₀ * dist p x :=
      hγ.dist_source_apply (Ioc_subset_Icc_self hs₀)
    have h2 : dist p (catKappaGeodesic κ h p y t₀) = t₀ * dist p y :=
      hσ.dist_source_apply (Ioc_subset_Icc_self ht₀)
    have htri : dist (catKappaGeodesic κ h p x s₀) (catKappaGeodesic κ h p y t₀) ≤
        dist p (catKappaGeodesic κ h p x s₀) + dist p (catKappaGeodesic κ h p y t₀) := by
      have htr := dist_triangle (catKappaGeodesic κ h p x s₀) p (catKappaGeodesic κ h p y t₀)
      rwa [dist_comm (catKappaGeodesic κ h p x s₀) p] at htr
    have hs_bd : s₀ * dist p x < Real.pi / (2 * r) := by
      have hm := min_le_right 1 (Real.pi / (4 * r * (dist p x + 1)))
      have hle : s₀ * dist p x ≤ (Real.pi / (4 * r * (dist p x + 1))) * dist p x :=
        mul_le_mul_of_nonneg_right hm dist_nonneg
      have hlt : (Real.pi / (4 * r * (dist p x + 1))) * dist p x < Real.pi / (2 * r) := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos Real.pi_pos hr, dist_nonneg (x := p) (y := x)]
      exact hle.trans_lt hlt
    have ht_bd : t₀ * dist p y < Real.pi / (2 * r) := by
      have hm := min_le_right 1 (Real.pi / (4 * r * (dist p y + 1)))
      have hle : t₀ * dist p y ≤ (Real.pi / (4 * r * (dist p y + 1))) * dist p y :=
        mul_le_mul_of_nonneg_right hm dist_nonneg
      have hlt : (Real.pi / (4 * r * (dist p y + 1))) * dist p y < Real.pi / (2 * r) := by
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos Real.pi_pos hr, dist_nonneg (x := p) (y := y)]
      exact hle.trans_lt hlt
    have hsum_lt : 2 * (s₀ * dist p x + t₀ * dist p y) < 2 * Real.pi / r := by
      have h4 : Real.pi / (2 * r) + Real.pi / (2 * r) = Real.pi / r := by ring
      have h5 : 2 * (Real.pi / r) = 2 * Real.pi / r := by ring
      linarith [show s₀ * dist p x + t₀ * dist p y < Real.pi / r by linarith]
    linarith

private lemma tendsto_nhdsGT_div {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Tendsto (fun u : ℝ ↦ u / s₀) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa only [zero_div] using
      (Continuous.tendsto (f := fun u : ℝ ↦ u / s₀) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact div_pos hu hs₀

private lemma isGeodesicSegment_rescale_mul {X : Type*} [MetricSpace X] {γ : ℝ → X} {p x : X}
    (hγ : TauCeti.IsGeodesicSegment γ p x) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    TauCeti.IsGeodesicSegment (fun u ↦ γ (u * s)) p (γ s) := by
  simpa [hγ.source, AffineMap.lineMap_apply_ring'] using
    hγ.comp_lineMap (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hs)

private lemma ne_of_isGeodesicSegment_pos {X : Type*} [MetricSpace X] {γ : ℝ → X} {p x : X}
    (hγ : TauCeti.IsGeodesicSegment γ p x) (hx : x ≠ p) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    γ s ≠ p := fun h0 ↦
  (mul_pos hs.1 (dist_pos.2 hx.symm)).ne'
    (by simpa [h0] using (hγ.dist_source_apply (Ioc_subset_Icc_self hs)).symm)

theorem IsCATKappaSpace.hasAlexandrovAngle {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (p x y : X) :
    HasAlexandrovAngle (catKappaGeodesic κ h p x) (catKappaGeodesic κ h p y) := by
  by_cases hx : x = p ∨ ¬ edist p x < catKappaDiameter κ
  · have hconst : ∀ t, catKappaGeodesic κ h p x t = p := fun t ↦ by
      rcases hx with hxp | hnot
      · subst hxp; exact catKappaGeodesic_self h x t
      · exact catKappaGeodesic_of_not_edist_lt h hnot t
    exact hasAlexandrovAngle_iff.2 ⟨Real.pi / 2, tendsto_const_nhds.congr fun q ↦ by simp [hconst]⟩
  by_cases hy : y = p ∨ ¬ edist p y < catKappaDiameter κ
  · have hconst : ∀ t, catKappaGeodesic κ h p y t = p := fun t ↦ by
      rcases hy with hyp | hnot
      · subst hyp; exact catKappaGeodesic_self h y t
      · exact catKappaGeodesic_of_not_edist_lt h hnot t
    have h0 : catKappaGeodesic κ h p x 0 = p := catKappaGeodesic_zero h p x
    exact hasAlexandrovAngle_iff.2 ⟨Real.pi / 2,
      tendsto_const_nhds.congr fun q ↦ by simp [hconst, h0]⟩
  push Not at hx hy
  obtain ⟨s₀, hs₀, t₀, ht₀, hper⟩ := small_param_perim_lt h hx.2 hy.2
  set γ := catKappaGeodesic κ h p x
  set σ := catKappaGeodesic κ h p y
  have hγ := isGeodesicSegment_catKappaGeodesic h hx.2
  have hσ := isGeodesicSegment_catKappaGeodesic h hy.2
  obtain ⟨hHas, _⟩ := h.hasAlexandrovAngle_and_le_of_perim_lt
    (ne_of_isGeodesicSegment_pos hγ hx.1 hs₀) (ne_of_isGeodesicSegment_pos hσ hy.1 ht₀)
    (isGeodesicSegment_rescale_mul hγ hs₀) (isGeodesicSegment_rescale_mul hσ ht₀) hper
  obtain ⟨θ, hθ⟩ := hasAlexandrovAngle_iff.1 hHas
  have hmap : Tendsto (fun q : ℝ × ℝ ↦ (q.1 / s₀, q.2 / t₀))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    (tendsto_nhdsGT_div hs₀.1).prodMap (tendsto_nhdsGT_div ht₀.1)
  refine hasAlexandrovAngle_iff.2 ⟨θ, (hθ.comp hmap).congr fun q ↦ ?_⟩
  dsimp only [Function.comp_apply, γ, σ]
  simp only [zero_mul, div_mul_cancel₀ _ hs₀.1.ne', div_mul_cancel₀ _ ht₀.1.ne']

theorem catKappaAngle_mem_Icc (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x y : X) : catKappaAngle κ h p x y ∈ Icc 0 Real.pi :=
  (h.hasAlexandrovAngle p x y).alexandrovAngle_mem_Icc

theorem catKappaAngle_nonneg (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x y : X) : 0 ≤ catKappaAngle κ h p x y :=
  (catKappaAngle_mem_Icc κ h p x y).1

theorem catKappaAngle_le_pi (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x y : X) : catKappaAngle κ h p x y ≤ Real.pi :=
  (catKappaAngle_mem_Icc κ h p x y).2

theorem catKappaAngle_le_comparisonAngleK {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {p x y : X}
    (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ) :
    catKappaAngle κ h p x y ≤ comparisonAngleK κ p x y := by
  by_cases hx : x = p
  · subst hx; simp
  by_cases hy : y = p
  · subst hy; simp
  obtain ⟨hpx, hpy, _⟩ := edist_lt_catKappaDiameter_of_perim_lt hperim
  exact (h.hasAlexandrovAngle_and_le_of_perim_lt hx hy (isGeodesicSegment_catKappaGeodesic h hpx)
    (isGeodesicSegment_catKappaGeodesic h hpy) hperim).2

theorem catKappaAngle_le_comparisonAngleK_apply {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {p x y : X} (hpx : edist p x < catKappaDiameter κ)
    (hpy : edist p y < catKappaDiameter κ) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1)
    (hperim : edist p (catKappaGeodesic κ h p x s) + edist p (catKappaGeodesic κ h p y t) +
      edist (catKappaGeodesic κ h p x s) (catKappaGeodesic κ h p y t) < 2 * catKappaDiameter κ) :
    catKappaAngle κ h p x y ≤
      comparisonAngleK κ p (catKappaGeodesic κ h p x s) (catKappaGeodesic κ h p y t) := by
  by_cases hx : x = p
  · subst hx; simp
  by_cases hy : y = p
  · subst hy; simp
  set γ := catKappaGeodesic κ h p x
  set σ := catKappaGeodesic κ h p y
  have hγ := isGeodesicSegment_catKappaGeodesic h hpx
  have hσ := isGeodesicSegment_catKappaGeodesic h hpy
  obtain ⟨hHas₀, hle₀⟩ := h.hasAlexandrovAngle_and_le_of_perim_lt
    (ne_of_isGeodesicSegment_pos hγ hx hs) (ne_of_isGeodesicSegment_pos hσ hy ht)
    (isGeodesicSegment_rescale_mul hγ hs) (isGeodesicSegment_rescale_mul hσ ht) hperim
  have heq_ang : alexandrovAngle γ σ =
      alexandrovAngle (fun u ↦ γ (u * s)) (fun v ↦ σ (v * t)) := by
    have hlim := hHas₀.tendsto_alexandrovAngle.comp
      ((tendsto_nhdsGT_div hs.1).prodMap (tendsto_nhdsGT_div ht.1))
    refine alexandrovAngle_eq_of_tendsto (hlim.congr fun q ↦ ?_)
    dsimp only [Function.comp_apply, Prod.map, γ, σ]
    simp only [zero_mul, div_mul_cancel₀ _ hs.1.ne', div_mul_cancel₀ _ ht.1.ne']
  rw [catKappaAngle_def, heq_ang]
  exact hle₀

/-- Triangle inequality for `Metric.catKappaAngle` at any basepoint $p$. -/
theorem catKappaAngle_triangle (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    (p x y z : X) :
    catKappaAngle κ h p x z ≤ catKappaAngle κ h p x y + catKappaAngle κ h p y z := by
  by_cases hx : x = p ∨ ¬ edist p x < catKappaDiameter κ
  · have hpxy : catKappaAngle κ h p x y = Real.pi / 2 := catKappaAngle_eq_pi_div_two_of_eq_left h hx
    have hpxz : catKappaAngle κ h p x z = Real.pi / 2 := catKappaAngle_eq_pi_div_two_of_eq_left h hx
    rw [hpxy, hpxz]
    linarith [catKappaAngle_nonneg κ h p y z]
  by_cases hy : y = p ∨ ¬ edist p y < catKappaDiameter κ
  · have hpxy : catKappaAngle κ h p x y = Real.pi / 2 := by
      rw [catKappaAngle_comm]; exact catKappaAngle_eq_pi_div_two_of_eq_left h hy
    have hpyz : catKappaAngle κ h p y z = Real.pi / 2 := catKappaAngle_eq_pi_div_two_of_eq_left h hy
    rw [hpxy, hpyz]
    linarith [catKappaAngle_le_pi κ h p x z]
  by_cases hz : z = p ∨ ¬ edist p z < catKappaDiameter κ
  · have hpyz : catKappaAngle κ h p y z = Real.pi / 2 := by
      rw [catKappaAngle_comm]; exact catKappaAngle_eq_pi_div_two_of_eq_left h hz
    have hpxz : catKappaAngle κ h p x z = Real.pi / 2 := by
      rw [catKappaAngle_comm]; exact catKappaAngle_eq_pi_div_two_of_eq_left h hz
    rw [hpyz, hpxz]
    linarith [catKappaAngle_nonneg κ h p x y]
  push Not at hx hy hz
  exact alexandrovAngle_triangle hx.1 hy.1 hz.1
    (isGeodesicSegment_catKappaGeodesic h hx.2)
    (isGeodesicSegment_catKappaGeodesic h hy.2)
    (isGeodesicSegment_catKappaGeodesic h hz.2)
    (h.hasAlexandrovAngle p x y) (h.hasAlexandrovAngle p y z) (h.hasAlexandrovAngle p x z)

/-- When $\kappa \le 0$, `Metric.catKappaAngle` agrees identically with `Metric.catZeroAngle`. -/
theorem catKappaAngle_eq_catZeroAngle_of_nonpos {κ : ℝ} {X : Type*} [MetricSpace X]
    (hκ : κ ≤ 0) (h : IsCATKappaSpace κ X) (p x y : X) :
    let : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
    catKappaAngle κ h p x y = catZeroAngle p x y := by
  let : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
  by_cases hx : x = p
  · subst hx; simp
  by_cases hy : y = p
  · subst hy; simp
  have hed : ∀ u v : X, edist u v < catKappaDiameter κ := fun u v ↦ by
    rw [catKappaDiameter_of_nonpos hκ]; exact edist_lt_top u v
  have hIoc : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have htend : Tendsto
      (fun q : ℝ × ℝ ↦ comparisonAngle (catKappaGeodesic κ h p x 0)
        (catKappaGeodesic κ h p x q.1) (catKappaGeodesic κ h p y q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (catZeroAngle p x y)) := by
    have hz := (hasAlexandrovAngle_of_isCATZeroSpace hx hy
      (TauCeti.isGeodesicSegment_catZeroGeodesic p x)
      (TauCeti.isGeodesicSegment_catZeroGeodesic p y)).tendsto_alexandrovAngle
    rw [← catZeroAngle_def] at hz
    refine hz.congr' ?_
    filter_upwards [Filter.prod_mem_prod hIoc hIoc] with q hq
    have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.le⟩
    have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
    have hx_eq := eq_catKappaGeodesic h (hed p x)
      (TauCeti.isGeodesicSegment_catZeroGeodesic p x) hq1
    have hy_eq := eq_catKappaGeodesic h (hed p y)
      (TauCeti.isGeodesicSegment_catZeroGeodesic p y) hq2
    simp only [TauCeti.catZeroGeodesic_zero, catKappaGeodesic_zero, hx_eq, hy_eq]
  rw [catKappaAngle_def]
  exact alexandrovAngle_eq_of_tendsto htend

/-- Positive metric rescaling preserves `Metric.catKappaAngle`. -/
theorem catKappaAngle_rescaled {κ c : ℝ} {hc : 0 < c} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (p x y : X) :
    catKappaAngle (κ / c ^ 2) h.rescaled (Rescaled.toRescaled c hc p)
      (Rescaled.toRescaled c hc x) (Rescaled.toRescaled c hc y) = catKappaAngle κ h p x y := by
  have hres_dist : ∀ u v : X,
      edist (Rescaled.toRescaled c hc u) (Rescaled.toRescaled c hc v) <
        catKappaDiameter (κ / c ^ 2) ↔ edist u v < catKappaDiameter κ := fun u v ↦ by
    rw [catKappaDiameter_rescaled κ hc, edist_dist, Rescaled.dist_toRescaled,
      ENNReal.ofReal_mul hc.le, ← edist_dist]
    have hc_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.2 hc
    exact ⟨fun hlt ↦ by
        rw [mul_comm, mul_comm (ENNReal.ofReal c)] at hlt
        exact (ENNReal.mul_lt_mul_iff_left hc_pos.ne' ENNReal.ofReal_ne_top).1 hlt,
      fun hlt ↦ by
        rw [mul_comm, mul_comm (ENNReal.ofReal c)]
        exact ENNReal.mul_lt_mul_left hc_pos.ne' ENNReal.ofReal_ne_top hlt⟩
  by_cases hx : x = p ∨ ¬ edist p x < catKappaDiameter κ
  · have hx' : Rescaled.toRescaled c hc x = Rescaled.toRescaled c hc p ∨
        ¬ edist (Rescaled.toRescaled c hc p) (Rescaled.toRescaled c hc x) <
          catKappaDiameter (κ / c ^ 2) := by
      rcases hx with rfl | hnot
      · exact Or.inl rfl
      · exact Or.inr (mt (hres_dist p x).1 hnot)
    rw [catKappaAngle_eq_pi_div_two_of_eq_left h.rescaled hx',
      catKappaAngle_eq_pi_div_two_of_eq_left h hx]
  by_cases hy : y = p ∨ ¬ edist p y < catKappaDiameter κ
  · have hy' : Rescaled.toRescaled c hc y = Rescaled.toRescaled c hc p ∨
        ¬ edist (Rescaled.toRescaled c hc p) (Rescaled.toRescaled c hc y) <
          catKappaDiameter (κ / c ^ 2) := by
      rcases hy with rfl | hnot
      · exact Or.inl rfl
      · exact Or.inr (mt (hres_dist p y).1 hnot)
    rw [catKappaAngle_comm, catKappaAngle_eq_pi_div_two_of_eq_left h.rescaled hy',
      catKappaAngle_comm, catKappaAngle_eq_pi_div_two_of_eq_left h hy]
  push Not at hx hy
  have hx' : edist (Rescaled.toRescaled c hc p) (Rescaled.toRescaled c hc x) <
      catKappaDiameter (κ / c ^ 2) := (hres_dist p x).2 hx.2
  have hy' : edist (Rescaled.toRescaled c hc p) (Rescaled.toRescaled c hc y) <
      catKappaDiameter (κ / c ^ 2) := (hres_dist p y).2 hy.2
  have hIoc : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have htend : Tendsto
      (fun q : ℝ × ℝ ↦ comparisonAngle
        (catKappaGeodesic (κ / c ^ 2) h.rescaled (Rescaled.toRescaled c hc p)
          (Rescaled.toRescaled c hc x) 0)
        (catKappaGeodesic (κ / c ^ 2) h.rescaled (Rescaled.toRescaled c hc p)
          (Rescaled.toRescaled c hc x) q.1)
        (catKappaGeodesic (κ / c ^ 2) h.rescaled (Rescaled.toRescaled c hc p)
          (Rescaled.toRescaled c hc y) q.2))
      (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (catKappaAngle κ h p x y)) := by
    have hbase := (h.hasAlexandrovAngle p x y).tendsto_alexandrovAngle
    refine hbase.congr' ?_
    filter_upwards [Filter.prod_mem_prod hIoc hIoc] with q hq
    have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1.le, hq.1.2.le⟩
    have hq2 : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2.1.le, hq.2.2.le⟩
    rw [catKappaGeodesic_zero, catKappaGeodesic_zero,
      catKappaGeodesic_rescaled h hx.2 hq1, catKappaGeodesic_rescaled h hy.2 hq2]
    have hiso : ∀ a b d : X,
        comparisonAngle (Rescaled.toRescaled c hc a) (Rescaled.toRescaled c hc b)
          (Rescaled.toRescaled c hc d) = comparisonAngle a b d := fun a b d ↦ by
      rw [comparisonAngle_def, comparisonAngle_def, comparisonCos_def, comparisonCos_def]
      simp only [Rescaled.dist_toRescaled]
      congr 1
      by_cases h0 : dist a b = 0 ∨ dist a d = 0
      · rcases h0 with h0 | h0 <;> simp [h0]
      · push Not at h0
        field_simp [hc.ne', h0.1, h0.2]
    rw [hiso]
  rw [catKappaAngle_def]
  exact alexandrovAngle_eq_of_tendsto htend

end CATKappaAngle

/-! ### 2. Geodesic Cosine Inequalities -/

section GeodesicCosine

/-- Spherical geodesic cosine comparison in a $\mathrm{CAT}(\kappa)$ space for $\kappa > 0$ under
the triangle perimeter bound $d(x, y) + d(x, z) + d(y, z) < 2 D_\kappa$. -/
theorem IsCATKappaSpace.geodesic_cosine_inequality_of_pos_of_edist_sum_lt {κ : ℝ}
    (hκ : 0 < κ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) {x y z : X}
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ y z)
    (hperim : edist x y + edist x z + edist y z < 2 * catKappaDiameter κ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slerpCoeff₀ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x y) +
      slerpCoeff₁ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x z) ≤
        Real.cos (Real.sqrt κ * dist x (γ t)) := by
  set r := Real.sqrt κ
  have hr : 0 < r := Real.sqrt_pos.2 hκ
  by_cases hyz : y = z
  · subst hyz
    have hγt : γ t = y := (dist_eq_zero.1 (by simpa using hγ.dist_source_apply ht)).symm
    simp [hγt]; linarith
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hℓ_lt : r * dist y z < Real.pi := by
      have h3 := (edist_lt_catKappaDiameter_of_perim_lt hperim).2.2
      rw [edist_lt_catKappaDiameter_iff] at h3
      rw [mul_comm]; exact (lt_div_iff₀ hr).1 (h3 hκ)
    have hsinc : Real.sinc (r * dist y z) ≠ 0 :=
      (Real.sinc_pos (by rw [abs_of_nonneg (mul_nonneg hr.le dist_nonneg)]; exact hℓ_lt)).ne'
    rw [hγ.source, slerpCoeff₀_eval_zero hsinc, slerpCoeff₁_eval_zero, one_mul, zero_mul, add_zero]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have hℓ_lt : r * dist y z < Real.pi := by
      have h3 := (edist_lt_catKappaDiameter_of_perim_lt hperim).2.2
      rw [edist_lt_catKappaDiameter_iff] at h3
      rw [mul_comm]; exact (lt_div_iff₀ hr).1 (h3 hκ)
    have hsinc : Real.sinc (r * dist y z) ≠ 0 :=
      (Real.sinc_pos (by rw [abs_of_nonneg (mul_nonneg hr.le dist_nonneg)]; exact hℓ_lt)).ne'
    rw [hγ.target, slerpCoeff₀_eval_one, slerpCoeff₁_eval_one hsinc, zero_mul, one_mul, zero_add]
  have hperim_real : dist x y + dist x z + dist y z < 2 * Real.pi / r :=
    edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim hκ
  have hdom := edist_lt_catKappaDiameter_of_perim_lt hperim
  have hxy_lt : r * dist x y < Real.pi := by
    rw [mul_comm]; exact (lt_div_iff₀ hr).1 (edist_lt_catKappaDiameter_iff.1 hdom.1 hκ)
  have hxz_lt : r * dist x z < Real.pi := by
    rw [mul_comm]; exact (lt_div_iff₀ hr).1 (edist_lt_catKappaDiameter_iff.1 hdom.2.1 hκ)
  have hyz_lt : r * dist y z < Real.pi := by
    rw [mul_comm]; exact (lt_div_iff₀ hr).1 (edist_lt_catKappaDiameter_iff.1 hdom.2.2 hκ)
  have hℓ_pos : 0 < r * dist y z := mul_pos hr (dist_pos.2 hyz)
  by_cases hxy : x = y
  · subst hxy
    have hsinc : Real.sinc (r * dist x z) ≠ 0 :=
      (Real.sinc_pos (by rw [abs_of_nonneg (mul_nonneg hr.le dist_nonneg)]; exact hyz_lt)).ne'
    rw [dist_self, mul_zero, Real.cos_zero, mul_one, hγ.dist_source_apply ht,
      show r * (t * dist x z) = t * (r * dist x z) by ring,
      slerpCoeff₀_add_slerpCoeff₁_mul_cos hsinc t]
  by_cases hxz : x = z
  · subst hxz
    have hsinc : Real.sinc (r * dist y x) ≠ 0 :=
      (Real.sinc_pos (by rw [abs_of_nonneg (mul_nonneg hr.le dist_nonneg)]; exact hyz_lt)).ne'
    rw [dist_self, mul_zero, Real.cos_zero, mul_one, dist_comm x (γ t), hγ.dist_apply_target ht,
      dist_comm x y, show r * ((1 - t) * dist y x) = (1 - t) * (r * dist y x) by ring,
      slerpCoeff₀_mul_cos_add_slerpCoeff₁ hsinc t]
  by_cases hxγ : x = γ t
  · subst hxγ
    rw [dist_self, mul_zero, Real.cos_zero, dist_comm (γ t) y, hγ.dist_source_apply ht,
      hγ.dist_apply_target ht]
    have hsn : Real.sin (r * dist y z) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hℓ_pos hyz_lt).ne'
    rw [slerpCoeff₀_eq_sin_div hℓ_pos.ne', slerpCoeff₁_eq_sin_div hℓ_pos.ne']
    have h1 : r * (t * dist y z) = t * (r * dist y z) := by ring
    have h2 : r * ((1 - t) * dist y z) = (1 - t) * (r * dist y z) := by ring
    rw [h1, h2]
    have hadd := Real.sin_add ((1 - t) * (r * dist y z)) (t * (r * dist y z))
    rw [show (1 - t) * (r * dist y z) + t * (r * dist y z) = r * dist y z by ring] at hadd
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_le_one (Real.sin_pos_of_pos_of_lt_pi hℓ_pos hyz_lt)]
    linarith [hadd]
  have hσ_ed : edist y x < catKappaDiameter κ := by
    rw [edist_comm]; exact hdom.1
  obtain ⟨σ, hσ⟩ := h.2.1 y x hσ_ed
  have hperim_y : edist y x + edist y z + edist x z < 2 * catKappaDiameter κ := by
    rw [edist_comm y x]; convert hperim using 1; ring
  have hang := h.2.2 y x z σ γ hxy (Ne.symm hyz) hσ hγ hperim_y 1 ⟨zero_lt_one, le_rfl⟩
    t ⟨ht0, ht1.le⟩
  rw [hσ.target] at hang
  have hperim_t : edist y x + edist y (γ t) + edist x (γ t) < 2 * catKappaDiameter κ := by
    refine lt_of_le_of_lt ?_ hperim_y
    simp_rw [edist_dist]
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
      ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
      ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri := dist_triangle x z (γ t)
    have h12 : dist y (γ t) + dist z (γ t) = dist y z := by
      rw [dist_comm z (γ t), hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
    linarith
  have hcos_le := Real.strictAntiOn_cos.antitoneOn
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
  have hdom_y := edist_lt_catKappaDiameter_of_perim_lt hperim_y
  have hdom_t := edist_lt_catKappaDiameter_of_perim_lt hperim_t
  rw [cos_comparisonAngleK_of_pos (edist_lt_catKappaDiameter_iff.1 hdom_y.1 hκ)
      (edist_lt_catKappaDiameter_iff.1 hdom_y.2.1 hκ)
      (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim_y hκ).le,
    cos_comparisonAngleK_of_pos (edist_lt_catKappaDiameter_iff.1 hdom_t.1 hκ)
      (edist_lt_catKappaDiameter_iff.1 hdom_t.2.1 hκ)
      (edist_sum_lt_two_mul_catKappaDiameter_iff.1 hperim_t hκ).le] at hcos_le
  rw [comparisonCosK_def, comparisonCosK_def] at hcos_le
  simp only [not_lt.2 hκ.le, hκ.ne', ↓reduceIte] at hcos_le
  change (Real.cos (r * dist x z) - Real.cos (r * dist y x) * Real.cos (r * dist y z)) /
      (Real.sin (r * dist y x) * Real.sin (r * dist y z)) ≤
    (Real.cos (r * dist x (γ t)) - Real.cos (r * dist y x) * Real.cos (r * dist y (γ t))) /
      (Real.sin (r * dist y x) * Real.sin (r * dist y (γ t))) at hcos_le
  have hsn_x : 0 < Real.sin (r * dist y x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hr (dist_pos.2 (Ne.symm hxy)))
      (by rwa [dist_comm y x])
  have hsn_ℓ : 0 < Real.sin (r * dist y z) := Real.sin_pos_of_pos_of_lt_pi hℓ_pos hyz_lt
  have hyt_pos : 0 < r * dist y (γ t) := by
    rw [hγ.dist_source_apply ht]; exact mul_pos hr (mul_pos ht0 (dist_pos.2 hyz))
  have hyt_lt : r * dist y (γ t) < Real.pi := by
    rw [hγ.dist_source_apply ht]
    calc
      r * (t * dist y z) = t * (r * dist y z) := by ring
      _ ≤ 1 * (r * dist y z) := mul_le_mul_of_nonneg_right ht.2 hℓ_pos.le
      _ < Real.pi := by linarith
  have hsn_t : 0 < Real.sin (r * dist y (γ t)) := Real.sin_pos_of_pos_of_lt_pi hyt_pos hyt_lt
  rw [div_le_div_iff₀ (mul_pos hsn_x hsn_ℓ) (mul_pos hsn_x hsn_t)] at hcos_le
  have hmul : Real.sin (r * dist y (γ t)) *
      (Real.cos (r * dist x z) - Real.cos (r * dist y x) * Real.cos (r * dist y z)) ≤
      Real.sin (r * dist y z) *
        (Real.cos (r * dist x (γ t)) - Real.cos (r * dist y x) * Real.cos (r * dist y (γ t))) := by
    have hfac : Real.sin (r * dist y x) *
        (Real.sin (r * dist y (γ t)) *
          (Real.cos (r * dist x z) - Real.cos (r * dist y x) * Real.cos (r * dist y z))) ≤
        Real.sin (r * dist y x) *
          (Real.sin (r * dist y z) * (Real.cos (r * dist x (γ t)) -
            Real.cos (r * dist y x) * Real.cos (r * dist y (γ t)))) := by
      linarith
    exact le_of_mul_le_mul_left hfac hsn_x
  rw [hγ.dist_source_apply ht, show r * (t * dist y z) = t * (r * dist y z) by ring] at hmul
  rw [slerpCoeff₀_eq_sin_div hℓ_pos.ne', slerpCoeff₁_eq_sin_div hℓ_pos.ne']
  have hsin_sub : Real.sin ((1 - t) * (r * dist y z)) =
      Real.sin (r * dist y z) * Real.cos (t * (r * dist y z)) -
        Real.cos (r * dist y z) * Real.sin (t * (r * dist y z)) := by
    rw [show (1 - t) * (r * dist y z) = r * dist y z - t * (r * dist y z) by ring, Real.sin_sub]
  rw [hsin_sub, dist_comm x y]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn_ℓ]
  linarith

private lemma slerp_linear_comb_ge_of_perim_ge_two_pi {a b c t : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < Real.pi) (hb0 : 0 ≤ b) (hb1 : b < Real.pi) (hc0 : 0 < c) (hc1 : c < Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hper : 2 * Real.pi ≤ a + b + c) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ a + t * c) (hd2 : d ≤ b + (1 - t) * c) :
    slerpCoeff₀ c t * Real.cos a + slerpCoeff₁ c t * Real.cos b ≤ Real.cos d := by
  have hsn : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hc1
  rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne']
  have hst0 : 0 ≤ Real.sin (t * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht0 hc0.le)
      ((mul_le_of_le_one_left hc0.le ht1).trans hc1.le)
  have hst1 : 0 ≤ Real.sin ((1 - t) * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht1) hc0.le)
      ((mul_le_of_le_one_left hc0.le (sub_le_self 1 ht0)).trans hc1.le)
  by_cases h1 : a + t * c ≤ Real.pi
  · have hcos_d : Real.cos (a + t * c) ≤ Real.cos d :=
      Real.strictAntiOn_cos.antitoneOn ⟨hd0, hd1.trans h1⟩ ⟨by positivity, h1⟩ hd1
    have hcos_ac : Real.cos b ≤ Real.cos (a + c) := by
      have h2pi : 2 * Real.pi - (a + c) ∈ Icc 0 Real.pi :=
        ⟨by linarith, by linarith⟩
      have hcos_le := Real.strictAntiOn_cos.antitoneOn h2pi ⟨hb0, hb1.le⟩ (by linarith)
      rwa [Real.cos_two_pi_sub] at hcos_le
    have hdiff : slerpCoeff₀ c t * Real.cos a + slerpCoeff₁ c t * Real.cos b ≤
        Real.cos (a + t * c) := by
      rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne',
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn]
      have hsin_sub : Real.sin ((1 - t) * c) =
          Real.sin c * Real.cos (t * c) - Real.cos c * Real.sin (t * c) := by
        rw [show (1 - t) * c = c - t * c by ring, Real.sin_sub]
      rw [hsin_sub, Real.cos_add a (t * c)]
      have hcos_add := Real.cos_add a c
      have hmul : Real.sin (t * c) * Real.cos b ≤
          Real.sin (t * c) * (Real.cos a * Real.cos c - Real.sin a * Real.sin c) :=
        mul_le_mul_of_nonneg_left (by linarith) hst0
      linarith
    rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne'] at hdiff
    exact hdiff.trans hcos_d
  by_cases h2 : b + (1 - t) * c ≤ Real.pi
  · have hcos_d : Real.cos (b + (1 - t) * c) ≤ Real.cos d :=
      Real.strictAntiOn_cos.antitoneOn ⟨hd0, hd2.trans h2⟩ ⟨by positivity, h2⟩ hd2
    have hcos_bc : Real.cos a ≤ Real.cos (b + c) := by
      have h2pi : 2 * Real.pi - (b + c) ∈ Icc 0 Real.pi :=
        ⟨by linarith, by linarith⟩
      have hcos_le := Real.strictAntiOn_cos.antitoneOn h2pi ⟨ha0, ha1.le⟩ (by linarith)
      rwa [Real.cos_two_pi_sub] at hcos_le
    have hdiff : slerpCoeff₀ c t * Real.cos a + slerpCoeff₁ c t * Real.cos b ≤
        Real.cos (b + (1 - t) * c) := by
      rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne',
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn]
      have hsin_sub : Real.sin (t * c) =
          Real.sin c * Real.cos ((1 - t) * c) - Real.cos c * Real.sin ((1 - t) * c) := by
        rw [show t * c = c - (1 - t) * c by ring, Real.sin_sub]
      rw [hsin_sub, Real.cos_add b ((1 - t) * c)]
      have hcos_add := Real.cos_add b c
      have hmul : Real.sin ((1 - t) * c) * Real.cos a ≤
          Real.sin ((1 - t) * c) * (Real.cos b * Real.cos c - Real.sin b * Real.sin c) :=
        mul_le_mul_of_nonneg_left (by linarith) hst1
      linarith
    rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne'] at hdiff
    exact hdiff.trans hcos_d
  push Not at h1 h2
  have ha_ge : Real.pi - t * c ≤ a := by linarith
  have hb_ge : Real.pi - (1 - t) * c ≤ b := by linarith
  have htc_mem : Real.pi - t * c ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.2 ((mul_le_of_le_one_left hc0.le ht1).trans hc1.le),
      sub_le_self _ (mul_nonneg ht0 hc0.le)⟩
  have h1tc_mem : Real.pi - (1 - t) * c ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.2 ((mul_le_of_le_one_left hc0.le (sub_le_self 1 ht0)).trans hc1.le),
      sub_le_self _ (mul_nonneg (sub_nonneg.2 ht1) hc0.le)⟩
  have hca : Real.cos a ≤ -Real.cos (t * c) := by
    have hle := Real.strictAntiOn_cos.antitoneOn htc_mem ⟨ha0, ha1.le⟩ ha_ge
    rwa [Real.cos_pi_sub] at hle
  have hcb : Real.cos b ≤ -Real.cos ((1 - t) * c) := by
    have hle := Real.strictAntiOn_cos.antitoneOn h1tc_mem ⟨hb0, hb1.le⟩ hb_ge
    rwa [Real.cos_pi_sub] at hle
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn]
  have hadd := Real.sin_add ((1 - t) * c) (t * c)
  rw [show (1 - t) * c + t * c = c by ring] at hadd
  have hmul1 := mul_le_mul_of_nonneg_left hca hst1
  have hmul2 := mul_le_mul_of_nonneg_left hcb hst0
  have hneg_one : -1 ≤ Real.cos d := Real.neg_one_le_cos d
  nlinarith [mul_le_mul_of_nonneg_left hneg_one hsn.le]

/-- Spherical geodesic cosine comparison for any triple $x, y, z$ with pairwise distances strictly
below $D_\kappa$ when $\kappa > 0$. -/
theorem IsCATKappaSpace.geodesic_cosine_inequality_of_pos_of_edist_lt {κ : ℝ} (hκ : 0 < κ)
    {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) {x y z : X}
    (hxy : edist x y < catKappaDiameter κ) (hxz : edist x z < catKappaDiameter κ)
    (hyz : edist y z < catKappaDiameter κ) {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ y z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slerpCoeff₀ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x y) +
      slerpCoeff₁ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x z) ≤
        Real.cos (Real.sqrt κ * dist x (γ t)) := by
  by_cases hperim : edist x y + edist x z + edist y z < 2 * catKappaDiameter κ
  · exact h.geodesic_cosine_inequality_of_pos_of_edist_sum_lt hκ hγ hperim ht
  by_cases hyz_eq : y = z
  · subst hyz_eq
    have hγt : γ t = y := (dist_eq_zero.1 (by simpa using hγ.dist_source_apply ht)).symm
    simp [hγt]; linarith
  set r := Real.sqrt κ
  have hr : 0 < r := Real.sqrt_pos.2 hκ
  have hxy_lt : r * dist x y < Real.pi := by
    rw [mul_comm]; exact (lt_div_iff₀ hr).1 (edist_lt_catKappaDiameter_iff.1 hxy hκ)
  have hxz_lt : r * dist x z < Real.pi := by
    rw [mul_comm]; exact (lt_div_iff₀ hr).1 (edist_lt_catKappaDiameter_iff.1 hxz hκ)
  have hyz_lt : r * dist y z < Real.pi := by
    rw [mul_comm]; exact (lt_div_iff₀ hr).1 (edist_lt_catKappaDiameter_iff.1 hyz hκ)
  have hper_ge : 2 * Real.pi ≤ r * dist x y + r * dist x z + r * dist y z := by
    rw [edist_sum_lt_two_mul_catKappaDiameter_iff] at hperim
    push Not at hperim
    have hge := hperim.2
    rw [div_le_iff₀ hr] at hge
    linarith
  have hd1 : r * dist x (γ t) ≤ r * dist x y + t * (r * dist y z) := by
    have htri := dist_triangle x y (γ t)
    rw [hγ.dist_source_apply ht] at htri
    nlinarith [hr.le]
  have hd2 : r * dist x (γ t) ≤ r * dist x z + (1 - t) * (r * dist y z) := by
    have htri := dist_triangle x z (γ t)
    rw [dist_comm z (γ t), hγ.dist_apply_target ht] at htri
    nlinarith [hr.le]
  exact slerp_linear_comb_ge_of_perim_ge_two_pi (mul_nonneg hr.le dist_nonneg) hxy_lt
    (mul_nonneg hr.le dist_nonneg) hxz_lt (mul_pos hr (dist_pos.2 hyz_eq)) hyz_lt
    ht.1 ht.2 hper_ge (mul_nonneg hr.le dist_nonneg) hd1 hd2

/-- Spherical geodesic cosine comparison on any `IsKappaDomainRadius κ r` closed ball ($κ > 0$). -/
theorem IsCATKappaSpace.geodesic_cosine_inequality_of_pos {κ r : ℝ} (hκ : 0 < κ)
    (hr : IsKappaDomainRadius κ r) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {o x y z : X} (hx : x ∈ closedBall o r) (hy : y ∈ closedBall o r) (hz : z ∈ closedBall o r)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ y z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slerpCoeff₀ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x y) +
      slerpCoeff₁ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x z) ≤
        Real.cos (Real.sqrt κ * dist x (γ t)) :=
  have hD := isKappaDomain_closedBall o hr
  h.geodesic_cosine_inequality_of_pos_of_edist_lt hκ (hD.edist_lt_catKappaDiameter hx hy)
    (hD.edist_lt_catKappaDiameter hx hz) (hD.edist_lt_catKappaDiameter hy hz) hγ ht

/-- Truncated cone-angle geodesic cosine comparison in a $\mathrm{CAT}(1)$ space for arbitrary
$u, y_1, y_2 \in S$ with $d(y_1, y_2) < \pi$. -/
theorem IsCATKappaSpace.geodesic_cosine_inequality_coneAngle {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) {u y₁ y₂ : S} (hy : dist y₁ y₂ < Real.pi)
    {γ : ℝ → S} (hγ : TauCeti.IsGeodesicSegment γ y₁ y₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slerpCoeff₀ (dist y₁ y₂) t * Real.cos (coneAngle u y₁) +
      slerpCoeff₁ (dist y₁ y₂) t * Real.cos (coneAngle u y₂) ≤
        Real.cos (coneAngle u (γ t)) := by
  by_cases hy_eq : y₁ = y₂
  · subst hy_eq
    have hγt : γ t = y₁ := (dist_eq_zero.1 (by simpa using hγ.dist_source_apply ht)).symm
    simp [hγt]; linarith
  set c := dist y₁ y₂
  have hc0 : 0 < c := dist_pos.2 hy_eq
  have hsn : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hy
  have hst0 : 0 ≤ Real.sin (t * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.1 hc0.le)
      ((mul_le_of_le_one_left hc0.le ht.2).trans hy.le)
  have hst1 : 0 ≤ Real.sin ((1 - t) * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht.2) hc0.le)
      ((mul_le_of_le_one_left hc0.le (sub_le_self 1 ht.1)).trans hy.le)
  have hsin_sum_ge : Real.sin c ≤ Real.sin ((1 - t) * c) + Real.sin (t * c) := by
    have hsum := Real.sin_add_sin ((1 - t) * c) (t * c)
    have h1 : (((1 - t) * c + t * c) / 2) = c / 2 := by ring
    have h2 : (((1 - t) * c - t * c) / 2) = (1 / 2 - t) * c := by ring
    rw [h1, h2] at hsum
    have hsin_half : 0 ≤ Real.sin (c / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hc0.le zero_le_two)
        (by linarith [Real.pi_pos])
    have hcos_le : Real.cos (c / 2) ≤ Real.cos ((1 / 2 - t) * c) := by
      have habs : |(1 / 2 - t) * c| ≤ c / 2 := by
        have h12 : |1 / 2 - t| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
        rw [abs_mul, abs_of_nonneg hc0.le]
        nlinarith [hc0]
      have hle := Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith [hy])⟩
        ⟨div_nonneg hc0.le zero_le_two, by linarith [hy]⟩ habs
      rwa [Real.cos_abs] at hle
    have h2s : Real.sin c = 2 * Real.sin (c / 2) * Real.cos (c / 2) := by
      simpa [mul_div_cancel₀ c (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (c / 2)
    rw [hsum, h2s]
    nlinarith
  by_cases h1 : Real.pi ≤ dist u y₁ <;> by_cases h2 : Real.pi ≤ dist u y₂
  · rw [coneAngle_def u y₁, min_eq_right h1, coneAngle_def u y₂, min_eq_right h2, Real.cos_pi]
    rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne',
      mul_neg_one, mul_neg_one, ← neg_add, ← add_div]
    have hle_neg1 : -((Real.sin ((1 - t) * c) + Real.sin (t * c)) / Real.sin c) ≤ -1 := by
      rw [neg_le_neg_iff, one_le_div hsn]; exact hsin_sum_ge
    exact hle_neg1.trans (Real.neg_one_le_cos _)
  · push Not at h2
    rw [coneAngle_def u y₁, min_eq_right h1, Real.cos_pi, coneAngle_def u y₂, min_eq_left h2.le]
    by_cases hbd : dist u y₂ + (1 - t) * c ≤ Real.pi
    · have hle_u : coneAngle u (γ t) ≤ dist u y₂ + (1 - t) * c :=
        (coneAngle_le_dist u (γ t)).trans (by
          have htri := dist_triangle u y₂ (γ t)
          rwa [dist_comm y₂ (γ t), hγ.dist_apply_target ht] at htri)
      have hcos_u : Real.cos (dist u y₂ + (1 - t) * c) ≤ Real.cos (coneAngle u (γ t)) :=
        Real.strictAntiOn_cos.antitoneOn ⟨coneAngle_nonneg _ _, hle_u.trans hbd⟩
          ⟨add_nonneg dist_nonneg (mul_nonneg (sub_nonneg.2 ht.2) hc0.le), hbd⟩ hle_u
      refine le_trans ?_ hcos_u
      rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne',
        mul_neg_one, ← neg_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn]
      have hsin_sub : Real.sin (t * c) =
          Real.sin c * Real.cos ((1 - t) * c) - Real.cos c * Real.sin ((1 - t) * c) := by
        rw [show t * c = c - (1 - t) * c by ring, Real.sin_sub]
      rw [hsin_sub, Real.cos_add (dist u y₂) ((1 - t) * c)]
      have hcos_add := Real.cos_add (dist u y₂) c
      have hneg1 := Real.neg_one_le_cos (dist u y₂ + c)
      nlinarith [mul_le_mul_of_nonneg_left hneg1 hst1]
    · push Not at hbd
      have hcb : Real.cos (dist u y₂) ≤ -Real.cos ((1 - t) * c) := by
        have hmem : Real.pi - (1 - t) * c ∈ Icc 0 Real.pi :=
          ⟨sub_nonneg.2 ((mul_le_of_le_one_left hc0.le (sub_le_self 1 ht.1)).trans hy.le),
            sub_le_self _ (mul_nonneg (sub_nonneg.2 ht.2) hc0.le)⟩
        have hle := Real.strictAntiOn_cos.antitoneOn hmem ⟨dist_nonneg, h2.le⟩ (by linarith)
        rwa [Real.cos_pi_sub] at hle
      have hca : (-1 : ℝ) ≤ -Real.cos (t * c) := by
        linarith [Real.cos_le_one (t * c)]
      rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne',
        mul_neg_one, ← neg_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn]
      have hadd := Real.sin_add ((1 - t) * c) (t * c)
      rw [show (1 - t) * c + t * c = c by ring] at hadd
      have hmul1 : -Real.sin ((1 - t) * c) ≤ -Real.sin ((1 - t) * c) * Real.cos (t * c) := by
        nlinarith [Real.cos_le_one (t * c)]
      have hmul2 := mul_le_mul_of_nonneg_left hcb hst0
      have hneg1 : -1 ≤ Real.cos (coneAngle u (γ t)) := Real.neg_one_le_cos _
      nlinarith [mul_le_mul_of_nonneg_left hneg1 hsn.le]
  · push Not at h1
    rw [coneAngle_def u y₂, min_eq_right h2, Real.cos_pi, coneAngle_def u y₁, min_eq_left h1.le]
    by_cases hbd : dist u y₁ + t * c ≤ Real.pi
    · have hle_u : coneAngle u (γ t) ≤ dist u y₁ + t * c :=
        (coneAngle_le_dist u (γ t)).trans (by
          have htri := dist_triangle u y₁ (γ t)
          rwa [hγ.dist_source_apply ht] at htri)
      have hcos_u : Real.cos (dist u y₁ + t * c) ≤ Real.cos (coneAngle u (γ t)) :=
        Real.strictAntiOn_cos.antitoneOn ⟨coneAngle_nonneg _ _, hle_u.trans hbd⟩
          ⟨add_nonneg dist_nonneg (mul_nonneg ht.1 hc0.le), hbd⟩ hle_u
      refine le_trans ?_ hcos_u
      rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne',
        mul_neg_one, ← neg_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn]
      have hsin_sub : Real.sin ((1 - t) * c) =
          Real.sin c * Real.cos (t * c) - Real.cos c * Real.sin (t * c) := by
        rw [show (1 - t) * c = c - t * c by ring, Real.sin_sub]
      rw [hsin_sub, Real.cos_add (dist u y₁) (t * c)]
      have hcos_add := Real.cos_add (dist u y₁) c
      have hneg1 := Real.neg_one_le_cos (dist u y₁ + c)
      nlinarith [mul_le_mul_of_nonneg_left hneg1 hst0]
    · push Not at hbd
      have hca : Real.cos (dist u y₁) ≤ -Real.cos (t * c) := by
        have hmem : Real.pi - t * c ∈ Icc 0 Real.pi :=
          ⟨sub_nonneg.2 ((mul_le_of_le_one_left hc0.le ht.2).trans hy.le),
            sub_le_self _ (mul_nonneg ht.1 hc0.le)⟩
        have hle := Real.strictAntiOn_cos.antitoneOn hmem ⟨dist_nonneg, h1.le⟩ (by linarith)
        rwa [Real.cos_pi_sub] at hle
      rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne',
        mul_neg_one, ← neg_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsn]
      have hadd := Real.sin_add ((1 - t) * c) (t * c)
      rw [show (1 - t) * c + t * c = c by ring] at hadd
      have hmul1 := mul_le_mul_of_nonneg_left hca hst1
      have hmul2 : -Real.sin (t * c) ≤ -Real.sin (t * c) * Real.cos ((1 - t) * c) := by
        nlinarith [Real.cos_le_one ((1 - t) * c)]
      have hneg1 : -1 ≤ Real.cos (coneAngle u (γ t)) := Real.neg_one_le_cos _
      nlinarith [mul_le_mul_of_nonneg_left hneg1 hsn.le]
  · push Not at h1 h2
    rw [coneAngle_def u y₁, min_eq_left h1.le, coneAngle_def u y₂, min_eq_left h2.le]
    have hD1 : catKappaDiameter 1 = ENNReal.ofReal Real.pi := by
      rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one]
    have h1' : edist u y₁ < catKappaDiameter 1 := by
      rw [hD1, edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 h1
    have h2' : edist u y₂ < catKappaDiameter 1 := by
      rw [hD1, edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 h2
    have h3' : edist y₁ y₂ < catKappaDiameter 1 := by
      rw [hD1, edist_dist]; exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hy
    have hcos_ge := h.geodesic_cosine_inequality_of_pos_of_edist_lt one_pos h1' h2' h3' hγ ht
    simp only [Real.sqrt_one, one_mul] at hcos_ge
    by_cases hgt : Real.pi ≤ dist u (γ t)
    · rw [coneAngle_def u (γ t), min_eq_right hgt, Real.cos_pi]
      have hsum_ge : 2 * Real.pi ≤ dist u y₁ + dist u y₂ + dist y₁ y₂ := by
        have htri1 := dist_triangle u y₁ (γ t)
        have htri2 := dist_triangle u y₂ (γ t)
        rw [hγ.dist_source_apply ht] at htri1
        rw [dist_comm y₂ (γ t), hγ.dist_apply_target ht] at htri2
        linarith
      simpa [Real.cos_pi] using
        slerp_linear_comb_ge_of_perim_ge_two_pi dist_nonneg h1 dist_nonneg h2 hc0 hy ht.1 ht.2
          hsum_ge Real.pi_nonneg
          (by linarith [dist_triangle u y₁ (γ t), hγ.dist_source_apply ht])
          (by linarith [dist_triangle u y₂ (γ t), dist_comm y₂ (γ t), hγ.dist_apply_target ht])
    · push Not at hgt
      rwa [coneAngle_def u (γ t), min_eq_left hgt.le]

/-- Hyperbolic geodesic cosine comparison in a $\mathrm{CAT}(\kappa)$ space for $\kappa < 0$. -/
theorem IsCATKappaSpace.geodesic_cosine_inequality_of_neg {κ : ℝ} (hκ : κ < 0)
    {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) {x y z : X}
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ y z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.sinh (Real.sqrt (-κ) * dist y z) * Real.cosh (Real.sqrt (-κ) * dist x (γ t)) ≤
      Real.sinh ((1 - t) * (Real.sqrt (-κ) * dist y z)) *
          Real.cosh (Real.sqrt (-κ) * dist x y) +
        Real.sinh (t * (Real.sqrt (-κ) * dist y z)) *
          Real.cosh (Real.sqrt (-κ) * dist x z) := by
  set r := Real.sqrt (-κ)
  have hr : 0 < r := Real.sqrt_pos.2 (neg_pos.2 hκ)
  by_cases hyz : y = z
  · subst hyz; simp [dist_self]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hγ.source]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [hγ.target]
  have hℓ_pos : 0 < r * dist y z := mul_pos hr (dist_pos.2 hyz)
  have hsh_ℓ : 0 < Real.sinh (r * dist y z) := Real.sinh_pos_iff.2 hℓ_pos
  by_cases hxy : x = y
  · subst hxy
    rw [dist_self, mul_zero, Real.cosh_zero, mul_one, hγ.dist_source_apply ht,
      show r * (t * dist x z) = t * (r * dist x z) by ring]
    have hsub : Real.sinh ((1 - t) * (r * dist x z)) =
        Real.sinh (r * dist x z) * Real.cosh (t * (r * dist x z)) -
          Real.cosh (r * dist x z) * Real.sinh (t * (r * dist x z)) := by
      rw [show (1 - t) * (r * dist x z) = r * dist x z - t * (r * dist x z) by ring, Real.sinh_sub]
    rw [hsub]
    ring_nf; exact le_rfl
  by_cases hxz : x = z
  · subst hxz
    rw [dist_self, mul_zero, Real.cosh_zero, mul_one, dist_comm x (γ t), hγ.dist_apply_target ht,
      dist_comm x y, show r * ((1 - t) * dist y x) = (1 - t) * (r * dist y x) by ring]
    have hsub : Real.sinh (t * (r * dist y x)) =
        Real.sinh (r * dist y x) * Real.cosh ((1 - t) * (r * dist y x)) -
          Real.cosh (r * dist y x) * Real.sinh ((1 - t) * (r * dist y x)) := by
      rw [show t * (r * dist y x) = r * dist y x - (1 - t) * (r * dist y x) by ring, Real.sinh_sub]
    rw [hsub]
    ring_nf; exact le_rfl
  by_cases hxγ : x = γ t
  · subst hxγ
    rw [dist_self, mul_zero, Real.cosh_zero, mul_one, dist_comm (γ t) y, hγ.dist_source_apply ht,
      hγ.dist_apply_target ht,
      show r * (t * dist y z) = t * (r * dist y z) by ring,
      show r * ((1 - t) * dist y z) = (1 - t) * (r * dist y z) by ring]
    have hadd := Real.sinh_add ((1 - t) * (r * dist y z)) (t * (r * dist y z))
    rw [show (1 - t) * (r * dist y z) + t * (r * dist y z) = r * dist y z by ring] at hadd
    linarith [hadd]
  have hperim_y : edist y x + edist y z + edist x z < 2 * catKappaDiameter κ := by
    rw [catKappaDiameter_of_nonpos hκ.le, ENNReal.mul_top two_ne_zero]
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨edist_lt_top _ _, edist_lt_top _ _⟩, edist_lt_top _ _⟩
  obtain ⟨σ, hσ⟩ := h.2.1 y x (by rw [catKappaDiameter_of_nonpos hκ.le]; exact edist_lt_top _ _)
  have hang := h.2.2 y x z σ γ hxy (Ne.symm hyz) hσ hγ hperim_y 1 ⟨zero_lt_one, le_rfl⟩
    t ⟨ht0, ht1.le⟩
  rw [hσ.target] at hang
  have hcos_le := Real.strictAntiOn_cos.antitoneOn
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
    ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
  rw [cos_comparisonAngleK_of_nonpos hκ.le, cos_comparisonAngleK_of_nonpos hκ.le,
    comparisonCosK_of_neg hκ, comparisonCosK_of_neg hκ] at hcos_le
  have hsh_x : 0 < Real.sinh (r * dist y x) :=
    Real.sinh_pos_iff.2 (mul_pos hr (dist_pos.2 (Ne.symm hxy)))
  have hsh_t : 0 < Real.sinh (r * dist y (γ t)) := by
    rw [hγ.dist_source_apply ht]
    exact Real.sinh_pos_iff.2 (mul_pos hr (mul_pos ht0 (dist_pos.2 hyz)))
  rw [div_le_div_iff₀ (mul_pos hsh_x hsh_ℓ) (mul_pos hsh_x hsh_t)] at hcos_le
  have hmul : Real.sinh (r * dist y (γ t)) *
      (Real.cosh (r * dist y x) * Real.cosh (r * dist y z) - Real.cosh (r * dist x z)) ≤
      Real.sinh (r * dist y z) *
        (Real.cosh (r * dist y x) * Real.cosh (r * dist y (γ t)) -
          Real.cosh (r * dist x (γ t))) := by
    have hfac : Real.sinh (r * dist y x) * (Real.sinh (r * dist y (γ t)) *
          (Real.cosh (r * dist y x) * Real.cosh (r * dist y z) - Real.cosh (r * dist x z))) ≤
        Real.sinh (r * dist y x) * (Real.sinh (r * dist y z) *
          (Real.cosh (r * dist y x) * Real.cosh (r * dist y (γ t)) -
            Real.cosh (r * dist x (γ t)))) := by
      linarith
    exact le_of_mul_le_mul_left hfac hsh_x
  rw [hγ.dist_source_apply ht, show r * (t * dist y z) = t * (r * dist y z) by ring] at hmul
  have hsub : Real.sinh ((1 - t) * (r * dist y z)) =
      Real.sinh (r * dist y z) * Real.cosh (t * (r * dist y z)) -
        Real.cosh (r * dist y z) * Real.sinh (t * (r * dist y z)) := by
    rw [show (1 - t) * (r * dist y z) = r * dist y z - t * (r * dist y z) by ring, Real.sinh_sub]
  rw [hsub, dist_comm x y]
  linarith

/-- Euclidean $\mathrm{CN}(0)$ geodesic inequality in any $\mathrm{CAT}(\kappa)$ space with
$\kappa \le 0$. -/
theorem IsCATKappaSpace.geodesic_cosine_inequality_of_nonpos {κ : ℝ} (hκ : κ ≤ 0)
    {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) {x y z : X}
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ y z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) ^ 2 ≤
      (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2 := by
  let : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
  exact hγ.dist_sq_le x ht

/-- Unified constant-curvature geodesic cosine comparison in a $\mathrm{CAT}(\kappa)$ space on
any `IsKappaDomainRadius κ r` closed ball. -/
theorem IsCATKappaSpace.geodesic_cosine_inequality {κ r : ℝ} (hr : IsKappaDomainRadius κ r)
    {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X) {o x y z : X}
    (hx : x ∈ closedBall o r) (hy : y ∈ closedBall o r) (hz : z ∈ closedBall o r)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ y z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    if κ < 0 then
      Real.sinh (Real.sqrt (-κ) * dist y z) * Real.cosh (Real.sqrt (-κ) * dist x (γ t)) ≤
        Real.sinh ((1 - t) * (Real.sqrt (-κ) * dist y z)) *
            Real.cosh (Real.sqrt (-κ) * dist x y) +
          Real.sinh (t * (Real.sqrt (-κ) * dist y z)) *
            Real.cosh (Real.sqrt (-κ) * dist x z)
    else if κ = 0 then
      dist x (γ t) ^ 2 ≤
        (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2
    else
      slerpCoeff₀ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x y) +
        slerpCoeff₁ (Real.sqrt κ * dist y z) t * Real.cos (Real.sqrt κ * dist x z) ≤
          Real.cos (Real.sqrt κ * dist x (γ t)) := by
  rcases lt_trichotomy κ 0 with hκ | rfl | hκ
  · rw [ite_eq_left hκ]; exact h.geodesic_cosine_inequality_of_neg hκ hγ ht
  · simp only [lt_self_iff_false, ↓reduceIte]
    exact h.geodesic_cosine_inequality_of_nonpos le_rfl hγ ht
  · rw [ite_eq_right (not_lt.2 hκ.le), ite_eq_right hκ.ne']
    exact h.geodesic_cosine_inequality_of_pos hκ hr hx hy hz hγ ht

end GeodesicCosine

/-! ### 3. Geodesics in Euclidean Cones over $\mathrm{CAT}(1)$ Spaces -/

section ConeGeodesics

/-- Planar $x$-coordinate along a straight line between $(r_1, 0)$ and
$(r_2 \cos \theta, r_2 \sin \theta)$. -/
noncomputable def conePlanarX (r₁ r₂ θ t : ℝ) : ℝ :=
  (1 - t) * r₁ + t * r₂ * Real.cos θ

/-- Planar $y$-coordinate along a straight line between $(r_1, 0)$ and
$(r_2 \cos \theta, r_2 \sin \theta)$. -/
noncomputable def conePlanarY (r₂ θ t : ℝ) : ℝ :=
  t * r₂ * Real.sin θ

/-- Planar radius along a straight line between $(r_1, 0)$ and
$(r_2 \cos \theta, r_2 \sin \theta)$. -/
noncomputable def conePlanarRad (r₁ r₂ θ t : ℝ) : ℝ :=
  Real.sqrt (conePlanarX r₁ r₂ θ t ^ 2 + conePlanarY r₂ θ t ^ 2)

/-- Planar angle in $[0, \pi]$ along a straight line between $(r_1, 0)$ and
$(r_2 \cos \theta, r_2 \sin \theta)$. -/
noncomputable def conePlanarPhi (r₁ r₂ θ t : ℝ) : ℝ :=
  Real.arccos (conePlanarX r₁ r₂ θ t / conePlanarRad r₁ r₂ θ t)

lemma conePlanarX_def (r₁ r₂ θ t : ℝ) :
    conePlanarX r₁ r₂ θ t = (1 - t) * r₁ + t * r₂ * Real.cos θ := rfl

lemma conePlanarY_def (r₂ θ t : ℝ) :
    conePlanarY r₂ θ t = t * r₂ * Real.sin θ := rfl

lemma conePlanarRad_def (r₁ r₂ θ t : ℝ) :
    conePlanarRad r₁ r₂ θ t = Real.sqrt (conePlanarX r₁ r₂ θ t ^ 2 + conePlanarY r₂ θ t ^ 2) :=
  rfl

lemma conePlanarPhi_def (r₁ r₂ θ t : ℝ) :
    conePlanarPhi r₁ r₂ θ t = Real.arccos (conePlanarX r₁ r₂ θ t / conePlanarRad r₁ r₂ θ t) :=
  rfl

lemma conePlanarRad_sq_eq (r₁ r₂ θ t : ℝ) :
    conePlanarX r₁ r₂ θ t ^ 2 + conePlanarY r₂ θ t ^ 2 =
      ((1 - t) * r₁) ^ 2 + (t * r₂) ^ 2 + 2 * t * (1 - t) * r₁ * r₂ * Real.cos θ := by
  dsimp only [conePlanarX, conePlanarY]
  linear_combination (t * r₂) ^ 2 * Real.sin_sq_add_cos_sq θ

lemma conePlanarRad_pos {r₁ r₂ θ t : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < conePlanarRad r₁ r₂ θ t := by
  rw [conePlanarRad]
  apply Real.sqrt_pos.2
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [conePlanarX, conePlanarY]; ring_nf; exact sq_pos_of_pos hr₁
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hy : 0 < conePlanarY r₂ θ t := mul_pos (mul_pos ht0 hr₂) hsin
    nlinarith [sq_nonneg (conePlanarX r₁ r₂ θ t)]

lemma cos_conePlanarPhi {r₁ r₂ θ t : ℝ} (hR : 0 < conePlanarRad r₁ r₂ θ t) :
    Real.cos (conePlanarPhi r₁ r₂ θ t) = conePlanarX r₁ r₂ θ t / conePlanarRad r₁ r₂ θ t := by
  rw [conePlanarPhi, Real.cos_arccos]
  · rw [le_div_iff₀ hR, neg_mul, neg_le_iff_add_nonneg]
    have hsq : conePlanarX r₁ r₂ θ t ^ 2 ≤ conePlanarRad r₁ r₂ θ t ^ 2 := by
      rw [conePlanarRad, Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg (conePlanarY r₂ θ t)]
    nlinarith [abs_le.1 (sq_le_sq.1 hsq)]
  · rw [div_le_one hR]
    have hsq : conePlanarX r₁ r₂ θ t ^ 2 ≤ conePlanarRad r₁ r₂ θ t ^ 2 := by
      rw [conePlanarRad, Real.sq_sqrt (by positivity)]
      linarith [sq_nonneg (conePlanarY r₂ θ t)]
    have habs : |conePlanarX r₁ r₂ θ t| ≤ conePlanarRad r₁ r₂ θ t := by
      rw [← abs_of_pos hR]; exact sq_le_sq.1 hsq
    exact (abs_le.1 habs).2

lemma sin_conePlanarPhi {r₁ r₂ θ t : ℝ} (hr₂ : 0 < r₂) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) (hR : 0 < conePlanarRad r₁ r₂ θ t) :
    Real.sin (conePlanarPhi r₁ r₂ θ t) = conePlanarY r₂ θ t / conePlanarRad r₁ r₂ θ t := by
  rw [conePlanarPhi, Real.sin_arccos]
  have hy : 0 ≤ conePlanarY r₂ θ t :=
    mul_nonneg (mul_nonneg ht.1 hr₂.le) (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ)
  have hsq : 1 - (conePlanarX r₁ r₂ θ t / conePlanarRad r₁ r₂ θ t) ^ 2 =
      (conePlanarY r₂ θ t / conePlanarRad r₁ r₂ θ t) ^ 2 := by
    have hR2 : conePlanarRad r₁ r₂ θ t ^ 2 = conePlanarX r₁ r₂ θ t ^ 2 + conePlanarY r₂ θ t ^ 2 :=
      Real.sq_sqrt (by positivity)
    field_simp [hR.ne']
    linarith
  rw [hsq, Real.sqrt_sq (div_nonneg hy hR.le)]

lemma conePlanarPhi_zero {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁) : conePlanarPhi r₁ r₂ θ 0 = 0 := by
  have hR : conePlanarRad r₁ r₂ θ 0 = r₁ := by
    simp [conePlanarRad, conePlanarX, conePlanarY, Real.sqrt_sq hr₁.le]
  rw [conePlanarPhi, hR]
  simp [conePlanarX, hr₁.ne']

lemma conePlanarPhi_one {r₁ r₂ θ : ℝ} (hr₂ : 0 < r₂) (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    conePlanarPhi r₁ r₂ θ 1 = θ := by
  have hR : conePlanarRad r₁ r₂ θ 1 = r₂ := by
    rw [conePlanarRad, conePlanarRad_sq_eq]
    simp [Real.sqrt_sq hr₂.le]
  rw [conePlanarPhi, hR]
  simp [conePlanarX, hr₂.ne', Real.arccos_cos hθ0 hθπ]

lemma conePlanarPhi_strictMono {r₁ r₂ θ s t : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    conePlanarPhi r₁ r₂ θ s < conePlanarPhi r₁ r₂ θ t := by
  have hRs := conePlanarRad_pos hr₁ hr₂ hθ0 hθπ hs
  have hRt := conePlanarRad_pos hr₁ hr₂ hθ0 hθπ ht
  have hsin_diff :
      Real.sin (conePlanarPhi r₁ r₂ θ t - conePlanarPhi r₁ r₂ θ s) =
        (t - s) * r₁ * r₂ * Real.sin θ / (conePlanarRad r₁ r₂ θ s * conePlanarRad r₁ r₂ θ t) := by
    rw [Real.sin_sub, sin_conePlanarPhi hr₂ hθ0.le hθπ.le ht hRt, cos_conePlanarPhi hRs,
      cos_conePlanarPhi hRt, sin_conePlanarPhi hr₂ hθ0.le hθπ.le hs hRs]
    dsimp only [conePlanarX, conePlanarY]
    field_simp [hRs.ne', hRt.ne']
    ring
  have hsin_pos : 0 < Real.sin (conePlanarPhi r₁ r₂ θ t - conePlanarPhi r₁ r₂ θ s) := by
    rw [hsin_diff]
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.2 hst) hr₁) hr₂)
      (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)) (mul_pos hRs hRt)
  by_contra hle
  push Not at hle
  have hneg : 0 ≤ -(conePlanarPhi r₁ r₂ θ t - conePlanarPhi r₁ r₂ θ s) := by linarith
  have hle_pi : -(conePlanarPhi r₁ r₂ θ t - conePlanarPhi r₁ r₂ θ s) ≤ Real.pi := by
    have h1 : 0 ≤ conePlanarPhi r₁ r₂ θ s := Real.arccos_nonneg _
    have h2 : conePlanarPhi r₁ r₂ θ t ≤ Real.pi := Real.arccos_le_pi _
    have h3 : 0 ≤ conePlanarPhi r₁ r₂ θ t := Real.arccos_nonneg _
    have h4 : conePlanarPhi r₁ r₂ θ s ≤ Real.pi := Real.arccos_le_pi _
    linarith
  have hsin_neg : 0 ≤ Real.sin (-(conePlanarPhi r₁ r₂ θ t - conePlanarPhi r₁ r₂ θ s)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hneg hle_pi
  rw [Real.sin_neg] at hsin_neg
  linarith

lemma conePlanarPhi_mem_Icc {r₁ r₂ θ t : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi) (ht : t ∈ Icc (0 : ℝ) 1) :
    conePlanarPhi r₁ r₂ θ t ∈ Icc 0 θ := by
  constructor
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [conePlanarPhi_zero hr₁]
    · rw [← conePlanarPhi_zero (r₁ := r₁) (r₂ := r₂) (θ := θ) hr₁]
      exact (conePlanarPhi_strictMono hr₁ hr₂ hθ0 hθπ (left_mem_Icc.2 zero_le_one) ht ht0).le
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [conePlanarPhi_one hr₂ hθ0.le hθπ.le]
    · nth_rw 2 [← conePlanarPhi_one (r₁ := r₁) (r₂ := r₂) hr₂ hθ0.le hθπ.le]
      exact (conePlanarPhi_strictMono hr₁ hr₂ hθ0 hθπ ht (right_mem_Icc.2 zero_le_one) ht1).le

lemma conePlanarRad_mul_slerpCoeff {r₁ r₂ θ t : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hθ0 : 0 < θ)
    (hθπ : θ < Real.pi) (ht : t ∈ Icc (0 : ℝ) 1) :
    conePlanarRad r₁ r₂ θ t * slerpCoeff₀ θ (conePlanarPhi r₁ r₂ θ t / θ) = (1 - t) * r₁ ∧
      conePlanarRad r₁ r₂ θ t * slerpCoeff₁ θ (conePlanarPhi r₁ r₂ θ t / θ) = t * r₂ := by
  have hR := conePlanarRad_pos hr₁ hr₂ hθ0 hθπ ht
  have hsn : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  rw [slerpCoeff₀_eq_sin_div hθ0.ne', slerpCoeff₁_eq_sin_div hθ0.ne']
  have h1 : (1 - conePlanarPhi r₁ r₂ θ t / θ) * θ = θ - conePlanarPhi r₁ r₂ θ t := by
    field_simp [hθ0.ne']
  have h2 : (conePlanarPhi r₁ r₂ θ t / θ) * θ = conePlanarPhi r₁ r₂ θ t :=
    div_mul_cancel₀ _ hθ0.ne'
  rw [h1, h2, Real.sin_sub, sin_conePlanarPhi hr₂ hθ0.le hθπ.le ht hR, cos_conePlanarPhi hR]
  dsimp only [conePlanarX, conePlanarY]
  constructor
  · field_simp [hR.ne', hsn.ne']; ring
  · field_simp [hR.ne', hsn.ne']

/-- Explicit canonical geodesic in `Metric.MetricCone S` for a $\mathrm{CAT}(1)$ space `S`. -/
noncomputable def IsCATKappaSpace.coneGeodesic {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) (x₁ x₂ : MetricCone S) (t : ℝ) : MetricCone S :=
  match x₁, x₂ with
  | .vertex, .vertex => .vertex
  | .vertex, .ray y₂ r₂ _ => coneGeodesicRay y₂ (t * r₂)
  | .ray y₁ r₁ _, .vertex => coneGeodesicRay y₁ ((1 - t) * r₁)
  | .ray y₁ r₁ hr₁, .ray y₂ r₂ hr₂ =>
    @dite _ (Real.pi ≤ dist y₁ y₂) (Classical.propDecidable _)
      (fun _ ↦ if t ≤ r₁ / (r₁ + r₂) then coneGeodesicRay y₁ (r₁ - t * (r₁ + r₂))
        else coneGeodesicRay y₂ (t * (r₁ + r₂) - r₁))
      (fun hpi ↦ @dite _ (y₁ = y₂) (Classical.propDecidable _)
        (fun _ ↦ coneGeodesicRay y₁ ((1 - t) * r₁ + t * r₂))
        (fun hy ↦
          let u := projIcc (0 : ℝ) 1 zero_le_one t
          let θ := dist y₁ y₂
          .ray (catKappaGeodesic 1 h y₁ y₂ (conePlanarPhi r₁ r₂ θ u / θ))
            (conePlanarRad r₁ r₂ θ u)
            (conePlanarRad_pos hr₁ hr₂ (dist_pos.2 hy) (lt_of_not_ge hpi)
              (Subtype.coe_prop (projIcc (0 : ℝ) 1 zero_le_one t)))))

lemma IsCATKappaSpace.coneGeodesic_vertex_vertex {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) (t : ℝ) :
    h.coneGeodesic .vertex .vertex t = .vertex := rfl

lemma IsCATKappaSpace.coneGeodesic_vertex_ray {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) (y₂ : S) {r₂ : ℝ} (hr₂ : 0 < r₂) (t : ℝ) :
    h.coneGeodesic .vertex (.ray y₂ r₂ hr₂) t = coneGeodesicRay y₂ (t * r₂) := rfl

lemma IsCATKappaSpace.coneGeodesic_ray_vertex {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) (y₁ : S) {r₁ : ℝ} (hr₁ : 0 < r₁) (t : ℝ) :
    h.coneGeodesic (.ray y₁ r₁ hr₁) .vertex t = coneGeodesicRay y₁ ((1 - t) * r₁) := rfl

lemma IsCATKappaSpace.coneGeodesic_ray_ray_of_pi_le {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) {y₁ y₂ : S} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hpi : Real.pi ≤ dist y₁ y₂) (t : ℝ) :
    h.coneGeodesic (.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) t =
      if t ≤ r₁ / (r₁ + r₂) then coneGeodesicRay y₁ (r₁ - t * (r₁ + r₂))
      else coneGeodesicRay y₂ (t * (r₁ + r₂) - r₁) := by
  dsimp only [IsCATKappaSpace.coneGeodesic]
  exact dite_eq_left hpi

lemma IsCATKappaSpace.coneGeodesic_ray_ray_same {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) (y : S) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (t : ℝ) :
    h.coneGeodesic (.ray y r₁ hr₁) (.ray y r₂ hr₂) t =
      coneGeodesicRay y ((1 - t) * r₁ + t * r₂) := by
  dsimp only [IsCATKappaSpace.coneGeodesic]
  rw [dite_eq_right (by simpa using Real.pi_pos.not_ge), dite_eq_left rfl]

lemma IsCATKappaSpace.coneGeodesic_ray_ray_of_lt_pi_ne {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) {y₁ y₂ : S} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hpi : dist y₁ y₂ < Real.pi) (hy : y₁ ≠ y₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    h.coneGeodesic (.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) t =
      .ray (catKappaGeodesic 1 h y₁ y₂ (conePlanarPhi r₁ r₂ (dist y₁ y₂) t / dist y₁ y₂))
        (conePlanarRad r₁ r₂ (dist y₁ y₂) t)
        (conePlanarRad_pos hr₁ hr₂ (dist_pos.2 hy) hpi ht) := by
  dsimp only [IsCATKappaSpace.coneGeodesic]
  rw [dite_eq_right hpi.not_ge, dite_eq_right hy]
  simp only [projIcc_of_mem zero_le_one ht]

private lemma concat_geodesicSegment_of_add {X : Type*} [PseudoMetricSpace X] {x y m : X}
    {γ₁ γ₂ : ℝ → X} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hx : dist x m = s₀ * dist x y) (hy : dist m y = (1 - s₀) * dist x y)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x m) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ m y) :
    TauCeti.IsGeodesicSegment
      (fun u ↦ if u ≤ s₀ then γ₁ (u / s₀) else γ₂ ((u - s₀) / (1 - s₀))) x y := by
  let γ : ℝ → X := fun u ↦ if u ≤ s₀ then γ₁ (u / s₀) else γ₂ ((u - s₀) / (1 - s₀))
  have hs0 : 0 < s₀ := hs₀.1
  have h1s0 : 0 < 1 - s₀ := sub_pos.2 hs₀.2
  have hhalf : γ s₀ = m := by simp only [γ, le_rfl, ↓reduceIte, div_self hs0.ne', hγ₁.target]
  have hcross : ∀ u v, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ s₀ → s₀ ≤ v →
      dist (γ u) (γ v) = (v - u) * dist x y := fun u v hu hv hus hsv ↦ by
    have hu1 : u / s₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hu.1 hs0.le, (div_le_one hs0).2 hus⟩
    have hv1 : (v - s₀) / (1 - s₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hsv) h1s0.le, (div_le_one h1s0).2 (by linarith [hv.2])⟩
    have hγu : γ u = γ₁ (u / s₀) := by simp only [γ, hus, ↓reduceIte]
    have hγv : γ v = γ₂ ((v - s₀) / (1 - s₀)) := by
      rcases eq_or_lt_of_le hsv with rfl | hlt
      · rw [hhalf]; simp [hγ₂.source]
      · simp only [γ, not_le.2 hlt, ↓reduceIte]
    have hd_xu : dist x (γ u) = u * dist x y := by
      rw [hγu, hγ₁.dist_source_apply hu1, hx]; field_simp [hs0.ne']
    have hd_um : dist (γ u) m = (s₀ - u) * dist x y := by
      rw [hγu, hγ₁.dist_apply_target hu1, hx]; field_simp [hs0.ne']
    have hd_mv : dist m (γ v) = (v - s₀) * dist x y := by
      rw [hγv, hγ₂.dist_source_apply hv1, hy]; field_simp [h1s0.ne']
    have hd_vy : dist (γ v) y = (1 - v) * dist x y := by
      rw [hγv, hγ₂.dist_apply_target hv1, hy]; field_simp [h1s0.ne']; ring
    refine le_antisymm ?_ ?_
    · linarith [dist_triangle (γ u) m (γ v)]
    · linarith [dist_triangle x (γ u) y, dist_triangle (γ u) (γ v) y]
  refine ⟨by simp [hs0.le, hγ₁.source],
    by simp [not_le.2 hs₀.2, div_self h1s0.ne', hγ₂.target], fun u hu v hv ↦ ?_⟩
  by_cases hus : u ≤ s₀ <;> by_cases hvs : v ≤ s₀
  · simp only [hus, hvs, ↓reduceIte]
    rw [hγ₁.dist_eq _ ⟨div_nonneg hu.1 hs0.le, (div_le_one hs0).2 hus⟩ _
      ⟨div_nonneg hv.1 hs0.le, (div_le_one hs0).2 hvs⟩, hx, ← sub_div, abs_div,
      abs_of_pos hs0]; field_simp [hs0.ne']
  · rw [hcross u v hu hv hus (le_of_not_ge hvs), abs_of_nonpos (by linarith), neg_sub]
  · rw [dist_comm, hcross v u hv hu hvs (le_of_not_ge hus), abs_of_nonneg (by linarith)]
  · simp only [hus, hvs, ↓reduceIte]
    have hu1 : (u - s₀) / (1 - s₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1s0.le, (div_le_one h1s0).2 (by linarith [hu.2])⟩
    have hv1 : (v - s₀) / (1 - s₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h1s0.le, (div_le_one h1s0).2 (by linarith [hv.2])⟩
    rw [hγ₂.dist_eq _ hu1 _ hv1, hy, show (u - s₀) / (1 - s₀) - (v - s₀) / (1 - s₀) =
        (u - v) / (1 - s₀) by ring, abs_div, abs_of_pos h1s0]
    field_simp [h1s0.ne']

/-- The canonical curve `IsCATKappaSpace.coneGeodesic h x₁ x₂` is a minimizing constant-speed
geodesic segment in `Metric.MetricCone S`. -/
theorem IsCATKappaSpace.isGeodesicSegment_coneGeodesic {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) (x₁ x₂ : MetricCone S) :
    TauCeti.IsGeodesicSegment (h.coneGeodesic x₁ x₂) x₁ x₂ := by
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => exact TauCeti.isGeodesicSegment_const (MetricCone.vertex : MetricCone S)
    | ray y₂ r₂ hr₂ => exact isGeodesicSegment_coneGeodesicRay y₂ hr₂
  | ray y₁ r₁ hr₁ =>
    cases x₂ with
    | vertex => exact (isGeodesicSegment_coneGeodesicRay y₁ hr₁).reverse
    | ray y₂ r₂ hr₂ =>
      by_cases hpi : Real.pi ≤ dist y₁ y₂
      · have hdist : dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) = r₁ + r₂ := by
          rw [MetricCone.dist_ray_ray, coneAngle_def, min_eq_right hpi, Real.cos_pi]
          have hsq : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * -1 = (r₁ + r₂) ^ 2 := by ring
          rw [hsq, Real.sqrt_sq (add_pos hr₁ hr₂).le]
        set s₀ := r₁ / (r₁ + r₂)
        have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
        have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr₁ hsum, (div_lt_one hsum).2 (by linarith)⟩
        have hcat := concat_geodesicSegment_of_add hs₀
          (by rw [MetricCone.dist_ray_vertex, hdist]; dsimp only [s₀]; field_simp [hsum.ne'])
          (by rw [MetricCone.dist_vertex_ray, hdist]; dsimp only [s₀]; field_simp [hsum.ne']; ring)
          (isGeodesicSegment_coneGeodesicRay y₁ hr₁).reverse
          (isGeodesicSegment_coneGeodesicRay y₂ hr₂)
        refine hcat.congr fun u _ ↦ ?_
        dsimp only [IsCATKappaSpace.coneGeodesic]
        rw [dite_eq_left hpi]
        split_ifs with hu
        · congr 1; dsimp only [s₀]; field_simp [hsum.ne', hr₁.ne']
        · congr 1; dsimp only [s₀]; field_simp [hsum.ne', hr₂.ne']; ring
      · push Not at hpi
        by_cases hy_eq : y₁ = y₂
        · subst hy_eq
          refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
          · dsimp only [IsCATKappaSpace.coneGeodesic]
            rw [dite_eq_right hpi.not_ge, dite_eq_left rfl, sub_zero, one_mul, zero_mul,
              add_zero, coneGeodesicRay_of_pos y₁ hr₁]
          · dsimp only [IsCATKappaSpace.coneGeodesic]
            rw [dite_eq_right hpi.not_ge, dite_eq_left rfl, sub_self, zero_mul, zero_add,
              one_mul, coneGeodesicRay_of_pos y₁ hr₂]
          · dsimp only [IsCATKappaSpace.coneGeodesic]
            rw [dite_eq_right hpi.not_ge, dite_eq_left rfl,
              dite_eq_right hpi.not_ge, dite_eq_left rfl]
            have hs' : 0 ≤ (1 - s) * r₁ + s * r₂ := by nlinarith [hs.1, hs.2, hr₁, hr₂]
            have ht' : 0 ≤ (1 - t) * r₁ + t * r₂ := by nlinarith [ht.1, ht.2, hr₁, hr₂]
            rw [dist_coneGeodesicRay y₁ hs' ht', MetricCone.dist_ray_same_dir]
            have heq : ((1 - s) * r₁ + s * r₂) - ((1 - t) * r₁ + t * r₂) = (s - t) * (r₂ - r₁) :=
              by ring
            rw [heq, abs_mul, abs_sub_comm r₁ r₂]
        · set θ := dist y₁ y₂
          have hθ0 : 0 < θ := dist_pos.2 hy_eq
          have hD1 : edist y₁ y₂ < catKappaDiameter 1 := by
            rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
            exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hpi
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [IsCATKappaSpace.coneGeodesic]
            rw [dite_eq_right hpi.not_ge, dite_eq_right hy_eq]
            simp only [projIcc_left zero_le_one, conePlanarPhi_zero hr₁, zero_div,
              catKappaGeodesic_zero]
            have hR0 : conePlanarRad r₁ r₂ θ 0 = r₁ := by
              simp [conePlanarRad, conePlanarX, conePlanarY, Real.sqrt_sq hr₁.le]
            exact MetricCone.ray_inj.2 ⟨rfl, hR0⟩
          · dsimp only [IsCATKappaSpace.coneGeodesic]
            rw [dite_eq_right hpi.not_ge, dite_eq_right hy_eq]
            simp only [projIcc_right zero_le_one]
            exact MetricCone.ray_inj.2 ⟨by
                rw [show dist y₁ y₂ = θ from rfl, conePlanarPhi_one hr₂ hθ0.le hpi.le,
                  div_self hθ0.ne', catKappaGeodesic_one h hD1],
              by rw [conePlanarRad, conePlanarRad_sq_eq]; simp [Real.sqrt_sq hr₂.le]⟩
          · intro s hs t ht
            wlog hst : s ≤ t generalizing s t
            · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
            dsimp only [IsCATKappaSpace.coneGeodesic]
            rw [dite_eq_right hpi.not_ge, dite_eq_right hy_eq,
              dite_eq_right hpi.not_ge, dite_eq_right hy_eq]
            simp only [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
            rw [MetricCone.dist_ray_ray, MetricCone.dist_ray_ray, coneAngle_def y₁ y₂,
              min_eq_left hpi.le]
            set φs := conePlanarPhi r₁ r₂ θ s
            set φt := conePlanarPhi r₁ r₂ θ t
            set Rs := conePlanarRad r₁ r₂ θ s
            set Rt := conePlanarRad r₁ r₂ θ t
            have hRs := conePlanarRad_pos hr₁ hr₂ hθ0 hpi hs
            have hRt := conePlanarRad_pos hr₁ hr₂ hθ0 hpi ht
            have hφs_mem := conePlanarPhi_mem_Icc hr₁ hr₂ hθ0 hpi hs
            have hφt_mem := conePlanarPhi_mem_Icc hr₁ hr₂ hθ0 hpi ht
            have hφ_le : φs ≤ φt := by
              rcases eq_or_lt_of_le hst with rfl | hlt
              · exact le_rfl
              · exact (conePlanarPhi_strictMono hr₁ hr₂ hθ0 hpi hs ht hlt).le
            have hseg := isGeodesicSegment_catKappaGeodesic h hD1
            have hd_y : dist (catKappaGeodesic 1 h y₁ y₂ (φs / θ))
                (catKappaGeodesic 1 h y₁ y₂ (φt / θ)) = φt - φs := by
              have hm1 : φs / θ ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg hφs_mem.1 hθ0.le, (div_le_one hθ0).2 hφs_mem.2⟩
              have hm2 : φt / θ ∈ Icc (0 : ℝ) 1 :=
                ⟨div_nonneg hφt_mem.1 hθ0.le, (div_le_one hθ0).2 hφt_mem.2⟩
              rw [hseg.dist_eq _ hm1 _ hm2, ← sub_div, abs_of_nonpos
                (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hφ_le) hθ0.le)]
              rw [show dist y₁ y₂ = θ from rfl]
              field_simp [hθ0.ne']; ring
            have hca_eq : coneAngle (catKappaGeodesic 1 h y₁ y₂ (φs / θ))
                (catKappaGeodesic 1 h y₁ y₂ (φt / θ)) = φt - φs := by
              rw [coneAngle_def, hd_y, min_eq_left (by linarith [hφt_mem.2, hφs_mem.1, hpi])]
            rw [hca_eq, Real.cos_sub, cos_conePlanarPhi hRt, cos_conePlanarPhi hRs,
              sin_conePlanarPhi hr₂ hθ0.le hpi.le ht hRt,
              sin_conePlanarPhi hr₂ hθ0.le hpi.le hs hRs]
            have hR2s : Rs ^ 2 = conePlanarX r₁ r₂ θ s ^ 2 + conePlanarY r₂ θ s ^ 2 :=
              Real.sq_sqrt (by positivity)
            have hR2t : Rt ^ 2 = conePlanarX r₁ r₂ θ t ^ 2 + conePlanarY r₂ θ t ^ 2 :=
              Real.sq_sqrt (by positivity)
            have hsq_eq : Rs ^ 2 + Rt ^ 2 - 2 * Rs * Rt *
                (conePlanarX r₁ r₂ θ t / Rt * (conePlanarX r₁ r₂ θ s / Rs) +
                  conePlanarY r₂ θ t / Rt * (conePlanarY r₂ θ s / Rs)) =
                (s - t) ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) := by
              have hcancel : 2 * Rs * Rt *
                  (conePlanarX r₁ r₂ θ t / Rt * (conePlanarX r₁ r₂ θ s / Rs) +
                    conePlanarY r₂ θ t / Rt * (conePlanarY r₂ θ s / Rs)) =
                  2 * (conePlanarX r₁ r₂ θ s * conePlanarX r₁ r₂ θ t +
                    conePlanarY r₂ θ s * conePlanarY r₂ θ t) := by
                have hRs' : Rs ≠ 0 := hRs.ne'
                have hRt' : Rt ≠ 0 := hRt.ne'
                rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
                field_simp [hRs', hRt']
              rw [hcancel, hR2s, hR2t]
              dsimp only [conePlanarX, conePlanarY]
              linear_combination (s - t) ^ 2 * r₂ ^ 2 * Real.sin_sq_add_cos_sq θ
            rw [hsq_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_sub_comm s t]

/-- Every Euclidean cone over a $\mathrm{CAT}(1)$ space is a geodesic metric space. -/
theorem IsCATKappaSpace.isGeodesicSpace_metricCone {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) : TauCeti.IsGeodesicSpace (MetricCone S) where
  exists_isGeodesicSegment x₁ x₂ := ⟨h.coneGeodesic x₁ x₂, h.isGeodesicSegment_coneGeodesic x₁ x₂⟩

/-- For $\kappa > 0$, the $(\sqrt{\kappa})$-rescaled cone over a $\mathrm{CAT}(\kappa)$ space is
a geodesic metric space. -/
theorem IsCATKappaSpace.isGeodesicSpace_metricCone_rescaled {κ : ℝ} (hκ : 0 < κ) {S : Type*}
    [MetricSpace S] (h : IsCATKappaSpace κ S) :
    TauCeti.IsGeodesicSpace (MetricCone (Rescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) S)) := by
  have heq : κ / (Real.sqrt κ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hκ.le]; exact div_self hκ.ne'
  exact (heq ▸ h.rescaled (hc := Real.sqrt_pos.2 hκ)).isGeodesicSpace_metricCone

end ConeGeodesics

end Metric

end



