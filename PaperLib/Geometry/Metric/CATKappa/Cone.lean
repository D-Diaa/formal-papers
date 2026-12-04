module

public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.CATKappa
public import PaperLib.Geometry.Metric.CATSpace
public import PaperLib.Geometry.Metric.MetricCone
public import PaperLib.Geometry.RiemannianMetric.ConeTransport.Basic
public import PaperLib.Geometry.Sphere.Slerp

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Metric Cone Distance Identities, Berestovskii's Theorem, and Cone Busemann Functions

This module develops squared ray distance identities, Berestovskii's $\mathrm{CAT}(0)$ cone theorem,
positive-curvature cone rescaling, and explicit radial Busemann calculus on Euclidean metric cones
`Metric.MetricCone`:

1. **Squared ray distance identity on `Metric.MetricCone`**:
   `Metric.MetricCone.dist_ray_ray_sq_eq` expresses the squared cone distance in terms of radial
   differences and half-angle sines (building on completeness of `Metric.MetricCone` from
   `PaperLib.Geometry.RiemannianMetric.ConeTransport.Basic`).
2. **Spherical cosine concavity in $\mathrm{CAT}(1)$ spaces**:
   `Metric.le_cos_coneAngle_of_isCATKappaSpace_one` establishes
   $\cos(\tilde d(w, \gamma(t))) \ge \alpha_t \cos(\tilde d(w, x)) + \beta_t \cos(\tilde d(w, y))$
   along geodesics of length $< \pi$ in any $\mathrm{CAT}(1)$ space, where $\alpha_t, \beta_t$ are
   the `Metric.slerpCoeff₀`/`Metric.slerpCoeff₁` weights.
3. **Berestovskii's Cone Theorem**: `Metric.isGeodesicSpace_metricCone_of_isCATKappaSpace_one`,
   `Metric.isCATZeroSpace_metricCone_of_isCATKappaSpace_one`, and
   `Metric.isCATKappaSpace_zero_metricCone_of_isCATKappaSpace_one` prove that the Euclidean metric
   cone over any $\mathrm{CAT}(1)$ metric space is a complete $\mathrm{CAT}(0)$ geodesic space.
4. **Curvature-$\kappa$ cone rescaling ($\kappa > 0$)**: `Metric.coneRescaled`,
   `Metric.coneRescaled_isCATZeroSpace`, and explicit unit-sphere-style cone geodesic segments
   between `ray (toRescaled y) 1` and `ray (toRescaled z) 1` when $d(y, z) < \pi / \sqrt{\kappa}$.
5. **Cone Busemann functions**: `Metric.isIsometricRay_coneGeodesicRay`, exact formulas
   `Metric.busemannRay_coneGeodesicRay_vertex` and `Metric.busemannRay_coneGeodesicRay_ray`
   ($b_{r_o}(\mathrm{ray}(x, \lambda)) = -\lambda \cos(\mathrm{coneAngle}\, x\, o)$), and
   convexity along cone geodesics when `IsCATKappaSpace 1 X`.
6. **Witnesses**: `Metric.isCATZeroSpace_metricCone_real`, `Metric.completeSpace_metricCone_real`,
   and the sharp failure witness `Metric.not_isCATZeroSpace_metricCone_sphereSpace_four` on
   $S^1(4)$.

## Main declarations

- `Metric.MetricCone.dist_ray_ray_sq_eq`: Pythagorean decomposition of squared distance on cones.
- `Metric.le_cos_coneAngle_of_isCATKappaSpace_one`, `Metric.coneArc`,
  `Metric.isGeodesicSegment_coneArc`: spherical cosine concavity and cone geodesic construction.
- `Metric.isGeodesicSpace_metricCone_of_isCATKappaSpace_one`,
  `Metric.isCATZeroSpace_metricCone_of_isCATKappaSpace_one`,
  `Metric.isCATKappaSpace_zero_metricCone_of_isCATKappaSpace_one`: Berestovskii's cone theorem.
- `Metric.coneRescaled`, `Metric.coneRescaled_isCATZeroSpace`,
  `Metric.coneRescaled_completeSpace`, `Metric.catZeroGeodesic_coneRescaled_unit_ray`,
  `Metric.dist_vertex_catZeroGeodesic_coneRescaled_unit_half`: $\kappa > 0$ rescaled cone API.
- `Metric.isIsometricRay_coneGeodesicRay`, `Metric.busemannRay_coneGeodesicRay_vertex`,
  `Metric.busemannRay_coneGeodesicRay_ray`, `Metric.convexOn_busemannRay_coneGeodesicRay_comp`:
  radial cone Busemann functions and convexity.
- `Metric.isCATZeroSpace_metricCone_real`,
  `Metric.not_isCATZeroSpace_metricCone_sphereSpace_four`: positive and negative witnesses.

## Source correspondence

Standard Euclidean cone geometry, Berestovskii's $\mathrm{CAT}(0)$ cone theorem, positive-curvature
cone rescaling, and radial cone Busemann calculus (Bridson–Haefliger, *Metric Spaces of
Non-Positive Curvature*, Ch. I.5 and Ch. II.1–II.3).
-/

public section

open Filter Set
open scoped Topology ENNReal RealInnerProductSpace

namespace Metric

/-! ### 1. Pythagorean Ray Distance Identity on `Metric.MetricCone` -/

section RayDistance

/-- Pythagorean decomposition of squared distance between two ray points in `Metric.MetricCone`:
$d(\mathrm{ray}(y_1, r_1), \mathrm{ray}(y_2, r_2))^2 =
(r_1 - r_2)^2 + 4 r_1 r_2 \sin^2(\mathrm{coneAngle}(y_1, y_2) / 2)$. -/
theorem MetricCone.dist_ray_ray_sq_eq {Y : Type*} [PseudoMetricSpace Y] (y₁ y₂ : Y)
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    dist (MetricCone.ray y₁ r₁ h₁) (MetricCone.ray y₂ r₂ h₂) ^ 2 =
      (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin (coneAngle y₁ y₂ / 2) ^ 2 := by
  have hnonneg : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂) := by
    have hcos := mul_le_mul_of_nonneg_left (Real.cos_le_one (coneAngle y₁ y₂))
      (by positivity : 0 ≤ 2 * r₁ * r₂)
    linarith [sq_nonneg (r₁ - r₂)]
  rw [MetricCone.dist_ray_ray, Real.sq_sqrt hnonneg]
  have hcos : Real.cos (coneAngle y₁ y₂) = 1 - 2 * Real.sin (coneAngle y₁ y₂ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (coneAngle y₁ y₂ / 2)
    rw [show 2 * (coneAngle y₁ y₂ / 2) = coneAngle y₁ y₂ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (coneAngle y₁ y₂ / 2)]
  rw [hcos]
  ring

end RayDistance

/-! ### 2. Spherical Cosine Concavity in $\mathrm{CAT}(1)$ Spaces -/

section CosineConcavity

private lemma sin_nonneg_of_gt_neg_pi {α : ℝ} (hlo : -Real.pi < α)
    (hsin : 0 ≤ Real.sin α) : 0 ≤ α := by
  by_contra! hneg
  have h1 : 0 < -α := neg_pos.2 hneg
  have h2 : -α < Real.pi := by linarith
  have hpos := Real.sin_pos_of_pos_of_lt_pi h1 h2
  rw [Real.sin_neg] at hpos
  linarith

private lemma slerpCoeff_cos_add_id {d t : ℝ} (hd0 : 0 ≤ d) (hd : d < Real.pi) :
    slerpCoeff₀ d t * Real.cos (t * d) + slerpCoeff₁ d t * Real.cos ((1 - t) * d) = 1 := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · simp
  · have hsin : Real.sin d ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hd_pos hd).ne'
    rw [slerpCoeff₀_eq_sin_div hd_pos.ne', slerpCoeff₁_eq_sin_div hd_pos.ne']
    have hadd := Real.sin_add ((1 - t) * d) (t * d)
    rw [show (1 - t) * d + t * d = d by ring] at hadd
    field_simp [hsin]
    linarith [hadd]

private lemma slerpCoeff_cos_sum {d t a : ℝ} (hd0 : 0 ≤ d) (hd : d < Real.pi) :
    slerpCoeff₀ d t * Real.cos a + slerpCoeff₁ d t * Real.cos (a + d) =
      Real.cos (a + t * d) := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · simp; ring
  · have hsin : Real.sin d ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hd_pos hd).ne'
    rw [slerpCoeff₀_eq_sin_div hd_pos.ne', slerpCoeff₁_eq_sin_div hd_pos.ne']
    have hsub : Real.sin ((1 - t) * d) * Real.cos a + Real.sin (t * d) * Real.cos (a + d) =
        Real.sin d * Real.cos (a + t * d) := by
      have h1 := Real.sin_sub d (t * d)
      have h2 := Real.cos_add a d
      have h3 := Real.cos_add a (t * d)
      rw [show d - t * d = (1 - t) * d by ring] at h1
      rw [h1, h2, h3]
      ring
    field_simp [hsin]
    linarith [hsub]

private lemma edist_add_edist_lt_two_mul_diameter_one {X : Type*} [MetricSpace X] {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c < 2 * Real.pi)
    {p x y : X} (hpx : dist p x = a) (hpy : dist p y = b) (hxy : dist x y = c) :
    edist p x + edist p y + edist x y < 2 * catKappaDiameter 1 := by
  rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist, edist_dist, edist_dist,
    hpx, hpy, hxy, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add (add_nonneg ha hb) hc]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hsum

private lemma le_cos_coneAngle_of_lt_pi_subcase {X : Type*} [MetricSpace X] {w x y : X}
    {t : ℝ} (hd0 : 0 < dist x y) (hd : dist x y < Real.pi) (ht0 : 0 < t) (ht1 : t < 1)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y)
    (hperim : 2 * Real.pi ≤ dist w x + dist w y + dist x y)
    (has : coneAngle w x + t * dist x y < Real.pi) :
    slerpCoeff₀ (dist x y) t * Real.cos (coneAngle w x) +
        slerpCoeff₁ (dist x y) t * Real.cos (coneAngle w y) ≤
      Real.cos (coneAngle w (γ t)) := by
  set d := dist x y
  have hwx_lt : dist w x < Real.pi := by
    have h0 : 0 < t * d := mul_pos ht0 hd0
    have h1 : coneAngle w x < Real.pi := by linarith
    by_contra! hge
    rw [coneAngle_def, min_eq_right hge] at h1
    linarith
  have hawx : coneAngle w x = dist w x := by rw [coneAngle_def, min_eq_left hwx_lt.le]
  have hwγ_le : dist w (γ t) ≤ coneAngle w x + t * d := by
    have h1 : dist x (γ t) = t * d := hγ.dist_source_apply ⟨ht0.le, ht1.le⟩
    linarith [dist_triangle w x (γ t)]
  have hwγ_lt : dist w (γ t) < Real.pi := hwγ_le.trans_lt has
  have hawγ : coneAngle w (γ t) = dist w (γ t) := by rw [coneAngle_def, min_eq_left hwγ_lt.le]
  have hcos_γ : Real.cos (coneAngle w x + t * d) ≤ Real.cos (coneAngle w (γ t)) := by
    rw [hawγ]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨dist_nonneg, hwγ_lt.le⟩
      ⟨add_nonneg (coneAngle_nonneg w x) (mul_nonneg ht0.le hd0.le), has.le⟩
      hwγ_le
  have had_ge : Real.pi ≤ coneAngle w x + d := by
    have htri : dist w y ≤ dist w x + dist x y := dist_triangle w x y
    rw [← hawx] at htri hperim
    linarith
  have hlo : 2 * Real.pi - coneAngle w x - d ≤ coneAngle w y := by
    have h1 : 2 * Real.pi - coneAngle w x - d ≤ Real.pi := by linarith
    have h2 : 2 * Real.pi - coneAngle w x - d ≤ dist w y := by rw [hawx]; linarith
    rw [coneAngle_def]
    exact le_min h2 h1
  have hlo_nn : 0 ≤ 2 * Real.pi - coneAngle w x - d := by
    have : coneAngle w x < Real.pi := by linarith [mul_pos ht0 hd0]
    linarith
  have hcos_y : Real.cos (coneAngle w y) ≤ Real.cos (coneAngle w x + d) := by
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨hlo_nn, by linarith [coneAngle_nonneg w x, hd0]⟩
      ⟨coneAngle_nonneg w y, coneAngle_le_pi w y⟩ hlo
    have h2pi : Real.cos (2 * Real.pi - coneAngle w x - d) = Real.cos (coneAngle w x + d) := by
      rw [show 2 * Real.pi - coneAngle w x - d = 2 * Real.pi - (coneAngle w x + d) by ring,
        Real.cos_two_pi_sub]
    rwa [h2pi] at hanti
  have hs0 : 0 ≤ slerpCoeff₀ d t := slerpCoeff₀_nonneg ⟨hd0.le, hd⟩ ⟨ht0.le, ht1.le⟩
  have hs1 : 0 ≤ slerpCoeff₁ d t := slerpCoeff₁_nonneg ⟨hd0.le, hd⟩ ⟨ht0.le, ht1.le⟩
  have hcomb : slerpCoeff₀ d t * Real.cos (coneAngle w x) +
      slerpCoeff₁ d t * Real.cos (coneAngle w y) ≤
      slerpCoeff₀ d t * Real.cos (coneAngle w x) +
        slerpCoeff₁ d t * Real.cos (coneAngle w x + d) := by
    linarith [mul_le_mul_of_nonneg_left hcos_y hs1]
  rw [slerpCoeff_cos_sum hd0.le hd] at hcomb
  exact hcomb.trans hcos_γ

/-- **Spherical cosine concavity along geodesics in $\mathrm{CAT}(1)$ spaces**: for any $w \in X$,
any geodesic segment $\gamma : [0, 1] \to X$ from $x$ to $y$ with $d = d(x, y) < \pi$, and any
$t \in [0, 1]$,
$\alpha_t \cos(\mathrm{coneAngle}\, w\, x) + \beta_t \cos(\mathrm{coneAngle}\, w\, y) \le
\cos(\mathrm{coneAngle}\, w\, \gamma(t))$. -/
theorem le_cos_coneAngle_of_isCATKappaSpace_one {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace 1 X) (w : X) {x y : X} (hxy : dist x y < Real.pi)
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    slerpCoeff₀ (dist x y) t * Real.cos (coneAngle w x) +
        slerpCoeff₁ (dist x y) t * Real.cos (coneAngle w y) ≤
      Real.cos (coneAngle w (γ t)) := by
  set d := dist x y
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with hd0 | hd_pos
  · have h0d : d = 0 := hd0.symm
    have hxy_eq : x = y := dist_eq_zero.1 h0d
    have hγt : γ t = x := by
      have h1 := hγ.dist_source_apply ht
      rw [← hd0, mul_zero] at h1
      exact (dist_eq_zero.1 h1).symm
    change slerpCoeff₀ d t * Real.cos (coneAngle w x) +
        slerpCoeff₁ d t * Real.cos (coneAngle w y) ≤
      Real.cos (coneAngle w (γ t))
    rw [h0d, slerpCoeff₀_zero, slerpCoeff₁_zero, hγt, hxy_eq]
    ring_nf; exact le_rfl
  have hd_pos' : 0 < d := hd_pos
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hsinc : Real.sinc d ≠ 0 :=
      (Real.sinc_pos (by rw [abs_of_nonneg hd_pos'.le]; exact hxy)).ne'
    simp [slerpCoeff₀_eval_zero hsinc, hγ.source]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have hsinc : Real.sinc d ≠ 0 :=
      (Real.sinc_pos (by rw [abs_of_nonneg hd_pos'.le]; exact hxy)).ne'
    simp [slerpCoeff₁_eval_one hsinc, hγ.target]
  by_cases hwx : w = x
  · subst hwx
    rw [coneAngle_self, Real.cos_zero, mul_one,
      show coneAngle w (γ t) = t * d by
        rw [coneAngle_def, hγ.dist_source_apply ht, min_eq_left]
        exact (mul_le_of_le_one_left hd_pos'.le ht.2).trans hxy.le,
      show coneAngle w y = d by rw [coneAngle_def, min_eq_left hxy.le],
      slerpCoeff₀_add_slerpCoeff₁_mul_cos
        (Real.sinc_pos (by rw [abs_of_nonneg hd_pos'.le]; exact hxy)).ne' t]
  by_cases hwy : w = y
  · subst hwy
    rw [coneAngle_self, Real.cos_zero, mul_one,
      show coneAngle w (γ t) = (1 - t) * d by
        rw [coneAngle_def, dist_comm, hγ.dist_apply_target ht, min_eq_left]
        exact (mul_le_of_le_one_left hd_pos'.le (sub_le_self 1 ht.1)).trans hxy.le,
      show coneAngle w x = d by rw [coneAngle_def, dist_comm, min_eq_left hxy.le],
      slerpCoeff₀_mul_cos_add_slerpCoeff₁
        (Real.sinc_pos (by rw [abs_of_nonneg hd_pos'.le]; exact hxy)).ne' t]
  rcases lt_or_ge (dist w x + dist w y + d) (2 * Real.pi) with hperim | hperim
  · have hxw_lt : dist x w < Real.pi := by
      have htr := dist_triangle x y w
      rw [dist_comm w x, dist_comm w y] at hperim
      rw [dist_comm y w, dist_comm w y] at htr
      have hd_eq : d = dist x y := rfl
      linarith
    have hyw_lt : dist y w < Real.pi := by
      have htr := dist_triangle y x w
      rw [dist_comm w x, dist_comm w y] at hperim
      rw [dist_comm y x, dist_comm x w, dist_comm w x] at htr
      have hd_eq : d = dist x y := rfl
      linarith
    have hγw_lt : dist (γ t) w < Real.pi := by
      have h1 := dist_triangle (γ t) x w
      have h2 := dist_triangle (γ t) y w
      rw [dist_comm (γ t) x, hγ.dist_source_apply ht] at h1
      rw [hγ.dist_apply_target ht] at h2
      rw [dist_comm w x, dist_comm w y] at hperim
      linarith
    obtain ⟨σ, hσ⟩ := h.2.1 x w (by
      rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hxw_lt)
    have hxy_ne : y ≠ x := fun e ↦ hd_pos'.ne' (by change dist x y = 0; rw [e, dist_self])
    have hxw_ne : w ≠ x := hwx
    have hed : edist x y + edist x w + edist y w < 2 * catKappaDiameter 1 := by
      refine edist_add_edist_lt_two_mul_diameter_one hd_pos'.le dist_nonneg dist_nonneg ?_ rfl rfl
        rfl
      rw [dist_comm x w, dist_comm y w]
      linarith
    have hang := h.2.2 x y w γ σ hxy_ne hxw_ne hγ hσ hed t ⟨ht0, ht1.le⟩ 1 ⟨zero_lt_one, le_rfl⟩
    rw [hσ.target] at hang
    have hcos_ineq : comparisonCosK 1 x y w ≤ comparisonCosK 1 x (γ t) w := by
      have h1 := Real.strictAntiOn_cos.antitoneOn
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
        ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
      have hperim1 : dist x y + dist x w + dist y w ≤ 2 * Real.pi / Real.sqrt 1 := by
        rw [Real.sqrt_one, div_one, dist_comm x w, dist_comm y w]
        linarith
      have hperim2 : dist x (γ t) + dist x w + dist (γ t) w ≤ 2 * Real.pi / Real.sqrt 1 := by
        have htr := dist_triangle (γ t) y w
        rw [hγ.dist_apply_target ht] at htr
        rw [hγ.dist_source_apply ht, Real.sqrt_one, div_one]
        rw [dist_comm w x, dist_comm w y] at hperim
        linarith
      rw [cos_comparisonAngleK_of_pos (by rwa [Real.sqrt_one, div_one])
          (by rwa [Real.sqrt_one, div_one]) hperim1,
        cos_comparisonAngleK_of_pos (by
          rw [Real.sqrt_one, div_one, hγ.dist_source_apply ht]
          exact (mul_le_of_le_one_left hd_pos'.le ht.2).trans_lt hxy)
          (by rwa [Real.sqrt_one, div_one]) hperim2] at h1
      exact h1
    rw [comparisonCosK_def, comparisonCosK_def] at hcos_ineq
    simp only [show ¬(1 : ℝ) < 0 by norm_num, one_ne_zero, ↓reduceIte, Real.sqrt_one, one_mul,
      hγ.dist_source_apply ht] at hcos_ineq
    have hsin_d : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd_pos' hxy
    have hsin_td : 0 < Real.sin (t * d) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ht0 hd_pos') (by nlinarith)
    have hsin_xw : 0 < Real.sin (dist x w) :=
      Real.sin_pos_of_pos_of_lt_pi (dist_pos.2 (Ne.symm hwx)) hxw_lt
    rw [div_le_div_iff₀ (mul_pos hsin_d hsin_xw) (mul_pos hsin_td hsin_xw)] at hcos_ineq
    have hmul_xw : Real.sin (t * d) * (Real.cos (dist y w) - Real.cos d * Real.cos (dist x w)) ≤
        Real.sin d * (Real.cos (dist (γ t) w) - Real.cos (t * d) * Real.cos (dist x w)) := by
      have hsub := mul_le_mul_of_nonneg_right hcos_ineq (inv_pos.2 hsin_xw).le
      have hne : Real.sin (dist x w) ≠ 0 := hsin_xw.ne'
      have hl : (Real.cos (dist y w) - Real.cos d * Real.cos (dist x w)) *
          (Real.sin (t * d) * Real.sin (dist x w)) * (Real.sin (dist x w))⁻¹ =
          Real.sin (t * d) * (Real.cos (dist y w) - Real.cos d * Real.cos (dist x w)) := by
        field_simp
      have hr : (Real.cos (dist (γ t) w) - Real.cos (t * d) * Real.cos (dist x w)) *
          (Real.sin d * Real.sin (dist x w)) * (Real.sin (dist x w))⁻¹ =
          Real.sin d * (Real.cos (dist (γ t) w) - Real.cos (t * d) * Real.cos (dist x w)) := by
        field_simp
      linarith
    have hsin_diff :
        Real.sin d * Real.cos (t * d) - Real.sin (t * d) * Real.cos d = Real.sin ((1 - t) * d) := by
      have := Real.sin_sub d (t * d)
      rw [show d - t * d = (1 - t) * d by ring] at this
      linarith
    have hlin : Real.sin ((1 - t) * d) * Real.cos (dist x w) +
        Real.sin (t * d) * Real.cos (dist y w) ≤ Real.sin d * Real.cos (dist (γ t) w) := by
      calc
        Real.sin ((1 - t) * d) * Real.cos (dist x w) + Real.sin (t * d) * Real.cos (dist y w)
          = (Real.sin d * Real.cos (t * d) - Real.sin (t * d) * Real.cos d) *
              Real.cos (dist x w) + Real.sin (t * d) * Real.cos (dist y w) := by rw [hsin_diff]
        _ = Real.sin d * Real.cos (t * d) * Real.cos (dist x w) +
              Real.sin (t * d) * (Real.cos (dist y w) - Real.cos d * Real.cos (dist x w)) := by
            ring
        _ ≤ Real.sin d * Real.cos (t * d) * Real.cos (dist x w) +
              Real.sin d * (Real.cos (dist (γ t) w) - Real.cos (t * d) * Real.cos (dist x w)) := by
            linarith
        _ = Real.sin d * Real.cos (dist (γ t) w) := by ring
    have hdiv := mul_le_mul_of_nonneg_right hlin (inv_pos.2 hsin_d).le
    rw [slerpCoeff₀_eq_sin_div hd_pos'.ne', slerpCoeff₁_eq_sin_div hd_pos'.ne',
      coneAngle_def w x, dist_comm w x, min_eq_left hxw_lt.le,
      coneAngle_def w y, dist_comm w y, min_eq_left hyw_lt.le,
      coneAngle_def w (γ t), dist_comm w (γ t), min_eq_left hγw_lt.le]
    have hsin_ne : Real.sin d ≠ 0 := hsin_d.ne'
    calc
      Real.sin ((1 - t) * d) / Real.sin d * Real.cos (dist x w) +
          Real.sin (t * d) / Real.sin d * Real.cos (dist y w)
        = (Real.sin ((1 - t) * d) * Real.cos (dist x w) + Real.sin (t * d) * Real.cos (dist y w)) *
            (Real.sin d)⁻¹ := by field_simp
      _ ≤ Real.sin d * Real.cos (dist (γ t) w) * (Real.sin d)⁻¹ := hdiv
      _ = Real.cos (dist (γ t) w) := by field_simp
  · set s := t * d
    set u := (1 - t) * d
    rcases lt_or_ge (coneAngle w x + s) Real.pi with has | has
    · exact le_cos_coneAngle_of_lt_pi_subcase hd_pos' hxy ht0 ht1 hγ hperim has
    rcases lt_or_ge (coneAngle w y + u) Real.pi with hbu | hbu
    · have hperim' : 2 * Real.pi ≤ dist w y + dist w x + dist y x := by
        rw [dist_comm y x]
        linarith
      have hrev := le_cos_coneAngle_of_lt_pi_subcase (t := 1 - t) (by rwa [dist_comm])
        (by rwa [dist_comm]) (sub_pos.2 ht1) (sub_lt_self 1 ht0) hγ.reverse hperim'
        (by simpa [dist_comm y x, u] using hbu)
      simpa only [dist_comm y x, slerpCoeff₀_one_sub, slerpCoeff₁_one_sub, sub_sub_cancel,
        add_comm] using hrev
    · have hax_pi : coneAngle w x ≤ Real.pi := coneAngle_le_pi w x
      have hay_pi : coneAngle w y ≤ Real.pi := coneAngle_le_pi w y
      have hps : Real.pi - s ∈ Icc (0 : ℝ) Real.pi := by
        have : s < Real.pi := (mul_le_of_le_one_left hd_pos'.le ht.2).trans_lt hxy
        exact ⟨by linarith, by linarith [mul_nonneg ht0.le hd_pos'.le]⟩
      have hpu : Real.pi - u ∈ Icc (0 : ℝ) Real.pi := by
        have : u < Real.pi :=
          (mul_le_of_le_one_left hd_pos'.le (sub_le_self 1 ht.1)).trans_lt hxy
        exact ⟨by linarith, by linarith [mul_nonneg (sub_nonneg.2 ht.2) hd_pos'.le]⟩
      have hcos_x : Real.cos (coneAngle w x) ≤ -Real.cos s := by
        rw [← Real.cos_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn hps ⟨coneAngle_nonneg w x, hax_pi⟩
          (by linarith)
      have hcos_y : Real.cos (coneAngle w y) ≤ -Real.cos u := by
        rw [← Real.cos_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn hpu ⟨coneAngle_nonneg w y, hay_pi⟩
          (by linarith)
      have hs0 : 0 ≤ slerpCoeff₀ d t := slerpCoeff₀_nonneg ⟨hd_pos'.le, hxy⟩ ht
      have hs1 : 0 ≤ slerpCoeff₁ d t := slerpCoeff₁_nonneg ⟨hd_pos'.le, hxy⟩ ht
      have hid : slerpCoeff₀ d t * Real.cos s + slerpCoeff₁ d t * Real.cos u = 1 := by
        simpa [s, u] using slerpCoeff_cos_add_id (t := t) hd_pos'.le hxy
      calc
        slerpCoeff₀ d t * Real.cos (coneAngle w x) + slerpCoeff₁ d t * Real.cos (coneAngle w y)
          ≤ slerpCoeff₀ d t * (-Real.cos s) + slerpCoeff₁ d t * (-Real.cos u) := by
            linarith [mul_le_mul_of_nonneg_left hcos_x hs0, mul_le_mul_of_nonneg_left hcos_y hs1]
        _ = -(slerpCoeff₀ d t * Real.cos s + slerpCoeff₁ d t * Real.cos u) := by ring
        _ = -1 := by rw [hid]
        _ ≤ Real.cos (coneAngle w (γ t)) := Real.neg_one_le_cos _

end CosineConcavity

/-! ### 3. Cone Geodesic Segments and Berestovskii's Theorem -/

section Berestovskii

private noncomputable def coneArcX {r₁ r₂ d : ℝ} (t : ℝ) : ℝ :=
  (1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) * r₁ +
    (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * r₂ * Real.cos d

private noncomputable def coneArcY {r₂ d : ℝ} (t : ℝ) : ℝ :=
  (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * r₂ * Real.sin d

private lemma coneArc_radSq_eq {r₁ r₂ d : ℝ} (t : ℝ) :
    coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t ^ 2 + coneArcY (r₂ := r₂) (d := d) t ^ 2 =
      (1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) ^ 2 * r₁ ^ 2 +
        2 * (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) *
          (1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) * r₁ * r₂ * Real.cos d +
        (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ^ 2 * r₂ ^ 2 := by
  dsimp only [coneArcX, coneArcY]
  have h1 := Real.sin_sq_add_cos_sq d
  linear_combination ((projIcc (0 : ℝ) 1 zero_le_one t : ℝ) * r₂) ^ 2 * h1

private lemma coneArc_radSq_pos {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (hd0 : 0 ≤ d) (hd : d < Real.pi) (t : ℝ) :
    0 < coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t ^ 2 + coneArcY (r₂ := r₂) (d := d) t ^ 2 := by
  set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
  rcases eq_or_lt_of_le hu.1 with hu0 | hu_pos
  · have hx : coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t = r₁ := by
      dsimp only [coneArcX]; change (1 - u) * r₁ + u * r₂ * Real.cos d = r₁
      rw [← hu0]; ring
    rw [hx]; positivity
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · have hx : 0 < coneArcX (r₁ := r₁) (r₂ := r₂) (d := 0) t := by
      change 0 < (1 - u) * r₁ + u * r₂ * Real.cos 0
      rw [Real.cos_zero, mul_one]
      nlinarith [sub_nonneg.2 hu.2]
    linarith [sq_pos_of_pos hx, sq_nonneg (coneArcY (r₂ := r₂) (d := 0) t)]
  · have hy : 0 < coneArcY (r₂ := r₂) (d := d) t := by
      change 0 < u * r₂ * Real.sin d
      exact mul_pos (mul_pos hu_pos h₂) (Real.sin_pos_of_pos_of_lt_pi hd_pos hd)
    linarith [sq_pos_of_pos hy, sq_nonneg (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t)]

private noncomputable def coneArcRad (r₁ r₂ d t : ℝ) : ℝ :=
  Real.sqrt (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t ^ 2 + coneArcY (r₂ := r₂) (d := d) t ^ 2)

private lemma coneArcRad_pos {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd0 : 0 ≤ d)
    (hd : d < Real.pi) (t : ℝ) : 0 < coneArcRad r₁ r₂ d t :=
  Real.sqrt_pos.2 (coneArc_radSq_pos h₁ h₂ hd0 hd t)

private noncomputable def coneArcPhi (r₁ r₂ d t : ℝ) : ℝ :=
  Real.arccos (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t)

private noncomputable def coneArcParam (r₁ r₂ d t : ℝ) : ℝ :=
  if d = 0 then (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) else coneArcPhi r₁ r₂ d t / d

/-- Explicit planar-polar cone geodesic segment between two ray points `.ray y₁ r₁ h₁` and
`.ray y₂ r₂ h₂` with `dist y₁ y₂ < π`, lifted along a geodesic segment `η` from `y₁` to `y₂`. -/
noncomputable def coneArc {X : Type*} [PseudoMetricSpace X] (η : ℝ → X) {y₁ y₂ : X}
    (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd : dist y₁ y₂ < Real.pi) (t : ℝ) :
    MetricCone X :=
  .ray (η (coneArcParam r₁ r₂ (dist y₁ y₂) t)) (coneArcRad r₁ r₂ (dist y₁ y₂) t)
    (coneArcRad_pos h₁ h₂ dist_nonneg hd t)

private lemma coneArcX_div_rad_mem_Icc {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd0 : 0 ≤ d)
    (hd : d < Real.pi) (t : ℝ) :
    coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t ∈ Icc (-1 : ℝ) 1 := by
  have hr := coneArcRad_pos h₁ h₂ hd0 hd t
  have hsq : coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t ^ 2 ≤ coneArcRad r₁ r₂ d t ^ 2 := by
    rw [coneArcRad, Real.sq_sqrt (coneArc_radSq_pos h₁ h₂ hd0 hd t).le]
    linarith [sq_nonneg (coneArcY (r₂ := r₂) (d := d) t)]
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr, div_le_one hr]
  nlinarith [abs_nonneg (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t),
    sq_abs (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t)]

private lemma cos_coneArcPhi {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd0 : 0 ≤ d)
    (hd : d < Real.pi) (t : ℝ) :
    Real.cos (coneArcPhi r₁ r₂ d t) =
      coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t :=
  Real.cos_arccos (coneArcX_div_rad_mem_Icc h₁ h₂ hd0 hd t).1
    (coneArcX_div_rad_mem_Icc h₁ h₂ hd0 hd t).2

private lemma sin_coneArcPhi {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd0 : 0 ≤ d)
    (hd : d < Real.pi) (t : ℝ) :
    Real.sin (coneArcPhi r₁ r₂ d t) =
      coneArcY (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t := by
  have hr := coneArcRad_pos h₁ h₂ hd0 hd t
  have hy_nn : 0 ≤ coneArcY (r₂ := r₂) (d := d) t := by
    dsimp only [coneArcY]
    exact mul_nonneg (mul_nonneg (projIcc (0 : ℝ) 1 zero_le_one t).2.1 h₂.le)
      (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd.le)
  rw [coneArcPhi, Real.sin_arccos]
  have h1 : 1 - (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t) ^ 2 =
      (coneArcY (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t) ^ 2 := by
    have hsq : coneArcRad r₁ r₂ d t ^ 2 =
        coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t ^ 2 +
          coneArcY (r₂ := r₂) (d := d) t ^ 2 :=
      Real.sq_sqrt (coneArc_radSq_pos h₁ h₂ hd0 hd t).le
    field_simp [hr.ne']
    linarith
  rw [h1, Real.sqrt_sq (div_nonneg hy_nn hr.le)]

private lemma coneArcPhi_nonneg (r₁ r₂ d t : ℝ) : 0 ≤ coneArcPhi r₁ r₂ d t :=
  Real.arccos_nonneg _

private lemma coneArcPhi_le {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd0 : 0 ≤ d)
    (hd : d < Real.pi) (t : ℝ) : coneArcPhi r₁ r₂ d t ≤ d := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · have hx_nn : 0 ≤ coneArcX (r₁ := r₁) (r₂ := r₂) (d := 0) t := by
      set u : ℝ := (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
      have hu : u ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one t).2
      change 0 ≤ (1 - u) * r₁ + u * r₂ * Real.cos 0
      rw [Real.cos_zero, mul_one]
      nlinarith [hu.1, sub_nonneg.2 hu.2]
    have hrad : coneArcRad r₁ r₂ 0 t = coneArcX (r₁ := r₁) (r₂ := r₂) (d := 0) t := by
      rw [coneArcRad, show coneArcY (r₂ := r₂) (d := 0) t = 0 by simp [coneArcY],
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq hx_nn]
    rw [coneArcPhi, hrad, div_self (hrad ▸ (coneArcRad_pos h₁ h₂ le_rfl hd t).ne'),
      Real.arccos_one]
  · have hsin_diff : 0 ≤ Real.sin (d - coneArcPhi r₁ r₂ d t) := by
      rw [Real.sin_sub, cos_coneArcPhi h₁ h₂ hd0 hd t, sin_coneArcPhi h₁ h₂ hd0 hd t]
      have hr := coneArcRad_pos h₁ h₂ hd0 hd t
      have hu := (projIcc (0 : ℝ) 1 zero_le_one t).2
      have hsin_d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd.le
      rw [show Real.sin d * (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t) -
          Real.cos d * (coneArcY (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t) =
          (1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) * r₁ * Real.sin d / coneArcRad r₁ r₂ d t
          by dsimp only [coneArcX, coneArcY]; field_simp [hr.ne']; ring]
      exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hu.2) h₁.le) hsin_d) hr.le
    have hlo : -Real.pi < d - coneArcPhi r₁ r₂ d t := by
      have hle := Real.arccos_le_pi
        (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t)
      change coneArcPhi r₁ r₂ d t ≤ Real.pi at hle
      linarith
    linarith [sin_nonneg_of_gt_neg_pi hlo hsin_diff]

private lemma coneArcPhi_mono {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd0 : 0 ≤ d)
    (hd : d < Real.pi) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s ≤ t) : coneArcPhi r₁ r₂ d s ≤ coneArcPhi r₁ r₂ d t := by
  have hlo : -Real.pi < coneArcPhi r₁ r₂ d t - coneArcPhi r₁ r₂ d s := by
    linarith [coneArcPhi_nonneg r₁ r₂ d t, coneArcPhi_le h₁ h₂ hd0 hd s]
  have hsin : 0 ≤ Real.sin (coneArcPhi r₁ r₂ d t - coneArcPhi r₁ r₂ d s) := by
    rw [Real.sin_sub, sin_coneArcPhi h₁ h₂ hd0 hd t, cos_coneArcPhi h₁ h₂ hd0 hd s,
      cos_coneArcPhi h₁ h₂ hd0 hd t, sin_coneArcPhi h₁ h₂ hd0 hd s]
    have hrs := coneArcRad_pos h₁ h₂ hd0 hd s
    have hrt := coneArcRad_pos h₁ h₂ hd0 hd t
    have hnum : coneArcY (r₂ := r₂) (d := d) t * coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) s -
        coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t * coneArcY (r₂ := r₂) (d := d) s =
        (t - s) * r₁ * r₂ * Real.sin d := by
      dsimp only [coneArcX, coneArcY]
      rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
      ring
    rw [show (coneArcY (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t) *
        (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) s / coneArcRad r₁ r₂ d s) -
        (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t / coneArcRad r₁ r₂ d t) *
        (coneArcY (r₂ := r₂) (d := d) s / coneArcRad r₁ r₂ d s) =
        ((t - s) * r₁ * r₂ * Real.sin d) / (coneArcRad r₁ r₂ d t * coneArcRad r₁ r₂ d s) by
          rw [← hnum]; field_simp [hrt.ne', hrs.ne']]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hst) h₁.le) h₂.le)
      (Real.sin_nonneg_of_nonneg_of_le_pi hd0 hd.le)) (mul_pos hrt hrs).le
  linarith [sin_nonneg_of_gt_neg_pi hlo hsin]

private lemma coneArcParam_mem_Icc {r₁ r₂ d : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd0 : 0 ≤ d)
    (hd : d < Real.pi) (t : ℝ) : coneArcParam r₁ r₂ d t ∈ Icc (0 : ℝ) 1 := by
  dsimp only [coneArcParam]
  split_ifs with h
  · exact (projIcc (0 : ℝ) 1 zero_le_one t).2
  · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm h)
    exact ⟨div_nonneg (coneArcPhi_nonneg r₁ r₂ d t) hd_pos.le,
      (div_le_one hd_pos).2 (coneArcPhi_le h₁ h₂ hd0 hd t)⟩

/-- `Metric.coneArc` is a constant-speed minimizing geodesic segment between `.ray y₁ r₁ h₁` and
`.ray y₂ r₂ h₂` whenever `dist y₁ y₂ < π` and `η` is a geodesic segment from `y₁` to `y₂`. -/
theorem isGeodesicSegment_coneArc {X : Type*} [PseudoMetricSpace X] {η : ℝ → X} {y₁ y₂ : X}
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd : dist y₁ y₂ < Real.pi)
    (hη : TauCeti.IsGeodesicSegment η y₁ y₂) :
    TauCeti.IsGeodesicSegment (coneArc η r₁ r₂ h₁ h₂ hd) (.ray y₁ r₁ h₁) (.ray y₂ r₂ h₂) := by
  set d := dist y₁ y₂
  have h0 : coneArc η r₁ r₂ h₁ h₂ hd 0 = .ray y₁ r₁ h₁ := by
    have hx : coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) 0 = r₁ := by simp [coneArcX]
    have hy : coneArcY (r₂ := r₂) (d := d) 0 = 0 := by simp [coneArcY]
    have hr : coneArcRad r₁ r₂ d 0 = r₁ := by
      rw [coneArcRad, hx, hy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h₁.le]
    have hp : coneArcPhi r₁ r₂ d 0 = 0 := by
      rw [coneArcPhi, hx, hr, div_self h₁.ne', Real.arccos_one]
    have hpar : coneArcParam r₁ r₂ d 0 = 0 := by
      dsimp only [coneArcParam]; split_ifs <;> simp [hp]
    dsimp only [coneArc]
    rw [MetricCone.ray_inj]
    exact ⟨by rw [show dist y₁ y₂ = d from rfl, hpar, hη.source],
      by rw [show dist y₁ y₂ = d from rfl, hr]⟩
  have h1 : coneArc η r₁ r₂ h₁ h₂ hd 1 = .ray y₂ r₂ h₂ := by
    have hx : coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) 1 = r₂ * Real.cos d := by simp [coneArcX]
    have hy : coneArcY (r₂ := r₂) (d := d) 1 = r₂ * Real.sin d := by simp [coneArcY]
    have hr : coneArcRad r₁ r₂ d 1 = r₂ := by
      rw [coneArcRad, hx, hy, show (r₂ * Real.cos d) ^ 2 + (r₂ * Real.sin d) ^ 2 =
        r₂ ^ 2 * (Real.sin d ^ 2 + Real.cos d ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one,
        Real.sqrt_sq h₂.le]
    have hp : coneArcPhi r₁ r₂ d 1 = d := by
      rw [coneArcPhi, hx, hr, mul_div_cancel_left₀ _ h₂.ne', Real.arccos_cos dist_nonneg hd.le]
    have hpar : coneArcParam r₁ r₂ d 1 = 1 := by
      dsimp only [coneArcParam]; split_ifs with h
      · simp
      · simp [hp, div_self h]
    dsimp only [coneArc]
    rw [MetricCone.ray_inj]
    exact ⟨by rw [show dist y₁ y₂ = d from rfl, hpar, hη.target],
      by rw [show dist y₁ y₂ = d from rfl, hr]⟩
  refine ⟨h0, h1, fun s hs t ht ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  dsimp only [coneArc]
  rw [MetricCone.dist_ray_ray, MetricCone.dist_ray_ray]
  have hang : coneAngle (η (coneArcParam r₁ r₂ d s)) (η (coneArcParam r₁ r₂ d t)) =
      coneArcPhi r₁ r₂ d t - coneArcPhi r₁ r₂ d s := by
    have hsI := coneArcParam_mem_Icc h₁ h₂ dist_nonneg hd s
    have htI := coneArcParam_mem_Icc h₁ h₂ dist_nonneg hd t
    rw [coneAngle_def, hη.dist_eq _ hsI _ htI]
    rcases eq_or_lt_of_le (dist_nonneg (x := y₁) (y := y₂)) with hd0 | hd_pos
    · have h0' : d = 0 := hd0.symm
      have hps : coneArcPhi r₁ r₂ d s = 0 :=
        le_antisymm (h0' ▸ coneArcPhi_le h₁ h₂ dist_nonneg hd s) (coneArcPhi_nonneg r₁ r₂ d s)
      have hpt : coneArcPhi r₁ r₂ d t = 0 :=
        le_antisymm (h0' ▸ coneArcPhi_le h₁ h₂ dist_nonneg hd t) (coneArcPhi_nonneg r₁ r₂ d t)
      rw [← hd0, hps, hpt, mul_zero, sub_zero, min_eq_left Real.pi_nonneg]
    · have hp_le : coneArcPhi r₁ r₂ d s ≤ coneArcPhi r₁ r₂ d t :=
        coneArcPhi_mono h₁ h₂ dist_nonneg hd hs ht hst
      have hpar_sub : |coneArcParam r₁ r₂ d s - coneArcParam r₁ r₂ d t| * d =
          coneArcPhi r₁ r₂ d t - coneArcPhi r₁ r₂ d s := by
        dsimp only [coneArcParam]
        rw [ite_eq_right (fun h ↦ (hd_pos.ne' h).elim),
          ite_eq_right (fun h ↦ (hd_pos.ne' h).elim), ← sub_div, abs_div, abs_of_pos hd_pos,
          div_mul_cancel₀ _ hd_pos.ne', abs_of_nonpos (sub_nonpos.2 hp_le), neg_sub]
      rw [hpar_sub, min_eq_left]
      linarith [coneArcPhi_nonneg r₁ r₂ d s, coneArcPhi_le h₁ h₂ dist_nonneg hd t]
  have hcos : Real.cos (coneArcPhi r₁ r₂ d t - coneArcPhi r₁ r₂ d s) =
      (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t * coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) s +
        coneArcY (r₂ := r₂) (d := d) t * coneArcY (r₂ := r₂) (d := d) s) /
          (coneArcRad r₁ r₂ d s * coneArcRad r₁ r₂ d t) := by
    rw [Real.cos_sub, cos_coneArcPhi (d := d) h₁ h₂ dist_nonneg hd t,
      cos_coneArcPhi (d := d) h₁ h₂ dist_nonneg hd s,
      sin_coneArcPhi (d := d) h₁ h₂ dist_nonneg hd t,
      sin_coneArcPhi (d := d) h₁ h₂ dist_nonneg hd s]
    field_simp [(coneArcRad_pos (d := d) h₁ h₂ dist_nonneg hd s).ne',
      (coneArcRad_pos (d := d) h₁ h₂ dist_nonneg hd t).ne']
  change Real.sqrt (coneArcRad r₁ r₂ d s ^ 2 + coneArcRad r₁ r₂ d t ^ 2 -
      2 * coneArcRad r₁ r₂ d s * coneArcRad r₁ r₂ d t *
        Real.cos (coneAngle (η (coneArcParam r₁ r₂ d s)) (η (coneArcParam r₁ r₂ d t)))) =
    |s - t| * Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂))
  rw [hang, hcos]
  have hrs := (coneArcRad_pos (d := d) h₁ h₂ dist_nonneg hd s).ne'
  have hrt := (coneArcRad_pos (d := d) h₁ h₂ dist_nonneg hd t).ne'
  have hsq_s : coneArcRad r₁ r₂ d s ^ 2 =
      coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) s ^ 2 + coneArcY (r₂ := r₂) (d := d) s ^ 2 :=
    Real.sq_sqrt (coneArc_radSq_pos (d := d) h₁ h₂ dist_nonneg hd s).le
  have hsq_t : coneArcRad r₁ r₂ d t ^ 2 =
      coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t ^ 2 + coneArcY (r₂ := r₂) (d := d) t ^ 2 :=
    Real.sq_sqrt (coneArc_radSq_pos (d := d) h₁ h₂ dist_nonneg hd t).le
  have hrad_eq : coneArcRad r₁ r₂ d s ^ 2 + coneArcRad r₁ r₂ d t ^ 2 -
      2 * coneArcRad r₁ r₂ d s * coneArcRad r₁ r₂ d t *
        ((coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t * coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) s +
          coneArcY (r₂ := r₂) (d := d) t * coneArcY (r₂ := r₂) (d := d) s) /
            (coneArcRad r₁ r₂ d s * coneArcRad r₁ r₂ d t)) =
      (s - t) ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂)) := by
    have hmul : 2 * coneArcRad r₁ r₂ d s * coneArcRad r₁ r₂ d t *
        ((coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t * coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) s +
          coneArcY (r₂ := r₂) (d := d) t * coneArcY (r₂ := r₂) (d := d) s) /
            (coneArcRad r₁ r₂ d s * coneArcRad r₁ r₂ d t)) =
        2 * (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) t *
          coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) s +
          coneArcY (r₂ := r₂) (d := d) t * coneArcY (r₂ := r₂) (d := d) s) := by
      field_simp [hrs, hrt]
    rw [hmul, hsq_s, hsq_t, coneAngle_def, min_eq_left hd.le]
    dsimp only [coneArcX, coneArcY]
    rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht]
    have htrig := Real.sin_sq_add_cos_sq d
    linear_combination ((s - t) * r₂) ^ 2 * htrig
  rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private noncomputable def coneConcat {X : Type*} (y₁ y₂ : X) (r₁ r₂ t : ℝ) : MetricCone X :=
  if t * (r₁ + r₂) ≤ r₁ then coneGeodesicRay y₁ (r₁ - t * (r₁ + r₂))
  else coneGeodesicRay y₂ (t * (r₁ + r₂) - r₁)

private lemma isGeodesicSegment_coneConcat {X : Type*} [PseudoMetricSpace X] {y₁ y₂ : X}
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd : Real.pi ≤ dist y₁ y₂) :
    TauCeti.IsGeodesicSegment (coneConcat y₁ y₂ r₁ r₂) (.ray y₁ r₁ h₁) (.ray y₂ r₂ h₂) := by
  have hsum : dist (MetricCone.ray y₁ r₁ h₁) (MetricCone.ray y₂ r₂ h₂) = r₁ + r₂ :=
    dist_ray_ray_eq_add_of_pi_le_dist hd h₁ h₂
  have h0 : coneConcat y₁ y₂ r₁ r₂ 0 = .ray y₁ r₁ h₁ := by
    simp [coneConcat, h₁.le, coneGeodesicRay_of_pos y₁ h₁]
  have h1 : coneConcat y₁ y₂ r₁ r₂ 1 = .ray y₂ r₂ h₂ := by
    have hgt : ¬ (r₁ + r₂ ≤ r₁) := by linarith
    simp [coneConcat, hgt, coneGeodesicRay_of_pos y₂ h₂]
  refine ⟨h0, h1, fun s hs t ht ↦ ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  rw [hsum, abs_of_nonpos (sub_nonpos.2 hst), neg_sub]
  dsimp only [coneConcat]
  split_ifs with h1' h2' h2'
  · rw [dist_coneGeodesicRay y₁ (by linarith) (by linarith), abs_of_nonneg (by nlinarith [hst])]
    ring
  · have ha : 0 ≤ r₁ - s * (r₁ + r₂) := by linarith
    have hb : 0 < t * (r₁ + r₂) - r₁ := by linarith
    rw [coneGeodesicRay_of_pos y₂ hb]
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · rw [show r₁ - s * (r₁ + r₂) = 0 by linarith, coneGeodesicRay_zero, MetricCone.dist_vertex_ray]
      linarith
    · rw [coneGeodesicRay_of_pos y₁ ha_pos, dist_ray_ray_eq_add_of_pi_le_dist hd ha_pos hb]
      ring
  · exact False.elim (h1' (by nlinarith [hst]))
  · rw [dist_coneGeodesicRay y₂ (by linarith) (by linarith), abs_of_nonpos (by nlinarith [hst])]
    ring

private lemma coneArc_cn_midpoint {X : Type*} [MetricSpace X] (h : IsCATKappaSpace 1 X)
    {y₁ y₂ : X} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd : dist y₁ y₂ < Real.pi)
    {η : ℝ → X} (hη : TauCeti.IsGeodesicSegment η y₁ y₂) (z : MetricCone X) :
    dist z (coneArc η r₁ r₂ h₁ h₂ hd (1 / 2)) ^ 2 ≤
      (dist z (MetricCone.ray y₁ r₁ h₁) ^ 2 + dist z (MetricCone.ray y₂ r₂ h₂) ^ 2) / 2 -
        dist (MetricCone.ray y₁ r₁ h₁) (MetricCone.ray y₂ r₂ h₂) ^ 2 / 4 := by
  set d := dist y₁ y₂
  set m₀ := coneArc η r₁ r₂ h₁ h₂ hd (1 / 2)
  have hu : (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 : ℝ) : ℝ) = 1 / 2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩)
  have hρ_pos := coneArcRad_pos (d := d) h₁ h₂ dist_nonneg hd (1 / 2)
  have hρ_sq : coneArcRad r₁ r₂ d (1 / 2) ^ 2 =
      (r₁ ^ 2 + r₂ ^ 2) / 2 -
        dist (MetricCone.ray y₁ r₁ h₁) (MetricCone.ray y₂ r₂ h₂) ^ 2 / 4 := by
    rw [coneArcRad, Real.sq_sqrt (coneArc_radSq_pos (d := d) h₁ h₂ dist_nonneg hd (1 / 2)).le,
      coneArc_radSq_eq, hu, MetricCone.dist_ray_ray, Real.sq_sqrt (by
        have := mul_le_mul_of_nonneg_left (Real.cos_le_one (coneAngle y₁ y₂))
          (by positivity : 0 ≤ 2 * r₁ * r₂)
        linarith [sq_nonneg (r₁ - r₂)]),
      coneAngle_def, min_eq_left hd.le]
    ring
  cases z with
  | vertex =>
    simp only [MetricCone.dist_vertex_ray, m₀, coneArc]
    change coneArcRad r₁ r₂ d (1 / 2) ^ 2 ≤ _
    rw [hρ_sq]
  | ray w r_w hw =>
    change dist (MetricCone.ray w r_w hw) m₀ ^ 2 ≤
      (dist (MetricCone.ray w r_w hw) (MetricCone.ray y₁ r₁ h₁) ^ 2 +
        dist (MetricCone.ray w r_w hw) (MetricCone.ray y₂ r₂ h₂) ^ 2) / 2 -
        dist (MetricCone.ray y₁ r₁ h₁) (MetricCone.ray y₂ r₂ h₂) ^ 2 / 4
    have hnonneg {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) :
        0 ≤ a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
      have := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (by positivity : 0 ≤ 2 * a * b)
      linarith [sq_nonneg (a - b)]
    simp only [m₀, coneArc, MetricCone.dist_ray_ray]
    rw [Real.sq_sqrt (hnonneg hw hρ_pos), Real.sq_sqrt (hnonneg hw h₁),
      Real.sq_sqrt (hnonneg hw h₂)]
    have hkey : r₁ * Real.cos (coneAngle w y₁) + r₂ * Real.cos (coneAngle w y₂) ≤
        2 * coneArcRad r₁ r₂ d (1 / 2) *
          Real.cos (coneAngle w (η (coneArcParam r₁ r₂ d (1 / 2)))) := by
      rcases eq_or_lt_of_le (dist_nonneg (x := y₁) (y := y₂)) with hd0 | hd_pos
      · have h0' : d = 0 := hd0.symm
        have hpar : coneArcParam r₁ r₂ d (1 / 2) = 1 / 2 := by
          dsimp only [coneArcParam]; simp only [h0', ↓reduceIte]; exact hu
        have hrad : coneArcRad r₁ r₂ d (1 / 2) = (r₁ + r₂) / 2 := by
          rw [coneArcRad, coneArc_radSq_eq, hu, h0', Real.cos_zero]
          have : (1 - 1 / 2 : ℝ) ^ 2 * r₁ ^ 2 + 2 * (1 / 2) * (1 - 1 / 2) * r₁ * r₂ * 1 +
              (1 / 2 : ℝ) ^ 2 * r₂ ^ 2 = ((r₁ + r₂) / 2) ^ 2 := by ring
          rw [this, Real.sqrt_sq (by linarith)]
        have hy₁₂ : y₁ = y₂ := dist_eq_zero.1 hd0.symm
        have hηhalf : η (1 / 2) = y₁ := by
          have h := hη.dist_source_apply (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
          rw [← hd0, mul_zero] at h
          exact (dist_eq_zero.1 h).symm
        change _ ≤ 2 * coneArcRad r₁ r₂ d (1 / 2) *
          Real.cos (coneAngle w (η (coneArcParam r₁ r₂ d (1 / 2))))
        rw [hpar, hrad, hηhalf, hy₁₂]
        ring_nf; exact le_rfl
      · have hcos_ineq := le_cos_coneAngle_of_isCATKappaSpace_one h w hd hη
          (coneArcParam_mem_Icc (d := d) h₁ h₂ dist_nonneg hd (1 / 2))
        have hd_eq : dist y₁ y₂ = d := rfl
        rw [hd_eq] at hcos_ineq
        have hsin_d : Real.sin d ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (hd_eq ▸ hd_pos) hd).ne'
        have hd_pos' : d ≠ 0 := (hd_eq ▸ hd_pos).ne'
        have hpar : coneArcParam r₁ r₂ d (1 / 2) = coneArcPhi r₁ r₂ d (1 / 2) / d := by
          dsimp only [coneArcParam]; rw [ite_eq_right (fun e ↦ (hd_pos' e).elim)]
        have hc0 : coneArcRad r₁ r₂ d (1 / 2) *
            slerpCoeff₀ d (coneArcParam r₁ r₂ d (1 / 2)) = r₁ / 2 := by
          rw [hpar, slerpCoeff₀_eq_sin_div hd_pos',
            show (1 - coneArcPhi r₁ r₂ d (1 / 2) / d) * d = d - coneArcPhi r₁ r₂ d (1 / 2) by
              field_simp [hd_pos'],
            Real.sin_sub, cos_coneArcPhi (d := d) h₁ h₂ dist_nonneg hd (1 / 2),
            sin_coneArcPhi (d := d) h₁ h₂ dist_nonneg hd (1 / 2)]
          have hnum : Real.sin d * coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) (1 / 2) -
              Real.cos d * coneArcY (r₂ := r₂) (d := d) (1 / 2) = (r₁ / 2) * Real.sin d := by
            dsimp only [coneArcX, coneArcY]; rw [hu]; ring
          have hr_ne : coneArcRad r₁ r₂ d (1 / 2) ≠ 0 := hρ_pos.ne'
          rw [show Real.sin d * (coneArcX (r₁ := r₁) (r₂ := r₂) (d := d) (1 / 2) /
                coneArcRad r₁ r₂ d (1 / 2)) -
              Real.cos d * (coneArcY (r₂ := r₂) (d := d) (1 / 2) /
                coneArcRad r₁ r₂ d (1 / 2)) =
              ((r₁ / 2) * Real.sin d) / coneArcRad r₁ r₂ d (1 / 2) by
                rw [← hnum]; field_simp [hr_ne]]
          field_simp [hr_ne, hsin_d]
        have hc1 : coneArcRad r₁ r₂ d (1 / 2) *
            slerpCoeff₁ d (coneArcParam r₁ r₂ d (1 / 2)) = r₂ / 2 := by
          rw [hpar, slerpCoeff₁_eq_sin_div hd_pos',
            div_mul_cancel₀ _ hd_pos', sin_coneArcPhi (d := d) h₁ h₂ dist_nonneg hd (1 / 2)]
          dsimp only [coneArcY]; rw [hu]
          have hr_ne : coneArcRad r₁ r₂ d (1 / 2) ≠ 0 := hρ_pos.ne'
          field_simp [hr_ne, hsin_d]
        have hmul := mul_le_mul_of_nonneg_left hcos_ineq (mul_pos two_pos hρ_pos).le
        linear_combination hmul - 2 * Real.cos (coneAngle w y₁) * hc0 -
          2 * Real.cos (coneAngle w y₂) * hc1
    have hrw := mul_le_mul_of_nonneg_left hkey hw.le
    have hca : coneAngle y₁ y₂ = d := by rw [coneAngle_def, min_eq_left hd.le]
    have hd_eq : dist y₁ y₂ = d := rfl
    have hsq_rad := Real.sq_sqrt (hnonneg h₁ h₂ (θ := coneAngle y₁ y₂))
    rw [hca] at hsq_rad; rw [MetricCone.dist_ray_ray, hca, hsq_rad] at hρ_sq
    rw [hd_eq, hca, hsq_rad]; linarith [hrw, hρ_sq]

private lemma cos_add_cos_nonpos_of_pi_le_dist {X : Type*} [PseudoMetricSpace X]
    {y₁ y₂ : X} (hd : Real.pi ≤ dist y₁ y₂) (w : X) :
    Real.cos (coneAngle w y₁) + Real.cos (coneAngle w y₂) ≤ 0 := by
  have htri := coneAngle_triangle y₁ w y₂
  rw [(coneAngle_eq_pi_iff y₁ y₂).2 hd, coneAngle_comm y₁ w] at htri
  have h1 : Real.pi - coneAngle w y₂ ≤ coneAngle w y₁ := by linarith
  have hmem1 : Real.pi - coneAngle w y₂ ∈ Icc (0 : ℝ) Real.pi :=
    ⟨sub_nonneg.2 (coneAngle_le_pi w y₂), sub_le_self _ (coneAngle_nonneg w y₂)⟩
  have hcos := Real.strictAntiOn_cos.antitoneOn hmem1 (coneAngle_mem_Icc w y₁) h1
  rw [Real.cos_pi_sub] at hcos
  linarith

private lemma coneConcat_cn_midpoint {X : Type*} [PseudoMetricSpace X]
    {y₁ y₂ : X} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (hd : Real.pi ≤ dist y₁ y₂)
    (z : MetricCone X) :
    dist z (coneConcat y₁ y₂ r₁ r₂ (1 / 2)) ^ 2 ≤
      (dist z (MetricCone.ray y₁ r₁ h₁) ^ 2 + dist z (MetricCone.ray y₂ r₂ h₂) ^ 2) / 2 -
        dist (MetricCone.ray y₁ r₁ h₁) (MetricCone.ray y₂ r₂ h₂) ^ 2 / 4 := by
  rw [dist_ray_ray_eq_add_of_pi_le_dist hd h₁ h₂]
  have hhalf : (1 / 2 : ℝ) * (r₁ + r₂) = (r₁ + r₂) / 2 := by ring
  dsimp only [coneConcat]; rw [hhalf]
  have hnonneg {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) :
      0 ≤ a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (by positivity : 0 ≤ 2 * a * b)
    linarith [sq_nonneg (a - b)]
  rcases lt_trichotomy r₂ r₁ with hr21 | hr12eq | hr12
  · have hle : (r₁ + r₂) / 2 ≤ r₁ := by linarith
    have hpos : 0 < r₁ - (r₁ + r₂) / 2 := by linarith
    simp only [hle, ↓reduceIte]; rw [coneGeodesicRay_of_pos y₁ hpos]
    cases z with
    | vertex =>
      simp only [MetricCone.dist_vertex_ray]
      linarith [show (r₁ - (r₁ + r₂) / 2) ^ 2 = (r₁ ^ 2 + r₂ ^ 2) / 2 - (r₁ + r₂) ^ 2 / 4 by ring]
    | ray w r_w hw =>
      simp only [MetricCone.dist_ray_ray, Real.sq_sqrt (hnonneg hw hpos),
        Real.sq_sqrt (hnonneg hw h₁), Real.sq_sqrt (hnonneg hw h₂)]
      have hcc := cos_add_cos_nonpos_of_pi_le_dist hd w
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcc h₂.le) hw.le
      nlinarith
  · subst hr12eq
    have hle : (r₂ + r₂) / 2 ≤ r₂ := by linarith
    simp only [hle, ↓reduceIte]
    rw [show r₂ - (r₂ + r₂) / 2 = 0 by ring, coneGeodesicRay_zero]
    cases z with
    | vertex =>
      simp only [dist_self, MetricCone.dist_vertex_ray]
      linarith [show (r₂ ^ 2 + r₂ ^ 2) / 2 - (r₂ + r₂) ^ 2 / 4 = 0 by ring]
    | ray w r_w hw =>
      simp only [MetricCone.dist_ray_vertex, MetricCone.dist_ray_ray, Real.sq_sqrt (hnonneg hw h₁)]
      have hcc := cos_add_cos_nonpos_of_pi_le_dist hd w
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcc h₁.le) hw.le
      nlinarith
  · have hnot : ¬ ((r₁ + r₂) / 2 ≤ r₁) := by linarith
    have hpos : 0 < (r₁ + r₂) / 2 - r₁ := by linarith
    rw [ite_eq_right (fun h ↦ (hnot h).elim), coneGeodesicRay_of_pos y₂ hpos]
    cases z with
    | vertex =>
      simp only [MetricCone.dist_vertex_ray]
      linarith [show ((r₁ + r₂) / 2 - r₁) ^ 2 = (r₁ ^ 2 + r₂ ^ 2) / 2 - (r₁ + r₂) ^ 2 / 4 by ring]
    | ray w r_w hw =>
      simp only [MetricCone.dist_ray_ray, Real.sq_sqrt (hnonneg hw hpos),
        Real.sq_sqrt (hnonneg hw h₁), Real.sq_sqrt (hnonneg hw h₂)]
      have hcc := cos_add_cos_nonpos_of_pi_le_dist hd w
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcc h₁.le) hw.le
      nlinarith

private lemma exists_cone_midpoint_cn {X : Type*} [MetricSpace X] (h : IsCATKappaSpace 1 X)
    (p q : MetricCone X) :
    ∃ γ : ℝ → MetricCone X, TauCeti.IsGeodesicSegment γ p q ∧
      ∀ z : MetricCone X, dist z (γ (1 / 2)) ^ 2 ≤
        (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  have hnn {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) :
      0 ≤ a ^ 2 + b ^ 2 - 2 * a * b * Real.cos θ := by
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (by positivity : 0 ≤ 2 * a * b)
    linarith [sq_nonneg (a - b)]
  cases p with
  | vertex =>
    cases q with
    | vertex =>
      exact ⟨fun _ ↦ .vertex, TauCeti.isGeodesicSegment_const MetricCone.vertex, fun z ↦ by simp⟩
    | ray y r hr =>
      refine ⟨fun t ↦ coneGeodesicRay y (t * r), isGeodesicSegment_coneGeodesicRay y hr, fun z ↦ ?_⟩
      have hmid : coneGeodesicRay y (1 / 2 * r) = .ray y (r / 2) (half_pos hr) := by
        rw [show (1 / 2 : ℝ) * r = r / 2 by ring, coneGeodesicRay_of_pos y (half_pos hr)]
      dsimp only; rw [hmid]
      cases z with
      | vertex => simp; ring_nf; exact le_rfl
      | ray w r_w hw =>
        simp only [MetricCone.dist_ray_vertex, MetricCone.dist_vertex_ray, MetricCone.dist_ray_ray,
          Real.sq_sqrt (hnn hw (half_pos hr)), Real.sq_sqrt (hnn hw hr)]
        ring_nf; exact le_rfl
  | ray y₁ r₁ h₁ =>
    cases q with
    | vertex =>
      refine ⟨fun t ↦ coneGeodesicRay y₁ ((1 - t) * r₁),
        (isGeodesicSegment_coneGeodesicRay y₁ h₁).reverse, fun z ↦ ?_⟩
      have hmid : coneGeodesicRay y₁ ((1 - 1 / 2) * r₁) = .ray y₁ (r₁ / 2) (half_pos h₁) := by
        rw [show (1 - 1 / 2 : ℝ) * r₁ = r₁ / 2 by ring, coneGeodesicRay_of_pos y₁ (half_pos h₁)]
      dsimp only; rw [hmid]
      cases z with
      | vertex => simp; ring_nf; exact le_rfl
      | ray w r_w hw =>
        simp only [MetricCone.dist_ray_vertex, MetricCone.dist_ray_ray,
          Real.sq_sqrt (hnn hw (half_pos h₁)), Real.sq_sqrt (hnn hw h₁)]
        ring_nf; exact le_rfl
    | ray y₂ r₂ h₂ =>
      rcases lt_or_ge (dist y₁ y₂) Real.pi with hd | hd
      · obtain ⟨η, hη⟩ := h.2.1 y₁ y₂ (by
          rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
          exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hd)
        exact ⟨coneArc η r₁ r₂ h₁ h₂ hd, isGeodesicSegment_coneArc h₁ h₂ hd hη,
          coneArc_cn_midpoint h h₁ h₂ hd hη⟩
      · exact ⟨coneConcat y₁ y₂ r₁ r₂, isGeodesicSegment_coneConcat h₁ h₂ hd,
          coneConcat_cn_midpoint h₁ h₂ hd⟩

/-- Every metric cone over a $\mathrm{CAT}(1)$ metric space is a geodesic metric space. -/
theorem isGeodesicSpace_metricCone_of_isCATKappaSpace_one {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace 1 X) : TauCeti.IsGeodesicSpace (MetricCone X) where
  exists_isGeodesicSegment p q :=
    let ⟨γ, hγ, _⟩ := exists_cone_midpoint_cn h p q
    ⟨γ, hγ⟩

/-- **Berestovskii's Cone Theorem**: the Euclidean metric cone over any $\mathrm{CAT}(1)$ metric
space is a $\mathrm{CAT}(0)$ space. -/
theorem isCATZeroSpace_metricCone_of_isCATKappaSpace_one {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace 1 X) : TauCeti.IsCATZeroSpace (MetricCone X) where
  toIsGeodesicSpace := isGeodesicSpace_metricCone_of_isCATKappaSpace_one h
  dist_sq_le_of_dist_eq_half {p q m} hx hy z := by
    obtain ⟨γ, hγ, hcn⟩ := exists_cone_midpoint_cn h p q
    have hm_dist : dist m (γ (1 / 2)) ^ 2 ≤ 0 := by
      have h1 := hcn m; rw [dist_comm m p, hx, hy] at h1; linarith
    have hm_eq : m = γ (1 / 2) := dist_eq_zero.1
      (by nlinarith [dist_nonneg (x := m) (y := γ (1 / 2))])
    rw [hm_eq]; exact hcn z

/-- Consequently, the metric cone over any $\mathrm{CAT}(1)$ metric space is a $\mathrm{CAT}(0)$
space in the sense of `Metric.IsCATKappaSpace 0`. -/
theorem isCATKappaSpace_zero_metricCone_of_isCATKappaSpace_one {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace 1 X) : IsCATKappaSpace 0 (MetricCone X) :=
  have _ : CompleteSpace X := h.1
  isCATKappaSpace_zero_iff.2 ⟨inferInstance, isCATZeroSpace_metricCone_of_isCATKappaSpace_one h⟩

end Berestovskii

/-! ### 4. Rescaled Cone Convenience for $\kappa > 0$ -/

section RescaledCone

/-- The Euclidean metric cone over the $\sqrt{\kappa}$-rescaled space `Metric.Rescaled (√κ) _ X`
for $\kappa > 0$. -/
abbrev coneRescaled (κ : ℝ) (hκ : 0 < κ) (X : Type*) :=
  MetricCone (Rescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) X)

private lemma isCATKappaSpace_one_rescaled_of_pos {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) :
    IsCATKappaSpace 1 (Rescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) X) := by
  have hr : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have _ : CompleteSpace X := h.1
  refine ⟨inferInstance, fun x y hxy ↦ ?_, fun p x y γ σ hx hy hγ hσ hperim s hs t ht ↦ ?_⟩
  · have hxy' : edist (Rescaled.ofRescaled x) (Rescaled.ofRescaled y) < catKappaDiameter κ := by
      rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist, Rescaled.dist_eq]
        at hxy
      rw [catKappaDiameter_of_pos hκ, edist_dist]
      have hlt : Real.sqrt κ * dist (Rescaled.ofRescaled x) (Rescaled.ofRescaled y) < Real.pi :=
        (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).1 hxy
      exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos hr)).2
        ((lt_div_iff₀ hr).2 (by linarith))
    obtain ⟨η, hη⟩ := h.2.1 (Rescaled.ofRescaled x) (Rescaled.ofRescaled y) hxy'
    exact ⟨Rescaled.toRescaled _ hr ∘ η, Rescaled.isGeodesicSegment_iff.2 hη⟩
  · have hperim' : edist (Rescaled.ofRescaled p) (Rescaled.ofRescaled x) +
        edist (Rescaled.ofRescaled p) (Rescaled.ofRescaled y) +
        edist (Rescaled.ofRescaled x) (Rescaled.ofRescaled y) < 2 * catKappaDiameter κ := by
      rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist, edist_dist,
        edist_dist, Rescaled.dist_eq, Rescaled.dist_eq, Rescaled.dist_eq,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add (mul_nonneg hr.le dist_nonneg) (mul_nonneg hr.le dist_nonneg),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hr.le dist_nonneg)
          (mul_nonneg hr.le dist_nonneg)) (mul_nonneg hr.le dist_nonneg)] at hperim
      have hlt : Real.sqrt κ * (dist (Rescaled.ofRescaled p) (Rescaled.ofRescaled x) +
          dist (Rescaled.ofRescaled p) (Rescaled.ofRescaled y) +
          dist (Rescaled.ofRescaled x) (Rescaled.ofRescaled y)) < 2 * Real.pi := by
        linarith [(ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hperim]
      rw [catKappaDiameter_of_pos hκ, edist_dist, edist_dist, edist_dist,
        ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      rw [← mul_div_assoc, lt_div_iff₀ hr]; linarith
    have hang := h.2.2 (Rescaled.ofRescaled p) (Rescaled.ofRescaled x) (Rescaled.ofRescaled y)
      (Rescaled.ofRescaled ∘ γ) (Rescaled.ofRescaled ∘ σ)
      (fun e ↦ hx (Rescaled.ext e)) (fun e ↦ hy (Rescaled.ext e))
      (Rescaled.isGeodesicSegment_iff.1 hγ) (Rescaled.isGeodesicSegment_iff.1 hσ)
      hperim' s hs t ht
    have hck : Real.sqrt κ ^ 2 * 1 = κ := by rw [Real.sq_sqrt hκ.le, mul_one]
    have hang1 := comparisonAngleK_of_dist_eq_mul (f := Rescaled.toRescaled (Real.sqrt κ) hr) hr
      (fun u v ↦ by simp [Rescaled.dist_eq]) 1
      (Rescaled.ofRescaled p) (Rescaled.ofRescaled (γ s)) (Rescaled.ofRescaled (σ t))
    have hang2 := comparisonAngleK_of_dist_eq_mul (f := Rescaled.toRescaled (Real.sqrt κ) hr) hr
      (fun u v ↦ by simp [Rescaled.dist_eq]) 1
      (Rescaled.ofRescaled p) (Rescaled.ofRescaled x) (Rescaled.ofRescaled y)
    rw [hck, Rescaled.toRescaled_ofRescaled, Rescaled.toRescaled_ofRescaled,
      Rescaled.toRescaled_ofRescaled] at hang1 hang2
    dsimp only [Function.comp_apply] at hang
    rw [← hang1, ← hang2] at hang
    exact hang

/-- For $\kappa > 0$, `Metric.coneRescaled κ hκ X` is a complete metric space whenever `X` is
complete. -/
theorem coneRescaled_completeSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    [CompleteSpace X] : CompleteSpace (coneRescaled κ hκ X) :=
  inferInstance

/-- For $\kappa > 0$, `Metric.coneRescaled κ hκ X` is a $\mathrm{CAT}(0)$ space whenever `X` is a
$\mathrm{CAT}(\kappa)$ space. -/
theorem coneRescaled_isCATZeroSpace {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) : TauCeti.IsCATZeroSpace (coneRescaled κ hκ X) :=
  isCATZeroSpace_metricCone_of_isCATKappaSpace_one (isCATKappaSpace_one_rescaled_of_pos hκ h)

/-- Helper lemma: rescaling by $\sqrt{\kappa}$ maps distances $< \pi / \sqrt{\kappa}$ to
distances $< \pi$. -/
theorem dist_toRescaled_lt_pi {κ : ℝ} (hκ : 0 < κ) {X : Type*} [PseudoMetricSpace X]
    {y z : X} (hyz : dist y z < Real.pi / Real.sqrt κ) :
    dist (Rescaled.toRescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) y)
      (Rescaled.toRescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) z) < Real.pi := by
  rw [Rescaled.dist_eq, Rescaled.ofRescaled_toRescaled, Rescaled.ofRescaled_toRescaled, mul_comm]
  exact (lt_div_iff₀ (Real.sqrt_pos.2 hκ)).1 hyz

/-- Distance formula between two unit-radius points in `Metric.coneRescaled κ hκ X` when
$d(y, z) \le \pi / \sqrt{\kappa}$. -/
theorem dist_coneRescaled_unit_ray {κ : ℝ} (hκ : 0 < κ) {X : Type*} [PseudoMetricSpace X]
    {y z : X} (hyz : dist y z ≤ Real.pi / Real.sqrt κ) :
    dist (.ray (Rescaled.toRescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) y) 1 one_pos :
        coneRescaled κ hκ X)
      (.ray (Rescaled.toRescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) z) 1 one_pos) =
        2 * Real.sin (Real.sqrt κ * dist y z / 2) := by
  have hr : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  have hpi : Real.sqrt κ * dist y z ≤ Real.pi := by rwa [mul_comm, ← le_div_iff₀ hr]
  have hang : coneAngle (Rescaled.toRescaled (Real.sqrt κ) hr y)
      (Rescaled.toRescaled (Real.sqrt κ) hr z) = Real.sqrt κ * dist y z := by
    rw [coneAngle_def, Rescaled.dist_eq, Rescaled.ofRescaled_toRescaled,
      Rescaled.ofRescaled_toRescaled, min_eq_left hpi]
  rw [MetricCone.dist_ray_ray, hang]
  have hcos : 1 ^ 2 + 1 ^ 2 - 2 * 1 * 1 * Real.cos (Real.sqrt κ * dist y z) =
      (2 * Real.sin (Real.sqrt κ * dist y z / 2)) ^ 2 := by
    have h2 := Real.cos_two_mul' (Real.sqrt κ * dist y z / 2)
    rw [show 2 * (Real.sqrt κ * dist y z / 2) = Real.sqrt κ * dist y z by ring] at h2
    rw [h2]; linarith [Real.sin_sq_add_cos_sq (Real.sqrt κ * dist y z / 2)]
  have hsn : 0 ≤ Real.sin (Real.sqrt κ * dist y z / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  rw [hcos, Real.sqrt_sq (by positivity)]

/-- Explicit geodesic formula in `Metric.coneRescaled κ hκ X` between two unit-radius ray points
at base distance $d(y, z) < \pi / \sqrt{\kappa}$, along any geodesic segment $\eta$ from $y$ to
$z$. -/
theorem catZeroGeodesic_coneRescaled_unit_ray {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {y z : X} (hyz : dist y z < Real.pi / Real.sqrt κ)
    {η : ℝ → X} (hη : TauCeti.IsGeodesicSegment η y z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let _ : TauCeti.IsCATZeroSpace (coneRescaled κ hκ X) := coneRescaled_isCATZeroSpace hκ h
    let hr := Real.sqrt_pos.2 hκ
    TauCeti.catZeroGeodesic
        (.ray (Rescaled.toRescaled (Real.sqrt κ) hr y) 1 one_pos : coneRescaled κ hκ X)
        (.ray (Rescaled.toRescaled (Real.sqrt κ) hr z) 1 one_pos) t =
      coneArc (Rescaled.toRescaled (Real.sqrt κ) hr ∘ η) 1 1 one_pos one_pos
        (dist_toRescaled_lt_pi hκ hyz) t := by
  let _ : TauCeti.IsCATZeroSpace (coneRescaled κ hκ X) := coneRescaled_isCATZeroSpace hκ h
  have hr := Real.sqrt_pos.2 hκ
  have hseg : TauCeti.IsGeodesicSegment
      (coneArc (Rescaled.toRescaled (Real.sqrt κ) hr ∘ η) 1 1 one_pos one_pos
        (dist_toRescaled_lt_pi hκ hyz))
      (.ray (Rescaled.toRescaled (Real.sqrt κ) hr y) 1 one_pos)
      (.ray (Rescaled.toRescaled (Real.sqrt κ) hr z) 1 one_pos) :=
    isGeodesicSegment_coneArc one_pos one_pos _ (Rescaled.isGeodesicSegment_iff.2 hη)
  exact (hseg.eq_catZeroGeodesic ht).symm

/-- Distance from the vertex to the midpoint of two unit-radius ray points in
`Metric.coneRescaled κ hκ X` when $d(y, z) < \pi / \sqrt{\kappa}$ equals
$\cos(\sqrt{\kappa}\, d(y, z) / 2)$. -/
theorem dist_vertex_catZeroGeodesic_coneRescaled_unit_half {κ : ℝ} (hκ : 0 < κ) {X : Type*}
    [MetricSpace X] (h : IsCATKappaSpace κ X) {y z : X} (hyz : dist y z < Real.pi / Real.sqrt κ) :
    let _ : TauCeti.IsCATZeroSpace (coneRescaled κ hκ X) := coneRescaled_isCATZeroSpace hκ h
    let hr := Real.sqrt_pos.2 hκ
    dist (.vertex : coneRescaled κ hκ X)
        (TauCeti.catZeroGeodesic
          (.ray (Rescaled.toRescaled (Real.sqrt κ) hr y) 1 one_pos)
          (.ray (Rescaled.toRescaled (Real.sqrt κ) hr z) 1 one_pos) (1 / 2)) =
      Real.cos (Real.sqrt κ * dist y z / 2) := by
  let _ : TauCeti.IsCATZeroSpace (coneRescaled κ hκ X) := coneRescaled_isCATZeroSpace hκ h
  have hr := Real.sqrt_pos.2 hκ
  have hpi : Real.sqrt κ * dist y z < Real.pi := by rwa [mul_comm, ← lt_div_iff₀ hr]
  obtain ⟨η, hη⟩ := h.2.1 y z (by
    rw [catKappaDiameter_of_pos hκ, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos hr)).2 hyz)
  dsimp only
  rw [catZeroGeodesic_coneRescaled_unit_ray hκ h hyz hη ⟨by norm_num, by norm_num⟩,
    coneArc, MetricCone.dist_vertex_ray]
  dsimp only [coneArcRad]
  have hu : (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 : ℝ) : ℝ) = 1 / 2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩)
  rw [coneArc_radSq_eq, hu, Rescaled.dist_eq, Rescaled.ofRescaled_toRescaled,
    Rescaled.ofRescaled_toRescaled]
  have hid : (1 - 1 / 2 : ℝ) ^ 2 * 1 ^ 2 +
      2 * (1 / 2) * (1 - 1 / 2) * 1 * 1 * Real.cos (Real.sqrt κ * dist y z) +
      (1 / 2 : ℝ) ^ 2 * 1 ^ 2 = Real.cos (Real.sqrt κ * dist y z / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.sqrt κ * dist y z / 2)
    rw [show 2 * (Real.sqrt κ * dist y z / 2) = Real.sqrt κ * dist y z by ring] at h2; linarith
  have hcos_nn : 0 ≤ Real.cos (Real.sqrt κ * dist y z / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, mul_nonneg hr.le (dist_nonneg (x := y) (y := z))], by linarith⟩
  rw [hid, Real.sqrt_sq hcos_nn]

end RescaledCone

/-! ### 5. Busemann Functions on Metric Cones -/

section ConeBusemann

/-- Every radial ray `Metric.coneGeodesicRay o` in `Metric.MetricCone X` is an isometric ray. -/
theorem isIsometricRay_coneGeodesicRay {X : Type*} [PseudoMetricSpace X] (o : X) :
    IsIsometricRay (coneGeodesicRay o) :=
  isIsometricRay_iff.2 fun _ hs _ ht ↦ dist_coneGeodesicRay o hs ht

/-- The Busemann function of `Metric.coneGeodesicRay o` vanishes at `MetricCone.vertex`. -/
@[simp]
theorem busemannRay_coneGeodesicRay_vertex {X : Type*} [PseudoMetricSpace X] (o : X) :
    busemannRay (coneGeodesicRay o) (.vertex : MetricCone X) = 0 := by
  simpa only [coneGeodesicRay_zero] using busemannRay_apply_zero (isIsometricRay_coneGeodesicRay o)

/-- Exact formula for the radial cone Busemann function at any ray point:
$b_{r_o}(\mathrm{ray}(x, \lambda)) = -\lambda \cos(\mathrm{coneAngle}\, x\, o)$. -/
theorem busemannRay_coneGeodesicRay_ray {X : Type*} [PseudoMetricSpace X] (o x : X)
    {lam : ℝ} (hlam : 0 < lam) :
    busemannRay (coneGeodesicRay o) (.ray x lam hlam) = -lam * Real.cos (coneAngle x o) := by
  have hbus := tendsto_dist_sub_busemannRay (isIsometricRay_coneGeodesicRay o) (.ray x lam hlam)
  set c := Real.cos (coneAngle x o)
  have hev : (fun t : ℝ ↦ dist (.ray x lam hlam) (coneGeodesicRay o t) - t) =ᶠ[atTop]
      fun t : ℝ ↦ (lam ^ 2 / t - 2 * lam * c) /
        (Real.sqrt ((lam / t) ^ 2 + 1 - 2 * (lam / t) * c) + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [coneGeodesicRay_of_pos o ht, MetricCone.dist_ray_ray]
    set S := Real.sqrt (lam ^ 2 + t ^ 2 - 2 * lam * t * c)
    have hrad_nn : 0 ≤ lam ^ 2 + t ^ 2 - 2 * lam * t * c := by
      have := mul_le_mul_of_nonneg_left (Real.cos_le_one (coneAngle x o))
        (by positivity : 0 ≤ 2 * lam * t)
      linarith [sq_nonneg (lam - t)]
    have hS_sq : S ^ 2 = lam ^ 2 + t ^ 2 - 2 * lam * t * c := Real.sq_sqrt hrad_nn
    have hSt_pos : 0 < S + t := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ht
    have hS_div : S / t = Real.sqrt ((lam / t) ^ 2 + 1 - 2 * (lam / t) * c) := by
      calc
        S / t = S / Real.sqrt (t ^ 2) := by rw [Real.sqrt_sq ht.le]
        _ = Real.sqrt ((lam ^ 2 + t ^ 2 - 2 * lam * t * c) / t ^ 2) := by
            rw [← Real.sqrt_div hrad_nn]
        _ = Real.sqrt ((lam / t) ^ 2 + 1 - 2 * (lam / t) * c) := by
            congr 1; field_simp [ht.ne']
    calc
      S - t = (S ^ 2 - t ^ 2) / (S + t) := by field_simp [hSt_pos.ne']; ring
      _ = (lam ^ 2 - 2 * lam * t * c) / (S + t) := by rw [hS_sq]; ring_nf
      _ = ((lam ^ 2 - 2 * lam * t * c) / t) / ((S + t) / t) := by
          field_simp [ht.ne', hSt_pos.ne']
      _ = (lam ^ 2 / t - 2 * lam * c) /
          (Real.sqrt ((lam / t) ^ 2 + 1 - 2 * (lam / t) * c) + 1) := by
          rw [add_div, div_self ht.ne', hS_div, sub_div]; congr 1; field_simp [ht.ne']
  have hinv : Tendsto (fun t : ℝ ↦ lam / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := lam)).mul tendsto_inv_atTop_zero
  have hnum : Tendsto (fun t : ℝ ↦ lam ^ 2 / t - 2 * lam * c) atTop (𝓝 (-2 * lam * c)) := by
    have h1 : Tendsto (fun t : ℝ ↦ lam ^ 2 / t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := lam ^ 2)).mul tendsto_inv_atTop_zero
    simpa using h1.sub tendsto_const_nhds
  have hden : Tendsto (fun t : ℝ ↦ Real.sqrt ((lam / t) ^ 2 + 1 - 2 * (lam / t) * c) + 1)
      atTop (𝓝 2) := by
    have hrad : Tendsto (fun t : ℝ ↦ (lam / t) ^ 2 + 1 - 2 * (lam / t) * c) atTop (𝓝 1) := by
      simpa using (((hinv.pow 2).add tendsto_const_nhds).sub
        ((tendsto_const_nhds.mul hinv).mul tendsto_const_nhds))
    have hsq : Tendsto (fun t : ℝ ↦ Real.sqrt ((lam / t) ^ 2 + 1 - 2 * (lam / t) * c))
        atTop (𝓝 1) :=
      ((Real.continuous_sqrt.continuousAt.tendsto.comp hrad).congr fun _ ↦ rfl).trans (by
        rw [Real.sqrt_one])
    simpa [one_add_one_eq_two] using hsq.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim' := tendsto_nhds_unique hbus ((hnum.div hden two_ne_zero).congr' hev.symm)
  linarith

/-- In the metric cone over a $\mathrm{CAT}(1)$ metric space, the Busemann function of any isometric
ray is convex along every minimizing geodesic segment. -/
theorem convexOn_busemannRay_comp_of_isCATKappaSpace_one {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace 1 X) {γ σ : ℝ → MetricCone X} {x₀ x₁ : MetricCone X}
    (hγ : IsIsometricRay γ) (hσ : TauCeti.IsGeodesicSegment σ x₀ x₁) :
    ConvexOn ℝ (Icc 0 1) (fun s ↦ busemannRay γ (σ s)) :=
  let _ : TauCeti.IsCATZeroSpace (MetricCone X) :=
    isCATZeroSpace_metricCone_of_isCATKappaSpace_one h
  convexOn_busemannRay_comp hγ hσ

/-- In the metric cone over a $\mathrm{CAT}(1)$ metric space, the radial Busemann function
$b_{r_o}$ is convex along every minimizing geodesic segment. -/
theorem convexOn_busemannRay_coneGeodesicRay_comp {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace 1 X) (o : X) {σ : ℝ → MetricCone X} {x₀ x₁ : MetricCone X}
    (hσ : TauCeti.IsGeodesicSegment σ x₀ x₁) :
    ConvexOn ℝ (Icc 0 1) (fun s ↦ busemannRay (coneGeodesicRay o) (σ s)) :=
  convexOn_busemannRay_comp_of_isCATKappaSpace_one h (isIsometricRay_coneGeodesicRay o) hσ

end ConeBusemann

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Metric.MetricCone ℝ` is a complete $\mathrm{CAT}(0)$ metric space. -/
theorem completeSpace_metricCone_real : CompleteSpace (MetricCone ℝ) :=
  inferInstance

/-- Positive witness: `Metric.MetricCone ℝ` is a $\mathrm{CAT}(0)$ space, and the Busemann
function along `coneGeodesicRay 0` evaluates to `-2 * Real.cos 1` at `.ray 1 2`. -/
theorem isCATZeroSpace_metricCone_real :
    TauCeti.IsCATZeroSpace (MetricCone ℝ) ∧
      busemannRay (coneGeodesicRay (0 : ℝ)) (.ray 1 2 two_pos) = -2 * Real.cos 1 := by
  refine ⟨isCATZeroSpace_metricCone_of_isCATKappaSpace_one (isCATKappaSpace_real 1), ?_⟩
  rw [busemannRay_coneGeodesicRay_ray 0 1 two_pos, coneAngle_def, Real.dist_eq, sub_zero,
    abs_one, min_eq_left (by linarith [Real.pi_gt_three])]

/-- Sharpness witness: for $S^1(4)$ (curvature $4 > 1$, circumference $\pi$), the metric cone
`Metric.MetricCone (SpaceForm.SphereSpace 1 4)` fails to be $\mathrm{CAT}(0)$, exhibiting distinct
geodesic segments between antipodal unit-radius rays. -/
theorem not_isCATZeroSpace_metricCone_sphereSpace_four :
    ¬ TauCeti.IsCATZeroSpace (MetricCone (SpaceForm.SphereSpace 1 4)) := by
  intro hcat0
  let x : SpaceForm.SphereSpace 1 4 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let q : SpaceForm.SphereSpace 1 4 := ⟨⟨EuclideanSpace.single 1 1, by simp⟩⟩
  have hxq : ⟪(x.val : EuclideanSpace ℝ (Fin 2)), (q.val : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    simp [x, q, PiLp.inner_apply]
  have hdist (a b : SpaceForm.SphereSpace 1 4) :
      dist a b = Real.arccos ⟪(a.val : EuclideanSpace ℝ (Fin 2)), b.val⟫ / 2 := by
    rw [SpaceForm.SphereSpace.dist_eq_of_pos (by norm_num : (0 : ℝ) < 4),
      show Real.sqrt 4 = 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
  let mkSeg (v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (hxv : ⟪(x.val : EuclideanSpace ℝ (Fin 2)), v.1⟫ = 0) :
      TauCeti.IsGeodesicSegment
        (fun t ↦ (⟨TauCeti.greatCircle x.val v hxv (t * Real.pi)⟩ : SpaceForm.SphereSpace 1 4))
        x (-x) := by
    refine ⟨SpaceForm.SphereSpace.ext (Subtype.ext (by simp)),
      SpaceForm.SphereSpace.ext (Subtype.ext (by simp)), fun s hs t ht ↦ ?_⟩
    rw [hdist, hdist, SpaceForm.SphereSpace.coe_val_neg, inner_neg_right,
      real_inner_self_eq_norm_sq, x.norm_val, one_pow, Real.arccos_neg_one,
      TauCeti.inner_greatCircle]
    have hst : (s - t) * Real.pi = s * Real.pi - t * Real.pi := by ring
    rw [← hst, ← Real.cos_abs,
      Real.arccos_cos (abs_nonneg _) (by
        have h1 : |s - t| ≤ 1 :=
          abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
        rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]),
      abs_mul, abs_of_pos Real.pi_pos]
    ring
  have hxq_neg : ⟪(x.val : EuclideanSpace ℝ (Fin 2)), (-q.val : sphere _ 1).1⟫ = 0 := by
    rw [coe_neg_sphere, inner_neg_right, hxq, neg_zero]
  have hd_lt : dist x (-x) < Real.pi := by
    rw [hdist, SpaceForm.SphereSpace.coe_val_neg, inner_neg_right, real_inner_self_eq_norm_sq,
      x.norm_val, one_pow, Real.arccos_neg_one]
    linarith [Real.pi_pos]
  have hc1 := isGeodesicSegment_coneArc one_pos one_pos hd_lt (mkSeg q.val hxq)
  have hc2 := isGeodesicSegment_coneArc one_pos one_pos hd_lt (mkSeg (-q.val) hxq_neg)
  have heq := hc1.eqOn hc2 (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  have hdist_eq : dist x (-x) = Real.pi / 2 := by
    rw [hdist, SpaceForm.SphereSpace.coe_val_neg, inner_neg_right, real_inner_self_eq_norm_sq,
      x.norm_val, one_pow, Real.arccos_neg_one]
  have hpar : coneArcParam 1 1 (dist x (-x)) (1 / 2) = 1 / 2 := by
    have hu : (projIcc (0 : ℝ) 1 zero_le_one (1 / 2 : ℝ) : ℝ) = 1 / 2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩)
    have hx0 : coneArcX (r₁ := 1) (r₂ := 1) (d := Real.pi / 2) (1 / 2) = 1 / 2 := by
      dsimp only [coneArcX]; rw [hu]; norm_num
    have hy0 : coneArcY (r₂ := 1) (d := Real.pi / 2) (1 / 2) = 1 / 2 := by
      dsimp only [coneArcY]; rw [hu]; norm_num
    have hr0 : coneArcRad 1 1 (Real.pi / 2) (1 / 2) = 1 / Real.sqrt 2 := by
      have h12 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
      rw [coneArcRad, hx0, hy0, show (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 by
        linarith, Real.sqrt_sq (by positivity)]
    have hphi : coneArcPhi 1 1 (Real.pi / 2) (1 / 2) = Real.pi / 4 := by
      rw [coneArcPhi, hx0, hr0, show (1 / 2 : ℝ) / (1 / Real.sqrt 2) = Real.sqrt 2 / 2 by
        field_simp, ← Real.cos_pi_div_four,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    rw [coneArcParam, hdist_eq, ite_eq_right (fun h ↦ (div_pos Real.pi_pos two_pos).ne' h), hphi]
    field_simp [Real.pi_pos.ne']; norm_num
  simp only [coneArc, MetricCone.ray_inj] at heq
  have hq_eq : (⟨TauCeti.greatCircle x.val q.val hxq
      (coneArcParam 1 1 (dist x (-x)) (1 / 2) * Real.pi)⟩ : SpaceForm.SphereSpace 1 4) =
      ⟨TauCeti.greatCircle x.val (-q.val) hxq_neg
        (coneArcParam 1 1 (dist x (-x)) (1 / 2) * Real.pi)⟩ := heq.1
  rw [hpar] at hq_eq
  have hval := congrArg (fun p : SpaceForm.SphereSpace 1 4 ↦
    (p.val : EuclideanSpace ℝ (Fin 2)) 1) hq_eq
  simp only [TauCeti.coe_greatCircle_apply, coe_neg_sphere, PiLp.add_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul] at hval
  simp only [x, q, PiLp.single_apply, Fin.isValue] at hval
  rw [show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two] at hval
  norm_num at hval

end Witnesses

end Metric

