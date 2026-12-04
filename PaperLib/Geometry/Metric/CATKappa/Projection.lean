module

public import PaperLib.Geometry.Metric.CATKappa.Comparison
public import PaperLib.Geometry.Metric.Hadamard

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Berestovskii's Cone Theorem, Convexity, and Projections in $\mathrm{CAT}(\kappa)$ Spaces

This module develops geodesic uniqueness in Euclidean cones, Berestovskii's cone theorem, geodesic
convexity of small balls, and closest-point projections onto closed locally convex sets in
$\mathrm{CAT}(\kappa)$ metric spaces:

1. **Uniqueness of cone geodesics**: full uniqueness classification
   `Metric.IsCATKappaSpace.coneGeodesic_eq` for minimizing segments in `Metric.MetricCone S`
   over a $\mathrm{CAT}(1)$ space `S`.
2. **Berestovskii's Cone Theorem**: `Metric.IsCATKappaSpace.metricCone_isCATZeroSpace` proves that
   the Euclidean metric cone `Metric.MetricCone S` over any $\mathrm{CAT}(1)$ space is a
   $\mathrm{CAT}(0)$ space, and `Metric.IsCATKappaSpace.rescaledCone_isCATZeroSpace` applies this
   to the $(\sqrt{\kappa})$-rescaled cone of any $\mathrm{CAT}(\kappa)$ space ($\kappa > 0$).
3. **Local geodesic convexity and small balls**: `Metric.IsLocallyGeodesicallyConvex`, geodesic
   convexity of closed balls of radius $< \pi / (2 \sqrt{\kappa})$
   (`Metric.IsCATKappaSpace.isGeodesicallyConvex_closedBall`) and open balls of radius
   $\le \pi / (2 \sqrt{\kappa})$ (`Metric.IsCATKappaSpace.isGeodesicallyConvex_ball`).
4. **Closest-point projection (`Metric.catKappaProj`)**: existence and uniqueness
   (`Metric.existsUnique_catKappaProj`), distance optimality, variational angle condition
   `Metric.pi_div_two_le_catKappaAngle_catKappaProj`, continuity on the open
   $\pi / (2 \sqrt{\kappa})$ neighborhood (`Metric.continuousOn_catKappaProj_of_pos`), and
   $1$-Lipschitz continuity for $\kappa \le 0$ (`Metric.lipschitzWith_one_catKappaProj_of_nonpos`).
5. **Witnesses**: `Metric.metricCone_real_isCATZeroSpace` and explicit `catKappaProj` evaluations
   on $[0, 1] \subseteq \mathbb{R}$.

## Main declarations

- `Metric.IsCATKappaSpace.coneGeodesic_eq`.
- `Metric.IsCATKappaSpace.metricCone_isCATZeroSpace`,
  `Metric.IsCATKappaSpace.rescaledCone_isCATZeroSpace`.
- `Metric.IsLocallyGeodesicallyConvex`, `Metric.IsCATKappaSpace.isGeodesicallyConvex_closedBall`,
  `Metric.IsCATKappaSpace.isGeodesicallyConvex_ball`.
- `Metric.existsUnique_catKappaProj`, `Metric.catKappaProj`, `Metric.catKappaProj_mem`,
  `Metric.dist_catKappaProj_le`, `Metric.dist_catKappaProj_eq_infDist`,
  `Metric.pi_div_two_le_catKappaAngle_catKappaProj`, `Metric.continuousOn_catKappaProj_of_pos`,
  `Metric.lipschitzWith_one_catKappaProj_of_nonpos`.

## Source correspondence

Standard Euclidean cone geodesic uniqueness, Berestovskii's $\mathrm{CAT}(0)$ cone theorem,
geodesic convexity of small balls, and closest-point projection theory in $\mathrm{CAT}(\kappa)$
spaces (Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, Ch. I.5 and Ch. II.1–II.3).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Topology

namespace Metric

/-! ### 1. Uniqueness of Geodesics in Euclidean Cones over $\mathrm{CAT}(1)$ Spaces -/

section ConeGeodesicsUniqueness

private lemma ray_ray_dist_sq {S : Type*} [PseudoMetricSpace S] (y₁ y₂ : S) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂) := by
  have hnn : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (coneAngle y₁ y₂) := by
    nlinarith [sq_nonneg (r₁ - r₂), Real.cos_le_one (coneAngle y₁ y₂), mul_nonneg hr₁.le hr₂.le]
  rw [MetricCone.dist_ray_ray, Real.sq_sqrt hnn]

private lemma dist_ray_ray_lt_add_of_lt_pi {S : Type*} [PseudoMetricSpace S] {y₁ y₂ : S}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hpi : dist y₁ y₂ < Real.pi) :
    dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) < r₁ + r₂ := by
  rw [MetricCone.dist_ray_ray, coneAngle_def, min_eq_left hpi.le]
  have hcos_gt : -1 < Real.cos (dist y₁ y₂) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨dist_nonneg, hpi.le⟩ ⟨Real.pi_nonneg, le_rfl⟩ hpi
  exact (Real.sqrt_lt' (add_pos hr₁ hr₂)).2 (by nlinarith [mul_pos hr₁ hr₂])

private lemma dist_coneGeodesicRay_vertex {S : Type*} [PseudoMetricSpace S] (y : S) {t : ℝ}
    (ht : 0 ≤ t) : dist (coneGeodesicRay y t) (.vertex : MetricCone S) = t := by
  rw [← coneGeodesicRay_zero y, dist_coneGeodesicRay y ht le_rfl, sub_zero, abs_of_nonneg ht]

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

private lemma planar_dist_triangle (x₁ y₁ x₂ y₂ x₃ y₃ : ℝ) :
    Real.sqrt ((x₁ - x₃) ^ 2 + (y₁ - y₃) ^ 2) ≤
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) +
        Real.sqrt ((x₂ - x₃) ^ 2 + (y₂ - y₃) ^ 2) := by
  set a₁ := x₁ - x₂
  set b₁ := y₁ - y₂
  set a₂ := x₂ - x₃
  set b₂ := y₂ - y₃
  rw [show x₁ - x₃ = a₁ + a₂ by ring, show y₁ - y₃ = b₁ + b₂ by ring]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
  calc
    (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2
        = (a₁ ^ 2 + b₁ ^ 2) + 2 * (a₁ * a₂ + b₁ * b₂) + (a₂ ^ 2 + b₂ ^ 2) := by ring
    _ ≤ (a₁ ^ 2 + b₁ ^ 2) + 2 * Real.sqrt ((a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2)) +
          (a₂ ^ 2 + b₂ ^ 2) := by linarith
    _ = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 +
          2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) +
          Real.sqrt (a₂ ^ 2 + b₂ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sqrt_mul (by positivity)]
    _ = (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by ring

private lemma planar_segment_coords {x₁ y₁ qx qy x₂ y₂ t : ℝ}
    (h1 : (x₁ - qx) ^ 2 + (y₁ - qy) ^ 2 = t ^ 2 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2))
    (h2 : (qx - x₂) ^ 2 + (qy - y₂) ^ 2 = (1 - t) ^ 2 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) :
    qx = (1 - t) * x₁ + t * x₂ ∧ qy = (1 - t) * y₁ + t * y₂ := by
  have hid : (qx - ((1 - t) * x₁ + t * x₂)) ^ 2 + (qy - ((1 - t) * y₁ + t * y₂)) ^ 2 =
      (1 - t) * ((x₁ - qx) ^ 2 + (y₁ - qy) ^ 2) + t * ((qx - x₂) ^ 2 + (qy - y₂) ^ 2) -
        t * (1 - t) * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by ring
  rw [h1, h2] at hid
  have hzero : (qx - ((1 - t) * x₁ + t * x₂)) ^ 2 + (qy - ((1 - t) * y₁ + t * y₂)) ^ 2 = 0 := by
    rw [hid]; ring
  have hx0 : (qx - ((1 - t) * x₁ + t * x₂)) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (qy - ((1 - t) * y₁ + t * y₂))]) (sq_nonneg _)
  have hy0 : (qy - ((1 - t) * y₁ + t * y₂)) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (qx - ((1 - t) * x₁ + t * x₂))]) (sq_nonneg _)
  exact ⟨sub_eq_zero.1 (sq_eq_zero_iff.1 hx0), sub_eq_zero.1 (sq_eq_zero_iff.1 hy0)⟩

/-- Uniqueness of minimizing geodesic segments in `Metric.MetricCone S` over a $\mathrm{CAT}(1)$
space `S`. -/
theorem IsCATKappaSpace.coneGeodesic_eq {S : Type*} [MetricSpace S] (h : IsCATKappaSpace 1 S)
    {x₁ x₂ : MetricCone S} {γ : ℝ → MetricCone S}
    (hγ : TauCeti.IsGeodesicSegment γ x₁ x₂) :
    Set.EqOn γ (h.coneGeodesic x₁ x₂) (Icc 0 1) := by
  intro t ht
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex =>
      have h0 : dist (MetricCone.vertex : MetricCone S) (γ t) = 0 := by
        simpa using hγ.dist_source_apply ht
      exact (dist_eq_zero.1 h0).symm
    | ray y₂ r₂ hr₂ => exact IsGeodesicSegment.eqOn_coneGeodesicRay hr₂ hγ ht
  | ray y₁ r₁ hr₁ =>
    cases x₂ with
    | vertex =>
      have hrev := IsGeodesicSegment.eqOn_coneGeodesicRay hr₁ hγ.reverse
        ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
      dsimp only [TauCeti.IsGeodesicSegment.reverse] at hrev
      rw [sub_sub_cancel] at hrev
      exact hrev
    | ray y₂ r₂ hr₂ =>
      by_cases hpi : Real.pi ≤ dist y₁ y₂
      · have hca : coneAngle y₁ y₂ = Real.pi := by rw [coneAngle_def, min_eq_right hpi]
        have hdist : dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) = r₁ + r₂ := by
          rw [MetricCone.dist_ray_ray, hca, Real.cos_pi]
          have hsq : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * -1 = (r₁ + r₂) ^ 2 := by ring
          rw [hsq, Real.sqrt_sq (add_pos hr₁ hr₂).le]
        set t₀ := r₁ / (r₁ + r₂)
        have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 :=
          ⟨(div_nonneg hr₁.le (add_pos hr₁ hr₂).le),
            (div_le_one (add_pos hr₁ hr₂)).2 (by linarith)⟩
        have hγt₀ : γ t₀ = .vertex := by
          cases hγt0 : γ t₀ with
          | vertex => rfl
          | ray y' r' hr' =>
            have hd1 : dist (.ray y₁ r₁ hr₁) (γ t₀) = r₁ := by
              rw [hγ.dist_source_apply ht₀, hdist]; simp [t₀, (add_pos hr₁ hr₂).ne']
            have hd2 : dist (γ t₀) (.ray y₂ r₂ hr₂) = r₂ := by
              rw [hγ.dist_apply_target ht₀, hdist]
              have h1t : 1 - t₀ = r₂ / (r₁ + r₂) := by
                dsimp only [t₀]; field_simp [(add_pos hr₁ hr₂).ne']; ring
              rw [h1t]; field_simp [(add_pos hr₁ hr₂).ne']
            rw [hγt0, MetricCone.dist_ray_ray] at hd1 hd2
            have h1nn : 0 ≤ r₁ ^ 2 + r' ^ 2 - 2 * r₁ * r' * Real.cos (coneAngle y₁ y') := by
              nlinarith [Real.cos_le_one (coneAngle y₁ y'), sq_nonneg (r₁ - r'),
                mul_nonneg hr₁.le hr'.le]
            have h2nn : 0 ≤ r' ^ 2 + r₂ ^ 2 - 2 * r' * r₂ * Real.cos (coneAngle y' y₂) := by
              nlinarith [Real.cos_le_one (coneAngle y' y₂), sq_nonneg (r' - r₂),
                mul_nonneg hr'.le hr₂.le]
            have h1sq : r₁ ^ 2 + r' ^ 2 - 2 * r₁ * r' * Real.cos (coneAngle y₁ y') = r₁ ^ 2 := by
              have := congrArg (· ^ 2) hd1
              rwa [Real.sq_sqrt h1nn] at this
            have h2sq : r' ^ 2 + r₂ ^ 2 - 2 * r' * r₂ * Real.cos (coneAngle y' y₂) = r₂ ^ 2 := by
              have := congrArg (· ^ 2) hd2
              rwa [Real.sq_sqrt h2nn] at this
            have hc1_pos : 0 < Real.cos (coneAngle y₁ y') := by
              have hmul : 2 * r₁ * r' * Real.cos (coneAngle y₁ y') = r' ^ 2 := by linarith
              have hpos : 0 < 2 * r₁ * r' * Real.cos (coneAngle y₁ y') := by rw [hmul]; positivity
              exact pos_of_mul_pos_right hpos (by positivity)
            have hc2_pos : 0 < Real.cos (coneAngle y' y₂) := by
              have hmul : 2 * r' * r₂ * Real.cos (coneAngle y' y₂) = r' ^ 2 := by linarith
              have hpos : 0 < 2 * r' * r₂ * Real.cos (coneAngle y' y₂) := by rw [hmul]; positivity
              exact pos_of_mul_pos_right hpos (by positivity)
            have ha1 : coneAngle y₁ y' < Real.pi / 2 := by
              by_contra hge; push Not at hge
              have := Real.strictAntiOn_cos.antitoneOn
                ⟨by positivity, by linarith [Real.pi_pos]⟩
                ⟨coneAngle_nonneg _ _, coneAngle_le_pi _ _⟩ hge
              rw [Real.cos_pi_div_two] at this; linarith
            have ha2 : coneAngle y' y₂ < Real.pi / 2 := by
              by_contra hge; push Not at hge
              have := Real.strictAntiOn_cos.antitoneOn
                ⟨by positivity, by linarith [Real.pi_pos]⟩
                ⟨coneAngle_nonneg _ _, coneAngle_le_pi _ _⟩ hge
              rw [Real.cos_pi_div_two] at this; linarith
            linarith [coneAngle_triangle y₁ y' y₂, hca]
        have ht₀_pos : 0 < t₀ := div_pos hr₁ (add_pos hr₁ hr₂)
        have h1t₀_pos : 0 < 1 - t₀ := by
          dsimp only [t₀]; rw [sub_pos, div_lt_one (add_pos hr₁ hr₂)]; linarith
        by_cases hts : t ≤ t₀
        · let σ : ℝ → MetricCone S := fun s ↦ γ (AffineMap.lineMap t₀ 0 s)
          have hσ : TauCeti.IsGeodesicSegment σ .vertex (.ray y₁ r₁ hr₁) := by
            simpa only [hγt₀, hγ.source] using hγ.comp_lineMap ht₀ (left_mem_Icc.2 zero_le_one)
          have hs : (t₀ - t) / t₀ ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.2 hts) ht₀_pos.le,
              (div_le_one ht₀_pos).2 (by linarith [ht.1])⟩
          have heq := IsGeodesicSegment.eqOn_coneGeodesicRay hr₁ hσ hs
          have hline : AffineMap.lineMap t₀ 0 ((t₀ - t) / t₀) = t := by
            rw [AffineMap.lineMap_apply_ring']; field_simp [ht₀_pos.ne']; ring
          have hprod : (t₀ - t) / t₀ * r₁ = r₁ - t * (r₁ + r₂) := by
            dsimp only [t₀]; field_simp [hr₁.ne', (add_pos hr₁ hr₂).ne']
          rw [h.coneGeodesic_ray_ray_of_pi_le hr₁ hr₂ hpi, ite_eq_left hts]
          simpa only [σ, hline, hprod] using heq
        · let σ : ℝ → MetricCone S := fun s ↦ γ (AffineMap.lineMap t₀ 1 s)
          have hσ : TauCeti.IsGeodesicSegment σ .vertex (.ray y₂ r₂ hr₂) := by
            simpa only [hγt₀, hγ.target] using hγ.comp_lineMap ht₀ (right_mem_Icc.2 zero_le_one)
          have hs : (t - t₀) / (1 - t₀) ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (sub_nonneg.2 (le_of_not_ge hts)) h1t₀_pos.le,
              (div_le_one h1t₀_pos).2 (by linarith [ht.2])⟩
          have heq := IsGeodesicSegment.eqOn_coneGeodesicRay hr₂ hσ hs
          have hline : AffineMap.lineMap t₀ 1 ((t - t₀) / (1 - t₀)) = t := by
            rw [AffineMap.lineMap_apply_ring']; field_simp [h1t₀_pos.ne']; ring
          have hprod : (t - t₀) / (1 - t₀) * r₂ = t * (r₁ + r₂) - r₁ := by
            dsimp only [t₀]; field_simp [hr₂.ne', (add_pos hr₁ hr₂).ne', h1t₀_pos.ne']; ring
          rw [h.coneGeodesic_ray_ray_of_pi_le hr₁ hr₂ hpi, ite_eq_right hts]
          simpa only [σ, hline, hprod] using heq
      · push Not at hpi
        set θ := dist y₁ y₂
        have hγ_ray : ∃ (α : S) (ρ : ℝ) (hρ : 0 < ρ), γ t = .ray α ρ hρ := by
          cases hγt : γ t with
          | vertex =>
            have h1 := hγ.dist_source_apply ht
            have h2 := hγ.dist_apply_target ht
            rw [hγt] at h1 h2
            rw [MetricCone.dist_ray_vertex] at h1
            rw [MetricCone.dist_vertex_ray] at h2
            have hdist_lt : dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) < r₁ + r₂ :=
              dist_ray_ray_lt_add_of_lt_pi hr₁ hr₂ hpi
            linarith
          | ray α ρ hρ => exact ⟨α, ρ, hρ, rfl⟩
        rcases hγ_ray with ⟨α, ρ, hρ, hγt⟩
        set θ₁ := coneAngle y₁ α
        set θ₂ := coneAngle α y₂
        have hθ_sum_lt : θ₁ + θ₂ < Real.pi := by
          by_contra hge
          push Not at hge
          have hmem_pi : Real.pi - θ₁ ∈ Icc 0 Real.pi :=
            ⟨sub_nonneg.2 (coneAngle_le_pi _ _), sub_le_self _ (coneAngle_nonneg _ _)⟩
          have hcos_le : Real.cos θ₂ ≤ -Real.cos θ₁ := by
            have hle := Real.strictAntiOn_cos.antitoneOn hmem_pi
              ⟨coneAngle_nonneg _ _, coneAngle_le_pi _ _⟩ (by linarith)
            rwa [Real.cos_pi_sub] at hle
          have hd1_sq : (r₁ - ρ * Real.cos θ₁) ^ 2 + (0 - ρ * Real.sin θ₁) ^ 2 =
              r₁ ^ 2 + ρ ^ 2 - 2 * r₁ * ρ * Real.cos θ₁ := by
            linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ₁
          have hd2_sq : (ρ * Real.cos θ₁ - (-r₂)) ^ 2 + (ρ * Real.sin θ₁ - 0) ^ 2 ≤
              ρ ^ 2 + r₂ ^ 2 - 2 * ρ * r₂ * Real.cos θ₂ := by
            have hle' : 2 * ρ * r₂ * Real.cos θ₂ ≤ -2 * ρ * r₂ * Real.cos θ₁ := by
              have hm := mul_le_mul_of_nonneg_left hcos_le (by positivity : 0 ≤ 2 * ρ * r₂)
              linarith
            linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ₁ + hle'
          have htri := planar_dist_triangle r₁ 0 (ρ * Real.cos θ₁) (ρ * Real.sin θ₁) (-r₂) 0
          have hL : Real.sqrt ((r₁ - -r₂) ^ 2 + (0 - 0) ^ 2) = r₁ + r₂ := by
            simp [show r₁ - -r₂ = r₁ + r₂ by ring, Real.sqrt_sq (add_pos hr₁ hr₂).le]
          have hd1_euc : Real.sqrt ((r₁ - ρ * Real.cos θ₁) ^ 2 + (0 - ρ * Real.sin θ₁) ^ 2) =
              dist (MetricCone.ray y₁ r₁ hr₁) (γ t) := by
            rw [hγt, MetricCone.dist_ray_ray, hd1_sq]
          have hd2_euc : Real.sqrt ((ρ * Real.cos θ₁ - -r₂) ^ 2 + (ρ * Real.sin θ₁ - 0) ^ 2) ≤
              dist (γ t) (MetricCone.ray y₂ r₂ hr₂) := by
            rw [hγt, MetricCone.dist_ray_ray]
            exact Real.sqrt_le_sqrt hd2_sq
          have hdist_lt : dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) < r₁ + r₂ :=
            dist_ray_ray_lt_add_of_lt_pi hr₁ hr₂ hpi
          rw [hL, hd1_euc] at htri
          linarith [htri, hd2_euc, hγ.dist_source_apply ht, hγ.dist_apply_target ht]
        have hd1_sq : (r₁ - ρ * Real.cos θ₁) ^ 2 + (0 - ρ * Real.sin θ₁) ^ 2 =
            r₁ ^ 2 + ρ ^ 2 - 2 * r₁ * ρ * Real.cos θ₁ := by
          linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ₁
        have hd2_sq : (ρ * Real.cos θ₁ - r₂ * Real.cos (θ₁ + θ₂)) ^ 2 +
            (ρ * Real.sin θ₁ - r₂ * Real.sin (θ₁ + θ₂)) ^ 2 =
            ρ ^ 2 + r₂ ^ 2 - 2 * ρ * r₂ * Real.cos θ₂ := by
          rw [Real.cos_add, Real.sin_add]
          calc
            (ρ * Real.cos θ₁ - r₂ * (Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂)) ^ 2 +
                (ρ * Real.sin θ₁ - r₂ * (Real.sin θ₁ * Real.cos θ₂ + Real.cos θ₁ * Real.sin θ₂)) ^ 2
                = ρ ^ 2 * (Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) +
                    r₂ ^ 2 * ((Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) *
                      (Real.sin θ₂ ^ 2 + Real.cos θ₂ ^ 2)) -
                    2 * ρ * r₂ * ((Real.sin θ₁ ^ 2 + Real.cos θ₁ ^ 2) * Real.cos θ₂) := by ring
            _ = ρ ^ 2 + r₂ ^ 2 - 2 * ρ * r₂ * Real.cos θ₂ := by
              rw [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]; ring
        have hd12_sq : (r₁ - r₂ * Real.cos (θ₁ + θ₂)) ^ 2 + (0 - r₂ * Real.sin (θ₁ + θ₂)) ^ 2 =
            r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ + θ₂) := by
          linear_combination r₂ ^ 2 * Real.sin_sq_add_cos_sq (θ₁ + θ₂)
        have hD_eq : dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) =
            Real.sqrt (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) := by
          rw [MetricCone.dist_ray_ray, coneAngle_def, min_eq_left hpi.le]
        have hθ_eq : θ₁ + θ₂ = θ := by
          have hca_tri : θ ≤ θ₁ + θ₂ := by
            have := coneAngle_triangle y₁ α y₂
            rwa [coneAngle_def y₁ y₂, min_eq_left hpi.le] at this
          have hcos_le : Real.cos (θ₁ + θ₂) ≤ Real.cos θ :=
            Real.strictAntiOn_cos.antitoneOn ⟨dist_nonneg, hpi.le⟩
              ⟨add_nonneg (coneAngle_nonneg _ _) (coneAngle_nonneg _ _), hθ_sum_lt.le⟩ hca_tri
          have htri := planar_dist_triangle r₁ 0 (ρ * Real.cos θ₁) (ρ * Real.sin θ₁)
            (r₂ * Real.cos (θ₁ + θ₂)) (r₂ * Real.sin (θ₁ + θ₂))
          have hsum_d : dist (MetricCone.ray y₁ r₁ hr₁) (γ t) +
              dist (γ t) (.ray y₂ r₂ hr₂) = dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) := by
            rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
          rw [hd12_sq, hd1_sq, hd2_sq, ← MetricCone.dist_ray_ray y₁ α r₁ ρ hr₁ hρ,
            ← MetricCone.dist_ray_ray α y₂ ρ r₂ hρ hr₂, ← hγt, hsum_d, hD_eq] at htri
          have hnn_θ : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ := by
            nlinarith [sq_nonneg (r₁ - r₂), Real.cos_le_one θ, mul_nonneg hr₁.le hr₂.le]
          have hsq := (Real.sqrt_le_sqrt_iff hnn_θ).1 htri
          have hmul : 2 * r₁ * r₂ * Real.cos θ ≤ 2 * r₁ * r₂ * Real.cos (θ₁ + θ₂) := by linarith
          have hcos_ge : Real.cos θ ≤ Real.cos (θ₁ + θ₂) :=
            le_of_mul_le_mul_left hmul (by positivity)
          have hcos_eq : Real.cos (θ₁ + θ₂) = Real.cos θ := le_antisymm hcos_le hcos_ge
          exact Real.injOn_cos ⟨add_nonneg (coneAngle_nonneg _ _) (coneAngle_nonneg _ _),
            hθ_sum_lt.le⟩ ⟨dist_nonneg, hpi.le⟩ hcos_eq
        have hnn_1ρ : 0 ≤ r₁ ^ 2 + ρ ^ 2 - 2 * r₁ * ρ * Real.cos θ₁ := by
          nlinarith [sq_nonneg (r₁ - ρ), Real.cos_le_one θ₁, mul_nonneg hr₁.le hρ.le]
        have hnn_ρ2 : 0 ≤ ρ ^ 2 + r₂ ^ 2 - 2 * ρ * r₂ * Real.cos θ₂ := by
          nlinarith [sq_nonneg (ρ - r₂), Real.cos_le_one θ₂, mul_nonneg hρ.le hr₂.le]
        have hnn_12 : 0 ≤ r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ := by
          nlinarith [sq_nonneg (r₁ - r₂), Real.cos_le_one θ, mul_nonneg hr₁.le hr₂.le]
        have h1_eq : (r₁ - ρ * Real.cos θ₁) ^ 2 + (0 - ρ * Real.sin θ₁) ^ 2 =
            t ^ 2 * ((r₁ - r₂ * Real.cos θ) ^ 2 + (0 - r₂ * Real.sin θ) ^ 2) := by
          have hD := congrArg (· ^ 2) (hγ.dist_source_apply ht)
          rw [hγt, MetricCone.dist_ray_ray, hD_eq, Real.sq_sqrt hnn_1ρ, mul_pow,
            Real.sq_sqrt hnn_12] at hD
          rw [hd1_sq, hD]
          linear_combination -t ^ 2 * r₂ ^ 2 * Real.sin_sq_add_cos_sq θ
        have h2_eq : (ρ * Real.cos θ₁ - r₂ * Real.cos θ) ^ 2 +
            (ρ * Real.sin θ₁ - r₂ * Real.sin θ) ^ 2 =
            (1 - t) ^ 2 * ((r₁ - r₂ * Real.cos θ) ^ 2 + (0 - r₂ * Real.sin θ) ^ 2) := by
          have hD := congrArg (· ^ 2) (hγ.dist_apply_target ht)
          rw [hγt, MetricCone.dist_ray_ray, hD_eq, Real.sq_sqrt hnn_ρ2, mul_pow,
            Real.sq_sqrt hnn_12] at hD
          rw [← hθ_eq, hd2_sq, hD, hθ_eq]
          linear_combination -(1 - t) ^ 2 * r₂ ^ 2 * Real.sin_sq_add_cos_sq θ
        obtain ⟨hx_eq, hy_eq⟩ := planar_segment_coords h1_eq h2_eq
        have hx_c : ρ * Real.cos θ₁ = conePlanarX r₁ r₂ θ t := by
          rw [conePlanarX_def]; linarith
        have hρ_eq : ρ = conePlanarRad r₁ r₂ θ t := by
          have hy_c : ρ * Real.sin θ₁ = conePlanarY r₂ θ t := by
            rw [conePlanarY_def]; linarith
          have hsq : ρ ^ 2 = conePlanarX r₁ r₂ θ t ^ 2 + conePlanarY r₂ θ t ^ 2 := by
            rw [← hx_c, ← hy_c]
            linear_combination -ρ ^ 2 * Real.sin_sq_add_cos_sq θ₁
          rw [conePlanarRad_def, ← hsq, Real.sqrt_sq hρ.le]
        by_cases hy_eq_case : y₁ = y₂
        · subst hy_eq_case
          have hθ0 : θ = 0 := dist_self y₁
          have hθ1_0 : θ₁ = 0 := by
            linarith [coneAngle_nonneg y₁ α, coneAngle_nonneg α y₁, hθ_eq]
          have hα : α = y₁ := by
            have h0 : coneAngle y₁ α = 0 := hθ1_0
            have hlt : dist y₁ α < Real.pi := by
              by_contra hge; push Not at hge
              rw [coneAngle_def, min_eq_right hge] at h0; linarith [Real.pi_pos]
            rw [coneAngle_def, min_eq_left hlt.le] at h0
            exact (dist_eq_zero.1 h0).symm
          have hρ_line : ρ = (1 - t) * r₁ + t * r₂ := by
            rw [← mul_one ρ, show ρ * (1 : ℝ) = ρ * Real.cos θ₁ by rw [hθ1_0, Real.cos_zero],
              hx_c, conePlanarX_def, hθ0, Real.cos_zero, mul_one]
          have hpos_rad : 0 < (1 - t) * r₁ + t * r₂ := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · simpa using hr₁
            · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hr₁.le, mul_pos ht0 hr₂]
          rw [h.coneGeodesic_ray_ray_same y₁ hr₁ hr₂, hγt, coneGeodesicRay_of_pos y₁ hpos_rad]
          exact MetricCone.ray_inj.2 ⟨hα, hρ_line⟩
        · have hθ0 : 0 < θ := dist_pos.2 hy_eq_case
          have hφ_eq : θ₁ = conePlanarPhi r₁ r₂ θ t := by
            have hcos : Real.cos θ₁ = Real.cos (conePlanarPhi r₁ r₂ θ t) := by
              rw [cos_conePlanarPhi (hρ_eq ▸ hρ), ← hρ_eq]
              field_simp [hρ.ne']
              rw [mul_comm, hx_c]
            exact Real.injOn_cos ⟨coneAngle_nonneg _ _, coneAngle_le_pi _ _⟩
              ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hcos
          have hθ1_lt : dist y₁ α < Real.pi := by
            by_contra hge; push Not at hge
            have hca : θ₁ = Real.pi := by
              rw [show θ₁ = coneAngle y₁ α by rfl, coneAngle_def, min_eq_right hge]
            linarith [coneAngle_nonneg α y₂]
          have hθ2_lt : dist α y₂ < Real.pi := by
            by_contra hge; push Not at hge
            have hca : θ₂ = Real.pi := by
              rw [show θ₂ = coneAngle α y₂ by rfl, coneAngle_def, min_eq_right hge]
            linarith [coneAngle_nonneg y₁ α]
          have hd1_y : dist y₁ α = θ₁ := by
            rw [show θ₁ = coneAngle y₁ α by rfl, coneAngle_def, min_eq_left hθ1_lt.le]
          have hd2_y : dist α y₂ = θ₂ := by
            rw [show θ₂ = coneAngle α y₂ by rfl, coneAngle_def, min_eq_left hθ2_lt.le]
          have hD1 : edist y₁ y₂ < catKappaDiameter 1 := by
            rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
            exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hpi
          have hα_eq : α = catKappaGeodesic 1 h y₁ y₂ (conePlanarPhi r₁ r₂ θ t / θ) := by
            rw [← hφ_eq]
            rcases eq_or_lt_of_le (coneAngle_nonneg y₁ α) with h0 | h1pos
            · have hα1 : α = y₁ := (dist_eq_zero.1 (hd1_y.trans h0.symm)).symm
              have hθ1_zero : θ₁ = 0 := h0.symm
              rw [hθ1_zero, zero_div, catKappaGeodesic_zero, hα1]
            rcases eq_or_lt_of_le (coneAngle_nonneg α y₂) with h0 | h2pos
            · have hα2 : α = y₂ := dist_eq_zero.1 (hd2_y.trans h0.symm)
              have h1eq : θ₁ / θ = 1 := by
                have : θ₁ = θ := by linarith
                rw [this, div_self hθ0.ne']
              rw [h1eq, catKappaGeodesic_one h hD1, hα2]
            · set s₀ := θ₁ / θ
              have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 :=
                ⟨div_pos h1pos hθ0, (div_lt_one hθ0).2 (by linarith)⟩
              have hed1 : edist y₁ α < catKappaDiameter 1 := by
                rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
                exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hθ1_lt
              have hed2 : edist α y₂ < catKappaDiameter 1 := by
                rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
                exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hθ2_lt
              have hτ := concat_geodesicSegment_of_add hs₀
                (by rw [hd1_y, show dist y₁ y₂ = θ from rfl]; dsimp only [s₀]; field_simp [hθ0.ne'])
                (by rw [hd2_y, show dist y₁ y₂ = θ from rfl]; dsimp only [s₀]
                    field_simp [hθ0.ne']; linarith)
                (isGeodesicSegment_catKappaGeodesic h hed1)
                (isGeodesicSegment_catKappaGeodesic h hed2)
              have heq := eq_catKappaGeodesic h hD1 hτ (Ioo_subset_Icc_self hs₀)
              have hmid : (if s₀ ≤ s₀ then catKappaGeodesic 1 h y₁ α (s₀ / s₀)
                  else catKappaGeodesic 1 h α y₂ ((s₀ - s₀) / (1 - s₀))) = α := by
                simp [hs₀.1.ne', catKappaGeodesic_one h hed1]
              exact hmid ▸ heq
          rw [h.coneGeodesic_ray_ray_of_lt_pi_ne hr₁ hr₂ hpi hy_eq_case ht, hγt]
          exact MetricCone.ray_inj.2 ⟨hα_eq, hρ_eq⟩

end ConeGeodesicsUniqueness

/-! ### 2. Berestovskii's $\mathrm{CAT}(0)$ Cone Theorem -/

section BerestovskiiCone

private lemma cos_coneAngle_add_nonpos_of_pi_le {S : Type*} [PseudoMetricSpace S] {u y₁ y₂ : S}
    (hpi : Real.pi ≤ dist y₁ y₂) :
    Real.cos (coneAngle u y₁) + Real.cos (coneAngle u y₂) ≤ 0 := by
  have hca : coneAngle y₁ y₂ = Real.pi := by rw [coneAngle_def, min_eq_right hpi]
  have htri := coneAngle_triangle y₁ u y₂
  rw [hca, coneAngle_comm y₁ u] at htri
  have hmem : Real.pi - coneAngle u y₁ ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.2 (coneAngle_le_pi _ _), sub_le_self _ (coneAngle_nonneg _ _)⟩
  have hle := Real.strictAntiOn_cos.antitoneOn hmem
    ⟨coneAngle_nonneg _ _, coneAngle_le_pi _ _⟩ (by linarith)
  rw [Real.cos_pi_sub] at hle
  linarith

private lemma coneGeodesic_dist_sq_le {S : Type*} [MetricSpace S] (h : IsCATKappaSpace 1 S)
    (z x₁ x₂ : MetricCone S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (h.coneGeodesic x₁ x₂ t) ^ 2 ≤
      (1 - t) * dist z x₁ ^ 2 + t * dist z x₂ ^ 2 - t * (1 - t) * dist x₁ x₂ ^ 2 := by
  cases x₁ with
  | vertex =>
    cases x₂ with
    | vertex => rw [h.coneGeodesic_vertex_vertex]; simp; ring_nf; exact le_rfl
    | ray y₂ r₂ hr₂ =>
      rw [h.coneGeodesic_vertex_ray y₂ hr₂, MetricCone.dist_vertex_ray]
      cases z with
      | vertex =>
        rw [dist_comm, dist_coneGeodesicRay_vertex y₂ (mul_nonneg ht.1 hr₂.le),
          MetricCone.dist_vertex_self, MetricCone.dist_vertex_ray]
        nlinarith [ht.1, ht.2, sq_nonneg (t * r₂)]
      | ray u ρ hρ =>
        rcases eq_or_lt_of_le (mul_nonneg ht.1 hr₂.le) with h0 | hpos
        · have ht0 : t = 0 := (mul_eq_zero.1 h0.symm).resolve_right hr₂.ne'
          subst ht0; simp
        · rw [coneGeodesicRay_of_pos y₂ hpos, MetricCone.dist_ray_vertex,
            ray_ray_dist_sq u y₂ hρ hpos, ray_ray_dist_sq u y₂ hρ hr₂]
          linarith
  | ray y₁ r₁ hr₁ =>
    cases x₂ with
    | vertex =>
      rw [h.coneGeodesic_ray_vertex y₁ hr₁, MetricCone.dist_ray_vertex]
      cases z with
      | vertex =>
        rw [dist_comm, dist_coneGeodesicRay_vertex y₁ (mul_nonneg (sub_nonneg.2 ht.2) hr₁.le),
          MetricCone.dist_vertex_self, MetricCone.dist_vertex_ray]
        nlinarith [ht.1, ht.2, sq_nonneg ((1 - t) * r₁)]
      | ray u ρ hρ =>
        rcases eq_or_lt_of_le (mul_nonneg (sub_nonneg.2 ht.2) hr₁.le) with h0 | hpos
        · have ht1 : t = 1 := by linarith [(mul_eq_zero.1 h0.symm).resolve_right hr₁.ne']
          subst ht1; simp
        · rw [coneGeodesicRay_of_pos y₁ hpos, MetricCone.dist_ray_vertex,
            ray_ray_dist_sq u y₁ hρ hpos, ray_ray_dist_sq u y₁ hρ hr₁]
          linarith
    | ray y₂ r₂ hr₂ =>
      by_cases hpi : Real.pi ≤ dist y₁ y₂
      · have hca : coneAngle y₁ y₂ = Real.pi := by rw [coneAngle_def, min_eq_right hpi]
        have hd12 : dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) = r₁ + r₂ := by
          rw [MetricCone.dist_ray_ray, hca, Real.cos_pi]
          have hsq : r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * -1 = (r₁ + r₂) ^ 2 := by ring
          rw [hsq, Real.sqrt_sq (add_pos hr₁ hr₂).le]
        rw [hd12]
        have hsum_pos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
        by_cases ht0 : t ≤ r₁ / (r₁ + r₂)
        · have hrad : 0 ≤ r₁ - t * (r₁ + r₂) := by
            have := (le_div_iff₀ hsum_pos).1 ht0; linarith
          rw [h.coneGeodesic_ray_ray_of_pi_le hr₁ hr₂ hpi, ite_eq_left ht0]
          cases z with
          | vertex =>
            rw [dist_comm, dist_coneGeodesicRay_vertex y₁ hrad, MetricCone.dist_vertex_ray,
              MetricCone.dist_vertex_ray]
            nlinarith
          | ray u ρ hρ =>
            have hcos_sum := cos_coneAngle_add_nonpos_of_pi_le (u := u) hpi
            rw [ray_ray_dist_sq u y₁ hρ hr₁, ray_ray_dist_sq u y₂ hρ hr₂]
            rcases eq_or_lt_of_le hrad with h0 | hpos
            · rw [coneGeodesicRay_of_nonpos (le_of_eq h0.symm), MetricCone.dist_ray_vertex]
              have hr_eq : t * (r₁ + r₂) = r₁ := by linarith
              have hr2_eq : (1 - t) * (r₁ + r₂) = r₂ := by linarith
              have hsq_rad : (1 - t) * r₁ ^ 2 + t * r₂ ^ 2 - t * (1 - t) * (r₁ + r₂) ^ 2 = 0 := by
                nlinarith
              have hm : 0 ≤ 2 * ρ * (t * r₂) *
                  (-(Real.cos (coneAngle u y₁) + Real.cos (coneAngle u y₂))) :=
                mul_nonneg (mul_nonneg (by positivity) (mul_nonneg ht.1 hr₂.le))
                  (neg_nonneg.2 hcos_sum)
              have htr1 : (1 - t) * r₁ = t * r₂ := by linarith
              have hlin : (1 - t) * (2 * ρ * r₁ * Real.cos (coneAngle u y₁)) +
                    t * (2 * ρ * r₂ * Real.cos (coneAngle u y₂)) =
                  -(2 * ρ * (t * r₂) *
                    (-(Real.cos (coneAngle u y₁) + Real.cos (coneAngle u y₂)))) := by
                calc
                  (1 - t) * (2 * ρ * r₁ * Real.cos (coneAngle u y₁)) +
                      t * (2 * ρ * r₂ * Real.cos (coneAngle u y₂))
                      = 2 * ρ * ((1 - t) * r₁ * Real.cos (coneAngle u y₁) +
                          t * r₂ * Real.cos (coneAngle u y₂)) := by ring
                  _ = 2 * ρ * (t * r₂ * Real.cos (coneAngle u y₁) +
                          t * r₂ * Real.cos (coneAngle u y₂)) := by rw [htr1]
                  _ = -(2 * ρ * (t * r₂) *
                          (-(Real.cos (coneAngle u y₁) + Real.cos (coneAngle u y₂)))) := by ring
              linarith
            · rw [coneGeodesicRay_of_pos y₁ hpos, ray_ray_dist_sq u y₁ hρ hpos]
              have hm : 0 ≤ 2 * ρ * (t * r₂) *
                  (-(Real.cos (coneAngle u y₁) + Real.cos (coneAngle u y₂))) :=
                mul_nonneg (mul_nonneg (by positivity) (mul_nonneg ht.1 hr₂.le))
                  (neg_nonneg.2 hcos_sum)
              linarith
        · have hrad : 0 < t * (r₁ + r₂) - r₁ := by
            have := (div_lt_iff₀ hsum_pos).1 (lt_of_not_ge ht0); linarith
          rw [h.coneGeodesic_ray_ray_of_pi_le hr₁ hr₂ hpi, ite_eq_right ht0]
          cases z with
          | vertex =>
            rw [dist_comm, dist_coneGeodesicRay_vertex y₂ hrad.le, MetricCone.dist_vertex_ray,
              MetricCone.dist_vertex_ray]
            nlinarith
          | ray u ρ hρ =>
            have hcos_sum := cos_coneAngle_add_nonpos_of_pi_le (u := u) hpi
            rw [coneGeodesicRay_of_pos y₂ hrad, ray_ray_dist_sq u y₂ hρ hrad,
              ray_ray_dist_sq u y₁ hρ hr₁, ray_ray_dist_sq u y₂ hρ hr₂]
            have hm : 0 ≤ 2 * ρ * ((1 - t) * r₁) *
                (-(Real.cos (coneAngle u y₁) + Real.cos (coneAngle u y₂))) :=
              mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 ht.2) hr₁.le))
                (neg_nonneg.2 hcos_sum)
            linarith
      · push Not at hpi
        by_cases hy_eq : y₁ = y₂
        · subst hy_eq
          rw [h.coneGeodesic_ray_ray_same y₁ hr₁ hr₂, MetricCone.dist_ray_same_dir]
          have hrad : 0 < (1 - t) * r₁ + t * r₂ := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · simpa using hr₁
            · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hr₁.le, mul_pos ht0 hr₂]
          rw [coneGeodesicRay_of_pos y₁ hrad]
          cases z with
          | vertex =>
            rw [MetricCone.dist_vertex_ray, MetricCone.dist_vertex_ray, MetricCone.dist_vertex_ray]
            rw [sq_abs]; nlinarith
          | ray u ρ hρ =>
            rw [ray_ray_dist_sq u y₁ hρ hrad, ray_ray_dist_sq u y₁ hρ hr₁,
              ray_ray_dist_sq u y₁ hρ hr₂, sq_abs]
            nlinarith
        · set θ := dist y₁ y₂
          have hθ0 : 0 < θ := dist_pos.2 hy_eq
          have hD1 : edist y₁ y₂ < catKappaDiameter 1 := by
            rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
            exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).2 hpi
          rw [h.coneGeodesic_ray_ray_of_lt_pi_ne hr₁ hr₂ hpi hy_eq ht]
          have hR_sq : conePlanarRad r₁ r₂ θ t ^ 2 =
              (1 - t) * r₁ ^ 2 + t * r₂ ^ 2 -
                t * (1 - t) * (r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ) := by
            rw [conePlanarRad_def, Real.sq_sqrt (by positivity), conePlanarRad_sq_eq]; ring
          have hd12_sq : dist (MetricCone.ray y₁ r₁ hr₁) (.ray y₂ r₂ hr₂) ^ 2 =
              r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos θ := by
            rw [ray_ray_dist_sq y₁ y₂ hr₁ hr₂, coneAngle_def, min_eq_left hpi.le]
          cases z with
          | vertex =>
            rw [MetricCone.dist_vertex_ray, MetricCone.dist_vertex_ray, MetricCone.dist_vertex_ray,
              hR_sq, hd12_sq]
          | ray u ρ hρ =>
            set α := catKappaGeodesic 1 h y₁ y₂ (conePlanarPhi r₁ r₂ θ t / θ)
            set R := conePlanarRad r₁ r₂ θ t
            have hR := conePlanarRad_pos hr₁ hr₂ hθ0 hpi ht
            have hφ_mem := conePlanarPhi_mem_Icc hr₁ hr₂ hθ0 hpi ht
            have hφ_div : conePlanarPhi r₁ r₂ θ t / θ ∈ Icc (0 : ℝ) 1 :=
              ⟨div_nonneg hφ_mem.1 hθ0.le, (div_le_one hθ0).2 hφ_mem.2⟩
            have hcos_cmp := h.geodesic_cosine_inequality_coneAngle hpi
              (isGeodesicSegment_catKappaGeodesic h hD1) hφ_div (u := u)
            obtain ⟨hs0, hs1⟩ := conePlanarRad_mul_slerpCoeff hr₁ hr₂ hθ0 hpi ht
            have hcos_mul : (1 - t) * r₁ * Real.cos (coneAngle u y₁) +
                t * r₂ * Real.cos (coneAngle u y₂) ≤ R * Real.cos (coneAngle u α) := by
              have hm := mul_le_mul_of_nonneg_left hcos_cmp hR.le
              dsimp only [R] at hm ⊢
              rw [show dist y₁ y₂ = θ from rfl] at hm
              rw [mul_add, ← mul_assoc, ← mul_assoc, hs0, hs1] at hm
              exact hm
            rw [ray_ray_dist_sq u α hρ hR, ray_ray_dist_sq u y₁ hρ hr₁,
              ray_ray_dist_sq u y₂ hρ hr₂, hd12_sq, hR_sq]
            nlinarith [hρ.le]

/-- **Berestovskii's Cone Theorem**: the Euclidean metric cone `Metric.MetricCone S` over any
$\mathrm{CAT}(1)$ metric space `S` is a $\mathrm{CAT}(0)$ space. -/
theorem IsCATKappaSpace.metricCone_isCATZeroSpace {S : Type*} [MetricSpace S]
    (h : IsCATKappaSpace 1 S) : TauCeti.IsCATZeroSpace (MetricCone S) where
  toIsGeodesicSpace := h.isGeodesicSpace_metricCone
  dist_sq_le_of_dist_eq_half {x₁ x₂ m} hx hy z := by
    by_cases h12 : x₁ = x₂
    · subst h12; rw [dist_self, zero_div, dist_eq_zero] at hx; subst hx; simp
    have hm_eq : m = h.coneGeodesic x₁ x₂ (1 / 2) := by
      have hs₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hγ := concat_geodesicSegment_of_add hs₀ (by linarith [hx]) (by linarith [hy])
        (h.isGeodesicSegment_coneGeodesic x₁ m) (h.isGeodesicSegment_coneGeodesic m x₂)
      have heq := h.coneGeodesic_eq hγ (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      have hmid : h.coneGeodesic x₁ m 1 = m := (h.isGeodesicSegment_coneGeodesic x₁ m).target
      have hhalf : (if (1 / 2 : ℝ) ≤ 1 / 2 then h.coneGeodesic x₁ m ((1 / 2) / (1 / 2))
          else h.coneGeodesic m x₂ (((1 / 2) - 1 / 2) / (1 - 1 / 2))) = m := by
        simp [hmid]
      exact hhalf ▸ heq
    rw [hm_eq]
    linarith [coneGeodesic_dist_sq_le h z x₁ x₂ (t := 1 / 2) ⟨by norm_num, by norm_num⟩]

/-- For $\kappa > 0$, the $(\sqrt{\kappa})$-rescaled cone over a $\mathrm{CAT}(\kappa)$ space is
a $\mathrm{CAT}(0)$ space. -/
theorem IsCATKappaSpace.rescaledCone_isCATZeroSpace {κ : ℝ} (hκ : 0 < κ) {S : Type*}
    [MetricSpace S] (h : IsCATKappaSpace κ S) :
    TauCeti.IsCATZeroSpace (MetricCone (Rescaled (Real.sqrt κ) (Real.sqrt_pos.2 hκ) S)) := by
  have heq : κ / (Real.sqrt κ) ^ 2 = 1 := by
    rw [Real.sq_sqrt hκ.le]; exact div_self hκ.ne'
  exact (heq ▸ h.rescaled (hc := Real.sqrt_pos.2 hκ)).metricCone_isCATZeroSpace

end BerestovskiiCone

/-! ### 3. Local Geodesic Convexity, Small Balls, and Closest-Point Projection -/

section ConvexityAndProjection

/-- A subset $C \subseteq X$ is *locally $\kappa$-geodesically convex* if every constant-speed
minimizing geodesic segment joining two points of $C$ at extended distance strictly less than
$D_\kappa$ remains inside $C$. -/
def IsLocallyGeodesicallyConvex (κ : ℝ) {X : Type*} [PseudoMetricSpace X] (C : Set X) : Prop :=
  ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, edist x y < catKappaDiameter κ →
    TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C

theorem isLocallyGeodesicallyConvex_def (κ : ℝ) {X : Type*} [PseudoMetricSpace X] (C : Set X) :
    IsLocallyGeodesicallyConvex κ C =
      (∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, edist x y < catKappaDiameter κ →
        TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C) := rfl

@[grind =]
theorem isLocallyGeodesicallyConvex_iff {κ : ℝ} {X : Type*} [PseudoMetricSpace X] {C : Set X} :
    IsLocallyGeodesicallyConvex κ C ↔
      ∀ ⦃γ : ℝ → X⦄ ⦃x y : X⦄, edist x y < catKappaDiameter κ →
        TauCeti.IsGeodesicSegment γ x y → x ∈ C → y ∈ C → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := Iff.rfl

theorem IsGeodesicallyConvex.isLocallyGeodesicallyConvex {κ : ℝ} {X : Type*}
    [PseudoMetricSpace X] {C : Set X} (hC : IsGeodesicallyConvex C) :
    IsLocallyGeodesicallyConvex κ C :=
  fun _ _ _ _ hγ hx hy t ht ↦ (isGeodesicallyConvex_iff.1 hC) hγ hx hy t ht

theorem IsLocallyGeodesicallyConvex.isGeodesicallyConvex_of_isKappaDomain {κ : ℝ} {X : Type*}
    [PseudoMetricSpace X] {C : Set X} (hC : IsLocallyGeodesicallyConvex κ C)
    (hD : IsKappaDomain κ C) : IsGeodesicallyConvex C :=
  isGeodesicallyConvex_iff.2 fun _ _ _ hγ hx hy t ht ↦
    hC (hD.edist_lt_catKappaDiameter hx hy) hγ hx hy t ht

theorem IsLocallyGeodesicallyConvex.isGeodesicallyConvex_of_nonpos {κ : ℝ} (hκ : κ ≤ 0)
    {X : Type*} [PseudoMetricSpace X] {C : Set X} (hC : IsLocallyGeodesicallyConvex κ C) :
    IsGeodesicallyConvex C :=
  isGeodesicallyConvex_iff.2 fun _ x y hγ hx hy t ht ↦
    hC (by rw [catKappaDiameter_of_nonpos hκ]; exact edist_lt_top x y) hγ hx hy t ht

theorem IsLocallyGeodesicallyConvex.inter {κ : ℝ} {X : Type*} [PseudoMetricSpace X]
    {C₁ C₂ : Set X} (h₁ : IsLocallyGeodesicallyConvex κ C₁)
    (h₂ : IsLocallyGeodesicallyConvex κ C₂) :
    IsLocallyGeodesicallyConvex κ (C₁ ∩ C₂) :=
  fun _ _ _ hed hγ hx hy t ht ↦ ⟨h₁ hed hγ hx.1 hy.1 t ht, h₂ hed hγ hx.2 hy.2 t ht⟩

theorem isLocallyGeodesicallyConvex_iInter {κ : ℝ} {X : Type*} [PseudoMetricSpace X] {ι : Sort*}
    {C : ι → Set X} (hC : ∀ i, IsLocallyGeodesicallyConvex κ (C i)) :
    IsLocallyGeodesicallyConvex κ (⋂ i, C i) :=
  fun _ _ _ hed hγ hx hy t ht ↦ mem_iInter.2 fun i ↦
    hC i hed hγ (mem_iInter.1 hx i) (mem_iInter.1 hy i) t ht

private lemma slerpCoeff_sum_ge_one {c t : ℝ} (hc0 : 0 < c) (hc1 : c < Real.pi)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    1 ≤ slerpCoeff₀ c t + slerpCoeff₁ c t := by
  have hsn : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc0 hc1
  rw [slerpCoeff₀_eq_sin_div hc0.ne', slerpCoeff₁_eq_sin_div hc0.ne', ← add_div,
    one_le_div hsn]
  have hsum := Real.sin_add_sin ((1 - t) * c) (t * c)
  have h1 : (((1 - t) * c + t * c) / 2) = c / 2 := by ring
  have h2 : (((1 - t) * c - t * c) / 2) = (1 / 2 - t) * c := by ring
  rw [h1, h2] at hsum
  have hsin_half : 0 ≤ Real.sin (c / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hc0.le zero_le_two) (by linarith [Real.pi_pos])
  have hcos_le : Real.cos (c / 2) ≤ Real.cos ((1 / 2 - t) * c) := by
    have habs : |(1 / 2 - t) * c| ≤ c / 2 := by
      have h12 : |1 / 2 - t| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
      rw [abs_mul, abs_of_nonneg hc0.le]
      nlinarith [hc0]
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (by linarith [hc1])⟩
      ⟨div_nonneg hc0.le zero_le_two, by linarith [hc1]⟩ habs
    rwa [Real.cos_abs] at hle
  have h2s : Real.sin c = 2 * Real.sin (c / 2) * Real.cos (c / 2) := by
    simpa [mul_div_cancel₀ c (by norm_num : (2 : ℝ) ≠ 0)] using Real.sin_two_mul (c / 2)
  rw [hsum, h2s]
  nlinarith

/-- Closed balls of `IsKappaDomainRadius κ R` (i.e., any radius when $\kappa \le 0$ and
$R < \pi / (2 \sqrt{\kappa})$ when $\kappa > 0$) are geodesically convex in a $\mathrm{CAT}(\kappa)$
space. -/
theorem IsCATKappaSpace.isGeodesicallyConvex_closedBall {κ R : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (o : X) (hR : IsKappaDomainRadius κ R) :
    IsGeodesicallyConvex (closedBall o R) := by
  rw [isGeodesicallyConvex_iff]
  intro γ y z hγ hy hz t ht
  rw [mem_closedBall'] at hy hz ⊢
  rcases le_or_gt κ 0 with hκ | hκ
  · have hsq := h.geodesic_cosine_inequality_of_nonpos hκ (x := o) hγ ht
    have hbd : dist o (γ t) ^ 2 ≤ R ^ 2 := by
      have h1 : (1 - t) * dist o y ^ 2 ≤ (1 - t) * R ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [dist_nonneg (x := o) (y := y)]) hy)
          (sub_nonneg.2 ht.2)
      have h2 : t * dist o z ^ 2 ≤ t * R ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [dist_nonneg (x := o) (y := z)]) hz) ht.1
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2), sq_nonneg (dist y z)]
    have hR0 : 0 ≤ R := dist_nonneg.trans hy
    nlinarith
  · by_cases hyz : y = z
    · subst hyz
      have hγt : γ t = y := (dist_eq_zero.1 (by simpa using hγ.dist_source_apply ht)).symm
      rwa [hγt]
    set r := Real.sqrt κ
    have hr : 0 < r := Real.sqrt_pos.2 hκ
    have hR0 : 0 ≤ R := dist_nonneg.trans hy
    have hR_lt : r * R < Real.pi / 2 := by
      have hR2 := (isKappaDomainRadius_iff.1 hR).2 hκ
      rw [← lt_div_iff₀' hr, div_div]; exact hR2
    have hcos_ge := h.geodesic_cosine_inequality_of_pos hκ hR (mem_closedBall_self hR0)
      (mem_closedBall'.2 hy) (mem_closedBall'.2 hz) hγ ht
    have hc0 : 0 < r * dist y z := mul_pos hr (dist_pos.2 hyz)
    have hc1 : r * dist y z < Real.pi := by
      have htri := dist_triangle y o z
      rw [dist_comm y o] at htri
      have hyz_le : dist y z ≤ 2 * R := by linarith
      nlinarith [Real.pi_pos]
    have hcos_R : 0 < Real.cos (r * R) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hr.le hR0, Real.pi_pos], hR_lt⟩
    have hy_pi : r * dist o y ≤ Real.pi := by
      have hmul := mul_le_mul_of_nonneg_left hy hr.le
      linarith [Real.pi_pos]
    have hz_pi : r * dist o z ≤ Real.pi := by
      have hmul := mul_le_mul_of_nonneg_left hz hr.le
      linarith [Real.pi_pos]
    have hcos_y : Real.cos (r * R) ≤ Real.cos (r * dist o y) :=
      Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg hr.le dist_nonneg, hy_pi⟩
        ⟨mul_nonneg hr.le hR0, by linarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left hy hr.le)
    have hcos_z : Real.cos (r * R) ≤ Real.cos (r * dist o z) :=
      Real.strictAntiOn_cos.antitoneOn ⟨mul_nonneg hr.le dist_nonneg, hz_pi⟩
        ⟨mul_nonneg hr.le hR0, by linarith [Real.pi_pos]⟩ (mul_le_mul_of_nonneg_left hz hr.le)
    have hs0 : 0 ≤ slerpCoeff₀ (r * dist y z) t := by
      rw [slerpCoeff₀_eq_sin_div hc0.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (sub_nonneg.2 ht.2) hc0.le)
        ((mul_le_of_le_one_left hc0.le (sub_le_self 1 ht.1)).trans hc1.le))
        (Real.sin_pos_of_pos_of_lt_pi hc0 hc1).le
    have hs1 : 0 ≤ slerpCoeff₁ (r * dist y z) t := by
      rw [slerpCoeff₁_eq_sin_div hc0.ne']
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.1 hc0.le)
        ((mul_le_of_le_one_left hc0.le ht.2).trans hc1.le))
        (Real.sin_pos_of_pos_of_lt_pi hc0 hc1).le
    have hcomb : Real.cos (r * R) ≤ Real.cos (r * dist o (γ t)) := by
      have h1 : (slerpCoeff₀ (r * dist y z) t + slerpCoeff₁ (r * dist y z) t) * Real.cos (r * R) ≤
          slerpCoeff₀ (r * dist y z) t * Real.cos (r * dist o y) +
            slerpCoeff₁ (r * dist y z) t * Real.cos (r * dist o z) := by
        nlinarith
      have h2 : Real.cos (r * R) ≤
          (slerpCoeff₀ (r * dist y z) t + slerpCoeff₁ (r * dist y z) t) * Real.cos (r * R) := by
        nlinarith [slerpCoeff_sum_ge_one hc0 hc1 ht]
      linarith
    have hgt_lt : r * dist o (γ t) < Real.pi := by
      have htri1 : dist o (γ t) ≤ dist o y + t * dist y z := by
        have := dist_triangle o y (γ t); rwa [hγ.dist_source_apply ht] at this
      have htri2 : dist o (γ t) ≤ dist o z + (1 - t) * dist y z := by
        have := dist_triangle o z (γ t); rwa [dist_comm z (γ t), hγ.dist_apply_target ht] at this
      have hyz_le : dist y z ≤ 2 * R := by
        have := dist_triangle y o z; rw [dist_comm y o] at this; linarith
      have hd_le : dist o (γ t) ≤ 2 * R := by
        rcases le_total t (1 / 2) with ht12 | ht12
        · linarith
        · linarith
      nlinarith
    have hle_mul : r * dist o (γ t) ≤ r * R := by
      by_contra hlt; push Not at hlt
      have hanti := Real.strictAntiOn_cos ⟨mul_nonneg hr.le hR0, by linarith [Real.pi_pos]⟩
        ⟨mul_nonneg hr.le dist_nonneg, hgt_lt.le⟩ hlt
      linarith
    exact le_of_mul_le_mul_left hle_mul hr

/-- Open balls of radius $R$ (any $R$ when $\kappa \le 0$, and $R \le \pi / (2 \sqrt{\kappa})$
when $\kappa > 0$) are geodesically convex in a $\mathrm{CAT}(\kappa)$ space. -/
theorem IsCATKappaSpace.isGeodesicallyConvex_ball {κ R : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) (o : X) (hR : 0 < κ → R ≤ Real.pi / (2 * Real.sqrt κ)) :
    IsGeodesicallyConvex (ball o R) := by
  rw [isGeodesicallyConvex_iff]
  intro γ y z hγ hy hz t ht
  rw [mem_ball'] at hy hz ⊢
  set R' := max (dist o y) (dist o z)
  have hR' : IsKappaDomainRadius κ R' := by
    rw [isKappaDomainRadius_iff]
    exact ⟨le_max_of_le_left dist_nonneg, fun hκ ↦ (max_lt hy hz).trans_le (hR hκ)⟩
  have hconv := isGeodesicallyConvex_iff.1 (h.isGeodesicallyConvex_closedBall o hR')
  have hmem := hconv hγ (mem_closedBall'.2 (le_max_left _ _))
    (mem_closedBall'.2 (le_max_right _ _)) t ht
  exact (mem_closedBall'.1 hmem).trans_lt (max_lt hy hz)

private lemma infDist_add_inv_succ_lt {X : Type*} [PseudoMetricSpace X] {C : Set X}
    (hC : C.Nonempty) (x : X) (n : ℕ) :
    ∃ c ∈ C, dist x c < infDist x C + 1 / (n + 1 : ℝ) :=
  (infDist_lt_iff hC).1 (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)))

private lemma cos_midpoint_le_of_pos {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {x c₁ c₂ m : X}
    (h1 : dist x c₁ < Real.pi / (2 * Real.sqrt κ))
    (h2 : dist x c₂ < Real.pi / (2 * Real.sqrt κ))
    {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ c₁ c₂) (hm : m = γ (1 / 2)) :
    Real.cos (Real.sqrt κ * dist x c₁) + Real.cos (Real.sqrt κ * dist x c₂) ≤
      2 * Real.cos (Real.sqrt κ * dist c₁ c₂ / 2) * Real.cos (Real.sqrt κ * dist x m) := by
  set r := Real.sqrt κ
  have hr : 0 < r := Real.sqrt_pos.2 hκ
  have hperim : edist x c₁ + edist x c₂ + edist c₁ c₂ < 2 * catKappaDiameter κ := by
    rw [edist_sum_lt_two_mul_catKappaDiameter_iff]
    intro _
    have htri := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    have h1' : r * dist x c₁ < Real.pi / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    have h2' : r * dist x c₂ < Real.pi / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    have hsum : r * (dist x c₁ + dist x c₂ + dist c₁ c₂) < 2 * Real.pi := by nlinarith
    rw [lt_div_iff₀ hr]; linarith
  have hcmp := h.geodesic_cosine_inequality_of_pos_of_edist_sum_lt hκ hγ hperim
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← hm] at hcmp
  by_cases hc : c₁ = c₂
  · subst hc
    have hmc : m = c₁ := by
      have hs := hγ.dist_source_apply (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      rw [← hm, dist_self, mul_zero] at hs
      exact (dist_eq_zero.1 hs).symm
    rw [hmc, dist_self, mul_zero, zero_div, Real.cos_zero, mul_one]; ring_nf; exact le_rfl
  have hℓ_pos : 0 < r * dist c₁ c₂ := mul_pos hr (dist_pos.2 hc)
  have hℓ_lt : r * dist c₁ c₂ < Real.pi := by
    have htri := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    have h1' : r * dist x c₁ < Real.pi / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    have h2' : r * dist x c₂ < Real.pi / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    nlinarith
  have hcos_half_pos : 0 < Real.cos (r * dist c₁ c₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hℓ_pos, Real.pi_pos], by linarith⟩
  have hsinc_eq : slerpCoeff₀ (r * dist c₁ c₂) (1 / 2) =
      1 / (2 * Real.cos (r * dist c₁ c₂ / 2)) := by
    rw [slerpCoeff₀_eq_sin_div hℓ_pos.ne']
    have h12 : (1 - (1 / 2 : ℝ)) * (r * dist c₁ c₂) = r * dist c₁ c₂ / 2 := by ring
    have h2s : Real.sin (r * dist c₁ c₂) =
        2 * Real.sin (r * dist c₁ c₂ / 2) * Real.cos (r * dist c₁ c₂ / 2) := by
      simpa [mul_div_cancel₀ (r * dist c₁ c₂) (by norm_num : (2 : ℝ) ≠ 0)] using
        Real.sin_two_mul (r * dist c₁ c₂ / 2)
    have hsn_half : Real.sin (r * dist c₁ c₂ / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (half_pos hℓ_pos) (by linarith)).ne'
    rw [h12, h2s]
    field_simp [hsn_half, hcos_half_pos.ne']
  have hsinc_eq1 : slerpCoeff₁ (r * dist c₁ c₂) (1 / 2) =
      1 / (2 * Real.cos (r * dist c₁ c₂ / 2)) := by
    rw [← hsinc_eq, slerpCoeff₀_eq_sin_div hℓ_pos.ne', slerpCoeff₁_eq_sin_div hℓ_pos.ne']
    congr 2; ring
  have hcmp' : slerpCoeff₀ (r * dist c₁ c₂) (1 / 2) * Real.cos (r * dist x c₁) +
      slerpCoeff₁ (r * dist c₁ c₂) (1 / 2) * Real.cos (r * dist x c₂) ≤
      Real.cos (r * dist x m) := hcmp
  rw [hsinc_eq, hsinc_eq1, one_div, ← mul_add, inv_mul_eq_div,
    div_le_iff₀ (mul_pos two_pos hcos_half_pos)] at hcmp'
  linarith

private lemma dist_lt_of_cos_midpoint_bound {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {C : Set X} (hC_conv : IsLocallyGeodesicallyConvex κ C)
    {x₀ c₁ c₂ : X} (hc₁C : c₁ ∈ C) (hc₂C : c₂ ∈ C)
    (hd₀_lt : infDist x₀ C < Real.pi / (2 * Real.sqrt κ))
    (h1 : dist x₀ c₁ < Real.pi / (2 * Real.sqrt κ))
    (h2 : dist x₀ c₂ < Real.pi / (2 * Real.sqrt κ)) {ε' : ℝ} (hε'0 : 0 < ε')
    (hε'_le : ε' ≤ Real.pi / Real.sqrt κ)
    (hcos : 2 * Real.cos (Real.sqrt κ * infDist x₀ C) * Real.cos (Real.sqrt κ * ε' / 2) <
      Real.cos (Real.sqrt κ * dist x₀ c₁) + Real.cos (Real.sqrt κ * dist x₀ c₂)) :
    dist c₁ c₂ < ε' := by
  set r := Real.sqrt κ
  have hr : 0 < r := Real.sqrt_pos.2 hκ
  set d₀ := infDist x₀ C
  have hed₁₂ : edist c₁ c₂ < catKappaDiameter κ := by
    rw [catKappaDiameter_of_pos hκ, edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos hr)).2 ?_
    have htri := dist_triangle c₁ x₀ c₂; rw [dist_comm c₁ x₀] at htri
    have hpi_sum : Real.pi / (2 * r) + Real.pi / (2 * r) = Real.pi / r := by ring
    linarith
  obtain ⟨γ, hγ⟩ := h.2.1 c₁ c₂ hed₁₂
  have hmC : γ (1 / 2) ∈ C :=
    hC_conv hed₁₂ hγ hc₁C hc₂C (1 / 2) ⟨by norm_num, by norm_num⟩
  have hcos_mid := cos_midpoint_le_of_pos hκ h h1 h2 hγ rfl
  have hdm : d₀ ≤ dist x₀ (γ (1 / 2)) := infDist_le_dist_of_mem hmC
  have hlt_pi : r * dist x₀ (γ (1 / 2)) < Real.pi := by
    have htri := dist_triangle x₀ c₁ (γ (1 / 2))
    rw [hγ.dist_source_apply ⟨by norm_num, by norm_num⟩] at htri
    have htri2 := dist_triangle c₁ x₀ c₂; rw [dist_comm c₁ x₀] at htri2
    have h1' : r * dist x₀ c₁ < Real.pi / 2 := by rw [lt_div_iff₀ (by positivity)] at h1; linarith
    have h2' : r * dist x₀ c₂ < Real.pi / 2 := by rw [lt_div_iff₀ (by positivity)] at h2; linarith
    nlinarith
  have hd₀_pi : r * d₀ < Real.pi / 2 := by rw [lt_div_iff₀ (by positivity)] at hd₀_lt; linarith
  have hcos_dm : Real.cos (r * dist x₀ (γ (1 / 2))) ≤ Real.cos (r * d₀) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hr.le infDist_nonneg, by linarith [Real.pi_pos]⟩
      ⟨mul_nonneg hr.le dist_nonneg, hlt_pi.le⟩ (mul_le_mul_of_nonneg_left hdm hr.le)
  have h12_lt : r * dist c₁ c₂ < Real.pi :=
    (lt_div_iff₀' hr).1 (edist_lt_catKappaDiameter_iff.1 hed₁₂ hκ)
  have hcos_half_nn : 0 ≤ Real.cos (r * dist c₁ c₂ / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [mul_nonneg hr.le (dist_nonneg (x := c₁) (y := c₂)), Real.pi_pos], by linarith⟩
  have hcos_gt : Real.cos (r * ε' / 2) < Real.cos (r * dist c₁ c₂ / 2) := by
    have hm := mul_le_mul_of_nonneg_left hcos_dm (mul_nonneg zero_le_two hcos_half_nn)
    have hcos_d₀_pos : 0 < Real.cos (r * d₀) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hr.le (infDist_nonneg (x := x₀) (s := C)),
        Real.pi_pos], hd₀_pi⟩
    nlinarith
  have hlt_arg : r * dist c₁ c₂ / 2 < r * ε' / 2 := by
    by_contra hge; push Not at hge
    have hε_pi : r * ε' ≤ Real.pi := by rwa [← le_div_iff₀' hr]
    have h12_1 : r * ε' / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    have h12_2 : r * dist c₁ c₂ / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, h12_1⟩ ⟨by positivity, h12_2⟩ hge
    linarith
  nlinarith

/-- **Existence and uniqueness of closest-point projections** onto nonempty closed locally
geodesically convex subsets of a $\mathrm{CAT}(\kappa)$ space, unconditionally for $\kappa \le 0$
and whenever `infDist x C < Real.pi / (2 * Real.sqrt κ)` for $\kappa > 0$. -/
theorem existsUnique_catKappaProj {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) {x : X}
    (hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)) :
    ∃! p : X, p ∈ C ∧ ∀ c ∈ C, dist x p ≤ dist x c := by
  have : CompleteSpace X := h.1
  rcases le_or_gt κ 0 with hκ | hκ
  · let : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
    have hC_conv0 : IsGeodesicallyConvex C := hC_conv.isGeodesicallyConvex_of_nonpos hκ
    exact existsUnique_catZeroProj hC_ne hC_cl.isComplete hC_conv0 x
  set r := Real.sqrt κ
  have hr : 0 < r := Real.sqrt_pos.2 hκ
  set d := infDist x C
  have hd_lt : d < Real.pi / (2 * r) := hx hκ
  have hcos_d_pos : 0 < Real.cos (r * d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hr.le (infDist_nonneg (x := x) (s := C)),
      Real.pi_pos], by rw [lt_div_iff₀ (by positivity)] at hd_lt; linarith⟩
  have hchoose (n : ℕ) : ∃ c ∈ C, dist x c < d + 1 / (n + 1 : ℝ) :=
    infDist_add_inv_succ_lt hC_ne x n
  choose u huC hud using hchoose
  have hu_lim : Tendsto (fun n ↦ dist x (u n)) atTop (𝓝 d) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ infDist_le_dist_of_mem (huC n)) (fun n ↦ (hud n).le)
    simpa only [add_zero] using
      (tendsto_const_nhds (x := d)).add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hu_lim) ((Real.pi / (2 * r) - d) / 2)
    (half_pos (sub_pos.2 hd_lt))
  have hu_bd : ∀ n ≥ N₀, dist x (u n) < Real.pi / (2 * r) := fun n hn ↦ by
    linarith [(abs_lt.1 (by simpa [Real.dist_eq] using hN₀ n hn)).2]
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set ε' := min ε (Real.pi / r)
    have hε' : 0 < ε' := lt_min hε (div_pos Real.pi_pos hr)
    have hcos_lt1 : Real.cos (r * ε' / 2) < 1 := by
      have hε_le : ε' ≤ Real.pi / r := min_le_right _ _
      have hε_pi : r * ε' ≤ Real.pi := by rwa [← le_div_iff₀' hr]
      have h_half : r * ε' / 2 ≤ Real.pi := by linarith [Real.pi_pos]
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, h_half⟩
        (by positivity)
    set η := Real.cos (r * d) * (1 - Real.cos (r * ε' / 2))
    have hcos_lim : Tendsto (fun n ↦ Real.cos (r * dist x (u n))) atTop (𝓝 (Real.cos (r * d))) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
        hu_lim
    obtain ⟨N₁, hN₁⟩ :=
      (Metric.tendsto_atTop.1 hcos_lim) η (mul_pos hcos_d_pos (sub_pos.2 hcos_lt1))
    refine ⟨max N₀ N₁, fun j hj k hk ↦ (dist_lt_of_cos_midpoint_bound hκ h hC_conv (huC j)
      (huC k) hd_lt (hu_bd j (le_of_max_le_left hj)) (hu_bd k (le_of_max_le_left hk)) hε'
      (min_le_right _ _) ?_).trans_le (min_le_left _ _)⟩
    have hj1 := abs_lt.1 (by simpa [Real.dist_eq] using hN₁ j (le_of_max_le_right hj))
    have hk1 := abs_lt.1 (by simpa [Real.dist_eq] using hN₁ k (le_of_max_le_right hk))
    linarith
  obtain ⟨p, hpC, hup⟩ := cauchySeq_tendsto_of_isComplete hC_cl.isComplete huC hu_cauchy
  have hdist_lim : Tendsto (fun n ↦ dist x (u n)) atTop (𝓝 (dist x p)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hup
  have hxp_eq : dist x p = d := tendsto_nhds_unique hdist_lim hu_lim
  have hp_min : ∀ c ∈ C, dist x p ≤ dist x c := fun c hc ↦ hxp_eq ▸ infDist_le_dist_of_mem hc
  refine ⟨p, ⟨hpC, hp_min⟩, ?_⟩
  rintro q ⟨hqC, hq_min⟩
  have hxq_eq : dist x q = d := le_antisymm (hxp_eq ▸ hq_min p hpC) (infDist_le_dist_of_mem hqC)
  have hle0 : dist p q ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    set ε' := min ε (Real.pi / r)
    have hε' : 0 < ε' := lt_min hε (div_pos Real.pi_pos hr)
    have hcos_lt1 : Real.cos (r * ε' / 2) < 1 := by
      have hε_le : ε' ≤ Real.pi / r := min_le_right _ _
      have hε_pi : r * ε' ≤ Real.pi := by rwa [← le_div_iff₀' hr]
      have h_half : r * ε' / 2 ≤ Real.pi := by linarith [Real.pi_pos]
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, h_half⟩
        (by positivity)
    exact ((dist_lt_of_cos_midpoint_bound hκ h hC_conv hpC hqC hd_lt (hxp_eq ▸ hd_lt)
      (hxq_eq ▸ hd_lt) hε' (min_le_right _ _)
      (by rw [hxp_eq, hxq_eq]; nlinarith)).trans_le (min_le_left _ _)).le
  exact (dist_le_zero.1 hle0).symm

/-- Closest-point projection `Metric.catKappaProj κ h hC_ne hC_cl hC_conv x` of `x : X` onto a
nonempty closed locally $\kappa$-geodesically convex set `C`, defaulting to `hC_ne.some` when
$\kappa > 0$ and `Real.pi / (2 * Real.sqrt κ) ≤ Metric.infDist x C`. -/
noncomputable def catKappaProj (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) (x : X) : X :=
  @dite _ (0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)) (Classical.propDecidable _)
    (fun hx ↦ (existsUnique_catKappaProj h hC_ne hC_cl hC_conv hx).choose)
    (fun _ ↦ hC_ne.some)

theorem catKappaProj_def (κ : ℝ) {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) (x : X) :
    catKappaProj κ h hC_ne hC_cl hC_conv x =
      @dite _ (0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)) (Classical.propDecidable _)
        (fun hx ↦ (existsUnique_catKappaProj h hC_ne hC_cl hC_conv hx).choose)
        (fun _ ↦ hC_ne.some) := rfl

/-- `Metric.catKappaProj` always lands inside `C`. -/
theorem catKappaProj_mem {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) (x : X) :
    catKappaProj κ h hC_ne hC_cl hC_conv x ∈ C := by
  rw [catKappaProj_def]
  by_cases hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)
  · rw [dite_eq_left hx]
    exact (existsUnique_catKappaProj h hC_ne hC_cl hC_conv hx).choose_spec.1.1
  · rw [dite_eq_right hx]
    exact hC_ne.some_mem

/-- Every point $c \in C$ is at least as far from $x$ as `Metric.catKappaProj` whenever `x` lies in
the projection domain. -/
theorem dist_catKappaProj_le {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) {x : X}
    (hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)) {c : X} (hc : c ∈ C) :
    dist x (catKappaProj κ h hC_ne hC_cl hC_conv x) ≤ dist x c := by
  rw [catKappaProj_def, dite_eq_left hx]
  exact (existsUnique_catKappaProj h hC_ne hC_cl hC_conv hx).choose_spec.1.2 c hc

/-- Any minimizer $p \in C$ of distance to $x$ equals `Metric.catKappaProj`. -/
theorem eq_catKappaProj_of_dist_le {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) {x p : X}
    (hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)) (hpC : p ∈ C)
    (hmin : ∀ c ∈ C, dist x p ≤ dist x c) :
    p = catKappaProj κ h hC_ne hC_cl hC_conv x := by
  rw [catKappaProj_def, dite_eq_left hx]
  exact (existsUnique_catKappaProj h hC_ne hC_cl hC_conv hx).choose_spec.2 p ⟨hpC, hmin⟩

/-- The distance from $x$ to `Metric.catKappaProj` equals `Metric.infDist x C`. -/
theorem dist_catKappaProj_eq_infDist {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) {x : X}
    (hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)) :
    dist x (catKappaProj κ h hC_ne hC_cl hC_conv x) = infDist x C :=
  le_antisymm
    ((le_infDist hC_ne).2 fun _ hc ↦ dist_catKappaProj_le h hC_ne hC_cl hC_conv hx hc)
    (infDist_le_dist_of_mem (catKappaProj_mem h hC_ne hC_cl hC_conv x))

/-- `Metric.catKappaProj` fixes every point of `C`. -/
@[simp, grind =]
theorem catKappaProj_eq_self {κ : ℝ} {X : Type*} [MetricSpace X] (h : IsCATKappaSpace κ X)
    {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) {x : X} (hxC : x ∈ C) :
    catKappaProj κ h hC_ne hC_cl hC_conv x = x := by
  have hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ) := fun hκ ↦ by
    rw [infDist_zero_of_mem hxC]
    exact div_pos Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.2 hκ))
  exact (eq_catKappaProj_of_dist_le h hC_ne hC_cl hC_conv hx hxC fun _ _ ↦ by simp).symm

/-- **Variational angle inequality for `Metric.catKappaProj`**: for $x \notin C$ in the
projection domain with projection $p = \pi_C(x)$, and every $y \in C \setminus \{p\}$ at
distance strictly less than $D_\kappa$ from $p$, the hinge angle satisfies
$\angle_p(y, x) \ge \pi / 2$. -/
theorem pi_div_two_le_catKappaAngle_catKappaProj {κ : ℝ} {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) {x : X}
    (hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ)) (hxC : x ∉ C) {y : X}
    (hyC : y ∈ C) (hy_ne : y ≠ catKappaProj κ h hC_ne hC_cl hC_conv x)
    (hpy : edist (catKappaProj κ h hC_ne hC_cl hC_conv x) y < catKappaDiameter κ) :
    Real.pi / 2 ≤ catKappaAngle κ h (catKappaProj κ h hC_ne hC_cl hC_conv x) y x := by
  set p := catKappaProj κ h hC_ne hC_cl hC_conv x
  have hpC : p ∈ C := catKappaProj_mem h hC_ne hC_cl hC_conv x
  have hpx_ne : x ≠ p := fun heq ↦ hxC (heq ▸ hpC)
  have hpx_dom : edist p x < catKappaDiameter κ := by
    rcases le_or_gt κ 0 with hκ | hκ
    · rw [catKappaDiameter_of_nonpos hκ]; exact edist_lt_top _ _
    · rw [catKappaDiameter_of_pos hκ, edist_dist, dist_comm p x,
        dist_catKappaProj_eq_infDist h hC_ne hC_cl hC_conv hx]
      refine (ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos (Real.sqrt_pos.2 hκ))).2 ?_
      have h1 := hx hκ
      have h2 : Real.pi / (2 * Real.sqrt κ) < Real.pi / Real.sqrt κ := by
        rw [div_lt_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 hκ)) (Real.sqrt_pos.2 hκ)]
        nlinarith [Real.pi_pos, Real.sqrt_pos.2 hκ]
      exact h1.trans h2
  set γ := catKappaGeodesic κ h p y
  set σ := catKappaGeodesic κ h p x
  have hγ := isGeodesicSegment_catKappaGeodesic h hpy
  have hσ := isGeodesicSegment_catKappaGeodesic h hpx_dom
  have hdist_mono : ∀ (s t : ℝ), s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist p (σ s) ≤ dist (γ t) (σ s) := fun s t hs ht ↦ by
    have hγt : γ t ∈ C := hC_conv hpy hγ hpC hyC t ht
    have hmin : dist x p ≤ dist x (γ t) := dist_catKappaProj_le h hC_ne hC_cl hC_conv hx hγt
    have htri := dist_triangle (γ t) (σ s) x
    have hseg : dist p (σ s) + dist (σ s) x = dist p x := by
      rw [hσ.dist_source_apply hs, hσ.dist_apply_target hs]; ring
    rw [dist_comm x p] at hmin
    rw [dist_comm (γ t) x] at htri
    linarith
  have hcos_le : Real.cos (catKappaAngle κ h p y x) ≤ 0 := by
    let u : ℕ → ℝ × ℝ := fun n ↦ (1 / ((n : ℝ) + 2) ^ 2, 1 / ((n : ℝ) + 2))
    have hu_mem : ∀ n : ℕ, u n ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun n ↦ by
      have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
      · rw [div_lt_one (by positivity)]; nlinarith
      · rw [div_lt_one (by positivity)]; linarith
    have hu_lim : Tendsto u atTop (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      exact (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun n ↦ (hu_mem n).1.1⟩).prodMk
        (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun n ↦ (hu_mem n).2.1⟩)
    have hlim_ang := ((h.hasAlexandrovAngle p y x).tendsto_alexandrovAngle).comp hu_lim
    have hlim_cos : Tendsto (fun n ↦ Real.cos (comparisonAngle (γ 0) (γ (u n).1) (σ (u n).2)))
        atTop (𝓝 (Real.cos (catKappaAngle κ h p y x))) :=
      Real.continuous_cos.continuousAt.tendsto.comp hlim_ang
    have hbound : ∀ n : ℕ,
        Real.cos (comparisonAngle (γ 0) (γ (u n).1) (σ (u n).2)) ≤
          (dist p y / (2 * dist p x)) / ((n : ℝ) + 2) := fun n ↦ by
      have hn := hu_mem n
      have h1I : (u n).1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hn.1
      have h2I : (u n).2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hn.2
      dsimp only [γ, σ]
      rw [hγ.source, cos_comparisonAngle, comparisonCos_def]
      have hle : dist p (σ (u n).2) ≤ dist (γ (u n).1) (σ (u n).2) := hdist_mono _ _ h2I h1I
      have hsq_le : dist p (σ (u n).2) ^ 2 - dist (γ (u n).1) (σ (u n).2) ^ 2 ≤ 0 := by
        nlinarith [dist_nonneg (x := p) (y := σ (u n).2)]
      have hden_pos : 0 < 2 * dist p (γ (u n).1) * dist p (σ (u n).2) := by
        rw [hγ.dist_source_apply h1I, hσ.dist_source_apply h2I]
        exact mul_pos (mul_pos two_pos (mul_pos hn.1.1 (dist_pos.2 hy_ne.symm)))
          (mul_pos hn.2.1 (dist_pos.2 hpx_ne.symm))
      have hnum_le : dist p (γ (u n).1) ^ 2 + dist p (σ (u n).2) ^ 2 -
          dist (γ (u n).1) (σ (u n).2) ^ 2 ≤ dist p (γ (u n).1) ^ 2 := by linarith
      calc
        (dist p (γ (u n).1) ^ 2 + dist p (σ (u n).2) ^ 2 -
            dist (γ (u n).1) (σ (u n).2) ^ 2) /
            (2 * dist p (γ (u n).1) * dist p (σ (u n).2))
            ≤ dist p (γ (u n).1) ^ 2 / (2 * dist p (γ (u n).1) * dist p (σ (u n).2)) :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
        _ = dist p (γ (u n).1) / (2 * dist p (σ (u n).2)) := by
          have hd_ne : dist p (γ (u n).1) ≠ 0 := by
            rw [hγ.dist_source_apply h1I]; exact (mul_pos hn.1.1 (dist_pos.2 hy_ne.symm)).ne'
          field_simp [hd_ne]
        _ = (dist p y / (2 * dist p x)) / ((n : ℝ) + 2) := by
          rw [hγ.dist_source_apply h1I, hσ.dist_source_apply h2I]
          dsimp only [u]
          have hpx_pos : dist p x ≠ 0 := (dist_pos.2 hpx_ne.symm).ne'
          have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hpx_pos, hn2]
    have hlim_rhs : Tendsto (fun n : ℕ ↦ (dist p y / (2 * dist p x)) / ((n : ℝ) + 2))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hlim_cos hlim_rhs (Eventually.of_forall hbound)
  by_contra hlt; push Not at hlt
  have hcos_pos : 0 < Real.cos (catKappaAngle κ h p y x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [catKappaAngle_nonneg κ h p y x, Real.pi_pos], hlt⟩
  linarith

/-- For $\kappa \le 0$, `Metric.catKappaProj` agrees with `Metric.catZeroProj` and is
$1$-Lipschitz. -/
theorem catKappaProj_eq_catZeroProj_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsGeodesicallyConvex C) (x : X) :
    let : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
    have : CompleteSpace X := h.1
    catKappaProj κ h hC_ne hC_cl hC_conv.isLocallyGeodesicallyConvex x =
      catZeroProj hC_ne hC_cl.isComplete hC_conv x := by
  let : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
  have : CompleteSpace X := h.1
  have hx : 0 < κ → infDist x C < Real.pi / (2 * Real.sqrt κ) := fun hpos ↦
    absurd hpos (not_lt.2 hκ)
  exact (eq_catKappaProj_of_dist_le h hC_ne hC_cl hC_conv.isLocallyGeodesicallyConvex hx
    (catZeroProj_mem hC_ne hC_cl.isComplete hC_conv x)
    fun c hc ↦ dist_catZeroProj_le hC_ne hC_cl.isComplete hC_conv x hc).symm

/-- For $\kappa \le 0$, `Metric.catKappaProj` is $1$-Lipschitz. -/
theorem lipschitzWith_one_catKappaProj_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) :
    LipschitzWith 1 (catKappaProj κ h hC_ne hC_cl hC_conv) := by
  let : TauCeti.IsCATZeroSpace X := h.isCATZeroSpace_of_nonpos hκ
  have : CompleteSpace X := h.1
  have hconv0 : IsGeodesicallyConvex C := hC_conv.isGeodesicallyConvex_of_nonpos hκ
  have hfun : catKappaProj κ h hC_ne hC_cl hC_conv =
      catZeroProj hC_ne hC_cl.isComplete hconv0 := by
    ext x
    exact catKappaProj_eq_catZeroProj_of_nonpos hκ h hC_ne hC_cl hconv0 x
  rw [hfun]
  exact lipschitzWith_one_catZeroProj hC_ne hC_cl.isComplete hconv0

/-- For $\kappa > 0$, `Metric.catKappaProj` is continuous on the open set
$\{x \in X \mid d(x, C) < \pi / (2 \sqrt{\kappa})\}$. -/
theorem continuousOn_catKappaProj_of_pos {κ : ℝ} (hκ : 0 < κ) {X : Type*} [MetricSpace X]
    (h : IsCATKappaSpace κ X) {C : Set X} (hC_ne : C.Nonempty) (hC_cl : IsClosed C)
    (hC_conv : IsLocallyGeodesicallyConvex κ C) :
    ContinuousOn (catKappaProj κ h hC_ne hC_cl hC_conv)
      {x : X | infDist x C < Real.pi / (2 * Real.sqrt κ)} := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  set r := Real.sqrt κ
  have hr : 0 < r := Real.sqrt_pos.2 hκ
  set p₀ := catKappaProj κ h hC_ne hC_cl hC_conv x₀
  set d₀ := infDist x₀ C
  have hd₀_lt : d₀ < Real.pi / (2 * r) := hx₀
  have hcos_d₀_pos : 0 < Real.cos (r * d₀) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hr.le (infDist_nonneg (x := x₀) (s := C)),
      Real.pi_pos], by rw [lt_div_iff₀ (by positivity)] at hd₀_lt; linarith⟩
  set ε' := min ε (Real.pi / r)
  have hε' : 0 < ε' := lt_min hε (div_pos Real.pi_pos hr)
  have hcos_lt1 : Real.cos (r * ε' / 2) < 1 := by
    have hε_le : ε' ≤ Real.pi / r := min_le_right _ _
    have hε_pi : r * ε' ≤ Real.pi := by rwa [← le_div_iff₀' hr]
    have h_half : r * ε' / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by positivity, h_half⟩ (by positivity)
  set η := Real.cos (r * d₀) * (1 - Real.cos (r * ε' / 2))
  have hη : 0 < η := mul_pos hcos_d₀_pos (sub_pos.2 hcos_lt1)
  have hcont_cos : Continuous (fun t : ℝ ↦ Real.cos (r * t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := (Metric.continuousAt_iff.1 (hcont_cos.continuousAt (x := d₀)))
    (2 * η) (by positivity)
  set δ := min (δ₁ / 2) ((Real.pi / (2 * r) - d₀) / 4)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (div_pos (sub_pos.2 hd₀_lt) (by norm_num))
  refine ⟨δ, hδ, fun x hx_mem hx ↦ ?_⟩
  set p := catKappaProj κ h hC_ne hC_cl hC_conv x
  have hxp_eq : dist x p = infDist x C :=
    dist_catKappaProj_eq_infDist h hC_ne hC_cl hC_conv (fun _ ↦ hx_mem)
  have hx0p0 : dist x₀ p₀ = d₀ :=
    dist_catKappaProj_eq_infDist h hC_ne hC_cl hC_conv (fun _ ↦ hd₀_lt)
  have hdist_x0p : dist x₀ p ≤ d₀ + 2 * dist x x₀ := by
    have hinf : infDist x C ≤ d₀ + dist x x₀ := by
      have htri := dist_triangle x x₀ p₀
      have hp0_inf : infDist x C ≤ dist x p₀ :=
        infDist_le_dist_of_mem (catKappaProj_mem h hC_ne hC_cl hC_conv x₀)
      linarith
    have htri := dist_triangle x₀ x p; rw [dist_comm x₀ x] at htri
    linarith
  have hdx0p_lt : dist x₀ p < Real.pi / (2 * r) := by
    have h2 : dist x x₀ < (Real.pi / (2 * r) - d₀) / 4 := hx.trans_le (min_le_right _ _)
    linarith
  have hdiff_lt : |dist x₀ p - d₀| < δ₁ := by
    have hge_d0 : d₀ ≤ dist x₀ p :=
      infDist_le_dist_of_mem (catKappaProj_mem h hC_ne hC_cl hC_conv x)
    rw [abs_of_nonneg (sub_nonneg.2 hge_d0)]
    have h1 : dist x x₀ < δ₁ / 2 := hx.trans_le (min_le_left _ _)
    linarith
  have hcos_close : Real.cos (r * d₀) - 2 * η < Real.cos (r * dist x₀ p) := by
    have hdist_r := hδ₁_spec (by simpa [Real.dist_eq] using hdiff_lt)
    rw [Real.dist_eq] at hdist_r
    linarith [(abs_lt.1 hdist_r).1]
  rw [dist_comm]
  exact (dist_lt_of_cos_midpoint_bound hκ h hC_conv
    (catKappaProj_mem h hC_ne hC_cl hC_conv x₀) (catKappaProj_mem h hC_ne hC_cl hC_conv x)
    hd₀_lt (hx0p0 ▸ hd₀_lt) hdx0p_lt hε' (min_le_right _ _)
    (by rw [hx0p0]; nlinarith)).trans_le (min_le_left _ _)

end ConvexityAndProjection

/-! ### 4. Witnesses -/

section Witnesses

/-- The Euclidean cone `Metric.MetricCone ℝ` over `ℝ` (viewed as $\mathrm{CAT}(1)$) is a
$\mathrm{CAT}(0)$ space. -/
theorem metricCone_real_isCATZeroSpace : TauCeti.IsCATZeroSpace (MetricCone ℝ) :=
  (isCATKappaSpace_real 1).metricCone_isCATZeroSpace

/-- Non-vacuity witness for `Metric.catKappaProj` on $[0, 1] \subseteq \mathbb{R}$ viewed inside a
$\mathrm{CAT}(1)$ space: $\pi_{[0, 1]}(3 / 2) = 1$. -/
theorem catKappaProj_real_witness :
    let h1 : IsCATKappaSpace 1 ℝ := isCATKappaSpace_real 1
    let hconv : IsLocallyGeodesicallyConvex 1 (Icc (0 : ℝ) 1) :=
      (isGeodesicallyConvex_Icc_zero_one).isLocallyGeodesicallyConvex
    catKappaProj 1 h1 ⟨0, left_mem_Icc.2 zero_le_one⟩ isClosed_Icc hconv (3 / 2) = 1 := by
  intro h1 hconv
  have hx : 0 < (1 : ℝ) → infDist (3 / 2 : ℝ) (Icc 0 1) < Real.pi / (2 * Real.sqrt 1) := fun _ ↦ by
    have hinf : infDist (3 / 2 : ℝ) (Icc 0 1) ≤ dist (3 / 2 : ℝ) 1 :=
      infDist_le_dist_of_mem (right_mem_Icc.2 zero_le_one)
    have hd : dist (3 / 2 : ℝ) 1 = 1 / 2 := by norm_num [Real.dist_eq]
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    simpa [Real.sqrt_one] using hinf.trans_lt (hd ▸ hpi)
  refine (eq_catKappaProj_of_dist_le h1 ⟨0, left_mem_Icc.2 zero_le_one⟩ isClosed_Icc hconv hx
    (right_mem_Icc.2 zero_le_one) fun c hc ↦ ?_).symm
  rw [Real.dist_eq, Real.dist_eq]
  have h1c : (3 / 2 : ℝ) - 1 ≤ |(3 / 2 : ℝ) - c| :=
    (by linarith [hc.2] : (3 / 2 : ℝ) - 1 ≤ (3 / 2 : ℝ) - c).trans (le_abs_self _)
  rwa [abs_of_nonneg (by norm_num)]

end Witnesses

end Metric

end
