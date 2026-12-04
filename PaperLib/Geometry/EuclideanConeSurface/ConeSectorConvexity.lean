module

public import PaperLib.Geometry.EuclideanConeSurface.ConeSector
public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral
import all PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral

/-!
# Geodesic Convexity Angle Bounds on Euclidean Cone Sectors

This module establishes chord construction, open-sector interior membership, geodesic convexity
$\alpha\beta$-angle bounds (closed and interior), and sharpness witnesses on two-dimensional
Euclidean cones `Metric.MetricCone (AddCircle θ)` and intrinsic convex polyhedral spheres
`PolyhedralSurface.ConvexPolyhedralSphere`, under standard Lean axioms.

## Main declarations

- `Metric.exists_coneSectorChord_isGeodesicSegment`: planar straight-line geodesic chord across a
  Euclidean cone sector of opening angle $0 < \Delta < \pi$, staying within radial bound
  $\max(r_0, r_1)$ and attaining every intermediate angle in $[a, a + \Delta]$.
- `PolyhedralSurface.mem_interior_of_coneSector_mem_Ioo`: open-sector interior membership in a local
  cone chart around $q$.
- `PolyhedralSurface.coneSector_angle_le_of_isGeodesicallyConvex`: geodesic convexity of a cone
  sector of angle $\alpha$ forces $\alpha \le \pi$, $\alpha \le \beta$, and $\alpha < \beta$
  whenever $\theta < 2\pi$.
- `PolyhedralSurface.coneSector_angle_le_of_isGeodesicallyConvex_interior`: geodesic convexity of
  the interior of a cone sector forces $\alpha \le \pi$ and $\alpha \le \beta$.
- `PolyhedralSurface.ConvexPolyhedralSphere.HasConeSectorAngles.le_of_isGeodesicallyConvex` and
  `PolyhedralSurface.ConvexPolyhedralSphere.HasConeSectorAngles.le_of_isGeodesicallyConvex_interior`
  : specialization to `PolyhedralSurface.ConvexPolyhedralSphere.HasConeSectorAngles`.
- `PolyhedralSurface.isGeodesicallyConvex_coneSector_two_pi_half` and
  `PolyhedralSurface.not_isGeodesicallyConvex_coneSector_pi_half`: sharpness witnesses showing
  half-plane convexity at $\theta = 2\pi, \alpha = \pi$ and non-convexity at
  $\theta = \pi, \alpha = \pi / 2$.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace Metric

/-! ### 1. Chord Construction in a Euclidean Cone Sector -/

section ConeSectorChord

private lemma sin_sub_add_sin_sub_cos (a Δ u : ℝ) :
    Real.sin (a + Δ - u) * Real.cos a + Real.sin (u - a) * Real.cos (a + Δ) =
      Real.sin Δ * Real.cos u := by
  have h1 : Real.cos a = Real.cos (u - (u - a)) := by ring_nf
  have h2 : Real.cos (a + Δ) = Real.cos (u + (a + Δ - u)) := by ring_nf
  have h3 : Real.sin Δ = Real.sin ((a + Δ - u) + (u - a)) := by ring_nf
  rw [h1, h2, h3, Real.cos_sub, Real.cos_add, Real.sin_add]
  ring

private lemma sin_sub_add_sin_sub_sin (a Δ u : ℝ) :
    Real.sin (a + Δ - u) * Real.sin a + Real.sin (u - a) * Real.sin (a + Δ) =
      Real.sin Δ * Real.sin u := by
  have h1 : Real.sin a = Real.sin u * Real.cos (u - a) - Real.cos u * Real.sin (u - a) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have h2 : Real.sin (a + Δ) =
      Real.sin u * Real.cos (a + Δ - u) + Real.cos u * Real.sin (a + Δ - u) := by
    rw [← Real.sin_add]
    congr 1
    ring
  have h3 : Real.sin Δ =
      Real.sin (a + Δ - u) * Real.cos (u - a) + Real.cos (a + Δ - u) * Real.sin (u - a) := by
    rw [← Real.sin_add]
    congr 1
    ring
  rw [h1, h2, h3]
  ring

private lemma coneSectorChord_denom_pos {a Δ r₀ r₁ u : ℝ} (hΔ_pos : 0 < Δ) (hΔ_pi : Δ < Real.pi)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hu : u ∈ Icc a (a + Δ)) :
    0 < Real.sin (a + Δ - u) / r₀ + Real.sin (u - a) / r₁ := by
  have hsin1 : 0 ≤ Real.sin (a + Δ - u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.2) (by linarith [hu.1, hΔ_pi])
  have hsin2 : 0 ≤ Real.sin (u - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.1) (by linarith [hu.2, hΔ_pi])
  by_cases hua : u = a
  · rw [hua]
    have hsinΔ : 0 < Real.sin (a + Δ - a) := by
      simpa using Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_pi
    exact add_pos_of_pos_of_nonneg (div_pos hsinΔ hr₀) (div_nonneg (by simp) hr₁.le)
  · have hlt : 0 < u - a := sub_pos.mpr (lt_of_le_of_ne hu.1 (Ne.symm hua))
    have hsin_ua : 0 < Real.sin (u - a) :=
      Real.sin_pos_of_pos_of_lt_pi hlt (by linarith [hu.2, hΔ_pi])
    exact add_pos_of_nonneg_of_pos (div_nonneg hsin1 hr₀.le) (div_pos hsin_ua hr₁)

private lemma coneSectorToPlane_chord_eq {a Δ r₀ r₁ u : ℝ} (hΔ_pos : 0 < Δ) (hΔ_pi : Δ < Real.pi)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hu : u ∈ Icc a (a + Δ)) :
    let D := Real.sin (a + Δ - u) / r₀ + Real.sin (u - a) / r₁
    let hD : 0 < D := coneSectorChord_denom_pos hΔ_pos hΔ_pi hr₀ hr₁ hu
    let α := (Real.sin (u - a) / r₁) / D
    let ρ := Real.sin Δ / D
    let hρ : 0 < ρ := div_pos (Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_pi) hD
    let p₀ := coneSectorToPlane (a := a) (Δ := Δ)
      (.ray ⟨a, le_rfl, by linarith⟩ r₀ hr₀)
    let p₁ := coneSectorToPlane (a := a) (Δ := Δ)
      (.ray ⟨a + Δ, by linarith, le_rfl⟩ r₁ hr₁)
    coneSectorToPlane (a := a) (Δ := Δ) (.ray ⟨u, hu⟩ ρ hρ) =
      AffineMap.lineMap p₀ p₁ α := by
  intro D hD α ρ hρ p₀ p₁
  have h1α : 1 - α = (Real.sin (a + Δ - u) / r₀) / D := by
    dsimp only [α]
    rw [one_sub_div hD.ne']
    simp only [D, add_sub_cancel_right]
  rw [AffineMap.lineMap_apply_module, h1α]
  simp only [p₀, p₁, coneSectorToPlane_ray]
  ext i
  fin_cases i <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · calc ρ * Real.cos u
      _ = (Real.sin Δ * Real.cos u) / D := by simp only [ρ]; ring
      _ = (Real.sin (a + Δ - u) * Real.cos a + Real.sin (u - a) * Real.cos (a + Δ)) / D := by
          rw [sin_sub_add_sin_sub_cos]
      _ = (Real.sin (a + Δ - u) / r₀) / D * (r₀ * Real.cos a) +
            (Real.sin (u - a) / r₁) / D * (r₁ * Real.cos (a + Δ)) := by
          have hD_ne : D ≠ 0 := hD.ne'
          field_simp [hD_ne, hr₀.ne', hr₁.ne']
  · calc ρ * Real.sin u
      _ = (Real.sin Δ * Real.sin u) / D := by simp only [ρ]; ring
      _ = (Real.sin (a + Δ - u) * Real.sin a + Real.sin (u - a) * Real.sin (a + Δ)) / D := by
          rw [sin_sub_add_sin_sub_sin]
      _ = (Real.sin (a + Δ - u) / r₀) / D * (r₀ * Real.sin a) +
            (Real.sin (u - a) / r₁) / D * (r₁ * Real.sin (a + Δ)) := by
          have hD_ne : D ≠ 0 := hD.ne'
          field_simp [hD_ne, hr₀.ne', hr₁.ne']

/-- **Cone-sector chord construction**: for $0 < \Delta < \pi$ and $r_0, r_1 > 0$, the planar
straight-line segment between the two bounding rays lifts to a shortest geodesic segment in
`MetricCone (Icc a (a + Δ))` remaining within radius $\max(r_0, r_1)$ and attaining every
intermediate angle $s \in [a, a + \Delta]$. -/
theorem exists_coneSectorChord_isGeodesicSegment (a Δ r₀ r₁ : ℝ)
    (hΔ_pos : 0 < Δ) (hΔ_pi : Δ < Real.pi) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    ∃ γ : ℝ → MetricCone (Icc a (a + Δ)),
      TauCeti.IsGeodesicSegment γ
        (.ray ⟨a, le_rfl, by linarith⟩ r₀ hr₀)
        (.ray ⟨a + Δ, by linarith, le_rfl⟩ r₁ hr₁) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ t).rad ≤ max r₀ r₁) ∧
      (∀ (s : ℝ) (hs : s ∈ Icc a (a + Δ)),
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ (ρ : ℝ) (hρ : 0 < ρ),
          ρ ≤ max r₀ r₁ ∧ γ t = .ray ⟨s, hs⟩ ρ hρ) := by
  let x₀ : MetricCone (Icc a (a + Δ)) := .ray ⟨a, le_rfl, by linarith⟩ r₀ hr₀
  let x₁ : MetricCone (Icc a (a + Δ)) := .ray ⟨a + Δ, by linarith, le_rfl⟩ r₁ hr₁
  let p₀ : EuclideanSpace ℝ (Fin 2) := coneSectorToPlane (a := a) (Δ := Δ) x₀
  let p₁ : EuclideanSpace ℝ (Fin 2) := coneSectorToPlane (a := a) (Δ := Δ) x₁
  let D_fn : ℝ → ℝ := fun u ↦ Real.sin (a + Δ - u) / r₀ + Real.sin (u - a) / r₁
  let α_fn : ℝ → ℝ := fun u ↦ (Real.sin (u - a) / r₁) / D_fn u
  have hD_pos : ∀ u ∈ Icc a (a + Δ), 0 < D_fn u := fun u hu ↦
    coneSectorChord_denom_pos hΔ_pos hΔ_pi hr₀ hr₁ hu
  have hα_cont : ContinuousOn α_fn (Icc a (a + Δ)) := by
    refine ContinuousOn.div ?_ ?_ fun u hu ↦ (hD_pos u hu).ne'
    · exact ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).div_const
        r₁).continuousOn
    · refine ContinuousOn.add ?_ ?_
      · exact ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).div_const
          r₀).continuousOn
      · exact ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).div_const
          r₁).continuousOn
  have hα_a : α_fn a = 0 := by
    simp only [α_fn, sub_self, Real.sin_zero, zero_div]
  have hα_b : α_fn (a + Δ) = 1 := by
    have hD_b : D_fn (a + Δ) = Real.sin Δ / r₁ := by
      simp only [D_fn, sub_self, Real.sin_zero, zero_div, zero_add]
      ring_nf
    have hsinΔ : Real.sin Δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_pi).ne'
    simp only [α_fn, add_sub_cancel_left, hD_b]
    field_simp [hsinΔ, hr₁.ne']
  have hα_mem : ∀ u ∈ Icc a (a + Δ), α_fn u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have hsin1 : 0 ≤ Real.sin (a + Δ - u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.2) (by linarith [hu.1, hΔ_pi])
    have hsin2 : 0 ≤ Real.sin (u - a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.1) (by linarith [hu.2, hΔ_pi])
    have hDp := hD_pos u hu
    refine ⟨div_nonneg (div_nonneg hsin2 hr₁.le) hDp.le, (div_le_one hDp).mpr ?_⟩
    exact le_add_of_nonneg_left (div_nonneg hsin1 hr₀.le)
  have h_iv : Icc (0 : ℝ) 1 ⊆ α_fn '' Icc a (a + Δ) := by
    rw [← hα_a, ← hα_b]
    exact intermediate_value_Icc (by linarith) hα_cont
  classical
  let γ : ℝ → MetricCone (Icc a (a + Δ)) := fun t ↦
    if ht0 : t = 0 then x₀
    else if ht1 : t = 1 then x₁
    else if ht : t ∈ Icc (0 : ℝ) 1 then
      let h_ex := h_iv ht
      let u := Classical.choose h_ex
      let hu := (Classical.choose_spec h_ex).1
      let hρ : 0 < Real.sin Δ / D_fn u :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_pi) (hD_pos u hu)
      .ray ⟨u, hu⟩ (Real.sin Δ / D_fn u) hρ
    else x₀
  have hiso := isometry_coneSectorToPlane (a := a) (Δ := Δ) hΔ_pi.le
  have hγ_plane : ∀ t ∈ Icc (0 : ℝ) 1,
      coneSectorToPlane (a := a) (Δ := Δ) (γ t) = AffineMap.lineMap p₀ p₁ t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [γ, dite_true, AffineMap.lineMap_apply_zero, p₀]
    · by_cases ht1 : t = 1
      · subst ht1
        simp only [γ, ht0, dite_false, dite_true, AffineMap.lineMap_apply_one, p₁]
      · simp only [γ, ht0, ht1, dite_false, ht, dite_true]
        let u := Classical.choose (h_iv ht)
        have hu := (Classical.choose_spec (h_iv ht)).1
        have hαu : α_fn u = t := (Classical.choose_spec (h_iv ht)).2
        rw [coneSectorToPlane_chord_eq hΔ_pos hΔ_pi hr₀ hr₁ hu]
        simp only [α_fn, D_fn] at hαu
        rw [hαu]
  have hγ_seg : TauCeti.IsGeodesicSegment γ x₀ x₁ := by
    refine ⟨by simp [γ], by simp [γ, one_ne_zero], fun s hs t ht ↦ ?_⟩
    rw [← hiso.dist_eq (γ s) (γ t), ← hiso.dist_eq x₀ x₁,
      hγ_plane s hs, hγ_plane t ht]
    exact (TauCeti.isGeodesicSegment_lineMap p₀ p₁).dist_eq s hs t ht
  have hγ_rad : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).rad ≤ max r₀ r₁ := by
    intro t ht
    have hrad := IsGeodesicSegment.rad_le_affine hγ_seg ht
    simp only [x₀, x₁, MetricCone.rad_ray] at hrad
    calc (γ t).rad ≤ (1 - t) * r₀ + t * r₁ := hrad
      _ ≤ (1 - t) * max r₀ r₁ + t * max r₀ r₁ := by
          nlinarith [ht.1, ht.2, le_max_left r₀ r₁, le_max_right r₀ r₁]
      _ = max r₀ r₁ := by ring
  refine ⟨γ, hγ_seg, hγ_rad, fun s hs ↦ ?_⟩
  let t := α_fn s
  have ht : t ∈ Icc (0 : ℝ) 1 := hα_mem s hs
  let ρ := Real.sin Δ / D_fn s
  have hρ : 0 < ρ := div_pos (Real.sin_pos_of_pos_of_lt_pi hΔ_pos hΔ_pi) (hD_pos s hs)
  have hplane_eq : coneSectorToPlane (a := a) (Δ := Δ) (γ t) =
      coneSectorToPlane (a := a) (Δ := Δ) (.ray ⟨s, hs⟩ ρ hρ) := by
    rw [hγ_plane t ht, coneSectorToPlane_chord_eq hΔ_pos hΔ_pi hr₀ hr₁ hs]
  have hγt_eq : γ t = .ray ⟨s, hs⟩ ρ hρ := hiso.injective hplane_eq
  have hρ_le : ρ ≤ max r₀ r₁ := by
    have hrad := hγ_rad t ht
    rwa [hγt_eq, MetricCone.rad_ray] at hrad
  exact ⟨t, ht, ρ, hρ, hρ_le, hγt_eq⟩

end ConeSectorChord

end Metric

namespace PolyhedralSurface

/-! ### 2. Open-Sector Interior Membership and Angle Bounds -/

section ConeSectorConvexityBounds

private lemma addCircle_sub_rep_eq_dist {θ : ℝ} [hθ : Fact (0 < θ)] (u : ℝ) (v : AddCircle θ) :
    ∃ d : ℝ, |d| = dist v (u : AddCircle θ) ∧ ((u + d : ℝ) : AddCircle θ) = v := by
  have hθ_pos : 0 < θ := hθ.out
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
  let k : ℤ := ⌊(t - u + θ / 2) / θ⌋
  let d : ℝ := t - u - (k : ℝ) * θ
  have hk_le : (k : ℝ) ≤ (t - u + θ / 2) / θ := Int.floor_le _
  have hk_lt : (t - u + θ / 2) / θ < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (k : ℝ) * θ ≤ t - u + θ / 2 := (le_div_iff₀ hθ_pos).mp hk_le
  have h2 : t - u + θ / 2 < ((k : ℝ) + 1) * θ := (div_lt_iff₀ hθ_pos).mp hk_lt
  have hd_abs : |d| ≤ |θ| / 2 := by
    rw [abs_of_pos hθ_pos, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hcoe_d : (d : AddCircle θ) = (t : AddCircle θ) - (u : AddCircle θ) := by
    rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
    refine ⟨k, ?_⟩
    dsimp [d]
    rw [zsmul_eq_mul]
    ring
  have hnorm_d : ‖(d : AddCircle θ)‖ = |d| :=
    (AddCircle.norm_coe_eq_abs_iff θ hθ_pos.ne').mpr hd_abs
  refine ⟨d, ?_, ?_⟩
  · rw [← hnorm_d, hcoe_d, ← dist_eq_norm]
  · rw [AddCircle.coe_add, hcoe_d, add_sub_cancel]

/-- **Open-sector interior membership**: if an apex-preserving cone chart `φ` around `q` sends a
cone sector `[u₀, u₀ + α]` into `S`, then every point on a ray of direction `u ∈ (u₀, u₀ + α)` and
strictly interior radius `0 < ρ < r` maps into `interior S`. -/
theorem mem_interior_of_coneSector_mem_Ioo {X : Type*} [MetricSpace X] {θ r α u₀ u ρ : ℝ}
    [hθ : Fact (0 < θ)] (hr : 0 < r) (hρ_pos : 0 < ρ) (hρ_lt : ρ < r)
    (hu : u ∈ Ioo u₀ (u₀ + α)) {q : X} {S : Set X}
    (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → X)
    (hφ : Isometry φ) (hv : φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q)
    (hrng : Set.range φ = Metric.closedBall q r)
    (hpre : {x | x.1 ∈ coneSector θ u₀ (u₀ + α)} ⊆ φ ⁻¹' S) :
    φ ⟨.ray (u : AddCircle θ) ρ hρ_pos,
      by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_lt.le⟩ ∈
        interior S := by
  let y₀ : X := φ ⟨.ray (u : AddCircle θ) ρ hρ_pos,
    by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_lt.le⟩
  let η : ℝ := min (min (u - u₀) (u₀ + α - u)) (Real.pi / 2)
  have hη_pos : 0 < η :=
    lt_min (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)) (half_pos Real.pi_pos)
  have hη_half : η ≤ Real.pi / 2 := min_le_right _ _
  have hη_pi : η < Real.pi := hη_half.trans_lt (half_lt_self Real.pi_pos)
  have hcos_lt_one : Real.cos η < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩ ⟨hη_pos.le, hη_pi.le⟩ hη_pos
  have h1cos_pos : 0 < 1 - Real.cos η := sub_pos.mpr hcos_lt_one
  let δ : ℝ := min (r - ρ) (min (ρ / 2) (ρ * Real.sqrt (1 - Real.cos η)))
  have hδ_pos : 0 < δ :=
    lt_min (sub_pos.mpr hρ_lt)
      (lt_min (half_pos hρ_pos) (mul_pos hρ_pos (Real.sqrt_pos.mpr h1cos_pos)))
  refine mem_interior.mpr ⟨Metric.ball y₀ δ, fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hδ_pos⟩
  rw [Metric.mem_ball] at hz
  have hy₀_q : dist y₀ q = ρ := by
    dsimp [y₀]
    rw [← hv, hφ.dist_eq]
    exact Metric.MetricCone.dist_ray_vertex (u : AddCircle θ) ρ hρ_pos
  have hz_rng : z ∈ Set.range φ := by
    rw [hrng, Metric.mem_closedBall]
    have hδ_r : δ ≤ r - ρ := min_le_left _ _
    linarith [dist_triangle z y₀ q]
  obtain ⟨x, rfl⟩ := hz_rng
  have hdist_x : dist x.1 (.ray (u : AddCircle θ) ρ hρ_pos) < δ := by
    change dist x ⟨.ray (u : AddCircle θ) ρ hρ_pos,
      by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_lt.le⟩ < δ
    rwa [← hφ.dist_eq]
  have hrad_gt : ρ / 2 < x.1.rad := by
    have hδ_rho : δ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have habs := Metric.MetricCone.abs_sub_rad_le_dist x.1 (.ray (u : AddCircle θ) ρ hρ_pos)
    rw [Metric.MetricCone.rad_ray] at habs
    linarith [(abs_le.mp (habs.trans (hdist_x.le.trans hδ_rho))).1,
      abs_sub_comm x.1.rad ρ, le_abs_self (ρ - x.1.rad)]
  rcases hx_val : x.1 with _ | ⟨v, ρ', hρ'⟩
  · exfalso
    rw [hx_val, Metric.MetricCone.rad_vertex] at hrad_gt
    linarith
  · rw [hx_val, Metric.MetricCone.rad_ray] at hrad_gt
    let ψ := Metric.coneAngle v (u : AddCircle θ)
    have hψ_nonneg : 0 ≤ ψ := Metric.coneAngle_nonneg v (u : AddCircle θ)
    have hψ_pi : ψ ≤ Real.pi := Metric.coneAngle_le_pi v (u : AddCircle θ)
    have hcos_ψ : 0 ≤ 1 - Real.cos ψ := sub_nonneg.mpr (Real.cos_le_one ψ)
    have hmul_le : ρ ^ 2 ≤ 2 * ρ' * ρ := by nlinarith
    have hsq_rad : (ρ' - ρ) ^ 2 + 2 * ρ' * ρ * (1 - Real.cos ψ) =
        ρ' ^ 2 + ρ ^ 2 - 2 * ρ' * ρ * Real.cos ψ := by ring
    have hdist_sq : dist (Metric.MetricCone.ray v ρ' hρ') (.ray (u : AddCircle θ) ρ hρ_pos) ^ 2 =
        ρ' ^ 2 + ρ ^ 2 - 2 * ρ' * ρ * Real.cos ψ := by
      rw [Metric.MetricCone.dist_ray_ray]
      refine Real.sq_sqrt ?_
      have h2 : 0 ≤ 2 * ρ' * ρ := by positivity
      nlinarith [sq_nonneg (ρ' - ρ), Real.cos_le_one ψ]
    have hδ_eta : δ ≤ ρ * Real.sqrt (1 - Real.cos η) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hdist_lt_eta : dist (Metric.MetricCone.ray v ρ' hρ') (.ray (u : AddCircle θ) ρ hρ_pos) <
        ρ * Real.sqrt (1 - Real.cos η) := by
      rw [← hx_val]
      exact hdist_x.trans_le hδ_eta
    have hsq_lt : dist (Metric.MetricCone.ray v ρ' hρ') (.ray (u : AddCircle θ) ρ hρ_pos) ^ 2 <
        ρ ^ 2 * (1 - Real.cos η) := by
      have hd_nn : 0 ≤ dist (Metric.MetricCone.ray v ρ' hρ') (.ray (u : AddCircle θ) ρ hρ_pos) :=
        dist_nonneg
      have hrhs_nn : 0 ≤ ρ * Real.sqrt (1 - Real.cos η) := by positivity
      have h1 : dist (Metric.MetricCone.ray v ρ' hρ') (.ray (u : AddCircle θ) ρ hρ_pos) ^ 2 <
          (ρ * Real.sqrt (1 - Real.cos η)) ^ 2 :=
        sq_lt_sq' (by linarith) hdist_lt_eta
      rwa [mul_pow, Real.sq_sqrt h1cos_pos.le] at h1
    have hcos_gt : Real.cos η < Real.cos ψ := by
      have hcmp : ρ ^ 2 * (1 - Real.cos ψ) ≤
          dist (Metric.MetricCone.ray v ρ' hρ') (.ray (u : AddCircle θ) ρ hρ_pos) ^ 2 := by
        rw [hdist_sq, ← hsq_rad]
        calc ρ ^ 2 * (1 - Real.cos ψ) ≤ 2 * ρ' * ρ * (1 - Real.cos ψ) :=
              mul_le_mul_of_nonneg_right hmul_le hcos_ψ
          _ ≤ (ρ' - ρ) ^ 2 + 2 * ρ' * ρ * (1 - Real.cos ψ) :=
              le_add_of_nonneg_left (sq_nonneg _)
      have hlt_mul : ρ ^ 2 * (1 - Real.cos ψ) < ρ ^ 2 * (1 - Real.cos η) :=
        hcmp.trans_lt hsq_lt
      have hlt_sub : 1 - Real.cos ψ < 1 - Real.cos η :=
        lt_of_mul_lt_mul_left hlt_mul (sq_nonneg ρ)
      linarith
    have hψ_lt_η : ψ < η := by
      by_contra hge
      have hle := Real.strictAntiOn_cos.antitoneOn ⟨hη_pos.le, hη_pi.le⟩ ⟨hψ_nonneg, hψ_pi⟩
        (not_lt.mp hge)
      linarith
    have hdist_vu : dist v (u : AddCircle θ) < η := by
      have hψ_lt_pi : ψ < Real.pi := hψ_lt_η.trans hη_pi
      have hd_eq : dist v (u : AddCircle θ) = ψ := by
        by_contra hne
        have hpi_le : Real.pi ≤ dist v (u : AddCircle θ) := by
          by_contra hlt
          exact hne (min_eq_left (not_le.mp hlt).le).symm
        have hpi_eq : ψ = Real.pi := min_eq_right hpi_le
        linarith
      rwa [hd_eq]
    obtain ⟨d, hd_eq, hwd⟩ := addCircle_sub_rep_eq_dist u v
    have hd_lt : |d| < η := hd_eq ▸ hdist_vu
    have hd_u0 : |d| < u - u₀ := hd_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hd_u1 : |d| < u₀ + α - u := hd_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hw_mem : u + d ∈ Icc u₀ (u₀ + α) :=
      ⟨by linarith [(abs_lt.mp hd_u0).1], by linarith [(abs_lt.mp hd_u1).2]⟩
    have hx_mem : x ∈ {x | x.1 ∈ coneSector θ u₀ (u₀ + α)} := by
      rw [Set.mem_ofPred_eq, hx_val, ray_mem_coneSector_iff hρ']
      exact ⟨u + d, hw_mem, hwd⟩
    exact hpre hx_mem

private lemma ray_midpoint_notMem_coneSector {θ α β u₀ ρ : ℝ} [hθ : Fact (0 < θ)]
    (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = θ) (hρ : 0 < ρ) :
    Metric.MetricCone.ray (((u₀ + α + β / 2 : ℝ) : AddCircle θ)) ρ hρ ∉
      coneSector θ u₀ (u₀ + α) := by
  intro hmem
  rw [ray_mem_coneSector_iff hρ] at hmem
  obtain ⟨u, hu, heq⟩ := hmem
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp heq
  dsimp at hk
  rw [zsmul_eq_mul] at hk
  have hθ_pos : 0 < θ := hθ.out
  have hdiff_pos : 0 < u₀ + α + β / 2 - u := by linarith [hu.2]
  have hdiff_lt : u₀ + α + β / 2 - u < θ := by linarith [hu.1]
  have hk_eq : (k : ℝ) * θ = u₀ + α + β / 2 - u := by linarith
  have hk_pos : (0 : ℝ) < k := by nlinarith
  have hk_lt1 : (k : ℝ) < 1 := by nlinarith
  have hk1 : 0 < k := Int.cast_pos.mp hk_pos
  have hk2 : k < 1 := by exact_mod_cast hk_lt1
  omega

private lemma exists_coneSectorChord_closedBall (a : ℝ) {θ Δ ρ r : ℝ} [hθ : Fact (0 < θ)]
    (hΔ_pos : 0 < Δ) (hΔ_pi : Δ < Real.pi) (hΔ_half : Δ ≤ θ / 2)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ r) :
    ∃ γ : ℝ → Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r,
      TauCeti.IsGeodesicSegment γ
        ⟨.ray (a : AddCircle θ) ρ hρ_pos,
          by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_le⟩
        ⟨.ray ((a + Δ : ℝ) : AddCircle θ) ρ hρ_pos,
          by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_le⟩ ∧
      (∀ s ∈ Icc a (a + Δ),
        ∃ t ∈ Icc (0 : ℝ) 1, ∃ (ρ' : ℝ) (hρ' : 0 < ρ'),
          ρ' ≤ r ∧
          (γ t).1 = .ray (s : AddCircle θ) ρ' hρ') := by
  obtain ⟨γ₀, hγ₀_seg, hγ₀_rad, hγ₀_hit⟩ :=
    Metric.exists_coneSectorChord_isGeodesicSegment a Δ ρ ρ hΔ_pos hΔ_pi hρ_pos hρ_pos
  let ι := Metric.MetricCone.map (fun s : Icc a (a + Δ) ↦ (s.1 : AddCircle θ))
  have hι : Isometry ι := Metric.isometry_coneSectorToAddCircle hθ.out hΔ_half
  have hrad_ι : ∀ z : Metric.MetricCone (Icc a (a + Δ)), (ι z).rad = z.rad := by
    intro z
    cases z <;> rfl
  have hmem_ball : ∀ t : ℝ,
      ι (γ₀ (projIcc (0 : ℝ) 1 zero_le_one t).1) ∈
        Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r := by
    intro t
    rw [Metric.mem_closedBall, dist_comm, Metric.MetricCone.dist_vertex_left, hrad_ι]
    have hrad := hγ₀_rad _ (projIcc (0 : ℝ) 1 zero_le_one t).2
    simp only [max_self] at hrad
    exact hrad.trans hρ_le
  let γ : ℝ → Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r :=
    fun t ↦ ⟨ι (γ₀ (projIcc (0 : ℝ) 1 zero_le_one t).1), hmem_ball t⟩
  have h0_proj : (projIcc (0 : ℝ) 1 zero_le_one 0).1 = 0 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
  have h1_proj : (projIcc (0 : ℝ) 1 zero_le_one 1).1 = 1 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
  have h0_eq : ι (γ₀ 0) = Metric.MetricCone.ray (a : AddCircle θ) ρ hρ_pos := by
    rw [hγ₀_seg.source]
    rfl
  have h1_eq : ι (γ₀ 1) = Metric.MetricCone.ray ((a + Δ : ℝ) : AddCircle θ) ρ hρ_pos := by
    rw [hγ₀_seg.target]
    rfl
  have hγ_0 : (γ 0).1 = .ray (a : AddCircle θ) ρ hρ_pos := by
    simp only [γ, h0_proj, h0_eq]
  have hγ_1 : (γ 1).1 = .ray ((a + Δ : ℝ) : AddCircle θ) ρ hρ_pos := by
    simp only [γ, h1_proj, h1_eq]
  have hγ_seg : TauCeti.IsGeodesicSegment γ
      ⟨.ray (a : AddCircle θ) ρ hρ_pos,
        by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_le⟩
      ⟨.ray ((a + Δ : ℝ) : AddCircle θ) ρ hρ_pos,
        by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_le⟩ := by
    refine ⟨Subtype.ext hγ_0, Subtype.ext hγ_1, fun s hs t ht ↦ ?_⟩
    have hs_proj : (projIcc (0 : ℝ) 1 zero_le_one s).1 = s :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
    have ht_proj : (projIcc (0 : ℝ) 1 zero_le_one t).1 = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    change dist (ι (γ₀ (projIcc 0 1 zero_le_one s).1))
        (ι (γ₀ (projIcc 0 1 zero_le_one t).1)) =
      |s - t| * dist (Metric.MetricCone.ray (a : AddCircle θ) ρ hρ_pos)
        (.ray ((a + Δ : ℝ) : AddCircle θ) ρ hρ_pos)
    rw [hs_proj, ht_proj, ← h0_eq, ← h1_eq, hι.dist_eq, hι.dist_eq, hγ₀_seg.dist_eq s hs t ht,
      hγ₀_seg.source, hγ₀_seg.target]
  refine ⟨γ, hγ_seg, fun s hs ↦ ?_⟩
  obtain ⟨t, ht, ρ', hρ', hρ'_le, hγt⟩ := hγ₀_hit s hs
  have ht_proj : (projIcc (0 : ℝ) 1 zero_le_one t).1 = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  refine ⟨t, ht, ρ', hρ', ?_, ?_⟩
  · simp only [max_self] at hρ'_le
    exact hρ'_le.trans hρ_le
  · simp only [γ, ht_proj, hγt, ι, Metric.MetricCone.map_ray]

private lemma coneSector_angle_absurd {X : Type*} [MetricSpace X] {θ r α β u₀ : ℝ}
    [hθ : Fact (0 < θ)] (hα : 0 < α) (hβ : 0 < β) (hsum : α + β = θ) (hr : 0 < r)
    {S : Set X} (hS : Metric.IsGeodesicallyConvex S)
    (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → X)
    (hφ : Isometry φ) (hpre : φ ⁻¹' S = {x | x.1 ∈ coneSector θ u₀ (u₀ + α)})
    (hβ_pi : β < Real.pi) (hβ_half : β ≤ θ / 2) : False := by
  obtain ⟨γ, hγ_seg, hγ_hit⟩ :=
    exists_coneSectorChord_closedBall (u₀ + α) hβ hβ_pi hβ_half hr le_rfl
  have hseg_X := hγ_seg.comp_isometry hφ
  have h0_mem : φ ⟨.ray ((u₀ + α : ℝ) : AddCircle θ) r hr,
      by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]⟩ ∈ S := by
    change _ ∈ φ ⁻¹' S
    rw [hpre, Set.mem_ofPred_eq, ray_mem_coneSector_iff hr]
    exact ⟨u₀ + α, ⟨by linarith, le_rfl⟩, rfl⟩
  have h1_mem : φ ⟨.ray ((u₀ + α + β : ℝ) : AddCircle θ) r hr,
      by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]⟩ ∈ S := by
    change _ ∈ φ ⁻¹' S
    rw [hpre, Set.mem_ofPred_eq, ray_mem_coneSector_iff hr]
    refine ⟨u₀, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [show u₀ + α + β = u₀ + θ by linarith, AddCircle.coe_add_period]
  have hs₀ : u₀ + α + β / 2 ∈ Icc (u₀ + α) (u₀ + α + β) := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, ρ', hρ', _, hγt₀⟩ := hγ_hit (u₀ + α + β / 2) hs₀
  have hmem_S : (φ ∘ γ) t₀ ∈ S :=
    Metric.isGeodesicallyConvex_iff.mp hS hseg_X h0_mem h1_mem t₀ ht₀
  have hmem_pre : γ t₀ ∈ φ ⁻¹' S := hmem_S
  rw [hpre, Set.mem_ofPred_eq, hγt₀] at hmem_pre
  exact ray_midpoint_notMem_coneSector hα hβ hsum hρ' hmem_pre

/-- **Cone-sector convexity angle bound**: if a geodesically convex subset `S` pulls back under a
local cone chart `φ` of angle $0 < \theta \le 2\pi$ to the closed cone sector $[u_0, u_0 + \alpha]$
with complementary angle $\beta = \theta - \alpha > 0$, then $\alpha \le \pi$, $\alpha \le \beta$,
and strictly $\alpha < \beta$ whenever $\theta < 2\pi$. -/
theorem coneSector_angle_le_of_isGeodesicallyConvex {X : Type*} [MetricSpace X] {θ r α β u₀ : ℝ}
    [hθ : Fact (0 < θ)] (hθ_le : θ ≤ 2 * Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β = θ) (hr : 0 < r) {S : Set X} (hS : Metric.IsGeodesicallyConvex S)
    (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → X)
    (hφ : Isometry φ) (hpre : φ ⁻¹' S = {x | x.1 ∈ coneSector θ u₀ (u₀ + α)}) :
    α ≤ Real.pi ∧ α ≤ β ∧ (θ < 2 * Real.pi → α < β) := by
  have hle : α ≤ β := by
    by_contra hlt
    have hba : β < α := lt_of_not_ge hlt
    exact coneSector_angle_absurd hα hβ hsum hr hS φ hφ hpre (by linarith) (by linarith)
  refine ⟨by linarith, hle, fun hθ_lt ↦ ?_⟩
  by_contra hle2
  have hba : β ≤ α := le_of_not_gt hle2
  exact coneSector_angle_absurd hα hβ hsum hr hS φ hφ hpre (by linarith) (by linarith)

/-- **Interior cone-sector convexity angle bound**: if `interior S` is geodesically convex and a
surjective local cone chart `φ : closedBall .vertex r → closedBall q r` around `q` pulls `S` back
to the closed cone sector $[u_0, u_0 + \alpha]$, then $\alpha \le \pi$ and $\alpha \le \beta$. -/
theorem coneSector_angle_le_of_isGeodesicallyConvex_interior {X : Type*} [MetricSpace X]
    {θ r α β u₀ : ℝ} [hθ : Fact (0 < θ)] (hθ_le : θ ≤ 2 * Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β = θ) (hr : 0 < r) {q : X} {S : Set X}
    (hS : Metric.IsGeodesicallyConvex (interior S))
    (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r → X)
    (hφ : Isometry φ) (hv : φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q)
    (hrng : Set.range φ = Metric.closedBall q r)
    (hpre : φ ⁻¹' S = {x | x.1 ∈ coneSector θ u₀ (u₀ + α)}) :
    α ≤ Real.pi ∧ α ≤ β := by
  have hle : α ≤ β := by
    by_contra hlt
    have hba : β < α := lt_of_not_ge hlt
    let ε : ℝ := min (α / 2) ((θ / 2 - β) / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hα) (by linarith)
    have hε_alpha : ε ≤ α / 2 := min_le_left _ _
    have hε_theta : ε ≤ (θ / 2 - β) / 4 := min_le_right _ _
    let a : ℝ := u₀ + α - ε
    let Δ : ℝ := β + 2 * ε
    let ρ : ℝ := r / 2
    have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
    have hΔ_half : Δ ≤ θ / 2 := by dsimp [Δ]; linarith
    have hΔ_pi : Δ < Real.pi := by dsimp [Δ]; linarith
    have hρ_pos : 0 < ρ := half_pos hr
    have hρ_lt : ρ < r := half_lt_self hr
    obtain ⟨γ, hγ_seg, hγ_hit⟩ :=
      exists_coneSectorChord_closedBall a hΔ_pos hΔ_pi hΔ_half hρ_pos hρ_lt.le
    have hseg_X := hγ_seg.comp_isometry hφ
    have hpre_sub : {x | x.1 ∈ coneSector θ u₀ (u₀ + α)} ⊆ φ ⁻¹' S := hpre.symm.subset
    have ha_mem : a ∈ Ioo u₀ (u₀ + α) := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hu_eps_mem : u₀ + ε ∈ Ioo u₀ (u₀ + α) := ⟨by linarith, by linarith⟩
    have h0_int : φ ⟨.ray (a : AddCircle θ) ρ hρ_pos,
        by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_lt.le⟩ ∈
        interior S :=
      mem_interior_of_coneSector_mem_Ioo hr hρ_pos hρ_lt ha_mem φ hφ hv hrng hpre_sub
    have h1_int_aux : φ ⟨.ray ((u₀ + ε : ℝ) : AddCircle θ) ρ hρ_pos,
        by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_lt.le⟩ ∈
        interior S :=
      mem_interior_of_coneSector_mem_Ioo hr hρ_pos hρ_lt hu_eps_mem φ hφ hv hrng hpre_sub
    have h1_coe : ((a + Δ : ℝ) : AddCircle θ) = ((u₀ + ε : ℝ) : AddCircle θ) := by
      rw [show a + Δ = u₀ + ε + θ by dsimp [a, Δ]; linarith, AddCircle.coe_add_period]
    have h1_int : φ ⟨.ray ((a + Δ : ℝ) : AddCircle θ) ρ hρ_pos,
        by rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]; exact hρ_lt.le⟩ ∈
        interior S := by
      convert h1_int_aux using 3
      exact Metric.MetricCone.ray_inj.mpr ⟨h1_coe, rfl⟩
    have hs₀ : u₀ + α + β / 2 ∈ Icc a (a + Δ) :=
      ⟨by dsimp [a]; linarith, by dsimp [a, Δ]; linarith⟩
    obtain ⟨t₀, ht₀, ρ', hρ', _, hγt₀⟩ := hγ_hit (u₀ + α + β / 2) hs₀
    have hmem_int : (φ ∘ γ) t₀ ∈ interior S :=
      Metric.isGeodesicallyConvex_iff.mp hS hseg_X h0_int h1_int t₀ ht₀
    have hmem_pre : γ t₀ ∈ φ ⁻¹' S := Set.mem_preimage.mpr (interior_subset hmem_int)
    rw [hpre, Set.mem_ofPred_eq, hγt₀] at hmem_pre
    exact ray_midpoint_notMem_coneSector hα hβ hsum hρ' hmem_pre
  exact ⟨by linarith, hle⟩

end ConeSectorConvexityBounds

/-! ### 3. Specialization to `ConvexPolyhedralSphere.HasConeSectorAngles` -/

section PolyhedralSpecialization

universe u

private lemma hasConeSectorAngles_unpack {P : ConvexPolyhedralSphere.{u}}
    {Hpos Hneg : Set P} {q : P} {α β : ℝ}
    (h : P.HasConeSectorAngles Hpos Hneg q α β) :
    have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
    0 < α ∧ 0 < β ∧ α + β = P.coneAngle q ∧
      ∃ (r : ℝ) (hr : 0 < r)
        (φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (P.coneAngle q))) r → P)
        (u₀ : ℝ),
        Isometry φ ∧
        φ ⟨.vertex, Metric.mem_closedBall_self hr.le⟩ = q ∧
        Set.range φ = Metric.closedBall q r ∧
        φ ⁻¹' Hpos = {x | x.1 ∈ coneSector (P.coneAngle q) u₀ (u₀ + α)} ∧
        φ ⁻¹' Hneg =
          {x | x.1 ∈ coneSector (P.coneAngle q) (u₀ + α) (u₀ + P.coneAngle q)} :=
  h

/-- Closed-half-surface sector angle bounds on an intrinsic convex polyhedral sphere `P`: if
`Hpos` is geodesically convex and has intrinsic cone-sector angles `(α, β)` at `q`, then
$\alpha \le \pi$, $\alpha \le \beta$, and strictly $\alpha < \beta$ whenever `q ∈ P.vertices`. -/
theorem ConvexPolyhedralSphere.HasConeSectorAngles.le_of_isGeodesicallyConvex
    {P : ConvexPolyhedralSphere.{u}} {Hpos Hneg : Set P} {q : P} {α β : ℝ}
    (h : P.HasConeSectorAngles Hpos Hneg q α β) (hHpos : Metric.IsGeodesicallyConvex Hpos) :
    α ≤ Real.pi ∧ α ≤ β ∧ (q ∈ P.vertices → α < β) := by
  have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
  rcases hasConeSectorAngles_unpack h with
    ⟨hα, hβ, hsum, r, hr, φ, u₀, hφ, _, _, hpre_pos, _⟩
  obtain ⟨hα_pi, hα_le, hlt⟩ := coneSector_angle_le_of_isGeodesicallyConvex
    (P.coneAngle_le_two_pi q) hα hβ hsum hr hHpos φ hφ hpre_pos
  refine ⟨hα_pi, hα_le, fun hqV ↦ hlt ?_⟩
  have hcurv := P.curvature_pos_iff_mem_vertices.mpr hqV
  rw [P.curvature_def] at hcurv
  linarith

/-- Interior-half-surface sector angle bounds on an intrinsic convex polyhedral sphere `P`: if
`interior Hpos` is geodesically convex and `Hpos` has intrinsic cone-sector angles `(α, β)` at
`q`, then $\alpha \le \pi$ and $\alpha \le \beta$. -/
theorem ConvexPolyhedralSphere.HasConeSectorAngles.le_of_isGeodesicallyConvex_interior
    {P : ConvexPolyhedralSphere.{u}} {Hpos Hneg : Set P} {q : P} {α β : ℝ}
    (h : P.HasConeSectorAngles Hpos Hneg q α β)
    (hHpos : Metric.IsGeodesicallyConvex (interior Hpos)) :
    α ≤ Real.pi ∧ α ≤ β := by
  have : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
  rcases hasConeSectorAngles_unpack h with
    ⟨hα, hβ, hsum, r, hr, φ, u₀, hφ, hv, hrng, hpre_pos, _⟩
  exact coneSector_angle_le_of_isGeodesicallyConvex_interior
    (P.coneAngle_le_two_pi q) hα hβ hsum hr hHpos φ hφ hv hrng hpre_pos

end PolyhedralSpecialization

/-! ### 4. Sharpness Witnesses -/

section SharpnessWitnesses

private lemma inner_metricConeTwoPi_half_ray {v : AddCircle (2 * Real.pi)} {ρ : ℝ} (hρ : 0 < ρ) :
    let e := Metric.metricConeTwoPiIsometryEquivPlane
    let p₀ : Metric.MetricCone (AddCircle (2 * Real.pi)) :=
      .ray ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) 1 one_pos
    ⟪e p₀, e (.ray v ρ hρ)⟫_ℝ =
      ρ * Real.cos (Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v) := by
  intro e p₀
  have hnorm_p0 : ‖e p₀‖ = 1 := by
    rw [Metric.norm_metricConeTwoPiIsometryEquivPlane, Metric.MetricCone.rad_ray]
  have hnorm_x : ‖e (.ray v ρ hρ)‖ = ρ := by
    rw [Metric.norm_metricConeTwoPiIsometryEquivPlane, Metric.MetricCone.rad_ray]
  have hdist_sq : ‖e p₀ - e (.ray v ρ hρ)‖ ^ 2 =
      1 + ρ ^ 2 - 2 * ρ *
        Real.cos (Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v) := by
    rw [← dist_eq_norm, e.dist_eq, Metric.MetricCone.dist_ray_ray]
    have hnn : 0 ≤ (1 : ℝ) ^ 2 + ρ ^ 2 - 2 * 1 * ρ *
        Real.cos (Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v) := by
      have hc := Real.cos_le_one (Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v)
      nlinarith [sq_nonneg (1 - ρ)]
    rw [Real.sq_sqrt hnn]
    ring
  have hinner_id : ‖e p₀ - e (.ray v ρ hρ)‖ ^ 2 =
      ‖e p₀‖ ^ 2 - 2 * ⟪e p₀, e (.ray v ρ hρ)⟫_ℝ + ‖e (.ray v ρ hρ)‖ ^ 2 := by
    rw [norm_sub_sq_real]
  rw [hnorm_p0, hnorm_x] at hinner_id
  linarith

private lemma mem_coneSector_two_pi_half_iff_inner_nonneg
    (x : Metric.MetricCone (AddCircle (2 * Real.pi))) :
    let e := Metric.metricConeTwoPiIsometryEquivPlane
    let p₀ : Metric.MetricCone (AddCircle (2 * Real.pi)) :=
      .ray ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) 1 one_pos
    x ∈ coneSector (2 * Real.pi) 0 Real.pi ↔ 0 ≤ ⟪e p₀, e x⟫_ℝ := by
  intro e p₀
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  cases x with
  | vertex =>
    dsimp only [e]
    rw [Metric.metricConeTwoPiIsometryEquivPlane_vertex, inner_zero_right]
    simp only [vertex_mem_coneSector, le_refl]
  | ray v ρ hρ =>
    rw [ray_mem_coneSector_iff hρ, inner_metricConeTwoPi_half_ray hρ]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have habs : |Real.pi / 2 - u| ≤ |2 * Real.pi| / 2 := by
        rw [abs_of_pos Real.two_pi_pos, abs_le]
        exact ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩
      have hdist : dist ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
          ((u : ℝ) : AddCircle (2 * Real.pi)) = |Real.pi / 2 - u| := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
        exact (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr habs
      have hca : Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
          ((u : ℝ) : AddCircle (2 * Real.pi)) = |Real.pi / 2 - u| := by
        rw [Metric.coneAngle_def, hdist]
        exact min_eq_left (abs_le.mpr ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1,
          Real.pi_pos]⟩)
      rw [hca, Real.cos_abs, Real.cos_pi_div_two_sub]
      exact mul_nonneg hρ.le (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2)
    · intro hmul
      have hcos_nn : 0 ≤
          Real.cos (Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v) :=
        nonneg_of_mul_nonneg_right hmul hρ
      have hca_le : Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v ≤
          Real.pi / 2 := by
        by_contra hgt
        have hlt : Real.pi / 2 <
            Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v := not_le.mp hgt
        have hcos_neg := Real.strictAntiOn_cos
          ⟨(half_pos Real.pi_pos).le, (half_lt_self Real.pi_pos).le⟩
          (Metric.coneAngle_mem_Icc _ _) hlt
        rw [Real.cos_pi_div_two] at hcos_neg
        linarith
      have hdist_le : dist v ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) ≤ Real.pi / 2 := by
        rw [dist_comm]
        by_contra hgt
        have hlt : Real.pi / 2 <
            dist ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v := not_le.mp hgt
        rcases le_total Real.pi (dist ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v) with
          hpi | hpi
        · have heq : Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v = Real.pi :=
            (Metric.coneAngle_eq_pi_iff _ _).mpr hpi
          linarith [Real.pi_pos]
        · have heq : Metric.coneAngle ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v =
              dist ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) v :=
            min_eq_left hpi
          linarith
      obtain ⟨d, hd_eq, hwd⟩ := addCircle_sub_rep_eq_dist (Real.pi / 2) v
      have hd_le : |d| ≤ Real.pi / 2 := hd_eq ▸ hdist_le
      exact ⟨Real.pi / 2 + d, ⟨by linarith [(abs_le.mp hd_le).1],
        by linarith [(abs_le.mp hd_le).2]⟩, hwd⟩

/-- **Sharpness witness 1**: on a flat cone ($\theta = 2\pi$), the closed half-disk sector
`coneSector (2 * Real.pi) 0 Real.pi` ($\alpha = \beta = \pi$) is geodesically convex. -/
theorem isGeodesicallyConvex_coneSector_two_pi_half :
    Metric.IsGeodesicallyConvex (coneSector (2 * Real.pi) 0 Real.pi) := by
  rw [Metric.isGeodesicallyConvex_iff]
  intro γ x y hγ hx hy t ht
  let e := Metric.metricConeTwoPiIsometryEquivPlane
  let p₀ : Metric.MetricCone (AddCircle (2 * Real.pi)) :=
    .ray ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) 1 one_pos
  have hx_nn : 0 ≤ ⟪e p₀, e x⟫_ℝ := (mem_coneSector_two_pi_half_iff_inner_nonneg x).mp hx
  have hy_nn : 0 ≤ ⟪e p₀, e y⟫_ℝ := (mem_coneSector_two_pi_half_iff_inner_nonneg y).mp hy
  have hseg_plane : TauCeti.IsGeodesicSegment (e ∘ γ) (e x) (e y) :=
    hγ.comp_isometry e.isometry
  have hline : e (γ t) = AffineMap.lineMap (e x) (e y) t :=
    hseg_plane.eq_lineMap ht
  rw [AffineMap.lineMap_apply_module] at hline
  refine (mem_coneSector_two_pi_half_iff_inner_nonneg (γ t)).mpr ?_
  rw [hline, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx_nn) (mul_nonneg ht.1 hy_nn)

/-- **Sharpness witness 2**: on a cone of total angle $\theta = \pi$, the sector
`coneSector Real.pi 0 (Real.pi / 2)` ($\alpha = \beta = \pi / 2$) is NOT geodesically convex. -/
theorem not_isGeodesicallyConvex_coneSector_pi_half :
    ¬ Metric.IsGeodesicallyConvex (coneSector Real.pi 0 (Real.pi / 2)) := by
  intro hS
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hpre : Subtype.val ⁻¹' coneSector Real.pi 0 (0 + Real.pi / 2) =
      {x : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle Real.pi)) 1 |
        x.1 ∈ coneSector Real.pi 0 (0 + Real.pi / 2)} := by
    rfl
  rw [zero_add] at hpre
  obtain ⟨_, _, hlt⟩ := coneSector_angle_le_of_isGeodesicallyConvex
    (θ := Real.pi) (r := 1) (α := Real.pi / 2) (β := Real.pi / 2) (u₀ := 0)
    (by linarith [Real.pi_pos]) (half_pos Real.pi_pos) (half_pos Real.pi_pos)
    (by ring) one_pos hS Subtype.val isometry_subtype_coe (by simpa [zero_add] using hpre)
  have hpi_lt : Real.pi < 2 * Real.pi := by linarith [Real.pi_pos]
  exact (hlt hpi_lt).false

end SharpnessWitnesses

end PolyhedralSurface
