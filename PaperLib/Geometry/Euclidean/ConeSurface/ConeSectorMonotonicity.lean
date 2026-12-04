/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.EuclideanConeSurface.ConvexPolyhedral

import PaperLib.Geometry.Euclidean.ConeSurface.FlatBallChart
import PaperLib.Geometry.EuclideanConeSurface.ConeSectorConvexity
import PaperLib.Geometry.EuclideanConeSurface.PlanarDoubleSphere

/-!
# Cone-Sector Inclusion Monotonicity and Geodesic Convexity Witnesses

This module proves inclusion monotonicity of intrinsic cone-sector angles on arbitrary metric
spaces and on intrinsic convex polyhedral spheres (`PolyhedralSurface.ConvexPolyhedralSphere`),
together with non-emptiness of `ConvexPolyhedralSphere.{0}` and concrete non-degenerate closed
geodesically convex subset witnesses (both with nonempty interior and with empty interior),
under standard Lean axioms.

## Main results

- `PaperLib.PolyhedralSurface.coneSector_angle_le_of_subset`: inclusion monotonicity for
  apex-fixing isometric cone-sector charts on any `MetricSpace X` (`H₁ ⊆ H₂ → α₁ ≤ α₂ ∧ β₂ ≤ β₁`).
- `PaperLib.PolyhedralSurface.hasConeSectorAngles_leftAngle_le_of_subset`: inclusion monotonicity
  for the left intrinsic cone-sector angle (`α₁ ≤ α₂`) on `ConvexPolyhedralSphere`.
- `PaperLib.PolyhedralSurface.hasConeSectorAngles_rightAngle_le_of_subset`: inclusion monotonicity
  for the right intrinsic cone-sector angle (`β₂ ≤ β₁`) on `ConvexPolyhedralSphere`.
- `PaperLib.PolyhedralSurface.nonempty_convexPolyhedralSphere`: non-emptiness of
  `ConvexPolyhedralSphere.{0}` witnessed by the metric double of the unit square in `ℝ²`.
- `PaperLib.PolyhedralSurface.exists_proper_closed_geodesicallyConvex_nonempty_interior`: every
  `ConvexPolyhedralSphere` admits a proper closed geodesically convex ball around a vertex with
  nonempty interior.
- `PaperLib.PolyhedralSurface.exists_nontrivial_closed_geodesicallyConvex_empty_interior`: every
  `ConvexPolyhedralSphere` admits a nontrivial closed geodesically convex segment inside a flat ball
  chart with empty interior.

## References

- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, Providence, RI, 2001, Chapters 2--3.
- A. D. Alexandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, Translations of
  Mathematical Monographs, vol. 15, American Mathematical Society, Providence, RI, 1967/2002,
  Chapter II.
-/

public section

universe u

open Set Metric Topology
open scoped EuclideanGeometry

namespace PaperLib.PolyhedralSurface

open _root_.PolyhedralSurface

/-! ### 1. Inclusion Monotonicity for Metric Cone Charts -/

section ConeSectorMonotonicity

private lemma norm_coe_addCircle_le_abs {θ : ℝ} [hθ : Fact (0 < θ)] (u : ℝ) :
    ‖(u : AddCircle θ)‖ ≤ |u| := by
  have hθ_pos : 0 < θ := hθ.out
  by_cases hle : |u| ≤ |θ| / 2
  · rw [(AddCircle.norm_coe_eq_abs_iff θ hθ_pos.ne').mpr hle]
  · exact (AddCircle.norm_le_half_period θ hθ_pos.ne').trans (le_of_not_ge hle)

private lemma coneAngle_addCircle_eq_dist {θ : ℝ} [hθ : Fact (0 < θ)] (hθ_le : θ ≤ 2 * Real.pi)
    (v w : AddCircle θ) :
    Metric.coneAngle v w = dist v w := by
  have hθ_pos : 0 < θ := hθ.out
  rw [Metric.coneAngle_def, min_eq_left_iff, dist_eq_norm]
  calc
    ‖v - w‖ ≤ |θ| / 2 := AddCircle.norm_le_half_period θ hθ_pos.ne'
    _ = θ / 2 := by rw [abs_of_pos hθ_pos]
    _ ≤ Real.pi := by linarith

private lemma ray_mem_closedBall {Y : Type*} [PseudoMetricSpace Y] {r ρ : ℝ} (x : Y)
    (hρ : 0 < ρ) (hle : ρ ≤ r) :
    Metric.MetricCone.ray x ρ hρ ∈ Metric.closedBall (.vertex : Metric.MetricCone Y) r := by
  rw [Metric.mem_closedBall, Metric.MetricCone.dist_ray_vertex]
  exact hle

private noncomputable def localConeRayEquiv {X : Type*} [MetricSpace X] {θ r₁ r₂ : ℝ}
    [hθ : Fact (0 < θ)] (hθ_le : θ ≤ 2 * Real.pi) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {q : X}
    (φ₁ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₁ → X)
    (φ₂ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₂ → X)
    (hφ₁ : Isometry φ₁) (hφ₂ : Isometry φ₂)
    (hv₁ : φ₁ ⟨.vertex, Metric.mem_closedBall_self hr₁.le⟩ = q)
    (hv₂ : φ₂ ⟨.vertex, Metric.mem_closedBall_self hr₂.le⟩ = q)
    (hrng₁ : Set.range φ₁ = Metric.closedBall q r₁)
    (hrng₂ : Set.range φ₂ = Metric.closedBall q r₂) :
    {e : AddCircle θ ≃ᵢ AddCircle θ //
      ∀ v : AddCircle θ,
        φ₂ ⟨.ray (e v) (min r₁ r₂) (lt_min hr₁ hr₂),
            ray_mem_closedBall _ (lt_min hr₁ hr₂) (min_le_right _ _)⟩ =
          φ₁ ⟨.ray v (min r₁ r₂) (lt_min hr₁ hr₂),
            ray_mem_closedBall _ (lt_min hr₁ hr₂) (min_le_left _ _)⟩} := by
  have hρ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hmatch : ∀ {ra rb : ℝ} (hra : 0 < ra) (hrb : 0 < rb) (hρa : min r₁ r₂ ≤ ra)
      (hρb : min r₁ r₂ ≤ rb)
      (φa : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) ra → X)
      (φb : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) rb → X),
      Isometry φa → Isometry φb →
      φa ⟨.vertex, Metric.mem_closedBall_self hra.le⟩ = q →
      φb ⟨.vertex, Metric.mem_closedBall_self hrb.le⟩ = q →
      Set.range φb = Metric.closedBall q rb →
      ∀ v : AddCircle θ, ∃ w : AddCircle θ,
        φb ⟨.ray w (min r₁ r₂) hρ, ray_mem_closedBall w hρ hρb⟩ =
          φa ⟨.ray v (min r₁ r₂) hρ, ray_mem_closedBall v hρ hρa⟩ := by
    intro ra rb hra hrb hρa hρb φa φb hφa hφb hva hvb hrngb v
    let xa : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) ra :=
      ⟨.ray v (min r₁ r₂) hρ, ray_mem_closedBall v hρ hρa⟩
    have hd_q : dist (φa xa) q = min r₁ r₂ := by
      rw [← hva, hφa.dist_eq]
      exact Metric.MetricCone.dist_ray_vertex v (min r₁ r₂) hρ
    obtain ⟨⟨z, hz_ball⟩, hzb⟩ : φa xa ∈ Set.range φb := by
      rw [hrngb, Metric.mem_closedBall, hd_q]
      exact hρb
    have hd_z : dist z .vertex = min r₁ r₂ := by
      have h1 : dist (φb ⟨z, hz_ball⟩) (φb ⟨.vertex, Metric.mem_closedBall_self hrb.le⟩) =
          min r₁ r₂ := by
        rw [hzb, hvb, hd_q]
      rwa [hφb.dist_eq] at h1
    cases z with
    | vertex =>
      simp only [Metric.MetricCone.dist_vertex_self] at hd_z
      linarith
    | ray w r' hr' =>
      simp only [Metric.MetricCone.dist_ray_vertex] at hd_z
      subst hd_z
      exact ⟨w, hzb⟩
  have hf_mem := hmatch hr₁ hr₂ (min_le_left _ _) (min_le_right _ _) φ₁ φ₂ hφ₁ hφ₂ hv₁ hv₂ hrng₂
  have hg_mem := hmatch hr₂ hr₁ (min_le_right _ _) (min_le_left _ _) φ₂ φ₁ hφ₂ hφ₁ hv₂ hv₁ hrng₁
  let toFun : AddCircle θ → AddCircle θ := fun v ↦ Classical.choose (hf_mem v)
  have htoFun : ∀ v, φ₂ ⟨.ray (toFun v) (min r₁ r₂) hρ,
      ray_mem_closedBall _ hρ (min_le_right _ _)⟩ =
      φ₁ ⟨.ray v (min r₁ r₂) hρ, ray_mem_closedBall _ hρ (min_le_left _ _)⟩ :=
    fun v ↦ Classical.choose_spec (hf_mem v)
  let invFun : AddCircle θ → AddCircle θ := fun w ↦ Classical.choose (hg_mem w)
  have hinvFun : ∀ w, φ₁ ⟨.ray (invFun w) (min r₁ r₂) hρ,
      ray_mem_closedBall _ hρ (min_le_left _ _)⟩ =
      φ₂ ⟨.ray w (min r₁ r₂) hρ, ray_mem_closedBall _ hρ (min_le_right _ _)⟩ :=
    fun w ↦ Classical.choose_spec (hg_mem w)
  have hleft : Function.LeftInverse invFun toFun := fun v ↦
    (Metric.MetricCone.ray_inj.mp
      (congrArg Subtype.val (hφ₁.injective ((hinvFun _).trans (htoFun v))))).left
  have hright : Function.RightInverse invFun toFun := fun w ↦
    (Metric.MetricCone.ray_inj.mp
      (congrArg Subtype.val (hφ₂.injective ((htoFun _).trans (hinvFun w))))).left
  have hiso : Isometry toFun := by
    refine Isometry.of_dist_eq fun v₁ v₂ ↦ ?_
    set ρ : ℝ := min r₁ r₂
    have hd_cone : dist (Metric.MetricCone.ray (toFun v₁) ρ hρ) (.ray (toFun v₂) ρ hρ) =
        dist (Metric.MetricCone.ray v₁ ρ hρ) (.ray v₂ ρ hρ) := by
      change dist
          (⟨.ray (toFun v₁) ρ hρ, ray_mem_closedBall _ hρ (min_le_right _ _)⟩ :
            Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₂)
          ⟨.ray (toFun v₂) ρ hρ, ray_mem_closedBall _ hρ (min_le_right _ _)⟩ =
        dist
          (⟨.ray v₁ ρ hρ, ray_mem_closedBall _ hρ (min_le_left _ _)⟩ :
            Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₁)
          ⟨.ray v₂ ρ hρ, ray_mem_closedBall _ hρ (min_le_left _ _)⟩
      rw [← hφ₂.dist_eq, htoFun v₁, htoFun v₂, hφ₁.dist_eq]
    rw [Metric.MetricCone.dist_ray_ray, Metric.MetricCone.dist_ray_ray] at hd_cone
    have hsq := congrArg (· ^ 2) hd_cone
    have hc₁ : 0 ≤ ρ ^ 2 + ρ ^ 2 - 2 * ρ * ρ * Real.cos (Metric.coneAngle (toFun v₁) (toFun v₂)) :=
      by nlinarith [Real.cos_le_one (Metric.coneAngle (toFun v₁) (toFun v₂)), sq_nonneg ρ]
    have hc₂ : 0 ≤ ρ ^ 2 + ρ ^ 2 - 2 * ρ * ρ * Real.cos (Metric.coneAngle v₁ v₂) :=
      by nlinarith [Real.cos_le_one (Metric.coneAngle v₁ v₂), sq_nonneg ρ]
    rw [Real.sq_sqrt hc₁, Real.sq_sqrt hc₂] at hsq
    have hcos_eq : Real.cos (Metric.coneAngle (toFun v₁) (toFun v₂)) =
        Real.cos (Metric.coneAngle v₁ v₂) :=
      mul_left_cancel₀ (by positivity : 2 * ρ * ρ ≠ 0) (by linarith)
    have hang_eq :=
      Real.injOn_cos (Metric.coneAngle_mem_Icc _ _) (Metric.coneAngle_mem_Icc _ _) hcos_eq
    rwa [coneAngle_addCircle_eq_dist hθ_le, coneAngle_addCircle_eq_dist hθ_le] at hang_eq
  exact ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
           isometry_toFun := hiso }, htoFun⟩

private lemma arc_sub_imp_angle_le {θ α₁ β₁ α₂ β₂ u₁ u₂ : ℝ} [hθ : Fact (0 < θ)]
    (hα₁ : 0 < α₁) (hsum₁ : α₁ + β₁ = θ) (hβ₂ : 0 < β₂) (hsum₂ : α₂ + β₂ = θ)
    (e : AddCircle θ ≃ᵢ AddCircle θ)
    (hsub : e '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₁ (u₁ + α₁)) ⊆
      (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₂ (u₂ + α₂)) :
    α₁ ≤ α₂ ∧ β₂ ≤ β₁ := by
  have hθ_pos : 0 < θ := hθ.out
  have hd_le_of_mem_arc : ∀ {v a : ℝ} {x y : AddCircle θ},
      x ∈ (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc v (v + a) →
      y ∈ (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc v (v + a) → dist x y ≤ a := by
    rintro v a _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
    exact (norm_coe_addCircle_le_abs (s - t)).trans
      (abs_sub_le_iff.mpr ⟨by linarith [hs.right, ht.left], by linarith [ht.right, hs.left]⟩)
  by_cases hle₁ : α₁ ≤ θ / 2
  · have hx := hsub ⟨(u₁ : AddCircle θ), ⟨u₁, ⟨le_rfl, by linarith⟩, rfl⟩, rfl⟩
    have hy :=
      hsub ⟨((u₁ + α₁ : ℝ) : AddCircle θ), ⟨u₁ + α₁, ⟨by linarith, le_rfl⟩, rfl⟩, rfl⟩
    have hd_endpoints : dist (u₁ : AddCircle θ) ((u₁ + α₁ : ℝ) : AddCircle θ) = α₁ := by
      have hdiff : (u₁ : AddCircle θ) - ((u₁ + α₁ : ℝ) : AddCircle θ) =
          -((α₁ : ℝ) : AddCircle θ) := by
        rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_neg]
        congr 1
        ring
      rw [dist_eq_norm, hdiff, norm_neg,
        (AddCircle.norm_coe_eq_abs_iff θ hθ_pos.ne').mpr
          (by rw [abs_of_pos hα₁, abs_of_pos hθ_pos]; linarith),
        abs_of_pos hα₁]
    have hd_img := hd_le_of_mem_arc hx hy
    rw [e.isometry.dist_eq, hd_endpoints] at hd_img
    exact ⟨hd_img, by linarith⟩
  · have hgt₁ : θ / 2 < α₁ := lt_of_not_ge hle₁
    have hge₂ : θ / 2 ≤ α₂ := by
      by_contra hlt₂
      have hx := hsub ⟨(u₁ : AddCircle θ), ⟨u₁, ⟨le_rfl, by linarith⟩, rfl⟩, rfl⟩
      have hy := hsub ⟨((u₁ + θ / 2 : ℝ) : AddCircle θ),
        ⟨u₁ + θ / 2, ⟨by linarith, by linarith [hgt₁]⟩, rfl⟩, rfl⟩
      have hd_half : dist (u₁ : AddCircle θ) ((u₁ + θ / 2 : ℝ) : AddCircle θ) = θ / 2 := by
        have hdiff : ((u₁ + θ / 2 : ℝ) : AddCircle θ) - (u₁ : AddCircle θ) =
            ((θ / 2 : ℝ) : AddCircle θ) := by
          rw [← QuotientAddGroup.mk_sub]
          congr 1
          ring
        rw [dist_comm, dist_eq_norm, hdiff, AddCircle.norm_half_period_eq, abs_of_pos hθ_pos]
      have hd_img := hd_le_of_mem_arc hx hy
      rw [e.isometry.dist_eq, hd_half] at hd_img
      linarith
    have hnot_in_arc₂ : ∀ t ∈ Ioo (u₂ + α₂) (u₂ + θ),
        (t : AddCircle θ) ∉ (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₂ (u₂ + α₂) := by
      rintro t ht ⟨u, hu, hut⟩
      obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hut
      dsimp at hk
      rw [zsmul_eq_mul] at hk
      have hk_pos_real : (0 : ℝ) < k := by nlinarith [ht.left, hu.right]
      have hk_lt1_real : (k : ℝ) < 1 := by nlinarith [ht.right, hu.left]
      have hk_pos : 0 < k := by exact_mod_cast hk_pos_real
      have hk_lt1 : k < 1 := by exact_mod_cast hk_lt1_real
      omega
    have hcov₁ : ∀ z : AddCircle θ,
        z ∈ (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₁ (u₁ + α₁) ∨
          z ∈ (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc (u₁ + α₁) (u₁ + θ) := by
      intro z
      obtain ⟨t, _, rfl⟩ := QuotientAddGroup.mk_surjective z
      let k : ℤ := ⌊(t - u₁) / θ⌋
      let s : ℝ := t - k * θ
      have hs_ge : u₁ ≤ s := by
        have hfl := (le_div_iff₀ hθ_pos).mp (Int.floor_le ((t - u₁) / θ))
        dsimp [s]
        linarith
      have hs_le : s ≤ u₁ + θ := by
        have hfl := (div_lt_iff₀ hθ_pos).mp (Int.lt_floor_add_one ((t - u₁) / θ))
        dsimp [s]
        linarith
      have hcoe : (s : AddCircle θ) = (t : AddCircle θ) :=
        QuotientAddGroup.eq.mpr ⟨k, by dsimp [s]; rw [zsmul_eq_mul]; ring⟩
      by_cases hsa : s ≤ u₁ + α₁
      · exact Or.inl ⟨s, ⟨hs_ge, hsa⟩, hcoe⟩
      · exact Or.inr ⟨s, ⟨le_of_not_ge hsa, hs_le⟩, hcoe⟩
    have hcompl_sub : ∀ t ∈ Ioo (u₂ + α₂) (u₂ + θ),
        e.symm (t : AddCircle θ) ∈
          (fun u : ℝ ↦ (u : AddCircle θ)) '' Icc (u₁ + α₁) (u₁ + θ) := by
      intro t ht
      rcases hcov₁ (e.symm (t : AddCircle θ)) with hin₁ | hin₂
      · exfalso
        refine hnot_in_arc₂ t ht ?_
        have himg : e (e.symm (t : AddCircle θ)) ∈
            e '' ((fun u : ℝ ↦ (u : AddCircle θ)) '' Icc u₁ (u₁ + α₁)) := ⟨_, hin₁, rfl⟩
        rw [e.apply_symm_apply] at himg
        exact hsub himg
      · exact hin₂
    have hβ_eps : ∀ ε : ℝ, 0 < ε → ε < β₂ / 2 → β₂ - 2 * ε ≤ β₁ := by
      intro ε hε_pos hε_lt
      let t₁ : ℝ := u₂ + α₂ + ε
      let t₂ : ℝ := u₂ + θ - ε
      have hd_t : dist (t₁ : AddCircle θ) (t₂ : AddCircle θ) = β₂ - 2 * ε := by
        have hdiff : (t₂ : AddCircle θ) - (t₁ : AddCircle θ) =
            ((β₂ - 2 * ε : ℝ) : AddCircle θ) := by
          rw [← QuotientAddGroup.mk_sub]
          congr 1
          dsimp [t₁, t₂]
          linarith
        have hpos_d : 0 < β₂ - 2 * ε := by linarith
        rw [dist_comm, dist_eq_norm, hdiff,
          (AddCircle.norm_coe_eq_abs_iff θ hθ_pos.ne').mpr
            (by rw [abs_of_pos hpos_d, abs_of_pos hθ_pos]; linarith),
          abs_of_pos hpos_d]
      have heq_u₁ : u₁ + θ = (u₁ + α₁) + β₁ := by linarith
      have hc₁ := hcompl_sub t₁ ⟨by linarith, by linarith⟩
      have hc₂ := hcompl_sub t₂ ⟨by linarith, by linarith⟩
      rw [heq_u₁] at hc₁ hc₂
      have hd_symm := hd_le_of_mem_arc hc₁ hc₂
      rwa [e.symm.isometry.dist_eq, hd_t] at hd_symm
    have hβ_le : β₂ ≤ β₁ := by
      by_contra hlt_b
      have hdiff_pos : 0 < β₂ - β₁ := sub_pos.mpr (lt_of_not_ge hlt_b)
      let ε : ℝ := min (β₂ / 4) ((β₂ - β₁) / 4)
      have hle := hβ_eps ε (lt_min (by linarith [hβ₂]) (by linarith [hdiff_pos]))
        ((min_le_left _ _).trans_lt (by linarith [hβ₂]))
      have hε_le2 : ε ≤ (β₂ - β₁) / 4 := min_le_right _ _
      linarith
    exact ⟨by linarith, hβ_le⟩

/-- Inclusion monotonicity for explicit cone-sector charts on a metric space `X`: if `H₁ ⊆ H₂`
around `q : X` and two apex-fixing isometric cone charts of angle `θ ≤ 2π` pull `H₁` and `H₂`
back to `coneSector θ u₁ (u₁ + α₁)` and `coneSector θ u₂ (u₂ + α₂)`, then `α₁ ≤ α₂` and
`β₂ ≤ β₁`. -/
theorem coneSector_angle_le_of_subset {X : Type*} [MetricSpace X] {θ r₁ r₂ α₁ β₁ α₂ β₂ u₁ u₂ : ℝ}
    [hθ : Fact (0 < θ)] (hθ_le : θ ≤ 2 * Real.pi)
    (hα₁ : 0 < α₁) (hsum₁ : α₁ + β₁ = θ) (hβ₂ : 0 < β₂) (hsum₂ : α₂ + β₂ = θ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {q : X} {H₁ H₂ : Set X}
    (φ₁ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₁ → X)
    (φ₂ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₂ → X)
    (hφ₁ : Isometry φ₁) (hφ₂ : Isometry φ₂)
    (hv₁ : φ₁ ⟨.vertex, Metric.mem_closedBall_self hr₁.le⟩ = q)
    (hv₂ : φ₂ ⟨.vertex, Metric.mem_closedBall_self hr₂.le⟩ = q)
    (hrng₁ : Set.range φ₁ = Metric.closedBall q r₁)
    (hrng₂ : Set.range φ₂ = Metric.closedBall q r₂)
    (hpos₁ : φ₁ ⁻¹' H₁ = {x | x.val ∈ coneSector θ u₁ (u₁ + α₁)})
    (hpos₂ : φ₂ ⁻¹' H₂ = {x | x.val ∈ coneSector θ u₂ (u₂ + α₂)})
    (hsub : H₁ ⊆ H₂) :
    α₁ ≤ α₂ ∧ β₂ ≤ β₁ := by
  obtain ⟨e, he⟩ := localConeRayEquiv hθ_le hr₁ hr₂ φ₁ φ₂ hφ₁ hφ₂ hv₁ hv₂ hrng₁ hrng₂
  have hρ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  refine arc_sub_imp_angle_le (u₁ := u₁) (u₂ := u₂) hα₁ hsum₁ hβ₂ hsum₂ e ?_
  rintro _ ⟨v, hv_arc, rfl⟩
  have hmem₁ : (⟨.ray v (min r₁ r₂) hρ, ray_mem_closedBall v hρ (min_le_left _ _)⟩ :
      Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₁) ∈ φ₁ ⁻¹' H₁ := by
    rw [hpos₁, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ]
    exact hv_arc
  have hmem₂ : (⟨.ray (e v) (min r₁ r₂) hρ, ray_mem_closedBall (e v) hρ (min_le_right _ _)⟩ :
      Metric.closedBall (.vertex : Metric.MetricCone (AddCircle θ)) r₂) ∈ φ₂ ⁻¹' H₂ := by
    simp only [Set.mem_preimage] at hmem₁ ⊢
    rw [he v]
    exact hsub hmem₁
  rw [hpos₂, Set.mem_ofPred_eq, ray_mem_coneSector_iff hρ] at hmem₂
  exact hmem₂

end ConeSectorMonotonicity

/-! ### 2. Monotonicity of `ConvexPolyhedralSphere.HasConeSectorAngles` -/

section PolyhedralSectorMonotonicity

private lemma hasConeSectorAngles_angle_le_of_subset
    {P : ConvexPolyhedralSphere.{u}} {H₁ H₁' H₂ H₂' : Set P} {q : P} {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : P.HasConeSectorAngles H₁ H₁' q α₁ β₁)
    (h₂ : P.HasConeSectorAngles H₂ H₂' q α₂ β₂)
    (hsub : H₁ ⊆ H₂) :
    α₁ ≤ α₂ ∧ β₂ ≤ β₁ := by
  have hθ_fact : Fact (0 < P.coneAngle q) := ⟨P.coneAngle_pos q⟩
  rcases ConvexPolyhedralSphere.hasConeSectorAngles_iff.mp h₁ with
    ⟨hα₁, _, hsum₁, r₁, hr₁, φ₁, u₁, hφ₁, hv₁, hrng₁, hpos₁, _⟩
  rcases ConvexPolyhedralSphere.hasConeSectorAngles_iff.mp h₂ with
    ⟨_, hβ₂, hsum₂, r₂, hr₂, φ₂, u₂, hφ₂, hv₂, hrng₂, hpos₂, _⟩
  exact coneSector_angle_le_of_subset (P.coneAngle_le_two_pi q)
    hα₁ hsum₁ hβ₂ hsum₂ hr₁ hr₂ φ₁ φ₂ hφ₁ hφ₂ hv₁ hv₂ hrng₁ hrng₂
    hpos₁ hpos₂ hsub

/-- Inclusion monotonicity for the left intrinsic cone-sector angle on
`ConvexPolyhedralSphere`: if `(H₁, H₁')` and `(H₂, H₂')` have intrinsic cone-sector angles
`(α₁, β₁)` and `(α₂, β₂)` at `q : P` and `H₁ ⊆ H₂`, then `α₁ ≤ α₂`. -/
theorem hasConeSectorAngles_leftAngle_le_of_subset
    {P : ConvexPolyhedralSphere.{u}} {H₁ H₁' H₂ H₂' : Set P} {q : P} {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : P.HasConeSectorAngles H₁ H₁' q α₁ β₁)
    (h₂ : P.HasConeSectorAngles H₂ H₂' q α₂ β₂)
    (hsub : H₁ ⊆ H₂) :
    α₁ ≤ α₂ :=
  (hasConeSectorAngles_angle_le_of_subset h₁ h₂ hsub).left

/-- Inclusion monotonicity for the right intrinsic cone-sector angle on
`ConvexPolyhedralSphere`: if `(H₁, H₁')` and `(H₂, H₂')` have intrinsic cone-sector angles
`(α₁, β₁)` and `(α₂, β₂)` at `q : P` and `H₁ ⊆ H₂`, then `β₂ ≤ β₁`. -/
theorem hasConeSectorAngles_rightAngle_le_of_subset
    {P : ConvexPolyhedralSphere.{u}} {H₁ H₁' H₂ H₂' : Set P} {q : P} {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : P.HasConeSectorAngles H₁ H₁' q α₁ β₁)
    (h₂ : P.HasConeSectorAngles H₂ H₂' q α₂ β₂)
    (hsub : H₁ ⊆ H₂) :
    β₂ ≤ β₁ :=
  (hasConeSectorAngles_angle_le_of_subset h₁ h₂ hsub).right

end PolyhedralSectorMonotonicity

/-! ### 3. Non-Degenerate Convex Polyhedral Sphere and Convexity Witnesses -/

section ConvexityWitnesses

/-- The type of intrinsic convex polyhedral spheres is nonempty (witnessed by the metric double
of the unit square in `ℝ²`). -/
theorem nonempty_convexPolyhedralSphere : Nonempty (ConvexPolyhedralSphere.{0}) := by
  have hconv := isStrictlyPosConvex_axisSquarePolygon one_pos
  let sq := axisSquarePolygon 1
  let verts : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image sq
  have hcarrier : sq.hull ℝ = convexHull ℝ (verts : Set _) := by
    rw [_root_.Polygon.hull_def, _root_.Polygon.vertexSet_def]
    congr 1
    ext x
    simp [verts]
  let K₂ : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := sq.hull ℝ
      convex' := hcarrier ▸ convex_convexHull ℝ _
      isCompact' := hcarrier ▸ verts.finite_toSet.isCompact_convexHull ℝ
      nonempty' := ⟨sq 0, _root_.Polygon.apply_mem_hull ℝ sq 0⟩ }
  have hfr : Nonempty (frontier (K₂ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    K₂.frontier_nonempty.to_subtype
  obtain ⟨P, _, _, _⟩ := PlanarBodyDouble.exists_convexPolyhedralSphere K₂ ⟨verts, hcarrier.symm⟩
    ⟨_, hconv.centroid_mem_interior_hull⟩
  exact ⟨P⟩

/-- Non-degenerate proper curved-disk witness: on every `P : ConvexPolyhedralSphere.{u}`, a small
closed geodesic ball around a vertex `v ∈ P.vertices` is closed, geodesically convex, proper
(`S ≠ Set.univ`), has nonempty interior, and contains `v`. -/
theorem exists_proper_closed_geodesicallyConvex_nonempty_interior
    (P : ConvexPolyhedralSphere.{u}) :
    ∃ (S : Set P) (v : P),
      IsClosed S ∧ Metric.IsGeodesicallyConvex S ∧ S ≠ Set.univ ∧ (interior S).Nonempty ∧
        v ∈ P.vertices ∧ v ∈ S := by
  obtain ⟨v, hvV, w, _, hvw⟩ := Finset.one_lt_card.mp
    (by linarith [P.three_le_card_vertices] : 1 < P.vertices.card)
  have hθ_fact : Fact (0 < P.coneAngle v) := ⟨P.coneAngle_pos v⟩
  obtain ⟨r, hr, φ, hφ, hv_vert, hrng⟩ := P.hasConeNeighborhood v
  have hdist_pos : 0 < dist v w := dist_pos.mpr hvw
  set ρ : ℝ := min (r / 3) (dist v w / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨Metric.closedBall v ρ, v, Metric.isClosed_closedBall,
    Metric.isGeodesicallyConvex_closedBall_of_coneChart hr hρ_pos.le (min_le_left _ _)
      hφ hv_vert hrng, fun huniv ↦ ?_,
    ⟨v, mem_interior.mpr ⟨Metric.ball v ρ, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self hρ_pos⟩⟩, hvV, Metric.mem_closedBall_self hρ_pos.le⟩
  have hw_mem : dist v w ≤ ρ := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (huniv.symm ▸ Set.mem_univ w)
  linarith [min_le_right (r / 3) (dist v w / 2)]

private lemma norm_toLp_two_fst (a : ℝ) : ‖WithLp.toLp 2 ![a, 0]‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_toLp_two_snd (b : ℝ) : ‖WithLp.toLp 2 ![0, b]‖ = |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- Non-degenerate empty-interior geodesically convex witness: on every
`P : ConvexPolyhedralSphere.{u}`, a straight geodesic segment inside a flat ball chart around a
non-vertex point is closed, geodesically convex, has empty interior, and is nontrivial. -/
theorem exists_nontrivial_closed_geodesicallyConvex_empty_interior
    (P : ConvexPolyhedralSphere.{u}) :
    ∃ S : Set P,
      IsClosed S ∧ Metric.IsGeodesicallyConvex S ∧ interior S = ∅ ∧ S.Nontrivial := by
  obtain ⟨p, r, hr, ψ, hψ, hψ0, hψ_rng, _⟩ := exists_flatBallChart_disjoint_vertices P
  let u : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 4, 0]
  have hu_ρ : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 3) :=
    Metric.mem_closedBall_self (by positivity)
  have hv_ρ : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 3) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_toLp_two_fst, abs_of_pos (by positivity)]
    linarith
  have hu_r : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r :=
    Metric.closedBall_subset_closedBall (by linarith) hu_ρ
  have hv_r : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r :=
    Metric.closedBall_subset_closedBall (by linarith) hv_ρ
  let γ : ℝ → P := Metric.flatBallChartSegment ψ hu_r hv_r
  have hγ_apply : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1),
      γ t = ψ ⟨AffineMap.lineMap u v t, Metric.lineMap_mem_closedBall_zero hu_r hv_r ht⟩ :=
    fun ht ↦ flatBallChartSegment_apply_of_le_third hr (by positivity : (0 : ℝ) ≤ r / 3) le_rfl
      hψ hψ0 hψ_rng hu_ρ hv_ρ hu_r hv_r ht
  have hγ_seg := Metric.isGeodesicSegment_flatBallChartSegment hψ hu_r hv_r
  refine ⟨γ '' Icc (0 : ℝ) 1,
    (isCompact_Icc.image_of_continuousOn hγ_seg.continuousOn).isClosed, ?_, ?_, ?_⟩
  · rw [Metric.isGeodesicallyConvex_iff]
    rintro τ _ _ hτ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩ t ht
    rw [hγ_apply hs₁, hγ_apply hs₂] at hτ
    have hτt := Metric.eq_lineMap_of_flatBallChart hr (by positivity : (0 : ℝ) ≤ r / 3) le_rfl
      hψ hψ0 hψ_rng (Metric.lineMap_mem_closedBall_zero hu_ρ hv_ρ hs₁)
      (Metric.lineMap_mem_closedBall_zero hu_ρ hv_ρ hs₂)
      (Metric.lineMap_mem_closedBall_zero hu_r hv_r hs₁)
      (Metric.lineMap_mem_closedBall_zero hu_r hv_r hs₂) hτ ht
    have hs : (1 - t) * s₁ + t * s₂ ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [hs₁.left, hs₂.left, ht.left, ht.right],
        by nlinarith [hs₁.right, hs₂.right, ht.left, ht.right]⟩
    refine ⟨(1 - t) * s₁ + t * s₂, hs, ?_⟩
    rw [hγ_apply hs, hτt]
    congr 1
    apply Subtype.ext
    simp only [AffineMap.lineMap_apply_module, u, smul_zero, zero_add]
    rw [smul_smul, smul_smul, ← add_smul]
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨s, hs, rfl⟩ := interior_subset hx
    set ε : ℝ := min (δ / 2) (r / 4)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    let w : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap u v s
    let w' : EuclideanSpace ℝ (Fin 2) := w + WithLp.toLp 2 ![0, ε]
    have hw_norm : ‖w‖ ≤ r / 4 := by
      have hu4 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 4) :=
        Metric.mem_closedBall_self (by positivity)
      have hv4 : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_toLp_two_fst, abs_of_pos (by positivity)]
      have hw4 := Metric.lineMap_mem_closedBall_zero hu4 hv4 hs
      rwa [Metric.mem_closedBall, dist_zero_right] at hw4
    have hw'_r : w' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖w'‖ ≤ ‖w‖ + ‖WithLp.toLp 2 ![0, ε]‖ := norm_add_le _ _
        _ = ‖w‖ + ε := by rw [norm_toLp_two_snd, abs_of_pos hε_pos]
        _ ≤ r := by linarith [min_le_right (δ / 2) (r / 4)]
    have hmem_ball : ψ ⟨w', hw'_r⟩ ∈ Metric.ball (γ s) δ := by
      rw [Metric.mem_ball, hγ_apply hs, hψ.dist_eq, Subtype.dist_eq, dist_eq_norm,
        add_sub_cancel_left, norm_toLp_two_snd, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    obtain ⟨s', hs', hs'_eq⟩ := interior_subset (hball hmem_ball)
    rw [hγ_apply hs'] at hs'_eq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (congrArg Subtype.val (hψ.injective hs'_eq))
    simp only [w', w, AffineMap.lineMap_apply_module, u, v, PiLp.add_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, mul_zero, zero_add, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    linarith
  · refine ⟨γ 0, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩,
      γ 1, ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩, fun heq ↦ ?_⟩
    rw [hγ_apply (left_mem_Icc.mpr zero_le_one), hγ_apply (right_mem_Icc.mpr zero_le_one)] at heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (congrArg Subtype.val (hψ.injective heq))
    simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, u, v] at h0
    change (0 : ℝ) = r / 4 at h0
    linarith

end ConvexityWitnesses

end PaperLib.PolyhedralSurface
