/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CornerDiffraction.Defs

/-!
# Polygonal Exterior Visibility Cones, Edge Reflection Precedence, and Diffracted Continuity

Convex-geometric and trigonometric foundations for exterior wave diffraction by strictly convex
counter-clockwise planar polygons, proved unconditionally under standard Lean axioms: strict convex
corner bounds `β_j ∈ (1/2, 1)`, Cramer's rule and intrinsic polar-angle characterizations of
open-segment visibility in the polygon exterior, openness of visible exterior cones, specular
reflection distance and arrival-time inequalities across illuminated edges, and pointwise continuity
of the primary Cheeger–Taylor diffracted vertex wave (Cheeger and Taylor, Comm. Pure Appl. Math. 35,
1982) off its spherical arrival cone inside admissible post-geometric spacetime boxes.

## Main results

* `PaperLib.Analysis.PDE.CornerDiffraction.planarVertexOpening_mem_Ioo`: every vertex of a strictly
  convex counter-clockwise polygon has exterior opening parameter `β_j ∈ (1/2, 1)`.
* `PaperLib.Analysis.PDE.CornerDiffraction.openSegment_subset_planarPolygonExterior_iff_planarCross`
  characterizes open-segment visibility from vertex `P j` to `y ∈ Ω_P` by `y - P j` lying strictly
  to the right of one of the two incident directed polygon edges.
* `PaperLib.Analysis.PDE.CornerDiffraction.ccwSectorAngle_next_edge_eq`,
  `PaperLib.Analysis.PDE.CornerDiffraction.openSegment_subset_planarPolygonExterior_iff_angle`:
  the succeeding polygon edge has intrinsic sector angle `2π β_j`, and open-segment visibility from
  `P j` to `y ∈ Ω_P` holds iff the intrinsic receiver angle `Θ_j(y)` lies in `(0, 2π β_j)`.
* `PaperLib.Analysis.PDE.CornerDiffraction.isOpen_visibleCone_planarPolygonExterior`: the visible
  exterior cone from vertex `P j` is an open subset of `ℝ²`.
* `PaperLib.Analysis.PDE.CornerDiffraction.dist_planarEdgeMirror_le`,
  `PaperLib.Analysis.PDE.CornerDiffraction.dist_planarEdgeMirror_le_arrival`,
  `PaperLib.Analysis.PDE.CornerDiffraction.dist_planarEdgeMirror_lt_arrival`,
  `PaperLib.Analysis.PDE.CornerDiffraction.dist_planarEdgeMirror_lt_of_ne_endpoints`,
  `PaperLib.Analysis.PDE.CornerDiffraction.dist_planarEdgeMirror_lt_arrival_of_ne_endpoints`,
  `PaperLib.Analysis.PDE.CornerDiffraction.dist_planarEdgeMirror_lt_arrival_of_openSegment_inter`:
  specular mirror images across illuminated polygon edges lie no farther from any polygon vertex
  than the source (strictly closer for non-endpoint vertices), and arrive strictly before every
  non-collinear or interior-edge reflected vertex-diffracted ray.
* `PaperLib.Analysis.PDE.CornerDiffraction.continuousAt_cheegerTaylorVertexWave_off_wavefront`:
  off the arrival cone `t = ‖O - P_j‖ + ‖x - P_j‖`, the primary Cheeger–Taylor vertex wave is
  continuous at every point of an admissible post-geometric spacetime box.

## References

* [J. Cheeger and M. E. Taylor,
  *On the diffraction of waves by conical singularities. I*][cheegerTaylor1982I] (1982),
  Comm. Pure Appl. Math. 35, no. 3, 275–331, doi:10.1002/cpa.3160350302.
* [J. Cheeger and M. E. Taylor,
  *On the diffraction of waves by conical singularities. II*][cheegerTaylor1982II] (1982),
  Comm. Pure Appl. Math. 35, no. 4, 487–529, doi:10.1002/cpa.3160350403.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), Applied
  Mathematical Sciences 115, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1, MR2744150.
* [R. Schneider, *Convex bodies: the Brunn-Minkowski theory*][schneider2014] (2014), Encyclopedia of
  Mathematics and its Applications 151, doi:10.1017/cbo9781139003858, ISBN 978-1-107-60101-7, Zbl
  1287.52001.

## Tags

convex polygon, exterior visibility, specular reflection, wave diffraction, Cheeger--Taylor
-/

public section

noncomputable section

open PDE.CornerDiffraction TauCeti Topology
open scoped RealInnerProductSpace

namespace PaperLib.Analysis.PDE.CornerDiffraction

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Cyclic index separation, edge cross products, and exterior corner opening bounds -/

section CornerOpening

private lemma fin_one_ne_zero_of_three_le {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    (1 : Fin M) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M)] at hval
  omega

private lemma fin_two_ne_zero_of_three_le {M : ℕ} [NeZero M] (hM : 3 ≤ M) :
    (1 : Fin M) + 1 ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < M),
    Nat.mod_eq_of_lt (by omega : 1 + 1 < M)] at hval
  omega

private lemma fin_sub_one_ne_self {M : ℕ} [NeZero M] (hM : 3 ≤ M) (j : Fin M) :
    j - 1 ≠ j := by
  intro h
  exact fin_one_ne_zero_of_three_le hM (sub_eq_self.mp h)

private lemma fin_add_one_ne_self {M : ℕ} [NeZero M] (hM : 3 ≤ M) (j : Fin M) :
    j + 1 ≠ j := by
  intro h
  exact fin_one_ne_zero_of_three_le hM (add_eq_left.mp h)

private lemma fin_sub_one_ne_add_one {M : ℕ} [NeZero M] (hM : 3 ≤ M) (j : Fin M) :
    j - 1 ≠ j + 1 := by
  intro h
  have h2 : (1 : Fin M) + 1 = 0 := by
    calc (1 : Fin M) + 1 = (j + 1) - (j - 1) := by abel
      _ = 0 := sub_eq_zero.mpr h.symm
  exact fin_two_ne_zero_of_three_le hM h2

private lemma planarCross_incident_edges_pos {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) (j : Fin M) :
    0 < planarCross (P (j + 1) - P j) (P (j - 1) - P j) := by
  rcases (isPlanarConvexPolygon_iff P).mp hP with ⟨hM, _, hcross⟩
  exact hcross j (j - 1) (fin_sub_one_ne_self hM j) (fin_sub_one_ne_add_one hM j)

private lemma edge_next_ne_zero {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) (j : Fin M) :
    P (j + 1) - P j ≠ 0 := by
  rcases (isPlanarConvexPolygon_iff P).mp hP with ⟨hM, hinj, _⟩
  exact sub_ne_zero.mpr fun h ↦ fin_add_one_ne_self hM j (hinj h)

private lemma edge_prev_ne_zero {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) (j : Fin M) :
    P (j - 1) - P j ≠ 0 := by
  rcases (isPlanarConvexPolygon_iff P).mp hP with ⟨hM, hinj, _⟩
  exact sub_ne_zero.mpr fun h ↦ fin_sub_one_ne_self hM j (hinj h)

private lemma planarVertexAngle_mem_Ioo {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) (j : Fin M) :
    planarVertexAngle P j ∈ Set.Ioo 0 Real.pi := by
  set u := P (j + 1) - P j
  set v := P (j - 1) - P j
  have hcr : 0 < planarCross u v := planarCross_incident_edges_pos hP j
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (edge_next_ne_zero hP j)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (edge_prev_ne_zero hP j)
  have huv_pos : 0 < ‖u‖ * ‖v‖ := mul_pos hu hv
  have hsq : ⟪u, v⟫ ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
    have hid := inner_sq_add_planarCross_sq u v
    nlinarith [sq_pos_of_pos hcr]
  have habs : |⟪u, v⟫| < ‖u‖ * ‖v‖ := by
    nlinarith [sq_abs ⟪u, v⟫, abs_nonneg ⟪u, v⟫]
  have hlt1 : ⟪u, v⟫ / (‖u‖ * ‖v‖) < 1 := (div_lt_one huv_pos).mpr (abs_lt.mp habs).2
  have hgt_neg1 : -1 < ⟪u, v⟫ / (‖u‖ * ‖v‖) := by
    rw [lt_div_iff₀ huv_pos]
    linarith [(abs_lt.mp habs).1]
  rw [planarVertexAngle_def, InnerProductGeometry.angle, Set.mem_Ioo]
  exact ⟨Real.arccos_pos.mpr hlt1, Real.arccos_lt_pi.mpr hgt_neg1⟩

/-- Every vertex of a strictly convex counter-clockwise planar polygon has exterior opening
parameter `β_j = 1 - θ_{int, j} / (2π)` strictly between `1/2` and `1`. -/
theorem planarVertexOpening_mem_Ioo {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P) (j : Fin M) :
    planarVertexOpening P j ∈ Set.Ioo (1 / 2) 1 := by
  obtain ⟨hpos, hlt⟩ := planarVertexAngle_mem_Ioo hP j
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [planarVertexOpening_def, Set.mem_Ioo]
  constructor
  · have hdiv : planarVertexAngle P j / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ h2pi two_pos]
      linarith
    linarith
  · have hdiv : 0 < planarVertexAngle P j / (2 * Real.pi) := div_pos hpos h2pi
    linarith

end CornerOpening

/-! ### 2. Cramer's rule and polar-angle characterizations of exterior visibility cones -/

section VisibilityCones

private lemma planarCross_neg_left (u v : E2) :
    planarCross (-u) v = -planarCross u v := by
  rw [← neg_one_smul ℝ u, planarCross_smul_left]
  ring

private lemma planarCross_zero_right (u : E2) : planarCross u 0 = 0 := by
  simpa using planarCross_smul_right 0 u 0

private lemma planarCross_next_nonneg_of_mem_hull {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) (j : Fin M)
    {z : E2} (hz : z ∈ planarPolygonHull P) :
    0 ≤ planarCross (P (j + 1) - P j) (z - P j) := by
  rcases (isPlanarConvexPolygon_iff P).mp hP with ⟨_, _, hcross⟩
  set u := P (j + 1) - P j
  have hconv : Convex ℝ {w : E2 | 0 ≤ planarCross u (w - P j)} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hsplit : a • x + b • y - P j = a • (x - P j) + b • (y - P j) := by
      calc a • x + b • y - P j = a • x + b • y - (a + b) • P j := by rw [hab, one_smul]
        _ = a • (x - P j) + b • (y - P j) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsplit, planarCross_add_right, planarCross_smul_right, planarCross_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hrange : Set.range P ⊆ {w : E2 | 0 ≤ planarCross u (w - P j)} := by
    rintro _ ⟨k, rfl⟩
    simp only [Set.mem_ofPred_eq]
    by_cases hkj : k = j
    · rw [hkj, sub_self, planarCross_zero_right]
    · by_cases hkj1 : k = j + 1
      · rw [hkj1, planarCross_self]
      · exact (hcross j k hkj hkj1).le
  rw [planarPolygonHull_def] at hz
  exact convexHull_min hrange hconv hz

private lemma planarCross_prev_nonneg_of_mem_hull {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) (j : Fin M)
    {z : E2} (hz : z ∈ planarPolygonHull P) :
    0 ≤ planarCross (P j - P (j - 1)) (z - P j) := by
  have h1 := planarCross_next_nonneg_of_mem_hull hP (j - 1) hz
  have hj : j - 1 + 1 = j := sub_add_cancel j 1
  rw [hj] at h1
  have hsub : z - P (j - 1) = (z - P j) + (P j - P (j - 1)) := by abel
  rw [hsub, planarCross_add_right, planarCross_self, add_zero] at h1
  exact h1

private lemma cramer_rule_e2 {u v w : E2} (hD : planarCross u v ≠ 0) :
    w = (planarCross w v / planarCross u v) • u +
      (planarCross u w / planarCross u v) • v := by
  have hD' : u 0 * v 1 - u 1 * v 0 ≠ 0 := by rwa [planarCross_def] at hD
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarCross_def, div_mul_eq_mul_div, ← add_div]
    have hnum : (w 0 * v 1 - w 1 * v 0) * u 0 + (u 0 * w 1 - u 1 * w 0) * v 0 =
        w 0 * (u 0 * v 1 - u 1 * v 0) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hD']
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarCross_def, div_mul_eq_mul_div, ← add_div]
    have hnum : (w 0 * v 1 - w 1 * v 0) * u 1 + (u 0 * w 1 - u 1 * w 0) * v 1 =
        w 1 * (u 0 * v 1 - u 1 * v 0) := by ring
    rw [hnum, mul_div_cancel_right₀ _ hD']

private lemma convex_combination_three_mem_hull {M : ℕ}
    {P : Fin M → E2} (j₀ j₁ j₂ : Fin M) {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    w₀ • P j₀ + w₁ • P j₁ + w₂ • P j₂ ∈ planarPolygonHull P := by
  have hconv : Convex ℝ (planarPolygonHull P) := by
    rw [planarPolygonHull_def]; exact convex_convexHull ℝ (Set.range P)
  have hp₀ := vertex_mem_planarPolygonHull P j₀
  have hp₁ := vertex_mem_planarPolygonHull P j₁
  have hp₂ := vertex_mem_planarPolygonHull P j₂
  by_cases h12 : w₁ + w₂ = 0
  · have hw₁0 : w₁ = 0 := by linarith
    have hw₂0 : w₂ = 0 := by linarith
    have hw₀1 : w₀ = 1 := by linarith
    simpa [hw₀1, hw₁0, hw₂0] using hp₀
  · have h12_pos : 0 < w₁ + w₂ := lt_of_le_of_ne (add_nonneg hw₁ hw₂) (Ne.symm h12)
    set q := (w₁ / (w₁ + w₂)) • P j₁ + (w₂ / (w₁ + w₂)) • P j₂
    have hq : q ∈ planarPolygonHull P :=
      hconv hp₁ hp₂ (div_nonneg hw₁ h12_pos.le) (div_nonneg hw₂ h12_pos.le)
        (by rw [← add_div, div_self h12_pos.ne'])
    have heq : w₀ • P j₀ + w₁ • P j₁ + w₂ • P j₂ = w₀ • P j₀ + (w₁ + w₂) • q := by
      simp only [q, smul_add, smul_smul, mul_div_cancel₀ _ h12_pos.ne']
      abel
    rw [heq]
    exact hconv hp₀ hq hw₀ h12_pos.le (by linarith)

/-- Open-segment visibility from vertex `P j` to an exterior point `y ∈ Ω_P` holds if and only if
`y - P j` lies in the union of the two open exterior half-planes determined by the incident edges
`P (j + 1) - P j` and `P j - P (j - 1)`. -/
theorem openSegment_subset_planarPolygonExterior_iff_planarCross {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P) (j : Fin M)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ planarPolygonExterior P) :
    openSegment ℝ (P j) y ⊆ planarPolygonExterior P ↔
      planarCross (P (j + 1) - P j) (y - P j) < 0 ∨
        planarCross (P j - P (j - 1)) (y - P j) < 0 := by
  constructor
  · -- Step 1: Assume neither half-plane holds and expand `y - P j` via Cramer's rule.
    intro hseg
    by_contra! hge
    rcases hge with ⟨hc₁, hc₂⟩
    set u := P (j + 1) - P j
    set v := P (j - 1) - P j
    set w := y - P j
    have hD : 0 < planarCross u v := planarCross_incident_edges_pos hP j
    have hwu : 0 ≤ planarCross w v := by
      have hskew : planarCross (P j - P (j - 1)) w = planarCross w v := by
        have hneg : P j - P (j - 1) = -v := by simp [v]
        rw [hneg, planarCross_neg_left, planarCross_skew, neg_neg]
      linarith
    set α := planarCross w v / planarCross u v
    set γ := planarCross u w / planarCross u v
    have hα : 0 ≤ α := div_nonneg hwu hD.le
    have hγ : 0 ≤ γ := div_nonneg hc₁ hD.le
    have hw_eq : w = α • u + γ • v := cramer_rule_e2 hD.ne'
    have hy_eq : y = (1 - α - γ) • P j + α • P (j + 1) + γ • P (j - 1) := by
      calc y = P j + w := by simp [w]
        _ = P j + (α • (P (j + 1) - P j) + γ • (P (j - 1) - P j)) := by rw [hw_eq]
        _ = (1 - α - γ) • P j + α • P (j + 1) + γ • P (j - 1) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
    -- Step 2: Either `α + γ ≤ 1` puts `y` in the hull, or scaling to `[P (j + 1), P (j - 1)]` does.
    rcases le_or_gt (α + γ) 1 with hle | hgt
    · have hy_hull : y ∈ planarPolygonHull P := by
        rw [hy_eq]
        exact convex_combination_three_mem_hull j (j + 1) (j - 1)
          (by linarith) hα hγ (by ring)
      exact (mem_planarPolygonExterior_iff.mp hy) hy_hull
    · set s := (α + γ)⁻¹
      have hag_pos : 0 < α + γ := by linarith
      have hs_pos : 0 < s := inv_pos.mpr hag_pos
      have hs_lt : s < 1 := inv_lt_one_of_one_lt₀ hgt
      set z := (1 - s) • P j + s • y
      have hz_seg : z ∈ openSegment ℝ (P j) y :=
        ⟨1 - s, s, sub_pos.mpr hs_lt, hs_pos, sub_add_cancel 1 s, rfl⟩
      have hsum_s : s * α + s * γ = 1 := by
        rw [← mul_add, inv_mul_cancel₀ hag_pos.ne']
      have hz_eq : z = (s * α) • P (j + 1) + (s * γ) • P (j - 1) := by
        have hy' : y = P j + (α • (P (j + 1) - P j) + γ • (P (j - 1) - P j)) := by
          calc y = P j + w := by simp [w]
            _ = _ := by rw [hw_eq]
        have hPj_s : (1 - s) • P j + s • P j = P j := by
          rw [sub_smul, one_smul, sub_add_cancel]
        calc z = (1 - s) • P j + s • (P j + (α • (P (j + 1) - P j) + γ • (P (j - 1) - P j))) := by
              dsimp only [z]; rw [hy']
          _ = ((1 - s) • P j + s • P j) +
                ((s * α) • (P (j + 1) - P j) + (s * γ) • (P (j - 1) - P j)) := by
              simp only [smul_add, smul_smul]; abel
          _ = (1 - (s * α + s * γ)) • P j + (s * α) • P (j + 1) + (s * γ) • P (j - 1) := by
              rw [hPj_s]; simp only [sub_smul, one_smul, add_smul, smul_sub]; abel
          _ = (s * α) • P (j + 1) + (s * γ) • P (j - 1) := by
              rw [hsum_s, sub_self, zero_smul, zero_add]
      have hconv : Convex ℝ (planarPolygonHull P) := by
        rw [planarPolygonHull_def]; exact convex_convexHull ℝ (Set.range P)
      have hz_hull : z ∈ planarPolygonHull P := by
        rw [hz_eq]
        exact hconv (vertex_mem_planarPolygonHull P (j + 1))
          (vertex_mem_planarPolygonHull P (j - 1))
          (mul_nonneg hs_pos.le hα) (mul_nonneg hs_pos.le hγ) hsum_s
      exact (mem_planarPolygonExterior_iff.mp (hseg hz_seg)) hz_hull
  · -- Step 3: Conversely, any point on `(P j, y)` preserves strict negativity of the cross product.
    intro hor z hz
    rcases hz with ⟨a, b, _, hb, hab, rfl⟩
    rw [SetLike.mem_coe, mem_planarPolygonExterior_iff]
    intro hz_hull
    have hz_sub : a • P j + b • y - P j = b • (y - P j) := by
      calc a • P j + b • y - P j = a • P j + b • y - (a + b) • P j := by rw [hab, one_smul]
        _ = b • (y - P j) := by rw [add_smul, smul_sub]; abel
    rcases hor with hc₁ | hc₂
    · have hnn := planarCross_next_nonneg_of_mem_hull hP j hz_hull
      rw [hz_sub, planarCross_smul_right] at hnn
      linarith [mul_neg_of_pos_of_neg hb hc₁]
    · have hnn := planarCross_prev_nonneg_of_mem_hull hP j hz_hull
      rw [hz_sub, planarCross_smul_right] at hnn
      linarith [mul_neg_of_pos_of_neg hb hc₂]

private lemma coords_of_euclToComplex2_eq_polar {u : E2} {r α : ℝ}
    (hu : euclToComplex2 u = (r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) :
    u 0 = r * Real.cos α ∧ u 1 = r * Real.sin α := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  rw [euclToComplex2_re] at hre
  rw [euclToComplex2_im] at him
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, Complex.mul_im, add_zero] at hre him
  exact ⟨hre, him⟩

private lemma planarCross_eq_mul_sin_of_polar {u v : E2} {r₁ r₂ α β : ℝ}
    (hu : euclToComplex2 u = (r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
    (hv : euclToComplex2 v = (r₂ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) :
    planarCross u v = r₁ * r₂ * Real.sin (β - α) := by
  obtain ⟨hu0, hu1⟩ := coords_of_euclToComplex2_eq_polar hu
  obtain ⟨hv0, hv1⟩ := coords_of_euclToComplex2_eq_polar hv
  rw [planarCross_def, hu0, hu1, hv0, hv1, Real.sin_sub]
  ring

private lemma inner_eq_mul_cos_of_polar {u v : E2} {r₁ r₂ α β : ℝ}
    (hu : euclToComplex2 u = (r₁ : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
    (hv : euclToComplex2 v = (r₂ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)) :
    ⟪u, v⟫ = r₁ * r₂ * Real.cos (β - α) := by
  obtain ⟨hu0, hu1⟩ := coords_of_euclToComplex2_eq_polar hu
  obtain ⟨hv0, hv1⟩ := coords_of_euclToComplex2_eq_polar hv
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, hu0, hu1, hv0, hv1, Real.cos_sub]
  ring

private lemma euclToComplex2_prev_edge_polar {M : ℕ} [NeZero M]
    (P : Fin M → E2) (j : Fin M) :
    euclToComplex2 (P (j - 1) - P j) =
      (‖P (j - 1) - P j‖ : ℂ) * Complex.exp ((planarPrevEdgeAngle P j : ℂ) * Complex.I) := by
  rw [planarPrevEdgeAngle_def, ← norm_euclToComplex2 (P (j - 1) - P j),
    Complex.norm_mul_exp_arg_mul_I]

/-- For every vertex `P j` of a strictly convex counter-clockwise polygon, the counter-clockwise
sector angle from the preceding edge `P (j - 1) - P j` to the succeeding edge `P (j + 1) - P j`
equals the exterior opening angle `2π * planarVertexOpening P j`. -/
theorem ccwSectorAngle_next_edge_eq {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P) (j : Fin M) :
    ccwSectorAngle (P j) (planarPrevEdgeAngle P j) (P (j + 1)) =
      2 * Real.pi * planarVertexOpening P j := by
  set ψ := planarPrevEdgeAngle P j
  set ω := ccwSectorAngle (P j) ψ (P (j + 1))
  set u := P (j + 1) - P j
  set v := P (j - 1) - P j
  have hu_pol := euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle (P j) ψ (P (j + 1))
  have hv_pol := euclToComplex2_prev_edge_polar P j
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (edge_next_ne_zero hP j)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (edge_prev_ne_zero hP j)
  have huv_pos : 0 < ‖u‖ * ‖v‖ := mul_pos hu_pos hv_pos
  have hcr_pos : 0 < planarCross u v := planarCross_incident_edges_pos hP j
  have hcr_eq : planarCross u v = -(‖u‖ * ‖v‖ * Real.sin ω) := by
    rw [planarCross_eq_mul_sin_of_polar hu_pol hv_pol]
    have hsub : ψ - (ψ + ω) = -ω := by ring
    rw [hsub, Real.sin_neg]
    ring
  have hsin_neg : Real.sin ω < 0 := by
    by_contra! hnn
    linarith [mul_nonneg huv_pos.le hnn]
  obtain ⟨hω_pos, hω_le⟩ := ccwSectorAngle_mem_Ioc (P j) ψ (P (j + 1))
  have hω_gt_pi : Real.pi < ω := by
    by_contra! hle
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hω_pos.le hle]
  have hω_lt_2pi : ω < 2 * Real.pi := by
    refine lt_of_le_of_ne hω_le ?_
    intro heq
    rw [heq, Real.sin_two_pi] at hsin_neg
    exact lt_irrefl 0 hsin_neg
  have hcos_eq : ⟪u, v⟫ / (‖u‖ * ‖v‖) = Real.cos (2 * Real.pi - ω) := by
    rw [inner_eq_mul_cos_of_polar hu_pol hv_pol, mul_div_cancel_left₀ _ huv_pos.ne']
    have hsub : ψ - (ψ + ω) = -ω := by ring
    rw [hsub, Real.cos_neg, Real.cos_two_pi_sub]
  have hang : planarVertexAngle P j = 2 * Real.pi - ω := by
    rw [planarVertexAngle_def, InnerProductGeometry.angle, hcos_eq]
    exact Real.arccos_cos (by linarith) (by linarith)
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  rw [planarVertexOpening_def, hang]
  field_simp [h2pi_ne]
  ring

private lemma sin_pos_iff_lt_pi_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)) :
    0 < Real.sin θ ↔ θ < Real.pi := by
  rcases hθ with ⟨hpos, hle⟩
  constructor
  · intro hsin
    by_contra! hge
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hnn
    linarith
  · exact Real.sin_pos_of_pos_of_lt_pi hpos

private lemma sin_sub_neg_iff_of_mem_Ioc {θ ω : ℝ}
    (hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)) (hω : ω ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    Real.sin (θ - ω) < 0 ↔ ω - Real.pi < θ ∧ θ < ω := by
  rcases hθ with ⟨hθ_pos, hθ_le⟩
  rcases hω with ⟨hω_gt, hω_lt⟩
  constructor
  · intro hsin
    constructor
    · by_contra! hle
      have hshift : Real.sin (θ - ω) = Real.sin (θ - ω + 2 * Real.pi) :=
        (Real.sin_add_two_pi (θ - ω)).symm
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
        (x := θ - ω + 2 * Real.pi) (by linarith) (by linarith)
      linarith
    · by_contra! hge
      have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - ω) (by linarith) (by linarith)
      linarith
  · rintro ⟨hgt, hlt⟩
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := ω - θ) (by linarith) (by linarith)
    have hneg : Real.sin (θ - ω) = -Real.sin (ω - θ) := by
      have heq : θ - ω = -(ω - θ) := by ring
      rw [heq, Real.sin_neg]
    linarith

/-- Open-segment visibility from vertex `P j` to an exterior point `y ∈ Ω_P` holds if and only if
the intrinsic counter-clockwise receiver angle `Θ_j(y)` lies strictly in `(0, 2π β_j)`. -/
theorem openSegment_subset_planarPolygonExterior_iff_angle {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P) (j : Fin M)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ planarPolygonExterior P) :
    openSegment ℝ (P j) y ⊆ planarPolygonExterior P ↔
      planarReceiverAngle P j y ∈ Set.Ioo 0 (2 * Real.pi * planarVertexOpening P j) := by
  rw [openSegment_subset_planarPolygonExterior_iff_planarCross hP j hy]
  set ψ := planarPrevEdgeAngle P j
  set ω := 2 * Real.pi * planarVertexOpening P j
  set θ := planarReceiverAngle P j y
  have hω_eq : ccwSectorAngle (P j) ψ (P (j + 1)) = ω := ccwSectorAngle_next_edge_eq hP j
  have hβ := planarVertexOpening_mem_Ioo hP j
  have hω_mem : ω ∈ Set.Ioo Real.pi (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos, hβ.1]
    · nlinarith [Real.pi_pos, hβ.2]
  have hθ_mem : θ ∈ Set.Ioc 0 (2 * Real.pi) := by
    rw [show θ = ccwSectorAngle (P j) ψ y from planarReceiverAngle_def P j y]
    exact ccwSectorAngle_mem_Ioc (P j) ψ y
  have hy_pol : euclToComplex2 (y - P j) =
      (‖y - P j‖ : ℂ) * Complex.exp (((ψ + θ : ℝ) : ℂ) * Complex.I) := by
    rw [show θ = ccwSectorAngle (P j) ψ y from planarReceiverAngle_def P j y]
    exact euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle (P j) ψ y
  have hu_pol : euclToComplex2 (P (j + 1) - P j) =
      (‖P (j + 1) - P j‖ : ℂ) * Complex.exp (((ψ + ω : ℝ) : ℂ) * Complex.I) := by
    rw [← hω_eq]
    exact euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle (P j) ψ (P (j + 1))
  have hv_pol := euclToComplex2_prev_edge_polar P j
  have hy_pos : 0 < ‖y - P j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_vertex_of_mem_planarPolygonExterior hy j))
  have hu_pos : 0 < ‖P (j + 1) - P j‖ := norm_pos_iff.mpr (edge_next_ne_zero hP j)
  have hv_pos : 0 < ‖P (j - 1) - P j‖ := norm_pos_iff.mpr (edge_prev_ne_zero hP j)
  have hc1_iff : planarCross (P (j + 1) - P j) (y - P j) < 0 ↔ ω - Real.pi < θ ∧ θ < ω := by
    rw [planarCross_eq_mul_sin_of_polar hu_pol hy_pol]
    have hsub : ψ + θ - (ψ + ω) = θ - ω := by ring
    have hmul_pos : 0 < ‖P (j + 1) - P j‖ * ‖y - P j‖ := mul_pos hu_pos hy_pos
    have hmul_neg : ‖P (j + 1) - P j‖ * ‖y - P j‖ * Real.sin (θ - ω) < 0 ↔
        Real.sin (θ - ω) < 0 :=
      ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hmul_pos h⟩
    rw [hsub, hmul_neg]
    exact sin_sub_neg_iff_of_mem_Ioc hθ_mem hω_mem
  have hc2_iff : planarCross (P j - P (j - 1)) (y - P j) < 0 ↔ θ < Real.pi := by
    have hneg : P j - P (j - 1) = -(P (j - 1) - P j) := by abel
    rw [hneg, planarCross_neg_left, planarCross_eq_mul_sin_of_polar hv_pol hy_pol]
    have hsub : ψ + θ - ψ = θ := by ring
    rw [hsub, neg_lt_zero, mul_pos_iff_of_pos_left (mul_pos hv_pos hy_pos)]
    exact sin_pos_iff_lt_pi_of_mem_Ioc hθ_mem
  rw [hc1_iff, hc2_iff, Set.mem_Ioo]
  constructor
  · intro hor
    refine ⟨hθ_mem.1, ?_⟩
    rcases hor with ⟨_, hlt⟩ | hlt
    · exact hlt
    · linarith [hω_mem.1]
  · rintro ⟨_, hlt⟩
    rcases lt_or_ge θ Real.pi with hlt_pi | hge_pi
    · exact Or.inr hlt_pi
    · exact Or.inl ⟨by linarith [hω_mem.2], hlt⟩

/-- For every vertex `P j` of a strictly convex counter-clockwise planar polygon, the visible
exterior cone `{y ∈ Ω_P | (P_j, y) ⊆ Ω_P}` is an open subset of `ℝ²`. -/
theorem isOpen_visibleCone_planarPolygonExterior {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P) (j : Fin M) :
    IsOpen {y : EuclideanSpace ℝ (Fin 2) |
      y ∈ planarPolygonExterior P ∧ openSegment ℝ (P j) y ⊆ planarPolygonExterior P} := by
  have hcont_cross : ∀ u : E2, Continuous (fun y : E2 ↦ planarCross u (y - P j)) := by
    intro u
    have heq : (fun y : E2 ↦ planarCross u (y - P j)) =
        fun y : E2 ↦ u 0 * (y - P j) 1 - u 1 * (y - P j) 0 :=
      funext fun y ↦ planarCross_def u (y - P j)
    rw [heq]
    exact (continuous_const.mul ((EuclideanSpace.proj 1).continuous.comp
      (continuous_id.sub continuous_const))).sub
      (continuous_const.mul ((EuclideanSpace.proj 0).continuous.comp
        (continuous_id.sub continuous_const)))
  have hset : {y : E2 | y ∈ planarPolygonExterior P ∧
      openSegment ℝ (P j) y ⊆ planarPolygonExterior P} =
      (planarPolygonExterior P : Set E2) ∩
        ({y : E2 | planarCross (P (j + 1) - P j) (y - P j) < 0} ∪
          {y : E2 | planarCross (P j - P (j - 1)) (y - P j) < 0}) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, SetLike.mem_coe]
    exact and_congr_right fun hy ↦ openSegment_subset_planarPolygonExterior_iff_planarCross hP j hy
  rw [hset]
  exact (planarPolygonExterior P).isOpen.inter
    ((isOpen_lt (hcont_cross _) continuous_const).union
      (isOpen_lt (hcont_cross _) continuous_const))

end VisibilityCones

/-! ### 3. Specular reflection distance and arrival-time precedence -/

section SpecularPrecedence

private lemma norm_sub_planarEdgeMirror_sq {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) (e j : Fin M) (O : E2) :
    ‖P j - planarEdgeMirror P e O‖ ^ 2 =
      ‖P j - O‖ ^ 2 +
        4 * ⟪planarOutwardNormalVec P e, O - P e⟫ *
          ⟪planarOutwardNormalVec P e, P j - P e⟫ / ‖P (e + 1) - P e‖ ^ 2 := by
  set n := planarOutwardNormalVec P e
  have hw_pos : 0 < ‖P (e + 1) - P e‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (edge_next_ne_zero hP e))
  have hn_sq : ‖n‖ ^ 2 = ‖P (e + 1) - P e‖ ^ 2 := norm_planarOutwardNormalVec_sq P e
  set c := 2 * ⟪n, O - P e⟫ / ‖P (e + 1) - P e‖ ^ 2
  have hcn : c * ‖n‖ ^ 2 = 2 * ⟪n, O - P e⟫ := by
    rw [hn_sq]
    exact div_mul_cancel₀ _ hw_pos.ne'
  have hdiff : P j - planarEdgeMirror P e O = (P j - O) + c • n := by
    rw [planarEdgeMirror_def]
    abel
  have hinner_split : ⟪P j - O, c • n⟫ = c * (⟪n, P j - P e⟫ - ⟪n, O - P e⟫) := by
    have hsub : P j - O = (P j - P e) - (O - P e) := by abel
    rw [hsub, inner_smul_right, inner_sub_left, real_inner_comm (P j - P e) n,
      real_inner_comm (O - P e) n]
  rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hinner_split]
  have hterm : 2 * (c * (⟪n, P j - P e⟫ - ⟪n, O - P e⟫)) + c ^ 2 * ‖n‖ ^ 2 =
      2 * c * ⟪n, P j - P e⟫ := by
    calc 2 * (c * (⟪n, P j - P e⟫ - ⟪n, O - P e⟫)) + c ^ 2 * ‖n‖ ^ 2
        = 2 * c * (⟪n, P j - P e⟫ - ⟪n, O - P e⟫) + c * (c * ‖n‖ ^ 2) := by ring
      _ = 2 * c * (⟪n, P j - P e⟫ - ⟪n, O - P e⟫) + c * (2 * ⟪n, O - P e⟫) := by rw [hcn]
      _ = 2 * c * ⟪n, P j - P e⟫ := by ring
  have hrhs : 2 * c * ⟪n, P j - P e⟫ =
      4 * ⟪n, O - P e⟫ * ⟪n, P j - P e⟫ / ‖P (e + 1) - P e‖ ^ 2 := by
    dsimp only [c]
    ring
  linarith

/-- If edge `[P e, P (e + 1)]` is illuminated by `O`, meaning
`planarCross (P (e + 1) - P e) (O - P e) < 0`, then every polygon vertex `P j` lies no farther from
the mirror image `planarEdgeMirror P e O` than from `O`. -/
theorem dist_planarEdgeMirror_le {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P)
    {O : EuclideanSpace ℝ (Fin 2)} {e : Fin M}
    (he : planarCross (P (e + 1) - P e) (O - P e) < 0) (j : Fin M) :
    dist (P j) (planarEdgeMirror P e O) ≤ dist (P j) O := by
  have hw_pos : 0 < ‖P (e + 1) - P e‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (edge_next_ne_zero hP e))
  have hhO : 0 < ⟪planarOutwardNormalVec P e, O - P e⟫ := by
    rw [inner_planarOutwardNormalVec]
    linarith
  have hhj : ⟪planarOutwardNormalVec P e, P j - P e⟫ ≤ 0 := by
    rw [inner_planarOutwardNormalVec]
    linarith [planarCross_next_nonneg_of_mem_hull hP e (vertex_mem_planarPolygonHull P j)]
  have hdiff_le :
      4 * ⟪planarOutwardNormalVec P e, O - P e⟫ *
          ⟪planarOutwardNormalVec P e, P j - P e⟫ / ‖P (e + 1) - P e‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hhj) hw_pos.le
  have hnorm_sq : ‖P j - planarEdgeMirror P e O‖ ^ 2 ≤ ‖P j - O‖ ^ 2 := by
    rw [norm_sub_planarEdgeMirror_sq hP e j O]
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (P j - planarEdgeMirror P e O), norm_nonneg (P j - O)]

/-- Across any illuminated edge `[P e, P (e + 1)]`, the specular travel distance
`dist x (planarEdgeMirror P e O)` to any receiver `x` never exceeds the diffracted travel distance
`dist O (P j) + dist x (P j)` through any vertex `P j`. -/
theorem dist_planarEdgeMirror_le_arrival {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P)
    {O x : EuclideanSpace ℝ (Fin 2)} {e j : Fin M}
    (he : planarCross (P (e + 1) - P e) (O - P e) < 0) :
    dist x (planarEdgeMirror P e O) ≤ dist O (P j) + dist x (P j) := by
  linarith [dist_triangle x (P j) (planarEdgeMirror P e O), dist_planarEdgeMirror_le hP he j,
    dist_comm (P j) O]

/-- Across any illuminated edge `[P e, P (e + 1)]`, whenever `{planarEdgeMirror P e O, P j, x}` is
non-collinear, the specular wave from `planarEdgeMirror P e O` arrives strictly before the primary
diffracted wave through vertex `P j`. -/
theorem dist_planarEdgeMirror_lt_arrival {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P)
    {O x : EuclideanSpace ℝ (Fin 2)} {e j : Fin M}
    (he : planarCross (P (e + 1) - P e) (O - P e) < 0)
    (hncol : ¬ Collinear ℝ ({planarEdgeMirror P e O, P j, x} : Set (EuclideanSpace ℝ (Fin 2)))) :
    dist x (planarEdgeMirror P e O) < dist O (P j) + dist x (P j) := by
  set Oₑ := planarEdgeMirror P e O
  set a := P j - Oₑ
  set b := x - P j
  have hcr_ne : planarCross a b ≠ 0 := by
    intro h0
    apply hncol
    rw [collinear_triple_iff_planarCross_eq_zero]
    have hsum : x - Oₑ = a + b := by simp [a, b]
    rw [hsum, planarCross_add_right, planarCross_self, zero_add]
    exact h0
  have hinner_lt : ⟪a, b⟫ < ‖a‖ * ‖b‖ := by
    by_contra! hge
    have hnn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
    have hsq_le : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≤ ⟪a, b⟫ ^ 2 := by
      calc ‖a‖ ^ 2 * ‖b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by ring
        _ ≤ ⟪a, b⟫ ^ 2 := by nlinarith
    linarith [inner_sq_add_planarCross_sq a b, sq_pos_of_ne_zero hcr_ne]
  have hstrict_tri : ‖a + b‖ < ‖a‖ + ‖b‖ := by
    have hsq : ‖a + b‖ ^ 2 < (‖a‖ + ‖b‖) ^ 2 := by
      rw [norm_add_sq_real]
      nlinarith
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
  have hxOₑ : dist x Oₑ = ‖a + b‖ := by
    rw [dist_eq_norm, show x - Oₑ = a + b by simp [a, b]]
  have ha_eq : ‖a‖ = dist (P j) Oₑ := (dist_eq_norm (P j) Oₑ).symm
  have hb_eq : ‖b‖ = dist x (P j) := (dist_eq_norm x (P j)).symm
  linarith [dist_planarEdgeMirror_le hP he j, dist_comm (P j) O]

/-- If edge `[P e, P (e + 1)]` is illuminated by `O`, meaning
`planarCross (P (e + 1) - P e) (O - P e) < 0`, then every polygon vertex `P j` distinct from both
endpoints `P e` and `P (e + 1)` lies strictly closer to `planarEdgeMirror P e O` than to `O`. -/
theorem dist_planarEdgeMirror_lt_of_ne_endpoints {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P)
    {O : EuclideanSpace ℝ (Fin 2)} {e j : Fin M}
    (he : planarCross (P (e + 1) - P e) (O - P e) < 0) (hje : j ≠ e) (hje1 : j ≠ e + 1) :
    dist (P j) (planarEdgeMirror P e O) < dist (P j) O := by
  rcases (isPlanarConvexPolygon_iff P).mp hP with ⟨_, _, hcross⟩
  have hw_pos : 0 < ‖P (e + 1) - P e‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (edge_next_ne_zero hP e))
  have hhO : 0 < ⟪planarOutwardNormalVec P e, O - P e⟫ := by
    rw [inner_planarOutwardNormalVec]
    linarith
  have hhj : ⟪planarOutwardNormalVec P e, P j - P e⟫ < 0 := by
    rw [inner_planarOutwardNormalVec]
    linarith [hcross e j hje hje1]
  have hdiff_lt :
      4 * ⟪planarOutwardNormalVec P e, O - P e⟫ *
          ⟪planarOutwardNormalVec P e, P j - P e⟫ / ‖P (e + 1) - P e‖ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) hhj) hw_pos
  have hnorm_sq : ‖P j - planarEdgeMirror P e O‖ ^ 2 < ‖P j - O‖ ^ 2 := by
    rw [norm_sub_planarEdgeMirror_sq hP e j O]
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (P j - planarEdgeMirror P e O), norm_nonneg (P j - O)]

/-- Across any illuminated edge `[P e, P (e + 1)]`, for every vertex `P j` distinct from both
endpoints `P e` and `P (e + 1)` and every receiver `x`, the specular travel distance from
`planarEdgeMirror P e O` is strictly smaller than the diffracted travel distance through `P j`. -/
theorem dist_planarEdgeMirror_lt_arrival_of_ne_endpoints {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P)
    {O x : EuclideanSpace ℝ (Fin 2)} {e j : Fin M}
    (he : planarCross (P (e + 1) - P e) (O - P e) < 0) (hje : j ≠ e) (hje1 : j ≠ e + 1) :
    dist x (planarEdgeMirror P e O) < dist O (P j) + dist x (P j) := by
  linarith [dist_triangle x (P j) (planarEdgeMirror P e O),
    dist_planarEdgeMirror_lt_of_ne_endpoints hP he hje hje1, dist_comm (P j) O]

/-- Across any illuminated edge `[P e, P (e + 1)]`, whenever the open segment from
`planarEdgeMirror P e O` to `x` intersects the open edge `openSegment ℝ (P e) (P (e + 1))`, the
specular wave from `planarEdgeMirror P e O` arrives strictly before the primary diffracted wave
through every polygon vertex `P j`. -/
theorem dist_planarEdgeMirror_lt_arrival_of_openSegment_inter {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P)
    {O x : EuclideanSpace ℝ (Fin 2)} {e j : Fin M}
    (he : planarCross (P (e + 1) - P e) (O - P e) < 0)
    (hrefl : (openSegment ℝ (planarEdgeMirror P e O) x ∩
      openSegment ℝ (P e) (P (e + 1))).Nonempty) :
    dist x (planarEdgeMirror P e O) < dist O (P j) + dist x (P j) := by
  -- Step 1: Separate endpoint vertices from strictly non-incident vertices.
  by_cases h_end : j = e ∨ j = e + 1
  · -- Step 2: At an edge endpoint, deduce strict non-collinearity from the interior intersection.
    refine dist_planarEdgeMirror_lt_arrival hP he fun hcol ↦ ?_
    set Oₑ := planarEdgeMirror P e O
    set n := planarOutwardNormalVec P e
    have hw_pos : 0 < ‖P (e + 1) - P e‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (edge_next_ne_zero hP e))
    have hOₑ_sub : Oₑ - P e = (O - P e) - (2 * ⟪n, O - P e⟫ / ‖P (e + 1) - P e‖ ^ 2) • n := by
      dsimp only [Oₑ]; rw [planarEdgeMirror_def]; abel
    have hnOₑ : ⟪n, Oₑ - P e⟫ = -⟪n, O - P e⟫ := by
      rw [hOₑ_sub, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_planarOutwardNormalVec_sq, div_mul_cancel₀ _ hw_pos.ne']
      ring
    rw [inner_planarOutwardNormalVec, inner_planarOutwardNormalVec] at hnOₑ
    have hcr_pos : 0 < planarCross (P (e + 1) - P e) (Oₑ - P e) := by linarith
    rcases hrefl with ⟨q, ⟨a₁, b₁, _, hb₁, hab₁, hq₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hq₂⟩⟩
    have hcr0 : planarCross (P j - Oₑ) (x - Oₑ) = 0 :=
      (collinear_triple_iff_planarCross_eq_zero Oₑ (P j) x).mp hcol
    have hq_Oₑ : q - Oₑ = b₁ • (x - Oₑ) := by
      change a₁ • Oₑ + b₁ • x = q at hq₁
      calc q - Oₑ = a₁ • Oₑ + b₁ • x - (a₁ + b₁) • Oₑ := by rw [← hq₁, hab₁, one_smul]
        _ = b₁ • (x - Oₑ) := by rw [add_smul, smul_sub]; abel
    have hcr_q : planarCross (P j - Oₑ) (q - P j) = 0 := by
      have h1 : planarCross (P j - Oₑ) (q - Oₑ) = 0 := by
        rw [hq_Oₑ, planarCross_smul_right, hcr0, mul_zero]
      have h2 : q - Oₑ = (q - P j) + (P j - Oₑ) := by abel
      rw [h2, planarCross_add_right, planarCross_self, add_zero] at h1
      exact h1
    rcases h_end with hje | hje1
    · rw [hje] at hcr_q
      have hq_Pe : q - P e = b₂ • (P (e + 1) - P e) := by
        calc q - P e
            = a₂ • P e + b₂ • P (e + 1) - (a₂ + b₂) • P e := by rw [← hq₂, hab₂, one_smul]
          _ = b₂ • (P (e + 1) - P e) := by rw [add_smul, smul_sub]; abel
      rw [hq_Pe, show P e - Oₑ = -(Oₑ - P e) by abel, planarCross_neg_left,
        planarCross_smul_right, planarCross_skew] at hcr_q
      nlinarith
    · rw [hje1] at hcr_q
      have hq_Pe1 : q - P (e + 1) = (-a₂) • (P (e + 1) - P e) := by
        calc q - P (e + 1)
            = a₂ • P e + b₂ • P (e + 1) - (a₂ + b₂) • P (e + 1) := by rw [← hq₂, hab₂, one_smul]
          _ = (-a₂) • (P (e + 1) - P e) := by rw [add_smul, neg_smul, smul_sub]; abel
      rw [hq_Pe1, show P (e + 1) - Oₑ = (P (e + 1) - P e) + -(Oₑ - P e) by abel,
        planarCross_add_left, planarCross_smul_right, planarCross_self, mul_zero, zero_add,
        planarCross_neg_left, planarCross_smul_right, planarCross_skew] at hcr_q
      nlinarith
  · -- Step 3: For non-endpoints, strict reflection distance precedence applies directly.
    push Not at h_end
    exact dist_planarEdgeMirror_lt_arrival_of_ne_endpoints hP he h_end.1 h_end.2

end SpecularPrecedence

/-! ### 4. Continuity of primary Cheeger–Taylor vertex waves off arrival cones -/

section CheegerTaylorContinuity

private lemma euclToComplex2_edgeMirror_sub_polar {M : ℕ} [NeZero M]
    {P : Fin M → E2} {e j : Fin M} {O : E2} {R α r B : ℝ} (hR : R ≠ 0)
    (hPj : ⟪planarOutwardNormalVec P e, P j - P e⟫ = 0)
    (hw_norm : ‖P (e + 1) - P e‖ = R)
    (hw_pol : euclToComplex2 (P (e + 1) - P e) = (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I))
    (hO_pol : euclToComplex2 (O - P j) = (r : ℂ) * Complex.exp ((B : ℂ) * Complex.I)) :
    euclToComplex2 (planarEdgeMirror P e O - P j) =
      (r : ℂ) * Complex.exp (((2 * α - B : ℝ) : ℂ) * Complex.I) := by
  set w := P (e + 1) - P e
  set n := planarOutwardNormalVec P e
  obtain ⟨hw0, hw1⟩ := coords_of_euclToComplex2_eq_polar hw_pol
  obtain ⟨hO0, hO1⟩ := coords_of_euclToComplex2_eq_polar hO_pol
  have hn0 : n 0 = R * Real.sin α := by
    dsimp only [n]; rw [planarOutwardNormalVec_def]; simp [w, hw1]
  have hn1 : n 1 = -(R * Real.cos α) := by
    dsimp only [n]; rw [planarOutwardNormalVec_def]; simp [w, hw0]
  have hinner_eq : ⟪n, O - P e⟫ = -(R * r * Real.sin (B - α)) := by
    have hsplit : O - P e = (O - P j) + (P j - P e) := by abel
    rw [hsplit, inner_add_right, hPj, add_zero, inner_planarOutwardNormalVec,
      planarCross_eq_mul_sin_of_polar hw_pol hO_pol]
  have hc_eq : 2 * ⟪n, O - P e⟫ / ‖w‖ ^ 2 = -(2 * r * Real.sin (B - α) / R) := by
    rw [hinner_eq, hw_norm]
    field_simp [hR]
  have h2α_cos : Real.cos B + 2 * Real.sin (B - α) * Real.sin α = Real.cos (2 * α - B) := by
    have h1 : Real.cos B = Real.cos α * Real.cos (B - α) - Real.sin α * Real.sin (B - α) := by
      rw [← Real.cos_add]; congr 1; ring
    have h2 : Real.cos (2 * α - B) =
        Real.cos α * Real.cos (B - α) + Real.sin α * Real.sin (B - α) := by
      rw [← Real.cos_sub]; congr 1; ring
    rw [h1, h2]
    ring
  have h2α_sin : Real.sin B - 2 * Real.sin (B - α) * Real.cos α = Real.sin (2 * α - B) := by
    have h1 : Real.sin B = Real.sin α * Real.cos (B - α) + Real.cos α * Real.sin (B - α) := by
      rw [← Real.sin_add]; congr 1; ring
    have h2 : Real.sin (2 * α - B) =
        Real.sin α * Real.cos (B - α) - Real.cos α * Real.sin (B - α) := by
      rw [← Real.sin_sub]; congr 1; ring
    rw [h1, h2]
    ring
  have hsub_coord : ∀ i : Fin 2, (planarEdgeMirror P e O - P j) i =
      (O - P j) i - (2 * ⟪n, O - P e⟫ / ‖w‖ ^ 2) * n i := by
    intro i
    rw [planarEdgeMirror_def]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp only [w, n]
    ring
  apply Complex.ext
  · rw [euclToComplex2_re, hsub_coord 0, hO0, hc_eq, hn0]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
    rw [← h2α_cos]
    field_simp [hR]
    ring
  · rw [euclToComplex2_im, hsub_coord 1, hO1, hc_eq, hn1]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    rw [← h2α_sin]
    field_simp [hR]

private lemma sin_ne_zero_of_mem_Ioo_zero_two_pi {a : ℝ}
    (ha : a ∈ Set.Ioo 0 (2 * Real.pi)) (hapi : a ≠ Real.pi) :
    Real.sin a ≠ 0 := by
  have hsub : Real.sin (a - Real.pi) ≠ 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ha.1]) (by linarith [ha.2])).ne.mpr
      (sub_ne_zero.mpr hapi)
  rw [Real.sin_sub_pi] at hsub
  exact neg_ne_zero.mp hsub

private lemma continuousAt_cot_of_sin_ne_zero {a : ℝ} (hsin : Real.sin a ≠ 0) :
    ContinuousAt Real.cot a := by
  have heq : Real.cot = fun s : ℝ ↦ Real.cos s / Real.sin s := funext Real.cot_eq_cos_div_sin
  rw [heq]
  exact Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin

private lemma cheegerTaylor_shadow_angles_avoided {M : ℕ} [NeZero M]
    {P : Fin M → E2} (hP : IsPlanarConvexPolygon P) {O x₀ : E2} {j : Fin M}
    (hncol_O : ¬ Collinear ℝ ({O, P j, x₀} : Set E2))
    (hncol_mj : ¬ Collinear ℝ ({planarEdgeMirror P j O, P j, x₀} : Set E2))
    (hncol_mprev : ¬ Collinear ℝ ({planarEdgeMirror P (j - 1) O, P j, x₀} : Set E2)) :
    let θ₀ := planarReceiverAngle P j x₀
    let φ := planarSourceAngle P O j
    let β := planarVertexOpening P j
    θ₀ - φ ≠ -Real.pi ∧ θ₀ - φ ≠ Real.pi ∧
      θ₀ + φ ≠ Real.pi ∧ θ₀ + φ ≠ 4 * Real.pi * β - Real.pi := by
  intro θ₀ φ β
  set ψ := planarPrevEdgeAngle P j
  set ω := 2 * Real.pi * β
  -- Step 1: Express source and receiver vectors in polar coordinates relative to `ψ`.
  have hO_pol : euclToComplex2 (O - P j) =
      (‖O - P j‖ : ℂ) * Complex.exp (((ψ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [show φ = ccwSectorAngle (P j) ψ O from planarSourceAngle_def P O j]
    exact euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle (P j) ψ O
  have hx₀_pol : euclToComplex2 (x₀ - P j) =
      (‖x₀ - P j‖ : ℂ) * Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [show θ₀ = ccwSectorAngle (P j) ψ x₀ from planarReceiverAngle_def P j x₀]
    exact euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle (P j) ψ x₀
  have hsin_diff_ne : Real.sin (θ₀ - φ) ≠ 0 := by
    intro h0
    apply hncol_O
    rw [Set.insert_comm, collinear_triple_iff_planarCross_eq_zero,
      planarCross_eq_mul_sin_of_polar hO_pol hx₀_pol]
    have hsub : ψ + θ₀ - (ψ + φ) = θ₀ - φ := by ring
    rw [hsub, h0, mul_zero]
  -- Step 2: Compute polar angles of the two incident edge mirror reflections.
  have hmprev_pol : euclToComplex2 (planarEdgeMirror P (j - 1) O - P j) =
      (‖O - P j‖ : ℂ) * Complex.exp (((2 * (ψ + Real.pi) - (ψ + φ) : ℝ) : ℂ) * Complex.I) := by
    have hj : j - 1 + 1 = j := sub_add_cancel j 1
    have hw_ne : ‖P (j - 1 + 1) - P (j - 1)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (edge_next_ne_zero hP (j - 1))
    have hPj_orth : ⟪planarOutwardNormalVec P (j - 1), P j - P (j - 1)⟫ = 0 := by
      rw [inner_planarOutwardNormalVec, hj, planarCross_self, neg_zero]
    have hw_pol : euclToComplex2 (P (j - 1 + 1) - P (j - 1)) =
        (‖P (j - 1 + 1) - P (j - 1)‖ : ℂ) * Complex.exp (((ψ + Real.pi : ℝ) : ℂ) * Complex.I) := by
      rw [hj]
      have hneg : P j - P (j - 1) = -(P (j - 1) - P j) := by abel
      have hprev := euclToComplex2_prev_edge_polar P j
      have hexp : Complex.exp (((ψ + Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp ((ψ : ℂ) * Complex.I) := by
        have hcast : ((ψ + Real.pi : ℝ) : ℂ) * Complex.I =
            (ψ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by push_cast; ring
        rw [hcast, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      rw [hneg, norm_neg, show -(P (j - 1) - P j) = (-1 : ℝ) • (P (j - 1) - P j) by simp,
        euclToComplex2_smul, hprev, hexp]
      push_cast
      ring
    exact euclToComplex2_edgeMirror_sub_polar hw_ne hPj_orth rfl hw_pol hO_pol
  have hmj_pol : euclToComplex2 (planarEdgeMirror P j O - P j) =
      (‖O - P j‖ : ℂ) * Complex.exp (((2 * (ψ + ω) - (ψ + φ) : ℝ) : ℂ) * Complex.I) := by
    have hw_ne : ‖P (j + 1) - P j‖ ≠ 0 := norm_ne_zero_iff.mpr (edge_next_ne_zero hP j)
    have hPj_orth : ⟪planarOutwardNormalVec P j, P j - P j⟫ = 0 := by simp
    have hw_pol : euclToComplex2 (P (j + 1) - P j) =
        (‖P (j + 1) - P j‖ : ℂ) * Complex.exp (((ψ + ω : ℝ) : ℂ) * Complex.I) := by
      rw [show ω = ccwSectorAngle (P j) ψ (P (j + 1)) from (ccwSectorAngle_next_edge_eq hP j).symm]
      exact euclToComplex2_sub_eq_norm_mul_exp_ccwSectorAngle (P j) ψ (P (j + 1))
    exact euclToComplex2_edgeMirror_sub_polar hw_ne hPj_orth rfl hw_pol hO_pol
  -- Step 3: Non-collinearity forbids all four shadow-boundary angle coincidences.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply hsin_diff_ne; rw [h, Real.sin_neg, Real.sin_pi, neg_zero]
  · intro h; apply hsin_diff_ne; rw [h, Real.sin_pi]
  · intro h
    apply hncol_mprev
    rw [Set.insert_comm, collinear_triple_iff_planarCross_eq_zero,
      planarCross_eq_mul_sin_of_polar hmprev_pol hx₀_pol]
    have hsub : ψ + θ₀ - (2 * (ψ + Real.pi) - (ψ + φ)) = -Real.pi := by linarith
    rw [hsub, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
  · intro h
    apply hncol_mj
    rw [Set.insert_comm, collinear_triple_iff_planarCross_eq_zero,
      planarCross_eq_mul_sin_of_polar hmj_pol hx₀_pol]
    have hsub : ψ + θ₀ - (2 * (ψ + ω) - (ψ + φ)) = -Real.pi := by
      change ψ + θ₀ - (2 * (ψ + 2 * Real.pi * β) - (ψ + φ)) = -Real.pi
      linarith
    rw [hsub, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]

private lemma continuousAt_cheegerTaylorFactor_of_bounds {θ₀ φ β : ℝ}
    (hβ : β ∈ Set.Ioo (1 / 2) 1)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 (2 * Real.pi * β))
    (hφ : φ ∈ Set.Ioo 0 (2 * Real.pi * β))
    (h1 : θ₀ - φ ≠ -Real.pi) (h2 : θ₀ - φ ≠ Real.pi)
    (h3 : θ₀ + φ ≠ Real.pi) (h4 : θ₀ + φ ≠ 4 * Real.pi * β - Real.pi) :
    ContinuousAt (fun θ ↦ cheegerTaylorFactor θ φ β) θ₀ := by
  have h4β : 0 < 4 * β := by linarith [hβ.1]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA1_mem : (Real.pi + θ₀ - φ) / (4 * β) ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Set.mem_Ioo, lt_div_iff₀ h4β, div_lt_iff₀ h4β]
    exact ⟨by nlinarith [hθ₀.1, hφ.2, hβ.1], by nlinarith [hθ₀.2, hφ.1, hβ.1]⟩
  have hA2_mem : (Real.pi - θ₀ + φ) / (4 * β) ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Set.mem_Ioo, lt_div_iff₀ h4β, div_lt_iff₀ h4β]
    exact ⟨by nlinarith [hθ₀.2, hφ.1, hβ.1], by nlinarith [hθ₀.1, hφ.2, hβ.1]⟩
  have hA3_mem : (Real.pi - θ₀ - φ) / (4 * β) ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Set.mem_Ioo, lt_div_iff₀ h4β, div_lt_iff₀ h4β]
    exact ⟨by nlinarith [hθ₀.2, hφ.2, hβ.1], by nlinarith [hθ₀.1, hφ.1, hβ.1]⟩
  have hA4_mem : (Real.pi + θ₀ + φ) / (4 * β) ∈ Set.Ioo 0 (2 * Real.pi) := by
    rw [Set.mem_Ioo, lt_div_iff₀ h4β, div_lt_iff₀ h4β]
    exact ⟨by nlinarith [hθ₀.1, hφ.1], by nlinarith [hθ₀.2, hφ.2, hβ.1]⟩
  have hsin1 : Real.sin ((Real.pi + θ₀ - φ) / (4 * β)) ≠ 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt hA1_mem.1 hA1_mem.2).ne.mpr
      (div_ne_zero (by intro h0; exact h1 (by linarith)) h4β.ne')
  have hsin2 : Real.sin ((Real.pi - θ₀ + φ) / (4 * β)) ≠ 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt hA2_mem.1 hA2_mem.2).ne.mpr
      (div_ne_zero (by intro h0; exact h2 (by linarith)) h4β.ne')
  have hsin3 : Real.sin ((Real.pi - θ₀ - φ) / (4 * β)) ≠ 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt hA3_mem.1 hA3_mem.2).ne.mpr
      (div_ne_zero (by intro h0; exact h3 (by linarith)) h4β.ne')
  have hsin4 : Real.sin ((Real.pi + θ₀ + φ) / (4 * β)) ≠ 0 :=
    sin_ne_zero_of_mem_Ioo_zero_two_pi hA4_mem (by
      intro hpi_eq
      have hmul := (div_eq_iff h4β.ne').mp hpi_eq
      exact h4 (by linarith))
  have hc1 : ContinuousAt (fun θ ↦ Real.cot ((Real.pi + θ - φ) / (4 * β))) θ₀ :=
    ContinuousAt.comp (g := Real.cot) (f := fun θ ↦ (Real.pi + θ - φ) / (4 * β))
      (continuousAt_cot_of_sin_ne_zero hsin1)
      (((continuous_const.add continuous_id).sub continuous_const).div_const (4 * β)).continuousAt
  have hc2 : ContinuousAt (fun θ ↦ Real.cot ((Real.pi - θ + φ) / (4 * β))) θ₀ :=
    ContinuousAt.comp (g := Real.cot) (f := fun θ ↦ (Real.pi - θ + φ) / (4 * β))
      (continuousAt_cot_of_sin_ne_zero hsin2)
      (((continuous_const.sub continuous_id).add continuous_const).div_const (4 * β)).continuousAt
  have hc3 : ContinuousAt (fun θ ↦ Real.cot ((Real.pi - θ - φ) / (4 * β))) θ₀ :=
    ContinuousAt.comp (g := Real.cot) (f := fun θ ↦ (Real.pi - θ - φ) / (4 * β))
      (continuousAt_cot_of_sin_ne_zero hsin3)
      (((continuous_const.sub continuous_id).sub continuous_const).div_const (4 * β)).continuousAt
  have hc4 : ContinuousAt (fun θ ↦ Real.cot ((Real.pi + θ + φ) / (4 * β))) θ₀ :=
    ContinuousAt.comp (g := Real.cot) (f := fun θ ↦ (Real.pi + θ + φ) / (4 * β))
      (continuousAt_cot_of_sin_ne_zero hsin4)
      (((continuous_const.add continuous_id).add continuous_const).div_const (4 * β)).continuousAt
  have hfun : (fun θ ↦ cheegerTaylorFactor θ φ β) = fun θ ↦
      Real.cot ((Real.pi + θ - φ) / (4 * β)) + Real.cot ((Real.pi - θ + φ) / (4 * β)) +
        Real.cot ((Real.pi - θ - φ) / (4 * β)) + Real.cot ((Real.pi + θ + φ) / (4 * β)) :=
    funext fun θ ↦ cheegerTaylorFactor_def θ φ β
  rw [hfun]
  exact ((hc1.add hc2).add hc3).add hc4

/-- Inside any admissible post-geometric spacetime box `U × (t₁, t₂)` for `(P, O)`, the primary
Cheeger–Taylor diffracted wave `cheegerTaylorVertexWave P O j` from any visible vertex
`j ∈ planarVisibleVertices P O U` is continuous at every point `z₀ = (x₀, t₀)` off its spherical
arrival cone `t = dist O (P j) + dist x (P j)`. -/
theorem continuousAt_cheegerTaylorVertexWave_off_wavefront {M : ℕ} [NeZero M]
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsPlanarConvexPolygon P)
    {O : EuclideanSpace ℝ (Fin 2)} (hO_ext : O ∈ planarPolygonExterior P)
    {U : Set (EuclideanSpace ℝ (Fin 2))} {t₁ t₂ : ℝ} (hU : IsPostGeometricCylinder P O U t₁ t₂)
    {j : Fin M} (hj : j ∈ planarVisibleVertices P O U)
    {z₀ : Spacetime2} (hz₀ : z₀ ∈ spacetimeBox2 hU.isOpen t₁ t₂)
    (hne : z₀.snd ≠ dist O (P j) + dist z₀.fst (P j)) :
    ContinuousAt (cheegerTaylorVertexWave P O j) z₀ := by
  have hfst_cont : Continuous (fun z : Spacetime2 ↦ z.fst) :=
    (WithLp.fstL 2 ℝ E2 ℝ).continuous
  have hsnd_cont : Continuous (fun z : Spacetime2 ↦ z.snd) :=
    (WithLp.sndL 2 ℝ E2 ℝ).continuous
  have hdiff_cont : Continuous (fun z : Spacetime2 ↦
      z.snd - (dist O (P j) + dist z.fst (P j))) :=
    hsnd_cont.sub (continuous_const.add (hfst_cont.dist continuous_const))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Step 1: Ahead of the arrival cone, the wave vanishes identically on an open neighborhood.
    have hev : cheegerTaylorVertexWave P O j =ᶠ[𝓝 z₀] fun _ ↦ 0 := by
      have hmem : {z : Spacetime2 | z.snd - (dist O (P j) + dist z.fst (P j)) < 0} ∈ 𝓝 z₀ :=
        (isOpen_lt hdiff_cont continuous_const).mem_nhds (sub_neg.mpr hlt)
      filter_upwards [hmem] with z hz
      exact cheegerTaylorVertexWave_of_lt (sub_neg.mp hz)
    exact continuousAt_const.congr hev.symm
  · -- Step 2: Behind the arrival cone, sector-angle continuity and shadow avoidance apply.
    rcases (mem_spacetimeBox2_iff).mp hz₀ with ⟨hx₀U, _⟩
    rcases (isPostGeometricCylinder_iff P O U t₁ t₂).mp hU with
      ⟨_, hU_ext, _, _, _, _, hray⟩
    rcases (mem_planarVisibleVertices_iff).mp hj with ⟨hvis_O, hvis_U⟩
    have hx₀_ext : z₀.fst ∈ planarPolygonExterior P := hU_ext hx₀U
    obtain ⟨_, _, hncol_O, hncol_mj, hncol_mprev⟩ := hray z₀.fst hx₀U j
    set β := planarVertexOpening P j
    set φ := planarSourceAngle P O j
    set θ₀ := planarReceiverAngle P j z₀.fst
    have hβ_mem := planarVertexOpening_mem_Ioo hP j
    have hθ₀_mem : θ₀ ∈ Set.Ioo 0 (2 * Real.pi * β) :=
      (openSegment_subset_planarPolygonExterior_iff_angle hP j hx₀_ext).mp (hvis_U z₀.fst hx₀U)
    have hφ_mem : φ ∈ Set.Ioo 0 (2 * Real.pi * β) := by
      have heq : φ = planarReceiverAngle P j O :=
        (planarSourceAngle_def P O j).trans (planarReceiverAngle_def P j O).symm
      rw [heq]
      exact (openSegment_subset_planarPolygonExterior_iff_angle hP j hO_ext).mp hvis_O
    obtain ⟨hs1, hs2, hs3, hs4⟩ :=
      cheegerTaylor_shadow_angles_avoided hP hncol_O hncol_mj hncol_mprev
    have hx₀P : z₀.fst ≠ P j := ne_vertex_of_mem_planarPolygonExterior hx₀_ext j
    have hO_pos : 0 < dist O (P j) :=
      dist_pos.mpr (ne_vertex_of_mem_planarPolygonExterior hO_ext j)
    have hx₀_pos : 0 < dist z₀.fst (P j) := dist_pos.mpr hx₀P
    have hθ_cont : ContinuousAt (planarReceiverAngle P j) z₀.fst := by
      have heq : planarReceiverAngle P j = ccwSectorAngle (P j) (planarPrevEdgeAngle P j) :=
        funext (planarReceiverAngle_def P j)
      rw [heq]
      exact continuousAt_ccwSectorAngle hx₀P
        (hθ₀_mem.2.trans (by nlinarith [Real.pi_pos, hβ_mem.2]))
    have hS_cont : ContinuousAt (fun x ↦ cheegerTaylorCoeff (planarReceiverAngle P j x) φ β)
        z₀.fst := by
      have heq : (fun x ↦ cheegerTaylorCoeff (planarReceiverAngle P j x) φ β) =
          fun x ↦ cheegerTaylorFactor (planarReceiverAngle P j x) φ β / (16 * Real.pi * β) :=
        funext fun x ↦ cheegerTaylorCoeff_def (planarReceiverAngle P j x) φ β
      rw [heq]
      have hfac_cont : ContinuousAt (fun x ↦ cheegerTaylorFactor (planarReceiverAngle P j x) φ β)
          z₀.fst :=
        ContinuousAt.comp (g := fun θ ↦ cheegerTaylorFactor θ φ β) (f := planarReceiverAngle P j)
          (continuousAt_cheegerTaylorFactor_of_bounds hβ_mem hθ₀_mem hφ_mem hs1 hs2 hs3 hs4)
          hθ_cont
      exact hfac_cont.div_const (16 * Real.pi * β)
    have hsqrt_cont : ContinuousAt (fun x : E2 ↦ Real.sqrt (dist O (P j) * dist x (P j))) z₀.fst :=
      (Real.continuous_sqrt.comp (continuous_const.mul (continuous_id.dist continuous_const))
        ).continuousAt
    have hsqrt_ne : Real.sqrt (dist O (P j) * dist z₀.fst (P j)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos hO_pos hx₀_pos)).ne'
    have hspatial_cont : ContinuousAt (fun x : E2 ↦
        -(cheegerTaylorCoeff (planarReceiverAngle P j x) φ β /
          Real.sqrt (dist O (P j) * dist x (P j)))) z₀.fst :=
      (hS_cont.div hsqrt_cont hsqrt_ne).neg
    have hcomp_cont : ContinuousAt (fun z : Spacetime2 ↦
        -(cheegerTaylorCoeff (planarReceiverAngle P j z.fst) φ β /
          Real.sqrt (dist O (P j) * dist z.fst (P j)))) z₀ :=
      ContinuousAt.comp
        (g := fun x : E2 ↦ -(cheegerTaylorCoeff (planarReceiverAngle P j x) φ β /
          Real.sqrt (dist O (P j) * dist x (P j))))
        (f := fun z : Spacetime2 ↦ z.fst) hspatial_cont hfst_cont.continuousAt
    have hev : cheegerTaylorVertexWave P O j =ᶠ[𝓝 z₀] fun z : Spacetime2 ↦
        -(cheegerTaylorCoeff (planarReceiverAngle P j z.fst) φ β /
          Real.sqrt (dist O (P j) * dist z.fst (P j))) := by
      have hmem : {z : Spacetime2 | 0 < z.snd - (dist O (P j) + dist z.fst (P j))} ∈ 𝓝 z₀ :=
        (isOpen_lt continuous_const hdiff_cont).mem_nhds (sub_pos.mpr hgt)
      filter_upwards [hmem] with z hz
      exact cheegerTaylorVertexWave_of_ge (sub_pos.mp hz).le
    exact hcomp_cont.congr hev.symm

end CheegerTaylorContinuity

end PaperLib.Analysis.PDE.CornerDiffraction

end
