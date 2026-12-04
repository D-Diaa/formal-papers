/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.ProjectionComplement
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tangent Cone Projections, Moreau Cone Decomposition, and Projection Directional Derivatives

Hilbert-space geometry linking `posTangentConeAt`, `VariationalAnalysis.convexNormalCone`,
`Metric.nearestPointProj`, and their `Optimization` counterparts (`bouligandTangentCone`,
`normalCone`, `metricProj`), culminating in Moreau's orthogonal cone decomposition on tangent and
normal cones and the Hiriart–Urruty & Lemaréchal (Proposition 5.3.5) right directional derivative
formula for metric projection onto a closed convex set:

$$
  \lim_{t \downarrow 0} t^{-1} (P_X(x + t v) - x) = P_{T_X(x)}(v).
$$

## Main declarations

- `VariationalAnalysis.convexNormalCone_eq_optimization_normalCone`,
  `VariationalAnalysis.posTangentConeAt_eq_bouligandTangentCone`,
  `VariationalAnalysis.nearestPointProj_eq_optimization_metricProj`: canonical bridges between
  `VariationalAnalysis` / `Metric` and `Optimization` cone/projection operators.
- `VariationalAnalysis.polarCone_posTangentConeAt_eq_convexNormalCone`,
  `VariationalAnalysis.polarCone_convexNormalCone_eq_posTangentConeAt`,
  `VariationalAnalysis.polar_bouligandTangentConeProperCone`,
  `VariationalAnalysis.polar_normalConeProperCone`: cone polarity dualities.
- `VariationalAnalysis.nearestPointProj_posTangentConeAt_add_convexNormalCone`,
  `VariationalAnalysis.inner_nearestPointProj_posTangentConeAt_convexNormalCone`,
  `VariationalAnalysis.norm_sq_eq_norm_proj_posTangentConeAt_sq_add_convexNormalCone_sq`,
  `VariationalAnalysis.norm_nearestPointProj_posTangentConeAt_le`,
  `VariationalAnalysis.norm_nearestPointProj_convexNormalCone_le`,
  `VariationalAnalysis.nearestPointProj_posTangentConeAt_eq_sub_convexNormalCone`: Moreau's
  orthogonal decomposition for `posTangentConeAt` and `convexNormalCone`.
- `VariationalAnalysis.tendsto_inv_smul_nearestPointProj_sub`,
  `VariationalAnalysis.tendsto_inv_smul_optimization_metricProj_sub`: Hiriart–Urruty &
  Lemaréchal Proposition 5.3.5 directional derivative of the nearest-point projection.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace VariationalAnalysis

/-! ### Canonical bridges between VariationalAnalysis and Optimization cones -/

section Bridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `VariationalAnalysis.convexNormalCone` coincides with `Optimization.normalCone`. -/
theorem convexNormalCone_eq_optimization_normalCone (X : Set H) (x : H) :
    convexNormalCone X x = Optimization.normalCone X x := by
  ext v
  simp only [mem_convexNormalCone_iff, Optimization.mem_normalCone_iff]

/-- `posTangentConeAt X x` coincides with `Optimization.bouligandTangentCone X x`. -/
theorem posTangentConeAt_eq_bouligandTangentCone (X : Set H) (x : H) :
    posTangentConeAt X x = Optimization.bouligandTangentCone X x := rfl

/-- On a nonempty closed convex set in a Hilbert space, `Metric.nearestPointProj` agrees with
`Optimization.metricProj`. -/
theorem nearestPointProj_eq_optimization_metricProj [CompleteSpace H] {X : Set H}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) (z : H) :
    Metric.nearestPointProj X z = Optimization.metricProj X z := by
  rw [Optimization.metricProj_eq_hilbertProjection hX_ne hX_closed hX_conv,
    Optimization.nearestPointProj_eq_hilbertProjection hX_ne hX_closed.isComplete hX_conv]

/-- Polarity duality: `Optimization.polarCone (posTangentConeAt X x) = convexNormalCone X x` for
convex `X` and `x ∈ X`. -/
theorem polarCone_posTangentConeAt_eq_convexNormalCone {X : Set H} (hX_conv : Convex ℝ X)
    {x : H} (hx : x ∈ X) :
    Optimization.polarCone (posTangentConeAt X x) = convexNormalCone X x := by
  rw [posTangentConeAt_eq_bouligandTangentCone,
    Optimization.polarCone_bouligandTangentCone_eq_normalCone hX_conv hx,
    ← convexNormalCone_eq_optimization_normalCone]

/-- Bipolarity: `Optimization.polarCone (convexNormalCone X x) = posTangentConeAt X x` in a real
Hilbert space for convex `X` and `x ∈ X`. -/
theorem polarCone_convexNormalCone_eq_posTangentConeAt [CompleteSpace H] {X : Set H}
    (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) :
    Optimization.polarCone (convexNormalCone X x) = posTangentConeAt X x := by
  rw [convexNormalCone_eq_optimization_normalCone,
    Optimization.polarCone_normalCone_eq_bouligandTangentCone hX_conv hx,
    ← posTangentConeAt_eq_bouligandTangentCone]

/-- Bundled `ProperCone` polarity: `(bouligandTangentConeProperCone hX_conv hx).polar` equals
`normalConeProperCone hx`. -/
theorem polar_bouligandTangentConeProperCone [CompleteSpace H] {X : Set H}
    (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) :
    (Optimization.bouligandTangentConeProperCone hX_conv hx).polar =
      Optimization.normalConeProperCone hx := by
  ext v
  change v ∈ ((Optimization.bouligandTangentConeProperCone hX_conv hx).polar : Set H) ↔
    v ∈ (Optimization.normalConeProperCone hx : Set H)
  rw [← Optimization.polarCone_eq_properCone_polar, Optimization.bouligandTangentConeProperCone_def,
    Optimization.polarCone_bouligandTangentCone_eq_normalCone hX_conv hx,
    Optimization.normalConeProperCone_def]

/-- Bundled `ProperCone` polarity: `(normalConeProperCone hx).polar` equals
`bouligandTangentConeProperCone hX_conv hx`. -/
theorem polar_normalConeProperCone [CompleteSpace H] {X : Set H}
    (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) :
    (Optimization.normalConeProperCone hx).polar =
      Optimization.bouligandTangentConeProperCone hX_conv hx := by
  rw [← polar_bouligandTangentConeProperCone hX_conv hx, ProperCone.polar_polar]

end Bridges

/-! ### Moreau orthogonal decomposition on tangent and normal cones -/

section MoreauConeDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma proj_posTangentConeAt_eq {X : Set H} (hX_conv : Convex ℝ X)
    {x : H} (hx : x ∈ X) (v : H) :
    Metric.nearestPointProj (posTangentConeAt X x) v =
      (Optimization.bouligandTangentConeProperCone hX_conv hx).proj v := by
  rw [posTangentConeAt_eq_bouligandTangentCone,
    ← Optimization.bouligandTangentConeProperCone_def hX_conv hx,
    nearestPointProj_properCone_eq_proj]

private lemma proj_convexNormalCone_eq {X : Set H} (hX_conv : Convex ℝ X)
    {x : H} (hx : x ∈ X) (v : H) :
    Metric.nearestPointProj (convexNormalCone X x) v =
      (Optimization.bouligandTangentConeProperCone hX_conv hx).polar.proj v := by
  rw [convexNormalCone_eq_optimization_normalCone,
    ← Optimization.normalConeProperCone_def hx,
    ← polar_bouligandTangentConeProperCone hX_conv hx,
    nearestPointProj_properCone_eq_proj]

/-- **Moreau's orthogonal cone decomposition** for the Bouligand tangent cone and convex normal
cone of a convex set `X` at `x ∈ X`: `P_{T_X(x)}(v) + P_{N_X(x)}(v) = v`. -/
theorem nearestPointProj_posTangentConeAt_add_convexNormalCone {X : Set H}
    (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) (v : H) :
    Metric.nearestPointProj (posTangentConeAt X x) v +
      Metric.nearestPointProj (convexNormalCone X x) v = v := by
  rw [proj_posTangentConeAt_eq hX_conv hx, proj_convexNormalCone_eq hX_conv hx]
  exact (Optimization.bouligandTangentConeProperCone hX_conv hx).add_polar_proj_eq_self v

/-- Orthogonality of `P_{T_X(x)}(v)` and `P_{N_X(x)}(v)` for convex `X` and `x ∈ X`. -/
theorem inner_nearestPointProj_posTangentConeAt_convexNormalCone {X : Set H}
    (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) (v : H) :
    ⟪Metric.nearestPointProj (posTangentConeAt X x) v,
      Metric.nearestPointProj (convexNormalCone X x) v⟫_ℝ = 0 := by
  rw [proj_posTangentConeAt_eq hX_conv hx, proj_convexNormalCone_eq hX_conv hx]
  exact (Optimization.bouligandTangentConeProperCone hX_conv hx).inner_proj_polar_proj v

/-- Pythagorean identity for Moreau's tangent/normal cone decomposition:
`‖v‖ ^ 2 = ‖P_{T_X(x)}(v)‖ ^ 2 + ‖P_{N_X(x)}(v)‖ ^ 2`. -/
theorem norm_sq_eq_norm_proj_posTangentConeAt_sq_add_convexNormalCone_sq {X : Set H}
    (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) (v : H) :
    ‖v‖ ^ 2 = ‖Metric.nearestPointProj (posTangentConeAt X x) v‖ ^ 2 +
      ‖Metric.nearestPointProj (convexNormalCone X x) v‖ ^ 2 := by
  rw [proj_posTangentConeAt_eq hX_conv hx, proj_convexNormalCone_eq hX_conv hx]
  exact (Optimization.bouligandTangentConeProperCone hX_conv hx)
    |>.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq v

/-- Norm nonexpansiveness bound `‖P_{T_X(x)}(v)‖ ≤ ‖v‖` for convex `X` and `x ∈ X`. -/
theorem norm_nearestPointProj_posTangentConeAt_le {X : Set H} (hX_conv : Convex ℝ X)
    {x : H} (hx : x ∈ X) (v : H) :
    ‖Metric.nearestPointProj (posTangentConeAt X x) v‖ ≤ ‖v‖ := by
  have hsq : ‖Metric.nearestPointProj (posTangentConeAt X x) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_norm_proj_posTangentConeAt_sq_add_convexNormalCone_sq hX_conv hx v]
    exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (Metric.nearestPointProj (posTangentConeAt X x) v), norm_nonneg v]

/-- Norm nonexpansiveness bound `‖P_{N_X(x)}(v)‖ ≤ ‖v‖` for convex `X` and `x ∈ X`. -/
theorem norm_nearestPointProj_convexNormalCone_le {X : Set H} (hX_conv : Convex ℝ X)
    {x : H} (hx : x ∈ X) (v : H) :
    ‖Metric.nearestPointProj (convexNormalCone X x) v‖ ≤ ‖v‖ := by
  have hsq : ‖Metric.nearestPointProj (convexNormalCone X x) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq_norm_proj_posTangentConeAt_sq_add_convexNormalCone_sq hX_conv hx v]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (Metric.nearestPointProj (convexNormalCone X x) v), norm_nonneg v]

/-- Expression of the tangent-cone projection as residual `v - P_{N_X(x)}(v)`. -/
theorem nearestPointProj_posTangentConeAt_eq_sub_convexNormalCone {X : Set H}
    (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) (v : H) :
    Metric.nearestPointProj (posTangentConeAt X x) v =
      v - Metric.nearestPointProj (convexNormalCone X x) v :=
  eq_sub_of_add_eq (nearestPointProj_posTangentConeAt_add_convexNormalCone hX_conv hx v)

end MoreauConeDecomposition

/-! ### Hiriart–Urruty & Lemaréchal Prop. 5.3.5: directional derivative of projection -/

section ProjectionDirectionalDerivative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma inv_smul_nearestPointProj_sub_mem_posTangentConeAt {X : Set H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X)
    (v : H) {t : ℝ} (ht : 0 < t) :
    t⁻¹ • (Metric.nearestPointProj X (x + t • v) - x) ∈ posTangentConeAt X x := by
  have hne : X.Nonempty := ⟨x, hx⟩
  have hmem : Metric.nearestPointProj X (x + t • v) ∈ X :=
    Optimization.nearestPointProj_mem_of_isClosed_convex hne hX_closed hX_conv (x + t • v)
  have hsub : Metric.nearestPointProj X (x + t • v) - x ∈ posTangentConeAt X x :=
    sub_mem_posTangentConeAt_of_convex hX_conv hx hmem
  exact smul_mem_posTangentConeAt hsub (inv_nonneg.mpr ht.le)

private lemma norm_inv_smul_nearestPointProj_sub_le {X : Set H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X)
    (v : H) {t : ℝ} (ht : 0 < t) :
    ‖t⁻¹ • (Metric.nearestPointProj X (x + t • v) - x)‖ ≤ ‖v‖ := by
  have hne : X.Nonempty := ⟨x, hx⟩
  have hpx : Metric.nearestPointProj X x = x := Metric.nearestPointProj_of_mem hx
  have hlip : ‖Metric.nearestPointProj X (x + t • v) - x‖ ≤ t * ‖v‖ := by
    calc ‖Metric.nearestPointProj X (x + t • v) - x‖
        = ‖Metric.nearestPointProj X (x + t • v) - Metric.nearestPointProj X x‖ := by rw [hpx]
      _ ≤ ‖(x + t • v) - x‖ :=
          Optimization.norm_nearestPointProj_sub_le_of_isClosed_convex hne hX_closed hX_conv _ _
      _ = t * ‖v‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc t⁻¹ * ‖Metric.nearestPointProj X (x + t • v) - x‖
      ≤ t⁻¹ * (t * ‖v‖) := mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr ht.le)
    _ = ‖v‖ := by field_simp [ht.ne']

private lemma inner_sub_radial_le_zero_of_small_t {X : Set H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) (v : H)
    {c t : ℝ} (hc : 0 ≤ c) {y : H} (hy : y ∈ X) (ht : 0 < t) (htc : t * c ≤ 1) :
    let d : H := t⁻¹ • (Metric.nearestPointProj X (x + t • v) - x)
    ⟪v - d, c • (y - x) - d⟫_ℝ ≤ 0 := by
  intro d
  have hne : X.Nonempty := ⟨x, hx⟩
  set px := Metric.nearestPointProj X (x + t • v)
  have hxw : x + t • (c • (y - x)) ∈ X := by
    have hcoeff_nn : 0 ≤ t * c := mul_nonneg ht.le hc
    have h1_nn : 0 ≤ 1 - t * c := sub_nonneg.mpr htc
    have hcomb : (1 - t * c) • x + (t * c) • y ∈ X :=
      hX_conv hx hy h1_nn hcoeff_nn (sub_add_cancel 1 (t * c))
    have heq : x + t • (c • (y - x)) = (1 - t * c) • x + (t * c) • y := by
      rw [smul_smul, smul_sub, sub_smul, one_smul]; abel
    rwa [heq]
  have hobt : ⟪(x + t • v) - px, (x + t • (c • (y - x))) - px⟫_ℝ ≤ 0 :=
    Optimization.inner_nearestPointProj_le_zero_of_isClosed_convex hne hX_closed hX_conv
      (x + t • v) hxw
  have h1 : (x + t • v) - px = t • (v - d) := by
    dsimp only [d, px]
    conv_rhs => rw [smul_sub, smul_inv_smul₀ ht.ne']
    abel
  have h2 : (x + t • (c • (y - x))) - px = t • (c • (y - x) - d) := by
    dsimp only [d, px]
    conv_rhs => rw [smul_sub, smul_inv_smul₀ ht.ne']
    abel
  rw [h1, h2, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    ← mul_assoc] at hobt
  have ht2 : 0 < t * t := mul_pos ht ht
  exact nonpos_of_mul_nonpos_right hobt ht2

/-- **Hiriart–Urruty & Lemaréchal (Proposition 5.3.5)**: for any nonempty closed convex subset
`X` of a real Hilbert space `H`, basepoint `x ∈ X`, and direction `v : H`, the one-sided
directional derivative of `Metric.nearestPointProj X` at `x` in direction `v` exists and equals
`Metric.nearestPointProj (posTangentConeAt X x) v`:
`Tendsto (fun t : ℝ ↦ t⁻¹ • (Metric.nearestPointProj X (x + t • v) - x)) (𝓝[>] 0) ...`. -/
theorem tendsto_inv_smul_nearestPointProj_sub {X : Set H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) (v : H) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (Metric.nearestPointProj X (x + t • v) - x))
      (𝓝[>] (0 : ℝ)) (𝓝 (Metric.nearestPointProj (posTangentConeAt X x) v)) := by
  set T := posTangentConeAt X x
  set p := Metric.nearestPointProj T v
  have hp_mem : p ∈ T := by
    dsimp only [p, T]
    rw [proj_posTangentConeAt_eq hX_conv hx, posTangentConeAt_eq_bouligandTangentCone,
      ← Optimization.bouligandTangentConeProperCone_def hX_conv hx]
    exact (Optimization.bouligandTangentConeProperCone hX_conv hx).proj_mem v
  have hp_closure : p ∈ closure (Optimization.radialCone X x) := by
    have hT_eq : T = closure (Optimization.radialCone X x) := by
      dsimp only [T]
      rw [posTangentConeAt_eq_bouligandTangentCone]
      exact Optimization.bouligandTangentCone_eq_closure_radialCone hX_conv hx
    rwa [← hT_eq]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set η : ℝ := ε ^ 2 / (2 * ‖v‖ + 1)
  have hη : 0 < η := div_pos (sq_pos_of_pos hε) (by positivity)
  obtain ⟨w, hw_rad, hwp⟩ := Metric.mem_closure_iff.mp hp_closure η hη
  rw [Optimization.mem_radialCone_iff] at hw_rad
  rcases hw_rad with ⟨_, c, hc, y, hy, rfl⟩
  set δ : ℝ := 1 / (c + 1)
  have hδ : 0 < δ := div_pos zero_lt_one (by linarith)
  refine ⟨δ, hδ, fun {t} ht_gt ht_dist ↦ ?_⟩
  have ht : 0 < t := mem_Ioi.mp ht_gt
  have ht_lt_δ : t < δ := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos ht] using ht_dist
  have htc : t * c ≤ 1 := by
    have h1 : t * (c + 1) ≤ 1 := (lt_div_iff₀ (by linarith : 0 < c + 1)).mp ht_lt_δ |>.le
    nlinarith [ht.le]
  set d : H := t⁻¹ • (Metric.nearestPointProj X (x + t • v) - x)
  have hd_mem : d ∈ T :=
    inv_smul_nearestPointProj_sub_mem_posTangentConeAt hX_closed hX_conv hx v ht
  have hd_norm : ‖d‖ ≤ ‖v‖ :=
    norm_inv_smul_nearestPointProj_sub_le hX_closed hX_conv hx v ht
  have hcone : ⟪v - p, d - p⟫_ℝ ≤ 0 := by
    have hcone0 := Optimization.inner_nearestPointProj_le_zero_of_isClosed_convex
      (Optimization.bouligandTangentConeProperCone hX_conv hx).nonempty
      (Optimization.bouligandTangentConeProperCone hX_conv hx).isClosed
      (Optimization.bouligandTangentConeProperCone hX_conv hx).convex v
      (by simpa [Optimization.bouligandTangentConeProperCone_def,
        ← posTangentConeAt_eq_bouligandTangentCone] using hd_mem)
    simpa [p, T, Optimization.bouligandTangentConeProperCone_def,
      ← posTangentConeAt_eq_bouligandTangentCone] using hcone0
  have hrad : ⟪v - d, c • (y - x) - d⟫_ℝ ≤ 0 :=
    inner_sub_radial_le_zero_of_small_t hX_closed hX_conv hx v hc hy ht htc
  have hsplit : ‖d - p‖ ^ 2 =
      ⟪v - d, c • (y - x) - d⟫_ℝ + ⟪v - d, p - c • (y - x)⟫_ℝ + ⟪v - p, d - p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have hinner : ⟪d - p, d - p⟫_ℝ =
        ⟪v - d, p - d⟫_ℝ + ⟪v - p, d - p⟫_ℝ := by
      have hflip : ⟪v - d, p - d⟫_ℝ = ⟪d - v, d - p⟫_ℝ := by
        rw [← neg_sub d v, ← neg_sub d p, inner_neg_left, inner_neg_right, neg_neg]
      rw [hflip, ← inner_add_left, show (d - v) + (v - p) = d - p by abel]
    have hsplit2 : ⟪v - d, p - d⟫_ℝ =
        ⟪v - d, c • (y - x) - d⟫_ℝ + ⟪v - d, p - c • (y - x)⟫_ℝ := by
      rw [← inner_add_right, show (c • (y - x) - d) + (p - c • (y - x)) = p - d by abel]
    linarith
  have hcs : ⟪v - d, p - c • (y - x)⟫_ℝ ≤ (2 * ‖v‖) * η := by
    have h1 : ⟪v - d, p - c • (y - x)⟫_ℝ ≤ ‖v - d‖ * ‖p - c • (y - x)‖ :=
      real_inner_le_norm _ _
    have hvd : ‖v - d‖ ≤ 2 * ‖v‖ := by
      calc ‖v - d‖ ≤ ‖v‖ + ‖d‖ := norm_sub_le v d
        _ ≤ ‖v‖ + ‖v‖ := by gcongr
        _ = 2 * ‖v‖ := by ring
    have hpw : ‖p - c • (y - x)‖ < η := by rwa [dist_eq_norm] at hwp
    exact h1.trans (mul_le_mul hvd hpw.le (norm_nonneg _) (by positivity))
  have hlt_sq : ‖d - p‖ ^ 2 < ε ^ 2 := by
    have hbound : ‖d - p‖ ^ 2 ≤ (2 * ‖v‖) * η := by linarith [hsplit, hcone, hrad, hcs]
    have hstrict : (2 * ‖v‖) * η < ε ^ 2 := by
      dsimp only [η]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * ‖v‖ + 1)]
      nlinarith [sq_pos_of_pos hε]
    exact hbound.trans_lt hstrict
  rw [dist_eq_norm]
  by_contra hge
  push Not at hge
  have hsq : ε ^ 2 ≤ ‖d - p‖ ^ 2 := pow_le_pow_left₀ hε.le hge 2
  linarith

/-- Formulation of Hiriart–Urruty & Lemaréchal (Proposition 5.3.5) using `Optimization.metricProj`
and `Optimization.bouligandTangentCone`. -/
theorem tendsto_inv_smul_optimization_metricProj_sub {X : Set H}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) {x : H} (hx : x ∈ X) (v : H) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (Optimization.metricProj X (x + t • v) - x))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Optimization.metricProj (Optimization.bouligandTangentCone X x) v)) := by
  have hne : X.Nonempty := ⟨x, hx⟩
  have heq : (fun t : ℝ ↦ t⁻¹ • (Optimization.metricProj X (x + t • v) - x)) =
      fun t : ℝ ↦ t⁻¹ • (Metric.nearestPointProj X (x + t • v) - x) := by
    ext t
    rw [nearestPointProj_eq_optimization_metricProj hne hX_closed hX_conv]
  have hcone_eq : Optimization.metricProj (Optimization.bouligandTangentCone X x) v =
      Metric.nearestPointProj (posTangentConeAt X x) v := by
    rw [← posTangentConeAt_eq_bouligandTangentCone]
    exact (nearestPointProj_eq_optimization_metricProj
      (Optimization.bouligandTangentConeProperCone hX_conv hx).nonempty
      (Optimization.bouligandTangentConeProperCone hX_conv hx).isClosed
      (Optimization.bouligandTangentConeProperCone hX_conv hx).convex v).symm
  rw [heq, hcone_eq]
  exact tendsto_inv_smul_nearestPointProj_sub hX_closed hX_conv hx v

end ProjectionDirectionalDerivative

end VariationalAnalysis
