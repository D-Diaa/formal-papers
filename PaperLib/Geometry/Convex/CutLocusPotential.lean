/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Convex.BallOpening

/-!
# Cut-Locus Potential, Inner Parallel Excess, and Normal Cut-Locus Distances

This module develops the inner parallel excess function, the cut-locus potential, and boundary
normal and interior ray distances to the cut locus for domains in metric, normed, and real inner
product spaces. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Inner parallel excess function**: `ConvexBoundary.innerParallelExcess D x δ`, measuring
   `Metric.infDist x (innerParallelSet D δ) - δ`, together with its vanishing characterization
   on `closure (innerParallelSet D δ)` and positivity outside `closure (ballOpening D δ)`.
2. **Cut-locus potential**: `ConvexBoundary.cutLocusPotential D x`, defined via `Metric.infEDist`
   as `sSup {δ : ℝ | 0 ≤ δ ∧ Metric.infEDist x (innerParallelSet D δ) ≤ ENNReal.ofReal δ}` so that
   empty inner parallel sets above the inradius evaluate to `⊤` rather than `0`. We establish
   nonnegativity, boundedness by `TauCeti.PDE.domainInradius D`, lower comparison with
   `Metric.boundaryDist D x`, attainment of `TauCeti.PDE.domainInradius D` on `centralSet D`,
   and inclusion of `ballOpening D r` inside `{x | r < cutLocusPotential D x}` for
   `0 < r < TauCeti.PDE.domainInradius D`.
3. **Unit outer normal and cut-locus distances**: `ConvexBoundary.unitOuterNormal`,
   `ConvexBoundary.normalDistToCutLocus` along inward rays from `regularBoundary D`, and
   interior ray and total cut-locus distances `ConvexBoundary.cutLocusRayDist` and
   `ConvexBoundary.cutLocusTotalDist`.
4. **Concrete Euclidean plane witnesses**: explicit evaluations of `cutLocusPotential`,
   `innerParallelExcess`, and `cutLocusRayDist` on the planar unit disk, plus a negative
   witness outside the closed unit disk.

## Main definitions

- `ConvexBoundary.innerParallelExcess`: inner parallel excess
  `infDist x (innerParallelSet D δ) - δ`.
- `ConvexBoundary.cutLocusPotential`: cut-locus potential defined via `Metric.infEDist`.
- `ConvexBoundary.unitOuterNormal`: unique unit outward normal vector on `regularBoundary D`.
- `ConvexBoundary.normalDistToCutLocus`: normal distance from `regularBoundary D` to the cut locus.
- `ConvexBoundary.cutLocusRayDist`: ray distance to `closure (cutLocusSing D)`.
- `ConvexBoundary.cutLocusTotalDist`: total cut-locus distance `cutLocusRayDist + boundaryDist`.

## Main results

- `ConvexBoundary.innerParallelExcess_eq_neg_of_mem_closure`,
  `ConvexBoundary.innerParallelExcess_eq_neg_of_lt_boundaryDist`,
  `ConvexBoundary.innerParallelExcess_eq_neg_of_le_boundaryDist`,
  `ConvexBoundary.innerParallelExcess_nonneg_iff_notMem_ballOpening`,
  `ConvexBoundary.innerParallelExcess_pos_of_notMem_closure_ballOpening`: sign characterization of
  the inner parallel excess function.
- `ConvexBoundary.cutLocusPotential_nonneg`, `ConvexBoundary.cutLocusPotential_le_domainInradius`,
  `ConvexBoundary.boundaryDist_le_cutLocusPotential`,
  `ConvexBoundary.cutLocusPotential_eq_domainInradius_of_mem_centralSet`: basic bounds and central
  plateau attainment for `cutLocusPotential`.
- `ConvexBoundary.lt_cutLocusPotential_of_mem_ballOpening`,
  `ConvexBoundary.le_cutLocusPotential_of_mem_ballOpening`,
  `ConvexBoundary.ballOpening_subset_superlevel_cutLocusPotential`: inclusion of ball openings in
  superlevel sets of `cutLocusPotential`.
- `ConvexBoundary.unitOuterNormal_spec`, `ConvexBoundary.unitOuterNormal_unique`,
  `ConvexBoundary.normalDistToCutLocus_nonneg`,
  `ConvexBoundary.normalDistToCutLocus_le_domainInradius`,
  `ConvexBoundary.cutLocusRayDist_nonneg`, `ConvexBoundary.boundaryDist_le_cutLocusTotalDist`,
  `ConvexBoundary.cutLocusTotalDist_nonneg`: properties of normal and ray cut-locus distances.
- `ConvexBoundary.cutLocusSing_unitDisk_eq`, `ConvexBoundary.regularBoundary_unitDisk_eq`,
  `ConvexBoundary.unitOuterNormal_unitDisk`, `ConvexBoundary.cutLocusPotential_unitDisk_eq`,
  `ConvexBoundary.cutLocusPotential_unitDisk_zero`,
  `ConvexBoundary.innerParallelExcess_unitDisk_zero_half`,
  `ConvexBoundary.cutLocusRayDist_unitDisk_zero`,
  `ConvexBoundary.cutLocusRayDist_unitDisk_frontier_eq_one`,
  `ConvexBoundary.normalDistToCutLocus_unitDisk_frontier_eq_one`,
  `ConvexBoundary.cutLocusTotalDist_unitDisk_frontier_eq_one`,
  `ConvexBoundary.cutLocusPotential_outside_unitDisk_eq_zero`: explicit planar unit-disk witnesses.

## References

- H. Federer, *Curvature Measures*, Trans. Amer. Math. Soc. **93** (1959), 418–491,
  `doi:10.1090/s0002-9947-1959-0110078-1`.
- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1996,
  `doi:10.1007/978-3-642-62010-2`.
- D. H. Fremlin, *Skeletons and Central Sets*, Proc. London Math. Soc. **74** (1997), 701–720,
  `doi:10.1112/s0024611597000233`.
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren der mathematischen
  Wissenschaften **317**, Springer-Verlag, Berlin, 1998, `doi:10.1007/978-3-642-02431-3`,
  ISBN 3-540-62772-3.
- J. Itoh and M. Tanaka, *The Lipschitz continuity of the distance function to the cut locus*,
  Trans. Amer. Math. Soc. **353** (2001), 21–40, `doi:10.1090/s0002-9947-00-02564-2`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications **151**, Cambridge University Press, Cambridge, 2014,
  `doi:10.1017/cbo9781139003858`, ISBN 978-1-107-60101-7.

## Tags

cut locus, inner parallel set, ball opening, boundary distance, convex domain
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ConvexBoundary

/-! ### Inner parallel excess function -/

section InnerParallelExcess

variable {X : Type*} [PseudoMetricSpace X]

/-- The inner parallel excess of `D` at `x` for offset `δ`:
`Metric.infDist x (innerParallelSet D δ) - δ`. -/
def innerParallelExcess (D : Set X) (x : X) (δ : ℝ) : ℝ :=
  Metric.infDist x (innerParallelSet D δ) - δ

/-- Definitional unfolding of `ConvexBoundary.innerParallelExcess`. -/
theorem innerParallelExcess_def (D : Set X) (x : X) (δ : ℝ) :
    innerParallelExcess D x δ = Metric.infDist x (innerParallelSet D δ) - δ := by
  rw [innerParallelExcess]

/-- If `x ∈ closure (innerParallelSet D δ)`, then `innerParallelExcess D x δ = -δ`. -/
@[simp, grind =]
theorem innerParallelExcess_eq_neg_of_mem_closure {D : Set X} {x : X} {δ : ℝ}
    (hx : x ∈ closure (innerParallelSet D δ)) :
    innerParallelExcess D x δ = -δ := by
  rw [innerParallelExcess_def, Metric.infDist_zero_of_mem_closure hx, zero_sub]

/-- If `x ∈ D` and `δ < Metric.boundaryDist D x`, then `innerParallelExcess D x δ = -δ`. -/
theorem innerParallelExcess_eq_neg_of_lt_boundaryDist {D : Set X} {x : X} {δ : ℝ}
    (hxD : x ∈ D) (hδ : δ < Metric.boundaryDist D x) :
    innerParallelExcess D x δ = -δ :=
  innerParallelExcess_eq_neg_of_mem_closure (subset_closure (mem_innerParallelSet.mpr ⟨hxD, hδ⟩))

end InnerParallelExcess

section InnerParallelExcessNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dist_convexCombo_left {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    dist x ((1 - t) • x + t • y) = t * dist x y := by
  have hsub : x - ((1 - t) • x + t • y) = t • (x - y) := by module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht, ← dist_eq_norm]

private lemma dist_convexCombo_right {t : ℝ} (ht : t ≤ 1) (x y : E) :
    dist y ((1 - t) • x + t • y) = (1 - t) * dist y x := by
  have hsub : y - ((1 - t) • x + t • y) = (1 - t) • (y - x) := by module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht), ← dist_eq_norm]

private lemma add_boundaryDist_div_smul_mem {D : Set E} {p u : E} (hpD : p ∈ D) {Rw : ℝ}
    (hRw : 0 < Rw) (hu : ‖u‖ < Rw) :
    p + (Metric.boundaryDist D p / Rw) • u ∈ D := by
  rcases eq_or_lt_of_le (Metric.boundaryDist_nonneg D p) with hbp0 | hbp_pos
  · simpa [← hbp0] using hpD
  · by_contra hnot
    have hle := Metric.boundaryDist_le_dist_of_notMem (x := p) hnot
    have hdist : dist p (p + (Metric.boundaryDist D p / Rw) • u) =
        (Metric.boundaryDist D p / Rw) * ‖u‖ := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hbp_pos.le hRw.le)]
    have hlt : (Metric.boundaryDist D p / Rw) * ‖u‖ < Metric.boundaryDist D p := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hRw]
      exact mul_lt_mul_of_pos_left hu hbp_pos
    linarith

private lemma boundaryDist_convex_comb_ge_aux {D : Set E} (hD : Convex ℝ D) (hDc : Dᶜ.Nonempty)
    {x z : E} (hxD : x ∈ D) (hzD : z ∈ D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Metric.boundaryDist D x + t * Metric.boundaryDist D z ≤
      Metric.boundaryDist D ((1 - t) • x + t • z) := by
  set x' : E := (1 - t) • x + t • z
  set Rw : ℝ := (1 - t) * Metric.boundaryDist D x + t * Metric.boundaryDist D z
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1)
      (Metric.boundaryDist_nonneg D x)) (mul_nonneg ht0 (Metric.boundaryDist_nonneg D z))) with
    hRw0 | hRw_pos
  · dsimp only [Rw]
    rw [← hRw0]
    exact Metric.boundaryDist_nonneg D x'
  · rw [Metric.boundaryDist_def, Metric.le_infDist hDc]
    intro w hw
    by_contra hlt
    push Not at hlt
    set u : E := w - x'
    have hu_lt : ‖u‖ < Rw := by
      have hlt' : dist w x' < Rw := by simpa [Rw, dist_comm] using hlt
      simpa [u, dist_eq_norm] using hlt'
    have hux := add_boundaryDist_div_smul_mem hxD hRw_pos hu_lt
    have huz := add_boundaryDist_div_smul_mem hzD hRw_pos hu_lt
    have hw_eq : w = (1 - t) • (x + (Metric.boundaryDist D x / Rw) • u) +
        t • (z + (Metric.boundaryDist D z / Rw) • u) := by
      have hcoef : (1 - t) * (Metric.boundaryDist D x / Rw) +
          t * (Metric.boundaryDist D z / Rw) = 1 := by
        have hRw_ne : Rw ≠ 0 := hRw_pos.ne'
        field_simp [Rw]
        ring
      have hcomb : (1 - t) • (Metric.boundaryDist D x / Rw) • u +
          t • (Metric.boundaryDist D z / Rw) • u = u := by
        rw [smul_smul, smul_smul, ← add_smul, hcoef, one_smul]
      rw [smul_add, smul_add]
      calc w = x' + u := by simp [u]
        _ = ((1 - t) • x + t • z) + ((1 - t) • (Metric.boundaryDist D x / Rw) • u +
            t • (Metric.boundaryDist D z / Rw) • u) := by rw [hcomb]
        _ = ((1 - t) • x + (1 - t) • (Metric.boundaryDist D x / Rw) • u) +
            (t • z + t • (Metric.boundaryDist D z / Rw) • u) := by abel
    exact hw (hw_eq ▸ hD hux huz (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t))

/-- For a convex set `D` with `Dᶜ.Nonempty`, if `x ∈ D`, `δ ≤ Metric.boundaryDist D x`, and
`δ < TauCeti.PDE.domainInradius D`, then `x ∈ closure (innerParallelSet D δ)` and hence
`innerParallelExcess D x δ = -δ`. -/
theorem innerParallelExcess_eq_neg_of_le_boundaryDist {D : Set E} (hD : Convex ℝ D)
    (hDc : Dᶜ.Nonempty) {x : E} (hxD : x ∈ D) {δ : ℝ} (hδ_le : δ ≤ Metric.boundaryDist D x)
    (hδR : δ < TauCeti.PDE.domainInradius D) :
    innerParallelExcess D x δ = -δ := by
  refine innerParallelExcess_eq_neg_of_mem_closure (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨z, hz⟩ := innerParallelSet_nonempty_of_lt_domainInradius ⟨x, hxD⟩ hδR
  obtain ⟨hzD, hz_bd⟩ := mem_innerParallelSet.mp hz
  set t : ℝ := min (1 / 2) (ε / (2 * (dist x z + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set x' : E := (1 - t) • x + t • z
  refine ⟨x', mem_innerParallelSet.mpr ⟨?_, ?_⟩, ?_⟩
  · exact hD hxD hzD (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  · have h_le := boundaryDist_convex_comb_ge_aux hD hDc hxD hzD ht0.le ht1.le
    have hlt_strict : δ < (1 - t) * Metric.boundaryDist D x + t * Metric.boundaryDist D z := by
      nlinarith
    exact hlt_strict.trans_le h_le
  · have htle : t ≤ ε / (2 * (dist x z + 1)) := min_le_right _ _
    calc dist x x' = t * dist x z := dist_convexCombo_left ht0.le x z
      _ ≤ (ε / (2 * (dist x z + 1))) * dist x z := mul_le_mul_of_nonneg_right htle dist_nonneg
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have hdxz : dist x z < 2 * (dist x z + 1) := by linarith [dist_nonneg (x := x) (y := z)]
        nlinarith

/-- For a convex open set `D` with `Dᶜ.Nonempty` and `0 < δ < TauCeti.PDE.domainInradius D`,
`innerParallelExcess D x δ ≥ 0` if and only if `x ∉ ballOpening D δ`. -/
theorem innerParallelExcess_nonneg_iff_notMem_ballOpening {D : Set E} (hD : Convex ℝ D)
    (hD_open : IsOpen D) (hDc : Dᶜ.Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδR : δ < TauCeti.PDE.domainInradius D) (x : E) :
    0 ≤ innerParallelExcess D x δ ↔ x ∉ ballOpening D δ := by
  rw [ballOpening_eq_setOf_infDist_lt hD hD_open hDc hδ0 hδR, mem_ofPred_eq, not_lt,
    innerParallelExcess_def, sub_nonneg]

/-- If `D` is convex and open with `Dᶜ.Nonempty`, `0 < δ < TauCeti.PDE.domainInradius D`, and
`x ∉ closure (ballOpening D δ)`, then `0 < innerParallelExcess D x δ`. -/
theorem innerParallelExcess_pos_of_notMem_closure_ballOpening {D : Set E} (_hD : Convex ℝ D)
    (_hD_open : IsOpen D) (hDc : Dᶜ.Nonempty) {δ : ℝ} (hδ0 : 0 < δ)
    (hδR : δ < TauCeti.PDE.domainInradius D) {x : E} (hx : x ∉ closure (ballOpening D δ)) :
    0 < innerParallelExcess D x δ := by
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, TauCeti.PDE.domainInradius_empty] at hδR
    linarith
  have hDδ_ne : (innerParallelSet D δ).Nonempty :=
    innerParallelSet_nonempty_of_lt_domainInradius hD_ne hδR
  have hBδ_ne : (ballOpening D δ).Nonempty :=
    hDδ_ne.mono (innerParallelSet_subset_ballOpening hDc hδ0)
  set r' : ℝ := Metric.infDist x (ballOpening D δ)
  have hr'_pos : 0 < r' := (Metric.infDist_pos_iff_notMem_closure hBδ_ne).mp hx
  have hle : δ + r' ≤ Metric.infDist x (innerParallelSet D δ) := by
    rw [Metric.le_infDist hDδ_ne]
    intro z hz
    have hcb : Metric.closedBall z δ ⊆ D :=
      closedBall_subset_of_mem_innerParallelSet hDc hδ0.le hz
    have hz_ball : Metric.ball z δ ⊆ ballOpening D δ := fun w hw ↦
      mem_ballOpening_iff.mpr ⟨z, Metric.ball_subset_closedBall.trans hcb, hw⟩
    have hxz_ge : δ ≤ dist x z := by
      by_contra hlt
      rw [not_le] at hlt
      exact hx (subset_closure (hz_ball (Metric.mem_ball.mpr hlt)))
    have hxz_pos : 0 < dist x z := lt_of_lt_of_le hδ0 hxz_ge
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set η : ℝ := min (δ / 2) (ε / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ0) (half_pos hε)
    have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ0)
    have hη_le_ε : η ≤ ε := (min_le_right _ _).trans (half_le_self hε.le)
    set t : ℝ := (δ - η) / dist x z
    have ht0 : 0 < t := div_pos (sub_pos.mpr hη_lt_δ) hxz_pos
    have ht1 : t ≤ 1 := (div_le_one hxz_pos).mpr (by linarith)
    set w : E := (1 - t) • z + t • x
    have hw_mem : w ∈ ballOpening D δ := by
      refine hz_ball (Metric.mem_ball.mpr ?_)
      have hwz : dist w z = t * dist x z := by
        rw [dist_comm, dist_convexCombo_left ht0.le z x, dist_comm z x]
      have htd : t * dist x z = δ - η := div_mul_cancel₀ (δ - η) hxz_pos.ne'
      linarith
    have hr'_le : r' ≤ dist x w := Metric.infDist_le_dist_of_mem hw_mem
    have hxw : dist x w = (1 - t) * dist x z := dist_convexCombo_right ht1 z x
    have h1td : (1 - t) * dist x z = dist x z - (δ - η) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ (δ - η) hxz_pos.ne']
    linarith
  rw [innerParallelExcess_def]
  linarith

end InnerParallelExcessNormed

/-! ### Cut-locus potential -/

section CutLocusPotentialMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The cut-locus potential `ρ_D(x) = sup {δ ≥ 0 | infEDist x (innerParallelSet D δ) ≤ ofReal δ}`.
Using `Metric.infEDist` ensures that empty inner parallel sets above `TauCeti.PDE.domainInradius D`
have extended distance `⊤` rather than `0`. -/
def cutLocusPotential (D : Set X) (x : X) : ℝ :=
  sSup {δ : ℝ | 0 ≤ δ ∧ Metric.infEDist x (innerParallelSet D δ) ≤ ENNReal.ofReal δ}

/-- Definitional unfolding of `ConvexBoundary.cutLocusPotential`. -/
theorem cutLocusPotential_def (D : Set X) (x : X) :
    cutLocusPotential D x =
      sSup {δ : ℝ | 0 ≤ δ ∧ Metric.infEDist x (innerParallelSet D δ) ≤ ENNReal.ofReal δ} := by
  rw [cutLocusPotential]

/-- When `0 ≤ δ` and `innerParallelSet D δ` is nonempty, membership in the defining set of
`cutLocusPotential D x` is equivalent to `Metric.infDist x (innerParallelSet D δ) ≤ δ`. -/
theorem mem_cutLocusPotential_set_iff {D : Set X} {x : X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hne : (innerParallelSet D δ).Nonempty) :
    δ ∈ {δ : ℝ | 0 ≤ δ ∧ Metric.infEDist x (innerParallelSet D δ) ≤ ENNReal.ofReal δ} ↔
      Metric.infDist x (innerParallelSet D δ) ≤ δ := by
  change (0 ≤ δ ∧ Metric.infEDist x (innerParallelSet D δ) ≤ ENNReal.ofReal δ) ↔
    (Metric.infEDist x (innerParallelSet D δ)).toReal ≤ δ
  rw [and_iff_right hδ]
  have h1 := ENNReal.toReal_le_toReal (Metric.infEDist_ne_top (x := x) hne)
    (ENNReal.ofReal_ne_top (r := δ))
  rw [ENNReal.toReal_ofReal hδ] at h1
  exact h1.symm

/-- For a bounded set `D`, the defining set of `cutLocusPotential D x` is bounded above by
`TauCeti.PDE.domainInradius D`. -/
theorem bddAbove_cutLocusPotential_set {D : Set X} (hD_bdd : Bornology.IsBounded D) (x : X) :
    BddAbove {δ : ℝ | 0 ≤ δ ∧ Metric.infEDist x (innerParallelSet D δ) ≤ ENNReal.ofReal δ} := by
  refine ⟨TauCeti.PDE.domainInradius D, fun δ hδ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hemp : innerParallelSet D δ = ∅ :=
    innerParallelSet_eq_empty_of_domainInradius_le hD_bdd hlt.le
  have hle := hδ.2
  rw [hemp, Metric.infEDist_empty] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- If `D` is open with `Dᶜ.Nonempty` and `x ∈ closure D`, then `0` belongs to the defining set of
`cutLocusPotential D x`. -/
theorem zero_mem_cutLocusPotential_set {D : Set X} (hD_open : IsOpen D) (hDc : Dᶜ.Nonempty)
    {x : X} (hx : x ∈ closure D) :
    (0 : ℝ) ∈ {δ : ℝ | 0 ≤ δ ∧ Metric.infEDist x (innerParallelSet D δ) ≤ ENNReal.ofReal δ} := by
  refine ⟨le_rfl, ?_⟩
  rw [innerParallelSet_zero_of_isOpen hD_open hDc, Metric.mem_closure_iff_infEDist_zero.mp hx]
  exact zero_le

/-- The cut-locus potential `cutLocusPotential D x` is always nonnegative. -/
theorem cutLocusPotential_nonneg (D : Set X) (x : X) : 0 ≤ cutLocusPotential D x := by
  rw [cutLocusPotential_def]
  exact Real.sSup_nonneg fun _ hδ ↦ hδ.1

/-- For a bounded set `D`, `cutLocusPotential D x ≤ TauCeti.PDE.domainInradius D`. -/
theorem cutLocusPotential_le_domainInradius {D : Set X} (hD_bdd : Bornology.IsBounded D) (x : X) :
    cutLocusPotential D x ≤ TauCeti.PDE.domainInradius D := by
  rw [cutLocusPotential_def]
  refine Real.sSup_le (fun δ hδ ↦ ?_) (TauCeti.PDE.domainInradius_nonneg D)
  by_contra hlt
  push Not at hlt
  have hemp : innerParallelSet D δ = ∅ :=
    innerParallelSet_eq_empty_of_domainInradius_le hD_bdd hlt.le
  have hle := hδ.2
  rw [hemp, Metric.infEDist_empty] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- For an open bounded set `D` with `Dᶜ.Nonempty` and `x ∈ D`,
`Metric.boundaryDist D x ≤ cutLocusPotential D x`. -/
theorem boundaryDist_le_cutLocusPotential {D : Set X} (_hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (_hDc : Dᶜ.Nonempty) {x : X} (hx : x ∈ D) :
    Metric.boundaryDist D x ≤ cutLocusPotential D x := by
  have hb_nonneg : 0 ≤ Metric.boundaryDist D x := Metric.boundaryDist_nonneg D x
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
  · rw [← hb0]
    exact cutLocusPotential_nonneg D x
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := max 0 (Metric.boundaryDist D x - ε)
    have hδ0 : 0 ≤ δ := le_max_left _ _
    have hδ_lt : δ < Metric.boundaryDist D x := max_lt hb_pos (sub_lt_self _ hε)
    have hmem :
        δ ∈ {t : ℝ | 0 ≤ t ∧ Metric.infEDist x (innerParallelSet D t) ≤ ENNReal.ofReal t} := by
      refine ⟨hδ0, ?_⟩
      rw [Metric.infEDist_zero_of_mem (mem_innerParallelSet.mpr ⟨hx, hδ_lt⟩)]
      exact zero_le
    have hδ_le : δ ≤ cutLocusPotential D x :=
      le_csSup (bddAbove_cutLocusPotential_set hD_bdd x) hmem
    have hsub_le : Metric.boundaryDist D x - ε ≤ δ := le_max_right _ _
    linarith

/-- For a bounded set `D` with `Dᶜ.Nonempty` and `x ∈ centralSet D`, the cut-locus potential
attains the domain inradius: `cutLocusPotential D x = TauCeti.PDE.domainInradius D`. -/
theorem cutLocusPotential_eq_domainInradius_of_mem_centralSet {D : Set X}
    (hD_bdd : Bornology.IsBounded D) (hDc : Dᶜ.Nonempty) {x : X} (hx : x ∈ centralSet D) :
    cutLocusPotential D x = TauCeti.PDE.domainInradius D := by
  refine le_antisymm (cutLocusPotential_le_domainInradius hD_bdd x) ?_
  rw [centralSet_def, mem_ballOpening_iff] at hx
  obtain ⟨y, hsub, hyb⟩ := hx
  set R : ℝ := TauCeti.PDE.domainInradius D
  have hR_pos : 0 < R := pos_of_mem_ball hyb
  have hyx : dist x y < R := Metric.mem_ball.mp hyb
  have hyD : y ∈ D := hsub (Metric.mem_ball_self hR_pos)
  have hR_le : R ≤ Metric.boundaryDist D y := by
    rw [Metric.boundaryDist_def, Metric.le_infDist hDc]
    intro w hw
    by_contra hlt
    exact hw (hsub (Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge hlt)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := max 0 (max (dist x y) (R - ε))
  have hδ0 : 0 ≤ δ := le_max_left _ _
  have hδ_lt : δ < R := max_lt hR_pos (max_lt hyx (sub_lt_self R hε))
  have hy_mem : y ∈ innerParallelSet D δ :=
    mem_innerParallelSet.mpr ⟨hyD, lt_of_lt_of_le hδ_lt hR_le⟩
  have hxy_le_δ : dist x y ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have hmem :
      δ ∈ {t : ℝ | 0 ≤ t ∧ Metric.infEDist x (innerParallelSet D t) ≤ ENNReal.ofReal t} := by
    refine ⟨hδ0, ?_⟩
    calc Metric.infEDist x (innerParallelSet D δ)
        ≤ edist x y := Metric.infEDist_le_edist_of_mem hy_mem
      _ = ENNReal.ofReal (dist x y) := edist_dist x y
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hxy_le_δ
  have hδ_le : δ ≤ cutLocusPotential D x :=
    le_csSup (bddAbove_cutLocusPotential_set hD_bdd x) hmem
  have hsub_le : R - ε ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end CutLocusPotentialMetric

section CutLocusPotentialNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a convex open bounded set `D` with `Dᶜ.Nonempty`, `0 < r < TauCeti.PDE.domainInradius D`,
and `x ∈ ballOpening D r`, we have `r < cutLocusPotential D x`. -/
theorem lt_cutLocusPotential_of_mem_ballOpening {D : Set E} (hD : Convex ℝ D) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hDc : Dᶜ.Nonempty) {r : ℝ} (hr0 : 0 < r)
    (hrR : r < TauCeti.PDE.domainInradius D) {x : E} (hx : x ∈ ballOpening D r) :
    r < cutLocusPotential D x := by
  have hD_ne : D.Nonempty := ⟨x, ballOpening_subset D r hx⟩
  have hDr_ne : (innerParallelSet D r).Nonempty :=
    innerParallelSet_nonempty_of_lt_domainInradius hD_ne hrR
  rw [ballOpening_eq_setOf_infDist_lt hD hD_open hDc hr0 hrR, mem_ofPred_eq,
    Metric.infDist_lt_iff hDr_ne] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  obtain ⟨hyD, hy_bd⟩ := mem_innerParallelSet.mp hy
  set r' : ℝ := (r + Metric.boundaryDist D y) / 2
  have hr_lt_r' : r < r' := by
    dsimp only [r']
    linarith
  have hr'_lt_bd : r' < Metric.boundaryDist D y := by
    dsimp only [r']
    linarith
  have hy' : y ∈ innerParallelSet D r' := mem_innerParallelSet.mpr ⟨hyD, hr'_lt_bd⟩
  have hmem :
      r' ∈ {t : ℝ | 0 ≤ t ∧ Metric.infEDist x (innerParallelSet D t) ≤ ENNReal.ofReal t} := by
    refine ⟨(hr0.trans hr_lt_r').le, ?_⟩
    calc Metric.infEDist x (innerParallelSet D r')
        ≤ edist x y := Metric.infEDist_le_edist_of_mem hy'
      _ = ENNReal.ofReal (dist x y) := edist_dist x y
      _ ≤ ENNReal.ofReal r' := ENNReal.ofReal_le_ofReal (hxy.trans hr_lt_r').le
  exact hr_lt_r'.trans_le (le_csSup (bddAbove_cutLocusPotential_set hD_bdd x) hmem)

/-- For a convex open bounded set `D` with `Dᶜ.Nonempty`, `0 < r ≤ TauCeti.PDE.domainInradius D`,
and `x ∈ ballOpening D r`, we have `r ≤ cutLocusPotential D x`. -/
theorem le_cutLocusPotential_of_mem_ballOpening {D : Set E} (hD : Convex ℝ D) (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) (hDc : Dᶜ.Nonempty) {r : ℝ} (hr0 : 0 < r)
    (hrR : r ≤ TauCeti.PDE.domainInradius D) {x : E} (hx : x ∈ ballOpening D r) :
    r ≤ cutLocusPotential D x := by
  rcases eq_or_lt_of_le hrR with rfl | hlt
  · rw [← centralSet_def] at hx
    exact (cutLocusPotential_eq_domainInradius_of_mem_centralSet hD_bdd hDc hx).ge
  · exact (lt_cutLocusPotential_of_mem_ballOpening hD hD_open hD_bdd hDc hr0 hlt hx).le

/-- For a convex open bounded set `D` with `Dᶜ.Nonempty` and `0 < r < TauCeti.PDE.domainInradius D`,
`ballOpening D r` is contained in the strict superlevel set `{x | r < cutLocusPotential D x}`. -/
theorem ballOpening_subset_superlevel_cutLocusPotential {D : Set E} (hD : Convex ℝ D)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hDc : Dᶜ.Nonempty) {r : ℝ}
    (hr0 : 0 < r) (hrR : r < TauCeti.PDE.domainInradius D) :
    ballOpening D r ⊆ {x : E | r < cutLocusPotential D x} :=
  fun _ hx ↦ lt_cutLocusPotential_of_mem_ballOpening hD hD_open hD_bdd hDc hr0 hrR hx

end CutLocusPotentialNormed

/-! ### Unit outer normal and cut-locus ray distances -/

section NormalDistances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unique unit outward normal vector `u ∈ Optimization.normalCone (closure D) x` at a
regular boundary point `x ∈ regularBoundary D`, and `0` otherwise. -/
def unitOuterNormal (D : Set E) (x : E) : E :=
  @dite _ (x ∈ regularBoundary D) (Classical.propDecidable _)
    (fun hx ↦ Classical.choose (mem_regularBoundary_iff.mp hx).2)
    (fun _ ↦ 0)

/-- Definitional unfolding of `ConvexBoundary.unitOuterNormal`. -/
theorem unitOuterNormal_def (D : Set E) (x : E) :
    unitOuterNormal D x =
      @dite _ (x ∈ regularBoundary D) (Classical.propDecidable _)
        (fun hx ↦ Classical.choose (mem_regularBoundary_iff.mp hx).2)
        (fun _ ↦ 0) := by
  rw [unitOuterNormal]

/-- Specification of `unitOuterNormal D x` when `x ∈ regularBoundary D`: it has norm `1` and lies
in `Optimization.normalCone (closure D) x`. -/
theorem unitOuterNormal_spec {D : Set E} {x : E} (hx : x ∈ regularBoundary D) :
    ‖unitOuterNormal D x‖ = 1 ∧ unitOuterNormal D x ∈ Optimization.normalCone (closure D) x := by
  rw [unitOuterNormal_def, dite_eq_left hx]
  exact (Classical.choose_spec (mem_regularBoundary_iff.mp hx).2).1

/-- Uniqueness of `unitOuterNormal D x` at a regular boundary point `x ∈ regularBoundary D`. -/
theorem unitOuterNormal_unique {D : Set E} {x u : E} (hx : x ∈ regularBoundary D)
    (hu1 : ‖u‖ = 1) (hu2 : u ∈ Optimization.normalCone (closure D) x) :
    u = unitOuterNormal D x := by
  rw [unitOuterNormal_def, dite_eq_left hx]
  exact (Classical.choose_spec (mem_regularBoundary_iff.mp hx).2).2 u ⟨hu1, hu2⟩

/-- Outside `regularBoundary D`, `unitOuterNormal D x` vanishes. -/
@[simp, grind =]
theorem unitOuterNormal_of_notMem {D : Set E} {x : E} (hx : x ∉ regularBoundary D) :
    unitOuterNormal D x = 0 := by
  rw [unitOuterNormal_def, dite_eq_right hx]

/-- Normal distance from a regular boundary point `x ∈ regularBoundary D` to the cut locus along
the inward normal ray `t ↦ x - t • unitOuterNormal D x`, and `0` outside `regularBoundary D`. -/
def normalDistToCutLocus (D : Set E) (x : E) : ℝ :=
  @dite _ (x ∈ regularBoundary D) (Classical.propDecidable _)
    (fun _ ↦ sSup {t : ℝ | 0 ≤ t ∧ nearestPoints (frontier D) (x - t • unitOuterNormal D x) = {x}})
    (fun _ ↦ 0)

/-- Definitional unfolding of `ConvexBoundary.normalDistToCutLocus`. -/
theorem normalDistToCutLocus_def (D : Set E) (x : E) :
    normalDistToCutLocus D x =
      @dite _ (x ∈ regularBoundary D) (Classical.propDecidable _)
        (fun _ ↦ sSup {t : ℝ |
          0 ≤ t ∧ nearestPoints (frontier D) (x - t • unitOuterNormal D x) = {x}})
        (fun _ ↦ 0) := by
  rw [normalDistToCutLocus]

/-- Outside `regularBoundary D`, `normalDistToCutLocus D x = 0`. -/
@[simp, grind =]
theorem normalDistToCutLocus_of_notMem_regularBoundary {D : Set E} {x : E}
    (hx : x ∉ regularBoundary D) :
    normalDistToCutLocus D x = 0 := by
  rw [normalDistToCutLocus_def, dite_eq_right hx]

/-- At `x ∈ regularBoundary D`, `normalDistToCutLocus D x` unfolds to the supremum over `t ≥ 0`
for which `{x}` is the nearest-point set in `frontier D` to `x - t • unitOuterNormal D x`. -/
theorem normalDistToCutLocus_of_mem_regularBoundary {D : Set E} {x : E}
    (hx : x ∈ regularBoundary D) :
    normalDistToCutLocus D x =
      sSup {t : ℝ | 0 ≤ t ∧ nearestPoints (frontier D) (x - t • unitOuterNormal D x) = {x}} := by
  rw [normalDistToCutLocus_def, dite_eq_left hx]

/-- `normalDistToCutLocus D x` is always nonnegative. -/
theorem normalDistToCutLocus_nonneg (D : Set E) (x : E) : 0 ≤ normalDistToCutLocus D x := by
  by_cases hx : x ∈ regularBoundary D
  · rw [normalDistToCutLocus_of_mem_regularBoundary hx]
    exact Real.sSup_nonneg fun _ ht ↦ ht.1
  · rw [normalDistToCutLocus_of_notMem_regularBoundary hx]

private lemma infDist_frontier_le_boundaryDist {D : Set E} (hD_open : IsOpen D)
    (hDc : Dᶜ.Nonempty) {y : E} (hyD : y ∈ D) :
    Metric.infDist y (frontier D) ≤ Metric.boundaryDist D y := by
  rw [Metric.boundaryDist_def, Metric.le_infDist hDc]
  intro w hw
  have hconn : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  set γ : ℝ → E := fun s ↦ (1 - s) • y + s • w
  have hγ_cont : Continuous γ := by fun_prop
  have hγ0 : γ 0 ∈ interior D := by
    rw [hD_open.interior_eq]
    simpa [γ] using hyD
  have hγ1 : γ 1 ∉ interior D := by
    rw [hD_open.interior_eq]
    simpa [γ] using hw
  have hmem_fr : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∈ frontier D := by
    by_contra hno
    push Not at hno
    have hdisj : Disjoint (γ '' Icc 0 1) (frontier D) :=
      disjoint_left.mpr fun _ ⟨s, hs, hsq⟩ hfr ↦ hno s hs (hsq ▸ hfr)
    have hsub_union : γ '' Icc 0 1 ⊆ interior D ∪ (closure D)ᶜ := by
      intro z hz
      by_cases hz_int : z ∈ interior D
      · exact Or.inl hz_int
      · exact Or.inr fun hz_cl ↦ disjoint_left.mp hdisj hz ⟨hz_cl, hz_int⟩
    have hconn_im := hconn.image γ hγ_cont.continuousOn
    rcases hconn_im.isPreconnected.subset_or_subset (isOpen_interior (s := D))
        isClosed_closure.isOpen_compl
        (disjoint_left.mpr fun z hz1 hz2 ↦ hz2 (subset_closure (interior_subset hz1)))
        hsub_union with hsub1 | hsub2
    · exact hγ1 (hsub1 ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩)
    · exact hsub2 ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩ (subset_closure (interior_subset hγ0))
  obtain ⟨s, ⟨hs0, hs1⟩, hs_fr⟩ := hmem_fr
  calc Metric.infDist y (frontier D) ≤ dist y (γ s) := Metric.infDist_le_dist_of_mem hs_fr
    _ = s * dist y w := dist_convexCombo_left hs0 y w
    _ ≤ 1 * dist y w := mul_le_mul_of_nonneg_right hs1 dist_nonneg
    _ = dist y w := one_mul _

private lemma metricProj_closure_mem_frontier_of_notMem [CompleteSpace E] {D : Set E}
    (hD : Convex ℝ D) (hD_open : IsOpen D) {x y : E} (hx_cl : x ∈ closure D)
    (hy_not_cl : y ∉ closure D) :
    Optimization.metricProj (closure D) y ∈ frontier D := by
  have hcl_ne : (closure D).Nonempty := ⟨x, hx_cl⟩
  set p : E := Optimization.metricProj (closure D) y
  have hp_cl : p ∈ closure D := Optimization.metricProj_mem hcl_ne isClosed_closure hD.closure y
  have hp_near : p ∈ nearestPoints (closure D) y := by
    rw [nearestPoints_eq_singleton_metricProj hcl_ne isClosed_closure hD.closure y]
    exact mem_singleton p
  have hp_dist_le : ∀ q ∈ closure D, dist y p ≤ dist y q := fun q hq ↦ by
    rw [(mem_nearestPoints_iff.mp hp_near).2]
    exact Metric.infDist_le_dist_of_mem hq
  refine ⟨hp_cl, fun hp_int ↦ ?_⟩
  rw [hD_open.interior_eq] at hp_int
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open p hp_int
  have hyp_pos : 0 < dist y p := by
    by_contra h0
    have heq : y = p := dist_le_zero.mp (le_of_not_gt h0)
    exact hy_not_cl (heq ▸ hp_cl)
  set s : ℝ := min (1 / 2) (r / (2 * dist y p))
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set q : E := (1 - s) • p + s • y
  have hqp_lt : dist q p < r := by
    have hsle : s ≤ r / (2 * dist y p) := min_le_right _ _
    calc dist q p = s * dist y p := by
          rw [dist_comm, dist_convexCombo_left hs0.le p y, dist_comm p y]
      _ ≤ (r / (2 * dist y p)) * dist y p := mul_le_mul_of_nonneg_right hsle dist_nonneg
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hq_cl : q ∈ closure D := subset_closure (hr_sub (Metric.mem_ball.mpr hqp_lt))
  have hdist_q : dist y q < dist y p := by
    rw [dist_convexCombo_right hs1.le p y]
    nlinarith
  linarith [hp_dist_le q hq_cl]

private lemma not_nearestPoints_frontier_inward_of_notMem [CompleteSpace E] {D : Set E}
    (hD : Convex ℝ D) (hD_open : IsOpen D) {x : E} (hx : x ∈ regularBoundary D) {t : ℝ}
    (ht0 : 0 < t) (hyD : x - t • unitOuterNormal D x ∉ D)
    (hx_near : x ∈ nearestPoints (frontier D) (x - t • unitOuterNormal D x)) : False := by
  -- Step 1: Identify `x` with the metric projection of `y = x - t • u` onto `closure D`.
  obtain ⟨hu1, hu2⟩ := unitOuterNormal_spec hx
  have hx_fr : x ∈ frontier D := regularBoundary_subset_frontier D hx
  have hx_cl : x ∈ closure D := frontier_subset_closure hx_fr
  set u : E := unitOuterNormal D x
  set y : E := x - t • u
  have hyx : dist y x = t := by
    have hsub : y - x = (-t) • u := by dsimp only [y]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonpos (by linarith), hu1, mul_one, neg_neg]
  have hinf_eq : Metric.infDist y (frontier D) = t := by
    rw [← (mem_nearestPoints_iff.mp hx_near).2, hyx]
  have hy_not_cl : y ∉ closure D := by
    intro hy_cl
    have hy_fr : y ∈ frontier D := ⟨hy_cl, by rwa [hD_open.interior_eq]⟩
    linarith [Metric.infDist_zero_of_mem hy_fr]
  have hcl_ne : (closure D).Nonempty := ⟨x, hx_cl⟩
  set p : E := Optimization.metricProj (closure D) y
  have hp_near : p ∈ nearestPoints (closure D) y := by
    rw [nearestPoints_eq_singleton_metricProj hcl_ne isClosed_closure hD.closure y]
    exact mem_singleton p
  have hp_dist_le : ∀ q ∈ closure D, dist y p ≤ dist y q := fun q hq ↦ by
    rw [(mem_nearestPoints_iff.mp hp_near).2]
    exact Metric.infDist_le_dist_of_mem hq
  have hp_fr : p ∈ frontier D :=
    metricProj_closure_mem_frontier_of_notMem hD hD_open hx_cl hy_not_cl
  have hx_le_p : dist y x ≤ dist y p := by
    rw [hyx, ← hinf_eq]
    exact Metric.infDist_le_dist_of_mem hp_fr
  have hp_eq_x : p = x := by
    have hnear_cl : nearestPoints (closure D) y = {p} :=
      nearestPoints_eq_singleton_metricProj hcl_ne isClosed_closure hD.closure y
    have hdist_eq : dist y x = Metric.infDist y (closure D) := by
      rw [← (mem_nearestPoints_iff.mp hp_near).2]
      exact le_antisymm hx_le_p (hp_dist_le x hx_cl)
    have hx_in : x ∈ nearestPoints (closure D) y := mem_nearestPoints_iff.mpr ⟨hx_cl, hdist_eq⟩
    rw [hnear_cl, mem_singleton_iff] at hx_in
    exact hx_in.symm
  -- Step 2: Both `⟪u, z - x⟫ ≥ 0` (from projection) and `≤ 0` (from normal cone) hold on `D`.
  have hinner_ge : ∀ z ∈ closure D, 0 ≤ ⟪u, z - x⟫ := fun z hz ↦ by
    have hproj :=
      (Optimization.eq_metricProj_iff hcl_ne isClosed_closure hD.closure).mp hp_eq_x.symm
    have hle0 : ⟪y - x, z - x⟫ ≤ 0 := hproj.2 z hz
    have hyx_eq : y - x = (-t) • u := by dsimp only [y]; module
    rw [hyx_eq, inner_smul_left, RCLike.conj_to_real] at hle0
    nlinarith
  have hinner_le : ∀ z ∈ closure D, ⟪u, z - x⟫ ≤ 0 := fun z hz ↦
    (Optimization.mem_normalCone_iff.mp hu2).2 z hz
  -- Step 3: Perturb an interior point `z₀ ∈ D` in direction `u` to contradict `‖u‖ = 1`.
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty] at hx_cl
    exact hx_cl
  obtain ⟨z₀, hz₀⟩ := hD_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open z₀ hz₀
  have hz₁ : z₀ + (r / 2) • u ∈ closure D := by
    refine subset_closure (hr_sub (Metric.mem_ball.mpr ?_))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
      hu1, mul_one]
    exact half_lt_self hr_pos
  have heq0 : ⟪u, z₀ - x⟫ = 0 :=
    le_antisymm (hinner_le z₀ (subset_closure hz₀)) (hinner_ge z₀ (subset_closure hz₀))
  have heq1 : ⟪u, (z₀ + (r / 2) • u) - x⟫ = 0 :=
    le_antisymm (hinner_le _ hz₁) (hinner_ge _ hz₁)
  have hsplit : (z₀ + (r / 2) • u) - x = (z₀ - x) + (r / 2) • u := by abel
  rw [hsplit, inner_add_right, heq0, zero_add, inner_smul_right, real_inner_self_eq_norm_sq,
    hu1] at heq1
  linarith

/-- For a convex open bounded set `D` in a complete real inner product space with `Dᶜ.Nonempty`,
`normalDistToCutLocus D x ≤ TauCeti.PDE.domainInradius D`. -/
theorem normalDistToCutLocus_le_domainInradius [CompleteSpace E] {D : Set E} (hD : Convex ℝ D)
    (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) (hDc : Dᶜ.Nonempty) (x : E) :
    normalDistToCutLocus D x ≤ TauCeti.PDE.domainInradius D := by
  by_cases hx : x ∈ regularBoundary D
  · rw [normalDistToCutLocus_of_mem_regularBoundary hx]
    refine Real.sSup_le (fun t ht ↦ ?_) (TauCeti.PDE.domainInradius_nonneg D)
    by_contra hlt
    push Not at hlt
    have ht0 : 0 < t := lt_of_le_of_lt (TauCeti.PDE.domainInradius_nonneg D) hlt
    obtain ⟨hu1, _⟩ := unitOuterNormal_spec hx
    set u : E := unitOuterNormal D x
    set y : E := x - t • u
    have hx_near : x ∈ nearestPoints (frontier D) y := by
      rw [ht.2]
      exact mem_singleton x
    by_cases hyD : y ∈ D
    · have hyx : dist y x = t := by
        have hsub : y - x = (-t) • u := by dsimp only [y]; module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonpos (by linarith), hu1, mul_one, neg_neg]
      have hinf_eq : Metric.infDist y (frontier D) = t := by
        rw [← (mem_nearestPoints_iff.mp hx_near).2, hyx]
      have hbd_le : Metric.boundaryDist D y ≤ TauCeti.PDE.domainInradius D :=
        TauCeti.PDE.boundaryDist_le_domainInradius hD_bdd hyD
      have hinf_le := infDist_frontier_le_boundaryDist hD_open hDc hyD
      linarith
    · exact not_nearestPoints_frontier_inward_of_notMem hD hD_open hx ht0 hyD hx_near
  · rw [normalDistToCutLocus_of_notMem_regularBoundary hx]
    exact TauCeti.PDE.domainInradius_nonneg D

end NormalDistances

section RayDistances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Ray distance from a point `x` to `closure (cutLocusSing D)` along the interior gradient
`_root_.gradient (Metric.boundaryDist D) x` (or along the inward unit normal
`-unitOuterNormal D x` at regular boundary points `x ∈ regularBoundary D`), vanishing on
`cutLocusSing D`. -/
def cutLocusRayDist (D : Set E) (x : E) : ℝ :=
  @dite _ (x ∈ cutLocusSing D) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun _ ↦ sInf {t : ℝ | 0 ≤ t ∧
      x + t • (@ite E (x ∈ regularBoundary D) (Classical.propDecidable _)
        (-unitOuterNormal D x) (_root_.gradient (Metric.boundaryDist D) x)) ∈
        closure (cutLocusSing D)})

/-- Definitional unfolding of `ConvexBoundary.cutLocusRayDist`. -/
theorem cutLocusRayDist_def (D : Set E) (x : E) :
    cutLocusRayDist D x =
      @dite _ (x ∈ cutLocusSing D) (Classical.propDecidable _) (fun _ ↦ 0)
        (fun _ ↦ sInf {t : ℝ | 0 ≤ t ∧
          x + t • (@ite E (x ∈ regularBoundary D) (Classical.propDecidable _)
            (-unitOuterNormal D x) (_root_.gradient (Metric.boundaryDist D) x)) ∈
            closure (cutLocusSing D)}) := by
  rw [cutLocusRayDist]

/-- On `cutLocusSing D`, `cutLocusRayDist D x = 0`. -/
@[simp, grind =]
theorem cutLocusRayDist_of_mem_cutLocusSing {D : Set E} {x : E} (hx : x ∈ cutLocusSing D) :
    cutLocusRayDist D x = 0 := by
  rw [cutLocusRayDist_def, dite_eq_left hx]

/-- Outside `cutLocusSing D`, `cutLocusRayDist D x` unfolds to the infimum hitting time of
`closure (cutLocusSing D)` along the inward gradient / boundary-normal ray. -/
theorem cutLocusRayDist_of_notMem_cutLocusSing {D : Set E} {x : E} (hx : x ∉ cutLocusSing D) :
    cutLocusRayDist D x =
      sInf {t : ℝ | 0 ≤ t ∧
        x + t • (@ite E (x ∈ regularBoundary D) (Classical.propDecidable _)
          (-unitOuterNormal D x) (_root_.gradient (Metric.boundaryDist D) x)) ∈
          closure (cutLocusSing D)} := by
  rw [cutLocusRayDist_def, dite_eq_right hx]

/-- At a regular boundary point `x ∈ regularBoundary D` outside `cutLocusSing D`,
`cutLocusRayDist D x` unfolds to the infimum hitting time of `closure (cutLocusSing D)` along the
inward normal ray `t ↦ x - t • unitOuterNormal D x`. -/
theorem cutLocusRayDist_of_mem_regularBoundary {D : Set E} {x : E}
    (hx_sing : x ∉ cutLocusSing D) (hx_reg : x ∈ regularBoundary D) :
    cutLocusRayDist D x =
      sInf {t : ℝ | 0 ≤ t ∧
        x + t • (-unitOuterNormal D x) ∈ closure (cutLocusSing D)} := by
  rw [cutLocusRayDist_of_notMem_cutLocusSing hx_sing]
  simp [hx_reg]

/-- Outside `cutLocusSing D ∪ regularBoundary D` (in particular on `D \ cutLocusSing D` when `D` is
open), `cutLocusRayDist D x` unfolds to the infimum hitting time along
`_root_.gradient (Metric.boundaryDist D) x`. -/
theorem cutLocusRayDist_of_notMem_regularBoundary {D : Set E} {x : E}
    (hx_sing : x ∉ cutLocusSing D) (hx_reg : x ∉ regularBoundary D) :
    cutLocusRayDist D x =
      sInf {t : ℝ | 0 ≤ t ∧
        x + t • _root_.gradient (Metric.boundaryDist D) x ∈ closure (cutLocusSing D)} := by
  rw [cutLocusRayDist_of_notMem_cutLocusSing hx_sing]
  simp [hx_reg]

/-- `cutLocusRayDist D x` is always nonnegative. -/
theorem cutLocusRayDist_nonneg (D : Set E) (x : E) : 0 ≤ cutLocusRayDist D x := by
  by_cases hx : x ∈ cutLocusSing D
  · rw [cutLocusRayDist_of_mem_cutLocusSing hx]
  · rw [cutLocusRayDist_of_notMem_cutLocusSing hx]
    exact Real.sInf_nonneg fun _ ht ↦ ht.1

/-- Total cut-locus distance `γ_D(x) = cutLocusRayDist D x + Metric.boundaryDist D x`. -/
def cutLocusTotalDist (D : Set E) (x : E) : ℝ :=
  cutLocusRayDist D x + Metric.boundaryDist D x

/-- Definitional unfolding of `ConvexBoundary.cutLocusTotalDist`. -/
theorem cutLocusTotalDist_def (D : Set E) (x : E) :
    cutLocusTotalDist D x = cutLocusRayDist D x + Metric.boundaryDist D x := by
  rw [cutLocusTotalDist]

/-- On `cutLocusSing D`, `cutLocusTotalDist D x = Metric.boundaryDist D x`. -/
@[simp, grind =]
theorem cutLocusTotalDist_of_mem_cutLocusSing {D : Set E} {x : E} (hx : x ∈ cutLocusSing D) :
    cutLocusTotalDist D x = Metric.boundaryDist D x := by
  simp [cutLocusTotalDist_def, hx]

/-- `Metric.boundaryDist D x ≤ cutLocusTotalDist D x` for every `x`. -/
theorem boundaryDist_le_cutLocusTotalDist (D : Set E) (x : E) :
    Metric.boundaryDist D x ≤ cutLocusTotalDist D x := by
  rw [cutLocusTotalDist_def]
  linarith [cutLocusRayDist_nonneg D x]

/-- `cutLocusTotalDist D x` is always nonnegative. -/
theorem cutLocusTotalDist_nonneg (D : Set E) (x : E) : 0 ≤ cutLocusTotalDist D x :=
  le_trans (Metric.boundaryDist_nonneg D x) (boundaryDist_le_cutLocusTotalDist D x)

end RayDistances

/-! ### Concrete Euclidean plane witnesses -/

section ConcreteWitnesses

private lemma mem_normalCone_closure_unitBall {x : EuclideanSpace ℝ (Fin 2)} (hx_norm : ‖x‖ = 1) :
    x ∈ Optimization.normalCone
      (closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) x := by
  have hcl : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) :=
    closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
  rw [Optimization.mem_normalCone_iff, hcl]
  refine ⟨by simp [hx_norm], fun y hy ↦ ?_⟩
  have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hx_norm, one_pow]
  have hle : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  nlinarith

/-- The cut-locus singular set of the planar unit disk `B = Metric.ball 0 1` is `{0}`. -/
theorem cutLocusSing_unitDisk_eq :
    cutLocusSing (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) = {0} := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  refine subset_antisymm (fun x hx ↦ ?_)
    (Set.singleton_subset_iff.mpr zero_mem_cutLocusSing_unitDisk)
  rw [mem_cutLocusSing_iff] at hx
  rcases hx with ⟨hxB, hnot⟩
  by_contra hx0
  rw [mem_singleton_iff] at hx0
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hxB
  have hinf : Metric.infDist x Bᶜ = 1 - ‖x‖ := by
    have hbd := Metric.boundaryDist_unitBall hx_lt
    rwa [Metric.boundaryDist_def] at hbd
  set z₀ : EuclideanSpace ℝ (Fin 2) := (1 / ‖x‖) • x
  apply hnot
  intro y₁ hy₁ y₂ hy₂
  have h_eq_z₀ : ∀ y ∈ nearestPoints Bᶜ x, y = z₀ := fun y hy ↦ by
    rw [mem_nearestPoints_iff, hinf] at hy
    rcases hy with ⟨hyBc, hyd⟩
    have hy1_le : 1 ≤ ‖y‖ := by simpa [B, mem_ball_zero_iff, not_lt] using hyBc
    have hxy_norm : ‖x - y‖ = 1 - ‖x‖ := by rwa [← dist_eq_norm]
    have hy_le1 : ‖y‖ ≤ 1 := by
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
        _ = 1 := by linarith
    have hy_norm : ‖y‖ = 1 := le_antisymm hy_le1 hy1_le
    have hsq : ‖x - y‖ ^ 2 = (1 - ‖x‖) ^ 2 := by rw [hxy_norm]
    rw [norm_sub_sq_real, hy_norm, one_pow] at hsq
    have hinner : ⟪x, y⟫ = ‖x‖ := by linarith
    have hyz_sq : ‖y - z₀‖ ^ 2 = 0 := by
      have hz₀_norm : ‖z₀‖ = 1 := by
        dsimp only [z₀]
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hx_pos.le),
          one_div_mul_cancel hx_pos.ne']
      have hyz_inner : ⟪y, z₀⟫ = 1 := by
        dsimp only [z₀]
        have hcomm : ⟪y, x⟫ = ⟪x, y⟫ := real_inner_comm x y
        rw [real_inner_smul_right, hcomm, hinner, one_div_mul_cancel hx_pos.ne']
      rw [norm_sub_sq_real, hy_norm, hz₀_norm, hyz_inner]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hyz_sq))
  rw [h_eq_z₀ y₁ hy₁, h_eq_z₀ y₂ hy₂]

/-- Every point of the boundary sphere `Metric.sphere 0 1` is a regular boundary point of the
planar unit disk `B = Metric.ball 0 1`. -/
theorem regularBoundary_unitDisk_eq :
    regularBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hfr : frontier B = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) :=
    frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
  have hcl : closure B = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) :=
    closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
  ext x
  rw [mem_regularBoundary_iff, hfr]
  constructor
  · exact And.left
  · intro hx
    have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    refine ⟨hx, x, ⟨hx_norm, mem_normalCone_closure_unitBall hx_norm⟩, fun u ⟨hu1, hu2⟩ ↦ ?_⟩
    have hu_cl : u ∈ closure B := by
      rw [hcl, Metric.mem_closedBall, dist_zero_right]
      exact hu1.le
    have hle0 : ⟪u, u - x⟫ ≤ 0 := (Optimization.mem_normalCone_iff.mp hu2).2 u hu_cl
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu1, one_pow] at hle0
    have hdiff_sq : ‖u - x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hu1, hx_norm]
      linarith
    have hsq0 : ‖u - x‖ ^ 2 = 0 := le_antisymm hdiff_sq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- At every boundary point `x ∈ Metric.sphere 0 1` of the planar unit disk `B`, the unit outer
normal equals `x`. -/
theorem unitOuterNormal_unitDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :
    unitOuterNormal (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) x = x := by
  have hx_reg : x ∈ regularBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) := by
    rw [regularBoundary_unitDisk_eq]; exact hx
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  exact (unitOuterNormal_unique hx_reg hx_norm (mem_normalCone_closure_unitBall hx_norm)).symm

/-- Positive witness on the open unit disk `B = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`:
`cutLocusPotential B x = 1` for every `x ∈ B`. -/
theorem cutLocusPotential_unitDisk_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :
    cutLocusPotential (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) x = 1 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hBc : Bᶜ.Nonempty := by
    refine ⟨WithLp.toLp 2 ![(2 : ℝ), 0], fun hmem ↦ ?_⟩
    rw [mem_ball_zero_iff] at hmem
    have hnorm : ‖WithLp.toLp 2 ![(2 : ℝ), 0]‖ = 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Real.norm_ofNat,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      rw [show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
    linarith
  have hx_cent : x ∈ centralSet B := by
    rw [centralSet_unitDisk_eq]
    exact hx
  rw [cutLocusPotential_eq_domainInradius_of_mem_centralSet isBounded_ball hBc hx_cent,
    TauCeti.PDE.domainInradius_unitBall]

/-- Positive witness on the open unit disk `B`: `cutLocusPotential B 0 = 1`. -/
theorem cutLocusPotential_unitDisk_zero :
    cutLocusPotential (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) 0 = 1 :=
  cutLocusPotential_unitDisk_eq (Metric.mem_ball_self zero_lt_one)

/-- Positive witness on the open unit disk `B`: `innerParallelExcess B 0 (1 / 2) = -(1 / 2)`. -/
theorem innerParallelExcess_unitDisk_zero_half :
    innerParallelExcess (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) 0 (1 / 2 : ℝ) =
      -(1 / 2 : ℝ) := by
  refine innerParallelExcess_eq_neg_of_lt_boundaryDist (Metric.mem_ball_self zero_lt_one) ?_
  rw [Metric.boundaryDist_unitBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (by simp)]
  norm_num

/-- Positive witness on the open unit disk `B`: `cutLocusRayDist B 0 = 0`,
since `0 ∈ cutLocusSing B`. -/
theorem cutLocusRayDist_unitDisk_zero :
    cutLocusRayDist (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) 0 = 0 :=
  cutLocusRayDist_of_mem_cutLocusSing zero_mem_cutLocusSing_unitDisk

/-- Positive witness on the boundary of the planar unit disk `B`: for every
`x ∈ Metric.sphere 0 1`, `cutLocusRayDist B x = 1`. -/
theorem cutLocusRayDist_unitDisk_frontier_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :
    cutLocusRayDist (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) x = 1 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hx_not_sing : x ∉ cutLocusSing B := by
    rw [cutLocusSing_unitDisk_eq, mem_singleton_iff]
    intro h0
    simp [h0] at hx_norm
  have hx_reg : x ∈ regularBoundary B := by
    rw [regularBoundary_unitDisk_eq]; exact hx
  rw [cutLocusRayDist_of_mem_regularBoundary hx_not_sing hx_reg, unitOuterNormal_unitDisk hx,
    cutLocusSing_unitDisk_eq, closure_singleton]
  have hset : {t : ℝ | 0 ≤ t ∧ x + t • (-x) ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2)))} =
      {(1 : ℝ)} := by
    ext t
    simp only [mem_ofPred_eq, mem_singleton_iff]
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm
    have heq : x + t • (-x) = (1 - t) • x := by module
    rw [heq, smul_eq_zero, or_iff_left hx_ne, sub_eq_zero]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨zero_le_one, rfl⟩
  rw [hset, csInf_singleton]

private lemma unitDisk_frontier_nearestPoints_inward_eq_Ico {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :
    {t : ℝ | 0 ≤ t ∧
      nearestPoints (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)))
        (x - t • x) = {x}} = Set.Ico (0 : ℝ) 1 := by
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hfr : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) :=
    frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
  ext t
  simp only [mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨ht0, hnear⟩
    refine ⟨ht0, ?_⟩
    by_contra hge
    rw [not_lt] at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have hnear0 :
          nearestPoints (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) 0 =
            {x} := by
        simpa using hnear
      have hx_in :
          x ∈ nearestPoints (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) 0 := by
        rw [hnear0]; exact Set.mem_singleton x
      have hinf :
          Metric.infDist (0 : EuclideanSpace ℝ (Fin 2))
            (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) = 1 := by
        rw [← (mem_nearestPoints_iff.mp hx_in).2, dist_zero_left, hx_norm]
      have hneg_in :
          -x ∈ nearestPoints (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) 0 := by
        rw [mem_nearestPoints_iff]
        exact ⟨by rw [hfr, Metric.mem_sphere, dist_zero_right, norm_neg, hx_norm],
          by rw [dist_zero_left, norm_neg, hx_norm, hinf]⟩
      rw [hnear0, mem_singleton_iff] at hneg_in
      have h2x : (2 : ℝ) • x = 0 := by
        calc (2 : ℝ) • x = x - (-x) := by module
          _ = 0 := by rw [hneg_in, sub_self]
      rcases smul_eq_zero.mp h2x with h2 | hx0
      · norm_num at h2
      · simp [hx0] at hx_norm
    · have hx_in :
          x ∈ nearestPoints (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)))
            (x - t • x) := by
        rw [hnear]; exact Set.mem_singleton x
      have hinf_eq :
          Metric.infDist (x - t • x)
            (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) = t := by
        rw [← (mem_nearestPoints_iff.mp hx_in).2, dist_eq_norm]
        have hsub : (x - t • x) - x = (-t) • x := by module
        rw [hsub, norm_smul, Real.norm_of_nonpos (by linarith), hx_norm, mul_one, neg_neg]
      have hneg_fr : -x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) := by
        rw [hfr, Metric.mem_sphere, dist_zero_right, norm_neg, hx_norm]
      have hle := Metric.infDist_le_dist_of_mem hneg_fr (x := x - t • x)
      rw [hinf_eq, dist_eq_norm] at hle
      have hadd : (x - t • x) - (-x) = (2 - t) • x := by module
      rw [hadd, norm_smul, Real.norm_eq_abs, hx_norm, mul_one] at hle
      have habs : |2 - t| < t := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  · rintro ⟨ht0, ht1⟩
    refine ⟨ht0, ?_⟩
    have hx_fr : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) := by
      rw [hfr]; exact hx
    have hyd_x : dist (x - t • x) x = t := by
      rw [dist_eq_norm]
      have hsub : (x - t • x) - x = (-t) • x := by module
      rw [hsub, norm_smul, Real.norm_of_nonpos (by linarith), hx_norm, mul_one, neg_neg]
    have hyd_le :
        ∀ w ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)),
          t ≤ dist (x - t • x) w := fun w hw ↦ by
      have hw_norm : ‖w‖ = 1 := by simpa [hfr, Metric.mem_sphere, dist_zero_right] using hw
      have hy_norm : ‖x - t • x‖ = 1 - t := by
        have hy_eq : x - t • x = (1 - t) • x := by module
        rw [hy_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), hx_norm, mul_one]
      rw [dist_eq_norm]
      have htri : ‖w‖ - ‖x - t • x‖ ≤ ‖w - (x - t • x)‖ := norm_sub_norm_le w (x - t • x)
      rw [norm_sub_rev w (x - t • x)] at htri
      linarith
    have hinf_eq :
        Metric.infDist (x - t • x)
          (frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) = t :=
      le_antisymm ((Metric.infDist_le_dist_of_mem hx_fr).trans_eq hyd_x)
        ((Metric.le_infDist ⟨x, hx_fr⟩).mpr hyd_le)
    ext w
    rw [mem_nearestPoints_iff, mem_singleton_iff, hinf_eq]
    constructor
    · rintro ⟨hw_fr, hdw⟩
      have hw_norm : ‖w‖ = 1 := by simpa [hfr, Metric.mem_sphere, dist_zero_right] using hw_fr
      have hy_eq : x - t • x = (1 - t) • x := by module
      have hsq : ‖(1 - t) • x - w‖ ^ 2 = t ^ 2 := by
        rw [← hy_eq, ← dist_eq_norm, hdw]
      have hy_norm : ‖(1 - t) • x‖ = 1 - t := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le), hx_norm, mul_one]
      rw [norm_sub_sq_real, hy_norm, hw_norm, one_pow, real_inner_smul_left] at hsq
      have h2mul : 2 * (1 - t) * (1 - ⟪x, w⟫) = 0 := by linarith
      have hinner : ⟪x, w⟫ = 1 := by
        rcases mul_eq_zero.mp h2mul with h0 | h0 <;> linarith
      have hwx_sq : ‖w - x‖ ^ 2 = 0 := by
        have hcomm : ⟪w, x⟫ = ⟪x, w⟫ := real_inner_comm x w
        rw [norm_sub_sq_real, hw_norm, hx_norm, hcomm, hinner]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hwx_sq))
    · rintro rfl
      exact ⟨hx_fr, hyd_x⟩

/-- Positive witness on the boundary of the planar unit disk `B`: for every
`x ∈ Metric.sphere 0 1`, `normalDistToCutLocus B x = 1`. -/
theorem normalDistToCutLocus_unitDisk_frontier_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :
    normalDistToCutLocus (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) x = 1 := by
  have hx_reg : x ∈ regularBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) := by
    rw [regularBoundary_unitDisk_eq]; exact hx
  rw [normalDistToCutLocus_of_mem_regularBoundary hx_reg, unitOuterNormal_unitDisk hx,
    unitDisk_frontier_nearestPoints_inward_eq_Ico hx]
  exact csSup_Ico zero_lt_one

/-- Coincidence on the boundary of the planar unit disk: `cutLocusTotalDist B x = 1` for every
`x ∈ Metric.sphere 0 1`. -/
theorem cutLocusTotalDist_unitDisk_frontier_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :
    cutLocusTotalDist (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) x = 1 := by
  have hx_not_mem : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
    have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp [hx_norm]
  rw [cutLocusTotalDist_def, cutLocusRayDist_unitDisk_frontier_eq_one hx,
    Metric.boundaryDist_eq_zero_of_notMem hx_not_mem, add_zero]

/-- Negative witness outside the closed unit disk `B`: for any point `x` with `‖x‖ = 3`,
`cutLocusPotential B x = 0`. -/
theorem cutLocusPotential_outside_unitDisk_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 3) :
    cutLocusPotential (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) x = 0 := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hemp :
      {δ : ℝ | 0 ≤ δ ∧ Metric.infEDist x (innerParallelSet B δ) ≤ ENNReal.ofReal δ} = ∅ := by
    refine eq_empty_of_forall_notMem fun δ hδ ↦ ?_
    rcases le_or_gt (1 : ℝ) δ with hge | hlt
    · have hR : TauCeti.PDE.domainInradius B ≤ δ := by
        simpa [B, TauCeti.PDE.domainInradius_unitBall] using hge
      have hBδ : innerParallelSet B δ = ∅ :=
        innerParallelSet_eq_empty_of_domainInradius_le isBounded_ball hR
      have hle := hδ.2
      rw [hBδ, Metric.infEDist_empty] at hle
      exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
    · have h2_le : ENNReal.ofReal 2 ≤ Metric.infEDist x (innerParallelSet B δ) := by
        rw [Metric.le_infEDist]
        intro y hy
        have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp (innerParallelSet_subset B δ hy)
        have hdist : (2 : ℝ) ≤ dist x y := by
          rw [dist_eq_norm]
          have hsub : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist
      have hof : ENNReal.ofReal 2 ≤ ENNReal.ofReal δ := h2_le.trans hδ.2
      have h2δ : (2 : ℝ) ≤ δ := (ENNReal.ofReal_le_ofReal_iff hδ.1).mp hof
      linarith
  rw [cutLocusPotential_def, hemp, Real.sSup_empty]

end ConcreteWitnesses

end ConvexBoundary

end
