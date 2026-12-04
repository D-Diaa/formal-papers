module

public import PaperLib.Geometry.ConvexBoundary.InnerParallelGeometry
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Ball Opening, High Ridge, Central Set, Cut Locus, and Boundary Regularity

This module develops inner ball-opening geometry, the high ridge and central set, the cut-locus
singular set, and regular vs. singular boundary points for subsets of real inner product spaces:

1. **Nearest-point sets and orthogonal projection onto inner parallel sets**:
   `ConvexBoundary.nearestPoints` and `ConvexBoundary.innerParallelProj`, proving that for nonempty
   closed convex sets `A`, `nearestPoints A x` is the singleton `{Optimization.metricProj A x}`.
2. **Ball opening**: `ConvexBoundary.ballOpening D r` (the union of open balls of radius `r`
   contained in `D`), its openness, subset and antitonicity properties, emptiness above
   `TauCeti.PDE.domainInradius D`, convexity for convex `D`, and the enlargement characterization
   `ballOpening D r = {y | Metric.infDist y (innerParallelSet D r) < r}` for convex open bounded
   domains.
3. **High ridge and central set**: `ConvexBoundary.highRidge D` (where `Metric.boundaryDist D x`
   attains `TauCeti.PDE.domainInradius D`) and `ConvexBoundary.centralSet D` (the ball opening at
   the inradius), establishing nonemptiness, closedness, convexity, and the tubular enlargement
   characterization `centralSet D = {y | Metric.infDist y (highRidge D) < domainInradius D}`.
4. **Cut locus and boundary regularity**: `ConvexBoundary.cutLocusSing D` (interior points with
   non-unique nearest complement points), `ConvexBoundary.regularBoundary D` (frontier points
   admitting a unique unit outward normal in `Optimization.normalCone (closure D) x`), and
   `ConvexBoundary.singularBoundary D`.
5. **Concrete Euclidean plane witnesses**: explicit evaluations on the unit disk in
   `EuclideanSpace ℝ (Fin 2)` and negative separation witnesses.

## Main declarations

- `ConvexBoundary.nearestPoints`, `ConvexBoundary.nearestPoints_def`,
  `ConvexBoundary.mem_nearestPoints_iff`, `ConvexBoundary.nearestPoints_subset`,
  `ConvexBoundary.nearestPoints_eq_singleton_metricProj`, `ConvexBoundary.innerParallelProj`,
  `ConvexBoundary.innerParallelProj_def`.
- `ConvexBoundary.ballOpening`, `ConvexBoundary.ballOpening_def`,
  `ConvexBoundary.mem_ballOpening_iff`, `ConvexBoundary.ballOpening_subset`,
  `ConvexBoundary.isOpen_ballOpening`, `ConvexBoundary.ballOpening_anti`,
  `ConvexBoundary.innerParallelSet_subset_ballOpening`,
  `ConvexBoundary.ballOpening_eq_empty_of_domainInradius_lt_of_compl`,
  `ConvexBoundary.ballOpening_eq_empty_of_domainInradius_lt`, `ConvexBoundary.convex_ballOpening`,
  `ConvexBoundary.ballOpening_eq_setOf_infDist_lt`.
- `ConvexBoundary.highRidge`, `ConvexBoundary.highRidge_def`, `ConvexBoundary.mem_highRidge_iff`,
  `ConvexBoundary.highRidge_subset`, `ConvexBoundary.centralSet`, `ConvexBoundary.centralSet_def`,
  `ConvexBoundary.centralSet_subset`, `ConvexBoundary.isOpen_centralSet`,
  `ConvexBoundary.convex_centralSet`, `ConvexBoundary.highRidge_nonempty`,
  `ConvexBoundary.isClosed_highRidge`, `ConvexBoundary.convex_highRidge`,
  `ConvexBoundary.centralSet_eq_setOf_infDist_highRidge`.
- `ConvexBoundary.cutLocusSing`, `ConvexBoundary.cutLocusSing_def`,
  `ConvexBoundary.mem_cutLocusSing_iff`, `ConvexBoundary.cutLocusSing_subset`,
  `ConvexBoundary.regularBoundary`, `ConvexBoundary.regularBoundary_def`,
  `ConvexBoundary.mem_regularBoundary_iff`, `ConvexBoundary.regularBoundary_subset_frontier`,
  `ConvexBoundary.singularBoundary`, `ConvexBoundary.singularBoundary_def`,
  `ConvexBoundary.mem_singularBoundary_iff`, `ConvexBoundary.singularBoundary_subset_frontier`,
  `ConvexBoundary.regularBoundary_union_singularBoundary`,
  `ConvexBoundary.disjoint_regularBoundary_singularBoundary`.
- `ConvexBoundary.highRidge_unitDisk_eq`, `ConvexBoundary.centralSet_unitDisk_eq`,
  `ConvexBoundary.ballOpening_unitDisk_half_eq`, `ConvexBoundary.zero_mem_cutLocusSing_unitDisk`,
  `ConvexBoundary.zero_notMem_regularBoundary_unitDisk`,
  `ConvexBoundary.two_notMem_ballOpening_unitDisk_half`.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ConvexBoundary

/-! ### Nearest-point sets and projection onto inner parallel sets -/

section NearestPoints

variable {X : Type*} [PseudoMetricSpace X]

/-- The set of nearest points to `x` in `A`: points `y ∈ A` attaining `dist x y = infDist x A`. -/
def nearestPoints (A : Set X) (x : X) : Set X :=
  {y ∈ A | dist x y = Metric.infDist x A}

/-- Definitional unfolding of `ConvexBoundary.nearestPoints`. -/
theorem nearestPoints_def (A : Set X) (x : X) :
    nearestPoints A x = {y ∈ A | dist x y = Metric.infDist x A} := by
  rw [nearestPoints]

/-- Membership characterization for `ConvexBoundary.nearestPoints`. -/
@[simp, grind =]
theorem mem_nearestPoints_iff {A : Set X} {x y : X} :
    y ∈ nearestPoints A x ↔ y ∈ A ∧ dist x y = Metric.infDist x A := by
  rw [nearestPoints_def]; rfl

/-- Every nearest point to `x` in `A` belongs to `A`. -/
theorem nearestPoints_subset (A : Set X) (x : X) : nearestPoints A x ⊆ A :=
  fun _ hy ↦ (mem_nearestPoints_iff.mp hy).1

end NearestPoints

section NearestPointsInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a nonempty closed convex subset `A` of a complete real inner product space `E`, the
nearest-point set `nearestPoints A x` is the singleton `{Optimization.metricProj A x}`. -/
theorem nearestPoints_eq_singleton_metricProj {A : Set E} (hne : A.Nonempty)
    (hclosed : IsClosed A) (hconv : Convex ℝ A) (x : E) :
    nearestPoints A x = {Optimization.metricProj A x} := by
  set p : E := Optimization.metricProj A x
  have hp_mem : p ∈ A := Optimization.metricProj_mem hne hclosed hconv x
  have hp_eq : Optimization.metricProj A x =
      GameTheory.hilbertProjection A hne hclosed.isComplete hconv x :=
    Optimization.metricProj_eq_hilbertProjection hne hclosed hconv x
  have hp_iInf : dist x p = ⨅ w : ↥A, dist x w.1 := by
    simpa [p, hp_eq, dist_eq_norm] using
      GameTheory.norm_sub_hilbertProjection_eq_iInf A hne hclosed.isComplete hconv x
  have hinfDist : Metric.infDist x A = dist x p := by
    rw [Metric.infDist_eq_iInf, hp_iInf]
  ext y
  rw [mem_nearestPoints_iff, mem_singleton_iff, hinfDist]
  constructor
  · rintro ⟨hy, hyd⟩
    have hnorm : ‖x - y‖ = ⨅ w : ↥A, ‖x - w.1‖ := by
      rw [← dist_eq_norm, hyd, hp_iInf]
      simp [dist_eq_norm]
    have hle := (norm_eq_iInf_iff_real_inner_le_zero hconv hy).mp hnorm
    exact (Optimization.eq_metricProj_iff hne hclosed hconv).mpr ⟨hy, hle⟩
  · rintro rfl
    exact ⟨hp_mem, rfl⟩

/-- Orthogonal metric projection onto the closure of the `δ`-inner parallel set
`innerParallelSet D δ`. -/
def innerParallelProj (D : Set E) (δ : ℝ) (x : E) : E :=
  Optimization.metricProj (closure (innerParallelSet D δ)) x

/-- Definitional unfolding of `ConvexBoundary.innerParallelProj`. -/
theorem innerParallelProj_def (D : Set E) (δ : ℝ) (x : E) :
    innerParallelProj D δ x = Optimization.metricProj (closure (innerParallelSet D δ)) x := by
  rw [innerParallelProj]

end NearestPointsInnerProduct

/-! ### Ball opening -/

section BallOpening

variable {X : Type*} [PseudoMetricSpace X]

/-- The `r`-ball opening of `D`: the union of all open balls `Metric.ball x r` contained in `D`. -/
def ballOpening (D : Set X) (r : ℝ) : Set X :=
  ⋃ (x : X) (_ : Metric.ball x r ⊆ D), Metric.ball x r

/-- Definitional unfolding of `ConvexBoundary.ballOpening`. -/
theorem ballOpening_def (D : Set X) (r : ℝ) :
    ballOpening D r = ⋃ (x : X) (_ : Metric.ball x r ⊆ D), Metric.ball x r := by
  rw [ballOpening]

/-- Membership characterization for `ConvexBoundary.ballOpening`. -/
@[simp, grind =]
theorem mem_ballOpening_iff {D : Set X} {r : ℝ} {y : X} :
    y ∈ ballOpening D r ↔ ∃ x : X, Metric.ball x r ⊆ D ∧ y ∈ Metric.ball x r := by
  rw [ballOpening_def]
  simp only [mem_iUnion, exists_prop]

/-- The `r`-ball opening of `D` is always contained in `D`. -/
theorem ballOpening_subset (D : Set X) (r : ℝ) : ballOpening D r ⊆ D := by
  intro y hy
  obtain ⟨_, hsub, hyb⟩ := mem_ballOpening_iff.mp hy
  exact hsub hyb

/-- The `r`-ball opening of any set `D` is open. -/
theorem isOpen_ballOpening (D : Set X) (r : ℝ) : IsOpen (ballOpening D r) := by
  rw [ballOpening_def]
  exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- If `x ∈ innerParallelSet D r` with `0 < r` and `Dᶜ.Nonempty`, then `x ∈ ballOpening D r`. -/
theorem innerParallelSet_subset_ballOpening {D : Set X} (hDc : Dᶜ.Nonempty) {r : ℝ} (hr : 0 < r) :
    innerParallelSet D r ⊆ ballOpening D r := by
  intro x hx
  have hcb := closedBall_subset_of_mem_innerParallelSet hDc hr.le hx
  exact mem_ballOpening_iff.mpr
    ⟨x, Metric.ball_subset_closedBall.trans hcb, Metric.mem_ball_self hr⟩

/-- If `D` is bounded with nonempty complement and `TauCeti.PDE.domainInradius D < r`, then
`ballOpening D r = ∅`. -/
theorem ballOpening_eq_empty_of_domainInradius_lt_of_compl {D : Set X} (hD : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) {r : ℝ} (hr : TauCeti.PDE.domainInradius D < r) :
    ballOpening D r = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy ↦ ?_
  obtain ⟨x, hsub, hyb⟩ := mem_ballOpening_iff.mp hy
  have hr_pos : 0 < r := pos_of_mem_ball hyb
  have hxD : x ∈ D := hsub (Metric.mem_ball_self hr_pos)
  have hle : r ≤ Metric.boundaryDist D x := by
    rw [Metric.boundaryDist_def, Metric.le_infDist hDc]
    intro z hz
    by_contra hlt
    exact hz (hsub (Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge hlt)))
  have hR_le : Metric.boundaryDist D x ≤ TauCeti.PDE.domainInradius D :=
    TauCeti.PDE.boundaryDist_le_domainInradius hD hxD
  linarith

end BallOpening

section BallOpeningNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `D` is bounded in a nontrivial real normed space and `TauCeti.PDE.domainInradius D < r`,
then `ballOpening D r = ∅`. -/
theorem ballOpening_eq_empty_of_domainInradius_lt [Nontrivial E] {D : Set E}
    (hD : Bornology.IsBounded D) {r : ℝ} (hr : TauCeti.PDE.domainInradius D < r) :
    ballOpening D r = ∅ := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hD
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hDc : Dᶜ.Nonempty := by
    refine ⟨((max R 0 + 1) / ‖v‖) • v, fun hx ↦ ?_⟩
    have hmem := mem_closedBall_zero_iff.mp (hR hx)
    have hnorm : ‖((max R 0 + 1) / ‖v‖) • v‖ = max R 0 + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    rw [hnorm] at hmem
    linarith [le_max_left R 0]
  exact ballOpening_eq_empty_of_domainInradius_lt_of_compl hD hDc hr

/-- Antitonicity of `ballOpening D r` with respect to positive radii `0 < r₁ ≤ r₂`. -/
theorem ballOpening_anti {D : Set E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) :
    ballOpening D r₂ ⊆ ballOpening D r₁ := by
  intro y hy
  obtain ⟨x, hsub, hyb⟩ := mem_ballOpening_iff.mp hy
  have hdyx : dist y x < r₂ := Metric.mem_ball.mp hyb
  rcases eq_or_lt_of_le h with rfl | hr12
  · exact mem_ballOpening_iff.mpr ⟨x, hsub, hyb⟩
  rcases le_or_gt (dist y x) (r₂ - r₁) with hle | hgt
  · have hc_sub : Metric.ball y r₁ ⊆ Metric.ball x r₂ := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ < r₁ + (r₂ - r₁) := by linarith
        _ = r₂ := by ring
    exact mem_ballOpening_iff.mpr ⟨y, hc_sub.trans hsub, Metric.mem_ball_self hr₁⟩
  · set d : ℝ := dist y x
    have hd_pos : 0 < d := by linarith
    set t : ℝ := (r₂ - r₁) / d
    have ht0 : 0 < t := div_pos (sub_pos.mpr hr12) hd_pos
    have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
    set c : E := (1 - t) • x + t • y
    refine mem_ballOpening_iff.mpr ⟨c, fun z hz ↦ hsub ?_, ?_⟩
    · rw [Metric.mem_ball] at hz ⊢
      have hcx : dist c x = t * d := by
        have hsub_cx : c - x = t • (y - x) := by
          simp only [c]
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [dist_eq_norm, hsub_cx, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
      have htd : t * d = r₂ - r₁ := div_mul_cancel₀ (r₂ - r₁) hd_pos.ne'
      calc dist z x ≤ dist z c + dist c x := dist_triangle z c x
        _ < r₁ + (r₂ - r₁) := by linarith
        _ = r₂ := by ring
    · rw [Metric.mem_ball]
      have hyc : dist y c = (1 - t) * d := by
        have hsub_yc : y - c = (1 - t) • (y - x) := by
          simp only [c]
          rw [sub_smul, one_smul, sub_smul, one_smul, smul_sub]
          abel
        rw [dist_eq_norm, hsub_yc, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
          ← dist_eq_norm]
      have h1td : (1 - t) * d = d - (r₂ - r₁) := by
        rw [sub_mul, one_mul, div_mul_cancel₀ (r₂ - r₁) hd_pos.ne']
      linarith

/-- Convexity of `ballOpening D r` whenever `D` is convex. -/
theorem convex_ballOpening {D : Set E} (hD : Convex ℝ D) (r : ℝ) :
    Convex ℝ (ballOpening D r) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  obtain ⟨x₁, hsub₁, hyb₁⟩ := mem_ballOpening_iff.mp hy₁
  obtain ⟨x₂, hsub₂, hyb₂⟩ := mem_ballOpening_iff.mp hy₂
  refine mem_ballOpening_iff.mpr ⟨a • x₁ + b • x₂, fun z hz ↦ ?_, ?_⟩
  · set w : E := z - (a • x₁ + b • x₂)
    have hw_lt : ‖w‖ < r := by simpa [w, Metric.mem_ball, dist_eq_norm] using hz
    have hxw₁ : x₁ + w ∈ Metric.ball x₁ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw_lt
    have hxw₂ : x₂ + w ∈ Metric.ball x₂ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw_lt
    have hz_eq : z = a • (x₁ + w) + b • (x₂ + w) := by
      rw [smul_add, smul_add]
      calc z = (a • x₁ + b • x₂) + w := by simp [w]
        _ = (a • x₁ + b • x₂) + (a + b) • w := by rw [hab, one_smul]
        _ = (a • x₁ + a • w) + (b • x₂ + b • w) := by rw [add_smul]; abel
    rw [hz_eq]
    exact hD (hsub₁ hxw₁) (hsub₂ hxw₂) ha hb hab
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (a • y₁ + b • y₂) - (a • x₁ + b • x₂) = a • (y₁ - x₁) + b • (y₂ - x₂) := by
      rw [smul_sub, smul_sub]
      abel
    have hyx₁ : ‖y₁ - x₁‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyb₁
    have hyx₂ : ‖y₂ - x₂‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hyb₂
    rw [hdiff]
    calc ‖a • (y₁ - x₁) + b • (y₂ - x₂)‖
        ≤ ‖a • (y₁ - x₁)‖ + ‖b • (y₂ - x₂)‖ := norm_add_le _ _
      _ = a * ‖y₁ - x₁‖ + b * ‖y₂ - x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1
          simpa using hyx₂
        · have ha_lt : a * ‖y₁ - x₁‖ < a * r := mul_lt_mul_of_pos_left hyx₁ ha_pos
          have hb_le : b * ‖y₂ - x₂‖ ≤ b * r := mul_le_mul_of_nonneg_left hyx₂.le hb
          linarith
      _ = r := by rw [← add_mul, hab, one_mul]

private lemma boundaryDist_convex_comb_ge {D : Set E} (hD : Convex ℝ D) (hDc : Dᶜ.Nonempty)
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
    have hux : x + (Metric.boundaryDist D x / Rw) • u ∈ D := by
      rcases eq_or_lt_of_le (Metric.boundaryDist_nonneg D x) with hbx0 | hbx_pos
      · simpa [← hbx0] using hxD
      · by_contra hnot
        have hle_w := Metric.boundaryDist_le_dist_of_notMem (x := x) hnot
        have hdist_ux : dist x (x + (Metric.boundaryDist D x / Rw) • u) =
            (Metric.boundaryDist D x / Rw) * ‖u‖ := by
          rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hbx_pos.le hRw_pos.le)]
        have hlt_ux : (Metric.boundaryDist D x / Rw) * ‖u‖ < Metric.boundaryDist D x := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hRw_pos]
          exact mul_lt_mul_of_pos_left hu_lt hbx_pos
        linarith
    have huz : z + (Metric.boundaryDist D z / Rw) • u ∈ D := by
      rcases eq_or_lt_of_le (Metric.boundaryDist_nonneg D z) with hbz0 | hbz_pos
      · simpa [← hbz0] using hzD
      · by_contra hnot
        have hle_w := Metric.boundaryDist_le_dist_of_notMem (x := z) hnot
        have hdist_uz : dist z (z + (Metric.boundaryDist D z / Rw) • u) =
            (Metric.boundaryDist D z / Rw) * ‖u‖ := by
          rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (div_nonneg hbz_pos.le hRw_pos.le)]
        have hlt_uz : (Metric.boundaryDist D z / Rw) * ‖u‖ < Metric.boundaryDist D z := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hRw_pos]
          exact mul_lt_mul_of_pos_left hu_lt hbz_pos
        linarith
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

/-- Enlargement characterization of the ball opening `ballOpening D r` for convex open sets `D`
with `Dᶜ.Nonempty` and `0 < r < TauCeti.PDE.domainInradius D`:
`ballOpening D r = {y | Metric.infDist y (innerParallelSet D r) < r}`. -/
theorem ballOpening_eq_setOf_infDist_lt {D : Set E} (hD : Convex ℝ D) (_hD_open : IsOpen D)
    (hDc : Dᶜ.Nonempty) {r : ℝ} (hr0 : 0 < r) (hrR : r < TauCeti.PDE.domainInradius D) :
    ballOpening D r = {y : E | Metric.infDist y (innerParallelSet D r) < r} := by
  have hD_ne : D.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, TauCeti.PDE.domainInradius_empty] at hrR
    linarith
  have hDr_ne : (innerParallelSet D r).Nonempty :=
    innerParallelSet_nonempty_of_lt_domainInradius hD_ne hrR
  ext y
  change y ∈ ballOpening D r ↔ Metric.infDist y (innerParallelSet D r) < r
  rw [Metric.infDist_lt_iff hDr_ne, mem_ballOpening_iff]
  constructor
  · rintro ⟨x, hsub, hyb⟩
    have hxD : x ∈ D := hsub (Metric.mem_ball_self hr0)
    have hr_le : r ≤ Metric.boundaryDist D x := by
      rw [Metric.boundaryDist_def, Metric.le_infDist hDc]
      intro w hw
      by_contra hlt
      exact hw (hsub (Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge hlt)))
    rcases eq_or_lt_of_le hr_le with hreq | hrlt
    · obtain ⟨z, hz⟩ := hDr_ne
      obtain ⟨hzD, hz_bd⟩ := mem_innerParallelSet.mp hz
      have hyx : dist y x < r := Metric.mem_ball.mp hyb
      have hxz_pos : 0 < dist x z + 1 := by linarith [dist_nonneg (x := x) (y := z)]
      set t : ℝ := min (1 / 2) ((r - dist y x) / (2 * (dist x z + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hyx) (by positivity))
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      set x' : E := (1 - t) • x + t • z
      have hx'D : x' ∈ D := hD hxD hzD (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hx'_bd : r < Metric.boundaryDist D x' := by
        have h_le := boundaryDist_convex_comb_ge hD hDc hxD hzD ht0.le ht1.le
        have hlt_strict : r < (1 - t) * Metric.boundaryDist D x + t * Metric.boundaryDist D z := by
          rw [← hreq]
          nlinarith
        exact hlt_strict.trans_le h_le
      refine ⟨x', mem_innerParallelSet.mpr ⟨hx'D, hx'_bd⟩, ?_⟩
      have hxx' : dist x x' = t * dist x z := by
        have hsub_xx' : x - x' = t • (x - z) := by
          simp only [x']
          rw [sub_smul, one_smul, smul_sub]
          abel
        rw [dist_eq_norm, hsub_xx', norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
      have htxz : t * dist x z < r - dist y x := by
        have htle : t ≤ (r - dist y x) / (2 * (dist x z + 1)) := min_le_right _ _
        calc t * dist x z ≤ ((r - dist y x) / (2 * (dist x z + 1))) * dist x z :=
              mul_le_mul_of_nonneg_right htle dist_nonneg
          _ < r - dist y x := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            have hdxz : dist x z < 2 * (dist x z + 1) := by linarith [dist_nonneg (x := x) (y := z)]
            nlinarith [sub_pos.mpr hyx]
      calc dist y x' ≤ dist y x + dist x x' := dist_triangle y x x'
        _ < r := by linarith
    · exact ⟨x, mem_innerParallelSet.mpr ⟨hxD, hrlt⟩, Metric.mem_ball.mp hyb⟩
  · rintro ⟨x, hx, hyx⟩
    have hcb := closedBall_subset_of_mem_innerParallelSet hDc hr0.le hx
    exact ⟨x, Metric.ball_subset_closedBall.trans hcb, Metric.mem_ball.mpr hyx⟩

end BallOpeningNormed

/-! ### High ridge and central set -/

section HighRidgeAndCentralSet

variable {X : Type*} [PseudoMetricSpace X]

/-- The high ridge of `D`: points `x ∈ D` where `Metric.boundaryDist D x` attains
`TauCeti.PDE.domainInradius D`. -/
def highRidge (D : Set X) : Set X :=
  {x ∈ D | Metric.boundaryDist D x = TauCeti.PDE.domainInradius D}

/-- Definitional unfolding of `ConvexBoundary.highRidge`. -/
theorem highRidge_def (D : Set X) :
    highRidge D = {x ∈ D | Metric.boundaryDist D x = TauCeti.PDE.domainInradius D} := by
  rw [highRidge]

/-- Membership characterization for `ConvexBoundary.highRidge`. -/
@[simp, grind =]
theorem mem_highRidge_iff {D : Set X} {x : X} :
    x ∈ highRidge D ↔ x ∈ D ∧ Metric.boundaryDist D x = TauCeti.PDE.domainInradius D := by
  rw [highRidge_def]; rfl

/-- The high ridge of `D` is contained in `D`. -/
theorem highRidge_subset (D : Set X) : highRidge D ⊆ D :=
  fun _ hx ↦ (mem_highRidge_iff.mp hx).1

/-- The central set of `D`: the union of all maximal inscribed open balls of radius
`TauCeti.PDE.domainInradius D` contained in `D`. -/
def centralSet (D : Set X) : Set X :=
  ballOpening D (TauCeti.PDE.domainInradius D)

/-- Definitional unfolding of `ConvexBoundary.centralSet`. -/
theorem centralSet_def (D : Set X) :
    centralSet D = ballOpening D (TauCeti.PDE.domainInradius D) := by
  rw [centralSet]

/-- The central set of `D` is contained in `D`. -/
theorem centralSet_subset (D : Set X) : centralSet D ⊆ D := by
  rw [centralSet_def]
  exact ballOpening_subset D _

/-- The central set of `D` is open. -/
theorem isOpen_centralSet (D : Set X) : IsOpen (centralSet D) := by
  rw [centralSet_def]
  exact isOpen_ballOpening D _

end HighRidgeAndCentralSet

section HighRidgeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity of `centralSet D` whenever `D` is convex. -/
theorem convex_centralSet {D : Set E} (hD : Convex ℝ D) : Convex ℝ (centralSet D) := by
  rw [centralSet_def]
  exact convex_ballOpening hD _

/-- For a nonempty bounded open set `D` in a proper nontrivial normed space, `highRidge D` is
nonempty. -/
theorem highRidge_nonempty [ProperSpace E] [Nontrivial E] {D : Set E} (hD_open : IsOpen D)
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D) : (highRidge D).Nonempty := by
  obtain ⟨x₀, hx₀, hmax⟩ := TauCeti.PDE.exists_boundaryDist_eq_domainInradius hD_open hD_ne hD_bdd
  exact ⟨x₀, mem_highRidge_iff.mpr ⟨hx₀, hmax⟩⟩

/-- For a bounded open set `D` in a nontrivial normed space, `highRidge D` is closed. -/
theorem isClosed_highRidge [Nontrivial E] {D : Set E} (hD_open : IsOpen D)
    (hD_bdd : Bornology.IsBounded D) : IsClosed (highRidge D) := by
  by_cases hD_ne : D.Nonempty
  · have hR_pos : 0 < TauCeti.PDE.domainInradius D :=
      TauCeti.PDE.domainInradius_pos hD_open hD_ne hD_bdd
    have heq : highRidge D =
        closure D ∩ {x : E | Metric.boundaryDist D x = TauCeti.PDE.domainInradius D} := by
      ext x
      change x ∈ highRidge D ↔
        x ∈ closure D ∧ Metric.boundaryDist D x = TauCeti.PDE.domainInradius D
      rw [mem_highRidge_iff]
      constructor
      · rintro ⟨hxD, hbd⟩
        exact ⟨subset_closure hxD, hbd⟩
      · rintro ⟨_, hbd⟩
        refine ⟨?_, hbd⟩
        by_contra hnot
        have hzero : Metric.boundaryDist D x = 0 := Metric.boundaryDist_eq_zero_of_notMem hnot
        linarith
    rw [heq]
    exact isClosed_closure.inter
      (isClosed_eq (Metric.continuous_boundaryDist D) continuous_const)
  · have hD_empty : D = ∅ := not_nonempty_iff_eq_empty.mp hD_ne
    have hr_empty : highRidge D = ∅ :=
      eq_empty_of_subset_empty ((highRidge_subset D).trans hD_empty.le)
    rw [hr_empty]
    exact isClosed_empty

/-- Convexity of `highRidge D` whenever `D` is convex and bounded. -/
theorem convex_highRidge {D : Set E} (hD : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) :
    Convex ℝ (highRidge D) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_highRidge_iff] at hx₁ hx₂ ⊢
  set R : ℝ := TauCeti.PDE.domainInradius D
  have hx_mem : a • x₁ + b • x₂ ∈ D := hD hx₁.1 hx₂.1 ha hb hab
  refine ⟨hx_mem, le_antisymm (TauCeti.PDE.boundaryDist_le_domainInradius hD_bdd hx_mem) ?_⟩
  by_cases hDc : Dᶜ.Nonempty
  · rw [Metric.boundaryDist_def, Metric.le_infDist hDc]
    intro w hw
    by_contra hlt
    push Not at hlt
    have hR_pos : 0 < R := by linarith [dist_nonneg (x := a • x₁ + b • x₂) (y := w)]
    set u : E := w - (a • x₁ + b • x₂)
    have hu_lt : ‖u‖ < R := by simpa [u, dist_comm, dist_eq_norm] using hlt
    have h1 : x₁ + u ∈ D := by
      by_contra hnot
      have hle := Metric.boundaryDist_le_dist_of_notMem (x := x₁) hnot
      have hdist : dist x₁ (x₁ + u) = ‖u‖ := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      linarith [hx₁.2]
    have h2 : x₂ + u ∈ D := by
      by_contra hnot
      have hle := Metric.boundaryDist_le_dist_of_notMem (x := x₂) hnot
      have hdist : dist x₂ (x₂ + u) = ‖u‖ := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
      linarith [hx₂.2]
    have hw_eq : w = a • (x₁ + u) + b • (x₂ + u) := by
      rw [smul_add, smul_add]
      calc w = (a • x₁ + b • x₂) + u := by simp [u]
        _ = (a • x₁ + b • x₂) + (a + b) • u := by rw [hab, one_smul]
        _ = (a • x₁ + a • u) + (b • x₂ + b • u) := by rw [add_smul]; abel
    exact hw (hw_eq ▸ hD h1 h2 ha hb hab)
  · have huniv : D = Set.univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hDc)
    have hR0 : TauCeti.PDE.domainInradius D = 0 := by
      rw [TauCeti.PDE.domainInradius_def]
      refine le_antisymm (Real.sSup_le (fun r hr ↦ ?_) le_rfl)
        (Real.sSup_nonneg fun r ⟨x, _, hx⟩ ↦ hx ▸ Metric.boundaryDist_nonneg D x)
      rcases hr with ⟨x, _, rfl⟩
      simp [huniv]
    change TauCeti.PDE.domainInradius D ≤ Metric.boundaryDist D (a • x₁ + b • x₂)
    rw [hR0]
    exact Metric.boundaryDist_nonneg D _

/-- Tubular enlargement characterization of the central set `centralSet D` for nonempty bounded
open sets `D` in a proper nontrivial normed space:
`centralSet D = {y | Metric.infDist y (highRidge D) < TauCeti.PDE.domainInradius D}`. -/
theorem centralSet_eq_setOf_infDist_highRidge [ProperSpace E] [Nontrivial E] {D : Set E}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hDc : Dᶜ.Nonempty) :
    centralSet D = {y : E | Metric.infDist y (highRidge D) < TauCeti.PDE.domainInradius D} := by
  have hr_ne : (highRidge D).Nonempty := highRidge_nonempty hD_open hD_ne hD_bdd
  have hR_pos : 0 < TauCeti.PDE.domainInradius D :=
    TauCeti.PDE.domainInradius_pos hD_open hD_ne hD_bdd
  ext y
  change y ∈ centralSet D ↔ Metric.infDist y (highRidge D) < TauCeti.PDE.domainInradius D
  rw [centralSet_def, mem_ballOpening_iff, Metric.infDist_lt_iff hr_ne]
  constructor
  · rintro ⟨x, hsub, hyb⟩
    have hxD : x ∈ D := hsub (Metric.mem_ball_self hR_pos)
    have hge : TauCeti.PDE.domainInradius D ≤ Metric.boundaryDist D x := by
      rw [Metric.boundaryDist_def, Metric.le_infDist hDc]
      intro w hw
      by_contra hlt
      exact hw (hsub (Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge hlt)))
    have heq : Metric.boundaryDist D x = TauCeti.PDE.domainInradius D :=
      le_antisymm (TauCeti.PDE.boundaryDist_le_domainInradius hD_bdd hxD) hge
    exact ⟨x, mem_highRidge_iff.mpr ⟨hxD, heq⟩, Metric.mem_ball.mp hyb⟩
  · rintro ⟨x, hx, hyx⟩
    rw [mem_highRidge_iff] at hx
    refine ⟨x, fun z hz ↦ ?_, Metric.mem_ball.mpr hyx⟩
    by_contra hnot
    have hle := Metric.boundaryDist_le_dist_of_notMem (x := x) hnot
    have hdzx : dist x z < TauCeti.PDE.domainInradius D := by
      simpa [dist_comm] using Metric.mem_ball.mp hz
    linarith [hx.2]

end HighRidgeNormed

/-! ### Cut-locus singular set and regular / singular boundary points -/

section CutLocus

variable {X : Type*} [PseudoMetricSpace X]

/-- The cut-locus singular set of `D`: interior points `x ∈ D` admitting at least two distinct
nearest points in `Dᶜ`. -/
def cutLocusSing (D : Set X) : Set X :=
  {x ∈ D | ¬ (nearestPoints Dᶜ x).Subsingleton}

/-- Definitional unfolding of `ConvexBoundary.cutLocusSing`. -/
theorem cutLocusSing_def (D : Set X) :
    cutLocusSing D = {x ∈ D | ¬ (nearestPoints Dᶜ x).Subsingleton} := by
  rw [cutLocusSing]

/-- Membership characterization for `ConvexBoundary.cutLocusSing`. -/
@[simp, grind =]
theorem mem_cutLocusSing_iff {D : Set X} {x : X} :
    x ∈ cutLocusSing D ↔ x ∈ D ∧ ¬ (nearestPoints Dᶜ x).Subsingleton := by
  rw [cutLocusSing_def]; rfl

/-- The cut-locus singular set of `D` is contained in `D`. -/
theorem cutLocusSing_subset (D : Set X) : cutLocusSing D ⊆ D :=
  fun _ hx ↦ (mem_cutLocusSing_iff.mp hx).1

end CutLocus

section BoundaryRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The regular boundary of `D`: points `x ∈ frontier D` admitting a unique unit outward normal
vector `u ∈ Optimization.normalCone (closure D) x`. -/
def regularBoundary (D : Set E) : Set E :=
  {x ∈ frontier D | ∃! u : E, ‖u‖ = 1 ∧ u ∈ Optimization.normalCone (closure D) x}

/-- Definitional unfolding of `ConvexBoundary.regularBoundary`. -/
theorem regularBoundary_def (D : Set E) :
    regularBoundary D =
      {x ∈ frontier D | ∃! u : E, ‖u‖ = 1 ∧ u ∈ Optimization.normalCone (closure D) x} := by
  rw [regularBoundary]

/-- Membership characterization for `ConvexBoundary.regularBoundary`. -/
@[simp, grind =]
theorem mem_regularBoundary_iff {D : Set E} {x : E} :
    x ∈ regularBoundary D ↔
      x ∈ frontier D ∧ ∃! u : E, ‖u‖ = 1 ∧ u ∈ Optimization.normalCone (closure D) x := by
  rw [regularBoundary_def]; rfl

/-- Every regular boundary point of `D` lies in `frontier D`. -/
theorem regularBoundary_subset_frontier (D : Set E) : regularBoundary D ⊆ frontier D :=
  fun _ hx ↦ (mem_regularBoundary_iff.mp hx).1

/-- The singular boundary of `D`: points of `frontier D` that do not belong to
`regularBoundary D`. -/
def singularBoundary (D : Set E) : Set E :=
  frontier D \ regularBoundary D

/-- Definitional unfolding of `ConvexBoundary.singularBoundary`. -/
theorem singularBoundary_def (D : Set E) :
    singularBoundary D = frontier D \ regularBoundary D := by
  rw [singularBoundary]

/-- Membership characterization for `ConvexBoundary.singularBoundary`. -/
@[simp, grind =]
theorem mem_singularBoundary_iff {D : Set E} {x : E} :
    x ∈ singularBoundary D ↔ x ∈ frontier D ∧ x ∉ regularBoundary D := by
  rw [singularBoundary_def]; rfl

/-- Every singular boundary point of `D` lies in `frontier D`. -/
theorem singularBoundary_subset_frontier (D : Set E) : singularBoundary D ⊆ frontier D :=
  Set.sdiff_subset

/-- The regular and singular boundary sets partition `frontier D`. -/
theorem regularBoundary_union_singularBoundary (D : Set E) :
    regularBoundary D ∪ singularBoundary D = frontier D :=
  Set.union_sdiff_cancel (regularBoundary_subset_frontier D)

/-- The regular and singular boundary sets of `D` are disjoint. -/
theorem disjoint_regularBoundary_singularBoundary (D : Set E) :
    Disjoint (regularBoundary D) (singularBoundary D) :=
  disjoint_sdiff_self_right

end BoundaryRegularity

/-! ### Concrete Euclidean plane witnesses -/

section ConcreteWitnesses

/-- Positive witness on the open unit disk `B = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`:
its high ridge is `{0}`. -/
theorem highRidge_unitDisk_eq :
    highRidge (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) = {0} := by
  ext x
  simp only [mem_highRidge_iff, mem_ball_zero_iff,
    TauCeti.PDE.domainInradius_unitBall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hbd⟩
    rw [Metric.boundaryDist_unitBall hx] at hbd
    exact norm_eq_zero.mp (by linarith)
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rw [Metric.boundaryDist_unitBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (by simp)]
    simp

/-- Positive witness on the open unit disk `B = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`:
its central set equals `B`. -/
theorem centralSet_unitDisk_eq :
    centralSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
  refine subset_antisymm (centralSet_subset _) fun y hy ↦ ?_
  rw [centralSet_def, TauCeti.PDE.domainInradius_unitBall]
  exact mem_ballOpening_iff.mpr ⟨0, Subset.rfl, hy⟩

/-- Positive witness on the open unit disk `B = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`:
its `(1 / 2)`-ball opening equals `B`. -/
theorem ballOpening_unitDisk_half_eq :
    ballOpening (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (1 / 2 : ℝ) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  refine subset_antisymm (ballOpening_subset B (1 / 2)) fun y hy ↦ ?_
  have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
  rcases eq_or_ne y 0 with rfl | hy0
  · refine mem_ballOpening_iff.mpr ⟨0, Metric.ball_subset_ball (by norm_num), ?_⟩
    exact Metric.mem_ball_self (by norm_num)
  · set c : EuclideanSpace ℝ (Fin 2) := ((1 / 2 : ℝ) / ‖y‖) • y
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hc_norm : ‖c‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy_pos.ne']
    refine mem_ballOpening_iff.mpr ⟨c, fun z hz ↦ ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have hzc : z = (z - c) + c := (sub_add_cancel z c).symm
      rw [hzc]
      calc ‖(z - c) + c‖ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ < 1 / 2 + 1 / 2 := by linarith
        _ = 1 := by norm_num
    · rw [Metric.mem_ball, dist_eq_norm]
      have hyc : y - c = (1 - (1 / 2 : ℝ) / ‖y‖) • y := by
        rw [sub_smul, one_smul]
      rw [hyc, norm_smul, Real.norm_eq_abs]
      have h1 : |1 - (1 / 2 : ℝ) / ‖y‖| * ‖y‖ = |‖y‖ - 1 / 2| := by
        calc |1 - (1 / 2 : ℝ) / ‖y‖| * ‖y‖
            = |1 - (1 / 2 : ℝ) / ‖y‖| * |‖y‖| := by rw [abs_of_pos hy_pos]
          _ = |(1 - (1 / 2 : ℝ) / ‖y‖) * ‖y‖| := (abs_mul _ _).symm
          _ = |‖y‖ - 1 / 2| := by
            congr 1
            field_simp [hy_pos.ne']
      rw [h1, abs_lt]
      constructor <;> linarith

/-- Positive witness on the open unit disk `B`: the origin `0` lies in `cutLocusSing B`, since
both `(1, 0)` and `(-1, 0)` are nearest points to `0` in `Bᶜ`. -/
theorem zero_mem_cutLocusSing_unitDisk :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      cutLocusSing (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) := by
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := Metric.mem_ball_self zero_lt_one
  refine mem_cutLocusSing_iff.mpr ⟨h0B, fun hsub ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u₁]
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [u₂]
  have hinf : Metric.infDist (0 : EuclideanSpace ℝ (Fin 2)) Bᶜ = 1 := by
    have hbd := Metric.boundaryDist_unitBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (by simp)
    rw [Metric.boundaryDist_def, norm_zero, sub_zero] at hbd
    exact hbd
  have hu₁_mem : u₁ ∈ nearestPoints Bᶜ (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine mem_nearestPoints_iff.mpr ⟨?_, ?_⟩
    · simp [B, hu₁_norm]
    · rw [dist_zero_left, hu₁_norm, hinf]
  have hu₂_mem : u₂ ∈ nearestPoints Bᶜ (0 : EuclideanSpace ℝ (Fin 2)) := by
    refine mem_nearestPoints_iff.mpr ⟨?_, ?_⟩
    · simp [B, hu₂_norm]
    · rw [dist_zero_left, hu₂_norm, hinf]
  have heq := hsub hu₁_mem hu₂_mem
  have h0_coord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  norm_num [u₁, u₂] at h0_coord

/-- Negative witness on the open unit disk `B`: the interior origin `0` is not in
`regularBoundary B`, since `0 ∉ frontier B`. -/
theorem zero_notMem_regularBoundary_unitDisk :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      regularBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) := by
  intro h
  have hfr : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) :=
    regularBoundary_subset_frontier _ h
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] at hfr
  simp at hfr

/-- Negative witness on the open unit disk `B`: the point `(2, 0)` outside `B` does not belong to
`ballOpening B (1 / 2)`. -/
theorem two_notMem_ballOpening_unitDisk_half :
    WithLp.toLp 2 ![(2 : ℝ), 0] ∉
      ballOpening (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (1 / 2 : ℝ) := by
  intro h
  have hmem := ballOpening_subset _ _ h
  rw [mem_ball_zero_iff] at hmem
  have hnorm : ‖WithLp.toLp 2 ![(2 : ℝ), 0]‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Real.norm_ofNat,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    rw [show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  linarith

end ConcreteWitnesses

end ConvexBoundary

end
