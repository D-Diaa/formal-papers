module

public import PaperLib.Analysis.MetricMeasure.AhlforsRegular
public import PaperLib.MeasureTheory.Geometric.WangWuDim
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import PaperLib.MeasureTheory.Covering.UltrametricVitali
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Ultrametric Product Geometry, Ahlfors Regularity, and Coordinate Counting

Product Ahlfors regularity, ball and rectangle partitions on finite products of compact
ultrametric spaces carrying $\delta_i$-Ahlfors regular Borel probability measures, coordinate
counting bounds for the weighted Wang--Wu exponent, and the $t = 0$ full-measure theorem for
shrinking-rectangle `limsup` sets.

## Main declarations

- Ultrametric ball and product geometry: `MeasureTheory.pi_nonempty_of_ediam_pos`,
  `MeasureTheory.ball_pi_eq_univ_pi`, `MeasureTheory.ediam_univ_pi_pos`,
  `MeasureTheory.ultrametric_ball_subset_of_nonempty_inter`,
  `MeasureTheory.ultrametric_ball_eq_of_nonempty_inter`,
  `MeasureTheory.ultrametric_closedBall_half_disjoint_of_ball_disjoint`,
  `MeasureTheory.mem_limsup_comap_atTop_of_forall_nat`
- Ultrametric partitions and product Ahlfors regularity: `MeasureTheory.piLowConst`,
  `MeasureTheory.piLowConst_def`, `MeasureTheory.piLowConst_pos`, `MeasureTheory.piUpConst`,
  `MeasureTheory.piUpConst_def`, `MeasureTheory.piUpConst_pos`, `MeasureTheory.piCoordConst`,
  `MeasureTheory.piCoordConst_def`, `MeasureTheory.piCoordConst_apply`,
  `MeasureTheory.one_le_piCoordConst`, `MeasureTheory.piCoordConst_prod_nonneg`,
  `MeasureTheory.ahlforsRegular_pi`, `MeasureTheory.pi_rect_measure_le`,
  `MeasureTheory.pi_rect_le_measure`, `MeasureTheory.pi_ball_measure_pos`,
  `MeasureTheory.exists_ultrametric_rect_partition`,
  `MeasureTheory.exists_ultrametric_subball_partition`
- Coordinate counting, ubiquitous selection, and $t = 0$ full measure:
  `MeasureTheory.frequently_ge_of_limsup_ge`,
  `MeasureTheory.ultrametricRectLimsup_ae_univ_of_t_zero`,
  `MeasureTheory.weightedWangWu_coord_count_bound`
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace MeasureTheory

section UltrametricProductGeometry

/-- Positive extended diameter of every factor implies every factor space is nonempty. -/
theorem pi_nonempty_of_ediam_pos {d : ℕ} {X : Fin d → Type u}
    [∀ i, MetricSpace (X i)] (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i))) :
    ∀ i, Nonempty (X i) := fun i ↦ by
  by_contra h
  have hemp : (Set.univ : Set (X i)) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  have h0 := hdiam i
  rw [hemp, Metric.ediam_empty] at h0
  exact lt_irrefl 0 h0

/-- In the sup metric on a finite product, an open ball of positive radius `r` is the product
of coordinate open balls of radius `r`. -/
theorem ball_pi_eq_univ_pi {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    (x : ∀ i, X i) {r : ℝ} (hr : 0 < r) :
    Metric.ball x r = Set.univ.pi fun i ↦ Metric.ball (x i) r := by
  ext y
  simp [Metric.mem_ball, dist_pi_lt_iff hr]

private lemma closedBall_pi_eq_univ_pi {d : ℕ} {X : Fin d → Type*} [∀ i, PseudoMetricSpace (X i)]
    (x : ∀ i, X i) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall x r = Set.univ.pi fun i ↦ Metric.closedBall (x i) r := by
  ext y
  simp [Metric.mem_closedBall, dist_pi_le_iff hr]

/-- For `1 ≤ d`, positive factor diameters force positive extended diameter on the product. -/
theorem ediam_univ_pi_pos {d : ℕ} (hd : 1 ≤ d) {X : Fin d → Type u}
    [∀ i, MetricSpace (X i)] (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i))) :
    0 < Metric.ediam (Set.univ : Set (∀ i, X i)) := by
  have hne := pi_nonempty_of_ediam_pos hdiam
  let i₀ : Fin d := ⟨0, hd⟩
  have hnot : ¬ Subsingleton (X i₀) := fun hsub ↦ by
    have h0 := hdiam i₀
    rw [Metric.ediam_subsingleton Set.subsingleton_univ] at h0
    exact lt_irrefl 0 h0
  rw [not_subsingleton_iff_nontrivial] at hnot
  obtain ⟨u₀, v₀, huv⟩ := exists_pair_ne (X i₀)
  classical
  let base : ∀ i, X i := fun i ↦ Classical.arbitrary (X i)
  let u : ∀ i, X i := Function.update base i₀ u₀
  let v : ∀ i, X i := Function.update base i₀ v₀
  have hne_uv : u ≠ v := fun heq ↦ huv (by simpa [u, v] using congrFun heq i₀)
  exact (edist_pos.mpr hne_uv).trans_le
    (Metric.edist_le_ediam_of_mem (Set.mem_univ u) (Set.mem_univ v))

/-- Ultrametric ball nesting: intersecting open balls with `r₁ ≤ r₂` satisfy
`Metric.ball z r₁ ⊆ Metric.ball y r₂`. -/
theorem ultrametric_ball_subset_of_nonempty_inter {Y : Type*} [PseudoMetricSpace Y]
    [IsUltrametricDist Y] {z y : Y} {r₁ r₂ : ℝ} (h_le : r₁ ≤ r₂)
    (hne : (Metric.ball z r₁ ∩ Metric.ball y r₂).Nonempty) :
    Metric.ball z r₁ ⊆ Metric.ball y r₂ := by
  obtain ⟨x, hxz, hxy⟩ := hne
  intro w hw
  rw [Metric.mem_ball] at hxz hxy hw ⊢
  have hwx : dist w x < r₁ :=
    (IsUltrametricDist.dist_triangle_max w z x).trans_lt (max_lt hw (by rwa [dist_comm]))
  exact (IsUltrametricDist.dist_triangle_max w x y).trans_lt (max_lt (hwx.trans_le h_le) hxy)

/-- Ultrametric equal-radius ball coincidence from nonempty intersection. -/
theorem ultrametric_ball_eq_of_nonempty_inter {Y : Type*} [PseudoMetricSpace Y]
    [IsUltrametricDist Y] {z₁ z₂ : Y} {r : ℝ}
    (hne : (Metric.ball z₁ r ∩ Metric.ball z₂ r).Nonempty) :
    Metric.ball z₁ r = Metric.ball z₂ r :=
  Set.Subset.antisymm (ultrametric_ball_subset_of_nonempty_inter le_rfl hne)
    (ultrametric_ball_subset_of_nonempty_inter le_rfl (Set.inter_comm _ _ ▸ hne))

/-- If two disjoint open ultrametric balls of radii `r₁, r₂ > 0` have half-radius closed balls
both meeting `Metric.ball y ρ`, then `r₁ < ρ`. -/
theorem ultrametric_closedBall_half_disjoint_of_ball_disjoint {Y : Type*}
    [PseudoMetricSpace Y] [IsUltrametricDist Y] {b₁ b₂ y : Y} {r₁ r₂ ρ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : Disjoint (Metric.ball b₁ r₁) (Metric.ball b₂ r₂))
    (hne₁ : (Metric.closedBall b₁ (r₁ / 2) ∩ Metric.ball y ρ).Nonempty)
    (hne₂ : (Metric.closedBall b₂ (r₂ / 2) ∩ Metric.ball y ρ).Nonempty) :
    r₁ < ρ := by
  by_contra hle; push Not at hle
  obtain ⟨x₁, hx₁b, hx₁y⟩ := hne₁
  obtain ⟨x₂, hx₂b, hx₂y⟩ := hne₂
  rw [Metric.mem_closedBall] at hx₁b hx₂b
  rw [Metric.mem_ball] at hx₁y hx₂y
  have hyb₁ : dist y b₁ < r₁ := (IsUltrametricDist.dist_triangle_max y x₁ b₁).trans_lt
    (max_lt (by rw [dist_comm]; exact hx₁y.trans_le hle) (hx₁b.trans_lt (half_lt_self hr₁)))
  have hx₂b₁ : dist x₂ b₁ < r₁ := (IsUltrametricDist.dist_triangle_max x₂ y b₁).trans_lt
    (max_lt (hx₂y.trans_le hle) hyb₁)
  have hx₂b₂ : x₂ ∈ Metric.ball b₂ r₂ := by
    rw [Metric.mem_ball]; exact hx₂b.trans_lt (half_lt_self hr₂)
  exact Set.disjoint_left.mp hdisj hx₂b₁ hx₂b₂

/-- Membership in `Filter.limsup S (Filter.comap β Filter.atTop)` from hitting `S α` at
arbitrarily large `β α ≥ n`. -/
theorem mem_limsup_comap_atTop_of_forall_nat {Y : Type*} {ι : Type v}
    {β : ι → ℝ} {S : ι → Set Y} {x : Y}
    (h : ∀ n : ℕ, ∃ α : ι, (n : ℝ) ≤ β α ∧ x ∈ S α) :
    x ∈ Filter.limsup S (Filter.comap β Filter.atTop) := by
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_comap]
  refine Filter.frequently_atTop.mpr fun M ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge M
  obtain ⟨α, hα, hxα⟩ := h n
  exact ⟨β α, hn.trans hα, α, rfl, hxα⟩

end UltrametricProductGeometry

section ProductAhlforsAndPartitions

/-- Product lower Ahlfors constant appearing in lower measure bounds for open product rectangles:
`∏ i, c₁(i) * 2^(-δ i)`. -/
noncomputable def piLowConst {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) : ℝ :=
  ∏ i : Fin d, (lowerAhlforsRegularConstant (δ i) (m i) : ℝ) * (2 : ℝ) ^ (-δ i)

/-- Definitional unfolding of `MeasureTheory.piLowConst`. -/
theorem piLowConst_def {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) :
    piLowConst m δ hreg =
      ∏ i : Fin d, (lowerAhlforsRegularConstant (δ i) (m i) : ℝ) * (2 : ℝ) ^ (-δ i) := by
  rw [piLowConst]

/-- Strict positivity of `MeasureTheory.piLowConst`. -/
theorem piLowConst_pos {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) : 0 < piLowConst m δ hreg := by
  rw [piLowConst_def]
  exact Finset.prod_pos fun i _ ↦ mul_pos (lowerAhlforsRegularConstant_pos (δ i) (m i))
    (Real.rpow_pos_of_pos zero_lt_two _)

/-- Product upper Ahlfors constant `∏ i, c₂(i)` for open product rectangles. -/
noncomputable def piUpConst {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) : ℝ :=
  ∏ i : Fin d, (upperAhlforsRegularConstant (δ i) (m i) : ℝ)

/-- Definitional unfolding of `MeasureTheory.piUpConst`. -/
theorem piUpConst_def {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) :
    piUpConst m δ hreg = ∏ i : Fin d, (upperAhlforsRegularConstant (δ i) (m i) : ℝ) := by
  rw [piUpConst]

/-- Strict positivity of `MeasureTheory.piUpConst`. -/
theorem piUpConst_pos {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) : 0 < piUpConst m δ hreg := by
  rw [piUpConst_def]
  exact Finset.prod_pos fun i _ ↦ upperAhlforsRegularConstant_pos (δ i) (m i)

/-- Coordinate Ahlfors ratio constant `max 1 (c₂(i) * 2^(δ i) / c₁(i))` used in coordinate
ball-hitting bounds. -/
noncomputable def piCoordConst {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) : Fin d → ℝ :=
  fun i ↦ max 1 ((upperAhlforsRegularConstant (δ i) (m i) : ℝ) * (2 : ℝ) ^ (δ i) /
    (lowerAhlforsRegularConstant (δ i) (m i) : ℝ))

/-- Definitional unfolding of `MeasureTheory.piCoordConst`. -/
theorem piCoordConst_def {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) :
    piCoordConst m δ hreg = fun i ↦ max 1 ((upperAhlforsRegularConstant (δ i) (m i) : ℝ) *
      (2 : ℝ) ^ (δ i) / (lowerAhlforsRegularConstant (δ i) (m i) : ℝ)) := by
  funext i; rw [piCoordConst]

/-- Pointwise evaluation of `MeasureTheory.piCoordConst`. -/
@[simp]
theorem piCoordConst_apply {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) (i : Fin d) :
    piCoordConst m δ hreg i = max 1 ((upperAhlforsRegularConstant (δ i) (m i) : ℝ) *
      (2 : ℝ) ^ (δ i) / (lowerAhlforsRegularConstant (δ i) (m i) : ℝ)) := by
  rw [piCoordConst_def]

/-- Lower bound `1 ≤ piCoordConst m δ hreg i` for every coordinate `i`. -/
theorem one_le_piCoordConst {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) (i : Fin d) :
    1 ≤ piCoordConst m δ hreg i := by
  rw [piCoordConst_apply]; exact le_max_left _ _

/-- Nonnegativity of the product `∏ i, piCoordConst m δ hreg i`. -/
theorem piCoordConst_prod_nonneg {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] (m : ∀ i, Measure (X i)) (δ : Fin d → ℝ)
    (hreg : ∀ i, IsAhlforsRegular (δ i) (m i)) :
    0 ≤ ∏ i : Fin d, piCoordConst m δ hreg i :=
  Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (one_le_piCoordConst m δ hreg i)

/-- Product Ahlfors `(∑ i, δ i)`-regularity of `Measure.pi m` on a finite product (`1 ≤ d`) of
compact Ahlfors `δ i`-regular probability spaces with positive factor diameters. -/
theorem ahlforsRegular_pi {d : ℕ} (hd : 1 ≤ d) {X : Fin d → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {m : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (m i)]
    {δ : Fin d → ℝ} (hδ : ∀ i, 0 < δ i) (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i))) :
    ∃ (C₁ C₂ : ℝ≥0), IsAhlforsRegularWith (∑ i : Fin d, δ i) C₁ C₂ (Measure.pi m) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hne := pi_nonempty_of_ediam_pos hdiam
  let c₂ : Fin d → ℝ≥0 := fun i ↦ upperAhlforsRegularConstant (δ i) (m i)
  let c₁ : Fin d → ℝ≥0 := fun i ↦ lowerAhlforsRegularConstant (δ i) (m i)
  have hed_ne_top : ∀ i, Metric.ediam (Set.univ : Set (X i)) ≠ ⊤ := fun i ↦
    Metric.isBounded_iff_ediam_ne_top.mp isCompact_univ.isBounded
  let f_diam : Fin d → ℝ := fun i ↦ (Metric.ediam (Set.univ : Set (X i))).toReal
  have hed_pos : ∀ i, 0 < f_diam i := fun i ↦ ENNReal.toReal_pos (hdiam i).ne' (hed_ne_top i)
  let D_max : ℝ≥0 := ⟨Finset.univ.sup' Finset.univ_nonempty f_diam,
    (hed_pos ⟨0, hd⟩).le.trans (Finset.le_sup' f_diam (Finset.mem_univ ⟨0, hd⟩))⟩
  have hD_pos : 0 < D_max := (hed_pos ⟨0, hd⟩).trans_le (Finset.le_sup' f_diam (Finset.mem_univ _))
  let C₁_i : Fin d → ℝ≥0 := fun i ↦ min (c₁ i) (D_max ^ (-δ i))
  let C₁ : ℝ≥0 := ∏ i : Fin d, C₁_i i
  let C₂ : ℝ≥0 := ∏ i : Fin d, c₂ i
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun i _ ↦
    lt_min (lowerAhlforsRegularConstant_pos (δ i) (m i)) (NNReal.rpow_pos hD_pos)
  have hC₂_pos : 0 < C₂ := Finset.prod_pos fun i _ ↦ upperAhlforsRegularConstant_pos (δ i) (m i)
  refine ⟨C₁, C₂, ⟨hC₁_pos, fun x r hr hdiam_r ↦ ?_⟩, ⟨hC₂_pos, fun x r hr ↦ ?_⟩⟩
  · have hr_le_D : r ≤ (D_max : ℝ) := by
      have hnot := not_le.mpr hdiam_r
      rw [Metric.ediam_le_iff] at hnot; push Not at hnot
      obtain ⟨y, -, z, -, hz⟩ := hnot
      have hdist_r : r < dist y z := by
        rw [dist_edist]; exact (ENNReal.ofReal_lt_iff_lt_toReal hr.le (edist_ne_top y z)).mp hz
      have hdist_D : dist y z ≤ (D_max : ℝ) := (dist_pi_le_iff D_max.coe_nonneg).mpr fun i ↦ by
        rw [dist_edist]
        exact (ENNReal.toReal_mono (hed_ne_top i)
          (Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _))).trans
          (Finset.le_sup' f_diam (Finset.mem_univ i))
      exact (hdist_r.trans_le hdist_D).le
    rw [closedBall_pi_eq_univ_pi x hr.le, Measure.pi_pi]
    have hcoord : ∀ i : Fin d,
        (C₁_i i : ℝ≥0∞) * ENNReal.ofReal r ^ (δ i) ≤ m i (Metric.closedBall (x i) r) := by
      intro i
      by_cases hri : ENNReal.ofReal r < Metric.ediam (Set.univ : Set (X i))
      · refine (mul_le_mul_left (ENNReal.coe_le_coe.mpr (min_le_left _ _)) _).trans ?_
        exact (isLowerAhlforsRegularWith_lowerAhlforsRegularConstant (δ i) (m i)).2 (x i) hr hri
      · have hsub : Set.univ ⊆ Metric.closedBall (x i) r := fun w _ ↦ by
          rw [Metric.mem_closedBall, dist_edist]
          exact ENNReal.toReal_le_of_le_ofReal hr.le
            ((Metric.edist_le_ediam_of_mem (Set.mem_univ w) (Set.mem_univ (x i))).trans
              (not_lt.mp hri))
        rw [Set.univ_subset_iff.mp hsub, measure_univ]
        have hrpow_le : ENNReal.ofReal r ^ (δ i) ≤ (D_max : ℝ≥0∞) ^ (δ i) := ENNReal.rpow_le_rpow
          (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hr_le_D) (hδ i).le
        calc ((C₁_i i : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ (δ i)
            ≤ ((D_max ^ (-δ i) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ (δ i) := by
              gcongr; exact min_le_right _ _
          _ ≤ (D_max : ℝ≥0∞) ^ (-δ i) * (D_max : ℝ≥0∞) ^ (δ i) := by
              rw [ENNReal.coe_rpow_of_ne_zero hD_pos.ne']; exact mul_le_mul_right hrpow_le _
          _ = 1 := by
              rw [← ENNReal.rpow_add (-δ i) (δ i)
                (ENNReal.coe_ne_zero.mpr hD_pos.ne') ENNReal.coe_ne_top,
                neg_add_cancel, ENNReal.rpow_zero]
    calc (C₁ : ℝ≥0∞) * ENNReal.ofReal r ^ (∑ i : Fin d, δ i)
        = (∏ i : Fin d, (C₁_i i : ℝ≥0∞)) * ∏ i : Fin d, ENNReal.ofReal r ^ (δ i) := by
          dsimp only [C₁]; push_cast; simp_rw [ENNReal.ofReal_rpow_of_pos hr]
          rw [Real.rpow_sum_of_pos hr,
            ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg hr.le _]
      _ = ∏ i : Fin d, ((C₁_i i : ℝ≥0∞) * ENNReal.ofReal r ^ (δ i)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ i : Fin d, m i (Metric.closedBall (x i) r) := Finset.prod_le_prod fun i _ ↦ hcoord i
  · rw [closedBall_pi_eq_univ_pi x hr.le, Measure.pi_pi]
    calc ∏ i : Fin d, m i (Metric.closedBall (x i) r)
        ≤ ∏ i : Fin d, ((c₂ i : ℝ≥0∞) * ENNReal.ofReal r ^ (δ i)) := Finset.prod_le_prod fun i _ ↦
          (isUpperAhlforsRegularWith_upperAhlforsRegularConstant (δ i) (m i)).2 (x i) hr
      _ = (C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ (∑ i : Fin d, δ i) := by
          rw [Finset.prod_mul_distrib]; dsimp only [C₂]; push_cast
          simp_rw [ENNReal.ofReal_rpow_of_pos hr]
          rw [Real.rpow_sum_of_pos hr,
            ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg hr.le _]

/-- Upper `Measure.pi` bound on open coordinate-ball rectangles in terms of `piUpConst`. -/
theorem pi_rect_measure_le {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {m : ∀ i, Measure (X i)} [∀ i, SigmaFinite (m i)]
    {δ : Fin d → ℝ} (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (z : ∀ i, X i) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    Measure.pi m (Set.univ.pi fun i ↦ Metric.ball (z i) (r i)) ≤
      ENNReal.ofReal (piUpConst m δ hreg * ∏ i : Fin d, (r i) ^ (δ i)) := by
  rw [piUpConst_def, Measure.pi_pi,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
      (upperAhlforsRegularConstant (δ i) (m i)).coe_nonneg),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (upperAhlforsRegularConstant (δ i) (m i)).coe_nonneg,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hr i).le _, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  simpa [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_pos (hr i)] using
    (isUpperAhlforsRegularWith_upperAhlforsRegularConstant (δ i) (m i)).measure_ball_le
      (z i) (hr i)

/-- Lower `Measure.pi` bound on open coordinate-ball rectangles (whose side radii lie below factor
extended diameters) in terms of `piLowConst`. -/
theorem pi_rect_le_measure {d : ℕ} {X : Fin d → Type u} [∀ i, MetricSpace (X i)]
    [∀ i, MeasurableSpace (X i)] {m : ∀ i, Measure (X i)} [∀ i, SigmaFinite (m i)]
    {δ : Fin d → ℝ} (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (z : ∀ i, X i) {r : Fin d → ℝ} (hr : ∀ i, 0 < r i)
    (hdiam : ∀ i, ENNReal.ofReal (r i) < Metric.ediam (Set.univ : Set (X i))) :
    ENNReal.ofReal (piLowConst m δ hreg * ∏ i : Fin d, (r i) ^ (δ i)) ≤
      Measure.pi m (Set.univ.pi fun i ↦ Metric.ball (z i) (r i)) := by
  have hc₁_nn : ∀ i, 0 ≤ (lowerAhlforsRegularConstant (δ i) (m i) : ℝ) * (2 : ℝ) ^ (-δ i) :=
    fun i ↦ mul_nonneg (lowerAhlforsRegularConstant (δ i) (m i)).coe_nonneg
      (Real.rpow_nonneg zero_le_two _)
  rw [piLowConst_def, Measure.pi_pi, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ hc₁_nn i),
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hc₁_nn i,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hr i).le _, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hr2_pos : 0 < r i / 2 := half_pos (hr i)
  have halg : (lowerAhlforsRegularConstant (δ i) (m i) : ℝ) * (2 : ℝ) ^ (-δ i) *
      (r i) ^ (δ i) = (lowerAhlforsRegularConstant (δ i) (m i) : ℝ) * (r i / 2) ^ (δ i) := by
    rw [Real.div_rpow (hr i).le zero_le_two, Real.rpow_neg zero_le_two, div_eq_mul_inv]; ring
  rw [← ENNReal.ofReal_mul (hc₁_nn i), halg,
    ENNReal.ofReal_mul (lowerAhlforsRegularConstant (δ i) (m i)).coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_rpow_of_pos hr2_pos]
  exact ((isLowerAhlforsRegularWith_lowerAhlforsRegularConstant (δ i) (m i)).2 (z i) hr2_pos
    ((ENNReal.ofReal_le_ofReal (half_le_self (hr i).le)).trans_lt (hdiam i))).trans
    (measure_mono (Metric.closedBall_subset_ball (half_lt_self (hr i))))

/-- Strict positivity of `Measure.pi m (Metric.ball x r)` on products (`1 ≤ d`) of compact
Ahlfors regular spaces with positive factor diameters. -/
theorem pi_ball_measure_pos {d : ℕ} (hd : 1 ≤ d) {X : Fin d → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {m : ∀ i, Measure (X i)} [∀ i, SigmaFinite (m i)]
    {δ : Fin d → ℝ} (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i)))
    (x : ∀ i, X i) {r : ℝ} (hr : 0 < r) :
    0 < Measure.pi m (Metric.ball x r) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let f_diam : Fin d → ℝ := fun i ↦ (Metric.ediam (Set.univ : Set (X i))).toReal
  have hed_ne_top : ∀ i, Metric.ediam (Set.univ : Set (X i)) ≠ ⊤ := fun i ↦
    Metric.isBounded_iff_ediam_ne_top.mp isCompact_univ.isBounded
  have hed_pos : ∀ i, 0 < f_diam i := fun i ↦ ENNReal.toReal_pos (hdiam i).ne' (hed_ne_top i)
  let r' : ℝ := min r ((Finset.univ.inf' Finset.univ_nonempty f_diam) / 2)
  have hr'_pos : 0 < r' := lt_min hr (half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    fun i _ ↦ hed_pos i))
  have hr'_diam : ∀ i, ENNReal.ofReal r' < Metric.ediam (Set.univ : Set (X i)) := fun i ↦ by
    have hle : r' ≤ f_diam i / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
        zero_le_two)
    have hlt : r' < f_diam i := hle.trans_lt (half_lt_self (hed_pos i))
    calc ENNReal.ofReal r' < ENNReal.ofReal (f_diam i) :=
          (ENNReal.ofReal_lt_ofReal_iff (hed_pos i)).mpr hlt
      _ = Metric.ediam (Set.univ : Set (X i)) := ENNReal.ofReal_toReal (hed_ne_top i)
  have hlow := pi_rect_le_measure hreg x (r := fun _ ↦ r') (fun _ ↦ hr'_pos) hr'_diam
  have hpos_const : 0 < piLowConst m δ hreg * ∏ i : Fin d, r' ^ (δ i) :=
    mul_pos (piLowConst_pos m δ hreg)
      (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos hr'_pos _)
  have hsub : Set.univ.pi (fun i ↦ Metric.ball (x i) r') ⊆ Metric.ball x r := by
    rw [ball_pi_eq_univ_pi x hr]
    exact Set.pi_mono fun i _ ↦ Metric.ball_subset_ball (min_le_left _ _)
  exact (ENNReal.ofReal_pos.mpr hpos_const).trans_le (hlow.trans (measure_mono hsub))

private lemma exists_ultrametric_ball_partition {Y : Type*} [MetricSpace Y] [IsUltrametricDist Y]
    [CompactSpace Y] {s : ℝ} (hs : 0 < s) :
    ∃ F : Finset Y, (F : Set Y).PairwiseDisjoint (fun z ↦ Metric.ball z s) ∧
      (⋃ z ∈ F, Metric.ball z s) = Set.univ := by
  obtain ⟨G, hG_cov⟩ := isCompact_univ.elim_finite_subcover (fun z : Y ↦ Metric.ball z s)
    (fun _ ↦ Metric.isOpen_ball) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self hs⟩)
  obtain ⟨F, -, hF_disj, hF_eq⟩ :=
    IsUltrametricDist.exists_subset_pairwiseDisjoint_biUnion_ball_eq G id (fun _ ↦ s)
  exact ⟨F, hF_disj, Set.eq_univ_iff_forall.mpr fun x ↦ hF_eq ▸ hG_cov (Set.mem_univ x)⟩

/-- Finite pairwise-disjoint open-rectangle partition of a finite product of compact ultrametric
spaces at any positive coordinate radii `r : Fin d → ℝ`. -/
theorem exists_ultrametric_rect_partition {d : ℕ} {X : Fin d → Type u}
    [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)] [∀ i, CompactSpace (X i)]
    {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ P : Finset (∀ i, X i),
      (P : Set (∀ i, X i)).PairwiseDisjoint
        (fun z ↦ Set.univ.pi fun i ↦ Metric.ball (z i) (r i)) ∧
      (⋃ z ∈ P, Set.univ.pi fun i ↦ Metric.ball (z i) (r i)) = Set.univ := by
  classical
  choose F hF_disj hF_cov using fun i ↦ exists_ultrametric_ball_partition (Y := X i) (hr i)
  refine ⟨Fintype.piFinset F, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h1 := (Fintype.mem_piFinset.mp hz₁) i
    have h2 := (Fintype.mem_piFinset.mp hz₂) i
    have hdisj := hF_disj i h1 h2 hi
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp hdisj (hx₁ i (Set.mem_univ i)) (hx₂ i (Set.mem_univ i))
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hex : ∀ i : Fin d, ∃ z_i, z_i ∈ F i ∧ x i ∈ Metric.ball z_i (r i) := fun i ↦ by
      have hx_in : x i ∈ (Set.univ : Set (X i)) := Set.mem_univ _
      rw [← hF_cov i] at hx_in
      obtain ⟨z_i, hz_i, hxz⟩ := Set.mem_iUnion₂.mp hx_in
      exact ⟨z_i, hz_i, hxz⟩
    choose z hzF hxz using hex
    exact Set.mem_iUnion₂.mpr ⟨z, Fintype.mem_piFinset.mpr hzF, fun i _ ↦ hxz i⟩

/-- Finite pairwise-disjoint subball partition of an open ultrametric ball `Metric.ball c r_B` at
any smaller positive radius `δ_B ≤ r_B`. -/
theorem exists_ultrametric_subball_partition {Y : Type*} [MetricSpace Y]
    [IsUltrametricDist Y] [CompactSpace Y] (c : Y) {r_B δ_B : ℝ}
    (hδ_B : 0 < δ_B) (hδ_le : δ_B ≤ r_B) :
    ∃ P : Finset Y,
      (∀ w ∈ P, w ∈ Metric.ball c r_B ∧ Metric.ball w δ_B ⊆ Metric.ball c r_B) ∧
      (P : Set Y).PairwiseDisjoint (fun w ↦ Metric.ball w δ_B) ∧
      (⋃ w ∈ P, Metric.ball w δ_B) = Metric.ball c r_B := by
  classical
  obtain ⟨U, hU_disj, hU_cov⟩ := exists_ultrametric_ball_partition (Y := Y) hδ_B
  let P : Finset Y := U.filter fun w ↦ w ∈ Metric.ball c r_B
  have hP_sub : (P : Set Y) ⊆ (U : Set Y) := fun w hw ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).1
  refine ⟨P, fun w hw ↦ ?_, hU_disj.subset hP_sub, ?_⟩
  · have hwc : w ∈ Metric.ball c r_B := (Finset.mem_filter.mp hw).2
    refine ⟨hwc, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball] at hx hwc ⊢
    exact (IsUltrametricDist.dist_triangle_max x w c).trans_lt (max_lt (hx.trans_le hδ_le) hwc)
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun w hw x hx ↦ ?_) fun x hx ↦ ?_
    · have hwc : w ∈ Metric.ball c r_B := (Finset.mem_filter.mp hw).2
      rw [Metric.mem_ball] at hx hwc ⊢
      exact (IsUltrametricDist.dist_triangle_max x w c).trans_lt (max_lt (hx.trans_le hδ_le) hwc)
    · have hxU : x ∈ (⋃ w ∈ U, Metric.ball w δ_B) := hU_cov ▸ Set.mem_univ x
      rcases Set.mem_iUnion₂.mp hxU with ⟨w, hwU, hxw⟩
      have hwc : w ∈ Metric.ball c r_B := by
        rw [Metric.mem_ball] at hxw hx ⊢
        rw [dist_comm] at hxw
        exact (IsUltrametricDist.dist_triangle_max w x c).trans_lt (max_lt (hxw.trans_le hδ_le) hx)
      exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hwU, hwc⟩, hxw⟩

end ProductAhlforsAndPartitions

section FullMeasureAndCounting

/-- Selection of a sufficiently late scale index `k ≥ N` achieving half of the ubiquitous
lower-density constant `c` on `Metric.ball x r`. -/
theorem frequently_ge_of_limsup_ge {d : ℕ} (hd : 1 ≤ d) {X : Fin d → Type u} {ι : Type v}
    [∀ i, MetricSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {m : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (m i)]
    {δ : Fin d → ℝ} (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i)))
    {R : ∀ i : Fin d, ι → Set (X i)} {a : Fin d → ℝ} {β : ι → ℝ} {l u : ℕ → ℝ} {ρ : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ (x : ∀ i, X i) {r : ℝ}, 0 < r →
      ENNReal.ofReal c * Measure.pi m (Metric.ball x r) ≤
        Filter.limsup (fun k : ℕ ↦ Measure.pi m (Metric.ball x r ∩
          ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
            Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (u k) ^ (a i))))
          Filter.atTop)
    (x : ∀ i, X i) {r : ℝ} (hr : 0 < r) (N : ℕ) :
    ∃ k ≥ N, ENNReal.ofReal (c / 2) * Measure.pi m (Metric.ball x r) ≤
      Measure.pi m (Metric.ball x r ∩
        ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
          Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (u k) ^ (a i))) := by
  let mProd : Measure (∀ i, X i) := Measure.pi m
  have hB_pos : 0 < mProd (Metric.ball x r) := pi_ball_measure_pos hd hreg hdiam x hr
  have hB_lt : mProd (Metric.ball x r) < ⊤ := (measure_mono (Set.subset_univ _)).trans_lt
    (by rw [measure_univ]; exact ENNReal.one_lt_top)
  have hlt : ENNReal.ofReal (c / 2) * mProd (Metric.ball x r) <
      ENNReal.ofReal c * mProd (Metric.ball x r) :=
    ENNReal.mul_lt_mul_left hB_pos.ne' hB_lt.ne
      ((ENNReal.ofReal_lt_ofReal_iff hc).mpr (half_lt_self hc))
  have hsup : ENNReal.ofReal (c / 2) * mProd (Metric.ball x r) <
      ⨆ (k : ℕ) (_ : N ≤ k), mProd (Metric.ball x r ∩
        ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
          Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (u k) ^ (a i))) := by
    have h1 := hlt.trans_le (hubiq x hr)
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at h1
    exact lt_of_lt_of_le h1 (iInf_le _ N)
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hsup
  obtain ⟨hkN, hk_lt⟩ := lt_iSup_iff.mp hk
  exact ⟨k, hkN, hk_lt.le⟩

/-- Full `Measure.pi m`-measure of the shrinking-rectangle `limsup` set when `t i = 0` for all
coordinates `i`, proved via ultrametric Lebesgue density on the complement. -/
theorem ultrametricRectLimsup_ae_univ_of_t_zero {d : ℕ} (hd : 1 ≤ d) {X : Fin d → Type u}
    {ι : Type v} [∀ i, MetricSpace (X i)] [∀ i, IsUltrametricDist (X i)]
    [∀ i, CompactSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {m : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (m i)]
    {δ a t : Fin d → ℝ} (hδ : ∀ i, 0 < δ i) (hreg : ∀ i, IsAhlforsRegular (δ i) (m i))
    (hdiam : ∀ i, 0 < Metric.ediam (Set.univ : Set (X i)))
    (ha : ∀ i, 0 < a i) (ht0 : ∀ i, t i = 0)
    {R : ∀ i : Fin d, ι → Set (X i)} {β : ι → ℝ} {l u : ℕ → ℝ} {ρ : ℝ → ℝ}
    (hl_pos : ∀ k : ℕ, 0 < l k) (hl_le : ∀ k, l k ≤ u k)
    (hl_tend : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hρ_pos : ∀ r, 0 < r → 0 < ρ r) (hρ_anti : AntitoneOn ρ (Set.Ioi 0))
    {c : ℝ} (hc : 0 < c)
    (hubiq : ∀ (x : ∀ i, X i) {r : ℝ}, 0 < r →
      ENNReal.ofReal c * Measure.pi m (Metric.ball x r) ≤
        Filter.limsup (fun k : ℕ ↦ Measure.pi m (Metric.ball x r ∩
          ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
            Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (u k) ^ (a i))))
          Filter.atTop) :
    Measure.pi m ((Filter.limsup (fun α : ι ↦ Set.univ.pi fun i ↦ ⋃ y ∈ R i α,
      Metric.ball y (ρ (β α) ^ (a i + t i))) (Filter.comap β Filter.atTop))ᶜ) = 0 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hne := pi_nonempty_of_ediam_pos hdiam
  let mProd : Measure (∀ i, X i) := Measure.pi m
  let S : ι → Set (∀ i, X i) := fun α ↦ Set.univ.pi fun i ↦ ⋃ y ∈ R i α,
    Metric.ball y (ρ (β α) ^ (a i + t i))
  let E : ℕ → Set (∀ i, X i) := fun n ↦ ⋃ α ∈ {α : ι | (n : ℝ) ≤ β α}, S α
  have hinter_sub : (⋂ n : ℕ, E n) ⊆ Filter.limsup S (Filter.comap β Filter.atTop) :=
    fun x hx ↦ mem_limsup_comap_atTop_of_forall_nat fun n ↦
      let ⟨α, hα, hxα⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx n); ⟨α, hα, hxα⟩
  refine measure_mono_null (Set.compl_subset_compl.mpr hinter_sub) ?_
  rw [Set.compl_iInter]; refine measure_iUnion_null fun n ↦ ?_
  let F : Set (∀ i, X i) := (E n)ᶜ
  by_contra hF_ne
  obtain ⟨C₁, C₂, hreg_pi⟩ := ahlforsRegular_pi hd hδ hreg hdiam
  have hdens : ∀ᵐ x ∂mProd.restrict F, Filter.Tendsto
      (fun r ↦ mProd (F ∩ Metric.closedBall x r) / mProd (Metric.closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := IsUltrametricDist.ae_restrict_tendsto_measure_inter_div mProd F
  have hex_x : ∃ x : ∀ i, X i, Filter.Tendsto
      (fun r ↦ mProd (F ∩ Metric.closedBall x r) / mProd (Metric.closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    by_contra hnone; push Not at hnone
    have h0 := hdens.mono fun x hx ↦ hnone x hx
    rw [ae_iff] at h0
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at h0
    exact hF_ne h0
  obtain ⟨x, hx_tend⟩ := hex_x
  let D : ℝ := ∑ i : Fin d, δ i
  let γ : ℝ := min (1 / 2) (c * (C₁ : ℝ) / (2 * (2 : ℝ) ^ D * (C₂ : ℝ)))
  have hγ_pos : 0 < γ := lt_min (by norm_num)
    (div_pos (mul_pos hc (NNReal.coe_pos.mpr hreg_pi.left_pos))
      (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos zero_lt_two D))
        (NNReal.coe_pos.mpr hreg_pi.right_pos)))
  have hγ_lt1 : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlt1 : ENNReal.ofReal (1 - γ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  have hev_diam : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal r < Metric.ediam (Set.univ : Set (∀ i, X i)) :=
    eventually_nhdsWithin_of_eventually_nhds (ENNReal.continuous_ofReal.tendsto 0
      (Iio_mem_nhds (by simpa using ediam_univ_pi_pos hd hdiam)))
  obtain ⟨r, hr_pos, hr_diam, hr_dens⟩ :=
    (eventually_mem_nhdsWithin.and (hev_diam.and (hx_tend.eventually (lt_mem_nhds hlt1)))).exists
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hl_tend.eventually_ge_atTop (n : ℝ))
  obtain ⟨k, hkN₀, hk_meas⟩ := frequently_ge_of_limsup_ge hd hreg hdiam hc hubiq x hr_pos N₀
  let U_k : Set (∀ i, X i) := ⋃ α ∈ {α : ι | l k ≤ β α ∧ β α ≤ u k},
    Set.univ.pi fun i ↦ ⋃ y ∈ R i α, Metric.ball y (ρ (u k) ^ (a i))
  have hUk_sub : U_k ⊆ E n := fun z hz ↦ by
    rcases Set.mem_iUnion₂.mp hz with ⟨α, ⟨hlα, hαu⟩, hzα⟩
    have hρ_le : ρ (u k) ≤ ρ (β α) :=
      hρ_anti ((hl_pos k).trans_le hlα) ((hl_pos k).trans_le (hlα.trans hαu)) hαu
    refine Set.mem_iUnion₂.mpr ⟨α, (hN₀ k hkN₀).trans hlα, fun i _ ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hzα i (Set.mem_univ i)) with ⟨y, hy, hzy⟩
    refine Set.mem_iUnion₂.mpr ⟨y, hy, Metric.ball_subset_ball ?_ hzy⟩
    rw [ht0 i, add_zero]
    exact Real.rpow_le_rpow (hρ_pos (u k) ((hl_pos k).trans_le (hl_le k))).le hρ_le (ha i).le
  have hdisj_FU : Disjoint (F ∩ Metric.closedBall x r) (Metric.ball x r ∩ U_k) :=
    Set.disjoint_left.mpr fun z ⟨hzF, _⟩ ⟨_, hzU⟩ ↦ hzF (hUk_sub hzU)
  have hmU_meas : MeasurableSet (Metric.ball x r ∩ U_k) := Metric.isOpen_ball.measurableSet.inter
    (isOpen_biUnion fun α _ ↦ isOpen_set_pi Set.finite_univ fun i _ ↦
      isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
  have hcb_pos : 0 < mProd (Metric.closedBall x r) :=
    lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hreg_pi.left_pos.ne')
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr_pos) ENNReal.ofReal_ne_top).ne')
      (hreg_pi.le_measure_closedBall x hr_pos hr_diam)
  have hcb_ne_top : mProd (Metric.closedBall x r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (by rw [← measure_univ (μ := mProd)]; exact measure_mono (Set.subset_univ _))
  have hF_gt : ENNReal.ofReal (1 - γ) * mProd (Metric.closedBall x r) <
      mProd (F ∩ Metric.closedBall x r) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hcb_pos.ne') (Or.inl hcb_ne_top)).mp hr_dens
  have hball_ge : ENNReal.ofReal ((C₁ : ℝ) / ((2 : ℝ) ^ D * (C₂ : ℝ))) *
      mProd (Metric.closedBall x r) ≤ mProd (Metric.ball x r) := by
    have h1 := (hreg_pi.le_measure_closedBall x (half_pos hr_pos)
      ((ENNReal.ofReal_le_ofReal (half_le_self hr_pos.le)).trans_lt hr_diam)).trans
      (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr_pos)))
    have h2 := hreg_pi.measure_closedBall_le x hr_pos
    have h3 : ENNReal.ofReal ((C₁ : ℝ) / ((2 : ℝ) ^ D * (C₂ : ℝ))) *
        ((C₂ : ℝ≥0∞) * ENNReal.ofReal r ^ D) = (C₁ : ℝ≥0∞) * ENNReal.ofReal (r / 2) ^ D := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_rpow_of_pos (half_pos hr_pos),
        ← ENNReal.ofReal_mul C₂.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul C₁.coe_nonneg]
      congr 1; rw [Real.div_rpow hr_pos.le zero_le_two]
      have h2D : (2 : ℝ) ^ D ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two D).ne'
      have hC₂ : (C₂ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hreg_pi.right_pos).ne'
      field_simp
    exact (mul_le_mul_right h2 _).trans (h3.le.trans h1)
  have hU_ge : ENNReal.ofReal γ * mProd (Metric.closedBall x r) ≤
      mProd (Metric.ball x r ∩ U_k) := by
    have hγ_le : γ ≤ (c / 2) * ((C₁ : ℝ) / ((2 : ℝ) ^ D * (C₂ : ℝ))) := by
      rw [show (c / 2) * ((C₁ : ℝ) / ((2 : ℝ) ^ D * (C₂ : ℝ))) =
        c * (C₁ : ℝ) / (2 * (2 : ℝ) ^ D * (C₂ : ℝ)) by ring]; exact min_le_right _ _
    calc ENNReal.ofReal γ * mProd (Metric.closedBall x r)
        ≤ ENNReal.ofReal (c / 2) * (ENNReal.ofReal ((C₁ : ℝ) / ((2 : ℝ) ^ D * (C₂ : ℝ))) *
            mProd (Metric.closedBall x r)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]; gcongr
      _ ≤ ENNReal.ofReal (c / 2) * mProd (Metric.ball x r) := by gcongr
      _ ≤ mProd (Metric.ball x r ∩ U_k) := hk_meas
  have hsum_lt : mProd (Metric.closedBall x r) < mProd (Metric.closedBall x r) := by
    calc mProd (Metric.closedBall x r)
        = ENNReal.ofReal (1 - γ) * mProd (Metric.closedBall x r) +
            ENNReal.ofReal γ * mProd (Metric.closedBall x r) := by
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hγ_pos.le, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
      _ < mProd (F ∩ Metric.closedBall x r) + mProd (Metric.ball x r ∩ U_k) :=
          ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcb_ne_top)
            hF_gt hU_ge
      _ = mProd ((F ∩ Metric.closedBall x r) ∪ (Metric.ball x r ∩ U_k)) :=
          (measure_union hdisj_FU hmU_meas).symm
      _ ≤ mProd (Metric.closedBall x r) := measure_mono (Set.union_subset Set.inter_subset_right
          (Set.inter_subset_left.trans Metric.ball_subset_closedBall))
  exact lt_irrefl _ hsum_lt

/-- Coordinate-wise product counting bound at test scale `ρ ∈ (0, 1)` and base scale `r_k ∈ (0, 1)`,
bounded above via `weightedWangWuDim_le_candidate` at `A_ρ = log ρ / log r_k`. -/
theorem weightedWangWu_coord_count_bound {d : ℕ} {δ a t : Fin d → ℝ}
    (hδ : ∀ i, 0 < δ i) (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {s : ℝ} (hs : s ≤ weightedWangWuDim δ a t)
    {r_k ρ : ℝ} (hrk_pos : 0 < r_k) (hrk_lt1 : r_k < 1) (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    {n_hit g_frac C_coord : Fin d → ℝ} (hC : ∀ i, 1 ≤ C_coord i)
    (hn_nn : ∀ i, 0 ≤ n_hit i) (hg_nn : ∀ i, 0 ≤ g_frac i) (hg_le : ∀ i, g_frac i ≤ 1)
    (hn_bd : ∀ i, (ρ < r_k ^ (a i) → n_hit i ≤ 1) ∧
      (r_k ^ (a i) ≤ ρ → n_hit i ≤ C_coord i * (ρ / r_k ^ (a i)) ^ (δ i)))
    (hg_bd : ∀ i, ρ ≤ r_k ^ (a i + t i) →
      g_frac i ≤ C_coord i * (ρ / r_k ^ (a i + t i)) ^ (δ i)) :
    (∏ i : Fin d, n_hit i) * (∏ i : Fin d, r_k ^ (a i * δ i)) * (∏ i : Fin d, g_frac i) ≤
      (∏ i : Fin d, C_coord i) * ρ ^ s := by
  have hlog_rk_neg : Real.log r_k < 0 := Real.log_neg hrk_pos hrk_lt1
  let A_ρ : ℝ := Real.log ρ / Real.log r_k
  have hA_pos : 0 < A_ρ := div_pos_of_neg_of_neg (Real.log_neg hρ_pos hρ_lt1) hlog_rk_neg
  have hrk_A : r_k ^ A_ρ = ρ := by
    rw [Real.rpow_def_of_pos hrk_pos, mul_div_cancel₀ _ hlog_rk_neg.ne, Real.exp_log hρ_pos]
  let K₁ : Finset (Fin d) := Finset.univ.filter fun i ↦ A_ρ ≤ a i
  let K₂ : Finset (Fin d) := (Finset.univ.filter fun i ↦ a i + t i ≤ A_ρ) \ K₁
  let K₃ : Finset (Fin d) := Finset.univ \ (K₁ ∪ K₂)
  have hK₁_iff : ∀ i, i ∈ K₁ ↔ r_k ^ (a i) ≤ ρ := fun i ↦ by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i), ← hrk_A]
    exact ⟨fun h ↦ Real.rpow_le_rpow_of_exponent_ge hrk_pos hrk_lt1.le h,
      fun h ↦ not_lt.mp fun hlt ↦ (Real.rpow_lt_rpow_of_exponent_gt hrk_pos hrk_lt1 hlt).not_ge h⟩
  have hterm : ∀ i : Fin d, n_hit i * r_k ^ (a i * δ i) * g_frac i ≤
      C_coord i * if i ∈ K₁ then ρ ^ (δ i) else if i ∈ K₂ then ρ ^ (δ i) * r_k ^ (-t i * δ i)
        else r_k ^ (a i * δ i) := fun i ↦ by
    have hrk_a_eq : r_k ^ (a i * δ i) = (r_k ^ (a i)) ^ (δ i) := Real.rpow_mul hrk_pos.le _ _
    by_cases h1 : i ∈ K₁
    · simp only [h1, ↓reduceIte]
      calc n_hit i * r_k ^ (a i * δ i) * g_frac i
          ≤ n_hit i * r_k ^ (a i * δ i) * 1 :=
            mul_le_mul_of_nonneg_left (hg_le i)
              (mul_nonneg (hn_nn i) (Real.rpow_nonneg hrk_pos.le _))
        _ ≤ (C_coord i * (ρ / r_k ^ (a i)) ^ (δ i)) * (r_k ^ (a i)) ^ (δ i) := by
            rw [mul_one, hrk_a_eq]
            exact mul_le_mul_of_nonneg_right ((hn_bd i).2 ((hK₁_iff i).mp h1))
              (Real.rpow_nonneg (Real.rpow_nonneg hrk_pos.le _) _)
        _ = C_coord i * ρ ^ (δ i) := by
            rw [Real.div_rpow hρ_pos.le (Real.rpow_pos_of_pos hrk_pos _).le, mul_assoc,
              div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hrk_pos _) _).ne']
    · have hlt_a : ρ < r_k ^ (a i) := not_le.mp ((hK₁_iff i).not.mp h1)
      have hn1 : n_hit i ≤ 1 := (hn_bd i).1 hlt_a
      by_cases h2 : i ∈ K₂
      · simp only [h1, ↓reduceIte, h2]
        have hle_at : ρ ≤ r_k ^ (a i + t i) := by
          rw [← hrk_A]
          exact Real.rpow_le_rpow_of_exponent_ge hrk_pos hrk_lt1.le
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
        calc n_hit i * r_k ^ (a i * δ i) * g_frac i
            ≤ 1 * r_k ^ (a i * δ i) * (C_coord i * (ρ / r_k ^ (a i + t i)) ^ (δ i)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hn1 (Real.rpow_nonneg hrk_pos.le _))
                (hg_bd i hle_at) (hg_nn i) (by positivity)
          _ = C_coord i * (ρ ^ (δ i) * r_k ^ (-t i * δ i)) := by
              rw [one_mul, Real.div_rpow hρ_pos.le (Real.rpow_pos_of_pos hrk_pos _).le,
                ← Real.rpow_mul hrk_pos.le, show (a i + t i) * δ i = a i * δ i + t i * δ i by ring,
                Real.rpow_add hrk_pos, show -t i * δ i = -(t i * δ i) by ring,
                Real.rpow_neg hrk_pos.le]
              have hne : r_k ^ (a i * δ i) ≠ 0 := (Real.rpow_pos_of_pos hrk_pos _).ne'
              field_simp
      · simp only [h1, ↓reduceIte, h2]
        calc n_hit i * r_k ^ (a i * δ i) * g_frac i
            ≤ 1 * r_k ^ (a i * δ i) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hn1 (Real.rpow_nonneg hrk_pos.le _))
                (hg_le i) (hg_nn i) (by positivity)
          _ ≤ C_coord i * r_k ^ (a i * δ i) := by
              rw [one_mul, mul_one]
              exact le_mul_of_one_le_left (Real.rpow_nonneg hrk_pos.le _) (hC i)
  have hprod_lhs : (∏ i : Fin d, n_hit i) * (∏ i : Fin d, r_k ^ (a i * δ i)) *
      (∏ i : Fin d, g_frac i) = ∏ i : Fin d, (n_hit i * r_k ^ (a i * δ i) * g_frac i) := by
    simp_rw [← Finset.prod_mul_distrib]
  have hdisj12 : Disjoint K₁ K₂ :=
    Finset.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_sdiff.mp hi2).2 hi1
  have hprod_rhs : (∏ i : Fin d, C_coord i *
        if i ∈ K₁ then ρ ^ (δ i) else if i ∈ K₂ then ρ ^ (δ i) * r_k ^ (-t i * δ i)
          else r_k ^ (a i * δ i)) =
      (∏ i : Fin d, C_coord i) * ρ ^ (weightedWangWuCandidate δ a t A_ρ) := by
    rw [Finset.prod_mul_distrib]; congr 1
    nth_rw 1 [(Finset.union_sdiff_of_subset (Finset.subset_univ (K₁ ∪ K₂))).symm]
    rw [Finset.prod_union Finset.disjoint_sdiff, Finset.prod_union hdisj12]
    have h1 : ∏ i ∈ K₁, (if i ∈ K₁ then ρ ^ (δ i)
        else if i ∈ K₂ then ρ ^ (δ i) * r_k ^ (-t i * δ i) else r_k ^ (a i * δ i)) =
        ∏ i ∈ K₁, ρ ^ (δ i) := Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have h2 : ∏ i ∈ K₂, (if i ∈ K₁ then ρ ^ (δ i)
        else if i ∈ K₂ then ρ ^ (δ i) * r_k ^ (-t i * δ i) else r_k ^ (a i * δ i)) =
        ∏ i ∈ K₂, (ρ ^ (δ i) * r_k ^ (-t i * δ i)) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [Finset.disjoint_right.mp hdisj12 hi, hi]
    have h3 : ∏ i ∈ K₃, (if i ∈ K₁ then ρ ^ (δ i)
        else if i ∈ K₂ then ρ ^ (δ i) * r_k ^ (-t i * δ i) else r_k ^ (a i * δ i)) =
        ∏ i ∈ K₃, r_k ^ (a i * δ i) := Finset.prod_congr rfl fun i hi ↦ by
      have hnot := (Finset.mem_sdiff.mp hi).2
      have h1' : i ∉ K₁ := fun h ↦ hnot (Finset.mem_union_left _ h)
      have h2' : i ∉ K₂ := fun h ↦ hnot (Finset.mem_union_right _ h)
      simp [h1', h2']
    rw [h1, h2, h3, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hρ_pos,
      ← Real.rpow_sum_of_pos hρ_pos, ← Real.rpow_sum_of_pos hrk_pos, ← Real.rpow_sum_of_pos hrk_pos,
      weightedWangWuCandidate_eq_partition_sum δ a t A_ρ rfl rfl rfl, ← hrk_A,
      ← Real.rpow_mul hrk_pos.le, ← Real.rpow_mul hrk_pos.le, ← Real.rpow_mul hrk_pos.le,
      ← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]
    congr 1; simp_rw [neg_mul, Finset.sum_neg_distrib]; dsimp only [K₁, K₂, K₃]
    have hAne : A_ρ ≠ 0 := hA_pos.ne'
    field_simp; ring
  have hle_prod := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ mul_nonneg
    (mul_nonneg (hn_nn i) (Real.rpow_nonneg hrk_pos.le _)) (hg_nn i)) (fun i _ ↦ hterm i)
  rw [← hprod_lhs, hprod_rhs] at hle_prod
  exact hle_prod.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hρ_pos
    hρ_lt1.le (hs.trans (weightedWangWuDim_le_candidate (fun i ↦ (hδ i).le) ha ht hA_pos)))
    (Finset.prod_nonneg fun i _ ↦ (zero_le_one.trans (hC i))))

end FullMeasureAndCounting

end MeasureTheory
