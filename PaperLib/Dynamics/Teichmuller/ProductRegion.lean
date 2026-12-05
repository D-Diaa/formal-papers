module

public import PaperLib.Topology.Coarse.BoundedGeometry
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Basic

import Mathlib.Data.ENat.BigOperators

/-!
# Product-Region Supremum Metrics, Metric Delone Nets, and Hyperbolic Coordinates

Infrastructure for metric Delone nets bridged to `CoarseSpace.IsDeloneNet`
(`PaperLib.Topology.Coarse.BoundedGeometry`), volume-packing and cover-comparison cardinality
bounds, additive-error metric approximations, supremum metrics on product regions
`((∀ i : ι, H i) × B)`, and horoball coordinate estimates on `UpperHalfPlane` (`ℍ`).

## Main declarations

- **Entourages & metric nets**: `Dynamics.metricLtRel`, `Dynamics.metricLeRel`,
  `Dynamics.metricLtRel_subset_metricLeRel`, `Dynamics.IsMetricNetSeparated`,
  `Dynamics.isMetricNetSeparated_iff_setRel`, `Dynamics.IsMetricCover`,
  `Dynamics.isMetricCover_iff_setRel`, `Dynamics.IsMetricNet`,
  `Dynamics.isMetricNet_iff_isDeloneNet`, `Dynamics.exists_isMetricNet_superset`,
  `Dynamics.exists_isMetricNet_self`, `Dynamics.exists_isMetricNet_two_mul`.
- **Packing & cover transfer**: `Dynamics.ball_half_subset_closedBall`,
  `Dynamics.ncard_inter_closedBall_le_of_volume`,
  `Dynamics.ncard_inter_closedBall_le_div_of_volume`,
  `Dynamics.encard_inter_closedBall_le_of_isMetricNetSeparated_of_isMetricCover`,
  `Dynamics.finite_and_ncard_inter_closedBall_le_of_isMetricCover`.
- **Additive-error approximations**: `Dynamics.IsAdditiveMetricApprox`,
  `Dynamics.IsAdditiveMetricApprox.mapsTo_closedBall`,
  `Dynamics.IsAdditiveMetricApprox.preimage_closedBall_subset`,
  `Dynamics.IsAdditiveMetricApprox.injOn_of_isMetricNetSeparated`,
  `Dynamics.IsAdditiveMetricApprox.isMetricNetSeparated_image`,
  `Dynamics.IsAdditiveMetricApprox.encard_image_inter_closedBall`,
  `Dynamics.IsAdditiveMetricApprox.ncard_image_inter_closedBall`.
- **Product-region metrics & nets**: `Dynamics.IsMetricNet.prod`,
  `Dynamics.ncard_prod_inter_closedBall`, `Dynamics.IsMetricNet.pi`,
  `Dynamics.encard_pi_inter_closedBall`, `Dynamics.ncard_pi_inter_closedBall`,
  `Dynamics.productRegion_dist_le_iff`, `Dynamics.productRegion_dist_lt_iff`,
  `Dynamics.productRegion_closedBall_eq`, `Dynamics.IsMetricNet.productRegion`,
  `Dynamics.encard_productRegion_inter_closedBall`, `Dynamics.ncard_productRegion_inter_closedBall`,
  `Dynamics.finite_and_ncard_productRegion_inter_closedBall_le`,
  `Dynamics.finite_and_ncard_inter_closedBall_le_of_productRegionApprox`.
- **Hyperbolic upper half-plane coordinates**: `Dynamics.upperHalfHoroball`,
  `Dynamics.upperHalfPlane_abs_log_im_div_le_dist`,
  `Dynamics.upperHalfPlane_dist_eq_abs_log_im_div`, `Dynamics.upperHalfPlane_dist_of_im_eq`,
  `Dynamics.upperHalfPlane_dist_le_div_of_im_eq`,
  `Dynamics.upperHalfPlane_dist_le_two_mul_log_of_im_eq`, `Dynamics.upperHalfPlane_abs_re_sub_le`,
  `Dynamics.upperHalfPlane_dist_le_log_add_div`,
  `Dynamics.upperHalfPlane_dist_le_log_add_two_mul_log`,
  `Dynamics.upperHalfPlane_dist_le_on_horoball`, `Dynamics.upperHalfPlane_dist_le_log_on_horoball`.
- **Concrete witnesses**: `Dynamics.isMetricNet_int_real`, `Dynamics.isMetricNet_one_two_int_real`,
  `Dynamics.not_isMetricNet_two_int_real`, `Dynamics.finite_range_int_inter_closedBall_zero`,
  `Dynamics.ncard_range_int_inter_closedBall_zero`, `Dynamics.realProdIntNet`,
  `Dynamics.isMetricNet_realProdIntNet`, `Dynamics.isMetricNet_one_two_realProdIntNet`,
  `Dynamics.finite_realProdIntNet_inter_closedBall_zero`,
  `Dynamics.ncard_realProdIntNet_inter_closedBall_zero`, `Dynamics.verticalExpLattice`,
  `Dynamics.isMetricNetSeparated_verticalExpLattice`,
  `Dynamics.not_isMetricNetSeparated_two_verticalExpLattice`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal SetRel UpperHalfPlane

namespace Dynamics

section MetricEntourages

variable {X : Type*} [PseudoMetricSpace X]

/-- The strict metric entourage `{(x, y) | dist x y < r}` on a pseudometric space `X`. -/
def metricLtRel (r : ℝ) : SetRel X X := {p | dist p.1 p.2 < r}

theorem metricLtRel_def (r : ℝ) : metricLtRel (X := X) r = {p | dist p.1 p.2 < r} := rfl

@[simp, grind =] theorem mem_metricLtRel_iff {r : ℝ} {p : X × X} :
    p ∈ metricLtRel r ↔ dist p.1 p.2 < r := Iff.rfl

/-- Symmetry of the strict metric entourage `metricLtRel r`. -/
instance metricLtRel_isSymm (r : ℝ) : (metricLtRel (X := X) r).IsSymm :=
  ⟨fun _ _ h ↦ by simpa [metricLtRel, dist_comm] using h⟩

/-- Reflexivity of `metricLtRel r` for `0 < r`. -/
theorem metricLtRel_isRefl {r : ℝ} (hr : 0 < r) : (metricLtRel (X := X) r).IsRefl :=
  ⟨fun _ ↦ by simpa [metricLtRel] using hr⟩

/-- Monotonicity of `metricLtRel` in the radius. -/
theorem metricLtRel_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : metricLtRel (X := X) r₁ ⊆ metricLtRel r₂ :=
  fun _ hp ↦ lt_of_lt_of_le (mem_metricLtRel_iff.mp hp) h

/-- The non-strict metric entourage `{(x, y) | dist x y ≤ r}` on a pseudometric space `X`. -/
def metricLeRel (r : ℝ) : SetRel X X := {p | dist p.1 p.2 ≤ r}

theorem metricLeRel_def (r : ℝ) : metricLeRel (X := X) r = {p | dist p.1 p.2 ≤ r} := rfl

@[simp, grind =] theorem mem_metricLeRel_iff {r : ℝ} {p : X × X} :
    p ∈ metricLeRel r ↔ dist p.1 p.2 ≤ r := Iff.rfl

/-- Symmetry of the non-strict metric entourage `metricLeRel r`. -/
instance metricLeRel_isSymm (r : ℝ) : (metricLeRel (X := X) r).IsSymm :=
  ⟨fun _ _ h ↦ by simpa [metricLeRel, dist_comm] using h⟩

/-- Reflexivity of `metricLeRel r` for `0 ≤ r`. -/
theorem metricLeRel_isRefl {r : ℝ} (hr : 0 ≤ r) : (metricLeRel (X := X) r).IsRefl :=
  ⟨fun _ ↦ by simpa [metricLeRel] using hr⟩

/-- Monotonicity of `metricLeRel` in the radius. -/
theorem metricLeRel_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : metricLeRel (X := X) r₁ ⊆ metricLeRel r₂ :=
  fun _ hp ↦ le_trans (mem_metricLeRel_iff.mp hp) h

/-- Every strict metric entourage is contained in the non-strict entourage of the same radius. -/
theorem metricLtRel_subset_metricLeRel (r : ℝ) : metricLtRel (X := X) r ⊆ metricLeRel r :=
  fun _ hp ↦ mem_metricLeRel_iff.mpr (le_of_lt (mem_metricLtRel_iff.mp hp))

end MetricEntourages

section MetricNets

variable {X : Type*} [PseudoMetricSpace X] {r r₁ r₂ R R₁ R₂ c : ℝ} {N N₁ N₂ S₀ : Set X}

/-- A subset `N ⊆ X` is **`r`-separated** if every pair of distinct points has distance `≥ r`. -/
def IsMetricNetSeparated (r : ℝ) (N : Set X) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r ≤ dist x y

theorem isMetricNetSeparated_def (r : ℝ) (N : Set X) :
    IsMetricNetSeparated r N ↔ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r ≤ dist x y := Iff.rfl

theorem isMetricNetSeparated_iff :
    IsMetricNetSeparated r N ↔ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r ≤ dist x y := Iff.rfl

@[simp, grind .] theorem isMetricNetSeparated_empty (r : ℝ) : IsMetricNetSeparated r (∅ : Set X) :=
  fun _ hx ↦ hx.elim

@[simp, grind .] theorem isMetricNetSeparated_singleton (r : ℝ) (x : X) :
    IsMetricNetSeparated r ({x} : Set X) := fun _ ha _ hb hne ↦ (hne (ha.trans hb.symm)).elim

/-- Direct bridge between `IsMetricNetSeparated r N` and `SetRel.IsSeparated` for
`metricLtRel r`. -/
theorem isMetricNetSeparated_iff_setRel :
    IsMetricNetSeparated r N ↔ (metricLtRel r).IsSeparated N :=
  ⟨fun h _ hx _ hy hne hlt ↦ (not_lt.mpr (h _ hx _ hy hne)) (mem_metricLtRel_iff.mp hlt),
   fun h _ hx _ hy hne ↦ le_of_not_gt fun hlt ↦ h hx hy hne hlt⟩

/-- Passing to a subset preserves `r`-separation. -/
theorem IsMetricNetSeparated.subset (h : IsMetricNetSeparated r N₂) (hsub : N₁ ⊆ N₂) :
    IsMetricNetSeparated r N₁ := fun x hx y hy hne ↦ h x (hsub hx) y (hsub hy) hne

/-- Shrinking the separation radius preserves `IsMetricNetSeparated`. -/
theorem IsMetricNetSeparated.anti (h : IsMetricNetSeparated r₂ N) (hr : r₁ ≤ r₂) :
    IsMetricNetSeparated r₁ N := fun x hx y hy hne ↦ hr.trans (h x hx y hy hne)

/-- Distinct points of an `r`-separated subset have disjoint open balls of radius `r / 2`. -/
theorem IsMetricNetSeparated.disjoint_ball_half (h : IsMetricNetSeparated r N)
    {x y : X} (hx : x ∈ N) (hy : y ∈ N) (hne : x ≠ y) :
    Disjoint (Metric.ball x (r / 2)) (Metric.ball y (r / 2)) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hd : r ≤ dist x y := h x hx y hy hne
  have h1 : dist x z < r / 2 := by simpa [Metric.mem_ball, dist_comm] using hzx
  linarith [Metric.mem_ball.mp hzy, dist_triangle x z y]

/-- Open balls of radius `r / 2` centered at points of an `r`-separated set are pairwise disjoint.
-/
theorem IsMetricNetSeparated.pairwiseDisjoint_ball_half (h : IsMetricNetSeparated r N) :
    N.PairwiseDisjoint fun y ↦ Metric.ball y (r / 2) :=
  fun _ hx _ hy hne ↦ h.disjoint_ball_half hx hy hne

/-- A subset `N ⊆ X` is an **`R`-metric cover** if every `x : X` lies within `R` of some `y ∈ N`.
-/
def IsMetricCover (R : ℝ) (N : Set X) : Prop := ∀ x : X, ∃ y ∈ N, dist x y ≤ R

theorem isMetricCover_def (R : ℝ) (N : Set X) :
    IsMetricCover R N ↔ ∀ x : X, ∃ y ∈ N, dist x y ≤ R := Iff.rfl

theorem isMetricCover_iff : IsMetricCover R N ↔ ∀ x : X, ∃ y ∈ N, dist x y ≤ R := Iff.rfl

/-- Direct bridge between `IsMetricCover R N` and `(metricLeRel R).image N = Set.univ`. -/
theorem isMetricCover_iff_setRel : IsMetricCover R N ↔ (metricLeRel R).image N = Set.univ := by
  rw [eq_univ_iff_forall]
  exact forall_congr' fun _ ↦
    ⟨fun ⟨y, hy, hd⟩ ↦ ⟨y, hy, by simpa [metricLeRel, dist_comm] using hd⟩,
     fun ⟨y, hy, hd⟩ ↦ ⟨y, hy, by simpa [metricLeRel, dist_comm] using hd⟩⟩

/-- Enlarging the covering radius preserves `IsMetricCover`. -/
theorem IsMetricCover.mono_radius (h : IsMetricCover R₁ N) (hR : R₁ ≤ R₂) :
    IsMetricCover R₂ N := fun x ↦ let ⟨y, hy, hd⟩ := h x; ⟨y, hy, hd.trans hR⟩

/-- Enlarging the covering set preserves `IsMetricCover`. -/
theorem IsMetricCover.mono_set (h : IsMetricCover R N₁) (hsub : N₁ ⊆ N₂) :
    IsMetricCover R N₂ := fun x ↦ let ⟨y, hy, hd⟩ := h x; ⟨y, hsub hy, hd⟩

/-- A subset `N ⊆ X` is an **`(r, R)`-metric net** (metric Delone net) if it is `r`-separated and
an `R`-metric cover of `X`. -/
def IsMetricNet (r R : ℝ) (N : Set X) : Prop := IsMetricNetSeparated r N ∧ IsMetricCover R N

theorem isMetricNet_def (r R : ℝ) (N : Set X) :
    IsMetricNet r R N ↔ IsMetricNetSeparated r N ∧ IsMetricCover R N := Iff.rfl

@[simp, grind =] theorem isMetricNet_iff :
    IsMetricNet r R N ↔ IsMetricNetSeparated r N ∧ IsMetricCover R N := Iff.rfl

/-- Shrinking the separation radius and enlarging the covering radius preserves `IsMetricNet`. -/
theorem IsMetricNet.mono (h : IsMetricNet r₂ R₁ N) (hr : r₁ ≤ r₂) (hR : R₁ ≤ R₂) :
    IsMetricNet r₁ R₂ N := ⟨h.1.anti hr, h.2.mono_radius hR⟩

/-- Direct equivalence between metric `(r, R)`-nets and coarse Delone nets
`CoarseSpace.IsDeloneNet (metricLtRel r) (metricLeRel R) N`. -/
theorem isMetricNet_iff_isDeloneNet :
    IsMetricNet r R N ↔ CoarseSpace.IsDeloneNet (metricLtRel r) (metricLeRel R) N := by
  rw [isMetricNet_iff, CoarseSpace.isDeloneNet_iff, isMetricNetSeparated_iff_setRel,
    isMetricCover_iff_setRel]

/-- Any `c`-separated subset `S₀ ⊆ X` (`0 < c`) extends to a `(c, c)`-metric net via
`CoarseSpace.exists_isDeloneNet_superset`. -/
theorem exists_isMetricNet_superset (hc : 0 < c) (hS₀ : IsMetricNetSeparated c S₀) :
    ∃ N : Set X, S₀ ⊆ N ∧ IsMetricNet c c N := by
  have hrefl : (metricLtRel (X := X) c).IsRefl := metricLtRel_isRefl hc
  obtain ⟨N, hsub, hdel⟩ :=
    @CoarseSpace.exists_isDeloneNet_superset X (metricLtRel c) hrefl (metricLtRel_isSymm c) S₀
      (isMetricNetSeparated_iff_setRel.mp hS₀)
  exact ⟨N, hsub, isMetricNet_iff_isDeloneNet.mpr
    (hdel.mono Subset.rfl (metricLtRel_subset_metricLeRel c))⟩

/-- Every pseudometric space admits a `(c, c)`-metric net for any `c > 0`. -/
theorem exists_isMetricNet_self (hc : 0 < c) : ∃ N : Set X, IsMetricNet c c N := by
  obtain ⟨N, -, hN⟩ := exists_isMetricNet_superset hc (isMetricNetSeparated_empty (X := X) c)
  exact ⟨N, hN⟩

/-- Every pseudometric space admits a `(c, 2 * c)`-metric net for any `c > 0`. -/
theorem exists_isMetricNet_two_mul (hc : 0 < c) : ∃ N : Set X, IsMetricNet c (2 * c) N := by
  obtain ⟨N, hN⟩ := exists_isMetricNet_self (X := X) hc
  exact ⟨N, hN.mono le_rfl (by linarith)⟩

end MetricNets

section VolumePackingAndCoverTransfer

variable {X : Type*} [PseudoMetricSpace X]

/-- Open balls of radius `r / 2` centered in `closedBall x R` lie in `closedBall x (R + r / 2)`.
-/
theorem ball_half_subset_closedBall {x y : X} {R r : ℝ} (hy : y ∈ Metric.closedBall x R) :
    Metric.ball y (r / 2) ⊆ Metric.closedBall x (R + r / 2) := by
  intro z hz; rw [Metric.mem_closedBall] at hy ⊢
  linarith [Metric.mem_ball.mp hz, dist_triangle z y x]

private lemma card_mul_le_measure_closedBall_of_isMetricNetSeparated
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {r R : ℝ} {N : Set X} {x : X}
    {m : ℝ≥0∞} (hsep : IsMetricNetSeparated r N) {F : Finset X}
    (hF : (F : Set X) ⊆ N ∩ Metric.closedBall x R)
    (hm : ∀ y ∈ N ∩ Metric.closedBall x R, m ≤ μ (Metric.ball y (r / 2))) :
    (F.card : ℝ≥0∞) * m ≤ μ (Metric.closedBall x (R + r / 2)) := by
  have hdisj := hsep.pairwiseDisjoint_ball_half.subset (hF.trans inter_subset_left)
  have hsub : (⋃ y ∈ F, Metric.ball y (r / 2)) ⊆ Metric.closedBall x (R + r / 2) :=
    iUnion₂_subset fun y hy ↦ ball_half_subset_closedBall (hF hy).2
  calc
    (F.card : ℝ≥0∞) * m = ∑ _y ∈ F, m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ F, μ (Metric.ball y (r / 2)) := Finset.sum_le_sum fun y hy ↦ hm y (hF hy)
    _ = μ (⋃ y ∈ F, Metric.ball y (r / 2)) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
    _ ≤ μ (Metric.closedBall x (R + r / 2)) := measure_mono hsub

/-- **Volume-packing cardinality bound**: for an `r`-separated set `N` in a pseudometric measure
space, if every half-radius open ball `ball y (r / 2)` for `y ∈ N ∩ closedBall x R` has measure
at least `m > 0` and `μ (closedBall x (R + r / 2)) < ∞`, then `N ∩ closedBall x R` is finite and
`(N ∩ closedBall x R).ncard * m ≤ μ (closedBall x (R + r / 2))`. -/
theorem ncard_inter_closedBall_le_of_volume
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {r R : ℝ} {N : Set X} {x : X}
    {m : ℝ≥0∞} (hsep : IsMetricNetSeparated r N) (hm_pos : 0 < m)
    (hm : ∀ y ∈ N ∩ Metric.closedBall x R, m ≤ μ (Metric.ball y (r / 2)))
    (hμ : μ (Metric.closedBall x (R + r / 2)) < ⊤) :
    (N ∩ Metric.closedBall x R).Finite ∧
      ((N ∩ Metric.closedBall x R).ncard : ℝ≥0∞) * m ≤ μ (Metric.closedBall x (R + r / 2)) := by
  have hfin : (N ∩ Metric.closedBall x R).Finite := by
    by_contra hinf
    have hinf' : (N ∩ Metric.closedBall x R).Infinite := hinf
    by_cases hm_top : m = ⊤
    · obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq 1
      have hle := card_mul_le_measure_closedBall_of_isMetricNetSeparated hsep hFsub hm
      rw [hFcard, Nat.cast_one, one_mul, hm_top] at hle
      exact hμ.ne (top_le_iff.mp hle)
    · have hm_real : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_top
      obtain ⟨k, hk⟩ := exists_nat_gt ((μ (Metric.closedBall x (R + r / 2))).toReal / m.toReal)
      obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq k
      have hle := card_mul_le_measure_closedBall_of_isMetricNetSeparated hsep hFsub hm
      rw [hFcard] at hle
      have hle_real := ENNReal.toReal_mono hμ.ne hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle_real
      linarith [(div_lt_iff₀ hm_real).mp hk]
  refine ⟨hfin, ?_⟩
  have hle := card_mul_le_measure_closedBall_of_isMetricNetSeparated hsep
    (by rw [hfin.coe_toFinset]) hm
  rwa [← Set.ncard_eq_toFinset_card _ hfin] at hle

/-- Quotient form of the volume-packing bound in `ℝ≥0∞` when `0 < m < ∞`. -/
theorem ncard_inter_closedBall_le_div_of_volume
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {r R : ℝ} {N : Set X} {x : X}
    {m : ℝ≥0∞} (hsep : IsMetricNetSeparated r N) (hm_pos : 0 < m) (hm_lt : m < ⊤)
    (hm : ∀ y ∈ N ∩ Metric.closedBall x R, m ≤ μ (Metric.ball y (r / 2)))
    (hμ : μ (Metric.closedBall x (R + r / 2)) < ⊤) :
    ((N ∩ Metric.closedBall x R).ncard : ℝ≥0∞) ≤ μ (Metric.closedBall x (R + r / 2)) / m :=
  (ENNReal.le_div_iff_mul_le (Or.inl hm_pos.ne') (Or.inl hm_lt.ne)).mpr
    (ncard_inter_closedBall_le_of_volume hsep hm_pos hm hμ).2

/-- **Cover-comparison bound**: if `S` is `r`-separated and `M` is an `s`-cover with `2 * s < r`,
nearest-point projection maps `S ∩ closedBall x R` injectively into `M ∩ closedBall x (R + s)`. -/
theorem encard_inter_closedBall_le_of_isMetricNetSeparated_of_isMetricCover
    {r s R : ℝ} {S M : Set X} {x : X}
    (hsep : IsMetricNetSeparated r S) (hcov : IsMetricCover s M) (hsr : 2 * s < r) :
    (S ∩ Metric.closedBall x R).encard ≤ (M ∩ Metric.closedBall x (R + s)).encard := by
  classical
  choose π hπM hπd using hcov
  have hmaps : MapsTo π (S ∩ Metric.closedBall x R) (M ∩ Metric.closedBall x (R + s)) := by
    rintro y ⟨-, hyB⟩
    refine ⟨hπM y, ?_⟩
    rw [Metric.mem_closedBall] at hyB ⊢
    have h1 : dist (π y) y ≤ s := by simpa [dist_comm] using hπd y
    linarith [dist_triangle (π y) y x]
  have hinj : InjOn π (S ∩ Metric.closedBall x R) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    by_contra hne
    have h2 : dist (π y₁) y₂ ≤ s := by rw [hEq, dist_comm]; exact hπd y₂
    linarith [hsep y₁ hy₁.1 y₂ hy₂.1 hne, dist_triangle y₁ (π y₁) y₂, hπd y₁]
  exact encard_le_encard_of_injOn hmaps hinj

/-- Finite and `ncard` form of
`encard_inter_closedBall_le_of_isMetricNetSeparated_of_isMetricCover`. -/
theorem finite_and_ncard_inter_closedBall_le_of_isMetricCover
    {r s R : ℝ} {S M : Set X} {x : X} (hsep : IsMetricNetSeparated r S) (hcov : IsMetricCover s M)
    (hsr : 2 * s < r) (hfin : (M ∩ Metric.closedBall x (R + s)).Finite) :
    (S ∩ Metric.closedBall x R).Finite ∧
      (S ∩ Metric.closedBall x R).ncard ≤ (M ∩ Metric.closedBall x (R + s)).ncard := by
  have henc := encard_inter_closedBall_le_of_isMetricNetSeparated_of_isMetricCover
    (x := x) (R := R) hsep hcov hsr
  have hSfin := hfin.finite_of_encard_le henc
  refine ⟨hSfin, ?_⟩
  rw [← hSfin.cast_ncard_eq, ← hfin.cast_ncard_eq] at henc
  exact Nat.cast_le.mp henc

end VolumePackingAndCoverTransfer

section AdditiveMetricApprox

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
variable {C C₁ C₂ r R : ℝ} {U V N : Set X} {Φ : X → Y}

/-- A map `Φ : X → Y` is a **`C`-additive metric approximation** on `U ⊆ X` if `0 ≤ C` and
`|dist (Φ x) (Φ y) - dist x y| ≤ C` for all `x, y ∈ U`. -/
def IsAdditiveMetricApprox (C : ℝ) (U : Set X) (Φ : X → Y) : Prop :=
  0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |dist (Φ x) (Φ y) - dist x y| ≤ C

theorem isAdditiveMetricApprox_def (C : ℝ) (U : Set X) (Φ : X → Y) :
    IsAdditiveMetricApprox C U Φ ↔
      0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |dist (Φ x) (Φ y) - dist x y| ≤ C := Iff.rfl

theorem isAdditiveMetricApprox_iff :
    IsAdditiveMetricApprox C U Φ ↔
      0 ≤ C ∧ ∀ x ∈ U, ∀ y ∈ U, |dist (Φ x) (Φ y) - dist x y| ≤ C := Iff.rfl

/-- Upper distance distortion bound `dist (Φ x) (Φ y) ≤ dist x y + C`. -/
theorem IsAdditiveMetricApprox.dist_le_add (h : IsAdditiveMetricApprox C U Φ)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) : dist (Φ x) (Φ y) ≤ dist x y + C := by
  linarith [(abs_le.mp (h.2 x hx y hy)).2]

/-- Lower distance distortion bound `dist x y ≤ dist (Φ x) (Φ y) + C`. -/
theorem IsAdditiveMetricApprox.le_dist_add (h : IsAdditiveMetricApprox C U Φ)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) : dist x y ≤ dist (Φ x) (Φ y) + C := by
  linarith [(abs_le.mp (h.2 x hx y hy)).1]

/-- Increasing the additive error constant preserves `IsAdditiveMetricApprox`. -/
theorem IsAdditiveMetricApprox.mono_const (h : IsAdditiveMetricApprox C₁ U Φ) (hC : C₁ ≤ C₂) :
    IsAdditiveMetricApprox C₂ U Φ := ⟨h.1.trans hC, fun x hx y hy ↦ (h.2 x hx y hy).trans hC⟩

/-- Restricting the domain preserves `IsAdditiveMetricApprox`. -/
theorem IsAdditiveMetricApprox.mono_set (h : IsAdditiveMetricApprox C U Φ) (hVU : V ⊆ U) :
    IsAdditiveMetricApprox C V Φ := ⟨h.1, fun x hx y hy ↦ h.2 x (hVU hx) y (hVU hy)⟩

/-- The identity map is a `0`-additive metric approximation on any subset `U`. -/
@[simp, grind .] theorem isAdditiveMetricApprox_id (U : Set X) :
    IsAdditiveMetricApprox 0 U (id : X → X) := ⟨le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Composition of additive metric approximations adds their error constants. -/
theorem IsAdditiveMetricApprox.comp {W : Set Y} {Ψ : Y → Z}
    (hΨ : IsAdditiveMetricApprox C₂ W Ψ) (hΦ : IsAdditiveMetricApprox C₁ U Φ)
    (hmaps : MapsTo Φ U W) : IsAdditiveMetricApprox (C₁ + C₂) U (Ψ ∘ Φ) := by
  refine ⟨add_nonneg hΦ.1 hΨ.1, fun x hx y hy ↦ ?_⟩
  calc
    |dist (Ψ (Φ x)) (Ψ (Φ y)) - dist x y|
        = |(dist (Ψ (Φ x)) (Ψ (Φ y)) - dist (Φ x) (Φ y)) + (dist (Φ x) (Φ y) - dist x y)| := by
          ring_nf
    _ ≤ |dist (Ψ (Φ x)) (Ψ (Φ y)) - dist (Φ x) (Φ y)| + |dist (Φ x) (Φ y) - dist x y| :=
          abs_add_le _ _
    _ ≤ C₂ + C₁ := add_le_add (hΨ.2 (Φ x) (hmaps hx) (Φ y) (hmaps hy)) (hΦ.2 x hx y hy)
    _ = C₁ + C₂ := add_comm _ _

/-- Closed-ball forward transfer under a `C`-additive metric approximation. -/
theorem IsAdditiveMetricApprox.mapsTo_closedBall {x : X}
    (h : IsAdditiveMetricApprox C U Φ) (hx : x ∈ U) :
    MapsTo Φ (U ∩ Metric.closedBall x R) (Metric.closedBall (Φ x) (R + C)) := by
  rintro y ⟨hyU, hyB⟩
  rw [Metric.mem_closedBall] at hyB ⊢
  linarith [h.dist_le_add hyU hx]

/-- Image of `N ∩ closedBall x R` lies in `closedBall (Φ x) (R + C)`. -/
theorem IsAdditiveMetricApprox.image_inter_closedBall_subset {x : X}
    (h : IsAdditiveMetricApprox C U Φ) (hx : x ∈ U) (hN : N ⊆ U) :
    Φ '' (N ∩ Metric.closedBall x R) ⊆ Metric.closedBall (Φ x) (R + C) := by
  rintro _ ⟨y, ⟨hyN, hyB⟩, rfl⟩
  exact h.mapsTo_closedBall hx ⟨hN hyN, hyB⟩

/-- Closed-ball backward transfer under a `C`-additive metric approximation. -/
theorem IsAdditiveMetricApprox.preimage_closedBall_subset {x : X}
    (h : IsAdditiveMetricApprox C U Φ) (hx : x ∈ U) :
    U ∩ Φ ⁻¹' Metric.closedBall (Φ x) R ⊆ Metric.closedBall x (R + C) := by
  rintro y ⟨hyU, hyB⟩
  rw [Set.mem_preimage, Metric.mem_closedBall] at hyB
  rw [Metric.mem_closedBall]
  linarith [h.le_dist_add hyU hx]

/-- A `C`-additive metric approximation is injective on an `r`-separated `N ⊆ U` when `C < r`. -/
theorem IsAdditiveMetricApprox.injOn_of_isMetricNetSeparated
    (h : IsAdditiveMetricApprox C U Φ) (hN : N ⊆ U)
    (hsep : IsMetricNetSeparated r N) (hCr : C < r) : InjOn Φ N := by
  intro x hx y hy hEq; by_contra hne
  have h0 : dist (Φ x) (Φ y) = 0 := by rw [hEq, dist_self]
  linarith [hsep x hx y hy hne, h.le_dist_add (hN hx) (hN hy)]

/-- Separation transfer: the image of an `r`-separated `N ⊆ U` is `(r - C)`-separated. -/
theorem IsAdditiveMetricApprox.isMetricNetSeparated_image
    (h : IsAdditiveMetricApprox C U Φ) (hN : N ⊆ U) (hsep : IsMetricNetSeparated r N) :
    IsMetricNetSeparated (r - C) (Φ '' N) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  linarith [hsep x hx y hy fun hEq ↦ hne (congrArg Φ hEq), h.le_dist_add (hN hx) (hN hy)]

/-- Exact `encard` preservation for `N ∩ closedBall x R` when `C < r`. -/
theorem IsAdditiveMetricApprox.encard_image_inter_closedBall {x : X}
    (h : IsAdditiveMetricApprox C U Φ) (hN : N ⊆ U) (hsep : IsMetricNetSeparated r N)
    (hCr : C < r) :
    (Φ '' (N ∩ Metric.closedBall x R)).encard = (N ∩ Metric.closedBall x R).encard :=
  ((h.injOn_of_isMetricNetSeparated hN hsep hCr).mono inter_subset_left).encard_image

/-- Exact `ncard` preservation for `N ∩ closedBall x R` when `C < r`. -/
theorem IsAdditiveMetricApprox.ncard_image_inter_closedBall {x : X}
    (h : IsAdditiveMetricApprox C U Φ) (hN : N ⊆ U) (hsep : IsMetricNetSeparated r N)
    (hCr : C < r) :
    (Φ '' (N ∩ Metric.closedBall x R)).ncard = (N ∩ Metric.closedBall x R).ncard :=
  ((h.injOn_of_isMetricNetSeparated hN hsep hCr).mono inter_subset_left).ncard_image

end AdditiveMetricApprox

section ProductMetricNets

section Prod

variable {X₁ X₂ : Type*} [PseudoMetricSpace X₁] [PseudoMetricSpace X₂]

/-- Product of `r`-separated subsets is `r`-separated in `X₁ × X₂` under the sup metric. -/
theorem IsMetricNetSeparated.prod {r : ℝ} {N₁ : Set X₁} {N₂ : Set X₂}
    (h₁ : IsMetricNetSeparated r N₁) (h₂ : IsMetricNetSeparated r N₂) :
    IsMetricNetSeparated r (N₁ ×ˢ N₂) := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ hne
  rw [Prod.dist_eq]
  by_cases h1 : x₁ = y₁
  · exact (h₂ x₂ hx₂ y₂ hy₂ fun heq ↦ hne (Prod.ext h1 heq)).trans (le_max_right _ _)
  · exact (h₁ x₁ hx₁ y₁ hy₁ h1).trans (le_max_left _ _)

/-- Product of an `R₁`-cover and an `R₂`-cover is a `max R₁ R₂`-cover in `X₁ × X₂`. -/
theorem IsMetricCover.prod {R₁ R₂ : ℝ} {N₁ : Set X₁} {N₂ : Set X₂}
    (h₁ : IsMetricCover R₁ N₁) (h₂ : IsMetricCover R₂ N₂) :
    IsMetricCover (max R₁ R₂) (N₁ ×ˢ N₂) := by
  rintro ⟨x₁, x₂⟩
  obtain ⟨y₁, hy₁, hd₁⟩ := h₁ x₁; obtain ⟨y₂, hy₂, hd₂⟩ := h₂ x₂
  exact ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, by rw [Prod.dist_eq]; exact max_le_max hd₁ hd₂⟩

/-- Product of an `(r, R₁)`-net and an `(r, R₂)`-net is an `(r, max R₁ R₂)`-net in `X₁ × X₂`. -/
theorem IsMetricNet.prod {r R₁ R₂ : ℝ} {N₁ : Set X₁} {N₂ : Set X₂}
    (h₁ : IsMetricNet r R₁ N₁) (h₂ : IsMetricNet r R₂ N₂) :
    IsMetricNet r (max R₁ R₂) (N₁ ×ˢ N₂) := ⟨h₁.1.prod h₂.1, h₁.2.prod h₂.2⟩

/-- Exact `ncard` product formula for `(N₁ ×ˢ N₂) ∩ closedBall (x₁, x₂) R`. -/
theorem ncard_prod_inter_closedBall (N₁ : Set X₁) (N₂ : Set X₂) (x₁ : X₁) (x₂ : X₂) (R : ℝ) :
    ((N₁ ×ˢ N₂) ∩ Metric.closedBall (x₁, x₂) R).ncard =
      (N₁ ∩ Metric.closedBall x₁ R).ncard * (N₂ ∩ Metric.closedBall x₂ R).ncard := by
  rw [← closedBall_prod_same, prod_inter_prod, Set.ncard_prod]

end Prod

section Pi

variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, PseudoMetricSpace (H i)]

/-- Finite indexed product of `r`-separated subsets is `r`-separated under `Pi.pseudoMetricSpace`.
-/
theorem IsMetricNetSeparated.pi {r : ℝ} {N : ∀ i, Set (H i)}
    (hN : ∀ i, IsMetricNetSeparated r (N i)) : IsMetricNetSeparated r (Set.univ.pi N) := by
  intro f hf g hg hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact (hN i (f i) (hf i trivial) (g i) (hg i trivial) hi).trans (dist_le_pi_dist f g i)

/-- Finite indexed product of `R`-covers is an `R`-cover when `0 ≤ R ∨ Nonempty ι`. -/
theorem IsMetricCover.pi {R : ℝ} (hR : 0 ≤ R ∨ Nonempty ι) {N : ∀ i, Set (H i)}
    (hN : ∀ i, IsMetricCover R (N i)) : IsMetricCover R (Set.univ.pi N) := by
  intro f
  choose g hg hd using fun i ↦ hN i (f i)
  refine ⟨g, fun i _ ↦ hg i, ?_⟩
  rcases hR with h | h
  · exact (dist_pi_le_iff h).mpr hd
  · exact (@dist_pi_le_iff' _ _ _ _ h f g R).mpr hd

/-- Finite indexed product of `(r, R)`-metric nets is an `(r, R)`-metric net when
`0 ≤ R ∨ Nonempty ι`. -/
theorem IsMetricNet.pi {r R : ℝ} (hR : 0 ≤ R ∨ Nonempty ι) {N : ∀ i, Set (H i)}
    (hN : ∀ i, IsMetricNet r R (N i)) : IsMetricNet r R (Set.univ.pi N) :=
  ⟨IsMetricNetSeparated.pi fun i ↦ (hN i).1, IsMetricCover.pi hR fun i ↦ (hN i).2⟩

/-- Exact `encard` product formula for `Set.univ.pi N ∩ closedBall f R` (`0 ≤ R`). -/
theorem encard_pi_inter_closedBall {R : ℝ} (hR : 0 ≤ R) (N : ∀ i, Set (H i)) (f : ∀ i, H i) :
    (Set.univ.pi N ∩ Metric.closedBall f R).encard =
      ∏ i, (N i ∩ Metric.closedBall (f i) R).encard := by
  have heq : Set.univ.pi N ∩ Metric.closedBall f R =
      Set.univ.pi fun i ↦ N i ∩ Metric.closedBall (f i) R := by
    ext g; simp [closedBall_pi f hR, Set.mem_pi, forall_and]
  rw [heq, Set.encard_pi_eq_prod_encard]

/-- Exact `ncard` product formula for `Set.univ.pi N ∩ closedBall f R` (`0 ≤ R`). -/
theorem ncard_pi_inter_closedBall {R : ℝ} (hR : 0 ≤ R) (N : ∀ i, Set (H i)) (f : ∀ i, H i) :
    (Set.univ.pi N ∩ Metric.closedBall f R).ncard =
      ∏ i, (N i ∩ Metric.closedBall (f i) R).ncard := by
  rw [Set.ncard_def, encard_pi_inter_closedBall hR, ENat.toNat_prod]; rfl

end Pi

section ProductRegion

variable {ι : Type*} [Fintype ι] {H : ι → Type*} [∀ i, PseudoMetricSpace (H i)]
variable {B : Type*} [PseudoMetricSpace B]

/-- Exact characterization of `dist x y ≤ r` on `(∀ i, H i) × B` (unconditional in `r : ℝ`). -/
theorem productRegion_dist_le_iff {x y : (∀ i, H i) × B} {r : ℝ} :
    dist x y ≤ r ↔ dist x.2 y.2 ≤ r ∧ ∀ i, dist (x.1 i) (y.1 i) ≤ r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff hr, and_comm]
  · simp [not_le.mpr (hr.trans_le dist_nonneg)]

/-- Exact characterization of `dist x y < r` on `(∀ i, H i) × B` (unconditional in `r : ℝ`). -/
theorem productRegion_dist_lt_iff {x y : (∀ i, H i) × B} {r : ℝ} :
    dist x y < r ↔ dist x.2 y.2 < r ∧ ∀ i, dist (x.1 i) (y.1 i) < r := by
  rcases lt_or_ge 0 r with hr | hr
  · rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hr, and_comm]
  · simp [not_lt.mpr (hr.trans dist_nonneg)]

/-- Closed balls on `(∀ i, H i) × B` split as Cartesian products of factor closed balls
(unconditionally for all `r : ℝ`). -/
theorem productRegion_closedBall_eq (f : ∀ i, H i) (b : B) (r : ℝ) :
    Metric.closedBall (f, b) r =
      (Set.univ.pi fun i ↦ Metric.closedBall (f i) r) ×ˢ Metric.closedBall b r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [← closedBall_prod_same, closedBall_pi f hr]
  · simp [Metric.closedBall_eq_empty.mpr hr]

/-- Product-region net construction on `(∀ i, H i) × B`. -/
theorem IsMetricNet.productRegion {r R_H R_B : ℝ} (hR_H : 0 ≤ R_H ∨ Nonempty ι)
    {N_H : ∀ i, Set (H i)} {N_B : Set B}
    (hH : ∀ i, IsMetricNet r R_H (N_H i)) (hB : IsMetricNet r R_B N_B) :
    IsMetricNet r (max R_H R_B) (Set.univ.pi N_H ×ˢ N_B) :=
  (IsMetricNet.pi hR_H hH).prod hB

private lemma productRegion_inter_closedBall_eq (N_H : ∀ i, Set (H i)) (N_B : Set B)
    (f : ∀ i, H i) (b : B) (R : ℝ) :
    (Set.univ.pi N_H ×ˢ N_B) ∩ Metric.closedBall (f, b) R =
      (Set.univ.pi fun i ↦ N_H i ∩ Metric.closedBall (f i) R) ×ˢ
        (N_B ∩ Metric.closedBall b R) := by
  rw [productRegion_closedBall_eq, prod_inter_prod]
  congr 1; ext g; simp [Set.mem_pi, forall_and]

/-- Exact `encard` formula for a product-region net intersected with a closed ball. -/
theorem encard_productRegion_inter_closedBall (N_H : ∀ i, Set (H i)) (N_B : Set B)
    (f : ∀ i, H i) (b : B) (R : ℝ) :
    ((Set.univ.pi N_H ×ˢ N_B) ∩ Metric.closedBall (f, b) R).encard =
      (N_B ∩ Metric.closedBall b R).encard * ∏ i, (N_H i ∩ Metric.closedBall (f i) R).encard := by
  rw [productRegion_inter_closedBall_eq, Set.encard_prod, Set.encard_pi_eq_prod_encard, mul_comm]

/-- Exact `ncard` formula for a product-region net intersected with a closed ball. -/
theorem ncard_productRegion_inter_closedBall (N_H : ∀ i, Set (H i)) (N_B : Set B)
    (f : ∀ i, H i) (b : B) (R : ℝ) :
    ((Set.univ.pi N_H ×ˢ N_B) ∩ Metric.closedBall (f, b) R).ncard =
      (N_B ∩ Metric.closedBall b R).ncard * ∏ i, (N_H i ∩ Metric.closedBall (f i) R).ncard := by
  rw [Set.ncard_def, encard_productRegion_inter_closedBall, ENat.toNat_mul, ENat.toNat_prod]; rfl

/-- **Product-region net counting bound**: finite factor counts `≤ M_H i` and `≤ M_B` yield a
finite product-region intersection with cardinality `≤ M_B * ∏ i, M_H i`. -/
theorem finite_and_ncard_productRegion_inter_closedBall_le
    {N_H : ∀ i, Set (H i)} {N_B : Set B} {f : ∀ i, H i} {b : B} {R : ℝ} {M_H : ι → ℕ} {M_B : ℕ}
    (hfin_H : ∀ i, (N_H i ∩ Metric.closedBall (f i) R).Finite)
    (hfin_B : (N_B ∩ Metric.closedBall b R).Finite)
    (hM_H : ∀ i, (N_H i ∩ Metric.closedBall (f i) R).ncard ≤ M_H i)
    (hM_B : (N_B ∩ Metric.closedBall b R).ncard ≤ M_B) :
    ((Set.univ.pi N_H ×ˢ N_B) ∩ Metric.closedBall (f, b) R).Finite ∧
      ((Set.univ.pi N_H ×ˢ N_B) ∩ Metric.closedBall (f, b) R).ncard ≤ M_B * ∏ i, M_H i := by
  refine ⟨?_, ?_⟩
  · rw [productRegion_inter_closedBall_eq]
    have hpi : (Set.univ.pi fun i ↦ N_H i ∩ Metric.closedBall (f i) R).Finite :=
      (Set.Finite.pi' hfin_H).subset fun g hg i ↦ hg i (Set.mem_univ i)
    exact hpi.prod hfin_B
  · rw [ncard_productRegion_inter_closedBall]
    exact Nat.mul_le_mul hM_B (Finset.prod_le_prod fun i _ ↦ hM_H i)

/-- **Product-region additive-approximation packing bound**: combining `IsAdditiveMetricApprox`
on `Φ : X → (∀ i, H i) × B` with factor `s`-covers yields finiteness and `ncard ≤ M_B * ∏ i, M_H i`
for any `r`-separated `N ⊆ U` (`0 ≤ s`, `2 * s + C < r`). -/
theorem finite_and_ncard_inter_closedBall_le_of_productRegionApprox
    {X : Type*} [PseudoMetricSpace X] {C r s R : ℝ} {U N : Set X} {Φ : X → (∀ i, H i) × B}
    {x : X} {N_H : ∀ i, Set (H i)} {N_B : Set B} {M_H : ι → ℕ} {M_B : ℕ}
    (hΦ : IsAdditiveMetricApprox C U Φ) (hx : x ∈ U) (hN : N ⊆ U) (hsep : IsMetricNetSeparated r N)
    (hs : 0 ≤ s) (hsr : 2 * s + C < r)
    (hcov_H : ∀ i, IsMetricCover s (N_H i)) (hcov_B : IsMetricCover s N_B)
    (hfin_H : ∀ i, (N_H i ∩ Metric.closedBall ((Φ x).1 i) (R + C + s)).Finite)
    (hfin_B : (N_B ∩ Metric.closedBall (Φ x).2 (R + C + s)).Finite)
    (hM_H : ∀ i, (N_H i ∩ Metric.closedBall ((Φ x).1 i) (R + C + s)).ncard ≤ M_H i)
    (hM_B : (N_B ∩ Metric.closedBall (Φ x).2 (R + C + s)).ncard ≤ M_B) :
    (N ∩ Metric.closedBall x R).Finite ∧
      (N ∩ Metric.closedBall x R).ncard ≤ M_B * ∏ i, M_H i := by
  have hcov_prod : IsMetricCover s (Set.univ.pi N_H ×ˢ N_B) := by
    simpa only [max_self] using (IsMetricCover.pi (Or.inl hs) hcov_H).prod hcov_B
  have hprod := finite_and_ncard_productRegion_inter_closedBall_le
    (f := (Φ x).1) (b := (Φ x).2) (R := R + C + s) hfin_H hfin_B hM_H hM_B
  have hcomp := finite_and_ncard_inter_closedBall_le_of_isMetricCover (x := Φ x) (R := R + C)
    (hΦ.isMetricNetSeparated_image hN hsep) hcov_prod (by linarith) hprod.1
  have hsub : Φ '' (N ∩ Metric.closedBall x R) ⊆ (Φ '' N) ∩ Metric.closedBall (Φ x) (R + C) :=
    subset_inter (image_mono inter_subset_left) (hΦ.image_inter_closedBall_subset hx hN)
  have hinj : InjOn Φ (N ∩ Metric.closedBall x R) :=
    (hΦ.injOn_of_isMetricNetSeparated hN hsep (by linarith)).mono inter_subset_left
  refine ⟨Set.Finite.of_finite_image (hcomp.1.subset hsub) hinj, ?_⟩
  calc
    (N ∩ Metric.closedBall x R).ncard
        = (Φ '' (N ∩ Metric.closedBall x R)).ncard := hinj.ncard_image.symm
    _ ≤ ((Φ '' N) ∩ Metric.closedBall (Φ x) (R + C)).ncard := Set.ncard_le_ncard hsub hcomp.1
    _ ≤ ((Set.univ.pi N_H ×ˢ N_B) ∩ Metric.closedBall (Φ x) (R + C + s)).ncard := hcomp.2
    _ ≤ M_B * ∏ i, M_H i := hprod.2

end ProductRegion

end ProductMetricNets

section UpperHalfPlaneModel

/-- Closed horoball `{z : ℍ | h ≤ z.im}` at height `h` in the hyperbolic upper half-plane. -/
def upperHalfHoroball (h : ℝ) : Set ℍ := {z | h ≤ z.im}

theorem upperHalfHoroball_def (h : ℝ) : upperHalfHoroball h = {z : ℍ | h ≤ z.im} := rfl

@[simp, grind =] theorem mem_upperHalfHoroball_iff {h : ℝ} {z : ℍ} :
    z ∈ upperHalfHoroball h ↔ h ≤ z.im := Iff.rfl

/-- Increasing the height threshold shrinks the horoball `upperHalfHoroball`. -/
theorem upperHalfHoroball_anti {h₁ h₂ : ℝ} (h : h₁ ≤ h₂) :
    upperHalfHoroball h₂ ⊆ upperHalfHoroball h₁ := fun _ hz ↦ h.trans hz

/-- Fundamental vertical lower bound in `ℍ`: `|log (w.im / z.im)| ≤ dist z w`. -/
theorem upperHalfPlane_abs_log_im_div_le_dist (z w : ℍ) :
    |Real.log (w.im / z.im)| ≤ dist z w := by
  have h := UpperHalfPlane.dist_log_im_le z w
  rwa [Real.dist_eq, abs_sub_comm, ← Real.log_div w.im_ne_zero z.im_ne_zero] at h

/-- Along a vertical geodesic (`z.re = w.re`), hyperbolic distance equals `|log (w.im / z.im)|`.
-/
theorem upperHalfPlane_dist_eq_abs_log_im_div {z w : ℍ} (h : z.re = w.re) :
    dist z w = |Real.log (w.im / z.im)| := by
  rw [UpperHalfPlane.dist_of_re_eq h, Real.dist_eq, abs_sub_comm,
    ← Real.log_div w.im_ne_zero z.im_ne_zero]

private lemma dist_coe_of_im_eq {z w : ℍ} (h : z.im = w.im) : dist (z : ℂ) w = |z.re - w.re| := by
  rw [Complex.dist_eq, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, h,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_sq_eq_abs]

/-- Exact horizontal distance between two points at the same height (`z.im = w.im`) in `ℍ`. -/
theorem upperHalfPlane_dist_of_im_eq {z w : ℍ} (h : z.im = w.im) :
    dist z w = 2 * Real.arsinh (|z.re - w.re| / (2 * z.im)) := by
  rw [UpperHalfPlane.dist_eq, dist_coe_of_im_eq h, h, Real.sqrt_mul_self w.im_pos.le]

/-- Linear horoball distance upper bound for points at the same height (`z.im = w.im`). -/
theorem upperHalfPlane_dist_le_div_of_im_eq {z w : ℍ} (h : z.im = w.im) :
    dist z w ≤ |z.re - w.re| / z.im := by
  have hle := UpperHalfPlane.dist_le_dist_coe_div_sqrt z w
  rwa [dist_coe_of_im_eq h, ← h, Real.sqrt_mul_self z.im_pos.le] at hle

/-- Logarithmic horizontal distance upper bound for points at the same height (`z.im = w.im`). -/
theorem upperHalfPlane_dist_le_two_mul_log_of_im_eq {z w : ℍ} (h : z.im = w.im) :
    dist z w ≤ 2 * Real.log (|z.re - w.re| / z.im + 1) := by
  rw [upperHalfPlane_dist_of_im_eq h]
  have ht : 0 ≤ |z.re - w.re| / (2 * z.im) := by positivity
  have harsinh : Real.arsinh (|z.re - w.re| / (2 * z.im)) ≤
      Real.log (2 * (|z.re - w.re| / (2 * z.im)) + 1) := by
    have hinv : (2 * (|z.re - w.re| / (2 * z.im)) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_log (by linarith)]
    linarith
  have hmul : 2 * (|z.re - w.re| / (2 * z.im)) + 1 = |z.re - w.re| / z.im + 1 := by
    have hz : z.im ≠ 0 := z.im_ne_zero; field_simp
  rw [hmul] at harsinh; linarith

/-- Horizontal displacement lower bound in `ℍ`:
`|z.re - w.re| ≤ √(z.im * w.im) * exp (dist z w / 2)`. -/
theorem upperHalfPlane_abs_re_sub_le (z w : ℍ) :
    |z.re - w.re| ≤ Real.sqrt (z.im * w.im) * Real.exp (dist z w / 2) := by
  have hre : |z.re - w.re| ≤ dist (z : ℂ) w := by
    simpa [Complex.dist_eq, UpperHalfPlane.coe_re] using Complex.abs_re_le_norm ((z : ℂ) - w)
  have hsqrt_pos : 0 < Real.sqrt (z.im * w.im) := Real.sqrt_pos.mpr (mul_pos z.im_pos w.im_pos)
  have hdist_eq : dist (z : ℂ) w = 2 * Real.sqrt (z.im * w.im) * Real.sinh (dist z w / 2) := by
    have hne : 2 * Real.sqrt (z.im * w.im) ≠ 0 := by positivity
    rw [UpperHalfPlane.sinh_half_dist, mul_div_cancel₀ _ hne]
  have h2sinh : 2 * Real.sinh (dist z w / 2) ≤ Real.exp (dist z w / 2) := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(dist z w / 2))]
  calc
    |z.re - w.re| ≤ dist (z : ℂ) w := hre
    _ = Real.sqrt (z.im * w.im) * (2 * Real.sinh (dist z w / 2)) := by rw [hdist_eq]; ring
    _ ≤ Real.sqrt (z.im * w.im) * Real.exp (dist z w / 2) :=
        mul_le_mul_of_nonneg_left h2sinh hsqrt_pos.le

private lemma upperHalfPlane_triangle_max_im {z w : ℍ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ a b : ℍ, a.im = b.im → dist a b ≤ f |a.re - b.re| a.im) :
    dist z w ≤ |Real.log (w.im / z.im)| + f |z.re - w.re| (max z.im w.im) := by
  rcases le_total z.im w.im with hle | hle
  · rw [max_eq_right hle]
    let m : ℍ := UpperHalfPlane.mk ⟨z.re, w.im⟩ w.im_pos
    have h1 : dist z m = |Real.log (w.im / z.im)| :=
      upperHalfPlane_dist_eq_abs_log_im_div (z := z) (w := m) rfl
    have h2 : dist m w ≤ f |z.re - w.re| w.im := hf m w rfl
    linarith [dist_triangle z m w]
  · rw [max_eq_left hle]
    let m : ℍ := UpperHalfPlane.mk ⟨w.re, z.im⟩ z.im_pos
    have h1 : dist z m ≤ f |z.re - w.re| z.im := hf z m rfl
    have h2 : dist m w = |Real.log (w.im / z.im)| :=
      upperHalfPlane_dist_eq_abs_log_im_div (z := m) (w := w) rfl
    linarith [dist_triangle z m w]

/-- General vertical-plus-horizontal linear upper bound in `ℍ`:
`dist z w ≤ |log (w.im / z.im)| + |z.re - w.re| / max z.im w.im`. -/
theorem upperHalfPlane_dist_le_log_add_div (z w : ℍ) :
    dist z w ≤ |Real.log (w.im / z.im)| + |z.re - w.re| / max z.im w.im :=
  upperHalfPlane_triangle_max_im (f := (· / ·)) fun _ _ h ↦ upperHalfPlane_dist_le_div_of_im_eq h

/-- General vertical-plus-horizontal logarithmic upper bound in `ℍ`:
`dist z w ≤ |log (w.im / z.im)| + 2 * log (|z.re - w.re| / max z.im w.im + 1)`. -/
theorem upperHalfPlane_dist_le_log_add_two_mul_log (z w : ℍ) :
    dist z w ≤ |Real.log (w.im / z.im)| + 2 * Real.log (|z.re - w.re| / max z.im w.im + 1) :=
  upperHalfPlane_triangle_max_im (f := fun dx y ↦ 2 * Real.log (dx / y + 1)) fun _ _ h ↦
    upperHalfPlane_dist_le_two_mul_log_of_im_eq h

/-- Linear distance bound when a point lies in `upperHalfHoroball h` (`0 < h`). -/
theorem upperHalfPlane_dist_le_on_horoball {h : ℝ} (hh : 0 < h) {z w : ℍ}
    (hz : z ∈ upperHalfHoroball h) :
    dist z w ≤ |Real.log (w.im / z.im)| + |z.re - w.re| / h := by
  have hdiv : |z.re - w.re| / max z.im w.im ≤ |z.re - w.re| / h :=
    div_le_div_of_nonneg_left (abs_nonneg _) hh (le_trans hz (le_max_left _ _))
  linarith [upperHalfPlane_dist_le_log_add_div z w]

/-- Logarithmic distance bound when a point lies in `upperHalfHoroball h` (`0 < h`). -/
theorem upperHalfPlane_dist_le_log_on_horoball {h : ℝ} (hh : 0 < h) {z w : ℍ}
    (hz : z ∈ upperHalfHoroball h) :
    dist z w ≤ |Real.log (w.im / z.im)| + 2 * Real.log (|z.re - w.re| / h + 1) := by
  have hmax : h ≤ max z.im w.im := le_trans hz (le_max_left _ _)
  have hdiv : |z.re - w.re| / max z.im w.im ≤ |z.re - w.re| / h :=
    div_le_div_of_nonneg_left (abs_nonneg _) hh hmax
  have hpos : 0 < |z.re - w.re| / max z.im w.im + 1 := by
    have : 0 < max z.im w.im := lt_of_lt_of_le hh hmax; positivity
  linarith [Real.log_le_log hpos (by linarith : _ ≤ |z.re - w.re| / h + 1),
    upperHalfPlane_dist_le_log_add_two_mul_log z w]

end UpperHalfPlaneModel

section ConcreteWitnesses

/-- `ℤ ⊆ ℝ` is a `(1, 1)`-metric net in `ℝ`, via `CoarseSpace.isDeloneNet_range_int_real`. -/
theorem isMetricNet_int_real : IsMetricNet 1 1 (Set.range (Int.cast : ℤ → ℝ)) :=
  isMetricNet_iff_isDeloneNet.mpr CoarseSpace.isDeloneNet_range_int_real

/-- `ℤ ⊆ ℝ` is also a `(1, 2)`-metric net in `ℝ`. -/
theorem isMetricNet_one_two_int_real : IsMetricNet 1 2 (Set.range (Int.cast : ℤ → ℝ)) :=
  isMetricNet_int_real.mono le_rfl (by norm_num)

/-- Negative witness: `ℤ ⊆ ℝ` is **not** a `(2, 1)`-metric net in `ℝ` (`dist 0 1 = 1 < 2`). -/
theorem not_isMetricNet_two_int_real : ¬ IsMetricNet 2 1 (Set.range (Int.cast : ℤ → ℝ)) := by
  intro h
  have hd : (2 : ℝ) ≤ dist (0 : ℝ) 1 := h.1 0 ⟨0, by norm_num⟩ 1 ⟨1, by norm_num⟩ (by norm_num)
  rw [Real.dist_eq] at hd; norm_num at hd

private lemma range_int_inter_closedBall_zero_eq (R : ℝ) :
    Set.range (Int.cast : ℤ → ℝ) ∩ Metric.closedBall (0 : ℝ) R =
      (Int.cast : ℤ → ℝ) '' (Finset.Icc (-⌊R⌋) ⌊R⌋ : Set ℤ) := by
  ext x; constructor
  · rintro ⟨⟨k, rfl⟩, hx⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx
    refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr hx.2⟩), rfl⟩
    exact neg_le.mp (Int.le_floor.mpr (by exact_mod_cast (by linarith : (-k : ℝ) ≤ R)))
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    refine ⟨⟨k, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    have h2 : ((-k : ℤ) : ℝ) ≤ R :=
      (Int.cast_le.mpr (by omega : (-k : ℤ) ≤ ⌊R⌋)).trans (Int.floor_le R)
    push_cast at h2; exact ⟨by linarith, (Int.cast_le.mpr hk.2).trans (Int.floor_le R)⟩

/-- For every `R : ℝ`, `ℤ ∩ closedBall (0 : ℝ) R` is finite. -/
theorem finite_range_int_inter_closedBall_zero (R : ℝ) :
    (Set.range (Int.cast : ℤ → ℝ) ∩ Metric.closedBall (0 : ℝ) R).Finite := by
  rw [range_int_inter_closedBall_zero_eq R]
  exact (Finset.Icc (-⌊R⌋) ⌊R⌋).finite_toSet.image _

/-- Exact lattice count inside `closedBall (0 : ℝ) R` for `0 ≤ R`: `2 * ⌊R⌋₊ + 1`. -/
theorem ncard_range_int_inter_closedBall_zero {R : ℝ} (hR : 0 ≤ R) :
    (Set.range (Int.cast : ℤ → ℝ) ∩ Metric.closedBall (0 : ℝ) R).ncard = 2 * ⌊R⌋₊ + 1 := by
  rw [range_int_inter_closedBall_zero_eq R,
    Set.ncard_image_of_injective _ Int.cast_injective, Set.ncard_coe_finset, Int.card_Icc]
  have hfl : (⌊R⌋ : ℤ) = (⌊R⌋₊ : ℤ) := Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hR, by push_cast; exact Nat.lt_floor_add_one R⟩
  omega

/-- Explicit product-region integer net `(Set.univ.pi fun _ : Fin 2 ↦ ℤ) ×ˢ ℤ` in
`(Fin 2 → ℝ) × ℝ`. -/
def realProdIntNet : Set ((Fin 2 → ℝ) × ℝ) :=
  (Set.univ.pi fun _ : Fin 2 ↦ Set.range (Int.cast : ℤ → ℝ)) ×ˢ Set.range (Int.cast : ℤ → ℝ)

theorem realProdIntNet_def :
    realProdIntNet =
      (Set.univ.pi fun _ : Fin 2 ↦ Set.range (Int.cast : ℤ → ℝ)) ×ˢ
        Set.range (Int.cast : ℤ → ℝ) := rfl

@[simp, grind =] theorem mem_realProdIntNet_iff {x : (Fin 2 → ℝ) × ℝ} :
    x ∈ realProdIntNet ↔
      (∀ i : Fin 2, ∃ k : ℤ, (k : ℝ) = x.1 i) ∧ ∃ k : ℤ, (k : ℝ) = x.2 := by
  simp [realProdIntNet, Set.mem_pi, Set.mem_range]

/-- `realProdIntNet` is a `(1, 1)`-metric net in `(Fin 2 → ℝ) × ℝ`. -/
theorem isMetricNet_realProdIntNet : IsMetricNet 1 1 realProdIntNet := by
  simpa only [realProdIntNet, max_self] using
    IsMetricNet.productRegion (ι := Fin 2) (Or.inl zero_le_one)
      (fun _ ↦ isMetricNet_int_real) isMetricNet_int_real

/-- `realProdIntNet` is a `(1, 2)`-metric net in `(Fin 2 → ℝ) × ℝ`. -/
theorem isMetricNet_one_two_realProdIntNet : IsMetricNet 1 2 realProdIntNet :=
  isMetricNet_realProdIntNet.mono le_rfl (by norm_num)

/-- For every `R : ℝ`, `realProdIntNet ∩ closedBall 0 R` is finite. -/
theorem finite_realProdIntNet_inter_closedBall_zero (R : ℝ) :
    (realProdIntNet ∩ Metric.closedBall (0 : (Fin 2 → ℝ) × ℝ) R).Finite :=
  (finite_and_ncard_productRegion_inter_closedBall_le
    (f := (0 : Fin 2 → ℝ)) (b := (0 : ℝ)) (R := R)
    (fun _ ↦ finite_range_int_inter_closedBall_zero R)
    (finite_range_int_inter_closedBall_zero R) (fun _ ↦ le_rfl) le_rfl).1

/-- Exact counting formula for `realProdIntNet` inside `closedBall 0 R` (`0 ≤ R`):
cardinality equals `(2 * ⌊R⌋₊ + 1) ^ 3`. -/
theorem ncard_realProdIntNet_inter_closedBall_zero {R : ℝ} (hR : 0 ≤ R) :
    (realProdIntNet ∩ Metric.closedBall (0 : (Fin 2 → ℝ) × ℝ) R).ncard =
      (2 * ⌊R⌋₊ + 1) ^ 3 := by
  have hzero : (0 : (Fin 2 → ℝ) × ℝ) = ((0 : Fin 2 → ℝ), (0 : ℝ)) := rfl
  rw [hzero, realProdIntNet, ncard_productRegion_inter_closedBall]
  simp only [Pi.zero_apply, ncard_range_int_inter_closedBall_zero hR, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- Vertical geodesic integer lattice `{a + i e^k | k ∈ ℤ}` in `ℍ`. -/
noncomputable def verticalExpLattice (a : ℝ) : Set ℍ :=
  Set.range fun k : ℤ ↦ UpperHalfPlane.mk ⟨a, Real.exp (k : ℝ)⟩ (Real.exp_pos (k : ℝ))

theorem verticalExpLattice_def (a : ℝ) :
    verticalExpLattice a =
      Set.range fun k : ℤ ↦ UpperHalfPlane.mk ⟨a, Real.exp (k : ℝ)⟩ (Real.exp_pos (k : ℝ)) := rfl

@[simp, grind =] theorem mem_verticalExpLattice_iff {a : ℝ} {z : ℍ} :
    z ∈ verticalExpLattice a ↔
      ∃ k : ℤ, UpperHalfPlane.mk ⟨a, Real.exp (k : ℝ)⟩ (Real.exp_pos (k : ℝ)) = z := Iff.rfl

/-- Positive hyperbolic witness: `verticalExpLattice a` is `1`-separated in `ℍ`. -/
theorem isMetricNetSeparated_verticalExpLattice (a : ℝ) :
    IsMetricNetSeparated 1 (verticalExpLattice a) := by
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hne (by subst hEq; rfl)
  let z₁ : ℍ := UpperHalfPlane.mk ⟨a, Real.exp (k₁ : ℝ)⟩ (Real.exp_pos _)
  let z₂ : ℍ := UpperHalfPlane.mk ⟨a, Real.exp (k₂ : ℝ)⟩ (Real.exp_pos _)
  have hdist : dist z₁ z₂ = |(k₁ : ℝ) - (k₂ : ℝ)| := by
    rw [UpperHalfPlane.dist_of_re_eq (z := z₁) (w := z₂) rfl, Real.dist_eq]
    simp [z₁, z₂, Real.log_exp]
  change (1 : ℝ) ≤ dist z₁ z₂; rw [hdist]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk_ne)

/-- Negative hyperbolic sharpness witness: `verticalExpLattice a` is **not** `2`-separated in `ℍ`.
-/
theorem not_isMetricNetSeparated_two_verticalExpLattice (a : ℝ) :
    ¬ IsMetricNetSeparated 2 (verticalExpLattice a) := by
  intro h
  let z₀ : ℍ := UpperHalfPlane.mk ⟨a, Real.exp (0 : ℝ)⟩ (Real.exp_pos _)
  let z₁ : ℍ := UpperHalfPlane.mk ⟨a, Real.exp (1 : ℝ)⟩ (Real.exp_pos _)
  have hne : z₀ ≠ z₁ := fun hEq ↦ by
    have h01 : (0 : ℝ) = 1 := Real.exp_injective (congrArg UpperHalfPlane.im hEq)
    norm_num at h01
  have hd : (2 : ℝ) ≤ dist z₀ z₁ := h z₀ ⟨0, by simp [z₀]⟩ z₁ ⟨1, by simp [z₁]⟩ hne
  have hdist : dist z₀ z₁ = 1 := by
    rw [UpperHalfPlane.dist_of_re_eq (z := z₀) (w := z₁) rfl, Real.dist_eq]
    simp [z₀, z₁, Real.log_exp]
  linarith

end ConcreteWitnesses

end Dynamics
