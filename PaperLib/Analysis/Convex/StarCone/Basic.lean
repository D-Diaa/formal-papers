module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Constructions
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.MetricSpace.Bounded

/-!
# $\ell^1$ Geometry, Orthants, Expansions, and Inward Shrinkages

Foundational $\ell^1$ geometry on $\mathbb{R}^\iota$ and the nonnegative orthant
$\mathbb{R}_+^\iota$ for a finite index type $\iota$:

1. **$\ell^1$ norm, metric, and balls**: `PaperLib.StarCone.l1Norm`, `PaperLib.StarCone.l1Dist`,
   `PaperLib.StarCone.l1Ball`, and `PaperLib.StarCone.l1ClosedBall`, with equivalence to the
   ambient supremum norm, convexity, continuity, and topological properties.
2. **Nonnegative and positive orthants**: `PaperLib.StarCone.nonnegOrthant` and
   `PaperLib.StarCone.posOrthant`, convexity, closedness/openness, and exact coordinate criteria
   for open $\ell^1$ balls inside the orthant.
3. **$\ell^1$ expansions and inward shrinkages**: general ambient expansion
   `PaperLib.StarCone.l1NbhdIn`, orthant expansion `PaperLib.StarCone.l1Nbhd`, relative-orthant
   inward shrinkage `PaperLib.StarCone.l1Shrink`, and ambient inward shrinkage
   `PaperLib.StarCone.l1InteriorShrink`, together with exact comparison identities, closedness,
   convexity, and segment preservation inside ambient shrinkages.

## Main declarations

* `PaperLib.StarCone.l1Norm`, `PaperLib.StarCone.l1Norm_def`, `PaperLib.StarCone.norm_le_l1Norm`,
  `PaperLib.StarCone.l1Norm_le_card_mul_norm`, `PaperLib.StarCone.continuous_l1Norm`,
  `PaperLib.StarCone.convexOn_l1Norm`.
* `PaperLib.StarCone.l1Dist`, `PaperLib.StarCone.l1Dist_def`, `PaperLib.StarCone.l1Dist_triangle`,
  `PaperLib.StarCone.dist_le_l1Dist`, `PaperLib.StarCone.l1Dist_le_card_mul_dist`,
  `PaperLib.StarCone.l1Dist_smul_convex`, `PaperLib.StarCone.continuous_l1Dist`.
* `PaperLib.StarCone.l1Ball`, `PaperLib.StarCone.l1ClosedBall`, `PaperLib.StarCone.isOpen_l1Ball`,
  `PaperLib.StarCone.isClosed_l1ClosedBall`, `PaperLib.StarCone.convex_l1Ball`,
  `PaperLib.StarCone.convex_l1ClosedBall`, `PaperLib.StarCone.l1Ball_subset_metricBall`,
  `PaperLib.StarCone.metricBall_subset_l1Ball`.
* `PaperLib.StarCone.nonnegOrthant`, `PaperLib.StarCone.posOrthant`,
  `PaperLib.StarCone.l1Ball_subset_posOrthant`,
  `PaperLib.StarCone.le_coord_of_l1Ball_subset_nonnegOrthant`.
* `PaperLib.StarCone.l1NbhdIn`, `PaperLib.StarCone.l1Nbhd`, `PaperLib.StarCone.l1Shrink`,
  `PaperLib.StarCone.l1InteriorShrink`, `PaperLib.StarCone.l1InteriorShrink_subset_l1Shrink`,
  `PaperLib.StarCone.l1InteriorShrink_eq_l1Shrink_inter`, `PaperLib.StarCone.l1Nbhd_exists_dist_lt`,
  `PaperLib.StarCone.isClosed_l1InteriorShrink`, `PaperLib.StarCone.isClosed_l1Shrink`,
  `PaperLib.StarCone.convex_l1NbhdIn`, `PaperLib.StarCone.convex_l1InteriorShrink`,
  `PaperLib.StarCone.segment_subset_l1InteriorShrink_of_l1Ball_subset`.
-/

public section

namespace PaperLib.StarCone

/-! ### 1. $\ell^1$ Norm, Metric, and Balls -/

section L1Geometry

variable {ι : Type*} [Fintype ι]

/-- The $\ell^1$ norm $\sum_{i \in \iota} |x_i|$ on $\mathbb{R}^\iota$. -/
@[expose]
def l1Norm (x : ι → ℝ) : ℝ := ∑ i, |x i|

/-- Definitional expansion of `PaperLib.StarCone.l1Norm`. -/
theorem l1Norm_def (x : ι → ℝ) : l1Norm x = ∑ i, |x i| := rfl

@[simp, grind =]
theorem l1Norm_zero : l1Norm (0 : ι → ℝ) = 0 := by
  simp [l1Norm]

/-- Nonnegativity of `PaperLib.StarCone.l1Norm`. -/
theorem l1Norm_nonneg (x : ι → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem l1Norm_neg (x : ι → ℝ) : l1Norm (-x) = l1Norm x := by
  simp [l1Norm]

@[simp, grind =]
theorem l1Norm_smul (c : ℝ) (x : ι → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `PaperLib.StarCone.l1Norm`. -/
theorem l1Norm_add_le (x y : ι → ℝ) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Difference triangle inequality for `PaperLib.StarCone.l1Norm`. -/
theorem l1Norm_sub_le (x y : ι → ℝ) : l1Norm (x - y) ≤ l1Norm x + l1Norm y := by
  simpa only [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le x (-y)

/-- Each coordinate magnitude is bounded by the $\ell^1$ norm. -/
theorem abs_apply_le_l1Norm (x : ι → ℝ) (i : ι) : |x i| ≤ l1Norm x :=
  Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

@[simp, grind =]
theorem l1Norm_eq_zero_iff (x : ι → ℝ) : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  constructor
  · intro h
    ext i
    exact abs_eq_zero.mp (h i (Finset.mem_univ i))
  · rintro rfl i _
    simp

/-- Positivity characterization of `PaperLib.StarCone.l1Norm`. -/
theorem l1Norm_pos_iff (x : ι → ℝ) : 0 < l1Norm x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ hx
    exact hne (by rw [hx, l1Norm_zero])
  · intro hx
    exact ⟨l1Norm_nonneg x, fun h ↦ hx ((l1Norm_eq_zero_iff x).mp h.symm)⟩

/-- The ambient supremum norm on `ι → ℝ` is bounded above by the $\ell^1$ norm. -/
theorem norm_le_l1Norm (x : ι → ℝ) : ‖x‖ ≤ l1Norm x := by
  rw [pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)]
  intro i
  simpa only [Real.norm_eq_abs] using abs_apply_le_l1Norm x i

/-- The $\ell^1$ norm on `ι → ℝ` is bounded above by `Fintype.card ι` times the supremum norm. -/
theorem l1Norm_le_card_mul_norm (x : ι → ℝ) :
    l1Norm x ≤ (Fintype.card ι : ℝ) * ‖x‖ := by
  rw [l1Norm_def]
  calc
    ∑ i : ι, |x i| ≤ ∑ _i : ι, ‖x‖ :=
      Finset.sum_le_sum fun i _ ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    _ = (Fintype.card ι : ℝ) * ‖x‖ := by simp

/-- Continuity of `PaperLib.StarCone.l1Norm` on `ι → ℝ`. -/
theorem continuous_l1Norm : Continuous (l1Norm : (ι → ℝ) → ℝ) := by
  unfold l1Norm
  fun_prop

/-- Convexity of `PaperLib.StarCone.l1Norm` on all of `ι → ℝ`. -/
theorem convexOn_l1Norm : ConvexOn ℝ (Set.univ : Set (ι → ℝ)) (l1Norm : (ι → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (l1Norm_add_le _ _).trans_eq ?_⟩
  rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  rfl

/-- The $\ell^1$ distance $\sum_{i \in \iota} |x_i - y_i|$ on $\mathbb{R}^\iota$. -/
@[expose]
def l1Dist (x y : ι → ℝ) : ℝ := l1Norm (x - y)

/-- Definitional expansion of `PaperLib.StarCone.l1Dist`. -/
theorem l1Dist_def (x y : ι → ℝ) : l1Dist x y = l1Norm (x - y) := rfl

/-- Coordinate-sum formula for `PaperLib.StarCone.l1Dist`. -/
theorem l1Dist_eq_sum (x y : ι → ℝ) : l1Dist x y = ∑ i, |x i - y i| := rfl

@[simp, grind =]
theorem l1Dist_self (x : ι → ℝ) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- Nonnegativity of `PaperLib.StarCone.l1Dist`. -/
theorem l1Dist_nonneg (x y : ι → ℝ) : 0 ≤ l1Dist x y :=
  l1Norm_nonneg (x - y)

/-- Symmetry of `PaperLib.StarCone.l1Dist`. -/
theorem l1Dist_comm (x y : ι → ℝ) : l1Dist x y = l1Dist y x := by
  rw [l1Dist_def, l1Dist_def, ← l1Norm_neg, neg_sub]

/-- Triangle inequality for `PaperLib.StarCone.l1Dist`. -/
theorem l1Dist_triangle (x y z : ι → ℝ) : l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  rw [l1Dist_def, l1Dist_def, l1Dist_def, show x - z = (x - y) + (y - z) by abel]
  exact l1Norm_add_le (x - y) (y - z)

@[simp, grind =]
theorem l1Dist_eq_zero_iff (x y : ι → ℝ) : l1Dist x y = 0 ↔ x = y := by
  rw [l1Dist_def, l1Norm_eq_zero_iff, sub_eq_zero]

/-- Each coordinate difference is bounded by the $\ell^1$ distance. -/
theorem abs_sub_le_l1Dist (x y : ι → ℝ) (i : ι) : |x i - y i| ≤ l1Dist x y :=
  abs_apply_le_l1Norm (x - y) i

/-- The ambient supremum distance on `ι → ℝ` is bounded above by the $\ell^1$ distance. -/
theorem dist_le_l1Dist (x y : ι → ℝ) : dist x y ≤ l1Dist x y := by
  rw [dist_eq_norm, l1Dist_def]
  exact norm_le_l1Norm (x - y)

/-- The $\ell^1$ distance is bounded above by `Fintype.card ι` times the supremum distance. -/
theorem l1Dist_le_card_mul_dist (x y : ι → ℝ) :
    l1Dist x y ≤ (Fintype.card ι : ℝ) * dist x y := by
  rw [dist_eq_norm, l1Dist_def]
  exact l1Norm_le_card_mul_norm (x - y)

/-- Right translation invariance of `PaperLib.StarCone.l1Dist`. -/
theorem l1Dist_add_right (x y z : ι → ℝ) : l1Dist (x + z) (y + z) = l1Dist x y := by
  rw [l1Dist_def, l1Dist_def, add_sub_add_right_eq_sub]

/-- Left translation invariance of `PaperLib.StarCone.l1Dist`. -/
theorem l1Dist_add_left (x y z : ι → ℝ) : l1Dist (z + x) (z + y) = l1Dist x y := by
  rw [l1Dist_def, l1Dist_def, add_sub_add_left_eq_sub]

/-- Exact $\ell^1$ distance from a point on `(1 - t) • x + t • y` to `x`. -/
theorem l1Dist_smul_convex (x y : ι → ℝ) (t : ℝ) :
    l1Dist ((1 - t) • x + t • y) x = |t| * l1Dist y x := by
  have h : (1 - t) • x + t • y - x = t • (y - x) := by ext i; simp; ring
  rw [l1Dist_def, h, l1Norm_smul, l1Dist_def]

/-- Exact $\ell^1$ distance from a point on `(1 - t) • x + t • y` to `y`. -/
theorem l1Dist_smul_convex_right (x y : ι → ℝ) (t : ℝ) :
    l1Dist ((1 - t) • x + t • y) y = |1 - t| * l1Dist x y := by
  have h : (1 - t) • x + t • y - y = (1 - t) • (x - y) := by ext i; simp; ring
  rw [l1Dist_def, h, l1Norm_smul, l1Dist_def]

/-- Joint continuity of `PaperLib.StarCone.l1Dist` on `(ι → ℝ) × (ι → ℝ)`. -/
theorem continuous_l1Dist :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ l1Dist p.1 p.2) := by
  change Continuous (fun p : (ι → ℝ) × (ι → ℝ) ↦ l1Norm (p.1 - p.2))
  exact continuous_l1Norm.comp (continuous_fst.sub continuous_snd)

private lemma l1Dist_convexComb_le {x y z : ι → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    l1Dist x (a • y + b • z) ≤ a * l1Dist x y + b * l1Dist x z := by
  rw [l1Dist_def]
  have hsub : x - (a • y + b • z) = a • (x - y) + b • (x - z) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : x i = (a + b) * x i := by rw [hab, one_mul]
    linarith
  rw [hsub]
  calc
    l1Norm (a • (x - y) + b • (x - z))
        ≤ l1Norm (a • (x - y)) + l1Norm (b • (x - z)) := l1Norm_add_le _ _
    _ = a * l1Dist x y + b * l1Dist x z := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb, l1Dist_def, l1Dist_def]

/-- The open $\ell^1$ ball of radius `r` centered at `x`. -/
@[expose]
def l1Ball (x : ι → ℝ) (r : ℝ) : Set (ι → ℝ) := {y | l1Dist x y < r}

/-- Definitional expansion of `PaperLib.StarCone.l1Ball`. -/
theorem l1Ball_def (x : ι → ℝ) (r : ℝ) : l1Ball x r = {y | l1Dist x y < r} := rfl

@[simp, grind =]
theorem mem_l1Ball {x y : ι → ℝ} {r : ℝ} : y ∈ l1Ball x r ↔ l1Dist x y < r := Iff.rfl

/-- The closed $\ell^1$ ball of radius `r` centered at `x`. -/
@[expose]
def l1ClosedBall (x : ι → ℝ) (r : ℝ) : Set (ι → ℝ) := {y | l1Dist x y ≤ r}

/-- Definitional expansion of `PaperLib.StarCone.l1ClosedBall`. -/
theorem l1ClosedBall_def (x : ι → ℝ) (r : ℝ) : l1ClosedBall x r = {y | l1Dist x y ≤ r} := rfl

@[simp, grind =]
theorem mem_l1ClosedBall {x y : ι → ℝ} {r : ℝ} : y ∈ l1ClosedBall x r ↔ l1Dist x y ≤ r := Iff.rfl

/-- The center belongs to any open $\ell^1$ ball of positive radius. -/
theorem mem_l1Ball_self {x : ι → ℝ} {r : ℝ} (hr : 0 < r) : x ∈ l1Ball x r := by
  simpa only [mem_l1Ball, l1Dist_self] using hr

/-- The center belongs to any closed $\ell^1$ ball of nonnegative radius. -/
theorem mem_l1ClosedBall_self {x : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) : x ∈ l1ClosedBall x r := by
  simpa only [mem_l1ClosedBall, l1Dist_self] using hr

/-- Every open $\ell^1$ ball is contained in the closed $\ell^1$ ball of the same radius. -/
theorem l1Ball_subset_l1ClosedBall (x : ι → ℝ) (r : ℝ) : l1Ball x r ⊆ l1ClosedBall x r :=
  fun _ hy ↦ mem_l1ClosedBall.mpr (le_of_lt (mem_l1Ball.mp hy))

/-- Monotonicity of `PaperLib.StarCone.l1Ball` in the radius. -/
theorem l1Ball_subset_l1Ball {x : ι → ℝ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    l1Ball x r₁ ⊆ l1Ball x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy h

/-- Monotonicity of `PaperLib.StarCone.l1ClosedBall` in the radius. -/
theorem l1ClosedBall_subset_l1ClosedBall {x : ι → ℝ} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    l1ClosedBall x r₁ ⊆ l1ClosedBall x r₂ :=
  fun _ hy ↦ le_trans hy h

/-- Triangle-inequality inclusion between open $\ell^1$ balls. -/
theorem l1Ball_subset_l1Ball_of_dist_add_le {x y : ι → ℝ} {r₁ r₂ : ℝ}
    (h : l1Dist x y + r₁ ≤ r₂) : l1Ball y r₁ ⊆ l1Ball x r₂ := fun z hz ↦ by
  have htri := l1Dist_triangle x y z
  rw [mem_l1Ball] at hz ⊢
  linarith

/-- Every open $\ell^1$ ball is open in the ambient product topology on `ι → ℝ`. -/
theorem isOpen_l1Ball (x : ι → ℝ) (r : ℝ) : IsOpen (l1Ball x r) :=
  isOpen_lt (continuous_l1Dist.comp (continuous_const.prodMk continuous_id)) continuous_const

/-- Every closed $\ell^1$ ball is closed in the ambient product topology on `ι → ℝ`. -/
theorem isClosed_l1ClosedBall (x : ι → ℝ) (r : ℝ) : IsClosed (l1ClosedBall x r) :=
  isClosed_le (continuous_l1Dist.comp (continuous_const.prodMk continuous_id)) continuous_const

/-- Every open $\ell^1$ ball is convex. -/
theorem convex_l1Ball (x : ι → ℝ) (r : ℝ) : Convex ℝ (l1Ball x r) := by
  intro y hy z hz a b ha hb hab
  rw [mem_l1Ball] at hy hz ⊢
  refine lt_of_le_of_lt (l1Dist_convexComb_le ha hb hab) ?_
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using hz
  · have hlt : a * l1Dist x y + b * l1Dist x z < a * r + b * r :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hy ha')
        (mul_le_mul_of_nonneg_left (le_of_lt hz) hb)
    linarith [show a * r + b * r = r by rw [← add_mul, hab, one_mul]]

/-- Every closed $\ell^1$ ball is convex. -/
theorem convex_l1ClosedBall (x : ι → ℝ) (r : ℝ) : Convex ℝ (l1ClosedBall x r) := by
  intro y hy z hz a b ha hb hab
  rw [mem_l1ClosedBall] at hy hz ⊢
  calc
    l1Dist x (a • y + b • z) ≤ a * l1Dist x y + b * l1Dist x z :=
      l1Dist_convexComb_le ha hb hab
    _ ≤ a * r + b * r :=
      add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Every open $\ell^1$ ball is contained in the open supremum-metric ball of the same radius. -/
theorem l1Ball_subset_metricBall (x : ι → ℝ) (r : ℝ) : l1Ball x r ⊆ Metric.ball x r := fun y hy ↦ by
  rw [Metric.mem_ball, dist_comm]
  exact lt_of_le_of_lt (dist_le_l1Dist x y) hy

/-- Every open $\ell^1$ ball of positive radius contains a concentric supremum-metric ball. -/
theorem metricBall_subset_l1Ball (x : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.ball x (r / ((Fintype.card ι : ℝ) + 1)) ⊆ l1Ball x r := fun y hy ↦ by
  rw [Metric.mem_ball, dist_comm] at hy
  rw [mem_l1Ball]
  have hden : 0 < (Fintype.card ι : ℝ) + 1 := by positivity
  calc
    l1Dist x y ≤ (Fintype.card ι : ℝ) * dist x y := l1Dist_le_card_mul_dist x y
    _ ≤ (Fintype.card ι : ℝ) * (r / ((Fintype.card ι : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg _)
    _ < ((Fintype.card ι : ℝ) + 1) * (r / ((Fintype.card ι : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hr hden)
    _ = r := mul_div_cancel₀ r hden.ne'

/-- Every open $\ell^1$ ball of positive radius is a neighborhood of its center. -/
theorem l1Ball_mem_nhds (x : ι → ℝ) {r : ℝ} (hr : 0 < r) : l1Ball x r ∈ nhds x :=
  (isOpen_l1Ball x r).mem_nhds (mem_l1Ball_self hr)

/-- Any open $\ell^1$ ball contained in `D` is contained in `interior D`. -/
theorem l1Ball_subset_interior {D : Set (ι → ℝ)} {x : ι → ℝ} {r : ℝ}
    (h : l1Ball x r ⊆ D) : l1Ball x r ⊆ interior D :=
  interior_maximal h (isOpen_l1Ball x r)

/-- If an open $\ell^1$ ball of positive radius around `x` lies in `D`, then `x ∈ interior D`. -/
theorem mem_interior_of_l1Ball_subset {D : Set (ι → ℝ)} {x : ι → ℝ} {r : ℝ}
    (hr : 0 < r) (h : l1Ball x r ⊆ D) : x ∈ interior D :=
  l1Ball_subset_interior h (mem_l1Ball_self hr)

/-- Every closed $\ell^1$ ball is bounded in the ambient supremum metric. -/
theorem isBounded_l1ClosedBall (x : ι → ℝ) (r : ℝ) : Bornology.IsBounded (l1ClosedBall x r) := by
  refine (Metric.isBounded_closedBall (x := x) (r := r)).subset fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_comm]
  exact le_trans (dist_le_l1Dist x y) hy

end L1Geometry

/-! ### 2. Nonnegative and Positive Orthants -/

section Orthants

/-- The closed nonnegative orthant $\{x \in \mathbb{R}^\iota : \forall i,\, 0 \le x_i\}$. -/
@[expose]
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional expansion of `PaperLib.StarCone.nonnegOrthant`. -/
theorem nonnegOrthant_def (ι : Type*) : nonnegOrthant ι = {x | ∀ i, 0 ≤ x i} := rfl

@[simp, grind =]
theorem mem_nonnegOrthant {ι : Type*} {x : ι → ℝ} :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The open positive orthant $\{x \in \mathbb{R}^\iota : \forall i,\, 0 < x_i\}$. -/
@[expose]
def posOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 < x i}

/-- Definitional expansion of `PaperLib.StarCone.posOrthant`. -/
theorem posOrthant_def (ι : Type*) : posOrthant ι = {x | ∀ i, 0 < x i} := rfl

@[simp, grind =]
theorem mem_posOrthant {ι : Type*} {x : ι → ℝ} :
    x ∈ posOrthant ι ↔ ∀ i, 0 < x i := Iff.rfl

/-- The open positive orthant is contained in the closed nonnegative orthant. -/
theorem posOrthant_subset_nonnegOrthant (ι : Type*) : posOrthant ι ⊆ nonnegOrthant ι :=
  fun _ hx i ↦ le_of_lt (hx i)

/-- The origin lies in the nonnegative orthant. -/
theorem zero_mem_nonnegOrthant (ι : Type*) : (0 : ι → ℝ) ∈ nonnegOrthant ι :=
  fun _ ↦ le_rfl

/-- The nonnegative orthant is convex. -/
theorem convex_nonnegOrthant (ι : Type*) : Convex ℝ (nonnegOrthant ι) := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The positive orthant is convex. -/
theorem convex_posOrthant (ι : Type*) : Convex ℝ (posOrthant ι) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (le_of_lt (hy i)))

/-- The nonnegative orthant is closed in the product topology. -/
theorem isClosed_nonnegOrthant (ι : Type*) : IsClosed (nonnegOrthant ι) := by
  have h : nonnegOrthant ι = ⋂ i : ι, {x : ι → ℝ | 0 ≤ x i} := by ext x; simp
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- On a finite index type, the positive orthant is open in the product topology. -/
theorem isOpen_posOrthant (ι : Type*) [Finite ι] : IsOpen (posOrthant ι) := by
  have h : posOrthant ι = ⋂ i : ι, {x : ι → ℝ | 0 < x i} := by ext x; simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

/-- If every coordinate of `x` is at least `r`, then `l1Ball x r ⊆ posOrthant ι`. -/
theorem l1Ball_subset_posOrthant {ι : Type*} [Fintype ι] {x : ι → ℝ} {r : ℝ}
    (h : ∀ i, r ≤ x i) : l1Ball x r ⊆ posOrthant ι := fun y hy i ↦ by
  have h1 : |x i - y i| < r := lt_of_le_of_lt (abs_sub_le_l1Dist x y i) hy
  have h2 : x i - y i < r := lt_of_le_of_lt (le_abs_self _) h1
  linarith [h i]

/-- If every coordinate of `x` is at least `r`, then `l1ClosedBall x r ⊆ nonnegOrthant ι`. -/
theorem l1ClosedBall_subset_nonnegOrthant {ι : Type*} [Fintype ι] {x : ι → ℝ} {r : ℝ}
    (h : ∀ i, r ≤ x i) : l1ClosedBall x r ⊆ nonnegOrthant ι := fun y hy i ↦ by
  have h1 : |x i - y i| ≤ r := le_trans (abs_sub_le_l1Dist x y i) hy
  have h2 : x i - y i ≤ r := le_trans (le_abs_self _) h1
  linarith [h i]

/-- Conversely, if an open $\ell^1$ ball of positive radius `r` centered at `x` lies in the
nonnegative orthant, then every coordinate of `x` is at least `r`. -/
theorem le_coord_of_l1Ball_subset_nonnegOrthant {ι : Type*} [Fintype ι] {x : ι → ℝ} {r : ℝ}
    (hr : 0 < r) (h : l1Ball x r ⊆ nonnegOrthant ι) (i : ι) : r ≤ x i := by
  classical
  by_contra hlt
  push Not at hlt
  have hxi : 0 ≤ x i := h (mem_l1Ball_self hr) i
  let t : ℝ := (x i + r) / 2
  let y : ι → ℝ := Function.update x i (x i - t)
  have hy_ball : y ∈ l1Ball x r := by
    rw [mem_l1Ball, l1Dist_eq_sum]
    have hsum : ∑ j : ι, |x j - y j| = |x i - y i| :=
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [y, hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    rw [hsum, show x i - y i = t by simp [y], abs_of_pos (by dsimp [t]; linarith)]
    dsimp [t]
    linarith
  have hy_nn : 0 ≤ y i := h hy_ball i
  have hyi_val : y i = (x i - r) / 2 := by simp only [y, Function.update_self, t]; ring
  linarith

end Orthants

/-! ### 3. $\ell^1$ Expansions and Inward Shrinkages -/

section NbhdAndShrink

variable {ι : Type*} [Fintype ι]

/-- The open $\ell^1$ $\delta$-neighborhood of `D` intersected with an ambient set `A`. -/
@[expose]
def l1NbhdIn (A D : Set (ι → ℝ)) (δ : ℝ) : Set (ι → ℝ) :=
  {x ∈ A | ∃ y ∈ D, l1Dist x y < δ}

/-- Definitional expansion of `PaperLib.StarCone.l1NbhdIn`. -/
theorem l1NbhdIn_def (A D : Set (ι → ℝ)) (δ : ℝ) :
    l1NbhdIn A D δ = {x ∈ A | ∃ y ∈ D, l1Dist x y < δ} := rfl

@[simp, grind =]
theorem mem_l1NbhdIn {A D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} :
    x ∈ l1NbhdIn A D δ ↔ x ∈ A ∧ ∃ y ∈ D, l1Dist x y < δ := Iff.rfl

/-- The orthant $\ell^1$ expansion $D_{+\delta} = \{x \in \mathbb{R}_+^\iota :
\exists y \in D,\, \|x - y\|_1 < \delta\}$. -/
@[expose]
def l1Nbhd (D : Set (ι → ℝ)) (δ : ℝ) : Set (ι → ℝ) :=
  l1NbhdIn (nonnegOrthant ι) D δ

/-- Definitional expansion of `PaperLib.StarCone.l1Nbhd`. -/
theorem l1Nbhd_def (D : Set (ι → ℝ)) (δ : ℝ) :
    l1Nbhd D δ = l1NbhdIn (nonnegOrthant ι) D δ := rfl

@[simp, grind =]
theorem mem_l1Nbhd {D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} :
    x ∈ l1Nbhd D δ ↔ x ∈ nonnegOrthant ι ∧ ∃ y ∈ D, l1Dist x y < δ := Iff.rfl

/-- The relative-orthant inward $\ell^1$ shrinkage
$D_{-\delta} = \{x \in D : \forall y \in \mathbb{R}_+^\iota \setminus D,\,
\|x - y\|_1 \ge \delta\}$. -/
@[expose]
def l1Shrink (D : Set (ι → ℝ)) (δ : ℝ) : Set (ι → ℝ) :=
  {x ∈ D | ∀ y ∈ nonnegOrthant ι \ D, δ ≤ l1Dist x y}

/-- Definitional expansion of `PaperLib.StarCone.l1Shrink`. -/
theorem l1Shrink_def (D : Set (ι → ℝ)) (δ : ℝ) :
    l1Shrink D δ = {x ∈ D | ∀ y ∈ nonnegOrthant ι \ D, δ ≤ l1Dist x y} := rfl

@[simp, grind =]
theorem mem_l1Shrink {D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} :
    x ∈ l1Shrink D δ ↔ x ∈ D ∧ ∀ y ∈ nonnegOrthant ι \ D, δ ≤ l1Dist x y := Iff.rfl

/-- The ambient $\mathbb{R}^\iota$ inward $\ell^1$ shrinkage
$\{x \in D : B_1(x, \delta) \subseteq D\}$. -/
@[expose]
def l1InteriorShrink (D : Set (ι → ℝ)) (δ : ℝ) : Set (ι → ℝ) :=
  {x ∈ D | l1Ball x δ ⊆ D}

/-- Definitional expansion of `PaperLib.StarCone.l1InteriorShrink`. -/
theorem l1InteriorShrink_def (D : Set (ι → ℝ)) (δ : ℝ) :
    l1InteriorShrink D δ = {x ∈ D | l1Ball x δ ⊆ D} := rfl

@[simp, grind =]
theorem mem_l1InteriorShrink {D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} :
    x ∈ l1InteriorShrink D δ ↔ x ∈ D ∧ l1Ball x δ ⊆ D := Iff.rfl

/-- Complement-distance characterization of `PaperLib.StarCone.l1InteriorShrink`. -/
theorem mem_l1InteriorShrink_iff_forall_notMem {D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} :
    x ∈ l1InteriorShrink D δ ↔ x ∈ D ∧ ∀ y ∉ D, δ ≤ l1Dist x y := by
  constructor
  · rintro ⟨hx, hball⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact hy (hball hlt)
  · rintro ⟨hx, hdist⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_contra hyD
    exact not_lt_of_ge (hdist y hyD) hy

/-- Ambient inward shrinkage is always contained in relative-orthant inward shrinkage. -/
theorem l1InteriorShrink_subset_l1Shrink (D : Set (ι → ℝ)) (δ : ℝ) :
    l1InteriorShrink D δ ⊆ l1Shrink D δ := fun x hx ↦ by
  rw [mem_l1InteriorShrink_iff_forall_notMem] at hx
  exact ⟨hx.1, fun y hy ↦ hx.2 y hy.2⟩

/-- Relative-orthant inward shrinkage is contained in `D`. -/
theorem l1Shrink_subset_self (D : Set (ι → ℝ)) (δ : ℝ) : l1Shrink D δ ⊆ D :=
  fun _ hx ↦ hx.1

/-- Ambient inward shrinkage is contained in `D`. -/
theorem l1InteriorShrink_subset_self (D : Set (ι → ℝ)) (δ : ℝ) : l1InteriorShrink D δ ⊆ D :=
  fun _ hx ↦ hx.1

/-- For positive `δ`, the ambient inward shrinkage lies in `interior D`. -/
theorem l1InteriorShrink_subset_interior {D : Set (ι → ℝ)} {δ : ℝ} (hδ : 0 < δ) :
    l1InteriorShrink D δ ⊆ interior D :=
  fun _ hx ↦ mem_interior_of_l1Ball_subset hδ hx.2

/-- A point of `l1Shrink D δ` whose open $\ell^1$ $\delta$-ball stays inside the nonnegative
orthant lies in `l1InteriorShrink D δ`. -/
theorem mem_l1InteriorShrink_of_mem_l1Shrink {D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ}
    (hx : x ∈ l1Shrink D δ) (hball : l1Ball x δ ⊆ nonnegOrthant ι) :
    x ∈ l1InteriorShrink D δ := by
  refine ⟨hx.1, fun y hy ↦ ?_⟩
  by_contra hyD
  exact not_lt_of_ge (hx.2 y ⟨hball hy, hyD⟩) hy

/-- Exact comparison between `l1InteriorShrink` and `l1Shrink` for orthant subsets: when
`D ⊆ nonnegOrthant ι` and `0 < δ`, the ambient shrinkage equals the relative-orthant shrinkage
intersected with `{x | ∀ i, δ ≤ x i}`. -/
theorem l1InteriorShrink_eq_l1Shrink_inter {D : Set (ι → ℝ)} (hD : D ⊆ nonnegOrthant ι)
    {δ : ℝ} (hδ : 0 < δ) :
    l1InteriorShrink D δ = l1Shrink D δ ∩ {x | ∀ i, δ ≤ x i} := by
  ext x
  constructor
  · intro hx
    refine ⟨l1InteriorShrink_subset_l1Shrink D δ hx, fun i ↦ ?_⟩
    exact le_coord_of_l1Ball_subset_nonnegOrthant hδ (hx.2.trans hD) i
  · rintro ⟨hx, hcoord⟩
    exact mem_l1InteriorShrink_of_mem_l1Shrink hx
      ((l1Ball_subset_posOrthant hcoord).trans (posOrthant_subset_nonnegOrthant ι))

/-- Monotonicity of `PaperLib.StarCone.l1NbhdIn` in the radius. -/
theorem l1NbhdIn_mono_radius {A D : Set (ι → ℝ)} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    l1NbhdIn A D δ₁ ⊆ l1NbhdIn A D δ₂ :=
  fun _ ⟨hxA, y, hyD, hlt⟩ ↦ ⟨hxA, y, hyD, lt_of_lt_of_le hlt h⟩

/-- Monotonicity of `PaperLib.StarCone.l1Nbhd` in the radius. -/
theorem l1Nbhd_mono_radius {D : Set (ι → ℝ)} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    l1Nbhd D δ₁ ⊆ l1Nbhd D δ₂ :=
  l1NbhdIn_mono_radius h

/-- Monotonicity of `PaperLib.StarCone.l1NbhdIn` in the target set. -/
theorem l1NbhdIn_mono_set {A D₁ D₂ : Set (ι → ℝ)} (h : D₁ ⊆ D₂) (δ : ℝ) :
    l1NbhdIn A D₁ δ ⊆ l1NbhdIn A D₂ δ :=
  fun _ ⟨hxA, y, hy, hlt⟩ ↦ ⟨hxA, y, h hy, hlt⟩

/-- Monotonicity of `PaperLib.StarCone.l1Nbhd` in the target set. -/
theorem l1Nbhd_mono_set {D₁ D₂ : Set (ι → ℝ)} (h : D₁ ⊆ D₂) (δ : ℝ) :
    l1Nbhd D₁ δ ⊆ l1Nbhd D₂ δ :=
  l1NbhdIn_mono_set h δ

/-- For positive `δ`, `D ∩ A` is contained in `l1NbhdIn A D δ`. -/
theorem inter_subset_l1NbhdIn (A D : Set (ι → ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    D ∩ A ⊆ l1NbhdIn A D δ :=
  fun x ⟨hxD, hxA⟩ ↦ ⟨hxA, x, hxD, by simpa only [l1Dist_self] using hδ⟩

/-- For `D ⊆ nonnegOrthant ι` and positive `δ`, `D ⊆ l1Nbhd D δ`. -/
theorem subset_l1Nbhd {D : Set (ι → ℝ)} (hD : D ⊆ nonnegOrthant ι) {δ : ℝ} (hδ : 0 < δ) :
    D ⊆ l1Nbhd D δ :=
  fun x hx ↦ ⟨hD hx, x, hx, by simpa only [l1Dist_self] using hδ⟩

/-- Exact strict endpoint bound from `l1Nbhd D δ` to `D`: every point of $D_{+\delta}$ lies within
strict $\ell^1$ distance `< δ` of some point of `D`. -/
theorem l1Nbhd_exists_dist_lt {D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} (hx : x ∈ l1Nbhd D δ) :
    ∃ y ∈ D, l1Dist x y < δ :=
  hx.2

/-- Non-strict endpoint bound from `l1Nbhd D δ` to `D`. -/
theorem l1Nbhd_exists_dist_le {D : Set (ι → ℝ)} {δ : ℝ} {x : ι → ℝ} (hx : x ∈ l1Nbhd D δ) :
    ∃ y ∈ D, l1Dist x y ≤ δ :=
  let ⟨y, hy, hlt⟩ := hx.2
  ⟨y, hy, le_of_lt hlt⟩

/-- Antitonicity of `PaperLib.StarCone.l1Shrink` in the radius. -/
theorem l1Shrink_antitone_radius {D : Set (ι → ℝ)} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    l1Shrink D δ₂ ⊆ l1Shrink D δ₁ :=
  fun _ ⟨hxD, hdist⟩ ↦ ⟨hxD, fun y hy ↦ le_trans h (hdist y hy)⟩

/-- Antitonicity of `PaperLib.StarCone.l1InteriorShrink` in the radius. -/
theorem l1InteriorShrink_antitone_radius {D : Set (ι → ℝ)} {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    l1InteriorShrink D δ₂ ⊆ l1InteriorShrink D δ₁ :=
  fun _ ⟨hxD, hball⟩ ↦ ⟨hxD, (l1Ball_subset_l1Ball h).trans hball⟩

/-- The ambient $\ell^1$ neighborhood `l1NbhdIn Set.univ D δ` is open. -/
theorem isOpen_l1NbhdIn_univ (D : Set (ι → ℝ)) (δ : ℝ) :
    IsOpen (l1NbhdIn Set.univ D δ) := by
  have h : l1NbhdIn Set.univ D δ = ⋃ y ∈ D, l1Ball y δ := by
    ext x
    simp [l1Dist_comm]
  rw [h]
  exact isOpen_biUnion fun y _ ↦ isOpen_l1Ball y δ

/-- If `D` is closed, then `l1InteriorShrink D δ` is closed. -/
theorem isClosed_l1InteriorShrink {D : Set (ι → ℝ)} (hD : IsClosed D) (δ : ℝ) :
    IsClosed (l1InteriorShrink D δ) := by
  have h : l1InteriorShrink D δ = D ∩ ⋂ y ∈ Dᶜ, {x : ι → ℝ | δ ≤ l1Dist x y} := by
    ext x
    rw [mem_l1InteriorShrink_iff_forall_notMem]
    simp
  rw [h]
  exact hD.inter (isClosed_biInter fun y _ ↦
    isClosed_le continuous_const (continuous_l1Dist.comp (continuous_id.prodMk continuous_const)))

/-- If `D` is closed, then `l1Shrink D δ` is closed. -/
theorem isClosed_l1Shrink {D : Set (ι → ℝ)} (hD : IsClosed D) (δ : ℝ) :
    IsClosed (l1Shrink D δ) := by
  have h : l1Shrink D δ = D ∩ ⋂ y ∈ nonnegOrthant ι \ D, {x : ι → ℝ | δ ≤ l1Dist x y} := by
    ext x
    simp
  rw [h]
  exact hD.inter (isClosed_biInter fun y _ ↦
    isClosed_le continuous_const (continuous_l1Dist.comp (continuous_id.prodMk continuous_const)))

/-- Convexity of `PaperLib.StarCone.l1NbhdIn` when both `A` and `D` are convex. -/
theorem convex_l1NbhdIn {A D : Set (ι → ℝ)} (hA : Convex ℝ A) (hD : Convex ℝ D) (δ : ℝ) :
    Convex ℝ (l1NbhdIn A D δ) := by
  rintro x₁ ⟨hx₁A, y₁, hy₁D, h₁⟩ x₂ ⟨hx₂A, y₂, hy₂D, h₂⟩ a b ha hb hab
  refine ⟨hA hx₁A hx₂A ha hb hab, a • y₁ + b • y₂, hD hy₁D hy₂D ha hb hab, ?_⟩
  rw [l1Dist_def]
  have hsub : (a • x₁ + b • x₂) - (a • y₁ + b • y₂) = a • (x₁ - y₁) + b • (x₂ - y₂) := by
    ext i; simp; ring
  rw [hsub]
  calc
    l1Norm (a • (x₁ - y₁) + b • (x₂ - y₂))
        ≤ l1Norm (a • (x₁ - y₁)) + l1Norm (b • (x₂ - y₂)) := l1Norm_add_le _ _
    _ = a * l1Dist x₁ y₁ + b * l1Dist x₂ y₂ := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb, l1Dist_def, l1Dist_def]
    _ < a * δ + b * δ := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb' : b = 1 := by linarith
          subst hb'
          simpa using h₂
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ha')
            (mul_le_mul_of_nonneg_left (le_of_lt h₂) hb)
    _ = δ := by rw [← add_mul, hab, one_mul]

/-- Convexity of `PaperLib.StarCone.l1Nbhd` when `D` is convex. -/
theorem convex_l1Nbhd {D : Set (ι → ℝ)} (hD : Convex ℝ D) (δ : ℝ) :
    Convex ℝ (l1Nbhd D δ) :=
  convex_l1NbhdIn (convex_nonnegOrthant ι) hD δ

/-- Convexity of `PaperLib.StarCone.l1InteriorShrink` when `D` is convex. -/
theorem convex_l1InteriorShrink {D : Set (ι → ℝ)} (hD : Convex ℝ D) (δ : ℝ) :
    Convex ℝ (l1InteriorShrink D δ) := by
  rintro x₁ ⟨hx₁, hball₁⟩ x₂ ⟨hx₂, hball₂⟩ a b ha hb hab
  refine ⟨hD hx₁ hx₂ ha hb hab, fun w hw ↦ ?_⟩
  let v : ι → ℝ := w - (a • x₁ + b • x₂)
  have hv : l1Norm v < δ := by
    rw [← l1Norm_neg, neg_sub]
    exact hw
  have hw_eq : w = a • (x₁ + v) + b • (x₂ + v) := by
    ext i
    simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : w i = (a + b) * w i := by rw [hab, one_mul]
    have h2 : (a + b) * (a * x₁ i + b * x₂ i) = a * x₁ i + b * x₂ i := by rw [hab, one_mul]
    linarith
  have hx₁v : x₁ + v ∈ l1Ball x₁ δ := by
    rw [mem_l1Ball, l1Dist_def]
    simpa only [sub_add_cancel_left, l1Norm_neg] using hv
  have hx₂v : x₂ + v ∈ l1Ball x₂ δ := by
    rw [mem_l1Ball, l1Dist_def]
    simpa only [sub_add_cancel_left, l1Norm_neg] using hv
  rw [hw_eq]
  exact hD (hball₁ hx₁v) (hball₂ hx₂v) ha hb hab

/-- If `l1Ball p (r + δ) ⊆ D` and `l1Dist p q ≤ r`, then the entire line segment from `p` to `q`
lies inside `l1InteriorShrink D δ`. -/
theorem segment_subset_l1InteriorShrink_of_l1Ball_subset {D : Set (ι → ℝ)} {p q : ι → ℝ}
    {r δ : ℝ} (hδ : 0 < δ) (hball : l1Ball p (r + δ) ⊆ D) (hpq : l1Dist p q ≤ r)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 - θ) • p + θ • q ∈ l1InteriorShrink D δ := by
  have hdist : l1Dist p ((1 - θ) • p + θ • q) ≤ r := by
    rw [l1Dist_comm, l1Dist_smul_convex, abs_of_nonneg hθ.1, l1Dist_comm]
    calc
      θ * l1Dist p q ≤ 1 * r := mul_le_mul hθ.2 hpq (l1Dist_nonneg p q) zero_le_one
      _ = r := one_mul r
  have hsub : l1Ball ((1 - θ) • p + θ • q) δ ⊆ D :=
    (l1Ball_subset_l1Ball_of_dist_add_le (by linarith)).trans hball
  exact ⟨hsub (mem_l1Ball_self hδ), hsub⟩

end NbhdAndShrink

end PaperLib.StarCone
