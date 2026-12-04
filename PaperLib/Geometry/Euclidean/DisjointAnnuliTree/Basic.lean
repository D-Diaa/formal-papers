module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Multi-Scale Disjoint Annuli Tree Lemma — Core Construction and Main Theorems

Core definitions and theorems for the multi-scale disjoint annuli decomposition of
$\delta$-separated finite point configurations in pseudo-metric spaces, real normed spaces, and 2D
half-open coordinate boxes:

* **2D half-open boxes and triangular coordinates**: `EuclideanGeometry.halfOpenBox`,
  `EuclideanGeometry.boxAnnulus`, and `EuclideanGeometry.triangularCoordToEuclidean` with exact
  containment, disjointness, and squared Euclidean distance formulas.
* **Prefix minimum distance scales**: `EuclideanGeometry.prefixMinDist` and
  `EuclideanGeometry.prefixMinDistOne` with lower-bound characterizations and index-shift bridges.
* **General multi-scale disjoint annuli tree theorems**:
  `EuclideanGeometry.exists_disjoint_annuli_pseudoMetric`,
  `EuclideanGeometry.exists_disjoint_annuli_normed`, `EuclideanGeometry.exists_disjoint_boxAnnuli`,
  and `EuclideanGeometry.exists_disjoint_annuli_triangular`.

## Main declarations

* `EuclideanGeometry.halfOpenBox`, `EuclideanGeometry.boxAnnulus`,
  `EuclideanGeometry.triangularCoordToEuclidean`.
* `EuclideanGeometry.prefixMinDist`, `EuclideanGeometry.prefixMinDistOne`.
* `EuclideanGeometry.exists_disjoint_annuli_pseudoMetric`,
  `EuclideanGeometry.exists_disjoint_annuli_normed`,
  `EuclideanGeometry.exists_disjoint_boxAnnuli`,
  `EuclideanGeometry.exists_disjoint_annuli_triangular`.
-/

@[expose] public section

open scoped BigOperators

namespace EuclideanGeometry

/-! ### Section 1: Half-Open Coordinate Boxes, Box Annuli, and Triangular Coordinates -/

section BoxesAndTriangular

/-- Two-dimensional half-open coordinate box centered at `z` with half-side `r`:
`[z.1 - r, z.1 + r) × [z.2 - r, z.2 + r)`. -/
def halfOpenBox (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ∈ Set.Ico (z.1 - r) (z.1 + r) ∧ w.2 ∈ Set.Ico (z.2 - r) (z.2 + r)}

/-- Definitional unfolding of `EuclideanGeometry.halfOpenBox`. -/
theorem halfOpenBox_def (z : ℝ × ℝ) (r : ℝ) :
    halfOpenBox z r =
      {w | w.1 ∈ Set.Ico (z.1 - r) (z.1 + r) ∧ w.2 ∈ Set.Ico (z.2 - r) (z.2 + r)} := by
  rfl

/-- Membership characterization for `EuclideanGeometry.halfOpenBox`. -/
@[simp, grind =]
theorem mem_halfOpenBox {z w : ℝ × ℝ} {r : ℝ} :
    w ∈ halfOpenBox z r ↔
      (z.1 - r ≤ w.1 ∧ w.1 < z.1 + r) ∧ (z.2 - r ≤ w.2 ∧ w.2 < z.2 + r) := by
  rfl

/-- A half-open box of radius `0` is empty. -/
@[simp]
theorem halfOpenBox_zero (z : ℝ × ℝ) : halfOpenBox z 0 = ∅ := by
  ext w
  simp only [mem_halfOpenBox, sub_zero, add_zero, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 _
  linarith

/-- Monotonicity of `halfOpenBox` in the half-side radius. -/
theorem halfOpenBox_mono {z : ℝ × ℝ} {s r : ℝ} (hsr : s ≤ r) :
    halfOpenBox z s ⊆ halfOpenBox z r := by
  intro w hw
  rcases hw with ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every open $\ell^\infty$ ball in `ℝ × ℝ` is contained in the corresponding half-open box. -/
theorem ball_subset_halfOpenBox {z : ℝ × ℝ} {r : ℝ} :
    Metric.ball z r ⊆ halfOpenBox z r := by
  intro w hw
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
    abs_sub_lt_iff, abs_sub_lt_iff] at hw
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every half-open box in `ℝ × ℝ` is contained in the corresponding closed $\ell^\infty$ ball. -/
theorem halfOpenBox_subset_closedBall {z : ℝ × ℝ} {r : ℝ} :
    halfOpenBox z r ⊆ Metric.closedBall z r := by
  intro w hw
  rcases hw with ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq,
    abs_sub_le_iff, abs_sub_le_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma disjoint_Ico_symmetric {a b r₁ r₂ : ℝ} (hab : r₁ + r₂ ≤ |a - b|) :
    Disjoint (Set.Ico (a - r₁) (a + r₁)) (Set.Ico (b - r₂) (b + r₂)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases hx1 with ⟨ha1, ha2⟩
  rcases hx2 with ⟨hb1, hb2⟩
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hab
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hab
    linarith

/-- Two half-open boxes in `ℝ × ℝ` whose half-sides sum to at most the $\ell^\infty$ distance
between their centers are disjoint. -/
theorem disjoint_halfOpenBox_of_add_le_dist {z₁ z₂ : ℝ × ℝ} {r₁ r₂ : ℝ}
    (h : r₁ + r₂ ≤ dist z₁ z₂) :
    Disjoint (halfOpenBox z₁ r₁) (halfOpenBox z₂ r₂) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff] at h
  rw [Set.disjoint_left]
  intro w hw1 hw2
  rcases h with h1 | h2
  · exact Set.disjoint_left.mp (disjoint_Ico_symmetric h1) hw1.1 hw2.1
  · exact Set.disjoint_left.mp (disjoint_Ico_symmetric h2) hw1.2 hw2.2

/-- Two-dimensional half-open box annulus `halfOpenBox z r \ halfOpenBox z s` around `z` with inner
half-side `s` and outer half-side `r`. -/
def boxAnnulus (z : ℝ × ℝ) (s r : ℝ) : Set (ℝ × ℝ) :=
  halfOpenBox z r \ halfOpenBox z s

/-- Definitional unfolding of `EuclideanGeometry.boxAnnulus`. -/
theorem boxAnnulus_def (z : ℝ × ℝ) (s r : ℝ) :
    boxAnnulus z s r = halfOpenBox z r \ halfOpenBox z s := by
  rfl

/-- Membership characterization for `EuclideanGeometry.boxAnnulus`. -/
@[simp, grind =]
theorem mem_boxAnnulus {z w : ℝ × ℝ} {s r : ℝ} :
    w ∈ boxAnnulus z s r ↔ w ∈ halfOpenBox z r ∧ w ∉ halfOpenBox z s := by
  rfl

/-- A box annulus with inner radius `0` reduces to `halfOpenBox z r`. -/
@[simp]
theorem boxAnnulus_zero_left (z : ℝ × ℝ) (r : ℝ) :
    boxAnnulus z 0 r = halfOpenBox z r := by
  simp [boxAnnulus]

/-- Every half-open box annulus is contained in `Metric.closedBall z r \ Metric.ball z s` for the
$\ell^\infty$ metric on `ℝ × ℝ`. -/
theorem boxAnnulus_subset_closedBall_diff_ball {z : ℝ × ℝ} {s r : ℝ} :
    boxAnnulus z s r ⊆ Metric.closedBall z r \ Metric.ball z s := by
  intro w hw
  rcases hw with ⟨hwr, hws⟩
  exact ⟨halfOpenBox_subset_closedBall hwr, fun hball ↦ hws (ball_subset_halfOpenBox hball)⟩

/-- Concentric box annuli with `r₂ ≤ s₁` are disjoint. -/
theorem disjoint_boxAnnulus_of_le {z : ℝ × ℝ} {s₁ r₁ s₂ r₂ : ℝ} (h : r₂ ≤ s₁) :
    Disjoint (boxAnnulus z s₁ r₁) (boxAnnulus z s₂ r₂) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  exact hw1.2 (halfOpenBox_mono h hw2.1)

/-- If `r ≤ s`, then `boxAnnulus z s r` is empty. -/
theorem boxAnnulus_eq_empty_of_le {z : ℝ × ℝ} {s r : ℝ} (h : r ≤ s) :
    boxAnnulus z s r = ∅ := by
  ext w
  simp only [mem_boxAnnulus, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hw ↦ halfOpenBox_mono h hw

/-- If `r ≤ s` in a pseudo-metric space, then `Metric.ball z r \ Metric.ball z s` is empty. -/
theorem ball_diff_ball_eq_empty_of_le {E : Type*} [PseudoMetricSpace E]
    {z : E} {s r : ℝ} (h : r ≤ s) :
    Metric.ball z r \ Metric.ball z s = ∅ := by
  ext w
  simp only [Set.mem_sdiff, Metric.mem_ball, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  exact fun hw ↦ lt_of_lt_of_le hw h

/-- Embedding of triangular lattice coordinates `(x₁, x₂) ∈ ℝ × ℝ` into the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` given by `(x₁ + x₂ / 2, (√3 / 2) * x₂)`. -/
noncomputable def triangularCoordToEuclidean (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1 + (1 / 2 : ℝ) * p.2, (Real.sqrt 3 / 2) * p.2]

/-- Definitional unfolding of `EuclideanGeometry.triangularCoordToEuclidean`. -/
theorem triangularCoordToEuclidean_def (p : ℝ × ℝ) :
    triangularCoordToEuclidean p =
      WithLp.toLp 2 ![p.1 + (1 / 2 : ℝ) * p.2, (Real.sqrt 3 / 2) * p.2] := by
  rfl

/-- First Euclidean coordinate of `triangularCoordToEuclidean p`. -/
@[simp, grind =]
theorem triangularCoordToEuclidean_apply_zero (p : ℝ × ℝ) :
    triangularCoordToEuclidean p 0 = p.1 + (1 / 2 : ℝ) * p.2 := by
  rfl

/-- Second Euclidean coordinate of `triangularCoordToEuclidean p`. -/
@[simp, grind =]
theorem triangularCoordToEuclidean_apply_one (p : ℝ × ℝ) :
    triangularCoordToEuclidean p 1 = (Real.sqrt 3 / 2) * p.2 := by
  rfl

/-- Exact squared Euclidean distance formula in triangular coordinates:
`‖Φ(p) - Φ(q)‖² = (p₁ - q₁)² + (p₁ - q₁)(p₂ - q₂) + (p₂ - q₂)²`. -/
theorem dist_triangularCoordToEuclidean_sq (p q : ℝ × ℝ) :
    dist (triangularCoordToEuclidean p) (triangularCoordToEuclidean q) ^ 2 =
      (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs, triangularCoordToEuclidean_apply_zero,
    triangularCoordToEuclidean_apply_one]
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (p.1 + (1 / 2 : ℝ) * p.2 - (q.1 + (1 / 2 : ℝ) * q.2)) ^ 2 +
        ((Real.sqrt 3 / 2) * p.2 - (Real.sqrt 3 / 2) * q.2) ^ 2
      = (p.1 - q.1 + (1 / 2 : ℝ) * (p.2 - q.2)) ^ 2 +
          (Real.sqrt 3 ^ 2 / 4) * (p.2 - q.2) ^ 2 := by ring
    _ = (p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2 := by
          rw [hsqrt]
          ring

/-- The triangular-coordinate embedding `triangularCoordToEuclidean` is injective. -/
theorem triangularCoordToEuclidean_injective :
    Function.Injective triangularCoordToEuclidean := by
  intro p q hpq
  have h0 : triangularCoordToEuclidean p 0 = triangularCoordToEuclidean q 0 := by rw [hpq]
  have h1 : triangularCoordToEuclidean p 1 = triangularCoordToEuclidean q 1 := by rw [hpq]
  simp only [triangularCoordToEuclidean_apply_zero, triangularCoordToEuclidean_apply_one] at h0 h1
  have hsqrt_ne : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have hp2 : p.2 = q.2 := mul_left_cancel₀ hsqrt_ne h1
  have hp1 : p.1 = q.1 := by linarith
  exact Prod.ext hp1 hp2

end BoxesAndTriangular

/-! ### Section 2: Prefix Minimum Distance Scales $D_u$ -/

section PrefixMinDist

/-- Minimum of outer scale `L` and distances from `z u` to all predecessors `z v` (`v < u`),
defaulting to `L` when `u = 0`. -/
noncomputable def prefixMinDist {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    (L : ℝ) (z : Fin m → E) (u : Fin m) : ℝ :=
  (Finset.Iio u).fold min L (fun v ↦ dist (z u) (z v))

/-- Definitional unfolding of `EuclideanGeometry.prefixMinDist`. -/
theorem prefixMinDist_def {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    (L : ℝ) (z : Fin m → E) (u : Fin m) :
    prefixMinDist L z u = (Finset.Iio u).fold min L (fun v ↦ dist (z u) (z v)) := by
  rfl

/-- 1-indexed variant of `prefixMinDist` for `z : ℕ → E` and `u ≥ 1`, taking the minimum of `L`
and `dist (z u) (z v)` over `v ∈ [1, u)`. -/
noncomputable def prefixMinDistOne {E : Type*} [PseudoMetricSpace E]
    (L : ℝ) (z : ℕ → E) (u : ℕ) : ℝ :=
  (Finset.Ico 1 u).fold min L (fun v ↦ dist (z u) (z v))

/-- Definitional unfolding of `EuclideanGeometry.prefixMinDistOne`. -/
theorem prefixMinDistOne_def {E : Type*} [PseudoMetricSpace E]
    (L : ℝ) (z : ℕ → E) (u : ℕ) :
    prefixMinDistOne L z u = (Finset.Ico 1 u).fold min L (fun v ↦ dist (z u) (z v)) := by
  rfl

private lemma fold_min_le_init {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) :
    s.fold min b f ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.fold_insert hx]
      exact le_trans (min_le_right _ _) ih

private lemma fold_min_le_of_mem {ι : Type*} {s : Finset ι} {b : ℝ} {f : ι → ℝ}
    {x : ι} (hx : x ∈ s) :
    s.fold min b f ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hx
  | insert y s hy ih =>
      rw [Finset.fold_insert hy]
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hxs)

private lemma le_fold_min {ι : Type*} {s : Finset ι} {b c : ℝ} {f : ι → ℝ}
    (hb : c ≤ b) (hf : ∀ x ∈ s, c ≤ f x) :
    c ≤ s.fold min b f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert y s hy ih =>
      rw [Finset.fold_insert hy]
      exact le_min (hf y (Finset.mem_insert_self y s))
        (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

/-- At `u = 0`, `prefixMinDist L z 0` equals `L`. -/
@[simp, grind =]
theorem prefixMinDist_zero {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    (L : ℝ) (z : Fin (m + 1) → E) :
    prefixMinDist L z 0 = L := by
  have hIio : Finset.Iio (0 : Fin (m + 1)) = ∅ := by
    ext v
    simp
  rw [prefixMinDist, hIio, Finset.fold_empty]

/-- At `u = 1`, `prefixMinDistOne L z 1` equals `L`. -/
@[simp, grind =]
theorem prefixMinDistOne_one {E : Type*} [PseudoMetricSpace E]
    (L : ℝ) (z : ℕ → E) :
    prefixMinDistOne L z 1 = L := by
  simp [prefixMinDistOne]

/-- `prefixMinDist L z u` is always at most `L`. -/
theorem prefixMinDist_le_left {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    (L : ℝ) (z : Fin m → E) (u : Fin m) :
    prefixMinDist L z u ≤ L :=
  fold_min_le_init (Finset.Iio u) L (fun v ↦ dist (z u) (z v))

/-- For every `v < u`, `prefixMinDist L z u ≤ dist (z u) (z v)`. -/
theorem prefixMinDist_le_dist {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    (L : ℝ) (z : Fin m → E) {u v : Fin m} (hvu : v < u) :
    prefixMinDist L z u ≤ dist (z u) (z v) :=
  fold_min_le_of_mem (Finset.mem_Iio.mpr hvu)

/-- Lower-bound characterization for `prefixMinDist L z u`. -/
theorem le_prefixMinDist_iff {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    {L c : ℝ} {z : Fin m → E} {u : Fin m} :
    c ≤ prefixMinDist L z u ↔ c ≤ L ∧ ∀ v < u, c ≤ dist (z u) (z v) := by
  constructor
  · intro hc
    exact ⟨le_trans hc (prefixMinDist_le_left L z u),
      fun v hvu ↦ le_trans hc (prefixMinDist_le_dist L z hvu)⟩
  · rintro ⟨hcL, hcd⟩
    exact le_fold_min hcL (fun v hv ↦ hcd v (Finset.mem_Iio.mp hv))

/-- Under `δ`-separation and `δ ≤ L`, `δ ≤ prefixMinDist L z u`. -/
theorem le_prefixMinDist_of_separated {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    {δ L : ℝ} (hδL : δ ≤ L) (z : Fin m → E)
    (hsep : ∀ u v, u ≠ v → δ ≤ dist (z u) (z v)) (u : Fin m) :
    δ ≤ prefixMinDist L z u :=
  le_prefixMinDist_iff.mpr ⟨hδL, fun v hvu ↦ hsep u v (ne_of_gt hvu)⟩

/-- Bridge relating `prefixMinDistOne` on `1..m` to `prefixMinDist` on `Fin m`. -/
theorem prefixMinDistOne_eq_prefixMinDist {E : Type*} [PseudoMetricSpace E] {m : ℕ}
    (L : ℝ) (z : ℕ → E) (u : Fin m) :
    prefixMinDistOne L z (u.1 + 1) = prefixMinDist L (fun i : Fin m ↦ z (i.1 + 1)) u := by
  rw [prefixMinDistOne, prefixMinDist]
  refine le_antisymm ?_ ?_
  · refine le_fold_min (fold_min_le_init _ _ _) fun v hv ↦ ?_
    have hv_lt : v.1 < u.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hv)
    exact fold_min_le_of_mem (Finset.mem_Ico.mpr ⟨by omega, Nat.succ_lt_succ hv_lt⟩)
  · refine le_fold_min (fold_min_le_init _ _ _) fun v hv ↦ ?_
    rcases Finset.mem_Ico.mp hv with ⟨hv1, hvu⟩
    let vf : Fin m := ⟨v - 1, by omega⟩
    have hv_eq : v = vf.1 + 1 := (Nat.sub_add_cancel hv1).symm
    rw [hv_eq]
    exact fold_min_le_of_mem (Finset.mem_Iio.mpr (by change vf.1 < u.1; omega))

end PrefixMinDist

/-! ### Section 3: Private Interval-Merging & Tree-Decomposition Helpers -/

section TreeHelpers

private noncomputable def mergeStep (acc : List (ℝ × ℝ × ℕ)) (xy : ℝ × ℝ) :
    List (ℝ × ℝ × ℕ) :=
  match acc with
  | [] => [(xy.1, xy.2, 1)]
  | (a, b, t) :: rest =>
      if xy.1 ≤ b then (a, max b xy.2, t + 1) :: rest
      else (xy.1, xy.2, 1) :: (a, b, t) :: rest

private noncomputable def mergeIntervals (L : List (ℝ × ℝ)) : List (ℝ × ℝ × ℕ) :=
  L.foldl mergeStep []

private def DecreasingIntervals (δlo M : ℝ) : List (ℝ × ℝ × ℕ) → Prop
  | [] => True
  | [(a, b, t)] => δlo ≤ a ∧ a ≤ b ∧ b < M ∧ 1 ≤ t ∧ b ≤ (5 : ℝ) ^ t * a
  | (a₁, b₁, t₁) :: (a₂, b₂, t₂) :: rest =>
      δlo ≤ a₁ ∧ a₁ ≤ b₁ ∧ b₁ < M ∧ 1 ≤ t₁ ∧ b₁ ≤ (5 : ℝ) ^ t₁ * a₁ ∧
        b₂ < a₁ ∧ DecreasingIntervals δlo M ((a₂, b₂, t₂) :: rest)

private def headLeftLe (x : ℝ) : List (ℝ × ℝ × ℕ) → Prop
  | [] => True
  | (a, _, _) :: _ => a ≤ x

private def sumCounts : List (ℝ × ℝ × ℕ) → ℕ
  | [] => 0
  | (_, _, t) :: rest => t + sumCounts rest

private lemma sum_getElem_eq_sumCounts :
    ∀ (L : List (ℝ × ℝ × ℕ)), (∑ l : Fin L.length, (L[l.1]).2.2) = sumCounts L
  | [] => by simp [sumCounts]
  | hd :: tl => by
      change (∑ l : Fin (tl.length + 1), ((hd :: tl)[l.1]).2.2) = hd.2.2 + sumCounts tl
      rw [Fin.sum_univ_succ]
      simp [sum_getElem_eq_sumCounts tl]

private lemma decreasingIntervals_head {δlo M : ℝ} {a b : ℝ} {t : ℕ}
    {rest : List (ℝ × ℝ × ℕ)} (h : DecreasingIntervals δlo M ((a, b, t) :: rest)) :
    δlo ≤ a ∧ a ≤ b ∧ b < M ∧ 1 ≤ t ∧ b ≤ (5 : ℝ) ^ t * a := by
  cases rest with
  | nil => exact h
  | cons hd tl => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma decreasingIntervals_tail {δlo M : ℝ} {hd : ℝ × ℝ × ℕ}
    {tl : List (ℝ × ℝ × ℕ)} (h : DecreasingIntervals δlo M (hd :: tl)) :
    DecreasingIntervals δlo M tl := by
  cases tl with
  | nil => trivial
  | cons hd2 tl2 => exact h.2.2.2.2.2.2

private lemma decreasingIntervals_mem {δlo M : ℝ} {acc : List (ℝ × ℝ × ℕ)}
    (h : DecreasingIntervals δlo M acc) {p : ℝ × ℝ × ℕ} (hp : p ∈ acc) :
    δlo ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 < M ∧ 1 ≤ p.2.2 ∧ p.2.1 ≤ (5 : ℝ) ^ p.2.2 * p.1 := by
  induction acc with
  | nil => simp at hp
  | cons hd tl ih =>
      rcases List.mem_cons.mp hp with rfl | htl
      · exact decreasingIntervals_head h
      · exact ih (decreasingIntervals_tail h) htl

private lemma decreasingIntervals_chain_lt {δlo M : ℝ} {acc : List (ℝ × ℝ × ℕ)}
    (h : DecreasingIntervals δlo M acc) :
    ∀ j k (hj : j < acc.length) (hk : k < acc.length), j < k → (acc[k]).2.1 < (acc[j]).1 := by
  induction acc with
  | nil =>
      intro j k hj
      simp at hj
  | cons hd tl ih =>
      intro j k hj hk hjk
      rcases hd with ⟨a₁, b₁, t₁⟩
      cases j with
      | zero =>
          cases k with
          | zero => omega
          | succ k' =>
              cases tl with
              | nil => simp at hk
              | cons hd2 tl2 =>
                  rcases hd2 with ⟨a₂, b₂, t₂⟩
                  rcases k' with _ | k''
                  · exact h.2.2.2.2.2.1
                  · have htail : DecreasingIntervals δlo M ((a₂, b₂, t₂) :: tl2) :=
                      h.2.2.2.2.2.2
                    have hlt := ih htail 0 (k'' + 1) (by simp) (by simpa using hk) (by omega)
                    have hhead := decreasingIntervals_head htail
                    exact lt_of_lt_of_le (by simpa using hlt)
                      (le_trans hhead.2.1 (le_of_lt h.2.2.2.2.2.1))
      | succ j' =>
          cases k with
          | zero => omega
          | succ k' =>
              exact ih (decreasingIntervals_tail h) j' k'
                (by simpa using hj) (by simpa using hk) (by omega)

private lemma decreasingIntervals_le_of_le {δlo M : ℝ} {acc : List (ℝ × ℝ × ℕ)}
    (h : DecreasingIntervals δlo M acc) {j k : ℕ} (hj : j < acc.length) (hk : k < acc.length)
    (hjk : j ≤ k) :
    (acc[k]).1 ≤ (acc[j]).1 ∧ (acc[k]).2.1 ≤ (acc[j]).2.1 := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact ⟨le_rfl, le_rfl⟩
  · have hgap := decreasingIntervals_chain_lt h j k hj hk hlt
    have hkmem := decreasingIntervals_mem h (List.getElem_mem hk)
    have hjmem := decreasingIntervals_mem h (List.getElem_mem hj)
    exact ⟨le_of_lt (lt_of_le_of_lt hkmem.2.1 hgap), le_of_lt (lt_of_lt_of_le hgap hjmem.2.1)⟩

private lemma length_le_sumCounts {δlo M : ℝ} {acc : List (ℝ × ℝ × ℕ)}
    (h : DecreasingIntervals δlo M acc) :
    acc.length ≤ sumCounts acc := by
  induction acc with
  | nil => simp [sumCounts]
  | cons hd tl ih =>
      have hhd := decreasingIntervals_head h
      have htl := ih (decreasingIntervals_tail h)
      simp only [List.length_cons, sumCounts]
      omega

private lemma mergeStep_inv {δlo M : ℝ} (hδlo : 0 < δlo) {acc : List (ℝ × ℝ × ℕ)}
    (hdec : DecreasingIntervals δlo M acc) {xy : ℝ × ℝ}
    (hxy : δlo ≤ xy.1 ∧ xy.1 ≤ xy.2 ∧ xy.2 < M ∧ xy.2 ≤ 5 * xy.1)
    (hhead : headLeftLe xy.1 acc) :
    DecreasingIntervals δlo M (mergeStep acc xy) ∧
      sumCounts (mergeStep acc xy) = sumCounts acc + 1 ∧
      (∀ z, xy.1 ≤ z → headLeftLe z (mergeStep acc xy)) ∧
      (∃ q ∈ mergeStep acc xy, q.1 ≤ xy.1 ∧ xy.2 ≤ q.2.1) ∧
      (∀ a b t, (a, b, t) ∈ acc →
        ∃ q ∈ mergeStep acc xy, q.1 ≤ a ∧ b ≤ q.2.1) := by
  rcases hxy with ⟨h1, h2, h3, h4⟩
  cases acc with
  | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨h1, h2, h3, le_rfl, by simpa using h4⟩
      · simp [mergeStep, sumCounts]
      · intro z hz
        simpa [mergeStep, headLeftLe] using hz
      · exact ⟨(xy.1, xy.2, 1), by simp [mergeStep], le_rfl, le_rfl⟩
      · intro a b t hmem
        simp at hmem
  | cons hd tl =>
      rcases hd with ⟨a, b, t⟩
      have hhd := decreasingIntervals_head hdec
      have ha : a ≤ xy.1 := hhead
      by_cases hle : xy.1 ≤ b
      · have hmerge : mergeStep ((a, b, t) :: tl) xy = (a, max b xy.2, t + 1) :: tl := by
          simp [mergeStep, hle]
        rw [hmerge]
        have ha_pos : 0 < a := lt_of_lt_of_le hδlo hhd.1
        have hratio : max b xy.2 ≤ (5 : ℝ) ^ (t + 1) * a := by
          rw [max_le_iff]
          constructor
          · have hpow : (5 : ℝ) ^ t ≤ (5 : ℝ) ^ (t + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_succ t)
            exact le_trans hhd.2.2.2.2 (mul_le_mul_of_nonneg_right hpow (le_of_lt ha_pos))
          · calc
              xy.2 ≤ 5 * xy.1 := h4
              _ ≤ 5 * b := mul_le_mul_of_nonneg_left hle (by norm_num)
              _ ≤ 5 * ((5 : ℝ) ^ t * a) := mul_le_mul_of_nonneg_left hhd.2.2.2.2 (by norm_num)
              _ = (5 : ℝ) ^ (t + 1) * a := by rw [pow_succ']; ring
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · have hnew : δlo ≤ a ∧ a ≤ max b xy.2 ∧ max b xy.2 < M ∧
              1 ≤ t + 1 ∧ max b xy.2 ≤ (5 : ℝ) ^ (t + 1) * a :=
            ⟨hhd.1, le_trans hhd.2.1 (le_max_left _ _), max_lt hhd.2.2.1 h3, by omega, hratio⟩
          cases tl with
          | nil => exact hnew
          | cons hd2 tl2 =>
              rcases hd2 with ⟨a₂, b₂, t₂⟩
              exact ⟨hnew.1, hnew.2.1, hnew.2.2.1, hnew.2.2.2.1, hnew.2.2.2.2,
                hdec.2.2.2.2.2.1, hdec.2.2.2.2.2.2⟩
        · simp [sumCounts]
          omega
        · intro z hz
          exact le_trans ha hz
        · exact ⟨(a, max b xy.2, t + 1), by simp, ha, le_max_right _ _⟩
        · intro a' b' t' hmem
          rcases List.mem_cons.mp hmem with h_eq | h_tl
          · rcases Prod.mk.inj h_eq with ⟨rfl, hbt⟩
            rcases Prod.mk.inj hbt with ⟨rfl, rfl⟩
            exact ⟨(a', max b' xy.2, t' + 1), by simp, le_rfl, le_max_left _ _⟩
          · exact ⟨(a', b', t'), List.mem_cons_of_mem _ h_tl, le_rfl, le_rfl⟩
      · have hsplit : mergeStep ((a, b, t) :: tl) xy = (xy.1, xy.2, 1) :: (a, b, t) :: tl := by
          simp [mergeStep, hle]
        rw [hsplit]
        have hlt : b < xy.1 := lt_of_not_ge hle
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact ⟨h1, h2, h3, le_rfl, by simpa using h4, hlt, hdec⟩
        · simp [sumCounts]
          omega
        · intro z hz
          exact hz
        · exact ⟨(xy.1, xy.2, 1), by simp, le_rfl, le_rfl⟩
        · intro a' b' t' hmem
          exact ⟨(a', b', t'), List.mem_cons_of_mem _ hmem, le_rfl, le_rfl⟩

private lemma mergeIntervals_spec {δlo M : ℝ} (hδlo : 0 < δlo)
    (L : List (ℝ × ℝ))
    (hL : ∀ xy ∈ L, δlo ≤ xy.1 ∧ xy.1 ≤ xy.2 ∧ xy.2 < M ∧ xy.2 ≤ 5 * xy.1)
    (hsorted : List.Pairwise (fun p q : ℝ × ℝ ↦ p.1 ≤ q.1) L) :
    DecreasingIntervals δlo M (mergeIntervals L) ∧
      sumCounts (mergeIntervals L) = L.length ∧
      ∀ xy ∈ L, ∃ q ∈ mergeIntervals L, q.1 ≤ xy.1 ∧ xy.2 ≤ q.2.1 := by
  have hgen : ∀ (acc : List (ℝ × ℝ × ℕ)),
      DecreasingIntervals δlo M acc →
      (∀ xy ∈ L, headLeftLe xy.1 acc) →
      DecreasingIntervals δlo M (L.foldl mergeStep acc) ∧
        sumCounts (L.foldl mergeStep acc) = sumCounts acc + L.length ∧
        (∀ xy ∈ L, ∃ q ∈ L.foldl mergeStep acc, q.1 ≤ xy.1 ∧ xy.2 ≤ q.2.1) ∧
        (∀ a b t, (a, b, t) ∈ acc →
          ∃ q ∈ L.foldl mergeStep acc, q.1 ≤ a ∧ b ≤ q.2.1) := by
    induction L with
    | nil =>
        intro acc hdec _
        exact ⟨hdec, by simp, fun _ h ↦ by simp at h, fun a b t h ↦ ⟨(a, b, t), h, le_rfl, le_rfl⟩⟩
    | cons xy rest ih =>
        intro acc hdec hhead
        rw [List.foldl_cons]
        have hxy := hL xy List.mem_cons_self
        have hstep := mergeStep_inv hδlo hdec hxy (hhead xy List.mem_cons_self)
        have hpair := List.pairwise_cons.mp hsorted
        have hhead' : ∀ uv ∈ rest, headLeftLe uv.1 (mergeStep acc xy) :=
          fun uv huv ↦ hstep.2.2.1 uv.1 (hpair.1 uv huv)
        have ih_res := ih (fun uv huv ↦ hL uv (List.mem_cons_of_mem _ huv))
          hpair.2 (mergeStep acc xy) hstep.1 hhead'
        refine ⟨ih_res.1, ?_, ?_, ?_⟩
        · rw [ih_res.2.1, hstep.2.1]
          simp [Nat.add_assoc, Nat.add_comm]
        · intro uv huv
          rcases List.mem_cons.mp huv with rfl | hrest
          · rcases hstep.2.2.2.1 with ⟨⟨a, b, t⟩, hmem, ha, hb⟩
            rcases ih_res.2.2.2 a b t hmem with ⟨q, hqmem, hqa, hqb⟩
            exact ⟨q, hqmem, le_trans hqa ha, le_trans hb hqb⟩
          · exact ih_res.2.2.1 uv hrest
        · intro a b t hmem
          rcases hstep.2.2.2.2 a b t hmem with ⟨⟨a', b', t'⟩, hmem', ha', hb'⟩
          rcases ih_res.2.2.2 a' b' t' hmem' with ⟨q, hqmem, hqa, hqb⟩
          exact ⟨q, hqmem, le_trans hqa ha', le_trans hb' hqb⟩
  have h0 := hgen [] trivial (fun _ _ ↦ trivial)
  exact ⟨h0.1, by simpa [mergeIntervals, sumCounts] using h0.2.1, h0.2.2.1⟩

private def ancestors {m : ℕ} (parent : Fin m → Option (Fin m)) (u : Fin m)
    (hdec : ∀ x y, parent x = some y → y.1 < x.1) : Finset (Fin m) :=
  match h : parent u with
  | none => by clear h; exact ∅
  | some v => insert v (ancestors parent v hdec)
termination_by u.1
decreasing_by
  exact hdec u v h

private lemma ancestors_none {m : ℕ} (parent : Fin m → Option (Fin m)) (u : Fin m)
    {hdec : ∀ x y, parent x = some y → y.1 < x.1} (hp : parent u = none) :
    ancestors parent u hdec = ∅ := by
  rw [ancestors]
  split
  · rfl
  · simp_all

private lemma ancestors_some {m : ℕ} (parent : Fin m → Option (Fin m)) (u v : Fin m)
    {hdec : ∀ x y, parent x = some y → y.1 < x.1} (hp : parent u = some v) :
    ancestors parent u hdec = insert v (ancestors parent v hdec) := by
  rw [ancestors]
  split
  · simp_all
  · next w hw =>
      have heq : w = v := Option.some.inj (hw.symm.trans hp)
      subst heq
      rfl

private lemma exists_child_of_mem_ancestors {m : ℕ} {parent : Fin m → Option (Fin m)}
    (hdec : ∀ x y, parent x = some y → y.1 < x.1) {u₁ u₂ : Fin m} :
    u₁ ∈ ancestors parent u₂ hdec →
      ∃ c, parent c = some u₁ ∧ (c = u₂ ∨ c ∈ ancestors parent u₂ hdec) := by
  suffices h : ∀ (n : ℕ) (u₂ : Fin m), u₂.1 = n → u₁ ∈ ancestors parent u₂ hdec →
      ∃ c, parent c = some u₁ ∧ (c = u₂ ∨ c ∈ ancestors parent u₂ hdec) from
    h u₂.1 u₂ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro u₂ hun hu
      cases hp : parent u₂ with
      | none =>
          rw [ancestors_none _ _ hp] at hu
          simp at hu
      | some w =>
          rw [ancestors_some _ _ _ hp, Finset.mem_insert] at hu
          rcases hu with rfl | huw
          · exact ⟨u₂, hp, Or.inl rfl⟩
          · obtain ⟨c, hc, hcu⟩ := ih w.1 (hun ▸ hdec u₂ w hp) w rfl huw
            refine ⟨c, hc, Or.inr ?_⟩
            rw [ancestors_some _ _ _ hp]
            rcases hcu with rfl | hmem
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hmem

private lemma exists_sep_of_not_mem_ancestors {m : ℕ} {parent : Fin m → Option (Fin m)}
    (hdec : ∀ x y, parent x = some y → y.1 < x.1)
    {P : Fin m → Fin m → Prop}
    (hnone : ∀ u x, parent u = none → x < u → P x u)
    (hsome : ∀ u v x, parent u = some v → v < x → x < u → P x u)
    {u₁ u₂ : Fin m} :
    u₁ < u₂ → u₁ ∉ ancestors parent u₂ hdec →
      ∃ w, (w = u₂ ∨ w ∈ ancestors parent u₂ hdec) ∧ P u₁ w := by
  suffices h : ∀ (n : ℕ) (u₂ : Fin m), u₂.1 = n → u₁ < u₂ → u₁ ∉ ancestors parent u₂ hdec →
      ∃ w, (w = u₂ ∨ w ∈ ancestors parent u₂ hdec) ∧ P u₁ w from
    h u₂.1 u₂ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro u₂ hun hlt hnot
      cases hp : parent u₂ with
      | none =>
          exact ⟨u₂, Or.inl rfl, hnone u₂ u₁ hp hlt⟩
      | some v =>
          rw [ancestors_some _ _ _ hp, Finset.mem_insert, not_or] at hnot
          rcases hnot with ⟨hne, hnotv⟩
          rcases lt_or_gt_of_ne hne with huv | hvu
          · obtain ⟨w, hw, hP⟩ := ih v.1 (hun ▸ hdec u₂ v hp) v rfl huv hnotv
            refine ⟨w, Or.inr ?_, hP⟩
            rw [ancestors_some _ _ _ hp]
            rcases hw with rfl | hwv
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem hwv
          · exact ⟨u₂, Or.inl rfl, hsome u₂ v u₁ hp hvu hlt⟩

private lemma dist_add_radius_le_of_ancestor {E : Type*} [PseudoMetricSpace E]
    {m : ℕ} (z : Fin m → E) {parent : Fin m → Option (Fin m)}
    (hdec : ∀ x y, parent x = some y → y.1 < x.1)
    {r₀ : Fin m → ℝ}
    (hstep : ∀ u v, parent u = some v → dist (z u) (z v) + r₀ u ≤ r₀ v) :
    ∀ {w u₂ : Fin m}, (w = u₂ ∨ w ∈ ancestors parent u₂ hdec) →
      dist (z w) (z u₂) + r₀ u₂ ≤ r₀ w := by
  intro w u₂ hwu
  suffices h : ∀ (n : ℕ) (u₂ : Fin m), u₂.1 = n →
      (w = u₂ ∨ w ∈ ancestors parent u₂ hdec) → dist (z w) (z u₂) + r₀ u₂ ≤ r₀ w from
    h u₂.1 u₂ rfl hwu
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro u₂ hun hwu
      rcases hwu with rfl | hu2
      · simp
      · cases hp : parent u₂ with
        | none =>
            rw [ancestors_none _ _ hp] at hu2
            simp at hu2
        | some v =>
            rw [ancestors_some _ _ _ hp, Finset.mem_insert] at hu2
            have ihv := ih v.1 (hun ▸ hdec u₂ v hp) v rfl hu2
            have hsv := hstep u₂ v hp
            have htri : dist (z w) (z u₂) ≤ dist (z w) (z v) + dist (z v) (z u₂) :=
              dist_triangle _ _ _
            rw [dist_comm (z v) (z u₂)] at htri
            linarith

private lemma pigeonhole_scale_index {E : Type*} [PseudoMetricSpace E]
    {m : ℕ} (hm : 0 < m) {δ L : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L)
    (z : Fin m → E) (hsep : ∀ u v, u ≠ v → δ ≤ dist (z u) (z v)) (v : Fin m) :
    ∃ kv < m, ∀ u : Fin m, v < u →
      dist (z u) (z v) < prefixMinDist L z v / (10 : ℝ) ^ (kv + 1) ∨
        prefixMinDist L z v / (10 : ℝ) ^ kv ≤ dist (z u) (z v) := by
  classical
  set D := prefixMinDist L z v
  have hD_pos : 0 < D := lt_of_lt_of_le hδ (le_prefixMinDist_of_separated hδL z hsep v)
  let I : ℕ → Set ℝ := fun k ↦ Set.Ico (D / (10 : ℝ) ^ (k + 1)) (D / (10 : ℝ) ^ k)
  have hI_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (I k₁) (I k₂) := by
    intro k₁ k₂ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hpow : (10 : ℝ) ^ (k₁ + 1) ≤ (10 : ℝ) ^ k₂ := pow_le_pow_right₀ (by norm_num) hlt
      have hdiv : D / (10 : ℝ) ^ k₂ ≤ D / (10 : ℝ) ^ (k₁ + 1) :=
        div_le_div_of_nonneg_left (le_of_lt hD_pos) (by positivity) hpow
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.1, hx2.2]
    · have hpow : (10 : ℝ) ^ (k₂ + 1) ≤ (10 : ℝ) ^ k₁ := pow_le_pow_right₀ (by norm_num) hlt
      have hdiv : D / (10 : ℝ) ^ k₁ ≤ D / (10 : ℝ) ^ (k₂ + 1) :=
        div_le_div_of_nonneg_left (le_of_lt hD_pos) (by positivity) hpow
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
  let bad : Finset ℕ :=
    (Finset.Ioi v).biUnion fun u ↦ (Finset.range m).filter fun k ↦ dist (z u) (z v) ∈ I k
  have hbad_lt : bad.card < (Finset.range m).card := by
    have hcard_each : ∀ u ∈ Finset.Ioi v,
        ((Finset.range m).filter fun k ↦ dist (z u) (z v) ∈ I k).card ≤ 1 := by
      intro u _
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      by_contra hne
      exact Set.disjoint_left.mp (hI_disj k₁ k₂ hne)
        (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
    have hsub : Finset.Ioi v ⊆ Finset.univ.erase v := fun u hu ↦
      Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_Ioi.mp hu), Finset.mem_univ u⟩
    calc
      bad.card ≤ ∑ u ∈ Finset.Ioi v,
          ((Finset.range m).filter fun k ↦ dist (z u) (z v) ∈ I k).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Finset.Ioi v, 1 := Finset.sum_le_sum hcard_each
      _ = (Finset.Ioi v).card := by simp
      _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
      _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      _ < m := Nat.sub_lt hm Nat.one_pos
      _ = (Finset.range m).card := (Finset.card_range m).symm
  obtain ⟨kv, hkv_range, hkv_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨kv, Finset.mem_range.mp hkv_range, fun u hvu ↦ ?_⟩
  have hnot_mem : dist (z u) (z v) ∉ I kv := fun hmem ↦
    hkv_not_bad (Finset.mem_biUnion.mpr ⟨u, Finset.mem_Ioi.mpr hvu,
      Finset.mem_filter.mpr ⟨hkv_range, hmem⟩⟩)
  by_cases h1 : D / (10 : ℝ) ^ (kv + 1) ≤ dist (z u) (z v)
  · exact Or.inr (not_lt.mp fun h2 ↦ hnot_mem ⟨h1, h2⟩)
  · exact Or.inl (lt_of_not_ge h1)

private lemma prod_const_mul_inv_eq {m : ℕ} (C : ℝ) (f : Fin m → ℝ) :
    (∏ v : Fin m, C / f v) = C ^ m * ∏ v : Fin m, (1 / f v) := by
  have h : (∏ v : Fin m, C / f v) = ∏ v : Fin m, C * (1 / f v) :=
    Finset.prod_congr rfl fun v _ ↦ div_eq_mul_one_div C (f v)
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

end TreeHelpers

/-! ### Section 4: Master Kernel & Main Multi-Scale Disjoint Annuli Tree Theorems -/

section MainTheorems

/-- Master pseudo-metric multi-scale annuli tree decomposition with explicit radial separation and
gap-enclosure properties, simultaneously yielding both open-ball annuli and half-open box
annuli disjointness. -/
private theorem exists_annuli_tree_kernel
    {E : Type*} [PseudoMetricSpace E]
    {m : ℕ} (hm : 0 < m) {δ L : ℝ} (hδ : 0 < δ) (hδL : 100 * δ ≤ L)
    (z : Fin m → E) (hsep : ∀ u v, u ≠ v → δ ≤ dist (z u) (z v)) :
    ∃ (n : Fin m → ℕ) (s r : Fin m → ℕ → ℝ),
      (∀ u, 1 ≤ n u ∧ n u ≤ m) ∧
      (∀ u, ∀ l < n u - 1, 0 < s u l ∧ s u l < r u l ∧ r u l ≤ L) ∧
      (∀ u, s u (n u - 1) = 0 ∧ (1 / 2 : ℝ) * δ ≤ r u (n u - 1) ∧ r u (n u - 1) ≤ L) ∧
      (∀ u, ∀ l < n u, r u l ≤ r u 0) ∧
      (∀ u₁ l₁, l₁ < n u₁ → ∀ u₂ l₂, l₂ < n u₂ → (u₁, l₁) ≠ (u₂, l₂) →
        (u₁ = u₂ ∧ (r u₂ l₂ ≤ s u₁ l₁ ∨ r u₁ l₁ ≤ s u₂ l₂)) ∨
        (r u₁ 0 + r u₂ 0 ≤ dist (z u₁) (z u₂)) ∨
        (∀ w : E, dist w (z u₂) ≤ r u₂ 0 →
          ((1 / 2 : ℝ) * δ < r u₁ l₁ →
            ¬ (s u₁ l₁ ≤ dist w (z u₁) ∧ dist w (z u₁) ≤ r u₁ l₁)) ∧
          (r u₁ l₁ ≤ (1 / 2 : ℝ) * δ → r u₁ l₁ + r u₂ 0 ≤ dist (z u₁) (z u₂))) ∨
        (∀ w : E, dist w (z u₁) ≤ r u₁ 0 →
          ((1 / 2 : ℝ) * δ < r u₂ l₂ →
            ¬ (s u₂ l₂ ≤ dist w (z u₂) ∧ dist w (z u₂) ≤ r u₂ l₂)) ∧
          (r u₂ l₂ ≤ (1 / 2 : ℝ) * δ → r u₂ l₂ + r u₁ 0 ≤ dist (z u₂) (z u₁)))) ∧
      (∏ u : Fin m,
        ((∏ l ∈ Finset.range (n u - 1), s u l) / (∏ l ∈ Finset.range (n u), r u l))) ≤
        (3 * (50 : ℝ) ^ (m - 1)) ^ m * ∏ u : Fin m, (1 / prefixMinDist L z u) := by
  classical
  have hL : 0 < L := by linarith
  have hδ_le_L : δ ≤ L := by linarith
  have hD_pos : ∀ u, 0 < prefixMinDist L z u :=
    fun u ↦ lt_of_lt_of_le hδ (le_prefixMinDist_of_separated hδ_le_L z hsep u)
  have hD_le_L : ∀ u, prefixMinDist L z u ≤ L := fun u ↦ prefixMinDist_le_left L z u
  have hk_ex : ∀ v : Fin m, ∃ kv < m,
      ∀ u : Fin m, v < u →
        dist (z u) (z v) < prefixMinDist L z v / (10 : ℝ) ^ (kv + 1) ∨
          prefixMinDist L z v / (10 : ℝ) ^ kv ≤ dist (z u) (z v) :=
    fun v ↦ pigeonhole_scale_index hm hδ hδ_le_L z hsep v
  let k : Fin m → ℕ := fun v ↦ (hk_ex v).choose
  have hk_lt : ∀ v, k v < m := fun v ↦ (hk_ex v).choose_spec.1
  have hk_avoid : ∀ v u, v < u →
      dist (z u) (z v) < prefixMinDist L z v / (10 : ℝ) ^ (k v + 1) ∨
        prefixMinDist L z v / (10 : ℝ) ^ (k v) ≤ dist (z u) (z v) :=
    fun v ↦ (hk_ex v).choose_spec.2
  let r₀ : Fin m → ℝ :=
    fun v ↦ max ((1 / 2 : ℝ) * δ) (prefixMinDist L z v / (3 * (10 : ℝ) ^ (k v)))
  have hr₀_lo : ∀ v, (1 / 2 : ℝ) * δ ≤ r₀ v := fun v ↦ le_max_left _ _
  have hr₀_pos : ∀ v, 0 < r₀ v := fun v ↦ lt_of_lt_of_le (by positivity) (hr₀_lo v)
  have hr₀_hi : ∀ v, r₀ v ≤ L := by
    intro v
    refine max_le (by linarith) ?_
    have hpow : (1 : ℝ) ≤ 3 * (10 : ℝ) ^ (k v) := by
      have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (k v) := one_le_pow₀ (by norm_num)
      linarith
    have hdiv : prefixMinDist L z v / (3 * (10 : ℝ) ^ (k v)) ≤ prefixMinDist L z v / 1 :=
      div_le_div_of_nonneg_left (le_of_lt (hD_pos v)) (by norm_num) hpow
    linarith [hD_le_L v]
  have hr₀_inv : ∀ v, 1 / r₀ v ≤ 3 * (10 : ℝ) ^ (m - 1) / prefixMinDist L z v := by
    intro v
    have hpow : (10 : ℝ) ^ (k v) ≤ (10 : ℝ) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_pred_of_lt (hk_lt v))
    have hlow : prefixMinDist L z v / (3 * (10 : ℝ) ^ (m - 1)) ≤ r₀ v := by
      refine le_trans ?_ (le_max_right _ _)
      exact div_le_div_of_nonneg_left (le_of_lt (hD_pos v)) (by positivity)
        (mul_le_mul_of_nonneg_left hpow (by norm_num))
    have hlow_pos : 0 < prefixMinDist L z v / (3 * (10 : ℝ) ^ (m - 1)) :=
      div_pos (hD_pos v) (by positivity)
    calc
      1 / r₀ v ≤ 1 / (prefixMinDist L z v / (3 * (10 : ℝ) ^ (m - 1))) :=
        one_div_le_one_div_of_le hlow_pos hlow
      _ = 3 * (10 : ℝ) ^ (m - 1) / prefixMinDist L z v := by rw [one_div_div]
  have hr₀_child_le : ∀ v u, v < u → r₀ u ≤ (1 / 2 : ℝ) * dist (z u) (z v) := by
    intro v u hvu
    have hsep_uv : δ ≤ dist (z u) (z v) := hsep u v (ne_of_gt hvu)
    have hDu_le : prefixMinDist L z u ≤ dist (z u) (z v) := prefixMinDist_le_dist L z hvu
    refine max_le (by linarith) ?_
    have hpow : (2 : ℝ) ≤ 3 * (10 : ℝ) ^ (k u) := by
      have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ (k u) := one_le_pow₀ (by norm_num)
      linarith
    have hdiv : prefixMinDist L z u / (3 * (10 : ℝ) ^ (k u)) ≤ prefixMinDist L z u / 2 :=
      div_le_div_of_nonneg_left (le_of_lt (hD_pos u)) (by norm_num) hpow
    linarith
  have hpair_dichotomy : ∀ v u, v < u →
      dist (z u) (z v) < (3 / 10 : ℝ) * r₀ v ∨ r₀ v + r₀ u ≤ dist (z u) (z v) := by
    intro v u hvu
    rcases hk_avoid v u hvu with hlt | hge
    · refine Or.inl ?_
      have hle_rv : prefixMinDist L z v / (3 * (10 : ℝ) ^ (k v)) ≤ r₀ v := le_max_right _ _
      have heq : prefixMinDist L z v / (10 : ℝ) ^ (k v + 1) =
          (3 / 10 : ℝ) * (prefixMinDist L z v / (3 * (10 : ℝ) ^ (k v))) := by
        rw [pow_succ']
        ring
      linarith
    · refine Or.inr ?_
      have hru : r₀ u ≤ (1 / 2 : ℝ) * dist (z u) (z v) := hr₀_child_le v u hvu
      have hsep_uv : δ ≤ dist (z u) (z v) := hsep u v (ne_of_gt hvu)
      have hrv : r₀ v ≤ (1 / 2 : ℝ) * dist (z u) (z v) := by
        refine max_le (by linarith) ?_
        have hdiv_eq : prefixMinDist L z v / (3 * (10 : ℝ) ^ (k v)) =
            (1 / 3 : ℝ) * (prefixMinDist L z v / (10 : ℝ) ^ (k v)) := by ring
        have hdist_nn : 0 ≤ dist (z u) (z v) := dist_nonneg
        linarith
      linarith
  let parentSet : Fin m → Finset (Fin m) := fun u ↦
    (Finset.Iio u).filter fun v ↦ dist (z u) (z v) < (3 / 10 : ℝ) * r₀ v
  let parent : Fin m → Option (Fin m) := fun u ↦
    if h : (parentSet u).Nonempty then some ((parentSet u).max' h) else none
  have hparent_lt : ∀ x y, parent x = some y → y.1 < x.1 := by
    intro x y hxy
    simp only [parent] at hxy
    split_ifs at hxy with hne
    · obtain ⟨rfl⟩ := hxy
      exact Fin.lt_def.mp (Finset.mem_Iio.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1)
  have hparent_dist : ∀ u v, parent u = some v → dist (z u) (z v) < (3 / 10 : ℝ) * r₀ v := by
    intro u v huv
    simp only [parent] at huv
    split_ifs at huv with hne
    · obtain ⟨rfl⟩ := huv
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hparent_step : ∀ u v, parent u = some v → dist (z u) (z v) + r₀ u ≤ r₀ v := by
    intro u v huv
    have hlt : v < u := Fin.lt_def.mpr (hparent_lt u v huv)
    have hd := hparent_dist u v huv
    have hru := hr₀_child_le v u hlt
    have hd_nn : 0 ≤ dist (z u) (z v) := dist_nonneg
    linarith
  have hparent_none_sep : ∀ u x, parent u = none → x < u → r₀ x + r₀ u ≤ dist (z x) (z u) := by
    intro u x hnone hxu
    have hx_not : x ∉ parentSet u := by
      intro hx
      have hne : (parentSet u).Nonempty := ⟨x, hx⟩
      have hp_eq : parent u = some ((parentSet u).max' hne) := dite_eq_left hne
      rw [hp_eq] at hnone
      simp at hnone
    rw [Finset.mem_filter, Finset.mem_Iio, not_and] at hx_not
    rcases hpair_dichotomy x u hxu with hlt | hle
    · exact False.elim (hx_not hxu hlt)
    · rw [dist_comm]
      exact hle
  have hparent_some_sep : ∀ u v x, parent u = some v → v < x → x < u →
      r₀ x + r₀ u ≤ dist (z x) (z u) := by
    intro u v x huv hvx hxu
    have hx_not : x ∉ parentSet u := by
      intro hx
      have hne : (parentSet u).Nonempty := ⟨x, hx⟩
      have hp_eq : parent u = some ((parentSet u).max' hne) := dite_eq_left hne
      rw [hp_eq] at huv
      obtain ⟨rfl⟩ := huv
      exact absurd (Finset.le_max' (parentSet u) x hx) (not_le_of_gt hvx)
    rw [Finset.mem_filter, Finset.mem_Iio, not_and] at hx_not
    rcases hpair_dichotomy x u hxu with hlt | hle
    · exact False.elim (hx_not hxu hlt)
    · rw [dist_comm]
      exact hle
  let anc : Fin m → Finset (Fin m) := fun u ↦ ancestors parent u hparent_lt
  have hanc_ball_mono : ∀ {w u₂ : Fin m}, (w = u₂ ∨ w ∈ anc u₂) →
      ∀ x : E, dist x (z u₂) ≤ r₀ u₂ → dist x (z w) ≤ r₀ w := by
    intro w u₂ hwu x hx
    have hnested := dist_add_radius_le_of_ancestor z hparent_lt hparent_step hwu
    have htri : dist x (z w) ≤ dist x (z u₂) + dist (z u₂) (z w) := dist_triangle _ _ _
    rw [dist_comm (z u₂) (z w)] at htri
    linarith
  let children : Fin m → Finset (Fin m) := fun v ↦
    Finset.univ.filter fun u ↦ parent u = some v
  let childInterval : Fin m → Fin m → ℝ × ℝ := fun v u ↦
    (max ((1 / 2 : ℝ) * δ) ((1 / 3 : ℝ) * dist (z u) (z v)), (5 / 3 : ℝ) * dist (z u) (z v))
  let rawList : Fin m → List (ℝ × ℝ) := fun v ↦
    ((children v).toList.map (childInterval v)).mergeSort (fun p q ↦ decide (p.1 ≤ q.1))
  let merged : Fin m → List (ℝ × ℝ × ℕ) := fun v ↦ mergeIntervals (rawList v)
  have hmerged_spec : ∀ v : Fin m,
      DecreasingIntervals ((1 / 2 : ℝ) * δ) ((1 / 2 : ℝ) * r₀ v) (merged v) ∧
        sumCounts (merged v) = (children v).card ∧
        ∀ u ∈ children v, ∃ q ∈ merged v,
          q.1 ≤ max ((1 / 2 : ℝ) * δ) ((1 / 3 : ℝ) * dist (z u) (z v)) ∧
          (5 / 3 : ℝ) * dist (z u) (z v) ≤ q.2.1 := by
    intro v
    have hsorted : List.Pairwise (fun p q : ℝ × ℝ ↦ p.1 ≤ q.1) (rawList v) := by
      have hp := List.pairwise_mergeSort
        (le := fun p q : ℝ × ℝ ↦ decide (p.1 ≤ q.1))
        (fun a b c hab hbc ↦ by simpa using le_trans (by simpa using hab) (by simpa using hbc))
        (fun a b ↦ by simpa using le_total a.1 b.1)
        ((children v).toList.map (childInterval v))
      exact hp.imp (fun h ↦ by simpa using h)
    have hmem : ∀ xy ∈ rawList v,
        (1 / 2 : ℝ) * δ ≤ xy.1 ∧ xy.1 ≤ xy.2 ∧
          xy.2 < (1 / 2 : ℝ) * r₀ v ∧ xy.2 ≤ 5 * xy.1 := by
      intro xy hxy
      rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map] at hxy
      rcases hxy with ⟨u, hu_list, rfl⟩
      have huv : parent u = some v := (Finset.mem_filter.mp (Finset.mem_toList.mp hu_list)).2
      have hvu : v < u := Fin.lt_def.mpr (hparent_lt u v huv)
      have hd_lt : dist (z u) (z v) < (3 / 10 : ℝ) * r₀ v := hparent_dist u v huv
      have hd_ge : δ ≤ dist (z u) (z v) := hsep u v (ne_of_gt hvu)
      dsimp [childInterval]
      refine ⟨le_max_left _ _, max_le (by linarith) (by linarith), by linarith, ?_⟩
      calc
        (5 / 3 : ℝ) * dist (z u) (z v) = 5 * ((1 / 3 : ℝ) * dist (z u) (z v)) := by ring
        _ ≤ 5 * max ((1 / 2 : ℝ) * δ) ((1 / 3 : ℝ) * dist (z u) (z v)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have hms := mergeIntervals_spec (by positivity) (rawList v) hmem hsorted
    have hlen : (rawList v).length = (children v).card := by
      rw [List.length_mergeSort, List.length_map, Finset.length_toList]
    refine ⟨hms.1, hms.2.1.trans hlen, fun u hu ↦ hms.2.2 (childInterval v u) ?_⟩
    rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
    exact ⟨u, Finset.mem_toList.mpr hu, rfl⟩
  let n : Fin m → ℕ := fun v ↦ (merged v).length + 1
  let s : Fin m → ℕ → ℝ := fun v l ↦
    if h : l < (merged v).length then ((merged v)[l]).2.1 else 0
  let r : Fin m → ℕ → ℝ := fun v l ↦
    match l with
    | 0 => r₀ v
    | j + 1 => if h : j < (merged v).length then ((merged v)[j]).1 else 0
  have hchildren_sum : (∑ v : Fin m, (children v).card) ≤ m - 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) children := by
      intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      have h1 : parent u = some v₁ := (Finset.mem_filter.mp hu1).2
      have h2 : parent u = some v₂ := (Finset.mem_filter.mp hu2).2
      exact hne (Option.some.inj (h1.symm.trans h2))
    have hsub : (Finset.univ.biUnion children) ⊆ Finset.univ.erase ⟨0, hm⟩ := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨v, _, huv⟩
      have hlt : v.1 < u.1 := hparent_lt u v (Finset.mem_filter.mp huv).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
      intro heq
      rw [heq] at hlt
      exact False.elim (Nat.not_lt_zero v.1 hlt)
    calc
      (∑ v : Fin m, (children v).card) = (Finset.univ.biUnion children).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ.erase ⟨0, hm⟩).card := Finset.card_le_card hsub
      _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  refine ⟨n, s, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    refine ⟨by dsimp [n]; omega, ?_⟩
    have hlen : (merged u).length ≤ (children u).card := by
      have h1 := length_le_sumCounts (hmerged_spec u).1
      rw [(hmerged_spec u).2.1] at h1
      exact h1
    have hcard : (children u).card ≤ m - 1 := le_trans
      (Finset.single_le_sum (f := fun v ↦ (children v).card)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u))
      hchildren_sum
    exact Nat.add_le_of_le_sub hm (le_trans hlen hcard)
  · intro u l hl
    have hl' : l < (merged u).length := by simpa [n] using hl
    have hs_eq : s u l = ((merged u)[l]).2.1 := dite_eq_left hl'
    have hmem := decreasingIntervals_mem (hmerged_spec u).1 (List.getElem_mem hl')
    refine ⟨by rw [hs_eq]; linarith, ?_, ?_⟩
    · cases l with
      | zero =>
          change s u 0 < r₀ u
          rw [hs_eq]
          linarith [hr₀_pos u]
      | succ j =>
          have hj : j < (merged u).length := Nat.lt_of_succ_lt hl'
          change s u (j + 1) < if h : j < (merged u).length then ((merged u)[j]).1 else 0
          rw [dite_eq_left hj, hs_eq]
          exact decreasingIntervals_chain_lt
            (hmerged_spec u).1 j (j + 1) hj hl' (Nat.lt_succ_self j)
    · cases l with
      | zero => exact hr₀_hi u
      | succ j =>
          have hj : j < (merged u).length := Nat.lt_of_succ_lt hl'
          change (if h : j < (merged u).length then ((merged u)[j]).1 else 0) ≤ L
          rw [dite_eq_left hj]
          have hmemj := decreasingIntervals_mem (hmerged_spec u).1 (List.getElem_mem hj)
          linarith [hr₀_pos u, hr₀_hi u]
  · intro u
    have hsub : n u - 1 = (merged u).length := by simp [n]
    rw [hsub]
    refine ⟨dite_eq_right (lt_irrefl _), ?_, ?_⟩
    · cases hlen : (merged u).length with
      | zero => exact hr₀_lo u
      | succ j =>
          have hj : j < (merged u).length := by omega
          change (1 / 2 : ℝ) * δ ≤
            if h : j < (merged u).length then ((merged u)[j]).1 else 0
          rw [dite_eq_left hj]
          exact (decreasingIntervals_mem (hmerged_spec u).1 (List.getElem_mem hj)).1
    · cases hlen : (merged u).length with
      | zero => exact hr₀_hi u
      | succ j =>
          have hj : j < (merged u).length := by omega
          change (if h : j < (merged u).length then ((merged u)[j]).1 else 0) ≤ L
          rw [dite_eq_left hj]
          have hmemj := decreasingIntervals_mem (hmerged_spec u).1 (List.getElem_mem hj)
          linarith [hr₀_pos u, hr₀_hi u]
  · intro u l hl
    cases l with
    | zero => exact le_rfl
    | succ j =>
        have hj : j < (merged u).length := by simpa [n] using hl
        change (if h : j < (merged u).length then ((merged u)[j]).1 else 0) ≤ r₀ u
        rw [dite_eq_left hj]
        have hmemj := decreasingIntervals_mem (hmerged_spec u).1 (List.getElem_mem hj)
        linarith [hr₀_pos u]
  · have hsame_node : ∀ u l₁ l₂, l₁ < l₂ → l₂ < n u → r u l₂ ≤ s u l₁ := by
      intro u l₁ l₂ hl12 hl2
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : l₂ ≠ 0) with ⟨k, rfl⟩
      have hk : k < (merged u).length := by simpa [n] using hl2
      have hl1k : l₁ ≤ k := Nat.lt_succ_iff.mp hl12
      have hl1 : l₁ < (merged u).length := lt_of_le_of_lt hl1k hk
      have hr_eq : r u (k + 1) = ((merged u)[k]).1 := dite_eq_left hk
      have hs_eq : s u l₁ = ((merged u)[l₁]).2.1 := dite_eq_left hl1
      rw [hr_eq, hs_eq]
      have hkmem := decreasingIntervals_mem (hmerged_spec u).1 (List.getElem_mem hk)
      have hble := (decreasingIntervals_le_of_le (hmerged_spec u).1 hl1 hk hl1k).2
      exact le_trans hkmem.2.1 hble
    have hanc_enclose : ∀ u₁ u₂ l₁, l₁ < n u₁ → u₁ ∈ anc u₂ →
        ∀ w : E, dist w (z u₂) ≤ r u₂ 0 →
          ((1 / 2 : ℝ) * δ < r u₁ l₁ →
            ¬ (s u₁ l₁ ≤ dist w (z u₁) ∧ dist w (z u₁) ≤ r u₁ l₁)) ∧
          (r u₁ l₁ ≤ (1 / 2 : ℝ) * δ → r u₁ l₁ + r u₂ 0 ≤ dist (z u₁) (z u₂)) := by
      intro u₁ u₂ l₁ hl₁ hanc w hw
      obtain ⟨c, hc_parent, hcu₂⟩ := exists_child_of_mem_ancestors hparent_lt hanc
      have hwc : dist w (z c) ≤ r₀ c := hanc_ball_mono hcu₂ w hw
      have hcu₁ : u₁ < c := Fin.lt_def.mpr (hparent_lt c u₁ hc_parent)
      have hrc_le : r₀ c ≤ (1 / 2 : ℝ) * dist (z c) (z u₁) := hr₀_child_le u₁ c hcu₁
      have hd_ge : δ ≤ dist (z c) (z u₁) := hsep c u₁ (ne_of_gt hcu₁)
      have hdw_hi : dist w (z u₁) < (5 / 3 : ℝ) * dist (z c) (z u₁) := by
        have htri : dist w (z u₁) ≤ dist w (z c) + dist (z c) (z u₁) := dist_triangle _ _ _
        linarith
      have hdw_lo : (1 / 2 : ℝ) * dist (z c) (z u₁) ≤ dist w (z u₁) := by
        have htri : dist (z c) (z u₁) ≤ dist (z c) w + dist w (z u₁) := dist_triangle _ _ _
        rw [dist_comm (z c) w] at htri
        linarith
      have hdw_lo_strict : (1 / 3 : ℝ) * dist (z c) (z u₁) < dist w (z u₁) := by linarith
      have hc_mem : c ∈ children u₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_parent⟩
      obtain ⟨⟨aj, bj, tj⟩, hjmem, haj, hbj⟩ := (hmerged_spec u₁).2.2 c hc_mem
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hjmem
      have haj' : ((merged u₁)[j]).1 ≤
          max ((1 / 2 : ℝ) * δ) ((1 / 3 : ℝ) * dist (z c) (z u₁)) := by
        simpa [hj_eq] using haj
      have hbj' : (5 / 3 : ℝ) * dist (z c) (z u₁) ≤ ((merged u₁)[j]).2.1 := by
        simpa [hj_eq] using hbj
      refine ⟨?_, ?_⟩
      · rintro hr_gt ⟨hs_le, hr_le⟩
        rcases le_or_gt l₁ j with hlj | hjl
        · have hl₁' : l₁ < (merged u₁).length := lt_of_le_of_lt hlj hj_lt
          have hs_eq : s u₁ l₁ = ((merged u₁)[l₁]).2.1 := dite_eq_left hl₁'
          have hble := (decreasingIntervals_le_of_le (hmerged_spec u₁).1 hl₁' hj_lt hlj).2
          rw [hs_eq] at hs_le
          linarith
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : l₁ ≠ 0) with ⟨k, rfl⟩
          have hk_lt : k < (merged u₁).length := by simpa [n] using hl₁
          have hjk : j ≤ k := Nat.lt_succ_iff.mp hjl
          have hr_eq : r u₁ (k + 1) = ((merged u₁)[k]).1 := dite_eq_left hk_lt
          have hale := (decreasingIntervals_le_of_le (hmerged_spec u₁).1 hj_lt hk_lt hjk).1
          rw [hr_eq] at hr_le hr_gt
          have hlt_max : (1 / 2 : ℝ) * δ <
              max ((1 / 2 : ℝ) * δ) ((1 / 3 : ℝ) * dist (z c) (z u₁)) :=
            lt_of_lt_of_le (lt_of_lt_of_le hr_gt hale) haj'
          rcases lt_max_iff.mp hlt_max with h1 | h2
          · linarith
          · have hle_max : dist w (z u₁) ≤
                max ((1 / 2 : ℝ) * δ) ((1 / 3 : ℝ) * dist (z c) (z u₁)) :=
              le_trans hr_le (le_trans hale haj')
            rw [max_eq_right (le_of_lt h2)] at hle_max
            linarith
      · intro hr_small
        have hnested := dist_add_radius_le_of_ancestor z hparent_lt hparent_step hcu₂
        have htri : dist (z c) (z u₁) ≤ dist (z c) (z u₂) + dist (z u₂) (z u₁) :=
          dist_triangle _ _ _
        change r u₁ l₁ + r₀ u₂ ≤ dist (z u₁) (z u₂)
        rw [dist_comm (z u₁) (z u₂)]
        linarith
    intro u₁ l₁ hl₁ u₂ l₂ hl₂ hne
    rcases eq_or_ne u₁ u₂ with rfl | hu_ne
    · have hl_ne : l₁ ≠ l₂ := fun h ↦ hne (congrArg (u₁, ·) h)
      rcases lt_or_gt_of_ne hl_ne with hlt | hlt
      · exact Or.inl ⟨rfl, Or.inl (hsame_node u₁ l₁ l₂ hlt hl₂)⟩
      · exact Or.inl ⟨rfl, Or.inr (hsame_node u₁ l₂ l₁ hlt hl₁)⟩
    · rcases lt_or_gt_of_ne hu_ne with hu12 | hu21
      · by_cases hanc : u₁ ∈ anc u₂
        · exact Or.inr (Or.inr (Or.inl (hanc_enclose u₁ u₂ l₁ hl₁ hanc)))
        · refine Or.inr (Or.inl ?_)
          obtain ⟨w, hw, hsep_w⟩ := exists_sep_of_not_mem_ancestors hparent_lt
            hparent_none_sep hparent_some_sep hu12 hanc
          have hnested := dist_add_radius_le_of_ancestor z hparent_lt hparent_step hw
          have htri : dist (z w) (z u₁) ≤ dist (z w) (z u₂) + dist (z u₂) (z u₁) :=
            dist_triangle _ _ _
          rw [dist_comm (z u₁) (z w)] at hsep_w
          change r₀ u₁ + r₀ u₂ ≤ dist (z u₁) (z u₂)
          rw [dist_comm (z u₁) (z u₂)]
          linarith
      · by_cases hanc : u₂ ∈ anc u₁
        · exact Or.inr (Or.inr (Or.inr (hanc_enclose u₂ u₁ l₂ hl₂ hanc)))
        · refine Or.inr (Or.inl ?_)
          obtain ⟨w, hw, hsep_w⟩ := exists_sep_of_not_mem_ancestors hparent_lt
            hparent_none_sep hparent_some_sep hu21 hanc
          have hnested := dist_add_radius_le_of_ancestor z hparent_lt hparent_step hw
          have htri : dist (z w) (z u₂) ≤ dist (z w) (z u₁) + dist (z u₁) (z u₂) :=
            dist_triangle _ _ _
          rw [dist_comm (z u₂) (z w)] at hsep_w
          change r₀ u₁ + r₀ u₂ ≤ dist (z u₁) (z u₂)
          linarith
  · have hnode_bound : ∀ v : Fin m,
        (∏ l ∈ Finset.range (n v - 1), s v l) / (∏ l ∈ Finset.range (n v), r v l) ≤
          (3 * (10 : ℝ) ^ (m - 1) / prefixMinDist L z v) * (5 : ℝ) ^ (children v).card := by
      intro v
      set q := (merged v).length
      have hnum : (∏ l ∈ Finset.range (n v - 1), s v l) =
          ∏ l : Fin q, ((merged v)[l.1]).2.1 := by
        have hsub : n v - 1 = q := by simp [n, q]
        rw [hsub, ← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun l _ ↦ dite_eq_left l.2
      have hden : (∏ l ∈ Finset.range (n v), r v l) =
          (∏ l : Fin q, ((merged v)[l.1]).1) * r₀ v := by
        have hadd : n v = q + 1 := by simp [n, q]
        rw [hadd, Finset.prod_range_succ', ← Fin.prod_univ_eq_prod_range]
        congr 1
        exact Finset.prod_congr rfl fun l _ ↦ dite_eq_left l.2
      have hratio_prod : (∏ l : Fin q, ((merged v)[l.1]).2.1 / ((merged v)[l.1]).1) ≤
          (5 : ℝ) ^ (children v).card := by
        have hle_each : ∀ l ∈ (Finset.univ : Finset (Fin q)),
            ((merged v)[l.1]).2.1 / ((merged v)[l.1]).1 ≤ (5 : ℝ) ^ ((merged v)[l.1]).2.2 := by
          intro l _
          have hmem := decreasingIntervals_mem (hmerged_spec v).1 (List.getElem_mem l.2)
          have ha_pos : 0 < ((merged v)[l.1]).1 := lt_of_lt_of_le (by positivity) hmem.1
          exact (div_le_iff₀ ha_pos).mpr hmem.2.2.2.2
        have hnn_each : ∀ l ∈ (Finset.univ : Finset (Fin q)),
            0 ≤ ((merged v)[l.1]).2.1 / ((merged v)[l.1]).1 := by
          intro l _
          have hmem := decreasingIntervals_mem (hmerged_spec v).1 (List.getElem_mem l.2)
          have ha_pos : 0 < ((merged v)[l.1]).1 := lt_of_lt_of_le (by positivity) hmem.1
          exact div_nonneg (le_trans (le_of_lt ha_pos) hmem.2.1) (le_of_lt ha_pos)
        have hsum_eq : (∑ l : Fin q, ((merged v)[l.1]).2.2) = (children v).card :=
          (sum_getElem_eq_sumCounts (merged v)).trans (hmerged_spec v).2.1
        calc
          (∏ l : Fin q, ((merged v)[l.1]).2.1 / ((merged v)[l.1]).1)
            ≤ ∏ l : Fin q, (5 : ℝ) ^ ((merged v)[l.1]).2.2 :=
              Finset.prod_le_prod₀ hnn_each hle_each
          _ = (5 : ℝ) ^ (∑ l : Fin q, ((merged v)[l.1]).2.2) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ = (5 : ℝ) ^ (children v).card := by rw [hsum_eq]
      rw [hnum, hden]
      have hdiv_eq : (∏ l : Fin q, ((merged v)[l.1]).2.1) /
            ((∏ l : Fin q, ((merged v)[l.1]).1) * r₀ v) =
          (1 / r₀ v) * (∏ l : Fin q, ((merged v)[l.1]).2.1 / ((merged v)[l.1]).1) := by
        rw [div_mul_eq_div_div, ← Finset.prod_div_distrib]
        ring
      rw [hdiv_eq]
      have hprod_nn : 0 ≤ ∏ l : Fin q, ((merged v)[l.1]).2.1 / ((merged v)[l.1]).1 := by
        refine Finset.prod_nonneg fun l _ ↦ ?_
        have hmem := decreasingIntervals_mem (hmerged_spec v).1 (List.getElem_mem l.2)
        have ha_pos : 0 < ((merged v)[l.1]).1 := lt_of_lt_of_le (by positivity) hmem.1
        exact div_nonneg (le_trans (le_of_lt ha_pos) hmem.2.1) (le_of_lt ha_pos)
      have h310_nn : 0 ≤ 3 * (10 : ℝ) ^ (m - 1) / prefixMinDist L z v :=
        div_nonneg (by positivity) (le_of_lt (hD_pos v))
      exact mul_le_mul (hr₀_inv v) hratio_prod hprod_nn h310_nn
    have hnn_node : ∀ v ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ (∏ l ∈ Finset.range (n v - 1), s v l) / (∏ l ∈ Finset.range (n v), r v l) := by
      intro v _
      refine div_nonneg (Finset.prod_nonneg fun l _ ↦ ?_) (Finset.prod_nonneg fun l _ ↦ ?_)
      · dsimp [s]
        by_cases hl : l < (merged v).length
        · rw [dite_eq_left hl]
          have hmem := decreasingIntervals_mem (hmerged_spec v).1 (List.getElem_mem hl)
          linarith
        · rw [dite_eq_right hl]
      · cases l with
        | zero => exact le_of_lt (hr₀_pos v)
        | succ j =>
            dsimp [r]
            by_cases hj : j < (merged v).length
            · rw [dite_eq_left hj]
              have hmem := decreasingIntervals_mem (hmerged_spec v).1 (List.getElem_mem hj)
              linarith
            · rw [dite_eq_right hj]
    have hpow5 : (5 : ℝ) ^ (∑ v : Fin m, (children v).card) ≤ ((5 : ℝ) ^ (m - 1)) ^ m := by
      have h1 : (5 : ℝ) ^ (∑ v : Fin m, (children v).card) ≤ (5 : ℝ) ^ (m - 1) :=
        pow_le_pow_right₀ (by norm_num) hchildren_sum
      have h2 : (5 : ℝ) ^ (m - 1) ≤ ((5 : ℝ) ^ (m - 1)) ^ m :=
        le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)
      exact le_trans h1 h2
    have hD_prod_nn : 0 ≤ ∏ v : Fin m, (1 / prefixMinDist L z v) :=
      Finset.prod_nonneg fun v _ ↦ div_nonneg zero_le_one (le_of_lt (hD_pos v))
    have hpow_mul : (3 * (10 : ℝ) ^ (m - 1)) ^ m * ((5 : ℝ) ^ (m - 1)) ^ m =
        (3 * (50 : ℝ) ^ (m - 1)) ^ m := by
      rw [← mul_pow]
      congr 1
      rw [mul_assoc, ← mul_pow]
      norm_num
    calc
      (∏ u : Fin m,
          ((∏ l ∈ Finset.range (n u - 1), s u l) / (∏ l ∈ Finset.range (n u), r u l)))
        ≤ ∏ v : Fin m,
            (3 * (10 : ℝ) ^ (m - 1) / prefixMinDist L z v) * (5 : ℝ) ^ (children v).card :=
          Finset.prod_le_prod₀ hnn_node (fun v _ ↦ hnode_bound v)
      _ = (∏ v : Fin m, (3 * (10 : ℝ) ^ (m - 1) / prefixMinDist L z v)) *
            (∏ v : Fin m, (5 : ℝ) ^ (children v).card) :=
          Finset.prod_mul_distrib
      _ = ((3 * (10 : ℝ) ^ (m - 1)) ^ m * ∏ v : Fin m, (1 / prefixMinDist L z v)) *
            (5 : ℝ) ^ (∑ v : Fin m, (children v).card) := by
          rw [prod_const_mul_inv_eq, Finset.prod_pow_eq_pow_sum]
      _ ≤ ((3 * (10 : ℝ) ^ (m - 1)) ^ m * ∏ v : Fin m, (1 / prefixMinDist L z v)) *
            ((5 : ℝ) ^ (m - 1)) ^ m :=
          mul_le_mul_of_nonneg_left hpow5 (mul_nonneg (by positivity) hD_prod_nn)
      _ = ((3 * (10 : ℝ) ^ (m - 1)) ^ m * ((5 : ℝ) ^ (m - 1)) ^ m) *
            ∏ u : Fin m, (1 / prefixMinDist L z u) := by ring
      _ = (3 * (50 : ℝ) ^ (m - 1)) ^ m * ∏ u : Fin m, (1 / prefixMinDist L z u) := by
          rw [hpow_mul]

/-- Multi-scale disjoint annuli tree lemma in any pseudo-metric space `E`: for `m ≥ 1`, separation
`δ > 0`, outer scale `L ≥ 100 * δ`, and `δ`-separated points `z : Fin m → E`, there exist counts
`1 ≤ n u ≤ m` and radii `s u l, r u l` such that the open-ball annuli
`Metric.ball (z u) (r u l) \ Metric.ball (z u) (s u l)` are pairwise disjoint and satisfy the
multi-scale product bound. -/
theorem exists_disjoint_annuli_pseudoMetric
    {E : Type*} [PseudoMetricSpace E]
    {m : ℕ} (hm : 0 < m) {δ L : ℝ} (hδ : 0 < δ) (hδL : 100 * δ ≤ L)
    (z : Fin m → E) (hsep : ∀ u v, u ≠ v → δ ≤ dist (z u) (z v)) :
    ∃ (n : Fin m → ℕ) (s r : Fin m → ℕ → ℝ),
      (∀ u, 1 ≤ n u ∧ n u ≤ m) ∧
      (∀ u, ∀ l < n u - 1, 0 < s u l ∧ s u l < r u l ∧ r u l ≤ L) ∧
      (∀ u, s u (n u - 1) = 0 ∧ (1 / 2 : ℝ) * δ ≤ r u (n u - 1) ∧ r u (n u - 1) ≤ L) ∧
      (∀ u₁ l₁, l₁ < n u₁ → ∀ u₂ l₂, l₂ < n u₂ → (u₁, l₁) ≠ (u₂, l₂) →
        Disjoint (Metric.ball (z u₁) (r u₁ l₁) \ Metric.ball (z u₁) (s u₁ l₁))
          (Metric.ball (z u₂) (r u₂ l₂) \ Metric.ball (z u₂) (s u₂ l₂))) ∧
      (∏ u : Fin m,
        ((∏ l ∈ Finset.range (n u - 1), s u l) / (∏ l ∈ Finset.range (n u), r u l))) ≤
        (3 * (50 : ℝ) ^ (m - 1)) ^ m * ∏ u : Fin m, (1 / prefixMinDist L z u) := by
  obtain ⟨n, s, r, hn, hlt, hlast, hrmono, hdisj_kern, hprod⟩ :=
    exists_annuli_tree_kernel hm hδ hδL z hsep
  refine ⟨n, s, r, hn, hlt, hlast, ?_, hprod⟩
  intro u₁ l₁ hl₁ u₂ l₂ hl₂ hne
  rw [Set.disjoint_left]
  intro w hw1 hw2
  rcases hw1 with ⟨hw1r, hw1s⟩
  rcases hw2 with ⟨hw2r, hw2s⟩
  rw [Metric.mem_ball] at hw1r hw1s hw2r hw2s
  push Not at hw1s hw2s
  rcases hdisj_kern u₁ l₁ hl₁ u₂ l₂ hl₂ hne with
    ⟨rfl, hle | hle⟩ | hball_sep | henc12 | henc21
  · linarith
  · linarith
  · have hr1 := hrmono u₁ l₁ hl₁
    have hr2 := hrmono u₂ l₂ hl₂
    have htri : dist (z u₁) (z u₂) ≤ dist (z u₁) w + dist w (z u₂) := dist_triangle _ _ _
    rw [dist_comm (z u₁) w] at htri
    linarith
  · have hr2 := hrmono u₂ l₂ hl₂
    obtain ⟨h1, h2⟩ := henc12 w (le_of_lt (lt_of_lt_of_le hw2r hr2))
    rcases lt_or_ge ((1 / 2 : ℝ) * δ) (r u₁ l₁) with hgt | hle
    · exact h1 hgt ⟨hw1s, le_of_lt hw1r⟩
    · have htri : dist (z u₁) (z u₂) ≤ dist (z u₁) w + dist w (z u₂) := dist_triangle _ _ _
      rw [dist_comm (z u₁) w] at htri
      linarith [h2 hle]
  · have hr1 := hrmono u₁ l₁ hl₁
    obtain ⟨h1, h2⟩ := henc21 w (le_of_lt (lt_of_lt_of_le hw1r hr1))
    rcases lt_or_ge ((1 / 2 : ℝ) * δ) (r u₂ l₂) with hgt | hle
    · exact h1 hgt ⟨hw2s, le_of_lt hw2r⟩
    · have htri : dist (z u₂) (z u₁) ≤ dist (z u₂) w + dist w (z u₁) := dist_triangle _ _ _
      rw [dist_comm (z u₂) w] at htri
      linarith [h2 hle]

/-- Multi-scale disjoint annuli tree lemma in any normed additive commutative group `E`: for
`m ≥ 1`, separation `δ > 0`, outer scale `L ≥ 100 * δ`, and `δ`-separated points
`z : Fin m → E`, there exist counts `1 ≤ n u ≤ m` and radii `s u l, r u l` producing pairwise
disjoint open-ball annuli `Metric.ball (z u) (r u l) \ Metric.ball (z u) (s u l)` and the
multi-scale product bound. -/
theorem exists_disjoint_annuli_normed
    {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : 0 < m) {δ L : ℝ} (hδ : 0 < δ) (hδL : 100 * δ ≤ L)
    (z : Fin m → E) (hsep : ∀ u v, u ≠ v → δ ≤ dist (z u) (z v)) :
    ∃ (n : Fin m → ℕ) (s r : Fin m → ℕ → ℝ),
      (∀ u, 1 ≤ n u ∧ n u ≤ m) ∧
      (∀ u, ∀ l < n u - 1, 0 < s u l ∧ s u l < r u l ∧ r u l ≤ L) ∧
      (∀ u, s u (n u - 1) = 0 ∧ (1 / 2 : ℝ) * δ ≤ r u (n u - 1) ∧ r u (n u - 1) ≤ L) ∧
      (∀ u₁ l₁, l₁ < n u₁ → ∀ u₂ l₂, l₂ < n u₂ → (u₁, l₁) ≠ (u₂, l₂) →
        Disjoint (Metric.ball (z u₁) (r u₁ l₁) \ Metric.ball (z u₁) (s u₁ l₁))
          (Metric.ball (z u₂) (r u₂ l₂) \ Metric.ball (z u₂) (s u₂ l₂))) ∧
      (∏ u : Fin m,
        ((∏ l ∈ Finset.range (n u - 1), s u l) / (∏ l ∈ Finset.range (n u), r u l))) ≤
        (3 * (50 : ℝ) ^ (m - 1)) ^ m * ∏ u : Fin m, (1 / prefixMinDist L z u) :=
  exists_disjoint_annuli_pseudoMetric hm hδ hδL z hsep

private lemma boxAnnulus_disjoint_of_enclose {z₁ z₂ : ℝ × ℝ} {s₁ r₁ r₀₂ s₂ r₂ δ : ℝ}
    (hr₂ : r₂ ≤ r₀₂)
    (henc : ∀ w : ℝ × ℝ, dist w z₂ ≤ r₀₂ →
      ((1 / 2 : ℝ) * δ < r₁ → ¬ (s₁ ≤ dist w z₁ ∧ dist w z₁ ≤ r₁)) ∧
      (r₁ ≤ (1 / 2 : ℝ) * δ → r₁ + r₀₂ ≤ dist z₁ z₂)) :
    Disjoint (boxAnnulus z₁ s₁ r₁) (boxAnnulus z₂ s₂ r₂) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  have hw1m := boxAnnulus_subset_closedBall_diff_ball hw1
  have hw2m := boxAnnulus_subset_closedBall_diff_ball hw2
  rw [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt] at hw1m hw2m
  obtain ⟨hnot_in, hsmall⟩ := henc w (le_trans hw2m.1 hr₂)
  rcases lt_or_ge ((1 / 2 : ℝ) * δ) r₁ with hgt | hle
  · exact hnot_in hgt ⟨hw1m.2, hw1m.1⟩
  · have hbox_disj := disjoint_halfOpenBox_of_add_le_dist (hsmall hle)
    exact Set.disjoint_left.mp hbox_disj hw1.1 (halfOpenBox_mono hr₂ hw2.1)

/-- Multi-scale disjoint half-open box annuli tree lemma on `ℝ × ℝ` with the $\ell^\infty$ metric
`dist x y = max |x.1 - y.1| |x.2 - y.2|`: produces pairwise disjoint
`boxAnnulus (z u) (s u l) (r u l)` with `1 ≤ n u ≤ m` and the multi-scale product bound. -/
theorem exists_disjoint_boxAnnuli
    {m : ℕ} (hm : 0 < m) {δ L : ℝ} (hδ : 0 < δ) (hδL : 100 * δ ≤ L)
    (z : Fin m → ℝ × ℝ) (hsep : ∀ u v, u ≠ v → δ ≤ dist (z u) (z v)) :
    ∃ (n : Fin m → ℕ) (s r : Fin m → ℕ → ℝ),
      (∀ u, 1 ≤ n u ∧ n u ≤ m) ∧
      (∀ u, ∀ l < n u - 1, 0 < s u l ∧ s u l < r u l ∧ r u l ≤ L) ∧
      (∀ u, s u (n u - 1) = 0 ∧ (1 / 2 : ℝ) * δ ≤ r u (n u - 1) ∧ r u (n u - 1) ≤ L) ∧
      (∀ u₁ l₁, l₁ < n u₁ → ∀ u₂ l₂, l₂ < n u₂ → (u₁, l₁) ≠ (u₂, l₂) →
        Disjoint (boxAnnulus (z u₁) (s u₁ l₁) (r u₁ l₁))
          (boxAnnulus (z u₂) (s u₂ l₂) (r u₂ l₂))) ∧
      (∏ u : Fin m,
        ((∏ l ∈ Finset.range (n u - 1), s u l) / (∏ l ∈ Finset.range (n u), r u l))) ≤
        (3 * (50 : ℝ) ^ (m - 1)) ^ m * ∏ u : Fin m, (1 / prefixMinDist L z u) := by
  obtain ⟨n, s, r, hn, hlt, hlast, hrmono, hdisj_kern, hprod⟩ :=
    exists_annuli_tree_kernel hm hδ hδL z hsep
  refine ⟨n, s, r, hn, hlt, hlast, ?_, hprod⟩
  intro u₁ l₁ hl₁ u₂ l₂ hl₂ hne
  rcases hdisj_kern u₁ l₁ hl₁ u₂ l₂ hl₂ hne with
    ⟨rfl, hle | hle⟩ | hball_sep | henc12 | henc21
  · exact disjoint_boxAnnulus_of_le hle
  · exact (disjoint_boxAnnulus_of_le hle).symm
  · have hr1 := hrmono u₁ l₁ hl₁
    have hr2 := hrmono u₂ l₂ hl₂
    have hbox_disj :
        Disjoint (halfOpenBox (z u₁) (r u₁ l₁))
          (halfOpenBox (z u₂) (r u₂ l₂)) :=
      disjoint_halfOpenBox_of_add_le_dist (by linarith)
    exact Set.disjoint_left.mpr fun w hw1 hw2 ↦
      Set.disjoint_left.mp hbox_disj hw1.1 hw2.1
  · exact boxAnnulus_disjoint_of_enclose (hrmono u₂ l₂ hl₂) henc12
  · exact (boxAnnulus_disjoint_of_enclose (hrmono u₁ l₁ hl₁) henc21).symm

/-- Multi-scale disjoint open-ball annuli tree lemma for points in `ℝ × ℝ` equipped with Euclidean
distance via `triangularCoordToEuclidean`. -/
theorem exists_disjoint_annuli_triangular
    {m : ℕ} (hm : 0 < m) {δ L : ℝ} (hδ : 0 < δ) (hδL : 100 * δ ≤ L)
    (z : Fin m → ℝ × ℝ)
    (hsep : ∀ u v, u ≠ v →
      δ ≤ dist (triangularCoordToEuclidean (z u)) (triangularCoordToEuclidean (z v))) :
    ∃ (n : Fin m → ℕ) (s r : Fin m → ℕ → ℝ),
      (∀ u, 1 ≤ n u ∧ n u ≤ m) ∧
      (∀ u, ∀ l < n u - 1, 0 < s u l ∧ s u l < r u l ∧ r u l ≤ L) ∧
      (∀ u, s u (n u - 1) = 0 ∧ (1 / 2 : ℝ) * δ ≤ r u (n u - 1) ∧ r u (n u - 1) ≤ L) ∧
      (∀ u₁ l₁, l₁ < n u₁ → ∀ u₂ l₂, l₂ < n u₂ → (u₁, l₁) ≠ (u₂, l₂) →
        Disjoint
          (Metric.ball (triangularCoordToEuclidean (z u₁)) (r u₁ l₁) \
            Metric.ball (triangularCoordToEuclidean (z u₁)) (s u₁ l₁))
          (Metric.ball (triangularCoordToEuclidean (z u₂)) (r u₂ l₂) \
            Metric.ball (triangularCoordToEuclidean (z u₂)) (s u₂ l₂))) ∧
      (∏ u : Fin m,
        ((∏ l ∈ Finset.range (n u - 1), s u l) / (∏ l ∈ Finset.range (n u), r u l))) ≤
        (3 * (50 : ℝ) ^ (m - 1)) ^ m *
          ∏ u : Fin m, (1 / prefixMinDist L (fun v ↦ triangularCoordToEuclidean (z v)) u) :=
  exists_disjoint_annuli_normed hm hδ hδL (fun v ↦ triangularCoordToEuclidean (z v)) hsep

end MainTheorems

end EuclideanGeometry
