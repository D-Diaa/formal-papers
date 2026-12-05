module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Basic

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Average

/-!
# Centered Parabolic Cylinders, Campanato Regularity, and Parabolic Hausdorff Measure

For finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)` and space-time
`EuclideanSpace ℝ (Fin n) × ℝ`, this module develops the geometry and regularity theory of
centered parabolic cylinders
$$Q_r(x, t) = B_r(x) \times (t - r^2 / 2, t + r^2 / 2),$$
the parabolic $L^p$ ($1 \le p < \infty$) Campanato characterization of local parabolic Hölder
continuity, the centered-cylinder parabolic Hausdorff outer measure $\mathcal{P}^s$, and the
parabolic Vitali covering lemma together with the local $L^1$ upper-density vanishing theorem
for $\mathcal{P}^s$ ($s < n + 2$).

## Main declarations

* `PDE.Parabolic.parabolicCylinder`: the centered open parabolic cylinder
  `Metric.ball x r ×ˢ Set.Ioo (t - r ^ 2 / 2) (t + r ^ 2 / 2)`.
* `PDE.Parabolic.parabolicDist`: the parabolic distance
  `dist x y + √|t - s|` on `E × ℝ`, bridging with `TauCeti.ParabolicSpaceTime`.
* `PDE.Parabolic.exists_disjoint_subfamily_covering_enlargement_parabolicCylinder`,
  `PDE.Parabolic.exists_disjoint_subfamily_five_covering_parabolicCylinder`:
  the parabolic Vitali covering lemma for centered parabolic cylinders.
* `PDE.Parabolic.exists_parabolicHolder_ae_eq_of_campanato`:
  the parabolic $L^p$ Campanato regularity theorem yielding an almost-everywhere equal
  representative satisfying parabolic $\alpha$-Hölder, continuity, Euclidean $(\alpha / 2)$-Hölder,
  and uniform boundedness estimates on $Q_{r_0}(x_0, t_0)$.
* `PDE.Parabolic.parabolicHausdorffPreMeasure`,
  `PDE.Parabolic.parabolicHausdorffMeasure`: the centered-cylinder $s$-dimensional
  parabolic Hausdorff outer measure $\mathcal{P}^s$.
* `PDE.Parabolic.parabolicHausdorffMeasure_eq_zero_of_limsup_density_pos`,
  `PDE.Parabolic.parabolicHausdorffMeasure_eq_zero_of_not_tendsto_density`:
  vanishing of $\mathcal{P}^s$ on the upper-density set of a nonnegative locally integrable
  function for $s < n + 2$.
-/

public section
noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PDE.Parabolic

section Cylinder

variable {E : Type*} [PseudoMetricSpace E]

/-- The centered open parabolic cylinder
`Q_r(x, t) = B_r(x) × (t - r^2 / 2, t + r^2 / 2)` in space-time `E × ℝ`. -/
def parabolicCylinder (x : E) (t r : ℝ) : Set (E × ℝ) :=
  Metric.ball x r ×ˢ Set.Ioo (t - r ^ 2 / 2) (t + r ^ 2 / 2)

/-- Definitional unfolding of `parabolicCylinder`. -/
theorem parabolicCylinder_def (x : E) (t r : ℝ) :
    parabolicCylinder x t r = Metric.ball x r ×ˢ Set.Ioo (t - r ^ 2 / 2) (t + r ^ 2 / 2) := (rfl)

/-- Membership in `parabolicCylinder x t r` unfolds to spatial ball and temporal interval bounds. -/
@[simp, grind =]
theorem mem_parabolicCylinder {x : E} {t r : ℝ} {z : E × ℝ} :
    z ∈ parabolicCylinder x t r ↔ dist z.1 x < r ∧ t - r ^ 2 / 2 < z.2 ∧ z.2 < t + r ^ 2 / 2 := by
  simp [parabolicCylinder, mem_prod, mem_ball, mem_Ioo]

/-- A centered parabolic cylinder is open in the product topology on `E × ℝ`. -/
theorem isOpen_parabolicCylinder (x : E) (t r : ℝ) : IsOpen (parabolicCylinder x t r) :=
  isOpen_ball.prod isOpen_Ioo

/-- For nonpositive radius, the centered parabolic cylinder is empty. -/
theorem parabolicCylinder_eq_empty_of_nonpos {x : E} {t r : ℝ} (hr : r ≤ 0) :
    parabolicCylinder x t r = ∅ := by
  rw [parabolicCylinder_def, ball_eq_empty.2 hr, empty_prod]

/-- The centered parabolic cylinder of radius `0` is empty. -/
@[simp]
theorem parabolicCylinder_zero (x : E) (t : ℝ) : parabolicCylinder x t 0 = ∅ :=
  parabolicCylinder_eq_empty_of_nonpos le_rfl

/-- The center `(x, t)` belongs to `parabolicCylinder x t r` if and only if `0 < r`. -/
theorem center_mem_parabolicCylinder_iff {x : E} {t r : ℝ} :
    (x, t) ∈ parabolicCylinder x t r ↔ 0 < r := by
  rw [mem_parabolicCylinder, dist_self]
  exact ⟨fun h ↦ h.1, fun hr ↦ ⟨hr, by linarith [sq_pos_of_pos hr], by linarith [sq_pos_of_pos hr]⟩⟩

/-- A centered parabolic cylinder of positive radius is nonempty. -/
theorem parabolicCylinder_nonempty {x : E} {t r : ℝ} (hr : 0 < r) :
    (parabolicCylinder x t r).Nonempty := ⟨(x, t), center_mem_parabolicCylinder_iff.2 hr⟩

/-- Parabolic distance on `E × ℝ`, defined via `TauCeti.ParabolicSpaceTime.ofCoords`. -/
def parabolicDist (z w : E × ℝ) : ℝ :=
  dist (TauCeti.ParabolicSpaceTime.ofCoords z.1 z.2) (TauCeti.ParabolicSpaceTime.ofCoords w.1 w.2)

/-- Definitional unfolding of `parabolicDist` via `TauCeti.ParabolicSpaceTime.ofCoords`. -/
theorem parabolicDist_def (z w : E × ℝ) :
    parabolicDist z w = dist (TauCeti.ParabolicSpaceTime.ofCoords z.1 z.2)
      (TauCeti.ParabolicSpaceTime.ofCoords w.1 w.2) := (rfl)

/-- Explicit formula `parabolicDist z w = dist z.1 w.1 + √|z.2 - w.2|`. -/
@[simp, grind =]
theorem parabolicDist_eq (z w : E × ℝ) : parabolicDist z w = dist z.1 w.1 + √|z.2 - w.2| :=
  TauCeti.ParabolicSpaceTime.dist_ofCoords z.1 w.1 z.2 w.2

/-- `parabolicDist` vanishes on the diagonal. -/
theorem parabolicDist_self (z : E × ℝ) : parabolicDist z z = 0 := by simp

/-- Symmetry of `parabolicDist`. -/
theorem parabolicDist_comm (z w : E × ℝ) : parabolicDist z w = parabolicDist w z := dist_comm _ _

/-- Nonnegativity of `parabolicDist`. -/
theorem parabolicDist_nonneg (z w : E × ℝ) : 0 ≤ parabolicDist z w := dist_nonneg

/-- Triangle inequality for `parabolicDist`. -/
theorem parabolicDist_triangle (z u w : E × ℝ) :
    parabolicDist z w ≤ parabolicDist z u + parabolicDist u w := dist_triangle _ _ _

/-- Nested inclusion for centered parabolic cylinders: if `dist x x₀ + r ≤ R` and
`|t - t₀| + r ^ 2 / 2 ≤ R ^ 2 / 2`, then `parabolicCylinder x t r ⊆ parabolicCylinder x₀ t₀ R`. -/
theorem parabolicCylinder_subset_parabolicCylinder {x x₀ : E} {t t₀ r R : ℝ}
    (hx : dist x x₀ + r ≤ R) (ht : |t - t₀| + r ^ 2 / 2 ≤ R ^ 2 / 2) :
    parabolicCylinder x t r ⊆ parabolicCylinder x₀ t₀ R := fun z hz ↦ by
  rw [mem_parabolicCylinder] at hz ⊢
  exact ⟨(dist_triangle z.1 x x₀).trans_lt (by linarith [hz.1]),
    by linarith [neg_abs_le (t - t₀), hz.2.1], by linarith [le_abs_self (t - t₀), hz.2.2]⟩

/-- Concentric monotonicity of centered parabolic cylinders in the radius. -/
theorem parabolicCylinder_mono {x : E} {t r R : ℝ} (hrR : r ≤ R) :
    parabolicCylinder x t r ⊆ parabolicCylinder x t R := by
  rcases le_or_gt r 0 with hr0 | hr0
  · simp [parabolicCylinder_eq_empty_of_nonpos hr0]
  · refine parabolicCylinder_subset_parabolicCylinder (by simp [hrR]) ?_
    simp only [sub_self, abs_zero, zero_add]; linarith [sq_le_sq' (by linarith) hrR]

/-- Every cylinder `parabolicCylinder z.1 z.2 r` with `z ∈ parabolicCylinder x₀ t₀ r₀` and
`0 ≤ r ≤ r₁` is contained in `parabolicCylinder x₀ t₀ (r₀ + r₁)` when `0 < r₀`. -/
theorem parabolicCylinder_subset_add_radius {x₀ : E} {t₀ r₀ r₁ r : ℝ} (hr₀ : 0 < r₀)
    {z : E × ℝ} (hz : z ∈ parabolicCylinder x₀ t₀ r₀) (hr0 : 0 ≤ r) (hrr₁ : r ≤ r₁) :
    parabolicCylinder z.1 z.2 r ⊆ parabolicCylinder x₀ t₀ (r₀ + r₁) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · rw [mem_parabolicCylinder] at hz
    refine parabolicCylinder_subset_parabolicCylinder (by linarith [hz.1]) ?_
    have habs : |z.2 - t₀| ≤ r₀ ^ 2 / 2 := (abs_lt.2 ⟨by linarith, by linarith⟩).le
    nlinarith [sq_le_sq' (by linarith : -r₁ ≤ r) hrr₁, mul_nonneg hr₀.le (hr0.trans hrr₁)]

/-- Parabolic Vitali covering lemma for centered parabolic cylinders: from any family of centered
parabolic cylinders with uniformly bounded radii, one can extract a pairwise disjoint subfamily
whose `τ`-dilations cover the original family for every `τ > 3` (in particular `τ = 5`). -/
theorem exists_disjoint_subfamily_covering_enlargement_parabolicCylinder {ι : Type*}
    (t : Set ι) (c : ι → E × ℝ) (r : ι → ℝ) (R : ℝ) (hr : ∀ i ∈ t, r i ≤ R) (τ : ℝ) (hτ : 3 < τ) :
    ∃ u ⊆ t, (u.PairwiseDisjoint fun i ↦ parabolicCylinder (c i).1 (c i).2 (r i)) ∧
      ∀ i ∈ t, ∃ j ∈ u,
        parabolicCylinder (c i).1 (c i).2 (r i) ⊆ parabolicCylinder (c j).1 (c j).2 (τ * r j) := by
  rcases eq_empty_or_nonempty t with rfl | ht_ne
  · exact ⟨∅, Subset.rfl, pairwiseDisjoint_empty, by simp⟩
  by_cases! hneg : ∀ i ∈ t, r i ≤ 0
  · refine ⟨t, Subset.rfl, fun i hi _ _ _ ↦ ?_, fun i hi ↦ ⟨i, hi, ?_⟩⟩ <;>
      simp [Function.onFun, parabolicCylinder_eq_empty_of_nonpos (hneg i hi)]
  let t' := {i ∈ t | 0 < r i}
  obtain ⟨u, hut', u_disj, hu⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun i ↦ parabolicCylinder (c i).1 (c i).2 (r i)) t' r ((τ - 1) / 2) (by linarith)
    (fun _ hi ↦ hi.2.le) R (fun i hi ↦ hr i hi.1) (fun _ hi ↦ parabolicCylinder_nonempty hi.2)
  have hcover : ∀ i ∈ t', ∃ j ∈ u,
      parabolicCylinder (c i).1 (c i).2 (r i) ⊆ parabolicCylinder (c j).1 (c j).2 (τ * r j) := by
    intro i hi
    obtain ⟨j, hju, ⟨w, hwi, hwj⟩, hij⟩ := hu i hi
    have hrj : 0 < r j := (hut' hju).2
    have hri : 0 < r i := hi.2
    rw [mem_parabolicCylinder] at hwi hwj
    refine ⟨j, hju, parabolicCylinder_subset_parabolicCylinder
      (by linarith [dist_triangle_left (c i).1 (c j).1 w.1, hwi.1, hwj.1]) ?_⟩
    have habs : |(c i).2 - (c j).2| ≤ (r i) ^ 2 / 2 + (r j) ^ 2 / 2 :=
      (abs_lt.2 ⟨by linarith, by linarith⟩).le
    have hsq : (r i) ^ 2 ≤ ((τ - 1) / 2 * r j) ^ 2 := sq_le_sq' (by linarith) hij
    nlinarith [show ((τ - 1) / 2) ^ 2 + 1 / 2 ≤ τ ^ 2 / 2 by nlinarith, sq_nonneg (r j)]
  refine ⟨u, hut'.trans fun _ hi ↦ hi.1, u_disj, fun i hi ↦ ?_⟩
  rcases lt_or_ge 0 (r i) with hri | hri
  · exact hcover i ⟨hi, hri⟩
  · obtain ⟨i₀, hi₀t, hi₀r⟩ := hneg; obtain ⟨j, hju, -⟩ := hcover i₀ ⟨hi₀t, hi₀r⟩
    exact ⟨j, hju, by simp [parabolicCylinder_eq_empty_of_nonpos hri]⟩

/-- Parabolic Vitali 5-covering lemma with explicit factor `5`. -/
theorem exists_disjoint_subfamily_five_covering_parabolicCylinder {ι : Type*}
    (t : Set ι) (c : ι → E × ℝ) (r : ι → ℝ) (R : ℝ) (hr : ∀ i ∈ t, r i ≤ R) :
    ∃ u ⊆ t, (u.PairwiseDisjoint fun i ↦ parabolicCylinder (c i).1 (c i).2 (r i)) ∧
      ∀ i ∈ t, ∃ j ∈ u,
        parabolicCylinder (c i).1 (c i).2 (r i) ⊆ parabolicCylinder (c j).1 (c j).2 (5 * r j) :=
  exists_disjoint_subfamily_covering_enlargement_parabolicCylinder t c r R hr 5 (by norm_num)

end Cylinder

section MetricCylinder

variable {E : Type*} [MetricSpace E]

/-- Separation of points for `parabolicDist` on a metric space `E`. -/
theorem eq_of_parabolicDist_eq_zero {z w : E × ℝ} (h : parabolicDist z w = 0) : z = w := by
  rw [parabolicDist_eq] at h
  have hx : dist z.1 w.1 = 0 :=
    le_antisymm (by linarith [Real.sqrt_nonneg |z.2 - w.2|]) dist_nonneg
  have htabs : |z.2 - w.2| = 0 := (Real.sqrt_eq_zero (abs_nonneg _)).1 (by linarith)
  exact Prod.ext (dist_eq_zero.1 hx) (sub_eq_zero.1 (abs_eq_zero.1 htabs))

/-- On a metric space `E`, `parabolicDist z w = 0` if and only if `z = w`. -/
theorem parabolicDist_eq_zero {z w : E × ℝ} : parabolicDist z w = 0 ↔ z = w :=
  ⟨eq_of_parabolicDist_eq_zero, by rintro rfl; exact parabolicDist_self _⟩

end MetricCylinder

section MeasurableCylinder

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A centered parabolic cylinder is measurable with respect to the product σ-algebra. -/
theorem measurableSet_parabolicCylinder (x : E) (t r : ℝ) :
    MeasurableSet (parabolicCylinder x t r) := measurableSet_ball.prod measurableSet_Ioo

end MeasurableCylinder

section EuclideanVolume

variable {n : ℕ}

/-- Lebesgue volume of a centered parabolic cylinder in `EuclideanSpace ℝ (Fin n) × ℝ` for
`n ≥ 1` and `0 ≤ r`: `volume (Q_r(x, t)) = r^(n + 2) * volume (B_1(0))`. -/
theorem volume_parabolicCylinder [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : volume (parabolicCylinder x t r) =
      ENNReal.ofReal (r ^ (n + 2)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (NeZero.pos n)
  rw [parabolicCylinder_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    show t + r ^ 2 / 2 - (t - r ^ 2 / 2) = r ^ 2 by ring]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rw [Measure.addHaar_ball_of_pos volume x hr_pos, finrank_euclideanSpace_fin, mul_right_comm,
      ← ENNReal.ofReal_mul (pow_nonneg hr n), ← pow_add]

/-- Real-valued Lebesgue volume of a centered parabolic cylinder in
`EuclideanSpace ℝ (Fin n) × ℝ` for `n ≥ 1` and `0 ≤ r`. -/
theorem volume_real_parabolicCylinder [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : volume.real (parabolicCylinder x t r) =
      r ^ (n + 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, volume_parabolicCylinder x t hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), ← measureReal_def]

/-- A centered parabolic cylinder of positive radius in `EuclideanSpace ℝ (Fin n) × ℝ` has
strictly positive Lebesgue volume. -/
theorem volume_parabolicCylinder_pos (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {r : ℝ}
    (hr : 0 < r) : 0 < volume (parabolicCylinder x t r) :=
  (isOpen_parabolicCylinder x t r).measure_pos volume (parabolicCylinder_nonempty hr)

/-- A centered parabolic cylinder in `EuclideanSpace ℝ (Fin n) × ℝ` has finite Lebesgue volume. -/
theorem volume_parabolicCylinder_lt_top (x : EuclideanSpace ℝ (Fin n)) (t r : ℝ) :
    volume (parabolicCylinder x t r) < ⊤ := by
  rw [parabolicCylinder_def, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top

/-- A centered parabolic cylinder of positive radius has strictly positive real volume. -/
theorem volume_real_parabolicCylinder_pos (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) {r : ℝ}
    (hr : 0 < r) : 0 < volume.real (parabolicCylinder x t r) :=
  ENNReal.toReal_pos (volume_parabolicCylinder_pos x t hr).ne'
    (volume_parabolicCylinder_lt_top x t r).ne

private lemma volume_real_parabolicCylinder_div_le_two_pow [NeZero n]
    (x y : EuclideanSpace ℝ (Fin n)) (t s : ℝ) {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hRr : R ≤ 2 * r) :
    volume.real (parabolicCylinder x t R) / volume.real (parabolicCylinder y s r) ≤
      2 ^ (n + 2) := by
  have hb_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [volume_real_parabolicCylinder x t hR, volume_real_parabolicCylinder y s hr.le,
    mul_div_mul_right _ _ hb_pos.ne', ← div_pow]
  exact pow_le_pow_left₀ (div_nonneg hR hr.le) ((div_le_iff₀ hr).2 (by linarith)) (n + 2)

end EuclideanVolume

section ParabolicBoxHelper

private structure ParabolicBox (n : ℕ) where
  ofPair :: toPair : EuclideanSpace ℝ (Fin n) × ℝ

private lemma sqrt_two_mul_abs_sub_le (a b c : ℝ) :
    √(2 * |a - c|) ≤ √(2 * |a - b|) + √(2 * |b - c|) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √(2 * |a - b|) + √(2 * |b - c|))]
  refine Real.sqrt_le_sqrt ?_
  have habc : |a - c| ≤ |a - b| + |b - c| := abs_sub_le a b c
  have hprod : 0 ≤ √(2 * |a - b|) * √(2 * |b - c|) := by positivity
  calc 2 * |a - c| ≤ 2 * |a - b| + 2 * |b - c| := by linarith
    _ = √(2 * |a - b|) ^ 2 + √(2 * |b - c|) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    _ ≤ (√(2 * |a - b|) + √(2 * |b - c|)) ^ 2 := by nlinarith

private instance instMetricSpaceParabolicBox {n : ℕ} : MetricSpace (ParabolicBox n) where
  dist z w := max (dist z.toPair.1 w.toPair.1) (√(2 * |z.toPair.2 - w.toPair.2|))
  dist_self _ := by simp
  dist_comm _ _ := by simp [dist_comm, abs_sub_comm]
  dist_triangle z u w := max_le
    ((dist_triangle z.toPair.1 u.toPair.1 w.toPair.1).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((sqrt_two_mul_abs_sub_le z.toPair.2 u.toPair.2 w.toPair.2).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))
  eq_of_dist_eq_zero {z w} h := by
    have hx : z.toPair.1 = w.toPair.1 := dist_le_zero.1 ((le_max_left _ _).trans h.le)
    have hsqrt0 : √(2 * |z.toPair.2 - w.toPair.2|) = 0 :=
      le_antisymm ((le_max_right _ _).trans h.le) (Real.sqrt_nonneg _)
    have ht0 : 2 * |z.toPair.2 - w.toPair.2| = 0 := (Real.sqrt_eq_zero (by positivity)).1 hsqrt0
    cases z; cases w; congr 1
    exact Prod.ext hx (sub_eq_zero.1 (abs_eq_zero.1 (by linarith)))

private def parabolicBoxHomeomorph {n : ℕ} :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₜ ParabolicBox n where
  toFun := ParabolicBox.ofPair
  invFun := ParabolicBox.toPair
  left_inv _ := rfl
  right_inv z := by cases z; rfl
  continuous_toFun := Metric.continuous_iff.2 fun z ε hε ↦
    ⟨min ε (ε ^ 2 / 2), lt_min hε (by positivity), fun w hw ↦ by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hw
      refine max_lt (hw.1.trans_le (min_le_left _ _)) ?_; rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [hw.2.trans_le (min_le_right _ _)])⟩
  continuous_invFun := Metric.continuous_iff.2 fun z ε hε ↦
    ⟨min ε (√(2 * ε)), lt_min hε (by positivity), fun w hw ↦ by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨((le_max_left _ _).trans_lt hw).trans_le (min_le_left _ _), ?_⟩
      have hsq : √(2 * |w.toPair.2 - z.toPair.2|) ^ 2 < √(2 * ε) ^ 2 :=
        sq_lt_sq' ((neg_lt_zero.2 (Real.sqrt_pos.2 (by positivity))).trans_le (Real.sqrt_nonneg _))
          (((le_max_right _ _).trans_lt hw).trans_le (min_le_right _ _))
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      rw [Real.dist_eq]; linarith⟩

private instance instMeasurableSpaceParabolicBox {n : ℕ} : MeasurableSpace (ParabolicBox n) :=
  borel (ParabolicBox n)

private instance instBorelSpaceParabolicBox {n : ℕ} : BorelSpace (ParabolicBox n) := ⟨rfl⟩

private instance instSecondCountableTopologyParabolicBox {n : ℕ} :
    SecondCountableTopology (ParabolicBox n) :=
  parabolicBoxHomeomorph.symm.secondCountableTopology

private lemma preimage_ball_parabolicBox {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × ℝ) (r : ℝ) :
    parabolicBoxHomeomorph ⁻¹' Metric.ball (ParabolicBox.ofPair z) r =
      parabolicCylinder z.1 z.2 r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr, preimage_empty, parabolicCylinder_eq_empty_of_nonpos hr]
  · ext w; simp only [mem_preimage, Metric.mem_ball, mem_parabolicCylinder]
    change max (dist w.1 z.1) (√(2 * |w.2 - z.2|)) < r ↔ _; rw [max_lt_iff]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * |w.2 - z.2|)]) h
      rw [Real.sq_sqrt (by positivity)] at hsq
      obtain ⟨h1, h2⟩ := abs_lt.1 (show |w.2 - z.2| < r ^ 2 / 2 by linarith)
      exact ⟨by linarith, by linarith⟩
    · have habs : |w.2 - z.2| < r ^ 2 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

private lemma preimage_closedBall_parabolicBox {n : ℕ}
    (z : EuclideanSpace ℝ (Fin n) × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    parabolicBoxHomeomorph ⁻¹' Metric.closedBall (ParabolicBox.ofPair z) r =
      Metric.closedBall z.1 r ×ˢ Set.Icc (z.2 - r ^ 2 / 2) (z.2 + r ^ 2 / 2) := by
  ext w; simp only [mem_preimage, Metric.mem_closedBall, mem_prod, mem_Icc]
  change max (dist w.1 z.1) (√(2 * |w.2 - z.2|)) ≤ r ↔ _; rw [max_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * |w.2 - z.2|)]) h
    rw [Real.sq_sqrt (by positivity)] at hsq
    obtain ⟨h1, h2⟩ := abs_le.1 (show |w.2 - z.2| ≤ r ^ 2 / 2 by linarith)
    exact ⟨by linarith, by linarith⟩
  · have habs : |w.2 - z.2| ≤ r ^ 2 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt (by linarith)

end ParabolicBoxHelper

section ParabolicCampanato

variable {n : ℕ} [NeZero n]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma one_sub_two_rpow_neg_pos {α : ℝ} (hα : 0 < α) : 0 < 1 - (2 : ℝ) ^ (-α) :=
  sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα))

private lemma ae_tendsto_average_parabolicCylinder
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F} (hf : LocallyIntegrable f volume) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)),
      Tendsto (fun r ↦ ⨍ w in parabolicCylinder z.1 z.2 r, f w) (𝓝[>] 0) (𝓝 (f z)) := by
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ᵐ ParabolicBox n :=
    parabolicBoxHomeomorph.toMeasurableEquiv
  let μ : Measure (ParabolicBox n) := Measure.map e volume
  have he_mp : MeasurePreserving e volume μ := ⟨e.measurable, rfl⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (NeZero.pos n)
  have h_closed_eq_open : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ, ∀ {r : ℝ}, 0 < r →
      volume (e ⁻¹' Metric.closedBall (e z) r) = volume (parabolicCylinder z.1 z.2 r) := by
    intro z r hr
    change volume (parabolicBoxHomeomorph ⁻¹' Metric.closedBall (ParabolicBox.ofPair z) r) = _
    rw [preimage_closedBall_parabolicBox z hr.le, parabolicCylinder_def, Measure.volume_eq_prod,
      Measure.prod_prod, Measure.prod_prod, Measure.addHaar_closedBall_eq_addHaar_ball,
      Real.volume_Icc, Real.volume_Ioo]
  have hμ_cb : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ, ∀ {r : ℝ}, 0 < r →
      μ (Metric.closedBall (e z) r) = volume (parabolicCylinder z.1 z.2 r) := fun z {r} hr ↦ by
    rw [← he_mp.measure_preimage measurableSet_closedBall.nullMeasurableSet, h_closed_eq_open z hr]
  have h3_scale : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ, ∀ {r : ℝ}, 0 < r →
      μ (Metric.closedBall (e z) (3 * r)) ≤
        (3 ^ (n + 2) : ℝ≥0) * μ (Metric.closedBall (e z) r) := fun z {r} hr ↦ by
    rw [hμ_cb z (by positivity), hμ_cb z hr, volume_parabolicCylinder z.1 z.2 (by positivity),
      volume_parabolicCylinder z.1 z.2 hr.le]
    have h3 : ENNReal.ofReal ((3 * r) ^ (n + 2)) =
        ((3 ^ (n + 2) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (r ^ (n + 2)) := by
      rw [mul_pow, ENNReal.ofReal_mul (by positivity)]; congr 1
      simp [ENNReal.ofReal_pow zero_le_three]
    rw [h3, mul_assoc]
  have : IsLocallyFiniteMeasure μ := ⟨fun p ↦ by
    obtain ⟨z, rfl⟩ := e.surjective p
    exact ⟨Metric.ball (e z) 1, Metric.ball_mem_nhds _ zero_lt_one,
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        ((hμ_cb z zero_lt_one).trans_lt (volume_parabolicCylinder_lt_top z.1 z.2 1))⟩⟩
  have hDoub : ∀ p : ParabolicBox n, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      μ (Metric.closedBall p (3 * r)) ≤ (3 ^ (n + 2) : ℝ≥0) * μ (Metric.closedBall p r) := by
    intro p; obtain ⟨z, rfl⟩ := e.surjective p; refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using h3_scale z hr
  let v : VitaliFamily μ := Vitali.vitaliFamily μ (3 ^ (n + 2)) hDoub
  have hf_loc : LocallyIntegrable (f ∘ e.symm) μ := by
    intro p; obtain ⟨z, rfl⟩ := e.surjective p; obtain ⟨s, hs_nhds, hs_int⟩ := hf z
    refine ⟨e.symm ⁻¹' s, parabolicBoxHomeomorph.symm.continuous.continuousAt.preimage_mem_nhds
      (by simpa [e] using hs_nhds), ?_⟩
    have hcomp : ((f ∘ e.symm) ∘ e) = f := by ext y; simp
    have hpre : e ⁻¹' (e.symm ⁻¹' s) = s := by ext y; simp
    change Integrable (f ∘ e.symm) (μ.restrict (e.symm ⁻¹' s))
    rw [← (he_mp.restrict_preimage_emb e.measurableEmbedding (e.symm ⁻¹' s)).integrable_comp_emb
      e.measurableEmbedding, hpre]
    simpa [hcomp] using hs_int.integrable
  have hae' := ae_of_ae_map e.measurable.aemeasurable (v.ae_tendsto_average hf_loc)
  filter_upwards [hae'] with z hz
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at hz
  have hfilter : Tendsto (fun r ↦ Metric.closedBall (e z) r) (𝓝[>] 0) (v.filterAt (e z)) := by
    rw [v.tendsto_filterAt_iff]; refine ⟨?_, fun ε hε ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact ⟨isClosed_closedBall, (Metric.nonempty_ball.2 hr).mono
        Metric.ball_subset_interior_closedBall, ⟨r, Subset.rfl, h3_scale z hr⟩⟩
    · filter_upwards [Ioc_mem_nhdsGT hε] with _ hr using Metric.closedBall_subset_closedBall hr.2
  refine (hz.comp hfilter).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply]
  have hmap : volume.map e = (1 : ℝ≥0∞) • μ := by simp [μ]
  have havg1 := TauCeti.setAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero
    ENNReal.one_ne_top (f ∘ e.symm) (Metric.closedBall (e z) r)
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at havg1; rw [← havg1]
  refine setAverage_congr (ae_eq_of_subset_of_measure_ge ?_ (h_closed_eq_open z hr).le
    (measurableSet_parabolicCylinder z.1 z.2 r).nullMeasurableSet ?_).symm
  · have hsub : parabolicBoxHomeomorph ⁻¹' Metric.ball (ParabolicBox.ofPair z) r ⊆
        parabolicBoxHomeomorph ⁻¹' Metric.closedBall (ParabolicBox.ofPair z) r :=
      preimage_mono Metric.ball_subset_closedBall
    rwa [preimage_ball_parabolicBox z r] at hsub
  · rw [h_closed_eq_open z hr]; exact (volume_parabolicCylinder_lt_top z.1 z.2 r).ne

private lemma norm_setAverage_parabolicCylinder_sub_le_of_le_two_mul
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F} {x y : EuclideanSpace ℝ (Fin n)} {t s ε r M α : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hsub : parabolicCylinder y s ε ⊆ parabolicCylinder x t r)
    (hrε : r ≤ 2 * ε) (hf : IntegrableOn f (parabolicCylinder x t r) volume)
    (hosc : ⨍ z in parabolicCylinder x t r,
      ‖f z - ⨍ w in parabolicCylinder x t r, f w‖ ≤ M * r ^ α) :
    ‖(⨍ z in parabolicCylinder y s ε, f z) - ⨍ z in parabolicCylinder x t r, f z‖ ≤
      2 ^ (n + 2) * (M * r ^ α) :=
  (TauCeti.norm_setAverage_sub_le_of_subset hsub (volume_parabolicCylinder_pos y s hε).ne'
    (volume_parabolicCylinder_lt_top x t r).ne hf _).trans <|
    mul_le_mul (volume_real_parabolicCylinder_div_le_two_pow x y t s hε hr.le hrε) hosc
      (average_nonneg fun _ ↦ norm_nonneg _) (by positivity)

private lemma norm_setAverage_parabolicCylinder_sub_le
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F} {x : EuclideanSpace ℝ (Fin n)} {t M α ρ : ℝ}
    (hα : 0 < α) (hf : IntegrableOn f (parabolicCylinder x t ρ) volume)
    (hosc : ∀ r, 0 < r → r ≤ ρ →
      ⨍ z in parabolicCylinder x t r, ‖f z - ⨍ w in parabolicCylinder x t r, f w‖ ≤ M * r ^ α)
    {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) (hrρ : r ≤ ρ) :
    ‖(⨍ z in parabolicCylinder x t ε, f z) - ⨍ z in parabolicCylinder x t r, f z‖ ≤
      2 ^ (n + 2) / (1 - 2 ^ (-α)) * (M * r ^ α) := by
  set D : ℝ := 2 ^ (n + 2); set C : ℝ := D / (1 - 2 ^ (-α))
  have hq := one_sub_two_rpow_neg_pos hα
  have hC : D ≤ C :=
    le_div_self (by positivity) hq (sub_le_self _ (Real.rpow_pos_of_pos two_pos _).le)
  have hCq : C * 2 ^ (-α) + D = C := by simp only [C]; field_simp [hq.ne']; ring
  have hM : ∀ r, 0 < r → r ≤ ρ → 0 ≤ M * r ^ α := fun r hr hrρ ↦
    (average_nonneg fun _ ↦ norm_nonneg _).trans (hosc r hr hrρ)
  have hint : ∀ r ≤ ρ, IntegrableOn f (parabolicCylinder x t r) volume := fun _ hrρ ↦
    hf.mono_set (parabolicCylinder_mono hrρ)
  have key : ∀ k : ℕ, ∀ r, 0 < r → r ≤ ρ → ∀ ε, r / 2 ^ k ≤ ε → ε ≤ r →
      ‖(⨍ z in parabolicCylinder x t ε, f z) - ⨍ z in parabolicCylinder x t r, f z‖ ≤
        C * (M * r ^ α) := by
    intro k; induction k with
    | zero =>
      intro r hr hrρ ε h1 h2; obtain rfl : ε = r := le_antisymm h2 (by simpa using h1)
      simpa using mul_nonneg ((by positivity : (0 : ℝ) ≤ D).trans hC) (hM ε hr hrρ)
    | succ k ih =>
      intro r hr hrρ ε h1 h2
      have hε' : 0 < ε := (by positivity : 0 < r / 2 ^ (k + 1)).trans_le h1
      rcases le_or_gt (r / 2) ε with h | h
      · exact (norm_setAverage_parabolicCylinder_sub_le_of_le_two_mul hε' hr
          (parabolicCylinder_mono h2) (by linarith) (hint r hrρ) (hosc r hr hrρ)).trans
          (mul_le_mul_of_nonneg_right hC (hM r hr hrρ))
      have h3 := ih (r / 2) (half_pos hr) (by linarith) ε (by rwa [div_div, ← pow_succ']) h.le
      have h4 := norm_setAverage_parabolicCylinder_sub_le_of_le_two_mul (half_pos hr) hr
        (parabolicCylinder_mono (half_le_self hr.le)) (by linarith) (hint r hrρ) (hosc r hr hrρ)
      calc ‖(⨍ z in parabolicCylinder x t ε, f z) - ⨍ z in parabolicCylinder x t r, f z‖
          ≤ ‖(⨍ z in parabolicCylinder x t ε, f z) -
              ⨍ z in parabolicCylinder x t (r / 2), f z‖ +
            ‖(⨍ z in parabolicCylinder x t (r / 2), f z) -
              ⨍ z in parabolicCylinder x t r, f z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * (M * (r / 2) ^ α) + D * (M * r ^ α) := add_le_add h3 h4
        _ = (C * 2 ^ (-α) + D) * (M * r ^ α) := by
            rw [Real.div_rpow hr.le zero_le_two, Real.rpow_neg zero_le_two]; ring
        _ = C * (M * r ^ α) := by rw [hCq]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (hε.trans_le hεr)) one_half_lt_one
  refine key k r (hε.trans_le hεr) hrρ ε ?_ hεr
  calc r / 2 ^ k = (1 / 2) ^ k * r := by rw [one_div_pow]; ring
    _ ≤ ε := ((lt_div_iff₀ (hε.trans_le hεr)).1 hk).le

private def parabolicPreciseRep (f : EuclideanSpace ℝ (Fin n) × ℝ → F)
    (z : EuclideanSpace ℝ (Fin n) × ℝ) : F :=
  limUnder (𝓝[>] (0 : ℝ)) fun r ↦ ⨍ w in parabolicCylinder z.1 z.2 r, f w

private lemma tendsto_setAverage_parabolicCylinder_parabolicPreciseRep
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F} {x : EuclideanSpace ℝ (Fin n)} {t M α ρ : ℝ}
    (hα : 0 < α) (hρ : 0 < ρ) (hf : IntegrableOn f (parabolicCylinder x t ρ) volume)
    (hosc : ∀ r, 0 < r → r ≤ ρ →
      ⨍ z in parabolicCylinder x t r, ‖f z - ⨍ w in parabolicCylinder x t r, f w‖ ≤ M * r ^ α) :
    Tendsto (fun r ↦ ⨍ z in parabolicCylinder x t r, f z) (𝓝[>] 0)
      (𝓝 (parabolicPreciseRep f (x, t))) := by
  set C : ℝ := 2 ^ (n + 2) / (1 - 2 ^ (-α))
  have hcauchy : Cauchy (map (fun r ↦ ⨍ z in parabolicCylinder x t r, f z) (𝓝[>] (0 : ℝ))) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun δ hδ ↦ ?_⟩
    have h0 : Tendsto (fun r : ℝ ↦ C * (M * r ^ α)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hα.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow hα.ne'] using (h.const_mul M).const_mul C
    obtain ⟨τ, hτ, hτρ⟩ := ((h0.eventually (gt_mem_nhds (half_pos hδ))).and
      (Ioc_mem_nhdsGT hρ)).exists
    refine ⟨(fun r ↦ ⨍ z in parabolicCylinder x t r, f z) '' Ioc 0 τ,
      image_mem_map (Ioc_mem_nhdsGT hτρ.1), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    calc dist (⨍ z in parabolicCylinder x t a, f z) (⨍ z in parabolicCylinder x t b, f z)
        ≤ dist (⨍ z in parabolicCylinder x t a, f z) (⨍ z in parabolicCylinder x t τ, f z) +
          dist (⨍ z in parabolicCylinder x t b, f z) (⨍ z in parabolicCylinder x t τ, f z) :=
          dist_triangle_right _ _ _
      _ ≤ C * (M * τ ^ α) + C * (M * τ ^ α) := by
          rw [dist_eq_norm, dist_eq_norm]
          exact add_le_add (norm_setAverage_parabolicCylinder_sub_le hα hf hosc ha.1 ha.2 hτρ.2)
            (norm_setAverage_parabolicCylinder_sub_le hα hf hosc hb.1 hb.2 hτρ.2)
      _ < δ := by linarith
  obtain ⟨v, hv⟩ := CompleteSpace.complete hcauchy
  have htend : Tendsto (fun r ↦ ⨍ z in parabolicCylinder x t r, f z) (𝓝[>] 0) (𝓝 v) := hv
  rwa [show parabolicPreciseRep f (x, t) = v from htend.limUnder_eq]

private lemma norm_setAverage_parabolicCylinder_sub_parabolicPreciseRep_le
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F} {x : EuclideanSpace ℝ (Fin n)} {t M α ρ : ℝ}
    (hα : 0 < α) (hf : IntegrableOn f (parabolicCylinder x t ρ) volume)
    (hosc : ∀ r, 0 < r → r ≤ ρ →
      ⨍ z in parabolicCylinder x t r, ‖f z - ⨍ w in parabolicCylinder x t r, f w‖ ≤ M * r ^ α)
    {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    ‖(⨍ z in parabolicCylinder x t r, f z) - parabolicPreciseRep f (x, t)‖ ≤
      2 ^ (n + 2) / (1 - 2 ^ (-α)) * (M * r ^ α) := by
  have ht := tendsto_setAverage_parabolicCylinder_parabolicPreciseRep hα (hr.trans_le hrρ) hf hosc
  refine le_of_tendsto (tendsto_const_nhds.sub ht).norm ?_
  filter_upwards [Ioc_mem_nhdsGT hr] with ε hε
  rw [norm_sub_rev]; exact norm_setAverage_parabolicCylinder_sub_le hα hf hosc hε.1 hε.2 hrρ

private lemma norm_parabolicPreciseRep_sub_le_of_two_mul_parabolicDist_le
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F} {z w : EuclideanSpace ℝ (Fin n) × ℝ} {M α : ℝ}
    (hα : 0 < α) (hf : IntegrableOn f (parabolicCylinder z.1 z.2 (2 * parabolicDist z w)) volume)
    (hoscz : ∀ r, 0 < r → r ≤ 2 * parabolicDist z w →
      ⨍ u in parabolicCylinder z.1 z.2 r,
        ‖f u - ⨍ v in parabolicCylinder z.1 z.2 r, f v‖ ≤ M * r ^ α)
    (hoscw : ∀ r, 0 < r → r ≤ parabolicDist z w →
      ⨍ u in parabolicCylinder w.1 w.2 r,
        ‖f u - ⨍ v in parabolicCylinder w.1 w.2 r, f v‖ ≤ M * r ^ α) :
    ‖parabolicPreciseRep f z - parabolicPreciseRep f w‖ ≤
      2 * 2 ^ α * (2 ^ (n + 2) / (1 - 2 ^ (-α))) * (M * parabolicDist z w ^ α) := by
  set d := parabolicDist z w
  rcases eq_or_lt_of_le (parabolicDist_nonneg z w) with hd0 | hd
  · obtain rfl : z = w := eq_of_parabolicDist_eq_zero hd0.symm
    simp [d, Real.zero_rpow hα.ne']
  set D : ℝ := 2 ^ (n + 2); set C : ℝ := D / (1 - 2 ^ (-α))
  have hsub : parabolicCylinder w.1 w.2 d ⊆ parabolicCylinder z.1 z.2 (2 * d) := by
    refine parabolicCylinder_subset_parabolicCylinder ?_ ?_
    · rw [dist_comm]; simp only [d, parabolicDist_eq]; linarith [Real.sqrt_nonneg |z.2 - w.2|]
    · have hdt : √|w.2 - z.2| ≤ d := by
        rw [abs_sub_comm]; simp only [d, parabolicDist_eq]
        linarith [dist_nonneg (x := z.1) (y := w.1)]
      have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg |w.2 - z.2|]) hdt
      rw [Real.sq_sqrt (abs_nonneg _)] at hsq; nlinarith
  have h1 := norm_setAverage_parabolicCylinder_sub_parabolicPreciseRep_le hα hf hoscz
    (by positivity : 0 < 2 * d) le_rfl
  have h2 := norm_setAverage_parabolicCylinder_sub_parabolicPreciseRep_le hα (hf.mono_set hsub)
    hoscw hd le_rfl
  have h3 := norm_setAverage_parabolicCylinder_sub_le_of_le_two_mul hd (by positivity : 0 < 2 * d)
    hsub le_rfl hf (hoscz (2 * d) (by positivity) le_rfl)
  have hCq : 2 ^ α * D = C * (2 ^ α - 1) := by
    simp only [C]; field_simp [(one_sub_two_rpow_neg_pos hα).ne']
    rw [Real.rpow_neg zero_le_two]; field_simp
  calc ‖parabolicPreciseRep f z - parabolicPreciseRep f w‖
      ≤ ‖parabolicPreciseRep f z - ⨍ u in parabolicCylinder z.1 z.2 (2 * d), f u‖ +
        ‖(⨍ u in parabolicCylinder z.1 z.2 (2 * d), f u) -
          ⨍ u in parabolicCylinder w.1 w.2 d, f u‖ +
        ‖(⨍ u in parabolicCylinder w.1 w.2 d, f u) - parabolicPreciseRep f w‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ (⨍ u in parabolicCylinder w.1 w.2 d, f u) _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ C * (M * (2 * d) ^ α) + D * (M * (2 * d) ^ α) + C * (M * d ^ α) := by
        refine add_le_add (add_le_add ?_ ?_) h2 <;> rw [norm_sub_rev]; exacts [h1, h3]
    _ = (2 ^ α * C + 2 ^ α * D + C) * (M * d ^ α) := by rw [Real.mul_rpow zero_le_two hd.le]; ring
    _ = 2 * 2 ^ α * C * (M * d ^ α) := by rw [hCq]; ring

omit [NeZero n] [CompleteSpace F] in
private lemma setAverage_norm_sub_le_rpow_setAverage_norm_sub_rpow
    {s : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {f : EuclideanSpace ℝ (Fin n) × ℝ → F} {p : ℝ}
    (hp : 1 ≤ p) (hs0 : volume s ≠ 0) (hstop : volume s ≠ ⊤) (hf : IntegrableOn f s volume)
    (hfp : IntegrableOn (fun z ↦ ‖f z - ⨍ w in s, f w‖ ^ p) s volume) :
    ⨍ z in s, ‖f z - ⨍ w in s, f w‖ ≤ (⨍ z in s, ‖f z - ⨍ w in s, f w‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconv : (⨍ z in s, ‖f z - ⨍ w in s, f w‖) ^ p ≤ ⨍ z in s, ‖f z - ⨍ w in s, f w‖ ^ p :=
    ((convexOn_rpow hp).set_average_mem_epigraph
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le) isClosed_Ici hs0 hstop
      (ae_of_all _ fun _ ↦ norm_nonneg _) (hf.sub (integrableOn_const hstop)).norm hfp).2
  have havg_nn : 0 ≤ ⨍ z in s, ‖f z - ⨍ w in s, f w‖ := average_nonneg fun _ ↦ norm_nonneg _
  calc ⨍ z in s, ‖f z - ⨍ w in s, f w‖ = ((⨍ z in s, ‖f z - ⨍ w in s, f w‖) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul havg_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
    _ ≤ (⨍ z in s, ‖f z - ⨍ w in s, f w‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg havg_nn _) hconv (by positivity)

omit [NeZero n] in
private lemma parabolicDist_le_const_mul_dist_rpow_half
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r₀ : ℝ} (hr₀ : 0 < r₀)
    {z w : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz : z ∈ parabolicCylinder x₀ t₀ r₀) (hw : w ∈ parabolicCylinder x₀ t₀ r₀) :
    parabolicDist z w ≤ (2 * √r₀ + 1) * dist z w ^ (1 / 2 : ℝ) := by
  rw [parabolicDist_eq]
  have hdx_le_dist : dist z.1 w.1 ≤ dist z w := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hdt_le_dist : |z.2 - w.2| ≤ dist z w := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  rw [mem_parabolicCylinder] at hz hw
  have hdx_bdd : dist z.1 w.1 ≤ 2 * r₀ :=
    (dist_triangle_right z.1 w.1 x₀).trans (by linarith)
  have hsqrt := Real.sqrt_le_sqrt (show dist z.1 w.1 ^ 2 ≤ (2 * r₀) * dist z w by
    rw [sq]; exact mul_le_mul hdx_bdd hdx_le_dist dist_nonneg (by positivity))
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
    Real.sqrt_eq_rpow (dist z w)] at hsqrt
  have h2 : √2 ≤ 2 := by rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : dist z.1 w.1 ≤ 2 * √r₀ * dist z w ^ (1 / 2 : ℝ) :=
    (by linarith : dist z.1 w.1 ≤ √2 * √r₀ * dist z w ^ (1 / 2 : ℝ)).trans (by gcongr)
  have h3 : √|z.2 - w.2| ≤ dist z w ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hdt_le_dist
  linarith

/-- **Parabolic $L^1$ Campanato Regularity Theorem**: if `f : EuclideanSpace ℝ (Fin n) × ℝ → F`
is integrable on `parabolicCylinder x₀ t₀ (r₀ + r₁)` (`r₀ > 0`, `r₁ > 0`) and its $L^1$ mean
oscillation on `Q_r(z)` is bounded by `M * r ^ α` for `z ∈ Q_{r₀}(x₀, t₀)` and `0 < r ≤ r₁`
(`α > 0`), then `f` agrees almost everywhere on `Q_{r₀}(x₀, t₀)` with a representative `g`
satisfying parabolic `α`-Hölder, continuity, Euclidean `(α / 2)`-Hölder, and uniform norm bounds
on `Q_{r₀}(x₀, t₀)`. -/
theorem exists_parabolicHolder_ae_eq_of_campanato_l1
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r₀ r₁ α M : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hα : 0 < α) (hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F}
    (hf_int : IntegrableOn f (parabolicCylinder x₀ t₀ (r₀ + r₁)) volume)
    (hosc : ∀ z ∈ parabolicCylinder x₀ t₀ r₀, ∀ r, 0 < r → r ≤ r₁ →
      ⨍ u in parabolicCylinder z.1 z.2 r,
        ‖f u - ⨍ v in parabolicCylinder z.1 z.2 r, f v‖ ≤ M * r ^ α) :
    ∃ (g : EuclideanSpace ℝ (Fin n) × ℝ → F) (C : ℝ),
      0 ≤ C ∧ f =ᵐ[volume.restrict (parabolicCylinder x₀ t₀ r₀)] g ∧
      (∀ z ∈ parabolicCylinder x₀ t₀ r₀, ∀ w ∈ parabolicCylinder x₀ t₀ r₀,
        ‖g z - g w‖ ≤ C * parabolicDist z w ^ α) ∧
      ContinuousOn g (parabolicCylinder x₀ t₀ r₀) ∧
      (∃ C' ≥ 0, ∀ z ∈ parabolicCylinder x₀ t₀ r₀, ∀ w ∈ parabolicCylinder x₀ t₀ r₀,
        ‖g z - g w‖ ≤ C' * dist z w ^ (α / 2)) ∧
      (∃ K ≥ 0, ∀ z ∈ parabolicCylinder x₀ t₀ r₀, ‖g z‖ ≤ K) := by
  let Q₀ := parabolicCylinder x₀ t₀ r₀; let W := parabolicCylinder x₀ t₀ (r₀ + r₁)
  let g := parabolicPreciseRep f
  have hQ_sub_W : ∀ z ∈ Q₀, ∀ {r : ℝ}, 0 ≤ r → r ≤ r₁ → parabolicCylinder z.1 z.2 r ⊆ W :=
    fun _ hz {_} hr0 hrr₁ ↦ parabolicCylinder_subset_add_radius hr₀ hz hr0 hrr₁
  have hQ₀_sub_W : Q₀ ⊆ W := parabolicCylinder_mono (by linarith)
  have hfg_ae : f =ᵐ[volume.restrict Q₀] g := by
    have hind_int : Integrable (W.indicator f) volume :=
      (integrable_indicator_iff (measurableSet_parabolicCylinder x₀ t₀ (r₀ + r₁))).2 hf_int
    have hae := ae_tendsto_average_parabolicCylinder hind_int.locallyIntegrable
    rw [EventuallyEq, ae_restrict_iff' (measurableSet_parabolicCylinder x₀ t₀ r₀)]
    filter_upwards [hae] with z hz hzQ₀
    rw [indicator_of_mem (hQ₀_sub_W hzQ₀)] at hz
    have hz_eq : Tendsto (fun r ↦ ⨍ w in parabolicCylinder z.1 z.2 r, f w) (𝓝[>] 0) (𝓝 (f z)) := by
      refine hz.congr' ?_; filter_upwards [Ioc_mem_nhdsGT hr₁] with r hr
      exact setAverage_congr_fun (measurableSet_parabolicCylinder z.1 z.2 r) <|
        ae_of_all _ fun w hw ↦ indicator_of_mem (hQ_sub_W z hzQ₀ hr.1.le hr.2 hw) _
    exact tendsto_nhds_unique hz_eq <| tendsto_setAverage_parabolicCylinder_parabolicPreciseRep
      hα hr₁ (hf_int.mono_set (hQ_sub_W z hzQ₀ hr₁.le le_rfl)) (hosc z hzQ₀)
  set C₀ : ℝ := 2 ^ (n + 2) / (1 - 2 ^ (-α))
  have hC₀_nonneg : 0 ≤ C₀ := div_nonneg (by positivity) (one_sub_two_rpow_neg_pos hα).le
  let vr₁ : ℝ := volume.real (parabolicCylinder (0 : EuclideanSpace ℝ (Fin n)) 0 r₁)
  have hvr₁_pos : 0 < vr₁ := volume_real_parabolicCylinder_pos 0 0 hr₁
  let B : ℝ := vr₁⁻¹ * ∫ w in W, ‖f w‖
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (inv_nonneg.2 hvr₁_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  have havg_bound : ∀ z ∈ Q₀, ‖⨍ w in parabolicCylinder z.1 z.2 r₁, f w‖ ≤ B := fun z hz ↦ by
    have hv_eq : volume.real (parabolicCylinder z.1 z.2 r₁) = vr₁ := by
      simp only [vr₁, volume_real_parabolicCylinder _ _ hr₁.le]
    rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), hv_eq]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <|
      setIntegral_mono_set hf_int.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
        (ae_of_all _ (hQ_sub_W z hz hr₁.le le_rfl))) (inv_nonneg.2 hvr₁_pos.le)
  let K : ℝ := B + C₀ * (M * r₁ ^ α)
  have hK_nonneg : 0 ≤ K := by positivity
  have hg_norm : ∀ z ∈ Q₀, ‖g z‖ ≤ K := fun z hz ↦ by
    have hdiff := norm_setAverage_parabolicCylinder_sub_parabolicPreciseRep_le hα
      (hf_int.mono_set (hQ_sub_W z hz hr₁.le le_rfl)) (hosc z hz) hr₁ le_rfl
    have htri := norm_sub_le (⨍ w in parabolicCylinder z.1 z.2 r₁, f w)
      ((⨍ w in parabolicCylinder z.1 z.2 r₁, f w) - g z)
    rw [sub_sub_cancel] at htri; exact htri.trans (add_le_add (havg_bound z hz) hdiff)
  let C : ℝ := 2 * 2 ^ α * (C₀ * M + B * r₁ ^ (-α))
  have hC_nonneg : 0 ≤ C := by positivity
  have hg_holder : ∀ z ∈ Q₀, ∀ w ∈ Q₀, ‖g z - g w‖ ≤ C * parabolicDist z w ^ α := by
    intro z hz w hw
    rcases le_or_gt (2 * parabolicDist z w) r₁ with hd | hd
    · have hloc := norm_parabolicPreciseRep_sub_le_of_two_mul_parabolicDist_le hα
        (hf_int.mono_set (hQ_sub_W z hz (mul_nonneg zero_le_two (parabolicDist_nonneg z w)) hd))
        (fun r hr hr' ↦ hosc z hz r hr (hr'.trans hd))
        (fun r hr hr' ↦ hosc w hw r hr (by linarith [parabolicDist_nonneg z w]))
      have hextra : 0 ≤ 2 * 2 ^ α * (B * r₁ ^ (-α)) * parabolicDist z w ^ α := by
        have := parabolicDist_nonneg z w; positivity
      exact hloc.trans (by simp only [C]; linarith)
    · have hr₁α : r₁ ^ (-α) * r₁ ^ α = 1 := by
        rw [← Real.rpow_add hr₁, neg_add_cancel, Real.rpow_zero]
      have hK_eq : K = (C₀ * M + B * r₁ ^ (-α)) * r₁ ^ α := by
        simp only [K]; rw [add_mul, mul_assoc B, hr₁α]; ring
      have hr₁d : r₁ ^ α ≤ 2 ^ α * parabolicDist z w ^ α := by
        rw [← Real.mul_rpow zero_le_two (parabolicDist_nonneg z w)]
        exact Real.rpow_le_rpow hr₁.le hd.le hα.le
      calc ‖g z - g w‖ ≤ 2 * K := (norm_sub_le _ _).trans (by linarith [hg_norm z hz, hg_norm w hw])
        _ = 2 * ((C₀ * M + B * r₁ ^ (-α)) * r₁ ^ α) := by rw [hK_eq]
        _ ≤ 2 * ((C₀ * M + B * r₁ ^ (-α)) * (2 ^ α * parabolicDist z w ^ α)) := by gcongr
        _ = C * parabolicDist z w ^ α := by simp only [C]; ring
  let C' : ℝ := C * (2 * √r₀ + 1) ^ α
  have hC'_nonneg : 0 ≤ C' := by positivity
  have hg_euclid_holder : ∀ z ∈ Q₀, ∀ w ∈ Q₀, ‖g z - g w‖ ≤ C' * dist z w ^ (α / 2) :=
    fun z hz w hw ↦
      calc ‖g z - g w‖ ≤ C * parabolicDist z w ^ α := hg_holder z hz w hw
        _ ≤ C * ((2 * √r₀ + 1) * dist z w ^ (1 / 2 : ℝ)) ^ α := by
            gcongr; exacts [parabolicDist_nonneg z w,
              parabolicDist_le_const_mul_dist_rpow_half hr₀ hz hw]
        _ = C' * dist z w ^ (α / 2) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul dist_nonneg]
            simp only [C']; ring_nf
  have hg_cont : ContinuousOn g Q₀ := Metric.continuousOn_iff.2 fun z hz ε hε ↦ by
    have hα2 : 0 < α / 2 := half_pos hα
    have htend : Tendsto (fun d : ℝ ↦ C' * d ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hα2.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [Real.zero_rpow hα2.ne'] using h.const_mul C'
    obtain ⟨δ, hδ_lt, hδ_pos⟩ :=
      ((htend.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ_pos, fun w hw hwz ↦ ?_⟩; rw [dist_eq_norm]
    rcases eq_or_lt_of_le (dist_nonneg (x := w) (y := z)) with h0 | hpos
    · obtain rfl : w = z := dist_eq_zero.1 h0.symm; simpa using hε
    · exact (hg_euclid_holder w hw z hz).trans_lt
        ((show C' * dist w z ^ (α / 2) ≤ C' * δ ^ (α / 2) by gcongr).trans_lt hδ_lt)
  exact ⟨g, C, hC_nonneg, hfg_ae, hg_holder, hg_cont,
    ⟨C', hC'_nonneg, hg_euclid_holder⟩, ⟨K, hK_nonneg, hg_norm⟩⟩

/-- **Parabolic $L^p$ Campanato Regularity Theorem** ($1 \le p < \infty$): if
`f : EuclideanSpace ℝ (Fin n) × ℝ → F` satisfies
`MemLp f (ENNReal.ofReal p) (volume.restrict (parabolicCylinder x₀ t₀ (r₀ + r₁)))` (`r₀ > 0`,
`r₁ > 0`, `α > 0`, `1 ≤ p`, `M ≥ 0`) and for every `z ∈ parabolicCylinder x₀ t₀ r₀` and
`0 < r ≤ r₁`, `(⨍_{Q_r(z)} ‖f - ⨍_{Q_r(z)} f‖ ^ p) ^ (1 / p) ≤ M * r ^ α`, then there exist
`g : EuclideanSpace ℝ (Fin n) × ℝ → F` and `C ≥ 0` such that:
1. `f =ᵐ[volume.restrict (parabolicCylinder x₀ t₀ r₀)] g`,
2. `‖g z - g w‖ ≤ C * parabolicDist z w ^ α` on `parabolicCylinder x₀ t₀ r₀`,
3. `ContinuousOn g (parabolicCylinder x₀ t₀ r₀)`,
4. `∃ C' ≥ 0`, `‖g z - g w‖ ≤ C' * dist z w ^ (α / 2)` on `parabolicCylinder x₀ t₀ r₀`,
5. `∃ K ≥ 0`, `‖g z‖ ≤ K` on `parabolicCylinder x₀ t₀ r₀`. -/
theorem exists_parabolicHolder_ae_eq_of_campanato
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r₀ r₁ α p M : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hα : 0 < α) (hp : 1 ≤ p) (hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → F}
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (parabolicCylinder x₀ t₀ (r₀ + r₁))))
    (hosc : ∀ z ∈ parabolicCylinder x₀ t₀ r₀, ∀ r, 0 < r → r ≤ r₁ →
      (⨍ u in parabolicCylinder z.1 z.2 r,
        ‖f u - ⨍ v in parabolicCylinder z.1 z.2 r, f v‖ ^ p) ^ (1 / p) ≤ M * r ^ α) :
    ∃ (g : EuclideanSpace ℝ (Fin n) × ℝ → F) (C : ℝ),
      0 ≤ C ∧ f =ᵐ[volume.restrict (parabolicCylinder x₀ t₀ r₀)] g ∧
      (∀ z ∈ parabolicCylinder x₀ t₀ r₀, ∀ w ∈ parabolicCylinder x₀ t₀ r₀,
        ‖g z - g w‖ ≤ C * parabolicDist z w ^ α) ∧
      ContinuousOn g (parabolicCylinder x₀ t₀ r₀) ∧
      (∃ C' ≥ 0, ∀ z ∈ parabolicCylinder x₀ t₀ r₀, ∀ w ∈ parabolicCylinder x₀ t₀ r₀,
        ‖g z - g w‖ ≤ C' * dist z w ^ (α / 2)) ∧
      (∃ K ≥ 0, ∀ z ∈ parabolicCylinder x₀ t₀ r₀, ‖g z‖ ≤ K) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (volume (parabolicCylinder x₀ t₀ (r₀ + r₁)) < ⊤) :=
    ⟨volume_parabolicCylinder_lt_top x₀ t₀ (r₀ + r₁)⟩
  have hf_int : IntegrableOn f (parabolicCylinder x₀ t₀ (r₀ + r₁)) volume :=
    hf_lp.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  refine exists_parabolicHolder_ae_eq_of_campanato_l1 hr₀ hr₁ hα hM hf_int fun z hz r hr hr' ↦ ?_
  have hsub := parabolicCylinder_subset_add_radius hr₀ hz hr.le hr'
  have hmem_r : MemLp f (ENNReal.ofReal p) (volume.restrict (parabolicCylinder z.1 z.2 r)) :=
    hf_lp.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hfin_r : volume (parabolicCylinder z.1 z.2 r) ≠ ⊤ :=
    (volume_parabolicCylinder_lt_top z.1 z.2 r).ne
  have : Fact (volume (parabolicCylinder z.1 z.2 r) < ⊤) := ⟨hfin_r.lt_top⟩
  have hfp_int : IntegrableOn (fun u ↦ ‖f u - ⨍ v in parabolicCylinder z.1 z.2 r, f v‖ ^ p)
      (parabolicCylinder z.1 z.2 r) volume := by
    rw [IntegrableOn]; simpa [ENNReal.toReal_ofReal hp0.le] using
      (hmem_r.sub (memLp_const _)).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  exact (setAverage_norm_sub_le_rpow_setAverage_norm_sub_rpow hp
    (volume_parabolicCylinder_pos z.1 z.2 hr).ne' hfin_r (hf_int.mono_set hsub) hfp_int).trans
    (hosc z hz r hr hr')

end ParabolicCampanato

section ParabolicHausdorff

variable {E : Type*} [PseudoMetricSpace E]

/-- Pre-measure $\mathcal{P}^s_\delta(S)$ for the centered-cylinder $s$-dimensional parabolic
Hausdorff outer measure: the infimum over countable coverings of $S$ by centered parabolic
cylinders of radii `0 ≤ r i < δ` (empty when `c i = none` or `r i = 0`). -/
def parabolicHausdorffPreMeasure (s δ : ℝ) (S : Set (E × ℝ)) : ℝ≥0∞ :=
  ⨅ (c : ℕ → Option (E × ℝ)) (r : ℕ → ℝ) (_ : ∀ i, 0 ≤ r i) (_ : ∀ i, r i < δ)
    (_ : S ⊆ ⋃ i, (c i).elim ∅ fun z ↦ parabolicCylinder z.1 z.2 (r i)),
    ∑' i, if c i = none ∨ r i = 0 then 0 else ENNReal.ofReal ((r i) ^ s)

/-- Definitional unfolding of `parabolicHausdorffPreMeasure`. -/
theorem parabolicHausdorffPreMeasure_def (s δ : ℝ) (S : Set (E × ℝ)) :
    parabolicHausdorffPreMeasure s δ S =
      ⨅ (c : ℕ → Option (E × ℝ)) (r : ℕ → ℝ) (_ : ∀ i, 0 ≤ r i) (_ : ∀ i, r i < δ)
        (_ : S ⊆ ⋃ i, (c i).elim ∅ fun z ↦ parabolicCylinder z.1 z.2 (r i)),
        ∑' i, if c i = none ∨ r i = 0 then 0 else ENNReal.ofReal ((r i) ^ s) := (rfl)

/-- Centered-cylinder $s$-dimensional parabolic Hausdorff outer measure
$\mathcal{P}^s(S) = \sup_{\delta > 0} \mathcal{P}^s_\delta(S)$. -/
def parabolicHausdorffMeasure (s : ℝ) (S : Set (E × ℝ)) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), parabolicHausdorffPreMeasure s δ S

/-- Definitional unfolding of `parabolicHausdorffMeasure`. -/
theorem parabolicHausdorffMeasure_def (s : ℝ) (S : Set (E × ℝ)) :
    parabolicHausdorffMeasure s S = ⨆ (δ : ℝ) (_ : 0 < δ), parabolicHausdorffPreMeasure s δ S :=
  (rfl)

/-- Equivalence with `ℕ → E × ℝ` coverings on nonempty spatial carriers for `0 < s`. -/
theorem parabolicHausdorffPreMeasure_eq_iInf_seq [Nonempty E] {s : ℝ} (hs : 0 < s)
    (δ : ℝ) (S : Set (E × ℝ)) :
    parabolicHausdorffPreMeasure s δ S =
      ⨅ (c : ℕ → E × ℝ) (r : ℕ → ℝ) (_ : ∀ i, 0 ≤ r i) (_ : ∀ i, r i < δ)
        (_ : S ⊆ ⋃ i, parabolicCylinder (c i).1 (c i).2 (r i)),
        ∑' i, ENNReal.ofReal ((r i) ^ s) := by
  obtain ⟨x₀⟩ := ‹Nonempty E›; refine le_antisymm ?_ ?_
  · refine le_iInf fun c ↦ le_iInf fun r ↦ le_iInf fun hr0 ↦ le_iInf fun hrδ ↦
      le_iInf fun hcov ↦ iInf_le_of_le (fun i ↦ some (c i)) <| iInf_le_of_le r <|
        iInf_le_of_le hr0 <| iInf_le_of_le hrδ <| iInf_le_of_le (by simpa using hcov) <|
        tsum_le_tsum fun i ↦ by dsimp only; split_ifs <;> simp
  · refine le_iInf fun c ↦ le_iInf fun r ↦ le_iInf fun hr0 ↦ le_iInf fun hrδ ↦
      le_iInf fun hcov ↦ ?_
    let c' : ℕ → E × ℝ := fun i ↦ (c i).getD (x₀, 0)
    let r' : ℕ → ℝ := fun i ↦ if c i = none then 0 else r i
    have hr'0 : ∀ i, 0 ≤ r' i := fun i ↦ by simp only [r']; split_ifs; exacts [le_rfl, hr0 i]
    have hr'δ : ∀ i, r' i < δ := fun i ↦ by
      simp only [r']; split_ifs; exacts [(hr0 0).trans_lt (hrδ 0), hrδ i]
    have hcov' : S ⊆ ⋃ i, parabolicCylinder (c' i).1 (c' i).2 (r' i) :=
      hcov.trans <| iUnion_mono fun i ↦ by cases hc : c i <;> simp [c', r', hc]
    refine iInf_le_of_le c' <| iInf_le_of_le r' <| iInf_le_of_le hr'0 <|
      iInf_le_of_le hr'δ <| iInf_le_of_le hcov' <| le_of_eq <| tsum_congr fun i ↦ ?_
    cases hc : c i with
    | none => simp [r', hc, Real.zero_rpow hs.ne']
    | some _ => by_cases hr_zero : r i = 0 <;> simp [r', hc, hr_zero, Real.zero_rpow hs.ne']

/-- `parabolicHausdorffPreMeasure` is antitone in the radius threshold `δ`. -/
theorem parabolicHausdorffPreMeasure_anti {s δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (S : Set (E × ℝ)) :
    parabolicHausdorffPreMeasure s δ₂ S ≤ parabolicHausdorffPreMeasure s δ₁ S :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    iInf_mono' fun hlt ↦ ⟨fun i ↦ (hlt i).trans_le hδ, le_rfl⟩

/-- `parabolicHausdorffPreMeasure` is monotone in the set `S`. -/
theorem parabolicHausdorffPreMeasure_mono (s δ : ℝ) {S T : Set (E × ℝ)} (hST : S ⊆ T) :
    parabolicHausdorffPreMeasure s δ S ≤ parabolicHausdorffPreMeasure s δ T :=
  iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦
    iInf_mono' fun hcov ↦ ⟨hST.trans hcov, le_rfl⟩

/-- Monotonicity of `parabolicHausdorffMeasure` in the set `S`. -/
theorem parabolicHausdorffMeasure_mono (s : ℝ) {S T : Set (E × ℝ)} (hST : S ⊆ T) :
    parabolicHausdorffMeasure s S ≤ parabolicHausdorffMeasure s T :=
  iSup₂_mono fun δ _ ↦ parabolicHausdorffPreMeasure_mono s δ hST

/-- For `0 < δ`, the empty set has zero `parabolicHausdorffPreMeasure`. -/
@[simp]
theorem parabolicHausdorffPreMeasure_empty (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    parabolicHausdorffPreMeasure s δ (∅ : Set (E × ℝ)) = 0 :=
  le_antisymm (iInf_le_of_le (fun _ ↦ none) <| iInf_le_of_le (fun _ ↦ 0) <|
    iInf_le_of_le (fun _ ↦ le_rfl) <| iInf_le_of_le (fun _ ↦ hδ) <|
    iInf_le_of_le (empty_subset _) <| by simp) bot_le

/-- The empty set has zero `parabolicHausdorffMeasure`. -/
@[simp]
theorem parabolicHausdorffMeasure_empty (s : ℝ) :
    parabolicHausdorffMeasure s (∅ : Set (E × ℝ)) = 0 := by
  rw [parabolicHausdorffMeasure_def]
  exact le_antisymm (iSup₂_le fun _ hδ ↦ (parabolicHausdorffPreMeasure_empty s hδ).le) bot_le

/-- Countable subadditivity of `parabolicHausdorffPreMeasure`. -/
theorem parabolicHausdorffPreMeasure_iUnion_le (s δ : ℝ) (S : ℕ → Set (E × ℝ)) :
    parabolicHausdorffPreMeasure s δ (⋃ k, S k) ≤ ∑' k, parabolicHausdorffPreMeasure s δ (S k) := by
  rcases le_or_gt δ 0 with hδ | hδ
  · by_cases htop : ∑' k, parabolicHausdorffPreMeasure s δ (S k) = ⊤
    · rw [htop]; exact le_top
    · have hk0 := ne_top_of_le_ne_top htop
        (le_tsum (fun m ↦ parabolicHausdorffPreMeasure s δ (S m)) 0)
      refine False.elim (hk0 (eq_top_iff.2 ?_)); rw [parabolicHausdorffPreMeasure_def]
      exact le_iInf fun _ ↦ le_iInf fun r ↦ le_iInf fun hr0 ↦
        le_iInf fun hrδ ↦ False.elim (by linarith [hr0 0, hrδ 0])
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hsum_lt ↦ ?_
  obtain ⟨ε', hε'_pos, hε'_sum⟩ :=
    ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  have hex : ∀ k, ∃ (c : ℕ → Option (E × ℝ)) (r : ℕ → ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, r i < δ) ∧
      (S k ⊆ ⋃ i, (c i).elim ∅ fun z ↦ parabolicCylinder z.1 z.2 (r i)) ∧
      (∑' i, if c i = none ∨ r i = 0 then 0 else ENNReal.ofReal ((r i) ^ s)) <
        parabolicHausdorffPreMeasure s δ (S k) + ε' k := fun k ↦ by
    have hlt : parabolicHausdorffPreMeasure s δ (S k) <
        parabolicHausdorffPreMeasure s δ (S k) + ε' k :=
      ENNReal.lt_add_right (ne_top_of_le_ne_top hsum_lt.ne
        (le_tsum (fun m ↦ parabolicHausdorffPreMeasure s δ (S m)) k))
        (ENNReal.coe_ne_zero.2 (hε'_pos k).ne')
    simp only [parabolicHausdorffPreMeasure_def, iInf_lt_iff] at hlt
    obtain ⟨c, r, hr0, hrδ, hcov, hcost⟩ := hlt; exact ⟨c, r, hr0, hrδ, hcov, hcost⟩
  choose c r hr0 hrδ hcov hcost using hex
  let C : ℕ → Option (E × ℝ) := fun m ↦ c (Nat.unpair m).1 (Nat.unpair m).2
  let R : ℕ → ℝ := fun m ↦ r (Nat.unpair m).1 (Nat.unpair m).2
  have hcov_union : (⋃ k, S k) ⊆ ⋃ m, (C m).elim ∅ fun z ↦ parabolicCylinder z.1 z.2 (R m) :=
    iUnion_subset fun k _ hz ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov k hz)
      exact mem_iUnion.2 ⟨Nat.pair k i, by simpa [C, R, Nat.unpair_pair] using hi⟩
  have hpre : parabolicHausdorffPreMeasure s δ (⋃ k, S k) ≤
      ∑' m, if C m = none ∨ R m = 0 then 0 else ENNReal.ofReal ((R m) ^ s) := by
    rw [parabolicHausdorffPreMeasure_def]
    exact iInf_le_of_le C <| iInf_le_of_le R <| iInf_le_of_le (fun _ ↦ hr0 _ _) <|
      iInf_le_of_le (fun _ ↦ hrδ _ _) <| iInf_le_of_le hcov_union le_rfl
  let w : ℕ → ℕ → ℝ≥0∞ := fun k i ↦
    if c k i = none ∨ r k i = 0 then 0 else ENNReal.ofReal ((r k i) ^ s)
  calc parabolicHausdorffPreMeasure s δ (⋃ k, S k)
      ≤ ∑' m, w (Nat.unpair m).1 (Nat.unpair m).2 := hpre
    _ = ∑' p : ℕ × ℕ, w p.1 p.2 := by rw [← Nat.pairEquiv.symm.tsum_eq]; rfl
    _ = ∑' k, ∑' i, w k i := tsum_prod (f := w)
    _ ≤ ∑' k, (parabolicHausdorffPreMeasure s δ (S k) + (ε' k : ℝ≥0∞)) :=
        tsum_le_tsum fun k ↦ (hcost k).le
    _ = (∑' k, parabolicHausdorffPreMeasure s δ (S k)) + ∑' k, (ε' k : ℝ≥0∞) := tsum_add
    _ ≤ (∑' k, parabolicHausdorffPreMeasure s δ (S k)) + ε := add_le_add_right hε'_sum.le _

/-- Bundled `OuterMeasure` corresponding to `parabolicHausdorffMeasure s`. -/
def parabolicHausdorffOuterMeasure (s : ℝ) : OuterMeasure (E × ℝ) where
  measureOf := parabolicHausdorffMeasure s
  empty := parabolicHausdorffMeasure_empty s
  mono {_ _} h := parabolicHausdorffMeasure_mono s h
  iUnion_nat T _ := by
    rw [parabolicHausdorffMeasure_def]
    exact iSup₂_le fun δ hδ ↦ (parabolicHausdorffPreMeasure_iUnion_le s δ T).trans <|
      tsum_le_tsum fun k ↦
        le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ parabolicHausdorffPreMeasure s δ (T k)) δ hδ

/-- Evaluation of `parabolicHausdorffOuterMeasure` agrees with `parabolicHausdorffMeasure`. -/
@[simp]
theorem parabolicHausdorffOuterMeasure_apply (s : ℝ) (S : Set (E × ℝ)) :
    parabolicHausdorffOuterMeasure s S = parabolicHausdorffMeasure s S := (rfl)

/-- Countable subadditivity of `parabolicHausdorffMeasure` over any countable index type. -/
theorem parabolicHausdorffMeasure_iUnion_le {ι : Type*} [Countable ι] (s : ℝ)
    (S : ι → Set (E × ℝ)) :
    parabolicHausdorffMeasure s (⋃ i, S i) ≤ ∑' i, parabolicHausdorffMeasure s (S i) := by
  simpa using measure_iUnion_le (μ := parabolicHausdorffOuterMeasure s) S

private lemma tsum_decode₂_elim {ι : Type*} [Encodable ι] (f : ι → ℝ≥0∞) :
    (∑' k, (Encodable.decode₂ ι k).elim 0 f) = ∑' i, f i := by
  let F : ℕ → ℝ≥0∞ := fun k ↦ (Encodable.decode₂ ι k).elim 0 f
  have htsum_eq : (∑' i : ι, F (Encodable.encode i)) = ∑' k, F k :=
    Encodable.encode_injective.tsum_eq fun k hk ↦ by
      cases hdec : Encodable.decode₂ ι k with
      | none => exact False.elim (hk (by simp [F, hdec]))
      | some i => exact ⟨i, (Encodable.decode₂_eq_some (α := ι)).1 hdec⟩
  exact htsum_eq.symm.trans (tsum_congr fun i ↦ by simp [F, Encodable.decode₂_encode])

/-- Covering criterion for `parabolicHausdorffMeasure s S = 0`: if for every `δ > 0` and
`ε > 0` there exists a countable family of centered parabolic cylinders of radii in `[0, δ)`
covering `S` with `∑' i, ofReal ((r i) ^ s) ≤ ε`, then `parabolicHausdorffMeasure s S = 0`. -/
theorem parabolicHausdorffMeasure_eq_zero_of_forall_cover {s : ℝ} {S : Set (E × ℝ)}
    (h : ∀ δ > 0, ∀ ε > (0 : ℝ≥0∞), ∃ (ι : Type) (_ : Countable ι) (c : ι → E × ℝ) (r : ι → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∀ i, r i < δ) ∧
      (S ⊆ ⋃ i, parabolicCylinder (c i).1 (c i).2 (r i)) ∧
      (∑' i, ENNReal.ofReal ((r i) ^ s)) ≤ ε) :
    parabolicHausdorffMeasure s S = 0 := by
  rw [parabolicHausdorffMeasure_def]
  refine le_antisymm (iSup₂_le fun δ hδ ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  rw [zero_add]
  obtain ⟨ι, hcnt, c, r, hr0, hrδ, hcov, hsum⟩ := h δ hδ ε (ENNReal.coe_pos.2 hε)
  cases nonempty_encodable ι
  let c' : ℕ → Option (E × ℝ) := fun k ↦ (Encodable.decode₂ ι k).map c
  let r' : ℕ → ℝ := fun k ↦ (Encodable.decode₂ ι k).elim 0 r
  have hr'0 : ∀ k, 0 ≤ r' k := fun k ↦ by
    cases hdec : Encodable.decode₂ ι k <;> simp [r', hdec, hr0]
  have hr'δ : ∀ k, r' k < δ := fun k ↦ by
    cases hdec : Encodable.decode₂ ι k with
    | none => simpa [r', hdec] using hδ
    | some i => simpa [r', hdec] using hrδ i
  have hcov' : S ⊆ ⋃ k, (c' k).elim ∅ fun z ↦ parabolicCylinder z.1 z.2 (r' k) :=
    hcov.trans <| iUnion_subset fun i _ hz ↦
      mem_iUnion.2 ⟨Encodable.encode i, by simpa [c', r', Encodable.decode₂_encode] using hz⟩
  have hpre : parabolicHausdorffPreMeasure s δ S ≤
      ∑' k, if c' k = none ∨ r' k = 0 then 0 else ENNReal.ofReal ((r' k) ^ s) := by
    rw [parabolicHausdorffPreMeasure_def]
    exact iInf_le_of_le c' <| iInf_le_of_le r' <| iInf_le_of_le hr'0 <|
      iInf_le_of_le hr'δ <| iInf_le_of_le hcov' le_rfl
  let g : ι → ℝ≥0∞ := fun i ↦ if r i = 0 then 0 else ENNReal.ofReal ((r i) ^ s)
  have hterm : ∀ k, (if c' k = none ∨ r' k = 0 then 0 else ENNReal.ofReal ((r' k) ^ s)) =
      (Encodable.decode₂ ι k).elim 0 g := fun k ↦ by
    cases hdec : Encodable.decode₂ ι k <;> simp [c', r', g, hdec]
  refine hpre.trans ?_; simp_rw [hterm, tsum_decode₂_elim]
  exact (tsum_le_tsum fun i ↦ by simp only [g]; split_ifs <;> simp).trans hsum

/-- Any singleton in `E × ℝ` has zero $s$-dimensional parabolic Hausdorff measure for `0 < s`. -/
theorem parabolicHausdorffMeasure_singleton {s : ℝ} (hs : 0 < s) (z : E × ℝ) :
    parabolicHausdorffMeasure s ({z} : Set (E × ℝ)) = 0 := by
  refine parabolicHausdorffMeasure_eq_zero_of_forall_cover fun δ hδ ε hε ↦ ?_
  have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ s)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_rpow_const hs.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [Function.comp_def, Real.zero_rpow hs.ne'] using
      (ENNReal.continuous_ofReal.tendsto (0 ^ s)).comp h
  obtain ⟨r, hr_lt, hr_mem⟩ :=
    ((htend.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨PUnit, inferInstance, fun _ ↦ z, fun _ ↦ r, fun _ ↦ hr_mem.1.le,
    fun _ ↦ hr_mem.2, fun w hw ↦ ?_, by simpa using hr_lt.le⟩
  rw [mem_singleton_iff.1 hw]
  exact mem_iUnion.2 ⟨PUnit.unit, center_mem_parabolicCylinder_iff.2 hr_mem.1⟩

end ParabolicHausdorff

section ParabolicDensity

private lemma exists_radius_parabolicCylinder_subset_of_isOpen {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hz : z ∈ U) :
    ∃ r_max > 0, ∀ {r : ℝ}, r < r_max → parabolicCylinder z.1 z.2 r ⊆ U := by
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 hU z hz
  refine ⟨min ρ (√(2 * ρ)), lt_min hρ_pos (by positivity), fun {r} hr w hw ↦ ?_⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [parabolicCylinder_eq_empty_of_nonpos hr0] at hw; exact False.elim hw
  rw [mem_parabolicCylinder] at hw
  refine hρ_sub ?_; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
  refine ⟨hw.1.trans (hr.trans_le (min_le_left _ _)), ?_⟩
  have habs : |w.2 - z.2| < r ^ 2 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hsq : r ^ 2 < √(2 * ρ) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * ρ)]) (hr.trans_le (min_le_right _ _))
  rw [Real.sq_sqrt (by positivity)] at hsq; linarith

variable {n : ℕ} [NeZero n]

private lemma parabolicHausdorffMeasure_eq_zero_of_integrableOn_density
    {V : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict V] f) (hf : IntegrableOn f V volume)
    {s ε₀ : ℝ} (hsn : s < (n + 2 : ℝ)) (hε₀ : 0 < ε₀) :
    parabolicHausdorffMeasure s
      {z ∈ V | ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, parabolicCylinder z.1 z.2 r ⊆ V ∧
        ε₀ ≤ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w} = 0 := by
  let A := {z ∈ V | ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, parabolicCylinder z.1 z.2 r ⊆ V ∧
    ε₀ ≤ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w}
  let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (f w)
  have hg_lt_top : ∫⁻ w, g w ∂(volume.restrict V) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable hf_nn]; exact ENNReal.ofReal_ne_top
  refine parabolicHausdorffMeasure_eq_zero_of_forall_cover fun δ hδ ε hε ↦ ?_
  let K : ℝ≥0∞ := ENNReal.ofReal ((5 : ℝ) ^ s * ε₀⁻¹)
  let η : ℝ≥0∞ := min 1 (ε / K)
  have hη_ne_zero : η ≠ 0 :=
    (lt_min zero_lt_one (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)).ne'
  obtain ⟨γ, hγ_pos, hγ_ac⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg_lt_top hη_ne_zero
  let ω : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  let M : ℝ≥0∞ := ω * ENNReal.ofReal ε₀⁻¹ * ∫⁻ w, g w ∂(volume.restrict V)
  have hM_ne_top : M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top) hg_lt_top
  have hexp_pos : 0 < (n + 2 : ℝ) - s := sub_pos.2 hsn
  have htendR : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * M)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s))) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
        (ENNReal.continuous_ofReal.tendsto (0 ^ ((n + 2 : ℝ) - s))).comp h1
    simpa [zero_mul] using ENNReal.Tendsto.mul_const h2 (Or.inr hM_ne_top)
  obtain ⟨R, hR_vol, hR_mem⟩ := ((htendR.eventually (gt_mem_nhds hγ_pos)).and
    (Ioo_mem_nhdsGT (by positivity : 0 < δ / 5))).exists
  choose r hr_mem hr_sub hr_dens using fun z : A ↦ z.2.2 R hR_mem.1
  obtain ⟨u, _, hu_disj, hu_cov⟩ :=
    exists_disjoint_subfamily_five_covering_parabolicCylinder (univ : Set A)
      (fun z : A ↦ z.1) r R (fun z _ ↦ (hr_mem z).2.le)
  have : Countable u := (hu_disj.countable_of_isOpen
    (fun z _ ↦ isOpen_parabolicCylinder z.1.1 z.1.2 (r z))
    (fun z _ ↦ parabolicCylinder_nonempty (hr_mem z).1)).to_subtype
  let W : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ⋃ z : u, parabolicCylinder z.1.1.1 z.1.1.2 (r z.1)
  have hW_sub_V : W ⊆ V := iUnion_subset fun z ↦ hr_sub z.1
  have hdisj_sub : Pairwise (Function.onFun Disjoint fun z : u ↦
      parabolicCylinder z.1.1.1 z.1.1.2 (r z.1)) :=
    fun x y hxy ↦ hu_disj x.2 y.2 (Subtype.coe_ne_coe.2 hxy)
  have hmeas_sub : ∀ z : u, MeasurableSet (parabolicCylinder z.1.1.1 z.1.1.2 (r z.1)) :=
    fun z ↦ measurableSet_parabolicCylinder z.1.1.1 z.1.1.2 (r z.1)
  have hr_bound : ∀ z : u, ENNReal.ofReal ((r z.1) ^ s) ≤
      ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in parabolicCylinder z.1.1.1 z.1.1.2 (r z.1), g w := by
    intro z
    have hrz : 0 < r z.1 := (hr_mem z.1).1
    have hpow : (r z.1) ^ s * (r z.1) ^ (-s) = 1 := by
      rw [← Real.rpow_add hrz, add_neg_cancel, Real.rpow_zero]
    let int_z := ∫ w in parabolicCylinder z.1.1.1 z.1.1.2 (r z.1), f w
    have h2 : (r z.1) ^ s * ε₀ ≤ int_z := by
      have h1 := mul_le_mul_of_nonneg_left (hr_dens z.1) (Real.rpow_pos_of_pos hrz s).le
      rwa [← mul_assoc, hpow, one_mul] at h1
    have hmul : (r z.1) ^ s ≤ ε₀⁻¹ * int_z :=
      (show (r z.1) ^ s = ε₀⁻¹ * ((r z.1) ^ s * ε₀) by field_simp [hε₀.ne']).trans_le
        (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hε₀.le))
    calc ENNReal.ofReal ((r z.1) ^ s)
        ≤ ENNReal.ofReal (ε₀⁻¹ * int_z) := ENNReal.ofReal_le_ofReal hmul
      _ = ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in parabolicCylinder z.1.1.1 z.1.1.2 (r z.1), g w := by
          rw [ENNReal.ofReal_mul (inv_nonneg.2 hε₀.le),
            ofReal_integral_eq_lintegral_ofReal (hf.mono_set (hr_sub z.1)).integrable
              (ae_mono (Measure.restrict_mono (hr_sub z.1) le_rfl) hf_nn)]
  have hsum_rs : (∑' z : u, ENNReal.ofReal ((r z.1) ^ s)) ≤
      ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in W, g w := by
    calc (∑' z : u, ENNReal.ofReal ((r z.1) ^ s))
        ≤ ∑' z : u, ENNReal.ofReal ε₀⁻¹ *
            ∫⁻ w in parabolicCylinder z.1.1.1 z.1.1.2 (r z.1), g w := tsum_le_tsum hr_bound
      _ = ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in W, g w := by
          rw [ENNReal.tsum_mul_left, lintegral_iUnion hmeas_sub hdisj_sub]
  have hW_lt_γ : (volume.restrict V) W < γ := by
    have hvolW : volume W ≤ ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * M :=
      calc volume W = ∑' z : u, volume (parabolicCylinder z.1.1.1 z.1.1.2 (r z.1)) :=
            measure_iUnion hdisj_sub hmeas_sub
        _ ≤ ∑' z : u, ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * ω *
              ENNReal.ofReal ((r z.1) ^ s) := by
            refine tsum_le_tsum fun z ↦ ?_
            have hrz : 0 < r z.1 := (hr_mem z.1).1
            rw [volume_parabolicCylinder z.1.1.1 z.1.1.2 hrz.le]
            have hrpow : (r z.1) ^ (n + 2) ≤ R ^ ((n + 2 : ℝ) - s) * (r z.1) ^ s :=
              calc (r z.1) ^ (n + 2) = (r z.1) ^ ((n + 2 : ℝ)) := by
                    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_ofNat]
                _ = (r z.1) ^ ((n + 2 : ℝ) - s) * (r z.1) ^ s := by
                    rw [← Real.rpow_add hrz, sub_add_cancel]
                _ ≤ R ^ ((n + 2 : ℝ) - s) * (r z.1) ^ s := mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow hrz.le (hr_mem z.1).2.le hexp_pos.le) (by positivity)
            calc ENNReal.ofReal ((r z.1) ^ (n + 2)) * ω
                ≤ ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s) * (r z.1) ^ s) * ω := by gcongr
              _ = ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * ω * ENNReal.ofReal ((r z.1) ^ s) := by
                  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR_mem.1.le _)]; ring
        _ = ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * ω *
              ∑' z : u, ENNReal.ofReal ((r z.1) ^ s) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * ω *
              (ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in W, g w) := by gcongr
        _ ≤ ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * M := by
            dsimp only [M]
            calc ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) * ω *
                  (ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in W, g w)
                = ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) *
                    (ω * ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in W, g w) := by ring
              _ ≤ ENNReal.ofReal (R ^ ((n + 2 : ℝ) - s)) *
                    (ω * ENNReal.ofReal ε₀⁻¹ * ∫⁻ w, g w ∂(volume.restrict V)) := by gcongr
    exact ((Measure.restrict_apply_le V W).trans hvolW).trans_lt hR_vol
  have hlint_lt : ∫⁻ w in W, g w < η := by
    have h := hγ_ac W hW_lt_γ; rwa [Measure.restrict_restrict_of_subset hW_sub_V] at h
  refine ⟨u, inferInstance, fun z ↦ z.1.1, fun z ↦ 5 * r z.1,
    fun z ↦ by linarith [(hr_mem z.1).1], fun z ↦ by linarith [(hr_mem z.1).2, hR_mem.2], ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hju, hj_sub⟩ := hu_cov ⟨x, hx⟩ (mem_univ _)
    exact mem_iUnion.2 ⟨⟨j, hju⟩, hj_sub (center_mem_parabolicCylinder_iff.2 (hr_mem ⟨x, hx⟩).1)⟩
  · have hstep : ∫⁻ w in W, g w ≤ ε / K := hlint_lt.le.trans (min_le_right _ _)
    calc (∑' z : u, ENNReal.ofReal ((5 * r z.1) ^ s))
        = ENNReal.ofReal ((5 : ℝ) ^ s) * ∑' z : u, ENNReal.ofReal ((r z.1) ^ s) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun z ↦ by
            rw [Real.mul_rpow (by norm_num) (hr_mem z.1).1.le,
              ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) s)]
      _ ≤ ENNReal.ofReal ((5 : ℝ) ^ s) * (ENNReal.ofReal ε₀⁻¹ * ∫⁻ w in W, g w) := by gcongr
      _ = K * ∫⁻ w in W, g w := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5) s)]
      _ ≤ K * (ε / K) := by gcongr
      _ ≤ ε := ENNReal.mul_div_le

/-- **Parabolic Local $L^1$ Upper-Density Vanishing Theorem**: for any open set
`U ⊆ EuclideanSpace ℝ (Fin n) × ℝ` (`n ≥ 1`), any locally integrable function `f` that is
nonnegative almost everywhere on `U`, and any exponent `s < n + 2`, the set of points `z ∈ U`
where `r ^ (-s) * ∫_{Q_r(z)} f` fails to converge to `0` along sequences of cylinders contained in
`U` has zero $s$-dimensional parabolic Hausdorff measure $\mathcal{P}^s$. -/
theorem parabolicHausdorffMeasure_eq_zero_of_limsup_density_pos
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict U] f) (hf : LocallyIntegrableOn f U volume)
    {s : ℝ} (hsn : s < (n + 2 : ℝ)) :
    parabolicHausdorffMeasure s
      {z ∈ U | ∃ ε > 0, ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, parabolicCylinder z.1 z.2 r ⊆ U ∧
        ε ≤ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w} = 0 := by
  obtain ⟨u, hu_open, hu_cov, hu_int⟩ := hf.exists_nat_integrableOn
  let V : ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) := fun k ↦ u k ∩ U
  let T : ℕ × ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) := fun p ↦
    {z ∈ V p.1 | ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, parabolicCylinder z.1 z.2 r ⊆ V p.1 ∧
      (1 / (p.2 + 1 : ℝ)) ≤ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w}
  have hsub : {z ∈ U | ∃ ε > 0, ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, parabolicCylinder z.1 z.2 r ⊆ U ∧
      ε ≤ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w} ⊆ ⋃ p : ℕ × ℕ, T p := by
    rintro z ⟨hzU, ε, hε, hz_dens⟩
    obtain ⟨k, hzk⟩ := mem_iUnion.1 (hu_cov hzU)
    obtain ⟨r_max, hrmax_pos, hcyl_Vk⟩ :=
      exists_radius_parabolicCylinder_subset_of_isOpen ((hu_open k).inter hU) ⟨hzk, hzU⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨(k, m), ⟨hzk, hzU⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨r, hr_mem, _, hr_ge⟩ := hz_dens (min δ r_max) (lt_min hδ hrmax_pos)
    exact ⟨r, ⟨hr_mem.1, hr_mem.2.trans_le (min_le_left _ _)⟩,
      hcyl_Vk (hr_mem.2.trans_le (min_le_right _ _)), hm.le.trans hr_ge⟩
  have hT_zero : ∀ p : ℕ × ℕ, parabolicHausdorffOuterMeasure s (T p) = 0 := fun p ↦
    parabolicHausdorffMeasure_eq_zero_of_integrableOn_density
      (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hf_nn)
      (hu_int p.1) hsn (by positivity)
  simpa using measure_mono_null (μ := parabolicHausdorffOuterMeasure s) hsub
    ((measure_iUnion_null_iff (μ := parabolicHausdorffOuterMeasure s)).2 hT_zero)

/-- Filter-tendsto formulation of `parabolicHausdorffMeasure_eq_zero_of_limsup_density_pos`:
for `s < n + 2` and `f ≥ 0` a.e. locally integrable on open `U`, the set of `z ∈ U` where
`r ↦ r ^ (-s) * ∫_{Q_r(z)} f` does not converge to `0` as `r → 0⁺` has $\mathcal{P}^s$-measure
zero. -/
theorem parabolicHausdorffMeasure_eq_zero_of_not_tendsto_density
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf_nn : 0 ≤ᵐ[volume.restrict U] f) (hf : LocallyIntegrableOn f U volume)
    {s : ℝ} (hsn : s < (n + 2 : ℝ)) :
    parabolicHausdorffMeasure s
      {z ∈ U | ¬ Tendsto (fun r ↦ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w)
        (𝓝[>] 0) (𝓝 0)} = 0 := by
  have hzero : parabolicHausdorffOuterMeasure s
      {z ∈ U | ∃ ε > 0, ∀ δ > 0, ∃ r ∈ Set.Ioo 0 δ, parabolicCylinder z.1 z.2 r ⊆ U ∧
        ε ≤ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w} = 0 :=
    parabolicHausdorffMeasure_eq_zero_of_limsup_density_pos hU hf_nn hf hsn
  simpa using measure_mono_null (μ := parabolicHausdorffOuterMeasure s) (fun z hz ↦ by
    obtain ⟨hzU, hnot⟩ := hz
    obtain ⟨r_max, hrmax_pos, hcyl_U⟩ := exists_radius_parabolicCylinder_subset_of_isOpen hU hzU
    rw [Metric.tendsto_nhds] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    refine ⟨hzU, ε, hε, fun δ hδ ↦ ?_⟩
    obtain ⟨r, hr_dist, hr_mem⟩ :=
      (hfreq.and_eventually (Ioo_mem_nhdsGT (lt_min hδ hrmax_pos))).exists
    have hsub_U := hcyl_U (hr_mem.2.trans_le (min_le_right _ _))
    have hnn_int : 0 ≤ r ^ (-s) * ∫ w in parabolicCylinder z.1 z.2 r, f w :=
      mul_nonneg (Real.rpow_nonneg hr_mem.1.le _) <|
        setIntegral_nonneg_of_ae_restrict (ae_mono (Measure.restrict_mono hsub_U le_rfl) hf_nn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int] at hr_dist
    exact ⟨r, ⟨hr_mem.1, hr_mem.2.trans_le (min_le_left _ _)⟩, hsub_U, hr_dist⟩) hzero

end ParabolicDensity

section Witnesses

/-- Empty-set witness: `parabolicHausdorffMeasure 1 ∅ = 0` on `ℝ³ × ℝ`. -/
theorem parabolicHausdorffMeasure_one_empty_fin3 :
    parabolicHausdorffMeasure 1 (∅ : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) = 0 :=
  parabolicHausdorffMeasure_empty 1

/-- Singleton witness: `parabolicHausdorffMeasure 1 {(0, 0)} = 0` on `ℝ³ × ℝ`. -/
theorem parabolicHausdorffMeasure_one_singleton_zero_fin3 :
    parabolicHausdorffMeasure 1 ({(0, 0)} : Set (EuclideanSpace ℝ (Fin 3) × ℝ)) = 0 :=
  parabolicHausdorffMeasure_singleton zero_lt_one (0, 0)

/-- Positive-measure witness: the unit spatial line segment
`{(τ • e₀, 0) | τ ∈ [0, 1]}` in `EuclideanSpace ℝ (Fin 3) × ℝ` has strictly positive
`1`-dimensional parabolic Hausdorff measure (`parabolicHausdorffMeasure 1 S ≥ 1 / 2 > 0`). -/
theorem parabolicHausdorffMeasure_one_unitSegment_pos :
    0 < parabolicHausdorffMeasure 1
      {(τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : ℝ)) | τ ∈ Set.Icc (0 : ℝ) 1} := by
  let S : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
    {(τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : ℝ)) | τ ∈ Set.Icc (0 : ℝ) 1}
  suffices hle : (1 / 2 : ℝ≥0∞) ≤ parabolicHausdorffPreMeasure 1 1 S by
    have hpos : (0 : ℝ≥0∞) < 1 / 2 := ENNReal.div_pos one_ne_zero ENNReal.ofNat_ne_top
    rw [parabolicHausdorffMeasure_def]
    exact hpos.trans_le (hle.trans
      (le_iSup₂ (f := fun δ (_ : 0 < δ) ↦ parabolicHausdorffPreMeasure 1 δ S) 1 zero_lt_one))
  rw [parabolicHausdorffPreMeasure_eq_iInf_seq zero_lt_one]
  refine le_iInf fun c ↦ le_iInf fun r ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
  have hproj : Set.Icc (0 : ℝ) 1 ⊆ ⋃ i, Set.Ioo ((c i).1 0 - r i) ((c i).1 0 + r i) := fun τ hτ ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨τ, hτ, rfl⟩)
    rw [mem_parabolicCylinder] at hi
    have hcoord : |τ - (c i).1 0| < r i :=
      calc |τ - (c i).1 0| = ‖(τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - (c i).1) 0‖ := by
            simp [Real.norm_eq_abs]
        _ ≤ ‖τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - (c i).1‖ := PiLp.norm_apply_le _ 0
        _ = dist (τ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (c i).1 := (dist_eq_norm _ _).symm
        _ < r i := hi.1
    obtain ⟨h1, h2⟩ := abs_lt.1 hcoord; exact mem_iUnion.2 ⟨i, by linarith, by linarith⟩
  refine ENNReal.div_le_of_le_mul' ?_
  calc (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by simp [Real.volume_Icc]
    _ ≤ ∑' i, volume (Set.Ioo ((c i).1 0 - r i) ((c i).1 0 + r i)) :=
        (measure_mono hproj).trans (measure_iUnion_le _)
    _ = ∑' i, ((2 : ℝ≥0∞) * ENNReal.ofReal ((r i) ^ (1 : ℝ))) := tsum_congr fun i ↦ by
        rw [Real.volume_Ioo, show (c i).1 0 + r i - ((c i).1 0 - r i) = 2 * r i by ring,
          Real.rpow_one, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ = 2 * ∑' i, ENNReal.ofReal ((r i) ^ (1 : ℝ)) := ENNReal.tsum_mul_left

/-- Positive Campanato witness: the linear coordinate map `(x, t) ↦ x 0` on
`EuclideanSpace ℝ (Fin 3) × ℝ` satisfies the $L^p$ Campanato oscillation bound with exponent
`α = 1` and constant `M = 2` on every centered parabolic cylinder of positive radius. -/
theorem linearCoord_parabolicCampanato_bound {p : ℝ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    let f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun z ↦ z.1 0
    (⨍ z in parabolicCylinder x t r,
      ‖f z - ⨍ w in parabolicCylinder x t r, f w‖ ^ p) ^ (1 / p) ≤ 2 * r ^ (1 : ℝ) := by
  intro f
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let Q := parabolicCylinder x t r
  have hQ0 : volume Q ≠ 0 := (volume_parabolicCylinder_pos x t hr).ne'
  have hQ_lt : volume Q < ⊤ := volume_parabolicCylinder_lt_top x t r
  have : Fact (volume Q < ⊤) := ⟨hQ_lt⟩
  have hf_cont : Continuous f := (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have hmem_lp : MemLp f (ENNReal.ofReal p) (volume.restrict Q) := by
    refine MemLp.of_bound hf_cont.aestronglyMeasurable (‖x 0‖ + r) ?_
    rw [ae_restrict_iff' (measurableSet_parabolicCylinder x t r)]
    refine ae_of_all _ fun z hz ↦ ?_; rw [mem_parabolicCylinder] at hz
    have hcoord : ‖z.1 0 - x 0‖ ≤ dist z.1 x := by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (z.1 - x) 0
    exact (norm_le_insert' (z.1 0) (x 0)).trans (by linarith)
  have hf_int : IntegrableOn f Q volume :=
    hmem_lp.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  have havg_mem : (⨍ w in Q, f w) ∈ Metric.closedBall (x 0) r := by
    refine (convex_closedBall (x 0) r).set_average_mem isClosed_closedBall hQ0 hQ_lt.ne ?_ hf_int
    rw [ae_restrict_iff' (measurableSet_parabolicCylinder x t r)]
    refine ae_of_all _ fun w hw ↦ ?_
    rw [mem_parabolicCylinder] at hw; rw [Metric.mem_closedBall, dist_eq_norm]
    exact (PiLp.norm_apply_le (w.1 - x) 0).trans (by simpa [dist_eq_norm] using hw.1.le)
  have hpt : ∀ z ∈ Q, ‖f z - ⨍ w in Q, f w‖ ^ p ≤ (2 * r) ^ p := fun z hz ↦ by
    rw [mem_parabolicCylinder] at hz; rw [Metric.mem_closedBall, dist_eq_norm] at havg_mem
    have hzx : ‖z.1 0 - x 0‖ ≤ r :=
      (PiLp.norm_apply_le (z.1 - x) 0).trans (by simpa [dist_eq_norm] using hz.1.le)
    have htri := norm_sub_le_norm_sub_add_norm_sub (z.1 0) (x 0) (⨍ w in Q, f w)
    rw [norm_sub_rev (x 0)] at htri
    exact Real.rpow_le_rpow (norm_nonneg _) (htri.trans (by linarith)) hp0.le
  have hfp_int : IntegrableOn (fun z ↦ ‖f z - ⨍ w in Q, f w‖ ^ p) Q volume := by
    rw [IntegrableOn]; simpa [ENNReal.toReal_ofReal hp0.le] using
      (hmem_lp.sub (memLp_const _)).integrable_norm_rpow
        (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
  have havg_le : (⨍ z in Q, ‖f z - ⨍ w in Q, f w‖ ^ p) ≤ (2 * r) ^ p :=
    (convex_Iic ((2 * r) ^ p)).set_average_mem isClosed_Iic hQ0 hQ_lt.ne
      ((ae_restrict_iff' (measurableSet_parabolicCylinder x t r)).2 (ae_of_all _ hpt)) hfp_int
  calc (⨍ z in Q, ‖f z - ⨍ w in Q, f w‖ ^ p) ^ (1 / p) ≤ ((2 * r) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (average_nonneg fun _ ↦ by positivity) havg_le (by positivity)
    _ = 2 * r ^ (1 : ℝ) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
          Real.rpow_one]

end Witnesses

end PDE.Parabolic
