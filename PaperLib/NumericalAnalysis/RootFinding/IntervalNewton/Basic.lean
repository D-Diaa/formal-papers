module

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Midpoint-Radius Geometry, Zero-Avoiding Division, and Interval Extensions

This module develops the foundational interval-arithmetic and range-enclosure infrastructure on
`NonemptyInterval ℝ` underlying one-dimensional self-validated root-finding methods:

1. **Midpoint and semi-width (radius)** (`PaperLib.NonemptyInterval.midpoint`,
   `PaperLib.NonemptyInterval.radius`): endpoint reconstructions
   `X.fst = X.midpoint - X.radius` and `X.snd = X.midpoint + X.radius`, the metric membership
   characterization `x ∈ X ↔ |x - X.midpoint| ≤ X.radius`, algebraic rules under Minkowski
   addition, subtraction, negation, and scalar multiplication, and inclusion monotonicity
   `X ≤ Y → X.radius ≤ Y.radius`.
2. **Zero-avoiding interval reciprocal and quotients** (`PaperLib.NonemptyInterval.invInterval`,
   `PaperLib.NonemptyInterval.divInterval`, `PaperLib.NonemptyInterval.scalarDivInterval`):
   exactness of set-valued reciprocals and quotients under `(0 : ℝ) ∉ B`, involution and
   inclusion monotonicity, homogeneity under nonzero scalar actions (via `notMem_zero_smul_iff`),
   and sign-uniform midpoint and
   semi-width formulas `(invInterval B).midpoint = B.midpoint / (B.fst * B.snd)` and
   `(invInterval B).radius = B.radius / (B.fst * B.snd)`.
3. **Nonempty compact interval intersection** (`PaperLib.NonemptyInterval.inter`): intersection
   of two compact intervals with nonempty overlap, inclusion lattice laws, semi-width contraction,
   and compatibility with the meet `(A : Interval ℝ) ⊓ (B : Interval ℝ)` on the extended interval
   lattice `Interval ℝ`.
4. **Interval extensions, united range extensions, and monotone endpoint extensions**
   (`PaperLib.NonemptyInterval.IsIntervalExtensionOn`,
   `PaperLib.NonemptyInterval.IsIntervalExtension`,
   `PaperLib.NonemptyInterval.endpointExtension`,
   `PaperLib.NonemptyInterval.unitedExtensionOn`,
   `PaperLib.NonemptyInterval.unitedExtension`): inclusion-minimal united range extensions of
   continuous functions, endpoint extensions of monotone and antitone functions, and the cubic
   counterexample showing that strict monotonicity of a differentiable function `f` with
   `deriv f > 0` on `[0, 1]` does not make `endpointExtension (deriv f)` an interval extension of
   `deriv f`.

## Main definitions

* `PaperLib.NonemptyInterval.midpoint`, `PaperLib.NonemptyInterval.radius`: midpoint and
  semi-width (radius) of a nonempty compact real interval.
* `PaperLib.NonemptyInterval.invInterval`, `PaperLib.NonemptyInterval.divInterval`,
  `PaperLib.NonemptyInterval.scalarDivInterval`: zero-avoiding interval reciprocal, interval
  quotient, and scalar-by-interval quotient.
* `PaperLib.NonemptyInterval.inter`: intersection of two overlapping nonempty compact real
  intervals.
* `PaperLib.NonemptyInterval.IsIntervalExtensionOn`,
  `PaperLib.NonemptyInterval.IsIntervalExtension`,
  `PaperLib.NonemptyInterval.endpointExtension`,
  `PaperLib.NonemptyInterval.unitedExtensionOn`,
  `PaperLib.NonemptyInterval.unitedExtension`: local and global interval extensions, monotone
  endpoint maps, and minimal united range extensions.

## Main results

* `PaperLib.NonemptyInterval.fst_eq_midpoint_sub_radius`,
  `PaperLib.NonemptyInterval.snd_eq_midpoint_add_radius`,
  `PaperLib.NonemptyInterval.radius_pos_iff`,
  `PaperLib.NonemptyInterval.radius_eq_zero_iff_fst_eq_snd`,
  `PaperLib.NonemptyInterval.eq_pure_midpoint_iff_radius_eq_zero`,
  `PaperLib.NonemptyInterval.midpoint_mem`,
  `PaperLib.NonemptyInterval.mem_iff_abs_sub_midpoint_le_radius`,
  `PaperLib.NonemptyInterval.radius_mono`: endpoint reconstruction, membership characterization,
  and inclusion monotonicity of semi-width.
* `PaperLib.NonemptyInterval.notMem_zero_iff`,
  `PaperLib.NonemptyInterval.ne_zero_of_mem_of_notMem_zero`,
  `PaperLib.NonemptyInterval.fst_ne_zero_of_notMem_zero`,
  `PaperLib.NonemptyInterval.snd_ne_zero_of_notMem_zero`,
  `PaperLib.NonemptyInterval.fst_mul_snd_pos_of_notMem_zero`,
  `PaperLib.NonemptyInterval.fst_mul_snd_eq_abs_fst_mul_abs_snd_of_notMem_zero`,
  `PaperLib.NonemptyInterval.snd_inv_le_fst_inv_of_notMem_zero`,
  `PaperLib.NonemptyInterval.coe_invInterval_of_notMem_zero`,
  `PaperLib.NonemptyInterval.coe_divInterval_of_notMem_zero`,
  `PaperLib.NonemptyInterval.coe_scalarDivInterval_of_notMem_zero`,
  `PaperLib.NonemptyInterval.invInterval_smul`,
  `PaperLib.NonemptyInterval.scalarDivInterval_smul_right`,
  `PaperLib.NonemptyInterval.midpoint_invInterval_of_notMem_zero`,
  `PaperLib.NonemptyInterval.radius_invInterval_of_notMem_zero`,
  `PaperLib.NonemptyInterval.midpoint_scalarDivInterval_of_notMem_zero`,
  `PaperLib.NonemptyInterval.radius_scalarDivInterval_of_notMem_zero`: exact set-valued range,
  homogeneity, and sign-uniform midpoint/semi-width laws for interval reciprocals and quotients.
* `PaperLib.NonemptyInterval.coe_inter`, `PaperLib.NonemptyInterval.inter_le_left`,
  `PaperLib.NonemptyInterval.inter_le_right`, `PaperLib.NonemptyInterval.le_inter`,
  `PaperLib.NonemptyInterval.coe_inter_interval`: lattice properties and `Interval ℝ`
  compatibility for interval intersection.
* `PaperLib.NonemptyInterval.isIntervalExtensionOn_endpointExtension_of_monotoneOn`,
  `PaperLib.NonemptyInterval.isIntervalExtensionOn_endpointExtension_of_antitoneOn`,
  `PaperLib.NonemptyInterval.coe_endpointExtension_eq_image_of_monotoneOn`,
  `PaperLib.NonemptyInterval.coe_endpointExtension_eq_image_of_antitoneOn`,
  `PaperLib.NonemptyInterval.coe_unitedExtensionOn`,
  `PaperLib.NonemptyInterval.isIntervalExtensionOn_unitedExtensionOn`,
  `PaperLib.NonemptyInterval.unitedExtensionOn_le_of_isIntervalExtensionOn`, and
`PaperLib.NonemptyInterval.exists_strictMono_deriv_pos_not_isIntervalExtensionOn_endpointExtension`
  (exactness, minimality of united range extensions, and non-monotone derivative sharpness).

## References

* R. E. Moore, *Methods and Applications of Interval Analysis*, SIAM, 1979,
  DOI `10.1137/1.9781611970906`.
* G. Alefeld and J. Herzberger, *Introduction to Interval Computations*, Academic Press, 1983,
  DOI `10.1016/c2009-0-21898-8`.
* R. E. Moore, R. B. Kearfott, and M. J. Cloud, *Introduction to Interval Analysis*, SIAM, 2009,
  DOI `10.1137/1.9780898717716`.

## Tags

interval arithmetic, midpoint-radius, interval division, interval extension, united extension
-/

public section

open Set _root_.NonemptyInterval
open scoped Pointwise

namespace PaperLib.NonemptyInterval

/-! ### Private helpers -/

private lemma fst_mem_self (X : NonemptyInterval ℝ) : X.fst ∈ X :=
  ⟨le_rfl, X.fst_le_snd⟩

private lemma snd_mem_self (X : NonemptyInterval ℝ) : X.snd ∈ X :=
  ⟨X.fst_le_snd, le_rfl⟩

private lemma inv_le_inv_of_mul_pos {u v : ℝ} (huv : u ≤ v) (hprod : 0 < u * v) :
    v⁻¹ ≤ u⁻¹ := by
  have hu : u ≠ 0 := fun h ↦ by simp [h] at hprod
  have hv : v ≠ 0 := fun h ↦ by simp [h] at hprod
  have hdiff : 0 ≤ u⁻¹ - v⁻¹ := by
    have heq : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by field_simp
    rw [heq]
    exact div_nonneg (sub_nonneg.mpr huv) hprod.le
  linarith

/-! ### Midpoint and semi-width (radius) -/

/-- The midpoint `(X.fst + X.snd) / 2` of a nonempty compact real interval `X`. -/
@[expose]
noncomputable def midpoint (X : NonemptyInterval ℝ) : ℝ :=
  (X.fst + X.snd) / 2

/-- The semi-width (or radius) `(X.snd - X.fst) / 2` of a nonempty compact real interval `X`. -/
@[expose]
noncomputable def radius (X : NonemptyInterval ℝ) : ℝ :=
  (X.snd - X.fst) / 2

/-- Definitional expansion of `PaperLib.NonemptyInterval.midpoint`. -/
theorem midpoint_def (X : NonemptyInterval ℝ) :
    midpoint X = (X.fst + X.snd) / 2 := rfl

/-- Definitional expansion of `PaperLib.NonemptyInterval.radius`. -/
theorem radius_def (X : NonemptyInterval ℝ) :
    radius X = (X.snd - X.fst) / 2 := rfl

/-- The semi-width of `X` equals half of its interval length `X.length = X.snd - X.fst`. -/
theorem radius_eq_half_length (X : NonemptyInterval ℝ) :
    radius X = X.length / 2 := rfl

@[simp, grind =]
theorem midpoint_pure (r : ℝ) : midpoint (pure r) = r := by
  rw [midpoint_def, pure_fst, pure_snd]
  ring

@[simp, grind =]
theorem radius_pure (r : ℝ) : radius (pure r) = 0 := by
  rw [radius_def, pure_fst, pure_snd]
  ring

@[simp, grind =]
theorem midpoint_zero : midpoint (0 : NonemptyInterval ℝ) = 0 := by
  rw [← pure_zero, midpoint_pure]

@[simp, grind =]
theorem radius_zero : radius (0 : NonemptyInterval ℝ) = 0 := by
  rw [← pure_zero, radius_pure]

/-- The lower endpoint of `X` is its midpoint minus its semi-width. -/
theorem fst_eq_midpoint_sub_radius (X : NonemptyInterval ℝ) :
    X.fst = midpoint X - radius X := by
  rw [midpoint_def, radius_def]
  ring

/-- The upper endpoint of `X` is its midpoint plus its semi-width. -/
theorem snd_eq_midpoint_add_radius (X : NonemptyInterval ℝ) :
    X.snd = midpoint X + radius X := by
  rw [midpoint_def, radius_def]
  ring

/-- The semi-width of any nonempty compact real interval is nonnegative. -/
@[simp]
theorem radius_nonneg (X : NonemptyInterval ℝ) : 0 ≤ radius X := by
  rw [radius_def]
  linarith [X.fst_le_snd]

/-- The semi-width of `X` is strictly positive if and only if `X.fst < X.snd`. -/
theorem radius_pos_iff {X : NonemptyInterval ℝ} :
    0 < radius X ↔ X.fst < X.snd := by
  rw [radius_def]
  constructor <;> intro h <;> linarith

/-- The semi-width of `X` vanishes if and only if its endpoints coincide. -/
theorem radius_eq_zero_iff_fst_eq_snd {X : NonemptyInterval ℝ} :
    radius X = 0 ↔ X.fst = X.snd := by
  rw [radius_def]
  constructor <;> intro h <;> linarith

/-- A compact interval `X` equals the degenerate interval at its midpoint if and only if its
semi-width is zero. -/
theorem eq_pure_midpoint_iff_radius_eq_zero {X : NonemptyInterval ℝ} :
    X = pure (midpoint X) ↔ radius X = 0 := by
  constructor
  · intro h
    rw [h, radius_pure]
  · intro h
    have heq : X.fst = X.snd := radius_eq_zero_iff_fst_eq_snd.mp h
    ext <;> [rw [pure_fst, midpoint_def, heq]; rw [pure_snd, midpoint_def, heq]] <;> ring

/-- The midpoint of any nonempty compact real interval belongs to the interval. -/
theorem midpoint_mem (X : NonemptyInterval ℝ) : midpoint X ∈ X := by
  rw [mem_def, midpoint_def]
  constructor <;> linarith [X.fst_le_snd]

/-- A real number `x` lies in `X` if and only if its distance from `midpoint X` is at most
`radius X`. -/
theorem mem_iff_abs_sub_midpoint_le_radius {X : NonemptyInterval ℝ} {x : ℝ} :
    x ∈ X ↔ |x - midpoint X| ≤ radius X := by
  rw [mem_def, abs_le, fst_eq_midpoint_sub_radius X, snd_eq_midpoint_add_radius X]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every point `x ∈ X` lies within `radius X` of `midpoint X`. -/
theorem abs_sub_midpoint_le_radius {X : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ X) :
    |x - midpoint X| ≤ radius X :=
  mem_iff_abs_sub_midpoint_le_radius.mp hx

/-- Symmetric form of `abs_sub_midpoint_le_radius`: `|midpoint X - x| ≤ radius X` for `x ∈ X`. -/
theorem abs_midpoint_sub_le_radius {X : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ X) :
    |midpoint X - x| ≤ radius X := by
  rw [abs_sub_comm]
  exact abs_sub_midpoint_le_radius hx

/-- The midpoint of an unordered interval `unordered a b` is `(a + b) / 2`. -/
theorem midpoint_unordered (a b : ℝ) :
    midpoint (unordered a b) = (a + b) / 2 := by
  rw [midpoint_def, fst_unordered, snd_unordered, min_add_max]

/-- The semi-width of an unordered interval `unordered a b` is `|a - b| / 2`. -/
theorem radius_unordered (a b : ℝ) :
    radius (unordered a b) = |a - b| / 2 := by
  rw [radius_def, fst_unordered, snd_unordered]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Midpoint is additive with respect to Minkowski interval addition. -/
@[simp, grind =]
theorem midpoint_add (X Y : NonemptyInterval ℝ) :
    midpoint (X + Y) = midpoint X + midpoint Y := by
  rw [midpoint_def, midpoint_def, midpoint_def, fst_add, snd_add]
  ring

/-- Midpoint commutes with Minkowski interval subtraction. -/
@[simp, grind =]
theorem midpoint_sub (X Y : NonemptyInterval ℝ) :
    midpoint (X - Y) = midpoint X - midpoint Y := by
  rw [midpoint_def, midpoint_def, midpoint_def, fst_sub, snd_sub]
  ring

@[simp, grind =]
theorem midpoint_neg (X : NonemptyInterval ℝ) :
    midpoint (-X) = -midpoint X := by
  rw [midpoint_def, midpoint_def, fst_neg, snd_neg]
  ring

/-- Midpoint is homogeneous with respect to real scalar multiplication on intervals. -/
@[simp, grind =]
theorem midpoint_smul (c : ℝ) (X : NonemptyInterval ℝ) :
    midpoint (c • X) = c * midpoint X := by
  rw [smul_def, midpoint_unordered, midpoint_def]
  ring

/-- Semi-width is additive with respect to Minkowski interval addition. -/
@[simp, grind =]
theorem radius_add (X Y : NonemptyInterval ℝ) :
    radius (X + Y) = radius X + radius Y := by
  rw [radius_def, radius_def, radius_def, fst_add, snd_add]
  ring

/-- Minkowski interval subtraction adds semi-widths: `radius (X - Y) = radius X + radius Y`. -/
@[simp, grind =]
theorem radius_sub (X Y : NonemptyInterval ℝ) :
    radius (X - Y) = radius X + radius Y := by
  rw [radius_def, radius_def, radius_def, fst_sub, snd_sub]
  ring

@[simp, grind =]
theorem radius_neg (X : NonemptyInterval ℝ) :
    radius (-X) = radius X := by
  rw [radius_def, radius_def, fst_neg, snd_neg]
  ring

/-- Semi-width scales by `|c|` under real scalar multiplication on intervals. -/
@[simp, grind =]
theorem radius_smul (c : ℝ) (X : NonemptyInterval ℝ) :
    radius (c • X) = |c| * radius X := by
  rw [smul_def, radius_unordered, ← mul_sub, abs_mul, abs_sub_comm X.fst X.snd,
    abs_of_nonneg (sub_nonneg.mpr X.fst_le_snd), radius_def]
  ring

/-- Inclusion monotonicity of semi-width: if `X ≤ Y` (`X ⊆ Y`), then `radius X ≤ radius Y`. -/
theorem radius_mono {X Y : NonemptyInterval ℝ} (h : X ≤ Y) :
    radius X ≤ radius Y := by
  rw [radius_def, radius_def]
  linarith [h.1, h.2]

/-- Continuity of `PaperLib.NonemptyInterval.midpoint` in the supremum metric. -/
@[continuity, fun_prop]
theorem continuous_midpoint : Continuous midpoint :=
  (continuous_fst.add continuous_snd).div_const 2

/-- Continuity of `PaperLib.NonemptyInterval.radius` in the supremum metric. -/
@[continuity, fun_prop]
theorem continuous_radius : Continuous radius :=
  (continuous_snd.sub continuous_fst).div_const 2

/-! ### Zero-avoiding interval reciprocal and quotients -/

/-- The interval reciprocal `unordered B.snd⁻¹ B.fst⁻¹` of a compact real interval `B`.
When `(0 : ℝ) ∉ B`, `B.snd⁻¹ ≤ B.fst⁻¹` and `invInterval B` coincides with the exact pointwise
reciprocal image `Inv.inv '' (B : Set ℝ)`. -/
@[expose]
noncomputable def invInterval (B : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  unordered B.snd⁻¹ B.fst⁻¹

/-- The interval quotient `A * invInterval B` of `A` by `B`.
When `(0 : ℝ) ∉ B`, its underlying set equals the pointwise quotient `(A : Set ℝ) / (B : Set ℝ)`. -/
@[expose]
noncomputable def divInterval (A B : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  A * invInterval B

/-- The scalar-by-interval quotient `c • invInterval B` of `c : ℝ` by `B`.
When `(0 : ℝ) ∉ B`, its underlying set is `(fun b ↦ c / b) '' (B : Set ℝ)`. -/
@[expose]
noncomputable def scalarDivInterval (c : ℝ) (B : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  c • invInterval B

/-- Definitional expansion of `PaperLib.NonemptyInterval.invInterval`. -/
theorem invInterval_def (B : NonemptyInterval ℝ) :
    invInterval B = unordered B.snd⁻¹ B.fst⁻¹ := rfl

/-- Definitional expansion of `PaperLib.NonemptyInterval.divInterval`. -/
theorem divInterval_def (A B : NonemptyInterval ℝ) :
    divInterval A B = A * invInterval B := rfl

/-- Definitional expansion of `PaperLib.NonemptyInterval.scalarDivInterval`. -/
theorem scalarDivInterval_def (c : ℝ) (B : NonemptyInterval ℝ) :
    scalarDivInterval c B = c • invInterval B := rfl

/-- A compact interval `B` avoids `0` if and only if it lies strictly to the right or strictly to
the left of `0`. -/
theorem notMem_zero_iff {B : NonemptyInterval ℝ} :
    (0 : ℝ) ∉ B ↔ 0 < B.fst ∨ B.snd < 0 := by
  rw [mem_def, not_and_or, not_le, not_le]

/-- Every element of a zero-avoiding compact interval is nonzero. -/
theorem ne_zero_of_mem_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B)
    {b : ℝ} (hb : b ∈ B) : b ≠ 0 := by
  rintro rfl
  exact h0 hb

/-- The lower endpoint of a zero-avoiding compact interval is nonzero. -/
theorem fst_ne_zero_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    B.fst ≠ 0 :=
  ne_zero_of_mem_of_notMem_zero h0 (fst_mem_self B)

/-- The upper endpoint of a zero-avoiding compact interval is nonzero. -/
theorem snd_ne_zero_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    B.snd ≠ 0 :=
  ne_zero_of_mem_of_notMem_zero h0 (snd_mem_self B)

/-- If `(0 : ℝ) ∉ B`, the product of the endpoints of `B` is strictly positive. -/
theorem fst_mul_snd_pos_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    0 < B.fst * B.snd := by
  rcases notMem_zero_iff.mp h0 with hpos | hneg
  · exact mul_pos hpos (lt_of_lt_of_le hpos B.fst_le_snd)
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_lt B.fst_le_snd hneg) hneg

/-- If `(0 : ℝ) ∉ B`, `B.fst * B.snd` equals `|B.fst| * |B.snd|`. -/
theorem fst_mul_snd_eq_abs_fst_mul_abs_snd_of_notMem_zero {B : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ B) : B.fst * B.snd = |B.fst| * |B.snd| := by
  rw [← abs_mul, eq_comm, abs_of_pos (fst_mul_snd_pos_of_notMem_zero h0)]

/-- If `(0 : ℝ) ∉ B`, the reciprocals of the endpoints satisfy `B.snd⁻¹ ≤ B.fst⁻¹`. -/
theorem snd_inv_le_fst_inv_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    B.snd⁻¹ ≤ B.fst⁻¹ :=
  inv_le_inv_of_mul_pos B.fst_le_snd (fst_mul_snd_pos_of_notMem_zero h0)

/-- Explicit ordered-endpoint form of `invInterval B` when `(0 : ℝ) ∉ B`. -/
theorem invInterval_eq_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    invInterval B = ⟨(B.snd⁻¹, B.fst⁻¹), snd_inv_le_fst_inv_of_notMem_zero h0⟩ := by
  rw [invInterval_def, unordered_of_le (snd_inv_le_fst_inv_of_notMem_zero h0)]

/-- Lower endpoint of `invInterval B` when `(0 : ℝ) ∉ B`. -/
theorem fst_invInterval_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    (invInterval B).fst = B.snd⁻¹ := by
  rw [invInterval_eq_of_notMem_zero h0]

/-- Upper endpoint of `invInterval B` when `(0 : ℝ) ∉ B`. -/
theorem snd_invInterval_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    (invInterval B).snd = B.fst⁻¹ := by
  rw [invInterval_eq_of_notMem_zero h0]

/-- If `(0 : ℝ) ∉ B`, then `(0 : ℝ) ∉ invInterval B`. -/
theorem notMem_zero_invInterval {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    (0 : ℝ) ∉ invInterval B := by
  rw [notMem_zero_iff, fst_invInterval_of_notMem_zero h0, snd_invInterval_of_notMem_zero h0]
  rcases notMem_zero_iff.mp h0 with hpos | hneg
  · exact .inl (inv_pos.mpr (lt_of_lt_of_le hpos B.fst_le_snd))
  · exact .inr (inv_lt_zero.mpr (lt_of_le_of_lt B.fst_le_snd hneg))

/-- Interval reciprocation is an involution on zero-avoiding compact intervals. -/
theorem invInterval_invInterval_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    invInterval (invInterval B) = B := by
  have h0' : (0 : ℝ) ∉ invInterval B := notMem_zero_invInterval h0
  ext
  · rw [fst_invInterval_of_notMem_zero h0', snd_invInterval_of_notMem_zero h0, inv_inv]
  · rw [snd_invInterval_of_notMem_zero h0', fst_invInterval_of_notMem_zero h0, inv_inv]

/-- Pointwise reciprocal enclosure: if `(0 : ℝ) ∉ B` and `b ∈ B`, then `b⁻¹ ∈ invInterval B`. -/
theorem inv_mem_invInterval {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B)
    {b : ℝ} (hb : b ∈ B) : b⁻¹ ∈ invInterval B := by
  rw [mem_def, fst_invInterval_of_notMem_zero h0, snd_invInterval_of_notMem_zero h0]
  rcases notMem_zero_iff.mp h0 with hpos | hneg
  · have hb_pos : 0 < b := lt_of_lt_of_le hpos hb.1
    exact ⟨inv_le_inv_of_mul_pos hb.2 (mul_pos hb_pos (lt_of_lt_of_le hb_pos hb.2)),
      inv_le_inv_of_mul_pos hb.1 (mul_pos hpos hb_pos)⟩
  · have hb_neg : b < 0 := lt_of_le_of_lt hb.2 hneg
    exact ⟨inv_le_inv_of_mul_pos hb.2 (mul_pos_of_neg_of_neg hb_neg hneg),
      inv_le_inv_of_mul_pos hb.1 (mul_pos_of_neg_of_neg (lt_of_le_of_lt hb.1 hb_neg) hb_neg)⟩

/-- Exact set-valued range of `invInterval B` when `(0 : ℝ) ∉ B`. -/
theorem coe_invInterval_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    ((invInterval B : NonemptyInterval ℝ) : Set ℝ) = Inv.inv '' (B : Set ℝ) := by
  apply Subset.antisymm
  · intro u hu
    have h0' : (0 : ℝ) ∉ invInterval B := notMem_zero_invInterval h0
    have hu' : u⁻¹ ∈ B := by
      rw [← invInterval_invInterval_of_notMem_zero h0]
      exact inv_mem_invInterval h0' hu
    exact ⟨u⁻¹, hu', inv_inv u⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact inv_mem_invInterval h0 hb

/-- Exact set-valued range of `divInterval A B` when `(0 : ℝ) ∉ B`. -/
theorem coe_divInterval_of_notMem_zero (A : NonemptyInterval ℝ) {B : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ B) :
    ((divInterval A B : NonemptyInterval ℝ) : Set ℝ) = (A : Set ℝ) / (B : Set ℝ) := by
  rw [divInterval_def, coe_mul, coe_invInterval_of_notMem_zero h0]
  ext x
  simp only [Set.mem_mul, Set.mem_image, Set.mem_div]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, (div_eq_mul_inv a b).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b⁻¹, ⟨b, hb, rfl⟩, (div_eq_mul_inv a b).symm⟩

/-- Pointwise quotient enclosure: if `(0 : ℝ) ∉ B`, `a ∈ A`, and `b ∈ B`, then
`a / b ∈ divInterval A B`. -/
theorem div_mem_divInterval {A B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B)
    {a b : ℝ} (ha : a ∈ A) (hb : b ∈ B) : a / b ∈ divInterval A B := by
  rw [divInterval_def, div_eq_mul_inv]
  exact mem_mul_of_mem ha (inv_mem_invInterval h0 hb)

/-- The scalar-by-interval quotient `scalarDivInterval c B` agrees with `divInterval (pure c) B`. -/
theorem scalarDivInterval_eq_divInterval_pure (c : ℝ) (B : NonemptyInterval ℝ) :
    scalarDivInterval c B = divInterval (pure c) B := by
  rw [scalarDivInterval_def, divInterval_def, pure_mul]

/-- Exact set-valued range of `scalarDivInterval c B` when `(0 : ℝ) ∉ B`. -/
theorem coe_scalarDivInterval_of_notMem_zero (c : ℝ) {B : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ B) :
    ((scalarDivInterval c B : NonemptyInterval ℝ) : Set ℝ) = (fun b ↦ c / b) '' (B : Set ℝ) := by
  rw [scalarDivInterval_def, coe_smul, coe_invInterval_of_notMem_zero h0, Set.image_image]
  ext x
  simp [div_eq_mul_inv]

/-- Pointwise scalar-quotient enclosure: if `(0 : ℝ) ∉ B` and `b ∈ B`, then
`c / b ∈ scalarDivInterval c B`. -/
theorem div_mem_scalarDivInterval (c : ℝ) {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B)
    {b : ℝ} (hb : b ∈ B) : c / b ∈ scalarDivInterval c B := by
  rw [scalarDivInterval_def, div_eq_mul_inv]
  exact smul_mem_smul (inv_mem_invInterval h0 hb)

@[simp, grind =]
theorem zero_scalarDivInterval (B : NonemptyInterval ℝ) :
    scalarDivInterval 0 B = 0 := by
  rw [scalarDivInterval_def, _root_.NonemptyInterval.zero_smul]

/-- Inclusion monotonicity of `invInterval` on zero-avoiding compact intervals. -/
theorem invInterval_mono {B₁ B₂ : NonemptyInterval ℝ} (hsub : B₁ ≤ B₂)
    (h0 : (0 : ℝ) ∉ B₂) : invInterval B₁ ≤ invInterval B₂ := by
  have h0₁ : (0 : ℝ) ∉ B₁ := fun h ↦ h0 (coe_subset_coe.mpr hsub h)
  rw [← coe_subset_coe, coe_invInterval_of_notMem_zero h0₁, coe_invInterval_of_notMem_zero h0]
  exact Set.image_mono (coe_subset_coe.mpr hsub)

/-- Inclusion monotonicity of `divInterval` when the outer denominator avoids `0`. -/
theorem divInterval_mono {A₁ A₂ B₁ B₂ : NonemptyInterval ℝ} (hA : A₁ ≤ A₂)
    (hB : B₁ ≤ B₂) (h0 : (0 : ℝ) ∉ B₂) : divInterval A₁ B₁ ≤ divInterval A₂ B₂ := by
  have h0₁ : (0 : ℝ) ∉ B₁ := fun h ↦ h0 (coe_subset_coe.mpr hB h)
  rw [← coe_subset_coe, coe_divInterval_of_notMem_zero A₁ h0₁, coe_divInterval_of_notMem_zero A₂ h0]
  exact Set.div_subset_div (coe_subset_coe.mpr hA) (coe_subset_coe.mpr hB)

/-- Inclusion monotonicity of `scalarDivInterval` when the outer denominator avoids `0`. -/
theorem scalarDivInterval_mono (c : ℝ) {B₁ B₂ : NonemptyInterval ℝ} (hsub : B₁ ≤ B₂)
    (h0 : (0 : ℝ) ∉ B₂) : scalarDivInterval c B₁ ≤ scalarDivInterval c B₂ := by
  rw [scalarDivInterval_def, scalarDivInterval_def]
  exact smul_mono (invInterval_mono hsub h0)

/-- For `c ≠ 0`, `c • B` avoids `0` if and only if `B` avoids `0`. -/
theorem notMem_zero_smul_iff {c : ℝ} (hc : c ≠ 0) {B : NonemptyInterval ℝ} :
    (0 : ℝ) ∉ c • B ↔ (0 : ℝ) ∉ B := by
  simp [mem_smul_iff, hc]

/-- Inverse homogeneity of `invInterval` under nonzero real scalar multiplication. -/
theorem invInterval_smul {c : ℝ} (hc : c ≠ 0) {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    invInterval (c • B) = c⁻¹ • invInterval B := by
  have h0c : (0 : ℝ) ∉ c • B := (notMem_zero_smul_iff hc).mpr h0
  apply SetLike.coe_injective
  rw [coe_invInterval_of_notMem_zero h0c, coe_smul, coe_smul, coe_invInterval_of_notMem_zero h0]
  ext x
  simp only [mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨b, hb, hcb⟩ ↦ ⟨b, hb, by rw [← hcb, mul_inv, mul_comm]⟩,
    fun ⟨b, hb, hcb⟩ ↦ ⟨b, hb, by rw [← hcb, mul_inv, mul_comm]⟩⟩

/-- Right inverse homogeneity of `scalarDivInterval` under nonzero scalar multiplication on the
denominator interval. -/
theorem scalarDivInterval_smul_right (y : ℝ) {c : ℝ} (hc : c ≠ 0) {B : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ B) :
    scalarDivInterval y (c • B) = c⁻¹ • scalarDivInterval y B := by
  rw [scalarDivInterval_def, invInterval_smul hc h0, ← mul_smul, mul_comm y c⁻¹, mul_smul,
    ← scalarDivInterval_def]

/-- Left scalar associativity of `scalarDivInterval`. -/
theorem scalarDivInterval_smul_left (c y : ℝ) (B : NonemptyInterval ℝ) :
    scalarDivInterval (c * y) B = c • scalarDivInterval y B := by
  rw [scalarDivInterval_def, mul_smul, ← scalarDivInterval_def]

/-- Sign-uniform midpoint formula for `invInterval B` when `(0 : ℝ) ∉ B`. -/
theorem midpoint_invInterval_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    midpoint (invInterval B) = midpoint B / (B.fst * B.snd) := by
  have hfst : B.fst ≠ 0 := fst_ne_zero_of_notMem_zero h0
  have hsnd : B.snd ≠ 0 := snd_ne_zero_of_notMem_zero h0
  rw [midpoint_def, fst_invInterval_of_notMem_zero h0, snd_invInterval_of_notMem_zero h0,
    midpoint_def]
  field_simp

/-- Sign-uniform semi-width formula for `invInterval B` when `(0 : ℝ) ∉ B`. -/
theorem radius_invInterval_of_notMem_zero {B : NonemptyInterval ℝ} (h0 : (0 : ℝ) ∉ B) :
    radius (invInterval B) = radius B / (B.fst * B.snd) := by
  have hfst : B.fst ≠ 0 := fst_ne_zero_of_notMem_zero h0
  have hsnd : B.snd ≠ 0 := snd_ne_zero_of_notMem_zero h0
  rw [radius_def, fst_invInterval_of_notMem_zero h0, snd_invInterval_of_notMem_zero h0,
    radius_def]
  field_simp

/-- Sign-uniform midpoint formula for `scalarDivInterval c B` when `(0 : ℝ) ∉ B`. -/
theorem midpoint_scalarDivInterval_of_notMem_zero (c : ℝ) {B : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ B) :
    midpoint (scalarDivInterval c B) = c * midpoint B / (B.fst * B.snd) := by
  rw [scalarDivInterval_def, midpoint_smul, midpoint_invInterval_of_notMem_zero h0, mul_div_assoc]

/-- Sign-uniform semi-width formula for `scalarDivInterval c B` when `(0 : ℝ) ∉ B`. -/
theorem radius_scalarDivInterval_of_notMem_zero (c : ℝ) {B : NonemptyInterval ℝ}
    (h0 : (0 : ℝ) ∉ B) :
    radius (scalarDivInterval c B) = |c| * radius B / (B.fst * B.snd) := by
  rw [scalarDivInterval_def, radius_smul, radius_invInterval_of_notMem_zero h0, mul_div_assoc]

/-! ### Nonempty compact interval intersection and `Interval` bridge -/

/-- The intersection `[max A.fst B.fst, min A.snd B.snd]` of two compact real intervals `A` and `B`
whose set-theoretic intersection is nonempty. -/
@[expose]
def inter (A B : NonemptyInterval ℝ) (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    NonemptyInterval ℝ :=
  ⟨(max A.fst B.fst, min A.snd B.snd),
    let ⟨_, hxA, hxB⟩ := h
    (max_le hxA.1 hxB.1).trans (le_min hxA.2 hxB.2)⟩

/-- Definitional expansion of `PaperLib.NonemptyInterval.inter`. -/
theorem inter_def (A B : NonemptyInterval ℝ) (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    inter A B h =
      ⟨(max A.fst B.fst, min A.snd B.snd),
        let ⟨_, hxA, hxB⟩ := h
        (max_le hxA.1 hxB.1).trans (le_min hxA.2 hxB.2)⟩ := rfl

@[simp, grind =]
theorem fst_inter (A B : NonemptyInterval ℝ) (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    (inter A B h).fst = max A.fst B.fst := rfl

@[simp, grind =]
theorem snd_inter (A B : NonemptyInterval ℝ) (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    (inter A B h).snd = min A.snd B.snd := rfl

/-- Coercing `inter A B h` to `Set ℝ` yields the set-theoretic intersection `(A : Set ℝ) ∩ B`. -/
@[simp, norm_cast]
theorem coe_inter (A B : NonemptyInterval ℝ) (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    ((inter A B h : NonemptyInterval ℝ) : Set ℝ) = (A : Set ℝ) ∩ (B : Set ℝ) :=
  Set.Icc_inter_Icc.symm

@[grind =]
theorem mem_inter_iff {A B : NonemptyInterval ℝ} {h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty}
    {x : ℝ} : x ∈ inter A B h ↔ x ∈ A ∧ x ∈ B := by
  rw [← SetLike.mem_coe, coe_inter, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe]

/-- The interval intersection `inter A B h` is contained in `A`. -/
theorem inter_le_left (A B : NonemptyInterval ℝ) (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    inter A B h ≤ A :=
  ⟨le_max_left _ _, min_le_left _ _⟩

/-- The interval intersection `inter A B h` is contained in `B`. -/
theorem inter_le_right (A B : NonemptyInterval ℝ) (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    inter A B h ≤ B :=
  ⟨le_max_right _ _, min_le_right _ _⟩

/-- Greatest-lower-bound property of `inter A B h` with respect to interval inclusion. -/
theorem le_inter {A B C : NonemptyInterval ℝ} {h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty}
    (hCA : C ≤ A) (hCB : C ≤ B) : C ≤ inter A B h :=
  ⟨max_le hCA.1 hCB.1, le_min hCA.2 hCB.2⟩

/-- Intersecting `A` with `B` does not increase the semi-width of `A`. -/
theorem radius_inter_le_left (A B : NonemptyInterval ℝ)
    (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    radius (inter A B h) ≤ radius A :=
  radius_mono (inter_le_left A B h)

/-- Intersecting `A` with `B` does not increase the semi-width of `B`. -/
theorem radius_inter_le_right (A B : NonemptyInterval ℝ)
    (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    radius (inter A B h) ≤ radius B :=
  radius_mono (inter_le_right A B h)

/-- Compatibility of `PaperLib.NonemptyInterval.inter` with binary meet `⊓` in the extended
interval lattice `Interval ℝ`. -/
theorem coe_inter_interval (A B : NonemptyInterval ℝ)
    (h : ((A : Set ℝ) ∩ (B : Set ℝ)).Nonempty) :
    (↑(inter A B h) : Interval ℝ) = (A : Interval ℝ) ⊓ (B : Interval ℝ) := by
  classical
  apply SetLike.coe_injective
  rw [Interval.coe_coe, coe_inter, Interval.coe_inf, Interval.coe_coe, Interval.coe_coe]

/-! ### Interval extensions, united range, monotone endpoint extensions, and sharpness -/

/-- `F : NonemptyInterval ℝ → NonemptyInterval ℝ` is an interval extension of `f : ℝ → ℝ` on a
compact interval `X₀` if `F (pure x) = pure (f x)` for all `x ∈ X₀` and `f x ∈ F X` for every
subinterval `X ≤ X₀` and every `x ∈ X`. -/
@[expose]
def IsIntervalExtensionOn (f : ℝ → ℝ) (F : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X₀ : NonemptyInterval ℝ) : Prop :=
  (∀ x ∈ X₀, F (pure x) = pure (f x)) ∧
    ∀ X : NonemptyInterval ℝ, X ≤ X₀ → ∀ x ∈ X, f x ∈ F X

/-- `F : NonemptyInterval ℝ → NonemptyInterval ℝ` is a global interval extension of `f : ℝ → ℝ` if
`F (pure x) = pure (f x)` for all `x : ℝ` and `f x ∈ F X` for every compact interval `X` and every
`x ∈ X`. -/
@[expose]
def IsIntervalExtension (f : ℝ → ℝ) (F : NonemptyInterval ℝ → NonemptyInterval ℝ) : Prop :=
  (∀ x : ℝ, F (pure x) = pure (f x)) ∧ ∀ X : NonemptyInterval ℝ, ∀ x ∈ X, f x ∈ F X

/-- Definitional expansion of `PaperLib.NonemptyInterval.IsIntervalExtensionOn`. -/
theorem isIntervalExtensionOn_def (f : ℝ → ℝ) (F : NonemptyInterval ℝ → NonemptyInterval ℝ)
    (X₀ : NonemptyInterval ℝ) :
    IsIntervalExtensionOn f F X₀ ↔
      (∀ x ∈ X₀, F (pure x) = pure (f x)) ∧
        ∀ X : NonemptyInterval ℝ, X ≤ X₀ → ∀ x ∈ X, f x ∈ F X := Iff.rfl

@[grind =]
theorem isIntervalExtensionOn_iff {f : ℝ → ℝ} {F : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {X₀ : NonemptyInterval ℝ} :
    IsIntervalExtensionOn f F X₀ ↔
      (∀ x ∈ X₀, F (pure x) = pure (f x)) ∧
        ∀ X : NonemptyInterval ℝ, X ≤ X₀ → ∀ x ∈ X, f x ∈ F X := Iff.rfl

/-- Definitional expansion of `PaperLib.NonemptyInterval.IsIntervalExtension`. -/
theorem isIntervalExtension_def (f : ℝ → ℝ) (F : NonemptyInterval ℝ → NonemptyInterval ℝ) :
    IsIntervalExtension f F ↔
      (∀ x : ℝ, F (pure x) = pure (f x)) ∧ ∀ X : NonemptyInterval ℝ, ∀ x ∈ X, f x ∈ F X :=
  Iff.rfl

@[grind =]
theorem isIntervalExtension_iff {f : ℝ → ℝ} {F : NonemptyInterval ℝ → NonemptyInterval ℝ} :
    IsIntervalExtension f F ↔
      (∀ x : ℝ, F (pure x) = pure (f x)) ∧ ∀ X : NonemptyInterval ℝ, ∀ x ∈ X, f x ∈ F X :=
  Iff.rfl

/-- Restriction law of an interval extension on `X₀`: `F (pure x) = pure (f x)` for `x ∈ X₀`. -/
theorem IsIntervalExtensionOn.map_pure {f : ℝ → ℝ} {F : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {X₀ : NonemptyInterval ℝ} (hF : IsIntervalExtensionOn f F X₀) {x : ℝ} (hx : x ∈ X₀) :
    F (pure x) = pure (f x) :=
  hF.1 x hx

/-- Inclusion law of an interval extension on `X₀`: `f x ∈ F X` for `X ≤ X₀` and `x ∈ X`. -/
theorem IsIntervalExtensionOn.mem_map {f : ℝ → ℝ} {F : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {X₀ : NonemptyInterval ℝ} (hF : IsIntervalExtensionOn f F X₀) {X : NonemptyInterval ℝ}
    (hX : X ≤ X₀) {x : ℝ} (hx : x ∈ X) : f x ∈ F X :=
  hF.2 X hX x hx

/-- Image-inclusion form of `IsIntervalExtensionOn`: `f '' X ⊆ F X` for `X ≤ X₀`. -/
theorem IsIntervalExtensionOn.image_subset {f : ℝ → ℝ}
    {F : NonemptyInterval ℝ → NonemptyInterval ℝ} {X₀ : NonemptyInterval ℝ}
    (hF : IsIntervalExtensionOn f F X₀) {X : NonemptyInterval ℝ} (hX : X ≤ X₀) :
    f '' (X : Set ℝ) ⊆ (F X : Set ℝ) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hF.mem_map hX hx

/-- Restriction law of a global interval extension: `F (pure x) = pure (f x)`. -/
theorem IsIntervalExtension.map_pure {f : ℝ → ℝ} {F : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hF : IsIntervalExtension f F) (x : ℝ) : F (pure x) = pure (f x) :=
  hF.1 x

/-- Inclusion law of a global interval extension: `f x ∈ F X` for `x ∈ X`. -/
theorem IsIntervalExtension.mem_map {f : ℝ → ℝ} {F : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hF : IsIntervalExtension f F) {X : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ X) :
    f x ∈ F X :=
  hF.2 X x hx

/-- Image-inclusion form of `IsIntervalExtension`: `f '' X ⊆ F X` for every `X`. -/
theorem IsIntervalExtension.image_subset {f : ℝ → ℝ}
    {F : NonemptyInterval ℝ → NonemptyInterval ℝ} (hF : IsIntervalExtension f F)
    (X : NonemptyInterval ℝ) : f '' (X : Set ℝ) ⊆ (F X : Set ℝ) := by
  rintro _ ⟨x, hx, rfl⟩
  exact hF.mem_map hx

/-- Every global interval extension of `f` restricts to an interval extension on any `X₀`. -/
theorem IsIntervalExtension.isIntervalExtensionOn {f : ℝ → ℝ}
    {F : NonemptyInterval ℝ → NonemptyInterval ℝ} (hF : IsIntervalExtension f F)
    (X₀ : NonemptyInterval ℝ) : IsIntervalExtensionOn f F X₀ :=
  ⟨fun x _ ↦ hF.1 x, fun X _ x hx ↦ hF.2 X x hx⟩

/-- Restriction of `IsIntervalExtensionOn` to a smaller ambient compact interval `Y₀ ≤ X₀`. -/
theorem IsIntervalExtensionOn.mono {f : ℝ → ℝ} {F : NonemptyInterval ℝ → NonemptyInterval ℝ}
    {X₀ Y₀ : NonemptyInterval ℝ} (hF : IsIntervalExtensionOn f F X₀) (hYX : Y₀ ≤ X₀) :
    IsIntervalExtensionOn f F Y₀ :=
  ⟨fun x hx ↦ hF.1 x (coe_subset_coe.mpr hYX hx),
    fun X hXY x hx ↦ hF.2 X (hXY.trans hYX) x hx⟩

/-- Global interval extension holds if and only if local interval extension holds on every compact
interval `X₀`. -/
theorem isIntervalExtension_iff_forall_isIntervalExtensionOn {f : ℝ → ℝ}
    {F : NonemptyInterval ℝ → NonemptyInterval ℝ} :
    IsIntervalExtension f F ↔ ∀ X₀ : NonemptyInterval ℝ, IsIntervalExtensionOn f F X₀ :=
  ⟨fun hF X₀ ↦ hF.isIntervalExtensionOn X₀,
    fun h ↦ ⟨fun x ↦ (h (pure x)).1 x (mem_pure_self x), fun X x hx ↦ (h X).2 X le_rfl x hx⟩⟩

/-- The endpoint map `X ↦ unordered (g X.fst) (g X.snd)` associated with a real function `g`. -/
@[expose]
def endpointExtension (g : ℝ → ℝ) (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  unordered (g X.fst) (g X.snd)

/-- Definitional expansion of `PaperLib.NonemptyInterval.endpointExtension`. -/
theorem endpointExtension_def (g : ℝ → ℝ) (X : NonemptyInterval ℝ) :
    endpointExtension g X = unordered (g X.fst) (g X.snd) := rfl

@[simp, grind =]
theorem fst_endpointExtension (g : ℝ → ℝ) (X : NonemptyInterval ℝ) :
    (endpointExtension g X).fst = min (g X.fst) (g X.snd) := rfl

@[simp, grind =]
theorem snd_endpointExtension (g : ℝ → ℝ) (X : NonemptyInterval ℝ) :
    (endpointExtension g X).snd = max (g X.fst) (g X.snd) := rfl

@[simp, grind =]
theorem endpointExtension_pure (g : ℝ → ℝ) (x : ℝ) :
    endpointExtension g (pure x) = pure (g x) := by
  rw [endpointExtension_def, pure_fst, pure_snd, unordered_self]

/-- If `g` is monotone nondecreasing on `X₀`, then `endpointExtension g` is an interval extension
of `g` on `X₀`. -/
theorem isIntervalExtensionOn_endpointExtension_of_monotoneOn {g : ℝ → ℝ}
    {X₀ : NonemptyInterval ℝ} (hg : MonotoneOn g X₀) :
    IsIntervalExtensionOn g (endpointExtension g) X₀ := by
  refine ⟨fun x _ ↦ endpointExtension_pure g x, fun X hX x hx ↦ ?_⟩
  have hsub : (X : Set ℝ) ⊆ X₀ := coe_subset_coe.mpr hX
  have hle1 : g X.fst ≤ g x := hg (hsub (fst_mem_self X)) (hsub hx) hx.1
  have hle2 : g x ≤ g X.snd := hg (hsub hx) (hsub (snd_mem_self X)) hx.2
  rw [endpointExtension_def, unordered_of_le (hle1.trans hle2)]
  exact ⟨hle1, hle2⟩

/-- If `g` is monotone nonincreasing on `X₀`, then `endpointExtension g` is an interval extension
of `g` on `X₀`. -/
theorem isIntervalExtensionOn_endpointExtension_of_antitoneOn {g : ℝ → ℝ}
    {X₀ : NonemptyInterval ℝ} (hg : AntitoneOn g X₀) :
    IsIntervalExtensionOn g (endpointExtension g) X₀ := by
  refine ⟨fun x _ ↦ endpointExtension_pure g x, fun X hX x hx ↦ ?_⟩
  have hsub : (X : Set ℝ) ⊆ X₀ := coe_subset_coe.mpr hX
  have hle1 : g X.snd ≤ g x := hg (hsub hx) (hsub (snd_mem_self X)) hx.2
  have hle2 : g x ≤ g X.fst := hg (hsub (fst_mem_self X)) (hsub hx) hx.1
  rw [endpointExtension_def, unordered_of_ge (hle1.trans hle2)]
  exact ⟨hle1, hle2⟩

/-- If `g : ℝ → ℝ` is globally monotone nondecreasing, then `endpointExtension g` is a global
interval extension of `g`. -/
theorem isIntervalExtension_endpointExtension_of_monotone {g : ℝ → ℝ} (hg : Monotone g) :
    IsIntervalExtension g (endpointExtension g) :=
  isIntervalExtension_iff_forall_isIntervalExtensionOn.mpr fun X₀ ↦
    isIntervalExtensionOn_endpointExtension_of_monotoneOn (hg.monotoneOn X₀)

/-- If `g : ℝ → ℝ` is globally monotone nonincreasing, then `endpointExtension g` is a global
interval extension of `g`. -/
theorem isIntervalExtension_endpointExtension_of_antitone {g : ℝ → ℝ} (hg : Antitone g) :
    IsIntervalExtension g (endpointExtension g) :=
  isIntervalExtension_iff_forall_isIntervalExtensionOn.mpr fun X₀ ↦
    isIntervalExtensionOn_endpointExtension_of_antitoneOn (hg.antitoneOn X₀)

/-- If `g` is continuous and monotone nondecreasing on `X`, then `endpointExtension g X` equals the
exact range `g '' X`. -/
theorem coe_endpointExtension_eq_image_of_monotoneOn {g : ℝ → ℝ} {X : NonemptyInterval ℝ}
    (hcont : ContinuousOn g X) (hmono : MonotoneOn g X) :
    ((endpointExtension g X : NonemptyInterval ℝ) : Set ℝ) = g '' (X : Set ℝ) := by
  apply Subset.antisymm
  · have hfg : g X.fst ≤ g X.snd := hmono (fst_mem_self X) (snd_mem_self X) X.fst_le_snd
    rw [endpointExtension_def, unordered_of_le hfg, coe_def]
    exact (isPreconnected_Icc.image g hcont).Icc_subset
      ⟨X.fst, fst_mem_self X, rfl⟩ ⟨X.snd, snd_mem_self X, rfl⟩
  · exact (isIntervalExtensionOn_endpointExtension_of_monotoneOn hmono).image_subset le_rfl

/-- If `g` is continuous and monotone nonincreasing on `X`, then `endpointExtension g X` equals the
exact range `g '' X`. -/
theorem coe_endpointExtension_eq_image_of_antitoneOn {g : ℝ → ℝ} {X : NonemptyInterval ℝ}
    (hcont : ContinuousOn g X) (hanti : AntitoneOn g X) :
    ((endpointExtension g X : NonemptyInterval ℝ) : Set ℝ) = g '' (X : Set ℝ) := by
  apply Subset.antisymm
  · have hfg : g X.snd ≤ g X.fst := hanti (fst_mem_self X) (snd_mem_self X) X.fst_le_snd
    rw [endpointExtension_def, unordered_of_ge hfg, coe_def]
    exact (isPreconnected_Icc.image g hcont).Icc_subset
      ⟨X.snd, snd_mem_self X, rfl⟩ ⟨X.fst, fst_mem_self X, rfl⟩
  · exact (isIntervalExtensionOn_endpointExtension_of_antitoneOn hanti).image_subset le_rfl

/-- For a continuous function `f` on a compact interval `X`, the infimum of `f '' X` is at most
its supremum. -/
theorem sInf_image_le_sSup_image {f : ℝ → ℝ} {X : NonemptyInterval ℝ} (hf : ContinuousOn f X) :
    sInf (f '' (X : Set ℝ)) ≤ sSup (f '' (X : Set ℝ)) :=
  have hcomp : IsCompact (f '' (X : Set ℝ)) := isCompact_Icc.image_of_continuousOn hf
  csInf_le_csSup (X.coe_nonempty.image f) hcomp.bddBelow hcomp.bddAbove

private lemma Icc_sInf_sSup_eq_image {f : ℝ → ℝ} {X : NonemptyInterval ℝ}
    (hf : ContinuousOn f X) :
    Icc (sInf (f '' (X : Set ℝ))) (sSup (f '' (X : Set ℝ))) = f '' (X : Set ℝ) := by
  set K := f '' (X : Set ℝ)
  have hne : K.Nonempty := X.coe_nonempty.image f
  have hcomp : IsCompact K := isCompact_Icc.image_of_continuousOn hf
  have hconn : IsPreconnected K := isPreconnected_Icc.image f hf
  have hInf : sInf K ∈ K := hcomp.isClosed.csInf_mem hne hcomp.bddBelow
  have hSup : sSup K ∈ K := hcomp.isClosed.csSup_mem hne hcomp.bddAbove
  refine Subset.antisymm (hconn.Icc_subset hInf hSup) fun y hy ↦ ?_
  exact ⟨csInf_le hcomp.bddBelow hy, le_csSup hcomp.bddAbove hy⟩

/-- The united range extension of a function `f` continuous on `X₀`: sends every subinterval
`X ≤ X₀` to the exact compact range `[sInf (f '' X), sSup (f '' X)]`, and sends intervals not
contained in `X₀` to `pure (f (midpoint X))`. -/
@[expose]
noncomputable def unitedExtensionOn (f : ℝ → ℝ) (X₀ : NonemptyInterval ℝ) (hf : ContinuousOn f X₀)
    (X : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  if hX : X ≤ X₀ then
    ⟨(sInf (f '' (X : Set ℝ)), sSup (f '' (X : Set ℝ))),
      sInf_image_le_sSup_image (hf.mono (coe_subset_coe.mpr hX))⟩
  else
    pure (f (midpoint X))

/-- Definitional expansion of `PaperLib.NonemptyInterval.unitedExtensionOn`. -/
theorem unitedExtensionOn_def (f : ℝ → ℝ) (X₀ : NonemptyInterval ℝ) (hf : ContinuousOn f X₀)
    (X : NonemptyInterval ℝ) :
    unitedExtensionOn f X₀ hf X =
      if hX : X ≤ X₀ then
        (⟨(sInf (f '' (X : Set ℝ)), sSup (f '' (X : Set ℝ))),
          sInf_image_le_sSup_image (hf.mono (coe_subset_coe.mpr hX))⟩ : NonemptyInterval ℝ)
      else
        (_root_.NonemptyInterval.pure (f (midpoint X)) : NonemptyInterval ℝ) := rfl

/-- Evaluation of `unitedExtensionOn` on a subinterval `X ≤ X₀`. -/
theorem unitedExtensionOn_of_le {f : ℝ → ℝ} {X₀ : NonemptyInterval ℝ} (hf : ContinuousOn f X₀)
    {X : NonemptyInterval ℝ} (hX : X ≤ X₀) :
    unitedExtensionOn f X₀ hf X =
      ⟨(sInf (f '' (X : Set ℝ)), sSup (f '' (X : Set ℝ))),
        sInf_image_le_sSup_image (hf.mono (coe_subset_coe.mpr hX))⟩ :=
  dite_eq_left_of_eq_true (eq_true hX)

/-- Fallback evaluation of `unitedExtensionOn` when `¬ X ≤ X₀`. -/
theorem unitedExtensionOn_of_not_le {f : ℝ → ℝ} {X₀ : NonemptyInterval ℝ} (hf : ContinuousOn f X₀)
    {X : NonemptyInterval ℝ} (hX : ¬ X ≤ X₀) :
    unitedExtensionOn f X₀ hf X = pure (f (midpoint X)) :=
  dite_eq_right_of_eq_false (eq_false hX)

/-- Lower endpoint of `unitedExtensionOn f X₀ hf X` for `X ≤ X₀`. -/
theorem fst_unitedExtensionOn {f : ℝ → ℝ} {X₀ : NonemptyInterval ℝ} (hf : ContinuousOn f X₀)
    {X : NonemptyInterval ℝ} (hX : X ≤ X₀) :
    (unitedExtensionOn f X₀ hf X).fst = sInf (f '' (X : Set ℝ)) := by
  rw [unitedExtensionOn_of_le hf hX]

/-- Upper endpoint of `unitedExtensionOn f X₀ hf X` for `X ≤ X₀`. -/
theorem snd_unitedExtensionOn {f : ℝ → ℝ} {X₀ : NonemptyInterval ℝ} (hf : ContinuousOn f X₀)
    {X : NonemptyInterval ℝ} (hX : X ≤ X₀) :
    (unitedExtensionOn f X₀ hf X).snd = sSup (f '' (X : Set ℝ)) := by
  rw [unitedExtensionOn_of_le hf hX]

/-- On every subinterval `X ≤ X₀`, `unitedExtensionOn f X₀ hf X` has underlying set equal to the
exact image `f '' X`. -/
theorem coe_unitedExtensionOn {f : ℝ → ℝ} {X₀ : NonemptyInterval ℝ} {hf : ContinuousOn f X₀}
    {X : NonemptyInterval ℝ} (hX : X ≤ X₀) :
    ((unitedExtensionOn f X₀ hf X : NonemptyInterval ℝ) : Set ℝ) = f '' (X : Set ℝ) := by
  rw [unitedExtensionOn_of_le hf hX, coe_def]
  exact Icc_sInf_sSup_eq_image (hf.mono (coe_subset_coe.mpr hX))

/-- The united range map `unitedExtensionOn f X₀ hf` is an interval extension of `f` on `X₀`. -/
theorem isIntervalExtensionOn_unitedExtensionOn {f : ℝ → ℝ} {X₀ : NonemptyInterval ℝ}
    (hf : ContinuousOn f X₀) :
    IsIntervalExtensionOn f (unitedExtensionOn f X₀ hf) X₀ := by
  refine ⟨fun x hx ↦ ?_, fun X hX x hx ↦ ?_⟩
  · have hpx : pure x ≤ X₀ := by
      rw [← coe_subset_coe, coe_pure, singleton_subset_iff]
      exact hx
    apply SetLike.coe_injective
    rw [coe_unitedExtensionOn hpx, coe_pure, coe_pure, image_singleton]
  · rw [← SetLike.mem_coe, coe_unitedExtensionOn hX]
    exact ⟨x, hx, rfl⟩

/-- Inclusion minimality of `unitedExtensionOn`: for every interval extension `F` of `f` on `X₀`
and every subinterval `X ≤ X₀`, `unitedExtensionOn f X₀ hf X ≤ F X`. -/
theorem unitedExtensionOn_le_of_isIntervalExtensionOn {f : ℝ → ℝ} {X₀ : NonemptyInterval ℝ}
    (hf : ContinuousOn f X₀) {F : NonemptyInterval ℝ → NonemptyInterval ℝ}
    (hF : IsIntervalExtensionOn f F X₀) {X : NonemptyInterval ℝ} (hX : X ≤ X₀) :
    unitedExtensionOn f X₀ hf X ≤ F X := by
  rw [← coe_subset_coe, coe_unitedExtensionOn hX]
  exact hF.image_subset hX

/-- The global united range extension `[sInf (f '' X), sSup (f '' X)]` of a globally continuous
function `f : ℝ → ℝ`. -/
@[expose]
noncomputable def unitedExtension (f : ℝ → ℝ) (hf : Continuous f) (X : NonemptyInterval ℝ) :
    NonemptyInterval ℝ :=
  ⟨(sInf (f '' (X : Set ℝ)), sSup (f '' (X : Set ℝ))),
    sInf_image_le_sSup_image hf.continuousOn⟩

/-- Definitional expansion of `PaperLib.NonemptyInterval.unitedExtension`. -/
theorem unitedExtension_def (f : ℝ → ℝ) (hf : Continuous f) (X : NonemptyInterval ℝ) :
    unitedExtension f hf X =
      ⟨(sInf (f '' (X : Set ℝ)), sSup (f '' (X : Set ℝ))),
        sInf_image_le_sSup_image hf.continuousOn⟩ := rfl

@[simp, grind =]
theorem fst_unitedExtension (f : ℝ → ℝ) (hf : Continuous f) (X : NonemptyInterval ℝ) :
    (unitedExtension f hf X).fst = sInf (f '' (X : Set ℝ)) := rfl

@[simp, grind =]
theorem snd_unitedExtension (f : ℝ → ℝ) (hf : Continuous f) (X : NonemptyInterval ℝ) :
    (unitedExtension f hf X).snd = sSup (f '' (X : Set ℝ)) := rfl

/-- Coercing `unitedExtension f hf X` to `Set ℝ` yields the exact image `f '' X`. -/
@[simp, norm_cast]
theorem coe_unitedExtension (f : ℝ → ℝ) (hf : Continuous f) (X : NonemptyInterval ℝ) :
    ((unitedExtension f hf X : NonemptyInterval ℝ) : Set ℝ) = f '' (X : Set ℝ) :=
  Icc_sInf_sSup_eq_image hf.continuousOn

@[grind =]
theorem mem_unitedExtension_iff {f : ℝ → ℝ} {hf : Continuous f} {X : NonemptyInterval ℝ} {y : ℝ} :
    y ∈ unitedExtension f hf X ↔ ∃ x ∈ X, f x = y := by
  rw [← SetLike.mem_coe, coe_unitedExtension, mem_image]
  rfl

@[simp, grind =]
theorem unitedExtension_pure (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    unitedExtension f hf (pure x) = pure (f x) := by
  apply SetLike.coe_injective
  rw [coe_unitedExtension, coe_pure, coe_pure, image_singleton]

/-- For globally continuous `f`, `unitedExtensionOn` agrees with `unitedExtension` on every
subinterval `X ≤ X₀`. -/
theorem unitedExtensionOn_eq_unitedExtension {f : ℝ → ℝ} (hf : Continuous f)
    {X₀ X : NonemptyInterval ℝ} (hX : X ≤ X₀) :
    unitedExtensionOn f X₀ hf.continuousOn X = unitedExtension f hf X := by
  apply SetLike.coe_injective
  rw [coe_unitedExtensionOn hX, coe_unitedExtension]

/-- The global united range map `unitedExtension f hf` is a global interval extension of `f`. -/
theorem isIntervalExtension_unitedExtension {f : ℝ → ℝ} (hf : Continuous f) :
    IsIntervalExtension f (unitedExtension f hf) :=
  ⟨unitedExtension_pure f hf, fun _ x hx ↦ mem_unitedExtension_iff.mpr ⟨x, hx, rfl⟩⟩

/-- Inclusion minimality of `unitedExtension`: for every global interval extension `F` of `f` and
every compact interval `X`, `unitedExtension f hf X ≤ F X`. -/
theorem unitedExtension_le_of_isIntervalExtension {f : ℝ → ℝ} (hf : Continuous f)
    {F : NonemptyInterval ℝ → NonemptyInterval ℝ} (hF : IsIntervalExtension f F)
    (X : NonemptyInterval ℝ) : unitedExtension f hf X ≤ F X := by
  rw [← coe_subset_coe, coe_unitedExtension]
  exact hF.image_subset X

/-- Sharpness obstruction for derivative endpoint evaluation: there exist a compact interval
`X₀ = [0, 1]` and a differentiable, strictly monotone function
`f x = (x - 1 / 3) ^ 3 + (1 / 10) * (x - 1 / 3)` with opposite endpoint signs `f 0 * f 1 < 0` and
strictly positive derivative `deriv f x > 0` for all `x ∈ X₀`, such that
`deriv f (1 / 3) ∉ endpointExtension (deriv f) X₀` and `endpointExtension (deriv f)` fails to be
an interval extension of `deriv f` on `X₀`. -/
theorem exists_strictMono_deriv_pos_not_isIntervalExtensionOn_endpointExtension :
    ∃ (X₀ : NonemptyInterval ℝ) (f : ℝ → ℝ),
      Differentiable ℝ f ∧
      StrictMonoOn f X₀ ∧
      f X₀.fst * f X₀.snd < 0 ∧
      (∀ x ∈ X₀, 0 < deriv f x) ∧
      (∃ x ∈ X₀, deriv f x ∉ endpointExtension (deriv f) X₀) ∧
      ¬ IsIntervalExtensionOn (deriv f) (endpointExtension (deriv f)) X₀ := by
  let X₀ : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
  let f : ℝ → ℝ := fun x ↦ (x - 1 / 3) ^ 3 + (1 / 10 : ℝ) * (x - 1 / 3)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (3 * (x - 1 / 3) ^ 2 + 1 / 10) x := by
    intro x
    have hsub : HasDerivAt (fun t : ℝ ↦ t - 1 / 3) 1 x :=
      (hasDerivAt_id x).sub_const (1 / 3)
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - 1 / 3) ^ 3) (3 * (x - 1 / 3) ^ (3 - 1) * 1) x :=
      HasDerivAt.pow hsub 3
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 / 10 : ℝ) * (t - 1 / 3)) ((1 / 10 : ℝ) * 1) x :=
      hsub.const_mul (1 / 10)
    convert hpow.add hlin using 1
    ring
  have hderiv_eq : ∀ x : ℝ, deriv f x = 3 * (x - 1 / 3) ^ 2 + 1 / 10 :=
    fun x ↦ (hf_deriv x).deriv
  have hdiff : Differentiable ℝ f := fun x ↦ (hf_deriv x).differentiableAt
  have hmono : StrictMonoOn f X₀ := by
    intro a _ b _ hab
    dsimp only [f]
    set u := a - 1 / 3
    set v := b - 1 / 3
    have huv : 0 < v - u := by linarith
    have hpos : 0 < (v + u / 2) ^ 2 + 3 / 4 * u ^ 2 + 1 / 10 := by positivity
    have hprod : 0 < (v - u) * ((v + u / 2) ^ 2 + 3 / 4 * u ^ 2 + 1 / 10) :=
      mul_pos huv hpos
    linarith [show (v ^ 3 + 1 / 10 * v) - (u ^ 3 + 1 / 10 * u) =
      (v - u) * ((v + u / 2) ^ 2 + 3 / 4 * u ^ 2 + 1 / 10) by ring]
  have hsign : f X₀.fst * f X₀.snd < 0 := by
    change f 0 * f 1 < 0
    dsimp only [f]
    norm_num
  have hpos_deriv : ∀ x ∈ X₀, 0 < deriv f x := by
    intro x _
    rw [hderiv_eq x]
    positivity
  have hx_mem : (1 / 3 : ℝ) ∈ X₀ := by
    change (0 : ℝ) ≤ 1 / 3 ∧ (1 / 3 : ℝ) ≤ 1
    norm_num
  have hnot_mem : deriv f (1 / 3) ∉ endpointExtension (deriv f) X₀ := by
    rw [endpointExtension_def, mem_unordered]
    change ¬ (min (deriv f 0) (deriv f 1) ≤ deriv f (1 / 3) ∧
      deriv f (1 / 3) ≤ max (deriv f 0) (deriv f 1))
    rw [hderiv_eq 0, hderiv_eq 1, hderiv_eq (1 / 3)]
    norm_num
  refine ⟨X₀, f, hdiff, hmono, hsign, hpos_deriv, ⟨1 / 3, hx_mem, hnot_mem⟩, ?_⟩
  intro hExt
  exact hnot_mem (hExt.2 X₀ le_rfl (1 / 3) hx_mem)

end PaperLib.NonemptyInterval
