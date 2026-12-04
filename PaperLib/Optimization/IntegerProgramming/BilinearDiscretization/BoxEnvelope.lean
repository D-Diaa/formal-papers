module

public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion
public import Mathlib.Analysis.Convex.Basic

/-!
# Continuous Box McCormick Envelopes for Bilinear Products

Four-inequality McCormick convex and concave polyhedral envelopes of a bilinear product
`z = x * y` over an arbitrary closed axis-aligned rectangle `[αx, βx] × [αy, βy] ⊆ ℝ²`:

`αy * x + αx * y - αx * αy ≤ z ≤ βy * x + αx * y - βy * αx`,
`βy * x + βx * y - βx * βy ≤ z ≤ αy * x + βx * y - αy * βx`.

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
and concrete non-vacuity and sharpness witnesses are verified internally as `private` theorems.

## Main definitions

- `PaperLib.Optimization.IsBoxMcCormick`: four-inequality McCormick convex and concave polyhedral
  envelope predicate for `z = x * y` over `[αx, βx] × [αy, βy]`.
- `PaperLib.Optimization.boxMcCormickSet`: unconstrained McCormick polyhedron in `ℝ × ℝ × ℝ`.
- `PaperLib.Optimization.boxMcCormickSetOn`: box-restricted McCormick polyhedron over
  `[αx, βx] × [αy, βy]`.

## Main results

- **Core predicate, symmetry, and binary-product specialization**:
  `PaperLib.Optimization.isBoxMcCormick_def`, `PaperLib.Optimization.isBoxMcCormick_iff`,
  `PaperLib.Optimization.IsBoxMcCormick.lower_left`,
  `PaperLib.Optimization.IsBoxMcCormick.lower_right`,
  `PaperLib.Optimization.IsBoxMcCormick.upper_left`,
  `PaperLib.Optimization.IsBoxMcCormick.upper_right`,
  `PaperLib.Optimization.isBoxMcCormick_iff_max_le_and_le_min`,
  `PaperLib.Optimization.IsBoxMcCormick.symm`,
  `PaperLib.Optimization.isBoxMcCormick_symm_iff`,
  `PaperLib.Optimization.isBoxMcCormick_zero_one_iff`,
  `PaperLib.Optimization.isBoxMcCormick_one_zero_iff`.
- **Envelope validity, bound monotonicity, projection, and containment**:
  `PaperLib.Optimization.isBoxMcCormick_mul_self`,
  `PaperLib.Optimization.IsBoxMcCormick.mono_bounds`,
  `PaperLib.Optimization.IsBoxMcCormick.mem_Icc_of_nonneg`,
  `PaperLib.Optimization.exists_isBoxMcCormick_iff`.
- **Boundary exactness on all four edges**:
  `PaperLib.Optimization.IsBoxMcCormick.eq_mul_of_eq_left`,
  `PaperLib.Optimization.IsBoxMcCormick.eq_mul_of_eq_right`,
  `PaperLib.Optimization.IsBoxMcCormick.eq_mul_of_eq_bottom`,
  `PaperLib.Optimization.IsBoxMcCormick.eq_mul_of_eq_top`,
  `PaperLib.Optimization.IsBoxMcCormick.eq_mul_of_boundary`,
  `PaperLib.Optimization.isBoxMcCormick_iff_eq_mul_of_boundary`,
  `PaperLib.Optimization.existsUnique_isBoxMcCormick_of_boundary`.
- **Sharp `(1/4) * (βx - αx) * (βy - αy)` approximation error bound**:
  `PaperLib.Optimization.IsBoxMcCormick.sub_mul_le_min`,
  `PaperLib.Optimization.IsBoxMcCormick.mul_sub_le_min`,
  `PaperLib.Optimization.IsBoxMcCormick.sub_mul_le_quarter`,
  `PaperLib.Optimization.IsBoxMcCormick.mul_sub_le_quarter`,
  `PaperLib.Optimization.IsBoxMcCormick.abs_sub_mul_le`,
  `PaperLib.Optimization.isBoxMcCormick_midpoint_gap`,
  `PaperLib.Optimization.isBoxMcCormick_midpoint_lower_gap`.
- **Polyhedral convexity and interior relaxation gaps**:
  `PaperLib.Optimization.boxMcCormickSet_def`,
  `PaperLib.Optimization.mem_boxMcCormickSet_iff`,
  `PaperLib.Optimization.convex_boxMcCormickSet`,
  `PaperLib.Optimization.boxMcCormickSetOn_def`,
  `PaperLib.Optimization.mem_boxMcCormickSetOn_iff`,
  `PaperLib.Optimization.boxMcCormickSetOn_subset_boxMcCormickSet`,
  `PaperLib.Optimization.convex_boxMcCormickSetOn`,
  `PaperLib.Optimization.exists_strict_interior_gap_of_lt`.

## References

- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175,
  doi:10.1007/bf01580665.
- F. A. Al-Khayyal and J. E. Falk, *Jointly Constrained Biconvex Programming*, Mathematics of
  Operations Research 8 (1983), 273–286, doi:10.1287/moor.8.2.273.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002, doi:10.1007/978-1-4757-3532-1.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
-/

public section

namespace PaperLib.Optimization

/-! ### Core predicate, projections, symmetry, and binary-product bridge -/

section CorePredicate

/-- Four-inequality McCormick convex and concave polyhedral envelope linearizing a bilinear
product `z = x * y` over the closed box `[αx, βx] × [αy, βy]`:
`αy * x + αx * y - αx * αy ≤ z`, `βy * x + βx * y - βx * βy ≤ z`,
`z ≤ βy * x + αx * y - βy * αx`, and `z ≤ αy * x + βx * y - αy * βx`. -/
def IsBoxMcCormick (αx βx αy βy x y z : ℝ) : Prop :=
  αy * x + αx * y - αx * αy ≤ z ∧
    βy * x + βx * y - βx * βy ≤ z ∧
    z ≤ βy * x + αx * y - βy * αx ∧
    z ≤ αy * x + βx * y - αy * βx

/-- Defining conjunction of `IsBoxMcCormick`. -/
lemma isBoxMcCormick_def (αx βx αy βy x y z : ℝ) :
    IsBoxMcCormick αx βx αy βy x y z =
      (αy * x + αx * y - αx * αy ≤ z ∧
        βy * x + βx * y - βx * βy ≤ z ∧
        z ≤ βy * x + αx * y - βy * αx ∧
        z ≤ αy * x + βx * y - αy * βx) := by
  rfl

/-- Characterization of `IsBoxMcCormick` as its four defining affine inequalities. -/
@[grind =]
lemma isBoxMcCormick_iff {αx βx αy βy x y z : ℝ} :
    IsBoxMcCormick αx βx αy βy x y z ↔
      αy * x + αx * y - αx * αy ≤ z ∧
        βy * x + βx * y - βx * βy ≤ z ∧
        z ≤ βy * x + αx * y - βy * αx ∧
        z ≤ αy * x + βx * y - αy * βx := by
  rfl

/-- Lower-left corner McCormick underestimator `αy * x + αx * y - αx * αy ≤ z`. -/
theorem IsBoxMcCormick.lower_left {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    αy * x + αx * y - αx * αy ≤ z :=
  h.1

/-- Lower-right corner McCormick underestimator `βy * x + βx * y - βx * βy ≤ z`. -/
theorem IsBoxMcCormick.lower_right {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    βy * x + βx * y - βx * βy ≤ z :=
  h.2.1

/-- Upper-left corner McCormick overestimator `z ≤ βy * x + αx * y - βy * αx`. -/
theorem IsBoxMcCormick.upper_left {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    z ≤ βy * x + αx * y - βy * αx :=
  h.2.2.1

/-- Upper-right corner McCormick overestimator `z ≤ αy * x + βx * y - αy * βx`. -/
theorem IsBoxMcCormick.upper_right {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    z ≤ αy * x + βx * y - αy * βx :=
  h.2.2.2

/-- Vertical-fiber interval characterization of `IsBoxMcCormick`: `z` lies between the maximum of
the two affine lower estimators and the minimum of the two affine upper estimators. -/
theorem isBoxMcCormick_iff_max_le_and_le_min {αx βx αy βy x y z : ℝ} :
    IsBoxMcCormick αx βx αy βy x y z ↔
      max (αy * x + αx * y - αx * αy) (βy * x + βx * y - βx * βy) ≤ z ∧
        z ≤ min (βy * x + αx * y - βy * αx) (αy * x + βx * y - αy * βx) := by
  simp only [isBoxMcCormick_iff, max_le_iff, le_min_iff, and_assoc]

/-- Factor-exchange symmetry of `IsBoxMcCormick`: swapping `(αx, βx, x)` with `(αy, βy, y)`
preserves the McCormick envelope. -/
theorem IsBoxMcCormick.symm {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    IsBoxMcCormick αy βy αx βx y x z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [h.lower_left]
  · linarith [h.lower_right]
  · linarith [h.upper_right]
  · linarith [h.upper_left]

/-- Equivalence under exchanging the two factors `(αx, βx, x)` and `(αy, βy, y)`. -/
theorem isBoxMcCormick_symm_iff {αx βx αy βy x y z : ℝ} :
    IsBoxMcCormick αx βx αy βy x y z ↔ IsBoxMcCormick αy βy αx βx y x z :=
  ⟨IsBoxMcCormick.symm, IsBoxMcCormick.symm⟩

/-- Specialization of `IsBoxMcCormick` to `[0, xU] × [0, 1]` coincides identically with the
four-inequality continuous-binary McCormick system `IsMcCormickBinaryProduct xU x z v`. -/
theorem isBoxMcCormick_zero_one_iff (xU x z v : ℝ) :
    IsBoxMcCormick 0 xU 0 1 x z v ↔ IsMcCormickBinaryProduct xU x z v := by
  rw [isBoxMcCormick_iff, isMcCormickBinaryProduct_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Symmetric specialization of `IsBoxMcCormick` to `[0, 1] × [0, yU]` coinciding with
`IsMcCormickBinaryProduct yU y z v`. -/
theorem isBoxMcCormick_one_zero_iff (yU y z v : ℝ) :
    IsBoxMcCormick 0 1 0 yU z y v ↔ IsMcCormickBinaryProduct yU y z v := by
  rw [isBoxMcCormick_symm_iff, isBoxMcCormick_zero_one_iff]

end CorePredicate

/-! ### Relaxation validity, bound monotonicity, projection, and containment -/

section ValidityAndBounds

/-- On the closed rectangle `[αx, βx] × [αy, βy]`, the true bilinear product `z = x * y`
satisfies `IsBoxMcCormick αx βx αy βy x y (x * y)`. -/
theorem isBoxMcCormick_mul_self {αx βx αy βy x y : ℝ}
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy) :
    IsBoxMcCormick αx βx αy βy x y (x * y) := by
  have hx1' : 0 ≤ x - αx := sub_nonneg.mpr hx1
  have hx2' : 0 ≤ βx - x := sub_nonneg.mpr hx2
  have hy1' : 0 ≤ y - αy := sub_nonneg.mpr hy1
  have hy2' : 0 ≤ βy - y := sub_nonneg.mpr hy2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_nonneg hx1' hy1']
  · linarith [mul_nonneg hx2' hy2']
  · linarith [mul_nonneg hx1' hy2']
  · linarith [mul_nonneg hx2' hy1']

/-- Bound monotonicity (box-widening relaxation): enlarging `[αx, βx] × [αy, βy]` to
`[αx', βx'] × [αy', βy']` preserves `IsBoxMcCormick` for every `(x, y)` in the inner box. -/
theorem IsBoxMcCormick.mono_bounds {αx αx' βx βx' αy αy' βy βy' x y z : ℝ}
    (hαx : αx' ≤ αx) (hβx : βx ≤ βx') (hαy : αy' ≤ αy) (hβy : βy ≤ βy')
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy)
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    IsBoxMcCormick αx' βx' αy' βy' x y z := by
  have hx_lo : 0 ≤ x - αx := sub_nonneg.mpr hx1
  have hx_hi : 0 ≤ βx - x := sub_nonneg.mpr hx2
  have hy_lo : 0 ≤ y - αy := sub_nonneg.mpr hy1
  have hy_hi : 0 ≤ βy - y := sub_nonneg.mpr hy2
  have hx_lo' : x - αx ≤ x - αx' := sub_le_sub_left hαx x
  have hx_hi' : βx - x ≤ βx' - x := sub_le_sub_right hβx x
  have hy_lo' : y - αy ≤ y - αy' := sub_le_sub_left hαy y
  have hy_hi' : βy - y ≤ βy' - y := sub_le_sub_right hβy y
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmul : (x - αx) * (y - αy) ≤ (x - αx') * (y - αy') :=
      mul_le_mul hx_lo' hy_lo' hy_lo (hx_lo.trans hx_lo')
    linarith [h.lower_left]
  · have hmul : (βx - x) * (βy - y) ≤ (βx' - x) * (βy' - y) :=
      mul_le_mul hx_hi' hy_hi' hy_hi (hx_hi.trans hx_hi')
    linarith [h.lower_right]
  · have hmul : (x - αx) * (βy - y) ≤ (x - αx') * (βy' - y) :=
      mul_le_mul hx_lo' hy_hi' hy_hi (hx_lo.trans hx_lo')
    linarith [h.upper_left]
  · have hmul : (βx - x) * (y - αy) ≤ (βx' - x) * (y - αy') :=
      mul_le_mul hx_hi' hy_lo' hy_lo (hx_hi.trans hx_hi')
    linarith [h.upper_right]

/-- Box product containment on nonnegative rectangles: when `0 ≤ αx`, `0 ≤ αy`, and
`(x, y) ∈ [αx, βx] × [αy, βy]`, any McCormick-feasible `z` lies in `[αx * αy, βx * βy]`. -/
theorem IsBoxMcCormick.mem_Icc_of_nonneg {αx βx αy βy x y z : ℝ}
    (hαx : 0 ≤ αx) (hαy : 0 ≤ αy)
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy)
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    αx * αy ≤ z ∧ z ≤ βx * βy := by
  have hβy : 0 ≤ βy := hαy.trans (hy1.trans hy2)
  have hlo1 : 0 ≤ αy * (x - αx) := mul_nonneg hαy (sub_nonneg.mpr hx1)
  have hlo2 : 0 ≤ αx * (y - αy) := mul_nonneg hαx (sub_nonneg.mpr hy1)
  have hhi1 : βy * (x - αx) ≤ βy * (βx - αx) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hx2 αx) hβy
  have hhi2 : αx * y ≤ αx * βy := mul_le_mul_of_nonneg_left hy2 hαx
  exact ⟨by linarith [h.lower_left], by linarith [h.upper_left]⟩

/-- Projection onto the `(x, y)`-plane: for a non-degenerate box (`αx < βx` and `αy < βy`),
there exists `z : ℝ` satisfying `IsBoxMcCormick αx βx αy βy x y z` if and only if
`(x, y) ∈ [αx, βx] × [αy, βy]`. -/
theorem exists_isBoxMcCormick_iff {αx βx αy βy x y : ℝ}
    (hx : αx < βx) (hy : αy < βy) :
    (∃ z : ℝ, IsBoxMcCormick αx βx αy βy x y z) ↔
      αx ≤ x ∧ x ≤ βx ∧ αy ≤ y ∧ y ≤ βy := by
  constructor
  · rintro ⟨z, hz⟩
    have hx_width : 0 < βx - αx := sub_pos.mpr hx
    have hy_width : 0 < βy - αy := sub_pos.mpr hy
    have h1 : 0 ≤ (βy - αy) * (x - αx) := by linarith [hz.lower_left, hz.upper_left]
    have h2 : 0 ≤ (βy - αy) * (βx - x) := by linarith [hz.lower_right, hz.upper_right]
    have h3 : 0 ≤ (βx - αx) * (y - αy) := by linarith [hz.lower_left, hz.upper_right]
    have h4 : 0 ≤ (βx - αx) * (βy - y) := by linarith [hz.lower_right, hz.upper_left]
    exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right h1 hy_width),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h2 hy_width),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h3 hx_width),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h4 hx_width)⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    exact ⟨x * y, isBoxMcCormick_mul_self hx1 hx2 hy1 hy2⟩

end ValidityAndBounds

/-! ### Exactness on all four boundary edges -/

section BoundaryExactness

/-- Left-edge exactness: when `x = αx`, `IsBoxMcCormick` forces `z = x * y`. -/
theorem IsBoxMcCormick.eq_mul_of_eq_left {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) (hx : x = αx) :
    z = x * y := by
  have hlo : αy * x + αx * y - αx * αy ≤ z := h.lower_left
  have hhi : z ≤ βy * x + αx * y - βy * αx := h.upper_left
  subst hx
  linarith

/-- Right-edge exactness: when `x = βx`, `IsBoxMcCormick` forces `z = x * y`. -/
theorem IsBoxMcCormick.eq_mul_of_eq_right {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) (hx : x = βx) :
    z = x * y := by
  have hlo : βy * x + βx * y - βx * βy ≤ z := h.lower_right
  have hhi : z ≤ αy * x + βx * y - αy * βx := h.upper_right
  subst hx
  linarith

/-- Bottom-edge exactness: when `y = αy`, `IsBoxMcCormick` forces `z = x * y`. -/
theorem IsBoxMcCormick.eq_mul_of_eq_bottom {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) (hy : y = αy) :
    z = x * y := by
  rw [h.symm.eq_mul_of_eq_left hy, mul_comm]

/-- Top-edge exactness: when `y = βy`, `IsBoxMcCormick` forces `z = x * y`. -/
theorem IsBoxMcCormick.eq_mul_of_eq_top {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) (hy : y = βy) :
    z = x * y := by
  rw [h.symm.eq_mul_of_eq_right hy, mul_comm]

/-- Four-edge boundary exactness: whenever `(x, y)` lies on any of the four boundary lines
`x = αx`, `x = βx`, `y = αy`, or `y = βy`, `IsBoxMcCormick` forces `z = x * y`. -/
theorem IsBoxMcCormick.eq_mul_of_boundary {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z)
    (hb : x = αx ∨ x = βx ∨ y = αy ∨ y = βy) :
    z = x * y := by
  rcases hb with hx | hx | hy | hy
  · exact h.eq_mul_of_eq_left hx
  · exact h.eq_mul_of_eq_right hx
  · exact h.eq_mul_of_eq_bottom hy
  · exact h.eq_mul_of_eq_top hy

/-- Equivalence with `z = x * y` along the boundary of `[αx, βx] × [αy, βy]`. -/
theorem isBoxMcCormick_iff_eq_mul_of_boundary {αx βx αy βy x y z : ℝ}
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy)
    (hb : x = αx ∨ x = βx ∨ y = αy ∨ y = βy) :
    IsBoxMcCormick αx βx αy βy x y z ↔ z = x * y :=
  ⟨fun h ↦ h.eq_mul_of_boundary hb, fun hz ↦ hz ▸ isBoxMcCormick_mul_self hx1 hx2 hy1 hy2⟩

/-- Unique realizability on the boundary of `[αx, βx] × [αy, βy]`: for every `(x, y)` on the
box boundary, `z = x * y` is the unique scalar satisfying `IsBoxMcCormick αx βx αy βy x y z`. -/
theorem existsUnique_isBoxMcCormick_of_boundary {αx βx αy βy x y : ℝ}
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy)
    (hb : x = αx ∨ x = βx ∨ y = αy ∨ y = βy) :
    ∃! z : ℝ, IsBoxMcCormick αx βx αy βy x y z :=
  ⟨x * y, isBoxMcCormick_mul_self hx1 hx2 hy1 hy2, fun _ hz ↦ hz.eq_mul_of_boundary hb⟩

end BoundaryExactness

/-! ### Sharp `(1 / 4) * (βx - αx) * (βy - αy)` approximation error bound -/

section ApproximationError

/-- Pointwise upper-envelope slack bound:
`z - x * y ≤ min ((βx - x) * (y - αy)) ((x - αx) * (βy - y))`. -/
theorem IsBoxMcCormick.sub_mul_le_min {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    z - x * y ≤ min ((βx - x) * (y - αy)) ((x - αx) * (βy - y)) :=
  le_min (by linarith [h.upper_right]) (by linarith [h.upper_left])

/-- Pointwise lower-envelope slack bound:
`x * y - z ≤ min ((x - αx) * (y - αy)) ((βx - x) * (βy - y))`. -/
theorem IsBoxMcCormick.mul_sub_le_min {αx βx αy βy x y z : ℝ}
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    x * y - z ≤ min ((x - αx) * (y - αy)) ((βx - x) * (βy - y)) :=
  le_min (by linarith [h.lower_left]) (by linarith [h.lower_right])

private lemma min_mul_le_quarter {u v p q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    min (v * p) (u * q) ≤ (u + v) * (p + q) / 4 := by
  set m := min (v * p) (u * q)
  have hm0 : 0 ≤ m := le_min (mul_nonneg hv hp) (mul_nonneg hu hq)
  have hmsq : m ^ 2 ≤ (u * v) * (p * q) := by
    calc m ^ 2 = m * m := sq m
      _ ≤ (v * p) * (u * q) :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) hm0 (mul_nonneg hv hp)
      _ = (u * v) * (p * q) := by ring
  have huv : 4 * (u * v) ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have hpq : 4 * (p * q) ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p - q)]
  have h4m : (4 * m) ^ 2 ≤ ((u + v) * (p + q)) ^ 2 := by
    calc (4 * m) ^ 2 = 16 * m ^ 2 := by ring
      _ ≤ 16 * ((u * v) * (p * q)) := by linarith
      _ = (4 * (u * v)) * (4 * (p * q)) := by ring
      _ ≤ (u + v) ^ 2 * (p + q) ^ 2 :=
        mul_le_mul huv hpq (by positivity) (sq_nonneg (u + v))
      _ = ((u + v) * (p + q)) ^ 2 := by ring
  have hle : 4 * m ≤ (u + v) * (p + q) :=
    le_of_sq_le_sq h4m (mul_nonneg (add_nonneg hu hv) (add_nonneg hp hq))
  linarith

/-- Uniform one-sided upper error bound `z - x * y ≤ (βx - αx) * (βy - αy) / 4` on
`[αx, βx] × [αy, βy]`. -/
theorem IsBoxMcCormick.sub_mul_le_quarter {αx βx αy βy x y z : ℝ}
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy)
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    z - x * y ≤ (βx - αx) * (βy - αy) / 4 := by
  have h1 := min_mul_le_quarter (sub_nonneg.mpr hx1) (sub_nonneg.mpr hx2)
    (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2)
  have hsum : (x - αx + (βx - x)) * (y - αy + (βy - y)) = (βx - αx) * (βy - αy) := by ring
  rw [hsum] at h1
  exact h.sub_mul_le_min.trans h1

/-- Uniform one-sided lower error bound `x * y - z ≤ (βx - αx) * (βy - αy) / 4` on
`[αx, βx] × [αy, βy]`. -/
theorem IsBoxMcCormick.mul_sub_le_quarter {αx βx αy βy x y z : ℝ}
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy)
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    x * y - z ≤ (βx - αx) * (βy - αy) / 4 := by
  have h1 := min_mul_le_quarter (sub_nonneg.mpr hx2) (sub_nonneg.mpr hx1)
    (sub_nonneg.mpr hy1) (sub_nonneg.mpr hy2)
  have hsum : (βx - x + (x - αx)) * (y - αy + (βy - y)) = (βx - αx) * (βy - αy) := by ring
  rw [hsum] at h1
  exact h.mul_sub_le_min.trans h1

/-- Uniform McCormick approximation error bound on `[αx, βx] × [αy, βy]`:
`|z - x * y| ≤ (βx - αx) * (βy - αy) / 4`. -/
theorem IsBoxMcCormick.abs_sub_mul_le {αx βx αy βy x y z : ℝ}
    (hx1 : αx ≤ x) (hx2 : x ≤ βx) (hy1 : αy ≤ y) (hy2 : y ≤ βy)
    (h : IsBoxMcCormick αx βx αy βy x y z) :
    |z - x * y| ≤ (βx - αx) * (βy - αy) / 4 :=
  abs_sub_le_iff.mpr
    ⟨h.sub_mul_le_quarter hx1 hx2 hy1 hy2, h.mul_sub_le_quarter hx1 hx2 hy1 hy2⟩

/-- Exact attainment of the `(βx - αx) * (βy - αy) / 4` upper relaxation gap at the box midpoint
`x = (αx + βx) / 2`, `y = (αy + βy) / 2`. -/
theorem isBoxMcCormick_midpoint_gap {αx βx αy βy : ℝ}
    (hαβx : αx ≤ βx) (hαβy : αy ≤ βy) :
    let x := (αx + βx) / 2
    let y := (αy + βy) / 2
    let z := x * y + (βx - αx) * (βy - αy) / 4
    IsBoxMcCormick αx βx αy βy x y z ∧
      z - x * y = (βx - αx) * (βy - αy) / 4 := by
  dsimp only
  have hprod : 0 ≤ (βx - αx) * (βy - αy) :=
    mul_nonneg (sub_nonneg.mpr hαβx) (sub_nonneg.mpr hαβy)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by ring⟩ <;> linarith

/-- Exact attainment of the `(βx - αx) * (βy - αy) / 4` lower relaxation gap at the box midpoint
`x = (αx + βx) / 2`, `y = (αy + βy) / 2`. -/
theorem isBoxMcCormick_midpoint_lower_gap {αx βx αy βy : ℝ}
    (hαβx : αx ≤ βx) (hαβy : αy ≤ βy) :
    let x := (αx + βx) / 2
    let y := (αy + βy) / 2
    let z := x * y - (βx - αx) * (βy - αy) / 4
    IsBoxMcCormick αx βx αy βy x y z ∧
      x * y - z = (βx - αx) * (βy - αy) / 4 := by
  dsimp only
  have hprod : 0 ≤ (βx - αx) * (βy - αy) :=
    mul_nonneg (sub_nonneg.mpr hαβx) (sub_nonneg.mpr hαβy)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by ring⟩ <;> linarith

end ApproximationError

/-! ### Polyhedral convexity and non-vacuity / sharpness witnesses -/

section PolyhedralConvexityAndWitnesses

/-- The unconstrained McCormick polyhedron in `ℝ × ℝ × ℝ` defined by the four affine envelope
inequalities for `[αx, βx] × [αy, βy]`. -/
def boxMcCormickSet (αx βx αy βy : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | IsBoxMcCormick αx βx αy βy p.1 p.2.1 p.2.2}

/-- Defining set-builder expression for `boxMcCormickSet`. -/
lemma boxMcCormickSet_def (αx βx αy βy : ℝ) :
    boxMcCormickSet αx βx αy βy = {p | IsBoxMcCormick αx βx αy βy p.1 p.2.1 p.2.2} := by
  rfl

/-- Membership characterization for `boxMcCormickSet`. -/
@[simp, grind =]
lemma mem_boxMcCormickSet_iff {αx βx αy βy : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ boxMcCormickSet αx βx αy βy ↔ IsBoxMcCormick αx βx αy βy p.1 p.2.1 p.2.2 := by
  rfl

private lemma affine_le_convex {x₁ y₁ z₁ x₂ y₂ z₂ a b c₁ c₂ c₀ : ℝ}
    (h₁ : c₁ * x₁ + c₂ * y₁ + c₀ ≤ z₁) (h₂ : c₁ * x₂ + c₂ * y₂ + c₀ ≤ z₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    c₁ * (a * x₁ + b * x₂) + c₂ * (a * y₁ + b * y₂) + c₀ ≤ a * z₁ + b * z₂ := by
  have hcomb :
      c₁ * (a * x₁ + b * x₂) + c₂ * (a * y₁ + b * y₂) + c₀ =
        a * (c₁ * x₁ + c₂ * y₁ + c₀) + b * (c₁ * x₂ + c₂ * y₂ + c₀) := by
    calc c₁ * (a * x₁ + b * x₂) + c₂ * (a * y₁ + b * y₂) + c₀
        = a * (c₁ * x₁ + c₂ * y₁ + c₀) + b * (c₁ * x₂ + c₂ * y₂ + c₀) +
            (1 - (a + b)) * c₀ := by ring
      _ = a * (c₁ * x₁ + c₂ * y₁ + c₀) + b * (c₁ * x₂ + c₂ * y₂ + c₀) := by rw [hab]; ring
  rw [hcomb]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

private lemma le_affine_convex {x₁ y₁ z₁ x₂ y₂ z₂ a b c₁ c₂ c₀ : ℝ}
    (h₁ : z₁ ≤ c₁ * x₁ + c₂ * y₁ + c₀) (h₂ : z₂ ≤ c₁ * x₂ + c₂ * y₂ + c₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * z₁ + b * z₂ ≤ c₁ * (a * x₁ + b * x₂) + c₂ * (a * y₁ + b * y₂) + c₀ := by
  have h := affine_le_convex (c₁ := -c₁) (c₂ := -c₂) (c₀ := -c₀)
    (by linarith : -c₁ * x₁ + -c₂ * y₁ + -c₀ ≤ -z₁)
    (by linarith : -c₁ * x₂ + -c₂ * y₂ + -c₀ ≤ -z₂) ha hb hab
  linarith

/-- Convexity of the polyhedron `boxMcCormickSet αx βx αy βy` over `ℝ`. -/
theorem convex_boxMcCormickSet (αx βx αy βy : ℝ) :
    Convex ℝ (boxMcCormickSet αx βx αy βy) := by
  rintro p hp q hq a b ha hb hab
  simp only [mem_boxMcCormickSet_iff, isBoxMcCormick_iff] at hp hq ⊢
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using affine_le_convex (c₀ := -(αx * αy))
      (by linarith [hp.1]) (by linarith [hq.1]) ha hb hab
  · simpa [sub_eq_add_neg] using affine_le_convex (c₀ := -(βx * βy))
      (by linarith [hp.2.1]) (by linarith [hq.2.1]) ha hb hab
  · simpa [sub_eq_add_neg] using le_affine_convex (c₀ := -(βy * αx))
      (by linarith [hp.2.2.1]) (by linarith [hq.2.2.1]) ha hb hab
  · simpa [sub_eq_add_neg] using le_affine_convex (c₀ := -(αy * βx))
      (by linarith [hp.2.2.2]) (by linarith [hq.2.2.2]) ha hb hab

/-- The box-restricted McCormick relaxation set in `ℝ × ℝ × ℝ` over `[αx, βx] × [αy, βy]`. -/
def boxMcCormickSetOn (αx βx αy βy : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | αx ≤ p.1 ∧ p.1 ≤ βx ∧ αy ≤ p.2.1 ∧ p.2.1 ≤ βy ∧
    IsBoxMcCormick αx βx αy βy p.1 p.2.1 p.2.2}

/-- Defining set-builder expression for `boxMcCormickSetOn`. -/
lemma boxMcCormickSetOn_def (αx βx αy βy : ℝ) :
    boxMcCormickSetOn αx βx αy βy =
      {p | αx ≤ p.1 ∧ p.1 ≤ βx ∧ αy ≤ p.2.1 ∧ p.2.1 ≤ βy ∧
        IsBoxMcCormick αx βx αy βy p.1 p.2.1 p.2.2} := by
  rfl

/-- Membership characterization for `boxMcCormickSetOn`. -/
@[grind =]
lemma mem_boxMcCormickSetOn_iff {αx βx αy βy : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ boxMcCormickSetOn αx βx αy βy ↔
      αx ≤ p.1 ∧ p.1 ≤ βx ∧ αy ≤ p.2.1 ∧ p.2.1 ≤ βy ∧
        IsBoxMcCormick αx βx αy βy p.1 p.2.1 p.2.2 := by
  rfl

/-- Inclusion of `boxMcCormickSetOn` into `boxMcCormickSet`. -/
theorem boxMcCormickSetOn_subset_boxMcCormickSet (αx βx αy βy : ℝ) :
    boxMcCormickSetOn αx βx αy βy ⊆ boxMcCormickSet αx βx αy βy :=
  fun _ hp ↦ hp.2.2.2.2

private lemma convex_mem_Icc {α β x y a b : ℝ}
    (hx1 : α ≤ x) (hx2 : x ≤ β) (hy1 : α ≤ y) (hy2 : y ≤ β)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    α ≤ a * x + b * y ∧ a * x + b * y ≤ β := by
  have hlo : a * α + b * α ≤ a * x + b * y :=
    add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
  have hhi : a * x + b * y ≤ a * β + b * β :=
    add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
  have hα : a * α + b * α = α := by
    calc a * α + b * α = (a + b) * α := by ring
      _ = α := by rw [hab, one_mul]
  have hβ : a * β + b * β = β := by
    calc a * β + b * β = (a + b) * β := by ring
      _ = β := by rw [hab, one_mul]
  exact ⟨hα ▸ hlo, hβ ▸ hhi⟩

/-- Convexity of the box-restricted McCormick polyhedron `boxMcCormickSetOn αx βx αy βy`. -/
theorem convex_boxMcCormickSetOn (αx βx αy βy : ℝ) :
    Convex ℝ (boxMcCormickSetOn αx βx αy βy) := by
  rintro p ⟨hp1, hp2, hp3, hp4, hp5⟩ q ⟨hq1, hq2, hq3, hq4, hq5⟩ a b ha hb hab
  have hconv := convex_boxMcCormickSet αx βx αy βy hp5 hq5 ha hb hab
  have hx := convex_mem_Icc hp1 hp2 hq1 hq2 ha hb hab
  have hy := convex_mem_Icc hp3 hp4 hq3 hq4 ha hb hab
  simp only [mem_boxMcCormickSetOn_iff]
  dsimp at hconv ⊢
  exact ⟨hx.1, hx.2, hy.1, hy.2, hconv⟩

private theorem boxMcCormick_rect_zero_two_zero_four_witness :
    IsBoxMcCormick 0 2 0 4 1 2 4 ∧ |(4 : ℝ) - 1 * 2| = 2 ∧
      IsBoxMcCormick 0 2 0 4 1 2 0 ∧ |(0 : ℝ) - 1 * 2| = 2 := by
  refine ⟨?_, by norm_num, ?_, by norm_num⟩ <;>
    · rw [isBoxMcCormick_iff]
      norm_num

/-- Strict interior relaxation gap on every non-degenerate rectangle: whenever `αx < βx` and
`αy < βy`, there exist strictly interior `(x, y) ∈ (αx, βx) × (αy, βy)` and `z : ℝ` satisfying
`IsBoxMcCormick αx βx αy βy x y z` with `z ≠ x * y`. -/
theorem exists_strict_interior_gap_of_lt {αx βx αy βy : ℝ}
    (hx : αx < βx) (hy : αy < βy) :
    ∃ x y z : ℝ, αx < x ∧ x < βx ∧ αy < y ∧ y < βy ∧
      IsBoxMcCormick αx βx αy βy x y z ∧ z ≠ x * y := by
  obtain ⟨hmcc, _⟩ := isBoxMcCormick_midpoint_gap hx.le hy.le
  refine ⟨(αx + βx) / 2, (αy + βy) / 2,
    (αx + βx) / 2 * ((αy + βy) / 2) + (βx - αx) * (βy - αy) / 4,
    by linarith, by linarith, by linarith, by linarith, hmcc, ?_⟩
  have hpos : 0 < (βx - αx) * (βy - αy) / 4 :=
    div_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)) (by norm_num)
  linarith

end PolyhedralConvexityAndWitnesses

end PaperLib.Optimization
