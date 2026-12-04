module

public import PaperLib.Optimization.Conic.SocRationalPower
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic Area Envelopes and Polyhedral Tangent Outer Approximations

Reusable optimization infrastructure for hyperbolic rectangular area constraints `a ≤ 4 * lx * ly`
on nonnegative semi-dimension variables `(lx, ly) ∈ ℝ × ℝ` (representing rectangular cells of width
`2 * lx`, height `2 * ly`, and area `4 * lx * ly`) and their polyhedral first-order tangent-cut
outer approximations `2 * a * xbar ≤ a * lx + 4 * xbar ^ 2 * ly`:

1. **Hyperbolic area envelope, conic representations, and support grids**: `IsHyperbolicArea`,
   symmetry, monotonicity, quadratic scaling, aspect-ratio abscissa tightening, equivalence with
   `PaperLib.Optimization.IsHyperbolic`, `ProperCone.rotatedSecondOrderCone`, and
   `ProperCone.secondOrderCone`, first-order tangent cuts `AreaTangentCut`, polyhedral outer
   approximations `IsAreaOuterApprox`, and geometric and uniform support grids `geomSupportGrid`
   and `unifSupportGrid`.
2. **Soundness, tangency exactness, and envelope characterizations**: global validity of every
   tangent cut on `IsHyperbolicArea` (`IsHyperbolicArea.areaTangentCut`,
   `IsHyperbolicArea.isAreaOuterApprox`), exactness and unique boundary contact at `lx = xbar`
   (`areaTangentCut_self_iff`, `areaTangentCut_eq_iff_of_eq`, `IsHyperbolicArea.tangent_eq_iff`),
   and exact recovery of `IsHyperbolicArea` from all positive cuts or all cuts over a bounding
   interval `Set.Icc lMin lMax` (`isHyperbolicArea_iff_forall_areaTangentCut`,
   `isHyperbolicArea_iff_forall_areaTangentCut_Icc`).
3. **Convexity and topological closedness**: convexity and closedness in `ℝ × ℝ` of both the
   polyhedral outer approximation `{p | IsAreaOuterApprox a support p.1 p.2}` and the exact
   hyperbolic area region `{p | IsHyperbolicArea a p.1 p.2}`.
4. **Quantitative approximation error bounds and $O(1/k^2)$ rates**: single-cut relative quadratic
   error bounds (`areaTangentCut_area_lower_bound`, `areaTangentCut_rel_error_bound`), two-point
   harmonic-mean bracketing bounds and tightness (`areaTangentCut_two_point_bound`,
   `areaTangentCut_harmonic_midpoint_tight`), uniform worst-case area guarantees over
   `geomSupportGrid` and `unifSupportGrid`, and explicit $O(1/k^2)$ convergence rates
   (`isAreaOuterApprox_geomSupportGrid_quad_rate`,
   `isAreaOuterApprox_unifSupportGrid_quad_rate`).
5. **Strict relaxation gaps and private `Fin 3` witnesses**: constructive existence (and full
   characterization) of a strict polyhedral relaxation gap whenever `lx` misses all finite positive
   support points (`exists_strict_area_gap_of_forall_ne`, `exists_strict_area_gap_iff_forall_ne`),
   together with private `Fin 3` witnesses on `[1, 4]` exhibiting exact tangency at support points
   and worst-case harmonic-midpoint relaxation gaps off support points.

## Main declarations

- **Envelope, tangent cuts, and support grids**:
  `PaperLib.Optimization.HyperbolicArea.IsHyperbolicArea`,
  `PaperLib.Optimization.HyperbolicArea.isHyperbolicArea_def`,
  `PaperLib.Optimization.HyperbolicArea.isHyperbolicArea_iff`,
  `PaperLib.Optimization.HyperbolicArea.isHyperbolicArea_iff_isHyperbolic`,
  `PaperLib.Optimization.HyperbolicArea.isHyperbolicArea_iff_mem_rotatedSecondOrderCone`,
  `PaperLib.Optimization.HyperbolicArea.isHyperbolicArea_iff_mem_secondOrderCone`,
  `PaperLib.Optimization.HyperbolicArea.AreaTangentCut`,
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_def`,
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_iff`,
  `PaperLib.Optimization.HyperbolicArea.IsAreaOuterApprox`,
  `PaperLib.Optimization.HyperbolicArea.isAreaOuterApprox_def`,
  `PaperLib.Optimization.HyperbolicArea.isAreaOuterApprox_iff`,
  `PaperLib.Optimization.HyperbolicArea.geomSupportGrid`,
  `PaperLib.Optimization.HyperbolicArea.unifSupportGrid`.
- **Soundness and envelope characterizations**:
  `PaperLib.Optimization.HyperbolicArea.IsHyperbolicArea.areaTangentCut`,
  `PaperLib.Optimization.HyperbolicArea.IsHyperbolicArea.isAreaOuterApprox`,
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_self_iff`,
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_eq_iff_of_eq`,
  `PaperLib.Optimization.HyperbolicArea.IsHyperbolicArea.tangent_eq_iff`,
  `PaperLib.Optimization.HyperbolicArea.isHyperbolicArea_iff_forall_areaTangentCut`,
  `PaperLib.Optimization.HyperbolicArea.hyperbolicArea_eq_outerApprox_Ioi`,
  `PaperLib.Optimization.HyperbolicArea.hyperbolicArea_eq_outerApprox_univ`,
  `PaperLib.Optimization.HyperbolicArea.isHyperbolicArea_iff_forall_areaTangentCut_Icc`.
- **Convexity and closedness**:
  `PaperLib.Optimization.HyperbolicArea.convex_isAreaOuterApprox`,
  `PaperLib.Optimization.HyperbolicArea.isClosed_isAreaOuterApprox`,
  `PaperLib.Optimization.HyperbolicArea.convex_isHyperbolicArea`,
  `PaperLib.Optimization.HyperbolicArea.isClosed_isHyperbolicArea`.
- **Quantitative approximation bounds and $O(1/k^2)$ convergence**:
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_area_lower_bound`,
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_rel_error_bound`,
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_two_point_bound`,
  `PaperLib.Optimization.HyperbolicArea.areaTangentCut_harmonic_midpoint_tight`,
  `PaperLib.Optimization.HyperbolicArea.isAreaOuterApprox_geomSupportGrid_area_bound`,
  `PaperLib.Optimization.HyperbolicArea.isAreaOuterApprox_unifSupportGrid_area_bound`,
  `PaperLib.Optimization.HyperbolicArea.isAreaOuterApprox_geomSupportGrid_quad_rate`,
  `PaperLib.Optimization.HyperbolicArea.isAreaOuterApprox_unifSupportGrid_quad_rate`.
- **Strict relaxation gaps**:
  `PaperLib.Optimization.HyperbolicArea.exists_strict_area_gap_of_forall_ne`,
  `PaperLib.Optimization.HyperbolicArea.exists_strict_area_gap_iff_forall_ne`,
  `PaperLib.Optimization.HyperbolicArea.exists_strict_area_gap_finset`,
  `PaperLib.Optimization.HyperbolicArea.hyperbolicArea_ssubset_areaOuterApprox_finset`,
  `PaperLib.Optimization.HyperbolicArea.hyperbolicArea_ssubset_areaOuterApprox_Icc_finset`.
-/

public section

namespace PaperLib.Optimization.HyperbolicArea

/-! ### 1. Hyperbolic area envelope, tangent cuts, and support grids -/

section Definitions

/-- Exact hyperbolic rectangular area constraint for semi-dimensions `(lx, ly)`: nonnegativity
`0 ≤ lx`, `0 ≤ ly` together with `(2 * lx) * (2 * ly) = 4 * lx * ly ≥ a`. -/
@[expose] def IsHyperbolicArea (a lx ly : ℝ) : Prop :=
  0 ≤ lx ∧ 0 ≤ ly ∧ a ≤ 4 * lx * ly

/-- Definitional expansion of `PaperLib.Optimization.HyperbolicArea.IsHyperbolicArea`. -/
lemma isHyperbolicArea_def (a lx ly : ℝ) :
    IsHyperbolicArea a lx ly = (0 ≤ lx ∧ 0 ≤ ly ∧ a ≤ 4 * lx * ly) := rfl

/-- Characterization of `PaperLib.Optimization.HyperbolicArea.IsHyperbolicArea`. -/
@[grind =]
lemma isHyperbolicArea_iff (a lx ly : ℝ) :
    IsHyperbolicArea a lx ly ↔ 0 ≤ lx ∧ 0 ≤ ly ∧ a ≤ 4 * lx * ly := Iff.rfl

/-- Horizontal semi-dimension nonnegativity extracted from `IsHyperbolicArea`. -/
theorem IsHyperbolicArea.lx_nonneg {a lx ly : ℝ} (h : IsHyperbolicArea a lx ly) : 0 ≤ lx :=
  h.1

/-- Vertical semi-dimension nonnegativity extracted from `IsHyperbolicArea`. -/
theorem IsHyperbolicArea.ly_nonneg {a lx ly : ℝ} (h : IsHyperbolicArea a lx ly) : 0 ≤ ly :=
  h.2.1

/-- Bilinear area inequality `a ≤ 4 * lx * ly` extracted from `IsHyperbolicArea`. -/
theorem IsHyperbolicArea.area_le {a lx ly : ℝ} (h : IsHyperbolicArea a lx ly) :
    a ≤ 4 * lx * ly :=
  h.2.2

/-- Symmetry of `IsHyperbolicArea` under swapping `lx` and `ly`. -/
theorem IsHyperbolicArea.symm {a lx ly : ℝ} (h : IsHyperbolicArea a lx ly) :
    IsHyperbolicArea a ly lx :=
  ⟨h.2.1, h.1, h.2.2.trans_eq (by ring)⟩

/-- Decreasing the target area `a₁ ≤ a₂` preserves `IsHyperbolicArea`. -/
theorem IsHyperbolicArea.mono_area {a₁ a₂ lx ly : ℝ} (ha : a₁ ≤ a₂)
    (h : IsHyperbolicArea a₂ lx ly) : IsHyperbolicArea a₁ lx ly :=
  ⟨h.1, h.2.1, ha.trans h.2.2⟩

/-- Enlarging the nonnegative semi-dimensions `lx₁ ≤ lx₂` and `ly₁ ≤ ly₂` preserves
`IsHyperbolicArea`. -/
theorem IsHyperbolicArea.mono_dims {a lx₁ lx₂ ly₁ ly₂ : ℝ} (hx : lx₁ ≤ lx₂) (hy : ly₁ ≤ ly₂)
    (h : IsHyperbolicArea a lx₁ ly₁) : IsHyperbolicArea a lx₂ ly₂ := by
  refine ⟨h.1.trans hx, h.2.1.trans hy, h.2.2.trans ?_⟩
  have hmul : lx₁ * ly₁ ≤ lx₂ * ly₂ := mul_le_mul hx hy h.2.1 (h.1.trans hx)
  linarith

/-- Homogeneous scaling of `IsHyperbolicArea`: scaling `(lx, ly)` by `c ≥ 0` scales the enclosed
area threshold by `c ^ 2`. -/
theorem IsHyperbolicArea.smul {a lx ly c : ℝ} (hc : 0 ≤ c) (h : IsHyperbolicArea a lx ly) :
    IsHyperbolicArea (c ^ 2 * a) (c * lx) (c * ly) := by
  refine ⟨mul_nonneg hc h.1, mul_nonneg hc h.2.1, ?_⟩
  have hmul : c ^ 2 * a ≤ c ^ 2 * (4 * lx * ly) := mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg c)
  linarith

/-- For strictly positive target area `0 < a`, any feasible `lx` is strictly positive. -/
theorem IsHyperbolicArea.lx_pos_of_pos {a lx ly : ℝ} (ha : 0 < a)
    (h : IsHyperbolicArea a lx ly) : 0 < lx := by
  rcases eq_or_lt_of_le h.1 with rfl | hpos
  · linarith [h.2.2]
  · exact hpos

/-- For strictly positive target area `0 < a`, any feasible `ly` is strictly positive. -/
theorem IsHyperbolicArea.ly_pos_of_pos {a lx ly : ℝ} (ha : 0 < a)
    (h : IsHyperbolicArea a lx ly) : 0 < ly :=
  h.symm.lx_pos_of_pos ha

/-- Epigraph reformulation of `IsHyperbolicArea` for `0 < lx` and `0 ≤ ly`: `a ≤ 4 * lx * ly` is
equivalent to `a / (4 * lx) ≤ ly`. -/
theorem isHyperbolicArea_iff_div_le {a lx ly : ℝ} (hlx : 0 < lx) (hly : 0 ≤ ly) :
    IsHyperbolicArea a lx ly ↔ a / (4 * lx) ≤ ly := by
  rw [isHyperbolicArea_iff, div_le_iff₀ (by positivity)]
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨hlx.le, hly, by linarith⟩

/-- Equivalence between `IsHyperbolicArea a lx ly` (for `0 ≤ a`) and the canonical three-variable
hyperbolic inequality `PaperLib.Optimization.IsHyperbolic (2 * lx) (2 * ly) (Real.sqrt a)`. -/
theorem isHyperbolicArea_iff_isHyperbolic {a lx ly : ℝ} (ha : 0 ≤ a) :
    IsHyperbolicArea a lx ly ↔
      PaperLib.Optimization.IsHyperbolic (2 * lx) (2 * ly) (Real.sqrt a) := by
  rw [isHyperbolicArea_iff, PaperLib.Optimization.isHyperbolic_iff, Real.sq_sqrt ha]
  constructor
  · rintro ⟨hlx, hly, harea⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hlx, hly, harea⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Equivalence between `IsHyperbolicArea a lx ly` (for `0 ≤ a`) and membership in
`ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem isHyperbolicArea_iff_mem_rotatedSecondOrderCone {a lx ly : ℝ} (ha : 0 ≤ a) :
    IsHyperbolicArea a lx ly ↔
      WithLp.toLp 2 (WithLp.toLp 2 (2 * lx, 2 * ly), Real.sqrt 2 * Real.sqrt a) ∈
        ProperCone.rotatedSecondOrderCone ℝ := by
  rw [isHyperbolicArea_iff_isHyperbolic ha,
    PaperLib.Optimization.isHyperbolic_iff_mem_rotatedSecondOrderCone]

/-- Equivalence between `IsHyperbolicArea a lx ly` (for `0 ≤ a`) and the classical Lorentz
second-order cone constraint `‖(lx - ly, √a)‖₂ ≤ lx + ly` in
`ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ))`. -/
theorem isHyperbolicArea_iff_mem_secondOrderCone {a lx ly : ℝ} (ha : 0 ≤ a) :
    IsHyperbolicArea a lx ly ↔
      WithLp.toLp 2 (lx + ly, WithLp.toLp 2 (lx - ly, Real.sqrt a)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [isHyperbolicArea_iff_isHyperbolic ha,
    PaperLib.Optimization.isHyperbolic_iff_mem_secondOrderCone]
  have h1 : (2 * lx + 2 * ly) / 2 = lx + ly := by ring
  have h2 : (2 * lx - 2 * ly) / 2 = lx - ly := by ring
  rw [h1, h2]

/-- Vertical side-bound tightening: if `IsHyperbolicArea a lx ly` and `ly ≤ wMax` with `0 < wMax`,
then `a / (4 * wMax) ≤ lx`. -/
theorem IsHyperbolicArea.div_le_lx_of_ly_le {a lx ly wMax : ℝ} (hw : 0 < wMax) (hly : ly ≤ wMax)
    (h : IsHyperbolicArea a lx ly) : a / (4 * wMax) ≤ lx := by
  rw [div_le_iff₀ (by positivity)]
  have hmul : 4 * lx * ly ≤ 4 * lx * wMax :=
    mul_le_mul_of_nonneg_left hly (by linarith [h.1])
  linarith [h.2.2]

/-- Aspect-ratio abscissa tightening: if `0 < α`, `ly ≤ α * lx`, and
`IsHyperbolicArea a lx ly`, then `Real.sqrt (a / α) / 2 ≤ lx`. -/
theorem IsHyperbolicArea.sqrt_div_le_lx_of_aspect {a lx ly α : ℝ} (hα : 0 < α)
    (hasp : ly ≤ α * lx) (h : IsHyperbolicArea a lx ly) :
    Real.sqrt (a / α) / 2 ≤ lx := by
  have hmul : 4 * lx * ly ≤ 4 * α * lx ^ 2 := by
    have h1 : 4 * lx * ly ≤ 4 * lx * (α * lx) :=
      mul_le_mul_of_nonneg_left hasp (by linarith [h.1])
    linarith [show 4 * lx * (α * lx) = 4 * α * lx ^ 2 by ring]
  have hdiv : a / α ≤ (2 * lx) ^ 2 := by
    rw [div_le_iff₀ hα]
    linarith [h.2.2, show (2 * lx) ^ 2 * α = 4 * α * lx ^ 2 by ring]
  have hsqrt : Real.sqrt (a / α) ≤ 2 * lx :=
    (Real.sqrt_le_iff).mpr ⟨by linarith [h.1], hdiv⟩
  linarith

/-- First-order hyperbolic tangent cut `2 * a * xbar ≤ a * lx + 4 * xbar ^ 2 * ly` obtained by
clearing denominators in the first-order Taylor expansion of `ly = a / (4 * lx)` at `xbar`. -/
@[expose] def AreaTangentCut (a xbar lx ly : ℝ) : Prop :=
  2 * a * xbar ≤ a * lx + 4 * xbar ^ 2 * ly

/-- Definitional expansion of `PaperLib.Optimization.HyperbolicArea.AreaTangentCut`. -/
lemma areaTangentCut_def (a xbar lx ly : ℝ) :
    AreaTangentCut a xbar lx ly = (2 * a * xbar ≤ a * lx + 4 * xbar ^ 2 * ly) := rfl

/-- Characterization of `PaperLib.Optimization.HyperbolicArea.AreaTangentCut`. -/
@[simp, grind =]
lemma areaTangentCut_iff (a xbar lx ly : ℝ) :
    AreaTangentCut a xbar lx ly ↔ 2 * a * xbar ≤ a * lx + 4 * xbar ^ 2 * ly := Iff.rfl

/-- Epigraph form of `AreaTangentCut` at a positive support point `0 < xbar`. -/
theorem areaTangentCut_iff_div_le {a xbar lx ly : ℝ} (hxbar : 0 < xbar) :
    AreaTangentCut a xbar lx ly ↔ a * (2 * xbar - lx) / (4 * xbar ^ 2) ≤ ly := by
  rw [areaTangentCut_iff, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Upward monotonicity of `AreaTangentCut` in `(lx, ly)` when `0 ≤ a`. -/
theorem AreaTangentCut.mono_dims {a xbar lx₁ lx₂ ly₁ ly₂ : ℝ} (ha : 0 ≤ a)
    (hx : lx₁ ≤ lx₂) (hy : ly₁ ≤ ly₂) (h : AreaTangentCut a xbar lx₁ ly₁) :
    AreaTangentCut a xbar lx₂ ly₂ := by
  rw [areaTangentCut_iff] at h ⊢
  have h1 : a * lx₁ ≤ a * lx₂ := mul_le_mul_of_nonneg_left hx ha
  have h2 : 4 * xbar ^ 2 * ly₁ ≤ 4 * xbar ^ 2 * ly₂ :=
    mul_le_mul_of_nonneg_left hy (by positivity)
  linarith

/-- Polyhedral outer approximation of `IsHyperbolicArea` generated by a family `support : ι → ℝ`
of tangent support abscissae. -/
@[expose] def IsAreaOuterApprox {ι : Type*} (a : ℝ) (support : ι → ℝ) (lx ly : ℝ) : Prop :=
  0 ≤ lx ∧ 0 ≤ ly ∧ ∀ p : ι, AreaTangentCut a (support p) lx ly

/-- Definitional expansion of `PaperLib.Optimization.HyperbolicArea.IsAreaOuterApprox`. -/
lemma isAreaOuterApprox_def {ι : Type*} (a : ℝ) (support : ι → ℝ) (lx ly : ℝ) :
    IsAreaOuterApprox a support lx ly =
      (0 ≤ lx ∧ 0 ≤ ly ∧ ∀ p : ι, AreaTangentCut a (support p) lx ly) := rfl

/-- Characterization of `PaperLib.Optimization.HyperbolicArea.IsAreaOuterApprox`. -/
@[grind =]
lemma isAreaOuterApprox_iff {ι : Type*} (a : ℝ) (support : ι → ℝ) (lx ly : ℝ) :
    IsAreaOuterApprox a support lx ly ↔
      0 ≤ lx ∧ 0 ≤ ly ∧ ∀ p : ι, AreaTangentCut a (support p) lx ly := Iff.rfl

/-- Reindexing or restricting the support family preserves `IsAreaOuterApprox` (cut-set
monotonicity). -/
theorem IsAreaOuterApprox.reindex {ι κ : Type*} {a : ℝ} {support : ι → ℝ} {lx ly : ℝ}
    (f : κ → ι) (h : IsAreaOuterApprox a support lx ly) :
    IsAreaOuterApprox a (support ∘ f) lx ly :=
  ⟨h.1, h.2.1, fun q ↦ h.2.2 (f q)⟩

/-- Upward monotonicity of `IsAreaOuterApprox` in `(lx, ly)` when `0 ≤ a`. -/
theorem IsAreaOuterApprox.mono_dims {ι : Type*} {a : ℝ} {support : ι → ℝ}
    {lx₁ lx₂ ly₁ ly₂ : ℝ} (ha : 0 ≤ a) (hx : lx₁ ≤ lx₂) (hy : ly₁ ≤ ly₂)
    (h : IsAreaOuterApprox a support lx₁ ly₁) :
    IsAreaOuterApprox a support lx₂ ly₂ :=
  ⟨h.1.trans hx, h.2.1.trans hy, fun p ↦ (h.2.2 p).mono_dims ha hx hy⟩

/-- Geometric support grid `p ↦ lMin * r ^ p.val` on `Fin (k + 1)` with initial point `lMin` and
common ratio `r`. -/
@[expose] def geomSupportGrid (lMin r : ℝ) (k : ℕ) (p : Fin (k + 1)) : ℝ :=
  lMin * r ^ p.val

/-- Definitional expansion of `PaperLib.Optimization.HyperbolicArea.geomSupportGrid`. -/
lemma geomSupportGrid_def (lMin r : ℝ) (k : ℕ) (p : Fin (k + 1)) :
    geomSupportGrid lMin r k p = lMin * r ^ p.val := rfl

/-- Evaluation of `PaperLib.Optimization.HyperbolicArea.geomSupportGrid` at index `p`. -/
@[simp, grind =]
lemma geomSupportGrid_apply (lMin r : ℝ) (k : ℕ) (p : Fin (k + 1)) :
    geomSupportGrid lMin r k p = lMin * r ^ p.val := rfl

/-- Initial point of `geomSupportGrid` at index `0 : Fin (k + 1)`. -/
lemma geomSupportGrid_zero (lMin r : ℝ) (k : ℕ) :
    geomSupportGrid lMin r k 0 = lMin := by
  simp [geomSupportGrid_apply]

/-- Terminal point of `geomSupportGrid` at `Fin.last k`. -/
lemma geomSupportGrid_last (lMin r : ℝ) (k : ℕ) :
    geomSupportGrid lMin r k (Fin.last k) = lMin * r ^ k := by
  simp [geomSupportGrid_apply]

/-- Consecutive geometric ratio relation along `geomSupportGrid`. -/
lemma geomSupportGrid_succ (lMin r : ℝ) (k : ℕ) (i : Fin k) :
    geomSupportGrid lMin r k i.succ = geomSupportGrid lMin r k i.castSucc * r := by
  rw [geomSupportGrid_apply, geomSupportGrid_apply, Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

/-- Strict positivity of every point in `geomSupportGrid` when `0 < lMin` and `0 < r`. -/
lemma geomSupportGrid_pos {lMin r : ℝ} (hlMin : 0 < lMin) (hr : 0 < r) (k : ℕ)
    (p : Fin (k + 1)) : 0 < geomSupportGrid lMin r k p := by
  rw [geomSupportGrid_apply]
  positivity

/-- Monotonicity of `geomSupportGrid` when `0 ≤ lMin` and `1 ≤ r`. -/
lemma geomSupportGrid_mono {lMin r : ℝ} (hlMin : 0 ≤ lMin) (hr : 1 ≤ r) (k : ℕ) :
    Monotone (geomSupportGrid lMin r k) := by
  intro p q hpq
  rw [geomSupportGrid_apply, geomSupportGrid_apply]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Fin.le_def.mp hpq)) hlMin

/-- Strict monotonicity of `geomSupportGrid` when `0 < lMin` and `1 < r`. -/
lemma geomSupportGrid_strictMono {lMin r : ℝ} (hlMin : 0 < lMin) (hr : 1 < r) (k : ℕ) :
    StrictMono (geomSupportGrid lMin r k) := by
  intro p q hpq
  rw [geomSupportGrid_apply, geomSupportGrid_apply]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hr (Fin.lt_def.mp hpq)) hlMin

/-- Every point of `geomSupportGrid` lies in `Set.Icc lMin (lMin * r ^ k)` when `0 ≤ lMin` and
`1 ≤ r`. -/
lemma geomSupportGrid_mem_Icc {lMin r : ℝ} (hlMin : 0 ≤ lMin) (hr : 1 ≤ r) (k : ℕ)
    (p : Fin (k + 1)) :
    geomSupportGrid lMin r k p ∈ Set.Icc lMin (lMin * r ^ k) := by
  refine ⟨?_, ?_⟩
  · simpa only [geomSupportGrid_zero] using geomSupportGrid_mono hlMin hr k (Fin.zero_le p)
  · simpa only [geomSupportGrid_last] using geomSupportGrid_mono hlMin hr k (Fin.le_last p)

/-- Uniform arithmetic support grid on `[lMin, lMax]` indexed by `Fin (k + 1)`, returning `lMin`
in the single-point case `k = 0` and `lMin + p.val * (lMax - lMin) / k` for `k ≥ 1`. -/
@[expose] noncomputable def unifSupportGrid (lMin lMax : ℝ) (k : ℕ) (p : Fin (k + 1)) : ℝ :=
  if k = 0 then lMin else lMin + (p.val : ℝ) * (lMax - lMin) / (k : ℝ)

/-- Definitional expansion of `PaperLib.Optimization.HyperbolicArea.unifSupportGrid`. -/
lemma unifSupportGrid_def (lMin lMax : ℝ) (k : ℕ) (p : Fin (k + 1)) :
    unifSupportGrid lMin lMax k p =
      if k = 0 then lMin else lMin + (p.val : ℝ) * (lMax - lMin) / (k : ℝ) := rfl

/-- Evaluation of `PaperLib.Optimization.HyperbolicArea.unifSupportGrid` at index `p`. -/
@[simp, grind =]
lemma unifSupportGrid_apply (lMin lMax : ℝ) (k : ℕ) (p : Fin (k + 1)) :
    unifSupportGrid lMin lMax k p =
      if k = 0 then lMin else lMin + (p.val : ℝ) * (lMax - lMin) / (k : ℝ) := rfl

/-- Initial point of `unifSupportGrid` at index `0 : Fin (k + 1)`. -/
lemma unifSupportGrid_zero (lMin lMax : ℝ) (k : ℕ) :
    unifSupportGrid lMin lMax k 0 = lMin := by
  rw [unifSupportGrid_apply]
  split_ifs <;> simp

/-- Terminal point of `unifSupportGrid` at `Fin.last k` when `0 < k`. -/
lemma unifSupportGrid_last (lMin lMax : ℝ) {k : ℕ} (hk : 0 < k) :
    unifSupportGrid lMin lMax k (Fin.last k) = lMax := by
  have hk0 : k ≠ 0 := hk.ne'
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  simp only [unifSupportGrid_apply, hk0, ↓reduceIte, Fin.val_last]
  rw [mul_div_cancel_left₀ _ hkr]
  ring

/-- Constant step increment `(lMax - lMin) / k` between consecutive points of `unifSupportGrid`
when `0 < k`. -/
lemma unifSupportGrid_succ (lMin lMax : ℝ) {k : ℕ} (hk : 0 < k) (i : Fin k) :
    unifSupportGrid lMin lMax k i.succ =
      unifSupportGrid lMin lMax k i.castSucc + (lMax - lMin) / (k : ℝ) := by
  have hk0 : k ≠ 0 := hk.ne'
  simp only [unifSupportGrid_apply, hk0, ↓reduceIte, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Strict positivity of every point in `unifSupportGrid` when `0 < lMin` and `lMin ≤ lMax`. -/
lemma unifSupportGrid_pos {lMin lMax : ℝ} (hlMin : 0 < lMin) (hl : lMin ≤ lMax) (k : ℕ)
    (p : Fin (k + 1)) : 0 < unifSupportGrid lMin lMax k p := by
  rw [unifSupportGrid_apply]
  split_ifs with hk
  · exact hlMin
  · have hsub : 0 ≤ lMax - lMin := sub_nonneg.mpr hl
    have hdiv : 0 ≤ (p.val : ℝ) * (lMax - lMin) / (k : ℝ) := by positivity
    linarith

/-- Monotonicity of `unifSupportGrid` when `lMin ≤ lMax`. -/
lemma unifSupportGrid_mono {lMin lMax : ℝ} (hl : lMin ≤ lMax) (k : ℕ) :
    Monotone (unifSupportGrid lMin lMax k) := by
  intro p q hpq
  rw [unifSupportGrid_apply, unifSupportGrid_apply]
  split_ifs with hk
  · exact le_rfl
  · have hsub : 0 ≤ lMax - lMin := sub_nonneg.mpr hl
    have hpqR : (p.val : ℝ) ≤ (q.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hpq)
    have hmul : (p.val : ℝ) * (lMax - lMin) ≤ (q.val : ℝ) * (lMax - lMin) :=
      mul_le_mul_of_nonneg_right hpqR hsub
    have hdiv : (p.val : ℝ) * (lMax - lMin) / (k : ℝ) ≤
        (q.val : ℝ) * (lMax - lMin) / (k : ℝ) :=
      div_le_div_of_nonneg_right hmul (Nat.cast_nonneg k)
    linarith

/-- Strict monotonicity of `unifSupportGrid` when `lMin < lMax` and `0 < k`. -/
lemma unifSupportGrid_strictMono {lMin lMax : ℝ} (hl : lMin < lMax) {k : ℕ} (hk : 0 < k) :
    StrictMono (unifSupportGrid lMin lMax k) := by
  intro p q hpq
  have hk0 : k ≠ 0 := hk.ne'
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  simp only [unifSupportGrid_apply, hk0, ↓reduceIte]
  have hsub : 0 < lMax - lMin := sub_pos.mpr hl
  have hpqR : (p.val : ℝ) < (q.val : ℝ) := Nat.cast_lt.mpr (Fin.lt_def.mp hpq)
  have hdiv : (p.val : ℝ) * (lMax - lMin) / (k : ℝ) <
      (q.val : ℝ) * (lMax - lMin) / (k : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hpqR hsub) hkr
  linarith

/-- Every point of `unifSupportGrid` lies in `Set.Icc lMin lMax` when `lMin ≤ lMax` and `0 < k`. -/
lemma unifSupportGrid_mem_Icc {lMin lMax : ℝ} (hl : lMin ≤ lMax) {k : ℕ} (hk : 0 < k)
    (p : Fin (k + 1)) : unifSupportGrid lMin lMax k p ∈ Set.Icc lMin lMax := by
  refine ⟨?_, ?_⟩
  · simpa only [unifSupportGrid_zero] using unifSupportGrid_mono hl k (Fin.zero_le p)
  · simpa only [unifSupportGrid_last lMin lMax hk] using unifSupportGrid_mono hl k (Fin.le_last p)

end Definitions

/-! ### 2. Outer-approximation soundness and envelope characterizations -/

section OuterApprox

/-- Every tangent cut `AreaTangentCut a xbar lx ly` is globally valid on `IsHyperbolicArea a lx ly`
whenever `0 ≤ a`. -/
theorem IsHyperbolicArea.areaTangentCut {a lx ly : ℝ} (ha : 0 ≤ a)
    (h : IsHyperbolicArea a lx ly) (xbar : ℝ) :
    AreaTangentCut a xbar lx ly := by
  rcases h with ⟨hlx, hly, harea⟩
  rw [areaTangentCut_iff]
  rcases eq_or_lt_of_le hlx with rfl | hlxpos
  · have ha0 : a = 0 := by linarith
    subst ha0
    have hsq : 0 ≤ 4 * xbar ^ 2 * ly := by positivity
    linarith
  · have hdiff : 0 ≤ 4 * lx * ly - a := sub_nonneg.mpr harea
    have hnn : 0 ≤ a * (lx - xbar) ^ 2 + (4 * lx * ly - a) * xbar ^ 2 := by positivity
    have hid : a * (lx - xbar) ^ 2 + (4 * lx * ly - a) * xbar ^ 2 =
        lx * (a * lx + 4 * xbar ^ 2 * ly - 2 * a * xbar) := by ring
    rw [hid] at hnn
    have hcut : 0 ≤ a * lx + 4 * xbar ^ 2 * ly - 2 * a * xbar :=
      (mul_nonneg_iff_of_pos_left hlxpos).mp hnn
    linarith

/-- Soundness of the polyhedral tangent outer approximation: for `0 ≤ a`, every exact feasible pair
`(lx, ly)` satisfies `IsAreaOuterApprox a support lx ly` for any support family `support`. -/
theorem IsHyperbolicArea.isAreaOuterApprox {ι : Type*} {a : ℝ} {support : ι → ℝ} {lx ly : ℝ}
    (ha : 0 ≤ a) (h : IsHyperbolicArea a lx ly) :
    IsAreaOuterApprox a support lx ly :=
  ⟨h.1, h.2.1, fun p ↦ h.areaTangentCut ha (support p)⟩

/-- At the support point `lx = xbar > 0`, the tangent cut `AreaTangentCut a xbar xbar ly` is
equivalent to the exact hyperbolic area bound `a ≤ 4 * xbar * ly`. -/
theorem areaTangentCut_self_iff {a xbar ly : ℝ} (hxbar : 0 < xbar) :
    AreaTangentCut a xbar xbar ly ↔ a ≤ 4 * xbar * ly := by
  rw [areaTangentCut_iff]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- At `lx = xbar > 0`, the tangent cut holds with equality if and only if `(xbar, ly)` lies on the
exact hyperbolic boundary `4 * xbar * ly = a`. -/
theorem areaTangentCut_eq_iff_of_eq {a xbar ly : ℝ} (hxbar : 0 < xbar) :
    a * xbar + 4 * xbar ^ 2 * ly = 2 * a * xbar ↔ 4 * xbar * ly = a := by
  constructor
  · intro h
    have hmul : (4 * xbar * ly - a) * xbar = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with hsub | hx0
    · linarith
    · exact absurd hx0 hxbar.ne'
  · intro h
    linear_combination xbar * h

/-- Unique supporting contact of a positive tangent cut on `IsHyperbolicArea`: for `0 < a` and
`0 < xbar`, an exact feasible point `(lx, ly)` satisfies `a * lx + 4 * xbar ^ 2 * ly = 2 * a * xbar`
if and only if `(lx, ly) = (xbar, a / (4 * xbar))`. -/
theorem IsHyperbolicArea.tangent_eq_iff {a xbar lx ly : ℝ} (ha : 0 < a) (hxbar : 0 < xbar)
    (h : IsHyperbolicArea a lx ly) :
    a * lx + 4 * xbar ^ 2 * ly = 2 * a * xbar ↔ lx = xbar ∧ ly = a / (4 * xbar) := by
  constructor
  · intro heq
    have hid : a * (lx - xbar) ^ 2 + (4 * lx * ly - a) * xbar ^ 2 =
        lx * (a * lx + 4 * xbar ^ 2 * ly - 2 * a * xbar) := by ring
    have hzero : a * (lx - xbar) ^ 2 + (4 * lx * ly - a) * xbar ^ 2 = 0 := by
      rw [hid, heq, sub_self, mul_zero]
    have h1 : 0 ≤ a * (lx - xbar) ^ 2 := by positivity
    have h2 : 0 ≤ (4 * lx * ly - a) * xbar ^ 2 :=
      mul_nonneg (sub_nonneg.mpr h.2.2) (sq_nonneg xbar)
    have hsq0 : (lx - xbar) ^ 2 = 0 := by
      have ha_mul : a * (lx - xbar) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp ha_mul with ha0 | hsq
      · exact absurd ha0 ha.ne'
      · exact hsq
    have hlx_eq : lx = xbar := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    subst hlx_eq
    have harea_eq : 4 * lx * ly = a := (areaTangentCut_eq_iff_of_eq hxbar).mp heq
    refine ⟨rfl, ?_⟩
    rw [eq_div_iff (by positivity)]
    linarith
  · rintro ⟨rfl, rfl⟩
    field_simp [hxbar.ne']
    ring

/-- Exactness at any support point: if `0 < lx` belongs to `Set.range support`, then
`IsAreaOuterApprox a support lx ly` implies `IsHyperbolicArea a lx ly`. -/
theorem IsAreaOuterApprox.isHyperbolicArea_of_mem_range {ι : Type*} {a : ℝ} {support : ι → ℝ}
    {lx ly : ℝ} (hlx : 0 < lx) (hmem : lx ∈ Set.range support)
    (h : IsAreaOuterApprox a support lx ly) :
    IsHyperbolicArea a lx ly := by
  rcases hmem with ⟨p, rfl⟩
  exact ⟨h.1, h.2.1, (areaTangentCut_self_iff hlx).mp (h.2.2 p)⟩

/-- Full positive-envelope characterization: for `0 ≤ a` and arbitrary `(lx, ly) ∈ ℝ × ℝ`, the
exact hyperbolic area constraint holds if and only if `0 ≤ lx`, `0 ≤ ly`, and
`AreaTangentCut a xbar lx ly` holds for every `xbar > 0`. -/
theorem isHyperbolicArea_iff_forall_areaTangentCut {a lx ly : ℝ} (ha : 0 ≤ a) :
    IsHyperbolicArea a lx ly ↔
      0 ≤ lx ∧ 0 ≤ ly ∧ ∀ xbar > 0, AreaTangentCut a xbar lx ly := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun xbar _ ↦ h.areaTangentCut ha xbar⟩
  · rintro ⟨hlx, hly, hcut⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · exact ⟨hlx, hly, by positivity⟩
    · rcases eq_or_lt_of_le hlx with rfl | hlx_pos
      · exfalso
        have hden : (0 : ℝ) < 4 * (ly + 1) := by positivity
        let xbar : ℝ := a / (4 * (ly + 1))
        have hxbar : 0 < xbar := div_pos ha_pos hden
        have hc := (areaTangentCut_iff a xbar 0 ly).mp (hcut xbar hxbar)
        rw [mul_zero, zero_add] at hc
        have hdiv : 2 * a ≤ 4 * xbar * ly := by
          have hmul : 2 * a * xbar ≤ (4 * xbar * ly) * xbar := by linarith
          exact le_of_mul_le_mul_right hmul hxbar
        have hcalc : 4 * xbar * ly = a * (ly / (ly + 1)) := by
          dsimp [xbar]
          field_simp [show ly + 1 ≠ 0 by linarith]
        have hlt : ly / (ly + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        have hlt_a : a * (ly / (ly + 1)) < a := by nlinarith
        linarith
      · exact ⟨hlx, hly, (areaTangentCut_self_iff hlx_pos).mp (hcut lx hlx_pos)⟩

/-- Set-equality characterization `ℋ(a) = 𝒫(a, (0, ∞))` in `ℝ × ℝ` for `0 ≤ a`. -/
theorem hyperbolicArea_eq_outerApprox_Ioi {a : ℝ} (ha : 0 ≤ a) :
    {p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2} =
      {p : ℝ × ℝ | IsAreaOuterApprox a (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) p.1 p.2} := by
  ext ⟨lx, ly⟩
  simp only [Set.mem_ofPred_eq, isAreaOuterApprox_iff, Set.Ioi, Subtype.forall]
  exact isHyperbolicArea_iff_forall_areaTangentCut ha

/-- Set-equality characterization `ℋ(a) = 𝒫(a, ℝ)` in `ℝ × ℝ` for `0 ≤ a`. -/
theorem hyperbolicArea_eq_outerApprox_univ {a : ℝ} (ha : 0 ≤ a) :
    {p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2} =
      {p : ℝ × ℝ | IsAreaOuterApprox a (id : ℝ → ℝ) p.1 p.2} := by
  ext ⟨lx, ly⟩
  simp only [Set.mem_ofPred_eq, isAreaOuterApprox_iff, id_eq]
  constructor
  · intro h
    exact ⟨h.1, h.2.1, fun xbar ↦ h.areaTangentCut ha xbar⟩
  · rintro ⟨hlx, hly, hcut⟩
    exact (isHyperbolicArea_iff_forall_areaTangentCut ha).mpr ⟨hlx, hly, fun xbar _ ↦ hcut xbar⟩

/-- Restricted envelope characterization over a compact interval `Set.Icc lMin lMax`: whenever
`0 ≤ a`, `0 < lMin ≤ lx ≤ lMax`, and `0 ≤ ly`, `IsHyperbolicArea a lx ly` holds if and only if
`AreaTangentCut a xbar lx ly` holds for every `xbar ∈ Set.Icc lMin lMax`. -/
theorem isHyperbolicArea_iff_forall_areaTangentCut_Icc {a lMin lMax lx ly : ℝ}
    (ha : 0 ≤ a) (hlMin : 0 < lMin) (hxMin : lMin ≤ lx) (hxMax : lx ≤ lMax) (hly : 0 ≤ ly) :
    IsHyperbolicArea a lx ly ↔ ∀ xbar ∈ Set.Icc lMin lMax, AreaTangentCut a xbar lx ly := by
  have hlx : 0 < lx := lt_of_lt_of_le hlMin hxMin
  constructor
  · intro h xbar _
    exact h.areaTangentCut ha xbar
  · intro h
    exact ⟨hlx.le, hly, (areaTangentCut_self_iff hlx).mp (h lx ⟨hxMin, hxMax⟩)⟩

end OuterApprox

/-! ### 3. Convexity and closedness of the exact and outer-approximate sets -/

section ConvexityAndTopology

/-- The polyhedral tangent outer-approximation feasible set in `ℝ × ℝ` is convex for any index
type `ι`, area parameter `a`, and support family `support`. -/
theorem convex_isAreaOuterApprox {ι : Type*} (a : ℝ) (support : ι → ℝ) :
    Convex ℝ {p : ℝ × ℝ | IsAreaOuterApprox a support p.1 p.2} := by
  intro x hx y hy u v hu hv huv
  simp only [Set.mem_ofPred_eq, isAreaOuterApprox_iff, areaTangentCut_iff, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  rcases hx with ⟨hx1, hx2, hxcut⟩
  rcases hy with ⟨hy1, hy2, hycut⟩
  refine ⟨by positivity, by positivity, fun p ↦ ?_⟩
  have hxp := mul_le_mul_of_nonneg_left (hxcut p) hu
  have hyp := mul_le_mul_of_nonneg_left (hycut p) hv
  calc
    2 * a * support p = (u + v) * (2 * a * support p) := by rw [huv, one_mul]
    _ = u * (2 * a * support p) + v * (2 * a * support p) := by ring
    _ ≤ u * (a * x.1 + 4 * support p ^ 2 * x.2) +
          v * (a * y.1 + 4 * support p ^ 2 * y.2) := add_le_add hxp hyp
    _ = a * (u * x.1 + v * y.1) + 4 * support p ^ 2 * (u * x.2 + v * y.2) := by ring

/-- The polyhedral tangent outer-approximation feasible set in `ℝ × ℝ` is topologically closed for
any index type `ι`, area parameter `a`, and support family `support`. -/
theorem isClosed_isAreaOuterApprox {ι : Type*} (a : ℝ) (support : ι → ℝ) :
    IsClosed {p : ℝ × ℝ | IsAreaOuterApprox a support p.1 p.2} := by
  have hset : {p : ℝ × ℝ | IsAreaOuterApprox a support p.1 p.2} =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩
        ⋂ i : ι, {p : ℝ × ℝ | 2 * a * support i ≤ a * p.1 + 4 * support i ^ 2 * p.2}) := by
    ext p
    simp [isAreaOuterApprox_iff, areaTangentCut_iff]
  rw [hset]
  refine (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun i ↦ ?_))
  exact isClosed_le continuous_const
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))

/-- The exact hyperbolic area region `{p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2}` is convex whenever
`0 ≤ a`. -/
theorem convex_isHyperbolicArea {a : ℝ} (ha : 0 ≤ a) :
    Convex ℝ {p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2} := by
  intro x hx y hy u v hu hv huv
  simp only [Set.mem_ofPred_eq, isHyperbolicArea_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
  rcases hx with ⟨hx1, hx2, hxa⟩
  rcases hy with ⟨hy1, hy2, hya⟩
  refine ⟨by positivity, by positivity, ?_⟩
  have hprod : a * a ≤ (4 * x.1 * x.2) * (4 * y.1 * y.2) :=
    mul_le_mul hxa hya ha (by positivity)
  have hdiff_sq : 0 ≤ (4 * x.1 * y.2 - 4 * y.1 * x.2) ^ 2 := sq_nonneg _
  have hsum_sq : (2 * a) ^ 2 ≤ (4 * x.1 * y.2 + 4 * y.1 * x.2) ^ 2 := by nlinarith
  have hsum_nn : 0 ≤ 4 * x.1 * y.2 + 4 * y.1 * x.2 := by positivity
  have hcross : 2 * a ≤ 4 * x.1 * y.2 + 4 * y.1 * x.2 :=
    (sq_le_sq₀ (by positivity) hsum_nn).mp hsum_sq
  have hu2 : u ^ 2 * a ≤ u ^ 2 * (4 * x.1 * x.2) :=
    mul_le_mul_of_nonneg_left hxa (sq_nonneg u)
  have hv2 : v ^ 2 * a ≤ v ^ 2 * (4 * y.1 * y.2) :=
    mul_le_mul_of_nonneg_left hya (sq_nonneg v)
  have huv_cross : u * v * (2 * a) ≤ u * v * (4 * x.1 * y.2 + 4 * y.1 * x.2) :=
    mul_le_mul_of_nonneg_left hcross (mul_nonneg hu hv)
  calc
    a = (u + v) ^ 2 * a := by rw [huv, one_pow, one_mul]
    _ = u ^ 2 * a + v ^ 2 * a + u * v * (2 * a) := by ring
    _ ≤ u ^ 2 * (4 * x.1 * x.2) + v ^ 2 * (4 * y.1 * y.2) +
          u * v * (4 * x.1 * y.2 + 4 * y.1 * x.2) := by linarith
    _ = 4 * (u * x.1 + v * y.1) * (u * x.2 + v * y.2) := by ring

/-- The exact hyperbolic area region `{p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2}` is topologically
closed for every `a : ℝ`. -/
theorem isClosed_isHyperbolicArea (a : ℝ) :
    IsClosed {p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2} := by
  have hset : {p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2} =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | a ≤ 4 * p.1 * p.2}) := by
    ext p
    simp [isHyperbolicArea_iff]
  rw [hset]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_const ((continuous_const.mul continuous_fst).mul continuous_snd)))

end ConvexityAndTopology

/-! ### 4. Quantitative single-cut, two-point, and grid approximation bounds -/

section QuantitativeBounds

/-- Discrete intermediate-bracket lemma: for any grid `g : Fin (m + 2) → ℝ` and `x ∈ ℝ` satisfying
`g 0 ≤ x ≤ g (Fin.last (m + 1))`, there exists an index `i : Fin (m + 1)` whose consecutive grid
points bracket `x` (`g i.castSucc ≤ x ∧ x ≤ g i.succ`). -/
private lemma exists_fin_bracket :
    ∀ (m : ℕ) (g : Fin (m + 2) → ℝ) {x : ℝ},
      g 0 ≤ x → x ≤ g (Fin.last (m + 1)) →
      ∃ i : Fin (m + 1), g i.castSucc ≤ x ∧ x ≤ g i.succ
  | 0, g, x, hx0, hxl =>
      ⟨0, by simpa using hx0, by simpa [Fin.last] using hxl⟩
  | m + 1, g, x, hx0, hxl => by
      by_cases hmid : g (Fin.last (m + 1)).castSucc ≤ x
      · exact ⟨Fin.last (m + 1), hmid, by simpa only [Fin.succ_last] using hxl⟩
      · push Not at hmid
        obtain ⟨j, hj1, hj2⟩ :=
          exists_fin_bracket m (fun k : Fin (m + 2) ↦ g k.castSucc) hx0 hmid.le
        exact ⟨j.castSucc, hj1, by simpa only [Fin.succ_castSucc] using hj2⟩

/-- Exact quadratic relative lower bound implied by a single tangent cut
`AreaTangentCut a xbar lx ly` at `xbar ≠ 0` and `0 ≤ lx`: the realized rectangular area
`4 * lx * ly` is at least `a * (1 - ((lx - xbar) / xbar) ^ 2)`. -/
theorem areaTangentCut_area_lower_bound {a xbar lx ly : ℝ} (hxbar : xbar ≠ 0)
    (hlx : 0 ≤ lx) (hcut : AreaTangentCut a xbar lx ly) :
    a * (1 - ((lx - xbar) / xbar) ^ 2) ≤ 4 * lx * ly := by
  rw [areaTangentCut_iff] at hcut
  have hmul : 0 ≤ lx * (a * lx + 4 * xbar ^ 2 * ly - 2 * a * xbar) :=
    mul_nonneg hlx (by linarith)
  have hid : a * (xbar ^ 2 - (lx - xbar) ^ 2) +
      lx * (a * lx + 4 * xbar ^ 2 * ly - 2 * a * xbar) = 4 * lx * ly * xbar ^ 2 := by ring
  have hnum : a * (xbar ^ 2 - (lx - xbar) ^ 2) ≤ 4 * lx * ly * xbar ^ 2 := by linarith
  have hx2 : 0 < xbar ^ 2 := sq_pos_iff.mpr hxbar
  have hdiv : a * (xbar ^ 2 - (lx - xbar) ^ 2) / xbar ^ 2 ≤ 4 * lx * ly :=
    (div_le_iff₀ hx2).mpr hnum
  have hrew : a * (1 - ((lx - xbar) / xbar) ^ 2) =
      a * (xbar ^ 2 - (lx - xbar) ^ 2) / xbar ^ 2 := by
    field_simp [hxbar]
  rwa [hrew]

/-- Relative-distance area guarantee: if `|lx - xbar| ≤ ε * xbar` with `0 ≤ a`, `0 < xbar`,
`0 ≤ lx`, and `0 ≤ ε`, then `AreaTangentCut a xbar lx ly` implies `(1 - ε ^ 2) * a ≤ 4 * lx * ly`.
-/
theorem areaTangentCut_rel_error_bound {a xbar lx ly ε : ℝ} (ha : 0 ≤ a) (hxbar : 0 < xbar)
    (hlx : 0 ≤ lx) (hε : 0 ≤ ε) (herr : |lx - xbar| ≤ ε * xbar)
    (hcut : AreaTangentCut a xbar lx ly) :
    (1 - ε ^ 2) * a ≤ 4 * lx * ly := by
  have hbase := areaTangentCut_area_lower_bound hxbar.ne' hlx hcut
  have habs_div : |(lx - xbar) / xbar| ≤ ε := by
    rw [abs_div, abs_of_pos hxbar, div_le_iff₀ hxbar]
    exact herr
  have hsq : ((lx - xbar) / xbar) ^ 2 ≤ ε ^ 2 :=
    (sq_le_sq.mpr (by rwa [abs_of_nonneg hε])).trans le_rfl
  have hfac : (1 - ε ^ 2) * a ≤ a * (1 - ((lx - xbar) / xbar) ^ 2) := by
    have h1 : 1 - ε ^ 2 ≤ 1 - ((lx - xbar) / xbar) ^ 2 := by linarith
    calc
      (1 - ε ^ 2) * a ≤ (1 - ((lx - xbar) / xbar) ^ 2) * a := mul_le_mul_of_nonneg_right h1 ha
      _ = a * (1 - ((lx - xbar) / xbar) ^ 2) := mul_comm _ _
  exact hfac.trans hbase

/-- Two-point harmonic-midpoint area bound: if `0 ≤ a`, `0 < x1 ≤ lx ≤ x2`, and `(lx, ly)` satisfies
the tangent cuts at both endpoints `x1` and `x2`, then
`(4 * x1 * x2 / (x1 + x2) ^ 2) * a ≤ 4 * lx * ly`. -/
theorem areaTangentCut_two_point_bound {a x1 x2 lx ly : ℝ} (ha : 0 ≤ a) (hx1 : 0 < x1)
    (hx1_lx : x1 ≤ lx) (hlx_x2 : lx ≤ x2)
    (hcut1 : AreaTangentCut a x1 lx ly) (hcut2 : AreaTangentCut a x2 lx ly) :
    (4 * x1 * x2 / (x1 + x2) ^ 2) * a ≤ 4 * lx * ly := by
  have hlx : 0 ≤ lx := (hx1.le).trans hx1_lx
  have hx2 : 0 < x2 := lt_of_lt_of_le (lt_of_lt_of_le hx1 hx1_lx) hlx_x2
  have hsum : 0 < x1 + x2 := add_pos hx1 hx2
  let ε : ℝ := (x2 - x1) / (x1 + x2)
  have hε : 0 ≤ ε := div_nonneg (sub_nonneg.mpr (hx1_lx.trans hlx_x2)) hsum.le
  have hfac : 4 * x1 * x2 / (x1 + x2) ^ 2 = 1 - ε ^ 2 := by
    dsimp [ε]
    field_simp [hsum.ne']
    ring
  rw [hfac]
  by_cases hmid : lx ≤ 2 * x1 * x2 / (x1 + x2)
  · refine areaTangentCut_rel_error_bound ha hx1 hlx hε ?_ hcut1
    rw [abs_of_nonneg (sub_nonneg.mpr hx1_lx)]
    have hrhs : ε * x1 = 2 * x1 * x2 / (x1 + x2) - x1 := by
      dsimp [ε]
      field_simp [hsum.ne']
      ring
    linarith
  · push Not at hmid
    refine areaTangentCut_rel_error_bound ha hx2 hlx hε ?_ hcut2
    rw [abs_of_nonpos (sub_nonpos.mpr hlx_x2), neg_sub]
    have hrhs : ε * x2 = x2 - 2 * x1 * x2 / (x1 + x2) := by
      dsimp [ε]
      field_simp [hsum.ne']
      ring
    linarith

/-- Tightness of the two-point bracket bound at the harmonic-mean intersection point
`(xStar, yStar) = (2 * x1 * x2 / (x1 + x2), a / (2 * (x1 + x2)))`. -/
theorem areaTangentCut_harmonic_midpoint_tight {a x1 x2 : ℝ} (ha : 0 ≤ a) (hx1 : 0 < x1)
    (hx12 : x1 ≤ x2) :
    let xStar := 2 * x1 * x2 / (x1 + x2)
    let yStar := a / (2 * (x1 + x2))
    x1 ≤ xStar ∧ xStar ≤ x2 ∧ 0 ≤ yStar ∧
      a * xStar + 4 * x1 ^ 2 * yStar = 2 * a * x1 ∧
      a * xStar + 4 * x2 ^ 2 * yStar = 2 * a * x2 ∧
      4 * xStar * yStar = (4 * x1 * x2 / (x1 + x2) ^ 2) * a := by
  have hx2 : 0 < x2 := lt_of_lt_of_le hx1 hx12
  have hsum : 0 < x1 + x2 := add_pos hx1 hx2
  refine ⟨?_, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hsum]
    nlinarith
  · rw [div_le_iff₀ hsum]
    nlinarith
  · field_simp [hsum.ne']
    ring
  · field_simp [hsum.ne']
    ring
  · field_simp [hsum.ne']

/-- The geometric-grid guarantee factor `4 * r / (1 + r) ^ 2` never exceeds `1` when `0 ≤ r`, with
gap `(1 - r) ^ 2 / (1 + r) ^ 2`. -/
theorem geom_factor_le_one {r : ℝ} (hr : 0 ≤ r) :
    4 * r / (1 + r) ^ 2 ≤ 1 := by
  have hden : 0 < (1 + r) ^ 2 := by positivity
  rw [div_le_one hden]
  have hsq : 0 ≤ (1 - r) ^ 2 := sq_nonneg (1 - r)
  linarith

/-- Uniform relative-area guarantee for the geometric support grid `geomSupportGrid lMin r k`: for
every `(lx, ly)` with `lMin ≤ lx ≤ lMin * r ^ k` satisfying
`IsAreaOuterApprox a (geomSupportGrid lMin r k) lx ly`, the area satisfies
`(4 * r / (1 + r) ^ 2) * a ≤ 4 * lx * ly`. -/
theorem isAreaOuterApprox_geomSupportGrid_area_bound {a lMin r lx ly : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hlMin : 0 < lMin) (hr : 1 ≤ r) (hxMin : lMin ≤ lx)
    (hxMax : lx ≤ lMin * r ^ k)
    (happrox : IsAreaOuterApprox a (geomSupportGrid lMin r k) lx ly) :
    (4 * r / (1 + r) ^ 2) * a ≤ 4 * lx * ly := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rcases k with _ | m
  · have hlx_eq : lx = lMin := le_antisymm (by simpa using hxMax) hxMin
    subst hlx_eq
    have hcut0 : AreaTangentCut a lx lx ly := by
      simpa [geomSupportGrid_apply] using happrox.2.2 0
    have hexact : a ≤ 4 * lx * ly := (areaTangentCut_self_iff hlMin).mp hcut0
    have hfac : (4 * r / (1 + r) ^ 2) * a ≤ 1 * a :=
      mul_le_mul_of_nonneg_right (geom_factor_le_one hrpos.le) ha
    linarith
  · have hg0 : geomSupportGrid lMin r (m + 1) 0 ≤ lx := by
      simpa only [geomSupportGrid_zero] using hxMin
    have hgl : lx ≤ geomSupportGrid lMin r (m + 1) (Fin.last (m + 1)) := by
      simpa only [geomSupportGrid_last] using hxMax
    obtain ⟨i, hi1, hi2⟩ := exists_fin_bracket m (geomSupportGrid lMin r (m + 1)) hg0 hgl
    set x1 := geomSupportGrid lMin r (m + 1) i.castSucc
    set x2 := geomSupportGrid lMin r (m + 1) i.succ
    have hx1_pos : 0 < x1 := geomSupportGrid_pos hlMin hrpos (m + 1) i.castSucc
    have hx2_eq : x2 = x1 * r := geomSupportGrid_succ lMin r (m + 1) i
    have htwo := areaTangentCut_two_point_bound ha hx1_pos hi1 hi2
      (happrox.2.2 i.castSucc) (happrox.2.2 i.succ)
    have hratio : 4 * x1 * x2 / (x1 + x2) ^ 2 = 4 * r / (1 + r) ^ 2 := by
      rw [hx2_eq]
      have hden : 1 + r ≠ 0 := by linarith
      field_simp [hx1_pos.ne', hden]
    rwa [hratio] at htwo

/-- Worst-case area guarantee for the uniform arithmetic support grid
`unifSupportGrid lMin lMax k` (`0 < k`): the worst-case subinterval ratio occurs on the leftmost
subinterval `[lMin, lMin + (lMax - lMin) / k]`, yielding
`(4 * lMin * (lMin + δ) / (2 * lMin + δ) ^ 2) * a ≤ 4 * lx * ly` with `δ = (lMax - lMin) / k`. -/
theorem isAreaOuterApprox_unifSupportGrid_area_bound {a lMin lMax lx ly : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hlMin : 0 < lMin) (hl : lMin ≤ lMax) (hk : 0 < k)
    (hxMin : lMin ≤ lx) (hxMax : lx ≤ lMax)
    (happrox : IsAreaOuterApprox a (unifSupportGrid lMin lMax k) lx ly) :
    (4 * lMin * (lMin + (lMax - lMin) / (k : ℝ)) /
        (2 * lMin + (lMax - lMin) / (k : ℝ)) ^ 2) * a ≤ 4 * lx * ly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hg0 : unifSupportGrid lMin lMax (m + 1) 0 ≤ lx := by
    simpa only [unifSupportGrid_zero] using hxMin
  have hgl : lx ≤ unifSupportGrid lMin lMax (m + 1) (Fin.last (m + 1)) := by
    simpa only [unifSupportGrid_last lMin lMax hk] using hxMax
  obtain ⟨i, hi1, hi2⟩ := exists_fin_bracket m (unifSupportGrid lMin lMax (m + 1)) hg0 hgl
  set δ : ℝ := (lMax - lMin) / ((m + 1 : ℕ) : ℝ)
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hl) (Nat.cast_nonneg (m + 1))
  set x1 := unifSupportGrid lMin lMax (m + 1) i.castSucc
  set x2 := unifSupportGrid lMin lMax (m + 1) i.succ
  have hx1_ge : lMin ≤ x1 := by
    simpa only [unifSupportGrid_zero] using
      unifSupportGrid_mono hl (m + 1) (Fin.zero_le i.castSucc)
  have hx1_pos : 0 < x1 := lt_of_lt_of_le hlMin hx1_ge
  have hx2_eq : x2 = x1 + δ := unifSupportGrid_succ lMin lMax hk i
  have htwo := areaTangentCut_two_point_bound ha hx1_pos hi1 hi2
    (happrox.2.2 i.castSucc) (happrox.2.2 i.succ)
  have hden1 : 0 < (2 * lMin + δ) ^ 2 := by positivity
  have hden2 : 0 < (2 * x1 + δ) ^ 2 := by positivity
  have hmon : 4 * lMin * (lMin + δ) / (2 * lMin + δ) ^ 2 ≤
      4 * x1 * x2 / (x1 + x2) ^ 2 := by
    have hsum_eq : x1 + x2 = 2 * x1 + δ := by rw [hx2_eq]; ring
    rw [hsum_eq, hx2_eq, div_le_div_iff₀ hden1 hden2]
    have hdiff : 0 ≤ 4 * δ ^ 2 * (x1 - lMin) * (x1 + lMin + δ) :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx1_ge)) (by linarith)
    linarith [show 4 * x1 * (x1 + δ) * (2 * lMin + δ) ^ 2 -
        4 * lMin * (lMin + δ) * (2 * x1 + δ) ^ 2 =
        4 * δ ^ 2 * (x1 - lMin) * (x1 + lMin + δ) by ring]
  exact (mul_le_mul_of_nonneg_right hmon ha).trans htwo

/-- Refining the uniform grid count `0 < k₁ ≤ k₂` monotonically tightens the worst-case uniform
grid approximation factor toward `1`. -/
theorem unif_factor_mono_grid {lMin lMax : ℝ} {k₁ k₂ : ℕ}
    (hlMin : 0 < lMin) (hl : lMin ≤ lMax) (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) :
    4 * lMin * (lMin + (lMax - lMin) / (k₁ : ℝ)) /
        (2 * lMin + (lMax - lMin) / (k₁ : ℝ)) ^ 2 ≤
      4 * lMin * (lMin + (lMax - lMin) / (k₂ : ℝ)) /
        (2 * lMin + (lMax - lMin) / (k₂ : ℝ)) ^ 2 := by
  set δ₁ : ℝ := (lMax - lMin) / (k₁ : ℝ)
  set δ₂ : ℝ := (lMax - lMin) / (k₂ : ℝ)
  have hsub : 0 ≤ lMax - lMin := sub_nonneg.mpr hl
  have hδ₂ : 0 ≤ δ₂ := div_nonneg hsub (Nat.cast_nonneg k₂)
  have hδ_le : δ₂ ≤ δ₁ :=
    div_le_div_of_nonneg_left hsub (Nat.cast_pos.mpr hk₁) (Nat.cast_le.mpr hk)
  have hden₁ : 0 < (2 * lMin + δ₁) ^ 2 := by positivity
  have hden₂ : 0 < (2 * lMin + δ₂) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden₁ hden₂]
  have hdiff : 0 ≤ 4 * lMin * (δ₁ - δ₂) * (lMin * (δ₁ + δ₂) + δ₁ * δ₂) := by
    have h1 : 0 ≤ 4 * lMin := by positivity
    have h2 : 0 ≤ δ₁ - δ₂ := sub_nonneg.mpr hδ_le
    have h3 : 0 ≤ lMin * (δ₁ + δ₂) + δ₁ * δ₂ := by
      have hδ₁ : 0 ≤ δ₁ := hδ₂.trans hδ_le
      positivity
    exact mul_nonneg (mul_nonneg h1 h2) h3
  linarith [show 4 * lMin * (lMin + δ₂) * (2 * lMin + δ₁) ^ 2 -
      4 * lMin * (lMin + δ₁) * (2 * lMin + δ₂) ^ 2 =
      4 * lMin * (δ₁ - δ₂) * (lMin * (δ₁ + δ₂) + δ₁ * δ₂) by ring]

/-- Hyperbolic-tangent upper bound `(exp t - 1) / (exp t + 1) ≤ t / 2` for `0 ≤ t`. -/
private lemma exp_sub_one_div_exp_add_one_le_half {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp t - 1) / (Real.exp t + 1) ≤ t / 2 := by
  let g : ℝ → ℝ := fun u ↦ u * (Real.exp u + 1) - 2 * (Real.exp u - 1)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g ((u - 1) * Real.exp u + 1) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ ↦ x * (Real.exp x + 1))
        (1 * (Real.exp u + 1) + u * Real.exp u) u :=
      (hasDerivAt_id u).mul ((Real.hasDerivAt_exp u).add_const 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (Real.exp x - 1)) (2 * Real.exp u) u :=
      ((Real.hasDerivAt_exp u).sub_const 1).const_mul 2
    convert h1.sub h2 using 1
    ring
  have hg_diff : Differentiable ℝ g := fun u ↦ (hg_deriv u).differentiableAt
  have hg_mono : Monotone g := by
    refine monotone_of_deriv_nonneg hg_diff fun u ↦ ?_
    rw [(hg_deriv u).deriv]
    have hexp : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp
    linarith
  have hg0 : 0 ≤ g t := by
    have h0 : g 0 = 0 := by simp [g]
    exact h0 ▸ hg_mono ht
  have hden : 0 < Real.exp t + 1 := by linarith [Real.exp_pos t]
  rw [div_le_div_iff₀ hden zero_lt_two]
  dsimp [g] at hg0
  linarith

/-- Explicit quadratic $O(1 / k ^ 2)$ relative-error convergence of the $(k + 1)$-point geometric
support grid spanning `[lMin, lMax]` (`r_k = (lMax / lMin) ^ (1 / k)`). -/
theorem isAreaOuterApprox_geomSupportGrid_quad_rate {a lMin lMax lx ly : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hlMin : 0 < lMin) (hl : lMin ≤ lMax) (hk : 0 < k)
    (hxMin : lMin ≤ lx) (hxMax : lx ≤ lMax)
    (happrox : IsAreaOuterApprox a
      (geomSupportGrid lMin ((lMax / lMin) ^ (1 / (k : ℝ))) k) lx ly) :
    (1 - (Real.log (lMax / lMin)) ^ 2 / (4 * (k : ℝ) ^ 2)) * a ≤ 4 * lx * ly := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hratio_ge : 1 ≤ lMax / lMin := (one_le_div hlMin).mpr hl
  have hratio_pos : 0 < lMax / lMin := lt_of_lt_of_le zero_lt_one hratio_ge
  set r : ℝ := (lMax / lMin) ^ (1 / (k : ℝ))
  have hr_ge : 1 ≤ r := Real.one_le_rpow hratio_ge (by positivity)
  have hrk : lMin * r ^ k = lMax := by
    have hpow : r ^ k = lMax / lMin := by
      rw [← Real.rpow_natCast r k, ← Real.rpow_mul hratio_pos.le,
        one_div_mul_cancel hkR.ne', Real.rpow_one]
    rw [hpow, mul_div_cancel₀ _ hlMin.ne']
  have hgeom := isAreaOuterApprox_geomSupportGrid_area_bound ha hlMin hr_ge hxMin
    (hxMax.trans_eq hrk.symm) happrox
  set t : ℝ := Real.log (lMax / lMin) / (k : ℝ)
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hratio_ge) hkR.le
  have hr_exp : r = Real.exp t := by
    dsimp [r, t]
    rw [Real.rpow_def_of_pos hratio_pos, mul_one_div]
  have htanh : (r - 1) / (1 + r) ≤ t / 2 := by
    rw [hr_exp, add_comm 1 (Real.exp t)]
    exact exp_sub_one_div_exp_add_one_le_half ht
  have htanh_nn : 0 ≤ (r - 1) / (1 + r) := div_nonneg (by linarith) (by linarith)
  have hsq : ((r - 1) / (1 + r)) ^ 2 ≤ (t / 2) ^ 2 :=
    pow_le_pow_left₀ htanh_nn htanh 2
  have hid1 : 4 * r / (1 + r) ^ 2 = 1 - ((r - 1) / (1 + r)) ^ 2 := by
    have hden : 1 + r ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hid2 : (t / 2) ^ 2 = (Real.log (lMax / lMin)) ^ 2 / (4 * (k : ℝ) ^ 2) := by
    dsimp [t]
    field_simp [hkR.ne']
    ring
  have hfac : 1 - (Real.log (lMax / lMin)) ^ 2 / (4 * (k : ℝ) ^ 2) ≤ 4 * r / (1 + r) ^ 2 := by
    rw [hid1, ← hid2]
    linarith
  exact (mul_le_mul_of_nonneg_right hfac ha).trans hgeom

/-- Explicit quadratic $O(1 / k ^ 2)$ relative-error convergence of the $(k + 1)$-point uniform
support grid spanning `[lMin, lMax]`. -/
theorem isAreaOuterApprox_unifSupportGrid_quad_rate {a lMin lMax lx ly : ℝ} {k : ℕ}
    (ha : 0 ≤ a) (hlMin : 0 < lMin) (hl : lMin ≤ lMax) (hk : 0 < k)
    (hxMin : lMin ≤ lx) (hxMax : lx ≤ lMax)
    (happrox : IsAreaOuterApprox a (unifSupportGrid lMin lMax k) lx ly) :
    (1 - (lMax - lMin) ^ 2 / (4 * lMin ^ 2 * (k : ℝ) ^ 2)) * a ≤ 4 * lx * ly := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hunif := isAreaOuterApprox_unifSupportGrid_area_bound ha hlMin hl hk hxMin hxMax happrox
  set δ : ℝ := (lMax - lMin) / (k : ℝ)
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hl) hkR.le
  have hden_le : (2 * lMin) ^ 2 ≤ (2 * lMin + δ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hfrac : δ ^ 2 / (2 * lMin + δ) ^ 2 ≤ δ ^ 2 / (2 * lMin) ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) hden_le
  have hid1 : 4 * lMin * (lMin + δ) / (2 * lMin + δ) ^ 2 = 1 - δ ^ 2 / (2 * lMin + δ) ^ 2 := by
    have hden : 2 * lMin + δ ≠ 0 := by linarith
    field_simp [hden]
    ring
  have hid2 : δ ^ 2 / (2 * lMin) ^ 2 = (lMax - lMin) ^ 2 / (4 * lMin ^ 2 * (k : ℝ) ^ 2) := by
    dsimp [δ]
    field_simp [hlMin.ne', hkR.ne']
    ring
  have hfac : 1 - (lMax - lMin) ^ 2 / (4 * lMin ^ 2 * (k : ℝ) ^ 2) ≤
      4 * lMin * (lMin + δ) / (2 * lMin + δ) ^ 2 := by
    rw [hid1, ← hid2]
    linarith
  exact (mul_le_mul_of_nonneg_right hfac ha).trans hunif

end QuantitativeBounds

/-! ### 5. Strict relaxation gaps and concrete `Fin 3` witnesses -/

section Witnesses

/-- Strict polyhedral relaxation gap off support points: for `0 < a`, `0 < lx`, and any finite
positive support family `support : Fin (m + 1) → ℝ` missing `lx` (`∀ p, support p ≠ lx`), there
exists `ly ≥ 0` satisfying `IsAreaOuterApprox a support lx ly` with strict area shortfall
`4 * lx * ly < a`. -/
theorem exists_strict_area_gap_of_forall_ne {m : ℕ} {a lx : ℝ} {support : Fin (m + 1) → ℝ}
    (ha : 0 < a) (hlx : 0 < lx) (hpos : ∀ p, 0 < support p) (hne : ∀ p, support p ≠ lx) :
    ∃ ly ≥ 0, IsAreaOuterApprox a support lx ly ∧ 4 * lx * ly < a := by
  let cutVal : Fin (m + 1) → ℝ :=
    fun p ↦ max 0 (a * (2 * support p - lx) / (4 * support p ^ 2))
  let ly : ℝ := Finset.univ.sup' Finset.univ_nonempty cutVal
  have hly0 : 0 ≤ ly :=
    (le_max_left 0 _).trans (Finset.le_sup' cutVal (Finset.mem_univ (0 : Fin (m + 1))))
  refine ⟨ly, hly0, ⟨hlx.le, hly0, fun p ↦ ?_⟩, ?_⟩
  · have hp : 0 < support p := hpos p
    rw [areaTangentCut_iff_div_le hp]
    exact (le_max_right 0 _).trans (Finset.le_sup' cutVal (Finset.mem_univ p))
  · have hlt_div : ly < a / (4 * lx) := by
      rw [Finset.sup'_lt_iff]
      intro p _
      apply max_lt (div_pos ha (by positivity))
      have hp : 0 < support p := hpos p
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsq : 0 < (support p - lx) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (hne p))
      have hgap : 0 < 4 * a * (support p - lx) ^ 2 := by positivity
      linarith [show a * (4 * support p ^ 2) - a * (2 * support p - lx) * (4 * lx) =
          4 * a * (support p - lx) ^ 2 by ring]
    exact (lt_div_iff₀' (by positivity)).mp hlt_div

/-- Necessary and sufficient condition for a strict area gap at `0 < lx` under a finite positive
support family `support : Fin (m + 1) → ℝ` with `0 < a`: a strict gap exists if and only if `lx`
misses every support point (`∀ p, support p ≠ lx`). -/
theorem exists_strict_area_gap_iff_forall_ne {m : ℕ} {a lx : ℝ} {support : Fin (m + 1) → ℝ}
    (ha : 0 < a) (hlx : 0 < lx) (hpos : ∀ p, 0 < support p) :
    (∃ ly ≥ 0, IsAreaOuterApprox a support lx ly ∧ 4 * lx * ly < a) ↔
      ∀ p, support p ≠ lx := by
  constructor
  · rintro ⟨ly, _, happrox, hgap⟩ p hp
    subst hp
    have hexact : a ≤ 4 * support p * ly :=
      (areaTangentCut_self_iff (hpos p)).mp (happrox.2.2 p)
    linarith
  · exact exists_strict_area_gap_of_forall_ne ha hlx hpos

/-- Strict polyhedral relaxation gap off any finite support set `S₀ : Finset ℝ`: for `0 < a`
and `0 < lx` with `lx ∉ S₀`, there exists `ly ≥ 0` satisfying
`IsAreaOuterApprox a (Subtype.val : S₀ → ℝ) lx ly` with strict area shortfall `4 * lx * ly < a`.
-/
theorem exists_strict_area_gap_finset {a lx : ℝ} (S₀ : Finset ℝ)
    (ha : 0 < a) (hlx : 0 < lx) (hne : lx ∉ S₀) :
    ∃ ly ≥ 0, IsAreaOuterApprox a (Subtype.val : S₀ → ℝ) lx ly ∧ 4 * lx * ly < a := by
  classical
  let Spos : Finset ℝ := S₀.filter (0 < ·)
  by_cases hS : Spos.Nonempty
  · let cutVal : ℝ → ℝ := fun xbar ↦ max 0 (a * (2 * xbar - lx) / (4 * xbar ^ 2))
    let ly : ℝ := Spos.sup' hS cutVal
    have hly0 : 0 ≤ ly := (le_max_left 0 _).trans (Finset.le_sup' cutVal hS.choose_spec)
    refine ⟨ly, hly0, ⟨hlx.le, hly0, fun p ↦ ?_⟩, ?_⟩
    · by_cases hp : 0 < p.val
      · have hpS : p.val ∈ Spos := Finset.mem_filter.mpr ⟨p.2, hp⟩
        rw [areaTangentCut_iff_div_le hp]
        exact (le_max_right 0 _).trans (Finset.le_sup' cutVal hpS)
      · rw [areaTangentCut_iff]
        have hp_le : p.val ≤ 0 := not_lt.mp hp
        have h1 : 2 * a * p.val ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hp_le
        have h2 : 0 ≤ a * lx + 4 * p.val ^ 2 * ly := by positivity
        linarith
    · have hlt_div : ly < a / (4 * lx) := by
        dsimp only [ly]
        rw [Finset.sup'_lt_iff]
        intro xbar hxbar
        have hxpos : 0 < xbar := (Finset.mem_filter.mp hxbar).2
        have hxmem : xbar ∈ S₀ := (Finset.mem_filter.mp hxbar).1
        have hxne : xbar ≠ lx := fun heq ↦ hne (heq ▸ hxmem)
        apply max_lt (div_pos ha (by positivity))
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hsq : 0 < (xbar - lx) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxne)
        have hgap : 0 < 4 * a * (xbar - lx) ^ 2 := by positivity
        linarith [show a * (4 * xbar ^ 2) - a * (2 * xbar - lx) * (4 * lx) =
            4 * a * (xbar - lx) ^ 2 by ring]
      exact (lt_div_iff₀' (by positivity)).mp hlt_div
  · refine ⟨0, le_rfl, ⟨hlx.le, le_rfl, fun p ↦ ?_⟩, by linarith⟩
    rw [areaTangentCut_iff]
    have hp_le : p.val ≤ 0 := by
      by_contra hlt
      exact hS ⟨p.val, Finset.mem_filter.mpr ⟨p.2, not_le.mp hlt⟩⟩
    have h1 : 2 * a * p.val ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hp_le
    have h2 : 0 ≤ a * lx + 4 * p.val ^ 2 * (0 : ℝ) := by positivity
    linarith

private lemma exists_mem_Ioo_notMem_finset {lMin lMax : ℝ} (hl : lMin < lMax) (S₀ : Finset ℝ) :
    ∃ lx ∈ Set.Ioo lMin lMax, lx ∉ S₀ := by
  classical
  let Sgt : Finset ℝ := S₀.filter (fun x ↦ lMin < x)
  by_cases hS : Sgt.Nonempty
  · let m : ℝ := Sgt.min' hS
    have hm_gt : lMin < m := (Finset.mem_filter.mp (Finset.min'_mem Sgt hS)).2
    have hm_le : lMin < min lMax m := lt_min hl hm_gt
    let lx : ℝ := (lMin + min lMax m) / 2
    refine ⟨lx, ⟨by dsimp [lx]; linarith,
      (by dsimp [lx]; linarith : lx < min lMax m).trans_le (min_le_left _ _)⟩, ?_⟩
    intro hmem
    have hlx_gt : lMin < lx := by dsimp [lx]; linarith
    have hm_le_lx : m ≤ lx := Finset.min'_le Sgt lx (Finset.mem_filter.mpr ⟨hmem, hlx_gt⟩)
    have hlx_lt_m : lx < m :=
      (by dsimp [lx]; linarith : lx < min lMax m).trans_le (min_le_right _ _)
    linarith
  · let lx : ℝ := (lMin + lMax) / 2
    refine ⟨lx, ⟨by dsimp [lx]; linarith, by dsimp [lx]; linarith⟩, ?_⟩
    intro hmem
    have hlx_gt : lMin < lx := by dsimp [lx]; linarith
    exact hS ⟨lx, Finset.mem_filter.mpr ⟨hmem, hlx_gt⟩⟩

/-- For every `0 < a`, every finite support set `S₀ : Finset ℝ`, and every nondegenerate
positive interval `0 < lMin < lMax`, the exact hyperbolic area region restricted to
`Set.Icc lMin lMax ×ˢ Set.Ici 0` is a strict subset of the polyhedral outer approximation
generated by `S₀` restricted to the same box. -/
theorem hyperbolicArea_ssubset_areaOuterApprox_Icc_finset {a lMin lMax : ℝ} (ha : 0 < a)
    (hlMin : 0 < lMin) (hl : lMin < lMax) (S₀ : Finset ℝ) :
    {p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2} ∩ (Set.Icc lMin lMax ×ˢ Set.Ici (0 : ℝ)) ⊂
      {p : ℝ × ℝ | IsAreaOuterApprox a (Subtype.val : S₀ → ℝ) p.1 p.2} ∩
        (Set.Icc lMin lMax ×ˢ Set.Ici (0 : ℝ)) := by
  refine ⟨fun p hp ↦ ⟨hp.1.isAreaOuterApprox ha.le, hp.2⟩, ?_⟩
  intro hsub
  obtain ⟨lx, ⟨hlx_gt, hlx_lt⟩, hlx_notMem⟩ := exists_mem_Ioo_notMem_finset hl S₀
  have hlx_pos : 0 < lx := lt_trans hlMin hlx_gt
  obtain ⟨ly, hly0, happrox, hgap⟩ := exists_strict_area_gap_finset S₀ ha hlx_pos hlx_notMem
  have hmem : (lx, ly) ∈
      {p : ℝ × ℝ | IsAreaOuterApprox a (Subtype.val : S₀ → ℝ) p.1 p.2} ∩
        (Set.Icc lMin lMax ×ˢ Set.Ici (0 : ℝ)) :=
    ⟨happrox, ⟨⟨hlx_gt.le, hlx_lt.le⟩, hly0⟩⟩
  have hexact : IsHyperbolicArea a lx ly := (hsub hmem).1
  linarith [hexact.2.2]

/-- For every `0 < a` and every finite support set `S₀ : Finset ℝ`, the exact hyperbolic area
region is a strict subset of the polyhedral outer approximation generated by `S₀`. -/
theorem hyperbolicArea_ssubset_areaOuterApprox_finset {a : ℝ} (ha : 0 < a) (S₀ : Finset ℝ) :
    {p : ℝ × ℝ | IsHyperbolicArea a p.1 p.2} ⊂
      {p : ℝ × ℝ | IsAreaOuterApprox a (Subtype.val : S₀ → ℝ) p.1 p.2} := by
  refine ⟨fun p hp ↦ hp.isAreaOuterApprox ha.le, ?_⟩
  intro hsub
  have hss := hyperbolicArea_ssubset_areaOuterApprox_Icc_finset ha zero_lt_one one_lt_two S₀
  obtain ⟨p, hp_rhs, hp_not_lhs⟩ := Set.exists_of_ssubset hss
  exact hp_not_lhs ⟨hsub hp_rhs.1, hp_rhs.2⟩

/-- Concrete `Fin 3` geometric-grid witness (`a = 4`, `support = geomSupportGrid 1 2 2` spanning
`[1, 4]` with values `(1, 2, 4)`):
1. All three boundary tangency points `(1, 1)`, `(2, 1 / 2)`, and `(4, 1 / 4)` satisfy
   `IsHyperbolicArea 4` and `IsAreaOuterApprox 4 (geomSupportGrid 1 2 2)`, with tangent equality at
   `lx = 2` and zero relaxation gap
   (`∀ ly, IsAreaOuterApprox 4 support 2 ly → IsHyperbolicArea 4 2 ly`).
2. Both harmonic-mean vertices `(4 / 3, 2 / 3)` on `[1, 2]` and `(8 / 3, 1 / 3)` on `[2, 4]`
   satisfy `IsAreaOuterApprox 4 (geomSupportGrid 1 2 2)`, violate `IsHyperbolicArea 4`, and attain
   the exact worst-case geometric-grid bound
   `4 * lx * ly = 32 / 9 = (4 * 2 / (1 + 2) ^ 2) * 4 < 4`. -/
private theorem hyperbolicArea_fin3_witnesses :
    let support := geomSupportGrid 1 2 2
    IsHyperbolicArea 4 1 1 ∧
      IsHyperbolicArea 4 2 (1 / 2) ∧
      IsHyperbolicArea 4 4 (1 / 4) ∧
      IsAreaOuterApprox 4 support 2 (1 / 2) ∧
      4 * 2 + 4 * support 1 ^ 2 * (1 / 2) = 2 * 4 * support 1 ∧
      (∀ ly : ℝ, IsAreaOuterApprox 4 support 2 ly → IsHyperbolicArea 4 2 ly) ∧
      IsAreaOuterApprox 4 support (4 / 3) (2 / 3) ∧
      ¬ IsHyperbolicArea 4 (4 / 3) (2 / 3) ∧
      IsAreaOuterApprox 4 support (8 / 3) (1 / 3) ∧
      ¬ IsHyperbolicArea 4 (8 / 3) (1 / 3) ∧
      4 * (4 / 3 : ℝ) * (2 / 3) = (4 * 2 / (1 + 2) ^ 2) * 4 ∧
      4 * (8 / 3 : ℝ) * (1 / 3) = (4 * 2 / (1 + 2) ^ 2) * 4 ∧
      4 * (4 / 3 : ℝ) * (2 / 3) < 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [isHyperbolicArea_iff]; norm_num
  · rw [isHyperbolicArea_iff]; norm_num
  · rw [isHyperbolicArea_iff]; norm_num
  · rw [isAreaOuterApprox_iff]
    refine ⟨by norm_num, by norm_num, fun p ↦ ?_⟩
    fin_cases p <;> simp [geomSupportGrid_apply, areaTangentCut_iff] <;> norm_num
  · simp [geomSupportGrid_apply]; norm_num
  · intro ly h
    have hexact : geomSupportGrid 1 2 2 (1 : Fin 3) = 2 := by
      simp [geomSupportGrid_apply]
    have hcut := h.2.2 1
    rw [hexact] at hcut
    exact ⟨by norm_num, h.2.1, (areaTangentCut_self_iff (by norm_num)).mp hcut⟩
  · rw [isAreaOuterApprox_iff]
    refine ⟨by norm_num, by norm_num, fun p ↦ ?_⟩
    fin_cases p <;> simp [geomSupportGrid_apply, areaTangentCut_iff] <;> norm_num
  · rw [isHyperbolicArea_iff]; norm_num
  · rw [isAreaOuterApprox_iff]
    refine ⟨by norm_num, by norm_num, fun p ↦ ?_⟩
    fin_cases p <;> simp [geomSupportGrid_apply, areaTangentCut_iff] <;> norm_num
  · rw [isHyperbolicArea_iff]; norm_num

/-- Concrete `Fin 3` uniform-grid sharpness witness (`a = 4`, `support = unifSupportGrid 1 4 2`
spanning `[1, 4]` with values `(1, 5 / 2, 4)` and step `3 / 2`): at the leftmost harmonic-mean
vertex `(10 / 7, 4 / 7)`, `IsAreaOuterApprox 4 (unifSupportGrid 1 4 2)` holds while
`4 * (10 / 7) * (4 / 7) = 160 / 49 < 32 / 9 < 4` attains the exact uniform-grid lower bound,
demonstrating that 3-point geometric spacing strictly dominates 3-point uniform spacing on
`[1, 4]`. -/
private theorem unifSupportGrid_fin3_witness :
    let support := unifSupportGrid 1 4 2
    IsAreaOuterApprox 4 support (10 / 7) (4 / 7) ∧
      ¬ IsHyperbolicArea 4 (10 / 7) (4 / 7) ∧
      IsAreaOuterApprox 4 support (40 / 13) (4 / 13) ∧
      ¬ IsHyperbolicArea 4 (40 / 13) (4 / 13) ∧
      4 * (10 / 7 : ℝ) * (4 / 7) =
        (4 * 1 * (1 + (4 - 1) / (2 : ℝ)) / (2 * 1 + (4 - 1) / (2 : ℝ)) ^ 2) * 4 ∧
      4 * (10 / 7 : ℝ) * (4 / 7) < 32 / 9 ∧
      (32 / 9 : ℝ) < 4 * (40 / 13) * (4 / 13) ∧
      4 * (40 / 13 : ℝ) * (4 / 13) < 4 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [isAreaOuterApprox_iff]
    refine ⟨by norm_num, by norm_num, fun p ↦ ?_⟩
    fin_cases p <;> simp [unifSupportGrid_apply, areaTangentCut_iff] <;> norm_num
  · rw [isHyperbolicArea_iff]; norm_num
  · rw [isAreaOuterApprox_iff]
    refine ⟨by norm_num, by norm_num, fun p ↦ ?_⟩
    fin_cases p <;> simp [unifSupportGrid_apply, areaTangentCut_iff] <;> norm_num
  · rw [isHyperbolicArea_iff]; norm_num

end Witnesses

end PaperLib.Optimization.HyperbolicArea
