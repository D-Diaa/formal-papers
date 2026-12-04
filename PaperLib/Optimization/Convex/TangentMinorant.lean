module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# First-Order Tangent Minorants, Hypograph Inner Approximations, and Alternating Ascent

Reusable convex-analytic foundations under standard Lean axioms for first-order supporting-tangent
minorants, hypograph inner approximations, and alternating two-block monotone convergence on real
normed and inner product spaces:

1. **First-order supporting-tangent bounds (`ConvexOn`, `ConcaveOn`)**:
   - `ConvexOn.add_mul_le_of_hasDerivAt` and `ConcaveOn.le_add_mul_of_hasDerivAt`: scalar
     first-order supporting-tangent bounds on arbitrary convex subsets of `ℝ`.
   - `ConvexOn.add_fderiv_le_of_hasFDerivAt`, `ConvexOn.add_inner_le_of_mem_of_hasFDerivAt`, and
     `ConcaveOn.le_add_inner_of_mem_of_hasFDerivAt`: Fréchet and inner-product supporting-hyperplane
     bounds on arbitrary convex subsets of real normed and inner product spaces.
2. **Elementary convex/concave building blocks and affine minorants (`Optimization`)**:
   - Rate-saturation concave utility `u ↦ 1 - (1 + u)⁻¹` on `[0, ∞)`: monotonicity
     (`Optimization.monotoneOn_one_sub_inv_one_add`,
     `Optimization.strictMonoOn_one_sub_inv_one_add`), strict and weak concavity
     (`Optimization.strictConcaveOn_one_sub_inv_one_add`,
     `Optimization.concaveOn_one_sub_inv_one_add`), and tangent upper bound
     (`Optimization.one_sub_inv_one_add_le_tangent`).
   - Exponential-affine composition `θ ↦ Real.exp (a * θ + b)`: global convexity
     (`Optimization.convexOn_exp_affine`) and first-order affine minorant
     `Optimization.expAffineTaylor` (`Optimization.expAffineTaylor_le_exp`).
   - Inverse-argument arctangent extension `Optimization.invArctanExt` extending
     `r ↦ Real.arctan (H / r)` continuously to `r = 0` with value `π / 2`: convexity on `(0, ∞)`
     via second derivative (`Optimization.convexOn_arctan_div_Ioi`), right-limit continuity at `0`
     (`Optimization.tendsto_arctan_div_nhdsGT_zero`, `Optimization.continuousOn_invArctanExt_Ici`),
     strict and weak convexity on `[0, ∞)` (`Optimization.strictConvexOn_invArctanExt_Ici`,
     `Optimization.convexOn_invArctanExt_Ici`), antitonicity
     (`Optimization.antitoneOn_invArctanExt_Ici`, `Optimization.strictAntiOn_invArctanExt_Ici`),
     and first-order Taylor minorant `Optimization.invArctanTaylor`
     (`Optimization.invArctanTaylor_le`, `Optimization.invArctanTaylor_le_arctan`).
   - Euclidean distance affine minorant `Optimization.normSubTaylor` and global lower bound
     (`Optimization.normSubTaylor_le`) via Fréchet gradient (`Optimization.hasFDerivAt_norm_sub`).
3. **Hypograph inner approximations, sublevel outer relaxations, and alternating convergence**:
   - Convexity of hypographs of concave and affine minorants
     (`Optimization.convex_hypograph_minorant`, `Optimization.convex_hypographOn_minorant`,
     `Optimization.concaveOn_const_add_linear`, `Optimization.convex_hypograph_affine`,
     `Optimization.convex_hypograph_inner_minorant`), conservative hypograph inner inclusion
     (`Optimization.hypograph_minorant_subset`,
     `Optimization.convex_hypograph_tangent_innerApprox`),
     and dual sublevel outer inclusion (`Optimization.sublevel_minorant_subset`).
   - Monotone convergence of bounded alternating two-block ascent and descent sequences
     (`Optimization.alternatingBlock_monotone`, `Optimization.alternatingBlock_monotone_tendsto`,
     `Optimization.alternatingBlock_antitone_tendsto`).
4. **Non-vacuity and sharpness witnesses**:
   - Concrete witnesses verifying all inequalities (`Optimization.taylor_lower_bound_witness`,
     `Optimization.one_sub_inv_one_add_witness`, `Optimization.expAffineTaylor_witness`,
     `Optimization.invArctanTaylor_witness`, `Optimization.normSubTaylor_witness`,
     `Optimization.alternatingBlock_witness`), plus a strict sublevel relaxation sharpness witness
     (`Optimization.normSubTaylor_sublevel_ssubset_witness`) demonstrating that replacing a convex
     norm sublevel `{v | ‖v - u‖ ≤ r}` by its affine minorant sublevel
     `{v | normSubTaylor u v₀ v ≤ r}` strictly enlarges rather than inner-approximates the set.

## Main declarations

- `ConvexOn.add_mul_le_of_hasDerivAt`, `ConcaveOn.le_add_mul_of_hasDerivAt`,
  `ConvexOn.add_fderiv_le_of_hasFDerivAt`, `ConvexOn.add_inner_le_of_mem_of_hasFDerivAt`,
  `ConcaveOn.le_add_inner_of_mem_of_hasFDerivAt`.
- `Optimization.monotoneOn_one_sub_inv_one_add`, `Optimization.strictMonoOn_one_sub_inv_one_add`,
  `Optimization.hasDerivAt_one_sub_inv_one_add`, `Optimization.strictConcaveOn_one_sub_inv_one_add`,
  `Optimization.concaveOn_one_sub_inv_one_add`, `Optimization.one_sub_inv_one_add_le_tangent`.
- `Optimization.convexOn_exp_affine`, `Optimization.expAffineTaylor`,
  `Optimization.expAffineTaylor_def`, `Optimization.expAffineTaylor_self`,
  `Optimization.hasDerivAt_exp_affine`, `Optimization.expAffineTaylor_le_exp`.
- `Optimization.invArctanExt`, `Optimization.invArctanExt_def`,
  `Optimization.invArctanExt_of_ne_zero`, `Optimization.invArctanExt_of_pos`,
  `Optimization.invArctanExt_zero_of_pos`, `Optimization.invArctanExt_zero_of_nonpos`,
  `Optimization.hasDerivAt_arctan_div`, `Optimization.hasDerivAt_invArctanExt`,
  `Optimization.convexOn_arctan_div_Ioi`, `Optimization.tendsto_arctan_div_nhdsGT_zero`,
  `Optimization.continuousOn_invArctanExt_Ici`, `Optimization.strictConvexOn_invArctanExt_Ici`,
  `Optimization.convexOn_invArctanExt_Ici`, `Optimization.antitoneOn_invArctanExt_Ici`,
  `Optimization.strictAntiOn_invArctanExt_Ici`, `Optimization.invArctanTaylor`,
  `Optimization.invArctanTaylor_def`, `Optimization.invArctanTaylor_self`,
  `Optimization.invArctanTaylor_le`, `Optimization.invArctanTaylor_le_arctan`.
- `Optimization.normSubTaylor`, `Optimization.normSubTaylor_def`,
  `Optimization.normSubTaylor_self`, `Optimization.hasFDerivAt_norm_sub`,
  `Optimization.normSubTaylor_le`.
- `Optimization.convex_hypograph_minorant`, `Optimization.convex_hypographOn_minorant`,
  `Optimization.concaveOn_const_add_linear`, `Optimization.convex_hypograph_affine`,
  `Optimization.convex_hypograph_inner_minorant`, `Optimization.hypograph_minorant_subset`,
  `Optimization.sublevel_minorant_subset`, `Optimization.convex_hypograph_tangent_innerApprox`.
- `Optimization.alternatingBlock_monotone`, `Optimization.alternatingBlock_monotone_tendsto`,
  `Optimization.alternatingBlock_antitone_tendsto`.
- `Optimization.taylor_lower_bound_witness`, `Optimization.one_sub_inv_one_add_witness`,
  `Optimization.expAffineTaylor_witness`, `Optimization.invArctanTaylor_witness`,
  `Optimization.normSubTaylor_witness`, `Optimization.alternatingBlock_witness`,
  `Optimization.normSubTaylor_sublevel_ssubset_witness`.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

/-! ### 1. First-order Taylor lower bounds for convex functions -/

namespace ConvexOn

/-- A differentiable convex function on `s : Set ℝ` lies above its tangent line at `x ∈ s`
throughout `s`. -/
theorem add_mul_le_of_hasDerivAt {s : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f f' x) :
    f x + f' * (y - x) ≤ f y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := hf.le_slope_of_hasDerivAt hx hy hxy hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hslope
    linarith
  · simp
  · have hslope := hf.slope_le_of_hasDerivAt hy hx hyx hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hslope
    linarith

/-- A Fréchet-differentiable convex function on a convex subset `s` of a real normed space lies
above its tangent hyperplane at `x ∈ s` throughout `s`. -/
theorem add_fderiv_le_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x y : E}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hd : HasFDerivAt f f' x) :
    f x + f' (y - x) ≤ f y := by
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ AffineMap.lineMap x y) :=
    (hf.comp_affineMap (AffineMap.lineMap x y)).subset
      (fun t ht ↦ hf.1.lineMap_mem hx hy ht) (convex_Icc 0 1)
  have hd0 : HasFDerivAt f f' (AffineMap.lineMap x y (0 : ℝ)) := by
    simpa only [AffineMap.lineMap_apply_zero] using hd
  have hline : HasDerivAt (f ∘ AffineMap.lineMap x y) (f' (y - x)) (0 : ℝ) :=
    hd0.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have hle := hconv.add_mul_le_of_hasDerivAt
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hline
  simpa only [Function.comp_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, mul_one] using hle

/-- A differentiable convex function on a convex subset `s` of a real inner product space lies
above its inner-product tangent hyperplane at `x ∈ s` throughout `s`. -/
theorem add_inner_le_of_mem_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {f : E → ℝ} {x y g : E}
    (hf : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasFDerivAt f (innerSL ℝ g) x) :
    f x + inner ℝ g (y - x) ≤ f y := by
  simpa only [innerSL_apply_apply] using hf.add_fderiv_le_of_hasFDerivAt hx hy hd

end ConvexOn

namespace ConcaveOn

/-- A differentiable concave function on `s : Set ℝ` lies below its tangent line at `x ∈ s`
throughout `s`. -/
theorem le_add_mul_of_hasDerivAt {s : Set ℝ} {f : ℝ → ℝ} {x y f' : ℝ}
    (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hd : HasDerivAt f f' x) :
    f y ≤ f x + f' * (y - x) := by
  have hle := hf.neg.add_mul_le_of_hasDerivAt hx hy hd.neg
  simp only [Pi.neg_apply, neg_mul] at hle
  linarith

/-- A differentiable concave function on a convex subset `s` of a real inner product space lies
below its inner-product tangent hyperplane at `x ∈ s` throughout `s`. -/
theorem le_add_inner_of_mem_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Set E} {f : E → ℝ} {x y g : E}
    (hf : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hd : HasFDerivAt f (innerSL ℝ g) x) :
    f y ≤ f x + inner ℝ g (y - x) := by
  have hd' : HasFDerivAt (-f) (innerSL ℝ (-g)) x := by
    simpa only [map_neg] using hd.neg
  have hle := hf.neg.add_inner_le_of_mem_of_hasFDerivAt hx hy hd'
  simp only [Pi.neg_apply, inner_neg_left] at hle
  linarith

end ConcaveOn

namespace Optimization

/-! ### 2. Canonical elementary convex/concave building blocks & tangent minorants -/

section RateUtility

/-- The rate-saturation utility `u ↦ 1 - (1 + u)⁻¹` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_one_sub_inv_one_add :
    MonotoneOn (fun u : ℝ ↦ 1 - (1 + u)⁻¹) (Set.Ici 0) := by
  intro u hu v hv huv
  have hu_pos : 0 < 1 + u := by linarith [mem_Ici.mp hu]
  have hinv : (1 + v)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ hu_pos (by linarith)
  linarith

/-- The rate-saturation utility `u ↦ 1 - (1 + u)⁻¹` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_one_sub_inv_one_add :
    StrictMonoOn (fun u : ℝ ↦ 1 - (1 + u)⁻¹) (Set.Ici 0) := by
  intro u hu v hv huv
  have hu_pos : 0 < 1 + u := by linarith [mem_Ici.mp hu]
  have hinv : (1 + v)⁻¹ < (1 + u)⁻¹ := inv_strictAnti₀ hu_pos (by linarith)
  linarith

/-- Derivative of `u ↦ 1 - (1 + u)⁻¹` at any `u ≠ -1`. -/
theorem hasDerivAt_one_sub_inv_one_add {u : ℝ} (hu : u ≠ -1) :
    HasDerivAt (fun x : ℝ ↦ 1 - (1 + x)⁻¹) ((1 + u) ^ 2)⁻¹ u := by
  have h1u : 1 + u ≠ 0 := by
    intro h
    apply hu
    linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  convert (h1.inv h1u).const_sub 1 using 1
  ring

/-- The rate-saturation utility `u ↦ 1 - (1 + u)⁻¹` is strictly concave on `[0, ∞)`. -/
theorem strictConcaveOn_one_sub_inv_one_add :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u ↦ 1 - (1 + u)⁻¹) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · intro u hu
    have h1u : 1 + u ≠ 0 := by linarith [mem_Ici.mp hu]
    exact (continuousAt_const.sub
      ((continuousAt_const.add continuousAt_id).inv₀ h1u)).continuousWithinAt
  · rw [interior_Ici]
    intro u hu v hv huv
    have hu_ne : u ≠ -1 := by linarith [mem_Ioi.mp hu]
    have hv_ne : v ≠ -1 := by linarith [mem_Ioi.mp hv]
    rw [(hasDerivAt_one_sub_inv_one_add hu_ne).deriv,
      (hasDerivAt_one_sub_inv_one_add hv_ne).deriv]
    have h1u : 0 < 1 + u := by linarith [mem_Ioi.mp hu]
    have hsq : (1 + u) ^ 2 < (1 + v) ^ 2 := by nlinarith
    exact inv_strictAnti₀ (sq_pos_of_pos h1u) hsq

/-- The rate-saturation utility `u ↦ 1 - (1 + u)⁻¹` is concave on `[0, ∞)`. -/
theorem concaveOn_one_sub_inv_one_add :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u ↦ 1 - (1 + u)⁻¹) :=
  strictConcaveOn_one_sub_inv_one_add.concaveOn

/-- First-order tangent upper bound for `u ↦ 1 - (1 + u)⁻¹` on `[0, ∞)`. -/
theorem one_sub_inv_one_add_le_tangent {u₀ u : ℝ} (hu₀ : 0 ≤ u₀) (hu : 0 ≤ u) :
    1 - (1 + u)⁻¹ ≤ 1 - (1 + u₀)⁻¹ + ((1 + u₀) ^ 2)⁻¹ * (u - u₀) :=
  concaveOn_one_sub_inv_one_add.le_add_mul_of_hasDerivAt hu₀ hu
    (hasDerivAt_one_sub_inv_one_add (by linarith))

end RateUtility

section ExpAffine

/-- First-order Taylor affine minorant of `θ ↦ Real.exp (a * θ + b)` around `θ₀`. -/
noncomputable def expAffineTaylor (a b θ₀ θ : ℝ) : ℝ :=
  Real.exp (a * θ₀ + b) + a * Real.exp (a * θ₀ + b) * (θ - θ₀)

/-- Definitional unfolding of `expAffineTaylor`. -/
theorem expAffineTaylor_def (a b θ₀ θ : ℝ) :
    expAffineTaylor a b θ₀ θ =
      Real.exp (a * θ₀ + b) + a * Real.exp (a * θ₀ + b) * (θ - θ₀) := by
  rfl

@[simp, grind =]
theorem expAffineTaylor_self (a b θ₀ : ℝ) :
    expAffineTaylor a b θ₀ θ₀ = Real.exp (a * θ₀ + b) := by
  simp [expAffineTaylor_def]

/-- For any `a b : ℝ`, `θ ↦ Real.exp (a * θ + b)` is globally convex on `ℝ`. -/
theorem convexOn_exp_affine (a b : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : ℝ ↦ Real.exp (a * θ + b)) := by
  refine ⟨convex_univ, fun x _ y _ w₁ w₂ hw₁ hw₂ hw ↦ ?_⟩
  have hlin : a * (w₁ * x + w₂ * y) + b = w₁ * (a * x + b) + w₂ * (a * y + b) := by
    calc a * (w₁ * x + w₂ * y) + b
        = a * (w₁ * x + w₂ * y) + (w₁ + w₂) * b := by rw [hw, one_mul]
      _ = w₁ * (a * x + b) + w₂ * (a * y + b) := by ring
  simp only [smul_eq_mul, hlin]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) hw₁ hw₂ hw

/-- Derivative of `θ ↦ Real.exp (a * θ + b)` at `θ`. -/
theorem hasDerivAt_exp_affine (a b θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * t + b)) (a * Real.exp (a * θ + b)) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t + b) a θ := by
    simpa using ((hasDerivAt_id θ).const_mul a).add_const b
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (a * θ + b)).comp θ hlin

/-- Global first-order Taylor lower bound `expAffineTaylor a b θ₀ θ ≤ Real.exp (a * θ + b)`. -/
theorem expAffineTaylor_le_exp (a b θ₀ θ : ℝ) :
    expAffineTaylor a b θ₀ θ ≤ Real.exp (a * θ + b) := by
  rw [expAffineTaylor_def]
  exact (convexOn_exp_affine a b).add_mul_le_of_hasDerivAt (mem_univ θ₀) (mem_univ θ)
    (hasDerivAt_exp_affine a b θ₀)

end ExpAffine

section InvArctan

/-- Continuous extension of `r ↦ Real.arctan (H / r)` to `r = 0` with value `π / 2` for
`0 < H` and `0` for `H ≤ 0`. -/
noncomputable def invArctanExt (H r : ℝ) : ℝ :=
  if r = 0 then (if 0 < H then Real.pi / 2 else 0) else Real.arctan (H / r)

/-- Definitional unfolding of `invArctanExt`. -/
theorem invArctanExt_def (H r : ℝ) :
    invArctanExt H r =
      if r = 0 then (if 0 < H then Real.pi / 2 else 0) else Real.arctan (H / r) := by
  rfl

/-- Evaluation of `invArctanExt H r` at any nonzero `r ≠ 0`. -/
theorem invArctanExt_of_ne_zero (H : ℝ) {r : ℝ} (hr : r ≠ 0) :
    invArctanExt H r = Real.arctan (H / r) := by
  simp [invArctanExt_def, hr]

@[simp, grind =]
theorem invArctanExt_of_pos (H : ℝ) {r : ℝ} (hr : 0 < r) :
    invArctanExt H r = Real.arctan (H / r) :=
  invArctanExt_of_ne_zero H hr.ne'

@[simp, grind =]
theorem invArctanExt_zero_of_pos {H : ℝ} (hH : 0 < H) :
    invArctanExt H 0 = Real.pi / 2 := by
  simp [invArctanExt_def, hH]

/-- Boundary value `invArctanExt H 0 = 0` when `H ≤ 0`. -/
theorem invArctanExt_zero_of_nonpos {H : ℝ} (hH : H ≤ 0) :
    invArctanExt H 0 = 0 := by
  simp [invArctanExt_def, not_lt.mpr hH]

/-- First derivative of `r ↦ Real.arctan (H / r)` at `r ≠ 0`. -/
theorem hasDerivAt_arctan_div (H : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan (H / x)) (-H / (r ^ 2 + H ^ 2)) r := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ H / x) (H * (-(r ^ 2)⁻¹)) r := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hr).const_mul H
  have hsum : r ^ 2 + H ^ 2 ≠ 0 := by positivity
  convert hdiv.arctan using 1
  field_simp

/-- First derivative of `invArctanExt H` at `r ≠ 0`. -/
theorem hasDerivAt_invArctanExt (H : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (invArctanExt H) (-H / (r ^ 2 + H ^ 2)) r := by
  refine (hasDerivAt_arctan_div H hr).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr] with x hx
  exact invArctanExt_of_ne_zero H hx

private lemma hasDerivAt_neg_div_sq_add_sq (H : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -H / (x ^ 2 + H ^ 2))
      (2 * H * r / (r ^ 2 + H ^ 2) ^ 2) r := by
  have hsum : r ^ 2 + H ^ 2 ≠ 0 := by positivity
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 + H ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (H ^ 2)
  have hinv : HasDerivAt (fun x : ℝ ↦ -H * (x ^ 2 + H ^ 2)⁻¹)
      (-H * (-(2 * r) / (r ^ 2 + H ^ 2) ^ 2)) r :=
    (hpoly.inv hsum).const_mul (-H)
  convert hinv using 1
  · ext x
    rw [div_eq_mul_inv]
  · ring

/-- For `0 ≤ H`, `r ↦ Real.arctan (H / r)` is convex on `(0, ∞)`, proved via nonnegativity of
its second derivative `2 * H * r / (r ^ 2 + H ^ 2) ^ 2`. -/
theorem convexOn_arctan_div_Ioi {H : ℝ} (hH : 0 ≤ H) :
    ConvexOn ℝ (Set.Ioi 0) (fun r : ℝ ↦ Real.arctan (H / r)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := fun r : ℝ ↦ -H / (r ^ 2 + H ^ 2))
    (f'' := fun r : ℝ ↦ 2 * H * r / (r ^ 2 + H ^ 2) ^ 2)
    (fun r hr ↦ (hasDerivAt_arctan_div H (mem_Ioi.mp hr).ne').continuousAt.continuousWithinAt)
    ?_ ?_ ?_
  · rw [interior_Ioi]
    intro r hr
    exact (hasDerivAt_arctan_div H (mem_Ioi.mp hr).ne').hasDerivWithinAt
  · rw [interior_Ioi]
    intro r hr
    exact (hasDerivAt_neg_div_sq_add_sq H (mem_Ioi.mp hr).ne').hasDerivWithinAt
  · rw [interior_Ioi]
    intro r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    positivity

/-- Right-limit at `0` of `Real.arctan (H / r)` equals `π / 2` whenever `0 < H`. -/
theorem tendsto_arctan_div_nhdsGT_zero {H : ℝ} (hH : 0 < H) :
    Tendsto (fun r : ℝ ↦ Real.arctan (H / r)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have harg : Tendsto (fun r : ℝ ↦ H / r) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hH
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg

/-- For `0 < H`, `invArctanExt H` is continuous on `[0, ∞)`. -/
theorem continuousOn_invArctanExt_Ici {H : ℝ} (hH : 0 < H) :
    ContinuousOn (invArctanExt H) (Set.Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr_pos
  · have hsplit : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by
      ext x
      simp [le_iff_eq_or_lt, eq_comm]
    rw [ContinuousWithinAt, invArctanExt_zero_of_pos hH, hsplit, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · rw [nhdsWithin_singleton, tendsto_pure_left, invArctanExt_zero_of_pos hH]
      exact pure_le_nhds _
    · refine (tendsto_arctan_div_nhdsGT_zero hH).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (invArctanExt_of_pos H hx).symm
  · exact (hasDerivAt_invArctanExt H hr_pos.ne').continuousAt.continuousWithinAt

/-- For `0 < H`, `invArctanExt H` is strictly convex on `[0, ∞)`. -/
theorem strictConvexOn_invArctanExt_Ici {H : ℝ} (hH : 0 < H) :
    StrictConvexOn ℝ (Set.Ici 0) (invArctanExt H) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    (continuousOn_invArctanExt_Ici hH) ?_
  rw [interior_Ici]
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := mem_Ioi.mp hr₁
  have hr₂_pos : 0 < r₂ := mem_Ioi.mp hr₂
  rw [(hasDerivAt_invArctanExt H hr₁_pos.ne').deriv,
    (hasDerivAt_invArctanExt H hr₂_pos.ne').deriv]
  have hden1 : 0 < r₁ ^ 2 + H ^ 2 := by positivity
  have hden2 : r₁ ^ 2 + H ^ 2 < r₂ ^ 2 + H ^ 2 := by nlinarith
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div_of_pos_left hH hden1 hden2

/-- For `0 < H`, `invArctanExt H` is convex on `[0, ∞)`. -/
theorem convexOn_invArctanExt_Ici {H : ℝ} (hH : 0 < H) :
    ConvexOn ℝ (Set.Ici 0) (invArctanExt H) :=
  (strictConvexOn_invArctanExt_Ici hH).convexOn

/-- For `0 < H`, `invArctanExt H` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_invArctanExt_Ici {H : ℝ} (hH : 0 < H) :
    StrictAntiOn (invArctanExt H) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rcases eq_or_lt_of_le (mem_Ici.mp hr₁) with rfl | hr₁_pos
  · rw [invArctanExt_zero_of_pos hH, invArctanExt_of_pos H hlt]
    exact Real.arctan_lt_pi_div_two (H / r₂)
  · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
    rw [invArctanExt_of_pos H hr₁_pos, invArctanExt_of_pos H hr₂_pos]
    exact Real.arctan_strictMono (div_lt_div_of_pos_left hH hr₁_pos hlt)

/-- For `0 < H`, `invArctanExt H` is antitone on `[0, ∞)`. -/
theorem antitoneOn_invArctanExt_Ici {H : ℝ} (hH : 0 < H) :
    AntitoneOn (invArctanExt H) (Set.Ici 0) :=
  (strictAntiOn_invArctanExt_Ici hH).antitoneOn

/-- First-order Taylor affine minorant of `r ↦ Real.arctan (H / r)` around `r₀`. -/
noncomputable def invArctanTaylor (H r₀ r : ℝ) : ℝ :=
  Real.arctan (H / r₀) - (H / (r₀ ^ 2 + H ^ 2)) * (r - r₀)

/-- Definitional unfolding of `invArctanTaylor`. -/
theorem invArctanTaylor_def (H r₀ r : ℝ) :
    invArctanTaylor H r₀ r =
      Real.arctan (H / r₀) - (H / (r₀ ^ 2 + H ^ 2)) * (r - r₀) := by
  rfl

@[simp, grind =]
theorem invArctanTaylor_self (H r₀ : ℝ) :
    invArctanTaylor H r₀ r₀ = Real.arctan (H / r₀) := by
  simp [invArctanTaylor_def]

/-- Global first-order Taylor lower bound for `invArctanExt H` on `[0, ∞)` around `r₀ > 0`. -/
theorem invArctanTaylor_le {H r₀ r : ℝ} (hH : 0 < H) (hr₀ : 0 < r₀) (hr : 0 ≤ r) :
    invArctanTaylor H r₀ r ≤ invArctanExt H r := by
  have hle := (convexOn_invArctanExt_Ici hH).add_mul_le_of_hasDerivAt
    (mem_Ici.mpr hr₀.le) (mem_Ici.mpr hr) (hasDerivAt_invArctanExt H hr₀.ne')
  rw [invArctanExt_of_pos H hr₀, neg_div, neg_mul, ← sub_eq_add_neg] at hle
  rw [invArctanTaylor_def]
  exact hle

/-- Global first-order Taylor lower bound `invArctanTaylor H r₀ r ≤ Real.arctan (H / r)`
for `0 < H`, `0 < r₀`, and `0 < r`. -/
theorem invArctanTaylor_le_arctan {H r₀ r : ℝ} (hH : 0 < H) (hr₀ : 0 < r₀) (hr : 0 < r) :
    invArctanTaylor H r₀ r ≤ Real.arctan (H / r) :=
  (invArctanTaylor_le hH hr₀ hr.le).trans_eq (invArctanExt_of_pos H hr)

end InvArctan

section NormSub

/-- First-order Taylor affine minorant of `v ↦ ‖v - u‖` around `v₀`. -/
noncomputable def normSubTaylor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v₀ v : E) : ℝ :=
  ‖v₀ - u‖ + inner ℝ (v₀ - u) (v - v₀) / ‖v₀ - u‖

/-- Definitional unfolding of `normSubTaylor`. -/
theorem normSubTaylor_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v₀ v : E) :
    normSubTaylor u v₀ v = ‖v₀ - u‖ + inner ℝ (v₀ - u) (v - v₀) / ‖v₀ - u‖ := by
  rfl

@[simp, grind =]
theorem normSubTaylor_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v₀ : E) :
    normSubTaylor u v₀ v₀ = ‖v₀ - u‖ := by
  simp [normSubTaylor_def]

/-- Fréchet derivative of `v ↦ ‖v - u‖` at `v₀ ≠ u` in any real inner product space. -/
theorem hasFDerivAt_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) {v₀ : E} (hv₀ : v₀ ≠ u) :
    HasFDerivAt (fun v : E ↦ ‖v - u‖) (innerSL ℝ (‖v₀ - u‖⁻¹ • (v₀ - u))) v₀ := by
  have hne : v₀ - u ≠ 0 := sub_ne_zero.mpr hv₀
  have hn : 0 < ‖v₀ - u‖ := norm_pos_iff.mpr hne
  have hsub : HasFDerivAt (fun v : E ↦ v - u) (ContinuousLinearMap.id ℝ E) v₀ :=
    (hasFDerivAt_id v₀).sub_const u
  have hsq : HasFDerivAt (fun v : E ↦ ‖v - u‖ ^ 2)
      (2 • (innerSL ℝ (v₀ - u)).comp (ContinuousLinearMap.id ℝ E)) v₀ :=
    hsub.norm_sq
  have hsqrt : HasFDerivAt (fun v : E ↦ √(‖v - u‖ ^ 2))
      ((1 / (2 * √(‖v₀ - u‖ ^ 2))) •
        (2 • (innerSL ℝ (v₀ - u)).comp (ContinuousLinearMap.id ℝ E))) v₀ :=
    hsq.sqrt (pow_ne_zero 2 hn.ne')
  have heq : (fun v : E ↦ √(‖v - u‖ ^ 2)) = fun v : E ↦ ‖v - u‖ := by
    ext v
    exact Real.sqrt_sq (norm_nonneg (v - u))
  rw [heq] at hsqrt
  convert hsqrt using 1
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, smul_eq_mul,
    Real.sqrt_sq hn.le, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Global first-order Taylor lower bound `normSubTaylor u v₀ v ≤ ‖v - u‖` for `v₀ ≠ u` in any
real inner product space. -/
theorem normSubTaylor_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v₀ : E} (hv₀ : v₀ ≠ u) (v : E) :
    normSubTaylor u v₀ v ≤ ‖v - u‖ := by
  have hconv : ConvexOn ℝ Set.univ (fun w : E ↦ ‖w - u‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpt : a • x + b • y - u = a • (x - u) + b • (y - u) := by
      calc a • x + b • y - u
          = a • x + b • y - (a + b) • u := by rw [hab, one_smul]
        _ = a • (x - u) + b • (y - u) := by module
    change ‖a • x + b • y - u‖ ≤ a • ‖x - u‖ + b • ‖y - u‖
    rw [hpt]
    exact (convexOn_norm convex_univ).2 (mem_univ _) (mem_univ _) ha hb hab
  have hle := hconv.add_inner_le_of_mem_of_hasFDerivAt (mem_univ v₀) (mem_univ v)
    (hasFDerivAt_norm_sub u hv₀)
  rw [normSubTaylor_def]
  simpa only [inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div] using hle

end NormSub

/-! ### 3. Hypograph inner approximations, sublevel relaxations & alternating convergence -/

section HypographAndAlternating

/-- The hypograph `{(u, x) | u ≤ gtilde x}` of a globally concave (in particular, affine)
function `gtilde : E → ℝ` is convex in `(u, x)`. -/
theorem convex_hypograph_minorant {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {gtilde : E → ℝ} (hg : ConcaveOn ℝ Set.univ gtilde) :
    Convex ℝ {p : ℝ × E | p.1 ≤ gtilde p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  calc a * p.1 + b * q.1
      ≤ a * gtilde p.2 + b * gtilde q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ ≤ gtilde (a • p.2 + b • q.2) :=
        hg.2 (mem_univ p.2) (mem_univ q.2) ha hb hab

/-- The restricted hypograph `{(u, x) | x ∈ S ∧ u ≤ gtilde x}` of a concave function `gtilde`
on a convex domain `S` is convex in `(u, x)`. -/
theorem convex_hypographOn_minorant {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {gtilde : E → ℝ} (hg : ConcaveOn ℝ S gtilde) :
    Convex ℝ {p : ℝ × E | p.2 ∈ S ∧ p.1 ≤ gtilde p.2} := by
  intro p ⟨hpS, hp⟩ q ⟨hqS, hq⟩ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hp hq ⊢
  refine ⟨hg.1 hpS hqS ha hb hab, ?_⟩
  calc a * p.1 + b * q.1
      ≤ a * gtilde p.2 + b * gtilde q.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ ≤ gtilde (a • p.2 + b • q.2) := hg.2 hpS hqS ha hb hab

/-- Any constant-plus-linear functional `x ↦ c + L x` is globally concave on `E`. -/
theorem concaveOn_const_add_linear {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (L : E →ₗ[ℝ] ℝ) :
    ConcaveOn ℝ Set.univ (fun x : E ↦ c + L x) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination c * hab

/-- The hypograph `{(u, x) | u ≤ g x}` of an affine functional `g : E →ᵃ[ℝ] ℝ` is convex in
`(u, x)`. -/
theorem convex_hypograph_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E →ᵃ[ℝ] ℝ) :
    Convex ℝ {p : ℝ × E | p.1 ≤ g p.2} := by
  have hg : ConcaveOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have ha' : a = 1 - b := eq_sub_of_add_eq hab
    rw [ha']
    simpa only [AffineMap.lineMap_apply_module] using (AffineMap.apply_lineMap g x y b).ge
  exact convex_hypograph_minorant hg

/-- The hypograph `{(u, x) | u ≤ c + inner ℝ g₀ (x - x₀)}` of a first-order inner-product
tangent minorant is convex in `(u, x)`. -/
theorem convex_hypograph_inner_minorant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (g₀ x₀ : E) :
    Convex ℝ {p : ℝ × E | p.1 ≤ c + inner ℝ g₀ (p.2 - x₀)} := by
  have hg : ConcaveOn ℝ Set.univ (fun x : E ↦ c + inner ℝ g₀ (x - x₀)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have hsub : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
      calc a • x + b • y - x₀
          = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (x - x₀) + b • (y - x₀) := by module
    change a • (c + inner ℝ g₀ (x - x₀)) + b • (c + inner ℝ g₀ (y - x₀)) ≤
      c + inner ℝ g₀ (a • x + b • y - x₀)
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [smul_eq_mul]
    linear_combination c * hab
  exact convex_hypograph_minorant hg

/-- Pointwise minorization `gtilde ≤ g` on `S` yields conservative inner approximation of the
hypograph `{(u, x) | x ∈ S ∧ u ≤ g x}`. -/
theorem hypograph_minorant_subset {E : Type*} {S : Set E} {gtilde g : E → ℝ}
    (h : ∀ x ∈ S, gtilde x ≤ g x) :
    {p : ℝ × E | p.2 ∈ S ∧ p.1 ≤ gtilde p.2} ⊆ {p : ℝ × E | p.2 ∈ S ∧ p.1 ≤ g p.2} :=
  fun _ ⟨hpS, hp⟩ ↦ ⟨hpS, hp.trans (h _ hpS)⟩

/-- Dual sublevel outer inclusion: pointwise minorization `gtilde ≤ g` on `S` enlarges the
sublevel set `{x ∈ S | g x ≤ r}` into `{x ∈ S | gtilde x ≤ r}`. -/
theorem sublevel_minorant_subset {E : Type*} {S : Set E} {gtilde g : E → ℝ} {r : ℝ}
    (h : ∀ x ∈ S, gtilde x ≤ g x) :
    {x ∈ S | g x ≤ r} ⊆ {x ∈ S | gtilde x ≤ r} :=
  fun _ ⟨hxS, hgx⟩ ↦ ⟨hxS, (h _ hxS).trans hgx⟩

/-- First-order Taylor linearization of a convex constraint `u ≤ g x` around `x₀ ∈ S` produces a
convex conservative inner approximation of `{(u, x) | x ∈ S ∧ u ≤ g x}`. -/
theorem convex_hypograph_tangent_innerApprox {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {g : E → ℝ} {x₀ g₀ : E}
    (hg : ConvexOn ℝ S g) (hx₀ : x₀ ∈ S) (hd : HasFDerivAt g (innerSL ℝ g₀) x₀) :
    Convex ℝ {p : ℝ × E | p.2 ∈ S ∧ p.1 ≤ g x₀ + inner ℝ g₀ (p.2 - x₀)} ∧
      {p : ℝ × E | p.2 ∈ S ∧ p.1 ≤ g x₀ + inner ℝ g₀ (p.2 - x₀)} ⊆
        {p : ℝ × E | p.2 ∈ S ∧ p.1 ≤ g p.2} := by
  refine ⟨?_, hypograph_minorant_subset
    fun x hx ↦ hg.add_inner_le_of_mem_of_hasFDerivAt hx₀ hx hd⟩
  have hconc : ConcaveOn ℝ S (fun x : E ↦ g x₀ + inner ℝ g₀ (x - x₀)) :=
    (concaveOn_const_add_linear (g x₀ - inner ℝ g₀ x₀) (innerSL ℝ g₀).toLinearMap).congr
      (fun x _ ↦ by
        simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, inner_sub_right]
        ring) |>.subset (subset_univ S) hg.1
  exact convex_hypographOn_minorant hconc

/-- Alternating two-block ascent produces a monotone objective sequence. -/
theorem alternatingBlock_monotone {X Y : Type*} {J : X → Y → ℝ}
    {x : ℕ → X} {y : ℕ → Y}
    (hstep₁ : ∀ t, J (x t) (y t) ≤ J (x t) (y (t + 1)))
    (hstep₂ : ∀ t, J (x t) (y (t + 1)) ≤ J (x (t + 1)) (y (t + 1))) :
    Monotone (fun t ↦ J (x t) (y t)) :=
  monotone_nat_of_le_succ fun t ↦ (hstep₁ t).trans (hstep₂ t)

/-- Alternating two-block ascent over feasible sets `S₁`, `S₂` with objective bounded above by
`B` produces a monotone objective sequence converging to a limit `L ≤ B`. -/
theorem alternatingBlock_monotone_tendsto {X Y : Type*}
    {S₁ : Set X} {S₂ : Set Y} {J : X → Y → ℝ} {B : ℝ}
    (hB : ∀ x ∈ S₁, ∀ y ∈ S₂, J x y ≤ B)
    {x : ℕ → X} {y : ℕ → Y}
    (hx : ∀ t, x t ∈ S₁) (hy : ∀ t, y t ∈ S₂)
    (hstep₁ : ∀ t, J (x t) (y t) ≤ J (x t) (y (t + 1)))
    (hstep₂ : ∀ t, J (x t) (y (t + 1)) ≤ J (x (t + 1)) (y (t + 1))) :
    Monotone (fun t ↦ J (x t) (y t)) ∧
      ∃ L ≤ B, Tendsto (fun t ↦ J (x t) (y t)) atTop (nhds L) := by
  have hmono : Monotone (fun t ↦ J (x t) (y t)) := alternatingBlock_monotone hstep₁ hstep₂
  have hbdd : BddAbove (Set.range fun t ↦ J (x t) (y t)) :=
    ⟨B, by rintro _ ⟨t, rfl⟩; exact hB (x t) (hx t) (y t) (hy t)⟩
  refine ⟨hmono, ⨆ t, J (x t) (y t),
    ciSup_le fun t ↦ hB (x t) (hx t) (y t) (hy t),
    tendsto_atTop_ciSup hmono hbdd⟩

/-- Alternating two-block descent over feasible sets `S₁`, `S₂` with objective bounded below by
`B` produces an antitone objective sequence converging to a limit `L ≥ B`. -/
theorem alternatingBlock_antitone_tendsto {X Y : Type*}
    {S₁ : Set X} {S₂ : Set Y} {J : X → Y → ℝ} {B : ℝ}
    (hB : ∀ x ∈ S₁, ∀ y ∈ S₂, B ≤ J x y)
    {x : ℕ → X} {y : ℕ → Y}
    (hx : ∀ t, x t ∈ S₁) (hy : ∀ t, y t ∈ S₂)
    (hstep₁ : ∀ t, J (x t) (y (t + 1)) ≤ J (x t) (y t))
    (hstep₂ : ∀ t, J (x (t + 1)) (y (t + 1)) ≤ J (x t) (y (t + 1))) :
    Antitone (fun t ↦ J (x t) (y t)) ∧
      ∃ L, B ≤ L ∧ Tendsto (fun t ↦ J (x t) (y t)) atTop (nhds L) := by
  have hanti : Antitone (fun t ↦ J (x t) (y t)) :=
    antitone_nat_of_succ_le fun t ↦ (hstep₂ t).trans (hstep₁ t)
  have hbdd : BddBelow (Set.range fun t ↦ J (x t) (y t)) :=
    ⟨B, by rintro _ ⟨t, rfl⟩; exact hB (x t) (hx t) (y t) (hy t)⟩
  refine ⟨hanti, ⨅ t, J (x t) (y t),
    le_ciInf fun t ↦ hB (x t) (hx t) (y t) (hy t),
    tendsto_atTop_ciInf hanti hbdd⟩

end HypographAndAlternating

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness for scalar and inner-product first-order Taylor lower bounds. -/
theorem taylor_lower_bound_witness :
    (∀ y : ℝ, (1 : ℝ) ^ 2 + (2 * 1) * (y - 1) ≤ y ^ 2) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 +
          inner ℝ (2 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
            (v - (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) ≤ ‖v‖ ^ 2) := by
  constructor
  · intro y
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) :=
      Monotone.convexOn_univ_of_deriv (differentiable_pow 2)
        (fun x y hxy ↦ by
          rw [(hasDerivAt_pow 2 x).deriv, (hasDerivAt_pow 2 y).deriv]
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
          linarith)
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (1 : ℝ)) 1 := by
      simpa using hasDerivAt_pow 2 (1 : ℝ)
    exact hconv.add_mul_le_of_hasDerivAt (mem_univ 1) (mem_univ y) hd
  · intro v
    have hconv : ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have h1 := (convexOn_norm convex_univ).2 (mem_univ x) (mem_univ y) ha hb hab
      have hnonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
      have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
      calc ‖a • x + b • y‖ ^ 2
          ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) h1
        _ ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := h2
    have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w‖ ^ 2)
        (innerSL ℝ (2 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))) !₂[1, 0] := by
      convert hasStrictFDerivAt_norm_sq (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) |>.hasFDerivAt
        using 1
      ext w
      simp [two_smul]
    exact hconv.add_inner_le_of_mem_of_hasFDerivAt (mem_univ !₂[1, 0]) (mem_univ v) hd

/-- Concrete witness verifying strict concavity and monotonicity of `u ↦ 1 - (1 + u)⁻¹` on
`[0, ∞)`. -/
theorem one_sub_inv_one_add_witness :
    (1 - (1 + (0 : ℝ))⁻¹ < 1 - (1 + 2)⁻¹) ∧
      ((1 / 2 : ℝ) * (1 - (1 + 0)⁻¹) + (1 / 2) * (1 - (1 + 2)⁻¹) <
        1 - (1 + ((1 / 2) * 0 + (1 / 2) * 2))⁻¹) := by
  refine ⟨strictMonoOn_one_sub_inv_one_add (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (by norm_num)) (by norm_num), ?_⟩
  exact strictConcaveOn_one_sub_inv_one_add.2 (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness verifying `expAffineTaylor` lower bound and strict gap away from `θ₀`. -/
theorem expAffineTaylor_witness :
    expAffineTaylor 2 (-1) (1 / 2) 0 = 0 ∧
      expAffineTaylor 2 (-1) (1 / 2) 1 = 2 ∧
      ∀ θ : ℝ, expAffineTaylor 2 (-1) (1 / 2) θ ≤ Real.exp (2 * θ - 1) := by
  refine ⟨?_, ?_, fun θ ↦ ?_⟩
  · simp [expAffineTaylor_def]
  · simp [expAffineTaylor_def]
    ring
  · simpa [sub_eq_add_neg] using expAffineTaylor_le_exp 2 (-1) (1 / 2) θ

/-- Concrete witness verifying `invArctanExt` boundary value, strict convexity, and
`invArctanTaylor_le`. -/
theorem invArctanTaylor_witness :
    invArctanExt 1 0 = Real.pi / 2 ∧
      invArctanExt 1 1 = Real.pi / 4 ∧
      invArctanTaylor 1 1 0 = Real.pi / 4 + 1 / 2 ∧
      invArctanTaylor 1 1 0 < invArctanExt 1 0 ∧
      ∀ r : ℝ, 0 ≤ r → invArctanTaylor 1 1 r ≤ invArctanExt 1 r := by
  refine ⟨invArctanExt_zero_of_pos one_pos, ?_, ?_, ?_,
    fun r hr ↦ invArctanTaylor_le one_pos one_pos hr⟩
  · simp [invArctanExt_of_pos]
  · simp [invArctanTaylor_def]
    ring
  · rw [invArctanExt_zero_of_pos one_pos]
    simp only [invArctanTaylor_def, div_one, Real.arctan_one, one_pow, zero_sub, mul_neg, mul_one,
      sub_neg_eq_add]
    linarith [Real.pi_gt_three]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` verifying `normSubTaylor_le`. -/
theorem normSubTaylor_witness :
    let u : EuclideanSpace ℝ (Fin 2) := 0
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
    normSubTaylor u v₀ v = 3 ∧ ‖v - u‖ = 5 ∧ normSubTaylor u v₀ v < ‖v - u‖ := by
  intro u v₀ v
  have hv₀_norm : ‖v₀ - u‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v₀]
  have hv_norm : ‖v - u‖ = 5 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, v]
    norm_num [Real.sqrt_eq_iff_eq_sq]
  have hinner : inner ℝ (v₀ - u) (v - v₀) = 2 := by
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp [v₀, v]
    norm_num
  have hval : normSubTaylor u v₀ v = 3 := by
    rw [normSubTaylor_def, hv₀_norm, hinner]
    norm_num
  exact ⟨hval, hv_norm, by linarith⟩

/-- Concrete nontrivial two-block ascent witness verifying `alternatingBlock_monotone_tendsto`. -/
theorem alternatingBlock_witness :
    let S₁ : Set ℝ := Set.Icc 0 1
    let S₂ : Set ℝ := Set.Icc 0 1
    let J : ℝ → ℝ → ℝ := fun x y ↦ x + y
    let x : ℕ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) ^ (2 * t)
    let y : ℕ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) ^ (2 * t + 1)
    (∀ t, x t ∈ S₁) ∧ (∀ t, y t ∈ S₂) ∧
      Monotone (fun t ↦ J (x t) (y t)) ∧
      ∃ L ≤ (2 : ℝ), Tendsto (fun t ↦ J (x t) (y t)) atTop (nhds L) := by
  intro S₁ S₂ J x y
  have hx : ∀ t, x t ∈ S₁ := fun t ↦
    ⟨by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 2 * t)],
     by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * t)]⟩
  have hy : ∀ t, y t ∈ S₂ := fun t ↦
    ⟨by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 2 * t + 1)],
     by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * t + 1)]⟩
  refine ⟨hx, hy, alternatingBlock_monotone_tendsto
    (S₁ := S₁) (S₂ := S₂) (J := J) (B := 2)
    (fun a ha b hb ↦ by linarith [ha.2, hb.2]) hx hy (fun t ↦ ?_) (fun t ↦ ?_)⟩
  · dsimp only [J, x, y]
    have hpow : (1 / 2 : ℝ) ^ (2 * (t + 1) + 1) ≤ (1 / 2 : ℝ) ^ (2 * t + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · dsimp only [J, x, y]
    have hpow : (1 / 2 : ℝ) ^ (2 * (t + 1)) ≤ (1 / 2 : ℝ) ^ (2 * t) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)` for hypograph vs. sublevel linearization:
for `u = 0` and `v₀ = (1, 0)`, the unit norm sublevel `{v | ‖v - u‖ ≤ 1}` is strictly contained in
the supporting half-space `{v | normSubTaylor u v₀ v ≤ 1}` (witnessed at `v = (1, 1)` where
`normSubTaylor u v₀ v = 1` while `‖v - u‖ = √2 > 1`). -/
theorem normSubTaylor_sublevel_ssubset_witness :
    let u : EuclideanSpace ℝ (Fin 2) := 0
    let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    {v : EuclideanSpace ℝ (Fin 2) | ‖v - u‖ ≤ 1} ⊂
      {v : EuclideanSpace ℝ (Fin 2) | normSubTaylor u v₀ v ≤ 1} := by
  intro u v₀
  have hv₀_ne : v₀ ≠ u := by
    intro h
    have h0 : v₀ 0 = u 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [v₀, u] at h0
  have hsub : {v : EuclideanSpace ℝ (Fin 2) | ‖v - u‖ ≤ 1} ⊆
      {v : EuclideanSpace ℝ (Fin 2) | normSubTaylor u v₀ v ≤ 1} :=
    fun v hv ↦ (normSubTaylor_le hv₀_ne v).trans hv
  refine (Set.ssubset_iff_of_subset hsub).mpr ⟨!₂[1, 1], ?_, ?_⟩
  · have hv₀_norm : ‖v₀ - u‖ = 1 := by
      rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [v₀]
    have hinner : inner ℝ (v₀ - u) ((!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) - v₀) = 0 := by
      rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
      simp [v₀]
    change normSubTaylor u v₀ !₂[1, 1] ≤ 1
    rw [normSubTaylor_def, hv₀_norm, hinner]
    norm_num
  · change ¬ (‖(!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) - u‖ ≤ 1)
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, not_le]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_one, one_pow]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

end Witnesses

end Optimization
