module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quadratic Epigraph Outer Approximation and Composite Quadratic Linearization

This module develops the domain-agnostic convex-analytic and algebraic theory of first-order affine
outer approximations for separable quadratic epigraphs and finite-dimensional composite quadratic
forms:

1. **Scalar quadratic tangents (`PaperLib.Optimization.quadTangent`)**: exact square remainder
   `r * q ^ 2 - quadTangent r qRef q = r * (q - qRef) ^ 2`, derivative calculus, global lower-bound
   validity for `0 ≤ r`, strict inequality and equality characterization for `0 < r`, sharpness and
   sign characterization `PaperLib.Optimization.forall_quadTangent_le_mul_sq_iff` when `r < 0`,
   and scalar envelope characterization `PaperLib.Optimization.csSup_quadTangent_eq_mul_sq`.
2. **Separable vector quadratic epigraphs (`PaperLib.Optimization.IsQuadEpigraph`,
   `PaperLib.Optimization.IsQuadTangentCut`, `PaperLib.Optimization.IsQuadOuterApprox`)**:
   set-indexed polyhedral outer approximations over arbitrary index types `E`, inclusion from
   `PaperLib.Optimization.quadEpigraphSet` for nonnegative weights, antitonicity in the reference
   set, zero-reference nonnegativity cuts, self-membership exactness, intersection exactness
   `PaperLib.Optimization.iInter_quadOuterApproxSet_singleton_eq`, convexity
   (`PaperLib.Optimization.convex_quadOuterApproxSet` unconditionally and
   `PaperLib.Optimization.convex_quadEpigraphSet_iff` characterizing `∀ e, 0 ≤ r e`),
   product-topology closedness, and one-step quadratic epigraph violation bounds.
3. **Linear-operator composite quadratic forms (`PaperLib.Optimization.compositeQuadLoss`,
   `PaperLib.Optimization.compositeQuadGrad`,
   `PaperLib.Optimization.compositeQuadLinearization`)**: degree-two homogeneity, Euler homogeneity
   identity `PaperLib.Optimization.compositeQuadGrad_dotProduct_self`, negative-loss affine offset
   form, coordinatewise tangent-sum decomposition, exact quadratic Taylor remainder
   `PaperLib.Optimization.compositeQuadLoss_sub_linearization`, global convex under-estimation and
   `ConvexOn` for nonnegative weights, line directional derivatives
   `PaperLib.Optimization.hasDerivAt_compositeQuadLoss_line`, and sign-reversal discrepancy
   formulas.
4. **Concrete two-dimensional benchmarks (`Fin 2`)**: non-diagonal composite Taylor evaluation,
   strict lower-bound and sign-reversal witnesses, and mixed-sign epigraph nonconvexity and
   non-inclusion counterexamples are verified internally as private theorems.

## Main definitions

* `PaperLib.Optimization.quadTangent`: scalar first-order affine tangent to `q ↦ r * q ^ 2`.
* `PaperLib.Optimization.IsQuadEpigraph`, `PaperLib.Optimization.quadEpigraphSet`: separable
  vector quadratic epigraph over `{E : Type*}`.
* `PaperLib.Optimization.IsQuadTangentCut`, `PaperLib.Optimization.quadTangentCutSet`:
  single-reference coordinatewise quadratic tangent cut.
* `PaperLib.Optimization.IsQuadOuterApprox`, `PaperLib.Optimization.quadOuterApproxSet`:
  set-indexed quadratic outer approximation over `{E : Type*}`.
* `PaperLib.Optimization.compositeQuadLoss`, `PaperLib.Optimization.compositeQuadGrad`,
  `PaperLib.Optimization.compositeQuadLinearization`: linear-operator composite quadratic loss,
  gradient, and first-order Taylor affine approximation.

## Main results

* `PaperLib.Optimization.quad_sub_quadTangent_eq_mul_sq`,
  `PaperLib.Optimization.quadTangent_le_mul_sq`, `PaperLib.Optimization.quadTangent_lt_mul_sq`,
  `PaperLib.Optimization.quadTangent_eq_mul_sq_iff`,
  `PaperLib.Optimization.mul_sq_lt_quadTangent_of_neg`,
  `PaperLib.Optimization.forall_quadTangent_le_mul_sq_iff`,
  `PaperLib.Optimization.mul_sq_le_iff_forall_quadTangent_le`,
  `PaperLib.Optimization.csSup_quadTangent_eq_mul_sq`:
  scalar quadratic tangent calculus, exact square remainder, sign characterization, and supremum
  envelope.
* `PaperLib.Optimization.IsQuadEpigraph.isQuadOuterApprox`,
  `PaperLib.Optimization.quadEpigraphSet_subset_quadOuterApproxSet`,
  `PaperLib.Optimization.not_quadEpigraphSet_subset_quadOuterApproxSet_of_exists_neg`,
  `PaperLib.Optimization.quadEpigraphSet_subset_quadOuterApproxSet_iff`,
  `PaperLib.Optimization.quadOuterApproxSet_antitone`,
  `PaperLib.Optimization.isQuadOuterApprox_singleton_zero_iff`,
  `PaperLib.Optimization.IsQuadOuterApprox.isQuadEpigraph_of_mem`,
  `PaperLib.Optimization.iInter_quadOuterApproxSet_singleton_eq`,
  `PaperLib.Optimization.convex_quadEpigraphSet`,
  `PaperLib.Optimization.convex_quadEpigraphSet_iff`,
  `PaperLib.Optimization.convex_quadOuterApproxSet`,
  `PaperLib.Optimization.isClosed_quadEpigraphSet`,
  `PaperLib.Optimization.isClosed_quadOuterApproxSet`,
  `PaperLib.Optimization.IsQuadTangentCut.violation_le_mul_sq_sub`,
  `PaperLib.Optimization.IsQuadTangentCut.posPart_violation_le_mul_sq_sub`:
  structural, geometric, topological, and violation-bound API for vector outer approximations.
* `PaperLib.Optimization.compositeQuadGrad_dotProduct_self`,
  `PaperLib.Optimization.compositeQuadLinearization_eq_neg_loss_add_dotProduct`,
  `PaperLib.Optimization.compositeQuadLoss_sub_linearization`,
  `PaperLib.Optimization.compositeQuadLinearization_le`,
  `PaperLib.Optimization.convexOn_univ_compositeQuadLoss`,
  `PaperLib.Optimization.hasDerivAt_compositeQuadLoss_line`,
  `PaperLib.Optimization.compositeQuadLoss_add_neg_grad_dotProduct_sub`:
  composite quadratic Euler identity, exact remainder, convexity, directional derivative, and
  sign-flipped discrepancy.

Formalized alongside the exposition
(`\label{subsec:quad_epigraph_composite}`), covering `\label{def:quad_tangent_epigraph}`,
`\label{thm:quad_tangent_exactness}`, `\label{def:composite_quad_loss}`,
`\label{thm:composite_quad_taylor}`, and `\label{rem:quad_cut_two_dim}`.

## References

* J. E. Kelley, *The Cutting-Plane Method for Solving Convex Programs*,
  Journal of the Society for Industrial and Applied Mathematics (1960), `doi:10.1137/0108053`.
* M. S. Lobo, L. Vandenberghe, S. Boyd, and H. Lebret, *Applications of second-order cone
  programming*, Linear Algebra and its Applications (1998),
  `doi:10.1016/s0024-3795(98)10032-0`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  `doi:10.1017/cbo9780511804441`.
* A. Beck, *First-Order Methods in Optimization*, Society for Industrial and Applied Mathematics
  (2017), `doi:10.1137/1.9781611974997`.
-/

public section

open Finset Matrix Set

namespace PaperLib.Optimization

/-! ### Scalar Quadratic Tangent, Exact Remainder, Sign Characterization, and Envelope -/

section ScalarQuadTangent

/-- Scalar first-order affine tangent `r * (-qRef ^ 2 + 2 * qRef * q)` to the weighted quadratic
monomial `q ↦ r * q ^ 2` centered at `qRef`. -/
@[expose]
def quadTangent (r qRef q : ℝ) : ℝ :=
  r * (-qRef ^ 2 + 2 * qRef * q)

/-- Definitional unfolding of `quadTangent`. -/
theorem quadTangent_def (r qRef q : ℝ) :
    quadTangent r qRef q = r * (-qRef ^ 2 + 2 * qRef * q) :=
  rfl

@[simp, grind =]
theorem quadTangent_zero_left (qRef q : ℝ) : quadTangent 0 qRef q = 0 := by
  simp [quadTangent]

@[simp, grind =]
theorem quadTangent_zero_ref (r q : ℝ) : quadTangent r 0 q = 0 := by
  simp [quadTangent]

@[simp, grind =]
theorem quadTangent_self (r q : ℝ) : quadTangent r q q = r * q ^ 2 := by
  rw [quadTangent]
  ring

/-- Centered first-order Taylor expansion of `quadTangent` around `qRef`. -/
theorem quadTangent_eq_add_mul_sub (r qRef q : ℝ) :
    quadTangent r qRef q = r * qRef ^ 2 + 2 * r * qRef * (q - qRef) := by
  rw [quadTangent]
  ring

/-- Weight-scaling homogeneity of `quadTangent` in its first argument. -/
theorem quadTangent_mul_left (a r qRef q : ℝ) :
    quadTangent (a * r) qRef q = a * quadTangent r qRef q := by
  rw [quadTangent, quadTangent]
  ring

/-- Simultaneous sign reflection of the reference and evaluation points leaves `quadTangent`
invariant. -/
@[simp, grind =]
theorem quadTangent_neg (r qRef q : ℝ) :
    quadTangent r (-qRef) (-q) = quadTangent r qRef q := by
  rw [quadTangent, quadTangent]
  ring

/-- `quadTangent r qRef` preserves affine combinations `a * q₁ + b * q₂` when `a + b = 1`. -/
theorem quadTangent_affine_comb (r qRef : ℝ) {a b : ℝ} (hab : a + b = 1) (q₁ q₂ : ℝ) :
    quadTangent r qRef (a * q₁ + b * q₂) =
      a * quadTangent r qRef q₁ + b * quadTangent r qRef q₂ := by
  have hb : b = 1 - a := by linarith
  subst hb
  rw [quadTangent, quadTangent, quadTangent]
  ring

/-- The affine map `q ↦ quadTangent r qRef q` has derivative `2 * r * qRef` at every `q : ℝ`. -/
theorem hasDerivAt_quadTangent (r qRef q : ℝ) :
    HasDerivAt (quadTangent r qRef) (2 * r * qRef) q := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -r * qRef ^ 2 + 2 * r * qRef * x) (2 * r * qRef) q := by
    simpa using ((hasDerivAt_id q).const_mul (2 * r * qRef)).const_add (-r * qRef ^ 2)
  refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp
  rw [quadTangent]
  ring

@[simp, grind =]
theorem deriv_quadTangent (r qRef q : ℝ) :
    deriv (quadTangent r qRef) q = 2 * r * qRef :=
  (hasDerivAt_quadTangent r qRef q).deriv

/-- Exact square remainder between `r * q ^ 2` and its affine tangent `quadTangent r qRef q`. -/
theorem quad_sub_quadTangent_eq_mul_sq (r qRef q : ℝ) :
    r * q ^ 2 - quadTangent r qRef q = r * (q - qRef) ^ 2 := by
  rw [quadTangent]
  ring

/-- Decomposition of `r * q ^ 2` into its affine tangent at `qRef` plus the quadratic remainder. -/
theorem mul_sq_eq_quadTangent_add_mul_sq (r qRef q : ℝ) :
    r * q ^ 2 = quadTangent r qRef q + r * (q - qRef) ^ 2 := by
  linarith [quad_sub_quadTangent_eq_mul_sq r qRef q]

/-- For a nonnegative weight `0 ≤ r`, `quadTangent r qRef q` globally lower-bounds `r * q ^ 2`. -/
theorem quadTangent_le_mul_sq {r : ℝ} (hr : 0 ≤ r) (qRef q : ℝ) :
    quadTangent r qRef q ≤ r * q ^ 2 := by
  have hrem := quad_sub_quadTangent_eq_mul_sq r qRef q
  have hnonneg : 0 ≤ r * (q - qRef) ^ 2 := mul_nonneg hr (sq_nonneg (q - qRef))
  linarith

/-- For a strictly positive weight `0 < r`, `quadTangent r qRef q` is strictly below `r * q ^ 2`
whenever `q ≠ qRef`. -/
theorem quadTangent_lt_mul_sq {r : ℝ} (hr : 0 < r) {qRef q : ℝ} (hq : q ≠ qRef) :
    quadTangent r qRef q < r * q ^ 2 := by
  have hrem := quad_sub_quadTangent_eq_mul_sq r qRef q
  have hpos : 0 < r * (q - qRef) ^ 2 :=
    mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
  linarith

/-- For `0 < r`, the affine tangent `quadTangent r qRef q` equals `r * q ^ 2` if and only if
`q = qRef`. -/
theorem quadTangent_eq_mul_sq_iff {r : ℝ} (hr : 0 < r) (qRef q : ℝ) :
    quadTangent r qRef q = r * q ^ 2 ↔ q = qRef := by
  constructor
  · intro heq
    by_contra hne
    exact (quadTangent_lt_mul_sq hr hne).ne heq
  · rintro rfl
    simp

/-- Sharpness of `0 ≤ r`: when `r < 0` and `q ≠ qRef`, the affine tangent strictly over-estimates
`r * q ^ 2`. -/
theorem mul_sq_lt_quadTangent_of_neg {r : ℝ} (hr : r < 0) {qRef q : ℝ} (hq : q ≠ qRef) :
    r * q ^ 2 < quadTangent r qRef q := by
  have hrem := quad_sub_quadTangent_eq_mul_sq r qRef q
  have hneg : r * (q - qRef) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hq))
  linarith

/-- Necessary and sufficient sign condition for global lower-bound validity of `quadTangent`:
`quadTangent r qRef q ≤ r * q ^ 2` holds for all `qRef, q : ℝ` if and only if `0 ≤ r`. -/
theorem forall_quadTangent_le_mul_sq_iff {r : ℝ} :
    (∀ qRef q : ℝ, quadTangent r qRef q ≤ r * q ^ 2) ↔ 0 ≤ r := by
  constructor
  · intro h
    have h01 := h 0 1
    simpa using h01
  · intro hr qRef q
    exact quadTangent_le_mul_sq hr qRef q

/-- For `0 ≤ r`, the set of tangent values `{quadTangent r qRef q | qRef ∈ S}` at any fixed `q` is
bounded above by `r * q ^ 2`. -/
theorem bddAbove_image_quadTangent {r : ℝ} (hr : 0 ≤ r) (S : Set ℝ) (q : ℝ) :
    BddAbove ((fun qRef ↦ quadTangent r qRef q) '' S) := by
  refine ⟨r * q ^ 2, ?_⟩
  rintro _ ⟨qRef, -, rfl⟩
  exact quadTangent_le_mul_sq hr qRef q

/-- Scalar envelope equivalence: for `0 ≤ r` and `q ∈ S`, `r * q ^ 2 ≤ y` holds if and only if
`quadTangent r qRef q ≤ y` holds for all reference points `qRef ∈ S`. -/
theorem mul_sq_le_iff_forall_quadTangent_le {r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} {q : ℝ}
    (hq : q ∈ S) (y : ℝ) :
    r * q ^ 2 ≤ y ↔ ∀ qRef ∈ S, quadTangent r qRef q ≤ y := by
  constructor
  · intro hy qRef _
    exact (quadTangent_le_mul_sq hr qRef q).trans hy
  · intro h
    simpa using h q hq

/-- Scalar supremum envelope identity: for `0 ≤ r` and `q ∈ S`, the supremum of
`quadTangent r qRef q` over `qRef ∈ S` equals `r * q ^ 2`. -/
theorem csSup_quadTangent_eq_mul_sq {r : ℝ} (hr : 0 ≤ r) {S : Set ℝ} {q : ℝ} (hq : q ∈ S) :
    sSup ((fun qRef ↦ quadTangent r qRef q) '' S) = r * q ^ 2 := by
  refine IsGreatest.csSup_eq ⟨⟨q, hq, quadTangent_self r q⟩, ?_⟩
  rintro _ ⟨qRef, -, rfl⟩
  exact quadTangent_le_mul_sq hr qRef q

end ScalarQuadTangent

/-! ### Separable Vector Quadratic Epigraph and Set-Indexed Outer Approximation -/

section VectorQuadEpigraph

variable {E : Type*}

/-- Separable vector quadratic epigraph predicate `∀ e, r e * (q e) ^ 2 ≤ y e` over an index type
`E`. -/
@[expose]
def IsQuadEpigraph (r q y : E → ℝ) : Prop :=
  ∀ e, r e * (q e) ^ 2 ≤ y e

/-- Definitional unfolding of `IsQuadEpigraph`. -/
theorem isQuadEpigraph_def (r q y : E → ℝ) :
    IsQuadEpigraph r q y = (∀ e, r e * (q e) ^ 2 ≤ y e) :=
  rfl

/-- Characterization of `IsQuadEpigraph` in terms of coordinatewise quadratic inequalities. -/
@[grind =]
theorem isQuadEpigraph_iff {r q y : E → ℝ} :
    IsQuadEpigraph r q y ↔ ∀ e, r e * (q e) ^ 2 ≤ y e :=
  Iff.rfl

/-- Separable quadratic epigraph subset `{(q, y) | IsQuadEpigraph r q y}` of
`(E → ℝ) × (E → ℝ)`. -/
@[expose]
def quadEpigraphSet (r : E → ℝ) : Set ((E → ℝ) × (E → ℝ)) :=
  {z | IsQuadEpigraph r z.1 z.2}

/-- Definitional unfolding of `quadEpigraphSet`. -/
theorem quadEpigraphSet_def (r : E → ℝ) :
    quadEpigraphSet r = {z | IsQuadEpigraph r z.1 z.2} :=
  rfl

/-- Membership characterization of `quadEpigraphSet`. -/
@[grind =]
theorem mem_quadEpigraphSet_iff {r : E → ℝ} {z : (E → ℝ) × (E → ℝ)} :
    z ∈ quadEpigraphSet r ↔ ∀ e, r e * (z.1 e) ^ 2 ≤ z.2 e :=
  Iff.rfl

/-- Single-reference coordinatewise quadratic tangent cut predicate
`∀ e, quadTangent (r e) (qRef e) (q e) ≤ y e`. -/
@[expose]
def IsQuadTangentCut (r qRef q y : E → ℝ) : Prop :=
  ∀ e, quadTangent (r e) (qRef e) (q e) ≤ y e

/-- Definitional unfolding of `IsQuadTangentCut`. -/
theorem isQuadTangentCut_def (r qRef q y : E → ℝ) :
    IsQuadTangentCut r qRef q y = (∀ e, quadTangent (r e) (qRef e) (q e) ≤ y e) :=
  rfl

/-- Characterization of `IsQuadTangentCut` in terms of coordinatewise tangent inequalities. -/
@[grind =]
theorem isQuadTangentCut_iff {r qRef q y : E → ℝ} :
    IsQuadTangentCut r qRef q y ↔ ∀ e, quadTangent (r e) (qRef e) (q e) ≤ y e :=
  Iff.rfl

/-- Single-reference quadratic tangent cut set `{(q, y) | IsQuadTangentCut r qRef q y}`. -/
@[expose]
def quadTangentCutSet (r qRef : E → ℝ) : Set ((E → ℝ) × (E → ℝ)) :=
  {z | IsQuadTangentCut r qRef z.1 z.2}

/-- Definitional unfolding of `quadTangentCutSet`. -/
theorem quadTangentCutSet_def (r qRef : E → ℝ) :
    quadTangentCutSet r qRef = {z | IsQuadTangentCut r qRef z.1 z.2} :=
  rfl

/-- Membership characterization of `quadTangentCutSet`. -/
@[grind =]
theorem mem_quadTangentCutSet_iff {r qRef : E → ℝ} {z : (E → ℝ) × (E → ℝ)} :
    z ∈ quadTangentCutSet r qRef ↔ ∀ e, quadTangent (r e) (qRef e) (z.1 e) ≤ z.2 e :=
  Iff.rfl

/-- Set-indexed quadratic outer-approximation predicate over a family of reference vectors
`F : Set (E → ℝ)`. -/
@[expose]
def IsQuadOuterApprox (r : E → ℝ) (F : Set (E → ℝ)) (q y : E → ℝ) : Prop :=
  ∀ qRef ∈ F, IsQuadTangentCut r qRef q y

/-- Definitional unfolding of `IsQuadOuterApprox`. -/
theorem isQuadOuterApprox_def (r : E → ℝ) (F : Set (E → ℝ)) (q y : E → ℝ) :
    IsQuadOuterApprox r F q y = (∀ qRef ∈ F, IsQuadTangentCut r qRef q y) :=
  rfl

/-- Characterization of `IsQuadOuterApprox` across all reference vectors `qRef ∈ F` and
coordinates `e : E`. -/
@[grind =]
theorem isQuadOuterApprox_iff {r : E → ℝ} {F : Set (E → ℝ)} {q y : E → ℝ} :
    IsQuadOuterApprox r F q y ↔ ∀ qRef ∈ F, ∀ e, quadTangent (r e) (qRef e) (q e) ≤ y e :=
  Iff.rfl

/-- Set-indexed quadratic outer-approximation subset `{(q, y) | IsQuadOuterApprox r F q y}` of
`(E → ℝ) × (E → ℝ)`. -/
@[expose]
def quadOuterApproxSet (r : E → ℝ) (F : Set (E → ℝ)) : Set ((E → ℝ) × (E → ℝ)) :=
  {z | IsQuadOuterApprox r F z.1 z.2}

/-- Definitional unfolding of `quadOuterApproxSet`. -/
theorem quadOuterApproxSet_def (r : E → ℝ) (F : Set (E → ℝ)) :
    quadOuterApproxSet r F = {z | IsQuadOuterApprox r F z.1 z.2} :=
  rfl

/-- Membership characterization of `quadOuterApproxSet`. -/
@[grind =]
theorem mem_quadOuterApproxSet_iff {r : E → ℝ} {F : Set (E → ℝ)} {z : (E → ℝ) × (E → ℝ)} :
    z ∈ quadOuterApproxSet r F ↔
      ∀ qRef ∈ F, ∀ e, quadTangent (r e) (qRef e) (z.1 e) ≤ z.2 e :=
  Iff.rfl

/-- `quadOuterApproxSet r F` is the intersection of `quadTangentCutSet r qRef` over `qRef ∈ F`. -/
theorem quadOuterApproxSet_eq_biInter_quadTangentCutSet (r : E → ℝ) (F : Set (E → ℝ)) :
    quadOuterApproxSet r F = ⋂ qRef ∈ F, quadTangentCutSet r qRef := by
  ext z
  simp [mem_quadOuterApproxSet_iff, mem_quadTangentCutSet_iff]

/-- At a singleton reference set `{qRef}`, `quadOuterApproxSet` coincides with
`quadTangentCutSet`. -/
theorem quadOuterApproxSet_singleton (r qRef : E → ℝ) :
    quadOuterApproxSet r {qRef} = quadTangentCutSet r qRef := by
  ext z
  simp [mem_quadOuterApproxSet_iff, mem_quadTangentCutSet_iff]

/-- Under nonnegative weights `∀ e, 0 ≤ r e`, every quadratic epigraph pair satisfies every
single-reference tangent cut. -/
theorem IsQuadEpigraph.isQuadTangentCut {r q y : E → ℝ} (h : IsQuadEpigraph r q y)
    (hr : ∀ e, 0 ≤ r e) (qRef : E → ℝ) :
    IsQuadTangentCut r qRef q y := fun e ↦
  (quadTangent_le_mul_sq (hr e) (qRef e) (q e)).trans (h e)

/-- Under nonnegative weights `∀ e, 0 ≤ r e`, every quadratic epigraph pair satisfies the
set-indexed outer approximation for any reference set `F`. -/
theorem IsQuadEpigraph.isQuadOuterApprox {r q y : E → ℝ} (h : IsQuadEpigraph r q y)
    (hr : ∀ e, 0 ≤ r e) (F : Set (E → ℝ)) :
    IsQuadOuterApprox r F q y := fun qRef _ ↦
  h.isQuadTangentCut hr qRef

/-- Inclusion `quadEpigraphSet r ⊆ quadTangentCutSet r qRef` for nonnegative weights. -/
theorem quadEpigraphSet_subset_quadTangentCutSet {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (qRef : E → ℝ) :
    quadEpigraphSet r ⊆ quadTangentCutSet r qRef := fun _ hz ↦
  IsQuadEpigraph.isQuadTangentCut hz hr qRef

/-- Outer-approximation inclusion `quadEpigraphSet r ⊆ quadOuterApproxSet r F` for nonnegative
weights and arbitrary `F`. -/
theorem quadEpigraphSet_subset_quadOuterApproxSet {r : E → ℝ} (hr : ∀ e, 0 ≤ r e)
    (F : Set (E → ℝ)) :
    quadEpigraphSet r ⊆ quadOuterApproxSet r F := fun _ hz ↦
  IsQuadEpigraph.isQuadOuterApprox hz hr F

/-- Necessity of nonnegative weights for outer-approximation inclusion: if `F.Nonempty` and
`∃ e, r e < 0`, then `quadEpigraphSet r` is not contained in `quadOuterApproxSet r F`. -/
theorem not_quadEpigraphSet_subset_quadOuterApproxSet_of_exists_neg {r : E → ℝ} {F : Set (E → ℝ)}
    (hF : F.Nonempty) (hneg : ∃ e, r e < 0) :
    ¬ (quadEpigraphSet r ⊆ quadOuterApproxSet r F) := by
  rcases hF with ⟨qRef, hqRef⟩
  rcases hneg with ⟨e₀, he₀⟩
  intro hsub
  let q : E → ℝ := fun e ↦ qRef e + 1
  let y : E → ℝ := fun e ↦ r e * (q e) ^ 2
  have hmem : (q, y) ∈ quadEpigraphSet r := fun _ ↦ le_rfl
  have hout := hsub hmem qRef hqRef e₀
  have hrem := quad_sub_quadTangent_eq_mul_sq (r e₀) (qRef e₀) (q e₀)
  have hq : q e₀ - qRef e₀ = 1 := by simp [q]
  rw [hq, one_pow, mul_one] at hrem
  change quadTangent (r e₀) (qRef e₀) (q e₀) ≤ y e₀ at hout
  linarith

/-- Necessary and sufficient sign condition for outer-approximation inclusion when `F.Nonempty`:
`quadEpigraphSet r ⊆ quadOuterApproxSet r F` if and only if `∀ e, 0 ≤ r e`. -/
theorem quadEpigraphSet_subset_quadOuterApproxSet_iff {r : E → ℝ} {F : Set (E → ℝ)}
    (hF : F.Nonempty) :
    quadEpigraphSet r ⊆ quadOuterApproxSet r F ↔ ∀ e, 0 ≤ r e := by
  constructor
  · intro hsub e
    by_contra hlt
    exact not_quadEpigraphSet_subset_quadOuterApproxSet_of_exists_neg hF
      ⟨e, lt_of_not_ge hlt⟩ hsub
  · intro hr
    exact quadEpigraphSet_subset_quadOuterApproxSet hr F

/-- Antitonicity of `IsQuadOuterApprox` with respect to enlarging the reference set. -/
theorem IsQuadOuterApprox.mono {r : E → ℝ} {F₁ F₂ : Set (E → ℝ)} {q y : E → ℝ}
    (hF : F₁ ⊆ F₂) (h : IsQuadOuterApprox r F₂ q y) :
    IsQuadOuterApprox r F₁ q y := fun qRef hqRef ↦
  h qRef (hF hqRef)

/-- Adding linearization points shrinks the outer-approximation feasible set (`Antitone`). -/
theorem quadOuterApproxSet_antitone (r : E → ℝ) : Antitone (quadOuterApproxSet r) :=
  fun _ _ hF _ hz ↦ IsQuadOuterApprox.mono hF hz

/-- With no reference points, `IsQuadOuterApprox r ∅ q y` holds vacuously. -/
theorem isQuadOuterApprox_empty (r q y : E → ℝ) : IsQuadOuterApprox r ∅ q y := by
  simp [isQuadOuterApprox_iff]

/-- At `F = ∅`, `quadOuterApproxSet r ∅` is the entire product space. -/
theorem quadOuterApproxSet_empty (r : E → ℝ) : quadOuterApproxSet r ∅ = univ := by
  ext z
  simp [mem_quadOuterApproxSet_iff]

/-- Splitting `IsQuadOuterApprox` across `insert q₀ F`. -/
theorem isQuadOuterApprox_insert_iff (r q₀ : E → ℝ) (F : Set (E → ℝ)) (q y : E → ℝ) :
    IsQuadOuterApprox r (insert q₀ F) q y ↔
      IsQuadTangentCut r q₀ q y ∧ IsQuadOuterApprox r F q y := by
  simp [isQuadOuterApprox_iff, isQuadTangentCut_iff]

/-- Inserting a reference point intersects `quadOuterApproxSet r F` with
`quadTangentCutSet r q₀`. -/
theorem quadOuterApproxSet_insert (r q₀ : E → ℝ) (F : Set (E → ℝ)) :
    quadOuterApproxSet r (insert q₀ F) = quadTangentCutSet r q₀ ∩ quadOuterApproxSet r F := by
  ext z
  simp [mem_quadOuterApproxSet_iff, mem_quadTangentCutSet_iff]

/-- Linearizing at the zero reference vector `0 : E → ℝ` reduces the tangent cut to coordinatewise
nonnegativity `∀ e, 0 ≤ y e`. -/
theorem isQuadTangentCut_zero_ref_iff (r q y : E → ℝ) :
    IsQuadTangentCut r 0 q y ↔ ∀ e, 0 ≤ y e := by
  simp [isQuadTangentCut_iff]

/-- Outer approximation at `{0}` is equivalent to coordinatewise nonnegativity `∀ e, 0 ≤ y e`. -/
theorem isQuadOuterApprox_singleton_zero_iff (r q y : E → ℝ) :
    IsQuadOuterApprox r {0} q y ↔ ∀ e, 0 ≤ y e := by
  simp [isQuadOuterApprox_iff]

/-- A tangent cut centered at `q` itself enforces the exact quadratic epigraph inequality at `q`. -/
theorem IsQuadTangentCut.isQuadEpigraph_self {r q y : E → ℝ} (h : IsQuadTangentCut r q q y) :
    IsQuadEpigraph r q y := fun e ↦ by
  simpa using h e

/-- Self-membership exactness: if `q ∈ F` and `(q, y)` satisfies `IsQuadOuterApprox r F q y`, then
`(q, y)` belongs to the exact quadratic epigraph `IsQuadEpigraph r q y`. -/
theorem IsQuadOuterApprox.isQuadEpigraph_of_mem {r : E → ℝ} {F : Set (E → ℝ)} {q y : E → ℝ}
    (hq : q ∈ F) (h : IsQuadOuterApprox r F q y) :
    IsQuadEpigraph r q y :=
  (h q hq).isQuadEpigraph_self

/-- Intersection exactness: for nonnegative weights `∀ e, 0 ≤ r e`, intersecting the singleton
outer approximations over all `qRef : E → ℝ` recovers `quadEpigraphSet r` exactly. -/
theorem iInter_quadOuterApproxSet_singleton_eq {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    (⋂ qRef : E → ℝ, quadOuterApproxSet r {qRef}) = quadEpigraphSet r := by
  refine Subset.antisymm ?_ ?_
  · intro z hz
    have hself : z ∈ quadOuterApproxSet r {z.1} := mem_iInter.mp hz z.1
    exact IsQuadOuterApprox.isQuadEpigraph_of_mem (mem_singleton z.1) hself
  · exact subset_iInter fun qRef ↦ quadEpigraphSet_subset_quadOuterApproxSet hr {qRef}

/-- Full-space outer approximation coincides with `quadEpigraphSet r` when `∀ e, 0 ≤ r e`. -/
theorem quadOuterApproxSet_univ_eq {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    quadOuterApproxSet r univ = quadEpigraphSet r := by
  refine Subset.antisymm (fun z hz ↦ IsQuadOuterApprox.isQuadEpigraph_of_mem (mem_univ z.1) hz) ?_
  exact quadEpigraphSet_subset_quadOuterApproxSet hr univ

/-- Every single-reference tangent cut set `quadTangentCutSet r qRef` is convex in
`(E → ℝ) × (E → ℝ)` without any sign assumption on `r`. -/
theorem convex_quadTangentCutSet (r qRef : E → ℝ) : Convex ℝ (quadTangentCutSet r qRef) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab e
  change quadTangent (r e) (qRef e) (a * z₁.1 e + b * z₂.1 e) ≤ a * z₁.2 e + b * z₂.2 e
  rw [quadTangent_affine_comb (r e) (qRef e) hab (z₁.1 e) (z₂.1 e)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hz₁ e) ha) (mul_le_mul_of_nonneg_left (hz₂ e) hb)

/-- Every set-indexed outer-approximation set `quadOuterApproxSet r F` is convex in
`(E → ℝ) × (E → ℝ)` for arbitrary weights `r` and reference family `F`. -/
theorem convex_quadOuterApproxSet (r : E → ℝ) (F : Set (E → ℝ)) :
    Convex ℝ (quadOuterApproxSet r F) := by
  rw [quadOuterApproxSet_eq_biInter_quadTangentCutSet]
  exact convex_iInter fun qRef ↦ convex_iInter fun _ ↦ convex_quadTangentCutSet r qRef

/-- For nonnegative weights `∀ e, 0 ≤ r e`, `quadEpigraphSet r` is convex in
`(E → ℝ) × (E → ℝ)`. -/
theorem convex_quadEpigraphSet {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) :
    Convex ℝ (quadEpigraphSet r) := by
  rw [← iInter_quadOuterApproxSet_singleton_eq hr]
  exact convex_iInter fun qRef ↦ convex_quadOuterApproxSet r {qRef}

/-- Necessity of nonnegative weights for epigraph convexity: if `∃ e, r e < 0`, then
`quadEpigraphSet r` is not convex. -/
theorem not_convex_quadEpigraphSet_of_exists_neg {r : E → ℝ} (hneg : ∃ e, r e < 0) :
    ¬ Convex ℝ (quadEpigraphSet r) := by
  classical
  rcases hneg with ⟨e₀, he₀⟩
  intro hconv
  let z₁ : (E → ℝ) × (E → ℝ) :=
    (fun e ↦ if e = e₀ then -1 else 0, fun e ↦ if e = e₀ then r e₀ else 0)
  let z₂ : (E → ℝ) × (E → ℝ) :=
    (fun e ↦ if e = e₀ then 1 else 0, fun e ↦ if e = e₀ then r e₀ else 0)
  have hz₁ : z₁ ∈ quadEpigraphSet r := by
    intro e
    rcases eq_or_ne e e₀ with rfl | hne <;> simp [z₁, *]
  have hz₂ : z₂ ∈ quadEpigraphSet r := by
    intro e
    rcases eq_or_ne e e₀ with rfl | hne <;> simp [z₂, *]
  have hmid : (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂ ∈ quadEpigraphSet r :=
    hconv hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
  have hmid_e₀ := hmid e₀
  simp only [z₁, z₂, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte] at hmid_e₀
  linarith

/-- Exact characterization of epigraph convexity: `quadEpigraphSet r` is convex if and only if
`∀ e, 0 ≤ r e`. -/
theorem convex_quadEpigraphSet_iff {r : E → ℝ} :
    Convex ℝ (quadEpigraphSet r) ↔ ∀ e, 0 ≤ r e := by
  constructor
  · intro hconv e
    by_contra hlt
    exact not_convex_quadEpigraphSet_of_exists_neg ⟨e, lt_of_not_ge hlt⟩ hconv
  · exact convex_quadEpigraphSet

/-- `quadEpigraphSet r` is closed in the product topology on `(E → ℝ) × (E → ℝ)` for any `r`. -/
theorem isClosed_quadEpigraphSet (r : E → ℝ) : IsClosed (quadEpigraphSet r) := by
  have heq : quadEpigraphSet r =
      ⋂ e : E, {z : (E → ℝ) × (E → ℝ) | r e * (z.1 e) ^ 2 ≤ z.2 e} := by
    ext z
    simp [mem_quadEpigraphSet_iff]
  rw [heq]
  refine isClosed_iInter fun e ↦ isClosed_le ?_ ?_
  · exact continuous_const.mul (((continuous_apply e).comp continuous_fst).pow 2)
  · exact (continuous_apply e).comp continuous_snd

/-- `quadTangentCutSet r qRef` is closed in the product topology on `(E → ℝ) × (E → ℝ)`. -/
theorem isClosed_quadTangentCutSet (r qRef : E → ℝ) : IsClosed (quadTangentCutSet r qRef) := by
  have heq : quadTangentCutSet r qRef =
      ⋂ e : E, {z : (E → ℝ) × (E → ℝ) | quadTangent (r e) (qRef e) (z.1 e) ≤ z.2 e} := by
    ext z
    simp [mem_quadTangentCutSet_iff]
  rw [heq]
  refine isClosed_iInter fun e ↦ isClosed_le ?_ ?_
  · have hq : Continuous (fun z : (E → ℝ) × (E → ℝ) ↦ z.1 e) :=
      (continuous_apply e).comp continuous_fst
    exact continuous_const.mul (continuous_const.add (continuous_const.mul hq))
  · exact (continuous_apply e).comp continuous_snd

/-- `quadOuterApproxSet r F` is closed in the product topology on `(E → ℝ) × (E → ℝ)` for any `r`
and `F`. -/
theorem isClosed_quadOuterApproxSet (r : E → ℝ) (F : Set (E → ℝ)) :
    IsClosed (quadOuterApproxSet r F) := by
  rw [quadOuterApproxSet_eq_biInter_quadTangentCutSet]
  exact isClosed_biInter fun qRef _ ↦ isClosed_quadTangentCutSet r qRef

/-- One-step quadratic epigraph violation bound: if `(q, y)` satisfies the tangent cut centered at
`qRef`, then `r e * (q e) ^ 2 - y e ≤ r e * (q e - qRef e) ^ 2` at every coordinate `e`. -/
theorem IsQuadTangentCut.violation_le_mul_sq_sub {r qRef q y : E → ℝ}
    (h : IsQuadTangentCut r qRef q y) (e : E) :
    r e * (q e) ^ 2 - y e ≤ r e * (q e - qRef e) ^ 2 := by
  have hcut := h e
  have hrem := quad_sub_quadTangent_eq_mul_sq (r e) (qRef e) (q e)
  linarith

/-- Positive-part quadratic epigraph violation bound: if `(q, y)` satisfies the tangent cut at
`qRef` and `0 ≤ r e`, then `max 0 (r e * (q e) ^ 2 - y e) ≤ r e * (q e - qRef e) ^ 2`. -/
theorem IsQuadTangentCut.posPart_violation_le_mul_sq_sub {r qRef q y : E → ℝ}
    (h : IsQuadTangentCut r qRef q y) {e : E} (hre : 0 ≤ r e) :
    max 0 (r e * (q e) ^ 2 - y e) ≤ r e * (q e - qRef e) ^ 2 :=
  max_le (mul_nonneg hre (sq_nonneg (q e - qRef e))) (h.violation_le_mul_sq_sub e)

/-- Set-indexed one-step quadratic violation bound relative to any reference `qRef ∈ F`. -/
theorem IsQuadOuterApprox.violation_le_mul_sq_sub {r : E → ℝ} {F : Set (E → ℝ)}
    {qRef q y : E → ℝ} (h : IsQuadOuterApprox r F q y) (hqRef : qRef ∈ F) (e : E) :
    r e * (q e) ^ 2 - y e ≤ r e * (q e - qRef e) ^ 2 :=
  (h qRef hqRef).violation_le_mul_sq_sub e

/-- Set-indexed positive-part violation bound relative to any `qRef ∈ F` when `0 ≤ r e`. -/
theorem IsQuadOuterApprox.posPart_violation_le_mul_sq_sub {r : E → ℝ} {F : Set (E → ℝ)}
    {qRef q y : E → ℝ} (h : IsQuadOuterApprox r F q y) (hqRef : qRef ∈ F) {e : E}
    (hre : 0 ≤ r e) :
    max 0 (r e * (q e) ^ 2 - y e) ≤ r e * (q e - qRef e) ^ 2 :=
  (h qRef hqRef).posPart_violation_le_mul_sq_sub hre

end VectorQuadEpigraph

/-! ### Linear-Operator Composite Quadratic Loss, Gradient, and Taylor Linearization -/

section CompositeQuadLoss

variable {N E : Type*} [Fintype N] [Fintype E]

/-- Composite quadratic loss `∑ e, r e * ((Φ *ᵥ p) e) ^ 2` pulled back along a linear operator
`Φ : Matrix E N ℝ`. -/
@[expose]
def compositeQuadLoss (r : E → ℝ) (Φ : Matrix E N ℝ) (p : N → ℝ) : ℝ :=
  ∑ e, r e * ((Φ *ᵥ p) e) ^ 2

/-- Definitional unfolding of `compositeQuadLoss`. -/
theorem compositeQuadLoss_def (r : E → ℝ) (Φ : Matrix E N ℝ) (p : N → ℝ) :
    compositeQuadLoss r Φ p = ∑ e, r e * ((Φ *ᵥ p) e) ^ 2 :=
  rfl

@[simp, grind =]
theorem compositeQuadLoss_zero (r : E → ℝ) (Φ : Matrix E N ℝ) :
    compositeQuadLoss r Φ 0 = 0 := by
  simp [compositeQuadLoss]

@[simp, grind =]
theorem compositeQuadLoss_zero_weights (Φ : Matrix E N ℝ) (p : N → ℝ) :
    compositeQuadLoss 0 Φ p = 0 := by
  simp [compositeQuadLoss]

@[simp, grind =]
theorem compositeQuadLoss_zero_matrix (r : E → ℝ) (p : N → ℝ) :
    compositeQuadLoss r 0 p = 0 := by
  simp [compositeQuadLoss]

@[simp, grind =]
theorem compositeQuadLoss_neg (r : E → ℝ) (Φ : Matrix E N ℝ) (p : N → ℝ) :
    compositeQuadLoss r Φ (-p) = compositeQuadLoss r Φ p := by
  simp [compositeQuadLoss, mulVec_neg]

/-- Degree-two scalar homogeneity `L_{r,Φ}(c • p) = c ^ 2 * L_{r,Φ}(p)`. -/
theorem compositeQuadLoss_smul (r : E → ℝ) (Φ : Matrix E N ℝ) (c : ℝ) (p : N → ℝ) :
    compositeQuadLoss r Φ (c • p) = c ^ 2 * compositeQuadLoss r Φ p := by
  rw [compositeQuadLoss, compositeQuadLoss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Nonnegativity of `compositeQuadLoss r Φ p` when `∀ e, 0 ≤ r e`. -/
theorem compositeQuadLoss_nonneg {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (Φ : Matrix E N ℝ)
    (p : N → ℝ) :
    0 ≤ compositeQuadLoss r Φ p :=
  Finset.sum_nonneg fun e _ ↦ mul_nonneg (hr e) (sq_nonneg ((Φ *ᵥ p) e))

/-- Gradient vector `(2 : ℝ) • (Φᵀ *ᵥ fun e ↦ r e * (Φ *ᵥ pRef) e)` of `compositeQuadLoss r Φ` at
`pRef`. -/
@[expose]
def compositeQuadGrad (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef : N → ℝ) : N → ℝ :=
  (2 : ℝ) • (Φᵀ *ᵥ fun e ↦ r e * (Φ *ᵥ pRef) e)

/-- Definitional unfolding of `compositeQuadGrad`. -/
theorem compositeQuadGrad_def (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef : N → ℝ) :
    compositeQuadGrad r Φ pRef = (2 : ℝ) • (Φᵀ *ᵥ fun e ↦ r e * (Φ *ᵥ pRef) e) :=
  rfl

/-- Explicit coordinate formula `(compositeQuadGrad r Φ pRef) i = ∑ e, 2 * (r e * (Φ *ᵥ pRef) e) *
Φ e i`. -/
@[simp, grind =]
theorem compositeQuadGrad_apply (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef : N → ℝ) (i : N) :
    compositeQuadGrad r Φ pRef i = ∑ e, 2 * (r e * (Φ *ᵥ pRef) e) * Φ e i := by
  rw [compositeQuadGrad, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [transpose_apply]
  ring

@[simp, grind =]
theorem compositeQuadGrad_zero (r : E → ℝ) (Φ : Matrix E N ℝ) :
    compositeQuadGrad r Φ 0 = 0 := by
  ext i
  simp

/-- Scalar homogeneity of `compositeQuadGrad` in `pRef`. -/
theorem compositeQuadGrad_smul (r : E → ℝ) (Φ : Matrix E N ℝ) (c : ℝ) (pRef : N → ℝ) :
    compositeQuadGrad r Φ (c • pRef) = c • compositeQuadGrad r Φ pRef := by
  ext i
  simp only [compositeQuadGrad_apply, Pi.smul_apply, smul_eq_mul, mulVec_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Additivity of `compositeQuadGrad` in `pRef`. -/
theorem compositeQuadGrad_add (r : E → ℝ) (Φ : Matrix E N ℝ) (p₁ p₂ : N → ℝ) :
    compositeQuadGrad r Φ (p₁ + p₂) = compositeQuadGrad r Φ p₁ + compositeQuadGrad r Φ p₂ := by
  ext i
  simp only [compositeQuadGrad_apply, Pi.add_apply, mulVec_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- Inner product of `compositeQuadGrad r Φ pRef` against any direction `v : N → ℝ`. -/
theorem compositeQuadGrad_dotProduct (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef v : N → ℝ) :
    compositeQuadGrad r Φ pRef ⬝ᵥ v = ∑ e, 2 * r e * (Φ *ᵥ pRef) e * (Φ *ᵥ v) e := by
  calc
    compositeQuadGrad r Φ pRef ⬝ᵥ v
      = ∑ i, (∑ e, 2 * (r e * (Φ *ᵥ pRef) e) * Φ e i) * v i := by
          simp [dotProduct]
    _ = ∑ i, ∑ e, 2 * r e * (Φ *ᵥ pRef) e * (Φ e i * v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ ↦ by ring
    _ = ∑ e, ∑ i, 2 * r e * (Φ *ᵥ pRef) e * (Φ e i * v i) := Finset.sum_comm
    _ = ∑ e, 2 * r e * (Φ *ᵥ pRef) e * (Φ *ᵥ v) e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [← Finset.mul_sum]
          rfl

/-- Homogeneous degree-two Euler identity: `compositeQuadGrad r Φ pRef ⬝ᵥ pRef =
2 * compositeQuadLoss r Φ pRef`. -/
theorem compositeQuadGrad_dotProduct_self (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef : N → ℝ) :
    compositeQuadGrad r Φ pRef ⬝ᵥ pRef = 2 * compositeQuadLoss r Φ pRef := by
  rw [compositeQuadGrad_dotProduct, compositeQuadLoss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- First-order Taylor affine approximation of `compositeQuadLoss r Φ` centered at `pRef`. -/
@[expose]
def compositeQuadLinearization (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef p : N → ℝ) : ℝ :=
  compositeQuadLoss r Φ pRef + compositeQuadGrad r Φ pRef ⬝ᵥ (p - pRef)

/-- Definitional unfolding of `compositeQuadLinearization`. -/
theorem compositeQuadLinearization_def (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef p : N → ℝ) :
    compositeQuadLinearization r Φ pRef p =
      compositeQuadLoss r Φ pRef + compositeQuadGrad r Φ pRef ⬝ᵥ (p - pRef) :=
  rfl

@[simp, grind =]
theorem compositeQuadLinearization_self (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef : N → ℝ) :
    compositeQuadLinearization r Φ pRef pRef = compositeQuadLoss r Φ pRef := by
  simp [compositeQuadLinearization]

@[simp, grind =]
theorem compositeQuadLinearization_zero_ref (r : E → ℝ) (Φ : Matrix E N ℝ) (p : N → ℝ) :
    compositeQuadLinearization r Φ 0 p = 0 := by
  simp [compositeQuadLinearization]

/-- Constant-offset affine form of `compositeQuadLinearization`: the constant term equals
`-compositeQuadLoss r Φ pRef`. -/
theorem compositeQuadLinearization_eq_neg_loss_add_dotProduct (r : E → ℝ) (Φ : Matrix E N ℝ)
    (pRef p : N → ℝ) :
    compositeQuadLinearization r Φ pRef p =
      -compositeQuadLoss r Φ pRef + compositeQuadGrad r Φ pRef ⬝ᵥ p := by
  rw [compositeQuadLinearization, dotProduct_sub, compositeQuadGrad_dotProduct_self]
  ring

/-- The composite Taylor linearization equals the sum of coordinatewise scalar quadratic tangents
along `Φ *ᵥ pRef` and `Φ *ᵥ p`. -/
theorem compositeQuadLinearization_eq_sum_quadTangent (r : E → ℝ) (Φ : Matrix E N ℝ)
    (pRef p : N → ℝ) :
    compositeQuadLinearization r Φ pRef p =
      ∑ e, quadTangent (r e) ((Φ *ᵥ pRef) e) ((Φ *ᵥ p) e) := by
  rw [compositeQuadLinearization_eq_neg_loss_add_dotProduct, compositeQuadLoss,
    compositeQuadGrad_dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [quadTangent]
  ring

/-- Exact quadratic Taylor remainder: `compositeQuadLoss r Φ p -
compositeQuadLinearization r Φ pRef p = compositeQuadLoss r Φ (p - pRef)`. -/
theorem compositeQuadLoss_sub_linearization (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef p : N → ℝ) :
    compositeQuadLoss r Φ p - compositeQuadLinearization r Φ pRef p =
      compositeQuadLoss r Φ (p - pRef) := by
  rw [compositeQuadLinearization_eq_sum_quadTangent, compositeQuadLoss, compositeQuadLoss,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [quad_sub_quadTangent_eq_mul_sq, mulVec_sub, Pi.sub_apply]

/-- Global affine lower bound: when `∀ e, 0 ≤ r e`, `compositeQuadLinearization r Φ pRef p`
under-estimates `compositeQuadLoss r Φ p` for all `pRef, p : N → ℝ`. -/
theorem compositeQuadLinearization_le {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (Φ : Matrix E N ℝ)
    (pRef p : N → ℝ) :
    compositeQuadLinearization r Φ pRef p ≤ compositeQuadLoss r Φ p := by
  have hrem := compositeQuadLoss_sub_linearization r Φ pRef p
  have hnonneg := compositeQuadLoss_nonneg hr Φ (p - pRef)
  linarith

/-- Global convexity of `compositeQuadLoss r Φ` on `N → ℝ` when `∀ e, 0 ≤ r e`. -/
theorem convexOn_univ_compositeQuadLoss {r : E → ℝ} (hr : ∀ e, 0 ≤ r e) (Φ : Matrix E N ℝ) :
    ConvexOn ℝ univ (compositeQuadLoss r Φ) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  let pBar : N → ℝ := a • p₁ + b • p₂
  have h₁ := compositeQuadLinearization_le hr Φ pBar p₁
  have h₂ := compositeQuadLinearization_le hr Φ pBar p₂
  have hcomb :
      a * compositeQuadLinearization r Φ pBar p₁ +
        b * compositeQuadLinearization r Φ pBar p₂ =
        compositeQuadLoss r Φ pBar := by
    simp only [compositeQuadLinearization]
    have hzero : a • (p₁ - pBar) + b • (p₂ - pBar) = 0 := by
      ext i
      simp only [pBar, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    have hdot :
        a * (compositeQuadGrad r Φ pBar ⬝ᵥ (p₁ - pBar)) +
          b * (compositeQuadGrad r Φ pBar ⬝ᵥ (p₂ - pBar)) = 0 := by
      change a • (compositeQuadGrad r Φ pBar ⬝ᵥ (p₁ - pBar)) +
          b • (compositeQuadGrad r Φ pBar ⬝ᵥ (p₂ - pBar)) = 0
      rw [← dotProduct_smul, ← dotProduct_smul, ← dotProduct_add, hzero, dotProduct_zero]
    calc
      a * (compositeQuadLoss r Φ pBar + compositeQuadGrad r Φ pBar ⬝ᵥ (p₁ - pBar)) +
          b * (compositeQuadLoss r Φ pBar + compositeQuadGrad r Φ pBar ⬝ᵥ (p₂ - pBar))
        = (a + b) * compositeQuadLoss r Φ pBar +
            (a * (compositeQuadGrad r Φ pBar ⬝ᵥ (p₁ - pBar)) +
              b * (compositeQuadGrad r Φ pBar ⬝ᵥ (p₂ - pBar))) := by ring
      _ = compositeQuadLoss r Φ pBar := by rw [hab, hdot]; ring
  have hle :
      a * compositeQuadLinearization r Φ pBar p₁ +
        b * compositeQuadLinearization r Φ pBar p₂ ≤
        a * compositeQuadLoss r Φ p₁ + b * compositeQuadLoss r Φ p₂ :=
    add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
  simpa only [smul_eq_mul, pBar, hcomb] using hle

/-- Directional derivative of `compositeQuadLoss r Φ` along an affine line `s ↦ pRef + s • d` at
any parameter `t : ℝ`. -/
theorem hasDerivAt_compositeQuadLoss_line (r : E → ℝ) (Φ : Matrix E N ℝ) (pRef d : N → ℝ)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ compositeQuadLoss r Φ (pRef + s • d))
      (compositeQuadGrad r Φ (pRef + t • d) ⬝ᵥ d) t := by
  have hcoord : ∀ (s : ℝ) (e : E),
      (Φ *ᵥ (pRef + s • d)) e = (Φ *ᵥ pRef) e + s * (Φ *ᵥ d) e := fun s e ↦ by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ e ∈ (Finset.univ : Finset E),
      HasDerivAt (fun s : ℝ ↦ r e * ((Φ *ᵥ (pRef + s • d)) e) ^ 2)
        (2 * r e * (Φ *ᵥ (pRef + t • d)) e * (Φ *ᵥ d) e) t := by
    intro e _
    have hinner : HasDerivAt (fun s : ℝ ↦ (Φ *ᵥ pRef) e + s * (Φ *ᵥ d) e) ((Φ *ᵥ d) e) t := by
      simpa using ((hasDerivAt_id t).mul_const ((Φ *ᵥ d) e)).const_add ((Φ *ᵥ pRef) e)
    have hcomp := (hinner.pow 2).const_mul (r e)
    have hcomp' :
        HasDerivAt (fun s : ℝ ↦ r e * ((Φ *ᵥ pRef) e + s * (Φ *ᵥ d) e) ^ 2)
          (2 * r e * (Φ *ᵥ (pRef + t • d)) e * (Φ *ᵥ d) e) t :=
      hcomp.congr_deriv (by rw [hcoord t e]; ring)
    exact hcomp'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp
      rw [hcoord s e])
  have hsum := HasDerivAt.fun_sum hterm
  rw [← compositeQuadGrad_dotProduct] at hsum
  exact hsum

/-- Directional derivative of `compositeQuadLoss r Φ` at `t = 0`:
`(d/ds) L_{r,Φ}(pRef + s • d) |_{s = 0} = compositeQuadGrad r Φ pRef ⬝ᵥ d`. -/
theorem hasDerivAt_compositeQuadLoss_line_zero (r : E → ℝ) (Φ : Matrix E N ℝ)
    (pRef d : N → ℝ) :
    HasDerivAt (fun s : ℝ ↦ compositeQuadLoss r Φ (pRef + s • d))
      (compositeQuadGrad r Φ pRef ⬝ᵥ d) 0 := by
  simpa using hasDerivAt_compositeQuadLoss_line r Φ pRef d 0

/-- Sign-reversal discrepancy formula: replacing `compositeQuadGrad` with `-compositeQuadGrad` in
the first-order Taylor expansion shifts the constant term from `-L(pRef)` to `3 * L(pRef)` and
negates the linear slope. -/
theorem compositeQuadLoss_add_neg_grad_dotProduct_sub (r : E → ℝ) (Φ : Matrix E N ℝ)
    (pRef p : N → ℝ) :
    compositeQuadLoss r Φ pRef + (-compositeQuadGrad r Φ pRef) ⬝ᵥ (p - pRef) =
      3 * compositeQuadLoss r Φ pRef - compositeQuadGrad r Φ pRef ⬝ᵥ p := by
  rw [neg_dotProduct, dotProduct_sub, compositeQuadGrad_dotProduct_self]
  ring

/-- Whenever `0 < compositeQuadLoss r Φ pRef`, negating the gradient sign strictly violates
lower-bound validity at `p = 0`. -/
theorem compositeQuadLoss_lt_neg_grad_linearization_zero {r : E → ℝ} (Φ : Matrix E N ℝ)
    {pRef : N → ℝ} (hpos : 0 < compositeQuadLoss r Φ pRef) :
    compositeQuadLoss r Φ 0 <
      compositeQuadLoss r Φ pRef + (-compositeQuadGrad r Φ pRef) ⬝ᵥ (0 - pRef) := by
  rw [compositeQuadLoss_add_neg_grad_dotProduct_sub, compositeQuadLoss_zero, dotProduct_zero]
  linarith

end CompositeQuadLoss

/-! ### Concrete Two-Dimensional Positive and Sharpness Benchmarks (`Fin 2`) -/

section FinTwoBenchmarks

/-- Concrete `Fin 2` composite quadratic benchmark verifying positive loss evaluation, gradient,
Euler homogeneity, strict first-order Taylor under-estimation, exact remainder `27`, and strict
failure of the sign-negated affine expression at `0`. -/
private theorem twoDimCouplingMatrix_compositeQuadLoss_benchmark :
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 2]]
    let r : Fin 2 → ℝ := ![2, 3]
    let pRef : Fin 2 → ℝ := ![1, -1]
    let p : Fin 2 → ℝ := ![2, 0]
    compositeQuadLoss r Φ pRef = 11 ∧
      compositeQuadGrad r Φ pRef = ![2, -20] ∧
      compositeQuadGrad r Φ pRef ⬝ᵥ pRef = 22 ∧
      compositeQuadLinearization r Φ pRef p = -7 ∧
      compositeQuadLoss r Φ p = 20 ∧
      compositeQuadLoss r Φ (p - pRef) = 27 ∧
      compositeQuadLinearization r Φ pRef p < compositeQuadLoss r Φ p ∧
      compositeQuadLoss r Φ 0 <
        compositeQuadLoss r Φ pRef + (-compositeQuadGrad r Φ pRef) ⬝ᵥ (0 - pRef) := by
  dsimp only
  let Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 2]]
  have href : compositeQuadLoss ![2, 3] Φ ![1, -1] = 11 := by
    norm_num [Φ, compositeQuadLoss, mulVec, dotProduct, Fin.sum_univ_two]
  have hgrad : compositeQuadGrad ![2, 3] Φ ![1, -1] = ![2, -20] := by
    ext i
    fin_cases i <;>
      norm_num [Φ, compositeQuadGrad_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have heuler : compositeQuadGrad ![2, 3] Φ ![1, -1] ⬝ᵥ ![1, -1] = 22 := by
    rw [compositeQuadGrad_dotProduct_self, href]
    norm_num
  have hlin : compositeQuadLinearization ![2, 3] Φ ![1, -1] ![2, 0] = -7 := by
    norm_num [Φ, compositeQuadLinearization, compositeQuadLoss, compositeQuadGrad_apply,
      mulVec, dotProduct, Fin.sum_univ_two]
  have hp : compositeQuadLoss ![2, 3] Φ ![2, 0] = 20 := by
    norm_num [Φ, compositeQuadLoss, mulVec, dotProduct, Fin.sum_univ_two]
  have hrem : compositeQuadLoss ![2, 3] Φ (![2, 0] - ![1, -1]) = 27 := by
    rw [← compositeQuadLoss_sub_linearization, hp, hlin]
    norm_num
  refine ⟨href, hgrad, heuler, hlin, hp, hrem, by linarith, ?_⟩
  exact compositeQuadLoss_lt_neg_grad_linearization_zero Φ (by linarith)

/-- Concrete `Fin 2` mixed-sign benchmark `r = ![1, -2]` showing simultaneously that
`quadOuterApproxSet r {![1, 1]}` remains convex, whereas `quadEpigraphSet r` is nonconvex and fails
the outer-approximation inclusion `quadEpigraphSet r ⊆ quadOuterApproxSet r {![1, 1]}`. -/
private theorem fin_two_mixed_sign_quadEpigraphSet_counterexample :
    let r : Fin 2 → ℝ := ![1, -2]
    Convex ℝ (quadOuterApproxSet r {![1, 1]}) ∧
      ¬ Convex ℝ (quadEpigraphSet r) ∧
      ¬ (quadEpigraphSet r ⊆ quadOuterApproxSet r {![1, 1]}) := by
  dsimp only
  refine ⟨convex_quadOuterApproxSet ![1, -2] {![1, 1]}, ?_, ?_⟩
  · refine not_convex_quadEpigraphSet_of_exists_neg ⟨1, ?_⟩
    norm_num
  · intro hsub
    have hzero : ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) ∈ quadEpigraphSet ![1, -2] := by
      intro e
      fin_cases e <;> simp
    have hout := hsub hzero ![1, 1] (mem_singleton ![1, 1]) 1
    simp only [Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, quadTangent] at hout
    linarith

end FinTwoBenchmarks

end PaperLib.Optimization
