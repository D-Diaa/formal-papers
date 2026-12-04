module

public import PaperLib.Geometry.FractionalPerimeter.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Geometry.FractionalPerimeter.GraphComparison
import PaperLib.Geometry.FractionalPerimeter.GraphEulerLagrange
import PaperLib.Geometry.FractionalPerimeter.HalfSpace
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Nonlocal Minimal Graphs and DSV Stickiness Pillars

This module develops the `C^{1,α}` boundary regularity predicate
`PaperLib.MeasureTheory.IsC1AlphaOn` under standard Lean axioms, its algebraic and invariance API,
linear-isometry invariance of local fractional almost minimality, base-case witnesses and
hypothesis-sharpness counterexamples under standard Lean axioms, and the canonical pillars of
Dipierro--Savin--Valdinoci (2016, 2020), Lombardini (2018), Barrios--Figalli--Valdinoci (2014),
and Cabré--Cozzi (2019) for two-dimensional nonlocal `s`-minimal graphs, deriving the genericity of
stickiness from boundary `C^{1,η}` regularity, graph comparison, and the nonlocal Euler--Lagrange
equation.

## Main definitions

* `PaperLib.MeasureTheory.IsC1AlphaOn`: proved under standard Lean axioms, the `C^{1,α}`
  regularity predicate
  `ContDiffOn ℝ 1 u S ∧ ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (derivWithin u S) S`.

## Main results

* `PaperLib.MeasureTheory.isC1AlphaOn_const`, `PaperLib.MeasureTheory.isC1AlphaOn_id`,
  `PaperLib.MeasureTheory.IsC1AlphaOn.smul`, `PaperLib.MeasureTheory.IsC1AlphaOn.neg`,
  `PaperLib.MeasureTheory.IsC1AlphaOn.add`, `PaperLib.MeasureTheory.IsC1AlphaOn.sub`,
  `PaperLib.MeasureTheory.IsC1AlphaOn.mono`, `PaperLib.MeasureTheory.IsC1AlphaOn.mono_exponent`,
  and `PaperLib.MeasureTheory.IsC1AlphaOn.comp_neg`: algebraic, restriction, reflection, and
  exponent-monotonicity API for `PaperLib.MeasureTheory.IsC1AlphaOn`.
* `PaperLib.MeasureTheory.nonlocalInteraction_preimage_linearIsometryEquiv`,
  `PaperLib.MeasureTheory.fractionalPerimeter_preimage_linearIsometryEquiv`,
  `PaperLib.MeasureTheory.IsFractionalAlmostMinimalOn.preimage_linearIsometryEquiv`, and
  `PaperLib.MeasureTheory.IsFractionalLocallyAlmostMinimal.preimage_linearIsometryEquiv`:
  linear-isometry invariance of nonlocal interaction, fractional perimeter, and fractional almost
  minimality.
* Base cases and hypothesis-sharpness counterexamples under standard Lean axioms:
  `PaperLib.MeasureTheory.isFractionalLocallyAlmostMinimal_const_subgraph`,
  `PaperLib.MeasureTheory.not_isC1AlphaOn_abs`, `PaperLib.MeasureTheory.not_isC1AlphaOn_step`, and
  `PaperLib.MeasureTheory.not_stickiness_of_zero_perturbation` (together with unnamed `example`
  witnesses for constant minimal graphs).
* Canonical `megatheorem`s and `@[megatheorem_corollary]` theorems:
  * `PaperLib.MeasureTheory.dipierro_savin_valdinoci_exists_minimalGraph`
  * `PaperLib.MeasureTheory.dipierro_savin_valdinoci_cont_implies_diff`
  * `PaperLib.MeasureTheory.dipierro_savin_valdinoci_genericity_stickiness`
  * `PaperLib.MeasureTheory.dipierro_savin_valdinoci_genericity_stickiness_right`

## Implementation notes

On the unbounded 2D vertical strip `(a, b) × ℝ`, genuine nonlocal minimal graphs satisfy
`MeasureTheory.IsFractionalLocallyAlmostMinimal s 0` rather than finite-energy
`MeasureTheory.IsFractionalMinimizerOn`, since `MeasureTheory.fractionalPerimeter` on `(a, b) × ℝ`
is `⊤` (see `MeasureTheory.isFractionalLocallyAlmostMinimal_halfPlane_strip` and
`MeasureTheory.fractionalPerimeter_halfPlane_strip_eq_top`).

This module corresponds 1-to-1:
* `\label{def:fp-c1alpha}`: `PaperLib.MeasureTheory.IsC1AlphaOn`
* `\label{prop:fp-c1alpha-isometry}`: `PaperLib.MeasureTheory.IsC1AlphaOn` API and linear-isometry
  invariance
* `\label{thm:fp-dsv-exists-minimal-graph}`:
  `PaperLib.MeasureTheory.dipierro_savin_valdinoci_exists_minimalGraph`
* `\label{thm:fp-dsv-cont-implies-diff}`:
  `PaperLib.MeasureTheory.dipierro_savin_valdinoci_cont_implies_diff`
* `\label{thm:fp-dsv-genericity-stickiness}`:
  `PaperLib.MeasureTheory.dipierro_savin_valdinoci_genericity_stickiness`,
  `PaperLib.MeasureTheory.dipierro_savin_valdinoci_genericity_stickiness_right`
* `\label{ex:fp-c1alpha-sharpness}`:
  `PaperLib.MeasureTheory.isFractionalLocallyAlmostMinimal_const_subgraph`,
  `PaperLib.MeasureTheory.not_isC1AlphaOn_abs`, `PaperLib.MeasureTheory.not_isC1AlphaOn_step`,
  `PaperLib.MeasureTheory.not_stickiness_of_zero_perturbation`

## References

* S. Dipierro, O. Savin, and E. Valdinoci, *Graph properties for nonlocal minimal surfaces*,
  Calc. Var. Partial Differential Equations **55** (2016), Art. 86,
  `doi:10.1007/s00526-016-1020-9`.
* S. Dipierro, O. Savin, and E. Valdinoci, *Boundary behavior of nonlocal minimal surfaces*,
  J. Funct. Anal. (2016/2017), `doi:10.1016/j.jfa.2016.11.016`.
* S. Dipierro, O. Savin, and E. Valdinoci, *Nonlocal minimal graphs in the plane are generically
  sticky*, Comm. Math. Phys. **376** (2020), `doi:10.1007/s00220-020-03771-8`.
* L. Lombardini, *Approximation of sets of finite fractional perimeter by smooth sets and
  comparison of local and global s-minimal surfaces*, Interfaces Free Bound. **20** (2018),
  `doi:10.4171/ifb/402`.
* B. Barrios, A. Figalli, and E. Valdinoci, *Bootstrap regularity for integro-differential
  operators and its application to nonlocal minimal surfaces*, Ann. Sc. Norm. Super. Pisa Cl. Sci.
  (5) **13** (2014), `doi:10.2422/2036-2145.201202_007`.
* X. Cabré and M. Cozzi, *A gradient estimate for nonlocal minimal graphs*, Duke Math. J. **168**
  (2019), `doi:10.1215/00127094-2018-0052`.
* L. Caffarelli, J.-M. Roquejoffre, and O. Savin, *Nonlocal minimal surfaces*, Comm. Pure Appl.
  Math. (2010), `doi:10.1002/cpa.20331`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise symmDiff

namespace PaperLib.MeasureTheory

/-! ### `C^{1,α}` regularity on subsets of `ℝ` -/

section C1Alpha

/-- A real function `u : ℝ → ℝ` is `C^{1,α}` on `S ⊆ ℝ` if it is `C^1` on `S` and its derivative
`derivWithin u S` is `α`-Hölder continuous on `S`. -/
@[expose]
def IsC1AlphaOn (α : ℝ) (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 u S ∧ ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (derivWithin u S) S

theorem isC1AlphaOn_def (α : ℝ) (u : ℝ → ℝ) (S : Set ℝ) :
    IsC1AlphaOn α u S ↔
      ContDiffOn ℝ 1 u S ∧ ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (derivWithin u S) S :=
  Iff.rfl

theorem isC1AlphaOn_iff {α : ℝ} {u : ℝ → ℝ} {S : Set ℝ} :
    IsC1AlphaOn α u S ↔
      ContDiffOn ℝ 1 u S ∧
        ∃ C : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S, dist (derivWithin u S x) (derivWithin u S y) ≤
          (C : ℝ) * dist x y ^ (α.toNNReal : ℝ) := by
  simp only [IsC1AlphaOn, HolderOnWith]
  constructor
  · rintro ⟨hu, C, hC⟩
    refine ⟨hu, C, fun x hx y hy ↦ ?_⟩
    have hxy := hC x hx y hy
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hxy
  · rintro ⟨hu, C, hC⟩
    refine ⟨hu, C, fun x hx y hy ↦ ?_⟩
    have hxy := ENNReal.ofReal_le_ofReal (hC x hx y hy)
    rwa [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]

theorem IsC1AlphaOn.contDiffOn {α : ℝ} {u : ℝ → ℝ} {S : Set ℝ} (h : IsC1AlphaOn α u S) :
    ContDiffOn ℝ 1 u S :=
  h.1

theorem IsC1AlphaOn.continuousOn {α : ℝ} {u : ℝ → ℝ} {S : Set ℝ} (h : IsC1AlphaOn α u S) :
    ContinuousOn u S :=
  h.1.continuousOn

theorem IsC1AlphaOn.holderOnWith {α : ℝ} {u : ℝ → ℝ} {S : Set ℝ} (h : IsC1AlphaOn α u S) :
    ∃ C : ℝ≥0, HolderOnWith C α.toNNReal (derivWithin u S) S :=
  h.2

/-- Constant functions are `C^{1,α}` on every set `S ⊆ ℝ`. -/
theorem isC1AlphaOn_const (α c : ℝ) (S : Set ℝ) : IsC1AlphaOn α (fun _ ↦ c) S := by
  refine ⟨contDiffOn_const, 0, fun x _ y _ ↦ ?_⟩
  simp

/-- The identity function `id : ℝ → ℝ` is `C^{1,α}` on every set `S ⊆ ℝ` with `UniqueDiffOn ℝ S`. -/
theorem isC1AlphaOn_id {α : ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S) :
    IsC1AlphaOn α id S := by
  refine ⟨contDiffOn_id, 0, fun x hx y hy ↦ ?_⟩
  simp [(hasDerivWithinAt_id x S).derivWithin (hS x hx),
    (hasDerivWithinAt_id y S).derivWithin (hS y hy)]

/-- Scalar multiples of `C^{1,α}` functions are `C^{1,α}`. -/
theorem IsC1AlphaOn.smul {α : ℝ} (c : ℝ) {u : ℝ → ℝ} {S : Set ℝ} (h : IsC1AlphaOn α u S) :
    IsC1AlphaOn α (fun x ↦ c * u x) S := by
  refine ⟨contDiffOn_const.mul h.1, ?_⟩
  rcases h.2 with ⟨C, hC⟩
  refine ⟨‖c‖₊ * C, fun x hx y hy ↦ ?_⟩
  have heq (z : ℝ) (hz : z ∈ S) : derivWithin (fun t ↦ c * u t) S z = c * derivWithin u S z :=
    derivWithin_const_mul c (h.1.differentiableOn one_ne_zero z hz)
  rw [heq x hx, heq y hy]
  have hmul : edist (c * derivWithin u S x) (c * derivWithin u S y) =
      (‖c‖₊ : ℝ≥0∞) * edist (derivWithin u S x) (derivWithin u S y) := by
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _), ← Real.norm_eq_abs, ← coe_nnNorm,
      ENNReal.ofReal_coe_nnreal]
  rw [hmul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x hx y hy) bot_le

/-- Negation preserves `C^{1,α}` regularity. -/
theorem IsC1AlphaOn.neg {α : ℝ} {u : ℝ → ℝ} {S : Set ℝ} (h : IsC1AlphaOn α u S) :
    IsC1AlphaOn α (-u) S := by
  have heq : -u = fun x ↦ (-1 : ℝ) * u x := by ext x; simp
  rw [heq]
  exact h.smul (-1)

/-- Sums of `C^{1,α}` functions on sets with unique derivatives are `C^{1,α}`. -/
theorem IsC1AlphaOn.add {α : ℝ} {u v : ℝ → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hu : IsC1AlphaOn α u S) (hv : IsC1AlphaOn α v S) :
    IsC1AlphaOn α (u + v) S := by
  refine ⟨hu.1.add hv.1, ?_⟩
  rcases hu.2 with ⟨C₁, hC₁⟩
  rcases hv.2 with ⟨C₂, hC₂⟩
  refine ⟨C₁ + C₂, fun x hx y hy ↦ ?_⟩
  have hderiv (z : ℝ) (hz : z ∈ S) :
      derivWithin (u + v) S z = derivWithin u S z + derivWithin v S z :=
    ((hu.1.differentiableOn one_ne_zero z hz).hasDerivWithinAt.add
      (hv.1.differentiableOn one_ne_zero z hz).hasDerivWithinAt).derivWithin (hS z hz)
  rw [hderiv x hx, hderiv y hy, ENNReal.coe_add, add_mul]
  exact (edist_add_add_le _ _ _ _).trans (add_le_add (hC₁ x hx y hy) (hC₂ x hx y hy))

/-- Differences of `C^{1,α}` functions on sets with unique derivatives are `C^{1,α}`. -/
theorem IsC1AlphaOn.sub {α : ℝ} {u v : ℝ → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hu : IsC1AlphaOn α u S) (hv : IsC1AlphaOn α v S) :
    IsC1AlphaOn α (u - v) S := by
  rw [sub_eq_add_neg]
  exact hu.add hS hv.neg

/-- Restriction of `C^{1,α}` regularity to a subset `S₁ ⊆ S₂` with unique derivatives. -/
theorem IsC1AlphaOn.mono {α : ℝ} {u : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (hsub : S₁ ⊆ S₂) (hS₁ : UniqueDiffOn ℝ S₁) (h : IsC1AlphaOn α u S₂) :
    IsC1AlphaOn α u S₁ := by
  refine ⟨h.1.mono hsub, ?_⟩
  rcases h.2 with ⟨C, hC⟩
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  have hderiv (z : ℝ) (hz : z ∈ S₁) : derivWithin u S₁ z = derivWithin u S₂ z :=
    ((h.1.differentiableOn one_ne_zero z (hsub hz)).hasDerivWithinAt.mono hsub).derivWithin
      (hS₁ z hz)
  rw [hderiv x hx, hderiv y hy]
  exact hC x (hsub hx) y (hsub hy)

/-- Monotonicity of `IsC1AlphaOn` in the Hölder exponent on bounded sets (`0 ≤ α₁ ≤ α₂`). -/
theorem IsC1AlphaOn.mono_exponent {α₁ α₂ : ℝ} {u : ℝ → ℝ} {S : Set ℝ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hS : Bornology.IsBounded S) (h : IsC1AlphaOn α₂ u S) :
    IsC1AlphaOn α₁ u S := by
  rw [isC1AlphaOn_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨C, hC⟩
  rcases eq_empty_or_nonempty S with rfl | ⟨x₀, _⟩
  · exact ⟨0, fun _ h1 ↦ False.elim h1⟩
  obtain ⟨R, hR⟩ := hS.subset_ball x₀
  let D : ℝ := max (2 * R) 1
  have hD : 1 ≤ D := le_max_right _ _
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  let C' : ℝ≥0 := C * ⟨D ^ α₂, Real.rpow_nonneg hDpos.le _⟩
  refine ⟨C', fun x hx y hy ↦ ?_⟩
  have hxy : dist x y ≤ D := by
    have hxD : dist x x₀ < R := mem_ball.1 (hR hx)
    have hyD : dist y x₀ < R := mem_ball.1 (hR hy)
    exact (dist_triangle_right x y x₀).trans (le_trans (by linarith) (le_max_left _ _))
  have ha1 : (α₁.toNNReal : ℝ) = α₁ := Real.coe_toNNReal α₁ hα₁
  have ha2 : (α₂.toNNReal : ℝ) = α₂ := Real.coe_toNNReal α₂ (hα₁.trans hα)
  rw [ha1]
  have hbase : dist x y ^ α₂ ≤ D ^ α₂ * dist x y ^ α₁ := by
    by_cases h0 : dist x y = 0
    · rw [h0]
      rcases eq_or_lt_of_le hα₁ with rfl | hpos
      · by_cases h2 : α₂ = 0
        · subst h2; simp
        · simp [Real.zero_rpow h2, Real.rpow_nonneg hDpos.le]
      · rw [Real.zero_rpow (hpos.trans_le hα).ne', Real.zero_rpow hpos.ne', mul_zero]
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have hdiv_le : dist x y / D ≤ 1 := (div_le_one hDpos).mpr hxy
      have hpow : (dist x y / D) ^ α₂ ≤ (dist x y / D) ^ α₁ :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hpos hDpos) hdiv_le hα
      rw [Real.div_rpow dist_nonneg hDpos.le, Real.div_rpow dist_nonneg hDpos.le] at hpow
      have hDα₁ : (D ^ α₁)⁻¹ * D ^ α₂ ≤ D ^ α₂ :=
        mul_le_of_le_one_left (Real.rpow_nonneg hDpos.le _)
          (inv_le_one_of_one_le₀ (Real.one_le_rpow hD hα₁))
      calc
        dist x y ^ α₂ = (dist x y ^ α₂ / D ^ α₂) * D ^ α₂ := by
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hDpos _).ne']
        _ ≤ (dist x y ^ α₁ / D ^ α₁) * D ^ α₂ :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hDpos.le _)
        _ = ((D ^ α₁)⁻¹ * D ^ α₂) * dist x y ^ α₁ := by ring
        _ ≤ D ^ α₂ * dist x y ^ α₁ :=
            mul_le_mul_of_nonneg_right hDα₁ (Real.rpow_nonneg dist_nonneg _)
  calc
    dist (derivWithin u S x) (derivWithin u S y)
        ≤ (C : ℝ) * dist x y ^ (α₂.toNNReal : ℝ) := hC x hx y hy
    _ = (C : ℝ) * dist x y ^ α₂ := by rw [ha2]
    _ ≤ (C : ℝ) * (D ^ α₂ * dist x y ^ α₁) :=
        mul_le_mul_of_nonneg_left hbase (NNReal.coe_nonneg C)
    _ = (C' : ℝ) * dist x y ^ α₁ := by rw [show (C' : ℝ) = (C : ℝ) * D ^ α₂ from rfl]; ring

/-- Reflection `x ↦ -x` preserves `IsC1AlphaOn` regularity. -/
theorem IsC1AlphaOn.comp_neg {α : ℝ} {u : ℝ → ℝ} {S : Set ℝ}
    (hS' : UniqueDiffOn ℝ (Neg.neg ⁻¹' S)) (h : IsC1AlphaOn α u S) :
    IsC1AlphaOn α (fun x ↦ u (-x)) (Neg.neg ⁻¹' S) := by
  refine ⟨h.1.comp contDiff_neg.contDiffOn (fun _ hx ↦ hx), ?_⟩
  rcases h.2 with ⟨C, hC⟩
  refine ⟨C, fun x hx y hy ↦ ?_⟩
  have hderiv (z : ℝ) (hz : z ∈ Neg.neg ⁻¹' S) :
      derivWithin (fun t ↦ u (-t)) (Neg.neg ⁻¹' S) z = -derivWithin u S (-z) := by
    have hdu : HasDerivWithinAt u (derivWithin u S (-z)) S (-z) :=
      (h.1.differentiableOn one_ne_zero (-z) hz).hasDerivWithinAt
    have hneg : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Neg.neg ⁻¹' S) z :=
      (hasDerivAt_neg z).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun t ↦ u (-t)) (derivWithin u S (-z) * (-1))
        (Neg.neg ⁻¹' S) z :=
      hdu.comp z hneg (fun _ hmem ↦ hmem)
    simpa [mul_neg_one] using hcomp.derivWithin (hS' z hz)
  rw [hderiv x hx, hderiv y hy]
  simpa [edist_neg_neg] using hC (-x) hx (-y) hy

end C1Alpha

/-! ### Linear-isometry invariance of local fractional almost minimality -/

section LinearIsometryInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear isometries preserve `nonlocalInteraction`. -/
theorem nonlocalInteraction_preimage_linearIsometryEquiv (s : ℝ) (T : E ≃ₗᵢ[ℝ] E) (A B : Set E) :
    nonlocalInteraction s (T ⁻¹' A) (T ⁻¹' B) = nonlocalInteraction s A B := by
  have hpres := T.measurePreserving
  have hemb := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [nonlocalInteraction_def, nonlocalInteraction_def,
    ← hpres.setLIntegral_comp_preimage_emb hemb _ B]
  refine lintegral_congr fun y ↦ ?_
  rw [← hpres.setLIntegral_comp_preimage_emb hemb _ A]
  refine lintegral_congr fun x ↦ ?_
  rw [← T.norm_map (x - y), map_sub]

/-- Linear isometries preserve `fractionalPerimeter`. -/
theorem fractionalPerimeter_preimage_linearIsometryEquiv (s : ℝ) (T : E ≃ₗᵢ[ℝ] E)
    (E₀ Ω : Set E) :
    fractionalPerimeter s (T ⁻¹' E₀) (T ⁻¹' Ω) = fractionalPerimeter s E₀ Ω := by
  simp only [fractionalPerimeter_def, ← preimage_inter, ← preimage_compl, ← preimage_sdiff,
    nonlocalInteraction_preimage_linearIsometryEquiv]

/-- Linear isometries preserve fractional `Λ`-almost minimality on domains. -/
theorem IsFractionalAlmostMinimalOn.preimage_linearIsometryEquiv {s Λ : ℝ} (T : E ≃ₗᵢ[ℝ] E)
    {Ω E₀ : Set E} (h : IsFractionalAlmostMinimalOn s Λ Ω E₀) :
    IsFractionalAlmostMinimalOn s Λ (T ⁻¹' Ω) (T ⁻¹' E₀) := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  have hpres := T.measurePreserving
  have hpres_symm := T.symm.measurePreserving
  have hE₀' : NullMeasurableSet (T ⁻¹' E₀) volume :=
    hE₀.preimage hpres.quasiMeasurePreserving
  refine ⟨hΛ, hE₀', by rwa [fractionalPerimeter_preimage_linearIsometryEquiv], fun F hF hagree ↦ ?_⟩
  let F' : Set E := T.symm ⁻¹' F
  have hF' : NullMeasurableSet F' volume := hF.preimage hpres_symm.quasiMeasurePreserving
  have hpreF : T ⁻¹' F' = F := by ext x; simp [F']
  have hagree' : F' \ Ω = E₀ \ Ω := by
    ext x; simp only [F', Set.mem_sdiff, mem_preimage]
    have hx : x = T (T.symm x) := (T.apply_symm_apply x).symm
    constructor
    · rintro ⟨hxF, hxΩ⟩
      have h1 : T.symm x ∈ F \ (T ⁻¹' Ω) := ⟨hxF, by simpa [mem_preimage, ← hx] using hxΩ⟩
      rw [hagree] at h1
      exact ⟨by simpa [mem_preimage, ← hx] using h1.1, hxΩ⟩
    · rintro ⟨hxE, hxΩ⟩
      have h1 : T.symm x ∈ (T ⁻¹' E₀) \ (T ⁻¹' Ω) :=
        ⟨by simpa [mem_preimage, ← hx] using hxE, by simpa [mem_preimage, ← hx] using hxΩ⟩
      rw [← hagree] at h1
      exact ⟨h1.1, hxΩ⟩
  have hsym : (T ⁻¹' E₀) ∆ F = T ⁻¹' (E₀ ∆ F') := by rw [← hpreF]; ext x; simp
  have hvol : volume ((T ⁻¹' E₀) ∆ F) = volume (E₀ ∆ F') := by
    rw [hsym, hpres.measure_preimage (hE₀.symmDiff hF')]
  rw [fractionalPerimeter_preimage_linearIsometryEquiv, hvol, ← hpreF,
    fractionalPerimeter_preimage_linearIsometryEquiv]
  exact hmin F' hF' hagree'

/-- Linear isometries preserve local fractional `Λ`-almost minimality. -/
theorem IsFractionalLocallyAlmostMinimal.preimage_linearIsometryEquiv {s Λ : ℝ} (T : E ≃ₗᵢ[ℝ] E)
    {Ω E₀ : Set E} (h : IsFractionalLocallyAlmostMinimal s Λ Ω E₀) :
    IsFractionalLocallyAlmostMinimal s Λ (T ⁻¹' Ω) (T ⁻¹' E₀) := by
  refine ⟨h.1, h.2.1.preimage T.measurePreserving.quasiMeasurePreserving,
    fun K hK_open hK_bdd hK_sub ↦ ?_⟩
  let K' : Set E := T.symm ⁻¹' K
  have hK'_open : IsOpen K' := hK_open.preimage T.symm.continuous
  have hK'_bdd : Bornology.IsBounded K' :=
    T.symm.isometry.antilipschitzWith.isBounded_preimage hK_bdd
  have hK'_sub : K' ⊆ Ω := fun x hx ↦ by simpa [K'] using hK_sub hx
  have hK_eq : T ⁻¹' K' = K := by ext x; simp [K']
  rw [← hK_eq]
  exact IsFractionalAlmostMinimalOn.preimage_linearIsometryEquiv T
    (h.2.2 K' hK'_open hK'_bdd hK'_sub)

end LinearIsometryInvariance

/-! ### Unmarked base cases and hypothesis-sharpness counterexamples (under standard Lean axioms) -/

section StandardAxiomsWitnesses

/-- Base case: for `0 < s < 1`, every constant subgraph `{x : WithLp 2 (ℝ × ℝ) | x.2 < c}` is
locally `0`-almost minimal on every ambient domain `Ω`. -/
theorem isFractionalLocallyAlmostMinimal_const_subgraph {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℝ) (Ω : Set (WithLp 2 (ℝ × ℝ))) :
    IsFractionalLocallyAlmostMinimal s 0 Ω
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < c} :=
  isFractionalLocallyAlmostMinimal_halfPlane_strip hs0 hs1 c Ω

-- Base case witness: for constant boundary data `v ≡ c`, the constant function `u ≡ c` realizes
-- all conclusions of `dipierro_savin_valdinoci_exists_minimalGraph` under standard Lean axioms.
example {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (c : ℝ) :
    ∃ u : ℝ → ℝ, (∀ x ∉ Ioo a b, u x = c) ∧ ContDiffOn ℝ 1 u (Ioo a b) ∧
      (∀ d₁ d₂ : ℝ, a < d₁ → d₁ < d₂ → d₂ < b → ∀ α ∈ Ioo 0 1, IsC1AlphaOn α u (Icc d₁ d₂)) ∧
      IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1} :=
  ⟨fun _ ↦ c, fun _ _ ↦ rfl, contDiffOn_const, fun _ _ _ _ _ α _ ↦ isC1AlphaOn_const α c _,
    isFractionalLocallyAlmostMinimal_const_subgraph hs0 hs1 c _⟩

-- Joint-hypothesis and conclusion witness for `dipierro_savin_valdinoci_cont_implies_diff` under
-- standard Lean axioms: for `s = 1/2`, `α = 3/4`, `h = 1/2`, the constant function
-- `fun _ : ℝ ↦ (0 : ℝ)` satisfies all hypotheses and the conclusion simultaneously.
example :
    let s : ℝ := 1 / 2
    let α : ℝ := 3 / 4
    let h : ℝ := 1 / 2
    let u : ℝ → ℝ := fun _ ↦ 0
    0 < s ∧ s < 1 ∧ s < α ∧ α < 1 ∧ 0 < h ∧ h < 1 ∧
      IsC1AlphaOn α u (Icc (-h) 0) ∧ ContinuousOn u (Ioo 0 1) ∧
      IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1} ∧
      (∃ L : ℝ, Tendsto u (𝓝[<] 0) (𝓝 L) ∧ Tendsto u (𝓝[>] 0) (𝓝 L)) ∧
      ∀ η ∈ Ioo 0 (min α ((1 + s) / 2)), IsC1AlphaOn η u (Icc (-h) (1 / 2)) := by
  intro s α h u
  have hs0 : 0 < s := by norm_num [s]
  have hs1 : s < 1 := by norm_num [s]
  refine ⟨hs0, hs1, by norm_num [s, α], by norm_num [α], by norm_num [h], by norm_num [h],
    isC1AlphaOn_const _ 0 _, continuousOn_const,
    isFractionalLocallyAlmostMinimal_const_subgraph hs0 hs1 0 _,
    ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun η _ ↦ isC1AlphaOn_const η 0 _⟩

/-- Sharpness counterexample for `dipierro_savin_valdinoci_cont_implies_diff`: `abs` is `C^{1,α}`
on `[-h, 0]`, continuous on `(0, 1)`, and has matching left and right limits `0` at `0`, yet fails
`IsC1AlphaOn η abs [-h, 1/2]` for every `η : ℝ` (confirming that fractional minimality cannot be
dropped). -/
theorem not_isC1AlphaOn_abs {α h : ℝ} (h0 : 0 < h) :
    IsC1AlphaOn α (abs : ℝ → ℝ) (Icc (-h) 0) ∧ ContinuousOn (abs : ℝ → ℝ) (Ioo 0 1) ∧
      (Tendsto (abs : ℝ → ℝ) (𝓝[<] 0) (𝓝 0) ∧ Tendsto (abs : ℝ → ℝ) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ η : ℝ, ¬ IsC1AlphaOn η (abs : ℝ → ℝ) (Icc (-h) (1 / 2)) := by
  refine ⟨?_, continuous_abs.continuousOn, ⟨?_, ?_⟩, fun η hC ↦ ?_⟩
  · have heq : Set.EqOn (abs : ℝ → ℝ) (fun x ↦ -x) (Icc (-h) 0) :=
      fun x hx ↦ abs_of_nonpos hx.2
    have hneg : IsC1AlphaOn α (fun x : ℝ ↦ -x) (Icc (-h) 0) :=
      (isC1AlphaOn_id (uniqueDiffOn_Icc (by linarith))).neg
    refine ⟨hneg.1.congr heq, ?_⟩
    rcases hneg.2 with ⟨C, hC⟩
    have hderiv : Set.EqOn (derivWithin (abs : ℝ → ℝ) (Icc (-h) 0))
        (derivWithin (fun x : ℝ ↦ -x) (Icc (-h) 0)) (Icc (-h) 0) :=
      fun x hx ↦ derivWithin_congr heq (heq hx)
    exact ⟨C, fun x hx y hy ↦ by
      simpa only [hderiv hx, hderiv hy] using hC x hx y hy⟩
  · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · have hdiff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have hmem : Icc (-h) (1 / 2) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by norm_num)
      have hd := hC.1.differentiableOn one_ne_zero 0 ⟨by linarith, by norm_num⟩
      exact hd.differentiableAt hmem
    have h1 : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Ici 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ abs_of_nonneg hx) abs_zero
    have h2 : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Iic 0) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ abs_of_nonpos hx) (by simp)
    have hd1 := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici 0)
    have hd2 := hdiff.hasDerivAt.hasDerivWithinAt (s := Iic 0)
    have eq1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
      (hd1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
        (h1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
    have eq2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
      (hd2.derivWithin (uniqueDiffOn_Iic 0 0 le_rfl)).symm.trans
        (h2.derivWithin (uniqueDiffOn_Iic 0 0 le_rfl))
    linarith

/-- Sharpness counterexample for the matching-limit hypothesis in
`dipierro_savin_valdinoci_cont_implies_diff`: the unit step `fun x ↦ if 0 < x then 1 else 0`
is `C^{1,α}` on `[-h, 0]` and continuous on `(0, 1)`, yet fails `IsC1AlphaOn η` on `[-h, 1/2]` for
every `η : ℝ`. -/
theorem not_isC1AlphaOn_step {α h : ℝ} (h0 : 0 < h) :
    let u : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
    IsC1AlphaOn α u (Icc (-h) 0) ∧ ContinuousOn u (Ioo 0 1) ∧
      ∀ η : ℝ, ¬ IsC1AlphaOn η u (Icc (-h) (1 / 2)) := by
  intro u
  refine ⟨?_, ?_, fun η hC ↦ ?_⟩
  · have heq : Set.EqOn u (fun _ ↦ 0) (Icc (-h) 0) := fun x hx ↦ by
      simp [u, not_lt_of_ge hx.2]
    have hconst := isC1AlphaOn_const α 0 (Icc (-h) 0)
    refine ⟨hconst.1.congr heq, ?_⟩
    rcases hconst.2 with ⟨C, hC_hold⟩
    exact ⟨C, fun x hx y hy ↦ by
      simpa only [derivWithin_congr heq (heq hx), derivWithin_congr heq (heq hy)] using
        hC_hold x hx y hy⟩
  · have heq : Set.EqOn u (fun _ ↦ 1) (Ioo 0 1) := fun x hx ↦ by simp [u, hx.1]
    exact continuousOn_const.congr heq
  · have hcont : ContinuousAt u 0 :=
      (hC.continuousOn.continuousWithinAt ⟨by linarith, by norm_num⟩).continuousAt
        (Icc_mem_nhds (by linarith) (by norm_num))
    have ht : Tendsto u (𝓝[>] 0) (𝓝 0) := by
      have : u 0 = 0 := by simp [u]
      simpa [this] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto u (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ by
        simp [u, mem_Ioi.mp hx])
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht h1
    norm_num at h01

/-- Sharpness counterexample for `∃ x, φ x ≠ 0` in
`dipierro_savin_valdinoci_genericity_stickiness`: for `0 < s < 1`, taking `v ≡ 0`, `φ ≡ 0`, and
the constant family `u t ≡ 0` satisfies every remaining hypothesis of
`dipierro_savin_valdinoci_genericity_stickiness`, yet for every `t : ℝ` the stickiness conclusion
`∃ c > v a, ∃ᶠ x in 𝓝[>] a, c ≤ u t x` fails. -/
theorem not_stickiness_of_zero_perturbation {s α d a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let v_zero : ℝ → ℝ := fun _ ↦ 0
    let φ_zero : ℝ → ℝ := fun _ ↦ 0
    let u_zero : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsC1AlphaOn α v_zero univ ∧ IsC1AlphaOn α φ_zero univ ∧ HasCompactSupport φ_zero ∧
      (∀ x, 0 ≤ φ_zero x) ∧ (∀ x ∈ Ioo (a - d) (b + d), φ_zero x = 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        (∀ x ∉ Ioo a b, u_zero t x = v_zero x + t * φ_zero x) ∧
        ContinuousOn (u_zero t) (Ioo a b) ∧
        IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
          {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u_zero t (WithLp.ofLp x).1}) ∧
      Tendsto (u_zero 0) (𝓝[>] a) (𝓝 (v_zero a)) ∧
      ∀ t : ℝ, ¬ ∃ c > v_zero a, ∃ᶠ x in 𝓝[>] a, c ≤ u_zero t x := by
  intro v_zero φ_zero u_zero
  refine ⟨isC1AlphaOn_const α 0 univ, isC1AlphaOn_const α 0 univ, HasCompactSupport.zero,
    fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨fun _ _ ↦ by simp [u_zero, v_zero, φ_zero],
      continuousOn_const, isFractionalLocallyAlmostMinimal_const_subgraph hs0 hs1 0 _⟩,
    tendsto_const_nhds, fun _ ⟨c, hc, hfreq⟩ ↦ ?_⟩
  obtain ⟨_, hx⟩ := hfreq.exists
  simp only [v_zero, u_zero] at hc hx
  linarith

end StandardAxiomsWitnesses

/-! ### Canonical Dipierro--Savin--Valdinoci minimal graph pillars -/

section Megatheorems

/-- **Existence and interior smoothness of 2D nonlocal minimal graphs**
(Dipierro--Savin--Valdinoci 2016, *Calc. Var. Partial Differential Equations* 55, Art. 86,
Theorem 1.1, `doi:10.1007/s00526-016-1020-9`; Lombardini 2018, *Interfaces Free Bound.* 20,
Theorem 1.9, `doi:10.4171/ifb/402`; Barrios--Figalli--Valdinoci 2014, *Ann. Sc. Norm. Super. Pisa
Cl. Sci. (5)* 13, `doi:10.2422/2036-2145.201202_007`; Cabré--Cozzi 2019, *Duke Math. J.* 168,
`doi:10.1215/00127094-2018-0052`):
given `0 < s < 1`, `a < b`, and a continuous exterior datum `v : ℝ → ℝ`, there exists a function
`u : ℝ → ℝ` agreeing with `v` outside `(a, b)`, `C^1` on `(a, b)` (and `C^{1,α}` on every compact
subinterval `[d₁, d₂] ⊆ (a, b)` for all `α ∈ (0, 1)`), whose subgraph is locally `s`-minimal in the
vertical strip `(a, b) × ℝ`. -/
megatheorem dipierro_savin_valdinoci_exists_minimalGraph :
    ∀ {s a b : ℝ}, 0 < s → s < 1 → a < b →
      ∀ {v : ℝ → ℝ}, Continuous v →
        ∃ u : ℝ → ℝ, (∀ x ∉ Ioo a b, u x = v x) ∧ ContDiffOn ℝ 1 u (Ioo a b) ∧
          (∀ d₁ d₂ : ℝ, a < d₁ → d₁ < d₂ → d₂ < b →
            ∀ α ∈ Ioo 0 1, IsC1AlphaOn α u (Icc d₁ d₂)) ∧
          IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
            {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1}

/-- **Continuity at the boundary implies `C^{1,η}` regularity for 2D nonlocal minimal graphs**
(Dipierro--Savin--Valdinoci 2020, *Comm. Math. Phys.* 376, Theorem 1.2,
`doi:10.1007/s00220-020-03771-8`):
if `u ∈ C^{1,α}([-h, 0])` (`s < α < 1`, `0 < h < 1`), `u` is continuous on `(0, 1)`, the subgraph
of `u` is locally `s`-minimal in `(0, 1) × ℝ`, and `u` has matching left and right limits at `0`,
then `u ∈ C^{1,η}([-h, 1/2])` for every `η ∈ (0, min α ((1 + s) / 2))`. -/
megatheorem dipierro_savin_valdinoci_cont_implies_diff :
    ∀ {s α h : ℝ}, 0 < s → s < 1 → s < α → α < 1 → 0 < h → h < 1 →
      ∀ {u : ℝ → ℝ}, IsC1AlphaOn α u (Icc (-h) 0) → ContinuousOn u (Ioo 0 1) →
        IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
          {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1} →
        (∃ L : ℝ, Tendsto u (𝓝[<] 0) (𝓝 L) ∧ Tendsto u (𝓝[>] 0) (𝓝 L)) →
        ∀ η ∈ Ioo 0 (min α ((1 + s) / 2)), IsC1AlphaOn η u (Icc (-h) (1 / 2))

private lemma isC1AlphaOn_congr_set {α : ℝ} {u v : ℝ → ℝ} {S : Set ℝ}
    (heq : Set.EqOn u v S) (hv : IsC1AlphaOn α v S) :
    IsC1AlphaOn α u S := by
  refine ⟨hv.1.congr heq, ?_⟩
  rcases hv.2 with ⟨C, hC⟩
  exact ⟨C, fun x hx y hy ↦ by
    simpa only [derivWithin_congr heq (heq hx), derivWithin_congr heq (heq hy)] using
      hC x hx y hy⟩

private lemma isC1AlphaOn_comp_affine {α p q : ℝ} (hpq : p < q) (x₀ c : ℝ)
    {f : ℝ → ℝ} {S : Set ℝ} (hf : IsC1AlphaOn α f S)
    (hmaps : MapsTo (fun x ↦ x₀ + c * x) (Icc p q) S) :
    IsC1AlphaOn α (fun x ↦ f (x₀ + c * x)) (Icc p q) := by
  rw [isC1AlphaOn_iff] at hf ⊢
  refine ⟨hf.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn hmaps, ?_⟩
  rcases hf.2 with ⟨C, hC⟩
  have hS_ud : UniqueDiffOn ℝ (Icc p q) := uniqueDiffOn_Icc hpq
  have hderiv (z : ℝ) (hz : z ∈ Icc p q) :
      derivWithin (fun t ↦ f (x₀ + c * t)) (Icc p q) z =
        derivWithin f S (x₀ + c * z) * c := by
    have hdf : HasDerivWithinAt f (derivWithin f S (x₀ + c * z)) S (x₀ + c * z) :=
      (hf.1.differentiableOn one_ne_zero (x₀ + c * z) (hmaps hz)).hasDerivWithinAt
    have haff : HasDerivWithinAt (fun t : ℝ ↦ x₀ + c * t) c (Icc p q) z := by
      simpa using ((hasDerivAt_id z).const_mul c |>.const_add x₀).hasDerivWithinAt
    exact (hdf.comp z haff hmaps).derivWithin (hS_ud z hz)
  let C' : ℝ≥0 := ⟨|c| * (C : ℝ) * |c| ^ (α.toNNReal : ℝ), by positivity⟩
  refine ⟨C', fun x hx y hy ↦ ?_⟩
  rw [hderiv x hx, hderiv y hy]
  have hd_aff : dist (x₀ + c * x) (x₀ + c * y) = |c| * dist x y := by
    rw [Real.dist_eq, Real.dist_eq]
    calc
      |(x₀ + c * x) - (x₀ + c * y)| = |c * (x - y)| := by ring_nf
      _ = |c| * |x - y| := abs_mul c (x - y)
  calc
    dist (derivWithin f S (x₀ + c * x) * c) (derivWithin f S (x₀ + c * y) * c)
        = |c| * dist (derivWithin f S (x₀ + c * x)) (derivWithin f S (x₀ + c * y)) := by
          rw [Real.dist_eq, Real.dist_eq]
          calc
            |derivWithin f S (x₀ + c * x) * c - derivWithin f S (x₀ + c * y) * c|
                = |c * (derivWithin f S (x₀ + c * x) - derivWithin f S (x₀ + c * y))| := by ring_nf
            _ = |c| * |derivWithin f S (x₀ + c * x) - derivWithin f S (x₀ + c * y)| := abs_mul _ _
    _ ≤ |c| * ((C : ℝ) * dist (x₀ + c * x) (x₀ + c * y) ^ (α.toNNReal : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC _ (hmaps hx) _ (hmaps hy)) (abs_nonneg c)
    _ = |c| * ((C : ℝ) * (|c| ^ (α.toNNReal : ℝ) * dist x y ^ (α.toNNReal : ℝ))) := by
          rw [hd_aff, Real.mul_rpow (abs_nonneg c) dist_nonneg]
    _ = (C' : ℝ) * dist x y ^ (α.toNNReal : ℝ) := by
          change |c| * ((C : ℝ) * (|c| ^ (α.toNNReal : ℝ) * dist x y ^ (α.toNNReal : ℝ))) =
            (|c| * (C : ℝ) * |c| ^ (α.toNNReal : ℝ)) * dist x y ^ (α.toNNReal : ℝ)
          ring

@[megatheorem_corollary]
private lemma boundary_meanCurvature_eq_zero_of_tendsto {s α a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hsα : s < α) (hα1 : α < 1) (hab : a < b)
    {u w : ℝ → ℝ} (hw : IsC1AlphaOn α w univ)
    (hagree : ∀ x ∉ Ioo a b, u x = w x) (hu_cont : ContinuousOn u (Ioo a b))
    (hmin : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u (WithLp.ofLp x).1})
    (htend : Tendsto u (𝓝[>] a) (𝓝 (w a))) :
    fractionalGraphMeanCurvature s u a = 0 ∧
      IntegrableOn (fun h : ℝ ↦
        h ^ (-(1 + s)) *
          (fractionalGraphSlope s ((u a - u (a + h)) / h) +
           fractionalGraphSlope s ((u a - u (a - h)) / h))) (Ioi (0 : ℝ)) := by
  have hw_cont : Continuous w := continuousOn_univ.mp hw.continuousOn
  have hu_meas : Measurable u := by
    have heq : u = (Ioo a b).piecewise u w := by
      ext x; by_cases hx : x ∈ Ioo a b <;> simp [Set.piecewise, hx, hagree]
    rw [heq]
    exact hu_cont.measurable_piecewise hw_cont.continuousOn measurableSet_Ioo
  let L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hL_ne : L ≠ 0 := hL.ne'
  let ũ : ℝ → ℝ := fun y ↦ L⁻¹ * u (a + L * y)
  have hũ_c1a : IsC1AlphaOn α ũ (Icc (- (1 / 2 : ℝ)) 0) := by
    have haff : IsC1AlphaOn α (fun y ↦ L⁻¹ * w (a + L * y)) (Icc (- (1 / 2 : ℝ)) 0) :=
      (isC1AlphaOn_comp_affine (by norm_num : (- (1 / 2 : ℝ)) < 0) a L hw
        (mapsTo_univ _ _)).smul L⁻¹
    refine isC1AlphaOn_congr_set (fun y hy ↦ ?_) haff
    have hy_out : a + L * y ∉ Ioo a b := by
      intro hmem
      have hle : a + L * y ≤ a := by nlinarith [hy.2, hL]
      linarith [hmem.1]
    simp [ũ, hagree _ hy_out]
  have hũ_cont : ContinuousOn ũ (Ioo 0 1) := by
    refine continuousOn_const.mul (hu_cont.comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn fun y hy ↦ ?_)
    exact ⟨by nlinarith [hy.1, hL], by dsimp [L]; nlinarith [hy.2, hL]⟩
  have hũ_min : IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo 0 1 ×ˢ univ))
      {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < ũ (WithLp.ofLp x).1} := by
    have hr := isFractionalLocallyAlmostMinimal_subgraph_rescale hab hmin
    simpa only [mul_zero, ũ, L] using hr
  have hũ_lt : Tendsto ũ (𝓝[<] 0) (𝓝 (L⁻¹ * w a)) := by
    have hcont_w : Continuous (fun y : ℝ ↦ L⁻¹ * w (a + L * y)) :=
      continuous_const.mul
        (hw_cont.comp (continuous_const.add (continuous_const.mul continuous_id)))
    have ht0 : Tendsto (fun y : ℝ ↦ L⁻¹ * w (a + L * y)) (𝓝[<] 0) (𝓝 (L⁻¹ * w a)) := by
      simpa using (hcont_w.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y < 0 := hy
    have hy_out : a + L * y ∉ Ioo a b := fun hmem ↦ by nlinarith [hmem.1, hy0, hL]
    simp [ũ, hagree _ hy_out]
  have hũ_gt : Tendsto ũ (𝓝[>] 0) (𝓝 (L⁻¹ * w a)) := by
    have hmap : Tendsto (fun y : ℝ ↦ a + L * y) (𝓝[>] 0) (𝓝[>] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous (fun y : ℝ ↦ a + L * y) :=
          continuous_const.add (continuous_const.mul continuous_id)
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hy0 : 0 < y := hy
        change a < a + L * y
        nlinarith
    exact (tendsto_const_nhds.mul (htend.comp hmap))
  let η : ℝ := (s + min α ((1 + s) / 2)) / 2
  have hs_min : s < min α ((1 + s) / 2) := lt_min hsα (by linarith)
  have hsη : s < η := by dsimp [η]; linarith
  have hη_lt : η < min α ((1 + s) / 2) := by dsimp [η]; linarith
  have hη1 : η ≤ 1 := hη_lt.le.trans ((min_le_left _ _).trans hα1.le)
  have hũ_reg : IsC1AlphaOn η ũ (Icc (- (1 / 2 : ℝ)) (1 / 2)) :=
    dipierro_savin_valdinoci_cont_implies_diff hs0 hs1 hsα hα1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hũ_c1a hũ_cont hũ_min ⟨L⁻¹ * w a, hũ_lt, hũ_gt⟩ η ⟨hs0.trans hsη, hη_lt⟩
  let r₀ : ℝ := L / 2
  have hr₀ : 0 < r₀ := half_pos hL
  have hu_reg : IsC1AlphaOn η u (Icc (a - r₀) (a + r₀)) := by
    have hmaps : MapsTo (fun x ↦ -a * L⁻¹ + L⁻¹ * x)
        (Icc (a - r₀) (a + r₀)) (Icc (- (1 / 2 : ℝ)) (1 / 2)) := by
      intro x hx
      dsimp only
      have heq_lin : -a * L⁻¹ + L⁻¹ * x = (x - a) / L := by ring
      rw [heq_lin]
      exact ⟨(le_div_iff₀ hL).2 (by dsimp [r₀] at hx; linarith [hx.1]),
        (div_le_iff₀ hL).2 (by dsimp [r₀] at hx; linarith [hx.2])⟩
    have hback := (isC1AlphaOn_comp_affine (by linarith : a - r₀ < a + r₀)
      (-a * L⁻¹) L⁻¹ hũ_reg hmaps).smul L
    refine isC1AlphaOn_congr_set (fun x _ ↦ ?_) hback
    dsimp only [ũ]
    have harg : a + L * (-a * L⁻¹ + L⁻¹ * x) = x := by
      field_simp [hL_ne]
      ring
    rw [harg, ← mul_assoc, mul_inv_cancel₀ hL_ne, one_mul]
  have hint : IntegrableOn (fun h : ℝ ↦
      h ^ (-(1 + s)) *
        (fractionalGraphSlope s ((u a - u (a + h)) / h) +
         fractionalGraphSlope s ((u a - u (a - h)) / h))) (Ioi (0 : ℝ)) :=
    integrableOn_fractionalGraphMeanCurvature_integrand hs0 hsη ⟨by linarith, by linarith⟩
      hu_meas hu_reg.1 hu_reg.2
  refine ⟨?_, hint⟩
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hH_cont : ContinuousOn (fractionalGraphMeanCurvature s u) (Icc (a - r₁) (a + r₁)) := by
    have heq_Icc : Icc (a - r₁ - r₁) (a + r₁ + r₁) = Icc (a - r₀) (a + r₀) := by
      congr 1 <;> dsimp [r₁] <;> ring
    exact fractionalGraphMeanCurvature_continuousOn hs0 hsη hr₁ hu_meas
      (by rw [heq_Icc]; exact hu_reg.1) (by rw [heq_Icc]; exact hu_reg.2)
  have hH_zero : ∀ x ∈ Ioo a (a + r₁), fractionalGraphMeanCurvature s u x = 0 := by
    intro x hx
    let ε : ℝ := (x - a) / 2
    have hε : 0 < ε := half_pos (sub_pos.2 hx.1)
    have hsub : Icc (a + ε) (a + r₀) ⊆ Icc (a - r₀) (a + r₀) :=
      Icc_subset_Icc (by linarith) le_rfl
    have heps_lt : a + ε < a + r₀ := by dsimp [ε, r₁] at hx ⊢; linarith [hx.2]
    have hu_sub : IsC1AlphaOn η u (Icc (a + ε) (a + r₀)) :=
      hu_reg.mono hsub (uniqueDiffOn_Icc heps_lt)
    exact fractionalGraphMeanCurvature_eq_zero_of_isFractionalLocallyAlmostMinimal
      hs0 hs1 hsη hη1 (by linarith : a < a + ε) (by dsimp [r₀, L]; linarith : a + r₀ < b)
      hu_cont hw_cont hagree hu_sub.1 hu_sub.2 hmin x
      ⟨by dsimp [ε]; linarith [hx.1], by dsimp [r₁] at hx; linarith [hx.2]⟩
  have hne : (𝓝[Ioo a (a + r₁)] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by linarith : a ≠ a + r₁)]
    exact ⟨le_rfl, by linarith⟩
  have ht1 : Tendsto (fractionalGraphMeanCurvature s u) (𝓝[Ioo a (a + r₁)] a)
      (𝓝 (fractionalGraphMeanCurvature s u a)) :=
    (hH_cont a ⟨by linarith, by linarith⟩).mono
      (fun y hy ↦ ⟨by linarith [hy.1], hy.2.le⟩)
  have ht2 : Tendsto (fractionalGraphMeanCurvature s u) (𝓝[Ioo a (a + r₁)] a) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx ↦ (hH_zero x hx).symm)
  exact tendsto_nhds_unique ht1 ht2

/-- **Genericity of stickiness for 2D nonlocal minimal graphs**
(Dipierro--Savin--Valdinoci 2020, *Comm. Math. Phys.* 376, Theorem 1.1):
if `u(t, ·)` is a family of locally `s`-minimal graphs in `(a, b) × ℝ` with exterior data
`v + t φ` (`v, φ ∈ C^{1,α}(ℝ)`, `α ∈ (s, 1)`, `φ ≥ 0` compactly supported, `φ ≡ 0` on
`(a - d, b + d)`, `φ ≢ 0`) and `u(0, ·)` does not stick at `a⁺`, then for every `t > 0`,
`u(t, ·)` sticks strictly above `v(a)` at `a⁺` (`limsup_{x → a⁺} u(t, x) > v(a)`). -/
@[megatheorem_corollary]
theorem dipierro_savin_valdinoci_genericity_stickiness :
    ∀ {s α d a b : ℝ}, 0 < s → s < 1 → s < α → α < 1 → 0 < d → a < b →
      ∀ {v φ : ℝ → ℝ}, IsC1AlphaOn α v univ → IsC1AlphaOn α φ univ → HasCompactSupport φ →
        (∀ x, 0 ≤ φ x) → (∀ x ∈ Ioo (a - d) (b + d), φ x = 0) → (∃ x, φ x ≠ 0) →
        ∀ {u : ℝ → ℝ → ℝ}, (∀ t : ℝ, 0 ≤ t →
          (∀ x ∉ Ioo a b, u t x = v x + t * φ x) ∧ ContinuousOn (u t) (Ioo a b) ∧
          IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
            {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u t (WithLp.ofLp x).1}) →
        Tendsto (u 0) (𝓝[>] a) (𝓝 (v a)) →
        ∀ {t : ℝ}, 0 < t → ∃ c > v a, ∃ᶠ x in 𝓝[>] a, c ≤ u t x := by
  intro s α d a b hs0 hs1 hsα hα1 hd hab v φ hv hφ hφ_supp hφ_nonneg hφ_zero hφ_ne u hu hu0 t ht
  by_contra hnot_stick
  have hupper : ∀ c > v a, ∀ᶠ x in 𝓝[>] a, u t x < c := by
    intro c hc
    by_contra hnot_ev
    rw [Filter.not_eventually] at hnot_ev
    exact hnot_stick ⟨c, hc, hnot_ev.mono fun _ hx ↦ not_lt.mp hx⟩
  rcases hu 0 le_rfl with ⟨hagree0_raw, hcont0, hmin0⟩
  rcases hu t ht.le with ⟨hagreet, hcontt, hmint⟩
  have hagree0 : ∀ x ∉ Ioo a b, u 0 x = v x := fun x hx ↦ by simpa using hagree0_raw x hx
  let wt : ℝ → ℝ := fun x ↦ v x + t * φ x
  have hwt : IsC1AlphaOn α wt univ := hv.add uniqueDiffOn_univ (hφ.smul t)
  have hv_cont : Continuous v := continuousOn_univ.mp hv.continuousOn
  have hwt_cont : Continuous wt := continuousOn_univ.mp hwt.continuousOn
  have hw_le : ∀ x, v x ≤ wt x :=
    fun x ↦ le_add_of_nonneg_right (mul_nonneg ht.le (hφ_nonneg x))
  have hle : ∀ x, u 0 x ≤ u t x :=
    le_of_isFractionalLocallyAlmostMinimal_subgraph hs0 hs1 hab
      hcont0 hcontt hv_cont hwt_cont hagree0 hagreet hw_le hmin0 hmint
  have hφa : φ a = 0 := hφ_zero a ⟨by linarith, by linarith⟩
  have hwta : wt a = v a := by simp [wt, hφa]
  have hut_tend : Tendsto (u t) (𝓝[>] a) (𝓝 (wt a)) := by
    rw [hwta, Metric.tendsto_nhds]
    intro ε hε
    have hlow := Metric.tendsto_nhds.mp hu0 (ε / 2) (half_pos hε)
    have hhi := hupper (v a + ε / 2) (by linarith)
    filter_upwards [hlow, hhi] with x hx_low hx_hi
    rw [Real.dist_eq, abs_lt] at hx_low ⊢
    exact ⟨by linarith [hle x, hx_low.1], by linarith⟩
  obtain ⟨hH0, hint0⟩ := boundary_meanCurvature_eq_zero_of_tendsto
    hs0 hs1 hsα hα1 hab hv hagree0 hcont0 hmin0 hu0
  obtain ⟨hHt, hintt⟩ := boundary_meanCurvature_eq_zero_of_tendsto
    hs0 hs1 hsα hα1 hab hwt hagreet hcontt hmint hut_tend
  have hφ_cont : Continuous φ := continuousOn_univ.mp hφ.continuousOn
  rcases hφ_ne with ⟨x₀, hx₀⟩
  have hx₀_pos : 0 < φ x₀ := lt_of_le_of_ne (hφ_nonneg x₀) (Ne.symm hx₀)
  have hx₀_supp : x₀ ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hx₀)
  obtain ⟨xm, _, hxm_max⟩ := hφ_supp.exists_isMaxOn ⟨x₀, hx₀_supp⟩ hφ_cont.continuousOn
  have hφ_xm_pos : 0 < φ xm := hx₀_pos.trans_le (hxm_max hx₀_supp)
  have hxm_out : xm ∉ Ioo (a - d) (b + d) :=
    fun hmem ↦ hφ_xm_pos.ne' (hφ_zero xm hmem)
  have hpos_nhds : {x : ℝ | 0 < φ x} ∈ 𝓝 xm :=
    (isOpen_Ioi.preimage hφ_cont).mem_nhds hφ_xm_pos
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hpos_nhds
  let δ : ℝ := min δ₁ (d / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hd)
  have hlt_Ioo : ∀ x ∈ Ioo (xm - δ) (xm + δ), u 0 x < u t x := by
    intro x hx
    have hx_ball : x ∈ ball xm δ₁ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have hle_δ₁ : δ ≤ δ₁ := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hφx_pos : 0 < φ x := hball hx_ball
    have hx_out : x ∉ Ioo a b := by
      intro hx_ab
      have hle_d : δ ≤ d / 2 := min_le_right _ _
      exact hxm_out ⟨by linarith [hx.2, hx_ab.1], by linarith [hx.1, hx_ab.2]⟩
    rw [hagree0 x hx_out, hagreet x hx_out]
    exact lt_add_of_pos_right (v x) (mul_pos ht hφx_pos)
  have ha_out : a ∉ Ioo a b := fun hmem ↦ lt_irrefl a hmem.1
  have ha_eq : u 0 a = u t a := by
    rw [hagree0 a ha_out, hagreet a ha_out, show v a + t * φ a = wt a from rfl, hwta]
  have hH_lt := fractionalGraphMeanCurvature_lt_of_le_of_lt
    (by linarith : xm - δ < xm + δ) hle ha_eq hlt_Ioo hint0 hintt
  rw [hHt, hH0] at hH_lt
  exact lt_irrefl 0 hH_lt

private def reflX : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (-(WithLp.ofLp x).1, (WithLp.ofLp x).2)
      invFun := fun x ↦ WithLp.toLp 2 (-(WithLp.ofLp x).1, (WithLp.ofLp x).2)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective; ext <;> simp [add_comm]
      map_smul' := fun r x ↦ by apply WithLp.ofLp_injective; ext <;> simp
      left_inv := fun x ↦ by apply WithLp.ofLp_injective; ext <;> simp
      right_inv := fun x ↦ by apply WithLp.ofLp_injective; ext <;> simp }
  norm_map' x := by
    change ‖WithLp.toLp 2 (-(WithLp.ofLp x).1, (WithLp.ofLp x).2)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp

private lemma tendsto_neg_nhdsGT_nhdsLT (b : ℝ) :
    Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-b)) (𝓝[<] b) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_neg.continuousAt (x := -b)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact neg_lt.mp hx

/-- Right-endpoint stickiness corollary of `dipierro_savin_valdinoci_genericity_stickiness`,
obtained by reflecting `x ↦ -x`. -/
@[megatheorem_corollary]
theorem dipierro_savin_valdinoci_genericity_stickiness_right {s α d a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hsα : s < α) (hα1 : α < 1) (hd : 0 < d) (hab : a < b)
    {v φ : ℝ → ℝ} (hv : IsC1AlphaOn α v univ) (hφ : IsC1AlphaOn α φ univ)
    (hφ_supp : HasCompactSupport φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_zero : ∀ x ∈ Ioo (a - d) (b + d), φ x = 0) (hφ_ne : ∃ x, φ x ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ∀ t : ℝ, 0 ≤ t →
      (∀ x ∉ Ioo a b, u t x = v x + t * φ x) ∧ ContinuousOn (u t) (Ioo a b) ∧
      IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ))
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u t (WithLp.ofLp x).1})
    (hu0 : Tendsto (u 0) (𝓝[<] b) (𝓝 (v b))) {t : ℝ} (ht : 0 < t) :
    ∃ c > v b, ∃ᶠ x in 𝓝[<] b, c ≤ u t x := by
  let v' : ℝ → ℝ := fun x ↦ v (-x)
  let φ' : ℝ → ℝ := fun x ↦ φ (-x)
  let u' : ℝ → ℝ → ℝ := fun r x ↦ u r (-x)
  have hv' : IsC1AlphaOn α v' univ := by simpa [v'] using hv.comp_neg uniqueDiffOn_univ
  have hφ' : IsC1AlphaOn α φ' univ := by simpa [φ'] using hφ.comp_neg uniqueDiffOn_univ
  have hφ'_supp : HasCompactSupport φ' := hφ_supp.comp_homeomorph (Homeomorph.neg ℝ)
  have hφ'_zero : ∀ x ∈ Ioo (-b - d) (-a + d), φ' x = 0 := fun x hx ↦
    hφ_zero (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hφ'_ne : ∃ x, φ' x ≠ 0 := by
    rcases hφ_ne with ⟨x, hx⟩; exact ⟨-x, by simpa [φ'] using hx⟩
  have hu' : ∀ r : ℝ, 0 ≤ r →
      (∀ x ∉ Ioo (-b) (-a), u' r x = v' x + r * φ' x) ∧ ContinuousOn (u' r) (Ioo (-b) (-a)) ∧
      IsFractionalLocallyAlmostMinimal s 0 (WithLp.ofLp ⁻¹' (Ioo (-b) (-a) ×ˢ univ))
        {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u' r (WithLp.ofLp x).1} := by
    intro r hr
    rcases hu r hr with ⟨hagree, hcont, hmin⟩
    refine ⟨fun x hx ↦ hagree (-x) fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩, ?_, ?_⟩
    · refine hcont.comp continuous_neg.continuousOn fun x hx ↦ ?_
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · have hdom : reflX ⁻¹' (WithLp.ofLp ⁻¹' (Ioo a b ×ˢ univ)) =
          WithLp.ofLp ⁻¹' (Ioo (-b) (-a) ×ˢ univ) := by
        ext x
        simp only [reflX, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, mem_preimage, mem_prod,
          mem_Ioo, mem_univ, and_true]
        change a < -(WithLp.ofLp x).1 ∧ -(WithLp.ofLp x).1 < b ↔
          -b < (WithLp.ofLp x).1 ∧ (WithLp.ofLp x).1 < -a
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hset : reflX ⁻¹' {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u r (WithLp.ofLp x).1} =
          {x : WithLp 2 (ℝ × ℝ) | (WithLp.ofLp x).2 < u' r (WithLp.ofLp x).1} := by
        ext x; simp [reflX, u']
      rw [← hdom, ← hset]
      exact IsFractionalLocallyAlmostMinimal.preimage_linearIsometryEquiv reflX hmin
  have hu'0 : Tendsto (u' 0) (𝓝[>] (-b)) (𝓝 (v' (-b))) := by
    change Tendsto (fun x ↦ u 0 (-x)) (𝓝[>] (-b)) (𝓝 (v (- -b)))
    rw [neg_neg]
    exact hu0.comp (tendsto_neg_nhdsGT_nhdsLT b)
  obtain ⟨c, hc, hfreq⟩ := dipierro_savin_valdinoci_genericity_stickiness hs0 hs1 hsα hα1 hd
    (neg_lt_neg hab) hv' hφ' hφ'_supp (fun x ↦ hφ_nonneg (-x)) hφ'_zero hφ'_ne hu' hu'0 ht
  refine ⟨c, by simpa [v'] using hc, ?_⟩
  rw [Filter.frequently_iff] at hfreq ⊢
  intro U hU
  obtain ⟨x, hxU, hcx⟩ := hfreq ((tendsto_neg_nhdsGT_nhdsLT b) hU)
  exact ⟨-x, hxU, hcx⟩

end Megatheorems

end PaperLib.MeasureTheory

end

