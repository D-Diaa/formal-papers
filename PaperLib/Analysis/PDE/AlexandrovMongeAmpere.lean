/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure

import PaperLib.Analysis.PDE.MongeAmpere
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Convergence

/-!
# Alexandrov Monge–Ampère Measure, Comparison Principles, and Pogorelov Singular Profile

This module develops textbook infrastructure on standard Lean axioms for real Monge–Ampère
equations in Alexandrov measure form, subdifferential optimal-transport pushforward, maximum and
comparison principles, and Pogorelov's singular counterexample:

1. **Domain-localized Alexandrov Monge–Ampère measure (`mongeAmpereMeasure`)**: wraps
   `TauCeti.mongeAmpereMeasure` on arbitrary subsets `Ω ⊆ E` without `DecidablePred` hypotheses,
   proves vanishing on empty domains and affine potentials, constant-shift invariance, locality
   under convex open restriction, consistency with `(μ.restrict Ω).withDensity (det D²u)` for
   twice-differentiable convex potentials, and defines Alexandrov solutions
   (`IsAlexandrovMongeAmpereSol`, `AlexandrovMongeAmpereSolution`) together with Brenier weighted
   gradient change of variables (`brenier_weighted_mongeAmpere_apply`).
2. **Alexandrov maximum principle, weak continuity, and comparison principle
   (`alexandrov_maximum_and_comparison`)**: compact finiteness, shifted Alexandrov maximum
   principle `(inf_{∂Ω} u - u(x₀))_+^n |B_1| ≤ 2^{n+1} diam(Ω)^{n-1} dist(x₀, Ωᶜ) μ_u(Ω)` with
   explicit `BddBelow` / `BddAbove` frontier guards, weak measure continuity under locally uniform
   convergence, comparison principle, and Dirichlet uniqueness.
3. **Pogorelov singular Monge–Ampère profile (`pogorelovProfile`,
   `pogorelovProfile_properties`)**: for `u(x', x_n) = ‖x'‖^{2 - 2/n} (1 + x_n²)` in dimension
   `n = m + 1 ≥ 3`, proves global `C¹` regularity, vanishing along the interior segment `{x' = 0}`
   (refuting strict convexity without boundary normalization), failure of `C^{1,1}` at the origin,
   the exact radial `W^{2,q}` threshold `q < n(n - 1)/2`, and for `n = 3` global convexity on
   `{|x₃| < 1/3}` together with the exact Hessian determinant
   `det D²u(x₁, x₂, x₃) = (32/27)(1 + x₃²)(1 - 7 x₃²) ∈ [2/3, 34/27]` off `{x₁ = x₂ = 0}` on
   `{|x₃| ≤ 1/4}`.

## Main definitions

* `PaperLib.Analysis.PDE.mongeAmpereMeasure`: domain-localized Alexandrov Monge–Ampère measure on
  arbitrary subsets `Ω ⊆ E`.
* `PaperLib.Analysis.PDE.IsAlexandrovMongeAmpereSol`,
  `PaperLib.Analysis.PDE.AlexandrovMongeAmpereSolution`: Alexandrov weak solution predicate and
  bundled solution structure.
* `PaperLib.Analysis.PDE.pogorelovHorizSq`, `PaperLib.Analysis.PDE.pogorelovProfile`: Pogorelov's
  horizontal squared norm and singular Monge–Ampère profile in dimension `n = m + 1 ≥ 3`.

## Main results

* `PaperLib.Analysis.PDE.mongeAmpereMeasure_apply`, `mongeAmpereMeasure_empty`,
  `mongeAmpereMeasure_compl`, `mongeAmpereMeasure_add_const`,
  `mongeAmpereMeasure_eq_withDensity_det`, `mongeAmpereMeasure_affine`,
  `mongeAmpereMeasure_restrict_subdomain`,
  `PaperLib.Analysis.PDE.isAlexandrovMongeAmpereSol_affine`,
  `PaperLib.Analysis.PDE.isAlexandrovMongeAmpereSol_half_norm_sq`: domain-localized Monge–Ampère
  measure API and affine/quadratic Alexandrov solution producers.
* `PaperLib.Analysis.PDE.brenier_weighted_mongeAmpere_apply`: Brenier weighted Monge–Ampère
  change-of-variables identity.
* `PaperLib.Analysis.PDE.mongeAmpereMeasure_lt_top_of_isCompact`,
  `PaperLib.Analysis.PDE.alexandrov_maximum_principle_frontier_inf`,
  `PaperLib.Analysis.PDE.alexandrov_maximum_and_comparison`: compact finiteness, shifted
  Alexandrov maximum principle, weak continuity, comparison principle, and Dirichlet uniqueness.
* `PaperLib.Analysis.PDE.pogorelovHorizSq_zero`, `pogorelovProfile_zero`,
  `PaperLib.Analysis.PDE.pogorelovProfile_properties`: global `C¹`, non-strict convexity, `C^{1,1}`
  failure, radial `W^{2,q}` threshold, and 3D Hessian determinant bounds for `pogorelovProfile`.

## References

* A. Figalli, *The Monge–Ampère Equation and Its Applications*, Zurich Lectures in Advanced
  Mathematics, European Mathematical Society, 2017, Chapters 2–3 (`10.4171/170`).
* C. E. Gutiérrez, *The Monge–Ampère Equation*, 2nd ed., Birkhäuser, 2016, Chapters 1, 3, and 5
  (1st ed. 2001, `10.1007/978-1-4612-0195-3`).
* L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS Colloquium Publications
  **43**, 1995 (`10.1090/coll/043`).
* Y. Brenier, *Polar factorization and monotone rearrangement of vector-valued functions*, Comm.
  Pure Appl. Math. **44** (1991), no. 4, 375–417 (`10.1002/cpa.3160440402`).
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Domain-Localized Alexandrov Monge–Ampère Measure and Solutions -/

section MeasureAndSolutions

/-- Domain-localized Alexandrov Monge–Ampère measure `μ_u` of `u : E → ℝ` on `Ω ⊆ E` with respect
to a reference measure `μ`, obtained by extending `u` by `⊤` outside `Ω`. -/
@[expose] def mongeAmpereMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Ω : Set E) (u : E → ℝ) : Measure E :=
  TauCeti.mongeAmpereMeasure μ fun x ↦
    @ite EReal (x ∈ Ω) (Classical.propDecidable (x ∈ Ω)) (u x : EReal) ⊤

/-- Subgradient-image evaluation of `mongeAmpereMeasure` on measurable sets `s ⊆ E`. -/
theorem mongeAmpereMeasure_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {ν : Measure E} [ν.IsAddHaarMeasure] (hμ : μ ≪ ν)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u)
    {s : Set E} (hs : MeasurableSet s) :
    mongeAmpereMeasure μ Ω u s =
      μ (⋃ x ∈ s ∩ Ω, {y : E | ∀ x' ∈ Ω, u x + ⟪x' - x, y⟫_ℝ ≤ u x'}) := by
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  exact TauCeti.mongeAmpereMeasure_ite_apply μ hΩ hu hμ hs

/-- On the empty domain `∅`, `mongeAmpereMeasure` is the zero measure. -/
@[simp, grind =]
theorem mongeAmpereMeasure_empty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (u : E → ℝ) :
    mongeAmpereMeasure μ ∅ u = 0 := by
  let f : E → EReal := fun x ↦
    @ite EReal (x ∈ (∅ : Set E)) (Classical.propDecidable _) (u x : EReal) ⊤
  have hint : interior {x : E | f x ≠ ⊤} = ∅ := by
    have hset : {x : E | f x ≠ ⊤} = ∅ := by ext x; simp [f]
    simp [hset]
  have huniv : TauCeti.mongeAmpereMeasure μ f Set.univ = 0 := by
    have hc := TauCeti.mongeAmpereMeasure_compl_interior μ (f := f)
    rwa [hint, compl_empty] at hc
  exact Measure.measure_univ_eq_zero.mp huniv

/-- Outside an open domain `Ω`, `mongeAmpereMeasure μ Ω u` assigns measure zero to `Ωᶜ`. -/
@[simp]
theorem mongeAmpereMeasure_compl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {Ω : Set E} (hΩ : IsOpen Ω) (u : E → ℝ) :
    mongeAmpereMeasure μ Ω u Ωᶜ = 0 := by
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  have hc := TauCeti.mongeAmpereMeasure_compl_interior μ
    (f := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤)
  have hint : interior {x : E | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
    have hs : {x : E | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hs, hΩ.interior_eq]
  rwa [hint] at hc

/-- Invariance of `mongeAmpereMeasure` under adding a real constant `c` to `u`. -/
theorem mongeAmpereMeasure_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {ν : Measure E} [ν.IsAddHaarMeasure] (hμ : μ ≪ ν)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (c : ℝ) :
    mongeAmpereMeasure μ Ω (fun x ↦ u x + c) = mongeAmpereMeasure μ Ω u := by
  have huc : ConvexOn ℝ Ω (fun x ↦ u x + c) := hu.add_const c
  ext s hs
  rw [mongeAmpereMeasure_apply μ hμ hΩ huc hs, mongeAmpereMeasure_apply μ hμ hΩ hu hs]
  congr 1
  refine iUnion₂_congr fun x _ ↦ ?_
  ext y
  exact forall₂_congr fun x' _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Classical consistency: for a convex potential `u` on an open set `Ω` such that `u` and `∇ u`
are differentiable on `Ω`, `mongeAmpereMeasure μ Ω u` equals `(μ.restrict Ω).withDensity (det D²u)`
for every additive Haar measure `μ`. -/
theorem mongeAmpereMeasure_eq_withDensity_det {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (hd : DifferentiableOn ℝ u Ω)
    (hd₂ : DifferentiableOn ℝ (∇ u) Ω) :
    mongeAmpereMeasure μ Ω u =
      (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (fderiv ℝ (∇ u) x).det := by
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  exact TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det μ hΩ hu hd hd₂

/-- On any open convex subset `Ω` of a nontrivial space `E`, the Alexandrov Monge–Ampère measure of
an affine function `x ↦ ℓ x + c` vanishes identically. -/
@[simp]
theorem mongeAmpereMeasure_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    mongeAmpereMeasure μ Ω (fun x ↦ ℓ x + c) = 0 := by
  have heq : (fun x : E ↦ ℓ x + c) = TauCeti.mongeAmpereParaboloid 0 0 ℓ c := by
    ext x; simp [TauCeti.mongeAmpereParaboloid_apply]
  have hcd := TauCeti.contDiff_mongeAmpereParaboloid 0 (0 : E) ℓ c
  have hconv := (TauCeti.convexOn_mongeAmpereParaboloid le_rfl (0 : E) ℓ c).subset
    (subset_univ Ω) hΩc
  rw [heq, mongeAmpereMeasure_eq_withDensity_det μ hΩ hconv
    (hcd.differentiable (by simp)).differentiableOn
    (by
      have hg : ∇ (TauCeti.mongeAmpereParaboloid 0 (0 : E) ℓ c) =
          fun _ ↦ (InnerProductSpace.toDual ℝ E).symm ℓ := by
        ext x; simp
      rw [hg]
      exact differentiableOn_const _)]
  have hdet0 : ∀ x : E,
      ENNReal.ofReal (fderiv ℝ (∇ (TauCeti.mongeAmpereParaboloid 0 (0 : E) ℓ c)) x).det = 0 := by
    intro x
    rw [TauCeti.det_fderiv_gradient_mongeAmpereParaboloid, zero_pow finrank_pos.ne',
      ENNReal.ofReal_zero]
  simp_rw [hdet0]
  exact withDensity_zero

/-- Locality of `mongeAmpereMeasure`: restricting a convex function `u` on `Ω` to an open convex
subdomain `U ⊆ Ω` restricts its Monge–Ampère measure to `U`. -/
theorem mongeAmpereMeasure_restrict_subdomain {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) {Ω U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) (hUΩ : U ⊆ Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) :
    mongeAmpereMeasure μ U u = (mongeAmpereMeasure μ Ω u).restrict U := by
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  let _ : DecidablePred (· ∈ U) := fun x ↦ Classical.propDecidable (x ∈ U)
  exact TauCeti.mongeAmpereMeasure_ite_eq_restrict μ hU hUc hUΩ hu

/-- Alexandrov weak solution of the Monge–Ampère equation `det D²u = ν` on an open convex set
`Ω ⊆ E` with respect to reference measure `μ`. -/
structure IsAlexandrovMongeAmpereSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Ω : Set E) (u : E → ℝ) (ν : Measure E) : Prop where
  isOpen_domain : IsOpen Ω
  convexOn_sol : ConvexOn ℝ Ω u
  measure_eq : mongeAmpereMeasure μ Ω u = ν.restrict Ω

/-- Bundled Alexandrov Monge–Ampère solution on `Ω ⊆ E` pairing the convex potential `u` with its
generated Borel measure `ν` on `Ω`. -/
structure AlexandrovMongeAmpereSolution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Ω : Set E) where
  /-- Underlying convex potential `u : E → ℝ`. -/
  toFun : E → ℝ
  /-- Right-hand side Borel measure `ν` on `Ω`. -/
  rhsMeasure : Measure E
  isSol : IsAlexandrovMongeAmpereSol μ Ω toFun rhsMeasure

instance instCoeFunAlexandrovMongeAmpereSolution (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Ω : Set E) :
    CoeFun (AlexandrovMongeAmpereSolution E μ Ω) (fun _ ↦ E → ℝ) :=
  ⟨AlexandrovMongeAmpereSolution.toFun⟩

@[ext]
theorem AlexandrovMongeAmpereSolution.ext {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {Ω : Set E} {s₁ s₂ : AlexandrovMongeAmpereSolution E μ Ω}
    (hf : ∀ x, s₁ x = s₂ x) (hν : s₁.rhsMeasure = s₂.rhsMeasure) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [mk.injEq]; exact ⟨funext hf, hν⟩

instance instInhabitedAlexandrovMongeAmpereSolutionEmpty (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) :
    Inhabited (AlexandrovMongeAmpereSolution E μ ∅) :=
  ⟨⟨0, 0, isOpen_empty, ⟨convex_empty, by simp⟩, by simp⟩⟩

/-- Every affine function `x ↦ ℓ x + c` on an open convex domain `Ω` of a nontrivial space `E` is
an Alexandrov Monge–Ampère solution of `det D²u = 0`. -/
theorem isAlexandrovMongeAmpereSol_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) (ℓ : E →L[ℝ] ℝ) (c : ℝ) :
    IsAlexandrovMongeAmpereSol μ Ω (fun x ↦ ℓ x + c) 0 := by
  refine ⟨hΩ, ((ℓ.toLinearMap.convexOn convex_univ).subset (subset_univ Ω) hΩc).add
    (convexOn_const c hΩc), ?_⟩
  simp [mongeAmpereMeasure_affine μ hΩ hΩc ℓ c]

/-- For `α ≥ 0`, the quadratic potential `x ↦ (α / 2) * ‖x‖ ^ 2` on an open convex domain `Ω` is
an Alexandrov Monge–Ampère solution of `det D²u = α ^ finrank ℝ E`. -/
theorem isAlexandrovMongeAmpereSol_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {α : ℝ} (hα : 0 ≤ α) :
    IsAlexandrovMongeAmpereSol μ Ω (fun x ↦ α / 2 * ‖x‖ ^ 2)
      (ENNReal.ofReal (α ^ finrank ℝ E) • μ) := by
  have heq : (fun x : E ↦ α / 2 * ‖x‖ ^ 2) = TauCeti.mongeAmpereParaboloid α 0 0 0 := by
    ext x; simp [TauCeti.mongeAmpereParaboloid_apply]
  have hcd := TauCeti.contDiff_mongeAmpereParaboloid α (0 : E) 0 0
  have hconv : ConvexOn ℝ Ω (fun x : E ↦ α / 2 * ‖x‖ ^ 2) := by
    rw [heq]
    exact (TauCeti.convexOn_mongeAmpereParaboloid hα (0 : E) 0 0).subset (subset_univ Ω) hΩc
  refine ⟨hΩ, hconv, ?_⟩
  rw [heq, mongeAmpereMeasure_eq_withDensity_det μ hΩ (heq ▸ hconv)
    (hcd.differentiable (by simp)).differentiableOn
    (by
      have hg : ∇ (TauCeti.mongeAmpereParaboloid α (0 : E) 0 0) = fun x ↦ α • x := by
        ext x; simp
      rw [hg]
      exact (differentiable_id.const_smul α).differentiableOn)]
  simp_rw [TauCeti.det_fderiv_gradient_mongeAmpereParaboloid]
  rw [withDensity_const, Measure.restrict_smul]

/- Non-vacuity witness: `AlexandrovMongeAmpereSolution` is inhabited on `ball 0 2 ⊆ ℝ²` via the
quadratic potential `(1 / 2) * ‖x‖²`. -/
example :
    Nonempty (AlexandrovMongeAmpereSolution (EuclideanSpace ℝ (Fin 2)) volume (ball 0 2)) :=
  ⟨⟨_, _, isAlexandrovMongeAmpereSol_half_norm_sq volume isOpen_ball (convex_ball 0 2)
    (α := 1) zero_le_one⟩⟩

/-- **Brenier Weighted Monge–Ampère Identity**: for a twice-differentiable convex potential `u` on
an open domain `Ω` and target density `g : E → ℝ≥0∞`, the weighted Alexandrov measure
`mongeAmpereMeasure (μ.withDensity g) Ω u` on any measurable subset `s ⊆ Ω` equals
`∫⁻ x in s, ofReal (det D²u(x)) * g(∇ u(x)) dμ(x)`. -/
theorem brenier_weighted_mongeAmpere_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (hd : DifferentiableOn ℝ u Ω)
    (hd₂ : DifferentiableOn ℝ (∇ u) Ω) (g : E → ℝ≥0∞)
    {s : Set E} (hs : MeasurableSet s) (hsΩ : s ⊆ Ω) :
    mongeAmpereMeasure (μ.withDensity g) Ω u s =
      ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ (∇ u) x).det * g (∇ u x) ∂μ := by
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  set f : E → EReal := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hu
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x ↦ by dsimp [f]; split_ifs <;> simp
  have hset : {x : E | f x ≠ ⊤} = Ω := by ext x; dsimp [f]; by_cases hx : x ∈ Ω <;> simp [hx]
  have hD : interior {x : E | f x ≠ ⊤} = Ω := by rw [hset, hΩ.interior_eq]
  have hF_nhd : ∀ x ∈ Ω, (fun x' ↦ (f x').toReal) =ᶠ[𝓝 x] u := fun x hx ↦ by
    filter_upwards [hΩ.mem_nhds hx] with x' hx'
    simp [f, hx']
  have hG_nhd : ∀ x ∈ Ω, (∇ fun x' ↦ (f x').toReal) =ᶠ[𝓝 x] ∇ u := fun x hx ↦
    (hF_nhd x hx).gradient
  have hdF : ∀ x ∈ Ω, DifferentiableAt ℝ (fun x' ↦ (f x').toReal) x := fun x hx ↦
    ((hd x hx).differentiableAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq (hF_nhd x hx)
  have hdG : ∀ x ∈ Ω, DifferentiableAt ℝ (∇ fun x' ↦ (f x').toReal) x := fun x hx ↦
    ((hd₂ x hx).differentiableAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq (hG_nhd x hx)
  have hP : ∀ x ∈ s,
      TauCeti.subdifferential (innerₗ E) f x = {(∇ fun x' ↦ (f x').toReal) x} ∧
        (fderiv ℝ (∇ fun x' ↦ (f x').toReal) x).IsPositive ∧
        ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E) f x',
          ‖y' - (∇ fun x' ↦ (f x').toReal) x -
            fderiv ℝ (∇ fun x' ↦ (f x').toReal) x (x' - x)‖ ≤ ε * ‖x' - x‖ := by
    intro x hxs
    have hxΩ : x ∈ Ω := hsΩ hxs
    have hxD : x ∈ interior {x : E | f x ≠ ⊤} := hD.symm ▸ hxΩ
    have hH := (hdG x hxΩ).hasFDerivAt
    have hexp : ∀ ε > 0, ∀ᶠ x' in 𝓝 x, ∀ y' ∈ TauCeti.subdifferential (innerₗ E) f x',
        ‖y' - (∇ fun x' ↦ (f x').toReal) x -
          fderiv ℝ (∇ fun x' ↦ (f x').toReal) x (x' - x)‖ ≤ ε * ‖x' - x‖ := fun ε hε ↦ by
      filter_upwards [hH.isLittleO.bound hε, hΩ.mem_nhds hxΩ] with x' hx' hx'Ω y' hy'
      have hf_nhds : {z : E | f z ≠ ⊤} ∈ 𝓝 x' := hset.symm ▸ hΩ.mem_nhds hx'Ω
      rwa [← TauCeti.gradient_toReal_eq_of_mem_subdifferential hy' hf_nhds (hdF x' hx'Ω)]
    have hf_nhds_x : {z : E | f z ≠ ⊤} ∈ 𝓝 x := hset.symm ▸ hΩ.mem_nhds hxΩ
    refine ⟨TauCeti.subdifferential_eq_singleton_gradient_of_forall_mem_subdifferential_norm_sub_le
      (TauCeti.eventually_nonempty_subdifferential hf_conv hf_bot hf_nhds_x) hexp, ?_, hexp⟩
    exact (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp
      (TauCeti.isPositive_of_hasFDerivAt_gradient hf_conv hf_bot hxD
        (eventually_of_mem (hΩ.mem_nhds hxΩ) hdF) hH)
  have hac : μ.withDensity g ≪ μ := withDensity_absolutelyContinuous μ g
  unfold mongeAmpereMeasure
  rw [TauCeti.mongeAmpereMeasure_apply (μ.withDensity g) hf_conv hf_bot hac
    hs, hD, inter_eq_left.mpr hsΩ]
  have himage : TauCeti.subgradientImage (innerₗ E) f s =
      (∇ fun x' ↦ (f x').toReal) '' s := by
    ext y
    simp only [TauCeti.mem_subgradientImage_iff, mem_image]
    refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
    rw [(hP x hx).1, mem_singleton_iff, eq_comm]
  have hsZ : MeasurableSet (s ∩ {x : E | (fderiv ℝ (∇ fun x' ↦ (f x').toReal) x).det ≠ 0}) :=
    hs.inter ((measurableSet_singleton 0).compl.preimage
      (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ _)))
  rw [himage, TauCeti.withDensity_image_gradient_eq_setLIntegral μ hf_conv hsZ hP g]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  have hxΩ : x ∈ Ω := hsΩ hx
  rw [(hG_nhd x hxΩ).fderiv_eq, (hG_nhd x hxΩ).self_of_nhds]

end MeasureAndSolutions

/-! ### 2. Alexandrov Maximum Principle, Weak Continuity, and Comparison Principle -/

section MaximumAndComparison

/-- Compact subsets `K ⊆ Ω` carry finite Alexandrov Monge–Ampère mass whenever `μ` is finite on
compact sets. -/
theorem mongeAmpereMeasure_lt_top_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {ν : Measure E} [ν.IsAddHaarMeasure]
    (hμ : μ ≪ ν) {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) :
    mongeAmpereMeasure μ Ω u K < (⊤ : ℝ≥0∞) := by
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  refine TauCeti.mongeAmpereMeasure_lt_top μ
    (TauCeti.convexOn_iff_convex_epigraph_ite.mp hu)
    (fun x ↦ by split_ifs <;> simp) hμ hK ?_
  have hD : interior {x : E | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
    have hs : {x : E | (if x ∈ Ω then (u x : EReal) else ⊤) ≠ ⊤} = Ω := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hs, hΩ.interior_eq]
  rwa [hD]

/-- **Shifted Alexandrov Maximum Principle**: on a nonempty bounded open convex set `Ω ⊆ E`
(`dim E ≥ 1`), the frontier values `u '' frontier Ω` are bounded below and above, and for every
`x₀ ∈ Ω`,
`(inf_{∂Ω} u - u x₀)_+ ^ dim E * μ(B_1) ≤ 2^{dim E + 1} diam(Ω)^{dim E - 1} dist(x₀, Ωᶜ) μ_u(Ω)`.
-/
theorem alexandrov_maximum_principle_frontier_inf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) (huc : ContinuousOn u (closure Ω))
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    BddBelow (u '' frontier Ω) ∧
      BddAbove (u '' frontier Ω) ∧
      ENNReal.ofReal (sInf (u '' frontier Ω) - u x₀) ^ finrank ℝ E * μ (ball 0 1) ≤
        2 ^ (finrank ℝ E + 1) * ENNReal.ofReal (diam Ω ^ (finrank ℝ E - 1) * infDist x₀ Ωᶜ) *
          mongeAmpereMeasure μ Ω u Ω := by
  have hK_fr : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hK_img : IsCompact (u '' frontier Ω) :=
    hK_fr.image_of_continuousOn (huc.mono frontier_subset_closure)
  refine ⟨hK_img.bddBelow, hK_img.bddAbove, ?_⟩
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  set m : ℝ := sInf (u '' frontier Ω)
  have hfr_nn : ∀ x ∈ frontier Ω, 0 ≤ u x - m := fun x hx ↦
    sub_nonneg.mpr (csInf_le hK_img.bddBelow (mem_image_of_mem u hx))
  have hsub_add : (fun x ↦ u x - m) = u + fun _ ↦ -m := by ext x; simp only [Pi.add_apply]; ring
  have hu_shift : ConvexOn ℝ Ω (fun x ↦ u x - m) := by
    rw [hsub_add]
    exact hu.add (convexOn_const (-m) hu.1)
  have hshift := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure μ hΩo hΩb
    hu_shift (huc.sub continuousOn_const) hfr_nn hx₀
  have hneg : -(u x₀ - m) = m - u x₀ := by ring
  have hma_eq : mongeAmpereMeasure μ Ω (fun x ↦ u x + (-m)) = mongeAmpereMeasure μ Ω u :=
    mongeAmpereMeasure_add_const μ Measure.AbsolutelyContinuous.rfl hΩo hu (-m)
  have hsub_add' : (fun x ↦ u x - m) = fun x ↦ u x + (-m) := by ext x; ring
  have hma_unfold :
      (TauCeti.mongeAmpereMeasure μ fun x ↦ if x ∈ Ω then ((u x - m : ℝ) : EReal) else ⊤) =
        mongeAmpereMeasure μ Ω (fun x ↦ u x - m) := by
    unfold mongeAmpereMeasure
    rfl
  rw [hneg] at hshift
  rwa [hma_unfold, hsub_add', hma_eq] at hshift

/-- **Borel Finiteness, Alexandrov Maximum Principle, Weak Continuity, Comparison Principle, and
Dirichlet Uniqueness** for `mongeAmpereMeasure`. -/
theorem alexandrov_maximum_and_comparison {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    (∀ {K : Set E} {u : E → ℝ}, IsCompact K → K ⊆ Ω → ConvexOn ℝ Ω u →
        mongeAmpereMeasure μ Ω u K < (⊤ : ℝ≥0∞)) ∧
      (∀ {u : E → ℝ} {x₀ : E}, ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → x₀ ∈ Ω →
        BddBelow (u '' frontier Ω) ∧
          ENNReal.ofReal (sInf (u '' frontier Ω) - u x₀) ^ finrank ℝ E * μ (ball 0 1) ≤
            2 ^ (finrank ℝ E + 1) * ENNReal.ofReal (diam Ω ^ (finrank ℝ E - 1) * infDist x₀ Ωᶜ) *
              mongeAmpereMeasure μ Ω u Ω) ∧
      (∀ {F : ℕ → E → ℝ} {u : E → ℝ} {s : Set E},
        (∀ᶠ k in atTop, ConvexOn ℝ Ω (F k)) →
        TendstoLocallyUniformlyOn F u atTop Ω →
        Bornology.IsBounded s → closure s ⊆ Ω →
        mongeAmpereMeasure μ Ω u (frontier s) = 0 →
        Tendsto (fun k ↦ mongeAmpereMeasure μ Ω (F k) s) atTop
          (𝓝 (mongeAmpereMeasure μ Ω u s))) ∧
      (∀ {u v : E → ℝ}, ConvexOn ℝ Ω u → ConvexOn ℝ Ω v →
        ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
        mongeAmpereMeasure μ Ω u ≤ mongeAmpereMeasure μ Ω v →
        (∀ x ∈ frontier Ω, v x ≤ u x) → ∀ x ∈ Ω, v x ≤ u x) ∧
      (∀ {u v : E → ℝ}, ConvexOn ℝ Ω u → ConvexOn ℝ Ω v →
        ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
        mongeAmpereMeasure μ Ω u = mongeAmpereMeasure μ Ω v →
        EqOn u v (frontier Ω) → EqOn u v Ω) := by
  let _ : DecidablePred (· ∈ Ω) := fun x ↦ Classical.propDecidable (x ∈ Ω)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K u hK hKΩ hu
    exact mongeAmpereMeasure_lt_top_of_isCompact μ Measure.AbsolutelyContinuous.rfl hΩo hK hKΩ hu
  · intro u x₀ hu huc hx₀
    obtain ⟨hbdd, _, est⟩ := alexandrov_maximum_principle_frontier_inf μ hΩo hΩb hu huc hx₀
    exact ⟨hbdd, est⟩
  · intro F u s hF hFu hsb hsΩ hfr
    exact TauCeti.tendsto_mongeAmpereMeasure μ Measure.AbsolutelyContinuous.rfl
      hΩo hF hFu hsb hsΩ hfr
  · intro u v hu hv huc hvc hMA hfr x hx
    exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier μ hΩo hΩb hu hv huc hvc hMA hfr hx
  · intro u v hu hv huc hvc hMA hfr
    exact TauCeti.eqOn_of_mongeAmpereMeasure_eq_of_eqOn_frontier μ hΩo hΩb hu hv huc hvc hMA hfr

end MaximumAndComparison

/-! ### 3. Pogorelov Singular Monge–Ampère Profile -/

section PogorelovProfile

/-- Horizontal squared Euclidean norm `∑_{i < m} x_i²` on `ℝ^{m+1}`. -/
@[expose] def pogorelovHorizSq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ∑ i : Fin m, x.ofLp (Fin.castSucc i) ^ 2

/-- Pogorelov's singular Monge–Ampère profile
`u(x', x_{m+1}) = (∑_{i < m} x_i²)^{1 - 1/(m+1)} (1 + x_{m+1}²)` in dimension `n = m + 1 ≥ 3`. -/
@[expose] def pogorelovProfile (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  pogorelovHorizSq x ^ (1 - 1 / ((m : ℝ) + 1)) * (1 + x.ofLp (Fin.last m) ^ 2)

@[simp]
theorem pogorelovHorizSq_zero (m : ℕ) :
    pogorelovHorizSq (0 : EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
  simp [pogorelovHorizSq]

@[simp]
theorem pogorelovProfile_zero {m : ℕ} (hm : 1 ≤ m) :
    pogorelovProfile m 0 = 0 := by
  have hp : 1 - 1 / ((m : ℝ) + 1) ≠ 0 := by
    have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hm
    linarith [div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1) |>.mpr hm1]
  rw [pogorelovProfile, pogorelovHorizSq_zero, Real.zero_rpow hp, zero_mul]

private lemma pogorelovHorizSq_nonneg {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    0 ≤ pogorelovHorizSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma pogorelovHorizSq_le_norm_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    pogorelovHorizSq x ≤ ‖x‖ ^ 2 := by
  have hn : ‖x‖ ^ 2 = (∑ i : Fin m, x.ofLp (Fin.castSucc i) ^ 2) + x.ofLp (Fin.last m) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
    · rw [Fin.sum_univ_castSucc]
      simp [Real.norm_eq_abs, sq_abs]
    · exact Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hn, pogorelovHorizSq]
  linarith [sq_nonneg (x.ofLp (Fin.last m))]

private lemma coord_eq_zero_of_pogorelovHorizSq_eq_zero {m : ℕ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (h0 : pogorelovHorizSq x = 0) (i : Fin m) :
    x.ofLp (Fin.castSucc i) = 0 := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x.ofLp (Fin.castSucc j)))).mp
    h0 i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hall

private lemma pogorelovExp_gt_half {m : ℕ} (hm : 2 ≤ m) :
    (1 / 2 : ℝ) < 1 - 1 / ((m : ℝ) + 1) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdiv : 1 / ((m : ℝ) + 1) < 1 / 2 :=
    one_div_lt_one_div_of_lt zero_lt_two (by linarith)
  linarith

private lemma hasFDerivAt_pogorelovHorizPow {m : ℕ} (hm : 2 ≤ m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let p : ℝ := 1 - 1 / ((m : ℝ) + 1)
    HasFDerivAt (fun y ↦ pogorelovHorizSq y ^ p)
      ((2 * p * pogorelovHorizSq x ^ (p - 1)) •
        ∑ i : Fin m, x.ofLp (Fin.castSucc i) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) x := by
  intro p
  have hp_gt_half : (1 / 2 : ℝ) < p := pogorelovExp_gt_half hm
  have hp_pos : 0 < p := lt_trans (by norm_num) hp_gt_half
  rcases eq_or_lt_of_le (pogorelovHorizSq_nonneg x) with hz_rev | hpos
  · have hz : pogorelovHorizSq x = 0 := hz_rev.symm
    have hclm0 : ((2 * p * pogorelovHorizSq x ^ (p - 1)) •
        ∑ i : Fin m, x.ofLp (Fin.castSucc i) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) = 0 := by
      have hsum0 : (∑ i : Fin m, x.ofLp (Fin.castSucc i) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [coord_eq_zero_of_pogorelovHorizSq_eq_zero hz i, zero_smul]
      rw [hsum0, smul_zero]
    rw [hclm0, hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    have hexp_pos : 0 < 2 * p - 1 := by linarith
    have htend : Tendsto (fun h : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖h‖ ^ (2 * p - 1))
        (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero, Real.zero_rpow hexp_pos.ne'] using
        (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin (m + 1)))).rpow_const
          (Or.inr hexp_pos.le)
    filter_upwards [htend.eventually (gt_mem_nhds hε)] with h hh_lt
    have hshift : pogorelovHorizSq (x + h) = pogorelovHorizSq h := by
      dsimp only [pogorelovHorizSq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx0 := coord_eq_zero_of_pogorelovHorizSq_eq_zero hz i
      have hadd : (x + h).ofLp (Fin.castSucc i) = x.ofLp (Fin.castSucc i) +
          h.ofLp (Fin.castSucc i) := rfl
      rw [hadd, hx0, zero_add]
    simp only [hz, Real.zero_rpow hp_pos.ne', sub_zero, zero_apply, hshift]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (pogorelovHorizSq_nonneg h) p)]
    by_cases hh0 : ‖h‖ = 0
    · have h_eq0 : h = 0 := norm_eq_zero.mp hh0
      simp [h_eq0, Real.zero_rpow hp_pos.ne']
    · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
      have hle1 : pogorelovHorizSq h ^ p ≤ (‖h‖ ^ 2) ^ p :=
        Real.rpow_le_rpow (pogorelovHorizSq_nonneg h) (pogorelovHorizSq_le_norm_sq h) hp_pos.le
      have hpow_split : (‖h‖ ^ 2) ^ p = ‖h‖ ^ (2 * p - 1) * ‖h‖ := by
        rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_mul hh_pos.le]
        conv_rhs => rw [← Real.rpow_add_one hh_pos.ne']
        congr 1; push_cast; ring
      rw [hpow_split] at hle1
      have hh_lt' : ‖h‖ ^ (2 * p - 1) < ε := by simpa using hh_lt
      exact hle1.trans (mul_le_mul_of_nonneg_right hh_lt'.le hh_pos.le)
  · have hd_sq : HasFDerivAt pogorelovHorizSq
        (∑ i : Fin m, (2 * x.ofLp (Fin.castSucc i)) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) x := by
      dsimp only [pogorelovHorizSq]
      have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y.ofLp (Fin.castSucc i) ^ 2)
            ((2 * x.ofLp (Fin.castSucc i)) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) x := fun i _ ↦ by
        refine (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).hasFDerivAt
          (x := x)).pow 2).congr_fderiv ?_
        ext v; simp [smul_apply]
      have hsum_eq : pogorelovHorizSq = ∑ i : Fin m,
          fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y.ofLp (Fin.castSucc i) ^ 2 := by
        ext y; simp [pogorelovHorizSq]
      exact hsum_eq ▸ HasFDerivAt.sum hall
    refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).comp_hasFDerivAt x
      hd_sq).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, Finset.mul_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma contDiff_one_pogorelovProfile {m : ℕ} (hm : 2 ≤ m) :
    ContDiff ℝ 1 (pogorelovProfile m) := by
  set p : ℝ := 1 - 1 / ((m : ℝ) + 1)
  have hp_gt_half : (1 / 2 : ℝ) < p := pogorelovExp_gt_half hm
  have hc1_horiz : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ pogorelovHorizSq x ^ p) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_pogorelovHorizPow hm x).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          pogorelovHorizSq y ^ p) =
        fun x ↦ (2 * p * pogorelovHorizSq x ^ (p - 1)) •
          ∑ i : Fin m, x.ofLp (Fin.castSucc i) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i) :=
      funext fun x ↦ (hasFDerivAt_pogorelovHorizPow hm x).fderiv
    rw [hfderiv_eq, continuous_iff_continuousAt]
    intro x
    have hsq_cont : Continuous (pogorelovHorizSq (m := m)) := by
      unfold pogorelovHorizSq
      exact (Finset.univ : Finset (Fin m)).induction_on
        (by simp only [Finset.sum_empty]; exact continuous_const)
        fun i s hi ih ↦ by
          simp_rw [Finset.sum_insert hi]
          exact (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).continuous).pow 2).add ih
    rcases eq_or_lt_of_le (pogorelovHorizSq_nonneg x) with hz_rev | hpos
    · have hz : pogorelovHorizSq x = 0 := hz_rev.symm
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hsum0 : (∑ i : Fin m, x.ofLp (Fin.castSucc i) •
          EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [coord_eq_zero_of_pogorelovHorizSq_eq_zero hz i, zero_smul]
      have hx_val : ((2 * p * pogorelovHorizSq x ^ (p - 1)) •
          ∑ i : Fin m, x.ofLp (Fin.castSucc i) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) = 0 := by
        rw [hsum0, smul_zero]
      set C : ℝ := 2 * p * (m : ℝ) + 1
      have hexp : 0 < p - 1 / 2 := sub_pos.mpr hp_gt_half
      have htend : Tendsto
          (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ C * pogorelovHorizSq y ^ (p - 1 / 2))
          (𝓝 x) (𝓝 0) := by
        simpa only [hz, Real.zero_rpow hexp.ne', mul_zero] using
          ((hsq_cont.tendsto x).rpow_const (Or.inr hexp.le)).const_mul C
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (htend.eventually (gt_mem_nhds hε))
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      rw [hx_val, dist_zero_right]
      have hy_lt : C * pogorelovHorizSq y ^ (p - 1 / 2) < ε := hball hy
      rcases eq_or_lt_of_le (pogorelovHorizSq_nonneg y) with hy0_rev | hy_pos
      · have hy0 : pogorelovHorizSq y = 0 := hy0_rev.symm
        have hsum_y : (∑ i : Fin m, y.ofLp (Fin.castSucc i) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            rw [coord_eq_zero_of_pogorelovHorizSq_eq_zero hy0 i, zero_smul]
        rw [hsum_y, smul_zero, norm_zero]
        exact hε
      · have hcoord_le : ∀ i : Fin m,
            |y.ofLp (Fin.castSucc i)| ≤ pogorelovHorizSq y ^ (1 / 2 : ℝ) := fun i ↦ by
          rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (y.ofLp (Fin.castSucc j)))
            (Finset.mem_univ i)
        have hproj_le : ∀ i : Fin m,
            ‖EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)‖ ≤ 1 := fun i ↦
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
            rw [one_mul, Real.norm_eq_abs]
            exact PiLp.norm_apply_le v (Fin.castSucc i)
        have hsum_norm : ‖∑ i : Fin m, y.ofLp (Fin.castSucc i) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)‖ ≤
              (m : ℝ) * pogorelovHorizSq y ^ (1 / 2 : ℝ) := by
          calc
            ‖∑ i : Fin m, y.ofLp (Fin.castSucc i) •
                EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)‖
              ≤ ∑ i : Fin m, ‖y.ofLp (Fin.castSucc i) •
                  EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin m, pogorelovHorizSq y ^ (1 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
                calc
                  |y.ofLp (Fin.castSucc i)| * ‖EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)‖
                    ≤ pogorelovHorizSq y ^ (1 / 2 : ℝ) * 1 :=
                      mul_le_mul (hcoord_le i) (hproj_le i) (norm_nonneg _)
                        (Real.rpow_nonneg hy_pos.le _)
                  _ = pogorelovHorizSq y ^ (1 / 2 : ℝ) := mul_one _
            _ = (m : ℝ) * pogorelovHorizSq y ^ (1 / 2 : ℝ) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hfull_le : ‖(2 * p * pogorelovHorizSq y ^ (p - 1)) •
            ∑ i : Fin m, y.ofLp (Fin.castSucc i) •
              EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)‖ ≤
            C * pogorelovHorizSq y ^ (p - 1 / 2) := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc
            2 * p * pogorelovHorizSq y ^ (p - 1) *
                ‖∑ i : Fin m, y.ofLp (Fin.castSucc i) •
                  EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)‖
              ≤ 2 * p * pogorelovHorizSq y ^ (p - 1) *
                  ((m : ℝ) * pogorelovHorizSq y ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_norm (by positivity)
            _ = (2 * p * (m : ℝ)) *
                  (pogorelovHorizSq y ^ (p - 1) * pogorelovHorizSq y ^ (1 / 2 : ℝ)) := by ring
            _ = (2 * p * (m : ℝ)) * pogorelovHorizSq y ^ (p - 1 / 2) := by
                rw [← Real.rpow_add hy_pos]; congr 2; ring
            _ ≤ C * pogorelovHorizSq y ^ (p - 1 / 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy_pos.le _)
                dsimp only [C]; linarith
        exact hfull_le.trans_lt hy_lt
    · have hc_sc : ContinuousAt (fun y ↦ 2 * p * pogorelovHorizSq y ^ (p - 1)) x :=
        continuousAt_const.mul (hsq_cont.continuousAt.rpow_const (Or.inl hpos.ne'))
      have hc_vec : ContinuousAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∑ i : Fin m, y.ofLp (Fin.castSucc i) •
            EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)) x :=
        (Finset.univ : Finset (Fin m)).induction_on
          (by simp only [Finset.sum_empty]; exact continuousAt_const)
          fun i s hi ih ↦ by
            simp_rw [Finset.sum_insert hi]
            exact (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).continuous.continuousAt).smul
              continuousAt_const).add ih
      exact hc_sc.smul hc_vec
  have hc1_vert : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ 1 + x.ofLp (Fin.last m) ^ 2) :=
    (contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).contDiff).pow 2)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  exact hc1_horiz.mul hc1_vert

private lemma convexOn_pogorelovThree :
    ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 3) | |x.ofLp 2| < 1 / 3} (pogorelovProfile 2) := by
  set Ω₃ : Set (EuclideanSpace ℝ (Fin 3)) := {x | |x.ofLp 2| < 1 / 3}
  have hΩ₃_open : IsOpen Ω₃ :=
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      continuous_const
  have hΩ₃_conv : Convex ℝ Ω₃ := by
    intro x hx y hy a b ha hb hab
    change |x.ofLp 2| < 1 / 3 at hx
    change |y.ofLp 2| < 1 / 3 at hy
    change |(a • x + b • y).ofLp 2| < 1 / 3
    have hlin : (a • x + b • y).ofLp 2 = a * x.ofLp 2 + b * y.ofLp 2 := rfl
    rw [hlin]
    calc
      |a * x.ofLp 2 + b * y.ofLp 2| ≤ |a * x.ofLp 2| + |b * y.ofLp 2| := abs_add_le _ _
      _ = a * |x.ofLp 2| + b * |y.ofLp 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * (1 / 3) + b * (1 / 3) := by
          by_cases ha0 : a = 0
          · subst ha0
            have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            linarith [mul_lt_mul_of_pos_left hx hap, mul_le_mul_of_nonneg_left hy.le hb]
      _ = 1 / 3 := by linear_combination (1 / 3 : ℝ) * hab
  have hconv_eps : ∀ ε : ℝ, 0 < ε →
      ConvexOn ℝ Ω₃ (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + ε ^ 2) ^ (2 / 3 : ℝ) * (1 + x.ofLp 2 ^ 2)) := by
    intro ε hε
    set S : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + ε ^ 2
    have hS_pos : ∀ x, 0 < S x := fun x ↦ by dsimp only [S]; positivity
    set uε : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ S x ^ (2 / 3 : ℝ) * (1 + x.ofLp 2 ^ 2)
    have hS_cd : ContDiff ℝ ⊤ S :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add contDiff_const
    have huε_cd : ContDiff ℝ ⊤ uε :=
      (hS_cd.rpow_const_of_ne fun x ↦ (hS_pos x).ne').mul
        (contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2))
    refine TauCeti.convexOn_of_hasFDerivAt_gradient hΩ₃_conv hΩ₃_open
      (fun x _ ↦ huε_cd.differentiable (by simp) x)
      (fun x _ ↦ ((huε_cd.contDiffAt (x := x)).eventually_differentiableAt_gradient
        (by simp)).self_of_nhds.hasFDerivAt)
      fun x hx v ↦ ?_
    set γ : ℝ → ℝ := fun t ↦ uε (x + t • v)
    have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hγ1 : ∀ t : ℝ, HasDerivAt γ ⟪v, ∇ uε (x + t • v)⟫_ℝ t := fun t ↦ by
      have hd_u : DifferentiableAt ℝ uε (x + t • v) :=
        huε_cd.differentiable (by simp) (x + t • v)
      have hd := hd_u.hasFDerivAt.comp_hasDerivAt t (hline t)
      have hgrad : (fderiv ℝ uε (x + t • v)) v = ⟪v, ∇ uε (x + t • v)⟫_ℝ := by
        rw [← inner_gradient_left, real_inner_comm]
      convert hgrad ▸ hd using 1
      rfl
    have hγ2_abstract : HasDerivAt (fun t : ℝ ↦ ⟪v, ∇ uε (x + t • v)⟫_ℝ)
        ⟪fderiv ℝ (∇ uε) x v, v⟫_ℝ 0 := by
      have hd_g : DifferentiableAt ℝ (∇ uε) x :=
        ((huε_cd.contDiffAt (x := x)).eventually_differentiableAt_gradient (by simp)).self_of_nhds
      have hd := HasFDerivAt.comp_hasDerivAt 0 (innerSL ℝ v).hasFDerivAt
        (HasFDerivAt.comp_hasDerivAt_of_eq 0 hd_g.hasFDerivAt (hline 0) (by simp))
      simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hd
    set x0 : ℝ := x.ofLp 0
    set x1 : ℝ := x.ofLp 1
    set x2 : ℝ := x.ofLp 2
    set v0 : ℝ := v.ofLp 0
    set v1 : ℝ := v.ofLp 1
    set v2 : ℝ := v.ofLp 2
    set σ : ℝ → ℝ := fun t ↦ (x0 + t * v0) ^ 2 + (x1 + t * v1) ^ 2 + ε ^ 2
    have hσ_pos : ∀ t, 0 < σ t := fun t ↦ by dsimp only [σ]; positivity
    have hγ_eq : γ = fun t ↦ σ t ^ (2 / 3 : ℝ) * (1 + (x2 + t * v2) ^ 2) := by
      ext t; rfl
    set A : ℝ := x0 * v0 + x1 * v1
    set Vh : ℝ := v0 ^ 2 + v1 ^ 2
    have hσ_der : ∀ t : ℝ, HasDerivAt σ (2 * (A + t * Vh)) t := fun t ↦ by
      have h0 : HasDerivAt (fun s : ℝ ↦ (x0 + s * v0) ^ 2) (2 * (x0 + t * v0) * v0) t := by
        refine ((((hasDerivAt_id t).mul_const v0).const_add x0).pow 2).congr_deriv ?_
        simp only [id_eq, one_mul]; ring
      have h1 : HasDerivAt (fun s : ℝ ↦ (x1 + s * v1) ^ 2) (2 * (x1 + t * v1) * v1) t := by
        refine ((((hasDerivAt_id t).mul_const v1).const_add x1).pow 2).congr_deriv ?_
        simp only [id_eq, one_mul]; ring
      refine ((h0.add h1).add (hasDerivAt_const t (ε ^ 2))).congr_deriv ?_
      dsimp only [A, Vh]; ring
    have hw_der : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 + (x2 + s * v2) ^ 2)
        (2 * (x2 + t * v2) * v2) t := fun t ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ (x2 + s * v2) ^ 2) (2 * (x2 + t * v2) * v2) t := by
        refine ((((hasDerivAt_id t).mul_const v2).const_add x2).pow 2).congr_deriv ?_
        simp only [id_eq, one_mul]; ring
      exact h2.const_add (1 : ℝ)
    have hγ1_explicit : ∀ t : ℝ, HasDerivAt γ
        ((4 / 3 : ℝ) * σ t ^ (-1 / 3 : ℝ) * (A + t * Vh) * (1 + (x2 + t * v2) ^ 2) +
          2 * σ t ^ (2 / 3 : ℝ) * (x2 + t * v2) * v2) t := fun t ↦ by
      rw [hγ_eq]
      have hp1 : HasDerivAt (fun s : ℝ ↦ σ s ^ (2 / 3 : ℝ))
          ((4 / 3 : ℝ) * σ t ^ (-1 / 3 : ℝ) * (A + t * Vh)) t := by
        refine ((hσ_der t).rpow_const (Or.inl (hσ_pos t).ne')).congr_deriv ?_
        rw [show (2 / 3 : ℝ) - 1 = -1 / 3 by ring]
        ring
      exact (hp1.mul (hw_der t)).congr_deriv (by ring)
    have h1_eq : (fun t : ℝ ↦ ⟪v, ∇ uε (x + t • v)⟫_ℝ) =
        fun t ↦ (4 / 3 : ℝ) * σ t ^ (-1 / 3 : ℝ) * (A + t * Vh) * (1 + (x2 + t * v2) ^ 2) +
          2 * σ t ^ (2 / 3 : ℝ) * (x2 + t * v2) * v2 :=
      funext fun t ↦ (hγ1 t).unique (hγ1_explicit t)
    have hd_pow_neg : HasDerivAt (fun t : ℝ ↦ σ t ^ (-1 / 3 : ℝ))
        ((-1 / 3 : ℝ) * σ 0 ^ (-4 / 3 : ℝ) * (2 * A)) 0 := by
      refine ((hσ_der 0).rpow_const (Or.inl (hσ_pos 0).ne')).congr_deriv ?_
      rw [show (-1 / 3 : ℝ) - 1 = -4 / 3 by ring]
      ring
    have hd_pow_pos : HasDerivAt (fun t : ℝ ↦ σ t ^ (2 / 3 : ℝ))
        ((2 / 3 : ℝ) * σ 0 ^ (-1 / 3 : ℝ) * (2 * A)) 0 := by
      refine ((hσ_der 0).rpow_const (Or.inl (hσ_pos 0).ne')).congr_deriv ?_
      rw [show (2 / 3 : ℝ) - 1 = -1 / 3 by ring]
      ring
    have hd_linA : HasDerivAt (fun t : ℝ ↦ A + t * Vh) Vh 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).mul_const Vh).const_add A).congr_deriv ?_
      ring
    have hd_lin2 : HasDerivAt (fun t : ℝ ↦ x2 + t * v2) v2 0 := by
      refine (((hasDerivAt_id (0 : ℝ)).mul_const v2).const_add x2).congr_deriv ?_
      ring
    have hγ2_explicit : HasDerivAt
        (fun t ↦ (4 / 3 : ℝ) * σ t ^ (-1 / 3 : ℝ) * (A + t * Vh) * (1 + (x2 + t * v2) ^ 2) +
          2 * σ t ^ (2 / 3 : ℝ) * (x2 + t * v2) * v2)
        ((-8 / 9 : ℝ) * σ 0 ^ (-4 / 3 : ℝ) * A ^ 2 * (1 + x2 ^ 2) +
          (4 / 3 : ℝ) * σ 0 ^ (-1 / 3 : ℝ) * Vh * (1 + x2 ^ 2) +
          (16 / 3 : ℝ) * σ 0 ^ (-1 / 3 : ℝ) * A * x2 * v2 +
          2 * σ 0 ^ (2 / 3 : ℝ) * v2 ^ 2) 0 := by
      have ht1 := (((hd_pow_neg.const_mul (4 / 3 : ℝ)).mul hd_linA).mul (hw_der 0))
      have ht2 := (((hd_pow_pos.const_mul 2).mul hd_lin2).mul_const v2)
      refine (ht1.add ht2).congr_deriv ?_
      simp only [Pi.mul_apply, zero_mul, add_zero]
      ring
    rw [h1_eq] at hγ2_abstract
    rw [hγ2_abstract.unique hγ2_explicit]
    have hpow1 : σ 0 ^ (-1 / 3 : ℝ) = σ 0 ^ (-4 / 3 : ℝ) * σ 0 := by
      rw [← Real.rpow_add_one (hσ_pos 0).ne']; congr 1; norm_num
    have hpow2 : σ 0 ^ (2 / 3 : ℝ) = σ 0 ^ (-4 / 3 : ℝ) * σ 0 ^ 2 := by
      rw [← Real.rpow_natCast (σ 0) 2, ← Real.rpow_add (hσ_pos 0)]; congr 1; norm_num
    rw [hpow1, hpow2]
    set B : ℝ := x0 * v1 - x1 * v0
    have hlagrange : σ 0 * Vh = A ^ 2 + B ^ 2 + ε ^ 2 * Vh := by
      dsimp only [σ, A, B, Vh]; ring
    have hx2_sq : 1 - 7 * x2 ^ 2 > 0 := by
      have hx2 : |x2| < 1 / 3 := hx
      have hsq : x2 ^ 2 < 1 / 9 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg x2]
      linarith
    have hw0_pos : 0 < 1 + x2 ^ 2 := by positivity
    have hsos : (-8 / 9 : ℝ) * σ 0 ^ (-4 / 3 : ℝ) * A ^ 2 * (1 + x2 ^ 2) +
        (4 / 3 : ℝ) * (σ 0 ^ (-4 / 3 : ℝ) * σ 0) * Vh * (1 + x2 ^ 2) +
        (16 / 3 : ℝ) * (σ 0 ^ (-4 / 3 : ℝ) * σ 0) * A * x2 * v2 +
        2 * (σ 0 ^ (-4 / 3 : ℝ) * σ 0 ^ 2) * v2 ^ 2 =
        σ 0 ^ (-4 / 3 : ℝ) / (9 * (1 + x2 ^ 2)) *
          (12 * (1 + x2 ^ 2) ^ 2 * (B ^ 2 + ε ^ 2 * Vh) +
            4 * ((1 + x2 ^ 2) * A + 6 * σ 0 * x2 * v2) ^ 2 +
            18 * (1 - 7 * x2 ^ 2) * σ 0 ^ 2 * v2 ^ 2) := by
      field_simp [hw0_pos.ne']
      linear_combination 12 * σ 0 ^ (-4 / 3 : ℝ) * (1 + x2 ^ 2) ^ 2 * hlagrange
    rw [hsos]
    positivity
  refine ⟨hΩ₃_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hexp_eq : (1 : ℝ) - 1 / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
  have hlim : ∀ z : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun k : ℕ ↦
        ((z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) ^ (2 / 3 : ℝ) *
          (1 + z.ofLp 2 ^ 2))) atTop (𝓝 (pogorelovProfile 2 z)) := fun z ↦ by
    have hinv : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      rw [← zero_pow two_ne_zero]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.pow 2
    have hbase : Tendsto
        (fun k : ℕ ↦ z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
        atTop (𝓝 (pogorelovHorizSq z)) := by
      have hz_sq : pogorelovHorizSq z = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
        simp [pogorelovHorizSq, Fin.sum_univ_two]
      rw [hz_sq]
      conv_rhs => rw [← add_zero (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2)]
      exact tendsto_const_nhds.add hinv
    have hrpow := hbase.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 2 / 3))
    have hprof : pogorelovProfile 2 z = pogorelovHorizSq z ^ (2 / 3 : ℝ) * (1 + z.ofLp 2 ^ 2) := by
      rw [pogorelovProfile, hexp_eq]
      rfl
    rw [hprof]
    exact hrpow.mul_const (1 + z.ofLp 2 ^ 2)
  exact le_of_tendsto_of_tendsto (hlim (a • x + b • y))
    (((hlim x).const_mul a).add ((hlim y).const_mul b))
    (Eventually.of_forall fun k ↦ by
      simpa [smul_eq_mul] using
        (hconv_eps (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat).2 hx hy ha hb hab)

private lemma det_hessian_pogorelovThree {x : EuclideanSpace ℝ (Fin 3)}
    (hr : 0 < pogorelovHorizSq x) :
    (fderiv ℝ (∇ (pogorelovProfile 2)) x).det =
      (32 / 27 : ℝ) * (1 + x.ofLp 2 ^ 2) * (1 - 7 * x.ofLp 2 ^ 2) := by
  have hexp_eq : (1 : ℝ) - 1 / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
  have hS_eq : ∀ y : EuclideanSpace ℝ (Fin 3),
      pogorelovHorizSq y = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := fun y ↦ by
    simp [pogorelovHorizSq, Fin.sum_univ_two]
  set S : EuclideanSpace ℝ (Fin 3) → ℝ := pogorelovHorizSq
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | 0 < S y} := by
    have hc : Continuous S := by
      rw [show S = fun y ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 from funext hS_eq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.pow 2))
    exact isOpen_lt continuous_const hc
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦
    ((4 / 3 : ℝ) * S y ^ (-1 / 3 : ℝ) * (1 + y.ofLp 2 ^ 2) * y.ofLp 0) •
        EuclideanSpace.single (0 : Fin 3) 1 +
      ((4 / 3 : ℝ) * S y ^ (-1 / 3 : ℝ) * (1 + y.ofLp 2 ^ 2) * y.ofLp 1) •
        EuclideanSpace.single (1 : Fin 3) 1 +
      (2 * S y ^ (2 / 3 : ℝ) * y.ofLp 2) • EuclideanSpace.single (2 : Fin 3) 1
  have hproj : ∀ (k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      (EuclideanSpace.proj (𝕜 := ℝ) k) v = v.ofLp k := fun _ _ ↦ rfl
  have hsingle : ∀ (j i : Fin 3),
      (EuclideanSpace.single j (1 : ℝ)).ofLp i = if i = j then 1 else 0 :=
    fun j i ↦ by simp
  have hgrad_eq : ∇ (pogorelovProfile 2) =ᶠ[𝓝 x] G := by
    filter_upwards [hopen.mem_nhds hr] with y _
    have hd_hor := hasFDerivAt_pogorelovHorizPow (by norm_num : 2 ≤ 2) y
    dsimp only at hd_hor
    rw [hexp_eq, show (2 / 3 : ℝ) - 1 = -1 / 3 by ring] at hd_hor
    have hd_vert : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 + z.ofLp 2 ^ 2)
        ((2 * y.ofLp 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) y := by
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := y)).pow 2
      refine (h2.const_add (1 : ℝ)).congr_fderiv ?_
      ext v; simp [smul_apply]
    have hprof_eq : pogorelovProfile 2 =
        ((fun z : EuclideanSpace ℝ (Fin 3) ↦ pogorelovHorizSq z ^ (2 / 3 : ℝ)) *
          fun z : EuclideanSpace ℝ (Fin 3) ↦ 1 + z.ofLp 2 ^ 2) := by
      ext z
      rw [pogorelovProfile, hexp_eq]
      rfl
    have hd_prod := hd_hor.mul hd_vert
    rw [← hprof_eq] at hd_prod
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hd_prod.fderiv]
    simp only [G, Fin.sum_univ_two, Fin.isValue, Fin.castSucc_zero, Fin.castSucc_one,
      add_apply, smul_apply, hproj, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul, smul_eq_mul]
    ring
  rw [hgrad_eq.fderiv_eq]
  have hd_S : HasFDerivAt S ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
      (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
    have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := x)).pow 2
    have heq : S = fun y ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := funext hS_eq
    rw [heq]
    refine (h0.add h1).congr_fderiv ?_
    ext v; simp [smul_apply]
  have hd_Sm13 : HasFDerivAt (fun y ↦ S y ^ (-1 / 3 : ℝ))
      (((-2 / 3 : ℝ) * S x ^ (-4 / 3 : ℝ)) •
        (x.ofLp 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          x.ofLp 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
    refine ((Real.hasDerivAt_rpow_const (p := (-1 / 3 : ℝ))
      (Or.inl hr.ne')).comp_hasFDerivAt x hd_S).congr_fderiv ?_
    ext v
    rw [show (-1 / 3 : ℝ) - 1 = -4 / 3 by ring]
    simp only [add_apply, smul_apply, hproj, smul_eq_mul]
    ring
  have hd_Sp23 : HasFDerivAt (fun y ↦ S y ^ (2 / 3 : ℝ))
      (((4 / 3 : ℝ) * S x ^ (-1 / 3 : ℝ)) •
        (x.ofLp 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) +
          x.ofLp 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) x := by
    refine ((Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ))
      (Or.inl hr.ne')).comp_hasFDerivAt x hd_S).congr_fderiv ?_
    ext v
    rw [show (2 / 3 : ℝ) - 1 = -1 / 3 by ring]
    simp only [add_apply, smul_apply, hproj, smul_eq_mul]
    ring
  have hd_w : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 + y.ofLp 2 ^ 2)
      ((2 * x.ofLp 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).pow 2
    refine (h2.const_add (1 : ℝ)).congr_fderiv ?_
    ext v; simp [smul_apply]
  set p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  set p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  set p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hd_c0 := (((hd_Sm13.const_mul (4 / 3 : ℝ)).mul hd_w).mul p0.hasFDerivAt).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hd_c1 := (((hd_Sm13.const_mul (4 / 3 : ℝ)).mul hd_w).mul p1.hasFDerivAt).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have hd_c2 := (((hd_Sp23.const_mul 2)).mul p2.hasFDerivAt).smul_const
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hd_G : HasFDerivAt G _ x := (hd_c0.add hd_c1).add hd_c2
  rw [hd_G.fderiv]
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  have hb_apply : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (i j : Fin 3),
      LinearMap.toMatrix b b L.toLinearMap i j = (L (EuclideanSpace.single j 1)).ofLp i := by
    intro L i j
    have hb_repr : ∀ v : EuclideanSpace ℝ (Fin 3), b.repr v i = v.ofLp i := fun _ ↦ rfl
    have hb_vec : b j = EuclideanSpace.single j 1 := by
      simp [b, EuclideanSpace.basisFun_apply]
    rw [LinearMap.toMatrix_apply, hb_vec, hb_repr]
    rfl
  rw [Matrix.det_fin_three]
  simp only [hb_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    Pi.mul_apply, p0, p1, p2, hproj, PiLp.add_apply, PiLp.smul_apply,
    hsingle, smul_eq_mul, Fin.isValue, ite_true,
    show (0 : Fin 3) = 1 ↔ False by decide, show (0 : Fin 3) = 2 ↔ False by decide,
    show (1 : Fin 3) = 0 ↔ False by decide, show (1 : Fin 3) = 2 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, show (2 : Fin 3) = 1 ↔ False by decide,
    ite_false, mul_one, mul_zero, add_zero, zero_add]
  set s := S x
  have hs_def : s = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := hS_eq x
  have hp_a : s ^ (-1 / 3 : ℝ) = s ^ (-4 / 3 : ℝ) * s := by
    rw [← Real.rpow_add_one hr.ne']; congr 1; norm_num
  have hp_b : s ^ (2 / 3 : ℝ) = s ^ (-4 / 3 : ℝ) * s ^ 2 := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hr]; congr 1; norm_num
  rw [hp_a, hp_b]
  set q := s ^ (-4 / 3 : ℝ)
  have hq3 : q ^ 3 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ^ 4 = 1 := by
    rw [← hs_def]
    dsimp only [q]
    rw [← Real.rpow_natCast (s ^ (-4 / 3 : ℝ)) 3, ← Real.rpow_mul hr.le,
      ← Real.rpow_natCast s 4, ← Real.rpow_add hr]
    norm_num
  rw [hs_def]
  linear_combination (32 / 27 : ℝ) * (1 + x.ofLp 2 ^ 2) * (1 - 7 * x.ofLp 2 ^ 2) * hq3

/-- **Pogorelov Singular Monge–Ampère Profile Properties**: for `n = m + 1 ≥ 3` (`m ≥ 2`) and
`r₀ > 0`,
1. `pogorelovProfile m` belongs to `C¹(ℝ^{m+1})`, vanishes on the vertical axis `{x' = 0}`, fails
   strict convexity on `B_{r₀}(0)`, and fails `C^{1,1}` (`∇ u` is not Lipschitz on `B_{r₀}(0)`);
2. its singular radial Hessian scale `r^{-2/(m+1)}` is `L^q`-integrable against the polar Jacobian
   `r^{m-1} dr` on `(0, r₀)` if and only if `q < m(m + 1) / 2 = n(n - 1) / 2`;
3. in dimension `n = 3` (`m = 2`), `pogorelovProfile 2` is convex on `{|x₃| < 1/3}` and satisfies
   `2/3 ≤ det D²u(x) = (32/27)(1 + x₃²)(1 - 7 x₃²) ≤ 34/27` at all off-axis points with
   `|x₃| ≤ 1/4`. -/
theorem pogorelovProfile_properties {m : ℕ} (hm : 2 ≤ m) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ 1 (pogorelovProfile m) ∧
      (∀ t : ℝ, pogorelovProfile m (t • EuclideanSpace.single (Fin.last m) 1) = 0) ∧
      ¬StrictConvexOn ℝ (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀) (pogorelovProfile m) ∧
      (¬∃ K : ℝ≥0, LipschitzOnWith K (∇ (pogorelovProfile m))
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀)) ∧
      (∀ q : ℝ, IntegrableOn
          (fun r : ℝ ↦ r ^ (m - 1) * (r ^ (-2 / ((m : ℝ) + 1))) ^ q)
          (Ioo 0 r₀) volume ↔
        q < ((m : ℝ) + 1) * (m : ℝ) / 2) ∧
      ConvexOn ℝ {x : EuclideanSpace ℝ (Fin 3) | |x.ofLp 2| < 1 / 3} (pogorelovProfile 2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), 0 < pogorelovHorizSq x → |x.ofLp 2| ≤ 1 / 4 →
        (fderiv ℝ (∇ (pogorelovProfile 2)) x).det =
            (32 / 27 : ℝ) * (1 + x.ofLp 2 ^ 2) * (1 - 7 * x.ofLp 2 ^ 2) ∧
          (2 / 3 : ℝ) ≤ (fderiv ℝ (∇ (pogorelovProfile 2)) x).det ∧
          (fderiv ℝ (∇ (pogorelovProfile 2)) x).det ≤ 34 / 27) := by
  have hm1 : 1 ≤ m := by omega
  set p : ℝ := 1 - 1 / ((m : ℝ) + 1)
  have hp_gt_half : (1 / 2 : ℝ) < p := pogorelovExp_gt_half hm
  have hp_pos : 0 < p := lt_trans (by norm_num) hp_gt_half
  have haxis0 : ∀ t : ℝ, pogorelovProfile m (t • EuclideanSpace.single (Fin.last m) 1) = 0 := by
    intro t
    have hsq0 : pogorelovHorizSq (t • EuclideanSpace.single (Fin.last m) (1 : ℝ)) = 0 := by
      dsimp only [pogorelovHorizSq]
      exact Finset.sum_eq_zero fun i _ ↦ by simp
    rw [pogorelovProfile, hsq0, Real.zero_rpow hp_pos.ne', zero_mul]
  refine ⟨contDiff_one_pogorelovProfile hm, haxis0, ?_, ?_, ?_, convexOn_pogorelovThree, ?_⟩
  · intro hstrict
    set e_last : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
    have he_norm : ‖e_last‖ = 1 := by simp [e_last]
    set x₁ := (r₀ / 2) • e_last
    have hx₁_ball : x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hr₀).le, he_norm, mul_one]
      linarith
    have h0_ball : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ ball 0 r₀ := mem_ball_self hr₀
    have hx₁_ne : x₁ ≠ 0 := by
      intro h0
      have hn : ‖x₁‖ = 0 := by simp [h0]
      rw [norm_smul, Real.norm_of_nonneg (half_pos hr₀).le, he_norm, mul_one] at hn
      linarith [half_pos hr₀]
    have hmid := hstrict.2 hx₁_ball h0_ball hx₁_ne
      (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin (m + 1))) =
        (r₀ / 4) • e_last := by
      dsimp only [x₁]
      rw [smul_zero, add_zero, smul_smul]
      congr 1; ring
    rw [hmid_eq, haxis0 (r₀ / 4), haxis0 (r₀ / 2), pogorelovProfile_zero hm1] at hmid
    simp at hmid
  · rintro ⟨K, hlip⟩
    have i0 : Fin m := ⟨0, by omega⟩
    set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.castSucc i0) 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hgrad0 : ∇ (pogorelovProfile m) 0 = 0 := by
      have hd_h0 := hasFDerivAt_pogorelovHorizPow hm 0
      dsimp only at hd_h0
      have hd_v0 : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ 1 + z.ofLp (Fin.last m) ^ 2)
          ((2 * (0 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)) 0 := by
        have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).hasFDerivAt (x := 0)).pow 2
        refine ((hasFDerivAt_const (1 : ℝ) 0).add h2).congr_fderiv ?_
        ext v; simp
      have hd_u0 : HasFDerivAt (pogorelovProfile m)
          (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) 0 := by
        change HasFDerivAt ((fun y ↦ pogorelovHorizSq y ^ (1 - 1 / ((m : ℝ) + 1))) *
          fun z ↦ 1 + z.ofLp (Fin.last m) ^ 2) 0 0
        refine (hd_h0.mul hd_v0).congr_fderiv ?_
        ext v; simp
      apply ext_inner_right ℝ; intro v
      rw [inner_gradient_left, hd_u0.fderiv]; simp
    set α : ℝ := 2 / ((m : ℝ) + 1)
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    set M : ℝ := ((K : ℝ) + 1) / (2 * p)
    set t : ℝ := min (r₀ / 2) ((M + 1) ^ (-1 / α))
    have ht_pos : 0 < t := lt_min (half_pos hr₀) (Real.rpow_pos_of_pos (by positivity) _)
    have ht_lt : t < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
    have ht_le_pow : t ≤ (M + 1) ^ (-1 / α) := min_le_right _ _
    have hxt_ball : t • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
      exact ht_lt
    have hed := hlip hxt_ball (mem_ball_self hr₀)
    rw [edist_dist, edist_dist, hgrad0, dist_zero_right, dist_zero_right,
      norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg] at hed
    have hnorm_le : ‖∇ (pogorelovProfile m) (t • e₀)‖ ≤ (K : ℝ) * t :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg ht_pos.le)).mp hed
    have hsq_te : pogorelovHorizSq (t • e₀) = t ^ 2 := by
      dsimp only [pogorelovHorizSq, e₀]
      rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have hd_ht := hasFDerivAt_pogorelovHorizPow hm (t • e₀)
    dsimp only at hd_ht
    have hd_vt : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ 1 + z.ofLp (Fin.last m) ^ 2)
        (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (t • e₀) := by
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).hasFDerivAt (x := t • e₀)).pow 2
      refine (h2.const_add (1 : ℝ)).congr_fderiv ?_
      ext v; simp [e₀]
    have hlast_val : 1 + (t • e₀).ofLp (Fin.last m) ^ 2 = 1 := by simp [e₀]
    have hd_ut := hd_ht.mul hd_vt
    have hproj_m : ∀ (k : Fin (m + 1)) (v : EuclideanSpace ℝ (Fin (m + 1))),
        (EuclideanSpace.proj (𝕜 := ℝ) k) v = v.ofLp k := fun _ _ ↦ rfl
    have hinner_ge : 2 * p * t ^ (1 - α) ≤ ‖∇ (pogorelovProfile m) (t • e₀)‖ := by
      have heq_in : ⟪∇ (pogorelovProfile m) (t • e₀), e₀⟫_ℝ = 2 * p * t ^ (1 - α) := by
        rw [inner_gradient_left]
        change (fderiv ℝ ((fun y ↦ pogorelovHorizSq y ^ (1 - 1 / ((m : ℝ) + 1))) *
          fun z ↦ 1 + z.ofLp (Fin.last m) ^ 2) (t • e₀)) e₀ = _
        rw [hd_ut.fderiv]
        simp only [smul_zero, zero_add, hlast_val, one_smul, smul_apply, sum_apply,
          hproj_m, smul_eq_mul, hsq_te]
        rw [Finset.sum_eq_single i0]
        · have he0_i0 : e₀.ofLp (Fin.castSucc i0) = 1 := by simp [e₀]
          have hte_i0 : (t • e₀).ofLp (Fin.castSucc i0) = t := by simp [e₀]
          rw [he0_i0, hte_i0, mul_one, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le,
            mul_assoc, ← Real.rpow_add_one ht_pos.ne']
          congr 2; push_cast; dsimp only [p, α]; ring
        · intro j _ hj; simp [e₀, hj]
        · intro hi; exact absurd (Finset.mem_univ i0) hi
      calc
        2 * p * t ^ (1 - α) = ⟪∇ (pogorelovProfile m) (t • e₀), e₀⟫_ℝ := heq_in.symm
        _ ≤ |⟪∇ (pogorelovProfile m) (t • e₀), e₀⟫_ℝ| := le_abs_self _
        _ ≤ ‖∇ (pogorelovProfile m) (t • e₀)‖ * ‖e₀‖ := abs_real_inner_le_norm _ _
        _ = ‖∇ (pogorelovProfile m) (t • e₀)‖ := by rw [he₀_norm, mul_one]
    have ht_neg_α : M + 1 ≤ t ^ (-α) := by
      have hp1 := Real.rpow_le_rpow_of_nonpos ht_pos ht_le_pow (neg_nonpos.mpr hα_pos.le)
      rw [← Real.rpow_mul (by positivity : 0 ≤ M + 1),
        show (-1 / α) * (-α) = 1 by field_simp [hα_pos.ne'], Real.rpow_one] at hp1
      exact hp1
    have hprod_t : t ^ (1 - α) = t * t ^ (-α) := by
      rw [show (1 : ℝ) - α = 1 + (-α) by ring, Real.rpow_add ht_pos, Real.rpow_one]
    have hupper : 2 * p * (t * (M + 1)) ≤ (K : ℝ) * t := by
      have h1 : t * (M + 1) ≤ t * t ^ (-α) := mul_le_mul_of_nonneg_left ht_neg_α ht_pos.le
      have h2 : 2 * p * (t * (M + 1)) ≤ 2 * p * t ^ (1 - α) := by
        rw [hprod_t]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      exact h2.trans (hinner_ge.trans hnorm_le)
    have hcancel_t : 2 * p * (M + 1) ≤ (K : ℝ) := by nlinarith [ht_pos]
    have h2p_M : 2 * p * M = (K : ℝ) + 1 := by dsimp only [M]; field_simp [hp_pos.ne']
    nlinarith [hp_pos]
  · intro q
    have heq_on : EqOn (fun r : ℝ ↦ r ^ (m - 1) * (r ^ (-2 / ((m : ℝ) + 1))) ^ q)
        (fun r : ℝ ↦ r ^ (((m : ℝ) - 1) - 2 * q / ((m : ℝ) + 1))) (Ioo 0 r₀) := by
      intro r hr
      dsimp only
      have hr0 : 0 < r := hr.1
      have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm1, Nat.cast_one]
      rw [← Real.rpow_natCast r (m - 1), hm_sub, ← Real.rpow_mul hr0.le,
        ← Real.rpow_add hr0]
      congr 1; ring
    rw [integrableOn_congr_fun heq_on measurableSet_Ioo,
      intervalIntegral.integrableOn_Ioo_rpow_iff hr₀]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    constructor
    · intro hlt
      rw [lt_div_iff₀ zero_lt_two]
      have hmul := mul_lt_mul_of_pos_right hlt hm1_pos
      have hsimp : (((m : ℝ) - 1) - 2 * q / ((m : ℝ) + 1)) * ((m : ℝ) + 1) =
          ((m : ℝ) - 1) * ((m : ℝ) + 1) - 2 * q := by
        field_simp [hm1_pos.ne']
      linarith
    · intro hq
      rw [lt_div_iff₀ zero_lt_two] at hq
      have hsub_gt : -((m : ℝ) + 1) < ((m : ℝ) - 1) * ((m : ℝ) + 1) - 2 * q := by nlinarith
      have hdiv := (div_lt_div_iff_of_pos_right hm1_pos).mpr hsub_gt
      have hl : -((m : ℝ) + 1) / ((m : ℝ) + 1) = -1 := by field_simp [hm1_pos.ne']
      have hr_eq : (((m : ℝ) - 1) * ((m : ℝ) + 1) - 2 * q) / ((m : ℝ) + 1) =
          ((m : ℝ) - 1) - 2 * q / ((m : ℝ) + 1) := by field_simp [hm1_pos.ne']
      linarith
  · intro x hpos hx2
    have hdet := det_hessian_pogorelovThree hpos
    have hx2_sq_le : x.ofLp 2 ^ 2 ≤ 1 / 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (x.ofLp 2)]
    refine ⟨hdet, ?_, ?_⟩
    · rw [hdet]; nlinarith
    · rw [hdet]; nlinarith

end PogorelovProfile

end PaperLib.Analysis.PDE
