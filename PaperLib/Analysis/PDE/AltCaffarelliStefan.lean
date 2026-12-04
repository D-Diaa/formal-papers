/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Analysis.BoundedVariation.BVCaccioppoliPerimeter
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Geometry.Euclidean.Volume.Measure

import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Alt–Caffarelli One-Phase Free Boundary, Two-Phase Stefan Enthalpy, and Muskat Contour Operator

This module develops textbook infrastructure for one-phase Bernoulli variational free-boundary
problems, the two-phase Stefan enthalpy formulation, and the planar Muskat contour kernel:

1. **Alt–Caffarelli one-phase Bernoulli functional (`altCaffarelliFunctional`)**: Sobolev
   variational energy `∫_Ω (‖∇u(x)‖² + Q² 1_{u > 0}(x)) dμ(x)` on `TauCeti.W1p μ Ω 2`,
   continuous `W^{1,2}_{loc}(Ω)` local minimizers (`IsAltCaffarelliMinimizer`,
   `AltCaffarelliMinimizer`) tested against nonnegative competitors `v ∈ W^{1,2}(B_r)` with
   `v - u ∈ W^{1,2}_0(B_r)`, pointwise and Sobolev `[0, M]` clamping reduction
   (`clampZeroTop`, `clampZeroTopW12`), harmonic-replacement Dirichlet defect bound
   `∫_{B_r} ‖∇u - ∇h‖² ≤ Q² |B_r|`, and the non-degenerate half-space Bernoulli minimizer
   `u(x) = Q max(⟪x, e⟫, 0)` with free-boundary slope `Q` and optimal linear growth
   `u(x) ≤ Q infDist x {u = 0}`.
2. **Two-phase Stefan maximal monotone enthalpy graph (`stefanEnthalpyGraph`)**: continuous
   piecewise-linear temperature recovery (`stefanTemperatureOfEnthalpy`), strict accretivity and
   coercivity `(e₁ - e₂)(θ₁ - θ₂) ≥ min(c₁, c₂)(θ₁ - θ₂)²`, dissipative enthalpy weak solutions
   (`StefanEnthalpySolution`), `L¹`-contraction and uniqueness of enthalpy and temperature, plus
   the planar Muskat contour difference kernel (`muskatContourKernel`) and its Córdoba–Gancedo
   positivity at global maxima.
3. **Alt–Caffarelli free-boundary regularity (`alt_caffarelli_lipschitz_and_perimeter`,
   `alt_caffarelli_flat_free_boundary`)**: local Lipschitz regularity and locally finite Caccioppoli
   perimeter of `{u > 0}` with `ℋ^{n-1}`-null singular free boundary (Theorems 3.2 and 4.5),
   `C^{1,α}` graphicality and Bernoulli gradient limit `‖∇ u‖ → Q` along De Giorgi's reduced
   boundary (Theorem 8.1), reduced-boundary finiteness corollaries, and unconditional
   non-degenerate half-space witnesses.
4. **Neumann self-similar planar Stefan melting front (`neumann_stefan_similarity`)**:
   unique root `λ > 0` of `λ exp(λ²) erf(λ) = θ₀ / (L √π)`, exact heat equation `∂_t θ = ∂_x² θ`
   in `{0 < x < 2 λ √t}`, and the Rankine–Hugoniot speed law `ṡ(t) = -L⁻¹ ∂_x⁻ θ(s(t), t)`.

## Main definitions

- `PaperLib.Analysis.PDE.AltCaffarelliStefan.altCaffarelliFunctional`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.clampZeroTop`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.clampZeroTopW12`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.IsAltCaffarelliMinimizer`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.AltCaffarelliMinimizer`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.halfSpaceBernoulliProfile`:
  Alt–Caffarelli one-phase functional, clamping operators, local minimizers, and half-space
  profile.
- `PaperLib.Analysis.PDE.AltCaffarelliStefan.stefanEnthalpyGraph`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.stefanTemperatureOfEnthalpy`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.StefanEnthalpySolution`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.muskatContourKernel`:
  two-phase Stefan enthalpy graph, weak solutions, and Muskat contour kernel.
- `PaperLib.Analysis.PDE.AltCaffarelliStefan.neumannStefanRootFn`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.neumannStefanFront`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.neumannStefanTemp`:
  Neumann self-similar planar Stefan melting front and temperature profile.

## Main results

- `PaperLib.Analysis.PDE.AltCaffarelliStefan.altCaffarelliFunctional_clampZeroTop_le`,
  `IsAltCaffarelliMinimizer.harmonic_replacement_defect_le`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.isAltCaffarelliMinimizer_halfSpaceBernoulliProfile`:
  clamping energy reduction, harmonic-replacement defect bound, and half-space minimality.
- `PaperLib.Analysis.PDE.AltCaffarelliStefan.stefanEnthalpyGraph_coercive`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.StefanEnthalpySolution.temp_l2_stability`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.StefanEnthalpySolution.uniqueness`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.muskatContourKernel_nonneg_of_forall_le`:
  enthalpy coercivity, Visintin–Oleinik `L²` stability and uniqueness, and Muskat positivity.
- `PaperLib.Analysis.PDE.AltCaffarelliStefan.alt_caffarelli_lipschitz_and_perimeter`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.alt_caffarelli_flat_free_boundary`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.alt_caffarelli_free_boundary_hausdorff_finite`,
  `PaperLib.Analysis.PDE.AltCaffarelliStefan.neumann_stefan_similarity`:
  Alt–Caffarelli free-boundary regularity and Neumann self-similar Stefan melting front.

## References

* H. W. Alt and L. A. Caffarelli, *Existence and regularity for a minimum problem with free
  boundary*, J. Reine Angew. Math. **325** (1981), 105–144.
* A. Visintin, *Models of Phase Transitions*, Birkhäuser, 1996, Chapters I and III.
* D. Córdoba and F. Gancedo, *Contour dynamics of incompressible 3-D fluids in a porous medium
  with different densities*, Comm. Math. Phys. **273** (2007), 445–471.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace PaperLib.Analysis.PDE.AltCaffarelliStefan

/-! ### 1. Alt–Caffarelli One-Phase Functional and Local Minimizers -/

section AltCaffarelliFunctional

/-- Alt–Caffarelli one-phase Bernoulli energy
`J_Q(u; Ω) = ∫_Ω (‖∇u(x)‖² + Q² 1_{u > 0}(x)) dμ(x)` for a Sobolev function
`u ∈ TauCeti.W1p μ Ω 2` on an open domain `Ω : Opens E`. -/
def altCaffarelliFunctional {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : ℝ) (Ω : Opens E) (u : TauCeti.W1p μ Ω 2) : ℝ :=
  ∫ x in (Ω : Set E),
    (‖TauCeti.W1p.gradient u x‖ ^ 2 +
      Q ^ 2 * {y : E | 0 < TauCeti.W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) ∂μ

/-- Definitional unfolding of `altCaffarelliFunctional`. -/
theorem altCaffarelliFunctional_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : ℝ) (Ω : Opens E) (u : TauCeti.W1p μ Ω 2) :
    altCaffarelliFunctional μ Q Ω u =
      ∫ x in (Ω : Set E),
        (‖TauCeti.W1p.gradient u x‖ ^ 2 +
          Q ^ 2 * {y : E | 0 < TauCeti.W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) ∂μ := by
  rfl

/-- The Alt–Caffarelli energy of the zero Sobolev function vanishes identically. -/
@[simp, grind =]
theorem altCaffarelliFunctional_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : ℝ) (Ω : Opens E) :
    altCaffarelliFunctional μ Q Ω 0 = 0 := by
  rw [altCaffarelliFunctional_def]; refine integral_eq_zero_of_ae ?_
  have hg : (TauCeti.W1p.gradient (0 : TauCeti.W1p μ Ω 2) : E → E) =ᵐ[μ.restrict (Ω : Set E)]
      0 := by rw [TauCeti.W1p.gradient_zero]; exact Lp.coeFn_zero E 2 (μ.restrict (Ω : Set E))
  have hv : (TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) : E → ℝ) =ᵐ[μ.restrict (Ω : Set E)] 0 := by
    rw [TauCeti.W1p.value_zero]; exact Lp.coeFn_zero ℝ 2 (μ.restrict (Ω : Set E))
  filter_upwards [hg, hv] with x hgx hvx
  have hnot : x ∉ {y : E | 0 < (TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) : E → ℝ) y} := by
    change ¬(0 < (TauCeti.W1p.value (0 : TauCeti.W1p μ Ω 2) : E → ℝ) x); rw [hvx]; simp
  rw [Set.indicator_of_notMem hnot, hgx]; simp

/-- The Alt–Caffarelli energy over the empty open set vanishes. -/
@[simp] theorem altCaffarelliFunctional_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (Q : ℝ) (u : TauCeti.W1p μ (⊥ : Opens E) 2) :
    altCaffarelliFunctional μ Q ⊥ u = 0 := by simp [altCaffarelliFunctional_def]

/-- Pointwise and integral nonnegativity of `altCaffarelliFunctional`. -/
theorem altCaffarelliFunctional_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : ℝ) (Ω : Opens E) (u : TauCeti.W1p μ Ω 2) :
    0 ≤ altCaffarelliFunctional μ Q Ω u := by
  refine integral_nonneg fun x ↦ add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg Q) ?_)
  by_cases hx : 0 < TauCeti.W1p.value u x <;> simp [hx]

/-- Clamping operator `clampZeroTop M u x = min (max (u x) 0) M` projecting a scalar potential onto
`[0, M]`. -/
@[expose] def clampZeroTop {α : Type*} (M : ℝ) (u : α → ℝ) (x : α) : ℝ := min (max (u x) 0) M

/-- At `M = 0`, `clampZeroTop 0 u` vanishes identically. -/
@[simp] theorem clampZeroTop_zero {α : Type*} (u : α → ℝ) : clampZeroTop 0 u = 0 := by
  ext x; exact le_antisymm (min_le_right _ 0) (le_min (le_max_right _ 0) le_rfl)

/-- Pointwise bounds `0 ≤ clampZeroTop M u x ≤ M` for `0 ≤ M`. -/
theorem clampZeroTop_mem_Icc {α : Type*} {M : ℝ} (hM : 0 ≤ M) (u : α → ℝ) (x : α) :
    clampZeroTop M u x ∈ Icc 0 M := ⟨le_min (le_max_right _ 0) hM, min_le_right _ M⟩

/-- Pointwise Fréchet-derivative contraction `‖fderiv ℝ (clampZeroTop M u) x‖ ≤ ‖fderiv ℝ u x‖` at
every continuity point of `u`. -/
theorem norm_fderiv_clampZeroTop_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} (hM : 0 ≤ M) {u : E → ℝ} {x : E} (hcont : ContinuousAt u x) :
    ‖fderiv ℝ (clampZeroTop M u) x‖ ≤ ‖fderiv ℝ u x‖ := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · simp [clampZeroTop_zero]
  · rcases lt_trichotomy (u x) 0 with hneg | hz | hpos
    · have hev : clampZeroTop M u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with y (hy : u y < 0)
        simp [clampZeroTop, max_eq_right hy.le, min_eq_left hM_pos.le]
      rw [hev.fderiv_eq]; simp
    · have hmin : IsLocalMin (clampZeroTop M u) x := Eventually.of_forall fun y ↦ by
        rw [show clampZeroTop M u x = 0 by simp [clampZeroTop, hz, min_eq_left hM_pos.le]]
        exact (clampZeroTop_mem_Icc hM_pos.le u y).1
      rw [hmin.fderiv_eq_zero, norm_zero]; exact norm_nonneg _
    · rcases lt_trichotomy (u x) M with hltM | hM_eq | hgtM
      · have hev : clampZeroTop M u =ᶠ[𝓝 x] u := by
          filter_upwards [hcont.eventually (lt_mem_nhds hpos),
            hcont.eventually (gt_mem_nhds hltM)] with y (hy0 : 0 < u y) (hyM : u y < M)
          simp [clampZeroTop, max_eq_left hy0.le, min_eq_left hyM.le]
        rw [hev.fderiv_eq]
      · have hmax : IsLocalMax (clampZeroTop M u) x := Eventually.of_forall fun y ↦ by
          rw [show clampZeroTop M u x = M by simp [clampZeroTop, hM_eq, max_eq_left hM_pos.le]]
          exact (clampZeroTop_mem_Icc hM_pos.le u y).2
        rw [hmax.fderiv_eq_zero, norm_zero]; exact norm_nonneg _
      · have hev : clampZeroTop M u =ᶠ[𝓝 x] fun _ ↦ M := by
          filter_upwards [hcont.eventually (lt_mem_nhds hgtM)] with y (hy : M < u y)
          simp [clampZeroTop, max_eq_left (le_trans hM_pos.le hy.le), min_eq_right hy.le]
        rw [hev.fderiv_eq]; simp

/-- Sobolev `[0, M]` clamping operator `min (max u 0) M` on `TauCeti.W1p μ Ω 2` over a
finite-measure open domain `Ω`. -/
def clampZeroTopW12 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (M : ℝ)
    (u : TauCeti.W1p μ Ω 2) : TauCeti.W1p μ Ω 2 :=
  TauCeti.W1p.inf (by simp) (TauCeti.W1p.posPart (by simp) u) (TauCeti.W1p.const M)

/-- Pointwise almost-everywhere identification of `clampZeroTopW12` with `clampZeroTop`. -/
theorem clampZeroTopW12_value_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (M : ℝ)
    (u : TauCeti.W1p μ Ω 2) :
    ⇑(TauCeti.W1p.value (clampZeroTopW12 μ Ω M u)) =ᵐ[μ.restrict (Ω : Set E)]
      clampZeroTop M (TauCeti.W1p.value u) := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hpos_ae : ⇑(TauCeti.W1p.value (TauCeti.W1p.posPart hp u)) =ᵐ[μ.restrict (Ω : Set E)]
      fun x ↦ max (TauCeti.W1p.value u x) 0 :=
    TauCeti.W1p.value_posPart hp u ▸ Lp.coeFn_posPart (TauCeti.W1p.value u)
  have hconst_ae : ⇑(TauCeti.W1p.value (TauCeti.W1p.const M : TauCeti.W1p μ Ω 2)) =ᵐ[
      μ.restrict (Ω : Set E)] fun _ ↦ M := by
    rw [TauCeti.W1p.value_const]; exact Lp.coeFn_const 2 (μ.restrict (Ω : Set E)) M
  filter_upwards [TauCeti.W1p.value_inf_ae hp (TauCeti.W1p.posPart hp u) (TauCeti.W1p.const M),
    hpos_ae, hconst_ae] with x hinf hpos hconst
  rw [clampZeroTopW12, hinf, hpos, hconst]; rfl

/-- Almost-everywhere `[0, M]` range bound for `clampZeroTopW12` when `0 ≤ M`. -/
theorem clampZeroTopW12_mem_Icc_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] {M : ℝ} (hM : 0 ≤ M)
    (u : TauCeti.W1p μ Ω 2) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), TauCeti.W1p.value (clampZeroTopW12 μ Ω M u) x ∈ Icc 0 M := by
  filter_upwards [clampZeroTopW12_value_ae μ Ω M u] with x hx
  rw [hx]; exact clampZeroTop_mem_Icc hM _ x

/-- Weak-gradient pointwise contraction `‖∇ (clampZeroTopW12 μ Ω M u)‖ ≤ ‖∇ u‖` almost everywhere
on `(Ω, μ)`. -/
theorem norm_gradient_clampZeroTopW12_le_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (M : ℝ)
    (u : TauCeti.W1p μ Ω 2) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E),
      ‖TauCeti.W1p.gradient (clampZeroTopW12 μ Ω M u) x‖ ≤ ‖TauCeti.W1p.gradient u x‖ := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hconst_grad : ⇑(TauCeti.W1p.gradient (TauCeti.W1p.const M : TauCeti.W1p μ Ω 2)) =ᵐ[
      μ.restrict (Ω : Set E)] 0 := by
    rw [TauCeti.W1p.gradient_const]; exact Lp.coeFn_zero E 2 (μ.restrict (Ω : Set E))
  filter_upwards [TauCeti.W1p.gradient_inf_ae hp (TauCeti.W1p.posPart hp u) (TauCeti.W1p.const M),
    TauCeti.W1p.gradient_posPart_ae hp u, hconst_grad] with x hinf hpos hconst
  rw [clampZeroTopW12, hinf]
  have h2 : {y : E | TauCeti.W1p.value (TauCeti.W1p.const M : TauCeti.W1p μ Ω 2) y ≤
      TauCeti.W1p.value (TauCeti.W1p.posPart hp u) y}.indicator
      (TauCeti.W1p.gradient (TauCeti.W1p.const M : TauCeti.W1p μ Ω 2) : E → E) x = 0 := by
    by_cases hm : x ∈ {y : E | TauCeti.W1p.value (TauCeti.W1p.const M : TauCeti.W1p μ Ω 2) y ≤
        TauCeti.W1p.value (TauCeti.W1p.posPart hp u) y}
    · rw [Set.indicator_of_mem hm, hconst]; simp
    · rw [Set.indicator_of_notMem hm]
  rw [h2, add_zero]
  by_cases hlt : x ∈ {y : E | TauCeti.W1p.value (TauCeti.W1p.posPart hp u) y <
      TauCeti.W1p.value (TauCeti.W1p.const M : TauCeti.W1p μ Ω 2) y}
  · rw [Set.indicator_of_mem hlt, hpos]
    by_cases hu0 : x ∈ {y : E | 0 < TauCeti.W1p.value u y} <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu0]
  · rw [Set.indicator_of_notMem hlt]; simp

private lemma integrableOn_altCaffarelliFunctional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (Q : ℝ) (Ω : Opens E)
    (hfin : μ (Ω : Set E) < (⊤ : ℝ≥0∞)) (u : TauCeti.W1p μ Ω 2) :
    IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2) (Ω : Set E) μ ∧
      IntegrableOn
        (fun x ↦ Q ^ 2 * {y : E | 0 < TauCeti.W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x)
        (Ω : Set E) μ := by
  let _ : IsFiniteMeasure (μ.restrict (Ω : Set E)) := isFiniteMeasure_restrict.mpr hfin.ne
  refine ⟨(Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq, ?_⟩
  have hmeas_set : MeasurableSet {y : E | 0 < TauCeti.W1p.value u y} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (TauCeti.W1p.value u)).measurable
  exact ((integrable_const (1 : ℝ)).indicator hmeas_set).const_mul (Q ^ 2)

/-- Alt–Caffarelli energy monotonicity under `[0, M]` Sobolev clamping on a finite-measure open
domain. -/
theorem altCaffarelliFunctional_clampZeroTop_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Q M : ℝ} {Ω : Opens E}
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (u : TauCeti.W1p μ Ω 2) :
    altCaffarelliFunctional μ Q Ω (clampZeroTopW12 μ Ω M u) ≤
      altCaffarelliFunctional μ Q Ω u := by
  have hfin : μ (Ω : Set E) < (⊤ : ℝ≥0∞) := by
    simpa [Measure.restrict_apply_univ] using measure_lt_top (μ.restrict (Ω : Set E)) univ
  obtain ⟨hgrad_u, hind_u⟩ := integrableOn_altCaffarelliFunctional μ Q Ω hfin u
  obtain ⟨hgrad_c, hind_c⟩ :=
    integrableOn_altCaffarelliFunctional μ Q Ω hfin (clampZeroTopW12 μ Ω M u)
  rw [altCaffarelliFunctional_def, altCaffarelliFunctional_def]
  refine integral_mono_ae (hgrad_c.add hind_c) (hgrad_u.add hind_u) ?_
  filter_upwards [norm_gradient_clampZeroTopW12_le_ae μ Ω M u,
    clampZeroTopW12_value_ae μ Ω M u] with x hgrad_le hval_eq
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2)
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg Q))
  by_cases hc0 : 0 < TauCeti.W1p.value (clampZeroTopW12 μ Ω M u) x
  · have hmc : x ∈ {y : E | 0 < TauCeti.W1p.value (clampZeroTopW12 μ Ω M u) y} := hc0
    rw [hval_eq] at hc0
    have hu0 : 0 < TauCeti.W1p.value u x := by
      have hmin_lt : 0 < max (TauCeti.W1p.value u x) 0 := lt_of_lt_of_le hc0 (min_le_left _ _)
      by_contra hle; simp [max_eq_right (not_lt.mp hle)] at hmin_lt
    have hmu : x ∈ {y : E | 0 < TauCeti.W1p.value u y} := hu0
    simp [Set.indicator_of_mem hmc, Set.indicator_of_mem hmu]
  · have hmc : x ∉ {y : E | 0 < TauCeti.W1p.value (clampZeroTopW12 μ Ω M u) y} := hc0
    rw [Set.indicator_of_notMem hmc]
    by_cases hu0 : 0 < TauCeti.W1p.value u x
    · have hmu : x ∈ {y : E | 0 < TauCeti.W1p.value u y} := hu0; simp [Set.indicator_of_mem hmu]
    · have hmu : x ∉ {y : E | 0 < TauCeti.W1p.value u y} := hu0
      simp [Set.indicator_of_notMem hmu]

/-- Local minimizer of the Alt–Caffarelli one-phase functional `J_Q` (`Q > 0`) on an open set
`Ω ⊆ E` of a finite-dimensional real inner product space: `u` is continuous and nonnegative on
`Ω`, harmonic on `{x ∈ Ω | 0 < u x}`, belongs to `W^{1,2}(B_r(x₀))` on every ball
`closedBall x₀ r ⊆ Ω`, and minimizes `J_Q(·; B_r(x₀))` among all a.e.-nonnegative competitors
`v ∈ W^{1,2}(B_r(x₀))` with `v - u ∈ W^{1,2}_0(B_r(x₀))`. -/
structure IsAltCaffarelliMinimizer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : ℝ) (Ω : Set E) (u : E → ℝ) : Prop where
  weight_pos : 0 < Q
  isOpen_domain : IsOpen Ω
  continuousOn_sol : ContinuousOn u Ω
  nonneg : ∀ x ∈ Ω, 0 ≤ u x
  memW12_ball : ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
    ∃ uW : TauCeti.W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2,
      TauCeti.W1p.value uW =ᵐ[volume.restrict (ball x₀ r)] u
  harmonicOnNhd_pos : HarmonicOnNhd u {x ∈ Ω | 0 < u x}
  minimizes_ball : ∀ (x₀ : E) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
    ∀ (uW v : TauCeti.W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2),
      TauCeti.W1p.value uW =ᵐ[volume.restrict (ball x₀ r)] u →
      (∀ᵐ x ∂volume.restrict (ball x₀ r), 0 ≤ TauCeti.W1p.value v x) →
      v - uW ∈ TauCeti.w1p0Submodule volume ⟨ball x₀ r, isOpen_ball⟩ 2 →
      altCaffarelliFunctional volume Q ⟨ball x₀ r, isOpen_ball⟩ uW ≤
        altCaffarelliFunctional volume Q ⟨ball x₀ r, isOpen_ball⟩ v

/-- Bundled Alt–Caffarelli one-phase minimizer on `Ω ⊆ E` pairing its Bernoulli weight `Q > 0`
with the underlying potential `u : E → ℝ`. -/
structure AltCaffarelliMinimizer (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Ω : Set E) where
  /-- Positive Bernoulli free-boundary weight `Q > 0`. -/
  weight : ℝ
  /-- Minimizing scalar profile `u : E → ℝ`. -/
  toFun : E → ℝ
  isMinimizer : IsAltCaffarelliMinimizer weight Ω toFun

instance instCoeFunAltCaffarelliMinimizer (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Set E) : CoeFun (AltCaffarelliMinimizer E Ω) (fun _ ↦ E → ℝ) :=
  ⟨AltCaffarelliMinimizer.toFun⟩

/-- Extensionality for `AltCaffarelliMinimizer`: two minimizers with equal Bernoulli weight and
pointwise equal potentials are equal. -/
@[ext]
theorem AltCaffarelliMinimizer.ext {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E}
    {m₁ m₂ : AltCaffarelliMinimizer E Ω} (hw : m₁.weight = m₂.weight)
    (hf : ∀ x, m₁ x = m₂ x) : m₁ = m₂ := by
  cases m₁; cases m₂; simp only [mk.injEq]; exact ⟨hw, funext hf⟩

/-- The identically zero function is a global Alt–Caffarelli minimizer on any open domain `Ω` for
every `Q > 0`. -/
theorem isAltCaffarelliMinimizer_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Q : ℝ} (hQ : 0 < Q)
    {Ω : Set E} (hΩ : IsOpen Ω) :
    IsAltCaffarelliMinimizer Q Ω (0 : E → ℝ) where
  weight_pos := hQ
  isOpen_domain := hΩ
  continuousOn_sol := continuousOn_const
  nonneg _ _ := le_rfl
  memW12_ball x₀ r _ _ := ⟨0, by
    rw [TauCeti.W1p.value_zero]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (ball x₀ r))⟩
  harmonicOnNhd_pos x hx := by simp at hx
  minimizes_ball x₀ r _ _ uW v huW _ _ := by
    have huW0 : uW = 0 := TauCeti.W1p.ext_value <| Lp.ext <| by
      rw [TauCeti.W1p.value_zero]; exact huW.trans (Lp.coeFn_zero ℝ 2 _).symm
    rw [huW0, altCaffarelliFunctional_zero]
    exact altCaffarelliFunctional_nonneg volume Q ⟨ball x₀ r, isOpen_ball⟩ v

/-- Zero minimizer constructor on any open domain `Ω ⊆ E` with unit Bernoulli weight `Q = 1`. -/
def AltCaffarelliMinimizer.zeroOfIsOpen (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E} (hΩ : IsOpen Ω) :
    AltCaffarelliMinimizer E Ω :=
  ⟨1, 0, isAltCaffarelliMinimizer_zero zero_lt_one hΩ⟩

instance instInhabitedAltCaffarelliMinimizerUniv (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Inhabited (AltCaffarelliMinimizer E Set.univ) :=
  ⟨AltCaffarelliMinimizer.zeroOfIsOpen E isOpen_univ⟩

/-- **Alt–Caffarelli Harmonic-Replacement Dirichlet Defect Estimate**: comparing a local minimizer
`u` (represented on `B_r(x₀) ⊆ Ω` by `uW ∈ W^{1,2}(B_r(x₀))`) against a nonnegative competitor
`hW ∈ W^{1,2}(B_r(x₀))` with `hW - uW ∈ W^{1,2}_0(B_r(x₀))` satisfying Dirichlet energy
orthogonality bounds `∫_{B_r(x₀)} ‖∇ uW - ∇ hW‖² ≤ Q² |B_r(x₀)|`. -/
theorem IsAltCaffarelliMinimizer.harmonic_replacement_defect_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Q : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : IsAltCaffarelliMinimizer Q Ω u) {x₀ : E} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x₀ r ⊆ Ω)
    {uW hW : TauCeti.W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2}
    (huW : TauCeti.W1p.value uW =ᵐ[volume.restrict (ball x₀ r)] u)
    (hh_nn : ∀ᵐ x ∂volume.restrict (ball x₀ r), 0 ≤ TauCeti.W1p.value hW x)
    (hh_bdry : hW - uW ∈ TauCeti.w1p0Submodule volume ⟨ball x₀ r, isOpen_ball⟩ 2)
    (horth : ∫ x in ball x₀ r,
        ‖TauCeti.W1p.gradient uW x - TauCeti.W1p.gradient hW x‖ ^ 2 ≤
      (∫ x in ball x₀ r, ‖TauCeti.W1p.gradient uW x‖ ^ 2) -
        ∫ x in ball x₀ r, ‖TauCeti.W1p.gradient hW x‖ ^ 2) :
    ∫ x in ball x₀ r, ‖TauCeti.W1p.gradient uW x - TauCeti.W1p.gradient hW x‖ ^ 2 ≤
      Q ^ 2 * volume.real (ball x₀ r) := by
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  let _ : IsFiniteMeasure (volume.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmin := hu.minimizes_ball x₀ r hr hball uW hW huW hh_nn hh_bdry
  obtain ⟨hu_int, hind_u⟩ := integrableOn_altCaffarelliFunctional volume Q B measure_ball_lt_top uW
  obtain ⟨hh_int, hind_h⟩ := integrableOn_altCaffarelliFunctional volume Q B measure_ball_lt_top hW
  rw [altCaffarelliFunctional_def, altCaffarelliFunctional_def,
    integral_add hu_int hind_u, integral_add hh_int hind_h] at hmin
  dsimp only [B, Opens.coe_mk] at hmin
  have hpos_u_nn : 0 ≤ ∫ x in ball x₀ r,
      Q ^ 2 * {y : E | 0 < TauCeti.W1p.value uW y}.indicator (fun _ ↦ (1 : ℝ)) x :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg Q)
      (by by_cases hx : 0 < TauCeti.W1p.value uW x <;> simp [hx])
  have hpos_h_le : (∫ x in ball x₀ r,
      Q ^ 2 * {y : E | 0 < TauCeti.W1p.value hW y}.indicator (fun _ ↦ (1 : ℝ)) x) ≤
      Q ^ 2 * volume.real (ball x₀ r) := by
    have hle : (∫ x in ball x₀ r,
        Q ^ 2 * {y : E | 0 < TauCeti.W1p.value hW y}.indicator (fun _ ↦ (1 : ℝ)) x) ≤
        ∫ _ in ball x₀ r, Q ^ 2 := setIntegral_mono_on hind_h (integrable_const (Q ^ 2))
      measurableSet_ball fun x _ ↦ mul_le_of_le_one_right (sq_nonneg Q)
        (by by_cases hx : 0 < TauCeti.W1p.value hW x <;> simp [hx])
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  linarith

/-- Half-space one-phase Bernoulli profile `u(x) = Q * max ⟪x, e⟫_ℝ 0` along direction `e : E`. -/
@[expose] def halfSpaceBernoulliProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : ℝ) (e : E) (x : E) : ℝ :=
  Q * max ⟪x, e⟫_ℝ 0

/-- Exact properties of the half-space Bernoulli profile: nonnegativity, `Q`-Lipschitz continuity,
harmonicity on `{u > 0}`, exact Bernoulli gradient norm `‖∇ u x‖ = Q` on `{u > 0}`, and optimal
linear growth `u(x) ≤ Q * infDist x {u = 0}`. -/
theorem halfSpaceBernoulliProfile_properties {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Q : ℝ} (hQ : 0 < Q) {e : E} (he : ‖e‖ = 1) :
    let u := halfSpaceBernoulliProfile Q e
    (∀ x, 0 ≤ u x) ∧
      LipschitzWith ⟨Q, hQ.le⟩ u ∧
      HarmonicOnNhd u {x : E | 0 < u x} ∧
      (∀ x, 0 < u x → ‖∇ u x‖ = Q) ∧
      (∀ x, u x ≤ Q * Metric.infDist x {y : E | u y = 0}) := by
  intro u
  have hpos_iff : ∀ x : E, 0 < u x ↔ 0 < ⟪x, e⟫_ℝ := fun x ↦ by
    dsimp only [u, halfSpaceBernoulliProfile]
    refine ⟨fun h ↦ ?_, fun hx ↦ by rw [max_eq_left hx.le]; exact mul_pos hQ hx⟩
    have hm : 0 < max ⟪x, e⟫_ℝ 0 := pos_of_mul_pos_right h hQ.le
    by_contra hle; simp [max_eq_right (not_lt.mp hle)] at hm
  have hev_lin : ∀ {x : E}, 0 < ⟪x, e⟫_ℝ → u =ᶠ[𝓝 x] fun y ↦ Q * ⟪y, e⟫_ℝ := fun hx ↦ by
    have hopen : IsOpen {y : E | 0 < ⟪y, e⟫_ℝ} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    filter_upwards [hopen.mem_nhds hx] with y (hy : 0 < ⟪y, e⟫_ℝ)
    simp [u, halfSpaceBernoulliProfile, max_eq_left hy.le]
  refine ⟨fun x ↦ mul_nonneg hQ.le (le_max_right _ _), ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp only [u, halfSpaceBernoulliProfile]
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hQ]
    have hmax : |max ⟪x, e⟫_ℝ 0 - max ⟪y, e⟫_ℝ 0| ≤ |⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ| := by
      simpa [edist_dist, Real.dist_eq] using
        LipschitzWith.id.max (LipschitzWith.const (0 : ℝ)) ⟪x, e⟫_ℝ ⟪y, e⟫_ℝ
    have hcs : |⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ| ≤ dist x y := by
      rw [← inner_sub_left, dist_eq_norm]; simpa [he] using abs_real_inner_le_norm (x - y) e
    exact mul_le_mul_of_nonneg_left (hmax.trans hcs) hQ.le
  · intro x hx
    rw [harmonicAt_congr_nhds (hev_lin ((hpos_iff x).mp hx))]
    have hlin_eq : (fun y : E ↦ Q * ⟪y, e⟫_ℝ) = fun y ↦ (Q • innerSL ℝ e) y := by
      ext y; simp [real_inner_comm]
    rw [hlin_eq]
    refine ⟨(Q • innerSL ℝ e).contDiff.contDiffAt, Eventually.of_forall fun y ↦ ?_⟩
    rw [Pi.zero_apply, TauCeti.laplacian_eq_traceL]
    have hfd : fderiv ℝ (fun z : E ↦ (Q • innerSL ℝ e) z) = fun _ ↦ Q • innerSL ℝ e :=
      funext fun _ ↦ (Q • innerSL ℝ e).hasFDerivAt.fderiv
    rw [hfd, fderiv_const_apply, map_zero]
  · intro x hx
    have hfd : HasFDerivAt u (Q • innerSL ℝ e) x :=
      (Q • innerSL ℝ e).hasFDerivAt.congr_of_eventuallyEq
        ((hev_lin ((hpos_iff x).mp hx)).trans
          (Eventually.of_forall fun y ↦ by simp [real_inner_comm]))
    have hgrad : ∇ u x = Q • e := ext_inner_right ℝ fun w ↦ by
      rw [inner_gradient_left, hfd.fderiv, smul_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul]
    rw [hgrad, norm_smul, Real.norm_of_nonneg hQ.le, he, mul_one]
  · intro x; dsimp only [u, halfSpaceBernoulliProfile]; refine mul_le_mul_of_nonneg_left ?_ hQ.le
    rcases le_or_gt ⟪x, e⟫_ℝ 0 with hle | hgt
    · rw [max_eq_right hle]; exact Metric.infDist_nonneg
    · rw [max_eq_left hgt.le]
      refine (Metric.le_infDist ⟨0, by simp⟩).mpr fun y hy ↦ ?_
      have hye : ⟪y, e⟫_ℝ ≤ 0 := by
        by_contra hy_pos; linarith [show u y = 0 from hy, (hpos_iff y).mpr (not_le.mp hy_pos)]
      calc
        ⟪x, e⟫_ℝ ≤ ⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ := by linarith
        _ = ⟪x - y, e⟫_ℝ := (inner_sub_left x y e).symm
        _ ≤ |⟪x - y, e⟫_ℝ| := le_abs_self _
        _ ≤ ‖x - y‖ * ‖e‖ := abs_real_inner_le_norm (x - y) e
        _ = dist x y := by rw [he, mul_one, dist_eq_norm]

private lemma halfSpaceBernoulliProfile_w12_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Q : ℝ} (hQ : 0 < Q) {e : E} (he : ‖e‖ = 1) (x₀ : E) (r : ℝ) :
    let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
    ∃ uW : TauCeti.W1p volume B 2,
      TauCeti.W1p.value uW =ᵐ[volume.restrict (B : Set E)] halfSpaceBernoulliProfile Q e ∧
      TauCeti.W1p.gradient uW =ᵐ[volume.restrict (B : Set E)]
        fun x ↦ if 0 < ⟪x, e⟫_ℝ then Q • e else 0 := by
  intro B
  let _ : IsFiniteMeasure (volume.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let u := halfSpaceBernoulliProfile Q e
  obtain ⟨_, hlu, _, _, _⟩ := halfSpaceBernoulliProfile_properties hQ he
  let D : E → E →L[ℝ] ℝ := fun x ↦ if 0 < ⟪x, e⟫_ℝ then Q • innerSL ℝ e else 0
  have hopen_pos : IsOpen {x : E | 0 < ⟪x, e⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hD_meas : AEStronglyMeasurable D (volume.restrict (B : Set E)) :=
    ((continuous_const : Continuous fun _ : E ↦ Q • innerSL ℝ e).aestronglyMeasurable.indicator
      hopen_pos.measurableSet).congr (Eventually.of_forall
      fun x ↦ by by_cases hx : 0 < ⟪x, e⟫_ℝ <;> simp [D, hx])
  have hD_memLp : MemLp D 2 (volume.restrict (B : Set E)) :=
    MemLp.of_bound hD_meas Q (Eventually.of_forall fun x ↦ by
      by_cases hx : 0 < ⟪x, e⟫_ℝ
      · simp [D, hx, norm_smul, Real.norm_of_nonneg hQ.le, he]
      · simp [D, hx, hQ.le])
  have hu_memLp : MemLp u 2 (volume.restrict (B : Set E)) :=
    hlu.continuous.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall x₀ r)
      measurableSet_ball ball_subset_closedBall 2
  have hker_null : volume {x : E | ⟪x, e⟫_ℝ = 0} = 0 := by
    have hne_top : LinearMap.ker (innerSL ℝ e : E →ₗ[ℝ] ℝ) ≠ ⊤ := fun htop ↦ by
      have he_mem : e ∈ LinearMap.ker (innerSL ℝ e : E →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, he, one_pow] at he_mem
      exact one_ne_zero he_mem
    have hset : {x : E | ⟪x, e⟫_ℝ = 0} = (LinearMap.ker (innerSL ℝ e : E →ₗ[ℝ] ℝ) : Set E) := by
      ext x; simp [SetLike.mem_coe, LinearMap.mem_ker, real_inner_comm]
    exact hset ▸ Measure.addHaar_submodule volume _ hne_top
  have hfd_ae : ∀ᵐ x ∂volume, x ∈ (B : Set E) → HasFDerivAt u (D x) x := by
    filter_upwards [compl_mem_ae_iff.mpr hker_null] with x hx_ne _
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have hopen_neg : IsOpen {y : E | ⟪y, e⟫_ℝ < 0} :=
        isOpen_lt (continuous_id.inner continuous_const) continuous_const
      have hev : u =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen_neg.mem_nhds hx_neg] with y (hy : ⟪y, e⟫_ℝ < 0)
        simp [u, halfSpaceBernoulliProfile, max_eq_right hy.le]
      dsimp only [D]; rw [ite_eq_right (not_lt.mpr hx_neg.le)]
      exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    · have hev : u =ᶠ[𝓝 x] (Q • innerSL ℝ e : E → ℝ) := by
        filter_upwards [hopen_pos.mem_nhds hx_pos] with y (hy : 0 < ⟪y, e⟫_ℝ)
        dsimp only [u, halfSpaceBernoulliProfile]; rw [max_eq_left hy.le]; simp [real_inner_comm]
      dsimp only [D]; rw [ite_eq_left hx_pos]
      exact (Q • innerSL ℝ e).hasFDerivAt.congr_of_eventuallyEq hev
  obtain ⟨uW, huW_val, huW_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hu_memLp hD_memLp (hlu.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn hfd_ae)
  have hsymm : (toDual ℝ E).symm (innerSL ℝ e) = e :=
    (toDual ℝ E).symm_apply_eq.mpr (by ext w; simp)
  refine ⟨uW, huW_val, huW_grad.mono fun x hx ↦ ?_⟩
  rw [hx]; by_cases hpos : 0 < ⟪x, e⟫_ℝ <;> simp [D, hpos, map_smul, hsymm]

/-- **Non-degenerate Alt–Caffarelli Minimizer Witness**: for every Bernoulli weight `Q > 0`, unit
direction `e : E` (`‖e‖ = 1`), and open set `Ω ⊆ E`, the half-space Bernoulli profile
`u(x) = Q max(⟪x, e⟫, 0)` is a genuine local minimizer of `J_Q` on `Ω` under standard Lean
axioms. -/
theorem isAltCaffarelliMinimizer_halfSpaceBernoulliProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Q : ℝ} (hQ : 0 < Q) {e : E} (he : ‖e‖ = 1) {Ω : Set E} (hΩ : IsOpen Ω) :
    IsAltCaffarelliMinimizer Q Ω (halfSpaceBernoulliProfile Q e) where
  weight_pos := hQ
  isOpen_domain := hΩ
  continuousOn_sol := (halfSpaceBernoulliProfile_properties hQ he).2.1.continuous.continuousOn
  nonneg x _ := (halfSpaceBernoulliProfile_properties hQ he).1 x
  memW12_ball x₀ r _ _ := let ⟨uW, hv, _⟩ := halfSpaceBernoulliProfile_w12_ball hQ he x₀ r; ⟨uW, hv⟩
  harmonicOnNhd_pos := (halfSpaceBernoulliProfile_properties hQ he).2.2.1.mono fun _ hx ↦ hx.2
  minimizes_ball x₀ r _ _ uW v huW hv_nn hvu := by
    let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
    let _ : IsFiniteMeasure (volume.restrict (B : Set E)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    obtain ⟨uW₀, huW₀_val, huW₀_grad⟩ := halfSpaceBernoulliProfile_w12_ball hQ he x₀ r
    have hu_eq : uW = uW₀ := TauCeti.W1p.ext_value (Lp.ext (huW.trans huW₀_val.symm))
    subst hu_eq
    have hgrad_zero := TauCeti.W1p.gradient_ae_eq_zero_on_level_set (by simp) v 0
    have hint_v : Integrable (fun x ↦ 2 * Q * ⟪TauCeti.W1p.gradient v x, e⟫_ℝ)
        (volume.restrict (B : Set E)) :=
      (((Lp.memLp (TauCeti.W1p.gradient v)).integrable one_le_two).inner_const e).const_mul (2 * Q)
    obtain ⟨hv_grad_int, hv_ind_int⟩ :=
      integrableOn_altCaffarelliFunctional volume Q B measure_ball_lt_top v
    have hv_lower : ∫ x in (B : Set E), 2 * Q * ⟪TauCeti.W1p.gradient v x, e⟫_ℝ ∂volume ≤
        altCaffarelliFunctional volume Q B v := by
      rw [altCaffarelliFunctional_def]
      refine integral_mono_ae hint_v (hv_grad_int.add hv_ind_int) ?_
      filter_upwards [hv_nn, hgrad_zero] with x hnn hz
      by_cases hvpos : 0 < TauCeti.W1p.value v x
      · have hm : x ∈ {y : E | 0 < TauCeti.W1p.value v y} := hvpos
        rw [Set.indicator_of_mem hm, mul_one]
        have hsq : 0 ≤ ‖TauCeti.W1p.gradient v x - Q • e‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hQ.le, he, mul_one,
          real_inner_smul_right] at hsq
        linarith
      · have hm : x ∉ {y : E | 0 < TauCeti.W1p.value v y} := hvpos
        simp [hz (le_antisymm (not_lt.mp hvpos) hnn), Set.indicator_of_notMem hm]
    have hu_exact : altCaffarelliFunctional volume Q B uW =
        ∫ x in (B : Set E), 2 * Q * ⟪TauCeti.W1p.gradient uW x, e⟫_ℝ ∂volume := by
      rw [altCaffarelliFunctional_def]; refine integral_congr_ae ?_
      filter_upwards [huW₀_val, huW₀_grad] with x hval hgrad
      rw [hgrad]; by_cases hxe : 0 < ⟪x, e⟫_ℝ
      · have hm : x ∈ {y : E | 0 < TauCeti.W1p.value uW y} := by
          change 0 < TauCeti.W1p.value uW x; rw [hval]
          exact mul_pos hQ (lt_of_lt_of_le hxe (le_max_left _ _))
        simp only [ite_eq_left hxe, Set.indicator_of_mem hm, mul_one, norm_smul,
          Real.norm_of_nonneg hQ.le, he, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
      · have hm : x ∉ {y : E | 0 < TauCeti.W1p.value uW y} := by
          simp [hval, halfSpaceBernoulliProfile, max_eq_right (not_lt.mp hxe)]
        simp [hxe, Set.indicator_of_notMem hm]
    have hbdry_zero : ∫ x in (B : Set E), ⟪TauCeti.W1p.gradient (v - uW) x, e⟫_ℝ ∂volume = 0 :=
      TauCeti.W1p0.setIntegral_inner_gradient_eq_zero isBounded_ball ⟨v - uW, hvu⟩ e
    have hint_diff : ∫ x in (B : Set E), ⟪TauCeti.W1p.gradient uW x, e⟫_ℝ ∂volume =
        ∫ x in (B : Set E), ⟪TauCeti.W1p.gradient v x, e⟫_ℝ ∂volume := by
      have hgrad_sub : ⇑(TauCeti.W1p.gradient (v - uW)) =ᵐ[volume.restrict (B : Set E)]
          fun x ↦ TauCeti.W1p.gradient v x - TauCeti.W1p.gradient uW x :=
        TauCeti.W1p.gradient_sub v uW ▸
          Lp.coeFn_sub (TauCeti.W1p.gradient v) (TauCeti.W1p.gradient uW)
      have hcongr : ∫ x in (B : Set E),
          (⟪TauCeti.W1p.gradient v x, e⟫_ℝ - ⟪TauCeti.W1p.gradient uW x, e⟫_ℝ) ∂volume = 0 := by
        rw [← hbdry_zero]
        exact integral_congr_ae (hgrad_sub.mono fun x hx ↦ by
          dsimp only; rw [hx]; dsimp only; rw [inner_sub_left])
      have hv_int : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient v x, e⟫_ℝ)
          (volume.restrict (B : Set E)) :=
        ((Lp.memLp (TauCeti.W1p.gradient v)).integrable one_le_two).inner_const e
      have hu_int : Integrable (fun x ↦ ⟪TauCeti.W1p.gradient uW x, e⟫_ℝ)
          (volume.restrict (B : Set E)) :=
        ((Lp.memLp (TauCeti.W1p.gradient uW)).integrable one_le_two).inner_const e
      have hlin := integral_sub hv_int hu_int; linarith
    rw [hu_exact, integral_const_mul, hint_diff, ← integral_const_mul]; exact hv_lower

/-- Bundled half-space Bernoulli minimizer constructor on any open domain `Ω ⊆ E`. -/
def AltCaffarelliMinimizer.halfSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Q : ℝ} (hQ : 0 < Q)
    {e : E} (he : ‖e‖ = 1) {Ω : Set E} (hΩ : IsOpen Ω) :
    AltCaffarelliMinimizer E Ω :=
  ⟨Q, halfSpaceBernoulliProfile Q e, isAltCaffarelliMinimizer_halfSpaceBernoulliProfile hQ he hΩ⟩

end AltCaffarelliFunctional

/-! ### 2. Two-Phase Stefan Enthalpy Formulation, `L¹`-Contraction, and Muskat Kernel -/

section StefanAndMuskat

/-- Maximal monotone two-phase Stefan enthalpy graph
`β(θ) = {c₂ θ}` for `θ < 0`, `[0, L]` at the melting temperature `θ = 0`, and `{c₁ θ + L}` for
`θ > 0`. -/
@[expose] def stefanEnthalpyGraph (c₁ c₂ L θ : ℝ) : Set ℝ :=
  {e : ℝ | (θ < 0 ∧ e = c₂ * θ) ∨ (θ = 0 ∧ e ∈ Icc 0 L) ∨ (0 < θ ∧ e = c₁ * θ + L)}

/-- Continuous single-valued inverse temperature map recovering `θ` from enthalpy `e` via
`c₂⁻¹ min(e, 0) + c₁⁻¹ max(e - L, 0)`. -/
@[expose] def stefanTemperatureOfEnthalpy (c₁ c₂ L e : ℝ) : ℝ :=
  c₂⁻¹ * min e 0 + c₁⁻¹ * max (e - L) 0

/-- At the melting temperature `θ = 0`, the Stefan enthalpy graph is the latent-heat interval
`[0, L]`. -/
@[simp, grind =]
theorem stefanEnthalpyGraph_zero (c₁ c₂ L : ℝ) :
    stefanEnthalpyGraph c₁ c₂ L 0 = Icc 0 L := by ext e; simp [stefanEnthalpyGraph]

/-- At zero enthalpy `e = 0` with `0 ≤ L`, the recovered Stefan temperature is `0`. -/
@[simp]
theorem stefanTemperatureOfEnthalpy_zero (c₁ c₂ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    stefanTemperatureOfEnthalpy c₁ c₂ L 0 = 0 := by
  rw [stefanTemperatureOfEnthalpy, min_self, max_eq_right (by linarith : 0 - L ≤ 0)]; ring

/-- Exact left-inverse recovery `stefanTemperatureOfEnthalpy c₁ c₂ L e = θ` for every pair
`e ∈ stefanEnthalpyGraph c₁ c₂ L θ`. -/
theorem stefanTemperatureOfEnthalpy_eq_of_mem {c₁ c₂ L θ e : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L) (he : e ∈ stefanEnthalpyGraph c₁ c₂ L θ) :
    stefanTemperatureOfEnthalpy c₁ c₂ L e = θ := by
  rcases he with ⟨hneg, rfl⟩ | ⟨rfl, hm⟩ | ⟨hpos, rfl⟩
  · have he0 : c₂ * θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc₂.le hneg.le
    have heL : c₂ * θ - L ≤ 0 := by linarith
    simp [stefanTemperatureOfEnthalpy, min_eq_left he0, max_eq_right heL, hc₂.ne']
  · simp [stefanTemperatureOfEnthalpy, min_eq_right hm.1, max_eq_right (sub_nonpos.mpr hm.2)]
  · have he0 : 0 ≤ c₁ * θ + L := by nlinarith
    rw [stefanTemperatureOfEnthalpy, min_eq_right he0, add_sub_cancel_right,
      max_eq_left (mul_pos hc₁ hpos).le, mul_zero, zero_add]
    field_simp [hc₁.ne']

/-- Coercive monotonicity of the two-phase Stefan enthalpy graph: for any `eᵢ ∈ β(θᵢ)`,
`min c₁ c₂ * |θ₁ - θ₂| ≤ |e₁ - e₂|` and `min c₁ c₂ * (θ₁ - θ₂)² ≤ (e₁ - e₂)(θ₁ - θ₂)`. -/
theorem stefanEnthalpyGraph_coercive {c₁ c₂ L θ₁ θ₂ e₁ e₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L)
    (he₁ : e₁ ∈ stefanEnthalpyGraph c₁ c₂ L θ₁)
    (he₂ : e₂ ∈ stefanEnthalpyGraph c₁ c₂ L θ₂) :
    min c₁ c₂ * |θ₁ - θ₂| ≤ |e₁ - e₂| ∧
      min c₁ c₂ * (θ₁ - θ₂) ^ 2 ≤ (e₁ - e₂) * (θ₁ - θ₂) := by
  have hord : ∀ {t₁ t₂ a₁ a₂ : ℝ}, t₁ < t₂ →
      a₁ ∈ stefanEnthalpyGraph c₁ c₂ L t₁ → a₂ ∈ stefanEnthalpyGraph c₁ c₂ L t₂ →
      min c₁ c₂ * (t₂ - t₁) ≤ a₂ - a₁ := by
    intro t₁ t₂ a₁ a₂ hlt ha₁ ha₂
    have hm1 : min c₁ c₂ ≤ c₁ := min_le_left c₁ c₂; have hm2 : min c₁ c₂ ≤ c₂ := min_le_right c₁ c₂
    rcases ha₁ with ⟨ht₁, rfl⟩ | ⟨rfl, hb₁⟩ | ⟨ht₁, rfl⟩
    · rcases ha₂ with ⟨_, rfl⟩ | ⟨rfl, hb₂⟩ | ⟨ht₂, rfl⟩
      · nlinarith
      · nlinarith [hb₂.1]
      · have p1 : min c₁ c₂ * t₂ ≤ c₁ * t₂ := mul_le_mul_of_nonneg_right hm1 ht₂.le
        have p2 : min c₁ c₂ * (-t₁) ≤ c₂ * (-t₁) :=
          mul_le_mul_of_nonneg_right hm2 (neg_nonneg.mpr ht₁.le); linarith
    · rcases ha₂ with ⟨ht₂, rfl⟩ | ⟨rfl, _⟩ | ⟨ht₂, rfl⟩
      · linarith
      · exact absurd hlt (lt_irrefl 0)
      · have p1 := mul_le_mul_of_nonneg_right hm1 ht₂.le; linarith [hb₁.2]
    · rcases ha₂ with ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> (first | linarith | nlinarith)
  rcases lt_trichotomy θ₁ θ₂ with h12 | rfl | h21
  · have hd := hord h12 he₁ he₂
    have hnn_e : 0 ≤ e₂ - e₁ :=
      le_trans (mul_nonneg (lt_min hc₁ hc₂).le (sub_nonneg.mpr h12.le)) hd
    refine ⟨?_, ?_⟩
    · rw [abs_sub_comm θ₁ θ₂, abs_of_nonneg (sub_nonneg.mpr h12.le),
        abs_sub_comm e₁ e₂, abs_of_nonneg hnn_e]; exact hd
    · have hm := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h12.le)
      linarith [show (e₂ - e₁) * (θ₂ - θ₁) = (e₁ - e₂) * (θ₁ - θ₂) by ring,
        show (θ₂ - θ₁) * (θ₂ - θ₁) = (θ₁ - θ₂) ^ 2 by ring]
  · simp
  · have hd := hord h21 he₂ he₁
    have hnn_e : 0 ≤ e₁ - e₂ :=
      le_trans (mul_nonneg (lt_min hc₁ hc₂).le (sub_nonneg.mpr h21.le)) hd
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h21.le), abs_of_nonneg hnn_e]; exact hd
    · have hm := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h21.le)
      linarith [show (θ₁ - θ₂) * (θ₁ - θ₂) = (θ₁ - θ₂) ^ 2 by ring]

/-- Two-phase Stefan enthalpy solution on `[0, T] × Ω` (`Ω : Opens E`, Lebesgue `volume`): pairs
enthalpy `e(t) ∈ L²(Ω)` and temperature `θ(t) ∈ W^{1,2}_0(Ω)` (continuous on `[0, T]`) coupled
a.e. through `stefanEnthalpyGraph c₁ c₂ L` and solving the weak enthalpy PDE
`∂_t e - Δθ = 0` against every test function `φ ∈ 𝓓(Ω, ℝ)`. -/
structure StefanEnthalpySolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c₁ c₂ L T : ℝ) (Ω : Opens E) where
  /-- Space-time enthalpy field `e(t) ∈ L²(Ω)`. -/
  enthalpyLp : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E))
  /-- Space-time temperature field `θ(t) ∈ W^{1,2}_0(Ω)`. -/
  tempW12Zero : ℝ → TauCeti.W1p0 volume Ω 2
  cap_pos_liquid : 0 < c₁
  cap_pos_solid : 0 < c₂
  latent_nonneg : 0 ≤ L
  horizon_nonneg : 0 ≤ T
  continuousOn_temp : ContinuousOn tempW12Zero (Icc 0 T)
  in_graph : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω : Set E),
    enthalpyLp t x ∈ stefanEnthalpyGraph c₁ c₂ L
      (TauCeti.W1p.value (tempW12Zero t : TauCeti.W1p volume Ω 2) x)
  weak_pde : ∀ (φ : 𝓓(Ω, ℝ)) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
    ⟪enthalpyLp t₂ - enthalpyLp t₁,
        TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      - ∫ t in t₁..t₂,
        ⟪TauCeti.W1p.gradient (tempW12Zero t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ

/-- Constant mushy-zone equilibrium solution `(e ≡ m, θ ≡ 0)` with `m ∈ [0, L]` on any
finite-measure open domain `Ω` and arbitrary horizon `T ≥ 0`. -/
def StefanEnthalpySolution.mushyConst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c₁ c₂ L T m : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L) (hT : 0 ≤ T) (hm : m ∈ Icc 0 L)
    (Ω : Opens E) [IsFiniteMeasure (volume.restrict (Ω : Set E))] :
    StefanEnthalpySolution c₁ c₂ L T Ω where
  enthalpyLp _ := Lp.const 2 (volume.restrict (Ω : Set E)) m; tempW12Zero _ := 0
  cap_pos_liquid := hc₁; cap_pos_solid := hc₂; latent_nonneg := hL; horizon_nonneg := hT
  continuousOn_temp := continuousOn_const; weak_pde _ _ _ _ := by simp
  in_graph _ _ := by
    have h0 : ⇑(TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)] 0 := by
      rw [Submodule.coe_zero, TauCeti.W1p.value_zero]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) m, h0] with x hx hz
    simp only [hx, hz, Function.const_apply, Pi.zero_apply, stefanEnthalpyGraph_zero]; exact hm

/-- Equilibrium zero enthalpy-temperature solution on `[0, T] × Ω` for any open domain `Ω` and
arbitrary horizon `T ≥ 0`. -/
def StefanEnthalpySolution.zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c₁ c₂ L T : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 ≤ L) (hT : 0 ≤ T) (Ω : Opens E) :
    StefanEnthalpySolution c₁ c₂ L T Ω where
  enthalpyLp _ := 0; tempW12Zero _ := 0
  cap_pos_liquid := hc₁; cap_pos_solid := hc₂; latent_nonneg := hL; horizon_nonneg := hT
  continuousOn_temp := continuousOn_const; weak_pde _ _ _ _ := by simp
  in_graph _ _ := by
    have h0 : ⇑(TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set E)] 0 := by
      rw [Submodule.coe_zero, TauCeti.W1p.value_zero]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set E)), h0] with x hx hz
    simp only [hx, hz, Pi.zero_apply, stefanEnthalpyGraph_zero]; exact ⟨le_rfl, hL⟩

instance instInhabitedStefanEnthalpySolutionUnitHorizon {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) : Inhabited (StefanEnthalpySolution 1 1 1 1 Ω) :=
  ⟨StefanEnthalpySolution.zero zero_lt_one zero_lt_one zero_le_one zero_le_one Ω⟩

private theorem stefanEnthalpySolution_nondegenerate_witness :
    let E := EuclideanSpace ℝ (Fin 2); let Ω : Opens E := ⟨ball 0 1, isOpen_ball⟩
    ∃ sol : StefanEnthalpySolution (1 : ℝ) 1 1 1 Ω, sol.enthalpyLp 1 ≠ 0 := by
  intro E Ω
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨StefanEnthalpySolution.mushyConst zero_lt_one zero_lt_one zero_le_one zero_le_one
    ⟨zero_le_one, le_rfl⟩ Ω, fun h0 ↦ ?_⟩
  have h0' : Lp.const 2 (volume.restrict (Ω : Set E)) (1 : ℝ) = 0 := h0
  have h10 : (fun _ : E ↦ (1 : ℝ)) =ᵐ[volume.restrict (Ω : Set E)] 0 :=
    (Lp.coeFn_const 2 (volume.restrict (Ω : Set E)) 1).symm.trans (h0' ▸ Lp.coeFn_zero ℝ 2 _)
  have hnull : volume (Ω : Set E) = 0 := by
    simpa [Measure.restrict_apply_univ, Ω] using (ae_iff.mp h10)
  exact (measure_ball_pos volume (0 : E) zero_lt_one).ne' hnull

/-- Every `StefanEnthalpySolution` determines its temperature a.e. uniquely from its enthalpy on
`[0, T] × Ω`. -/
theorem StefanEnthalpySolution.temperature_ae_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c₁ c₂ L T : ℝ} {Ω : Opens E} (sol : StefanEnthalpySolution c₁ c₂ L T Ω)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⇑(TauCeti.W1p.value (sol.tempW12Zero t : TauCeti.W1p volume Ω 2)) =ᵐ[
      volume.restrict (Ω : Set E)]
      fun x ↦ stefanTemperatureOfEnthalpy c₁ c₂ L (sol.enthalpyLp t x) :=
  (sol.in_graph t ht).mono fun _ hx ↦ (stefanTemperatureOfEnthalpy_eq_of_mem
    sol.cap_pos_liquid sol.cap_pos_solid sol.latent_nonneg hx).symm

private lemma stefan_energy_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c₁ c₂ L T : ℝ} {Ω : Opens E} (sol₁ sol₂ : StefanEnthalpySolution c₁ c₂ L T Ω) :
    let de0 := sol₁.enthalpyLp 0 - sol₂.enthalpyLp 0
    let de : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
      fun s ↦ sol₁.enthalpyLp s - sol₂.enthalpyLp s
    let dθ : ℝ → TauCeti.W1p0 volume Ω 2 := fun s ↦ sol₁.tempW12Zero s - sol₂.tempW12Zero s
    let g := fun s ↦ TauCeti.W1p.gradient (dθ s : TauCeti.W1p volume Ω 2)
    let v := fun s ↦ TauCeti.W1p.value (dθ s : TauCeti.W1p volume Ω 2)
    let G := fun t ↦ ∫ s in (0 : ℝ)..t, g s
    ContinuousOn g (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧ ContinuousOn G (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, ∀ u : TauCeti.W1p0 volume Ω 2,
        ⟪de t - de0, TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)⟫_ℝ +
          ⟪G t, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)⟫_ℝ = 0) ∧
      (∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, ⟪de s - de0, v s⟫_ℝ) + ‖G t‖ ^ 2 / 2 = 0) := by
  intro de0 de dθ g v G
  have hg_cont : ContinuousOn g (Icc 0 T) := ((TauCeti.W1p.gradientL.continuous.comp
    continuous_subtype_val).congr fun _ ↦ TauCeti.W1p.gradientL_apply _).comp_continuousOn
    (sol₁.continuousOn_temp.sub sol₂.continuousOn_temp)
  have hv_cont : ContinuousOn v (Icc 0 T) := ((TauCeti.W1p.valueL.continuous.comp
    continuous_subtype_val).congr fun _ ↦ TauCeti.W1p.valueL_apply _).comp_continuousOn
    (sol₁.continuousOn_temp.sub sol₂.continuousOn_temp)
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have hg_int : IntegrableOn g (Icc 0 T) volume := hg_cont.integrableOn_Icc
    rw [← uIcc_of_le sol₁.horizon_nonneg] at hg_int ⊢
    exact intervalIntegral.continuousOn_primitive_interval hg_int
  have hvar : ∀ t ∈ Icc 0 T, ∀ u : TauCeti.W1p0 volume Ω 2,
      ⟪de t - de0, TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)⟫_ℝ +
        ⟪G t, TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)⟫_ℝ = 0 := fun t ht u ↦ by
    let Φ : TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
      (innerSL ℝ (de t - de0)).comp TauCeti.W1p.valueL +
        (innerSL ℝ (G t)).comp TauCeti.W1p.gradientL
    have hgrad_int (sol : StefanEnthalpySolution c₁ c₂ L T Ω) (ψ : TauCeti.W1p volume Ω 2) :
        IntervalIntegrable (fun s ↦ ⟪TauCeti.W1p.gradient (sol.tempW12Zero s :
          TauCeti.W1p volume Ω 2), TauCeti.W1p.gradient ψ⟫_ℝ) volume 0 t :=
      ((((innerSL ℝ (TauCeti.W1p.gradient ψ)).continuous.comp
        (TauCeti.W1p.gradientL.continuous.comp continuous_subtype_val)).comp_continuousOn
        (sol.continuousOn_temp.mono (Icc_subset_Icc_right ht.2))).congr fun s _ ↦ by
          simp [TauCeti.W1p.gradientL_apply, real_inner_comm]).intervalIntegrable_of_Icc ht.1
    have hzero : ∀ φ : 𝓓(Ω, ℝ), Φ (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := fun φ ↦ by
      let ψ := TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ
      have hsub_lhs : ⟪de t - de0, TauCeti.W1p.value ψ⟫_ℝ =
          ⟪sol₁.enthalpyLp t - sol₁.enthalpyLp 0, TauCeti.W1p.value ψ⟫_ℝ -
            ⟪sol₂.enthalpyLp t - sol₂.enthalpyLp 0, TauCeti.W1p.value ψ⟫_ℝ := by
        rw [show de t - de0 = (sol₁.enthalpyLp t - sol₁.enthalpyLp 0) -
          (sol₂.enthalpyLp t - sol₂.enthalpyLp 0) by dsimp only [de, de0]; abel, inner_sub_left]
      have hcomm : ⟪G t, TauCeti.W1p.gradient ψ⟫_ℝ =
          ∫ s in (0 : ℝ)..t, ⟪g s, TauCeti.W1p.gradient ψ⟫_ℝ := by
        simpa [G, real_inner_comm] using
          ((innerSL ℝ (TauCeti.W1p.gradient ψ)).intervalIntegral_comp_comm
            ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm
      have hg_sub : ∀ s, ⟪g s, TauCeti.W1p.gradient ψ⟫_ℝ =
          ⟪TauCeti.W1p.gradient (sol₁.tempW12Zero s : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient ψ⟫_ℝ -
          ⟪TauCeti.W1p.gradient (sol₂.tempW12Zero s : TauCeti.W1p volume Ω 2),
            TauCeti.W1p.gradient ψ⟫_ℝ := fun s ↦ by
        simp [g, dθ, TauCeti.W1p.gradient_sub, inner_sub_left]
      simp_rw [hg_sub] at hcomm
      simp only [Φ, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply]
      rw [hsub_lhs, sol₁.weak_pde φ le_rfl ht.1 ht.2, sol₂.weak_pde φ le_rfl ht.1 ht.2, hcomm,
        intervalIntegral.integral_sub (hgrad_int sol₁ ψ) (hgrad_int sol₂ ψ)]; ring
    have hΦ := TauCeti.w1p0Submodule_subset_of_isClosed
      (isClosed_eq Φ.continuous continuous_const) hzero u.2
    change Φ ↑u = 0 at hΦ
    simpa only [Φ, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] using hΦ
  refine ⟨hg_cont, hv_cont, hG_cont, hvar, fun t ht ↦ ?_⟩
  have hcongr : ∫ s in (0 : ℝ)..t, ⟪de s - de0, v s⟫_ℝ = - ∫ s in (0 : ℝ)..t, ⟪G s, g s⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs; linarith [hvar s ⟨hs.1, hs.2.trans ht.2⟩ (dθ s)]
  have hGg_cont : ContinuousOn (fun s ↦ ⟪G s, g s⟫_ℝ) (Icc 0 t) :=
    (hG_cont.mono (Icc_subset_Icc_right ht.2)).inner (hg_cont.mono (Icc_subset_Icc_right ht.2))
  have hftc : ∫ s in (0 : ℝ)..t, ⟪G s, g s⟫_ℝ = ‖G t‖ ^ 2 / 2 - ‖G 0‖ ^ 2 / 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hG_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2 |>.div_const 2) (fun s hs ↦ ?_)
      (hGg_cont.intervalIntegrable_of_Icc ht.1)
    have hcs := hg_cont.continuousAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    have hsm := (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume)
      isOpen_Ioo s ⟨hs.1, hs.2.trans_le ht.2⟩
    exact ((intervalIntegral.integral_hasDerivAt_right ((hg_cont.mono (Icc_subset_Icc_right
      (hs.2.le.trans ht.2))).intervalIntegrable_of_Icc hs.1.le) hsm hcs).norm_sq.div_const
      2).congr_deriv (by ring)
  rw [hcongr, hftc]; simp [G]

/-- **Visintin–Oleinik Weak-Solution Temperature `L²`-Stability and Freezing-Index Bound**: for any
two `StefanEnthalpySolution`s `sol₁`, `sol₂` on `[0, T] × Ω`,
`∫_0^t ‖θ₁(s) - θ₂(s)‖²_{L²(Ω)} ds + (min c₁ c₂)⁻¹ ‖∫_0^t ∇(θ₁(s) - θ₂(s)) ds‖²_{L²(Ω)} ≤
(t / min(c₁, c₂)²) ‖e₁(0) - e₂(0)‖²_{L²(Ω)}` for all `t ∈ [0, T]`. -/
theorem StefanEnthalpySolution.temp_l2_stability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c₁ c₂ L T : ℝ} {Ω : Opens E} (sol₁ sol₂ : StefanEnthalpySolution c₁ c₂ L T Ω)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let dθ : ℝ → TauCeti.W1p0 volume Ω 2 := fun s ↦ sol₁.tempW12Zero s - sol₂.tempW12Zero s
    (∫ s in (0 : ℝ)..t, ‖TauCeti.W1p.value (dθ s : TauCeti.W1p volume Ω 2)‖ ^ 2) +
        (min c₁ c₂)⁻¹ *
          ‖∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient (dθ s : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      t / (min c₁ c₂) ^ 2 * ‖sol₁.enthalpyLp 0 - sol₂.enthalpyLp 0‖ ^ 2 := by
  intro dθ
  obtain ⟨hg_cont, hv_cont, hG_cont, hvar, hid⟩ := stefan_energy_identity sol₁ sol₂
  set de0 := sol₁.enthalpyLp 0 - sol₂.enthalpyLp 0
  set de := fun s ↦ sol₁.enthalpyLp s - sol₂.enthalpyLp s; set c := min c₁ c₂
  set g := fun s ↦ TauCeti.W1p.gradient (dθ s : TauCeti.W1p volume Ω 2)
  set v := fun s ↦ TauCeti.W1p.value (dθ s : TauCeti.W1p volume Ω 2)
  set G := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  have hc_pos : 0 < c := lt_min sol₁.cap_pos_liquid sol₁.cap_pos_solid
  have hcoerc : ∀ s ∈ Icc 0 T, c * ‖v s‖ ^ 2 ≤ ⟪de s, v s⟫_ℝ := fun s hs ↦ by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_const_mul]
    refine integral_mono_ae ((MeasureTheory.L2.integrable_inner (v s) (v s)).const_mul c)
      (MeasureTheory.L2.integrable_inner (de s) (v s)) ?_
    filter_upwards [Lp.coeFn_sub (sol₁.enthalpyLp s) (sol₂.enthalpyLp s),
      Lp.coeFn_sub (TauCeti.W1p.value (sol₁.tempW12Zero s : TauCeti.W1p volume Ω 2))
        (TauCeti.W1p.value (sol₂.tempW12Zero s : TauCeti.W1p volume Ω 2)),
      sol₁.in_graph s hs, sol₂.in_graph s hs] with x hde hdv h1 h2
    have hv_eq : v s x = TauCeti.W1p.value (sol₁.tempW12Zero s : TauCeti.W1p volume Ω 2) x -
        TauCeti.W1p.value (sol₂.tempW12Zero s : TauCeti.W1p volume Ω 2) x := by
      dsimp only [v, dθ]; rw [Submodule.coe_sub, TauCeti.W1p.value_sub]; exact hdv
    have hde_eq : de s x = sol₁.enthalpyLp s x - sol₂.enthalpyLp s x := hde
    have hco := (stefanEnthalpyGraph_coercive sol₁.cap_pos_liquid sol₁.cap_pos_solid
      sol₁.latent_nonneg h1 h2).2
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [hv_eq, hde_eq, ← sq,
      mul_comm (TauCeti.W1p.value (sol₁.tempW12Zero s : TauCeti.W1p volume Ω 2) x - _)]; exact hco
  have hpt : ∀ s ∈ Icc 0 t, c / 2 * ‖v s‖ ^ 2 - ‖de0‖ ^ 2 / (2 * c) ≤ ⟪de s - de0, v s⟫_ℝ :=
    fun s hs ↦ by
      have hcs := real_inner_le_norm de0 (v s)
      have hamp : ‖de0‖ * ‖v s‖ ≤ c / 2 * ‖v s‖ ^ 2 + ‖de0‖ ^ 2 / (2 * c) := by
        have h1 : 2 * c * (‖de0‖ * ‖v s‖) ≤ 2 * c * (c / 2 * ‖v s‖ ^ 2 + ‖de0‖ ^ 2 / (2 * c)) := by
          field_simp; nlinarith [sq_nonneg (c * ‖v s‖ - ‖de0‖)]
        exact le_of_mul_le_mul_left h1 (by positivity)
      have hc0 := hcoerc s ⟨hs.1, hs.2.trans ht.2⟩; rw [inner_sub_left]; linarith
  have hv2_int : IntervalIntegrable (fun s ↦ c / 2 * ‖v s‖ ^ 2 - ‖de0‖ ^ 2 / (2 * c))
      volume 0 t :=
    ((((hv_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2).const_mul (c / 2)).sub
      continuousOn_const).intervalIntegrable_of_Icc ht.1
  have hlhs_int : IntervalIntegrable (fun s ↦ ⟪de s - de0, v s⟫_ℝ) volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ -⟪G s, g s⟫_ℝ) (Icc 0 t) :=
      ((hG_cont.mono (Icc_subset_Icc_right ht.2)).inner
        (hg_cont.mono (Icc_subset_Icc_right ht.2))).neg
    refine (hcont.intervalIntegrable_of_Icc ht.1).congr fun s hs ↦ ?_
    rw [uIoc_of_le ht.1] at hs
    exact (eq_neg_of_add_eq_zero_left (hvar s ⟨hs.1.le, hs.2.trans ht.2⟩ (dθ s))).symm
  have hint_le := intervalIntegral.integral_mono_on ht.1 hv2_int hlhs_int hpt
  have hid_t := hid t ht
  have hv_sq_int : IntervalIntegrable (fun s ↦ ‖v s‖ ^ 2) volume 0 t :=
    ((hv_cont.mono (Icc_subset_Icc_right ht.2)).norm.pow 2).intervalIntegrable_of_Icc ht.1
  rw [intervalIntegral.integral_sub (hv_sq_int.const_mul (c / 2)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hint_le
  dsimp only [G] at hid_t
  have hbound : c / 2 * (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) + ‖∫ s in (0 : ℝ)..t, g s‖ ^ 2 / 2 ≤
      t * (‖de0‖ ^ 2 / (2 * c)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbound (show (0 : ℝ) ≤ 2 / c by positivity)
  rw [show (2 / c) * ((c / 2 * ∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) + ‖∫ s in (0 : ℝ)..t, g s‖ ^ 2 / 2) =
        (∫ s in (0 : ℝ)..t, ‖v s‖ ^ 2) + c⁻¹ * ‖∫ s in (0 : ℝ)..t, g s‖ ^ 2 by
      field_simp [hc_pos.ne'],
    show (2 / c) * (t * (‖de0‖ ^ 2 / (2 * c))) = t / c ^ 2 * ‖de0‖ ^ 2 by
      field_simp [hc_pos.ne']] at hmul
  exact hmul

/-- **Visintin–Oleinik Weak-Solution Uniqueness**: if two `StefanEnthalpySolution`s share the
same initial enthalpy `sol₁.enthalpyLp 0 = sol₂.enthalpyLp 0`, then their enthalpy and temperature
fields agree identically at every `t ∈ [0, T]`. -/
theorem StefanEnthalpySolution.uniqueness {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c₁ c₂ L T : ℝ} {Ω : Opens E} (sol₁ sol₂ : StefanEnthalpySolution c₁ c₂ L T Ω)
    (hinit : sol₁.enthalpyLp 0 = sol₂.enthalpyLp 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    sol₁.enthalpyLp t = sol₂.enthalpyLp t ∧ sol₁.tempW12Zero t = sol₂.tempW12Zero t := by
  have hstab := sol₁.temp_l2_stability sol₂ ht
  rw [hinit, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hstab
  have hc_pos : 0 < min c₁ c₂ := lt_min sol₁.cap_pos_liquid sol₁.cap_pos_solid
  set dθ : ℝ → TauCeti.W1p0 volume Ω 2 := fun s ↦ sol₁.tempW12Zero s - sol₂.tempW12Zero s
  have hv_int : 0 ≤ ∫ s in (0 : ℝ)..t, ‖TauCeti.W1p.value (dθ s : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hG_nn : 0 ≤ (min c₁ c₂)⁻¹ *
      ‖∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient (dθ s : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hc_pos.le) (sq_nonneg _)
  have hG0 : ∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient (dθ s : TauCeti.W1p volume Ω 2) = 0 := by
    have hle : (min c₁ c₂)⁻¹ *
        ‖∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient (dθ s : TauCeti.W1p volume Ω 2)‖ ^ 2 = 0 :=
      le_antisymm (by linarith) hG_nn
    exact (mul_eq_zero.mp hle).elim (fun h ↦ absurd h (inv_ne_zero hc_pos.ne'))
      (fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  obtain ⟨_, _, _, hvar, _⟩ := stefan_energy_identity sol₁ sol₂
  have hde_orth : ∀ u : TauCeti.W1p0 volume Ω 2,
      ⟪sol₁.enthalpyLp t - sol₂.enthalpyLp t, TauCeti.W1p0.valueL u⟫_ℝ = 0 := fun u ↦ by
    have hv := hvar t ht u; dsimp only at hv
    rw [hinit, sub_self, sub_zero, hG0, inner_zero_left, add_zero,
      ← TauCeti.W1p0.valueL_apply] at hv; exact hv
  have hde_zero : sol₁.enthalpyLp t - sol₂.enthalpyLp t = 0 := by
    set de_t := sol₁.enthalpyLp t - sol₂.enthalpyLp t
    have hsub := closure_minimal (Set.range_subset_iff.mpr hde_orth)
      (isClosed_eq (innerSL ℝ de_t).continuous continuous_const)
    rw [TauCeti.W1p0.denseRange_valueL_two.closure_eq] at hsub
    have hself := hsub (Set.mem_univ de_t)
    change ⟪de_t, de_t⟫_ℝ = 0 at hself
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
  have he_eq : sol₁.enthalpyLp t = sol₂.enthalpyLp t := sub_eq_zero.mp hde_zero
  refine ⟨he_eq, Subtype.ext <| TauCeti.W1p.ext_value <| Lp.ext ?_⟩
  filter_upwards [sol₁.in_graph t ht, sol₂.in_graph t ht,
    show ⇑(sol₁.enthalpyLp t) =ᵐ[volume.restrict (Ω : Set E)] ⇑(sol₂.enthalpyLp t) by
      rw [he_eq]] with x h1 h2 heq
  have hco := (stefanEnthalpyGraph_coercive sol₁.cap_pos_liquid sol₁.cap_pos_solid
    sol₁.latent_nonneg h1 h2).1
  rw [heq, sub_self, abs_zero] at hco
  by_contra hne; have habs := abs_pos.mpr (sub_ne_zero.mpr hne); nlinarith

/-- Planar Muskat contour slope-difference kernel
`M(f)(x, α) = (f(x) - f(x - α)) / (α² + (f(x) - f(x - α))²)`. -/
@[expose] def muskatContourKernel (f : ℝ → ℝ) (x α : ℝ) : ℝ :=
  (f x - f (x - α)) / (α ^ 2 + (f x - f (x - α)) ^ 2)

/-- The Muskat contour kernel vanishes identically on constant interfaces. -/
@[simp] theorem muskatContourKernel_const (c x α : ℝ) :
    muskatContourKernel (fun _ ↦ c) x α = 0 := by simp [muskatContourKernel]

/-- **Córdoba–Gancedo Maximum-Principle Positivity**: at any global maximum `x₀` of a graphical
Muskat interface `f`, `muskatContourKernel f x₀ α ≥ 0` for every shift `α ∈ ℝ`. -/
theorem muskatContourKernel_nonneg_of_forall_le {f : ℝ → ℝ} {x₀ : ℝ}
    (hmax : ∀ y, f y ≤ f x₀) (α : ℝ) : 0 ≤ muskatContourKernel f x₀ α :=
  div_nonneg (sub_nonneg.mpr (hmax (x₀ - α))) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Combined structural theorem for Alt–Caffarelli Sobolev truncation, half-space linear growth,
and two-phase Stefan `L²` temperature stability and uniqueness. -/
theorem alt_caffarelli_clamping_growth_and_stefan_stability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Q M : ℝ} (hQ : 0 < Q) (hM : 0 ≤ M) {e : E} (he : ‖e‖ = 1)
    {Ω : Opens E} (hfin : volume (Ω : Set E) < (⊤ : ℝ≥0∞))
    (u₀ : TauCeti.W1p volume Ω 2)
    {c₁ c₂ L T : ℝ} (sol₁ sol₂ : StefanEnthalpySolution c₁ c₂ L T Ω) :
    let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.mpr hfin.ne
    ((∀ᵐ x ∂volume.restrict (Ω : Set E),
        TauCeti.W1p.value (clampZeroTopW12 volume Ω M u₀) x ∈ Icc 0 M) ∧
      altCaffarelliFunctional volume Q Ω (clampZeroTopW12 volume Ω M u₀) ≤
        altCaffarelliFunctional volume Q Ω u₀) ∧
    (∀ x : E, halfSpaceBernoulliProfile Q e x ≤
      Q * Metric.infDist x {y : E | halfSpaceBernoulliProfile Q e y = 0}) ∧
    (∀ t ∈ Icc 0 T,
      ∫ s in (0 : ℝ)..t, ‖TauCeti.W1p.value
          ((sol₁.tempW12Zero s - sol₂.tempW12Zero s : TauCeti.W1p0 volume Ω 2) :
            TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        t / (min c₁ c₂) ^ 2 * ‖sol₁.enthalpyLp 0 - sol₂.enthalpyLp 0‖ ^ 2) := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) := isFiniteMeasure_restrict.mpr hfin.ne
  refine ⟨⟨clampZeroTopW12_mem_Icc_ae volume Ω hM u₀,
      altCaffarelliFunctional_clampZeroTop_le volume u₀⟩,
    (halfSpaceBernoulliProfile_properties hQ he).2.2.2.2, fun t ht ↦ ?_⟩
  linarith [sol₁.temp_l2_stability sol₂ ht, mul_nonneg (inv_nonneg.mpr
      (lt_min sol₁.cap_pos_liquid sol₁.cap_pos_solid).le)
    (sq_nonneg ‖∫ s in (0 : ℝ)..t, TauCeti.W1p.gradient ((sol₁.tempW12Zero s -
      sol₂.tempW12Zero s : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)‖)]

end StefanAndMuskat

/-! ### 3. Alt–Caffarelli Flatness-Implies-`C^{1,α}` Free-Boundary Regularity Pillar -/

section AltCaffarelliRegularity

/-- **Alt–Caffarelli Lipschitz Regularity and Finite-Perimeter Free Boundary**
(Alt and Caffarelli 1981, *J. Reine Angew. Math.* **325**, 105–144, Theorems 3.2 and 4.5):
every local minimizer `u` of `J_Q` on `B_R(0) ⊆ E` (`dim E ≥ 2`) is Lipschitz on `closedBall 0 r`
(`0 < r < R`), its positivity set `{x ∈ B_R(0) | 0 < u x}` has finite Caccioppoli perimeter on
`B_r(0)`, and the singular set `(∂{u > 0} ∩ B_r(0)) \ ∂*{u > 0}` has `(dim E - 1)`-dimensional
Euclidean Hausdorff measure zero. -/
megatheorem alt_caffarelli_lipschitz_and_perimeter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ finrank ℝ E) {Q R r : ℝ} (hr : 0 < r) (hrR : r < R) {u : E → ℝ}
    (hu : IsAltCaffarelliMinimizer Q (ball 0 R) u) :
    (∃ K : ℝ≥0, LipschitzOnWith K u (closedBall 0 r)) ∧
      PaperLib.MeasureTheory.HasFinitePerimeterOn volume ⟨ball 0 r, isOpen_ball⟩
        {x ∈ ball (0 : E) R | 0 < u x} ∧
      μHE[finrank ℝ E - 1]
        ((frontier {x ∈ ball (0 : E) R | 0 < u x} ∩ ball 0 r) \
          TauCeti.reducedBoundary volume ⟨ball 0 r, isOpen_ball⟩
            {x ∈ ball (0 : E) R | 0 < u x}) = 0

/-- **Alt–Caffarelli Flatness-Implies-`C^{1,α}` Reduced Free-Boundary Theorem**
(Alt and Caffarelli 1981, *J. Reine Angew. Math.* **325**, 105–144, Theorem 8.1):
at every reduced-boundary point `x₀ ∈ ∂*{u > 0} ∩ B_r(0)` of a local minimizer `u` of `J_Q` on
`B_R(0) ⊆ E` (`dim E ≥ 2`, `0 < r < R`), the interior gradient norm tends to `Q` and `{u > 0}` is
locally a `C^{1,α}` epigraph over the tangent hyperplane at `x₀`. -/
megatheorem alt_caffarelli_flat_free_boundary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ finrank ℝ E) {Q R r : ℝ} (hr : 0 < r) (hrR : r < R) {u : E → ℝ}
    (hu : IsAltCaffarelliMinimizer Q (ball 0 R) u)
    {x₀ : E} (hx₀ : x₀ ∈ TauCeti.reducedBoundary volume ⟨ball 0 r, isOpen_ball⟩
      {x ∈ ball (0 : E) R | 0 < u x}) :
    Tendsto (fun x ↦ ‖∇ u x‖) (𝓝[{x ∈ ball (0 : E) R | 0 < u x}] x₀) (𝓝 Q) ∧
      ∃ ρ ∈ Ioo 0 (r - ‖x₀‖), ∃ α ∈ Ioo (0 : ℝ≥0) 1, ∃ (Cg : ℝ≥0) (ν : E) (g : E → ℝ),
        ‖ν‖ = 1 ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧ ∇ g 0 = 0 ∧
          HolderOnWith Cg α (∇ g) (closedBall 0 ρ) ∧
          {x ∈ ball x₀ ρ | 0 < u x} =
            {x ∈ ball x₀ ρ | g ((x - x₀) - ⟪x - x₀, ν⟫_ℝ • ν) < ⟪x - x₀, ν⟫_ℝ}

/-- Every Alt–Caffarelli minimizer on `B_R(0)` (`dim E ≥ 2`) is continuous on `closedBall 0 r`,
its full topological free boundary inside `B_r(0)` has finite `ℋ^{n-1}` measure equal to the
distributional perimeter of `{u > 0}` on `B_r(0)`, and `‖∇ u‖ → Q` at every reduced-boundary point
in `B_r(0)`. -/
@[megatheorem_corollary]
theorem alt_caffarelli_free_boundary_hausdorff_finite {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ finrank ℝ E) {Q R r : ℝ} (hr : 0 < r) (hrR : r < R) {u : E → ℝ}
    (hu : IsAltCaffarelliMinimizer Q (ball 0 R) u) :
    ContinuousOn u (closedBall 0 r) ∧
      μHE[finrank ℝ E - 1] (frontier {x ∈ ball (0 : E) R | 0 < u x} ∩ ball 0 r) =
        TauCeti.perimeter volume ⟨ball 0 r, isOpen_ball⟩ {x ∈ ball (0 : E) R | 0 < u x} ∧
      μHE[finrank ℝ E - 1] (frontier {x ∈ ball (0 : E) R | 0 < u x} ∩ ball 0 r) < (⊤ : ℝ≥0∞) ∧
      ∀ x₀ ∈ TauCeti.reducedBoundary volume ⟨ball 0 r, isOpen_ball⟩
          {x ∈ ball (0 : E) R | 0 < u x},
        Tendsto (fun x ↦ ‖∇ u x‖) (𝓝[{x ∈ ball (0 : E) R | 0 < u x}] x₀) (𝓝 Q) := by
  obtain ⟨⟨K, hlip⟩, hper, hsing0⟩ := alt_caffarelli_lipschitz_and_perimeter hdim hr hrR hu
  let Ω_r : Opens E := ⟨ball 0 r, isOpen_ball⟩; set P : Set E := {x ∈ ball (0 : E) R | 0 < u x}
  set RB := TauCeti.reducedBoundary volume Ω_r P; set FB := frontier P ∩ ball 0 r
  have hRB_sub : RB ⊆ FB := fun x hx ↦
    ⟨TauCeti.reducedBoundary_subset_frontier hx, TauCeti.reducedBoundary_subset hx⟩
  have hFB_eq : μHE[finrank ℝ E - 1] FB = μHE[finrank ℝ E - 1] RB := by
    apply le_antisymm _ (measure_mono hRB_sub)
    calc μHE[finrank ℝ E - 1] FB
        ≤ μHE[finrank ℝ E - 1] (RB ∪ (FB \ RB)) :=
          measure_mono fun x hx ↦ (em (x ∈ RB)).imp_right fun h ↦ ⟨hx, h⟩
      _ ≤ μHE[finrank ℝ E - 1] RB + μHE[finrank ℝ E - 1] (FB \ RB) := measure_union_le _ _
      _ = μHE[finrank ℝ E - 1] RB := by rw [hsing0, add_zero]
  rw [hFB_eq, ← hper.euclideanHausdorffMeasure_reducedBoundary_eq]
  exact ⟨hlip.continuousOn, rfl, hper.perimeter_lt_top,
    fun x₀ hx₀ ↦ (alt_caffarelli_flat_free_boundary hdim hr hrR hu hx₀).1⟩

/-- Sharpness of uniform `Q` boundedness for Lipschitz estimates: along the family of half-space
Bernoulli solutions `u_Q(x) = Q * max ⟪x, e⟫ 0`, no fixed Lipschitz constant `K` can bound `u_Q`
on `closedBall 0 r` (`r > 0`) as `Q → ∞`. -/
theorem not_uniform_lipschitz_halfSpaceBernoulli_unbounded_weight {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (K : ℝ≥0) :
    ∃ Q : ℝ, 0 < Q ∧
      ¬LipschitzOnWith K (halfSpaceBernoulliProfile Q e) (closedBall 0 r) := by
  refine ⟨(K : ℝ) + 1, by positivity, fun hlip ↦ ?_⟩; set x : E := (r / 2) • e
  have hx_mem : x ∈ closedBall (0 : E) r := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hr).le, he, mul_one]
    linarith
  have h0_mem : (0 : E) ∈ closedBall (0 : E) r := mem_closedBall_self hr.le
  have hed := hlip hx_mem h0_mem; rw [edist_dist, edist_dist] at hed
  have hux : halfSpaceBernoulliProfile ((K : ℝ) + 1) e x = ((K : ℝ) + 1) * (r / 2) := by
    dsimp only [halfSpaceBernoulliProfile, x]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      max_eq_left (half_pos hr).le]
  have hu0 : halfSpaceBernoulliProfile ((K : ℝ) + 1) e 0 = 0 := by
    simp [halfSpaceBernoulliProfile]
  have hdx : dist x (0 : E) = r / 2 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hr).le, he, mul_one]
  rw [hux, hu0, Real.dist_eq, sub_zero,
    abs_of_pos (mul_pos (by positivity) (half_pos hr)), hdx,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg] at hed
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg (half_pos hr).le)).mp hed
  nlinarith [half_pos hr]

/-- **Half-Space Bernoulli Regularity and Finite-Perimeter Free Boundary** (under standard Lean
axioms): for any `Q > 0`, `0 < r < R`, and unit vector `e : E`, the half-space Bernoulli profile
`u = halfSpaceBernoulliProfile Q e` satisfies `IsAltCaffarelliMinimizer Q (ball 0 R) u`,
`Q`-Lipschitz continuity on `closedBall 0 r`, finite Caccioppoli perimeter of
`P = {x ∈ B_R | 0 < u x}` on `B_r`, `ℋ^{n-1}`-nullity of `(frontier P ∩ B_r) \ ∂* P`, and
nonempty reduced free boundary `TauCeti.reducedBoundary volume ⟨ball 0 r, isOpen_ball⟩ P`. -/
theorem halfSpaceBernoulliProfile_regularity_and_perimeter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Q R r : ℝ} (hQ : 0 < Q) (hr : 0 < r) (hrR : r < R) {e : E} (he : ‖e‖ = 1) :
    let u := halfSpaceBernoulliProfile Q e
    let P : Set E := {x ∈ ball (0 : E) R | 0 < u x}
    let Ω_r : Opens E := ⟨ball 0 r, isOpen_ball⟩
    IsAltCaffarelliMinimizer Q (ball 0 R) u ∧
      LipschitzOnWith ⟨Q, hQ.le⟩ u (closedBall 0 r) ∧
      PaperLib.MeasureTheory.HasFinitePerimeterOn volume Ω_r P ∧
      μHE[finrank ℝ E - 1]
        ((frontier P ∩ ball 0 r) \ TauCeti.reducedBoundary volume Ω_r P) = 0 ∧
      (TauCeti.reducedBoundary volume Ω_r P).Nonempty := by
  intro u P Ω_r
  have hmin := isAltCaffarelliMinimizer_halfSpaceBernoulliProfile hQ he
    (isOpen_ball (x := (0 : E)) (ε := R))
  have hlip : LipschitzOnWith ⟨Q, hQ.le⟩ u (closedBall 0 r) :=
    (halfSpaceBernoulliProfile_properties hQ he).2.1.lipschitzOnWith
  have hpos_iff : ∀ x : E, 0 < u x ↔ 0 < ⟪x, e⟫_ℝ := fun x ↦ by
    refine ⟨fun h ↦ by_contra fun hle ↦ by
      have hm := pos_of_mul_pos_right h hQ.le; simp [max_eq_right (not_lt.mp hle)] at hm,
      fun hx ↦ by simp [u, halfSpaceBernoulliProfile, max_eq_left hx.le, mul_pos hQ hx]⟩
  set H : Set E := {x : E | ⟪x, -e⟫_ℝ < 0}
  have hinter : P ∩ (Ω_r : Set E) = H ∩ (Ω_r : Set E) := by
    ext x; simp only [P, H, Ω_r, Set.mem_inter_iff, Set.mem_ofPred_eq, Opens.coe_mk, mem_ball,
      dist_zero_right, hpos_iff, inner_neg_right, Left.neg_neg_iff]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2.trans hrR, h1⟩, h2⟩⟩
  have hper_eq := TauCeti.perimeter_congr_of_inter_eq (μ := volume) hinter
  have he_neg : ‖-e‖ = 1 := by simp [he]
  have hper_val : TauCeti.perimeter volume Ω_r P =
      ENNReal.ofReal r ^ (finrank ℝ E - 1) *
        volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) := by
    rw [hper_eq, show H = {y : E | ⟪y, -e⟫_ℝ < ⟪(0 : E), -e⟫_ℝ} by simp [H]]
    exact TauCeti.perimeter_ball_setOf_inner_lt he_neg 0 hr
  have hper_pos : 0 < TauCeti.perimeter volume Ω_r P := by
    rw [hper_val]
    exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) zero_lt_one).ne'
  have hper_lt_top : TauCeti.perimeter volume Ω_r P < ⊤ := by
    rw [hper_val]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
  have hper : PaperLib.MeasureTheory.HasFinitePerimeterOn volume Ω_r P :=
    PaperLib.MeasureTheory.hasFinitePerimeterOn_iff.mpr
    ⟨(hmin.continuousOn_sol.isOpen_inter_preimage (isOpen_ball (x := (0 : E)) (ε := R))
      isOpen_Ioi).measurableSet.nullMeasurableSet, hper_lt_top⟩
  have hRB_eq_per := hper.euclideanHausdorffMeasure_reducedBoundary_eq
  have hRB_ne : (TauCeti.reducedBoundary volume Ω_r P).Nonempty := by_contra fun he' ↦ by
    rw [Set.not_nonempty_iff_eq_empty.mp he', measure_empty] at hRB_eq_per
    exact hper_pos.ne hRB_eq_per.symm
  have hFB_sub : frontier P ∩ ball 0 r ⊆ (Ω_r : Set E) ∩ {x : E | ⟪x, -e⟫_ℝ = 0} := by
    rintro x ⟨hx_fr, hx_ball⟩; refine ⟨hx_ball, ?_⟩
    have hxe_zero : ⟪x, e⟫_ℝ = 0 := by
      rcases lt_trichotomy ⟪x, e⟫_ℝ 0 with hneg | hz | hpos
      · obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hx_fr.1 _
          (isOpen_lt (continuous_id.inner continuous_const) continuous_const) hneg
        exact False.elim ((not_lt.mpr ((hpos_iff y).mp hy2.2).le) hy1)
      · exact hz
      · have hopen_pos : IsOpen (ball (0 : E) r ∩ {y : E | 0 < ⟪y, e⟫_ℝ}) :=
          isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
        have hsub_P : ball (0 : E) r ∩ {y : E | 0 < ⟪y, e⟫_ℝ} ⊆ P := fun y ⟨hy_r, hy_e⟩ ↦
          ⟨lt_trans hy_r hrR, (hpos_iff y).mpr hy_e⟩
        exact False.elim (hx_fr.2 (mem_interior.mpr ⟨_, hsub_P, hopen_pos, hx_ball, hpos⟩))
    simp [inner_neg_right, hxe_zero]
  have hRB_sub : TauCeti.reducedBoundary volume Ω_r P ⊆ frontier P ∩ ball 0 r := fun x hx ↦
    ⟨TauCeti.reducedBoundary_subset_frontier hx, TauCeti.reducedBoundary_subset hx⟩
  have hFB_eq : μHE[finrank ℝ E - 1] (frontier P ∩ ball 0 r) =
      μHE[finrank ℝ E - 1] (TauCeti.reducedBoundary volume Ω_r P) :=
    le_antisymm ((measure_mono hFB_sub).trans_eq <| by
      rw [← hRB_eq_per, hper_eq]; exact (TauCeti.perimeter_setOf_inner_lt he_neg 0 Ω_r).symm)
      (measure_mono hRB_sub)
  have hsing0 : μHE[finrank ℝ E - 1]
      ((frontier P ∩ ball 0 r) \ TauCeti.reducedBoundary volume Ω_r P) = 0 := by
    rw [measure_sdiff hRB_sub TauCeti.measurableSet_reducedBoundary.nullMeasurableSet
      (by rw [← hRB_eq_per]; exact hper_lt_top.ne), hFB_eq, tsub_self]
  exact ⟨hmin, hlip, hper, hsing0, hRB_ne⟩

private theorem alt_caffarelli_halfSpaceBernoulli_finTwo_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e : E := EuclideanSpace.single 0 1
    let u := halfSpaceBernoulliProfile 1 e
    let P : Set E := {x ∈ ball (0 : E) 2 | 0 < u x}
    let Ω_r : Opens E := ⟨ball 0 1, isOpen_ball⟩
    2 ≤ finrank ℝ E ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      IsAltCaffarelliMinimizer 1 (ball (0 : E) 2) u ∧
      (TauCeti.reducedBoundary volume Ω_r P).Nonempty := by
  intro E e u P Ω_r; have hdim : 2 ≤ finrank ℝ E := by simp [E]
  have he : ‖e‖ = 1 := by dsimp only [e, EuclideanSpace.single]; rw [PiLp.norm_single, norm_one]
  obtain ⟨hmin, _, _, _, hRB⟩ :=
    halfSpaceBernoulliProfile_regularity_and_perimeter zero_lt_one zero_lt_one one_lt_two he
  exact ⟨hdim, zero_lt_one, one_lt_two, hmin, hRB⟩

end AltCaffarelliRegularity

/-! ### 4. Non-Degenerate Witness: Neumann Self-Similar Planar Stefan Melting Front -/

section NeumannStefanWitness

/-- Transcendental Neumann–Stefan function `f(λ) = λ exp(λ²) erf(λ)` governing self-similar planar
melting fronts `s(t) = 2 λ √t`. -/
@[expose] def neumannStefanRootFn (lam : ℝ) : ℝ := lam * Real.exp (lam ^ 2) * TauCeti.Real.erf lam

/-- Self-similar planar Stefan melting front position `s(t) = 2 λ √t`. -/
@[expose] def neumannStefanFront (lam t : ℝ) : ℝ := 2 * lam * Real.sqrt t

/-- Self-similar planar Stefan temperature profile
`θ(x, t) = θ₀ max(1 - erf(x / (2 √t)) / erf(λ), 0)` on `x ≥ 0, t > 0`. -/
@[expose] def neumannStefanTemp (θ₀ lam x t : ℝ) : ℝ :=
  θ₀ * max (1 - TauCeti.Real.erf (x / (2 * Real.sqrt t)) / TauCeti.Real.erf lam) 0

@[simp] theorem neumannStefanRootFn_zero : neumannStefanRootFn 0 = 0 := by
  simp [neumannStefanRootFn]

@[simp] theorem neumannStefanFront_zero_right (lam : ℝ) : neumannStefanFront lam 0 = 0 := by
  simp [neumannStefanFront]

private lemma hasDerivAt_neumannStefanRootFn (lam : ℝ) :
    HasDerivAt neumannStefanRootFn ((1 + 2 * lam ^ 2) * Real.exp (lam ^ 2) * TauCeti.Real.erf lam +
      2 / Real.sqrt Real.pi * lam) lam := by
  have hd_sq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * lam) lam := by simpa using hasDerivAt_pow 2 lam
  have hd_prod1 : HasDerivAt (fun s : ℝ ↦ s * Real.exp (s ^ 2))
      (1 * Real.exp (lam ^ 2) + lam * (Real.exp (lam ^ 2) * (2 * lam))) lam :=
    (hasDerivAt_id lam).mul hd_sq.exp
  refine (hd_prod1.mul (TauCeti.Real.hasDerivAt_erf lam)).congr_deriv ?_
  have hexp_cancel : Real.exp (lam ^ 2) * Real.exp (-lam ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (2 / Real.sqrt Real.pi * lam) * hexp_cancel

private lemma strictMonoOn_neumannStefanRootFn : StrictMonoOn neumannStefanRootFn (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((continuous_id.mul (Real.continuous_exp.comp (continuous_pow 2))).mul
      TauCeti.Real.continuous_erf).continuousOn fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx; rw [(hasDerivAt_neumannStefanRootFn x).deriv]
  have herf : 0 < TauCeti.Real.erf x := TauCeti.Real.erf_pos hx
  positivity

/-- **Neumann Self-Similar Planar Stefan Melting Front**: for every wall temperature `θ₀ > 0`
and latent heat `L > 0`, the transcendental equation `λ exp(λ²) erf(λ) = θ₀ / (L √π)` admits a
unique positive root `λ > 0`, and the resulting similarity solution `(s(t), θ(x, t))` satisfies
`θ(0, t) = θ₀`, `θ(s(t), t) = 0`, `θ > 0` on `[0, s(t))`, the 1D heat equation `∂_t θ = ∂_x² θ`
on `(0, s(t))`, and the Rankine–Hugoniot Stefan condition `ṡ(t) = -L⁻¹ ∂_x⁻ θ(s(t), t)`. -/
theorem neumann_stefan_similarity {θ₀ L : ℝ} (hθ₀ : 0 < θ₀) (hL : 0 < L) :
    (∃! lam : ℝ, 0 < lam ∧ neumannStefanRootFn lam = θ₀ / (L * Real.sqrt Real.pi)) ∧
      ∀ lam : ℝ, 0 < lam → neumannStefanRootFn lam = θ₀ / (L * Real.sqrt Real.pi) →
        ∀ t : ℝ, 0 < t →
          neumannStefanTemp θ₀ lam 0 t = θ₀ ∧
          (∀ x ≥ neumannStefanFront lam t, neumannStefanTemp θ₀ lam x t = 0) ∧
          (∀ x ∈ Ico 0 (neumannStefanFront lam t), 0 < neumannStefanTemp θ₀ lam x t) ∧
          (∀ x ∈ Ioo 0 (neumannStefanFront lam t),
            HasDerivAt (fun τ ↦ neumannStefanTemp θ₀ lam x τ)
              (deriv (deriv (fun y ↦ neumannStefanTemp θ₀ lam y t)) x) t) ∧
          HasDerivAt (neumannStefanFront lam) (lam / Real.sqrt t) t ∧
          HasDerivWithinAt (fun y ↦ neumannStefanTemp θ₀ lam y t)
            (-L * (lam / Real.sqrt t)) (Iic (neumannStefanFront lam t))
            (neumannStefanFront lam t) := by
  refine ⟨?_, ?_⟩
  · set target : ℝ := θ₀ / (L * Real.sqrt Real.pi)
    have htarget_pos : 0 < target := by dsimp only [target]; positivity
    have herf1_pos := TauCeti.Real.erf_pos zero_lt_one
    set B := max 1 (target / TauCeti.Real.erf 1); have hB_ge1 : 1 ≤ B := le_max_left _ _
    have hB_pos := lt_of_lt_of_le zero_lt_one hB_ge1
    have hfB_ge : target ≤ neumannStefanRootFn B := by
      have hexp := Real.one_le_exp (sq_nonneg B)
      have herf_ge := TauCeti.Real.strictMono_erf.monotone hB_ge1
      have h1 : target ≤ B * TauCeti.Real.erf 1 := (div_le_iff₀ herf1_pos).mp (le_max_right _ _)
      have h2 : B * TauCeti.Real.erf 1 ≤ B * (1 * TauCeti.Real.erf B) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp
        (le_trans herf1_pos.le herf_ge)) hB_pos.le
      dsimp only [neumannStefanRootFn]; linarith
    have hcont : ContinuousOn neumannStefanRootFn (Icc 0 B) :=
      ((continuous_id.mul (Real.continuous_exp.comp (continuous_pow 2))).mul
        TauCeti.Real.continuous_erf).continuousOn
    obtain ⟨lam, hlam_Icc, hlam_eq⟩ :=
      intermediate_value_Icc hB_pos.le hcont ⟨by simp [htarget_pos.le], hfB_ge⟩
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_Icc.1 fun h0 ↦ by
      rw [← h0, neumannStefanRootFn_zero] at hlam_eq; linarith
    exact ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun μ ⟨hμ_pos, hμ_eq⟩ ↦
      strictMonoOn_neumannStefanRootFn.injOn hμ_pos.le hlam_pos.le (hμ_eq.trans hlam_eq.symm)⟩
  · intro lam hlam hroot t ht
    have hsqt_pos := Real.sqrt_pos.mpr ht; have herf_lam_pos := TauCeti.Real.erf_pos hlam
    refine ⟨by simp [neumannStefanTemp], ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hquot : lam ≤ x / (2 * Real.sqrt t) := by
        rw [le_div_iff₀ (by positivity)]; dsimp only [neumannStefanFront] at hx; linarith
      have hnp : 1 - TauCeti.Real.erf (x / (2 * Real.sqrt t)) / TauCeti.Real.erf lam ≤ 0 :=
        sub_nonpos.mpr ((one_le_div herf_lam_pos).mpr (TauCeti.Real.strictMono_erf.monotone hquot))
      simp [neumannStefanTemp, max_eq_right hnp]
    · rintro x ⟨_, hx_lt⟩
      have hquot : x / (2 * Real.sqrt t) < lam := by
        rw [div_lt_iff₀ (by positivity)]; dsimp only [neumannStefanFront] at hx_lt; linarith
      have hpos : 0 < 1 - TauCeti.Real.erf (x / (2 * Real.sqrt t)) / TauCeti.Real.erf lam :=
        sub_pos.mpr ((div_lt_one herf_lam_pos).mpr (TauCeti.Real.strictMono_erf hquot))
      rw [neumannStefanTemp, max_eq_left hpos.le]; exact mul_pos hθ₀ hpos
    · rintro x ⟨_, hx_lt⟩
      set A := θ₀ / TauCeti.Real.erf lam; set C := 2 / Real.sqrt Real.pi
      set g : ℝ → ℝ → ℝ := fun y τ ↦ θ₀ - A * TauCeti.Real.erf (y / (2 * Real.sqrt τ))
      have h_open_liq : ∀ {y τ : ℝ}, 0 < τ → y < neumannStefanFront lam τ →
          neumannStefanTemp θ₀ lam y τ = g y τ := fun {y τ} hτ hy ↦ by
        have hq : y / (2 * Real.sqrt τ) < lam := by
          rw [div_lt_iff₀ (by positivity)]; dsimp only [neumannStefanFront] at hy; linarith
        have hlt1 := (div_lt_one herf_lam_pos).mpr (TauCeti.Real.strictMono_erf hq)
        rw [neumannStefanTemp, max_eq_left (sub_pos.mpr hlt1).le]; dsimp only [g, A]; ring
      have hlin : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ w / (2 * Real.sqrt t))
          (1 / (2 * Real.sqrt t)) z := fun z ↦ by
        simpa [div_eq_mul_inv] using (hasDerivAt_id z).div_const (2 * Real.sqrt t)
      have hd1_g : ∀ y : ℝ, HasDerivAt (fun z ↦ g z t)
          (-(A * C / (2 * Real.sqrt t)) * Real.exp (-(y / (2 * Real.sqrt t)) ^ 2)) y := fun y ↦ by
        have herf_y := (TauCeti.Real.hasDerivAt_erf (y / (2 * Real.sqrt t))).comp y (hlin y)
        refine ((hasDerivAt_const y θ₀).sub (herf_y.const_mul A)).congr_deriv ?_
        dsimp only [C]; ring
      have hd1_eq_nhd : deriv (fun z ↦ neumannStefanTemp θ₀ lam z t) =ᶠ[𝓝 x]
          fun z ↦ -(A * C / (2 * Real.sqrt t)) * Real.exp (-(z / (2 * Real.sqrt t)) ^ 2) := by
        filter_upwards [Iio_mem_nhds hx_lt] with y hy
        have hev_y : (fun z ↦ neumannStefanTemp θ₀ lam z t) =ᶠ[𝓝 y] fun z ↦ g z t :=
          Filter.eventually_of_mem (Iio_mem_nhds hy) fun _ hz ↦ h_open_liq ht hz
        rw [hev_y.deriv_eq, (hd1_g y).deriv]
      have hd2_x : deriv (deriv (fun z ↦ neumannStefanTemp θ₀ lam z t)) x =
          A * C * x / (4 * t * Real.sqrt t) * Real.exp (-(x / (2 * Real.sqrt t)) ^ 2) := by
        rw [hd1_eq_nhd.deriv_eq]
        have hexp_arg : HasDerivAt (fun z : ℝ ↦ -(z / (2 * Real.sqrt t)) ^ 2)
            (-(2 * (x / (2 * Real.sqrt t)) * (1 / (2 * Real.sqrt t)))) x :=
          (((hlin x).pow 2).neg).congr_deriv (by ring)
        rw [((hexp_arg.exp).const_mul (-(A * C / (2 * Real.sqrt t)))).deriv]
        field_simp [hsqt_pos.ne', ht.ne']; rw [Real.sq_sqrt ht.le]; ring
      have hev_t : (fun τ ↦ neumannStefanTemp θ₀ lam x τ) =ᶠ[𝓝 t] fun τ ↦ g x τ := by
        have hcont_s : ContinuousAt (fun τ ↦ 2 * lam * Real.sqrt τ) t := by fun_prop
        filter_upwards [Ioi_mem_nhds ht, hcont_s.eventually (lt_mem_nhds hx_lt)] with τ hτ hlt_τ
        exact h_open_liq hτ hlt_τ
      have hdt_quot : HasDerivAt (fun τ : ℝ ↦ x / (2 * Real.sqrt τ))
          (-(x / (4 * t * Real.sqrt t))) t := by
        have hd_denom : HasDerivAt (fun τ : ℝ ↦ 2 * Real.sqrt τ) (1 / Real.sqrt t) t :=
          ((Real.hasDerivAt_sqrt ht.ne').const_mul 2).congr_deriv (by field_simp [hsqt_pos.ne'])
        refine ((hasDerivAt_const t x).div hd_denom (by positivity)).congr_deriv ?_
        field_simp [hsqt_pos.ne', ht.ne']; rw [Real.sq_sqrt ht.le]; ring
      have hdt_g : HasDerivAt (fun τ ↦ g x τ)
          (A * C * x / (4 * t * Real.sqrt t) * Real.exp (-(x / (2 * Real.sqrt t)) ^ 2)) t := by
        have herf_t := (TauCeti.Real.hasDerivAt_erf (x / (2 * Real.sqrt t))).comp t hdt_quot
        refine ((hasDerivAt_const t θ₀).sub (herf_t.const_mul A)).congr_deriv ?_
        dsimp only [C]; ring
      rw [hd2_x]; exact hdt_g.congr_of_eventuallyEq hev_t
    · change HasDerivAt (fun τ ↦ 2 * lam * Real.sqrt τ) (lam / Real.sqrt t) t
      exact ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * lam)).congr_deriv
        (by field_simp [hsqt_pos.ne'])
    · set s := neumannStefanFront lam t; set A := θ₀ / TauCeti.Real.erf lam
      set g : ℝ → ℝ := fun y ↦ θ₀ - A * TauCeti.Real.erf (y / (2 * Real.sqrt t))
      have heq_Iic : EqOn (fun y ↦ neumannStefanTemp θ₀ lam y t) g (Iic s) := fun y hy ↦ by
        have hquot : y / (2 * Real.sqrt t) ≤ lam := by
          rw [div_le_iff₀ (by positivity)]
          exact hy.trans_eq (by dsimp only [s, neumannStefanFront]; ring)
        have hle1 := (div_le_one herf_lam_pos).mpr (TauCeti.Real.strictMono_erf.monotone hquot)
        dsimp only [neumannStefanTemp, g, A]; rw [max_eq_left (sub_nonneg.mpr hle1)]; ring
      have hquot_s : s / (2 * Real.sqrt t) = lam := by
        dsimp only [s, neumannStefanFront]; field_simp [hsqt_pos.ne']
      have hlin_s : HasDerivAt (fun y : ℝ ↦ y / (2 * Real.sqrt t)) (1 / (2 * Real.sqrt t)) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const (2 * Real.sqrt t)
      have hg_der : HasDerivAt g (-L * (lam / Real.sqrt t)) s := by
        have herf_s := (TauCeti.Real.hasDerivAt_erf (s / (2 * Real.sqrt t))).comp s hlin_s
        refine ((hasDerivAt_const s θ₀).sub (herf_s.const_mul A)).congr_deriv ?_
        rw [hquot_s]; dsimp only [A]
        have htheta_eq : θ₀ =
            lam * Real.exp (lam ^ 2) * TauCeti.Real.erf lam * (L * Real.sqrt Real.pi) :=
          (div_eq_iff (by have := Real.pi_pos; positivity : L * Real.sqrt Real.pi ≠ 0)).mp
            hroot.symm
        have hexp_c : Real.exp (lam ^ 2) * Real.exp (-lam ^ 2) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [htheta_eq]
        field_simp [herf_lam_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hsqt_pos.ne']
        linear_combination -L * lam * hexp_c
      exact (hg_der.hasDerivWithinAt (s := Iic s)).congr heq_Iic (heq_Iic le_rfl)

end NeumannStefanWitness

end PaperLib.Analysis.PDE.AltCaffarelliStefan
