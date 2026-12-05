/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Distribution.TestFunction.CylinderHomotopy
public import TauCeti.Analysis.Distribution.TestFunction.ExtDeriv

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Prod
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Normed.Module.Alternating.Uncurry.Fin
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Real Half-Space Geometry and One-Step Bott–Tu Product Homotopy

This module develops two foundational ingredients for the compactly supported Poincaré homotopy on
Euclidean half-spaces:

1. **Real upper half-space geometry** on `EuclideanSpace ℝ (Fin (n + 1))`: the open upper
   half-space `realUpperHalfSpace n = {x | 0 < x_n}`, its closure `realClosedUpperHalfSpace n`,
   boundary hyperplane `realHalfSpaceBoundary n`, open lower half-space `realLowerHalfSpace n`,
   their topological closure/interior/frontier/convexity/unboundedness properties, and non-vacuity
   witnesses.
2. **One-step Bott–Tu fiber-integration and homotopy operators** on test differential forms over a
   product `E × ℝ`: fiber integration `fiberIntCLM`, vertical bump-wedge lift `wedgeBumpCLM`
   using a normalized smooth bump `verticalBump` supported in `(1, 2)`, and the compactly supported
   upward cylinder homotopy `productHomotopyCLM` satisfying `d (H η) + H (d η) = η - e_* (π_* η)`,
   `H (d φ) = φ` in degree `0`, `ℂ`-linearity on `ℂ`-valued forms, and preservation of support in
   `E × [0, ∞)` and `E × (0, ∞)`.

## Main declarations

* **Half-space geometry**: `Distribution.realUpperHalfSpace`,
  `Distribution.realClosedUpperHalfSpace`, `Distribution.realHalfSpaceBoundary`,
  `Distribution.realLowerHalfSpace`, `Distribution.closure_realUpperHalfSpace`,
  `Distribution.interior_realClosedUpperHalfSpace`, `Distribution.frontier_realUpperHalfSpace`,
  `Distribution.compl_realClosedUpperHalfSpace`, `Distribution.convex_realUpperHalfSpace`,
  `Distribution.not_isBounded_realUpperHalfSpace`,
  `Distribution.exists_mem_and_notMem_realUpperHalfSpace`.
* **Vertical bump**: `Distribution.verticalBump`, `Distribution.tsupport_verticalBump_subset_Ioo`,
  `Distribution.integral_verticalBump`, `Distribution.contDiff_verticalBump`,
  `Distribution.hasCompactSupport_verticalBump`.
* **Product-fiber operators & homotopy**: `Distribution.contractInlCLM`,
  `Distribution.wedgeDtLeftCLM`, `Distribution.fiberIntCLM`, `Distribution.wedgeBumpCLM`,
  `Distribution.productHomotopyCLM`, `Distribution.extDerivCLM_fiberIntCLM_add`,
  `Distribution.fiberIntCLM_extDerivCLM_zero`, `Distribution.extDerivCLM_wedgeBumpCLM`,
  `Distribution.productHomotopyCLM_extDerivCLM_zero`,
  `Distribution.extDerivCLM_productHomotopyCLM_add`,
  `Distribution.tsupport_productHomotopyCLM_subset_Ici`,
  `Distribution.tsupport_productHomotopyCLM_subset_Ioi`.
-/

public section

noncomputable section

namespace Distribution

open Set TopologicalSpace MeasureTheory Filter ContinuousAlternatingMap
open scoped Distributions Topology Interval ContDiff

/-! ### 1. Real upper half-space geometry on `EuclideanSpace ℝ (Fin (n + 1))` -/

section Geometry

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

private abbrev TestForm (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) :=
  𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] F)

private def lastCoordCLM (n : ℕ) : Euc (n + 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (Fin.last n)

@[simp]
private theorem lastCoordCLM_apply (n : ℕ) (x : Euc (n + 1)) :
    lastCoordCLM n x = x.ofLp (Fin.last n) := rfl

private theorem isOpenMap_lastCoordCLM (n : ℕ) : IsOpenMap (lastCoordCLM n) :=
  (lastCoordCLM n).isOpenMap fun t ↦
    ⟨EuclideanSpace.single (Fin.last n) t, by simp [lastCoordCLM]⟩

/-- Open upper half-space `{x ∈ ℝ^{n+1} | 0 < x_n}` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def realUpperHalfSpace (n : ℕ) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨{x | 0 < x.ofLp (Fin.last n)}, isOpen_lt continuous_const (lastCoordCLM n).continuous⟩

/-- Set-theoretic unfolding of `realUpperHalfSpace`. -/
theorem realUpperHalfSpace_def (n : ℕ) :
    (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | 0 < x.ofLp (Fin.last n)} := by rfl

/-- Closed upper half-space `{x ∈ ℝ^{n+1} | 0 ≤ x_n}` in `ℝ^{n+1}`. -/
def realClosedUpperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | 0 ≤ x.ofLp (Fin.last n)}

/-- Set-theoretic unfolding of `realClosedUpperHalfSpace`. -/
theorem realClosedUpperHalfSpace_def (n : ℕ) :
    realClosedUpperHalfSpace n = {x | 0 ≤ x.ofLp (Fin.last n)} := by rfl

/-- Boundary hyperplane `{x ∈ ℝ^{n+1} | x_n = 0}` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def realHalfSpaceBoundary (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x.ofLp (Fin.last n) = 0}

/-- Set-theoretic unfolding of `realHalfSpaceBoundary`. -/
theorem realHalfSpaceBoundary_def (n : ℕ) :
    realHalfSpaceBoundary n = {x | x.ofLp (Fin.last n) = 0} := by rfl

/-- Open lower half-space `{x ∈ ℝ^{n+1} | x_n < 0}` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def realLowerHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x.ofLp (Fin.last n) < 0}

/-- Set-theoretic unfolding of `realLowerHalfSpace`. -/
theorem realLowerHalfSpace_def (n : ℕ) :
    realLowerHalfSpace n = {x | x.ofLp (Fin.last n) < 0} := by rfl

/-- Membership criterion for `realUpperHalfSpace`. -/
@[simp, grind =]
theorem mem_realUpperHalfSpace {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ realUpperHalfSpace n ↔ 0 < x.ofLp (Fin.last n) := by rfl

/-- Membership criterion for the coercion of `realUpperHalfSpace` to a set. -/
theorem mem_coe_realUpperHalfSpace {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) ↔
      0 < x.ofLp (Fin.last n) := by rfl

/-- Membership criterion for `realClosedUpperHalfSpace`. -/
@[simp, grind =]
theorem mem_realClosedUpperHalfSpace {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ realClosedUpperHalfSpace n ↔ 0 ≤ x.ofLp (Fin.last n) := by rfl

/-- Membership criterion for `realHalfSpaceBoundary`. -/
@[simp, grind =]
theorem mem_realHalfSpaceBoundary {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ realHalfSpaceBoundary n ↔ x.ofLp (Fin.last n) = 0 := by rfl

/-- Membership criterion for `realLowerHalfSpace`. -/
@[simp, grind =]
theorem mem_realLowerHalfSpace {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ realLowerHalfSpace n ↔ x.ofLp (Fin.last n) < 0 := by rfl

/-- The open upper half-space is open. -/
theorem isOpen_realUpperHalfSpace (n : ℕ) :
    IsOpen (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (realUpperHalfSpace n).isOpen

/-- The closed upper half-space is closed. -/
theorem isClosed_realClosedUpperHalfSpace (n : ℕ) : IsClosed (realClosedUpperHalfSpace n) :=
  isClosed_le continuous_const (lastCoordCLM n).continuous

/-- The boundary hyperplane is closed. -/
theorem isClosed_realHalfSpaceBoundary (n : ℕ) : IsClosed (realHalfSpaceBoundary n) :=
  isClosed_eq (lastCoordCLM n).continuous continuous_const

/-- The open lower half-space is open. -/
theorem isOpen_realLowerHalfSpace (n : ℕ) : IsOpen (realLowerHalfSpace n) :=
  isOpen_lt (lastCoordCLM n).continuous continuous_const

/-- The open upper half-space is contained in the closed upper half-space. -/
theorem realUpperHalfSpace_subset_closedUpperHalfSpace (n : ℕ) :
    (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      realClosedUpperHalfSpace n :=
  fun _ hx ↦ le_of_lt (mem_coe_realUpperHalfSpace.mp hx)

/-- The closure of the open upper half-space is the closed upper half-space. -/
@[simp]
theorem closure_realUpperHalfSpace (n : ℕ) :
    closure (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      realClosedUpperHalfSpace n := by
  change closure (lastCoordCLM n ⁻¹' Ioi (0 : ℝ)) = lastCoordCLM n ⁻¹' Ici (0 : ℝ)
  rw [← (isOpenMap_lastCoordCLM n).preimage_closure_eq_closure_preimage
    (lastCoordCLM n).continuous, closure_Ioi]

/-- The interior of the closed upper half-space is the open upper half-space. -/
@[simp]
theorem interior_realClosedUpperHalfSpace (n : ℕ) :
    interior (realClosedUpperHalfSpace n) =
      (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  change interior (lastCoordCLM n ⁻¹' Ici (0 : ℝ)) = lastCoordCLM n ⁻¹' Ioi (0 : ℝ)
  rw [← (isOpenMap_lastCoordCLM n).preimage_interior_eq_interior_preimage
    (lastCoordCLM n).continuous, interior_Ici]

/-- The interior of the closure of the open upper half-space is the open upper half-space. -/
theorem interior_closure_realUpperHalfSpace (n : ℕ) :
    interior (closure (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [closure_realUpperHalfSpace, interior_realClosedUpperHalfSpace]

/-- The frontier of the open upper half-space is the boundary hyperplane. -/
@[simp]
theorem frontier_realUpperHalfSpace (n : ℕ) :
    frontier (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      realHalfSpaceBoundary n := by
  rw [frontier, closure_realUpperHalfSpace, (isOpen_realUpperHalfSpace n).interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_realClosedUpperHalfSpace, mem_coe_realUpperHalfSpace,
    not_lt, mem_realHalfSpaceBoundary]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The complement of the closed upper half-space is the open lower half-space. -/
@[simp]
theorem compl_realClosedUpperHalfSpace (n : ℕ) :
    (realClosedUpperHalfSpace n)ᶜ = realLowerHalfSpace n := by
  ext x
  simp [not_le]

/-- The open upper half-space is convex. -/
theorem convex_realUpperHalfSpace (n : ℕ) :
    Convex ℝ (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (convex_Ioi (0 : ℝ)).linear_preimage (lastCoordCLM n).toLinearMap

/-- The closed upper half-space is convex. -/
theorem convex_realClosedUpperHalfSpace (n : ℕ) : Convex ℝ (realClosedUpperHalfSpace n) :=
  (convex_Ici (0 : ℝ)).linear_preimage (lastCoordCLM n).toLinearMap

/-- The open lower half-space is convex. -/
theorem convex_realLowerHalfSpace (n : ℕ) : Convex ℝ (realLowerHalfSpace n) :=
  (convex_Iio (0 : ℝ)).linear_preimage (lastCoordCLM n).toLinearMap

private theorem not_isBounded_of_contains_ray {n : ℕ} {s : Set (Euc (n + 1))} {ε : ℝ}
    (hε : |ε| = 1) (hs : ∀ c : ℝ, 0 < c → EuclideanSpace.single (Fin.last n) (ε * c) ∈ s) :
    ¬ Bornology.IsBounded s := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc (n + 1))]
  rintro ⟨R, hR⟩
  set c : ℝ := max R 0 + 1
  have hc0 : 0 < c := by positivity
  have hnorm : ‖EuclideanSpace.single (Fin.last n) (ε * c)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR (hs c hc0)
  have hxeq : ‖EuclideanSpace.single (Fin.last n) (ε * c)‖ = c := by
    simp [Real.norm_eq_abs, hε, abs_of_pos hc0]
  linarith [le_max_left R 0]

/-- The open upper half-space is unbounded. -/
theorem not_isBounded_realUpperHalfSpace (n : ℕ) :
    ¬ Bornology.IsBounded (realUpperHalfSpace n : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  not_isBounded_of_contains_ray (ε := 1) (by simp) fun c hc ↦ by simp [hc]

/-- The open lower half-space is unbounded. -/
theorem not_isBounded_realLowerHalfSpace (n : ℕ) :
    ¬ Bornology.IsBounded (realLowerHalfSpace n) :=
  not_isBounded_of_contains_ray (ε := -1) (by simp) fun c hc ↦ by simp [hc]

/-- Non-vacuity witness: the unit vector in the last coordinate lies in `realUpperHalfSpace n`,
while its negation does not. -/
theorem exists_mem_and_notMem_realUpperHalfSpace (n : ℕ) :
    (∃ x, x ∈ realUpperHalfSpace n) ∧ (∃ y, y ∉ realUpperHalfSpace n) :=
  ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩,
   ⟨EuclideanSpace.single (Fin.last n) (-1), by simp⟩⟩

end Geometry

/-! ### 2. Normalized vertical bump `θ` on `(1, 2)` and antiderivative `Θ` -/

section VerticalBump

private lemma exists_verticalBump :
    ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ Ioo (1 : ℝ) 2 ∧ ∫ t, φ t = 1 := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have htsupp : tsupport (b : ℝ → ℝ) ⊆ Ioo (1 : ℝ) 2 :=
    (Metric.isClosed_closedBall.closure_subset_iff.mpr
      (b.support_eq ▸ Metric.ball_subset_closedBall)).trans fun t ht ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
        exact ⟨by linarith, by linarith⟩
  have hpos : 0 < ∫ t, (b : ℝ → ℝ) t :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := (3 / 2 : ℝ)) b.continuous
      (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) (fun _ ↦ b.nonneg)
      (by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]; norm_num)
  let bT : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  refine ⟨(∫ t, (b : ℝ → ℝ) t)⁻¹ • bT,
    (tsupport_smul_subset_right (fun _ ↦ (∫ s, (b : ℝ → ℝ) s)⁻¹) (b : ℝ → ℝ)).trans htsupp, ?_⟩
  change ∫ t, (∫ s, (b : ℝ → ℝ) s)⁻¹ * (b : ℝ → ℝ) t = 1
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

private def verticalBumpTest : 𝓓((⊤ : Opens ℝ), ℝ) := exists_verticalBump.choose

/-- Fixed smooth bump function `θ : ℝ → ℝ` supported in `(1, 2)` with `∫ t, θ t = 1`. -/
def verticalBump (t : ℝ) : ℝ := verticalBumpTest t

/-- The topological support of `verticalBump` lies inside the open interval `(1, 2)`. -/
theorem tsupport_verticalBump_subset_Ioo : tsupport verticalBump ⊆ Ioo (1 : ℝ) 2 :=
  exists_verticalBump.choose_spec.1

/-- The integral of `verticalBump` over `ℝ` equals `1`. -/
theorem integral_verticalBump : ∫ t, verticalBump t = 1 :=
  exists_verticalBump.choose_spec.2

/-- `verticalBump` is smooth (`C^∞`). -/
theorem contDiff_verticalBump : ContDiff ℝ (⊤ : ℕ∞) verticalBump :=
  verticalBumpTest.contDiff

/-- `verticalBump` has compact support. -/
theorem hasCompactSupport_verticalBump : HasCompactSupport verticalBump :=
  verticalBumpTest.hasCompactSupport

private theorem verticalBump_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : verticalBump t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ not_lt_of_ge ht (tsupport_verticalBump_subset_Ioo h).1

private theorem verticalBump_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : verticalBump t = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ not_lt_of_ge ht (tsupport_verticalBump_subset_Ioo h).2

private def verticalStep (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, verticalBump s

private theorem hasDerivAt_verticalStep (t : ℝ) : HasDerivAt verticalStep (verticalBump t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_verticalBump.continuous.intervalIntegrable
    0 t) (contDiff_verticalBump.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
    contDiff_verticalBump.continuous.continuousAt

private theorem contDiff_verticalStep : ContDiff ℝ (⊤ : ℕ∞) verticalStep :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_verticalStep t).differentiableAt,
    (funext fun t ↦ (hasDerivAt_verticalStep t).deriv).symm ▸ contDiff_verticalBump⟩

private theorem verticalStep_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : verticalStep t = 0 := by
  have heq : ∀ s ∈ uIcc (0 : ℝ) t, verticalBump s = 0 := fun s hs ↦ by
    rcases le_total 0 t with h0t | ht0
    · rw [uIcc_of_le h0t] at hs; exact verticalBump_eq_zero_of_le_one (hs.2.trans ht)
    · rw [uIcc_of_ge ht0] at hs; exact verticalBump_eq_zero_of_le_one (hs.2.trans zero_le_one)
  simpa [verticalStep] using intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) heq

private theorem verticalStep_eq_one_of_two_le {t : ℝ} (ht : 2 ≤ t) : verticalStep t = 1 := by
  unfold verticalStep
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_verticalBump]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := Ioc (0 : ℝ) t)
    (f := verticalBump) fun s hs ↦ ?_
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
  exact hs.elim (fun h ↦ verticalBump_eq_zero_of_le_one (h.trans zero_le_one))
    (fun h ↦ verticalBump_eq_zero_of_two_le (ht.trans h.le))

end VerticalBump

/-! ### 3. Bott–Tu operators on `(E × ℝ)` test forms -/

section ProductFiberAlgebraic

/-- Interior contraction with the vertical unit vector `(0, 1) : E × ℝ` followed by restriction
along `E ↪ E × ℝ`. -/
def contractInlCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    ((E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) :=
  compContinuousLinearMapCLM (.inl ℝ E ℝ) ∘L
    (curryLeftLI (𝕜 := ℝ) (E := E × ℝ) (F := F) (n := k)).toContinuousLinearMap.flip (0, 1)

/-- Exterior wedge on the left with `dt` applied to the pullback along `Prod.fst : E × ℝ → E`. -/
def wedgeDtLeftCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] ((E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) :=
  alternatizeUncurryFinCLM ℝ (E × ℝ) F ∘L (ContinuousLinearMap.smulRightL ℝ (E × ℝ)
    ((E × ℝ) [⋀^Fin k]→L[ℝ] F) (ContinuousLinearMap.snd ℝ E ℝ)) ∘L
    compContinuousLinearMapCLM (ContinuousLinearMap.fst ℝ E ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- Evaluation formula for `contractInlCLM`. -/
theorem contractInlCLM_apply (α : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) :
    contractInlCLM E F k α = (α.curryLeft (0, 1)).compContinuousLinearMap (.inl ℝ E ℝ) := by rfl

/-- Evaluation formula for `wedgeDtLeftCLM`. -/
theorem wedgeDtLeftCLM_apply (β : E [⋀^Fin k]→L[ℝ] F) :
    wedgeDtLeftCLM E F k β = alternatizeUncurryFin ((ContinuousLinearMap.snd ℝ E ℝ).smulRight
      (β.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ))) := by rfl

private theorem curryLeft_zero_one_eq (α : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) :
    α.curryLeft (0, 1) = (contractInlCLM E F k α).compContinuousLinearMap (.fst ℝ E ℝ) := by
  ext w
  simp only [curryLeft_apply_apply, contractInlCLM_apply, compContinuousLinearMap_apply]
  let u : Fin k → E × ℝ := fun j ↦ ((w j).1, 0)
  have hstep : ∀ m : ℕ, (hm : m ≤ k) →
      α (Matrix.vecCons (0, 1) (fun j : Fin k ↦ if (j : ℕ) < m then u j else w j)) =
        α (Matrix.vecCons (0, 1) w) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [← ihm (Nat.le_of_succ_le hm)]
      let j₀ : Fin k := ⟨m, hm⟩
      let g : Fin (k + 1) → E × ℝ :=
        Matrix.vecCons (0, 1) (fun j : Fin k ↦ if (j : ℕ) < m then u j else w j)
      have hupd : Matrix.vecCons ((0 : E), (1 : ℝ))
          (fun j : Fin k ↦ if (j : ℕ) < m + 1 then u j else w j) =
          Function.update g j₀.succ (g j₀.succ + (- (w j₀).2) • g 0) := by
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · rw [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]; rfl
        · by_cases hjm : (j : ℕ) = m
          · subst hjm
            rw [show j = j₀ from Fin.ext rfl, Function.update_self]
            simp only [g, j₀, Matrix.cons_val_succ, Matrix.cons_val_zero, Nat.lt_succ_self,
              Nat.lt_irrefl, ↓reduceIte]
            exact Prod.ext (by simp [u]) (by simp [u])
          · rw [Function.update_of_ne fun h ↦ hjm (Fin.ext_iff.mp (Fin.succ_inj.mp h))]
            simp only [g, Matrix.cons_val_succ, show ((j : ℕ) < m + 1) ↔ ((j : ℕ) < m) by omega]
      have hzero : α (Function.update g j₀.succ (g 0)) = 0 := α.map_eq_zero_of_eq _
        (by rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero j₀).symm])
        (Fin.succ_ne_zero j₀)
      rw [hupd, α.map_update_add, α.map_update_smul, hzero, smul_zero, add_zero,
        Function.update_eq_self]
  refine (hstep k le_rfl).symm.trans ?_
  rw [show (fun j : Fin k ↦ if (j : ℕ) < k then u j else w j) =
    ContinuousLinearMap.inl ℝ E ℝ ∘ ContinuousLinearMap.fst ℝ E ℝ ∘ w from
      funext fun j ↦ (by simp [j.isLt, u])]

end ProductFiberAlgebraic

section ProductFiberOperators

private lemma exists_strict_time_bound {E : Type*} [NormedAddCommGroup E] (C : Set (E × ℝ))
    (hC : IsCompact C) : ∃ R : ℝ, 2 ≤ R ∧ Prod.snd '' C ⊆ Ioc (-R) R := by
  obtain ⟨M, hM⟩ := (hC.image continuous_snd).isBounded.subset_closedBall 0
  refine ⟨max M 1 + 1, by linarith [le_max_right M 1], fun t ht ↦ ?_⟩
  have h1 : |t| ≤ M := by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ht
  have hle : M ≤ max M 1 := le_max_left M 1
  exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

private lemma prod_uIcc_top {E : Type*} [TopologicalSpace E] {a b : ℝ} :
    ∀ p ∈ (⊤ : Opens (E × ℝ)), p.2 ∈ uIcc a b → p.1 ∈ (⊤ : Opens E) := fun _ _ _ ↦ trivial

private lemma prod_Icc_top {X : Type*} [TopologicalSpace X] :
    ∀ p ∈ (⊤ : Opens (X × ℝ)), p.2 ∈ Icc (0 : ℝ) 1 → p.1 ∈ (⊤ : Opens X) := fun _ _ _ ↦ trivial

private lemma subset_coe_top {X : Type*} [TopologicalSpace X] (s : Set X) :
    s ⊆ ((⊤ : Opens X) : Set X) := fun _ _ ↦ trivial

private def limitFromSupportedInCLM {X Y G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (fn : (X → G) → Y → H) (fam : (C : Compacts X) → 𝓓_{C}(X, G) →L[ℝ] 𝓓((⊤ : Opens Y), H))
    (happly : ∀ (C : Compacts X) (η : 𝓓_{C}(X, G)) (y : Y), fam C η y = fn η y) :
    𝓓((⊤ : Opens X), G) →L[ℝ] 𝓓((⊤ : Opens Y), H) :=
  let T (η : 𝓓((⊤ : Opens X), G)) : 𝓓((⊤ : Opens Y), H) :=
    let C : Compacts X := ⟨tsupport η, η.hasCompactSupport⟩
    let ηC := ContDiffMapSupportedIn.of_support_subset η.contDiff (subset_tsupport _)
    have heq : ⇑(fam C ηC) = fn η := funext (happly C ηC)
    ⟨fn η, heq ▸ (fam C ηC).contDiff, heq ▸ (fam C ηC).hasCompactSupport, subset_coe_top _⟩
  TestFunction.limitCLM ℝ T (fun C _ ↦ fam C)
    (fun C _ η ↦ TestFunction.ext fun y ↦ (happly C η y).symm)

section FiberIntAux

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private def fiberIntFun (η : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) (x : E) :
    E [⋀^Fin k]→L[ℝ] F := ∫ s : ℝ, contractInlCLM E F k (η (x, s))

private theorem fiberIntFun_eq_intervalIntegral
    {η : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ x s, s ∉ Ioc a b → η (x, s) = 0) (x : E) :
    fiberIntFun η x = ∫ s in a..b, contractInlCLM E F k (η (x, s)) := by
  unfold fiberIntFun
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
    rw [hsupp x s hs, (contractInlCLM E F k).map_zero]).symm

private def fiberIntSupportedInCLM [CompleteSpace F] (C : Compacts (E × ℝ)) :
    𝓓_{C}(E × ℝ, (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] TestForm E F k :=
  let R := (exists_strict_time_bound (C : Set (E × ℝ)) C.isCompact).choose
  TestFunction.intervalCylinderHomotopyCLM (-R) R prod_uIcc_top ∘L
    TestFunction.ofSupportedInCLM ℝ (subset_coe_top (C : Set (E × ℝ)))

private theorem fiberIntSupportedInCLM_apply [CompleteSpace F] (C : Compacts (E × ℝ))
    (η : 𝓓_{C}(E × ℝ, (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)) (x : E) :
    fiberIntSupportedInCLM C η x = fiberIntFun η x := by
  have hR := (exists_strict_time_bound (C : Set (E × ℝ)) C.isCompact).choose_spec
  rw [fiberIntSupportedInCLM, ContinuousLinearMap.comp_apply,
    TestFunction.intervalCylinderHomotopyCLM_apply]
  refine (fiberIntFun_eq_intervalIntegral (by linarith [hR.1]) (fun y s hs ↦ ?_) x).symm
  exact Function.notMem_support.1 fun hm ↦ hs (hR.2 ⟨(y, s), η.support_subset hm, rfl⟩)

end FiberIntAux

/-- **Fiber integration** `π_*` on test `(k + 1)`-forms over `E × ℝ`, integrating the vertical
contraction along `ℝ`. -/
def fiberIntCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (k : ℕ) :
    𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ]
      𝓓((⊤ : Opens E), E [⋀^Fin k]→L[ℝ] F) :=
  limitFromSupportedInCLM fiberIntFun fiberIntSupportedInCLM fiberIntSupportedInCLM_apply

/-- **Bump-wedge lift** `e_*` sending a test `k`-form `β` on `E` to
`verticalBump t • (dt ∧ π^* β)` on `E × ℝ`. -/
def wedgeBumpCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) :
    𝓓((⊤ : Opens E), E [⋀^Fin k]→L[ℝ] F) →L[ℝ]
      𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) :=
  TestFunction.postcompCLM (wedgeDtLeftCLM E F k) ∘L
    TestFunction.prodSMulCLM verticalBumpTest (subset_coe_top _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}

/-- Pointwise evaluation of `fiberIntCLM`. -/
@[simp]
theorem fiberIntCLM_apply (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)) (x : E) :
    fiberIntCLM E F k η x = ∫ s : ℝ, contractInlCLM E F k (η (x, s)) := by rfl

omit [CompleteSpace F] in
/-- Integrability of the vertical fiber slice `s ↦ contractInlCLM (η (x, s))` for a test form. -/
theorem integrable_contractInlCLM_slice (r : ℕ)
    (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (r + 1)]→L[ℝ] F)) (x : E) :
    Integrable (fun s : ℝ ↦ contractInlCLM E F r (η (x, s))) :=
  ((contractInlCLM _ F r).continuous.comp
    (η.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (η.hasCompactSupport.image continuous_snd)
      fun s hs ↦ ⟨(x, s), subset_tsupport _ fun h0 ↦ hs (by
        change contractInlCLM E F r (η (x, s)) = 0; rw [h0, _root_.map_zero]), rfl⟩)

private theorem fiberIntCLM_eq_intervalCylinderHomotopyCLM (η : TestForm (E × ℝ) F (k + 1))
    {R : ℝ} (hR : 0 ≤ R) (hsupp : Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-R) R) :
    fiberIntCLM E F k η = TestFunction.intervalCylinderHomotopyCLM (-R) R prod_uIcc_top η :=
  TestFunction.ext fun x ↦ by
    rw [fiberIntCLM_apply, TestFunction.intervalCylinderHomotopyCLM_apply]
    refine fiberIntFun_eq_intervalIntegral (by linarith) (fun y s hs ↦ ?_) x
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsupp ⟨(y, s), hm, rfl⟩)

/-- The topological support of `fiberIntCLM η` is contained in the projection of `tsupport η`. -/
theorem tsupport_fiberIntCLM_subset (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)) :
    tsupport (fiberIntCLM E F k η : E → _) ⊆ Prod.fst '' tsupport (η : E × ℝ → _) := by
  obtain ⟨R, hR2, hRC⟩ := exists_strict_time_bound (tsupport η) η.hasCompactSupport
  rw [fiberIntCLM_eq_intervalCylinderHomotopyCLM η (by linarith) hRC]
  exact (TestFunction.tsupport_intervalCylinderHomotopyCLM_subset η).trans
    (image_mono inter_subset_left)

omit [CompleteSpace F] in
private lemma exists_time_window {m : ℕ} (η : TestForm (E × ℝ) F m) :
    ∃ R R' : ℝ, 2 ≤ R ∧ R < R' ∧
      Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-R) R ∧
      Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-R') R' ∧
      Prod.snd '' tsupport (TestFunction.extDerivCLM η : E × ℝ → _) ⊆ Ioc (-R') R' ∧
      (∀ x, η (x, R') = 0 ∧ η (x, -R') = 0) := by
  obtain ⟨R, hR2, hRC⟩ := exists_strict_time_bound (tsupport η) η.hasCompactSupport
  have hRC' : Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-(R + 1)) (R + 1) :=
    hRC.trans fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨R, R + 1, hR2, by linarith, hRC, hRC',
    (image_mono (TestFunction.tsupport_extDerivCLM_subset η)).trans hRC', fun x ↦
      ⟨image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hRC ⟨(x, R + 1), hm, rfl⟩).2],
       image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(hRC ⟨(x, -(R + 1)), hm, rfl⟩).1]⟩⟩

/-- Fiber integration anticommutes with the exterior derivative: `d (π_* η) + π_* (d η) = 0`. -/
theorem extDerivCLM_fiberIntCLM_add (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)) :
    TestFunction.extDerivCLM (fiberIntCLM E F k η) +
      fiberIntCLM E F (k + 1) (TestFunction.extDerivCLM η) = 0 := by
  obtain ⟨R, R', hR2, hRR', -, hRC', hRd', hbd⟩ := exists_time_window η
  rw [fiberIntCLM_eq_intervalCylinderHomotopyCLM η (by linarith) hRC',
    fiberIntCLM_eq_intervalCylinderHomotopyCLM (TestFunction.extDerivCLM η) (by linarith) hRd']
  have hhom := ContinuousLinearMap.ext_iff.mp
    (TestFunction.intervalCylinderHomotopyCLM_comp_extDerivCLM
      (a := -R') (b := R') (hW := prod_uIcc_top (E := E)) (k := k) (F := F)) η
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply] at hhom
  rw [hhom, ← add_sub_assoc, add_sub_cancel_left]
  ext x v : 2
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    TestFunction.pullbackCLM_prodMk_left_apply (S := uIcc (-R') R') prod_uIcc_top right_mem_uIcc,
    TestFunction.pullbackCLM_prodMk_left_apply (S := uIcc (-R') R') prod_uIcc_top left_mem_uIcc,
    (hbd x).1, (hbd x).2]
  simp

/-- Fiber integration annihilates exact `1`-forms: `π_* (d η) = 0` for a test `0`-form `η`. -/
theorem fiberIntCLM_extDerivCLM_zero (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin 0]→L[ℝ] F)) :
    fiberIntCLM E F 0 (TestFunction.extDerivCLM η) = 0 := by
  obtain ⟨R, R', hR2, hRR', -, -, hRd', hbd⟩ := exists_time_window η
  rw [fiberIntCLM_eq_intervalCylinderHomotopyCLM (TestFunction.extDerivCLM η) (by linarith) hRd']
  have hhom := ContinuousLinearMap.ext_iff.mp
    (TestFunction.intervalCylinderHomotopyCLM_comp_extDerivCLM_finZero
      (a := -R') (b := R') (hW := prod_uIcc_top (E := E)) (F := F)) η
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply] at hhom
  rw [hhom]
  ext x v : 2
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    TestFunction.pullbackCLM_prodMk_left_apply (S := uIcc (-R') R') prod_uIcc_top right_mem_uIcc,
    TestFunction.pullbackCLM_prodMk_left_apply (S := uIcc (-R') R') prod_uIcc_top left_mem_uIcc,
    (hbd x).1, (hbd x).2]
  simp

omit [CompleteSpace F] in
/-- Pointwise evaluation of `wedgeBumpCLM`. -/
@[simp]
theorem wedgeBumpCLM_apply (β : 𝓓((⊤ : Opens E), E [⋀^Fin k]→L[ℝ] F)) (p : E × ℝ) :
    wedgeBumpCLM E F k β p = verticalBump p.2 • wedgeDtLeftCLM E F k (β p.1) := by
  simp [wedgeBumpCLM, verticalBump]

omit [CompleteSpace F] in
/-- The topological support of `wedgeBumpCLM β` lies in `tsupport β × (1, 2)`. -/
theorem tsupport_wedgeBumpCLM_subset (β : 𝓓((⊤ : Opens E), E [⋀^Fin k]→L[ℝ] F)) :
    tsupport (wedgeBumpCLM E F k β : E × ℝ → _) ⊆ tsupport (β : E → _) ×ˢ Ioo (1 : ℝ) 2 :=
  (tsupport_comp_subset (wedgeDtLeftCLM E F k).map_zero _).trans <|
    (TestFunction.tsupport_prodSMulCLM_subset β).trans
      (prod_mono Subset.rfl tsupport_verticalBump_subset_Ioo)

omit [CompleteSpace F] in
private theorem extDeriv_const_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} (c : X [⋀^Fin m]→L[ℝ] F) (x : X) : extDeriv (fun _ : X ↦ c) x = 0 := by
  rw [extDeriv, fderiv_const_apply]
  exact (alternatizeUncurryFinCLM ℝ X F (n := m)).map_zero

omit [CompleteSpace F] in
/-- The bump-wedge lift anticommutes with the exterior derivative:
`d (e_* β) = - e_* (d β)`. -/
theorem extDerivCLM_wedgeBumpCLM (β : 𝓓((⊤ : Opens E), E [⋀^Fin k]→L[ℝ] F)) :
    TestFunction.extDerivCLM (wedgeBumpCLM E F k β) =
      - wedgeBumpCLM E F (k + 1) (TestFunction.extDerivCLM β) := by
  let snd := ContinuousLinearMap.snd ℝ E ℝ
  let fst := ContinuousLinearMap.fst ℝ E ℝ
  let sndF : E × ℝ → ℝ := Prod.snd
  let fstF : E × ℝ → E := Prod.fst
  have hd_sc : ∀ {m : ℕ} (f : E × ℝ → ℝ) (hf : Differentiable ℝ f)
      (c : (E × ℝ) [⋀^Fin m]→L[ℝ] F) (q : E × ℝ), extDeriv (f • fun _ : E × ℝ ↦ c) q =
        alternatizeUncurryFin ((fderiv ℝ f q).smulRight c) := fun f hf c q ↦ by
    rw [TauCeti.extDeriv_function_smul (hf q) (differentiableAt_const c),
      extDeriv_const_apply, smul_zero, zero_add]
  have hfexp : ∀ q : E × ℝ, fderiv ℝ (Real.exp ∘ sndF) q = Real.exp q.2 • snd := fun q ↦
    ((Real.hasDerivAt_exp q.2).comp_hasFDerivAt q hasFDerivAt_snd).fderiv
  have hsmulR : ∀ {m : ℕ} (r : ℝ) (c : (E × ℝ) [⋀^Fin m]→L[ℝ] F),
      (r • snd).smulRight c = r • snd.smulRight c := fun _ _ ↦
    ContinuousLinearMap.ext fun _ ↦ by simp [mul_smul]
  ext p : 1
  rw [TestFunction.extDerivCLM_apply, show (wedgeBumpCLM E F k β : E × ℝ → _) =
      ((verticalBump ∘ sndF) • ((wedgeDtLeftCLM E F k) ∘ (β : E → _) ∘ fstF)) from
        funext (wedgeBumpCLM_apply β),
    TauCeti.extDeriv_function_smul ((contDiff_verticalBump.comp contDiff_snd).differentiable
      (by simp) p) (((wedgeDtLeftCLM E F k).contDiff.comp
        (β.contDiff.comp contDiff_fst)).differentiable (by simp) p)]
  have hdt_dt : alternatizeUncurryFin ((fderiv ℝ (verticalBump ∘ sndF) p).smulRight
        (((wedgeDtLeftCLM E F k) ∘ (β : E → _) ∘ fstF) p)) = 0 := by
    rw [(((contDiff_verticalBump.differentiable (by simp) p.2).hasDerivAt).comp_hasFDerivAt p
      hasFDerivAt_snd).fderiv]
    set γ := (β p.1).compContinuousLinearMap fst
    have hexp : Differentiable ℝ (Real.exp ∘ sndF) :=
      Real.differentiable_exp.comp differentiable_snd
    have hψ1 : extDeriv ((Real.exp ∘ sndF) • fun _ : E × ℝ ↦ γ) =
        (Real.exp ∘ sndF) • fun _ : E × ℝ ↦ alternatizeUncurryFin (snd.smulRight γ) :=
      funext fun q ↦ by rw [hd_sc _ hexp γ q, hfexp q, hsmulR, alternatizeUncurryFin_smul]; rfl
    have hψ2 : extDeriv (extDeriv ((Real.exp ∘ sndF) • fun _ : E × ℝ ↦ γ)) 0 = 0 :=
      congrFun (extDeriv_extDeriv (r := (⊤ : ℕ∞))
        ((Real.contDiff_exp.comp contDiff_snd).smul contDiff_const) (by simp)) 0
    rw [hψ1, hd_sc _ hexp _ 0, hfexp 0, show (0 : E × ℝ).2 = 0 from rfl, Real.exp_zero,
      one_smul] at hψ2
    change alternatizeUncurryFin ((deriv verticalBump p.2 • snd).smulRight
      (alternatizeUncurryFin (snd.smulRight γ))) = 0
    rw [hsmulR, alternatizeUncurryFin_smul, hψ2, smul_zero]
  have halg : ∀ L : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F,
      alternatizeUncurryFin ((wedgeDtLeftCLM E F k) ∘L L ∘L fst) =
        - wedgeDtLeftCLM E F (k + 1) (alternatizeUncurryFin L) := fun L ↦ by
    let M : (E × ℝ) →L[ℝ] (E × ℝ) [⋀^Fin k]→L[ℝ] F :=
      compContinuousLinearMapCLM (F := F) (ι := Fin k) fst ∘L L ∘L fst
    let N : (E × ℝ) →L[ℝ] (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F := (wedgeDtLeftCLM E F k) ∘L L ∘L fst
    set γ₁ := (alternatizeUncurryFin L).compContinuousLinearMap fst
    have hΨ1 : extDeriv (sndF • ⇑M) = (sndF • fun _ : E × ℝ ↦ γ₁) + ⇑N := funext fun q ↦ by
      rw [TauCeti.extDeriv_function_smul differentiableAt_snd M.differentiableAt,
        ContinuousLinearMap.extDeriv_eq, (alternatizeUncurryFin_compContinuousLinearMap L fst).symm,
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fderiv]
      rfl
    have hΨ2 : extDeriv (extDeriv (sndF • ⇑M)) 0 = 0 :=
      congrFun (extDeriv_extDeriv (r := (⊤ : ℕ∞)) (contDiff_snd.smul M.contDiff) (by simp)) 0
    rw [hΨ1, extDeriv_add (differentiableAt_snd.smul (differentiableAt_const γ₁))
      N.differentiableAt, ContinuousLinearMap.extDeriv_eq, hd_sc _ differentiable_snd γ₁ 0,
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : E × ℝ))).fderiv] at hΨ2
    exact eq_neg_of_add_eq_zero_right hΨ2
  rw [hdt_dt, add_zero, extDeriv, ((wedgeDtLeftCLM E F k).hasFDerivAt.comp p
      (((β.contDiff.differentiable (by simp) p.1).hasFDerivAt).comp p hasFDerivAt_fst)).fderiv,
    halg (fderiv ℝ (β : E → _) p.1)]
  simp [wedgeBumpCLM_apply, TestFunction.extDerivCLM_apply, extDeriv]

/-- `fiberIntCLM` is `ℂ`-linear on `ℂ`-valued test forms. -/
theorem fiberIntCLM_smul_complex (r : ℕ) (c : ℂ)
    (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (r + 1)]→L[ℝ] ℂ)) :
    fiberIntCLM E ℂ r (c • η) = c • fiberIntCLM E ℂ r η := by
  let Lc : (E [⋀^Fin r]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin r]→L[ℝ] ℂ) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).compContinuousAlternatingMapCLM
      ℝ E ℂ ℂ (Fin r)
  have hLc : ∀ α, Lc α = c • α := fun _ ↦ by ext v; rfl
  ext x : 1
  change fiberIntCLM E ℂ r (c • η) x = c • fiberIntCLM E ℂ r η x
  rw [fiberIntCLM_apply, fiberIntCLM_apply, ← hLc,
    ← Lc.integral_comp_comm (integrable_contractInlCLM_slice r η x)]
  congr 1 with s

/-- `wedgeBumpCLM` is `ℂ`-linear on `ℂ`-valued test forms. -/
theorem wedgeBumpCLM_smul_complex (r : ℕ) (c : ℂ)
    (β : 𝓓((⊤ : Opens E), E [⋀^Fin r]→L[ℝ] ℂ)) :
    wedgeBumpCLM E ℂ r (c • β) = c • wedgeBumpCLM E ℂ r β := by
  ext p v : 2
  change (wedgeBumpCLM E ℂ r (c • β) p) v = c • (wedgeBumpCLM E ℂ r β p) v
  simp only [wedgeBumpCLM_apply, wedgeDtLeftCLM_apply, alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, compContinuousLinearMap_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.real_smul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [zsmul_eq_mul]; ring

end ProductFiberOperators

/-! ### 4. One-step Bott–Tu homotopy operator on `E × ℝ` -/

section ProductHomotopy

section ProductHomotopyAux

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

private def productHomotopyFun (η : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) (p : E × ℝ) :
    (E × ℝ) [⋀^Fin k]→L[ℝ] F :=
  compContinuousLinearMapCLM (.fst ℝ E ℝ)
    ((∫ s in Iic p.2, contractInlCLM E F k (η (p.1, s))) - verticalStep p.2 • fiberIntFun η p.1)

private theorem setIntegral_Iic_eq_intervalIntegral
    {η : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F} {R : ℝ}
    (hsupp : ∀ x s, s ≤ -R → η (x, s) = 0) (x : E) (t : ℝ) :
    ∫ s in Iic t, contractInlCLM E F k (η (x, s)) =
      ∫ s in (-R)..t, contractInlCLM E F k (η (x, s)) := by
  by_cases ht : -R ≤ t
  · rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
      Ioc_subset_Iic_self (Filter.Eventually.of_forall fun s ⟨hs1, hnot⟩ ↦ ?_)
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
    rw [hsupp x s (hnot.resolve_right (not_lt.mpr hs1)), _root_.map_zero]
  · push Not at ht
    have hz1 : ∀ s ∈ Iic t, contractInlCLM E F k (η (x, s)) = 0 := fun s hs ↦ by
      rw [hsupp x s (hs.trans ht.le), _root_.map_zero]
    have hz2 : ∀ s ∈ uIcc (-R) t, contractInlCLM E F k (η (x, s)) = 0 := fun s hs ↦ by
      rw [uIcc_of_ge ht.le] at hs; rw [hsupp x s hs.2, _root_.map_zero]
    rw [setIntegral_eq_zero_of_forall_eq_zero hz1]
    exact ((intervalIntegral.integral_congr hz2).trans intervalIntegral.integral_zero).symm

private theorem productHomotopyFun_eq_zero_of_notMem_Icc
    {η : E × ℝ → (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F} {R : ℝ} (hR : 2 ≤ R)
    (hη0 : ∀ x s, s ∉ Ioc (-R) R → η (x, s) = 0) {p : E × ℝ} (hp : p.2 ∉ Icc (-R) R) :
    productHomotopyFun η p = 0 := by
  have hηle : ∀ x s, s ≤ -R → η (x, s) = 0 :=
    fun x s hs ↦ hη0 x s fun hm ↦ not_lt_of_ge hs hm.1
  unfold productHomotopyFun
  rw [mem_Icc, not_and_or, not_le, not_le] at hp
  rcases hp with hlow | hhigh
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [hηle p.1 s (hs.trans hlow.le), _root_.map_zero],
      verticalStep_eq_zero_of_le_one (by linarith), zero_smul, sub_zero, _root_.map_zero]
  · have h1 : ∫ s in Iic p.2, contractInlCLM E F k (η (p.1, s)) = fiberIntFun η p.1 := by
      rw [setIntegral_Iic_eq_intervalIntegral hηle, fiberIntFun_eq_intervalIntegral (by linarith)
        hη0, intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
        (Ioc_subset_Ioc_right hhigh.le) (Filter.Eventually.of_forall fun s ⟨⟨hs1, _⟩, hnot⟩ ↦ ?_)
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
      have hgt : R < s := hnot.resolve_left (not_le.mpr hs1)
      rw [hη0 p.1 s fun hm ↦ not_lt_of_ge hm.2 hgt, _root_.map_zero]
    rw [h1, verticalStep_eq_one_of_two_le (by linarith), one_smul, sub_self, _root_.map_zero]

private def homotopyMap (R : ℝ) (q : (E × ℝ) × ℝ) : E × ℝ := (q.1.1, (q.1.2 + R) * q.2 - R)

private theorem contDiff_homotopyMap (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (homotopyMap (E := E) R) :=
  (contDiff_fst.comp contDiff_fst).prodMk
    ((((contDiff_snd.comp contDiff_fst).add contDiff_const).mul contDiff_snd).sub contDiff_const)

private theorem fderiv_homotopyMap (R : ℝ) (q : (E × ℝ) × ℝ) :
    fderiv ℝ (homotopyMap (E := E) R) q =
      ((ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)).prod
        (q.2 • ((ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ (E × ℝ) ℝ)) +
          (q.1.2 + R) • ContinuousLinearMap.snd ℝ (E × ℝ) ℝ) := by
  have h1 := hasFDerivAt_fst.comp q (hasFDerivAt_fst (𝕜 := ℝ) (E := E × ℝ) (F := ℝ))
  have h2a :=
    (hasFDerivAt_snd.comp q (hasFDerivAt_fst (𝕜 := ℝ) (E := E × ℝ) (F := ℝ))).add_const R
  have h2 := (h2a.mul (hasFDerivAt_snd (𝕜 := ℝ))).sub_const R
  exact (h1.prodMk (by simpa [add_comm] using h2)).fderiv

private theorem curryLeft_homotopyMap (R : ℝ) (α : (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)
    (q : (E × ℝ) × ℝ) :
    ((α.compContinuousLinearMap (fderiv ℝ (homotopyMap (E := E) R) q)).curryLeft
        (0, 1)).compContinuousLinearMap (.inl ℝ (E × ℝ) ℝ) =
      (q.1.2 + R) • (contractInlCLM E F k α).compContinuousLinearMap (.fst ℝ E ℝ) := by
  ext w
  simp only [compContinuousLinearMap_apply, curryLeft_apply_apply,
    ContinuousAlternatingMap.smul_apply]
  have hvec : (fderiv ℝ (homotopyMap (E := E) R) q) ∘
      Matrix.vecCons ((0 : E × ℝ), (1 : ℝ)) (ContinuousLinearMap.inl ℝ (E × ℝ) ℝ ∘ w) =
      Fin.cons ((q.1.2 + R) • ((0 : E), (1 : ℝ))) (fun j : Fin k ↦ ((w j).1, q.2 * (w j).2)) := by
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [fderiv_homotopyMap]
  rw [hvec]
  refine (α.toAlternatingMap.toMultilinearMap.cons_smul
    (fun j : Fin k ↦ ((w j).1, q.2 * (w j).2)) (q.1.2 + R) (0, 1)).trans ?_
  change (q.1.2 + R) • (α.curryLeft (0, 1)) (fun j : Fin k ↦ ((w j).1, q.2 * (w j).2)) = _
  rw [curryLeft_zero_one_eq]
  simp [Function.comp_def]

private def prodCutoff (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens ((E × ℝ) × ℝ)), ℝ) :=
  TestFunction.prodSMulCLM TestFunction.timeCutoff (subset_coe_top _)
    (TestFunction.prodSMulCLM χt (subset_coe_top _) χE)

private theorem prodCutoff_apply (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ))
    (q : (E × ℝ) × ℝ) :
    prodCutoff χE χt q = TestFunction.timeCutoff q.2 * (χt q.1.2 * χE q.1.1) := by
  simp [prodCutoff, smul_eq_mul]

private def cutoffPullbackHCLM {m : ℕ} (R : ℝ) (χE : 𝓓((⊤ : Opens E), ℝ))
    (χt : 𝓓((⊤ : Opens ℝ), ℝ)) : TestForm (E × ℝ) F m →L[ℝ] TestForm ((E × ℝ) × ℝ) F m :=
  TestFunction.cutoffPullbackCLM (prodCutoff χE χt) (homotopyMap R)
    (contDiff_homotopyMap R).contDiffOn

private def productHomotopyTerm1CLM [CompleteSpace F] (R : ℝ)
    (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TestForm (E × ℝ) F (k + 1) →L[ℝ] TestForm (E × ℝ) F k :=
  TestFunction.cylinderHomotopyCLM (W := ⊤) (Ω := ⊤) prod_Icc_top ∘L cutoffPullbackHCLM R χE χt

private def productHomotopyTerm2CLM [CompleteSpace F]
    (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TestForm (E × ℝ) F (k + 1) →L[ℝ] TestForm (E × ℝ) F k :=
  TestFunction.postcompCLM (compContinuousLinearMapCLM (.fst ℝ E ℝ)) ∘L
    TestFunction.prodSMulCLM (TestFunction.smulLeftCLM contDiff_verticalStep χt)
      (subset_coe_top _) ∘L TestFunction.smulLeftCLM χE.contDiff ∘L fiberIntCLM E F k

private def productHomotopyAuxCLM [CompleteSpace F] (R : ℝ)
    (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TestForm (E × ℝ) F (k + 1) →L[ℝ] TestForm (E × ℝ) F k :=
  productHomotopyTerm1CLM R χE χt - productHomotopyTerm2CLM χE χt

private theorem productHomotopyTerm1CLM_apply [CompleteSpace F] (R : ℝ)
    (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ))
    (η : TestForm (E × ℝ) F (k + 1)) (p : E × ℝ) :
    productHomotopyTerm1CLM R χE χt η p = (χt p.2 * χE p.1) •
      compContinuousLinearMapCLM (.fst ℝ E ℝ)
        (∫ s in (-R)..p.2, contractInlCLM E F k (η (p.1, s))) := by
  rw [productHomotopyTerm1CLM, ContinuousLinearMap.comp_apply,
    TestFunction.cylinderHomotopyCLM_apply]
  let fstL := compContinuousLinearMapCLM (F := F) (ι := Fin k) (.fst ℝ E ℝ)
  have hcongr : ∀ u ∈ uIcc (0 : ℝ) 1,
      ((cutoffPullbackHCLM R χE χt η (p, u)).curryLeft (0, 1)).compContinuousLinearMap
          (.inl ℝ (E × ℝ) ℝ) = (χt p.2 * χE p.1) • ((p.2 + R) •
          fstL (contractInlCLM E F k (η (p.1, (p.2 + R) * u + (-R))))) := fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    rw [cutoffPullbackHCLM, TestFunction.cutoffPullbackCLM_apply, prodCutoff_apply,
      TestFunction.timeCutoff_eq_one hu, one_mul]
    change contractInlCLM (E × ℝ) F k ((χt p.2 * χE p.1) •
      (η (homotopyMap R (p, u))).compContinuousLinearMap (fderiv ℝ (homotopyMap R) (p, u))) = _
    rw [_root_.map_smul, contractInlCLM_apply, curryLeft_homotopyMap, homotopyMap, sub_eq_add_neg,
      compContinuousLinearMapCLM_apply]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul]
  congr 1
  have hsub := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
    (fun s ↦ fstL (contractInlCLM E F k (η (p.1, s)))) (p.2 + R) (-R)
  rw [show (p.2 + R) * 0 + -R = -R by ring, show (p.2 + R) * 1 + -R = p.2 by ring] at hsub
  rw [hsub]
  exact fstL.intervalIntegral_comp_comm (((contractInlCLM E F k).continuous.comp
    (η.continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)

private theorem productHomotopyTerm2CLM_apply [CompleteSpace F]
    (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ))
    (η : TestForm (E × ℝ) F (k + 1)) (p : E × ℝ) :
    productHomotopyTerm2CLM χE χt η p = (χt p.2 * χE p.1) •
      compContinuousLinearMapCLM (.fst ℝ E ℝ) (verticalStep p.2 • fiberIntCLM E F k η p.1) := by
  unfold productHomotopyTerm2CLM
  simp only [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
    TestFunction.prodSMulCLM_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul]
  change compContinuousLinearMapCLM (.fst ℝ E ℝ)
    ((verticalStep p.2 * χt p.2) • (χE p.1 • fiberIntCLM E F k η p.1)) = _
  rw [smul_smul, show (verticalStep p.2 * χt p.2) * χE p.1 =
    (χt p.2 * χE p.1) * verticalStep p.2 by ring, ← smul_smul, _root_.map_smul]

private theorem productHomotopyAuxCLM_apply_eq [CompleteSpace F] {R : ℝ} (hR : 2 ≤ R)
    {χE : 𝓓((⊤ : Opens E), ℝ)} {χt : 𝓓((⊤ : Opens ℝ), ℝ)} {η : TestForm (E × ℝ) F (k + 1)}
    (hsupp : Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-R) R)
    (hχE : ∀ x ∈ Prod.fst '' tsupport (η : E × ℝ → _), χE x = 1)
    (hχt : ∀ t ∈ Icc (-R) R, χt t = 1) (p : E × ℝ) :
    productHomotopyAuxCLM R χE χt η p = productHomotopyFun η p := by
  have hη0 : ∀ x s, s ∉ Ioc (-R) R → η (x, s) = 0 := fun x s hs ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hsupp ⟨(x, s), hm, rfl⟩)
  change productHomotopyTerm1CLM R χE χt η p - productHomotopyTerm2CLM χE χt η p = _
  rw [productHomotopyTerm1CLM_apply, productHomotopyTerm2CLM_apply, fiberIntCLM_apply,
    ← setIntegral_Iic_eq_intervalIntegral (fun x s hs ↦ hη0 x s fun hm ↦ not_lt_of_ge hs hm.1),
    ← smul_sub, ← _root_.map_sub]
  change (χt p.2 * χE p.1) • productHomotopyFun η p = productHomotopyFun η p
  by_cases hx : p.1 ∈ Prod.fst '' tsupport (η : E × ℝ → _)
  · by_cases ht : p.2 ∈ Icc (-R) R
    · rw [hχE p.1 hx, hχt p.2 ht, mul_one, one_smul]
    · rw [productHomotopyFun_eq_zero_of_notMem_Icc hR hη0 ht, smul_zero]
  · have hz : ∀ s, contractInlCLM E F k (η (p.1, s)) = 0 := fun s ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨(p.1, s), hm, rfl⟩, _root_.map_zero]
    rw [show productHomotopyFun η p = 0 by
      unfold productHomotopyFun fiberIntFun
      simp_rw [hz, integral_zero, smul_zero, sub_zero, _root_.map_zero], smul_zero]

private def productHomotopySupportedInCLM [FiniteDimensional ℝ E] [CompleteSpace F]
    (C : Compacts (E × ℝ)) :
    𝓓_{C}(E × ℝ, (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] TestForm (E × ℝ) F k :=
  let R := (exists_strict_time_bound (C : Set (E × ℝ)) C.isCompact).choose
  let χE := (TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤)
    (C.isCompact.image continuous_fst) (subset_coe_top _)).choose
  let χt := (TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    isCompact_Icc (subset_coe_top (Icc (-R) R))).choose
  productHomotopyAuxCLM R χE χt ∘L
    TestFunction.ofSupportedInCLM ℝ (subset_coe_top (C : Set (E × ℝ)))

private theorem productHomotopySupportedInCLM_apply [FiniteDimensional ℝ E] [CompleteSpace F]
    (C : Compacts (E × ℝ)) (η : 𝓓_{C}(E × ℝ, (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)) (p : E × ℝ) :
    productHomotopySupportedInCLM C η p = productHomotopyFun η p := by
  dsimp only [productHomotopySupportedInCLM]
  set R := (exists_strict_time_bound (C : Set (E × ℝ)) C.isCompact).choose
  have hR := (exists_strict_time_bound (C : Set (E × ℝ)) C.isCompact).choose_spec
  have hχE := (TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤)
    (C.isCompact.image continuous_fst) (subset_coe_top _)).choose_spec.1
  have hχt := (TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    isCompact_Icc (subset_coe_top (Icc (-R) R))).choose_spec.1
  have hts : tsupport (TestFunction.ofSupportedInCLM ℝ
      (subset_coe_top (C : Set (E × ℝ))) η : E × ℝ → _) ⊆ (C : Set (E × ℝ)) :=
    closure_minimal η.support_subset C.isCompact.isClosed
  exact productHomotopyAuxCLM_apply_eq hR.1 ((image_mono hts).trans hR.2)
    (fun x hx ↦ hχE.self_of_nhdsSet x (image_mono hts hx))
    (fun t ht ↦ hχt.self_of_nhdsSet t ht) p

end ProductHomotopyAux

/-- **One-step Bott–Tu compactly supported homotopy operator** on test forms over `E × ℝ`. -/
def productHomotopyCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) :
    𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ]
      𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin k]→L[ℝ] F) :=
  limitFromSupportedInCLM productHomotopyFun productHomotopySupportedInCLM
    productHomotopySupportedInCLM_apply

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ}

private theorem productHomotopyCLM_apply_aux (η : TestForm (E × ℝ) F (k + 1)) (p : E × ℝ) :
    productHomotopyCLM E F k η p = productHomotopyFun η p := rfl

private theorem tsupport_productHomotopyCLM_subset_Ici_of_le_one {ε : ℝ} (hε : ε ≤ 1)
    {η : TestForm (E × ℝ) F (k + 1)} (hη : tsupport (η : E × ℝ → _) ⊆ univ ×ˢ Ici ε) :
    tsupport (productHomotopyCLM E F k η : E × ℝ → _) ⊆ univ ×ˢ Ici ε := by
  refine closure_minimal (fun p hp ↦ ⟨trivial, ?_⟩) (isClosed_univ.prod isClosed_Ici)
  by_contra hlt
  have hlt' : p.2 < ε := lt_of_not_ge hlt
  refine hp ?_
  rw [productHomotopyCLM_apply_aux]
  unfold productHomotopyFun
  rw [setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦
          not_lt_of_ge (hη hm).2 (lt_of_le_of_lt hs hlt'), _root_.map_zero],
    verticalStep_eq_zero_of_le_one (lt_of_lt_of_le hlt' hε).le, zero_smul, sub_zero,
    _root_.map_zero]

/-- `productHomotopyCLM` preserves support inside the closed half-space `E × [0, ∞)`. -/
theorem tsupport_productHomotopyCLM_subset_Ici
    {η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)}
    (hη : tsupport (η : E × ℝ → _) ⊆ univ ×ˢ Ici (0 : ℝ)) :
    tsupport (productHomotopyCLM E F k η : E × ℝ → _) ⊆ univ ×ˢ Ici (0 : ℝ) :=
  tsupport_productHomotopyCLM_subset_Ici_of_le_one zero_le_one hη

/-- `productHomotopyCLM` preserves support inside the open half-space `E × (0, ∞)`. -/
theorem tsupport_productHomotopyCLM_subset_Ioi
    {η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)}
    (hη : tsupport (η : E × ℝ → _) ⊆ univ ×ˢ Ioi (0 : ℝ)) :
    tsupport (productHomotopyCLM E F k η : E × ℝ → _) ⊆ univ ×ˢ Ioi (0 : ℝ) := by
  by_cases hne : (tsupport (η : E × ℝ → _)).Nonempty
  · obtain ⟨_, ⟨p₀, hp₀, rfl⟩, hmin⟩ :=
      (η.hasCompactSupport.image continuous_snd).exists_isMinOn (hne.image Prod.snd) continuousOn_id
    exact (tsupport_productHomotopyCLM_subset_Ici_of_le_one (min_le_right p₀.2 1) fun p hp ↦
      ⟨trivial, (min_le_left p₀.2 1).trans (hmin ⟨p, hp, rfl⟩)⟩).trans
        (prod_mono Subset.rfl fun _ ht ↦ lt_of_lt_of_le (lt_min (hη hp₀).2 zero_lt_one) ht)
  · rw [show η = 0 from TestFunction.ext fun p ↦ image_eq_zero_of_notMem_tsupport
      ((not_nonempty_iff_eq_empty.mp hne).symm ▸ notMem_empty p), _root_.map_zero]
    simp

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private theorem extDerivCLM_cutoffPullback_homotopyMap_eq {m : ℕ} {R : ℝ}
    {χE : 𝓓((⊤ : Opens E), ℝ)} {χt : 𝓓((⊤ : Opens ℝ), ℝ)} {η : TestForm (E × ℝ) F m}
    (hχE : ∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport (η : E × ℝ → _)), χE x = 1)
    (hχt : ∀ᶠ t in 𝓝ˢ (Icc (-R) R), χt t = 1)
    {p : E × ℝ} (hp : p.2 ∈ Icc (-R) R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    TestFunction.extDerivCLM (cutoffPullbackHCLM R χE χt η) (p, u) =
      cutoffPullbackHCLM R χE χt (TestFunction.extDerivCLM η) (p, u) := by
  by_cases hx : p.1 ∈ Prod.fst '' tsupport (η : E × ℝ → _)
  · refine TestFunction.extDerivCLM_cutoffPullbackCLM_apply η ?_
    have h12 : ∀ᶠ q : E × ℝ in 𝓝 p, χt q.2 * χE q.1 = 1 := by
      rw [nhds_prod_eq]
      filter_upwards [(hχE.filter_mono (nhds_le_nhdsSet hx)).prod_mk
        (hχt.filter_mono (nhds_le_nhdsSet hp))] with q hq
      simp [hq.1, hq.2]
    rw [nhds_prod_eq]
    filter_upwards [h12.prod_mk
      (TestFunction.timeCutoff_eventually_eq_one.filter_mono (nhds_le_nhdsSet hu))] with q hq
    simp [prodCutoff_apply, hq.1, hq.2]
  · have hopen : IsOpen (((Prod.fst '' tsupport (η : E × ℝ → _))ᶜ ×ˢ
        (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) :=
      ((η.hasCompactSupport.image continuous_fst).isClosed.isOpen_compl.prod isOpen_univ).prod
        isOpen_univ
    have hev : ⇑(cutoffPullbackHCLM R χE χt η) =ᶠ[𝓝 (p, u)]
        fun _ : (E × ℝ) × ℝ ↦ (0 : ((E × ℝ) × ℝ) [⋀^Fin m]→L[ℝ] F) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨⟨hx, trivial⟩, trivial⟩) fun q hq ↦ by
        ext w
        simp [cutoffPullbackHCLM, TestFunction.cutoffPullbackCLM_apply,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hq.1.1 ⟨homotopyMap R q, hm, rfl⟩]
    rw [TestFunction.extDerivCLM_apply, hev.extDeriv_eq, extDeriv_const_apply]
    ext w
    simp [cutoffPullbackHCLM, TestFunction.cutoffPullbackCLM_apply,
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hx ⟨homotopyMap R (p, u), TestFunction.tsupport_extDerivCLM_subset η hm, rfl⟩]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
private theorem pullback_homotopyMap_sub_endpoints {m : ℕ} {R : ℝ}
    {χE : 𝓓((⊤ : Opens E), ℝ)} {χt : 𝓓((⊤ : Opens ℝ), ℝ)} {η : TestForm (E × ℝ) F m}
    (hRC : Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-R) R)
    (hχE : ∀ x ∈ Prod.fst '' tsupport (η : E × ℝ → _), χE x = 1)
    (hχt : ∀ t ∈ Icc (-R) R, χt t = 1) {p : E × ℝ} (hp : p.2 ∈ Icc (-R) R) :
    TestFunction.pullbackCLM (fun x : E × ℝ ↦ (x, (1 : ℝ)))
        (contDiffOn_id.prodMk contDiffOn_const)
        (TauCeti.isCompact_inter_preimage_prodMk_left prod_Icc_top ⟨zero_le_one, le_rfl⟩)
        (cutoffPullbackHCLM R χE χt η) p -
      TestFunction.pullbackCLM (fun x : E × ℝ ↦ (x, (0 : ℝ)))
        (contDiffOn_id.prodMk contDiffOn_const)
        (TauCeti.isCompact_inter_preimage_prodMk_left prod_Icc_top ⟨le_rfl, zero_le_one⟩)
        (cutoffPullbackHCLM R χE χt η) p = η p := by
  rw [TestFunction.pullbackCLM_prodMk_left_apply (S := Icc 0 1) prod_Icc_top ⟨zero_le_one, le_rfl⟩,
    TestFunction.pullbackCLM_prodMk_left_apply (S := Icc 0 1) prod_Icc_top ⟨le_rfl, zero_le_one⟩]
  have h0 : ((cutoffPullbackHCLM R χE χt η (p, 0)).compContinuousLinearMap
      (.inl ℝ (E × ℝ) ℝ)) = 0 := by
    have hη0 : η (homotopyMap R (p, 0)) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := (hRC ⟨homotopyMap R (p, 0), hm, rfl⟩).1
      simp [homotopyMap] at this
    ext w
    simp [cutoffPullbackHCLM, TestFunction.cutoffPullbackCLM_apply, hη0]
  rw [h0, sub_zero, cutoffPullbackHCLM, TestFunction.cutoffPullbackCLM_apply, prodCutoff_apply,
    TestFunction.timeCutoff_eq_one ⟨zero_le_one, le_rfl⟩, one_mul, hχt p.2 hp, one_mul]
  change (compContinuousLinearMapCLM (.inl ℝ (E × ℝ) ℝ)) (χE p.1 •
    (η (homotopyMap R (p, 1))).compContinuousLinearMap (fderiv ℝ (homotopyMap R) (p, 1))) = η p
  rw [_root_.map_smul, compContinuousLinearMapCLM_apply, show homotopyMap R (p, 1) = p by
      ext <;> simp [homotopyMap], compContinuousLinearMap_compContinuousLinearMap,
    show (fderiv ℝ (homotopyMap (E := E) R) (p, 1)).comp (.inl ℝ (E × ℝ) ℝ) =
      ContinuousLinearMap.id ℝ (E × ℝ) by ext <;> simp [fderiv_homotopyMap],
    show (η p).compContinuousLinearMap (.id ℝ (E × ℝ)) = η p by ext; rfl]
  by_cases hx : p.1 ∈ Prod.fst '' tsupport (η : E × ℝ → _)
  · rw [hχE p.1 hx, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨p, hm, rfl⟩, smul_zero]

omit [FiniteDimensional ℝ E] in
private theorem productHomotopyTerm1CLM_extDeriv_eq {m : ℕ} {R' : ℝ}
    {χE : 𝓓((⊤ : Opens E), ℝ)} {χt : 𝓓((⊤ : Opens ℝ), ℝ)} {η : TestForm (E × ℝ) F m}
    (hχE : ∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport (η : E × ℝ → _)), χE x = 1)
    (hχt : ∀ᶠ t in 𝓝ˢ (Icc (-R') R'), χt t = 1) {p : E × ℝ} (hp : p.2 ∈ Icc (-R') R') :
    productHomotopyTerm1CLM R' χE χt (TestFunction.extDerivCLM η) p =
      (TestFunction.cylinderHomotopyCLM (W := ⊤) (Ω := ⊤) prod_Icc_top ∘L
        TestFunction.extDerivCLM) (cutoffPullbackHCLM R' χE χt η) p := by
  rw [productHomotopyTerm1CLM, ContinuousLinearMap.comp_apply,
    TestFunction.cylinderHomotopyCLM_apply, ContinuousLinearMap.comp_apply,
    TestFunction.cylinderHomotopyCLM_apply]
  exact intervalIntegral.integral_congr fun u hu ↦ by
    rw [uIcc_of_le zero_le_one] at hu
    rw [← extDerivCLM_cutoffPullback_homotopyMap_eq hχE hχt hp hu]

omit [CompleteSpace F] in
private lemma exists_homotopy_cutoffs {m : ℕ} (η : TestForm (E × ℝ) F m) :
    ∃ (R R' : ℝ) (χE : 𝓓((⊤ : Opens E), ℝ)) (χt : 𝓓((⊤ : Opens ℝ), ℝ)),
      2 ≤ R ∧ R < R' ∧ Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-R) R ∧
      Prod.snd '' tsupport (η : E × ℝ → _) ⊆ Ioc (-R') R' ∧
      Prod.snd '' tsupport (TestFunction.extDerivCLM η : E × ℝ → _) ⊆ Ioc (-R') R' ∧
      (∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport (η : E × ℝ → _)), χE x = 1) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (-R') R'), χt t = 1) := by
  obtain ⟨R, R', hR2, hRR', hRC, hRC', hRd', -⟩ := exists_time_window η
  obtain ⟨χE, hχE, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens E)) (n := ⊤)
    (η.hasCompactSupport.image continuous_fst) (subset_coe_top _)
  obtain ⟨χt, hχt, -⟩ := TestFunction.exists_eventually_eq_one (Ω := (⊤ : Opens ℝ)) (n := ⊤)
    isCompact_Icc (subset_coe_top (Icc (-R') R'))
  exact ⟨R, R', χE, χt, hR2, hRR', hRC, hRC', hRd', hχE, hχt⟩

/-- Degree-zero one-step Bott–Tu homotopy identity: `H (d η) = η` for a test `0`-form `η`. -/
theorem productHomotopyCLM_extDerivCLM_zero
    (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin 0]→L[ℝ] F)) :
    productHomotopyCLM E F 0 (TestFunction.extDerivCLM η) = η := by
  obtain ⟨R, R', χE, χt, hR2, hRR', -, hRC', hRd', hχE, hχt⟩ := exists_homotopy_cutoffs η
  ext p : 1
  by_cases hp : p.2 ∈ Icc (-R') R'
  · rw [productHomotopyCLM_apply_aux, ← productHomotopyAuxCLM_apply_eq (by linarith) hRd'
      (fun x hx ↦ hχE.self_of_nhdsSet x
        (image_mono (TestFunction.tsupport_extDerivCLM_subset η) hx))
      (fun t ht ↦ hχt.self_of_nhdsSet t ht) p]
    change productHomotopyTerm1CLM R' χE χt (TestFunction.extDerivCLM η) p -
      productHomotopyTerm2CLM χE χt (TestFunction.extDerivCLM η) p = η p
    rw [show productHomotopyTerm2CLM χE χt (TestFunction.extDerivCLM η) p = 0 by
        simp [productHomotopyTerm2CLM, fiberIntCLM_extDerivCLM_zero], sub_zero,
      productHomotopyTerm1CLM_extDeriv_eq hχE hχt hp,
      TestFunction.cylinderHomotopyCLM_comp_extDerivCLM_finZero]
    exact pullback_homotopyMap_sub_endpoints hRC' (fun x hx ↦ hχE.self_of_nhdsSet x hx)
      (fun t ht ↦ hχt.self_of_nhdsSet t ht) hp
  · rw [productHomotopyCLM_apply_aux, productHomotopyFun_eq_zero_of_notMem_Icc (by linarith)
      (fun x s hs ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hRd' ⟨(x, s), hm, rfl⟩)) hp,
      image_eq_zero_of_notMem_tsupport fun hm ↦ hp (Ioc_subset_Icc_self (hRC' ⟨p, hm, rfl⟩))]

omit [FiniteDimensional ℝ E] in
private theorem productHomotopyTerm2CLM_homotopy {R' : ℝ}
    {χE : 𝓓((⊤ : Opens E), ℝ)} {χt : 𝓓((⊤ : Opens ℝ), ℝ)} {η : TestForm (E × ℝ) F (k + 1)}
    (hχE : ∀ᶠ x in 𝓝ˢ (Prod.fst '' tsupport (η : E × ℝ → _)), χE x = 1)
    (hχt : ∀ᶠ t in 𝓝ˢ (Icc (-R') R'), χt t = 1) {p : E × ℝ} (hpIcc : p.2 ∈ Icc (-R') R') :
    TestFunction.extDerivCLM (productHomotopyTerm2CLM χE χt η) p +
      productHomotopyTerm2CLM χE χt (TestFunction.extDerivCLM η) p =
      wedgeBumpCLM E F k (fiberIntCLM E F k η) p := by
  let fstL := compContinuousLinearMapCLM (F := F) (ι := Fin k) (.fst ℝ E ℝ)
  let Fη := fiberIntCLM E F k η
  by_cases hx : p.1 ∈ Prod.fst '' tsupport (η : E × ℝ → _)
  · have hev : ⇑(productHomotopyTerm2CLM χE χt η) =ᶠ[𝓝 p]
        ((verticalStep ∘ (Prod.snd : E × ℝ → ℝ)) •
          (fstL ∘ (Fη : E → _) ∘ (Prod.fst : E × ℝ → E))) := by
      rw [nhds_prod_eq]
      filter_upwards [(hχE.filter_mono (nhds_le_nhdsSet hx)).prod_mk
        (hχt.filter_mono (nhds_le_nhdsSet hpIcc))] with q hq
      rw [productHomotopyTerm2CLM_apply, hq.1, hq.2, mul_one, one_smul, _root_.map_smul]; rfl
    rw [TestFunction.extDerivCLM_apply, hev.extDeriv_eq, TauCeti.extDeriv_function_smul
      ((contDiff_verticalStep.comp contDiff_snd).differentiable (by simp) p)
      ((fstL.contDiff.comp (Fη.contDiff.comp contDiff_fst)).differentiable (by simp) p)]
    have htermA : alternatizeUncurryFin ((fderiv ℝ (verticalStep ∘ (Prod.snd : E × ℝ → ℝ))
        p).smulRight ((fstL ∘ (Fη : E → _) ∘ (Prod.fst : E × ℝ → E)) p)) =
        wedgeBumpCLM E F k Fη p := by
      rw [((hasDerivAt_verticalStep p.2).comp_hasFDerivAt p hasFDerivAt_snd).fderiv]
      change alternatizeUncurryFin
        ((verticalBump p.2 • ContinuousLinearMap.snd ℝ E ℝ).smulRight (fstL (Fη p.1))) = _
      rw [show (verticalBump p.2 • ContinuousLinearMap.snd ℝ E ℝ).smulRight (fstL (Fη p.1)) =
          verticalBump p.2 • (ContinuousLinearMap.snd ℝ E ℝ).smulRight (fstL (Fη p.1)) from
          ContinuousLinearMap.ext fun _ ↦ by simp [mul_smul],
        alternatizeUncurryFin_smul, wedgeBumpCLM_apply, wedgeDtLeftCLM_apply]; rfl
    have htermB : extDeriv (fstL ∘ (Fη : E → _) ∘ (Prod.fst : E × ℝ → E)) p =
        compContinuousLinearMapCLM (.fst ℝ E ℝ) (TestFunction.extDerivCLM Fη p.1) := by
      rw [extDeriv, ((fstL.hasFDerivAt.comp p (((Fη.contDiff.differentiable (by simp)
          p.1).hasFDerivAt).comp p hasFDerivAt_fst))).fderiv, TestFunction.extDerivCLM_apply,
        extDeriv, compContinuousLinearMapCLM_apply, alternatizeUncurryFin_compContinuousLinearMap]
    rw [htermA, htermB, eq_neg_of_add_eq_zero_left
      (DFunLike.congr_fun (extDerivCLM_fiberIntCLM_add η) p.1), productHomotopyTerm2CLM_apply,
      hχE.self_of_nhdsSet p.1 hx, hχt.self_of_nhdsSet p.2 hpIcc, mul_one, one_smul,
      _root_.map_neg, _root_.map_smul, smul_neg]
    simp only [Function.comp_apply]
    abel
  · have hopen : IsOpen ((Prod.fst '' tsupport (η : E × ℝ → _))ᶜ ×ˢ (univ : Set ℝ)) :=
      (η.hasCompactSupport.image continuous_fst).isClosed.isOpen_compl.prod isOpen_univ
    have hev : ⇑(productHomotopyTerm2CLM χE χt η) =ᶠ[𝓝 p]
        fun _ : E × ℝ ↦ (0 : (E × ℝ) [⋀^Fin k]→L[ℝ] F) :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hx, trivial⟩) fun q hq ↦ by
        change productHomotopyTerm2CLM χE χt η q = 0
        rw [productHomotopyTerm2CLM_apply, image_eq_zero_of_notMem_tsupport fun hm ↦
          hq.1 (tsupport_fiberIntCLM_subset η hm), smul_zero, _root_.map_zero, smul_zero]
    rw [TestFunction.extDerivCLM_apply, hev.extDeriv_eq, extDeriv_const_apply,
      productHomotopyTerm2CLM_apply, image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (image_mono (TestFunction.tsupport_extDerivCLM_subset η)
          (tsupport_fiberIntCLM_subset _ hm)), smul_zero, _root_.map_zero, smul_zero, add_zero,
      wedgeBumpCLM_apply, image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (tsupport_fiberIntCLM_subset η hm), _root_.map_zero, smul_zero]

/-- **One-step Bott–Tu homotopy identity** on `E × ℝ`:
`d (H η) + H (d η) = η - e_* (π_* η)`. -/
theorem extDerivCLM_productHomotopyCLM_add
    (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (k + 1)]→L[ℝ] F)) :
    TestFunction.extDerivCLM (productHomotopyCLM E F k η) +
      productHomotopyCLM E F (k + 1) (TestFunction.extDerivCLM η) =
      η - wedgeBumpCLM E F k (fiberIntCLM E F k η) := by
  obtain ⟨R, R', χE, χt, hR2, hRR', hRC, hRC', hRd', hχE, hχt⟩ := exists_homotopy_cutoffs η
  have hS : productHomotopyCLM E F k η =
      productHomotopyTerm1CLM R' χE χt η - productHomotopyTerm2CLM χE χt η :=
    TestFunction.ext fun p ↦ (productHomotopyAuxCLM_apply_eq (by linarith) hRC'
      (fun x hx ↦ hχE.self_of_nhdsSet x hx) (fun t ht ↦ hχt.self_of_nhdsSet t ht) p).symm
  have hSd : productHomotopyCLM E F (k + 1) (TestFunction.extDerivCLM η) =
      productHomotopyTerm1CLM R' χE χt (TestFunction.extDerivCLM η) -
        productHomotopyTerm2CLM χE χt (TestFunction.extDerivCLM η) :=
    TestFunction.ext fun p ↦ (productHomotopyAuxCLM_apply_eq (by linarith) hRd'
      (fun x hx ↦ hχE.self_of_nhdsSet x
        (image_mono (TestFunction.tsupport_extDerivCLM_subset η) hx))
      (fun t ht ↦ hχt.self_of_nhdsSet t ht) p).symm
  ext p : 1
  simp only [FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply]
  by_cases hp : p.2 ∈ Ioo (-R') R'
  · have hpIcc : p.2 ∈ Icc (-R') R' := Ioo_subset_Icc_self hp
    have hT1 : TestFunction.extDerivCLM (productHomotopyTerm1CLM R' χE χt η) p +
        productHomotopyTerm1CLM R' χE χt (TestFunction.extDerivCLM η) p = η p := by
      rw [productHomotopyTerm1CLM_extDeriv_eq hχE hχt hpIcc,
        TestFunction.cylinderHomotopyCLM_comp_extDerivCLM]
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply]
      change TestFunction.extDerivCLM (productHomotopyTerm1CLM R' χE χt η) p +
        ((TestFunction.pullbackCLM (fun x : E × ℝ ↦ (x, (1 : ℝ)))
            (contDiffOn_id.prodMk contDiffOn_const)
            (TauCeti.isCompact_inter_preimage_prodMk_left prod_Icc_top ⟨zero_le_one, le_rfl⟩)
            (cutoffPullbackHCLM R' χE χt η) p -
          TestFunction.pullbackCLM (fun x : E × ℝ ↦ (x, (0 : ℝ)))
            (contDiffOn_id.prodMk contDiffOn_const)
            (TauCeti.isCompact_inter_preimage_prodMk_left prod_Icc_top ⟨le_rfl, zero_le_one⟩)
            (cutoffPullbackHCLM R' χE χt η) p) -
        TestFunction.extDerivCLM (productHomotopyTerm1CLM R' χE χt η) p) = η p
      rw [pullback_homotopyMap_sub_endpoints hRC' (fun x hx ↦ hχE.self_of_nhdsSet x hx)
        (fun t ht ↦ hχt.self_of_nhdsSet t ht) hpIcc]
      abel
    rw [hS, hSd, _root_.map_sub]
    simp only [FunLike.coe_sub, Pi.sub_apply]
    rw [← hT1, ← productHomotopyTerm2CLM_homotopy hχE hχt hpIcc]
    abel
  · have hη0 : ∀ x s, s ∉ Ioc (-R) R → η (x, s) = 0 := fun x s hs ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hs (hRC ⟨(x, s), hm, rfl⟩)
    have hnotIcc : p.2 ∉ Icc (-R) R := fun h ↦ hp ⟨by linarith [h.1], by linarith [h.2]⟩
    have hvb0 : verticalBump p.2 = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnotIcc <|
      let hI := tsupport_verticalBump_subset_Ioo hm; ⟨by linarith [hI.1], by linarith [hI.2]⟩
    have hev : ⇑(productHomotopyCLM E F k η) =ᶠ[𝓝 p]
        fun _ : E × ℝ ↦ (0 : (E × ℝ) [⋀^Fin k]→L[ℝ] F) :=
      Filter.eventually_of_mem
        ((isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds hnotIcc)
        fun q hq ↦ productHomotopyFun_eq_zero_of_notMem_Icc hR2 hη0 hq
    rw [TestFunction.extDerivCLM_apply, hev.extDeriv_eq, extDeriv_const_apply,
      productHomotopyCLM_apply_aux, productHomotopyFun_eq_zero_of_notMem_Icc hR2 (fun x s hs ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hs ((image_mono
          (TestFunction.tsupport_extDerivCLM_subset η)).trans hRC ⟨(x, s), hm, rfl⟩)) hnotIcc,
      hη0 p.1 p.2 fun hm ↦ hnotIcc (Ioc_subset_Icc_self hm), wedgeBumpCLM_apply, hvb0,
      zero_smul, add_zero, sub_zero]

/-- `productHomotopyCLM` is `ℂ`-linear on `ℂ`-valued test forms. -/
theorem productHomotopyCLM_smul_complex (r : ℕ) (c : ℂ)
    (η : 𝓓((⊤ : Opens (E × ℝ)), (E × ℝ) [⋀^Fin (r + 1)]→L[ℝ] ℂ)) :
    productHomotopyCLM E ℂ r (c • η) = c • productHomotopyCLM E ℂ r η := by
  let Lc : (E [⋀^Fin r]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin r]→L[ℝ] ℂ) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).compContinuousAlternatingMapCLM
      ℝ E ℂ ℂ (Fin r)
  have hLc : ∀ α, Lc α = c • α := fun _ ↦ by ext v; rfl
  ext p : 1
  change productHomotopyFun (⇑(c • η)) p = c • productHomotopyFun (⇑η) p
  unfold productHomotopyFun
  rw [show (∫ s in Iic p.2, contractInlCLM E ℂ r ((c • η) (p.1, s))) =
      c • ∫ s in Iic p.2, contractInlCLM E ℂ r (η (p.1, s)) by
    rw [← hLc, ← Lc.integral_comp_comm (integrable_contractInlCLM_slice r η p.1).integrableOn]
    congr 1 with s,
    show fiberIntFun (⇑(c • η)) p.1 = c • fiberIntFun (⇑η) p.1 from
      DFunLike.congr_fun (fiberIntCLM_smul_complex r c η) p.1,
    smul_comm (verticalStep p.2) c, ← smul_sub]
  ext v
  simp

end ProductHomotopy

end Distribution

end
