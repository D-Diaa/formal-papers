/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczSGD
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Local Polyak–Łojasiewicz Conditions, Negative-Definite Exterior Saddles, and Quadratic Growth

This module develops local Polyak–Łojasiewicz (PL) geometry on real Hilbert spaces, the
strengthened local PL condition with compact local-minimum sets and strictly negative-definite
exterior critical points (`IsLocalPLCirc`), and exterior quadratic growth outside a bounded ball
(`HasQuadraticGrowthOutside`).

## Main declarations

- **Local minimum set**: `Optimization.localMinSet`, `Optimization.globalMin_subset_localMinSet`,
  and `Optimization.gradient_eq_zero_of_mem_localMinSet`.
- **Local Polyak–Łojasiewicz condition**: `Optimization.IsLocallyPolyakLojasiewicz`,
  constancy along connected components of the local minimum set
  (`Optimization.IsLocallyPolyakLojasiewicz.eq_on_connectedComponentIn`), global optimality of
  local minima under connectedness (`Optimization.IsLocallyPolyakLojasiewicz.isMinOn_of_connected`),
  and implication from the global PL condition
  (`Optimization.IsLocallyPolyakLojasiewicz.of_global`).
- **Local PL condition with negative-definite exterior saddles**: `Optimization.IsLocalPLCirc`,
  implication to local PL (`Optimization.IsLocalPLCirc.isLocallyPolyakLojasiewicz`), and strict
  negative definiteness of the Hessian at exterior critical points
  (`Optimization.IsLocalPLCirc.negDef_outside`).
- **Exterior quadratic growth**: `Optimization.HasQuadraticGrowthOutside`, boundedness of the
  reference set (`Optimization.HasQuadraticGrowthOutside.subset_closedBall`), distance lower bound
  (`Optimization.HasQuadraticGrowthOutside.sub_le_infDist`), coercivity
  (`Optimization.HasQuadraticGrowthOutside.coercive`), and cocompact divergence on proper spaces
  (`Optimization.HasQuadraticGrowthOutside.tendsto_cocompact`).
- **Witnesses and sharpness**: the radial quartic potential `Optimization.mexicanHat` on Euclidean
  and finite-dimensional Hilbert spaces (`Optimization.isLocalPLCirc_mexicanHat`,
  `Optimization.hasQuadraticGrowthOutside_mexicanHat`,
  `Optimization.not_convex_localMinSet_mexicanHat`), and the flat quartic counterexample
  (`Optimization.not_isLocallyPolyakLojasiewicz_quartic`,
  `Optimization.not_isLocalPLCirc_quartic`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Local minimum set -/

section LocalMinSet

/-- The set of local minimizers of a real-valued function `g` on a topological space `X`. -/
def localMinSet {X : Type*} [TopologicalSpace X] (g : X → ℝ) : Set X :=
  {x | IsLocalMin g x}

/-- Defining formula for `Optimization.localMinSet`. -/
theorem localMinSet_def {X : Type*} [TopologicalSpace X] (g : X → ℝ) :
    localMinSet g = {x | IsLocalMin g x} := by rfl

/-- Membership characterization for `Optimization.localMinSet`. -/
@[simp, grind =]
theorem mem_localMinSet_iff {X : Type*} [TopologicalSpace X] {g : X → ℝ} {x : X} :
    x ∈ localMinSet g ↔ IsLocalMin g x := by rfl

/-- Every global minimizer of `g` is a local minimizer of `g`. -/
theorem globalMin_subset_localMinSet {X : Type*} [TopologicalSpace X] (g : X → ℝ) :
    {x | IsMinOn g Set.univ x} ⊆ localMinSet g := by
  intro x hx
  rw [mem_localMinSet_iff]
  exact Filter.Eventually.of_forall fun y ↦ hx (Set.mem_univ y)

/-- At a local minimizer of `g` on a real Hilbert space, the gradient vanishes. -/
theorem gradient_eq_zero_of_mem_localMinSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → ℝ} {x : E} (hx : x ∈ localMinSet g) :
    gradient g x = 0 := by
  rw [mem_localMinSet_iff] at hx
  have hf : fderiv ℝ g x = 0 := hx.fderiv_eq_zero
  rw [gradient, hf, map_zero]

end LocalMinSet

/-! ### Local Polyak–Łojasiewicz condition -/

section LocallyPL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The local Polyak–Łojasiewicz condition with parameter `μ`: `g` is `C^1`, `0 < μ`, and every
connected component of `localMinSet g` has an open neighborhood `U` on which `g` attains a minimum
and satisfies `IsPolyakLojasiewiczOn μ (sInf (g '' U)) U g (gradient g)`. -/
def IsLocallyPolyakLojasiewicz (μ : ℝ) (g : E → ℝ) : Prop :=
  ContDiff ℝ 1 g ∧ 0 < μ ∧
    ∀ x ∈ localMinSet g, ∃ U : Set E,
      IsOpen U ∧ connectedComponentIn (localMinSet g) x ⊆ U ∧
      (∃ x₀ ∈ U, IsMinOn g U x₀) ∧
      IsPolyakLojasiewiczOn μ (sInf (g '' U)) U g (gradient g)

/-- Defining formula for `Optimization.IsLocallyPolyakLojasiewicz`. -/
theorem isLocallyPolyakLojasiewicz_def (μ : ℝ) (g : E → ℝ) :
    IsLocallyPolyakLojasiewicz μ g =
      (ContDiff ℝ 1 g ∧ 0 < μ ∧
        ∀ x ∈ localMinSet g, ∃ U : Set E,
          IsOpen U ∧ connectedComponentIn (localMinSet g) x ⊆ U ∧
          (∃ x₀ ∈ U, IsMinOn g U x₀) ∧
          IsPolyakLojasiewiczOn μ (sInf (g '' U)) U g (gradient g)) := by rfl

/-- Unfolding equivalence for `Optimization.IsLocallyPolyakLojasiewicz`. -/
@[simp, grind =]
theorem isLocallyPolyakLojasiewicz_iff {μ : ℝ} {g : E → ℝ} :
    IsLocallyPolyakLojasiewicz μ g ↔
      ContDiff ℝ 1 g ∧ 0 < μ ∧
        ∀ x ∈ localMinSet g, ∃ U : Set E,
          IsOpen U ∧ connectedComponentIn (localMinSet g) x ⊆ U ∧
          (∃ x₀ ∈ U, IsMinOn g U x₀) ∧
          IsPolyakLojasiewiczOn μ (sInf (g '' U)) U g (gradient g) := by rfl

namespace IsLocallyPolyakLojasiewicz

/-- A locally Polyak–Łojasiewicz function is continuously differentiable (`C^1`). -/
theorem contDiff_one {μ : ℝ} {g : E → ℝ} (h : IsLocallyPolyakLojasiewicz μ g) :
    ContDiff ℝ 1 g := (isLocallyPolyakLojasiewicz_iff.1 h).1

/-- The local Polyak–Łojasiewicz parameter `μ` is strictly positive. -/
theorem pos {μ : ℝ} {g : E → ℝ} (h : IsLocallyPolyakLojasiewicz μ g) :
    0 < μ := (isLocallyPolyakLojasiewicz_iff.1 h).2.1

/-- Monotonicity of `IsLocallyPolyakLojasiewicz` in the parameter `0 < μ' ≤ μ`. -/
theorem mono {μ μ' : ℝ} {g : E → ℝ} (h : IsLocallyPolyakLojasiewicz μ g)
    (hμ' : 0 < μ') (hle : μ' ≤ μ) : IsLocallyPolyakLojasiewicz μ' g := by
  rw [isLocallyPolyakLojasiewicz_iff] at h ⊢
  refine ⟨h.1, hμ', fun x hx ↦ ?_⟩
  rcases h.2.2 x hx with ⟨U, hU_open, hU_sub, hU_min, hU_pl⟩
  exact ⟨U, hU_open, hU_sub, hU_min, hU_pl.mono hμ' hle⟩

/-- A locally Polyak–Łojasiewicz function is constant on every connected component of its local
minimum set. -/
theorem eq_on_connectedComponentIn {μ : ℝ} {g : E → ℝ} (h : IsLocallyPolyakLojasiewicz μ g)
    {x y : E} (hx : x ∈ localMinSet g) (hy : y ∈ connectedComponentIn (localMinSet g) x) :
    g y = g x := by
  rcases (isLocallyPolyakLojasiewicz_iff.1 h).2.2 x hx with ⟨U, -, hU_sub, -, hU_pl⟩
  have hx_mem : x ∈ U := hU_sub (mem_connectedComponentIn hx)
  have hy_mem : y ∈ U := hU_sub hy
  have hy_min : y ∈ localMinSet g := connectedComponentIn_subset (localMinSet g) x hy
  have hgx : gradient g x = 0 := gradient_eq_zero_of_mem_localMinSet hx
  have hgy : gradient g y = 0 := gradient_eq_zero_of_mem_localMinSet hy_min
  rw [hU_pl.apply_eq_of_eq_zero hy_mem hgy, hU_pl.apply_eq_of_eq_zero hx_mem hgx]

/-- If `localMinSet g` is connected and `g` attains a global minimum, then every local minimizer
of a locally Polyak–Łojasiewicz function is a global minimizer. -/
theorem isMinOn_of_connected {μ : ℝ} {g : E → ℝ} (h : IsLocallyPolyakLojasiewicz μ g)
    (hconn : IsConnected (localMinSet g)) {x : E} (hx : x ∈ localMinSet g)
    (hmin : ∃ z, IsMinOn g Set.univ z) : IsMinOn g Set.univ x := by
  rcases hmin with ⟨z, hz⟩
  have hz_local : z ∈ localMinSet g := globalMin_subset_localMinSet g hz
  have hz_comp : z ∈ connectedComponentIn (localMinSet g) x := by
    rw [hconn.isPreconnected.connectedComponentIn hx]
    exact hz_local
  have heq : g z = g x := h.eq_on_connectedComponentIn hx hz_comp
  intro w hw
  rw [← heq]
  exact hz hw

/-- A `C^1` function satisfying the global Polyak–Łojasiewicz condition and attaining a global
minimum satisfies `IsLocallyPolyakLojasiewicz`. -/
theorem of_global {μ fStar : ℝ} {g : E → ℝ} (hdiff : ContDiff ℝ 1 g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar g (gradient g))
    (hmin : ∃ x₀, IsMinOn g Set.univ x₀) : IsLocallyPolyakLojasiewicz μ g := by
  have hpl_univ : IsPolyakLojasiewiczOn μ fStar Set.univ g (gradient g) :=
    isPolyakLojasiewiczOn_univ_iff.2 hpl
  rcases hmin with ⟨x₀, hx₀⟩
  have hx₀_grad : gradient g x₀ = 0 :=
    gradient_eq_zero_of_mem_localMinSet (globalMin_subset_localMinSet g hx₀)
  have hgx₀ : g x₀ = fStar := hpl_univ.apply_eq_of_eq_zero (Set.mem_univ x₀) hx₀_grad
  have hsInf : sInf (g '' Set.univ) = fStar := by
    apply IsLeast.csInf_eq
    refine ⟨⟨x₀, Set.mem_univ x₀, hgx₀⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    exact hpl_univ.le_apply (Set.mem_univ y)
  rw [isLocallyPolyakLojasiewicz_iff]
  refine ⟨hdiff, hpl_univ.pos, fun x _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    ⟨x₀, Set.mem_univ x₀, hx₀⟩, ?_⟩⟩
  rwa [hsInf]

end IsLocallyPolyakLojasiewicz

end LocallyPL

/-! ### Local Polyak–Łojasiewicz condition with negative-definite exterior saddles -/

section LocalPLCirc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strengthened local Polyak–Łojasiewicz condition (`IsLocalPLCirc`): `g` is `C^2`, `0 < μ`,
`localMinSet g` is contained in a compact set, each connected component of `localMinSet g` has an
open neighborhood `N x` where `g` is `C^4`, attains a minimum, and satisfies the local PL condition
with parameter `μ`, and every stationary point outside `⋃ x ∈ localMinSet g, N x` has strictly
negative-definite Hessian. -/
def IsLocalPLCirc (μ : ℝ) (g : E → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ 0 < μ ∧
    (∃ K : Set E, IsCompact K ∧ localMinSet g ⊆ K) ∧
    ∃ N : E → Set E,
      (∀ x ∈ localMinSet g,
        IsOpen (N x) ∧ connectedComponentIn (localMinSet g) x ⊆ N x ∧
        ContDiffOn ℝ 4 g (N x) ∧ (∃ x₀ ∈ N x, IsMinOn g (N x) x₀) ∧
        IsPolyakLojasiewiczOn μ (sInf (g '' N x)) (N x) g (gradient g)) ∧
      (∀ y : E, y ∉ (⋃ x ∈ localMinSet g, N x) → gradient g y = 0 →
        ∀ v : E, v ≠ 0 → ⟪fderiv ℝ (gradient g) y v, v⟫_ℝ < 0)

/-- Defining formula for `Optimization.IsLocalPLCirc`. -/
theorem isLocalPLCirc_def (μ : ℝ) (g : E → ℝ) :
    IsLocalPLCirc μ g =
      (ContDiff ℝ 2 g ∧ 0 < μ ∧
        (∃ K : Set E, IsCompact K ∧ localMinSet g ⊆ K) ∧
        ∃ N : E → Set E,
          (∀ x ∈ localMinSet g,
            IsOpen (N x) ∧ connectedComponentIn (localMinSet g) x ⊆ N x ∧
            ContDiffOn ℝ 4 g (N x) ∧ (∃ x₀ ∈ N x, IsMinOn g (N x) x₀) ∧
            IsPolyakLojasiewiczOn μ (sInf (g '' N x)) (N x) g (gradient g)) ∧
          (∀ y : E, y ∉ (⋃ x ∈ localMinSet g, N x) → gradient g y = 0 →
            ∀ v : E, v ≠ 0 → ⟪fderiv ℝ (gradient g) y v, v⟫_ℝ < 0)) := by rfl

/-- Unfolding equivalence for `Optimization.IsLocalPLCirc`. -/
@[simp, grind =]
theorem isLocalPLCirc_iff {μ : ℝ} {g : E → ℝ} :
    IsLocalPLCirc μ g ↔
      ContDiff ℝ 2 g ∧ 0 < μ ∧
        (∃ K : Set E, IsCompact K ∧ localMinSet g ⊆ K) ∧
        ∃ N : E → Set E,
          (∀ x ∈ localMinSet g,
            IsOpen (N x) ∧ connectedComponentIn (localMinSet g) x ⊆ N x ∧
            ContDiffOn ℝ 4 g (N x) ∧ (∃ x₀ ∈ N x, IsMinOn g (N x) x₀) ∧
            IsPolyakLojasiewiczOn μ (sInf (g '' N x)) (N x) g (gradient g)) ∧
          (∀ y : E, y ∉ (⋃ x ∈ localMinSet g, N x) → gradient g y = 0 →
            ∀ v : E, v ≠ 0 → ⟪fderiv ℝ (gradient g) y v, v⟫_ℝ < 0) := by rfl

namespace IsLocalPLCirc

/-- A function satisfying `IsLocalPLCirc` is twice continuously differentiable (`C^2`). -/
theorem contDiff_two {μ : ℝ} {g : E → ℝ} (h : IsLocalPLCirc μ g) :
    ContDiff ℝ 2 g := (isLocalPLCirc_iff.1 h).1

/-- The parameter `μ` in `IsLocalPLCirc` is strictly positive. -/
theorem pos {μ : ℝ} {g : E → ℝ} (h : IsLocalPLCirc μ g) :
    0 < μ := (isLocalPLCirc_iff.1 h).2.1

/-- The local minimum set of an `IsLocalPLCirc` function is contained in a compact set. -/
theorem exists_isCompact_superset {μ : ℝ} {g : E → ℝ} (h : IsLocalPLCirc μ g) :
    ∃ K : Set E, IsCompact K ∧ localMinSet g ⊆ K := (isLocalPLCirc_iff.1 h).2.2.1

/-- `IsLocalPLCirc` implies `IsLocallyPolyakLojasiewicz` with the same parameter `μ`. -/
theorem isLocallyPolyakLojasiewicz {μ : ℝ} {g : E → ℝ} (h : IsLocalPLCirc μ g) :
    IsLocallyPolyakLojasiewicz μ g := by
  rcases (isLocalPLCirc_iff.1 h).2.2.2 with ⟨N, hN, -⟩
  rw [isLocallyPolyakLojasiewicz_iff]
  refine ⟨h.contDiff_two.of_le (by norm_num), h.pos, fun x hx ↦ ?_⟩
  rcases hN x hx with ⟨hopen, hsub, -, hmin, hpl⟩
  exact ⟨N x, hopen, hsub, hmin, hpl⟩

/-- Monotonicity of `IsLocalPLCirc` in the parameter `0 < μ' ≤ μ`. -/
theorem mono {μ μ' : ℝ} {g : E → ℝ} (h : IsLocalPLCirc μ g)
    (hμ' : 0 < μ') (hle : μ' ≤ μ) : IsLocalPLCirc μ' g := by
  rcases (isLocalPLCirc_iff.1 h).2.2.2 with ⟨N, hN, hneg⟩
  rw [isLocalPLCirc_iff]
  refine ⟨h.contDiff_two, hμ', h.exists_isCompact_superset, N, fun x hx ↦ ?_, hneg⟩
  rcases hN x hx with ⟨hopen, hsub, hc4, hmin, hpl⟩
  exact ⟨hopen, hsub, hc4, hmin, hpl.mono hμ' hle⟩

/-- Every critical point of an `IsLocalPLCirc` function that is not a local minimizer has strictly
negative-definite Hessian (independently of the choice of PL neighborhoods `N`). -/
theorem negDef_outside {μ : ℝ} {g : E → ℝ} (h : IsLocalPLCirc μ g)
    {y : E} (hy : y ∉ localMinSet g) (hgrad : gradient g y = 0)
    (v : E) (hv : v ≠ 0) : ⟪fderiv ℝ (gradient g) y v, v⟫_ℝ < 0 := by
  rcases (isLocalPLCirc_iff.1 h).2.2.2 with ⟨N, hN, hneg⟩
  have hy_out : y ∉ ⋃ x ∈ localMinSet g, N x := by
    intro hmem
    rcases Set.mem_iUnion₂.1 hmem with ⟨x, hx, hyNx⟩
    rcases hN x hx with ⟨hopen, -, -, -, hpl⟩
    have hgy : g y = sInf (g '' N x) := hpl.apply_eq_of_eq_zero hyNx hgrad
    have hmin_y : IsLocalMin g y := by
      filter_upwards [hopen.mem_nhds hyNx] with z hz
      rw [hgy]
      exact hpl.le_apply hz
    exact hy hmin_y
  exact hneg y hy_out hgrad v hv

end IsLocalPLCirc

end LocalPLCirc

/-! ### Exterior quadratic growth -/

section QuadraticGrowthOutside

variable {E : Type*} [NormedAddCommGroup E]

/-- Exterior quadratic growth outside radius `D` with constant `μ_qg` relative to a reference set
`S ⊆ closedBall 0 D`: `0 < D`, `0 < μ_qg`, `S` lies in `closedBall 0 D`, `g` attains a global
minimum, and `(μ_qg / 2) * infDist x S ^ 2 ≤ g x - sInf (range g)` whenever `D ≤ ‖x‖`. -/
def HasQuadraticGrowthOutside (D μ_qg : ℝ) (S : Set E) (g : E → ℝ) : Prop :=
  0 < D ∧ 0 < μ_qg ∧ (∀ x ∈ S, ‖x‖ ≤ D) ∧ (∃ z₀, IsMinOn g Set.univ z₀) ∧
    ∀ x : E, D ≤ ‖x‖ → (μ_qg / 2) * Metric.infDist x S ^ 2 ≤ g x - sInf (Set.range g)

/-- Defining formula for `Optimization.HasQuadraticGrowthOutside`. -/
theorem hasQuadraticGrowthOutside_def (D μ_qg : ℝ) (S : Set E) (g : E → ℝ) :
    HasQuadraticGrowthOutside D μ_qg S g =
      (0 < D ∧ 0 < μ_qg ∧ (∀ x ∈ S, ‖x‖ ≤ D) ∧ (∃ z₀, IsMinOn g Set.univ z₀) ∧
        ∀ x : E, D ≤ ‖x‖ →
          (μ_qg / 2) * Metric.infDist x S ^ 2 ≤ g x - sInf (Set.range g)) := by rfl

/-- Unfolding equivalence for `Optimization.HasQuadraticGrowthOutside`. -/
@[simp, grind =]
theorem hasQuadraticGrowthOutside_iff {D μ_qg : ℝ} {S : Set E} {g : E → ℝ} :
    HasQuadraticGrowthOutside D μ_qg S g ↔
      0 < D ∧ 0 < μ_qg ∧ (∀ x ∈ S, ‖x‖ ≤ D) ∧ (∃ z₀, IsMinOn g Set.univ z₀) ∧
        ∀ x : E, D ≤ ‖x‖ →
          (μ_qg / 2) * Metric.infDist x S ^ 2 ≤ g x - sInf (Set.range g) := by rfl

namespace HasQuadraticGrowthOutside

/-- The radius `D` is strictly positive. -/
theorem pos_radius {D μ_qg : ℝ} {S : Set E} {g : E → ℝ}
    (h : HasQuadraticGrowthOutside D μ_qg S g) : 0 < D :=
  (hasQuadraticGrowthOutside_iff.1 h).1

/-- The quadratic-growth parameter `μ_qg` is strictly positive. -/
theorem pos_param {D μ_qg : ℝ} {S : Set E} {g : E → ℝ}
    (h : HasQuadraticGrowthOutside D μ_qg S g) : 0 < μ_qg :=
  (hasQuadraticGrowthOutside_iff.1 h).2.1

/-- The reference set `S` is contained in the closed ball of radius `D` around `0`. -/
theorem subset_closedBall {D μ_qg : ℝ} {S : Set E} {g : E → ℝ}
    (h : HasQuadraticGrowthOutside D μ_qg S g) : S ⊆ Metric.closedBall 0 D := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hasQuadraticGrowthOutside_iff.1 h).2.2.1 x hx

/-- For nonempty `S ⊆ closedBall 0 D`, every `x` satisfies `‖x‖ - D ≤ Metric.infDist x S`. -/
theorem sub_le_infDist {D μ_qg : ℝ} {S : Set E} {g : E → ℝ}
    (h : HasQuadraticGrowthOutside D μ_qg S g) (hS : S.Nonempty) {x : E} :
    ‖x‖ - D ≤ Metric.infDist x S := by
  rw [Metric.le_infDist hS]
  intro s hs
  have hsD : ‖s‖ ≤ D := (hasQuadraticGrowthOutside_iff.1 h).2.2.1 s hs
  have htri : ‖x‖ - ‖s‖ ≤ ‖x - s‖ := norm_sub_norm_le x s
  rw [dist_eq_norm]
  linarith

/-- Exterior quadratic growth relative to a nonempty set `S` implies norm-coercivity of `g`:
for every threshold `M`, there is `R` such that `R ≤ ‖x‖ → M ≤ g x`. -/
theorem coercive {D μ_qg : ℝ} {S : Set E} {g : E → ℝ}
    (h : HasQuadraticGrowthOutside D μ_qg S g) (hS : S.Nonempty) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ x : E, R ≤ ‖x‖ → M ≤ g x := by
  intro M
  have hμ : 0 < μ_qg := h.pos_param
  set m := sInf (Set.range g)
  set t := max 0 (Real.sqrt (2 * (M - m) / μ_qg))
  refine ⟨D + t, fun x hx ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have hxD : D ≤ ‖x‖ := by linarith
  have hdist : t ≤ Metric.infDist x S := by
    have := h.sub_le_infDist hS (x := x)
    linarith
  have hsq : t ^ 2 ≤ Metric.infDist x S ^ 2 :=
    pow_le_pow_left₀ ht_nonneg hdist 2
  have hqg := (hasQuadraticGrowthOutside_iff.1 h).2.2.2.2 x hxD
  have hμ2 : 0 < μ_qg / 2 := half_pos hμ
  have h1 : (μ_qg / 2) * t ^ 2 ≤ g x - m :=
    (mul_le_mul_of_nonneg_left hsq hμ2.le).trans hqg
  have h2 : M - m ≤ (μ_qg / 2) * t ^ 2 := by
    by_cases hMm : M - m ≤ 0
    · exact hMm.trans (mul_nonneg hμ2.le (sq_nonneg t))
    · push Not at hMm
      have hdiv_nonneg : 0 ≤ 2 * (M - m) / μ_qg := by positivity
      have hsqrt_le : Real.sqrt (2 * (M - m) / μ_qg) ≤ t := le_max_right _ _
      have hsq_ge : 2 * (M - m) / μ_qg ≤ t ^ 2 := by
        calc 2 * (M - m) / μ_qg
            = Real.sqrt (2 * (M - m) / μ_qg) ^ 2 := (Real.sq_sqrt hdiv_nonneg).symm
          _ ≤ t ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have hμ_ne : μ_qg ≠ 0 := hμ.ne'
      calc M - m
          = (μ_qg / 2) * (2 * (M - m) / μ_qg) := by field_simp [hμ_ne]
        _ ≤ (μ_qg / 2) * t ^ 2 := mul_le_mul_of_nonneg_left hsq_ge hμ2.le
  linarith

/-- On a proper normed space (for instance any finite-dimensional real normed space), exterior
quadratic growth relative to a nonempty set `S` implies `g(x) → +∞` along `Filter.cocompact E`. -/
theorem tendsto_cocompact [ProperSpace E] {D μ_qg : ℝ} {S : Set E} {g : E → ℝ}
    (h : HasQuadraticGrowthOutside D μ_qg S g) (hS : S.Nonempty) :
    Tendsto g (Filter.cocompact E) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  rcases h.coercive hS M with ⟨R, hR⟩
  have hmem : (Metric.closedBall (0 : E) R)ᶜ ∈ Filter.cocompact E :=
    (isCompact_closedBall (0 : E) R).compl_mem_cocompact
  filter_upwards [hmem] with x hx
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hR x hx.le

end HasQuadraticGrowthOutside

end QuadraticGrowthOutside

/-! ### Nontrivial radial quartic witness and flat quartic counterexample -/

section Witnesses

/-- Radial quartic ("Mexican hat") potential `x ↦ (1 / 4) * (‖x‖ ^ 2 - R ^ 2) ^ 2` on a normed
additive commutative group `E`. -/
def mexicanHat {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) : ℝ :=
  (1 / 4 : ℝ) * (‖x‖ ^ 2 - R ^ 2) ^ 2

/-- Defining formula for `Optimization.mexicanHat`. -/
theorem mexicanHat_def {E : Type*} [NormedAddCommGroup E] (R : ℝ) :
    mexicanHat (E := E) R = fun x : E ↦ (1 / 4 : ℝ) * (‖x‖ ^ 2 - R ^ 2) ^ 2 := by rfl

/-- Evaluation formula for `Optimization.mexicanHat`. -/
@[simp, grind =]
theorem mexicanHat_apply {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) :
    mexicanHat R x = (1 / 4 : ℝ) * (‖x‖ ^ 2 - R ^ 2) ^ 2 := by rfl

/-- The radial quartic potential `mexicanHat R` is everywhere nonnegative. -/
theorem mexicanHat_nonneg {E : Type*} [NormedAddCommGroup E] (R : ℝ) (x : E) :
    0 ≤ mexicanHat R x := by
  rw [mexicanHat_apply]
  positivity

private theorem hasFDerivAt_norm_sq_real
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ⟪y, y⟫_ℝ) ((2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
    ext v
    simp [real_inner_comm, two_mul]
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (real_inner_self_eq_norm_sq y).symm)

/-- Smoothness (`ContDiff ℝ n`) of `mexicanHat R` on any real inner product space. -/
theorem contDiff_mexicanHat
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (mexicanHat (E := E) R) := by
  have hnorm_sq : ContDiff ℝ n (fun y : E ↦ ‖y‖ ^ 2) := by
    have h : (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ⟪y, y⟫_ℝ := by
      ext y
      exact (real_inner_self_eq_norm_sq y).symm
    rw [h]
    exact contDiff_id.inner ℝ contDiff_id
  rw [mexicanHat_def]
  exact contDiff_const.mul ((hnorm_sq.sub contDiff_const).pow 2)

/-- Exact Fréchet derivative of `mexicanHat R` on a real inner product space. -/
theorem hasFDerivAt_mexicanHat
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) (x : E) :
    HasFDerivAt (mexicanHat R) (innerSL ℝ ((‖x‖ ^ 2 - R ^ 2) • x)) x := by
  have hsub : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 - R ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasFDerivAt_norm_sq_real x).sub_const (R ^ 2)
  have hpow : HasFDerivAt (fun y : E ↦ (‖y‖ ^ 2 - R ^ 2) ^ 2)
      ((2 * (‖x‖ ^ 2 - R ^ 2)) • ((2 : ℝ) • innerSL ℝ x)) x := by
    simpa [pow_one] using hsub.pow 2
  have hmul : HasFDerivAt (mexicanHat R)
      ((1 / 4 : ℝ) • ((2 * (‖x‖ ^ 2 - R ^ 2)) • ((2 : ℝ) • innerSL ℝ x))) x := by
    simpa [mexicanHat_def] using hpow.const_mul (1 / 4 : ℝ)
  convert hmul using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- Exact gradient of `mexicanHat R` on a real Hilbert space. -/
theorem gradient_mexicanHat
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : ℝ) (x : E) :
    gradient (mexicanHat R) x = (‖x‖ ^ 2 - R ^ 2) • x := by
  have hgrad : HasGradientAt (mexicanHat R) ((‖x‖ ^ 2 - R ^ 2) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := hasFDerivAt_mexicanHat R x
    convert h using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

/-- At the origin, the Fréchet derivative of `gradient (mexicanHat R)` is `(-R ^ 2) • id`. -/
theorem fderiv_gradient_mexicanHat_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (R : ℝ) :
    fderiv ℝ (gradient (mexicanHat (E := E) R)) 0 = (-R ^ 2) • ContinuousLinearMap.id ℝ E := by
  have hfun : gradient (mexicanHat (E := E) R) =
      (fun y : E ↦ ‖y‖ ^ 2 - R ^ 2) • fun y : E ↦ y := by
    ext x
    exact gradient_mexicanHat R x
  rw [hfun]
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 - R ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using (hasFDerivAt_norm_sq_real (0 : E)).sub_const (R ^ 2)
  have h2 : HasFDerivAt (fun y : E ↦ y) (ContinuousLinearMap.id ℝ E) 0 := hasFDerivAt_id 0
  have hsmul := h1.smul h2
  rw [hsmul.fderiv]
  ext v
  simp

private theorem exists_unit_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : ∃ u : E, ‖u‖ = 1 := by
  rcases exists_ne (0 : E) with ⟨w, hw⟩
  refine ⟨‖w‖⁻¹ • w, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

/-- On any nontrivial real Hilbert space, the local minimum set of `mexicanHat R` (`R > 0`) is
precisely the sphere `Metric.sphere 0 R`. -/
theorem localMinSet_mexicanHat
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {R : ℝ} (hR : 0 < R) :
    localMinSet (mexicanHat (E := E) R) = Metric.sphere (0 : E) R := by
  ext x
  constructor
  · intro hx
    have hgrad : gradient (mexicanHat R) x = 0 := gradient_eq_zero_of_mem_localMinSet hx
    rw [gradient_mexicanHat, smul_eq_zero] at hgrad
    rcases hgrad with hnorm | rfl
    · rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.1 hnorm
      have habs : |‖x‖| = |R| := (sq_eq_sq_iff_abs_eq_abs ‖x‖ R).1 hsq
      simpa [abs_of_nonneg (norm_nonneg x), abs_of_pos hR] using habs
    · exfalso
      rcases exists_unit_vector (E := E) with ⟨u, hu⟩
      rw [mem_localMinSet_iff, IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hx
      rcases hx with ⟨ε, hε, hmin⟩
      set t := min (ε / 2) (R / 2)
      have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hR)
      have ht_lt_ε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      have ht_lt_R : t < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
      have hmem : dist (t • u) 0 < ε := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu, mul_one]
        exact ht_lt_ε
      have hle := hmin hmem
      simp only [mexicanHat_apply, norm_zero, zero_pow two_ne_zero, zero_sub, neg_sq,
        norm_smul, Real.norm_of_nonneg ht_pos.le, hu, mul_one] at hle
      have hlt : (t ^ 2 - R ^ 2) ^ 2 < (R ^ 2) ^ 2 := by
        have h1 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        have h2 : t ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) ht_lt_R
        nlinarith
      linarith
  · intro hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    apply globalMin_subset_localMinSet
    intro y _
    rw [mexicanHat_apply, hx, sub_self, zero_pow two_ne_zero, mul_zero]
    exact mexicanHat_nonneg R y

/-- On any nontrivial finite-dimensional real Hilbert space, `mexicanHat R` (`R > 0`) satisfies
`IsLocalPLCirc (R ^ 2 / 2)`. -/
theorem isLocalPLCirc_mexicanHat_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [Nontrivial E] {R : ℝ} (hR : 0 < R) :
    IsLocalPLCirc (R ^ 2 / 2) (mexicanHat (E := E) R) := by
  have hminSet : localMinSet (mexicanHat (E := E) R) = Metric.sphere (0 : E) R :=
    localMinSet_mexicanHat hR
  have hμ : 0 < R ^ 2 / 2 := by positivity
  rw [isLocalPLCirc_iff]
  refine ⟨contDiff_mexicanHat R 2, hμ,
    ⟨Metric.sphere (0 : E) R, isCompact_sphere 0 R, hminSet.le⟩,
    fun _ ↦ {z : E | R / 2 < ‖z‖}, ?_, ?_⟩
  · intro x hx
    have hx_norm : ‖x‖ = R := by
      rw [hminSet, Metric.mem_sphere, dist_zero_right] at hx
      exact hx
    have hopen : IsOpen {z : E | R / 2 < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have hsub : connectedComponentIn (localMinSet (mexicanHat R)) x ⊆ {z : E | R / 2 < ‖z‖} := by
      intro z hz
      have hz_min : z ∈ Metric.sphere (0 : E) R := by
        rw [← hminSet]
        exact connectedComponentIn_subset _ x hz
      rw [Metric.mem_sphere, dist_zero_right] at hz_min
      change R / 2 < ‖z‖
      linarith
    have hx_mem : x ∈ {z : E | R / 2 < ‖z‖} := by
      change R / 2 < ‖x‖
      linarith
    have hgx_zero : mexicanHat R x = 0 := by
      rw [mexicanHat_apply, hx_norm, sub_self, zero_pow two_ne_zero, mul_zero]
    have hmin_on : IsMinOn (mexicanHat R) {z : E | R / 2 < ‖z‖} x := by
      intro z _
      rw [hgx_zero]
      exact mexicanHat_nonneg R z
    have hsInf : sInf (mexicanHat R '' {z : E | R / 2 < ‖z‖}) = 0 := by
      apply IsLeast.csInf_eq
      refine ⟨⟨x, hx_mem, hgx_zero⟩, ?_⟩
      rintro _ ⟨z, -, rfl⟩
      exact mexicanHat_nonneg R z
    refine ⟨hopen, hsub, (contDiff_mexicanHat R 4).contDiffOn, ⟨x, hx_mem, hmin_on⟩, ?_⟩
    rw [hsInf, isPolyakLojasiewiczOn_iff]
    refine ⟨hμ, fun z hz ↦ ⟨mexicanHat_nonneg R z, ?_⟩⟩
    rw [sub_zero, mexicanHat_apply, gradient_mexicanHat, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hz_gt : R / 2 < ‖z‖ := hz
    have hsq : R ^ 2 / 4 ≤ ‖z‖ ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (‖z‖ ^ 2 - R ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  · intro y hy hgrad v hv
    rcases exists_unit_vector (E := E) with ⟨u, hu⟩
    have hRu_mem : R • u ∈ localMinSet (mexicanHat (E := E) R) := by
      rw [hminSet, Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg hR.le, hu, mul_one]
    have hy_le : ‖y‖ ≤ R / 2 := by
      by_contra hlt
      push Not at hlt
      exact hy (Set.mem_iUnion₂.2 ⟨R • u, hRu_mem, hlt⟩)
    rw [gradient_mexicanHat, smul_eq_zero] at hgrad
    have hy_zero : y = 0 := by
      rcases hgrad with hsq | hy0
      · exfalso
        have : ‖y‖ ^ 2 = R ^ 2 := sub_eq_zero.1 hsq
        have : ‖y‖ ^ 2 ≤ (R / 2) ^ 2 := by nlinarith [norm_nonneg y]
        nlinarith
      · exact hy0
    rw [hy_zero, fderiv_gradient_mexicanHat_zero, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    nlinarith [sq_pos_of_pos hR]

/-- For every dimension `d ≥ 2` and radius `R > 0`, the radial quartic potential `mexicanHat R` on
`EuclideanSpace ℝ (Fin d)` satisfies `IsLocalPLCirc (R ^ 2 / 2)`. -/
theorem isLocalPLCirc_mexicanHat {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    IsLocalPLCirc (R ^ 2 / 2) (mexicanHat (E := EuclideanSpace ℝ (Fin d)) R) := by
  have : NeZero d := ⟨by omega⟩
  exact isLocalPLCirc_mexicanHat_of_finiteDimensional hR

/-- On any nontrivial real inner product space, `mexicanHat R` (`R > 0`) satisfies exterior
quadratic growth outside radius `2 * R` with parameter `R ^ 2 / 2` relative to `Metric.sphere 0 R`.
-/
theorem hasQuadraticGrowthOutside_mexicanHat
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {R : ℝ} (hR : 0 < R) :
    HasQuadraticGrowthOutside (2 * R) (R ^ 2 / 2) (Metric.sphere (0 : E) R)
      (mexicanHat (E := E) R) := by
  rcases exists_unit_vector (E := E) with ⟨u, hu⟩
  have hRu_norm : ‖R • u‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one]
  have hRu_zero : mexicanHat R (R • u) = 0 := by
    rw [mexicanHat_apply, hRu_norm, sub_self, zero_pow two_ne_zero, mul_zero]
  have hmin : IsMinOn (mexicanHat R) Set.univ (R • u) := by
    intro y _
    rw [hRu_zero]
    exact mexicanHat_nonneg R y
  have hsInf : sInf (Set.range (mexicanHat (E := E) R)) = 0 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨R • u, hRu_zero⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact mexicanHat_nonneg R y
  rw [hasQuadraticGrowthOutside_iff]
  refine ⟨by positivity, by positivity, ?_, ⟨R • u, hmin⟩, ?_⟩
  · intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    linarith
  · intro x hx
    rw [hsInf, sub_zero, mexicanHat_apply]
    have hx_pos : 0 < ‖x‖ := by linarith
    have hs_mem : (R / ‖x‖) • x ∈ Metric.sphere (0 : E) R := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hx_pos.ne']
    have hdist_le : Metric.infDist x (Metric.sphere (0 : E) R) ≤ ‖x‖ - R := by
      calc Metric.infDist x (Metric.sphere (0 : E) R)
          ≤ dist x ((R / ‖x‖) • x) := Metric.infDist_le_dist_of_mem hs_mem
        _ = ‖x - (R / ‖x‖) • x‖ := dist_eq_norm _ _
        _ = ‖(1 - R / ‖x‖) • x‖ := by rw [sub_smul, one_smul]
        _ = |1 - R / ‖x‖| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = (1 - R / ‖x‖) * ‖x‖ := by
              have h1 : 0 ≤ 1 - R / ‖x‖ := by
                rw [sub_nonneg, div_le_one hx_pos]
                linarith
              rw [abs_of_nonneg h1]
        _ = ‖x‖ - R := by field_simp [hx_pos.ne']
    have hdist_sq : Metric.infDist x (Metric.sphere (0 : E) R) ^ 2 ≤ (‖x‖ - R) ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
    have hfactor : (‖x‖ ^ 2 - R ^ 2) ^ 2 = (‖x‖ + R) ^ 2 * (‖x‖ - R) ^ 2 := by ring
    rw [hfactor]
    have hcoeff : R ^ 2 / 2 / 2 ≤ (1 / 4 : ℝ) * (‖x‖ + R) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (‖x‖ - R) ^ 2 := sq_nonneg _
    nlinarith

/-- For `d ≥ 2` and `R > 0`, the local minimum set of `mexicanHat R` on `EuclideanSpace ℝ (Fin d)`
is nontrivial and nonconvex. -/
theorem not_convex_localMinSet_mexicanHat {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    (localMinSet (mexicanHat (E := EuclideanSpace ℝ (Fin d)) R)).Nontrivial ∧
      ¬ Convex ℝ (localMinSet (mexicanHat (E := EuclideanSpace ℝ (Fin d)) R)) := by
  have : NeZero d := ⟨by omega⟩
  rw [localMinSet_mexicanHat hR]
  rcases exists_unit_vector (E := EuclideanSpace ℝ (Fin d)) with ⟨u, hu⟩
  have hpos_mem : R • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le, hu, mul_one]
  have hneg_mem : -(R • u) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hR.le, hu, mul_one]
  have hne : R • u ≠ -(R • u) := by
    intro heq
    have h2 : (2 : ℝ) • (R • u) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 heq
    have hnorm : ‖(2 : ℝ) • (R • u)‖ = 0 := by rw [h2, norm_zero]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg hR.le, hu, mul_one] at hnorm
    linarith
  refine ⟨⟨R • u, hpos_mem, -(R • u), hneg_mem, hne⟩, fun hconv ↦ ?_⟩
  have hmid := hconv hpos_mem hneg_mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • (R • u) + (1 / 2 : ℝ) • (-(R • u)) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hzero, Metric.mem_sphere, dist_zero_right, norm_zero] at hmid
  linarith

/-- Sharpness counterexample: the flat quartic `x ↦ x ^ 4` on `ℝ` fails
`IsLocallyPolyakLojasiewicz μ` for every `μ : ℝ`. -/
theorem not_isLocallyPolyakLojasiewicz_quartic (μ : ℝ) :
    ¬ IsLocallyPolyakLojasiewicz μ (fun x : ℝ ↦ x ^ 4) := by
  intro h
  have hμ : 0 < μ := h.pos
  have h0_min : (0 : ℝ) ∈ localMinSet (fun x : ℝ ↦ x ^ 4) := by
    apply globalMin_subset_localMinSet
    intro x _
    have hx4 : 0 ≤ x ^ 4 := by positivity
    simpa using hx4
  rcases (isLocallyPolyakLojasiewicz_iff.1 h).2.2 0 h0_min with ⟨U, hU_open, hU_sub, -, hU_pl⟩
  have h0U : (0 : ℝ) ∈ U := hU_sub (mem_connectedComponentIn h0_min)
  have hsInf : sInf ((fun x : ℝ ↦ x ^ 4) '' U) = 0 := by
    apply IsLeast.csInf_eq
    refine ⟨⟨0, h0U, by norm_num⟩, ?_⟩
    rintro _ ⟨x, -, rfl⟩
    positivity
  rw [hsInf] at hU_pl
  rcases Metric.isOpen_iff.1 hU_open 0 h0U with ⟨ε, hε, hball⟩
  set t := min (ε / 2) (Real.sqrt (μ / 16))
  have ht_pos : 0 < t := lt_min (half_pos hε) (Real.sqrt_pos.2 (by positivity))
  have ht_lt_ε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have htU : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt_ε
  have hgrad : gradient (fun x : ℝ ↦ x ^ 4) t = 4 * t ^ 3 := by
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * t ^ 3) t := by
      simpa using (hasDerivAt_pow 4 t)
    exact hd.hasGradientAt'.gradient
  have hineq := hU_pl.two_mul_sub_le_norm_sq htU
  rw [sub_zero, hgrad, Real.norm_eq_abs, sq_abs] at hineq
  have ht_sq : t ^ 2 ≤ μ / 16 := by
    calc t ^ 2
        ≤ Real.sqrt (μ / 16) ^ 2 := pow_le_pow_left₀ ht_pos.le (min_le_right _ _) 2
      _ = μ / 16 := Real.sq_sqrt (by positivity)
  have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
  have hstep : 16 * t ^ 6 = 16 * t ^ 2 * t ^ 4 := by ring
  have hstep2 : (4 * t ^ 3) ^ 2 = 16 * t ^ 6 := by ring
  rw [hstep2, hstep] at hineq
  have hbound : 16 * t ^ 2 * t ^ 4 ≤ μ * t ^ 4 := by
    have h16 : 16 * t ^ 2 ≤ μ := by linarith
    exact mul_le_mul_of_nonneg_right h16 ht4_pos.le
  nlinarith

/-- Sharpness counterexample: the flat quartic `x ↦ x ^ 4` on `ℝ` fails `IsLocalPLCirc μ` for
every `μ : ℝ`. -/
theorem not_isLocalPLCirc_quartic (μ : ℝ) :
    ¬ IsLocalPLCirc μ (fun x : ℝ ↦ x ^ 4) := fun h ↦
  not_isLocallyPolyakLojasiewicz_quartic μ h.isLocallyPolyakLojasiewicz

end Witnesses

end Optimization
