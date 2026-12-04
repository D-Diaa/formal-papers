/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MetricViscosity.Comparison
public import PaperLib.Analysis.PDE.MetricViscosity.Perron
public import PaperLib.Analysis.PDE.DiscountedBellman.Viscosity
public import PaperLib.Analysis.PDE.HopfLaxViscosity.Comparison
public import PaperLib.Analysis.PDE.ViscosityInterop.HopfLaxBridge

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Metric Comparison, Ishii–Perron Envelopes, and Discounted Bellman Bridges

Cross-stack interoperability bridges linking metric-space viscosity solutions and Ishii–Perron
envelopes (`PaperLib.Analysis.PDE.MetricViscosity.{Comparison,Perron}`), Euclidean evolutionary
Hamilton–Jacobi comparison (`PaperLib.Analysis.PDE.HopfLaxViscosity.Comparison`), and
finite-horizon / stationary discounted Bellman viscosity equations
(`PaperLib.Analysis.PDE.DiscountedBellman.Viscosity`).

## Main declarations

* **Metric–Euclidean evolutionary HJ comparison bridge**:
  `PDE.ViscosityInterop.isEvolutiveHJSolutionOn_metricHopfLax`,
  `PDE.ViscosityInterop.isEvolutiveHJSolutionOn_of_isMetricViscositySolution`,
  `PDE.ViscosityInterop.isMetricViscositySolution_of_isEvolutiveHJSolutionOn`,
  `PDE.ViscosityInterop.metricComparison_implies_hjbUniqueness`,
  `PDE.ViscosityInterop.eq_of_isEvolutiveHJSolutionOn_via_metricComparison`.
* **Metric Ishii–Perron envelope identification**:
  `PDE.ViscosityInterop.metricPerronSup_eq_metricHopfLax`,
  `PDE.ViscosityInterop.metricPerronSup_eq_eikonalInfHopfLax`.
* **1D eikonal / Hopf–Lax ↔ discounted Bellman and Ishii–Perron stability**:
  `PDE.ViscosityInterop.isEvolutiveHJSolutionOn_eikonalInfHopfLax_real`,
  `PDE.ViscosityInterop.isEvolutiveHJSolutionOn_iff_finiteHorizonBellmanSol`,
  `PDE.ViscosityInterop.isFiniteHorizonBellmanSol_exp_timeReverse_of_eikonal`,
  `PDE.ViscosityInterop.perronEnvelope_discountedBellman_bridge`,
  `PDE.ViscosityInterop.perronEnvelope_finiteHorizonBellman_of_coerciveConvex`,
  `PDE.ViscosityInterop.isBellmanViscositySubsol_sSup_of_continuous`.
* **Non-vacuity and concrete witness**:
  `PDE.ViscosityInterop.perron_discountedBellman_witness`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace PDE.ViscosityInterop

/-! ### Section 1: Metric-Viscosity ↔ Euclidean Evolutionary HJ & Comparison Uniqueness Bridge -/

section ComparisonBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any proper real inner product space, the metric Hopf–Lax semigroup for a coercive convex
radial Hamiltonian `H` and Lipschitz initial datum `u₀` is a Euclidean evolutionary
Hamilton–Jacobi viscosity solution on `(0, ∞) × E` for `p ↦ radialHamiltonian H p`. -/
theorem isEvolutiveHJSolutionOn_metricHopfLax [ProperSpace E]
    {H : ℝ → ℝ} (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) {K : ℝ≥0}
    {u₀ : E → ℝ} (hu₀ : LipschitzWith K u₀) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ radialHamiltonian H p) (Ioi (0 : ℝ)) univ
      (fun t x ↦ PaperLib.MetricViscosity.metricHopfLax H u₀ x t) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  have hsol := TauCeti.PDE.isEvolutiveHJSolutionOn_hopfLaxEvo
    (continuous_radialHamiltonian hH) (convexOn_radialHamiltonian hH)
    (superlinear_radialHamiltonian hH) hu₀
  refine hsol.congr (fun _ _ _ ↦ rfl) fun t _ x _ ↦ ?_
  have hrad : (fun p : E ↦ (radialHamiltonian H p : EReal)) = fun p : E ↦ (H ‖p‖ : EReal) :=
    funext fun p ↦ by rw [radialHamiltonian_apply]
  rw [hrad]
  exact euclideanHopfLax_eq_metricHopfLax hH u₀ t x

/-- Every continuous, linear-growth metric viscosity solution of `∂_t u + H(|\nabla u|) = 0` with
Lipschitz initial datum `u₀` on a proper real inner product space is a Euclidean evolutionary
Hamilton–Jacobi viscosity solution on `(0, ∞) × E` for `radialHamiltonian H`. -/
theorem isEvolutiveHJSolutionOn_of_isMetricViscositySolution [ProperSpace E]
    {H : ℝ → ℝ} (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) {K : ℝ≥0}
    {u₀ : E → ℝ} (hu₀ : LipschitzWith K u₀) {u : E × ℝ → ℝ}
    (hu_cont : ContinuousOn u (univ ×ˢ Ici (0 : ℝ)))
    (hu_sol : PaperLib.MetricViscosity.IsMetricViscositySolution H u) (x₀ : E) {C₀ : ℝ}
    (hu_grow : ∀ x : E, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : E, u (x, 0) = u₀ x) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ radialHamiltonian H p) (Ioi (0 : ℝ)) univ
      (fun t x ↦ u (x, t)) := by
  refine (isEvolutiveHJSolutionOn_metricHopfLax hH hu₀).congr (fun _ _ _ ↦ rfl) fun t ht x _ ↦ ?_
  exact (hH.eq_metricHopfLax_of_isMetricViscositySolution hu₀ hu_cont hu_sol x₀ hu_grow hu_init
    x ht.le).symm

/-- On a finite-dimensional real inner product space, every continuous, locally-in-time bounded,
spatially Lipschitz Euclidean evolutionary Hamilton–Jacobi viscosity solution for
`radialHamiltonian H` with bounded Lipschitz initial datum `u₀` is a metric viscosity solution of
`∂_t u + H(|\nabla u|) = 0`. -/
theorem isMetricViscositySolution_of_isEvolutiveHJSolutionOn [FiniteDimensional ℝ E]
    {H : ℝ → ℝ} (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H)
    {K M_u : ℝ≥0} {u₀ : E → ℝ}
    (hu₀ : LipschitzWith K u₀) (hu₀_bdd : Bornology.IsBounded (range u₀)) {u : ℝ → E → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ))
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (Function.uncurry u '' (Icc (0 : ℝ) T ×ˢ univ)))
    (hu_lip : ∀ t ≥ 0, LipschitzWith M_u (u t))
    (hu_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ radialHamiltonian H p)
      (Ioi (0 : ℝ)) univ u)
    (hu_init : ∀ x : E, u 0 x = u₀ x) :
    PaperLib.MetricViscosity.IsMetricViscositySolution H (fun p : E × ℝ ↦ u p.2 p.1) := by
  have heq_hl : ∀ t ≥ 0, ∀ x : E, u t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x t := by
    intro t ht x
    have h1 := TauCeti.PDE.hopfLaxEvo_eq_of_isEvolutiveHJSolutionOn
      (continuous_radialHamiltonian hH) (convexOn_radialHamiltonian hH)
      (superlinear_radialHamiltonian hH) hu₀ hu₀_bdd hu_cont hu_bdd hu_lip hu_sol hu_init t ht x
    have hrad : (fun p : E ↦ (radialHamiltonian H p : EReal)) = fun p : E ↦ (H ‖p‖ : EReal) :=
      funext fun p ↦ by rw [radialHamiltonian_apply]
    rw [hrad] at h1
    exact h1.trans (euclideanHopfLax_eq_metricHopfLax hH u₀ t x)
  exact (PaperLib.MetricViscosity.isMetricViscositySolution_congr_on_Ioi (H := H)
    (u := fun p : E × ℝ ↦ u p.2 p.1)
    (v := fun p : E × ℝ ↦ PaperLib.MetricViscosity.metricHopfLax H u₀ p.1 p.2)
    (fun p hp ↦ heq_hl p.2 hp.le p.1)).mpr (hH.isMetricViscositySolution_metricHopfLax hu₀)

/-- **Metric comparison implies HJB uniqueness**: on a finite-dimensional real inner product space,
a continuous linear-growth metric viscosity solution `u` and a continuous, locally-in-time bounded,
spatially Lipschitz Euclidean evolutionary Hamilton–Jacobi viscosity solution `v` sharing the same
bounded Lipschitz initial datum `u₀` coincide on `[0, ∞) × E` (and equal `metricHopfLax H u₀`). -/
theorem metricComparison_implies_hjbUniqueness [FiniteDimensional ℝ E]
    {H : ℝ → ℝ} (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H)
    {K M_v : ℝ≥0} {u₀ : E → ℝ}
    (hu₀ : LipschitzWith K u₀) (hu₀_bdd : Bornology.IsBounded (range u₀))
    {u : E × ℝ → ℝ} (hu_cont : ContinuousOn u (univ ×ˢ Ici (0 : ℝ)))
    (hu_sol : PaperLib.MetricViscosity.IsMetricViscositySolution H u) (x₀ : E) {C₀ : ℝ}
    (hu_grow : ∀ x : E, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C₀ * (dist x₀ x + t + 1))
    (hu_init : ∀ x : E, u (x, 0) = u₀ x)
    {v : ℝ → E → ℝ} (hv_cont : ContinuousOn (Function.uncurry v) (Ici (0 : ℝ) ×ˢ univ))
    (hv_bdd : ∀ T > 0, Bornology.IsBounded (Function.uncurry v '' (Icc (0 : ℝ) T ×ˢ univ)))
    (hv_lip : ∀ t ≥ 0, LipschitzWith M_v (v t))
    (hv_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ radialHamiltonian H p)
      (Ioi (0 : ℝ)) univ v)
    (hv_init : ∀ x : E, v 0 x = u₀ x) :
    ∀ t ≥ 0, ∀ x : E,
      u (x, t) = v t x ∧ v t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x t := by
  have hv_eq : ∀ t ≥ 0, ∀ x : E, v t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x t := by
    intro t ht x
    have h1 := TauCeti.PDE.hopfLaxEvo_eq_of_isEvolutiveHJSolutionOn
      (continuous_radialHamiltonian hH) (convexOn_radialHamiltonian hH)
      (superlinear_radialHamiltonian hH) hu₀ hu₀_bdd hv_cont hv_bdd hv_lip hv_sol hv_init t ht x
    have hrad : (fun p : E ↦ (radialHamiltonian H p : EReal)) = fun p : E ↦ (H ‖p‖ : EReal) :=
      funext fun p ↦ by rw [radialHamiltonian_apply]
    rw [hrad] at h1
    exact h1.trans (euclideanHopfLax_eq_metricHopfLax hH u₀ t x)
  have hv_metric :
      PaperLib.MetricViscosity.IsMetricViscositySolution H (fun p : E × ℝ ↦ v p.2 p.1) :=
    isMetricViscositySolution_of_isEvolutiveHJSolutionOn hH hu₀ hu₀_bdd hv_cont hv_bdd hv_lip
      hv_sol hv_init
  have hv_cont' : ContinuousOn (fun p : E × ℝ ↦ v p.2 p.1) (univ ×ˢ Ici (0 : ℝ)) :=
    hv_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨hp.2, mem_univ _⟩
  set C := max C₀ (|u₀ x₀| + (K : ℝ) + H K)
  have hv_grow : ∀ x : E, ∀ t : ℝ, 0 ≤ t → |v t x| ≤ C * (dist x₀ x + t + 1) := fun x t ht ↦ by
    rw [hv_eq t ht x]
    exact (hH.abs_metricHopfLax_le_mul_dist_add_add_one hu₀ x₀ x ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hu_grow' : ∀ x : E, ∀ t : ℝ, 0 ≤ t → |u (x, t)| ≤ C * (dist x₀ x + t + 1) := fun x t ht ↦
    (hu_grow x t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  intro t ht x
  refine ⟨PaperLib.MetricViscosity.eq_of_isMetricViscositySolution hH.continuousOn hu₀ hu_cont
    hu_sol hv_cont' hv_metric x₀ hu_grow' hv_grow hu_init hv_init x ht, hv_eq t ht x⟩

/-- Uniqueness of Euclidean evolutionary Hamilton–Jacobi viscosity solutions for coercive convex
radial Hamiltonians routed directly through the metric comparison principle
`PaperLib.MetricViscosity.eq_of_isMetricViscositySolution`. -/
theorem eq_of_isEvolutiveHJSolutionOn_via_metricComparison [FiniteDimensional ℝ E]
    {H : ℝ → ℝ} (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H)
    {K M_u M_v : ℝ≥0} {u₀ : E → ℝ}
    (hu₀ : LipschitzWith K u₀) (hu₀_bdd : Bornology.IsBounded (range u₀))
    {u v : ℝ → E → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Ici (0 : ℝ) ×ˢ univ))
    (hu_bdd : ∀ T > 0, Bornology.IsBounded (Function.uncurry u '' (Icc (0 : ℝ) T ×ˢ univ)))
    (hv_bdd : ∀ T > 0, Bornology.IsBounded (Function.uncurry v '' (Icc (0 : ℝ) T ×ˢ univ)))
    (hu_lip : ∀ t ≥ 0, LipschitzWith M_u (u t))
    (hv_lip : ∀ t ≥ 0, LipschitzWith M_v (v t))
    (hu_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ radialHamiltonian H p)
      (Ioi (0 : ℝ)) univ u)
    (hv_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ radialHamiltonian H p)
      (Ioi (0 : ℝ)) univ v)
    (hu_init : ∀ x : E, u 0 x = u₀ x) (hv_init : ∀ x : E, v 0 x = u₀ x) :
    ∀ t ≥ 0, ∀ x : E, u t x = v t x := by
  have hu_metric := isMetricViscositySolution_of_isEvolutiveHJSolutionOn hH hu₀ hu₀_bdd hu_cont
    hu_bdd hu_lip hu_sol hu_init
  have hv_metric := isMetricViscositySolution_of_isEvolutiveHJSolutionOn hH hu₀ hu₀_bdd hv_cont
    hv_bdd hv_lip hv_sol hv_init
  have hu_cont' : ContinuousOn (fun p : E × ℝ ↦ u p.2 p.1) (univ ×ˢ Ici (0 : ℝ)) :=
    hu_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨hp.2, mem_univ _⟩
  have hv_cont' : ContinuousOn (fun p : E × ℝ ↦ v p.2 p.1) (univ ×ˢ Ici (0 : ℝ)) :=
    hv_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨hp.2, mem_univ _⟩
  have hrad : (fun p : E ↦ (radialHamiltonian H p : EReal)) = fun p : E ↦ (H ‖p‖ : EReal) :=
    funext fun p ↦ by rw [radialHamiltonian_apply]
  have hu_eq : ∀ t ≥ 0, ∀ x : E, u t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x t :=
      fun t ht x ↦ by
    have h1 := TauCeti.PDE.hopfLaxEvo_eq_of_isEvolutiveHJSolutionOn
      (continuous_radialHamiltonian hH) (convexOn_radialHamiltonian hH)
      (superlinear_radialHamiltonian hH) hu₀ hu₀_bdd hu_cont hu_bdd hu_lip hu_sol hu_init t ht x
    rw [hrad] at h1
    exact h1.trans (euclideanHopfLax_eq_metricHopfLax hH u₀ t x)
  have hv_eq : ∀ t ≥ 0, ∀ x : E, v t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x t :=
      fun t ht x ↦ by
    have h1 := TauCeti.PDE.hopfLaxEvo_eq_of_isEvolutiveHJSolutionOn
      (continuous_radialHamiltonian hH) (convexOn_radialHamiltonian hH)
      (superlinear_radialHamiltonian hH) hu₀ hu₀_bdd hv_cont hv_bdd hv_lip hv_sol hv_init t ht x
    rw [hrad] at h1
    exact h1.trans (euclideanHopfLax_eq_metricHopfLax hH u₀ t x)
  have hu_grow : ∀ x : E, ∀ t : ℝ, 0 ≤ t →
      |u t x| ≤ (|u₀ 0| + (K : ℝ) + H K) * (dist (0 : E) x + t + 1) := fun x t ht ↦ by
    rw [hu_eq t ht x]
    exact hH.abs_metricHopfLax_le_mul_dist_add_add_one hu₀ 0 x ht
  have hv_grow : ∀ x : E, ∀ t : ℝ, 0 ≤ t →
      |v t x| ≤ (|u₀ 0| + (K : ℝ) + H K) * (dist (0 : E) x + t + 1) := fun x t ht ↦ by
    rw [hv_eq t ht x]
    exact hH.abs_metricHopfLax_le_mul_dist_add_add_one hu₀ 0 x ht
  intro t ht x
  exact PaperLib.MetricViscosity.eq_of_isMetricViscositySolution hH.continuousOn hu₀ hu_cont'
    hu_metric hv_cont' hv_metric (0 : E) hu_grow hv_grow hu_init hv_init x ht

end ComparisonBridge

/-! ### Section 2: Metric Ishii–Perron Envelope Identification -/

section PerronIdentification

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsGeodesicSpace X]

/-- **Ishii–Perron envelope equals metric Hopf–Lax**: on any complete geodesic metric space, the
Perron supremum `PaperLib.MetricViscosity.metricPerronSup H u₀ M` for a coercive convex Hamiltonian
`H`, `K`-Lipschitz datum `u₀`, and barrier slope `M ≥ sup_{[0, K]} |H|` coincides identically with
`PaperLib.MetricViscosity.metricHopfLax H u₀` on `X × [0, ∞)`. -/
theorem metricPerronSup_eq_metricHopfLax {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {M : ℝ} (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M)
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    PaperLib.MetricViscosity.metricPerronSup H u₀ M (x, t) =
      PaperLib.MetricViscosity.metricHopfLax H u₀ x t := by
  let u_hl : X × ℝ → ℝ := fun p ↦ PaperLib.MetricViscosity.metricHopfLax H u₀ p.1 p.2
  have hHK_le : H (K : ℝ) ≤ M := (le_abs_self _).trans (hM K ⟨K.coe_nonneg, le_rfl⟩)
  have hM_nonneg : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0 ⟨le_rfl, K.coe_nonneg⟩)
  have hu_hl_mem : u_hl ∈ PaperLib.MetricViscosity.metricPerronSubsolution H u₀ M := by
    rw [PaperLib.MetricViscosity.metricPerronSubsolution_def]
    refine ⟨(hH.continuousOn_metricHopfLax hu₀).upperSemicontinuousOn,
      hH.isMetricViscositySubsolution_metricHopfLax hu₀, fun y s hs ↦ ?_⟩
    have htime := hH.abs_metricHopfLax_sub_time_le hu₀ y hs le_rfl
    rw [PaperLib.MetricViscosity.metricHopfLax_of_nonpos H u₀ y le_rfl, sub_zero,
      abs_of_nonneg hs] at htime
    have hmul : H (K : ℝ) * s ≤ M * s := mul_le_mul_of_nonneg_right hHK_le hs
    have habs : |u_hl (y, s) - u₀ y| ≤ M * s := htime.trans hmul
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hbdd : BddAbove ((fun w : X × ℝ → ℝ ↦ w (x, t)) ''
      PaperLib.MetricViscosity.metricPerronSubsolution H u₀ M) := by
    refine ⟨u₀ x + M * t, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [PaperLib.MetricViscosity.metricPerronSubsolution_def] at hw
    exact (hw.2.2 x t ht).2
  rw [PaperLib.MetricViscosity.metricPerronSup_def]
  refine le_antisymm ?_ (le_csSup hbdd ⟨u_hl, hu_hl_mem, rfl⟩)
  refine csSup_le ⟨u_hl (x, t), u_hl, hu_hl_mem, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [PaperLib.MetricViscosity.metricPerronSubsolution_def] at hw
  set C₀ : ℝ := |u₀ x| + (K : ℝ) + M
  have hw_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → w (y, s) ≤ C₀ * (dist x y + s + 1) := fun y s hs ↦ by
    have hlip : u₀ y - u₀ x ≤ (K : ℝ) * dist x y := by
      have h1 := hu₀.dist_le_mul y x
      rw [Real.dist_eq, dist_comm] at h1
      exact (le_abs_self _).trans h1
    have hu0x : u₀ x ≤ |u₀ x| := le_abs_self _
    have hws := (hw.2.2 y s hs).2
    have hd : 0 ≤ dist x y := dist_nonneg
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
    have hux0 : 0 ≤ |u₀ x| := abs_nonneg _
    nlinarith
  have hhl_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → -(C₀ * (dist x y + s + 1)) ≤ u_hl (y, s) :=
    fun y s hs ↦ by
      have h1 := (abs_le.mp (hH.abs_metricHopfLax_le_mul_dist_add_add_one hu₀ x y hs)).1
      have hle : |u₀ x| + (K : ℝ) + H (K : ℝ) ≤ C₀ := by dsimp [C₀]; linarith
      have hpos : 0 ≤ dist x y + s + 1 := by positivity
      nlinarith
  open PaperLib.MetricViscosity in
  exact
    le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution_of_lipschitzWith
      hH.continuousOn hu₀ hw.1 hw.2.1 (hH.continuousOn_metricHopfLax hu₀).lowerSemicontinuousOn
      (hH.isMetricViscositySupersolution_metricHopfLax hu₀) x hw_grow hhl_grow
      (fun y ↦ by simpa using (hw.2.2 y 0 le_rfl).2)
      (fun y ↦ (PaperLib.MetricViscosity.metricHopfLax_of_nonpos H u₀ y le_rfl).ge) x ht

/-- **Ishii–Perron envelope equals eikonal Hopf–Lax**: on any complete geodesic metric space, the
Perron supremum `PaperLib.MetricViscosity.metricPerronSup id u₀ M` for a `K`-Lipschitz datum `u₀`
and `K ≤ M` coincides identically with `PaperLib.MetricViscosity.eikonalInfHopfLax u₀` on
`X × [0, ∞)`. -/
theorem metricPerronSup_eq_eikonalInfHopfLax {K : ℝ≥0} {u₀ : X → ℝ}
    (hu₀ : LipschitzWith K u₀) {M : ℝ} (hM : (K : ℝ) ≤ M) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    PaperLib.MetricViscosity.metricPerronSup id u₀ M (x, t) =
      PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x t := by
  let u_ek : X × ℝ → ℝ := fun p ↦ PaperLib.MetricViscosity.eikonalInfHopfLax u₀ p.1 p.2
  have hM_nonneg : 0 ≤ M := K.coe_nonneg.trans hM
  have hu_ek_mem : u_ek ∈ PaperLib.MetricViscosity.metricPerronSubsolution id u₀ M := by
    rw [PaperLib.MetricViscosity.metricPerronSubsolution_def]
    refine ⟨(PaperLib.MetricViscosity.continuousOn_eikonalInfHopfLax hu₀).upperSemicontinuousOn,
      PaperLib.MetricViscosity.isMetricViscositySubsolution_eikonalInfHopfLax hu₀, fun y s hs ↦ ?_⟩
    have htime := PaperLib.MetricViscosity.abs_eikonalInfHopfLax_sub_time_le hu₀ y hs le_rfl
    rw [PaperLib.MetricViscosity.eikonalInfHopfLax_of_nonpos u₀ y le_rfl, sub_zero,
      abs_of_nonneg hs] at htime
    have habs : |u_ek (y, s) - u₀ y| ≤ M * s := htime.trans (mul_le_mul_of_nonneg_right hM hs)
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hbdd : BddAbove ((fun w : X × ℝ → ℝ ↦ w (x, t)) ''
      PaperLib.MetricViscosity.metricPerronSubsolution id u₀ M) := by
    refine ⟨u₀ x + M * t, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rw [PaperLib.MetricViscosity.metricPerronSubsolution_def] at hw
    exact (hw.2.2 x t ht).2
  rw [PaperLib.MetricViscosity.metricPerronSup_def]
  refine le_antisymm ?_ (le_csSup hbdd ⟨u_ek, hu_ek_mem, rfl⟩)
  refine csSup_le ⟨u_ek (x, t), u_ek, hu_ek_mem, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [PaperLib.MetricViscosity.metricPerronSubsolution_def] at hw
  set C₀ : ℝ := |u₀ x| + (K : ℝ) + M
  have hw_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → w (y, s) ≤ C₀ * (dist x y + s + 1) := fun y s hs ↦ by
    have hlip : u₀ y - u₀ x ≤ (K : ℝ) * dist x y := by
      have h1 := hu₀.dist_le_mul y x
      rw [Real.dist_eq, dist_comm] at h1
      exact (le_abs_self _).trans h1
    have hu0x : u₀ x ≤ |u₀ x| := le_abs_self _
    have hws := (hw.2.2 y s hs).2
    have hd : 0 ≤ dist x y := dist_nonneg
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
    have hux0 : 0 ≤ |u₀ x| := abs_nonneg _
    nlinarith
  have hek_grow : ∀ y : X, ∀ s : ℝ, 0 ≤ s → -(C₀ * (dist x y + s + 1)) ≤ u_ek (y, s) :=
    fun y s hs ↦ by
      have h1 := (abs_le.mp
        (PaperLib.MetricViscosity.abs_eikonalInfHopfLax_le_mul_dist_add_add_one hu₀ x y hs)).1
      have hle : |u₀ x| + (K : ℝ) ≤ C₀ := by dsimp [C₀]; linarith
      have hpos : 0 ≤ dist x y + s + 1 := by positivity
      nlinarith
  open PaperLib.MetricViscosity in
  exact
    le_of_isMetricViscositySubsolution_of_isMetricViscositySupersolution_of_lipschitzWith
      continuous_id.continuousOn hu₀ hw.1 hw.2.1
      (PaperLib.MetricViscosity.continuousOn_eikonalInfHopfLax hu₀).lowerSemicontinuousOn
      (PaperLib.MetricViscosity.isMetricViscositySupersolution_eikonalInfHopfLax hu₀)
      x hw_grow hek_grow
      (fun y ↦ by simpa using (hw.2.2 y 0 le_rfl).2)
      (fun y ↦ (PaperLib.MetricViscosity.eikonalInfHopfLax_of_nonpos u₀ y le_rfl).ge) x ht

end PerronIdentification

/-! ### Section 3: 1D Eikonal/Hopf–Lax ↔ Discounted Bellman & Ishii–Perron Stability Bridge -/

section BellmanAndStability

private lemma gradient_real_eq_deriv (f : ℝ → ℝ) (x : ℝ) : gradient f x = deriv f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h : HasGradientAt f (deriv f x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hf.hasDerivAt.hasFDerivAt.congr_fderiv ?_
      ext
      simp [InnerProductSpace.toDual_apply_apply]
    exact h.gradient
  · have h0 : fderiv ℝ f x = 0 := fderiv_zero_of_not_differentiableAt hf
    have h1 : deriv f x = 0 := deriv_zero_of_not_differentiableAt hf
    simp [gradient, h0, h1]

private lemma fderiv_prod_apply_eq_partials {φ : ℝ × ℝ → ℝ} {t₀ x₀ : ℝ}
    (hφ : DifferentiableAt ℝ φ (t₀, x₀)) :
    deriv (fun t ↦ φ (t, x₀)) t₀ = fderiv ℝ φ (t₀, x₀) (1, 0) ∧
    deriv (fun x ↦ φ (t₀, x)) x₀ = fderiv ℝ φ (t₀, x₀) (0, 1) := by
  have ht : HasDerivAt (fun t : ℝ ↦ (t, x₀)) ((1 : ℝ), (0 : ℝ)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
  have hx : HasDerivAt (fun x : ℝ ↦ (t₀, x)) ((0 : ℝ), (1 : ℝ)) x₀ :=
    (hasDerivAt_const x₀ t₀).prodMk (hasDerivAt_id x₀)
  exact ⟨(hφ.hasFDerivAt.comp_hasDerivAt t₀ ht).deriv,
    (hφ.hasFDerivAt.comp_hasDerivAt x₀ hx).deriv⟩

/-- On `ℝ`, the 1D eikonal Hopf–Lax semigroup `t, x ↦ eikonalInfHopfLax u₀ x t` for a Lipschitz
initial datum `u₀` is an evolutionary Hamilton–Jacobi viscosity solution of
`∂_t u + |∂_x u| = 0` on `(0, ∞) × ℝ`. -/
theorem isEvolutiveHJSolutionOn_eikonalInfHopfLax_real {K : ℝ≥0} {u₀ : ℝ → ℝ}
    (hu₀ : LipschitzWith K u₀) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p : ℝ ↦ |p|) (Ioi (0 : ℝ)) univ
      (fun t x ↦ PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x t) := by
  let u : ℝ → ℝ → ℝ := fun t x ↦ PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x t
  have hgrow : ∀ y : ℝ, -|u₀ 0| - (K : ℝ) * dist y 0 ≤ u₀ y := fun y ↦ by
    have h1 := hu₀.dist_le_mul y 0
    rw [Real.dist_eq] at h1
    linarith [(abs_le.mp h1).1, (abs_le.mp (le_rfl : |u₀ 0| ≤ |u₀ 0|)).1]
  have hdpp : ∀ t₀ h : ℝ, 0 < h → h < t₀ → ∀ x₀ : ℝ,
      u t₀ x₀ = sInf ((fun z : ℝ ↦ u (t₀ - h) z) '' closedBall x₀ h) := fun t₀ h hh hlt x₀ ↦ by
    have hadd := PaperLib.MetricViscosity.eikonalInfHopfLax_add hgrow x₀
      (sub_nonneg.mpr hlt.le) hh.le
    rw [sub_add_cancel] at hadd
    rw [show u t₀ x₀ = PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x₀ t₀ from rfl, hadd,
      PaperLib.MetricViscosity.eikonalInfHopfLax_of_pos _ _ hh]
  rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff, TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff,
    TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff]
  refine ⟨?_, ?_⟩
  · -- Viscosity subsolution: ∂_t φ + |∂_x φ| ≤ 0
    intro t₀ x₀ φ hφ ht
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
    rcases ht with ⟨ht₀, _, heq, hle⟩
    rw [mem_Ioi] at ht₀
    have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    have hpart := fderiv_prod_apply_eq_partials hdiff
    have hgrad : gradient (φ t₀) x₀ = deriv (φ t₀) x₀ := gradient_real_eq_deriv (φ t₀) x₀
    rw [hgrad]
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨mem_Ioi.mpr ht₀, mem_univ _⟩)] at hle
    have hdir : ∀ v : ℝ, |v| ≤ 1 →
        deriv (fun t ↦ φ t x₀) t₀ + v * deriv (φ t₀) x₀ ≤ 0 := fun v hv ↦ by
      let γ : ℝ → ℝ × ℝ := fun h ↦ (t₀ - h, x₀ - h * v)
      have hγ_deriv : HasDerivAt γ (-1, -v) 0 := by
        have h1 : HasDerivAt (fun h : ℝ ↦ t₀ - h) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub t₀
        have h2 : HasDerivAt (fun h : ℝ ↦ x₀ - h * v) (-v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_sub x₀
        exact h1.prodMk h2
      have hcomp : HasDerivAt (fun h : ℝ ↦ φ (t₀ - h) (x₀ - h * v))
          (-(deriv (fun t ↦ φ t x₀) t₀ + v * deriv (φ t₀) x₀)) 0 := by
        have h0 : γ 0 = (t₀, x₀) := by simp [γ]
        have hφ0 : HasFDerivAt (Function.uncurry φ)
            (fderiv ℝ (Function.uncurry φ) (t₀, x₀)) (γ 0) := by
          rw [h0]; exact hdiff.hasFDerivAt
        have hcd := hφ0.comp_hasDerivAt (0 : ℝ) hγ_deriv
        have hlin : fderiv ℝ (Function.uncurry φ) (t₀, x₀) (-1, -v) =
            -(deriv (fun t ↦ φ t x₀) t₀ + v * deriv (φ t₀) x₀) := by
          have hvec : ((-1 : ℝ), -v) = (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (-v) • ((0 : ℝ), (1 : ℝ)) :=
            by ext <;> simp
          rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hpart.1, ← hpart.2]
          change (-1) * deriv (fun t ↦ φ t x₀) t₀ + (-v) * deriv (φ t₀) x₀ = _
          ring
        simpa [Function.comp_def, γ, hlin] using hcd
      have hslope : Tendsto (fun h : ℝ ↦ (φ (t₀ - h) (x₀ - h * v) - φ t₀ x₀) / h)
          (𝓝[>] (0 : ℝ)) (𝓝 (-(deriv (fun t ↦ φ t x₀) t₀ + v * deriv (φ t₀) x₀))) := by
        have htend := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
          (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))
        have hfun : slope (fun h : ℝ ↦ φ (t₀ - h) (x₀ - h * v)) 0 =
            fun h : ℝ ↦ (φ (t₀ - h) (x₀ - h * v) - φ t₀ x₀) / h :=
          funext fun h ↦ by simp [slope_def_field]
        rwa [hfun] at htend
      have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 (t₀, x₀)) := by
        have hc : ContinuousAt γ 0 := hγ_deriv.continuousAt
        have h0 : γ 0 = (t₀, x₀) := by simp [γ]
        rw [← h0]
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have hev_le : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ (φ (t₀ - h) (x₀ - h * v) - φ t₀ x₀) / h := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds ht₀), hγ_tend.eventually hle] with h hh hlt htouch
        rw [mem_Ioi] at hh
        rw [mem_Iio] at hlt
        have hmem : x₀ - h * v ∈ closedBall x₀ h := by
          rw [mem_closedBall, Real.dist_eq, show x₀ - h * v - x₀ = -(h * v) by ring, abs_neg,
            abs_mul, abs_of_pos hh]
          nlinarith
        have hbdd : BddBelow ((fun z : ℝ ↦ u (t₀ - h) z) '' closedBall x₀ h) :=
          ((isCompact_closedBall x₀ h).image_of_continuousOn
            (PaperLib.MetricViscosity.lipschitzWith_eikonalInfHopfLax hu₀
              (t₀ - h)).continuous.continuousOn).bddBelow
        have hu_le : u t₀ x₀ ≤ u (t₀ - h) (x₀ - h * v) := by
          rw [hdpp t₀ h hh hlt x₀]
          exact csInf_le hbdd ⟨x₀ - h * v, hmem, rfl⟩
        have hdiff_nonneg : 0 ≤ φ (t₀ - h) (x₀ - h * v) - φ t₀ x₀ := by linarith [heq, htouch]
        exact div_nonneg hdiff_nonneg hh.le
      have hlim : 0 ≤ -(deriv (fun t ↦ φ t x₀) t₀ + v * deriv (φ t₀) x₀) :=
        ge_of_tendsto hslope hev_le
      linarith
    have hpos := hdir 1 (by norm_num)
    have hneg := hdir (-1) (by norm_num)
    rcases le_total 0 (deriv (φ t₀) x₀) with hp | hp
    · rw [abs_of_nonneg hp]; linarith
    · rw [abs_of_nonpos hp]; linarith
  · -- Viscosity supersolution: 0 ≤ ∂_t φ + |∂_x φ|
    intro t₀ x₀ φ hφ ht
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht
    rcases ht with ⟨ht₀, _, heq, hge⟩
    rw [mem_Ioi] at ht₀
    have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    have hpart := fderiv_prod_apply_eq_partials hdiff
    have hgrad : gradient (φ t₀) x₀ = deriv (φ t₀) x₀ := gradient_real_eq_deriv (φ t₀) x₀
    rw [hgrad]
    have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨mem_Ioi.mpr ht₀, mem_univ _⟩)] at hge
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlo := (hasFDerivAt_iff_isLittleO.mp hdiff.hasFDerivAt).bound hε
    have hboth : ∀ᶠ q : ℝ × ℝ in 𝓝 (t₀, x₀),
        φ q.1 q.2 ≤ u q.1 q.2 ∧
        ‖Function.uncurry φ q - Function.uncurry φ (t₀, x₀) -
          fderiv ℝ (Function.uncurry φ) (t₀, x₀) (q - (t₀, x₀))‖ ≤ ε * ‖q - (t₀, x₀)‖ :=
      hge.and hlo
    rw [Metric.eventually_nhds_iff] at hboth
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hboth
    let h : ℝ := min (t₀ / 2) (δ / 2)
    have hh_pos : 0 < h := lt_min (half_pos ht₀) (half_pos hδ_pos)
    have hh_lt_t₀ : h < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀)
    have hh_lt_δ : h < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hcomp : IsCompact (closedBall x₀ h) := isCompact_closedBall x₀ h
    have hne : (closedBall x₀ h).Nonempty := ⟨x₀, mem_closedBall_self hh_pos.le⟩
    have hcont_u : ContinuousOn (fun z : ℝ ↦ u (t₀ - h) z) (closedBall x₀ h) :=
      (PaperLib.MetricViscosity.lipschitzWith_eikonalInfHopfLax hu₀
        (t₀ - h)).continuous.continuousOn
    obtain ⟨y, hy_mem, hy_min⟩ := hcomp.exists_isMinOn hne hcont_u
    have hy_eq : u t₀ x₀ = u (t₀ - h) y := by
      rw [hdpp t₀ h hh_pos hh_lt_t₀ x₀]
      refine le_antisymm
        (csInf_le (hcomp.image_of_continuousOn hcont_u).bddBelow ⟨y, hy_mem, rfl⟩)
        (le_csInf ⟨_, y, hy_mem, rfl⟩ ?_)
      rintro _ ⟨z, hz, rfl⟩
      exact hy_min hz
    have hdist_y : |y - x₀| ≤ h := by
      simpa [mem_closedBall, Real.dist_eq] using hy_mem
    have hq_dist : dist (t₀ - h, y) (t₀, x₀) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, show t₀ - h - t₀ = -h by ring, abs_neg,
        abs_of_pos hh_pos]
      exact max_lt hh_lt_δ (hdist_y.trans_lt hh_lt_δ)
    obtain ⟨htouch, hrem⟩ := hδ_ball hq_dist
    have hnorm_q : ‖((t₀ - h, y) : ℝ × ℝ) - (t₀, x₀)‖ = h := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, show t₀ - h - t₀ = -h by ring,
        abs_neg, abs_of_pos hh_pos]
      exact max_eq_left hdist_y
    have hlin_q : fderiv ℝ (Function.uncurry φ) (t₀, x₀) (((t₀ - h, y) : ℝ × ℝ) - (t₀, x₀)) =
        (-h) * deriv (fun t ↦ φ t x₀) t₀ + (y - x₀) * deriv (φ t₀) x₀ := by
      have hvec : (((t₀ - h, y) : ℝ × ℝ) - (t₀, x₀)) =
          (-h) • ((1 : ℝ), (0 : ℝ)) + (y - x₀) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hpart.1, ← hpart.2]
      rfl
    rw [Real.norm_eq_abs, hnorm_q, hlin_q] at hrem
    have hpy : -(|deriv (φ t₀) x₀| * h) ≤ (y - x₀) * deriv (φ t₀) x₀ := by
      have h1 : -(|y - x₀| * |deriv (φ t₀) x₀|) ≤ (y - x₀) * deriv (φ t₀) x₀ := by
        rw [← abs_mul]
        exact neg_abs_le _
      have h2 : |y - x₀| * |deriv (φ t₀) x₀| ≤ h * |deriv (φ t₀) x₀| :=
        mul_le_mul_of_nonneg_right hdist_y (abs_nonneg _)
      linarith
    have hcomb : 0 ≤ h * (deriv (fun t ↦ φ t x₀) t₀ + |deriv (φ t₀) x₀| + ε) := by
      change |φ (t₀ - h) y - φ t₀ x₀ - _| ≤ _ at hrem
      have hlow' := (abs_le.mp hrem).1
      linarith [heq, hy_eq, htouch, hlow', hpy]
    have hdiv : 0 ≤ deriv (fun t ↦ φ t x₀) t₀ + |deriv (φ t₀) x₀| + ε :=
      nonneg_of_mul_nonneg_right hcomb hh_pos
    linarith

/-! #### `DifferentiableAt` ↔ `C^1` touching bridge on `ℝ × ℝ` via `EuclideanSpace ℝ (Fin 2)` -/

private def euclideanFin2EquivProd : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ where
  toFun z := (z 0, z 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 2)).continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd

private lemma exists_contDiff_one_touchesEvoFromAboveOn_of_differentiableAt
    {T t₀ x₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) T) {u : ℝ → ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (t₀, x₀))
    (hmax : IsLocalMax (fun p : ℝ × ℝ ↦ u p.1 p.2 - φ p) (t₀, x₀)) :
    ∃ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) ∧
      TauCeti.PDE.TouchesEvoFromAboveOn (Ioo (0 : ℝ) T) univ u ψ t₀ x₀ ∧
      deriv (fun t ↦ ψ t x₀) t₀ = fderiv ℝ φ (t₀, x₀) (1, 0) ∧
      gradient (ψ t₀) x₀ = fderiv ℝ φ (t₀, x₀) (0, 1) := by
  let e := euclideanFin2EquivProd
  let z₀ : EuclideanSpace ℝ (Fin 2) := e.symm (t₀, x₀)
  let φ₁ : ℝ × ℝ → ℝ := fun p ↦ φ p + (u t₀ x₀ - φ (t₀, x₀))
  let u' : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ u (e z).1 (e z).2
  let φ' : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ φ₁ (e z)
  have hez₀ : e z₀ = (t₀, x₀) := e.apply_symm_apply (t₀, x₀)
  have hφ₁_diff : DifferentiableAt ℝ φ₁ (t₀, x₀) := hφ.add_const _
  have hφ₁_fderiv : fderiv ℝ φ₁ (t₀, x₀) = fderiv ℝ φ (t₀, x₀) :=
    (hφ.hasFDerivAt.add_const _).fderiv
  have hφ₁_diff' : DifferentiableAt ℝ φ₁ (e z₀) := by rwa [hez₀]
  have hφ'_diff : DifferentiableAt ℝ φ' z₀ := hφ₁_diff'.comp z₀ e.differentiableAt
  have hφ'_touch : TauCeti.PDE.TouchesFromAboveOn univ u' φ' z₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_univ]
    refine ⟨mem_univ _, by simp [u', φ', φ₁, hez₀], ?_⟩
    have hmax' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), u p.1 p.2 ≤ φ₁ p := by
      filter_upwards [hmax] with p hp
      dsimp only [φ₁]
      linarith
    have hetend : Tendsto e (𝓝 z₀) (𝓝 (t₀, x₀)) := by
      rw [← hez₀]
      exact e.continuous.continuousAt.tendsto
    exact hetend.eventually hmax'
  have hex := (viscosityTestTouch_differentiableAt_iff_contDiff_one (Ω := univ) (u := u')
    (x := z₀) (p := ∇ φ' z₀)).mp ⟨φ', hφ'_diff, hφ'_touch, rfl⟩
  obtain ⟨ψ', hψ'_cd, hψ'_touch, hψ'_grad⟩ := hex
  let ψ : ℝ → ℝ → ℝ := fun t x ↦ ψ' (e.symm (t, x))
  have hψ_cd : ContDiff ℝ 1 (Function.uncurry ψ) := hψ'_cd.comp e.symm.contDiff
  have hψ_touch : TauCeti.PDE.TouchesEvoFromAboveOn (Ioo (0 : ℝ) T) univ u ψ t₀ x₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_univ] at hψ'_touch
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨ht₀, mem_univ _, ?_, ?_⟩
    · have h1 := hψ'_touch.2.1
      simpa [u', ψ, hez₀, z₀] using h1
    · have hestend : Tendsto e.symm (𝓝 (t₀, x₀)) (𝓝 z₀) :=
        e.symm.continuous.continuousAt.tendsto
      filter_upwards [(hestend.eventually hψ'_touch.2.2).filter_mono nhdsWithin_le_nhds] with p hp
      simpa [u', ψ, e.apply_symm_apply p] using hp
  have hψ'_fderiv : fderiv ℝ ψ' z₀ = fderiv ℝ φ' z₀ := by
    have h1 := (hψ'_cd.differentiable one_ne_zero z₀).hasGradientAt.hasFDerivAt
    have h2 := hφ'_diff.hasGradientAt.hasFDerivAt
    rw [h1.fderiv, h2.fderiv, hψ'_grad]
  have hψ_fderiv : fderiv ℝ (Function.uncurry ψ) (t₀, x₀) = fderiv ℝ φ (t₀, x₀) := by
    have h1 : HasFDerivAt (Function.uncurry ψ)
        ((fderiv ℝ ψ' z₀).comp e.symm.toContinuousLinearMap) (t₀, x₀) :=
      (hψ'_cd.differentiable one_ne_zero z₀).hasFDerivAt.comp (t₀, x₀) e.symm.hasFDerivAt
    have hφ₁_fd' : HasFDerivAt φ₁ (fderiv ℝ φ₁ (t₀, x₀)) (e z₀) := by
      rw [hez₀]; exact hφ₁_diff.hasFDerivAt
    have h2 : HasFDerivAt φ' ((fderiv ℝ φ₁ (t₀, x₀)).comp e.toContinuousLinearMap) z₀ :=
      hφ₁_fd'.comp z₀ e.hasFDerivAt
    rw [h1.fderiv, hψ'_fderiv, h2.fderiv, hφ₁_fderiv, ContinuousLinearMap.comp_assoc,
      ContinuousLinearEquiv.comp_coe, ContinuousLinearEquiv.symm_trans_self,
      ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_id]
  have hpart := fderiv_prod_apply_eq_partials (hψ_cd.differentiable one_ne_zero (t₀, x₀))
  refine ⟨ψ, hψ_cd, hψ_touch, ?_, ?_⟩
  · rw [← hψ_fderiv]
    exact hpart.1
  · rw [gradient_real_eq_deriv, ← hψ_fderiv]
    exact hpart.2

private lemma exists_contDiff_one_touchesEvoFromBelowOn_of_differentiableAt
    {T t₀ x₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) T) {u : ℝ → ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : DifferentiableAt ℝ φ (t₀, x₀))
    (hmin : IsLocalMin (fun p : ℝ × ℝ ↦ u p.1 p.2 - φ p) (t₀, x₀)) :
    ∃ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) ∧
      TauCeti.PDE.TouchesEvoFromBelowOn (Ioo (0 : ℝ) T) univ u ψ t₀ x₀ ∧
      deriv (fun t ↦ ψ t x₀) t₀ = fderiv ℝ φ (t₀, x₀) (1, 0) ∧
      gradient (ψ t₀) x₀ = fderiv ℝ φ (t₀, x₀) (0, 1) := by
  have hmax : IsLocalMax (fun p : ℝ × ℝ ↦ (-u p.1 p.2) - (-φ) p) (t₀, x₀) := by
    have h := hmin.neg
    simpa [sub_eq_add_neg, add_comm] using h
  obtain ⟨ψ, hψ_cd, hψ_touch, hψ_t, hψ_x⟩ :=
    exists_contDiff_one_touchesEvoFromAboveOn_of_differentiableAt (u := fun t x ↦ -u t x)
      ht₀ hφ.neg hmax
  refine ⟨fun t x ↦ -ψ t x, hψ_cd.neg, ?_, ?_, ?_⟩
  · rw [TauCeti.PDE.touchesEvoFromBelowOn_iff_neg]
    simpa only [neg_neg] using hψ_touch
  · have hfd : fderiv ℝ (-φ) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) := hφ.hasFDerivAt.neg.fderiv
    change deriv (-(fun t ↦ ψ t x₀)) t₀ = _
    rw [deriv.neg, hψ_t, hfd, neg_apply, neg_neg]
  · have hfd : fderiv ℝ (-φ) (t₀, x₀) = -fderiv ℝ φ (t₀, x₀) := hφ.hasFDerivAt.neg.fderiv
    rw [gradient_real_eq_deriv]
    change deriv (-ψ t₀) x₀ = _
    rw [deriv.neg, ← gradient_real_eq_deriv, hψ_x, hfd, neg_apply, neg_neg]

private lemma isFiniteHorizonBellmanSol_congr_on_Ioo {T lam : ℝ} {H : ℝ → ℝ}
    {θ V₁ V₂ : ℝ → ℝ → ℝ} (hV : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ, V₁ t x = V₂ t x) :
    TauCeti.PDE.IsFiniteHorizonBellmanSol T lam H θ V₁ ↔
      TauCeti.PDE.IsFiniteHorizonBellmanSol T lam H θ V₂ := by
  have hcongr_sub : ∀ {W₁ W₂ : ℝ → ℝ → ℝ},
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ, W₁ t x = W₂ t x) →
      TauCeti.PDE.IsFiniteHorizonBellmanSubsol T lam H θ W₁ →
      TauCeti.PDE.IsFiniteHorizonBellmanSubsol T lam H θ W₂ := fun {W₁ W₂} hW hsub ↦ by
    rw [TauCeti.PDE.isFiniteHorizonBellmanSubsol_iff] at hsub ⊢
    refine ⟨hsub.1.congr fun p hp ↦ (hW p.1 hp.1 p.2).symm, fun t₀ x₀ ht₀ φ hφ hmax ↦ ?_⟩
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), W₁ p.1 p.2 - φ p = W₂ p.1 p.2 - φ p := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩] with p hp
      rw [hW p.1 hp.1 p.2]
    have hmax1 : IsLocalMax (fun p : ℝ × ℝ ↦ W₁ p.1 p.2 - φ p) (t₀, x₀) := by
      filter_upwards [hmax, hev] with p hp heq
      rw [heq, hW t₀ ht₀ x₀]
      exact hp
    have hineq := hsub.2 t₀ x₀ ht₀ φ hφ hmax1
    rwa [hW t₀ ht₀ x₀] at hineq
  have hcongr_sup : ∀ {W₁ W₂ : ℝ → ℝ → ℝ},
      (∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ, W₁ t x = W₂ t x) →
      TauCeti.PDE.IsFiniteHorizonBellmanSupersol T lam H θ W₁ →
      TauCeti.PDE.IsFiniteHorizonBellmanSupersol T lam H θ W₂ := fun {W₁ W₂} hW hsup ↦ by
    rw [TauCeti.PDE.isFiniteHorizonBellmanSupersol_iff] at hsup ⊢
    refine ⟨hsup.1.congr fun p hp ↦ (hW p.1 hp.1 p.2).symm, fun t₀ x₀ ht₀ φ hφ hmin ↦ ?_⟩
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, x₀), W₁ p.1 p.2 - φ p = W₂ p.1 p.2 - φ p := by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩] with p hp
      rw [hW p.1 hp.1 p.2]
    have hmin1 : IsLocalMin (fun p : ℝ × ℝ ↦ W₁ p.1 p.2 - φ p) (t₀, x₀) := by
      filter_upwards [hmin, hev] with p hp heq
      rw [heq, hW t₀ ht₀ x₀]
      exact hp
    have hineq := hsup.2 t₀ x₀ ht₀ φ hφ hmin1
    rwa [hW t₀ ht₀ x₀] at hineq
  rw [TauCeti.PDE.isFiniteHorizonBellmanSol_iff, TauCeti.PDE.isFiniteHorizonBellmanSol_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hcongr_sub hV h1, hcongr_sup hV h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hcongr_sub (fun t ht x ↦ (hV t ht x).symm) h1,
      hcongr_sup (fun t ht x ↦ (hV t ht x).symm) h2⟩⟩

/-- **1D evolutionary HJ ↔ zero-discount finite-horizon Bellman equivalence**: for any `T : ℝ`,
Hamiltonian `H : ℝ → ℝ`, and `u` continuous on `(0, T) × ℝ`, `u` is a viscosity solution of
`∂_t u + H(∂_x u) = 0` on `(0, T) × ℝ` if and only if its time reversal `V(t, x) = u(T - t, x)`
is a finite-horizon Bellman viscosity solution of `-∂_t V + H(∂_x V) = 0` on `(0, T) × ℝ`. -/
theorem isEvolutiveHJSolutionOn_iff_finiteHorizonBellmanSol {T : ℝ}
    {H : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Ioo (0 : ℝ) T ×ˢ univ)) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ H p) (Ioo (0 : ℝ) T) univ u ↔
      TauCeti.PDE.IsFiniteHorizonBellmanSol T 0 (fun p ↦ -H p) 0 (fun t x ↦ u (T - t) x) := by
  let rev : ℝ × ℝ → ℝ × ℝ := fun p ↦ (T - p.1, p.2)
  have hrev_cont : Continuous rev := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hrev_maps : MapsTo rev (Ioo (0 : ℝ) T ×ˢ univ) (Ioo (0 : ℝ) T ×ˢ univ) := fun p hp ↦
    ⟨⟨sub_pos.mpr hp.1.2, sub_lt_self T hp.1.1⟩, mem_univ _⟩
  have hrev_fderiv : ∀ p : ℝ × ℝ, HasFDerivAt rev
      (((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := fun p ↦ by
    have h1 := ((hasFDerivAt_const T p).sub
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact h1.congr_fderiv (by ext <;> simp)
  have hV_cont : ContinuousOn (Function.uncurry (fun t x ↦ u (T - t) x))
      (Ioo (0 : ℝ) T ×ˢ univ) := hu_cont.comp hrev_cont.continuousOn hrev_maps
  rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff, TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff,
    TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff, TauCeti.PDE.isFiniteHorizonBellmanSol_iff,
    TauCeti.PDE.isFiniteHorizonBellmanSubsol_iff, TauCeti.PDE.isFiniteHorizonBellmanSupersol_iff]
  refine ⟨fun ⟨hsub, hsup⟩ ↦ ⟨⟨hV_cont, ?_⟩, ⟨hV_cont, ?_⟩⟩, fun ⟨⟨_, hsub⟩, ⟨_, hsup⟩⟩ ↦ ⟨?_, ?_⟩⟩
  · -- Subsolution forward
    intro t₀ x₀ ht₀ φ hφ hmax
    let s₀ : ℝ := T - t₀
    have hs₀ : s₀ ∈ Ioo (0 : ℝ) T := ⟨sub_pos.mpr ht₀.2, sub_lt_self T ht₀.1⟩
    let φ_r : ℝ × ℝ → ℝ := fun p ↦ φ (rev p)
    have hrev_s₀ : rev (s₀, x₀) = (t₀, x₀) := by simp [rev, s₀]
    have hφ' : DifferentiableAt ℝ φ (rev (s₀, x₀)) := by rwa [hrev_s₀]
    have hφ_r_diff : DifferentiableAt ℝ φ_r (s₀, x₀) :=
      hφ'.comp (s₀, x₀) (hrev_fderiv (s₀, x₀)).differentiableAt
    have hmax_r : IsLocalMax (fun p : ℝ × ℝ ↦ u p.1 p.2 - φ_r p) (s₀, x₀) := by
      have htend : Tendsto rev (𝓝 (s₀, x₀)) (𝓝 (t₀, x₀)) := by
        rw [← hrev_s₀]; exact hrev_cont.continuousAt.tendsto
      filter_upwards [htend.eventually hmax] with p hp
      simpa [rev, φ_r, s₀] using hp
    obtain ⟨ψ, hψ_cd, hψ_touch, hψ_t, hψ_x⟩ :=
      exists_contDiff_one_touchesEvoFromAboveOn_of_differentiableAt hs₀ hφ_r_diff hmax_r
    have hineq := hsub s₀ x₀ ψ (hψ_cd.contDiffAt) hψ_touch
    have hφfd' : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (rev (s₀, x₀)) := by
      rw [hrev_s₀]; exact hφ.hasFDerivAt
    have hfd : fderiv ℝ φ_r (s₀, x₀) =
        (fderiv ℝ φ (t₀, x₀)).comp
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      (hφfd'.comp (s₀, x₀) (hrev_fderiv (s₀, x₀))).fderiv
    have ht_eq : deriv (fun t ↦ ψ t x₀) s₀ = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      rw [hψ_t, hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
          -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [harg, map_neg]
    have hx_eq : gradient (ψ s₀) x₀ = fderiv ℝ φ (t₀, x₀) (0, 1) := by
      rw [hψ_x, hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
          ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [harg]
    rw [ht_eq, hx_eq] at hineq
    simp only [zero_mul, zero_sub, sub_neg_eq_add, Pi.zero_apply]
    linarith
  · -- Supersolution forward
    intro t₀ x₀ ht₀ φ hφ hmin
    let s₀ : ℝ := T - t₀
    have hs₀ : s₀ ∈ Ioo (0 : ℝ) T := ⟨sub_pos.mpr ht₀.2, sub_lt_self T ht₀.1⟩
    let φ_r : ℝ × ℝ → ℝ := fun p ↦ φ (rev p)
    have hrev_s₀ : rev (s₀, x₀) = (t₀, x₀) := by simp [rev, s₀]
    have hφ' : DifferentiableAt ℝ φ (rev (s₀, x₀)) := by rwa [hrev_s₀]
    have hφ_r_diff : DifferentiableAt ℝ φ_r (s₀, x₀) :=
      hφ'.comp (s₀, x₀) (hrev_fderiv (s₀, x₀)).differentiableAt
    have hmin_r : IsLocalMin (fun p : ℝ × ℝ ↦ u p.1 p.2 - φ_r p) (s₀, x₀) := by
      have htend : Tendsto rev (𝓝 (s₀, x₀)) (𝓝 (t₀, x₀)) := by
        rw [← hrev_s₀]; exact hrev_cont.continuousAt.tendsto
      filter_upwards [htend.eventually hmin] with p hp
      simpa [rev, φ_r, s₀] using hp
    obtain ⟨ψ, hψ_cd, hψ_touch, hψ_t, hψ_x⟩ :=
      exists_contDiff_one_touchesEvoFromBelowOn_of_differentiableAt hs₀ hφ_r_diff hmin_r
    have hineq := hsup s₀ x₀ ψ (hψ_cd.contDiffAt) hψ_touch
    have hφfd' : HasFDerivAt φ (fderiv ℝ φ (t₀, x₀)) (rev (s₀, x₀)) := by
      rw [hrev_s₀]; exact hφ.hasFDerivAt
    have hfd : fderiv ℝ φ_r (s₀, x₀) =
        (fderiv ℝ φ (t₀, x₀)).comp
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      (hφfd'.comp (s₀, x₀) (hrev_fderiv (s₀, x₀))).fderiv
    have ht_eq : deriv (fun t ↦ ψ t x₀) s₀ = -fderiv ℝ φ (t₀, x₀) (1, 0) := by
      rw [hψ_t, hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
          -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [harg, map_neg]
    have hx_eq : gradient (ψ s₀) x₀ = fderiv ℝ φ (t₀, x₀) (0, 1) := by
      rw [hψ_x, hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
          ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [harg]
    rw [ht_eq, hx_eq] at hineq
    simp only [zero_mul, zero_sub, sub_neg_eq_add, Pi.zero_apply]
    linarith
  · -- Subsolution backward
    intro s₀ x₀ φ hφ ht
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
    rcases ht with ⟨hs₀, _, heq, hle⟩
    let t₀ : ℝ := T - s₀
    have ht₀ : t₀ ∈ Ioo (0 : ℝ) T := ⟨sub_pos.mpr hs₀.2, sub_lt_self T hs₀.1⟩
    let φ_r : ℝ × ℝ → ℝ := fun p ↦ φ (T - p.1) p.2
    have hrev_t₀ : rev (t₀, x₀) = (s₀, x₀) := by simp [rev, t₀]
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (s₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    have hφ_diff' : DifferentiableAt ℝ (Function.uncurry φ) (rev (t₀, x₀)) := by rwa [hrev_t₀]
    have hφ_r_diff : DifferentiableAt ℝ φ_r (t₀, x₀) :=
      hφ_diff'.comp (t₀, x₀) (hrev_fderiv (t₀, x₀)).differentiableAt
    have hmax : IsLocalMax (fun p : ℝ × ℝ ↦ u (T - p.1) p.2 - φ_r p) (t₀, x₀) := by
      rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs₀, mem_univ _⟩)] at hle
      have htend : Tendsto rev (𝓝 (t₀, x₀)) (𝓝 (s₀, x₀)) := by
        rw [← hrev_t₀]; exact hrev_cont.continuousAt.tendsto
      filter_upwards [htend.eventually hle] with p hp
      simp only [φ_r, t₀, sub_sub_cancel, heq, sub_self]
      linarith
    have hineq := hsub t₀ x₀ ht₀ φ_r hφ_r_diff hmax
    have hφfd' : HasFDerivAt (Function.uncurry φ)
        (fderiv ℝ (Function.uncurry φ) (s₀, x₀)) (rev (t₀, x₀)) := by
      rw [hrev_t₀]; exact hφ_diff.hasFDerivAt
    have hfd : fderiv ℝ φ_r (t₀, x₀) =
        (fderiv ℝ (Function.uncurry φ) (s₀, x₀)).comp
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      (hφfd'.comp (t₀, x₀) (hrev_fderiv (t₀, x₀))).fderiv
    have hpart := fderiv_prod_apply_eq_partials hφ_diff
    have ht_eq : fderiv ℝ φ_r (t₀, x₀) (1, 0) = -deriv (fun t ↦ φ t x₀) s₀ := by
      rw [hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
          -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [harg, map_neg, ← hpart.1]; rfl
    have hx_eq : fderiv ℝ φ_r (t₀, x₀) (0, 1) = gradient (φ s₀) x₀ := by
      rw [hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
          ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [harg, gradient_real_eq_deriv, ← hpart.2]; rfl
    rw [ht_eq, hx_eq] at hineq
    simp only [zero_mul, sub_neg_eq_add, Pi.zero_apply] at hineq
    linarith
  · -- Supersolution backward
    intro s₀ x₀ φ hφ ht
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht
    rcases ht with ⟨hs₀, _, heq, hge⟩
    let t₀ : ℝ := T - s₀
    have ht₀ : t₀ ∈ Ioo (0 : ℝ) T := ⟨sub_pos.mpr hs₀.2, sub_lt_self T hs₀.1⟩
    let φ_r : ℝ × ℝ → ℝ := fun p ↦ φ (T - p.1) p.2
    have hrev_t₀ : rev (t₀, x₀) = (s₀, x₀) := by simp [rev, t₀]
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (s₀, x₀) :=
      hφ.differentiableAt one_ne_zero
    have hφ_diff' : DifferentiableAt ℝ (Function.uncurry φ) (rev (t₀, x₀)) := by rwa [hrev_t₀]
    have hφ_r_diff : DifferentiableAt ℝ φ_r (t₀, x₀) :=
      hφ_diff'.comp (t₀, x₀) (hrev_fderiv (t₀, x₀)).differentiableAt
    have hmin : IsLocalMin (fun p : ℝ × ℝ ↦ u (T - p.1) p.2 - φ_r p) (t₀, x₀) := by
      rw [nhdsWithin_eq_nhds.mpr ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs₀, mem_univ _⟩)] at hge
      have htend : Tendsto rev (𝓝 (t₀, x₀)) (𝓝 (s₀, x₀)) := by
        rw [← hrev_t₀]; exact hrev_cont.continuousAt.tendsto
      filter_upwards [htend.eventually hge] with p hp
      simp only [φ_r, t₀, sub_sub_cancel, heq, sub_self]
      linarith
    have hineq := hsup t₀ x₀ ht₀ φ_r hφ_r_diff hmin
    have hφfd' : HasFDerivAt (Function.uncurry φ)
        (fderiv ℝ (Function.uncurry φ) (s₀, x₀)) (rev (t₀, x₀)) := by
      rw [hrev_t₀]; exact hφ_diff.hasFDerivAt
    have hfd : fderiv ℝ φ_r (t₀, x₀) =
        (fderiv ℝ (Function.uncurry φ) (s₀, x₀)).comp
          ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      (hφfd'.comp (t₀, x₀) (hrev_fderiv (t₀, x₀))).fderiv
    have hpart := fderiv_prod_apply_eq_partials hφ_diff
    have ht_eq : fderiv ℝ φ_r (t₀, x₀) (1, 0) = -deriv (fun t ↦ φ t x₀) s₀ := by
      rw [hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
          -((1 : ℝ), (0 : ℝ)) := by ext <;> simp
      rw [harg, map_neg, ← hpart.1]; rfl
    have hx_eq : fderiv ℝ φ_r (t₀, x₀) (0, 1) = gradient (φ s₀) x₀ := by
      rw [hfd, ContinuousLinearMap.comp_apply]
      have harg : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
          ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [harg, gradient_real_eq_deriv, ← hpart.2]; rfl
    rw [ht_eq, hx_eq] at hineq
    simp only [zero_mul, sub_neg_eq_add, Pi.zero_apply] at hineq
    linarith

private lemma isFiniteHorizonBellmanSol_exp_mul {T lam₁ lam₂ : ℝ} {w : ℝ → ℝ → ℝ}
    (hw : TauCeti.PDE.IsFiniteHorizonBellmanSol T lam₁ (fun p : ℝ ↦ -|p|) 0 w) :
    TauCeti.PDE.IsFiniteHorizonBellmanSol T (lam₁ + lam₂) (fun p : ℝ ↦ -|p|) 0
      (fun t x ↦ Real.exp (lam₂ * t) * w t x) := by
  let V : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (lam₂ * t) * w t x
  rw [TauCeti.PDE.isFiniteHorizonBellmanSol_iff, TauCeti.PDE.isFiniteHorizonBellmanSubsol_iff,
    TauCeti.PDE.isFiniteHorizonBellmanSupersol_iff] at hw ⊢
  have hexp_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (lam₂ * p.1)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have hV_cont : ContinuousOn (Function.uncurry V) (Ioo (0 : ℝ) T ×ˢ univ) :=
    hexp_cont.continuousOn.mul hw.1.1
  have hderiv_ψ : ∀ (t₀ x₀ : ℝ) (φ : ℝ × ℝ → ℝ), DifferentiableAt ℝ φ (t₀, x₀) →
      let φ₁ : ℝ × ℝ → ℝ := fun p ↦ φ p + (V t₀ x₀ - φ (t₀, x₀))
      let ψ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam₂ * p.1) * φ₁ p
      DifferentiableAt ℝ ψ (t₀, x₀) ∧
      fderiv ℝ ψ (t₀, x₀) (1, 0) =
        Real.exp (-lam₂ * t₀) * (-lam₂ * V t₀ x₀ + fderiv ℝ φ (t₀, x₀) (1, 0)) ∧
      fderiv ℝ ψ (t₀, x₀) (0, 1) =
        Real.exp (-lam₂ * t₀) * fderiv ℝ φ (t₀, x₀) (0, 1) := by
    intro t₀ x₀ φ hφ φ₁ ψ
    have hφ₁_fd : HasFDerivAt φ₁ (fderiv ℝ φ (t₀, x₀)) (t₀, x₀) := hφ.hasFDerivAt.add_const _
    have he_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (-lam₂ * p.1))
        ((Real.exp (-lam₂ * t₀) * (-lam₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, x₀) := by
      have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ -lam₂ * p.1)
          ((-lam₂) • ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, x₀) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul (-lam₂)
      have hc := (Real.hasDerivAt_exp (-lam₂ * t₀)).comp_hasFDerivAt (t₀, x₀) hlin
      exact hc.congr_fderiv (by simp [smul_smul])
    have hψ_fd : HasFDerivAt ψ
        (Real.exp (-lam₂ * t₀) • fderiv ℝ φ (t₀, x₀) +
          φ₁ (t₀, x₀) • ((Real.exp (-lam₂ * t₀) * (-lam₂)) • ContinuousLinearMap.fst ℝ ℝ ℝ))
        (t₀, x₀) := he_fd.mul hφ₁_fd
    refine ⟨hψ_fd.differentiableAt, ?_, ?_⟩
    · rw [hψ_fd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, φ₁,
        add_sub_cancel]
      ring
    · rw [hψ_fd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
        mul_zero, add_zero]
  refine ⟨⟨hV_cont, ?_⟩, ⟨hV_cont, ?_⟩⟩
  · intro t₀ x₀ ht₀ φ hφ hmax
    let φ₁ : ℝ × ℝ → ℝ := fun p ↦ φ p + (V t₀ x₀ - φ (t₀, x₀))
    let ψ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam₂ * p.1) * φ₁ p
    obtain ⟨hψ_diff, hψ_t, hψ_x⟩ := hderiv_ψ t₀ x₀ φ hφ
    have hmax_w : IsLocalMax (fun p : ℝ × ℝ ↦ w p.1 p.2 - ψ p) (t₀, x₀) := by
      filter_upwards [hmax] with p hp
      have h1 : V p.1 p.2 ≤ φ₁ p := by dsimp only [φ₁]; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam₂ * p.1)).le
      have hcancel : Real.exp (-lam₂ * p.1) * V p.1 p.2 = w p.1 p.2 := by
        dsimp only [V]
        rw [← mul_assoc, ← Real.exp_add, show -lam₂ * p.1 + lam₂ * p.1 = 0 by ring,
          Real.exp_zero, one_mul]
      have hcancel0 : Real.exp (-lam₂ * t₀) * V t₀ x₀ = w t₀ x₀ := by
        dsimp only [V]
        rw [← mul_assoc, ← Real.exp_add, show -lam₂ * t₀ + lam₂ * t₀ = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hcancel] at hmul
      dsimp only [ψ, φ₁] at hmul ⊢
      rw [add_sub_cancel, hcancel0]
      linarith
    have hineq := hw.1.2 t₀ x₀ ht₀ ψ hψ_diff hmax_w
    rw [hψ_t, hψ_x, abs_mul, abs_of_pos (Real.exp_pos (-lam₂ * t₀))] at hineq
    have hw_eq : w t₀ x₀ = Real.exp (-lam₂ * t₀) * V t₀ x₀ := by
      dsimp only [V]
      rw [← mul_assoc, ← Real.exp_add, show -lam₂ * t₀ + lam₂ * t₀ = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hw_eq] at hineq
    simp only [sub_neg_eq_add, Pi.zero_apply] at hineq ⊢
    have hfac : Real.exp (-lam₂ * t₀) *
        ((lam₁ + lam₂) * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) + |fderiv ℝ φ (t₀, x₀) (0, 1)|) ≤
        0 := by linarith
    exact nonpos_of_mul_nonpos_right hfac (Real.exp_pos (-lam₂ * t₀))
  · intro t₀ x₀ ht₀ φ hφ hmin
    let φ₁ : ℝ × ℝ → ℝ := fun p ↦ φ p + (V t₀ x₀ - φ (t₀, x₀))
    let ψ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam₂ * p.1) * φ₁ p
    obtain ⟨hψ_diff, hψ_t, hψ_x⟩ := hderiv_ψ t₀ x₀ φ hφ
    have hmin_w : IsLocalMin (fun p : ℝ × ℝ ↦ w p.1 p.2 - ψ p) (t₀, x₀) := by
      filter_upwards [hmin] with p hp
      have h1 : φ₁ p ≤ V p.1 p.2 := by dsimp only [φ₁]; linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam₂ * p.1)).le
      have hcancel : Real.exp (-lam₂ * p.1) * V p.1 p.2 = w p.1 p.2 := by
        dsimp only [V]
        rw [← mul_assoc, ← Real.exp_add, show -lam₂ * p.1 + lam₂ * p.1 = 0 by ring,
          Real.exp_zero, one_mul]
      have hcancel0 : Real.exp (-lam₂ * t₀) * V t₀ x₀ = w t₀ x₀ := by
        dsimp only [V]
        rw [← mul_assoc, ← Real.exp_add, show -lam₂ * t₀ + lam₂ * t₀ = 0 by ring,
          Real.exp_zero, one_mul]
      rw [hcancel] at hmul
      dsimp only [ψ, φ₁] at hmul ⊢
      rw [add_sub_cancel, hcancel0]
      linarith
    have hineq := hw.2.2 t₀ x₀ ht₀ ψ hψ_diff hmin_w
    rw [hψ_t, hψ_x, abs_mul, abs_of_pos (Real.exp_pos (-lam₂ * t₀))] at hineq
    have hw_eq : w t₀ x₀ = Real.exp (-lam₂ * t₀) * V t₀ x₀ := by
      dsimp only [V]
      rw [← mul_assoc, ← Real.exp_add, show -lam₂ * t₀ + lam₂ * t₀ = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hw_eq] at hineq
    simp only [sub_neg_eq_add, Pi.zero_apply] at hineq ⊢
    have hfac : 0 ≤ Real.exp (-lam₂ * t₀) *
        ((lam₁ + lam₂) * V t₀ x₀ - fderiv ℝ φ (t₀, x₀) (1, 0) + |fderiv ℝ φ (t₀, x₀) (0, 1)|) := by
      linarith
    exact nonneg_of_mul_nonneg_right hfac (Real.exp_pos (-lam₂ * t₀))

/-- **Discounted exponential integrating-factor equivalence for the 1D eikonal equation**: for
any `T : ℝ`, any discount rate `lam : ℝ`, and `u` continuous on `(0, T) × ℝ`, `u` solves
`∂_t u + |∂_x u| = 0` on `(0, T) × ℝ` if and only if `V(t, x) = exp(lam * t) * u(T - t, x)` is a
finite-horizon discounted Bellman viscosity solution of `lam * V - ∂_t V + |∂_x V| = 0`. -/
theorem isFiniteHorizonBellmanSol_exp_timeReverse_of_eikonal {T : ℝ} (lam : ℝ)
    {u : ℝ → ℝ → ℝ} (hu_cont : ContinuousOn (Function.uncurry u) (Ioo (0 : ℝ) T ×ˢ univ)) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p : ℝ ↦ |p|) (Ioo (0 : ℝ) T) univ u ↔
      TauCeti.PDE.IsFiniteHorizonBellmanSol T lam (fun p : ℝ ↦ -|p|) 0
        (fun t x ↦ Real.exp (lam * t) * u (T - t) x) := by
  rw [isEvolutiveHJSolutionOn_iff_finiteHorizonBellmanSol hu_cont]
  refine ⟨fun h0 ↦ ?_, fun hlam ↦ ?_⟩
  · simpa using isFiniteHorizonBellmanSol_exp_mul (lam₁ := 0) (lam₂ := lam) h0
  · have hback := isFiniteHorizonBellmanSol_exp_mul (lam₁ := lam) (lam₂ := -lam) hlam
    rw [add_neg_cancel] at hback
    refine (isFiniteHorizonBellmanSol_congr_on_Ioo ?_).mp hback
    intro t _ x
    rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]

/-- **Ishii–Perron envelope ↔ finite-horizon discounted Bellman bridge**: for any `T > 0`,
discount rate `lam : ℝ`, `K`-Lipschitz datum `u₀ : ℝ → ℝ`, and `K ≤ M`, the exponentially
discounted time-reversed metric Perron envelope
`V(t, x) = exp(lam * t) * metricPerronSup id u₀ M (x, T - t)` coincides with the discounted
eikonal Hopf–Lax semigroup on `[0, T] × ℝ`, satisfies the terminal condition
`V(T, x) = exp(lam * T) * u₀(x)`, and solves the finite-horizon discounted Bellman equation
`lam * V - ∂_t V + |∂_x V| = 0` on `(0, T) × ℝ`. -/
theorem perronEnvelope_discountedBellman_bridge {T : ℝ} (hT : 0 < T) (lam : ℝ)
    {K : ℝ≥0} {u₀ : ℝ → ℝ} (hu₀ : LipschitzWith K u₀) {M : ℝ} (hM : (K : ℝ) ≤ M) :
    let V : ℝ → ℝ → ℝ := fun t x ↦
      Real.exp (lam * t) * PaperLib.MetricViscosity.metricPerronSup id u₀ M (x, T - t)
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      V t x = Real.exp (lam * t) * PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x (T - t)) ∧
    (∀ x : ℝ, V T x = Real.exp (lam * T) * u₀ x) ∧
    TauCeti.PDE.IsFiniteHorizonBellmanSol T lam (fun p : ℝ ↦ -|p|) 0 V := by
  intro V
  have hcoinc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      V t x = Real.exp (lam * t) * PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x (T - t) :=
      fun t ht x ↦ by
    dsimp only [V]
    rw [metricPerronSup_eq_eikonalInfHopfLax hu₀ hM x (sub_nonneg.mpr ht.2)]
  refine ⟨hcoinc, fun x ↦ ?_, ?_⟩
  · rw [hcoinc T ⟨hT.le, le_rfl⟩ x, sub_self,
      PaperLib.MetricViscosity.eikonalInfHopfLax_of_nonpos u₀ x le_rfl]
  · have hek_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p : ℝ ↦ |p|) (Ioo (0 : ℝ) T) univ
        (fun t x ↦ PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x t) :=
      (isEvolutiveHJSolutionOn_eikonalInfHopfLax_real hu₀).mono (isOpen_Ioo.prod isOpen_univ)
        Ioo_subset_Ioi_self Subset.rfl
    have hek_cont : ContinuousOn
        (Function.uncurry fun t x ↦ PaperLib.MetricViscosity.eikonalInfHopfLax u₀ x t)
        (Ioo (0 : ℝ) T ×ˢ univ) :=
      (PaperLib.MetricViscosity.continuousOn_eikonalInfHopfLax hu₀).comp
        (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨mem_univ _, hp.1.1.le⟩
    have hbell := (isFiniteHorizonBellmanSol_exp_timeReverse_of_eikonal lam hek_cont).mp hek_sol
    exact (isFiniteHorizonBellmanSol_congr_on_Ioo fun t ht x ↦
      (hcoinc t (Ioo_subset_Icc_self ht) x).symm).mp hbell

/-- **Coercive convex Ishii–Perron ↔ finite-horizon Bellman bridge**: for any coercive convex
radial Hamiltonian `H`, `T > 0`, `K`-Lipschitz datum `u₀ : ℝ → ℝ`, and `M ≥ sup_{[0, K]} |H|`,
the time-reversed metric Perron envelope `V(t, x) = metricPerronSup H u₀ M (x, T - t)` coincides
with `metricHopfLax H u₀ x (T - t)` on `[0, T] × ℝ`, satisfies `V(T, x) = u₀(x)`, and solves the
zero-discount finite-horizon Bellman equation `-∂_t V + H(|∂_x V|) = 0` on `(0, T) × ℝ`. -/
theorem perronEnvelope_finiteHorizonBellman_of_coerciveConvex {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) {T : ℝ} (hT : 0 < T)
    {K : ℝ≥0} {u₀ : ℝ → ℝ} (hu₀ : LipschitzWith K u₀)
    {M : ℝ} (hM : ∀ q ∈ Icc (0 : ℝ) (K : ℝ), |H q| ≤ M) :
    let V : ℝ → ℝ → ℝ := fun t x ↦ PaperLib.MetricViscosity.metricPerronSup H u₀ M (x, T - t)
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, V t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x (T - t)) ∧
    (∀ x : ℝ, V T x = u₀ x) ∧
    TauCeti.PDE.IsFiniteHorizonBellmanSol T 0 (fun p : ℝ ↦ -H |p|) 0 V := by
  intro V
  have hcoinc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      V t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x (T - t) :=
    fun t ht x ↦ metricPerronSup_eq_metricHopfLax hH hu₀ hM x (sub_nonneg.mpr ht.2)
  refine ⟨hcoinc, fun x ↦ ?_, ?_⟩
  · rw [hcoinc T ⟨hT.le, le_rfl⟩ x, sub_self,
      PaperLib.MetricViscosity.metricHopfLax_of_nonpos H u₀ x le_rfl]
  · have hhl_sol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p : ℝ ↦ H |p|) (Ioo (0 : ℝ) T) univ
        (fun t x ↦ PaperLib.MetricViscosity.metricHopfLax H u₀ x t) := by
      have h1 := (isEvolutiveHJSolutionOn_metricHopfLax hH hu₀).mono (I' := Ioo (0 : ℝ) T)
        (isOpen_Ioo.prod isOpen_univ) Ioo_subset_Ioi_self Subset.rfl
      exact h1.congr (fun _ _ p ↦ by rw [radialHamiltonian_apply, Real.norm_eq_abs])
        (fun _ _ _ _ ↦ rfl)
    have hhl_cont : ContinuousOn
        (Function.uncurry fun t x ↦ PaperLib.MetricViscosity.metricHopfLax H u₀ x t)
        (Ioo (0 : ℝ) T ×ˢ univ) :=
      (hH.continuousOn_metricHopfLax hu₀).comp
        (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦ ⟨mem_univ _, hp.1.1.le⟩
    have hbell := (isEvolutiveHJSolutionOn_iff_finiteHorizonBellmanSol hhl_cont).mp hhl_sol
    exact (isFiniteHorizonBellmanSol_congr_on_Ioo fun t ht x ↦
      (hcoinc t (Ioo_subset_Icc_self ht) x).symm).mp hbell

/-- **Ishii–Perron supremum stability for stationary discounted Bellman subsolutions**: if a
nonempty family `ℱ` of viscosity subsolutions of `λ V + c V' - H(V') ≤ Θ` (with `H, Θ` continuous)
is pointwise bounded above and has a continuous pointwise supremum `V`, then `V` is itself a
Bellman viscosity subsolution. -/
theorem isBellmanViscositySubsol_sSup_of_continuous {lam c : ℝ} {H Θ : ℝ → ℝ}
    (hH : Continuous H) (hΘ : Continuous Θ) {ℱ : Set (ℝ → ℝ)} (hℱ_ne : ℱ.Nonempty)
    (hℱ_sub : ∀ v ∈ ℱ, TauCeti.PDE.IsBellmanViscositySubsol lam c H Θ v)
    (hℱ_bdd : ∀ s : ℝ, BddAbove ((fun v : ℝ → ℝ ↦ v s) '' ℱ))
    (hV_cont : Continuous (fun s ↦ sSup ((fun v : ℝ → ℝ ↦ v s) '' ℱ))) :
    TauCeti.PDE.IsBellmanViscositySubsol lam c H Θ
      (fun s ↦ sSup ((fun v : ℝ → ℝ ↦ v s) '' ℱ)) := by
  let V : ℝ → ℝ := fun s ↦ sSup ((fun v : ℝ → ℝ ↦ v s) '' ℱ)
  rw [TauCeti.PDE.isBellmanViscositySubsol_iff]
  refine ⟨hV_cont, fun s₀ φ hφ hmax ↦ ?_⟩
  -- Step 1: upgrade `DifferentiableAt` test function `φ` to a globally `C^1` touching function `ψ`
  let φ₁ : ℝ → ℝ := fun s ↦ φ s + (V s₀ - φ s₀)
  have hφ₁_diff : DifferentiableAt ℝ φ₁ s₀ := hφ.add_const _
  have hφ₁_touch : TauCeti.PDE.TouchesFromAboveOn univ V φ₁ s₀ := by
    rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_univ]
    refine ⟨mem_univ _, by simp [φ₁], ?_⟩
    filter_upwards [hmax] with s hs
    dsimp only [φ₁]; linarith
  have hφ₁_grad : ∇ φ₁ s₀ = deriv φ s₀ := by
    rw [gradient_real_eq_deriv]
    exact (hφ.hasDerivAt.add_const _).deriv
  obtain ⟨ψ, hψ_cd, hψ_touch, hψ_grad⟩ :=
    (viscosityTestTouch_differentiableAt_iff_contDiff_one (Ω := univ) (u := V) (x := s₀)
      (p := deriv φ s₀)).mp ⟨φ₁, hφ₁_diff, hφ₁_touch, hφ₁_grad⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_univ] at hψ_touch
  rcases hψ_touch with ⟨_, hψ_eq, hψ_le⟩
  rw [Metric.eventually_nhds_iff] at hψ_le
  obtain ⟨r, hr_pos, hr_ball⟩ := hψ_le
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hψ_Icc : ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), V s ≤ ψ s := fun s hs ↦ by
    apply hr_ball
    rw [Real.dist_eq, abs_lt]
    dsimp only [δ] at hs
    constructor <;> linarith [hs.1, hs.2, hr_pos]
  -- Step 2: add quadratic penalty `(s - s₀)^2` for strict maximum on `[s₀ - δ, s₀ + δ]`
  let ψ₂ : ℝ → ℝ := fun s ↦ ψ s + (s - s₀) ^ 2
  have hψ₂_cd : ContDiff ℝ 1 ψ₂ := hψ_cd.add ((contDiff_id.sub contDiff_const).pow 2)
  have hψ₂_diff : Differentiable ℝ ψ₂ := hψ₂_cd.differentiable one_ne_zero
  have hψ₂_deriv_cont : Continuous (deriv ψ₂) := hψ₂_cd.continuous_deriv le_rfl
  have hψ₂_s₀ : ψ₂ s₀ = V s₀ := by simp [ψ₂, hψ_eq]
  have hψ₂_deriv_s₀ : deriv ψ₂ s₀ = deriv φ s₀ := by
    have hq : HasDerivAt (fun s : ℝ ↦ (s - s₀) ^ 2) 0 s₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (s - s₀) ^ 2) ((2 : ℕ) * (s₀ - s₀) ^ (2 - 1) * 1) s₀ :=
        ((hasDerivAt_id s₀).sub_const s₀).pow 2
      simpa using h1
    have hψ₂_hd : HasDerivAt ψ₂ (deriv ψ s₀ + 0) s₀ :=
      (hψ_cd.differentiable one_ne_zero s₀).hasDerivAt.add hq
    rw [hψ₂_hd.deriv, add_zero, ← gradient_real_eq_deriv, hψ_grad]
  -- Step 3: choose maximizing sequence `(v_n, s_n)` on `[s₀ - δ, s₀ + δ]`
  have hstep : ∀ n : ℕ, ∃ v ∈ ℱ, ∃ s ∈ Icc (s₀ - δ) (s₀ + δ),
      V s₀ - 1 / (n + 1 : ℝ) < v s₀ ∧
      IsMaxOn (fun y ↦ v y - ψ₂ y) (Icc (s₀ - δ) (s₀ + δ)) s := fun n ↦ by
    have hlt : V s₀ - 1 / (n + 1 : ℝ) < sSup ((fun v : ℝ → ℝ ↦ v s₀) '' ℱ) := by
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      dsimp only [V]; linarith
    obtain ⟨_, ⟨v, hv, rfl⟩, hvs₀⟩ := exists_lt_of_lt_csSup (hℱ_ne.image _) hlt
    have hcomp : IsCompact (Icc (s₀ - δ) (s₀ + δ)) := isCompact_Icc
    have hne : (Icc (s₀ - δ) (s₀ + δ)).Nonempty := ⟨s₀, by linarith, by linarith⟩
    have hcont : ContinuousOn (fun y ↦ v y - ψ₂ y) (Icc (s₀ - δ) (s₀ + δ)) :=
      ((hℱ_sub v hv).continuous.sub hψ₂_diff.continuous).continuousOn
    obtain ⟨s, hs_mem, hs_max⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨v, hv, s, hs_mem, hvs₀, hs_max⟩
  choose v hv s hs_mem hvs₀ hs_max using hstep
  have hv_le_V : ∀ n : ℕ, ∀ y : ℝ, v n y ≤ V y := fun n y ↦
    le_csSup (hℱ_bdd y) ⟨v n, hv n, rfl⟩
  have hs_sq : ∀ n : ℕ, (s n - s₀) ^ 2 ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
    have hs₀_mem : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
    have h1 : v n s₀ - ψ₂ s₀ ≤ v n (s n) - ψ₂ (s n) := hs_max n hs₀_mem
    have h2 : v n (s n) ≤ V (s n) := hv_le_V n (s n)
    have h3 : V (s n) ≤ ψ (s n) := hψ_Icc (s n) (hs_mem n)
    dsimp only [ψ₂] at h1
    linarith [hvs₀ n, hψ₂_s₀]
  -- Step 4: deduce `s n → s₀` and `v n (s n) → V s₀`
  have hs_tendsto : Tendsto s atTop (𝓝 s₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h1 : 1 / (n + 1 : ℝ) < ε ^ 2 := by
      have hN' : 1 / ε ^ 2 < (n + 1 : ℝ) :=
        hN.trans_le (by exact_mod_cast (Nat.le_trans hn (Nat.le_succ n)))
      rw [div_lt_iff₀ hn_pos]
      have h2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hN'
      linarith
    have hsq_lt : (s n - s₀) ^ 2 < ε ^ 2 := (hs_sq n).trans_lt h1
    nlinarith [sq_abs (s n - s₀), abs_nonneg (s n - s₀)]
  have hv_tendsto : Tendsto (fun n ↦ v n (s n)) atTop (𝓝 (V s₀)) := by
    have hlow : Tendsto (fun n : ℕ ↦ ψ₂ (s n) - 1 / (n + 1 : ℝ)) atTop (𝓝 (V s₀)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ψ₂ (s n)) atTop (𝓝 (V s₀)) := by
        simpa [Function.comp_def, hψ₂_s₀] using (hψ₂_diff.continuous.tendsto s₀).comp hs_tendsto
      have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.sub h2
    have hhigh : Tendsto (fun n : ℕ ↦ V (s n)) atTop (𝓝 (V s₀)) :=
      (hV_cont.tendsto s₀).comp hs_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun n ↦ ?_) (fun n ↦ hv_le_V n (s n))
    have hs₀_mem : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
    have h1 : v n s₀ - ψ₂ s₀ ≤ v n (s n) - ψ₂ (s n) := hs_max n hs₀_mem
    linarith [hvs₀ n, hψ₂_s₀]
  -- Step 5: for large `n`, `s n ∈ (s₀ - δ, s₀ + δ)` gives a local maximum; pass to the limit
  have hev_ineq : ∀ᶠ n : ℕ in atTop,
      lam * v n (s n) + c * deriv ψ₂ (s n) - H (deriv ψ₂ (s n)) ≤ Θ (s n) := by
    have hev_ioo : ∀ᶠ n : ℕ in atTop, s n ∈ Ioo (s₀ - δ) (s₀ + δ) :=
      hs_tendsto.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    filter_upwards [hev_ioo] with n hn
    have hloc : IsLocalMax (fun y ↦ v n y - ψ₂ y) (s n) := by
      filter_upwards [isOpen_Ioo.mem_nhds hn] with y hy
      exact hs_max n (Ioo_subset_Icc_self hy)
    exact (hℱ_sub (v n) (hv n)).le_at (hψ₂_diff (s n)) hloc
  have hlhs : Tendsto (fun n : ℕ ↦ lam * v n (s n) + c * deriv ψ₂ (s n) - H (deriv ψ₂ (s n)))
      atTop (𝓝 (lam * V s₀ + c * deriv φ s₀ - H (deriv φ s₀))) := by
    have hd : Tendsto (fun n : ℕ ↦ deriv ψ₂ (s n)) atTop (𝓝 (deriv φ s₀)) := by
      simpa [Function.comp_def, hψ₂_deriv_s₀] using (hψ₂_deriv_cont.tendsto s₀).comp hs_tendsto
    exact ((tendsto_const_nhds.mul hv_tendsto).add (tendsto_const_nhds.mul hd)).sub
      ((hH.tendsto _).comp hd)
  have hrhs : Tendsto (fun n : ℕ ↦ Θ (s n)) atTop (𝓝 (Θ s₀)) :=
    (hΘ.tendsto s₀).comp hs_tendsto
  exact le_of_tendsto_of_tendsto hlhs hrhs hev_ineq

end BellmanAndStability

/-! ### Section 4: Non-Vacuity & Concrete Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `perronEnvelope_discountedBellman_bridge` with `u₀ = id`,
`T = 1`, `lam = 1`, `M = 1`: the discounted time-reversed Perron envelope evaluates explicitly
to `exp t * (x - (1 - t))` on `[0, 1] × ℝ`, satisfies `V 1 x = exp 1 * x`, and solves the
finite-horizon discounted Bellman equation `V - ∂_t V + |∂_x V| = 0` on `(0, 1) × ℝ`. -/
theorem perron_discountedBellman_witness :
    let V : ℝ → ℝ → ℝ := fun t x ↦
      Real.exp t * PaperLib.MetricViscosity.metricPerronSup id id 1 (x, 1 - t)
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, V t x = Real.exp t * (x - (1 - t))) ∧
    (∀ x : ℝ, V 1 x = Real.exp 1 * x) ∧
    TauCeti.PDE.IsFiniteHorizonBellmanSol 1 1 (fun p : ℝ ↦ -|p|) 0 V := by
  have h := perronEnvelope_discountedBellman_bridge (T := 1) zero_lt_one (lam := 1)
    (K := 1) (u₀ := id) LipschitzWith.id (M := 1) (by norm_num)
  simp only [one_mul] at h
  refine ⟨fun t ht x ↦ ?_, h.2.1, h.2.2⟩
  dsimp only
  rw [h.1 t ht x, PaperLib.MetricViscosity.eikonalInfHopfLax_id_eq_sub x (sub_nonneg.mpr ht.2)]

end Witnesses

end PDE.ViscosityInterop
