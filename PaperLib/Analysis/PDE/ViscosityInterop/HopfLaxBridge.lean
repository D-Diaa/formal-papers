/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MetricViscosity.HopfLax
public import PaperLib.Analysis.PDE.HopfLaxViscosity.Evolution

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Metric–Euclidean Hopf–Lax Semigroup and First-Order Semijet Bridges

Cross-stack interoperability bridges connecting metric-space Hopf–Lax semigroups
(`PaperLib.Analysis.PDE.MetricViscosity.HopfLax`), Euclidean evolutionary Hopf–Lax viscosity
semigroups (`PaperLib.Analysis.PDE.HopfLaxViscosity.Evolution`), and second-order semijets
(`PaperLib.Analysis.Viscosity.Semijet`).

## Main declarations

* **Radial Hamiltonians and Hopf–Lax coincidence**: `PDE.ViscosityInterop.radialLagrangian`,
  `PDE.ViscosityInterop.radialHamiltonian`,
  `PDE.ViscosityInterop.fenchelConjugate_radial_eq_halfLineLegendre`,
  `PDE.ViscosityInterop.hopfLaxEvo_radialLagrangian_eq_metricHopfLax`,
  `PDE.ViscosityInterop.hopfLax_radialLagrangian_eq_metricHopfLax`,
  `PDE.ViscosityInterop.euclideanHopfLax_eq_metricHopfLax`,
  `PDE.ViscosityInterop.euclideanHopfLax_powerHamiltonian_eq_metricHopfLax`.
* **Semigroup, Lipschitz, and `L^∞` nonexpansiveness transfer**:
  `PDE.ViscosityInterop.metricHopfLax_mono`, `PDE.ViscosityInterop.metricHopfLax_add_const`,
  `PDE.ViscosityInterop.metricHopfLax_lInfty_nonexpansive`,
  `PDE.ViscosityInterop.hopfLaxEvo_lInfty_nonexpansive`,
  `PDE.ViscosityInterop.hopfLax_semigroup_lipschitz_transfer`.
* **First-order semijets and `C^1` touching equivalence**:
  `PDE.ViscosityInterop.firstOrderSuperjet`, `PDE.ViscosityInterop.firstOrderSubjet`,
  `PDE.ViscosityInterop.mem_firstOrderSuperjet_of_mem_upperSemijet`,
  `PDE.ViscosityInterop.mem_firstOrderSubjet_of_mem_lowerSemijet`,
  `PDE.ViscosityInterop.exists_contDiff_one_strictTouchesFromAboveOn_of_mem_firstOrderSuperjet`,
  `PDE.ViscosityInterop.viscosityTestTouch_iff_semijet`,
  `PDE.ViscosityInterop.viscosityTestTouch_below_iff_subjet`,
  `PDE.ViscosityInterop.viscosityTestTouch_differentiableAt_iff_contDiff_one`.
* **Non-vacuity and sharpness witnesses**:
  `PDE.ViscosityInterop.exists_firstOrderSuperjet_and_not_subjet`,
  `PDE.ViscosityInterop.quadratic_hopfLax_bridge_witness`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace PDE.ViscosityInterop

/-! ### Section 1: Radial Hamiltonians, Fenchel Conjugates, and Hopf–Lax Coincidence -/

section RadialHopfLax

variable {E : Type*}

/-- Radial Lagrangian `w ↦ halfLineLegendre H ‖w‖` associated with a 1D radial Hamiltonian `H`. -/
def radialLagrangian [Norm E] (H : ℝ → ℝ) (w : E) : ℝ :=
  PaperLib.MetricViscosity.halfLineLegendre H ‖w‖

/-- Definitional unfolding of `radialLagrangian`. -/
theorem radialLagrangian_def [Norm E] (H : ℝ → ℝ) (w : E) :
    radialLagrangian H w = PaperLib.MetricViscosity.halfLineLegendre H ‖w‖ := by rfl

@[simp, grind =]
theorem radialLagrangian_apply [Norm E] (H : ℝ → ℝ) (w : E) :
    radialLagrangian H w = PaperLib.MetricViscosity.halfLineLegendre H ‖w‖ := by rfl

/-- Radial Hamiltonian `p ↦ H ‖p‖` on a normed space associated with `H : ℝ → ℝ`. -/
def radialHamiltonian [Norm E] (H : ℝ → ℝ) (p : E) : ℝ := H ‖p‖

/-- Definitional unfolding of `radialHamiltonian`. -/
theorem radialHamiltonian_def [Norm E] (H : ℝ → ℝ) (p : E) :
    radialHamiltonian H p = H ‖p‖ := by rfl

@[simp, grind =]
theorem radialHamiltonian_apply [Norm E] (H : ℝ → ℝ) (p : E) :
    radialHamiltonian H p = H ‖p‖ := by rfl

section NormedGroupRadial

variable [NormedAddCommGroup E]

/-- The radial Lagrangian vanishes at `0` for any coercive convex radial Hamiltonian `H`. -/
theorem radialLagrangian_zero {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    radialLagrangian H (0 : E) = 0 := by
  rw [radialLagrangian_apply, norm_zero]
  exact hH.halfLineLegendre_eq_zero_of_nonpos le_rfl

/-- The radial Lagrangian is globally nonnegative for any coercive convex radial Hamiltonian `H`. -/
theorem radialLagrangian_nonneg {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) (w : E) :
    0 ≤ radialLagrangian H w :=
  hH.halfLineLegendre_nonneg ‖w‖

/-- The range of `radialLagrangian H` is bounded below by `0`. -/
theorem bddBelow_range_radialLagrangian {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    BddBelow (range (radialLagrangian H : E → ℝ)) :=
  ⟨0, forall_mem_range.2 fun w ↦ radialLagrangian_nonneg hH w⟩

/-- Continuity of the radial Lagrangian `w ↦ halfLineLegendre H ‖w‖`. -/
theorem continuous_radialLagrangian {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    Continuous (radialLagrangian H : E → ℝ) :=
  hH.continuous_halfLineLegendre.comp continuous_norm

/-- The radial Hamiltonian vanishes at `0` for any coercive convex radial Hamiltonian `H`. -/
theorem radialHamiltonian_zero {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    radialHamiltonian H (0 : E) = 0 := by
  rw [radialHamiltonian_apply, norm_zero, hH.map_zero]

/-- Continuity of the radial Hamiltonian `p ↦ H ‖p‖`. -/
theorem continuous_radialHamiltonian {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    Continuous (radialHamiltonian H : E → ℝ) :=
  hH.continuousOn.comp_continuous continuous_norm fun p ↦ norm_nonneg p

/-- Superlinearity of `radialHamiltonian H` along the cocompact filter on a proper normed group. -/
theorem superlinear_radialHamiltonian [ProperSpace E] {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    Tendsto (fun p : E ↦ radialHamiltonian H p / ‖p‖) (cocompact E) atTop :=
  hH.tendsto_div_atTop.comp tendsto_norm_cocompact_atTop

end NormedGroupRadial

section NormedRadial

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global convexity of the radial Lagrangian `w ↦ halfLineLegendre H ‖w‖`. -/
theorem convexOn_radialLagrangian {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    ConvexOn ℝ univ (radialLagrangian H : E → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [radialLagrangian_apply, smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  exact (hH.monotone_halfLineLegendre htri).trans <|
    hH.convexOn_univ_halfLineLegendre.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Global convexity of the radial Hamiltonian `p ↦ H ‖p‖`. -/
theorem convexOn_radialHamiltonian {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) :
    ConvexOn ℝ univ (radialHamiltonian H : E → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [radialHamiltonian_apply, smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hnonneg : (0 : ℝ) ≤ a * ‖x‖ + b * ‖y‖ := by positivity
  exact (hH.monotoneOn (norm_nonneg _) hnonneg htri).trans <|
    hH.convexOn.2 (norm_nonneg x) (norm_nonneg y) ha hb hab

/-- Exact coincidence of the Euclidean evolutionary Hopf–Lax formula with radial Lagrangian
`w ↦ halfLineLegendre H ‖w‖` and the metric-space Hopf–Lax semigroup on any real normed space. -/
theorem hopfLaxEvo_radialLagrangian_eq_metricHopfLax (H : ℝ → ℝ) (u₀ : E → ℝ) (t : ℝ) (x : E) :
    TauCeti.PDE.hopfLaxEvo (radialLagrangian H) u₀ t x =
      PaperLib.MetricViscosity.metricHopfLax H u₀ x t := by
  rw [TauCeti.PDE.hopfLaxEvo_def, PaperLib.MetricViscosity.metricHopfLax_def]
  split_ifs with ht
  · rw [TauCeti.hopfLax_def, iInf]
    congr 1; ext r; constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      dsimp only
      rw [radialLagrangian_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        ← dist_eq_norm, inv_mul_eq_div]
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      dsimp only
      rw [radialLagrangian_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        ← dist_eq_norm, inv_mul_eq_div]
  · rfl

/-- Positive-time coincidence of `TauCeti.hopfLax` with radial Lagrangian and
`PaperLib.MetricViscosity.metricHopfLax`. -/
theorem hopfLax_radialLagrangian_eq_metricHopfLax (H : ℝ → ℝ) (u₀ : E → ℝ) {t : ℝ} (ht : 0 < t)
    (x : E) :
    TauCeti.hopfLax (radialLagrangian H) u₀ t x =
      PaperLib.MetricViscosity.metricHopfLax H u₀ x t := by
  rw [← TauCeti.PDE.hopfLaxEvo_of_pos ht, hopfLaxEvo_radialLagrangian_eq_metricHopfLax]

end NormedRadial

section InnerProductRadial

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Radial Fenchel–Legendre identity**: on any real inner product space, the Fenchel conjugate
of the radial Hamiltonian `p ↦ H ‖p‖` coincides pointwise with `w ↦ halfLineLegendre H ‖w‖`. -/
theorem fenchelConjugate_radial_eq_halfLineLegendre {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) (w : E) :
    (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w).toReal =
      PaperLib.MetricViscosity.halfLineLegendre H ‖w‖ := by
  have hle_ereal :
      TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w ≤
        (PaperLib.MetricViscosity.halfLineLegendre H ‖w‖ : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]
    refine iSup_le fun p ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : ⟪p, w⟫_ℝ ≤ ‖p‖ * ‖w‖ := real_inner_le_norm p w
    have hfy : ‖p‖ * ‖w‖ ≤ H ‖p‖ + PaperLib.MetricViscosity.halfLineLegendre H ‖w‖ :=
      hH.mul_le_add_halfLineLegendre (norm_nonneg p) ‖w‖
    linarith
  have hge_ereal :
      (PaperLib.MetricViscosity.halfLineLegendre H ‖w‖ : EReal) ≤
        TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w := by
    by_cases hw : w = 0
    · subst hw
      have h0 : PaperLib.MetricViscosity.halfLineLegendre H ‖(0 : E)‖ = 0 := by
        rw [norm_zero]; exact hH.halfLineLegendre_eq_zero_of_nonpos le_rfl
      rw [h0]
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) 0 0
      simpa [innerₗ_apply_apply, hH.map_zero] using hsub
    · obtain ⟨r, hr0, hr_eq⟩ := hH.exists_nonneg_halfLineLegendre_eq ‖w‖
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let p : E := (r / ‖w‖) • w
      have hp_norm : ‖p‖ = r := by
        dsimp only [p]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hw_pos.le),
          div_mul_cancel₀ _ hw_pos.ne']
      have hp_inner : ⟪p, w⟫_ℝ = r * ‖w‖ := by
        dsimp only [p]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hw_pos.ne']
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun q ↦ (H ‖q‖ : EReal)) p w
      rw [innerₗ_apply_apply, hp_inner, hp_norm, ← EReal.coe_sub, ← hr_eq] at hsub
      exact hsub
  have heq : TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w =
      (PaperLib.MetricViscosity.halfLineLegendre H ‖w‖ : EReal) := le_antisymm hle_ereal hge_ereal
  rw [heq, EReal.toReal_coe]

/-- **Metric–Euclidean Hopf–Lax coincidence**: on any real inner product space `E`, for any
coercive convex radial Hamiltonian `H`, the Euclidean Hopf–Lax evolution with Fenchel-conjugate
Lagrangian `L = (H ∘ ‖·‖)^*` coincides identically with
`PaperLib.MetricViscosity.metricHopfLax H`. -/
theorem euclideanHopfLax_eq_metricHopfLax {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) (u₀ : E → ℝ) (t : ℝ) (x : E) :
    TauCeti.PDE.hopfLaxEvo
      (fun w : E ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w).toReal)
      u₀ t x = PaperLib.MetricViscosity.metricHopfLax H u₀ x t := by
  have hL : (fun w : E ↦
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w).toReal) =
      radialLagrangian H := funext (fenchelConjugate_radial_eq_halfLineLegendre hH)
  rw [hL, hopfLaxEvo_radialLagrangian_eq_metricHopfLax]

/-- Power-Hamiltonian specialization (`H(p) = p^α / α`, `α > 1`) of the Metric–Euclidean Hopf–Lax
coincidence. -/
theorem euclideanHopfLax_powerHamiltonian_eq_metricHopfLax {α : ℝ} (hα : 1 < α)
    (u₀ : E → ℝ) (t : ℝ) (x : E) :
    TauCeti.PDE.hopfLaxEvo
      (fun w : E ↦ (α - 1) / α * ‖w‖ ^ (α / (α - 1))) u₀ t x =
      PaperLib.MetricViscosity.metricHopfLax
        (PaperLib.MetricViscosity.powerHamiltonian α) u₀ x t := by
  have hL : (fun w : E ↦ (α - 1) / α * ‖w‖ ^ (α / (α - 1))) =
      radialLagrangian (PaperLib.MetricViscosity.powerHamiltonian α) := by
    ext w
    rw [radialLagrangian_apply,
      PaperLib.MetricViscosity.halfLineLegendre_powerHamiltonian hα (norm_nonneg w)]
  rw [hL, hopfLaxEvo_radialLagrangian_eq_metricHopfLax]

end InnerProductRadial

end RadialHopfLax

/-! ### Section 2: Semigroup Dynamic Programming, Lipschitz, and `L^∞` Nonexpansiveness Transfer -/

section SemigroupTransfer

variable {X : Type*} [PseudoMetricSpace X]

/-- Order monotonicity of `PaperLib.MetricViscosity.metricHopfLax` in the initial datum. -/
theorem metricHopfLax_mono {H : ℝ → ℝ} {u₀ v₀ : X → ℝ} (huv : ∀ y : X, u₀ y ≤ v₀ y)
    (x : X) {t : ℝ} (ht : 0 ≤ t)
    (hbdd : 0 < t →
      BddBelow (range fun y : X ↦
        u₀ y + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x y / t))) :
    PaperLib.MetricViscosity.metricHopfLax H u₀ x t ≤
      PaperLib.MetricViscosity.metricHopfLax H v₀ x t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [huv x]
  · rw [PaperLib.MetricViscosity.metricHopfLax_of_pos H u₀ x ht_pos,
      PaperLib.MetricViscosity.metricHopfLax_of_pos H v₀ x ht_pos]
    refine le_csInf ⟨_, mem_range_self x⟩ ?_
    rintro _ ⟨y, rfl⟩
    exact (csInf_le (hbdd ht_pos) ⟨y, rfl⟩).trans (add_le_add (huv y) le_rfl)

/-- Vertical shift equivariance of `PaperLib.MetricViscosity.metricHopfLax`. -/
theorem metricHopfLax_add_const {H : ℝ → ℝ} {u₀ : X → ℝ} (c : ℝ) (x : X) (t : ℝ)
    (hbdd : 0 < t →
      BddBelow (range fun y : X ↦
        u₀ y + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x y / t))) :
    PaperLib.MetricViscosity.metricHopfLax H (fun y ↦ u₀ y + c) x t =
      PaperLib.MetricViscosity.metricHopfLax H u₀ x t + c := by
  rw [PaperLib.MetricViscosity.metricHopfLax_def, PaperLib.MetricViscosity.metricHopfLax_def]
  split_ifs with ht
  · have hbdd' : BddBelow (range fun y : X ↦
        (u₀ y + c) + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x y / t)) := by
      obtain ⟨m, hm⟩ := hbdd ht
      refine ⟨m + c, forall_mem_range.2 fun y ↦ ?_⟩
      have hy : m ≤
          u₀ y + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x y / t) := hm ⟨y, rfl⟩
      linarith
    refine le_antisymm ?_ ?_
    · rw [← sub_le_iff_le_add]
      refine le_csInf ⟨_, mem_range_self x⟩ ?_
      rintro _ ⟨y, rfl⟩
      have h1 : sInf (range fun z : X ↦
          (u₀ z + c) + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x z / t)) ≤
          (u₀ y + c) + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x y / t) :=
        csInf_le hbdd' ⟨y, rfl⟩
      linarith
    · refine le_csInf ⟨_, mem_range_self x⟩ ?_
      rintro _ ⟨y, rfl⟩
      have h1 : sInf (range fun z : X ↦
          u₀ z + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x z / t)) ≤
          u₀ y + t * PaperLib.MetricViscosity.halfLineLegendre H (dist x y / t) :=
        csInf_le (hbdd ht) ⟨y, rfl⟩
      linarith
  · rfl

/-- **`L^∞` nonexpansiveness of the metric Hopf–Lax semigroup**: for coercive convex `H` and
Lipschitz initial data `u₀, v₀`, the pointwise supremum distance is contracted at every `t ≥ 0`. -/
theorem metricHopfLax_lInfty_nonexpansive {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H) {K₁ K₂ : ℝ≥0} {u₀ v₀ : X → ℝ}
    (hu₀ : LipschitzWith K₁ u₀) (hv₀ : LipschitzWith K₂ v₀) {C : ℝ}
    (huv : ∀ y : X, |u₀ y - v₀ y| ≤ C) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    |PaperLib.MetricViscosity.metricHopfLax H u₀ x t -
      PaperLib.MetricViscosity.metricHopfLax H v₀ x t| ≤ C := by
  have hle : ∀ {Kₐ K_b : ℝ≥0} {a b : X → ℝ}, LipschitzWith Kₐ a → LipschitzWith K_b b →
      (∀ y : X, a y ≤ b y + C) →
      PaperLib.MetricViscosity.metricHopfLax H a x t ≤
        PaperLib.MetricViscosity.metricHopfLax H b x t + C := by
    intro Kₐ K_b a b ha hb hab
    have h1 := metricHopfLax_mono hab x ht (fun ht_pos ↦
      hH.bddBelow_range_hopfLax_of_lipschitzWith ha x ht_pos)
    have h2 := metricHopfLax_add_const (H := H) (u₀ := b) C x t (fun ht_pos ↦
      hH.bddBelow_range_hopfLax_of_lipschitzWith hb x ht_pos)
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := hle hv₀ hu₀ (fun y ↦ by linarith [(abs_le.mp (huv y)).1])
    linarith
  · have h2 := hle hu₀ hv₀ (fun y ↦ by linarith [(abs_le.mp (huv y)).2])
    linarith

/-- **`L^∞` nonexpansiveness of the Euclidean Hopf–Lax semigroup** for radial coercive convex
Hamiltonians. -/
theorem hopfLaxEvo_lInfty_nonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : ℝ → ℝ} (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H)
    {K₁ K₂ : ℝ≥0} {u₀ v₀ : E → ℝ}
    (hu₀ : LipschitzWith K₁ u₀) (hv₀ : LipschitzWith K₂ v₀) {C : ℝ}
    (huv : ∀ y : E, |u₀ y - v₀ y| ≤ C) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    |TauCeti.PDE.hopfLaxEvo
        (fun w : E ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w).toReal)
        u₀ t x -
      TauCeti.PDE.hopfLaxEvo
        (fun w : E ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w).toReal)
        v₀ t x| ≤ C := by
  rw [euclideanHopfLax_eq_metricHopfLax hH, euclideanHopfLax_eq_metricHopfLax hH]
  exact metricHopfLax_lInfty_nonexpansive hH hu₀ hv₀ huv x ht

/-- **Semigroup, Lipschitz, continuity, and `L^∞`-contraction transfer** between Euclidean
`hopfLaxEvo` (with Legendre–Fenchel Lagrangian `L = (H ∘ ‖·‖)^*`) and
`PaperLib.MetricViscosity.metricHopfLax` on any real inner product space `E`. -/
theorem hopfLax_semigroup_lipschitz_transfer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : ℝ → ℝ}
    (hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H)
    {K : ℝ≥0} {u₀ : E → ℝ} (hu₀ : LipschitzWith K u₀) :
    let L : E → ℝ := fun w ↦
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H ‖p‖ : EReal)) w).toReal
    (∀ s ≥ 0, ∀ t ≥ 0, ∀ x : E,
      TauCeti.PDE.hopfLaxEvo L u₀ (s + t) x =
        TauCeti.PDE.hopfLaxEvo L (TauCeti.PDE.hopfLaxEvo L u₀ s) t x) ∧
    (∀ t ≥ 0, LipschitzWith K (TauCeti.PDE.hopfLaxEvo L u₀ t)) ∧
    (∀ x : E, ∀ t ≥ 0, ∀ s ≥ 0,
      |TauCeti.PDE.hopfLaxEvo L u₀ t x - TauCeti.PDE.hopfLaxEvo L u₀ s x| ≤ H K * |t - s|) ∧
    ContinuousOn (Function.uncurry (TauCeti.PDE.hopfLaxEvo L u₀)) (Ici (0 : ℝ) ×ˢ univ) ∧
    (∀ {K' : ℝ≥0} {v₀ : E → ℝ}, LipschitzWith K' v₀ → ∀ {C : ℝ},
      (∀ y : E, |u₀ y - v₀ y| ≤ C) → ∀ t ≥ 0, ∀ x : E,
        |TauCeti.PDE.hopfLaxEvo L u₀ t x - TauCeti.PDE.hopfLaxEvo L v₀ t x| ≤ C) := by
  intro L
  have hcoinc : ∀ v₀ : E → ℝ, ∀ t : ℝ, ∀ x : E,
      TauCeti.PDE.hopfLaxEvo L v₀ t x = PaperLib.MetricViscosity.metricHopfLax H v₀ x t :=
    fun v₀ t x ↦ euclideanHopfLax_eq_metricHopfLax hH v₀ t x
  have hgrow : ∀ y : E, -|u₀ 0| - (K : ℝ) * dist y 0 ≤ u₀ y := fun y ↦ by
    have hlip := hu₀.dist_le_mul y 0
    rw [Real.dist_eq] at hlip
    linarith [(abs_le.mp hlip).1, (abs_le.mp (le_rfl : |u₀ 0| ≤ |u₀ 0|)).1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht x
    rw [hcoinc u₀ (s + t) x, hcoinc (TauCeti.PDE.hopfLaxEvo L u₀ s) t x]
    have hinner : TauCeti.PDE.hopfLaxEvo L u₀ s =
        fun z ↦ PaperLib.MetricViscosity.metricHopfLax H u₀ z s :=
      funext fun z ↦ hcoinc u₀ s z
    rw [hinner]
    exact hH.metricHopfLax_add hgrow x hs ht
  · intro t _
    have hfun : TauCeti.PDE.hopfLaxEvo L u₀ t =
        fun x ↦ PaperLib.MetricViscosity.metricHopfLax H u₀ x t :=
      funext fun x ↦ hcoinc u₀ t x
    rw [hfun]
    exact hH.lipschitzWith_metricHopfLax hu₀ t
  · intro x t ht s hs
    rw [hcoinc u₀ t x, hcoinc u₀ s x]
    exact hH.abs_metricHopfLax_sub_time_le hu₀ x ht hs
  · have hswap : ContinuousOn (fun p : ℝ × E ↦ (p.2, p.1)) (Ici (0 : ℝ) ×ˢ univ) :=
      (continuous_snd.prodMk continuous_fst).continuousOn
    have hmap : MapsTo (fun p : ℝ × E ↦ (p.2, p.1)) (Ici (0 : ℝ) ×ˢ univ) (univ ×ˢ Ici (0 : ℝ)) :=
      fun p hp ↦ ⟨mem_univ _, hp.1⟩
    have hcomp := (hH.continuousOn_metricHopfLax hu₀).comp hswap hmap
    refine hcomp.congr fun p _ ↦ ?_
    exact hcoinc u₀ p.1 p.2
  · intro K' v₀ hv₀ C huv t ht x
    exact hopfLaxEvo_lInfty_nonexpansive hH hu₀ hv₀ huv x ht

end SemigroupTransfer

/-! ### Section 3: First-Order Semijets and Exact `C^1` Touching Equivalence -/

section FirstOrderSemijets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order superjet (upper semidifferential) $D^+_\Omega u(x)$ of `u` at `x` relative to `Ω`.
-/
def firstOrderSuperjet (Ω : Set E) (u : E → ℝ) (x : E) : Set E :=
  {p | x ∈ Ω ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u y ≤ u x + ⟪p, y - x⟫_ℝ + ε * ‖y - x‖}

/-- First-order subjet (lower semidifferential) $D^-_\Omega u(x)$ of `u` at `x` relative to `Ω`. -/
def firstOrderSubjet (Ω : Set E) (u : E → ℝ) (x : E) : Set E :=
  {p | x ∈ Ω ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u x + ⟪p, y - x⟫_ℝ - ε * ‖y - x‖ ≤ u y}

/-- Definitional unfolding of `firstOrderSuperjet`. -/
theorem firstOrderSuperjet_def (Ω : Set E) (u : E → ℝ) (x : E) :
    firstOrderSuperjet Ω u x =
      {p | x ∈ Ω ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u y ≤ u x + ⟪p, y - x⟫_ℝ + ε * ‖y - x‖} := by rfl

/-- Definitional unfolding of `firstOrderSubjet`. -/
theorem firstOrderSubjet_def (Ω : Set E) (u : E → ℝ) (x : E) :
    firstOrderSubjet Ω u x =
      {p | x ∈ Ω ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u x + ⟪p, y - x⟫_ℝ - ε * ‖y - x‖ ≤ u y} := by rfl

@[simp, grind =]
theorem mem_firstOrderSuperjet_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ firstOrderSuperjet Ω u x ↔
      x ∈ Ω ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u y ≤ u x + ⟪p, y - x⟫_ℝ + ε * ‖y - x‖ := by rfl

@[simp, grind =]
theorem mem_firstOrderSubjet_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ firstOrderSubjet Ω u x ↔
      x ∈ Ω ∧ ∀ ε > 0, ∀ᶠ y in 𝓝[Ω] x, u x + ⟪p, y - x⟫_ℝ - ε * ‖y - x‖ ≤ u y := by rfl

/-- Negation duality between first-order subjets and superjets. -/
theorem mem_firstOrderSubjet_iff_neg_mem_firstOrderSuperjet {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ firstOrderSubjet Ω u x ↔ -p ∈ firstOrderSuperjet Ω (-u) x := by
  simp only [mem_firstOrderSubjet_iff, mem_firstOrderSuperjet_iff, Pi.neg_apply, inner_neg_left]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h ε hε).mono fun y hy ↦ by linarith⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h ε hε).mono fun y hy ↦ by linarith⟩⟩

/-- Negation duality from superjets to subjets. -/
theorem mem_firstOrderSuperjet_iff_neg_mem_firstOrderSubjet {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ firstOrderSuperjet Ω u x ↔ -p ∈ firstOrderSubjet Ω (-u) x := by
  rw [mem_firstOrderSubjet_iff_neg_mem_firstOrderSuperjet, neg_neg, neg_neg]

theorem mem_firstOrderSuperjet_add_const_iff {Ω : Set E} {u : E → ℝ} {x p : E} (c : ℝ) :
    p ∈ firstOrderSuperjet Ω (fun y ↦ u y + c) x ↔ p ∈ firstOrderSuperjet Ω u x := by
  simp only [mem_firstOrderSuperjet_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h ε hε).mono fun y hy ↦ by linarith⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h ε hε).mono fun y hy ↦ by linarith⟩⟩

theorem mem_firstOrderSubjet_add_const_iff {Ω : Set E} {u : E → ℝ} {x p : E} (c : ℝ) :
    p ∈ firstOrderSubjet Ω (fun y ↦ u y + c) x ↔ p ∈ firstOrderSubjet Ω u x := by
  simp only [mem_firstOrderSubjet_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h ε hε).mono fun y hy ↦ by linarith⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h ε hε).mono fun y hy ↦ by linarith⟩⟩

theorem mem_firstOrderSuperjet_smul_iff {Ω : Set E} {u : E → ℝ} {x p : E} {c : ℝ} (hc : 0 < c) :
    c • p ∈ firstOrderSuperjet Ω (fun y ↦ c * u y) x ↔ p ∈ firstOrderSuperjet Ω u x := by
  simp only [mem_firstOrderSuperjet_iff, real_inner_smul_left]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h (c * ε) (mul_pos hc hε)).mono fun y hy ↦ ?_⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun ε hε ↦ (h (ε / c) (div_pos hε hc)).mono fun y hy ↦ ?_⟩⟩
  · nlinarith
  · have hmul := mul_le_mul_of_nonneg_left hy hc.le
    have hcancel : c * (ε / c * ‖y - x‖) = ε * ‖y - x‖ := by field_simp [hc.ne']
    linarith

theorem mem_firstOrderSubjet_smul_iff {Ω : Set E} {u : E → ℝ} {x p : E} {c : ℝ} (hc : 0 < c) :
    c • p ∈ firstOrderSubjet Ω (fun y ↦ c * u y) x ↔ p ∈ firstOrderSubjet Ω u x := by
  rw [mem_firstOrderSubjet_iff_neg_mem_firstOrderSuperjet,
    mem_firstOrderSubjet_iff_neg_mem_firstOrderSuperjet, ← smul_neg]
  have hfun : (-(fun y ↦ c * u y)) = fun y ↦ c * (-u) y := by ext y; simp
  rw [hfun]
  exact mem_firstOrderSuperjet_smul_iff (u := -u) hc

/-- Domain anti-monotonicity of `firstOrderSuperjet`. -/
theorem firstOrderSuperjet_mono {Ω₁ Ω₂ : Set E} {u : E → ℝ} {x : E} (hΩ : Ω₁ ⊆ Ω₂) (hx : x ∈ Ω₁) :
    firstOrderSuperjet Ω₂ u x ⊆ firstOrderSuperjet Ω₁ u x := fun _ ⟨_, h⟩ ↦
  ⟨hx, fun ε hε ↦ (h ε hε).filter_mono (nhdsWithin_mono x hΩ)⟩

/-- Domain anti-monotonicity of `firstOrderSubjet`. -/
theorem firstOrderSubjet_mono {Ω₁ Ω₂ : Set E} {u : E → ℝ} {x : E} (hΩ : Ω₁ ⊆ Ω₂) (hx : x ∈ Ω₁) :
    firstOrderSubjet Ω₂ u x ⊆ firstOrderSubjet Ω₁ u x := fun _ ⟨_, h⟩ ↦
  ⟨hx, fun ε hε ↦ (h ε hε).filter_mono (nhdsWithin_mono x hΩ)⟩

/-- Every second-order upper semijet projects onto a first-order superjet. -/
theorem mem_firstOrderSuperjet_of_mem_upperSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hq : (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x) :
    p ∈ firstOrderSuperjet Ω u x := by
  rw [TauCeti.PDE.mem_upperSemijet_iff] at hq
  rcases hq with ⟨hx, _, hbound⟩
  refine ⟨hx, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (‖X‖ + 2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hbound 1 one_pos,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)] with y hy hball
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hquad : ⟪X (y - x), y - x⟫_ℝ ≤ ‖X‖ * ‖y - x‖ ^ 2 := by
    calc ⟪X (y - x), y - x⟫_ℝ ≤ ‖X (y - x)‖ * ‖y - x‖ := real_inner_le_norm _ _
      _ ≤ (‖X‖ * ‖y - x‖) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (X.le_opNorm _) (norm_nonneg _)
      _ = ‖X‖ * ‖y - x‖ ^ 2 := by ring
  have hsmall : (1 / 2 * ‖X‖ + 1) * ‖y - x‖ ≤ ε := by
    have h1 : (1 / 2 * ‖X‖ + 1) * ‖y - x‖ ≤ (‖X‖ + 2) * δ := by
      have hn : 0 ≤ ‖X‖ := norm_nonneg X
      nlinarith [norm_nonneg (y - x)]
    have h2 : (‖X‖ + 2) * δ = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  have hterm : (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ + 1 * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
    have hsq : (1 / 2 : ℝ) * (‖X‖ * ‖y - x‖ ^ 2) + 1 * ‖y - x‖ ^ 2 =
        ((1 / 2 * ‖X‖ + 1) * ‖y - x‖) * ‖y - x‖ := by ring
    nlinarith [norm_nonneg (y - x)]
  linarith

/-- Every second-order lower semijet projects onto a first-order subjet. -/
theorem mem_firstOrderSubjet_of_mem_lowerSemijet {Ω : Set E} {u : E → ℝ} {x p : E}
    {X : E →L[ℝ] E} (hq : (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x) :
    p ∈ firstOrderSubjet Ω u x := by
  rw [mem_firstOrderSubjet_iff_neg_mem_firstOrderSuperjet]
  exact mem_firstOrderSuperjet_of_mem_upperSemijet
    (TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hq)

section CompleteTouching

variable [CompleteSpace E]

/-- **Forward bridge (first-order superjet)**: if a test function `φ` differentiable at `x`
touches `u` from above on `Ω`, then `∇ φ x ∈ firstOrderSuperjet Ω u x`. -/
theorem mem_firstOrderSuperjet_of_touchesFromAboveOn {Ω : Set E} {u φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (ht : TauCeti.PDE.TouchesFromAboveOn Ω u φ x) :
    ∇ φ x ∈ firstOrderSuperjet Ω u x := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at ht
  refine ⟨ht.1, fun ε hε ↦ ?_⟩
  have hgrad : HasGradientAt φ (∇ φ x) x := hφ.hasGradientAt
  have hlittle := (hasGradientAt_iff_isLittleO.mp hgrad).bound hε
  filter_upwards [ht.2.2, hlittle.filter_mono nhdsWithin_le_nhds] with y hy hbound
  rw [Real.norm_eq_abs] at hbound
  linarith [(abs_le.mp hbound).2, ht.2.1]

private lemma gradient_neg_eq {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x) :
    ∇ (-φ) x = -∇ φ x := by
  have h : HasGradientAt (-φ) (-∇ φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact hφ.hasGradientAt.hasFDerivAt.neg
  exact h.gradient

/-- **Forward bridge (first-order subjet)**: if a test function `φ` differentiable at `x`
touches `u` from below on `Ω`, then `∇ φ x ∈ firstOrderSubjet Ω u x`. -/
theorem mem_firstOrderSubjet_of_touchesFromBelowOn {Ω : Set E} {u φ : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (ht : TauCeti.PDE.TouchesFromBelowOn Ω u φ x) :
    ∇ φ x ∈ firstOrderSubjet Ω u x := by
  rw [mem_firstOrderSubjet_iff_neg_mem_firstOrderSuperjet, ← gradient_neg_eq hφ]
  exact mem_firstOrderSuperjet_of_touchesFromAboveOn hφ.neg
    (TauCeti.PDE.touchesFromBelowOn_iff_neg.mp ht)

/-! #### Explicit `C^1` radial majorant construction for first-order semijets -/

omit [CompleteSpace E] in
private lemma exists_antitone_radii_of_mem_firstOrderSuperjet {Ω : Set E} {u : E → ℝ} {x p : E}
    (hp : p ∈ firstOrderSuperjet Ω u x) :
    ∃ ρ : ℕ → ℝ, (∀ n, 0 < ρ n) ∧ (∀ n, ρ (n + 1) ≤ ρ n / 2) ∧
      (∀ n, ∀ y ∈ Ω, ‖y - x‖ ≤ ρ n →
        u y ≤ u x + ⟪p, y - x⟫_ℝ + ((1 / 2 : ℝ) ^ n) * ‖y - x‖) := by
  have hrad : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Ω, ‖y - x‖ < r →
      u y ≤ u x + ⟪p, y - x⟫_ℝ + ((1 / 2 : ℝ) ^ n) * ‖y - x‖ := fun n ↦ by
    have h : {y : E | u y ≤ u x + ⟪p, y - x⟫_ℝ + ((1 / 2 : ℝ) ^ n) * ‖y - x‖} ∈ 𝓝[Ω] x :=
      hp.2 ((1 / 2 : ℝ) ^ n) (by positivity)
    rw [Metric.mem_nhdsWithin_iff] at h
    rcases h with ⟨r, hr, hball⟩
    exact ⟨r, hr, fun y hy hlt ↦ hball ⟨by rwa [Metric.mem_ball, dist_eq_norm], hy⟩⟩
  choose r hr_pos hr_bound using hrad
  let ρ : ℕ → ℝ := Nat.rec (min 1 (r 0 / 2)) (fun n prev ↦ min (prev / 2) (r (n + 1) / 2))
  have hρ_pos : ∀ n, 0 < ρ n := by
    intro n; induction n with
    | zero => exact lt_min zero_lt_one (half_pos (hr_pos 0))
    | succ n ih => exact lt_min (half_pos ih) (half_pos (hr_pos (n + 1)))
  have hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2 := fun n ↦ min_le_left _ _
  have hρ_lt : ∀ n, ρ n < r n := by
    intro n; cases n with
    | zero => exact (min_le_right 1 (r 0 / 2)).trans_lt (half_lt_self (hr_pos 0))
    | succ n => exact (min_le_right _ (r (n + 1) / 2)).trans_lt (half_lt_self (hr_pos (n + 1)))
  exact ⟨ρ, hρ_pos, hρ_half, fun n y hy hle ↦ hr_bound n y hy (hle.trans_lt (hρ_lt n))⟩

private def dyadicRamp (ρ : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  min 1 (max 0 ((s - ρ (n + 2)) / (ρ (n + 1) - ρ (n + 2))))

private lemma dyadicRamp_nonneg (ρ : ℕ → ℝ) (n : ℕ) (s : ℝ) : 0 ≤ dyadicRamp ρ n s :=
  le_min zero_le_one (le_max_left 0 _)

private lemma dyadicRamp_le_one (ρ : ℕ → ℝ) (n : ℕ) (s : ℝ) : dyadicRamp ρ n s ≤ 1 :=
  min_le_left 1 _

private lemma dyadicRamp_zero_of_le {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) (n : ℕ) {s : ℝ} (hs : s ≤ ρ (n + 2)) :
    dyadicRamp ρ n s = 0 := by
  have hden : 0 < ρ (n + 1) - ρ (n + 2) := by linarith [hρ_pos (n + 1), hρ_half (n + 1)]
  have hdiv : (s - ρ (n + 2)) / (ρ (n + 1) - ρ (n + 2)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hden.le
  simp [dyadicRamp, max_eq_left hdiv]

private lemma dyadicRamp_one_of_ge {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) (n : ℕ) {s : ℝ} (hs : ρ (n + 1) ≤ s) :
    dyadicRamp ρ n s = 1 := by
  have hden : 0 < ρ (n + 1) - ρ (n + 2) := by linarith [hρ_pos (n + 1), hρ_half (n + 1)]
  have hdiv : 1 ≤ (s - ρ (n + 2)) / (ρ (n + 1) - ρ (n + 2)) :=
    (one_le_div hden).mpr (by linarith)
  simp [dyadicRamp, max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv]

private lemma dyadicRamp_mono {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) (n : ℕ) : Monotone (dyadicRamp ρ n) := by
  intro a b hab
  have hden : 0 < ρ (n + 1) - ρ (n + 2) := by linarith [hρ_pos (n + 1), hρ_half (n + 1)]
  exact min_le_min_left 1 (max_le_max_left 0
    (div_le_div_of_nonneg_right (sub_le_sub_right hab _) hden.le))

private lemma continuous_dyadicRamp (ρ : ℕ → ℝ) (n : ℕ) : Continuous (dyadicRamp ρ n) :=
  continuous_const.min (continuous_const.max
    ((continuous_id.sub continuous_const).div_const _))

private def radialModulus (ρ : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, ((1 / 2 : ℝ) ^ n) * dyadicRamp ρ n s

private lemma summable_radialModulus (ρ : ℕ → ℝ) (s : ℝ) :
    Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) * dyadicRamp ρ n s) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (dyadicRamp_nonneg ρ n s))
    (fun n ↦ mul_le_of_le_one_right (by positivity) (dyadicRamp_le_one ρ n s))
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma continuous_radialModulus (ρ : ℕ → ℝ) : Continuous (radialModulus ρ) := by
  refine continuous_tsum (fun n ↦ continuous_const.mul (continuous_dyadicRamp ρ n))
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    (fun n s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (dyadicRamp_nonneg ρ n s))]
  exact mul_le_of_le_one_right (by positivity) (dyadicRamp_le_one ρ n s)

private lemma radialModulus_zero {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) : radialModulus ρ 0 = 0 := by
  simp only [radialModulus]
  convert tsum_zero with n
  rw [dyadicRamp_zero_of_le hρ_pos hρ_half n (hρ_pos (n + 2)).le, mul_zero]

private lemma radialModulus_nonneg (ρ : ℕ → ℝ) (s : ℝ) : 0 ≤ radialModulus ρ s :=
  tsum_nonneg fun n ↦ mul_nonneg (by positivity) (dyadicRamp_nonneg ρ n s)

private lemma radialModulus_mono {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) : Monotone (radialModulus ρ) := fun a b hab ↦
  (summable_radialModulus ρ a).tsum_le_tsum
    (fun n ↦ mul_le_mul_of_nonneg_left (dyadicRamp_mono hρ_pos hρ_half n hab) (by positivity))
    (summable_radialModulus ρ b)

private lemma pow_half_le_radialModulus {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) (n : ℕ) {s : ℝ} (hs : ρ (n + 1) ≤ s) :
    (1 / 2 : ℝ) ^ n ≤ radialModulus ρ s := by
  calc (1 / 2 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) * dyadicRamp ρ n s := by
        rw [dyadicRamp_one_of_ge hρ_pos hρ_half n hs, mul_one]
    _ ≤ radialModulus ρ s :=
        (summable_radialModulus ρ s).le_tsum n fun k _ ↦
          mul_nonneg (by positivity) (dyadicRamp_nonneg ρ k s)

private def radialMajorant (ρ : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, 2 * radialModulus ρ (2 * t)

private lemma hasDerivAt_radialMajorant (ρ : ℕ → ℝ) (r : ℝ) :
    HasDerivAt (radialMajorant ρ) (2 * radialModulus ρ (2 * r)) r :=
  intervalIntegral.integral_hasDerivAt_right
    (((continuous_const.mul ((continuous_radialModulus ρ).comp
      (continuous_const.mul continuous_id)))).intervalIntegrable 0 r)
    (((continuous_const.mul ((continuous_radialModulus ρ).comp
      (continuous_const.mul continuous_id)))).stronglyMeasurableAtFilter _ _)
    (((continuous_const.mul ((continuous_radialModulus ρ).comp
      (continuous_const.mul continuous_id)))).continuousAt)

private lemma radialMajorant_zero (ρ : ℕ → ℝ) : radialMajorant ρ 0 = 0 := by
  simp [radialMajorant]

private lemma mul_radialModulus_le_radialMajorant {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) {r : ℝ} (hr : 0 ≤ r) :
    r * radialModulus ρ r ≤ radialMajorant ρ r := by
  have hcont : Continuous (fun t : ℝ ↦ 2 * radialModulus ρ (2 * t)) :=
    continuous_const.mul ((continuous_radialModulus ρ).comp (continuous_const.mul continuous_id))
  have hsplit : radialMajorant ρ r =
      (∫ t in (0 : ℝ)..(r / 2), 2 * radialModulus ρ (2 * t)) +
        (∫ t in (r / 2)..r, 2 * radialModulus ρ (2 * t)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (r / 2)) (hcont.intervalIntegrable (r / 2) r)).symm
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(r / 2), 2 * radialModulus ρ (2 * t) :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
      mul_nonneg zero_le_two (radialModulus_nonneg ρ _)
  have h2 : r * radialModulus ρ r ≤ ∫ t in (r / 2)..r, 2 * radialModulus ρ (2 * t) := by
    have hconst : ∫ _t in (r / 2)..r, 2 * radialModulus ρ r = r * radialModulus ρ r := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun t ht ↦
        mul_le_mul_of_nonneg_left (radialModulus_mono hρ_pos hρ_half (by linarith [ht.1]))
          zero_le_two
  linarith

omit [CompleteSpace E] in
private lemma contDiff_one_radialMajorant_norm {ρ : ℕ → ℝ} (hρ_pos : ∀ n, 0 < ρ n)
    (hρ_half : ∀ n, ρ (n + 1) ≤ ρ n / 2) :
    ContDiff ℝ 1 (fun z : E ↦ radialMajorant ρ ‖z‖) ∧
      HasFDerivAt (fun z : E ↦ radialMajorant ρ ‖z‖) (0 : E →L[ℝ] ℝ) 0 := by
  classical
  let g : ℝ → ℝ := radialMajorant ρ
  let g' : ℝ → ℝ := fun r ↦ 2 * radialModulus ρ (2 * r)
  let F : E → E →L[ℝ] ℝ := fun z ↦
    if z = 0 then 0 else (g' ‖z‖ / ‖z‖) • innerSL ℝ z
  have hg'_cont : Continuous g' :=
    continuous_const.mul ((continuous_radialModulus ρ).comp (continuous_const.mul continuous_id))
  have hg'_zero : g' 0 = 0 := by
    simp [g', radialModulus_zero hρ_pos hρ_half]
  have hderiv_zero : HasFDerivAt (fun z : E ↦ g ‖z‖) (0 : E →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hg0 : HasDerivAt g 0 0 := by
      simpa [g, mul_zero, radialModulus_zero hρ_pos hρ_half] using hasDerivAt_radialMajorant ρ 0
    have hlo : (fun r : ℝ ↦ g r) =o[𝓝 (0 : ℝ)] (fun r : ℝ ↦ r) := by
      simpa [g, radialMajorant_zero] using hasDerivAt_iff_isLittleO.mp hg0
    have htend : Tendsto (fun z : E ↦ ‖z‖) (𝓝 (0 : E)) (𝓝 (0 : ℝ)) := by
      simpa using continuous_norm.tendsto (0 : E)
    have hcomp : (fun z : E ↦ g ‖z‖) =o[𝓝 (0 : E)] (fun z : E ↦ ‖z‖) :=
      hlo.comp_tendsto htend
    simpa [g, radialMajorant_zero] using Asymptotics.isLittleO_norm_right.mp hcomp
  have hderiv : ∀ z : E, HasFDerivAt (fun w : E ↦ g ‖w‖) (F z) z := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simpa [F] using hderiv_zero
    · have hnorm_fderiv : HasFDerivAt (fun w : E ↦ ‖w‖) ((‖z‖⁻¹) • innerSL ℝ z) z := by
        have hsq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
          have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
          have h' : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) _ z :=
            h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp)
          refine h'.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
            smul_apply, innerSL_apply_apply, smul_eq_mul, id_eq]
          rw [real_inner_comm z v]; ring
        have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
        have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt z hsq
        have hsqrt' : HasFDerivAt (fun w : E ↦ ‖w‖) _ z :=
          hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            simp [Real.sqrt_sq (norm_nonneg w)])
        refine hsqrt'.congr_fderiv ?_
        ext v
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq (norm_nonneg z)]
        field_simp [(norm_pos_iff.mpr hz).ne']
      have hcomp := (hasDerivAt_radialMajorant ρ ‖z‖).comp_hasFDerivAt z hnorm_fderiv
      refine hcomp.congr_fderiv ?_
      ext v
      simp only [F, hz, ↓reduceIte, g', smul_apply, innerSL_apply_apply, smul_eq_mul,
        div_eq_mul_inv]
      ring
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z = 0
    · subst hz
      rw [Metric.continuousAt_iff]; intro ε hε
      have hg'_at0 : ContinuousAt g' 0 := hg'_cont.continuousAt
      rw [Metric.continuousAt_iff] at hg'_at0
      obtain ⟨δ, hδ, hδ_bound⟩ := hg'_at0 ε hε
      refine ⟨δ, hδ, fun w hw ↦ ?_⟩
      rw [dist_zero_right] at hw
      have hF0 : F 0 = 0 := by simp [F]
      rw [hF0, dist_zero_right]
      by_cases hw0 : w = 0
      · simp [F, hw0, hε]
      · simp only [F, hw0, ↓reduceIte]
        have hnorm_in : ‖innerSL ℝ w‖ = ‖w‖ := by
          simp
        rw [norm_smul, hnorm_in, Real.norm_eq_abs, abs_div,
          abs_of_pos (norm_pos_iff.mpr hw0), div_mul_cancel₀ _ (norm_pos_iff.mpr hw0).ne']
        have hdist : dist ‖w‖ 0 < δ := by
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg w)] using hw
        simpa [Real.dist_eq, hg'_zero] using hδ_bound hdist
    · have hopen : {w : E | w ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
      have hcont_ne : ContinuousAt (fun w : E ↦ (g' ‖w‖ / ‖w‖) • innerSL ℝ w) z :=
        ((hg'_cont.comp continuous_norm).continuousAt.div continuous_norm.continuousAt
          (norm_pos_iff.mpr hz).ne').smul (innerSL ℝ).continuous.continuousAt
      exact hcont_ne.congr (Filter.Eventually.mono hopen fun w hw ↦ by
        simp only [F, hw, ↓reduceIte])
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun z ↦ (hderiv z).differentiableAt, ?_⟩, hderiv_zero⟩
  have hfderiv_eq : fderiv ℝ (fun z : E ↦ g ‖z‖) = F := funext fun z ↦ (hderiv z).fderiv
  rw [hfderiv_eq]
  exact hF_cont

/-- **Converse realization (first-order superjet)**: every `p ∈ firstOrderSuperjet Ω u x` is the
gradient at `x` of a globally `C^1` function `φ : E → ℝ` strictly touching `u` from above at `x`
on `Ω`. -/
theorem exists_contDiff_one_strictTouchesFromAboveOn_of_mem_firstOrderSuperjet
    {Ω : Set E} {u : E → ℝ} {x p : E} (hp : p ∈ firstOrderSuperjet Ω u x) :
    ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x ∧ ∇ φ x = p := by
  obtain ⟨ρ, hρ_pos, hρ_half, hρ_bound⟩ := exists_antitone_radii_of_mem_firstOrderSuperjet hp
  obtain ⟨hg_cd, hg_fderiv⟩ := contDiff_one_radialMajorant_norm (E := E) hρ_pos hρ_half
  let φ : E → ℝ := fun y ↦ u x + ⟪p, y - x⟫_ℝ + radialMajorant ρ ‖y - x‖ + ‖y - x‖ ^ 2
  have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
    have hpow : ∀ n : ℕ, ρ n ≤ ρ 0 * (1 / 2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hρ_half n
        calc ρ (n + 1) ≤ ρ n / 2 := h1
          _ ≤ (ρ 0 * (1 / 2 : ℝ) ^ n) / 2 := by linarith
          _ = ρ 0 * (1 / 2 : ℝ) ^ (n + 1) := by ring
    refine squeeze_zero (fun n ↦ (hρ_pos n).le) hpow ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (ρ 0)
  have hsub_cd : ContDiff ℝ 1 (fun y : E ↦ y - x) := contDiff_id.sub contDiff_const
  have hφ_cd : ContDiff ℝ 1 φ := by
    have h1 : ContDiff ℝ 1 (fun y : E ↦ u x + ⟪p, y - x⟫_ℝ) :=
      contDiff_const.add ((innerSL ℝ p).contDiff.comp hsub_cd)
    have h2 : ContDiff ℝ 1 (fun y : E ↦ radialMajorant ρ ‖y - x‖) := hg_cd.comp hsub_cd
    have h3 : ContDiff ℝ 1 (fun y : E ↦ ‖y - x‖ ^ 2) := by
      have hsq : (fun y : E ↦ ‖y - x‖ ^ 2) = fun y ↦ ⟪y - x, y - x⟫_ℝ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
      rw [hsq]
      exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact (h1.add h2).add h3
  have hφ_touch : TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x := by
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff]
    refine ⟨hp.1, by simp [φ, radialMajorant_zero], ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x (hρ_pos 0)),
      self_mem_nhdsWithin] with y hy_ball hyΩ hne
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hex_lt : ∃ k : ℕ, ρ k < ‖y - x‖ :=
      ((tendsto_order.mp hρ_tendsto).2 ‖y - x‖ hpos).exists
    let m : ℕ := Nat.find hex_lt
    have hm_spec : ρ m < ‖y - x‖ := Nat.find_spec hex_lt
    have hm_ne : m ≠ 0 := fun h0 ↦ by
      rw [h0] at hm_spec; linarith
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hm_spec' : ρ (n + 1) < ‖y - x‖ := by rwa [hn_eq] at hm_spec
    have hn_lt_m : n < m := by rw [hn_eq]; exact Nat.lt_succ_self n
    have hn_le : ‖y - x‖ ≤ ρ n := not_lt.mp (Nat.find_min hex_lt hn_lt_m)
    have h1 := hρ_bound n y hyΩ hn_le
    have h2 : (1 / 2 : ℝ) ^ n ≤ radialModulus ρ ‖y - x‖ :=
      pow_half_le_radialModulus hρ_pos hρ_half n hm_spec'.le
    have h3 : ‖y - x‖ * radialModulus ρ ‖y - x‖ ≤ radialMajorant ρ ‖y - x‖ :=
      mul_radialModulus_le_radialMajorant hρ_pos hρ_half hpos.le
    have h4 : ((1 / 2 : ℝ) ^ n) * ‖y - x‖ ≤ radialMajorant ρ ‖y - x‖ := by nlinarith
    have hsq_pos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos hpos
    dsimp only [φ]
    linarith
  have hφ_grad : ∇ φ x = p := by
    have hsub : HasFDerivAt (fun y : E ↦ y - x) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const x
    have hlin : HasFDerivAt (fun y : E ↦ ⟪p, y - x⟫_ℝ) (innerSL ℝ p) x := by
      have hc := (innerSL ℝ p).hasFDerivAt.comp x hsub
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    have hmaj : HasFDerivAt (fun y : E ↦ radialMajorant ρ ‖y - x‖) (0 : E →L[ℝ] ℝ) x := by
      have hg0 : HasFDerivAt (fun z : E ↦ radialMajorant ρ ‖z‖) (0 : E →L[ℝ] ℝ)
          ((fun y : E ↦ y - x) x) := by
        simpa [sub_self] using hg_fderiv
      have hc := HasFDerivAt.comp (g := fun z : E ↦ radialMajorant ρ ‖z‖)
        (f := fun y : E ↦ y - x) x hg0 hsub
      rw [ContinuousLinearMap.zero_comp] at hc
      exact hc
    have hsq : HasFDerivAt (fun y : E ↦ ‖y - x‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
      have h : HasFDerivAt (fun y : E ↦ ‖y - x‖ ^ 2) _ x :=
        (hsub.inner ℝ hsub).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
      refine h.congr_fderiv ?_
      ext v; simp
    have htot : HasFDerivAt φ (InnerProductSpace.toDual ℝ E p) x :=
      ((((hasFDerivAt_const (u x) x).add hlin).add hmaj).add hsq).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply])
    exact (hasGradientAt_iff_hasFDerivAt.mpr htot).gradient
  exact ⟨φ, hφ_cd, hφ_touch, hφ_grad⟩

/-- **Test-function touching ↔ first-order superjet equivalence**: `p ∈ firstOrderSuperjet Ω u x`
holds if and only if there exists a globally `C^1` function `φ` touching `u` from above at `x`
on `Ω` with `∇ φ x = p`. -/
theorem viscosityTestTouch_iff_semijet {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ firstOrderSuperjet Ω u x ↔
      ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ TauCeti.PDE.TouchesFromAboveOn Ω u φ x ∧ ∇ φ x = p := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨φ, hcd, hst, hgrad⟩ :=
      exists_contDiff_one_strictTouchesFromAboveOn_of_mem_firstOrderSuperjet hp
    exact ⟨φ, hcd, hst.touchesFromAboveOn, hgrad⟩
  · rintro ⟨φ, hcd, ht, rfl⟩
    exact mem_firstOrderSuperjet_of_touchesFromAboveOn (hcd.differentiable one_ne_zero x) ht

/-- **Dual test-function touching ↔ first-order subjet equivalence**: `p ∈ firstOrderSubjet Ω u x`
holds if and only if there exists a globally `C^1` function `φ` touching `u` from below at `x`
on `Ω` with `∇ φ x = p`. -/
theorem viscosityTestTouch_below_iff_subjet {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ firstOrderSubjet Ω u x ↔
      ∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ TauCeti.PDE.TouchesFromBelowOn Ω u φ x ∧ ∇ φ x = p := by
  rw [mem_firstOrderSubjet_iff_neg_mem_firstOrderSuperjet, viscosityTestTouch_iff_semijet]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hcd, ht, hgrad⟩
    refine ⟨-φ, hcd.neg, TauCeti.PDE.touchesFromBelowOn_iff_neg.mpr (by simpa using ht), ?_⟩
    rw [gradient_neg_eq (hcd.differentiable one_ne_zero x), hgrad, neg_neg]
  · rintro ⟨φ, hcd, ht, hgrad⟩
    refine ⟨-φ, hcd.neg, TauCeti.PDE.touchesFromBelowOn_iff_neg.mp ht, ?_⟩
    rw [gradient_neg_eq (hcd.differentiable one_ne_zero x), hgrad]

/-- **`DifferentiableAt` ↔ `C^1` touching equivalence**: touching from above by a test function
merely Fréchet-differentiable at `x` yields a globally `C^1` touching test function with the exact
same gradient at `x`. -/
theorem viscosityTestTouch_differentiableAt_iff_contDiff_one {Ω : Set E} {u : E → ℝ} {x p : E} :
    (∃ φ : E → ℝ, DifferentiableAt ℝ φ x ∧ TauCeti.PDE.TouchesFromAboveOn Ω u φ x ∧ ∇ φ x = p) ↔
      (∃ φ : E → ℝ, ContDiff ℝ 1 φ ∧ TauCeti.PDE.TouchesFromAboveOn Ω u φ x ∧ ∇ φ x = p) := by
  rw [← viscosityTestTouch_iff_semijet]
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨φ, hdiff, ht, rfl⟩
    exact mem_firstOrderSuperjet_of_touchesFromAboveOn hdiff ht
  · obtain ⟨φ, hcd, ht, hgrad⟩ := viscosityTestTouch_iff_semijet.mp hp
    exact ⟨φ, hcd.differentiable one_ne_zero x, ht, hgrad⟩

end CompleteTouching

end FirstOrderSemijets

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and separation witness for first-order semijets: at `0`, `x ↦ -|x|` admits `0`
in `firstOrderSuperjet`, rejects `2`, and has empty `firstOrderSubjet`. -/
theorem exists_firstOrderSuperjet_and_not_subjet :
    (0 : ℝ) ∈ firstOrderSuperjet univ (fun x : ℝ ↦ -|x|) 0 ∧
    (2 : ℝ) ∉ firstOrderSuperjet univ (fun x : ℝ ↦ -|x|) 0 ∧
    firstOrderSubjet univ (fun x : ℝ ↦ -|x|) 0 = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · exact mem_firstOrderSuperjet_of_mem_upperSemijet TauCeti.PDE.zero_mem_upperSemijet_neg_abs
  · intro h2
    have h := h2.2 (1 / 2) (by norm_num)
    rw [nhdsWithin_univ, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, hball⟩ := h
    have hx := hball (y := -(δ / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    simp only [sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_zero, neg_zero,
      zero_add, abs_neg, abs_of_pos (half_pos hδ)] at hx
    linarith [half_pos hδ]
  · ext p; simp only [mem_empty_iff_false, iff_false]; intro hp
    have h := hp.2 (1 / 2) (by norm_num)
    rw [nhdsWithin_univ, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, hball⟩ := h
    have hpos := hball (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    have hneg := hball (y := -(δ / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    simp only [sub_zero, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, abs_zero, neg_zero,
      zero_add, abs_neg, abs_of_pos (half_pos hδ)] at hpos hneg
    linarith [half_pos hδ]

/-- Concrete witness for `euclideanHopfLax_eq_metricHopfLax` and
`hopfLax_semigroup_lipschitz_transfer` with quadratic Hamiltonian `H(p) = p² / 2` on `ℝ`. -/
theorem quadratic_hopfLax_bridge_witness :
    let H : ℝ → ℝ := PaperLib.MetricViscosity.powerHamiltonian 2
    PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian H ∧
    (∀ x : ℝ, ∀ t ≥ 0,
      TauCeti.PDE.hopfLaxEvo
        (fun w : ℝ ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (fun p ↦ (H ‖p‖ : EReal)) w).toReal)
        (fun y : ℝ ↦ y) t x =
      PaperLib.MetricViscosity.metricHopfLax H (fun y : ℝ ↦ y) x t) ∧
    (∀ x : ℝ, ∀ t ≥ 0,
      PaperLib.MetricViscosity.metricHopfLax H (fun y : ℝ ↦ y) x t = x - t / 2) := by
  have hH : PaperLib.MetricViscosity.IsCoerciveConvexHamiltonian
      (PaperLib.MetricViscosity.powerHamiltonian 2) :=
    PaperLib.MetricViscosity.isCoerciveConvexHamiltonian_powerHamiltonian (by norm_num)
  refine ⟨hH, fun x t _ ↦ euclideanHopfLax_eq_metricHopfLax hH id t x, fun x t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [PaperLib.MetricViscosity.metricHopfLax_of_pos _ _ x ht_pos]
    have hval : ∀ y : ℝ,
        y + t * PaperLib.MetricViscosity.halfLineLegendre
            (PaperLib.MetricViscosity.powerHamiltonian 2) (dist x y / t) =
          x - t / 2 + (y - (x - t)) ^ 2 / (2 * t) := fun y ↦ by
      rw [PaperLib.MetricViscosity.halfLineLegendre_powerHamiltonian (by norm_num)
        (div_nonneg dist_nonneg ht_pos.le)]
      have hpow : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      rw [hpow, Real.rpow_two, Real.dist_eq, div_pow, sq_abs]
      field_simp [ht_pos.ne']; ring
    have hge : ∀ r ∈ range (fun y : ℝ ↦
        y + t * PaperLib.MetricViscosity.halfLineLegendre
          (PaperLib.MetricViscosity.powerHamiltonian 2) (dist x y / t)),
        x - t / 2 ≤ r := by
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [hval y]
      have : 0 ≤ (y - (x - t)) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    refine le_antisymm ?_ (le_csInf ⟨_, mem_range_self x⟩ hge)
    have hmin : x - t / 2 = (x - t) +
        t * PaperLib.MetricViscosity.halfLineLegendre
          (PaperLib.MetricViscosity.powerHamiltonian 2) (dist x (x - t) / t) := by
      rw [hval (x - t)]; ring
    rw [hmin]
    exact csInf_le ⟨x - t / 2, hge⟩ ⟨x - t, rfl⟩

end Witnesses

end PDE.ViscosityInterop
