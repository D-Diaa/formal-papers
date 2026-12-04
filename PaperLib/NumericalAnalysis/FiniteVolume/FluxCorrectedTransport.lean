/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zalesak Multidimensional Flux-Corrected Transport

This module formalizes Zalesak's multidimensional Flux-Corrected Transport (FCT) algorithm on
arbitrary finite cell–edge meshes over `ℝ`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Oriented cell–edge divergence, explicit flux updates, and upwind fluxes**: semi-discrete
   divergence `fvEdgeDiv`, explicit forward-Euler update `fvEdgeUpdate`, weak and strict upwind
   donor selectors and fluxes (`upwindCell`, `upwindCellStrict`, `upwindEdgeFlux`,
   `upwindEdgeFluxStrict`), unconditional equivalence on incident edges, exact global weighted
   conservation, upwind cell-swap invariance, general outgoing-CFL positivity, and the discrete
   maximum principle under discrete incompressibility and outgoing CFL.
2. **Zalesak antidiffusive fluxes, worst-case extrema, and multidimensional edge limiters**:
   antidiffusive correction `fctAntidiffusiveFlux`, worst-case undershoot and overshoot states
   `fctPlusState` and `fctMinusState`, Zalesak edge normalization factor `zalesakEdgeFactor`,
   blended limited flux `fctLimitedFlux`, FCT update `zalesakUpdate`, convex-combination
   equivalence, non-vanishing denominators, `[0, 1]` bounds, cell-pair symmetry, exact global mass
   conservation, and the multidimensional discrete maximum principle and positivity.
3. **Sharpness on a periodic 3-cell ring**: concrete `Fin 3` periodic advection benchmark
   demonstrating strict negative undershoot `-1 / 4 < 0` for the unlimited centered flux alongside
   `[0, 1]` range preservation and unit mass conservation for the Zalesak FCT update.

## Main definitions

* `NumericalAnalysis.FiniteVolume.fvEdgeDiv`, `NumericalAnalysis.FiniteVolume.fvEdgeUpdate`:
  semi-discrete finite-volume edge-flux divergence and explicit forward-Euler update.
* `NumericalAnalysis.FiniteVolume.upwindCell`, `NumericalAnalysis.FiniteVolume.upwindCellStrict`,
  `NumericalAnalysis.FiniteVolume.upwindEdgeFlux`,
  `NumericalAnalysis.FiniteVolume.upwindEdgeFluxStrict`: weak- and strict-sign first-order upwind
  donor cell selectors and scalar edge fluxes.
* `NumericalAnalysis.FiniteVolume.fctAntidiffusiveFlux`,
  `NumericalAnalysis.FiniteVolume.fctLimitedFlux`: antidiffusive edge-flux correction and
  blended flux-limited edge flux.
* `NumericalAnalysis.FiniteVolume.fctPlusState`, `NumericalAnalysis.FiniteVolume.fctMinusState`,
  `NumericalAnalysis.FiniteVolume.zalesakEdgeFactor`,
  `NumericalAnalysis.FiniteVolume.zalesakUpdate`: worst-case outgoing/incoming extrema, Zalesak's
  multidimensional edge normalization factor, and the antidiffusive correction step.

## Main results

* `NumericalAnalysis.FiniteVolume.upwindEdgeFluxStrict_eq_upwindEdgeFlux`,
  `NumericalAnalysis.FiniteVolume.sigma_mul_upwindEdgeFluxStrict_eq`,
  `NumericalAnalysis.FiniteVolume.upwindEdgeFlux_swap`: equivalence of weak and strict upwind
  fluxes and cell-swap invariance across oppositely oriented interior edges.
* `NumericalAnalysis.FiniteVolume.sum_mul_fvEdgeDiv_eq_zero`,
  `NumericalAnalysis.FiniteVolume.sum_mul_fvEdgeUpdate_eq`: exact global weighted conservation of
  the finite-volume divergence and explicit flux update.
* `NumericalAnalysis.FiniteVolume.fvEdgeUpdate_upwind_eq_outflow_inflow`,
  `NumericalAnalysis.FiniteVolume.fvEdgeUpdate_upwind_nonneg`,
  `NumericalAnalysis.FiniteVolume.fvEdgeUpdate_upwind_mem_Icc`: outflow–inflow decomposition,
  general outgoing-CFL positivity, and the discrete maximum principle for first-order upwind.
* `NumericalAnalysis.FiniteVolume.zalesakUpdate_eq_fvEdgeUpdate_fctLimitedFlux`,
  `NumericalAnalysis.FiniteVolume.zalesakEdgeFactor_eq_swap_of_ne_zero`,
  `NumericalAnalysis.FiniteVolume.zalesakEdgeFactor_mul_eq_swap`,
  `NumericalAnalysis.FiniteVolume.fctLimitedFlux_zalesakEdgeFactor_swap`,
  `NumericalAnalysis.FiniteVolume.zalesakEdgeFactor_mem_Icc_of_ne_zero`: convex-combination form,
  cell-pair symmetry, non-vanishing denominators, and `[0, 1]` admissibility of Zalesak factors.
* `NumericalAnalysis.FiniteVolume.sum_mul_zalesakUpdate_eq`,
  `NumericalAnalysis.FiniteVolume.zalesakUpdate_mem_Icc`,
  `NumericalAnalysis.FiniteVolume.zalesakUpdate_nonneg`,
  `NumericalAnalysis.FiniteVolume.zalesakUpdate_edgePair_mem_Icc`: exact global mass conservation,
  multidimensional discrete maximum principle, non-negativity, and global edge-pair corollary.
* `NumericalAnalysis.FiniteVolume.fctRing3_unlimited_undershoot_and_limited_bounds`: sharpness
  benchmark on the periodic 3-cell ring contrasting unlimited centered undershoot against Zalesak
  FCT range preservation and mass conservation.

## References

* S. T. Zalesak, *Fully multidimensional flux-corrected transport algorithms for fluids*,
  J. Comput. Phys. **31** (1979), no. 3, 335–362, `doi:10.1016/0021-9991(79)90051-2`.
* J. P. Boris and D. L. Book, *Flux-corrected transport. I. SHASTA, a fluid transport algorithm
  that works*, J. Comput. Phys. **11** (1973), no. 1, 38–69,
  `doi:10.1016/0021-9991(73)90147-2`.
* D. L. Book, J. P. Boris, and K. Hain, *Flux-corrected transport II: Generalizations of the
  method*, J. Comput. Phys. **18** (1975), no. 3, 248–283,
  `doi:10.1016/0021-9991(75)90002-9`.
* D. Kuzmin, R. Löhner, and S. Turek (eds.), *Flux-Corrected Transport: Principles, Algorithms,
  and Applications*, Springer-Verlag, 2005, `doi:10.1007/b138754`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, `doi:10.1017/cbo9780511791253`.

## Tags

finite volume, flux-corrected transport, Zalesak limiter, discrete maximum principle, conservation
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Oriented Cell–Edge Divergence, Explicit Flux Update, and Upwind Edge Flux -/

section MeshDivergenceAndUpdate

variable {C E : Type*} [Fintype E]

/-- Semi-discrete finite-volume edge-flux divergence
$\mathcal{D}_{V, \sigma}(F)_i = -V_i^{-1} \sum_{e \in E} \sigma_{e, i} F_e$ on cell $i$. -/
@[expose] noncomputable def fvEdgeDiv (V : C → ℝ) (σ : E → C → ℝ) (F : E → ℝ) (i : C) : ℝ :=
  -(V i)⁻¹ * ∑ e : E, σ e i * F e

/-- Function-level unfolding of `fvEdgeDiv`. -/
theorem fvEdgeDiv_def (V : C → ℝ) (σ : E → C → ℝ) (F : E → ℝ) :
    fvEdgeDiv V σ F = fun i ↦ -(V i)⁻¹ * ∑ e : E, σ e i * F e := rfl

@[simp, grind =]
theorem fvEdgeDiv_apply (V : C → ℝ) (σ : E → C → ℝ) (F : E → ℝ) (i : C) :
    fvEdgeDiv V σ F i = -(V i)⁻¹ * ∑ e : E, σ e i * F e := rfl

/-- Explicit forward-Euler finite-volume edge-flux update
$\mathcal{U}_{V, \sigma, \Delta t}(\phi, F)_i = \phi_i - \frac{\Delta t}{V_i} \sum_{e \in E}
\sigma_{e, i} F_e$. -/
@[expose] noncomputable def fvEdgeUpdate (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φ : C → ℝ)
    (F : E → ℝ) (i : C) : ℝ :=
  φ i - dt / V i * ∑ e : E, σ e i * F e

/-- Function-level unfolding of `fvEdgeUpdate`. -/
theorem fvEdgeUpdate_def (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φ : C → ℝ) (F : E → ℝ) :
    fvEdgeUpdate V σ dt φ F = fun i ↦ φ i - dt / V i * ∑ e : E, σ e i * F e := rfl

@[simp, grind =]
theorem fvEdgeUpdate_apply (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φ : C → ℝ) (F : E → ℝ)
    (i : C) :
    fvEdgeUpdate V σ dt φ F i = φ i - dt / V i * ∑ e : E, σ e i * F e := rfl

/-- Pointwise relation $\mathcal{U}_{V, \sigma, \Delta t}(\phi, F)_i = \phi_i + \Delta t \,
\mathcal{D}_{V, \sigma}(F)_i$. -/
theorem fvEdgeUpdate_eq_add_mul_fvEdgeDiv (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φ : C → ℝ)
    (F : E → ℝ) (i : C) :
    fvEdgeUpdate V σ dt φ F i = φ i + dt * fvEdgeDiv V σ F i := by
  simp only [fvEdgeUpdate_apply, fvEdgeDiv_apply, div_eq_mul_inv]
  ring

end MeshDivergenceAndUpdate

section UpwindFlux

variable {C E : Type*}

/-- Upwind donor cell selector across edge `e` for the ordered cell pair `(i, j)`: selects `i` when
`0 ≤ σ e i * u e` and `j` otherwise. -/
@[expose] noncomputable def upwindCell (σ : E → C → ℝ) (u : E → ℝ) (e : E) (i j : C) : C :=
  if 0 ≤ σ e i * u e then i else j

/-- Function-level unfolding of `upwindCell`. -/
theorem upwindCell_def (σ : E → C → ℝ) (u : E → ℝ) :
    upwindCell σ u = fun e i j ↦ if 0 ≤ σ e i * u e then i else j := rfl

@[simp, grind =]
theorem upwindCell_apply (σ : E → C → ℝ) (u : E → ℝ) (e : E) (i j : C) :
    upwindCell σ u e i j = (if 0 ≤ σ e i * u e then i else j) := rfl

/-- Strict-sign upwind donor cell selector across edge `e` for `(i, j)`: selects `i` when
`0 < σ e i * u e` and `j` otherwise. -/
@[expose] noncomputable def upwindCellStrict (σ : E → C → ℝ) (u : E → ℝ) (e : E) (i j : C) : C :=
  if 0 < σ e i * u e then i else j

/-- Function-level unfolding of `upwindCellStrict`. -/
theorem upwindCellStrict_def (σ : E → C → ℝ) (u : E → ℝ) :
    upwindCellStrict σ u = fun e i j ↦ if 0 < σ e i * u e then i else j := rfl

@[simp, grind =]
theorem upwindCellStrict_apply (σ : E → C → ℝ) (u : E → ℝ) (e : E) (i j : C) :
    upwindCellStrict σ u e i j = (if 0 < σ e i * u e then i else j) := rfl

/-- First-order upwind scalar edge flux
$F_e^L(\phi; i, j) = \phi_{\mathrm{upw}(e, i, j)} u_e \ell_e$ using weak-inequality donor selection
`upwindCell`. -/
@[expose] noncomputable def upwindEdgeFlux (σ : E → C → ℝ) (u ℓ : E → ℝ) (φ : C → ℝ) (e : E)
    (i j : C) : ℝ :=
  φ (upwindCell σ u e i j) * u e * ℓ e

/-- Function-level unfolding of `upwindEdgeFlux`. -/
theorem upwindEdgeFlux_def (σ : E → C → ℝ) (u ℓ : E → ℝ) (φ : C → ℝ) :
    upwindEdgeFlux σ u ℓ φ = fun e i j ↦ φ (upwindCell σ u e i j) * u e * ℓ e := rfl

@[simp, grind =]
theorem upwindEdgeFlux_apply (σ : E → C → ℝ) (u ℓ : E → ℝ) (φ : C → ℝ) (e : E) (i j : C) :
    upwindEdgeFlux σ u ℓ φ e i j = φ (upwindCell σ u e i j) * u e * ℓ e := rfl

/-- First-order upwind scalar edge flux using strict-inequality donor selection
`upwindCellStrict`. -/
@[expose] noncomputable def upwindEdgeFluxStrict (σ : E → C → ℝ) (u ℓ : E → ℝ) (φ : C → ℝ) (e : E)
    (i j : C) : ℝ :=
  φ (upwindCellStrict σ u e i j) * u e * ℓ e

/-- Function-level unfolding of `upwindEdgeFluxStrict`. -/
theorem upwindEdgeFluxStrict_def (σ : E → C → ℝ) (u ℓ : E → ℝ) (φ : C → ℝ) :
    upwindEdgeFluxStrict σ u ℓ φ = fun e i j ↦ φ (upwindCellStrict σ u e i j) * u e * ℓ e := rfl

@[simp, grind =]
theorem upwindEdgeFluxStrict_apply (σ : E → C → ℝ) (u ℓ : E → ℝ) (φ : C → ℝ) (e : E) (i j : C) :
    upwindEdgeFluxStrict σ u ℓ φ e i j = φ (upwindCellStrict σ u e i j) * u e * ℓ e := rfl

/-- On any edge incident to cell `i` (`σ e i ≠ 0`), the strict-sign and weak-sign upwind edge fluxes
coincide identically for all normal velocities `u e : ℝ` (including `u e = 0`, where both fluxes
vanish). -/
theorem upwindEdgeFluxStrict_eq_upwindEdgeFlux {σ : E → C → ℝ} (u ℓ : E → ℝ) (φ : C → ℝ)
    {e : E} {i : C} (j : C) (hσ : σ e i ≠ 0) :
    upwindEdgeFluxStrict σ u ℓ φ e i j = upwindEdgeFlux σ u ℓ φ e i j := by
  simp only [upwindEdgeFluxStrict_apply, upwindEdgeFlux_apply, upwindCellStrict_apply,
    upwindCell_apply]
  rcases lt_trichotomy 0 (σ e i * u e) with hpos | heq | hneg
  · simp [hpos, hpos.le]
  · have hu : u e = 0 := (mul_eq_zero.mp heq.symm).resolve_left hσ
    simp [hu]
  · have hle : ¬ 0 ≤ σ e i * u e := not_le.mpr hneg
    have hlt : ¬ 0 < σ e i * u e := not_lt.mpr hneg.le
    simp [hle, hlt]

/-- Weighted by the incidence orientation `σ e i`, strict-sign and weak-sign upwind fluxes agree
unconditionally for all `σ`, `u`, `ℓ`, and `φ`. -/
theorem sigma_mul_upwindEdgeFluxStrict_eq (σ : E → C → ℝ) (u ℓ : E → ℝ) (φ : C → ℝ)
    (e : E) (i j : C) :
    σ e i * upwindEdgeFluxStrict σ u ℓ φ e i j = σ e i * upwindEdgeFlux σ u ℓ φ e i j := by
  by_cases hσ : σ e i = 0
  · simp [hσ]
  · rw [upwindEdgeFluxStrict_eq_upwindEdgeFlux u ℓ φ j hσ]

/-- Cell-swap invariance of the first-order upwind edge flux across an oppositely oriented interior
edge (`σ e i = 1 ∨ σ e i = -1` and `σ e j = -σ e i`), holding unconditionally for all `u e : ℝ`
(including `u e = 0`). -/
theorem upwindEdgeFlux_swap {σ : E → C → ℝ} (u ℓ : E → ℝ) (φ : C → ℝ) {e : E} {i j : C}
    (hσi : σ e i = 1 ∨ σ e i = -1) (hσj : σ e j = -σ e i) :
    upwindEdgeFlux σ u ℓ φ e i j = upwindEdgeFlux σ u ℓ φ e j i := by
  have hσi_ne : σ e i ≠ 0 := by
    rcases hσi with h | h <;> linarith
  simp only [upwindEdgeFlux_apply, upwindCell_apply, hσj, neg_mul]
  rcases lt_trichotomy (σ e i * u e) 0 with hneg | heq | hpos
  · have hle : ¬ 0 ≤ σ e i * u e := not_le.mpr hneg
    have hpos' : 0 ≤ -(σ e i * u e) := by linarith
    simp [hle, hpos']
  · have hu : u e = 0 := (mul_eq_zero.mp heq).resolve_left hσi_ne
    simp [hu]
  · have hle : 0 ≤ σ e i * u e := hpos.le
    have hneg' : ¬ 0 ≤ -(σ e i * u e) := by linarith
    simp [hle, hneg']

end UpwindFlux

section ConservationAndUpwindCFL

variable {C E : Type*} [Fintype E]

/-- Exact global weighted conservation of the semi-discrete divergence operator: if every edge has
zero net orientation sum (`∑ i, σ e i = 0`) and cell volumes are non-zero, then
`∑ i, V i * fvEdgeDiv V σ F i = 0`. -/
theorem sum_mul_fvEdgeDiv_eq_zero [Fintype C] {V : C → ℝ} {σ : E → C → ℝ} (F : E → ℝ)
    (hσ : ∀ e : E, ∑ i : C, σ e i = 0) (hV : ∀ i : C, V i ≠ 0) :
    ∑ i : C, V i * fvEdgeDiv V σ F i = 0 := by
  have hcell : ∀ i : C, V i * fvEdgeDiv V σ F i = -∑ e : E, σ e i * F e := fun i ↦ by
    rw [fvEdgeDiv_apply, ← mul_assoc, mul_neg, mul_inv_cancel₀ (hV i), neg_one_mul]
  simp_rw [hcell, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have hedge : ∀ e : E, ∑ i : C, σ e i * F e = 0 := fun e ↦ by
    rw [← Finset.sum_mul, hσ e, zero_mul]
  simp [hedge]

/-- Exact global weighted mass conservation of the explicit finite-volume update: if
`∑ i, σ e i = 0` for every edge `e` and `V i ≠ 0` for every cell `i`, then
`∑ i, V i * fvEdgeUpdate V σ dt φ F i = ∑ i, V i * φ i`. -/
theorem sum_mul_fvEdgeUpdate_eq [Fintype C] {V : C → ℝ} {σ : E → C → ℝ} (dt : ℝ) (φ : C → ℝ)
    (F : E → ℝ) (hσ : ∀ e : E, ∑ i : C, σ e i = 0) (hV : ∀ i : C, V i ≠ 0) :
    ∑ i : C, V i * fvEdgeUpdate V σ dt φ F i = ∑ i : C, V i * φ i := by
  have hcell : ∀ i : C,
      V i * fvEdgeUpdate V σ dt φ F i = V i * φ i + dt * (V i * fvEdgeDiv V σ F i) := fun i ↦ by
    rw [fvEdgeUpdate_eq_add_mul_fvEdgeDiv]
    ring
  simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_mul_fvEdgeDiv_eq_zero F hσ hV, mul_zero, add_zero]

private lemma sum_sign_split (s f : E → ℝ)
    [DecidablePred (fun e : E ↦ 0 < s e)] [DecidablePred (fun e : E ↦ s e < 0)]
    (h0 : ∀ e : E, s e = 0 → f e = 0) :
    ∑ e : E, f e =
      (∑ e ∈ Finset.univ.filter (fun e : E ↦ 0 < s e), f e) +
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ s e < 0), f e := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun e : E ↦ 0 < s e))
      (Finset.univ.filter (fun e : E ↦ s e < 0)) := by
    rw [Finset.disjoint_filter]
    intro e _ hp hn; linarith
  rw [← Finset.sum_union hdisj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he
  push Not at he
  exact h0 e (le_antisymm he.1 he.2)

/-- Pointwise outflow–inflow decomposition of the explicit upwind finite-volume update on cell `i`,
valid without assuming discrete incompressibility. -/
theorem fvEdgeUpdate_upwind_eq_outflow_inflow (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ)
    (u ℓ : E → ℝ) (φ : C → ℝ) (F : E → ℝ) (i : C) (j : E → C)
    (hF : ∀ e : E, σ e i ≠ 0 → F e = upwindEdgeFlux σ u ℓ φ e i (j e)) :
    fvEdgeUpdate V σ dt φ F i =
      (1 - dt / V i *
          ∑ e ∈ Finset.univ.filter (fun e : E ↦ 0 < σ e i * u e), σ e i * u e * ℓ e) * φ i +
        dt / V i *
          ∑ e ∈ Finset.univ.filter (fun e : E ↦ σ e i * u e < 0),
            (-(σ e i * u e) * ℓ e) * φ (j e) := by
  classical
  let Epos := Finset.univ.filter (fun e : E ↦ 0 < σ e i * u e)
  let Eneg := Finset.univ.filter (fun e : E ↦ σ e i * u e < 0)
  have hsum : ∑ e : E, σ e i * F e =
      (∑ e ∈ Epos, σ e i * u e * ℓ e) * φ i -
        ∑ e ∈ Eneg, (-(σ e i * u e) * ℓ e) * φ (j e) := by
    rw [sum_sign_split (fun e ↦ σ e i * u e) (fun e ↦ σ e i * F e) fun e hzero ↦ by
      by_cases hσ : σ e i = 0
      · simp [hσ]
      · rw [hF e hσ, upwindEdgeFlux_apply, (mul_eq_zero.mp hzero).resolve_left hσ]
        ring]
    have hpos_sum : ∑ e ∈ Epos, σ e i * F e = (∑ e ∈ Epos, σ e i * u e * ℓ e) * φ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hp : 0 < σ e i * u e := (Finset.mem_filter.mp he).2
      have hσ : σ e i ≠ 0 := fun h0 ↦ by simp [h0] at hp
      rw [hF e hσ, upwindEdgeFlux_apply, upwindCell_apply]
      simp only [hp.le, ↓reduceIte]
      ring
    have hneg_sum : ∑ e ∈ Eneg, σ e i * F e =
        -∑ e ∈ Eneg, (-(σ e i * u e) * ℓ e) * φ (j e) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hn : σ e i * u e < 0 := (Finset.mem_filter.mp he).2
      have hσ : σ e i ≠ 0 := fun h0 ↦ by simp [h0] at hn
      rw [hF e hσ, upwindEdgeFlux_apply, upwindCell_apply]
      simp only [not_le.mpr hn, ↓reduceIte]
      ring
    rw [hpos_sum, hneg_sum, sub_eq_add_neg]
  rw [fvEdgeUpdate_apply, hsum]
  ring

/-- General outgoing-CFL positivity of the first-order upwind finite-volume update: if `0 < V i`,
`0 ≤ dt`, `0 ≤ ℓ e` on all edges, and the outgoing CFL bound
`dt * ∑_{0 < σ e i * u e} σ e i * u e * ℓ e ≤ V i` holds, then non-negativity of `φ i` and of the
inflow neighbor values `φ (j e)` (`σ e i * u e < 0`) implies `0 ≤ fvEdgeUpdate V σ dt φ F i`,
without requiring discrete incompressibility. -/
theorem fvEdgeUpdate_upwind_nonneg {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ} {u ℓ : E → ℝ}
    {φ : C → ℝ} {F : E → ℝ} {i : C} {j : E → C}
    (hVi : 0 < V i) (hdt : 0 ≤ dt)
    (hF : ∀ e : E, σ e i ≠ 0 → F e = upwindEdgeFlux σ u ℓ φ e i (j e))
    (hℓ : ∀ e : E, 0 ≤ ℓ e)
    (hcfl : dt * (∑ e : E, if 0 < σ e i * u e then σ e i * u e * ℓ e else 0) ≤ V i)
    (hφi : 0 ≤ φ i) (hφj : ∀ e : E, σ e i * u e < 0 → 0 ≤ φ (j e)) :
    0 ≤ fvEdgeUpdate V σ dt φ F i := by
  classical
  rw [fvEdgeUpdate_upwind_eq_outflow_inflow V σ dt u ℓ φ F i j hF]
  have hfilter : (∑ e ∈ Finset.univ.filter (fun e : E ↦ 0 < σ e i * u e), σ e i * u e * ℓ e) =
      ∑ e : E, if 0 < σ e i * u e then σ e i * u e * ℓ e else 0 := by
    rw [Finset.sum_filter]
  rw [hfilter]
  have hw_nonneg :
      0 ≤ 1 - dt / V i * ∑ e : E, if 0 < σ e i * u e then σ e i * u e * ℓ e else 0 := by
    have hdiv : dt / V i * (∑ e : E, if 0 < σ e i * u e then σ e i * u e * ℓ e else 0) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hVi]
      exact hcfl
    linarith
  have hin_nonneg :
      0 ≤ ∑ e ∈ Finset.univ.filter (fun e : E ↦ σ e i * u e < 0),
        (-(σ e i * u e) * ℓ e) * φ (j e) := by
    refine Finset.sum_nonneg fun e he ↦ ?_
    have hn : σ e i * u e < 0 := (Finset.mem_filter.mp he).2
    exact mul_nonneg (mul_nonneg (by linarith) (hℓ e)) (hφj e hn)
  exact add_nonneg (mul_nonneg hw_nonneg hφi) (mul_nonneg (div_nonneg hdt hVi.le) hin_nonneg)

private lemma weighted_sum_mem_Icc {ι : Type*} {S : Finset ι} {w a : ι → ℝ} {c x m M : ℝ}
    (hc : 0 ≤ c) (hw : ∀ e ∈ S, 0 ≤ w e) (hsum : c + ∑ e ∈ S, w e = 1)
    (hx : x ∈ Set.Icc m M) (ha : ∀ e ∈ S, a e ∈ Set.Icc m M) :
    c * x + ∑ e ∈ S, w e * a e ∈ Set.Icc m M := by
  constructor
  · calc m = (c + ∑ e ∈ S, w e) * m := by rw [hsum, one_mul]
      _ = c * m + ∑ e ∈ S, w e * m := by rw [add_mul, Finset.sum_mul]
      _ ≤ c * x + ∑ e ∈ S, w e * a e :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 hc)
          (Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (ha e he).1 (hw e he))
  · calc c * x + ∑ e ∈ S, w e * a e
        ≤ c * M + ∑ e ∈ S, w e * M :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 hc)
            (Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_left (ha e he).2 (hw e he))
      _ = (c + ∑ e ∈ S, w e) * M := by rw [← Finset.sum_mul, ← add_mul]
      _ = M := by rw [hsum, one_mul]

/-- Discrete maximum principle for the first-order upwind finite-volume update under discrete
incompressibility (`∑ e, σ e i * u e * ℓ e = 0`) and the outgoing CFL condition: if `φ i ∈ [m, M]`
and `φ (j e) ∈ [m, M]` on every inflow edge (`σ e i * u e < 0`), then
`fvEdgeUpdate V σ dt φ F i ∈ [m, M]`. -/
theorem fvEdgeUpdate_upwind_mem_Icc {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ} {u ℓ : E → ℝ}
    {φ : C → ℝ} {F : E → ℝ} {i : C} {j : E → C} {m M : ℝ}
    (hVi : 0 < V i) (hdt : 0 ≤ dt)
    (hF : ∀ e : E, σ e i ≠ 0 → F e = upwindEdgeFlux σ u ℓ φ e i (j e))
    (hℓ : ∀ e : E, 0 ≤ ℓ e)
    (hdiv : ∑ e : E, σ e i * u e * ℓ e = 0)
    (hcfl : dt * (∑ e : E, if 0 < σ e i * u e then σ e i * u e * ℓ e else 0) ≤ V i)
    (hφi : φ i ∈ Set.Icc m M)
    (hφj : ∀ e : E, σ e i * u e < 0 → φ (j e) ∈ Set.Icc m M) :
    fvEdgeUpdate V σ dt φ F i ∈ Set.Icc m M := by
  classical
  let Epos := Finset.univ.filter (fun e : E ↦ 0 < σ e i * u e)
  let Eneg := Finset.univ.filter (fun e : E ↦ σ e i * u e < 0)
  -- Step 1: Discrete incompressibility equates total outflow and total inflow.
  have hbal : ∑ e ∈ Epos, σ e i * u e * ℓ e = ∑ e ∈ Eneg, (-(σ e i * u e) * ℓ e) := by
    have hsplit := sum_sign_split (fun e ↦ σ e i * u e) (fun e ↦ σ e i * u e * ℓ e)
      fun e hzero ↦ by rw [hzero, zero_mul]
    have hneg_rw : ∑ e ∈ Eneg, σ e i * u e * ℓ e = -∑ e ∈ Eneg, (-(σ e i * u e) * ℓ e) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    linarith [hdiv, hsplit, hneg_rw]
  -- Step 2: Outgoing CFL makes the self-weight non-negative; inflow weights are non-negative.
  have hw0 : 0 ≤ 1 - dt / V i * ∑ e ∈ Epos, σ e i * u e * ℓ e := by
    rw [Finset.sum_filter]
    have hdiv_le :
        dt / V i * (∑ e : E, if 0 < σ e i * u e then σ e i * u e * ℓ e else 0) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hVi]
      exact hcfl
    linarith
  have hdtV : 0 ≤ dt / V i := div_nonneg hdt hVi.le
  -- Step 3: Rewrite as a convex combination of `φ i` and inflow neighbor values `φ (j e)`.
  rw [fvEdgeUpdate_upwind_eq_outflow_inflow V σ dt u ℓ φ F i j hF]
  have hrw :
      (1 - dt / V i * ∑ e ∈ Epos, σ e i * u e * ℓ e) * φ i +
        dt / V i * ∑ e ∈ Eneg, (-(σ e i * u e) * ℓ e) * φ (j e) =
      (1 - dt / V i * ∑ e ∈ Epos, σ e i * u e * ℓ e) * φ i +
        ∑ e ∈ Eneg, (dt / V i * (-(σ e i * u e) * ℓ e)) * φ (j e) := by
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hrw]
  refine weighted_sum_mem_Icc hw0 (fun e he ↦ ?_) ?_ hφi fun e he ↦
    hφj e (Finset.mem_filter.mp he).2
  · have hn : σ e i * u e < 0 := (Finset.mem_filter.mp he).2
    exact mul_nonneg hdtV (mul_nonneg (by linarith) (hℓ e))
  · rw [← Finset.mul_sum, ← hbal]
    ring

end ConservationAndUpwindCFL

/-! ### 2. Zalesak Antidiffusive Fluxes, Worst-Case Extrema, and Multidimensional Limiter -/

section ZalesakEdgeOps

variable {E : Type*}

/-- Antidiffusive edge-flux correction $F_e^C = F_e^H - F_e^L$. -/
@[expose] def fctAntidiffusiveFlux (FL FH : E → ℝ) (e : E) : ℝ :=
  FH e - FL e

/-- Function-level unfolding of `fctAntidiffusiveFlux`. -/
theorem fctAntidiffusiveFlux_def (FL FH : E → ℝ) :
    fctAntidiffusiveFlux FL FH = fun e ↦ FH e - FL e := rfl

@[simp, grind =]
theorem fctAntidiffusiveFlux_apply (FL FH : E → ℝ) (e : E) :
    fctAntidiffusiveFlux FL FH e = FH e - FL e := rfl

/-- Blended flux-limited edge flux $F_e^{\mathrm{lim}} = (1 - R_e) F_e^L + R_e F_e^H$. -/
@[expose] def fctLimitedFlux (R FL FH : E → ℝ) (e : E) : ℝ :=
  (1 - R e) * FL e + R e * FH e

/-- Function-level unfolding of `fctLimitedFlux`. -/
theorem fctLimitedFlux_def (R FL FH : E → ℝ) :
    fctLimitedFlux R FL FH = fun e ↦ (1 - R e) * FL e + R e * FH e := rfl

@[simp, grind =]
theorem fctLimitedFlux_apply (R FL FH : E → ℝ) (e : E) :
    fctLimitedFlux R FL FH e = (1 - R e) * FL e + R e * FH e := rfl

end ZalesakEdgeOps

section ZalesakLimiter

variable {C E : Type*} [Fintype E]

/-- Worst-case outgoing (undershoot) state
$\phi_i^+ = \phi_i^L - \frac{\Delta t}{V_i} \sum_{e \in E} \max(\sigma_{e, i} F_e^C, 0)$ of cell
`i`. -/
@[expose] noncomputable def fctPlusState (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ)
    (FC : E → ℝ) (i : C) : ℝ :=
  φL i - dt / V i * ∑ e : E, max (σ e i * FC e) 0

/-- Function-level unfolding of `fctPlusState`. -/
theorem fctPlusState_def (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ) (FC : E → ℝ) :
    fctPlusState V σ dt φL FC = fun i ↦ φL i - dt / V i * ∑ e : E, max (σ e i * FC e) 0 := rfl

@[simp, grind =]
theorem fctPlusState_apply (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ) (FC : E → ℝ)
    (i : C) :
    fctPlusState V σ dt φL FC i = φL i - dt / V i * ∑ e : E, max (σ e i * FC e) 0 := rfl

/-- Worst-case incoming (overshoot) state
$\phi_i^- = \phi_i^L - \frac{\Delta t}{V_i} \sum_{e \in E} \min(\sigma_{e, i} F_e^C, 0)$ of cell
`i`. -/
@[expose] noncomputable def fctMinusState (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ)
    (FC : E → ℝ) (i : C) : ℝ :=
  φL i - dt / V i * ∑ e : E, min (σ e i * FC e) 0

/-- Function-level unfolding of `fctMinusState`. -/
theorem fctMinusState_def (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ) (FC : E → ℝ) :
    fctMinusState V σ dt φL FC = fun i ↦ φL i - dt / V i * ∑ e : E, min (σ e i * FC e) 0 := rfl

@[simp, grind =]
theorem fctMinusState_apply (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ) (FC : E → ℝ)
    (i : C) :
    fctMinusState V σ dt φL FC i = φL i - dt / V i * ∑ e : E, min (σ e i * FC e) 0 := rfl

/-- Zalesak multidimensional edge normalization factor $R_e(i, j)$ across an interior edge `e`
connecting ordered cells `(i, j)`. -/
@[expose] noncomputable def zalesakEdgeFactor (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ)
    (φL φMin φMax : C → ℝ) (FC : E → ℝ) (e : E) (i j : C) : ℝ :=
  if 0 < σ e i * FC e then
    min 1 (min ((φL i - φMin i) / (φL i - fctPlusState V σ dt φL FC i))
      ((φL j - φMax j) / (φL j - fctMinusState V σ dt φL FC j)))
  else
    min 1 (min ((φL j - φMin j) / (φL j - fctPlusState V σ dt φL FC j))
      ((φL i - φMax i) / (φL i - fctMinusState V σ dt φL FC i)))

/-- Function-level unfolding of `zalesakEdgeFactor`. -/
theorem zalesakEdgeFactor_def (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL φMin φMax : C → ℝ)
    (FC : E → ℝ) :
    zalesakEdgeFactor V σ dt φL φMin φMax FC = fun e i j ↦
      if 0 < σ e i * FC e then
        min 1 (min ((φL i - φMin i) / (φL i - fctPlusState V σ dt φL FC i))
          ((φL j - φMax j) / (φL j - fctMinusState V σ dt φL FC j)))
      else
        min 1 (min ((φL j - φMin j) / (φL j - fctPlusState V σ dt φL FC j))
          ((φL i - φMax i) / (φL i - fctMinusState V σ dt φL FC i))) := rfl

@[simp, grind =]
theorem zalesakEdgeFactor_apply (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL φMin φMax : C → ℝ)
    (FC : E → ℝ) (e : E) (i j : C) :
    zalesakEdgeFactor V σ dt φL φMin φMax FC e i j =
      if 0 < σ e i * FC e then
        min 1 (min ((φL i - φMin i) / (φL i - fctPlusState V σ dt φL FC i))
          ((φL j - φMax j) / (φL j - fctMinusState V σ dt φL FC j)))
      else
        min 1 (min ((φL j - φMin j) / (φL j - fctPlusState V σ dt φL FC j))
          ((φL i - φMax i) / (φL i - fctMinusState V σ dt φL FC i))) := rfl

/-- Zalesak FCT antidiffusive correction step
$\phi_i^{n+1} = \phi_i^L - \frac{\Delta t}{V_i} \sum_{e \in E} \sigma_{e, i} R_e F_e^C$. -/
@[expose] noncomputable def zalesakUpdate (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ)
    (R FC : E → ℝ) (i : C) : ℝ :=
  φL i - dt / V i * ∑ e : E, σ e i * R e * FC e

/-- Function-level unfolding of `zalesakUpdate`. -/
theorem zalesakUpdate_def (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ) (R FC : E → ℝ) :
    zalesakUpdate V σ dt φL R FC = fun i ↦ φL i - dt / V i * ∑ e : E, σ e i * R e * FC e := rfl

@[simp, grind =]
theorem zalesakUpdate_apply (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ) (R FC : E → ℝ)
    (i : C) :
    zalesakUpdate V σ dt φL R FC i = φL i - dt / V i * ∑ e : E, σ e i * R e * FC e := rfl

/-- Equivalence of the two-stage Zalesak antidiffusive correction and a single explicit
finite-volume update with the convex-combination limited flux
$F_e^{\mathrm{lim}} = (1 - R_e) F_e^L + R_e F_e^H$. -/
theorem zalesakUpdate_eq_fvEdgeUpdate_fctLimitedFlux (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ)
    (φ : C → ℝ) (R FL FH : E → ℝ) (i : C) :
    zalesakUpdate V σ dt (fvEdgeUpdate V σ dt φ FL) R (fctAntidiffusiveFlux FL FH) i =
      fvEdgeUpdate V σ dt φ (fctLimitedFlux R FL FH) i := by
  simp only [zalesakUpdate_apply, fvEdgeUpdate_apply, fctAntidiffusiveFlux_apply,
    fctLimitedFlux_apply]
  have hsum : (∑ e : E, σ e i * FL e) + (∑ e : E, σ e i * R e * (FH e - FL e)) =
      ∑ e : E, σ e i * ((1 - R e) * FL e + R e * FH e) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [sub_sub, ← mul_add, hsum]

/-- Strict undershoot gap on outgoing antidiffusive edges: if `0 < dt`, `0 < V i`, and
`0 < σ e i * FC e`, then `fctPlusState V σ dt φL FC i < φL i` (in particular, the outgoing
denominator `φL i - fctPlusState V σ dt φL FC i` is strictly positive and non-zero). -/
theorem fctPlusState_lt_of_pos {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ} (φL : C → ℝ) {FC : E → ℝ}
    {e : E} {i : C} (hdt : 0 < dt) (hVi : 0 < V i) (hpos : 0 < σ e i * FC e) :
    fctPlusState V σ dt φL FC i < φL i := by
  rw [fctPlusState_apply]
  have hsum_pos : 0 < ∑ e' : E, max (σ e' i * FC e') 0 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun e' _ ↦ le_max_right _ _)
      (Finset.mem_univ e))
    exact lt_max_of_lt_left hpos
  have hprod_pos : 0 < dt / V i * ∑ e' : E, max (σ e' i * FC e') 0 :=
    mul_pos (div_pos hdt hVi) hsum_pos
  linarith

/-- Strict overshoot gap on incoming antidiffusive edges: if `0 < dt`, `0 < V j`, and
`σ e j * FC e < 0`, then `φL j < fctMinusState V σ dt φL FC j` (in particular, the incoming
denominator `φL j - fctMinusState V σ dt φL FC j` is strictly negative and non-zero). -/
theorem lt_fctMinusState_of_neg {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ} (φL : C → ℝ) {FC : E → ℝ}
    {e : E} {j : C} (hdt : 0 < dt) (hVj : 0 < V j) (hneg : σ e j * FC e < 0) :
    φL j < fctMinusState V σ dt φL FC j := by
  rw [fctMinusState_apply]
  have hsum_pos : 0 < ∑ e' : E, -min (σ e' j * FC e') 0 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun e' _ ↦ neg_nonneg.mpr (min_le_right _ _)) (Finset.mem_univ e))
    exact neg_pos.mpr (min_lt_of_left_lt hneg)
  have hsum_neg : ∑ e' : E, min (σ e' j * FC e') 0 < 0 := by
    rw [Finset.sum_neg_distrib] at hsum_pos
    linarith
  have hprod_neg : dt / V j * ∑ e' : E, min (σ e' j * FC e') 0 < 0 :=
    mul_neg_of_pos_of_neg (div_pos hdt hVj) hsum_neg
  linarith

/-- Exact cell-pair symmetry of the Zalesak edge factor across an oppositely oriented interior edge
whenever the antidiffusive flux is non-zero (`FC e ≠ 0`). -/
theorem zalesakEdgeFactor_eq_swap_of_ne_zero (V : C → ℝ) {σ : E → C → ℝ} (dt : ℝ)
    (φL φMin φMax : C → ℝ) {FC : E → ℝ} {e : E} {i j : C}
    (hσi : σ e i = 1 ∨ σ e i = -1) (hσj : σ e j = -σ e i) (hFC : FC e ≠ 0) :
    zalesakEdgeFactor V σ dt φL φMin φMax FC e i j =
      zalesakEdgeFactor V σ dt φL φMin φMax FC e j i := by
  have hσi_ne : σ e i ≠ 0 := by rcases hσi with h | h <;> linarith
  have hprod_ne : σ e i * FC e ≠ 0 := mul_ne_zero hσi_ne hFC
  simp only [zalesakEdgeFactor_apply, hσj, neg_mul]
  rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
  · have h1 : ¬ 0 < σ e i * FC e := not_lt.mpr hneg.le
    have h2 : 0 < -(σ e i * FC e) := by linarith
    simp [h1, h2]
  · have h1 : 0 < σ e i * FC e := hpos
    have h2 : ¬ 0 < -(σ e i * FC e) := by linarith
    simp [h1, h2]

/-- Unconditional cell-pair symmetry of the limited antidiffusive flux `R_e(i, j) * FC e`, holding
for all `FC e : ℝ` (including `FC e = 0`). -/
theorem zalesakEdgeFactor_mul_eq_swap (V : C → ℝ) {σ : E → C → ℝ} (dt : ℝ)
    (φL φMin φMax : C → ℝ) (FC : E → ℝ) {e : E} {i j : C}
    (hσi : σ e i = 1 ∨ σ e i = -1) (hσj : σ e j = -σ e i) :
    zalesakEdgeFactor V σ dt φL φMin φMax FC e i j * FC e =
      zalesakEdgeFactor V σ dt φL φMin φMax FC e j i * FC e := by
  by_cases hFC : FC e = 0
  · simp [hFC]
  · rw [zalesakEdgeFactor_eq_swap_of_ne_zero V dt φL φMin φMax hσi hσj hFC]

/-- Unconditional cell-pair symmetry of the blended Zalesak limited edge flux
`(1 - R_e(i, j)) * FL e + R_e(i, j) * FH e`, holding for all `FL e, FH e : ℝ`. -/
theorem fctLimitedFlux_zalesakEdgeFactor_swap (V : C → ℝ) {σ : E → C → ℝ} (dt : ℝ)
    (φL φMin φMax : C → ℝ) (FL FH : E → ℝ) {e : E} {i j : C}
    (hσi : σ e i = 1 ∨ σ e i = -1) (hσj : σ e j = -σ e i) :
    fctLimitedFlux
        (fun e' ↦ zalesakEdgeFactor V σ dt φL φMin φMax (fctAntidiffusiveFlux FL FH) e' i j)
        FL FH e =
      fctLimitedFlux
        (fun e' ↦ zalesakEdgeFactor V σ dt φL φMin φMax (fctAntidiffusiveFlux FL FH) e' j i)
        FL FH e := by
  simp only [fctLimitedFlux_apply]
  have hmul := zalesakEdgeFactor_mul_eq_swap V dt φL φMin φMax (fctAntidiffusiveFlux FL FH)
    hσi hσj
  rw [fctAntidiffusiveFlux_apply] at hmul
  linarith

/-- Whenever `FC e ≠ 0` across an oppositely oriented interior edge `(i, j)` with `0 < dt`,
`0 < V i`, `0 < V j`, and admissible low-order states `φL i ∈ [φMin i, φMax i]`,
`φL j ∈ [φMin j, φMax j]`, the Zalesak edge factor satisfies `zalesakEdgeFactor ... e i j ∈ [0, 1]`.
-/
theorem zalesakEdgeFactor_mem_Icc_of_ne_zero {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ}
    {φL φMin φMax : C → ℝ} {FC : E → ℝ} {e : E} {i j : C}
    (hdt : 0 < dt) (hVi : 0 < V i) (hVj : 0 < V j)
    (hσi : σ e i = 1 ∨ σ e i = -1) (hσj : σ e j = -σ e i) (hFC : FC e ≠ 0)
    (hφi : φL i ∈ Set.Icc (φMin i) (φMax i))
    (hφj : φL j ∈ Set.Icc (φMin j) (φMax j)) :
    zalesakEdgeFactor V σ dt φL φMin φMax FC e i j ∈ Set.Icc 0 1 := by
  have hσi_ne : σ e i ≠ 0 := by rcases hσi with h | h <;> linarith
  have hprod_ne : σ e i * FC e ≠ 0 := mul_ne_zero hσi_ne hFC
  rw [zalesakEdgeFactor_apply]
  rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte]
    have hpos_j : 0 < σ e j * FC e := by rw [hσj, neg_mul]; linarith
    have hplus_j : fctPlusState V σ dt φL FC j < φL j := fctPlusState_lt_of_pos φL hdt hVj hpos_j
    have hminus_i : φL i < fctMinusState V σ dt φL FC i := lt_fctMinusState_of_neg φL hdt hVi hneg
    refine ⟨le_min zero_le_one (le_min ?_ ?_), min_le_left _ _⟩
    · exact div_nonneg (by linarith [hφj.1]) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith [hφi.2]) (by linarith)
  · simp only [hpos, ↓reduceIte]
    have hneg_j : σ e j * FC e < 0 := by rw [hσj, neg_mul]; linarith
    have hplus_i : fctPlusState V σ dt φL FC i < φL i := fctPlusState_lt_of_pos φL hdt hVi hpos
    have hminus_j : φL j < fctMinusState V σ dt φL FC j := lt_fctMinusState_of_neg φL hdt hVj hneg_j
    refine ⟨le_min zero_le_one (le_min ?_ ?_), min_le_left _ _⟩
    · exact div_nonneg (by linarith [hφi.1]) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith [hφj.2]) (by linarith)

/-- Exact global weighted mass conservation of Zalesak's FCT update from `φ` for any single-valued
edge factor assignment `R : E → ℝ`: if `∑ i, σ e i = 0` for all `e` and `V i ≠ 0` for all `i`,
then `∑ i, V i * zalesakUpdate V σ dt (fvEdgeUpdate V σ dt φ FL) R (fctAntidiffusiveFlux FL FH) i
= ∑ i, V i * φ i`. -/
theorem sum_mul_zalesakUpdate_eq [Fintype C] {V : C → ℝ} {σ : E → C → ℝ} (dt : ℝ) (φ : C → ℝ)
    (R FL FH : E → ℝ) (hσ : ∀ e : E, ∑ i : C, σ e i = 0) (hV : ∀ i : C, V i ≠ 0) :
    ∑ i : C, V i *
        zalesakUpdate V σ dt (fvEdgeUpdate V σ dt φ FL) R (fctAntidiffusiveFlux FL FH) i =
      ∑ i : C, V i * φ i := by
  simp_rw [zalesakUpdate_eq_fvEdgeUpdate_fctLimitedFlux]
  exact sum_mul_fvEdgeUpdate_eq dt φ (fctLimitedFlux R FL FH) hσ hV

private lemma sub_fctPlusState_eq_sum_filter (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ)
    (FC : E → ℝ) (i : C) [DecidablePred (fun e : E ↦ 0 < σ e i * FC e)] :
    φL i - fctPlusState V σ dt φL FC i =
      dt / V i * ∑ e ∈ Finset.univ.filter (fun e : E ↦ 0 < σ e i * FC e), (σ e i * FC e) := by
  have hmax : ∀ e : E, max (σ e i * FC e) 0 = if 0 < σ e i * FC e then σ e i * FC e else 0 :=
    fun e ↦ by
      by_cases h : 0 < σ e i * FC e
      · simp [h, max_eq_left h.le]
      · simp [h, max_eq_right (not_lt.mp h)]
  have hsum_eq : ∑ e : E, max (σ e i * FC e) 0 =
      ∑ e ∈ Finset.univ.filter (fun e : E ↦ 0 < σ e i * FC e), (σ e i * FC e) := by
    simp_rw [hmax]
    rw [Finset.sum_filter]
  rw [fctPlusState_apply, hsum_eq]
  ring

private lemma fctMinusState_sub_eq_sum_filter (V : C → ℝ) (σ : E → C → ℝ) (dt : ℝ) (φL : C → ℝ)
    (FC : E → ℝ) (i : C) [DecidablePred (fun e : E ↦ σ e i * FC e < 0)] :
    fctMinusState V σ dt φL FC i - φL i =
      dt / V i * ∑ e ∈ Finset.univ.filter (fun e : E ↦ σ e i * FC e < 0), (-(σ e i * FC e)) := by
  have hmin : ∀ e : E, -min (σ e i * FC e) 0 =
      if σ e i * FC e < 0 then -(σ e i * FC e) else 0 := fun e ↦ by
    by_cases h : σ e i * FC e < 0
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (not_lt.mp h)]
  have hsum_eq : ∑ e : E, -min (σ e i * FC e) 0 =
      ∑ e ∈ Finset.univ.filter (fun e : E ↦ σ e i * FC e < 0), (-(σ e i * FC e)) := by
    simp_rw [hmin]
    rw [Finset.sum_filter]
  rw [fctMinusState_apply]
  calc φL i - dt / V i * ∑ e : E, min (σ e i * FC e) 0 - φL i
      = dt / V i * (-(∑ e : E, min (σ e i * FC e) 0)) := by ring
    _ = dt / V i * ∑ e : E, -min (σ e i * FC e) 0 := by rw [Finset.sum_neg_distrib]
    _ = dt / V i * ∑ e ∈ Finset.univ.filter (fun e : E ↦ σ e i * FC e < 0), (-(σ e i * FC e)) :=
        by rw [hsum_eq]

private lemma mul_sum_mul_le_of_le_div {ι : Type*} {S : Finset ι} {R a : ι → ℝ} {k c d : ℝ}
    (hk : 0 ≤ k) (hd : 0 < d) (hd_eq : d = k * ∑ e ∈ S, a e)
    (ha : ∀ e ∈ S, 0 ≤ a e) (hR : ∀ e ∈ S, R e ≤ c / d) :
    k * ∑ e ∈ S, R e * a e ≤ c := by
  have hsum_le : ∑ e ∈ S, R e * a e ≤ (c / d) * ∑ e ∈ S, a e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e he ↦ mul_le_mul_of_nonneg_right (hR e he) (ha e he)
  calc k * ∑ e ∈ S, R e * a e
      ≤ k * ((c / d) * ∑ e ∈ S, a e) := mul_le_mul_of_nonneg_left hsum_le hk
    _ = (c / d) * (k * ∑ e ∈ S, a e) := by ring
    _ = (c / d) * d := by rw [← hd_eq]
    _ = c := div_mul_cancel₀ c hd.ne'

/-- Multidimensional discrete maximum principle for Zalesak's FCT update: if `0 < dt`, `0 < V k`
and `φL k ∈ [φMin k, φMax k]` for all cells `k : C`, and every edge `e` incident to cell `i`
(`σ e i ≠ 0`) has unit incidence `σ e i ∈ {-1, 1}`, an oppositely oriented neighbor `j e`
(`σ e (j e) = -σ e i`), and `R e = zalesakEdgeFactor V σ dt φL φMin φMax FC e i (j e)`, then
`zalesakUpdate V σ dt φL R FC i ∈ [φMin i, φMax i]`. -/
theorem zalesakUpdate_mem_Icc {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ} {φL φMin φMax : C → ℝ}
    {R FC : E → ℝ} {i : C} {j : E → C}
    (hdt : 0 < dt) (hV : ∀ k : C, 0 < V k)
    (hφL : ∀ k : C, φL k ∈ Set.Icc (φMin k) (φMax k))
    (hσi : ∀ e : E, σ e i ≠ 0 → σ e i = 1 ∨ σ e i = -1)
    (hσj : ∀ e : E, σ e i ≠ 0 → σ e (j e) = -σ e i)
    (hR : ∀ e : E, σ e i ≠ 0 → R e = zalesakEdgeFactor V σ dt φL φMin φMax FC e i (j e)) :
    zalesakUpdate V σ dt φL R FC i ∈ Set.Icc (φMin i) (φMax i) := by
  classical
  let Epos := Finset.univ.filter (fun e : E ↦ 0 < σ e i * FC e)
  let Eneg := Finset.univ.filter (fun e : E ↦ σ e i * FC e < 0)
  -- Step 1: Partition the antidiffusive flux sum into outgoing (`Epos`) and incoming (`Eneg`).
  have hsplit_corr : ∑ e : E, σ e i * R e * FC e =
      (∑ e ∈ Epos, R e * (σ e i * FC e)) - ∑ e ∈ Eneg, R e * (-(σ e i * FC e)) := by
    rw [sum_sign_split (fun e ↦ σ e i * FC e) (fun e ↦ σ e i * R e * FC e) fun e hzero ↦ by
      calc σ e i * R e * FC e = R e * (σ e i * FC e) := by ring
        _ = 0 := by rw [hzero, mul_zero]]
    have h1 : ∑ e ∈ Epos, σ e i * R e * FC e = ∑ e ∈ Epos, R e * (σ e i * FC e) :=
      Finset.sum_congr rfl fun e _ ↦ by ring
    have h2 : ∑ e ∈ Eneg, σ e i * R e * FC e = -∑ e ∈ Eneg, R e * (-(σ e i * FC e)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [h1, h2, sub_eq_add_neg]
  have hplus_diff := sub_fctPlusState_eq_sum_filter V σ dt φL FC i
  have hminus_diff := fctMinusState_sub_eq_sum_filter V σ dt φL FC i
  have hdtV : 0 ≤ dt / V i := div_nonneg hdt.le (hV i).le
  -- Step 2: Establish non-negativity and ratio upper bounds for `R e` on `Epos` and `Eneg`.
  have hR_nonneg : ∀ e : E, σ e i * FC e ≠ 0 → 0 ≤ R e := fun e hne ↦ by
    have hσ_ne : σ e i ≠ 0 := left_ne_zero_of_mul hne
    have hFC_ne : FC e ≠ 0 := right_ne_zero_of_mul hne
    rw [hR e hσ_ne]
    exact (zalesakEdgeFactor_mem_Icc_of_ne_zero hdt (hV i) (hV (j e))
      (hσi e hσ_ne) (hσj e hσ_ne) hFC_ne (hφL i) (hφL (j e))).1
  have hR_pos_le : ∀ e ∈ Epos,
      R e ≤ (φL i - φMin i) / (φL i - fctPlusState V σ dt φL FC i) := fun e he ↦ by
    have hp : 0 < σ e i * FC e := (Finset.mem_filter.mp he).2
    rw [hR e (left_ne_zero_of_mul hp.ne'), zalesakEdgeFactor_apply]
    simp only [hp, ↓reduceIte]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hR_neg_le : ∀ e ∈ Eneg,
      R e ≤ (φMax i - φL i) / (fctMinusState V σ dt φL FC i - φL i) := fun e he ↦ by
    have hn : σ e i * FC e < 0 := (Finset.mem_filter.mp he).2
    rw [hR e (left_ne_zero_of_mul hn.ne), zalesakEdgeFactor_apply]
    simp only [not_lt.mpr hn.le, ↓reduceIte]
    rw [← neg_div_neg_eq (φMax i - φL i), neg_sub, neg_sub]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- Step 3: Both outgoing and incoming antidiffusive contributions are non-negative.
  have hout_nonneg : 0 ≤ dt / V i * ∑ e ∈ Epos, R e * (σ e i * FC e) := by
    refine mul_nonneg hdtV (Finset.sum_nonneg fun e he ↦ ?_)
    have hp : 0 < σ e i * FC e := (Finset.mem_filter.mp he).2
    exact mul_nonneg (hR_nonneg e hp.ne') hp.le
  have hin_nonneg : 0 ≤ dt / V i * ∑ e ∈ Eneg, R e * (-(σ e i * FC e)) := by
    refine mul_nonneg hdtV (Finset.sum_nonneg fun e he ↦ ?_)
    have hn : σ e i * FC e < 0 := (Finset.mem_filter.mp he).2
    exact mul_nonneg (hR_nonneg e hn.ne) (by linarith)
  -- Step 4: Bound each side independently by dropping the opposite non-negative contribution.
  rw [zalesakUpdate_apply, hsplit_corr]
  constructor
  · by_cases hEpos : Epos = ∅
    · rw [hEpos, Finset.sum_empty, zero_sub, mul_neg, sub_neg_eq_add]
      linarith [(hφL i).1]
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEpos
      have hdenom_pos : 0 < φL i - fctPlusState V σ dt φL FC i :=
        sub_pos.mpr (fctPlusState_lt_of_pos φL hdt (hV i) (Finset.mem_filter.mp he₀).2)
      have hout_le : dt / V i * ∑ e ∈ Epos, R e * (σ e i * FC e) ≤ φL i - φMin i :=
        mul_sum_mul_le_of_le_div hdtV hdenom_pos hplus_diff
          (fun e he ↦ (Finset.mem_filter.mp he).2.le) hR_pos_le
      linarith
  · by_cases hEneg : Eneg = ∅
    · rw [hEneg, Finset.sum_empty, sub_zero]
      linarith [(hφL i).2]
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEneg
      have hdenom_pos : 0 < fctMinusState V σ dt φL FC i - φL i :=
        sub_pos.mpr (lt_fctMinusState_of_neg φL hdt (hV i) (Finset.mem_filter.mp he₀).2)
      have hin_le : dt / V i * ∑ e ∈ Eneg, R e * (-(σ e i * FC e)) ≤ φMax i - φL i :=
        mul_sum_mul_le_of_le_div hdtV hdenom_pos hminus_diff
          (fun e he ↦ by linarith [(Finset.mem_filter.mp he).2]) hR_neg_le
      linarith

/-- Non-negativity of Zalesak's FCT update whenever `0 ≤ φMin i` and the hypotheses of
`zalesakUpdate_mem_Icc` hold. -/
theorem zalesakUpdate_nonneg {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ} {φL φMin φMax : C → ℝ}
    {R FC : E → ℝ} {i : C} {j : E → C}
    (hdt : 0 < dt) (hV : ∀ k : C, 0 < V k)
    (hφL : ∀ k : C, φL k ∈ Set.Icc (φMin k) (φMax k))
    (hσi : ∀ e : E, σ e i ≠ 0 → σ e i = 1 ∨ σ e i = -1)
    (hσj : ∀ e : E, σ e i ≠ 0 → σ e (j e) = -σ e i)
    (hR : ∀ e : E, σ e i ≠ 0 → R e = zalesakEdgeFactor V σ dt φL φMin φMax FC e i (j e))
    (hMin : 0 ≤ φMin i) :
    0 ≤ zalesakUpdate V σ dt φL R FC i :=
  le_trans hMin (zalesakUpdate_mem_Icc hdt hV hφL hσi hσj hR).1

/-- Global mesh corollary of `zalesakUpdate_mem_Icc`: when each interior edge `e` has canonical
endpoints `(src e, dst e)` with `σ e (src e) ∈ {-1, 1}`, `σ e (dst e) = -σ e (src e)`, no other
incident cells, and the single-valued edge factor
`R e = zalesakEdgeFactor V σ dt φL φMin φMax FC e (src e) (dst e)`, every cell `i` satisfies
`zalesakUpdate V σ dt φL R FC i ∈ [φMin i, φMax i]`. -/
theorem zalesakUpdate_edgePair_mem_Icc {V : C → ℝ} {σ : E → C → ℝ} {dt : ℝ}
    {φL φMin φMax : C → ℝ} {R FC : E → ℝ} {src dst : E → C}
    (hdt : 0 < dt) (hV : ∀ k : C, 0 < V k)
    (hφL : ∀ k : C, φL k ∈ Set.Icc (φMin k) (φMax k))
    (hσ_src : ∀ e : E, σ e (src e) = 1 ∨ σ e (src e) = -1)
    (hσ_dst : ∀ e : E, σ e (dst e) = -σ e (src e))
    (hinc : ∀ e : E, ∀ k : C, σ e k ≠ 0 → k = src e ∨ k = dst e)
    (hR : ∀ e : E, R e = zalesakEdgeFactor V σ dt φL φMin φMax FC e (src e) (dst e))
    (i : C) :
    zalesakUpdate V σ dt φL R FC i ∈ Set.Icc (φMin i) (φMax i) := by
  classical
  let j : E → C := fun e ↦ if i = src e then dst e else src e
  let R' : E → ℝ := fun e ↦
    if σ e i ≠ 0 then zalesakEdgeFactor V σ dt φL φMin φMax FC e i (j e) else R e
  have hσi : ∀ e : E, σ e i ≠ 0 → σ e i = 1 ∨ σ e i = -1 := fun e hne ↦ by
    rcases hinc e i hne with rfl | rfl
    · exact hσ_src e
    · rw [hσ_dst e]
      rcases hσ_src e with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  have hσj : ∀ e : E, σ e i ≠ 0 → σ e (j e) = -σ e i := fun e hne ↦ by
    by_cases hi : i = src e
    · subst hi; simp [j, hσ_dst e]
    · have hj_eq : j e = src e := by simp [j, hi]
      have hdst : i = dst e := (hinc e i hne).resolve_left hi
      rw [hj_eq, hdst, hσ_dst e, neg_neg]
  have hR'_eq : zalesakUpdate V σ dt φL R FC i = zalesakUpdate V σ dt φL R' FC i := by
    simp only [zalesakUpdate_apply]
    congr 2
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hne : σ e i = 0
    · simp [hne]
    · have hR'_val : R' e = zalesakEdgeFactor V σ dt φL φMin φMax FC e i (j e) := by
        simp [R', hne]
      rw [hR'_val]
      by_cases hi : i = src e
      · have hj_eq : j e = dst e := by simp [j, hi]
        rw [hj_eq, hi, hR e]
      · have hj_eq : j e = src e := by simp [j, hi]
        have hdst : i = dst e := (hinc e i hne).resolve_left hi
        have hswap := zalesakEdgeFactor_mul_eq_swap V dt φL φMin φMax FC (hσ_src e) (hσ_dst e)
        rw [hj_eq, hdst, hR e]
        calc σ e (dst e) * zalesakEdgeFactor V σ dt φL φMin φMax FC e (src e) (dst e) * FC e
            = σ e (dst e) *
                (zalesakEdgeFactor V σ dt φL φMin φMax FC e (src e) (dst e) * FC e) := by ring
          _ = σ e (dst e) *
                (zalesakEdgeFactor V σ dt φL φMin φMax FC e (dst e) (src e) * FC e) := by rw [hswap]
          _ = σ e (dst e) * zalesakEdgeFactor V σ dt φL φMin φMax FC e (dst e) (src e) * FC e := by
              ring
  rw [hR'_eq]
  exact zalesakUpdate_mem_Icc hdt hV hφL hσi hσj (fun e hne ↦ by simp [R', hne])

end ZalesakLimiter

/-! ### 3. Un-Limited Centered Overshoot versus FCT Range Preservation on a 3-Cell Ring -/

section PeriodicRingSharpness

/-- Sharpness witness on the 3-cell periodic ring `Fin 3` (`V = 1`, `u = 1`, `ℓ = 1`, `dt = 1 / 2`,
initial step profile `φ0 = (1, 0, 0)`):
1. The unlimited centered high-order flux `FH e = (φ0 e + φ0 (e + 1)) / 2` produces a strict
   negative undershoot `fvEdgeUpdate V σ (1 / 2) φ0 FH 2 = -1 / 4 < 0` at cell `2`.
2. With the first-order upwind flux `FL e = upwindEdgeFlux σ u ℓ φ0 e e (e + 1) = φ0 e`, the
   Zalesak FCT update stays strictly within `[0, 1]` on all three cells and conserves total mass
   `∑ i, φ1 i = 1 = ∑ i, φ0 i`. -/
theorem fctRing3_unlimited_undershoot_and_limited_bounds :
    let V : Fin 3 → ℝ := fun _ ↦ 1
    let σ : Fin 3 → Fin 3 → ℝ := fun e i ↦ if i = e then 1 else if i = e + 1 then -1 else 0
    let u : Fin 3 → ℝ := fun _ ↦ 1
    let ℓ : Fin 3 → ℝ := fun _ ↦ 1
    let φ0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let FH : Fin 3 → ℝ := fun e ↦ (φ0 e + φ0 (e + 1)) / 2
    let FL : Fin 3 → ℝ := fun e ↦ upwindEdgeFlux σ u ℓ φ0 e e (e + 1)
    let φL : Fin 3 → ℝ := fvEdgeUpdate V σ (1 / 2) φ0 FL
    let FC : Fin 3 → ℝ := fctAntidiffusiveFlux FL FH
    let R : Fin 3 → ℝ := fun e ↦
      zalesakEdgeFactor V σ (1 / 2) φL (fun _ ↦ 0) (fun _ ↦ 1) FC e e (e + 1)
    let φ1 : Fin 3 → ℝ := zalesakUpdate V σ (1 / 2) φL R FC
    (fvEdgeUpdate V σ (1 / 2) φ0 FH 2 = -1 / 4 ∧ fvEdgeUpdate V σ (1 / 2) φ0 FH 2 < 0) ∧
      (∀ e : Fin 3, FL e = φ0 e) ∧
      (∀ i : Fin 3, φ1 i ∈ Set.Icc 0 1) ∧
      (∑ i : Fin 3, φ1 i = 1 ∧ ∑ i : Fin 3, φ0 i = 1) := by
  let V : Fin 3 → ℝ := fun _ ↦ 1
  let σ : Fin 3 → Fin 3 → ℝ := fun e i ↦ if i = e then 1 else if i = e + 1 then -1 else 0
  let u : Fin 3 → ℝ := fun _ ↦ 1
  let ℓ : Fin 3 → ℝ := fun _ ↦ 1
  let φ0 : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let FH : Fin 3 → ℝ := fun e ↦ (φ0 e + φ0 (e + 1)) / 2
  let FL : Fin 3 → ℝ := fun e ↦ upwindEdgeFlux σ u ℓ φ0 e e (e + 1)
  let φL : Fin 3 → ℝ := fvEdgeUpdate V σ (1 / 2) φ0 FL
  let FC : Fin 3 → ℝ := fctAntidiffusiveFlux FL FH
  let R : Fin 3 → ℝ := fun e ↦
    zalesakEdgeFactor V σ (1 / 2) φL (fun _ ↦ 0) (fun _ ↦ 1) FC e e (e + 1)
  let φ1 : Fin 3 → ℝ := zalesakUpdate V σ (1 / 2) φL R FC
  have hunlim : fvEdgeUpdate V σ (1 / 2) φ0 FH 2 = -1 / 4 := by
    rw [fvEdgeUpdate_apply, Fin.sum_univ_three]
    simp only [V, σ, φ0, FH]
    norm_num
  have hFL : ∀ e : Fin 3, FL e = φ0 e := fun e ↦ by
    simp [FL, upwindEdgeFlux_apply, upwindCell_apply, σ, u, ℓ]
  have hφL_bounds : ∀ k : Fin 3, φL k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    match k with
    | 0 | 1 | 2 =>
      rw [Set.mem_Icc]
      simp only [φL, fvEdgeUpdate_apply, Fin.sum_univ_three, hFL, V, σ, φ0]
      norm_num
  have hσ_src : ∀ e : Fin 3, σ e e = 1 ∨ σ e e = -1 := fun e ↦ Or.inl (by simp [σ])
  have hσ_dst : ∀ e : Fin 3, σ e (e + 1) = -σ e e := by
    intro e; match e with | 0 | 1 | 2 => simp [σ]
  have hinc : ∀ e k : Fin 3, σ e k ≠ 0 → k = e ∨ k = e + 1 := by
    intro e k hne
    by_cases h1 : k = e
    · exact Or.inl h1
    · by_cases h2 : k = e + 1
      · exact Or.inr h2
      · exfalso; exact hne (by simp [σ, h1, h2])
  have hφ1_bounds : ∀ i : Fin 3, φ1 i ∈ Set.Icc 0 1 :=
    zalesakUpdate_edgePair_mem_Icc (by norm_num) (fun _ ↦ by simp [V]) hφL_bounds
      hσ_src hσ_dst hinc (fun _ ↦ rfl)
  have hσ_sum : ∀ e : Fin 3, ∑ i : Fin 3, σ e i = 0 := by
    intro e; match e with | 0 | 1 | 2 => rw [Fin.sum_univ_three]; simp only [σ]; norm_num
  have hmass0 : ∑ i : Fin 3, φ0 i = 1 := by
    rw [Fin.sum_univ_three]; simp only [φ0]; norm_num
  have hmass1 : ∑ i : Fin 3, φ1 i = 1 := by
    have hcons :=
      sum_mul_zalesakUpdate_eq (V := V) (1 / 2) φ0 R FL FH hσ_sum (fun _ ↦ one_ne_zero)
    simpa [V, φL, FC, φ1, hmass0] using hcons
  exact ⟨⟨hunlim, by linarith⟩, hFL, hφ1_bounds, ⟨hmass1, hmass0⟩⟩

end PeriodicRingSharpness

end NumericalAnalysis.FiniteVolume
